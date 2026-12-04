module

public import PaperLib.RepresentationTheory.Langlands.SatakeParameter
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RepresentationTheory.Basic

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stabilized Twisted Trace Isolation and Weak Cyclic Base Change
Algebraic and cohomological foundations of cyclic base change between unitary groups
$U(J, \sigma) \le \mathrm{GL}_n(E)$ and $\mathrm{GL}_n(E)$ following Labesse:
1. **$\sigma$-Hermitian Forms and Twisted Automorphisms**: the $\sigma$-conjugate transpose
   `sigmaAdj`, $\sigma$-Hermitian matrices `IsSigmaHermitian`, the unitary subgroup
   `unitarySubgroup`, and the outer base-change automorphism `twistedAut`
   ($\theta_{J,\sigma}(g) = J (\sigma(g)^{-1})^{\mathsf{T}} J^{-1}$), proving involutivity when
   $\sigma^2 = \mathrm{id}$ and $J^\dagger = J$, the determinant norm-one law, and exact
   identification of the $\theta_{J,\sigma}$-fixed subgroup with $U(J, \sigma)$.
2. **Twisted Conjugacy and Cyclic Norm Descent**: $\theta$-twisted conjugacy `IsTwistedConj`,
   `twistedConjSetoid`, and the order-$\ell$ cyclic norm `cyclicNorm`, proving the universal
   telescoping conjugation formula, descent of $\sim_\theta$ to ordinary conjugacy when
   $\theta^{[\ell]} = \mathrm{id}$, invariance of trace, determinant, and `Matrix.charpoly`, and
   automatic self-contragredience $\chi_B(X) = \chi_{B^{-1}}(X)$ of unramified base-change norms.
3. **Twisted Characters and $\sigma$-Conjugate Self-Duality**: $\theta$-intertwiners
   `IsTwistedIntertwiner`, twisted characters `twistedChar`, twisted Hecke operators
   `twistedHeckeOp`, $\theta$-conjugacy invariance, and the norm-one criterion for determinant
   characters `isConjugateSelfDual_detCharRep_iff`.
4. **Euler–Poincaré Isolation and Weak Cyclic Base Change**: alternating Lefschetz traces
   `eulerPoincareTrace` on graded representations, vanishing under odd-parity Levi shifts
   `HasOddParityShift`, middle-degree regular cohomological non-vanishing
   `IsMiddleDegreeCohomological`, Labesse's stabilized spectral isolation theorem
   `labesse_stabilized_weak_base_change`, diagonal Satake `L`-polynomial matching, explicit
   Gaussian-integer rank-1 and rank-2 constructions, and hypothesis-sharpness counterexamples.
## Main declarations and `.tex` correspondence
* `\label{def:cwl-unitary-theta}` & `\label{thm:cwl-theta-fixed-unitary}`:
  `sigmaAdj`, `IsSigmaHermitian`, `unitarySubgroup`, `sigmaContraAut`, `twistedAut`,
  `isSigmaHermitian_inv`, `det_mul_sigma_det_eq_one`, `det_twistedAut`, `twistedAut_involutive`,
  `twistedAut_eq_self_iff_mem_unitarySubgroup`, `fixedPointsSubgroup_twistedAut_eq`.
* `\label{def:cwl-twisted-conj-norm}` & `\label{thm:cwl-norm-descent}`:
  `IsTwistedConj`, `twistedConjSetoid`, `cyclicNorm`, `cyclicNorm_twistedConj_shift`,
  `isConj_cyclicNorm_of_isTwistedConj`, `map_theta_cyclicNorm_eq_conj`,
  `charpoly_cyclicNorm_eq_of_isTwistedConj`, `charpoly_cyclicNorm_twistedAut_inv`.
* `\label{def:cwl-twisted-char}` & `\label{prop:cwl-twisted-char-invariance}`:
  `IsTwistedIntertwiner`, `IsTwistedSelfConsistent`, `IsConjugateSelfDual`, `twistedChar`,
  `twistedChar_eq_of_isTwistedConj`, `twistedHeckeOp`, `trace_twistedHeckeOp`,
  `detCharRep`, `isConjugateSelfDual_detCharRep_iff`.
* `\label{def:cwl-ep-weak-lift}`, `\label{thm:cwl-labesse-weak-lift}` &
  `\label{cor:cwl-satake-lpoly}`:
  `eulerPoincareTrace`, `HasOddParityShift`, `IsMiddleDegreeCohomological`,
  `IsWeakCyclicBaseChange`, `eulerPoincareTrace_eq_zero_of_oddParityShift`,
  `eulerPoincareTrace_middleDegree_ne_zero`, `labesse_stabilized_weak_base_change`,
  `diagSatakeGL`, `diagSatakeInvLPoly_eq`, `isWeakCyclicBaseChange_of_charpoly_eq`.
* `\label{ex:cwl-ground-and-sharpness}`:
  `rankOneCohomologicalLift`, `rankTwoHermitianLift`, `degenerateWeight_fails_ep_isolation`,
  `nonNormTrivialChar_not_conjugateSelfDual`, `nonPeriodicTheta_fails_norm_conj`.
-/

@[expose] public section

open Matrix Polynomial

namespace Automorphic.UnitaryBaseChange

/-! ### 1. $\sigma$-Hermitian Forms, Unitary Subgroups, and the Twisted Automorphism -/

section SigmaAdjAndUnitary

variable {E : Type*} [CommRing E] {n : Type*}

/-- The $\sigma$-conjugate transpose $A^\dagger = (\sigma(A))^{\mathsf{T}}$ of a matrix $A$
with respect to a ring automorphism $\sigma : E \simeq+* E$. -/
def sigmaAdj (σ : E ≃+* E) (A : Matrix n n E) : Matrix n n E := (A.map σ)ᵀ
theorem sigmaAdj_def (σ : E ≃+* E) (A : Matrix n n E) : sigmaAdj σ A = (A.map σ)ᵀ := rfl
@[scoped simp] theorem sigmaAdj_apply (σ : E ≃+* E) (A : Matrix n n E) (i j : n) :
    sigmaAdj σ A i j = σ (A j i) := rfl
@[scoped simp] theorem sigmaAdj_zero (σ : E ≃+* E) : sigmaAdj σ (0 : Matrix n n E) = 0 :=
  Matrix.ext fun _ _ ↦ map_zero σ
@[scoped simp] theorem sigmaAdj_add (σ : E ≃+* E) (A B : Matrix n n E) :
    sigmaAdj σ (A + B) = sigmaAdj σ A + sigmaAdj σ B :=
  Matrix.ext fun i j ↦ map_add σ (A j i) (B j i)
@[scoped simp] theorem sigmaAdj_neg (σ : E ≃+* E) (A : Matrix n n E) :
    sigmaAdj σ (-A) = -sigmaAdj σ A :=
  Matrix.ext fun i j ↦ map_neg σ (A j i)
@[scoped simp] theorem sigmaAdj_sub (σ : E ≃+* E) (A B : Matrix n n E) :
    sigmaAdj σ (A - B) = sigmaAdj σ A - sigmaAdj σ B :=
  Matrix.ext fun i j ↦ map_sub σ (A j i) (B j i)
theorem sigmaAdj_transpose (σ : E ≃+* E) (A : Matrix n n E) :
    sigmaAdj σ Aᵀ = (sigmaAdj σ A)ᵀ := rfl
theorem sigmaAdj_refl (A : Matrix n n E) : sigmaAdj (RingEquiv.refl E) A = Aᵀ := rfl
theorem sigmaAdj_symm_sigmaAdj (σ : E ≃+* E) (A : Matrix n n E) :
    sigmaAdj σ.symm (sigmaAdj σ A) = A :=
  Matrix.ext fun i j ↦ σ.symm_apply_apply (A i j)
theorem sigmaAdj_sigmaAdj_symm (σ : E ≃+* E) (A : Matrix n n E) :
    sigmaAdj σ (sigmaAdj σ.symm A) = A :=
  Matrix.ext fun i j ↦ σ.apply_symm_apply (A i j)
/-- When $\sigma$ is involutive ($\sigma(\sigma(x)) = x$), `sigmaAdj σ` is involutive. -/
theorem sigmaAdj_involutive {σ : E ≃+* E} (hσ : Function.Involutive σ) (A : Matrix n n E) :
    sigmaAdj σ (sigmaAdj σ A) = A :=
  Matrix.ext fun i j ↦ hσ (A i j)
/-- A matrix $J \in \mathrm{M}_n(E)$ is $\sigma$-Hermitian if $J^\dagger = J$. -/
def IsSigmaHermitian (σ : E ≃+* E) (J : Matrix n n E) : Prop := sigmaAdj σ J = J
theorem isSigmaHermitian_def (σ : E ≃+* E) (J : Matrix n n E) :
    IsSigmaHermitian σ J = (sigmaAdj σ J = J) := rfl
@[scoped simp] theorem isSigmaHermitian_iff {σ : E ≃+* E} {J : Matrix n n E} :
    IsSigmaHermitian σ J ↔ sigmaAdj σ J = J := Iff.rfl
theorem isSigmaHermitian_zero (σ : E ≃+* E) : IsSigmaHermitian σ (0 : Matrix n n E) :=
  sigmaAdj_zero σ
theorem IsSigmaHermitian.add {σ : E ≃+* E} {A B : Matrix n n E}
    (hA : IsSigmaHermitian σ A) (hB : IsSigmaHermitian σ B) : IsSigmaHermitian σ (A + B) := by
  rw [isSigmaHermitian_iff, sigmaAdj_add, hA, hB]
theorem IsSigmaHermitian.neg {σ : E ≃+* E} {A : Matrix n n E}
    (hA : IsSigmaHermitian σ A) : IsSigmaHermitian σ (-A) := by
  rw [isSigmaHermitian_iff, sigmaAdj_neg, hA]

section DecidableMatrix

variable [DecidableEq n]

@[scoped simp] theorem sigmaAdj_one (σ : E ≃+* E) : sigmaAdj σ (1 : Matrix n n E) = 1 := by
  ext i j
  by_cases h : j = i
  · subst h
    simp [sigmaAdj_apply]
  · have hij : i ≠ j := fun h' ↦ h h'.symm
    simp [sigmaAdj_apply, Matrix.one_apply_ne h, Matrix.one_apply_ne hij]
theorem isSigmaHermitian_one (σ : E ≃+* E) : IsSigmaHermitian σ (1 : Matrix n n E) :=
  sigmaAdj_one σ

end DecidableMatrix

section FintypeOnlyMatrix

variable [Fintype n]

/-- Anti-multiplicativity of $\sigma$-conjugate transpose: $(A B)^\dagger = B^\dagger A^\dagger$. -/
@[scoped simp] theorem sigmaAdj_mul (σ : E ≃+* E) (A B : Matrix n n E) :
    sigmaAdj σ (A * B) = sigmaAdj σ B * sigmaAdj σ A := by
  ext i j
  simp only [sigmaAdj_apply, Matrix.mul_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact mul_comm (σ (A j k)) (σ (B k i))
/-- Trace of the $\sigma$-conjugate transpose: $\mathrm{tr}(A^\dagger) = \sigma(\mathrm{tr}\,A)$. -/
theorem trace_sigmaAdj (σ : E ≃+* E) (A : Matrix n n E) : (sigmaAdj σ A).trace = σ A.trace := by
  simp only [Matrix.trace, Matrix.diag, sigmaAdj_apply, map_sum]
theorem IsSigmaHermitian.conj_mul {σ : E ≃+* E} (hσ : Function.Involutive σ)
    {J : Matrix n n E} (hJ : IsSigmaHermitian σ J) (A : Matrix n n E) :
    IsSigmaHermitian σ (A * J * sigmaAdj σ A) := by
  rw [isSigmaHermitian_iff, sigmaAdj_mul, sigmaAdj_mul, sigmaAdj_involutive hσ, hJ]
  rw [Matrix.mul_assoc]

end FintypeOnlyMatrix

section FintypeDecidableMatrix

variable [Fintype n] [DecidableEq n]

/-- Determinant of the $\sigma$-conjugate transpose: $\det(A^\dagger) = \sigma(\det A)$. -/
theorem det_sigmaAdj (σ : E ≃+* E) (A : Matrix n n E) : (sigmaAdj σ A).det = σ A.det := by
  rw [sigmaAdj_def, Matrix.det_transpose]
  change (σ.toRingHom.mapMatrix A).det = σ.toRingHom A.det
  exact (RingHom.map_det σ.toRingHom A).symm
/-- For $g \in \mathrm{GL}_n(E)$, `sigmaAdjGL σ g` is the invertible matrix $g^\dagger$. -/
def sigmaAdjGL (σ : E ≃+* E) (g : GL n E) : GL n E where
  val := sigmaAdj σ g.val
  inv := sigmaAdj σ g.inv
  val_inv := by rw [← sigmaAdj_mul, g.inv_val, sigmaAdj_one]
  inv_val := by rw [← sigmaAdj_mul, g.val_inv, sigmaAdj_one]
@[scoped simp] theorem sigmaAdjGL_val (σ : E ≃+* E) (g : GL n E) :
    (sigmaAdjGL σ g).val = sigmaAdj σ g.val := rfl
@[scoped simp] theorem sigmaAdjGL_inv_val (σ : E ≃+* E) (g : GL n E) :
    ((sigmaAdjGL σ g)⁻¹).val = sigmaAdj σ (g⁻¹).val := rfl
/-- If $J \in \mathrm{GL}_n(E)$ is $\sigma$-Hermitian, then $J^{-1}$ is also $\sigma$-Hermitian. -/
theorem isSigmaHermitian_inv {σ : E ≃+* E} {J : GL n E}
    (hJ : IsSigmaHermitian σ J.val) : IsSigmaHermitian σ (J⁻¹).val := by
  rw [isSigmaHermitian_iff]
  have hmul : sigmaAdj σ (J⁻¹).val * J.val = 1 := by
    calc
      sigmaAdj σ (J⁻¹).val * J.val = sigmaAdj σ (J⁻¹).val * sigmaAdj σ J.val := by rw [hJ]
      _ = sigmaAdj σ (J.val * (J⁻¹).val) := (sigmaAdj_mul σ J.val (J⁻¹).val).symm
      _ = sigmaAdj σ 1 := by rw [Units.mul_inv]
      _ = 1 := sigmaAdj_one σ
  calc
    sigmaAdj σ (J⁻¹).val = (sigmaAdj σ (J⁻¹).val * J.val) * (J⁻¹).val := by
      rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    _ = 1 * (J⁻¹).val := by rw [hmul]
    _ = (J⁻¹).val := Matrix.one_mul (J⁻¹).val
/-- The unitary subgroup $U(J, \sigma) = \{g \in \mathrm{GL}_n(E) \mid g J g^\dagger = J\}$. -/
def unitarySubgroup (σ : E ≃+* E) (J : GL n E) : Subgroup (GL n E) where
  carrier := {g | g.val * J.val * sigmaAdj σ g.val = J.val}
  one_mem' := by
    change (1 : Matrix n n E) * J.val * sigmaAdj σ 1 = J.val
    rw [sigmaAdj_one, Matrix.one_mul, Matrix.mul_one]
  mul_mem' {a b} ha hb := by
    change (a.val * b.val) * J.val * sigmaAdj σ (a.val * b.val) = J.val
    have hassoc : (a.val * b.val) * J.val * sigmaAdj σ (a.val * b.val) =
        a.val * (b.val * J.val * sigmaAdj σ b.val) * sigmaAdj σ a.val := by
      rw [sigmaAdj_mul]
      simp only [Matrix.mul_assoc]
    rw [hassoc, hb, ha]
  inv_mem' {g} hg := by
    change (g⁻¹).val * J.val * sigmaAdj σ (g⁻¹).val = J.val
    have hleft : J.val * sigmaAdj σ g.val = (g⁻¹).val * J.val := by
      calc
        J.val * sigmaAdj σ g.val = (g⁻¹).val * (g.val * J.val * sigmaAdj σ g.val) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
        _ = (g⁻¹).val * J.val := by rw [hg]
    calc
      (g⁻¹).val * J.val * sigmaAdj σ (g⁻¹).val
          = (J.val * sigmaAdj σ g.val) * sigmaAdj σ (g⁻¹).val := by rw [hleft]
      _ = J.val * (sigmaAdj σ g.val * sigmaAdj σ (g⁻¹).val) := by rw [Matrix.mul_assoc]
      _ = J.val * sigmaAdj σ ((g⁻¹).val * g.val) := by rw [← sigmaAdj_mul]
      _ = J.val * sigmaAdj σ 1 := by rw [Units.inv_mul]
      _ = J.val := by rw [sigmaAdj_one, Matrix.mul_one]
@[scoped simp] theorem mem_unitarySubgroup_iff {σ : E ≃+* E} {J : GL n E} {g : GL n E} :
    g ∈ unitarySubgroup σ J ↔ g.val * J.val * sigmaAdj σ g.val = J.val := Iff.rfl
/-- Determinant norm-one law on $U(J, \sigma)$: $\det(g)\,\sigma(\det(g)) = 1$ in $E$. -/
theorem det_mul_sigma_det_eq_one {σ : E ≃+* E} {J : GL n E} {g : GL n E}
    (hg : g ∈ unitarySubgroup σ J) : g.val.det * σ g.val.det = 1 := by
  have hdet := congrArg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, det_sigmaAdj] at hdet
  have hcomm : g.val.det * J.val.det * σ g.val.det = (g.val.det * σ g.val.det) * J.val.det := by
    ring
  rw [hcomm] at hdet
  have hunit : (Matrix.GeneralLinearGroup.det J : E) = J.val.det :=
    Matrix.GeneralLinearGroup.val_det_apply J
  calc
    g.val.det * σ g.val.det
        = (g.val.det * σ g.val.det) * J.val.det * ((Matrix.GeneralLinearGroup.det J)⁻¹ : Eˣ) := by
      rw [← hunit, mul_assoc, Units.mul_inv, mul_one]
    _ = J.val.det * ((Matrix.GeneralLinearGroup.det J)⁻¹ : Eˣ) := by rw [hdet]
    _ = 1 := by rw [← hunit, Units.mul_inv]
/-- The $\sigma$-contragredient group automorphism $\vartheta_\sigma(g) = (g^{-1})^\dagger$ on
$\mathrm{GL}_n(E)$. -/
def sigmaContraAut (σ : E ≃+* E) : MulAut (GL n E) where
  toFun g := sigmaAdjGL σ g⁻¹
  invFun g := sigmaAdjGL σ.symm g⁻¹
  left_inv g := by
    apply Units.ext
    change sigmaAdj σ.symm ((sigmaAdjGL σ g⁻¹)⁻¹).val = g.val
    rw [sigmaAdjGL_inv_val, inv_inv, sigmaAdj_symm_sigmaAdj]
  right_inv g := by
    apply Units.ext
    change sigmaAdj σ ((sigmaAdjGL σ.symm g⁻¹)⁻¹).val = g.val
    rw [sigmaAdjGL_inv_val, inv_inv, sigmaAdj_sigmaAdj_symm]
  map_mul' a b := by
    apply Units.ext
    change sigmaAdj σ ((a * b)⁻¹).val = sigmaAdj σ (a⁻¹).val * sigmaAdj σ (b⁻¹).val
    rw [DivisionMonoid.mul_inv_rev, Units.val_mul, sigmaAdj_mul]
@[scoped simp] theorem sigmaContraAut_val (σ : E ≃+* E) (g : GL n E) :
    (sigmaContraAut σ g).val = sigmaAdj σ (g⁻¹).val := rfl
@[scoped simp] theorem sigmaContraAut_inv_val (σ : E ≃+* E) (g : GL n E) :
    ((sigmaContraAut σ g)⁻¹).val = sigmaAdj σ g.val := by
  change ((sigmaAdjGL σ g⁻¹)⁻¹).val = sigmaAdj σ g.val
  rw [sigmaAdjGL_inv_val, inv_inv]
/-- The outer twisted base-change automorphism
$\theta_{J,\sigma}(g) = J \cdot (g^{-1})^\dagger \cdot J^{-1}$ on $\mathrm{GL}_n(E)$. -/
def twistedAut (σ : E ≃+* E) (J : GL n E) : MulAut (GL n E) :=
  (sigmaContraAut σ).trans (MulAut.conj J)
theorem twistedAut_def (σ : E ≃+* E) (J g : GL n E) :
    twistedAut σ J g = J * sigmaContraAut σ g * J⁻¹ := rfl
@[scoped simp] theorem twistedAut_val (σ : E ≃+* E) (J g : GL n E) :
    (twistedAut σ J g).val = J.val * sigmaAdj σ (g⁻¹).val * (J⁻¹).val := rfl
theorem twistedAut_inv_val (σ : E ≃+* E) (J g : GL n E) :
    ((twistedAut σ J g)⁻¹).val = J.val * sigmaAdj σ g.val * (J⁻¹).val := by
  have hinv : (twistedAut σ J g)⁻¹ = J * (sigmaContraAut σ g)⁻¹ * J⁻¹ := by
    rw [twistedAut_def, DivisionMonoid.mul_inv_rev, DivisionMonoid.mul_inv_rev, inv_inv, mul_assoc]
  rw [hinv, Units.val_mul, Units.val_mul, sigmaContraAut_inv_val]
/-- Determinant formula $\det(\theta_{J,\sigma}(g)) = (\sigma(\det g))^{-1}$ in $E^\times$. -/
theorem det_twistedAut (σ : E ≃+* E) (J g : GL n E) :
    Matrix.GeneralLinearGroup.det (twistedAut σ J g) =
      (Units.map σ.toRingHom.toMonoidHom (Matrix.GeneralLinearGroup.det g))⁻¹ := by
  apply Units.ext
  have hginv : (g⁻¹).val.det * g.val.det = 1 := by
    rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  have hsigma : σ (g⁻¹).val.det * σ g.val.det = 1 := by
    rw [← map_mul, hginv, map_one]
  have hJinv : J.val.det * (J⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  rw [Matrix.GeneralLinearGroup.val_det_apply, twistedAut_val, Matrix.det_mul, Matrix.det_mul,
    det_sigmaAdj]
  have hdet_eq : J.val.det * σ (g⁻¹).val.det * (J⁻¹).val.det = σ (g⁻¹).val.det := by
    calc
      J.val.det * σ (g⁻¹).val.det * (J⁻¹).val.det
          = σ (g⁻¹).val.det * (J.val.det * (J⁻¹).val.det) := by ring
      _ = σ (g⁻¹).val.det * 1 := by rw [hJinv]
      _ = σ (g⁻¹).val.det := mul_one _
  rw [hdet_eq]
  let u : Eˣ := Units.map σ.toRingHom.toMonoidHom (Matrix.GeneralLinearGroup.det g)
  have hu : (u : E) = σ g.val.det := rfl
  calc
    σ (g⁻¹).val.det = (σ (g⁻¹).val.det * (u : E)) * ((u⁻¹ : Eˣ) : E) := by
      rw [mul_assoc, Units.mul_inv, mul_one]
    _ = 1 * ((u⁻¹ : Eˣ) : E) := by rw [hu, hsigma]
    _ = ((u⁻¹ : Eˣ) : E) := one_mul _
/-- **Involutivity of $\theta_{J,\sigma}$**: if $\sigma$ is involutive and $J$ is
$\sigma$-Hermitian, then $\theta_{J,\sigma}(\theta_{J,\sigma}(g)) = g$ for all $g$. -/
theorem twistedAut_involutive {σ : E ≃+* E} (hσ : Function.Involutive σ)
    {J : GL n E} (hJ : IsSigmaHermitian σ J.val) :
    Function.Involutive (twistedAut σ J) := fun g ↦ by
  apply Units.ext
  have hJinv : sigmaAdj σ (J⁻¹).val = (J⁻¹).val := isSigmaHermitian_inv hJ
  rw [twistedAut_val, twistedAut_inv_val, sigmaAdj_mul, sigmaAdj_mul, hJinv,
    sigmaAdj_involutive hσ, isSigmaHermitian_iff.mp hJ]
  calc
    J.val * ((J⁻¹).val * (g.val * J.val)) * (J⁻¹).val
        = (J.val * (J⁻¹).val) * g.val * (J.val * (J⁻¹).val) := by simp only [Matrix.mul_assoc]
    _ = 1 * g.val * 1 := by rw [Units.mul_inv]
    _ = g.val := by rw [Matrix.one_mul, Matrix.mul_one]
/-- **Unitary Fixed-Point Identification**: $\theta_{J,\sigma}(g) = g \iff g \in U(J, \sigma)$. -/
theorem twistedAut_eq_self_iff_mem_unitarySubgroup (σ : E ≃+* E) (J g : GL n E) :
    twistedAut σ J g = g ↔ g ∈ unitarySubgroup σ J := by
  rw [mem_unitarySubgroup_iff]
  constructor
  · intro h
    have hval : J.val * sigmaAdj σ (g⁻¹).val * (J⁻¹).val = g.val := congrArg Units.val h
    have hmul1 : J.val * sigmaAdj σ (g⁻¹).val = g.val * J.val := by
      calc
        J.val * sigmaAdj σ (g⁻¹).val
            = (J.val * sigmaAdj σ (g⁻¹).val * (J⁻¹).val) * J.val := by
          rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
        _ = g.val * J.val := by rw [hval]
    calc
      g.val * J.val * sigmaAdj σ g.val
          = (J.val * sigmaAdj σ (g⁻¹).val) * sigmaAdj σ g.val := by rw [hmul1]
      _ = J.val * (sigmaAdj σ (g⁻¹).val * sigmaAdj σ g.val) := by rw [Matrix.mul_assoc]
      _ = J.val * sigmaAdj σ (g.val * (g⁻¹).val) := by rw [← sigmaAdj_mul]
      _ = J.val * sigmaAdj σ 1 := by rw [Units.mul_inv]
      _ = J.val := by rw [sigmaAdj_one, Matrix.mul_one]
  · intro hg
    apply Units.ext
    rw [twistedAut_val]
    have hmul1 : J.val * sigmaAdj σ (g⁻¹).val = g.val * J.val := by
      calc
        J.val * sigmaAdj σ (g⁻¹).val
            = (g.val * J.val * sigmaAdj σ g.val) * sigmaAdj σ (g⁻¹).val := by rw [hg]
        _ = g.val * J.val * (sigmaAdj σ g.val * sigmaAdj σ (g⁻¹).val) := by rw [Matrix.mul_assoc]
        _ = g.val * J.val * sigmaAdj σ ((g⁻¹).val * g.val) := by rw [← sigmaAdj_mul]
        _ = g.val * J.val * sigmaAdj σ 1 := by rw [Units.inv_mul]
        _ = g.val * J.val := by rw [sigmaAdj_one, Matrix.mul_one]
    calc
      J.val * sigmaAdj σ (g⁻¹).val * (J⁻¹).val = (g.val * J.val) * (J⁻¹).val := by rw [hmul1]
      _ = g.val * (J.val * (J⁻¹).val) := by rw [Matrix.mul_assoc]
      _ = g.val := by rw [Units.mul_inv, Matrix.mul_one]
/-- The fixed-point subgroup of any group endomorphism $\theta : G \to* G$. -/
def fixedPointsSubgroup {G : Type*} [Group G] (θ : G →* G) : Subgroup G where
  carrier := {g | θ g = g}
  one_mem' := map_one θ
  mul_mem' {a b} ha hb := by
    change θ (a * b) = a * b
    rw [map_mul, ha, hb]
  inv_mem' {g} hg := by
    change θ g⁻¹ = g⁻¹
    rw [map_inv, hg]
@[scoped simp] theorem mem_fixedPointsSubgroup_iff {G : Type*} [Group G] {θ : G →* G} {g : G} :
    g ∈ fixedPointsSubgroup θ ↔ θ g = g := Iff.rfl
/-- The fixed-point subgroup of `twistedAut σ J` is equal to `unitarySubgroup σ J`. -/
theorem fixedPointsSubgroup_twistedAut_eq (σ : E ≃+* E) (J : GL n E) :
    fixedPointsSubgroup (twistedAut σ J).toMonoidHom = unitarySubgroup σ J := by
  ext g
  exact twistedAut_eq_self_iff_mem_unitarySubgroup σ J g

end FintypeDecidableMatrix

end SigmaAdjAndUnitary

/-! ### 2. Twisted $\theta$-Conjugacy and Order-$\ell$ Cyclic Norm Descent -/

section TwistedConjugacyAndCyclicNorm

variable {G : Type*} [Group G]

/-- Two elements $x, y \in G$ are $\theta$-twisted conjugate ($x \sim_\theta y$) if
$y = h \cdot x \cdot \theta(h)^{-1}$ for some $h \in G$. -/
def IsTwistedConj (θ : G →* G) (x y : G) : Prop := ∃ h : G, y = h * x * (θ h)⁻¹
theorem isTwistedConj_def (θ : G →* G) (x y : G) :
    IsTwistedConj θ x y = (∃ h : G, y = h * x * (θ h)⁻¹) := rfl
@[scoped simp] theorem isTwistedConj_iff {θ : G →* G} {x y : G} :
    IsTwistedConj θ x y ↔ ∃ h : G, y = h * x * (θ h)⁻¹ := Iff.rfl
theorem IsTwistedConj.refl (θ : G →* G) (x : G) : IsTwistedConj θ x x := ⟨1, by simp⟩
theorem IsTwistedConj.symm {θ : G →* G} {x y : G} (hxy : IsTwistedConj θ x y) :
    IsTwistedConj θ y x := by
  obtain ⟨h, rfl⟩ := hxy
  refine ⟨h⁻¹, ?_⟩
  rw [map_inv, inv_inv, ← mul_assoc, inv_mul_cancel_left, mul_assoc, inv_mul_cancel, mul_one]
theorem IsTwistedConj.trans {θ : G →* G} {x y z : G}
    (hxy : IsTwistedConj θ x y) (hyz : IsTwistedConj θ y z) : IsTwistedConj θ x z := by
  obtain ⟨h₁, rfl⟩ := hxy
  obtain ⟨h₂, rfl⟩ := hyz
  refine ⟨h₂ * h₁, ?_⟩
  rw [map_mul, DivisionMonoid.mul_inv_rev]
  simp only [mul_assoc]
theorem isTwistedConj_equivalence (θ : G →* G) : Equivalence (IsTwistedConj θ) where
  refl := IsTwistedConj.refl θ
  symm := IsTwistedConj.symm
  trans := IsTwistedConj.trans
/-- Setoid structure of $\theta$-twisted conjugacy on $G$. -/
def twistedConjSetoid (θ : G →* G) : Setoid G where
  r := IsTwistedConj θ
  iseqv := isTwistedConj_equivalence θ
@[scoped simp] theorem twistedConjSetoid_rel (θ : G →* G) (x y : G) :
    (twistedConjSetoid θ).r x y ↔ IsTwistedConj θ x y := Iff.rfl
/-- At $\theta = \mathrm{id}_G$, $\theta$-twisted conjugacy reduces to ordinary `IsConj`. -/
theorem isTwistedConj_id_iff_isConj (x y : G) :
    IsTwistedConj (MonoidHom.id G) x y ↔ IsConj x y := by
  rw [isTwistedConj_iff, isConj_iff]
  exact ⟨fun ⟨h, hh⟩ ↦ ⟨h, hh.symm⟩, fun ⟨h, hh⟩ ↦ ⟨h, hh.symm⟩⟩
/-- Cyclic twisted norm $N_{\theta,\ell}(x) = x \theta(x) \cdots \theta^{\ell-1}(x)$. -/
def cyclicNorm (θ : G →* G) : ℕ → G → G
  | 0, _ => 1
  | m + 1, x => x * cyclicNorm θ m (θ x)
@[scoped simp] theorem cyclicNorm_zero (θ : G →* G) (x : G) : cyclicNorm θ 0 x = 1 := rfl
@[scoped simp] theorem cyclicNorm_succ (θ : G →* G) (m : ℕ) (x : G) :
    cyclicNorm θ (m + 1) x = x * cyclicNorm θ m (θ x) := rfl
@[scoped simp] theorem cyclicNorm_one (θ : G →* G) (ℓ : ℕ) : cyclicNorm θ ℓ 1 = 1 := by
  induction ℓ with
  | zero => rfl
  | succ m ih => rw [cyclicNorm_succ, map_one, ih, mul_one]
theorem cyclicNorm_one_step (θ : G →* G) (x : G) : cyclicNorm θ 1 x = x := by
  rw [cyclicNorm_succ, cyclicNorm_zero, mul_one]
theorem cyclicNorm_two (θ : G →* G) (x : G) : cyclicNorm θ 2 x = x * θ x := by
  rw [cyclicNorm_succ, cyclicNorm_one_step]
theorem cyclicNorm_three (θ : G →* G) (x : G) : cyclicNorm θ 3 x = x * (θ x * θ (θ x)) := by
  rw [cyclicNorm_succ, cyclicNorm_two]
/-- $\theta$ commutes with cyclic norm: $\theta(N_{\theta,\ell}(x)) = N_{\theta,\ell}(\theta x)$. -/
theorem map_cyclicNorm (θ : G →* G) (ℓ : ℕ) (x : G) :
    θ (cyclicNorm θ ℓ x) = cyclicNorm θ ℓ (θ x) := by
  induction ℓ generalizing x with
  | zero => exact map_one θ
  | succ m ih => rw [cyclicNorm_succ, map_mul, ih (θ x), ← cyclicNorm_succ]
/-- Right-append recurrence $N_{\theta,\ell+1}(x) = N_{\theta,\ell}(x) \cdot \theta^{[\ell]}(x)$. -/
theorem cyclicNorm_mul_iterate_step (θ : G →* G) (ℓ : ℕ) (x : G) :
    cyclicNorm θ (ℓ + 1) x = cyclicNorm θ ℓ x * (θ^[ℓ] x) := by
  induction ℓ generalizing x with
  | zero => rw [cyclicNorm_one_step, cyclicNorm_zero, Function.iterate_zero_apply, one_mul]
  | succ m ih =>
    rw [cyclicNorm_succ, ih (θ x), ← mul_assoc, ← cyclicNorm_succ, Function.iterate_succ_apply]
/-- Shift identity $x \cdot \theta(N_{\theta,\ell}(x)) = N_{\theta,\ell}(x) \theta^{[\ell]}(x)$. -/
theorem mul_map_cyclicNorm_eq (θ : G →* G) (ℓ : ℕ) (x : G) :
    x * θ (cyclicNorm θ ℓ x) = cyclicNorm θ ℓ x * (θ^[ℓ] x) := by
  rw [map_cyclicNorm, ← cyclicNorm_succ, cyclicNorm_mul_iterate_step]
/-- On any $\theta$-fixed element ($\theta(x) = x$), $N_{\theta,\ell}(x) = x^\ell$. -/
theorem cyclicNorm_of_fixed {θ : G →* G} {x : G} (hx : θ x = x) (ℓ : ℕ) :
    cyclicNorm θ ℓ x = x ^ ℓ := by
  induction ℓ with
  | zero => rw [cyclicNorm_zero, pow_zero]
  | succ m ih => rw [cyclicNorm_succ, hx, ih, pow_succ']
/-- **Universal Telescoping Conjugation Identity**:
$N_{\theta,\ell}(h x \theta(h)^{-1}) = h \cdot N_{\theta,\ell}(x) \cdot (\theta^{[\ell]} h)^{-1}$.
-/
theorem cyclicNorm_twistedConj_shift (θ : G →* G) (ℓ : ℕ) (x h : G) :
    cyclicNorm θ ℓ (h * x * (θ h)⁻¹) = h * cyclicNorm θ ℓ x * (θ^[ℓ] h)⁻¹ := by
  induction ℓ generalizing x h with
  | zero =>
    rw [cyclicNorm_zero, cyclicNorm_zero, Function.iterate_zero_apply, mul_one, mul_inv_cancel]
  | succ m ih =>
    have hmap : θ (h * x * (θ h)⁻¹) = θ h * θ x * (θ (θ h))⁻¹ := by
      rw [map_mul, map_mul, map_inv]
    rw [cyclicNorm_succ, hmap, ih (θ x) (θ h), Function.iterate_succ_apply, cyclicNorm_succ]
    calc
      (h * x * (θ h)⁻¹) * (θ h * cyclicNorm θ m (θ x) * (θ^[m] (θ h))⁻¹)
          = h * x * ((θ h)⁻¹ * θ h) * cyclicNorm θ m (θ x) * (θ^[m] (θ h))⁻¹ := by
        simp only [mul_assoc]
      _ = h * (x * cyclicNorm θ m (θ x)) * (θ^[m] (θ h))⁻¹ := by
        rw [inv_mul_cancel, mul_one]
        simp only [mul_assoc]
/-- When $\theta^{[\ell]} = \mathrm{id}_G$, twisted conjugation becomes ordinary conjugation. -/
theorem cyclicNorm_twistedConj_of_iterate_eq_id {θ : G →* G} {ℓ : ℕ}
    (hθ : ∀ g : G, θ^[ℓ] g = g) (x h : G) :
    cyclicNorm θ ℓ (h * x * (θ h)⁻¹) = h * cyclicNorm θ ℓ x * h⁻¹ := by
  rw [cyclicNorm_twistedConj_shift, hθ h]
/-- **Norm-Conjugacy Descent Theorem**: if $\theta^{[\ell]} = \mathrm{id}_G$ and $x \sim_\theta y$,
then $N_{\theta,\ell}(x)$ and $N_{\theta,\ell}(y)$ are ordinarily conjugate in $G$. -/
theorem isConj_cyclicNorm_of_isTwistedConj {θ : G →* G} {ℓ : ℕ}
    (hθ : ∀ g : G, θ^[ℓ] g = g) {x y : G} (hxy : IsTwistedConj θ x y) :
    IsConj (cyclicNorm θ ℓ x) (cyclicNorm θ ℓ y) := by
  obtain ⟨h, rfl⟩ := hxy
  rw [isConj_iff]
  exact ⟨h, (cyclicNorm_twistedConj_of_iterate_eq_id hθ x h).symm⟩
/-- **Automatic $\theta$-Self-Conjugacy of Cyclic Norms**: when $\theta^{[\ell]} = \mathrm{id}_G$,
$\theta(N_{\theta,\ell}(x)) = x^{-1} \cdot N_{\theta,\ell}(x) \cdot x$ for every $x \in G$. -/
theorem map_theta_cyclicNorm_eq_conj {θ : G →* G} {ℓ : ℕ}
    (hθ : ∀ g : G, θ^[ℓ] g = g) (x : G) :
    θ (cyclicNorm θ ℓ x) = x⁻¹ * cyclicNorm θ ℓ x * x := by
  have hshift := mul_map_cyclicNorm_eq θ ℓ x
  rw [hθ x] at hshift
  calc
    θ (cyclicNorm θ ℓ x) = x⁻¹ * (x * θ (cyclicNorm θ ℓ x)) := by
      rw [← mul_assoc, inv_mul_cancel, one_mul]
    _ = x⁻¹ * (cyclicNorm θ ℓ x * x) := by rw [hshift]
    _ = x⁻¹ * cyclicNorm θ ℓ x * x := by rw [mul_assoc]

end TwistedConjugacyAndCyclicNorm

section GLSpectralDescent

variable {E : Type*} [CommRing E] {n : Type*} [Fintype n] [DecidableEq n]

/-- Ordinary conjugation in $\mathrm{GL}_n(E)$ preserves matrix trace. -/
theorem trace_eq_of_isConj_gl {x y : GL n E} (hxy : IsConj x y) : x.val.trace = y.val.trace := by
  rw [isConj_iff] at hxy
  obtain ⟨h, rfl⟩ := hxy
  calc
    x.val.trace = ((h⁻¹).val * (h.val * x.val)).trace := by
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    _ = (h.val * x.val * (h⁻¹).val).trace := Matrix.trace_mul_comm (h⁻¹).val (h.val * x.val)
/-- Ordinary conjugation in $\mathrm{GL}_n(E)$ preserves all matrix power traces. -/
theorem pow_trace_eq_of_isConj_gl {x y : GL n E} (hxy : IsConj x y) (m : ℕ) :
    (x.val ^ m).trace = (y.val ^ m).trace := by
  have hpow : IsConj (x ^ m) (y ^ m) := by
    rw [isConj_iff] at hxy ⊢
    obtain ⟨h, rfl⟩ := hxy
    exact ⟨h, by simpa only [MulAut.conj_apply] using map_pow (MulAut.conj h) x m⟩
  simpa only [Units.val_pow_eq_pow_val] using trace_eq_of_isConj_gl hpow
/-- **Twisted-Conjugacy Trace Descent**: if $\theta^{[\ell]} = \mathrm{id}$ and $x \sim_\theta y$,
then $\mathrm{tr}(N_{\theta,\ell}(x)) = \mathrm{tr}(N_{\theta,\ell}(y))$. -/
theorem trace_cyclicNorm_eq_of_isTwistedConj {θ : GL n E →* GL n E} {ℓ : ℕ}
    (hθ : ∀ g : GL n E, θ^[ℓ] g = g) {x y : GL n E} (hxy : IsTwistedConj θ x y) :
    (cyclicNorm θ ℓ x).val.trace = (cyclicNorm θ ℓ y).val.trace :=
  trace_eq_of_isConj_gl (isConj_cyclicNorm_of_isTwistedConj hθ hxy)
/-- Ordinary conjugation in $\mathrm{GL}_n(E)$ preserves matrix determinant. -/
theorem det_eq_of_isConj_gl {x y : GL n E} (hxy : IsConj x y) : x.val.det = y.val.det := by
  rw [isConj_iff] at hxy
  obtain ⟨h, rfl⟩ := hxy
  have hinv : h.val.det * (h⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  calc
    x.val.det = x.val.det * (h.val.det * (h⁻¹).val.det) := by rw [hinv, mul_one]
    _ = h.val.det * x.val.det * (h⁻¹).val.det := by ring
    _ = (h * x * h⁻¹).val.det := by
      rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul]
/-- Ordinary conjugation in $\mathrm{GL}_n(E)$ preserves `Matrix.charpoly`. -/
theorem charpoly_eq_of_isConj_gl {x y : GL n E} (hxy : IsConj x y) :
    x.val.charpoly = y.val.charpoly := by
  rw [isConj_iff] at hxy
  obtain ⟨h, rfl⟩ := hxy
  calc
    x.val.charpoly = ((h⁻¹).val * (h.val * x.val)).charpoly := by
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    _ = (h.val * x.val * (h⁻¹).val).charpoly :=
      Matrix.charpoly_mul_comm (h⁻¹).val (h.val * x.val)
/-- **Twisted-Conjugacy Determinant Descent**: if $\theta^{[\ell]} = \mathrm{id}$ and
$x \sim_\theta y$, then $\det(N_{\theta,\ell}(x)) = \det(N_{\theta,\ell}(y))$. -/
theorem det_cyclicNorm_eq_of_isTwistedConj {θ : GL n E →* GL n E} {ℓ : ℕ}
    (hθ : ∀ g : GL n E, θ^[ℓ] g = g) {x y : GL n E} (hxy : IsTwistedConj θ x y) :
    (cyclicNorm θ ℓ x).val.det = (cyclicNorm θ ℓ y).val.det :=
  det_eq_of_isConj_gl (isConj_cyclicNorm_of_isTwistedConj hθ hxy)
/-- **Twisted-Conjugacy Characteristic Polynomial Descent**: if $\theta^{[\ell]} = \mathrm{id}$
and $x \sim_\theta y$, then $\chi_{N_{\theta,\ell}(x)}(X) = \chi_{N_{\theta,\ell}(y)}(X)$. -/
theorem charpoly_cyclicNorm_eq_of_isTwistedConj {θ : GL n E →* GL n E} {ℓ : ℕ}
    (hθ : ∀ g : GL n E, θ^[ℓ] g = g) {x y : GL n E} (hxy : IsTwistedConj θ x y) :
    (cyclicNorm θ ℓ x).val.charpoly = (cyclicNorm θ ℓ y).val.charpoly :=
  charpoly_eq_of_isConj_gl (isConj_cyclicNorm_of_isTwistedConj hθ hxy)
/-- **Automatic Self-Contragredience of Base-Change Norms**: when
$\hat{\theta} = \theta_{J,\mathrm{id}}$ satisfies $\hat{\theta}^{[\ell]} = \mathrm{id}$, every
cyclic norm $B = N_{\hat{\theta},\ell}(A)$ satisfies $\chi_B(X) = \chi_{B^{-1}}(X)$. -/
theorem charpoly_cyclicNorm_twistedAut_inv {J : GL n E} {ℓ : ℕ}
    (hθ : ∀ g : GL n E, ((twistedAut (RingEquiv.refl E) J).toMonoidHom)^[ℓ] g = g)
    (A : GL n E) :
    (cyclicNorm (twistedAut (RingEquiv.refl E) J).toMonoidHom ℓ A).val.charpoly =
      ((cyclicNorm (twistedAut (RingEquiv.refl E) J).toMonoidHom ℓ A)⁻¹).val.charpoly := by
  let θ := (twistedAut (RingEquiv.refl E) J).toMonoidHom
  let B := cyclicNorm θ ℓ A
  have hconjB : IsConj B (θ B) := by
    rw [isConj_iff]
    exact ⟨A⁻¹, by rw [inv_inv, (map_theta_cyclicNorm_eq_conj hθ A).symm]⟩
  have hconjJ : IsConj (sigmaContraAut (RingEquiv.refl E) B) (θ B) := by
    rw [isConj_iff]
    exact ⟨J, rfl⟩
  calc
    B.val.charpoly = (θ B).val.charpoly := charpoly_eq_of_isConj_gl hconjB
    _ = (sigmaContraAut (RingEquiv.refl E) B).val.charpoly :=
      (charpoly_eq_of_isConj_gl hconjJ).symm
    _ = ((B⁻¹).val)ᵀ.charpoly := by rw [sigmaContraAut_val, sigmaAdj_refl]
    _ = (B⁻¹).val.charpoly := Matrix.charpoly_transpose (B⁻¹).val
/-- Power-trace self-contragredience $\mathrm{tr}(B^m) = \mathrm{tr}(B^{-m})$ for
$B = N_{\theta_{J,\mathrm{id}}, \ell}(A)$. -/
theorem pow_trace_cyclicNorm_twistedAut_inv {J : GL n E} {ℓ : ℕ}
    (hθ : ∀ g : GL n E, ((twistedAut (RingEquiv.refl E) J).toMonoidHom)^[ℓ] g = g)
    (A : GL n E) (m : ℕ) :
    ((cyclicNorm (twistedAut (RingEquiv.refl E) J).toMonoidHom ℓ A).val ^ m).trace =
      (((cyclicNorm (twistedAut (RingEquiv.refl E) J).toMonoidHom ℓ A)⁻¹).val ^ m).trace := by
  let θ := (twistedAut (RingEquiv.refl E) J).toMonoidHom
  let B := cyclicNorm θ ℓ A
  have hconjB : IsConj B (θ B) := by
    rw [isConj_iff]
    exact ⟨A⁻¹, by rw [inv_inv, (map_theta_cyclicNorm_eq_conj hθ A).symm]⟩
  have hconjJ : IsConj (sigmaContraAut (RingEquiv.refl E) B) (θ B) := by
    rw [isConj_iff]
    exact ⟨J, rfl⟩
  calc
    (B.val ^ m).trace = ((θ B).val ^ m).trace := pow_trace_eq_of_isConj_gl hconjB m
    _ = ((sigmaContraAut (RingEquiv.refl E) B).val ^ m).trace :=
      (pow_trace_eq_of_isConj_gl hconjJ m).symm
    _ = (((sigmaContraAut (RingEquiv.refl E) (B ^ m))).val).trace := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow]
    _ = (((B ^ m)⁻¹).val)ᵀ.trace := by rw [sigmaContraAut_val, sigmaAdj_refl]
    _ = (((B⁻¹) ^ m).val).trace := by rw [Matrix.trace_transpose, inv_pow]
    _ = ((B⁻¹).val ^ m).trace := by rw [Units.val_pow_eq_pow_val]

end GLSpectralDescent

/-! ### 3. Twisted Characters, $\sigma$-Conjugate Self-Duality, and Twisted Hecke Traces -/

section TwistedCharactersAndSelfDuality

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- Pullback representation $\rho^\theta = \rho \circ \theta$ along $\theta : G \to* G$. -/
def twistedRep (θ : G →* G) (ρ : Representation k G V) : Representation k G V := ρ.comp θ
@[scoped simp] theorem twistedRep_apply (θ : G →* G) (ρ : Representation k G V) (g : G) :
    twistedRep θ ρ g = ρ (θ g) := rfl
/-- A $k$-linear equivalence $I_\theta : V \simeq_k V$ is a $\theta$-intertwiner for $\rho$ if
$I_\theta \circ \rho(\theta(g)) = \rho(g) \circ I_\theta$ for all $g \in G$. -/
def IsTwistedIntertwiner (θ : G →* G) (ρ : Representation k G V) (Iθ : V ≃ₗ[k] V) : Prop :=
  ∀ g : G, Iθ.toLinearMap ∘ₗ ρ (θ g) = ρ g ∘ₗ Iθ.toLinearMap
theorem isTwistedIntertwiner_def (θ : G →* G) (ρ : Representation k G V) (Iθ : V ≃ₗ[k] V) :
    IsTwistedIntertwiner θ ρ Iθ =
      (∀ g : G, Iθ.toLinearMap ∘ₗ ρ (θ g) = ρ g ∘ₗ Iθ.toLinearMap) := rfl
@[scoped simp] theorem isTwistedIntertwiner_iff {θ : G →* G} {ρ : Representation k G V}
    {Iθ : V ≃ₗ[k] V} :
    IsTwistedIntertwiner θ ρ Iθ ↔
      ∀ g : G, Iθ.toLinearMap ∘ₗ ρ (θ g) = ρ g ∘ₗ Iθ.toLinearMap := Iff.rfl
theorem IsTwistedIntertwiner.apply {θ : G →* G} {ρ : Representation k G V} {Iθ : V ≃ₗ[k] V}
    (hI : IsTwistedIntertwiner θ ρ Iθ) (g : G) (v : V) :
    Iθ (ρ (θ g) v) = ρ g (Iθ v) := LinearMap.congr_fun (hI g) v
/-- Inverse law $I_\theta^{-1} \circ \rho(g) = \rho(\theta(g)) \circ I_\theta^{-1}$. -/
theorem IsTwistedIntertwiner.symm_comp {θ : G →* G} {ρ : Representation k G V} {Iθ : V ≃ₗ[k] V}
    (hI : IsTwistedIntertwiner θ ρ Iθ) (g : G) :
    Iθ.symm.toLinearMap ∘ₗ ρ g = ρ (θ g) ∘ₗ Iθ.symm.toLinearMap := by
  ext v
  apply Iθ.injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  have hev := (hI.apply g (Iθ.symm v)).symm
  rwa [LinearEquiv.apply_symm_apply] at hev
/-- Canonical `Representation.Equiv` between `twistedRep θ ρ` and `ρ` induced by `Iθ`. -/
def twistedIntertwinerEquiv {θ : G →* G} {ρ : Representation k G V} {Iθ : V ≃ₗ[k] V}
    (hI : IsTwistedIntertwiner θ ρ Iθ) : (twistedRep θ ρ).Equiv ρ :=
  Representation.Equiv.mk Iθ hI
@[scoped simp] theorem twistedIntertwinerEquiv_apply {θ : G →* G} {ρ : Representation k G V}
    {Iθ : V ≃ₗ[k] V} (hI : IsTwistedIntertwiner θ ρ Iθ) (v : V) :
    twistedIntertwinerEquiv hI v = Iθ v := rfl
/-- A representation $\rho$ is $\theta$-self-consistent if it admits a $\theta$-intertwiner. -/
def IsTwistedSelfConsistent (θ : G →* G) (ρ : Representation k G V) : Prop :=
  ∃ Iθ : V ≃ₗ[k] V, IsTwistedIntertwiner θ ρ Iθ
@[scoped simp] theorem isTwistedSelfConsistent_iff {θ : G →* G} {ρ : Representation k G V} :
    IsTwistedSelfConsistent θ ρ ↔ ∃ Iθ : V ≃ₗ[k] V, IsTwistedIntertwiner θ ρ Iθ := Iff.rfl
/-- Every $\theta$-intertwiner witnesses $\theta$-self-consistency of $\rho$. -/
theorem IsTwistedIntertwiner.isTwistedSelfConsistent {θ : G →* G} {ρ : Representation k G V}
    {Iθ : V ≃ₗ[k] V} (hI : IsTwistedIntertwiner θ ρ Iθ) : IsTwistedSelfConsistent θ ρ :=
  ⟨Iθ, hI⟩
/-- On the trivial representation, `LinearEquiv.refl k V` is a $\theta$-intertwiner. -/
theorem isTwistedIntertwiner_refl_trivial (θ : G →* G) :
    IsTwistedIntertwiner θ (Representation.trivial k G V) (LinearEquiv.refl k V) :=
  fun _ ↦ rfl
/-- The trivial representation is $\theta$-self-consistent for any $\theta : G \to* G$. -/
theorem isTwistedSelfConsistent_trivial (θ : G →* G) :
    IsTwistedSelfConsistent θ (Representation.trivial k G V) :=
  (isTwistedIntertwiner_refl_trivial θ).isTwistedSelfConsistent
/-- The twisted character $\Theta_{\rho,I_\theta}(g) = \mathrm{tr}_k(\rho(g) \circ I_\theta)$. -/
noncomputable def twistedChar (ρ : Representation k G V) (Iθ : V ≃ₗ[k] V) (g : G) : k :=
  LinearMap.trace k V (ρ g ∘ₗ Iθ.toLinearMap)
theorem twistedChar_def (ρ : Representation k G V) (Iθ : V ≃ₗ[k] V) (g : G) :
    twistedChar ρ Iθ g = LinearMap.trace k V (ρ g ∘ₗ Iθ.toLinearMap) := rfl
@[scoped simp] theorem twistedChar_one (ρ : Representation k G V) (Iθ : V ≃ₗ[k] V) :
    twistedChar ρ Iθ 1 = LinearMap.trace k V Iθ.toLinearMap := by
  rw [twistedChar_def, map_one, Module.End.one_eq_id, LinearMap.id_comp]
/-- Reverse twisted-conjugation invariance $\Theta_{\rho,I_\theta}(\theta(h) g h^{-1}) =
\Theta_{\rho,I_\theta}(g)$ valid for arbitrary group homomorphisms $\theta$ and modules $V$. -/
theorem twistedChar_conj_reverse {θ : G →* G} {ρ : Representation k G V} {Iθ : V ≃ₗ[k] V}
    (hI : IsTwistedIntertwiner θ ρ Iθ) (g h : G) :
    twistedChar ρ Iθ (θ h * g * h⁻¹) = twistedChar ρ Iθ g := by
  rw [twistedChar_def, twistedChar_def, map_mul, map_mul]
  have h1 : (ρ (θ h) * ρ g * ρ h⁻¹) ∘ₗ Iθ.toLinearMap =
      ρ (θ h) * (ρ g * ρ h⁻¹ * Iθ.toLinearMap) := by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc]
  rw [h1, LinearMap.trace_mul_comm (R := k) (ρ (θ h)) (ρ g * ρ h⁻¹ * Iθ.toLinearMap)]
  have h2 : (ρ g * ρ h⁻¹ * Iθ.toLinearMap) * ρ (θ h) =
      ρ g ∘ₗ (ρ h⁻¹ ∘ₗ (Iθ.toLinearMap ∘ₗ ρ (θ h))) := by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc]
  have hcancel : ρ h⁻¹ ∘ₗ (ρ h ∘ₗ Iθ.toLinearMap) = Iθ.toLinearMap :=
    LinearMap.ext fun v ↦ ρ.inv_self_apply h (Iθ v)
  rw [h2, hI h, hcancel]
/-- Forward $\theta$-conjugacy invariance of $\Theta_{\rho,I_\theta^{-1}}$ for any $\theta$. -/
theorem twistedChar_symm_twistedConj {θ : G →* G} {ρ : Representation k G V} {Iθ : V ≃ₗ[k] V}
    (hI : IsTwistedIntertwiner θ ρ Iθ) (g h : G) :
    twistedChar ρ Iθ.symm (h * g * (θ h)⁻¹) = twistedChar ρ Iθ.symm g := by
  rw [twistedChar_def, twistedChar_def, map_mul, map_mul]
  have h1 : (ρ h * ρ g * ρ (θ h)⁻¹) ∘ₗ Iθ.symm.toLinearMap =
      ρ h * (ρ g * ρ (θ h)⁻¹ * Iθ.symm.toLinearMap) := by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc]
  rw [h1, LinearMap.trace_mul_comm (R := k) (ρ h) (ρ g * ρ (θ h)⁻¹ * Iθ.symm.toLinearMap)]
  have h2 : (ρ g * ρ (θ h)⁻¹ * Iθ.symm.toLinearMap) * ρ h =
      ρ g ∘ₗ (ρ (θ h)⁻¹ ∘ₗ (Iθ.symm.toLinearMap ∘ₗ ρ h)) := by
    simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc]
  have hcancel : ρ (θ h)⁻¹ ∘ₗ (ρ (θ h) ∘ₗ Iθ.symm.toLinearMap) = Iθ.symm.toLinearMap :=
    LinearMap.ext fun v ↦ ρ.inv_self_apply (θ h) (Iθ.symm v)
  rw [h2, hI.symm_comp h, hcancel]
/-- **Twisted Character Invariance**: when $\theta$ is involutive ($\theta(\theta(h)) = h$),
$\Theta_{\rho,I_\theta}(h g \theta(h)^{-1}) = \Theta_{\rho,I_\theta}(g)$. -/
theorem twistedChar_twistedConj_of_involutive {θ : G →* G} (hθ : Function.Involutive θ)
    {ρ : Representation k G V} {Iθ : V ≃ₗ[k] V}
    (hI : IsTwistedIntertwiner θ ρ Iθ) (g h : G) :
    twistedChar ρ Iθ (h * g * (θ h)⁻¹) = twistedChar ρ Iθ g := by
  have hrep := twistedChar_conj_reverse hI g (θ h)
  rwa [hθ h] at hrep
/-- Constant values of $\Theta_{\rho,I_\theta}$ on $\theta$-conjugacy classes when
$\theta^2 = \mathrm{id}$. -/
theorem twistedChar_eq_of_isTwistedConj {θ : G →* G} (hθ : Function.Involutive θ)
    {ρ : Representation k G V} {Iθ : V ≃ₗ[k] V}
    (hI : IsTwistedIntertwiner θ ρ Iθ) {x y : G} (hxy : IsTwistedConj θ x y) :
    twistedChar ρ Iθ x = twistedChar ρ Iθ y := by
  obtain ⟨h, rfl⟩ := hxy
  exact (twistedChar_twistedConj_of_involutive hθ hI x h).symm
/-- The finitely supported twisted Hecke operator
$\rho(f, I_\theta) = \sum_{g \in \mathrm{supp}(f)} f(g)\,(\rho(g) \circ I_\theta)$. -/
noncomputable def twistedHeckeOp (ρ : Representation k G V) (Iθ : V ≃ₗ[k] V)
    (f : G →₀ k) : Module.End k V :=
  f.sum fun g c ↦ c • (ρ g ∘ₗ Iθ.toLinearMap)
theorem twistedHeckeOp_def (ρ : Representation k G V) (Iθ : V ≃ₗ[k] V) (f : G →₀ k) :
    twistedHeckeOp ρ Iθ f = f.sum fun g c ↦ c • (ρ g ∘ₗ Iθ.toLinearMap) := rfl
@[scoped simp] theorem twistedHeckeOp_zero (ρ : Representation k G V) (Iθ : V ≃ₗ[k] V) :
    twistedHeckeOp ρ Iθ 0 = 0 := by
  rw [twistedHeckeOp_def, Finsupp.sum_zero_index]
@[scoped simp] theorem twistedHeckeOp_single (ρ : Representation k G V) (Iθ : V ≃ₗ[k] V)
    (g : G) (c : k) :
    twistedHeckeOp ρ Iθ (Finsupp.single g c) = c • (ρ g ∘ₗ Iθ.toLinearMap) := by
  rw [twistedHeckeOp_def]
  exact Finsupp.sum_single_index (zero_smul k (ρ g ∘ₗ Iθ.toLinearMap))
/-- **Twisted Hecke Trace Expansion**:
$\mathrm{tr}_k(\rho(f, I_\theta)) = \sum_{g \in f.\mathrm{support}} f(g)\,\Theta(g)$. -/
theorem trace_twistedHeckeOp (ρ : Representation k G V) (Iθ : V ≃ₗ[k] V) (f : G →₀ k) :
    LinearMap.trace k V (twistedHeckeOp ρ Iθ f) = f.sum fun g c ↦ c * twistedChar ρ Iθ g := by
  rw [twistedHeckeOp_def, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_smul, smul_eq_mul, twistedChar_def]

end TwistedCharactersAndSelfDuality

section ConjugateSelfDualityGL

variable {E k V : Type*} [CommRing E] [CommRing k] [AddCommGroup V] [Module k V]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A representation $\rho$ of $\mathrm{GL}_n(E)$ is $(\sigma, J)$-conjugate self-dual if it is
self-consistent with respect to $\theta_{J,\sigma}$ (`twistedAut σ J`). -/
def IsConjugateSelfDual (σ : E ≃+* E) (J : GL n E) (ρ : Representation k (GL n E) V) : Prop :=
  IsTwistedSelfConsistent (twistedAut σ J).toMonoidHom ρ
@[scoped simp] theorem isConjugateSelfDual_iff {σ : E ≃+* E} {J : GL n E}
    {ρ : Representation k (GL n E) V} :
    IsConjugateSelfDual σ J ρ ↔
      ∃ Iθ : V ≃ₗ[k] V, IsTwistedIntertwiner (twistedAut σ J).toMonoidHom ρ Iθ := Iff.rfl
/-- The $1$-dimensional determinant character representation
$\rho_\chi(g)(v) = \chi(\det g) \cdot v$ on $k$ attached to $\chi : E^\times \to* k^\times$. -/
def detCharRep (χ : Eˣ →* kˣ) : Representation k (GL n E) k where
  toFun g := ((χ (Matrix.GeneralLinearGroup.det g) : kˣ) : k) • LinearMap.id
  map_one' := by
    ext
    simp [Module.End.one_eq_id]
  map_mul' a b := by
    ext
    simp [Module.End.mul_eq_comp, mul_comm]
@[scoped simp] theorem detCharRep_apply (χ : Eˣ →* kˣ) (g : GL n E) (x : k) :
    detCharRep χ g x = ((χ (Matrix.GeneralLinearGroup.det g) : kˣ) : k) * x := by
  simp [detCharRep]
/-- Diagonal invertible matrix modifying $I_n$ at entry $i_0$ to a unit $u \in E^\times$. -/
def singleEntryDiagGL (i₀ : n) (u : Eˣ) : GL n E where
  val := Matrix.diagonal fun i ↦ if i = i₀ then (u : E) else 1
  inv := Matrix.diagonal fun i ↦ if i = i₀ then ((u⁻¹ : Eˣ) : E) else 1
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = i₀
      · subst hi
        simp
      · simp [hi]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = i₀
      · subst hi
        simp
      · simp [hi]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
theorem det_singleEntryDiagGL (i₀ : n) (u : Eˣ) :
    Matrix.GeneralLinearGroup.det (singleEntryDiagGL (n := n) i₀ u) = u := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  change (Matrix.diagonal fun i ↦ if i = i₀ then (u : E) else 1).det = (u : E)
  rw [Matrix.det_diagonal, Finset.prod_ite_eq']
  simp
/-- **Determinant Character Norm Obstruction**: over a nontrivial integral domain $k$ and
nonempty finite index set $n$, $\rho_\chi$ is $(\sigma, J)$-conjugate self-dual if and only if
$\chi(u \cdot \sigma(u)) = 1$ for every $u \in E^\times$. -/
theorem isConjugateSelfDual_detCharRep_iff [IsDomain k] [Nonempty n]
    (σ : E ≃+* E) (J : GL n E) (χ : Eˣ →* kˣ) :
    IsConjugateSelfDual σ J (detCharRep (n := n) χ) ↔
      ∀ u : Eˣ, χ (u * Units.map σ.toRingHom.toMonoidHom u) = 1 := by
  constructor
  · rintro ⟨Iθ, hI⟩ u
    obtain ⟨i₀⟩ := ‹Nonempty n›
    let g := singleEntryDiagGL (n := n) i₀ u
    have hc_ne : Iθ 1 ≠ 0 := fun h0 ↦
      one_ne_zero (Iθ.injective (h0.trans (map_zero Iθ).symm))
    have hev := hI.apply g 1
    rw [detCharRep_apply, detCharRep_apply, mul_one] at hev
    have hsmul : Iθ (((χ (Matrix.GeneralLinearGroup.det
        ((twistedAut σ J).toMonoidHom g)) : kˣ) : k)) =
        (((χ (Matrix.GeneralLinearGroup.det
        ((twistedAut σ J).toMonoidHom g)) : kˣ) : k)) * Iθ 1 := by
      simpa only [smul_eq_mul, mul_one] using
        Iθ.map_smul (((χ (Matrix.GeneralLinearGroup.det
          ((twistedAut σ J).toMonoidHom g)) : kˣ) : k)) (1 : k)
    rw [hsmul] at hev
    change (((χ (Matrix.GeneralLinearGroup.det (twistedAut σ J g)) : kˣ) : k)) * Iθ 1 =
      ((χ (Matrix.GeneralLinearGroup.det g) : kˣ) : k) * Iθ 1 at hev
    rw [det_twistedAut, map_inv, det_singleEntryDiagGL] at hev
    let su := Units.map σ.toRingHom.toMonoidHom u
    have hval_eq : (((χ su)⁻¹ : kˣ) : k) = ((χ u : kˣ) : k) := mul_right_cancel₀ hc_ne hev
    have hu_eq : (χ su)⁻¹ = χ u := Units.ext hval_eq
    rw [map_mul, mul_comm (χ u), ← inv_eq_iff_mul_eq_one]
    exact hu_eq
  · intro hnorm
    refine ⟨LinearEquiv.refl k k, fun g ↦ ?_⟩
    ext
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.refl_apply,
      detCharRep_apply, mul_one]
    let u := Matrix.GeneralLinearGroup.det g
    let su := Units.map σ.toRingHom.toMonoidHom u
    have h1 : χ u * χ su = 1 := by
      rw [← map_mul]
      exact hnorm u
    have hinv : (χ su)⁻¹ = χ u := inv_eq_of_mul_eq_one_left h1
    change (((χ (Matrix.GeneralLinearGroup.det (twistedAut σ J g)) : kˣ) : k)) = ((χ u : kˣ) : k)
    rw [det_twistedAut, map_inv]
    exact congrArg Units.val hinv

end ConjugateSelfDualityGL

/-! ### 4. Archimedean Euler–Poincaré Isolation and Labesse Weak Cyclic Base Change -/

section EulerPoincareAndLabesseWeakLift

variable {k Γ : Type*} [CommRing k] [Group Γ]

/-- Alternating Euler–Poincaré Lefschetz trace on a degree-$d$ graded representation $H$. -/
noncomputable def eulerPoincareTrace {d : ℕ} {M : Fin d → Type*}
    [∀ q, AddCommGroup (M q)] [∀ q, Module k (M q)]
    (H : ∀ q : Fin d, Representation k Γ (M q)) (γ : Γ) : k :=
  ∑ q : Fin d, (-1 : k) ^ (q : ℕ) * LinearMap.trace k (M q) (H q γ)
theorem eulerPoincareTrace_def {d : ℕ} {M : Fin d → Type*}
    [∀ q, AddCommGroup (M q)] [∀ q, Module k (M q)]
    (H : ∀ q : Fin d, Representation k Γ (M q)) (γ : Γ) :
    eulerPoincareTrace H γ =
      ∑ q : Fin d, (-1 : k) ^ (q : ℕ) * LinearMap.trace k (M q) (H q γ) := rfl
/-- A graded representation $H$ admits an odd-parity Levi shift if there is a degree bijection
$\tau : \mathrm{Fin}\,d \simeq \mathrm{Fin}\,d$ reversing sign $(-1)^{\tau(q)} = -(-1)^q$ and
intertwining $H_q$ with $H_{\tau(q)}$ at every degree $q$. -/
structure HasOddParityShift {d : ℕ} {M : Fin d → Type*}
    [∀ q, AddCommGroup (M q)] [∀ q, Module k (M q)]
    (H : ∀ q : Fin d, Representation k Γ (M q)) : Type _ where
  /-- Degree-permuting bijection reversing Euler–Poincaré parity. -/
  shift : Fin d ≃ Fin d
  /-- Odd-parity sign reversal $(-1)^{\tau(q)} = -(-1)^q$ at every degree $q$. -/
  sign_shift : ∀ q : Fin d, (-1 : ℤ) ^ (shift q : ℕ) = -((-1 : ℤ) ^ (q : ℕ))
  /-- Representation equivalence $H_q \simeq H_{\tau(q)}$ at every degree $q$. -/
  equivAt : ∀ q : Fin d, (H q).Equiv (H (shift q))
/-- A graded representation $H$ is concentrated in middle degree $q_0$ of positive rank
$m_\mu \ge 1$ if $M_q$ is subsingleton for $q \neq q_0$ and
$M_{q_0} \simeq_k (\mathrm{Fin}\,m_\mu \to k)$. -/
structure IsMiddleDegreeCohomological {d : ℕ} {M : Fin d → Type*}
    [∀ q, AddCommGroup (M q)] [∀ q, Module k (M q)]
    (H : ∀ q : Fin d, Representation k Γ (M q)) (q₀ : Fin d) (mμ : ℕ) : Type _ where
  /-- Strictly positive rank $m_\mu \ge 1$ in middle degree $q_0$. -/
  pos_rank : 1 ≤ mμ
  /-- Vanishing (subsingleton property) of all off-middle degrees $q \neq q_0$. -/
  subsingleton_of_ne : ∀ q : Fin d, q ≠ q₀ → Subsingleton (M q)
  /-- $k$-linear isomorphism identifying $M_{q_0}$ with $\mathrm{Fin}\,m_\mu \to k$. -/
  middleEquiv : M q₀ ≃ₗ[k] (Fin mμ → k)
/-- **Parabolic Euler–Poincaré Vanishing**: over any integral domain $k$ with $2 \neq 0$, an
odd-parity Levi shift forces $\chi_{\mathrm{EP}}(H, \gamma) = 0$ for every $\gamma \in \Gamma$. -/
theorem eulerPoincareTrace_eq_zero_of_oddParityShift [IsDomain k] (h2 : (2 : k) ≠ 0)
    {d : ℕ} {M : Fin d → Type*} [∀ q, AddCommGroup (M q)] [∀ q, Module k (M q)]
    {H : ∀ q : Fin d, Representation k Γ (M q)}
    (hodd : Nonempty (HasOddParityShift H)) (γ : Γ) :
    eulerPoincareTrace H γ = 0 := by
  obtain ⟨⟨τ, hsign, e⟩⟩ := hodd
  have htr_eq : ∀ q : Fin d, LinearMap.trace k (M (τ q)) (H (τ q) γ) =
      LinearMap.trace k (M q) (H q γ) := fun q ↦ by
    have hconj : (e q).toLinearEquiv.conj (H q γ) = H (τ q) γ := by
      ext v
      have he := Representation.IntertwiningMap.isIntertwining _ _
        (e q).toIntertwiningMap γ ((e q).toLinearEquiv.symm v)
      change (e q).toLinearEquiv (H q γ ((e q).toLinearEquiv.symm v)) = H (τ q) γ v
      change (e q).toLinearEquiv (H q γ ((e q).toLinearEquiv.symm v)) =
        H (τ q) γ ((e q).toLinearEquiv ((e q).toLinearEquiv.symm v)) at he
      rwa [(e q).toLinearEquiv.apply_symm_apply v] at he
    rw [← hconj, LinearMap.trace_conj']
  have hsign_k : ∀ q : Fin d, (-1 : k) ^ (τ q : ℕ) = -((-1 : k) ^ (q : ℕ)) := fun q ↦ by
    have hcast := congrArg (Int.cast (R := k)) (hsign q)
    simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one] using hcast
  have hself_neg : eulerPoincareTrace H γ = -eulerPoincareTrace H γ := by
    calc
      eulerPoincareTrace H γ
          = ∑ q : Fin d, (-1 : k) ^ (τ q : ℕ) * LinearMap.trace k (M (τ q)) (H (τ q) γ) :=
        (Equiv.sum_comp τ fun q ↦ (-1 : k) ^ (q : ℕ) * LinearMap.trace k (M q) (H q γ)).symm
      _ = ∑ q : Fin d, -((-1 : k) ^ (q : ℕ) * LinearMap.trace k (M q) (H q γ)) := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [hsign_k q, htr_eq q, neg_mul]
      _ = -eulerPoincareTrace H γ := by rw [Finset.sum_neg_distrib, eulerPoincareTrace_def]
  have htwo : (2 : k) * eulerPoincareTrace H γ = 0 := by
    calc
      (2 : k) * eulerPoincareTrace H γ
          = eulerPoincareTrace H γ + eulerPoincareTrace H γ := two_mul _
      _ = eulerPoincareTrace H γ + (-eulerPoincareTrace H γ) :=
        congrArg (fun x ↦ eulerPoincareTrace H γ + x) hself_neg
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp htwo).resolve_left h2
private lemma trace_eq_zero_of_subsingleton {M₀ : Type*} [AddCommGroup M₀] [Module k M₀]
    (hsub : Subsingleton M₀) (f : M₀ →ₗ[k] M₀) : LinearMap.trace k M₀ f = 0 := by
  have hf0 : f = 0 := by
    ext x
    exact @Subsingleton.elim M₀ hsub (f x) 0
  rw [hf0, map_zero]
/-- Trace of the identity map on $\mathrm{Fin}\,m \to k$ equals $(m : k)$. -/
theorem trace_id_finFun (m : ℕ) : LinearMap.trace k (Fin m → k) LinearMap.id = (m : k) := by
  have hid : (1 : Matrix (Fin m) (Fin m) k).toLin' = (LinearMap.id : (Fin m → k) →ₗ[k] _) :=
    Matrix.toLin'_one
  rw [← hid, Matrix.trace_toLin'_eq, Matrix.trace_one, Fintype.card_fin]
/-- **Middle-Degree Euler–Poincaré Evaluation**: $\chi_{\mathrm{EP}}(H, 1) = (-1)^{q_0}\,m_\mu$. -/
theorem eulerPoincareTrace_middleDegree_one {d : ℕ} {M : Fin d → Type*}
    [∀ q, AddCommGroup (M q)] [∀ q, Module k (M q)]
    {H : ∀ q : Fin d, Representation k Γ (M q)} {q₀ : Fin d} {mμ : ℕ}
    (hmid : IsMiddleDegreeCohomological H q₀ mμ) :
    eulerPoincareTrace H 1 = (-1 : k) ^ (q₀ : ℕ) * (mμ : k) := by
  rw [eulerPoincareTrace_def, Finset.sum_eq_single q₀]
  · rw [map_one, Module.End.one_eq_id]
    have hconj : hmid.middleEquiv.conj (LinearMap.id : M q₀ →ₗ[k] M q₀) = LinearMap.id := by
      ext v
      simp [LinearEquiv.conj_apply]
    have htr := LinearMap.trace_conj' (LinearMap.id : M q₀ →ₗ[k] M q₀) hmid.middleEquiv
    rw [hconj, trace_id_finFun] at htr
    rw [← htr]
  · intro q _ hne
    rw [trace_eq_zero_of_subsingleton (hmid.subsingleton_of_ne q hne), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ q₀) hnot
/-- **Regular Cohomological Non-Vanishing**: over characteristic-$0$ domains,
$\chi_{\mathrm{EP}}(H, 1) \neq 0$ when $H$ is concentrated in degree $q_0$ of rank $m_\mu \ge 1$. -/
theorem eulerPoincareTrace_middleDegree_ne_zero [NoZeroDivisors k] [CharZero k]
    {d : ℕ} {M : Fin d → Type*} [∀ q, AddCommGroup (M q)] [∀ q, Module k (M q)]
    {H : ∀ q : Fin d, Representation k Γ (M q)} {q₀ : Fin d} {mμ : ℕ}
    (hmid : IsMiddleDegreeCohomological H q₀ mμ) :
    eulerPoincareTrace H 1 ≠ 0 := by
  rw [eulerPoincareTrace_middleDegree_one hmid]
  apply mul_ne_zero
  · exact pow_ne_zero (q₀ : ℕ) (neg_ne_zero.mpr one_ne_zero)
  · exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hmid.pos_rank)
/-- Unramified family $F : \mathcal{V} \to \mathrm{GL}_n(k)$ is a **weak cyclic base change
outside $S$** of $A : \mathcal{V} \to \mathrm{GL}_n(k)$ relative to $(\hat{\theta}, \ell)$ if all
positive Frobenius power traces agree away from $S$. -/
def IsWeakCyclicBaseChange {𝒱 n : Type*} [Fintype n] [DecidableEq n]
    (S : Finset 𝒱) (θ_dual : GL n k →* GL n k) (ℓ : ℕ) (A F : 𝒱 → GL n k) : Prop :=
  ∀ v : 𝒱, v ∉ S → ∀ m : ℕ, 1 ≤ m →
    ((F v).val ^ m).trace = ((cyclicNorm θ_dual ℓ (A v)).val ^ m).trace
theorem isWeakCyclicBaseChange_def {𝒱 n : Type*} [Fintype n] [DecidableEq n]
    (S : Finset 𝒱) (θ_dual : GL n k →* GL n k) (ℓ : ℕ) (A F : 𝒱 → GL n k) :
    IsWeakCyclicBaseChange S θ_dual ℓ A F =
      (∀ v : 𝒱, v ∉ S → ∀ m : ℕ, 1 ≤ m →
        ((F v).val ^ m).trace = ((cyclicNorm θ_dual ℓ (A v)).val ^ m).trace) := rfl
@[scoped simp] theorem isWeakCyclicBaseChange_iff {𝒱 n : Type*} [Fintype n] [DecidableEq n]
    {S : Finset 𝒱} {θ_dual : GL n k →* GL n k} {ℓ : ℕ} {A F : 𝒱 → GL n k} :
    IsWeakCyclicBaseChange S θ_dual ℓ A F ↔
      ∀ v : 𝒱, v ∉ S → ∀ m : ℕ, 1 ≤ m →
        ((F v).val ^ m).trace = ((cyclicNorm θ_dual ℓ (A v)).val ^ m).trace := Iff.rfl
/-- **Labesse Stabilized Euler–Poincaré Isolation and Weak Cyclic Base Change Theorem**:
when Euler–Poincaré-weighted spectral traces match the cyclic norm transfer away from $S$,
parabolic constituents ($i \neq i_0$) vanish and $F(i_0)$ is isolated as a weak cyclic base
change of $A$ outside $S$. -/
theorem labesse_stabilized_weak_base_change {K : Type*} [Field K] [CharZero K]
    {ι 𝒱 n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {d : ℕ} {M : ι → Fin d → Type*} [∀ i q, AddCommGroup (M i q)] [∀ i q, Module K (M i q)]
    (H : ∀ i : ι, ∀ q : Fin d, Representation K Γ (M i q))
    (i₀ : ι) {q₀ : Fin d} {mμ : ℕ} (hreg : IsMiddleDegreeCohomological (H i₀) q₀ mμ)
    (hpar : ∀ i : ι, i ≠ i₀ → Nonempty (HasOddParityShift (H i)))
    {c : ι → K} (hc₀ : c i₀ ≠ 0) (S : Finset 𝒱) (θ_dual : GL n K →* GL n K) (ℓ : ℕ)
    (A : 𝒱 → GL n K) (F : ι → 𝒱 → GL n K)
    (hstab : ∀ v : 𝒱, v ∉ S → ∀ m : ℕ, 1 ≤ m →
      (∑ i : ι, c i * eulerPoincareTrace (H i) 1 * (((F i v).val ^ m).trace)) =
        c i₀ * eulerPoincareTrace (H i₀) 1 * (((cyclicNorm θ_dual ℓ (A v)).val ^ m).trace)) :
    IsWeakCyclicBaseChange S θ_dual ℓ A (F i₀) := by
  classical
  intro v hv m hm
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hsum : (∑ i : ι, c i * eulerPoincareTrace (H i) 1 * (((F i v).val ^ m).trace)) =
      c i₀ * eulerPoincareTrace (H i₀) 1 * (((F i₀ v).val ^ m).trace) := by
    refine Finset.sum_eq_single i₀ (fun i _ hne ↦ ?_) (fun hnot ↦ absurd (Finset.mem_univ i₀) hnot)
    rw [eulerPoincareTrace_eq_zero_of_oddParityShift h2 (hpar i hne) 1, mul_zero, zero_mul]
  have heq := hsum.symm.trans (hstab v hv m hm)
  have hfactor : c i₀ * eulerPoincareTrace (H i₀) 1 ≠ 0 :=
    mul_ne_zero hc₀ (eulerPoincareTrace_middleDegree_ne_zero hreg)
  exact mul_left_cancel₀ hfactor heq
/-- Any two weak cyclic base changes of $A$ outside $S$ have identical Frobenius power traces
at all places $v \notin S$ and degrees $m \ge 1$. -/
theorem weakCyclicBaseChange_unique_traces {𝒱 n : Type*} [Fintype n] [DecidableEq n]
    {S : Finset 𝒱} {θ_dual : GL n k →* GL n k} {ℓ : ℕ} {A F₁ F₂ : 𝒱 → GL n k}
    (h₁ : IsWeakCyclicBaseChange S θ_dual ℓ A F₁)
    (h₂ : IsWeakCyclicBaseChange S θ_dual ℓ A F₂)
    {v : 𝒱} (hv : v ∉ S) {m : ℕ} (hm : 1 ≤ m) :
    ((F₁ v).val ^ m).trace = ((F₂ v).val ^ m).trace :=
  (h₁ v hv m hm).trans (h₂ v hv m hm).symm
/-- **Unramified Conjugate Self-Duality of Weak Base Change**: when
$\hat{\theta} = \theta_{J,\mathrm{id}}$ satisfies $\hat{\theta}^{[\ell]} = \mathrm{id}$, any weak
lift $F$ satisfies $\mathrm{tr}(F_v^m) = \mathrm{tr}(N_{\hat{\theta},\ell}(A_v)^{-m})$
outside $S$. -/
theorem weakCyclicBaseChange_conjugateSelfDual_traces {𝒱 n : Type*} [Fintype n] [DecidableEq n]
    {S : Finset 𝒱} {J : GL n k} {ℓ : ℕ}
    (hθ : ∀ g : GL n k, ((twistedAut (RingEquiv.refl k) J).toMonoidHom)^[ℓ] g = g)
    {A F : 𝒱 → GL n k}
    (hF : IsWeakCyclicBaseChange S (twistedAut (RingEquiv.refl k) J).toMonoidHom ℓ A F)
    {v : 𝒱} (hv : v ∉ S) {m : ℕ} (hm : 1 ≤ m) :
    ((F v).val ^ m).trace =
      (((cyclicNorm (twistedAut (RingEquiv.refl k) J).toMonoidHom ℓ (A v))⁻¹).val ^ m).trace :=
  (hF v hv m hm).trans (pow_trace_cyclicNorm_twistedAut_inv hθ (A v) m)

end EulerPoincareAndLabesseWeakLift

/-! ### 5. Diagonal Satake Parameters and Reverse $L$-Polynomials -/

section SatakePolynomials

variable {k : Type*} [CommRing k] {n : Type*} [Fintype n] [DecidableEq n]

/-- Diagonal invertible Satake matrix $\mathrm{diag}(\alpha) \in \mathrm{GL}_n(k)$ attached to an
eigenvalue tuple $\alpha : n \to k^\times$. -/
def diagSatakeGL (α : n → kˣ) : GL n k where
  val := Matrix.diagonal fun j ↦ (α j : k)
  inv := Matrix.diagonal fun j ↦ ((α j)⁻¹ : kˣ)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
@[scoped simp] theorem diagSatakeGL_val (α : n → kˣ) :
    (diagSatakeGL α).val = Matrix.diagonal fun j ↦ (α j : k) := rfl
@[scoped simp] theorem diagSatakeGL_inv_val (α : n → kˣ) :
    ((diagSatakeGL α)⁻¹).val = Matrix.diagonal fun j ↦ (((α j)⁻¹ : kˣ) : k) := rfl
/-- Power-trace formula $\mathrm{tr}(\mathrm{diag}(\alpha)^m) = \sum_{j \in n} \alpha(j)^m$. -/
theorem trace_pow_diagSatakeGL (α : n → kˣ) (m : ℕ) :
    ((diagSatakeGL α).val ^ m).trace = ∑ j : n, ((α j : k) ^ m) := by
  rw [diagSatakeGL_val, Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl
/-- Inverse power-trace formula $\mathrm{tr}(\mathrm{diag}(\alpha)^{-m}) =
\sum_{j \in n} \alpha(j)^{-m}$. -/
theorem trace_inv_pow_diagSatakeGL (α : n → kˣ) (m : ℕ) :
    (((diagSatakeGL α)⁻¹).val ^ m).trace = ∑ j : n, ((((α j)⁻¹ : kˣ) : k) ^ m) := by
  rw [diagSatakeGL_inv_val, Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl
/-- Evaluation character on $\mathrm{Multiplicative}(n \to \mathbb{Z})$ sending
$w \mapsto \prod_j \alpha(j)^{w(j)}$. -/
def coweightEvalChar (α : n → kˣ) : Multiplicative (n → ℤ) →* kˣ where
  toFun w := ∏ j : n, (α j) ^ (w.toAdd j)
  map_one' := by simp
  map_mul' u v := by
    change (∏ j : n, (α j) ^ ((u * v).toAdd j)) =
      (∏ j : n, (α j) ^ (u.toAdd j)) * (∏ j : n, (α j) ^ (v.toAdd j))
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [toAdd_mul, Pi.add_apply]
    group
/-- Standard $j$-th basis coweight in $\mathrm{Multiplicative}(n \to \mathbb{Z})$. -/
def stdBasisCoweight (j : n) : Multiplicative (n → ℤ) :=
  Multiplicative.ofAdd (Pi.single (M := fun _ : n ↦ ℤ) j 1)
@[scoped simp] theorem coweightEvalChar_stdBasisCoweight (α : n → kˣ) (j : n) :
    coweightEvalChar α (stdBasisCoweight j) = α j := by
  change (∏ i : n, (α i) ^ ((Pi.single (M := fun _ : n ↦ ℤ) j 1) i)) = α j
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij, zpow_zero]
  · intro hnot
    exact absurd (Finset.mem_univ j) hnot
/-- **Satake Inverse $L$-Polynomial Matching**: `HeckeCosetModule.satakeInvLPoly` on standard
coweights agrees with $\det(I_n - X \cdot \mathrm{diag}(\alpha))$. -/
theorem diagSatakeInvLPoly_eq (α : n → kˣ) :
    HeckeCosetModule.satakeInvLPoly (coweightEvalChar α) stdBasisCoweight =
      ((1 : Matrix n n k[X]) -
        (Polynomial.X : k[X]) • ((diagSatakeGL α).val.map (Polynomial.C : k →+* k[X]))).det := by
  rw [HeckeCosetModule.satakeInvLPoly_def]
  have hdiag :
      (1 : Matrix n n k[X]) -
        (Polynomial.X : k[X]) • ((diagSatakeGL α).val.map (Polynomial.C : k →+* k[X])) =
      Matrix.diagonal fun j ↦ (1 - Polynomial.C (α j : k) * Polynomial.X) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases h : i = j
    · subst h
      rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
        diagSatakeGL_val, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
        smul_eq_mul, mul_comm]
    · have h1 : (1 : Matrix n n k[X]) i j = 0 := Matrix.one_apply_ne h
      have h2 : (diagSatakeGL α).val i j = 0 :=
        Matrix.diagonal_apply_ne (fun m : n ↦ (α m : k)) h
      have h3 :
          Matrix.diagonal (fun m : n ↦ 1 - Polynomial.C (α m : k) * Polynomial.X) i j = 0 :=
        Matrix.diagonal_apply_ne (fun m : n ↦ 1 - Polynomial.C (α m : k) * Polynomial.X) h
      rw [Matrix.sub_apply, h1, Matrix.smul_apply, Matrix.map_apply, h2, map_zero, smul_zero,
        sub_zero, h3]
  rw [hdiag, Matrix.det_diagonal]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [coweightEvalChar_stdBasisCoweight]
/-- Pointwise conjugacy away from $S$ implies both `IsWeakCyclicBaseChange` and equality of
characteristic polynomials outside $S$. -/
theorem isWeakCyclicBaseChange_of_charpoly_eq {𝒱 : Type*}
    (S : Finset 𝒱) (θ_dual : GL n k →* GL n k) (ℓ : ℕ) {A F : 𝒱 → GL n k}
    (hconj : ∀ v : 𝒱, v ∉ S → IsConj (F v) (cyclicNorm θ_dual ℓ (A v))) :
    IsWeakCyclicBaseChange S θ_dual ℓ A F ∧
      ∀ v : 𝒱, v ∉ S → (F v).val.charpoly = (cyclicNorm θ_dual ℓ (A v)).val.charpoly :=
  ⟨fun v hv m _ ↦ pow_trace_eq_of_isConj_gl (hconj v hv) m,
    fun v hv ↦ charpoly_eq_of_isConj_gl (hconj v hv)⟩

end SatakePolynomials

/-! ### 6. Explicit Arithmetic Constructions over $\mathbb{Z}[i]$ and $\mathbb{Q}$, and Sharpness -/

section ExplicitConstructionsAndSharpness

lemma finTwoMatExt {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  refine Matrix.ext fun r s ↦ ?_
  fin_cases r
  · fin_cases s
    · exact h00
    · exact h01
  · fin_cases s
    · exact h10
    · exact h11
/-- Complex conjugation $\sigma(a + b\sqrt{-1}) = a - b\sqrt{-1}$ on $\mathbb{Z}[\sqrt{-1}]$. -/
def gaussianConjEquiv : Zsqrtd (-1) ≃+* Zsqrtd (-1) where
  toFun z := ⟨z.re, -z.im⟩
  invFun z := ⟨z.re, -z.im⟩
  left_inv z := Zsqrtd.ext rfl (neg_neg z.im)
  right_inv z := Zsqrtd.ext rfl (neg_neg z.im)
  map_mul' z w := Zsqrtd.ext (by simp) (by simp [mul_neg, neg_mul, neg_add_rev, add_comm])
  map_add' z w := Zsqrtd.ext rfl (neg_add z.im w.im)
@[scoped simp] theorem gaussianConjEquiv_re (z : Zsqrtd (-1)) :
    (gaussianConjEquiv z).re = z.re := rfl
@[scoped simp] theorem gaussianConjEquiv_im (z : Zsqrtd (-1)) :
    (gaussianConjEquiv z).im = -z.im := rfl
theorem gaussianConjEquiv_involutive : Function.Involutive gaussianConjEquiv :=
  fun z ↦ Zsqrtd.ext rfl (neg_neg z.im)
/-- The imaginary unit $i = \sqrt{-1}$ in $(\mathbb{Z}[\sqrt{-1}])^\times$. -/
def gaussianImagUnit : (Zsqrtd (-1))ˣ :=
  ⟨⟨0, 1⟩, ⟨0, -1⟩, Zsqrtd.ext (by decide) (by decide), Zsqrtd.ext (by decide) (by decide)⟩
/-- **Ground Producer 1 for `IsSigmaHermitian` & `unitarySubgroup`**: rank-$1$ identity
Hermitian form $J_1 = (1) \in \mathrm{GL}_1(\mathbb{Z}[i])$. -/
def rankOneHermitianForm : GL (Fin 1) (Zsqrtd (-1)) := 1
theorem isSigmaHermitian_rankOneHermitianForm :
    IsSigmaHermitian gaussianConjEquiv rankOneHermitianForm.val :=
  isSigmaHermitian_one gaussianConjEquiv
/-- Nontrivial order-$4$ unitary element $u_1 = (i) \in U(J_1, \sigma)$. -/
def rankOneUnitaryElem : GL (Fin 1) (Zsqrtd (-1)) := singleEntryDiagGL 0 gaussianImagUnit
theorem rankOneUnitaryElem_mem_unitarySubgroup :
    rankOneUnitaryElem ∈ unitarySubgroup gaussianConjEquiv rankOneHermitianForm := by
  rw [mem_unitarySubgroup_iff]
  refine Matrix.ext fun r s ↦ ?_
  fin_cases r
  fin_cases s
  exact Zsqrtd.ext (by decide) (by decide)
theorem rankOneUnitaryElem_ne_one : rankOneUnitaryElem ≠ 1 := by
  intro h
  have hval : rankOneUnitaryElem.val = (1 : Matrix (Fin 1) (Fin 1) (Zsqrtd (-1))) :=
    congrArg Units.val h
  have h00 := congrArg Zsqrtd.im (congrFun (congrFun hval 0) 0)
  revert h00
  decide
/-- **Ground Producer 2 for `IsSigmaHermitian` & `unitarySubgroup`**: off-diagonal rank-$2$
Hermitian matrix $J_2 = \begin{psmallmatrix} 0 & i \\ -i & 0 \end{psmallmatrix}$. -/
def rankTwoSkewDiagMatrix : Matrix (Fin 2) (Fin 2) (Zsqrtd (-1)) :=
  Matrix.of ![![⟨0, 0⟩, ⟨0, 1⟩], ![⟨0, -1⟩, ⟨0, 0⟩]]
lemma rankTwoSkewDiagMatrix_mul_self : rankTwoSkewDiagMatrix * rankTwoSkewDiagMatrix = 1 :=
  finTwoMatExt (Zsqrtd.ext (by decide) (by decide)) (Zsqrtd.ext (by decide) (by decide))
    (Zsqrtd.ext (by decide) (by decide)) (Zsqrtd.ext (by decide) (by decide))
/-- Invertible off-diagonal rank-$2$ Hermitian matrix $J_2 \in \mathrm{GL}_2(\mathbb{Z}[i])$. -/
def rankTwoSkewDiagHermitianForm : GL (Fin 2) (Zsqrtd (-1)) :=
  ⟨rankTwoSkewDiagMatrix, rankTwoSkewDiagMatrix,
    rankTwoSkewDiagMatrix_mul_self, rankTwoSkewDiagMatrix_mul_self⟩
theorem isSigmaHermitian_rankTwoSkewDiagHermitianForm :
    IsSigmaHermitian gaussianConjEquiv rankTwoSkewDiagHermitianForm.val :=
  finTwoMatExt (Zsqrtd.ext rfl (by decide)) (Zsqrtd.ext rfl (by decide))
    (Zsqrtd.ext rfl (by decide)) (Zsqrtd.ext rfl (by decide))
/-- Unipotent unitary element $g_2 = \begin{psmallmatrix} 1 & 1 \\ 0 & 1 \end{psmallmatrix} \in
U(J_2, \sigma)$. -/
def rankTwoUnipotentUnitaryElem : GL (Fin 2) (Zsqrtd (-1)) :=
  ⟨Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, -1], ![0, 1]],
    finTwoMatExt (Zsqrtd.ext (by decide) (by decide)) (Zsqrtd.ext (by decide) (by decide))
      (Zsqrtd.ext (by decide) (by decide)) (Zsqrtd.ext (by decide) (by decide)),
    finTwoMatExt (Zsqrtd.ext (by decide) (by decide)) (Zsqrtd.ext (by decide) (by decide))
      (Zsqrtd.ext (by decide) (by decide)) (Zsqrtd.ext (by decide) (by decide))⟩
theorem rankTwoUnipotentUnitaryElem_mem :
    rankTwoUnipotentUnitaryElem ∈
      unitarySubgroup gaussianConjEquiv rankTwoSkewDiagHermitianForm := by
  rw [mem_unitarySubgroup_iff]
  exact finTwoMatExt (Zsqrtd.ext (by decide) (by decide)) (Zsqrtd.ext (by decide) (by decide))
    (Zsqrtd.ext (by decide) (by decide)) (Zsqrtd.ext (by decide) (by decide))
/-- Non-unitary element $h_2 = \begin{psmallmatrix} 1 & i \\ 0 & 1 \end{psmallmatrix} \in
\mathrm{GL}_2(\mathbb{Z}[i]) \setminus U(J_2, \sigma)$ witnessing $\theta_{J_2,\sigma} \neq 1$. -/
def rankTwoNonUnitaryElem : GL (Fin 2) (Zsqrtd (-1)) :=
  ⟨Matrix.of ![![1, ⟨0, 1⟩], ![0, 1]], Matrix.of ![![1, ⟨0, -1⟩], ![0, 1]],
    finTwoMatExt (Zsqrtd.ext (by decide) (by decide)) (Zsqrtd.ext (by decide) (by decide))
      (Zsqrtd.ext (by decide) (by decide)) (Zsqrtd.ext (by decide) (by decide)),
    finTwoMatExt (Zsqrtd.ext (by decide) (by decide)) (Zsqrtd.ext (by decide) (by decide))
      (Zsqrtd.ext (by decide) (by decide)) (Zsqrtd.ext (by decide) (by decide))⟩
theorem rankTwoNonUnitaryElem_not_mem :
    rankTwoNonUnitaryElem ∉
      unitarySubgroup gaussianConjEquiv rankTwoSkewDiagHermitianForm := by
  intro h
  have hre := congrArg Zsqrtd.re (congrFun (congrFun h 0) 0)
  revert hre
  decide
/-- Ground Producer 1 for `IsMiddleDegreeCohomological`: degree-$1$ rank-$1$ complex. -/
def rankOneMiddleComplex : ∀ _ : Fin 1, Representation ℚ (Multiplicative ℤ) (Fin 1 → ℚ) :=
  fun _ ↦ Representation.trivial ℚ (Multiplicative ℤ) (Fin 1 → ℚ)
/-- Middle-degree cohomological structure on `rankOneMiddleComplex`. -/
def rankOneMiddleCohomological :
    IsMiddleDegreeCohomological rankOneMiddleComplex 0 1 :=
  ⟨le_rfl, fun q hq ↦ absurd (Subsingleton.elim q 0) hq, LinearEquiv.refl ℚ (Fin 1 → ℚ)⟩
/-- Dimension map `(0, 2, 0)` for a degree-$3$ middle-degree rank-$2$ complex. -/
def rankTwoMiddleDim : Fin 3 → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 0
/-- Ground Producer 2 for `IsMiddleDegreeCohomological`: degree-$3$ ($q_0 = 1$) rank-$2$
cohomological family over $\mathbb{Q}$ with $\chi_{\mathrm{EP}} = -2$. -/
def rankTwoMiddleComplex :
    ∀ q : Fin 3, Representation ℚ (Multiplicative ℤ) (Fin (rankTwoMiddleDim q) → ℚ) :=
  fun q ↦ Representation.trivial ℚ (Multiplicative ℤ) (Fin (rankTwoMiddleDim q) → ℚ)
/-- Middle-degree cohomological structure on `rankTwoMiddleComplex` ($q_0 = 1, m_\mu = 2$). -/
def rankTwoMiddleCohomological :
    IsMiddleDegreeCohomological rankTwoMiddleComplex 1 2 where
  pos_rank := by omega
  subsingleton_of_ne q hq := by
    fin_cases q
    · exact inferInstanceAs (Subsingleton (Fin 0 → ℚ))
    · exact absurd rfl hq
    · exact inferInstanceAs (Subsingleton (Fin 0 → ℚ))
  middleEquiv := LinearEquiv.refl ℚ (Fin 2 → ℚ)
/-- **Ground Producer 1 for `IsTwistedIntertwiner` & `IsTwistedSelfConsistent`**: the nontrivial
sign-determinant representation $\det : \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{Q}^\times$ satisfies
$u^2 = 1$ on $\mathbb{Z}^\times$ and is intertwined by `LinearEquiv.refl ℚ ℚ`. -/
theorem isTwistedIntertwiner_intDetSignRep :
    IsTwistedIntertwiner (twistedAut (RingEquiv.refl ℤ) (1 : GL (Fin 2) ℤ)).toMonoidHom
      (detCharRep (n := Fin 2) (Units.map (Int.castRingHom ℚ).toMonoidHom))
      (LinearEquiv.refl ℚ ℚ) := by
  intro g
  ext
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.refl_apply,
    detCharRep_apply, mul_one]
  let u : ℤˣ := Matrix.GeneralLinearGroup.det g
  have hinv : u⁻¹ = u := inv_eq_of_mul_eq_one_left (Int.units_mul_self u)
  change (((Units.map (Int.castRingHom ℚ).toMonoidHom
    (Matrix.GeneralLinearGroup.det (twistedAut (RingEquiv.refl ℤ) 1 g)) : ℚˣ) : ℚ)) =
    ((Units.map (Int.castRingHom ℚ).toMonoidHom u : ℚˣ) : ℚ)
  rw [det_twistedAut]
  change (((Units.map (Int.castRingHom ℚ).toMonoidHom u⁻¹ : ℚˣ) : ℚ)) =
    ((Units.map (Int.castRingHom ℚ).toMonoidHom u : ℚˣ) : ℚ)
  rw [hinv]
theorem isTwistedSelfConsistent_intDetSignRep :
    IsTwistedSelfConsistent (twistedAut (RingEquiv.refl ℤ) (1 : GL (Fin 2) ℤ)).toMonoidHom
      (detCharRep (n := Fin 2) (Units.map (Int.castRingHom ℚ).toMonoidHom)) :=
  isTwistedIntertwiner_intDetSignRep.isTwistedSelfConsistent
/-- Non-identity coordinate swap $(x_0, x_1) \mapsto (x_1, x_0)$ on $\mathbb{Q}^2$. -/
def coordSwapEquivQ : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearEquiv.funCongrLeft ℚ ℚ (Equiv.swap (0 : Fin 2) 1)
/-- Non-trivial permutation representation $(\sigma \cdot x)_i = x(\sigma^{-1}(i))$ on
$\mathbb{Q}^2$. -/
def permTwoRepQ : Representation ℚ (Equiv.Perm (Fin 2)) (Fin 2 → ℚ) where
  toFun σ := (LinearEquiv.funCongrLeft ℚ ℚ σ⁻¹).toLinearMap
  map_one' := LinearMap.ext fun _ ↦ rfl
  map_mul' _ _ := LinearMap.ext fun _ ↦ rfl
/-- **Ground Producer 2 for `IsTwistedIntertwiner` & `IsTwistedSelfConsistent`**: non-identity
`coordSwapEquivQ` intertwines `permTwoRepQ` along conjugation by `Equiv.swap 0 1`. -/
theorem isTwistedIntertwiner_permTwoRepQ :
    let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let θ := (MulAut.conj s).toMonoidHom
    IsTwistedIntertwiner θ permTwoRepQ coordSwapEquivQ ∧
      IsTwistedSelfConsistent θ permTwoRepQ ∧
      coordSwapEquivQ ≠ LinearEquiv.refl ℚ (Fin 2 → ℚ) := by
  intro s θ
  have hI : IsTwistedIntertwiner θ permTwoRepQ coordSwapEquivQ := fun σ ↦
    LinearMap.ext fun x ↦ funext fun i ↦ congrArg x <| by
      change ((s * σ * s⁻¹)⁻¹) (s i) = s (σ⁻¹ i)
      rw [← Equiv.Perm.mul_apply, DivisionMonoid.mul_inv_rev, DivisionMonoid.mul_inv_rev,
        inv_inv, mul_assoc, inv_mul_cancel_right, Equiv.Perm.mul_apply]
  refine ⟨hI, hI.isTwistedSelfConsistent, fun heq ↦ ?_⟩
  have h0 := congrFun (LinearEquiv.congr_fun heq ![1, 0]) 0
  norm_num [coordSwapEquivQ] at h0
/-- Ground Producer 1 for `HasOddParityShift`: degree-$2$ Levi-shift complex over $\mathbb{Q}$. -/
def degTwoParabolicComplex (m : ℕ) :
    ∀ _ : Fin 2, Representation ℚ (Multiplicative ℤ) (Fin m → ℚ) :=
  fun _ ↦ Representation.trivial ℚ (Multiplicative ℤ) (Fin m → ℚ)
/-- Odd-parity Levi shift on `degTwoParabolicComplex m` swapping degrees $0$ and $1$. -/
def degTwoParabolicShift (m : ℕ) :
    HasOddParityShift (degTwoParabolicComplex m) where
  shift := Equiv.swap 0 1
  sign_shift q := by
    fin_cases q
    · decide
    · decide
  equivAt _ := Representation.Equiv.refl _
/-- Ground Producer 2 for `HasOddParityShift`: degree-$4$ split-torus complex over $\mathbb{Q}$. -/
def degFourParabolicComplex :
    ∀ _ : Fin 4, Representation ℚ (Multiplicative ℤ) (Fin 2 → ℚ) :=
  fun _ ↦ Representation.trivial ℚ (Multiplicative ℤ) (Fin 2 → ℚ)
/-- Odd-parity Levi shift on `degFourParabolicComplex` swapping $(0 \leftrightarrow 1)$ and
$(2 \leftrightarrow 3)$. -/
def degFourParabolicShift :
    HasOddParityShift degFourParabolicComplex where
  shift := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
  sign_shift q := by
    fin_cases q
    · decide
    · decide
    · decide
    · decide
  equivAt _ := Representation.Equiv.refl _
/-- **Ground Synthesis 1 (`rankOneCohomologicalLift`)**: concrete `0`-axiom rank-$1$ unitary,
cohomological, conjugate-self-dual, and weak cyclic base-change construction. -/
theorem rankOneCohomologicalLift :
    IsSigmaHermitian gaussianConjEquiv rankOneHermitianForm.val ∧
      rankOneUnitaryElem ∈ unitarySubgroup gaussianConjEquiv rankOneHermitianForm ∧
      rankOneUnitaryElem ≠ 1 ∧
      eulerPoincareTrace rankOneMiddleComplex 1 = (1 : ℚ) ∧
      IsConjugateSelfDual (RingEquiv.refl ℚ) (1 : GL (Fin 1) ℚ)
        (Representation.trivial ℚ (GL (Fin 1) ℚ) ℚ) ∧
      IsWeakCyclicBaseChange (∅ : Finset ℕ)
        (twistedAut (RingEquiv.refl ℚ) (1 : GL (Fin 1) ℚ)).toMonoidHom 2
        (fun _ ↦ (1 : GL (Fin 1) ℚ)) (fun _ ↦ (1 : GL (Fin 1) ℚ)) := by
  refine ⟨isSigmaHermitian_rankOneHermitianForm, rankOneUnitaryElem_mem_unitarySubgroup,
    rankOneUnitaryElem_ne_one, ?_, ?_, ?_⟩
  · simpa using eulerPoincareTrace_middleDegree_one rankOneMiddleCohomological
  · exact ⟨LinearEquiv.refl ℚ ℚ, fun _ ↦ rfl⟩
  · intro _ _ m _
    rw [cyclicNorm_one]
/-- **Ground Synthesis 2 (`rankTwoHermitianLift`)**: concrete `0`-axiom rank-$2$ off-diagonal
Hermitian unitary group, nontrivial outer involution, middle-degree cohomological trace $-2$,
degree-$4$ parabolic vanishing, and nontrivial rank-$2$ weak cyclic base change outside $\{0\}$. -/
theorem rankTwoHermitianLift :
    let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    let A : ℕ → GL (Fin 2) ℚ := fun _ ↦ diagSatakeGL ![u2, 1]
    let θ₀ := (twistedAut (RingEquiv.refl ℚ) (1 : GL (Fin 2) ℚ)).toMonoidHom
    let F : ℕ → GL (Fin 2) ℚ := fun v ↦ cyclicNorm θ₀ 2 (A v)
    IsSigmaHermitian gaussianConjEquiv rankTwoSkewDiagHermitianForm.val ∧
      rankTwoUnipotentUnitaryElem ∈
        unitarySubgroup gaussianConjEquiv rankTwoSkewDiagHermitianForm ∧
      twistedAut gaussianConjEquiv rankTwoSkewDiagHermitianForm rankTwoNonUnitaryElem ≠
        rankTwoNonUnitaryElem ∧
      eulerPoincareTrace rankTwoMiddleComplex 1 = (-2 : ℚ) ∧
      eulerPoincareTrace degFourParabolicComplex 1 = (0 : ℚ) ∧
      IsConjugateSelfDual (RingEquiv.refl ℚ) (1 : GL (Fin 2) ℚ)
        (Representation.trivial ℚ (GL (Fin 2) ℚ) (Fin 2 → ℚ)) ∧
      IsWeakCyclicBaseChange ({0} : Finset ℕ) θ₀ 2 A F := by
  refine ⟨isSigmaHermitian_rankTwoSkewDiagHermitianForm, rankTwoUnipotentUnitaryElem_mem,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro hfix
    exact rankTwoNonUnitaryElem_not_mem
      ((twistedAut_eq_self_iff_mem_unitarySubgroup _ _ _).mp hfix)
  · have heval := eulerPoincareTrace_middleDegree_one rankTwoMiddleCohomological
    norm_num at heval
    exact heval
  · exact eulerPoincareTrace_eq_zero_of_oddParityShift (by norm_num)
      ⟨degFourParabolicShift⟩ 1
  · exact ⟨LinearEquiv.refl ℚ (Fin 2 → ℚ), fun _ ↦ rfl⟩
  · intro _ _ _ _
    rfl
/-- **Sharpness Counterexample 1**: when the archimedean complex has an odd-parity Levi shift
($\chi_{\mathrm{EP}} = 0$), Euler–Poincaré-weighted traces agree ($0 = 0$) for two Satake
families with distinct Frobenius traces ($2 \neq 3$). -/
theorem degenerateWeight_fails_ep_isolation :
    let H := degTwoParabolicComplex 1
    let F₁ : ℕ → GL (Fin 2) ℚ := fun _ ↦ 1
    let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    let F₂ : ℕ → GL (Fin 2) ℚ := fun _ ↦ diagSatakeGL ![u2, 1]
    eulerPoincareTrace H 1 = 0 ∧
      (∀ v : ℕ, eulerPoincareTrace H 1 * ((F₁ v).val ^ 1).trace =
        eulerPoincareTrace H 1 * ((F₂ v).val ^ 1).trace) ∧
      ((F₁ 0).val ^ 1).trace ≠ ((F₂ 0).val ^ 1).trace := by
  have hep : eulerPoincareTrace (degTwoParabolicComplex 1) 1 = 0 :=
    eulerPoincareTrace_eq_zero_of_oddParityShift (by norm_num)
      ⟨degTwoParabolicShift 1⟩ 1
  refine ⟨hep, fun _ ↦ by rw [hep, zero_mul, zero_mul], ?_⟩
  have htr1 : (((1 : GL (Fin 2) ℚ).val ^ 1).trace) = (2 : ℚ) := by
    norm_num [Matrix.trace, Fin.sum_univ_two]
  have htr2 : (((diagSatakeGL ![Units.mk0 (2 : ℚ) (by norm_num), 1]).val ^ 1).trace) = (3 : ℚ) := by
    rw [trace_pow_diagSatakeGL]
    norm_num [Fin.sum_univ_two]
  rw [htr1, htr2]
  norm_num
/-- **Sharpness Counterexample 2**: $\chi = \mathrm{id}_{\mathbb{Q}^\times}$ violates
$\chi(u \cdot \sigma(u)) = 1$ at $u = 2$ and admits no twisted intertwiner. -/
theorem nonNormTrivialChar_not_conjugateSelfDual :
    ¬ IsConjugateSelfDual (RingEquiv.refl ℚ) (1 : GL (Fin 1) ℚ)
        (detCharRep (n := Fin 1) (MonoidHom.id ℚˣ)) := by
  rw [isConjugateSelfDual_detCharRep_iff]
  intro hall
  have h2 := congrArg Units.val (hall (Units.mk0 (2 : ℚ) (by norm_num)))
  norm_num at h2
/-- **Sharpness Counterexample 3**: when $\theta^{[\ell]} \neq \mathrm{id}$ ($\ell = 1$ for
$\theta_{J_2,\sigma}$ on $\mathrm{GL}_2(\mathbb{Z}[i])$), $\theta$-conjugate matrices fail to
have conjugate $\ell$-norms, proving sharpness of `(hθ : ∀ g, θ^[ℓ] g = g)`. -/
theorem nonPeriodicTheta_fails_norm_conj :
    let θ := (twistedAut gaussianConjEquiv rankTwoSkewDiagHermitianForm).toMonoidHom
    let y : GL (Fin 2) (Zsqrtd (-1)) := rankTwoNonUnitaryElem * 1 * (θ rankTwoNonUnitaryElem)⁻¹
    IsTwistedConj θ 1 y ∧ ¬ IsConj (cyclicNorm θ 1 1) (cyclicNorm θ 1 y) := by
  intro θ y
  refine ⟨⟨rankTwoNonUnitaryElem, rfl⟩, ?_⟩
  rw [cyclicNorm_one_step, cyclicNorm_one_step, isConj_iff]
  rintro ⟨h, hh⟩
  rw [mul_one, mul_inv_cancel] at hh
  have hmul : rankTwoNonUnitaryElem * (θ rankTwoNonUnitaryElem)⁻¹ = 1 := by
    simpa [y] using hh.symm
  exact rankTwoNonUnitaryElem_not_mem
    ((twistedAut_eq_self_iff_mem_unitarySubgroup _ _ _).mp (mul_inv_eq_one.mp hmul).symm)

end ExplicitConstructionsAndSharpness

end Automorphic.UnitaryBaseChange
