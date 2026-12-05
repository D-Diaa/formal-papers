module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Polynomial Pell–Abel Equations, Solution Group, Affine Action, and Degree Partitions

Algebraic and analytic foundations of the polynomial Pell–Abel equation
$P(X)^2 - D(X)\,Q(X)^2 = 1$ over commutative rings and fields:
1. Solution predicate `Polynomial.IsPellAbelSol`, commutative group `Polynomial.PellAbelSol D`,
   signed degree homomorphism `Polynomial.PellAbelSol.signedDegreeHom`, and Chebyshev power
   formulas.
2. Primitive solutions (`Polynomial.IsPrimitivePellAbelSol`, `Polynomial.HasPrimitivePellAbelDeg`),
   existence, uniqueness up to sign, Chebyshev generation, genus lower bound, and genus-zero
   classification.
3. Normalized affine action `Polynomial.affinePolyAct` (and `MulAction` of `TauCeti.AffineGroup K`),
   invariance of primitive degrees, transitivity on monic squarefree quadratics, and finite
   stabilizers in degree `≥ 2`.
4. Degree partition invariant (`Polynomial.pellAbelPosRoots`, `Polynomial.pellAbelNegRoots`,
   `Polynomial.pellAbelDegreePartition`, `Polynomial.pellAbelMinPart`), algebraic proof of the
   three admissibility restrictions, `Polynomial.admissibleDegreePartitions`,
   `Polynomial.pellAbelComponentCount`, and exact counting theorem.
5. Derivative divisibility (`Q ∣ P.derivative`), unique monic cofactor `R` of degree `g`, and the
   continuous nonnegative width function `Polynomial.pellAbelWidth`.

## Main declarations

* `Polynomial.IsPellAbelSol`, `Polynomial.PellAbelSol`, `Polynomial.PellAbelSol.instCommGroup`,
  `Polynomial.PellAbelSol.signedDegree`, `Polynomial.PellAbelSol.signedDegreeHom`,
  `Polynomial.PellAbelSol.pow_P`, `Polynomial.PellAbelSol.pow_Q`.
* `Polynomial.IsPrimitivePellAbelSol`, `Polynomial.HasPrimitivePellAbelDeg`,
  `Polynomial.exists_isPrimitivePellAbelSol`, `Polynomial.IsPrimitivePellAbelSol.unique_up_to_sign`,
  `Polynomial.IsPrimitivePellAbelSol.exists_chebyshev_of_isPellAbelSol`,
  `Polynomial.not_hasPrimitivePellAbelDeg_of_lt`,
  `Polynomial.hasPrimitivePellAbelDeg_iff_of_deg_two`.
* `Polynomial.affinePolyAct`, `Polynomial.affineGroupPolyAction`,
  `Polynomial.hasPrimitivePellAbelDeg_affinePolyAct_iff`,
  `Polynomial.finite_affinePolyAct_stabilizer`, `Polynomial.exists_affinePolyAct_X_sq_sub_one`.
* `Polynomial.pellAbelPosRoots`, `Polynomial.pellAbelNegRoots`,
  `Polynomial.pellAbelDegreePartition`, `Polynomial.pellAbelMinPart`,
  `Polynomial.IsPrimitivePellAbelSol.card_pellAbelPosRoots_pos`,
  `Polynomial.IsPrimitivePellAbelSol.card_pellAbelNegRoots_pos`,
  `Polynomial.admissibleDegreePartitions`, `Polynomial.pellAbelComponentCount`,
  `Polynomial.card_admissibleDegreePartitions`.
* `Polynomial.IsPellAbelSol.dvd_derivative`,
  `Polynomial.IsPellAbelSol.existsUnique_monic_derivative`, `Polynomial.pellAbelWidth`,
  `Polynomial.pellAbelWidth_nonneg`, `Polynomial.pellAbelWidth_eq_zero_iff`,
  `Polynomial.pellAbelWidth_eval_root`, `Polynomial.continuous_pellAbelWidth`.
-/

@[expose] public section

open scoped Polynomial

namespace Polynomial

/-! ### Section 1: Pell–Abel Equation and Solution Group -/

section CommRing

variable {R : Type*} [CommRing R]

/-- A pair `(P, Q)` in `R[X]` solves the Pell–Abel equation for `D` if `P ^ 2 - D * Q ^ 2 = 1`. -/
def IsPellAbelSol (D P Q : R[X]) : Prop := P ^ 2 - D * Q ^ 2 = 1

theorem isPellAbelSol_def (D P Q : R[X]) : IsPellAbelSol D P Q ↔ P ^ 2 - D * Q ^ 2 = 1 := Iff.rfl

@[simp] theorem isPellAbelSol_iff {D P Q : R[X]} :
    IsPellAbelSol D P Q ↔ P ^ 2 - D * Q ^ 2 = 1 := Iff.rfl

theorem isPellAbelSol_one_zero (D : R[X]) : IsPellAbelSol D 1 0 := by simp [IsPellAbelSol]

theorem isPellAbelSol_neg_one_zero (D : R[X]) : IsPellAbelSol D (-1) 0 := by
  simp [IsPellAbelSol]

theorem IsPellAbelSol.neg_left {D P Q : R[X]} (h : IsPellAbelSol D P Q) :
    IsPellAbelSol D (-P) Q := by simpa [IsPellAbelSol] using h

theorem IsPellAbelSol.neg_right {D P Q : R[X]} (h : IsPellAbelSol D P Q) :
    IsPellAbelSol D P (-Q) := by simpa [IsPellAbelSol] using h

theorem isPellAbelSol_neg_left_iff {D P Q : R[X]} :
    IsPellAbelSol D (-P) Q ↔ IsPellAbelSol D P Q :=
  ⟨fun h ↦ by simpa using h.neg_left, IsPellAbelSol.neg_left⟩

theorem isPellAbelSol_neg_right_iff {D P Q : R[X]} :
    IsPellAbelSol D P (-Q) ↔ IsPellAbelSol D P Q :=
  ⟨fun h ↦ by simpa using h.neg_right, IsPellAbelSol.neg_right⟩

theorem IsPellAbelSol.isCoprime {D P Q : R[X]} (h : IsPellAbelSol D P Q) : IsCoprime P Q :=
  ⟨P, -(D * Q), by rw [IsPellAbelSol] at h; linear_combination h⟩

theorem IsPellAbelSol.mul {D P₁ Q₁ P₂ Q₂ : R[X]}
    (h₁ : IsPellAbelSol D P₁ Q₁) (h₂ : IsPellAbelSol D P₂ Q₂) :
    IsPellAbelSol D (P₁ * P₂ + D * Q₁ * Q₂) (P₁ * Q₂ + Q₁ * P₂) := by
  rw [IsPellAbelSol] at h₁ h₂ ⊢; linear_combination (P₂ ^ 2 - D * Q₂ ^ 2) * h₁ + h₂

/-- A bundled solution `(P, Q)` to `P ^ 2 - D * Q ^ 2 = 1`. -/
@[ext]
structure PellAbelSol (D : R[X]) where
  /-- First polynomial component `P`. -/
  P : R[X]
  /-- Second polynomial component `Q`. -/
  Q : R[X]
  /-- The Pell–Abel identity `P ^ 2 - D * Q ^ 2 = 1`. -/
  eq_one : P ^ 2 - D * Q ^ 2 = 1

namespace PellAbelSol

theorem isPellAbelSol {D : R[X]} (s : PellAbelSol D) : IsPellAbelSol D s.P s.Q := s.eq_one

/-- Trivial identity solution `(1, 0)`. -/
noncomputable instance instOne (D : R[X]) : One (PellAbelSol D) :=
  ⟨⟨1, 0, isPellAbelSol_one_zero D⟩⟩

/-- Pell–Abel product `(P₁, Q₁) * (P₂, Q₂) = (P₁ P₂ + D Q₁ Q₂, P₁ Q₂ + Q₁ P₂)`. -/
noncomputable instance instMul (D : R[X]) : Mul (PellAbelSol D) :=
  ⟨fun s t ↦ ⟨s.P * t.P + D * s.Q * t.Q, s.P * t.Q + s.Q * t.P,
    s.isPellAbelSol.mul t.isPellAbelSol⟩⟩

/-- Pell–Abel inverse `(P, Q)⁻¹ = (P, -Q)`. -/
noncomputable instance instInv (D : R[X]) : Inv (PellAbelSol D) :=
  ⟨fun s ↦ ⟨s.P, -s.Q, s.isPellAbelSol.neg_right⟩⟩

/-- Sign involution `(-1, 0)`. -/
noncomputable def negOne (D : R[X]) : PellAbelSol D := ⟨-1, 0, isPellAbelSol_neg_one_zero D⟩

@[simp] theorem one_P (D : R[X]) : (1 : PellAbelSol D).P = 1 := rfl

@[simp] theorem one_Q (D : R[X]) : (1 : PellAbelSol D).Q = 0 := rfl

@[simp] theorem mul_P {D : R[X]} (s t : PellAbelSol D) :
    (s * t).P = s.P * t.P + D * s.Q * t.Q := rfl

@[simp] theorem mul_Q {D : R[X]} (s t : PellAbelSol D) :
    (s * t).Q = s.P * t.Q + s.Q * t.P := rfl

@[simp] theorem inv_P {D : R[X]} (s : PellAbelSol D) : s⁻¹.P = s.P := rfl

@[simp] theorem inv_Q {D : R[X]} (s : PellAbelSol D) : s⁻¹.Q = -s.Q := rfl

@[simp] theorem negOne_P (D : R[X]) : (negOne D).P = -1 := rfl

@[simp] theorem negOne_Q (D : R[X]) : (negOne D).Q = 0 := rfl

/-- Commutative group structure on `PellAbelSol D`. -/
noncomputable instance instCommGroup (D : R[X]) : CommGroup (PellAbelSol D) where
  mul_assoc a b c := by apply PellAbelSol.ext <;> simp only [mul_P, mul_Q] <;> ring
  one_mul a := by apply PellAbelSol.ext <;> simp
  mul_one a := by apply PellAbelSol.ext <;> simp
  mul_comm a b := by apply PellAbelSol.ext <;> simp only [mul_P, mul_Q] <;> ring
  inv_mul_cancel a := by
    apply PellAbelSol.ext
    · simp only [mul_P, inv_P, inv_Q, one_P]; linear_combination a.eq_one
    · simp only [mul_Q, inv_P, inv_Q, one_Q]; ring

theorem negOne_mul_P {D : R[X]} (s : PellAbelSol D) : (negOne D * s).P = -s.P := by simp

theorem negOne_mul_Q {D : R[X]} (s : PellAbelSol D) : (negOne D * s).Q = -s.Q := by simp

@[simp] theorem negOne_sq (D : R[X]) : negOne D * negOne D = 1 := by
  apply PellAbelSol.ext <;> simp

private theorem pow_add_two_P {D : R[X]} (s : PellAbelSol D) (m : ℕ) :
    (s ^ (m + 2)).P = 2 * s.P * (s ^ (m + 1)).P - (s ^ m).P := by
  have h : (s ^ m).P = (s ^ (m + 1) * s⁻¹).P := by rw [pow_succ, mul_assoc, mul_inv_cancel, mul_one]
  rw [pow_succ, h, mul_P, mul_P, inv_P, inv_Q]; ring

private theorem pow_add_two_Q {D : R[X]} (s : PellAbelSol D) (m : ℕ) :
    (s ^ (m + 2)).Q = 2 * s.P * (s ^ (m + 1)).Q - (s ^ m).Q := by
  have h : (s ^ m).Q = (s ^ (m + 1) * s⁻¹).Q := by rw [pow_succ, mul_assoc, mul_inv_cancel, mul_one]
  rw [pow_succ, h, mul_Q, mul_Q, inv_P, inv_Q]; ring

/-- For every `s : PellAbelSol D` and `m : ℕ`, `(s ^ m).P = T_m(s.P)`. -/
theorem pow_P {D : R[X]} (s : PellAbelSol D) (m : ℕ) :
    (s ^ m).P = (Chebyshev.T R m).comp s.P := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih₀ ih₁ =>
    rw [pow_add_two_P, ih₁, ih₀]
    have hT : Chebyshev.T R (↑(m + 2) : ℤ) =
        2 * X * Chebyshev.T R (↑(m + 1) : ℤ) - Chebyshev.T R (m : ℤ) := by
      push_cast; rw [Chebyshev.T_add_two]
    rw [hT, sub_comp, mul_comp, mul_comp, ofNat_comp, X_comp]; norm_cast

/-- For every `s : PellAbelSol D` and `m ≥ 1`, `(s ^ m).Q = U_{m - 1}(s.P) * s.Q`. -/
theorem pow_Q {D : R[X]} (s : PellAbelSol D) {m : ℕ} (hm : 1 ≤ m) :
    (s ^ m).Q = (Chebyshev.U R (↑(m - 1) : ℤ)).comp s.P * s.Q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm; simp only [Nat.add_sub_cancel]
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.reduceAdd, pow_two, mul_Q, Nat.cast_one, Chebyshev.U_one, mul_comp, ofNat_comp,
      X_comp]; ring
  | more k ih₀ ih₁ =>
    have hU : Chebyshev.U R (↑(k + 2) : ℤ) =
        2 * X * Chebyshev.U R (↑(k + 1) : ℤ) - Chebyshev.U R (k : ℤ) := by
      push_cast; rw [Chebyshev.U_add_two]
    rw [show k + 2 + 1 = k + 1 + 2 by omega, pow_add_two_Q s (k + 1), ih₁, ih₀, hU, sub_comp,
      mul_comp, mul_comp, ofNat_comp, X_comp]; norm_cast; ring

/-- For every `s : PellAbelSol D` and `m : ℤ`, `(s ^ m).P = T_m(s.P)`. -/
theorem zpow_P {D : R[X]} (s : PellAbelSol D) (m : ℤ) :
    (s ^ m).P = (Chebyshev.T R m).comp s.P := by
  cases m with
  | ofNat n => simpa using pow_P s n
  | negSucc n =>
    rw [zpow_negSucc, inv_P, pow_P, Int.negSucc_eq]
    have hT : Chebyshev.T R (-(↑n + 1 : ℤ)) = Chebyshev.T R (↑(n + 1) : ℤ) := by
      rw [Chebyshev.T_neg]; norm_cast
    rw [hT]

end PellAbelSol

end CommRing

/-! ### Section 2: Degree Theory, Signed Degree Homomorphism, and Primitive Solutions -/

section FieldBasic

variable {K : Type*} [Field K]

theorem IsPellAbelSol.P_ne_zero {D P Q : K[X]} (hD : D.Monic) (hD_deg : 0 < D.natDegree)
    (h : IsPellAbelSol D P Q) : P ≠ 0 := by
  intro hP
  rw [IsPellAbelSol, hP, zero_pow two_ne_zero, zero_sub] at h
  have hDQ : D * Q ^ 2 = -1 := by linear_combination -h
  have hQ0 : Q ≠ 0 := fun hQ ↦ by
    rw [hQ, zero_pow two_ne_zero, mul_zero] at hDQ
    exact neg_ne_zero.mpr (one_ne_zero (α := K[X])) hDQ.symm
  have hdeg : (D * Q ^ 2).natDegree = D.natDegree + 2 * Q.natDegree := by
    rw [natDegree_mul hD.ne_zero (pow_ne_zero 2 hQ0), natDegree_pow]
  rw [hDQ, natDegree_neg, natDegree_one] at hdeg; omega

theorem IsPellAbelSol.natDegree_P_pos_iff_Q_ne_zero {D P Q : K[X]}
    (hD : D.Monic) (hD_deg : 0 < D.natDegree) (h : IsPellAbelSol D P Q) :
    0 < P.natDegree ↔ Q ≠ 0 := by
  constructor
  · intro hpos hQ
    rw [IsPellAbelSol, hQ, zero_pow two_ne_zero, mul_zero, sub_zero] at h
    have hdeg := congrArg natDegree h; rw [natDegree_pow, natDegree_one] at hdeg; omega
  · intro hQ
    have hPsq : P ^ 2 = D * Q ^ 2 + 1 := by rw [IsPellAbelSol] at h; linear_combination h
    have hDQ_deg : (D * Q ^ 2).natDegree = D.natDegree + 2 * Q.natDegree := by
      rw [natDegree_mul hD.ne_zero (pow_ne_zero 2 hQ), natDegree_pow]
    have h2P : 2 * P.natDegree = D.natDegree + 2 * Q.natDegree := by
      rw [← natDegree_pow, hPsq,
        natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one]; omega), hDQ_deg]
    omega

theorem IsPellAbelSol.eq_one_or_neg_one_of_Q_eq_zero {D P Q : K[X]}
    (h : IsPellAbelSol D P Q) (hQ : Q = 0) : P = 1 ∨ P = -1 := by
  rw [IsPellAbelSol, hQ, zero_pow two_ne_zero, mul_zero, sub_zero] at h; exact sq_eq_one_iff.mp h

theorem IsPellAbelSol.natDegree_eq {D P Q : K[X]} {g : ℕ}
    (hD : D.Monic) (hD_deg : D.natDegree = 2 * g + 2)
    (h : IsPellAbelSol D P Q) (hQ : Q ≠ 0) :
    P.natDegree = Q.natDegree + g + 1 := by
  have hPsq : P ^ 2 = D * Q ^ 2 + 1 := by rw [IsPellAbelSol] at h; linear_combination h
  have hDQ_deg : (D * Q ^ 2).natDegree = 2 * g + 2 + 2 * Q.natDegree := by
    rw [natDegree_mul hD.ne_zero (pow_ne_zero 2 hQ), natDegree_pow, hD_deg]
  have h2P : 2 * P.natDegree = 2 * g + 2 + 2 * Q.natDegree := by
    rw [← natDegree_pow, hPsq, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one]; omega),
      hDQ_deg]
  omega

theorem IsPellAbelSol.genus_add_one_le_natDegree {D P Q : K[X]} {g : ℕ}
    (hD : D.Monic) (hD_deg : D.natDegree = 2 * g + 2)
    (h : IsPellAbelSol D P Q) (hpos : 0 < P.natDegree) : g + 1 ≤ P.natDegree := by
  have hdeg := h.natDegree_eq hD hD_deg ((h.natDegree_P_pos_iff_Q_ne_zero hD (by omega)).mp hpos)
  omega

theorem IsPellAbelSol.leadingCoeff_eq_or_neg {D P Q : K[X]}
    (hD : D.Monic) (hD_deg : 0 < D.natDegree) (h : IsPellAbelSol D P Q) (hQ : Q ≠ 0) :
    P.leadingCoeff = Q.leadingCoeff ∨ P.leadingCoeff = -Q.leadingCoeff := by
  have hPsq : P ^ 2 = D * Q ^ 2 + 1 := by rw [IsPellAbelSol] at h; linear_combination h
  have hDQ_deg : 0 < (D * Q ^ 2).natDegree := by
    rw [natDegree_mul hD.ne_zero (pow_ne_zero 2 hQ), natDegree_pow]; omega
  have hlc : (P ^ 2).leadingCoeff = (D * Q ^ 2).leadingCoeff := by
    rw [hPsq, add_comm]
    apply leadingCoeff_add_of_degree_lt
    rw [degree_one, degree_eq_natDegree (mul_ne_zero hD.ne_zero (pow_ne_zero 2 hQ))]
    exact_mod_cast hDQ_deg
  rw [leadingCoeff_pow, leadingCoeff_mul, hD.leadingCoeff, one_mul, leadingCoeff_pow] at hlc
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hlc

namespace PellAbelSol

/-- Signed degree of `s = (P, Q)`: `0` if `Q = 0`, `+deg P` if `lc P = lc Q`, `-deg P` otherwise. -/
noncomputable def signedDegree {D : K[X]} (s : PellAbelSol D) : ℤ := by
  classical
  exact if s.Q = 0 then 0
    else if s.P.leadingCoeff = s.Q.leadingCoeff then (s.P.natDegree : ℤ)
    else -(s.P.natDegree : ℤ)

theorem signedDegree_eq_zero_of_Q_eq_zero {D : K[X]} {s : PellAbelSol D} (hQ : s.Q = 0) :
    signedDegree s = 0 := by classical simp [signedDegree, hQ]

theorem signedDegree_of_pos_lc {D : K[X]} {s : PellAbelSol D} (hQ : s.Q ≠ 0)
    (hlc : s.P.leadingCoeff = s.Q.leadingCoeff) :
    signedDegree s = (s.P.natDegree : ℤ) := by classical simp [signedDegree, hQ, hlc]

theorem signedDegree_of_neg_lc {D : K[X]} {s : PellAbelSol D} (hQ : s.Q ≠ 0)
    (hlc : s.P.leadingCoeff ≠ s.Q.leadingCoeff) :
    signedDegree s = -(s.P.natDegree : ℤ) := by classical simp [signedDegree, hQ, hlc]

@[simp] theorem signedDegree_one (D : K[X]) : signedDegree (1 : PellAbelSol D) = 0 :=
  signedDegree_eq_zero_of_Q_eq_zero rfl

@[simp] theorem signedDegree_negOne (D : K[X]) : signedDegree (negOne D) = 0 :=
  signedDegree_eq_zero_of_Q_eq_zero rfl

theorem signedDegree_inv {D : K[X]} (h2 : (2 : K) ≠ 0) (hD : D.Monic) (hD_deg : 0 < D.natDegree)
    (s : PellAbelSol D) : signedDegree s⁻¹ = -signedDegree s := by
  by_cases hQ : s.Q = 0
  · rw [signedDegree_eq_zero_of_Q_eq_zero hQ, signedDegree_eq_zero_of_Q_eq_zero (by simp [hQ]),
      neg_zero]
  · have hQ' : s⁻¹.Q ≠ 0 := by simp [hQ]
    have hlcQ : s.Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ
    have hne : s.Q.leadingCoeff ≠ -s.Q.leadingCoeff := fun h ↦
      hlcQ ((mul_eq_zero.mp (show (2 : K) * s.Q.leadingCoeff = 0 by linear_combination h))
        |>.resolve_left h2)
    rcases s.isPellAbelSol.leadingCoeff_eq_or_neg hD hD_deg hQ with hpos | hneg
    · rw [signedDegree_of_pos_lc hQ hpos, signedDegree_of_neg_lc hQ' (by simpa [hpos] using hne),
        inv_P]
    · rw [signedDegree_of_neg_lc hQ (by rw [hneg]; exact hne.symm),
        signedDegree_of_pos_lc hQ' (by simp [hneg]), inv_P, neg_neg]

theorem signedDegree_eq_zero_iff {D : K[X]} (hD : D.Monic) (hD_deg : 0 < D.natDegree)
    (s : PellAbelSol D) : signedDegree s = 0 ↔ s.Q = 0 := by
  refine ⟨fun h ↦ ?_, signedDegree_eq_zero_of_Q_eq_zero⟩
  by_contra hQ
  have hpos : 0 < s.P.natDegree := (s.isPellAbelSol.natDegree_P_pos_iff_Q_ne_zero hD hD_deg).mpr hQ
  by_cases hlc : s.P.leadingCoeff = s.Q.leadingCoeff
  · rw [signedDegree_of_pos_lc hQ hlc] at h; omega
  · rw [signedDegree_of_neg_lc hQ hlc] at h; omega

theorem natAbs_signedDegree {D : K[X]} {s : PellAbelSol D} (hQ : s.Q ≠ 0) :
    (signedDegree s).natAbs = s.P.natDegree := by
  by_cases hlc : s.P.leadingCoeff = s.Q.leadingCoeff
  · rw [signedDegree_of_pos_lc hQ hlc]; simp
  · rw [signedDegree_of_neg_lc hQ hlc]; simp

theorem signedDegree_negOne_mul {D : K[X]} (s : PellAbelSol D) :
    signedDegree (negOne D * s) = signedDegree s := by
  by_cases hQ : s.Q = 0
  · rw [signedDegree_eq_zero_of_Q_eq_zero hQ, signedDegree_eq_zero_of_Q_eq_zero (by simp [hQ])]
  · have hQ' : (negOne D * s).Q ≠ 0 := by simp [hQ]
    by_cases hlc : s.P.leadingCoeff = s.Q.leadingCoeff
    · rw [signedDegree_of_pos_lc hQ hlc, signedDegree_of_pos_lc hQ' (by simp [hlc]),
        negOne_mul_P, natDegree_neg]
    · rw [signedDegree_of_neg_lc hQ hlc, signedDegree_of_neg_lc hQ' (by simp [hlc]),
        negOne_mul_P, natDegree_neg]

private theorem signedDegree_mul_of_pos {D : K[X]} {g : ℕ} (h2 : (2 : K) ≠ 0)
    (hD : D.Monic) (hD_deg : D.natDegree = 2 * g + 2)
    {s t : PellAbelSol D} (hsQ : s.Q ≠ 0) (htQ : t.Q ≠ 0)
    (hs : s.P.leadingCoeff = s.Q.leadingCoeff) (ht : t.P.leadingCoeff = t.Q.leadingCoeff) :
    signedDegree (s * t) = signedDegree s + signedDegree t := by
  have hsP : s.P ≠ 0 := s.isPellAbelSol.P_ne_zero hD (by omega)
  have htP : t.P ≠ 0 := t.isPellAbelSol.P_ne_zero hD (by omega)
  have hs_deg := s.isPellAbelSol.natDegree_eq hD hD_deg hsQ
  have ht_deg := t.isPellAbelSol.natDegree_eq hD hD_deg htQ
  set a := s.Q.leadingCoeff; set b := t.Q.leadingCoeff
  have h2ab : 2 * (a * b) ≠ 0 :=
    mul_ne_zero h2 (mul_ne_zero (leadingCoeff_ne_zero.mpr hsQ) (leadingCoeff_ne_zero.mpr htQ))
  have hP1 : (s.P * t.P).natDegree = s.P.natDegree + t.P.natDegree := natDegree_mul hsP htP
  have hP2 : (D * s.Q * t.Q).natDegree = s.P.natDegree + t.P.natDegree := by
    rw [mul_assoc, natDegree_mul hD.ne_zero (mul_ne_zero hsQ htQ), natDegree_mul hsQ htQ, hD_deg]
    omega
  have hcoeffP : (s * t).P.coeff (s.P.natDegree + t.P.natDegree) = 2 * (a * b) := by
    rw [mul_P, coeff_add,
      show (s.P * t.P).coeff (s.P.natDegree + t.P.natDegree) = a * b by
        rw [← hP1, coeff_natDegree, leadingCoeff_mul, hs, ht],
      show (D * s.Q * t.Q).coeff (s.P.natDegree + t.P.natDegree) = a * b by
        rw [← hP2, coeff_natDegree, mul_assoc, leadingCoeff_mul, hD.leadingCoeff, one_mul,
          leadingCoeff_mul],
      two_mul]
  have hdegP : (s * t).P.natDegree = s.P.natDegree + t.P.natDegree :=
    natDegree_eq_of_le_of_coeff_ne_zero
      (by rw [mul_P]; exact (natDegree_add_le _ _).trans (max_le hP1.le hP2.le)) (hcoeffP ▸ h2ab)
  have hQ1 : (s.P * t.Q).natDegree = s.Q.natDegree + t.Q.natDegree + g + 1 := by
    rw [natDegree_mul hsP htQ]; omega
  have hQ2 : (s.Q * t.P).natDegree = s.Q.natDegree + t.Q.natDegree + g + 1 := by
    rw [natDegree_mul hsQ htP]; omega
  have hcoeffQ : (s * t).Q.coeff (s.Q.natDegree + t.Q.natDegree + g + 1) = 2 * (a * b) := by
    rw [mul_Q, coeff_add,
      show (s.P * t.Q).coeff (s.Q.natDegree + t.Q.natDegree + g + 1) = a * b by
        rw [← hQ1, coeff_natDegree, leadingCoeff_mul, hs],
      show (s.Q * t.P).coeff (s.Q.natDegree + t.Q.natDegree + g + 1) = a * b by
        rw [← hQ2, coeff_natDegree, leadingCoeff_mul, ht],
      two_mul]
  have hdegQ : (s * t).Q.natDegree = s.Q.natDegree + t.Q.natDegree + g + 1 :=
    natDegree_eq_of_le_of_coeff_ne_zero
      (by rw [mul_Q]; exact (natDegree_add_le _ _).trans (max_le hQ1.le hQ2.le)) (hcoeffQ ▸ h2ab)
  have hstQ : (s * t).Q ≠ 0 := fun h0 ↦ h2ab (by rw [h0, coeff_zero] at hcoeffQ; exact hcoeffQ.symm)
  rw [signedDegree_of_pos_lc hstQ (by rw [leadingCoeff, hdegP, hcoeffP, leadingCoeff, hdegQ,
      hcoeffQ]), signedDegree_of_pos_lc hsQ hs, signedDegree_of_pos_lc htQ ht, hdegP, Nat.cast_add]

private theorem signedDegree_mul_pos {D : K[X]} {g : ℕ} (h2 : (2 : K) ≠ 0)
    (hD : D.Monic) (hD_deg : D.natDegree = 2 * g + 2) {u v : PellAbelSol D}
    (hu : 0 < signedDegree u) (hv : 0 < signedDegree v) :
    signedDegree (u * v) = signedDegree u + signedDegree v := by
  have huQ : u.Q ≠ 0 := fun h ↦ by rw [signedDegree_eq_zero_of_Q_eq_zero h] at hu; omega
  have hvQ : v.Q ≠ 0 := fun h ↦ by rw [signedDegree_eq_zero_of_Q_eq_zero h] at hv; omega
  have hulc : u.P.leadingCoeff = u.Q.leadingCoeff := by
    by_contra h; rw [signedDegree_of_neg_lc huQ h] at hu; omega
  have hvlc : v.P.leadingCoeff = v.Q.leadingCoeff := by
    by_contra h; rw [signedDegree_of_neg_lc hvQ h] at hv; omega
  exact signedDegree_mul_of_pos h2 hD hD_deg huQ hvQ hulc hvlc

private theorem signedDegree_mul_neg_pos {D : K[X]} {g : ℕ} (h2 : (2 : K) ≠ 0)
    (hD : D.Monic) (hD_deg : D.natDegree = 2 * g + 2) {s t : PellAbelSol D}
    (hs : signedDegree s < 0) (ht : 0 < signedDegree t) :
    signedDegree (s * t) = signedDegree s + signedDegree t := by
  have hD_pos : 0 < D.natDegree := by omega
  by_cases hst0 : signedDegree (s * t) = 0
  · have hstQ : (s * t).Q = 0 := (signedDegree_eq_zero_iff hD hD_pos _).mp hst0
    rcases (s * t).isPellAbelSol.eq_one_or_neg_one_of_Q_eq_zero hstQ with hP | hP
    · have ht_eq : t = s⁻¹ :=
        eq_inv_of_mul_eq_one_right (by apply PellAbelSol.ext <;> simp [hP, hstQ])
      rw [hst0, ht_eq, signedDegree_inv h2 hD hD_pos]; omega
    · have hst : s * t = negOne D := by apply PellAbelSol.ext <;> simp [hP, hstQ]
      have ht_eq : t = negOne D * s⁻¹ := by
        rw [mul_comm, ← hst, ← mul_assoc, inv_mul_cancel, one_mul]
      rw [hst0, ht_eq, signedDegree_negOne_mul, signedDegree_inv h2 hD hD_pos]; omega
  · rcases lt_or_gt_of_ne hst0 with hst_neg | hst_pos
    · have h := signedDegree_mul_pos h2 hD hD_deg
        (by rw [signedDegree_inv h2 hD hD_pos]; omega : 0 < signedDegree (s * t)⁻¹) ht
      rw [show (s * t)⁻¹ * t = s⁻¹ by
        rw [mul_inv_rev, mul_comm t⁻¹ s⁻¹, mul_assoc, inv_mul_cancel, mul_one],
        signedDegree_inv h2 hD hD_pos, signedDegree_inv h2 hD hD_pos] at h; omega
    · have h := signedDegree_mul_pos h2 hD hD_deg hst_pos
        (by rw [signedDegree_inv h2 hD hD_pos]; omega : 0 < signedDegree s⁻¹)
      rw [show (s * t) * s⁻¹ = t by rw [mul_comm s t, mul_assoc, mul_inv_cancel, mul_one],
        signedDegree_inv h2 hD hD_pos] at h; omega

theorem signedDegree_mul {D : K[X]} {g : ℕ} (h2 : (2 : K) ≠ 0)
    (hD : D.Monic) (hD_deg : D.natDegree = 2 * g + 2) (s t : PellAbelSol D) :
    signedDegree (s * t) = signedDegree s + signedDegree t := by
  have hD_pos : 0 < D.natDegree := by omega
  by_cases hsQ : s.Q = 0
  · rcases s.isPellAbelSol.eq_one_or_neg_one_of_Q_eq_zero hsQ with hP | hP
    · rw [show s = 1 by apply PellAbelSol.ext <;> simp [hP, hsQ]]; simp
    · rw [show s = negOne D by apply PellAbelSol.ext <;> simp [hP, hsQ],
        signedDegree_negOne, zero_add, signedDegree_negOne_mul]
  by_cases htQ : t.Q = 0
  · rcases t.isPellAbelSol.eq_one_or_neg_one_of_Q_eq_zero htQ with hP | hP
    · rw [show t = 1 by apply PellAbelSol.ext <;> simp [hP, htQ]]; simp
    · rw [show t = negOne D by apply PellAbelSol.ext <;> simp [hP, htQ],
        mul_comm, signedDegree_negOne, add_zero, signedDegree_negOne_mul]
  have hne0_s : signedDegree s ≠ 0 := by rwa [ne_eq, signedDegree_eq_zero_iff hD hD_pos]
  have hne0_t : signedDegree t ≠ 0 := by rwa [ne_eq, signedDegree_eq_zero_iff hD hD_pos]
  rcases lt_or_gt_of_ne hne0_s with hs_neg | hs_pos
  · rcases lt_or_gt_of_ne hne0_t with ht_neg | ht_pos
    · have hinv := signedDegree_mul_pos h2 hD hD_deg
        (by rw [signedDegree_inv h2 hD hD_pos]; omega : 0 < signedDegree s⁻¹)
        (by rw [signedDegree_inv h2 hD hD_pos]; omega : 0 < signedDegree t⁻¹)
      rw [← mul_inv, signedDegree_inv h2 hD hD_pos, signedDegree_inv h2 hD hD_pos,
        signedDegree_inv h2 hD hD_pos] at hinv; omega
    · exact signedDegree_mul_neg_pos h2 hD hD_deg hs_neg ht_pos
  · rcases lt_or_gt_of_ne hne0_t with ht_neg | ht_pos
    · rw [mul_comm, add_comm]; exact signedDegree_mul_neg_pos h2 hD hD_deg ht_neg hs_pos
    · exact signedDegree_mul_pos h2 hD hD_deg hs_pos ht_pos

/-- Signed degree group homomorphism `PellAbelSol D →* Multiplicative ℤ`. -/
noncomputable def signedDegreeHom {D : K[X]} {g : ℕ} (h2 : (2 : K) ≠ 0)
    (hD : D.Monic) (hD_deg : D.natDegree = 2 * g + 2) :
    PellAbelSol D →* Multiplicative ℤ where
  toFun s := Multiplicative.ofAdd (signedDegree s)
  map_one' := by simp [signedDegree_one]
  map_mul' s t := by simp only [signedDegree_mul h2 hD hD_deg, ofAdd_add]

theorem signedDegreeHom_def {D : K[X]} {g : ℕ} (h2 : (2 : K) ≠ 0)
    (hD : D.Monic) (hD_deg : D.natDegree = 2 * g + 2) (s : PellAbelSol D) :
    signedDegreeHom h2 hD hD_deg s = Multiplicative.ofAdd (signedDegree s) := rfl

@[simp] theorem toAdd_signedDegreeHom {D : K[X]} {g : ℕ} (h2 : (2 : K) ≠ 0)
    (hD : D.Monic) (hD_deg : D.natDegree = 2 * g + 2) (s : PellAbelSol D) :
    (signedDegreeHom h2 hD hD_deg s).toAdd = signedDegree s := rfl

theorem signedDegree_pow {D : K[X]} {g : ℕ} (h2 : (2 : K) ≠ 0)
    (hD : D.Monic) (hD_deg : D.natDegree = 2 * g + 2) (s : PellAbelSol D) (m : ℕ) :
    signedDegree (s ^ m) = m * signedDegree s := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, signedDegree_mul h2 hD hD_deg, ih]; push_cast; ring

theorem signedDegree_zpow {D : K[X]} {g : ℕ} (h2 : (2 : K) ≠ 0)
    (hD : D.Monic) (hD_deg : D.natDegree = 2 * g + 2) (s : PellAbelSol D) (m : ℤ) :
    signedDegree (s ^ m) = m * signedDegree s := by
  cases m with
  | ofNat n => simpa using signedDegree_pow h2 hD hD_deg s n
  | negSucc n =>
    rw [zpow_negSucc, signedDegree_inv h2 hD (by omega), signedDegree_pow h2 hD hD_deg,
      Int.negSucc_eq]; push_cast; ring

theorem eq_or_negOne_mul_of_signedDegree_eq {D : K[X]} {g : ℕ} (h2 : (2 : K) ≠ 0)
    (hD : D.Monic) (hD_deg : D.natDegree = 2 * g + 2) {s t : PellAbelSol D}
    (h : signedDegree s = signedDegree t) : s = t ∨ s = negOne D * t := by
  have hQ : (s * t⁻¹).Q = 0 := (signedDegree_eq_zero_iff hD (by omega) _).mp
    (by rw [signedDegree_mul h2 hD hD_deg, signedDegree_inv h2 hD (by omega), h, add_neg_cancel])
  rcases (s * t⁻¹).isPellAbelSol.eq_one_or_neg_one_of_Q_eq_zero hQ with hP | hP
  · left
    calc s = (s * t⁻¹) * t := by rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = t := by rw [show s * t⁻¹ = 1 by apply PellAbelSol.ext <;> simp [hP, hQ], one_mul]
  · right
    calc s = (s * t⁻¹) * t := by rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = negOne D * t := by rw [show s * t⁻¹ = negOne D by apply PellAbelSol.ext <;> simp [hP, hQ]]

end PellAbelSol

/-- A Pell–Abel solution `(P, Q)` is *primitive* if `deg P > 0` is minimal among nontrivial
solutions. -/
def IsPrimitivePellAbelSol (D P Q : K[X]) : Prop :=
  IsPellAbelSol D P Q ∧ 0 < P.natDegree ∧
    ∀ P' Q', IsPellAbelSol D P' Q' → 0 < P'.natDegree → P.natDegree ≤ P'.natDegree

theorem isPrimitivePellAbelSol_def (D P Q : K[X]) :
    IsPrimitivePellAbelSol D P Q ↔
      IsPellAbelSol D P Q ∧ 0 < P.natDegree ∧
        ∀ P' Q', IsPellAbelSol D P' Q' → 0 < P'.natDegree → P.natDegree ≤ P'.natDegree := Iff.rfl

/-- `D` has a primitive Pell–Abel solution of degree `n`. -/
def HasPrimitivePellAbelDeg (D : K[X]) (n : ℕ) : Prop :=
  ∃ P Q, IsPrimitivePellAbelSol D P Q ∧ P.natDegree = n

theorem hasPrimitivePellAbelDeg_def (D : K[X]) (n : ℕ) :
    HasPrimitivePellAbelDeg D n ↔ ∃ P Q, IsPrimitivePellAbelSol D P Q ∧ P.natDegree = n := Iff.rfl

theorem IsPrimitivePellAbelSol.neg_left {D P Q : K[X]} (h : IsPrimitivePellAbelSol D P Q) :
    IsPrimitivePellAbelSol D (-P) Q :=
  ⟨h.1.neg_left, by simpa using h.2.1, fun P' Q' h' hpos ↦ by simpa using h.2.2 P' Q' h' hpos⟩

theorem IsPrimitivePellAbelSol.neg_right {D P Q : K[X]} (h : IsPrimitivePellAbelSol D P Q) :
    IsPrimitivePellAbelSol D P (-Q) := ⟨h.1.neg_right, h.2.1, h.2.2⟩

/-- Whenever a Pell–Abel equation admits a nontrivial solution, it admits a primitive solution. -/
theorem exists_isPrimitivePellAbelSol {D P₀ Q₀ : K[X]}
    (h : IsPellAbelSol D P₀ Q₀) (hpos : 0 < P₀.natDegree) :
    ∃ P Q, IsPrimitivePellAbelSol D P Q := by
  classical
  have hex : ∃ n, ∃ P Q, IsPellAbelSol D P Q ∧ 0 < P.natDegree ∧ P.natDegree = n :=
    ⟨P₀.natDegree, P₀, Q₀, h, hpos, rfl⟩
  obtain ⟨P, Q, hPQ, hPpos, hPdeg⟩ := Nat.find_spec hex
  exact ⟨P, Q, hPQ, hPpos, fun P' Q' h' hpos' ↦ hPdeg ▸ Nat.find_min' hex ⟨P', Q', h', hpos', rfl⟩⟩

/-- Any two primitive solutions for monic even-degree `D` agree up to signs when `2 ≠ 0`. -/
theorem IsPrimitivePellAbelSol.unique_up_to_sign {D P₁ Q₁ P₂ Q₂ : K[X]} {g : ℕ}
    (h2 : (2 : K) ≠ 0) (hD : D.Monic) (hD_deg : D.natDegree = 2 * g + 2)
    (h₁ : IsPrimitivePellAbelSol D P₁ Q₁) (h₂ : IsPrimitivePellAbelSol D P₂ Q₂) :
    (P₂ = P₁ ∨ P₂ = -P₁) ∧ (Q₂ = Q₁ ∨ Q₂ = -Q₁) := by
  have hdeg : P₁.natDegree = P₂.natDegree :=
    le_antisymm (h₁.2.2 P₂ Q₂ h₂.1 h₂.2.1) (h₂.2.2 P₁ Q₁ h₁.1 h₁.2.1)
  let s₁ : PellAbelSol D := ⟨P₁, Q₁, h₁.1⟩; let s₂ : PellAbelSol D := ⟨P₂, Q₂, h₂.1⟩
  have hQ₁ : s₁.Q ≠ 0 := (h₁.1.natDegree_P_pos_iff_Q_ne_zero hD (by omega)).mp h₁.2.1
  have hQ₂ : s₂.Q ≠ 0 := (h₂.1.natDegree_P_pos_iff_Q_ne_zero hD (by omega)).mp h₂.2.1
  have habs : (PellAbelSol.signedDegree s₂).natAbs = (PellAbelSol.signedDegree s₁).natAbs := by
    rw [PellAbelSol.natAbs_signedDegree hQ₂, PellAbelSol.natAbs_signedDegree hQ₁]; exact hdeg.symm
  rcases Int.natAbs_eq_natAbs_iff.mp habs with hsd | hsd
  · rcases PellAbelSol.eq_or_negOne_mul_of_signedDegree_eq h2 hD hD_deg hsd with heq | heq
    · exact ⟨Or.inl (congrArg PellAbelSol.P heq), Or.inl (congrArg PellAbelSol.Q heq)⟩
    · exact ⟨Or.inr (by simpa [s₁, s₂] using congrArg PellAbelSol.P heq),
        Or.inr (by simpa [s₁, s₂] using congrArg PellAbelSol.Q heq)⟩
  · have hsd' : PellAbelSol.signedDegree s₂ = PellAbelSol.signedDegree s₁⁻¹ := by
      rw [PellAbelSol.signedDegree_inv h2 hD (by omega), hsd]
    rcases PellAbelSol.eq_or_negOne_mul_of_signedDegree_eq h2 hD hD_deg hsd' with heq | heq
    · exact ⟨Or.inl (by simpa [s₁, s₂] using congrArg PellAbelSol.P heq),
        Or.inr (by simpa [s₁, s₂] using congrArg PellAbelSol.Q heq)⟩
    · exact ⟨Or.inr (by simpa [s₁, s₂] using congrArg PellAbelSol.P heq),
        Or.inl (by simpa [s₁, s₂] using congrArg PellAbelSol.Q heq)⟩

/-- Every nontrivial solution `(p, q)` is generated from a primitive solution `(P, Q)` by Chebyshev
composition `T_m ∘ P` and `(U_{m-1} ∘ P) * Q` up to signs, with `deg p = m * deg P`. -/
theorem IsPrimitivePellAbelSol.exists_chebyshev_of_isPellAbelSol {D P Q p q : K[X]} {g : ℕ}
    (h2 : (2 : K) ≠ 0) (hD : D.Monic) (hD_deg : D.natDegree = 2 * g + 2)
    (hprim : IsPrimitivePellAbelSol D P Q)
    (hsol : IsPellAbelSol D p q) (hpos : 0 < p.natDegree) :
    ∃ m : ℕ, 1 ≤ m ∧ p.natDegree = m * P.natDegree ∧
      (p = (Chebyshev.T K m).comp P ∨ p = -(Chebyshev.T K m).comp P) ∧
      (q = (Chebyshev.U K (↑(m - 1) : ℤ)).comp P * Q ∨
        q = -((Chebyshev.U K (↑(m - 1) : ℤ)).comp P * Q)) := by
  have hD_pos : 0 < D.natDegree := by omega
  have orient : ∀ (P' Q' : K[X]) (h' : IsPellAbelSol D P' Q'), 0 < P'.natDegree →
      ∃ u : PellAbelSol D, u.P = P' ∧ (u.Q = Q' ∨ u.Q = -Q') ∧
        PellAbelSol.signedDegree u = (P'.natDegree : ℤ) := fun P' Q' h' hp' ↦ by
    let u : PellAbelSol D := ⟨P', Q', h'⟩
    have huQ : u.Q ≠ 0 := (h'.natDegree_P_pos_iff_Q_ne_zero hD hD_pos).mp hp'
    have habs : (PellAbelSol.signedDegree u).natAbs = P'.natDegree :=
      PellAbelSol.natAbs_signedDegree huQ
    rcases Int.natAbs_eq (PellAbelSol.signedDegree u) with h | h
    · exact ⟨u, rfl, Or.inl rfl, by rw [h, habs]⟩
    · exact ⟨u⁻¹, rfl, Or.inr rfl, by
        rw [PellAbelSol.signedDegree_inv h2 hD hD_pos, h, neg_neg, habs]⟩
  obtain ⟨s₀, hs₀P, hs₀Q_sign, hs₀_sd⟩ := orient P Q hprim.1 hprim.2.1
  obtain ⟨t₀, ht₀P, ht₀Q_sign, ht₀_sd⟩ := orient p q hsol hpos
  set m := p.natDegree / P.natDegree; set r := p.natDegree % P.natDegree
  have hdiv : P.natDegree * m + r = p.natDegree := Nat.div_add_mod p.natDegree P.natDegree
  have hr_lt : r < P.natDegree := Nat.mod_lt p.natDegree hprim.2.1
  let u : PellAbelSol D := t₀ * (s₀ ^ m)⁻¹
  have hu_sd : PellAbelSol.signedDegree u = (r : ℤ) := by
    rw [PellAbelSol.signedDegree_mul h2 hD hD_deg, PellAbelSol.signedDegree_inv h2 hD hD_pos,
      PellAbelSol.signedDegree_pow h2 hD hD_deg, ht₀_sd, hs₀_sd]
    have hdivZ : (P.natDegree : ℤ) * (m : ℤ) + (r : ℤ) = (p.natDegree : ℤ) := by exact_mod_cast hdiv
    linarith
  have hr0 : r = 0 := by
    by_contra hr_ne
    have huQ : u.Q ≠ 0 := (PellAbelSol.signedDegree_eq_zero_iff hD hD_pos u).not.mp (by omega)
    have hu_pos : 0 < u.P.natDegree :=
      (u.isPellAbelSol.natDegree_P_pos_iff_Q_ne_zero hD hD_pos).mpr huQ
    have hu_deg : u.P.natDegree = r := by
      have := PellAbelSol.natAbs_signedDegree huQ; rw [hu_sd] at this; exact this.symm
    have hmin := hprim.2.2 u.P u.Q u.isPellAbelSol hu_pos; omega
  have hm_deg : p.natDegree = m * P.natDegree := by
    rw [hr0, add_zero, mul_comm] at hdiv; exact hdiv.symm
  have hm_pos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmp
    · rw [hm0, zero_mul] at hm_deg; omega
    · exact hmp
  have hsd_eq : PellAbelSol.signedDegree t₀ = PellAbelSol.signedDegree (s₀ ^ m) := by
    rw [ht₀_sd, PellAbelSol.signedDegree_pow h2 hD hD_deg, hs₀_sd, hm_deg]; push_cast; ring
  have hpowP : (s₀ ^ m).P = (Chebyshev.T K m).comp P := by rw [PellAbelSol.pow_P, hs₀P]
  have hpowQ : (s₀ ^ m).Q = (Chebyshev.U K (↑(m - 1) : ℤ)).comp P * Q ∨
      (s₀ ^ m).Q = -((Chebyshev.U K (↑(m - 1) : ℤ)).comp P * Q) := by
    rw [PellAbelSol.pow_Q s₀ hm_pos, hs₀P]
    rcases hs₀Q_sign with h | h <;> [exact Or.inl (by rw [h]); exact Or.inr (by rw [h, mul_neg])]
  refine ⟨m, hm_pos, hm_deg, ?_, ?_⟩
  · rcases PellAbelSol.eq_or_negOne_mul_of_signedDegree_eq h2 hD hD_deg hsd_eq with heq | heq
    · exact Or.inl (by rw [← ht₀P, heq, hpowP])
    · exact Or.inr (by rw [← ht₀P, heq, PellAbelSol.negOne_mul_P, hpowP])
  · rcases PellAbelSol.eq_or_negOne_mul_of_signedDegree_eq h2 hD hD_deg hsd_eq with heq | heq <;>
      have hq0 := congrArg PellAbelSol.Q heq
    · rcases ht₀Q_sign with hqt | hqt <;> rcases hpowQ with hqpow | hqpow
      · exact Or.inl (by rw [← hqt, hq0, hqpow])
      · exact Or.inr (by rw [← hqt, hq0, hqpow])
      · exact Or.inr (by rw [← neg_eq_iff_eq_neg.mpr hqt, hq0, hqpow])
      · exact Or.inl (by rw [← neg_eq_iff_eq_neg.mpr hqt, hq0, hqpow, neg_neg])
    · simp only [PellAbelSol.negOne_mul_Q] at hq0
      rcases ht₀Q_sign with hqt | hqt <;> rcases hpowQ with hqpow | hqpow
      · exact Or.inr (by rw [← hqt, hq0, hqpow])
      · exact Or.inl (by rw [← hqt, hq0, hqpow, neg_neg])
      · exact Or.inl (by rw [← neg_eq_iff_eq_neg.mpr hqt, hq0, hqpow, neg_neg])
      · exact Or.inr (by rw [← neg_eq_iff_eq_neg.mpr hqt, hq0, hqpow, neg_neg])

/-- No monic degree `2 * g + 2` polynomial has a primitive solution of degree `< g + 1`. -/
theorem not_hasPrimitivePellAbelDeg_of_lt {D : K[X]} {g n : ℕ}
    (hD : D.Monic) (hD_deg : D.natDegree = 2 * g + 2) (hn : n < g + 1) :
    ¬ HasPrimitivePellAbelDeg D n := by
  rintro ⟨P, Q, hprim, rfl⟩
  have hle := hprim.1.genus_add_one_le_natDegree hD hD_deg hprim.2.1; omega

/-- `(X, 1)` is a primitive Pell–Abel solution for `X ^ 2 - 1`. -/
theorem isPrimitivePellAbelSol_X_sq_sub_one : IsPrimitivePellAbelSol (X ^ 2 - 1 : K[X]) X 1 := by
  refine ⟨by simp [IsPellAbelSol], by simp, fun P' Q' _ hpos ↦ ?_⟩; rw [natDegree_X]; omega

theorem hasPrimitivePellAbelDeg_X_sq_sub_one_iff (n : ℕ) :
    HasPrimitivePellAbelDeg (X ^ 2 - 1 : K[X]) n ↔ n = 1 := by
  constructor
  · rintro ⟨P, Q, hprim, rfl⟩
    have h1 := isPrimitivePellAbelSol_X_sq_sub_one (K := K)
    have hle1 := hprim.2.2 X 1 h1.1 h1.2.1; have hle2 := h1.2.2 P Q hprim.1 hprim.2.1
    simp only [natDegree_X] at hle1 hle2; omega
  · rintro rfl; exact ⟨X, 1, isPrimitivePellAbelSol_X_sq_sub_one, by simp⟩

end FieldBasic

/-! ### Section 3: Affine Group Action and Finite Stabilizers -/

section AffineAction

variable {K : Type*} [Field K]

private lemma natDegree_linear_affine (a : Kˣ) (b : K) :
    (C (a : K) * X + C b).natDegree = 1 := by
  have h1 : (C (a : K) * X).natDegree = 1 := by rw [natDegree_C_mul a.ne_zero, natDegree_X]
  rw [natDegree_add_eq_left_of_natDegree_lt (by simp [h1]), h1]

private lemma leadingCoeff_linear_affine (a : Kˣ) (b : K) :
    (C (a : K) * X + C b).leadingCoeff = (a : K) := by
  rw [leadingCoeff, natDegree_linear_affine, coeff_add, coeff_C_mul_X, coeff_C_succ, add_zero]; simp

/-- Monicity-preserving affine action `(a, b) · D = a^(-deg D) * D(a X + b)` on `K[X]`. -/
noncomputable def affinePolyAct (a : Kˣ) (b : K) (D : K[X]) : K[X] :=
  C ((a : K)⁻¹ ^ D.natDegree) * D.comp (C (a : K) * X + C b)

theorem affinePolyAct_def (a : Kˣ) (b : K) (D : K[X]) :
    affinePolyAct a b D = C ((a : K)⁻¹ ^ D.natDegree) * D.comp (C (a : K) * X + C b) := rfl

@[simp] theorem affinePolyAct_one_zero (D : K[X]) : affinePolyAct (1 : Kˣ) (0 : K) D = D := by
  simp [affinePolyAct]

theorem affinePolyAct_natDegree (a : Kˣ) (b : K) (D : K[X]) :
    (affinePolyAct a b D).natDegree = D.natDegree := by
  rw [affinePolyAct, natDegree_C_mul (pow_ne_zero _ (inv_ne_zero a.ne_zero)), natDegree_comp,
    natDegree_linear_affine, mul_one]

theorem affinePolyAct_leadingCoeff (a : Kˣ) (b : K) (D : K[X]) :
    (affinePolyAct a b D).leadingCoeff = D.leadingCoeff := by
  by_cases hD : D = 0
  · simp [affinePolyAct, hD]
  · rw [affinePolyAct, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_comp (by rw [natDegree_linear_affine]; omega), leadingCoeff_linear_affine]
    have hinv : (a : K)⁻¹ ^ D.natDegree * (a : K) ^ D.natDegree = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ a.ne_zero, one_pow]
    linear_combination D.leadingCoeff * hinv

theorem affinePolyAct_monic {D : K[X]} (a : Kˣ) (b : K) (hD : D.Monic) :
    (affinePolyAct a b D).Monic := by rw [Monic, affinePolyAct_leadingCoeff, hD.leadingCoeff]

theorem affinePolyAct_comp_eq (a₁ a₂ : Kˣ) (b₁ b₂ : K) (D : K[X]) :
    affinePolyAct a₁ b₁ (affinePolyAct a₂ b₂ D) =
      affinePolyAct (a₂ * a₁) ((a₂ : K) * b₁ + b₂) D := by
  rw [affinePolyAct, affinePolyAct_natDegree, affinePolyAct, mul_comp, C_comp, ← mul_assoc,
    ← C_mul, comp_assoc]
  congr 1
  · congr 1; rw [← mul_pow, mul_comm (a₁ : K)⁻¹, ← mul_inv, Units.val_mul]
  · congr 1; simp only [add_comp, mul_comp, C_comp, X_comp, map_add, map_mul, Units.val_mul]; ring

theorem affinePolyAct_eval (a : Kˣ) (b : K) (D : K[X]) (x : K) :
    (affinePolyAct a b D).eval x = (a : K)⁻¹ ^ D.natDegree * D.eval ((a : K) * x + b) := by
  simp [affinePolyAct, eval_comp]

theorem affinePolyAct_squarefree {D : K[X]} (a : Kˣ) (b : K) (hD : Squarefree D) :
    Squarefree (affinePolyAct a b D) := by
  have hlin1 : (C (a : K) * X + C b).comp (C (a : K)⁻¹ * X + C (-(a : K)⁻¹ * b)) = X := by
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [mul_add, ← mul_assoc, ← C_mul, mul_inv_cancel₀ a.ne_zero, C_1, one_mul, add_assoc,
      ← C_mul, ← C_add, show (a : K) * (-(a : K)⁻¹ * b) + b = 0 by field_simp [a.ne_zero]; ring,
      C_0, add_zero]
  have hlin2 : (C (a : K)⁻¹ * X + C (-(a : K)⁻¹ * b)).comp (C (a : K) * X + C b) = X := by
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [mul_add, ← mul_assoc, ← C_mul, inv_mul_cancel₀ a.ne_zero, C_1, one_mul, add_assoc,
      ← C_mul, ← C_add, show (a : K)⁻¹ * b + -(a : K)⁻¹ * b = 0 by ring, C_0, add_zero]
  have hsq_comp : Squarefree (D.comp (C (a : K) * X + C b)) := by
    intro x ⟨y, hy⟩
    have hy' : (x.comp (C (a : K)⁻¹ * X + C (-(a : K)⁻¹ * b))) *
        (x.comp (C (a : K)⁻¹ * X + C (-(a : K)⁻¹ * b))) ∣ D := by
      refine ⟨y.comp (C (a : K)⁻¹ * X + C (-(a : K)⁻¹ * b)), ?_⟩
      have h := congrArg (fun p : K[X] ↦ p.comp (C (a : K)⁻¹ * X + C (-(a : K)⁻¹ * b))) hy
      simpa only [comp_assoc, hlin1, comp_X, mul_comp] using h
    obtain ⟨u, hu⟩ := hD _ hy'
    exact ⟨u.map (compRingHom (C (a : K) * X + C b)), by
      change (u : K[X]).comp (C (a : K) * X + C b) = x; rw [hu, comp_assoc, hlin2, comp_X]⟩
  obtain ⟨u, hu⟩ := isUnit_C.mpr (pow_ne_zero D.natDegree (inv_ne_zero a.ne_zero)).isUnit
  rw [affinePolyAct, ← hu]; exact fun x hx ↦ hsq_comp x (Units.dvd_mul_left.mp hx)

/-- Left `MulAction` of `TauCeti.AffineGroup K` on `K[X]` via `affinePolyAct`. -/
@[instance_reducible]
noncomputable def affineGroupPolyAction : MulAction (TauCeti.AffineGroup K) K[X] where
  smul g D := affinePolyAct g.right⁻¹ (-((g.right : K)⁻¹) * g.left.toAdd) D
  one_smul D := by
    simp only [HSMul.hSMul, SMul.smul]
    change affinePolyAct (1 : Kˣ)⁻¹ (-((1 : Kˣ) : K)⁻¹ * (1 : Multiplicative K).toAdd) D = D
    simp [affinePolyAct_one_zero]
  mul_smul g h D := by
    simp only [HSMul.hSMul, SMul.smul]
    change affinePolyAct (g * h).right⁻¹ (-(((g * h).right : K)⁻¹) * (g * h).left.toAdd) D =
      affinePolyAct g.right⁻¹ (-((g.right : K)⁻¹) * g.left.toAdd)
        (affinePolyAct h.right⁻¹ (-((h.right : K)⁻¹) * h.left.toAdd) D)
    rw [affinePolyAct_comp_eq, SemidirectProduct.mul_right, mul_inv_rev]
    congr 1
    simp only [SemidirectProduct.mul_left, toAdd_mul,
      TauCeti.affineAction_apply_toAdd, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp [g.right.ne_zero, h.right.ne_zero]; ring

theorem isPellAbelSol_affinePolyAct {D P Q : K[X]} {g : ℕ}
    (hD_deg : D.natDegree = 2 * g + 2) (a : Kˣ) (b : K) (h : IsPellAbelSol D P Q) :
    IsPellAbelSol (affinePolyAct a b D) (P.comp (C (a : K) * X + C b))
      (C ((a : K) ^ (g + 1)) * Q.comp (C (a : K) * X + C b)) := by
  rw [IsPellAbelSol] at h ⊢
  have hcomp := congrArg (fun f : K[X] ↦ f.comp (C (a : K) * X + C b)) h
  simp only [sub_comp, mul_comp, pow_comp, one_comp] at hcomp
  rw [affinePolyAct, hD_deg]
  have hcancel : C ((a : K)⁻¹ ^ (2 * g + 2)) * C ((a : K) ^ (g + 1)) ^ 2 = 1 := by
    rw [← C_pow, ← C_mul, ← pow_mul, show (g + 1) * 2 = 2 * g + 2 by omega, ← mul_pow,
      inv_mul_cancel₀ a.ne_zero, one_pow, C_1]
  linear_combination hcomp - (D.comp (C (a : K) * X + C b) * Q.comp (C (a : K) * X + C b) ^ 2) *
    hcancel

theorem hasPrimitivePellAbelDeg_affinePolyAct_iff {D : K[X]} {g n : ℕ}
    (hD_deg : D.natDegree = 2 * g + 2) (a : Kˣ) (b : K) :
    HasPrimitivePellAbelDeg (affinePolyAct a b D) n ↔ HasPrimitivePellAbelDeg D n := by
  have hback_eq : ∀ (a₀ : Kˣ) (b₀ : K) (D₀ : K[X]),
      affinePolyAct a₀⁻¹ (-(a₀⁻¹ : K) * b₀) (affinePolyAct a₀ b₀ D₀) = D₀ := fun a₀ b₀ D₀ ↦ by
    rw [affinePolyAct_comp_eq, mul_inv_cancel,
      show (a₀ : K) * (-(a₀⁻¹ : K) * b₀) + b₀ = 0 by field_simp [a₀.ne_zero]; ring,
      affinePolyAct_one_zero]
  suffices hfwd : ∀ (D₀ : K[X]) (a₀ : Kˣ) (b₀ : K), D₀.natDegree = 2 * g + 2 →
      HasPrimitivePellAbelDeg D₀ n → HasPrimitivePellAbelDeg (affinePolyAct a₀ b₀ D₀) n by
    refine ⟨fun h ↦ ?_, hfwd D a b hD_deg⟩
    have hinv := hfwd (affinePolyAct a b D) a⁻¹ (-(a⁻¹ : K) * b)
      (by rw [affinePolyAct_natDegree, hD_deg]) h
    rwa [hback_eq] at hinv
  intro D₀ a₀ b₀ hD₀ ⟨P, Q, hprim, hdeg⟩
  refine ⟨P.comp (C (a₀ : K) * X + C b₀),
    C ((a₀ : K) ^ (g + 1)) * Q.comp (C (a₀ : K) * X + C b₀), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact isPellAbelSol_affinePolyAct hD₀ a₀ b₀ hprim.1
  · rw [natDegree_comp, natDegree_linear_affine, mul_one]; exact hprim.2.1
  · intro P' Q' h' hpos'
    have hsol0 := isPellAbelSol_affinePolyAct
      (by rw [affinePolyAct_natDegree, hD₀]) a₀⁻¹ (-(a₀⁻¹ : K) * b₀) h'
    rw [hback_eq] at hsol0
    have hdeg' :
        (P'.comp (C (↑a₀⁻¹ : K) * X + C (-(a₀ : K)⁻¹ * b₀))).natDegree = P'.natDegree := by
      rw [natDegree_comp, natDegree_linear_affine a₀⁻¹ _, mul_one]
    have hmin := hprim.2.2 _ _ hsol0 (by rw [hdeg']; exact hpos')
    rw [natDegree_comp, natDegree_linear_affine, mul_one]; rwa [hdeg'] at hmin
  · rw [natDegree_comp, natDegree_linear_affine, mul_one, hdeg]

/-- Every monic squarefree quadratic over an algebraically closed field (`2 ≠ 0`) lies in the
affine orbit of `X ^ 2 - 1`. -/
theorem exists_affinePolyAct_X_sq_sub_one [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    {D : K[X]} (hD : D.Monic) (hD_deg : D.natDegree = 2) (hsq : Squarefree D) :
    ∃ (a : Kˣ) (b : K), affinePolyAct a b D = X ^ 2 - 1 := by
  have hsplit : D.Splits := IsAlgClosed.splits D
  obtain ⟨r₁, r₂, hroots⟩ := Multiset.card_eq_two.mp
    (by rw [hsplit.natDegree_eq_card_roots.symm, hD_deg] : D.roots.card = 2)
  have hD_eq : D = (X - C r₁) * (X - C r₂) := by
    have hp := hsplit.eq_prod_roots; rw [hD.leadingCoeff, C_1, one_mul, hroots] at hp
    simpa [mul_comm] using hp
  have hne : r₁ ≠ r₂ := fun heq ↦ by
    rw [heq, ← sq] at hD_eq; exact not_isUnit_X_sub_C r₂ (hsq (X - C r₂) (by rw [hD_eq, sq]))
  set a₀ : K := (r₁ - r₂) / 2; set b₀ : K := (r₁ + r₂) / 2
  have ha₀ : a₀ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) h2
  refine ⟨Units.mk0 a₀ ha₀, b₀, ?_⟩
  rw [affinePolyAct, hD_deg, hD_eq, mul_comp, sub_comp, sub_comp, X_comp, C_comp, C_comp]
  have h1 : b₀ - r₁ = -a₀ := by simp only [a₀, b₀]; field_simp [h2]; ring
  have h2' : b₀ - r₂ = a₀ := by simp only [a₀, b₀]; field_simp [h2]; ring
  have hfac1 : C a₀ * X + C b₀ - C r₁ = C a₀ * (X - 1) := by
    rw [add_sub_assoc, ← C_sub, h1, map_neg]; ring
  have hfac2 : C a₀ * X + C b₀ - C r₂ = C a₀ * (X + 1) := by
    rw [add_sub_assoc, ← C_sub, h2']; ring
  simp only [Units.val_mk0, hfac1, hfac2]
  have hc : C (a₀⁻¹ ^ 2) * (C a₀ * C a₀) = 1 := by
    rw [← C_mul, ← C_mul, show a₀⁻¹ ^ 2 * (a₀ * a₀) = 1 by field_simp [ha₀], C_1]
  linear_combination ((X - 1) * (X + 1)) * hc

/-- Every monic squarefree quadratic over an algebraically closed field (`2 ≠ 0`) has primitive
Pell–Abel degree `1` and no other. -/
theorem hasPrimitivePellAbelDeg_iff_of_deg_two [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    {D : K[X]} (hD : D.Monic) (hD_deg : D.natDegree = 2) (hsq : Squarefree D) (n : ℕ) :
    HasPrimitivePellAbelDeg D n ↔ n = 1 := by
  obtain ⟨a, b, hab⟩ := exists_affinePolyAct_X_sq_sub_one h2 hD hD_deg hsq
  rw [← hasPrimitivePellAbelDeg_affinePolyAct_iff (g := 0) (by omega) a b, hab,
    hasPrimitivePellAbelDeg_X_sq_sub_one_iff]

private lemma nodup_roots_of_squarefree {D : K[X]} (hsq : Squarefree D) : D.roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro r; rw [count_roots]; by_contra hgt
  have h2dvd : (X - C r) ^ 2 ∣ D :=
    (pow_dvd_pow (X - C r) (by omega : 2 ≤ D.rootMultiplicity r)).trans
      (pow_rootMultiplicity_dvd D r)
  exact not_isUnit_X_sub_C r (hsq (X - C r) (by simpa [sq] using h2dvd))

/-- The affine stabilizer of a monic squarefree polynomial of degree `≥ 2` over an algebraically
closed field is finite. -/
theorem finite_affinePolyAct_stabilizer [IsAlgClosed K]
    {D : K[X]} (hD : D.Monic) (hsq : Squarefree D) (hdeg : 2 ≤ D.natDegree) :
    {p : Kˣ × K | affinePolyAct p.1 p.2 D = D}.Finite := by
  classical
  have hcard : D.roots.toFinset.card = D.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots_of_squarefree hsq),
      ← (IsAlgClosed.splits D).natDegree_eq_card_roots]
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < D.roots.toFinset.card)
  have hroot₁ : D.eval e₁ = 0 := (mem_roots hD.ne_zero).mp (Multiset.mem_toFinset.mp he₁)
  have hroot₂ : D.eval e₂ = 0 := (mem_roots hD.ne_zero).mp (Multiset.mem_toFinset.mp he₂)
  let f : Kˣ × K → K × K := fun p ↦ ((p.1 : K) * e₁ + p.2, (p.1 : K) * e₂ + p.2)
  have hf_inj : Function.Injective f := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; simp only [f, Prod.mk.injEq] at h
    have ha_eq : (a₁ : K) = (a₂ : K) := sub_eq_zero.mp ((mul_eq_zero.mp
      (show ((a₁ : K) - (a₂ : K)) * (e₁ - e₂) = 0 by linear_combination h.1 - h.2)).resolve_right
      (sub_ne_zero.mpr hne))
    exact Prod.ext (Units.ext ha_eq) (by linear_combination h.1 - ha_eq * e₁)
  have hsub : f '' {p : Kˣ × K | affinePolyAct p.1 p.2 D = D} ⊆
      (D.roots.toFinset : Set K) ×ˢ (D.roots.toFinset : Set K) := by
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩; simp only [Set.mem_ofPred_eq] at hab
    have hr : ∀ e, D.eval e = 0 → D.eval ((a : K) * e + b) = 0 := fun e he ↦ by
      have h0 := congrArg (eval e) hab; rw [affinePolyAct_eval, he] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (inv_ne_zero a.ne_zero))
    exact ⟨Multiset.mem_toFinset.mpr ((mem_roots hD.ne_zero).mpr (hr e₁ hroot₁)),
      Multiset.mem_toFinset.mpr ((mem_roots hD.ne_zero).mpr (hr e₂ hroot₂))⟩
  exact Set.Finite.of_finite_image
    ((D.roots.toFinset.finite_toSet.prod D.roots.toFinset.finite_toSet).subset hsub) hf_inj.injOn

end AffineAction

/-! ### Section 4: Degree Partition Invariant and Admissible Partition Counting -/

section DegreePartition

variable {K : Type*} [Field K]

/-- Finite set of roots `e` of `D` at which `P(e) = 1`. -/
noncomputable def pellAbelPosRoots (D P : K[X]) : Finset K := by
  classical exact D.roots.toFinset.filter (fun e ↦ P.eval e = 1)

/-- Finite set of roots `e` of `D` at which `P(e) = -1`. -/
noncomputable def pellAbelNegRoots (D P : K[X]) : Finset K := by
  classical exact D.roots.toFinset.filter (fun e ↦ P.eval e = -1)

theorem mem_pellAbelPosRoots_iff {D P : K[X]} (hD : D ≠ 0) {e : K} :
    e ∈ pellAbelPosRoots D P ↔ D.eval e = 0 ∧ P.eval e = 1 := by
  classical simp [pellAbelPosRoots, mem_roots hD]

theorem mem_pellAbelNegRoots_iff {D P : K[X]} (hD : D ≠ 0) {e : K} :
    e ∈ pellAbelNegRoots D P ↔ D.eval e = 0 ∧ P.eval e = -1 := by
  classical simp [pellAbelNegRoots, mem_roots hD]

/-- Unordered degree partition invariant `(|E⁻|, |E⁺|) ∈ Sym2 ℕ`. -/
noncomputable def pellAbelDegreePartition (D P : K[X]) : Sym2 ℕ :=
  s((pellAbelNegRoots D P).card, (pellAbelPosRoots D P).card)

theorem pellAbelDegreePartition_def (D P : K[X]) :
    pellAbelDegreePartition D P = s((pellAbelNegRoots D P).card, (pellAbelPosRoots D P).card) := rfl

/-- Smaller part `min(|E⁻|, |E⁺|)` of the degree partition invariant. -/
noncomputable def pellAbelMinPart (D P : K[X]) : ℕ :=
  min (pellAbelNegRoots D P).card (pellAbelPosRoots D P).card

theorem pellAbelMinPart_def (D P : K[X]) :
    pellAbelMinPart D P = min (pellAbelNegRoots D P).card (pellAbelPosRoots D P).card := rfl

@[simp] theorem pellAbelPosRoots_neg (D P : K[X]) :
    pellAbelPosRoots D (-P) = pellAbelNegRoots D P := by
  classical ext e; simp [pellAbelPosRoots, pellAbelNegRoots, neg_eq_iff_eq_neg]

@[simp] theorem pellAbelNegRoots_neg (D P : K[X]) :
    pellAbelNegRoots D (-P) = pellAbelPosRoots D P := by
  classical ext e; simp [pellAbelPosRoots, pellAbelNegRoots]

@[simp] theorem pellAbelDegreePartition_neg (D P : K[X]) :
    pellAbelDegreePartition D (-P) = pellAbelDegreePartition D P := by
  simp [pellAbelDegreePartition, Sym2.eq_swap]

@[simp] theorem pellAbelMinPart_neg (D P : K[X]) :
    pellAbelMinPart D (-P) = pellAbelMinPart D P := by simp [pellAbelMinPart, min_comm]

theorem IsPellAbelSol.eval_root_eq_one_or_neg_one {D P Q : K[X]}
    (h : IsPellAbelSol D P Q) {e : K} (he : D.eval e = 0) : P.eval e = 1 ∨ P.eval e = -1 := by
  have hev := congrArg (eval e) h
  simp only [eval_sub, eval_pow, eval_mul, eval_one, he, zero_mul, sub_zero] at hev
  exact sq_eq_one_iff.mp hev

theorem IsPellAbelSol.card_pellAbelPosRoots_add_card_pellAbelNegRoots
    [IsAlgClosed K] (h2 : (2 : K) ≠ 0) {D P Q : K[X]} {g : ℕ}
    (hD : D.Monic) (hD_deg : D.natDegree = 2 * g + 2) (hsq : Squarefree D)
    (h : IsPellAbelSol D P Q) :
    (pellAbelPosRoots D P).card + (pellAbelNegRoots D P).card = 2 * g + 2 := by
  classical
  have hdisj : Disjoint (pellAbelPosRoots D P) (pellAbelNegRoots D P) :=
    Finset.disjoint_left.mpr fun e hp hn ↦ by
      rw [mem_pellAbelPosRoots_iff hD.ne_zero] at hp; rw [mem_pellAbelNegRoots_iff hD.ne_zero] at hn
      exact h2 (by linear_combination hp.2.symm - hn.2.symm)
  have hunion : pellAbelPosRoots D P ∪ pellAbelNegRoots D P = D.roots.toFinset := by
    ext e
    simp only [Finset.mem_union, mem_pellAbelPosRoots_iff hD.ne_zero,
      mem_pellAbelNegRoots_iff hD.ne_zero, Multiset.mem_toFinset, mem_roots hD.ne_zero]
    exact ⟨fun h' ↦ h'.elim And.left And.left, fun h0 ↦
      (h.eval_root_eq_one_or_neg_one h0).elim (fun h1 ↦ Or.inl ⟨h0, h1⟩) (fun h1 ↦ Or.inr ⟨h0, h1⟩)⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion,
    Multiset.toFinset_card_of_nodup (nodup_roots_of_squarefree hsq),
    ← (IsAlgClosed.splits D).natDegree_eq_card_roots, hD_deg]

theorem card_pellAbelPosRoots_affinePolyAct {D P : K[X]} (hD : D ≠ 0) (a : Kˣ) (b : K) :
    (pellAbelPosRoots (affinePolyAct a b D) (P.comp (C (a : K) * X + C b))).card =
      (pellAbelPosRoots D P).card := by
  classical
  have hD' : affinePolyAct a b D ≠ 0 := fun h0 ↦ by
    have := affinePolyAct_leadingCoeff a b D
    rw [h0, leadingCoeff_zero] at this; exact hD (leadingCoeff_eq_zero.mp this.symm)
  refine Finset.card_bij (fun x _ ↦ (a : K) * x + b) ?_ ?_ ?_
  · intro x hx
    rw [mem_pellAbelPosRoots_iff hD', affinePolyAct_eval] at hx; rw [mem_pellAbelPosRoots_iff hD]
    exact ⟨(mul_eq_zero.mp hx.1).resolve_left (pow_ne_zero _ (inv_ne_zero a.ne_zero)),
      by simpa [eval_comp] using hx.2⟩
  · intro x₁ _ x₂ _ heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      (show (a : K) * (x₁ - x₂) = 0 by linear_combination heq)).resolve_left a.ne_zero)
  · intro y hy
    rw [mem_pellAbelPosRoots_iff hD] at hy
    refine ⟨(a : K)⁻¹ * (y - b), ?_, by field_simp [a.ne_zero]; ring⟩
    rw [mem_pellAbelPosRoots_iff hD', affinePolyAct_eval, eval_comp]
    have heq : (a : K) * ((a : K)⁻¹ * (y - b)) + b = y := by field_simp [a.ne_zero]; ring
    simp only [eval_add, eval_mul, eval_C, eval_X, heq, hy.1, mul_zero, hy.2, and_self]

theorem card_pellAbelNegRoots_affinePolyAct {D P : K[X]} (hD : D ≠ 0) (a : Kˣ) (b : K) :
    (pellAbelNegRoots (affinePolyAct a b D) (P.comp (C (a : K) * X + C b))).card =
      (pellAbelNegRoots D P).card := by
  simpa [neg_comp, pellAbelPosRoots_neg] using
    card_pellAbelPosRoots_affinePolyAct (P := -P) hD a b

theorem pellAbelDegreePartition_affinePolyAct {D P : K[X]} (hD : D ≠ 0) (a : Kˣ) (b : K) :
    pellAbelDegreePartition (affinePolyAct a b D) (P.comp (C (a : K) * X + C b)) =
      pellAbelDegreePartition D P := by
  rw [pellAbelDegreePartition, pellAbelDegreePartition,
    card_pellAbelNegRoots_affinePolyAct hD a b, card_pellAbelPosRoots_affinePolyAct hD a b]

private theorem exists_sq_factorization_sub_one [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    {D P Q : K[X]} (hD : D.Monic) (hsq : Squarefree D)
    (h : IsPellAbelSol D P Q) (hpos : 0 < P.natDegree) :
    ∃ (c : K) (U : K[X]), c ≠ 0 ∧
      P - 1 = C c * (∏ e ∈ pellAbelPosRoots D P, (X - C e)) * U ^ 2 := by
  classical
  have hP1_ne : P - 1 ≠ 0 := fun h0 ↦ by
    rw [sub_eq_zero.mp h0, natDegree_one] at hpos; omega
  have hP1p_ne : P + 1 ≠ 0 := fun h0 ↦ by
    rw [eq_neg_of_add_eq_zero_left h0, natDegree_neg, natDegree_one] at hpos; omega
  have hfac : (P - 1) * (P + 1) = D * Q ^ 2 := by rw [IsPellAbelSol] at h; linear_combination h
  have hQ_ne : Q ≠ 0 := fun hQ0 ↦ by
    rw [hQ0, zero_pow two_ne_zero, mul_zero] at hfac
    exact (mul_eq_zero.mp hfac).elim hP1_ne hP1p_ne
  have hmult_parity : ∀ r : K,
      (P - 1).rootMultiplicity r =
        (if r ∈ pellAbelPosRoots D P then 1 else 0) + 2 * ((P - 1).rootMultiplicity r / 2) := by
    intro r
    have hsum : (P - 1).rootMultiplicity r + (P + 1).rootMultiplicity r =
        D.rootMultiplicity r + 2 * Q.rootMultiplicity r := by
      have hlhs := rootMultiplicity_mul (mul_ne_zero hP1_ne hP1p_ne) (x := r)
      have hrhs := rootMultiplicity_mul (mul_ne_zero hD.ne_zero (pow_ne_zero 2 hQ_ne)) (x := r)
      have hsqQ : (Q ^ 2).rootMultiplicity r = 2 * Q.rootMultiplicity r := by
        rw [sq, rootMultiplicity_mul (mul_ne_zero hQ_ne hQ_ne)]; omega
      rw [hfac] at hlhs; rw [← hlhs, hrhs, hsqQ]
    by_cases hr : P.eval r = 1
    · have hrm_plus : (P + 1).rootMultiplicity r = 0 :=
        rootMultiplicity_eq_zero
          (by simp only [IsRoot, eval_add, eval_one, hr]; rwa [one_add_one_eq_two])
      rw [hrm_plus, add_zero] at hsum
      by_cases hDr : D.eval r = 0
      · have hmem : r ∈ pellAbelPosRoots D P := (mem_pellAbelPosRoots_iff hD.ne_zero).mpr ⟨hDr, hr⟩
        have hrm_D : D.rootMultiplicity r = 1 := le_antisymm
          (by rw [← count_roots]
              exact Multiset.nodup_iff_count_le_one.mp (nodup_roots_of_squarefree hsq) r)
          ((rootMultiplicity_pos hD.ne_zero).mpr hDr)
        simp only [hmem, ↓reduceIte]; omega
      · have hmem : r ∉ pellAbelPosRoots D P := fun hm ↦
          hDr ((mem_pellAbelPosRoots_iff hD.ne_zero).mp hm).1
        have hrm_D : D.rootMultiplicity r = 0 :=
          rootMultiplicity_eq_zero (by simpa [IsRoot] using hDr)
        simp only [hmem, ↓reduceIte]; omega
    · have hrm_sub : (P - 1).rootMultiplicity r = 0 :=
        rootMultiplicity_eq_zero (by simp [IsRoot, sub_eq_zero, hr])
      have hmem : r ∉ pellAbelPosRoots D P := fun hm ↦
        hr ((mem_pellAbelPosRoots_iff hD.ne_zero).mp hm).2
      simp only [hrm_sub, hmem, ↓reduceIte, Nat.zero_div, mul_zero, add_zero]
  let U : K[X] := ∏ r ∈ (P - 1).roots.toFinset, (X - C r) ^ ((P - 1).rootMultiplicity r / 2)
  have hsub_roots : pellAbelPosRoots D P ⊆ (P - 1).roots.toFinset := fun r hr ↦ by
    rw [mem_pellAbelPosRoots_iff hD.ne_zero] at hr
    rw [Multiset.mem_toFinset, mem_roots hP1_ne, IsRoot, eval_sub, eval_one, hr.2, sub_self]
  have hprod : P - 1 = C (P - 1).leadingCoeff *
      ∏ r ∈ (P - 1).roots.toFinset, (X - C r) ^ ((P - 1).rootMultiplicity r) := by
    have hp := (IsAlgClosed.splits (P - 1)).eq_prod_roots
    rw [Finset.prod_multiset_map_count] at hp; simpa [count_roots] using hp
  have hsplit_prod :
      ∏ r ∈ (P - 1).roots.toFinset, (X - C r) ^ (P - 1).rootMultiplicity r =
        (∏ r ∈ pellAbelPosRoots D P, (X - C r)) * U ^ 2 := by
    have h1 : ∏ r ∈ (P - 1).roots.toFinset, (X - C r) ^ (P - 1).rootMultiplicity r =
        (∏ r ∈ (P - 1).roots.toFinset, (X - C r) ^ (if r ∈ pellAbelPosRoots D P then 1 else 0)) *
        (∏ r ∈ (P - 1).roots.toFinset, (X - C r) ^ (2 * ((P - 1).rootMultiplicity r / 2))) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ ↦ by rw [← pow_add, ← hmult_parity r]
    rw [h1]; congr 1
    · rw [← Finset.prod_subset hsub_roots (fun r _ hr ↦ by simp [hr])]
      exact Finset.prod_congr rfl fun r hr ↦ by simp [hr]
    · rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
  exact ⟨(P - 1).leadingCoeff, U, leadingCoeff_ne_zero.mpr hP1_ne, by
    rw [mul_assoc, ← hsplit_prod, ← hprod]⟩

/-- For any polynomial `P` of positive degree, `|E⁺| ≤ deg P`. -/
theorem card_pellAbelPosRoots_le {D P : K[X]} (hD : D ≠ 0) (hpos : 0 < P.natDegree) :
    (pellAbelPosRoots D P).card ≤ P.natDegree := by
  classical
  have hP1_ne : P - 1 ≠ 0 := fun h0 ↦ by rw [sub_eq_zero.mp h0, natDegree_one] at hpos; omega
  have hsub : pellAbelPosRoots D P ⊆ (P - 1).roots.toFinset := fun e he ↦ by
    rw [mem_pellAbelPosRoots_iff hD] at he
    rw [Multiset.mem_toFinset, mem_roots hP1_ne, IsRoot, eval_sub, eval_one, he.2, sub_self]
  calc (pellAbelPosRoots D P).card
      ≤ (P - 1).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (P - 1).roots.card := Multiset.toFinset_card_le _
    _ ≤ (P - 1).natDegree := card_roots' _
    _ = P.natDegree := by
        rw [sub_eq_add_neg]; exact natDegree_add_eq_left_of_natDegree_lt (by simpa using hpos)

/-- For any polynomial `P` of positive degree, `|E⁻| ≤ deg P`. -/
theorem card_pellAbelNegRoots_le {D P : K[X]} (hD : D ≠ 0) (hpos : 0 < P.natDegree) :
    (pellAbelNegRoots D P).card ≤ P.natDegree := by
  simpa [pellAbelPosRoots_neg] using
    card_pellAbelPosRoots_le (D := D) (P := -P) hD (by simpa using hpos)

/-- Parity restriction: `|E⁺| ≡ deg P (mod 2)` over an algebraically closed field (`2 ≠ 0`). -/
theorem IsPellAbelSol.card_pellAbelPosRoots_mod_two [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    {D P Q : K[X]} (hD : D.Monic) (hsq : Squarefree D)
    (h : IsPellAbelSol D P Q) (hpos : 0 < P.natDegree) :
    (pellAbelPosRoots D P).card % 2 = P.natDegree % 2 := by
  obtain ⟨c, U, hc, hfac⟩ := exists_sq_factorization_sub_one h2 hD hsq h hpos
  have hP1_deg : (P - 1).natDegree = P.natDegree := by
    rw [sub_eq_add_neg]; exact natDegree_add_eq_left_of_natDegree_lt (by simpa using hpos)
  have hP1_ne : P - 1 ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hP1_deg; omega
  have hU_ne : U ≠ 0 := fun hU ↦ by
    rw [hU, zero_pow two_ne_zero, mul_zero] at hfac; exact hP1_ne hfac
  have hprod_monic : (∏ e ∈ pellAbelPosRoots D P, (X - C e)).Monic :=
    monic_prod_of_monic _ _ fun e _ ↦ monic_X_sub_C e
  have hprod_deg : (∏ e ∈ pellAbelPosRoots D P, (X - C e)).natDegree =
      (pellAbelPosRoots D P).card := by
    rw [natDegree_prod_of_monic _ _ (fun e _ ↦ monic_X_sub_C e)]; simp
  have hdeg : P.natDegree = (pellAbelPosRoots D P).card + 2 * U.natDegree := by
    rw [← hP1_deg, hfac, mul_assoc, natDegree_C_mul hc,
      natDegree_mul hprod_monic.ne_zero (pow_ne_zero 2 hU_ne), hprod_deg, natDegree_pow]
  omega

/-- Parity restriction: `|E⁻| ≡ deg P (mod 2)` over an algebraically closed field (`2 ≠ 0`). -/
theorem IsPellAbelSol.card_pellAbelNegRoots_mod_two [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    {D P Q : K[X]} (hD : D.Monic) (hsq : Squarefree D)
    (h : IsPellAbelSol D P Q) (hpos : 0 < P.natDegree) :
    (pellAbelNegRoots D P).card % 2 = P.natDegree % 2 := by
  simpa [pellAbelPosRoots_neg] using
    h.neg_left.card_pellAbelPosRoots_mod_two h2 hD hsq (by simpa using hpos)

/-- Positivity restriction: `|E⁻| > 0` for any primitive Pell–Abel solution of monic squarefree
`D` over an algebraically closed field (`2 ≠ 0`). -/
theorem IsPrimitivePellAbelSol.card_pellAbelNegRoots_pos [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    {D P Q : K[X]} (hD : D.Monic) (hsq : Squarefree D)
    (hprim : IsPrimitivePellAbelSol D P Q) : 0 < (pellAbelNegRoots D P).card := by
  classical
  by_contra h0
  have hneg_empty : pellAbelNegRoots D P = ∅ := Finset.card_eq_zero.mp (by omega)
  have hpos_all : pellAbelPosRoots D P = D.roots.toFinset := by
    ext e
    simp only [mem_pellAbelPosRoots_iff hD.ne_zero, Multiset.mem_toFinset, mem_roots hD.ne_zero]
    refine ⟨And.left, fun he ↦
      ⟨he, (hprim.1.eval_root_eq_one_or_neg_one he).resolve_right fun h1 ↦ ?_⟩⟩
    have hmem : e ∈ pellAbelNegRoots D P := (mem_pellAbelNegRoots_iff hD.ne_zero).mpr ⟨he, h1⟩
    rw [hneg_empty] at hmem; exact Finset.notMem_empty e hmem
  obtain ⟨c₁, U₁, hc₁, hfac₁⟩ := exists_sq_factorization_sub_one h2 hD hsq hprim.1 hprim.2.1
  obtain ⟨c₂, U₂, hc₂, hfac₂⟩ :=
    exists_sq_factorization_sub_one h2 hD hsq hprim.1.neg_left (by simpa using hprim.2.1)
  have hD_prod : ∏ e ∈ pellAbelPosRoots D P, (X - C e) = D := by
    rw [hpos_all]
    have hp := (IsAlgClosed.splits D).eq_prod_roots
    rw [hD.leadingCoeff, C_1, one_mul, Finset.prod_multiset_map_count] at hp
    refine (Finset.prod_congr rfl fun e he ↦ ?_).trans hp.symm
    have hc1 : D.roots.count e = 1 :=
      le_antisymm (Multiset.nodup_iff_count_le_one.mp (nodup_roots_of_squarefree hsq) e)
        (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp he))
    rw [hc1, pow_one]
  rw [hD_prod] at hfac₁
  rw [pellAbelPosRoots_neg, hneg_empty, Finset.prod_empty, mul_one] at hfac₂
  have exists_sqrt : ∀ x : K, ∃ y : K, y ^ 2 = x := fun x ↦ by
    have hdeg2 : (X ^ 2 - C x : K[X]).natDegree = 2 := by
      rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
    have hne : (X ^ 2 - C x : K[X]) ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg2; omega
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ 2 - C x)
      (by rw [degree_eq_natDegree hne, hdeg2]; decide)
    exact ⟨y, by simpa [IsRoot, sub_eq_zero] using hy⟩
  obtain ⟨α, hα⟩ := exists_sqrt (-c₂ / 2)
  obtain ⟨β, hβ⟩ := exists_sqrt (c₁ / 2)
  let P₁ : K[X] := C α * U₂; let Q₁ : K[X] := C β * U₁
  have hsol₁ : IsPellAbelSol D P₁ Q₁ := by
    rw [IsPellAbelSol]
    have hsum : C (-c₂) * U₂ ^ 2 - C c₁ * D * U₁ ^ 2 = C 2 := by
      have h2eq : P + 1 = C (-c₂) * U₂ ^ 2 := by rw [map_neg]; linear_combination -hfac₂
      have hC2 : (C 2 : K[X]) = 2 := map_ofNat C 2
      rw [hC2]; linear_combination -h2eq + hfac₁
    apply mul_left_cancel₀ (show (C 2 : K[X]) ≠ 0 by simp [h2])
    have h2α : (C 2 : K[X]) * C α ^ 2 = C (-c₂) := by
      rw [← C_pow, ← C_mul, hα, mul_div_cancel₀ _ h2]
    have h2β : (C 2 : K[X]) * C β ^ 2 = C c₁ := by
      rw [← C_pow, ← C_mul, hβ, mul_div_cancel₀ _ h2]
    linear_combination U₂ ^ 2 * h2α - D * U₁ ^ 2 * h2β + hsum
  have hα_ne : α ≠ 0 := fun hα0 ↦ by
    rw [hα0, zero_pow two_ne_zero] at hα
    exact hc₂ (neg_eq_zero.mp ((div_eq_zero_iff.mp hα.symm).resolve_right h2))
  have hPplus_deg : (-P - 1).natDegree = P.natDegree := by
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by simpa using hprim.2.1),
      natDegree_neg]
  have hdeg_eq : P.natDegree = 2 * U₂.natDegree := by
    rw [← hPplus_deg, hfac₂, natDegree_C_mul hc₂, natDegree_pow]
  have hP₁_deg : P₁.natDegree = U₂.natDegree := natDegree_C_mul hα_ne
  have hpos := hprim.2.1
  have hmin := hprim.2.2 P₁ Q₁ hsol₁ (by omega)
  omega

/-- Positivity restriction: `|E⁺| > 0` for any primitive Pell–Abel solution of monic squarefree
`D` over an algebraically closed field (`2 ≠ 0`). -/
theorem IsPrimitivePellAbelSol.card_pellAbelPosRoots_pos [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    {D P Q : K[X]} (hD : D.Monic) (hsq : Squarefree D)
    (hprim : IsPrimitivePellAbelSol D P Q) : 0 < (pellAbelPosRoots D P).card := by
  simpa [pellAbelNegRoots_neg] using hprim.neg_left.card_pellAbelNegRoots_pos h2 hD hsq

theorem IsPrimitivePellAbelSol.card_pellAbelPosRoots_le
    {D P Q : K[X]} (hD : D ≠ 0) (hprim : IsPrimitivePellAbelSol D P Q) :
    (pellAbelPosRoots D P).card ≤ P.natDegree := Polynomial.card_pellAbelPosRoots_le hD hprim.2.1

theorem IsPrimitivePellAbelSol.card_pellAbelNegRoots_le
    {D P Q : K[X]} (hD : D ≠ 0) (hprim : IsPrimitivePellAbelSol D P Q) :
    (pellAbelNegRoots D P).card ≤ P.natDegree := Polynomial.card_pellAbelNegRoots_le hD hprim.2.1

theorem IsPrimitivePellAbelSol.card_pellAbelPosRoots_mod_two [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    {D P Q : K[X]} (hD : D.Monic) (hsq : Squarefree D) (hprim : IsPrimitivePellAbelSol D P Q) :
    (pellAbelPosRoots D P).card % 2 = P.natDegree % 2 :=
  hprim.1.card_pellAbelPosRoots_mod_two h2 hD hsq hprim.2.1

theorem IsPrimitivePellAbelSol.card_pellAbelNegRoots_mod_two [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    {D P Q : K[X]} (hD : D.Monic) (hsq : Squarefree D) (hprim : IsPrimitivePellAbelSol D P Q) :
    (pellAbelNegRoots D P).card % 2 = P.natDegree % 2 :=
  hprim.1.card_pellAbelNegRoots_mod_two h2 hD hsq hprim.2.1

end DegreePartition

/-! ### Section 5: Admissible Degree Partitions and Component Count Formula -/

section PartitionCount

/-- Finite set of admissible ordered degree partitions `(a, b)` for genus `g` and degree `n`. -/
def admissibleDegreePartitions (g n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (g + 1)).filter (fun a ↦ 2 * g + 2 - a ≤ n ∧ a % 2 = n % 2)).image
    (fun a ↦ (a, 2 * g + 2 - a))

theorem mem_admissibleDegreePartitions_iff {g n : ℕ} {p : ℕ × ℕ} :
    p ∈ admissibleDegreePartitions g n ↔
      0 < p.1 ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = 2 * g + 2 ∧ p.2 ≤ n ∧ p.1 % 2 = n % 2 := by
  simp only [admissibleDegreePartitions, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨a, ⟨⟨ha1, hag⟩, hle, hmod⟩, rfl⟩; exact ⟨by omega, by omega, by omega, hle, hmod⟩
  · rintro ⟨hp1, hle12, hsum, hp2, hmod⟩
    exact ⟨p.1, ⟨⟨by omega, by omega⟩, by omega, hmod⟩, Prod.ext rfl (by omega)⟩

/-- Closed-form number `a(g, n)` of connected components of `𝒜_g^n`. -/
def pellAbelComponentCount (g n : ℕ) : ℕ :=
  if n < g + 1 ∨ (g = 0 ∧ 1 < n) then 0
  else
    let m := min g (n - g - 1)
    if Odd (n + g) then m / 2 + 1 else (m + 1) / 2

theorem pellAbelComponentCount_def (g n : ℕ) :
    pellAbelComponentCount g n =
      if n < g + 1 ∨ (g = 0 ∧ 1 < n) then 0
      else
        let m := min g (n - g - 1)
        if Odd (n + g) then m / 2 + 1 else (m + 1) / 2 := rfl

@[simp] theorem pellAbelComponentCount_zero_one : pellAbelComponentCount 0 1 = 1 := by
  simp [pellAbelComponentCount]

theorem pellAbelComponentCount_eq_zero_of_lt {g n : ℕ} (hn : n < g + 1) :
    pellAbelComponentCount g n = 0 := by simp [pellAbelComponentCount, hn]

theorem pellAbelComponentCount_zero_of_one_lt {n : ℕ} (hn : 1 < n) :
    pellAbelComponentCount 0 n = 0 := by simp [pellAbelComponentCount, hn]

private lemma card_filter_Icc_mod_two_add (L d r : ℕ) (hr : r < 2) :
    ((Finset.Icc L (L + d)).filter (fun a ↦ a % 2 = r)).card =
      if L % 2 = r then d / 2 + 1 else (d + 1) / 2 := by
  induction d with
  | zero => simp only [add_zero, Finset.Icc_self, Finset.filter_singleton, Nat.zero_div]
            split_ifs <;> simp
  | succ k ih =>
    have hsplit : Finset.Icc L (L + (k + 1)) = insert (L + k + 1) (Finset.Icc L (L + k)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : L + k + 1 ∉ Finset.Icc L (L + k) := by simp
    rw [hsplit, Finset.filter_insert]
    have hins := Finset.card_insert_of_notMem
      (fun h ↦ (Finset.mem_filter (p := fun a ↦ a % 2 = r)).mp h |>.1 |> hnm)
    split_ifs <;> simp_all <;> omega

/-- Exact counting theorem: for `(1 ≤ g ∧ g + 1 ≤ n) ∨ (g = 0 ∧ n = 1)`, the number of admissible
degree partitions equals `pellAbelComponentCount g n`. -/
theorem card_admissibleDegreePartitions {g n : ℕ}
    (hvalid : (1 ≤ g ∧ g + 1 ≤ n) ∨ (g = 0 ∧ n = 1)) :
    (admissibleDegreePartitions g n).card = pellAbelComponentCount g n := by
  rcases hvalid with ⟨hg, hn⟩ | ⟨rfl, rfl⟩
  · have hcond : ¬ (n < g + 1 ∨ (g = 0 ∧ 1 < n)) := by omega
    rw [pellAbelComponentCount, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
      admissibleDegreePartitions,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
    set L := max 1 (2 * g + 2 - n); set m := min g (n - g - 1)
    have hLm : L + m = g + 1 := by omega
    have hfilt : (Finset.Icc 1 (g + 1)).filter (fun a ↦ 2 * g + 2 - a ≤ n ∧ a % 2 = n % 2) =
        (Finset.Icc L (L + m)).filter (fun a ↦ a % 2 = n % 2) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt, card_filter_Icc_mod_two_add L m (n % 2) (Nat.mod_lt n (by decide))]
    have hodd_iff : Odd (n + g) ↔ (g + 1) % 2 = n % 2 := by rw [Nat.odd_iff]; omega
    by_cases hodd : Odd (n + g)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd h)]
      have hR : (g + 1) % 2 = n % 2 := hodd_iff.mp hodd; split_ifs <;> omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)]
      have hR : (g + 1) % 2 ≠ n % 2 := mt hodd_iff.mpr hodd; split_ifs <;> omega
  · decide

end PartitionCount

/-! ### Section 6: Derivative Divisibility and Explicit Width Function -/

section DerivativeAndWidth

variable {K : Type*} [Field K]

/-- For any Pell–Abel solution `(P, Q)` over a field of characteristic not `2`, `Q ∣ P.derivative`.
-/
theorem IsPellAbelSol.dvd_derivative (h2 : (2 : K) ≠ 0) {D P Q : K[X]}
    (h : IsPellAbelSol D P Q) : Q ∣ P.derivative := by
  have hd := congrArg derivative h
  simp only [derivative_sub, derivative_pow, derivative_mul, derivative_one, Nat.cast_ofNat] at hd
  have h2PQ : Q ∣ (C 2 * P) * P.derivative := ⟨D.derivative * Q + C 2 * D * Q.derivative, by
    linear_combination hd⟩
  have hcop : IsCoprime Q (C 2 * P) := by
    obtain ⟨u, v, huv⟩ := h.isCoprime
    have h2inv : C (2 : K)⁻¹ * C 2 = 1 := by rw [← C_mul, inv_mul_cancel₀ h2, C_1]
    exact ⟨v, C (2 : K)⁻¹ * u, by linear_combination huv + (u * P) * h2inv⟩
  exact hcop.dvd_of_dvd_mul_left h2PQ

/-- In characteristic zero, for a nontrivial solution `(P, Q)` of monic degree `2 * g + 2`
polynomial `D`, there is a unique monic polynomial `R` of degree `g` such that
`P.derivative = C (deg P * (lc P / lc Q)) * Q * R`. -/
theorem IsPellAbelSol.existsUnique_monic_derivative [CharZero K] {D P Q : K[X]} {g : ℕ}
    (hD : D.Monic) (hD_deg : D.natDegree = 2 * g + 2)
    (h : IsPellAbelSol D P Q) (hpos : 0 < P.natDegree) :
    ∃! R : K[X], R.Monic ∧ R.natDegree = g ∧
      P.derivative = C ((P.natDegree : K) * (P.leadingCoeff / Q.leadingCoeff)) * Q * R := by
  have hQ_ne : Q ≠ 0 := (h.natDegree_P_pos_iff_Q_ne_zero hD (by omega)).mp hpos
  have hQ_lc : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ_ne
  have hP_lc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (h.P_ne_zero hD (by omega))
  have hn_ne : (P.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set c : K := (P.natDegree : K) * (P.leadingCoeff / Q.leadingCoeff)
  have hc : c ≠ 0 := mul_ne_zero hn_ne (div_ne_zero hP_lc hQ_lc)
  obtain ⟨S, hS⟩ := h.dvd_derivative two_ne_zero
  have hP'_deg : P.derivative.natDegree = P.natDegree - 1 := natDegree_derivative P
  have hP'_lc : P.derivative.leadingCoeff = P.natDegree * P.leadingCoeff := by
    rw [leadingCoeff, hP'_deg, coeff_derivative, Nat.sub_add_cancel hpos, ← leadingCoeff, mul_comm]
    rw [show ((P.natDegree - 1 : ℕ) : K) + 1 = (P.natDegree : K) by
      exact_mod_cast Nat.sub_add_cancel hpos]
  have hS_ne : S ≠ 0 := fun hS0 ↦ by
    rw [hS0, mul_zero] at hS
    exact mul_ne_zero hn_ne hP_lc (by rw [← hP'_lc, hS, leadingCoeff_zero])
  have hPQ_deg : P.natDegree = Q.natDegree + g + 1 := h.natDegree_eq hD hD_deg hQ_ne
  have hS_deg : S.natDegree = g := by
    have h1 := congrArg natDegree hS; rw [hP'_deg, natDegree_mul hQ_ne hS_ne] at h1; omega
  have hS_lc : S.leadingCoeff = c := by
    have h1 := congrArg leadingCoeff hS; rw [hP'_lc, leadingCoeff_mul] at h1
    simp only [c]; field_simp [hQ_lc]; linear_combination -h1
  have hQS_eq : P.derivative = C c * Q * (C c⁻¹ * S) := by
    rw [hS, show C c * Q * (C c⁻¹ * S) = C c * C c⁻¹ * (Q * S) by ring,
      ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
  refine ⟨C c⁻¹ * S, ⟨by rw [Monic, leadingCoeff_mul, leadingCoeff_C, hS_lc, inv_mul_cancel₀ hc],
    by rw [natDegree_C_mul (inv_ne_zero hc), hS_deg], hQS_eq⟩, ?_⟩
  rintro R ⟨_, _, hR⟩
  exact mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr hc) hQ_ne) (by rw [← hR, hQS_eq])

/-- Global width function `W(x) = arcosh((‖P(x) + 1‖ + ‖P(x) - 1‖) / 2) / n`. -/
noncomputable def pellAbelWidth (n : ℕ) (P : ℂ[X]) (x : ℂ) : ℝ :=
  Real.arcosh ((‖P.eval x + 1‖ + ‖P.eval x - 1‖) / 2) / (n : ℝ)

theorem pellAbelWidth_def (n : ℕ) (P : ℂ[X]) (x : ℂ) :
    pellAbelWidth n P x = Real.arcosh ((‖P.eval x + 1‖ + ‖P.eval x - 1‖) / 2) / (n : ℝ) := rfl

private lemma one_le_half_norm_add_one_add_norm_sub_one (z : ℂ) :
    1 ≤ (‖z + 1‖ + ‖z - 1‖) / 2 := by
  have htri : (2 : ℝ) ≤ ‖z + 1‖ + ‖z - 1‖ :=
    calc (2 : ℝ) = ‖(2 : ℂ)‖ := by norm_num
      _ = ‖(z + 1) - (z - 1)‖ := by ring_nf
      _ ≤ ‖z + 1‖ + ‖z - 1‖ := norm_sub_le _ _
  linarith

theorem pellAbelWidth_nonneg (n : ℕ) (P : ℂ[X]) (x : ℂ) : 0 ≤ pellAbelWidth n P x :=
  div_nonneg (Real.arcosh_nonneg (one_le_half_norm_add_one_add_norm_sub_one _)) (Nat.cast_nonneg n)

private lemma half_norm_add_one_add_norm_sub_one_eq_one_iff (z : ℂ) :
    (‖z + 1‖ + ‖z - 1‖) / 2 = 1 ↔ ∃ t : ℝ, -1 ≤ t ∧ t ≤ 1 ∧ z = (t : ℂ) := by
  constructor
  · intro h
    have hsum : ‖z + 1‖ + ‖z - 1‖ = 2 := by linarith
    have hsq1 : ‖z + 1‖ ^ 2 = (z.re + 1) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    have hsq2 : ‖z - 1‖ ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    have hdiff : ‖z + 1‖ - ‖z - 1‖ = 2 * z.re := by
      have hprod : (‖z + 1‖ + ‖z - 1‖) * (‖z + 1‖ - ‖z - 1‖) = 4 * z.re := by
        linear_combination hsq1 - hsq2
      rw [hsum] at hprod; linarith
    have h1 : ‖z + 1‖ = 1 + z.re := by linarith
    have h2 : ‖z - 1‖ = 1 - z.re := by linarith
    have hre_ge : -1 ≤ z.re := by have := norm_nonneg (z + 1); linarith
    have hre_le : z.re ≤ 1 := by have := norm_nonneg (z - 1); linarith
    have him : z.im = 0 := by nlinarith [hsq1]
    exact ⟨z.re, hre_ge, hre_le, Complex.ext rfl (by simp [him])⟩
  · rintro ⟨t, ht1, ht2, rfl⟩
    have h1 : ‖(t : ℂ) + 1‖ = t + 1 := by
      rw [show (t : ℂ) + 1 = ((t + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have h2 : ‖(t : ℂ) - 1‖ = 1 - t := by
      rw [show (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
    rw [h1, h2]; ring

/-- For `n > 0`, `pellAbelWidth n P x = 0` if and only if `P(x) ∈ [-1, 1] ⊂ ℝ`. -/
theorem pellAbelWidth_eq_zero_iff {n : ℕ} (hn : 0 < n) (P : ℂ[X]) (x : ℂ) :
    pellAbelWidth n P x = 0 ↔ ∃ t : ℝ, -1 ≤ t ∧ t ≤ 1 ∧ P.eval x = (t : ℂ) := by
  rw [pellAbelWidth, div_eq_zero_iff]
  simp only [Nat.cast_ne_zero.mpr (by omega : n ≠ 0), or_false]
  rw [Real.arcosh_eq_zero_iff (one_le_half_norm_add_one_add_norm_sub_one _),
    half_norm_add_one_add_norm_sub_one_eq_one_iff]

/-- The width function vanishes at every root of `D` when `(P, Q)` solves the Pell–Abel equation. -/
theorem pellAbelWidth_eval_root (n : ℕ) {D P Q : ℂ[X]}
    (h : IsPellAbelSol D P Q) {e : ℂ} (he : D.eval e = 0) : pellAbelWidth n P e = 0 := by
  rcases h.eval_root_eq_one_or_neg_one he with h1 | h1 <;>
    · rw [pellAbelWidth, h1]; norm_num [Real.arcosh_zero]

/-- The width function `pellAbelWidth n P` is continuous on `ℂ`. -/
theorem continuous_pellAbelWidth (n : ℕ) (P : ℂ[X]) : Continuous (pellAbelWidth n P) :=
  (Real.continuousOn_arcosh.comp_continuous
    (((P.continuous.add continuous_const).norm.add
      (P.continuous.sub continuous_const).norm).div_const 2) fun x ↦
    one_le_half_norm_add_one_add_norm_sub_one (P.eval x)).div_const (n : ℝ)

end DerivativeAndWidth

/-! ### Section 7: Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

private lemma witness_X_pow_sub_one (g : ℕ) :
    IsPrimitivePellAbelSol (X ^ (2 * g + 2) - 1 : ℂ[X]) (X ^ (g + 1)) 1 ∧
      HasPrimitivePellAbelDeg (X ^ (2 * g + 2) - 1 : ℂ[X]) (g + 1) := by
  have hD_monic : (X ^ (2 * g + 2) - 1 : ℂ[X]).Monic := by
    simpa [sub_eq_add_neg] using (monic_X_pow (R := ℂ) (2 * g + 2)).add_of_left
      (by rw [degree_neg, degree_one, degree_X_pow]; exact_mod_cast (by omega : 0 < 2 * g + 2))
  have hD_deg : (X ^ (2 * g + 2) - 1 : ℂ[X]).natDegree = 2 * g + 2 := by
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  have hprim : IsPrimitivePellAbelSol (X ^ (2 * g + 2) - 1 : ℂ[X]) (X ^ (g + 1)) 1 := by
    refine ⟨by rw [IsPellAbelSol, ← pow_mul, show (g + 1) * 2 = 2 * g + 2 by omega]; ring,
      by simp, fun P' Q' h' hpos' ↦ ?_⟩
    simpa using h'.genus_add_one_le_natDegree hD_monic hD_deg hpos'
  exact ⟨hprim, ⟨X ^ (g + 1), 1, hprim, by simp⟩⟩

/-- Positive witness in genus `0`, degree `1`: `(X, 1)` for `D = X ^ 2 - 1` over `ℂ`. -/
theorem witness_genus_zero :
    IsPrimitivePellAbelSol (X ^ 2 - 1 : ℂ[X]) X 1 ∧
      HasPrimitivePellAbelDeg (X ^ 2 - 1 : ℂ[X]) 1 :=
  ⟨isPrimitivePellAbelSol_X_sq_sub_one, (hasPrimitivePellAbelDeg_X_sq_sub_one_iff 1).mpr rfl⟩

/-- Negative witnesses in `ℂ[X]`: `(X, 0)` does not solve `X ^ 2 - 1`, and `X ^ 2 - 1` has no
primitive solution of degree `2`. -/
theorem witness_negative :
    ¬ IsPellAbelSol (X ^ 2 - 1 : ℂ[X]) X 0 ∧ ¬ HasPrimitivePellAbelDeg (X ^ 2 - 1 : ℂ[X]) 2 := by
  refine ⟨fun h ↦ by have hev := congrArg (eval (0 : ℂ)) h; simp at hev, ?_⟩
  rw [hasPrimitivePellAbelDeg_X_sq_sub_one_iff]; decide

/-- Positive witness in genus `1`, degree `2`: `(X ^ 2, 1)` for `D = X ^ 4 - 1` over `ℂ`. -/
theorem witness_genus_one :
    IsPrimitivePellAbelSol (X ^ 4 - 1 : ℂ[X]) (X ^ 2) 1 ∧
      HasPrimitivePellAbelDeg (X ^ 4 - 1 : ℂ[X]) 2 :=
  witness_X_pow_sub_one 1

/-- Positive witness in genus `2`, degree `3`: `(X ^ 3, 1)` for `D = X ^ 6 - 1` over `ℂ`. -/
theorem witness_genus_two :
    IsPrimitivePellAbelSol (X ^ 6 - 1 : ℂ[X]) (X ^ 3) 1 ∧
      HasPrimitivePellAbelDeg (X ^ 6 - 1 : ℂ[X]) 3 :=
  witness_X_pow_sub_one 2

end Witnesses

end Polynomial
