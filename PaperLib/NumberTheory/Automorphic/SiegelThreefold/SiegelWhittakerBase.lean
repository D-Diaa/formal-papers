/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.RepresentationTheory.Basic

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local and Global Whittaker Model Foundations for $\mathrm{GSp}_4$

Textbook foundations of local and global Whittaker models for $\mathrm{GSp}_4$: Borel split torus
$T$, unipotent radical $N = N_{\mathrm{GL}_2} \ltimes U_{\mathrm{Siegel}}$, generic additive
characters $\psi_{c_1, c_2}$ with transitive torus action and dominant-cone support vanishing,
twisted Jacquet coinvariants and multiplicity-one uniqueness of Whittaker functionals, and the
Casselman--Shalika local Whittaker formula via symplectic Schur polynomials of Satake parameters,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `WhittakerGSp4`, `whittakerGSp4Scalar`, `whittakerSiegelLevi`, `whittakerTorus`,
  `WhittakerCoweight`: $\mathrm{GSp}_4(R)$, Siegel Levi, Borel torus, and $C_2$ coweights.
* `WhittakerUnipotent`, `WhittakerUnipotent.toGSp4`, `WhittakerUnipotent.siegelEmbed`,
  `WhittakerUnipotent.torusConj`: Borel unipotent radical $N(R)$ and torus conjugation.
* `whittakerChar`, `IsGenericWhittaker`, `WhittakerConductor`, `whittakerFunctionalSubmodule`,
  `whittakerMatrixCoeff`, `whittakerTorusTwistEquiv`, `whittakerCoinvariantSubmodule`: generic
  characters $\psi_{c_1, c_2}$, Whittaker functionals, and twisted Jacquet coinvariants.
* `SatakeQuadruple`, `WeylC2`, `completeHomog4`, `glSchurTwoRow`, `symplecticSchur`,
  `whittakerWeylBialternant`, `casselmanShalikaWhittaker`: Satake parameters, $W(C_2)$,
  symplectic Schur polynomials, and Casselman--Shalika spherical Whittaker function.

## Main results

* `WhittakerUnipotent.toGSp4_torusConj`, `whittakerChar_generic_orbit`,
  `whittaker_support_vanishing`, `whittaker_dominant_support_of_conductor`,
  `whittakerFunctionalEquivCoinvDual`, `whittaker_multiplicityOne_proportional`,
  `whittaker_normalized_unique_of_multiplicityOne`, `whittaker_global_unique_of_local`.
* `completeHomog4_recurrence`, `completeHomog4_eq_partialFraction`,
  `whittakerWeylBialternant_eq_symplecticSchur`, `whittakerWeylBialternant_eq_completeHomog4_spin`,
  `casselmanShalika_eq_weylBialternant`, `casselmanShalika_spin_slice`,
  `casselmanShalika_weyl_invariant`.

## References

* W. Casselman and J. A. Shalika, *The unramified principal series of $p$-adic groups. II. The
  Whittaker function*, Compositio Math. **41** (1980), 207--231.
* J. A. Shalika, *The multiplicity one theorem for $\mathrm{GL}_n$*, Ann. of Math. **100**
  (1974), 171--193, doi:10.2307/1971071.
* B. Roberts and R. Schmidt, *Local Newforms for $\mathrm{GSp}(4)$*, Lecture Notes in Math.
  **1918**, Springer, Berlin, 2007, doi:10.1007/978-3-540-73324-9.
* D. Bump, *Automorphic Forms and Representations*, Cambridge Univ. Press, 1997,
  doi:10.1017/cbo9780511609572.
* B. Brubaker, D. Bump, and A. Licata, *Whittaker functions and Demazure operators*, J. Number
  Theory **146** (2015), 41--68, doi:10.1016/j.jnt.2014.01.001.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

open scoped Matrix

/-! ### 1. Symplectic Similitude Group $\mathrm{GSp}_4(R)$, Borel Torus, and Coweights -/

section SimilitudeGroup

/-- The symplectic similitude group $\mathrm{GSp}_4(R)$ over a commutative ring $R$: $4 \times 4$
matrices $g$ with unit similitude $\mu \in R^\times$ satisfying $g^{\mathsf{T}} J_4 g = \mu J_4$.
-/
@[ext]
structure WhittakerGSp4 (R : Type*) [CommRing R] where
  /-- Underlying $4 \times 4$ block matrix on `Fin 2 ⊕ Fin 2`. -/
  mat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R
  /-- Similitude factor $\mu(g) \in R^\times$. -/
  sim : Rˣ
  /-- Symplectic similitude equation $g^{\mathsf{T}} J_4 g = \mu(g) J_4$. -/
  symp_mul : matᵀ * Matrix.J (Fin 2) R * mat = (sim : R) • Matrix.J (Fin 2) R

namespace WhittakerGSp4
variable {R : Type*} [CommRing R]
/-- Explicit inverse matrix $g^{-1} = \mu(g)^{-1} (-J_4 g^{\mathsf{T}} J_4)$. -/
@[expose] def invMat (g : WhittakerGSp4 R) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  ((g.sim⁻¹ : Rˣ) : R) • (-Matrix.J (Fin 2) R * g.matᵀ * Matrix.J (Fin 2) R)
/-- Left inverse identity `invMat g * g.mat = 1`. -/
theorem invMat_mul (g : WhittakerGSp4 R) : g.invMat * g.mat = 1 := by
  unfold invMat
  rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc g.matᵀ,
    g.symp_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_smul, Matrix.neg_mul, Matrix.J_squared, neg_neg]
/-- Right inverse identity `g.mat * invMat g = 1`. -/
theorem mul_invMat (g : WhittakerGSp4 R) : g.mat * g.invMat = 1 := by
  rw [mul_eq_one_comm]; exact g.invMat_mul
/-- Symplectic similitude law for `invMat g`. -/
theorem invMat_symp_mul (g : WhittakerGSp4 R) :
    g.invMatᵀ * Matrix.J (Fin 2) R * g.invMat =
      ((g.sim⁻¹ : Rˣ) : R) • Matrix.J (Fin 2) R := by
  have h2 := g.mul_invMat
  have hT : g.invMatᵀ * g.matᵀ = 1 := by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]
  calc g.invMatᵀ * Matrix.J (Fin 2) R * g.invMat
      = g.invMatᵀ * (((g.sim⁻¹ : Rˣ) : R) • (g.matᵀ * Matrix.J (Fin 2) R * g.mat)) *
          g.invMat := by
        rw [g.symp_mul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    _ = ((g.sim⁻¹ : Rˣ) : R) • ((g.invMatᵀ * g.matᵀ) * Matrix.J (Fin 2) R *
          (g.mat * g.invMat)) := by simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = ((g.sim⁻¹ : Rˣ) : R) • Matrix.J (Fin 2) R := by
        rw [hT, h2, Matrix.one_mul, Matrix.mul_one]
/-- Group structure on `WhittakerGSp4 R`. -/
instance instGroup : Group (WhittakerGSp4 R) where
  one := ⟨1, 1, by simp⟩
  mul g h := ⟨g.mat * h.mat, g.sim * h.sim, by
    calc (g.mat * h.mat)ᵀ * Matrix.J (Fin 2) R * (g.mat * h.mat)
        = h.matᵀ * (g.matᵀ * Matrix.J (Fin 2) R * g.mat) * h.mat := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (g.sim : R) • (h.matᵀ * Matrix.J (Fin 2) R * h.mat) := by
          rw [g.symp_mul]; simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = ((g.sim * h.sim : Rˣ) : R) • Matrix.J (Fin 2) R := by
          rw [h.symp_mul, smul_smul, Units.val_mul]⟩
  inv g := ⟨g.invMat, g.sim⁻¹, g.invMat_symp_mul⟩
  mul_assoc a b c := WhittakerGSp4.ext (Matrix.mul_assoc a.mat b.mat c.mat) (mul_assoc _ _ _)
  one_mul a := WhittakerGSp4.ext (Matrix.one_mul a.mat) (one_mul a.sim)
  mul_one a := WhittakerGSp4.ext (Matrix.mul_one a.mat) (mul_one a.sim)
  inv_mul_cancel a := WhittakerGSp4.ext a.invMat_mul (inv_mul_cancel a.sim)
@[simp] theorem one_mat : (1 : WhittakerGSp4 R).mat = 1 := rfl
@[simp] theorem mul_mat (g h : WhittakerGSp4 R) : (g * h).mat = g.mat * h.mat := rfl
@[simp] theorem mul_sim (g h : WhittakerGSp4 R) : (g * h).sim = g.sim * h.sim := rfl
@[simp] theorem inv_mat (g : WhittakerGSp4 R) : g⁻¹.mat = g.invMat := rfl
end WhittakerGSp4

section GroupMaps
variable {R : Type*} [CommRing R]
private lemma unit_mul_inv_val (u : Rˣ) : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
private lemma unit_inv_mul_val (u : Rˣ) : ((u⁻¹ : Rˣ) : R) * (u : R) = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
/-- Central scalar embedding $z \mapsto z I_4$ into $\mathrm{GSp}_4(R)$ with similitude $z^2$. -/
@[expose] def whittakerGSp4Scalar : Rˣ →* WhittakerGSp4 R where
  toFun z := ⟨(z : R) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R), z ^ 2, by
    simp [Matrix.transpose_smul, smul_smul, pow_two]⟩
  map_one' := WhittakerGSp4.ext (by simp) (by exact one_pow 2)
  map_mul' x y :=
    WhittakerGSp4.ext (by simp [smul_smul, mul_comm (x : R)]) (mul_pow x y 2)
/-- Matrix projection of `whittakerGSp4Scalar z`. -/
@[simp] theorem whittakerGSp4Scalar_mat (z : Rˣ) :
    (whittakerGSp4Scalar z).mat =
      (z : R) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) := rfl
/-- Similitude projection of `whittakerGSp4Scalar z`. -/
@[simp] theorem whittakerGSp4Scalar_sim (z : Rˣ) : (whittakerGSp4Scalar z).sim = z ^ 2 := rfl
/-- Siegel Levi embedding $m(A, \mu) = \mathrm{diag}(A, \mu (A^{\mathsf{T}})^{-1}) \in
\mathrm{GSp}_4(R)$. -/
@[expose] def whittakerSiegelLevi (A : Matrix.GeneralLinearGroup (Fin 2) R) (lam : Rˣ) :
    WhittakerGSp4 R where
  mat := Matrix.fromBlocks A.1 0 0
    ((lam : R) • ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R).1)ᵀ)
  sim := lam
  symp_mul := by
    have hA : A.1ᵀ * ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R).1)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Units.inv_mul]; simp
    have hA' : ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R).1) * A.1 = 1 := Units.inv_mul A
    rw [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_zero, Matrix.transpose_smul, Matrix.transpose_transpose,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, hA, hA']
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
/-- Matrix projection of `whittakerSiegelLevi A lam`. -/
@[simp] theorem whittakerSiegelLevi_mat (A : Matrix.GeneralLinearGroup (Fin 2) R) (lam : Rˣ) :
    (whittakerSiegelLevi A lam).mat = Matrix.fromBlocks A.1 0 0
      ((lam : R) • ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R).1)ᵀ) := rfl
/-- Similitude projection of `whittakerSiegelLevi A lam`. -/
@[simp] theorem whittakerSiegelLevi_sim (A : Matrix.GeneralLinearGroup (Fin 2) R) (lam : Rˣ) :
    (whittakerSiegelLevi A lam).sim = lam := rfl
/-- Maximal split Borel torus $t(a, b, \lambda) = \mathrm{diag}(a, b, \lambda a^{-1},
\lambda b^{-1}) \in \mathrm{GSp}_4(R)$. -/
@[expose] def whittakerTorus (a b lam : Rˣ) : WhittakerGSp4 R where
  mat := Matrix.fromBlocks
    (Matrix.diagonal ![(a : R), (b : R)]) 0 0
    (Matrix.diagonal ![((lam * a⁻¹ : Rˣ) : R), ((lam * b⁻¹ : Rˣ) : R)])
  sim := lam
  symp_mul := by
    have hD : Matrix.diagonal ![(a : R), (b : R)] *
        Matrix.diagonal ![((lam * a⁻¹ : Rˣ) : R), ((lam * b⁻¹ : Rˣ) : R)] =
        (lam : R) • (1 : Matrix (Fin 2) (Fin 2) R) := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp
      · linear_combination (lam : R) * unit_mul_inv_val a
      · linear_combination (lam : R) * unit_mul_inv_val b
    have hD' : Matrix.diagonal ![((lam * a⁻¹ : Rˣ) : R), ((lam * b⁻¹ : Rˣ) : R)] *
        Matrix.diagonal ![(a : R), (b : R)] = (lam : R) • (1 : Matrix (Fin 2) (Fin 2) R) := by
      rw [← hD]; ext i j; simp only [Matrix.diagonal_mul_diagonal, mul_comm]
    rw [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.diagonal_transpose, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, hD, hD']
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
/-- Identity law $t(1, 1, 1) = 1$ for the Borel torus. -/
@[simp] theorem whittakerTorus_one : whittakerTorus (1 : Rˣ) 1 1 = 1 :=
  WhittakerGSp4.ext (by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [whittakerTorus]) rfl
/-- Group multiplication law for the Borel torus. -/
theorem whittakerTorus_mul (a₁ b₁ lam₁ a₂ b₂ lam₂ : Rˣ) :
    whittakerTorus a₁ b₁ lam₁ * whittakerTorus a₂ b₂ lam₂ =
      whittakerTorus (a₁ * a₂) (b₁ * b₂) (lam₁ * lam₂) :=
  WhittakerGSp4.ext (by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [whittakerTorus] <;> ring) rfl
/-- Inversion law $t(a, b, \lambda)^{-1} = t(a^{-1}, b^{-1}, \lambda^{-1})$. -/
theorem whittakerTorus_inv (a b lam : Rˣ) :
    (whittakerTorus a b lam)⁻¹ = whittakerTorus a⁻¹ b⁻¹ lam⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [whittakerTorus_mul, mul_inv_cancel, mul_inv_cancel, mul_inv_cancel, whittakerTorus_one]
/-- Short simple root $\alpha_1(t(a, b, \lambda)) = a b^{-1}$ of $\mathrm{GSp}_4$. -/
@[expose] def whittakerShortRoot (a b : Rˣ) : Rˣ := a * b⁻¹
/-- Long simple root $\alpha_2(t(a, b, \lambda)) = b^2 \lambda^{-1}$ of $\mathrm{GSp}_4$. -/
@[expose] def whittakerLongRoot (b lam : Rˣ) : Rˣ := b ^ 2 * lam⁻¹
end GroupMaps

/-- Cocharacter $\lambda = (a_1, a_2, c) \in X_*(T_{\mathrm{GSp}_4}) \cong \mathbb{Z}^3$. -/
@[ext]
structure WhittakerCoweight where
  /-- First diagonal exponent $a_1$. -/ a1 : ℤ
  /-- Second diagonal exponent $a_2$. -/ a2 : ℤ
  /-- Similitude exponent $c$. -/ c : ℤ
  deriving DecidableEq

namespace WhittakerCoweight
/-- Spinor slice coweight $(k, k, k)$ corresponding to $\mathrm{diag}(\varpi^k, \varpi^k, 1, 1)$.
-/
@[expose] def spinSlice (k : ℤ) : WhittakerCoweight := ⟨k, k, k⟩
/-- Central coweight shift $(a_1 + k, a_2 + k, c + 2k)$. -/
@[expose] def centShift (lam : WhittakerCoweight) (k : ℤ) : WhittakerCoweight :=
  ⟨lam.a1 + k, lam.a2 + k, lam.c + 2 * k⟩
/-- $C_2$ dominance condition $a_1 - a_2 \ge 0$ and $2 a_2 - c \ge 0$. -/
@[expose] def IsDominant (lam : WhittakerCoweight) : Prop :=
  0 ≤ lam.a1 - lam.a2 ∧ 0 ≤ 2 * lam.a2 - lam.c
/-- Decidability of dominance for `WhittakerCoweight`. -/
instance instDecidablePredIsDominant : DecidablePred IsDominant := fun lam ↦ by
  unfold IsDominant; infer_instance
/-- Borel modular character exponent $4 a_1 + 2 a_2 - 3 c$. -/
@[expose] def borelModExp (lam : WhittakerCoweight) : ℤ := 4 * lam.a1 + 2 * lam.a2 - 3 * lam.c
/-- First symplectic partition row $l_1(\lambda) = a_1 + a_2 - c$. -/
@[expose] def partRow1 (lam : WhittakerCoweight) : ℤ := lam.a1 + lam.a2 - lam.c
/-- Second symplectic partition row $l_2(\lambda) = a_1 - a_2$. -/
@[expose] def partRow2 (lam : WhittakerCoweight) : ℤ := lam.a1 - lam.a2
/-- Every dominant coweight satisfies $l_1(\lambda) \ge l_2(\lambda) \ge 0$. -/
theorem partRow_order_of_isDominant {lam : WhittakerCoweight} (h : lam.IsDominant) :
    0 ≤ lam.partRow2 ∧ lam.partRow2 ≤ lam.partRow1 := by
  dsimp only [IsDominant] at h; dsimp only [partRow1, partRow2]; omega
/-- Central shifts preserve dominance. -/
theorem centShift_preserves (lam : WhittakerCoweight) (k : ℤ) :
    (lam.centShift k).IsDominant ↔ lam.IsDominant := by dsimp only [IsDominant, centShift]; omega
/-- Central shifts preserve the Borel modular character exponent. -/
@[simp] theorem borelModExp_centShift (lam : WhittakerCoweight) (k : ℤ) :
    (lam.centShift k).borelModExp = lam.borelModExp := by
  dsimp only [borelModExp, centShift]; ring
/-- The spinor slice $(k, k, k)$ is dominant iff $k \ge 0$. -/
theorem spinSlice_isDominant_iff (k : ℤ) : (spinSlice k).IsDominant ↔ 0 ≤ k := by
  dsimp only [IsDominant, spinSlice]; omega
/-- Modular character exponent of the spinor slice $(k, k, k)$ is $3k$. -/
@[simp] theorem borelModExp_spinSlice (k : ℤ) : (spinSlice k).borelModExp = 3 * k := by
  dsimp only [borelModExp, spinSlice]; ring
end WhittakerCoweight

end SimilitudeGroup

/-! ### 2. Borel and Siegel Unipotent Radical $N(R)$ and Torus Conjugation -/

section UnipotentRadical

/-- Element $n(x, y, z, w)$ of the Borel unipotent radical
$N(R) = N_{\mathrm{GL}_2}(R) \ltimes U_{\mathrm{Siegel}}(R) \subset \mathrm{Sp}_4(R)$. -/
@[ext]
structure WhittakerUnipotent (R : Type*) [CommRing R] where
  /-- Short simple root coordinate $x \in R$ ($\alpha_1$). -/ x : R
  /-- Highest root coordinate $y \in R$ ($2\alpha_1 + \alpha_2$). -/ y : R
  /-- Mixed root coordinate $z \in R$ ($\alpha_1 + \alpha_2$). -/ z : R
  /-- Long simple root coordinate $w \in R$ ($\alpha_2$). -/ w : R
  deriving DecidableEq

namespace WhittakerUnipotent
variable {R : Type*} [CommRing R]
/-- Semidirect multiplication on $N(R)$. -/
@[expose] def mulOp (u v : WhittakerUnipotent R) : WhittakerUnipotent R :=
  ⟨u.x + v.x, u.y + v.y - 2 * v.x * u.z + v.x ^ 2 * u.w, u.z + v.z - v.x * u.w, u.w + v.w⟩
/-- Semidirect inversion on $N(R)$. -/
@[expose] def invOp (u : WhittakerUnipotent R) : WhittakerUnipotent R :=
  ⟨-u.x, -u.y - 2 * u.x * u.z - u.x ^ 2 * u.w, -u.z - u.x * u.w, -u.w⟩
private lemma mulOp_assoc (a b c : WhittakerUnipotent R) :
    mulOp (mulOp a b) c = mulOp a (mulOp b c) := by
  apply WhittakerUnipotent.ext <;> dsimp [mulOp] <;> ring
private lemma one_mulOp (a : WhittakerUnipotent R) : mulOp ⟨0, 0, 0, 0⟩ a = a := by
  apply WhittakerUnipotent.ext <;> dsimp [mulOp] <;> ring
private lemma mulOp_one (a : WhittakerUnipotent R) : mulOp a ⟨0, 0, 0, 0⟩ = a := by
  apply WhittakerUnipotent.ext <;> dsimp [mulOp] <;> ring
private lemma invOp_mulOp (a : WhittakerUnipotent R) : mulOp (invOp a) a = ⟨0, 0, 0, 0⟩ := by
  apply WhittakerUnipotent.ext <;> dsimp [mulOp, invOp] <;> ring
/-- Semidirect product group structure on the Borel unipotent radical $N(R)$. -/
instance instGroup : Group (WhittakerUnipotent R) where
  one := ⟨0, 0, 0, 0⟩; mul := mulOp; inv := invOp
  mul_assoc a b c := by exact mulOp_assoc a b c
  one_mul a := by exact one_mulOp a
  mul_one a := by exact mulOp_one a
  inv_mul_cancel a := by exact invOp_mulOp a
@[simp] theorem mul_x (u v : WhittakerUnipotent R) : (u * v).x = u.x + v.x := rfl
@[simp] theorem mul_w (u v : WhittakerUnipotent R) : (u * v).w = u.w + v.w := rfl
@[simp] theorem inv_x (u : WhittakerUnipotent R) : u⁻¹.x = -u.x := rfl
@[simp] theorem inv_w (u : WhittakerUnipotent R) : u⁻¹.w = -u.w := rfl
private lemma mul_coords (u v : WhittakerUnipotent R) :
    (u * v).y = u.y + v.y - 2 * v.x * u.z + v.x ^ 2 * u.w ∧
      (u * v).z = u.z + v.z - v.x * u.w := ⟨rfl, rfl⟩
/-- Underlying $4 \times 4$ matrix of $n(x, y, z, w) \in N(R)$. -/
@[expose] def toMat (u : WhittakerUnipotent R) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  Matrix.fromBlocks
    (Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => u.x | 1, 0 => 0 | 1, 1 => 1)
    (Matrix.of fun i j ↦ match i, j with
      | 0, 0 => u.y + u.x * u.z | 0, 1 => u.z + u.x * u.w | 1, 0 => u.z | 1, 1 => u.w)
    0 (Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => -u.x | 1, 1 => 1)
/-- Faithful group homomorphism $N(R) \hookrightarrow \mathrm{GSp}_4(R)$ (in $\mathrm{Sp}_4$). -/
@[expose] def toGSp4 : WhittakerUnipotent R →* WhittakerGSp4 R where
  toFun u := ⟨u.toMat, 1, by
    rw [Matrix.J, toMat, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring⟩
  map_one' := WhittakerGSp4.ext (by
    have h1 : (1 : WhittakerUnipotent R) = ⟨0, 0, 0, 0⟩ := rfl
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [toMat, h1]) rfl
  map_mul' u v := WhittakerGSp4.ext (by
    rcases mul_coords u v with ⟨hy, hz⟩
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [toMat, Matrix.mul_apply, Fin.sum_univ_two, hy, hz] <;> ring) (by simp)
/-- Injectivity of the embedding $N(R) \hookrightarrow \mathrm{GSp}_4(R)$. -/
theorem toGSp4_injective : Function.Injective (toGSp4 (R := R)) := by
  intro u v h; have hm := congrArg WhittakerGSp4.mat h
  have hx : u.x = v.x := by
    simpa [toGSp4, toMat] using congrFun (congrFun hm (Sum.inl 0)) (Sum.inl 1)
  have hz : u.z = v.z := by
    simpa [toGSp4, toMat] using congrFun (congrFun hm (Sum.inl 1)) (Sum.inr 0)
  have hw : u.w = v.w := by
    simpa [toGSp4, toMat] using congrFun (congrFun hm (Sum.inl 1)) (Sum.inr 1)
  have hyz : u.y + u.x * u.z = v.y + v.x * v.z := by
    simpa [toGSp4, toMat] using congrFun (congrFun hm (Sum.inl 0)) (Sum.inr 0)
  exact WhittakerUnipotent.ext hx (by rw [hx, hz] at hyz; exact add_right_cancel hyz) hz hw
/-- Every commutator $[u, v]$ in $N(R)$ has vanishing simple-root coordinates $(x, w) = (0, 0)$.
-/
theorem commutator_simple_coords (u v : WhittakerUnipotent R) :
    (u * v * u⁻¹ * v⁻¹).x = 0 ∧ (u * v * u⁻¹ * v⁻¹).w = 0 := by constructor <;> simp
/-- Embedding of the abelian Siegel unipotent radical $U_{\mathrm{Siegel}}(R) = \{n(0, y, z, w)\}$.
-/
@[expose] def siegelEmbed (y z w : R) : WhittakerUnipotent R := ⟨0, y, z, w⟩
/-- Multiplication inside the Siegel unipotent radical $U_{\mathrm{Siegel}}(R)$ is pure addition.
-/
theorem siegelEmbed_mul (y₁ z₁ w₁ y₂ z₂ w₂ : R) :
    siegelEmbed y₁ z₁ w₁ * siegelEmbed y₂ z₂ w₂ =
      siegelEmbed (y₁ + y₂) (z₁ + z₂) (w₁ + w₂) := by
  apply WhittakerUnipotent.ext <;> simp [siegelEmbed, mul_coords]
/-- Similitude of every Borel unipotent matrix is $1$. -/
@[simp] theorem toGSp4_sim (u : WhittakerUnipotent R) : (toGSp4 u).sim = 1 := rfl
/-- Block-matrix form of a Siegel unipotent matrix $\mathrm{toGSp}_4(n(0, y, z, w))$. -/
theorem toGSp4_siegelEmbed_mat (y z w : R) :
    (toGSp4 (siegelEmbed y z w)).mat = Matrix.fromBlocks 1
      (Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => y | 0, 1 => z | 1, 0 => z | 1, 1 => w) 0 1 := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [toGSp4, toMat, siegelEmbed]
/-- Action of the Borel torus $t(a, b, \lambda)$ by conjugation on $N(R)$, scaling coordinates
by $(a b^{-1}, a^2 \lambda^{-1}, a b \lambda^{-1}, b^2 \lambda^{-1})$. -/
@[expose] def torusConj (a b lam : Rˣ) (u : WhittakerUnipotent R) : WhittakerUnipotent R where
  x := ((a * b⁻¹ : Rˣ) : R) * u.x; y := ((a ^ 2 * lam⁻¹ : Rˣ) : R) * u.y
  z := ((a * b * lam⁻¹ : Rˣ) : R) * u.z; w := ((b ^ 2 * lam⁻¹ : Rˣ) : R) * u.w
/-- Exact matrix conjugation law $t(a, b, \lambda)\, n(u)\, t(a, b, \lambda)^{-1} =
n(\mathrm{torusConj}(a, b, \lambda, u))$ inside $\mathrm{GSp}_4(R)$. -/
theorem toGSp4_torusConj (a b lam : Rˣ) (u : WhittakerUnipotent R) :
    whittakerTorus a b lam * toGSp4 u * (whittakerTorus a b lam)⁻¹ =
      toGSp4 (torusConj a b lam u) := by
  rw [mul_inv_eq_iff_eq_mul]
  have ha := unit_mul_inv_val a; have hb := unit_mul_inv_val b; have hlam := unit_mul_inv_val lam
  refine WhittakerGSp4.ext ?_ (by simp [toGSp4, whittakerTorus])
  simp only [WhittakerGSp4.mul_mat, whittakerTorus, toGSp4, toMat, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.diagonal_apply, Fin.mk_zero, Fin.mk_one, Fin.reduceEq,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Matrix.zero_apply, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
      torusConj, Units.val_mul, pow_two]
  · linear_combination -(a : R) * u.x * hb
  · linear_combination -((a : R) ^ 2 * ((a⁻¹ : Rˣ) : R) * u.y +
        (a : R) ^ 2 * ((a⁻¹ : Rˣ) : R) * (b : R) * ((b⁻¹ : Rˣ) : R) * u.x * u.z) * hlam -
      (a : R) * u.y * ha - (a : R) * (b : R) * ((b⁻¹ : Rˣ) : R) * u.x * u.z * ha -
      (a : R) * u.x * u.z * hb
  · linear_combination -((a : R) * (b : R) * ((b⁻¹ : Rˣ) : R) * u.z +
        (a : R) * (b : R) ^ 2 * ((b⁻¹ : Rˣ) : R) ^ 2 * u.x * u.w) * hlam -
      (a : R) * u.z * hb - (a : R) * (b : R) * ((b⁻¹ : Rˣ) : R) * u.x * u.w * hb -
      (a : R) * u.x * u.w * hb
  · linear_combination -((a : R) * (b : R) * ((a⁻¹ : Rˣ) : R) * u.z) * hlam -
      (b : R) * u.z * ha
  · linear_combination -((b : R) ^ 2 * ((b⁻¹ : Rˣ) : R) * u.w) * hlam -
      (b : R) * u.w * hb
  · linear_combination (lam : R) * ((b⁻¹ : Rˣ) : R) * u.x * ha
/-- Torus conjugation is a group automorphism of $N(R)$. -/
theorem torusConj_mul (a b lam : Rˣ) (u v : WhittakerUnipotent R) :
    torusConj a b lam (u * v) = torusConj a b lam u * torusConj a b lam v := by
  apply toGSp4_injective
  rw [map_mul, ← toGSp4_torusConj, ← toGSp4_torusConj, ← toGSp4_torusConj, map_mul]; group
end WhittakerUnipotent

end UnipotentRadical

/-! ### 3. Generic Additive Characters $\psi_{c_1, c_2}$ and Dominant-Cone Support Vanishing -/

section GenericCharacters
variable {R : Type*} [CommRing R]
/-- Generic character predicate: both simple-root coefficients $c_1, c_2 \in R$ are units. -/
@[expose] def IsGenericWhittaker (c₁ c₂ : R) : Prop := IsUnit c₁ ∧ IsUnit c₂
/-- Additive character $\psi_{c_1, c_2}(n(x, y, z, w)) = \psi(c_1 x + c_2 w)$ on $N(R)$. -/
@[expose] def whittakerChar (ψ : AddChar R ℂ) (c₁ c₂ : R) :
    WhittakerUnipotent R →* ℂ where
  toFun u := ψ (c₁ * u.x + c₂ * u.w)
  map_one' := by change ψ (c₁ * 0 + c₂ * 0) = 1; simp [AddChar.map_zero_eq_one]
  map_mul' u v := by
    have hadd : c₁ * (u.x + v.x) + c₂ * (u.w + v.w) =
        (c₁ * u.x + c₂ * u.w) + (c₁ * v.x + c₂ * v.w) := by ring
    simp only [WhittakerUnipotent.mul_x, WhittakerUnipotent.mul_w, hadd, AddChar.map_add_eq_mul]
/-- Torus conjugation scales the simple-root parameters of $\psi_{c_1, c_2}$ by
$(\alpha_1(t), \alpha_2(t))$. -/
theorem whittakerChar_conj_torus (ψ : AddChar R ℂ) (c₁ c₂ : R) (a b lam : Rˣ)
    (u : WhittakerUnipotent R) :
    whittakerChar ψ c₁ c₂ (WhittakerUnipotent.torusConj a b lam u) =
      whittakerChar ψ (c₁ * (whittakerShortRoot a b : R))
        (c₂ * (whittakerLongRoot b lam : R)) u := by
  simp only [whittakerChar, MonoidHom.coe_mk, OneHom.coe_mk, WhittakerUnipotent.torusConj,
    whittakerShortRoot, whittakerLongRoot]
  ring_nf
private lemma units_short_cancel (u₁ v₁ : Rˣ) :
    (u₁ : R) * (whittakerShortRoot (v₁ * u₁⁻¹) 1 : R) = (v₁ : R) := by
  rw [whittakerShortRoot, ← Units.val_mul]; congr 1
  rw [inv_one, mul_one, mul_comm v₁, mul_inv_cancel_left]
private lemma units_long_cancel (u₂ v₂ : Rˣ) :
    (u₂ : R) * (whittakerLongRoot 1 (u₂ * v₂⁻¹) : R) = (v₂ : R) := by
  rw [whittakerLongRoot, ← Units.val_mul]; congr 1
  rw [one_pow, one_mul, mul_inv_rev, inv_inv, mul_comm v₂, mul_inv_cancel_left]
/-- **Transitivity of $T_{\mathrm{GSp}_4}(R)$ on Generic Characters**: any two generic pairs
$(c_1, c_2)$ and $(c_1', c_2')$ of units in $R$ are $T_{\mathrm{GSp}_4}(R)$-conjugate. -/
theorem whittakerChar_generic_orbit (ψ : AddChar R ℂ) {c₁ c₂ c₁' c₂' : R}
    (h : IsGenericWhittaker c₁ c₂) (h' : IsGenericWhittaker c₁' c₂') :
    ∃ a b lam : Rˣ, ∀ u : WhittakerUnipotent R,
      whittakerChar ψ c₁ c₂ (WhittakerUnipotent.torusConj a b lam u) =
        whittakerChar ψ c₁' c₂' u := by
  rcases h with ⟨⟨u₁, rfl⟩, ⟨u₂, rfl⟩⟩
  rcases h' with ⟨⟨v₁, rfl⟩, ⟨v₂, rfl⟩⟩
  refine ⟨v₁ * u₁⁻¹, 1, u₂ * v₂⁻¹, fun u ↦ ?_⟩
  rw [whittakerChar_conj_torus, units_short_cancel, units_long_cancel]
/-- Conductor predicate for $\psi : K \to \mathbb{C}$ relative to an integral subring
$\mathcal{O} \subseteq K$. -/
structure WhittakerConductor {K : Type*} [Field K] (O : Subring K) (ψ : AddChar K ℂ) : Prop where
  /-- $\psi$ is trivial on $\mathcal{O}$. -/ trivial_on_ring : ∀ x ∈ O, ψ x = 1
  /-- Every $r \notin \mathcal{O}$ admits $x \in \mathcal{O}$ with $\psi(r x) \neq 1$. -/
  nontrivial_off_ring : ∀ r : K, r ∉ O → ∃ x ∈ O, ψ (r * x) ≠ 1
/-- **Support Vanishing Lemma**: if $W$ is left $(N(K), \psi_{c_1, c_2})$-equivariant and right
invariant under $n_0$, then $\psi_{c_1, c_2}(t n_0 t^{-1}) \neq 1$ forces $W(t) = 0$. -/
theorem whittaker_support_vanishing {K : Type*} [Field K] (ψ : AddChar K ℂ) (c₁ c₂ : K)
    (W : WhittakerGSp4 K → ℂ)
    (hleft : ∀ (u : WhittakerUnipotent K) (g : WhittakerGSp4 K),
      W (WhittakerUnipotent.toGSp4 u * g) = whittakerChar ψ c₁ c₂ u * W g)
    (a b lam : Kˣ) (u₀ : WhittakerUnipotent K)
    (hright : W (whittakerTorus a b lam * WhittakerUnipotent.toGSp4 u₀) =
      W (whittakerTorus a b lam))
    (hne : whittakerChar ψ c₁ c₂ (WhittakerUnipotent.torusConj a b lam u₀) ≠ 1) :
    W (whittakerTorus a b lam) = 0 := by
  have h1 : whittakerTorus a b lam * WhittakerUnipotent.toGSp4 u₀ =
      WhittakerUnipotent.toGSp4 (WhittakerUnipotent.torusConj a b lam u₀) *
        whittakerTorus a b lam := by
    rw [← WhittakerUnipotent.toGSp4_torusConj, inv_mul_cancel_right]
  have heq : W (whittakerTorus a b lam) =
      whittakerChar ψ c₁ c₂ (WhittakerUnipotent.torusConj a b lam u₀) *
        W (whittakerTorus a b lam) := by
    conv_lhs => rw [← hright, h1, hleft]
  exact (mul_eq_zero.mp (by linear_combination -heq)).resolve_left (sub_ne_zero.mpr hne)
/-- **Dominant-Cone Support Theorem**: for an unramified character $\psi$ of conductor
$\mathcal{O}$, any left $(N(K), \psi_{c_1, c_2})$-equivariant and right $N(\mathcal{O})$-invariant
function $W$ with $W(t) \neq 0$ satisfies $c_1 \alpha_1(t) \in \mathcal{O}$ and
$c_2 \alpha_2(t) \in \mathcal{O}$. -/
theorem whittaker_dominant_support_of_conductor {K : Type*} [Field K] {O : Subring K}
    {ψ : AddChar K ℂ} (hcond : WhittakerConductor O ψ) (c₁ c₂ : K)
    (W : WhittakerGSp4 K → ℂ)
    (hleft : ∀ (u : WhittakerUnipotent K) (g : WhittakerGSp4 K),
      W (WhittakerUnipotent.toGSp4 u * g) = whittakerChar ψ c₁ c₂ u * W g)
    (hright : ∀ u : WhittakerUnipotent K, u.x ∈ O → u.y ∈ O → u.z ∈ O → u.w ∈ O →
        ∀ g : WhittakerGSp4 K, W (g * WhittakerUnipotent.toGSp4 u) = W g)
    (a b lam : Kˣ) (hW : W (whittakerTorus a b lam) ≠ 0) :
    c₁ * (whittakerShortRoot a b : K) ∈ O ∧ c₂ * (whittakerLongRoot b lam : K) ∈ O := by
  constructor
  · by_contra hnot; obtain ⟨x₀, hx₀, hne⟩ := hcond.nontrivial_off_ring _ hnot
    exact hW (whittaker_support_vanishing ψ c₁ c₂ W hleft a b lam ⟨x₀, 0, 0, 0⟩
      (hright ⟨x₀, 0, 0, 0⟩ hx₀ O.zero_mem O.zero_mem O.zero_mem _) (by
        rw [whittakerChar_conj_torus]; simpa [whittakerChar] using hne))
  · by_contra hnot; obtain ⟨w₀, hw₀, hne⟩ := hcond.nontrivial_off_ring _ hnot
    exact hW (whittaker_support_vanishing ψ c₁ c₂ W hleft a b lam ⟨0, 0, 0, w₀⟩
      (hright ⟨0, 0, 0, w₀⟩ O.zero_mem O.zero_mem O.zero_mem hw₀ _) (by
        rw [whittakerChar_conj_torus]; simpa [whittakerChar] using hne))
end GenericCharacters

/-! ### 4. Whittaker Functionals, Twisted Coinvariants, and Multiplicity-One Structure -/

section WhittakerFunctionals
variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module ℂ V]
/-- Submodule $\mathrm{Wh}_{\psi_{c_1, c_2}}(\pi) \subseteq V^*$ of $(N(R), \psi_{c_1, c_2})$-
equivariant Whittaker functionals on a complex $\mathrm{GSp}_4(R)$-representation $\pi$. -/
@[expose] def whittakerFunctionalSubmodule (π : Representation ℂ (WhittakerGSp4 R) V)
    (ψ : AddChar R ℂ) (c₁ c₂ : R) : Submodule ℂ (Module.Dual ℂ V) where
  carrier := {ℓ | ∀ (u : WhittakerUnipotent R) (v : V),
    ℓ (π (WhittakerUnipotent.toGSp4 u) v) = whittakerChar ψ c₁ c₂ u * ℓ v}
  add_mem' {ℓ₁ ℓ₂} h₁ h₂ u v := by
    simp only [LinearMap.add_apply, h₁ u v, h₂ u v, mul_add]
  zero_mem' u v := by simp
  smul_mem' a {ℓ} h u v := by simp only [LinearMap.smul_apply, smul_eq_mul, h u v]; ring
/-- Frobenius reciprocity map $v \mapsto (g \mapsto \ell(\pi(g) v))$ into Whittaker functions. -/
@[expose] def whittakerMatrixCoeff (π : Representation ℂ (WhittakerGSp4 R) V)
    (ψ : AddChar R ℂ) (c₁ c₂ : R) (ℓ : whittakerFunctionalSubmodule π ψ c₁ c₂) :
    V →ₗ[ℂ] (WhittakerGSp4 R → ℂ) where
  toFun v g := ℓ.1 (π g v)
  map_add' v₁ v₂ := by ext g; simp
  map_smul' a v := by ext g; simp
/-- Left $(N, \psi_{c_1, c_2})$-equivariance of every Whittaker function $W_{\ell, v}$. -/
theorem whittakerMatrixCoeff_left_unip (π : Representation ℂ (WhittakerGSp4 R) V)
    (ψ : AddChar R ℂ) (c₁ c₂ : R) (ℓ : whittakerFunctionalSubmodule π ψ c₁ c₂)
    (v : V) (u : WhittakerUnipotent R) (g : WhittakerGSp4 R) :
    whittakerMatrixCoeff π ψ c₁ c₂ ℓ v (WhittakerUnipotent.toGSp4 u * g) =
      whittakerChar ψ c₁ c₂ u * whittakerMatrixCoeff π ψ c₁ c₂ ℓ v g := by
  simp only [whittakerMatrixCoeff, LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_apply_eq_comp]
  exact ℓ.2 u (π g v)
/-- Right $G$-equivariance of the Frobenius reciprocity map $v \mapsto W_{\ell, v}$. -/
theorem whittakerMatrixCoeff_right_equiv (π : Representation ℂ (WhittakerGSp4 R) V)
    (ψ : AddChar R ℂ) (c₁ c₂ : R) (ℓ : whittakerFunctionalSubmodule π ψ c₁ c₂)
    (v : V) (g h : WhittakerGSp4 R) :
    whittakerMatrixCoeff π ψ c₁ c₂ ℓ (π h v) g =
      whittakerMatrixCoeff π ψ c₁ c₂ ℓ v (g * h) := by
  simp only [whittakerMatrixCoeff, LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_apply_eq_comp]
private lemma rep_torus_unip_comm (π : Representation ℂ (WhittakerGSp4 R) V) (a b lam : Rˣ)
    (u : WhittakerUnipotent R) (v : V) :
    π (whittakerTorus a b lam) (π (WhittakerUnipotent.toGSp4 u) v) =
      π (WhittakerUnipotent.toGSp4 (WhittakerUnipotent.torusConj a b lam u))
        (π (whittakerTorus a b lam) v) := by
  have hconj : whittakerTorus a b lam * WhittakerUnipotent.toGSp4 u =
      WhittakerUnipotent.toGSp4 (WhittakerUnipotent.torusConj a b lam u) *
        whittakerTorus a b lam := by
    rw [← WhittakerUnipotent.toGSp4_torusConj, inv_mul_cancel_right]
  rw [← mul_apply_eq_comp, ← map_mul, hconj, map_mul, mul_apply_eq_comp]
/-- Torus-conjugation linear equivalence between Whittaker functional spaces for torus-conjugate
characters $\psi_{c_1, c_2}$ and $\psi_{c_1 \alpha_1(t), c_2 \alpha_2(t)}$. -/
@[expose] def whittakerTorusTwistEquiv (π : Representation ℂ (WhittakerGSp4 R) V)
    (ψ : AddChar R ℂ) (c₁ c₂ : R) (a b lam : Rˣ) :
    whittakerFunctionalSubmodule π ψ c₁ c₂ ≃ₗ[ℂ]
      whittakerFunctionalSubmodule π ψ
        (c₁ * (whittakerShortRoot a b : R)) (c₂ * (whittakerLongRoot b lam : R)) where
  toFun ℓ := ⟨ℓ.1.comp (π (whittakerTorus a b lam)), fun u v ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, rep_torus_unip_comm, ℓ.2,
      whittakerChar_conj_torus]⟩
  invFun ℓ := ⟨ℓ.1.comp (π (whittakerTorus a⁻¹ b⁻¹ lam⁻¹)), fun u v ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, rep_torus_unip_comm, ℓ.2,
      whittakerChar_conj_torus]
    have h1 : (whittakerShortRoot a b : R) * (whittakerShortRoot a⁻¹ b⁻¹ : R) = 1 := by
      simp only [whittakerShortRoot, Units.val_mul, inv_inv]
      linear_combination (a : R) * ((a⁻¹ : Rˣ) : R) * unit_inv_mul_val b + unit_mul_inv_val a
    have h2 : (whittakerLongRoot b lam : R) * (whittakerLongRoot b⁻¹ lam⁻¹ : R) = 1 := by
      simp only [whittakerLongRoot, Units.val_mul, inv_inv, pow_two]
      linear_combination (b : R) ^ 2 * ((b⁻¹ : Rˣ) : R) ^ 2 * unit_inv_mul_val lam +
        ((b : R) * ((b⁻¹ : Rˣ) : R) + 1) * unit_mul_inv_val b
    rw [mul_assoc, h1, mul_one, mul_assoc, h2, mul_one]⟩
  left_inv ℓ := by
    ext v; simp only [LinearMap.comp_apply, ← mul_apply_eq_comp, ← map_mul,
      ← whittakerTorus_inv, mul_inv_cancel, map_one, one_apply_eq_self]
  right_inv ℓ := by
    ext v; simp only [LinearMap.comp_apply, ← mul_apply_eq_comp, ← map_mul,
      ← whittakerTorus_inv, inv_mul_cancel, map_one, one_apply_eq_self]
  map_add' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp
/-- Any two generic characters $(c_1, c_2)$ and $(c_1', c_2')$ yield isomorphic Whittaker
functional spaces for $\pi$. -/
theorem whittakerFunctional_nonempty_equiv_generic (π : Representation ℂ (WhittakerGSp4 R) V)
    (ψ : AddChar R ℂ) {c₁ c₂ c₁' c₂' : R}
    (h : IsGenericWhittaker c₁ c₂) (h' : IsGenericWhittaker c₁' c₂') :
    Nonempty (whittakerFunctionalSubmodule π ψ c₁ c₂ ≃ₗ[ℂ]
      whittakerFunctionalSubmodule π ψ c₁' c₂') := by
  rcases h with ⟨⟨u₁, rfl⟩, ⟨u₂, rfl⟩⟩
  rcases h' with ⟨⟨v₁, rfl⟩, ⟨v₂, rfl⟩⟩; refine ⟨?_⟩
  have e := whittakerTorusTwistEquiv π ψ u₁ u₂ (v₁ * u₁⁻¹) 1 (u₂ * v₂⁻¹)
  rw [units_short_cancel, units_long_cancel] at e; exact e
/-- Twisted Jacquet kernel submodule
$V(N, \psi_{c_1, c_2}) = \mathrm{span}_{\mathbb{C}}\{\pi(u) v - \psi_{c_1, c_2}(u) v\}$. -/
@[expose] def whittakerCoinvariantSubmodule (π : Representation ℂ (WhittakerGSp4 R) V)
    (ψ : AddChar R ℂ) (c₁ c₂ : R) : Submodule ℂ V :=
  Submodule.span ℂ {w : V | ∃ (u : WhittakerUnipotent R) (v : V),
    w = π (WhittakerUnipotent.toGSp4 u) v - whittakerChar ψ c₁ c₂ u • v}
/-- **Twisted Jacquet Module Duality**: $\mathrm{Wh}_{\psi_{c_1, c_2}}(\pi)$ is canonically
$\mathbb{C}$-linearly isomorphic to the algebraic dual $(V / V(N, \psi_{c_1, c_2}))^*$. -/
@[expose] def whittakerFunctionalEquivCoinvDual (π : Representation ℂ (WhittakerGSp4 R) V)
    (ψ : AddChar R ℂ) (c₁ c₂ : R) :
    whittakerFunctionalSubmodule π ψ c₁ c₂ ≃ₗ[ℂ]
      Module.Dual ℂ (V ⧸ whittakerCoinvariantSubmodule π ψ c₁ c₂) where
  toFun ℓ := Submodule.liftQ (whittakerCoinvariantSubmodule π ψ c₁ c₂) ℓ.1 (by
    rw [whittakerCoinvariantSubmodule, Submodule.span_le]; rintro _ ⟨u, v, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, ℓ.2 u v,
      sub_self])
  invFun f :=
    ⟨f.comp (Submodule.mkQ (whittakerCoinvariantSubmodule π ψ c₁ c₂)), fun u v ↦ by
      have hq : Submodule.mkQ (whittakerCoinvariantSubmodule π ψ c₁ c₂)
          (π (WhittakerUnipotent.toGSp4 u) v - whittakerChar ψ c₁ c₂ u • v) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨u, v, rfl⟩)
      exact sub_eq_zero.mp (by simpa [map_sub, map_smul, smul_eq_mul] using congrArg f hq)⟩
  left_inv _ := by ext v; rfl
  right_inv _ := by ext v; rfl
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl
/-- Multiplicity-one predicate: every two functionals in $\mathrm{Wh}_{\psi_{c_1, c_2}}(\pi)$
are $\mathbb{C}$-linearly dependent. -/
@[expose] def HasWhittakerMultiplicityOne (π : Representation ℂ (WhittakerGSp4 R) V)
    (ψ : AddChar R ℂ) (c₁ c₂ : R) : Prop :=
  ∀ ℓ₁ ℓ₂ : whittakerFunctionalSubmodule π ψ c₁ c₂,
    ℓ₁ ≠ 0 → ∃ c : ℂ, ℓ₂ = c • ℓ₁
/-- Finite-dimensional `finrank ≤ 1` implies `HasWhittakerMultiplicityOne`. -/
theorem hasWhittakerMultiplicityOne_of_finrank_le_one
    (π : Representation ℂ (WhittakerGSp4 R) V) (ψ : AddChar R ℂ) (c₁ c₂ : R)
    [Module.Finite ℂ (whittakerFunctionalSubmodule π ψ c₁ c₂)]
    (hdim : Module.finrank ℂ (whittakerFunctionalSubmodule π ψ c₁ c₂) ≤ 1) :
    HasWhittakerMultiplicityOne π ψ c₁ c₂ := by
  intro ℓ₁ ℓ₂ h₁
  have h1 : Module.finrank ℂ (whittakerFunctionalSubmodule π ψ c₁ c₂) = 1 :=
    le_antisymm hdim (Module.finrank_pos_iff.mpr ⟨⟨ℓ₁, 0, h₁⟩⟩)
  have hspan :
      Submodule.span ℂ ({ℓ₁} : Set (whittakerFunctionalSubmodule π ψ c₁ c₂)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton h₁, h1])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by rw [hspan]; trivial : ℓ₂ ∈ _)
  exact ⟨c, hc.symm⟩
/-- **Proportionality under Multiplicity One**: any two nonzero Whittaker functionals differ by a
nonzero scalar. -/
theorem whittaker_multiplicityOne_proportional (π : Representation ℂ (WhittakerGSp4 R) V)
    (ψ : AddChar R ℂ) (c₁ c₂ : R) (hm : HasWhittakerMultiplicityOne π ψ c₁ c₂)
    {ℓ₁ ℓ₂ : whittakerFunctionalSubmodule π ψ c₁ c₂}
    (h₁ : ℓ₁ ≠ 0) (h₂ : ℓ₂ ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ℓ₂ = c • ℓ₁ := by
  obtain ⟨c, hc⟩ := hm ℓ₁ ℓ₂ h₁
  exact ⟨c, fun h0 ↦ h₂ (by simpa [h0] using hc), hc⟩
/-- **Canonical Uniqueness of Normalized Spherical Whittaker Functions**: under multiplicity one,
$W_{\ell_i, v_0}(g) / \ell_i(v_0)$ is independent of the choice of nonzero functional $\ell_i$. -/
theorem whittaker_normalized_unique_of_multiplicityOne (π : Representation ℂ (WhittakerGSp4 R) V)
    (ψ : AddChar R ℂ) (c₁ c₂ : R) (hm : HasWhittakerMultiplicityOne π ψ c₁ c₂)
    {ℓ₁ ℓ₂ : whittakerFunctionalSubmodule π ψ c₁ c₂} {v₀ : V}
    (hv₁ : ℓ₁.1 v₀ ≠ 0) (hv₂ : ℓ₂.1 v₀ ≠ 0) (g : WhittakerGSp4 R) :
    whittakerMatrixCoeff π ψ c₁ c₂ ℓ₁ v₀ g / ℓ₁.1 v₀ =
      whittakerMatrixCoeff π ψ c₁ c₂ ℓ₂ v₀ g / ℓ₂.1 v₀ := by
  have hne₁ : ℓ₁ ≠ 0 := fun h ↦ hv₁ (by rw [h]; rfl)
  have hne₂ : ℓ₂ ≠ 0 := fun h ↦ hv₂ (by rw [h]; rfl)
  obtain ⟨c, hc0, rfl⟩ :=
    whittaker_multiplicityOne_proportional π ψ c₁ c₂ hm hne₁ hne₂
  simp only [whittakerMatrixCoeff, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul_of_tower,
    LinearMap.smul_apply, smul_eq_mul]; field_simp [hc0, hv₁]
/-- **Global Factorizability Uniqueness**: if two factorizable Whittaker functions over a finite
place set $S$ agree up to nonzero local scalars at every $v \in S$ and satisfy $W_v(1) = 1$, then
their global products coincide identically. -/
theorem whittaker_global_unique_of_local {ι : Type*} {G : ι → Type*} [∀ i, One (G i)]
    (S : Finset ι) (W₁ W₂ : ∀ i, G i → ℂ)
    (hprop : ∀ i ∈ S, ∃ c : ℂ, c ≠ 0 ∧ ∀ g, W₂ i g = c * W₁ i g)
    (hnorm₁ : ∀ i ∈ S, W₁ i 1 = 1) (hnorm₂ : ∀ i ∈ S, W₂ i 1 = 1) (g : ∀ i, G i) :
    ∏ i ∈ S, W₁ i (g i) = ∏ i ∈ S, W₂ i (g i) := by
  refine Finset.prod_congr rfl fun i hi ↦ ?_; obtain ⟨c, _, hce⟩ := hprop i hi
  have hc1 : c = 1 := by
    have := hce 1; rw [hnorm₁ i hi, hnorm₂ i hi, mul_one] at this; exact this.symm
  rw [hce (g i), hc1, one_mul]
end WhittakerFunctionals

/-! ### 5. Satake Parameters, $W(C_2)$, Symplectic Schur Polynomials, and Casselman--Shalika -/

section CasselmanShalika

/-- Unramified Satake parameter $(\alpha_0, \alpha_1, \alpha_2) \in (R^\times)^3$ for
$\widehat{G} = \mathrm{GSp}_4$, with spinor eigenvalues
$(\alpha_0, \alpha_0 \alpha_1, \alpha_0 \alpha_2, \alpha_0 \alpha_1 \alpha_2)$ and similitude
$\omega = \alpha_0^2 \alpha_1 \alpha_2$. -/
@[ext]
structure SatakeQuadruple (R : Type*) [CommRing R] where
  /-- Base Satake parameter $\alpha_0 \in R^\times$. -/ a0 : Rˣ
  /-- First $\mathrm{Sp}_4$-root Satake parameter $\alpha_1 \in R^\times$. -/ a1 : Rˣ
  /-- Second $\mathrm{Sp}_4$-root Satake parameter $\alpha_2 \in R^\times$. -/ a2 : Rˣ

namespace SatakeQuadruple
variable {R : Type*} [CommRing R]
/-- The four spinor Langlands eigenvalues
$(\alpha_0, \alpha_0 \alpha_1, \alpha_0 \alpha_2, \alpha_0 \alpha_1 \alpha_2)$. -/
@[expose] def spinorParam (A : SatakeQuadruple R) : Fin 4 → R
  | 0 => (A.a0 : R) | 1 => (A.a0 : R) * (A.a1 : R)
  | 2 => (A.a0 : R) * (A.a2 : R) | 3 => (A.a0 : R) * (A.a1 : R) * (A.a2 : R)
/-- Central character / similitude parameter $\omega = \alpha_0^2 \alpha_1 \alpha_2 \in R^\times$.
-/
@[expose] def similitude (A : SatakeQuadruple R) : Rˣ := A.a0 ^ 2 * A.a1 * A.a2
/-- Contragredient Satake parameter $A^\vee = (\alpha_0^{-1}, \alpha_1^{-1}, \alpha_2^{-1})$. -/
@[expose] def contragredient (A : SatakeQuadruple R) : SatakeQuadruple R :=
  ⟨A.a0⁻¹, A.a1⁻¹, A.a2⁻¹⟩
/-- Explicit $4 \times 4$ diagonal spinor Langlands matrix $A_q = \mathrm{diag}(\vec{\alpha})$. -/
@[expose] def spinorMat (A : SatakeQuadruple R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal A.spinorParam
/-- Pairing $\widehat{t}^{(a_1, a_2, c)} = \alpha_0^c \alpha_1^{a_1} \alpha_2^{a_2}$. -/
@[expose] def pair (A : SatakeQuadruple R) (lam : WhittakerCoweight) : R :=
  ((A.a0 ^ lam.c * A.a1 ^ lam.a1 * A.a2 ^ lam.a2 : Rˣ) : R)
/-- Symplectic pairing law $\alpha_0 \alpha_3 = \alpha_1 \alpha_2 = \omega$. -/
theorem spinorParam_symp_pair (A : SatakeQuadruple R) :
    A.spinorParam 0 * A.spinorParam 3 = (A.similitude : R) ∧
      A.spinorParam 1 * A.spinorParam 2 = (A.similitude : R) := by
  constructor <;> simp [spinorParam, similitude, pow_two] <;> ring
/-- Contragredient Satake eigenvalues are exact inverses of `A.spinorParam`. -/
theorem contragredient_spinorParam_mul (A : SatakeQuadruple R) (i : Fin 4) :
    A.contragredient.spinorParam i * A.spinorParam i = 1 := by
  have h0 := unit_inv_mul_val A.a0; have h1 := unit_inv_mul_val A.a1
  have h2 := unit_inv_mul_val A.a2
  fin_cases i <;> simp only [contragredient, spinorParam]
  · exact h0
  · linear_combination ((A.a1⁻¹ : Rˣ) : R) * (A.a1 : R) * h0 + h1
  · linear_combination ((A.a2⁻¹ : Rˣ) : R) * (A.a2 : R) * h0 + h2
  · linear_combination ((A.a1⁻¹ : Rˣ) : R) * (A.a1 : R) *
        ((A.a2⁻¹ : Rˣ) : R) * (A.a2 : R) * h0 +
      ((A.a2⁻¹ : Rˣ) : R) * (A.a2 : R) * h1 + h2
/-- Regularity predicate: the four spinor eigenvalues are pairwise distinct. -/
@[expose] def IsRegular (A : SatakeQuadruple R) : Prop :=
  ∀ i j : Fin 4, i ≠ j → A.spinorParam i ≠ A.spinorParam j
/-- First elementary symmetric polynomial $e_1 = \sum_i \alpha_i$. -/
@[expose] def elemSym1 (A : SatakeQuadruple R) : R :=
  A.spinorParam 0 + A.spinorParam 1 + A.spinorParam 2 + A.spinorParam 3
/-- Second elementary symmetric polynomial $e_2 = \sum_{i < j} \alpha_i \alpha_j$. -/
@[expose] def elemSym2 (A : SatakeQuadruple R) : R :=
  A.spinorParam 0 * A.spinorParam 1 + A.spinorParam 0 * A.spinorParam 2 +
    A.spinorParam 0 * A.spinorParam 3 + A.spinorParam 1 * A.spinorParam 2 +
    A.spinorParam 1 * A.spinorParam 3 + A.spinorParam 2 * A.spinorParam 3
/-- Third elementary symmetric polynomial $e_3 = \omega e_1$. -/
@[expose] def elemSym3 (A : SatakeQuadruple R) : R :=
  A.spinorParam 0 * A.spinorParam 1 * A.spinorParam 2 +
    A.spinorParam 0 * A.spinorParam 1 * A.spinorParam 3 +
    A.spinorParam 0 * A.spinorParam 2 * A.spinorParam 3 +
    A.spinorParam 1 * A.spinorParam 2 * A.spinorParam 3
/-- Fourth elementary symmetric polynomial $e_4 = \prod_i \alpha_i = \omega^2$. -/
@[expose] def elemSym4 (A : SatakeQuadruple R) : R :=
  A.spinorParam 0 * A.spinorParam 1 * A.spinorParam 2 * A.spinorParam 3
/-- Symplectic palindromic identities $e_3 = \omega e_1$ and $e_4 = \omega^2$. -/
theorem elemSym3_and_elemSym4 (A : SatakeQuadruple R) :
    A.elemSym3 = (A.similitude : R) * A.elemSym1 ∧ A.elemSym4 = (A.similitude : R) ^ 2 := by
  constructor <;> simp [elemSym3, elemSym4, elemSym1, similitude, spinorParam, pow_two] <;> ring
/-- Short simple reflection $s_1$ of $W(C_2)$ on Satake parameters. -/
@[expose] def reflS1 (A : SatakeQuadruple R) : SatakeQuadruple R := ⟨A.a0, A.a2, A.a1⟩
/-- Long simple reflection $s_2(\alpha_0, \alpha_1, \alpha_2) = (\alpha_0 \alpha_2, \alpha_1,
\alpha_2^{-1})$. -/
@[expose] def reflS2 (A : SatakeQuadruple R) : SatakeQuadruple R :=
  ⟨A.a0 * A.a2, A.a1, A.a2⁻¹⟩
/-- $s_1$ and $s_2$ preserve the similitude $\omega$. -/
theorem similitude_reflS1_reflS2 (A : SatakeQuadruple R) :
    A.reflS1.similitude = A.similitude ∧ A.reflS2.similitude = A.similitude := by
  refine ⟨by ext; simp [reflS1, similitude]; ring, by
    ext; simp only [reflS2, similitude, Units.val_mul, pow_two]
    linear_combination (A.a0 : R) ^ 2 * (A.a1 : R) * (A.a2 : R) * unit_mul_inv_val A.a2⟩
/-- $s_1$ swaps $\alpha_0 \alpha_1 \leftrightarrow \alpha_0 \alpha_2$ on `spinorParam`. -/
theorem spinorParam_reflS1 (A : SatakeQuadruple R) :
    A.reflS1.spinorParam = fun i ↦ A.spinorParam (![0, 2, 1, 3] i) := by
  funext i; fin_cases i <;> try rfl
  change (A.a0 : R) * (A.a2 : R) * (A.a1 : R) = (A.a0 : R) * (A.a1 : R) * (A.a2 : R); ring
/-- $s_2$ permutes `spinorParam` by $(0\,2)(1\,3)$. -/
theorem spinorParam_reflS2 (A : SatakeQuadruple R) :
    A.reflS2.spinorParam = fun i ↦ A.spinorParam (![2, 3, 0, 1] i) := by
  have h2 := unit_mul_inv_val A.a2
  funext i; fin_cases i
  · rfl
  · change (A.a0 : R) * (A.a2 : R) * (A.a1 : R) = (A.a0 : R) * (A.a1 : R) * (A.a2 : R); ring
  · change (A.a0 : R) * (A.a2 : R) * ((A.a2⁻¹ : Rˣ) : R) = (A.a0 : R)
    linear_combination (A.a0 : R) * h2
  · change (A.a0 : R) * (A.a2 : R) * (A.a1 : R) * ((A.a2⁻¹ : Rˣ) : R) = (A.a0 : R) * (A.a1 : R)
    linear_combination (A.a0 : R) * (A.a1 : R) * h2
/-- Entry formula for the diagonal spinor matrix `A.spinorMat`. -/
@[simp] theorem spinorMat_apply (A : SatakeQuadruple R) (i j : Fin 4) :
    A.spinorMat i j = if i = j then A.spinorParam i else 0 := by
  simp [spinorMat, Matrix.diagonal_apply]
/-- Every spinor eigenvalue $\alpha_i$ of a Satake parameter over a field is nonzero. -/
theorem spinorParam_ne_zero {K : Type*} [Field K] (A : SatakeQuadruple K) (i : Fin 4) :
    A.spinorParam i ≠ 0 := by
  fin_cases i <;> simp [spinorParam, A.a0.ne_zero, A.a1.ne_zero, A.a2.ne_zero]
/-- All four spinor eigenvalues of the trivial parameter $(1, 1, 1)$ equal $1$. -/
@[simp] theorem spinorParam_trivial (i : Fin 4) :
    (⟨1, 1, 1⟩ : SatakeQuadruple R).spinorParam i = 1 := by
  fin_cases i <;> simp [spinorParam]
/-- Symplectic polynomial expansion of $\prod_{i=0}^3 (1 - \alpha_i X)$. -/
theorem prod_one_sub_spinorParam (A : SatakeQuadruple R) (X : R) :
    (∏ i : Fin 4, (1 - A.spinorParam i * X)) = 1 - A.elemSym1 * X + A.elemSym2 * X ^ 2 -
      (A.similitude : R) * A.elemSym1 * X ^ 3 + (A.similitude : R) ^ 2 * X ^ 4 := by
  rw [Fin.prod_univ_four, ← A.elemSym3_and_elemSym4.1, ← A.elemSym3_and_elemSym4.2]
  simp only [elemSym1, elemSym2, elemSym3, elemSym4]; ring
/-- Product of all four spinor eigenvalues equals $\omega^2$. -/
theorem prod_spinorParam (A : SatakeQuadruple R) :
    (∏ i : Fin 4, A.spinorParam i) = (A.similitude : R) ^ 2 := by
  rw [Fin.prod_univ_four, ← A.elemSym3_and_elemSym4.2, elemSym4]
end SatakeQuadruple

/-- The $8$-element Weyl group $W(C_2) \cong D_8$ of $\mathrm{GSp}_4$. -/
inductive WeylC2
  /-- Identity $e$. -/ | id
  /-- Short simple reflection $s_1$. -/ | s1
  /-- Long simple reflection $s_2$. -/ | s2
  /-- Product $s_1 s_2$. -/ | s1s2
  /-- Product $s_2 s_1$. -/ | s2s1
  /-- Product $s_1 s_2 s_1$. -/ | s1s2s1
  /-- Product $s_2 s_1 s_2$. -/ | s2s1s2
  /-- Longest element $w_0 = (s_1 s_2)^2$. -/ | w0
  deriving DecidableEq

namespace WeylC2
/-- All $8$ elements of $W(C_2)$ as a finite list. -/
@[expose] def all : List WeylC2 := [.id, .s1, .s2, .s1s2, .s2s1, .s1s2s1, .s2s1s2, .w0]
/-- Sign character $\mathrm{sgn}(w) \in \{+1, -1\}$ of $w \in W(C_2)$. -/
@[expose] def sgn : WeylC2 → ℤ
  | .id | .s1s2 | .s2s1 | .w0 => 1
  | .s1 | .s2 | .s1s2s1 | .s2s1s2 => -1
/-- Action of $w \in W(C_2)$ on a coweight $(a_1, a_2, c) \in \mathbb{Z}^3$. -/
@[expose] def actWeight (w : WeylC2) (lam : WhittakerCoweight) : WhittakerCoweight :=
  match w with
  | .id => ⟨lam.a1, lam.a2, lam.c⟩ | .s1 => ⟨lam.a2, lam.a1, lam.c⟩
  | .s2 => ⟨lam.a1, lam.c - lam.a2, lam.c⟩ | .s1s2 => ⟨lam.c - lam.a2, lam.a1, lam.c⟩
  | .s2s1 => ⟨lam.a2, lam.c - lam.a1, lam.c⟩ | .s1s2s1 => ⟨lam.c - lam.a1, lam.a2, lam.c⟩
  | .s2s1s2 => ⟨lam.c - lam.a2, lam.c - lam.a1, lam.c⟩
  | .w0 => ⟨lam.c - lam.a1, lam.c - lam.a2, lam.c⟩
/-- Exact integral shift $w(\rho^\vee) - \rho^\vee \in \mathbb{Z}^3$. -/
@[expose] def rhoShift : WeylC2 → WhittakerCoweight
  | .id => ⟨0, 0, 0⟩ | .s1 => ⟨-1, 1, 0⟩ | .s2 => ⟨0, -1, 0⟩ | .s1s2 => ⟨-2, 1, 0⟩
  | .s2s1 => ⟨-1, -2, 0⟩ | .s1s2s1 => ⟨-3, 0, 0⟩
  | .s2s1s2 => ⟨-2, -2, 0⟩ | .w0 => ⟨-3, -1, 0⟩
/-- Shifted Weyl action $w \cdot \lambda = w(\lambda + \rho^\vee) - \rho^\vee$. -/
@[expose] def dotAct (w : WeylC2) (lam : WhittakerCoweight) : WhittakerCoweight :=
  ⟨(w.actWeight lam).a1 + w.rhoShift.a1, (w.actWeight lam).a2 + w.rhoShift.a2,
    (w.actWeight lam).c + w.rhoShift.c⟩
end WeylC2

/-- Pairwise Cauchy convolution of two $\mathbb{N}$-indexed sequences in a commutative ring $R$. -/
@[expose] def seqConv {R : Type*} [CommRing R] (f g : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), f k * g (n - k)
/-- Complete homogeneous symmetric polynomial $h_k(\alpha_0, \alpha_1, \alpha_2, \alpha_3)$
defined as the $4$-fold Cauchy convolution of the geometric sequences $m \mapsto \alpha_i^m$. -/
@[expose] def completeHomog4 {R : Type*} [CommRing R] (α : Fin 4 → R) : ℕ → R :=
  seqConv (seqConv (fun k ↦ α 0 ^ k) (fun k ↦ α 1 ^ k))
    (seqConv (fun k ↦ α 2 ^ k) (fun k ↦ α 3 ^ k))
/-- Integer-indexed complete homogeneous symmetric polynomial (`0` for $k < 0$). -/
@[expose] def completeHomog4Z {R : Type*} [CommRing R] (α : Fin 4 → R) (k : ℤ) : R :=
  if 0 ≤ k then completeHomog4 α k.toNat else 0
/-- Commutativity of Cauchy convolution. -/
theorem seqConv_comm {R : Type*} [CommRing R] (f g : ℕ → R) (n : ℕ) :
    seqConv f g n = seqConv g f n := by
  unfold seqConv; rw [← Finset.sum_range_reflect]
  exact Finset.sum_congr rfl fun k hk ↦ by
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hle, mul_comm]
/-- Associativity of Cauchy convolution. -/
theorem seqConv_assoc {R : Type*} [CommRing R] (f g h : ℕ → R) (n : ℕ) :
    seqConv (seqConv f g) h n = seqConv f (seqConv g h) n := by
  unfold seqConv; simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hp ⊢
    exact ⟨le_trans hp.2 hp.1, Nat.sub_le_sub_right hp.1 b⟩
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq; rcases heq with ⟨rfl, hsub⟩
    have ha : a₁ = a₂ := by omega
    subst ha; rfl
  · rintro ⟨c, d⟩ hq; simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hq
    exact ⟨⟨c + d, c⟩,
      by simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff]; omega, by simp⟩
  · rintro ⟨a, b⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hp
    rw [show n - b - (a - b) = n - a by omega, mul_assoc]
/-- Convolving a sequence $f$ with $m \mapsto x^m$ satisfies the shift law. -/
theorem seqConv_geom_succ {R : Type*} [CommRing R] (f : ℕ → R) (x : R) (n : ℕ) :
    seqConv f (fun k ↦ x ^ k) (n + 1) = f (n + 1) + x * seqConv f (fun k ↦ x ^ k) n := by
  unfold seqConv; rw [Finset.sum_range_succ, Nat.sub_self]; dsimp only
  rw [pow_zero, mul_one, add_comm, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ', mul_left_comm]
/-- Zero-th complete homogeneous symmetric polynomial $h_0(\vec{\alpha}) = 1$. -/
@[simp] theorem completeHomog4_zero {R : Type*} [CommRing R] (α : Fin 4 → R) :
    completeHomog4 α 0 = 1 := by simp [completeHomog4, seqConv]
/-- First complete homogeneous symmetric polynomial $h_1(\vec{\alpha}) = \sum_i \alpha_i$. -/
theorem completeHomog4_one {R : Type*} [CommRing R] (α : Fin 4 → R) :
    completeHomog4 α 1 = α 0 + α 1 + α 2 + α 3 := by
  simp [completeHomog4, seqConv, Finset.sum_range_succ]; ring
/-- Symmetry of `completeHomog4` under swapping indices $1$ and $2$. -/
theorem completeHomog4_swap12 {R : Type*} [CommRing R] (α : Fin 4 → R) (k : ℕ) :
    completeHomog4 (fun i ↦ α (![0, 2, 1, 3] i)) k = completeHomog4 α k := by
  unfold completeHomog4
  change seqConv (seqConv (fun m ↦ α 0 ^ m) (fun m ↦ α 2 ^ m))
      (seqConv (fun m ↦ α 1 ^ m) (fun m ↦ α 3 ^ m)) k = _
  rw [seqConv_assoc, seqConv_assoc (fun m ↦ α 0 ^ m) (fun m ↦ α 1 ^ m)]
  congr 1; funext n; rw [← seqConv_assoc, ← seqConv_assoc (fun m ↦ α 1 ^ m)]
  congr 1; funext m; exact seqConv_comm _ _ m
/-- Symmetry of `completeHomog4` under the double swap $(0\,2)(1\,3)$. -/
theorem completeHomog4_swap02_13 {R : Type*} [CommRing R] (α : Fin 4 → R) (k : ℕ) :
    completeHomog4 (fun i ↦ α (![2, 3, 0, 1] i)) k = completeHomog4 α k := by
  unfold completeHomog4
  change seqConv (seqConv (fun m ↦ α 2 ^ m) (fun m ↦ α 3 ^ m))
      (seqConv (fun m ↦ α 0 ^ m) (fun m ↦ α 1 ^ m)) k = _
  exact seqConv_comm _ _ k

/-- **Exact Degree-$4$ Linear Recurrence for Complete Homogeneous Symmetric Polynomials**:
$h_{k+4} - e_1 h_{k+3} + e_2 h_{k+2} - e_3 h_{k+1} + e_4 h_k = 0$ for all $k \in \mathbb{N}$. -/
theorem completeHomog4_recurrence {R : Type*} [CommRing R] (α : Fin 4 → R) (k : ℕ) :
    let e1 := α 0 + α 1 + α 2 + α 3
    let e2 := α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3
    let e3 := α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3
    let e4 := α 0 * α 1 * α 2 * α 3
    completeHomog4 α (k + 4) - e1 * completeHomog4 α (k + 3) +
      e2 * completeHomog4 α (k + 2) - e3 * completeHomog4 α (k + 1) +
      e4 * completeHomog4 α k = 0 := by
  let g0 : ℕ → R := fun n ↦ α 0 ^ n
  let g1 : ℕ → R := seqConv g0 (fun n ↦ α 1 ^ n)
  let g2 : ℕ → R := seqConv g1 (fun n ↦ α 2 ^ n)
  let g3 : ℕ → R := seqConv g2 (fun n ↦ α 3 ^ n)
  have hg3 : ∀ n, completeHomog4 α n = g3 n := fun n ↦
    (seqConv_assoc (seqConv g0 (fun m ↦ α 1 ^ m))
      (fun m ↦ α 2 ^ m) (fun m ↦ α 3 ^ m) n).symm
  have s3 : ∀ n, g3 (n + 1) - α 3 * g3 n = g2 (n + 1) := fun n ↦ by
    dsimp [g3]; rw [seqConv_geom_succ]; ring
  have s2 : ∀ n, g2 (n + 1) - α 2 * g2 n = g1 (n + 1) := fun n ↦ by
    dsimp [g2]; rw [seqConv_geom_succ]; ring
  have s1 : ∀ n, g1 (n + 1) - α 1 * g1 n = g0 (n + 1) := fun n ↦ by
    dsimp [g1]; rw [seqConv_geom_succ]; ring
  have s0 : g0 (k + 4) - α 0 * g0 (k + 3) = 0 := by dsimp [g0]; rw [pow_succ']; ring
  simp only [hg3]
  linear_combination s3 (k + 3) - (α 0 + α 1 + α 2) * s3 (k + 2) +
    (α 0 * α 1 + α 0 * α 2 + α 1 * α 2) * s3 (k + 1) - (α 0 * α 1 * α 2) * s3 k +
    s2 (k + 3) - (α 0 + α 1) * s2 (k + 2) + (α 0 * α 1) * s2 (k + 1) +
    s1 (k + 3) - α 0 * s1 (k + 2) + s0
/-- First complete homogeneous polynomial on a Satake parameter equals $e_1(A)$. -/
theorem completeHomog4_one_satake {R : Type*} [CommRing R] (A : SatakeQuadruple R) :
    completeHomog4 A.spinorParam 1 = A.elemSym1 := completeHomog4_one A.spinorParam
/-- Symplectic degree-$4$ recurrence for `completeHomog4 A.spinorParam` in terms of $e_1, e_2,
\omega$. -/
theorem completeHomog4_satake_recurrence {R : Type*} [CommRing R] (A : SatakeQuadruple R)
    (k : ℕ) :
    completeHomog4 A.spinorParam (k + 4) - A.elemSym1 * completeHomog4 A.spinorParam (k + 3) +
      A.elemSym2 * completeHomog4 A.spinorParam (k + 2) -
      (A.similitude : R) * A.elemSym1 * completeHomog4 A.spinorParam (k + 1) +
      (A.similitude : R) ^ 2 * completeHomog4 A.spinorParam k = 0 := by
  rw [← A.elemSym3_and_elemSym4.1, ← A.elemSym3_and_elemSym4.2]
  exact completeHomog4_recurrence A.spinorParam k
/-- Evaluation of `completeHomog4Z` on nonnegative integers. -/
@[simp] theorem completeHomog4Z_natCast {R : Type*} [CommRing R] (α : Fin 4 → R) (n : ℕ) :
    completeHomog4Z α (n : ℤ) = completeHomog4 α n := by simp [completeHomog4Z]
/-- Vanishing of `completeHomog4Z` on negative integers. -/
theorem completeHomog4Z_of_neg {R : Type*} [CommRing R] (α : Fin 4 → R) {k : ℤ} (hk : k < 0) :
    completeHomog4Z α k = 0 := by simp [completeHomog4Z, not_le.mpr hk]
/-- Evaluation of `completeHomog4Z` on any `k ≥ 0`. -/
theorem completeHomog4Z_of_nonneg {R : Type*} [CommRing R] (α : Fin 4 → R) {k : ℤ}
    (hk : 0 ≤ k) : completeHomog4Z α k = completeHomog4 α k.toNat := by
  simp [completeHomog4Z, hk]
/-- $W(C_2)$-invariance of `completeHomog4Z` under $s_1$ and $s_2$. -/
theorem completeHomog4Z_reflS1_reflS2 {R : Type*} [CommRing R] (A : SatakeQuadruple R) (k : ℤ) :
    completeHomog4Z A.reflS1.spinorParam k = completeHomog4Z A.spinorParam k ∧
      completeHomog4Z A.reflS2.spinorParam k = completeHomog4Z A.spinorParam k := by
  constructor <;> (unfold completeHomog4Z; split_ifs)
  · rw [SatakeQuadruple.spinorParam_reflS1]; exact completeHomog4_swap12 A.spinorParam k.toNat
  · rfl
  · rw [SatakeQuadruple.spinorParam_reflS2]; exact completeHomog4_swap02_13 A.spinorParam k.toNat
  · rfl
/-- Scaled $4$-fold Cauchy convolution expansion of $h_n(\vec{\alpha}) X^n$. -/
theorem completeHomog4_mul_pow_eq_sum {R : Type*} [CommRing R] (α : Fin 4 → R) (X : R)
    (n : ℕ) :
    completeHomog4 α n * X ^ n =
      ∑ j ∈ Finset.range (n + 1),
        (∑ m ∈ Finset.range (j + 1), (α 0 * X) ^ m * (α 1 * X) ^ (j - m)) *
          (∑ m ∈ Finset.range (n - j + 1), (α 2 * X) ^ m * (α 3 * X) ^ (n - j - m)) := by
  have hsc : ∀ (f g : ℕ → R) (m : ℕ),
      seqConv f g m * X ^ m = seqConv (fun k ↦ f k * X ^ k) (fun k ↦ g k * X ^ k) m := by
    intro f g m; unfold seqConv; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show X ^ m = X ^ k * X ^ (m - k) by rw [← pow_add, Nat.add_sub_of_le hle]]; ring
  unfold completeHomog4; rw [hsc]
  have hpair : ∀ (a b : R), (fun k ↦ seqConv (fun m ↦ a ^ m) (fun m ↦ b ^ m) k * X ^ k) =
      seqConv (fun k ↦ (a * X) ^ k) (fun k ↦ (b * X) ^ k) := fun a b ↦ by
    funext k; rw [hsc]; simp only [mul_pow]
  rw [hpair, hpair]; rfl
/-- Partial-fraction sum $\sum_{i=0}^3 \alpha_i^k / \prod_{j \neq i} (\alpha_i - \alpha_j)$. -/
@[expose] def completeHomog4PF {K : Type*} [Field K] (α : Fin 4 → K) (k : ℕ) : K :=
  ∑ i : Fin 4, α i ^ k / ∏ j ∈ Finset.univ.erase i, (α i - α j)
/-- Quadratic linear combination of shifted partial-fraction sums `completeHomog4PF`. -/
theorem completeHomog4PF_linear_comb {K : Type*} [Field K] (α : Fin 4 → K) (c₁ c₂ : K)
    (ℓ : ℕ) :
    completeHomog4PF α (ℓ + 3) - c₁ * completeHomog4PF α (ℓ + 2) +
        c₂ * completeHomog4PF α (ℓ + 1) =
      ∑ i : Fin 4, (α i ^ (ℓ + 3) - c₁ * α i ^ (ℓ + 2) + c₂ * α i ^ (ℓ + 1)) /
        ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
  unfold completeHomog4PF
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
private lemma completeHomog4PF_expand {K : Type*} [Field K] (α : Fin 4 → K) (k : ℕ) :
    completeHomog4PF α k =
      α 0 ^ k / ((α 0 - α 1) * (α 0 - α 2) * (α 0 - α 3)) -
        α 1 ^ k / ((α 0 - α 1) * (α 1 - α 2) * (α 1 - α 3)) +
        α 2 ^ k / ((α 0 - α 2) * (α 1 - α 2) * (α 2 - α 3)) -
        α 3 ^ k / ((α 0 - α 3) * (α 1 - α 3) * (α 2 - α 3)) := by
  simp only [completeHomog4PF, Fin.sum_univ_four,
    show (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} by decide,
    show (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} by decide,
    show (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} by decide,
    show (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} by decide,
    Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  rw [show (α 1 - α 0) * ((α 1 - α 2) * (α 1 - α 3)) =
        -((α 0 - α 1) * (α 1 - α 2) * (α 1 - α 3)) by ring,
    show (α 3 - α 0) * ((α 3 - α 1) * (α 3 - α 2)) =
        -((α 0 - α 3) * (α 1 - α 3) * (α 2 - α 3)) by ring, div_neg, div_neg]
  simp only [mul_assoc, show (α 2 - α 0) * ((α 2 - α 1) * (α 2 - α 3)) =
    (α 0 - α 2) * ((α 1 - α 2) * (α 2 - α 3)) by ring]; ring

/-- `completeHomog4PF` satisfies the exact same degree-$4$ linear recurrence. -/
theorem completeHomog4PF_recurrence {K : Type*} [Field K] (α : Fin 4 → K) (n : ℕ) :
    let e1 := α 0 + α 1 + α 2 + α 3
    let e2 := α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3
    let e3 := α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3
    let e4 := α 0 * α 1 * α 2 * α 3
    completeHomog4PF α (n + 4) - e1 * completeHomog4PF α (n + 3) +
      e2 * completeHomog4PF α (n + 2) - e3 * completeHomog4PF α (n + 1) +
      e4 * completeHomog4PF α n = 0 := by
  intro e1 e2 e3 e4; unfold completeHomog4PF
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hfac : (α i - α 0) * (α i - α 1) * (α i - α 2) * (α i - α 3) = 0 := by
    fin_cases i <;> simp
  set d := ∏ j ∈ Finset.univ.erase i, (α i - α j)
  rw [show α i ^ (n + 4) / d - e1 * (α i ^ (n + 3) / d) + e2 * (α i ^ (n + 2) / d) -
      e3 * (α i ^ (n + 1) / d) + e4 * (α i ^ n / d) =
      α i ^ n * ((α i - α 0) * (α i - α 1) * (α i - α 2) * (α i - α 3)) / d by
        dsimp [e1, e2, e3, e4]; ring, hfac, mul_zero, zero_div]

/-- Vandermonde vanishing for $m \in \{0, 1, 2\}$ and exact match with `completeHomog4` on
$m \in \{3, 4, 5, 6\}$. -/
theorem completeHomog4PF_base {K : Type*} [Field K] (α : Fin 4 → K)
    (hreg : ∀ i j : Fin 4, i ≠ j → α i ≠ α j) :
    completeHomog4PF α 0 = 0 ∧ completeHomog4PF α 1 = 0 ∧ completeHomog4PF α 2 = 0 ∧
      completeHomog4PF α 3 = 1 ∧ completeHomog4PF α 4 = completeHomog4 α 1 ∧
      completeHomog4PF α 5 = completeHomog4 α 2 ∧
      completeHomog4PF α 6 = completeHomog4 α 3 := by
  have hne : ∀ i j : Fin 4, i ≠ j → α i - α j ≠ 0 :=
    fun i j hij ↦ sub_ne_zero.mpr (hreg i j hij)
  have h01 := hne 0 1 (by decide); have h02 := hne 0 2 (by decide); have h03 := hne 0 3 (by decide)
  have h12 := hne 1 2 (by decide); have h13 := hne 1 3 (by decide); have h23 := hne 2 3 (by decide)
  have h0 : completeHomog4PF α 0 = 0 := by rw [completeHomog4PF_expand]; field_simp; ring
  have h1 : completeHomog4PF α 1 = 0 := by rw [completeHomog4PF_expand]; field_simp; ring
  have h2 : completeHomog4PF α 2 = 0 := by rw [completeHomog4PF_expand]; field_simp; ring
  have h3 : completeHomog4PF α 3 = 1 := by rw [completeHomog4PF_expand]; field_simp; ring
  set e1 := α 0 + α 1 + α 2 + α 3
  set e2 := α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3
  set e3 := α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3
  set e4 := α 0 * α 1 * α 2 * α 3
  have h4 : completeHomog4PF α 4 = completeHomog4 α 1 := by
    rw [completeHomog4_one]
    linear_combination completeHomog4PF_recurrence α 0 + e1 * h3 - e2 * h2 + e3 * h1 - e4 * h0
  have h5 : completeHomog4PF α 5 = completeHomog4 α 2 := by
    rw [show completeHomog4 α 2 = e1 * completeHomog4 α 1 - e2 by
      unfold completeHomog4 seqConv; simp [Finset.sum_range_succ, e1, e2]; ring]
    linear_combination completeHomog4PF_recurrence α 1 + e1 * h4 - e2 * h3 + e3 * h2 - e4 * h1
  have h6 : completeHomog4PF α 6 = completeHomog4 α 3 := by
    rw [show completeHomog4 α 3 = e1 * completeHomog4 α 2 - e2 * completeHomog4 α 1 + e3 by
      unfold completeHomog4 seqConv; simp [Finset.sum_range_succ, e1, e2, e3]; ring]
    linear_combination completeHomog4PF_recurrence α 2 + e1 * h5 - e2 * h4 + e3 * h3 - e4 * h2
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

/-- **Universal Partial-Fraction Evaluation of $h_k(\vec{\alpha})$**: for pairwise distinct
$\alpha_0, \alpha_1, \alpha_2, \alpha_3$ in a field $K$ and every $k \in \mathbb{N}$,
$h_k(\vec{\alpha}) = \sum_{i=0}^3 \frac{\alpha_i^{k+3}}{\prod_{j \neq i} (\alpha_i - \alpha_j)}$.
-/
theorem completeHomog4_eq_partialFraction {K : Type*} [Field K] (α : Fin 4 → K)
    (hreg : ∀ i j : Fin 4, i ≠ j → α i ≠ α j) (k : ℕ) :
    completeHomog4 α k = completeHomog4PF α (k + 3) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rw [completeHomog4_zero]; exact (completeHomog4PF_base α hreg).2.2.2.1.symm
    | 1 => exact (completeHomog4PF_base α hreg).2.2.2.2.1.symm
    | 2 => exact (completeHomog4PF_base α hreg).2.2.2.2.2.1.symm
    | 3 => exact (completeHomog4PF_base α hreg).2.2.2.2.2.2.symm
    | m + 4 =>
      linear_combination completeHomog4_recurrence α m - completeHomog4PF_recurrence α (m + 3) +
        (α 0 + α 1 + α 2 + α 3) * ih (m + 3) (by omega) -
        (α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3) *
          ih (m + 2) (by omega) +
        (α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3) *
          ih (m + 1) (by omega) - (α 0 * α 1 * α 2 * α 3) * ih m (by omega)

/-- Integer-indexed partial-fraction identity valid for all $k \ge -3$. -/
theorem completeHomog4Z_eq_partialFraction {K : Type*} [Field K] (α : Fin 4 → K)
    (hreg : ∀ i j : Fin 4, i ≠ j → α i ≠ α j) {k : ℤ} (hk : -3 ≤ k) :
    completeHomog4Z α k = completeHomog4PF α (k + 3).toNat := by
  by_cases h0 : 0 ≤ k
  · simp only [completeHomog4Z, h0, ↓reduceIte, show (k + 3).toNat = k.toNat + 3 by omega,
      completeHomog4_eq_partialFraction α hreg]
  · simp only [completeHomog4Z, h0, ↓reduceIte]
    have hbase := completeHomog4PF_base α hreg
    rcases (show k = -3 ∨ k = -2 ∨ k = -1 by omega) with rfl | rfl | rfl
    · exact hbase.1.symm
    · exact hbase.2.1.symm
    · exact hbase.2.2.1.symm

/-- Classical $2$-row $\mathrm{GL}_4$ Schur polynomial
$s_{(l_1, l_2)}(\vec{\alpha}) = h_{l_1} h_{l_2} - h_{l_1 + 1} h_{l_2 - 1}$. -/
@[expose] def glSchurTwoRow {R : Type*} [CommRing R] (α : Fin 4 → R) (l₁ l₂ : ℤ) : R :=
  completeHomog4Z α l₁ * completeHomog4Z α l₂ -
    completeHomog4Z α (l₁ + 1) * completeHomog4Z α (l₂ - 1)
/-- Symplectic $\mathrm{GSp}_4$ Schur polynomial
$s^{\mathrm{Sp}_4}_{(l_1, l_2)}(A) = s_{(l_1, l_2)}(\vec{\alpha}) - \omega\,
s_{(l_1 - 1, l_2 - 1)}(\vec{\alpha})$. -/
@[expose] def symplecticSchur {R : Type*} [CommRing R] (A : SatakeQuadruple R)
    (l₁ l₂ : ℤ) : R :=
  glSchurTwoRow A.spinorParam l₁ l₂ -
    (A.similitude : R) * glSchurTwoRow A.spinorParam (l₁ - 1) (l₂ - 1)
/-- On single-row partitions $(k, 0)$ ($k \ge 0$), `symplecticSchur` collapses to
$h_k(\vec{\alpha})$. -/
theorem symplecticSchur_row0 {R : Type*} [CommRing R] (A : SatakeQuadruple R) (k : ℕ) :
    symplecticSchur A k 0 = completeHomog4 A.spinorParam k := by
  have hm1 : completeHomog4Z A.spinorParam ((0 : ℤ) - 1) = 0 :=
    completeHomog4Z_of_neg _ (by omega)
  have hm2 : completeHomog4Z A.spinorParam ((0 : ℤ) - 1 - 1) = 0 :=
    completeHomog4Z_of_neg _ (by omega)
  unfold symplecticSchur glSchurTwoRow
  rw [hm1, hm2, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, completeHomog4Z_natCast,
    completeHomog4Z_natCast, completeHomog4_zero]; ring
/-- $W(C_2)$-invariance of `symplecticSchur` under the simple reflections $s_1$ and $s_2$. -/
theorem symplecticSchur_reflS1_reflS2 {R : Type*} [CommRing R] (A : SatakeQuadruple R)
    (l₁ l₂ : ℤ) :
    symplecticSchur A.reflS1 l₁ l₂ = symplecticSchur A l₁ l₂ ∧
      symplecticSchur A.reflS2 l₁ l₂ = symplecticSchur A l₁ l₂ :=
  ⟨by simp only [symplecticSchur, glSchurTwoRow, A.similitude_reflS1_reflS2.1,
        (completeHomog4Z_reflS1_reflS2 A _).1],
   by simp only [symplecticSchur, glSchurTwoRow, A.similitude_reflS1_reflS2.2,
        (completeHomog4Z_reflS1_reflS2 A _).2]⟩
/-- Weyl denominator $\Delta_{C_2}(A)$ of $\widehat{G} = \mathrm{GSp}_4$. -/
@[expose] def whittakerWeylDenom {R : Type*} [CommRing R] (A : SatakeQuadruple R) : R :=
  (1 - (A.a2 : R) * ((A.a1⁻¹ : Rˣ) : R)) * (1 - ((A.a2⁻¹ : Rˣ) : R)) *
    (1 - ((A.a1⁻¹ : Rˣ) : R)) * (1 - ((A.a1⁻¹ : Rˣ) : R) * ((A.a2⁻¹ : Rˣ) : R))
/-- Weyl bialternant character
$\chi_\lambda(A) = \Delta_{C_2}(A)^{-1} \sum_{w \in W(C_2)} \mathrm{sgn}(w)\,
A^{w(\lambda + \rho^\vee) - \rho^\vee}$ of the dual group $\mathrm{GSp}_4$. -/
@[expose] def whittakerWeylBialternant {K : Type*} [Field K] (A : SatakeQuadruple K)
    (lam : WhittakerCoweight) : K :=
  (WeylC2.all.map fun w ↦ (w.sgn : K) * A.pair (w.dotAct lam)).sum / whittakerWeylDenom A

/-- Regularity of a Satake parameter implies non-vanishing of the Weyl denominator. -/
theorem whittakerWeylDenom_ne_zero_of_isRegular {K : Type*} [Field K] {A : SatakeQuadruple K}
    (hreg : A.IsRegular) : whittakerWeylDenom A ≠ 0 := by
  have h01 := hreg 0 1 (by decide); have h02 := hreg 0 2 (by decide)
  have h03 := hreg 0 3 (by decide); have h12 := hreg 1 2 (by decide)
  simp only [SatakeQuadruple.spinorParam] at h01 h02 h03 h12
  have ha1 := A.a1.ne_zero; have ha2 := A.a2.ne_zero
  unfold whittakerWeylDenom; simp only [Units.val_inv_eq_inv_val]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;> intro h <;>
    have heq := sub_eq_zero.mp h
  · field_simp [ha1] at heq; exact h12 (by rw [heq])
  · field_simp [ha2] at heq; exact h02 (by rw [heq, mul_one])
  · field_simp [ha1] at heq; exact h01 (by rw [heq, mul_one])
  · field_simp [ha1, ha2] at heq; exact h03 (by rw [mul_assoc, heq, mul_one])

private lemma weylBialternant_eq_symplecticSchur_nat {K : Type*} [Field K]
    (A : SatakeQuadruple K) (hreg : A.IsRegular) (l₁ l₂ : ℕ) :
    whittakerWeylBialternant A ⟨(l₁ : ℤ) + l₂, l₁, (l₁ : ℤ) + l₂⟩ =
      symplecticSchur A l₁ l₂ := by
  have hden := whittakerWeylDenom_ne_zero_of_isRegular hreg
  have ha0 := A.a0.ne_zero; have ha1 := A.a1.ne_zero; have ha2 := A.a2.ne_zero
  let α := A.spinorParam
  let d : Fin 4 → K := fun i ↦ ∏ j ∈ Finset.univ.erase i, (α i - α j)
  let ω : K := (A.similitude : K)
  let T : Fin 4 → Fin 4 → K := fun i j ↦
    (α i ^ (l₁ + 2) * α j ^ (l₂ + 1)) * ((α j - α i) * (α i * α j - ω)) / (d i * d j)
  have hschur : symplecticSchur A l₁ l₂ = ∑ i : Fin 4, ∑ j : Fin 4, T i j := by
    have hpf : ∀ k : ℤ, -3 ≤ k → completeHomog4Z α k = completeHomog4PF α (k + 3).toNat :=
      fun _ hk ↦ completeHomog4Z_eq_partialFraction α hreg hk
    unfold symplecticSchur glSchurTwoRow
    rw [show (l₁ : ℤ) - 1 + 1 = l₁ by ring,
      show (l₂ : ℤ) - 1 - 1 = (l₂ : ℤ) - 2 by ring,
      hpf l₁ (by omega), hpf l₂ (by omega), hpf ((l₁ : ℤ) + 1) (by omega),
      hpf ((l₂ : ℤ) - 1) (by omega), hpf ((l₁ : ℤ) - 1) (by omega),
      hpf ((l₂ : ℤ) - 2) (by omega),
      show ((l₁ : ℤ) + 3).toNat = l₁ + 3 by omega,
      show ((l₂ : ℤ) + 3).toNat = l₂ + 3 by omega,
      show ((l₁ : ℤ) + 1 + 3).toNat = l₁ + 4 by omega,
      show ((l₂ : ℤ) - 1 + 3).toNat = l₂ + 2 by omega,
      show ((l₁ : ℤ) - 1 + 3).toNat = l₁ + 2 by omega,
      show ((l₂ : ℤ) - 2 + 3).toNat = l₂ + 1 by omega]
    simp only [completeHomog4PF, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change α i ^ (l₁ + 3) / d i * (α j ^ (l₂ + 3) / d j) -
        α i ^ (l₁ + 4) / d i * (α j ^ (l₂ + 2) / d j) -
        ω * (α i ^ (l₁ + 2) / d i * (α j ^ (l₂ + 2) / d j) -
          α i ^ (l₁ + 3) / d i * (α j ^ (l₂ + 1) / d j)) = T i j
    dsimp only [T]; simp only [pow_succ]; ring
  have hschur8 : symplecticSchur A l₁ l₂ =
      T 3 1 + T 3 2 + T 1 3 + T 2 3 + T 1 0 + T 2 0 + T 0 1 + T 0 2 := by
    have hp := A.spinorParam_symp_pair; rw [hschur]; simp only [Fin.sum_univ_four]
    have hz : T 0 0 = 0 ∧ T 1 1 = 0 ∧ T 2 2 = 0 ∧ T 3 3 = 0 ∧
        T 0 3 = 0 ∧ T 3 0 = 0 ∧ T 1 2 = 0 ∧ T 2 1 = 0 :=
      ⟨by simp [T], by simp [T], by simp [T], by simp [T],
       by simp [T, α, ω, hp.1], by simp [T, α, ω, hp.1, mul_comm],
       by simp [T, α, ω, hp.2], by simp [T, α, ω, hp.2, mul_comm]⟩
    rw [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2.1, hz.2.2.2.2.2.2.1,
      hz.2.2.2.2.2.2.2]; ring
  have hdnz : ∀ i : Fin 4, d i ≠ 0 := fun i ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
    sub_ne_zero.mpr (hreg i j (Finset.ne_of_mem_erase hj).symm)
  let a0 : K := (A.a0 : K); let a1 : K := (A.a1 : K); let a2 : K := (A.a2 : K)
  set u1 : K := a1 - 1; set u2 : K := a2 - 1; set u12 : K := a1 - a2; set v12 : K := a1 * a2 - 1
  have hd : d 0 = -(a0 ^ 3 * u1 * u2 * v12) ∧ d 1 = -(a0 ^ 3 * a1 * u1 * u2 * u12) ∧
      d 2 = a0 ^ 3 * a2 * u1 * u2 * u12 ∧ d 3 = a0 ^ 3 * a1 * a2 * u1 * u2 * v12 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [d]
    · rw [show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide]
      simp [α, SatakeQuadruple.spinorParam, a0, a1, a2, u1, u2, v12]; ring
    · rw [show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide]
      simp [α, SatakeQuadruple.spinorParam, a0, a1, a2, u1, u2, u12]; ring
    · rw [show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide]
      simp [α, SatakeQuadruple.spinorParam, a0, a1, a2, u1, u2, u12]; ring
    · rw [show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide]
      simp [α, SatakeQuadruple.spinorParam, a0, a1, a2, u1, u2, v12]; ring
  have hD : whittakerWeylDenom A = u1 * u2 * u12 * v12 / (a1 ^ 3 * a2 ^ 2) := by
    unfold whittakerWeylDenom; simp only [Units.val_inv_eq_inv_val]
    dsimp only [a1, a2, u1, u2, u12, v12]; field_simp [ha1, ha2]
  have hf :
      ((α 1 - α 3) * (α 3 * α 1 - ω) = -(a0 ^ 3 * a1 ^ 2 * a2 * u1 * u2)) ∧
      ((α 2 - α 3) * (α 3 * α 2 - ω) = -(a0 ^ 3 * a1 * a2 ^ 2 * u1 * u2)) ∧
      ((α 3 - α 1) * (α 1 * α 3 - ω) = a0 ^ 3 * a1 ^ 2 * a2 * u1 * u2) ∧
      ((α 3 - α 2) * (α 2 * α 3 - ω) = a0 ^ 3 * a1 * a2 ^ 2 * u1 * u2) ∧
      ((α 0 - α 1) * (α 1 * α 0 - ω) = a0 ^ 3 * a1 * u1 * u2) ∧
      ((α 0 - α 2) * (α 2 * α 0 - ω) = a0 ^ 3 * a2 * u1 * u2) ∧
      ((α 1 - α 0) * (α 0 * α 1 - ω) = -(a0 ^ 3 * a1 * u1 * u2)) ∧
      ((α 2 - α 0) * (α 0 * α 2 - ω) = -(a0 ^ 3 * a2 * u1 * u2)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp [α, ω, SatakeQuadruple.spinorParam, SatakeQuadruple.similitude, a0, a1, a2, u1, u2]
       ring)
  rcases hd with ⟨hd0, hd1, hd2, hd3⟩
  rcases hf with ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8⟩
  let lam : WhittakerCoweight := ⟨(l₁ : ℤ) + l₂, l₁, (l₁ : ℤ) + l₂⟩
  have hmatch : ∀ (i j : Fin 4) (w : WeylC2),
      ((w = .id ∧ i = 3 ∧ j = 1) ∨ (w = .s1 ∧ i = 3 ∧ j = 2) ∨
       (w = .s2 ∧ i = 1 ∧ j = 3) ∨ (w = .s1s2 ∧ i = 2 ∧ j = 3) ∨
       (w = .s2s1 ∧ i = 1 ∧ j = 0) ∨ (w = .s1s2s1 ∧ i = 2 ∧ j = 0) ∨
       (w = .s2s1s2 ∧ i = 0 ∧ j = 1) ∨ (w = .w0 ∧ i = 0 ∧ j = 2)) →
      (w.sgn : K) * A.pair (w.dotAct lam) / whittakerWeylDenom A = T i j := by
    intro i j w hcase
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · rw [show T _ _ = _ from rfl, div_eq_div_iff hden (mul_ne_zero (hdnz _) (hdnz _))]
      simp only [lam, WeylC2.sgn, WeylC2.dotAct, WeylC2.actWeight, WeylC2.rhoShift,
        SatakeQuadruple.pair, Units.val_mul, Units.val_zpow_eq_zpow_val,
        Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
      simp only [show ((l₁ : ℤ) + l₂ - l₁ : ℤ) = l₂ by ring,
        show ((l₁ : ℤ) + l₂ - (l₁ + l₂) : ℤ) = 0 by ring,
        zpow_add₀ ha0, zpow_add₀ ha1, zpow_add₀ ha2,
        zpow_neg, zpow_zero, zpow_one, zpow_natCast]
      norm_num [zpow_ofNat]
      rw [hD]; simp only [hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hd0, hd1, hd2, hd3]
      simp only [α, SatakeQuadruple.spinorParam, a0, a1, a2, pow_add, mul_pow]
      field_simp [ha0, ha1, ha2]
  rw [hschur8]; unfold whittakerWeylBialternant
  simp only [WeylC2.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, add_div]
  rw [hmatch 3 1 .id (by simp), hmatch 3 2 .s1 (by simp), hmatch 1 3 .s2 (by simp),
    hmatch 2 3 .s1s2 (by simp), hmatch 1 0 .s2s1 (by simp), hmatch 2 0 .s1s2s1 (by simp),
    hmatch 0 1 .s2s1s2 (by simp), hmatch 0 2 .w0 (by simp)]; ring

/-- Central shift scaling $\chi_{\lambda + k(1, 1, 2)}(A) = \omega^k \chi_\lambda(A)$. -/
theorem whittakerWeylBialternant_centShift {K : Type*} [Field K] (A : SatakeQuadruple K)
    (lam : WhittakerCoweight) (k : ℤ) :
    whittakerWeylBialternant A (lam.centShift k) =
      ((A.similitude ^ k : Kˣ) : K) * whittakerWeylBialternant A lam := by
  unfold whittakerWeylBialternant; rw [mul_div_assoc']; congr 1
  have hterm : ∀ w : WeylC2, (w.sgn : K) * A.pair (w.dotAct (lam.centShift k)) =
      ((A.similitude ^ k : Kˣ) : K) * ((w.sgn : K) * A.pair (w.dotAct lam)) := fun w ↦ by
    have hgoal : ∀ c1 c2 c0 d1 d2 d0 : ℤ, c0 = d0 + 2 * k → c1 = d1 + k → c2 = d2 + k →
        A.pair ⟨c1, c2, c0⟩ = ((A.similitude ^ k : Kˣ) : K) * A.pair ⟨d1, d2, d0⟩ := by
      intro c1 c2 c0 d1 d2 d0 hc0 hc1 hc2; subst hc0 hc1 hc2
      simp only [SatakeQuadruple.pair, SatakeQuadruple.similitude, Units.val_mul,
        Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, mul_zpow]
      rw [← zpow_natCast (A.a0 : K) 2, ← zpow_mul, zpow_add₀ A.a0.ne_zero,
        zpow_add₀ A.a1.ne_zero, zpow_add₀ A.a2.ne_zero]; ring
    have hp : A.pair (w.dotAct (lam.centShift k)) =
        ((A.similitude ^ k : Kˣ) : K) * A.pair (w.dotAct lam) := by
      cases w <;> apply hgoal <;> dsimp [WeylC2.dotAct, WeylC2.actWeight, WeylC2.rhoShift,
        WhittakerCoweight.centShift] <;> ring
    rw [hp]; ring
  simp only [WeylC2.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hterm]
  ring
/-- **Symplectic Weyl Character Theorem for $\mathrm{GSp}_4$**: for every regular Satake
parameter $A$ and every dominant coweight $\lambda = (a_1, a_2, c)$,
$\chi_\lambda(A) = \omega^{c - a_1}\, s^{\mathrm{Sp}_4}_{(a_1 + a_2 - c,\; a_1 - a_2)}(A)$. -/
theorem whittakerWeylBialternant_eq_symplecticSchur {K : Type*} [Field K]
    (A : SatakeQuadruple K) (hreg : A.IsRegular) {lam : WhittakerCoweight}
    (hdom : lam.IsDominant) :
    whittakerWeylBialternant A lam =
      ((A.similitude ^ (lam.c - lam.a1) : Kˣ) : K) *
        symplecticSchur A lam.partRow1 lam.partRow2 := by
  have hord := WhittakerCoweight.partRow_order_of_isDominant hdom
  set l₁ : ℕ := lam.partRow1.toNat; set l₂ : ℕ := lam.partRow2.toNat
  have hl₁ : (l₁ : ℤ) = lam.partRow1 := Int.toNat_of_nonneg (le_trans hord.1 hord.2)
  have hl₂ : (l₂ : ℤ) = lam.partRow2 := Int.toNat_of_nonneg hord.1
  let lam₀ : WhittakerCoweight := ⟨(l₁ : ℤ) + l₂, l₁, (l₁ : ℤ) + l₂⟩
  have hdecomp : lam = lam₀.centShift (lam.c - lam.a1) := by
    apply WhittakerCoweight.ext <;> dsimp [WhittakerCoweight.centShift, lam₀] <;>
      rw [hl₁] <;> (try rw [hl₂]) <;>
      dsimp [WhittakerCoweight.partRow1, WhittakerCoweight.partRow2] <;> ring
  rw [congrArg (whittakerWeylBialternant A) hdecomp, whittakerWeylBialternant_centShift,
    weylBialternant_eq_symplecticSchur_nat A hreg l₁ l₂, hl₁, hl₂]
/-- **Spinor-Slice Character Identity**: on $\lambda = (k, k, k)$ ($k \in \mathbb{N}$),
$\chi_{(k, k, k)}(A) = h_k(\vec{\alpha})$. -/
theorem whittakerWeylBialternant_eq_completeHomog4_spin {K : Type*} [Field K]
    (A : SatakeQuadruple K) (hreg : A.IsRegular) (k : ℕ) :
    whittakerWeylBialternant A (WhittakerCoweight.spinSlice k) =
      completeHomog4 A.spinorParam k := by
  have hdom := (WhittakerCoweight.spinSlice_isDominant_iff k).mpr (Int.natCast_nonneg k)
  rw [whittakerWeylBialternant_eq_symplecticSchur A hreg hdom]
  simp only [WhittakerCoweight.spinSlice, WhittakerCoweight.partRow1, WhittakerCoweight.partRow2,
    sub_self, zpow_zero, Units.val_one, one_mul, add_sub_cancel_right]
  exact symplecticSchur_row0 A k
/-- **Casselman--Shalika Spherical Whittaker Function on $\mathrm{GSp}_4$**:
$W^\circ_q(A; \lambda) = \delta_B^{1/2}(t_\lambda)\, \omega^{c - a_1}\,
s^{\mathrm{Sp}_4}_{(a_1 + a_2 - c, a_1 - a_2)}(A)$ for dominant $\lambda$, and $0$ otherwise. -/
@[expose] noncomputable def casselmanShalikaWhittaker (q : ℝ) (A : SatakeQuadruple ℂ)
    (lam : WhittakerCoweight) : ℂ :=
  if lam.IsDominant then
    (Real.rpow q (-(lam.borelModExp : ℝ) / 2) : ℂ) *
      ((A.similitude ^ (lam.c - lam.a1) : ℂˣ) : ℂ) *
      symplecticSchur A lam.partRow1 lam.partRow2
  else 0
/-- Vanishing of the spherical Whittaker function outside the dominant cone. -/
theorem casselmanShalika_eq_zero_of_not_dominant (q : ℝ) (A : SatakeQuadruple ℂ)
    {lam : WhittakerCoweight} (h : ¬ lam.IsDominant) :
    casselmanShalikaWhittaker q A lam = 0 := by simp [casselmanShalikaWhittaker, h]
/-- Normalization $W^\circ_q(A; (0, 0, 0)) = 1$ at the identity coweight. -/
theorem casselmanShalika_zero_eq_one (q : ℝ) (A : SatakeQuadruple ℂ) :
    casselmanShalikaWhittaker q A ⟨0, 0, 0⟩ = 1 := by
  have hdom : (⟨0, 0, 0⟩ : WhittakerCoweight).IsDominant := by
    simp [WhittakerCoweight.IsDominant]
  simp only [casselmanShalikaWhittaker, hdom, ↓reduceIte, WhittakerCoweight.borelModExp,
    WhittakerCoweight.partRow1, WhittakerCoweight.partRow2]
  norm_num [Real.rpow_zero]; simpa using symplecticSchur_row0 A 0
/-- **Casselman--Shalika Formula via Weyl Bialternant**: at every regular Satake parameter $A$
and every dominant coweight $\lambda$, $W^\circ_q(A; \lambda) = \delta_B^{1/2}(t_\lambda)\,
\chi_\lambda(A)$. -/
theorem casselmanShalika_eq_weylBialternant (q : ℝ) (A : SatakeQuadruple ℂ)
    (hreg : A.IsRegular) {lam : WhittakerCoweight} (hdom : lam.IsDominant) :
    casselmanShalikaWhittaker q A lam =
      (Real.rpow q (-(lam.borelModExp : ℝ) / 2) : ℂ) * whittakerWeylBialternant A lam := by
  simp only [casselmanShalikaWhittaker, hdom, ↓reduceIte]
  rw [whittakerWeylBialternant_eq_symplecticSchur A hreg hdom, mul_assoc]
/-- **Spinor-Slice Evaluation**: at $\lambda = (k, k, k)$ ($k \in \mathbb{N}$),
$W^\circ_q(A; k, k, k) = q^{-3k/2}\, h_k(\vec{\alpha})$. -/
theorem casselmanShalika_spin_slice (q : ℝ) (A : SatakeQuadruple ℂ) (k : ℕ) :
    casselmanShalikaWhittaker q A (WhittakerCoweight.spinSlice k) =
      (Real.rpow q (-(3 * (k : ℝ)) / 2) : ℂ) * completeHomog4 A.spinorParam k := by
  have hdom := (WhittakerCoweight.spinSlice_isDominant_iff k).mpr (Int.natCast_nonneg k)
  unfold casselmanShalikaWhittaker
  simp only [hdom, ↓reduceIte, WhittakerCoweight.borelModExp_spinSlice]
  simp only [WhittakerCoweight.spinSlice, WhittakerCoweight.partRow1, WhittakerCoweight.partRow2,
    sub_self, zpow_zero, Units.val_one, mul_one, add_sub_cancel_right]
  rw [show ((3 * (k : ℤ) : ℤ) : ℝ) = 3 * (k : ℝ) by push_cast; ring, symplecticSchur_row0]
/-- Central-character equivariance $W^\circ_q(A; \lambda + k(1, 1, 2)) =
\omega^k W^\circ_q(A; \lambda)$. -/
theorem casselmanShalika_central_shift (q : ℝ) (A : SatakeQuadruple ℂ)
    (lam : WhittakerCoweight) (k : ℤ) :
    casselmanShalikaWhittaker q A (lam.centShift k) =
      ((A.similitude ^ k : ℂˣ) : ℂ) * casselmanShalikaWhittaker q A lam := by
  by_cases hdom : lam.IsDominant
  · have hdom' : (lam.centShift k).IsDominant := (lam.centShift_preserves k).mpr hdom
    simp only [casselmanShalikaWhittaker, hdom, hdom', ↓reduceIte,
      WhittakerCoweight.borelModExp_centShift]
    simp only [WhittakerCoweight.partRow1, WhittakerCoweight.partRow2, WhittakerCoweight.centShift]
    rw [show lam.a1 + k + (lam.a2 + k) - (lam.c + 2 * k) = lam.a1 + lam.a2 - lam.c by ring,
      show lam.a1 + k - (lam.a2 + k) = lam.a1 - lam.a2 by ring,
      show lam.c + 2 * k - (lam.a1 + k) = k + (lam.c - lam.a1) by ring, zpow_add, Units.val_mul]
    ring
  · have hdom' : ¬ (lam.centShift k).IsDominant := by rwa [lam.centShift_preserves]
    simp [casselmanShalikaWhittaker, hdom, hdom']
/-- $W(C_2)$-invariance of the Casselman--Shalika Whittaker function under $s_1$ and $s_2$. -/
theorem casselmanShalika_weyl_invariant (q : ℝ) (A : SatakeQuadruple ℂ)
    (lam : WhittakerCoweight) :
    casselmanShalikaWhittaker q A.reflS1 lam = casselmanShalikaWhittaker q A lam ∧
      casselmanShalikaWhittaker q A.reflS2 lam = casselmanShalikaWhittaker q A lam := by
  have hs := symplecticSchur_reflS1_reflS2 A lam.partRow1 lam.partRow2
  exact ⟨by simp only [casselmanShalikaWhittaker, A.similitude_reflS1_reflS2.1, hs.1],
    by simp only [casselmanShalikaWhittaker, A.similitude_reflS1_reflS2.2, hs.2]⟩
end CasselmanShalika

/-! ### 6. Ground Realizations and Sharpness Checks -/

section GroundRealizations
/-- Ground check: the fundamental spinor coweight $(1, 1, 1)$ has Casselman--Shalika value
$q^{-3/2} (\alpha_0 + \alpha_0 \alpha_1 + \alpha_0 \alpha_2 + \alpha_0 \alpha_1 \alpha_2)$. -/
theorem casselmanShalika_spinor_fundamental (q : ℝ) (A : SatakeQuadruple ℂ) :
    casselmanShalikaWhittaker q A (WhittakerCoweight.spinSlice 1) =
      (Real.rpow q (-(3 : ℝ) / 2) : ℂ) * A.elemSym1 := by
  have h := casselmanShalika_spin_slice q A 1
  simp only [Nat.cast_one, mul_one, completeHomog4_one] at h; exact h
/-- Sharpness check: at the non-dominant coweight $(-1, -1, -1)$, the Casselman--Shalika
Whittaker function vanishes identically. -/
theorem casselmanShalika_neg_slice_vanishes (q : ℝ) (A : SatakeQuadruple ℂ) :
    casselmanShalikaWhittaker q A (WhittakerCoweight.spinSlice (-1)) = 0 :=
  casselmanShalika_eq_zero_of_not_dominant q A (by
    rw [WhittakerCoweight.spinSlice_isDominant_iff]; omega)
/-- Ground check over $\mathbb{Q}$: the regular rational Satake parameter $(1, 2, 3)$ has
spinor eigenvalues $(1, 2, 3, 6)$, similitude $6$, and Weyl bialternant trace $12$ on $(1, 1, 1)$.
-/
theorem whittaker_ground_rational_satake_spinor :
    let A : SatakeQuadruple ℚ := ⟨1, Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)⟩
    whittakerWeylBialternant A (WhittakerCoweight.spinSlice 1) = 12 := by
  intro A
  have hreg : A.IsRegular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [A, SatakeQuadruple.spinorParam] at hij ⊢ <;> norm_num
  have h := whittakerWeylBialternant_eq_completeHomog4_spin A hreg 1
  simp only [Nat.cast_one, completeHomog4_one] at h
  rw [h]; norm_num [A, SatakeQuadruple.spinorParam]
end GroundRealizations

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
