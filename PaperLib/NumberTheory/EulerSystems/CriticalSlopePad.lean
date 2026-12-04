/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.PollackModsymCtl
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Critical-Slope $p$-adic $L$-Functions, Differential Twists, and Crystalline Regulators

Algebraic and $p$-adic Hodge-theoretic foundations of critical-slope $p$-adic $L$-functions for
eigenforms of weight $k = m + 2 \ge 2$ at a prime $p$, following Pollack–Stevens (*J. Lond. Math.
Soc.* (2) **87**, 2013), Loeffler–Zerbes (*J. Reine Angew. Math.* **679**, 2013), and Kato
(*Astérisque* **295**, 2004, Section 16): falling-factorial twists and fundamental exact sequences,
non-$\theta$-critical generalized eigenspace splittings, Coleman eigencurve jets, and crystalline
$\mathbf{D}_{\mathrm{cris}}$ regulator projections with ground evaluations and counterexamples.
-/

@[expose] public section

namespace PaperLib.NumberTheory.EulerSystems.CriticalSlopePad

noncomputable section

/-! ### Part 1: Pollack–Stevens Falling-Factorial Twist and Fundamental Exact Sequence -/

/-- Classical Pollack–Stevens weight-$m$ specialization to polynomial moments $0 \le j \le m$. -/
def rhoWeight (R : Type*) [CommSemiring R] (m : ℕ) : (ℕ → R) →ₗ[R] (Fin (m + 1) → R) :=
  { toFun := fun Φ i => Φ i.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
private theorem rhoWeight_apply {R : Type*} [CommSemiring R] (m : ℕ) (Φ : ℕ → R)
    (i : Fin (m + 1)) : rhoWeight R m Φ i = Φ i.val := rfl
/-- Canonical section extending polynomial moments $v \in \mathrm{Fin}(m + 1) \to R$ by zero. -/
def polyMomentLift (R : Type*) [CommSemiring R] (m : ℕ) : (Fin (m + 1) → R) →ₗ[R] (ℕ → R) where
  toFun v j := if h : j < m + 1 then v ⟨j, h⟩ else 0
  map_add' v₁ v₂ := funext fun j => if h : j < m + 1 then
    (dite_eq_left_of_eq_true (eq_true h)).trans
      (congrArg₂ (· + ·) (dite_eq_left_of_eq_true (eq_true h) :
          (if h : j < m + 1 then v₁ ⟨j, h⟩ else 0) = v₁ ⟨j, h⟩).symm
        (dite_eq_left_of_eq_true (eq_true h) :
          (if h : j < m + 1 then v₂ ⟨j, h⟩ else 0) = v₂ ⟨j, h⟩).symm) else
    (dite_eq_right_of_eq_false (eq_false h)).trans ((add_zero (0 : R)).symm.trans
      (congrArg₂ (· + ·) (dite_eq_right_of_eq_false (eq_false h) :
          (if h : j < m + 1 then v₁ ⟨j, h⟩ else 0) = 0).symm
        (dite_eq_right_of_eq_false (eq_false h) :
          (if h : j < m + 1 then v₂ ⟨j, h⟩ else 0) = 0).symm))
  map_smul' c v := funext fun j => if h : j < m + 1 then
    (dite_eq_left_of_eq_true (eq_true h)).trans
      (congrArg (c * ·) (dite_eq_left_of_eq_true (eq_true h) :
        (if h : j < m + 1 then v ⟨j, h⟩ else 0) = v ⟨j, h⟩).symm) else
    (dite_eq_right_of_eq_false (eq_false h)).trans ((mul_zero c).symm.trans
      (congrArg (c * ·) (dite_eq_right_of_eq_false (eq_false h) :
        (if h : j < m + 1 then v ⟨j, h⟩ else 0) = 0).symm))
private theorem polyMomentLift_lt {R : Type*} [CommSemiring R] (m : ℕ) (v : Fin (m + 1) → R)
    {j : ℕ} (hj : j < m + 1) : polyMomentLift R m v j = v ⟨j, hj⟩ :=
  dite_eq_left_of_eq_true (eq_true hj)
private theorem polyMomentLift_ge {R : Type*} [CommSemiring R] (m : ℕ) (v : Fin (m + 1) → R)
    {j : ℕ} (hj : m + 1 ≤ j) : polyMomentLift R m v j = 0 :=
  dite_eq_right_of_eq_false (eq_false (Nat.not_lt.mpr hj))
/-- Pointwise right-inverse identity $\rho_m(\mathrm{polyMomentLift}(v)) = v$. -/
@[scoped simp] theorem rhoWeight_polyMomentLift {R : Type*} [CommSemiring R] (m : ℕ)
    (v : Fin (m + 1) → R) : rhoWeight R m (polyMomentLift R m v) = v :=
  funext fun i => polyMomentLift_lt m v i.isLt
/-- Surjectivity of `rhoWeight` over any commutative semiring. -/
theorem rhoWeight_surjective (R : Type*) [CommSemiring R] (m : ℕ) :
    Function.Surjective (rhoWeight R m) :=
  fun v => ⟨polyMomentLift R m v, rhoWeight_polyMomentLift m v⟩
private theorem mem_ker_rhoWeight_iff {R : Type*} [CommSemiring R] {m : ℕ} (Φ : ℕ → R) :
    Φ ∈ LinearMap.ker (rhoWeight R m) ↔ ∀ j : ℕ, j < m + 1 → Φ j = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun hΦ j hj => congr_fun hΦ ⟨j, hj⟩, fun hΦ => funext fun i => hΦ i.val i.isLt⟩
/-- Unshifted falling-factorial multiplier sending $\Phi(j)$ to $(j)_{m+1} \cdot \Phi(j)$. -/
def unshiftedThetaDiag (R : Type*) [CommSemiring R] (m : ℕ) : (ℕ → R) →ₗ[R] (ℕ → R) where
  toFun Φ j := (Nat.descFactorial j (m + 1) : R) * Φ j
  map_add' Φ₁ Φ₂ := funext fun j => mul_add (Nat.descFactorial j (m + 1) : R) (Φ₁ j) (Φ₂ j)
  map_smul' c Φ := funext fun j => mul_left_comm (Nat.descFactorial j (m + 1) : R) c (Φ j)
private theorem descPochhammer_eval_nat {R : Type*} [CommRing R] (n j : ℕ) :
    (descPochhammer R n).eval (j : R) = (Nat.descFactorial j n : R) := by
  induction n with
  | zero => simp [descPochhammer_zero, Nat.descFactorial_zero]
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, ih, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_natCast]
    by_cases hkj : k ≤ j
    · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hkj]
      ring
    · have hlt := Nat.lt_of_not_ge hkj
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt,
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_lt hlt)]
      simp
/-- Pollack–Stevens $(m + 1)$-fold differential twist $\Theta_{m+1}$ on moment sequences. -/
def thetaTwist (R : Type*) [CommSemiring R] (m : ℕ) : (ℕ → R) →ₗ[R] (ℕ → R) where
  toFun Ψ j := if m + 1 ≤ j then (Nat.descFactorial j (m + 1) : R) * Ψ (j - (m + 1)) else 0
  map_add' _ _ := funext fun j => if h : m + 1 ≤ j then
    (ite_eq_left_of_eq_true _ _ (eq_true h)).trans
      ((mul_add (Nat.descFactorial j (m + 1) : R) _ _).trans
        (congrArg₂ (· + ·) (ite_eq_left_of_eq_true _ _ (eq_true h)).symm
          (ite_eq_left_of_eq_true _ _ (eq_true h)).symm)) else
    (ite_eq_right_of_eq_false _ _ (eq_false h)).trans ((add_zero (0 : R)).symm.trans
      (congrArg₂ (· + ·) (ite_eq_right_of_eq_false _ _ (eq_false h)).symm
        (ite_eq_right_of_eq_false _ _ (eq_false h)).symm))
  map_smul' c _ := funext fun j => if h : m + 1 ≤ j then
    (ite_eq_left_of_eq_true _ _ (eq_true h)).trans
      ((mul_left_comm (Nat.descFactorial j (m + 1) : R) c _).trans
        (congrArg (c * ·) (ite_eq_left_of_eq_true _ _ (eq_true h)).symm)) else
    (ite_eq_right_of_eq_false _ _ (eq_false h)).trans ((mul_zero c).symm.trans
      (congrArg (c * ·) (ite_eq_right_of_eq_false _ _ (eq_false h)).symm))
private theorem thetaTwist_of_lt {R : Type*} [CommSemiring R] (m : ℕ) (Ψ : ℕ → R) {j : ℕ}
    (hj : j < m + 1) : thetaTwist R m Ψ j = 0 :=
  ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_le.mpr hj))
private theorem thetaTwist_add {R : Type*} [CommSemiring R] (m : ℕ) (Ψ : ℕ → R) (n : ℕ) :
    thetaTwist R m Ψ (n + (m + 1)) = (Nat.descFactorial (n + (m + 1)) (m + 1) : R) * Ψ n := by
  change (if m + 1 ≤ n + (m + 1) then
      (Nat.descFactorial (n + (m + 1)) (m + 1) : R) * Ψ (n + (m + 1) - (m + 1)) else 0) = _
  rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.le_add_left (m + 1) n)),
    Nat.add_sub_cancel n (m + 1)]
/-- Pochhammer polynomial representation of `thetaTwist` at $n + (m + 1)$. -/
theorem thetaTwist_add_eq_descPochhammer {R : Type*} [CommRing R] (m : ℕ) (Ψ : ℕ → R) (n : ℕ) :
    thetaTwist R m Ψ (n + (m + 1)) =
      (descPochhammer R (m + 1)).eval ((n + (m + 1) : ℕ) : R) * Ψ n := by
  rw [thetaTwist_add, descPochhammer_eval_nat]
private theorem factorial_mul_theta_scalar (m n : ℕ) :
    n.factorial * Nat.descFactorial (n + (m + 1)) (m + 1) = (n + (m + 1)).factorial := by
  have hd := Nat.factorial_mul_descFactorial (Nat.le_add_left (m + 1) n)
  rwa [Nat.add_sub_cancel n (m + 1)] at hd
/-- Pointwise vanishing $\rho_m(\Theta_{m+1}(\Psi)) = 0$. -/
@[scoped simp] theorem rhoWeight_thetaTwist {R : Type*} [CommSemiring R] (m : ℕ) (Ψ : ℕ → R) :
    rhoWeight R m (thetaTwist R m Ψ) = 0 := funext fun i => thetaTwist_of_lt m Ψ i.isLt
private theorem range_thetaTwist_le_ker_rhoWeight (R : Type*) [CommSemiring R] (m : ℕ) :
    LinearMap.range (thetaTwist R m) ≤ LinearMap.ker (rhoWeight R m) := by
  rintro Φ ⟨Ψ, rfl⟩
  exact rhoWeight_thetaTwist m Ψ
private theorem descFactorial_shift_cast_ne_zero (K : Type*) [Field K] [CharZero K] (m n : ℕ) :
    (Nat.descFactorial (n + (m + 1)) (m + 1) : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (Nat.le_add_left (m + 1) n)))
/-- Injectivity of `thetaTwist` over any characteristic-zero field. -/
theorem thetaTwist_injective (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    Function.Injective (thetaTwist K m) := fun Ψ₁ Ψ₂ hEq => funext fun n => by
  have hn := congr_fun hEq (n + (m + 1))
  rw [thetaTwist_add, thetaTwist_add] at hn
  exact mul_left_cancel₀ (descFactorial_shift_cast_ne_zero K m n) hn
/-- Boundary Mellin-division operator extracting $\Phi(n + m + 1) / (n + m + 1)_{m+1}$. -/
def thetaQuotient (K : Type*) [Field K] (m : ℕ) : (ℕ → K) →ₗ[K] (ℕ → K) where
  toFun Φ n := Φ (n + (m + 1)) / (Nat.descFactorial (n + (m + 1)) (m + 1) : K)
  map_add' Φ₁ Φ₂ := funext fun n => add_div (Φ₁ (n + (m + 1))) (Φ₂ (n + (m + 1))) _
  map_smul' c Φ := funext fun n => mul_div_assoc c (Φ (n + (m + 1))) _
/-- Pointwise left-inverse identity `thetaQuotient K m (thetaTwist K m Ψ) = Ψ`. -/
@[scoped simp] theorem thetaQuotient_thetaTwist {K : Type*} [Field K] [CharZero K] (m : ℕ)
    (Ψ : ℕ → K) : thetaQuotient K m (thetaTwist K m Ψ) = Ψ := funext fun n => by
  change thetaTwist K m Ψ (n + (m + 1)) / (Nat.descFactorial (n + (m + 1)) (m + 1) : K) = Ψ n
  rw [thetaTwist_add]
  exact mul_div_cancel_left₀ _ (descFactorial_shift_cast_ne_zero K m n)
/-- Right-inverse identity `thetaTwist K m (thetaQuotient K m Φ) = Φ` on `ker(rhoWeight K m)`. -/
theorem thetaTwist_thetaQuotient_of_mem_ker {K : Type*} [Field K] [CharZero K] {m : ℕ}
    {Φ : ℕ → K} (hΦ : Φ ∈ LinearMap.ker (rhoWeight K m)) :
    thetaTwist K m (thetaQuotient K m Φ) = Φ := funext fun j => by
  by_cases hj : m + 1 ≤ j
  · rw [← Nat.sub_add_cancel hj, thetaTwist_add]
    exact mul_div_cancel₀ _ (descFactorial_shift_cast_ne_zero K m (j - (m + 1)))
  · have hlt := Nat.lt_of_not_ge hj
    rw [thetaTwist_of_lt m _ hlt]
    exact ((mem_ker_rhoWeight_iff Φ).mp hΦ j hlt).symm
/-- Exactness $\mathrm{range}(\Theta_{m+1}) = \ker(\rho_m)$ over a characteristic-zero field. -/
theorem range_thetaTwist_eq_ker_rhoWeight (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    LinearMap.range (thetaTwist K m) = LinearMap.ker (rhoWeight K m) :=
  le_antisymm (range_thetaTwist_le_ker_rhoWeight K m) fun Φ hΦ =>
    ⟨thetaQuotient K m Φ, thetaTwist_thetaQuotient_of_mem_ker hΦ⟩
/-- Complete Pollack–Stevens fundamental short exact sequence over a characteristic-zero field. -/
theorem pollack_stevens_fundamental_exact (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    Function.Injective (thetaTwist K m) ∧
      LinearMap.range (thetaTwist K m) = LinearMap.ker (rhoWeight K m) ∧
      Function.Surjective (rhoWeight K m) :=
  ⟨thetaTwist_injective K m, range_thetaTwist_eq_ker_rhoWeight K m, rhoWeight_surjective K m⟩
/-- Linear isomorphism identifying $\ker(\rho_m)$ with the negative-weight boundary module. -/
def kerRhoEquivBoundary (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    ↥(LinearMap.ker (rhoWeight K m)) ≃ₗ[K] (ℕ → K) where
  toFun Φ := thetaQuotient K m Φ.val
  map_add' Φ₁ Φ₂ := map_add (thetaQuotient K m) Φ₁.val Φ₂.val
  map_smul' c Φ := map_smul (thetaQuotient K m) c Φ.val
  invFun Ψ := ⟨thetaTwist K m Ψ, range_thetaTwist_eq_ker_rhoWeight K m ▸ ⟨Ψ, rfl⟩⟩
  left_inv Φ := Subtype.ext (thetaTwist_thetaQuotient_of_mem_ker Φ.property)
  right_inv Ψ := thetaQuotient_thetaTwist m Ψ
/-- Forward evaluation of `kerRhoEquivBoundary`. -/
@[scoped simp] theorem kerRhoEquivBoundary_apply {K : Type*} [Field K] [CharZero K] (m : ℕ)
    (Φ : ↥(LinearMap.ker (rhoWeight K m))) :
    kerRhoEquivBoundary K m Φ = thetaQuotient K m Φ.val := rfl

/-! ### Part 2: Diagonal and Binomial Mahler $U_p$-Operators and $\Theta_{m+1}$-Intertwining -/

/-- Diagonal $p$-adic dilation moment operator scaling the $j$-th moment by $c \cdot p^j$. -/
def dilationMomentOp (R : Type*) [CommRing R] (p : ℕ) (c : R) : (ℕ → R) →ₗ[R] (ℕ → R) where
  toFun Φ j := c * (p : R) ^ j * Φ j
  map_add' Φ₁ Φ₂ := funext fun j => mul_add (c * (p : R) ^ j) (Φ₁ j) (Φ₂ j)
  map_smul' r Φ := funext fun j => mul_left_comm (c * (p : R) ^ j) r (Φ j)
private theorem dilationMomentOp_apply {R : Type*} [CommRing R] (p : ℕ) (c : R) (Φ : ℕ → R)
    (j : ℕ) : dilationMomentOp R p c Φ j = c * (p : R) ^ j * Φ j := rfl
/-- Classical finite-dimensional truncation of `dilationMomentOp` on $\mathrm{Fin}(m + 1) \to R$. -/
def dilationClassicalOp (R : Type*) [CommRing R] (m p : ℕ) (c : R) :
    (Fin (m + 1) → R) →ₗ[R] (Fin (m + 1) → R) :=
  (rhoWeight R m).comp ((dilationMomentOp R p c).comp (polyMomentLift R m))
private theorem dilationClassicalOp_apply {R : Type*} [CommRing R] (m p : ℕ) (c : R)
    (v : Fin (m + 1) → R) (i : Fin (m + 1)) :
    dilationClassicalOp R m p c v i = c * (p : R) ^ i.val * v i := by
  change c * (p : R) ^ i.val * polyMomentLift R m v i.val = c * (p : R) ^ i.val * v i
  rw [polyMomentLift_lt m v i.isLt]
/-- Classical specialization intertwines `dilationMomentOp` with `dilationClassicalOp`. -/
theorem rhoWeight_comp_dilationMomentOp (R : Type*) [CommRing R] (m p : ℕ) (c : R) :
    (rhoWeight R m).comp (dilationMomentOp R p c) =
      (dilationClassicalOp R m p c).comp (rhoWeight R m) :=
  LinearMap.ext fun Φ => funext fun i => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, dilationClassicalOp_apply, rhoWeight_apply,
      dilationMomentOp_apply, rhoWeight_apply]
private theorem dilationMomentOp_comp_thetaTwist (R : Type*) [CommRing R] (m p : ℕ) (c : R) :
    (dilationMomentOp R p c).comp (thetaTwist R m) =
      ((p : R) ^ (m + 1)) • ((thetaTwist R m).comp (dilationMomentOp R p c)) := by
  refine LinearMap.ext fun Ψ => funext fun j => ?_
  by_cases hj : m + 1 ≤ j
  · rw [← Nat.sub_add_cancel hj]
    change dilationMomentOp R p c (thetaTwist R m Ψ) (j - (m + 1) + (m + 1)) =
      (p : R) ^ (m + 1) * thetaTwist R m (dilationMomentOp R p c Ψ) (j - (m + 1) + (m + 1))
    rw [dilationMomentOp_apply, thetaTwist_add, thetaTwist_add, dilationMomentOp_apply, pow_add]
    ring
  · have hlt := Nat.lt_of_not_ge hj
    change dilationMomentOp R p c (thetaTwist R m Ψ) j =
      (p : R) ^ (m + 1) * thetaTwist R m (dilationMomentOp R p c Ψ) j
    rw [dilationMomentOp_apply, thetaTwist_of_lt m _ hlt, thetaTwist_of_lt m _ hlt]
    ring
private theorem binom_descFactorial_shift (j m r : ℕ) (h : r + (m + 1) ≤ j) :
    j.choose (r + (m + 1)) * (r + (m + 1)).descFactorial (m + 1) =
      j.descFactorial (m + 1) * (j - (m + 1)).choose r := by
  have h2 := Nat.le_trans (Nat.le_add_left (m + 1) r) h
  have h3 := Nat.le_sub_of_add_le h
  apply Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (j - (m + 1) - r)))
  have hc := Nat.choose_mul_factorial_mul_factorial h
  rw [(by omega : j - (r + (m + 1)) = j - (m + 1) - r)] at hc
  calc j.choose (r + (m + 1)) * (r + (m + 1)).descFactorial (m + 1) *
        (r.factorial * (j - (m + 1) - r).factorial)
      = j.choose (r + (m + 1)) * (r.factorial * (r + (m + 1)).descFactorial (m + 1)) *
          (j - (m + 1) - r).factorial := by ring
    _ = ((j - (m + 1)).choose r * r.factorial * (j - (m + 1) - r).factorial) *
          j.descFactorial (m + 1) := by
          rw [factorial_mul_theta_scalar m r, hc, Nat.choose_mul_factorial_mul_factorial h3,
            Nat.factorial_mul_descFactorial h2]
    _ = j.descFactorial (m + 1) * (j - (m + 1)).choose r *
          (r.factorial * (j - (m + 1) - r).factorial) := by ring
/-- Full upper-triangular binomial Pollack–Stevens $U_p$ operator on formal moment sequences. -/
def mahlerUpOver (R : Type*) [CommRing R] (p : ℕ) (w : Fin p → R) : (ℕ → R) →ₗ[R] (ℕ → R) where
  toFun Φ j := ∑ a : Fin p, w a * ∑ i ∈ Finset.range (j + 1),
    (j.choose i : R) * (a.val : R) ^ (j - i) * (p : R) ^ i * Φ i
  map_add' Φ₁ Φ₂ := funext fun j => (Finset.sum_congr rfl fun a _ =>
    (congr_arg (w a * ·) ((Finset.sum_congr rfl fun i _ =>
      mul_add ((j.choose i : R) * (a.val : R) ^ (j - i) * (p : R) ^ i) (Φ₁ i) (Φ₂ i)).trans
        Finset.sum_add_distrib)).trans (mul_add (w a) _ _)).trans Finset.sum_add_distrib
  map_smul' c Φ := funext fun j => (Finset.sum_congr rfl fun a _ =>
    (congr_arg (w a * ·) ((Finset.sum_congr rfl fun i _ =>
      mul_left_comm ((j.choose i : R) * (a.val : R) ^ (j - i) * (p : R) ^ i) c (Φ i)).trans
        (Finset.mul_sum _ _ c).symm)).trans (mul_left_comm (w a) c _)).trans
          (Finset.mul_sum _ _ c).symm
private theorem mahlerUpOver_apply {R : Type*} [CommRing R] (p : ℕ) (w : Fin p → R) (Φ : ℕ → R)
    (j : ℕ) : mahlerUpOver R p w Φ j = ∑ a : Fin p, w a * ∑ i ∈ Finset.range (j + 1),
      (j.choose i : R) * (a.val : R) ^ (j - i) * (p : R) ^ i * Φ i := rfl
/-- Classical finite-dimensional weight-$m$ truncation of `mahlerUpOver`. -/
def mahlerUpClassical (R : Type*) [CommRing R] (m p : ℕ) (w : Fin p → R) :
    (Fin (m + 1) → R) →ₗ[R] (Fin (m + 1) → R) :=
  (rhoWeight R m).comp ((mahlerUpOver R p w).comp (polyMomentLift R m))
/-- Classical specialization intertwines `mahlerUpOver` with `mahlerUpClassical`. -/
theorem rhoWeight_comp_mahlerUpOver (R : Type*) [CommRing R] (m p : ℕ) (w : Fin p → R) :
    (rhoWeight R m).comp (mahlerUpOver R p w) =
      (mahlerUpClassical R m p w).comp (rhoWeight R m) := by
  refine LinearMap.ext fun Φ => funext fun idx => ?_
  simp only [mahlerUpClassical, LinearMap.comp_apply, rhoWeight_apply, mahlerUpOver_apply]
  refine Finset.sum_congr rfl fun a _ => congr_arg (w a * ·) (Finset.sum_congr rfl fun i hi => ?_)
  rw [polyMomentLift_lt m (rhoWeight R m Φ)
    (Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) idx.isLt), rhoWeight_apply]
/-- Full upper-triangular Pollack–Stevens intertwining law
$U_{p,w} \circ \Theta_{m+1} = p^{m+1} \cdot (\Theta_{m+1} \circ U_{p,w})$. -/
theorem mahlerUpOver_comp_thetaTwist (R : Type*) [CommRing R] (m p : ℕ) (w : Fin p → R) :
    (mahlerUpOver R p w).comp (thetaTwist R m) =
      ((p : R) ^ (m + 1)) • ((thetaTwist R m).comp (mahlerUpOver R p w)) := by
  refine LinearMap.ext fun Ψ => funext fun j => ?_
  change mahlerUpOver R p w (thetaTwist R m Ψ) j =
    (p : R) ^ (m + 1) * thetaTwist R m (mahlerUpOver R p w Ψ) j
  by_cases hj : m + 1 ≤ j
  · set q := j - (m + 1)
    rw [← Nat.sub_add_cancel hj, thetaTwist_add, mahlerUpOver_apply, mahlerUpOver_apply,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(by omega : q + (m + 1) + 1 = (m + 1) + (q + 1)), Finset.sum_range_add]
    have hzero : (∑ x ∈ Finset.range (m + 1), ((q + (m + 1)).choose x : R) *
        (a.val : R) ^ (q + (m + 1) - x) * (p : R) ^ x * thetaTwist R m Ψ x) = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [thetaTwist_of_lt m Ψ (Finset.mem_range.mp hx), mul_zero]
    rw [hzero, zero_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Nat.add_comm (m + 1) r, thetaTwist_add]
    have hbin := binom_descFactorial_shift (q + (m + 1)) m r
      (Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) (m + 1))
    rw [Nat.add_sub_cancel q (m + 1)] at hbin
    have hbin_cast : (((q + (m + 1)).choose (r + (m + 1)) : R) *
        (Nat.descFactorial (r + (m + 1)) (m + 1) : R)) =
        (Nat.descFactorial (q + (m + 1)) (m + 1) : R) * (q.choose r : R) := by
      simpa only [Nat.cast_mul] using congr_arg (Nat.cast : ℕ → R) hbin
    rw [(by omega : q + (m + 1) - (r + (m + 1)) = q - r), pow_add]
    calc w a * (((q + (m + 1)).choose (r + (m + 1)) : R) * (a.val : R) ^ (q - r) *
            ((p : R) ^ r * (p : R) ^ (m + 1)) *
            ((Nat.descFactorial (r + (m + 1)) (m + 1) : R) * Ψ r))
        = w a * ((((q + (m + 1)).choose (r + (m + 1)) : R) *
            (Nat.descFactorial (r + (m + 1)) (m + 1) : R)) *
            (a.val : R) ^ (q - r) * (p : R) ^ r * (p : R) ^ (m + 1) * Ψ r) := by ring
      _ = (p : R) ^ (m + 1) * ((Nat.descFactorial (q + (m + 1)) (m + 1) : R) *
            (w a * ((q.choose r : R) * (a.val : R) ^ (q - r) * (p : R) ^ r * Ψ r))) := by
            rw [hbin_cast]
            ring
  · have hlt := Nat.lt_of_not_ge hj
    rw [thetaTwist_of_lt m _ hlt, mul_zero, mahlerUpOver_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hinner : (∑ i ∈ Finset.range (j + 1),
        (j.choose i : R) * (a.val : R) ^ (j - i) * (p : R) ^ i * thetaTwist R m Ψ i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [thetaTwist_of_lt m Ψ
          (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hlt), mul_zero]
    rw [hinner, mul_zero]

/-! ### Part 3: Hecke Moment Operators, Non-$\theta$-Criticality, and Pollack–Stevens Splitting -/

/-- A weight-$m$ Hecke moment operator triple on overconvergent, classical, and boundary moments. -/
structure HeckeMomentOperator (R : Type*) [CommRing R] (m : ℕ) where
  /-- Overconvergent $U_p$-operator on formal distribution moments. -/
  upOver : (ℕ → R) →ₗ[R] (ℕ → R)
  /-- Classical weight-$m$ $U_p$-operator on polynomial moments $0 \le j \le m$. -/
  upClassical : (Fin (m + 1) → R) →ₗ[R] (Fin (m + 1) → R)
  /-- Dual negative-weight $U_p$-operator on boundary moments. -/
  upBoundary : (ℕ → R) →ₗ[R] (ℕ → R)
  /-- Base prime scalar $p \in R$ governing the $p^{m+1}$ critical-slope shift. -/
  primeScalar : R
/-- Compatibility of a `HeckeMomentOperator` with the Pollack–Stevens exact sequence. -/
def IsThetaCompatible {R : Type*} [CommRing R] {m : ℕ} (H : HeckeMomentOperator R m) : Prop :=
  (rhoWeight R m).comp H.upOver = H.upClassical.comp (rhoWeight R m) ∧
    H.upOver.comp (thetaTwist R m) =
      (H.primeScalar ^ (m + 1)) • ((thetaTwist R m).comp H.upBoundary)
/-- Canonical `HeckeMomentOperator` built from `mahlerUpOver` and `mahlerUpClassical`. -/
def mahlerHeckeOperator (R : Type*) [CommRing R] (m p : ℕ) (w : Fin p → R) :
    HeckeMomentOperator R m :=
  ⟨mahlerUpOver R p w, mahlerUpClassical R m p w, mahlerUpOver R p w, (p : R)⟩
/-- Every `mahlerHeckeOperator` satisfies `IsThetaCompatible`. -/
theorem isThetaCompatible_mahlerHeckeOperator (R : Type*) [CommRing R] (m p : ℕ)
    (w : Fin p → R) : IsThetaCompatible (mahlerHeckeOperator R m p w) :=
  ⟨rhoWeight_comp_mahlerUpOver R m p w, mahlerUpOver_comp_thetaTwist R m p w⟩
/-- Canonical diagonal `HeckeMomentOperator` built from `dilationMomentOp`. -/
def diagHeckeOperator (R : Type*) [CommRing R] (m p : ℕ) (c : R) : HeckeMomentOperator R m :=
  ⟨dilationMomentOp R p c, dilationClassicalOp R m p c, dilationMomentOp R p c, (p : R)⟩
/-- Every `diagHeckeOperator` satisfies `IsThetaCompatible`. -/
theorem isThetaCompatible_diagHeckeOperator (R : Type*) [CommRing R] (m p : ℕ) (c : R) :
    IsThetaCompatible (diagHeckeOperator R m p c) :=
  ⟨rhoWeight_comp_dilationMomentOp R m p c, dilationMomentOp_comp_thetaTwist R m p c⟩
/-- Spectral defect endomorphism $x \mapsto u(x) - \beta \cdot x$. -/
def eigenDefectOp {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : M →ₗ[R] M) (β : R) : M →ₗ[R] M where
  toFun x := u x - β • x
  map_add' x y := (congrArg₂ (· - ·) (map_add u x y) (smul_add β x y)).trans
    (sub_add_sub_comm (u x) (β • x) (u y) (β • y)).symm
  map_smul' c x := (congrArg₂ (· - ·) (map_smul u c x) (smul_comm c β x).symm).trans
    (smul_sub c (u x) (β • x)).symm
private theorem eigenDefectOp_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : M →ₗ[R] M) (β : R) (x : M) : eigenDefectOp u β x = u x - β • x := rfl
/-- Iterated spectral defect endomorphism $(u - \beta)^r$ defined by $r$-fold composition. -/
def iterEigenDefect {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : M →ₗ[R] M) (β : R) : ℕ → (M →ₗ[R] M)
  | 0 => LinearMap.id
  | r + 1 => (iterEigenDefect u β r).comp (eigenDefectOp u β)
/-- At exponent $r = 1$, `iterEigenDefect` equals `eigenDefectOp`. -/
@[scoped simp] theorem iterEigenDefect_one {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (u : M →ₗ[R] M) (β : R) : iterEigenDefect u β 1 = eigenDefectOp u β :=
  LinearMap.ext fun _ => rfl
/-- Strict $\beta$-eigenspace $\ker(u - \beta)$ of a linear endomorphism $u$. -/
def eigenSubmodule {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : M →ₗ[R] M) (β : R) : Submodule R M := LinearMap.ker (eigenDefectOp u β)
private theorem mem_eigenSubmodule_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : M →ₗ[R] M) (β : R) (x : M) : x ∈ eigenSubmodule u β ↔ u x = β • x := by
  rw [eigenSubmodule, LinearMap.mem_ker, eigenDefectOp_apply, sub_eq_zero]
/-- Generalized $\beta$-eigenspace $\ker((u - \beta)^r)$ of nilpotency order $r$. -/
def genEigenSubmodule {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : M →ₗ[R] M) (β : R) (r : ℕ) : Submodule R M := LinearMap.ker (iterEigenDefect u β r)
private theorem eigenDefect_comp_iterEigenDefect {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (u : M →ₗ[R] M) (β : R) (r : ℕ) :
    (eigenDefectOp u β).comp (iterEigenDefect u β r) = iterEigenDefect u β (r + 1) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    change (eigenDefectOp u β).comp ((iterEigenDefect u β k).comp (eigenDefectOp u β)) =
      (iterEigenDefect u β (k + 1)).comp (eigenDefectOp u β)
    rw [← LinearMap.comp_assoc, ih]
/-- Monotonicity of generalized eigenspaces for $r \le s$. -/
theorem genEigenSubmodule_mono {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : M →ₗ[R] M) (β : R) {r s : ℕ} (hrs : r ≤ s) :
    genEigenSubmodule u β r ≤ genEigenSubmodule u β s := by
  have hstep : ∀ n : ℕ, genEigenSubmodule u β r ≤ genEigenSubmodule u β (r + n) := fun n => by
    induction n with
    | zero => exact le_rfl
    | succ k ih =>
      intro x hx
      have hxk : iterEigenDefect u β (r + k) x = 0 := ih hx
      change iterEigenDefect u β (r + k + 1) x = 0
      rw [← eigenDefect_comp_iterEigenDefect, LinearMap.comp_apply, hxk, map_zero]
  rw [← Nat.add_sub_of_le hrs]
  exact hstep (s - r)
/-- Overconvergent strict $\beta$-eigenspace of a `HeckeMomentOperator`. -/
def overconvergentEigen {R : Type*} [CommRing R] {m : ℕ} (H : HeckeMomentOperator R m) (β : R) :
    Submodule R (ℕ → R) := eigenSubmodule H.upOver β
/-- Overconvergent generalized $\beta$-eigenspace of exponent $r$. -/
def overconvergentGenEigen {R : Type*} [CommRing R] {m : ℕ} (H : HeckeMomentOperator R m) (β : R)
    (r : ℕ) : Submodule R (ℕ → R) := genEigenSubmodule H.upOver β r
/-- At exponent $r = 1$, `overconvergentGenEigen` coincides with `overconvergentEigen`. -/
@[scoped simp] theorem overconvergentGenEigen_one {R : Type*} [CommRing R] {m : ℕ}
    (H : HeckeMomentOperator R m) (β : R) :
    overconvergentGenEigen H β 1 = overconvergentEigen H β := rfl
/-- Classical strict $\beta$-eigenspace of a `HeckeMomentOperator`. -/
def classicalEigen {R : Type*} [CommRing R] {m : ℕ} (H : HeckeMomentOperator R m) (β : R) :
    Submodule R (Fin (m + 1) → R) := eigenSubmodule H.upClassical β
/-- Classical generalized $\beta$-eigenspace of exponent $r$. -/
def classicalGenEigen {R : Type*} [CommRing R] {m : ℕ} (H : HeckeMomentOperator R m) (β : R)
    (r : ℕ) : Submodule R (Fin (m + 1) → R) := genEigenSubmodule H.upClassical β r
/-- Boundary $\theta$-critical kernel intersecting the $\beta$-eigenspace with $\Theta_{m+1}$. -/
def thetaCriticalKernel {R : Type*} [CommRing R] {m : ℕ} (H : HeckeMomentOperator R m) (β : R) :
    Submodule R (ℕ → R) := overconvergentEigen H β ⊓ LinearMap.range (thetaTwist R m)
/-- Generalized $\theta$-critical boundary kernel of nilpotency order $r$. -/
def thetaCriticalGenKernel {R : Type*} [CommRing R] {m : ℕ} (H : HeckeMomentOperator R m) (β : R)
    (r : ℕ) : Submodule R (ℕ → R) := overconvergentGenEigen H β r ⊓ LinearMap.range (thetaTwist R m)
/-- At exponent $r = 1$, `thetaCriticalGenKernel` coincides with `thetaCriticalKernel`. -/
@[scoped simp] theorem thetaCriticalGenKernel_one {R : Type*} [CommRing R] {m : ℕ}
    (H : HeckeMomentOperator R m) (β : R) :
    thetaCriticalGenKernel H β 1 = thetaCriticalKernel H β := rfl
/-- Pollack–Stevens non-$\theta$-criticality condition `thetaCriticalKernel H β = ⊥`. -/
def IsNonThetaCritical {R : Type*} [CommRing R] {m : ℕ} (H : HeckeMomentOperator R m) (β : R) :
    Prop := thetaCriticalKernel H β = ⊥
/-- Generalized non-$\theta$-criticality of nilpotency order $r$. -/
def IsGenNonThetaCritical {R : Type*} [CommRing R] {m : ℕ} (H : HeckeMomentOperator R m) (β : R)
    (r : ℕ) : Prop := thetaCriticalGenKernel H β r = ⊥
/-- $\theta$-criticality: a nonzero $\beta$-eigendistribution annihilated by $\rho_m$. -/
def IsThetaCritical {R : Type*} [CommRing R] {m : ℕ} (H : HeckeMomentOperator R m) (β : R) :
    Prop := ∃ Φ ∈ overconvergentEigen H β, Φ ≠ 0 ∧ rhoWeight R m Φ = 0
/-- Over a characteristic-zero field, $\rho_m(\Phi) = 0 \iff \Phi \in \mathrm{thetaCriticalKernel}$
for $\Phi \in \mathrm{overconvergentEigen}$. -/
theorem rhoWeight_eq_zero_iff_thetaCritical {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (H : HeckeMomentOperator K m) (β : K) {Φ : ℕ → K} (hΦ : Φ ∈ overconvergentEigen H β) :
    rhoWeight K m Φ = 0 ↔ Φ ∈ thetaCriticalKernel H β := by
  rw [thetaCriticalKernel, Submodule.mem_inf, range_thetaTwist_eq_ker_rhoWeight K m,
    LinearMap.mem_ker]
  exact ⟨fun h0 => ⟨hΦ, h0⟩, fun h => h.2⟩
/-- Over a characteristic-zero field, `IsThetaCritical H β ↔ ¬ IsNonThetaCritical H β`. -/
theorem isThetaCritical_iff_not_isNonThetaCritical {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (H : HeckeMomentOperator K m) (β : K) : IsThetaCritical H β ↔ ¬ IsNonThetaCritical H β := by
  rw [IsThetaCritical, IsNonThetaCritical, Submodule.eq_bot_iff]
  refine ⟨fun ⟨Φ, hEig, hNe, hRho⟩ hBot =>
    hNe (hBot Φ ((rhoWeight_eq_zero_iff_thetaCritical H β hEig).mp hRho)), fun hNB => ?_⟩
  by_contra hNo
  exact hNB fun Φ hMem => Classical.byContradiction fun hNe =>
    hNo ⟨Φ, hMem.1, hNe, (rhoWeight_eq_zero_iff_thetaCritical H β hMem.1).mpr hMem⟩
/-- Any nonzero boundary $\alpha_0$-eigendistribution $\Psi$ produces a $\theta$-critical
eigendistribution $\Theta_{m+1}(\Psi)$ of critical eigenvalue $\beta = p^{m+1} \alpha_0$. -/
theorem isThetaCritical_of_boundary_eigen {K : Type*} [Field K] [CharZero K] {m : ℕ}
    {H : HeckeMomentOperator K m} (hCompat : IsThetaCompatible H) {α₀ : K} {Ψ : ℕ → K}
    (hΨ_eig : Ψ ∈ eigenSubmodule H.upBoundary α₀) (hΨ_ne : Ψ ≠ 0) :
    IsThetaCritical H (H.primeScalar ^ (m + 1) * α₀) := by
  refine ⟨thetaTwist K m Ψ, (mem_eigenSubmodule_iff H.upOver _ _).mpr ?_,
    fun hzero => hΨ_ne (thetaTwist_injective K m (by rw [hzero, map_zero])),
    rhoWeight_thetaTwist m Ψ⟩
  have hint := LinearMap.congr_fun hCompat.2 Ψ
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hint
  rw [hint, (mem_eigenSubmodule_iff _ _ _).mp hΨ_eig, map_smul, smul_smul]
/-- Image of a boundary $\alpha_0$-eigendistribution under `thetaTwist` lies in
`thetaCriticalKernel`. -/
theorem boundaryEigen_to_mem {K : Type*} [CommRing K] {m : ℕ}
    (H : HeckeMomentOperator K m) (hCompat : IsThetaCompatible H) (α₀ : K)
    (Ψ : ↥(eigenSubmodule H.upBoundary α₀)) :
    thetaTwist K m Ψ.val ∈ thetaCriticalKernel H (H.primeScalar ^ (m + 1) * α₀) := by
  refine ⟨(mem_eigenSubmodule_iff H.upOver _ _).mpr ?_, ⟨Ψ.val, rfl⟩⟩
  have hint := LinearMap.congr_fun hCompat.2 Ψ.val
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hint
  rw [hint, (mem_eigenSubmodule_iff _ _ _).mp Ψ.property, map_smul, smul_smul]
/-- Applying `thetaQuotient` to `thetaCriticalKernel` produces a boundary eigendistribution. -/
theorem boundaryEigen_inv_mem {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (H : HeckeMomentOperator K m) (hCompat : IsThetaCompatible H) (hp : H.primeScalar ≠ 0)
    (α₀ : K) (Φ : ↥(thetaCriticalKernel H (H.primeScalar ^ (m + 1) * α₀))) :
    thetaQuotient K m Φ.val ∈ eigenSubmodule H.upBoundary α₀ := by
  apply (mem_eigenSubmodule_iff H.upBoundary _ _).mpr
  have hker : Φ.val ∈ LinearMap.ker (rhoWeight K m) := by
    rw [← range_thetaTwist_eq_ker_rhoWeight K m]
    exact Φ.property.2
  have heig := (mem_eigenSubmodule_iff H.upOver _ Φ.val).mp Φ.property.1
  rw [← thetaTwist_thetaQuotient_of_mem_ker hker] at heig
  have hint := LinearMap.congr_fun hCompat.2 (thetaQuotient K m Φ.val)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hint
  rw [hint] at heig
  apply thetaTwist_injective K m
  rw [map_smul]
  exact smul_right_injective (ℕ → K) (pow_ne_zero (m + 1) hp) (by simpa [smul_smul] using heig)
/-- Right-inverse identity for `boundaryEigenEquivThetaCritical`. -/
theorem boundaryEigen_right_inv {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (H : HeckeMomentOperator K m) (hCompat : IsThetaCompatible H) (hp : H.primeScalar ≠ 0)
    (α₀ : K) (Φ : ↥(thetaCriticalKernel H (H.primeScalar ^ (m + 1) * α₀))) :
    (⟨thetaTwist K m (thetaQuotient K m Φ.val),
      boundaryEigen_to_mem H hCompat α₀ ⟨_, boundaryEigen_inv_mem H hCompat hp α₀ Φ⟩⟩ :
      ↥(thetaCriticalKernel H (H.primeScalar ^ (m + 1) * α₀))) = Φ := by
  apply Subtype.ext
  apply thetaTwist_thetaQuotient_of_mem_ker
  rw [← range_thetaTwist_eq_ker_rhoWeight K m]
  exact Φ.property.2
/-- Linear isomorphism identifying the ordinary boundary $\alpha_0$-eigenspace of `H.upBoundary`
with `thetaCriticalKernel H (H.primeScalar ^ (m + 1) * α₀)` when $p \ne 0$. -/
def boundaryEigenEquivThetaCritical {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (H : HeckeMomentOperator K m) (hCompat : IsThetaCompatible H) (hp : H.primeScalar ≠ 0)
    (α₀ : K) : ↥(eigenSubmodule H.upBoundary α₀) ≃ₗ[K]
      ↥(thetaCriticalKernel H (H.primeScalar ^ (m + 1) * α₀)) where
  toFun Ψ := ⟨thetaTwist K m Ψ.val, boundaryEigen_to_mem H hCompat α₀ Ψ⟩
  map_add' Ψ₁ Ψ₂ := Subtype.ext (map_add (thetaTwist K m) Ψ₁.val Ψ₂.val)
  map_smul' c Ψ := Subtype.ext (map_smul (thetaTwist K m) c Ψ.val)
  invFun Φ := ⟨thetaQuotient K m Φ.val, boundaryEigen_inv_mem H hCompat hp α₀ Φ⟩
  left_inv Ψ := Subtype.ext (thetaQuotient_thetaTwist m Ψ.val)
  right_inv := boundaryEigen_right_inv H hCompat hp α₀
/-- Forward evaluation of `boundaryEigenEquivThetaCritical` is `thetaTwist`. -/
@[scoped simp] theorem boundaryEigenEquivThetaCritical_coe {K : Type*} [Field K] [CharZero K]
    {m : ℕ} (H : HeckeMomentOperator K m) (hCompat : IsThetaCompatible H) (hp : H.primeScalar ≠ 0)
    (α₀ : K) (Ψ : ↥(eigenSubmodule H.upBoundary α₀)) :
    (boundaryEigenEquivThetaCritical H hCompat hp α₀ Ψ : ℕ → K) = thetaTwist K m Ψ.val := rfl
private theorem iterEigenDefect_intertwines_rho {R : Type*} [CommRing R] {m : ℕ}
    {H : HeckeMomentOperator R m} (hCompat : IsThetaCompatible H) (β : R) (r : ℕ) :
    (rhoWeight R m).comp (iterEigenDefect H.upOver β r) =
      (iterEigenDefect H.upClassical β r).comp (rhoWeight R m) := by
  have h1 : (rhoWeight R m).comp (eigenDefectOp H.upOver β) =
      (eigenDefectOp H.upClassical β).comp (rhoWeight R m) := LinearMap.ext fun Φ => by
    have hc := LinearMap.congr_fun hCompat.1 Φ
    simp only [LinearMap.comp_apply, eigenDefectOp_apply, map_sub, map_smul] at hc ⊢
    rw [hc]
  induction r with
  | zero => rfl
  | succ k ih =>
    change (rhoWeight R m).comp ((iterEigenDefect H.upOver β k).comp (eigenDefectOp H.upOver β)) =
      ((iterEigenDefect H.upClassical β k).comp (eigenDefectOp H.upClassical β)).comp
        (rhoWeight R m)
    rw [← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, h1, ← LinearMap.comp_assoc]
/-- Classical specialization sends `overconvergentEigen H β` into `classicalEigen H β`. -/
theorem rhoRestrictEigen_mem {R : Type*} [CommRing R] {m : ℕ}
    (H : HeckeMomentOperator R m) (hCompat : IsThetaCompatible H) (β : R)
    (Φ : ↥(overconvergentEigen H β)) : rhoWeight R m Φ.val ∈ classicalEigen H β := by
  apply (mem_eigenSubmodule_iff H.upClassical _ _).mpr
  have hc := LinearMap.congr_fun hCompat.1 Φ.val
  simp only [LinearMap.comp_apply] at hc
  rw [← hc, (mem_eigenSubmodule_iff _ _ _).mp Φ.property, map_smul]
/-- Restriction of $\rho_m$ to `overconvergentEigen H β`, landing in `classicalEigen H β`. -/
def rhoRestrictEigen {R : Type*} [CommRing R] {m : ℕ} (H : HeckeMomentOperator R m)
    (hCompat : IsThetaCompatible H) (β : R) :
    ↥(overconvergentEigen H β) →ₗ[R] ↥(classicalEigen H β) where
  toFun Φ := ⟨rhoWeight R m Φ.val, rhoRestrictEigen_mem H hCompat β Φ⟩
  map_add' Φ₁ Φ₂ := Subtype.ext (map_add (rhoWeight R m) Φ₁.val Φ₂.val)
  map_smul' c Φ := Subtype.ext (map_smul (rhoWeight R m) c Φ.val)
private theorem rhoRestrictEigen_coe {R : Type*} [CommRing R] {m : ℕ} (H : HeckeMomentOperator R m)
    (hCompat : IsThetaCompatible H) (β : R) (Φ : ↥(overconvergentEigen H β)) :
    (rhoRestrictEigen H hCompat β Φ : Fin (m + 1) → R) = rhoWeight R m Φ.val := rfl
/-- Classical specialization sends `overconvergentGenEigen H β r` into `classicalGenEigen H β r`. -/
theorem rhoRestrictGenEigen_mem {R : Type*} [CommRing R] {m : ℕ}
    (H : HeckeMomentOperator R m) (hCompat : IsThetaCompatible H) (β : R) (r : ℕ)
    (Φ : ↥(overconvergentGenEigen H β r)) : rhoWeight R m Φ.val ∈ classicalGenEigen H β r := by
  change iterEigenDefect H.upClassical β r (rhoWeight R m Φ.val) = 0
  have hc := LinearMap.congr_fun (iterEigenDefect_intertwines_rho hCompat β r) Φ.val
  simp only [LinearMap.comp_apply] at hc
  have hker : iterEigenDefect H.upOver β r Φ.val = 0 := Φ.property
  rw [← hc, hker, map_zero]
/-- Restriction of $\rho_m$ to `overconvergentGenEigen H β r`. -/
def rhoRestrictGenEigen {R : Type*} [CommRing R] {m : ℕ} (H : HeckeMomentOperator R m)
    (hCompat : IsThetaCompatible H) (β : R) (r : ℕ) :
    ↥(overconvergentGenEigen H β r) →ₗ[R] ↥(classicalGenEigen H β r) where
  toFun Φ := ⟨rhoWeight R m Φ.val, rhoRestrictGenEigen_mem H hCompat β r Φ⟩
  map_add' Φ₁ Φ₂ := Subtype.ext (map_add (rhoWeight R m) Φ₁.val Φ₂.val)
  map_smul' c Φ := Subtype.ext (map_smul (rhoWeight R m) c Φ.val)
private theorem rhoRestrictGenEigen_coe {R : Type*} [CommRing R] {m : ℕ}
    (H : HeckeMomentOperator R m) (hCompat : IsThetaCompatible H) (β : R) (r : ℕ)
    (Φ : ↥(overconvergentGenEigen H β r)) :
    (rhoRestrictGenEigen H hCompat β r Φ : Fin (m + 1) → R) = rhoWeight R m Φ.val := rfl
/-- Pollack–Stevens injectivity criterion: `rhoRestrictEigen` is injective iff
`IsNonThetaCritical H β` holds. -/
theorem rhoRestrictEigen_injective_iff {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (H : HeckeMomentOperator K m) (hCompat : IsThetaCompatible H) (β : K) :
    Function.Injective (rhoRestrictEigen H hCompat β) ↔ IsNonThetaCritical H β := by
  rw [← LinearMap.ker_eq_bot, IsNonThetaCritical, Submodule.eq_bot_iff, Submodule.eq_bot_iff]
  refine ⟨fun hker Φ hMem => ?_, fun hbot Φ hΦ => ?_⟩
  · have hsub : (⟨Φ, hMem.1⟩ : ↥(overconvergentEigen H β)) ∈
        LinearMap.ker (rhoRestrictEigen H hCompat β) :=
      LinearMap.mem_ker.mpr
        (Subtype.ext ((rhoWeight_eq_zero_iff_thetaCritical H β hMem.1).mpr hMem))
    exact congr_arg Subtype.val (hker ⟨Φ, hMem.1⟩ hsub)
  · have h0 : rhoWeight K m Φ.val = 0 := by
      simpa [rhoRestrictEigen_coe] using congr_arg Subtype.val hΦ
    exact Subtype.ext (hbot Φ.val ((rhoWeight_eq_zero_iff_thetaCritical H β Φ.property).mp h0))
/-- Inductive propagation of `IsNonThetaCritical` from strict eigenvectors ($r = 1$) to generalized
eigenspaces of every nilpotency order $r \in \mathbb{N}$ (Pollack–Stevens 2013, Section 3). -/
theorem isGenNonThetaCritical_of_isNonThetaCritical {K : Type*} [Field K] [CharZero K] {m : ℕ}
    {H : HeckeMomentOperator K m} (hCompat : IsThetaCompatible H) {β : K}
    (hNonCrit : IsNonThetaCritical H β) (r : ℕ) : IsGenNonThetaCritical H β r := by
  rw [IsGenNonThetaCritical, Submodule.eq_bot_iff]
  induction r with
  | zero => exact fun Φ hMem => hMem.1
  | succ k ih =>
    intro Φ hMem
    have hΨ_range : eigenDefectOp H.upOver β Φ ∈ LinearMap.range (thetaTwist K m) := by
      rw [range_thetaTwist_eq_ker_rhoWeight K m, LinearMap.mem_ker]
      have hc := LinearMap.congr_fun hCompat.1 Φ
      simp only [LinearMap.comp_apply] at hc
      have hΦ_ker : rhoWeight K m Φ = 0 := by
        rw [← LinearMap.mem_ker, ← range_thetaTwist_eq_ker_rhoWeight K m]
        exact hMem.2
      change rhoWeight K m (H.upOver Φ - β • Φ) = 0
      rw [map_sub, map_smul, hc, hΦ_ker, map_zero, smul_zero, sub_self]
    have hbot : thetaCriticalKernel H β = ⊥ := hNonCrit
    rw [Submodule.eq_bot_iff] at hbot
    exact hbot Φ ⟨ih (eigenDefectOp H.upOver β Φ) ⟨hMem.1, hΨ_range⟩, hMem.2⟩
/-- Injectivity of `rhoRestrictGenEigen` for arbitrary nilpotency exponent $r$ under
`IsNonThetaCritical`. -/
theorem rhoRestrictGenEigen_injective {K : Type*} [Field K] [CharZero K] {m : ℕ}
    {H : HeckeMomentOperator K m} (hCompat : IsThetaCompatible H) {β : K}
    (hNonCrit : IsNonThetaCritical H β) (r : ℕ) :
    Function.Injective (rhoRestrictGenEigen H hCompat β r) := by
  have hGen := isGenNonThetaCritical_of_isNonThetaCritical hCompat hNonCrit r
  rw [IsGenNonThetaCritical, Submodule.eq_bot_iff] at hGen
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro Φ hΦ
  have hRange : Φ.val ∈ LinearMap.range (thetaTwist K m) := by
    rw [range_thetaTwist_eq_ker_rhoWeight K m, LinearMap.mem_ker]
    simpa [rhoRestrictGenEigen_coe] using congr_arg Subtype.val hΦ
  exact Subtype.ext (hGen Φ.val ⟨Φ.property, hRange⟩)
/-- Generalized-eigenspace Pollack–Stevens linear equivalence for arbitrary exponent $r$. -/
def criticalSlopeGenEigenEquiv {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (H : HeckeMomentOperator K m) (hCompat : IsThetaCompatible H) (β : K) (r : ℕ)
    (hNonCrit : IsNonThetaCritical H β)
    (hSurj : Function.Surjective (rhoRestrictGenEigen H hCompat β r)) :
    ↥(overconvergentGenEigen H β r) ≃ₗ[K] ↥(classicalGenEigen H β r) :=
  LinearEquiv.ofBijective (rhoRestrictGenEigen H hCompat β r)
    ⟨rhoRestrictGenEigen_injective hCompat hNonCrit r, hSurj⟩
/-- Forward evaluation of `criticalSlopeGenEigenEquiv`. -/
@[scoped simp] theorem criticalSlopeGenEigenEquiv_apply {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (H : HeckeMomentOperator K m) (hCompat : IsThetaCompatible H) (β : K) (r : ℕ)
    (hNonCrit : IsNonThetaCritical H β)
    (hSurj : Function.Surjective (rhoRestrictGenEigen H hCompat β r))
    (Φ : ↥(overconvergentGenEigen H β r)) :
    criticalSlopeGenEigenEquiv H hCompat β r hNonCrit hSurj Φ =
      rhoRestrictGenEigen H hCompat β r Φ := rfl
/-- Surjectivity of `rhoRestrictEigen` when overconvergent and classical $\beta$-eigenspaces admit
finite bases over $\iota$ and `IsNonThetaCritical H β` holds. -/
theorem rhoRestrictEigen_surj_of_basis {K ι : Type*} [Field K] [CharZero K] [Finite ι]
    {m : ℕ} (H : HeckeMomentOperator K m) (hCompat : IsThetaCompatible H) (β : K)
    (bOver : Module.Basis ι K ↥(overconvergentEigen H β))
    (bClass : Module.Basis ι K ↥(classicalEigen H β)) (hNonCrit : IsNonThetaCritical H β) :
    Function.Surjective (rhoRestrictEigen H hCompat β) := by
  cases nonempty_fintype ι
  have hInj := (rhoRestrictEigen_injective_iff H hCompat β).mpr hNonCrit
  let g : (ι → K) →ₗ[K] (ι → K) := bClass.equivFun.toLinearMap.comp
    ((rhoRestrictEigen H hCompat β).comp bOver.equivFun.symm.toLinearMap)
  have hgInj : Function.Injective g :=
    bClass.equivFun.injective.comp (hInj.comp bOver.equivFun.symm.injective)
  intro y
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.mp hgInj (bClass.equivFun y)
  exact ⟨bOver.equivFun.symm v, bClass.equivFun.injective hv⟩
/-- Dimension-matched Pollack–Stevens Theorem 1.1 isomorphism: when the overconvergent and
classical $\beta$-eigenspaces admit finite bases over $\iota$, `IsNonThetaCritical H β` upgrades
`rhoRestrictEigen` to a `LinearEquiv`. -/
def criticalSlopeBasisEquiv {K ι : Type*} [Field K] [CharZero K] [Finite ι] {m : ℕ}
    (H : HeckeMomentOperator K m) (hCompat : IsThetaCompatible H) (β : K)
    (bOver : Module.Basis ι K ↥(overconvergentEigen H β))
    (bClass : Module.Basis ι K ↥(classicalEigen H β)) (hNonCrit : IsNonThetaCritical H β) :
    ↥(overconvergentEigen H β) ≃ₗ[K] ↥(classicalEigen H β) :=
  LinearEquiv.ofBijective (rhoRestrictEigen H hCompat β)
    ⟨(rhoRestrictEigen_injective_iff H hCompat β).mpr hNonCrit,
      rhoRestrictEigen_surj_of_basis H hCompat β bOver bClass hNonCrit⟩
/-- Forward evaluation of `criticalSlopeBasisEquiv`. -/
@[scoped simp] theorem criticalSlopeBasisEquiv_apply {K ι : Type*} [Field K] [CharZero K]
    [Finite ι] {m : ℕ} (H : HeckeMomentOperator K m) (hCompat : IsThetaCompatible H) (β : K)
    (bOver : Module.Basis ι K ↥(overconvergentEigen H β))
    (bClass : Module.Basis ι K ↥(classicalEigen H β)) (hNonCrit : IsNonThetaCritical H β)
    (Φ : ↥(overconvergentEigen H β)) :
    criticalSlopeBasisEquiv H hCompat β bOver bClass hNonCrit Φ =
      rhoRestrictEigen H hCompat β Φ := rfl
/-- Unique overconvergent critical-slope lift of every classical $\beta$-eigensymbol under
`criticalSlopeBasisEquiv`. -/
theorem unique_overconvergent_lift_of_basis {K ι : Type*} [Field K] [CharZero K] [Finite ι]
    {m : ℕ} (H : HeckeMomentOperator K m) (hCompat : IsThetaCompatible H) (β : K)
    (bOver : Module.Basis ι K ↥(overconvergentEigen H β))
    (bClass : Module.Basis ι K ↥(classicalEigen H β)) (hNonCrit : IsNonThetaCritical H β)
    (φ₀ : ↥(classicalEigen H β)) :
    ∃! Φ : ↥(overconvergentEigen H β), rhoRestrictEigen H hCompat β Φ = φ₀ := by
  let e := criticalSlopeBasisEquiv H hCompat β bOver bClass hNonCrit
  refine ⟨e.symm φ₀, ?_, fun Ψ hΨ => ?_⟩
  · dsimp only
    rw [← criticalSlopeBasisEquiv_apply H hCompat β bOver bClass hNonCrit]
    exact e.apply_symm_apply φ₀
  · have he : e Ψ = φ₀ := hΨ
    rw [← he]
    exact (e.symm_apply_apply Ψ).symm

/-! ### Part 4: Coleman Eigencurve Infinitesimal Jets and Critical-Slope $p$-adic $L$-Values -/

/-- A first-order Coleman eigencurve family over `DualNumber R`. -/
structure ColemanJetFamily (R : Type*) where
  /-- Infinitesimal $U_p$-eigenvalue in `DualNumber R`. -/
  eigenJet : DualNumber R
  /-- Infinitesimal distribution moment sequence in `ℕ → DualNumber R`. -/
  momentJet : ℕ → DualNumber R
/-- Constructs a `ColemanJetFamily` from $(\beta_0, \Phi_0)$ and derivatives $(\beta_1, \Phi_1)$. -/
def colemanJetFromComponents {R : Type*} [Zero R] [Add R] (β₀ β₁ : R) (Φ₀ Φ₁ : ℕ → R) :
    ColemanJetFamily R :=
  ⟨TrivSqZeroExt.inl β₀ + TrivSqZeroExt.inr β₁,
    fun j => TrivSqZeroExt.inl (Φ₀ j) + TrivSqZeroExt.inr (Φ₁ j)⟩
/-- Specialization moment sequence $\Phi_0 : \mathbb{N} \to R$ at $\varepsilon = 0$. -/
def jetBaseMoment {R : Type*} (F : ColemanJetFamily R) : ℕ → R := fun j => (F.momentJet j).fst
/-- First-order tangent derivative moment sequence $\Phi_1 : \mathbb{N} \to R$. -/
def jetDerivMoment {R : Type*} (F : ColemanJetFamily R) : ℕ → R := fun j => (F.momentJet j).snd
/-- Base moment extraction on `colemanJetFromComponents`. -/
@[scoped simp] theorem jetBaseMoment_colemanJetFromComponents {R : Type*} [AddZeroClass R]
    (β₀ β₁ : R) (Φ₀ Φ₁ : ℕ → R) : jetBaseMoment (colemanJetFromComponents β₀ β₁ Φ₀ Φ₁) = Φ₀ :=
  funext fun j => by simp [jetBaseMoment, colemanJetFromComponents]
/-- Derivative moment extraction on `colemanJetFromComponents`. -/
@[scoped simp] theorem jetDerivMoment_colemanJetFromComponents {R : Type*} [AddZeroClass R]
    (β₀ β₁ : R) (Φ₀ Φ₁ : ℕ → R) : jetDerivMoment (colemanJetFromComponents β₀ β₁ Φ₀ Φ₁) = Φ₁ :=
  funext fun j => by simp [jetDerivMoment, colemanJetFromComponents]
/-- Base-change of an $R$-linear map on moment sequences to `DualNumber R`. -/
def liftMomentMapToJet {R : Type*} [CommRing R] (u : (ℕ → R) →ₗ[R] (ℕ → R)) :
    (ℕ → DualNumber R) →ₗ[DualNumber R] (ℕ → DualNumber R) where
  toFun Φ j := ⟨u (fun n => (Φ n).fst) j, u (fun n => (Φ n).snd) j⟩
  map_add' Φ₁ Φ₂ := funext fun j => TrivSqZeroExt.ext
    (congr_fun (map_add u (fun n => (Φ₁ n).fst) (fun n => (Φ₂ n).fst)) j)
    (congr_fun (map_add u (fun n => (Φ₁ n).snd) (fun n => (Φ₂ n).snd)) j)
  map_smul' c Φ := funext fun j => TrivSqZeroExt.ext
    (congr_fun (map_smul u c.fst (fun n => (Φ n).fst)) j)
    ((congr_fun (map_add u (c.fst • fun n => (Φ n).snd) (c.snd • fun n => (Φ n).fst)) j).trans
      (congrArg₂ (· + ·) (congr_fun (map_smul u c.fst (fun n => (Φ n).snd)) j)
        (congr_fun (map_smul u c.snd (fun n => (Φ n).fst)) j)))
/-- First component of `liftMomentMapToJet` applies $u$ to base moments. -/
@[scoped simp] theorem liftMomentMapToJet_fst {R : Type*} [CommRing R]
    (u : (ℕ → R) →ₗ[R] (ℕ → R)) (Φ : ℕ → DualNumber R) (j : ℕ) :
    (liftMomentMapToJet u Φ j).fst = u (fun n => (Φ n).fst) j := rfl
/-- First-order Coleman eigencurve equation over `DualNumber R`. -/
def IsFirstOrderColemanEigen {R : Type*} [CommRing R] {m : ℕ} (H : HeckeMomentOperator R m)
    (F : ColemanJetFamily R) : Prop :=
  liftMomentMapToJet H.upOver F.momentJet = F.eigenJet • F.momentJet
/-- Equivalence between `IsFirstOrderColemanEigen H F` and the coupled system
$U_p \Phi_0 = \beta_0 \Phi_0$ and $(U_p - \beta_0)\Phi_1 = \beta_1 \Phi_0$. -/
theorem isFirstOrderColemanEigen_iff {R : Type*} [CommRing R] {m : ℕ}
    (H : HeckeMomentOperator R m) (F : ColemanJetFamily R) :
    IsFirstOrderColemanEigen H F ↔
      H.upOver (jetBaseMoment F) = F.eigenJet.fst • jetBaseMoment F ∧
        eigenDefectOp H.upOver F.eigenJet.fst (jetDerivMoment F) =
          F.eigenJet.snd • jetBaseMoment F := by
  rw [IsFirstOrderColemanEigen]
  have hBDef : (fun n => (F.momentJet n).fst) = jetBaseMoment F := rfl
  have hDDef : (fun n => (F.momentJet n).snd) = jetDerivMoment F := rfl
  refine ⟨fun hEq => ⟨funext fun j => ?_, funext fun j => ?_⟩,
    fun ⟨hBase, hDeriv⟩ => funext fun j => TrivSqZeroExt.ext ?_ ?_⟩
  · have hj := congr_arg TrivSqZeroExt.fst (congr_fun hEq j)
    simp only [liftMomentMapToJet_fst, Pi.smul_apply, smul_eq_mul, TrivSqZeroExt.fst_mul] at hj
    rwa [hBDef] at hj
  · have hj := congr_arg TrivSqZeroExt.snd (congr_fun hEq j)
    change H.upOver (jetDerivMoment F) j =
      F.eigenJet.fst * jetDerivMoment F j + F.eigenJet.snd * jetBaseMoment F j at hj
    change H.upOver (jetDerivMoment F) j - F.eigenJet.fst * jetDerivMoment F j =
      F.eigenJet.snd * jetBaseMoment F j
    rw [hj]
    ring
  · simp only [liftMomentMapToJet_fst, Pi.smul_apply, smul_eq_mul, TrivSqZeroExt.fst_mul]
    rw [hBDef]
    exact congr_fun hBase j
  · have hd := congr_fun hDeriv j
    change H.upOver (jetDerivMoment F) j - F.eigenJet.fst * jetDerivMoment F j =
      F.eigenJet.snd * jetBaseMoment F j at hd
    exact eq_add_of_sub_eq' hd
/-- Non-$\theta$-critical Coleman specialization: if `IsNonThetaCritical H F.eigenJet.fst` holds
and $\Phi_0 \ne 0$, then the classical specialization $\rho_m(\Phi_0)$ is nonzero. -/
theorem coleman_nonCritical_spec_ne_zero {K : Type*} [Field K] [CharZero K] {m : ℕ}
    {H : HeckeMomentOperator K m} {F : ColemanJetFamily K} (hEigen : IsFirstOrderColemanEigen H F)
    (hNonCrit : IsNonThetaCritical H F.eigenJet.fst) (hBaseNe : jetBaseMoment F ≠ 0) :
    rhoWeight K m (jetBaseMoment F) ≠ 0 := by
  intro hZero
  have hMemEig : jetBaseMoment F ∈ overconvergentEigen H F.eigenJet.fst :=
    (mem_eigenSubmodule_iff _ _ _).mpr ((isFirstOrderColemanEigen_iff H F).mp hEigen).1
  rw [IsNonThetaCritical, Submodule.eq_bot_iff] at hNonCrit
  exact hBaseNe (hNonCrit (jetBaseMoment F)
    ((rhoWeight_eq_zero_iff_thetaCritical H F.eigenJet.fst hMemEig).mp hZero))
/-- $\theta$-critical Coleman derivative theorem: when $\Phi_0 = \Theta_{m+1}(\Psi_0)$,
$\rho_m(\Phi(\varepsilon))$ vanishes at $\varepsilon = 0$, equals $\rho_m(\Phi_1) \varepsilon$,
and projects $\rho_m(\Phi_1)$ into the strict classical $\beta_0$-eigenspace. -/
theorem coleman_thetaCritical_deriv_classicalEigen {R : Type*} [CommRing R] {m : ℕ}
    {H : HeckeMomentOperator R m} (hCompat : IsThetaCompatible H) {F : ColemanJetFamily R}
    (hEigen : IsFirstOrderColemanEigen H F) {Ψ₀ : ℕ → R}
    (hTheta : jetBaseMoment F = thetaTwist R m Ψ₀) :
    rhoWeight R m (jetBaseMoment F) = 0 ∧
      rhoWeight (DualNumber R) m F.momentJet =
        (fun i => TrivSqZeroExt.inr (rhoWeight R m (jetDerivMoment F) i)) ∧
      rhoWeight R m (jetDerivMoment F) ∈ classicalEigen H F.eigenJet.fst := by
  have hBaseZero : rhoWeight R m (jetBaseMoment F) = 0 := by rw [hTheta, rhoWeight_thetaTwist]
  refine ⟨hBaseZero, funext fun i => TrivSqZeroExt.ext
    (by simpa [rhoWeight_apply, jetBaseMoment] using congr_fun hBaseZero i) rfl, ?_⟩
  rw [classicalEigen, mem_eigenSubmodule_iff]
  have hRho := congr_arg (rhoWeight R m) (((isFirstOrderColemanEigen_iff H F).mp hEigen).2)
  have hc := LinearMap.congr_fun hCompat.1 (jetDerivMoment F)
  simp only [LinearMap.comp_apply] at hc
  rw [eigenDefectOp_apply, map_sub, map_smul, hc, map_smul, hBaseZero, smul_zero] at hRho
  exact sub_eq_zero.mp hRho
/-- Critical-slope Euler factor $(1 - \beta^{-1} \chi(p) p^j)$ for a nonzero eigenvalue $\beta$. -/
def criticalSlopeEulerFactor {K : Type*} [Field K] (β χp : K) (p j : ℕ) : K :=
  1 - β⁻¹ * χp * (p : K) ^ j
/-- Interpolated critical-slope $p$-adic $L$-value multiplying `algLVal` by
`criticalSlopeEulerFactor`. -/
def interpolatedPadicL {K : Type*} [Field K] {m : ℕ} (β χp : K) (p : ℕ) (j : Fin (m + 1))
    (algLVal : K) : K := criticalSlopeEulerFactor β χp p j.val * algLVal
/-- Nonvanishing criterion for `criticalSlopeEulerFactor` when $\beta \ne 0$. -/
theorem criticalSlopeEulerFactor_ne_zero_iff {K : Type*} [Field K] {β χp : K} (hβ : β ≠ 0)
    (p j : ℕ) : criticalSlopeEulerFactor β χp p j ≠ 0 ↔ χp * (p : K) ^ j ≠ β := by
  rw [criticalSlopeEulerFactor, sub_ne_zero]
  refine ⟨fun hNe hEq => hNe (by rw [mul_assoc, hEq, inv_mul_cancel₀ hβ]), fun hNe hOne => hNe ?_⟩
  have hmul := congr_arg (β * ·) hOne.symm
  simp only [mul_one] at hmul
  calc χp * (p : K) ^ j = (β * β⁻¹) * (χp * (p : K) ^ j) := by rw [mul_inv_cancel₀ hβ, one_mul]
    _ = β * (β⁻¹ * χp * (p : K) ^ j) := by ring
    _ = β := hmul

/-! ### Part 5: Loeffler–Zerbes / Kato Filtered Crystalline Module $\mathbf{D}_{\mathrm{cris}}$ -/

/-- Two-dimensional filtered crystalline Frobenius module $\mathbf{D}_{\mathrm{cris}}(V_f)$ in an
eigenbasis $(e_\alpha, e_\beta)$ with Hodge generator $v_{\mathrm{Hodge}} \in K^2$. -/
structure CrystallineFrobeniusModule (K : Type*) where
  /-- First crystalline Frobenius eigenvalue $\alpha$. -/
  alpha : K
  /-- Second (critical-slope) crystalline Frobenius eigenvalue $\beta$. -/
  beta : K
  /-- Nebentypus character value $\varepsilon(p) \in K$. -/
  nebentypusVal : K
  /-- Modular weight $k \ge 2$. -/
  weight : ℕ
  /-- Underlying prime $p$. -/
  primeBase : ℕ
  /-- Generator $v_{\mathrm{Hodge}} = (v_\alpha, v_\beta)$ of $\mathrm{Fil}^0 D \subset K^2$. -/
  hodgeVec : Fin 2 → K
/-- Semisimple Weil-determinant admissibility of a `CrystallineFrobeniusModule`. -/
def IsWeilDeterminantCris {K : Type*} [CommRing K] (D : CrystallineFrobeniusModule K) : Prop :=
  2 ≤ D.weight ∧ D.alpha ≠ D.beta ∧
    D.alpha * D.beta = D.nebentypusVal * (D.primeBase : K) ^ (D.weight - 1) ∧ D.hodgeVec ≠ 0
/-- Crystalline Frobenius operator $\varphi : K^2 \to_K K^2$ acting by $(\alpha x_0, \beta x_1)$. -/
def crisPhi {K : Type*} [CommRing K] (D : CrystallineFrobeniusModule K) :
    (Fin 2 → K) →ₗ[K] (Fin 2 → K) where
  toFun x := ![D.alpha * x 0, D.beta * x 1]
  map_add' x y := funext fun
    | ⟨0, _⟩ => mul_add D.alpha (x 0) (y 0)
    | ⟨1, _⟩ => mul_add D.beta (x 1) (y 1)
  map_smul' c x := funext fun
    | ⟨0, _⟩ => mul_left_comm D.alpha c (x 0)
    | ⟨1, _⟩ => mul_left_comm D.beta c (x 1)
/-- Coordinate evaluation of `crisPhi` at $0$. -/
@[scoped simp] theorem crisPhi_apply_zero {K : Type*} [CommRing K]
    (D : CrystallineFrobeniusModule K) (x : Fin 2 → K) : crisPhi D x 0 = D.alpha * x 0 := rfl
private theorem crisPhi_apply_one {K : Type*} [CommRing K] (D : CrystallineFrobeniusModule K)
    (x : Fin 2 → K) : crisPhi D x 1 = D.beta * x 1 := rfl
/-- The $\alpha$-eigenspace $D_\alpha = D^{\varphi = \alpha}$ of `crisPhi`. -/
def crisAlphaLine {K : Type*} [CommRing K] (D : CrystallineFrobeniusModule K) :
    Submodule K (Fin 2 → K) := eigenSubmodule (crisPhi D) D.alpha
/-- The critical-slope $\beta$-eigenspace $D_\beta = D^{\varphi = \beta}$ of `crisPhi`. -/
def crisBetaLine {K : Type*} [CommRing K] (D : CrystallineFrobeniusModule K) :
    Submodule K (Fin 2 → K) := eigenSubmodule (crisPhi D) D.beta
/-- One-dimensional Hodge filtration submodule $\mathrm{Fil}^0 D = K \cdot v_{\mathrm{Hodge}}$. -/
def hodgeFiltration {K : Type*} [CommRing K] (D : CrystallineFrobeniusModule K) :
    Submodule K (Fin 2 → K) := Submodule.span K {D.hodgeVec}
/-- Hodge transversality $\mathrm{Fil}^0 D \cap D_\beta = \perp$. -/
def IsHodgeTransverse {K : Type*} [CommRing K] (D : CrystallineFrobeniusModule K) : Prop :=
  hodgeFiltration D ⊓ crisBetaLine D = ⊥
/-- For $\alpha \ne \beta$ over a field, $x \in D_\beta \iff x_0 = 0$. -/
theorem mem_crisBetaLine_iff_zero_coord {K : Type*} [Field K] {D : CrystallineFrobeniusModule K}
    (hNe : D.alpha ≠ D.beta) (x : Fin 2 → K) : x ∈ crisBetaLine D ↔ x 0 = 0 := by
  rw [crisBetaLine, mem_eigenSubmodule_iff]
  refine ⟨fun hEq => ?_, fun hx0 => funext fun i => ?_⟩
  · have h0 := congr_fun hEq 0
    simp only [crisPhi_apply_zero, Pi.smul_apply, smul_eq_mul] at h0
    have hsub : (D.alpha - D.beta) * x 0 = 0 := by rw [sub_mul, sub_eq_zero.mpr h0]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hNe)
  · fin_cases i
    · change D.alpha * x 0 = D.beta * x 0
      rw [hx0, mul_zero, mul_zero]
    · rfl
private theorem mem_crisAlphaLine_iff_one_coord {K : Type*} [Field K]
    {D : CrystallineFrobeniusModule K} (hNe : D.alpha ≠ D.beta) (x : Fin 2 → K) :
    x ∈ crisAlphaLine D ↔ x 1 = 0 := by
  rw [crisAlphaLine, mem_eigenSubmodule_iff]
  refine ⟨fun hEq => ?_, fun hx1 => funext fun i => ?_⟩
  · have h1 := congr_fun hEq 1
    simp only [crisPhi_apply_one, Pi.smul_apply, smul_eq_mul] at h1
    have hsub : (D.beta - D.alpha) * x 1 = 0 := by rw [sub_mul, sub_eq_zero.mpr h1]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hNe.symm)
  · fin_cases i
    · rfl
    · change D.beta * x 1 = D.alpha * x 1
      rw [hx1, mul_zero, mul_zero]
/-- Semisimple Frobenius eigenspace decomposition `IsCompl (crisAlphaLine D) (crisBetaLine D)`. -/
theorem isCompl_crisAlphaLine_crisBetaLine {K : Type*} [Field K]
    {D : CrystallineFrobeniusModule K} (hNe : D.alpha ≠ D.beta) :
    IsCompl (crisAlphaLine D) (crisBetaLine D) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, Submodule.eq_bot_iff, Submodule.eq_top_iff']
  refine ⟨fun x hx => funext fun i => ?_, fun x => ?_⟩
  · fin_cases i
    · exact (mem_crisBetaLine_iff_zero_coord hNe x).mp hx.2
    · exact (mem_crisAlphaLine_iff_one_coord hNe x).mp hx.1
  · have hsum : (![x 0, 0] : Fin 2 → K) + ![0, x 1] = x := funext fun i => by
      fin_cases i
      · exact add_zero (x 0)
      · exact zero_add (x 1)
    rw [← hsum]
    exact Submodule.add_mem_sup ((mem_crisAlphaLine_iff_one_coord hNe _).mpr rfl)
      ((mem_crisBetaLine_iff_zero_coord hNe _).mpr rfl)
private theorem isHodgeTransverse_of_alpha_coord_ne_zero {K : Type*} [Field K]
    {D : CrystallineFrobeniusModule K} (hNe : D.alpha ≠ D.beta) (hv0 : D.hodgeVec 0 ≠ 0) :
    IsHodgeTransverse D := by
  rw [IsHodgeTransverse, Submodule.eq_bot_iff]
  intro x hx
  rcases Submodule.mem_span_singleton.mp hx.1 with ⟨c, rfl⟩
  have hx0 : c * D.hodgeVec 0 = 0 := (mem_crisBetaLine_iff_zero_coord hNe _).mp hx.2
  rw [(mul_eq_zero.mp hx0).resolve_right hv0, zero_smul]
/-- Coordinate equivalence `IsHodgeTransverse D ↔ D.hodgeVec 0 ≠ 0` when $\alpha \ne \beta$ and
$v_{\mathrm{Hodge}} \ne 0$. -/
theorem isHodgeTransverse_iff_alpha_coord_ne_zero {K : Type*} [Field K]
    {D : CrystallineFrobeniusModule K} (hNe : D.alpha ≠ D.beta) (hvNe : D.hodgeVec ≠ 0) :
    IsHodgeTransverse D ↔ D.hodgeVec 0 ≠ 0 := by
  refine ⟨fun hTrans hv0 => ?_, isHodgeTransverse_of_alpha_coord_ne_zero hNe⟩
  rw [IsHodgeTransverse, Submodule.eq_bot_iff] at hTrans
  exact hvNe (hTrans D.hodgeVec ⟨Submodule.subset_span (Set.mem_singleton D.hodgeVec),
    (mem_crisBetaLine_iff_zero_coord hNe D.hodgeVec).mpr hv0⟩)
/-- Canonical composite map $D_\beta \hookrightarrow D \twoheadrightarrow D / \mathrm{Fil}^0 D$. -/
def betaToTangentQuotient {K : Type*} [CommRing K] (D : CrystallineFrobeniusModule K) :
    ↥(crisBetaLine D) →ₗ[K] ((Fin 2 → K) ⧸ hodgeFiltration D) :=
  (hodgeFiltration D).mkQ.comp (crisBetaLine D).subtype
private theorem tangent_quotient_beta_decomp {K : Type*} [Field K]
    {D : CrystallineFrobeniusModule K} (hv0 : D.hodgeVec 0 ≠ 0) (x : Fin 2 → K) :
    Submodule.Quotient.mk (p := hodgeFiltration D)
      (![0, x 1 - (D.hodgeVec 1 / D.hodgeVec 0) * x 0] : Fin 2 → K) =
        Submodule.Quotient.mk x := by
  rw [Submodule.Quotient.eq, hodgeFiltration, Submodule.mem_span_singleton]
  refine ⟨-(x 0 / D.hodgeVec 0), funext fun i => ?_⟩
  fin_cases i
  · change -(x 0 / D.hodgeVec 0) * D.hodgeVec 0 = 0 - x 0
    field_simp [hv0]
    ring
  · change -(x 0 / D.hodgeVec 0) * D.hodgeVec 1 =
      (x 1 - D.hodgeVec 1 / D.hodgeVec 0 * x 0) - x 1
    field_simp [hv0]
    ring
/-- Loeffler–Zerbes / Perrin–Riou quotient equivalence: when $\alpha \ne \beta$ and
$v_{\mathrm{Hodge}} \ne 0$, `betaToTangentQuotient D` is bijective iff `IsHodgeTransverse D`. -/
theorem betaToTangentQuotient_bijective_iff {K : Type*} [Field K]
    {D : CrystallineFrobeniusModule K} (hNe : D.alpha ≠ D.beta) (hvNe : D.hodgeVec ≠ 0) :
    Function.Bijective (betaToTangentQuotient D) ↔ IsHodgeTransverse D := by
  refine ⟨fun hBij => ?_, fun hTrans => ?_⟩
  · rw [IsHodgeTransverse, Submodule.eq_bot_iff]
    intro x hx
    have hzero : betaToTangentQuotient D ⟨x, hx.2⟩ = 0 :=
      (Submodule.Quotient.mk_eq_zero (hodgeFiltration D)).mpr hx.1
    have hker : (⟨x, hx.2⟩ : ↥(crisBetaLine D)) = 0 := hBij.1 (by rw [hzero, map_zero])
    exact congr_arg Subtype.val hker
  · have hv0 := (isHodgeTransverse_iff_alpha_coord_ne_zero hNe hvNe).mp hTrans
    refine ⟨?_, fun q => ?_⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro y hy
      have hbot : hodgeFiltration D ⊓ crisBetaLine D = ⊥ := hTrans
      rw [Submodule.eq_bot_iff] at hbot
      exact Subtype.ext (hbot y.val ⟨(Submodule.Quotient.mk_eq_zero _).mp hy, y.property⟩)
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (hodgeFiltration D) q
      exact ⟨⟨![0, x 1 - (D.hodgeVec 1 / D.hodgeVec 0) * x 0],
        (mem_crisBetaLine_iff_zero_coord hNe _).mpr rfl⟩, tangent_quotient_beta_decomp hv0 x⟩
/-- Perrin–Riou quotient projection $D / \mathrm{Fil}^0 D \xrightarrow{\sim} D_\beta$ inverting
`betaToTangentQuotient` under `IsHodgeTransverse D`. -/
def perrinRiouQuotientEquiv {K : Type*} [Field K] (D : CrystallineFrobeniusModule K)
    (hNe : D.alpha ≠ D.beta) (hvNe : D.hodgeVec ≠ 0) (hTrans : IsHodgeTransverse D) :
    ((Fin 2 → K) ⧸ hodgeFiltration D) ≃ₗ[K] ↥(crisBetaLine D) :=
  (LinearEquiv.ofBijective (betaToTangentQuotient D)
    ((betaToTangentQuotient_bijective_iff hNe hvNe).mpr hTrans)).symm
/-- Explicit coordinate formula for `perrinRiouQuotientEquiv` on `[x]`. -/
theorem perrinRiouQuotientEquiv_mk_coe {K : Type*} [Field K] (D : CrystallineFrobeniusModule K)
    (hNe : D.alpha ≠ D.beta) (hvNe : D.hodgeVec ≠ 0) (hTrans : IsHodgeTransverse D)
    (x : Fin 2 → K) :
    (perrinRiouQuotientEquiv D hNe hvNe hTrans (Submodule.Quotient.mk x) : Fin 2 → K) =
      ![0, x 1 - (D.hodgeVec 1 / D.hodgeVec 0) * x 0] := by
  have hv0 := (isHodgeTransverse_iff_alpha_coord_ne_zero hNe hvNe).mp hTrans
  let w : ↥(crisBetaLine D) := ⟨![0, x 1 - (D.hodgeVec 1 / D.hodgeVec 0) * x 0],
    (mem_crisBetaLine_iff_zero_coord hNe _).mpr rfl⟩
  have heq : perrinRiouQuotientEquiv D hNe hvNe hTrans (Submodule.Quotient.mk x) = w := by
    rw [← tangent_quotient_beta_decomp hv0 x]
    exact (LinearEquiv.ofBijective (betaToTangentQuotient D)
      ((betaToTangentQuotient_bijective_iff hNe hvNe).mpr hTrans)).symm_apply_apply w
  exact congr_arg Subtype.val heq
/-- Standard crystalline bilinear pairing $\langle x, y \rangle_{\mathrm{cris}} = x_0 y_0 + x_1 y_1$
on $K^2$. -/
def crisPairing {K : Type*} [CommRing K] (x y : Fin 2 → K) : K := x 0 * y 0 + x 1 * y 1
/-- Canonical covector $\eta_{\mathrm{Fil}} = (-v_1, v_0)$ spanning $(\mathrm{Fil}^0 D)^\perp$. -/
def hodgeAnnihilator {K : Type*} [CommRing K] (D : CrystallineFrobeniusModule K) : Fin 2 → K :=
  ![-D.hodgeVec 1, D.hodgeVec 0]
/-- Orthogonality $\langle \eta_{\mathrm{Fil}}, v_{\mathrm{Hodge}} \rangle_{\mathrm{cris}} = 0$. -/
@[scoped simp] theorem crisPairing_hodgeAnnihilator_hodgeVec {K : Type*} [CommRing K]
    (D : CrystallineFrobeniusModule K) : crisPairing (hodgeAnnihilator D) D.hodgeVec = 0 := by
  change -D.hodgeVec 1 * D.hodgeVec 0 + D.hodgeVec 0 * D.hodgeVec 1 = 0
  ring
/-- Normalized Kato–Loeffler–Zerbes $\beta$-slope regulator functional modulo $\mathrm{Fil}^0 D$. -/
def normalizedBetaRegulator {K : Type*} [Field K] (D : CrystallineFrobeniusModule K) :
    (Fin 2 → K) →ₗ[K] K where
  toFun z := crisPairing (hodgeAnnihilator D) z / D.hodgeVec 0
  map_add' z₁ z₂ := (congrArg (· / D.hodgeVec 0)
    ((congrArg₂ (· + ·) (mul_add _ (z₁ 0) (z₂ 0)) (mul_add _ (z₁ 1) (z₂ 1))).trans
      (add_add_add_comm _ _ _ _))).trans (add_div _ _ _)
  map_smul' c z := (congrArg (· / D.hodgeVec 0)
    ((congrArg₂ (· + ·) (mul_left_comm _ c (z 0)) (mul_left_comm _ c (z 1))).trans
      (mul_add c _ _).symm)).trans (mul_div_assoc c _ _)
/-- Kato $\exp^*$-regulator match along $D_\beta$: under `IsHodgeTransverse D`,
`normalizedBetaRegulator D` vanishes on $\mathrm{Fil}^0 D$ period multiples and evaluates on
$t \cdot v_{\mathrm{Hodge}} + (0, L_{p,\beta})$ to `interpolatedPadicL`. -/
theorem kato_regulator_matches_padicL {K : Type*} [Field K] {m : ℕ}
    {D : CrystallineFrobeniusModule K} (hNe : D.alpha ≠ D.beta) (hvNe : D.hodgeVec ≠ 0)
    (hTrans : IsHodgeTransverse D) (t χp algLVal : K) (j : Fin (m + 1)) :
    normalizedBetaRegulator D
        (t • D.hodgeVec + ![0, interpolatedPadicL D.beta χp D.primeBase j algLVal]) =
      interpolatedPadicL D.beta χp D.primeBase j algLVal := by
  have hv0 := (isHodgeTransverse_iff_alpha_coord_ne_zero hNe hvNe).mp hTrans
  rw [map_add, map_smul]
  have hvan : normalizedBetaRegulator D D.hodgeVec = 0 := by
    change crisPairing (hodgeAnnihilator D) D.hodgeVec / D.hodgeVec 0 = 0
    rw [crisPairing_hodgeAnnihilator_hodgeVec, zero_div]
  have hp : crisPairing (hodgeAnnihilator D)
      ![0, interpolatedPadicL D.beta χp D.primeBase j algLVal] =
      D.hodgeVec 0 * interpolatedPadicL D.beta χp D.primeBase j algLVal := by
    simp only [crisPairing, hodgeAnnihilator, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hvan, smul_zero, zero_add]
  change crisPairing (hodgeAnnihilator D)
      ![0, interpolatedPadicL D.beta χp D.primeBase j algLVal] / D.hodgeVec 0 = _
  rw [hp]
  exact mul_div_cancel_left₀ _ hv0
/-- Agreement between `normalizedBetaRegulator` and the second coordinate of
`perrinRiouQuotientEquiv`. -/
theorem normalizedBetaRegulator_eq_perrinRiou_coord {K : Type*} [Field K]
    (D : CrystallineFrobeniusModule K) (hNe : D.alpha ≠ D.beta) (hvNe : D.hodgeVec ≠ 0)
    (hTrans : IsHodgeTransverse D) (z : Fin 2 → K) :
    normalizedBetaRegulator D z =
      (perrinRiouQuotientEquiv D hNe hvNe hTrans (Submodule.Quotient.mk z) : Fin 2 → K) 1 := by
  have hv0 := (isHodgeTransverse_iff_alpha_coord_ne_zero hNe hvNe).mp hTrans
  rw [perrinRiouQuotientEquiv_mk_coe]
  change (-D.hodgeVec 1 * z 0 + D.hodgeVec 0 * z 1) / D.hodgeVec 0 =
    z 1 - D.hodgeVec 1 / D.hodgeVec 0 * z 0
  field_simp [hv0]
  ring

/-! ### Part 8: Synthesis with Stevens Control and Amice–Vélu–Vishik Mellin Interpolation -/

/-- Canonical Stevens modular-symbol extension packaged from a `HeckeMomentOperator`. -/
def stevensExtensionOfHecke {R : Type*} [CommRing R] {m : ℕ} (H : HeckeMomentOperator R m) :
    PollackModsymCtl.ModSymExtension R (PollackModsymCtl.DistMoment R)
      (PollackModsymCtl.SymPolyMoment m R) :=
  ⟨PollackModsymCtl.specializeRho m R, polyMomentLift R m, H.upOver, H.upClassical⟩
private theorem specializeRho_eq_rhoWeight (R : Type*) [CommRing R] (m : ℕ) :
    PollackModsymCtl.specializeRho m R = rhoWeight R m :=
  LinearMap.ext fun Φ => funext fun j => PollackModsymCtl.specializeRho_apply Φ j
/-- Every $\Theta_{m+1}$-compatible `HeckeMomentOperator` induces a compatible Stevens extension. -/
theorem isCompatibleExtension_stevensOfHecke {R : Type*} [CommRing R] {m : ℕ}
    {H : HeckeMomentOperator R m} (hCompat : IsThetaCompatible H) :
    PollackModsymCtl.IsCompatibleExtension (stevensExtensionOfHecke H) := by
  rw [PollackModsymCtl.isCompatibleExtension_iff]
  have hrho : (stevensExtensionOfHecke H).rho = rhoWeight R m := specializeRho_eq_rhoWeight R m
  have hsec : (stevensExtensionOfHecke H).sectionMap = polyMomentLift R m := rfl
  have hupD : (stevensExtensionOfHecke H).upDist = H.upOver := rfl
  have hupC : (stevensExtensionOfHecke H).upClass = H.upClassical := rfl
  rw [hrho, hsec, hupD, hupC]
  exact ⟨LinearMap.ext (rhoWeight_polyMomentLift m), hCompat.1⟩
/-- Amice–Vélu–Vishik Mellin evaluation on the unique critical-slope Pollack–Stevens lift equals
`interpolatedPadicL`. -/
theorem amiceVeluEval_criticalSlopeLift_eq_padicL {K ι : Type*} [Field K] [CharZero K] [Finite ι]
    {m : ℕ} (H : HeckeMomentOperator K m) (hCompat : IsThetaCompatible H) (β χp : K) (p : ℕ)
    (bOver : Module.Basis ι K ↥(overconvergentEigen H β))
    (bClass : Module.Basis ι K ↥(classicalEigen H β)) (hNonCrit : IsNonThetaCritical H β)
    (φ₀ : ↥(classicalEigen H β)) (j : Fin (m + 1)) :
    PollackModsymCtl.amiceVeluEval p j.val β⁻¹ χp
        ((criticalSlopeBasisEquiv H hCompat β bOver bClass hNonCrit).symm φ₀).val =
      interpolatedPadicL β χp p j (φ₀.val j) := by
  set Φ := (criticalSlopeBasisEquiv H hCompat β bOver bClass hNonCrit).symm φ₀
  rw [PollackModsymCtl.amiceVeluEval_eq_classical_moment p m β⁻¹ χp Φ.val j,
    PollackModsymCtl.eulerFactorOne_def, PollackModsymCtl.specializeRho_apply]
  have hspec : rhoRestrictEigen H hCompat β Φ = φ₀ := by
    rw [← criticalSlopeBasisEquiv_apply H hCompat β bOver bClass hNonCrit]
    exact (criticalSlopeBasisEquiv H hCompat β bOver bClass hNonCrit).apply_symm_apply φ₀
  have hj : Φ.val j.val = φ₀.val j := congr_fun (congr_arg Subtype.val hspec) j
  rw [hj]
  rfl
/-- Kato–Loeffler–Zerbes crystalline $\beta$-regulator evaluates the Amice–Vélu–Vishik Mellin value
of the critical-slope lift to `interpolatedPadicL` modulo $\mathrm{Fil}^0 D$. -/
theorem kato_regulator_matches_amiceVelu_lift {K ι : Type*} [Field K] [CharZero K] [Finite ι]
    {m : ℕ} {D : CrystallineFrobeniusModule K} (hNe : D.alpha ≠ D.beta) (hvNe : D.hodgeVec ≠ 0)
    (hTrans : IsHodgeTransverse D) (H : HeckeMomentOperator K m) (hCompat : IsThetaCompatible H)
    (bOver : Module.Basis ι K ↥(overconvergentEigen H D.beta))
    (bClass : Module.Basis ι K ↥(classicalEigen H D.beta)) (hNonCrit : IsNonThetaCritical H D.beta)
    (φ₀ : ↥(classicalEigen H D.beta)) (t χp : K) (j : Fin (m + 1)) :
    normalizedBetaRegulator D (t • D.hodgeVec + ![0, PollackModsymCtl.amiceVeluEval D.primeBase
      j.val D.beta⁻¹ χp ((criticalSlopeBasisEquiv H hCompat D.beta bOver bClass hNonCrit).symm
        φ₀).val]) = interpolatedPadicL D.beta χp D.primeBase j (φ₀.val j) := by
  rw [amiceVeluEval_criticalSlopeLift_eq_padicL,
    kato_regulator_matches_padicL hNe hvNe hTrans t χp (φ₀.val j) j]

end

end PaperLib.NumberTheory.EulerSystems.CriticalSlopePad
