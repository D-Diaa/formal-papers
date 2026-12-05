module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fundamental `SL_{k^2}^3`-Invariants of Order-3 Tensors

This module develops the natural action of `SL_n(R) × SL_n(R) × SL_n(R)` on order-3 tensors
`(Fin 3 → Fin n) → R` over an arbitrary commutative ring `R`, the corresponding notion of
pointwise `SL_n(R)^3`-invariant multivariate polynomials (which agrees with formal polynomial
invariance over infinite domains, or universally when checked after base change to every
commutative ring `R`), and a self-contained elementary proof under standard Lean axioms of the
existence of a nonzero homogeneous `SL_{k^2}(K)^3`-invariant polynomial of degree `k^3` over every
field `K` of characteristic `0` (in fact arising from an integral polynomial over `ℤ` that is
universally `SL_{k^2}(R)^3`-invariant over every commutative ring `R`).

This reproduces the existence of the Bürgisser–Ikenmeyer (2017) fundamental invariant `F_k`
without representation-theoretic classification machinery, using a finite group-algebra transpose
identity on the symmetric group of the discrete cube `Fin k × Fin k × Fin k`.

## Main declarations

- `RepresentationTheory.slCubeAction`, `RepresentationTheory.slCubeAction_def`,
  `RepresentationTheory.slCubeAction_apply`, `RepresentationTheory.slCubeAction_one`,
  `RepresentationTheory.slCubeAction_mul`, `RepresentationTheory.slCubeAction_zero`,
  `RepresentationTheory.slCubeAction_add`, `RepresentationTheory.slCubeAction_smul`,
  `RepresentationTheory.slCubeAction_diag`: left action of `SL_n(R)^3` on order-3 tensors
  `(Fin 3 → Fin n) → R`.
- `RepresentationTheory.IsSLCubeInvariant`, `RepresentationTheory.isSLCubeInvariant_def`,
  `RepresentationTheory.isSLCubeInvariant_iff`: invariance predicate for polynomials in
  `MvPolynomial (Fin 3 → Fin n) R` together with ring-closure lemmas.
- `RepresentationTheory.sum_conj_anti_symm_anti_eq`: elementary symmetric-group transpose identity
  relating conjugacy sums of `anti H * symm R * anti H` and `anti R * symm H * anti R`.
- `RepresentationTheory.exists_nonzero_slCube_invariant_int`: existence of a nonzero homogeneous
  polynomial of degree `k^3` in `MvPolynomial (Fin 3 → Fin (k ^ 2)) ℤ` whose base change to any
  commutative ring `R` is `SL_{k^2}(R)^3`-invariant.
- `RepresentationTheory.exists_nonzero_slCube_invariant`: existence of a nonzero homogeneous
  `SL_{k^2}(K)^3`-invariant polynomial of degree `k^3` over any field `K` of characteristic `0`.
- `RepresentationTheory.isSLCubeInvariant_X_zero`,
  `RepresentationTheory.exists_nonzero_slCube_invariant_one`,
  `RepresentationTheory.exists_nonzero_slCube_invariant_two_rat`: concrete witnesses for `k = 1`
  and `k = 2`.
-/

public section

namespace RepresentationTheory

open scoped BigOperators

/-! ### Action of `SL_n^3` on order-3 tensors -/

section SLAction

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Natural left action of `SL_n(R) × SL_n(R) × SL_n(R)` on order-3 tensors
`T : (Fin 3 → Fin n) → R`, contracting each tensor mode with the corresponding matrix. -/
def slCubeAction (g : Fin 3 → Matrix.SpecialLinearGroup (Fin n) R)
    (T : (Fin 3 → Fin n) → R) : (Fin 3 → Fin n) → R :=
  fun x ↦ ∑ y : Fin 3 → Fin n, (∏ j : Fin 3, (g j).1 (x j) (y j)) * T y

/-- Definitional unfolding of `slCubeAction`. -/
theorem slCubeAction_def (g : Fin 3 → Matrix.SpecialLinearGroup (Fin n) R)
    (T : (Fin 3 → Fin n) → R) :
    slCubeAction g T =
      fun x ↦ ∑ y : Fin 3 → Fin n, (∏ j : Fin 3, (g j).1 (x j) (y j)) * T y := by
  rfl

/-- Evaluation of `slCubeAction` at a multi-index. -/
@[simp, grind =]
theorem slCubeAction_apply (g : Fin 3 → Matrix.SpecialLinearGroup (Fin n) R)
    (T : (Fin 3 → Fin n) → R) (x : Fin 3 → Fin n) :
    slCubeAction g T x =
      ∑ y : Fin 3 → Fin n, (∏ j : Fin 3, (g j).1 (x j) (y j)) * T y := by
  rfl

/-- Action of a triple of diagonal matrices in `SL_n(R)^3` scales each tensor entry by the
product of the three corresponding diagonal entries. -/
theorem slCubeAction_diag (g : Fin 3 → Matrix.SpecialLinearGroup (Fin n) R)
    (d : Fin 3 → Fin n → R) (hd : ∀ j : Fin 3, (g j).1 = Matrix.diagonal (d j))
    (T : (Fin 3 → Fin n) → R) (x : Fin 3 → Fin n) :
    slCubeAction g T x = (∏ j : Fin 3, d j (x j)) * T x := by
  rw [slCubeAction_apply, Finset.sum_eq_single x]
  · simp [hd]
  · intro y _ hyx
    have hne : ∃ j : Fin 3, x j ≠ y j := by
      by_contra h; push Not at h; exact hyx (funext fun j ↦ (h j).symm)
    rcases hne with ⟨j, hj⟩
    have hprod : (∏ i : Fin 3, (g i).1 (x i) (y i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hd j, hj])
    rw [hprod, zero_mul]
  · simp

/-- The identity triple in `SL_n(R)^3` acts trivially on order-3 tensors. -/
@[simp]
theorem slCubeAction_one (T : (Fin 3 → Fin n) → R) :
    slCubeAction (1 : Fin 3 → Matrix.SpecialLinearGroup (Fin n) R) T = T := by
  ext x
  simpa using slCubeAction_diag (1 : Fin 3 → Matrix.SpecialLinearGroup (Fin n) R)
    (fun _ _ ↦ 1) (fun _ ↦ by simp [Matrix.diagonal_one]) T x

/-- `slCubeAction` is a left group action of `SL_n(R)^3`. -/
theorem slCubeAction_mul (g h : Fin 3 → Matrix.SpecialLinearGroup (Fin n) R)
    (T : (Fin 3 → Fin n) → R) :
    slCubeAction (g * h) T = slCubeAction g (slCubeAction h T) := by
  ext x
  simp only [slCubeAction_apply, Pi.mul_apply, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply]
  calc
    ∑ y : Fin 3 → Fin n, (∏ j : Fin 3, ∑ z : Fin n, (g j).1 (x j) z * (h j).1 z (y j)) * T y
      = ∑ y : Fin 3 → Fin n,
          (∑ z : Fin 3 → Fin n, ∏ j : Fin 3, (g j).1 (x j) (z j) * (h j).1 (z j) (y j)) * T y :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [Fintype.prod_sum]
    _ = ∑ z : Fin 3 → Fin n,
          (∏ j : Fin 3, (g j).1 (x j) (z j)) *
            ∑ y : Fin 3 → Fin n, (∏ j : Fin 3, (h j).1 (z j) (y j)) * T y := by
        simp_rw [Finset.sum_mul, Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm

/-- `slCubeAction` preserves the zero tensor. -/
@[simp]
theorem slCubeAction_zero (g : Fin 3 → Matrix.SpecialLinearGroup (Fin n) R) :
    slCubeAction g (0 : (Fin 3 → Fin n) → R) = 0 := by ext x; simp [slCubeAction_apply]

/-- `slCubeAction` is additive in the tensor argument. -/
theorem slCubeAction_add (g : Fin 3 → Matrix.SpecialLinearGroup (Fin n) R)
    (T₁ T₂ : (Fin 3 → Fin n) → R) :
    slCubeAction g (T₁ + T₂) = slCubeAction g T₁ + slCubeAction g T₂ := by
  ext x; simp [slCubeAction_apply, mul_add, Finset.sum_add_distrib]

/-- `slCubeAction` is `R`-homogeneous in the tensor argument. -/
theorem slCubeAction_smul (g : Fin 3 → Matrix.SpecialLinearGroup (Fin n) R)
    (c : R) (T : (Fin 3 → Fin n) → R) :
    slCubeAction g (c • T) = c • slCubeAction g T := by
  ext x; simp only [slCubeAction_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### `SL_n^3`-invariant polynomials -/

/-- A multivariate polynomial `f` on order-3 tensors is pointwise `SL_n(R)^3`-invariant if its
evaluation is preserved by `slCubeAction g` for all `g : Fin 3 → SL_n(R)`. Over an infinite
integral domain (or when asserted universally after base change to every commutative ring `R`,
as in `exists_nonzero_slCube_invariant_int`), this coincides with formal polynomial invariance;
over a fixed finite ring it is strictly weaker than formal invariance in the polynomial ring. -/
def IsSLCubeInvariant (f : MvPolynomial (Fin 3 → Fin n) R) : Prop :=
  ∀ (g : Fin 3 → Matrix.SpecialLinearGroup (Fin n) R) (T : (Fin 3 → Fin n) → R),
    MvPolynomial.eval (slCubeAction g T) f = MvPolynomial.eval T f

/-- Definitional unfolding of `IsSLCubeInvariant`. -/
theorem isSLCubeInvariant_def (f : MvPolynomial (Fin 3 → Fin n) R) :
    IsSLCubeInvariant f =
      (∀ (g : Fin 3 → Matrix.SpecialLinearGroup (Fin n) R) (T : (Fin 3 → Fin n) → R),
        MvPolynomial.eval (slCubeAction g T) f = MvPolynomial.eval T f) := by rfl

/-- Characterization of `IsSLCubeInvariant`. -/
theorem isSLCubeInvariant_iff (f : MvPolynomial (Fin 3 → Fin n) R) :
    IsSLCubeInvariant f ↔
      ∀ (g : Fin 3 → Matrix.SpecialLinearGroup (Fin n) R) (T : (Fin 3 → Fin n) → R),
        MvPolynomial.eval (slCubeAction g T) f = MvPolynomial.eval T f := by rfl

/-- Constant polynomials are `SL_n(R)^3`-invariant. -/
theorem isSLCubeInvariant_C (c : R) :
    IsSLCubeInvariant (MvPolynomial.C c : MvPolynomial (Fin 3 → Fin n) R) := fun _ _ ↦ by simp

/-- The zero polynomial is `SL_n(R)^3`-invariant. -/
theorem isSLCubeInvariant_zero :
    IsSLCubeInvariant (0 : MvPolynomial (Fin 3 → Fin n) R) := fun _ _ ↦ by simp

/-- The constant polynomial `1` is `SL_n(R)^3`-invariant. -/
theorem isSLCubeInvariant_one :
    IsSLCubeInvariant (1 : MvPolynomial (Fin 3 → Fin n) R) := fun _ _ ↦ by simp

/-- Sums of `SL_n(R)^3`-invariant polynomials are `SL_n(R)^3`-invariant. -/
theorem IsSLCubeInvariant.add {f₁ f₂ : MvPolynomial (Fin 3 → Fin n) R}
    (h₁ : IsSLCubeInvariant f₁) (h₂ : IsSLCubeInvariant f₂) :
    IsSLCubeInvariant (f₁ + f₂) := fun g T ↦ by simp [h₁ g T, h₂ g T]

/-- Negations of `SL_n(R)^3`-invariant polynomials are `SL_n(R)^3`-invariant. -/
theorem IsSLCubeInvariant.neg {f : MvPolynomial (Fin 3 → Fin n) R} (hf : IsSLCubeInvariant f) :
    IsSLCubeInvariant (-f) := fun g T ↦ by simp [hf g T]

/-- Differences of `SL_n(R)^3`-invariant polynomials are `SL_n(R)^3`-invariant. -/
theorem IsSLCubeInvariant.sub {f₁ f₂ : MvPolynomial (Fin 3 → Fin n) R}
    (h₁ : IsSLCubeInvariant f₁) (h₂ : IsSLCubeInvariant f₂) :
    IsSLCubeInvariant (f₁ - f₂) := fun g T ↦ by simp [h₁ g T, h₂ g T]

/-- Products of `SL_n(R)^3`-invariant polynomials are `SL_n(R)^3`-invariant. -/
theorem IsSLCubeInvariant.mul {f₁ f₂ : MvPolynomial (Fin 3 → Fin n) R}
    (h₁ : IsSLCubeInvariant f₁) (h₂ : IsSLCubeInvariant f₂) :
    IsSLCubeInvariant (f₁ * f₂) := fun g T ↦ by simp [h₁ g T, h₂ g T]

/-- Scalar multiples of `SL_n(R)^3`-invariant polynomials are `SL_n(R)^3`-invariant. -/
theorem IsSLCubeInvariant.smul (c : R) {f : MvPolynomial (Fin 3 → Fin n) R}
    (hf : IsSLCubeInvariant f) :
    IsSLCubeInvariant (c • f) := fun g T ↦ by simp [hf g T]

/-- Powers of `SL_n(R)^3`-invariant polynomials are `SL_n(R)^3`-invariant. -/
theorem IsSLCubeInvariant.pow {f : MvPolynomial (Fin 3 → Fin n) R}
    (hf : IsSLCubeInvariant f) (m : ℕ) :
    IsSLCubeInvariant (f ^ m) := fun g T ↦ by simp [hf g T]

end SLAction

/-- Base case `k = 1`: the single coordinate `X (fun _ ↦ 0)` is `SL_1(R)^3`-invariant over every
commutative ring `R`. -/
theorem isSLCubeInvariant_X_zero {R : Type*} [CommRing R] :
    IsSLCubeInvariant
      (MvPolynomial.X (fun _ : Fin 3 ↦ (0 : Fin 1)) : MvPolynomial (Fin 3 → Fin 1) R) := by
  intro g T
  simp only [MvPolynomial.eval_X, slCubeAction_apply]
  rw [Finset.sum_eq_single (fun _ : Fin 3 ↦ (0 : Fin 1))]
  · have hdet : ∀ j : Fin 3, (g j).1 0 0 = 1 := fun j ↦ by
      simpa [Matrix.det_fin_one] using (g j).2
    simp [hdet]
  · intro y _ hy; exact absurd (funext fun j ↦ Subsingleton.elim _ _) hy
  · simp

/-- Explicit `k = 1` witness over any nontrivial commutative ring `R`. -/
theorem exists_nonzero_slCube_invariant_one {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ f : MvPolynomial (Fin 3 → Fin (1 ^ 2)) R,
      f ≠ 0 ∧ f.IsHomogeneous (1 ^ 3) ∧ IsSLCubeInvariant f := by
  refine ⟨MvPolynomial.X (fun _ : Fin 3 ↦ (0 : Fin 1)), MvPolynomial.X_ne_zero _, ?_,
    isSLCubeInvariant_X_zero⟩
  simpa using (MvPolynomial.isHomogeneous_X R (fun _ : Fin 3 ↦ (0 : Fin 1)))

/-! ### Finite group-algebra convolution and transpose identity -/

private theorem sum_ite_mem {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℚ) : (∑ x : α, if p x then f x else 0) = ∑ x : Subtype p, f x.1 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter p)
    (fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))) f

private def starFn {G : Type*} [Group G] (f : G → ℚ) : G → ℚ := fun x ↦ f x⁻¹

private def tr {G : Type*} [One G] (f : G → ℚ) : ℚ := f 1

private theorem tr_smul {G : Type*} [One G] (c : ℚ) (f : G → ℚ) : tr (c • f) = c * tr f := rfl

section GroupAlg

variable {G : Type*} [Group G] [Fintype G]

private def conv (f g : G → ℚ) : G → ℚ := fun x ↦ ∑ y : G, f y * g (y⁻¹ * x)

private theorem conv_assoc (f g h : G → ℚ) : conv (conv f g) h = conv f (conv g h) := by
  ext x; simp only [conv, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ ↦
    Fintype.sum_equiv (Equiv.mulLeft z).symm _ _ fun _ ↦ by simp [mul_assoc]

private theorem conv_smul_left (c : ℚ) (f g : G → ℚ) : conv (c • f) g = c • conv f g := by
  ext x; simp only [conv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem conv_smul_right (c : ℚ) (f g : G → ℚ) : conv f (c • g) = c • conv f g := by
  ext x; simp only [conv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem tr_conv_comm (f g : G → ℚ) : tr (conv f g) = tr (conv g f) := by
  simp only [tr, conv, mul_one]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun _ ↦ by simp [mul_comm]

private theorem starFn_conv (f g : G → ℚ) : starFn (conv f g) = conv (starFn g) (starFn f) := by
  ext x; simp only [starFn, conv]
  exact Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun _ ↦ by simp [mul_comm]

private theorem tr_conv_starFn_self_ge_sq_tr (f : G → ℚ) :
    (tr f) ^ 2 ≤ tr (conv (starFn f) f) := by
  have htr : tr (conv (starFn f) f) = ∑ x : G, (f x) ^ 2 := by
    simp only [tr, conv, starFn, mul_one]
    exact Fintype.sum_equiv (Equiv.inv G) _ _ fun _ ↦ by simp [sq]
  rw [htr]
  exact Finset.single_le_sum (f := fun x : G ↦ (f x) ^ 2) (fun x _ ↦ sq_nonneg (f x))
    (Finset.mem_univ (1 : G))

end GroupAlg

private def symm {α : Type*} (H : Subgroup (Equiv.Perm α)) [DecidablePred (· ∈ H)] :
    Equiv.Perm α → ℚ := fun x ↦ if x ∈ H then 1 else 0

private theorem starFn_symm {α : Type*} (H : Subgroup (Equiv.Perm α)) [DecidablePred (· ∈ H)] :
    starFn (symm H) = symm H := by ext x; simp [starFn, symm]

section PermAlg

variable {α : Type*} [Fintype α] [DecidableEq α]

private def sgn (σ : Equiv.Perm α) : ℚ := ((Equiv.Perm.sign σ : ℤ) : ℚ)

private theorem sgn_one : sgn (1 : Equiv.Perm α) = 1 := by simp [sgn]

private theorem sgn_mul (σ τ : Equiv.Perm α) : sgn (σ * τ) = sgn σ * sgn τ := by simp [sgn]

private theorem sgn_inv (σ : Equiv.Perm α) : sgn σ⁻¹ = sgn σ := by simp [sgn]

private theorem sgn_mul_self (σ : Equiv.Perm α) : sgn σ * sgn σ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [sgn, h]

private theorem sgn_conj (g σ : Equiv.Perm α) : sgn (g⁻¹ * σ * g) = sgn σ := by
  rw [sgn_mul, sgn_mul, sgn_inv]
  calc sgn g * sgn σ * sgn g = sgn σ * (sgn g * sgn g) := by ring
    _ = sgn σ := by rw [sgn_mul_self, mul_one]

private def twist (f : Equiv.Perm α → ℚ) : Equiv.Perm α → ℚ := fun x ↦ sgn x * f x

private theorem twist_conv (f g : Equiv.Perm α → ℚ) :
    twist (conv f g) = conv (twist f) (twist g) := by
  ext x; simp only [twist, conv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hs : sgn x = sgn y * sgn (y⁻¹ * x) := by rw [← sgn_mul, mul_inv_cancel_left]
  rw [hs]; ring

private theorem tr_twist (f : Equiv.Perm α → ℚ) : tr (twist f) = tr f := by
  simp [tr, twist, sgn_one]

private theorem twist_smul (c : ℚ) (f : Equiv.Perm α → ℚ) : twist (c • f) = c • twist f := by
  ext x; simp only [twist, Pi.smul_apply, smul_eq_mul]; ring

private theorem twist_twist (f : Equiv.Perm α → ℚ) : twist (twist f) = f := by
  ext x; simp only [twist]; rw [← mul_assoc, sgn_mul_self, one_mul]

private def anti (H : Subgroup (Equiv.Perm α)) [DecidablePred (· ∈ H)] : Equiv.Perm α → ℚ :=
  fun x ↦ if x ∈ H then sgn x else 0

private theorem starFn_anti (H : Subgroup (Equiv.Perm α)) [DecidablePred (· ∈ H)] :
    starFn (anti H) = anti H := by ext x; simp [starFn, anti, sgn_inv]

private theorem twist_symm (H : Subgroup (Equiv.Perm α)) [DecidablePred (· ∈ H)] :
    twist (symm H) = anti H := by ext x; by_cases hx : x ∈ H <;> simp [twist, symm, anti, hx]

private theorem twist_anti (H : Subgroup (Equiv.Perm α)) [DecidablePred (· ∈ H)] :
    twist (anti H) = symm H := by rw [← twist_symm, twist_twist]

private theorem conv_symm_symm (H : Subgroup (Equiv.Perm α)) [DecidablePred (· ∈ H)] :
    conv (symm H) (symm H) = (Fintype.card H : ℚ) • symm H := by
  ext x; simp only [conv, symm, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ H
  · have hsum : (∑ y : Equiv.Perm α,
        (if y ∈ H then (1 : ℚ) else 0) * (if y⁻¹ * x ∈ H then 1 else 0)) =
        ∑ y : Equiv.Perm α, if y ∈ H then (1 : ℚ) else 0 := Finset.sum_congr rfl fun y _ ↦ by
      by_cases hy : y ∈ H
      · simp [hy, H.mul_mem (H.inv_mem hy) hx]
      · simp [hy]
    rw [hsum, ite_eq_left_iff.mpr (fun h ↦ absurd hx h), mul_one]
    simp [Finset.sum_boole, Fintype.card_subtype]
  · have hsum : (∑ y : Equiv.Perm α,
        (if y ∈ H then (1 : ℚ) else 0) * (if y⁻¹ * x ∈ H then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ by
        by_cases hy : y ∈ H
        · simp [hy, show y⁻¹ * x ∉ H from fun h ↦ hx (by simpa using H.mul_mem hy h)]
        · simp [hy]
    rw [hsum, ite_eq_right_iff.mpr (fun h ↦ absurd h hx), mul_zero]

private theorem conv_anti_anti (H : Subgroup (Equiv.Perm α)) [DecidablePred (· ∈ H)] :
    conv (anti H) (anti H) = (Fintype.card H : ℚ) • anti H := by
  simpa [twist_conv, twist_symm, twist_smul] using congrArg twist (conv_symm_symm H)

private def conjSum (π : Equiv.Perm α) : Equiv.Perm α → ℚ :=
  fun x ↦ ∑ g : Equiv.Perm α, if g⁻¹ * π⁻¹ * g = x then 1 else 0

private theorem tr_conv_conjSum (π : Equiv.Perm α) (f : Equiv.Perm α → ℚ) :
    tr (conv (conjSum π) f) = ∑ g : Equiv.Perm α, f (g⁻¹ * π * g) := by
  simp only [tr, conv, conjSum, mul_one, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_eq_single (g⁻¹ * π⁻¹ * g)]
  · simp [mul_assoc]
  · intro _ _ hy; simp [hy.symm]
  · simp

private theorem conv_conjSum_comm (π : Equiv.Perm α) (f : Equiv.Perm α → ℚ) :
    conv (conjSum π) f = conv f (conjSum π) := by
  ext x; simp only [conv, conjSum, Finset.sum_mul, Finset.mul_sum]
  have hL : (∑ y : Equiv.Perm α, ∑ g : Equiv.Perm α,
      (if g⁻¹ * π⁻¹ * g = y then (1 : ℚ) else 0) * f (y⁻¹ * x)) =
      ∑ g : Equiv.Perm α, f (g⁻¹ * π * g * x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.sum_eq_single (g⁻¹ * π⁻¹ * g)]
    · simp [mul_assoc]
    · intro _ _ hy; simp [hy.symm]
    · simp
  have hR : (∑ y : Equiv.Perm α, ∑ g : Equiv.Perm α,
      f y * if g⁻¹ * π⁻¹ * g = y⁻¹ * x then (1 : ℚ) else 0) =
      ∑ g : Equiv.Perm α, f (x * (g⁻¹ * π * g)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.sum_eq_single (x * (g⁻¹ * π * g))]
    · simp [show g⁻¹ * π⁻¹ * g = (x * (g⁻¹ * π * g))⁻¹ * x by group]
    · intro y _ hy
      have hne : g⁻¹ * π⁻¹ * g ≠ y⁻¹ * x := fun heq ↦ hy <| by
        have h1 : x⁻¹ * y = g⁻¹ * π * g := by simpa [mul_assoc] using (congrArg Inv.inv heq).symm
        calc y = x * (x⁻¹ * y) := by group
          _ = x * (g⁻¹ * π * g) := by rw [h1]
      simp [hne]
    · simp
  rw [hL, hR]
  refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun g ↦ ?_
  change f (g⁻¹ * π * g * x) = f (x * ((g * x)⁻¹ * π * (g * x))); congr 1; group

private theorem twist_conjSum (π : Equiv.Perm α) : twist (conjSum π) = sgn π • conjSum π := by
  ext x; simp only [twist, conjSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases h : g⁻¹ * π⁻¹ * g = x
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), mul_one, mul_one, ← h, sgn_conj, sgn_inv]
  · simp [h]

private theorem groupAlgebra_transpose (H R : Subgroup (Equiv.Perm α))
    [DecidablePred (· ∈ H)] [DecidablePred (· ∈ R)] (π : Equiv.Perm α) :
    (Fintype.card R : ℚ) *
      ∑ g : Equiv.Perm α, conv (anti H) (conv (symm R) (anti H)) (g⁻¹ * π * g) =
    (Fintype.card H : ℚ) * sgn π *
      ∑ g : Equiv.Perm α, conv (anti R) (conv (symm H) (anti R)) (g⁻¹ * π * g) := by
  have hcollapse : ∀ (K L : Subgroup (Equiv.Perm α)) [DecidablePred (· ∈ K)]
      [DecidablePred (· ∈ L)],
      ∑ g : Equiv.Perm α, conv (anti K) (conv (symm L) (anti K)) (g⁻¹ * π * g) =
      (Fintype.card K : ℚ) * tr (conv (conjSum π) (conv (anti K) (symm L))) := fun K L _ _ ↦ by
    rw [← tr_conv_conjSum]
    calc
      tr (conv (conjSum π) (conv (anti K) (conv (symm L) (anti K))))
        = tr (conv (conv (conjSum π) (conv (anti K) (symm L))) (anti K)) := by
            simp only [conv_assoc]
      _ = tr (conv (conv (anti K) (conjSum π)) (conv (anti K) (symm L))) := by
            rw [tr_conv_comm]; simp only [conv_assoc]
      _ = tr (conv (conjSum π) (conv (conv (anti K) (anti K)) (symm L))) := by
            rw [← conv_conjSum_comm π (anti K)]; simp only [conv_assoc]
      _ = (Fintype.card K : ℚ) * tr (conv (conjSum π) (conv (anti K) (symm L))) := by
            rw [conv_anti_anti K, conv_smul_left, conv_smul_right, tr_smul]
  have htwist : tr (conv (conjSum π) (conv (anti H) (symm R))) =
      sgn π * tr (conv (conjSum π) (conv (anti R) (symm H))) := by
    calc
      tr (conv (conjSum π) (conv (anti H) (symm R)))
        = tr (twist (conv (conjSum π) (conv (anti H) (symm R)))) := (tr_twist _).symm
      _ = tr (conv (sgn π • conjSum π) (conv (symm H) (anti R))) := by
          rw [twist_conv, twist_conv, twist_conjSum, twist_anti, twist_symm]
      _ = sgn π * tr (conv (conv (conjSum π) (symm H)) (anti R)) := by
          rw [conv_smul_left, tr_smul, conv_assoc]
      _ = sgn π * tr (conv (conv (anti R) (conjSum π)) (symm H)) := by
          rw [tr_conv_comm, conv_assoc]
      _ = sgn π * tr (conv (conjSum π) (conv (anti R) (symm H))) := by
          rw [← conv_conjSum_comm π (anti R), conv_assoc]
  rw [hcollapse H R, hcollapse R H, htwist]; ring

private theorem conv_anti_symm_anti_apply (H R : Subgroup (Equiv.Perm α))
    [DecidablePred (· ∈ H)] [DecidablePred (· ∈ R)] (π : Equiv.Perm α) :
    conv (anti H) (conv (symm R) (anti H)) π =
      ∑ h₁ : H, ∑ h₂ : H, if h₂.1 * π * h₁.1⁻¹ ∈ R then sgn h₁.1 * sgn h₂.1 else 0 := by
  simp only [conv, anti, symm]
  have hstep1 : (∑ x : Equiv.Perm α,
      (if x ∈ H then sgn x else 0) * ∑ y : Equiv.Perm α,
        (if y ∈ R then (1 : ℚ) else 0) *
          if y⁻¹ * (x⁻¹ * π) ∈ H then sgn (y⁻¹ * (x⁻¹ * π)) else 0) =
      ∑ x : H, ∑ z : H, if x.1⁻¹ * π * z.1⁻¹ ∈ R then sgn x.1 * sgn z.1 else 0 := by
    have hx_sub : ∀ x : Equiv.Perm α,
        (if x ∈ H then sgn x else 0) * (∑ y : Equiv.Perm α, (if y ∈ R then (1 : ℚ) else 0) *
          if y⁻¹ * (x⁻¹ * π) ∈ H then sgn (y⁻¹ * (x⁻¹ * π)) else 0) =
        if x ∈ H then sgn x * (∑ y : Equiv.Perm α, (if y ∈ R then (1 : ℚ) else 0) *
          if y⁻¹ * (x⁻¹ * π) ∈ H then sgn (y⁻¹ * (x⁻¹ * π)) else 0) else 0 := fun _ ↦ by
      split_ifs <;> simp
    simp_rw [hx_sub]; rw [sum_ite_mem (· ∈ H)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    have hinner : (∑ y : Equiv.Perm α, sgn x.1 * ((if y ∈ R then (1 : ℚ) else 0) *
          if y⁻¹ * (x.1⁻¹ * π) ∈ H then sgn (y⁻¹ * (x.1⁻¹ * π)) else 0)) =
        ∑ z : Equiv.Perm α,
          if z ∈ H then (if x.1⁻¹ * π * z⁻¹ ∈ R then sgn x.1 * sgn z else 0) else 0 := by
      let e := (Equiv.inv (Equiv.Perm α)).trans (Equiv.mulRight (x.1⁻¹ * π))
      refine Fintype.sum_equiv e _ _ fun y ↦ ?_
      have he : e y = y⁻¹ * (x.1⁻¹ * π) := rfl
      rw [show x.1⁻¹ * π * (e y)⁻¹ = y by rw [he]; group]
      by_cases hz : e y ∈ H
      · by_cases hy : y ∈ R <;> simp [he, hy]
      · simp [he]
    rw [hinner, sum_ite_mem (· ∈ H)]
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₁ _ ↦
    Fintype.sum_equiv (Equiv.inv H) _ _ fun h₂ ↦ by simp [sgn_inv, mul_comm]

/-- Group-algebra transpose identity on a finite symmetric group: for any two subgroups `H`, `R`
of `Equiv.Perm α` and any permutation `π`, the conjugacy-averaged signed incidence sum for
`(H, R)` equals that for `(R, H)` up to `|H| / |R| * sign π`. -/
theorem sum_conj_anti_symm_anti_eq (H R : Subgroup (Equiv.Perm α))
    [DecidablePred (· ∈ H)] [DecidablePred (· ∈ R)] (π : Equiv.Perm α) :
    (Fintype.card R : ℚ) *
      ∑ g : Equiv.Perm α,
        ∑ h₁ : H, ∑ h₂ : H,
          (if h₂.1 * (g⁻¹ * π * g) * h₁.1⁻¹ ∈ R then
            ((Equiv.Perm.sign h₁.1 * Equiv.Perm.sign h₂.1 : ℤ) : ℚ)
          else 0) =
    (Fintype.card H : ℚ) * ((Equiv.Perm.sign π : ℤ) : ℚ) *
      ∑ g : Equiv.Perm α,
        ∑ r₁ : R, ∑ r₂ : R,
          (if r₂.1 * (g⁻¹ * π * g) * r₁.1⁻¹ ∈ H then
            ((Equiv.Perm.sign r₁.1 * Equiv.Perm.sign r₂.1 : ℤ) : ℚ)
          else 0) := by
  have h := groupAlgebra_transpose H R π
  simp_rw [conv_anti_symm_anti_apply] at h
  simpa [sgn] using h

end PermAlg

/-! ### Orbit vectors and triple-sum positivity -/

private def permAct {α β : Type*} (π : Equiv.Perm α) (v : (α → β) → ℚ) : (α → β) → ℚ :=
  fun f ↦ v (f ∘ π)

private theorem permAct_one {α β : Type*} (v : (α → β) → ℚ) :
    permAct (1 : Equiv.Perm α) v = v := by ext f; rfl

private theorem permAct_mul {α β : Type*} (π₁ π₂ : Equiv.Perm α) (v : (α → β) → ℚ) :
    permAct (π₁ * π₂) v = permAct π₁ (permAct π₂ v) := by ext f; rfl

private theorem sum_permAct_mul_permAct {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (σ : Equiv.Perm α) (v₁ v₂ : (α → β) → ℚ) :
    ∑ f : α → β, permAct σ v₁ f * permAct σ v₂ f = ∑ f : α → β, v₁ f * v₂ f :=
  Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl β)).symm _ _ fun _ ↦ rfl

private theorem permAct_shift {α X : Type*} [Fintype α] [DecidableEq α] [Fintype X]
    (g : Equiv.Perm α) (v : (α → X) → ℚ) (π₁ π₂ : Equiv.Perm α) :
    ∑ f : α → X, permAct g v (f ∘ π₁) * permAct g v (f ∘ π₂) =
    ∑ f : α → X, permAct (g⁻¹ * (π₂⁻¹ * π₁) * g) v f * v f := by
  have h1 := sum_permAct_mul_permAct π₂ (permAct (π₂⁻¹ * π₁) (permAct g v)) (permAct g v)
  have h2 := sum_permAct_mul_permAct g (permAct (g⁻¹ * (π₂⁻¹ * π₁) * g) v) v
  have h1' : ∑ f : α → X, permAct g v (f ∘ π₁) * permAct g v (f ∘ π₂) =
      ∑ f : α → X, permAct (π₂⁻¹ * π₁) (permAct g v) f * permAct g v f := by
    rw [← h1]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hc : permAct π₂ (permAct (π₂⁻¹ * π₁) (permAct g v)) f = permAct g v (f ∘ π₁) := by
      rw [← permAct_mul, mul_inv_cancel_left]; rfl
    rw [hc]; rfl
  rw [h1', ← h2]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hc : permAct g (permAct (g⁻¹ * (π₂⁻¹ * π₁) * g) v) f =
      permAct (π₂⁻¹ * π₁) (permAct g v) f := by
    rw [← permAct_mul, ← permAct_mul, ← mul_assoc, mul_inv_cancel_left]
  rw [hc]

private def stabSubgroup {α β : Type*} (φ : α → β) : Subgroup (Equiv.Perm α) where
  carrier := { σ | ∀ t, φ (σ t) = φ t }
  mul_mem' {σ τ} hσ hτ t := (hσ (τ t)).trans (hτ t)
  one_mem' _ := rfl
  inv_mem' {σ} hσ t := by simpa using (hσ (σ⁻¹ t)).symm

private local instance instDecidableMemStab {α β : Type*} [Fintype α] [DecidableEq β]
    (φ : α → β) : DecidablePred (· ∈ stabSubgroup φ) :=
  fun σ ↦ show Decidable (∀ t : α, φ (σ t) = φ t) from inferInstance

private def orbitVec {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (K : Subgroup (Equiv.Perm α)) [DecidablePred (· ∈ K)] (φ : α → β) : (α → β) → ℚ :=
  fun f ↦ ∑ h : K, if φ ∘ h.1 = f then sgn h.1 else 0

private def conjAvg {α X : Type*} [Fintype α] [DecidableEq α] [Fintype X]
    (v : (α → X) → ℚ) (π : Equiv.Perm α) : ℚ :=
  ∑ g : Equiv.Perm α, ∑ f : α → X, permAct (g⁻¹ * π * g) v f * v f

private theorem inner_permAct_orbitVec {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (K : Subgroup (Equiv.Perm α)) [DecidablePred (· ∈ K)] (φ : α → β) (π : Equiv.Perm α) :
    ∑ f : α → β, permAct π (orbitVec K φ) f * orbitVec K φ f =
      conv (anti K) (conv (symm (stabSubgroup φ)) (anti K)) π := by
  rw [conv_anti_symm_anti_apply]
  have hexp : ∀ f : α → β,
      permAct π (orbitVec K φ) f * orbitVec K φ f =
      ∑ h₁ : K, ∑ h₂ : K,
        (if φ ∘ h₁.1 = f ∘ π then sgn h₁.1 else 0) * (if φ ∘ h₂.1 = f then sgn h₂.1 else 0) := by
    intro f
    simp only [permAct, orbitVec]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
  rw [Finset.sum_eq_single (φ ∘ h₂.1)]
  · have hcond : (φ ∘ h₁.1 = (φ ∘ h₂.1) ∘ π) ↔ h₂.1 * π * h₁.1⁻¹ ∈ stabSubgroup φ := by
      constructor
      · intro h t; simpa [Function.comp_def] using (congrFun h (h₁.1⁻¹ t)).symm
      · intro h; funext t; simpa [Function.comp_def] using (h (h₁.1 t)).symm
    by_cases hc : h₂.1 * π * h₁.1⁻¹ ∈ stabSubgroup φ
    · simp [hc, hcond.mpr hc]
    · simp [hc, mt hcond.mp hc]
  · intro f _ hf; simp [Ne.symm hf]
  · simp

private theorem triple_sum_sq_eq {α X₀ X₁ X₂ : Type*}
    [Fintype α] [DecidableEq α] [Fintype X₀] [Fintype X₁] [Fintype X₂]
    (v₀ : (α → X₀) → ℚ) (v₁ : (α → X₁) → ℚ) (v₂ : (α → X₂) → ℚ) :
    ∑ g : Equiv.Perm α × Equiv.Perm α × Equiv.Perm α,
      ∑ f : (α → X₀) × (α → X₁) × (α → X₂),
        (∑ π : Equiv.Perm α,
          permAct g.1 v₀ (f.1 ∘ π) * permAct g.2.1 v₁ (f.2.1 ∘ π) *
            permAct g.2.2 v₂ (f.2.2 ∘ π)) ^ 2 =
    (Fintype.card (Equiv.Perm α) : ℚ) *
      ∑ π : Equiv.Perm α, conjAvg v₀ π * conjAvg v₁ π * conjAvg v₂ π := by
  have hsingle : ∀ g : Equiv.Perm α × Equiv.Perm α × Equiv.Perm α,
      ∑ f : (α → X₀) × (α → X₁) × (α → X₂),
        (∑ π : Equiv.Perm α,
          permAct g.1 v₀ (f.1 ∘ π) * permAct g.2.1 v₁ (f.2.1 ∘ π) *
            permAct g.2.2 v₂ (f.2.2 ∘ π)) ^ 2 =
      (Fintype.card (Equiv.Perm α) : ℚ) *
        ∑ π : Equiv.Perm α,
          (∑ f₀ : α → X₀, permAct (g.1⁻¹ * π * g.1) v₀ f₀ * v₀ f₀) *
          (∑ f₁ : α → X₁, permAct (g.2.1⁻¹ * π * g.2.1) v₁ f₁ * v₁ f₁) *
          (∑ f₂ : α → X₂, permAct (g.2.2⁻¹ * π * g.2.2) v₂ f₂ * v₂ f₂) := by
    intro ⟨g₀, g₁, g₂⟩
    set a₀ := permAct g₀ v₀
    set a₁ := permAct g₁ v₁
    set a₂ := permAct g₂ v₂
    have hexp : ∀ f : (α → X₀) × (α → X₁) × (α → X₂),
        (∑ π : Equiv.Perm α, a₀ (f.1 ∘ π) * a₁ (f.2.1 ∘ π) * a₂ (f.2.2 ∘ π)) ^ 2 =
        ∑ p : Equiv.Perm α × Equiv.Perm α,
          (a₀ (f.1 ∘ p.2) * a₀ (f.1 ∘ p.1)) * (a₁ (f.2.1 ∘ p.2) * a₁ (f.2.1 ∘ p.1)) *
            (a₂ (f.2.2 ∘ p.2) * a₂ (f.2.2 ∘ p.1)) := fun f ↦ by
      rw [sq, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun π₂ _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun π₁ _ ↦ by ring
    simp_rw [hexp]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    have hinner : ∀ π₂ : Equiv.Perm α,
        ∑ π₁ : Equiv.Perm α, ∑ f : (α → X₀) × (α → X₁) × (α → X₂),
          (a₀ (f.1 ∘ π₁) * a₀ (f.1 ∘ π₂)) * (a₁ (f.2.1 ∘ π₁) * a₁ (f.2.1 ∘ π₂)) *
            (a₂ (f.2.2 ∘ π₁) * a₂ (f.2.2 ∘ π₂)) =
        ∑ π : Equiv.Perm α,
          (∑ f₀ : α → X₀, permAct (g₀⁻¹ * π * g₀) v₀ f₀ * v₀ f₀) *
          (∑ f₁ : α → X₁, permAct (g₁⁻¹ * π * g₁) v₁ f₁ * v₁ f₁) *
          (∑ f₂ : α → X₂, permAct (g₂⁻¹ * π * g₂) v₂ f₂ * v₂ f₂) := fun π₂ ↦ by
      refine Fintype.sum_equiv (Equiv.mulLeft π₂⁻¹) _ _ fun π₁ ↦ ?_
      simp only [Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum, a₀, a₁, a₂,
        Equiv.coe_mulLeft]
      rw [permAct_shift, permAct_shift, permAct_shift]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hsingle, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [conjAvg, Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum]

/-! ### Cube indices, coordinate projections, and explicit `SL(P)^3`-invariant polynomials -/

private abbrev CubeIdx (k : ℕ) := Fin k × Fin k × Fin k

private abbrev PairIdx (k : ℕ) := Fin k × Fin k

private def cubeCoord (k : ℕ) : Fin 3 → CubeIdx k → Fin k
  | ⟨0, _⟩, (a, _, _) => a
  | ⟨1, _⟩, (_, b, _) => b
  | ⟨2, _⟩, (_, _, c) => c

private def cubeProj (k : ℕ) : Fin 3 → CubeIdx k → PairIdx k
  | ⟨0, _⟩, (_, b, c) => (b, c)
  | ⟨1, _⟩, (a, _, c) => (c, a)
  | ⟨2, _⟩, (a, b, _) => (a, b)

private def splitEquiv (k : ℕ) : Fin 3 → CubeIdx k ≃ Fin k × PairIdx k
  | ⟨0, _⟩ => ⟨fun (a, b, c) ↦ (a, (b, c)), fun (a, (b, c)) ↦ (a, b, c),
      fun (_, _, _) ↦ rfl, fun (_, (_, _)) ↦ rfl⟩
  | ⟨1, _⟩ => ⟨fun (a, b, c) ↦ (b, (c, a)), fun (b, (c, a)) ↦ (a, b, c),
      fun (_, _, _) ↦ rfl, fun (_, (_, _)) ↦ rfl⟩
  | ⟨2, _⟩ => ⟨fun (a, b, c) ↦ (c, (a, b)), fun (c, (a, b)) ↦ (a, b, c),
      fun (_, _, _) ↦ rfl, fun (_, (_, _)) ↦ rfl⟩

private theorem splitEquiv_fst (k : ℕ) (m : Fin 3) (t : CubeIdx k) :
    (splitEquiv k m t).1 = cubeCoord k m t := by fin_cases m <;> rcases t with ⟨a, b, c⟩ <;> rfl

private theorem splitEquiv_snd (k : ℕ) (m : Fin 3) (t : CubeIdx k) :
    (splitEquiv k m t).2 = cubeProj k m t := by fin_cases m <;> rcases t with ⟨a, b, c⟩ <;> rfl

private abbrev cubeH (k : ℕ) (m : Fin 3) : Subgroup (Equiv.Perm (CubeIdx k)) :=
  stabSubgroup (cubeCoord k m)

private abbrev cubeR (k : ℕ) (m : Fin 3) : Subgroup (Equiv.Perm (CubeIdx k)) :=
  stabSubgroup (cubeProj k m)

private def ofFamily (k : ℕ) (m : Fin 3) (σ : Fin k → Equiv.Perm (PairIdx k)) :
    Equiv.Perm (CubeIdx k) := (splitEquiv k m).symm.permCongr (Equiv.prodCongrRight σ)

private theorem ofFamily_mem_cubeH (k : ℕ) (m : Fin 3) (σ : Fin k → Equiv.Perm (PairIdx k)) :
    ofFamily k m σ ∈ cubeH k m := fun t ↦ by
  rw [← splitEquiv_fst, ← splitEquiv_fst]; simp [ofFamily]

private theorem cubeProj_ofFamily (k : ℕ) (m : Fin 3) (σ : Fin k → Equiv.Perm (PairIdx k))
    (a : Fin k) (q : PairIdx k) :
    cubeProj k m (ofFamily k m σ ((splitEquiv k m).symm (a, q))) = σ a q := by
  rw [← splitEquiv_snd]; simp [ofFamily]

private theorem sign_ofFamily (k : ℕ) (m : Fin 3) (σ : Fin k → Equiv.Perm (PairIdx k)) :
    Equiv.Perm.sign (ofFamily k m σ) = ∏ a : Fin k, Equiv.Perm.sign (σ a) := by
  rw [ofFamily, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrRight]

private def cubeHEquiv (k : ℕ) (m : Fin 3) :
    (Fin k → Equiv.Perm (PairIdx k)) ≃ cubeH k m where
  toFun σ := ⟨ofFamily k m σ, ofFamily_mem_cubeH k m σ⟩
  invFun h a :=
    let hround : ∀ (τ : Equiv.Perm (CubeIdx k)) (_ : τ ∈ cubeH k m) (q : PairIdx k),
        (splitEquiv k m).symm (a, cubeProj k m (τ ((splitEquiv k m).symm (a, q)))) =
          τ ((splitEquiv k m).symm (a, q)) := fun τ hτ q ↦ by
      have h1 : splitEquiv k m (τ ((splitEquiv k m).symm (a, q))) =
          (a, cubeProj k m (τ ((splitEquiv k m).symm (a, q)))) :=
        Prod.ext (by rw [splitEquiv_fst, hτ, ← splitEquiv_fst, Equiv.apply_symm_apply])
          (splitEquiv_snd k m _)
      rw [← h1, Equiv.symm_apply_apply]
    { toFun := fun q ↦ cubeProj k m (h.1 ((splitEquiv k m).symm (a, q)))
      invFun := fun q ↦ cubeProj k m (h.1⁻¹ ((splitEquiv k m).symm (a, q)))
      left_inv := fun q ↦ by
        dsimp only; rw [hround h.1 h.2 q]; simp [← splitEquiv_snd]
      right_inv := fun q ↦ by
        dsimp only; rw [hround h.1⁻¹ ((cubeH k m).inv_mem h.2) q]; simp [← splitEquiv_snd] }
  left_inv σ := funext fun a ↦ Equiv.ext fun q ↦ cubeProj_ofFamily k m σ a q
  right_inv h := Subtype.ext <| Equiv.ext fun t ↦ (splitEquiv k m).injective <| Prod.ext
    (by rw [splitEquiv_fst, splitEquiv_fst, ofFamily_mem_cubeH, h.2]) <| by
      simp only [ofFamily, Equiv.permCongr_apply, Equiv.apply_symm_apply, splitEquiv_snd]
      change cubeProj k m (h.1 ((splitEquiv k m).symm (splitEquiv k m t))) = cubeProj k m (h.1 t)
      rw [Equiv.symm_apply_apply]

private def modeAction {P R : Type*} [Fintype P] [CommRing R]
    (m : Fin 3) (M : Matrix P P R) (T : (Fin 3 → P) → R) : (Fin 3 → P) → R :=
  fun x ↦ ∑ p : P, M (x m) p * T (Function.update x m p)

private def slCubeActionP {P R : Type*} [Fintype P] [DecidableEq P] [CommRing R]
    (g : Fin 3 → Matrix.SpecialLinearGroup P R) (T : (Fin 3 → P) → R) : (Fin 3 → P) → R :=
  fun x ↦ ∑ y : Fin 3 → P, (∏ j : Fin 3, (g j).1 (x j) (y j)) * T y

private theorem slCubeActionP_eq_modeAction {P R : Type*} [Fintype P] [DecidableEq P] [CommRing R]
    (g : Fin 3 → Matrix.SpecialLinearGroup P R) (T : (Fin 3 → P) → R) :
    slCubeActionP g T =
      modeAction 0 (g 0).1 (modeAction 1 (g 1).1 (modeAction 2 (g 2).1 T)) := by
  ext x
  simp only [slCubeActionP, modeAction, Fin.prod_univ_three]
  let e : (P × P × P) ≃ (Fin 3 → P) :=
    ⟨fun (p₀, p₁, p₂) ↦ ![p₀, p₁, p₂], fun y ↦ (y 0, y 1, y 2),
      fun (_, _, _) ↦ rfl, fun y ↦ funext fun j ↦ by fin_cases j <;> rfl⟩
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]
  simp only [Fintype.sum_prod_type, Finset.mul_sum, e, Equiv.coe_fn_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine Finset.sum_congr rfl fun p₀ _ ↦ Finset.sum_congr rfl fun p₁ _ ↦
    Finset.sum_congr rfl fun p₂ _ ↦ ?_
  have hupd : Function.update (Function.update (Function.update x 0 p₀) 1 p₁) 2 p₂ =
      ![p₀, p₁, p₂] := funext fun j ↦ by fin_cases j <;> simp
  rw [hupd]
  simp only [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  ring

private theorem sum_cubeH_prod_eq_prod_det {R : Type*} [CommRing R] (k : ℕ) (m : Fin 3)
    (A : Fin k → Matrix (PairIdx k) (PairIdx k) R) :
    ∑ h : cubeH k m, ((Equiv.Perm.sign h.1 : ℤ) : R) *
      ∏ t' : CubeIdx k, A (cubeCoord k m t') (cubeProj k m (h.1 t')) (cubeProj k m t') =
    ∏ a : Fin k, (A a).det := by
  rw [← Fintype.sum_equiv (cubeHEquiv k m) _ _ (fun _ ↦ rfl)]
  have hterm : ∀ σ : Fin k → Equiv.Perm (PairIdx k),
      ((Equiv.Perm.sign (cubeHEquiv k m σ).1 : ℤ) : R) *
        ∏ t' : CubeIdx k,
          A (cubeCoord k m t') (cubeProj k m ((cubeHEquiv k m σ).1 t')) (cubeProj k m t') =
      ∏ a : Fin k, ((Equiv.Perm.sign (σ a) : ℤ) : R) * ∏ q : PairIdx k, A a (σ a q) q := by
    intro σ
    have hsgn : ((Equiv.Perm.sign (cubeHEquiv k m σ).1 : ℤ) : R) =
        ∏ a : Fin k, ((Equiv.Perm.sign (σ a) : ℤ) : R) := by
      change ((Equiv.Perm.sign (ofFamily k m σ) : ℤ) : R) = _
      rw [sign_ofFamily]; push_cast; rfl
    have hprod : (∏ t' : CubeIdx k,
        A (cubeCoord k m t') (cubeProj k m ((cubeHEquiv k m σ).1 t')) (cubeProj k m t')) =
        ∏ a : Fin k, ∏ q : PairIdx k, A a (σ a q) q := by
      rw [← Fintype.prod_equiv (splitEquiv k m).symm _ _ (fun _ ↦ rfl), Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun q _ ↦ ?_
      have hc : cubeCoord k m ((splitEquiv k m).symm (a, q)) = a := by
        rw [← splitEquiv_fst, Equiv.apply_symm_apply]
      have hp : cubeProj k m ((splitEquiv k m).symm (a, q)) = q := by
        rw [← splitEquiv_snd, Equiv.apply_symm_apply]
      rw [hc, hp]
      exact congrArg (fun r ↦ A a r q) (cubeProj_ofFamily k m σ a q)
    rw [hsgn, hprod, Finset.prod_mul_distrib]
  have h1 : (∑ σ : Fin k → Equiv.Perm (PairIdx k),
      ((Equiv.Perm.sign (cubeHEquiv k m σ).1 : ℤ) : R) *
        ∏ t' : CubeIdx k,
          A (cubeCoord k m t') (cubeProj k m ((cubeHEquiv k m σ).1 t')) (cubeProj k m t')) =
      ∑ σ : Fin k → Equiv.Perm (PairIdx k),
        ∏ a : Fin k, ((Equiv.Perm.sign (σ a) : ℤ) : R) * ∏ q : PairIdx k, A a (σ a q) q :=
    Finset.sum_congr rfl fun σ _ ↦ hterm σ
  rw [h1, ← Fintype.prod_sum
    (fun (a : Fin k) (τ : Equiv.Perm (PairIdx k)) ↦
      ((Equiv.Perm.sign τ : ℤ) : R) * ∏ q : PairIdx k, A a (τ q) q)]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Matrix.det_apply]
  exact Finset.sum_congr rfl fun τ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]

private theorem single_mode_det_lemma {R : Type*} [CommRing R] (k : ℕ) (m : Fin 3)
    (M : Matrix (PairIdx k) (PairIdx k) R) (g₀ : Equiv.Perm (CubeIdx k))
    (S : CubeIdx k → PairIdx k → R) :
    ∑ h : cubeH k m, ((Equiv.Perm.sign h.1 : ℤ) : R) *
      ∏ t : CubeIdx k, ∑ p : PairIdx k, M (cubeProj k m (h.1 (g₀⁻¹ t))) p * S t p =
    M.det ^ k *
      ∑ h : cubeH k m, ((Equiv.Perm.sign h.1 : ℤ) : R) *
        ∏ t : CubeIdx k, S t (cubeProj k m (h.1 (g₀⁻¹ t))) := by
  have hreidx : ∀ (F : PairIdx k → CubeIdx k → R) (h : cubeH k m),
      ∏ t : CubeIdx k, F (cubeProj k m (h.1 (g₀⁻¹ t))) t =
      ∏ t' : CubeIdx k, F (cubeProj k m (h.1 t')) (g₀ t') := fun F h ↦
    Fintype.prod_equiv g₀⁻¹ _ _ fun t ↦ by simp
  simp_rw [hreidx (fun q t ↦ ∑ p : PairIdx k, M q p * S t p), hreidx (fun q t ↦ S t q)]
  let B : Fin k → Matrix (PairIdx k) (PairIdx k) R :=
    fun a ↦ Matrix.of fun p q ↦ S (g₀ ((splitEquiv k m).symm (a, q))) p
  have hB_apply : ∀ (t' : CubeIdx k) (p : PairIdx k),
      B (cubeCoord k m t') p (cubeProj k m t') = S (g₀ t') p := fun t' p ↦ by
    have hpair : (cubeCoord k m t', cubeProj k m t') = splitEquiv k m t' :=
      Prod.ext (splitEquiv_fst k m t').symm (splitEquiv_snd k m t').symm
    change S (g₀ ((splitEquiv k m).symm (cubeCoord k m t', cubeProj k m t'))) p = S (g₀ t') p
    rw [hpair, Equiv.symm_apply_apply]
  have hL : (∑ h : cubeH k m, ((Equiv.Perm.sign h.1 : ℤ) : R) *
      ∏ t' : CubeIdx k, ∑ p : PairIdx k, M (cubeProj k m (h.1 t')) p * S (g₀ t') p) =
      ∏ a : Fin k, (M * B a).det := by
    rw [← sum_cubeH_prod_eq_prod_det k m (fun a ↦ M * B a)]
    refine Finset.sum_congr rfl fun h _ ↦ congrArg _ <| Finset.prod_congr rfl fun t' _ ↦ ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hB_apply]
  have hR : (∑ h : cubeH k m, ((Equiv.Perm.sign h.1 : ℤ) : R) *
      ∏ t' : CubeIdx k, S (g₀ t') (cubeProj k m (h.1 t'))) =
      ∏ a : Fin k, (B a).det := by
    rw [← sum_cubeH_prod_eq_prod_det k m B]
    refine Finset.sum_congr rfl fun h _ ↦ congrArg _ <| Finset.prod_congr rfl fun t' _ ↦
      (hB_apply t' _).symm
  rw [hL, hR]
  simp_rw [Matrix.det_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private noncomputable def cubeInvPolyZ (k : ℕ) (g : Fin 3 → Equiv.Perm (CubeIdx k)) :
    MvPolynomial (Fin 3 → PairIdx k) ℤ :=
  ∑ h : (j : Fin 3) → cubeH k j,
    (∏ j : Fin 3, (Equiv.Perm.sign (h j).1 : ℤ)) •
      ∏ t : CubeIdx k, MvPolynomial.X (fun j ↦ cubeProj k j ((h j).1 ((g j)⁻¹ t)))

private theorem cubeInvPolyZ_isHomogeneous (k : ℕ) (g : Fin 3 → Equiv.Perm (CubeIdx k)) :
    (cubeInvPolyZ k g).IsHomogeneous (k ^ 3) := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun h _ ↦ ?_
  rw [MvPolynomial.smul_eq_C_mul]
  refine MvPolynomial.IsHomogeneous.C_mul ?_ _
  have hcard : (∑ _t : CubeIdx k, (1 : ℕ)) = k ^ 3 := by simp [CubeIdx, Fintype.card_prod]; ring
  rw [← hcard]
  exact MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ ↦ 1) fun _ _ ↦
    MvPolynomial.isHomogeneous_X ℤ _

private theorem cubeInvPolyZ_eval_modeAction {R : Type*} [CommRing R] (k : ℕ)
    (g : Fin 3 → Equiv.Perm (CubeIdx k)) (m : Fin 3)
    (M : Matrix (PairIdx k) (PairIdx k) R) (T : (Fin 3 → PairIdx k) → R) :
    MvPolynomial.eval (modeAction m M T)
      (MvPolynomial.map (Int.castRingHom R) (cubeInvPolyZ k g)) =
    M.det ^ k *
      MvPolynomial.eval T (MvPolynomial.map (Int.castRingHom R) (cubeInvPolyZ k g)) := by
  have heval : ∀ (U : (Fin 3 → PairIdx k) → R),
      MvPolynomial.eval U (MvPolynomial.map (Int.castRingHom R) (cubeInvPolyZ k g)) =
      ∑ h : (j : Fin 3) → cubeH k j, (∏ j : Fin 3, ((Equiv.Perm.sign (h j).1 : ℤ) : R)) *
          ∏ t : CubeIdx k, U (fun j ↦ cubeProj k j ((h j).1 ((g j)⁻¹ t))) := fun U ↦ by
    simp [cubeInvPolyZ, zsmul_eq_mul]
  rw [heval, heval]
  let e := Equiv.piSplitAt m (fun j : Fin 3 ↦ cubeH k j)
  rw [← Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl), ← Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun hRest _ ↦ ?_
  let sRest : R := ∏ j : { j : Fin 3 // j ≠ m }, ((Equiv.Perm.sign (hRest j).1 : ℤ) : R)
  have hsign : ∀ hm : cubeH k m,
      (∏ j : Fin 3, ((Equiv.Perm.sign (e.symm (hm, hRest) j).1 : ℤ) : R)) =
      sRest * ((Equiv.Perm.sign hm.1 : ℤ) : R) := fun hm ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      show e.symm (hm, hRest) m = hm by simp [e], mul_comm]
    congr 1
    refine Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩) fun j hj ↦ by
        have hne : j ≠ m := (Finset.mem_erase.mp hj).1
        rw [show e.symm (hm, hRest) j = hRest ⟨j, hne⟩ by simp [e, hne]]
  let baseIdx : CubeIdx k → Fin 3 → PairIdx k := fun t j ↦
    if hj : j = m then cubeProj k m ((g m)⁻¹ t)
    else cubeProj k j ((hRest ⟨j, hj⟩).1 ((g j)⁻¹ t))
  have hupd : ∀ (hm : cubeH k m) (t : CubeIdx k),
      (fun j : Fin 3 ↦ cubeProj k j ((e.symm (hm, hRest) j).1 ((g j)⁻¹ t))) =
      Function.update (baseIdx t) m (cubeProj k m (hm.1 ((g m)⁻¹ t))) := fun hm t ↦ by
    funext j; by_cases hj : j = m
    · subst hj; simp [e]
    · simp [e, hj, baseIdx]
  have hLHS : (∑ hm : cubeH k m,
        (∏ j : Fin 3, ((Equiv.Perm.sign (e.symm (hm, hRest) j).1 : ℤ) : R)) *
        ∏ t : CubeIdx k, modeAction m M T
          (fun j ↦ cubeProj k j ((e.symm (hm, hRest) j).1 ((g j)⁻¹ t)))) =
      sRest * ∑ hm : cubeH k m, ((Equiv.Perm.sign hm.1 : ℤ) : R) *
        ∏ t : CubeIdx k, ∑ p : PairIdx k,
          M (cubeProj k m (hm.1 ((g m)⁻¹ t))) p * T (Function.update (baseIdx t) m p) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun hm _ ↦ ?_
    rw [hsign hm, mul_assoc]; congr 2
    exact Finset.prod_congr rfl fun t _ ↦ by rw [hupd hm t]; simp [modeAction]
  have hRHS : (∑ hm : cubeH k m,
        (∏ j : Fin 3, ((Equiv.Perm.sign (e.symm (hm, hRest) j).1 : ℤ) : R)) *
        ∏ t : CubeIdx k, T (fun j ↦ cubeProj k j ((e.symm (hm, hRest) j).1 ((g j)⁻¹ t)))) =
      sRest * ∑ hm : cubeH k m, ((Equiv.Perm.sign hm.1 : ℤ) : R) *
        ∏ t : CubeIdx k, T (Function.update (baseIdx t) m (cubeProj k m (hm.1 ((g m)⁻¹ t)))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun hm _ ↦ ?_
    rw [hsign hm, mul_assoc]; congr 2
    exact Finset.prod_congr rfl fun t _ ↦ by rw [hupd hm t]
  rw [hLHS, hRHS, single_mode_det_lemma k m M (g m)
    (fun t p ↦ T (Function.update (baseIdx t) m p))]
  ring

private theorem cubeInvPolyZ_eval_slCubeActionP {R : Type*} [CommRing R] (k : ℕ)
    (g : Fin 3 → Equiv.Perm (CubeIdx k)) (A : Fin 3 → Matrix.SpecialLinearGroup (PairIdx k) R)
    (T : (Fin 3 → PairIdx k) → R) :
    MvPolynomial.eval (slCubeActionP A T)
      (MvPolynomial.map (Int.castRingHom R) (cubeInvPolyZ k g)) =
    MvPolynomial.eval T (MvPolynomial.map (Int.castRingHom R) (cubeInvPolyZ k g)) := by
  rw [slCubeActionP_eq_modeAction, cubeInvPolyZ_eval_modeAction, cubeInvPolyZ_eval_modeAction,
    cubeInvPolyZ_eval_modeAction]
  simp [(A 0).2, (A 1).2, (A 2).2]

/-! ### 2D positivity bound and non-vanishing of `cubeInvPolyZ` -/

private abbrev pairPSub (k : ℕ) : Subgroup (Equiv.Perm (PairIdx k)) :=
  stabSubgroup (Prod.snd : PairIdx k → Fin k)

private abbrev pairQSub (k : ℕ) : Subgroup (Equiv.Perm (PairIdx k)) :=
  stabSubgroup (Prod.fst : PairIdx k → Fin k)

private theorem pairPSub_inter_pairQSub (k : ℕ) {σ : Equiv.Perm (PairIdx k)}
    (hP : σ ∈ pairPSub k) (hQ : σ ∈ pairQSub k) : σ = 1 := by
  ext x; · exact congrArg Fin.val (hQ x)
  · exact congrArg Fin.val (hP x)

private theorem tr_pair_ge_one (k : ℕ) :
    1 ≤ tr (conv (conv (symm (pairPSub k)) (anti (pairQSub k)))
      (conv (symm (pairPSub k)) (anti (pairQSub k)))) := by
  set S := symm (pairPSub k); set A := anti (pairQSub k); set M := conv S (conv A S)
  set c : ℚ := (Fintype.card (pairPSub k) : ℚ)
  have hc_pos : 0 < c := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨1, (pairPSub k).one_mem⟩⟩)
  have hSS : conv S S = c • S := conv_symm_symm (pairPSub k)
  have hstarM : starFn M = M := by
    rw [show M = conv S (conv A S) from rfl, starFn_conv, starFn_conv, starFn_symm, starFn_anti,
      conv_assoc]
  have hMM : tr (conv (starFn M) M) = c ^ 2 * tr (conv (conv S A) (conv S A)) := by
    rw [hstarM]
    calc
      tr (conv M M) = tr (conv S (conv A (conv (conv S S) (conv A S)))) := by
        simp only [M, conv_assoc]
      _ = c * tr (conv (conv S (conv A (conv S A))) S) := by
        rw [hSS]; simp only [conv_smul_left, conv_smul_right, tr_smul, conv_assoc]
      _ = c * tr (conv (conv S S) (conv A (conv S A))) := by
        rw [tr_conv_comm]; simp only [conv_assoc]
      _ = c ^ 2 * tr (conv (conv S A) (conv S A)) := by
        rw [hSS]; simp only [conv_smul_left, tr_smul, conv_assoc]; ring
  have htrSA : tr (conv S A) = 1 := by
    simp only [tr, conv, S, A, symm, anti, mul_one]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (PairIdx k))]
    · simp [(pairPSub k).one_mem, (pairQSub k).one_mem, sgn_one]
    · intro x _ hx
      by_cases hxP : x ∈ pairPSub k
      · by_cases hxQ : x⁻¹ ∈ pairQSub k
        · exact absurd (pairPSub_inter_pairQSub k hxP ((pairQSub k).inv_mem_iff.mp hxQ)) hx
        · simp [hxP, hxQ]
      · simp [hxP]
    · simp
  have htrM : tr M = c := by
    calc
      tr M = tr (conv (conv S A) S) := by simp only [M, conv_assoc]
      _ = tr (conv (conv S S) A) := by rw [tr_conv_comm]; simp only [conv_assoc]
      _ = c * tr (conv S A) := by rw [hSS, conv_smul_left, tr_smul]
      _ = c := by rw [htrSA, mul_one]
  have hge := tr_conv_starFn_self_ge_sq_tr M
  rw [hMM, htrM] at hge; nlinarith [sq_pos_of_pos hc_pos]

private theorem pair_triple_sum_eq_tr (k : ℕ) :
    ∑ σ : pairPSub k, ∑ τ : pairQSub k, ∑ η : Equiv.Perm (PairIdx k),
      (if ∀ x : PairIdx k, η x = ((σ.1 x).1, (τ.1 x).2) then
        sgn σ.1 * sgn τ.1 * sgn η else 0) =
    tr (conv (conv (symm (pairPSub k)) (anti (pairQSub k)))
      (conv (symm (pairPSub k)) (anti (pairQSub k)))) := by
  have hF1 : ∀ η : Equiv.Perm (PairIdx k),
      conv (symm (pairPSub k)) (anti (pairQSub k)) η⁻¹ =
      ∑ σ : pairPSub k, if η * σ.1⁻¹ ∈ pairQSub k then sgn σ.1 * sgn η else 0 := fun η ↦ by
    simp only [conv, symm, anti]
    have hstep : ∀ x : Equiv.Perm (PairIdx k),
        (if x ∈ pairPSub k then (1 : ℚ) else 0) *
          (if x⁻¹ * η⁻¹ ∈ pairQSub k then sgn (x⁻¹ * η⁻¹) else 0) =
        if x ∈ pairPSub k then
          (if x⁻¹ * η⁻¹ ∈ pairQSub k then sgn (x⁻¹ * η⁻¹) else 0) else 0 :=
      fun _ ↦ by split_ifs <;> simp
    simp_rw [hstep]; rw [sum_ite_mem (· ∈ pairPSub k)]
    refine Fintype.sum_equiv (Equiv.inv (pairPSub k)) _ _ fun p ↦ ?_
    have hinv : p.1⁻¹ * η⁻¹ = (η * p.1)⁻¹ := by group
    change (if p.1⁻¹ * η⁻¹ ∈ pairQSub k then sgn (p.1⁻¹ * η⁻¹) else 0) =
      if η * (p.1⁻¹)⁻¹ ∈ pairQSub k then sgn p.1⁻¹ * sgn η else 0
    simp only [hinv, inv_inv, (pairQSub k).inv_mem_iff, sgn_inv, sgn_mul, mul_comm (sgn η)]
  have hF2 : ∀ η : Equiv.Perm (PairIdx k),
      conv (symm (pairPSub k)) (anti (pairQSub k)) η =
      ∑ τ : pairQSub k, if η * τ.1⁻¹ ∈ pairPSub k then sgn τ.1 else 0 := fun η ↦ by
    simp only [conv, symm, anti]
    let e := (Equiv.inv (Equiv.Perm (PairIdx k))).trans (Equiv.mulRight η)
    have hreidx : (∑ x : Equiv.Perm (PairIdx k),
        (if x ∈ pairPSub k then (1 : ℚ) else 0) *
          (if x⁻¹ * η ∈ pairQSub k then sgn (x⁻¹ * η) else 0)) =
        ∑ t : Equiv.Perm (PairIdx k),
          if t ∈ pairQSub k then (if η * t⁻¹ ∈ pairPSub k then sgn t else 0) else 0 := by
      refine Fintype.sum_equiv e _ _ fun x ↦ ?_
      have he : e x = x⁻¹ * η := rfl
      rw [show η * (e x)⁻¹ = x by rw [he]; group]
      by_cases ht : e x ∈ pairQSub k <;> by_cases hx : x ∈ pairPSub k <;> simp [he, hx]
    rw [hreidx, sum_ite_mem (· ∈ pairQSub k)]
  have htr : tr (conv (conv (symm (pairPSub k)) (anti (pairQSub k)))
      (conv (symm (pairPSub k)) (anti (pairQSub k)))) =
      ∑ η : Equiv.Perm (PairIdx k),
        (∑ σ : pairPSub k, if η * σ.1⁻¹ ∈ pairQSub k then sgn σ.1 * sgn η else 0) *
        (∑ τ : pairQSub k, if η * τ.1⁻¹ ∈ pairPSub k then sgn τ.1 else 0) := by
    simp only [tr, conv, mul_one]
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (PairIdx k))) _ _ fun y ↦ ?_
    change conv (symm (pairPSub k)) (anti (pairQSub k)) y *
      conv (symm (pairPSub k)) (anti (pairQSub k)) y⁻¹ = _
    conv_lhs => arg 1; rw [show y = (y⁻¹)⁻¹ from (inv_inv y).symm]
    rw [hF1 y⁻¹, hF2 y⁻¹]; rfl
  rw [htr]
  have hchar : ∀ (σ : pairPSub k) (τ : pairQSub k) (η : Equiv.Perm (PairIdx k)),
      (∀ x : PairIdx k, η x = ((σ.1 x).1, (τ.1 x).2)) ↔
      (η * σ.1⁻¹ ∈ pairQSub k ∧ η * τ.1⁻¹ ∈ pairPSub k) := fun σ τ η ↦
    ⟨fun h ↦ ⟨fun x ↦ by simpa using congrArg Prod.fst (h (σ.1⁻¹ x)),
        fun x ↦ by simpa using congrArg Prod.snd (h (τ.1⁻¹ x))⟩,
      fun ⟨hQ, hP⟩ x ↦ Prod.ext (by simpa using hQ (σ.1 x)) (by simpa using hP (τ.1 x))⟩
  have hRHS :
      (∑ η : Equiv.Perm (PairIdx k),
        (∑ σ : pairPSub k, if η * σ.1⁻¹ ∈ pairQSub k then sgn σ.1 * sgn η else 0) *
        (∑ τ : pairQSub k, if η * τ.1⁻¹ ∈ pairPSub k then sgn τ.1 else 0)) =
      ∑ η : Equiv.Perm (PairIdx k), ∑ p : pairPSub k × pairQSub k,
        if ∀ x : PairIdx k, η x = ((p.1.1 x).1, (p.2.1 x).2) then
          sgn p.1.1 * sgn p.2.1 * sgn η else 0 := by
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [hchar σ τ η]
    by_cases hQ : η * σ.1⁻¹ ∈ pairQSub k <;> by_cases hP : η * τ.1⁻¹ ∈ pairPSub k
    · simp only [hQ, hP, and_self, ↓reduceIte]; ring
    all_goals simp [hQ, hP]
  conv_rhs => rw [hRHS, Finset.sum_comm]; simp only [Fintype.sum_prod_type]

private def cubeR0Equiv (k : ℕ) : (Fin k → pairPSub k) ≃ cubeR k 0 where
  toFun σ := ⟨ofFamily k 2 (fun c ↦ (σ c).1), fun ⟨a, b, c⟩ ↦ by
    change (((σ c).1 (a, b)).2, c) = (b, c); rw [(σ c).2 (a, b)]⟩
  invFun r c :=
    ⟨(cubeHEquiv k 2).symm ⟨r.1, fun ⟨a, b, c'⟩ ↦ congrArg Prod.snd (r.2 (a, b, c'))⟩ c,
      fun ⟨a, b⟩ ↦ congrArg Prod.fst (r.2 (a, b, c))⟩
  left_inv σ := by
    ext c p
    · exact congrArg (fun q : PairIdx k ↦ q.1.1) (cubeProj_ofFamily k 2 (fun c ↦ (σ c).1) c p)
    · exact congrArg (fun q : PairIdx k ↦ q.2.1) (cubeProj_ofFamily k 2 (fun c ↦ (σ c).1) c p)
  right_inv r := Subtype.ext (by
    dsimp only; exact congrArg Subtype.val ((cubeHEquiv k 2).apply_symm_apply
      ⟨r.1, fun ⟨a, b, c'⟩ ↦ congrArg Prod.snd (r.2 (a, b, c'))⟩))

private def cubeR1Equiv (k : ℕ) : (Fin k → pairQSub k) ≃ cubeR k 1 where
  toFun τ := ⟨ofFamily k 2 (fun c ↦ (τ c).1), fun ⟨a, b, c⟩ ↦ by
    change (c, ((τ c).1 (a, b)).1) = (c, a); rw [(τ c).2 (a, b)]⟩
  invFun r c :=
    ⟨(cubeHEquiv k 2).symm ⟨r.1, fun ⟨a, b, c'⟩ ↦ congrArg Prod.fst (r.2 (a, b, c'))⟩ c,
      fun ⟨a, b⟩ ↦ congrArg Prod.snd (r.2 (a, b, c))⟩
  left_inv τ := by
    ext c p
    · exact congrArg (fun q : PairIdx k ↦ q.1.1) (cubeProj_ofFamily k 2 (fun c ↦ (τ c).1) c p)
    · exact congrArg (fun q : PairIdx k ↦ q.2.1) (cubeProj_ofFamily k 2 (fun c ↦ (τ c).1) c p)
  right_inv r := Subtype.ext (by
    dsimp only; exact congrArg Subtype.val ((cubeHEquiv k 2).apply_symm_apply
      ⟨r.1, fun ⟨a, b, c'⟩ ↦ congrArg Prod.fst (r.2 (a, b, c'))⟩))

private theorem sum_w0_w1_u2_pos (k : ℕ) :
    0 < ∑ f₀ : CubeIdx k → Fin k, ∑ f₁ : CubeIdx k → Fin k,
      orbitVec (cubeR k 0) (cubeCoord k 0) f₀ *
      orbitVec (cubeR k 1) (cubeCoord k 1) f₁ *
      orbitVec (cubeH k 2) (cubeProj k 2) (fun t ↦ (f₀ t, f₁ t)) := by
  have hexpand :
      (∑ f₀ : CubeIdx k → Fin k, ∑ f₁ : CubeIdx k → Fin k,
        orbitVec (cubeR k 0) (cubeCoord k 0) f₀ *
        orbitVec (cubeR k 1) (cubeCoord k 1) f₁ *
        orbitVec (cubeH k 2) (cubeProj k 2) (fun t ↦ (f₀ t, f₁ t))) =
      ∑ r₀ : cubeR k 0, ∑ r₁ : cubeR k 1, ∑ h₂ : cubeH k 2,
        if ∀ t : CubeIdx k, cubeProj k 2 (h₂.1 t) =
            (cubeCoord k 0 (r₀.1 t), cubeCoord k 1 (r₁.1 t)) then
          sgn r₀.1 * sgn r₁.1 * sgn h₂.1 else 0 := by
    have hpack : ∀ f : (CubeIdx k → Fin k) × (CubeIdx k → Fin k),
        orbitVec (cubeR k 0) (cubeCoord k 0) f.1 *
        orbitVec (cubeR k 1) (cubeCoord k 1) f.2 *
        orbitVec (cubeH k 2) (cubeProj k 2) (fun t ↦ (f.1 t, f.2 t)) =
        ∑ q : cubeR k 0 × cubeR k 1 × cubeH k 2,
          (if cubeCoord k 0 ∘ q.1.1 = f.1 then sgn q.1.1 else 0) *
          (if cubeCoord k 1 ∘ q.2.1.1 = f.2 then sgn q.2.1.1 else 0) *
          (if cubeProj k 2 ∘ q.2.2.1 = (fun t ↦ (f.1 t, f.2 t)) then sgn q.2.2.1 else 0) :=
      fun ⟨f₀, f₁⟩ ↦ by
        simp only [orbitVec, Fintype.sum_prod_type]; rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
        conv_lhs => arg 1; rw [Finset.mul_sum]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun r₁ _ ↦ Finset.mul_sum _ _ _
    rw [← Fintype.sum_prod_type (fun f : (CubeIdx k → Fin k) × (CubeIdx k → Fin k) ↦
      orbitVec (cubeR k 0) (cubeCoord k 0) f.1 * orbitVec (cubeR k 1) (cubeCoord k 1) f.2 *
      orbitVec (cubeH k 2) (cubeProj k 2) (fun t ↦ (f.1 t, f.2 t)))]
    simp_rw [hpack]; rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r₀ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦
      Finset.sum_congr rfl fun h₂ _ ↦ ?_
    rw [Finset.sum_eq_single (cubeCoord k 0 ∘ r₀.1)]
    · rw [Finset.sum_eq_single (cubeCoord k 1 ∘ r₁.1)]
      · by_cases hc : ∀ t : CubeIdx k, cubeProj k 2 (h₂.1 t) =
            (cubeCoord k 0 (r₀.1 t), cubeCoord k 1 (r₁.1 t))
        · have hfun : cubeProj k 2 ∘ h₂.1 =
              fun t ↦ ((cubeCoord k 0 ∘ r₀.1) t, (cubeCoord k 1 ∘ r₁.1) t) := funext hc
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd hfun hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn)]
        · have hfun : cubeProj k 2 ∘ h₂.1 ≠
              fun t ↦ ((cubeCoord k 0 ∘ r₀.1) t, (cubeCoord k 1 ∘ r₁.1) t) :=
            fun h ↦ hc (congrFun h)
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hfun),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hc), mul_zero]
      · intro f₁ _ hf₁; simp [Ne.symm hf₁]
      · simp
    · intro f₀ _ hf₀; exact Finset.sum_eq_zero fun f₁ _ ↦ by simp [Ne.symm hf₀]
    · simp
  rw [hexpand]
  let Jfn : pairPSub k × pairQSub k × Equiv.Perm (PairIdx k) → ℚ := fun q ↦
    if ∀ x : PairIdx k, q.2.2 x = ((q.1.1 x).1, (q.2.1.1 x).2) then
      sgn q.1.1 * sgn q.2.1.1 * sgn q.2.2 else 0
  set J : ℚ := ∑ q : pairPSub k × pairQSub k × Equiv.Perm (PairIdx k), Jfn q
  have hfactor :
      (∑ r₀ : cubeR k 0, ∑ r₁ : cubeR k 1, ∑ h₂ : cubeH k 2,
        if ∀ t : CubeIdx k, cubeProj k 2 (h₂.1 t) =
            (cubeCoord k 0 (r₀.1 t), cubeCoord k 1 (r₁.1 t)) then
          sgn r₀.1 * sgn r₁.1 * sgn h₂.1 else 0) = J ^ k := by
    rw [← Fintype.sum_equiv (cubeR0Equiv k) _ _ (fun _ ↦ rfl)]
    simp_rw [← Fintype.sum_equiv (cubeR1Equiv k) _ _ (fun _ ↦ rfl)]
    simp_rw [← Fintype.sum_equiv (cubeHEquiv k 2) _ _ (fun _ ↦ rfl)]
    have hterm : ∀ (σ : Fin k → pairPSub k) (τ : Fin k → pairQSub k)
        (η : Fin k → Equiv.Perm (PairIdx k)),
        (if ∀ t : CubeIdx k, cubeProj k 2 ((cubeHEquiv k 2 η).1 t) =
            (cubeCoord k 0 ((cubeR0Equiv k σ).1 t), cubeCoord k 1 ((cubeR1Equiv k τ).1 t)) then
          sgn (cubeR0Equiv k σ).1 * sgn (cubeR1Equiv k τ).1 * sgn (cubeHEquiv k 2 η).1
        else 0) = ∏ c : Fin k, Jfn (σ c, τ c, η c) := by
      intro σ τ η
      have hs : ∀ (φ : Fin k → Equiv.Perm (PairIdx k)),
          sgn (ofFamily k 2 φ) = ∏ c : Fin k, sgn (φ c) := fun φ ↦ by simp [sgn, sign_ofFamily]
      have hcond : (∀ t : CubeIdx k, cubeProj k 2 ((cubeHEquiv k 2 η).1 t) =
            (cubeCoord k 0 ((cubeR0Equiv k σ).1 t), cubeCoord k 1 ((cubeR1Equiv k τ).1 t))) ↔
            ∀ c : Fin k, ∀ x : PairIdx k, η c x = (((σ c).1 x).1, ((τ c).1 x).2) :=
        ⟨fun h c ⟨a, b⟩ ↦ h (a, b, c), fun h ⟨a, b, c⟩ ↦ h c (a, b)⟩
      by_cases hc : ∀ c : Fin k, ∀ x : PairIdx k, η c x = (((σ c).1 x).1, ((τ c).1 x).2)
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hcond.mpr hc) hn)]
        change sgn (ofFamily k 2 fun c ↦ (σ c).1) * sgn (ofFamily k 2 fun c ↦ (τ c).1) *
            sgn (ofFamily k 2 η) = _
        rw [hs, hs, hs, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun c _ ↦ ?_
        exact (ite_eq_left_iff.mpr (fun hn ↦ absurd (hc c) hn)).symm
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hcond.mp h) hc)]
        have hex : ∃ c : Fin k, ¬ ∀ x : PairIdx k, η c x = (((σ c).1 x).1, ((τ c).1 x).2) := by
          by_contra hall; push Not at hall; exact hc hall
        rcases hex with ⟨c, hc'⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ c)
          (ite_eq_right_iff.mpr fun h ↦ absurd h hc')).symm
    simp_rw [hterm]
    let e : (Fin k → pairPSub k × pairQSub k × Equiv.Perm (PairIdx k)) ≃
        (Fin k → pairPSub k) × (Fin k → pairQSub k) × (Fin k → Equiv.Perm (PairIdx k)) :=
      ⟨fun F ↦ (fun c ↦ (F c).1, fun c ↦ (F c).2.1, fun c ↦ (F c).2.2),
        fun (σ, τ, η) c ↦ (σ c, τ c, η c), fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hps : (∑ σ : Fin k → pairPSub k, ∑ τ : Fin k → pairQSub k,
        ∑ η : Fin k → Equiv.Perm (PairIdx k), ∏ c : Fin k, Jfn (σ c, τ c, η c)) =
        ∏ _c : Fin k, J := by
      have hprod3 :
          (∑ p : (Fin k → pairPSub k) × (Fin k → pairQSub k) × (Fin k → Equiv.Perm (PairIdx k)),
            ∏ c : Fin k, Jfn (p.1 c, p.2.1 c, p.2.2 c)) =
          ∑ σ : Fin k → pairPSub k, ∑ τ : Fin k → pairQSub k,
            ∑ η : Fin k → Equiv.Perm (PairIdx k), ∏ c : Fin k, Jfn (σ c, τ c, η c) := by
        simp only [Fintype.sum_prod_type]
      rw [← hprod3, ← Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]
      exact (Fintype.prod_sum (fun (_ : Fin k) q ↦ Jfn q)).symm
    rw [hps, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hfactor]
  have hJ : 1 ≤ J := by
    have hJeq : J = ∑ σ : pairPSub k, ∑ τ : pairQSub k, ∑ η : Equiv.Perm (PairIdx k),
        if ∀ x : PairIdx k, η x = ((σ.1 x).1, (τ.1 x).2) then
          sgn σ.1 * sgn τ.1 * sgn η else 0 := by simp only [J, Jfn, Fintype.sum_prod_type]
    rw [hJeq, pair_triple_sum_eq_tr]; exact tr_pair_ge_one k
  exact pow_pos (by linarith) k

private theorem conjAvg_orbitVec_transpose (k : ℕ) (j : Fin 3) (π : Equiv.Perm (CubeIdx k)) :
    (Fintype.card (cubeR k j) : ℚ) * conjAvg (orbitVec (cubeH k j) (cubeProj k j)) π =
    (Fintype.card (cubeH k j) : ℚ) * sgn π *
      conjAvg (orbitVec (cubeR k j) (cubeCoord k j)) π := by
  have h := groupAlgebra_transpose (cubeH k j) (cubeR k j) π
  have hL : conjAvg (orbitVec (cubeH k j) (cubeProj k j)) π =
      ∑ g : Equiv.Perm (CubeIdx k),
        conv (anti (cubeH k j)) (conv (symm (cubeR k j)) (anti (cubeH k j))) (g⁻¹ * π * g) :=
    Finset.sum_congr rfl fun _ _ ↦ inner_permAct_orbitVec (cubeH k j) (cubeProj k j) _
  have hR : conjAvg (orbitVec (cubeR k j) (cubeCoord k j)) π =
      ∑ g : Equiv.Perm (CubeIdx k),
        conv (anti (cubeR k j)) (conv (symm (cubeH k j)) (anti (cubeR k j))) (g⁻¹ * π * g) :=
    Finset.sum_congr rfl fun _ _ ↦ inner_permAct_orbitVec (cubeR k j) (cubeCoord k j) _
  rw [hL, hR]; exact h

private theorem exists_nonzero_orbit_pairing (k : ℕ) :
    ∃ (g : Fin 3 → Equiv.Perm (CubeIdx k)) (f : Fin 3 → CubeIdx k → PairIdx k),
      ∑ π : Equiv.Perm (CubeIdx k),
        permAct (g 0) (orbitVec (cubeH k 0) (cubeProj k 0)) (f 0 ∘ π) *
        permAct (g 1) (orbitVec (cubeH k 1) (cubeProj k 1)) (f 1 ∘ π) *
        permAct (g 2) (orbitVec (cubeH k 2) (cubeProj k 2)) (f 2 ∘ π) ≠ 0 := by
  set u₀ := orbitVec (cubeH k 0) (cubeProj k 0); set u₁ := orbitVec (cubeH k 1) (cubeProj k 1)
  set u₂ := orbitVec (cubeH k 2) (cubeProj k 2); set w₀ := orbitVec (cubeR k 0) (cubeCoord k 0)
  set w₁ := orbitVec (cubeR k 1) (cubeCoord k 1)
  have hcard : (0 : ℚ) < (Fintype.card (Equiv.Perm (CubeIdx k)) : ℚ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨(1 : Equiv.Perm (CubeIdx k))⟩)
  have hRHS_pos :
      0 < ∑ π : Equiv.Perm (CubeIdx k), conjAvg w₀ π * conjAvg w₁ π * conjAvg u₂ π := by
    have hne : ∃ (f₀ f₁ : CubeIdx k → Fin k),
        ∑ π : Equiv.Perm (CubeIdx k),
          w₀ (f₀ ∘ π) * w₁ (f₁ ∘ π) * u₂ ((fun t ↦ (f₀ t, f₁ t)) ∘ π) ≠ 0 := by
      by_contra hall; push Not at hall
      have hzero : (∑ f₀ : CubeIdx k → Fin k, ∑ f₁ : CubeIdx k → Fin k,
          ∑ π : Equiv.Perm (CubeIdx k),
            w₀ (f₀ ∘ π) * w₁ (f₁ ∘ π) * u₂ ((fun t ↦ (f₀ t, f₁ t)) ∘ π)) = 0 :=
        Finset.sum_eq_zero fun f₀ _ ↦ Finset.sum_eq_zero fun f₁ _ ↦ hall f₀ f₁
      have hcalc : (∑ f₀ : CubeIdx k → Fin k, ∑ f₁ : CubeIdx k → Fin k,
          ∑ π : Equiv.Perm (CubeIdx k),
            w₀ (f₀ ∘ π) * w₁ (f₁ ∘ π) * u₂ ((fun t ↦ (f₀ t, f₁ t)) ∘ π)) =
          (Fintype.card (Equiv.Perm (CubeIdx k)) : ℚ) *
            ∑ f₀ : CubeIdx k → Fin k, ∑ f₁ : CubeIdx k → Fin k,
              w₀ f₀ * w₁ f₁ * u₂ (fun t ↦ (f₀ t, f₁ t)) := by
        calc
          _ = ∑ π : Equiv.Perm (CubeIdx k), ∑ f₀ : CubeIdx k → Fin k, ∑ f₁ : CubeIdx k → Fin k,
                w₀ (f₀ ∘ π) * w₁ (f₁ ∘ π) * u₂ ((fun t ↦ (f₀ t, f₁ t)) ∘ π) := by
              conv_lhs => arg 2; ext f₀; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
          _ = ∑ _π : Equiv.Perm (CubeIdx k), ∑ f₀ : CubeIdx k → Fin k, ∑ f₁ : CubeIdx k → Fin k,
                w₀ f₀ * w₁ f₁ * u₂ (fun t ↦ (f₀ t, f₁ t)) :=
              Finset.sum_congr rfl fun π _ ↦
                Fintype.sum_equiv (Equiv.arrowCongr π (Equiv.refl (Fin k))).symm _ _ fun _ ↦
                  Fintype.sum_equiv (Equiv.arrowCongr π (Equiv.refl (Fin k))).symm _ _ fun _ ↦ rfl
          _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
      rw [hcalc] at hzero; linarith [mul_pos hcard (sum_w0_w1_u2_pos k)]
    rcases hne with ⟨f₀, f₁, hfne⟩
    have hsq : 0 < (∑ π : Equiv.Perm (CubeIdx k), permAct 1 w₀ (f₀ ∘ π) * permAct 1 w₁ (f₁ ∘ π) *
        permAct 1 u₂ ((fun t ↦ (f₀ t, f₁ t)) ∘ π)) ^ 2 := by
      simpa [permAct_one] using sq_pos_of_ne_zero hfne
    have hsum_pos : 0 < (Fintype.card (Equiv.Perm (CubeIdx k)) : ℚ) *
        ∑ π : Equiv.Perm (CubeIdx k), conjAvg w₀ π * conjAvg w₁ π * conjAvg u₂ π := by
      rw [← triple_sum_sq_eq w₀ w₁ u₂]
      have h1 := Finset.single_le_sum (f := fun f :
          (CubeIdx k → Fin k) × (CubeIdx k → Fin k) × (CubeIdx k → PairIdx k) ↦
          (∑ π : Equiv.Perm (CubeIdx k), permAct 1 w₀ (f.1 ∘ π) * permAct 1 w₁ (f.2.1 ∘ π) *
            permAct 1 u₂ (f.2.2 ∘ π)) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ (f₀, f₁, fun t ↦ (f₀ t, f₁ t)))
      have h2 := Finset.single_le_sum (f := fun g :
          Equiv.Perm (CubeIdx k) × Equiv.Perm (CubeIdx k) × Equiv.Perm (CubeIdx k) ↦
          ∑ f : (CubeIdx k → Fin k) × (CubeIdx k → Fin k) × (CubeIdx k → PairIdx k),
            (∑ π : Equiv.Perm (CubeIdx k), permAct g.1 w₀ (f.1 ∘ π) *
              permAct g.2.1 w₁ (f.2.1 ∘ π) * permAct g.2.2 u₂ (f.2.2 ∘ π)) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (1, 1, 1))
      exact lt_of_lt_of_le hsq (le_trans h1 h2)
    exact pos_of_mul_pos_right hsum_pos (le_of_lt hcard)
  have hbridge :
      ((Fintype.card (cubeR k 0) : ℚ) * (Fintype.card (cubeR k 1) : ℚ)) *
        ∑ π : Equiv.Perm (CubeIdx k), conjAvg u₀ π * conjAvg u₁ π * conjAvg u₂ π =
      ((Fintype.card (cubeH k 0) : ℚ) * (Fintype.card (cubeH k 1) : ℚ)) *
        ∑ π : Equiv.Perm (CubeIdx k), conjAvg w₀ π * conjAvg w₁ π * conjAvg u₂ π := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have h0 := conjAvg_orbitVec_transpose k 0 π; have h1 := conjAvg_orbitVec_transpose k 1 π
    calc
      _ = ((Fintype.card (cubeR k 0) : ℚ) * conjAvg u₀ π) *
          ((Fintype.card (cubeR k 1) : ℚ) * conjAvg u₁ π) * conjAvg u₂ π := by ring
      _ = ((Fintype.card (cubeH k 0) : ℚ) * sgn π * conjAvg w₀ π) *
          ((Fintype.card (cubeH k 1) : ℚ) * sgn π * conjAvg w₁ π) * conjAvg u₂ π := by rw [h0, h1]
      _ = (sgn π * sgn π) * (((Fintype.card (cubeH k 0) : ℚ) * (Fintype.card (cubeH k 1) : ℚ)) *
          (conjAvg w₀ π * conjAvg w₁ π * conjAvg u₂ π)) := by ring
      _ = _ := by rw [sgn_mul_self, one_mul]
  have hH_pos : 0 < (Fintype.card (cubeH k 0) : ℚ) * (Fintype.card (cubeH k 1) : ℚ) :=
    mul_pos (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨1, (cubeH k 0).one_mem⟩⟩))
      (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨1, (cubeH k 1).one_mem⟩⟩))
  have hLHS_pos : 0 < ∑ π : Equiv.Perm (CubeIdx k), conjAvg u₀ π * conjAvg u₁ π * conjAvg u₂ π :=
    pos_of_mul_pos_right (hbridge ▸ mul_pos hH_pos hRHS_pos) (by positivity)
  have hsq_sum_pos :
      0 < ∑ g : Equiv.Perm (CubeIdx k) × Equiv.Perm (CubeIdx k) × Equiv.Perm (CubeIdx k),
        ∑ f : (CubeIdx k → PairIdx k) × (CubeIdx k → PairIdx k) × (CubeIdx k → PairIdx k),
          (∑ π : Equiv.Perm (CubeIdx k), permAct g.1 u₀ (f.1 ∘ π) * permAct g.2.1 u₁ (f.2.1 ∘ π) *
              permAct g.2.2 u₂ (f.2.2 ∘ π)) ^ 2 := by
    rw [triple_sum_sq_eq u₀ u₁ u₂]; exact mul_pos hcard hLHS_pos
  by_contra hnone; push Not at hnone
  have hzero :
      (∑ g : Equiv.Perm (CubeIdx k) × Equiv.Perm (CubeIdx k) × Equiv.Perm (CubeIdx k),
        ∑ f : (CubeIdx k → PairIdx k) × (CubeIdx k → PairIdx k) × (CubeIdx k → PairIdx k),
          (∑ π : Equiv.Perm (CubeIdx k), permAct g.1 u₀ (f.1 ∘ π) * permAct g.2.1 u₁ (f.2.1 ∘ π) *
              permAct g.2.2 u₂ (f.2.2 ∘ π)) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun ⟨g₀, g₁, g₂⟩ _ ↦ Finset.sum_eq_zero fun ⟨f₀, f₁, f₂⟩ _ ↦ ?_
    have h := hnone ![g₀, g₁, g₂] ![f₀, f₁, f₂]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h
    rw [h]; simp
  linarith

private theorem fiber_perm_count {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f F : α → β) :
    (∑ π : Equiv.Perm α, if f ∘ π = F then (1 : ℚ) else 0) =
    (Fintype.card { π : Equiv.Perm α // f ∘ π = f } : ℚ) *
      if (∑ t : α, Finsupp.single (F t) (1 : ℕ)) = ∑ t : α, Finsupp.single (f t) 1 then
        1 else 0 := by
  by_cases hm : (∑ t : α, Finsupp.single (F t) (1 : ℕ)) = ∑ t : α, Finsupp.single (f t) 1
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hm hn), mul_one]
    have hcard_fiber : ∀ y : β,
        Fintype.card { t : α // F t = y } = Fintype.card { t : α // f t = y } := fun y ↦ by
      have hy := congrArg (Finsupp.applyAddHom y) hm
      simp only [map_sum, Finsupp.applyAddHom_apply, Finsupp.single_apply,
        Finset.sum_boole, Nat.cast_id] at hy
      simpa [Fintype.card_subtype, eq_comm] using hy
    let e : ∀ y : β, { t : α // F t = y } ≃ { t : α // f t = y } :=
      fun y ↦ Fintype.equivOfCardEq (hcard_fiber y)
    let π₀ : Equiv.Perm α :=
      ((Equiv.sigmaFiberEquiv F).symm.trans (Equiv.sigmaCongrRight e)).trans
        (Equiv.sigmaFiberEquiv f)
    have hπ₀ : f ∘ π₀ = F := funext fun t ↦ (e (F t) ⟨t, rfl⟩).2
    have hbij : (∑ π : Equiv.Perm α, if f ∘ π = F then (1 : ℚ) else 0) =
        ∑ π : Equiv.Perm α, if f ∘ π = f then (1 : ℚ) else 0 := by
      refine Fintype.sum_equiv (Equiv.mulRight π₀⁻¹) _ _ fun π ↦ ?_
      have hiff : f ∘ π = F ↔ f ∘ (π * π₀⁻¹) = f :=
        ⟨fun h ↦ funext fun t ↦ (congrFun h (π₀⁻¹ t)).trans (by
            simpa [Function.comp_apply] using (congrFun hπ₀ (π₀⁻¹ t)).symm),
          fun h ↦ funext fun t ↦ by
            simpa [Function.comp_apply, Equiv.Perm.mul_apply] using
              (congrFun h (π₀ t)).trans (congrFun hπ₀ t)⟩
      change (if f ∘ π = F then (1 : ℚ) else 0) = if f ∘ (π * π₀⁻¹) = f then 1 else 0
      simp only [hiff]
    rw [hbij]; simp [Finset.sum_boole, Fintype.card_subtype]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), mul_zero]
    refine Finset.sum_eq_zero fun π _ ↦ ?_
    have hne : f ∘ π ≠ F := fun h ↦ hm (by rw [← h]; exact Fintype.sum_equiv π _ _ (fun _ ↦ rfl))
    simp [hne]

private theorem exists_cubeInvPolyZ_ne_zero (k : ℕ) :
    ∃ g : Fin 3 → Equiv.Perm (CubeIdx k), cubeInvPolyZ k g ≠ 0 := by
  rcases exists_nonzero_orbit_pairing k with ⟨g, f, hfne⟩
  refine ⟨g, ?_⟩
  let fTuple : CubeIdx k → Fin 3 → PairIdx k := fun t j ↦ f j t
  let m : (Fin 3 → PairIdx k) →₀ ℕ := ∑ t : CubeIdx k, Finsupp.single (fTuple t) 1
  have hprod_monomial : ∀ (F : CubeIdx k → Fin 3 → PairIdx k),
      (∏ t : CubeIdx k, (MvPolynomial.X (F t) : MvPolynomial (Fin 3 → PairIdx k) ℤ)) =
      MvPolynomial.monomial (∑ t : CubeIdx k, Finsupp.single (F t) 1) 1 := fun F ↦
    Finset.induction_on (Finset.univ : Finset (CubeIdx k)) (by simp) fun a s ha ih ↦ by
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
  have hcoeff :
      (Fintype.card { π : Equiv.Perm (CubeIdx k) // fTuple ∘ π = fTuple } : ℚ) *
        ((cubeInvPolyZ k g).coeff m : ℚ) =
      ∑ π : Equiv.Perm (CubeIdx k),
        permAct (g 0) (orbitVec (cubeH k 0) (cubeProj k 0)) (f 0 ∘ π) *
        permAct (g 1) (orbitVec (cubeH k 1) (cubeProj k 1)) (f 1 ∘ π) *
        permAct (g 2) (orbitVec (cubeH k 2) (cubeProj k 2)) (f 2 ∘ π) := by
    have hLHS : ((cubeInvPolyZ k g).coeff m : ℚ) =
        ∑ h : (j : Fin 3) → cubeH k j, (∏ j : Fin 3, sgn (h j).1) *
          if (∑ t : CubeIdx k,
            Finsupp.single (fun j ↦ cubeProj k j ((h j).1 ((g j)⁻¹ t))) (1 : ℕ)) = m then
            1 else 0 := by
      simp only [cubeInvPolyZ, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
        hprod_monomial, MvPolynomial.coeff_monomial]
      push_cast; exact Finset.sum_congr rfl fun h _ ↦ by simp [sgn]
    rw [hLHS, Finset.mul_sum]
    have hRHS_prod : ∀ π : Equiv.Perm (CubeIdx k),
        permAct (g 0) (orbitVec (cubeH k 0) (cubeProj k 0)) (f 0 ∘ π) *
        permAct (g 1) (orbitVec (cubeH k 1) (cubeProj k 1)) (f 1 ∘ π) *
        permAct (g 2) (orbitVec (cubeH k 2) (cubeProj k 2)) (f 2 ∘ π) =
        ∑ h : (j : Fin 3) → cubeH k j, (∏ j : Fin 3, sgn (h j).1) *
          if fTuple ∘ π = fun t j ↦ cubeProj k j ((h j).1 ((g j)⁻¹ t)) then 1 else 0 := by
      intro π
      have h3 : permAct (g 0) (orbitVec (cubeH k 0) (cubeProj k 0)) (f 0 ∘ π) *
          permAct (g 1) (orbitVec (cubeH k 1) (cubeProj k 1)) (f 1 ∘ π) *
          permAct (g 2) (orbitVec (cubeH k 2) (cubeProj k 2)) (f 2 ∘ π) =
          ∏ j : Fin 3, ∑ hj : cubeH k j,
            if cubeProj k j ∘ hj.1 = (f j ∘ π) ∘ g j then sgn hj.1 else 0 := by
        rw [Fin.prod_univ_three]; rfl
      rw [h3, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have hiff : (∀ j : Fin 3, cubeProj k j ∘ (h j).1 = (f j ∘ π) ∘ g j) ↔
          fTuple ∘ π = fun t j ↦ cubeProj k j ((h j).1 ((g j)⁻¹ t)) :=
        ⟨fun hc ↦ funext fun t ↦ funext fun j ↦ by
            simpa [fTuple, Function.comp_def] using (congrFun (hc j) ((g j)⁻¹ t)).symm,
          fun hc j ↦ funext fun t ↦ by
            simpa [fTuple, Function.comp_def] using (congrFun (congrFun hc (g j t)) j).symm⟩
      by_cases hc : fTuple ∘ π = fun t j ↦ cubeProj k j ((h j).1 ((g j)⁻¹ t))
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn), mul_one]
        exact Finset.prod_congr rfl fun j _ ↦ by simp [hiff.mpr hc j]
      · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hc), mul_zero]
        have hne : ¬ ∀ j : Fin 3, cubeProj k j ∘ (h j).1 = (f j ∘ π) ∘ g j := mt hiff.mp hc
        push Not at hne; rcases hne with ⟨j, hj⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    simp_rw [hRHS_prod]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ ↦ by rw [← Finset.mul_sum, fiber_perm_count]; ring
  intro hzero; rw [hzero] at hcoeff
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, Int.cast_zero,
    mul_zero] at hcoeff
  exact hfne hcoeff.symm

/-! ### Transport to `Fin (k ^ 2)` and main theorems -/

private def pairEquiv (k : ℕ) : PairIdx k ≃ Fin (k ^ 2) :=
  finProdFinEquiv.trans (finCongr (by ring))

private def cubeIdxEquiv (k : ℕ) : (Fin 3 → PairIdx k) ≃ (Fin 3 → Fin (k ^ 2)) :=
  Equiv.arrowCongr (Equiv.refl (Fin 3)) (pairEquiv k)

/-- Existence of a nonzero homogeneous integral polynomial of degree `k^3` on order-3 tensors of
format `k^2 × k^2 × k^2` whose base change to every commutative ring `R` is
`SL_{k^2}(R)^3`-invariant. -/
theorem exists_nonzero_slCube_invariant_int.{u} (k : ℕ) :
    ∃ f : MvPolynomial (Fin 3 → Fin (k ^ 2)) ℤ,
      f ≠ 0 ∧ f.IsHomogeneous (k ^ 3) ∧
      ∀ (R : Type u) [CommRing R],
        IsSLCubeInvariant (MvPolynomial.map (Int.castRingHom R) f) := by
  rcases exists_cubeInvPolyZ_ne_zero k with ⟨g, hg⟩
  refine ⟨MvPolynomial.rename (cubeIdxEquiv k) (cubeInvPolyZ k g), ?_, ?_, ?_⟩
  · intro h0
    apply hg
    exact MvPolynomial.rename_injective (cubeIdxEquiv k) (cubeIdxEquiv k).injective
      (by simpa using h0)
  · exact (cubeInvPolyZ_isHomogeneous k g).rename_isHomogeneous
  · intro R _ A T
    let A' : Fin 3 → Matrix.SpecialLinearGroup (PairIdx k) R := fun j ↦
      ⟨(A j).1.submatrix (pairEquiv k) (pairEquiv k), by
        rw [Matrix.det_submatrix_equiv_self]
        exact (A j).2⟩
    let T' : (Fin 3 → PairIdx k) → R := T ∘ cubeIdxEquiv k
    rw [MvPolynomial.map_rename, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
    have hact : slCubeAction A T ∘ cubeIdxEquiv k = slCubeActionP A' T' := by
      ext x
      simp only [Function.comp_apply, slCubeAction_apply, slCubeActionP]
      exact (Fintype.sum_equiv (cubeIdxEquiv k) _ _ fun _ ↦ rfl).symm
    rw [hact]
    exact cubeInvPolyZ_eval_slCubeActionP k g A' T'

/-- Existence of a nonzero homogeneous `SL_{k^2}(K)^3`-invariant polynomial of degree `k^3` on
order-3 tensors `(K^{k^2})^{\otimes 3}` over any field `K` of characteristic `0` (the fundamental
Bürgisser–Ikenmeyer invariant). -/
theorem exists_nonzero_slCube_invariant {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    ∃ f : MvPolynomial (Fin 3 → Fin (k ^ 2)) K,
      f ≠ 0 ∧ f.IsHomogeneous (k ^ 3) ∧ IsSLCubeInvariant f := by
  rcases exists_nonzero_slCube_invariant_int k with ⟨f, hfne, hfhom, hfinv⟩
  refine ⟨MvPolynomial.map (Int.castRingHom K) f, ?_, hfhom.map _, hfinv K⟩
  intro h0
  apply hfne
  exact MvPolynomial.map_injective (Int.castRingHom K) Int.cast_injective (by simpa using h0)

/-- Concrete `k = 2` instantiation: there exists a nonzero homogeneous `SL_4(ℚ)^3`-invariant
polynomial of degree `8` on order-3 tensors of format `4 × 4 × 4`. -/
theorem exists_nonzero_slCube_invariant_two_rat :
    ∃ f : MvPolynomial (Fin 3 → Fin 4) ℚ,
      f ≠ 0 ∧ f.IsHomogeneous 8 ∧ IsSLCubeInvariant f := by
  simpa using exists_nonzero_slCube_invariant (K := ℚ) 2

end RepresentationTheory
