module

public import PaperLib.LinearAlgebra.SesquilinearForm.OddUnitaryGroup.Pseudoinvolution
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The Heisenberg Group, Trace, and Odd Form Parameters

This module develops Petrov's Heisenberg group attached to an anti-Hermitian twisted sesquilinear
form, its trace homomorphism, extremal subgroups, odd form parameters, even parts, and orthogonal
direct sums:

1. **Heisenberg group and right scalar action (`PaperLib.OddUnitary.Heisenberg`)**: `V × R` with
   `(u, r) * (v, s) = (u + v, r + s + B u v)`, inverse `(-u, -r + B u u)`, commutator
   `⁅(u, r), (v, s)⁆ = (0, B u v + σ (B u v))`, and right `R`-action
   `(u, r).act s = (op s • u, σ s * σ.invOne * r * s)` by group endomorphisms.
2. **Trace homomorphism (`PaperLib.OddUnitary.Heisenberg.trace`,
   `PaperLib.OddUnitary.Heisenberg.traceHom`)**: `tr(u, r) = r - σ r - B u u`, a group homomorphism
   into `(R, +)` satisfying `tr (ζ.act s) = σ s * σ.invOne * tr ζ * s` and the additive-deviation
   formula on `tr ζ = 0`.
3. **Minimal and maximal subgroups (`PaperLib.OddUnitary.Lmin`, `PaperLib.OddUnitary.Lmax`)**: the
   central `R`-stable subgroup `Lmin hB = {⟨0, r + σ r⟩ | r : R}` containing all commutators and
   the `R`-stable normal kernel `Lmax hB = ker tr` with `Lmin hB ≤ Lmax hB`.
4. **Odd form parameters (`PaperLib.OddUnitary.OddFormParameter`)**: `R`-stable subgroups `L` with
   `Lmin hB ≤ L ≤ Lmax hB`, carrying `SetLike`, `SubgroupClass`, `PartialOrder`, `BoundedOrder`
   (`min`, `max`), normality, `⟨-u, -σ r⟩ ∈ L`, even scalars `L.evenScalars : AddSubgroup R`,
   even vectors `L.evenVectors : Submodule Rᵐᵒᵖ V`, and orthogonal direct sums `L₁.prod L₂`.
5. **Concrete witnesses**: separation `Lmin < Lmax`, strictly intermediate parameters, even parts,
   and `prod_max` failure vs. validity over `ℤ` (`PaperLib.Ring.Pseudoinvolution.neg ℤ`,
   `PaperLib.Matrix.intSymmMatrix`, rank-`1` `intUnitForm`) and `GaussianInt`
   (`PaperLib.Ring.Pseudoinvolution.gaussianUnitI`, `PaperLib.Matrix.gaussianUnitIAntiHermMatrix`).

## Main declarations

* `PaperLib.OddUnitary.Heisenberg`, `PaperLib.OddUnitary.Heisenberg.toProd`,
  `PaperLib.OddUnitary.Heisenberg.commutator_eq`, `PaperLib.OddUnitary.Heisenberg.act`,
  `PaperLib.OddUnitary.Heisenberg.actHom`,
  `PaperLib.OddUnitary.Heisenberg.act_add_of_trace_eq_zero`: Heisenberg group and right `R`-action.
* `PaperLib.OddUnitary.Heisenberg.trace`, `PaperLib.OddUnitary.Heisenberg.traceHom`,
  `PaperLib.OddUnitary.Heisenberg.trace_act`: trace homomorphism and right-action equivariance.
* `PaperLib.OddUnitary.Lmin`, `PaperLib.OddUnitary.Lmax`, `PaperLib.OddUnitary.Lmin_le_Lmax`,
  `PaperLib.OddUnitary.Lmin_central`, `PaperLib.OddUnitary.commutator_mem_Lmin`,
  `PaperLib.OddUnitary.commutator_le_Lmin`: extremal subgroups.
* `PaperLib.OddUnitary.OddFormParameter`, `PaperLib.OddUnitary.OddFormParameter.min`,
  `PaperLib.OddUnitary.OddFormParameter.max`,
  `PaperLib.OddUnitary.OddFormParameter.inv_scalar_of_mem`,
  `PaperLib.OddUnitary.OddFormParameter.normal`,
  `PaperLib.OddUnitary.OddFormParameter.evenScalars`,
  `PaperLib.OddUnitary.OddFormParameter.evenVectors`,
  `PaperLib.OddUnitary.OddFormParameter.prod`: odd form parameters, even parts, and orthogonal
  direct sums.

## References

* V. A. Petrov, *Odd Unitary Groups*, Journal of Mathematical Sciences (2005),
  doi:10.1007/s10958-005-0372-z.
* A. J. Hahn and O. T. O'Meara, *The Classical Groups and K-Theory*, Grundlehren der
  mathematischen Wissenschaften 291, Springer-Verlag (1989), doi:10.1007/978-3-662-13152-7.
* N. Bourbaki, *Algèbre. Chapitre IX*, Springer-Verlag (2007), ISBN 978-3-540-35338-6.
-/

public section

open scoped commutatorElement

namespace PaperLib.OddUnitary

private lemma map_twist_conj {R : Type*} [Ring R] (σ : Ring.Pseudoinvolution R) (s x t : R) :
    σ (σ s * σ.invOne * x * t) = σ t * σ.invOne * σ x * s := by
  calc σ (σ s * σ.invOne * x * t)
      = σ t * σ.invOne * σ (σ s * σ.invOne * x) := σ.map_mul _ t
    _ = σ t * σ.invOne * (σ x * σ.invOne * σ (σ s * σ.invOne)) := by rw [σ.map_mul _ x]
    _ = σ t * σ.invOne * (σ x * σ.invOne * (σ 1 * s)) := by rw [σ.map_mul_invOne, σ.involutive]
    _ = σ t * σ.invOne * (σ x * (σ.invOne * σ 1) * s) := by simp only [mul_assoc]
    _ = σ t * σ.invOne * σ x * s := by
        rw [σ.invOne_mul_map_one, mul_one]; simp only [mul_assoc]

/-! ### Section 1: The Heisenberg Group and Right Scalar Action -/

/-- Petrov's **Heisenberg group** attached to an anti-Hermitian `σ`-sesquilinear form `B` on a
right `R`-module `V`, carried by `V × R` with `(u, r) * (v, s) = (u + v, r + s + B u v)`. -/
@[ext]
structure Heisenberg {R : Type*} [Ring R] {σ : Ring.Pseudoinvolution R} {V : Type*}
    [AddCommGroup V] [Module Rᵐᵒᵖ V] {B : σ.SesqForm V} (hB : B.IsAntiHermitian) where
  /-- The vector component in `V`. -/
  vec : V
  /-- The scalar component in `R`. -/
  scalar : R

namespace Heisenberg

section Group

variable {R : Type*} [Ring R] {σ : Ring.Pseudoinvolution R}
variable {V : Type*} [AddCommGroup V] [Module Rᵐᵒᵖ V]
variable {B : σ.SesqForm V} {hB : B.IsAntiHermitian}

/-- The canonical coordinate equivalence between `Heisenberg hB` and `V × R`. -/
def toProd (hB : B.IsAntiHermitian) : Heisenberg hB ≃ V × R where
  toFun x := (x.vec, x.scalar)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `Heisenberg.toProd`. -/
theorem toProd_def (hB : B.IsAntiHermitian) :
    toProd hB = ⟨fun x ↦ (x.vec, x.scalar), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by
  rfl

/-- Evaluating `Heisenberg.toProd` yields `(x.vec, x.scalar)`. -/
@[simp, grind =]
theorem toProd_apply (x : Heisenberg hB) : toProd hB x = (x.vec, x.scalar) := by rfl

/-- Evaluating `(Heisenberg.toProd hB).symm` builds `⟨p.1, p.2⟩`. -/
@[simp, grind =]
theorem toProd_symm_apply (p : V × R) : (toProd hB).symm p = ⟨p.1, p.2⟩ := by rfl

/-- Identity element `(0, 0)` of `Heisenberg hB`. -/
instance : One (Heisenberg hB) := ⟨⟨0, 0⟩⟩

/-- Multiplication `(u, r) * (v, s) = (u + v, r + s + B u v)` on `Heisenberg hB`. -/
instance : Mul (Heisenberg hB) :=
  ⟨fun x y ↦ ⟨x.vec + y.vec, x.scalar + y.scalar + B x.vec y.vec⟩⟩

/-- Inversion `(u, r)⁻¹ = (-u, -r + B u u)` on `Heisenberg hB`. -/
instance : Inv (Heisenberg hB) := ⟨fun x ↦ ⟨-x.vec, -x.scalar + B x.vec x.vec⟩⟩

/-- Definitional unfolding of `(1 : Heisenberg hB)`. -/
theorem one_def : (1 : Heisenberg hB) = ⟨0, 0⟩ := rfl

/-- Definitional unfolding of `x * y` in `Heisenberg hB`. -/
theorem mul_def (x y : Heisenberg hB) :
    x * y = ⟨x.vec + y.vec, x.scalar + y.scalar + B x.vec y.vec⟩ := rfl

/-- Definitional unfolding of `x⁻¹` in `Heisenberg hB`. -/
theorem inv_def (x : Heisenberg hB) : x⁻¹ = ⟨-x.vec, -x.scalar + B x.vec x.vec⟩ := rfl

/-- The vector coordinate of `1` in `Heisenberg hB` is `0`. -/
@[simp, grind =] theorem one_vec : (1 : Heisenberg hB).vec = 0 := rfl

/-- The scalar coordinate of `1` in `Heisenberg hB` is `0`. -/
@[simp, grind =] theorem one_scalar : (1 : Heisenberg hB).scalar = 0 := rfl

/-- The vector coordinate of `x * y` is `x.vec + y.vec`. -/
@[simp, grind =] theorem mul_vec (x y : Heisenberg hB) : (x * y).vec = x.vec + y.vec := rfl

/-- The scalar coordinate of `x * y` is `x.scalar + y.scalar + B x.vec y.vec`. -/
@[simp, grind =]
theorem mul_scalar (x y : Heisenberg hB) :
    (x * y).scalar = x.scalar + y.scalar + B x.vec y.vec := rfl

/-- The vector coordinate of `x⁻¹` is `-x.vec`. -/
@[simp, grind =] theorem inv_vec (x : Heisenberg hB) : x⁻¹.vec = -x.vec := rfl

/-- The scalar coordinate of `x⁻¹` is `-x.scalar + B x.vec x.vec`. -/
@[simp, grind =]
theorem inv_scalar (x : Heisenberg hB) : x⁻¹.scalar = -x.scalar + B x.vec x.vec := rfl

/-- Group structure on `Heisenberg hB`. -/
instance : Group (Heisenberg hB) where
  mul_assoc x y z := by
    ext <;> simp only [mul_vec, mul_scalar, Ring.Pseudoinvolution.SesqForm.map_add_left,
      Ring.Pseudoinvolution.SesqForm.map_add_right] <;> abel
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  inv_mul_cancel x := by ext <;> simp

/-- The vector coordinate of `x / y` is `x.vec - y.vec`. -/
theorem div_vec (x y : Heisenberg hB) : (x / y).vec = x.vec - y.vec := by
  rw [div_eq_mul_inv, mul_vec, inv_vec, sub_eq_add_neg]

/-- The scalar coordinate of `x / y` is `x.scalar - y.scalar + B y.vec y.vec - B x.vec y.vec`. -/
theorem div_scalar (x y : Heisenberg hB) :
    (x / y).scalar = x.scalar - y.scalar + B y.vec y.vec - B x.vec y.vec := by
  rw [div_eq_mul_inv, mul_scalar, inv_vec, inv_scalar,
    Ring.Pseudoinvolution.SesqForm.map_neg_right]
  abel

/-- Commutator formula in `Heisenberg hB`: `⁅x, y⁆ = ⟨0, B x.vec y.vec + σ (B x.vec y.vec)⟩`. -/
theorem commutator_eq (x y : Heisenberg hB) :
    ⁅x, y⁆ = ⟨0, B x.vec y.vec + σ (B x.vec y.vec)⟩ := by
  have hswap : -B y.vec x.vec = σ (B x.vec y.vec) := by rw [hB.eq y.vec x.vec, neg_neg]
  ext
  · simp [commutatorElement_def]
  · simp only [commutatorElement_def, mul_vec, mul_scalar, inv_vec, inv_scalar,
      Ring.Pseudoinvolution.SesqForm.map_add_left, Ring.Pseudoinvolution.SesqForm.map_neg_left,
      Ring.Pseudoinvolution.SesqForm.map_neg_right]
    rw [← hswap]; abel

/-! ### Section 2: Right Scalar Action and Trace Homomorphism -/

/-- The right `R`-action on `Heisenberg hB`:
`(u, r).act s = (op s • u, σ s * σ.invOne * r * s)`. -/
def act (x : Heisenberg hB) (s : R) : Heisenberg hB :=
  ⟨MulOpposite.op s • x.vec, σ s * σ.invOne * x.scalar * s⟩

/-- Definitional unfolding of `Heisenberg.act`. -/
theorem act_def (x : Heisenberg hB) (s : R) :
    x.act s = ⟨MulOpposite.op s • x.vec, σ s * σ.invOne * x.scalar * s⟩ := by rfl

/-- The vector coordinate of `x.act s` is `MulOpposite.op s • x.vec`. -/
@[simp, grind =]
theorem act_vec (x : Heisenberg hB) (s : R) : (x.act s).vec = MulOpposite.op s • x.vec := by rfl

/-- The scalar coordinate of `x.act s` is `σ s * σ.invOne * x.scalar * s`. -/
@[simp, grind =]
theorem act_scalar (x : Heisenberg hB) (s : R) :
    (x.act s).scalar = σ s * σ.invOne * x.scalar * s := by rfl

/-- Acting by `1` fixes every element of `Heisenberg hB`. -/
@[simp, grind =] theorem act_one (x : Heisenberg hB) : x.act 1 = x := by ext <;> simp

/-- Acting on `1` fixes `1`. -/
@[simp, grind =] theorem one_act (s : R) : (1 : Heisenberg hB).act s = 1 := by ext <;> simp

/-- Acting by `0` maps every element of `Heisenberg hB` to `1`. -/
@[simp, grind =] theorem act_zero (x : Heisenberg hB) : x.act 0 = 1 := by ext <;> simp

/-- Associativity of the right `R`-action: `(x.act s).act t = x.act (s * t)`. -/
@[simp, grind =]
theorem act_mul_scalar (x : Heisenberg hB) (s t : R) : (x.act s).act t = x.act (s * t) := by
  ext
  · simp [MulOpposite.op_mul, mul_smul]
  · simp only [act_scalar, Ring.Pseudoinvolution.map_mul, mul_assoc]

/-- The right `R`-action distributes over Heisenberg multiplication. -/
theorem act_mul (x y : Heisenberg hB) (s : R) : (x * y).act s = x.act s * y.act s := by
  ext
  · simp [smul_add]
  · simp only [act_scalar, mul_scalar, act_vec, Ring.Pseudoinvolution.SesqForm.map_smul_left,
      Ring.Pseudoinvolution.SesqForm.map_smul_right, mul_add, add_mul, mul_assoc]

/-- The right `R`-action commutes with Heisenberg inversion. -/
theorem act_inv (x : Heisenberg hB) (s : R) : x⁻¹.act s = (x.act s)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← act_mul, inv_mul_cancel, one_act]

/-- Each scalar `s : R` acts on `Heisenberg hB` as a group endomorphism. -/
def actHom (hB : B.IsAntiHermitian) (s : R) : Heisenberg hB →* Heisenberg hB where
  toFun := fun x : Heisenberg hB ↦ x.act s
  map_one' := one_act s
  map_mul' x y := act_mul x y s

/-- Definitional unfolding of `Heisenberg.actHom`. -/
theorem actHom_def (hB : B.IsAntiHermitian) (s : R) :
    actHom hB s = ⟨⟨fun x ↦ x.act s, one_act s⟩, fun x y ↦ act_mul x y s⟩ := by rfl

/-- Evaluating `Heisenberg.actHom hB s` agrees with `act`. -/
@[simp, grind =]
theorem actHom_apply (s : R) (x : Heisenberg hB) : actHom hB s x = x.act s := by rfl

/-- `actHom hB 1` is the identity endomorphism. -/
theorem actHom_one (hB : B.IsAntiHermitian) :
    actHom hB 1 = MonoidHom.id (Heisenberg hB) := by ext x <;> simp

/-- Composition of `actHom` in reverse order: `actHom hB t ∘* actHom hB s = actHom hB (s * t)`. -/
theorem actHom_comp (hB : B.IsAntiHermitian) (s t : R) :
    (actHom hB t).comp (actHom hB s) = actHom hB (s * t) := by ext x <;> simp

/-- The **trace map** `tr(u, r) = r - σ r - B u u` from `Heisenberg hB` to `R`. -/
def trace (x : Heisenberg hB) : R := x.scalar - σ x.scalar - B x.vec x.vec

/-- Definitional unfolding of `Heisenberg.trace`. -/
theorem trace_def (x : Heisenberg hB) : x.trace = x.scalar - σ x.scalar - B x.vec x.vec := by rfl

/-- Evaluating `trace` on `⟨u, r⟩` yields `r - σ r - B u u`. -/
@[simp, grind =]
theorem trace_mk (u : V) (r : R) : (⟨u, r⟩ : Heisenberg hB).trace = r - σ r - B u u := by rfl

/-- The trace of `1` in `Heisenberg hB` is `0`. -/
@[simp, grind =] theorem trace_one : (1 : Heisenberg hB).trace = 0 := by simp [trace_def]

/-- `trace` is a homomorphism `(Heisenberg hB, *) → (R, +)`. -/
@[simp, grind =]
theorem trace_mul (x y : Heisenberg hB) : (x * y).trace = x.trace + y.trace := by
  simp only [trace_def, mul_scalar, mul_vec, map_add,
    Ring.Pseudoinvolution.SesqForm.map_add_left, Ring.Pseudoinvolution.SesqForm.map_add_right]
  rw [hB.swap x.vec y.vec]; abel

/-- `trace` sends inverses to negatives. -/
@[simp, grind =]
theorem trace_inv (x : Heisenberg hB) : x⁻¹.trace = -x.trace := by
  apply eq_neg_of_add_eq_zero_left
  rw [← trace_mul, inv_mul_cancel, trace_one]

/-- `trace` sends division to subtraction. -/
theorem trace_div (x y : Heisenberg hB) : (x / y).trace = x.trace - y.trace := by
  rw [div_eq_mul_inv, trace_mul, trace_inv, sub_eq_add_neg]

/-- Right-action equivariance of `trace`: `(x.act s).trace = σ s * σ.invOne * x.trace * s`. -/
@[simp, grind =]
theorem trace_act (x : Heisenberg hB) (s : R) :
    (x.act s).trace = σ s * σ.invOne * x.trace * s := by
  simp only [trace_def, act_scalar, act_vec, map_twist_conj,
    Ring.Pseudoinvolution.SesqForm.map_smul_left, Ring.Pseudoinvolution.SesqForm.map_smul_right]
  simp only [mul_sub, sub_mul, mul_assoc]

/-- Additive deviation of the right `R`-action on trace-zero elements: if `x.trace = 0`, then
`x.act (s₁ + s₂) = x.act s₁ * x.act s₂ * ⟨0, y + σ y⟩` with `y = σ s₂ * σ.invOne * x.scalar * s₁`.
-/
theorem act_add_of_trace_eq_zero {x : Heisenberg hB} (hx : x.trace = 0) (s₁ s₂ : R) :
    x.act (s₁ + s₂) = x.act s₁ * x.act s₂ *
      ⟨0, σ s₂ * σ.invOne * x.scalar * s₁ + σ (σ s₂ * σ.invOne * x.scalar * s₁)⟩ := by
  have hBxx : B x.vec x.vec = x.scalar - σ x.scalar := (sub_eq_zero.mp hx).symm
  ext
  · simp [MulOpposite.op_add, add_smul]
  · simp only [act_scalar, mul_scalar, act_vec, map_add, add_mul, mul_add,
      Ring.Pseudoinvolution.SesqForm.map_smul_left, Ring.Pseudoinvolution.SesqForm.map_smul_right,
      Ring.Pseudoinvolution.SesqForm.map_zero_right, add_zero, map_twist_conj]
    rw [hBxx]
    simp only [mul_sub, sub_mul, mul_assoc]
    abel

/-- `trace` bundled as a group homomorphism `Heisenberg hB →* Multiplicative R`. -/
def traceHom (hB : B.IsAntiHermitian) : Heisenberg hB →* Multiplicative R where
  toFun := fun x : Heisenberg hB ↦ Multiplicative.ofAdd x.trace
  map_one' := by simp
  map_mul' x y := by simp

/-- Definitional unfolding of `Heisenberg.traceHom`. -/
theorem traceHom_def (hB : B.IsAntiHermitian) :
    traceHom hB = ⟨⟨fun x ↦ Multiplicative.ofAdd x.trace, by simp⟩, fun x y ↦ by simp⟩ := by rfl

/-- Evaluating `Heisenberg.traceHom hB` gives `Multiplicative.ofAdd x.trace`. -/
@[simp, grind =]
theorem traceHom_apply (x : Heisenberg hB) :
    traceHom hB x = Multiplicative.ofAdd x.trace := by rfl

end Group

end Heisenberg

/-! ### Section 3: Minimal and Maximal Odd Form Subgroups -/

section ExtremalSubgroups

variable {R : Type*} [Ring R] {σ : Ring.Pseudoinvolution R}
variable {V : Type*} [AddCommGroup V] [Module Rᵐᵒᵖ V] {B : σ.SesqForm V}

/-- The minimal odd form subgroup `Lmin hB := {⟨0, r + σ r⟩ | r : R}` of `Heisenberg hB`. -/
def Lmin (hB : B.IsAntiHermitian) : Subgroup (Heisenberg hB) where
  carrier := {ζ : Heisenberg hB | ∃ r : R, ζ = ⟨0, r + σ r⟩}
  one_mem' := ⟨0, by ext <;> simp⟩
  mul_mem' := by
    rintro ζ₁ ζ₂ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩
    refine ⟨r₁ + r₂, ?_⟩
    ext <;> simp [map_add]; abel
  inv_mem' := by
    rintro ζ ⟨r, rfl⟩
    refine ⟨-r, ?_⟩
    ext <;> simp [map_neg]; abel

/-- Definitional unfolding of `Lmin`. -/
theorem Lmin_def (hB : B.IsAntiHermitian) :
    (Lmin hB : Set (Heisenberg hB)) = {ζ : Heisenberg hB | ∃ r : R, ζ = ⟨0, r + σ r⟩} := by rfl

/-- Membership characterization for `Lmin hB`. -/
@[grind =]
theorem mem_Lmin_iff (hB : B.IsAntiHermitian) {ζ : Heisenberg hB} :
    ζ ∈ Lmin hB ↔ ∃ r : R, ζ = ⟨0, r + σ r⟩ := Iff.rfl

/-- Every element `⟨0, r + σ r⟩` lies in `Lmin hB`. -/
theorem mk_zero_add_conj_mem_Lmin (hB : B.IsAntiHermitian) (r : R) :
    (⟨0, r + σ r⟩ : Heisenberg hB) ∈ Lmin hB := ⟨r, rfl⟩

/-- Every element of `Lmin hB` has zero vector component. -/
theorem vec_eq_zero_of_mem_Lmin (hB : B.IsAntiHermitian) {ζ : Heisenberg hB}
    (hζ : ζ ∈ Lmin hB) : ζ.vec = 0 := by
  obtain ⟨r, rfl⟩ := (mem_Lmin_iff hB).mp hζ; rfl

/-- The maximal odd form subgroup `Lmax hB := ker trace` of `Heisenberg hB`. -/
def Lmax (hB : B.IsAntiHermitian) : Subgroup (Heisenberg hB) where
  carrier := {ζ : Heisenberg hB | ζ.trace = 0}
  one_mem' := Heisenberg.trace_one
  mul_mem' {ζ₁ ζ₂} h₁ h₂ := by
    change (ζ₁ * ζ₂).trace = 0; rw [Heisenberg.trace_mul, h₁, h₂, add_zero]
  inv_mem' {ζ} hζ := by
    change ζ⁻¹.trace = 0; rw [Heisenberg.trace_inv, hζ, neg_zero]

/-- Definitional unfolding of `Lmax`. -/
theorem Lmax_def (hB : B.IsAntiHermitian) :
    (Lmax hB : Set (Heisenberg hB)) = {ζ : Heisenberg hB | ζ.trace = 0} := by rfl

/-- Membership characterization for `Lmax hB`. -/
@[simp, grind =]
theorem mem_Lmax_iff (hB : B.IsAntiHermitian) {ζ : Heisenberg hB} :
    ζ ∈ Lmax hB ↔ ζ.trace = 0 := Iff.rfl

/-- `Lmax hB` coincides with the kernel of `Heisenberg.traceHom hB`. -/
theorem Lmax_eq_ker (hB : B.IsAntiHermitian) : Lmax hB = (Heisenberg.traceHom hB).ker := by
  ext ζ; simp [mem_Lmax_iff, MonoidHom.mem_ker, Heisenberg.traceHom_apply]

/-- The minimal subgroup is contained in the maximal subgroup: `Lmin hB ≤ Lmax hB`. -/
theorem Lmin_le_Lmax (hB : B.IsAntiHermitian) : Lmin hB ≤ Lmax hB := by
  intro ζ hζ
  obtain ⟨r, rfl⟩ := (mem_Lmin_iff hB).mp hζ
  rw [mem_Lmax_iff, Heisenberg.trace_mk, map_add, σ.involutive,
    Ring.Pseudoinvolution.SesqForm.map_zero_left, sub_zero, add_comm (σ r) r, sub_self]

/-- `Lmin hB` is central in `Heisenberg hB`. -/
theorem Lmin_central (hB : B.IsAntiHermitian) : Lmin hB ≤ Subgroup.center (Heisenberg hB) := by
  intro ζ hζ
  obtain ⟨r, rfl⟩ := (mem_Lmin_iff hB).mp hζ
  rw [Subgroup.mem_center_iff]
  intro x; ext <;> simp [add_comm]

/-- Elements of `Lmin hB` commute with all elements of `Heisenberg hB`. -/
theorem mul_comm_of_mem_Lmin (hB : B.IsAntiHermitian) {ζ : Heisenberg hB} (hζ : ζ ∈ Lmin hB)
    (x : Heisenberg hB) : ζ * x = x * ζ :=
  (Subgroup.mem_center_iff.mp (Lmin_central hB hζ) x).symm

/-- `Lmin hB` is normal in `Heisenberg hB`. -/
instance Lmin_normal (hB : B.IsAntiHermitian) : (Lmin hB).Normal :=
  Subgroup.normal_of_le_center (Lmin_central hB)

/-- `Lmax hB` is normal in `Heisenberg hB`. -/
instance Lmax_normal (hB : B.IsAntiHermitian) : (Lmax hB).Normal :=
  Lmax_eq_ker hB ▸ (Heisenberg.traceHom hB).normal_ker

/-- `Lmin hB` is stable under the right `R`-action `Heisenberg.act`. -/
theorem Lmin_act_mem (hB : B.IsAntiHermitian) {ζ : Heisenberg hB} (hζ : ζ ∈ Lmin hB) (s : R) :
    ζ.act s ∈ Lmin hB := by
  obtain ⟨r, rfl⟩ := (mem_Lmin_iff hB).mp hζ
  refine ⟨σ s * σ.invOne * r * s, ?_⟩
  ext
  · simp
  · simp only [Heisenberg.act_scalar, map_twist_conj, mul_add, add_mul]

/-- `Lmax hB` is stable under the right `R`-action `Heisenberg.act`. -/
theorem Lmax_act_mem (hB : B.IsAntiHermitian) {ζ : Heisenberg hB} (hζ : ζ ∈ Lmax hB) (s : R) :
    ζ.act s ∈ Lmax hB := by
  rw [mem_Lmax_iff, Heisenberg.trace_act, (mem_Lmax_iff hB).mp hζ, mul_zero, zero_mul]

/-- Every commutator in `Heisenberg hB` lies in `Lmin hB`. -/
theorem commutator_mem_Lmin (hB : B.IsAntiHermitian) (x y : Heisenberg hB) :
    ⁅x, y⁆ ∈ Lmin hB := by
  rw [Heisenberg.commutator_eq]; exact mk_zero_add_conj_mem_Lmin hB (B x.vec y.vec)

/-- The commutator subgroup of `Heisenberg hB` is contained in `Lmin hB`. -/
theorem commutator_le_Lmin (hB : B.IsAntiHermitian) :
    _root_.commutator (Heisenberg hB) ≤ Lmin hB :=
  Subgroup.commutator_le.mpr fun x _ y _ ↦ commutator_mem_Lmin hB x y

end ExtremalSubgroups

/-! ### Section 4: Odd Form Parameters, Even Parts, and Orthogonal Direct Sums -/

/-- An **odd form parameter** for an anti-Hermitian `σ`-sesquilinear space `(V, B)` is an
`R`-stable subgroup `L ≤ Heisenberg hB` bounded between `Lmin hB` and `Lmax hB`. -/
structure OddFormParameter {R : Type*} [Ring R] {σ : Ring.Pseudoinvolution R} {V : Type*}
    [AddCommGroup V] [Module Rᵐᵒᵖ V] {B : σ.SesqForm V} (hB : B.IsAntiHermitian) where
  /-- The underlying subgroup of `Heisenberg hB`. -/
  toSubgroup : Subgroup (Heisenberg hB)
  /-- Containment of the minimal subgroup `Lmin hB`. -/
  Lmin_le' : Lmin hB ≤ toSubgroup
  /-- Containment inside the maximal subgroup `Lmax hB = ker trace`. -/
  le_max' : toSubgroup ≤ Lmax hB
  /-- Stability under the right `R`-action `Heisenberg.act`. -/
  act_mem' : ∀ {ζ : Heisenberg hB}, ζ ∈ toSubgroup → ∀ s : R, ζ.act s ∈ toSubgroup

namespace OddFormParameter

section Basic

variable {R : Type*} [Ring R] {σ : Ring.Pseudoinvolution R}
variable {V : Type*} [AddCommGroup V] [Module Rᵐᵒᵖ V]
variable {B : σ.SesqForm V} {hB : B.IsAntiHermitian}

/-- `SetLike` instance viewing `L : OddFormParameter hB` as a subset of `Heisenberg hB`. -/
instance : SetLike (OddFormParameter hB) (Heisenberg hB) where
  coe L := L.toSubgroup
  coe_injective L₁ L₂ h := by cases L₁; cases L₂; congr; exact SetLike.coe_injective h

/-- `SubgroupClass` instance for `OddFormParameter hB`. -/
instance : SubgroupClass (OddFormParameter hB) (Heisenberg hB) where
  one_mem L := L.toSubgroup.one_mem
  mul_mem {L} := L.toSubgroup.mul_mem
  inv_mem {L} := L.toSubgroup.inv_mem

/-- Two odd form parameters are equal if and only if they have the same elements. -/
@[ext]
theorem ext {L₁ L₂ : OddFormParameter hB} (h : ∀ ζ : Heisenberg hB, ζ ∈ L₁ ↔ ζ ∈ L₂) : L₁ = L₂ :=
  SetLike.ext h

/-- Membership in `L.toSubgroup` agrees with membership in `L`. -/
@[simp, grind =]
theorem mem_toSubgroup (L : OddFormParameter hB) (ζ : Heisenberg hB) :
    ζ ∈ L.toSubgroup ↔ ζ ∈ L := Iff.rfl

/-- Coercion of `L.toSubgroup` to `Set (Heisenberg hB)` agrees with coercion of `L`. -/
theorem coe_toSubgroup (L : OddFormParameter hB) :
    (L.toSubgroup : Set (Heisenberg hB)) = L := rfl

/-- `OddFormParameter.toSubgroup` is injective. -/
theorem toSubgroup_injective :
    Function.Injective (toSubgroup : OddFormParameter hB → Subgroup (Heisenberg hB)) :=
  fun L₁ L₂ _ ↦ by cases L₁; cases L₂; congr

/-- Two odd form parameters are equal if and only if their underlying subgroups are equal. -/
theorem toSubgroup_inj {L₁ L₂ : OddFormParameter hB} : L₁.toSubgroup = L₂.toSubgroup ↔ L₁ = L₂ :=
  toSubgroup_injective.eq_iff

/-- Inclusion partial order on `OddFormParameter hB`. -/
instance : PartialOrder (OddFormParameter hB) := .ofSetLike (OddFormParameter hB)

/-- Every odd form parameter contains `Lmin hB`. -/
theorem Lmin_le (L : OddFormParameter hB) : Lmin hB ≤ L.toSubgroup := L.Lmin_le'

/-- Every odd form parameter is contained in `Lmax hB`. -/
theorem le_Lmax (L : OddFormParameter hB) : L.toSubgroup ≤ Lmax hB := L.le_max'

/-- Every odd form parameter is closed under the right `R`-action `Heisenberg.act`. -/
theorem act_mem (L : OddFormParameter hB) {ζ : Heisenberg hB} (hζ : ζ ∈ L) (s : R) :
    ζ.act s ∈ L := L.act_mem' hζ s

/-- Elements of `Lmin hB` lie in every odd form parameter `L`. -/
theorem mem_of_mem_Lmin (L : OddFormParameter hB) {ζ : Heisenberg hB} (hζ : ζ ∈ Lmin hB) :
    ζ ∈ L := L.Lmin_le' hζ

/-- Every element of an odd form parameter lies in `Lmax hB`. -/
theorem mem_Lmax_of_mem (L : OddFormParameter hB) {ζ : Heisenberg hB} (hζ : ζ ∈ L) :
    ζ ∈ Lmax hB := L.le_max' hζ

/-- Every element of an odd form parameter has zero trace. -/
theorem trace_eq_zero_of_mem (L : OddFormParameter hB) {ζ : Heisenberg hB} (hζ : ζ ∈ L) :
    ζ.trace = 0 := (mem_Lmax_iff hB).mp (L.le_max' hζ)

/-- Every `(u, r) ∈ L` satisfies `r - σ r = B u u`. -/
theorem scalar_sub_conj_of_mem (L : OddFormParameter hB) {u : V} {r : R}
    (h : (⟨u, r⟩ : Heisenberg hB) ∈ L) : r - σ r = B u u :=
  sub_eq_zero.mp (L.trace_eq_zero_of_mem h)

/-- The minimal odd form parameter `OddFormParameter.min hB`, carried by `Lmin hB`. -/
def min (hB : B.IsAntiHermitian) : OddFormParameter hB where
  toSubgroup := Lmin hB
  Lmin_le' := le_rfl
  le_max' := Lmin_le_Lmax hB
  act_mem' hζ s := Lmin_act_mem hB hζ s

/-- The maximal odd form parameter `OddFormParameter.max hB`, carried by `Lmax hB`. -/
def max (hB : B.IsAntiHermitian) : OddFormParameter hB where
  toSubgroup := Lmax hB
  Lmin_le' := Lmin_le_Lmax hB
  le_max' := le_rfl
  act_mem' hζ s := Lmax_act_mem hB hζ s

/-- The underlying subgroup of `OddFormParameter.min hB` is `Lmin hB`. -/
@[simp, grind =]
theorem toSubgroup_min (hB : B.IsAntiHermitian) : (min hB).toSubgroup = Lmin hB := by rfl

/-- The underlying subgroup of `OddFormParameter.max hB` is `Lmax hB`. -/
@[simp, grind =]
theorem toSubgroup_max (hB : B.IsAntiHermitian) : (max hB).toSubgroup = Lmax hB := by rfl

/-- Membership characterization for `OddFormParameter.min hB`. -/
@[simp, grind =]
theorem mem_min_iff (hB : B.IsAntiHermitian) {ζ : Heisenberg hB} : ζ ∈ min hB ↔ ζ ∈ Lmin hB :=
  Iff.rfl

/-- Membership characterization for `OddFormParameter.max hB`. -/
@[simp, grind =]
theorem mem_max_iff (hB : B.IsAntiHermitian) {ζ : Heisenberg hB} : ζ ∈ max hB ↔ ζ ∈ Lmax hB :=
  Iff.rfl

/-- Bottom element `min hB` in `OddFormParameter hB`. -/
instance : Bot (OddFormParameter hB) := ⟨min hB⟩

/-- Top element `max hB` in `OddFormParameter hB`. -/
instance : Top (OddFormParameter hB) := ⟨max hB⟩

/-- Bounded order structure on `OddFormParameter hB`, with `⊥ = min hB` and `⊤ = max hB`. -/
instance : BoundedOrder (OddFormParameter hB) where
  le_top L := by exact L.le_max'
  bot_le L := by exact L.Lmin_le'

/-- `⊥` in `OddFormParameter hB` equals `OddFormParameter.min hB`. -/
theorem bot_eq_min (hB : B.IsAntiHermitian) : (⊥ : OddFormParameter hB) = min hB := rfl

/-- `⊤` in `OddFormParameter hB` equals `OddFormParameter.max hB`. -/
theorem top_eq_max (hB : B.IsAntiHermitian) : (⊤ : OddFormParameter hB) = max hB := rfl

/-- `min hB ≤ max hB`. -/
theorem min_le_max (hB : B.IsAntiHermitian) : min hB ≤ max hB := Lmin_le_Lmax hB

/-- On any trace-zero element `⟨u, r⟩`, the Heisenberg inverse is `⟨-u, -σ r⟩`. -/
theorem inv_eq_mk_neg_conj_of_trace_eq_zero {u : V} {r : R}
    (htr : (⟨u, r⟩ : Heisenberg hB).trace = 0) :
    (⟨u, r⟩ : Heisenberg hB)⁻¹ = ⟨-u, -σ r⟩ := by
  have hsub : r - σ r = B u u := sub_eq_zero.mp htr
  ext
  · rfl
  · rw [Heisenberg.inv_scalar, ← hsub, sub_eq_add_neg, ← add_assoc, neg_add_cancel, zero_add]

/-- Every `⟨u, r⟩ ∈ L` satisfies `⟨-u, -σ r⟩ ∈ L`. -/
theorem inv_scalar_of_mem (L : OddFormParameter hB) {u : V} {r : R}
    (h : (⟨u, r⟩ : Heisenberg hB) ∈ L) : (⟨-u, -σ r⟩ : Heisenberg hB) ∈ L := by
  rw [← inv_eq_mk_neg_conj_of_trace_eq_zero (L.trace_eq_zero_of_mem h)]
  exact inv_mem h

/-- Every odd form parameter is a normal subgroup of `Heisenberg hB`. -/
instance normal (L : OddFormParameter hB) : L.toSubgroup.Normal :=
  Subgroup.Normal.of_commutator_le (G := Heisenberg hB) ((commutator_le_Lmin hB).trans L.Lmin_le')

/-! #### Even Scalars and Even Vectors -/

/-- The **even scalars** `L_ev := {a : R | ⟨0, a⟩ ∈ L}` of an odd form parameter `L`, forming
an additive subgroup of `R`. -/
def evenScalars (L : OddFormParameter hB) : AddSubgroup R where
  carrier := {a : R | (⟨0, a⟩ : Heisenberg hB) ∈ L}
  zero_mem' := one_mem L
  add_mem' {a b} ha hb := by
    have hmul : (⟨0, a⟩ : Heisenberg hB) * ⟨0, b⟩ = ⟨0, a + b⟩ := by ext <;> simp
    change (⟨0, a + b⟩ : Heisenberg hB) ∈ L
    rw [← hmul]; exact mul_mem ha hb
  neg_mem' {a} ha := by
    have hinv : (⟨0, a⟩ : Heisenberg hB)⁻¹ = ⟨0, -a⟩ := by ext <;> simp
    change (⟨0, -a⟩ : Heisenberg hB) ∈ L
    rw [← hinv]; exact inv_mem ha

/-- Definitional unfolding of `OddFormParameter.evenScalars`. -/
theorem evenScalars_def (L : OddFormParameter hB) :
    (L.evenScalars : Set R) = {a : R | (⟨0, a⟩ : Heisenberg hB) ∈ L} := by rfl

/-- Membership characterization for `L.evenScalars`. -/
@[simp, grind =]
theorem mem_evenScalars_iff (L : OddFormParameter hB) {a : R} :
    a ∈ L.evenScalars ↔ (⟨0, a⟩ : Heisenberg hB) ∈ L := Iff.rfl

/-- Every trace `r + σ r` belongs to `L.evenScalars`. -/
theorem add_conj_mem_evenScalars (L : OddFormParameter hB) (r : R) : r + σ r ∈ L.evenScalars :=
  L.mem_of_mem_Lmin (mk_zero_add_conj_mem_Lmin hB r)

/-- Every element of `L.evenScalars` is `σ`-fixed: `a = σ a`. -/
theorem eq_conj_of_mem_evenScalars (L : OddFormParameter hB) {a : R}
    (ha : a ∈ L.evenScalars) : a = σ a := by
  have h := L.scalar_sub_conj_of_mem ha
  rw [Ring.Pseudoinvolution.SesqForm.map_zero_left] at h
  exact sub_eq_zero.mp h

/-- `L.evenScalars` is stable under `a ↦ σ s * σ.invOne * a * s`. -/
theorem act_mem_evenScalars (L : OddFormParameter hB) {a : R} (ha : a ∈ L.evenScalars)
    (s : R) : σ s * σ.invOne * a * s ∈ L.evenScalars := by
  have hact := L.act_mem ha s
  have heq : (⟨0, a⟩ : Heisenberg hB).act s = ⟨0, σ s * σ.invOne * a * s⟩ := by ext <;> simp
  rwa [heq] at hact

/-- Monotonicity of `evenScalars`. -/
theorem evenScalars_mono {L₁ L₂ : OddFormParameter hB} (h : L₁ ≤ L₂) :
    L₁.evenScalars ≤ L₂.evenScalars := fun _ ha ↦ h ha

/-- Characterization of `(min hB).evenScalars`: `{r + σ r | r : R}`. -/
theorem mem_evenScalars_min_iff (hB : B.IsAntiHermitian) {a : R} :
    a ∈ (min hB).evenScalars ↔ ∃ r : R, a = r + σ r := by
  rw [mem_evenScalars_iff, mem_min_iff, mem_Lmin_iff]
  exact ⟨fun ⟨r, h⟩ ↦ ⟨r, congrArg Heisenberg.scalar h⟩, fun ⟨r, hr⟩ ↦ ⟨r, hr ▸ rfl⟩⟩

/-- Characterization of `(max hB).evenScalars`: `{a : R | a = σ a}`. -/
theorem mem_evenScalars_max_iff (hB : B.IsAntiHermitian) {a : R} :
    a ∈ (max hB).evenScalars ↔ a = σ a := by
  rw [mem_evenScalars_iff, mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk,
    Ring.Pseudoinvolution.SesqForm.map_zero_left, sub_zero, sub_eq_zero]

/-- The **even vectors** `V_ev := {u : V | ∃ a : R, ⟨u, a⟩ ∈ L}` of an odd form parameter `L`,
forming a right `R`-submodule of `V`. -/
def evenVectors (L : OddFormParameter hB) : Submodule Rᵐᵒᵖ V where
  carrier := {u : V | ∃ a : R, (⟨u, a⟩ : Heisenberg hB) ∈ L}
  zero_mem' := ⟨0, one_mem L⟩
  add_mem' {u v} := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b + B u v, mul_mem ha hb⟩
  smul_mem' c {u} := fun ⟨a, ha⟩ ↦
    ⟨σ (MulOpposite.unop c) * σ.invOne * a * MulOpposite.unop c, by
      simpa [Heisenberg.act_def, MulOpposite.op_unop] using L.act_mem ha (MulOpposite.unop c)⟩

/-- Definitional unfolding of `OddFormParameter.evenVectors`. -/
theorem evenVectors_def (L : OddFormParameter hB) :
    (L.evenVectors : Set V) = {u : V | ∃ a : R, (⟨u, a⟩ : Heisenberg hB) ∈ L} := by rfl

/-- Membership characterization for `L.evenVectors`. -/
@[grind =]
theorem mem_evenVectors_iff (L : OddFormParameter hB) {u : V} :
    u ∈ L.evenVectors ↔ ∃ a : R, (⟨u, a⟩ : Heisenberg hB) ∈ L := Iff.rfl

/-- Monotonicity of `evenVectors`. -/
theorem evenVectors_mono {L₁ L₂ : OddFormParameter hB} (h : L₁ ≤ L₂) :
    L₁.evenVectors ≤ L₂.evenVectors := fun _ ⟨a, ha⟩ ↦ ⟨a, h ha⟩

/-- The even vectors of `OddFormParameter.min hB` are `{0}`. -/
@[simp, grind =]
theorem evenVectors_min (hB : B.IsAntiHermitian) : (min hB).evenVectors = ⊥ := by
  ext u
  simp only [mem_evenVectors_iff, mem_min_iff, mem_Lmin_iff, Submodule.mem_bot]
  exact ⟨fun ⟨_, _, h⟩ ↦ congrArg Heisenberg.vec h, fun hu ↦ ⟨0, 0, hu ▸ by ext <;> simp⟩⟩

end Basic

/-! #### Orthogonal Direct Sum of Odd Form Parameters -/

section Prod

variable {R : Type*} [Ring R] {σ : Ring.Pseudoinvolution R}
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module Rᵐᵒᵖ V₁] [AddCommGroup V₂] [Module Rᵐᵒᵖ V₂]
variable {B₁ : σ.SesqForm V₁} {B₂ : σ.SesqForm V₂}
variable {hB₁ : B₁.IsAntiHermitian} {hB₂ : B₂.IsAntiHermitian}

/-- The **orthogonal direct sum** `L₁.prod L₂` of odd form parameters `L₁` and `L₂`, consisting of
elements `((u₁, u₂), r₁ + r₂)` with `(u₁, r₁) ∈ L₁` and `(u₂, r₂) ∈ L₂`. -/
def prod (L₁ : OddFormParameter hB₁) (L₂ : OddFormParameter hB₂) :
    OddFormParameter (hB₁.prod hB₂) where
  toSubgroup :=
    { carrier := {ζ : Heisenberg (hB₁.prod hB₂) | ∃ r₁ r₂ : R, ζ.scalar = r₁ + r₂ ∧
        (⟨ζ.vec.1, r₁⟩ : Heisenberg hB₁) ∈ L₁ ∧ (⟨ζ.vec.2, r₂⟩ : Heisenberg hB₂) ∈ L₂}
      one_mem' := ⟨0, 0, (add_zero 0).symm, one_mem L₁, one_mem L₂⟩
      mul_mem' := by
        rintro ζ η ⟨r₁, r₂, hr, hζ₁, hζ₂⟩ ⟨s₁, s₂, hs, hη₁, hη₂⟩
        refine ⟨r₁ + s₁ + B₁ ζ.vec.1 η.vec.1, r₂ + s₂ + B₂ ζ.vec.2 η.vec.2, ?_,
          mul_mem hζ₁ hη₁, mul_mem hζ₂ hη₂⟩
        rw [Heisenberg.mul_scalar, Ring.Pseudoinvolution.SesqForm.prod_apply, hr, hs]; abel
      inv_mem' := by
        rintro ζ ⟨r₁, r₂, hr, hζ₁, hζ₂⟩
        refine ⟨-r₁ + B₁ ζ.vec.1 ζ.vec.1, -r₂ + B₂ ζ.vec.2 ζ.vec.2, ?_,
          inv_mem hζ₁, inv_mem hζ₂⟩
        rw [Heisenberg.inv_scalar, Ring.Pseudoinvolution.SesqForm.prod_apply, hr]; abel }
  Lmin_le' := by
    rintro ζ hζ
    obtain ⟨r, rfl⟩ := (mem_Lmin_iff (hB₁.prod hB₂)).mp hζ
    exact ⟨r + σ r, 0, (add_zero _).symm, L₁.mem_of_mem_Lmin (mk_zero_add_conj_mem_Lmin hB₁ r),
      one_mem L₂⟩
  le_max' := by
    rintro ζ ⟨r₁, r₂, hr, hζ₁, hζ₂⟩
    have ht₁ := L₁.trace_eq_zero_of_mem hζ₁
    have ht₂ := L₂.trace_eq_zero_of_mem hζ₂
    rw [Heisenberg.trace_mk] at ht₁ ht₂
    rw [mem_Lmax_iff, Heisenberg.trace_def, hr, map_add, Ring.Pseudoinvolution.SesqForm.prod_apply]
    calc (r₁ + r₂) - (σ r₁ + σ r₂) - (B₁ ζ.vec.1 ζ.vec.1 + B₂ ζ.vec.2 ζ.vec.2)
        = (r₁ - σ r₁ - B₁ ζ.vec.1 ζ.vec.1) + (r₂ - σ r₂ - B₂ ζ.vec.2 ζ.vec.2) := by abel
      _ = 0 := by rw [ht₁, ht₂, add_zero]
  act_mem' := by
    rintro ζ ⟨r₁, r₂, hr, hζ₁, hζ₂⟩ s
    refine ⟨σ s * σ.invOne * r₁ * s, σ s * σ.invOne * r₂ * s, ?_,
      L₁.act_mem hζ₁ s, L₂.act_mem hζ₂ s⟩
    rw [Heisenberg.act_scalar, hr]; simp only [mul_add, add_mul]

/-- Definitional unfolding of `OddFormParameter.prod`. -/
theorem prod_def (L₁ : OddFormParameter hB₁) (L₂ : OddFormParameter hB₂) :
    (L₁.prod L₂ : Set (Heisenberg (hB₁.prod hB₂))) =
      {ζ : Heisenberg (hB₁.prod hB₂) | ∃ r₁ r₂ : R, ζ.scalar = r₁ + r₂ ∧
        (⟨ζ.vec.1, r₁⟩ : Heisenberg hB₁) ∈ L₁ ∧ (⟨ζ.vec.2, r₂⟩ : Heisenberg hB₂) ∈ L₂} := by rfl

/-- Membership characterization for `L₁.prod L₂`. -/
@[grind =]
theorem mem_prod_iff (L₁ : OddFormParameter hB₁) (L₂ : OddFormParameter hB₂)
    {ζ : Heisenberg (hB₁.prod hB₂)} :
    ζ ∈ L₁.prod L₂ ↔ ∃ r₁ r₂ : R, ζ.scalar = r₁ + r₂ ∧
      (⟨ζ.vec.1, r₁⟩ : Heisenberg hB₁) ∈ L₁ ∧ (⟨ζ.vec.2, r₂⟩ : Heisenberg hB₂) ∈ L₂ :=
  Iff.rfl

/-- Inclusion of `L₁` into the first summand of `L₁.prod L₂`. -/
theorem inl_mem_prod (L₁ : OddFormParameter hB₁) (L₂ : OddFormParameter hB₂)
    {u₁ : V₁} {r₁ : R} (h : (⟨u₁, r₁⟩ : Heisenberg hB₁) ∈ L₁) :
    (⟨(u₁, 0), r₁⟩ : Heisenberg (hB₁.prod hB₂)) ∈ L₁.prod L₂ :=
  ⟨r₁, 0, (add_zero r₁).symm, h, one_mem L₂⟩

/-- Inclusion of `L₂` into the second summand of `L₁.prod L₂`. -/
theorem inr_mem_prod (L₁ : OddFormParameter hB₁) (L₂ : OddFormParameter hB₂)
    {u₂ : V₂} {r₂ : R} (h : (⟨u₂, r₂⟩ : Heisenberg hB₂) ∈ L₂) :
    (⟨(0, u₂), r₂⟩ : Heisenberg (hB₁.prod hB₂)) ∈ L₁.prod L₂ :=
  ⟨0, r₂, (zero_add r₂).symm, one_mem L₁, h⟩

/-- Monotonicity of `OddFormParameter.prod` in both arguments. -/
theorem prod_mono {L₁ L₁' : OddFormParameter hB₁} {L₂ L₂' : OddFormParameter hB₂}
    (h₁ : L₁ ≤ L₁') (h₂ : L₂ ≤ L₂') : L₁.prod L₂ ≤ L₁'.prod L₂' := by
  rintro ζ ⟨r₁, r₂, hr, hζ₁, hζ₂⟩; exact ⟨r₁, r₂, hr, h₁ hζ₁, h₂ hζ₂⟩

/-- Even scalars of an orthogonal direct sum equal `L₁.evenScalars ⊔ L₂.evenScalars`. -/
theorem evenScalars_prod (L₁ : OddFormParameter hB₁) (L₂ : OddFormParameter hB₂) :
    (L₁.prod L₂).evenScalars = L₁.evenScalars ⊔ L₂.evenScalars := by
  ext a
  rw [mem_evenScalars_iff, mem_prod_iff, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨r₁, r₂, rfl, h₁, h₂⟩
    exact ⟨r₁, (mem_evenScalars_iff L₁).mpr h₁, r₂, (mem_evenScalars_iff L₂).mpr h₂, rfl⟩
  · rintro ⟨r₁, h₁, r₂, h₂, rfl⟩
    exact ⟨r₁, r₂, rfl, (mem_evenScalars_iff L₁).mp h₁, (mem_evenScalars_iff L₂).mp h₂⟩

/-- Pointwise description of `(L₁.prod L₂).evenScalars`. -/
theorem mem_evenScalars_prod_iff (L₁ : OddFormParameter hB₁) (L₂ : OddFormParameter hB₂)
    {a : R} :
    a ∈ (L₁.prod L₂).evenScalars ↔
      ∃ r₁ ∈ L₁.evenScalars, ∃ r₂ ∈ L₂.evenScalars, r₁ + r₂ = a := by
  rw [evenScalars_prod, AddSubgroup.mem_sup]

/-- Even vectors of an orthogonal direct sum equal `L₁.evenVectors.prod L₂.evenVectors`. -/
theorem evenVectors_prod (L₁ : OddFormParameter hB₁) (L₂ : OddFormParameter hB₂) :
    (L₁.prod L₂).evenVectors = L₁.evenVectors.prod L₂.evenVectors := by
  ext ⟨u₁, u₂⟩
  simp only [mem_evenVectors_iff, mem_prod_iff, Submodule.mem_prod]
  exact ⟨fun ⟨_, r₁, r₂, _, h₁, h₂⟩ ↦ ⟨⟨r₁, h₁⟩, ⟨r₂, h₂⟩⟩,
    fun ⟨⟨r₁, h₁⟩, ⟨r₂, h₂⟩⟩ ↦ ⟨r₁ + r₂, r₁, r₂, rfl, h₁, h₂⟩⟩

/-- Pointwise description of `(L₁.prod L₂).evenVectors`. -/
theorem mem_evenVectors_prod_iff (L₁ : OddFormParameter hB₁) (L₂ : OddFormParameter hB₂)
    {u : V₁ × V₂} :
    u ∈ (L₁.prod L₂).evenVectors ↔ u.1 ∈ L₁.evenVectors ∧ u.2 ∈ L₂.evenVectors := by
  rw [evenVectors_prod, Submodule.mem_prod]

/-- Orthogonal direct sum of minimal odd form parameters equals `min`. -/
theorem prod_min (hB₁ : B₁.IsAntiHermitian) (hB₂ : B₂.IsAntiHermitian) :
    (min hB₁).prod (min hB₂) = min (hB₁.prod hB₂) := by
  refine le_antisymm ?_ bot_le
  rintro ζ ⟨r₁, r₂, hr, h₁, h₂⟩
  obtain ⟨a₁, ha₁⟩ := (mem_Lmin_iff hB₁).mp h₁
  obtain ⟨a₂, ha₂⟩ := (mem_Lmin_iff hB₂).mp h₂
  have hs₁ : r₁ = a₁ + σ a₁ := congrArg Heisenberg.scalar ha₁
  have hs₂ : r₂ = a₂ + σ a₂ := congrArg Heisenberg.scalar ha₂
  rw [mem_min_iff, mem_Lmin_iff]
  refine ⟨a₁ + a₂, ?_⟩
  ext
  · exact congrArg Heisenberg.vec ha₁
  · exact congrArg Heisenberg.vec ha₂
  · rw [hr, hs₁, hs₂, map_add, add_add_add_comm]

/-- Orthogonal direct sum of maximal odd form parameters is bounded above by `max` (equality can
fail in general; see `prod_max_intUnitForm_lt_max`). -/
theorem prod_max_le (hB₁ : B₁.IsAntiHermitian) (hB₂ : B₂.IsAntiHermitian) :
    (max hB₁).prod (max hB₂) ≤ max (hB₁.prod hB₂) := le_top

private lemma trace_sub_eq_zero {σ : Ring.Pseudoinvolution R} {a c d s : R}
    (hab : a - σ a = c + d) (hst : s - σ s = c) : (a - s) - σ (a - s) - d = 0 := by
  rw [map_sub]
  calc (a - s) - (σ a - σ s) - d = (a - σ a) - (s - σ s) - d := by abel
    _ = 0 := by rw [hab, hst]; abel

/-- When all vectors of at least one summand are even in `max`, the orthogonal direct sum
`(max hB₁).prod (max hB₂)` equals `max (hB₁.prod hB₂)`. -/
theorem prod_max_of_evenVectors_eq_top (hB₁ : B₁.IsAntiHermitian) (hB₂ : B₂.IsAntiHermitian)
    (heven : (max hB₁).evenVectors = ⊤ ∨ (max hB₂).evenVectors = ⊤) :
    (max hB₁).prod (max hB₂) = max (hB₁.prod hB₂) := by
  refine le_antisymm le_top fun ζ hζ ↦ ?_
  have htr : ζ.scalar - σ ζ.scalar = B₁ ζ.vec.1 ζ.vec.1 + B₂ ζ.vec.2 ζ.vec.2 := by
    have h := (mem_max_iff (hB₁.prod hB₂)).mp hζ
    rw [mem_Lmax_iff, Heisenberg.trace_def, Ring.Pseudoinvolution.SesqForm.prod_apply] at h
    exact sub_eq_zero.mp h
  rcases heven with h₁ | h₂
  · obtain ⟨r₁, hr₁⟩ := (mem_evenVectors_iff _).mp (h₁ ▸ Submodule.mem_top : ζ.vec.1 ∈ _)
    refine ⟨r₁, ζ.scalar - r₁, (add_sub_cancel r₁ ζ.scalar).symm, hr₁, ?_⟩
    rw [mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk]
    exact trace_sub_eq_zero htr ((max hB₁).scalar_sub_conj_of_mem hr₁)
  · obtain ⟨r₂, hr₂⟩ := (mem_evenVectors_iff _).mp (h₂ ▸ Submodule.mem_top : ζ.vec.2 ∈ _)
    refine ⟨ζ.scalar - r₂, r₂, (sub_add_cancel ζ.scalar r₂).symm, ?_, hr₂⟩
    rw [mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk]
    exact trace_sub_eq_zero (add_comm (B₁ _ _) (B₂ _ _) ▸ htr)
      ((max hB₂).scalar_sub_conj_of_mem hr₂)

end Prod

end OddFormParameter

/-! ### Section 5: Concrete Witnesses over `ℤ` and `GaussianInt` -/

section Witnesses

private lemma intSymmMatrix_entry (i j : Fin 2) :
    PaperLib.Matrix.intSymmMatrix i j =
      match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2 := rfl

private lemma intSymmMatrix_diag (x : Fin 2 → ℤ) :
    PaperLib.Matrix.toPseudoinvSesqForm (Ring.Pseudoinvolution.neg ℤ)
      PaperLib.Matrix.intSymmMatrix x x = 2 * (x 0 * x 0 + x 0 * x 1 + x 1 * x 1) := by
  rw [PaperLib.Matrix.toPseudoinvSesqForm_apply, Ring.Pseudoinvolution.invOne_neg, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Ring.Pseudoinvolution.neg_apply, intSymmMatrix_entry]; ring

private lemma gaussianUnitIAntiHermMatrix_entry (i j : Fin 2) :
    PaperLib.Matrix.gaussianUnitIAntiHermMatrix i j = match i, j with
      | 0, 0 => ⟨1, -1⟩ | 0, 1 => ⟨2, 3⟩ | 1, 0 => ⟨-3, -2⟩ | 1, 1 => ⟨-1, 1⟩ := rfl

private lemma gaussianUnitI_apply_coords (z : GaussianInt) :
    Ring.Pseudoinvolution.gaussianUnitI z = ⟨z.im, z.re⟩ := by
  rw [Ring.Pseudoinvolution.gaussianUnitI_apply]; apply Zsqrtd.ext <;> simp

/-- Over `ℤ` with `PaperLib.Ring.Pseudoinvolution.neg ℤ`, the minimal odd form subgroup for
`PaperLib.Matrix.intSymmMatrix` is trivial (`⊥`). -/
theorem Lmin_intSymmMatrix_eq_bot :
    Lmin PaperLib.Matrix.isAntiHermitian_intSymmMatrix = ⊥ := by
  rw [eq_bot_iff]
  intro ζ hζ
  obtain ⟨r, rfl⟩ := (mem_Lmin_iff _).mp hζ
  rw [Subgroup.mem_bot]; ext <;> simp

/-- Strict separation `Lmin < Lmax` on `PaperLib.Matrix.intSymmMatrix` over `(ℤ, neg ℤ)`. -/
theorem Lmin_lt_Lmax_intSymmMatrix :
    Lmin PaperLib.Matrix.isAntiHermitian_intSymmMatrix <
      Lmax PaperLib.Matrix.isAntiHermitian_intSymmMatrix := by
  refine lt_of_le_of_ne (Lmin_le_Lmax _) fun heq ↦ ?_
  let ζ : Heisenberg PaperLib.Matrix.isAntiHermitian_intSymmMatrix := ⟨Pi.single 0 1, 1⟩
  have hmax : ζ ∈ Lmax PaperLib.Matrix.isAntiHermitian_intSymmMatrix := by
    rw [mem_Lmax_iff, Heisenberg.trace_mk, PaperLib.Matrix.toPseudoinvSesqForm_single,
      intSymmMatrix_entry 0 0]; simp
  have hmin : ζ ∈ Lmin PaperLib.Matrix.isAntiHermitian_intSymmMatrix := heq ▸ hmax
  have hv0 := congrFun (vec_eq_zero_of_mem_Lmin _ hmin) 0
  simp [ζ] at hv0

/-- Strict separation `OddFormParameter.min < OddFormParameter.max` for
`PaperLib.Matrix.intSymmMatrix`. -/
theorem min_lt_max_intSymmMatrix :
    OddFormParameter.min PaperLib.Matrix.isAntiHermitian_intSymmMatrix <
      OddFormParameter.max PaperLib.Matrix.isAntiHermitian_intSymmMatrix :=
  Lmin_lt_Lmax_intSymmMatrix

/-- Negative membership witness: `⟨Pi.single 0 1, 2⟩ ∉ Lmax` for
`PaperLib.Matrix.intSymmMatrix`. -/
theorem exists_not_mem_Lmax_intSymmMatrix :
    ∃ ζ : Heisenberg PaperLib.Matrix.isAntiHermitian_intSymmMatrix,
      ζ ∉ Lmax PaperLib.Matrix.isAntiHermitian_intSymmMatrix := by
  refine ⟨⟨Pi.single 0 1, 2⟩, ?_⟩
  rw [mem_Lmax_iff, Heisenberg.trace_mk, PaperLib.Matrix.toPseudoinvSesqForm_single,
    intSymmMatrix_entry 0 0]
  simp

/-- Every vector of `Fin 2 → ℤ` is even for `OddFormParameter.max` on
`PaperLib.Matrix.intSymmMatrix`. -/
theorem evenVectors_max_intSymmMatrix :
    (OddFormParameter.max PaperLib.Matrix.isAntiHermitian_intSymmMatrix).evenVectors = ⊤ := by
  rw [eq_top_iff]; intro x _
  refine ⟨x 0 * x 0 + x 0 * x 1 + x 1 * x 1, ?_⟩
  rw [OddFormParameter.mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk, intSymmMatrix_diag,
    Ring.Pseudoinvolution.neg_apply]; ring

/-- The even scalars of `OddFormParameter.max` on `PaperLib.Matrix.intSymmMatrix` are `{0}`. -/
theorem evenScalars_max_intSymmMatrix :
    (OddFormParameter.max PaperLib.Matrix.isAntiHermitian_intSymmMatrix).evenScalars = ⊥ := by
  ext a
  rw [OddFormParameter.mem_evenScalars_max_iff, AddSubgroup.mem_bot,
    Ring.Pseudoinvolution.neg_apply]
  exact ⟨fun ha ↦ add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp ha), fun ha ↦ by subst ha; simp⟩

/-- Concrete strictly intermediate odd form parameter `min < L < max` on
`PaperLib.Matrix.intSymmMatrix`, cut out by vanishing of the zeroth vector coordinate. -/
theorem exists_strict_between_min_max_intSymmMatrix :
    ∃ L : OddFormParameter PaperLib.Matrix.isAntiHermitian_intSymmMatrix,
      OddFormParameter.min PaperLib.Matrix.isAntiHermitian_intSymmMatrix < L ∧
        L < OddFormParameter.max PaperLib.Matrix.isAntiHermitian_intSymmMatrix := by
  let L : OddFormParameter PaperLib.Matrix.isAntiHermitian_intSymmMatrix :=
    { toSubgroup :=
        { carrier := {ζ | ζ ∈ Lmax PaperLib.Matrix.isAntiHermitian_intSymmMatrix ∧ ζ.vec 0 = 0}
          one_mem' := ⟨one_mem _, rfl⟩
          mul_mem' := fun ⟨h₁, hz₁⟩ ⟨h₂, hz₂⟩ ↦ ⟨mul_mem h₁ h₂, by simp [hz₁, hz₂]⟩
          inv_mem' := fun ⟨hζ, hz⟩ ↦ ⟨inv_mem hζ, by simp [hz]⟩ }
      Lmin_le' := fun ζ hζ ↦ ⟨Lmin_le_Lmax _ hζ, by simp [vec_eq_zero_of_mem_Lmin _ hζ]⟩
      le_max' := fun _ h ↦ h.1
      act_mem' := fun ⟨hζ, hz⟩ s ↦ ⟨Lmax_act_mem _ hζ s, by simp [hz]⟩ }
  refine ⟨L, lt_of_le_of_ne bot_le fun hbot ↦ ?_, lt_of_le_of_ne le_top fun htop ↦ ?_⟩
  · have hmem :
        (⟨Pi.single 1 1, 1⟩ : Heisenberg PaperLib.Matrix.isAntiHermitian_intSymmMatrix) ∈ L := by
      refine ⟨?_, by simp⟩
      rw [mem_Lmax_iff, Heisenberg.trace_mk, PaperLib.Matrix.toPseudoinvSesqForm_single,
        intSymmMatrix_entry 1 1]; simp
    have hmin :
        (⟨Pi.single 1 1, 1⟩ : Heisenberg PaperLib.Matrix.isAntiHermitian_intSymmMatrix) ∈
          OddFormParameter.min PaperLib.Matrix.isAntiHermitian_intSymmMatrix := hbot ▸ hmem
    have hv := congrFun (vec_eq_zero_of_mem_Lmin _ hmin) 1
    simp at hv
  · have hmem :
        (⟨Pi.single 0 1, 1⟩ : Heisenberg PaperLib.Matrix.isAntiHermitian_intSymmMatrix) ∈
          OddFormParameter.max PaperLib.Matrix.isAntiHermitian_intSymmMatrix := by
      rw [OddFormParameter.mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk,
        PaperLib.Matrix.toPseudoinvSesqForm_single, intSymmMatrix_entry 0 0]; simp
    have hmemL :
        (⟨Pi.single 0 1, 1⟩ : Heisenberg PaperLib.Matrix.isAntiHermitian_intSymmMatrix) ∈ L :=
      htop ▸ hmem
    have hz : ((⟨Pi.single 0 1, 1⟩ :
        Heisenberg PaperLib.Matrix.isAntiHermitian_intSymmMatrix).vec 0) = 0 := hmemL.2
    simp at hz

/-- Rank-one odd integral sesquilinear form `⟨x, y⟩ = x 0 * y 0` on `Fin 1 → ℤ` with
`PaperLib.Ring.Pseudoinvolution.neg ℤ`. -/
@[expose] def intUnitForm : (Ring.Pseudoinvolution.neg ℤ).SesqForm (Fin 1 → ℤ) :=
  PaperLib.Matrix.toPseudoinvSesqForm (Ring.Pseudoinvolution.neg ℤ)
    (1 : _root_.Matrix (Fin 1) (Fin 1) ℤ)

/-- `intUnitForm` is anti-Hermitian. -/
theorem isAntiHermitian_intUnitForm : intUnitForm.IsAntiHermitian := by
  rw [intUnitForm, PaperLib.Matrix.isAntiHermitian_toPseudoinvSesqForm_neg_iff]
  exact _root_.Matrix.transpose_one

private lemma intUnitForm_apply (x y : Fin 1 → ℤ) : intUnitForm x y = x 0 * y 0 := by
  rw [intUnitForm, PaperLib.Matrix.toPseudoinvSesqForm_apply, Ring.Pseudoinvolution.invOne_neg,
    Fin.sum_univ_one, Fin.sum_univ_one]; simp

/-- For `intUnitForm`, `fun _ ↦ (1 : ℤ)` is not an even vector of `OddFormParameter.max`, whereas
`fun _ ↦ (2 : ℤ)` is, so `⊥ < evenVectors < ⊤`. -/
theorem evenVectors_max_intUnitForm_ne_top :
    (fun _ : Fin 1 ↦ (1 : ℤ)) ∉ (OddFormParameter.max isAntiHermitian_intUnitForm).evenVectors ∧
      (fun _ : Fin 1 ↦ (2 : ℤ)) ∈
        (OddFormParameter.max isAntiHermitian_intUnitForm).evenVectors := by
  constructor
  · rintro ⟨a, ha⟩
    rw [OddFormParameter.mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk, intUnitForm_apply,
      Ring.Pseudoinvolution.neg_apply] at ha
    omega
  · refine ⟨2, ?_⟩
    rw [OddFormParameter.mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk, intUnitForm_apply,
      Ring.Pseudoinvolution.neg_apply]
    omega

/-- Counterexample showing `(max hB₁).prod (max hB₂) < max (hB₁.prod hB₂)` in general when
neither summand has all vectors even. -/
theorem prod_max_intUnitForm_lt_max :
    (OddFormParameter.max isAntiHermitian_intUnitForm).prod
        (OddFormParameter.max isAntiHermitian_intUnitForm) <
      OddFormParameter.max (isAntiHermitian_intUnitForm.prod isAntiHermitian_intUnitForm) := by
  refine lt_of_le_of_ne (OddFormParameter.prod_max_le _ _) fun heq ↦ ?_
  let u : Fin 1 → ℤ := fun _ ↦ 1
  let ζ : Heisenberg (isAntiHermitian_intUnitForm.prod isAntiHermitian_intUnitForm) := ⟨(u, u), 1⟩
  have hmax : ζ ∈
      OddFormParameter.max (isAntiHermitian_intUnitForm.prod isAntiHermitian_intUnitForm) := by
    rw [OddFormParameter.mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk,
      Ring.Pseudoinvolution.SesqForm.prod_apply, intUnitForm_apply,
      Ring.Pseudoinvolution.neg_apply]
    simp [u]
  obtain ⟨r₁, _, _, h₁, _⟩ := (OddFormParameter.mem_prod_iff _ _).mp (heq ▸ hmax)
  exact evenVectors_max_intUnitForm_ne_top.1 ⟨r₁, h₁⟩

/-- Over `GaussianInt` with `PaperLib.Ring.Pseudoinvolution.gaussianUnitI`, `Lmin` is
nontrivial. -/
theorem Lmin_gaussianUnitI_ne_bot :
    Lmin PaperLib.Matrix.isAntiHermitian_gaussianUnitIAntiHermMatrix ≠ ⊥ := by
  intro hbot
  have hmem : (⟨0, (⟨1, 1⟩ : GaussianInt)⟩ :
      Heisenberg PaperLib.Matrix.isAntiHermitian_gaussianUnitIAntiHermMatrix) ∈
      Lmin PaperLib.Matrix.isAntiHermitian_gaussianUnitIAntiHermMatrix :=
    ⟨1, Heisenberg.ext rfl (by apply Zsqrtd.ext <;> simp)⟩
  rw [hbot, Subgroup.mem_bot] at hmem
  have hs := congrArg
    (fun x : Heisenberg PaperLib.Matrix.isAntiHermitian_gaussianUnitIAntiHermMatrix ↦ x.scalar.re)
    hmem
  simp at hs

/-- Strict separation `Lmin < Lmax` on `PaperLib.Matrix.gaussianUnitIAntiHermMatrix`. -/
theorem Lmin_lt_Lmax_gaussianUnitI :
    Lmin PaperLib.Matrix.isAntiHermitian_gaussianUnitIAntiHermMatrix <
      Lmax PaperLib.Matrix.isAntiHermitian_gaussianUnitIAntiHermMatrix := by
  refine lt_of_le_of_ne (Lmin_le_Lmax _) fun heq ↦ ?_
  let ζ : Heisenberg PaperLib.Matrix.isAntiHermitian_gaussianUnitIAntiHermMatrix :=
    ⟨Pi.single 0 1, 1⟩
  have hmax : ζ ∈ Lmax PaperLib.Matrix.isAntiHermitian_gaussianUnitIAntiHermMatrix := by
    rw [mem_Lmax_iff, Heisenberg.trace_mk, PaperLib.Matrix.toPseudoinvSesqForm_single,
      gaussianUnitIAntiHermMatrix_entry 0 0, gaussianUnitI_apply_coords]
    apply Zsqrtd.ext <;> simp
  have hmin : ζ ∈ Lmin PaperLib.Matrix.isAntiHermitian_gaussianUnitIAntiHermMatrix := heq ▸ hmax
  have hv := congrFun (vec_eq_zero_of_mem_Lmin _ hmin) 0
  simp [ζ] at hv

/-- Strict separation `OddFormParameter.min < OddFormParameter.max` for
`PaperLib.Matrix.gaussianUnitIAntiHermMatrix`. -/
theorem min_lt_max_gaussianUnitI :
    OddFormParameter.min PaperLib.Matrix.isAntiHermitian_gaussianUnitIAntiHermMatrix <
      OddFormParameter.max PaperLib.Matrix.isAntiHermitian_gaussianUnitIAntiHermMatrix :=
  Lmin_lt_Lmax_gaussianUnitI

/-- Negative membership witness: `⟨Pi.single 0 1, 0⟩ ∉ Lmax` for
`PaperLib.Matrix.gaussianUnitIAntiHermMatrix`. -/
theorem exists_not_mem_Lmax_gaussianUnitI :
    ∃ ζ : Heisenberg PaperLib.Matrix.isAntiHermitian_gaussianUnitIAntiHermMatrix,
      ζ ∉ Lmax PaperLib.Matrix.isAntiHermitian_gaussianUnitIAntiHermMatrix := by
  refine ⟨⟨Pi.single 0 1, 0⟩, ?_⟩
  rw [mem_Lmax_iff, Heisenberg.trace_mk, PaperLib.Matrix.toPseudoinvSesqForm_single,
    gaussianUnitIAntiHermMatrix_entry 0 0]
  intro h
  have hre := congrArg Zsqrtd.re h
  simp at hre

/-- Every vector of `Fin 2 → GaussianInt` is even for `OddFormParameter.max` on
`PaperLib.Matrix.gaussianUnitIAntiHermMatrix`. -/
theorem evenVectors_max_gaussianUnitI :
    (OddFormParameter.max
      PaperLib.Matrix.isAntiHermitian_gaussianUnitIAntiHermMatrix).evenVectors = ⊤ := by
  rw [eq_top_iff]; intro u _
  let r : GaussianInt :=
    ⟨(u 0).re ^ 2 + (u 0).im ^ 2 - ((u 1).re ^ 2 + (u 1).im ^ 2), 0⟩ +
      star (u 0) * ⟨2, 3⟩ * u 1
  refine ⟨r, ?_⟩
  rw [OddFormParameter.mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk,
    PaperLib.Matrix.toPseudoinvSesqForm_apply, Ring.Pseudoinvolution.invOne_gaussianUnitI,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [gaussianUnitIAntiHermMatrix_entry, gaussianUnitI_apply_coords]
  apply Zsqrtd.ext <;> simp [r] <;> ring

/-- For `PaperLib.Matrix.gaussianUnitIAntiHermMatrix`, `max` and `min` have identical
`evenScalars`, even though `min < max` strictly. -/
theorem evenScalars_max_eq_min_gaussianUnitI :
    (OddFormParameter.max
        PaperLib.Matrix.isAntiHermitian_gaussianUnitIAntiHermMatrix).evenScalars =
      (OddFormParameter.min
        PaperLib.Matrix.isAntiHermitian_gaussianUnitIAntiHermMatrix).evenScalars := by
  ext a
  rw [OddFormParameter.mem_evenScalars_max_iff, OddFormParameter.mem_evenScalars_min_iff]
  constructor
  · intro ha
    refine ⟨⟨a.re, 0⟩, ?_⟩
    have hre : a.re = a.im := by simpa using congrArg Zsqrtd.re ha
    apply Zsqrtd.ext <;> simp [hre]
  · rintro ⟨r, rfl⟩
    apply Zsqrtd.ext <;> simp [add_comm]

end Witnesses

end PaperLib.OddUnitary
