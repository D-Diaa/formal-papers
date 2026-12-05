module

public import PaperLib.Algebra.NonAssociative.Axial.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

import Mathlib.Tactic.LinearCombination

/-!
# Three-Dimensional Matsuo / Norton–Sakuma Algebra and Witnesses

The three-dimensional Matsuo / Norton--Sakuma algebra $M_\eta$ (`AxialAlgebra.Matsuo3C`) over a
field of characteristic $\ne 2$, its three primitive $\mathcal{J}(\eta)$-axes $a_0, a_1, a_2$,
explicit Miyamoto involutions, Frobenius bilinear form with Gram determinant
$4^{-1}(\eta - 2)^2(\eta + 1)$, and non-primitive idempotent / non-Frobenius form witnesses.

## Main declarations

- `AxialAlgebra.Matsuo3C`, `AxialAlgebra.Matsuo3C.isPrimitiveAxis_a0`,
  `AxialAlgebra.Matsuo3C.isPrimitiveAxis_a1`, `AxialAlgebra.Matsuo3C.isPrimitiveAxis_a2`,
  `AxialAlgebra.Matsuo3C.miyamoto_a0_a1`, `AxialAlgebra.Matsuo3C.frobeniusForm`,
  `AxialAlgebra.Matsuo3C.isFrobeniusForm_frobeniusForm`,
  `AxialAlgebra.Matsuo3C.det_toMatrix_frobeniusForm`,
  `AxialAlgebra.Matsuo3C.nondegenerate_frobeniusForm_iff`
- `AxialAlgebra.not_isPrimitiveAxis_prod_one`, `AxialAlgebra.exists_not_isFrobeniusForm`
-/

public section

namespace AxialAlgebra

/-! ### 5. Three-dimensional Matsuo / Norton--Sakuma algebra $M_\eta$ and witnesses -/
/-- The three-dimensional Matsuo / Norton--Sakuma algebra $M_\eta = K^3$ on basis $a_0, a_1, a_2$
with $a_i^2 = a_i$ and $a_i a_j = 2^{-1}\eta(a_i + a_j - a_r)$ for $\{i, j, r\} = \{0, 1, 2\}$. -/
@[ext]
structure Matsuo3C (K : Type*) (η : K) where
  /-- Coordinate along $a_0$. -/
  c0 : K
  /-- Coordinate along $a_1$. -/
  c1 : K
  /-- Coordinate along $a_2$. -/
  c2 : K
namespace Matsuo3C
section SMulOps
variable {K : Type*} {η : K}
/-- Coordinate map sending `(c0, c1, c2)` to `![c0, c1, c2] : Fin 3 → K`. -/
def toFin3 (x : Matsuo3C K η) : Fin 3 → K := ![x.c0, x.c1, x.c2]

/-- The coordinate map `Matsuo3C.toFin3` is injective. -/
theorem toFin3_injective : Function.Injective (toFin3 (K := K) (η := η)) :=
  fun _ _ h ↦ Matsuo3C.ext (congrFun h 0) (congrFun h 1) (congrFun h 2)

/-- Componentwise scalar multiplication on `Matsuo3C K η`. -/
instance instSMul {S : Type*} [SMul S K] : SMul S (Matsuo3C K η) :=
  ⟨fun s x ↦ ⟨s • x.c0, s • x.c1, s • x.c2⟩⟩

/-- The `c0` coordinate of a scalar multiple in `Matsuo3C K η`. -/
@[simp, grind =] theorem smul_c0 {S : Type*} [SMul S K] (s : S) (x : Matsuo3C K η) :
    (s • x).c0 = s • x.c0 := by rfl

/-- The `c1` coordinate of a scalar multiple in `Matsuo3C K η`. -/
@[simp, grind =] theorem smul_c1 {S : Type*} [SMul S K] (s : S) (x : Matsuo3C K η) :
    (s • x).c1 = s • x.c1 := by rfl

/-- The `c2` coordinate of a scalar multiple in `Matsuo3C K η`. -/
@[simp, grind =] theorem smul_c2 {S : Type*} [SMul S K] (s : S) (x : Matsuo3C K η) :
    (s • x).c2 = s • x.c2 := by rfl
end SMulOps
section RingModule
variable {K : Type*} [Field K] {η : K}
/-- Zero vector $(0, 0, 0)$ in `Matsuo3C K η`. -/
instance instZero : Zero (Matsuo3C K η) := ⟨⟨0, 0, 0⟩⟩

/-- Componentwise addition on `Matsuo3C K η`. -/
instance instAdd : Add (Matsuo3C K η) := ⟨fun x y ↦ ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩⟩

/-- Componentwise negation on `Matsuo3C K η`. -/
instance instNeg : Neg (Matsuo3C K η) := ⟨fun x ↦ ⟨-x.c0, -x.c1, -x.c2⟩⟩

/-- Componentwise subtraction on `Matsuo3C K η`. -/
instance instSub : Sub (Matsuo3C K η) := ⟨fun x y ↦ ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩⟩

/-- Matsuo / Norton--Sakuma multiplication on `Matsuo3C K η`. -/
instance instMul : Mul (Matsuo3C K η) :=
  ⟨fun x y ↦
    ⟨x.c0 * y.c0 + (2⁻¹ * η) *
        (x.c0 * y.c1 + x.c1 * y.c0 + x.c0 * y.c2 + x.c2 * y.c0 - x.c1 * y.c2 - x.c2 * y.c1),
     x.c1 * y.c1 + (2⁻¹ * η) *
        (x.c0 * y.c1 + x.c1 * y.c0 + x.c1 * y.c2 + x.c2 * y.c1 - x.c0 * y.c2 - x.c2 * y.c0),
     x.c2 * y.c2 + (2⁻¹ * η) *
        (x.c0 * y.c2 + x.c2 * y.c0 + x.c1 * y.c2 + x.c2 * y.c1 - x.c0 * y.c1 - x.c1 * y.c0)⟩⟩

/-- The `c0` coordinate of `0 : Matsuo3C K η` is `0`. -/
@[simp, grind =] theorem zero_c0 : (0 : Matsuo3C K η).c0 = 0 := by rfl

/-- The `c1` coordinate of `0 : Matsuo3C K η` is `0`. -/
@[simp, grind =] theorem zero_c1 : (0 : Matsuo3C K η).c1 = 0 := by rfl

/-- The `c2` coordinate of `0 : Matsuo3C K η` is `0`. -/
@[simp, grind =] theorem zero_c2 : (0 : Matsuo3C K η).c2 = 0 := by rfl

/-- The `c0` coordinate of a sum in `Matsuo3C K η`. -/
@[simp, grind =] theorem add_c0 (x y : Matsuo3C K η) : (x + y).c0 = x.c0 + y.c0 := by rfl

/-- The `c1` coordinate of a sum in `Matsuo3C K η`. -/
@[simp, grind =] theorem add_c1 (x y : Matsuo3C K η) : (x + y).c1 = x.c1 + y.c1 := by rfl

/-- The `c2` coordinate of a sum in `Matsuo3C K η`. -/
@[simp, grind =] theorem add_c2 (x y : Matsuo3C K η) : (x + y).c2 = x.c2 + y.c2 := by rfl

/-- The `c0` coordinate of a negation in `Matsuo3C K η`. -/
@[simp, grind =] theorem neg_c0 (x : Matsuo3C K η) : (-x).c0 = -x.c0 := by rfl

/-- The `c1` coordinate of a negation in `Matsuo3C K η`. -/
@[simp, grind =] theorem neg_c1 (x : Matsuo3C K η) : (-x).c1 = -x.c1 := by rfl

/-- The `c2` coordinate of a negation in `Matsuo3C K η`. -/
@[simp, grind =] theorem neg_c2 (x : Matsuo3C K η) : (-x).c2 = -x.c2 := by rfl

/-- The `c0` coordinate of a difference in `Matsuo3C K η`. -/
@[simp, grind =] theorem sub_c0 (x y : Matsuo3C K η) : (x - y).c0 = x.c0 - y.c0 := by rfl

/-- The `c1` coordinate of a difference in `Matsuo3C K η`. -/
@[simp, grind =] theorem sub_c1 (x y : Matsuo3C K η) : (x - y).c1 = x.c1 - y.c1 := by rfl

/-- The `c2` coordinate of a difference in `Matsuo3C K η`. -/
@[simp, grind =] theorem sub_c2 (x y : Matsuo3C K η) : (x - y).c2 = x.c2 - y.c2 := by rfl

/-- The `c0` coordinate of a product in `Matsuo3C K η`. -/
@[simp, grind =] theorem mul_c0 (x y : Matsuo3C K η) :
    (x * y).c0 = x.c0 * y.c0 + (2⁻¹ * η) *
      (x.c0 * y.c1 + x.c1 * y.c0 + x.c0 * y.c2 + x.c2 * y.c0 - x.c1 * y.c2 - x.c2 * y.c1) := by rfl

/-- The `c1` coordinate of a product in `Matsuo3C K η`. -/
@[simp, grind =] theorem mul_c1 (x y : Matsuo3C K η) :
    (x * y).c1 = x.c1 * y.c1 + (2⁻¹ * η) *
      (x.c0 * y.c1 + x.c1 * y.c0 + x.c1 * y.c2 + x.c2 * y.c1 - x.c0 * y.c2 - x.c2 * y.c0) := by rfl

/-- The `c2` coordinate of a product in `Matsuo3C K η`. -/
@[simp, grind =] theorem mul_c2 (x y : Matsuo3C K η) :
    (x * y).c2 = x.c2 * y.c2 + (2⁻¹ * η) *
      (x.c0 * y.c2 + x.c2 * y.c0 + x.c1 * y.c2 + x.c2 * y.c1 - x.c0 * y.c1 - x.c1 * y.c0) := by rfl

/-- Additive abelian group structure on `Matsuo3C K η`. -/
instance instAddCommGroup : AddCommGroup (Matsuo3C K η) :=
  toFin3_injective.addCommGroup toFin3 (by ext i; fin_cases i <;> rfl)
    (fun _ _ ↦ by ext i; fin_cases i <;> rfl) (fun _ ↦ by ext i; fin_cases i <;> rfl)
    (fun _ _ ↦ by ext i; fin_cases i <;> rfl) (fun _ _ ↦ by ext i; fin_cases i <;> rfl)
    (fun _ _ ↦ by ext i; fin_cases i <;> rfl)

/-- Non-unital commutative nonassociative ring structure on `Matsuo3C K η`. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (Matsuo3C K η) where
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring

/-- `K`-vector space structure on `Matsuo3C K η`. -/
instance instModule : Module K (Matsuo3C K η) :=
  Function.Injective.module K ⟨⟨toFin3, by ext i; fin_cases i <;> rfl⟩,
    fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩ toFin3_injective
    (fun _ _ ↦ by ext i; fin_cases i <;> rfl)

/-- Scalar multiplication commutes with multiplication in `Matsuo3C K η`. -/
instance instSMulCommClass : SMulCommClass K (Matsuo3C K η) (Matsuo3C K η) where
  smul_comm _ _ _ := by ext <;> simp <;> ring

/-- Scalar multiplication forms a scalar tower with multiplication in `Matsuo3C K η`. -/
instance instIsScalarTower : IsScalarTower K (Matsuo3C K η) (Matsuo3C K η) where
  smul_assoc _ _ _ := by ext <;> simp <;> ring

/-- First standard basis idempotent $a_0 = (1, 0, 0)$ of $M_\eta$. -/
def a0 : Matsuo3C K η := ⟨1, 0, 0⟩

/-- Second standard basis idempotent $a_1 = (0, 1, 0)$ of $M_\eta$. -/
def a1 : Matsuo3C K η := ⟨0, 1, 0⟩

/-- Third standard basis idempotent $a_2 = (0, 0, 1)$ of $M_\eta$. -/
def a2 : Matsuo3C K η := ⟨0, 0, 1⟩

/-- The `c0` coordinate of `a0` is `1`. -/
@[simp, grind =] theorem a0_c0 : (a0 : Matsuo3C K η).c0 = 1 := by rfl

/-- The `c1` coordinate of `a0` is `0`. -/
@[simp, grind =] theorem a0_c1 : (a0 : Matsuo3C K η).c1 = 0 := by rfl

/-- The `c2` coordinate of `a0` is `0`. -/
@[simp, grind =] theorem a0_c2 : (a0 : Matsuo3C K η).c2 = 0 := by rfl

/-- The `c0` coordinate of `a1` is `0`. -/
@[simp, grind =] theorem a1_c0 : (a1 : Matsuo3C K η).c0 = 0 := by rfl

/-- The `c1` coordinate of `a1` is `1`. -/
@[simp, grind =] theorem a1_c1 : (a1 : Matsuo3C K η).c1 = 1 := by rfl

/-- The `c2` coordinate of `a1` is `0`. -/
@[simp, grind =] theorem a1_c2 : (a1 : Matsuo3C K η).c2 = 0 := by rfl

/-- The `c0` coordinate of `a2` is `0`. -/
@[simp, grind =] theorem a2_c0 : (a2 : Matsuo3C K η).c0 = 0 := by rfl

/-- The `c1` coordinate of `a2` is `0`. -/
@[simp, grind =] theorem a2_c1 : (a2 : Matsuo3C K η).c1 = 0 := by rfl

/-- The `c2` coordinate of `a2` is `1`. -/
@[simp, grind =] theorem a2_c2 : (a2 : Matsuo3C K η).c2 = 1 := by rfl

/-- `Matsuo3C K η` is a nontrivial `K`-algebra over every field `K`. -/
instance instNontrivial : Nontrivial (Matsuo3C K η) :=
  ⟨⟨0, a0, fun h ↦ zero_ne_one (congrArg c0 h)⟩⟩

/-- The basis element `a0` is idempotent: $a_0^2 = a_0$. -/
@[simp] theorem a0_mul_a0 : (a0 : Matsuo3C K η) * a0 = a0 := by ext <;> simp

/-- The basis element `a1` is idempotent: $a_1^2 = a_1$. -/
@[simp] theorem a1_mul_a1 : (a1 : Matsuo3C K η) * a1 = a1 := by ext <;> simp

/-- The basis element `a2` is idempotent: $a_2^2 = a_2$. -/
@[simp] theorem a2_mul_a2 : (a2 : Matsuo3C K η) * a2 = a2 := by ext <;> simp

/-- Norton--Sakuma product $a_0 a_1 = 2^{-1}\eta(a_0 + a_1 - a_2)$. -/
theorem a0_mul_a1 : (a0 : Matsuo3C K η) * a1 = (2⁻¹ * η) • (a0 + a1 - a2) := by ext <;> simp

/-- Norton--Sakuma product $a_0 a_2 = 2^{-1}\eta(a_0 + a_2 - a_1)$. -/
theorem a0_mul_a2 : (a0 : Matsuo3C K η) * a2 = (2⁻¹ * η) • (a0 + a2 - a1) := by ext <;> simp

/-- Norton--Sakuma product $a_1 a_2 = 2^{-1}\eta(a_1 + a_2 - a_0)$. -/
theorem a1_mul_a2 : (a1 : Matsuo3C K η) * a2 = (2⁻¹ * η) • (a1 + a2 - a0) := by ext <;> simp

/-- Cyclic coordinate permutation $(c_0, c_1, c_2) \mapsto (c_1, c_2, c_0)$ on $M_\eta$. -/
def cycleEquiv : Matsuo3C K η ≃ₗ[K] Matsuo3C K η where
  toFun x := ⟨x.c1, x.c2, x.c0⟩
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  invFun x := ⟨x.c2, x.c0, x.c1⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl

/-- The cyclic coordinate permutation `cycleEquiv` is an algebra automorphism of `Matsuo3C K η`. -/
theorem cycleEquiv_mul (x y : Matsuo3C K η) :
    cycleEquiv (x * y) = cycleEquiv x * cycleEquiv y := by
  ext <;> simp only [cycleEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    mul_c0, mul_c1, mul_c2] <;> ring

/-- Action of `cycleEquiv` on `a0`: `cycleEquiv a0 = a2`. -/
@[simp] theorem cycleEquiv_a0 : cycleEquiv (a0 : Matsuo3C K η) = a2 := by ext <;> rfl

/-- Action of `cycleEquiv` on `a2`: `cycleEquiv a2 = a1`. -/
@[simp] theorem cycleEquiv_a2 : cycleEquiv (a2 : Matsuo3C K η) = a1 := by ext <;> rfl

/-- Action of `cycleEquiv` on `a1`: `cycleEquiv a1 = a0`. -/
@[simp] theorem cycleEquiv_a1 : cycleEquiv (a1 : Matsuo3C K η) = a0 := by ext <;> rfl

/-- The Norton--Sakuma symmetric bilinear form on `Matsuo3C K η` defined by
$(a_i, a_i) = 1$ and $(a_i, a_j) = 2^{-1}\eta$ for $i \ne j$. -/
def frobeniusForm : LinearMap.BilinForm K (Matsuo3C K η) :=
  LinearMap.mk₂ K
    (fun x y ↦ x.c0 * y.c0 + x.c1 * y.c1 + x.c2 * y.c2 +
      (2⁻¹ * η) * (x.c0 * y.c1 + x.c1 * y.c0 + x.c0 * y.c2 + x.c2 * y.c0 +
        x.c1 * y.c2 + x.c2 * y.c1))
    (fun _ _ _ ↦ by simp only [add_c0, add_c1, add_c2]; ring)
    (fun _ _ _ ↦ by simp only [smul_c0, smul_c1, smul_c2, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [add_c0, add_c1, add_c2]; ring)
    (fun _ _ _ ↦ by simp only [smul_c0, smul_c1, smul_c2, smul_eq_mul]; ring)

/-- Coordinate evaluation formula for `Matsuo3C.frobeniusForm`. -/
@[simp, grind =] theorem frobeniusForm_apply (x y : Matsuo3C K η) :
    frobeniusForm x y = x.c0 * y.c0 + x.c1 * y.c1 + x.c2 * y.c2 +
      (2⁻¹ * η) * (x.c0 * y.c1 + x.c1 * y.c0 + x.c0 * y.c2 + x.c2 * y.c0 +
        x.c1 * y.c2 + x.c2 * y.c1) := by rfl

/-- The Norton--Sakuma bilinear form `Matsuo3C.frobeniusForm` is a Frobenius form on $M_\eta$. -/
theorem isFrobeniusForm_frobeniusForm :
    IsFrobeniusForm (frobeniusForm : LinearMap.BilinForm K (Matsuo3C K η)) :=
  isFrobeniusForm_iff.mpr ⟨⟨fun _ _ ↦ by simp only [frobeniusForm_apply]; ring⟩,
    fun _ _ _ ↦ by simp only [frobeniusForm_apply, mul_c0, mul_c1, mul_c2]; ring⟩

/-- Standard ordered `K`-basis $(a_0, a_1, a_2)$ of `Matsuo3C K η`. -/
noncomputable def stdBasis : Module.Basis (Fin 3) K (Matsuo3C K η) :=
  Module.Basis.ofEquivFun
    { toFun := toFin3
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      invFun := fun f ↦ ⟨f 0, f 1, f 2⟩
      left_inv := fun _ ↦ by ext <;> rfl
      right_inv := fun _ ↦ by ext i; fin_cases i <;> rfl }

/-- The `0`-th vector of `Matsuo3C.stdBasis` is `a0`. -/
@[simp] theorem stdBasis_zero : stdBasis (0 : Fin 3) = (a0 : Matsuo3C K η) := by
  ext <;> simp [stdBasis, Module.Basis.ofEquivFun]

/-- The `1`-st vector of `Matsuo3C.stdBasis` is `a1`. -/
@[simp] theorem stdBasis_one : stdBasis (1 : Fin 3) = (a1 : Matsuo3C K η) := by
  ext <;> simp [stdBasis, Module.Basis.ofEquivFun]

/-- The `2`-nd vector of `Matsuo3C.stdBasis` is `a2`. -/
@[simp] theorem stdBasis_two : stdBasis (2 : Fin 3) = (a2 : Matsuo3C K η) := by
  ext <;> simp [stdBasis, Module.Basis.ofEquivFun]

/-- Entries of the Gram matrix of `Matsuo3C.frobeniusForm` in `stdBasis`. -/
theorem toMatrix_frobeniusForm_eq :
    LinearMap.BilinForm.toMatrix (stdBasis (K := K) (η := η)) frobeniusForm =
      Matrix.of fun i j : Fin 3 ↦ if i = j then (1 : K) else 2⁻¹ * η := by
  ext i j; rw [LinearMap.BilinForm.toMatrix_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

private def v0 : Matsuo3C K η := ⟨η, -1, -1⟩

private def vEta : Matsuo3C K η := ⟨0, 1, -1⟩

@[simp] private lemma v0_c0 : (v0 : Matsuo3C K η).c0 = η := rfl

@[simp] private lemma v0_c1 : (v0 : Matsuo3C K η).c1 = -1 := rfl

@[simp] private lemma v0_c2 : (v0 : Matsuo3C K η).c2 = -1 := rfl

@[simp] private lemma vEta_c0 : (vEta : Matsuo3C K η).c0 = 0 := rfl

@[simp] private lemma vEta_c1 : (vEta : Matsuo3C K η).c1 = 1 := rfl

@[simp] private lemma vEta_c2 : (vEta : Matsuo3C K η).c2 = -1 := rfl
end RingModule
section AxesAndDet
variable {K : Type*} [Field K] [NeZero (2 : K)] {η : K}
private lemma matsuo_decomp (x : Matsuo3C K η) :
    x = (x.c0 + 2⁻¹ * η * (x.c1 + x.c2)) • a0 + (-(2⁻¹ * (x.c1 + x.c2))) • v0 +
      (2⁻¹ * (x.c1 - x.c2)) • vEta := by
  have : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  ext <;> simp only [add_c0, add_c1, add_c2, smul_c0, smul_c1, smul_c2,
    a0_c0, a0_c1, a0_c2, v0_c0, v0_c1, v0_c2, vEta_c0, vEta_c1, vEta_c2, smul_eq_mul] <;>
    field_simp <;> ring

private lemma a0_mul_v0_mem : (v0 : Matsuo3C K η) ∈ eigenspace K a0 0 := by
  have : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [mem_eigenspace_iff]; ext <;>
    simp only [mul_c0, mul_c1, mul_c2, a0_c0, a0_c1, a0_c2, v0_c0, v0_c1, v0_c2,
      zero_smul, zero_c0, zero_c1, zero_c2] <;> field_simp <;> ring

private lemma a0_mul_vEta_mem : (vEta : Matsuo3C K η) ∈ eigenspace K a0 η := by
  have : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [mem_eigenspace_iff]; ext <;>
    simp only [mul_c0, mul_c1, mul_c2, a0_c0, a0_c1, a0_c2, smul_c0, smul_c1, smul_c2,
      vEta_c0, vEta_c1, vEta_c2, smul_eq_mul] <;> field_simp <;> ring

private lemma eigenspace_a0_eq (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    eigenspace K (a0 : Matsuo3C K η) 1 = K ∙ a0 ∧
      eigenspace K (a0 : Matsuo3C K η) 0 = K ∙ v0 ∧
      eigenspace K (a0 : Matsuo3C K η) η = K ∙ vEta := by
  have ha0 : (a0 : Matsuo3C K η) ∈ eigenspace K a0 1 := by
    rw [mem_eigenspace_iff, a0_mul_a0, one_smul]
  have hv0 := a0_mul_v0_mem (K := K) (η := η); have hvη := a0_mul_vEta_mem (K := K) (η := η)
  have hall : ∀ (μ : K) {x : Matsuo3C K η}, x ∈ eigenspace K a0 μ →
      (μ = 1 → x ∈ K ∙ a0) ∧ (μ = 0 → x ∈ K ∙ v0) ∧ (μ = η → x ∈ K ∙ vEta) := by
    intro μ x hx
    set r1 := x.c0 + 2⁻¹ * η * (x.c1 + x.c2)
    set r0 := -(2⁻¹ * (x.c1 + x.c2)); set rη := 2⁻¹ * (x.c1 - x.c2)
    have hx_eq : x = r1 • a0 + r0 • v0 + rη • vEta := matsuo_decomp x
    have heq : r1 • (a0 : Matsuo3C K η) + (η * rη) • vEta =
        (μ * r1) • a0 + (μ * r0) • v0 + (μ * rη) • vEta := by
      calc r1 • (a0 : Matsuo3C K η) + (η * rη) • vEta = a0 * x := by
            nth_rw 1 [hx_eq]; rw [mul_add, mul_add, mul_smul_comm, a0_mul_a0, mul_smul_comm,
              (mem_eigenspace_iff K).mp hv0, mul_smul_comm, (mem_eigenspace_iff K).mp hvη,
              zero_smul, smul_zero, add_zero, smul_smul, mul_comm rη η]
        _ = μ • x := (mem_eigenspace_iff K).mp hx
        _ = (μ * r1) • a0 + (μ * r0) • v0 + (μ * rη) • vEta := by
            nth_rw 1 [hx_eq]; rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    have hc0 := congrArg c0 heq; have hc1 := congrArg c1 heq; have hc2 := congrArg c2 heq
    simp only [add_c0, add_c1, add_c2, smul_c0, smul_c1, smul_c2, a0_c0, a0_c1, a0_c2,
      v0_c0, v0_c1, v0_c2, vEta_c0, vEta_c1, vEta_c2, smul_eq_mul] at hc0 hc1 hc2
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    have hr0_eq : μ * r0 = 0 := mul_left_cancel₀ h2 (by rw [mul_zero]; linear_combination hc1 + hc2)
    have hrη_eq : (η - μ) * rη = 0 :=
      mul_left_cancel₀ h2 (by rw [mul_zero]; linear_combination hc1 - hc2)
    have hr1_eq : (1 - μ) * r1 - η * (μ * r0) = 0 := by linear_combination hc0
    refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_, fun hη ↦ ?_⟩
    · subst h1
      have z0 : r0 = 0 := by rwa [one_mul] at hr0_eq
      have zη : rη = 0 := (mul_eq_zero.mp hrη_eq).resolve_left (sub_ne_zero.mpr hη1)
      rw [hx_eq, z0, zη, zero_smul, zero_smul, add_zero, add_zero]
      exact Submodule.mem_span_singleton.mpr ⟨r1, rfl⟩
    · subst h0
      have z1 : r1 = 0 := by rwa [sub_zero, one_mul, zero_mul, mul_zero, sub_zero] at hr1_eq
      have zη : rη = 0 := (mul_eq_zero.mp (by rwa [sub_zero] at hrη_eq)).resolve_left hη0
      rw [hx_eq, z1, zη, zero_smul, zero_smul, zero_add, add_zero]
      exact Submodule.mem_span_singleton.mpr ⟨r0, rfl⟩
    · subst hη
      have z0 : r0 = 0 := (mul_eq_zero.mp hr0_eq).resolve_left hη0
      rw [z0, mul_zero, mul_zero, sub_zero] at hr1_eq
      have z1 : r1 = 0 := (mul_eq_zero.mp hr1_eq).resolve_left (sub_ne_zero.mpr hη1.symm)
      rw [hx_eq, z1, z0, zero_smul, zero_smul, zero_add, zero_add]
      exact Submodule.mem_span_singleton.mpr ⟨rη, rfl⟩
  have hle : ∀ {v : Matsuo3C K η} {μ : K}, v ∈ eigenspace K a0 μ → K ∙ v ≤ eigenspace K a0 μ :=
    fun hv _ hx ↦ by
      rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩; exact Submodule.smul_mem _ r hv
  exact ⟨le_antisymm (fun _ hx ↦ (hall 1 hx).1 rfl) (hle ha0),
    le_antisymm (fun _ hx ↦ (hall 0 hx).2.1 rfl) (hle hv0),
    le_antisymm (fun _ hx ↦ (hall η hx).2.2 rfl) (hle hvη)⟩

/-- The basis idempotent $a_0 \in M_\eta$ is a primitive $\mathcal{J}(\eta)$-axis. -/
theorem isPrimitiveAxis_a0 (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw (a0 : Matsuo3C K η) := by
  have : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  obtain ⟨he1, he0, heη⟩ := eigenspace_a0_eq (K := K) hη0 hη1
  have hv0_mem := a0_mul_v0_mem (K := K) (η := η); have hvη_mem := a0_mul_vEta_mem (K := K) (η := η)
  have ha0_mem : (a0 : Matsuo3C K η) ∈ eigenspace K a0 1 := by
    rw [mem_eigenspace_iff, a0_mul_a0, one_smul]
  refine isPrimitiveAxis_iff.mpr ⟨by simp, fun h ↦ one_ne_zero (congrArg c0 h), a0_mul_a0, he1,
    ?_, ?_⟩
  · rw [eq_top_iff]; intro x _; rw [matsuo_decomp x]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (mem_eigenspaceSum_of_mem K (by simp) (Submodule.smul_mem _ _ ha0_mem))
      (mem_eigenspaceSum_of_mem K (by simp) (Submodule.smul_mem _ _ hv0_mem)))
      (mem_eigenspaceSum_of_mem K (by simp) (Submodule.smul_mem _ _ hvη_mem))
  · intro μ hμ ν hν x hx y hy
    simp only [jordanFusionLaw_carrier, Set.mem_insert_iff, Set.mem_singleton_iff] at hμ hν
    have hv0_sq : (v0 : Matsuo3C K η) * v0 = (-(η + 1)) • v0 := by
      ext <;> simp only [mul_c0, mul_c1, mul_c2, smul_c0, smul_c1, smul_c2,
        v0_c0, v0_c1, v0_c2, smul_eq_mul] <;> field_simp <;> ring
    have hv0_vη : (v0 : Matsuo3C K η) * vEta = (η ^ 2 - 1) • vEta := by
      ext <;> simp only [mul_c0, mul_c1, mul_c2, smul_c0, smul_c1, smul_c2,
        v0_c0, v0_c1, v0_c2, vEta_c0, vEta_c1, vEta_c2, smul_eq_mul] <;> field_simp <;> ring
    have hvη_sq : (vEta : Matsuo3C K η) * vEta = (η * (2 - η)) • a0 + (η - 1) • v0 := by
      ext <;> simp only [mul_c0, mul_c1, mul_c2, add_c0, add_c1, add_c2, smul_c0, smul_c1, smul_c2,
        a0_c0, a0_c1, a0_c2, v0_c0, v0_c1, v0_c2, vEta_c0, vEta_c1, vEta_c2, smul_eq_mul] <;>
        field_simp <;> ring
    rcases hμ with rfl | rfl | rfl <;> rcases hν with rfl | rfl | rfl
    · rw [he1, Submodule.mem_span_singleton] at hx hy; rcases hx with ⟨r, rfl⟩
      rcases hy with ⟨s, rfl⟩; rw [jordanFusionLaw_star_one_one, eigenspaceSum_singleton,
        smul_mul_assoc, mul_smul_comm, a0_mul_a0]
      exact Submodule.smul_mem _ r (Submodule.smul_mem _ s ha0_mem)
    · rw [he1, Submodule.mem_span_singleton] at hx; rcases hx with ⟨r, rfl⟩
      rw [jordanFusionLaw_star_one_zero, eigenspaceSum_empty, Submodule.mem_bot,
        smul_mul_assoc, (mem_eigenspace_iff K).mp hy, zero_smul, smul_zero]
    · rw [he1, Submodule.mem_span_singleton] at hx; rcases hx with ⟨r, rfl⟩
      rw [jordanFusionLaw_star_one_eta, eigenspaceSum_singleton, smul_mul_assoc,
        (mem_eigenspace_iff K).mp hy]
      exact Submodule.smul_mem _ r (Submodule.smul_mem _ _ hy)
    · rw [he1, Submodule.mem_span_singleton] at hy; rcases hy with ⟨s, rfl⟩
      rw [jordanFusionLaw_star_zero_one, eigenspaceSum_empty, Submodule.mem_bot,
        mul_comm, smul_mul_assoc, (mem_eigenspace_iff K).mp hx, zero_smul, smul_zero]
    · rw [he0, Submodule.mem_span_singleton] at hx hy; rcases hx with ⟨r, rfl⟩
      rcases hy with ⟨s, rfl⟩; rw [jordanFusionLaw_star_zero_zero, eigenspaceSum_singleton,
        smul_mul_assoc, mul_smul_comm, hv0_sq]
      exact Submodule.smul_mem _ r (Submodule.smul_mem _ s (Submodule.smul_mem _ _ hv0_mem))
    · rw [he0, Submodule.mem_span_singleton] at hx; rw [heη, Submodule.mem_span_singleton] at hy
      rcases hx with ⟨r, rfl⟩; rcases hy with ⟨s, rfl⟩
      rw [jordanFusionLaw_star_zero_eta, eigenspaceSum_singleton, smul_mul_assoc,
        mul_smul_comm, hv0_vη]
      exact Submodule.smul_mem _ r (Submodule.smul_mem _ s (Submodule.smul_mem _ _ hvη_mem))
    · rw [he1, Submodule.mem_span_singleton] at hy; rcases hy with ⟨s, rfl⟩
      rw [jordanFusionLaw_star_eta_one, eigenspaceSum_singleton, mul_comm, smul_mul_assoc,
        (mem_eigenspace_iff K).mp hx]
      exact Submodule.smul_mem _ s (Submodule.smul_mem _ _ hx)
    · rw [heη, Submodule.mem_span_singleton] at hx; rw [he0, Submodule.mem_span_singleton] at hy
      rcases hx with ⟨r, rfl⟩; rcases hy with ⟨s, rfl⟩
      rw [jordanFusionLaw_star_eta_zero, eigenspaceSum_singleton, mul_comm, smul_mul_assoc,
        mul_smul_comm, hv0_vη]
      exact Submodule.smul_mem _ s (Submodule.smul_mem _ r (Submodule.smul_mem _ _ hvη_mem))
    · rw [heη, Submodule.mem_span_singleton] at hx hy; rcases hx with ⟨r, rfl⟩
      rcases hy with ⟨s, rfl⟩; rw [jordanFusionLaw_star_eta_eta, eigenspaceSum_insert,
        eigenspaceSum_singleton, smul_mul_assoc, mul_smul_comm, hvη_sq]
      exact Submodule.smul_mem _ r (Submodule.smul_mem _ s
        (Submodule.add_mem_sup (Submodule.smul_mem _ _ ha0_mem) (Submodule.smul_mem _ _ hv0_mem)))

/-- The basis idempotent $a_2 \in M_\eta$ is a primitive $\mathcal{J}(\eta)$-axis. -/
theorem isPrimitiveAxis_a2 (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw (a2 : Matsuo3C K η) :=
  cycleEquiv_a0 (K := K) (η := η) ▸
    (isPrimitiveAxis_a0 hη0 hη1).map_equiv cycleEquiv cycleEquiv_mul

/-- The basis idempotent $a_1 \in M_\eta$ is a primitive $\mathcal{J}(\eta)$-axis. -/
theorem isPrimitiveAxis_a1 (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw (a1 : Matsuo3C K η) :=
  cycleEquiv_a2 (K := K) (η := η) ▸
    (isPrimitiveAxis_a2 hη0 hη1).map_equiv cycleEquiv cycleEquiv_mul

/-- Explicit coordinate formula $\tau_{a_0}(c_0, c_1, c_2) = (c_0, c_2, c_1)$ for the Miyamoto
involution of $a_0$. -/
theorem miyamoto_a0_apply (hη0 : η ≠ 0) (hη1 : η ≠ 1) (x : Matsuo3C K η) :
    miyamoto (isPrimitiveAxis_a0 (K := K) hη0 hη1) x = ⟨x.c0, x.c2, x.c1⟩ := by
  have : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  set ha := isPrimitiveAxis_a0 (K := K) hη0 hη1
  have hpos1 : (a0 : Matsuo3C K η) ∈ posSubspace (jordanFusionLaw η hη0 hη1) a0 := by
    rw [posSubspace_def]
    exact mem_eigenspaceSum_of_mem K (μ := 1) (by simp) ha.self_mem_eigenspace_one
  have hpos0 : (v0 : Matsuo3C K η) ∈ posSubspace (jordanFusionLaw η hη0 hη1) a0 := by
    rw [posSubspace_def]; exact mem_eigenspaceSum_of_mem K (μ := 0) (by simp) a0_mul_v0_mem
  have hnegη : (vEta : Matsuo3C K η) ∈ negSubspace (jordanFusionLaw η hη0 hη1) a0 := by
    rw [negSubspace_def]; exact mem_eigenspaceSum_of_mem K (μ := η) (by simp) a0_mul_vEta_mem
  nth_rw 1 [matsuo_decomp x]
  rw [map_add, map_add, map_smul, map_smul, map_smul, miyamoto_apply_of_mem_posSubspace ha hpos1,
    miyamoto_apply_of_mem_posSubspace ha hpos0, miyamoto_apply_of_mem_negSubspace ha hnegη]
  ext <;> simp only [add_c0, add_c1, add_c2, smul_c0, smul_c1, smul_c2, neg_c0, neg_c1, neg_c2,
    a0_c0, a0_c1, a0_c2, v0_c0, v0_c1, v0_c2, vEta_c0, vEta_c1, vEta_c2, smul_eq_mul] <;>
    field_simp <;> ring

/-- The Miyamoto involution $\tau_{a_0}$ fixes $a_0$. -/
@[simp] theorem miyamoto_a0_a0 (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    miyamoto (isPrimitiveAxis_a0 (K := K) hη0 hη1) a0 = a0 := by rw [miyamoto_a0_apply]; rfl

/-- The Miyamoto involution $\tau_{a_0}$ sends $a_1$ to $a_2$ (nontrivial since $a_1 \ne a_2$). -/
@[simp] theorem miyamoto_a0_a1 (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    miyamoto (isPrimitiveAxis_a0 (K := K) hη0 hη1) a1 = a2 := by rw [miyamoto_a0_apply]; rfl

/-- The Miyamoto involution $\tau_{a_0}$ sends $a_2$ to $a_1$. -/
@[simp] theorem miyamoto_a0_a2 (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    miyamoto (isPrimitiveAxis_a0 (K := K) hη0 hη1) a2 = a1 := by rw [miyamoto_a0_apply]; rfl

/-- The Miyamoto involution $\tau_{a_2}$ sends $a_0$ to $a_1$. -/
@[simp] theorem miyamoto_a2_a0 (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    miyamoto (isPrimitiveAxis_a2 (K := K) hη0 hη1) a0 = a1 := by
  simpa only [cycleEquiv_a1, miyamoto_a0_a1, cycleEquiv_a2] using
    miyamoto_conj_equiv (isPrimitiveAxis_a0 (K := K) hη0 hη1)
      (isPrimitiveAxis_a2 (K := K) hη0 hη1) cycleEquiv cycleEquiv_mul cycleEquiv_a0 a1

/-- The Miyamoto involution $\tau_{a_2}$ sends $a_1$ to $a_0$. -/
@[simp] theorem miyamoto_a2_a1 (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    miyamoto (isPrimitiveAxis_a2 (K := K) hη0 hη1) a1 = a0 := by
  rw [← miyamoto_a2_a0 hη0 hη1, miyamoto_involutive]

/-- The Miyamoto involution $\tau_{a_1}$ sends $a_2$ to $a_0$. -/
@[simp] theorem miyamoto_a1_a2 (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    miyamoto (isPrimitiveAxis_a1 (K := K) hη0 hη1) a2 = a0 := by
  simpa only [cycleEquiv_a0, miyamoto_a2_a0, cycleEquiv_a1] using
    miyamoto_conj_equiv (isPrimitiveAxis_a2 (K := K) hη0 hη1)
      (isPrimitiveAxis_a1 (K := K) hη0 hη1) cycleEquiv cycleEquiv_mul cycleEquiv_a2 a0

/-- The Miyamoto involution $\tau_{a_1}$ sends $a_0$ to $a_2$. -/
@[simp] theorem miyamoto_a1_a0 (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    miyamoto (isPrimitiveAxis_a1 (K := K) hη0 hη1) a0 = a2 := by
  rw [← miyamoto_a1_a2 hη0 hη1, miyamoto_involutive]

/-- Nontriviality witness for the Miyamoto involution: $\tau_{a_0} \ne \mathrm{id}$ on $M_\eta$. -/
theorem miyamoto_a0_ne_refl (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    miyamoto (isPrimitiveAxis_a0 (K := K) hη0 hη1) ≠
      LinearEquiv.refl K (Matsuo3C K η) := fun h ↦ by
  have h1 := congrArg c1 (LinearEquiv.congr_fun h a1)
  simp only [miyamoto_a0_a1, LinearEquiv.refl_apply, a2_c1, a1_c1] at h1; exact zero_ne_one h1

/-- Nonzero negative witness for `IsPrimitiveAxis`: $2 a_0 \in M_\eta$ is not a primitive axis. -/
theorem not_isPrimitiveAxis_two_smul_a0 (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    ¬ IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw ((2 : K) • (a0 : Matsuo3C K η)) := by
  intro ha; have hsq := congrArg c0 ha.mul_self
  simp only [mul_c0, smul_c0, smul_c1, smul_c2, a0_c0, a0_c1, a0_c2, smul_eq_mul,
    mul_one, mul_zero, add_zero, sub_zero] at hsq
  have h21 : (2 : K) = 1 := mul_left_cancel₀ (NeZero.ne (2 : K)) (by linear_combination hsq)
  have h11 : (1 : K) + 1 = 2 := one_add_one_eq_two
  rw [h21] at h11; exact one_ne_zero (by linear_combination h11)

/-- The Gram matrix of `Matsuo3C.frobeniusForm` in the basis $(a_0, a_1, a_2)$ has determinant
$4^{-1}(\eta - 2)^2(\eta + 1)$. -/
theorem det_toMatrix_frobeniusForm :
    (LinearMap.BilinForm.toMatrix (stdBasis (K := K) (η := η)) frobeniusForm).det =
      4⁻¹ * (η - 2) ^ 2 * (η + 1) := by
  rw [toMatrix_frobeniusForm_eq, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.isValue,
    (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 0),
    (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1),
    ↓reduceIte]
  have : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [show (4 : K) = 2 * 2 by norm_num]; field_simp; ring

/-- `Matsuo3C.frobeniusForm` is nondegenerate if and only if $\eta \ne 2$ and $\eta \ne -1$. -/
theorem nondegenerate_frobeniusForm_iff :
    (frobeniusForm : LinearMap.BilinForm K (Matsuo3C K η)).Nondegenerate ↔
      η ≠ 2 ∧ η ≠ -1 := by
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (stdBasis (K := K) (η := η)),
    det_toMatrix_frobeniusForm]
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := (by norm_num : (4 : K) = 2 * 2) ▸ mul_ne_zero h2 h2
  exact ⟨fun hdet ↦ ⟨fun hη2 ↦ hdet (by rw [hη2]; ring), fun hηm1 ↦ hdet (by rw [hηm1]; ring)⟩,
    fun ⟨hη2, hηm1⟩ ↦ mul_ne_zero (mul_ne_zero (inv_ne_zero h4)
      (pow_ne_zero 2 (sub_ne_zero.mpr hη2))) (fun h0 ↦ hηm1 (eq_neg_of_add_eq_zero_left h0))⟩
end AxesAndDet
end Matsuo3C
section NonPrimitiveIdempotentWitness
/-- In the nontrivial commutative associative algebra $K \times K$, $(1, 1)$ is a nonzero
idempotent that is not a primitive $\mathcal{J}(\eta)$-axis. -/
theorem not_isPrimitiveAxis_prod_one {K : Type*} [Field K] {η : K}
    (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    ¬ IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw ((1, 1) : K × K) := fun ha ↦ by
  have hmem : ((1, 0) : K × K) ∈ eigenspace K ((1, 1) : K × K) 1 := by
    rw [mem_eigenspace_iff]; ext <;> simp
  rw [ha.eigenspace_one, Submodule.mem_span_singleton] at hmem; obtain ⟨r, hr⟩ := hmem
  have hr1 : r = 1 := by simpa only [Prod.smul_fst, smul_eq_mul, mul_one] using congrArg Prod.fst hr
  have hr0 : r = 0 := by simpa only [Prod.smul_snd, smul_eq_mul, mul_one] using congrArg Prod.snd hr
  exact one_ne_zero (hr1.symm.trans hr0)

/-- Negative witness for `IsFrobeniusForm` on $K \times K$. -/
theorem exists_not_isFrobeniusForm (K : Type*) [Field K] :
    ∃ B : LinearMap.BilinForm K (K × K), ¬ IsFrobeniusForm B := by
  refine ⟨LinearMap.mk₂ K (fun x y ↦ x.1 * y.2)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring), ?_⟩
  intro hB
  have h := hB.isSymm.eq (1, 0) (0, 1)
  simp only [LinearMap.mk₂_apply, mul_one, mul_zero] at h; exact one_ne_zero h
end NonPrimitiveIdempotentWitness

end AxialAlgebra
