module

public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.Algebra.Module.GradedModule
import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Bondal--Polishchuk and Gordon--Stafford $\mathbb{Z}$-Algebras

Foundational theory of Bondal--Polishchuk and Gordon--Stafford $\mathbb{Z}$-algebras over a
commutative semiring `R`, formalized under standard Lean axioms: diagonal associative algebras,
homomorphisms and equivalences, opposite and shifted $\mathbb{Z}$-algebras, embeddings of
$\mathbb{N}$-graded algebras and modules, finite-generation criteria for $\mathbb{N}$-graded
modules, and non-shift-periodic separation examples.

## Main definitions
- `PaperLib.ZAlgebra`, `PaperLib.ZAlgebra.IsUpperTriangular`, `PaperLib.ZAlgebra.Diag`,
  `PaperLib.ZAlgebraHom`, `PaperLib.ZAlgebraEquiv`, `PaperLib.ZAlgebra.op`,
  `PaperLib.ZAlgebra.shift`, `PaperLib.ZAlgebra.IsShiftPeriodic`
- `PaperLib.ZAlgebra.gradedPiece`, `PaperLib.ZAlgebra.ofGraded`,
  `PaperLib.ZAlgebra.ofGradedPieceEquiv`, `PaperLib.ZAlgebra.ofGradedDiagAlgEquiv`,
  `PaperLib.ZAlgebra.ofGradedShiftEquiv`
- `PaperLib.ZAlgebraModule`, `PaperLib.ZAlgebraModuleHom`, `PaperLib.ZAlgebraModule.shift`,
  `PaperLib.ZAlgebraModule.comap`, `PaperLib.ZAlgebraModule.ofGraded`,
  `PaperLib.ZAlgebraModule.toGradedAlgHom`, `PaperLib.ZAlgebraModule.toGradedModule`
- `PaperLib.GradedModule.gradeZeroSubmodule`, `PaperLib.ZAlgebra.polynomialNatGrade`,
  `PaperLib.ZAlgebra.diagVarySubmodule`, `PaperLib.ZAlgebra.diagVaryZAlgebra`

## Main results
- `PaperLib.ZAlgebra.isUpperTriangular_op_iff`, `PaperLib.ZAlgebra.isUpperTriangular_shift_iff`,
  `PaperLib.ZAlgebra.ofGraded_isUpperTriangular`, `PaperLib.ZAlgebra.ofGraded_isShiftPeriodic`
- `PaperLib.GradedModule.moduleFinite_of_fg_step`,
  `PaperLib.GradedModule.moduleFinite_of_fg_cyclic`
- `PaperLib.ZAlgebra.diagVaryZAlgebra_isUpperTriangular`,
  `PaperLib.ZAlgebra.not_isShiftPeriodic_diagVary`

## References
- A. I. Bondal and A. E. Polishchuk, *Homological properties of associative algebras: the method
  of helices*, Russian Acad. Sci. Izv. Math. **42** (1994), 219--260,
  doi:10.1070/im1994v042n02abeh001536.
- I. Gordon and J. T. Stafford, *Rational Cherednik algebras and Hilbert schemes*, Adv. Math.
  **198** (2005), 222--274, doi:10.1016/j.aim.2004.12.005.
- S. J. Sierra, *G-algebras, twistings, and equivalences of graded categories*, Algebr. Represent.
  Theory **14** (2011), 377--390, doi:10.1007/s10468-009-9193-y.
- M. Artin and J. J. Zhang, *Noncommutative projective schemes*, Adv. Math. **109** (1994),
  228--287, doi:10.1006/aima.1994.1087.
-/

public section

namespace PaperLib

open DirectSum

section ZAlgebraCore
universe u v w v₁ v₂ v₃

/-- A $\mathbb{Z}$-algebra over `R` on a `ℤ × ℤ`-indexed family of `R`-modules `B i j`. -/
structure ZAlgebra (R : Type u) [CommSemiring R] (B : ℤ → ℤ → Type v)
    [∀ i j, AddCommMonoid (B i j)] [∀ i j, Module R (B i j)] where
  /-- Bilinear multiplication `B i j →ₗ[R] B j k →ₗ[R] B i k`. -/
  mul {i j k : ℤ} : B i j →ₗ[R] B j k →ₗ[R] B i k
  /-- Local unit in `B i i`. -/
  one (i : ℤ) : B i i
  /-- Associativity of multiplication. -/
  mul_assoc {i j k l : ℤ} (a : B i j) (b : B j k) (c : B k l) : mul (mul a b) c = mul a (mul b c)
  /-- Left unitality of `one i`. -/
  one_mul {i j : ℤ} (a : B i j) : mul (one i) a = a
  /-- Right unitality of `one j`. -/
  mul_one {i j : ℤ} (a : B i j) : mul a (one j) = a

attribute [simp] ZAlgebra.one_mul ZAlgebra.mul_one

namespace ZAlgebra
section BasicAPI
variable {R : Type u} [CommSemiring R]
variable {C : ℤ → ℤ → Type v} [∀ i j, AddCommMonoid (C i j)] [∀ i j, Module R (C i j)]

@[ext] theorem ext {B₁ B₂ : ZAlgebra R C}
    (h_mul : ∀ {i j k : ℤ} (a : C i j) (b : C j k), B₁.mul a b = B₂.mul a b)
    (h_one : ∀ i : ℤ, B₁.one i = B₂.one i) : B₁ = B₂ := by
  cases B₁; cases B₂; simp only [mk.injEq]
  exact ⟨funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ LinearMap.ext₂ h_mul, funext h_one⟩

/-- `B` is upper triangular if every strictly lower-triangular component (`j < i`) is trivial. -/
def IsUpperTriangular (_B : ZAlgebra R C) : Prop := ∀ ⦃i j : ℤ⦄, j < i → Subsingleton (C i j)

@[grind =] theorem isUpperTriangular_iff (B : ZAlgebra R C) :
    B.IsUpperTriangular ↔ ∀ ⦃i j : ℤ⦄, j < i → Subsingleton (C i j) := Iff.rfl

theorem eq_zero_of_lt {B : ZAlgebra R C} (hB : B.IsUpperTriangular) {i j : ℤ} (hij : j < i)
    (x : C i j) : x = 0 := @Subsingleton.elim _ (hB hij) x 0

/-- The diagonal component `C i i` wrapped as a unital associative $R$-algebra. -/
@[ext] structure Diag (B : ZAlgebra R C) (i : ℤ) where
  /-- Underlying element of `C i i`. -/
  val : C i i

namespace Diag
variable (B : ZAlgebra R C) (i : ℤ)
theorem val_injective : Function.Injective (Diag.val (B := B) (i := i)) := fun _ _ ↦ Diag.ext

instance : Zero (B.Diag i) := ⟨⟨0⟩⟩

instance : One (B.Diag i) := ⟨⟨B.one i⟩⟩

instance : Add (B.Diag i) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance : Mul (B.Diag i) := ⟨fun x y ↦ ⟨B.mul x.val y.val⟩⟩

instance : SMul ℕ (B.Diag i) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance : SMul R (B.Diag i) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

instance : AddCommMonoid (B.Diag i) :=
  (val_injective B i).addCommMonoid Diag.val rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Semiring (B.Diag i) where
  left_distrib x y z := Diag.ext (map_add (B.mul x.val) y.val z.val)
  right_distrib x y z := Diag.ext (by
    change B.mul (x.val + y.val) z.val = B.mul x.val z.val + B.mul y.val z.val
    rw [map_add, LinearMap.add_apply])
  zero_mul x := Diag.ext (by change B.mul 0 x.val = 0; rw [map_zero, LinearMap.zero_apply])
  mul_zero x := Diag.ext (map_zero (B.mul x.val))
  mul_assoc x y z := Diag.ext (B.mul_assoc x.val y.val z.val)
  one_mul x := Diag.ext (B.one_mul x.val)
  mul_one x := Diag.ext (B.mul_one x.val)

instance : Module R (B.Diag i) :=
  (val_injective B i).module R ⟨⟨Diag.val, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

instance : Algebra R (B.Diag i) := Algebra.ofModule
  (fun r x y ↦ Diag.ext (by
    change B.mul (r • x.val) y.val = r • B.mul x.val y.val; rw [map_smul, LinearMap.smul_apply]))
  (fun r x y ↦ Diag.ext (map_smul (B.mul x.val) r y.val))

@[simp] theorem val_zero : (0 : B.Diag i).val = 0 := rfl

@[simp] theorem val_one : (1 : B.Diag i).val = B.one i := rfl

@[simp] theorem val_add (x y : B.Diag i) : (x + y).val = x.val + y.val := rfl

@[simp] theorem val_mul (x y : B.Diag i) : (x * y).val = B.mul x.val y.val := rfl

@[simp] theorem val_smul (r : R) (x : B.Diag i) : (r • x).val = r • x.val := rfl

@[simp] theorem val_algebraMap (r : R) : (algebraMap R (B.Diag i) r).val = r • B.one i := rfl

/-- The canonical $R$-linear equivalence `B.Diag i ≃ₗ[R] C i i`. -/
def linearEquiv : B.Diag i ≃ₗ[R] C i i :=
  { toFun := Diag.val, invFun := fun x ↦ ⟨x⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp] theorem linearEquiv_apply (x : B.Diag i) : Diag.linearEquiv B i x = x.val := by rfl

@[simp] theorem linearEquiv_symm_apply (x : C i i) : (Diag.linearEquiv B i).symm x = ⟨x⟩ := by rfl
end Diag
end BasicAPI

section DiagRing
variable {R : Type u} [CommSemiring R]
variable {C : ℤ → ℤ → Type v} [∀ i j, AddCommGroup (C i j)] [∀ i j, Module R (C i j)]
instance (B : ZAlgebra R C) (i : ℤ) : Ring (B.Diag i) where
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  sub_eq_add_neg x y := Diag.ext (sub_eq_add_neg x.val y.val)
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := Diag.ext (zero_zsmul x.val)
  zsmul_succ' n x := Diag.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := Diag.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := Diag.ext (neg_add_cancel x.val)

@[simp] theorem Diag.val_neg (B : ZAlgebra R C) (i : ℤ) (x : B.Diag i) : (-x).val = -x.val := rfl

@[simp] theorem Diag.val_sub (B : ZAlgebra R C) (i : ℤ) (x y : B.Diag i) :
    (x - y).val = x.val - y.val := rfl
end DiagRing
end ZAlgebra

section Morphisms
variable {R : Type u} [CommSemiring R]
variable {C₁ : ℤ → ℤ → Type v₁} [∀ i j, AddCommMonoid (C₁ i j)] [∀ i j, Module R (C₁ i j)]
variable {C₂ : ℤ → ℤ → Type v₂} [∀ i j, AddCommMonoid (C₂ i j)] [∀ i j, Module R (C₂ i j)]
variable {C₃ : ℤ → ℤ → Type v₃} [∀ i j, AddCommMonoid (C₃ i j)] [∀ i j, Module R (C₃ i j)]

/-- A homomorphism of $\mathbb{Z}$-algebras over `R`. -/
structure ZAlgebraHom (B₁ : ZAlgebra R C₁) (B₂ : ZAlgebra R C₂) where
  /-- Componentwise $R$-linear map. -/
  toFun : ∀ {i j : ℤ}, C₁ i j →ₗ[R] C₂ i j
  /-- Preservation of local units. -/
  map_one' : ∀ i : ℤ, toFun (B₁.one i) = B₂.one i
  /-- Preservation of graded multiplication. -/
  map_mul' : ∀ {i j k : ℤ} (a : C₁ i j) (b : C₁ j k),
    toFun (B₁.mul a b) = B₂.mul (toFun a) (toFun b)

namespace ZAlgebraHom
variable {B₁ : ZAlgebra R C₁} {B₂ : ZAlgebra R C₂} {B₃ : ZAlgebra R C₃}
@[ext] theorem ext {f g : ZAlgebraHom B₁ B₂} (h : ∀ {i j : ℤ} (x : C₁ i j), f.toFun x = g.toFun x) :
    f = g := by cases f; cases g; simp only [mk.injEq]; funext i j; exact LinearMap.ext h

@[simp] theorem map_one (f : ZAlgebraHom B₁ B₂) (i : ℤ) :
    f.toFun (B₁.one i) = B₂.one i := f.map_one' i

@[simp] theorem map_mul (f : ZAlgebraHom B₁ B₂) {i j k : ℤ} (a : C₁ i j) (b : C₁ j k) :
    f.toFun (B₁.mul a b) = B₂.mul (f.toFun a) (f.toFun b) := f.map_mul' a b

/-- Identity $\mathbb{Z}$-algebra homomorphism. -/
def id (B : ZAlgebra R C₁) : ZAlgebraHom B B := ⟨LinearMap.id, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp] theorem id_toFun (B : ZAlgebra R C₁) (i j : ℤ) :
    (id B).toFun (i := i) (j := j) = LinearMap.id := by rfl

/-- Composition of $\mathbb{Z}$-algebra homomorphisms. -/
def comp (g : ZAlgebraHom B₂ B₃) (f : ZAlgebraHom B₁ B₂) : ZAlgebraHom B₁ B₃ :=
  ⟨fun {i j} ↦ g.toFun.comp (f.toFun (i := i) (j := j)), fun _ ↦ by simp, fun _ _ ↦ by simp⟩

@[simp] theorem comp_toFun (g : ZAlgebraHom B₂ B₃) (f : ZAlgebraHom B₁ B₂) (i j : ℤ) :
    (g.comp f).toFun (i := i) (j := j) = g.toFun.comp f.toFun := by rfl

@[simp] theorem id_comp (f : ZAlgebraHom B₁ B₂) : (id B₂).comp f = f := by ext; rfl

@[simp] theorem comp_id (f : ZAlgebraHom B₁ B₂) : f.comp (id B₁) = f := by ext; rfl

theorem comp_assoc {C₄ : ℤ → ℤ → Type*} [∀ i j, AddCommMonoid (C₄ i j)] [∀ i j, Module R (C₄ i j)]
    {B₄ : ZAlgebra R C₄} (h : ZAlgebraHom B₃ B₄) (g : ZAlgebraHom B₂ B₃) (f : ZAlgebraHom B₁ B₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

/-- Induced $R$-algebra homomorphism on the `i`-th diagonal algebra. -/
def diagAlgHom (f : ZAlgebraHom B₁ B₂) (i : ℤ) : B₁.Diag i →ₐ[R] B₂.Diag i :=
  { toFun := fun x ↦ ⟨f.toFun x.val⟩, map_one' := ZAlgebra.Diag.ext (f.map_one i),
    map_mul' := fun x y ↦ ZAlgebra.Diag.ext (f.map_mul x.val y.val),
    map_zero' := ZAlgebra.Diag.ext (map_zero f.toFun),
    map_add' := fun x y ↦ ZAlgebra.Diag.ext (map_add f.toFun x.val y.val),
    commutes' := fun _ ↦ ZAlgebra.Diag.ext (by simp) }

@[simp] theorem diagAlgHom_apply (f : ZAlgebraHom B₁ B₂) (i : ℤ) (x : B₁.Diag i) :
    (f.diagAlgHom i x).val = f.toFun x.val := by rfl
end ZAlgebraHom

/-- An equivalence of $\mathbb{Z}$-algebras over `R`. -/
@[ext] structure ZAlgebraEquiv (B₁ : ZAlgebra R C₁) (B₂ : ZAlgebra R C₂) where
  /-- Forward homomorphism. -/
  toHom : ZAlgebraHom B₁ B₂
  /-- Inverse homomorphism. -/
  invHom : ZAlgebraHom B₂ B₁
  /-- Left inverse identity. -/
  left_inv : invHom.comp toHom = ZAlgebraHom.id B₁
  /-- Right inverse identity. -/
  right_inv : toHom.comp invHom = ZAlgebraHom.id B₂

namespace ZAlgebraEquiv
variable {B₁ : ZAlgebra R C₁} {B₂ : ZAlgebra R C₂} {B₃ : ZAlgebra R C₃}
/-- Reflexive $\mathbb{Z}$-algebra equivalence. -/
def refl (B : ZAlgebra R C₁) : ZAlgebraEquiv B B :=
  ⟨ZAlgebraHom.id B, ZAlgebraHom.id B, ZAlgebraHom.id_comp _, ZAlgebraHom.id_comp _⟩

/-- Symmetry of $\mathbb{Z}$-algebra equivalences. -/
def symm (e : ZAlgebraEquiv B₁ B₂) : ZAlgebraEquiv B₂ B₁ :=
  ⟨e.invHom, e.toHom, e.right_inv, e.left_inv⟩

/-- Transitivity of $\mathbb{Z}$-algebra equivalences. -/
def trans (e₁ : ZAlgebraEquiv B₁ B₂) (e₂ : ZAlgebraEquiv B₂ B₃) : ZAlgebraEquiv B₁ B₃ :=
  ⟨e₂.toHom.comp e₁.toHom, e₁.invHom.comp e₂.invHom,
    by rw [ZAlgebraHom.comp_assoc, ← ZAlgebraHom.comp_assoc e₂.invHom, e₂.left_inv,
      ZAlgebraHom.id_comp, e₁.left_inv],
    by rw [ZAlgebraHom.comp_assoc, ← ZAlgebraHom.comp_assoc e₁.toHom, e₁.right_inv,
      ZAlgebraHom.id_comp, e₂.right_inv]⟩

@[simp] theorem apply_symm_apply (e : ZAlgebraEquiv B₁ B₂) {i j : ℤ} (y : C₂ i j) :
    e.toHom.toFun (e.invHom.toFun y) = y := by
  simpa using congrArg (fun φ : ZAlgebraHom B₂ B₂ ↦ φ.toFun y) e.right_inv

@[simp] theorem symm_apply_apply (e : ZAlgebraEquiv B₁ B₂) {i j : ℤ} (x : C₁ i j) :
    e.invHom.toFun (e.toHom.toFun x) = x := by
  simpa using congrArg (fun φ : ZAlgebraHom B₁ B₁ ↦ φ.toFun x) e.left_inv

@[simp] theorem refl_toHom (B : ZAlgebra R C₁) : (refl B).toHom = ZAlgebraHom.id B := by rfl

@[simp] theorem symm_toHom (e : ZAlgebraEquiv B₁ B₂) : e.symm.toHom = e.invHom := by rfl

@[simp] theorem trans_toHom (e₁ : ZAlgebraEquiv B₁ B₂) (e₂ : ZAlgebraEquiv B₂ B₃) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom := by rfl

/-- Induced $R$-linear equivalence on each `(i, j)`-component. -/
def toLinearEquiv (e : ZAlgebraEquiv B₁ B₂) (i j : ℤ) : C₁ i j ≃ₗ[R] C₂ i j :=
  { e.toHom.toFun with
    invFun := e.invHom.toFun, left_inv := e.symm_apply_apply, right_inv := e.apply_symm_apply }

/-- Induced $R$-algebra equivalence on the `i`-th diagonal algebra. -/
def diagAlgEquiv (e : ZAlgebraEquiv B₁ B₂) (i : ℤ) : B₁.Diag i ≃ₐ[R] B₂.Diag i :=
  { toFun := fun x ↦ ⟨e.toHom.toFun x.val⟩, invFun := fun x ↦ ⟨e.invHom.toFun x.val⟩,
    left_inv := fun x ↦ ZAlgebra.Diag.ext (e.symm_apply_apply x.val),
    right_inv := fun x ↦ ZAlgebra.Diag.ext (e.apply_symm_apply x.val),
    map_mul' := fun x y ↦ ZAlgebra.Diag.ext (e.toHom.map_mul x.val y.val),
    map_add' := fun x y ↦ ZAlgebra.Diag.ext (map_add e.toHom.toFun x.val y.val),
    commutes' := fun _ ↦ ZAlgebra.Diag.ext (by simp) }
end ZAlgebraEquiv
end Morphisms

namespace ZAlgebra
section CastComponent
/-- Transport an $R$-module component along index equalities. -/
def castComponent (R : Type u) [CommSemiring R] (C : ℤ → ℤ → Type v)
    [∀ i j, AddCommMonoid (C i j)] [∀ i j, Module R (C i j)]
    {i₁ i₂ j₁ j₂ : ℤ} (hi : i₁ = i₂) (hj : j₁ = j₂) : C i₁ j₁ ≃ₗ[R] C i₂ j₂ :=
  hi ▸ hj ▸ LinearEquiv.refl R (C i₁ j₁)
end CastComponent

section OpAndShift
variable {R : Type u} [CommSemiring R]
variable {C : ℤ → ℤ → Type v} [∀ i j, AddCommMonoid (C i j)] [∀ i j, Module R (C i j)]

/-- The opposite $\mathbb{Z}$-algebra `B.op` on `(i, j) ↦ C (-j) (-i)`. -/
def op (B : ZAlgebra R C) : ZAlgebra R (fun i j ↦ C (-j) (-i)) :=
  ⟨fun {i j k} ↦ LinearMap.mk₂' R R (fun (a : C (-j) (-i)) (b : C (-k) (-j)) ↦ B.mul b a)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp),
    fun i ↦ B.one (-i), fun a b c ↦ (B.mul_assoc c b a).symm, B.mul_one, B.one_mul⟩

@[simp] theorem op_mul (B : ZAlgebra R C) {i j k : ℤ} (a : C (-j) (-i)) (b : C (-k) (-j)) :
    B.op.mul a b = B.mul b a := by rfl

@[simp] theorem op_one (B : ZAlgebra R C) (i : ℤ) : B.op.one i = B.one (-i) := by rfl

theorem isUpperTriangular_op_iff (B : ZAlgebra R C) :
    B.op.IsUpperTriangular ↔ B.IsUpperTriangular :=
  ⟨fun h i j hij ↦ by simpa only [Int.neg_neg] using h (i := -j) (j := -i) (by omega),
    fun h _ _ hij ↦ h (by omega)⟩

/-- The `i`-th diagonal algebra of `B.op` is $R$-algebra isomorphic to `(B.Diag (-i))ᵐᵒᵖ`. -/
def diagOpAlgEquiv (B : ZAlgebra R C) (i : ℤ) : B.op.Diag i ≃ₐ[R] (B.Diag (-i))ᵐᵒᵖ :=
  { toFun := fun x ↦ MulOpposite.op ⟨x.val⟩, invFun := fun y ↦ ⟨y.unop.val⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }

theorem castComponent_one (B : ZAlgebra R C) {i₁ i₂ : ℤ} (h : i₁ = i₂) :
    castComponent R C h h (B.one i₁) = B.one i₂ := by cases h; rfl

theorem castComponent_mul (B : ZAlgebra R C) {i₁ i₂ j₁ j₂ k₁ k₂ : ℤ}
    (hi : i₁ = i₂) (hj : j₁ = j₂) (hk : k₁ = k₂) (a : C i₁ j₁) (b : C j₁ k₁) :
    castComponent R C hi hk (B.mul a b) =
      B.mul (castComponent R C hi hj a) (castComponent R C hj hk b) := by
  cases hi; cases hj; cases hk; rfl

/-- Double opposite is canonically equivalent to `B`. -/
def opOpEquiv (B : ZAlgebra R C) : ZAlgebraEquiv B.op.op B where
  toHom := ⟨fun {i j} ↦ (castComponent R C (Int.neg_neg i) (Int.neg_neg j)).toLinearMap,
    fun i ↦ castComponent_one B (Int.neg_neg i),
    fun {i j k} a b ↦ castComponent_mul B (Int.neg_neg i) (Int.neg_neg j) (Int.neg_neg k) a b⟩
  invHom := ⟨fun {i j} ↦ (castComponent R C (Int.neg_neg i) (Int.neg_neg j)).symm.toLinearMap,
    fun i ↦ (castComponent R C (Int.neg_neg i) (Int.neg_neg i)).symm_apply_eq.mpr
      (castComponent_one B (Int.neg_neg i)).symm,
    fun {i j k} a b ↦ (castComponent R C (Int.neg_neg i) (Int.neg_neg k)).symm_apply_eq.mpr (by
      simpa only [op_mul, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] using
        (castComponent_mul B (Int.neg_neg i) (Int.neg_neg j) (Int.neg_neg k)
          ((castComponent R C (Int.neg_neg i) (Int.neg_neg j)).symm a)
          ((castComponent R C (Int.neg_neg j) (Int.neg_neg k)).symm b)).symm)⟩
  left_inv := by ext; simp [ZAlgebraHom.comp_toFun]
  right_inv := by ext; simp [ZAlgebraHom.comp_toFun]

/-- Shifting `B` by `n : ℤ` yields the $\mathbb{Z}$-algebra on `(i, j) ↦ C (i + n) (j + n)`. -/
def shift (B : ZAlgebra R C) (n : ℤ) : ZAlgebra R (fun i j ↦ C (i + n) (j + n)) :=
  ⟨B.mul, fun i ↦ B.one (i + n), B.mul_assoc, B.one_mul, B.mul_one⟩

@[simp] theorem shift_mul (B : ZAlgebra R C) (n : ℤ) {i j k : ℤ}
    (a : C (i + n) (j + n)) (b : C (j + n) (k + n)) : (B.shift n).mul a b = B.mul a b := by rfl

@[simp] theorem shift_one (B : ZAlgebra R C) (n i : ℤ) : (B.shift n).one i = B.one (i + n) := by rfl

theorem isUpperTriangular_shift_iff (B : ZAlgebra R C) (n : ℤ) :
    (B.shift n).IsUpperTriangular ↔ B.IsUpperTriangular :=
  ⟨fun h i j hij ↦ by simpa only [sub_add_cancel] using h (i := i - n) (j := j - n) (by omega),
    fun h _ _ hij ↦ h (by omega)⟩

/-- The `i`-th diagonal algebra of `B.shift n` is isomorphic to `B.Diag (i + n)`. -/
def diagShiftAlgEquiv (B : ZAlgebra R C) (n i : ℤ) : (B.shift n).Diag i ≃ₐ[R] B.Diag (i + n) :=
  { toFun := fun x ↦ ⟨x.val⟩, invFun := fun x ↦ ⟨x.val⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }

/-- `B` is shift-periodic if it is equivalent to `B.shift n` for every `n : ℤ`. -/
def IsShiftPeriodic (B : ZAlgebra R C) : Prop := ∀ n : ℤ, Nonempty (ZAlgebraEquiv (B.shift n) B)

@[grind =] theorem isShiftPeriodic_iff (B : ZAlgebra R C) :
    B.IsShiftPeriodic ↔ ∀ n : ℤ, Nonempty (ZAlgebraEquiv (B.shift n) B) := Iff.rfl
end OpAndShift
end ZAlgebra
end ZAlgebraCore

section OfGraded
namespace ZAlgebra
universe u v
variable {R : Type u} [CommSemiring R] {S : Type v} [Semiring S] [Algebra R S]

/-- `(i, j)`-graded piece `Submodule R S` of `𝒜`: `𝒜 (j - i).toNat` for `i ≤ j`, `⊥` for `j < i`. -/
def gradedPiece (𝒜 : ℕ → Submodule R S) (i j : ℤ) : Submodule R S :=
  if i ≤ j then 𝒜 (j - i).toNat else ⊥

@[simp] theorem mem_gradedPiece_iff (𝒜 : ℕ → Submodule R S) {i j : ℤ} {x : S} :
    x ∈ gradedPiece 𝒜 i j ↔ (i ≤ j ∧ x ∈ 𝒜 (j - i).toNat) ∨ (j < i ∧ x = 0) := by
  by_cases hij : i ≤ j <;> simp [gradedPiece, hij, not_lt.mpr, lt_of_not_ge]

theorem gradedPiece_shift (𝒜 : ℕ → Submodule R S) (n i j : ℤ) :
    gradedPiece 𝒜 (i + n) (j + n) = gradedPiece 𝒜 i j := by
  by_cases hij : i ≤ j
  · simp [gradedPiece, hij, show i + n ≤ j + n by omega]
  · simp [gradedPiece, hij, show ¬ (i + n ≤ j + n) by omega]

/-- Upper-triangular $\mathbb{Z}$-algebra associated to an $\mathbb{N}$-graded $R$-algebra `𝒜`. -/
def ofGraded (𝒜 : ℕ → Submodule R S) [SetLike.GradedMonoid 𝒜] :
    ZAlgebra R (fun i j ↦ gradedPiece 𝒜 i j) where
  mul {i j k} := LinearMap.mk₂' R R
    (fun a b ↦ ⟨a.1 * b.1, by
      rcases (mem_gradedPiece_iff 𝒜).mp a.2 with ⟨hij, ha⟩ | ⟨_, ha0⟩
      · rcases (mem_gradedPiece_iff 𝒜).mp b.2 with ⟨hjk, hb⟩ | ⟨_, hb0⟩
        · exact (mem_gradedPiece_iff 𝒜).mpr (Or.inl ⟨le_trans hij hjk,
            (show (j - i).toNat + (k - j).toNat = (k - i).toNat by omega) ▸
              SetLike.GradedMul.mul_mem ha hb⟩)
        · simp [hb0]
      · simp [ha0]⟩)
    (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _)) (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _)) (fun _ _ _ ↦ Subtype.ext (mul_smul_comm _ _ _))
  one _ := ⟨1, (mem_gradedPiece_iff 𝒜).mpr (Or.inl ⟨le_rfl, by simp [SetLike.one_mem_graded]⟩)⟩
  mul_assoc _ _ _ := Subtype.ext (_root_.mul_assoc _ _ _)
  one_mul _ := Subtype.ext (_root_.one_mul _)
  mul_one _ := Subtype.ext (_root_.mul_one _)

@[simp] theorem ofGraded_mul_coe (𝒜 : ℕ → Submodule R S) [SetLike.GradedMonoid 𝒜]
    {i j k : ℤ} (a : gradedPiece 𝒜 i j) (b : gradedPiece 𝒜 j k) :
    ((ofGraded 𝒜).mul a b : S) = a.1 * b.1 := by rfl

@[simp] theorem ofGraded_one_coe (𝒜 : ℕ → Submodule R S) [SetLike.GradedMonoid 𝒜] (i : ℤ) :
    ((ofGraded 𝒜).one i : S) = 1 := by rfl

theorem ofGraded_isUpperTriangular (𝒜 : ℕ → Submodule R S) [SetLike.GradedMonoid 𝒜] :
    (ofGraded 𝒜).IsUpperTriangular := fun i j hij ↦ ⟨fun x y ↦ Subtype.ext <| by
  have h0 (z : gradedPiece 𝒜 i j) : (z : S) = 0 := by
    rcases (mem_gradedPiece_iff 𝒜).mp z.2 with ⟨h, _⟩ | ⟨_, hz⟩
    · exact absurd hij (not_lt.mpr h)
    · exact hz
  exact (h0 x).trans (h0 y).symm⟩

/-- For `i ≤ j`, `gradedPiece 𝒜 i j` is $R$-linearly equivalent to `𝒜 (j - i).toNat`. -/
def ofGradedPieceEquiv (𝒜 : ℕ → Submodule R S) {i j : ℤ} (hij : i ≤ j) :
    gradedPiece 𝒜 i j ≃ₗ[R] 𝒜 (j - i).toNat := LinearEquiv.ofEq _ _ (by simp [gradedPiece, hij])

@[simp] theorem ofGradedPieceEquiv_coe (𝒜 : ℕ → Submodule R S) {i j : ℤ} (hij : i ≤ j)
    (x : gradedPiece 𝒜 i j) : (ofGradedPieceEquiv 𝒜 hij x : S) = x.1 := by rfl

@[simp] theorem ofGradedPieceEquiv_symm_coe (𝒜 : ℕ → Submodule R S) {i j : ℤ} (hij : i ≤ j)
    (x : 𝒜 (j - i).toNat) : ((ofGradedPieceEquiv 𝒜 hij).symm x : S) = x.1 := by rfl

/-- Every diagonal algebra `(ofGraded 𝒜).Diag i` is $R$-algebra isomorphic to `𝒜 0`. -/
def ofGradedDiagAlgEquiv (𝒜 : ℕ → Submodule R S) [SetLike.GradedMonoid 𝒜] (i : ℤ) :
    (ofGraded 𝒜).Diag i ≃ₐ[R] 𝒜 0 :=
  { toFun := fun x ↦ ⟨x.val.1, by
      rcases (mem_gradedPiece_iff 𝒜).mp x.val.2 with ⟨_, hx⟩ | ⟨hlt, _⟩
      · simpa using hx
      · exact absurd hlt (lt_irrefl i)⟩,
    invFun := fun y ↦ ⟨⟨y.1, (mem_gradedPiece_iff 𝒜).mpr (Or.inl ⟨le_rfl, by simp⟩)⟩⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl,
    commutes' := fun _ ↦ Subtype.ext (by simp [Algebra.algebraMap_eq_smul_one]) }

@[simp] theorem ofGradedDiagAlgEquiv_coe (𝒜 : ℕ → Submodule R S) [SetLike.GradedMonoid 𝒜]
    (i : ℤ) (x : (ofGraded 𝒜).Diag i) : ((ofGradedDiagAlgEquiv 𝒜 i x : 𝒜 0) : S) = x.val.1 := by rfl

/-- Shifting `ofGraded 𝒜` by any `n : ℤ` yields an equivalent $\mathbb{Z}$-algebra. -/
def ofGradedShiftEquiv (𝒜 : ℕ → Submodule R S) [SetLike.GradedMonoid 𝒜] (n : ℤ) :
    ZAlgebraEquiv ((ofGraded 𝒜).shift n) (ofGraded 𝒜) :=
  ⟨⟨fun {i j} ↦ (LinearEquiv.ofEq _ _ (gradedPiece_shift 𝒜 n i j)).toLinearMap,
      fun _ ↦ Subtype.ext rfl, fun _ _ ↦ Subtype.ext rfl⟩,
    ⟨fun {i j} ↦ (LinearEquiv.ofEq _ _ (gradedPiece_shift 𝒜 n i j).symm).toLinearMap,
      fun _ ↦ Subtype.ext rfl, fun _ _ ↦ Subtype.ext rfl⟩,
    by ext; rfl, by ext; rfl⟩

theorem ofGraded_isShiftPeriodic (𝒜 : ℕ → Submodule R S) [SetLike.GradedMonoid 𝒜] :
    (ofGraded 𝒜).IsShiftPeriodic := fun n ↦ ⟨ofGradedShiftEquiv 𝒜 n⟩
end ZAlgebra
end OfGraded

section ZAlgebraModules
universe u v w v₁ v₂

/-- A left module over a $\mathbb{Z}$-algebra `B` on a `ℤ`-graded family of $R$-modules `M`. -/
structure ZAlgebraModule (R : Type u) [CommSemiring R] {C : ℤ → ℤ → Type v}
    [∀ i j, AddCommMonoid (C i j)] [∀ i j, Module R (C i j)] (B : ZAlgebra R C) (M : ℤ → Type w)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] where
  /-- Action map `C i j →ₗ[R] M j →ₗ[R] M i`. -/
  smul {i j : ℤ} : C i j →ₗ[R] M j →ₗ[R] M i
  /-- Compatibility with $\mathbb{Z}$-algebra multiplication. -/
  mul_smul {i j k : ℤ} (a : C i j) (b : C j k) (m : M k) : smul (B.mul a b) m = smul a (smul b m)
  /-- Unitality for `B.one i`. -/
  one_smul {i : ℤ} (m : M i) : smul (B.one i) m = m

attribute [simp] ZAlgebraModule.one_smul

section ModuleAPI
variable {R : Type u} [CommSemiring R]
variable {C : ℤ → ℤ → Type v} [∀ i j, AddCommMonoid (C i j)] [∀ i j, Module R (C i j)]

namespace ZAlgebraModule
section Basic
variable {B : ZAlgebra R C} {M : ℤ → Type w} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
@[ext] theorem ext {N₁ N₂ : ZAlgebraModule R B M}
    (h : ∀ {i j : ℤ} (a : C i j) (m : M j), N₁.smul a m = N₂.smul a m) : N₁ = N₂ := by
  cases N₁; cases N₂; simp only [mk.injEq]; funext i j; exact LinearMap.ext₂ h

/-- The diagonal algebra `B.Diag i` acts on `M i` as a module. -/
@[instance_reducible] def diagModule (N : ZAlgebraModule R B M) (i : ℤ) : Module (B.Diag i) (M i) :=
  { smul := fun a m ↦ N.smul a.val m, one_smul := N.one_smul,
    mul_smul := fun a b m ↦ N.mul_smul a.val b.val m,
    smul_zero := fun a ↦ map_zero (N.smul a.val), smul_add := fun a ↦ map_add (N.smul a.val),
    add_smul := fun _ _ _ ↦ by simp [HSMul.hSMul], zero_smul := fun _ ↦ by simp [HSMul.hSMul] }

/-- Shift of a `B`-module by `n : ℤ`, yielding a `(B.shift n)`-module on `i ↦ M (i + n)`. -/
def shift (N : ZAlgebraModule R B M) (n : ℤ) :
    ZAlgebraModule R (B.shift n) (fun i ↦ M (i + n)) := ⟨N.smul, N.mul_smul, N.one_smul⟩

@[simp] theorem shift_smul (N : ZAlgebraModule R B M) (n : ℤ) {i j : ℤ}
    (a : C (i + n) (j + n)) (m : M (j + n)) : (N.shift n).smul a m = N.smul a m := by rfl

/-- Restriction of scalars along `f : ZAlgebraHom B₁ B`. -/
def comap {C₁ : ℤ → ℤ → Type v₁} [∀ i j, AddCommMonoid (C₁ i j)] [∀ i j, Module R (C₁ i j)]
    {B₁ : ZAlgebra R C₁} (f : ZAlgebraHom B₁ B) (N : ZAlgebraModule R B M) :
    ZAlgebraModule R B₁ M :=
  ⟨fun {i j} ↦ N.smul.comp (f.toFun (i := i) (j := j)), fun _ _ _ ↦ by simp [N.mul_smul],
    fun _ ↦ by simp⟩

@[simp] theorem comap_smul {C₁ : ℤ → ℤ → Type v₁} [∀ i j, AddCommMonoid (C₁ i j)]
    [∀ i j, Module R (C₁ i j)] {B₁ : ZAlgebra R C₁} (f : ZAlgebraHom B₁ B)
    (N : ZAlgebraModule R B M) {i j : ℤ} (a : C₁ i j) (m : M j) :
    (N.comap f).smul a m = N.smul (f.toFun a) m := by rfl
end Basic
end ZAlgebraModule

/-- A homomorphism of modules over a $\mathbb{Z}$-algebra `B`. -/
structure ZAlgebraModuleHom {B : ZAlgebra R C}
    {M₁ : ℤ → Type v₁} [∀ i, AddCommMonoid (M₁ i)] [∀ i, Module R (M₁ i)]
    {M₂ : ℤ → Type v₂} [∀ i, AddCommMonoid (M₂ i)] [∀ i, Module R (M₂ i)]
    (N₁ : ZAlgebraModule R B M₁) (N₂ : ZAlgebraModule R B M₂) where
  /-- Componentwise $R$-linear map. -/
  toFun : ∀ {i : ℤ}, M₁ i →ₗ[R] M₂ i
  /-- Compatibility with the $\mathbb{Z}$-algebra action. -/
  map_smul' : ∀ {i j : ℤ} (a : C i j) (m : M₁ j), toFun (N₁.smul a m) = N₂.smul a (toFun m)

namespace ZAlgebraModuleHom
variable {B : ZAlgebra R C}
variable {M₁ : ℤ → Type v₁} [∀ i, AddCommMonoid (M₁ i)] [∀ i, Module R (M₁ i)]
variable {M₂ : ℤ → Type v₂} [∀ i, AddCommMonoid (M₂ i)] [∀ i, Module R (M₂ i)]
variable {M₃ : ℤ → Type*} [∀ i, AddCommMonoid (M₃ i)] [∀ i, Module R (M₃ i)]
variable {N₁ : ZAlgebraModule R B M₁} {N₂ : ZAlgebraModule R B M₂} {N₃ : ZAlgebraModule R B M₃}
@[ext] theorem ext {f g : ZAlgebraModuleHom N₁ N₂}
    (h : ∀ {i : ℤ} (x : M₁ i), f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; simp only [mk.injEq]; funext i; exact LinearMap.ext h

@[simp] theorem map_smul (f : ZAlgebraModuleHom N₁ N₂) {i j : ℤ} (a : C i j) (m : M₁ j) :
    f.toFun (N₁.smul a m) = N₂.smul a (f.toFun m) := f.map_smul' a m

/-- Identity homomorphism of a `B`-module. -/
def id (N : ZAlgebraModule R B M₁) : ZAlgebraModuleHom N N := ⟨LinearMap.id, fun _ _ ↦ rfl⟩

@[simp] theorem id_toFun (N : ZAlgebraModule R B M₁) (i : ℤ) :
    (id N).toFun (i := i) = LinearMap.id := by rfl

/-- Composition of `B`-module homomorphisms. -/
def comp (g : ZAlgebraModuleHom N₂ N₃) (f : ZAlgebraModuleHom N₁ N₂) : ZAlgebraModuleHom N₁ N₃ :=
  ⟨fun {i} ↦ g.toFun.comp (f.toFun (i := i)), fun _ _ ↦ by simp⟩

@[simp] theorem comp_toFun (g : ZAlgebraModuleHom N₂ N₃) (f : ZAlgebraModuleHom N₁ N₂) (i : ℤ) :
    (g.comp f).toFun (i := i) = g.toFun.comp f.toFun := by rfl

@[simp] theorem id_comp (f : ZAlgebraModuleHom N₁ N₂) : (id N₂).comp f = f := by ext; rfl

@[simp] theorem comp_id (f : ZAlgebraModuleHom N₁ N₂) : f.comp (id N₁) = f := by ext; rfl
end ZAlgebraModuleHom

namespace ZAlgebraModule
section GradedPieces
variable {S : Type*} [Semiring S] [Algebra R S] (𝒜 : ℕ → Submodule R S) [SetLike.GradedMonoid 𝒜]

/-- `ℤ`-graded piece of `ℳ : ℕ → Submodule R M`: `ℳ (-i).toNat` for `i ≤ 0`, `⊥` for `0 < i`. -/
def gradedPiece {M : Type*} [AddCommMonoid M] [Module R M] (ℳ : ℕ → Submodule R M) (i : ℤ) :
    Submodule R M := if i ≤ 0 then ℳ (-i).toNat else ⊥

@[simp] theorem mem_gradedPiece_iff {M : Type*} [AddCommMonoid M] [Module R M]
    (ℳ : ℕ → Submodule R M) {i : ℤ} {m : M} :
    m ∈ gradedPiece ℳ i ↔ (i ≤ 0 ∧ m ∈ ℳ (-i).toNat) ∨ (0 < i ∧ m = 0) := by
  by_cases hi : i ≤ 0 <;> simp [gradedPiece, hi, not_lt.mpr, lt_of_not_ge]

/-- Every $\mathbb{N}$-graded module over `𝒜` induces a `ZAlgebraModule` over
`ZAlgebra.ofGraded 𝒜`. -/
def ofGraded {M : Type*} [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
    (ℳ : ℕ → Submodule R M) [SetLike.GradedSMul 𝒜 ℳ] :
    ZAlgebraModule R (ZAlgebra.ofGraded 𝒜) (fun i ↦ gradedPiece ℳ i) where
  smul {i j} := LinearMap.mk₂' R R
    (fun a m ↦ ⟨a.1 • m.1, by
      rcases (ZAlgebra.mem_gradedPiece_iff 𝒜).mp a.2 with ⟨hij, ha⟩ | ⟨_, ha0⟩
      · rcases (mem_gradedPiece_iff ℳ).mp m.2 with ⟨hj, hm⟩ | ⟨_, hm0⟩
        · exact (mem_gradedPiece_iff ℳ).mpr (Or.inl ⟨le_trans hij hj,
            (show (j - i).toNat + (-j).toNat = (-i).toNat by omega) ▸
              SetLike.GradedSMul.smul_mem ha hm⟩)
        · simp [hm0]
      · simp [ha0]⟩)
    (fun _ _ _ ↦ Subtype.ext (add_smul _ _ _)) (fun _ _ _ ↦ Subtype.ext (smul_assoc _ _ _))
    (fun _ _ _ ↦ Subtype.ext (smul_add _ _ _)) (fun _ _ _ ↦ Subtype.ext (smul_comm _ _ _))
  mul_smul _ _ _ := Subtype.ext (smul_smul _ _ _).symm
  one_smul _ := Subtype.ext (_root_.one_smul _ _)

@[simp] theorem ofGraded_smul_coe {M : Type*} [AddCommMonoid M] [Module R M] [Module S M]
    [IsScalarTower R S M] (ℳ : ℕ → Submodule R M) [SetLike.GradedSMul 𝒜 ℳ]
    {i j : ℤ} (a : ZAlgebra.gradedPiece 𝒜 i j) (m : gradedPiece ℳ j) :
    (((ofGraded 𝒜 ℳ).smul a m : gradedPiece ℳ i) : M) = a.1 • m.1 := by rfl

/-- For `k : ℕ`, `gradedPiece ℳ (-k)` is $R$-linearly equivalent to `ℳ k`. -/
def gradedPieceNegNatEquiv {M : Type*} [AddCommMonoid M] [Module R M]
    (ℳ : ℕ → Submodule R M) (k : ℕ) : gradedPiece ℳ (-k : ℤ) ≃ₗ[R] ℳ k :=
  LinearEquiv.ofEq _ _ (by simp [gradedPiece])
end GradedPieces

section GradedReconstruction
variable {S : Type*} [Semiring S] [Algebra R S] (𝒜 : ℕ → Submodule R S) [GradedAlgebra 𝒜]

/-- Degree-`d` action of `𝒜 d` on `⨁ i : ℤ, Mz i` lowering degree by `d`. -/
def gradedStepEnd {Mz : ℤ → Type*} [∀ i, AddCommMonoid (Mz i)] [∀ i, Module R (Mz i)]
    (N : ZAlgebraModule R (ZAlgebra.ofGraded 𝒜) Mz) (d : ℕ) :
    𝒜 d →ₗ[R] Module.End R (⨁ i : ℤ, Mz i) where
  toFun a := DirectSum.toModule R ℤ (⨁ i : ℤ, Mz i) fun j ↦
    (DirectSum.lof R ℤ Mz (j - d)).comp
      (N.smul ⟨a.1, (ZAlgebra.mem_gradedPiece_iff 𝒜).mpr (Or.inl ⟨by omega, by simp⟩)⟩)
  map_add' a b := DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun m ↦ by
    simp only [DirectSum.toModule_lof, LinearMap.add_apply, LinearMap.comp_apply, ← map_add]
    let ha : ZAlgebra.gradedPiece 𝒜 (j - d) j :=
      ⟨a.1, (ZAlgebra.mem_gradedPiece_iff 𝒜).mpr (Or.inl ⟨by omega, by simp⟩)⟩
    let hb : ZAlgebra.gradedPiece 𝒜 (j - d) j :=
      ⟨b.1, (ZAlgebra.mem_gradedPiece_iff 𝒜).mpr (Or.inl ⟨by omega, by simp⟩)⟩
    congr 1; rw [show (⟨(a + b).1, _⟩ : ZAlgebra.gradedPiece 𝒜 (j - d) j) = ha + hb from
      Subtype.ext rfl, LinearMap.map_add, LinearMap.add_apply]
  map_smul' r a := DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun m ↦ by
    simp only [DirectSum.toModule_lof, LinearMap.smul_apply, LinearMap.comp_apply,
      RingHom.id_apply, ← LinearMap.map_smul]
    let ha : ZAlgebra.gradedPiece 𝒜 (j - d) j :=
      ⟨a.1, (ZAlgebra.mem_gradedPiece_iff 𝒜).mpr (Or.inl ⟨by omega, by simp⟩)⟩
    congr 1; change N.smul (r • ha) m = N.smul ha (r • m)
    rw [LinearMap.map_smul, LinearMap.smul_apply, map_smul]

/-- $R$-algebra homomorphism `S →ₐ[R] Module.End R (⨁ i : ℤ, Mz i)` induced by a `ZAlgebraModule`
over `ZAlgebra.ofGraded 𝒜`. -/
def toGradedAlgHom {Mz : ℤ → Type*} [∀ i, AddCommMonoid (Mz i)] [∀ i, Module R (Mz i)]
    (N : ZAlgebraModule R (ZAlgebra.ofGraded 𝒜) Mz) : S →ₐ[R] Module.End R (⨁ i : ℤ, Mz i) :=
  AlgHom.comp
    (AlgHom.ofLinearMap (DirectSum.toModule R ℕ (Module.End R (⨁ i : ℤ, Mz i)) (gradedStepEnd 𝒜 N))
      (by
        change DirectSum.toModule R ℕ _ (gradedStepEnd 𝒜 N) (DirectSum.of (fun d ↦ ↥(𝒜 d)) 0 1) = 1
        rw [← DirectSum.lof_eq_of R ℕ (fun d ↦ ↥(𝒜 d)) 0 1, DirectSum.toModule_lof]
        refine DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun m ↦ ?_
        simp only [gradedStepEnd, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.toModule_lof,
          LinearMap.comp_apply, one_apply_eq_self]
        have hs : ∀ (k : ℤ) (_ : k = j) (u : ZAlgebra.gradedPiece 𝒜 k j), (u : S) = 1 →
            DirectSum.lof R ℤ Mz k (N.smul u m) = DirectSum.lof R ℤ Mz j m := by
          rintro _ rfl u hu
          rw [show u = (ZAlgebra.ofGraded 𝒜).one _ from Subtype.ext hu, N.one_smul]
        exact hs (j - (0 : ℕ)) (by simp) _ rfl)
      (fun x y ↦ by
        induction x using DirectSum.induction_on with
        | zero => simp
        | of d₁ a₁ =>
          induction y using DirectSum.induction_on with
          | zero => simp
          | of d₂ a₂ =>
            rw [DirectSum.of_mul_of, ← DirectSum.lof_eq_of R ℕ (fun d ↦ ↥(𝒜 d)),
              ← DirectSum.lof_eq_of R ℕ (fun d ↦ ↥(𝒜 d)) d₁ a₁,
              ← DirectSum.lof_eq_of R ℕ (fun d ↦ ↥(𝒜 d)) d₂ a₂,
              DirectSum.toModule_lof, DirectSum.toModule_lof, DirectSum.toModule_lof]
            refine DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun m ↦ ?_
            simp only [gradedStepEnd, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.toModule_lof,
              LinearMap.comp_apply, mul_apply_eq_comp]
            have hstep : ∀ (k : ℤ) (_ : j - ((d₁ + d₂ : ℕ) : ℤ) = k)
                (u : ZAlgebra.gradedPiece 𝒜 k (j - (d₂ : ℕ))) (_ : (u : S) = a₁.1)
                (v : ZAlgebra.gradedPiece 𝒜 (j - (d₂ : ℕ)) j) (_ : (v : S) = a₂.1)
                (w : ZAlgebra.gradedPiece 𝒜 (j - ((d₁ + d₂ : ℕ) : ℤ)) j)
                (_ : (w : S) = a₁.1 * a₂.1),
                DirectSum.lof R ℤ Mz (j - ((d₁ + d₂ : ℕ) : ℤ)) (N.smul w m) =
                  DirectSum.lof R ℤ Mz k (N.smul u (N.smul v m)) := by
              rintro _ rfl u hu v hv w hw
              rw [show w = (ZAlgebra.ofGraded 𝒜).mul u v from Subtype.ext (by simp [hw, hu, hv]),
                N.mul_smul]
            exact hstep (j - (d₂ : ℕ) - (d₁ : ℕ)) (by push_cast; ring) _ rfl _ rfl _ rfl
          | add _ _ hy₁ hy₂ => simp [mul_add, map_add, hy₁, hy₂]
        | add _ _ hx₁ hx₂ => simp [add_mul, map_add, hx₁, hx₂]))
    (DirectSum.decomposeAlgEquiv 𝒜).toAlgHom

/-- `S`-module structure on `⨁ i : ℤ, Mz i` induced by a `ZAlgebraModule` over `ofGraded 𝒜`. -/
@[instance_reducible] def toGradedModule {Mz : ℤ → Type*} [∀ i, AddCommMonoid (Mz i)]
    [∀ i, Module R (Mz i)] (N : ZAlgebraModule R (ZAlgebra.ofGraded 𝒜) Mz) :
    Module S (⨁ i : ℤ, Mz i) := Module.compHom (⨁ i : ℤ, Mz i) (toGradedAlgHom 𝒜 N).toRingHom
end GradedReconstruction
end ZAlgebraModule
end ModuleAPI
end ZAlgebraModules

section GradedFiniteGeneration
namespace GradedModule
variable {S σ M τ : Type*} [Semiring S] [AddCommMonoid M] [Module S M]
variable [SetLike σ S] [AddSubmonoidClass σ S] (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable [SetLike τ M] [AddSubmonoidClass τ M] (ℳ : ℕ → τ) [SetLike.GradedSMul 𝒜 ℳ]

/-- `ℳ k` viewed as a submodule over `SetLike.GradeZero.subsemiring 𝒜`. -/
def gradeZeroSubmodule (k : ℕ) : Submodule (SetLike.GradeZero.subsemiring 𝒜) M :=
  { carrier := (ℳ k : Set M), add_mem' := add_mem, zero_mem' := zero_mem (ℳ k),
    smul_mem' := fun c _ hm ↦ Nat.zero_add k ▸ SetLike.GradedSMul.smul_mem c.2 hm }

@[simp] theorem mem_gradeZeroSubmodule_iff (k : ℕ) (m : M) :
    m ∈ gradeZeroSubmodule 𝒜 ℳ k ↔ m ∈ ℳ k := Iff.rfl

variable [DirectSum.Decomposition ℳ]

/-- **Finite generation criterion for $\mathbb{N}$-graded modules**: if `ℳ k` is finitely generated
over `𝒜 0` for `k ≤ N`, and for `k ≥ N` every element of `ℳ (k + 1)` is a finite sum of `a • m`
with `a ∈ 𝒜 1` and `m ∈ ℳ k`, then `M` is finitely generated over `S`. -/
theorem moduleFinite_of_fg_step (N : ℕ) (h_fg : ∀ k ≤ N, (gradeZeroSubmodule 𝒜 ℳ k).FG)
    (h_step : ∀ k ≥ N, ∀ y ∈ ℳ (k + 1),
      y ∈ AddSubmonoid.closure {x : M | ∃ a ∈ 𝒜 1, ∃ m ∈ ℳ k, x = a • m}) : Module.Finite S M := by
  classical
  choose s hs using fun k (hk : k ≤ N) ↦ Submodule.fg_def.mp (h_fg k hk)
  let F : Set M := ⋃ k : {k : ℕ // k ≤ N}, s k.1 k.2
  let P : Submodule S M := Submodule.span S F
  have span_zero_le {k} (hk : k ≤ N) {m : M} (hm : m ∈ ℳ k) : m ∈ P := by
    have hm_span : m ∈ Submodule.span (SetLike.GradeZero.subsemiring 𝒜) (s k hk) := by
      rw [(hs k hk).2]; exact hm
    have hsub : s k hk ⊆ F := Set.subset_iUnion (fun x : {x : ℕ // x ≤ N} ↦ s x.1 x.2) ⟨k, hk⟩
    suffices ∀ x ∈ Submodule.span (SetLike.GradeZero.subsemiring 𝒜) (s k hk), x ∈ P from
      this m hm_span
    intro x hx; induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (hsub hx)
    | zero => exact P.zero_mem
    | add _ _ _ _ hx hy => exact P.add_mem hx hy
    | smul c _ _ hx => exact P.smul_mem (c : S) hx
  have hle (k : ℕ) : (ℳ k : Set M) ⊆ P := by
    by_cases hk : k ≤ N
    · exact fun _ hm ↦ span_zero_le hk hm
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hk); clear hk
      induction t with
      | zero => exact fun _ hm ↦ span_zero_le (by omega) hm
      | succ t ih =>
        intro y hy
        suffices ∀ z ∈ AddSubmonoid.closure {x : M | ∃ a ∈ 𝒜 1, ∃ m ∈ ℳ (N + t), x = a • m},
            z ∈ P from this y (h_step (N + t) (by omega) y hy)
        intro z hz; induction hz using AddSubmonoid.closure_induction with
        | mem _ hx => rcases hx with ⟨a, _, m, hm, rfl⟩; exact P.smul_mem a (ih hm)
        | zero => exact P.zero_mem
        | add _ _ _ _ hx₁ hx₂ => exact P.add_mem hx₁ hx₂
  exact ⟨Submodule.fg_def.mpr ⟨F, Set.finite_iUnion fun k ↦ (hs k.1 k.2).1,
    eq_top_iff.mpr fun x _ ↦ by
      rw [← DirectSum.sum_support_decompose ℳ x]
      exact P.sum_mem fun k _ ↦ hle k (DirectSum.decompose ℳ x k).2⟩⟩

/-- **Cyclic finite-generation corollary**: if `ℳ k` is finitely generated over `𝒜 0` for `k < N`,
and for every `k ≥ N` there exists `e k ∈ ℳ k` generating `ℳ k` cyclically over `𝒜 0` with
`e (k + 1) ∈ 𝒜 1 • e k`, then `M` is finitely generated over `S`. -/
theorem moduleFinite_of_fg_cyclic (N : ℕ) (h_fg : ∀ k < N, (gradeZeroSubmodule 𝒜 ℳ k).FG)
    (e : ℕ → M) (he_mem : ∀ k ≥ N, e k ∈ ℳ k) (he_cyc : ∀ k ≥ N, ∀ m ∈ ℳ k, ∃ c ∈ 𝒜 0, m = c • e k)
    (he_step : ∀ k ≥ N, ∃ a ∈ 𝒜 1, e (k + 1) = a • e k) : Module.Finite S M := by
  refine moduleFinite_of_fg_step 𝒜 ℳ N (fun k hk ↦ ?_) (fun k hk y hy ↦ ?_)
  · rcases lt_or_eq_of_le hk with hlt | rfl
    · exact h_fg k hlt
    · refine ⟨{e k}, Submodule.ext fun m ↦ ?_⟩
      simp only [Finset.coe_singleton, Submodule.mem_span_singleton]
      exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ Submodule.smul_mem (gradeZeroSubmodule 𝒜 ℳ k) c (he_mem k le_rfl),
        fun hm ↦ let ⟨c, hc, hce⟩ := he_cyc k le_rfl m hm; ⟨⟨c, hc⟩, hce.symm⟩⟩
  · obtain ⟨c, hc, rfl⟩ := he_cyc (k + 1) (by omega) y hy
    obtain ⟨a, ha, heq⟩ := he_step k hk
    exact AddSubmonoid.subset_closure
      ⟨c * a, Nat.zero_add 1 ▸ SetLike.GradedMul.mul_mem hc ha, e k, he_mem k hk,
        by rw [heq, mul_smul]⟩
end GradedModule
end GradedFiniteGeneration

section Witnesses
namespace ZAlgebra
open Polynomial

/-- Standard $\mathbb{N}$-grading on `R[X]` placing `r * X ^ n` in degree `n`. -/
noncomputable def polynomialNatGrade (R : Type*) [CommSemiring R] (n : ℕ) : Submodule R R[X] :=
  AddMonoidAlgebra.grade R n

theorem mem_polynomialNatGrade_iff {R : Type*} [CommSemiring R] (n : ℕ) (p : R[X]) :
    p ∈ polynomialNatGrade R n ↔ ∀ m ∈ p.support, m = n := by
  rw [polynomialNatGrade, AddMonoidAlgebra.mem_grade_iff, Polynomial.support,
    Finset.subset_singleton_iff']

theorem X_pow_mem_polynomialNatGrade (R : Type*) [CommSemiring R] (n : ℕ) :
    (X ^ n : R[X]) ∈ polynomialNatGrade R n := by
  rw [mem_polynomialNatGrade_iff]; intro m hm
  rw [mem_support_iff, coeff_X_pow] at hm; by_contra hne; simp [hne] at hm

noncomputable instance instGradedMonoidPolynomialNatGrade (R : Type*) [CommSemiring R] :
    SetLike.GradedMonoid (polynomialNatGrade R) where
  one_mem := by rw [← pow_zero (X : R[X])]; exact X_pow_mem_polynomialNatGrade R 0
  mul_mem _ _ _ _ ha hb := by
    rw [polynomialNatGrade] at ha hb ⊢
    exact SetLike.mul_mem_graded ha hb

/-- Concrete `[Nontrivial]` witness: `ofGraded` of `ℚ[X]` is upper triangular and nontrivial at
`(0, 1)` and `(0, 2)`. -/
private theorem ofGraded_polynomialRat_witness :
    (ofGraded (polynomialNatGrade ℚ)).IsUpperTriangular ∧
      Nontrivial (gradedPiece (polynomialNatGrade ℚ) 0 1) ∧
      Nontrivial (gradedPiece (polynomialNatGrade ℚ) 0 2) :=
  ⟨ofGraded_isUpperTriangular _,
    ⟨⟨⟨X, (mem_gradedPiece_iff _).mpr (Or.inl ⟨by omega, by
        simpa using X_pow_mem_polynomialNatGrade ℚ 1⟩)⟩,
      0, fun h ↦ Polynomial.X_ne_zero (congrArg Subtype.val h)⟩⟩,
    ⟨⟨⟨X ^ 2, (mem_gradedPiece_iff _).mpr (Or.inl ⟨by omega, by
        simpa using X_pow_mem_polynomialNatGrade ℚ 2⟩)⟩,
      0, fun h ↦ pow_ne_zero 2 Polynomial.X_ne_zero (congrArg Subtype.val h)⟩⟩⟩

/-- Submodule family in `ℚ × ℚ`: `ℚ · (1, 1)` at `(0, 0)`, `⊤` at `(i, i)` (`i ≠ 0`), `⊥` else. -/
def diagVarySubmodule (i j : ℤ) : Submodule ℚ (ℚ × ℚ) :=
  if i = j then (if i = 0 then Submodule.span ℚ {((1 : ℚ), (1 : ℚ))} else ⊤) else ⊥

@[simp] theorem mem_diagVarySubmodule_iff {i j : ℤ} {x : ℚ × ℚ} :
    x ∈ diagVarySubmodule i j ↔
      (i = j ∧ ((i = 0 ∧ x.1 = x.2) ∨ i ≠ 0)) ∨ (i ≠ j ∧ x = 0) := by
  by_cases hij : i = j
  · subst hij; by_cases hi0 : i = 0
    · subst hi0; simp only [diagVarySubmodule, ite_true, Submodule.mem_span_singleton, Prod.smul_mk,
        smul_eq_mul, _root_.mul_one, Prod.ext_iff, true_and, ne_eq, not_true_eq_false, or_false,
        false_and]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ h1.symm.trans h2, fun h ↦ ⟨x.1, rfl, h⟩⟩
    · simp [diagVarySubmodule, hi0]
  · simp [diagVarySubmodule, hij]

/-- Upper-triangular $\mathbb{Z}$-algebra with `B 0 0 ≃ ℚ` and `B i i ≃ ℚ × ℚ` for `i ≠ 0`. -/
def diagVaryZAlgebra : ZAlgebra ℚ (fun i j ↦ diagVarySubmodule i j) where
  mul := LinearMap.mk₂' ℚ ℚ
    (fun a b ↦ ⟨a.1 * b.1, by
      rcases mem_diagVarySubmodule_iff.mp a.2 with ⟨rfl, ha⟩ | ⟨_, ha0⟩
      · rcases mem_diagVarySubmodule_iff.mp b.2 with ⟨rfl, hb⟩ | ⟨_, hb0⟩
        · refine mem_diagVarySubmodule_iff.mpr (Or.inl ⟨rfl, ?_⟩)
          rcases ha with ⟨rfl, ha'⟩ | hi0
          · rcases hb with ⟨_, hb'⟩ | h0
            · exact Or.inl ⟨rfl, by simp [ha', hb']⟩
            · exact absurd rfl h0
          · exact Or.inr hi0
        · simp [hb0]
      · simp [ha0]⟩)
    (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _)) (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _)) (fun _ _ _ ↦ Subtype.ext (mul_smul_comm _ _ _))
  one i :=
    ⟨(1, 1), mem_diagVarySubmodule_iff.mpr (Or.inl ⟨rfl, by by_cases hi : i = 0 <;> simp [hi]⟩)⟩
  mul_assoc _ _ _ := Subtype.ext (_root_.mul_assoc _ _ _)
  one_mul _ := Subtype.ext (_root_.one_mul _)
  mul_one _ := Subtype.ext (_root_.mul_one _)

theorem diagVaryZAlgebra_isUpperTriangular : diagVaryZAlgebra.IsUpperTriangular := by
  intro i j hij; refine ⟨fun x y ↦ Subtype.ext ?_⟩; have hne : i ≠ j := ne_of_gt hij
  exact (by simpa [hne] using mem_diagVarySubmodule_iff.mp x.2 : x.1 = 0).trans
    (by simpa [hne] using mem_diagVarySubmodule_iff.mp y.2 : y.1 = 0).symm

/-- `diagVaryZAlgebra` is not shift-periodic: for every `n ≠ 0`, `diagVaryZAlgebra.shift n` is not
equivalent to `diagVaryZAlgebra`. -/
theorem not_isShiftPeriodic_diagVary :
    ¬ diagVaryZAlgebra.IsShiftPeriodic ∧
      ∀ n : ℤ, n ≠ 0 → IsEmpty (ZAlgebraEquiv (diagVaryZAlgebra.shift n) diagVaryZAlgebra) := by
  have hne : ∀ n : ℤ, n ≠ 0 →
      IsEmpty (ZAlgebraEquiv (diagVaryZAlgebra.shift n) diagVaryZAlgebra) := fun n hn ↦ ⟨fun e ↦ by
    let φ := e.diagAlgEquiv (-n)
    let x : diagVaryZAlgebra.Diag (-n) :=
      ⟨⟨(1, 0), mem_diagVarySubmodule_iff.mpr (Or.inl ⟨rfl, Or.inr (neg_ne_zero.mpr hn)⟩)⟩⟩
    let y : diagVaryZAlgebra.Diag (-n) :=
      ⟨⟨(0, 1), mem_diagVarySubmodule_iff.mpr (Or.inl ⟨rfl, Or.inr (neg_ne_zero.mpr hn)⟩)⟩⟩
    have hxy : x * y = 0 :=
      ZAlgebra.Diag.ext (Subtype.ext (by change ((1, 0) : ℚ × ℚ) * (0, 1) = (0, 0); simp))
    have hpxy : φ.symm x * φ.symm y = 0 := by rw [← map_mul, hxy, map_zero]
    have hdom (u v : (diagVaryZAlgebra.shift n).Diag (-n)) (huv : u * v = 0) : u = 0 ∨ v = 0 := by
      have hu := mem_diagVarySubmodule_iff.mp u.val.2
      have hv := mem_diagVarySubmodule_iff.mp v.val.2
      simp only [neg_add_cancel, true_and, ne_eq, not_true_eq_false, or_false, false_and] at hu hv
      rcases mul_eq_zero.mp (congrArg (fun z ↦ (z.val : ℚ × ℚ).1) huv) with hu1 | hv1
      · left; exact ZAlgebra.Diag.ext (Subtype.ext (Prod.ext hu1 (hu.symm.trans hu1)))
      · right; exact ZAlgebra.Diag.ext (Subtype.ext (Prod.ext hv1 (hv.symm.trans hv1)))
    rcases hdom (φ.symm x) (φ.symm y) hpxy with hx0 | hy0
    · have := congrArg (fun z ↦ (φ z).val.1) hx0; simp [x] at this
    · have := congrArg (fun z ↦ (φ z).val.1) hy0; simp [y] at this⟩
  exact ⟨fun h ↦ (hne 1 one_ne_zero).elim (h 1).some, hne⟩
end ZAlgebra
end Witnesses

end PaperLib
