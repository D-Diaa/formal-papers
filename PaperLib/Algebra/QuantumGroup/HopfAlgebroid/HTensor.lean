/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.HopfAlgebroid.ShiftAlgebra
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The Matrix Tensor Product $\mathcal{A} \widetilde{\otimes} \mathcal{B}$ of $\mathcal{H}$-Algebras

This module constructs the Etingof–Varchenko matrix tensor product
$\mathcal{A} \widetilde{\otimes} \mathcal{B}$ of two $\mathcal{H}$-algebras $\mathcal{A}$ and
$\mathcal{B}$, with graded components
$(\mathcal{A} \widetilde{\otimes} \mathcal{B})_{\alpha, \beta} =
\bigoplus_{\gamma \in W} \mathcal{A}_{\alpha, \gamma} \otimes_M \mathcal{B}_{\gamma, \beta}$
modulo the balancing relation $(\mu_r^{\mathcal{A}}(f) a) \widetilde{\otimes} b =
a \widetilde{\otimes} (\mu_l^{\mathcal{B}}(f) b)$, together with its associative $R$-algebra
structure, $\mathcal{H}$-algebra structure over a base field $M$, and functoriality
$\varphi \widetilde{\otimes} \psi$.

## Main declarations

* `HopfAlgebroid.GradeR`, `HopfAlgebroid.GradeL`: graded components $\mathcal{A}_{\alpha, \gamma}$
  and $\mathcal{B}_{\gamma, \beta}$ equipped with their right/left $M$-module structures.
* `HopfAlgebroid.HTensor`: the matrix tensor product $\mathcal{A} \widetilde{\otimes} \mathcal{B}$.
* `HopfAlgebroid.HTensor.tmul`, `HopfAlgebroid.HTensor.tmul_μR_eq_μL`,
  `HopfAlgebroid.HTensor.induction_on`, `HopfAlgebroid.HTensor.induction_on_grade`,
  `HopfAlgebroid.HTensor.liftLinear`: elementary tensors, balancing law, induction principles,
  and universal $R$-linear lift.
* `HopfAlgebroid.HTensor.instHAlgebra`: the canonical $\mathcal{H}$-algebra structure on
  $\mathcal{A} \widetilde{\otimes} \mathcal{B}$ over a base field $M$.
* `HopfAlgebroid.HTensor.map`, `HopfAlgebroid.HTensor.map_id`, `HopfAlgebroid.HTensor.map_comp`:
  functoriality of the matrix tensor product.
-/

@[expose] public section

open scoped DirectSum TensorProduct

namespace HopfAlgebroid

/-! ### Graded $M$-Module Factors -/

/-- Wrapper for the graded component `A_{α, γ}` equipped with the `M`-module structure
`f • a = μ_r^A(f) * a` used on the left factor of the matrix tensor product. -/
@[ext]
structure GradeR (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W]
    (M : Type*) [CommRing M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M))
    (A : Type*) [Ring A] [Algebra R A] [HAlgebra R W M T A] (α γ : W) where
  /-- The underlying element of `A`. -/
  val : A
  /-- Membership in `A_{α, γ}`. -/
  property : val ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ

/-- Wrapper for the graded component `B_{γ, β}` equipped with the `M`-module structure
`f • b = μ_l^B(f) * b` used on the right factor of the matrix tensor product. -/
@[ext]
structure GradeL (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W]
    (M : Type*) [CommRing M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M))
    (B : Type*) [Ring B] [Algebra R B] [HAlgebra R W M T B] (γ β : W) where
  /-- The underlying element of `B`. -/
  val : B
  /-- Membership in `B_{γ, β}`. -/
  property : val ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ β

section GradeMod

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
  {M : Type*} [CommRing M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}
  {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]
  {B : Type*} [Ring B] [Algebra R B] [HAlgebra R W M T B]

instance (α γ : W) : Zero (GradeR R W M T A α γ) := ⟨⟨0, zero_mem _⟩⟩

instance (α γ : W) : Add (GradeR R W M T A α γ) :=
  ⟨fun x y ↦ ⟨x.val + y.val, add_mem x.property y.property⟩⟩

instance (α γ : W) : Neg (GradeR R W M T A α γ) := ⟨fun x ↦ ⟨-x.val, neg_mem x.property⟩⟩

instance (α γ : W) : Sub (GradeR R W M T A α γ) :=
  ⟨fun x y ↦ ⟨x.val - y.val, sub_mem x.property y.property⟩⟩

instance (α γ : W) : SMul ℕ (GradeR R W M T A α γ) :=
  ⟨fun n x ↦ ⟨n • x.val, nsmul_mem x.property n⟩⟩

instance (α γ : W) : SMul ℤ (GradeR R W M T A α γ) :=
  ⟨fun n x ↦ ⟨n • x.val, zsmul_mem x.property n⟩⟩

instance (α γ : W) : SMul R (GradeR R W M T A α γ) :=
  ⟨fun r x ↦ ⟨r • x.val, Submodule.smul_mem _ r x.property⟩⟩

instance (α γ : W) : SMul M (GradeR R W M T A α γ) :=
  ⟨fun f x ↦ ⟨HAlgebra.μR (R := R) (W := W) (M := M) (T := T) f * x.val,
    HAlgebra.μR_mul_mem x.property f⟩⟩

@[simp] theorem GradeR.val_zero (α γ : W) : (0 : GradeR R W M T A α γ).val = 0 := rfl

@[simp] theorem GradeR.val_add {α γ : W} (x y : GradeR R W M T A α γ) :
    (x + y).val = x.val + y.val := rfl

@[simp] theorem GradeR.val_neg {α γ : W} (x : GradeR R W M T A α γ) :
    (-x).val = -x.val := rfl

@[simp] theorem GradeR.val_sub {α γ : W} (x y : GradeR R W M T A α γ) :
    (x - y).val = x.val - y.val := rfl

@[simp] theorem GradeR.val_smul {α γ : W} (r : R) (x : GradeR R W M T A α γ) :
    (r • x).val = r • x.val := rfl

@[simp] theorem GradeR.val_smul_M {α γ : W} (f : M) (x : GradeR R W M T A α γ) :
    (f • x).val = HAlgebra.μR (R := R) (W := W) (M := M) (T := T) f * x.val := rfl

instance (α γ : W) : AddCommGroup (GradeR R W M T A α γ) where
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg _ _
  nsmul n x := n • x
  nsmul_zero x := by ext; exact zero_nsmul _
  nsmul_succ n x := by ext; exact succ_nsmul _ _
  zsmul n x := n • x
  zsmul_zero' x := by ext; exact zero_zsmul _
  zsmul_succ' n x := by
    ext
    change ((n.succ : ℕ) : ℤ) • x.val = ((n : ℕ) : ℤ) • x.val + x.val
    push_cast; rw [add_smul, one_smul]
  zsmul_neg' n x := by
    ext; change Int.negSucc n • x.val = -(((n.succ : ℕ) : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_smul]; rfl
  neg_add_cancel x := by ext; exact neg_add_cancel _
  add_comm x y := by ext; exact add_comm _ _

instance (α γ : W) : Module R (GradeR R W M T A α γ) where
  one_smul x := by ext; exact one_smul R _
  mul_smul r s x := by ext; exact mul_smul r s _
  smul_zero r := by ext; exact smul_zero r
  smul_add r x y := by ext; exact smul_add r _ _
  add_smul r s x := by ext; exact add_smul r s _
  zero_smul x := by ext; exact zero_smul R _

instance (α γ : W) : Module M (GradeR R W M T A α γ) where
  one_smul x := by ext; simp
  mul_smul f g x := by ext; simp [mul_assoc]
  smul_zero f := by ext; simp
  smul_add f x y := by ext; simp [mul_add]
  add_smul f g x := by ext; simp [add_mul]
  zero_smul x := by ext; simp

instance (α γ : W) : SMulCommClass M R (GradeR R W M T A α γ) where
  smul_comm f r x := by ext; exact mul_smul_comm r _ _

instance (α γ : W) : IsScalarTower R M (GradeR R W M T A α γ) where
  smul_assoc r f x := by
    ext
    change HAlgebra.μR (R := R) (W := W) (M := M) (T := T) (r • f) * x.val =
      r • (HAlgebra.μR (R := R) (W := W) (M := M) (T := T) f * x.val)
    rw [map_smul, smul_mul_assoc]

instance (γ β : W) : Zero (GradeL R W M T B γ β) := ⟨⟨0, zero_mem _⟩⟩

instance (γ β : W) : Add (GradeL R W M T B γ β) :=
  ⟨fun x y ↦ ⟨x.val + y.val, add_mem x.property y.property⟩⟩

instance (γ β : W) : Neg (GradeL R W M T B γ β) := ⟨fun x ↦ ⟨-x.val, neg_mem x.property⟩⟩

instance (γ β : W) : Sub (GradeL R W M T B γ β) :=
  ⟨fun x y ↦ ⟨x.val - y.val, sub_mem x.property y.property⟩⟩

instance (γ β : W) : SMul ℕ (GradeL R W M T B γ β) :=
  ⟨fun n x ↦ ⟨n • x.val, nsmul_mem x.property n⟩⟩

instance (γ β : W) : SMul ℤ (GradeL R W M T B γ β) :=
  ⟨fun n x ↦ ⟨n • x.val, zsmul_mem x.property n⟩⟩

instance (γ β : W) : SMul R (GradeL R W M T B γ β) :=
  ⟨fun r x ↦ ⟨r • x.val, Submodule.smul_mem _ r x.property⟩⟩

instance (γ β : W) : SMul M (GradeL R W M T B γ β) :=
  ⟨fun f x ↦ ⟨HAlgebra.μL (R := R) (W := W) (M := M) (T := T) f * x.val,
    HAlgebra.μL_mul_mem x.property f⟩⟩

@[simp] theorem GradeL.val_zero (γ β : W) : (0 : GradeL R W M T B γ β).val = 0 := rfl

@[simp] theorem GradeL.val_add {γ β : W} (x y : GradeL R W M T B γ β) :
    (x + y).val = x.val + y.val := rfl

@[simp] theorem GradeL.val_neg {γ β : W} (x : GradeL R W M T B γ β) :
    (-x).val = -x.val := rfl

@[simp] theorem GradeL.val_sub {γ β : W} (x y : GradeL R W M T B γ β) :
    (x - y).val = x.val - y.val := rfl

@[simp] theorem GradeL.val_smul {γ β : W} (r : R) (x : GradeL R W M T B γ β) :
    (r • x).val = r • x.val := rfl

@[simp] theorem GradeL.val_smul_M {γ β : W} (f : M) (x : GradeL R W M T B γ β) :
    (f • x).val = HAlgebra.μL (R := R) (W := W) (M := M) (T := T) f * x.val := rfl

instance (γ β : W) : AddCommGroup (GradeL R W M T B γ β) where
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg _ _
  nsmul n x := n • x
  nsmul_zero x := by ext; exact zero_nsmul _
  nsmul_succ n x := by ext; exact succ_nsmul _ _
  zsmul n x := n • x
  zsmul_zero' x := by ext; exact zero_zsmul _
  zsmul_succ' n x := by
    ext
    change ((n.succ : ℕ) : ℤ) • x.val = ((n : ℕ) : ℤ) • x.val + x.val
    push_cast; rw [add_smul, one_smul]
  zsmul_neg' n x := by
    ext; change Int.negSucc n • x.val = -(((n.succ : ℕ) : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_smul]; rfl
  neg_add_cancel x := by ext; exact neg_add_cancel _
  add_comm x y := by ext; exact add_comm _ _

instance (γ β : W) : Module R (GradeL R W M T B γ β) where
  one_smul x := by ext; exact one_smul R _
  mul_smul r s x := by ext; exact mul_smul r s _
  smul_zero r := by ext; exact smul_zero r
  smul_add r x y := by ext; exact smul_add r _ _
  add_smul r s x := by ext; exact add_smul r s _
  zero_smul x := by ext; exact zero_smul R _

instance (γ β : W) : Module M (GradeL R W M T B γ β) where
  one_smul x := by ext; simp
  mul_smul f g x := by ext; simp [mul_assoc]
  smul_zero f := by ext; simp
  smul_add f x y := by ext; simp [mul_add]
  add_smul f g x := by ext; simp [add_mul]
  zero_smul x := by ext; simp

instance (γ β : W) : SMulCommClass M R (GradeL R W M T B γ β) where
  smul_comm f r x := by ext; exact mul_smul_comm r _ _

instance (γ β : W) : IsScalarTower R M (GradeL R W M T B γ β) where
  smul_assoc r f x := by
    ext
    change HAlgebra.μL (R := R) (W := W) (M := M) (T := T) (r • f) * x.val =
      r • (HAlgebra.μL (R := R) (W := W) (M := M) (T := T) f * x.val)
    rw [map_smul, smul_mul_assoc]

end GradeMod

section Balanced

variable {R M P Q N : Type*} [CommRing R] [CommRing M]
  [AddCommGroup P] [Module R P] [Module M P] [SMulCommClass M R P]
  [AddCommGroup Q] [Module R Q] [Module M Q]
  [AddCommGroup N] [Module R N]

/-- Lift an `M`-balanced `R`-bilinear map out of `P ⊗[M] Q` to an `R`-linear map. -/
noncomputable def liftBalanced (φ : P →ₗ[R] Q →ₗ[R] N)
    (hbal : ∀ (f : M) (p : P) (q : Q), φ (f • p) q = φ p (f • q)) :
    (P ⊗[M] Q) →ₗ[R] N :=
  let f0 : P ⊗[M] Q →+ N :=
    TensorProduct.liftAddHom (LinearMap.toAddMonoidHom'.comp φ.toAddMonoidHom)
      (fun r p q ↦ hbal r p q)
  { toFun := f0
    map_add' := f0.map_add
    map_smul' := fun r x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul p q =>
        change (φ (r • p)) q = r • (φ p) q
        rw [map_smul, LinearMap.smul_apply]
      | add x y hx hy =>
        change f0 (r • (x + y)) = (RingHom.id R) r • f0 (x + y)
        simp only [RingHom.id_apply] at hx hy ⊢
        rw [smul_add, map_add, map_add, smul_add, hx, hy] }

@[simp, grind =]
theorem liftBalanced_tmul (φ : P →ₗ[R] Q →ₗ[R] N)
    (hbal : ∀ (f : M) (p : P) (q : Q), φ (f • p) q = φ p (f • q)) (p : P) (q : Q) :
    liftBalanced φ hbal (p ⊗ₜ[M] q) = φ p q := rfl

end Balanced

/-! ### Matrix Tensor Product $\mathcal{A} \widetilde{\otimes} \mathcal{B}$ -/

/-- The matrix tensor product `A ⊗̃ B` of two `H`-algebras, with
`(A ⊗̃ B)_{α, β} = ⨁_γ (A_{α, γ} ⊗_M B_{γ, β})` modulo the balancing relation
`(μ_r^A(f) a) ⊗ b = a ⊗ (μ_l^B(f) b)`. -/
@[ext]
structure HTensor (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W]
    (M : Type*) [CommRing M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M))
    (A : Type*) [Ring A] [Algebra R A] [HAlgebra R W M T A]
    (B : Type*) [Ring B] [Algebra R B] [HAlgebra R W M T B] where
  /-- The underlying direct sum over `(α, γ, β) : W × W × W`. -/
  toDirectSum : ⨁ t : W × W × W,
    GradeR R W M T A t.1 t.2.1 ⊗[M] GradeL R W M T B t.2.1 t.2.2

namespace HTensor

section RingStructure

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
  {M : Type*} [CommRing M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}
  {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]
  {B : Type*} [Ring B] [Algebra R B] [HAlgebra R W M T B]

instance : Zero (HTensor R W M T A B) := ⟨⟨0⟩⟩

noncomputable instance : Add (HTensor R W M T A B) :=
  ⟨fun x y ↦ ⟨x.toDirectSum + y.toDirectSum⟩⟩

noncomputable instance : Neg (HTensor R W M T A B) := ⟨fun x ↦ ⟨-x.toDirectSum⟩⟩

noncomputable instance : Sub (HTensor R W M T A B) :=
  ⟨fun x y ↦ ⟨x.toDirectSum - y.toDirectSum⟩⟩

noncomputable instance : SMul ℕ (HTensor R W M T A B) := ⟨fun n x ↦ ⟨n • x.toDirectSum⟩⟩

noncomputable instance : SMul ℤ (HTensor R W M T A B) := ⟨fun n x ↦ ⟨n • x.toDirectSum⟩⟩

noncomputable instance : SMul R (HTensor R W M T A B) := ⟨fun r x ↦ ⟨r • x.toDirectSum⟩⟩

@[simp, grind =] theorem toDirectSum_zero : (0 : HTensor R W M T A B).toDirectSum = 0 := rfl

@[simp, grind =] theorem toDirectSum_add (x y : HTensor R W M T A B) :
    (x + y).toDirectSum = x.toDirectSum + y.toDirectSum := rfl

@[simp, grind =] theorem toDirectSum_neg (x : HTensor R W M T A B) :
    (-x).toDirectSum = -x.toDirectSum := rfl

@[simp, grind =] theorem toDirectSum_sub (x y : HTensor R W M T A B) :
    (x - y).toDirectSum = x.toDirectSum - y.toDirectSum := rfl

@[simp, grind =] theorem toDirectSum_smul (r : R) (x : HTensor R W M T A B) :
    (r • x).toDirectSum = r • x.toDirectSum := rfl

noncomputable instance : AddCommGroup (HTensor R W M T A B) where
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg _ _
  nsmul n x := n • x
  nsmul_zero x := by ext; exact zero_nsmul _
  nsmul_succ n x := by ext; exact succ_nsmul _ _
  zsmul n x := n • x
  zsmul_zero' x := by ext; exact zero_zsmul _
  zsmul_succ' n x := by
    ext t
    change ((n.succ : ℕ) : ℤ) • x.toDirectSum t =
      ((n : ℕ) : ℤ) • x.toDirectSum t + x.toDirectSum t
    push_cast; rw [add_smul, one_smul]
  zsmul_neg' n x := by
    ext t
    change Int.negSucc n • x.toDirectSum t = -(((n.succ : ℕ) : ℤ) • x.toDirectSum t)
    rw [Int.negSucc_eq, neg_smul]; rfl
  neg_add_cancel x := by ext; exact neg_add_cancel _
  add_comm x y := by ext; exact add_comm _ _

noncomputable instance : Module R (HTensor R W M T A B) where
  one_smul x := by ext; exact one_smul R _
  mul_smul r s x := by ext; exact mul_smul r s _
  smul_zero r := by ext t; simp
  smul_add r x y := by
    ext t; change (r • (x.toDirectSum + y.toDirectSum)) t = _; simp [smul_add]
  add_smul r s x := by
    ext t; change ((r + s) • x.toDirectSum) t = _; simp [add_smul]
  zero_smul x := by
    ext t; change ((0 : R) • x.toDirectSum) t = 0; simp

/-- The elementary matrix tensor `a ⊗̃ b` for `a ∈ A_{α, γ}` and `b ∈ B_{γ, β}`. -/
noncomputable def tmul {α γ β : W} {a : A} {b : B}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
    (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ β) :
    HTensor R W M T A B :=
  ⟨DirectSum.lof R (W × W × W)
    (fun t : W × W × W ↦ GradeR R W M T A t.1 t.2.1 ⊗[M] GradeL R W M T B t.2.1 t.2.2)
    (α, γ, β) (⟨a, ha⟩ ⊗ₜ[M] ⟨b, hb⟩)⟩

theorem tmul_def {α γ β : W} {a : A} {b : B}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
    (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ β) :
    (tmul ha hb).toDirectSum =
      DirectSum.lof R (W × W × W)
        (fun t : W × W × W ↦ GradeR R W M T A t.1 t.2.1 ⊗[M] GradeL R W M T B t.2.1 t.2.2)
        (α, γ, β) (⟨a, ha⟩ ⊗ₜ[M] ⟨b, hb⟩) := rfl

@[simp, grind =]
theorem tmul_zero_left {α γ β : W} {b : B}
    (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ β) :
    tmul (A := A) (zero_mem (HAlgebra.grade (R := R) (W := W) (M := M) (T := T) (A := A) α γ)) hb =
      0 := by
  apply HTensor.ext
  change DirectSum.lof R (W × W × W)
      (fun t : W × W × W ↦ GradeR R W M T A t.1 t.2.1 ⊗[M] GradeL R W M T B t.2.1 t.2.2)
      (α, γ, β) ((0 : GradeR R W M T A α γ) ⊗ₜ[M] (⟨b, hb⟩ : GradeL R W M T B γ β)) = 0
  rw [TensorProduct.zero_tmul, map_zero]

@[simp, grind =]
theorem tmul_zero_right {α γ β : W} {a : A}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ) :
    tmul (B := B) ha (zero_mem (HAlgebra.grade (R := R) (W := W) (M := M) (T := T) (A := B) γ β)) =
      0 := by
  apply HTensor.ext
  change DirectSum.lof R (W × W × W)
      (fun t : W × W × W ↦ GradeR R W M T A t.1 t.2.1 ⊗[M] GradeL R W M T B t.2.1 t.2.2)
      (α, γ, β) ((⟨a, ha⟩ : GradeR R W M T A α γ) ⊗ₜ[M] (0 : GradeL R W M T B γ β)) = 0
  rw [TensorProduct.tmul_zero, map_zero]

theorem tmul_add_left {α γ β : W} {a₁ a₂ : A} {b : B}
    (ha₁ : a₁ ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
    (ha₂ : a₂ ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
    (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ β) :
    tmul (add_mem ha₁ ha₂) hb = tmul ha₁ hb + tmul ha₂ hb := by
  apply HTensor.ext
  change DirectSum.lof R (W × W × W)
    (fun t : W × W × W ↦ GradeR R W M T A t.1 t.2.1 ⊗[M] GradeL R W M T B t.2.1 t.2.2)
    (α, γ, β)
    (((⟨a₁, ha₁⟩ : GradeR R W M T A α γ) + ⟨a₂, ha₂⟩) ⊗ₜ[M] (⟨b, hb⟩ : GradeL R W M T B γ β)) = _
  rw [TensorProduct.add_tmul, map_add]
  rfl

theorem tmul_add_right {α γ β : W} {a : A} {b₁ b₂ : B}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
    (hb₁ : b₁ ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ β)
    (hb₂ : b₂ ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ β) :
    tmul ha (add_mem hb₁ hb₂) = tmul ha hb₁ + tmul ha hb₂ := by
  apply HTensor.ext
  change DirectSum.lof R (W × W × W)
    (fun t : W × W × W ↦ GradeR R W M T A t.1 t.2.1 ⊗[M] GradeL R W M T B t.2.1 t.2.2)
    (α, γ, β)
    ((⟨a, ha⟩ : GradeR R W M T A α γ) ⊗ₜ[M] ((⟨b₁, hb₁⟩ : GradeL R W M T B γ β) + ⟨b₂, hb₂⟩)) = _
  rw [TensorProduct.tmul_add, map_add]
  rfl

theorem tmul_smul_left {α γ β : W} (r : R) {a : A} {b : B}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
    (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ β) :
    tmul (Submodule.smul_mem _ r ha) hb = r • tmul ha hb := by
  apply HTensor.ext
  change DirectSum.lof R (W × W × W)
    (fun t : W × W × W ↦ GradeR R W M T A t.1 t.2.1 ⊗[M] GradeL R W M T B t.2.1 t.2.2)
    (α, γ, β)
    ((r • (⟨a, ha⟩ : GradeR R W M T A α γ)) ⊗ₜ[M] (⟨b, hb⟩ : GradeL R W M T B γ β)) = _
  rw [← TensorProduct.smul_tmul', map_smul]
  rfl

theorem tmul_smul_right {α γ β : W} (r : R) {a : A} {b : B}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
    (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ β) :
    tmul ha (Submodule.smul_mem _ r hb) = r • tmul ha hb := by
  apply HTensor.ext
  change DirectSum.lof R (W × W × W)
    (fun t : W × W × W ↦ GradeR R W M T A t.1 t.2.1 ⊗[M] GradeL R W M T B t.2.1 t.2.2)
    (α, γ, β)
    ((⟨a, ha⟩ : GradeR R W M T A α γ) ⊗ₜ[M] (r • (⟨b, hb⟩ : GradeL R W M T B γ β))) = _
  have h1 : (⟨a, ha⟩ : GradeR R W M T A α γ) ⊗ₜ[M] (r • (⟨b, hb⟩ : GradeL R W M T B γ β)) =
      (⟨a, ha⟩ : GradeR R W M T A α γ) ⊗ₜ[M] ((algebraMap R M r) • ⟨b, hb⟩) := by
    congr 1; ext; change r • b = HAlgebra.μL (R := R) (W := W) (M := M) T (algebraMap R M r) * b
    rw [AlgHom.commutes, Algebra.smul_def]
  rw [h1, ← TensorProduct.smul_tmul]
  have h2 : ((algebraMap R M r) • (⟨a, ha⟩ : GradeR R W M T A α γ)) =
      r • (⟨a, ha⟩ : GradeR R W M T A α γ) := by
    ext; change HAlgebra.μR (R := R) (W := W) (M := M) T (algebraMap R M r) * a = r • a
    rw [AlgHom.commutes, Algebra.smul_def]
  rw [h2, ← TensorProduct.smul_tmul', map_smul]
  rfl

/-- The Etingof–Varchenko balancing law `(μ_r^A(f) a) ⊗̃ b = a ⊗̃ (μ_l^B(f) b)`. -/
theorem tmul_μR_eq_μL {α γ β : W} {a : A} {b : B}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
    (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ β) (f : M) :
    tmul (HAlgebra.μR_mul_mem ha f) hb = tmul ha (HAlgebra.μL_mul_mem hb f) := by
  apply HTensor.ext
  change DirectSum.lof R (W × W × W)
      (fun t : W × W × W ↦ GradeR R W M T A t.1 t.2.1 ⊗[M] GradeL R W M T B t.2.1 t.2.2)
      (α, γ, β)
      ((f • (⟨a, ha⟩ : GradeR R W M T A α γ)) ⊗ₜ[M] (⟨b, hb⟩ : GradeL R W M T B γ β)) =
    DirectSum.lof R (W × W × W)
      (fun t : W × W × W ↦ GradeR R W M T A t.1 t.2.1 ⊗[M] GradeL R W M T B t.2.1 t.2.2)
      (α, γ, β)
      ((⟨a, ha⟩ : GradeR R W M T A α γ) ⊗ₜ[M] (f • (⟨b, hb⟩ : GradeL R W M T B γ β)))
  rw [TensorProduct.smul_tmul]

/-- Induction principle for elements of `HTensor R W M T A B` on elementary tensors `tmul ha hb`. -/
@[elab_as_elim]
theorem induction_on {P : HTensor R W M T A B → Prop} (h0 : P 0)
    (htmul : ∀ (α γ β : W) (a : A) (b : B)
      (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
      (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ β),
      P (tmul ha hb))
    (hadd : ∀ x y, P x → P y → P (x + y)) (x : HTensor R W M T A B) : P x := by
  rcases x with ⟨d⟩
  induction d using DirectSum.induction_on with
  | zero => exact h0
  | of t z =>
    rcases t with ⟨α, γ, β⟩
    induction z using TensorProduct.inductionOn with
    | tmul a b => exact htmul α γ β a.val b.val a.property b.property
    | add z₁ z₂ h₁ h₂ => rw [map_add]; exact hadd ⟨_⟩ ⟨_⟩ h₁ h₂
  | add d₁ d₂ h₁ h₂ => exact hadd ⟨d₁⟩ ⟨d₂⟩ h₁ h₂

/-- Universal `R`-linear lift out of `HTensor R W M T A B` from a family of `M`-balanced
`R`-bilinear maps on `(A_{α, γ}, B_{γ, β})`. -/
noncomputable def liftLinear {N : Type*} [AddCommGroup N] [Module R N]
    (φ : ∀ (α γ β : W), GradeR R W M T A α γ →ₗ[R] GradeL R W M T B γ β →ₗ[R] N)
    (hbal : ∀ (α γ β : W) (f : M) (a : GradeR R W M T A α γ) (b : GradeL R W M T B γ β),
      φ α γ β (f • a) b = φ α γ β a (f • b)) :
    HTensor R W M T A B →ₗ[R] N where
  toFun x := DirectSum.toModule R (W × W × W) N
    (fun t ↦ liftBalanced (φ t.1 t.2.1 t.2.2) (hbal t.1 t.2.1 t.2.2)) x.toDirectSum
  map_add' x y := by simp
  map_smul' r x := by simp

@[simp, grind =]
theorem liftLinear_tmul {N : Type*} [AddCommGroup N] [Module R N]
    (φ : ∀ (α γ β : W), GradeR R W M T A α γ →ₗ[R] GradeL R W M T B γ β →ₗ[R] N)
    (hbal : ∀ (α γ β : W) (f : M) (a : GradeR R W M T A α γ) (b : GradeL R W M T B γ β),
      φ α γ β (f • a) b = φ α γ β a (f • b))
    {α γ β : W} {a : A} {b : B}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
    (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ β) :
    liftLinear φ hbal (tmul ha hb) = φ α γ β ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp [liftLinear, tmul_def]

/-- `R`-bilinear multiplication `(a ⊗̃ b) * (c ⊗̃ d) = (a * c) ⊗̃ (b * d)` on `HTensor`. -/
noncomputable def mulBilin :
    HTensor R W M T A B →ₗ[R] HTensor R W M T A B →ₗ[R] HTensor R W M T A B :=
  liftLinear
    (fun α₁ γ₁ β₁ ↦
      LinearMap.mk₂ R
        (fun (a : GradeR R W M T A α₁ γ₁) (b : GradeL R W M T B γ₁ β₁) ↦
          liftLinear
            (fun α₂ γ₂ β₂ ↦
              LinearMap.mk₂ R
                (fun (c : GradeR R W M T A α₂ γ₂) (d : GradeL R W M T B γ₂ β₂) ↦
                  tmul (HAlgebra.mul_mem_grade a.property c.property)
                       (HAlgebra.mul_mem_grade b.property d.property))
                (fun c₁ c₂ d ↦ by
                  change tmul _ _ = tmul _ _ + tmul _ _
                  simp_rw [GradeR.val_add, mul_add]; exact tmul_add_left _ _ _)
                (fun r c d ↦ by
                  change tmul _ _ = r • tmul _ _
                  simp_rw [GradeR.val_smul, mul_smul_comm]; exact tmul_smul_left r _ _)
                (fun c d₁ d₂ ↦ by
                  change tmul _ _ = tmul _ _ + tmul _ _
                  simp_rw [GradeL.val_add, mul_add]; exact tmul_add_right _ _ _)
                (fun r c d ↦ by
                  change tmul _ _ = r • tmul _ _
                  simp_rw [GradeL.val_smul, mul_smul_comm]; exact tmul_smul_right r _ _))
            (fun α₂ γ₂ β₂ f c d ↦ by
              change tmul (HAlgebra.mul_mem_grade a.property (HAlgebra.μR_mul_mem c.property f)) _ =
                tmul _ (HAlgebra.mul_mem_grade b.property (HAlgebra.μL_mul_mem d.property f))
              have hA : a.val * (HAlgebra.μR (R := R) (W := W) (M := M) (T := T) f * c.val) =
                  HAlgebra.μR (R := R) (W := W) (M := M) (T := T) (shift T (-γ₁) f) *
                    (a.val * c.val) := by
                rw [← mul_assoc, HAlgebra.mul_μR_eq a.property f, mul_assoc]
              have hB : b.val * (HAlgebra.μL (R := R) (W := W) (M := M) (T := T) f * d.val) =
                  HAlgebra.μL (R := R) (W := W) (M := M) (T := T) (shift T (-γ₁) f) *
                    (b.val * d.val) := by
                rw [← mul_assoc, HAlgebra.mul_μL_eq b.property f, mul_assoc]
              simp_rw [hA, hB]
              exact tmul_μR_eq_μL (HAlgebra.mul_mem_grade a.property c.property)
                (HAlgebra.mul_mem_grade b.property d.property) (shift T (-γ₁) f)))
        (fun a₁ a₂ b ↦ by
          apply LinearMap.ext; intro y
          induction y using induction_on with
          | h0 => simp
          | hadd y₁ y₂ h₁ h₂ =>
            simp only [LinearMap.add_apply, map_add] at h₁ h₂ ⊢
            rw [h₁, h₂]
          | htmul α₂ γ₂ β₂ c d hc hd =>
            simp only [LinearMap.add_apply, liftLinear_tmul, LinearMap.mk₂_apply]
            change tmul _ _ = tmul _ _ + tmul _ _
            simp_rw [GradeR.val_add, add_mul]; exact tmul_add_left _ _ _)
        (fun r a b ↦ by
          apply LinearMap.ext; intro y
          induction y using induction_on with
          | h0 => simp
          | hadd y₁ y₂ h₁ h₂ =>
            simp only [LinearMap.smul_apply, map_add] at h₁ h₂ ⊢
            rw [h₁, h₂]
          | htmul α₂ γ₂ β₂ c d hc hd =>
            simp only [LinearMap.smul_apply, liftLinear_tmul, LinearMap.mk₂_apply]
            change tmul _ _ = r • tmul _ _
            simp_rw [GradeR.val_smul, smul_mul_assoc]; exact tmul_smul_left r _ _)
        (fun a b₁ b₂ ↦ by
          apply LinearMap.ext; intro y
          induction y using induction_on with
          | h0 => simp
          | hadd y₁ y₂ h₁ h₂ =>
            simp only [LinearMap.add_apply, map_add] at h₁ h₂ ⊢
            rw [h₁, h₂]
          | htmul α₂ γ₂ β₂ c d hc hd =>
            simp only [LinearMap.add_apply, liftLinear_tmul, LinearMap.mk₂_apply]
            change tmul _ _ = tmul _ _ + tmul _ _
            simp_rw [GradeL.val_add, add_mul]; exact tmul_add_right _ _ _)
        (fun r a b ↦ by
          apply LinearMap.ext; intro y
          induction y using induction_on with
          | h0 => simp
          | hadd y₁ y₂ h₁ h₂ =>
            simp only [LinearMap.smul_apply, map_add] at h₁ h₂ ⊢
            rw [h₁, h₂]
          | htmul α₂ γ₂ β₂ c d hc hd =>
            simp only [LinearMap.smul_apply, liftLinear_tmul, LinearMap.mk₂_apply]
            change tmul _ _ = r • tmul _ _
            simp_rw [GradeL.val_smul, smul_mul_assoc]; exact tmul_smul_right r _ _))
    (fun α₁ γ₁ β₁ f a b ↦ by
      apply LinearMap.ext; intro y
      induction y using induction_on with
      | h0 => simp
      | hadd y₁ y₂ h₁ h₂ =>
        simp only [LinearMap.mk₂_apply, map_add] at h₁ h₂ ⊢
        rw [h₁, h₂]
      | htmul α₂ γ₂ β₂ c d hc hd =>
        simp only [LinearMap.mk₂_apply, liftLinear_tmul]
        change tmul (HAlgebra.mul_mem_grade (HAlgebra.μR_mul_mem a.property f) hc) _ =
          tmul _ (HAlgebra.mul_mem_grade (HAlgebra.μL_mul_mem b.property f) hd)
        simp_rw [mul_assoc]
        exact tmul_μR_eq_μL (HAlgebra.mul_mem_grade a.property hc)
          (HAlgebra.mul_mem_grade b.property hd) f)

noncomputable instance : Mul (HTensor R W M T A B) := ⟨fun x y ↦ mulBilin x y⟩

noncomputable instance : One (HTensor R W M T A B) :=
  ⟨tmul (HAlgebra.one_mem_grade (R := R) (W := W) (M := M) (T := T) (A := A))
        (HAlgebra.one_mem_grade (R := R) (W := W) (M := M) (T := T) (A := B))⟩

@[simp, grind =]
theorem one_eq_tmul :
    (1 : HTensor R W M T A B) =
      tmul (HAlgebra.one_mem_grade (R := R) (W := W) (M := M) (T := T) (A := A))
           (HAlgebra.one_mem_grade (R := R) (W := W) (M := M) (T := T) (A := B)) := rfl

@[simp, grind =]
theorem tmul_mul_tmul {α₁ γ₁ β₁ α₂ γ₂ β₂ : W} {a c : A} {b d : B}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α₁ γ₁)
    (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ₁ β₁)
    (hc : c ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α₂ γ₂)
    (hd : d ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ₂ β₂) :
    tmul ha hb * tmul hc hd =
      tmul (HAlgebra.mul_mem_grade ha hc) (HAlgebra.mul_mem_grade hb hd) := by
  change mulBilin (tmul ha hb) (tmul hc hd) = _
  simp [mulBilin]

noncomputable instance : Ring (HTensor R W M T A B) where
  left_distrib x y z := map_add (mulBilin x) y z
  right_distrib x y z := by
    change mulBilin (x + y) z = mulBilin x z + mulBilin y z; simp
  zero_mul x := by change mulBilin 0 x = 0; simp
  mul_zero x := map_zero (mulBilin x)
  mul_assoc x y z := by
    induction x using induction_on with
    | h0 => change mulBilin (mulBilin 0 y) z = mulBilin 0 (mulBilin y z); simp
    | hadd x₁ x₂ h₁ h₂ =>
      change mulBilin (mulBilin (x₁ + x₂) y) z = mulBilin (x₁ + x₂) (mulBilin y z)
      simp only [map_add, LinearMap.add_apply]; exact congrArg₂ (· + ·) h₁ h₂
    | htmul α₁ γ₁ β₁ a₁ b₁ ha₁ hb₁ =>
      induction y using induction_on with
      | h0 => change mulBilin (mulBilin _ 0) z = mulBilin _ (mulBilin 0 z); simp
      | hadd y₁ y₂ h₁ h₂ =>
        change mulBilin (mulBilin _ (y₁ + y₂)) z = mulBilin _ (mulBilin (y₁ + y₂) z)
        simp only [map_add, LinearMap.add_apply]; exact congrArg₂ (· + ·) h₁ h₂
      | htmul α₂ γ₂ β₂ a₂ b₂ ha₂ hb₂ =>
        induction z using induction_on with
        | h0 => change mulBilin (mulBilin _ _) 0 = mulBilin _ (mulBilin _ 0); simp
        | hadd z₁ z₂ h₁ h₂ =>
          change mulBilin (mulBilin _ _) (z₁ + z₂) = mulBilin _ (mulBilin _ (z₁ + z₂))
          simp only [map_add]; exact congrArg₂ (· + ·) h₁ h₂
        | htmul α₃ γ₃ β₃ a₃ b₃ ha₃ hb₃ =>
          simp only [tmul_mul_tmul]
          have hA : a₁ * a₂ * a₃ = a₁ * (a₂ * a₃) := mul_assoc a₁ a₂ a₃
          have hB : b₁ * b₂ * b₃ = b₁ * (b₂ * b₃) := mul_assoc b₁ b₂ b₃
          simp_rw [add_assoc, hA, hB]
  one_mul x := by
    induction x using induction_on with
    | h0 => change mulBilin 1 0 = 0; simp
    | hadd x₁ x₂ h₁ h₂ =>
      change mulBilin 1 (x₁ + x₂) = x₁ + x₂; rw [map_add]; exact congrArg₂ (· + ·) h₁ h₂
    | htmul α γ β a b ha hb =>
      rw [one_eq_tmul, tmul_mul_tmul]; simp_rw [zero_add, one_mul]
  mul_one x := by
    induction x using induction_on with
    | h0 => change mulBilin 0 1 = 0; simp
    | hadd x₁ x₂ h₁ h₂ =>
      change mulBilin (x₁ + x₂) 1 = x₁ + x₂
      simp only [map_add, LinearMap.add_apply]; exact congrArg₂ (· + ·) h₁ h₂
    | htmul α γ β a b ha hb =>
      rw [one_eq_tmul, tmul_mul_tmul]; simp_rw [add_zero, mul_one]

noncomputable instance : Algebra R (HTensor R W M T A B) where
  algebraMap :=
    { toFun := fun r ↦ r • (1 : HTensor R W M T A B)
      map_one' := one_smul R _
      map_mul' := fun r s ↦ by
        change (r * s) • (1 : HTensor R W M T A B) = mulBilin (r • 1) (s • 1)
        rw [map_smul, map_smul, LinearMap.smul_apply,
          show mulBilin (1 : HTensor R W M T A B) 1 = 1 from mul_one 1, ← mul_smul, mul_comm]
      map_zero' := zero_smul R _
      map_add' := fun r s ↦ add_smul r s _ }
  commutes' r x := by
    change mulBilin (r • 1) x = mulBilin x (r • 1)
    rw [map_smul, LinearMap.smul_apply, map_smul,
      show mulBilin (1 : HTensor R W M T A B) x = x from one_mul x,
      show mulBilin x (1 : HTensor R W M T A B) = x from mul_one x]
  smul_def' r x := by
    change r • x = mulBilin (r • 1) x
    rw [map_smul, LinearMap.smul_apply,
      show mulBilin (1 : HTensor R W M T A B) x = x from one_mul x]

/-- The `(α, β)`-graded submodule of `HTensor R W M T A B`: elements supported only on
triples `(α, γ, β)`. -/
noncomputable def grade (α β : W) : Submodule R (HTensor R W M T A B) where
  carrier := { x | ∀ t : W × W × W, (t.1 ≠ α ∨ t.2.2 ≠ β) → x.toDirectSum t = 0 }
  zero_mem' _ _ := rfl
  add_mem' hx hy t ht := by simp [hx t ht, hy t ht]
  smul_mem' r x hx t ht := by
    change (r • x.toDirectSum) t = 0
    rw [DFinsupp.smul_apply, hx t ht, smul_zero]

theorem mem_grade_iff (α β : W) (x : HTensor R W M T A B) :
    x ∈ grade (R := R) (W := W) (M := M) (T := T) (A := A) (B := B) α β ↔
      ∀ t : W × W × W, (t.1 ≠ α ∨ t.2.2 ≠ β) → x.toDirectSum t = 0 := Iff.rfl

theorem tmul_mem_grade {α γ β : W} {a : A} {b : B}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
    (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ β) :
    tmul ha hb ∈ grade (R := R) (W := W) (M := M) (T := T) (A := A) (B := B) α β := by
  intro t ht
  rw [tmul_def]
  have hne : t ≠ (α, γ, β) := by
    intro heq; subst heq; rcases ht with h | h <;> exact h rfl
  exact DirectSum.of_eq_of_ne (α, γ, β) t _ hne

end RingStructure

/-- The left moment map `μ_l^{A ⊗̃ B}(f) = μ_l^A(f) ⊗̃ 1`. -/
noncomputable def μL (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W]
    (M : Type*) [CommRing M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M))
    (A : Type*) [Ring A] [Algebra R A] [HAlgebra R W M T A]
    (B : Type*) [Ring B] [Algebra R B] [HAlgebra R W M T B] :
    M →ₐ[R] HTensor R W M T A B where
  toFun f := tmul (HAlgebra.μL_mem_grade f)
    (HAlgebra.one_mem_grade (R := R) (W := W) (M := M) (T := T) (A := B))
  map_one' := by simp [one_eq_tmul]
  map_mul' f g := by rw [tmul_mul_tmul]; simp_rw [map_mul, mul_one, add_zero]
  map_zero' := by simp
  map_add' f g := by simp_rw [map_add]; exact tmul_add_left _ _ _
  commutes' r := by
    change tmul (HAlgebra.μL_mem_grade (A := A) (algebraMap R M r))
        (HAlgebra.one_mem_grade (R := R) (W := W) (M := M) (T := T) (A := B)) =
      r • tmul (HAlgebra.one_mem_grade (R := R) (W := W) (M := M) (T := T) (A := A))
        (HAlgebra.one_mem_grade (R := R) (W := W) (M := M) (T := T) (A := B))
    rw [← tmul_smul_left r]
    have h : HAlgebra.μL (R := R) (W := W) (M := M) (T := T) (A := A) (algebraMap R M r) =
        r • (1 : A) := by
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    simp_rw [h]

/-- The right moment map `μ_r^{A ⊗̃ B}(f) = 1 ⊗̃ μ_r^B(f)`. -/
noncomputable def μR (R : Type*) [CommRing R] (W : Type*) [AddCommGroup W] [DecidableEq W]
    (M : Type*) [CommRing M] [Algebra R M] (T : Multiplicative W →* (M ≃ₐ[R] M))
    (A : Type*) [Ring A] [Algebra R A] [HAlgebra R W M T A]
    (B : Type*) [Ring B] [Algebra R B] [HAlgebra R W M T B] :
    M →ₐ[R] HTensor R W M T A B where
  toFun f := tmul (HAlgebra.one_mem_grade (R := R) (W := W) (M := M) (T := T) (A := A))
    (HAlgebra.μR_mem_grade f)
  map_one' := by simp [one_eq_tmul]
  map_mul' f g := by rw [tmul_mul_tmul]; simp_rw [map_mul, mul_one, add_zero]
  map_zero' := by simp
  map_add' f g := by simp_rw [map_add]; exact tmul_add_right _ _ _
  commutes' r := by
    change tmul (HAlgebra.one_mem_grade (R := R) (W := W) (M := M) (T := T) (A := A))
        (HAlgebra.μR_mem_grade (A := B) (algebraMap R M r)) =
      r • tmul (HAlgebra.one_mem_grade (R := R) (W := W) (M := M) (T := T) (A := A))
        (HAlgebra.one_mem_grade (R := R) (W := W) (M := M) (T := T) (A := B))
    rw [← tmul_smul_right r]
    have h : HAlgebra.μR (R := R) (W := W) (M := M) (T := T) (A := B) (algebraMap R M r) =
        r • (1 : B) := by
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    simp_rw [h]

section GradeInduction

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
  {M : Type*} [CommRing M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}
  {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]
  {B : Type*} [Ring B] [Algebra R B] [HAlgebra R W M T B]

@[simp, grind =]
theorem μL_apply (f : M) :
    μL R W M T A B f =
      tmul (HAlgebra.μL_mem_grade (A := A) f)
        (HAlgebra.one_mem_grade (R := R) (W := W) (M := M) (T := T) (A := B)) := rfl

@[simp, grind =]
theorem μR_apply (f : M) :
    μR R W M T A B f =
      tmul (HAlgebra.one_mem_grade (R := R) (W := W) (M := M) (T := T) (A := A))
        (HAlgebra.μR_mem_grade (A := B) f) := rfl

/-- Induction principle for homogeneous elements `x ∈ HTensor.grade α β`. -/
@[elab_as_elim]
theorem induction_on_grade {α β : W}
    {P : ∀ x : HTensor R W M T A B,
      x ∈ grade (R := R) (W := W) (M := M) (T := T) (A := A) (B := B) α β → Prop}
    (h0 : P 0 (zero_mem _))
    (htmul : ∀ (γ : W) (a : A) (b : B)
      (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
      (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ β),
      P (tmul ha hb) (tmul_mem_grade ha hb))
    (hadd : ∀ x y hx hy, P x hx → P y hy → P (x + y) (add_mem hx hy))
    {x : HTensor R W M T A B}
    (hx : x ∈ grade (R := R) (W := W) (M := M) (T := T) (A := A) (B := B) α β) : P x hx := by
  classical
  have hxsum : x = ⟨∑ t ∈ x.toDirectSum.support,
      DirectSum.lof R (W × W × W)
        (fun t : W × W × W ↦ GradeR R W M T A t.1 t.2.1 ⊗[M] GradeL R W M T B t.2.1 t.2.2)
        t (x.toDirectSum t)⟩ := by
    apply HTensor.ext
    change x.toDirectSum = ∑ t ∈ x.toDirectSum.support,
      DFinsupp.single t (x.toDirectSum t)
    exact (DFinsupp.sum_single (f := x.toDirectSum)).symm
  have hsupp : ∀ t ∈ x.toDirectSum.support, t.1 = α ∧ t.2.2 = β := by
    intro t ht
    by_contra hne
    have hne' : t.1 ≠ α ∨ t.2.2 ≠ β := by tauto
    exact (DFinsupp.mem_support_iff.mp ht) (hx t hne')
  suffices hgen : ∀ (s : Finset (W × W × W)) (hs : ∀ t ∈ s, t.1 = α ∧ t.2.2 = β),
      ∃ hmem : (⟨∑ t ∈ s, DirectSum.lof R (W × W × W)
        (fun t : W × W × W ↦ GradeR R W M T A t.1 t.2.1 ⊗[M] GradeL R W M T B t.2.1 t.2.2)
        t (x.toDirectSum t)⟩ : HTensor R W M T A B) ∈
        grade (R := R) (W := W) (M := M) (T := T) (A := A) (B := B) α β, P _ hmem by
    obtain ⟨hmem, hP⟩ := hgen x.toDirectSum.support hsupp
    have htrans : ∀ {y : HTensor R W M T A B} (hy : y ∈ grade α β), y = x → P y hy → P x hx := by
      rintro _ _ rfl h; exact h
    exact htrans hmem hxsum.symm hP
  intro s hs
  induction s using Finset.induction_on with
  | empty => exact ⟨zero_mem _, h0⟩
  | insert t s hts ih =>
    obtain ⟨hmem_s, hP_s⟩ := ih (fun u hu ↦ hs u (Finset.mem_insert_of_mem hu))
    have ht : t.1 = α ∧ t.2.2 = β := hs t (Finset.mem_insert_self t s)
    have hterm : ∃ hmem_t : (⟨DirectSum.lof R (W × W × W)
        (fun t : W × W × W ↦ GradeR R W M T A t.1 t.2.1 ⊗[M] GradeL R W M T B t.2.1 t.2.2)
        t (x.toDirectSum t)⟩ : HTensor R W M T A B) ∈
        grade (R := R) (W := W) (M := M) (T := T) (A := A) (B := B) α β, P _ hmem_t := by
      rcases t with ⟨α', γ', β'⟩
      rcases ht with ⟨rfl, rfl⟩
      induction x.toDirectSum (α', γ', β') using TensorProduct.inductionOn with
      | tmul a b =>
        exact ⟨tmul_mem_grade a.property b.property, htmul γ' a.val b.val a.property b.property⟩
      | add z₁ z₂ h₁ h₂ =>
        obtain ⟨hm₁, hp₁⟩ := h₁
        obtain ⟨hm₂, hp₂⟩ := h₂
        have heq : (⟨DirectSum.lof R (W × W × W)
            (fun t : W × W × W ↦ GradeR R W M T A t.1 t.2.1 ⊗[M] GradeL R W M T B t.2.1 t.2.2)
            (α', γ', β') (z₁ + z₂)⟩ : HTensor R W M T A B) =
          ⟨DirectSum.lof R (W × W × W) _ (α', γ', β') z₁⟩ +
          ⟨DirectSum.lof R (W × W × W) _ (α', γ', β') z₂⟩ := by
          ext; simp [map_add]
        rw [heq]
        exact ⟨add_mem hm₁ hm₂, hadd _ _ hm₁ hm₂ hp₁ hp₂⟩
    obtain ⟨hmem_t, hP_t⟩ := hterm
    have heq : (⟨∑ u ∈ insert t s, DirectSum.lof R (W × W × W)
        (fun t : W × W × W ↦ GradeR R W M T A t.1 t.2.1 ⊗[M] GradeL R W M T B t.2.1 t.2.2)
        u (x.toDirectSum u)⟩ : HTensor R W M T A B) =
      ⟨DirectSum.lof R (W × W × W) _ t (x.toDirectSum t)⟩ +
      ⟨∑ u ∈ s, DirectSum.lof R (W × W × W) _ u (x.toDirectSum u)⟩ := by
      ext; simp [Finset.sum_insert hts]
    rw [heq]
    exact ⟨add_mem hmem_t hmem_s, hadd _ _ hmem_t hmem_s hP_t hP_s⟩

private theorem isInternal_grade :
    DirectSum.IsInternal (Function.uncurry
      (grade (R := R) (W := W) (M := M) (T := T) (A := A) (B := B))) := by
  let decomp : HTensor R W M T A B →ₗ[R]
      ⨁ p : W × W, ↥(Function.uncurry
        (grade (R := R) (W := W) (M := M) (T := T) (A := A) (B := B)) p) :=
    { toFun := fun x ↦ DirectSum.toModule R (W × W × W) _
        (fun t ↦
          { toFun := fun v ↦ DirectSum.lof R (W × W)
              (fun p : W × W ↦ ↥(Function.uncurry
                (grade (R := R) (W := W) (M := M) (T := T) (A := A) (B := B)) p))
              (t.1, t.2.2)
              ⟨⟨DirectSum.lof R (W × W × W) _ t v⟩, fun u hu ↦ by
                have hne : u ≠ t := by
                  intro heq; subst heq; rcases hu with h | h <;> exact h rfl
                exact DirectSum.of_eq_of_ne t u _ hne⟩
            map_add' := fun v₁ v₂ ↦ by
              rw [← map_add]; congr 1; apply Subtype.ext; apply HTensor.ext
              exact map_add (DirectSum.lof R (W × W × W)
                (fun t : W × W × W ↦ GradeR R W M T A t.1 t.2.1 ⊗[M] GradeL R W M T B t.2.1 t.2.2)
                t) v₁ v₂
            map_smul' := fun r v ↦ by
              rw [← map_smul]; congr 1; apply Subtype.ext; apply HTensor.ext
              exact map_smul (DirectSum.lof R (W × W × W)
                (fun t : W × W × W ↦ GradeR R W M T A t.1 t.2.1 ⊗[M] GradeL R W M T B t.2.1 t.2.2)
                t) r v })
        x.toDirectSum
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by simp }
  have hdecomp_tmul : ∀ {α γ β : W} {a : A} {b : B}
      (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
      (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ β),
      decomp (tmul ha hb) =
        DirectSum.lof R (W × W)
          (fun p : W × W ↦ ↥(Function.uncurry
            (grade (R := R) (W := W) (M := M) (T := T) (A := A) (B := B)) p))
          (α, β) ⟨tmul ha hb, tmul_mem_grade ha hb⟩ := by
    intro α γ β a b ha hb
    change DirectSum.toModule R _ _ _ (DirectSum.lof R _ _ (α, γ, β) _) = _
    rw [DirectSum.toModule_lof]
    rfl
  have hleft : Function.LeftInverse decomp
      (DirectSum.coeLinearMap (Function.uncurry
        (grade (R := R) (W := W) (M := M) (T := T) (A := A) (B := B)))) := by
    intro d
    induction d using DirectSum.induction_on with
    | zero => simp
    | of p x =>
      rcases p with ⟨α, β⟩
      rcases x with ⟨x, hx⟩
      rw [DirectSum.coeLinearMap_of]
      induction hx using induction_on_grade with
      | h0 =>
        rw [map_zero]
        have : (⟨0, zero_mem _⟩ : ↥(Function.uncurry
            (grade (R := R) (W := W) (M := M) (T := T) (A := A) (B := B)) (α, β))) = 0 := rfl
        rw [this, map_zero]
      | htmul γ a b ha hb => exact hdecomp_tmul ha hb
      | hadd x₁ x₂ hx₁ hx₂ h₁ h₂ =>
        rw [map_add, h₁, h₂, ← map_add]
        rfl
    | add d₁ d₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  have hright : Function.RightInverse decomp
      (DirectSum.coeLinearMap (Function.uncurry
        (grade (R := R) (W := W) (M := M) (T := T) (A := A) (B := B)))) := by
    intro x
    induction x using induction_on with
    | h0 => simp
    | htmul α γ β a b ha hb =>
      rw [hdecomp_tmul ha hb]
      exact DirectSum.coeLinearMap_lof _ (α, β) ⟨tmul ha hb, tmul_mem_grade ha hb⟩
    | hadd x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  exact ⟨hleft.injective, hright.surjective⟩

private theorem mul_mem_grade_aux {α₁ β₁ α₂ β₂ : W} {x y : HTensor R W M T A B}
    (hx : x ∈ grade (R := R) (W := W) (M := M) (T := T) (A := A) (B := B) α₁ β₁)
    (hy : y ∈ grade (R := R) (W := W) (M := M) (T := T) (A := A) (B := B) α₂ β₂) :
    x * y ∈ grade (R := R) (W := W) (M := M) (T := T) (A := A) (B := B) (α₁ + α₂) (β₁ + β₂) := by
  induction hx using induction_on_grade with
  | h0 => simp
  | hadd x₁ x₂ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | htmul γ₁ a b ha hb =>
    induction hy using induction_on_grade with
    | h0 => simp
    | hadd y₁ y₂ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
    | htmul γ₂ c d hc hd =>
      rw [tmul_mul_tmul]
      exact tmul_mem_grade (HAlgebra.mul_mem_grade ha hc) (HAlgebra.mul_mem_grade hb hd)

private theorem μL_mul_eq_aux {α β : W} {x : HTensor R W M T A B}
    (hx : x ∈ grade (R := R) (W := W) (M := M) (T := T) (A := A) (B := B) α β) (f : M) :
    μL R W M T A B f * x = x * μL R W M T A B (shift T α f) := by
  induction hx using induction_on_grade with
  | h0 => simp
  | hadd x₁ x₂ _ _ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]
  | htmul γ a b ha hb =>
    simp only [μL_apply, tmul_mul_tmul]
    have hA : HAlgebra.μL (R := R) (W := W) (M := M) (T := T) f * a =
        a * HAlgebra.μL (R := R) (W := W) (M := M) (T := T) (shift T α f) :=
      HAlgebra.μL_mul_eq ha f
    simp_rw [zero_add, add_zero, one_mul, mul_one, hA]

private theorem μR_mul_eq_aux {α β : W} {x : HTensor R W M T A B}
    (hx : x ∈ grade (R := R) (W := W) (M := M) (T := T) (A := A) (B := B) α β) (f : M) :
    μR R W M T A B f * x = x * μR R W M T A B (shift T β f) := by
  induction hx using induction_on_grade with
  | h0 => simp
  | hadd x₁ x₂ _ _ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]
  | htmul γ a b ha hb =>
    simp only [μR_apply, tmul_mul_tmul]
    have hB : HAlgebra.μR (R := R) (W := W) (M := M) (T := T) f * b =
        b * HAlgebra.μR (R := R) (W := W) (M := M) (T := T) (shift T β f) :=
      HAlgebra.μR_mul_eq hb f
    simp_rw [zero_add, add_zero, one_mul, mul_one, hB]

end GradeInduction

section FieldBase

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [DecidableEq W]
  {M : Type*} [Field M] [Algebra R M] {T : Multiplicative W →* (M ≃ₐ[R] M)}
  {A : Type*} [Ring A] [Algebra R A] [HAlgebra R W M T A]
  {B : Type*} [Ring B] [Algebra R B] [HAlgebra R W M T B]
  {A' : Type*} [Ring A'] [Algebra R A'] [HAlgebra R W M T A']
  {B' : Type*} [Ring B'] [Algebra R B'] [HAlgebra R W M T B']
  {A'' : Type*} [Ring A''] [Algebra R A''] [HAlgebra R W M T A'']
  {B'' : Type*} [Ring B''] [Algebra R B''] [HAlgebra R W M T B'']

/-- Over a field `M`, the tensor product of two nonzero elements is nonzero. -/
private theorem tmul_ne_zero_of_field {P Q : Type*} [AddCommGroup P] [Module M P]
    [AddCommGroup Q] [Module M Q] {p : P} {q : Q} (hp : p ≠ 0) (hq : q ≠ 0) :
    p ⊗ₜ[M] q ≠ 0 := by
  let bP := Module.Basis.ofVectorSpace M P
  let bQ := Module.Basis.ofVectorSpace M Q
  obtain ⟨i, hi⟩ : ∃ i, bP.repr p i ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (bP.repr.injective (Finsupp.ext fun i ↦ by simpa using h i))
  obtain ⟨j, hj⟩ : ∃ j, bQ.repr q j ≠ 0 := by
    by_contra h
    push Not at h
    exact hq (bQ.repr.injective (Finsupp.ext fun j ↦ by simpa using h j))
  let φ : P ⊗[M] Q →ₗ[M] M := TensorProduct.lift
    (LinearMap.mk₂ M (fun x y ↦ bP.coord i x * bQ.coord j y)
      (fun x₁ x₂ y ↦ by simp [add_mul]) (fun m x y ↦ by simp [mul_assoc])
      (fun x y₁ y₂ ↦ by simp [mul_add]) (fun m x y ↦ by simp [mul_left_comm]))
  intro h0
  have hval : φ (p ⊗ₜ[M] q) = 0 := by rw [h0, map_zero]
  simp only [φ, TensorProduct.lift.tmul, LinearMap.mk₂_apply, Module.Basis.coord_apply] at hval
  exact mul_ne_zero hi hj hval

instance : Nontrivial (HTensor R W M T A B) := by
  have : Nontrivial A := HAlgebra.nontrivial_of_nontrivial R W M T A
  have : Nontrivial B := HAlgebra.nontrivial_of_nontrivial R W M T B
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun x : HTensor R W M T A B ↦ x.toDirectSum (0, 0, 0)) h
  simp only [one_eq_tmul, tmul_def, DirectSum.lof_apply, toDirectSum_zero,
    DFinsupp.zero_apply] at h0
  have hA : (⟨1, HAlgebra.one_mem_grade⟩ : GradeR R W M T A 0 0) ≠ 0 := by
    intro hc; exact one_ne_zero (congrArg GradeR.val hc)
  have hB : (⟨1, HAlgebra.one_mem_grade⟩ : GradeL R W M T B 0 0) ≠ 0 := by
    intro hc; exact one_ne_zero (congrArg GradeL.val hc)
  exact tmul_ne_zero_of_field hA hB h0

private theorem algHom_injective_of_field {S : Type*} [Ring S] [Algebra R S] [Nontrivial S]
    (φ : M →ₐ[R] S) : Function.Injective φ := by
  intro f g hfg
  by_contra hne
  have h0 : φ (f - g) = 0 := by rw [map_sub, hfg, sub_self]
  have h1 : (1 : S) = 0 := by
    calc (1 : S) = φ ((f - g) * (f - g)⁻¹) := by rw [mul_inv_cancel₀ (sub_ne_zero.mpr hne), map_one]
      _ = φ (f - g) * φ (f - g)⁻¹ := map_mul φ _ _
      _ = 0 := by rw [h0, zero_mul]
  exact one_ne_zero h1

/-- Over a base field `M`, the matrix tensor product `A ⊗̃ B` is canonically an `H`-algebra. -/
noncomputable instance instHAlgebra : HAlgebra R W M T (HTensor R W M T A B) where
  grade := grade
  isInternal := by exact isInternal_grade
  one_mem_grade := tmul_mem_grade HAlgebra.one_mem_grade HAlgebra.one_mem_grade
  mul_mem_grade := by exact mul_mem_grade_aux
  μL := μL R W M T A B
  μR := μR R W M T A B
  μL_injective := by exact algHom_injective_of_field (μL R W M T A B)
  μR_injective := by exact algHom_injective_of_field (μR R W M T A B)
  μL_mem_grade f := tmul_mem_grade (HAlgebra.μL_mem_grade f) HAlgebra.one_mem_grade
  μR_mem_grade f := tmul_mem_grade HAlgebra.one_mem_grade (HAlgebra.μR_mem_grade f)
  μL_mul_eq := by exact μL_mul_eq_aux
  μR_mul_eq := by exact μR_mul_eq_aux

/-- Functoriality `φ ⊗̃ ψ : A ⊗̃ B →_H A' ⊗̃ B'` of the matrix tensor product. -/
noncomputable def map (φ : HAlgebraHom R W M T A A') (ψ : HAlgebraHom R W M T B B') :
    HAlgebraHom R W M T (HTensor R W M T A B) (HTensor R W M T A' B') :=
  let lm : HTensor R W M T A B →ₗ[R] HTensor R W M T A' B' :=
    liftLinear
      (fun α γ β ↦
        LinearMap.mk₂ R
          (fun (a : GradeR R W M T A α γ) (b : GradeL R W M T B γ β) ↦
            tmul (φ.map_grade a.property) (ψ.map_grade b.property))
          (fun a₁ a₂ b ↦ by
            change tmul _ _ = tmul _ _ + tmul _ _
            simp_rw [GradeR.val_add, map_add]; exact tmul_add_left _ _ _)
          (fun r a b ↦ by
            change tmul _ _ = r • tmul _ _
            simp_rw [GradeR.val_smul, map_smul]; exact tmul_smul_left r _ _)
          (fun a b₁ b₂ ↦ by
            change tmul _ _ = tmul _ _ + tmul _ _
            simp_rw [GradeL.val_add, map_add]; exact tmul_add_right _ _ _)
          (fun r a b ↦ by
            change tmul _ _ = r • tmul _ _
            simp_rw [GradeL.val_smul, map_smul]; exact tmul_smul_right r _ _))
      (fun α γ β f a b ↦ by
        change tmul _ _ = tmul _ _
        simp_rw [GradeR.val_smul_M, GradeL.val_smul_M, map_mul, φ.map_μR, ψ.map_μL]
        exact tmul_μR_eq_μL (φ.map_grade a.property) (ψ.map_grade b.property) f)
  { toAlgHom :=
      { toFun := lm
        map_one' := by
          change lm (tmul _ _) = tmul _ _
          simp only [lm, liftLinear_tmul, LinearMap.mk₂_apply]
          simp_rw [map_one]
        map_mul' := fun x y ↦ by
          induction x using induction_on with
          | h0 => simp
          | hadd x₁ x₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
          | htmul α₁ γ₁ β₁ a b ha hb =>
            induction y using induction_on with
            | h0 => simp
            | hadd y₁ y₂ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
            | htmul α₂ γ₂ β₂ c d hc hd =>
              simp only [tmul_mul_tmul, lm, liftLinear_tmul, LinearMap.mk₂_apply]
              simp_rw [map_mul]
        map_zero' := map_zero lm
        map_add' := map_add lm
        commutes' := fun r ↦ by
          change lm (r • 1) = r • 1
          rw [map_smul]
          congr 1
          change lm (tmul _ _) = tmul _ _
          simp only [lm, liftLinear_tmul, LinearMap.mk₂_apply]
          simp_rw [map_one] }
    map_grade' := by
      intro α β x hx
      induction hx using induction_on_grade with
      | h0 =>
        change lm 0 ∈ grade α β
        rw [map_zero]; exact zero_mem _
      | hadd x₁ x₂ _ _ h₁ h₂ =>
        change lm (x₁ + x₂) ∈ grade α β
        rw [map_add]; exact add_mem h₁ h₂
      | htmul γ a b ha hb =>
        change lm (tmul ha hb) ∈ grade α β
        simp only [lm, liftLinear_tmul, LinearMap.mk₂_apply]
        exact tmul_mem_grade (φ.map_grade ha) (ψ.map_grade hb)
    map_μL' := fun f ↦ by
      change lm (μL R W M T A B f) = μL R W M T A' B' f
      simp only [μL_apply, lm, liftLinear_tmul, LinearMap.mk₂_apply]
      simp_rw [φ.map_μL, map_one]
    map_μR' := fun f ↦ by
      change lm (μR R W M T A B f) = μR R W M T A' B' f
      simp only [μR_apply, lm, liftLinear_tmul, LinearMap.mk₂_apply]
      simp_rw [map_one, ψ.map_μR] }

@[simp, grind =]
theorem map_tmul (φ : HAlgebraHom R W M T A A') (ψ : HAlgebraHom R W M T B B')
    {α γ β : W} {a : A} {b : B}
    (ha : a ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) α γ)
    (hb : b ∈ HAlgebra.grade (R := R) (W := W) (M := M) (T := T) γ β) :
    map φ ψ (tmul ha hb) = tmul (φ.map_grade ha) (ψ.map_grade hb) := by
  change (map φ ψ).toAlgHom (tmul ha hb) = _
  dsimp only [map]
  simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, liftLinear_tmul,
    LinearMap.mk₂_apply]

@[simp, grind =]
theorem map_id :
    map (HAlgebraHom.id R W M T A) (HAlgebraHom.id R W M T B) =
      HAlgebraHom.id R W M T (HTensor R W M T A B) := by
  ext x
  induction x using induction_on with
  | h0 => simp
  | htmul α γ β a b ha hb => simp
  | hadd x y hx hy => simp [hx, hy]

theorem map_comp (φ₂ : HAlgebraHom R W M T A' A'') (φ₁ : HAlgebraHom R W M T A A')
    (ψ₂ : HAlgebraHom R W M T B' B'') (ψ₁ : HAlgebraHom R W M T B B') :
    map (φ₂.comp φ₁) (ψ₂.comp ψ₁) = (map φ₂ ψ₂).comp (map φ₁ ψ₁) := by
  ext x
  induction x using induction_on with
  | h0 => simp
  | htmul α γ β a b ha hb => simp
  | hadd x y hx hy => simp [hx, hy]

end FieldBase

end HTensor

end HopfAlgebroid
