module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.List.OfFn

/-!
# Right Perm Algebras, Bimodules, and Free Right Perm Algebras

This module defines right Perm rings (`RightPermRing`) and right Perm `R`-algebras
(`RightPermModule`), their bimodules (`RightPermBimodule`), and the free right Perm `R`-algebra
`FreeRightPerm R X` on a generating type `X` over a commutative ring `R`:

1. **Right Perm rings and algebras**: associative non-unital rings satisfying the right
   commutativity law `a * (b * c) = a * (c * b)`, permutation invariance of left-folded products
   `RightPermRing.foldl_mul_eq_of_perm`, and the embedding `RightPermRing.ofCommRing` of
   non-unital commutative rings.
2. **Right Perm bimodules**: `R`-modules `M` equipped with `R`-bilinear left and right actions
   `lact` and `ract` satisfying the five right Perm bimodule axioms, together with the regular
   bimodule `RightPermBimodule.self R A` and the trivial bimodule `RightPermBimodule.zero R A M`.
3. **Free right Perm algebras**: realized concretely as finitely supported `R`-valued functions on
   `X × Multiset X` with basis multiplication `(x₁, m₁) * (x₂, m₂) = (x₁, m₁ + (x₂ ::ₘ m₂))`,
   universal property `FreeRightPerm.lift`, two-generator monomial evaluation formulas
   `FreeRightPerm.foldl_two_gen_eq` and `FreeRightPerm.foldl_two_gen_ne`, nontriviality, and a
   non-commutativity witness.

## Main declarations

- `RightPermRing`, `RightPermModule`, `RightPermRing.mul_right_comm`,
  `RightPermRing.foldl_mul_eq_of_perm`, `RightPermRing.ofCommRing`: right Perm rings and algebras.
- `RightPermBimodule`, `RightPermBimodule.ract_mul_comm`, `RightPermBimodule.self`,
  `RightPermBimodule.zero`: right Perm bimodules and canonical instances.
- `FreeRightPerm`, `FreeRightPerm.of`, `FreeRightPerm.lift`, `FreeRightPerm.foldl_of_eq`,
  `FreeRightPerm.foldl_two_gen_eq`, `FreeRightPerm.foldl_two_gen_ne`,
  `FreeRightPerm.nontrivial_of_nonempty`, `FreeRightPerm.exists_mul_ne`: free right Perm algebras.
-/

public section

universe u v w

/-! ### Right Perm rings and algebras -/

/-- A right Perm ring is a non-unital associative ring satisfying `a * (b * c) = a * (c * b)`. -/
class RightPermRing (A : Type u) extends NonUnitalRing A where
  /-- Right commutativity of multiplication: `a * (b * c) = a * (c * b)`. -/
  mul_right_comm' (a b c : A) : a * (b * c) = a * (c * b)

/-- A right Perm `R`-algebra is a right Perm ring equipped with an `R`-bilinear scalar action. -/
class RightPermModule (R : Type u) (A : Type v) [CommRing R] [RightPermRing A] extends
  Module R A, IsScalarTower R A A, SMulCommClass R A A

namespace RightPermRing

section Basic

variable {A : Type u} [RightPermRing A]

/-- Right commutativity in left-associated form: `(a * b) * c = (a * c) * b`. -/
theorem mul_right_comm (a b c : A) : a * b * c = a * c * b := by
  rw [mul_assoc, mul_right_comm', ← mul_assoc]

/-- Left-folded multiplication in a right Perm ring depends only on the underlying multiset of
right factors. -/
theorem foldl_mul_eq_of_perm {l₁ l₂ : List A} (h : l₁.Perm l₂) (a : A) :
    l₁.foldl (· * ·) a = l₂.foldl (· * ·) a := by
  induction h generalizing a with
  | nil => rfl
  | cons x _ ih => exact ih (a * x)
  | swap x y l => simp only [List.foldl_cons, mul_right_comm a y x]
  | trans _ _ ih₁ ih₂ => exact (ih₁ a).trans (ih₂ a)

end Basic

/-- Every non-unital commutative ring is a right Perm ring. -/
@[instance_reducible]
def ofCommRing (A : Type u) [NonUnitalCommRing A] : RightPermRing A where
  mul_right_comm' a b c := by rw [mul_comm b c]

end RightPermRing

/-! ### Right Perm bimodules -/

/-- A right Perm bimodule over a right Perm `R`-algebra `A` is an `R`-module `M` equipped with
`R`-bilinear left and right actions `lact : A →ₗ[R] M →ₗ[R] M` and `ract : M →ₗ[R] A →ₗ[R] M`
satisfying the five right Perm bimodule identities. -/
@[ext]
structure RightPermBimodule (R : Type u) (A : Type v) (M : Type w) [CommRing R]
    [RightPermRing A] [RightPermModule R A] [AddCommGroup M] [Module R M] where
  /-- Left `R`-bilinear action `A × M → M`. -/
  lact : A →ₗ[R] M →ₗ[R] M
  /-- Right `R`-bilinear action `M × A → M`. -/
  ract : M →ₗ[R] A →ₗ[R] M
  /-- Right associativity: `(m · b) · c = m · (b * c)`. -/
  ract_mul (m : M) (b c : A) : ract (ract m b) c = ract m (b * c)
  /-- Right commutativity: `(m · b) · c = (m · c) · b`. -/
  ract_comm (m : M) (b c : A) : ract (ract m b) c = ract (ract m c) b
  /-- Associativity between left and right actions: `(a · m) · b = a · (m · b)`. -/
  lact_ract (a : A) (m : M) (b : A) : ract (lact a m) b = lact a (ract m b)
  /-- Mixed right commutativity: `a · (m · b) = (a * b) · m` (equivalently
  `a · (m · b) = a · (b · m)` via `mul_lact`). -/
  lact_ract_eq_mul_lact (a b : A) (m : M) : lact a (ract m b) = lact (a * b) m
  /-- Left associativity: `(a * b) · m = a · (b · m)`. -/
  mul_lact (a b : A) (m : M) : lact (a * b) m = lact a (lact b m)

namespace RightPermBimodule

section Basic

variable {R : Type u} {A : Type v} {M : Type w} [CommRing R] [RightPermRing A]
  [RightPermModule R A] [AddCommGroup M] [Module R M]

/-- The right action of a product in a right Perm bimodule is symmetric in its two factors:
`m · (b * c) = m · (c * b)`. -/
theorem ract_mul_comm (B : RightPermBimodule R A M) (m : M) (b c : A) :
    B.ract m (b * c) = B.ract m (c * b) := by
  rw [← B.ract_mul, B.ract_comm, B.ract_mul]

end Basic

section Canonical

variable (R : Type u) (A : Type v) [CommRing R] [RightPermRing A] [RightPermModule R A]

/-- Every right Perm `R`-algebra `A` is a right Perm bimodule over itself via multiplication. -/
@[expose]
def self : RightPermBimodule R A A where
  lact := LinearMap.mul R A
  ract := LinearMap.mul R A
  ract_mul m b c := mul_assoc m b c
  ract_comm m b c := RightPermRing.mul_right_comm m b c
  lact_ract a m b := mul_assoc a m b
  lact_ract_eq_mul_lact a b m := by
    simp only [LinearMap.mul_apply']
    rw [RightPermRing.mul_right_comm' a m b, ← mul_assoc]
  mul_lact a b m := mul_assoc a b m

/-- Evaluation of the left action of `RightPermBimodule.self R A`. -/
@[simp, grind =]
theorem self_lact_apply (a b : A) : (self R A).lact a b = a * b := rfl

/-- Evaluation of the right action of `RightPermBimodule.self R A`. -/
@[simp, grind =]
theorem self_ract_apply (a b : A) : (self R A).ract a b = a * b := rfl

variable (M : Type w) [AddCommGroup M] [Module R M]

/-- The trivial right Perm bimodule structure on `M` with zero left and right actions. -/
@[expose]
def zero : RightPermBimodule R A M where
  lact := 0
  ract := 0
  ract_mul _ _ _ := by simp
  ract_comm _ _ _ := by simp
  lact_ract _ _ _ := by simp
  lact_ract_eq_mul_lact _ _ _ := by simp
  mul_lact _ _ _ := by simp

/-- The left action of `RightPermBimodule.zero R A M` vanishes. -/
@[simp, grind =]
theorem zero_lact : (zero R A M).lact = 0 := rfl

/-- The right action of `RightPermBimodule.zero R A M` vanishes. -/
@[simp, grind =]
theorem zero_ract : (zero R A M).ract = 0 := rfl

/-- `RightPermBimodule R A M` is inhabited by `RightPermBimodule.zero R A M`. -/
instance instInhabited : Inhabited (RightPermBimodule R A M) := ⟨zero R A M⟩

end Canonical

end RightPermBimodule

/-! ### Free right Perm algebras -/

/-- The free right Perm `R`-algebra generated by `X`, realized as finitely supported
`R`-linear combinations of pairs `(x, m) : X × Multiset X` with basis multiplication
`(x₁, m₁) * (x₂, m₂) = (x₁, m₁ + (x₂ ::ₘ m₂))`. -/
@[nolint unusedArguments]
abbrev FreeRightPerm (R : Type u) (X : Type v) [CommRing R] : Type (max u v) :=
  (X × Multiset X) →₀ R

namespace FreeRightPerm

noncomputable section AlgebraStructure

variable {R : Type u} {X : Type v} [CommRing R]

instance instMul : Mul (FreeRightPerm R X) where
  mul f g := f.sum fun p r₁ ↦ g.sum fun q r₂ ↦
    Finsupp.single (p.1, p.2 + (q.1 ::ₘ q.2)) (r₁ * r₂)

private theorem mul_def (f g : FreeRightPerm R X) :
    f * g = f.sum fun p r₁ ↦ g.sum fun q r₂ ↦
      Finsupp.single (p.1, p.2 + (q.1 ::ₘ q.2)) (r₁ * r₂) :=
  rfl

/-- Multiplication of basis singletons in `FreeRightPerm R X`. -/
@[simp]
theorem single_mul_single (p q : X × Multiset X) (r₁ r₂ : R) :
    (Finsupp.single p r₁ : FreeRightPerm R X) * Finsupp.single q r₂ =
      Finsupp.single (p.1, p.2 + (q.1 ::ₘ q.2)) (r₁ * r₂) := by
  rw [mul_def, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

instance instNonUnitalRing : NonUnitalRing (FreeRightPerm R X) where
  left_distrib f g₁ g₂ := by
    rw [mul_def, mul_def, mul_def, ← Finsupp.sum_add]
    refine Finsupp.sum_congr fun p _ ↦ ?_
    refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun q r₂ r₂' ↦ ?_
    simp only [mul_add, Finsupp.single_add]
  right_distrib f₁ f₂ g := by
    rw [mul_def, mul_def, mul_def]
    refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun p r₁ r₁' ↦ ?_
    simp only [add_mul, Finsupp.single_add, Finsupp.sum_add]
  zero_mul f := by rw [mul_def, Finsupp.sum_zero_index]
  mul_zero f := by simp [mul_def]
  mul_assoc f g h := by
    have hzm (a : FreeRightPerm R X) : (0 : FreeRightPerm R X) * a = 0 := by
      rw [mul_def, Finsupp.sum_zero_index]
    have hmz (a : FreeRightPerm R X) : a * (0 : FreeRightPerm R X) = 0 := by simp [mul_def]
    have ham (a b c : FreeRightPerm R X) : (a + b) * c = a * c + b * c := by
      rw [mul_def, mul_def, mul_def]
      refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun p r₁ r₁' ↦ ?_
      simp only [add_mul, Finsupp.single_add, Finsupp.sum_add]
    have hma (a b c : FreeRightPerm R X) : a * (b + c) = a * b + a * c := by
      rw [mul_def, mul_def, mul_def, ← Finsupp.sum_add]
      refine Finsupp.sum_congr fun p _ ↦ ?_
      refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun q r₂ r₂' ↦ ?_
      simp only [mul_add, Finsupp.single_add]
    induction f using Finsupp.induction_linear with
    | zero => simp [hzm]
    | add f₁ f₂ ih₁ ih₂ => simp only [ham, ih₁, ih₂]
    | single p r₁ =>
      induction g using Finsupp.induction_linear with
      | zero => simp [hzm, hmz]
      | add g₁ g₂ ih₁ ih₂ => simp only [hma, ham, ih₁, ih₂]
      | single q r₂ =>
        induction h using Finsupp.induction_linear with
        | zero => simp [hmz]
        | add h₁ h₂ ih₁ ih₂ => simp only [hma, ih₁, ih₂]
        | single s r₃ =>
          simp only [single_mul_single, Multiset.cons_add, add_assoc, mul_assoc]

instance instRightPermRing : RightPermRing (FreeRightPerm R X) where
  mul_right_comm' f g h := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ => simp only [add_mul, ih₁, ih₂]
    | single p r₁ =>
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g₁ g₂ ih₁ ih₂ => simp only [add_mul, mul_add, ih₁, ih₂]
      | single q r₂ =>
        induction h using Finsupp.induction_linear with
        | zero => simp
        | add h₁ h₂ ih₁ ih₂ => simp only [add_mul, mul_add, ih₁, ih₂]
        | single s r₃ =>
          simp only [single_mul_single, ← Multiset.cons_add, ← add_assoc]
          rw [add_right_comm p.2 (q.1 ::ₘ q.2) (s.1 ::ₘ s.2), mul_comm r₂ r₃]

instance instRightPermModule : RightPermModule R (FreeRightPerm R X) :=
  { smul_assoc := fun r f g ↦ by
      simp only [smul_eq_mul]
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add f₁ f₂ ih₁ ih₂ => simp only [smul_add, add_mul, ih₁, ih₂]
      | single p r₁ =>
        induction g using Finsupp.induction_linear with
        | zero => simp
        | add g₁ g₂ ih₁ ih₂ => simp only [mul_add, smul_add, ih₁, ih₂]
        | single q r₂ =>
          rw [Finsupp.smul_single, single_mul_single, single_mul_single, Finsupp.smul_single,
            smul_eq_mul, smul_eq_mul, mul_assoc]
    smul_comm := fun r f g ↦ by
      simp only [smul_eq_mul]
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add f₁ f₂ ih₁ ih₂ => simp only [smul_add, add_mul, ih₁, ih₂]
      | single p r₁ =>
        induction g using Finsupp.induction_linear with
        | zero => simp
        | add g₁ g₂ ih₁ ih₂ => simp only [smul_add, mul_add, ih₁, ih₂]
        | single q r₂ =>
          rw [Finsupp.smul_single, single_mul_single, single_mul_single, Finsupp.smul_single,
            smul_eq_mul, smul_eq_mul, mul_left_comm] }

end AlgebraStructure

section UniversalProperty

/-- The canonical embedding of a generator `x : X` into `FreeRightPerm R X`. -/
@[expose]
noncomputable def of (R : Type u) {X : Type v} [CommRing R] (x : X) : FreeRightPerm R X :=
  Finsupp.single (x, 0) 1

private def evalBasis {X : Type v} {A : Type w} [RightPermRing A] (f : X → A) :
    X × Multiset X → A
  | (x, m) => @Multiset.foldl A A (· * ·) ⟨RightPermRing.mul_right_comm⟩ (f x) (m.map f)

private lemma mul_multiset_foldl {A : Type w} [RightPermRing A] (a b : A) (s : Multiset A) :
    a * @Multiset.foldl A A (· * ·) ⟨RightPermRing.mul_right_comm⟩ b s =
      @Multiset.foldl A A (· * ·) ⟨RightPermRing.mul_right_comm⟩ (a * b) s := by
  induction s using Multiset.induction_on generalizing b with
  | empty => simp
  | cons c s ih => simp [ih, mul_assoc]

private lemma evalBasis_zero {X : Type v} {A : Type w} [RightPermRing A] (f : X → A) (x : X) :
    evalBasis f (x, 0) = f x := by
  simp [evalBasis]

private lemma evalBasis_mul {X : Type v} {A : Type w} [RightPermRing A] (f : X → A)
    (p q : X × Multiset X) :
    evalBasis f (p.1, p.2 + (q.1 ::ₘ q.2)) = evalBasis f p * evalBasis f q := by
  simp only [evalBasis, Multiset.map_add, Multiset.map_cons, Multiset.foldl_add,
    Multiset.foldl_cons]
  exact (mul_multiset_foldl _ (f q.1) (q.2.map f)).symm

private noncomputable def liftHom (R : Type u) {X : Type v} {A : Type w} [CommRing R]
    [RightPermRing A] [RightPermModule R A] (f : X → A) : FreeRightPerm R X →ₙₐ[R] A where
  toFun u := u.sum fun p r ↦ r • evalBasis f p
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) fun _ _ _ ↦ add_smul _ _ _
  map_smul' c u := by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ ih₁ ih₂ =>
      have hadd (w₁ w₂ : FreeRightPerm R X) :
          (w₁ + w₂).sum (fun p r ↦ r • evalBasis f p) =
            w₁.sum (fun p r ↦ r • evalBasis f p) + w₂.sum (fun p r ↦ r • evalBasis f p) :=
        Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) fun _ _ _ ↦ add_smul _ _ _
      rw [smul_add, hadd, hadd, ih₁, ih₂, smul_add]
    | single p r₁ =>
      rw [Finsupp.smul_single,
        Finsupp.sum_single_index (zero_smul R (evalBasis f p)),
        Finsupp.sum_single_index (zero_smul R (evalBasis f p)),
        smul_eq_mul, mul_smul]
      rfl
  map_mul' u v := by
    have hadd (w₁ w₂ : FreeRightPerm R X) :
        (w₁ + w₂).sum (fun p r ↦ r • evalBasis f p) =
          w₁.sum (fun p r ↦ r • evalBasis f p) + w₂.sum (fun p r ↦ r • evalBasis f p) :=
      Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) fun _ _ _ ↦ add_smul _ _ _
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ ih₁ ih₂ => rw [add_mul, hadd, hadd, ih₁, ih₂, add_mul]
    | single p r₁ =>
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v₁ v₂ ih₁ ih₂ => rw [mul_add, hadd, hadd, ih₁, ih₂, mul_add]
      | single q r₂ =>
        rw [single_mul_single,
          Finsupp.sum_single_index (zero_smul R (evalBasis f _)),
          Finsupp.sum_single_index (zero_smul R (evalBasis f p)),
          Finsupp.sum_single_index (zero_smul R (evalBasis f q)),
          evalBasis_mul, smul_mul_assoc, mul_smul_comm, mul_smul]

private lemma single_eq_foldl_aux {R : Type u} {X : Type v} [CommRing R]
    (x : X) (m₀ m : Multiset X) :
    (Finsupp.single (x, m₀ + m) 1 : FreeRightPerm R X) =
      @Multiset.foldl (FreeRightPerm R X) (FreeRightPerm R X) (· * ·)
        ⟨RightPermRing.mul_right_comm⟩ (Finsupp.single (x, m₀) 1) (m.map (of R)) := by
  induction m using Multiset.induction_on generalizing m₀ with
  | empty => simp
  | cons y m ih =>
    rw [Multiset.map_cons, Multiset.foldl_cons]
    have hmul : (Finsupp.single (x, m₀) 1 : FreeRightPerm R X) * of R y =
        Finsupp.single (x, m₀ + (y ::ₘ 0)) 1 := by
      simp [of, single_mul_single]
    rw [hmul, ← ih (m₀ + (y ::ₘ 0)), add_assoc]
    rfl

private lemma single_eq_foldl {R : Type u} {X : Type v} [CommRing R] (x : X) (m : Multiset X) :
    (Finsupp.single (x, m) 1 : FreeRightPerm R X) =
      @Multiset.foldl (FreeRightPerm R X) (FreeRightPerm R X) (· * ·)
        ⟨RightPermRing.mul_right_comm⟩ (of R x) (m.map (of R)) := by
  simpa [of] using single_eq_foldl_aux (R := R) x 0 m

/-- Universal property of `FreeRightPerm R X`: maps `X → A` into any right Perm `R`-algebra `A`
correspond bijectively to non-unital `R`-algebra homomorphisms `FreeRightPerm R X →ₙₐ[R] A`. -/
noncomputable def lift (R : Type u) {X : Type v} {A : Type w} [CommRing R]
    [RightPermRing A] [RightPermModule R A] :
    (X → A) ≃ (FreeRightPerm R X →ₙₐ[R] A) where
  toFun := liftHom R
  invFun F x := F (of R x)
  left_inv f := by
    ext x
    simp [liftHom, of, evalBasis_zero]
  right_inv F := by
    ext u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | single p r =>
      rcases p with ⟨x, m⟩
      have h1 : (Finsupp.single (x, m) r : FreeRightPerm R X) =
          r • Finsupp.single (x, m) (1 : R) := by
        simp
      have hlhs : liftHom R (fun y ↦ F (of R y)) (Finsupp.single (x, m) r) =
          r • evalBasis (fun y ↦ F (of R y)) (x, m) := by
        dsimp [liftHom]
        exact Finsupp.sum_single_index (zero_smul R (evalBasis (fun y ↦ F (of R y)) (x, m)))
      have hfold : ∀ (b : FreeRightPerm R X) (s : Multiset X),
          F (@Multiset.foldl (FreeRightPerm R X) (FreeRightPerm R X) (· * ·)
            ⟨RightPermRing.mul_right_comm⟩ b (s.map (of R))) =
          @Multiset.foldl A A (· * ·) ⟨RightPermRing.mul_right_comm⟩
            (F b) (s.map fun y ↦ F (of R y)) := by
        intro b s
        induction s using Multiset.induction_on generalizing b with
        | empty => simp
        | cons y s ih => simp [ih, map_mul]
      rw [hlhs, h1, map_smul, single_eq_foldl, hfold]
      rfl

/-- Evaluating `lift R f` on a generator `of R x` recovers `f x`. -/
@[simp]
theorem lift_of_apply {R : Type u} {X : Type v} {A : Type w} [CommRing R]
    [RightPermRing A] [RightPermModule R A] (f : X → A) (x : X) :
    lift R f (of R x) = f x :=
  congrFun ((lift R).left_inv f) x

/-- Lifting the restriction of an algebra homomorphism to generators recovers it. -/
@[simp]
theorem lift_comp_of {R : Type u} {X : Type v} {A : Type w} [CommRing R]
    [RightPermRing A] [RightPermModule R A] (F : FreeRightPerm R X →ₙₐ[R] A) :
    lift R (F ∘ of R) = F :=
  (lift R).apply_symm_apply F

/-- Uniqueness characterization of `FreeRightPerm.lift`. -/
theorem lift_unique {R : Type u} {X : Type v} {A : Type w} [CommRing R]
    [RightPermRing A] [RightPermModule R A] (f : X → A) (F : FreeRightPerm R X →ₙₐ[R] A) :
    F ∘ of R = f ↔ F = lift R f :=
  (lift R).symm_apply_eq

/-- Two algebra homomorphisms out of `FreeRightPerm R X` agree if they agree on generators. -/
@[ext]
theorem hom_ext {R : Type u} {X : Type v} {A : Type w} [CommRing R]
    [RightPermRing A] [RightPermModule R A] {F₁ F₂ : FreeRightPerm R X →ₙₐ[R] A}
    (h : ∀ x, F₁ (of R x) = F₂ (of R x)) : F₁ = F₂ :=
  (lift R).symm.injective (funext h)

end UniversalProperty

section Monomials

private lemma foldl_of_eq_aux {R : Type u} {X : Type v} [CommRing R]
    (x₀ : X) (m : Multiset X) (xs : List X) :
    (xs.map (of R)).foldl (· * ·) (Finsupp.single (x₀, m) 1) =
      Finsupp.single (x₀, m + ↑xs) 1 := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, of, single_mul_single, mul_one]
    rw [ih (m + (x ::ₘ 0)), add_assoc]
    rfl

/-- Left-folded product of generators `of R` in `FreeRightPerm R X` evaluates to the basis
element indexed by the head generator and the multiset of remaining generators. -/
theorem foldl_of_eq {R : Type u} {X : Type v} [CommRing R] (x₀ : X) (xs : List X) :
    (xs.map (of R)).foldl (· * ·) (of R x₀) = Finsupp.single (x₀, ↑xs) 1 := by
  simpa [of] using foldl_of_eq_aux (R := R) x₀ 0 xs

/-- Evaluating the left-folded product of `u` starting at the unique index `r` where `u r = of R x`
(with all other entries equal to `of R y`) yields the basis element `(x, Multiset.replicate n y)`.
-/
theorem foldl_two_gen_eq {R : Type u} {X : Type v} [CommRing R]
    {x y : X} {n : ℕ} {r : Fin (n + 1)} {u : Fin (n + 1) → FreeRightPerm R X}
    (hu : ∀ s, u s = if s = r then of R x else of R y) :
    (List.ofFn (r.removeNth u)).foldl (· * ·) (u r) =
      Finsupp.single (x, Multiset.replicate n y) 1 := by
  have hur : u r = of R x := by simp [hu]
  have hrem : r.removeNth u = fun _ : Fin n ↦ of R y := by
    ext i
    simp [Fin.removeNth_apply, hu, Fin.succAbove_ne]
  rw [hur, hrem]
  have hlist : List.ofFn (fun _ : Fin n ↦ of R y) = (List.replicate n y).map (of R) := by
    simp [List.ofFn_const]
  rw [hlist, foldl_of_eq, Multiset.coe_replicate]

/-- Evaluating the left-folded product of `u` starting at any index `r' ≠ r` where `u r = of R x`
and all other entries equal `of R y` (with `x ≠ y`) has zero coefficient at
`(x, Multiset.replicate n y)`. -/
theorem foldl_two_gen_ne {R : Type u} {X : Type v} [CommRing R]
    {x y : X} (hxy : x ≠ y) {n : ℕ} {r r' : Fin (n + 1)}
    {u : Fin (n + 1) → FreeRightPerm R X}
    (hu : ∀ s, u s = if s = r then of R x else of R y) (hr' : r' ≠ r) :
    ((List.ofFn (r'.removeNth u)).foldl (· * ·) (u r'))
      (x, Multiset.replicate n y) = 0 := by
  have hur' : u r' = of R y := by simp [hu, hr']
  let g : Fin n → X := fun i ↦ if r'.succAbove i = r then x else y
  have hrem : r'.removeNth u = of R ∘ g := by
    ext i
    simp only [Fin.removeNth_apply, hu, g, Function.comp_apply]
    split_ifs <;> rfl
  rw [hur', hrem, ← List.map_ofFn, foldl_of_eq]
  exact Finsupp.single_eq_of_ne fun h ↦ hxy (congrArg Prod.fst h)

/-- The free right Perm algebra over a nontrivial ring on a nonempty type is nontrivial. -/
theorem nontrivial_of_nonempty (R : Type u) (X : Type v) [CommRing R] [Nontrivial R]
    [Nonempty X] : Nontrivial (FreeRightPerm R X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨⟨of R x, 0, fun h ↦ ?_⟩⟩
  have h1 := DFunLike.congr_fun h (x, 0)
  simp [of] at h1

/-- When both the base ring `R` and the generating type `X` are nontrivial, `FreeRightPerm R X` is
not commutative. -/
theorem exists_mul_ne (R : Type u) (X : Type v) [CommRing R] [Nontrivial R] [Nontrivial X] :
    ∃ a b : FreeRightPerm R X, a * b ≠ b * a := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  refine ⟨of R x, of R y, fun h ↦ ?_⟩
  have h1 := DFunLike.congr_fun h (x, (y ::ₘ 0))
  have hl : (of R x * of R y) (x, (y ::ₘ 0)) = 1 := by
    simp [of, single_mul_single]
  have hr : (of R y * of R x) (x, (y ::ₘ 0)) = 0 := by
    simp only [of, single_mul_single, zero_add, mul_one]
    exact Finsupp.single_eq_of_ne fun h' ↦ hxy (congrArg Prod.fst h')
  rw [hl, hr] at h1
  exact one_ne_zero h1

end Monomials

end FreeRightPerm
