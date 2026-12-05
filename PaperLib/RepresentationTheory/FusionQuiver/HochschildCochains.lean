module

public import PaperLib.RingTheory.Homological.HochschildCohomology.BimoduleCohomology
public import Mathlib.Algebra.BigOperators.Fin
public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.Algebra.Ring.NegOnePow
public import TauCeti.Data.Fin.Tuple.Basic
public import TauCeti.RingTheory.HochschildCohomology.Coboundary

/-!
# Algebra Hochschild Cochains, Brace Operations, and Pre-Lie Homotopy

For any commutative ring `R` and associative unital `R`-algebra `A`, this module develops the
cochain operations on `C^p(A, A) = MultilinearMap R (Fin p → A) A` compatible with
`PaperLib.HochschildCohomology.BimoduleCohomology R A A` from
`PaperLib.RingTheory.Homological.HochschildCohomology.BimoduleCohomology`: the associative
unital cochain cup product, Gerstenhaber's slot-wise brace insertion `∘_i`, pre-Lie circle product
`∘`, `2`-brace `x{y, z}`, Gerstenhaber and Koszul-normalized cochain brackets, the graded right
pre-Lie identity, the graded Jacobi identity, and the brace homotopy and differential compatibility
identities under standard Lean axioms.

## Main declarations

* `Hochschild.algebraHochschildCochains`, `Hochschild.algebraHochschildCast`,
  `Hochschild.algebraHochschildCoboundary`, `Hochschild.bimoduleCohomologyCast`,
  `Hochschild.algebraHochschildCochainsZeroEquiv`.
* `Hochschild.hochschildCup`, `Hochschild.hochschildCupLinear`, `Hochschild.hochschildCupUnit`,
  `Hochschild.hochschildCup_assoc`, `Hochschild.hochschildCup_one_left`,
  `Hochschild.hochschildCup_one_right`.
* `Hochschild.hochschildBraceTuple`, `Hochschild.hochschildBraceSlice`,
  `Hochschild.hochschildBraceAt`, `Hochschild.hochschildBraceAtLinear`,
  `Hochschild.hochschildCircle`, `Hochschild.hochschildCircleLinear`,
  `Hochschild.hochschildTwoBrace`, `Hochschild.hochschildGerstenhaberBracket`,
  `Hochschild.koszulGerstenhaberBracket`, `Hochschild.hochschildMul`.
* `Hochschild.hochschildCircle_assoc_sub_eq_twoBrace_add`, `Hochschild.hochschildCircle_preLie`,
  `Hochschild.hochschildGerstenhaberBracket_jacobi`,
  `Hochschild.koszulGerstenhaberBracket_jacobi`,
  `Hochschild.algebraHochschildCoboundary_eq_circle_mul`,
  `Hochschild.algebraHochschildCoboundary_hochschildCircle`.
-/

public section
noncomputable section

open PaperLib.HochschildCohomology MulOpposite TauCeti
open scoped BigOperators

namespace Hochschild
universe u v

/-! ### 1. Algebra Hochschild cochains, degree reindexing, and low-degree formulas -/

section AlgebraHochschild
variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A]

/-- Degree-`p` algebra Hochschild cochains `C^p(A, A) = MultilinearMap R (Fin p → A) A`. -/
abbrev algebraHochschildCochains (p : ℕ) : Type v :=
  MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ A) A

/-- Reindexing equivalence `C^m(A, A) ≃ₗ[R] C^n(A, A)` along `h : m = n`. -/
def algebraHochschildCast {m n : ℕ} (h : m = n) :
    algebraHochschildCochains R A m ≃ₗ[R] algebraHochschildCochains R A n where
  toFun f := f.domDomCongr (finCongr h)
  invFun g := g.domDomCongr (finCongr h.symm)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := by subst h; ext; rfl
  right_inv _ := by subst h; ext; rfl

@[simp, grind =] theorem algebraHochschildCast_apply {m n : ℕ} (h : m = n)
    (f : algebraHochschildCochains R A m) (a : Fin n → A) :
    algebraHochschildCast R A h f a = f (fun i ↦ a (finCongr h i)) := by subst h; rfl

@[simp] theorem algebraHochschildCast_refl {m : ℕ} (f : algebraHochschildCochains R A m) :
    algebraHochschildCast R A rfl f = f := by ext a; rfl

@[simp] theorem algebraHochschildCast_trans {m n k : ℕ} (h₁ : m = n) (h₂ : n = k)
    (f : algebraHochschildCochains R A m) :
    algebraHochschildCast R A h₂ (algebraHochschildCast R A h₁ f) =
      algebraHochschildCast R A (h₁.trans h₂) f := by subst h₁; subst h₂; rfl

/-- `algebraHochschildCast` commutes with `ℤˣ`-scalar multiplication. -/
theorem algebraHochschildCast_units_smul {m n : ℕ} (h : m = n) (c : ℤˣ)
    (f : algebraHochschildCochains R A m) :
    algebraHochschildCast R A h (c • f) = c • algebraHochschildCast R A h f := by
  rw [Units.smul_def, Units.smul_def, map_zsmul]

/-- Bimodule Hochschild coboundary `δ_p : C^p(A, A) →ₗ[R] C^{p+1}(A, A)`. -/
def algebraHochschildCoboundary (p : ℕ) :
    algebraHochschildCochains R A p →ₗ[R] algebraHochschildCochains R A (p + 1) :=
  hochschildBimoduleCoboundary R A A p

theorem algebraHochschildCoboundary_def (p : ℕ) :
    algebraHochschildCoboundary R A p = hochschildBimoduleCoboundary R A A p := (rfl)

@[simp] theorem algebraHochschildCoboundary_comp_self (p : ℕ) :
    algebraHochschildCoboundary R A (p + 1) ∘ₗ algebraHochschildCoboundary R A p = 0 :=
  hochschildBimoduleCoboundary_comp_hochschildBimoduleCoboundary

@[simp] theorem algebraHochschildCoboundary_apply_self {p : ℕ}
    (f : algebraHochschildCochains R A p) :
    algebraHochschildCoboundary R A (p + 1) (algebraHochschildCoboundary R A p f) = 0 :=
  hochschildBimoduleCoboundary_hochschildBimoduleCoboundary f

/-- `algebraHochschildCast` intertwines the Hochschild coboundary across equal degrees. -/
theorem algebraHochschildCast_coboundary {m n : ℕ} (h : m = n)
    (f : algebraHochschildCochains R A m) :
    algebraHochschildCast R A (by omega : m + 1 = n + 1) (algebraHochschildCoboundary R A m f) =
      algebraHochschildCoboundary R A n (algebraHochschildCast R A h f) := by subst h; simp

/-- Explicit alternating face formula for `δ_p f` on a `(p + 1)`-tuple `a`. -/
theorem algebraHochschildCoboundary_apply_explicit {p : ℕ}
    (f : algebraHochschildCochains R A p) (a : Fin (p + 1) → A) :
    algebraHochschildCoboundary R A p f a =
      a 0 * f (Fin.tail a) +
        ∑ j : Fin p, (-1 : ℤ) ^ ((j : ℕ) + 1) • f (Fin.contractNth j.castSucc (· * ·) a) +
          (-1 : ℤ) ^ (p + 1) • (f (Fin.init a) * a (Fin.last p)) := by
  simpa [algebraHochschildCoboundary_def, smul_eq_mul, op_smul_eq_mul] using
    hochschildBimoduleCoboundary_apply_eq_add_sum_add (R := R) (A := A) (M := A) f a

/-- Explicit commutator formula for the degree-`0` Hochschild coboundary `(δ_0 g)(a_0)`. -/
theorem algebraHochschildCoboundary_zero_apply (g : algebraHochschildCochains R A 0)
    (a : Fin 1 → A) :
    algebraHochschildCoboundary R A 0 g a = a 0 * g default - g default * a 0 := by
  have hc : g = MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) (g default) := by
    ext b; exact congrArg g (Subsingleton.elim b default)
  rw [hc, algebraHochschildCoboundary_def, hochschildBimoduleCoboundary_constOfIsEmpty,
    smul_eq_mul, op_smul_eq_mul]; rfl

/-- Reindexing along `h : m = n` preserves
`PaperLib.HochschildCohomology.BimoduleCocycles R A A`. -/
theorem algebraHochschildCast_mem_bimoduleCocycles {m n : ℕ} (h : m = n)
    {f : algebraHochschildCochains R A m} (hf : f ∈ BimoduleCocycles R A A m) :
    algebraHochschildCast R A h f ∈ BimoduleCocycles R A A n := by subst h; exact hf

/-- Reindexing along `h : m = n` preserves
`PaperLib.HochschildCohomology.BimoduleCoboundaries R A A`. -/
theorem algebraHochschildCast_mem_bimoduleCoboundaries {m n : ℕ} (h : m = n)
    {f : algebraHochschildCochains R A m} (hf : f ∈ BimoduleCoboundaries R A A m) :
    algebraHochschildCast R A h f ∈ BimoduleCoboundaries R A A n := by subst h; exact hf

/-- Reindexing equivalence `BimoduleCohomology R A A m ≃ₗ[R] BimoduleCohomology R A A n`
along `h : m = n`. -/
def bimoduleCohomologyCast {m n : ℕ} (h : m = n) :
    BimoduleCohomology R A A m ≃ₗ[R] BimoduleCohomology R A A n := by
  subst h; exact LinearEquiv.refl R _

@[simp] theorem bimoduleCohomologyCast_refl {m : ℕ} (x : BimoduleCohomology R A A m) :
    bimoduleCohomologyCast R A rfl x = x := (rfl)

@[simp] theorem bimoduleCohomologyCast_trans {m n k : ℕ} (h₁ : m = n) (h₂ : n = k)
    (x : BimoduleCohomology R A A m) :
    bimoduleCohomologyCast R A h₂ (bimoduleCohomologyCast R A h₁ x) =
      bimoduleCohomologyCast R A (h₁.trans h₂) x := by subst h₁; subst h₂; rfl

@[simp] theorem bimoduleCohomologyCast_mk {m n : ℕ} (h : m = n)
    (z : BimoduleCocycles R A A m) :
    bimoduleCohomologyCast R A h (BimoduleCohomology.mk R A A m z) =
      BimoduleCohomology.mk R A A n
        ⟨algebraHochschildCast R A h z.1,
          algebraHochschildCast_mem_bimoduleCocycles R A h z.2⟩ := by
  subst h; rfl

/-- Canonical `R`-linear isomorphism `C^0(A, A) ≃ₗ[R] A`. -/
def algebraHochschildCochainsZeroEquiv : algebraHochschildCochains R A 0 ≃ₗ[R] A where
  toFun f := f default
  invFun x := MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) x
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv f := by ext b; exact congrArg f (Subsingleton.elim default b)
  right_inv _ := rfl

@[simp, grind =] theorem algebraHochschildCochainsZeroEquiv_apply
    (f : algebraHochschildCochains R A 0) : algebraHochschildCochainsZeroEquiv R A f = f default :=
  (rfl)

@[simp, grind =] theorem algebraHochschildCochainsZeroEquiv_symm_apply (x : A) (b : Fin 0 → A) :
    (algebraHochschildCochainsZeroEquiv R A).symm x b = x := (rfl)

/-- Every central element `c ∈ Z(A)` defines a Hochschild `0`-cocycle in `BimoduleCocycles`. -/
theorem algebraHochschildCochainsZeroEquiv_symm_mem_cocycles (c : Subalgebra.center R A) :
    (algebraHochschildCochainsZeroEquiv R A).symm c.1 ∈ BimoduleCocycles R A A 0 := by
  rw [mem_bimoduleCocycles_iff, algebraHochschildCochainsZeroEquiv]
  exact (hochschildBimoduleCoboundary_constOfIsEmpty_eq_zero_iff c.1).2 fun a ↦ by
    simpa [smul_eq_mul, op_smul_eq_mul] using Subalgebra.mem_center_iff.1 c.2 a

/-! ### 2. Cochain cup product, brace insertion, pre-Lie circle, and brackets -/

variable {R A}
omit [CommRing R] [Ring A] [Algebra R A] in
private theorem cup_update {p q : ℕ} (a : Fin (p + q) → A) (v : A) :
    (∀ i₀ : Fin p,
      (fun i ↦ Function.update a (Fin.castAdd q i₀) v (Fin.castAdd q i)) =
        Function.update (fun i ↦ a (Fin.castAdd q i)) i₀ v ∧
      (fun j ↦ Function.update a (Fin.castAdd q i₀) v (Fin.natAdd p j)) =
        fun j ↦ a (Fin.natAdd p j)) ∧
    (∀ j₀ : Fin q,
      (fun i ↦ Function.update a (Fin.natAdd p j₀) v (Fin.castAdd q i)) =
        (fun i ↦ a (Fin.castAdd q i)) ∧
      (fun j ↦ Function.update a (Fin.natAdd p j₀) v (Fin.natAdd p j)) =
        Function.update (fun j ↦ a (Fin.natAdd p j)) j₀ v) := by
  refine ⟨fun i₀ ↦ ⟨funext fun i ↦ ?_,
      funext fun j ↦ Function.update_of_ne (by simp [Fin.ext_iff]; omega) _ _⟩,
    fun j₀ ↦ ⟨funext fun i ↦ Function.update_of_ne (by simp [Fin.ext_iff]; omega) _ _,
      funext fun j ↦ ?_⟩⟩
  · rcases eq_or_ne i i₀ with rfl | h; · simp
    rw [Function.update_of_ne ((Fin.castAdd_injective p q).ne h), Function.update_of_ne h]
  · rcases eq_or_ne j j₀ with rfl | h; · simp
    rw [Function.update_of_ne ((Fin.natAdd_injective q p).ne h), Function.update_of_ne h]

/-- Cochain cup product `f ⌣ g ∈ C^{p+q}(A, A)` for `f ∈ C^p(A, A)` and `g ∈ C^q(A, A)`. -/
def hochschildCup {p q : ℕ} (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) : algebraHochschildCochains R A (p + q) :=
  MultilinearMap.mk'
    (fun a ↦ f (fun i ↦ a (Fin.castAdd q i)) * g (fun j ↦ a (Fin.natAdd p j)))
    (fun a k x y ↦ Fin.addCases
      (fun i₀ ↦ by simp only [((cup_update a _).1 i₀).1, ((cup_update a _).1 i₀).2,
        f.map_update_add, add_mul])
      (fun j₀ ↦ by simp only [((cup_update a _).2 j₀).1, ((cup_update a _).2 j₀).2,
        g.map_update_add, mul_add]) k)
    (fun a k r x ↦ Fin.addCases
      (fun i₀ ↦ by simp only [((cup_update a _).1 i₀).1, ((cup_update a _).1 i₀).2,
        f.map_update_smul, smul_mul_assoc])
      (fun j₀ ↦ by simp only [((cup_update a _).2 j₀).1, ((cup_update a _).2 j₀).2,
        g.map_update_smul, mul_smul_comm]) k)

@[simp, grind =] theorem hochschildCup_apply {p q : ℕ} (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) (a : Fin (p + q) → A) :
    hochschildCup f g a = f (fun i ↦ a (Fin.castAdd q i)) * g (fun j ↦ a (Fin.natAdd p j)) :=
  (rfl)

@[simp] theorem zero_hochschildCup {p q : ℕ} (g : algebraHochschildCochains R A q) :
    hochschildCup (0 : algebraHochschildCochains R A p) g = 0 := by ext a; simp

@[simp] theorem hochschildCup_zero {p q : ℕ} (f : algebraHochschildCochains R A p) :
    hochschildCup f (0 : algebraHochschildCochains R A q) = 0 := by ext a; simp

variable (R A) in
/-- Bilinear cup product `C^p(A, A) →ₗ[R] C^q(A, A) →ₗ[R] C^{p+q}(A, A)`. -/
def hochschildCupLinear (p q : ℕ) :
    algebraHochschildCochains R A p →ₗ[R]
      algebraHochschildCochains R A q →ₗ[R] algebraHochschildCochains R A (p + q) :=
  LinearMap.mk₂ R hochschildCup (fun _ _ _ ↦ by ext a; simp [add_mul]) (fun _ _ _ ↦ by ext a; simp)
    (fun _ _ _ ↦ by ext a; simp [mul_add]) (fun _ _ _ ↦ by ext a; simp)

@[simp, grind =] theorem hochschildCupLinear_apply {p q : ℕ} (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) : hochschildCupLinear R A p q f g = hochschildCup f g :=
  (rfl)

variable (R A) in
/-- Unit `0`-cochain `1_A ∈ C^0(A, A)` for the Hochschild cup product. -/
def hochschildCupUnit : algebraHochschildCochains R A 0 :=
  MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) 1

@[simp, grind =] theorem hochschildCupUnit_apply (a : Fin 0 → A) : hochschildCupUnit R A a = 1 :=
  (rfl)

variable (R A) in
/-- `1_A ∈ C^0(A, A)` is a Hochschild `0`-cocycle in `BimoduleCocycles R A A 0`. -/
theorem hochschildCupUnit_mem_cocycles :
    hochschildCupUnit R A ∈ BimoduleCocycles R A A 0 := by
  rw [mem_bimoduleCocycles_iff, hochschildCupUnit,
    hochschildBimoduleCoboundary_constOfIsEmpty_eq_zero_iff]
  exact fun _ ↦ by simp [smul_eq_mul]

/-- Associativity of the cochain cup product. -/
theorem hochschildCup_assoc {p q r : ℕ} (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) (h : algebraHochschildCochains R A r) :
    hochschildCup (hochschildCup f g) h =
      algebraHochschildCast R A (Nat.add_assoc p q r).symm
        (hochschildCup f (hochschildCup g h)) := by
  ext a; simp only [hochschildCup_apply, algebraHochschildCast_apply, mul_assoc]
  exact congrArg₂ (· * ·) (congrArg f (funext fun _ ↦ congrArg a (Fin.ext (by simp))))
    (congrArg₂ (· * ·) (congrArg g (funext fun _ ↦ congrArg a (Fin.ext (by simp))))
      (congrArg h (funext fun _ ↦ congrArg a (Fin.ext (by simp [Nat.add_assoc])))))

theorem hochschildCup_one_left {p : ℕ} (f : algebraHochschildCochains R A p) :
    algebraHochschildCast R A (Nat.zero_add p) (hochschildCup (hochschildCupUnit R A) f) = f := by
  ext a; simp only [algebraHochschildCast_apply, hochschildCup_apply, hochschildCupUnit_apply,
    one_mul]
  exact congrArg f (funext fun _ ↦ congrArg a (Fin.ext (by simp)))

theorem hochschildCup_one_right {p : ℕ} (f : algebraHochschildCochains R A p) :
    algebraHochschildCast R A (Nat.add_zero p) (hochschildCup f (hochschildCupUnit R A)) = f := by
  ext a; simp only [algebraHochschildCast_apply, hochschildCup_apply, hochschildCupUnit_apply,
    mul_one]
  exact congrArg f (funext fun _ ↦ congrArg a (Fin.ext (by simp)))

/-- Tuple obtained by inserting `y` at slot `i : Fin p` and shifting later entries of `a` by `q`. -/
def hochschildBraceTuple {p q : ℕ} (i : Fin p) (y : A) (a : Fin (p + q - 1) → A) : Fin p → A :=
  fun k ↦
    if _ : (k : ℕ) < i then a ⟨k, by have := i.isLt; omega⟩
    else if _ : (k : ℕ) = i then y
    else a ⟨k - 1 + q, by have := k.isLt; have := i.isLt; omega⟩

/-- Contiguous length-`q` slice `(a_i, ..., a_{i+q-1})` starting at `i : Fin p`. -/
def hochschildBraceSlice {p : ℕ} (i : Fin p) (q : ℕ) (a : Fin (p + q - 1) → A) : Fin q → A :=
  fun j ↦ a ⟨i + j, by have := i.isLt; have := j.isLt; omega⟩

omit [CommRing R] [Ring A] [Algebra R A] in
@[simp, grind =] theorem hochschildBraceSlice_apply {p : ℕ} (i : Fin p) (q : ℕ)
    (a : Fin (p + q - 1) → A) (j : Fin q) :
    hochschildBraceSlice i q a j = a ⟨i + j, by have := i.isLt; have := j.isLt; omega⟩ := (rfl)

omit [CommRing R] [Ring A] [Algebra R A] in
/-- Evaluation of `hochschildBraceTuple` at an index strictly before the insertion slot `i`. -/
theorem hochschildBraceTuple_apply_of_lt {p q : ℕ} (i k : Fin p) (h : (k : ℕ) < i) (y : A)
    (a : Fin (p + q - 1) → A) :
    hochschildBraceTuple i y a k = a ⟨k, by have := i.isLt; omega⟩ := by
  simp [hochschildBraceTuple, h]

omit [CommRing R] [Ring A] [Algebra R A] in
/-- Evaluation of `hochschildBraceTuple` at the insertion slot `i`. -/
theorem hochschildBraceTuple_apply_of_eq {p q : ℕ} (i k : Fin p) (h : (k : ℕ) = i) (y : A)
    (a : Fin (p + q - 1) → A) : hochschildBraceTuple i y a k = y := by
  simp [hochschildBraceTuple, h]

omit [CommRing R] [Ring A] [Algebra R A] in
/-- Evaluation of `hochschildBraceTuple` at an index strictly after the insertion slot `i`. -/
theorem hochschildBraceTuple_apply_of_gt {p q : ℕ} (i k : Fin p) (h : (i : ℕ) < k) (y : A)
    (a : Fin (p + q - 1) → A) :
    hochschildBraceTuple i y a k = a ⟨k - 1 + q, by have := k.isLt; have := i.isLt; omega⟩ := by
  simp [hochschildBraceTuple, Nat.not_lt.2 h.le, ne_of_gt h]

omit [CommRing R] [Algebra R A] in
private theorem braceTuple_eq_update {p q : ℕ} (i : Fin p) (y : A) (a : Fin (p + q - 1) → A) :
    hochschildBraceTuple i y a = Function.update (hochschildBraceTuple i 0 a) i y := by
  ext k; rcases eq_or_ne k i with rfl | hne
  · simp [hochschildBraceTuple]
  · simp [hochschildBraceTuple, Function.update_of_ne hne, Fin.val_ne_of_ne hne]

private theorem brace_map_val_add {p q : ℕ} (i : Fin p) (f : algebraHochschildCochains R A p)
    (y₁ y₂ : A) (a : Fin (p + q - 1) → A) :
    f (hochschildBraceTuple i (y₁ + y₂) a) =
      f (hochschildBraceTuple i y₁ a) + f (hochschildBraceTuple i y₂ a) := by
  rw [braceTuple_eq_update i (y₁ + y₂) a, braceTuple_eq_update i y₁ a,
    braceTuple_eq_update i y₂ a, f.map_update_add]

private theorem brace_map_val_smul {p q : ℕ} (i : Fin p) (f : algebraHochschildCochains R A p)
    (c : R) (y : A) (a : Fin (p + q - 1) → A) :
    f (hochschildBraceTuple i (c • y) a) = c • f (hochschildBraceTuple i y a) := by
  rw [braceTuple_eq_update i (c • y) a, braceTuple_eq_update i y a, f.map_update_smul,
    RingHom.id_apply]

omit [CommRing R] [Ring A] [Algebra R A] in
private theorem brace_update {p q : ℕ} (i : Fin p) (r : Fin (p + q - 1))
    (a : Fin (p + q - 1) → A) :
    (∀ (hlt : (r : ℕ) < i) (v y : A),
      hochschildBraceSlice i q (Function.update a r v) = hochschildBraceSlice i q a ∧
      hochschildBraceTuple i y (Function.update a r v) =
        Function.update (hochschildBraceTuple i y a) ⟨r, by have := i.isLt; omega⟩ v) ∧
    (∀ (hge : ¬ (r : ℕ) < i) (hlt : (r : ℕ) < i + q) (v y : A),
      hochschildBraceSlice i q (Function.update a r v) =
        Function.update (hochschildBraceSlice i q a) ⟨r - i, by omega⟩ v ∧
      hochschildBraceTuple i y (Function.update a r v) = hochschildBraceTuple i y a) ∧
    (∀ (hge : ¬ (r : ℕ) < i + q) (v y : A),
      hochschildBraceSlice i q (Function.update a r v) = hochschildBraceSlice i q a ∧
      hochschildBraceTuple i y (Function.update a r v) =
        Function.update (hochschildBraceTuple i y a)
          ⟨r - q + 1, by have := r.isLt; have := i.isLt; omega⟩ v) := by
  refine ⟨fun hlt v y ↦ ⟨funext fun _ ↦ Function.update_of_ne (by simp [Fin.ext_iff]; omega) _ _,
      funext fun k ↦ ?_⟩,
    fun hge hlt v y ↦ ⟨funext fun j ↦ ?_, funext fun k ↦ ?_⟩,
    fun hge v y ↦ ⟨funext fun j ↦ Function.update_of_ne
        (by simp [Fin.ext_iff]; have := j.isLt; omega) _ _, funext fun k ↦ ?_⟩⟩
  · rcases eq_or_ne k ⟨r, by have := i.isLt; omega⟩ with rfl | hne
    · simp [hochschildBraceTuple, hlt]
    · rw [Function.update_of_ne hne]; simp only [hochschildBraceTuple]; split_ifs
      · exact Function.update_of_ne (by simp [Fin.ext_iff] at hne ⊢; omega) _ _
      · rfl
      · exact Function.update_of_ne (by simp [Fin.ext_iff]; omega) _ _
  · rcases eq_or_ne j ⟨r - i, by omega⟩ with rfl | hne
    · simp only [hochschildBraceSlice, Function.update_self]
      exact (congrArg (Function.update a r v) (Fin.ext (by simp; omega))).trans
        (Function.update_self r v a)
    · rw [Function.update_of_ne hne]
      exact Function.update_of_ne (by simp [Fin.ext_iff] at hne ⊢; omega) _ _
  · simp only [hochschildBraceTuple]; split_ifs
    · exact Function.update_of_ne (by simp [Fin.ext_iff]; omega) _ _
    · rfl
    · exact Function.update_of_ne (by simp [Fin.ext_iff]; omega) _ _
  · let r₁ : Fin p := ⟨r - q + 1, by have := r.isLt; have := i.isLt; omega⟩
    rcases eq_or_ne k r₁ with rfl | hne
    · rw [hochschildBraceTuple_apply_of_gt i r₁ (by dsimp [r₁]; omega), Function.update_self]
      have hidx : (⟨(r₁ : ℕ) - 1 + q, by have := r₁.isLt; have := i.isLt; omega⟩ :
          Fin (p + q - 1)) = r := Fin.ext (by simp [r₁]; omega)
      rw [hidx, Function.update_self]
    · rw [Function.update_of_ne hne]; simp only [hochschildBraceTuple]; split_ifs
      · exact Function.update_of_ne (by simp [Fin.ext_iff]; omega) _ _
      · rfl
      · exact Function.update_of_ne (by simp [Fin.ext_iff, r₁] at hne ⊢; omega) _ _

/-- Slot-`i` Gerstenhaber brace insertion `f ∘_i g ∈ C^{p+q-1}(A, A)`. -/
def hochschildBraceAt {p q : ℕ} (i : Fin p) (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) : algebraHochschildCochains R A (p + q - 1) :=
  MultilinearMap.mk' (fun a ↦ f (hochschildBraceTuple i (g (hochschildBraceSlice i q a)) a))
    (fun a r x y ↦ by
      by_cases hlt : (r : ℕ) < i
      · have h := (brace_update i r a).1 hlt
        simp only [(h _ 0).1, (h _ _).2, f.map_update_add]
      · by_cases hmid : (r : ℕ) < i + q
        · have h := (brace_update i r a).2.1 hlt hmid
          simp only [(h _ 0).1, (h _ _).2, g.map_update_add, brace_map_val_add]
        · have h := (brace_update i r a).2.2 hmid
          simp only [(h _ 0).1, (h _ _).2, f.map_update_add])
    (fun a r c x ↦ by
      by_cases hlt : (r : ℕ) < i
      · have h := (brace_update i r a).1 hlt
        simp only [(h _ 0).1, (h _ _).2, f.map_update_smul]
      · by_cases hmid : (r : ℕ) < i + q
        · have h := (brace_update i r a).2.1 hlt hmid
          simp only [(h _ 0).1, (h _ _).2, g.map_update_smul, brace_map_val_smul]
        · have h := (brace_update i r a).2.2 hmid
          simp only [(h _ 0).1, (h _ _).2, f.map_update_smul])

@[simp, grind =] theorem hochschildBraceAt_apply {p q : ℕ} (i : Fin p)
    (f : algebraHochschildCochains R A p) (g : algebraHochschildCochains R A q)
    (a : Fin (p + q - 1) → A) :
    hochschildBraceAt i f g a = f (hochschildBraceTuple i (g (hochschildBraceSlice i q a)) a) :=
  (rfl)

variable (R A) in
/-- Bilinear slot-`i` brace insertion `C^p(A, A) →ₗ[R] C^q(A, A) →ₗ[R] C^{p+q-1}(A, A)`. -/
def hochschildBraceAtLinear {p : ℕ} (i : Fin p) (q : ℕ) :
    algebraHochschildCochains R A p →ₗ[R]
      algebraHochschildCochains R A q →ₗ[R] algebraHochschildCochains R A (p + q - 1) :=
  LinearMap.mk₂ R (hochschildBraceAt i) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun f g₁ g₂ ↦ by ext a; exact brace_map_val_add i f (g₁ _) (g₂ _) a)
    (fun c f g ↦ by ext a; exact brace_map_val_smul i f c (g _) a)

@[simp, grind =] theorem hochschildBraceAtLinear_apply {p q : ℕ} (i : Fin p)
    (f : algebraHochschildCochains R A p) (g : algebraHochschildCochains R A q) :
    hochschildBraceAtLinear R A i q f g = hochschildBraceAt i f g := (rfl)

/-- Gerstenhaber pre-Lie circle product `f ∘ g = ∑_{i=0}^{p-1} (-1)^{i(q-1)} (f ∘_i g)`. -/
def hochschildCircle {p q : ℕ} (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) : algebraHochschildCochains R A (p + q - 1) :=
  ∑ i : Fin p, ((i : ℤ) * ((q : ℤ) - 1)).negOnePow • hochschildBraceAt i f g

theorem hochschildCircle_def {p q : ℕ} (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) :
    hochschildCircle f g =
      ∑ i : Fin p, ((i : ℤ) * ((q : ℤ) - 1)).negOnePow • hochschildBraceAt i f g := (rfl)

@[simp] theorem hochschildCircle_zero_left {q : ℕ} (f : algebraHochschildCochains R A 0)
    (g : algebraHochschildCochains R A q) : hochschildCircle f g = 0 := by simp [hochschildCircle]

variable (R A) in
/-- Bilinear pre-Lie circle product `C^p(A, A) →ₗ[R] C^q(A, A) →ₗ[R] C^{p+q-1}(A, A)`. -/
def hochschildCircleLinear (p q : ℕ) :
    algebraHochschildCochains R A p →ₗ[R]
      algebraHochschildCochains R A q →ₗ[R] algebraHochschildCochains R A (p + q - 1) :=
  ∑ i : Fin p, ((i : ℤ) * ((q : ℤ) - 1)).negOnePow • hochschildBraceAtLinear R A i q

@[simp, grind =] theorem hochschildCircleLinear_apply {p q : ℕ}
    (f : algebraHochschildCochains R A p) (g : algebraHochschildCochains R A q) :
    hochschildCircleLinear R A p q f g = hochschildCircle f g := by
  ext a; simp only [hochschildCircleLinear, hochschildCircle, LinearMap.sum_apply,
    sum_apply, smul_apply]; rfl

@[simp] theorem zero_hochschildCircle {p q : ℕ} (g : algebraHochschildCochains R A q) :
    hochschildCircle (0 : algebraHochschildCochains R A p) g = 0 := by
  simpa only [hochschildCircleLinear_apply, LinearMap.zero_apply] using
    congrArg (· g) (map_zero (hochschildCircleLinear R A p q))

@[simp] theorem hochschildCircle_zero {p q : ℕ} (f : algebraHochschildCochains R A p) :
    hochschildCircle f (0 : algebraHochschildCochains R A q) = 0 := by
  simpa only [hochschildCircleLinear_apply] using map_zero (hochschildCircleLinear R A p q f)

/-- `hochschildCircle` respects `ℤˣ`-scalar multiplication in its first argument. -/
theorem hochschildCircle_units_smul_left {p q : ℕ} (c : ℤˣ) (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) :
    hochschildCircle (c • f) g = c • hochschildCircle f g := by
  simp only [Units.smul_def, ← hochschildCircleLinear_apply, map_zsmul, LinearMap.smul_apply]

/-- `hochschildCircle` respects `ℤˣ`-scalar multiplication in its second argument. -/
theorem hochschildCircle_units_smul_right {p q : ℕ} (c : ℤˣ) (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) :
    hochschildCircle f (c • g) = c • hochschildCircle f g := by
  simp only [Units.smul_def, ← hochschildCircleLinear_apply, map_zsmul]

/-- Gerstenhaber's `2`-brace `x{y, z} ∈ C^{p+q+r-2}(A, A)` inserting `y` before `z` in `x`. -/
def hochschildTwoBrace {p q r : ℕ} (x : algebraHochschildCochains R A p)
    (y : algebraHochschildCochains R A q) (z : algebraHochschildCochains R A r) :
    algebraHochschildCochains R A (p + q - 1 + r - 1) :=
  ∑ i : Fin p, ∑ j : Fin p,
    if _ : (i : ℕ) < (j : ℕ) then
      ((i : ℤ) * ((q : ℤ) - 1) + ((j : ℤ) - 1 + (q : ℤ)) * ((r : ℤ) - 1)).negOnePow •
        hochschildBraceAt ⟨(j : ℕ) - 1 + q, by have := j.isLt; omega⟩
          (hochschildBraceAt i x y) z
    else 0

theorem hochschildTwoBrace_def {p q r : ℕ} (x : algebraHochschildCochains R A p)
    (y : algebraHochschildCochains R A q) (z : algebraHochschildCochains R A r) :
    hochschildTwoBrace x y z =
      ∑ i : Fin p, ∑ j : Fin p,
        if _ : (i : ℕ) < (j : ℕ) then
          ((i : ℤ) * ((q : ℤ) - 1) + ((j : ℤ) - 1 + (q : ℤ)) * ((r : ℤ) - 1)).negOnePow •
            hochschildBraceAt ⟨(j : ℕ) - 1 + q, by have := j.isLt; omega⟩
              (hochschildBraceAt i x y) z
        else 0 := (rfl)

/-- Gerstenhaber's cochain bracket `[f, g]_G = f ∘ g - (-1)^{(p-1)(q-1)} (g ∘ f)`. -/
def hochschildGerstenhaberBracket {p q : ℕ} (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) : algebraHochschildCochains R A (p + q - 1) :=
  hochschildCircle f g -
    (((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow •
      algebraHochschildCast R A (by omega) (hochschildCircle g f)

theorem hochschildGerstenhaberBracket_def {p q : ℕ} (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) :
    hochschildGerstenhaberBracket f g =
      hochschildCircle f g -
        (((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow •
          algebraHochschildCast R A (by omega) (hochschildCircle g f) := (rfl)

/-- Graded skew-symmetry of `hochschildGerstenhaberBracket`. -/
theorem hochschildGerstenhaberBracket_skew {p q : ℕ} (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) :
    algebraHochschildCast R A (by omega) (hochschildGerstenhaberBracket g f) =
      -((((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow • hochschildGerstenhaberBracket f g) := by
  simp only [hochschildGerstenhaberBracket, map_sub, algebraHochschildCast_units_smul,
    algebraHochschildCast_trans, algebraHochschildCast_refl, smul_sub, smul_smul,
    mul_comm ((q : ℤ) - 1), Int.units_mul_self, one_smul, neg_sub]

/-- Koszul left-Leibniz Gerstenhaber cochain bracket `{f, g}_G = (-1)^{(p-1)(q-1)} [f, g]_G`. -/
def koszulGerstenhaberBracket {p q : ℕ} (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) : algebraHochschildCochains R A (p + q - 1) :=
  (((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow • hochschildGerstenhaberBracket f g

theorem koszulGerstenhaberBracket_def {p q : ℕ} (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) :
    koszulGerstenhaberBracket f g =
      (((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow • hochschildGerstenhaberBracket f g := (rfl)

@[simp] theorem koszulGerstenhaberBracket_one_left {q : ℕ} (D : algebraHochschildCochains R A 1)
    (g : algebraHochschildCochains R A q) :
    koszulGerstenhaberBracket D g = hochschildGerstenhaberBracket D g := by
  simp [koszulGerstenhaberBracket]

@[simp] theorem koszulGerstenhaberBracket_one_right {p : ℕ} (f : algebraHochschildCochains R A p)
    (D : algebraHochschildCochains R A 1) :
    koszulGerstenhaberBracket f D = hochschildGerstenhaberBracket f D := by
  simp [koszulGerstenhaberBracket]

/-- Graded skew-symmetry of `koszulGerstenhaberBracket`. -/
theorem koszulGerstenhaberBracket_skew {p q : ℕ} (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) :
    algebraHochschildCast R A (by omega) (koszulGerstenhaberBracket g f) =
      -((((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow • koszulGerstenhaberBracket f g) := by
  rw [koszulGerstenhaberBracket, koszulGerstenhaberBracket, algebraHochschildCast_units_smul,
    hochschildGerstenhaberBracket_skew, mul_comm ((q : ℤ) - 1), smul_neg]

variable (R A) in
/-- Multiplication `2`-cochain `μ ∈ C^2(A, A)` sending `(a_0, a_1)` to `a_0 * a_1`. -/
def hochschildMul : algebraHochschildCochains R A 2 :=
  MultilinearMap.mk' (fun a ↦ a 0 * a 1)
    (fun _ i _ _ ↦ by fin_cases i <;> simp [add_mul, mul_add])
    (fun _ i _ _ ↦ by fin_cases i <;> simp)

@[simp, grind =] theorem hochschildMul_apply (a : Fin 2 → A) :
    hochschildMul R A a = a 0 * a 1 := (rfl)

/-! ### 3. Pre-Lie identity, graded Jacobi, and brace homotopy identities -/

private theorem neg_one_pow_nat_smul (n : ℕ) (x : A) :
    (-1 : ℤ) ^ n • x = (n : ℤ).negOnePow • x := by rw [Units.smul_def, Int.negOnePow_def]; simp

private theorem neg_negOnePow (k : ℤ) : -(k.negOnePow) = (k + 1).negOnePow := by
  rw [Int.negOnePow_add, Int.negOnePow_one, mul_neg_one]

private theorem negOnePow_eq_of_even {a b : ℤ} (k : ℤ) (h : a - b = 2 * k) :
    a.negOnePow = b.negOnePow := by rw [Int.negOnePow_eq_iff]; exact ⟨k, by omega⟩

private theorem circle_cast_left' {p p' q : ℕ} (hp : p = p') (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) :
    hochschildCircle (algebraHochschildCast R A hp f) g =
      algebraHochschildCast R A (by omega : p + q - 1 = p' + q - 1) (hochschildCircle f g) := by
  subst hp; simp

private theorem circle_cast_right' {p q q' : ℕ} (hq : q = q') (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) :
    hochschildCircle f (algebraHochschildCast R A hq g) =
      algebraHochschildCast R A (by omega : p + q - 1 = p + q' - 1) (hochschildCircle f g) := by
  subst hq; simp

private theorem circle_sub_left {p q : ℕ} (f₁ f₂ : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) :
    hochschildCircle (f₁ - f₂) g = hochschildCircle f₁ g - hochschildCircle f₂ g := by
  simpa only [hochschildCircleLinear_apply, LinearMap.sub_apply] using
    congrArg (· g) (map_sub (hochschildCircleLinear R A p q) f₁ f₂)

private theorem circle_sub_right {p q : ℕ} (f : algebraHochschildCochains R A p)
    (g₁ g₂ : algebraHochschildCochains R A q) :
    hochschildCircle f (g₁ - g₂) = hochschildCircle f g₁ - hochschildCircle f g₂ := by
  simpa only [hochschildCircleLinear_apply] using map_sub (hochschildCircleLinear R A p q f) g₁ g₂

/-- Parallel composition axiom for slot-wise brace insertions: when `k < i`,
`(f ∘_i g) ∘_k h = (f ∘_k h) ∘_{i - 1 + r} g`. -/
theorem hochschildBraceAt_comp_of_lt {p q r : ℕ} {i : Fin p} {k : Fin (p + q - 1)}
    (hki : (k : ℕ) < i) (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) (h : algebraHochschildCochains R A r) :
    hochschildBraceAt k (hochschildBraceAt i f g) h =
      algebraHochschildCast R A (by have := i.isLt; omega : p + r - 1 + q - 1 = p + q - 1 + r - 1)
        (hochschildBraceAt ⟨(i : ℕ) - 1 + r, by have := i.isLt; omega⟩
          (hochschildBraceAt ⟨k, by have := i.isLt; omega⟩ f h) g) := by
  let k' : Fin p := ⟨k, by have := i.isLt; omega⟩
  let i' : Fin (p + r - 1) := ⟨(i : ℕ) - 1 + r, by have := i.isLt; omega⟩
  ext a; simp only [hochschildBraceAt_apply, algebraHochschildCast_apply]
  refine congrArg f (funext fun t ↦ ?_)
  rcases lt_trichotomy t k' with htk | rfl | hkt
  · rw [hochschildBraceTuple_apply_of_lt i t (by have : (t : ℕ) < k := htk; omega),
      hochschildBraceTuple_apply_of_lt k _ htk, hochschildBraceTuple_apply_of_lt k' t htk,
      hochschildBraceTuple_apply_of_lt i' _ (by dsimp [i']; have : (t : ℕ) < k := htk; omega)]
    exact congrArg a (Fin.ext (by simp))
  · rw [hochschildBraceTuple_apply_of_lt i k' hki, hochschildBraceTuple_apply_of_eq k _ rfl,
      hochschildBraceTuple_apply_of_eq k' k' rfl]
    refine congrArg h (funext fun u ↦ ?_); simp only [hochschildBraceSlice_apply]
    rw [hochschildBraceTuple_apply_of_lt i' _ (by dsimp [i']; have := u.isLt; omega)]
    exact congrArg a (Fin.ext (by simp))
  · have hkt' : (k : ℕ) < t := hkt
    rcases lt_trichotomy t i with hti | rfl | hit
    · rw [hochschildBraceTuple_apply_of_lt i t hti, hochschildBraceTuple_apply_of_gt k _ hkt',
        hochschildBraceTuple_apply_of_gt k' t hkt',
        hochschildBraceTuple_apply_of_lt i' _ (by dsimp [i']; omega)]
      exact congrArg a (Fin.ext (by simp))
    · rw [hochschildBraceTuple_apply_of_eq t t rfl, hochschildBraceTuple_apply_of_gt k' t hkt',
        hochschildBraceTuple_apply_of_eq i' _ (by dsimp [i'])]
      refine congrArg g (funext fun j ↦ ?_); simp only [hochschildBraceSlice_apply]
      rw [hochschildBraceTuple_apply_of_gt k _ (by dsimp; omega)]
      exact congrArg a (Fin.ext (by simp; omega))
    · rw [hochschildBraceTuple_apply_of_gt i t hit,
        hochschildBraceTuple_apply_of_gt k _ (by dsimp; omega),
        hochschildBraceTuple_apply_of_gt k' t hkt',
        hochschildBraceTuple_apply_of_gt i' _ (by dsimp [i']; omega)]
      exact congrArg a (Fin.ext (by simp; omega))

/-- Sequential composition axiom for slot-wise brace insertions: when `i ≤ k < i + q`,
`(f ∘_i g) ∘_k h = f ∘_i (g ∘_{k - i} h)`. -/
theorem hochschildBraceAt_comp_of_le_lt {p q r : ℕ} {i : Fin p} {k : Fin (p + q - 1)}
    (hik1 : (i : ℕ) ≤ k) (hik2 : (k : ℕ) < i + q) (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) (h : algebraHochschildCochains R A r) :
    hochschildBraceAt k (hochschildBraceAt i f g) h =
      algebraHochschildCast R A
        (by have := i.isLt; omega : p + (q + r - 1) - 1 = p + q - 1 + r - 1)
        (hochschildBraceAt i f (hochschildBraceAt ⟨(k : ℕ) - i, by omega⟩ g h)) := by
  let m : Fin q := ⟨(k : ℕ) - i, by omega⟩
  ext a; simp only [hochschildBraceAt_apply, algebraHochschildCast_apply]
  refine congrArg f (funext fun t ↦ ?_)
  rcases lt_trichotomy t i with hti | rfl | hit
  · rw [hochschildBraceTuple_apply_of_lt i t hti,
      hochschildBraceTuple_apply_of_lt k _ (by dsimp; omega),
      hochschildBraceTuple_apply_of_lt i t hti]
    exact congrArg a (Fin.ext (by simp))
  · rw [hochschildBraceTuple_apply_of_eq t t rfl, hochschildBraceTuple_apply_of_eq t t rfl]
    refine congrArg g (funext fun j ↦ ?_); simp only [hochschildBraceSlice_apply]
    rcases lt_trichotomy j m with hjm | rfl | hmj
    · have hjm' : (j : ℕ) < (k : ℕ) - t := hjm
      rw [hochschildBraceTuple_apply_of_lt k _ (by dsimp; omega),
        hochschildBraceTuple_apply_of_lt m j hjm']
      exact congrArg a (Fin.ext (by simp))
    · rw [hochschildBraceTuple_apply_of_eq k _ (by dsimp [m]; omega),
        hochschildBraceTuple_apply_of_eq m m rfl]
      exact congrArg h (funext fun u ↦ congrArg a (Fin.ext (by simp; omega)))
    · have hmj' : (k : ℕ) - t < j := hmj
      rw [hochschildBraceTuple_apply_of_gt k _ (by dsimp; omega),
        hochschildBraceTuple_apply_of_gt m j hmj']
      exact congrArg a (Fin.ext (by simp; omega))
  · rw [hochschildBraceTuple_apply_of_gt i t hit,
      hochschildBraceTuple_apply_of_gt k _ (by dsimp; omega),
      hochschildBraceTuple_apply_of_gt i t hit]
    exact congrArg a (Fin.ext (by simp; omega))

private theorem sum_dite_fin_bij {M : Type*} [AddCommMonoid M] {m n : ℕ}
    {P : Fin m → Prop} [DecidablePred P] {Q : Fin n → Prop} [DecidablePred Q]
    (F : ∀ a : Fin m, P a → M) (G : ∀ b : Fin n, Q b → M)
    (toFun : ∀ a : Fin m, P a → Fin n) (invFun : ∀ b : Fin n, Q b → Fin m)
    (hQ : ∀ a ha, Q (toFun a ha)) (hP : ∀ b hb, P (invFun b hb))
    (hleft : ∀ a ha, invFun (toFun a ha) (hQ a ha) = a)
    (hright : ∀ b hb, toFun (invFun b hb) (hP b hb) = b)
    (heq : ∀ a ha, F a ha = G (toFun a ha) (hQ a ha)) :
    (∑ a : Fin m, if ha : P a then F a ha else 0) =
      ∑ b : Fin n, if hb : Q b then G b hb else 0 := by
  have h1 : (∑ a : Fin m, if ha : P a then F a ha else 0) =
      ∑ a ∈ Finset.univ.filter P, if ha : P a then F a ha else 0 :=
    (Finset.sum_filter_of_ne fun _ _ h ↦ by by_contra h'; exact h (dite_eq_right h')).symm
  have h2 : (∑ b : Fin n, if hb : Q b then G b hb else 0) =
      ∑ b ∈ Finset.univ.filter Q, if hb : Q b then G b hb else 0 :=
    (Finset.sum_filter_of_ne fun _ _ h ↦ by by_contra h'; exact h (dite_eq_right h')).symm
  rw [h1, h2]
  refine Finset.sum_bij (fun a ha ↦ toFun a (Finset.mem_filter.1 ha).2)
    (fun a ha ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ a (Finset.mem_filter.1 ha).2⟩)
    (fun a₁ ha₁ a₂ ha₂ h ↦ by
      rw [← hleft a₁ (Finset.mem_filter.1 ha₁).2, ← hleft a₂ (Finset.mem_filter.1 ha₂).2]; congr 1)
    (fun b hb ↦ ⟨invFun b (Finset.mem_filter.1 hb).2,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hP b (Finset.mem_filter.1 hb).2⟩,
      hright b (Finset.mem_filter.1 hb).2⟩)
    (fun a ha ↦ by
      have hp := (Finset.mem_filter.1 ha).2
      rw [dite_eq_left hp, dite_eq_left (hQ a hp)]; exact heq a hp)

/-- Gerstenhaber's associator decomposition into `2`-braces:
`(f ∘ g) ∘ h - f ∘ (g ∘ h) = f{g, h} + (-1)^{(q-1)(r-1)} f{h, g}` for `1 ≤ p` and `1 ≤ q + r`. -/
theorem hochschildCircle_assoc_sub_eq_twoBrace_add {p q r : ℕ} (hp : 1 ≤ p) (hqr : 1 ≤ q + r)
    (f : algebraHochschildCochains R A p) (g : algebraHochschildCochains R A q)
    (h : algebraHochschildCochains R A r) :
    hochschildCircle (hochschildCircle f g) h -
      algebraHochschildCast R A (by omega : p + (q + r - 1) - 1 = p + q - 1 + r - 1)
        (hochschildCircle f (hochschildCircle g h)) =
      hochschildTwoBrace f g h +
        (((q : ℤ) - 1) * ((r : ℤ) - 1)).negOnePow •
          algebraHochschildCast R A (by omega : p + r - 1 + q - 1 = p + q - 1 + r - 1)
            (hochschildTwoBrace f h g) := by
  have heq1 : p + (q + r - 1) - 1 = p + q - 1 + r - 1 := by omega
  have heq2 : p + r - 1 + q - 1 = p + q - 1 + r - 1 := by omega
  let T (i : Fin p) (k : Fin (p + q - 1)) : algebraHochschildCochains R A (p + q - 1 + r - 1) :=
    ((i : ℤ) * ((q : ℤ) - 1) + (k : ℤ) * ((r : ℤ) - 1)).negOnePow •
      hochschildBraceAt k (hochschildBraceAt i f g) h
  have hL : hochschildCircle (hochschildCircle f g) h =
      ∑ i : Fin p, ∑ k : Fin (p + q - 1), T i k := by
    conv_lhs =>
      rw [← hochschildCircleLinear_apply (hochschildCircle f g) h, hochschildCircle,
        map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hochschildCircleLinear_apply, hochschildCircle_units_smul_left, hochschildCircle,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [T, smul_smul, ← Int.negOnePow_add]
  have hsplit : ∀ i : Fin p, ∑ k : Fin (p + q - 1), T i k =
      (∑ k : Fin (p + q - 1), if _ : (k : ℕ) < i then T i k else 0) +
      (∑ k : Fin (p + q - 1), if _ : (i : ℕ) ≤ k ∧ (k : ℕ) < i + q then T i k else 0) +
      (∑ k : Fin (p + q - 1), if _ : (i : ℕ) + q ≤ k then T i k else 0) := fun i ↦ by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases c1 : (k : ℕ) < i
    · simp [c1, show ¬ ((i : ℕ) ≤ k ∧ (k : ℕ) < i + q) by omega,
        show ¬ ((i : ℕ) + q ≤ k) by omega]
    · by_cases c2 : (k : ℕ) < i + q
      · simp [c1, show (i : ℕ) ≤ k ∧ (k : ℕ) < i + q by omega, show ¬ ((i : ℕ) + q ≤ k) by omega]
      · simp [c1, show ¬ ((i : ℕ) ≤ k ∧ (k : ℕ) < i + q) by omega, show (i : ℕ) + q ≤ k by omega]
  have hLt : (∑ i : Fin p, ∑ k : Fin (p + q - 1), if _ : (k : ℕ) < i then T i k else 0) =
      (((q : ℤ) - 1) * ((r : ℤ) - 1)).negOnePow •
        algebraHochschildCast R A heq2 (hochschildTwoBrace f h g) := by
    conv_rhs =>
      rw [hochschildTwoBrace, map_sum, Finset.smul_sum]
      simp only [map_sum, Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hp' : ∀ j : Fin p, (((q : ℤ) - 1) * ((r : ℤ) - 1)).negOnePow •
        algebraHochschildCast R A heq2 (if _ : (j : ℕ) < i then
          ((j : ℤ) * ((r : ℤ) - 1) + ((i : ℤ) - 1 + (r : ℤ)) * ((q : ℤ) - 1)).negOnePow •
            hochschildBraceAt ⟨(i : ℕ) - 1 + r, by have := i.isLt; omega⟩
              (hochschildBraceAt j f h) g else 0) =
        if _ : (j : ℕ) < i then (((q : ℤ) - 1) * ((r : ℤ) - 1)).negOnePow •
          algebraHochschildCast R A heq2
            (((j : ℤ) * ((r : ℤ) - 1) + ((i : ℤ) - 1 + (r : ℤ)) * ((q : ℤ) - 1)).negOnePow •
              hochschildBraceAt ⟨(i : ℕ) - 1 + r, by have := i.isLt; omega⟩
                (hochschildBraceAt j f h) g) else 0 := fun j ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl fun j _ ↦ hp' j]
    refine sum_dite_fin_bij (fun k _ ↦ T i k) _ (fun k hk ↦ ⟨k, by have := i.isLt; omega⟩)
      (fun j hj ↦ ⟨j, by have := i.isLt; omega⟩) (fun _ hk ↦ hk) (fun _ hj ↦ hj)
      (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) fun k hk ↦ ?_
    dsimp only [T]
    rw [hochschildBraceAt_comp_of_lt hk f g h, algebraHochschildCast_units_smul, smul_smul,
      ← Int.negOnePow_add]
    congr 1; exact negOnePow_eq_of_even ((q : ℤ) + (r : ℤ) - (q : ℤ) * (r : ℤ) - 1) (by ring)
  have hMid : (∑ i : Fin p, ∑ k : Fin (p + q - 1),
      if _ : (i : ℕ) ≤ k ∧ (k : ℕ) < i + q then T i k else 0) =
      algebraHochschildCast R A heq1 (hochschildCircle f (hochschildCircle g h)) := by
    by_cases hq : q = 0
    · subst hq; simp only [hochschildCircle_zero_left, hochschildCircle_zero, map_zero]
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ by
        simp [show ¬ ((i : ℕ) ≤ k ∧ (k : ℕ) < i) by omega]
    · rw [hochschildCircle, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hochschildBraceAtLinear_apply, hochschildCircle, map_sum,
        algebraHochschildCast_units_smul, map_sum, Finset.smul_sum]
      have hrhs : ∑ m : Fin q, ((i : ℤ) * (((q + r - 1 : ℕ) : ℤ) - 1)).negOnePow •
          algebraHochschildCast R A heq1 (hochschildBraceAtLinear R A i (q + r - 1) f
            (((m : ℤ) * ((r : ℤ) - 1)).negOnePow • hochschildBraceAt m g h)) =
          ∑ m : Fin q, if _ : True then ((i : ℤ) * (((q + r - 1 : ℕ) : ℤ) - 1) +
            (m : ℤ) * ((r : ℤ) - 1)).negOnePow •
            algebraHochschildCast R A heq1 (hochschildBraceAt i f (hochschildBraceAt m g h))
          else 0 := Finset.sum_congr rfl fun m _ ↦ by
        simp only [↓reduceDIte]
        rw [LinearMap.map_smul_of_tower, hochschildBraceAtLinear_apply,
          algebraHochschildCast_units_smul, smul_smul, ← Int.negOnePow_add]
      rw [hrhs]
      refine sum_dite_fin_bij (fun k _ ↦ T i k) _ (fun k hk ↦ ⟨(k : ℕ) - i, by omega⟩)
        (fun m _ ↦ ⟨i + m, by have := i.isLt; have := m.isLt; omega⟩) (fun _ _ ↦ trivial)
        (fun m _ ↦ ⟨by dsimp; omega, by dsimp; have := m.isLt; omega⟩)
        (fun k hk ↦ Fin.ext (by dsimp; omega)) (fun m _ ↦ Fin.ext (by dsimp; omega)) fun k hk ↦ ?_
      dsimp only [T]; rw [hochschildBraceAt_comp_of_le_lt hk.1 hk.2 f g h]; congr 1
      have h1 : ((q + r - 1 : ℕ) : ℤ) = (q : ℤ) + (r : ℤ) - 1 := by omega
      have h2 : (((k : ℕ) - i : ℕ) : ℤ) = (k : ℤ) - (i : ℤ) := by omega
      exact negOnePow_eq_of_even 0 (by dsimp; rw [h1, h2]; ring)
  have hGt : (∑ i : Fin p, ∑ k : Fin (p + q - 1), if _ : (i : ℕ) + q ≤ k then T i k else 0) =
      hochschildTwoBrace f g h := by
    rw [hochschildTwoBrace]
    refine Finset.sum_congr rfl fun i _ ↦ sum_dite_fin_bij (fun k _ ↦ T i k) _
      (fun k hk ↦ ⟨(k : ℕ) - q + 1, by have := k.isLt; omega⟩)
      (fun j hj ↦ ⟨(j : ℕ) - 1 + q, by have := j.isLt; omega⟩)
      (fun k hk ↦ by dsimp; omega) (fun j hj ↦ by dsimp; omega)
      (fun k hk ↦ Fin.ext (by dsimp; omega)) (fun j hj ↦ Fin.ext (by dsimp; omega)) fun k hk ↦ ?_
    dsimp only [T]
    have hval : ((((k : ℕ) - q + 1 : ℕ) : ℤ) - 1 + (q : ℤ)) = (k : ℤ) := by omega
    rw [hval]; congr 2; exact Fin.ext (by dsimp; omega)
  rw [hL, Finset.sum_congr rfl (fun i _ ↦ hsplit i), Finset.sum_add_distrib,
    Finset.sum_add_distrib, hLt, hMid, hGt]; abel

/-- Anticommutativity of iterated circle insertions of two `0`-cochains:
`(f ∘ g) ∘ h + (f ∘ h) ∘ g = 0` for `g, h ∈ C^0(A, A)`. -/
theorem hochschildCircle_zero_zero_anticomm {p : ℕ} (f : algebraHochschildCochains R A p)
    (g h : algebraHochschildCochains R A 0) :
    hochschildCircle (hochschildCircle f g) h + hochschildCircle (hochschildCircle f h) g = 0 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp; · simp
  rcases eq_or_ne p 1 with rfl | hp1; · simp [hochschildCircle]
  have hp2 : 2 ≤ p := by omega
  have hL : ∀ u v : algebraHochschildCochains R A 0, hochschildCircle (hochschildCircle f u) v =
      ∑ i : Fin p, ∑ k : Fin (p - 1), ((i : ℤ) * (-1 : ℤ) + (k : ℤ) * (-1 : ℤ)).negOnePow •
        hochschildBraceAt k (hochschildBraceAt i f u) v := fun u v ↦ by
    conv_lhs =>
      rw [← hochschildCircleLinear_apply (hochschildCircle f u) v, hochschildCircle,
        map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hochschildCircleLinear_apply, hochschildCircle_units_smul_left, hochschildCircle,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [smul_smul, ← Int.negOnePow_add, Nat.cast_zero, zero_sub]
  rw [hL g h, hL h g, eq_neg_iff_add_eq_zero.symm, ← Finset.sum_product',
    ← Finset.sum_product', ← Finset.sum_neg_distrib]
  let σ : Fin p × Fin (p - 1) → Fin p × Fin (p - 1) := fun ik ↦
    if _ : (ik.2 : ℕ) < ik.1 then (⟨ik.2, by have := ik.1.isLt; omega⟩,
      ⟨(ik.1 : ℕ) - 1, by have := ik.1.isLt; omega⟩)
    else (⟨(ik.2 : ℕ) + 1, by have := ik.2.isLt; omega⟩, ⟨ik.1, by have := ik.2.isLt; omega⟩)
  have hσ : ∀ ik, σ (σ ik) = ik := fun ⟨i, k⟩ ↦ by
    dsimp only [σ]; split_ifs with h1 h2 h3
    · dsimp only at h2; omega
    · ext <;> simp; omega
    · ext <;> simp
    · dsimp only at h3; omega
  refine Finset.sum_bij (fun ik _ ↦ σ ik) (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ h ↦ by simpa [hσ] using congrArg σ h)
    (fun b _ ↦ ⟨σ b, Finset.mem_univ _, hσ b⟩) fun ⟨i, k⟩ _ ↦ ?_
  dsimp only [σ]; split_ifs with hki
  · rw [hochschildBraceAt_comp_of_lt hki f g h, algebraHochschildCast_refl, ← Units.neg_smul,
      neg_negOnePow]
    congr 1; have hi : (((i : ℕ) - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
    exact negOnePow_eq_of_even (-1) (by dsimp; rw [hi]; ring)
  · let i' : Fin (p + 0 - 1) := ⟨i, by have := k.isLt; omega⟩
    let k' : Fin p := ⟨(k : ℕ) + 1, by have := k.isLt; omega⟩
    have hlt :=
      hochschildBraceAt_comp_of_lt (by dsimp [i', k']; omega : (i' : ℕ) < (k' : ℕ)) f h g
    rw [algebraHochschildCast_refl] at hlt
    have hidx1 : (⟨(k' : ℕ) - 1 + 0, by have := k'.isLt; omega⟩ : Fin (p + 0 - 1)) = k :=
      Fin.ext (by simp [k'])
    have hidx2 : (⟨(i' : ℕ), by have := k'.isLt; omega⟩ : Fin p) = i := Fin.ext rfl
    rw [hidx1, hidx2] at hlt
    change _ = -(((k' : ℤ) * (-1 : ℤ) + (i' : ℤ) * (-1 : ℤ)).negOnePow •
      hochschildBraceAt i' (hochschildBraceAt k' f h) g)
    rw [hlt, ← Units.neg_smul, neg_negOnePow]
    congr 1; exact negOnePow_eq_of_even 0 (by dsimp [i', k']; ring)

/-- **Gerstenhaber's graded right pre-Lie identity** on Hochschild cochains:
`(f ∘ g) ∘ h - f ∘ (g ∘ h) = (-1)^{(q-1)(r-1)} ((f ∘ h) ∘ g - f ∘ (h ∘ g))`
for `1 ≤ p` and `1 ≤ q + r`. -/
theorem hochschildCircle_preLie {p q r : ℕ} (hp : 1 ≤ p) (hqr : 1 ≤ q + r)
    (f : algebraHochschildCochains R A p) (g : algebraHochschildCochains R A q)
    (h : algebraHochschildCochains R A r) :
    hochschildCircle (hochschildCircle f g) h -
      algebraHochschildCast R A (by omega : p + (q + r - 1) - 1 = p + q - 1 + r - 1)
        (hochschildCircle f (hochschildCircle g h)) =
      (((q : ℤ) - 1) * ((r : ℤ) - 1)).negOnePow •
        algebraHochschildCast R A (by omega : p + r - 1 + q - 1 = p + q - 1 + r - 1)
          (hochschildCircle (hochschildCircle f h) g -
            algebraHochschildCast R A (by omega : p + (r + q - 1) - 1 = p + r - 1 + q - 1)
              (hochschildCircle f (hochschildCircle h g))) := by
  rw [hochschildCircle_assoc_sub_eq_twoBrace_add hp hqr f g h,
    hochschildCircle_assoc_sub_eq_twoBrace_add hp (by omega) f h g]
  simp only [map_add, algebraHochschildCast_units_smul, algebraHochschildCast_trans,
    algebraHochschildCast_refl, smul_add, smul_smul, mul_comm ((r : ℤ) - 1),
    Int.units_mul_self, one_smul, add_comm]

private theorem preLie_all {p q r : ℕ} (hpq : 1 ≤ p + q) (hqr : 1 ≤ q + r) (hpr : 1 ≤ p + r)
    (f : algebraHochschildCochains R A p) (g : algebraHochschildCochains R A q)
    (h : algebraHochschildCochains R A r) :
    hochschildCircle (hochschildCircle f g) h -
      algebraHochschildCast R A (by omega : p + (q + r - 1) - 1 = p + q - 1 + r - 1)
        (hochschildCircle f (hochschildCircle g h)) =
      (((q : ℤ) - 1) * ((r : ℤ) - 1)).negOnePow •
        algebraHochschildCast R A (by omega : p + r - 1 + q - 1 = p + q - 1 + r - 1)
          (hochschildCircle (hochschildCircle f h) g -
            algebraHochschildCast R A (by omega : p + (r + q - 1) - 1 = p + r - 1 + q - 1)
              (hochschildCircle f (hochschildCircle h g))) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · exact hochschildCircle_preLie hp hqr f g h

/-- Graded Jacobi identity for `hochschildGerstenhaberBracket` on cochains. -/
theorem hochschildGerstenhaberBracket_jacobi {p q r : ℕ} (hpq : 1 ≤ p + q) (hqr : 1 ≤ q + r)
    (hpr : 1 ≤ p + r) (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) (h : algebraHochschildCochains R A r) :
    algebraHochschildCast R A (by omega : p + (q + r - 1) - 1 = p + q - 1 + r - 1)
        (hochschildGerstenhaberBracket f (hochschildGerstenhaberBracket g h)) =
      hochschildGerstenhaberBracket (hochschildGerstenhaberBracket f g) h +
        (((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow •
          algebraHochschildCast R A (by omega : q + (p + r - 1) - 1 = p + q - 1 + r - 1)
            (hochschildGerstenhaberBracket g (hochschildGerstenhaberBracket f h)) := by
  let u := (((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow
  let v := (((p : ℤ) - 1) * ((r : ℤ) - 1)).negOnePow
  let w := (((q : ℤ) - 1) * ((r : ℤ) - 1)).negOnePow
  have h1 := sub_eq_zero.2 (preLie_all hpq hqr hpr f g h)
  have h2 := sub_eq_zero.2 (congrArg (u • ·)
    (congrArg (algebraHochschildCast R A (by omega : q + p - 1 + r - 1 = p + q - 1 + r - 1))
      (preLie_all (by omega) hpr hqr g f h)))
  have h3 := sub_eq_zero.2 (congrArg ((v * w) • ·)
    (congrArg (algebraHochschildCast R A (by omega : r + p - 1 + q - 1 = p + q - 1 + r - 1))
      (preLie_all (by omega) hpq (by omega) h f g)))
  have hs1 : (((p + q - 1 : ℕ) : ℤ) - 1) * ((r : ℤ) - 1) =
      ((p : ℤ) - 1) * ((r : ℤ) - 1) + ((q : ℤ) - 1) * ((r : ℤ) - 1) := by
    have : ((p + q - 1 : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) - 1 := by omega
    rw [this]; ring
  have hs2 : ((p : ℤ) - 1) * (((q + r - 1 : ℕ) : ℤ) - 1) =
      ((p : ℤ) - 1) * ((q : ℤ) - 1) + ((p : ℤ) - 1) * ((r : ℤ) - 1) := by
    have : ((q + r - 1 : ℕ) : ℤ) = (q : ℤ) + (r : ℤ) - 1 := by omega
    rw [this]; ring
  have hs3 : ((q : ℤ) - 1) * (((p + r - 1 : ℕ) : ℤ) - 1) =
      ((p : ℤ) - 1) * ((q : ℤ) - 1) + ((q : ℤ) - 1) * ((r : ℤ) - 1) := by
    have : ((p + r - 1 : ℕ) : ℤ) = (p : ℤ) + (r : ℤ) - 1 := by omega
    rw [this]; ring
  have hcomb := congrArg₂ (· + ·) (congrArg₂ (· - ·) h1 h2) h3
  have huu : ∀ a : ℤˣ, u * (u * a) = a := fun a ↦ by rw [← mul_assoc, Int.units_mul_self, one_mul]
  have hwv : w * v = v * w := mul_comm w v
  have h3a : u * (v * w) = v * (w * u) := by rw [mul_comm u, mul_assoc]
  have h4 : u * (v * (w * u)) = v * w := by rw [← h3a, huu]
  simp only [hochschildGerstenhaberBracket, circle_sub_left, circle_sub_right,
    hochschildCircle_units_smul_left, hochschildCircle_units_smul_right, circle_cast_left',
    circle_cast_right', map_sub, algebraHochschildCast_units_smul, algebraHochschildCast_trans,
    smul_sub, smul_smul, hs1, hs2, hs3, Int.negOnePow_add,
    show (((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow = u from rfl,
    show (((p : ℤ) - 1) * ((r : ℤ) - 1)).negOnePow = v from rfl,
    show (((q : ℤ) - 1) * ((r : ℤ) - 1)).negOnePow = w from rfl,
    mul_assoc, huu, hwv, h3a, h4, sub_zero, add_zero] at hcomb ⊢
  exact eq_of_sub_eq_zero (by rw [← neg_eq_zero.2 hcomb]; abel)

/-- Graded Jacobi identity for `koszulGerstenhaberBracket` on cochains. -/
theorem koszulGerstenhaberBracket_jacobi {p q r : ℕ} (hpq : 1 ≤ p + q) (hqr : 1 ≤ q + r)
    (hpr : 1 ≤ p + r) (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) (h : algebraHochschildCochains R A r) :
    algebraHochschildCast R A (by omega : p + (q + r - 1) - 1 = p + q - 1 + r - 1)
        (koszulGerstenhaberBracket f (koszulGerstenhaberBracket g h)) =
      koszulGerstenhaberBracket (koszulGerstenhaberBracket f g) h +
        (((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow •
          algebraHochschildCast R A (by omega : q + (p + r - 1) - 1 = p + q - 1 + r - 1)
            (koszulGerstenhaberBracket g (koszulGerstenhaberBracket f h)) := by
  let α : ℤˣ := (((p : ℤ) - 1) * ((q : ℤ) - 1) + ((p : ℤ) - 1) * ((r : ℤ) - 1) +
    ((q : ℤ) - 1) * ((r : ℤ) - 1)).negOnePow
  have h1 := congrArg (α • ·) (hochschildGerstenhaberBracket_jacobi hpq hqr hpr f g h)
  have hbr_l : ∀ {a b : ℕ} (c : ℤˣ) (x : algebraHochschildCochains R A a)
      (y : algebraHochschildCochains R A b),
      hochschildGerstenhaberBracket (c • x) y = c • hochschildGerstenhaberBracket x y :=
    fun c _ _ ↦ by simp only [hochschildGerstenhaberBracket, hochschildCircle_units_smul_left,
      hochschildCircle_units_smul_right, algebraHochschildCast_units_smul, smul_sub, smul_comm c]
  have hbr_r : ∀ {a b : ℕ} (c : ℤˣ) (x : algebraHochschildCochains R A a)
      (y : algebraHochschildCochains R A b),
      hochschildGerstenhaberBracket x (c • y) = c • hochschildGerstenhaberBracket x y :=
    fun c _ _ ↦ by simp only [hochschildGerstenhaberBracket, hochschildCircle_units_smul_left,
      hochschildCircle_units_smul_right, algebraHochschildCast_units_smul, smul_sub, smul_comm c]
  simp only [koszulGerstenhaberBracket, hbr_l, hbr_r, algebraHochschildCast_units_smul,
    smul_add, smul_smul] at h1 ⊢
  have hs1 : (((p : ℤ) - 1) * (((q + r - 1 : ℕ) : ℤ) - 1)).negOnePow *
      (((q : ℤ) - 1) * ((r : ℤ) - 1)).negOnePow = α := by
    rw [← Int.negOnePow_add]; congr 1
    have : ((q + r - 1 : ℕ) : ℤ) = (q : ℤ) + (r : ℤ) - 1 := by omega
    rw [this]; ring
  have hs2 : ((((p + q - 1 : ℕ) : ℤ) - 1) * ((r : ℤ) - 1)).negOnePow *
      (((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow = α := by
    rw [← Int.negOnePow_add]; congr 1
    have : ((p + q - 1 : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) - 1 := by omega
    rw [this]; ring
  have hs3 : (((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow *
      ((((q : ℤ) - 1) * (((p + r - 1 : ℕ) : ℤ) - 1)).negOnePow *
      (((p : ℤ) - 1) * ((r : ℤ) - 1)).negOnePow) =
      α * (((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add]
    have : ((p + r - 1 : ℕ) : ℤ) = (p : ℤ) + (r : ℤ) - 1 := by omega
    exact negOnePow_eq_of_even 0 (by rw [this]; ring)
  rw [hs1, hs2, hs3]; exact h1

/-- Evaluation of slot-`0` insertion `μ ∘_0 f` into the multiplication `2`-cochain `μ`. -/
theorem hochschildBraceAt_hochschildMul_zero {p : ℕ} (f : algebraHochschildCochains R A p)
    (a : Fin (2 + p - 1) → A) :
    hochschildBraceAt (0 : Fin 2) (hochschildMul R A) f a =
      f (Fin.init (fun k ↦ a (finCongr (by omega : p + 1 = 2 + p - 1) k))) *
        a (finCongr (by omega : p + 1 = 2 + p - 1) (Fin.last p)) := by
  simp only [hochschildBraceAt_apply, hochschildMul_apply,
    hochschildBraceTuple_apply_of_eq 0 0 rfl,
    hochschildBraceTuple_apply_of_gt (0 : Fin 2) (1 : Fin 2) Nat.zero_lt_one]
  exact congrArg₂ (· * ·) (congrArg f (funext fun _ ↦ congrArg a (Fin.ext (by simp))))
    (congrArg a (Fin.ext (by simp)))

/-- Evaluation of slot-`1` insertion `μ ∘_1 f` into the multiplication `2`-cochain `μ`. -/
theorem hochschildBraceAt_hochschildMul_one {p : ℕ} (f : algebraHochschildCochains R A p)
    (a : Fin (2 + p - 1) → A) :
    hochschildBraceAt (1 : Fin 2) (hochschildMul R A) f a =
      a (finCongr (by omega : p + 1 = 2 + p - 1) 0) *
        f (Fin.tail (fun k ↦ a (finCongr (by omega : p + 1 = 2 + p - 1) k))) := by
  simp only [hochschildBraceAt_apply, hochschildMul_apply,
    hochschildBraceTuple_apply_of_lt (1 : Fin 2) (0 : Fin 2) Nat.zero_lt_one,
    hochschildBraceTuple_apply_of_eq 1 1 rfl]
  exact congrArg₂ (· * ·) (congrArg a (Fin.ext (by simp)))
    (congrArg f (funext fun _ ↦ congrArg a (Fin.ext (by simp; omega))))

/-- Evaluation of slot-`i` insertion `f ∘_i μ` of the multiplication `2`-cochain `μ`. -/
theorem hochschildBraceAt_self_hochschildMul {p : ℕ} (i : Fin p)
    (f : algebraHochschildCochains R A p) (a : Fin (p + 2 - 1) → A) :
    hochschildBraceAt i f (hochschildMul R A) a =
      f (Fin.contractNth i.castSucc (· * ·)
        (fun k ↦ a (finCongr (by omega : p + 1 = p + 2 - 1) k))) := by
  simp only [hochschildBraceAt_apply, hochschildMul_apply]
  refine congrArg f (funext fun k ↦ ?_)
  rcases lt_trichotomy k i with hlt | rfl | hgt
  · rw [hochschildBraceTuple_apply_of_lt i k hlt, Fin.contractNth_apply_of_lt _ _ _ _ hlt]
    exact congrArg a (Fin.ext (by simp))
  · rw [hochschildBraceTuple_apply_of_eq k k rfl, Fin.contractNth_apply_of_eq _ _ _ _ rfl]
    exact congrArg₂ (· * ·) (congrArg a (Fin.ext (by simp))) (congrArg a (Fin.ext (by simp)))
  · rw [hochschildBraceTuple_apply_of_gt i k hgt, Fin.contractNth_apply_of_gt _ _ _ _ hgt]
    exact congrArg a (Fin.ext (by simp; omega))

/-- Expression of the Hochschild coboundary via the multiplication `2`-cochain `μ`:
`δ_p f = (-1)^{p-1} • (μ ∘ f) - (f ∘ μ)`. -/
theorem algebraHochschildCoboundary_eq_circle_mul {p : ℕ}
    (f : algebraHochschildCochains R A p) :
    algebraHochschildCoboundary R A p f =
      ((p : ℤ) - 1).negOnePow •
        algebraHochschildCast R A (by omega : 2 + p - 1 = p + 1)
          (hochschildCircle (hochschildMul R A) f) -
      algebraHochschildCast R A (by omega : p + 2 - 1 = p + 1)
        (hochschildCircle f (hochschildMul R A)) := by
  ext a
  simp only [algebraHochschildCoboundary_apply_explicit, sub_apply, smul_apply,
    algebraHochschildCast_apply, hochschildCircle, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, Int.negOnePow_zero, one_smul, add_apply,
    sum_apply, hochschildBraceAt_hochschildMul_zero, hochschildBraceAt_hochschildMul_one,
    hochschildBraceAt_self_hochschildMul, smul_add, smul_smul, Int.units_mul_self, one_smul]
  have hf1 : ∀ {m : ℕ} (hm : m = p + 1),
      (fun k : Fin (p + 1) ↦ a (finCongr hm (finCongr hm.symm k))) = a :=
    fun _ ↦ funext fun _ ↦ congrArg a (Fin.ext (by simp))
  have hlast : (-1 : ℤ) ^ (p + 1) • (f (Fin.init a) * a (Fin.last p)) =
      ((p : ℤ) - 1).negOnePow • (f (Fin.init a) * a (Fin.last p)) := by
    rw [neg_one_pow_nat_smul]; congr 1; exact negOnePow_eq_of_even 1 (by push_cast; ring)
  have hsum : ∑ j : Fin p, (-1 : ℤ) ^ ((j : ℕ) + 1) • f (Fin.contractNth j.castSucc (· * ·) a) =
      -(∑ j : Fin p, ((j : ℤ) * ((2 : ℕ) - 1 : ℤ)).negOnePow •
        f (Fin.contractNth j.castSucc (· * ·) a)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_one_pow_nat_smul, ← Units.neg_smul, neg_negOnePow]; congr 2; push_cast; ring
  rw [hf1 (by omega : 2 + p - 1 = p + 1), hf1 (by omega : p + 2 - 1 = p + 1),
    show a (finCongr (by omega : 2 + p - 1 = p + 1)
      (finCongr (by omega : p + 1 = 2 + p - 1) 0)) = a 0 from congrArg a (Fin.ext (by simp)),
    show a (finCongr (by omega : 2 + p - 1 = p + 1)
      (finCongr (by omega : p + 1 = 2 + p - 1) (Fin.last p))) = a (Fin.last p) from
        congrArg a (Fin.ext (by simp)), hlast, hsum]; abel

/-- Inserting `f` into slot `0` and `g` into the last slot `p` of `μ` recovers `f ⌣ g`. -/
theorem hochschildBraceAt_hochschildMul_zero_last {p q : ℕ} (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) :
    algebraHochschildCast R A (by omega : 2 + p - 1 + q - 1 = p + q)
      (hochschildBraceAt ⟨p, by omega⟩ (hochschildBraceAt (0 : Fin 2) (hochschildMul R A) f) g) =
      hochschildCup f g := by
  ext a
  simp only [algebraHochschildCast_apply, hochschildBraceAt_apply, hochschildMul_apply,
    hochschildCup_apply, hochschildBraceTuple_apply_of_eq 0 0 rfl,
    hochschildBraceTuple_apply_of_gt (0 : Fin 2) (1 : Fin 2) Nat.zero_lt_one]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine congrArg f (funext fun i ↦ ?_); simp only [hochschildBraceSlice_apply]
    rw [hochschildBraceTuple_apply_of_lt ⟨p, by omega⟩ _ (by simp)]
    exact congrArg a (Fin.ext (by simp))
  · rw [hochschildBraceTuple_apply_of_eq ⟨p, by omega⟩ _ (by simp)]
    exact congrArg g (funext fun j ↦ congrArg a (Fin.ext (by simp)))

/-- The `2`-brace `μ{f, g}` on the multiplication `2`-cochain `μ` equals
`(-1)^{p(q-1)} • (f ⌣ g)`. -/
theorem hochschildTwoBrace_hochschildMul {p q : ℕ} (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) :
    algebraHochschildCast R A (by omega : 2 + p - 1 + q - 1 = p + q)
      (hochschildTwoBrace (hochschildMul R A) f g) =
      ((p : ℤ) * ((q : ℤ) - 1)).negOnePow • hochschildCup f g := by
  rw [← hochschildBraceAt_hochschildMul_zero_last f g, ← algebraHochschildCast_units_smul]
  congr 1; ext a
  simp only [hochschildTwoBrace, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, lt_self_iff_false,
    ↓reduceDIte, Nat.zero_lt_one, Nat.not_lt_zero, zero_add, add_zero, smul_apply, Nat.cast_zero,
    Nat.cast_one, zero_mul, sub_self]
  congr 3; exact Fin.ext (by simp)

/-- **Brace homotopy identity** (Gerstenhaber): for all `p, q : ℕ` with `1 ≤ p + q`,
`δ(f ∘ g) - (-1)^(q-1) • (δ f) ∘ g - f ∘ (δ g)` equals
`(-1)^((p+1)q - 1) • (f ⌣ g - (-1)^(pq) • g ⌣ f)`. -/
theorem algebraHochschildCoboundary_hochschildCircle {p q : ℕ} (hpq : 1 ≤ p + q)
    (f : algebraHochschildCochains R A p) (g : algebraHochschildCochains R A q) :
    algebraHochschildCast R A (by omega : p + q - 1 + 1 = p + q)
        (algebraHochschildCoboundary R A (p + q - 1) (hochschildCircle f g)) -
      ((q : ℤ) - 1).negOnePow •
        algebraHochschildCast R A (by omega : p + 1 + q - 1 = p + q)
          (hochschildCircle (algebraHochschildCoboundary R A p f) g) -
      algebraHochschildCast R A (by omega : p + (q + 1) - 1 = p + q)
        (hochschildCircle f (algebraHochschildCoboundary R A q g)) =
      (((p : ℤ) + 1) * (q : ℤ) - 1).negOnePow •
        (hochschildCup f g -
          ((p : ℤ) * (q : ℤ)).negOnePow •
            algebraHochschildCast R A (Nat.add_comm q p) (hochschildCup g f)) := by
  let μ := hochschildMul R A
  let c1 := algebraHochschildCast R A (by omega : 2 + (p + q - 1) - 1 = p + q)
    (hochschildCircle μ (hochschildCircle f g))
  let c2 := algebraHochschildCast R A (by omega : 2 + p - 1 + q - 1 = p + q)
    (hochschildCircle (hochschildCircle μ f) g)
  let c3 := algebraHochschildCast R A (by omega : p + q - 1 + 2 - 1 = p + q)
    (hochschildCircle (hochschildCircle f g) μ)
  let c4 := algebraHochschildCast R A (by omega : p + (q + 2 - 1) - 1 = p + q)
    (hochschildCircle f (hochschildCircle g μ))
  let c5 := algebraHochschildCast R A (by omega : p + 2 - 1 + q - 1 = p + q)
    (hochschildCircle (hochschildCircle f μ) g)
  let c6 := algebraHochschildCast R A (by omega : p + (2 + q - 1) - 1 = p + q)
    (hochschildCircle f (hochschildCircle μ g))
  have hμ : c2 - c1 = ((p : ℤ) * ((q : ℤ) - 1)).negOnePow • hochschildCup f g +
      ((((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow * ((q : ℤ) * ((p : ℤ) - 1)).negOnePow) •
        algebraHochschildCast R A (Nat.add_comm q p) (hochschildCup g f) := by
    have h0 := congrArg (algebraHochschildCast R A (by omega : 2 + p - 1 + q - 1 = p + q))
      (hochschildCircle_assoc_sub_eq_twoBrace_add (by decide : 1 ≤ 2) hpq μ f g)
    have hgf :=
      congrArg (algebraHochschildCast R A (Nat.add_comm q p)) (hochschildTwoBrace_hochschildMul g f)
    simp only [algebraHochschildCast_trans, algebraHochschildCast_units_smul] at hgf
    simp only [map_sub, map_add, algebraHochschildCast_units_smul,
      algebraHochschildCast_trans] at h0
    rw [hochschildTwoBrace_hochschildMul f g, hgf, smul_smul] at h0; exact h0
  have hpl : c3 - c4 = ((q : ℤ) - 1).negOnePow • (c5 - c6) := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp [c3, c4, c5, c6]
    · have h0 := congrArg (algebraHochschildCast R A (by omega : p + q - 1 + 2 - 1 = p + q))
        (hochschildCircle_preLie hp (by omega : 1 ≤ q + 2) f g μ)
      have h21 : (((q : ℤ) - 1) * ((2 : ℕ) - 1 : ℤ)).negOnePow = ((q : ℤ) - 1).negOnePow := by
        congr 1; norm_num
      simpa only [c3, c4, c5, c6, map_sub, algebraHochschildCast_units_smul,
        algebraHochschildCast_trans, h21] using h0
  rw [algebraHochschildCoboundary_eq_circle_mul (hochschildCircle f g),
    algebraHochschildCoboundary_eq_circle_mul f, algebraHochschildCoboundary_eq_circle_mul g]
  simp only [circle_sub_left, circle_sub_right, hochschildCircle_units_smul_left,
    hochschildCircle_units_smul_right, circle_cast_left', circle_cast_right', map_sub,
    algebraHochschildCast_units_smul, algebraHochschildCast_trans, smul_sub, smul_smul]
  have hs : (((p + q - 1 : ℕ) : ℤ) - 1).negOnePow =
      ((q : ℤ) - 1).negOnePow * ((p : ℤ) - 1).negOnePow := by
    rw [← Int.negOnePow_add]
    have : ((p + q - 1 : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) - 1 := by omega
    exact negOnePow_eq_of_even 0 (by rw [this]; ring)
  rw [hs]
  change (((q : ℤ) - 1).negOnePow * ((p : ℤ) - 1).negOnePow) • c1 - c3 -
    ((((q : ℤ) - 1).negOnePow * ((p : ℤ) - 1).negOnePow) • c2 - ((q : ℤ) - 1).negOnePow • c5) -
    (((q : ℤ) - 1).negOnePow • c6 - c4) = _
  have h1 : (((q : ℤ) - 1).negOnePow * ((p : ℤ) - 1).negOnePow) • (c1 - c2) =
      (((p : ℤ) + 1) * (q : ℤ) - 1).negOnePow • (hochschildCup f g) -
      ((((p : ℤ) + 1) * (q : ℤ) - 1).negOnePow * ((p : ℤ) * (q : ℤ)).negOnePow) •
        algebraHochschildCast R A (Nat.add_comm q p) (hochschildCup g f) := by
    rw [← neg_sub c2 c1, hμ, smul_neg, smul_add, smul_smul, smul_smul, neg_add,
      show ∀ x y : algebraHochschildCochains R A (p + q), x - y = x + -y from sub_eq_add_neg]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← Units.neg_smul]; congr 1
      rw [← Int.negOnePow_add, ← Int.negOnePow_add, neg_negOnePow]
      exact negOnePow_eq_of_even 0 (by ring)
    · congr 2; rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add,
        ← Int.negOnePow_add]
      exact negOnePow_eq_of_even (-(q : ℤ)) (by ring)
  have h2 := sub_eq_zero.2 hpl; rw [smul_sub] at h2
  calc _ = (((q : ℤ) - 1).negOnePow * ((p : ℤ) - 1).negOnePow) • (c1 - c2) -
            (c3 - c4 - (((q : ℤ) - 1).negOnePow • c5 - ((q : ℤ) - 1).negOnePow • c6)) := by
            rw [smul_sub]; abel
    _ = _ := by rw [h2, sub_zero, h1]

end AlgebraHochschild
end Hochschild
