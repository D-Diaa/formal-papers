module

public import PaperLib.RingTheory.LaurentSeries.Virasoro
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Regular.Defs
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Shift-Twisted Witt Lie Algebras, Multi-Lie Factorization, and Operator Representations

This module develops the general shift-twisted Witt Lie algebra `LieAlgebra.ShiftWitt R A T g`
over a commutative ring `R`, a commutative `R`-algebra `A`, a group homomorphism
`T : Multiplicative ℤ →* (A ≃ₐ[R] A)`, and a weight element `g : A`, together with its multi-Lie
`★_{p,q}` product factorization, its Laurent-polynomial operator representation `ShiftWitt.toEnd`,
the embedding of `FormalWitt.polyWittSubalgebra R` at weight `g(k) = (k : R)`, and a diagonal
mode-cutoff sharpness counterexample for the Jacobi identity.

## Main declarations

* `LieAlgebra.ShiftWitt`, `ShiftWitt.shift`, `ShiftWitt.ofFinsupp`, `ShiftWitt.gen`,
  `ShiftWitt.induction_on`: carrier, `ℤ`-shift action, `R`- and `A`-module structures, and mode
  generators.
* `ShiftWitt.instLieRing`, `ShiftWitt.instLieAlgebra`, `ShiftWitt.lie_gen`,
  `ShiftWitt.lie_gen_jacobi`, `ShiftWitt.mapAlgHom`, `ShiftWitt.mapAlgEquiv`: shift-twisted Lie
  bracket, Jacobi identity, and algebra-equivariant functoriality.
* `ShiftWitt.starProd`, `ShiftWitt.lie_gen_eq_starProd_smul`,
  `ShiftWitt.lie_gen_eq_starProd_smul_of_ne`: multi-Lie `★_{p,q}` product factorization.
* `ShiftWitt.intShiftAction`, `ShiftWitt.toEnd`, `ShiftWitt.toEnd_gen_single`,
  `ShiftWitt.toEnd_injective`, `ShiftWitt.toEnd_injective_of_ne_zero`: Laurent-polynomial operator
  representation and injectivity criterion.
* `FormalWitt.polyWittSubalgebra`, `ShiftWitt.wittWeight`, `ShiftWitt.polyWittToShiftWitt`,
  `ShiftWitt.wittGenSubalgebra`, `ShiftWitt.polyWittLieEquiv`,
  `ShiftWitt.exists_not_leibniz_lie_diag_cutoff`: comparison with the polynomial Witt algebra and
  diagonal mode-cutoff sharpness counterexample.
-/

@[expose] public section

noncomputable section

open LieModule.Cohomology

namespace LieAlgebra

/-- The shift-twisted Witt Lie algebra carrier over a commutative `R`-algebra `A` equipped with
an additive `ℤ`-action `T : Multiplicative ℤ →* (A ≃ₐ[R] A)` and weight element `g : A`. -/
@[ext]
structure ShiftWitt (R : Type*) (A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (T : Multiplicative ℤ →* (A ≃ₐ[R] A)) (g : A) where
  /-- Underlying finitely supported `ℤ`-graded family in `A`. -/
  toFinsupp : ℤ →₀ A

namespace ShiftWitt

section ShiftAction

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (T : Multiplicative ℤ →* (A ≃ₐ[R] A))

/-- Evaluate an additive `ℤ`-action `T : Multiplicative ℤ →* (A ≃ₐ[R] A)` at `m : ℤ`. -/
def shift (m : ℤ) : A ≃ₐ[R] A := T (Multiplicative.ofAdd m)

/-- Definitional unfolding of `ShiftWitt.shift`. -/
lemma shift_def (m : ℤ) : shift T m = T (Multiplicative.ofAdd m) := rfl

/-- Shifting by `0` is the identity automorphism. -/
@[simp, grind =] lemma shift_zero : shift T 0 = 1 := by rw [shift_def, ofAdd_zero, map_one]

/-- Shifting by `m + n` composes the shifts by `m` and `n`. -/
@[simp, grind =] lemma shift_add (m n : ℤ) : shift T (m + n) = shift T m * shift T n := by
  rw [shift_def, ofAdd_add, map_mul, shift_def, shift_def]

/-- Iterated application of `shift T m` and `shift T n` equals `shift T (m + n)`. -/
@[grind =] lemma shift_apply_shift (m n : ℤ) (a : A) :
    shift T m (shift T n a) = shift T (m + n) a := by rw [shift_add, AlgEquiv.mul_apply]

/-- Shifting by `-m` inverts `shift T m`. -/
@[simp, grind =] lemma shift_neg (m : ℤ) : shift T (-m) = (shift T m)⁻¹ := by
  rw [shift_def, ofAdd_neg, map_inv, shift_def]

end ShiftAction

section Carrier

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {T : Multiplicative ℤ →* (A ≃ₐ[R] A)} {g : A}

/-- Canonical equivalence between `ℤ →₀ A` and `ShiftWitt R A T g`. -/
def ofFinsupp : (ℤ →₀ A) ≃ ShiftWitt R A T g := ⟨mk, toFinsupp, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `ShiftWitt.ofFinsupp`. -/
lemma ofFinsupp_def (f : ℤ →₀ A) : (ofFinsupp (R := R) (T := T) (g := g) f) = ⟨f⟩ := rfl

/-- Unwrapping `ofFinsupp f` recovers `f`. -/
@[simp, grind =] lemma toFinsupp_ofFinsupp (f : ℤ →₀ A) :
    (ofFinsupp (R := R) (T := T) (g := g) f).toFinsupp = f := rfl

/-- The inverse of `ofFinsupp` extracts `x.toFinsupp`. -/
@[simp, grind =] lemma ofFinsupp_symm_apply (x : ShiftWitt R A T g) :
    (ofFinsupp (R := R) (T := T) (g := g)).symm x = x.toFinsupp := rfl

/-- Re-wrapping `x.toFinsupp` via `ofFinsupp` recovers `x`. -/
@[simp, grind =] lemma ofFinsupp_toFinsupp (x : ShiftWitt R A T g) :
    ofFinsupp x.toFinsupp = x := rfl

/-- Zero element of `ShiftWitt R A T g`. -/
instance instZero : Zero (ShiftWitt R A T g) := (ofFinsupp (R := R) (T := T) (g := g)).symm.zero

/-- The underlying `Finsupp` of `0` is `0`. -/
@[simp, grind =] lemma toFinsupp_zero : (0 : ShiftWitt R A T g).toFinsupp = 0 := rfl

/-- `ofFinsupp 0` is `0`. -/
@[simp, grind =] lemma ofFinsupp_zero : (ofFinsupp (R := R) (T := T) (g := g) 0) = 0 := rfl

/-- Default inhabitant of `ShiftWitt R A T g`. -/
instance instInhabited : Inhabited (ShiftWitt R A T g) := ⟨0⟩

/-- `ShiftWitt R A T g` is a subsingleton when `A` is a subsingleton. -/
instance instSubsingleton [Subsingleton A] : Subsingleton (ShiftWitt R A T g) :=
  (ofFinsupp (R := R) (T := T) (g := g)).symm.injective.subsingleton

/-- Additive commutative group structure on `ShiftWitt R A T g`. -/
instance instAddCommGroup : AddCommGroup (ShiftWitt R A T g) :=
  (ofFinsupp (R := R) (T := T) (g := g)).symm.addCommGroup

/-- `toFinsupp` commutes with addition. -/
@[simp, grind =] lemma toFinsupp_add (x y : ShiftWitt R A T g) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

/-- `toFinsupp` commutes with negation. -/
@[simp, grind =] lemma toFinsupp_neg (x : ShiftWitt R A T g) : (-x).toFinsupp = -x.toFinsupp := rfl

/-- `toFinsupp` commutes with subtraction. -/
@[simp, grind =] lemma toFinsupp_sub (x y : ShiftWitt R A T g) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl

/-- `toFinsupp` commutes with natural-number scalar multiplication. -/
@[simp, grind =] lemma toFinsupp_nsmul (n : ℕ) (x : ShiftWitt R A T g) :
    (n • x).toFinsupp = n • x.toFinsupp := rfl

/-- `toFinsupp` commutes with integer scalar multiplication. -/
@[simp, grind =] lemma toFinsupp_zsmul (n : ℤ) (x : ShiftWitt R A T g) :
    (n • x).toFinsupp = n • x.toFinsupp := rfl

/-- `ofFinsupp` commutes with addition. -/
@[simp, grind =] lemma ofFinsupp_add (f h : ℤ →₀ A) :
    ofFinsupp (R := R) (T := T) (g := g) (f + h) = ofFinsupp f + ofFinsupp h := rfl

/-- `ofFinsupp` commutes with negation. -/
@[simp, grind =] lemma ofFinsupp_neg (f : ℤ →₀ A) :
    ofFinsupp (R := R) (T := T) (g := g) (-f) = -ofFinsupp f := rfl

/-- `ofFinsupp` commutes with subtraction. -/
@[simp, grind =] lemma ofFinsupp_sub (f h : ℤ →₀ A) :
    ofFinsupp (R := R) (T := T) (g := g) (f - h) = ofFinsupp f - ofFinsupp h := rfl

/-- `ShiftWitt R A T g` is nontrivial whenever `A` is nontrivial. -/
instance instNontrivial [Nontrivial A] : Nontrivial (ShiftWitt R A T g) :=
  (ofFinsupp (R := R) (T := T) (g := g)).injective.nontrivial

variable (R A T g) in
/-- Additive equivalence between `ℤ →₀ A` and `ShiftWitt R A T g`. -/
def ofFinsuppAddEquiv : (ℤ →₀ A) ≃+ ShiftWitt R A T g := { ofFinsupp with map_add' _ _ := rfl }

/-- Module structure on `ShiftWitt R A T g` over any semiring `S` acting on `A` (in particular
both `R` and `A`). -/
instance instModule {S : Type*} [Semiring S] [Module S A] : Module S (ShiftWitt R A T g) :=
  (ofFinsuppAddEquiv R A T g).symm.module S

/-- `toFinsupp` commutes with scalar multiplication. -/
@[simp, grind =] lemma toFinsupp_smul {S : Type*} [Semiring S] [Module S A] (s : S)
    (x : ShiftWitt R A T g) : (s • x).toFinsupp = s • x.toFinsupp := rfl

/-- `ofFinsupp` commutes with scalar multiplication. -/
@[simp, grind =] lemma ofFinsupp_smul {S : Type*} [Semiring S] [Module S A] (s : S) (f : ℤ →₀ A) :
    ofFinsupp (R := R) (T := T) (g := g) (s • f) = s • ofFinsupp f := rfl

/-- Compatibility of the `R`- and `A`-module actions on `ShiftWitt R A T g`. -/
instance instIsScalarTower : IsScalarTower R A (ShiftWitt R A T g) where
  smul_assoc r a x := by ext k; simp [smul_assoc]

variable (R A T g) in
/-- `S`-linear equivalence between `ℤ →₀ A` and `ShiftWitt R A T g`. -/
def ofFinsuppLinearEquiv (S : Type*) [Semiring S] [Module S A] :
    (ℤ →₀ A) ≃ₗ[S] ShiftWitt R A T g :=
  { ofFinsuppAddEquiv R A T g with map_smul' _ _ := rfl }

/-- Mode generator `gen a n` (`a : A`, `n : ℤ`) in `ShiftWitt R A T g`. -/
def gen (a : A) (n : ℤ) : ShiftWitt R A T g := ofFinsupp (Finsupp.single n a)

/-- Definitional unfolding of `ShiftWitt.gen`. -/
lemma gen_def (a : A) (n : ℤ) :
    gen (R := R) (T := T) (g := g) a n = ofFinsupp (Finsupp.single n a) := rfl

/-- The underlying `Finsupp` of `gen a n` is `Finsupp.single n a`. -/
@[simp, grind =] lemma toFinsupp_gen (a : A) (n : ℤ) :
    (gen (R := R) (T := T) (g := g) a n).toFinsupp = Finsupp.single n a := rfl

/-- `gen 0 n = 0`. -/
@[simp, grind =] lemma gen_zero_left (n : ℤ) : gen (R := R) (T := T) (g := g) 0 n = 0 := by
  ext k; simp

/-- `gen` is additive in its coefficient argument. -/
@[simp, grind =] lemma gen_add_left (a b : A) (n : ℤ) :
    gen (R := R) (T := T) (g := g) (a + b) n = gen a n + gen b n := by
  ext k; simp [Finsupp.single_add]

/-- `gen` preserves subtraction in its coefficient argument. -/
@[simp, grind =] lemma gen_sub_left (a b : A) (n : ℤ) :
    gen (R := R) (T := T) (g := g) (a - b) n = gen a n - gen b n := by
  ext k; simp [Finsupp.single_sub]

/-- `gen` preserves negation in its coefficient argument. -/
@[simp, grind =] lemma gen_neg_left (a : A) (n : ℤ) :
    gen (R := R) (T := T) (g := g) (-a) n = -gen a n := by
  ext k; simp [Finsupp.single_neg]

/-- The `A`-module action satisfies `b • gen a n = gen (b * a) n`. -/
@[simp, grind =] lemma gen_smul_left (b a : A) (n : ℤ) :
    b • gen (R := R) (T := T) (g := g) a n = gen (b * a) n := by
  ext k; simp [Finsupp.smul_single]

/-- The `R`-module action satisfies `r • gen a n = gen (r • a) n`. -/
@[simp, grind =] lemma gen_smul_left_ring (r : R) (a : A) (n : ℤ) :
    r • gen (R := R) (T := T) (g := g) a n = gen (r • a) n := by
  ext k; simp [Finsupp.smul_single]

/-- For fixed mode `n`, `a ↦ gen a n` is injective. -/
theorem gen_injective_left (n : ℤ) :
    Function.Injective (fun a : A ↦ gen (R := R) (T := T) (g := g) a n) := by
  intro a b h
  have hc := congrArg (fun x : ShiftWitt R A T g ↦ x.toFinsupp n) h
  simpa using hc

/-- Every generator `gen a n` with `a ≠ 0` is nonzero. -/
theorem gen_ne_zero {a : A} (ha : a ≠ 0) (n : ℤ) :
    gen (R := R) (T := T) (g := g) a n ≠ 0 := by
  intro h
  exact ha (gen_injective_left n (h.trans (gen_zero_left n).symm))

/-- Induction principle for `ShiftWitt R A T g` from `0`, mode generators `gen a n`, and `+`. -/
theorem induction_on {motive : ShiftWitt R A T g → Prop} (x : ShiftWitt R A T g)
    (zero : motive 0)
    (gen : ∀ (a : A) (n : ℤ), motive (gen a n))
    (add : ∀ x y, motive x → motive y → motive (x + y)) :
    motive x := by
  rcases x with ⟨f⟩
  induction f using Finsupp.induction with
  | zero => exact zero
  | single_add n a f _ _ ih =>
    have h : (⟨Finsupp.single n a + f⟩ : ShiftWitt R A T g) =
        ShiftWitt.gen a n + ⟨f⟩ := rfl
    rw [h]
    exact add _ _ (gen a n) ih

private lemma toFinsupp_sum {ι : Type*} (s : Finset ι) (f : ι → ShiftWitt R A T g) :
    (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Expansion of any element of `ShiftWitt R A T g` as a finite sum of generators over its
support. -/
theorem eq_sum_support (x : ShiftWitt R A T g) :
    x = ∑ n ∈ x.toFinsupp.support, gen (x.toFinsupp n) n := by
  ext k
  rw [toFinsupp_sum]
  simp only [toFinsupp_gen]
  exact congrArg (fun h : ℤ →₀ A ↦ h k) (Finsupp.sum_single x.toFinsupp).symm

/-- Lift an `ℤ`-indexed family of `R`-linear maps `A →ₗ[R] N` to an `R`-linear map on
`ShiftWitt R A T g`. -/
def liftLinear {N : Type*} [AddCommGroup N] [Module R N] (f : ℤ → A →ₗ[R] N) :
    ShiftWitt R A T g →ₗ[R] N :=
  (Finsupp.lsum R f).comp (ofFinsuppLinearEquiv R A T g R).symm.toLinearMap

/-- Definitional unfolding of `ShiftWitt.liftLinear`. -/
lemma liftLinear_def {N : Type*} [AddCommGroup N] [Module R N] (f : ℤ → A →ₗ[R] N) :
    liftLinear (R := R) (T := T) (g := g) f =
      (Finsupp.lsum R f).comp (ofFinsuppLinearEquiv R A T g R).symm.toLinearMap := rfl

/-- Evaluating `liftLinear f` on a generator `gen a n` yields `f n a`. -/
@[simp, grind =]
lemma liftLinear_gen {N : Type*} [AddCommGroup N] [Module R N] (f : ℤ → A →ₗ[R] N)
    (a : A) (n : ℤ) :
    liftLinear (R := R) (T := T) (g := g) f (gen a n) = f n a := by
  rw [liftLinear_def, LinearMap.comp_apply]
  change (Finsupp.lsum R f) (Finsupp.single n a) = f n a
  rw [Finsupp.lsum_apply]
  exact Finsupp.sum_single_index (by simp)

/-- Two `R`-linear maps out of `ShiftWitt R A T g` are equal iff they agree on all generators. -/
theorem linearMap_ext {N : Type*} [AddCommGroup N] [Module R N]
    {f₁ f₂ : ShiftWitt R A T g →ₗ[R] N}
    (h : ∀ (a : A) (n : ℤ), f₁ (gen a n) = f₂ (gen a n)) : f₁ = f₂ := by
  ext x
  induction x using induction_on with
  | zero => simp
  | gen a n => exact h a n
  | add x y ihx ihy => simp [ihx, ihy]

/-- Lift a `(ℤ × ℤ)`-indexed family of `R`-bilinear maps `A →ₗ[R] A →ₗ[R] N` to an `R`-bilinear
map on `ShiftWitt R A T g`. -/
def liftBilin {N : Type*} [AddCommGroup N] [Module R N]
    (f : ℤ → ℤ → A →ₗ[R] A →ₗ[R] N) :
    ShiftWitt R A T g →ₗ[R] ShiftWitt R A T g →ₗ[R] N :=
  liftLinear fun m ↦ LinearMap.flip (liftLinear fun n ↦ (f m n).flip)

/-- Evaluating `liftBilin f` on two generators `gen a m` and `gen b n` yields `f m n a b`. -/
@[simp, grind =]
lemma liftBilin_gen {N : Type*} [AddCommGroup N] [Module R N]
    (f : ℤ → ℤ → A →ₗ[R] A →ₗ[R] N) (a b : A) (m n : ℤ) :
    liftBilin (R := R) (T := T) (g := g) f (gen a m) (gen b n) = f m n a b := by
  simp [liftBilin]

/-- Two `R`-bilinear maps on `ShiftWitt R A T g` are equal iff they agree on all pairs of
generators. -/
theorem bilin_ext {N : Type*} [AddCommGroup N] [Module R N]
    {B₁ B₂ : ShiftWitt R A T g →ₗ[R] ShiftWitt R A T g →ₗ[R] N}
    (h : ∀ (a b : A) (m n : ℤ), B₁ (gen a m) (gen b n) = B₂ (gen a m) (gen b n)) :
    B₁ = B₂ :=
  linearMap_ext fun a m ↦ linearMap_ext fun b n ↦ h a b m n

end Carrier

section LieAlgebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {T : Multiplicative ℤ →* (A ≃ₐ[R] A)} {g : A}

variable (T g) in
/-- Mode-level `R`-bilinear cell `(a, b) ↦ gen (a * T_m(b) * T_m(g) - b * T_n(a) * T_n(g)) (m + n)`
defining the shift-twisted Witt Lie bracket. -/
def bracketCell (m n : ℤ) : A →ₗ[R] A →ₗ[R] ShiftWitt R A T g :=
  LinearMap.mk₂ R
    (fun a b ↦ gen (a * shift T m b * shift T m g - b * shift T n a * shift T n g) (m + n))
    (fun a₁ a₂ b ↦ by
      rw [← gen_add_left]; congr 1; simp only [map_add]; ring)
    (fun r a b ↦ by
      rw [gen_smul_left_ring]; congr 1
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_sub])
    (fun a b₁ b₂ ↦ by
      rw [← gen_add_left]; congr 1; simp only [map_add]; ring)
    (fun r a b ↦ by
      rw [gen_smul_left_ring]; congr 1
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_sub])

/-- Evaluating `bracketCell T g m n a b` yields the generator bracket formula at mode `m + n`. -/
@[simp, grind =]
lemma bracketCell_apply (m n : ℤ) (a b : A) :
    bracketCell (R := R) T g m n a b =
      gen (a * shift T m b * shift T m g - b * shift T n a * shift T n g) (m + n) := rfl

/-- The shift-twisted Witt Lie bracket as an `R`-bilinear map. -/
def bracketHom : ShiftWitt R A T g →ₗ[R] ShiftWitt R A T g →ₗ[R] ShiftWitt R A T g :=
  liftBilin (bracketCell T g)

/-- Shift-twisted Lie bracket on `ShiftWitt R A T g`. -/
instance instBracket : Bracket (ShiftWitt R A T g) (ShiftWitt R A T g) :=
  ⟨fun x y ↦ bracketHom x y⟩

/-- Definitional unfolding of the bracket on `ShiftWitt R A T g`. -/
lemma bracket_def (x y : ShiftWitt R A T g) : ⁅x, y⁆ = bracketHom x y := rfl

/-- Shift-twisted Witt commutation relation on mode generators:
`⁅gen a m, gen b n⁆ = gen (a * T_m(b) * T_m(g) - b * T_n(a) * T_n(g)) (m + n)`. -/
@[simp, grind =]
theorem lie_gen (a b : A) (m n : ℤ) :
    ⁅(gen a m : ShiftWitt R A T g), (gen b n : ShiftWitt R A T g)⁆ =
      gen (a * shift T m b * shift T m g - b * shift T n a * shift T n g) (m + n) :=
  liftBilin_gen (bracketCell T g) a b m n

/-- Self-bracket of any mode generator vanishes. -/
theorem lie_gen_self (a : A) (m : ℤ) :
    ⁅(gen a m : ShiftWitt R A T g), (gen a m : ShiftWitt R A T g)⁆ = 0 := by
  rw [lie_gen, sub_self, gen_zero_left]

/-- Skew-symmetry of the shift-twisted bracket on mode generators. -/
theorem lie_gen_add_symm (a b : A) (m n : ℤ) :
    ⁅(gen a m : ShiftWitt R A T g), (gen b n : ShiftWitt R A T g)⁆ +
      ⁅(gen b n : ShiftWitt R A T g), (gen a m : ShiftWitt R A T g)⁆ = 0 := by
  rw [lie_gen, lie_gen, add_comm n m, ← gen_add_left, sub_add_sub_cancel', sub_self,
    gen_zero_left]

/-- Exact 12-term cyclic Jacobi cancellation for mode generators in `ShiftWitt R A T g`. -/
theorem lie_gen_jacobi (a b c : A) (m n p : ℤ) :
    ⁅(gen a m : ShiftWitt R A T g),
        ⁅(gen b n : ShiftWitt R A T g), (gen c p : ShiftWitt R A T g)⁆⁆ +
      ⁅(gen b n : ShiftWitt R A T g),
        ⁅(gen c p : ShiftWitt R A T g), (gen a m : ShiftWitt R A T g)⁆⁆ +
      ⁅(gen c p : ShiftWitt R A T g),
        ⁅(gen a m : ShiftWitt R A T g), (gen b n : ShiftWitt R A T g)⁆⁆ = 0 := by
  have h1 : ⁅(gen a m : ShiftWitt R A T g),
        ⁅(gen b n : ShiftWitt R A T g), (gen c p : ShiftWitt R A T g)⁆⁆ =
      gen (a * shift T m b * shift T (m + n) c * shift T (m + n) g * shift T m g -
        a * shift T m c * shift T (m + p) b * shift T (m + p) g * shift T m g -
        b * shift T n c * shift T n g * shift T (n + p) a * shift T (n + p) g +
        c * shift T p b * shift T p g * shift T (n + p) a * shift T (n + p) g) (m + (n + p)) := by
    rw [lie_gen, lie_gen]
    congr 1
    simp only [map_sub, map_mul, shift_apply_shift]
    ring
  have h2 : ⁅(gen b n : ShiftWitt R A T g),
        ⁅(gen c p : ShiftWitt R A T g), (gen a m : ShiftWitt R A T g)⁆⁆ =
      gen (b * shift T n c * shift T (n + p) a * shift T (n + p) g * shift T n g -
        b * shift T n a * shift T (n + m) c * shift T (n + m) g * shift T n g -
        c * shift T p a * shift T p g * shift T (p + m) b * shift T (p + m) g +
        a * shift T m c * shift T m g * shift T (p + m) b * shift T (p + m) g) (m + (n + p)) := by
    rw [lie_gen, lie_gen, show n + (p + m) = m + (n + p) by omega]
    congr 1
    simp only [map_sub, map_mul, shift_apply_shift]
    ring
  have h3 : ⁅(gen c p : ShiftWitt R A T g),
        ⁅(gen a m : ShiftWitt R A T g), (gen b n : ShiftWitt R A T g)⁆⁆ =
      gen (c * shift T p a * shift T (p + m) b * shift T (p + m) g * shift T p g -
        c * shift T p b * shift T (p + n) a * shift T (p + n) g * shift T p g -
        a * shift T m b * shift T m g * shift T (m + n) c * shift T (m + n) g +
        b * shift T n a * shift T n g * shift T (m + n) c * shift T (m + n) g) (m + (n + p)) := by
    rw [lie_gen, lie_gen, show p + (m + n) = m + (n + p) by omega]
    congr 1
    simp only [map_sub, map_mul, shift_apply_shift]
    ring
  rw [h1, h2, h3, ← gen_add_left, ← gen_add_left,
    show n + m = m + n by omega, show p + n = n + p by omega, show m + p = p + m by omega]
  convert gen_zero_left (R := R) (T := T) (g := g) (m + (n + p)) using 2
  ring

/-- Skew-symmetry of the shift-twisted Lie bracket on `ShiftWitt R A T g`. -/
theorem bracket_add_symm (x y : ShiftWitt R A T g) : ⁅x, y⁆ + ⁅y, x⁆ = 0 := by
  induction x using induction_on with
  | zero => simp [bracket_def]
  | gen a m =>
    induction y using induction_on with
    | zero => simp [bracket_def]
    | gen b n => exact lie_gen_add_symm a b m n
    | add y₁ y₂ ih₁ ih₂ =>
      simp only [bracket_def, map_add, LinearMap.add_apply] at ih₁ ih₂ ⊢
      calc
        bracketHom (gen a m) y₁ + bracketHom (gen a m) y₂ +
            (bracketHom y₁ (gen a m) + bracketHom y₂ (gen a m))
          = (bracketHom (gen a m) y₁ + bracketHom y₁ (gen a m)) +
              (bracketHom (gen a m) y₂ + bracketHom y₂ (gen a m)) := by abel
        _ = 0 + 0 := by rw [ih₁, ih₂]
        _ = 0 := add_zero 0
  | add x₁ x₂ ih₁ ih₂ =>
    simp only [bracket_def, map_add, LinearMap.add_apply] at ih₁ ih₂ ⊢
    calc
      bracketHom x₁ y + bracketHom x₂ y + (bracketHom y x₁ + bracketHom y x₂)
        = (bracketHom x₁ y + bracketHom y x₁) + (bracketHom x₂ y + bracketHom y x₂) := by abel
      _ = 0 + 0 := by rw [ih₁, ih₂]
      _ = 0 := add_zero 0

/-- Cyclic Jacobi identity for arbitrary elements of `ShiftWitt R A T g`. -/
theorem bracket_jacobi_cyclic (x y z : ShiftWitt R A T g) :
    ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0 := by
  induction x using induction_on with
  | zero => simp [bracket_def]
  | gen a m =>
    induction y using induction_on with
    | zero => simp [bracket_def]
    | gen b n =>
      induction z using induction_on with
      | zero => simp [bracket_def]
      | gen c p => exact lie_gen_jacobi a b c m n p
      | add z₁ z₂ ih₁ ih₂ =>
        let gm : ShiftWitt R A T g := gen a m
        let gn : ShiftWitt R A T g := gen b n
        have hstep : ⁅gm, ⁅gn, z₁ + z₂⁆⁆ + ⁅gn, ⁅z₁ + z₂, gm⁆⁆ + ⁅z₁ + z₂, ⁅gm, gn⁆⁆ =
            (⁅gm, ⁅gn, z₁⁆⁆ + ⁅gn, ⁅z₁, gm⁆⁆ + ⁅z₁, ⁅gm, gn⁆⁆) +
            (⁅gm, ⁅gn, z₂⁆⁆ + ⁅gn, ⁅z₂, gm⁆⁆ + ⁅z₂, ⁅gm, gn⁆⁆) := by
          simp only [bracket_def, map_add, LinearMap.add_apply]; abel
        rw [hstep, ih₁, ih₂, add_zero]
    | add y₁ y₂ ih₁ ih₂ =>
      let gm : ShiftWitt R A T g := gen a m
      have hstep : ⁅gm, ⁅y₁ + y₂, z⁆⁆ + ⁅y₁ + y₂, ⁅z, gm⁆⁆ + ⁅z, ⁅gm, y₁ + y₂⁆⁆ =
          (⁅gm, ⁅y₁, z⁆⁆ + ⁅y₁, ⁅z, gm⁆⁆ + ⁅z, ⁅gm, y₁⁆⁆) +
          (⁅gm, ⁅y₂, z⁆⁆ + ⁅y₂, ⁅z, gm⁆⁆ + ⁅z, ⁅gm, y₂⁆⁆) := by
        simp only [bracket_def, map_add, LinearMap.add_apply]; abel
      rw [hstep, ih₁, ih₂, add_zero]
  | add x₁ x₂ ih₁ ih₂ =>
    have hstep : ⁅x₁ + x₂, ⁅y, z⁆⁆ + ⁅y, ⁅z, x₁ + x₂⁆⁆ + ⁅z, ⁅x₁ + x₂, y⁆⁆ =
        (⁅x₁, ⁅y, z⁆⁆ + ⁅y, ⁅z, x₁⁆⁆ + ⁅z, ⁅x₁, y⁆⁆) +
        (⁅x₂, ⁅y, z⁆⁆ + ⁅y, ⁅z, x₂⁆⁆ + ⁅z, ⁅x₂, y⁆⁆) := by
      simp only [bracket_def, map_add, LinearMap.add_apply]; abel
    rw [hstep, ih₁, ih₂, add_zero]

/-- `ShiftWitt R A T g` is a Lie ring over any commutative ring `R`. -/
instance instLieRing : LieRing (ShiftWitt R A T g) where
  add_lie _ _ _ := by simp only [bracket_def, map_add, LinearMap.add_apply]
  lie_add _ _ _ := by simp only [bracket_def, map_add]
  lie_self x := by
    induction x using induction_on with
    | zero => simp [bracket_def]
    | gen a m => exact lie_gen_self a m
    | add x₁ x₂ ih₁ ih₂ =>
      have hsym := bracket_add_symm x₁ x₂
      simp only [bracket_def, map_add, LinearMap.add_apply] at ih₁ ih₂ hsym ⊢
      have h0 : (bracketHom x₁) x₁ + (bracketHom x₂) x₂ +
          ((bracketHom x₁) x₂ + (bracketHom x₂) x₁) = 0 := by
        rw [ih₁, ih₂, hsym, add_zero, add_zero]
      rw [← h0]; abel
  leibniz_lie x y z := by
    have hcyc := bracket_jacobi_cyclic x y z
    have hzx : ⁅z, ⁅x, y⁆⁆ = -⁅⁅x, y⁆, z⁆ :=
      eq_neg_of_add_eq_zero_left (bracket_add_symm z ⁅x, y⁆)
    have hxz : ⁅x, z⁆ = -⁅z, x⁆ :=
      eq_neg_of_add_eq_zero_left (bracket_add_symm x z)
    have hyxz : ⁅y, ⁅x, z⁆⁆ = -⁅y, ⁅z, x⁆⁆ := by
      rw [hxz]; simp only [bracket_def, map_neg]
    rw [hzx] at hcyc
    have hgoal : ⁅x, ⁅y, z⁆⁆ - (⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆) = 0 := by
      rw [hyxz]
      convert hcyc using 1
      abel
    exact sub_eq_zero.mp hgoal

/-- `ShiftWitt R A T g` is an `R`-Lie algebra over any commutative ring `R`. -/
instance instLieAlgebra : LieAlgebra R (ShiftWitt R A T g) where
  lie_smul r x y := by simp only [bracket_def, map_smul]

/-- Functoriality of `ShiftWitt` along an `R`-algebra homomorphism `φ : A →ₐ[R] A'` intertwining
the shift actions and weight elements. -/
def mapAlgHom {A' : Type*} [CommRing A'] [Algebra R A']
    {T' : Multiplicative ℤ →* (A' ≃ₐ[R] A')} {g' : A'}
    (φ : A →ₐ[R] A') (hT : ∀ (m : ℤ) (a : A), φ (shift T m a) = shift T' m (φ a))
    (hg : φ g = g') :
    ShiftWitt R A T g →ₗ⁅R⁆ ShiftWitt R A' T' g' :=
  let F : ShiftWitt R A T g →ₗ[R] ShiftWitt R A' T' g' :=
    liftLinear (R := R) (T := T) (g := g) (N := ShiftWitt R A' T' g') fun m ↦
      { toFun := fun a ↦ gen (R := R) (T := T') (g := g') (φ a) m
        map_add' := fun a₁ a₂ ↦ by simp [map_add]
        map_smul' := fun r a ↦ by simp [map_smul] }
  { toLinearMap := F
    map_lie' := fun {x y} ↦ by
      change F ⁅x, y⁆ = ⁅F x, F y⁆
      have hgen : ∀ (a : A) (m : ℤ), F (gen a m) = gen (φ a) m :=
        fun a m ↦ liftLinear_gen _ a m
      induction x using induction_on with
      | zero => simp
      | gen a m =>
        induction y using induction_on with
        | zero => simp
        | gen b n =>
          simp only [hgen, lie_gen, map_sub, map_mul, hT, hg]
        | add y₁ y₂ ih₁ ih₂ => simp [lie_add, map_add, ih₁, ih₂]
      | add x₁ x₂ ih₁ ih₂ => simp [add_lie, map_add, ih₁, ih₂] }

/-- Evaluating `mapAlgHom φ hT hg` on a generator `gen a m` yields `gen (φ a) m`. -/
@[simp, grind =]
lemma mapAlgHom_gen {A' : Type*} [CommRing A'] [Algebra R A']
    {T' : Multiplicative ℤ →* (A' ≃ₐ[R] A')} {g' : A'}
    (φ : A →ₐ[R] A') (hT : ∀ (m : ℤ) (a : A), φ (shift T m a) = shift T' m (φ a))
    (hg : φ g = g') (a : A) (m : ℤ) :
    mapAlgHom φ hT hg (gen a m) = gen (φ a) m := by
  change liftLinear (R := R) (T := T) (g := g) (N := ShiftWitt R A' T' g') _ (gen a m) = _
  simp

/-- `mapAlgHom φ hT hg` is injective whenever `φ` is injective. -/
theorem mapAlgHom_injective {A' : Type*} [CommRing A'] [Algebra R A']
    {T' : Multiplicative ℤ →* (A' ≃ₐ[R] A')} {g' : A'}
    (φ : A →ₐ[R] A') (hT : ∀ (m : ℤ) (a : A), φ (shift T m a) = shift T' m (φ a))
    (hg : φ g = g') (hφ : Function.Injective φ) :
    Function.Injective (mapAlgHom φ hT hg) := by
  intro x y hxy
  ext k
  have hk := congrArg (fun z : ShiftWitt R A' T' g' ↦ z.toFinsupp k) hxy
  have hcoord : ∀ z : ShiftWitt R A T g, (mapAlgHom φ hT hg z).toFinsupp k = φ (z.toFinsupp k) := by
    intro z
    induction z using induction_on with
    | zero => simp
    | gen a m =>
      rw [mapAlgHom_gen, toFinsupp_gen, toFinsupp_gen]
      by_cases hkm : k = m
      · subst hkm; simp
      · simp [hkm]
    | add z₁ z₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  rw [hcoord x, hcoord y] at hk
  exact hφ hk

/-- Functoriality of `ShiftWitt` along an `R`-algebra equivalence `φ : A ≃ₐ[R] A'` intertwining
the shift actions and weight elements. -/
def mapAlgEquiv {A' : Type*} [CommRing A'] [Algebra R A']
    {T' : Multiplicative ℤ →* (A' ≃ₐ[R] A')} {g' : A'}
    (φ : A ≃ₐ[R] A') (hT : ∀ (m : ℤ) (a : A), φ (shift T m a) = shift T' m (φ a))
    (hg : φ g = g') :
    ShiftWitt R A T g ≃ₗ⁅R⁆ ShiftWitt R A' T' g' :=
  have hT₁ : ∀ (m : ℤ) (a : A), φ.toAlgHom (shift T m a) = shift T' m (φ.toAlgHom a) :=
    fun m a ↦ hT m a
  have hT₂ : ∀ (m : ℤ) (a' : A'),
      φ.symm.toAlgHom (shift T' m a') = shift T m (φ.symm.toAlgHom a') := by
    intro m a'
    apply φ.injective
    simp [hT]
  have hg₁ : φ.toAlgHom g = g' := hg
  have hg₂ : φ.symm.toAlgHom g' = g := by
    apply φ.injective
    simp [hg]
  let f := mapAlgHom φ.toAlgHom hT₁ hg₁
  let f' := mapAlgHom φ.symm.toAlgHom hT₂ hg₂
  { toLinearMap := f.toLinearMap
    invFun := f'
    map_lie' := fun {x y} ↦ LieHom.map_lie f x y
    left_inv := fun x ↦ by
      change f' (f x) = x
      induction x using induction_on with
      | zero => simp [f, f']
      | gen a m => dsimp only [f, f']; rw [mapAlgHom_gen, mapAlgHom_gen]; simp
      | add x₁ x₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    right_inv := fun y ↦ by
      change f (f' y) = y
      induction y using induction_on with
      | zero => simp [f, f']
      | gen a' m => dsimp only [f, f']; rw [mapAlgHom_gen, mapAlgHom_gen]; simp
      | add y₁ y₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂] }

/-- Evaluating `mapAlgEquiv φ hT hg` on `gen a m` yields `gen (φ a) m`. -/
@[simp, grind =]
lemma mapAlgEquiv_gen {A' : Type*} [CommRing A'] [Algebra R A']
    {T' : Multiplicative ℤ →* (A' ≃ₐ[R] A')} {g' : A'}
    (φ : A ≃ₐ[R] A') (hT : ∀ (m : ℤ) (a : A), φ (shift T m a) = shift T' m (φ a))
    (hg : φ g = g') (a : A) (m : ℤ) :
    mapAlgEquiv φ hT hg (gen a m) = gen (φ a) m :=
  mapAlgHom_gen φ.toAlgHom hT hg a m

end LieAlgebra

section StarProduct

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (T : Multiplicative ℤ →* (A ≃ₐ[R] A)) (g : A)

/-- The multi-Lie (`★_{p,q}`) product on `A` associated to mode indices `p, q : ℤ`:
`a ★_{p,q} b = (a * T_p(b) * T_p(g) - b * T_q(a) * T_q(g)) * Ring.inverse (T_p(g) - T_q(g))`. -/
def starProd (p q : ℤ) (a b : A) : A :=
  (a * shift T p b * shift T p g - b * shift T q a * shift T q g) *
    Ring.inverse (shift T p g - shift T q g)

/-- Definitional unfolding of `ShiftWitt.starProd`. -/
lemma starProd_def (p q : ℤ) (a b : A) :
    starProd T g p q a b =
      (a * shift T p b * shift T p g - b * shift T q a * shift T q g) *
        Ring.inverse (shift T p g - shift T q g) := rfl

/-- On equal modes `p = q`, `starProd T g p p a b = 0`. -/
@[simp, grind =]
lemma starProd_self (p : ℤ) (a b : A) : starProd T g p p a b = 0 := by
  simp [starProd_def]

/-- `starProd T g p q a b` is invariant under simultaneous exchange `(a, p) ↔ (b, q)`. -/
lemma starProd_comm (p q : ℤ) (a b : A) :
    starProd T g q p b a = starProd T g p q a b := by
  rw [starProd_def, starProd_def]
  have hneg : shift T q g - shift T p g = -(shift T p g - shift T q g) := by ring
  rw [hneg]
  by_cases hu : IsUnit (shift T p g - shift T q g)
  · have hu' : IsUnit (-(shift T p g - shift T q g)) := hu.neg
    have hinv : Ring.inverse (-(shift T p g - shift T q g)) =
        -Ring.inverse (shift T p g - shift T q g) := by
      apply hu'.mul_left_cancel
      rw [Ring.mul_inverse_cancel _ hu', neg_mul_neg, Ring.mul_inverse_cancel _ hu]
    rw [hinv]
    ring
  · have hu' : ¬ IsUnit (-(shift T p g - shift T q g)) := fun h ↦ hu (by simpa using h.neg)
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu']
    simp

/-- **Multi-Lie (`★_{p,q}`) factorization identity**: whenever `shift T p g - shift T q g` is
a unit in `A`, the generator bracket `⁅gen a p, gen b q⁆` equals the `A`-scalar multiple
`(starProd T g p q a b) • ⁅gen 1 p, gen 1 q⁆`. -/
theorem lie_gen_eq_starProd_smul (p q : ℤ) (a b : A)
    (h : IsUnit (shift T p g - shift T q g)) :
    ⁅(gen a p : ShiftWitt R A T g), (gen b q : ShiftWitt R A T g)⁆ =
      (starProd T g p q a b) •
        ⁅(gen 1 p : ShiftWitt R A T g), (gen 1 q : ShiftWitt R A T g)⁆ := by
  simp only [lie_gen, map_one, one_mul, gen_smul_left, starProd_def,
    mul_assoc, Ring.inverse_mul_cancel _ h, mul_one]

end StarProduct

/-- Over a field `A`, whenever `shift T p g ≠ shift T q g`, `⁅gen a p, gen b q⁆` factors as
`(starProd T g p q a b) • ⁅gen 1 p, gen 1 q⁆`. -/
theorem lie_gen_eq_starProd_smul_of_ne {K A : Type*} [CommRing K] [Field A] [Algebra K A]
    (T : Multiplicative ℤ →* (A ≃ₐ[K] A)) (g : A) {p q : ℤ} (a b : A)
    (h : shift T p g ≠ shift T q g) :
    ⁅(gen a p : ShiftWitt K A T g), (gen b q : ShiftWitt K A T g)⁆ =
      (starProd T g p q a b) •
        ⁅(gen 1 p : ShiftWitt K A T g), (gen 1 q : ShiftWitt K A T g)⁆ :=
  lie_gen_eq_starProd_smul T g p q a b (IsUnit.mk0 _ (sub_ne_zero.mpr h))

section OperatorRep

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) [CommRing R]

/-- The additive `ℤ`-action on `ℤ → R` by index translation `(m, ϕ) ↦ (k ↦ ϕ (k + m.toAdd))`. -/
def intShiftAction : Multiplicative ℤ →* ((ℤ → R) ≃ₐ[R] (ℤ → R)) where
  toFun m :=
    { toFun := fun ϕ k ↦ ϕ (k + m.toAdd)
      invFun := fun ϕ k ↦ ϕ (k - m.toAdd)
      left_inv := fun ϕ ↦ funext fun k ↦ by simp
      right_inv := fun ϕ ↦ funext fun k ↦ by simp
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  map_one' := by ext ϕ k; simp
  map_mul' m n := by ext ϕ k; exact congrArg ϕ (add_assoc k m.toAdd n.toAdd).symm

/-- Definitional unfolding of `ShiftWitt.intShiftAction`. -/
lemma intShiftAction_def (m : Multiplicative ℤ) (ϕ : ℤ → R) (k : ℤ) :
    intShiftAction R m ϕ k = ϕ (k + m.toAdd) := rfl

/-- Evaluating `intShiftAction R m ϕ` at `k` gives `ϕ (k + m.toAdd)`. -/
@[simp, grind =]
lemma intShiftAction_apply (m : Multiplicative ℤ) (ϕ : ℤ → R) (k : ℤ) :
    intShiftAction R m ϕ k = ϕ (k + m.toAdd) := rfl

/-- Evaluating `shift (intShiftAction R) m ϕ` at `k` gives `ϕ (k + m)`. -/
@[simp, grind =]
lemma shift_intShiftAction_apply (m : ℤ) (ϕ : ℤ → R) (k : ℤ) :
    shift (intShiftAction R) m ϕ k = ϕ (k + m) := rfl

/-- The `R`-Lie algebra representation of `ShiftWitt R (ℤ → R) (intShiftAction R) g` on the
Laurent polynomial algebra `AddMonoidAlgebra R ℤ`, sending `gen ϕ n` to
`single k r ↦ single (k + n) (-(ϕ k * g k) * r)`. -/
def toEnd (g : ℤ → R) :
    ShiftWitt R (ℤ → R) (intShiftAction R) g →ₗ⁅R⁆ Module.End R (AddMonoidAlgebra R ℤ) :=
  let toEndRaw (n : ℤ) (ϕ : ℤ → R) (f : AddMonoidAlgebra R ℤ) : AddMonoidAlgebra R ℤ :=
    AddMonoidAlgebra.ofCoeff
      (f.coeff.sum fun k r ↦ Finsupp.single (k + n) (-(ϕ k * g k) * r))
  have hcoeff : ∀ (n : ℤ) (ϕ : ℤ → R) (f : AddMonoidAlgebra R ℤ) (i : ℤ),
      (toEndRaw n ϕ f).coeff i = -(ϕ (i - n) * g (i - n)) * f.coeff (i - n) := by
    intro n ϕ f i
    change (f.coeff.sum fun k r ↦ Finsupp.single (k + n) (-(ϕ k * g k) * r)) i = _
    rw [Finsupp.sum_apply, Finsupp.sum_eq_single (i - n)]
    · rw [show i - n + n = i by omega, Finsupp.single_eq_same]
    · intro k _ hk; exact Finsupp.single_eq_of_ne (by omega)
    · intro _; simp
  let toEndFun (n : ℤ) (ϕ : ℤ → R) : Module.End R (AddMonoidAlgebra R ℤ) :=
    { toFun := toEndRaw n ϕ
      map_add' := fun f₁ f₂ ↦ by
        apply AddMonoidAlgebra.coeff_inj.mp; ext i
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hcoeff]; ring
      map_smul' := fun r f ↦ by
        apply AddMonoidAlgebra.coeff_inj.mp; ext i
        simp only [RingHom.id_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
          smul_eq_mul, hcoeff]; ring }
  let toEndGen (n : ℤ) : (ℤ → R) →ₗ[R] Module.End R (AddMonoidAlgebra R ℤ) :=
    { toFun := toEndFun n
      map_add' := fun ϕ₁ ϕ₂ ↦ by
        refine LinearMap.ext fun f ↦ AddMonoidAlgebra.coeff_inj.mp (Finsupp.ext fun i ↦ ?_)
        simp only [LinearMap.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        change (toEndRaw n (ϕ₁ + ϕ₂) f).coeff i =
          (toEndRaw n ϕ₁ f).coeff i + (toEndRaw n ϕ₂ f).coeff i
        simp only [hcoeff, Pi.add_apply]; ring
      map_smul' := fun c ϕ ↦ by
        refine LinearMap.ext fun f ↦ AddMonoidAlgebra.coeff_inj.mp (Finsupp.ext fun i ↦ ?_)
        simp only [RingHom.id_apply, LinearMap.smul_apply, AddMonoidAlgebra.coeff_smul,
          Finsupp.smul_apply, smul_eq_mul]
        change (toEndRaw n (c • ϕ) f).coeff i = c * (toEndRaw n ϕ f).coeff i
        simp only [hcoeff, Pi.smul_apply, smul_eq_mul]; ring }
  { toLinearMap := liftLinear (T := intShiftAction R) (g := g) toEndGen
    map_lie' := fun {x y} ↦ by
      change liftLinear (T := intShiftAction R) (g := g) toEndGen ⁅x, y⁆ =
        ⁅liftLinear (T := intShiftAction R) (g := g) toEndGen x,
          liftLinear (T := intShiftAction R) (g := g) toEndGen y⁆
      induction x using induction_on with
      | zero => simp
      | gen ϕ m =>
        induction y using induction_on with
        | zero => simp
        | gen ψ n =>
          refine LinearMap.ext fun f ↦ AddMonoidAlgebra.coeff_inj.mp (Finsupp.ext fun i ↦ ?_)
          simp only [liftLinear_gen, lie_gen, LieRing.of_associative_ring_bracket,
            mul_apply_eq_comp, LinearMap.sub_apply, AddMonoidAlgebra.coeff_sub,
            Finsupp.sub_apply]
          change (toEndRaw (m + n) _ f).coeff i =
            (toEndRaw m ϕ (toEndRaw n ψ f)).coeff i -
              (toEndRaw n ψ (toEndRaw m ϕ f)).coeff i
          simp only [hcoeff, Pi.sub_apply, Pi.mul_apply, shift_intShiftAction_apply,
            show i - (m + n) + m = i - n by omega, show i - (m + n) + n = i - m by omega,
            show i - m - n = i - (m + n) by omega, show i - n - m = i - (m + n) by omega]
          ring
        | add y₁ y₂ ih₁ ih₂ => simp [lie_add, map_add, ih₁, ih₂]
      | add x₁ x₂ ih₁ ih₂ => simp [add_lie, map_add, ih₁, ih₂] }

/-- Coefficient formula for `toEnd R g (gen ϕ n) f` in `AddMonoidAlgebra R ℤ`. -/
@[simp, grind =]
theorem coeff_toEnd_gen (g : ℤ → R) (ϕ : ℤ → R) (n : ℤ) (f : AddMonoidAlgebra R ℤ) (i : ℤ) :
    (toEnd R g (gen ϕ n) f).coeff i = -(ϕ (i - n) * g (i - n)) * f.coeff (i - n) := by
  unfold toEnd
  dsimp only
  change (liftLinear (T := intShiftAction R) (g := g)
    (N := Module.End R (AddMonoidAlgebra R ℤ)) _ (gen ϕ n) f).coeff i = _
  rw [liftLinear_gen]
  change (f.coeff.sum fun k r ↦ Finsupp.single (k + n) (-(ϕ k * g k) * r)) i = _
  rw [Finsupp.sum_apply, Finsupp.sum_eq_single (i - n)]
  · rw [show i - n + n = i by omega, Finsupp.single_eq_same]
  · intro k _ hk; exact Finsupp.single_eq_of_ne (by omega)
  · intro _; simp

/-- Action of `toEnd R g (gen ϕ n)` on a Laurent monomial `AddMonoidAlgebra.single k r`. -/
@[grind =]
theorem toEnd_gen_single (g : ℤ → R) (ϕ : ℤ → R) (n k : ℤ) (r : R) :
    toEnd R g (gen ϕ n) (AddMonoidAlgebra.single k r) =
      AddMonoidAlgebra.single (k + n) (-(ϕ k * g k) * r) := by
  apply AddMonoidAlgebra.coeff_inj.mp
  ext i
  rw [coeff_toEnd_gen, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
  by_cases hik : i = k + n
  · subst hik; simp
  · have hne1 : k ≠ i - n := fun h ↦ hik (by omega)
    have hne2 : k + n ≠ i := fun h ↦ hik h.symm
    rw [Finsupp.single_eq_of_ne hne1.symm, Finsupp.single_eq_of_ne hne2.symm, mul_zero]

/-- **Injectivity of the operator representation**: if `g k` is regular in `R` for every
`k : ℤ`, then `toEnd R g` is injective. -/
theorem toEnd_injective {g : ℤ → R} (hg : ∀ k : ℤ, IsRegular (g k)) :
    Function.Injective (toEnd R g) := by
  rw [← LieHom.ker_eq_bot, LieSubmodule.eq_bot_iff]
  intro x hx
  rw [LieHom.mem_ker] at hx
  ext n k
  rw [toFinsupp_zero, Finsupp.coe_zero, Pi.zero_apply, Pi.zero_apply]
  have hsingle : ∀ z : ShiftWitt R (ℤ → R) (intShiftAction R) g,
      (toEnd R g z (AddMonoidAlgebra.single k 1)).coeff (k + n) = -(z.toFinsupp n k * g k) := by
    intro z
    induction z using induction_on with
    | zero => simp
    | gen ϕ m =>
      rw [toEnd_gen_single, mul_one, AddMonoidAlgebra.coeff_single, toFinsupp_gen]
      by_cases hmn : m = n
      · subst hmn; simp
      · have hne : k + n ≠ k + m := by omega
        rw [Finsupp.single_eq_of_ne (Ne.symm hmn), Finsupp.single_eq_of_ne hne]
        simp
    | add z₁ z₂ ih₁ ih₂ =>
      simp only [map_add, LinearMap.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        ih₁, ih₂, toFinsupp_add, Pi.add_apply]
      ring
  have h0 := congrArg (fun f : AddMonoidAlgebra R ℤ ↦ f.coeff (k + n))
    (LinearMap.congr_fun hx (AddMonoidAlgebra.single k 1))
  rw [hsingle x, LinearMap.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
    Pi.zero_apply, neg_eq_zero] at h0
  exact (hg k).right (h0.trans (zero_mul (g k)).symm)

/-- Over an integral domain `R`, `toEnd R g` is injective whenever `g k ≠ 0` for all `k : ℤ`. -/
theorem toEnd_injective_of_ne_zero [IsDomain R] {g : ℤ → R} (hg : ∀ k : ℤ, g k ≠ 0) :
    Function.Injective (toEnd R g) :=
  toEnd_injective R fun k ↦
    ⟨fun _ _ h ↦ mul_left_cancel₀ (hg k) h, fun _ _ h ↦ mul_right_cancel₀ (hg k) h⟩

end OperatorRep

section ClassicalWittWeight

variable (R : Type*) [CommRing R]

/-- The classical Witt weight function `k ↦ (k : R)` on `ℤ`. -/
def wittWeight : ℤ → R := fun k ↦ (k : R)

/-- Definitional unfolding of `ShiftWitt.wittWeight`. -/
lemma wittWeight_def : wittWeight R = fun k : ℤ ↦ (k : R) := rfl

/-- Evaluating `ShiftWitt.wittWeight R` at `k : ℤ` yields `(k : R)`. -/
@[simp, grind =]
lemma wittWeight_apply (k : ℤ) : wittWeight R k = (k : R) := rfl

/-- For the classical Witt weight `wittWeight R k = (k : R)`, constant generators satisfy
`⁅gen 1 m, gen 1 n⁆ = (m - n) • gen 1 (m + n)`. -/
@[grind =]
theorem lie_wittWeight_gen (m n : ℤ) :
    ⁅(gen (1 : ℤ → R) m : ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R)),
      (gen (1 : ℤ → R) n : ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R))⁆ =
      (m - n) • gen (1 : ℤ → R) (m + n) := by
  apply ShiftWitt.ext
  apply Finsupp.ext
  intro j
  by_cases hjm : j = m + n
  · subst hjm
    ext k
    simp only [lie_gen, toFinsupp_zsmul, toFinsupp_gen, Finsupp.single_eq_same,
      Finsupp.smul_apply, Pi.smul_apply, zsmul_eq_mul, Pi.sub_apply, Pi.mul_apply, Pi.one_apply,
      one_mul, shift_intShiftAction_apply, wittWeight_apply]
    push_cast; ring
  · rw [lie_gen, toFinsupp_zsmul, toFinsupp_gen, toFinsupp_gen, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne hjm, Finsupp.single_eq_of_ne hjm, smul_zero]

/-- Action of `toEnd R (wittWeight R) (gen 1 n)` on a Laurent monomial `single k r`, matching
the classical Witt derivation `-z^{n+1} d/dz`. -/
theorem toEnd_wittWeight_gen_single (n k : ℤ) (r : R) :
    toEnd R (wittWeight R) (gen (1 : ℤ → R) n) (AddMonoidAlgebra.single k r) =
      AddMonoidAlgebra.single (k + n) ((-k) • r) := by
  rw [toEnd_gen_single]
  simp only [Pi.one_apply, one_mul, wittWeight_apply, neg_smul, zsmul_eq_mul, neg_mul]

end ClassicalWittWeight

section DiagonalCutoff

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {T : Multiplicative ℤ →* (A ≃ₐ[R] A)} {g : A}

/-- Underlying finitely supported truncation of `x` to modes `m` with `|m| ≤ N`. -/
def modeTruncFinsupp (N : ℕ) (x : ShiftWitt R A T g) : ℤ →₀ A :=
  Finsupp.onFinset (Finset.Icc (-(N : ℤ)) (N : ℤ))
    (fun m ↦ if |m| ≤ (N : ℤ) then x.toFinsupp m else 0)
    (fun m hm ↦ by
      simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hm
      rw [Finset.mem_Icc, ← abs_le]
      exact hm.1)

/-- Evaluating `modeTruncFinsupp N x` at `m : ℤ`. -/
@[simp, grind =]
lemma modeTruncFinsupp_apply (N : ℕ) (x : ShiftWitt R A T g) (m : ℤ) :
    modeTruncFinsupp N x m = if |m| ≤ (N : ℤ) then x.toFinsupp m else 0 :=
  Finsupp.onFinset_apply

/-- Mode truncation projecting `ShiftWitt R A T g` onto modes `m` with `|m| ≤ N`. -/
def modeTrunc (N : ℕ) : ShiftWitt R A T g →ₗ[R] ShiftWitt R A T g where
  toFun x := ofFinsupp (modeTruncFinsupp N x)
  map_add' x y := by
    apply ShiftWitt.ext
    apply Finsupp.ext
    intro m
    simp only [toFinsupp_ofFinsupp, modeTruncFinsupp_apply, toFinsupp_add, Finsupp.add_apply]
    split_ifs <;> simp
  map_smul' r x := by
    apply ShiftWitt.ext
    apply Finsupp.ext
    intro m
    simp only [RingHom.id_apply, toFinsupp_ofFinsupp, modeTruncFinsupp_apply, toFinsupp_smul,
      Finsupp.smul_apply]
    split_ifs <;> simp

/-- Coefficient evaluation of `ShiftWitt.modeTrunc N x`. -/
@[simp, grind =]
lemma toFinsupp_modeTrunc (N : ℕ) (x : ShiftWitt R A T g) (m : ℤ) :
    (modeTrunc N x).toFinsupp m = if |m| ≤ (N : ℤ) then x.toFinsupp m else 0 :=
  modeTruncFinsupp_apply N x m

/-- Naive diagonal mode-cutoff bracket at degree bound `N`: truncates inputs and outputs to
`|m| ≤ N`. -/
def diagCutoffBracket (N : ℕ) (x y : ShiftWitt R A T g) : ShiftWitt R A T g :=
  modeTrunc N ⁅modeTrunc N x, modeTrunc N y⁆

/-- Definitional unfolding of `ShiftWitt.diagCutoffBracket`. -/
lemma diagCutoffBracket_def (N : ℕ) (x y : ShiftWitt R A T g) :
    diagCutoffBracket N x y = modeTrunc N ⁅modeTrunc N x, modeTrunc N y⁆ := rfl

end DiagonalCutoff

/-- **Diagonal mode-cutoff sharpness**: over every nontrivial commutative ring `R`, the naive
degree-`1` diagonal cutoff bracket fails the Jacobi identity on `ShiftWitt`. -/
theorem exists_not_leibniz_lie_diag_cutoff (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ x y z : ShiftWitt R (ℤ → R) (intShiftAction R) (1 : ℤ → R),
      diagCutoffBracket 1 x (diagCutoffBracket 1 y z) +
        diagCutoffBracket 1 y (diagCutoffBracket 1 z x) +
        diagCutoffBracket 1 z (diagCutoffBracket 1 x y) ≠ 0 := by
  let ψ : ℤ → R := fun k ↦ if k = 1 then 1 else 0
  let x : ShiftWitt R (ℤ → R) (intShiftAction R) (1 : ℤ → R) := gen 1 1
  let y : ShiftWitt R (ℤ → R) (intShiftAction R) (1 : ℤ → R) := gen ψ 1
  let z : ShiftWitt R (ℤ → R) (intShiftAction R) (1 : ℤ → R) := gen 1 (-1)
  have hx : modeTrunc 1 x = x := by
    apply ShiftWitt.ext; apply Finsupp.ext; intro m
    rw [toFinsupp_modeTrunc, toFinsupp_gen]
    by_cases hm : m = 1
    · subst hm; simp
    · rw [Finsupp.single_eq_of_ne hm, ite_self]
  have hy : modeTrunc 1 y = y := by
    apply ShiftWitt.ext; apply Finsupp.ext; intro m
    rw [toFinsupp_modeTrunc, toFinsupp_gen]
    by_cases hm : m = 1
    · subst hm; simp
    · rw [Finsupp.single_eq_of_ne hm, ite_self]
  have hz : modeTrunc 1 z = z := by
    apply ShiftWitt.ext; apply Finsupp.ext; intro m
    rw [toFinsupp_modeTrunc, toFinsupp_gen]
    by_cases hm : m = -1
    · subst hm; simp
    · rw [Finsupp.single_eq_of_ne hm, ite_self]
  have hxy : diagCutoffBracket 1 x y = 0 := by
    rw [diagCutoffBracket, hx, hy]
    apply ShiftWitt.ext; apply Finsupp.ext; intro m
    rw [toFinsupp_modeTrunc, toFinsupp_zero, Finsupp.coe_zero]
    split_ifs with hm
    · rw [abs_le] at hm
      dsimp only [x, y]
      rw [lie_gen, toFinsupp_gen, Finsupp.single_eq_of_ne (by omega : m ≠ 1 + 1)]
      rfl
    · rfl
  have htrunc_eq : modeTrunc 1 ⁅y, z⁆ = ⁅y, z⁆ := by
    apply ShiftWitt.ext; apply Finsupp.ext; intro m
    rw [toFinsupp_modeTrunc]
    by_cases hm : m = 0
    · subst hm; simp
    · dsimp only [y, z]
      rw [lie_gen, toFinsupp_gen, Finsupp.single_eq_of_ne (by omega : m ≠ 1 + (-1)), ite_self]
  have htrunc_zx : modeTrunc 1 ⁅z, x⁆ = ⁅z, x⁆ := by
    apply ShiftWitt.ext; apply Finsupp.ext; intro m
    rw [toFinsupp_modeTrunc]
    by_cases hm : m = 0
    · subst hm; simp
    · dsimp only [z, x]
      rw [lie_gen, toFinsupp_gen, Finsupp.single_eq_of_ne (by omega : m ≠ (-1) + 1), ite_self]
  have hyz : diagCutoffBracket 1 y z = ⁅y, z⁆ := by
    rw [diagCutoffBracket, hy, hz, htrunc_eq]
  have hzx : diagCutoffBracket 1 z x = ⁅z, x⁆ := by
    rw [diagCutoffBracket, hz, hx, htrunc_zx]
  refine ⟨x, y, z, fun hzero ↦ ?_⟩
  have hcoord := congrArg (fun u : ShiftWitt R (ℤ → R) (intShiftAction R) (1 : ℤ → R) ↦
    u.toFinsupp 1 0) hzero
  rw [hyz, hzx, hxy, diagCutoffBracket, diagCutoffBracket, diagCutoffBracket,
    hx, hy, hz, htrunc_eq, htrunc_zx] at hcoord
  have h0 : modeTrunc 1 ⁅z, modeTrunc 1 (0 : ShiftWitt R (ℤ → R) (intShiftAction R) (1 : ℤ → R))⁆ =
      0 := by
    rw [map_zero, lie_zero, map_zero]
  rw [h0, add_zero, ← map_add] at hcoord
  have hjac : ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ = -⁅z, ⁅x, y⁆⁆ :=
    eq_neg_of_add_eq_zero_left (bracket_jacobi_cyclic x y z)
  rw [hjac, map_neg, toFinsupp_neg, Finsupp.neg_apply, Pi.neg_apply, toFinsupp_modeTrunc] at hcoord
  simp only [Nat.cast_one, abs_one, le_refl, ↓reduceIte, toFinsupp_zero, Finsupp.coe_zero,
    Pi.zero_apply] at hcoord
  have hval : ⁅z, ⁅x, y⁆⁆.toFinsupp 1 0 = -1 := by
    dsimp only [x, y, z]
    rw [lie_gen, lie_gen, toFinsupp_gen]
    simp only [show (-1 : ℤ) + (1 + 1) = 1 by omega, Finsupp.single_eq_same,
      Pi.sub_apply, Pi.mul_apply, Pi.one_apply, shift_intShiftAction_apply, one_mul, mul_one]
    simp only [ψ]
    norm_num
  rw [hval, neg_neg] at hcoord
  exact one_ne_zero hcoord

end ShiftWitt

end LieAlgebra

namespace FormalWitt

section PolyWitt

variable (R : Type*) [CommRing R]

/-- The polynomial Witt Lie subalgebra `span_R {ℓ_n : n ∈ ℤ}` of `FormalWitt R`. -/
def polyWittSubalgebra : LieSubalgebra R (FormalWitt R) where
  __ := Submodule.span R (Set.range (gen R))
  lie_mem' {x y} hx hy := by
    induction hx using Submodule.span_induction with
    | mem u hu =>
      induction hy using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨m, rfl⟩ := hu
        obtain ⟨n, rfl⟩ := hv
        rw [lie_gen, ← Int.cast_smul_eq_zsmul R]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m + n, rfl⟩)
      | zero => simp
      | add v₁ v₂ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul r v _ ih => rw [lie_smul]; exact Submodule.smul_mem _ r ih
    | zero => simp
    | add u₁ u₂ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r u _ ih => rw [smul_lie]; exact Submodule.smul_mem _ r ih

/-- Membership in `FormalWitt.polyWittSubalgebra R` characterizes the `R`-span of `gen R n`. -/
theorem mem_polyWittSubalgebra_iff {x : FormalWitt R} :
    x ∈ polyWittSubalgebra R ↔ x ∈ Submodule.span R (Set.range (gen R)) := Iff.rfl

/-- Every Witt generator `FormalWitt.gen R n` belongs to `FormalWitt.polyWittSubalgebra R`. -/
theorem gen_mem_polyWittSubalgebra (n : ℤ) : gen R n ∈ polyWittSubalgebra R :=
  Submodule.subset_span ⟨n, rfl⟩

/-- The `n`-th Witt generator viewed as an element of `FormalWitt.polyWittSubalgebra R`. -/
def polyGen (n : ℤ) : polyWittSubalgebra R := ⟨gen R n, gen_mem_polyWittSubalgebra R n⟩

/-- Underlying element of `FormalWitt.polyGen R n` is `FormalWitt.gen R n`. -/
@[simp, grind =]
lemma coe_polyGen (n : ℤ) : (polyGen R n : FormalWitt R) = gen R n := rfl

end PolyWitt

end FormalWitt

namespace LieAlgebra.ShiftWitt

section ClassicalWittBridge

variable (R : Type*) [CommRing R]

/-- Every element in `span_R {ℓ_n : n ∈ ℤ}` has finitely supported Laurent coefficients. -/
theorem finite_support_span_gen_coeff {f : FormalWitt R}
    (hf : f ∈ Submodule.span R (Set.range (FormalWitt.gen R))) :
    {n : ℤ | f.toLaurent.coeff (n + 1) ≠ 0}.Finite := by
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨m, rfl⟩ := hu
    refine (Set.finite_singleton m).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, FormalWitt.toLaurent_gen, HahnSeries.coeff_neg] at hn
    rw [Set.mem_singleton_iff]
    by_contra hnm
    have hne : n + 1 ≠ m + 1 := by omega
    exact hn (by rw [HahnSeries.coeff_single_of_ne hne, neg_zero])
  | zero => simp
  | add u₁ u₂ _ _ ih₁ ih₂ =>
    refine (ih₁.union ih₂).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, FormalWitt.toLaurent_add, HahnSeries.coeff_add] at hn
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra! h
    exact hn (by rw [h.1, h.2, add_zero])
  | smul r u _ ih =>
    refine ih.subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, FormalWitt.toLaurent_smul, HahnSeries.coeff_smul,
      smul_eq_mul] at hn ⊢
    exact right_ne_zero_of_mul hn

/-- Finitely supported Witt mode coordinates `n ↦ -(x.1.toLaurent.coeff (n + 1))` of an element
in `FormalWitt.polyWittSubalgebra R`. -/
def polyWittCoords : FormalWitt.polyWittSubalgebra R →ₗ[R] (ℤ →₀ R) where
  toFun x := Finsupp.ofSupportFinite
    (fun n : ℤ ↦ -(x.1.toLaurent.coeff (n + 1)))
    (by simpa [Function.support] using finite_support_span_gen_coeff R x.2)
  map_add' x y := by
    ext n
    change -(x.1 + y.1).toLaurent.coeff (n + 1) =
      -(x.1.toLaurent.coeff (n + 1)) + -(y.1.toLaurent.coeff (n + 1))
    simp only [FormalWitt.toLaurent_add, HahnSeries.coeff_add]
    ring
  map_smul' r x := by
    ext n
    change -(r • x.1).toLaurent.coeff (n + 1) = r * -(x.1.toLaurent.coeff (n + 1))
    simp only [FormalWitt.toLaurent_smul, HahnSeries.coeff_smul, smul_eq_mul]
    ring

/-- Evaluating `polyWittCoords R x` at `n : ℤ` yields `-(x.1.toLaurent.coeff (n + 1))`. -/
@[simp, grind =]
lemma polyWittCoords_apply (x : FormalWitt.polyWittSubalgebra R) (n : ℤ) :
    polyWittCoords R x n = -(x.1.toLaurent.coeff (n + 1)) :=
  congrFun Finsupp.ofSupportFinite_coe n

/-- `polyWittCoords R` maps `FormalWitt.polyGen R n` to `Finsupp.single n 1`. -/
@[simp, grind =]
lemma polyWittCoords_polyGen (n : ℤ) :
    polyWittCoords R (FormalWitt.polyGen R n) = Finsupp.single n 1 := by
  ext m
  rw [polyWittCoords_apply]
  by_cases hmn : m = n
  · subst hmn
    simp [FormalWitt.polyGen, FormalWitt.toLaurent_gen]
  · rw [Finsupp.single_eq_of_ne hmn]
    simp [FormalWitt.polyGen, FormalWitt.toLaurent_gen,
      HahnSeries.coeff_single_of_ne (by omega : m + 1 ≠ n + 1)]

private lemma toLaurent_sum_polyGen (s : Finset ℤ) (c : ℤ → R) :
    ((∑ n ∈ s, c n • FormalWitt.polyGen R n : FormalWitt.polyWittSubalgebra R).1).toLaurent =
      ∑ n ∈ s, c n • (FormalWitt.gen R n).toLaurent := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change ((c a • FormalWitt.polyGen R a).1 +
      (∑ n ∈ s, c n • FormalWitt.polyGen R n : FormalWitt.polyWittSubalgebra R).1).toLaurent = _
    rw [FormalWitt.toLaurent_add, ← ih]
    rfl

/-- Every element of `FormalWitt.polyWittSubalgebra R` expands as a finite `R`-linear
combination of `FormalWitt.polyGen R n` over `(polyWittCoords R x).support`. -/
theorem eq_sum_polyGen (x : FormalWitt.polyWittSubalgebra R) :
    x = ∑ n ∈ (polyWittCoords R x).support, (polyWittCoords R x n) • FormalWitt.polyGen R n := by
  apply Subtype.ext
  apply FormalWitt.ext
  ext k
  rw [toLaurent_sum_polyGen, HahnSeries.coeff_sum]
  by_cases hk : k - 1 ∈ (polyWittCoords R x).support
  · rw [Finset.sum_eq_single (k - 1)]
    · simp only [FormalWitt.toLaurent_gen, HahnSeries.coeff_smul,
        HahnSeries.coeff_neg, show k - 1 + 1 = k by omega, HahnSeries.coeff_single_same,
        smul_eq_mul, mul_neg, mul_one, polyWittCoords_apply, neg_neg]
    · intro n _ hnk
      have hne : k ≠ n + 1 := by omega
      simp [FormalWitt.toLaurent_gen, HahnSeries.coeff_smul,
        HahnSeries.coeff_single_of_ne hne]
    · intro habs; exact (habs hk).elim
  · rw [Finsupp.notMem_support_iff, polyWittCoords_apply,
      show k - 1 + 1 = k by omega, neg_eq_zero] at hk
    rw [hk]
    refine (Finset.sum_eq_zero fun n hn ↦ ?_).symm
    have hnk : n ≠ k - 1 := fun h ↦ by subst h; simp [hk] at hn
    have hne : k ≠ n + 1 := by omega
    simp [FormalWitt.toLaurent_gen, HahnSeries.coeff_smul,
      HahnSeries.coeff_single_of_ne hne]

/-- Underlying `R`-linear map of `ShiftWitt.polyWittToShiftWitt R`. -/
def polyWittToShiftWittLinear :
    FormalWitt.polyWittSubalgebra R →ₗ[R]
      ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R) :=
  (Finsupp.lsum R fun n : ℤ ↦
    (LinearMap.lsmul R (ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R))).flip
      (gen (1 : ℤ → R) n)).comp (polyWittCoords R)

/-- Evaluating `polyWittToShiftWittLinear R` on `FormalWitt.polyGen R n` gives `gen 1 n`. -/
lemma polyWittToShiftWittLinear_polyGen (n : ℤ) :
    polyWittToShiftWittLinear R (FormalWitt.polyGen R n) = gen (1 : ℤ → R) n := by
  simp [polyWittToShiftWittLinear]

private lemma sum_lie_left {L : Type*} [LieRing L] {ι : Type*} (s : Finset ι)
    (f : ι → L) (y : L) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_lie, ih]

private lemma lie_sum_right {L : Type*} [LieRing L] {ι : Type*} (x : L)
    (s : Finset ι) (g : ι → L) :
    ⁅x, ∑ i ∈ s, g i⁆ = ∑ i ∈ s, ⁅x, g i⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, lie_add, ih]

/-- Canonical `R`-Lie algebra embedding of the polynomial Witt subalgebra
`FormalWitt.polyWittSubalgebra R` into `ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R)`
sending `ℓ_n` to `gen 1 n`. -/
def polyWittToShiftWitt :
    FormalWitt.polyWittSubalgebra R →ₗ⁅R⁆
      ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R) where
  toLinearMap := polyWittToShiftWittLinear R
  map_lie' {x y} := by
    let F := polyWittToShiftWittLinear R
    change F ⁅x, y⁆ = ⁅F x, F y⁆
    have hgen : ∀ n : ℤ, F (FormalWitt.polyGen R n) = gen (1 : ℤ → R) n :=
      polyWittToShiftWittLinear_polyGen R
    have hx : x = ∑ m ∈ (polyWittCoords R x).support,
        (polyWittCoords R x m) • FormalWitt.polyGen R m := eq_sum_polyGen R x
    have hy : y = ∑ n ∈ (polyWittCoords R y).support,
        (polyWittCoords R y n) • FormalWitt.polyGen R n := eq_sum_polyGen R y
    conv_lhs => rw [hx, hy]
    conv_rhs => rw [hx, hy]
    rw [sum_lie_left, map_sum, map_sum, sum_lie_left]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [lie_sum_right, map_sum, map_sum, lie_sum_right]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_lie, lie_smul, map_smul, map_smul, map_smul, map_smul, smul_lie, lie_smul,
      hgen m, hgen n]
    have hlie : ⁅FormalWitt.polyGen R m, FormalWitt.polyGen R n⁆ =
        (m - n) • FormalWitt.polyGen R (m + n) :=
      Subtype.ext (FormalWitt.lie_gen m n)
    rw [hlie, map_zsmul, hgen (m + n), lie_wittWeight_gen]

/-- Evaluating `polyWittToShiftWitt R` on `FormalWitt.polyGen R n` yields `gen 1 n`. -/
@[simp, grind =]
theorem polyWittToShiftWitt_gen (n : ℤ) :
    polyWittToShiftWitt R (FormalWitt.polyGen R n) = gen (1 : ℤ → R) n :=
  polyWittToShiftWittLinear_polyGen R n

/-- Expansion of `polyWittToShiftWitt R x` as a finite sum of constant generators. -/
theorem polyWittToShiftWitt_eq_sum (x : FormalWitt.polyWittSubalgebra R) :
    polyWittToShiftWitt R x =
      ∑ n ∈ (polyWittCoords R x).support, (polyWittCoords R x n) • gen (1 : ℤ → R) n := by
  conv_lhs => rw [eq_sum_polyGen R x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [map_smul, polyWittToShiftWitt_gen]

private lemma toFinsupp_sum_smul_gen_one (s : Finset ℤ) (c : ℤ → R) (n : ℤ) :
    (∑ m ∈ s, c m •
      (gen (1 : ℤ → R) m : ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R))).toFinsupp
        n 0 = if n ∈ s then c n else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, toFinsupp_add, Finsupp.add_apply, Pi.add_apply, ih,
      toFinsupp_smul, toFinsupp_gen, Finsupp.smul_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hna : n = a
    · subst hna
      simp [ha]
    · rw [Finsupp.single_eq_of_ne hna, Pi.zero_apply, mul_zero, zero_add]
      by_cases hns : n ∈ s <;> simp [hns, hna]

/-- `ShiftWitt.polyWittToShiftWitt R` is injective over every commutative ring `R`. -/
theorem polyWittToShiftWitt_injective : Function.Injective (polyWittToShiftWitt R) := by
  intro x y hxy
  rw [eq_sum_polyGen R x, eq_sum_polyGen R y]
  have hcoord : ∀ n : ℤ, polyWittCoords R x n = polyWittCoords R y n := by
    intro n
    have h1 := congrArg (fun u : ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R) ↦
      u.toFinsupp n 0) hxy
    rw [polyWittToShiftWitt_eq_sum R x, polyWittToShiftWitt_eq_sum R y,
      toFinsupp_sum_smul_gen_one R, toFinsupp_sum_smul_gen_one R] at h1
    by_cases hnx : n ∈ (polyWittCoords R x).support
    · by_cases hny : n ∈ (polyWittCoords R y).support
      · simpa [hnx, hny] using h1
      · have hy0 : polyWittCoords R y n = 0 := Finsupp.notMem_support_iff.mp hny
        simpa [hnx, hny, hy0] using h1
    · have hx0 : polyWittCoords R x n = 0 := Finsupp.notMem_support_iff.mp hnx
      by_cases hny : n ∈ (polyWittCoords R y).support
      · simpa [hnx, hny, hx0] using h1
      · have hy0 : polyWittCoords R y n = 0 := Finsupp.notMem_support_iff.mp hny
        exact hx0.trans hy0.symm
  have hce : polyWittCoords R x = polyWittCoords R y := Finsupp.ext hcoord
  rw [hce]

/-- The `R`-Lie subalgebra of `ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R)` spanned
by the constant generators `gen 1 n` (`n ∈ ℤ`). -/
def wittGenSubalgebra :
    LieSubalgebra R (ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R)) where
  __ := Submodule.span R (Set.range (fun n : ℤ ↦ gen (1 : ℤ → R) n))
  lie_mem' {x y} hx hy := by
    induction hx using Submodule.span_induction with
    | mem u hu =>
      induction hy using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨m, rfl⟩ := hu
        obtain ⟨n, rfl⟩ := hv
        rw [lie_wittWeight_gen, ← Int.cast_smul_eq_zsmul R]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m + n, rfl⟩)
      | zero => simp
      | add v₁ v₂ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul r v _ ih => rw [lie_smul]; exact Submodule.smul_mem _ r ih
    | zero => simp
    | add u₁ u₂ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r u _ ih => rw [smul_lie]; exact Submodule.smul_mem _ r ih

/-- Membership in `ShiftWitt.wittGenSubalgebra R` characterizes the `R`-span of `gen 1 n`. -/
theorem mem_wittGenSubalgebra_iff
    {x : ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R)} :
    x ∈ wittGenSubalgebra R ↔ x ∈ Submodule.span R (Set.range (fun n : ℤ ↦ gen (1 : ℤ → R) n)) :=
  Iff.rfl

/-- Every element in `ShiftWitt.wittGenSubalgebra R` has constant mode coefficients across `ℤ`. -/
theorem coeff_const_of_mem_wittGenSubalgebra
    {x : ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R)}
    (hx : x ∈ wittGenSubalgebra R) (n k : ℤ) :
    x.toFinsupp n k = x.toFinsupp n 0 := by
  rw [mem_wittGenSubalgebra_iff] at hx
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨m, rfl⟩ := hu
    rw [toFinsupp_gen]
    by_cases hnm : n = m
    · subst hnm; simp
    · rw [Finsupp.single_eq_of_ne hnm]
      rfl
  | zero => simp
  | add u₁ u₂ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | smul r u _ ih => simp [ih]

/-- `polyWittToShiftWitt R x` always belongs to `ShiftWitt.wittGenSubalgebra R`. -/
theorem polyWittToShiftWitt_mem_wittGenSubalgebra (x : FormalWitt.polyWittSubalgebra R) :
    polyWittToShiftWitt R x ∈ wittGenSubalgebra R := by
  rw [polyWittToShiftWitt_eq_sum R x, mem_wittGenSubalgebra_iff]
  exact Submodule.sum_mem _ fun n _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

/-- Canonical `R`-Lie algebra isomorphism between the polynomial Witt algebra
`FormalWitt.polyWittSubalgebra R` and `ShiftWitt.wittGenSubalgebra R`. -/
def polyWittLieEquiv :
    FormalWitt.polyWittSubalgebra R ≃ₗ⁅R⁆ wittGenSubalgebra R :=
  let toFunSub (x : FormalWitt.polyWittSubalgebra R) : wittGenSubalgebra R :=
    ⟨polyWittToShiftWitt R x, polyWittToShiftWitt_mem_wittGenSubalgebra R x⟩
  let invFunSub (y : wittGenSubalgebra R) : FormalWitt.polyWittSubalgebra R :=
    ∑ n ∈ y.1.toFinsupp.support, (y.1.toFinsupp n 0) • FormalWitt.polyGen R n
  have hright : ∀ y : wittGenSubalgebra R, toFunSub (invFunSub y) = y := by
    intro y
    apply Subtype.ext
    change polyWittToShiftWitt R
      (∑ n ∈ y.1.toFinsupp.support, (y.1.toFinsupp n 0) • FormalWitt.polyGen R n) = y.1
    rw [map_sum]
    conv_rhs => rw [eq_sum_support y.1]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, polyWittToShiftWitt_gen, gen_smul_left_ring]
    congr 1
    ext k
    simp [coeff_const_of_mem_wittGenSubalgebra R y.2 n k]
  { toFun := toFunSub
    invFun := invFunSub
    map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add (polyWittToShiftWitt R) x₁ x₂)
    map_smul' := fun r x ↦ Subtype.ext (map_smul (polyWittToShiftWitt R) r x)
    map_lie' := fun {x₁ x₂} ↦ Subtype.ext (LieHom.map_lie (polyWittToShiftWitt R) x₁ x₂)
    left_inv := fun x ↦ polyWittToShiftWitt_injective R (congrArg Subtype.val (hright (toFunSub x)))
    right_inv := hright }

end ClassicalWittBridge

end LieAlgebra.ShiftWitt
