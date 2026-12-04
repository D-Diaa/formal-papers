module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Idempotents

/-!
# Category Algebras

For a category $\mathcal{C}$ and a semiring $k$, the *category algebra* $k\mathcal{C}$
(`CategoryTheory.CategoryAlgebra k C`) consists of finitely supported formal $k$-linear
combinations of bundled morphisms in $\mathcal{C}$ (`CategoryTheory.CatMor C`), equipped with
convolution multiplication in standard right-to-left functional composition order:
for $v \colon Y \to Z$ and $u \colon X \to Y$,
$$
  (a [v]) \cdot (b [u]) = (a b) [u \gg v],
$$
and the product of non-composable basis morphisms vanishes. Under this convention, left
multiplication by the object idempotent $e_Y = [\mathrm{id}_Y]$ projects onto morphisms with
target (codomain) $Y$, right multiplication by $e_X = [\mathrm{id}_X]$ projects onto morphisms
with source (domain) $X$, the Peirce corner $e_Y (k\mathcal{C}) e_X$ is spanned by morphisms
$X \to Y$, and for any monoid $M$ there is a canonical $k$-algebra isomorphism
$k(\mathrm{SingleObj}\, M) \cong k[M]$ without opposite-monoid twisting.

## Main declarations

- `CategoryTheory.CatMor`: morphisms in `C` bundled with their source and target objects, with
  extensionality (`CatMor.eq_of_eqToHom`) and sigma equivalence (`CatMor.equivSigma`).
- `CategoryTheory.CategoryAlgebra`: finitely supported `k`-linear combinations of `CatMor C`,
  with `AddCommMonoid`, `Module k`, `NonUnitalSemiring`, `NonUnitalRing`, `IsScalarTower`,
  `SMulCommClass`, linear induction (`CategoryAlgebra.induction_on`), and canonical `k`-basis
  `CategoryAlgebra.basis`.
- `CategoryTheory.CategoryAlgebra.idMor`: object idempotents $e_X = [\mathrm{id}_X]$, Peirce
  projection formulas `CategoryAlgebra.coeff_idMor_mul`, `CategoryAlgebra.coeff_mul_idMor`, and
  `CategoryAlgebra.coeff_idMor_mul_mul_idMor`, together with unital `Semiring`, `Ring`,
  `Algebra k`, and `CategoryAlgebra.completeOrthogonalIdempotents_idMor` when `[Fintype C]`.
- `CategoryTheory.CategoryAlgebra.singleObjRingEquiv` and
  `CategoryTheory.CategoryAlgebra.singleObjAlgEquiv`: canonical ring and `k`-algebra
  isomorphisms `CategoryAlgebra k (SingleObj M) ≃ₐ[k] MonoidAlgebra k M`.

## References

- Peter Webb, *A Course in Finite Group Representation Theory*, Cambridge Studies in Advanced
  Mathematics 161, Cambridge University Press, 2016.
- Benjamin Steinberg, *Representation Theory of Finite Monoids*, Universitext, Springer, 2016.
-/

public noncomputable section

open Finsupp

namespace CategoryTheory

universe w v u

/-! ### 1. Bundled Morphisms `CatMor C` -/

/-- A morphism in `C` bundled with its source (domain) and target (codomain) objects, serving as
an index for the canonical basis of `CategoryAlgebra k C`. -/
@[ext]
structure CatMor (C : Type u) [Category.{v} C] where
  /-- Source (domain) object of the bundled morphism. -/
  src : C
  /-- Target (codomain) object of the bundled morphism. -/
  tgt : C
  /-- Underlying morphism `src ⟶ tgt` in `C`. -/
  hom : src ⟶ tgt

namespace CatMor

variable {C : Type u} [Category.{v} C]

/-- Equality of bundled morphisms across object equalities via `eqToHom`. -/
theorem eq_of_eqToHom {X X' Y Y' : C} (hX : X = X') (hY : Y = Y')
    {u : X ⟶ Y} {u' : X' ⟶ Y'} (hu : u' = eqToHom hX.symm ≫ u ≫ eqToHom hY) :
    (⟨X, Y, u⟩ : CatMor C) = ⟨X', Y', u'⟩ := by
  subst hX hY
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hu
  rw [hu]

variable (C) in
/-- Equivalence between bundled morphisms `CatMor C` and `Σ X Y : C, (X ⟶ Y)`. -/
def equivSigma : CatMor C ≃ Σ X Y : C, (X ⟶ Y) where
  toFun m := ⟨m.src, m.tgt, m.hom⟩
  invFun s := ⟨s.1, s.2.1, s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `CatMor.equivSigma`. -/
@[simp, grind =]
theorem equivSigma_apply (m : CatMor C) : equivSigma C m = ⟨m.src, m.tgt, m.hom⟩ := by rfl

/-- Inverse evaluation of `CatMor.equivSigma`. -/
@[simp, grind =]
theorem equivSigma_symm_apply (s : Σ X Y : C, (X ⟶ Y)) :
    (equivSigma C).symm s = ⟨s.1, s.2.1, s.2.2⟩ := by rfl

/-- Decidable equality on `CatMor C` when objects and hom-sets have decidable equality. -/
instance instDecidableEq [DecidableEq C] [∀ X Y : C, DecidableEq (X ⟶ Y)] :
    DecidableEq (CatMor C) :=
  (equivSigma C).decidableEq

/-- Finiteness of `CatMor C` when `C` has finitely many objects and finite hom-sets. -/
instance instFintype [Fintype C] [∀ X Y : C, Fintype (X ⟶ Y)] : Fintype (CatMor C) :=
  Fintype.ofEquiv _ (equivSigma C).symm

end CatMor

/-! ### 2. Additive, Module, and Basis Structure on `CategoryAlgebra k C` -/

/-- The category algebra `CategoryAlgebra k C` of a category `C` over a semiring `k`: finitely
supported `k`-linear combinations of bundled morphisms `CatMor C`, equipped with right-to-left
functional convolution multiplication. -/
@[ext]
structure CategoryAlgebra (k : Type w) (C : Type u) [Semiring k] [Category.{v} C] where
  /-- Construct an element of `CategoryAlgebra k C` from its `Finsupp` of coefficients. -/
  ofCoeff ::
  /-- Underlying finitely supported coefficient function `CatMor C →₀ k`. -/
  coeff : CatMor C →₀ k

namespace CategoryAlgebra

section ModuleAndBasis

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C]

/-- Reconstructing an element of `CategoryAlgebra k C` from its `coeff` recovers the element. -/
@[simp, grind =] theorem ofCoeff_coeff (x : CategoryAlgebra k C) : ofCoeff x.coeff = x := rfl

/-- Two elements of `CategoryAlgebra k C` agree iff their coefficient functions agree. -/
@[simp, grind =] theorem coeff_inj {x y : CategoryAlgebra k C} :
    x.coeff = y.coeff ↔ x = y :=
  ⟨fun h ↦ CategoryAlgebra.ext h, congrArg coeff⟩

/-- `CategoryAlgebra.ofCoeff` is injective. -/
@[grind =] theorem ofCoeff_inj {x y : CatMor C →₀ k} :
    (ofCoeff x : CategoryAlgebra k C) = ofCoeff y ↔ x = y :=
  ⟨congrArg coeff, congrArg ofCoeff⟩

variable (k C) in
/-- Underlying bijection between `CategoryAlgebra k C` and `CatMor C →₀ k`. -/
@[expose] def coeffEquiv : CategoryAlgebra k C ≃ (CatMor C →₀ k) where
  toFun := coeff
  invFun := ofCoeff
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward application of `CategoryAlgebra.coeffEquiv`. -/
@[simp, grind =] theorem coeffEquiv_apply (x : CategoryAlgebra k C) :
    coeffEquiv k C x = x.coeff := rfl

/-- Inverse application of `CategoryAlgebra.coeffEquiv`. -/
@[simp, grind =] theorem coeffEquiv_symm_apply (f : CatMor C →₀ k) :
    (coeffEquiv k C).symm f = ofCoeff f := rfl

/-- Additive commutative monoid structure on `CategoryAlgebra k C`. -/
instance instAddCommMonoid : AddCommMonoid (CategoryAlgebra k C) :=
  fast_instance% (coeffEquiv k C).addCommMonoid

variable (k C) in
/-- Additive equivalence `CategoryAlgebra k C ≃+ (CatMor C →₀ k)`. -/
@[expose] def coeffAddEquiv : CategoryAlgebra k C ≃+ (CatMor C →₀ k) where
  toEquiv := coeffEquiv k C
  map_add' _ _ := rfl

/-- Forward application of `CategoryAlgebra.coeffAddEquiv`. -/
@[simp, grind =] theorem coeffAddEquiv_apply (x : CategoryAlgebra k C) :
    coeffAddEquiv k C x = x.coeff := rfl

/-- Inverse application of `CategoryAlgebra.coeffAddEquiv`. -/
@[simp, grind =] theorem coeffAddEquiv_symm_apply (f : CatMor C →₀ k) :
    (coeffAddEquiv k C).symm f = ofCoeff f := rfl

/-- Left `k`-module structure on `CategoryAlgebra k C`. -/
instance instModule : Module k (CategoryAlgebra k C) :=
  fast_instance% (coeffAddEquiv k C).module k

variable (k C) in
/-- `k`-linear equivalence `CategoryAlgebra k C ≃ₗ[k] (CatMor C →₀ k)`. -/
def coeffLinearEquiv : CategoryAlgebra k C ≃ₗ[k] (CatMor C →₀ k) where
  __ := coeffAddEquiv k C
  map_smul' r x := by
    change (coeffAddEquiv k C) ((coeffAddEquiv k C).symm (r • coeffAddEquiv k C x)) =
      r • coeffAddEquiv k C x
    rw [AddEquiv.apply_symm_apply]

/-- Forward application of `CategoryAlgebra.coeffLinearEquiv`. -/
@[simp, grind =] theorem coeffLinearEquiv_apply (x : CategoryAlgebra k C) :
    coeffLinearEquiv k C x = x.coeff := by rfl

/-- Inverse application of `CategoryAlgebra.coeffLinearEquiv`. -/
@[simp, grind =] theorem coeffLinearEquiv_symm_apply (f : CatMor C →₀ k) :
    (coeffLinearEquiv k C).symm f = ofCoeff f := by rfl

/-- Coefficient function of `0 : CategoryAlgebra k C`. -/
@[simp, grind =] theorem coeff_zero : (0 : CategoryAlgebra k C).coeff = 0 := rfl

/-- Coefficient function of a sum in `CategoryAlgebra k C`. -/
@[simp, grind =] theorem coeff_add (x y : CategoryAlgebra k C) :
    (x + y).coeff = x.coeff + y.coeff := rfl

/-- Coefficient function of a scalar multiple in `CategoryAlgebra k C`. -/
@[simp, grind =] theorem coeff_smul (r : k) (x : CategoryAlgebra k C) :
    (r • x).coeff = r • x.coeff :=
  (coeffLinearEquiv k C).map_smul r x

/-- Coefficient function of a finite sum in `CategoryAlgebra k C`. -/
@[simp, grind =] theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → CategoryAlgebra k C) :
    (∑ i ∈ s, f i).coeff = ∑ i ∈ s, (f i).coeff :=
  map_sum (coeffAddEquiv k C) f s

/-- Evaluation of the coefficient of a finite sum at a morphism `m : CatMor C`. -/
theorem coeff_finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → CategoryAlgebra k C)
    (m : CatMor C) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, coeff_add, Finsupp.add_apply, ih, Finset.sum_insert ha]

/-- Constructing an element from `0 : CatMor C →₀ k` yields `0`. -/
@[simp, grind =] theorem ofCoeff_zero :
    (ofCoeff (0 : CatMor C →₀ k) : CategoryAlgebra k C) = 0 := rfl

/-- `CategoryAlgebra.ofCoeff` preserves addition. -/
@[simp, grind =] theorem ofCoeff_add (x y : CatMor C →₀ k) :
    (ofCoeff (x + y) : CategoryAlgebra k C) = ofCoeff x + ofCoeff y := rfl

/-- `CategoryAlgebra.ofCoeff` preserves scalar multiplication. -/
@[simp, grind =] theorem ofCoeff_smul (r : k) (x : CatMor C →₀ k) :
    (ofCoeff (r • x) : CategoryAlgebra k C) = r • ofCoeff x := by ext; simp

/-- Basis singleton `a • [m]` in `CategoryAlgebra k C` supported at `m : CatMor C`. -/
def single (m : CatMor C) (a : k) : CategoryAlgebra k C :=
  ofCoeff (Finsupp.single m a)

/-- Definitional expansion of `CategoryAlgebra.single`. -/
theorem single_def (m : CatMor C) (a : k) : single m a = ofCoeff (Finsupp.single m a) := by rfl

/-- Coefficient function of `CategoryAlgebra.single m a`. -/
@[simp, grind =] theorem coeff_single (m : CatMor C) (a : k) :
    (single m a).coeff = Finsupp.single m a := by rfl

/-- `CategoryAlgebra.ofCoeff` applied to `Finsupp.single m a` is `CategoryAlgebra.single m a`. -/
@[simp, grind =] theorem ofCoeff_single (m : CatMor C) (a : k) :
    (ofCoeff (Finsupp.single m a) : CategoryAlgebra k C) = single m a := by rfl

/-- Singleton with zero coefficient vanishes. -/
@[simp, grind =] theorem single_zero (m : CatMor C) : single m (0 : k) = 0 := by ext; simp

/-- `CategoryAlgebra.single m` is additive in the scalar argument. -/
@[simp, grind =] theorem single_add (m : CatMor C) (a b : k) :
    single m (a + b) = single m a + single m b := by ext; simp [Finsupp.single_add]

/-- Scalar multiplication on `CategoryAlgebra.single m a`. -/
@[simp, grind =] theorem smul_single (r : k) (m : CatMor C) (a : k) :
    r • single m a = single m (r * a) := by ext; simp

/-- `CategoryAlgebra.single m a` vanishes if and only if `a = 0`. -/
@[simp, grind =] theorem single_eq_zero {m : CatMor C} {a : k} : single m a = 0 ↔ a = 0 := by
  rw [← coeff_inj, coeff_single, coeff_zero, Finsupp.single_eq_zero]

/-- Linear induction principle on `CategoryAlgebra k C`: any predicate closed under `0`, `+`,
and `CategoryAlgebra.single m a` holds for all elements of `CategoryAlgebra k C`. -/
theorem induction_on {motive : CategoryAlgebra k C → Prop} (x : CategoryAlgebra k C)
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y))
    (single : ∀ (m : CatMor C) (a : k), motive (CategoryAlgebra.single m a)) : motive x := by
  rcases x with ⟨cx⟩
  induction cx using Finsupp.induction_linear with
  | zero => exact zero
  | add f g ihf ihg => exact add ⟨f⟩ ⟨g⟩ ihf ihg
  | single m a => exact single m a

variable (k C) in
/-- Canonical `k`-basis of `CategoryAlgebra k C` indexed by bundled morphisms `CatMor C`. -/
def basis : Module.Basis (CatMor C) k (CategoryAlgebra k C) :=
  Module.Basis.ofRepr (coeffLinearEquiv k C)

/-- The `m`-th basis vector of `CategoryAlgebra.basis k C` is `single m 1`. -/
@[simp, grind =]
theorem basis_apply (m : CatMor C) : basis k C m = single m (1 : k) := by
  ext; simp [basis]

/-- Coordinate representation with respect to `CategoryAlgebra.basis k C` is `coeff`. -/
@[simp, grind =]
theorem basis_repr_apply (x : CategoryAlgebra k C) : (basis k C).repr x = x.coeff := by rfl

end ModuleAndBasis

/-! ### 3. Functional Convolution Multiplication and Non-Unital Algebra Structure -/

section NonUnitalSemiring

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C]

/-- Product of two singletons in `CategoryAlgebra k C` in right-to-left functional composition
order: `(a • [m₁]) * (b • [m₂])` equals `(a * b) • [m₂ ≫ m₁]` when `m₂.tgt = m₁.src`, and `0`
otherwise. -/
def mulSingle [DecidableEq C] (m₁ m₂ : CatMor C) (a b : k) : CategoryAlgebra k C :=
  if h : m₂.tgt = m₁.src then
    single ⟨m₂.src, m₁.tgt, m₂.hom ≫ eqToHom h ≫ m₁.hom⟩ (a * b)
  else 0

/-- Definitional expansion of `CategoryAlgebra.mulSingle`. -/
theorem mulSingle_def [DecidableEq C] (m₁ m₂ : CatMor C) (a b : k) :
    mulSingle m₁ m₂ a b =
      if h : m₂.tgt = m₁.src then
        single ⟨m₂.src, m₁.tgt, m₂.hom ≫ eqToHom h ≫ m₁.hom⟩ (a * b)
      else 0 := by rfl

/-- On composable morphisms `v : Y ⟶ Z` and `u : X ⟶ Y`, `mulSingle ⟨Y, Z, v⟩ ⟨X, Y, u⟩ a b`
equals `single ⟨X, Z, u ≫ v⟩ (a * b)`. -/
theorem mulSingle_of_eq [DecidableEq C] {X Y Z : C} (v : Y ⟶ Z) (u : X ⟶ Y) (a b : k) :
    mulSingle ⟨Y, Z, v⟩ ⟨X, Y, u⟩ a b = single ⟨X, Z, u ≫ v⟩ (a * b) := by
  simp [mulSingle_def]

/-- When `m₂.tgt ≠ m₁.src`, `mulSingle m₁ m₂ a b` vanishes. -/
theorem mulSingle_of_ne [DecidableEq C] {m₁ m₂ : CatMor C} (h : m₂.tgt ≠ m₁.src) (a b : k) :
    mulSingle m₁ m₂ a b = (0 : CategoryAlgebra k C) := by
  simp [mulSingle_def, h]

private theorem mulSingle_add_left [DecidableEq C] (m₁ m₂ : CatMor C) (a₁ a₂ b : k) :
    mulSingle m₁ m₂ (a₁ + a₂) b = mulSingle m₁ m₂ a₁ b + mulSingle m₁ m₂ a₂ b := by
  by_cases h : m₂.tgt = m₁.src <;> simp [mulSingle_def, h, add_mul]

private theorem mulSingle_add_right [DecidableEq C] (m₁ m₂ : CatMor C) (a b₁ b₂ : k) :
    mulSingle m₁ m₂ a (b₁ + b₂) = mulSingle m₁ m₂ a b₁ + mulSingle m₁ m₂ a b₂ := by
  by_cases h : m₂.tgt = m₁.src <;> simp [mulSingle_def, h, mul_add]

private theorem mulSingle_zero_left [DecidableEq C] (m₁ m₂ : CatMor C) (b : k) :
    mulSingle (k := k) m₁ m₂ 0 b = 0 := by
  by_cases h : m₂.tgt = m₁.src <;> simp [mulSingle_def, h]

private theorem mulSingle_zero_right [DecidableEq C] (m₁ m₂ : CatMor C) (a : k) :
    mulSingle (k := k) m₁ m₂ a 0 = 0 := by
  by_cases h : m₂.tgt = m₁.src <;> simp [mulSingle_def, h]

/-- Convolution multiplication on `CategoryAlgebra k C` extending `mulSingle` bilinearly. -/
def mul (x y : CategoryAlgebra k C) : CategoryAlgebra k C :=
  let _ := Classical.decEq C
  x.coeff.sum fun m₁ a ↦ y.coeff.sum fun m₂ b ↦ mulSingle m₁ m₂ a b

/-- Multiplication instance on `CategoryAlgebra k C`. -/
instance instMul : Mul (CategoryAlgebra k C) where
  mul := mul

/-- Definitional expansion of multiplication on `CategoryAlgebra k C`. -/
theorem mul_def (x y : CategoryAlgebra k C) :
    x * y =
      let _ := Classical.decEq C
      x.coeff.sum fun m₁ a ↦ y.coeff.sum fun m₂ b ↦ mulSingle m₁ m₂ a b := by rfl

/-- Functional composition law for composable basis singletons: for `v : Y ⟶ Z` and `u : X ⟶ Y`,
`single ⟨Y, Z, v⟩ a * single ⟨X, Y, u⟩ b = single ⟨X, Z, u ≫ v⟩ (a * b)`. -/
@[simp, grind =]
theorem single_mul_single_of_eq {X Y Z : C} (v : Y ⟶ Z) (u : X ⟶ Y) (a b : k) :
    single ⟨Y, Z, v⟩ a * single ⟨X, Y, u⟩ b = single ⟨X, Z, u ≫ v⟩ (a * b) := by
  classical
  rw [mul_def, coeff_single, coeff_single,
    Finsupp.sum_single_index (by simp [mulSingle_zero_left]),
    Finsupp.sum_single_index (by simp [mulSingle_zero_right])]
  exact mulSingle_of_eq v u a b

/-- Non-composable basis singletons (`m₂.tgt ≠ m₁.src`) multiply to `0`. -/
@[simp, grind =]
theorem single_mul_single_of_ne {m₁ m₂ : CatMor C} (h : m₂.tgt ≠ m₁.src) (a b : k) :
    single m₁ a * single m₂ b = (0 : CategoryAlgebra k C) := by
  classical
  rw [mul_def, coeff_single, coeff_single,
    Finsupp.sum_single_index (by simp [mulSingle_zero_left]),
    Finsupp.sum_single_index (by simp [mulSingle_zero_right])]
  exact mulSingle_of_ne h a b

/-- Case-split formula for the product of any two basis singletons in `CategoryAlgebra k C`. -/
theorem single_mul_single [DecidableEq C] (m₁ m₂ : CatMor C) (a b : k) :
    single m₁ a * single m₂ b =
      if h : m₂.tgt = m₁.src then
        single ⟨m₂.src, m₁.tgt, m₂.hom ≫ eqToHom h ≫ m₁.hom⟩ (a * b)
      else 0 := by
  by_cases h : m₂.tgt = m₁.src
  · rcases m₁ with ⟨Y, Z, v⟩; rcases m₂ with ⟨X, Y', u⟩
    dsimp only at h; subst h; simp [single_mul_single_of_eq]
  · simp [single_mul_single_of_ne h, h]

private theorem zero_mul_alg (x : CategoryAlgebra k C) :
    (0 : CategoryAlgebra k C) * x = 0 := by
  classical
  rw [mul_def, coeff_zero, Finsupp.sum_zero_index]

private theorem mul_zero_alg (x : CategoryAlgebra k C) :
    x * (0 : CategoryAlgebra k C) = 0 := by
  classical
  rw [mul_def, coeff_zero]
  simp only [Finsupp.sum, Finsupp.support_zero, Finset.sum_empty]
  exact Finset.sum_const_zero

private theorem add_mul_alg (x y z : CategoryAlgebra k C) : (x + y) * z = x * z + y * z := by
  classical
  rw [mul_def, mul_def, mul_def, coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp [mulSingle_zero_left])
    (fun _ _ _ ↦ by simp only [mulSingle_add_left]; exact Finsupp.sum_add)

private theorem mul_add_alg (x y z : CategoryAlgebra k C) : x * (y + z) = x * y + x * z := by
  classical
  rw [mul_def, mul_def, mul_def, coeff_add]
  have hinner : ∀ (m₁ : CatMor C) (a : k),
      (y.coeff + z.coeff).sum (fun m₂ b ↦ mulSingle m₁ m₂ a b) =
        (y.coeff.sum fun m₂ b ↦ mulSingle m₁ m₂ a b) +
          (z.coeff.sum fun m₂ b ↦ mulSingle m₁ m₂ a b) := fun _ _ ↦
    Finsupp.sum_add_index' (fun _ ↦ by simp [mulSingle_zero_right])
      (fun _ _ _ ↦ mulSingle_add_right _ _ _ _ _)
  simp_rw [hinner]
  exact Finsupp.sum_add

private theorem mul_assoc_alg (x y z : CategoryAlgebra k C) : (x * y) * z = x * (y * z) := by
  induction x using induction_on with
  | zero => simp only [zero_mul_alg]
  | add x₁ x₂ ih₁ ih₂ => simp only [add_mul_alg, ih₁, ih₂]
  | single m₁ a =>
    induction y using induction_on with
    | zero => simp only [mul_zero_alg, zero_mul_alg]
    | add y₁ y₂ ih₁ ih₂ => rw [mul_add_alg, add_mul_alg, add_mul_alg, mul_add_alg, ih₁, ih₂]
    | single m₂ b =>
      induction z using induction_on with
      | zero => simp only [mul_zero_alg]
      | add z₁ z₂ ih₁ ih₂ => rw [mul_add_alg, mul_add_alg, mul_add_alg, ih₁, ih₂]
      | single m₃ c =>
        by_cases h₁ : m₂.tgt = m₁.src <;> by_cases h₂ : m₃.tgt = m₂.src
        · rcases m₁ with ⟨Y, Z, w⟩; rcases m₂ with ⟨X, Y', v⟩; rcases m₃ with ⟨W, X', u⟩
          dsimp only at h₁ h₂; subst h₁; subst h₂; simp [Category.assoc, mul_assoc]
        · rcases m₁ with ⟨Y, Z, w⟩; rcases m₂ with ⟨X, Y', v⟩
          dsimp only at h₁; subst h₁
          rw [single_mul_single_of_eq, single_mul_single_of_ne h₂, mul_zero_alg]
          exact single_mul_single_of_ne (m₁ := ⟨X, Z, v ≫ w⟩) (m₂ := m₃) h₂ (a * b) c
        · rcases m₂ with ⟨X, Y, v⟩; rcases m₃ with ⟨W, X', u⟩
          dsimp only at h₂; subst h₂
          rw [single_mul_single_of_ne h₁, zero_mul_alg, single_mul_single_of_eq]
          exact (single_mul_single_of_ne (m₁ := m₁) (m₂ := ⟨W, Y, u ≫ v⟩) h₁ a (b * c)).symm
        · rw [single_mul_single_of_ne h₁, single_mul_single_of_ne h₂, zero_mul_alg, mul_zero_alg]

/-- Non-unital semiring structure on `CategoryAlgebra k C` for any category `C`. -/
instance instNonUnitalSemiring : NonUnitalSemiring (CategoryAlgebra k C) where
  __ := instAddCommMonoid
  __ := instMul
  zero_mul x := by exact zero_mul_alg x
  mul_zero x := by exact mul_zero_alg x
  left_distrib x y z := by exact mul_add_alg x y z
  right_distrib x y z := by exact add_mul_alg x y z
  mul_assoc x y z := by exact mul_assoc_alg x y z

/-- Left scalar multiplication associates with multiplication on `CategoryAlgebra k C`. -/
instance instIsScalarTower : IsScalarTower k (CategoryAlgebra k C) (CategoryAlgebra k C) where
  smul_assoc r x y := by
    change (r • x) * y = r • (x * y)
    induction x using induction_on with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => rw [smul_add, add_mul, add_mul, smul_add, ih₁, ih₂]
    | single m₁ a =>
      induction y using induction_on with
      | zero => simp
      | add y₁ y₂ ih₁ ih₂ => rw [mul_add, mul_add, smul_add, ih₁, ih₂]
      | single m₂ b =>
        classical
        rw [smul_single]
        by_cases h : m₂.tgt = m₁.src
        · simp [single_mul_single, h, mul_assoc]
        · simp [single_mul_single_of_ne h]

end NonUnitalSemiring

section CommSemiring

variable {k : Type w} [CommSemiring k] {C : Type u} [Category.{v} C]

/-- Over a commutative semiring `k`, scalars commute with right multiplication in
`CategoryAlgebra k C`. -/
instance instSMulCommClass : SMulCommClass k (CategoryAlgebra k C) (CategoryAlgebra k C) where
  smul_comm r x y := by
    change r • (x * y) = x * (r • y)
    induction y using induction_on with
    | zero => simp
    | add y₁ y₂ ih₁ ih₂ => rw [mul_add, smul_add, smul_add, mul_add, ih₁, ih₂]
    | single m₂ b =>
      induction x using induction_on with
      | zero => simp
      | add x₁ x₂ ih₁ ih₂ => rw [add_mul, smul_add, add_mul, ih₁, ih₂]
      | single m₁ a =>
        classical
        rw [smul_single]
        by_cases h : m₂.tgt = m₁.src
        · simp [single_mul_single, h, mul_left_comm]
        · simp [single_mul_single_of_ne h]

end CommSemiring

section NonUnitalRing

variable {k : Type w} [Ring k] {C : Type u} [Category.{v} C]

/-- Additive commutative group structure on `CategoryAlgebra k C` over a ring `k`. -/
instance instAddCommGroup : AddCommGroup (CategoryAlgebra k C) :=
  fast_instance% (coeffEquiv k C).addCommGroup

/-- Non-unital ring structure on `CategoryAlgebra k C` over a ring `k`. -/
instance instNonUnitalRing : NonUnitalRing (CategoryAlgebra k C) where
  __ := instNonUnitalSemiring
  __ := instAddCommGroup

/-- Coefficient function of a negation in `CategoryAlgebra k C`. -/
@[simp, grind =]
theorem coeff_neg (x : CategoryAlgebra k C) : (-x).coeff = -x.coeff := rfl

/-- Coefficient function of a difference in `CategoryAlgebra k C`. -/
@[simp, grind =]
theorem coeff_sub (x y : CategoryAlgebra k C) : (x - y).coeff = x.coeff - y.coeff := rfl

/-- Negation of a basis singleton in `CategoryAlgebra k C`. -/
@[simp, grind =]
theorem single_neg (m : CatMor C) (a : k) : single m (-a) = -single m a := by ext; simp

/-- Difference of basis singletons at the same morphism in `CategoryAlgebra k C`. -/
@[simp, grind =]
theorem single_sub (m : CatMor C) (a b : k) : single m (a - b) = single m a - single m b := by
  ext; simp [Finsupp.single_sub]

end NonUnitalRing

/-! ### 4. Object Idempotents `idMor`, Peirce Corners, and Unital Algebra Structure -/

section Idempotents

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C]

/-- Distinguished object idempotent `idMor X = single ⟨X, X, 𝟙 X⟩ 1` attached to `X : C`. -/
def idMor (X : C) : CategoryAlgebra k C :=
  single ⟨X, X, 𝟙 X⟩ 1

/-- Definitional expansion of `CategoryAlgebra.idMor`. -/
theorem idMor_def (X : C) : (idMor X : CategoryAlgebra k C) = single ⟨X, X, 𝟙 X⟩ 1 := by rfl

/-- Each `idMor X` is an idempotent in `CategoryAlgebra k C`. -/
@[simp, grind =]
theorem idMor_mul_idMor_same (X : C) :
    (idMor X : CategoryAlgebra k C) * idMor X = idMor X := by
  simp [idMor_def]

/-- Distinct object idempotents `idMor X` and `idMor Y` (`X ≠ Y`) are orthogonal. -/
@[simp, grind =]
theorem idMor_mul_idMor_of_ne {X Y : C} (h : X ≠ Y) :
    (idMor X : CategoryAlgebra k C) * idMor Y = 0 :=
  single_mul_single_of_ne h.symm 1 1

/-- `IsIdempotentElem` predicate for `idMor X`. -/
theorem isIdempotentElem_idMor (X : C) :
    IsIdempotentElem (idMor X : CategoryAlgebra k C) :=
  idMor_mul_idMor_same X

/-- Left multiplication by `idMor Y` fixes every basis morphism `u : X ⟶ Y` with target `Y`. -/
@[simp, grind =]
theorem idMor_mul_single_of_eq {X Y : C} (u : X ⟶ Y) (a : k) :
    idMor Y * single ⟨X, Y, u⟩ a = single ⟨X, Y, u⟩ a := by simp [idMor_def]

/-- Left multiplication by `idMor Y` annihilates every basis morphism with `m.tgt ≠ Y`. -/
@[simp, grind =]
theorem idMor_mul_single_of_ne {Y : C} {m : CatMor C} (h : m.tgt ≠ Y) (a : k) :
    idMor Y * single m a = 0 :=
  single_mul_single_of_ne h 1 a

/-- Right multiplication by `idMor X` fixes every basis morphism `u : X ⟶ Y` with source `X`. -/
@[simp, grind =]
theorem single_mul_idMor_of_eq {X Y : C} (u : X ⟶ Y) (a : k) :
    single ⟨X, Y, u⟩ a * idMor X = single ⟨X, Y, u⟩ a := by simp [idMor_def]

/-- Right multiplication by `idMor X` annihilates every basis morphism with `m.src ≠ X`. -/
@[simp, grind =]
theorem single_mul_idMor_of_ne {X : C} {m : CatMor C} (h : m.src ≠ X) (a : k) :
    single m a * idMor X = 0 :=
  single_mul_single_of_ne h.symm a 1

/-- Left multiplication by `idMor Y` projects coefficients onto morphisms with target `Y`. -/
@[simp, grind =]
theorem coeff_idMor_mul [DecidableEq C] (Y : C) (x : CategoryAlgebra k C) (m : CatMor C) :
    (idMor Y * x).coeff m = if m.tgt = Y then x.coeff m else 0 := by
  induction x using induction_on with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ =>
    rw [mul_add, coeff_add, Finsupp.add_apply, ih₁, ih₂, coeff_add, Finsupp.add_apply]
    split_ifs <;> simp
  | single n a =>
    rcases n with ⟨X₀, Y₀, u⟩
    by_cases hn : Y₀ = Y
    · subst Y₀
      rw [idMor_mul_single_of_eq, coeff_single]
      by_cases hm : m.tgt = Y
      · simp only [hm, ↓reduceIte]
      · have hne : (⟨X₀, Y, u⟩ : CatMor C) ≠ m := fun heq ↦ hm (congrArg CatMor.tgt heq).symm
        simp only [hm, ↓reduceIte, Finsupp.single_eq_of_ne hne.symm]
    · rw [idMor_mul_single_of_ne hn, coeff_zero, Finsupp.zero_apply]
      by_cases hm : m.tgt = Y
      · have hne : (⟨X₀, Y₀, u⟩ : CatMor C) ≠ m :=
          fun heq ↦ hn ((congrArg CatMor.tgt heq).trans hm)
        simp only [hm, ↓reduceIte, coeff_single]
        exact (Finsupp.single_eq_of_ne hne.symm).symm
      · simp only [hm, ↓reduceIte]

/-- Right multiplication by `idMor X` projects coefficients onto morphisms with source `X`. -/
@[simp, grind =]
theorem coeff_mul_idMor [DecidableEq C] (x : CategoryAlgebra k C) (X : C) (m : CatMor C) :
    (x * idMor X).coeff m = if m.src = X then x.coeff m else 0 := by
  induction x using induction_on with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ =>
    rw [add_mul, coeff_add, Finsupp.add_apply, ih₁, ih₂, coeff_add, Finsupp.add_apply]
    split_ifs <;> simp
  | single n a =>
    rcases n with ⟨X₀, Y₀, u⟩
    by_cases hn : X₀ = X
    · subst X₀
      rw [single_mul_idMor_of_eq, coeff_single]
      by_cases hm : m.src = X
      · simp only [hm, ↓reduceIte]
      · have hne : (⟨X, Y₀, u⟩ : CatMor C) ≠ m := fun heq ↦ hm (congrArg CatMor.src heq).symm
        simp only [hm, ↓reduceIte, Finsupp.single_eq_of_ne hne.symm]
    · rw [single_mul_idMor_of_ne hn, coeff_zero, Finsupp.zero_apply]
      by_cases hm : m.src = X
      · have hne : (⟨X₀, Y₀, u⟩ : CatMor C) ≠ m :=
          fun heq ↦ hn ((congrArg CatMor.src heq).trans hm)
        simp only [hm, ↓reduceIte, coeff_single]
        exact (Finsupp.single_eq_of_ne hne.symm).symm
      · simp only [hm, ↓reduceIte]

/-- Two-sided Peirce corner `idMor Y * x * idMor X` projects onto morphisms `X ⟶ Y`. -/
@[grind =]
theorem coeff_idMor_mul_mul_idMor [DecidableEq C] (Y X : C) (x : CategoryAlgebra k C)
    (m : CatMor C) :
    (idMor Y * x * idMor X).coeff m = if m.src = X ∧ m.tgt = Y then x.coeff m else 0 := by
  rw [coeff_mul_idMor, coeff_idMor_mul]
  by_cases hs : m.src = X <;> by_cases ht : m.tgt = Y <;> simp [hs, ht]

end Idempotents

section FintypeSemiring

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Fintype C]

/-- Multiplicative identity `1 = ∑ X : C, idMor X` of `CategoryAlgebra k C` when `[Fintype C]`. -/
instance instOne : One (CategoryAlgebra k C) where
  one := ∑ X : C, idMor X

/-- Definitional expansion of `1 : CategoryAlgebra k C` as the sum of all object idempotents. -/
theorem one_def : (1 : CategoryAlgebra k C) = ∑ X : C, idMor X := rfl

private theorem one_mul_alg (x : CategoryAlgebra k C) :
    (1 : CategoryAlgebra k C) * x = x := by
  induction x using induction_on with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => rw [mul_add, ih₁, ih₂]
  | single m a =>
    rw [one_def, Finset.sum_mul]
    rcases m with ⟨X, Y, u⟩
    rw [Finset.sum_eq_single Y
      (fun Z _ hZY ↦ idMor_mul_single_of_ne hZY.symm a)
      (fun hY ↦ absurd (Finset.mem_univ Y) hY)]
    exact idMor_mul_single_of_eq u a

private theorem mul_one_alg (x : CategoryAlgebra k C) :
    x * (1 : CategoryAlgebra k C) = x := by
  induction x using induction_on with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => rw [add_mul, ih₁, ih₂]
  | single m a =>
    rw [one_def, Finset.mul_sum]
    rcases m with ⟨X, Y, u⟩
    rw [Finset.sum_eq_single X
      (fun Z _ hZX ↦ single_mul_idMor_of_ne hZX.symm a)
      (fun hX ↦ absurd (Finset.mem_univ X) hX)]
    exact single_mul_idMor_of_eq u a

/-- Unital semiring structure on `CategoryAlgebra k C` when `[Fintype C]`. -/
instance instSemiring : Semiring (CategoryAlgebra k C) where
  __ := instNonUnitalSemiring
  __ := instOne
  one_mul x := by exact one_mul_alg x
  mul_one x := by exact mul_one_alg x
  natCast n := n • (1 : CategoryAlgebra k C)
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ _

/-- The object idempotents `fun X : C ↦ idMor X` form a complete orthogonal family of idempotents
in `CategoryAlgebra k C` when `[Fintype C]`. -/
theorem completeOrthogonalIdempotents_idMor :
    CompleteOrthogonalIdempotents (fun X : C ↦ (idMor X : CategoryAlgebra k C)) where
  idem := isIdempotentElem_idMor
  ortho {_ _} h := idMor_mul_idMor_of_ne h
  complete := one_def.symm

end FintypeSemiring

section FintypeRing

variable {k : Type w} [Ring k] {C : Type u} [Category.{v} C] [Fintype C]

/-- Unital ring structure on `CategoryAlgebra k C` when `[Ring k]` and `[Fintype C]`. -/
instance instRing : Ring (CategoryAlgebra k C) where
  __ := instSemiring
  __ := instNonUnitalRing
  intCast z := z • (1 : CategoryAlgebra k C)
  intCast_ofNat _ := natCast_zsmul _ _
  intCast_negSucc _ := negSucc_zsmul _ _

end FintypeRing

section FintypeAlgebra

variable {k : Type w} [CommSemiring k] {C : Type u} [Category.{v} C] [Fintype C]

/-- Unital `k`-algebra structure on `CategoryAlgebra k C` when `[CommSemiring k]` and
`[Fintype C]`. -/
instance instAlgebra : Algebra k (CategoryAlgebra k C) :=
  Algebra.ofModule (fun r x y ↦ smul_mul_assoc r x y) (fun r x y ↦ mul_smul_comm r x y)

/-- Action of `algebraMap k (CategoryAlgebra k C)` as scalar multiple of `1`. -/
theorem algebraMap_apply (r : k) :
    algebraMap k (CategoryAlgebra k C) r = r • (1 : CategoryAlgebra k C) := by rfl

end FintypeAlgebra

/-! ### 5. Canonical Equivalence `CategoryAlgebra k (SingleObj M) ≃ₐ[k] MonoidAlgebra k M` -/

section SingleObj

/-- Bijection between bundled morphisms of `SingleObj M` and elements of the monoid `M`. -/
def catMorSingleObjEquiv (M : Type u) [Monoid M] : CatMor (SingleObj M) ≃ M where
  toFun m := m.hom
  invFun g := ⟨SingleObj.star M, SingleObj.star M, g⟩
  left_inv m := by
    rcases m with ⟨x, y, g⟩
    cases Quiver.SingleObj.ext (x := x) (y := SingleObj.star M)
    cases Quiver.SingleObj.ext (x := y) (y := SingleObj.star M)
    rfl
  right_inv _ := rfl

/-- Forward application of `CategoryAlgebra.catMorSingleObjEquiv`. -/
@[simp, grind =]
theorem catMorSingleObjEquiv_apply {M : Type u} [Monoid M] (m : CatMor (SingleObj M)) :
    catMorSingleObjEquiv M m = m.hom := by rfl

/-- Inverse application of `CategoryAlgebra.catMorSingleObjEquiv`. -/
@[simp, grind =]
theorem catMorSingleObjEquiv_symm_apply {M : Type u} [Monoid M] (g : M) :
    (catMorSingleObjEquiv M).symm g = ⟨SingleObj.star M, SingleObj.star M, g⟩ := by rfl

/-- Canonical ring isomorphism `CategoryAlgebra k (SingleObj M) ≃+* MonoidAlgebra k M`
without opposite-monoid twisting, witnessing compatibility of right-to-left functional
multiplication on `CategoryAlgebra` with `SingleObj.comp_as_mul` (`g₂ ≫ g₁ = g₁ * g₂`). -/
def singleObjRingEquiv (k : Type w) (M : Type u) [Semiring k] [Monoid M] :
    CategoryAlgebra k (SingleObj M) ≃+* MonoidAlgebra k M where
  toFun x := MonoidAlgebra.ofCoeff (x.coeff.equivMapDomain (catMorSingleObjEquiv M))
  invFun y := ofCoeff (y.coeff.equivMapDomain (catMorSingleObjEquiv M).symm)
  left_inv x := by
    ext m
    rcases m with ⟨x₀, y₀, g₀⟩
    cases Quiver.SingleObj.ext (x := x₀) (y := SingleObj.star M)
    cases Quiver.SingleObj.ext (x := y₀) (y := SingleObj.star M)
    simp [Finsupp.equivMapDomain_apply]
  right_inv y := by ext g; simp [Finsupp.equivMapDomain_apply]
  map_add' x y := by ext g; simp
  map_mul' x y := by
    let fwd : CategoryAlgebra k (SingleObj M) →+ MonoidAlgebra k M :=
      { toFun := fun z ↦ MonoidAlgebra.ofCoeff (z.coeff.equivMapDomain (catMorSingleObjEquiv M))
        map_zero' := by ext g; simp
        map_add' := fun z₁ z₂ ↦ by ext g; simp }
    change fwd (x * y) = fwd x * fwd y
    have hsingle : ∀ (m : CatMor (SingleObj M)) (a : k),
        fwd (single m a) = MonoidAlgebra.single m.hom a := by
      intro m a
      ext g
      rcases m with ⟨x₀, y₀, g₀⟩
      cases Quiver.SingleObj.ext (x := x₀) (y := SingleObj.star M)
      cases Quiver.SingleObj.ext (x := y₀) (y := SingleObj.star M)
      simp [fwd]
    induction x using induction_on with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => rw [add_mul, map_add, map_add, add_mul, ih₁, ih₂]
    | single m₁ a =>
      induction y using induction_on with
      | zero => simp
      | add y₁ y₂ ih₁ ih₂ => rw [mul_add, map_add, map_add, mul_add, ih₁, ih₂]
      | single m₂ b =>
        rcases m₁ with ⟨x₁, y₁, g₁⟩; rcases m₂ with ⟨x₂, y₂, g₂⟩
        cases Quiver.SingleObj.ext (x := x₁) (y := SingleObj.star M)
        cases Quiver.SingleObj.ext (x := y₁) (y := SingleObj.star M)
        cases Quiver.SingleObj.ext (x := x₂) (y := SingleObj.star M)
        cases Quiver.SingleObj.ext (x := y₂) (y := SingleObj.star M)
        rw [single_mul_single_of_eq, hsingle, hsingle, hsingle, MonoidAlgebra.single_mul_single,
          SingleObj.comp_as_mul]

/-- Coefficient formula for `CategoryAlgebra.singleObjRingEquiv`. -/
@[simp, grind =]
theorem coeff_singleObjRingEquiv {k : Type w} {M : Type u} [Semiring k] [Monoid M]
    (x : CategoryAlgebra k (SingleObj M)) (g : M) :
    (singleObjRingEquiv k M x).coeff g = x.coeff ⟨SingleObj.star M, SingleObj.star M, g⟩ := by
  simp [singleObjRingEquiv, Finsupp.equivMapDomain_apply]

/-- Inverse coefficient formula for `CategoryAlgebra.singleObjRingEquiv`. -/
@[simp, grind =]
theorem coeff_singleObjRingEquiv_symm {k : Type w} {M : Type u} [Semiring k] [Monoid M]
    (y : MonoidAlgebra k M) (m : CatMor (SingleObj M)) :
    ((singleObjRingEquiv k M).symm y).coeff m = y.coeff m.hom := by
  change (ofCoeff (y.coeff.equivMapDomain (catMorSingleObjEquiv M).symm)).coeff m = y.coeff m.hom
  simp [Finsupp.equivMapDomain_apply]

/-- Action of `CategoryAlgebra.singleObjRingEquiv` on a basis singleton. -/
@[simp, grind =]
theorem singleObjRingEquiv_single {k : Type w} {M : Type u} [Semiring k] [Monoid M]
    (g : M) (a : k) :
    singleObjRingEquiv k M (single ⟨SingleObj.star M, SingleObj.star M, g⟩ a) =
      MonoidAlgebra.single g a := by
  classical
  ext h
  by_cases hgh : g = h
  · subst hgh; simp
  · have hne : (⟨SingleObj.star M, SingleObj.star M, g⟩ : CatMor (SingleObj M)) ≠
        ⟨SingleObj.star M, SingleObj.star M, h⟩ := fun heq ↦ hgh (congrArg CatMor.hom heq)
    simp [Finsupp.single_eq_of_ne (Ne.symm hgh), Finsupp.single_eq_of_ne hne.symm]

/-- Action of `(CategoryAlgebra.singleObjRingEquiv k M).symm` on `MonoidAlgebra.single g a`. -/
@[simp, grind =]
theorem singleObjRingEquiv_symm_single {k : Type w} {M : Type u} [Semiring k] [Monoid M]
    (g : M) (a : k) :
    (singleObjRingEquiv k M).symm (MonoidAlgebra.single g a) =
      single ⟨SingleObj.star M, SingleObj.star M, g⟩ a :=
  (singleObjRingEquiv k M).injective (by simp)

/-- Canonical `k`-algebra isomorphism `CategoryAlgebra k (SingleObj M) ≃ₐ[k] MonoidAlgebra k M`
for any monoid `M` and commutative semiring `k`. -/
def singleObjAlgEquiv (k : Type w) (M : Type u) [CommSemiring k] [Monoid M] :
    CategoryAlgebra k (SingleObj M) ≃ₐ[k] MonoidAlgebra k M where
  __ := singleObjRingEquiv k M
  commutes' r := by
    have hsmul : ∀ x, singleObjRingEquiv k M (r • x) = r • singleObjRingEquiv k M x := by
      intro x; ext g; simp
    change singleObjRingEquiv k M (algebraMap k (CategoryAlgebra k (SingleObj M)) r) =
      algebraMap k (MonoidAlgebra k M) r
    rw [algebraMap_apply, hsmul, map_one, Algebra.algebraMap_eq_smul_one]

/-- Coefficient formula for `CategoryAlgebra.singleObjAlgEquiv`. -/
@[simp, grind =]
theorem coeff_singleObjAlgEquiv {k : Type w} {M : Type u} [CommSemiring k] [Monoid M]
    (x : CategoryAlgebra k (SingleObj M)) (g : M) :
    (singleObjAlgEquiv k M x).coeff g = x.coeff ⟨SingleObj.star M, SingleObj.star M, g⟩ :=
  coeff_singleObjRingEquiv x g

/-- Inverse coefficient formula for `CategoryAlgebra.singleObjAlgEquiv`. -/
@[simp, grind =]
theorem coeff_singleObjAlgEquiv_symm {k : Type w} {M : Type u} [CommSemiring k] [Monoid M]
    (y : MonoidAlgebra k M) (m : CatMor (SingleObj M)) :
    ((singleObjAlgEquiv k M).symm y).coeff m = y.coeff m.hom :=
  coeff_singleObjRingEquiv_symm y m

/-- Action of `CategoryAlgebra.singleObjAlgEquiv` on a basis singleton. -/
@[simp, grind =]
theorem singleObjAlgEquiv_single {k : Type w} {M : Type u} [CommSemiring k] [Monoid M]
    (g : M) (a : k) :
    singleObjAlgEquiv k M (single ⟨SingleObj.star M, SingleObj.star M, g⟩ a) =
      MonoidAlgebra.single g a :=
  singleObjRingEquiv_single g a

/-- Action of `(CategoryAlgebra.singleObjAlgEquiv k M).symm` on `MonoidAlgebra.single g a`. -/
@[simp, grind =]
theorem singleObjAlgEquiv_symm_single {k : Type w} {M : Type u} [CommSemiring k] [Monoid M]
    (g : M) (a : k) :
    (singleObjAlgEquiv k M).symm (MonoidAlgebra.single g a) =
      single ⟨SingleObj.star M, SingleObj.star M, g⟩ a :=
  singleObjRingEquiv_symm_single g a

end SingleObj

end CategoryAlgebra

end CategoryTheory
