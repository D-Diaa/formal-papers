module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Associative Bimodules, Matched Pairs, Bicrossed Products, Connes Cocycles, and O-Operators

Coordinate-free theory over an arbitrary commutative ring `R` of:
- non-unital associative algebra bimodules (`NonUnitalAlgebra.IsAssocBimodule`), regular bimodules,
  and dual bimodules (`NonUnitalAlgebra.IsAssocBimodule.dual`);
- matched pairs of non-unital associative algebras (`NonUnitalAlgebra.IsAssocMatchedPair`), the
  bicrossed product multiplication (`NonUnitalAlgebra.bicrossedMul`), the associativity
  characterization (`NonUnitalAlgebra.isAssocMatchedPair_iff_assoc`), and the bundled bicrossed
  algebra `NonUnitalAlgebra.AssocBicrossed`;
- commutative Connes cocycles (`NonUnitalAlgebra.IsCommConnesCocycle`) and the four-fold cyclic
  identity (`NonUnitalAlgebra.IsCommConnesCocycle.two_nsmul_cocycle_four`);
- associative O-operators (`NonUnitalAlgebra.IsAssocOOperator`) and the induced associative
  multiplication (`NonUnitalAlgebra.oOperatorMul`);
- characteristic-free `[Nontrivial R]` positive and negative witnesses for all four predicates.

## Main declarations

- `NonUnitalAlgebra.IsAssocBimodule`, `NonUnitalAlgebra.isAssocBimodule_def`,
  `NonUnitalAlgebra.isAssocBimodule_iff`, `NonUnitalAlgebra.IsAssocBimodule.dual`,
  `NonUnitalAlgebra.regLeftMul`, `NonUnitalAlgebra.regRightMul`,
  `NonUnitalAlgebra.isAssocBimodule_regLeftMul_regRightMul`
- `NonUnitalAlgebra.IsAssocMatchedPair`, `NonUnitalAlgebra.isAssocMatchedPair_def`,
  `NonUnitalAlgebra.isAssocMatchedPair_iff`, `NonUnitalAlgebra.bicrossedMul`,
  `NonUnitalAlgebra.isAssocMatchedPair_iff_assoc`, `NonUnitalAlgebra.AssocBicrossed`,
  `NonUnitalAlgebra.AssocBicrossed.nonUnitalRing`, `NonUnitalAlgebra.AssocBicrossed.inl`,
  `NonUnitalAlgebra.AssocBicrossed.inr`
- `NonUnitalAlgebra.IsCommConnesCocycle`, `NonUnitalAlgebra.isCommConnesCocycle_def`,
  `NonUnitalAlgebra.isCommConnesCocycle_iff`,
  `NonUnitalAlgebra.IsCommConnesCocycle.two_nsmul_cocycle_four`
- `NonUnitalAlgebra.IsAssocOOperator`, `NonUnitalAlgebra.isAssocOOperator_def`,
  `NonUnitalAlgebra.isAssocOOperator_iff`, `NonUnitalAlgebra.oOperatorMul`,
  `NonUnitalAlgebra.IsAssocBimodule.oOperatorMul_assoc`
-/

@[expose] public section

namespace NonUnitalAlgebra

/-! ### 1. Non-Unital Associative Bimodules -/

section Bimodule

variable {R A V : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- A pair of `R`-linear maps `l, r : A →ₗ[R] Module.End R V` makes `V` an
*associative bimodule* over the non-unital associative `R`-algebra `A` when `l` is an algebra
homomorphism, `r` is an algebra anti-homomorphism, and the left and right actions commute:
1. `l (x * y) = l x ∘ₗ l y`,
2. `r (x * y) = r y ∘ₗ r x`,
3. `l x ∘ₗ r y = r y ∘ₗ l x`. -/
def IsAssocBimodule (l r : A →ₗ[R] Module.End R V) : Prop :=
  (∀ x y : A, l (x * y) = l x ∘ₗ l y) ∧
  (∀ x y : A, r (x * y) = r y ∘ₗ r x) ∧
  (∀ x y : A, l x ∘ₗ r y = r y ∘ₗ l x)

/-- Definitional unfolding of `NonUnitalAlgebra.IsAssocBimodule`. -/
theorem isAssocBimodule_def (l r : A →ₗ[R] Module.End R V) :
    IsAssocBimodule l r =
      ((∀ x y : A, l (x * y) = l x ∘ₗ l y) ∧
       (∀ x y : A, r (x * y) = r y ∘ₗ r x) ∧
       (∀ x y : A, l x ∘ₗ r y = r y ∘ₗ l x)) := rfl

/-- Characterization of `NonUnitalAlgebra.IsAssocBimodule`. -/
@[simp, grind =]
theorem isAssocBimodule_iff {l r : A →ₗ[R] Module.End R V} :
    IsAssocBimodule l r ↔
      (∀ x y : A, l (x * y) = l x ∘ₗ l y) ∧
      (∀ x y : A, r (x * y) = r y ∘ₗ r x) ∧
      (∀ x y : A, l x ∘ₗ r y = r y ∘ₗ l x) := Iff.rfl

/-- Pointwise characterization of `NonUnitalAlgebra.IsAssocBimodule`. -/
theorem isAssocBimodule_iff_apply {l r : A →ₗ[R] Module.End R V} :
    IsAssocBimodule l r ↔
      (∀ x y : A, ∀ v : V, l (x * y) v = l x (l y v)) ∧
      (∀ x y : A, ∀ v : V, r (x * y) v = r y (r x v)) ∧
      (∀ x y : A, ∀ v : V, l x (r y v) = r y (l x v)) := by
  simp only [isAssocBimodule_iff, LinearMap.ext_iff, LinearMap.comp_apply]

/-- Left action compatibility `l (x * y) = l x ∘ₗ l y` of an associative bimodule. -/
theorem IsAssocBimodule.left_mul {l r : A →ₗ[R] Module.End R V}
    (h : IsAssocBimodule l r) (x y : A) : l (x * y) = l x ∘ₗ l y :=
  h.1 x y

/-- Right action compatibility `r (x * y) = r y ∘ₗ r x` of an associative bimodule. -/
theorem IsAssocBimodule.right_mul {l r : A →ₗ[R] Module.End R V}
    (h : IsAssocBimodule l r) (x y : A) : r (x * y) = r y ∘ₗ r x :=
  h.2.1 x y

/-- Commutativity `l x ∘ₗ r y = r y ∘ₗ l x` of left and right actions in an associative
bimodule. -/
theorem IsAssocBimodule.left_right_comm {l r : A →ₗ[R] Module.End R V}
    (h : IsAssocBimodule l r) (x y : A) : l x ∘ₗ r y = r y ∘ₗ l x :=
  h.2.2 x y

/-- Pointwise left action compatibility `l (x * y) v = l x (l y v)`. -/
theorem IsAssocBimodule.left_mul_apply {l r : A →ₗ[R] Module.End R V}
    (h : IsAssocBimodule l r) (x y : A) (v : V) : l (x * y) v = l x (l y v) :=
  DFunLike.congr_fun (h.1 x y) v

/-- Pointwise right action compatibility `r (x * y) v = r y (r x v)`. -/
theorem IsAssocBimodule.right_mul_apply {l r : A →ₗ[R] Module.End R V}
    (h : IsAssocBimodule l r) (x y : A) (v : V) : r (x * y) v = r y (r x v) :=
  DFunLike.congr_fun (h.2.1 x y) v

/-- Pointwise commutativity `l x (r y v) = r y (l x v)` of left and right actions. -/
theorem IsAssocBimodule.left_right_apply {l r : A →ₗ[R] Module.End R V}
    (h : IsAssocBimodule l r) (x y : A) (v : V) : l x (r y v) = r y (l x v) :=
  DFunLike.congr_fun (h.2.2 x y) v

/-- The trivial zero pair `(0, 0)` forms an associative bimodule. -/
theorem isAssocBimodule_zero :
    IsAssocBimodule (0 : A →ₗ[R] Module.End R V) 0 :=
  ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- **Dual bimodule**: if `(l, r)` is an associative bimodule of `A` on `V`, then `(r*, l*)` is
an associative bimodule of `A` on `Module.Dual R V`, where `f* = Module.Dual.transpose ∘ₗ f`. -/
theorem IsAssocBimodule.dual {l r : A →ₗ[R] Module.End R V} (h : IsAssocBimodule l r) :
    IsAssocBimodule (Module.Dual.transpose ∘ₗ r) (Module.Dual.transpose ∘ₗ l) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩ <;> ext φ v
  · exact congrArg φ (h.right_mul_apply x y v)
  · exact congrArg φ (h.left_mul_apply x y v)
  · exact congrArg φ (h.left_right_apply y x v)

end Bimodule

section RegularBimodule

variable (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Regular left multiplication `x ↦ (y ↦ x * y)` as an `R`-linear map
`A →ₗ[R] Module.End R A`. -/
def regLeftMul : A →ₗ[R] Module.End R A :=
  LinearMap.mul R A

/-- Definitional unfolding of `NonUnitalAlgebra.regLeftMul`. -/
theorem regLeftMul_def : regLeftMul R A = LinearMap.mul R A := rfl

/-- Evaluation of `NonUnitalAlgebra.regLeftMul`. -/
@[simp, grind =]
theorem regLeftMul_apply (x y : A) : regLeftMul R A x y = x * y := rfl

/-- Compatibility between `NonUnitalAlgebra.regLeftMul` and `LinearMap.mulLeft`. -/
theorem regLeftMul_eq_mulLeft (x : A) : regLeftMul R A x = LinearMap.mulLeft R x := rfl

/-- Regular right multiplication `x ↦ (y ↦ y * x)` as an `R`-linear map
`A →ₗ[R] Module.End R A`. -/
def regRightMul : A →ₗ[R] Module.End R A :=
  (LinearMap.mul R A).flip

/-- Definitional unfolding of `NonUnitalAlgebra.regRightMul`. -/
theorem regRightMul_def : regRightMul R A = (LinearMap.mul R A).flip := rfl

/-- Evaluation of `NonUnitalAlgebra.regRightMul`. -/
@[simp, grind =]
theorem regRightMul_apply (x y : A) : regRightMul R A x y = y * x := rfl

/-- Compatibility between `NonUnitalAlgebra.regRightMul` and `LinearMap.mulRight`. -/
theorem regRightMul_eq_mulRight (x : A) : regRightMul R A x = LinearMap.mulRight R x := rfl

/-- The regular bimodule `(regLeftMul R A, regRightMul R A)` of a non-unital associative
`R`-algebra `A` is an associative bimodule. -/
theorem isAssocBimodule_regLeftMul_regRightMul :
    IsAssocBimodule (regLeftMul R A) (regRightMul R A) := by
  rw [isAssocBimodule_iff_apply]
  refine ⟨fun x y z ↦ mul_assoc x y z, fun x y z ↦ (mul_assoc z x y).symm,
    fun x y z ↦ (mul_assoc x z y).symm⟩

end RegularBimodule

/-! ### 2. Matched Pairs and Bicrossed Products of Non-Unital Associative Algebras -/

section MatchedPair

variable {R A₁ A₂ : Type*} [CommRing R] [NonUnitalRing A₁] [Module R A₁]
  [NonUnitalRing A₂] [Module R A₂]

/-- Two non-unital associative `R`-algebras `A₁` and `A₂` equipped with `R`-linear maps
`l₁, r₁ : A₁ →ₗ[R] Module.End R A₂` and `l₂, r₂ : A₂ →ₗ[R] Module.End R A₁`
form a *matched pair of associative algebras* if `(l₁, r₁)` and `(l₂, r₂)` are associative
bimodules and the six compatibility identities (AM1)–(AM6) hold for all `x, y : A₁` and
`a, b : A₂`. -/
def IsAssocMatchedPair (l₁ r₁ : A₁ →ₗ[R] Module.End R A₂)
    (l₂ r₂ : A₂ →ₗ[R] Module.End R A₁) : Prop :=
  IsAssocBimodule l₁ r₁ ∧
  IsAssocBimodule l₂ r₂ ∧
  (∀ x : A₁, ∀ a b : A₂, l₁ x (a * b) = l₁ (r₂ a x) b + l₁ x a * b) ∧
  (∀ x : A₁, ∀ a b : A₂, r₁ x (a * b) = r₁ (l₂ b x) a + a * r₁ x b) ∧
  (∀ a : A₂, ∀ x y : A₁, l₂ a (x * y) = l₂ (r₁ x a) y + l₂ a x * y) ∧
  (∀ a : A₂, ∀ x y : A₁, r₂ a (x * y) = r₂ (l₁ y a) x + x * r₂ a y) ∧
  (∀ x : A₁, ∀ a b : A₂,
    l₁ (l₂ a x) b + r₁ x a * b - r₁ (r₂ b x) a - a * l₁ x b = 0) ∧
  (∀ x y : A₁, ∀ a : A₂,
    l₂ (l₁ x a) y + r₂ a x * y - r₂ (r₁ y a) x - x * l₂ a y = 0)

/-- Definitional unfolding of `NonUnitalAlgebra.IsAssocMatchedPair`. -/
theorem isAssocMatchedPair_def (l₁ r₁ : A₁ →ₗ[R] Module.End R A₂)
    (l₂ r₂ : A₂ →ₗ[R] Module.End R A₁) :
    IsAssocMatchedPair l₁ r₁ l₂ r₂ =
      (IsAssocBimodule l₁ r₁ ∧
       IsAssocBimodule l₂ r₂ ∧
       (∀ x : A₁, ∀ a b : A₂, l₁ x (a * b) = l₁ (r₂ a x) b + l₁ x a * b) ∧
       (∀ x : A₁, ∀ a b : A₂, r₁ x (a * b) = r₁ (l₂ b x) a + a * r₁ x b) ∧
       (∀ a : A₂, ∀ x y : A₁, l₂ a (x * y) = l₂ (r₁ x a) y + l₂ a x * y) ∧
       (∀ a : A₂, ∀ x y : A₁, r₂ a (x * y) = r₂ (l₁ y a) x + x * r₂ a y) ∧
       (∀ x : A₁, ∀ a b : A₂,
         l₁ (l₂ a x) b + r₁ x a * b - r₁ (r₂ b x) a - a * l₁ x b = 0) ∧
       (∀ x y : A₁, ∀ a : A₂,
         l₂ (l₁ x a) y + r₂ a x * y - r₂ (r₁ y a) x - x * l₂ a y = 0)) :=
  rfl

/-- Characterization of `NonUnitalAlgebra.IsAssocMatchedPair`. -/
@[simp, grind =]
theorem isAssocMatchedPair_iff {l₁ r₁ : A₁ →ₗ[R] Module.End R A₂}
    {l₂ r₂ : A₂ →ₗ[R] Module.End R A₁} :
    IsAssocMatchedPair l₁ r₁ l₂ r₂ ↔
      IsAssocBimodule l₁ r₁ ∧
      IsAssocBimodule l₂ r₂ ∧
      (∀ x : A₁, ∀ a b : A₂, l₁ x (a * b) = l₁ (r₂ a x) b + l₁ x a * b) ∧
      (∀ x : A₁, ∀ a b : A₂, r₁ x (a * b) = r₁ (l₂ b x) a + a * r₁ x b) ∧
      (∀ a : A₂, ∀ x y : A₁, l₂ a (x * y) = l₂ (r₁ x a) y + l₂ a x * y) ∧
      (∀ a : A₂, ∀ x y : A₁, r₂ a (x * y) = r₂ (l₁ y a) x + x * r₂ a y) ∧
      (∀ x : A₁, ∀ a b : A₂,
        l₁ (l₂ a x) b + r₁ x a * b - r₁ (r₂ b x) a - a * l₁ x b = 0) ∧
      (∀ x y : A₁, ∀ a : A₂,
        l₂ (l₁ x a) y + r₂ a x * y - r₂ (r₁ y a) x - x * l₂ a y = 0) :=
  Iff.rfl

section MatchedPairAccessors
variable {l₁ r₁ : A₁ →ₗ[R] Module.End R A₂}
  {l₂ r₂ : A₂ →ₗ[R] Module.End R A₁}

/-- First associative bimodule `(l₁, r₁)` of a matched pair. -/
theorem IsAssocMatchedPair.bimodule₁ (h : IsAssocMatchedPair l₁ r₁ l₂ r₂) :
    IsAssocBimodule l₁ r₁ := h.1

/-- Second associative bimodule `(l₂, r₂)` of a matched pair. -/
theorem IsAssocMatchedPair.bimodule₂ (h : IsAssocMatchedPair l₁ r₁ l₂ r₂) :
    IsAssocBimodule l₂ r₂ := h.2.1

/-- Compatibility condition (AM1) of an associative matched pair. -/
theorem IsAssocMatchedPair.am1 (h : IsAssocMatchedPair l₁ r₁ l₂ r₂)
    (x : A₁) (a b : A₂) :
    l₁ x (a * b) = l₁ (r₂ a x) b + l₁ x a * b := h.2.2.1 x a b

/-- Compatibility condition (AM2) of an associative matched pair. -/
theorem IsAssocMatchedPair.am2 (h : IsAssocMatchedPair l₁ r₁ l₂ r₂)
    (x : A₁) (a b : A₂) :
    r₁ x (a * b) = r₁ (l₂ b x) a + a * r₁ x b := h.2.2.2.1 x a b

/-- Compatibility condition (AM3) of an associative matched pair. -/
theorem IsAssocMatchedPair.am3 (h : IsAssocMatchedPair l₁ r₁ l₂ r₂)
    (a : A₂) (x y : A₁) :
    l₂ a (x * y) = l₂ (r₁ x a) y + l₂ a x * y := h.2.2.2.2.1 a x y

/-- Compatibility condition (AM4) of an associative matched pair. -/
theorem IsAssocMatchedPair.am4 (h : IsAssocMatchedPair l₁ r₁ l₂ r₂)
    (a : A₂) (x y : A₁) :
    r₂ a (x * y) = r₂ (l₁ y a) x + x * r₂ a y := h.2.2.2.2.2.1 a x y

/-- Compatibility condition (AM5) of an associative matched pair. -/
theorem IsAssocMatchedPair.am5 (h : IsAssocMatchedPair l₁ r₁ l₂ r₂)
    (x : A₁) (a b : A₂) :
    l₁ (l₂ a x) b + r₁ x a * b - r₁ (r₂ b x) a - a * l₁ x b = 0 :=
  h.2.2.2.2.2.2.1 x a b

/-- Compatibility condition (AM6) of an associative matched pair. -/
theorem IsAssocMatchedPair.am6 (h : IsAssocMatchedPair l₁ r₁ l₂ r₂)
    (x y : A₁) (a : A₂) :
    l₂ (l₁ x a) y + r₂ a x * y - r₂ (r₁ y a) x - x * l₂ a y = 0 :=
  h.2.2.2.2.2.2.2 x y a

/-- Symmetry of `IsAssocMatchedPair` under swapping `(A₁, l₁, r₁)` and
`(A₂, l₂, r₂)`. -/
theorem IsAssocMatchedPair.symm (h : IsAssocMatchedPair l₁ r₁ l₂ r₂) :
    IsAssocMatchedPair l₂ r₂ l₁ r₁ :=
  ⟨h.2.1, h.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.1, h.2.2.2.1,
    fun a x y ↦ h.2.2.2.2.2.2.2 x y a, fun a b x ↦ h.2.2.2.2.2.2.1 x a b⟩

end MatchedPairAccessors

/-- The trivial zero maps form an associative matched pair. -/
theorem isAssocMatchedPair_zero :
    IsAssocMatchedPair (0 : A₁ →ₗ[R] Module.End R A₂) 0 0 0 :=
  ⟨isAssocBimodule_zero, isAssocBimodule_zero,
    fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
    fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
    fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

section Bicrossed

section BicrossedMul
variable [IsScalarTower R A₁ A₁] [SMulCommClass R A₁ A₁]
  [IsScalarTower R A₂ A₂] [SMulCommClass R A₂ A₂]

/-- The bicrossed product `R`-bilinear multiplication on `A₁ × A₂` associated to maps
`l₁, r₁ : A₁ →ₗ[R] Module.End R A₂` and `l₂, r₂ : A₂ →ₗ[R] Module.End R A₁`:
`(x, a) ⋈ (y, b) = (x * y + l₂ a y + r₂ b x, a * b + l₁ x b + r₁ y a)`. -/
def bicrossedMul (l₁ r₁ : A₁ →ₗ[R] Module.End R A₂)
    (l₂ r₂ : A₂ →ₗ[R] Module.End R A₁) :
    (A₁ × A₂) →ₗ[R] (A₁ × A₂) →ₗ[R] (A₁ × A₂) where
  toFun u :=
    { toFun := fun v ↦
        (u.1 * v.1 + l₂ u.2 v.1 + r₂ v.2 u.1,
         u.2 * v.2 + l₁ u.1 v.2 + r₁ v.1 u.2)
      map_add' := fun v₁ v₂ ↦ by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, mul_add, map_add, LinearMap.add_apply] <;>
          abel
      map_smul' := fun c v ↦ by
        ext <;>
          simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, mul_smul_comm, map_smul,
            LinearMap.smul_apply, smul_add] }
  map_add' u₁ u₂ := by
    apply LinearMap.ext; intro v
    ext <;> simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, LinearMap.coe_mk,
      AddHom.coe_mk, add_mul, map_add] <;> abel
  map_smul' c u := by
    apply LinearMap.ext; intro v
    ext <;>
      simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, LinearMap.smul_apply,
        LinearMap.coe_mk, AddHom.coe_mk, smul_mul_assoc, map_smul, smul_add]

/-- Definitional unfolding of `NonUnitalAlgebra.bicrossedMul`. -/
theorem bicrossedMul_def (l₁ r₁ : A₁ →ₗ[R] Module.End R A₂)
    (l₂ r₂ : A₂ →ₗ[R] Module.End R A₁) (x y : A₁) (a b : A₂) :
    bicrossedMul l₁ r₁ l₂ r₂ (x, a) (y, b) =
      (x * y + l₂ a y + r₂ b x, a * b + l₁ x b + r₁ y a) := rfl

/-- Componentwise evaluation of `NonUnitalAlgebra.bicrossedMul`. -/
@[simp, grind =]
theorem bicrossedMul_apply (l₁ r₁ : A₁ →ₗ[R] Module.End R A₂)
    (l₂ r₂ : A₂ →ₗ[R] Module.End R A₁) (u v : A₁ × A₂) :
    bicrossedMul l₁ r₁ l₂ r₂ u v =
      (u.1 * v.1 + l₂ u.2 v.1 + r₂ v.2 u.1,
       u.2 * v.2 + l₁ u.1 v.2 + r₁ v.1 u.2) := rfl

private theorem bicrossedMul_assoc_fst {l₁ r₁ : A₁ →ₗ[R] Module.End R A₂}
    {l₂ r₂ : A₂ →ₗ[R] Module.End R A₁} (h : IsAssocMatchedPair l₁ r₁ l₂ r₂)
    (u v w : A₁ × A₂) :
    (bicrossedMul l₁ r₁ l₂ r₂ (bicrossedMul l₁ r₁ l₂ r₂ u v) w).1 =
      (bicrossedMul l₁ r₁ l₂ r₂ u (bicrossedMul l₁ r₁ l₂ r₂ v w)).1 := by
  rcases u with ⟨x, a⟩; rcases v with ⟨y, b⟩; rcases w with ⟨z, c⟩
  simp only [bicrossedMul_apply, add_mul, mul_add, map_add, LinearMap.add_apply]
  rw [mul_assoc x y z, h.bimodule₂.left_mul_apply a b z, h.bimodule₂.right_mul_apply b c x,
    h.bimodule₂.left_right_apply a c y, h.am3 a y z, h.am4 c x y]
  apply eq_of_sub_eq_zero
  rw [← h.am6 x z b]
  abel

private theorem bicrossedMul_assoc_snd {l₁ r₁ : A₁ →ₗ[R] Module.End R A₂}
    {l₂ r₂ : A₂ →ₗ[R] Module.End R A₁} (h : IsAssocMatchedPair l₁ r₁ l₂ r₂)
    (u v w : A₁ × A₂) :
    (bicrossedMul l₁ r₁ l₂ r₂ (bicrossedMul l₁ r₁ l₂ r₂ u v) w).2 =
      (bicrossedMul l₁ r₁ l₂ r₂ u (bicrossedMul l₁ r₁ l₂ r₂ v w)).2 := by
  rcases u with ⟨x, a⟩; rcases v with ⟨y, b⟩; rcases w with ⟨z, c⟩
  simp only [bicrossedMul_apply, add_mul, mul_add, map_add, LinearMap.add_apply]
  rw [mul_assoc a b c, h.bimodule₁.left_mul_apply x y c, h.bimodule₁.right_mul_apply y z a,
    h.bimodule₁.left_right_apply x z b, h.am1 x b c, h.am2 z a b]
  apply eq_of_sub_eq_zero
  rw [← h.am5 y a c]
  abel

/-- **Matched pair associativity theorem**: the bicrossed product `bicrossedMul l₁ r₁ l₂ r₂`
is associative on `A₁ × A₂` if and only if `(l₁, r₁, l₂, r₂)` is a matched pair of
associative algebras. -/
theorem isAssocMatchedPair_iff_assoc {l₁ r₁ : A₁ →ₗ[R] Module.End R A₂}
    {l₂ r₂ : A₂ →ₗ[R] Module.End R A₁} :
    IsAssocMatchedPair l₁ r₁ l₂ r₂ ↔
      ∀ u v w : A₁ × A₂,
        bicrossedMul l₁ r₁ l₂ r₂ (bicrossedMul l₁ r₁ l₂ r₂ u v) w =
          bicrossedMul l₁ r₁ l₂ r₂ u (bicrossedMul l₁ r₁ l₂ r₂ v w) := by
  refine ⟨fun h u v w ↦
    Prod.ext (bicrossedMul_assoc_fst h u v w) (bicrossedMul_assoc_snd h u v w),
    fun hassoc ↦ ?_⟩
  have hfst : ∀ x₁ x₂ x₃ : A₁, ∀ a₁ a₂ a₃ : A₂,
      (bicrossedMul l₁ r₁ l₂ r₂
        (bicrossedMul l₁ r₁ l₂ r₂ (x₁, a₁) (x₂, a₂)) (x₃, a₃)).1 =
      (bicrossedMul l₁ r₁ l₂ r₂ (x₁, a₁)
        (bicrossedMul l₁ r₁ l₂ r₂ (x₂, a₂) (x₃, a₃))).1 :=
    fun x₁ x₂ x₃ a₁ a₂ a₃ ↦
      congrArg Prod.fst (hassoc (x₁, a₁) (x₂, a₂) (x₃, a₃))
  have hsnd : ∀ x₁ x₂ x₃ : A₁, ∀ a₁ a₂ a₃ : A₂,
      (bicrossedMul l₁ r₁ l₂ r₂
        (bicrossedMul l₁ r₁ l₂ r₂ (x₁, a₁) (x₂, a₂)) (x₃, a₃)).2 =
      (bicrossedMul l₁ r₁ l₂ r₂ (x₁, a₁)
        (bicrossedMul l₁ r₁ l₂ r₂ (x₂, a₂) (x₃, a₃))).2 :=
    fun x₁ x₂ x₃ a₁ a₂ a₃ ↦
      congrArg Prod.snd (hassoc (x₁, a₁) (x₂, a₂) (x₃, a₃))
  refine ⟨isAssocBimodule_iff_apply.mpr ⟨?_, ?_, ?_⟩,
    isAssocBimodule_iff_apply.mpr ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y c; simpa using hsnd x y 0 0 0 c
  · intro y z a; simpa using (hsnd 0 y z a 0 0).symm
  · intro x z b; simpa using (hsnd x 0 z 0 b 0).symm
  · intro a b z; simpa using hfst 0 0 z a b 0
  · intro b c x; simpa using (hfst x 0 0 0 b c).symm
  · intro a c y; simpa using (hfst 0 y 0 a 0 c).symm
  · intro x b c
    have h0 := hsnd x 0 0 0 b c
    simp only [bicrossedMul_apply, zero_mul, mul_zero, map_zero, LinearMap.zero_apply,
      add_zero, zero_add] at h0
    rw [← h0, add_comm]
  · intro z a b
    have h0 := hsnd 0 0 z a b 0
    simp only [bicrossedMul_apply, zero_mul, mul_zero, map_zero, LinearMap.zero_apply,
      add_zero, zero_add] at h0
    rw [h0, add_comm]
  · intro a y z
    have h0 := hfst 0 y z a 0 0
    simp only [bicrossedMul_apply, zero_mul, mul_zero, map_zero, LinearMap.zero_apply,
      add_zero, zero_add] at h0
    rw [← h0, add_comm]
  · intro c x y
    have h0 := hfst x y 0 0 0 c
    simp only [bicrossedMul_apply, zero_mul, mul_zero, map_zero, LinearMap.zero_apply,
      add_zero, zero_add] at h0
    rw [h0, add_comm]
  · intro y a c
    have h0 := hsnd 0 y 0 a 0 c
    simp only [bicrossedMul_apply, zero_mul, mul_zero, map_zero, LinearMap.zero_apply,
      add_zero, zero_add] at h0
    rw [← sub_eq_zero] at h0
    rw [← h0]
    abel
  · intro x z b
    have h0 := hfst x 0 z 0 b 0
    simp only [bicrossedMul_apply, zero_mul, mul_zero, map_zero, LinearMap.zero_apply,
      add_zero, zero_add] at h0
    rw [← sub_eq_zero] at h0
    rw [← h0]
    abel

end BicrossedMul

/-- Type wrapper equipping `A₁ × A₂` with the bicrossed product multiplication `bicrossedMul`
associated to `(l₁, r₁, l₂, r₂)`, avoiding diamond conflicts with `Prod.instMul`. -/
@[ext]
structure AssocBicrossed (l₁ r₁ : A₁ →ₗ[R] Module.End R A₂)
    (l₂ r₂ : A₂ →ₗ[R] Module.End R A₁) where
  /-- Underlying pair in `A₁ × A₂`. -/
  val : A₁ × A₂

namespace AssocBicrossed

variable {l₁ r₁ : A₁ →ₗ[R] Module.End R A₂}
  {l₂ r₂ : A₂ →ₗ[R] Module.End R A₁}

instance : Zero (AssocBicrossed l₁ r₁ l₂ r₂) := ⟨⟨0⟩⟩

instance : Inhabited (AssocBicrossed l₁ r₁ l₂ r₂) := ⟨0⟩

instance : Add (AssocBicrossed l₁ r₁ l₂ r₂) := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩

instance : Neg (AssocBicrossed l₁ r₁ l₂ r₂) := ⟨fun u ↦ ⟨-u.val⟩⟩

instance : Sub (AssocBicrossed l₁ r₁ l₂ r₂) := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩

instance : SMul ℕ (AssocBicrossed l₁ r₁ l₂ r₂) := ⟨fun n u ↦ ⟨n • u.val⟩⟩

instance : SMul ℤ (AssocBicrossed l₁ r₁ l₂ r₂) := ⟨fun z u ↦ ⟨z • u.val⟩⟩

instance : SMul R (AssocBicrossed l₁ r₁ l₂ r₂) := ⟨fun c u ↦ ⟨c • u.val⟩⟩

@[simp, grind =] theorem zero_val : (0 : AssocBicrossed l₁ r₁ l₂ r₂).val = 0 := rfl

@[simp, grind =] theorem add_val (u v : AssocBicrossed l₁ r₁ l₂ r₂) :
    (u + v).val = u.val + v.val := rfl

@[simp, grind =] theorem neg_val (u : AssocBicrossed l₁ r₁ l₂ r₂) : (-u).val = -u.val := rfl

@[simp, grind =] theorem sub_val (u v : AssocBicrossed l₁ r₁ l₂ r₂) :
    (u - v).val = u.val - v.val := rfl

@[simp] theorem nsmul_val (n : ℕ) (u : AssocBicrossed l₁ r₁ l₂ r₂) :
    (n • u).val = n • u.val := rfl

@[simp] theorem zsmul_val (z : ℤ) (u : AssocBicrossed l₁ r₁ l₂ r₂) :
    (z • u).val = z • u.val := rfl

@[simp, grind =] theorem smul_val (c : R) (u : AssocBicrossed l₁ r₁ l₂ r₂) :
    (c • u).val = c • u.val := rfl

instance instAddCommGroup : AddCommGroup (AssocBicrossed l₁ r₁ l₂ r₂) where
  add_assoc u v w := by ext <;> simp [add_assoc]
  zero_add u := by ext <;> simp
  add_zero u := by ext <;> simp
  nsmul n u := n • u
  nsmul_zero u := by ext <;> simp
  nsmul_succ n u := by ext <;> simp [add_smul]
  zsmul z u := z • u
  zsmul_zero' u := by ext <;> simp
  zsmul_succ' n u := by ext <;> simp [add_smul]
  zsmul_neg' n u := by ext <;> simp [Nat.succ_eq_add_one, add_smul]
  neg_add_cancel u := by ext <;> simp
  add_comm u v := by ext <;> simp [add_comm]
  sub_eq_add_neg u v := by ext <;> simp [sub_eq_add_neg]

instance instModule : Module R (AssocBicrossed l₁ r₁ l₂ r₂) where
  one_smul u := by ext <;> simp
  mul_smul r s u := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r u v := by ext <;> simp
  add_smul r s u := by ext <;> simp [add_smul]
  zero_smul u := by ext <;> simp

variable (l₁ r₁ l₂ r₂) in
/-- Canonical `R`-linear equivalence `AssocBicrossed l₁ r₁ l₂ r₂ ≃ₗ[R] A₁ × A₂`. -/
def toProdEquiv : AssocBicrossed l₁ r₁ l₂ r₂ ≃ₗ[R] A₁ × A₂ where
  toFun := val
  invFun u := ⟨u⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem toProdEquiv_apply (u : AssocBicrossed l₁ r₁ l₂ r₂) :
    toProdEquiv l₁ r₁ l₂ r₂ u = u.val := rfl

@[simp, grind =] theorem toProdEquiv_symm_apply (u : A₁ × A₂) :
    ((toProdEquiv l₁ r₁ l₂ r₂).symm u).val = u := rfl

section RingStructure
variable [IsScalarTower R A₁ A₁] [SMulCommClass R A₁ A₁]
  [IsScalarTower R A₂ A₂] [SMulCommClass R A₂ A₂]

instance : Mul (AssocBicrossed l₁ r₁ l₂ r₂) :=
  ⟨fun u v ↦ ⟨bicrossedMul l₁ r₁ l₂ r₂ u.val v.val⟩⟩

@[simp, grind =] theorem mul_val (u v : AssocBicrossed l₁ r₁ l₂ r₂) :
    (u * v).val = bicrossedMul l₁ r₁ l₂ r₂ u.val v.val := rfl

instance instNonUnitalNonAssocRing :
    NonUnitalNonAssocRing (AssocBicrossed l₁ r₁ l₂ r₂) where
  left_distrib u v w := by ext <;> simp [map_add]
  right_distrib u v w := by ext <;> simp [map_add]
  zero_mul u := by ext <;> simp
  mul_zero u := by ext <;> simp

instance instIsScalarTower :
    IsScalarTower R (AssocBicrossed l₁ r₁ l₂ r₂) (AssocBicrossed l₁ r₁ l₂ r₂) where
  smul_assoc r u v := by ext <;> simp [map_smul]

instance instSMulCommClass :
    SMulCommClass R (AssocBicrossed l₁ r₁ l₂ r₂) (AssocBicrossed l₁ r₁ l₂ r₂) where
  smul_comm r u v := by ext <;> simp [map_smul]

/-- When `(l₁, r₁, l₂, r₂)` is a matched pair of associative algebras,
`AssocBicrossed l₁ r₁ l₂ r₂` is a Mathlib `NonUnitalRing` (and hence a non-unital
associative `R`-algebra). -/
@[instance_reducible]
def nonUnitalRing (h : IsAssocMatchedPair l₁ r₁ l₂ r₂) :
    NonUnitalRing (AssocBicrossed l₁ r₁ l₂ r₂) where
  mul_assoc u v w := by
    ext1
    exact (isAssocMatchedPair_iff_assoc.mp h) u.val v.val w.val

variable (l₁ r₁ l₂ r₂) in
/-- Canonical embedding of `A₁` as a non-unital `R`-subalgebra of
`AssocBicrossed l₁ r₁ l₂ r₂`. -/
def inl : A₁ →ₙₐ[R] AssocBicrossed l₁ r₁ l₂ r₂ where
  toFun x := ⟨(x, 0)⟩
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  map_mul' x y := by ext <;> simp

@[simp, grind =] theorem inl_apply (x : A₁) : inl l₁ r₁ l₂ r₂ x = ⟨(x, 0)⟩ := rfl

variable (l₁ r₁ l₂ r₂) in
/-- Canonical embedding of `A₂` as a non-unital `R`-subalgebra of
`AssocBicrossed l₁ r₁ l₂ r₂`. -/
def inr : A₂ →ₙₐ[R] AssocBicrossed l₁ r₁ l₂ r₂ where
  toFun a := ⟨(0, a)⟩
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  map_mul' a b := by ext <;> simp

@[simp, grind =] theorem inr_apply (a : A₂) : inr l₁ r₁ l₂ r₂ a = ⟨(0, a)⟩ := rfl

/-- Cross product `inl x * inr a` in `AssocBicrossed`. -/
theorem inl_mul_inr (x : A₁) (a : A₂) :
    inl l₁ r₁ l₂ r₂ x * inr l₁ r₁ l₂ r₂ a = ⟨(r₂ a x, l₁ x a)⟩ := by
  ext <;> simp

/-- Cross product `inr a * inl x` in `AssocBicrossed`. -/
theorem inr_mul_inl (a : A₂) (x : A₁) :
    inr l₁ r₁ l₂ r₂ a * inl l₁ r₁ l₂ r₂ x = ⟨(l₂ a x, r₁ x a)⟩ := by
  ext <;> simp

end RingStructure
end AssocBicrossed
end Bicrossed
end MatchedPair

/-! ### 3. Commutative Connes Cocycles -/

section ConnesCocycle

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]

/-- A *commutative Connes cocycle* on a non-unital associative `R`-algebra `A` is a symmetric
`R`-bilinear form `ω : A →ₗ[R] A →ₗ[R] R` satisfying
`ω (x * y) z + ω (y * z) x + ω (z * x) y = 0` for all `x, y, z : A`. -/
def IsCommConnesCocycle (ω : A →ₗ[R] A →ₗ[R] R) : Prop :=
  (∀ x y : A, ω x y = ω y x) ∧
  (∀ x y z : A, ω (x * y) z + ω (y * z) x + ω (z * x) y = 0)

/-- Definitional unfolding of `NonUnitalAlgebra.IsCommConnesCocycle`. -/
theorem isCommConnesCocycle_def (ω : A →ₗ[R] A →ₗ[R] R) :
    IsCommConnesCocycle ω =
      ((∀ x y : A, ω x y = ω y x) ∧
       (∀ x y z : A, ω (x * y) z + ω (y * z) x + ω (z * x) y = 0)) := rfl

/-- Characterization of `NonUnitalAlgebra.IsCommConnesCocycle`. -/
@[simp, grind =]
theorem isCommConnesCocycle_iff {ω : A →ₗ[R] A →ₗ[R] R} :
    IsCommConnesCocycle ω ↔
      (∀ x y : A, ω x y = ω y x) ∧
      (∀ x y z : A, ω (x * y) z + ω (y * z) x + ω (z * x) y = 0) := Iff.rfl

/-- Symmetry `ω x y = ω y x` of a commutative Connes cocycle. -/
theorem IsCommConnesCocycle.symm {ω : A →ₗ[R] A →ₗ[R] R}
    (h : IsCommConnesCocycle ω) (x y : A) :
    ω x y = ω y x := h.1 x y

/-- Cyclic cocycle identity `ω (x * y) z + ω (y * z) x + ω (z * x) y = 0`. -/
theorem IsCommConnesCocycle.cocycle {ω : A →ₗ[R] A →ₗ[R] R} (h : IsCommConnesCocycle ω)
    (x y z : A) : ω (x * y) z + ω (y * z) x + ω (z * x) y = 0 := h.2 x y z

/-- The zero bilinear form is a commutative Connes cocycle. -/
theorem isCommConnesCocycle_zero : IsCommConnesCocycle (0 : A →ₗ[R] A →ₗ[R] R) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩

/-- Closure of `NonUnitalAlgebra.IsCommConnesCocycle` under addition. -/
theorem IsCommConnesCocycle.add {ω₁ ω₂ : A →ₗ[R] A →ₗ[R] R}
    (h₁ : IsCommConnesCocycle ω₁) (h₂ : IsCommConnesCocycle ω₂) :
    IsCommConnesCocycle (ω₁ + ω₂) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [LinearMap.add_apply, h₁.symm x y, h₂.symm x y]
  · simp only [LinearMap.add_apply]
    have hsum : (ω₁ (x * y) z + ω₂ (x * y) z) + (ω₁ (y * z) x + ω₂ (y * z) x) +
        (ω₁ (z * x) y + ω₂ (z * x) y) =
        (ω₁ (x * y) z + ω₁ (y * z) x + ω₁ (z * x) y) +
        (ω₂ (x * y) z + ω₂ (y * z) x + ω₂ (z * x) y) := by abel
    rw [hsum, h₁.cocycle x y z, h₂.cocycle x y z, add_zero]

/-- Closure of `NonUnitalAlgebra.IsCommConnesCocycle` under negation. -/
theorem IsCommConnesCocycle.neg {ω : A →ₗ[R] A →ₗ[R] R} (h : IsCommConnesCocycle ω) :
    IsCommConnesCocycle (-ω) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [LinearMap.neg_apply, h.symm x y]
  · simp only [LinearMap.neg_apply, ← neg_add, h.cocycle x y z, neg_zero]

/-- Closure of `NonUnitalAlgebra.IsCommConnesCocycle` under `R`-scalar multiplication. -/
theorem IsCommConnesCocycle.smul {ω : A →ₗ[R] A →ₗ[R] R} (c : R)
    (h : IsCommConnesCocycle ω) :
    IsCommConnesCocycle (c • ω) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [LinearMap.smul_apply, h.symm x y]
  · simp only [LinearMap.smul_apply, ← smul_add, h.cocycle x y z, smul_zero]

private theorem IsCommConnesCocycle.four_sum_eq {ω : A →ₗ[R] A →ₗ[R] R}
    (h : IsCommConnesCocycle ω) (x y z w : A) :
    ω (z * w * x) y + ω (y * z * w) x = ω (w * x * y) z + ω (x * y * z) w := by
  have h1 := h.cocycle (z * w) x y
  have h2 := h.cocycle z w (x * y)
  rw [← mul_assoc y z w] at h1
  rw [← mul_assoc w x y, h.symm (z * w) (x * y)] at h2
  apply eq_of_sub_eq_zero
  have hdiff : ω (z * w * x) y + ω (y * z * w) x - (ω (w * x * y) z + ω (x * y * z) w) =
      (ω (z * w * x) y + ω (x * y) (z * w) + ω (y * z * w) x) -
      (ω (x * y) (z * w) + ω (w * x * y) z + ω (x * y * z) w) := by abel
  rw [hdiff, h1, h2, sub_zero]

/-- Four-fold cyclic symmetry of a commutative Connes cocycle up to `2 •`:
`2 • ω (z * w * x) y = 2 • ω (x * y * z) w`. -/
theorem IsCommConnesCocycle.two_nsmul_cocycle_four {ω : A →ₗ[R] A →ₗ[R] R}
    (h : IsCommConnesCocycle ω) (x y z w : A) :
    2 • ω (z * w * x) y = 2 • ω (x * y * z) w := by
  have h1 := h.four_sum_eq x y z w
  have h2 := h.four_sum_eq y z w x
  apply eq_of_sub_eq_zero
  have h1s : ω (z * w * x) y + ω (y * z * w) x - (ω (w * x * y) z + ω (x * y * z) w) = 0 :=
    sub_eq_zero.mpr h1
  have h2s : ω (w * x * y) z + ω (z * w * x) y - (ω (x * y * z) w + ω (y * z * w) x) = 0 :=
    sub_eq_zero.mpr h2
  have hsum : (ω (z * w * x) y + ω (y * z * w) x - (ω (w * x * y) z + ω (x * y * z) w)) +
      (ω (w * x * y) z + ω (z * w * x) y - (ω (x * y * z) w + ω (y * z * w) x)) = 0 := by
    rw [h1s, h2s, add_zero]
  rw [← hsum, two_nsmul, two_nsmul]
  abel

end ConnesCocycle

/-! ### 4. Associative O-Operators -/

section OOperator

variable {R A V : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- An *associative O-operator* associated to `(l, r)` on `V` is an `R`-linear map
`T : V →ₗ[R] A` satisfying `T u * T v = T (l (T u) v + r (T v) u)` for all `u, v : V`. -/
def IsAssocOOperator (l r : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) : Prop :=
  ∀ u v : V, T u * T v = T (l (T u) v + r (T v) u)

/-- Definitional unfolding of `NonUnitalAlgebra.IsAssocOOperator`. -/
theorem isAssocOOperator_def (l r : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) :
    IsAssocOOperator l r T = ∀ u v : V, T u * T v = T (l (T u) v + r (T v) u) := rfl

/-- Characterization of `NonUnitalAlgebra.IsAssocOOperator`. -/
@[simp, grind =]
theorem isAssocOOperator_iff {l r : A →ₗ[R] Module.End R V} {T : V →ₗ[R] A} :
    IsAssocOOperator l r T ↔ ∀ u v : V, T u * T v = T (l (T u) v + r (T v) u) := Iff.rfl

/-- Evaluation of the O-operator identity on two vectors. -/
theorem IsAssocOOperator.mul_apply {l r : A →ₗ[R] Module.End R V} {T : V →ₗ[R] A}
    (h : IsAssocOOperator l r T) (u v : V) :
    T u * T v = T (l (T u) v + r (T v) u) := h u v

/-- The zero linear map is an associative O-operator for any `(l, r)`. -/
theorem isAssocOOperator_zero (l r : A →ₗ[R] Module.End R V) :
    IsAssocOOperator l r (0 : V →ₗ[R] A) := fun _ _ ↦ by simp

/-- The `R`-bilinear multiplication `u ↦ v ↦ l (T u) v + r (T v) u` on `V` induced by
`l, r : A →ₗ[R] Module.End R V` and `T : V →ₗ[R] A`. -/
def oOperatorMul (l r : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) :
    V →ₗ[R] V →ₗ[R] V where
  toFun u :=
    { toFun := fun v ↦ l (T u) v + r (T v) u
      map_add' := fun v₁ v₂ ↦ by
        simp only [map_add, LinearMap.add_apply]; abel
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, map_smul, LinearMap.smul_apply, smul_add] }
  map_add' u₁ u₂ := by
    apply LinearMap.ext; intro v
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add]
    abel
  map_smul' c u := by
    apply LinearMap.ext; intro v
    simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      map_smul, smul_add]

/-- Evaluation of `NonUnitalAlgebra.oOperatorMul`. -/
@[simp, grind =]
theorem oOperatorMul_apply (l r : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) (u v : V) :
    oOperatorMul l r T u v = l (T u) v + r (T v) u := rfl

/-- An associative O-operator `T` intertwines `oOperatorMul l r T` with multiplication in `A`. -/
theorem IsAssocOOperator.map_oOperatorMul {l r : A →ₗ[R] Module.End R V} {T : V →ₗ[R] A}
    (hT : IsAssocOOperator l r T) (u v : V) :
    T (oOperatorMul l r T u v) = T u * T v :=
  (hT u v).symm

/-- When `(l, r)` is an associative bimodule and `T` is an associative O-operator, the induced
product `oOperatorMul l r T` is associative on `V`. -/
theorem IsAssocBimodule.oOperatorMul_assoc {l r : A →ₗ[R] Module.End R V} {T : V →ₗ[R] A}
    (hB : IsAssocBimodule l r) (hT : IsAssocOOperator l r T) (u v w : V) :
    oOperatorMul l r T (oOperatorMul l r T u v) w =
      oOperatorMul l r T u (oOperatorMul l r T v w) := by
  rw [oOperatorMul_apply, oOperatorMul_apply, ← hT u v,
    oOperatorMul_apply, oOperatorMul_apply, ← hT v w]
  simp only [map_add, hB.left_mul_apply, hB.right_mul_apply, hB.left_right_apply]
  abel

end OOperator

/-! ### 5. Characteristic-Free `[Nontrivial R]` Positive and Negative Witnesses -/

section Witnesses

variable (R : Type*) [CommRing R] [Nontrivial R]

private def swapEnd : Module.End R (R × R) where
  toFun p := (p.2, p.1)
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl

/-- Positive witness: over `[Nontrivial R]`, `(regLeftMul R R, regRightMul R R)` is a nonzero
associative bimodule. -/
theorem exists_nonzero_isAssocBimodule :
    ∃ l r : R →ₗ[R] Module.End R R, l ≠ 0 ∧ r ≠ 0 ∧ IsAssocBimodule l r := by
  refine ⟨regLeftMul R R, regRightMul R R, fun h ↦ ?_, fun h ↦ ?_,
    isAssocBimodule_regLeftMul_regRightMul R R⟩
  · have h1 : regLeftMul R R 1 1 = 0 := by rw [h]; rfl
    simp at h1
  · have h1 : regRightMul R R 1 1 = 0 := by rw [h]; rfl
    simp at h1

/-- Negative witness: over `[Nontrivial R]`, the swap representation `r ↦ r • swapEnd` fails
`IsAssocBimodule`. -/
theorem exists_not_isAssocBimodule :
    ∃ l r : R →ₗ[R] Module.End R (R × R), ¬ IsAssocBimodule l r := by
  let l : R →ₗ[R] Module.End R (R × R) := (LinearMap.id : R →ₗ[R] R).smulRight (swapEnd R)
  refine ⟨l, 0, fun h ↦ ?_⟩
  have h1 := congrArg Prod.fst (h.left_mul_apply 1 1 (1, 0))
  simp [l, swapEnd] at h1

/-- Positive witness: over `[Nontrivial R]`, `(regLeftMul R R, regRightMul R R, 0, 0)` is a
nonzero associative matched pair. -/
theorem exists_nonzero_isAssocMatchedPair :
    ∃ (l₁ r₁ : R →ₗ[R] Module.End R R) (l₂ r₂ : R →ₗ[R] Module.End R R),
      l₁ ≠ 0 ∧ r₁ ≠ 0 ∧ IsAssocMatchedPair l₁ r₁ l₂ r₂ := by
  refine ⟨regLeftMul R R, regRightMul R R, 0, 0, fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · have h1 : regLeftMul R R 1 1 = 0 := by rw [h]; rfl
    simp at h1
  · have h1 : regRightMul R R 1 1 = 0 := by rw [h]; rfl
    simp at h1
  · refine ⟨isAssocBimodule_regLeftMul_regRightMul R R, isAssocBimodule_zero,
      fun x a b ↦ by simp [mul_assoc], fun x a b ↦ by simp [mul_assoc],
      fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
      fun x a b ↦ by simp [mul_assoc], fun _ _ _ ↦ by simp⟩

/-- Negative witness: over `[Nontrivial R]`, `(regLeftMul, regRightMul, regLeftMul, regRightMul)`
on `(R, R)` fails `IsAssocMatchedPair`. -/
theorem exists_not_isAssocMatchedPair :
    ∃ (l₁ r₁ : R →ₗ[R] Module.End R R) (l₂ r₂ : R →ₗ[R] Module.End R R),
      ¬ IsAssocMatchedPair l₁ r₁ l₂ r₂ := by
  refine ⟨regLeftMul R R, regRightMul R R, regLeftMul R R, regRightMul R R, fun h ↦ ?_⟩
  have ham1 := h.am1 1 1 1
  simp only [regLeftMul_apply, regRightMul_apply, mul_one] at ham1
  simp at ham1

open Polynomial in
/-- Positive witness: on the non-unital `R`-subalgebra `{p : R[X] | p.coeff 0 = 0}`, the bilinear
form `(p, q) ↦ p.1.coeff 1 * q.1.coeff 1` is a nonzero commutative Connes cocycle over
`[Nontrivial R]`. -/
theorem exists_nonzero_isCommConnesCocycle :
    ∃ (S : _root_.NonUnitalSubalgebra R R[X]) (ω : S →ₗ[R] S →ₗ[R] R),
      ω ≠ 0 ∧ IsCommConnesCocycle ω := by
  let S : _root_.NonUnitalSubalgebra R R[X] :=
    { carrier := {p : R[X] | p.coeff 0 = 0}
      zero_mem' := by simp
      add_mem' := fun hp hq ↦ by simp [Set.mem_ofPred_eq] at hp hq ⊢; simp [hp, hq]
      mul_mem' := fun hp hq ↦ by
        simp [Set.mem_ofPred_eq] at hp hq ⊢
        simp [hp]
      smul_mem' := fun c p hp ↦ by simp [Set.mem_ofPred_eq] at hp ⊢; simp [hp] }
  let ω : S →ₗ[R] S →ₗ[R] R :=
    { toFun := fun p ↦
        { toFun := fun q ↦ p.1.coeff 1 * q.1.coeff 1
          map_add' := fun q₁ q₂ ↦ by simp [mul_add]
          map_smul' := fun c q ↦ by simp [mul_left_comm] }
      map_add' := fun p₁ p₂ ↦ by ext q; simp [add_mul]
      map_smul' := fun c p ↦ by ext q; simp [mul_assoc] }
  refine ⟨S, ω, fun h ↦ ?_, fun p q ↦ mul_comm _ _, fun p q r ↦ ?_⟩
  · have hx : (X : R[X]) ∈ S := coeff_X_zero
    have h1 : ω ⟨X, hx⟩ ⟨X, hx⟩ = 0 := by rw [h]; rfl
    simp [ω] at h1
  · have hmul : ∀ u v : S, (u.1 * v.1).coeff 1 = 0 := fun u v ↦ by
      have hu : u.1.coeff 0 = 0 := u.2
      have hv : v.1.coeff 0 = 0 := v.2
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun ⟨i, j⟩ hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [hu]
      · have hj : j = 0 := by omega
        rw [hj, hv, mul_zero]
    simp [ω, hmul]

/-- Negative witness: over `[Nontrivial R]`, the symmetric bilinear form
`((x₁, x₂), (y₁, y₂)) ↦ x₁ * y₂ + x₂ * y₁` on `R × R` fails
`IsCommConnesCocycle`. -/
theorem exists_not_isCommConnesCocycle :
    ∃ ω : (R × R) →ₗ[R] (R × R) →ₗ[R] R, ¬ IsCommConnesCocycle ω := by
  let ω : (R × R) →ₗ[R] (R × R) →ₗ[R] R :=
    { toFun := fun x ↦
        { toFun := fun y ↦ x.1 * y.2 + x.2 * y.1
          map_add' := fun y₁ y₂ ↦ by simp; ring
          map_smul' := fun c y ↦ by simp; ring }
      map_add' := fun x₁ x₂ ↦ by ext y; simp; ring
      map_smul' := fun c x ↦ by ext y; simp; ring }
  refine ⟨ω, fun h ↦ ?_⟩
  have hc := h.cocycle (1, 0) (1, 0) (0, 1)
  simp [ω] at hc

/-- Positive witness: over `[Nontrivial R]`, `LinearMap.id : R →ₗ[R] R` is a nonzero associative
O-operator for `(regLeftMul R R, 0)`. -/
theorem exists_nonzero_isAssocOOperator :
    ∃ T : R →ₗ[R] R, T ≠ 0 ∧ IsAssocOOperator (regLeftMul R R) 0 T := by
  refine ⟨LinearMap.id, fun h ↦ ?_, fun u v ↦ by simp⟩
  have h1 : (LinearMap.id : R →ₗ[R] R) 1 = 0 := by rw [h]; rfl
  simp at h1

/-- Negative witness: over `[Nontrivial R]`, `LinearMap.id : R →ₗ[R] R` fails
`IsAssocOOperator (regLeftMul R R) (regRightMul R R)`. -/
theorem exists_not_isAssocOOperator :
    ∃ T : R →ₗ[R] R, ¬ IsAssocOOperator (regLeftMul R R) (regRightMul R R) T := by
  refine ⟨LinearMap.id, fun h ↦ ?_⟩
  have h1 := h 1 1
  simp only [LinearMap.id_apply, regLeftMul_apply, regRightMul_apply, mul_one] at h1
  simp at h1

end Witnesses

end NonUnitalAlgebra
