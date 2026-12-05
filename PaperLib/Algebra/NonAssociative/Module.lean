module

public import PaperLib.Algebra.NonAssociative.Alternative

/-!
# Left Modules over Unital Nonassociative and Alternative Rings

Characteristic-free foundations for left modules over unital nonassociative rings
(`NonAssocModule.IsNonAssocModule`) and left alternative rings (`NonAssocModule.IsLeftAltModule`),
the left module associator `NonAssocModule.modAssociator`, the associative and
conjugate-associative nuclei `NonAssocModule.assocSubmodule` and
`NonAssocModule.conjAssocSubmodule` with their generated submodules `NonAssocModule.assocSpan` and
`NonAssocModule.conjAssocSpan`, and the conjugate-twisted left module
`NonAssocModule.ConjModule` under standard Lean axioms.

## Main declarations

* `NonAssocModule.IsNonAssocModule`, `NonAssocModule.isNonAssocModule_iff`: unital bi-additive
  left scalar action by a `NonAssocRing`.
* `NonAssocModule.IsLeftAltModule`, `NonAssocModule.isLeftAltModule_iff`: left alternative modules
  satisfying `(a * a) • m = a • (a • m)`, with equivalence
  `NonAssocModule.isLeftAltModule_iff_modAssociator_swap` to skew-symmetry of
  `NonAssocModule.modAssociator` in the absence of `2`-torsion.
* `NonAssocModule.modAssociator`, `NonAssocModule.modAssociator_cocycle`: left module associator
  `[a, b, m] = (a * b) • m - a • (b • m)` and its Teichmüller cocycle identity.
* `NonAssocModule.leftMulEnd`, `NonAssocModule.leftMul`: left multiplication as an `R`-linear
  endomorphism and as an `R`-linear map `A →ₗ[R] Module.End R M`.
* `NonAssocModule.assocSubmodule`, `NonAssocModule.conjAssocSubmodule`,
  `NonAssocModule.assocSpan`, `NonAssocModule.conjAssocSpan`: associative and
  conjugate-associative nuclei and their `A`-generated submodules.
* `NonAssocModule.ConjModule`, `NonAssocModule.ConjModule.valEquiv`,
  `NonAssocModule.ConjModule.assocSubmoduleEquiv`,
  `NonAssocModule.ConjModule.conjAssocSubmoduleEquiv`: conjugate-twisted left module `M⁻` with
  action `a • ⟨m⟩ = ⟨star a • m⟩` and exact duality swapping `NonAssocModule.assocSubmodule` and
  `NonAssocModule.conjAssocSubmodule`.
-/

@[expose] public section

namespace NonAssocModule

/-! ### 1. Nonassociative and left alternative modules -/

section NonAssocModuleClass

/-- A left module over a unital nonassociative ring `A`: scalar multiplication is bi-additive and
unital (`(1 : A) • m = m`), without requiring `(a * b) • m = a • (b • m)`. -/
class IsNonAssocModule (A M : Type*) [NonAssocRing A] [AddCommGroup M] [SMul A M] : Prop where
  /-- Ring addition distributes over left scalar action. -/
  add_smul : ∀ (a b : A) (m : M), (a + b) • m = a • m + b • m
  /-- Left scalar action distributes over module addition. -/
  smul_add : ∀ (a : A) (m n : M), a • (m + n) = a • m + a • n
  /-- The multiplicative identity of `A` acts as the identity on `M`. -/
  one_smul : ∀ m : M, (1 : A) • m = m

/-- Characterization of `IsNonAssocModule` in terms of its three defining axioms. -/
theorem isNonAssocModule_iff (A M : Type*) [NonAssocRing A] [AddCommGroup M] [SMul A M] :
    IsNonAssocModule A M ↔ (∀ (a b : A) (m : M), (a + b) • m = a • m + b • m) ∧
      (∀ (a : A) (m n : M), a • (m + n) = a • m + a • n) ∧ (∀ m : M, (1 : A) • m = m) :=
  ⟨fun h ↦ ⟨h.add_smul, h.smul_add, h.one_smul⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A left module `M` over a unital nonassociative ring `A` is *left alternative* if
`(a * a) • m = a • (a • m)` for all `a : A` and `m : M`. -/
class IsLeftAltModule (A M : Type*) [NonAssocRing A] [AddCommGroup M] [SMul A M] : Prop
    extends IsNonAssocModule A M where
  /-- Left scalar action by a square `a * a` agrees with iterated left action by `a`. -/
  smul_self_smul : ∀ (a : A) (m : M), (a * a) • m = a • (a • m)

/-- Characterization of `IsLeftAltModule` over an existing `IsNonAssocModule`. -/
theorem isLeftAltModule_iff (A M : Type*) [NonAssocRing A] [AddCommGroup M] [SMul A M]
    [IsNonAssocModule A M] :
    IsLeftAltModule A M ↔ ∀ (a : A) (m : M), (a * a) • m = a • (a • m) :=
  ⟨fun h ↦ h.smul_self_smul, fun h ↦ ⟨h⟩⟩

namespace IsNonAssocModule

variable {A M : Type*} [NonAssocRing A] [AddCommGroup M] [SMul A M] [IsNonAssocModule A M]

/-- Left scalar multiplication by `0` vanishes. -/
theorem zero_smul (m : M) : (0 : A) • m = 0 :=
  add_left_cancel (a := (0 : A) • m) (by rw [← IsNonAssocModule.add_smul, add_zero, add_zero])

/-- Left scalar multiplication fixes `0`. -/
theorem smul_zero (a : A) : a • (0 : M) = 0 :=
  add_left_cancel (a := a • (0 : M)) (by rw [← IsNonAssocModule.smul_add, add_zero, add_zero])

/-- Negating the scalar negates the left scalar product. -/
theorem neg_smul (a : A) (m : M) : (-a) • m = -(a • m) :=
  eq_neg_of_add_eq_zero_left <| by rw [← IsNonAssocModule.add_smul, neg_add_cancel, zero_smul]

/-- Negating the vector negates the left scalar product. -/
theorem smul_neg (a : A) (m : M) : a • (-m) = -(a • m) :=
  eq_neg_of_add_eq_zero_left <| by rw [← IsNonAssocModule.smul_add, neg_add_cancel, smul_zero]

/-- Subtraction in the ring distributes over scalar action. -/
theorem sub_smul (a b : A) (m : M) : (a - b) • m = a • m - b • m := by
  rw [sub_eq_add_neg, IsNonAssocModule.add_smul, neg_smul, sub_eq_add_neg]

/-- Scalar action distributes over module subtraction. -/
theorem smul_sub (a : A) (m n : M) : a • (m - n) = a • m - a • n := by
  rw [sub_eq_add_neg, IsNonAssocModule.smul_add, smul_neg, sub_eq_add_neg]

/-- Finite sums in the ring distribute over left scalar action. -/
theorem sum_smul {ι : Type*} (s : Finset ι) (f : ι → A) (m : M) :
    (∑ i ∈ s, f i) • m = ∑ i ∈ s, f i • m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_smul]
  | insert a s ha ih => simp [Finset.sum_insert ha, IsNonAssocModule.add_smul, ih]

/-- Left scalar action distributes over finite sums in the module. -/
theorem smul_sum {ι : Type*} (a : A) (s : Finset ι) (f : ι → M) :
    a • (∑ i ∈ s, f i) = ∑ i ∈ s, a • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [smul_zero]
  | insert i s hi ih => simp [Finset.sum_insert hi, IsNonAssocModule.smul_add, ih]

end IsNonAssocModule

scoped[NonAssocModule] attribute [simp] IsNonAssocModule.zero_smul
  IsNonAssocModule.smul_zero IsNonAssocModule.neg_smul IsNonAssocModule.smul_neg

open scoped NonAssocModule

/-- Left module associator `[a, b, m] = (a * b) • m - a • (b • m)`. -/
def modAssociator {A M : Type*} [Mul A] [SMul A M] [Sub M] (a b : A) (m : M) : M :=
  (a * b) • m - a • (b • m)

/-- Definitional unfolding of `modAssociator`. -/
theorem modAssociator_def {A M : Type*} [Mul A] [SMul A M] [Sub M] (a b : A) (m : M) :
    modAssociator a b m = (a * b) • m - a • (b • m) := rfl

/-- Evaluation formula for `modAssociator`. -/
theorem modAssociator_apply {A M : Type*} [Mul A] [SMul A M] [Sub M]
    (a b : A) (m : M) : modAssociator a b m = (a * b) • m - a • (b • m) := rfl

section ModAssociatorBasic

variable {A M : Type*} [NonAssocRing A] [AddCommGroup M] [SMul A M] [IsNonAssocModule A M]

/-- Left additivity of `modAssociator` in its first ring argument. -/
theorem modAssociator_add_left (a₁ a₂ b : A) (m : M) :
    modAssociator (a₁ + a₂) b m = modAssociator a₁ b m + modAssociator a₂ b m := by
  simp only [modAssociator_apply, add_mul, IsNonAssocModule.add_smul]; abel

/-- Middle additivity of `modAssociator` in its second ring argument. -/
theorem modAssociator_add_middle (a b₁ b₂ : A) (m : M) :
    modAssociator a (b₁ + b₂) m = modAssociator a b₁ m + modAssociator a b₂ m := by
  simp only [modAssociator_apply, mul_add, IsNonAssocModule.add_smul, IsNonAssocModule.smul_add]
  abel

/-- Right additivity of `modAssociator` in its module argument. -/
theorem modAssociator_add_right (a b : A) (m₁ m₂ : M) :
    modAssociator a b (m₁ + m₂) = modAssociator a b m₁ + modAssociator a b m₂ := by
  simp only [modAssociator_apply, IsNonAssocModule.smul_add]; abel

@[simp] theorem modAssociator_zero_left (b : A) (m : M) : modAssociator (0 : A) b m = 0 := by
  simp [modAssociator_apply]

@[simp] theorem modAssociator_zero_middle (a : A) (m : M) : modAssociator a (0 : A) m = 0 := by
  simp [modAssociator_apply]

@[simp] theorem modAssociator_zero_right (a b : A) : modAssociator a b (0 : M) = 0 := by
  simp [modAssociator_apply]

@[simp] theorem modAssociator_one_left (b : A) (m : M) : modAssociator (1 : A) b m = 0 := by
  simp [modAssociator_apply, IsNonAssocModule.one_smul]

@[simp] theorem modAssociator_one_middle (a : A) (m : M) : modAssociator a (1 : A) m = 0 := by
  simp [modAssociator_apply, IsNonAssocModule.one_smul]

/-- Left negation property of `modAssociator`. -/
theorem modAssociator_neg_left (a b : A) (m : M) :
    modAssociator (-a) b m = -modAssociator a b m := by
  simp only [modAssociator_apply, neg_mul, IsNonAssocModule.neg_smul]; abel

/-- Middle negation property of `modAssociator`. -/
theorem modAssociator_neg_middle (a b : A) (m : M) :
    modAssociator a (-b) m = -modAssociator a b m := by
  simp only [modAssociator_apply, mul_neg, IsNonAssocModule.neg_smul,
    IsNonAssocModule.smul_neg]; abel

/-- Right negation property of `modAssociator`. -/
theorem modAssociator_neg_right (a b : A) (m : M) :
    modAssociator a b (-m) = -modAssociator a b m := by
  simp only [modAssociator_apply, IsNonAssocModule.smul_neg]; abel

/-- Left-module Teichmüller cocycle identity:
`[a, b, c] • m + a • [b, c, m] = [a * b, c, m] - [a, b * c, m] + [a, b, c • m]`. -/
theorem modAssociator_cocycle (a b c : A) (m : M) :
    associator a b c • m + a • modAssociator b c m =
      modAssociator (a * b) c m - modAssociator a (b * c) m + modAssociator a b (c • m) := by
  simp only [associator_apply, modAssociator_apply, IsNonAssocModule.sub_smul,
    IsNonAssocModule.smul_sub]; abel

/-- Over a module without `2`-torsion, left alternativity is equivalent to skew-symmetry of
`modAssociator` in its ring arguments. -/
theorem isLeftAltModule_iff_modAssociator_swap (h2 : ∀ x : M, x + x = 0 → x = 0) :
    IsLeftAltModule A M ↔ ∀ (a b : A) (m : M), modAssociator b a m = -modAssociator a b m := by
  refine ⟨fun h a b m ↦ ?_, fun h ↦ ⟨fun a m ↦ ?_⟩⟩
  · have hself (x : A) : modAssociator x x m = 0 := sub_eq_zero.2 (h.smul_self_smul x m)
    have hsum := hself (a + b)
    rw [modAssociator_add_left, modAssociator_add_middle, modAssociator_add_middle,
      hself a, hself b, zero_add, add_zero] at hsum
    exact eq_neg_of_add_eq_zero_right hsum
  · exact sub_eq_zero.1 <| h2 _ (by
      calc modAssociator a a m + modAssociator a a m
          = modAssociator a a m + -modAssociator a a m := by nth_rw 2 [h a a m]
        _ = 0 := add_neg_cancel _)

end ModAssociatorBasic

section ModAssociatorAlt

variable {A M : Type*} [NonAssocRing A] [AddCommGroup M] [SMul A M] [IsLeftAltModule A M]

@[simp] theorem modAssociator_self (a : A) (m : M) : modAssociator a a m = 0 :=
  sub_eq_zero.2 (IsLeftAltModule.smul_self_smul a m)

/-- Skew-symmetry of `modAssociator` in its ring arguments on a left alternative module. -/
theorem modAssociator_swap (a b : A) (m : M) : modAssociator b a m = -modAssociator a b m := by
  have h := modAssociator_self (a + b) m
  rw [modAssociator_add_left, modAssociator_add_middle, modAssociator_add_middle,
    modAssociator_self, modAssociator_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- If two ring elements anticommute, their left scalar actions on a left alternative module
anticommute. -/
theorem smul_smul_comm_neg_of_mul_eq_neg {a b : A} (hab : a * b = -(b * a)) (m : M) :
    a • (b • m) = -(b • (a • m)) := by
  have h := modAssociator_swap a b m
  rw [modAssociator_apply, modAssociator_apply, hab, IsNonAssocModule.neg_smul] at h
  have h1 : (b * a) • m + -(b • (a • m)) = (b * a) • m + a • (b • m) := by
    rw [← sub_eq_add_neg, h]; abel
  exact (add_left_cancel h1).symm

/-- If `a * a = -1`, left scalar action by `a` on a left alternative module squares to `-id`. -/
theorem smul_smul_eq_neg_of_mul_self_eq_neg_one {a : A} (ha : a * a = -1) (m : M) :
    a • (a • m) = -m := by
  rw [← IsLeftAltModule.smul_self_smul, ha, IsNonAssocModule.neg_smul, IsNonAssocModule.one_smul]

end ModAssociatorAlt

section RegularAndProdInstances

/-- Any `NonAssocRing` is a nonassociative left module over itself via multiplication. -/
instance instIsNonAssocModuleSelf (A : Type*) [NonAssocRing A] : IsNonAssocModule A A where
  add_smul := add_mul
  smul_add := mul_add
  one_smul := one_mul

/-- Any left alternative ring is a left alternative module over itself. -/
instance instIsLeftAltModuleSelf (A : Type*) [NonAssocRing A] [IsLeftAlternative A] :
    IsLeftAltModule A A where
  smul_self_smul := IsLeftAlternative.left_alt

/-- Componentwise `IsNonAssocModule` structure on a Cartesian product of modules. -/
instance instIsNonAssocModuleProd {A M₁ M₂ : Type*} [NonAssocRing A] [AddCommGroup M₁]
    [AddCommGroup M₂] [SMul A M₁] [SMul A M₂] [IsNonAssocModule A M₁] [IsNonAssocModule A M₂] :
    IsNonAssocModule A (M₁ × M₂) where
  add_smul _ _ _ := Prod.ext (IsNonAssocModule.add_smul _ _ _) (IsNonAssocModule.add_smul _ _ _)
  smul_add _ _ _ := Prod.ext (IsNonAssocModule.smul_add _ _ _) (IsNonAssocModule.smul_add _ _ _)
  one_smul _ := Prod.ext (IsNonAssocModule.one_smul _) (IsNonAssocModule.one_smul _)

/-- Componentwise `IsLeftAltModule` structure on a Cartesian product of left alternative modules. -/
instance instIsLeftAltModuleProd {A M₁ M₂ : Type*} [NonAssocRing A] [AddCommGroup M₁]
    [AddCommGroup M₂] [SMul A M₁] [SMul A M₂] [IsLeftAltModule A M₁] [IsLeftAltModule A M₂] :
    IsLeftAltModule A (M₁ × M₂) where
  smul_self_smul _ _ := Prod.ext (IsLeftAltModule.smul_self_smul _ _)
    (IsLeftAltModule.smul_self_smul _ _)

end RegularAndProdInstances

end NonAssocModuleClass

/-! ### 2. Submodules, associative nuclei, and conjugate-twisted modules -/

section LinearAction

variable (R A M : Type*) [Semiring R] [NonAssocRing A] [AddCommGroup M] [Module R M]
  [SMul A M] [IsNonAssocModule A M] [SMulCommClass R A M]

/-- Left multiplication by `a : A` as an `R`-linear endomorphism of `M`. -/
def leftMulEnd (a : A) : Module.End R M where
  toFun m := a • m
  map_add' := IsNonAssocModule.smul_add a
  map_smul' r m := (smul_comm r a m).symm

/-- Definitional unfolding of `leftMulEnd`. -/
theorem leftMulEnd_def (a : A) : (leftMulEnd R A M a : M → M) = fun m ↦ a • m := rfl

@[simp, grind =] theorem leftMulEnd_apply (a : A) (m : M) : leftMulEnd R A M a m = a • m := rfl

@[simp] theorem leftMulEnd_zero : leftMulEnd R A M 0 = 0 := by
  ext m; simp

@[simp] theorem leftMulEnd_one : leftMulEnd R A M 1 = 1 := by
  ext m; exact IsNonAssocModule.one_smul m

/-- Additivity of `leftMulEnd` in the ring argument. -/
theorem leftMulEnd_add (a b : A) :
    leftMulEnd R A M (a + b) = leftMulEnd R A M a + leftMulEnd R A M b := by
  ext m; exact IsNonAssocModule.add_smul a b m

@[simp] theorem leftMulEnd_neg (a : A) : leftMulEnd R A M (-a) = -leftMulEnd R A M a := by
  ext m; simp

end LinearAction

section LinearMapAction

variable (R A M : Type*) [CommSemiring R] [NonAssocRing A] [AddCommGroup M] [Module R M]
  [SMul A M] [IsNonAssocModule A M] [SMulCommClass R A M] [Module R A] [IsScalarTower R A M]

/-- The `R`-linear map `L : A →ₗ[R] Module.End R M` sending `a` to left scalar action by `a`. -/
def leftMul : A →ₗ[R] Module.End R M where
  toFun := leftMulEnd R A M
  map_add' := leftMulEnd_add R A M
  map_smul' r a := by ext m; exact smul_assoc r a m

/-- Definitional unfolding of `leftMul`. -/
theorem leftMul_def (a : A) : leftMul R A M a = leftMulEnd R A M a := rfl

@[simp, grind =] theorem leftMul_apply (a : A) (m : M) : leftMul R A M a m = a • m := rfl

end LinearMapAction

section AssocSubmodules

variable (R A M : Type*) [Semiring R] [NonAssocRing A] [AddCommGroup M] [Module R M]
  [SMul A M] [IsNonAssocModule A M] [SMulCommClass R A M]

/-- Associative nucleus $\mathscr{A}(M) = \{m \in M \mid \forall p, q \in A,\;
(p q) \cdot m = p \cdot (q \cdot m)\}$ as an `R`-submodule of `M`. -/
def assocSubmodule : Submodule R M where
  carrier := {m : M | ∀ p q : A, (p * q) • m = p • (q • m)}
  zero_mem' p q := by simp
  add_mem' {x y} hx hy p q := by simp only [IsNonAssocModule.smul_add, hx p q, hy p q]
  smul_mem' r x hx p q := by
    change (p * q) • (r • x) = p • (q • (r • x))
    rw [← smul_comm r q x, ← smul_comm r p (q • x), ← smul_comm r (p * q) x, hx p q]

/-- Conjugate-associative nucleus $\mathscr{A}^-(M) = \{m \in M \mid \forall p, q \in A,\;
(p q) \cdot m = q \cdot (p \cdot m)\}$ as an `R`-submodule of `M`. -/
def conjAssocSubmodule : Submodule R M where
  carrier := {m : M | ∀ p q : A, (p * q) • m = q • (p • m)}
  zero_mem' p q := by simp
  add_mem' {x y} hx hy p q := by simp only [IsNonAssocModule.smul_add, hx p q, hy p q]
  smul_mem' r x hx p q := by
    change (p * q) • (r • x) = q • (p • (r • x))
    rw [← smul_comm r p x, ← smul_comm r q (p • x), ← smul_comm r (p * q) x, hx p q]

/-- Submodule $A \mathscr{A}(M)$ spanned over `R` by products `a • m` with `m ∈ assocSubmodule`. -/
def assocSpan : Submodule R M :=
  Submodule.span R {z : M | ∃ a : A, ∃ m ∈ assocSubmodule R A M, z = a • m}

/-- Submodule $A \mathscr{A}^-(M)$ spanned over `R` by products `a • m` with
`m ∈ conjAssocSubmodule`. -/
def conjAssocSpan : Submodule R M :=
  Submodule.span R {z : M | ∃ a : A, ∃ m ∈ conjAssocSubmodule R A M, z = a • m}

/-- Carrier description of `assocSubmodule`. -/
theorem assocSubmodule_def :
    (assocSubmodule R A M : Set M) = {m : M | ∀ p q : A, (p * q) • m = p • (q • m)} := rfl

/-- Carrier description of `conjAssocSubmodule`. -/
theorem conjAssocSubmodule_def :
    (conjAssocSubmodule R A M : Set M) = {m : M | ∀ p q : A, (p * q) • m = q • (p • m)} := rfl

/-- Definitional unfolding of `assocSpan`. -/
theorem assocSpan_def : assocSpan R A M =
    Submodule.span R {z : M | ∃ a : A, ∃ m ∈ assocSubmodule R A M, z = a • m} := rfl

/-- Definitional unfolding of `conjAssocSpan`. -/
theorem conjAssocSpan_def : conjAssocSpan R A M =
    Submodule.span R {z : M | ∃ a : A, ∃ m ∈ conjAssocSubmodule R A M, z = a • m} := rfl

variable {R A M}

/-- Membership characterization for `assocSubmodule`. -/
@[grind =] theorem mem_assocSubmodule_iff {m : M} :
    m ∈ assocSubmodule R A M ↔ ∀ p q : A, (p * q) • m = p • (q • m) := Iff.rfl

/-- Elements of `assocSubmodule` are precisely elements annihilated by `modAssociator`. -/
theorem mem_assocSubmodule_iff_modAssociator {m : M} :
    m ∈ assocSubmodule R A M ↔ ∀ p q : A, modAssociator p q m = 0 := by
  simp [mem_assocSubmodule_iff, modAssociator_apply, sub_eq_zero]

/-- Membership characterization for `conjAssocSubmodule`. -/
@[grind =] theorem mem_conjAssocSubmodule_iff {m : M} :
    m ∈ conjAssocSubmodule R A M ↔ ∀ p q : A, (p * q) • m = q • (p • m) := Iff.rfl

/-- Products `a • m` with `m ∈ assocSubmodule` lie in `assocSpan`. -/
theorem smul_mem_assocSpan_of_mem (a : A) {m : M} (hm : m ∈ assocSubmodule R A M) :
    a • m ∈ assocSpan R A M := Submodule.subset_span ⟨a, m, hm, rfl⟩

/-- The associative nucleus `assocSubmodule` is contained in its `A`-span `assocSpan`. -/
theorem assocSubmodule_le_assocSpan : assocSubmodule R A M ≤ assocSpan R A M := by
  intro m hm; rw [← IsNonAssocModule.one_smul (A := A) m]; exact smul_mem_assocSpan_of_mem 1 hm

/-- `assocSpan` is stable under left scalar multiplication by elements of `A`. -/
theorem smul_mem_assocSpan (p : A) {z : M} (hz : z ∈ assocSpan R A M) :
    p • z ∈ assocSpan R A M := by
  induction hz using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨a, m, hm, rfl⟩
    rw [← (mem_assocSubmodule_iff.mp hm) p a]
    exact smul_mem_assocSpan_of_mem (p * a) hm
  | zero => rw [IsNonAssocModule.smul_zero]; exact zero_mem _
  | add _ _ _ _ hx hy => rw [IsNonAssocModule.smul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [← smul_comm r p x]; exact Submodule.smul_mem _ r hx

/-- Products `a • m` with `m ∈ conjAssocSubmodule` lie in `conjAssocSpan`. -/
theorem smul_mem_conjAssocSpan_of_mem (a : A) {m : M} (hm : m ∈ conjAssocSubmodule R A M) :
    a • m ∈ conjAssocSpan R A M := Submodule.subset_span ⟨a, m, hm, rfl⟩

/-- The conjugate-associative nucleus `conjAssocSubmodule` is contained in `conjAssocSpan`. -/
theorem conjAssocSubmodule_le_conjAssocSpan : conjAssocSubmodule R A M ≤ conjAssocSpan R A M := by
  intro m hm; rw [← IsNonAssocModule.one_smul (A := A) m]
  exact smul_mem_conjAssocSpan_of_mem 1 hm

/-- `conjAssocSpan` is stable under left scalar multiplication by elements of `A`. -/
theorem smul_mem_conjAssocSpan (p : A) {z : M} (hz : z ∈ conjAssocSpan R A M) :
    p • z ∈ conjAssocSpan R A M := by
  induction hz using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨a, m, hm, rfl⟩
    rw [← (mem_conjAssocSubmodule_iff.mp hm) a p]
    exact smul_mem_conjAssocSpan_of_mem (a * p) hm
  | zero => rw [IsNonAssocModule.smul_zero]; exact zero_mem _
  | add _ _ _ _ hx hy => rw [IsNonAssocModule.smul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [← smul_comm r p x]; exact Submodule.smul_mem _ r hx

/-- `A`-equivariant `R`-linear maps preserve `assocSubmodule`. -/
theorem map_mem_assocSubmodule {N : Type*} [AddCommGroup N] [Module R N] [SMul A N]
    [IsNonAssocModule A N] [SMulCommClass R A N] (f : M →ₗ[R] N)
    (hf : ∀ (p : A) (m : M), f (p • m) = p • f m) {m : M} (hm : m ∈ assocSubmodule R A M) :
    f m ∈ assocSubmodule R A N := fun p q ↦ by
  rw [← hf (p * q), ← hf q, ← hf p, (mem_assocSubmodule_iff.mp hm) p q]

/-- `A`-equivariant `R`-linear maps preserve `conjAssocSubmodule`. -/
theorem map_mem_conjAssocSubmodule {N : Type*} [AddCommGroup N] [Module R N] [SMul A N]
    [IsNonAssocModule A N] [SMulCommClass R A N] (f : M →ₗ[R] N)
    (hf : ∀ (p : A) (m : M), f (p • m) = p • f m) {m : M} (hm : m ∈ conjAssocSubmodule R A M) :
    f m ∈ conjAssocSubmodule R A N := fun p q ↦ by
  rw [← hf (p * q), ← hf p, ← hf q, (mem_conjAssocSubmodule_iff.mp hm) p q]

end AssocSubmodules

/-! ### 3. The conjugate left module `ConjModule` (`M⁻`) -/

/-- The conjugate left module `M⁻` of `M` over a star ring `A`, carrying the same additive and
`R`-module structure with twisted left action `a • ⟨m⟩ = ⟨star a • m⟩`. -/
@[ext] structure ConjModule (R A M : Type*) where
  /-- The underlying element in `M`. -/
  val : M

namespace ConjModule

section Add

variable {R A M : Type*} [AddCommGroup M]

/-- Zero element of `ConjModule`. -/
instance instZero : Zero (ConjModule R A M) := ⟨⟨0⟩⟩

/-- Addition on `ConjModule`. -/
instance instAdd : Add (ConjModule R A M) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `ConjModule`. -/
instance instNeg : Neg (ConjModule R A M) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `ConjModule`. -/
instance instSub : Sub (ConjModule R A M) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Natural-number scalar multiplication on `ConjModule`. -/
instance instSMulNat : SMul ℕ (ConjModule R A M) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

/-- Integer scalar multiplication on `ConjModule`. -/
instance instSMulInt : SMul ℤ (ConjModule R A M) := ⟨fun z x ↦ ⟨z • x.val⟩⟩

/-- Additive commutative group structure on `ConjModule`. -/
instance instAddCommGroup : AddCommGroup (ConjModule R A M) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := by ext; exact zero_smul ℕ _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' _ := by ext; exact zero_smul ℤ _
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n x.val
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n x.val
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _

@[simp] theorem val_zero : (0 : ConjModule R A M).val = 0 := rfl

@[simp] theorem val_add (x y : ConjModule R A M) : (x + y).val = x.val + y.val := rfl

@[simp] theorem val_neg (x : ConjModule R A M) : (-x).val = -x.val := rfl

@[simp] theorem val_sub (x y : ConjModule R A M) : (x - y).val = x.val - y.val := rfl

end Add

section BaseModule

variable {R A M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

/-- Base-ring scalar multiplication on `ConjModule`. -/
instance (priority := 900) instSMulBase : SMul R (ConjModule R A M) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

/-- Base-ring `Module R` structure on `ConjModule`. -/
instance instModuleBase : Module R (ConjModule R A M) where
  one_smul _ := by ext; exact one_smul R _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul R _

@[simp] theorem val_smul_base (r : R) (x : ConjModule R A M) : (r • x).val = r • x.val := rfl

variable (R A M)

/-- Canonical `R`-linear equivalence `ConjModule R A M ≃ₗ[R] M`. -/
def valEquiv : ConjModule R A M ≃ₗ[R] M where
  toFun := ConjModule.val
  invFun m := ⟨m⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem valEquiv_apply (x : ConjModule R A M) : valEquiv R A M x = x.val := rfl

@[simp] theorem valEquiv_symm_apply (m : M) : (valEquiv R A M).symm m = ⟨m⟩ := rfl

end BaseModule

section TwistedAction

variable {R A M : Type*}

/-- Twisted left action of `A` on `ConjModule R A M`: `a • ⟨m⟩ = ⟨star a • m⟩`. -/
instance instSMulAct [Star A] [SMul A M] : SMul A (ConjModule R A M) :=
  ⟨fun a x ↦ ⟨star a • x.val⟩⟩

@[simp] theorem val_smul [Star A] [SMul A M] (a : A) (x : ConjModule R A M) :
    (a • x).val = star a • x.val := rfl

/-- `ConjModule R A M` is a left `IsNonAssocModule` over `A`. -/
instance instIsNonAssocModule [NonAssocRing A] [StarRing A] [AddCommGroup M] [SMul A M]
    [IsNonAssocModule A M] : IsNonAssocModule A (ConjModule R A M) where
  add_smul _ _ _ := by ext; simp [star_add, IsNonAssocModule.add_smul]
  smul_add _ _ _ := by ext; simp [IsNonAssocModule.smul_add]
  one_smul _ := by ext; simp [star_one, IsNonAssocModule.one_smul]

/-- `ConjModule R A M` inherits left alternativity `IsLeftAltModule A` from `M`. -/
instance instIsLeftAltModule [NonAssocRing A] [StarRing A] [AddCommGroup M] [SMul A M]
    [IsLeftAltModule A M] : IsLeftAltModule A (ConjModule R A M) where
  smul_self_smul _ _ := by ext; simp only [val_smul, star_mul, IsLeftAltModule.smul_self_smul]

/-- Base scalar multiplication by `R` commutes with the twisted `A`-action on `ConjModule`. -/
instance instSMulCommClass [Semiring R] [Star A] [AddCommGroup M] [Module R M] [SMul A M]
    [SMulCommClass R A M] : SMulCommClass R A (ConjModule R A M) where
  smul_comm r a x := by ext; simp only [val_smul_base, val_smul, smul_comm r (star a) x.val]

/-- Scalar tower `IsScalarTower R A (ConjModule R A M)` when `R` acts with `TrivialStar` and
`StarModule R A`. -/
instance instIsScalarTower [Semiring R] [Star R] [TrivialStar R] [Star A] [AddCommGroup M]
    [Module R M] [SMul R A] [SMul A M] [IsScalarTower R A M] [StarModule R A] :
    IsScalarTower R A (ConjModule R A M) where
  smul_assoc _ _ _ := by
    ext; simp only [val_smul, val_smul_base, StarModule.star_smul, star_trivial, smul_assoc]

section NucleiEquiv

variable [Semiring R] [NonAssocRing A] [StarRing A] [AddCommGroup M] [Module R M] [SMul A M]
  [IsNonAssocModule A M] [SMulCommClass R A M]

/-- An element of `M⁻` lies in `assocSubmodule` iff its underlying element of `M` lies in
`conjAssocSubmodule`. -/
theorem mem_assocSubmodule_iff {x : ConjModule R A M} :
    x ∈ assocSubmodule R A (ConjModule R A M) ↔ x.val ∈ conjAssocSubmodule R A M := by
  simp only [NonAssocModule.mem_assocSubmodule_iff, NonAssocModule.mem_conjAssocSubmodule_iff,
    ConjModule.ext_iff, val_smul, star_mul]
  exact ⟨fun h p q ↦ by simpa [star_star] using h (star q) (star p),
    fun h p q ↦ h (star q) (star p)⟩

/-- An element of `M⁻` lies in `conjAssocSubmodule` iff its underlying element of `M` lies in
`assocSubmodule`. -/
theorem mem_conjAssocSubmodule_iff {x : ConjModule R A M} :
    x ∈ conjAssocSubmodule R A (ConjModule R A M) ↔ x.val ∈ assocSubmodule R A M := by
  simp only [NonAssocModule.mem_conjAssocSubmodule_iff, NonAssocModule.mem_assocSubmodule_iff,
    ConjModule.ext_iff, val_smul, star_mul]
  exact ⟨fun h p q ↦ by simpa [star_star] using h (star q) (star p),
    fun h p q ↦ h (star q) (star p)⟩

variable (R A M)

/-- Canonical `R`-linear equivalence `assocSubmodule R A (ConjModule R A M) ≃ₗ[R]
conjAssocSubmodule R A M`. -/
def assocSubmoduleEquiv :
    assocSubmodule R A (ConjModule R A M) ≃ₗ[R] conjAssocSubmodule R A M where
  toFun x := ⟨x.1.val, mem_assocSubmodule_iff.mp x.2⟩
  invFun y := ⟨⟨y.1⟩, mem_assocSubmodule_iff.mpr y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem assocSubmoduleEquiv_apply (x : assocSubmodule R A (ConjModule R A M)) :
    (assocSubmoduleEquiv R A M x : M) = x.1.val := rfl

@[simp] theorem assocSubmoduleEquiv_symm_apply (y : conjAssocSubmodule R A M) :
    ((assocSubmoduleEquiv R A M).symm y : ConjModule R A M) = ⟨y.1⟩ := rfl

/-- Canonical `R`-linear equivalence `conjAssocSubmodule R A (ConjModule R A M) ≃ₗ[R]
assocSubmodule R A M`. -/
def conjAssocSubmoduleEquiv :
    conjAssocSubmodule R A (ConjModule R A M) ≃ₗ[R] assocSubmodule R A M where
  toFun x := ⟨x.1.val, mem_conjAssocSubmodule_iff.mp x.2⟩
  invFun y := ⟨⟨y.1⟩, mem_conjAssocSubmodule_iff.mpr y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem conjAssocSubmoduleEquiv_apply (x : conjAssocSubmodule R A (ConjModule R A M)) :
    (conjAssocSubmoduleEquiv R A M x : M) = x.1.val := rfl

@[simp] theorem conjAssocSubmoduleEquiv_symm_apply (y : assocSubmodule R A M) :
    ((conjAssocSubmoduleEquiv R A M).symm y : ConjModule R A M) = ⟨y.1⟩ := rfl

end NucleiEquiv

end TwistedAction

end ConjModule

end NonAssocModule
