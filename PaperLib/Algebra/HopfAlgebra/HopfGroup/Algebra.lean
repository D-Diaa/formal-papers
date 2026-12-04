module

public import PaperLib.Algebra.Bialgebra.Infinitesimal
public import PaperLib.Algebra.Bialgebra.SweedlerFour
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# Turaev Group-Algebras, Sector Algebras, and Hopf Group-Algebras

This module develops Turaev's $\pi$-graded group-algebras (`T`-algebras), unital group-algebras,
tensor-ray sector algebras $A[\pi]$, semi-Hopf group-algebras, and Hopf group-algebras over any
commutative ring $K$:

1. **Grade transport (`PaperLib.HopfGroup.gradeCongr`)**: canonical $K$-linear equivalences along
   index equalities $\varphi = \psi$, with reflexivity, transitivity, symmetry, injectivity, and
   naturality helpers for unary and binary graded operators.
2. **Turaev group-algebras (`PaperLib.HopfGroup.GroupAlgebra`,
   `PaperLib.HopfGroup.UnitalGroupAlgebra`)**: graded associativity
   `PaperLib.HopfGroup.IsGroupAlgebraMul`, unitality `PaperLib.HopfGroup.IsUnitalGroupAlgebra`,
   and their tensor-diagram characterizations via `PaperLib.HopfGroup.mulTensor`.
3. **Sector algebras $A[\pi]$ and constant/trivial bridges**: constant group-algebras, the
   single-element equivalence `PaperLib.HopfGroup.groupAlgebraUniqueEquiv`, $1$-dimensional rays
   `PaperLib.HopfGroup.basisRay`, sector spaces `PaperLib.HopfGroup.SectorSpace`, injective
   embeddings `PaperLib.HopfGroup.sectorToMonoidAlgebra` into $A \otimes_K K[\pi]$, sector
   group-algebras, diagonal lifts `PaperLib.HopfGroup.sectorLiftOp`, and the two-element idempotent
   monoid `WithOne PUnit`.
4. **Semi-Hopf and Hopf group-algebras**: comultiplication compatibility
   `PaperLib.HopfGroup.IsComulMulCompat`, `PaperLib.HopfGroup.SemiHopfGroupAlgebra`,
   `PaperLib.HopfGroup.UnitalSemiHopfGroupAlgebra`, `PaperLib.HopfGroup.HopfGroupAlgebra`,
   forgetful projection `PaperLib.HopfGroup.HopfGroupAlgebra.toUnitalSemiHopfGroupAlgebra`,
   constant Hopf group-algebras, Sweedler $H_4$ witnesses, and negative associativity witnesses
   over $\mathbb{Z}$.

## Main definitions

- `PaperLib.HopfGroup.gradeCongr`: canonical grade-transport $K$-linear equivalence.
- `PaperLib.HopfGroup.IsGroupAlgebraMul`, `PaperLib.HopfGroup.mulTensor`,
  `PaperLib.HopfGroup.GroupAlgebra`, `PaperLib.HopfGroup.IsUnitalGroupAlgebra`,
  `PaperLib.HopfGroup.UnitalGroupAlgebra`: Turaev group-algebras and unital group-algebras.
- `PaperLib.HopfGroup.constGroupAlgebra`, `PaperLib.HopfGroup.constUnitalGroupAlgebra`,
  `PaperLib.HopfGroup.groupAlgebraUniqueEquiv`, `PaperLib.HopfGroup.basisRay`,
  `PaperLib.HopfGroup.basisRayGen`, `PaperLib.HopfGroup.basisRayEquiv`,
  `PaperLib.HopfGroup.SectorSpace`, `PaperLib.HopfGroup.sectorElem`,
  `PaperLib.HopfGroup.sectorEquiv`, `PaperLib.HopfGroup.sectorToMonoidAlgebra`,
  `PaperLib.HopfGroup.sectorGroupAlgebra`, `PaperLib.HopfGroup.sectorUnitalGroupAlgebra`,
  `PaperLib.HopfGroup.sectorLiftOp`, `PaperLib.HopfGroup.idemTwoQ`: constant, singleton, and sector
  realizations.
- `PaperLib.HopfGroup.IsComulMulCompat`, `PaperLib.HopfGroup.SemiHopfGroupAlgebra`,
  `PaperLib.HopfGroup.UnitalSemiHopfGroupAlgebra`, `PaperLib.HopfGroup.HopfGroupAlgebra`,
  `PaperLib.HopfGroup.constHopfGroupAlgebra`: semi-Hopf and Hopf group-algebras.

## Main results

- `PaperLib.HopfGroup.apply_gradeCongr`, `PaperLib.HopfGroup.bilin_gradeCongr`: naturality of
  grade transport.
- `PaperLib.HopfGroup.isGroupAlgebraMul_iff_mulTensor`,
  `PaperLib.HopfGroup.isUnitalGroupAlgebra_iff_mulTensor`: tensor-diagram characterizations.
- `PaperLib.HopfGroup.sectorToMonoidAlgebra_injective`,
  `PaperLib.HopfGroup.isComulMulCompat_of_coalgHom`: sector embedding injectivity and coalgebra
  homomorphism bridge.
- `PaperLib.HopfGroup.constHopfGroupAlgebra_sweedlerFour_noncomm`,
  `PaperLib.HopfGroup.constHopfGroupAlgebra_sweedlerFour_noncocomm`,
  `PaperLib.HopfGroup.not_isGroupAlgebraMul_subProj_int`,
  `PaperLib.HopfGroup.not_isGroupAlgebraMul_gradedSign_int`: non-commutativity,
  non-cocommutativity, and non-associativity separation theorems.

## References

- Vladimir Turaev, *Homotopy field theory in dimension 3 and crossed group-categories*,
  `doi:10.48550/arXiv.math/0005291` (2000).
- Alexis Virelizier, *Hopf group-coalgebras*, Journal of Pure and Applied Algebra **171** (2002),
  75–122, `doi:10.1016/S0022-4049(01)00125-6`.
- Marco Zunino, *Double construction for crossed Hopf coalgebras*, Journal of Algebra **278**
  (2004), 43–75, `doi:10.1016/S0021-8693(04)00222-4`.
- Susan Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics **82**, AMS (1993), `doi:10.1090/cbms/082`.
-/

public section

open scoped TensorProduct

namespace PaperLib.HopfGroup

section GradeTransport

variable {K π : Type*} [Semiring K] (A : π → Type*)
  [∀ φ, AddCommGroup (A φ)] [∀ φ, Module K (A φ)]

/-- Canonical $K$-linear equivalence $A_\varphi \simeq_K A_\psi$ induced by `h : φ = ψ`. -/
def gradeCongr {φ ψ : π} (h : φ = ψ) : A φ ≃ₗ[K] A ψ := h ▸ LinearEquiv.refl K (A φ)

/-- Definitional unfolding of `PaperLib.HopfGroup.gradeCongr`. -/
theorem gradeCongr_def {φ ψ : π} (h : φ = ψ) :
    gradeCongr (K := K) A h = h ▸ LinearEquiv.refl K (A φ) := by rfl

/-- Grade transport along `rfl` is `LinearEquiv.refl`. -/
@[simp, grind =] theorem gradeCongr_rfl {φ : π} :
    gradeCongr (K := K) A (rfl : φ = φ) = LinearEquiv.refl K (A φ) := by rfl

/-- Grade transport along any self-equality `h : φ = φ` acts as the identity on elements. -/
@[grind =] theorem gradeCongr_self {φ : π} (h : φ = φ) (x : A φ) :
    gradeCongr (K := K) A h x = x := by cases h; rfl

/-- Composition of grade transports equals grade transport along `h₁.trans h₂`. -/
@[simp, grind =] theorem gradeCongr_trans {φ ψ χ : π} (h₁ : φ = ψ) (h₂ : ψ = χ) (x : A φ) :
    gradeCongr (K := K) A h₂ (gradeCongr (K := K) A h₁ x) =
      gradeCongr (K := K) A (h₁.trans h₂) x := by subst h₁ h₂; rfl

/-- The inverse of `gradeCongr A h` is `gradeCongr A h.symm`. -/
@[simp, grind =] theorem gradeCongr_symm {φ ψ : π} (h : φ = ψ) :
    (gradeCongr (K := K) A h).symm = gradeCongr (K := K) A h.symm := by subst h; rfl

/-- Every grade transport `gradeCongr A h` is injective. -/
theorem gradeCongr_injective {φ ψ : π} (h : φ = ψ) :
    Function.Injective (gradeCongr (K := K) A h) := (gradeCongr (K := K) A h).injective

/-- Grade transport preserves and reflects equality:
`gradeCongr A h x = gradeCongr A h y ↔ x = y`. -/
@[grind =]
theorem gradeCongr_eq_iff {φ ψ : π} (h : φ = ψ) (x y : A φ) :
    gradeCongr (K := K) A h x = gradeCongr (K := K) A h y ↔ x = y :=
  (gradeCongr_injective (K := K) A h).eq_iff

/-- Any family of $K$-linear endomorphisms $R_\varphi : A_\varphi \to_K A_\varphi$ commutes with
grade transport along `h : φ = ψ`. -/
theorem apply_gradeCongr (R : ∀ φ, A φ →ₗ[K] A φ) {φ ψ : π} (h : φ = ψ) (x : A φ) :
    R ψ (gradeCongr (K := K) A h x) = gradeCongr (K := K) A h (R φ x) := by subst h; rfl

end GradeTransport

/-- Grade transport on a constant family `fun _ ↦ B` acts as the identity. -/
@[simp, grind =] theorem gradeCongr_const {K π B : Type*} [Semiring K] [AddCommGroup B]
    [Module K B] {φ ψ : π} (h : φ = ψ) (x : B) :
    gradeCongr (K := K) (fun _ ↦ B) h x = x := by subst h; rfl

/-- A graded bilinear family `op : ∀ p q, A p →ₗ[K] A q →ₗ[K] A (p * q)` intertwines grade
transports along `hp : p = p'` and `hq : q = q'`. -/
theorem bilin_gradeCongr {K π : Type*} [CommSemiring K] [Mul π] (A : π → Type*)
    [∀ φ, AddCommGroup (A φ)] [∀ φ, Module K (A φ)]
    (op : ∀ p q : π, A p →ₗ[K] A q →ₗ[K] A (p * q))
    {p p' q q' : π} (hp : p = p') (hq : q = q') (a : A p) (b : A q) :
    op p' q' (gradeCongr (K := K) A hp a) (gradeCongr (K := K) A hq b) =
      gradeCongr (K := K) A (congrArg₂ (· * ·) hp hq) (op p q a b) := by subst hp hq; rfl

section SemigroupGroupAlgebra

section Predicates

variable {K π : Type*} [CommRing K] [Semigroup π]

/-- Associativity predicate for a $\pi$-graded multiplication family
`μ : ∀ p q, A p →ₗ[K] A q →ₗ[K] A (p * q)` over a semigroup $\pi$. -/
def IsGroupAlgebraMul (A : π → Type*) [∀ φ, AddCommGroup (A φ)] [∀ φ, Module K (A φ)]
    (μ : ∀ p q : π, A p →ₗ[K] A q →ₗ[K] A (p * q)) : Prop :=
  ∀ p q t : π, ∀ (a : A p) (b : A q) (c : A t),
    gradeCongr (K := K) A (mul_assoc p q t) (μ (p * q) t (μ p q a b) c) =
      μ p (q * t) a (μ q t b c)

/-- Definitional unfolding of `PaperLib.HopfGroup.IsGroupAlgebraMul`. -/
theorem isGroupAlgebraMul_def (A : π → Type*) [∀ φ, AddCommGroup (A φ)] [∀ φ, Module K (A φ)]
    (μ : ∀ p q : π, A p →ₗ[K] A q →ₗ[K] A (p * q)) :
    IsGroupAlgebraMul A μ = (∀ p q t : π, ∀ (a : A p) (b : A q) (c : A t),
      gradeCongr (K := K) A (mul_assoc p q t) (μ (p * q) t (μ p q a b) c) =
        μ p (q * t) a (μ q t b c)) := by rfl

/-- Equational characterization of `PaperLib.HopfGroup.IsGroupAlgebraMul`. -/
@[grind =] theorem isGroupAlgebraMul_iff (A : π → Type*) [∀ φ, AddCommGroup (A φ)]
    [∀ φ, Module K (A φ)] (μ : ∀ p q : π, A p →ₗ[K] A q →ₗ[K] A (p * q)) :
    IsGroupAlgebraMul A μ ↔ ∀ p q t : π, ∀ (a : A p) (b : A q) (c : A t),
      gradeCongr (K := K) A (mul_assoc p q t) (μ (p * q) t (μ p q a b) c) =
        μ p (q * t) a (μ q t b c) := Iff.rfl

/-- The zero graded multiplication family satisfies `PaperLib.HopfGroup.IsGroupAlgebraMul`. -/
theorem isGroupAlgebraMul_zero (A : π → Type*) [∀ φ, AddCommGroup (A φ)] [∀ φ, Module K (A φ)] :
    IsGroupAlgebraMul (K := K) A (0 : ∀ p q : π, A p →ₗ[K] A q →ₗ[K] A (p * q)) :=
  fun _ _ _ _ _ _ ↦ by simp

/-- Tensor-product multiplication map $A_p \otimes_K A_q \to_K A_{pq}$ associated with $\mu$. -/
def mulTensor {A : π → Type*} [∀ φ, AddCommGroup (A φ)] [∀ φ, Module K (A φ)]
    (μ : ∀ p q : π, A p →ₗ[K] A q →ₗ[K] A (p * q)) (p q : π) : A p ⊗[K] A q →ₗ[K] A (p * q) :=
  TensorProduct.lift (μ p q)

/-- Definitional unfolding of `PaperLib.HopfGroup.mulTensor`. -/
theorem mulTensor_def {A : π → Type*} [∀ φ, AddCommGroup (A φ)] [∀ φ, Module K (A φ)]
    (μ : ∀ p q : π, A p →ₗ[K] A q →ₗ[K] A (p * q)) (p q : π) :
    mulTensor μ p q = TensorProduct.lift (μ p q) := by rfl

/-- Evaluation of `PaperLib.HopfGroup.mulTensor` on pure tensors. -/
@[simp, grind =] theorem mulTensor_tmul {A : π → Type*} [∀ φ, AddCommGroup (A φ)]
    [∀ φ, Module K (A φ)] (μ : ∀ p q : π, A p →ₗ[K] A q →ₗ[K] A (p * q))
    (p q : π) (a : A p) (b : A q) : mulTensor μ p q (a ⊗ₜ[K] b) = μ p q a b := by rfl

/-- Tensor-diagram characterization of `PaperLib.HopfGroup.IsGroupAlgebraMul`. -/
theorem isGroupAlgebraMul_iff_mulTensor (A : π → Type*) [∀ φ, AddCommGroup (A φ)]
    [∀ φ, Module K (A φ)] (μ : ∀ p q : π, A p →ₗ[K] A q →ₗ[K] A (p * q)) :
    IsGroupAlgebraMul A μ ↔ ∀ p q t : π,
      (gradeCongr (K := K) A (mul_assoc p q t)).toLinearMap ∘ₗ
          mulTensor μ (p * q) t ∘ₗ (mulTensor μ p q).rTensor (A t) =
        mulTensor μ p (q * t) ∘ₗ (mulTensor μ q t).lTensor (A p) ∘ₗ
          (TensorProduct.assoc K (A p) (A q) (A t)).toLinearMap :=
  ⟨fun h p q t ↦ TensorProduct.ext_threefold fun a b c ↦ by simpa using h p q t a b c,
   fun h p q t a b c ↦ by simpa using LinearMap.congr_fun (h p q t) ((a ⊗ₜ[K] b) ⊗ₜ[K] c)⟩

end Predicates

/-- Turaev's $\pi$-graded group-algebra (`T`-algebra) over a commutative ring $K$ and semigroup
$\pi$. -/
@[ext]
structure GroupAlgebra (K π : Type*) [CommRing K] [Semigroup π] (A : π → Type*)
    [∀ φ, AddCommGroup (A φ)] [∀ φ, Module K (A φ)] where
  /-- Graded bilinear multiplication $\mu_{p,q} : A_p \to_K A_q \to_K A_{pq}$. -/
  mul : ∀ p q : π, A p →ₗ[K] A q →ₗ[K] A (p * q)
  /-- Graded associativity $\gamma_{(pq)t, p(qt)}(\mu_{pq,t}(\mu_{p,q}(a, b), c)) =
  \mu_{p,qt}(a, \mu_{q,t}(b, c))$. -/
  mul_assoc' : IsGroupAlgebraMul A mul

namespace GroupAlgebra

variable {K π : Type*} [CommRing K] [Semigroup π] {A : π → Type*}
  [∀ φ, AddCommGroup (A φ)] [∀ φ, Module K (A φ)]

/-- Graded associativity for a `PaperLib.HopfGroup.GroupAlgebra`. -/
theorem mul_assoc (G : GroupAlgebra K π A) (p q t : π) (a : A p) (b : A q) (c : A t) :
    gradeCongr (K := K) A (_root_.mul_assoc p q t) (G.mul (p * q) t (G.mul p q a b) c) =
      G.mul p (q * t) a (G.mul q t b c) :=
  G.mul_assoc' p q t a b c

/-- Tensor-product multiplication $A_p \otimes_K A_q \to_K A_{pq}$ of a `GroupAlgebra`. -/
def mulTensor (G : GroupAlgebra K π A) (p q : π) : A p ⊗[K] A q →ₗ[K] A (p * q) :=
  PaperLib.HopfGroup.mulTensor G.mul p q

@[simp, grind =] theorem mulTensor_tmul (G : GroupAlgebra K π A) (p q : π) (a : A p) (b : A q) :
    G.mulTensor p q (a ⊗ₜ[K] b) = G.mul p q a b := by rfl

/-- Zero group-algebra structure on a $\pi$-graded module family. -/
instance instZero : Zero (GroupAlgebra K π A) := ⟨⟨0, isGroupAlgebraMul_zero A⟩⟩

/-- Inhabited instance for `GroupAlgebra K π A` via the zero multiplication. -/
instance instInhabited : Inhabited (GroupAlgebra K π A) := ⟨0⟩

@[simp, grind =] theorem zero_mul (p q : π) : (0 : GroupAlgebra K π A).mul p q = 0 := by rfl

end GroupAlgebra

end SemigroupGroupAlgebra

section MonoidGroupAlgebra

section UnitalPredicates

variable {K π : Type*} [CommRing K] [Monoid π]

/-- Unitality and associativity predicate for a graded multiplication $\mu$ and unit map
$\eta : K \to_K A_1$ over a monoid $\pi$. -/
def IsUnitalGroupAlgebra (A : π → Type*) [∀ φ, AddCommGroup (A φ)] [∀ φ, Module K (A φ)]
    (μ : ∀ p q : π, A p →ₗ[K] A q →ₗ[K] A (p * q)) (η : K →ₗ[K] A 1) : Prop :=
  IsGroupAlgebraMul A μ ∧
    (∀ p (a : A p), gradeCongr (K := K) A (mul_one p) (μ p 1 a (η 1)) = a) ∧
    (∀ p (a : A p), gradeCongr (K := K) A (one_mul p) (μ 1 p (η 1) a) = a)

/-- Definitional unfolding of `PaperLib.HopfGroup.IsUnitalGroupAlgebra`. -/
theorem isUnitalGroupAlgebra_def (A : π → Type*) [∀ φ, AddCommGroup (A φ)] [∀ φ, Module K (A φ)]
    (μ : ∀ p q : π, A p →ₗ[K] A q →ₗ[K] A (p * q)) (η : K →ₗ[K] A 1) :
    IsUnitalGroupAlgebra A μ η = (IsGroupAlgebraMul A μ ∧
      (∀ p (a : A p), gradeCongr (K := K) A (mul_one p) (μ p 1 a (η 1)) = a) ∧
      (∀ p (a : A p), gradeCongr (K := K) A (one_mul p) (μ 1 p (η 1) a) = a)) := by rfl

/-- Equational characterization of `PaperLib.HopfGroup.IsUnitalGroupAlgebra`. -/
@[grind =] theorem isUnitalGroupAlgebra_iff (A : π → Type*) [∀ φ, AddCommGroup (A φ)]
    [∀ φ, Module K (A φ)] (μ : ∀ p q : π, A p →ₗ[K] A q →ₗ[K] A (p * q)) (η : K →ₗ[K] A 1) :
    IsUnitalGroupAlgebra A μ η ↔ IsGroupAlgebraMul A μ ∧
      (∀ p (a : A p), gradeCongr (K := K) A (mul_one p) (μ p 1 a (η 1)) = a) ∧
      (∀ p (a : A p), gradeCongr (K := K) A (one_mul p) (μ 1 p (η 1) a) = a) := Iff.rfl

/-- A unital group-algebra multiplication satisfies `PaperLib.HopfGroup.IsGroupAlgebraMul`. -/
theorem IsUnitalGroupAlgebra.isGroupAlgebraMul {A : π → Type*} [∀ φ, AddCommGroup (A φ)]
    [∀ φ, Module K (A φ)] {μ : ∀ p q : π, A p →ₗ[K] A q →ₗ[K] A (p * q)} {η : K →ₗ[K] A 1}
    (h : IsUnitalGroupAlgebra A μ η) : IsGroupAlgebraMul A μ := h.1

/-- Equivalence between `PaperLib.HopfGroup.IsUnitalGroupAlgebra` and the commuting
tensor-associator and
tensor-unitor diagrams. -/
theorem isUnitalGroupAlgebra_iff_mulTensor (A : π → Type*) [∀ φ, AddCommGroup (A φ)]
    [∀ φ, Module K (A φ)] (μ : ∀ p q : π, A p →ₗ[K] A q →ₗ[K] A (p * q)) (η : K →ₗ[K] A 1) :
    IsUnitalGroupAlgebra A μ η ↔
      (∀ p q t : π, (gradeCongr (K := K) A (mul_assoc p q t)).toLinearMap ∘ₗ
          mulTensor μ (p * q) t ∘ₗ (mulTensor μ p q).rTensor (A t) =
        mulTensor μ p (q * t) ∘ₗ (mulTensor μ q t).lTensor (A p) ∘ₗ
          (TensorProduct.assoc K (A p) (A q) (A t)).toLinearMap) ∧
      (∀ p : π, (gradeCongr (K := K) A (mul_one p)).toLinearMap ∘ₗ mulTensor μ p 1 ∘ₗ
          η.lTensor (A p) = (TensorProduct.rid K (A p)).toLinearMap) ∧
      (∀ p : π, (gradeCongr (K := K) A (one_mul p)).toLinearMap ∘ₗ mulTensor μ 1 p ∘ₗ
          η.rTensor (A p) = (TensorProduct.lid K (A p)).toLinearMap) := by
  rw [isUnitalGroupAlgebra_iff, isGroupAlgebraMul_iff_mulTensor]
  refine and_congr Iff.rfl (and_congr ⟨fun hr p ↦ ?_, fun hr p a ↦ ?_⟩
    ⟨fun hl p ↦ ?_, fun hl p a ↦ ?_⟩)
  · refine TensorProduct.ext' fun a r ↦ ?_
    have hr1 : η r = r • η 1 := by simpa using map_smul η r 1
    simp [hr1, hr p a]
  · simpa using LinearMap.congr_fun (hr p) (a ⊗ₜ[K] (1 : K))
  · refine TensorProduct.ext' fun r a ↦ ?_
    have hl1 : η r = r • η 1 := by simpa using map_smul η r 1
    simp [hl1, hl p a]
  · simpa using LinearMap.congr_fun (hl p) ((1 : K) ⊗ₜ[K] a)

end UnitalPredicates

/-- Unital Turaev group-algebra over a commutative ring $K$ and a monoid $\pi$. -/
@[ext]
structure UnitalGroupAlgebra (K π : Type*) [CommRing K] [Monoid π] (A : π → Type*)
    [∀ φ, AddCommGroup (A φ)] [∀ φ, Module K (A φ)] extends GroupAlgebra K π A where
  /-- Unit map $\eta : K \to_K A_1$. -/
  unitMap : K →ₗ[K] A 1
  /-- Right unit axiom $\gamma_{p\cdot 1, p}(a \cdot_{p,1} \eta(1)) = a$. -/
  mul_one_unit' : ∀ (p : π) (a : A p),
    gradeCongr (K := K) A (mul_one p) (mul p 1 a (unitMap 1)) = a
  /-- Left unit axiom $\gamma_{1\cdot p, p}(\eta(1) \cdot_{1,p} a) = a$. -/
  one_unit_mul' : ∀ (p : π) (a : A p),
    gradeCongr (K := K) A (one_mul p) (mul 1 p (unitMap 1) a) = a

namespace UnitalGroupAlgebra

variable {K π : Type*} [CommRing K] [Monoid π] {A : π → Type*}
  [∀ φ, AddCommGroup (A φ)] [∀ φ, Module K (A φ)]

/-- Right unitality evaluated at `unitMap 1`. -/
@[simp, grind =] theorem mul_unitMap_one (G : UnitalGroupAlgebra K π A) (p : π) (a : A p) :
    gradeCongr (K := K) A (mul_one p) (G.mul p 1 a (G.unitMap 1)) = a := G.mul_one_unit' p a

/-- Left unitality evaluated at `unitMap 1`. -/
@[simp, grind =] theorem unitMap_one_mul (G : UnitalGroupAlgebra K π A) (p : π) (a : A p) :
    gradeCongr (K := K) A (one_mul p) (G.mul 1 p (G.unitMap 1) a) = a := G.one_unit_mul' p a

/-- Unbundled `PaperLib.HopfGroup.IsUnitalGroupAlgebra` witness extracted from a
`UnitalGroupAlgebra`. -/
theorem isUnitalGroupAlgebra (G : UnitalGroupAlgebra K π A) :
    IsUnitalGroupAlgebra A G.mul G.unitMap := ⟨G.mul_assoc', G.mul_one_unit', G.one_unit_mul'⟩

end UnitalGroupAlgebra

end MonoidGroupAlgebra

section ConstAndUnique

/-- Constant Turaev group-algebra on `fun _ ↦ B` induced by a nonunital associative $K$-algebra
$B$. -/
def constGroupAlgebra (K π B : Type*) [CommRing K] [Semigroup π]
    [NonUnitalRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B] :
    GroupAlgebra K π (fun _ ↦ B) where
  mul _ _ := LinearMap.mul K B
  mul_assoc' _ _ _ a b c := by simp [mul_assoc]

@[simp, grind =] theorem constGroupAlgebra_mul (K π B : Type*) [CommRing K] [Semigroup π]
    [NonUnitalRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    (p q : π) (a b : B) : (constGroupAlgebra K π B).mul p q a b = a * b := by rfl

/-- Constant unital Turaev group-algebra on `fun _ ↦ B` induced by a unital associative
$K$-algebra $B$. -/
def constUnitalGroupAlgebra (K π B : Type*) [CommRing K] [Monoid π]
    [Ring B] [Algebra K B] : UnitalGroupAlgebra K π (fun _ ↦ B) where
  toGroupAlgebra := constGroupAlgebra K π B
  unitMap := Algebra.linearMap K B
  mul_one_unit' _ _ := by simp
  one_unit_mul' _ _ := by simp

@[simp, grind =] theorem constUnitalGroupAlgebra_mul (K π B : Type*) [CommRing K] [Monoid π]
    [Ring B] [Algebra K B] (p q : π) (a b : B) :
    (constUnitalGroupAlgebra K π B).mul p q a b = a * b := by rfl

@[simp, grind =] theorem constUnitalGroupAlgebra_unitMap (K π B : Type*) [CommRing K] [Monoid π]
    [Ring B] [Algebra K B] (r : K) :
    (constUnitalGroupAlgebra K π B).unitMap r = algebraMap K B r := by rfl

/-- Over a single-element semigroup `[Unique π]`, a `PaperLib.HopfGroup.GroupAlgebra` structure on
`A` is
equivalent to an associative $K$-bilinear multiplication on `A default`. -/
def groupAlgebraUniqueEquiv (K π : Type*) [CommRing K] [Semigroup π] [Unique π] (A : π → Type*)
    [∀ φ, AddCommGroup (A φ)] [∀ φ, Module K (A φ)] :
    GroupAlgebra K π A ≃
      { μ₀ : A default →ₗ[K] A default →ₗ[K] A default //
        ∀ a b c : A default, μ₀ (μ₀ a b) c = μ₀ a (μ₀ b c) } where
  toFun G :=
    ⟨(G.mul default default).compr₂
        (gradeCongr (K := K) A (Unique.eq_default (default * default))).toLinearMap,
      fun a b c ↦ by
        have hdd : (default : π) * default = default := Unique.eq_default _
        have hL : G.mul default default (gradeCongr (K := K) A hdd (G.mul default default a b)) c =
            gradeCongr (K := K) A (congrArg₂ (· * ·) hdd (rfl : (default : π) = default))
              (G.mul (default * default) default (G.mul default default a b) c) := by
          simpa using bilin_gradeCongr A G.mul hdd rfl (G.mul default default a b) c
        have hR : G.mul default default a (gradeCongr (K := K) A hdd (G.mul default default b c)) =
            gradeCongr (K := K) A (congrArg₂ (· * ·) (rfl : (default : π) = default) hdd)
              (G.mul default (default * default) a (G.mul default default b c)) := by
          simpa using bilin_gradeCongr A G.mul rfl hdd a (G.mul default default b c)
        have hA := congrArg (gradeCongr (K := K) A (Unique.eq_default _))
          (G.mul_assoc default default default a b c)
        dsimp; rw [hL, hR, gradeCongr_trans, gradeCongr_trans]; simpa [gradeCongr_trans] using hA⟩
  invFun μ₀ :=
    { mul := fun p q ↦
        (μ₀.1.compl₁₂ (gradeCongr (K := K) A (Unique.eq_default p)).toLinearMap
            (gradeCongr (K := K) A (Unique.eq_default q)).toLinearMap).compr₂
          (gradeCongr (K := K) A (Unique.eq_default (p * q)).symm).toLinearMap
      mul_assoc' := fun p q t a b c ↦ by
        obtain rfl : p = default := Unique.eq_default p
        obtain rfl : q = default := Unique.eq_default q
        obtain rfl : t = default := Unique.eq_default t
        simp [μ₀.2 a b c] }
  left_inv G := by
    ext p q a b
    obtain rfl : p = default := Unique.eq_default p
    obtain rfl : q = default := Unique.eq_default q
    simp
  right_inv μ₀ := by apply Subtype.ext; ext a b; dsimp; simp

section UniqueAPI

variable {K π : Type*} [CommRing K] [Semigroup π] [Unique π] (A : π → Type*)
  [∀ φ, AddCommGroup (A φ)] [∀ φ, Module K (A φ)]

@[simp, grind =] theorem groupAlgebraUniqueEquiv_apply (G : GroupAlgebra K π A)
    (a b : A default) : (groupAlgebraUniqueEquiv K π A G).1 a b =
      gradeCongr (K := K) A (Unique.eq_default (default * default)) (G.mul default default a b) :=
  by rfl

@[simp, grind =] theorem groupAlgebraUniqueEquiv_symm_apply
    (μ₀ : { μ₀ : A default →ₗ[K] A default →ₗ[K] A default //
      ∀ a b c : A default, μ₀ (μ₀ a b) c = μ₀ a (μ₀ b c) })
    (p q : π) (a : A p) (b : A q) :
    ((groupAlgebraUniqueEquiv K π A).symm μ₀).mul p q a b =
      gradeCongr (K := K) A (Unique.eq_default (p * q)).symm
        (μ₀.1 (gradeCongr (K := K) A (Unique.eq_default p) a)
          (gradeCongr (K := K) A (Unique.eq_default q) b)) := by rfl

end UniqueAPI

end ConstAndUnique

section SectorSpaces

/-- Canonical $1$-dimensional ray submodule $K\varphi \subseteq (\pi \to_0 K)$ generated by
`Finsupp.single φ 1`. -/
noncomputable def basisRay (K : Type*) [CommRing K] {π : Type*} (φ : π) :
    Submodule K (π →₀ K) := LinearMap.range (Finsupp.lsingle (R := K) φ)

/-- Definitional unfolding of `PaperLib.HopfGroup.basisRay`. -/
theorem basisRay_def (K : Type*) [CommRing K] {π : Type*} (φ : π) :
    basisRay K φ = LinearMap.range (Finsupp.lsingle (R := K) φ) := by rfl

/-- Canonical basis generator $1_\varphi = \delta_\varphi \in K\varphi$. -/
noncomputable def basisRayGen (K : Type*) [CommRing K] {π : Type*} (φ : π) : basisRay K φ :=
  ⟨Finsupp.single φ 1, 1, Finsupp.lsingle_apply φ 1⟩

@[simp, grind =] theorem coe_basisRayGen (K : Type*) [CommRing K] {π : Type*} (φ : π) :
    ((basisRayGen K φ : basisRay K φ) : π →₀ K) = Finsupp.single φ 1 := by rfl

/-- Characterization of membership in `PaperLib.HopfGroup.basisRay K φ`. -/
theorem mem_basisRay_iff {K π : Type*} [CommRing K] (φ : π) (f : π →₀ K) :
    f ∈ basisRay K φ ↔ ∃ c : K, Finsupp.single φ c = f := Iff.rfl

/-- Canonical $K$-linear equivalence $K \simeq_K K\varphi$ sending $r \mapsto r \cdot 1_\varphi$.
-/
noncomputable def basisRayEquiv (K : Type*) [CommRing K] {π : Type*} (φ : π) :
    K ≃ₗ[K] basisRay K φ where
  toFun r := ⟨Finsupp.single φ r, r, Finsupp.lsingle_apply φ r⟩
  invFun x := x.1 φ
  map_add' r s := Subtype.ext (Finsupp.single_add φ r s)
  map_smul' r s := Subtype.ext (Finsupp.smul_single r φ s).symm
  left_inv _ := Finsupp.single_eq_same
  right_inv := by rintro ⟨f, r, rfl⟩; simp

@[simp, grind =] theorem basisRayEquiv_apply {K π : Type*} [CommRing K] (φ : π) (r : K) :
    basisRayEquiv K φ r = ⟨Finsupp.single φ r, (mem_basisRay_iff φ _).mpr ⟨r, rfl⟩⟩ := by rfl

@[simp, grind =] theorem basisRayEquiv_symm_apply {K π : Type*} [CommRing K] (φ : π)
    (x : basisRay K φ) : (basisRayEquiv K φ).symm x = x.1 φ := by rfl

/-- Sector module $A_\varphi = A \otimes_K K\varphi$ inside $A \otimes_K K[\pi]$. -/
abbrev SectorSpace (K π A : Type*) [CommRing K] [AddCommGroup A] [Module K A] (φ : π) :
    Type _ := A ⊗[K] basisRay K φ

/-- Canonical pure-tensor sector element $a \varphi = a \otimes_K 1_\varphi$ in
`PaperLib.HopfGroup.SectorSpace K π A φ`. -/
noncomputable def sectorElem (K π : Type*) {A : Type*} [CommRing K] [AddCommGroup A]
    [Module K A] (φ : π) (a : A) : SectorSpace K π A φ := a ⊗ₜ[K] basisRayGen K φ

/-- Definitional unfolding of `PaperLib.HopfGroup.sectorElem`. -/
theorem sectorElem_def (K π : Type*) {A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
    (φ : π) (a : A) : sectorElem K π φ a = a ⊗ₜ[K] basisRayGen K φ := by rfl

/-- Canonical $K$-linear equivalence $A \simeq_K A_\varphi$ sending
$a \mapsto a \otimes_K 1_\varphi$. -/
noncomputable def sectorEquiv (K π A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
    (φ : π) : A ≃ₗ[K] SectorSpace K π A φ :=
  LinearEquiv.ofLinearMap
    ((TensorProduct.mk K A (basisRay K φ)).flip (basisRayGen K φ))
    ((TensorProduct.rid K A).toLinearMap ∘ₗ ((basisRayEquiv K φ).symm.toLinearMap).lTensor A)
    (TensorProduct.ext' fun a ⟨f, r, hr⟩ ↦ by
      have hgen : (⟨f, r, hr⟩ : basisRay K φ) = r • basisRayGen K φ := by
        apply Subtype.ext; dsimp at hr ⊢
        rw [coe_basisRayGen, ← hr, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [hgen, TensorProduct.smul_tmul'])
    (LinearMap.ext fun a ↦ by
      change (TensorProduct.rid K A) (a ⊗ₜ[K] (basisRayEquiv K φ).symm (basisRayGen K φ)) = a
      simp)

/-- Canonical $K$-linear embedding $A_\varphi = A \otimes_K K\varphi \to_K A \otimes_K K[\pi]$. -/
noncomputable def sectorToMonoidAlgebra (K π A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
    (φ : π) : SectorSpace K π A φ →ₗ[K] A ⊗[K] MonoidAlgebra K π :=
  ((MonoidAlgebra.coeffLinearEquiv K (S := K) (M := π)).symm.toLinearMap ∘ₗ
    (basisRay K φ).subtype).lTensor A

/-- Definitional unfolding of `PaperLib.HopfGroup.sectorToMonoidAlgebra`. -/
theorem sectorToMonoidAlgebra_def (K π A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
    (φ : π) :
    sectorToMonoidAlgebra K π A φ =
      ((MonoidAlgebra.coeffLinearEquiv K (S := K) (M := π)).symm.toLinearMap ∘ₗ
        (basisRay K φ).subtype).lTensor A := by rfl

section SectorAPI

variable {K π A : Type*} [CommRing K] [AddCommGroup A] [Module K A]

@[simp, grind =] theorem sectorElem_zero (φ : π) : sectorElem K π φ (0 : A) = 0 :=
  TensorProduct.zero_tmul _ _

@[simp, grind =] theorem sectorElem_add (φ : π) (a b : A) :
    sectorElem K π φ (a + b) = sectorElem K π φ a + sectorElem K π φ b :=
  TensorProduct.add_tmul _ _ _

@[simp, grind =] theorem sectorElem_smul (φ : π) (r : K) (a : A) :
    sectorElem K π φ (r • a) = r • sectorElem K π φ a := TensorProduct.smul_tmul' _ _ _

@[simp, grind =] theorem sectorEquiv_apply (φ : π) (a : A) :
    sectorEquiv K π A φ a = sectorElem K π φ a := by rfl

@[simp, grind =] theorem sectorEquiv_symm_sectorElem (φ : π) (a : A) :
    (sectorEquiv K π A φ).symm (sectorElem K π φ a) = a := by simp [← sectorEquiv_apply]

/-- Grade transport of `sectorElem K π φ a` along `h : φ = ψ` equals `sectorElem K π ψ a`. -/
@[simp, grind =] theorem gradeCongr_sectorElem {φ ψ : π} (h : φ = ψ) (a : A) :
    gradeCongr (K := K) (SectorSpace K π A) h (sectorElem K π φ a) = sectorElem K π ψ a := by
  subst h; rfl

@[simp, grind =] theorem sectorToMonoidAlgebra_sectorElem (φ : π) (a : A) :
    sectorToMonoidAlgebra K π A φ (sectorElem K π φ a) = a ⊗ₜ[K] MonoidAlgebra.single φ 1 := by rfl

end SectorAPI

/-- Injectivity of `PaperLib.HopfGroup.sectorToMonoidAlgebra K π A φ`, via the coordinate projection
`(Finsupp.lapply φ).lTensor A`. -/
theorem sectorToMonoidAlgebra_injective (K π A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
    (φ : π) : Function.Injective (sectorToMonoidAlgebra K π A φ) := by
  let proj : A ⊗[K] MonoidAlgebra K π →ₗ[K] A :=
    (TensorProduct.rid K A).toLinearMap ∘ₗ (Finsupp.lapply (R := K) φ).lTensor A ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv K (S := K) (M := π)).toLinearMap.lTensor A
  have hleft : proj ∘ₗ sectorToMonoidAlgebra K π A φ = (sectorEquiv K π A φ).symm.toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨a, rfl⟩ := (sectorEquiv K π A φ).surjective x; simp [proj]
  refine Function.Injective.of_comp (f := proj) ?_
  rw [show proj ∘ sectorToMonoidAlgebra K π A φ = (sectorEquiv K π A φ).symm from
    congrArg DFunLike.coe hleft]
  exact (sectorEquiv K π A φ).symm.injective

/-- Diagonal lift $P_\varphi = P \otimes \mathrm{id}_{K\varphi} : A_\varphi \to_K A_\varphi$ of a
$K$-linear endomorphism $P : A \to_K A$ to sector $\varphi$. -/
noncomputable def sectorLiftOp (K π : Type*) {A : Type*} [CommRing K] [AddCommGroup A]
    [Module K A] (P : A →ₗ[K] A) (φ : π) :
    SectorSpace K π A φ →ₗ[K] SectorSpace K π A φ :=
  LinearMap.rTensor (basisRay K φ) P

/-- Definitional unfolding of `PaperLib.HopfGroup.sectorLiftOp`. -/
theorem sectorLiftOp_def (K π : Type*) {A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
    (P : A →ₗ[K] A) (φ : π) :
    sectorLiftOp K π P φ = LinearMap.rTensor (basisRay K φ) P := by rfl

section SectorLiftAPI

variable {K π A : Type*} [CommRing K] [AddCommGroup A] [Module K A]

/-- Action of `PaperLib.HopfGroup.sectorLiftOp` on a pure sector element `sectorElem K π φ a`. -/
@[simp, grind =] theorem sectorLiftOp_sectorElem (P : A →ₗ[K] A) (φ : π) (a : A) :
    sectorLiftOp K π P φ (sectorElem K π φ a) = sectorElem K π φ (P a) := by rfl

/-- Functoriality of `PaperLib.HopfGroup.sectorLiftOp` under composition of $K$-linear
endomorphisms. -/
theorem sectorLiftOp_comp (P Q : A →ₗ[K] A) (φ : π) :
    sectorLiftOp K π (P ∘ₗ Q) φ = sectorLiftOp K π P φ ∘ₗ sectorLiftOp K π Q φ := by
  rw [sectorLiftOp_def, sectorLiftOp_def, sectorLiftOp_def, LinearMap.rTensor_comp]

end SectorLiftAPI

/-- Induced `PaperLib.HopfGroup.GroupAlgebra` structure on `SectorSpace K π A` for a nonunital
associative
$K$-algebra $A$ and semigroup $\pi$. -/
noncomputable def sectorGroupAlgebra (K π A : Type*) [CommRing K] [Semigroup π]
    [NonUnitalRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] :
    GroupAlgebra K π (SectorSpace K π A) where
  mul p q :=
    ((LinearMap.mul K A).compl₁₂ (sectorEquiv K π A p).symm.toLinearMap
        (sectorEquiv K π A q).symm.toLinearMap).compr₂
      (sectorEquiv K π A (p * q)).toLinearMap
  mul_assoc' p q t x y z := by
    obtain ⟨a, rfl⟩ := (sectorEquiv K π A p).surjective x
    obtain ⟨b, rfl⟩ := (sectorEquiv K π A q).surjective y
    obtain ⟨c, rfl⟩ := (sectorEquiv K π A t).surjective z
    simp [mul_assoc]

/-- Multiplication on pure sector elements in `PaperLib.HopfGroup.sectorGroupAlgebra`. -/
@[simp, grind =] theorem sectorGroupAlgebra_mul_sectorElem {K π A : Type*} [CommRing K]
    [Semigroup π] [NonUnitalRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (p q : π) (a b : A) :
    (sectorGroupAlgebra K π A).mul p q (sectorElem K π p a) (sectorElem K π q b) =
      sectorElem K π (p * q) (a * b) := by simp [sectorGroupAlgebra]

/-- Induced `PaperLib.HopfGroup.UnitalGroupAlgebra` structure on `SectorSpace K π A` for a unital
associative $K$-algebra $A$ and monoid $\pi$. -/
noncomputable def sectorUnitalGroupAlgebra (K π A : Type*) [CommRing K] [Monoid π]
    [Ring A] [Algebra K A] : UnitalGroupAlgebra K π (SectorSpace K π A) where
  toGroupAlgebra := sectorGroupAlgebra K π A
  unitMap := (sectorEquiv K π A 1).toLinearMap ∘ₗ Algebra.linearMap K A
  mul_one_unit' p x := by obtain ⟨a, rfl⟩ := (sectorEquiv K π A p).surjective x; simp
  one_unit_mul' p x := by obtain ⟨a, rfl⟩ := (sectorEquiv K π A p).surjective x; simp

@[simp, grind =] theorem sectorUnitalGroupAlgebra_mul_sectorElem {K π A : Type*} [CommRing K]
    [Monoid π] [Ring A] [Algebra K A] (p q : π) (a b : A) :
    (sectorUnitalGroupAlgebra K π A).mul p q (sectorElem K π p a) (sectorElem K π q b) =
      sectorElem K π (p * q) (a * b) :=
  sectorGroupAlgebra_mul_sectorElem p q a b

/-- Evaluation of `(sectorUnitalGroupAlgebra K π A).unitMap` on `r : K`. -/
@[simp, grind =] theorem sectorUnitalGroupAlgebra_unitMap_apply {K π A : Type*} [CommRing K]
    [Monoid π] [Ring A] [Algebra K A] (r : K) :
    (sectorUnitalGroupAlgebra K π A).unitMap r = sectorElem K π 1 (algebraMap K A r) := by rfl

end SectorSpaces

section TwoElemIdempotentMonoid

/-- Non-identity idempotent element $q \in \mathrm{WithOne}(\mathrm{PUnit}) = \{1, q\}$. -/
def idemTwoQ : WithOne PUnit := WithOne.coe PUnit.unit

/-- Definitional unfolding of `PaperLib.HopfGroup.idemTwoQ`. -/
theorem idemTwoQ_def : idemTwoQ = WithOne.coe PUnit.unit := by rfl

/-- The idempotent element `PaperLib.HopfGroup.idemTwoQ` is distinct from `1`. -/
theorem idemTwoQ_ne_one : idemTwoQ ≠ 1 := WithOne.coe_ne_one

/-- Idempotency relation `idemTwoQ * idemTwoQ = idemTwoQ` in `WithOne PUnit`. -/
@[simp, grind =]
theorem idemTwoQ_mul_idemTwoQ : idemTwoQ * idemTwoQ = idemTwoQ := by rfl

/-- Dichotomy showing `WithOne PUnit` consists exclusively of `1` and `PaperLib.HopfGroup.idemTwoQ`.
-/
theorem eq_one_or_eq_idemTwoQ : ∀ x : WithOne PUnit, x = 1 ∨ x = idemTwoQ := by
  intro x; cases x using WithOne.cases_on with
  | one => exact Or.inl rfl
  | coe _ => exact Or.inr rfl

end TwoElemIdempotentMonoid

section ComulCompat

variable {K : Type*} [CommRing K] {M₁ M₂ M₃ : Type*}
  [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
  [AddCommGroup M₃] [Module K M₃]

/-- Compatibility between comultiplications $\Delta_1, \Delta_2, \Delta_3$ and a bilinear map
$\mu : M_1 \to_K M_2 \to_K M_3$: $\Delta_3(\mu(a, b)) =
(\mu \otimes \mu)(\tau_{23}(\Delta_1(a) \otimes \Delta_2(b)))$. -/
def IsComulMulCompat (Δ₁ : M₁ →ₗ[K] M₁ ⊗[K] M₁) (Δ₂ : M₂ →ₗ[K] M₂ ⊗[K] M₂)
    (Δ₃ : M₃ →ₗ[K] M₃ ⊗[K] M₃) (μ : M₁ →ₗ[K] M₂ →ₗ[K] M₃) : Prop :=
  ∀ (a : M₁) (b : M₂),
    Δ₃ (μ a b) =
      TensorProduct.map (TensorProduct.lift μ) (TensorProduct.lift μ)
        (TensorProduct.tensorTensorTensorComm K M₁ M₁ M₂ M₂ (Δ₁ a ⊗ₜ[K] Δ₂ b))

/-- Definitional unfolding of `PaperLib.HopfGroup.IsComulMulCompat`. -/
theorem isComulMulCompat_def (Δ₁ : M₁ →ₗ[K] M₁ ⊗[K] M₁) (Δ₂ : M₂ →ₗ[K] M₂ ⊗[K] M₂)
    (Δ₃ : M₃ →ₗ[K] M₃ ⊗[K] M₃) (μ : M₁ →ₗ[K] M₂ →ₗ[K] M₃) :
    IsComulMulCompat Δ₁ Δ₂ Δ₃ μ = (∀ (a : M₁) (b : M₂), Δ₃ (μ a b) =
      TensorProduct.map (TensorProduct.lift μ) (TensorProduct.lift μ)
        (TensorProduct.tensorTensorTensorComm K M₁ M₁ M₂ M₂ (Δ₁ a ⊗ₜ[K] Δ₂ b))) := by rfl

/-- Equational characterization of `PaperLib.HopfGroup.IsComulMulCompat`. -/
@[grind =] theorem isComulMulCompat_iff (Δ₁ : M₁ →ₗ[K] M₁ ⊗[K] M₁)
    (Δ₂ : M₂ →ₗ[K] M₂ ⊗[K] M₂) (Δ₃ : M₃ →ₗ[K] M₃ ⊗[K] M₃) (μ : M₁ →ₗ[K] M₂ →ₗ[K] M₃) :
    IsComulMulCompat Δ₁ Δ₂ Δ₃ μ ↔ ∀ (a : M₁) (b : M₂), Δ₃ (μ a b) =
      TensorProduct.map (TensorProduct.lift μ) (TensorProduct.lift μ)
        (TensorProduct.tensorTensorTensorComm K M₁ M₁ M₂ M₂ (Δ₁ a ⊗ₜ[K] Δ₂ b)) := Iff.rfl

/-- For counital $K$-coalgebras $M_1, M_2, M_3$, `PaperLib.HopfGroup.IsComulMulCompat` is equivalent
to
$\Delta_3 \circ \widetilde{\mu} = (\widetilde{\mu} \otimes \widetilde{\mu}) \circ
\Delta_{M_1 \otimes M_2}$. -/
theorem isComulMulCompat_iff_map_comp_comul
    [Coalgebra K M₁] [Coalgebra K M₂] [Coalgebra K M₃] (μ : M₁ →ₗ[K] M₂ →ₗ[K] M₃) :
    IsComulMulCompat (Coalgebra.comul (R := K) (A := M₁))
        (Coalgebra.comul (R := K) (A := M₂)) (Coalgebra.comul (R := K) (A := M₃)) μ ↔
      TensorProduct.map (TensorProduct.lift μ) (TensorProduct.lift μ) ∘ₗ
          Coalgebra.comul (R := K) (A := M₁ ⊗[K] M₂) =
        Coalgebra.comul (R := K) (A := M₃) ∘ₗ TensorProduct.lift μ := by
  rw [isComulMulCompat_iff]
  constructor
  · intro h; refine TensorProduct.ext' fun a b ↦ ?_
    simp only [LinearMap.comp_apply, TensorProduct.comul_tmul, TensorProduct.lift.tmul,
      TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_eq]
    exact (h a b).symm
  · intro h a b; have hab := LinearMap.congr_fun h (a ⊗ₜ[K] b)
    simp only [LinearMap.comp_apply, TensorProduct.comul_tmul, TensorProduct.lift.tmul,
      TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_eq] at hab
    exact hab.symm

/-- Bridge: if `TensorProduct.lift μ` is a `CoalgHom` from $M_1 \otimes_K M_2$ to $M_3$, then
$\mu$ satisfies `PaperLib.HopfGroup.IsComulMulCompat` with respect to the coalgebra
comultiplications. -/
theorem isComulMulCompat_of_coalgHom [Coalgebra K M₁] [Coalgebra K M₂] [Coalgebra K M₃]
    {μ : M₁ →ₗ[K] M₂ →ₗ[K] M₃} (f : (M₁ ⊗[K] M₂) →ₗc[K] M₃)
    (hf : f.toLinearMap = TensorProduct.lift μ) :
    IsComulMulCompat (Coalgebra.comul (R := K) (A := M₁))
      (Coalgebra.comul (R := K) (A := M₂)) (Coalgebra.comul (R := K) (A := M₃)) μ := by
  rw [isComulMulCompat_iff_map_comp_comul, ← hf]; exact f.map_comp_comul

end ComulCompat

section SemiAndHopf

/-- Semi-Hopf group-algebra over a semigroup $\pi$: a Turaev group-algebra equipped with
coassociative comultiplications $\Delta_\varphi : A_\varphi \to_K A_\varphi \otimes_K A_\varphi$
compatible with the graded multiplication. -/
@[ext]
structure SemiHopfGroupAlgebra (K π : Type*) [CommRing K] [Semigroup π] (A : π → Type*)
    [∀ φ, AddCommGroup (A φ)] [∀ φ, Module K (A φ)] extends GroupAlgebra K π A where
  /-- Fiberwise comultiplication $\Delta_\varphi : A_\varphi \to_K A_\varphi \otimes_K A_\varphi$.
  -/
  comul : ∀ φ : π, A φ →ₗ[K] A φ ⊗[K] A φ
  /-- Coassociativity of each $\Delta_\varphi$. -/
  coassoc' : ∀ φ : π, InfinitesimalBialgebra.IsCoassociativeComul (comul φ)
  /-- Compatibility of $\Delta_{pq}$ with $\mu_{p,q}$. -/
  comul_mul' : ∀ p q : π, IsComulMulCompat (comul p) (comul q) (comul (p * q)) (mul p q)

section SemiAPI

variable {K π : Type*} [CommRing K] [Semigroup π] {A : π → Type*}
  [∀ φ, AddCommGroup (A φ)] [∀ φ, Module K (A φ)]

/-- Coassociativity of the fiberwise comultiplication in a
`PaperLib.HopfGroup.SemiHopfGroupAlgebra`. -/
theorem SemiHopfGroupAlgebra.coassoc (H : SemiHopfGroupAlgebra K π A) (φ : π) :
    InfinitesimalBialgebra.IsCoassociativeComul (H.comul φ) := H.coassoc' φ

/-- Compatibility between comultiplication and multiplication in a
`PaperLib.HopfGroup.SemiHopfGroupAlgebra`. -/
theorem SemiHopfGroupAlgebra.comul_mul (H : SemiHopfGroupAlgebra K π A) (p q : π) :
    IsComulMulCompat (H.comul p) (H.comul q) (H.comul (p * q)) (H.mul p q) := H.comul_mul' p q

end SemiAPI

/-- Unital semi-Hopf group-algebra over a monoid $\pi$: both a
`PaperLib.HopfGroup.UnitalGroupAlgebra`
and a `PaperLib.HopfGroup.SemiHopfGroupAlgebra` with $\Delta_1(\eta(1)) =
  \eta(1) \otimes_K \eta(1)$. -/
@[ext]
structure UnitalSemiHopfGroupAlgebra (K π : Type*) [CommRing K] [Monoid π] (A : π → Type*)
    [∀ φ, AddCommGroup (A φ)] [∀ φ, Module K (A φ)]
    extends UnitalGroupAlgebra K π A, SemiHopfGroupAlgebra K π A where
  /-- Compatibility of the unit map with the identity-grade comultiplication. -/
  comul_unitMap' : comul 1 (unitMap 1) = unitMap 1 ⊗ₜ[K] unitMap 1

/-- Forgetful projection to `PaperLib.HopfGroup.SemiHopfGroupAlgebra`. -/
add_decl_doc UnitalSemiHopfGroupAlgebra.toSemiHopfGroupAlgebra

@[simp, grind =] theorem UnitalSemiHopfGroupAlgebra.comul_unitMap_one {K π : Type*} [CommRing K]
    [Monoid π] {A : π → Type*} [∀ φ, AddCommGroup (A φ)] [∀ φ, Module K (A φ)]
    (H : UnitalSemiHopfGroupAlgebra K π A) :
    H.comul 1 (H.unitMap 1) = H.unitMap 1 ⊗ₜ[K] H.unitMap 1 := H.comul_unitMap'

/-- Turaev's Hopf group-algebra over a commutative ring $K$ and a group $\pi$. -/
@[ext]
structure HopfGroupAlgebra (K π : Type*) [CommRing K] [Group π] (A : π → Type*)
    [∀ φ, AddCommGroup (A φ)] [∀ φ, Module K (A φ)] [∀ φ, Coalgebra K (A φ)] where
  /-- Multiplication coalgebra morphism $A_p \otimes_K A_q \to_{\mathrm{coalg}} A_{pq}$. -/
  mulCoalgHom : ∀ p q : π, (A p ⊗[K] A q) →ₗc[K] A (p * q)
  /-- Unit coalgebra morphism $K \to_{\mathrm{coalg}} A_1$. -/
  unitCoalgHom : K →ₗc[K] A 1
  /-- Graded antipode map $S_\varphi : A_\varphi \to_K A_{\varphi^{-1}}$. -/
  antipode : ∀ φ : π, A φ →ₗ[K] A φ⁻¹
  /-- Graded associativity of `mulCoalgHom`. -/
  mul_assoc' : ∀ (p q t : π) (a : A p) (b : A q) (c : A t),
    gradeCongr (K := K) A (_root_.mul_assoc p q t)
        (mulCoalgHom (p * q) t (mulCoalgHom p q (a ⊗ₜ[K] b) ⊗ₜ[K] c)) =
      mulCoalgHom p (q * t) (a ⊗ₜ[K] mulCoalgHom q t (b ⊗ₜ[K] c))
  /-- Right unitality of `unitCoalgHom` with respect to `mulCoalgHom`. -/
  mul_one_unit' : ∀ (p : π) (a : A p),
    gradeCongr (K := K) A (mul_one p) (mulCoalgHom p 1 (a ⊗ₜ[K] unitCoalgHom 1)) = a
  /-- Left unitality of `unitCoalgHom` with respect to `mulCoalgHom`. -/
  one_unit_mul' : ∀ (p : π) (a : A p),
    gradeCongr (K := K) A (one_mul p) (mulCoalgHom 1 p (unitCoalgHom 1 ⊗ₜ[K] a)) = a
  /-- Left antipode identity $\mu_{\varphi^{-1}, \varphi} \circ (S_\varphi \otimes \mathrm{id})
  \circ \Delta_\varphi = \eta \circ \varepsilon_\varphi$. -/
  mul_antipode_left' : ∀ (φ : π) (a : A φ),
    gradeCongr (K := K) A (inv_mul_cancel φ)
        (mulCoalgHom φ⁻¹ φ ((antipode φ).rTensor (A φ) (Coalgebra.comul a))) =
      unitCoalgHom (Coalgebra.counit a)
  /-- Right antipode identity $\mu_{\varphi, \varphi^{-1}} \circ (\mathrm{id} \otimes S_\varphi)
  \circ \Delta_\varphi = \eta \circ \varepsilon_\varphi$. -/
  mul_antipode_right' : ∀ (φ : π) (a : A φ),
    gradeCongr (K := K) A (mul_inv_cancel φ)
        (mulCoalgHom φ φ⁻¹ ((antipode φ).lTensor (A φ) (Coalgebra.comul a))) =
      unitCoalgHom (Coalgebra.counit a)

namespace HopfGroupAlgebra

variable {K π : Type*} [CommRing K] [Group π] {A : π → Type*}
  [∀ φ, AddCommGroup (A φ)] [∀ φ, Module K (A φ)] [∀ φ, Coalgebra K (A φ)]

/-- Graded associativity for a `PaperLib.HopfGroup.HopfGroupAlgebra`. -/
theorem mul_assoc (H : HopfGroupAlgebra K π A) (p q t : π) (a : A p) (b : A q) (c : A t) :
    gradeCongr (K := K) A (_root_.mul_assoc p q t)
        (H.mulCoalgHom (p * q) t (H.mulCoalgHom p q (a ⊗ₜ[K] b) ⊗ₜ[K] c)) =
      H.mulCoalgHom p (q * t) (a ⊗ₜ[K] H.mulCoalgHom q t (b ⊗ₜ[K] c)) := H.mul_assoc' p q t a b c

/-- Right unitality for a `PaperLib.HopfGroup.HopfGroupAlgebra`. -/
theorem mul_one_unit (H : HopfGroupAlgebra K π A) (p : π) (a : A p) :
    gradeCongr (K := K) A (_root_.mul_one p) (H.mulCoalgHom p 1 (a ⊗ₜ[K] H.unitCoalgHom 1)) = a :=
  H.mul_one_unit' p a

/-- Left unitality for a `PaperLib.HopfGroup.HopfGroupAlgebra`. -/
theorem one_unit_mul (H : HopfGroupAlgebra K π A) (p : π) (a : A p) :
    gradeCongr (K := K) A (_root_.one_mul p) (H.mulCoalgHom 1 p (H.unitCoalgHom 1 ⊗ₜ[K] a)) = a :=
  H.one_unit_mul' p a

/-- Left antipode identity for a `PaperLib.HopfGroup.HopfGroupAlgebra`. -/
theorem mul_antipode_left (H : HopfGroupAlgebra K π A) (φ : π) (a : A φ) :
    gradeCongr (K := K) A (inv_mul_cancel φ)
        (H.mulCoalgHom φ⁻¹ φ ((H.antipode φ).rTensor (A φ) (Coalgebra.comul a))) =
      H.unitCoalgHom (Coalgebra.counit a) := H.mul_antipode_left' φ a

/-- Right antipode identity for a `PaperLib.HopfGroup.HopfGroupAlgebra`. -/
theorem mul_antipode_right (H : HopfGroupAlgebra K π A) (φ : π) (a : A φ) :
    gradeCongr (K := K) A (mul_inv_cancel φ)
        (H.mulCoalgHom φ φ⁻¹ ((H.antipode φ).lTensor (A φ) (Coalgebra.comul a))) =
      H.unitCoalgHom (Coalgebra.counit a) := H.mul_antipode_right' φ a

/-- Forgetful projection from a `PaperLib.HopfGroup.HopfGroupAlgebra` to a
`PaperLib.HopfGroup.UnitalSemiHopfGroupAlgebra`. -/
def toUnitalSemiHopfGroupAlgebra (H : HopfGroupAlgebra K π A) :
    UnitalSemiHopfGroupAlgebra K π A where
  mul p q := TensorProduct.curry (H.mulCoalgHom p q).toLinearMap
  mul_assoc' := H.mul_assoc'
  unitMap := H.unitCoalgHom.toLinearMap
  mul_one_unit' := H.mul_one_unit'
  one_unit_mul' := H.one_unit_mul'
  comul _ := Coalgebra.comul
  coassoc' _ := InfinitesimalBialgebra.isCoassociativeComul_comul
  comul_mul' p q :=
    isComulMulCompat_of_coalgHom (H.mulCoalgHom p q) (TensorProduct.ext' fun _ _ ↦ rfl)
  comul_unitMap' := by
    have h := (CoalgHomClass.map_comp_comul_apply (R := K) H.unitCoalgHom (1 : K)).symm
    simpa using h

@[simp, grind =] theorem toUnitalSemiHopfGroupAlgebra_mul (H : HopfGroupAlgebra K π A) (p q : π)
    (a : A p) (b : A q) :
    H.toUnitalSemiHopfGroupAlgebra.mul p q a b = H.mulCoalgHom p q (a ⊗ₜ[K] b) := by rfl

@[simp, grind =] theorem toUnitalSemiHopfGroupAlgebra_unitMap (H : HopfGroupAlgebra K π A) :
    H.toUnitalSemiHopfGroupAlgebra.unitMap = H.unitCoalgHom.toLinearMap := by rfl

@[simp, grind =] theorem toUnitalSemiHopfGroupAlgebra_comul (H : HopfGroupAlgebra K π A)
    (φ : π) : H.toUnitalSemiHopfGroupAlgebra.comul φ = Coalgebra.comul := by rfl

end HopfGroupAlgebra

/-- Constant Turaev Hopf group-algebra on `fun _ ↦ H` induced by any ordinary $K$-Hopf algebra
`H`. -/
noncomputable def constHopfGroupAlgebra (K π H : Type*) [CommRing K] [Group π]
    [Ring H] [HopfAlgebra K H] : HopfGroupAlgebra K π (fun _ ↦ H) where
  mulCoalgHom _ _ := Bialgebra.mulCoalgHom K H
  unitCoalgHom := (Bialgebra.unitBialgHom K H).toCoalgHom
  antipode _ := HopfAlgebra.antipode K
  mul_assoc' _ _ _ a b c := by simp [mul_assoc]
  mul_one_unit' p a := by
    change gradeCongr (K := K) (fun _ ↦ H) (mul_one p) (a * Bialgebra.unitBialgHom K H 1) = a
    simp
  one_unit_mul' p a := by
    change gradeCongr (K := K) (fun _ ↦ H) (one_mul p) (Bialgebra.unitBialgHom K H 1 * a) = a
    simp
  mul_antipode_left' φ a := by
    change gradeCongr (K := K) (fun _ ↦ H) (inv_mul_cancel φ)
        (LinearMap.mul' K H ((HopfAlgebra.antipode K).rTensor H (Coalgebra.comul a))) =
      Bialgebra.unitBialgHom K H (Coalgebra.counit a)
    simp; rfl
  mul_antipode_right' φ a := by
    change gradeCongr (K := K) (fun _ ↦ H) (mul_inv_cancel φ)
        (LinearMap.mul' K H ((HopfAlgebra.antipode K).lTensor H (Coalgebra.comul a))) =
      Bialgebra.unitBialgHom K H (Coalgebra.counit a)
    simp; rfl

section ConstHopfAPI

variable (K π H : Type*) [CommRing K] [Group π] [Ring H] [HopfAlgebra K H]

@[simp, grind =] theorem constHopfGroupAlgebra_mulCoalgHom_tmul (p q : π) (a b : H) :
    (constHopfGroupAlgebra K π H).mulCoalgHom p q (a ⊗ₜ[K] b) = a * b := by rfl

@[simp, grind =] theorem constHopfGroupAlgebra_unitCoalgHom_apply (r : K) :
    (constHopfGroupAlgebra K π H).unitCoalgHom r = algebraMap K H r := by rfl

@[simp, grind =] theorem constHopfGroupAlgebra_antipode (φ : π) :
    (constHopfGroupAlgebra K π H).antipode φ = HopfAlgebra.antipode K := by rfl

end ConstHopfAPI

end SemiAndHopf

section Witnesses

/-- Non-commutativity witness: for any commutative ring $K$ with $(2 : K) \neq 0$ and any group
$\pi$, the constant Hopf group-algebra on `HopfAlgebra.SweedlerFour K` is non-commutative at `g`
and `x`. -/
theorem constHopfGroupAlgebra_sweedlerFour_noncomm (K π : Type*) [CommRing K] [Group π]
    (h2 : (2 : K) ≠ 0) (p q : π) :
    (constHopfGroupAlgebra K π (HopfAlgebra.SweedlerFour K)).mulCoalgHom p q
        ((HopfAlgebra.SweedlerFour.g : HopfAlgebra.SweedlerFour K) ⊗ₜ[K]
          HopfAlgebra.SweedlerFour.x) ≠
      (constHopfGroupAlgebra K π (HopfAlgebra.SweedlerFour K)).mulCoalgHom q p
        ((HopfAlgebra.SweedlerFour.x : HopfAlgebra.SweedlerFour K) ⊗ₜ[K]
          HopfAlgebra.SweedlerFour.g) := by
  intro h
  simp only [constHopfGroupAlgebra_mulCoalgHom_tmul, HopfAlgebra.SweedlerFour.g_mul_x,
    HopfAlgebra.SweedlerFour.x_mul_g] at h
  have hcgx := congrArg HopfAlgebra.SweedlerFour.cgx h
  simp only [HopfAlgebra.SweedlerFour.gx_cgx, HopfAlgebra.SweedlerFour.neg_cgx] at hcgx
  exact h2 <| (one_add_one_eq_two.symm.trans (congrArg (· + (1 : K)) hcgx)).trans
    (neg_add_cancel 1)

/-- Non-cocommutativity witness: for any nontrivial commutative ring $K$ and any group $\pi$, the
constant Hopf group-algebra on `HopfAlgebra.SweedlerFour K` is non-cocommutative at `x`. -/
theorem constHopfGroupAlgebra_sweedlerFour_noncocomm (K π : Type*) [CommRing K] [Nontrivial K]
    [Group π] (φ : π) :
    TensorProduct.comm K (HopfAlgebra.SweedlerFour K) (HopfAlgebra.SweedlerFour K)
        ((constHopfGroupAlgebra K π
          (HopfAlgebra.SweedlerFour K)).toUnitalSemiHopfGroupAlgebra.comul φ
          (HopfAlgebra.SweedlerFour.x : HopfAlgebra.SweedlerFour K)) ≠
      (constHopfGroupAlgebra K π
        (HopfAlgebra.SweedlerFour K)).toUnitalSemiHopfGroupAlgebra.comul φ
        (HopfAlgebra.SweedlerFour.x : HopfAlgebra.SweedlerFour K) := by
  simpa using HopfAlgebra.SweedlerFour.comm_comul_x_ne_comul_x (R := K)

/-- Concrete $\mathbb{Z}$-valued non-commutative, non-cocommutative Hopf group-algebra witness over
`Multiplicative ℤ` realized by `constHopfGroupAlgebra ℤ (Multiplicative ℤ) (SweedlerFour ℤ)`. -/
theorem exists_nontrivial_noncomm_noncocomm_hopfGroupAlgebra :
    let H := constHopfGroupAlgebra ℤ (Multiplicative ℤ) (HopfAlgebra.SweedlerFour ℤ)
    H.mulCoalgHom (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
        (HopfAlgebra.SweedlerFour.g ⊗ₜ[ℤ] HopfAlgebra.SweedlerFour.x) ≠
      H.mulCoalgHom (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
        (HopfAlgebra.SweedlerFour.x ⊗ₜ[ℤ] HopfAlgebra.SweedlerFour.g) ∧
      TensorProduct.comm ℤ (HopfAlgebra.SweedlerFour ℤ) (HopfAlgebra.SweedlerFour ℤ)
          (H.toUnitalSemiHopfGroupAlgebra.comul (Multiplicative.ofAdd 1)
            HopfAlgebra.SweedlerFour.x) ≠
        H.toUnitalSemiHopfGroupAlgebra.comul (Multiplicative.ofAdd 1)
          HopfAlgebra.SweedlerFour.x :=
  ⟨constHopfGroupAlgebra_sweedlerFour_noncomm ℤ (Multiplicative ℤ) (by decide) _ _,
    constHopfGroupAlgebra_sweedlerFour_noncocomm ℤ (Multiplicative ℤ) _⟩

/-- Negative witness: the $\mathbb{Z}$-bilinear subtraction-coupled multiplication
`((a.1 - a.2) * b.1, 0)` on `ℤ × ℤ` fails `PaperLib.HopfGroup.IsGroupAlgebraMul`. -/
theorem not_isGroupAlgebraMul_subProj_int :
    let μ : ∀ _ _ : PUnit, (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
      fun _ _ ↦ LinearMap.mk₂ ℤ (fun a b : ℤ × ℤ ↦ ((a.1 - a.2) * b.1, 0))
        (fun a₁ a₂ b ↦ by ext <;> simp; ring)
        (fun c a b ↦ by ext <;> simp; ring)
        (fun a b₁ b₂ ↦ by ext <;> simp; ring)
        (fun c a b ↦ by ext <;> simp; ring)
    ¬ IsGroupAlgebraMul (K := ℤ) (π := PUnit) (fun _ ↦ ℤ × ℤ) μ := by
  intro μ h
  have hbad := h PUnit.unit PUnit.unit PUnit.unit (1, 0) (1, 1) (1, 0)
  have h1 : (1 : ℤ) = 0 := by simpa [μ] using congrArg Prod.fst hbad
  exact one_ne_zero h1

/-- Negative witness: over `WithOne PUnit`, the graded sign-flipped multiplication on `ℤ`
(`-mul` on `(1, idemTwoQ)` and `mul` elsewhere) fails `PaperLib.HopfGroup.IsGroupAlgebraMul`. -/
theorem not_isGroupAlgebraMul_gradedSign_int :
    let μ : ∀ _ _ : WithOne PUnit, ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ :=
      fun p q ↦ WithOne.recOneCoe
        (WithOne.recOneCoe (LinearMap.mul ℤ ℤ) (fun _ ↦ -LinearMap.mul ℤ ℤ) q)
        (fun _ ↦ LinearMap.mul ℤ ℤ) p
    ¬ IsGroupAlgebraMul (K := ℤ) (π := WithOne PUnit) (fun _ ↦ ℤ) μ := by
  intro μ h
  have hbad := h (1 : WithOne PUnit) (1 : WithOne PUnit) idemTwoQ (1 : ℤ) (1 : ℤ) (1 : ℤ)
  rw [gradeCongr_const] at hbad
  simp [μ, idemTwoQ] at hbad

end Witnesses

end PaperLib.HopfGroup
