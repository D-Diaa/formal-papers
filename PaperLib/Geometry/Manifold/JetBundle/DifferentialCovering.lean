module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Derivation.Basic

import Mathlib.Tactic.Ring

/-!
# Two-Component Conservation Laws, Differential Coverings, and Odd Derivations

Foundational differential-algebraic structures for multidimensional partial differential equations
in the Krasil'shchik–Vinogradov–Verbovetsky geometry of jet spaces:

- Two-component conservation laws (`TwoComponentConservationLaw`) for commuting derivations
  `D₁, D₂ : Derivation R A A`, trivial conservation laws (`IsTrivialConservationLaw`), and the
  closure of trivial conservation laws (`IsTrivialConservationLaw.isClosed`);
- Three-dimensional differential coverings (`DifferentialCovering3D`) lifting commuting total
  derivatives `D₁, D₂, D₃` along an algebra homomorphism `ι : A →ₐ[R] B`, and the compatibility
  of nonlocal towers induced by two-component conservation laws (`conservation_tower_commutes`);
- Evolutionary derivations (`EvolutionaryDerivation3D`), their Lie bracket (`bracket`),
  `τ`-shadows (`IsTauShadow`), and Bäcklund auto-transformations (`BacklundAutoTransformation`);
- Odd left and right derivations (`IsOddLeftDerivation`, `IsOddRightDerivation`) on
  `ℤ/2ℤ`-graded algebras, their even square derivations (`compSelf_leibniz`),
  and the Nijenhuis self-super-commutator criterion (`superCommutatorSelf_eq_zero_iff`).

## Main declarations

- `Manifold.TwoComponentConservationLaw`, `Manifold.IsTrivialConservationLaw`,
  `Manifold.IsTrivialConservationLaw.isClosed`.
- `Manifold.DifferentialCovering3D`, `Manifold.conservation_tower_commutes`,
  `Manifold.EvolutionaryDerivation3D`, `Manifold.EvolutionaryDerivation3D.bracket`,
  `Manifold.IsTauShadow`, `Manifold.BacklundAutoTransformation`.
- `Manifold.Z2GradedAlgebra`, `Manifold.IsOddLeftDerivation`, `Manifold.IsOddRightDerivation`,
  `Manifold.IsOddLeftDerivation.compSelf_leibniz`,
  `Manifold.IsOddRightDerivation.compSelf_leibniz`,
  `Manifold.superCommutatorSelf`, `Manifold.superCommutatorSelf_eq_zero_iff`.

## Notes

None.
-/

public section

namespace Manifold

universe u v w

/-! ### 1. Two-component conservation laws -/

section ConservationLaw

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

/-- A two-component conservation law for two derivations `D₁, D₂ : Derivation R A A` consists of
components `(X₁, X₂) ∈ A × A` satisfying the horizontal closure relation `D₁ X₂ = D₂ X₁`. -/
@[ext]
structure TwoComponentConservationLaw (D₁ D₂ : Derivation R A A) where
  /-- First component of the two-component conservation law. -/
  comp₁ : A
  /-- Second component of the two-component conservation law. -/
  comp₂ : A
  /-- Horizontal closure condition `D₁ X₂ = D₂ X₁`. -/
  closed : D₁ comp₂ = D₂ comp₁

namespace TwoComponentConservationLaw

variable {D₁ D₂ : Derivation R A A}

/-- Zero conservation law `(0, 0)`. -/
def zero (D₁ D₂ : Derivation R A A) : TwoComponentConservationLaw D₁ D₂ where
  comp₁ := 0
  comp₂ := 0
  closed := by simp

/-- Zero two-component conservation law `(0, 0)`. -/
instance : Zero (TwoComponentConservationLaw D₁ D₂) := ⟨zero D₁ D₂⟩

@[simp] lemma zero_comp₁ : (0 : TwoComponentConservationLaw D₁ D₂).comp₁ = 0 := by
  change (zero D₁ D₂).comp₁ = 0; unfold zero; rfl

@[simp] lemma zero_comp₂ : (0 : TwoComponentConservationLaw D₁ D₂).comp₂ = 0 := by
  change (zero D₁ D₂).comp₂ = 0; unfold zero; rfl

/-- Sum of two conservation laws. -/
def add (ω₁ ω₂ : TwoComponentConservationLaw D₁ D₂) : TwoComponentConservationLaw D₁ D₂ where
  comp₁ := ω₁.comp₁ + ω₂.comp₁
  comp₂ := ω₁.comp₂ + ω₂.comp₂
  closed := by simp [ω₁.closed, ω₂.closed]

/-- Pointwise addition of two-component conservation laws. -/
instance : Add (TwoComponentConservationLaw D₁ D₂) := ⟨add⟩

@[simp] lemma add_comp₁ (ω₁ ω₂ : TwoComponentConservationLaw D₁ D₂) :
    (ω₁ + ω₂).comp₁ = ω₁.comp₁ + ω₂.comp₁ := by
  change (add ω₁ ω₂).comp₁ = _; unfold add; rfl

@[simp] lemma add_comp₂ (ω₁ ω₂ : TwoComponentConservationLaw D₁ D₂) :
    (ω₁ + ω₂).comp₂ = ω₁.comp₂ + ω₂.comp₂ := by
  change (add ω₁ ω₂).comp₂ = _; unfold add; rfl

/-- Scalar multiple of a conservation law by `c : R`. -/
def smul (c : R) (ω : TwoComponentConservationLaw D₁ D₂) : TwoComponentConservationLaw D₁ D₂ where
  comp₁ := c • ω.comp₁
  comp₂ := c • ω.comp₂
  closed := by simp [ω.closed]

/-- Scalar multiplication on two-component conservation laws. -/
instance : SMul R (TwoComponentConservationLaw D₁ D₂) := ⟨smul⟩

@[simp] lemma smul_comp₁ (c : R) (ω : TwoComponentConservationLaw D₁ D₂) :
    (c • ω).comp₁ = c • ω.comp₁ := by
  change (smul c ω).comp₁ = _; unfold smul; rfl

@[simp] lemma smul_comp₂ (c : R) (ω : TwoComponentConservationLaw D₁ D₂) :
    (c • ω).comp₂ = c • ω.comp₂ := by
  change (smul c ω).comp₂ = _; unfold smul; rfl

end TwoComponentConservationLaw

/-- A pair `(X₁, X₂) ∈ A × A` is a trivial two-component conservation law for `(D₁, D₂)` if there
exists a potential `Y : A` with `D₁ Y = X₁` and `D₂ Y = X₂`. -/
def IsTrivialConservationLaw (D₁ D₂ : Derivation R A A) (X₁ X₂ : A) : Prop :=
  ∃ Y : A, D₁ Y = X₁ ∧ D₂ Y = X₂

/-- Every trivial conservation law for commuting derivations is horizontally closed. -/
theorem IsTrivialConservationLaw.isClosed {D₁ D₂ : Derivation R A A}
    (hcomm : ∀ a : A, D₁ (D₂ a) = D₂ (D₁ a)) {X₁ X₂ : A}
    (htriv : IsTrivialConservationLaw D₁ D₂ X₁ X₂) : D₁ X₂ = D₂ X₁ := by
  rcases htriv with ⟨Y, h₁, h₂⟩
  rw [← h₂, ← h₁, hcomm Y]

/-- Construct a conservation law from a potential `Y : A` when `D₁` and `D₂` commute. -/
def TwoComponentConservationLaw.ofPotential {D₁ D₂ : Derivation R A A}
    (hcomm : ∀ a : A, D₁ (D₂ a) = D₂ (D₁ a)) (Y : A) : TwoComponentConservationLaw D₁ D₂ where
  comp₁ := D₁ Y
  comp₂ := D₂ Y
  closed := hcomm Y

@[simp] lemma TwoComponentConservationLaw.ofPotential_comp₁ {D₁ D₂ : Derivation R A A}
    (hcomm : ∀ a : A, D₁ (D₂ a) = D₂ (D₁ a)) (Y : A) :
    (TwoComponentConservationLaw.ofPotential hcomm Y).comp₁ = D₁ Y := by
  unfold TwoComponentConservationLaw.ofPotential; rfl

@[simp] lemma TwoComponentConservationLaw.ofPotential_comp₂ {D₁ D₂ : Derivation R A A}
    (hcomm : ∀ a : A, D₁ (D₂ a) = D₂ (D₁ a)) (Y : A) :
    (TwoComponentConservationLaw.ofPotential hcomm Y).comp₂ = D₂ Y := by
  unfold TwoComponentConservationLaw.ofPotential; rfl

end ConservationLaw

/-! ### 2. Differential coverings, evolutionary derivations, shadows, and Bäcklund maps -/

section Covering3D

variable {R : Type u} {A : Type v} {B : Type w}
  [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- A differential covering over a `3`-dimensional differential algebra `(A, D₁, D₂, D₃)` consists
of an algebra homomorphism `ι : A →ₐ[R] B` and pairwise-commuting derivations
`liftD₁, liftD₂, liftD₃ : Derivation R B B` extending `D₁, D₂, D₃` along `ι`. -/
structure DifferentialCovering3D (D₁ D₂ D₃ : Derivation R A A) (ι : A →ₐ[R] B) where
  /-- First lifted total derivative. -/
  liftD₁ : Derivation R B B
  /-- Second lifted total derivative. -/
  liftD₂ : Derivation R B B
  /-- Third lifted total derivative. -/
  liftD₃ : Derivation R B B
  /-- Compatibility of `liftD₁` with `D₁` along `ι`. -/
  liftD₁_ι : ∀ a : A, liftD₁ (ι a) = ι (D₁ a)
  /-- Compatibility of `liftD₂` with `D₂` along `ι`. -/
  liftD₂_ι : ∀ a : A, liftD₂ (ι a) = ι (D₂ a)
  /-- Compatibility of `liftD₃` with `D₃` along `ι`. -/
  liftD₃_ι : ∀ a : A, liftD₃ (ι a) = ι (D₃ a)
  /-- Pairwise commutativity `[liftD₁, liftD₂] = 0`. -/
  comm₁₂ : ∀ b : B, liftD₁ (liftD₂ b) = liftD₂ (liftD₁ b)
  /-- Pairwise commutativity `[liftD₁, liftD₃] = 0`. -/
  comm₁₃ : ∀ b : B, liftD₁ (liftD₃ b) = liftD₃ (liftD₁ b)
  /-- Pairwise commutativity `[liftD₂, liftD₃] = 0`. -/
  comm₂₃ : ∀ b : B, liftD₂ (liftD₃ b) = liftD₃ (liftD₂ b)

/-- The identity differential covering of `(A, D₁, D₂, D₃)` over itself. -/
def DifferentialCovering3D.id {D₁ D₂ D₃ : Derivation R A A}
    (h₁₂ : ∀ a : A, D₁ (D₂ a) = D₂ (D₁ a))
    (h₁₃ : ∀ a : A, D₁ (D₃ a) = D₃ (D₁ a))
    (h₂₃ : ∀ a : A, D₂ (D₃ a) = D₃ (D₂ a)) :
    DifferentialCovering3D D₁ D₂ D₃ (AlgHom.id R A) where
  liftD₁ := D₁
  liftD₂ := D₂
  liftD₃ := D₃
  liftD₁_ι _ := rfl
  liftD₂_ι _ := rfl
  liftD₃_ι _ := rfl
  comm₁₂ := h₁₂
  comm₁₃ := h₁₃
  comm₂₃ := h₂₃

/-- Iterated application of a derivation `D : Derivation R A A`. -/
def iterateDeriv (D : Derivation R A A) (n : ℕ) (a : A) : A :=
  (D^[n]) a

@[simp] lemma iterateDeriv_zero (D : Derivation R A A) (a : A) :
    iterateDeriv D 0 a = a := by
  unfold iterateDeriv; rfl

@[simp] lemma iterateDeriv_succ (D : Derivation R A A) (n : ℕ) (a : A) :
    iterateDeriv D (n + 1) a = D (iterateDeriv D n a) := by
  unfold iterateDeriv; exact Function.iterate_succ_apply' D n a

lemma iterateDeriv_comm {D D' : Derivation R A A}
    (hcomm : ∀ a : A, D (D' a) = D' (D a)) (n : ℕ) (a : A) :
    D (iterateDeriv D' n a) = iterateDeriv D' n (D a) := by
  induction n with
  | zero => simp only [iterateDeriv_zero]
  | succ n ih =>
    simp only [iterateDeriv_succ]
    rw [hcomm, ih]

/-- Compatibility relations on nonlocal tower coordinates `w : ℕ → B` induced by a two-component
conservation law `(X₁, X₂)` for `(D₁, D₂)` in a `3`-dimensional differential algebra:
`liftD₁(w n) = ι (D₃^n X₁)`, `liftD₂(w n) = ι (D₃^n X₂)`, and `liftD₃(w n) = w (n + 1)`.
Under horizontal closure `D₁ X₂ = D₂ X₁` and pairwise commutativity of `D₁, D₂, D₃`, all mixed
second derivatives of every nonlocal coordinate `w n` commute. -/
theorem conservation_tower_commutes {D₁ D₂ D₃ : Derivation R A A}
    (h₁₃ : ∀ a : A, D₁ (D₃ a) = D₃ (D₁ a))
    (h₂₃ : ∀ a : A, D₂ (D₃ a) = D₃ (D₂ a))
    {ι : A →ₐ[R] B} {liftD₁ liftD₂ liftD₃ : Derivation R B B}
    (hι₁ : ∀ a : A, liftD₁ (ι a) = ι (D₁ a))
    (hι₂ : ∀ a : A, liftD₂ (ι a) = ι (D₂ a))
    (hι₃ : ∀ a : A, liftD₃ (ι a) = ι (D₃ a))
    (ω : TwoComponentConservationLaw D₁ D₂)
    (w : ℕ → B)
    (hw₁ : ∀ n : ℕ, liftD₁ (w n) = ι (iterateDeriv D₃ n ω.comp₁))
    (hw₂ : ∀ n : ℕ, liftD₂ (w n) = ι (iterateDeriv D₃ n ω.comp₂))
    (hw₃ : ∀ n : ℕ, liftD₃ (w n) = w (n + 1)) (n : ℕ) :
    liftD₁ (liftD₂ (w n)) = liftD₂ (liftD₁ (w n)) ∧
      liftD₁ (liftD₃ (w n)) = liftD₃ (liftD₁ (w n)) ∧
      liftD₂ (liftD₃ (w n)) = liftD₃ (liftD₂ (w n)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hw₂ n, hι₁, hw₁ n, hι₂]
    congr 1
    rw [iterateDeriv_comm h₁₃ n ω.comp₂, iterateDeriv_comm h₂₃ n ω.comp₁, ω.closed]
  · rw [hw₃ n, hw₁ (n + 1), hw₁ n, hι₃, iterateDeriv_succ]
  · rw [hw₃ n, hw₂ (n + 1), hw₂ n, hι₃, iterateDeriv_succ]

/-- An evolutionary derivation on `(A, D₁, D₂, D₃)` is a derivation `E : Derivation R A A`
commuting with the three total derivatives `D₁, D₂, D₃`. -/
structure EvolutionaryDerivation3D (D₁ D₂ D₃ : Derivation R A A) where
  /-- Underlying `R`-derivation on `A`. -/
  toDerivation : Derivation R A A
  /-- Commutation with `D₁`. -/
  comm₁ : ∀ a : A, toDerivation (D₁ a) = D₁ (toDerivation a)
  /-- Commutation with `D₂`. -/
  comm₂ : ∀ a : A, toDerivation (D₂ a) = D₂ (toDerivation a)
  /-- Commutation with `D₃`. -/
  comm₃ : ∀ a : A, toDerivation (D₃ a) = D₃ (toDerivation a)

namespace EvolutionaryDerivation3D

variable {D₁ D₂ D₃ : Derivation R A A}

/-- The commutator `[E₁, E₂] = E₁ ∘ E₂ - E₂ ∘ E₁` of two `R`-derivations on a commutative algebra
`A` as an `R`-derivation. -/
def derivBracket (d₁ d₂ : Derivation R A A) : Derivation R A A where
  toFun a := d₁ (d₂ a) - d₂ (d₁ a)
  map_add' a b := by simp only [map_add]; ring
  map_smul' r a := by simp only [Derivation.map_smul, RingHom.id_apply, smul_sub]
  leibniz' a b := by
    change d₁ (d₂ (a * b)) - d₂ (d₁ (a * b)) =
      a • (d₁ (d₂ b) - d₂ (d₁ b)) + b • (d₁ (d₂ a) - d₂ (d₁ a))
    simp only [Derivation.leibniz, map_add, smul_eq_mul]
    ring
  map_one_eq_zero' := by simp

@[simp] lemma derivBracket_apply (d₁ d₂ : Derivation R A A) (a : A) :
    derivBracket d₁ d₂ a = d₁ (d₂ a) - d₂ (d₁ a) := by
  unfold derivBracket; rfl

/-- The Jacobi Lie bracket `[E₁, E₂]` of two evolutionary derivations is again an evolutionary
derivation commuting with `D₁, D₂, D₃`. -/
def bracket (E₁ E₂ : EvolutionaryDerivation3D D₁ D₂ D₃) :
    EvolutionaryDerivation3D D₁ D₂ D₃ where
  toDerivation := derivBracket E₁.toDerivation E₂.toDerivation
  comm₁ a := by
    simp only [derivBracket_apply, E₁.comm₁, E₂.comm₁, map_sub]
  comm₂ a := by
    simp only [derivBracket_apply, E₁.comm₂, E₂.comm₂, map_sub]
  comm₃ a := by
    simp only [derivBracket_apply, E₁.comm₃, E₂.comm₃, map_sub]

@[simp] lemma bracket_apply (E₁ E₂ : EvolutionaryDerivation3D D₁ D₂ D₃) (a : A) :
    (bracket E₁ E₂).toDerivation a =
      E₁.toDerivation (E₂.toDerivation a) - E₂.toDerivation (E₁.toDerivation a) := by
  unfold bracket; simp only [derivBracket_apply]

end EvolutionaryDerivation3D

/-- A `τ`-shadow over a differential covering `cov : DifferentialCovering3D D₁ D₂ D₃ ι` is an
`R`-linear map `S : A →ₗ[R] B` intertwining the base total derivatives `D₁, D₂, D₃` with the
lifted total derivatives `cov.liftD₁, cov.liftD₂, cov.liftD₃`. -/
structure IsTauShadow {D₁ D₂ D₃ : Derivation R A A} {ι : A →ₐ[R] B}
    (cov : DifferentialCovering3D D₁ D₂ D₃ ι) (S : A →ₗ[R] B) : Prop where
  /-- Intertwining with `D₁` and `liftD₁`. -/
  intertwine₁ : ∀ a : A, cov.liftD₁ (S a) = S (D₁ a)
  /-- Intertwining with `D₂` and `liftD₂`. -/
  intertwine₂ : ∀ a : A, cov.liftD₂ (S a) = S (D₂ a)
  /-- Intertwining with `D₃` and `liftD₃`. -/
  intertwine₃ : ∀ a : A, cov.liftD₃ (S a) = S (D₃ a)

/-- A Bäcklund auto-transformation between two differential algebras `(A, D₁, D₂, D₃)` and
`(A', D'₁, D'₂, D'₃)` mediated by a covering algebra `W` with two coverings `cov` and `cov'`. -/
structure BacklundAutoTransformation {A' : Type*} [CommRing A'] [Algebra R A']
    (D₁ D₂ D₃ : Derivation R A A) (D'₁ D'₂ D'₃ : Derivation R A' A')
    (ι : A →ₐ[R] B) (ι' : A' →ₐ[R] B) where
  /-- Left differential covering `W → A`. -/
  leftCovering : DifferentialCovering3D D₁ D₂ D₃ ι
  /-- Right differential covering `W → A'`. -/
  rightCovering : DifferentialCovering3D D'₁ D'₂ D'₃ ι'
  /-- Shared total derivatives on `W`. -/
  same₁ : leftCovering.liftD₁ = rightCovering.liftD₁
  /-- Shared second total derivative on `W`. -/
  same₂ : leftCovering.liftD₂ = rightCovering.liftD₂
  /-- Shared third total derivative on `W`. -/
  same₃ : leftCovering.liftD₃ = rightCovering.liftD₃

end Covering3D

/-! ### 3. Odd derivations on `ℤ/2ℤ`-graded algebras and Nijenhuis self-commutators -/

section OddDerivations

section
variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A]

/-- A `ℤ/2ℤ`-graded algebra structure on `A` over `R` specified by homogeneous submodules
`grade 0` (even) and `grade 1` (odd). -/
structure Z2GradedAlgebra where
  /-- Homogeneous submodules indexed by `ZMod 2`. -/
  grade : ZMod 2 → Submodule R A
  /-- Unit belongs to the even component. -/
  one_mem : (1 : A) ∈ grade 0
  /-- Multiplication adds degrees modulo `2`. -/
  mul_mem : ∀ {i j : ZMod 2} {a b : A}, a ∈ grade i → b ∈ grade j → a * b ∈ grade (i + j)
end

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-- An odd left `R`-derivation on a `ℤ/2ℤ`-graded algebra shifts degree by `1` and satisfies the
left graded Leibniz rule `σ (a * b) = σ a * b + (-1)^i • (a * σ b)` for `a ∈ grade i`. -/
structure IsOddLeftDerivation (G : Z2GradedAlgebra R A) (σ : A →ₗ[R] A) : Prop where
  /-- Shifts homogeneous degree by `1`. -/
  shifts_grade : ∀ {i : ZMod 2} {a : A}, a ∈ G.grade i → σ a ∈ G.grade (i + 1)
  /-- Left graded Leibniz rule on homogeneous elements. -/
  leibniz_graded : ∀ {i : ZMod 2} {a b : A}, a ∈ G.grade i →
    σ (a * b) = σ a * b + ((-1 : R) ^ i.val) • (a * σ b)

/-- An odd right `R`-derivation on a `ℤ/2ℤ`-graded algebra shifts degree by `1` and satisfies the
right graded Leibniz rule `σ (a * b) = a * σ b + (-1)^j • (σ a * b)` for `b ∈ grade j`. -/
structure IsOddRightDerivation (G : Z2GradedAlgebra R A) (σ : A →ₗ[R] A) : Prop where
  /-- Shifts homogeneous degree by `1`. -/
  shifts_grade : ∀ {i : ZMod 2} {a : A}, a ∈ G.grade i → σ a ∈ G.grade (i + 1)
  /-- Right graded Leibniz rule on homogeneous elements. -/
  leibniz_graded : ∀ {j : ZMod 2} {a b : A}, b ∈ G.grade j →
    σ (a * b) = a * σ b + ((-1 : R) ^ j.val) • (σ a * b)

/-- The self-super-commutator `[σ, σ] = 2 • (σ ∘ₗ σ)` of an odd derivation `σ : A →ₗ[R] A`. -/
def superCommutatorSelf (σ : A →ₗ[R] A) : A →ₗ[R] A :=
  (2 : R) • (σ.comp σ)

@[simp] lemma superCommutatorSelf_apply (σ : A →ₗ[R] A) (a : A) :
    superCommutatorSelf σ a = (2 : R) • σ (σ a) := by
  unfold superCommutatorSelf; rfl

private lemma zmod2_val_eq (i : ZMod 2) : i.val = 0 ∨ i.val = 1 := by
  revert i; decide

private lemma zmod2_val_add_one (i : ZMod 2) :
    (i + 1).val = if i.val = 0 then 1 else 0 := by
  revert i; decide

private lemma zmod2_sign_add_cancel (i : ZMod 2) :
    ((-1 : R) ^ (i + 1).val) + ((-1 : R) ^ i.val) = 0 := by
  rw [zmod2_val_add_one]
  rcases zmod2_val_eq i with h | h <;> simp [h]

private lemma zmod2_neg_one_pow_two_mul (i : ZMod 2) :
    ((-1 : R) ^ (i.val + i.val)) = 1 := by
  rcases zmod2_val_eq i with h | h <;> simp [h]

/-- The square `σ ∘ₗ σ` of an odd left derivation is an even derivation satisfying the ordinary
ungraded Leibniz rule `(σ ∘ₗ σ) (a * b) = (σ ∘ₗ σ) a * b + a * (σ ∘ₗ σ) b`. -/
theorem IsOddLeftDerivation.compSelf_leibniz {G : Z2GradedAlgebra R A} {σ : A →ₗ[R] A}
    (hσ : IsOddLeftDerivation G σ) {i : ZMod 2} {a b : A} (ha : a ∈ G.grade i) :
    (σ.comp σ) (a * b) = (σ.comp σ) a * b + a * (σ.comp σ) b := by
  simp only [LinearMap.comp_apply]
  rw [hσ.leibniz_graded ha, map_add, map_smul, hσ.leibniz_graded (hσ.shifts_grade ha),
    hσ.leibniz_graded ha]
  have h1 : ((-1 : R) ^ i.val) • (σ a * σ b + ((-1 : R) ^ i.val) • (a * σ (σ b))) =
      ((-1 : R) ^ i.val) • (σ a * σ b) + a * σ (σ b) := by
    rw [smul_add, smul_smul, ← pow_add, zmod2_neg_one_pow_two_mul, one_smul]
  rw [h1, ← add_assoc]
  congr 1
  rw [add_assoc]
  have hzero : ((-1 : R) ^ (i + 1).val) • (σ a * σ b) +
      ((-1 : R) ^ i.val) • (σ a * σ b) = 0 := by
    rw [← add_smul, zmod2_sign_add_cancel, zero_smul]
  rw [hzero, add_zero]

/-- The square `σ ∘ₗ σ` of an odd right derivation is an even derivation satisfying the ordinary
ungraded Leibniz rule `(σ ∘ₗ σ) (a * b) = (σ ∘ₗ σ) a * b + a * (σ ∘ₗ σ) b`. -/
theorem IsOddRightDerivation.compSelf_leibniz {G : Z2GradedAlgebra R A} {σ : A →ₗ[R] A}
    (hσ : IsOddRightDerivation G σ) {j : ZMod 2} {a b : A} (hb : b ∈ G.grade j) :
    (σ.comp σ) (a * b) = (σ.comp σ) a * b + a * (σ.comp σ) b := by
  simp only [LinearMap.comp_apply]
  rw [hσ.leibniz_graded hb, map_add, map_smul, hσ.leibniz_graded (hσ.shifts_grade hb),
    hσ.leibniz_graded hb]
  have h1 : ((-1 : R) ^ j.val) • (σ a * σ b + ((-1 : R) ^ j.val) • (σ (σ a) * b)) =
      ((-1 : R) ^ j.val) • (σ a * σ b) + σ (σ a) * b := by
    rw [smul_add, smul_smul, ← pow_add, zmod2_neg_one_pow_two_mul, one_smul]
  rw [h1]
  have hzero : ((-1 : R) ^ (j + 1).val) • (σ a * σ b) +
      ((-1 : R) ^ j.val) • (σ a * σ b) = 0 := by
    rw [← add_smul, zmod2_sign_add_cancel, zero_smul]
  calc a * σ (σ b) + ((-1 : R) ^ (j + 1).val) • (σ a * σ b) +
        (((-1 : R) ^ j.val) • (σ a * σ b) + σ (σ a) * b)
      = σ (σ a) * b + a * σ (σ b) +
          (((-1 : R) ^ (j + 1).val) • (σ a * σ b) + ((-1 : R) ^ j.val) • (σ a * σ b)) := by
        abel
    _ = σ (σ a) * b + a * σ (σ b) := by rw [hzero, add_zero]

/-- Over a ring where `2 ≠ 0` and scalar multiplication by `R` on `A` is torsion-free, the
self-super-commutator `[σ, σ] = 2 • (σ ∘ₗ σ)` vanishes if and only if `σ ∘ₗ σ = 0`. -/
theorem superCommutatorSelf_eq_zero_iff [IsCancelMulZero R] [Module.IsTorsionFree R A]
    [NeZero (2 : R)] (σ : A →ₗ[R] A) :
    superCommutatorSelf σ = 0 ↔ ∀ a : A, σ (σ a) = 0 := by
  constructor
  · intro h a
    have ha : (2 : R) • σ (σ a) = 0 := by
      simpa [superCommutatorSelf_apply] using LinearMap.congr_fun h a
    exact (smul_eq_zero.mp ha).resolve_left (NeZero.ne (2 : R))
  · intro h
    ext a
    simp [superCommutatorSelf_apply, h a]

end OddDerivations

/-! ### 4. Concrete non-degenerate instantiations -/

section ConcreteWitnesses

open MvPolynomial

/-- Polynomial `3`-dimensional differential algebra `MvPolynomial (Fin 3) ℚ` with coordinate
partial derivations `∂/∂x₀, ∂/∂x₁, ∂/∂x₂`. -/
noncomputable def polyPartialDeriv3 (i : Fin 3) :
    Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) :=
  MvPolynomial.pderiv i

@[simp] lemma polyPartialDeriv3_apply (i : Fin 3) (f : MvPolynomial (Fin 3) ℚ) :
    polyPartialDeriv3 i f = MvPolynomial.pderiv i f := by
  unfold polyPartialDeriv3; rfl

lemma polyPartialDeriv3_comm (i j : Fin 3) (f : MvPolynomial (Fin 3) ℚ) :
    polyPartialDeriv3 i (polyPartialDeriv3 j f) = polyPartialDeriv3 j (polyPartialDeriv3 i f) := by
  simp only [polyPartialDeriv3_apply, MvPolynomial.pderiv_comm]

/-- Non-trivial two-component conservation law `(X₀, X₁) = (x₁, x₀)` for `(∂₀, ∂₁)` on
`MvPolynomial (Fin 3) ℚ`, realized by the potential `Y = x₀ * x₁`. -/
noncomputable def polyWitnessConservationLaw :
    TwoComponentConservationLaw (polyPartialDeriv3 0) (polyPartialDeriv3 1) :=
  TwoComponentConservationLaw.ofPotential (polyPartialDeriv3_comm 0 1)
    (MvPolynomial.X 0 * MvPolynomial.X 1)

/-- The identity differential covering of `(MvPolynomial (Fin 3) ℚ, ∂₀, ∂₁, ∂₂)` over itself. -/
noncomputable def polyIdentityCovering3D :
    DifferentialCovering3D (polyPartialDeriv3 0) (polyPartialDeriv3 1) (polyPartialDeriv3 2)
      (AlgHom.id ℚ (MvPolynomial (Fin 3) ℚ)) :=
  DifferentialCovering3D.id (polyPartialDeriv3_comm 0 1) (polyPartialDeriv3_comm 0 2)
    (polyPartialDeriv3_comm 1 2)

/-- The identity Bäcklund auto-transformation of `(MvPolynomial (Fin 3) ℚ, ∂₀, ∂₁, ∂₂)`. -/
noncomputable def polyIdentityBacklund3D :
    BacklundAutoTransformation (polyPartialDeriv3 0) (polyPartialDeriv3 1) (polyPartialDeriv3 2)
      (polyPartialDeriv3 0) (polyPartialDeriv3 1) (polyPartialDeriv3 2)
      (AlgHom.id ℚ (MvPolynomial (Fin 3) ℚ)) (AlgHom.id ℚ (MvPolynomial (Fin 3) ℚ)) where
  leftCovering := polyIdentityCovering3D
  rightCovering := polyIdentityCovering3D
  same₁ := rfl
  same₂ := rfl
  same₃ := rfl

end ConcreteWitnesses

end Manifold
