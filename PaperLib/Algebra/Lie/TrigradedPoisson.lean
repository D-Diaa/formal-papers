module

public import PaperLib.Algebra.Lie.SubalgebraCommutant
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Prod
import TauCeti.Algebra.Lie.Sl2.Basic

/-!
# Trigraded Lie Splittings and Multihomogeneous Poisson Bracket Shifts

Let `R` be a commutative ring and `L` a Lie algebra over `R` equipped with a direct-sum
decomposition `L = L₁ ⊕ L₂ ⊕ L₃` (`LieAlgebra.IsTrigradedSplitting`) satisfying:
`[L₁, L₁] ≤ L₁`, `[L₂, L₂] ≤ L₂`, `[L₁, L₂] = 0`, `[L₁, L₃] ≤ L₃`, `[L₂, L₃] ≤ L₃`, and
`[L₃, L₃] ≤ L₁ ⊔ L₂`.

This module develops:
1. `LieAlgebra.IsTrigradedSplitting`: the Lie-algebraic splitting predicate.
2. `SymmetricAlgebra.tridegreeSubmodule`: the `(i₁, i₂, i₃)`-multihomogeneous submodule
   `S₁^{i₁} * S₂^{i₂} * S₃^{i₃}` inside `SymmetricAlgebra R L`, its multiplicative grading and
   spanning properties, and its correspondence under an adapted basis `b : Basis (σ₁ ⊕ σ₂ ⊕ σ₃) R L`
   with multidegree monomials in `MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R`.
3. `LieAlgebra.IsTridegreeShift` and `LieAlgebra.tridegreeShiftFinset`: additive (subtraction-free)
   characterization and finite computable index set of the four admissible tridegree shifts
   `(i₁+j₁-1, i₂+j₂, i₃+j₃)`, `(i₁+j₁, i₂+j₂-1, i₃+j₃)`, `(i₁+j₁+1, i₂+j₂, i₃+j₃-2)`, and
   `(i₁+j₁, i₂+j₂+1, i₃+j₃-2)`.
4. `SymmetricAlgebra.liePoissonBracket_mem_tridegreeShift`: the general tridegree bracket shift
   theorem for `{p, q}` under `liePoissonBracket`, together with its one-sided specializations
   when `[L₃, L₃] ≤ L₁` or `[L₃, L₃] ≤ L₂`, coordinate polynomial versions
   (`Module.Basis.liePoissonBracket_mem_tridegreeShift`), and `[Nontrivial R]` positive/sharpness
   witnesses on `R × sl (Fin 2) R`.

## Main declarations

- `LieAlgebra.IsTrigradedSplitting`, `SymmetricAlgebra.tridegreeSubmodule`,
  `SymmetricAlgebra.mul_mem_tridegreeSubmodule`, `SymmetricAlgebra.iSup_tridegreeSubmodule_eq_top`.
- `LieAlgebra.IsTridegreeShift`, `LieAlgebra.tridegreeShiftFinset`,
  `LieAlgebra.mem_tridegreeShiftFinset_iff`.
- `SymmetricAlgebra.liePoissonBracket_mem_tridegreeShift`,
  `SymmetricAlgebra.liePoissonBracket_mem_tridegreeShift_left`,
  `SymmetricAlgebra.liePoissonBracket_mem_tridegreeShift_right`.
- `MvPolynomial.tridegreeSubmodule`, `Module.Basis.map_tridegreeSubmodule_equivMvPolynomial`,
  `Module.Basis.liePoissonBracket_mem_tridegreeShift`.
- `LieAlgebra.isTrigradedSplitting_prod_slFinTwo`,
  `SymmetricAlgebra.not_liePoissonBracket_mem_tridegreeShift_right_of_prod_slFinTwo`.
-/

public section

namespace LieAlgebra

section Splitting

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A Lie algebra `L` over `R` admits a **trigraded splitting** `(L₁, L₂, L₃)` if `L₁, L₂` are
commuting Lie subalgebras with `L₁ ⊓ L₂ = ⊥`, `L₃` is an `ad(L₁ ⊔ L₂)`-invariant complement of
`L₁ ⊔ L₂`, and `[L₃, L₃] ≤ L₁ ⊔ L₂`. -/
def IsTrigradedSplitting (L₁ L₂ : LieSubalgebra R L) (L₃ : Submodule R L) : Prop :=
  IsCompl (L₁.toSubmodule ⊔ L₂.toSubmodule) L₃ ∧
    Disjoint L₁.toSubmodule L₂.toSubmodule ∧
    (∀ x ∈ L₁, ∀ y ∈ L₂, ⁅x, y⁆ = 0) ∧
    (∀ x ∈ L₁, ∀ z ∈ L₃, ⁅x, z⁆ ∈ L₃) ∧
    (∀ y ∈ L₂, ∀ z ∈ L₃, ⁅y, z⁆ ∈ L₃) ∧
    (∀ z₁ ∈ L₃, ∀ z₂ ∈ L₃, ⁅z₁, z₂⁆ ∈ L₁.toSubmodule ⊔ L₂.toSubmodule)

/-- Definitional unfolding of `LieAlgebra.IsTrigradedSplitting`. -/
theorem isTrigradedSplitting_def (L₁ L₂ : LieSubalgebra R L) (L₃ : Submodule R L) :
    IsTrigradedSplitting L₁ L₂ L₃ =
      (IsCompl (L₁.toSubmodule ⊔ L₂.toSubmodule) L₃ ∧
        Disjoint L₁.toSubmodule L₂.toSubmodule ∧
        (∀ x ∈ L₁, ∀ y ∈ L₂, ⁅x, y⁆ = 0) ∧
        (∀ x ∈ L₁, ∀ z ∈ L₃, ⁅x, z⁆ ∈ L₃) ∧
        (∀ y ∈ L₂, ∀ z ∈ L₃, ⁅y, z⁆ ∈ L₃) ∧
        (∀ z₁ ∈ L₃, ∀ z₂ ∈ L₃, ⁅z₁, z₂⁆ ∈ L₁.toSubmodule ⊔ L₂.toSubmodule)) := by rfl

/-- Characterization of `LieAlgebra.IsTrigradedSplitting`. -/
@[simp, grind =]
theorem isTrigradedSplitting_iff (L₁ L₂ : LieSubalgebra R L) (L₃ : Submodule R L) :
    IsTrigradedSplitting L₁ L₂ L₃ ↔
      IsCompl (L₁.toSubmodule ⊔ L₂.toSubmodule) L₃ ∧
        Disjoint L₁.toSubmodule L₂.toSubmodule ∧
        (∀ x ∈ L₁, ∀ y ∈ L₂, ⁅x, y⁆ = 0) ∧
        (∀ x ∈ L₁, ∀ z ∈ L₃, ⁅x, z⁆ ∈ L₃) ∧
        (∀ y ∈ L₂, ∀ z ∈ L₃, ⁅y, z⁆ ∈ L₃) ∧
        (∀ z₁ ∈ L₃, ∀ z₂ ∈ L₃, ⁅z₁, z₂⁆ ∈ L₁.toSubmodule ⊔ L₂.toSubmodule) := Iff.rfl

/-- Spanning equality `L₁ ⊔ L₂ ⊔ L₃ = ⊤` for a trigraded splitting. -/
theorem IsTrigradedSplitting.sup_eq_top {L₁ L₂ : LieSubalgebra R L} {L₃ : Submodule R L}
    (h : IsTrigradedSplitting L₁ L₂ L₃) :
    L₁.toSubmodule ⊔ L₂.toSubmodule ⊔ L₃ = ⊤ := h.1.sup_eq_top

/-- Disjointness `L₁ ⊓ L₂ = ⊥` for a trigraded splitting. -/
theorem IsTrigradedSplitting.inf_eq_bot {L₁ L₂ : LieSubalgebra R L} {L₃ : Submodule R L}
    (h : IsTrigradedSplitting L₁ L₂ L₃) :
    L₁.toSubmodule ⊓ L₂.toSubmodule = ⊥ := h.2.1.eq_bot

/-- Additive (subtraction-free) relation characterizing the four candidate tridegrees appearing in
the Lie--Poisson bracket of tridegree `a` with tridegree `b`. -/
def IsTridegreeShift (a b k : ℕ × ℕ × ℕ) : Prop :=
  (k.1 + 1 = a.1 + b.1 ∧ k.2.1 = a.2.1 + b.2.1 ∧ k.2.2 = a.2.2 + b.2.2) ∨
    (k.1 = a.1 + b.1 ∧ k.2.1 + 1 = a.2.1 + b.2.1 ∧ k.2.2 = a.2.2 + b.2.2) ∨
    (k.1 = a.1 + b.1 + 1 ∧ k.2.1 = a.2.1 + b.2.1 ∧ k.2.2 + 2 = a.2.2 + b.2.2) ∨
    (k.1 = a.1 + b.1 ∧ k.2.1 = a.2.1 + b.2.1 + 1 ∧ k.2.2 + 2 = a.2.2 + b.2.2)

/-- Definitional characterization of `LieAlgebra.IsTridegreeShift`. -/
theorem isTridegreeShift_def (a b k : ℕ × ℕ × ℕ) :
    IsTridegreeShift a b k =
      ((k.1 + 1 = a.1 + b.1 ∧ k.2.1 = a.2.1 + b.2.1 ∧ k.2.2 = a.2.2 + b.2.2) ∨
        (k.1 = a.1 + b.1 ∧ k.2.1 + 1 = a.2.1 + b.2.1 ∧ k.2.2 = a.2.2 + b.2.2) ∨
        (k.1 = a.1 + b.1 + 1 ∧ k.2.1 = a.2.1 + b.2.1 ∧ k.2.2 + 2 = a.2.2 + b.2.2) ∨
        (k.1 = a.1 + b.1 ∧ k.2.1 = a.2.1 + b.2.1 + 1 ∧ k.2.2 + 2 = a.2.2 + b.2.2)) := by rfl

/-- Computable finite set of admissible tridegrees in `{p, q}` for tridegrees `a` and `b`,
guarding all `ℕ` subtractions explicitly. -/
def tridegreeShiftFinset (a b : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (if 1 ≤ a.1 + b.1 then {(a.1 + b.1 - 1, a.2.1 + b.2.1, a.2.2 + b.2.2)} else ∅) ∪
    (if 1 ≤ a.2.1 + b.2.1 then {(a.1 + b.1, a.2.1 + b.2.1 - 1, a.2.2 + b.2.2)} else ∅) ∪
    (if 2 ≤ a.2.2 + b.2.2 then
      {(a.1 + b.1 + 1, a.2.1 + b.2.1, a.2.2 + b.2.2 - 2),
       (a.1 + b.1, a.2.1 + b.2.1 + 1, a.2.2 + b.2.2 - 2)}
    else ∅)

private lemma mem_ite_singleton_iff {c : Prop} [Decidable c] {x y : ℕ × ℕ × ℕ} :
    x ∈ (if c then ({y} : Finset (ℕ × ℕ × ℕ)) else ∅) ↔ c ∧ x = y := by
  split_ifs with h <;> simp [h]

/-- Membership in `tridegreeShiftFinset a b` is equivalent to `IsTridegreeShift a b k`. -/
@[simp, grind =]
theorem mem_tridegreeShiftFinset_iff (a b k : ℕ × ℕ × ℕ) :
    k ∈ tridegreeShiftFinset a b ↔ IsTridegreeShift a b k := by
  rcases a, b, k with ⟨⟨a₁, a₂, a₃⟩, ⟨b₁, b₂, b₃⟩, ⟨k₁, k₂, k₃⟩⟩
  simp only [tridegreeShiftFinset, IsTridegreeShift, Finset.mem_union]
  constructor
  · rintro ((hk | hk) | hk)
    · rw [mem_ite_singleton_iff] at hk; rcases hk with ⟨h1, hk⟩
      simp only [Prod.mk.injEq] at hk; left; omega
    · rw [mem_ite_singleton_iff] at hk; rcases hk with ⟨h2, hk⟩
      simp only [Prod.mk.injEq] at hk; right; left; omega
    · split_ifs at hk with h3
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hk
        rcases hk with hk | hk
        · right; right; left; omega
        · right; right; right; omega
      · simp at hk
  · rintro (h | h | h | h)
    · left; left; rw [mem_ite_singleton_iff]; refine ⟨by omega, ?_⟩
      simp only [Prod.mk.injEq]; omega
    · left; right; rw [mem_ite_singleton_iff]; refine ⟨by omega, ?_⟩
      simp only [Prod.mk.injEq]; omega
    · right; simp only [show 2 ≤ a₃ + b₃ by omega, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]; left; omega
    · right; simp only [show 2 ≤ a₃ + b₃ by omega, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]; right; omega

/-- Left-bracketed variant of `IsTridegreeShift` when `[L₃, L₃] ≤ L₁`. -/
def IsTridegreeShiftLeft (a b k : ℕ × ℕ × ℕ) : Prop :=
  (k.1 + 1 = a.1 + b.1 ∧ k.2.1 = a.2.1 + b.2.1 ∧ k.2.2 = a.2.2 + b.2.2) ∨
    (k.1 = a.1 + b.1 ∧ k.2.1 + 1 = a.2.1 + b.2.1 ∧ k.2.2 = a.2.2 + b.2.2) ∨
    (k.1 = a.1 + b.1 + 1 ∧ k.2.1 = a.2.1 + b.2.1 ∧ k.2.2 + 2 = a.2.2 + b.2.2)

/-- Computable finite set for `IsTridegreeShiftLeft`. -/
def tridegreeShiftLeftFinset (a b : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (if 1 ≤ a.1 + b.1 then {(a.1 + b.1 - 1, a.2.1 + b.2.1, a.2.2 + b.2.2)} else ∅) ∪
    (if 1 ≤ a.2.1 + b.2.1 then {(a.1 + b.1, a.2.1 + b.2.1 - 1, a.2.2 + b.2.2)} else ∅) ∪
    (if 2 ≤ a.2.2 + b.2.2 then {(a.1 + b.1 + 1, a.2.1 + b.2.1, a.2.2 + b.2.2 - 2)} else ∅)

/-- Membership in `tridegreeShiftLeftFinset a b` is equivalent to `IsTridegreeShiftLeft a b k`. -/
@[simp, grind =]
theorem mem_tridegreeShiftLeftFinset_iff (a b k : ℕ × ℕ × ℕ) :
    k ∈ tridegreeShiftLeftFinset a b ↔ IsTridegreeShiftLeft a b k := by
  rcases a, b, k with ⟨⟨a₁, a₂, a₃⟩, ⟨b₁, b₂, b₃⟩, ⟨k₁, k₂, k₃⟩⟩
  simp only [tridegreeShiftLeftFinset, IsTridegreeShiftLeft, Finset.mem_union,
    mem_ite_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;>
      first | (left; omega) | (right; left; omega) | (right; right; omega)
  · rintro (h | h | h)
    · left; left; exact ⟨by omega, by omega, by omega, by omega⟩
    · left; right; exact ⟨by omega, by omega, by omega, by omega⟩
    · right; exact ⟨by omega, by omega, by omega, by omega⟩

/-- Right-bracketed variant of `IsTridegreeShift` when `[L₃, L₃] ≤ L₂`. -/
def IsTridegreeShiftRight (a b k : ℕ × ℕ × ℕ) : Prop :=
  (k.1 + 1 = a.1 + b.1 ∧ k.2.1 = a.2.1 + b.2.1 ∧ k.2.2 = a.2.2 + b.2.2) ∨
    (k.1 = a.1 + b.1 ∧ k.2.1 + 1 = a.2.1 + b.2.1 ∧ k.2.2 = a.2.2 + b.2.2) ∨
    (k.1 = a.1 + b.1 ∧ k.2.1 = a.2.1 + b.2.1 + 1 ∧ k.2.2 + 2 = a.2.2 + b.2.2)

/-- Computable finite set for `IsTridegreeShiftRight`. -/
def tridegreeShiftRightFinset (a b : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (if 1 ≤ a.1 + b.1 then {(a.1 + b.1 - 1, a.2.1 + b.2.1, a.2.2 + b.2.2)} else ∅) ∪
    (if 1 ≤ a.2.1 + b.2.1 then {(a.1 + b.1, a.2.1 + b.2.1 - 1, a.2.2 + b.2.2)} else ∅) ∪
    (if 2 ≤ a.2.2 + b.2.2 then {(a.1 + b.1, a.2.1 + b.2.1 + 1, a.2.2 + b.2.2 - 2)} else ∅)

/-- Membership in `tridegreeShiftRightFinset a b` is equivalent to `IsTridegreeShiftRight a b k`.
-/
@[simp, grind =]
theorem mem_tridegreeShiftRightFinset_iff (a b k : ℕ × ℕ × ℕ) :
    k ∈ tridegreeShiftRightFinset a b ↔ IsTridegreeShiftRight a b k := by
  rcases a, b, k with ⟨⟨a₁, a₂, a₃⟩, ⟨b₁, b₂, b₃⟩, ⟨k₁, k₂, k₃⟩⟩
  simp only [tridegreeShiftRightFinset, IsTridegreeShiftRight, Finset.mem_union,
    mem_ite_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;>
      first | (left; omega) | (right; left; omega) | (right; right; omega)
  · rintro (h | h | h)
    · left; left; exact ⟨by omega, by omega, by omega, by omega⟩
    · left; right; exact ⟨by omega, by omega, by omega, by omega⟩
    · right; exact ⟨by omega, by omega, by omega, by omega⟩

/-- Every left-shift triple satisfies `IsTridegreeShift`. -/
theorem IsTridegreeShiftLeft.isTridegreeShift {a b k : ℕ × ℕ × ℕ}
    (h : IsTridegreeShiftLeft a b k) : IsTridegreeShift a b k := by
  rcases h with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))

/-- Every right-shift triple satisfies `IsTridegreeShift`. -/
theorem IsTridegreeShiftRight.isTridegreeShift {a b k : ℕ × ℕ × ℕ}
    (h : IsTridegreeShiftRight a b k) : IsTridegreeShift a b k := by
  rcases h with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inr h3))

end Splitting

end LieAlgebra

namespace SymmetricAlgebra

section Tridegree

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

private noncomputable def pieceRange (M : Submodule R L) : Submodule R (SymmetricAlgebra R L) :=
  LinearMap.range (ι R L ∘ₗ M.subtype)

private lemma pieceRange_bot : pieceRange (R := R) (L := L) ⊥ = ⊥ := by
  rw [eq_bot_iff]; rintro _ ⟨⟨x, hx⟩, rfl⟩
  obtain rfl := (Submodule.mem_bot R).mp hx; simp

private lemma pieceRange_sup (M₁ M₂ : Submodule R L) :
    pieceRange (R := R) (L := L) (M₁ ⊔ M₂) = pieceRange M₁ ⊔ pieceRange M₂ := by
  apply le_antisymm
  · rintro _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    change ι R L (u + v) ∈ pieceRange M₁ ⊔ pieceRange M₂
    rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨⟨u, hu⟩, rfl⟩)
      (Submodule.mem_sup_right ⟨⟨v, hv⟩, rfl⟩)
  · exact sup_le (fun _ ⟨⟨u, hu⟩, h⟩ ↦ ⟨⟨u, Submodule.mem_sup_left hu⟩, h⟩)
      (fun _ ⟨⟨v, hv⟩, h⟩ ↦ ⟨⟨v, Submodule.mem_sup_right hv⟩, h⟩)

/-- The `(d.1, d.2.1, d.2.2)`-tridegree submodule of `SymmetricAlgebra R L` generated by products
of `d.1` elements of `L₁`, `d.2.1` elements of `L₂`, and `d.2.2` elements of `L₃`. -/
noncomputable def tridegreeSubmodule (L₁ L₂ : LieSubalgebra R L) (L₃ : Submodule R L)
    (d : ℕ × ℕ × ℕ) : Submodule R (SymmetricAlgebra R L) :=
  pieceRange L₁.toSubmodule ^ d.1 * pieceRange L₂.toSubmodule ^ d.2.1 * pieceRange L₃ ^ d.2.2

/-- Definitional unfolding of `SymmetricAlgebra.tridegreeSubmodule`. -/
theorem tridegreeSubmodule_def (L₁ L₂ : LieSubalgebra R L) (L₃ : Submodule R L)
    (d : ℕ × ℕ × ℕ) :
    tridegreeSubmodule L₁ L₂ L₃ d =
      LinearMap.range (ι R L ∘ₗ L₁.toSubmodule.subtype) ^ d.1 *
        LinearMap.range (ι R L ∘ₗ L₂.toSubmodule.subtype) ^ d.2.1 *
        LinearMap.range (ι R L ∘ₗ L₃.subtype) ^ d.2.2 := by rfl

/-- The unit `1` belongs to `tridegreeSubmodule L₁ L₂ L₃ (0, 0, 0)`. -/
@[simp]
theorem one_mem_tridegreeSubmodule_zero (L₁ L₂ : LieSubalgebra R L) (L₃ : Submodule R L) :
    (1 : SymmetricAlgebra R L) ∈ tridegreeSubmodule L₁ L₂ L₃ (0, 0, 0) := by
  rw [tridegreeSubmodule_def, pow_zero, pow_zero, pow_zero, mul_one, mul_one]
  exact Submodule.mem_one.mpr ⟨1, map_one _⟩

/-- Every scalar `algebraMap R _ r` belongs to `tridegreeSubmodule L₁ L₂ L₃ (0, 0, 0)`. -/
theorem algebraMap_mem_tridegreeSubmodule_zero (L₁ L₂ : LieSubalgebra R L) (L₃ : Submodule R L)
    (r : R) :
    algebraMap R (SymmetricAlgebra R L) r ∈ tridegreeSubmodule L₁ L₂ L₃ (0, 0, 0) := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ r (one_mem_tridegreeSubmodule_zero L₁ L₂ L₃)

/-- A generator `ι x` with `x ∈ L₁` lies in `tridegreeSubmodule L₁ L₂ L₃ (1, 0, 0)`. -/
theorem ι_mem_tridegreeSubmodule_fst {L₁ L₂ : LieSubalgebra R L} {L₃ : Submodule R L}
    {x : L} (hx : x ∈ L₁) :
    ι R L x ∈ tridegreeSubmodule L₁ L₂ L₃ (1, 0, 0) := by
  rw [tridegreeSubmodule_def, pow_one, pow_zero, pow_zero, mul_one, mul_one]
  exact ⟨⟨x, hx⟩, rfl⟩

/-- A generator `ι y` with `y ∈ L₂` lies in `tridegreeSubmodule L₁ L₂ L₃ (0, 1, 0)`. -/
theorem ι_mem_tridegreeSubmodule_snd {L₁ L₂ : LieSubalgebra R L} {L₃ : Submodule R L}
    {y : L} (hy : y ∈ L₂) :
    ι R L y ∈ tridegreeSubmodule L₁ L₂ L₃ (0, 1, 0) := by
  rw [tridegreeSubmodule_def, pow_zero, pow_one, pow_zero, one_mul, mul_one]
  exact ⟨⟨y, hy⟩, rfl⟩

/-- A generator `ι z` with `z ∈ L₃` lies in `tridegreeSubmodule L₁ L₂ L₃ (0, 0, 1)`. -/
theorem ι_mem_tridegreeSubmodule_thd {L₁ L₂ : LieSubalgebra R L} {L₃ : Submodule R L}
    {z : L} (hz : z ∈ L₃) :
    ι R L z ∈ tridegreeSubmodule L₁ L₂ L₃ (0, 0, 1) := by
  rw [tridegreeSubmodule_def, pow_zero, pow_zero, pow_one, mul_one, one_mul]
  exact ⟨⟨z, hz⟩, rfl⟩

/-- Multiplication in `SymmetricAlgebra R L` adds tridegrees componentwise. -/
theorem mul_mem_tridegreeSubmodule {L₁ L₂ : LieSubalgebra R L} {L₃ : Submodule R L}
    {a b : ℕ × ℕ × ℕ} {p q : SymmetricAlgebra R L}
    (hp : p ∈ tridegreeSubmodule L₁ L₂ L₃ a) (hq : q ∈ tridegreeSubmodule L₁ L₂ L₃ b) :
    p * q ∈ tridegreeSubmodule L₁ L₂ L₃ (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2) := by
  rw [tridegreeSubmodule, pow_add, pow_add, pow_add]
  have heq :
      pieceRange L₁.toSubmodule ^ a.1 * pieceRange L₁.toSubmodule ^ b.1 *
          (pieceRange L₂.toSubmodule ^ a.2.1 * pieceRange L₂.toSubmodule ^ b.2.1) *
          (pieceRange L₃ ^ a.2.2 * pieceRange L₃ ^ b.2.2) =
        tridegreeSubmodule L₁ L₂ L₃ a * tridegreeSubmodule L₁ L₂ L₃ b := by
    rw [tridegreeSubmodule, tridegreeSubmodule]
    simp only [mul_assoc]
    ac_rfl
  rw [heq]
  exact Submodule.mul_mem_mul hp hq

/-- Every element of tridegree `(d.1, d.2.1, d.2.2)` is homogeneous of total degree
`d.1 + d.2.1 + d.2.2`. -/
theorem tridegreeSubmodule_le_homogeneousSubmodule (L₁ L₂ : LieSubalgebra R L)
    (L₃ : Submodule R L) (d : ℕ × ℕ × ℕ) :
    tridegreeSubmodule L₁ L₂ L₃ d ≤
      TauCeti.SymmetricAlgebra.homogeneousSubmodule R L (d.1 + d.2.1 + d.2.2) := by
  have hle : ∀ M : Submodule R L, pieceRange M ≤ LinearMap.range (ι R L) :=
    fun M _ ⟨x, hx⟩ ↦ ⟨x.1, hx⟩
  have hpow : ∀ (M : Submodule R L) (n : ℕ), pieceRange M ^ n ≤ LinearMap.range (ι R L) ^ n := by
    intro M n
    induction n with
    | zero => simp [pow_zero]
    | succ n ih => rw [pow_succ, pow_succ]; exact mul_le_mul' ih (hle M)
  calc
    tridegreeSubmodule L₁ L₂ L₃ d
      ≤ LinearMap.range (ι R L) ^ d.1 * LinearMap.range (ι R L) ^ d.2.1 *
          LinearMap.range (ι R L) ^ d.2.2 :=
        mul_le_mul'
          (mul_le_mul' (hpow L₁.toSubmodule d.1) (hpow L₂.toSubmodule d.2.1))
          (hpow L₃ d.2.2)
    _ = LinearMap.range (ι R L) ^ (d.1 + d.2.1 + d.2.2) := by rw [pow_add, pow_add]

/-- When `L₁ ⊔ L₂ ⊔ L₃ = ⊤`, the tridegree submodules span the entire symmetric algebra. -/
theorem iSup_tridegreeSubmodule_eq_top {L₁ L₂ : LieSubalgebra R L} {L₃ : Submodule R L}
    (htop : L₁.toSubmodule ⊔ L₂.toSubmodule ⊔ L₃ = ⊤) :
    (⨆ d : ℕ × ℕ × ℕ, tridegreeSubmodule L₁ L₂ L₃ d) = ⊤ := by
  have hrange : LinearMap.range (ι R L) ≤
      pieceRange L₁.toSubmodule ⊔ pieceRange L₂.toSubmodule ⊔ pieceRange L₃ := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ L₁.toSubmodule ⊔ L₂.toSubmodule ⊔ L₃ := htop ▸ Submodule.mem_top
    obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
    simp only [map_add]
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨⟨u, hu⟩, rfl⟩))
        (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨⟨v, hv⟩, rfl⟩)))
      (Submodule.mem_sup_right ⟨⟨z, hz⟩, rfl⟩)
  let S := ⨆ d : ℕ × ℕ × ℕ, tridegreeSubmodule L₁ L₂ L₃ d
  have hsub : Subalgebra.toSubmodule
      (Algebra.adjoin R (Set.range (ι R L))) ≤ S := by
    let T : Subalgebra R (SymmetricAlgebra R L) :=
      { carrier := S
        mul_mem' := fun {a b} ha hb ↦ by
          refine Submodule.iSup_induction (tridegreeSubmodule L₁ L₂ L₃)
            (motive := fun x ↦ x * b ∈ S) ha ?_ (by simp) ?_
          · intro d₁ x hx
            refine Submodule.iSup_induction (tridegreeSubmodule L₁ L₂ L₃)
              (motive := fun y ↦ x * y ∈ S) hb ?_ (by simp) ?_
            · intro d₂ y hy
              exact Submodule.mem_iSup_of_mem (d₁.1 + d₂.1, d₁.2.1 + d₂.2.1, d₁.2.2 + d₂.2.2)
                (mul_mem_tridegreeSubmodule hx hy)
            · intro y₁ y₂ hy₁ hy₂; rw [mul_add]; exact S.add_mem hy₁ hy₂
          · intro x₁ x₂ hx₁ hx₂; rw [add_mul]; exact S.add_mem hx₁ hx₂
        one_mem' := Submodule.mem_iSup_of_mem (0, 0, 0) (one_mem_tridegreeSubmodule_zero L₁ L₂ L₃)
        add_mem' := S.add_mem
        zero_mem' := S.zero_mem
        algebraMap_mem' := fun r ↦ Submodule.mem_iSup_of_mem (0, 0, 0)
          (algebraMap_mem_tridegreeSubmodule_zero L₁ L₂ L₃ r) }
    change Algebra.adjoin R (Set.range (ι R L)) ≤ T
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    have hmem := hrange ⟨x, rfl⟩
    obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hw
    change ι R L x ∈ S
    rw [← hwz, ← huv]
    refine S.add_mem (S.add_mem ?_ ?_) ?_
    · exact Submodule.mem_iSup_of_mem (1, 0, 0) (by
        rw [tridegreeSubmodule_def, pow_one, pow_zero, pow_zero, mul_one, mul_one]; exact hu)
    · exact Submodule.mem_iSup_of_mem (0, 1, 0) (by
        rw [tridegreeSubmodule_def, pow_zero, pow_one, pow_zero, one_mul, mul_one]; exact hv)
    · exact Submodule.mem_iSup_of_mem (0, 0, 1) (by
        rw [tridegreeSubmodule_def, pow_zero, pow_zero, pow_one, mul_one, one_mul]; exact hz)
  rw [SymmetricAlgebra.adjoin_range_ι] at hsub
  exact top_unique hsub

private noncomputable def shiftSingleTarget (M₂ M₃ : Submodule R L) (n₂ : ℕ) :
    Submodule R (SymmetricAlgebra R L) :=
  match n₂ with
  | 0 => ⊥
  | k + 1 => pieceRange M₂ ^ k * pieceRange M₃

private lemma liePoissonBracket_ι_mem_shiftSingleTarget {x : L} {M₂ M₃ : Submodule R L}
    {n₂ : ℕ} {b : SymmetricAlgebra R L} (hb : b ∈ pieceRange M₂ ^ n₂)
    (hbr : ∀ y ∈ M₂, ⁅x, y⁆ ∈ M₃) :
    liePoissonBracket R L (ι R L x) b ∈ shiftSingleTarget M₂ M₃ n₂ := by
  induction hb using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [isPoissonBracket_liePoissonBracket.apply_algebraMap_right]
    exact Submodule.zero_mem _
  | add u v i _ _ ihu ihv =>
    rw [map_add]
    exact Submodule.add_mem _ ihu ihv
  | mem_mul m hm i v hv ihv =>
    obtain ⟨⟨y, hy⟩, rfl⟩ := hm
    simp only [LinearMap.comp_apply, Submodule.coe_subtype,
      isPoissonBracket_liePoissonBracket.leibniz_right, liePoissonBracket_ι_ι]
    refine Submodule.add_mem _ ?_ ?_
    · rw [mul_comm (ι R L ⁅x, y⁆)]
      exact Submodule.mul_mem_mul hv ⟨⟨⁅x, y⁆, hbr y hy⟩, rfl⟩
    · cases i with
      | zero =>
        have h0 : liePoissonBracket R L (ι R L x) v = 0 := (Submodule.mem_bot R).mp ihv
        rw [h0, mul_zero]; exact Submodule.zero_mem _
      | succ k =>
        change ι R L y * liePoissonBracket R L (ι R L x) v ∈
          pieceRange M₂ ^ (k + 1) * pieceRange M₃
        rw [pow_succ', mul_assoc]
        exact Submodule.mul_mem_mul ⟨⟨y, hy⟩, rfl⟩ ihv

private noncomputable def shiftPairTarget (M₁ M₂ M₃ : Submodule R L) (n₁ n₂ : ℕ) :
    Submodule R (SymmetricAlgebra R L) :=
  match n₁, n₂ with
  | k₁ + 1, k₂ + 1 => pieceRange M₁ ^ k₁ * pieceRange M₂ ^ k₂ * pieceRange M₃
  | _, _ => ⊥

private lemma liePoissonBracket_mem_shiftPairTarget {M₁ M₂ M₃ : Submodule R L} {n₁ n₂ : ℕ}
    {a b : SymmetricAlgebra R L} (ha : a ∈ pieceRange M₁ ^ n₁) (hb : b ∈ pieceRange M₂ ^ n₂)
    (hbr : ∀ x ∈ M₁, ∀ y ∈ M₂, ⁅x, y⁆ ∈ M₃) :
    liePoissonBracket R L a b ∈ shiftPairTarget M₁ M₂ M₃ n₁ n₂ := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [isPoissonBracket_liePoissonBracket.apply_algebraMap_left]
    exact Submodule.zero_mem _
  | add u v i _ _ ihu ihv =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ ihu ihv
  | mem_mul m hm i a ha iha =>
    obtain ⟨⟨x, hx⟩, rfl⟩ := hm
    simp only [LinearMap.comp_apply, Submodule.coe_subtype,
      isPoissonBracket_liePoissonBracket.leibniz_left]
    refine Submodule.add_mem _ ?_ ?_
    · cases i with
      | zero =>
        have h0 : liePoissonBracket R L a b = 0 := by
          cases n₂ <;> exact (Submodule.mem_bot R).mp iha
        rw [h0, mul_zero]; exact Submodule.zero_mem _
      | succ k₁ =>
        cases n₂ with
        | zero =>
          have h0 : liePoissonBracket R L a b = 0 := (Submodule.mem_bot R).mp iha
          rw [h0, mul_zero]; exact Submodule.zero_mem _
        | succ k₂ =>
          change ι R L x * liePoissonBracket R L a b ∈
            pieceRange M₁ ^ (k₁ + 1) * pieceRange M₂ ^ k₂ * pieceRange M₃
          have hmul : ι R L x * liePoissonBracket R L a b ∈
              pieceRange M₁ * (pieceRange M₁ ^ k₁ * pieceRange M₂ ^ k₂ * pieceRange M₃) :=
            Submodule.mul_mem_mul ⟨⟨x, hx⟩, rfl⟩ iha
          have heq : pieceRange M₁ *
                (pieceRange M₁ ^ k₁ * pieceRange M₂ ^ k₂ * pieceRange M₃) =
              pieceRange M₁ ^ (k₁ + 1) * pieceRange M₂ ^ k₂ * pieceRange M₃ := by
            rw [pow_succ', ← mul_assoc, ← mul_assoc]
          rwa [heq] at hmul
    · have hsingle := liePoissonBracket_ι_mem_shiftSingleTarget hb (hbr x hx)
      cases n₂ with
      | zero =>
        have h0 : liePoissonBracket R L (ι R L x) b = 0 := (Submodule.mem_bot R).mp hsingle
        rw [h0, zero_mul]; exact Submodule.zero_mem _
      | succ k₂ =>
        change liePoissonBracket R L (ι R L x) b * a ∈
          pieceRange M₁ ^ i * pieceRange M₂ ^ k₂ * pieceRange M₃
        rw [mul_comm _ a, mul_assoc (pieceRange M₁ ^ i)]
        exact Submodule.mul_mem_mul ha hsingle

private lemma liePoissonBracket_piece_piece_eq_zero {M₁ M₂ : Submodule R L} {n₁ n₂ : ℕ}
    {a b : SymmetricAlgebra R L} (ha : a ∈ pieceRange M₁ ^ n₁) (hb : b ∈ pieceRange M₂ ^ n₂)
    (hcomm : ∀ x ∈ M₁, ∀ y ∈ M₂, ⁅x, y⁆ = 0) :
    liePoissonBracket R L a b = 0 := by
  have hmem := liePoissonBracket_mem_shiftPairTarget ha hb (M₃ := (⊥ : Submodule R L))
    fun x hx y hy ↦ (Submodule.mem_bot R).mpr (hcomm x hx y hy)
  cases n₁ with
  | zero => exact (Submodule.mem_bot R).mp hmem
  | succ k₁ =>
    cases n₂ with
    | zero => exact (Submodule.mem_bot R).mp hmem
    | succ k₂ =>
      change _ ∈ pieceRange M₁ ^ k₁ * pieceRange M₂ ^ k₂ * pieceRange (R := R) (L := L) ⊥ at hmem
      rwa [pieceRange_bot, Submodule.mul_bot, Submodule.mem_bot] at hmem

private lemma mul_cross_fst_eq (A₁ A₂ B C₁ C₂ : Submodule R (SymmetricAlgebra R L)) :
    (A₁ * C₁) * (A₂ * B * C₂) = (A₁ * A₂) * B * (C₁ * C₂) := by
  calc
    (A₁ * C₁) * (A₂ * B * C₂)
      = A₁ * (C₁ * (A₂ * B * C₂)) := mul_assoc _ _ _
    _ = A₁ * ((A₂ * B * C₂) * C₁) := by rw [Submodule.mul_comm C₁]
    _ = (A₁ * A₂) * B * (C₂ * C₁) := by simp only [mul_assoc]
    _ = (A₁ * A₂) * B * (C₁ * C₂) := by rw [Submodule.mul_comm C₂ C₁]

private lemma mul_cross_snd_eq (A B₁ B₂ C₁ C₂ : Submodule R (SymmetricAlgebra R L)) :
    (B₁ * C₁) * (A * B₂ * C₂) = A * (B₁ * B₂) * (C₁ * C₂) := by
  calc
    (B₁ * C₁) * (A * B₂ * C₂)
      = (B₁ * C₁) * (A * (B₂ * C₂)) := by rw [mul_assoc A]
    _ = A * ((B₁ * C₁) * (B₂ * C₂)) := mul_left_comm _ _ _
    _ = A * (B₁ * (C₁ * (B₂ * C₂))) := by rw [mul_assoc B₁]
    _ = A * (B₁ * (B₂ * (C₁ * C₂))) := by rw [mul_left_comm C₁ B₂ C₂]
    _ = A * (B₁ * B₂) * (C₁ * C₂) := by simp only [mul_assoc]

private lemma zero_mul_mem_of_bot {T : Submodule R (SymmetricAlgebra R L)}
    {x y : SymmetricAlgebra R L} (hx : x ∈ (⊥ : Submodule R (SymmetricAlgebra R L))) :
    x * y ∈ T := by
  rw [(Submodule.mem_bot R).mp hx, zero_mul]
  exact T.zero_mem

private lemma mul_mem_pow_add {M : Submodule R L} {m n : ℕ} {x y : SymmetricAlgebra R L}
    (hx : x ∈ pieceRange M ^ m) (hy : y ∈ pieceRange M ^ n) :
    x * y ∈ pieceRange M ^ (m + n) :=
  pow_add (pieceRange M) m n ▸ Submodule.mul_mem_mul hx hy

private lemma liePoissonBracket_pieces_mem_shift {L₁ L₂ : LieSubalgebra R L} {L₃ : Submodule R L}
    (h₁₂ : ∀ x ∈ L₁, ∀ y ∈ L₂, ⁅x, y⁆ = 0)
    (h₁₃ : ∀ x ∈ L₁, ∀ z ∈ L₃, ⁅x, z⁆ ∈ L₃)
    (h₂₃ : ∀ y ∈ L₂, ∀ z ∈ L₃, ⁅y, z⁆ ∈ L₃)
    {M₃₃ : Submodule R L} (h₃₃ : ∀ z₁ ∈ L₃, ∀ z₂ ∈ L₃, ⁅z₁, z₂⁆ ∈ M₃₃)
    {a b : ℕ × ℕ × ℕ} {p₁ p₂ p₃ q₁ q₂ q₃ : SymmetricAlgebra R L}
    (hp₁ : p₁ ∈ pieceRange L₁.toSubmodule ^ a.1) (hp₂ : p₂ ∈ pieceRange L₂.toSubmodule ^ a.2.1)
    (hp₃ : p₃ ∈ pieceRange L₃ ^ a.2.2) (hq₁ : q₁ ∈ pieceRange L₁.toSubmodule ^ b.1)
    (hq₂ : q₂ ∈ pieceRange L₂.toSubmodule ^ b.2.1) (hq₃ : q₃ ∈ pieceRange L₃ ^ b.2.2)
    {T : Submodule R (SymmetricAlgebra R L)}
    (hLeft : 1 ≤ a.1 + b.1 →
      tridegreeSubmodule L₁ L₂ L₃ (a.1 + b.1 - 1, a.2.1 + b.2.1, a.2.2 + b.2.2) ≤ T)
    (hMid : 1 ≤ a.2.1 + b.2.1 →
      tridegreeSubmodule L₁ L₂ L₃ (a.1 + b.1, a.2.1 + b.2.1 - 1, a.2.2 + b.2.2) ≤ T)
    (hRight : 2 ≤ a.2.2 + b.2.2 →
      pieceRange L₁.toSubmodule ^ (a.1 + b.1) * pieceRange L₂.toSubmodule ^ (a.2.1 + b.2.1) *
        (pieceRange L₃ ^ (a.2.2 + b.2.2 - 2) * pieceRange M₃₃) ≤ T) :
    liePoissonBracket R L (p₁ * p₂ * p₃) (q₁ * q₂ * q₃) ∈ T := by
  have hB := isPoissonBracket_liePoissonBracket (R := R) (L := L)
  have h11 : liePoissonBracket R L p₁ q₁ * (p₂ * p₃ * q₂ * q₃) ∈ T := by
    have hmem := liePoissonBracket_mem_shiftPairTarget hp₁ hq₁ fun x hx y hy ↦ L₁.lie_mem hx hy
    rcases ha1 : a.1 with _ | k₁ <;> rcases hb1 : b.1 with _ | l₁
    · exact zero_mul_mem_of_bot (by rwa [ha1] at hmem)
    · exact zero_mul_mem_of_bot (by rwa [ha1] at hmem)
    · exact zero_mul_mem_of_bot (by rwa [ha1, hb1] at hmem)
    · rw [ha1, hb1] at hmem
      have hpow : pieceRange L₁.toSubmodule ^ k₁ * pieceRange L₁.toSubmodule ^ l₁ *
          pieceRange L₁.toSubmodule = pieceRange L₁.toSubmodule ^ (a.1 + b.1 - 1) := by
        rw [ha1, hb1, ← pow_add, ← pow_succ]; congr 1; omega
      change liePoissonBracket R L p₁ q₁ ∈ pieceRange L₁.toSubmodule ^ k₁ *
        pieceRange L₁.toSubmodule ^ l₁ * pieceRange L₁.toSubmodule at hmem
      rw [hpow] at hmem
      refine hLeft (by omega) ?_
      rw [show liePoissonBracket R L p₁ q₁ * (p₂ * p₃ * q₂ * q₃) =
        liePoissonBracket R L p₁ q₁ * (p₂ * q₂) * (p₃ * q₃) by ring]
      exact Submodule.mul_mem_mul (Submodule.mul_mem_mul hmem (mul_mem_pow_add hp₂ hq₂))
        (mul_mem_pow_add hp₃ hq₃)
  have h12 : liePoissonBracket R L p₁ q₂ = 0 := liePoissonBracket_piece_piece_eq_zero hp₁ hq₂ h₁₂
  have h21 : liePoissonBracket R L p₂ q₁ = 0 := by
    rw [hB.skew, liePoissonBracket_piece_piece_eq_zero hq₁ hp₂ h₁₂, neg_zero]
  have hcross₁ : ∀ {m₁ m₂ : ℕ} {u v rest : SymmetricAlgebra R L},
      u ∈ pieceRange L₁.toSubmodule ^ m₁ → v ∈ pieceRange L₃ ^ m₂ →
      rest ∈ pieceRange L₁.toSubmodule ^ (a.1 + b.1 - m₁) *
          pieceRange L₂.toSubmodule ^ (a.2.1 + b.2.1) * pieceRange L₃ ^ (a.2.2 + b.2.2 - m₂) →
      m₁ ≤ a.1 + b.1 → m₂ ≤ a.2.2 + b.2.2 →
      liePoissonBracket R L u v * rest ∈ T := by
    intro m₁ m₂ u v rest hu hv hrest hm₁ hm₂
    have hmem := liePoissonBracket_mem_shiftPairTarget hu hv h₁₃
    rcases hm1c : m₁ with _ | k₁ <;> rcases hm2c : m₂ with _ | l₃
    · exact zero_mul_mem_of_bot (by rwa [hm1c] at hmem)
    · exact zero_mul_mem_of_bot (by rwa [hm1c] at hmem)
    · exact zero_mul_mem_of_bot (by rwa [hm1c, hm2c] at hmem)
    · rw [hm1c, hm2c] at hmem
      change liePoissonBracket R L u v ∈
        pieceRange L₁.toSubmodule ^ k₁ * pieceRange L₃ ^ l₃ * pieceRange L₃ at hmem
      rw [mul_assoc (pieceRange L₁.toSubmodule ^ k₁), ← Submodule.pow_succ] at hmem
      refine hLeft (by omega) ?_
      have hsub :
          (pieceRange L₁.toSubmodule ^ k₁ * pieceRange L₃ ^ (l₃ + 1)) *
              (pieceRange L₁.toSubmodule ^ (a.1 + b.1 - m₁) *
                pieceRange L₂.toSubmodule ^ (a.2.1 + b.2.1) *
                pieceRange L₃ ^ (a.2.2 + b.2.2 - m₂)) =
            tridegreeSubmodule L₁ L₂ L₃ (a.1 + b.1 - 1, a.2.1 + b.2.1, a.2.2 + b.2.2) := by
        rw [mul_cross_fst_eq, ← pow_add, ← pow_add, tridegreeSubmodule,
          show k₁ + (a.1 + b.1 - m₁) = a.1 + b.1 - 1 by omega,
          show l₃ + 1 + (a.2.2 + b.2.2 - m₂) = a.2.2 + b.2.2 by omega]
      rw [← hsub]
      exact Submodule.mul_mem_mul hmem hrest
  have h13 : liePoissonBracket R L p₁ q₃ * (p₂ * p₃ * q₁ * q₂) ∈ T := by
    have hrest : (p₂ * q₂) * (q₁ * p₃) ∈
        pieceRange L₁.toSubmodule ^ (a.1 + b.1 - a.1) *
          pieceRange L₂.toSubmodule ^ (a.2.1 + b.2.1) *
          pieceRange L₃ ^ (a.2.2 + b.2.2 - b.2.2) := by
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel]
      have hmul : q₁ * (p₂ * q₂) * p₃ ∈
          pieceRange L₁.toSubmodule ^ b.1 *
            pieceRange L₂.toSubmodule ^ (a.2.1 + b.2.1) * pieceRange L₃ ^ a.2.2 :=
        Submodule.mul_mem_mul (Submodule.mul_mem_mul hq₁ (mul_mem_pow_add hp₂ hq₂)) hp₃
      rwa [show (p₂ * q₂) * (q₁ * p₃) = q₁ * (p₂ * q₂) * p₃ by ring]
    rw [show p₂ * p₃ * q₁ * q₂ = (p₂ * q₂) * (q₁ * p₃) by ring]
    exact hcross₁ hp₁ hq₃ hrest (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have h31 : liePoissonBracket R L p₃ q₁ * (p₁ * p₂ * q₂ * q₃) ∈ T := by
    rw [hB.skew p₃ q₁, neg_mul]
    refine T.neg_mem ?_
    have hrest : (p₁ * (p₂ * q₂)) * q₃ ∈
        pieceRange L₁.toSubmodule ^ (a.1 + b.1 - b.1) *
          pieceRange L₂.toSubmodule ^ (a.2.1 + b.2.1) *
          pieceRange L₃ ^ (a.2.2 + b.2.2 - a.2.2) := by
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
      exact Submodule.mul_mem_mul (Submodule.mul_mem_mul hp₁ (mul_mem_pow_add hp₂ hq₂)) hq₃
    rw [show p₁ * p₂ * q₂ * q₃ = (p₁ * (p₂ * q₂)) * q₃ by ring]
    exact hcross₁ hq₁ hp₃ hrest (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have h22 : liePoissonBracket R L p₂ q₂ * (p₁ * p₃ * q₁ * q₃) ∈ T := by
    have hmem := liePoissonBracket_mem_shiftPairTarget hp₂ hq₂ fun x hx y hy ↦ L₂.lie_mem hx hy
    rcases ha2 : a.2.1 with _ | k₂ <;> rcases hb2 : b.2.1 with _ | l₂
    · exact zero_mul_mem_of_bot (by rwa [ha2] at hmem)
    · exact zero_mul_mem_of_bot (by rwa [ha2] at hmem)
    · exact zero_mul_mem_of_bot (by rwa [ha2, hb2] at hmem)
    · rw [ha2, hb2] at hmem
      have hpow : pieceRange L₂.toSubmodule ^ k₂ * pieceRange L₂.toSubmodule ^ l₂ *
          pieceRange L₂.toSubmodule = pieceRange L₂.toSubmodule ^ (a.2.1 + b.2.1 - 1) := by
        rw [ha2, hb2, ← pow_add, ← pow_succ]; congr 1; omega
      change liePoissonBracket R L p₂ q₂ ∈ pieceRange L₂.toSubmodule ^ k₂ *
        pieceRange L₂.toSubmodule ^ l₂ * pieceRange L₂.toSubmodule at hmem
      rw [hpow] at hmem
      refine hMid (by omega) ?_
      have hsub :
          pieceRange L₂.toSubmodule ^ (a.2.1 + b.2.1 - 1) *
              (pieceRange L₁.toSubmodule ^ (a.1 + b.1) * pieceRange L₃ ^ (a.2.2 + b.2.2)) =
            tridegreeSubmodule L₁ L₂ L₃ (a.1 + b.1, a.2.1 + b.2.1 - 1, a.2.2 + b.2.2) := by
        rw [tridegreeSubmodule, ← mul_assoc, Submodule.mul_comm (pieceRange L₂.toSubmodule ^ _)]
      rw [show p₁ * p₃ * q₁ * q₃ = (p₁ * q₁) * (p₃ * q₃) by ring, ← hsub]
      exact Submodule.mul_mem_mul hmem (Submodule.mul_mem_mul
        (mul_mem_pow_add hp₁ hq₁) (mul_mem_pow_add hp₃ hq₃))
  have hcross₂ : ∀ {m₁ m₂ : ℕ} {u v rest : SymmetricAlgebra R L},
      u ∈ pieceRange L₂.toSubmodule ^ m₁ → v ∈ pieceRange L₃ ^ m₂ →
      rest ∈ pieceRange L₁.toSubmodule ^ (a.1 + b.1) *
          pieceRange L₂.toSubmodule ^ (a.2.1 + b.2.1 - m₁) * pieceRange L₃ ^ (a.2.2 + b.2.2 - m₂) →
      m₁ ≤ a.2.1 + b.2.1 → m₂ ≤ a.2.2 + b.2.2 →
      liePoissonBracket R L u v * rest ∈ T := by
    intro m₁ m₂ u v rest hu hv hrest hm₁ hm₂
    have hmem := liePoissonBracket_mem_shiftPairTarget hu hv h₂₃
    rcases hm1c : m₁ with _ | k₂ <;> rcases hm2c : m₂ with _ | l₃
    · exact zero_mul_mem_of_bot (by rwa [hm1c] at hmem)
    · exact zero_mul_mem_of_bot (by rwa [hm1c] at hmem)
    · exact zero_mul_mem_of_bot (by rwa [hm1c, hm2c] at hmem)
    · rw [hm1c, hm2c] at hmem
      change liePoissonBracket R L u v ∈
        pieceRange L₂.toSubmodule ^ k₂ * pieceRange L₃ ^ l₃ * pieceRange L₃ at hmem
      rw [mul_assoc (pieceRange L₂.toSubmodule ^ k₂), ← Submodule.pow_succ] at hmem
      refine hMid (by omega) ?_
      have hsub :
          (pieceRange L₂.toSubmodule ^ k₂ * pieceRange L₃ ^ (l₃ + 1)) *
              (pieceRange L₁.toSubmodule ^ (a.1 + b.1) *
                pieceRange L₂.toSubmodule ^ (a.2.1 + b.2.1 - m₁) *
                pieceRange L₃ ^ (a.2.2 + b.2.2 - m₂)) =
            tridegreeSubmodule L₁ L₂ L₃ (a.1 + b.1, a.2.1 + b.2.1 - 1, a.2.2 + b.2.2) := by
        rw [mul_cross_snd_eq, ← pow_add, ← pow_add, tridegreeSubmodule,
          show k₂ + (a.2.1 + b.2.1 - m₁) = a.2.1 + b.2.1 - 1 by omega,
          show l₃ + 1 + (a.2.2 + b.2.2 - m₂) = a.2.2 + b.2.2 by omega]
      rw [← hsub]
      exact Submodule.mul_mem_mul hmem hrest
  have h23 : liePoissonBracket R L p₂ q₃ * (p₁ * p₃ * q₁ * q₂) ∈ T := by
    have hrest : ((p₁ * q₁) * q₂) * p₃ ∈
        pieceRange L₁.toSubmodule ^ (a.1 + b.1) *
          pieceRange L₂.toSubmodule ^ (a.2.1 + b.2.1 - a.2.1) *
          pieceRange L₃ ^ (a.2.2 + b.2.2 - b.2.2) := by
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel]
      exact Submodule.mul_mem_mul (Submodule.mul_mem_mul (mul_mem_pow_add hp₁ hq₁) hq₂) hp₃
    rw [show p₁ * p₃ * q₁ * q₂ = ((p₁ * q₁) * q₂) * p₃ by ring]
    exact hcross₂ hp₂ hq₃ hrest (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have h32 : liePoissonBracket R L p₃ q₂ * (p₁ * p₂ * q₁ * q₃) ∈ T := by
    rw [hB.skew p₃ q₂, neg_mul]
    refine T.neg_mem ?_
    have hrest : ((p₁ * q₁) * p₂) * q₃ ∈
        pieceRange L₁.toSubmodule ^ (a.1 + b.1) *
          pieceRange L₂.toSubmodule ^ (a.2.1 + b.2.1 - b.2.1) *
          pieceRange L₃ ^ (a.2.2 + b.2.2 - a.2.2) := by
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
      exact Submodule.mul_mem_mul (Submodule.mul_mem_mul (mul_mem_pow_add hp₁ hq₁) hp₂) hq₃
    rw [show p₁ * p₂ * q₁ * q₃ = ((p₁ * q₁) * p₂) * q₃ by ring]
    exact hcross₂ hq₂ hp₃ hrest (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have h33_mem : liePoissonBracket R L p₃ q₃ * (p₁ * p₂ * q₁ * q₂) ∈ T := by
    have hmem := liePoissonBracket_mem_shiftPairTarget hp₃ hq₃ h₃₃
    rcases ha3 : a.2.2 with _ | k₃ <;> rcases hb3 : b.2.2 with _ | l₃
    · exact zero_mul_mem_of_bot (by rwa [ha3] at hmem)
    · exact zero_mul_mem_of_bot (by rwa [ha3] at hmem)
    · exact zero_mul_mem_of_bot (by rwa [ha3, hb3] at hmem)
    · rw [ha3, hb3] at hmem
      change liePoissonBracket R L p₃ q₃ ∈
        pieceRange L₃ ^ k₃ * pieceRange L₃ ^ l₃ * pieceRange M₃₃ at hmem
      rw [← pow_add, show k₃ + l₃ = a.2.2 + b.2.2 - 2 by omega] at hmem
      refine hRight (by omega) ?_
      rw [show liePoissonBracket R L p₃ q₃ * (p₁ * p₂ * q₁ * q₂) =
        (p₁ * q₁) * (p₂ * q₂) * liePoissonBracket R L p₃ q₃ by ring]
      exact Submodule.mul_mem_mul
        (Submodule.mul_mem_mul (mul_mem_pow_add hp₁ hq₁) (mul_mem_pow_add hp₂ hq₂)) hmem
  have hexpand : liePoissonBracket R L (p₁ * p₂ * p₃) (q₁ * q₂ * q₃) =
      liePoissonBracket R L p₁ q₁ * (p₂ * p₃ * q₂ * q₃) +
        liePoissonBracket R L p₁ q₃ * (p₂ * p₃ * q₁ * q₂) +
        liePoissonBracket R L p₃ q₁ * (p₁ * p₂ * q₂ * q₃) +
        liePoissonBracket R L p₂ q₂ * (p₁ * p₃ * q₁ * q₃) +
        liePoissonBracket R L p₂ q₃ * (p₁ * p₃ * q₁ * q₂) +
        liePoissonBracket R L p₃ q₂ * (p₁ * p₂ * q₁ * q₃) +
        liePoissonBracket R L p₃ q₃ * (p₁ * p₂ * q₁ * q₂) := by
    simp only [hB.leibniz_left, hB.leibniz_right, h12, h21]
    ring
  rw [hexpand]
  exact T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem h11 h13) h31) h22)
    h23) h32) h33_mem

private lemma liePoissonBracket_tridegree_mem_shift {L₁ L₂ : LieSubalgebra R L} {L₃ : Submodule R L}
    (h₁₂ : ∀ x ∈ L₁, ∀ y ∈ L₂, ⁅x, y⁆ = 0)
    (h₁₃ : ∀ x ∈ L₁, ∀ z ∈ L₃, ⁅x, z⁆ ∈ L₃)
    (h₂₃ : ∀ y ∈ L₂, ∀ z ∈ L₃, ⁅y, z⁆ ∈ L₃)
    {M₃₃ : Submodule R L} (h₃₃ : ∀ z₁ ∈ L₃, ∀ z₂ ∈ L₃, ⁅z₁, z₂⁆ ∈ M₃₃)
    {a b : ℕ × ℕ × ℕ} {p q : SymmetricAlgebra R L}
    (hp : p ∈ tridegreeSubmodule L₁ L₂ L₃ a) (hq : q ∈ tridegreeSubmodule L₁ L₂ L₃ b)
    {T : Submodule R (SymmetricAlgebra R L)}
    (hLeft : 1 ≤ a.1 + b.1 →
      tridegreeSubmodule L₁ L₂ L₃ (a.1 + b.1 - 1, a.2.1 + b.2.1, a.2.2 + b.2.2) ≤ T)
    (hMid : 1 ≤ a.2.1 + b.2.1 →
      tridegreeSubmodule L₁ L₂ L₃ (a.1 + b.1, a.2.1 + b.2.1 - 1, a.2.2 + b.2.2) ≤ T)
    (hRight : 2 ≤ a.2.2 + b.2.2 →
      pieceRange L₁.toSubmodule ^ (a.1 + b.1) * pieceRange L₂.toSubmodule ^ (a.2.1 + b.2.1) *
        (pieceRange L₃ ^ (a.2.2 + b.2.2 - 2) * pieceRange M₃₃) ≤ T) :
    liePoissonBracket R L p q ∈ T := by
  rw [tridegreeSubmodule] at hp hq
  refine Submodule.mul_induction_on hp ?_ fun _ _ h₁ h₂ ↦ by
    rw [map_add, LinearMap.add_apply]; exact T.add_mem h₁ h₂
  intro p₁₂ hp₁₂ p₃ hp₃
  refine Submodule.mul_induction_on hp₁₂ ?_ fun _ _ h₁ h₂ ↦ by
    rw [add_mul, map_add, LinearMap.add_apply]; exact T.add_mem h₁ h₂
  intro p₁ hp₁ p₂ hp₂
  refine Submodule.mul_induction_on hq ?_ fun _ _ h₁ h₂ ↦ by rw [map_add]; exact T.add_mem h₁ h₂
  intro q₁₂ hq₁₂ q₃ hq₃
  refine Submodule.mul_induction_on hq₁₂ ?_ fun _ _ h₁ h₂ ↦ by
    rw [add_mul, map_add]; exact T.add_mem h₁ h₂
  intro q₁ hq₁ q₂ hq₂
  exact liePoissonBracket_pieces_mem_shift h₁₂ h₁₃ h₂₃ h₃₃ hp₁ hp₂ hp₃ hq₁ hq₂ hq₃
    hLeft hMid hRight

private lemma mul_shift_fst_eq (L₁ L₂ : LieSubalgebra R L) (L₃ : Submodule R L) (n₁ n₂ n₃ : ℕ) :
    pieceRange L₁.toSubmodule ^ n₁ * pieceRange L₂.toSubmodule ^ n₂ *
        (pieceRange L₃ ^ n₃ * pieceRange L₁.toSubmodule) =
      tridegreeSubmodule L₁ L₂ L₃ (n₁ + 1, n₂, n₃) := by
  rw [tridegreeSubmodule, pow_succ, Submodule.mul_comm (pieceRange L₃ ^ n₃),
    mul_assoc (pieceRange L₁.toSubmodule ^ n₁),
    mul_left_comm (pieceRange L₂.toSubmodule ^ n₂)]
  simp only [mul_assoc]

private lemma mul_shift_snd_eq (L₁ L₂ : LieSubalgebra R L) (L₃ : Submodule R L) (n₁ n₂ n₃ : ℕ) :
    pieceRange L₁.toSubmodule ^ n₁ * pieceRange L₂.toSubmodule ^ n₂ *
        (pieceRange L₃ ^ n₃ * pieceRange L₂.toSubmodule) =
      tridegreeSubmodule L₁ L₂ L₃ (n₁, n₂ + 1, n₃) := by
  rw [tridegreeSubmodule, pow_succ, Submodule.mul_comm (pieceRange L₃ ^ n₃)]
  simp only [mul_assoc]

private lemma le_iSup_tridegree {L₁ L₂ : LieSubalgebra R L} {L₃ : Submodule R L}
    {s : Finset (ℕ × ℕ × ℕ)} {k : ℕ × ℕ × ℕ} (hk : k ∈ s) :
    tridegreeSubmodule L₁ L₂ L₃ k ≤ ⨆ i ∈ s, tridegreeSubmodule L₁ L₂ L₃ i :=
  le_iSup_of_le k (le_iSup (fun _ ↦ tridegreeSubmodule L₁ L₂ L₃ k) hk)

/-- **Tridegree Poisson Bracket Shift Theorem**: under a trigraded splitting `(L₁, L₂, L₃)`, the
Lie--Poisson bracket `{p, q}` of multihomogeneous elements `p` of tridegree `a` and `q` of
tridegree `b` lies in the finite sum of tridegree submodules indexed by
`LieAlgebra.tridegreeShiftFinset a b`. -/
theorem liePoissonBracket_mem_tridegreeShift {L₁ L₂ : LieSubalgebra R L} {L₃ : Submodule R L}
    (hsplit : LieAlgebra.IsTrigradedSplitting L₁ L₂ L₃) {a b : ℕ × ℕ × ℕ}
    {p q : SymmetricAlgebra R L}
    (hp : p ∈ tridegreeSubmodule L₁ L₂ L₃ a) (hq : q ∈ tridegreeSubmodule L₁ L₂ L₃ b) :
    liePoissonBracket R L p q ∈
      ⨆ k ∈ LieAlgebra.tridegreeShiftFinset a b, tridegreeSubmodule L₁ L₂ L₃ k := by
  refine liePoissonBracket_tridegree_mem_shift hsplit.2.2.1 hsplit.2.2.2.1 hsplit.2.2.2.2.1
    hsplit.2.2.2.2.2 hp hq
    (fun h1 ↦ le_iSup_tridegree ((LieAlgebra.mem_tridegreeShiftFinset_iff a b _).mpr
      (Or.inl ⟨by dsimp; omega, rfl, rfl⟩)))
    (fun h2 ↦ le_iSup_tridegree ((LieAlgebra.mem_tridegreeShiftFinset_iff a b _).mpr
      (Or.inr (Or.inl ⟨rfl, by dsimp; omega, rfl⟩))))
    fun h3 ↦ ?_
  rw [pieceRange_sup, Submodule.mul_sup, Submodule.mul_sup]
  refine sup_le ?_ ?_
  · rw [mul_shift_fst_eq]
    exact le_iSup_tridegree ((LieAlgebra.mem_tridegreeShiftFinset_iff a b _).mpr
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by dsimp; omega⟩))))
  · rw [mul_shift_snd_eq]
    exact le_iSup_tridegree ((LieAlgebra.mem_tridegreeShiftFinset_iff a b _).mpr
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by dsimp; omega⟩))))

/-- Left specialization of `liePoissonBracket_mem_tridegreeShift` when `[L₃, L₃] ≤ L₁`: the
fourth shift branch `(a₁+b₁, a₂+b₂+1, a₃+b₃-2)` is omitted. -/
theorem liePoissonBracket_mem_tridegreeShift_left {L₁ L₂ : LieSubalgebra R L} {L₃ : Submodule R L}
    (hsplit : LieAlgebra.IsTrigradedSplitting L₁ L₂ L₃)
    (h₃₃ : ∀ z₁ ∈ L₃, ∀ z₂ ∈ L₃, ⁅z₁, z₂⁆ ∈ L₁)
    {a b : ℕ × ℕ × ℕ} {p q : SymmetricAlgebra R L}
    (hp : p ∈ tridegreeSubmodule L₁ L₂ L₃ a) (hq : q ∈ tridegreeSubmodule L₁ L₂ L₃ b) :
    liePoissonBracket R L p q ∈
      ⨆ k ∈ LieAlgebra.tridegreeShiftLeftFinset a b, tridegreeSubmodule L₁ L₂ L₃ k := by
  refine liePoissonBracket_tridegree_mem_shift hsplit.2.2.1 hsplit.2.2.2.1 hsplit.2.2.2.2.1
    h₃₃ hp hq
    (fun h1 ↦ le_iSup_tridegree ((LieAlgebra.mem_tridegreeShiftLeftFinset_iff a b _).mpr
      (Or.inl ⟨by dsimp; omega, rfl, rfl⟩)))
    (fun h2 ↦ le_iSup_tridegree ((LieAlgebra.mem_tridegreeShiftLeftFinset_iff a b _).mpr
      (Or.inr (Or.inl ⟨rfl, by dsimp; omega, rfl⟩))))
    fun h3 ↦ ?_
  rw [mul_shift_fst_eq]
  exact le_iSup_tridegree ((LieAlgebra.mem_tridegreeShiftLeftFinset_iff a b _).mpr
    (Or.inr (Or.inr ⟨rfl, rfl, by dsimp; omega⟩)))

/-- Right specialization of `liePoissonBracket_mem_tridegreeShift` when `[L₃, L₃] ≤ L₂`: the
third shift branch `(a₁+b₁+1, a₂+b₂, a₃+b₃-2)` is omitted. -/
theorem liePoissonBracket_mem_tridegreeShift_right {L₁ L₂ : LieSubalgebra R L} {L₃ : Submodule R L}
    (hsplit : LieAlgebra.IsTrigradedSplitting L₁ L₂ L₃)
    (h₃₃ : ∀ z₁ ∈ L₃, ∀ z₂ ∈ L₃, ⁅z₁, z₂⁆ ∈ L₂)
    {a b : ℕ × ℕ × ℕ} {p q : SymmetricAlgebra R L}
    (hp : p ∈ tridegreeSubmodule L₁ L₂ L₃ a) (hq : q ∈ tridegreeSubmodule L₁ L₂ L₃ b) :
    liePoissonBracket R L p q ∈
      ⨆ k ∈ LieAlgebra.tridegreeShiftRightFinset a b, tridegreeSubmodule L₁ L₂ L₃ k := by
  refine liePoissonBracket_tridegree_mem_shift hsplit.2.2.1 hsplit.2.2.2.1 hsplit.2.2.2.2.1
    h₃₃ hp hq
    (fun h1 ↦ le_iSup_tridegree ((LieAlgebra.mem_tridegreeShiftRightFinset_iff a b _).mpr
      (Or.inl ⟨by dsimp; omega, rfl, rfl⟩)))
    (fun h2 ↦ le_iSup_tridegree ((LieAlgebra.mem_tridegreeShiftRightFinset_iff a b _).mpr
      (Or.inr (Or.inl ⟨rfl, by dsimp; omega, rfl⟩))))
    fun h3 ↦ ?_
  rw [mul_shift_snd_eq]
  exact le_iSup_tridegree ((LieAlgebra.mem_tridegreeShiftRightFinset_iff a b _).mpr
    (Or.inr (Or.inr ⟨rfl, rfl, by dsimp; omega⟩)))

end Tridegree

end SymmetricAlgebra

namespace MvPolynomial

section TridegreeMvPolynomial

variable (σ₁ σ₂ σ₃ R : Type*) [CommSemiring R]

/-- Weight function counting `σ₁`-degree in `MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R`. -/
def tridegreeWeightFst : σ₁ ⊕ σ₂ ⊕ σ₃ → ℕ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)

/-- Weight function counting `σ₂`-degree in `MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R`. -/
def tridegreeWeightSnd : σ₁ ⊕ σ₂ ⊕ σ₃ → ℕ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))

/-- Weight function counting `σ₃`-degree in `MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R`. -/
def tridegreeWeightThd : σ₁ ⊕ σ₂ ⊕ σ₃ → ℕ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))

/-- The `(d.1, d.2.1, d.2.2)`-multihomogeneous submodule of `MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R`
consisting of polynomials whose monomials have total degree `d.1` in `σ₁`, `d.2.1` in `σ₂`, and
`d.2.2` in `σ₃`. -/
noncomputable def tridegreeSubmodule (d : ℕ × ℕ × ℕ) :
    Submodule R (MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R) :=
  weightedHomogeneousSubmodule R (tridegreeWeightFst σ₁ σ₂ σ₃) d.1 ⊓
    weightedHomogeneousSubmodule R (tridegreeWeightSnd σ₁ σ₂ σ₃) d.2.1 ⊓
    weightedHomogeneousSubmodule R (tridegreeWeightThd σ₁ σ₂ σ₃) d.2.2

variable {σ₁ σ₂ σ₃ R}

/-- Membership characterization of `MvPolynomial.tridegreeSubmodule`. -/
@[simp, grind =]
theorem mem_tridegreeSubmodule_iff {d : ℕ × ℕ × ℕ} {f : MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R} :
    f ∈ tridegreeSubmodule σ₁ σ₂ σ₃ R d ↔
      IsWeightedHomogeneous (tridegreeWeightFst σ₁ σ₂ σ₃) f d.1 ∧
        IsWeightedHomogeneous (tridegreeWeightSnd σ₁ σ₂ σ₃) f d.2.1 ∧
        IsWeightedHomogeneous (tridegreeWeightThd σ₁ σ₂ σ₃) f d.2.2 := by
  simp only [tridegreeSubmodule, Submodule.mem_inf, mem_weightedHomogeneousSubmodule, and_assoc]

/-- The polynomial `1` belongs to `MvPolynomial.tridegreeSubmodule σ₁ σ₂ σ₃ R (0, 0, 0)`. -/
theorem one_mem_tridegreeSubmodule_zero :
    (1 : MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R) ∈ tridegreeSubmodule σ₁ σ₂ σ₃ R (0, 0, 0) :=
  mem_tridegreeSubmodule_iff.mpr
    ⟨isWeightedHomogeneous_one _ _, isWeightedHomogeneous_one _ _, isWeightedHomogeneous_one _ _⟩

/-- Every scalar `C r` belongs to `MvPolynomial.tridegreeSubmodule σ₁ σ₂ σ₃ R (0, 0, 0)`. -/
theorem C_mem_tridegreeSubmodule_zero (r : R) :
    (C r : MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R) ∈ tridegreeSubmodule σ₁ σ₂ σ₃ R (0, 0, 0) :=
  mem_tridegreeSubmodule_iff.mpr
    ⟨isWeightedHomogeneous_C _ _, isWeightedHomogeneous_C _ _, isWeightedHomogeneous_C _ _⟩

/-- A variable `X (.inl i)` belongs to `MvPolynomial.tridegreeSubmodule σ₁ σ₂ σ₃ R (1, 0, 0)`. -/
theorem X_inl_mem_tridegreeSubmodule (i : σ₁) :
    (X (.inl i) : MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R) ∈ tridegreeSubmodule σ₁ σ₂ σ₃ R (1, 0, 0) :=
  mem_tridegreeSubmodule_iff.mpr
    ⟨by simpa [tridegreeWeightFst] using
        isWeightedHomogeneous_X R (tridegreeWeightFst σ₁ σ₂ σ₃) (.inl i),
     by simpa [tridegreeWeightSnd] using
        isWeightedHomogeneous_X R (tridegreeWeightSnd σ₁ σ₂ σ₃) (.inl i),
     by simpa [tridegreeWeightThd] using
        isWeightedHomogeneous_X R (tridegreeWeightThd σ₁ σ₂ σ₃) (.inl i)⟩

/-- A variable `X (.inr (.inl j))` belongs to
`MvPolynomial.tridegreeSubmodule σ₁ σ₂ σ₃ R (0, 1, 0)`. -/
theorem X_inr_inl_mem_tridegreeSubmodule (j : σ₂) :
    (X (.inr (.inl j)) : MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R) ∈
      tridegreeSubmodule σ₁ σ₂ σ₃ R (0, 1, 0) :=
  mem_tridegreeSubmodule_iff.mpr
    ⟨by simpa [tridegreeWeightFst] using
        isWeightedHomogeneous_X R (tridegreeWeightFst σ₁ σ₂ σ₃) (.inr (.inl j)),
     by simpa [tridegreeWeightSnd] using
        isWeightedHomogeneous_X R (tridegreeWeightSnd σ₁ σ₂ σ₃) (.inr (.inl j)),
     by simpa [tridegreeWeightThd] using
        isWeightedHomogeneous_X R (tridegreeWeightThd σ₁ σ₂ σ₃) (.inr (.inl j))⟩

/-- A variable `X (.inr (.inr k))` belongs to
`MvPolynomial.tridegreeSubmodule σ₁ σ₂ σ₃ R (0, 0, 1)`. -/
theorem X_inr_inr_mem_tridegreeSubmodule (k : σ₃) :
    (X (.inr (.inr k)) : MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R) ∈
      tridegreeSubmodule σ₁ σ₂ σ₃ R (0, 0, 1) :=
  mem_tridegreeSubmodule_iff.mpr
    ⟨by simpa [tridegreeWeightFst] using
        isWeightedHomogeneous_X R (tridegreeWeightFst σ₁ σ₂ σ₃) (.inr (.inr k)),
     by simpa [tridegreeWeightSnd] using
        isWeightedHomogeneous_X R (tridegreeWeightSnd σ₁ σ₂ σ₃) (.inr (.inr k)),
     by simpa [tridegreeWeightThd] using
        isWeightedHomogeneous_X R (tridegreeWeightThd σ₁ σ₂ σ₃) (.inr (.inr k))⟩

/-- Multiplication in `MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R` adds tridegrees componentwise. -/
theorem mul_mem_tridegreeSubmodule {a b : ℕ × ℕ × ℕ} {f g : MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R}
    (hf : f ∈ tridegreeSubmodule σ₁ σ₂ σ₃ R a) (hg : g ∈ tridegreeSubmodule σ₁ σ₂ σ₃ R b) :
    f * g ∈ tridegreeSubmodule σ₁ σ₂ σ₃ R (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2) := by
  rw [mem_tridegreeSubmodule_iff] at hf hg ⊢
  exact ⟨hf.1.mul hg.1, hf.2.1.mul hg.2.1, hf.2.2.mul hg.2.2⟩

private lemma monomial_mem_span_pow (e : σ₁ ⊕ σ₂ ⊕ σ₃ →₀ ℕ) (c : R) :
    monomial e c ∈
      Submodule.span R
          (Set.range fun i : σ₁ ↦ (X (.inl i) : MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R)) ^
          Finsupp.weight (tridegreeWeightFst σ₁ σ₂ σ₃) e *
        Submodule.span R
          (Set.range fun j : σ₂ ↦ (X (.inr (.inl j)) : MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R)) ^
          Finsupp.weight (tridegreeWeightSnd σ₁ σ₂ σ₃) e *
        Submodule.span R
          (Set.range fun k : σ₃ ↦ (X (.inr (.inr k)) : MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R)) ^
          Finsupp.weight (tridegreeWeightThd σ₁ σ₂ σ₃) e := by
  classical
  set S₁ : Submodule R (MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R) :=
    Submodule.span R (Set.range fun i : σ₁ ↦ X (.inl i))
  set S₂ : Submodule R (MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R) :=
    Submodule.span R (Set.range fun j : σ₂ ↦ X (.inr (.inl j)))
  set S₃ : Submodule R (MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R) :=
    Submodule.span R (Set.range fun k : σ₃ ↦ X (.inr (.inr k)))
  induction e using Finsupp.induction with
  | zero =>
    simp only [map_zero, pow_zero, mul_one, monomial_zero']
    exact Submodule.mem_one.mpr ⟨c, rfl⟩
  | single_add s n e _ _ ih =>
    rw [← one_mul c, ← monomial_mul_monomial, ← X_pow_eq_monomial]
    have hw (w : σ₁ ⊕ σ₂ ⊕ σ₃ → ℕ) :
        Finsupp.weight w (Finsupp.single s n + e) = n * w s + Finsupp.weight w e := by
      simp [map_add, Finsupp.weight_apply, Finsupp.sum_single_index, smul_eq_mul]
    rcases s with i | j | k
    · have h1 : tridegreeWeightFst σ₁ σ₂ σ₃ (.inl i) = 1 := rfl
      have h2 : tridegreeWeightSnd σ₁ σ₂ σ₃ (.inl i) = 0 := rfl
      have h3 : tridegreeWeightThd σ₁ σ₂ σ₃ (.inl i) = 0 := rfl
      rw [hw, hw, hw, h1, h2, h3, mul_one, mul_zero, zero_add, zero_add, pow_add]
      have hx : (X (.inl i) : MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R) ^ n ∈ S₁ ^ n :=
        Submodule.pow_mem_pow S₁ (Submodule.subset_span (Set.mem_range_self i)) n
      have hsub : S₁ ^ n * (S₁ ^ Finsupp.weight (tridegreeWeightFst σ₁ σ₂ σ₃) e *
            S₂ ^ Finsupp.weight (tridegreeWeightSnd σ₁ σ₂ σ₃) e *
            S₃ ^ Finsupp.weight (tridegreeWeightThd σ₁ σ₂ σ₃) e) =
          (S₁ ^ n * S₁ ^ Finsupp.weight (tridegreeWeightFst σ₁ σ₂ σ₃) e) *
            S₂ ^ Finsupp.weight (tridegreeWeightSnd σ₁ σ₂ σ₃) e *
            S₃ ^ Finsupp.weight (tridegreeWeightThd σ₁ σ₂ σ₃) e := by
        simp only [mul_assoc]
      rw [← hsub]
      exact Submodule.mul_mem_mul hx ih
    · have h1 : tridegreeWeightFst σ₁ σ₂ σ₃ (.inr (.inl j)) = 0 := rfl
      have h2 : tridegreeWeightSnd σ₁ σ₂ σ₃ (.inr (.inl j)) = 1 := rfl
      have h3 : tridegreeWeightThd σ₁ σ₂ σ₃ (.inr (.inl j)) = 0 := rfl
      rw [hw, hw, hw, h1, h2, h3, mul_one, mul_zero, zero_add, zero_add, pow_add]
      have hx : (X (.inr (.inl j)) : MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R) ^ n ∈ S₂ ^ n :=
        Submodule.pow_mem_pow S₂ (Submodule.subset_span (Set.mem_range_self j)) n
      have hsub : S₂ ^ n * (S₁ ^ Finsupp.weight (tridegreeWeightFst σ₁ σ₂ σ₃) e *
            S₂ ^ Finsupp.weight (tridegreeWeightSnd σ₁ σ₂ σ₃) e *
            S₃ ^ Finsupp.weight (tridegreeWeightThd σ₁ σ₂ σ₃) e) =
          S₁ ^ Finsupp.weight (tridegreeWeightFst σ₁ σ₂ σ₃) e *
            (S₂ ^ n * S₂ ^ Finsupp.weight (tridegreeWeightSnd σ₁ σ₂ σ₃) e) *
            S₃ ^ Finsupp.weight (tridegreeWeightThd σ₁ σ₂ σ₃) e := by
        rw [← mul_assoc, Submodule.mul_comm (S₂ ^ n), mul_assoc (S₁ ^ _),
          Submodule.mul_comm (S₂ ^ Finsupp.weight _ e)]
      rw [← hsub]
      exact Submodule.mul_mem_mul hx ih
    · have h1 : tridegreeWeightFst σ₁ σ₂ σ₃ (.inr (.inr k)) = 0 := rfl
      have h2 : tridegreeWeightSnd σ₁ σ₂ σ₃ (.inr (.inr k)) = 0 := rfl
      have h3 : tridegreeWeightThd σ₁ σ₂ σ₃ (.inr (.inr k)) = 1 := rfl
      rw [hw, hw, hw, h1, h2, h3, mul_one, mul_zero, zero_add, zero_add, pow_add]
      have hx : (X (.inr (.inr k)) : MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R) ^ n ∈ S₃ ^ n :=
        Submodule.pow_mem_pow S₃ (Submodule.subset_span (Set.mem_range_self k)) n
      have hsub : S₃ ^ n * (S₁ ^ Finsupp.weight (tridegreeWeightFst σ₁ σ₂ σ₃) e *
            S₂ ^ Finsupp.weight (tridegreeWeightSnd σ₁ σ₂ σ₃) e *
            S₃ ^ Finsupp.weight (tridegreeWeightThd σ₁ σ₂ σ₃) e) =
          S₁ ^ Finsupp.weight (tridegreeWeightFst σ₁ σ₂ σ₃) e *
            S₂ ^ Finsupp.weight (tridegreeWeightSnd σ₁ σ₂ σ₃) e *
            (S₃ ^ n * S₃ ^ Finsupp.weight (tridegreeWeightThd σ₁ σ₂ σ₃) e) := by
        rw [Submodule.mul_comm (S₃ ^ n), mul_assoc (S₁ ^ _ * S₂ ^ _),
          Submodule.mul_comm (S₃ ^ Finsupp.weight _ e) (S₃ ^ n)]
      rw [← hsub]
      exact Submodule.mul_mem_mul hx ih

/-- Monomial factorization of `MvPolynomial.tridegreeSubmodule` in terms of coordinate block
submodules. -/
theorem tridegreeSubmodule_eq_span_pow (d : ℕ × ℕ × ℕ) :
    tridegreeSubmodule σ₁ σ₂ σ₃ R d =
      Submodule.span R (Set.range fun i : σ₁ ↦ (X (.inl i) : MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R)) ^
          d.1 *
        Submodule.span R
          (Set.range fun j : σ₂ ↦ (X (.inr (.inl j)) : MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R)) ^ d.2.1 *
        Submodule.span R
          (Set.range fun k : σ₃ ↦ (X (.inr (.inr k)) : MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R)) ^ d.2.2 := by
  classical
  let S₁ : Submodule R (MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R) :=
    Submodule.span R (Set.range fun i : σ₁ ↦ X (.inl i))
  let S₂ : Submodule R (MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R) :=
    Submodule.span R (Set.range fun j : σ₂ ↦ X (.inr (.inl j)))
  let S₃ : Submodule R (MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R) :=
    Submodule.span R (Set.range fun k : σ₃ ↦ X (.inr (.inr k)))
  apply le_antisymm
  · intro f hf
    rw [mem_tridegreeSubmodule_iff] at hf
    rw [f.as_sum]
    refine Submodule.sum_mem _ fun e he ↦ ?_
    have hce : f.coeff e ≠ 0 := mem_support_iff.mp he
    have hmon := monomial_mem_span_pow e (f.coeff e)
    rwa [hf.1 hce, hf.2.1 hce, hf.2.2 hce] at hmon
  · have hpow_le : ∀ (S : Submodule R (MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R)) (dp : ℕ × ℕ × ℕ)
        (_ : ∀ p ∈ S, p ∈ tridegreeSubmodule σ₁ σ₂ σ₃ R dp) (n : ℕ),
        S ^ n ≤ tridegreeSubmodule σ₁ σ₂ σ₃ R (n * dp.1, n * dp.2.1, n * dp.2.2) := by
      intro S dp hS n x hx
      induction hx using Submodule.pow_induction_on_left' with
      | algebraMap r => simpa using C_mem_tridegreeSubmodule_zero r
      | add _ _ _ _ _ ihu ihv => exact Submodule.add_mem _ ihu ihv
      | mem_mul m hm i _ _ ihv =>
        have hmul := mul_mem_tridegreeSubmodule (hS m hm) ihv
        have hEq : (dp.1 + i * dp.1, dp.2.1 + i * dp.2.1, dp.2.2 + i * dp.2.2) =
            (i.succ * dp.1, i.succ * dp.2.1, i.succ * dp.2.2) := by
          simp [Nat.succ_mul, Nat.add_comm]
        rwa [hEq] at hmul
    have h₁ : S₁ ^ d.1 ≤ tridegreeSubmodule σ₁ σ₂ σ₃ R (d.1, 0, 0) := by
      simpa using hpow_le S₁ (1, 0, 0) (fun p hp ↦ Submodule.span_le.mpr
        (by rintro _ ⟨i, rfl⟩; exact X_inl_mem_tridegreeSubmodule i) hp) d.1
    have h₂ : S₂ ^ d.2.1 ≤ tridegreeSubmodule σ₁ σ₂ σ₃ R (0, d.2.1, 0) := by
      simpa using hpow_le S₂ (0, 1, 0) (fun p hp ↦ Submodule.span_le.mpr
        (by rintro _ ⟨j, rfl⟩; exact X_inr_inl_mem_tridegreeSubmodule j) hp) d.2.1
    have h₃ : S₃ ^ d.2.2 ≤ tridegreeSubmodule σ₁ σ₂ σ₃ R (0, 0, d.2.2) := by
      simpa using hpow_le S₃ (0, 0, 1) (fun p hp ↦ Submodule.span_le.mpr
        (by rintro _ ⟨k, rfl⟩; exact X_inr_inr_mem_tridegreeSubmodule k) hp) d.2.2
    rw [Submodule.mul_le]
    intro x₁₂ hx₁₂ x₃ hx₃
    have hx₁₂' : x₁₂ ∈ tridegreeSubmodule σ₁ σ₂ σ₃ R (d.1, d.2.1, 0) := by
      refine Submodule.mul_induction_on hx₁₂ (fun a ha b hb ↦ ?_)
        (fun _ _ hu hv ↦ Submodule.add_mem _ hu hv)
      simpa using mul_mem_tridegreeSubmodule (h₁ ha) (h₂ hb)
    simpa using mul_mem_tridegreeSubmodule hx₁₂' (h₃ hx₃)

end TridegreeMvPolynomial

end MvPolynomial

namespace Module.Basis

section CoordinateTridegree

variable {σ₁ σ₂ σ₃ R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

private lemma adapted_piece_span {b : Module.Basis (σ₁ ⊕ σ₂ ⊕ σ₃) R L}
    {L₁ L₂ : LieSubalgebra R L} {L₃ : Submodule R L}
    (h₁ : ∀ i : σ₁, b (.inl i) ∈ L₁)
    (h₂ : ∀ j : σ₂, b (.inr (.inl j)) ∈ L₂)
    (h₃ : ∀ k : σ₃, b (.inr (.inr k)) ∈ L₃)
    (hcompl : IsCompl (L₁.toSubmodule ⊔ L₂.toSubmodule) L₃)
    (hdisj : Disjoint L₁.toSubmodule L₂.toSubmodule) :
    L₁.toSubmodule = Submodule.span R (Set.range fun i : σ₁ ↦ b (.inl i)) ∧
      L₂.toSubmodule = Submodule.span R (Set.range fun j : σ₂ ↦ b (.inr (.inl j))) ∧
      L₃ = Submodule.span R (Set.range fun k : σ₃ ↦ b (.inr (.inr k))) := by
  let S₁ := Submodule.span R (Set.range fun i : σ₁ ↦ b (.inl i))
  let S₂ := Submodule.span R (Set.range fun j : σ₂ ↦ b (.inr (.inl j)))
  let S₃ := Submodule.span R (Set.range fun k : σ₃ ↦ b (.inr (.inr k)))
  have hS₁ : S₁ ≤ L₁.toSubmodule := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h₁ i)
  have hS₂ : S₂ ≤ L₂.toSubmodule := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact h₂ j)
  have hS₃ : S₃ ≤ L₃ := Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact h₃ k)
  have hrepr : ∀ x : L, ∃ x₁ ∈ S₁, ∃ x₂ ∈ S₂, ∃ x₃ ∈ S₃, x = x₁ + x₂ + x₃ := fun x ↦ by
    have hs : x = ∑ s ∈ (b.repr x).support, b.repr x s • b s := by
      have hl := (b.linearCombination_repr x).symm
      rwa [Finsupp.linearCombination_apply, Finsupp.sum] at hl
    let p₁ := ∑ s ∈ (b.repr x).support,
      match s with | .inl i => b.repr x (.inl i) • b (.inl i) | .inr _ => 0
    let p₂ := ∑ s ∈ (b.repr x).support,
      match s with | .inr (.inl j) => b.repr x (.inr (.inl j)) • b (.inr (.inl j)) | _ => 0
    let p₃ := ∑ s ∈ (b.repr x).support,
      match s with | .inr (.inr k) => b.repr x (.inr (.inr k)) • b (.inr (.inr k)) | _ => 0
    refine ⟨p₁, Submodule.sum_mem _ fun s _ ↦ ?_, p₂, Submodule.sum_mem _ fun s _ ↦ ?_,
      p₃, Submodule.sum_mem _ fun s _ ↦ ?_, ?_⟩
    · rcases s with i | _ | _ <;>
        first | exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩) | exact S₁.zero_mem
    · rcases s with _ | j | _ <;>
        first | exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩) | exact S₂.zero_mem
    · rcases s with _ | _ | k <;>
        first | exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩) | exact S₃.zero_mem
    · rw [hs, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rcases s with i | j | k <;> simp
  have hx30 : ∀ {x₁ x₂ x₃ : L}, x₁ ∈ S₁ → x₂ ∈ S₂ → x₃ ∈ S₃ →
      x₁ + x₂ + x₃ ∈ L₁.toSubmodule ⊔ L₂.toSubmodule → x₃ = 0 :=
    fun {x₁ x₂ x₃} hx₁ hx₂ hx₃ hx12 ↦ by
      have hdiff : (x₁ + x₂) - (x₁ + x₂ + x₃) = -x₃ := by abel
      have hb : -x₃ ∈ (⊥ : Submodule R L) := hcompl.inf_eq_bot ▸
        ⟨hdiff ▸ Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left (hS₁ hx₁))
          (Submodule.mem_sup_right (hS₂ hx₂))) hx12, L₃.neg_mem (hS₃ hx₃)⟩
      exact neg_eq_zero.mp ((Submodule.mem_bot R).mp hb)
  refine ⟨le_antisymm (fun x hx ↦ ?_) hS₁, le_antisymm (fun x hx ↦ ?_) hS₂,
      le_antisymm (fun x hx ↦ ?_) hS₃⟩
  · obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, rfl⟩ := hrepr x
    have h3 : x₃ = 0 := hx30 hx₁ hx₂ hx₃ (Submodule.mem_sup_left hx)
    have h2 : x₂ = 0 := by
      have hx12 : x₁ + x₂ ∈ L₁.toSubmodule := by rw [h3, add_zero] at hx; exact hx
      exact (Submodule.mem_bot R).mp (hdisj.eq_bot ▸
        ⟨by simpa using L₁.toSubmodule.sub_mem hx12 (hS₁ hx₁), hS₂ hx₂⟩)
    rw [h2, h3, add_zero, add_zero]; exact hx₁
  · obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, rfl⟩ := hrepr x
    have h3 : x₃ = 0 := hx30 hx₁ hx₂ hx₃ (Submodule.mem_sup_right hx)
    have h1 : x₁ = 0 := by
      have hx12 : x₁ + x₂ ∈ L₂.toSubmodule := by rw [h3, add_zero] at hx; exact hx
      exact (Submodule.mem_bot R).mp (hdisj.eq_bot ▸
        ⟨hS₁ hx₁, by simpa using L₂.toSubmodule.sub_mem hx12 (hS₂ hx₂)⟩)
    rw [h1, h3, zero_add, add_zero]; exact hx₂
  · obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, rfl⟩ := hrepr x
    have hx12 : x₁ + x₂ ∈ (⊥ : Submodule R L) := hcompl.inf_eq_bot ▸
      ⟨Submodule.add_mem _ (Submodule.mem_sup_left (hS₁ hx₁))
        (Submodule.mem_sup_right (hS₂ hx₂)),
       by simpa using L₃.sub_mem hx (hS₃ hx₃)⟩
    rw [(Submodule.mem_bot R).mp hx12, zero_add]; exact hx₃

private lemma map_pieceRange_basis {σ τ : Type*}
    (b : Module.Basis σ R L) (f : τ → σ) (M : Submodule R L)
    (hMs : M = Submodule.span R (Set.range fun t ↦ b (f t))) :
    Submodule.map (SymmetricAlgebra.equivMvPolynomial b).toAlgHom.toLinearMap
        (LinearMap.range (SymmetricAlgebra.ι R L ∘ₗ M.subtype)) =
      Submodule.span R (Set.range fun t : τ ↦ (MvPolynomial.X (f t) : MvPolynomial σ R)) := by
  let e := (SymmetricAlgebra.equivMvPolynomial b).toAlgHom
  have hmap : Submodule.map e.toLinearMap
      (LinearMap.range (SymmetricAlgebra.ι R L ∘ₗ M.subtype)) =
      Submodule.span R (e '' (SymmetricAlgebra.ι R L '' Set.range fun t ↦ b (f t))) := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
      rw [hMs] at hx
      refine Submodule.span_induction (p := fun y _ ↦
        e (SymmetricAlgebra.ι R L y) ∈
          Submodule.span R (e '' (SymmetricAlgebra.ι R L '' Set.range fun t ↦ b (f t))))
        (fun y hy ↦ Submodule.subset_span ⟨_, ⟨y, hy, rfl⟩, rfl⟩) (by simp)
        (fun _ _ _ _ ha hb ↦ by simp only [map_add]; exact Submodule.add_mem _ ha hb)
        (fun r _ _ ha ↦ by simp only [map_smul]; exact Submodule.smul_mem _ r ha) hx
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨SymmetricAlgebra.ι R L y, ⟨⟨y, hMs ▸ Submodule.subset_span hy⟩, rfl⟩, rfl⟩
  rw [hmap]
  congr 1; ext p
  simp only [Set.mem_image, Set.mem_range, e, AlgEquiv.coe_toAlgHom]
  constructor
  · rintro ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩; exact ⟨t, by simp⟩
  · rintro ⟨t, rfl⟩; exact ⟨_, ⟨b (f t), ⟨t, rfl⟩, rfl⟩, by simp⟩

/-- Under an adapted basis `b : Module.Basis (σ₁ ⊕ σ₂ ⊕ σ₃) R L` for a trigraded splitting
`(L₁, L₂, L₃)`, `SymmetricAlgebra.equivMvPolynomial b` carries
`SymmetricAlgebra.tridegreeSubmodule L₁ L₂ L₃ d` onto
`MvPolynomial.tridegreeSubmodule σ₁ σ₂ σ₃ R d`. -/
theorem map_tridegreeSubmodule_equivMvPolynomial (b : Module.Basis (σ₁ ⊕ σ₂ ⊕ σ₃) R L)
    {L₁ L₂ : LieSubalgebra R L} {L₃ : Submodule R L}
    (h₁ : ∀ i : σ₁, b (.inl i) ∈ L₁)
    (h₂ : ∀ j : σ₂, b (.inr (.inl j)) ∈ L₂)
    (h₃ : ∀ k : σ₃, b (.inr (.inr k)) ∈ L₃)
    (hcompl : IsCompl (L₁.toSubmodule ⊔ L₂.toSubmodule) L₃)
    (hdisj : Disjoint L₁.toSubmodule L₂.toSubmodule) (d : ℕ × ℕ × ℕ) :
    (SymmetricAlgebra.tridegreeSubmodule L₁ L₂ L₃ d).map
        (SymmetricAlgebra.equivMvPolynomial b).toLinearMap =
      MvPolynomial.tridegreeSubmodule σ₁ σ₂ σ₃ R d := by
  obtain ⟨hs₁, hs₂, hs₃⟩ := adapted_piece_span h₁ h₂ h₃ hcompl hdisj
  change Submodule.map (SymmetricAlgebra.equivMvPolynomial b).toAlgHom.toLinearMap
      (SymmetricAlgebra.tridegreeSubmodule L₁ L₂ L₃ d) =
    MvPolynomial.tridegreeSubmodule σ₁ σ₂ σ₃ R d
  rw [SymmetricAlgebra.tridegreeSubmodule_def, MvPolynomial.tridegreeSubmodule_eq_span_pow,
    Submodule.map_mul, Submodule.map_mul, Submodule.map_pow, Submodule.map_pow,
    Submodule.map_pow, map_pieceRange_basis b Sum.inl L₁.toSubmodule hs₁,
    map_pieceRange_basis b (fun j ↦ .inr (.inl j)) L₂.toSubmodule hs₂,
    map_pieceRange_basis b (fun k ↦ .inr (.inr k)) L₃ hs₃]

/-- Membership of `p : SymmetricAlgebra R L` in `tridegreeSubmodule L₁ L₂ L₃ d` transfers across
an adapted basis equivalence `SymmetricAlgebra.equivMvPolynomial b`. -/
theorem equivMvPolynomial_mem_tridegreeSubmodule_iff (b : Module.Basis (σ₁ ⊕ σ₂ ⊕ σ₃) R L)
    {L₁ L₂ : LieSubalgebra R L} {L₃ : Submodule R L}
    (h₁ : ∀ i : σ₁, b (.inl i) ∈ L₁)
    (h₂ : ∀ j : σ₂, b (.inr (.inl j)) ∈ L₂)
    (h₃ : ∀ k : σ₃, b (.inr (.inr k)) ∈ L₃)
    (hcompl : IsCompl (L₁.toSubmodule ⊔ L₂.toSubmodule) L₃)
    (hdisj : Disjoint L₁.toSubmodule L₂.toSubmodule) {d : ℕ × ℕ × ℕ}
    {p : SymmetricAlgebra R L} :
    SymmetricAlgebra.equivMvPolynomial b p ∈ MvPolynomial.tridegreeSubmodule σ₁ σ₂ σ₃ R d ↔
      p ∈ SymmetricAlgebra.tridegreeSubmodule L₁ L₂ L₃ d := by
  rw [← map_tridegreeSubmodule_equivMvPolynomial b h₁ h₂ h₃ hcompl hdisj d,
    Submodule.mem_map_equiv (e := (SymmetricAlgebra.equivMvPolynomial b).toLinearEquiv)]
  simp

/-- Coordinate version of the **Tridegree Poisson Bracket Shift Theorem** inside
`MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R` for an adapted basis `b` of a trigraded splitting `(L₁, L₂, L₃)`.
-/
theorem liePoissonBracket_mem_tridegreeShift (b : Module.Basis (σ₁ ⊕ σ₂ ⊕ σ₃) R L)
    {L₁ L₂ : LieSubalgebra R L} {L₃ : Submodule R L}
    (hsplit : LieAlgebra.IsTrigradedSplitting L₁ L₂ L₃)
    (h₁ : ∀ i : σ₁, b (.inl i) ∈ L₁)
    (h₂ : ∀ j : σ₂, b (.inr (.inl j)) ∈ L₂)
    (h₃ : ∀ k : σ₃, b (.inr (.inr k)) ∈ L₃)
    {a b_deg : ℕ × ℕ × ℕ} {f g : MvPolynomial (σ₁ ⊕ σ₂ ⊕ σ₃) R}
    (hf : f ∈ MvPolynomial.tridegreeSubmodule σ₁ σ₂ σ₃ R a)
    (hg : g ∈ MvPolynomial.tridegreeSubmodule σ₁ σ₂ σ₃ R b_deg) :
    b.liePoissonBracket f g ∈
      ⨆ k ∈ LieAlgebra.tridegreeShiftFinset a b_deg,
        MvPolynomial.tridegreeSubmodule σ₁ σ₂ σ₃ R k := by
  let e := SymmetricAlgebra.equivMvPolynomial b
  have hfp : e.symm f ∈ SymmetricAlgebra.tridegreeSubmodule L₁ L₂ L₃ a :=
    (equivMvPolynomial_mem_tridegreeSubmodule_iff b h₁ h₂ h₃ hsplit.1 hsplit.2.1).mp (by
      simpa [e] using hf)
  have hgp : e.symm g ∈ SymmetricAlgebra.tridegreeSubmodule L₁ L₂ L₃ b_deg :=
    (equivMvPolynomial_mem_tridegreeSubmodule_iff b h₁ h₂ h₃ hsplit.1 hsplit.2.1).mp (by
      simpa [e] using hg)
  have hmem := SymmetricAlgebra.liePoissonBracket_mem_tridegreeShift hsplit hfp hgp
  have hhom := (LinearMap.isPoissonAlgHom_iff _ _ _).mp b.isPoissonAlgHom_equivMvPolynomial
    (e.symm f) (e.symm g)
  have hfg : e (SymmetricAlgebra.liePoissonBracket R L (e.symm f) (e.symm g)) =
      b.liePoissonBracket f g := by simpa [e] using hhom
  rw [← hfg]
  have hmapped : (e.toLinearMap) (SymmetricAlgebra.liePoissonBracket R L (e.symm f) (e.symm g)) ∈
      Submodule.map e.toLinearMap
        (⨆ k ∈ LieAlgebra.tridegreeShiftFinset a b_deg,
          SymmetricAlgebra.tridegreeSubmodule L₁ L₂ L₃ k) :=
    Submodule.mem_map_of_mem hmem
  simpa [e, Submodule.map_iSup, map_tridegreeSubmodule_equivMvPolynomial b h₁ h₂ h₃
    hsplit.1 hsplit.2.1] using hmapped

end CoordinateTridegree

end Module.Basis

namespace LieAlgebra

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

private noncomputable def prodSl2Basis (R : Type*) [CommRing R] :
    Module.Basis (Unit ⊕ Unit ⊕ Fin 2) R (R × SpecialLinear.sl (Fin 2) R) :=
  ((Module.Basis.singleton Unit R).prod (TauCeti.slFinTwoBasis R)).reindex
    { toFun := fun | .inl u => .inr (.inl u) | .inr 0 => .inr (.inr 0)
                   | .inr 1 => .inr (.inr 1) | .inr 2 => .inl ()
      invFun := fun | .inl () => .inr 2 | .inr (.inl u) => .inl u
                    | .inr (.inr 0) => .inr 0 | .inr (.inr 1) => .inr 1
      left_inv := fun | .inl _ => rfl | .inr k => by fin_cases k <;> rfl
      right_inv := fun | .inl _ | .inr (.inl _) => rfl | .inr (.inr k) => by fin_cases k <;> rfl }

private lemma prodSl2_hef (R : Type*) [CommRing R] :
    ⁅((0 : R), SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : R)),
      ((0 : R), SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : R))⁆ =
      ((0 : R), SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : R)) :=
  Prod.ext (by simp) (TauCeti.lie_single_single_eq_singleSubSingle zero_ne_one (1 : R))

private lemma lieSpan_singleton_toSubmodule {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x : L) : (LieSubalgebra.lieSpan R L {x}).toSubmodule = Submodule.span R {x} := by
  apply le_antisymm
  · let M : LieSubalgebra R L :=
      { Submodule.span R {x} with
        lie_mem' := fun {a b} ha hb ↦ by
          change a ∈ Submodule.span R {x} at ha
          change b ∈ Submodule.span R {x} at hb
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
          obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hb
          simp only [smul_lie, lie_smul, lie_self, smul_zero]; exact Submodule.zero_mem _ }
    exact LieSubalgebra.lieSpan_le (K := M) |>.mpr fun _ hx ↦ hx ▸ Submodule.subset_span rfl
  · exact Submodule.span_le.mpr fun _ hx ↦ hx ▸ LieSubalgebra.subset_lieSpan rfl

/-- Positive witness for `LieAlgebra.IsTrigradedSplitting` over any nontrivial commutative ring
`R`: on `R × sl (Fin 2) R`, `L₁ = {0} × span {h}`, `L₂ = R × {0}`, and `L₃ = {0} × span {e, f}`
satisfy `IsTrigradedSplitting L₁ L₂ L₃` with `[L₃, L₃] ≤ L₁` (and all three summands nontrivial).
-/
theorem isTrigradedSplitting_prod_slFinTwo (R : Type*) [CommRing R] [Nontrivial R] :
    let h : R × SpecialLinear.sl (Fin 2) R := (0, SpecialLinear.singleSubSingle 0 1 1)
    let e : R × SpecialLinear.sl (Fin 2) R := (0, SpecialLinear.single 0 1 zero_ne_one 1)
    let f : R × SpecialLinear.sl (Fin 2) R := (0, SpecialLinear.single 1 0 one_ne_zero 1)
    let L₁ : LieSubalgebra R (R × SpecialLinear.sl (Fin 2) R) := LieSubalgebra.lieSpan R _ {h}
    let L₂ : LieSubalgebra R (R × SpecialLinear.sl (Fin 2) R) :=
      LieSubalgebra.lieSpan R _ {((1 : R), (0 : SpecialLinear.sl (Fin 2) R))}
    let L₃ : Submodule R (R × SpecialLinear.sl (Fin 2) R) := Submodule.span R {e, f}
    IsTrigradedSplitting L₁ L₂ L₃ ∧
      (∀ z₁ ∈ L₃, ∀ z₂ ∈ L₃, ⁅z₁, z₂⁆ ∈ L₁) ∧
      (∃ x ∈ L₁, x ≠ 0) ∧ (∃ y ∈ L₂, y ≠ 0) ∧ (∃ z ∈ L₃, z ≠ 0) ∧
      SymmetricAlgebra.liePoissonBracket R _
          (SymmetricAlgebra.ι R _ e) (SymmetricAlgebra.ι R _ f) ∈
        SymmetricAlgebra.tridegreeSubmodule L₁ L₂ L₃ (1, 0, 0) := by
  intro h e f L₁ L₂ L₃
  have hh_mem : h ∈ L₁ := LieSubalgebra.subset_lieSpan rfl
  have h1_mem : ((1 : R), (0 : SpecialLinear.sl (Fin 2) R)) ∈ L₂ :=
    LieSubalgebra.subset_lieSpan rfl
  have he_mem : e ∈ L₃ := Submodule.subset_span (Set.mem_insert _ _)
  have hf_mem : f ∈ L₃ := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have hL₁_span : L₁.toSubmodule = Submodule.span R {h} := lieSpan_singleton_toSubmodule h
  have hL₂_span : L₂.toSubmodule =
      Submodule.span R {((1 : R), (0 : SpecialLinear.sl (Fin 2) R))} :=
    lieSpan_singleton_toSubmodule _
  have hL₁_decomp : ∀ x ∈ L₁, ∃ r : R, x = r • h := fun x hx ↦ by
    rw [← LieSubalgebra.mem_toSubmodule, hL₁_span] at hx
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx; exact ⟨r, hr.symm⟩
  have hL₂_decomp : ∀ y ∈ L₂, ∃ r : R, y = (r, 0) := fun y hy ↦ by
    rw [← LieSubalgebra.mem_toSubmodule, hL₂_span] at hy
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hy; exact ⟨r, by simpa using hr.symm⟩
  have hL₃_decomp : ∀ z ∈ L₃, ∃ r s : R, z = r • e + s • f := fun z hz ↦ by
    obtain ⟨r, w, hw, rfl⟩ := Submodule.mem_span_insert.mp hz
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hw; exact ⟨r, s, rfl⟩
  have he_ne_0 : e ≠ 0 := fun h0 ↦ by
    simpa [e] using congrArg (fun p : R × SpecialLinear.sl (Fin 2) R ↦ p.2.val 0 1) h0
  have hh_ne_0 : h ≠ 0 := fun h0 ↦ by
    simpa [h] using congrArg (fun p : R × SpecialLinear.sl (Fin 2) R ↦ p.2.val 0 0) h0
  have h1_ne_0 : ((1 : R), (0 : SpecialLinear.sl (Fin 2) R)) ≠ 0 :=
    fun h0 ↦ one_ne_zero (congrArg Prod.fst h0)
  have hcompl : IsCompl (L₁.toSubmodule ⊔ L₂.toSubmodule) L₃ := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, A⟩ ⟨h12, h3⟩
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h12
      obtain ⟨r, rfl⟩ := hL₁_decomp u hu
      obtain ⟨t, rfl⟩ := hL₂_decomp v hv
      obtain ⟨p, q, hpq⟩ := hL₃_decomp (a, A) h3
      have hfst : t = 0 := by simpa [h, e, f] using congrArg Prod.fst (huv.trans hpq)
      have h00 : r = 0 := by
        simpa [h, e, f] using
          congrArg (fun X : R × SpecialLinear.sl (Fin 2) R ↦ X.2.val 0 0) (huv.trans hpq)
      rw [← huv, hfst, h00]; simp
    · rintro ⟨a, A⟩ _
      have hA := TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle A zero_ne_one
      have hde : (a, A) = (A.val 0 0 • h + (a, 0)) + (A.val 0 1 • e + A.val 1 0 • f) := by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, h, e, f,
          smul_zero, add_zero, zero_add]
        conv_lhs => rw [hA]
        abel_nf
      rw [hde]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.add_mem _ (Submodule.mem_sup_left (L₁.smul_mem _ hh_mem))
          (Submodule.mem_sup_right (by simpa using L₂.smul_mem a h1_mem))))
        (Submodule.mem_sup_right (Submodule.add_mem _
          (L₃.smul_mem _ he_mem) (L₃.smul_mem _ hf_mem)))
  have hdisj : Disjoint L₁.toSubmodule L₂.toSubmodule := by
    rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨hx1, hx2⟩
    obtain ⟨r, rfl⟩ := hL₁_decomp x hx1
    obtain ⟨t, ht⟩ := hL₂_decomp (r • h) hx2
    have h00 : r = 0 := by
      simpa [h] using congrArg (fun p : R × SpecialLinear.sl (Fin 2) R ↦ p.2.val 0 0) ht
    rw [h00, zero_smul]; exact Submodule.zero_mem _
  have hef : ⁅e, f⁆ = h := prodSl2_hef R
  have hL3_bracket : ∀ z₁ ∈ L₃, ∀ z₂ ∈ L₃, ⁅z₁, z₂⁆ ∈ L₁ := fun z₁ hz₁ z₂ hz₂ ↦ by
    obtain ⟨p₁, q₁, rfl⟩ := hL₃_decomp z₁ hz₁; obtain ⟨p₂, q₂, rfl⟩ := hL₃_decomp z₂ hz₂
    have hfe : ⁅f, e⁆ = -h := by rw [← hef, lie_skew]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, zero_add, add_zero,
      hef, hfe, smul_neg]
    exact L₁.add_mem (L₁.neg_mem (L₁.smul_mem _ (L₁.smul_mem _ hh_mem)))
      (L₁.smul_mem _ (L₁.smul_mem _ hh_mem))
  have hsplit : IsTrigradedSplitting L₁ L₂ L₃ := by
    refine ⟨hcompl, hdisj, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy
      obtain ⟨r, rfl⟩ := hL₁_decomp x hx; obtain ⟨t, rfl⟩ := hL₂_decomp y hy
      simp [h, LieRing.of_associative_ring_bracket, mul_comm]
    · intro x hx z hz
      obtain ⟨r, rfl⟩ := hL₁_decomp x hx; obtain ⟨p, q, rfl⟩ := hL₃_decomp z hz
      have hhe : ⁅h, e⁆ = (2 : R) • e := by ext <;> simp [h, e]
      have hhf : ⁅h, f⁆ = -((2 : R) • f) := by ext <;> simp [h, f]
      rw [smul_lie, lie_add, lie_smul, lie_smul, hhe, hhf]
      exact L₃.smul_mem _ (L₃.add_mem (L₃.smul_mem _ (L₃.smul_mem _ he_mem))
        (L₃.smul_mem _ (L₃.neg_mem (L₃.smul_mem _ hf_mem))))
    · intro y hy z hz
      obtain ⟨t, rfl⟩ := hL₂_decomp y hy; obtain ⟨p, q, rfl⟩ := hL₃_decomp z hz
      have heq : ⁅((t, 0) : R × SpecialLinear.sl (Fin 2) R), p • e + q • f⁆ = 0 := by
        ext <;> simp [e, f, LieRing.of_associative_ring_bracket]
      rw [heq]; exact L₃.zero_mem
    · exact fun z₁ hz₁ z₂ hz₂ ↦ Submodule.mem_sup_left (hL3_bracket z₁ hz₁ z₂ hz₂)
  refine ⟨hsplit, hL3_bracket, ⟨h, hh_mem, hh_ne_0⟩, ⟨((1 : R), 0), h1_mem, h1_ne_0⟩,
    ⟨e, he_mem, he_ne_0⟩, ?_⟩
  rw [SymmetricAlgebra.liePoissonBracket_ι_ι, hef]
  exact SymmetricAlgebra.ι_mem_tridegreeSubmodule_fst hh_mem

end Witnesses

end LieAlgebra

namespace SymmetricAlgebra

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Sharpness witness for `SymmetricAlgebra.liePoissonBracket_mem_tridegreeShift_right`: over any
nontrivial commutative ring `R`, in `R × sl (Fin 2) R` the condition `[L₃, L₃] ≤ L₂` fails
(`⁅e, f⁆ = h ∉ L₂`) and `{ι e, ι f}` falls outside `tridegreeSubmodule L₁ L₂ L₃ (0, 1, 0)`. -/
theorem not_liePoissonBracket_mem_tridegreeShift_right_of_prod_slFinTwo (R : Type*) [CommRing R]
    [Nontrivial R] :
    let h : R × LieAlgebra.SpecialLinear.sl (Fin 2) R :=
      (0, LieAlgebra.SpecialLinear.singleSubSingle 0 1 1)
    let e : R × LieAlgebra.SpecialLinear.sl (Fin 2) R :=
      (0, LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1)
    let f : R × LieAlgebra.SpecialLinear.sl (Fin 2) R :=
      (0, LieAlgebra.SpecialLinear.single 1 0 one_ne_zero 1)
    let L₁ : LieSubalgebra R (R × LieAlgebra.SpecialLinear.sl (Fin 2) R) :=
      LieSubalgebra.lieSpan R _ {h}
    let L₂ : LieSubalgebra R (R × LieAlgebra.SpecialLinear.sl (Fin 2) R) :=
      LieSubalgebra.lieSpan R _ {((1 : R), (0 : LieAlgebra.SpecialLinear.sl (Fin 2) R))}
    let L₃ : Submodule R (R × LieAlgebra.SpecialLinear.sl (Fin 2) R) := Submodule.span R {e, f}
    liePoissonBracket R _ (ι R _ e) (ι R _ f) ∉
      ⨆ k ∈ LieAlgebra.tridegreeShiftRightFinset (0, 0, 1) (0, 0, 1),
        tridegreeSubmodule L₁ L₂ L₃ k := by
  intro h e f L₁ L₂ L₃ hmem
  have hfin : LieAlgebra.tridegreeShiftRightFinset (0, 0, 1) (0, 0, 1) = {(0, 1, 0)} := by decide
  rw [hfin] at hmem
  simp only [Finset.mem_singleton, iSup_iSup_eq_left] at hmem
  rw [liePoissonBracket_ι_ι, LieAlgebra.prodSl2_hef R] at hmem
  let b := LieAlgebra.prodSl2Basis R
  have h1 : ∀ i : Unit, b (.inl i) ∈ L₁ := fun _ ↦ by
    simpa [b, LieAlgebra.prodSl2Basis, h] using LieSubalgebra.subset_lieSpan (R := R) rfl
  have h2 : ∀ j : Unit, b (.inr (.inl j)) ∈ L₂ := fun _ ↦ by
    simpa [b, LieAlgebra.prodSl2Basis] using LieSubalgebra.subset_lieSpan (R := R) rfl
  have h3 : ∀ k : Fin 2, b (.inr (.inr k)) ∈ L₃ := fun k ↦ by
    fin_cases k
    · simpa [b, LieAlgebra.prodSl2Basis, e] using Submodule.subset_span (Set.mem_insert _ _)
    · simpa [b, LieAlgebra.prodSl2Basis, f] using
        Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have hsplit := (LieAlgebra.isTrigradedSplitting_prod_slFinTwo R).1
  have hm := (Module.Basis.equivMvPolynomial_mem_tridegreeSubmodule_iff b h1 h2 h3
    hsplit.1 hsplit.2.1).mpr hmem
  have hb0 : b (.inl ()) = h := by simp [b, LieAlgebra.prodSl2Basis, h]
  dsimp only [h] at hb0
  rw [← hb0, equivMvPolynomial_ι_apply, MvPolynomial.mem_tridegreeSubmodule_iff] at hm
  have hw := hm.2.1 (d := Finsupp.single (.inl ()) 1) (by simp [MvPolynomial.coeff_X])
  exact absurd hw (by simp [Finsupp.weight_apply, MvPolynomial.tridegreeWeightSnd])

end Witnesses

end SymmetricAlgebra
