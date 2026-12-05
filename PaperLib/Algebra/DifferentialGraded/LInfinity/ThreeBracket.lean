module

public import PaperLib.Algebra.DifferentialGraded.LInfinity.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Ring.NegOnePow

/-!
# Explicit $3$-Bracket $L_\infty$-Operations, Unshuffles, and Low-Arity Jacobi Expansions

This module supplies explicit unshuffle enumerations, low-arity multilinear operation
constructors, graded skew-symmetry criteria, and expanded higher homotopy Jacobi expressions in
arities `1 ≤ n ≤ 5` for $3$-bracket $L_\infty$-algebras (`l k = 0` for `k ≥ 4`) over an arbitrary
commutative ring `R`, under standard Lean axioms.

## Main declarations

- `PaperLib.Equiv.Perm.unshuffleFinset_one_three`, `PaperLib.Equiv.Perm.unshuffleFinset_two_three`,
  `PaperLib.Equiv.Perm.unshuffleFinset_three_four`, `PaperLib.Equiv.Perm.unshuffleFinset_two_four`,
  `PaperLib.Equiv.Perm.unshuffleFinset_three_five`: explicit $(i, n - i)$-unshuffle enumerations
  for `n ∈ {3, 4, 5}`.
- `PaperLib.LInfty.ofUnary`, `PaperLib.LInfty.ofBinary`, `PaperLib.LInfty.ofTernary`,
  `PaperLib.LInfty.multilinearTwoOfAlpha`, `PaperLib.LInfty.multilinearThreeOfAlpha2`,
  `PaperLib.LInfty.multilinearThreeOfAlpha`: `R`-multilinear builders and partial evaluations at a
  fixed element `α`.
- `PaperLib.LInfty.koszulSign_fin3`, `PaperLib.LInfty.koszulSign_fin4`,
  `PaperLib.LInfty.koszulSign_fin5`: expanded symmetric Koszul signs for `k ∈ {3, 4, 5}`.
- `PaperLib.LInfty.linftyJacobiTerm_one_eq`, `PaperLib.LInfty.linftyJacobiTerm_two_eq`,
  `PaperLib.LInfty.linftyJacobiTerm_three_eq`, `PaperLib.LInfty.linftyJacobiTerm_four_eq`,
  `PaperLib.LInfty.linftyJacobiTerm_five_eq`: explicit expansions of the higher homotopy Jacobi
  sums in arities `1 ≤ n ≤ 5`.
- `PaperLib.LInfty.skew_of_swap2`, `PaperLib.LInfty.skew_of_swap3`: binary and ternary graded
  skew-symmetry from adjacent transpositions.
- `PaperLib.LInfty.IsLInftyAlgebra.mem_one`, `PaperLib.LInfty.IsLInftyAlgebra.mem_two`,
  `PaperLib.LInfty.IsLInftyAlgebra.mem_three`, `PaperLib.LInfty.IsLInftyAlgebra.two_swap`,
  `PaperLib.LInfty.IsLInftyAlgebra.three_swap_01`,
  `PaperLib.LInfty.IsLInftyAlgebra.three_swap_12`,
  `PaperLib.LInfty.IsLInftyAlgebra.three_cycle_120`: homogeneous degree and permutation laws for
  low-arity brackets.
-/

public section

open scoped BigOperators

/-! ### 1. Low-arity unshuffle enumerations -/

namespace PaperLib.Equiv.Perm

private lemma fin5_pair_lt (u v : Fin 5) (h : u < v) :
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨
    (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨
    (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4) := by
  revert u v h; decide

private lemma fin5_perm_eq {σ τ : Equiv.Perm (Fin 5)}
    (h01 : σ 0 < σ 1) (h12 : σ 1 < σ 2) (e3 : σ 3 = τ 3) (e4 : σ 4 = τ 4)
    (ht : τ 0 < τ 1 ∧ τ 1 < τ 2 ∧ τ 0 ≠ τ 3 ∧ τ 0 ≠ τ 4 ∧
      τ 1 ≠ τ 3 ∧ τ 1 ≠ τ 4 ∧ τ 2 ≠ τ 3 ∧ τ 2 ≠ τ 4) : σ = τ := by
  have hmem : ∀ a : Fin 5, a ≠ 3 → a ≠ 4 → σ a = τ 0 ∨ σ a = τ 1 ∨ σ a = τ 2 := fun a ha3 ha4 ↦ by
    have h3 : τ⁻¹ (σ a) ≠ 3 := fun h ↦
      (e3 ▸ σ.injective.ne ha3) (by simpa using congrArg τ h)
    have h4 : τ⁻¹ (σ a) ≠ 4 := fun h ↦
      (e4 ▸ σ.injective.ne ha4) (by simpa using congrArg τ h)
    rcases (by omega : τ⁻¹ (σ a) = 0 ∨ τ⁻¹ (σ a) = 1 ∨ τ⁻¹ (σ a) = 2) with h | h | h
    · exact Or.inl (by simpa using congrArg τ h)
    · exact Or.inr (Or.inl (by simpa using congrArg τ h))
    · exact Or.inr (Or.inr (by simpa using congrArg τ h))
  have s0m := hmem 0 (by decide) (by decide)
  have s1m := hmem 1 (by decide) (by decide)
  have s2m := hmem 2 (by decide) (by decide)
  have _ : (σ 0 : ℕ) < (σ 1 : ℕ) := h01
  have _ : (σ 1 : ℕ) < (σ 2 : ℕ) := h12
  have _ : (τ 0 : ℕ) < (τ 1 : ℕ) := ht.1
  have _ : (τ 1 : ℕ) < (τ 2 : ℕ) := ht.2.1
  ext i; fin_cases i
  · rcases s0m with h | h | h <;> rcases s1m with h' | h' | h' <;>
      rcases s2m with h'' | h'' | h'' <;> simp_all <;> omega
  · rcases s0m with h | h | h <;> rcases s1m with h' | h' | h' <;>
      rcases s2m with h'' | h'' | h'' <;> simp_all <;> omega
  · rcases s0m with h | h | h <;> rcases s1m with h' | h' | h' <;>
      rcases s2m with h'' | h'' | h'' <;> simp_all <;> omega
  · simp [e3]
  · simp [e4]

/-- Explicit enumeration of the three `(1, 2)`-unshuffles in `Equiv.Perm (Fin 3)`. -/
theorem unshuffleFinset_one_three : unshuffleFinset 1 3 =
    ({1, Equiv.swap (0 : Fin 3) 1,
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1} :
      Finset (Equiv.Perm (Fin 3))) := by
  ext σ; rw [mem_unshuffleFinset, isUnshuffle_iff]; revert σ; decide

/-- Explicit enumeration of the three `(2, 1)`-unshuffles in `Equiv.Perm (Fin 3)`. -/
theorem unshuffleFinset_two_three : unshuffleFinset 2 3 =
    ({1, Equiv.swap (1 : Fin 3) 2,
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2} :
      Finset (Equiv.Perm (Fin 3))) := by
  ext σ; rw [mem_unshuffleFinset, isUnshuffle_iff]; revert σ; decide

/-- Explicit enumeration of the four `(3, 1)`-unshuffles in `Equiv.Perm (Fin 4)`. -/
theorem unshuffleFinset_three_four : unshuffleFinset 3 4 =
    ({1, Equiv.swap (2 : Fin 4) 3,
      Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3,
      Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3} :
      Finset (Equiv.Perm (Fin 4))) := by
  ext σ; rw [mem_unshuffleFinset, isUnshuffle_iff]; revert σ; decide

/-- Explicit enumeration of the six `(2, 2)`-unshuffles in `Equiv.Perm (Fin 4)`. -/
theorem unshuffleFinset_two_four : unshuffleFinset 2 4 =
    ({1, Equiv.swap (1 : Fin 4) 2,
      Equiv.swap (2 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2,
      Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2,
      Equiv.swap (2 : Fin 4) 3 * Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2,
      Equiv.swap (1 : Fin 4) 2 * Equiv.swap (0 : Fin 4) 1 *
        Equiv.swap (2 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2} :
      Finset (Equiv.Perm (Fin 4))) := by
  ext σ; rw [mem_unshuffleFinset, isUnshuffle_iff]; revert σ; decide

/-- Explicit enumeration of the ten `(3, 2)`-unshuffles in `Equiv.Perm (Fin 5)`. -/
theorem unshuffleFinset_three_five : unshuffleFinset 3 5 =
    ({1, Equiv.swap (2 : Fin 5) 3,
      Equiv.swap (3 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3,
      Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3,
      Equiv.swap (3 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3,
      Equiv.swap (2 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 2 *
        Equiv.swap (3 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3,
      Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3,
      Equiv.swap (3 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 1 *
        Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3,
      Equiv.swap (0 : Fin 5) 1 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 2 *
        Equiv.swap (3 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3,
      Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 1 * Equiv.swap (2 : Fin 5) 3 *
        Equiv.swap (1 : Fin 5) 2 * Equiv.swap (3 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3} :
      Finset (Equiv.Perm (Fin 5))) := by
  ext σ; rw [mem_unshuffleFinset, isUnshuffle_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
  · have h01 := h1 (by decide) (by decide) (by decide : (0 : Fin 5) < 1)
    have h12 := h1 (by decide) (by decide) (by decide : (1 : Fin 5) < 2)
    rcases fin5_pair_lt (σ 3) (σ 4) (h2 (by decide) (by decide) (by decide)) with
      ⟨e3, e4⟩ | ⟨e3, e4⟩ | ⟨e3, e4⟩ | ⟨e3, e4⟩ | ⟨e3, e4⟩ |
      ⟨e3, e4⟩ | ⟨e3, e4⟩ | ⟨e3, e4⟩ | ⟨e3, e4⟩ | ⟨e3, e4⟩
    · simp [fin5_perm_eq (τ := Equiv.swap (1 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 1 *
        Equiv.swap (2 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (3 : Fin 5) 4 *
        Equiv.swap (2 : Fin 5) 3) h01 h12 e3 e4 (by decide)]
    · simp [fin5_perm_eq (τ := Equiv.swap (0 : Fin 5) 1 * Equiv.swap (2 : Fin 5) 3 *
        Equiv.swap (1 : Fin 5) 2 * Equiv.swap (3 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3)
        h01 h12 e3 e4 (by decide)]
    · simp [fin5_perm_eq (τ := Equiv.swap (3 : Fin 5) 4 * Equiv.swap (0 : Fin 5) 1 *
        Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3) h01 h12 e3 e4 (by decide)]
    · simp [fin5_perm_eq (τ := Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2 *
        Equiv.swap (2 : Fin 5) 3) h01 h12 e3 e4 (by decide)]
    · simp [fin5_perm_eq (τ := Equiv.swap (2 : Fin 5) 3 * Equiv.swap (1 : Fin 5) 2 *
        Equiv.swap (3 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3) h01 h12 e3 e4 (by decide)]
    · simp [fin5_perm_eq (τ := Equiv.swap (3 : Fin 5) 4 * Equiv.swap (1 : Fin 5) 2 *
        Equiv.swap (2 : Fin 5) 3) h01 h12 e3 e4 (by decide)]
    · simp [fin5_perm_eq (τ := Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3)
        h01 h12 e3 e4 (by decide)]
    · simp [fin5_perm_eq (τ := Equiv.swap (3 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3)
        h01 h12 e3 e4 (by decide)]
    · simp [fin5_perm_eq (τ := Equiv.swap (2 : Fin 5) 3) h01 h12 e3 e4 (by decide)]
    · simp [fin5_perm_eq (τ := 1) h01 h12 e3 e4 (by decide)]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end PaperLib.Equiv.Perm

/-! ### 2. Low-arity multilinear constructors and partial evaluations -/

namespace PaperLib.LInfty

section MultilinearBuilders

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Convert an `R`-linear map `A →ₗ[R] A` to a unary `R`-multilinear map on `Fin 1 → A`. -/
def ofUnary (f : A →ₗ[R] A) : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ A) A where
  toFun x := f (x 0)
  map_update_add' _ i _ _ := by obtain rfl : i = 0 := Unique.eq_default i; simp
  map_update_smul' _ i _ _ := by obtain rfl : i = 0 := Unique.eq_default i; simp

/-- Definitional formula for `PaperLib.LInfty.ofUnary`. -/
theorem ofUnary_def (f : A →ₗ[R] A) : ofUnary f =
    { toFun := fun x ↦ f (x 0)
      map_update_add' := fun _ i _ _ ↦ by obtain rfl : i = 0 := Unique.eq_default i; simp
      map_update_smul' := fun _ i _ _ ↦ by obtain rfl : i = 0 := Unique.eq_default i; simp } := by
  rfl

/-- Evaluation of `PaperLib.LInfty.ofUnary`. -/
@[simp, grind =]
theorem ofUnary_apply (f : A →ₗ[R] A) (x : Fin 1 → A) : ofUnary f x = f (x 0) := by rfl

/-- Convert an `R`-bilinear map `A →ₗ[R] A →ₗ[R] A` to a binary `R`-multilinear map. -/
def ofBinary (f : A →ₗ[R] A →ₗ[R] A) : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) A where
  toFun x := f (x 0) (x 1)
  map_update_add' _ i _ _ := by fin_cases i <;> simp [map_add]
  map_update_smul' _ i _ _ := by fin_cases i <;> simp [map_smul]

/-- Definitional formula for `PaperLib.LInfty.ofBinary`. -/
theorem ofBinary_def (f : A →ₗ[R] A →ₗ[R] A) : ofBinary f =
    { toFun := fun x ↦ f (x 0) (x 1)
      map_update_add' := fun _ i _ _ ↦ by fin_cases i <;> simp [map_add]
      map_update_smul' := fun _ i _ _ ↦ by fin_cases i <;> simp [map_smul] } := by
  rfl

/-- Evaluation of `PaperLib.LInfty.ofBinary`. -/
@[simp, grind =]
theorem ofBinary_apply (f : A →ₗ[R] A →ₗ[R] A) (x : Fin 2 → A) :
    ofBinary f x = f (x 0) (x 1) := by rfl

/-- Convert an `R`-trilinear map to a ternary `R`-multilinear map on `Fin 3 → A`. -/
def ofTernary (f : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) :
    MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ A) A where
  toFun x := f (x 0) (x 1) (x 2)
  map_update_add' _ i _ _ := by fin_cases i <;> simp [Fin.ext_iff, map_add]
  map_update_smul' _ i _ _ := by fin_cases i <;> simp [Fin.ext_iff, map_smul]

/-- Definitional formula for `PaperLib.LInfty.ofTernary`. -/
theorem ofTernary_def (f : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) : ofTernary f =
    { toFun := fun x ↦ f (x 0) (x 1) (x 2)
      map_update_add' := fun _ i _ _ ↦ by fin_cases i <;> simp [Fin.ext_iff, map_add]
      map_update_smul' := fun _ i _ _ ↦ by fin_cases i <;> simp [Fin.ext_iff, map_smul] } := by
  rfl

/-- Evaluation of `PaperLib.LInfty.ofTernary`. -/
@[simp, grind =]
theorem ofTernary_apply (f : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (x : Fin 3 → A) :
    ofTernary f x = f (x 0) (x 1) (x 2) := by rfl

/-- Curried `R`-linear contraction `v ↦ f ![α, v]` of a binary `R`-multilinear map. -/
def multilinearTwoOfAlpha (f : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) A) (α : A) :
    A →ₗ[R] A where
  toFun v := f ![α, v]
  map_add' u v := by
    simpa [show ∀ y : A, Function.update ![α, u] 1 y = ![α, y] from
      fun y ↦ by ext j; fin_cases j <;> rfl] using f.map_update_add ![α, u] 1 u v
  map_smul' c u := by
    simpa [show ∀ y : A, Function.update ![α, u] 1 y = ![α, y] from
      fun y ↦ by ext j; fin_cases j <;> rfl] using f.map_update_smul ![α, u] 1 c u

/-- Evaluation of `PaperLib.LInfty.multilinearTwoOfAlpha`. -/
@[simp, grind =]
theorem multilinearTwoOfAlpha_apply (f : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) A)
    (α v : A) : multilinearTwoOfAlpha f α v = f ![α, v] := by rfl

/-- Definitional formula for `PaperLib.LInfty.multilinearTwoOfAlpha`. -/
theorem multilinearTwoOfAlpha_def (f : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) A)
    (α : A) :
    multilinearTwoOfAlpha f α =
      { toFun := fun v ↦ f ![α, v]
        map_add' := fun u v ↦ by
          simpa only [multilinearTwoOfAlpha_apply] using
            (multilinearTwoOfAlpha f α).map_add u v
        map_smul' := fun c u ↦ by
          simpa only [multilinearTwoOfAlpha_apply, RingHom.id_apply] using
            (multilinearTwoOfAlpha f α).map_smul c u } := by
  rfl

/-- Curried `R`-linear contraction `v ↦ f ![α, α, v]` of a ternary `R`-multilinear map. -/
def multilinearThreeOfAlpha2 (f : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ A) A) (α : A) :
    A →ₗ[R] A where
  toFun v := f ![α, α, v]
  map_add' u v := by
    simpa [show ∀ y : A, Function.update ![α, α, u] 2 y = ![α, α, y] from
      fun y ↦ by ext j; fin_cases j <;> rfl] using f.map_update_add ![α, α, u] 2 u v
  map_smul' c u := by
    simpa [show ∀ y : A, Function.update ![α, α, u] 2 y = ![α, α, y] from
      fun y ↦ by ext j; fin_cases j <;> rfl] using f.map_update_smul ![α, α, u] 2 c u

/-- Evaluation of `PaperLib.LInfty.multilinearThreeOfAlpha2`. -/
@[simp, grind =]
theorem multilinearThreeOfAlpha2_apply (f : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ A) A)
    (α v : A) : multilinearThreeOfAlpha2 f α v = f ![α, α, v] := by rfl

/-- Definitional formula for `PaperLib.LInfty.multilinearThreeOfAlpha2`. -/
theorem multilinearThreeOfAlpha2_def (f : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ A) A)
    (α : A) :
    multilinearThreeOfAlpha2 f α =
      { toFun := fun v ↦ f ![α, α, v]
        map_add' := fun u v ↦ by
          simpa only [multilinearThreeOfAlpha2_apply] using
            (multilinearThreeOfAlpha2 f α).map_add u v
        map_smul' := fun c u ↦ by
          simpa only [multilinearThreeOfAlpha2_apply, RingHom.id_apply] using
            (multilinearThreeOfAlpha2 f α).map_smul c u } := by
  rfl

/-- Curried `R`-bilinear contraction `(u, v) ↦ f ![α, u, v]` of a ternary `R`-multilinear map. -/
def multilinearThreeOfAlpha (f : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ A) A) (α : A) :
    A →ₗ[R] A →ₗ[R] A where
  toFun u :=
    { toFun := fun v ↦ f ![α, u, v]
      map_add' := fun v₁ v₂ ↦ by
        simpa [show ∀ y : A, Function.update ![α, u, v₁] 2 y = ![α, u, y] from
          fun y ↦ by ext j; fin_cases j <;> rfl] using f.map_update_add ![α, u, v₁] 2 v₁ v₂
      map_smul' := fun c v ↦ by
        simpa [show ∀ y : A, Function.update ![α, u, v] 2 y = ![α, u, y] from
          fun y ↦ by ext j; fin_cases j <;> rfl] using f.map_update_smul ![α, u, v] 2 c v }
  map_add' u₁ u₂ := by
    ext v; simpa [show ∀ y : A, Function.update ![α, u₁, v] 1 y = ![α, y, v] from
      fun y ↦ by ext j; fin_cases j <;> rfl] using f.map_update_add ![α, u₁, v] 1 u₁ u₂
  map_smul' c u := by
    ext v; simpa [show ∀ y : A, Function.update ![α, u, v] 1 y = ![α, y, v] from
      fun y ↦ by ext j; fin_cases j <;> rfl] using f.map_update_smul ![α, u, v] 1 c u

/-- Evaluation of `PaperLib.LInfty.multilinearThreeOfAlpha`. -/
@[simp, grind =]
theorem multilinearThreeOfAlpha_apply (f : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ A) A)
    (α u v : A) : multilinearThreeOfAlpha f α u v = f ![α, u, v] := by rfl

/-- Definitional formula for `PaperLib.LInfty.multilinearThreeOfAlpha`. -/
theorem multilinearThreeOfAlpha_def (f : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ A) A)
    (α : A) :
    multilinearThreeOfAlpha f α =
      { toFun := fun u ↦
          { toFun := fun v ↦ f ![α, u, v]
            map_add' := fun v₁ v₂ ↦ by
              simpa only [multilinearThreeOfAlpha_apply] using
                (multilinearThreeOfAlpha f α u).map_add v₁ v₂
            map_smul' := fun c v ↦ by
              simpa only [multilinearThreeOfAlpha_apply, RingHom.id_apply] using
                (multilinearThreeOfAlpha f α u).map_smul c v }
        map_add' := fun u₁ u₂ ↦ by
          ext v; simpa only [multilinearThreeOfAlpha_apply, LinearMap.add_apply,
            LinearMap.coe_mk, AddHom.coe_mk] using
            LinearMap.congr_fun ((multilinearThreeOfAlpha f α).map_add u₁ u₂) v
        map_smul' := fun c u ↦ by
          ext v; simpa only [multilinearThreeOfAlpha_apply, RingHom.id_apply,
            LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk] using
            LinearMap.congr_fun ((multilinearThreeOfAlpha f α).map_smul c u) v } := by
  rfl

end MultilinearBuilders

/-! ### 3. Low-arity Koszul signs and expanded homotopy Jacobi identities (`1 ≤ n ≤ 5`) -/

section JacobiExpansions

private lemma fin1_eq_vec {A : Type*} (x : Fin 1 → A) : x = ![x 0] := by ext i; fin_cases i; rfl

private lemma fin2_eq_vec {A : Type*} (x : Fin 2 → A) : x = ![x 0, x 1] := by
  ext i; fin_cases i <;> rfl

private lemma fin3_eq_vec {A : Type*} (x : Fin 3 → A) : x = ![x 0, x 1, x 2] := by
  ext i; fin_cases i <;> rfl

/-- Explicit inversion-pair expansion of `koszulSign` on `Fin 3`. -/
theorem koszulSign_fin3 (σ : Equiv.Perm (Fin 3)) (d : Fin 3 → ℤ) :
    koszulSign σ d =
      (if σ⁻¹ 1 < σ⁻¹ 0 then (d 0 * d 1).negOnePow else 1) *
      (if σ⁻¹ 2 < σ⁻¹ 0 then (d 0 * d 2).negOnePow else 1) *
      (if σ⁻¹ 2 < σ⁻¹ 1 then (d 1 * d 2).negOnePow else 1) := by
  rw [koszulSign_def, Fin.prod_univ_three,
    show Finset.univ.filter (fun b : Fin 3 ↦ (0 : Fin 3) < b) = {1, 2} by decide,
    show Finset.univ.filter (fun b : Fin 3 ↦ (1 : Fin 3) < b) = {2} by decide,
    show Finset.univ.filter (fun b : Fin 3 ↦ (2 : Fin 3) < b) = ∅ by decide]
  simp [Finset.prod_pair (Fin.ne_of_val_ne (by decide) : (1 : Fin 3) ≠ 2), mul_assoc]

/-- Explicit inversion-pair expansion of `koszulSign` on `Fin 4`. -/
theorem koszulSign_fin4 (σ : Equiv.Perm (Fin 4)) (d : Fin 4 → ℤ) :
    koszulSign σ d =
      (if σ⁻¹ 1 < σ⁻¹ 0 then (d 0 * d 1).negOnePow else 1) *
      (if σ⁻¹ 2 < σ⁻¹ 0 then (d 0 * d 2).negOnePow else 1) *
      (if σ⁻¹ 3 < σ⁻¹ 0 then (d 0 * d 3).negOnePow else 1) *
      (if σ⁻¹ 2 < σ⁻¹ 1 then (d 1 * d 2).negOnePow else 1) *
      (if σ⁻¹ 3 < σ⁻¹ 1 then (d 1 * d 3).negOnePow else 1) *
      (if σ⁻¹ 3 < σ⁻¹ 2 then (d 2 * d 3).negOnePow else 1) := by
  rw [koszulSign_def, Fin.prod_univ_four,
    show Finset.univ.filter (fun b : Fin 4 ↦ (0 : Fin 4) < b) = {1, 2, 3} by decide,
    show Finset.univ.filter (fun b : Fin 4 ↦ (1 : Fin 4) < b) = {2, 3} by decide,
    show Finset.univ.filter (fun b : Fin 4 ↦ (2 : Fin 4) < b) = {3} by decide,
    show Finset.univ.filter (fun b : Fin 4 ↦ (3 : Fin 4) < b) = ∅ by decide,
    Finset.prod_insert (by decide), Finset.prod_pair (Fin.ne_of_val_ne (by decide) :
      (2 : Fin 4) ≠ 3), Finset.prod_pair (Fin.ne_of_val_ne (by decide) : (2 : Fin 4) ≠ 3),
    Finset.prod_singleton, Finset.prod_empty, mul_one]; simp only [mul_assoc]

/-- Explicit inversion-pair expansion of `koszulSign` on `Fin 5`. -/
theorem koszulSign_fin5 (σ : Equiv.Perm (Fin 5)) (d : Fin 5 → ℤ) :
    koszulSign σ d =
      (if σ⁻¹ 1 < σ⁻¹ 0 then (d 0 * d 1).negOnePow else 1) *
      (if σ⁻¹ 2 < σ⁻¹ 0 then (d 0 * d 2).negOnePow else 1) *
      (if σ⁻¹ 3 < σ⁻¹ 0 then (d 0 * d 3).negOnePow else 1) *
      (if σ⁻¹ 4 < σ⁻¹ 0 then (d 0 * d 4).negOnePow else 1) *
      (if σ⁻¹ 2 < σ⁻¹ 1 then (d 1 * d 2).negOnePow else 1) *
      (if σ⁻¹ 3 < σ⁻¹ 1 then (d 1 * d 3).negOnePow else 1) *
      (if σ⁻¹ 4 < σ⁻¹ 1 then (d 1 * d 4).negOnePow else 1) *
      (if σ⁻¹ 3 < σ⁻¹ 2 then (d 2 * d 3).negOnePow else 1) *
      (if σ⁻¹ 4 < σ⁻¹ 2 then (d 2 * d 4).negOnePow else 1) *
      (if σ⁻¹ 4 < σ⁻¹ 3 then (d 3 * d 4).negOnePow else 1) := by
  rw [koszulSign_def, Fin.prod_univ_five,
    show Finset.univ.filter (fun b : Fin 5 ↦ (0 : Fin 5) < b) = {1, 2, 3, 4} by decide,
    show Finset.univ.filter (fun b : Fin 5 ↦ (1 : Fin 5) < b) = {2, 3, 4} by decide,
    show Finset.univ.filter (fun b : Fin 5 ↦ (2 : Fin 5) < b) = {3, 4} by decide,
    show Finset.univ.filter (fun b : Fin 5 ↦ (3 : Fin 5) < b) = {4} by decide,
    show Finset.univ.filter (fun b : Fin 5 ↦ (4 : Fin 5) < b) = ∅ by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_pair (Fin.ne_of_val_ne (by decide) : (3 : Fin 5) ≠ 4),
    Finset.prod_insert (by decide),
    Finset.prod_pair (Fin.ne_of_val_ne (by decide) : (3 : Fin 5) ≠ 4),
    Finset.prod_pair (Fin.ne_of_val_ne (by decide) : (3 : Fin 5) ≠ 4),
    Finset.prod_singleton, Finset.prod_empty, mul_one]; simp only [mul_assoc]

private lemma sign_fin3_of {σ : Equiv.Perm (Fin 3)} {d : Fin 3 → ℤ} (s : ℤˣ) (b01 b02 b12 : Bool)
    (h : Equiv.Perm.sign σ = s ∧ decide (σ⁻¹ 1 < σ⁻¹ 0) = b01 ∧ decide (σ⁻¹ 2 < σ⁻¹ 0) = b02 ∧
      decide (σ⁻¹ 2 < σ⁻¹ 1) = b12) :
    antisymmKoszulSign σ d = s * (cond b01 (d 0 * d 1).negOnePow 1) *
      (cond b02 (d 0 * d 2).negOnePow 1) * (cond b12 (d 1 * d 2).negOnePow 1) := by
  rw [antisymmKoszulSign_def, koszulSign_fin3, h.1]
  simp only [← h.2.1, ← h.2.2.1, ← h.2.2.2, Bool.cond_decide, mul_assoc]

private lemma sign_fin3_120 (d : Fin 3 → ℤ) :
    antisymmKoszulSign (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) d =
      (d 0 * d 2 + d 1 * d 2).negOnePow := by
  rw [sign_fin3_of 1 false true true (by decide)]; simp [Int.negOnePow_add]

private lemma sign_fin3_201 (d : Fin 3 → ℤ) :
    antisymmKoszulSign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) d =
      (d 0 * d 1 + d 0 * d 2).negOnePow := by
  rw [sign_fin3_of 1 true true false (by decide)]; simp [Int.negOnePow_add]

private lemma sign_fin4_of {σ : Equiv.Perm (Fin 4)} {d : Fin 4 → ℤ}
    (s : ℤˣ) (b01 b02 b03 b12 b13 b23 : Bool)
    (h : Equiv.Perm.sign σ = s ∧ decide (σ⁻¹ 1 < σ⁻¹ 0) = b01 ∧ decide (σ⁻¹ 2 < σ⁻¹ 0) = b02 ∧
      decide (σ⁻¹ 3 < σ⁻¹ 0) = b03 ∧ decide (σ⁻¹ 2 < σ⁻¹ 1) = b12 ∧
      decide (σ⁻¹ 3 < σ⁻¹ 1) = b13 ∧ decide (σ⁻¹ 3 < σ⁻¹ 2) = b23) :
    antisymmKoszulSign σ d = s * (cond b01 (d 0 * d 1).negOnePow 1) *
      (cond b02 (d 0 * d 2).negOnePow 1) * (cond b03 (d 0 * d 3).negOnePow 1) *
      (cond b12 (d 1 * d 2).negOnePow 1) * (cond b13 (d 1 * d 3).negOnePow 1) *
      (cond b23 (d 2 * d 3).negOnePow 1) := by
  rw [antisymmKoszulSign_def, koszulSign_fin4, h.1]
  simp only [← h.2.1, ← h.2.2.1, ← h.2.2.2.1, ← h.2.2.2.2.1, ← h.2.2.2.2.2.1, ← h.2.2.2.2.2.2,
    Bool.cond_decide, mul_assoc]

private lemma sign_fin5_of {σ : Equiv.Perm (Fin 5)} {d : Fin 5 → ℤ}
    (s : ℤˣ) (b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 : Bool)
    (h : Equiv.Perm.sign σ = s ∧ decide (σ⁻¹ 1 < σ⁻¹ 0) = b01 ∧ decide (σ⁻¹ 2 < σ⁻¹ 0) = b02 ∧
      decide (σ⁻¹ 3 < σ⁻¹ 0) = b03 ∧ decide (σ⁻¹ 4 < σ⁻¹ 0) = b04 ∧
      decide (σ⁻¹ 2 < σ⁻¹ 1) = b12 ∧ decide (σ⁻¹ 3 < σ⁻¹ 1) = b13 ∧
      decide (σ⁻¹ 4 < σ⁻¹ 1) = b14 ∧ decide (σ⁻¹ 3 < σ⁻¹ 2) = b23 ∧
      decide (σ⁻¹ 4 < σ⁻¹ 2) = b24 ∧ decide (σ⁻¹ 4 < σ⁻¹ 3) = b34) :
    antisymmKoszulSign σ d = s * (cond b01 (d 0 * d 1).negOnePow 1) *
      (cond b02 (d 0 * d 2).negOnePow 1) * (cond b03 (d 0 * d 3).negOnePow 1) *
      (cond b04 (d 0 * d 4).negOnePow 1) * (cond b12 (d 1 * d 2).negOnePow 1) *
      (cond b13 (d 1 * d 3).negOnePow 1) * (cond b14 (d 1 * d 4).negOnePow 1) *
      (cond b23 (d 2 * d 3).negOnePow 1) * (cond b24 (d 2 * d 4).negOnePow 1) *
      (cond b34 (d 3 * d 4).negOnePow 1) := by
  rw [antisymmKoszulSign_def, koszulSign_fin5, h.1]
  simp only [← h.2.1, ← h.2.2.1, ← h.2.2.2.1, ← h.2.2.2.2.1, ← h.2.2.2.2.2.1,
    ← h.2.2.2.2.2.2.1, ← h.2.2.2.2.2.2.2.1, ← h.2.2.2.2.2.2.2.2.1,
    ← h.2.2.2.2.2.2.2.2.2.1, ← h.2.2.2.2.2.2.2.2.2.2, Bool.cond_decide, mul_assoc]

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

private lemma summand_13_of {l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L}
    {σ : Equiv.Perm (Fin 3)} (a b c : Fin 3) (h : σ 0 = a ∧ σ 1 = b ∧ σ 2 = c) (x : Fin 3 → L) :
    linftyJacobiSummand l 1 (by decide) σ x = l 3 ![l 1 ![x a], x b, x c] := by
  rw [linftyJacobiSummand_def]; apply congrArg (l 3); ext j; fin_cases j <;>
    [exact congrArg (l 1) (by ext k; fin_cases k; simp [h.1]); exact congrArg x h.2.1;
      exact congrArg x h.2.2]

private lemma summand_23_of {l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L}
    {σ : Equiv.Perm (Fin 3)} (a b c : Fin 3) (h : σ 0 = a ∧ σ 1 = b ∧ σ 2 = c) (x : Fin 3 → L) :
    linftyJacobiSummand l 2 (by decide) σ x = l 2 ![l 2 ![x a, x b], x c] := by
  rw [linftyJacobiSummand_def]; apply congrArg (l 2); ext j; fin_cases j <;>
    [exact congrArg (l 2) (by ext k; fin_cases k <;> simp [h.1, h.2.1]); exact congrArg x h.2.2]

private lemma summand_24_of {l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L}
    {σ : Equiv.Perm (Fin 4)} (a b c d : Fin 4)
    (h : σ 0 = a ∧ σ 1 = b ∧ σ 2 = c ∧ σ 3 = d) (x : Fin 4 → L) :
    linftyJacobiSummand l 2 (by decide) σ x = l 3 ![l 2 ![x a, x b], x c, x d] := by
  rw [linftyJacobiSummand_def]; apply congrArg (l 3); ext j; fin_cases j <;>
    [exact congrArg (l 2) (by ext k; fin_cases k <;> simp [h.1, h.2.1]); exact congrArg x h.2.2.1;
      exact congrArg x h.2.2.2]

private lemma summand_34_of {l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L}
    {σ : Equiv.Perm (Fin 4)} (a b c d : Fin 4)
    (h : σ 0 = a ∧ σ 1 = b ∧ σ 2 = c ∧ σ 3 = d) (x : Fin 4 → L) :
    linftyJacobiSummand l 3 (by decide) σ x = l 2 ![l 3 ![x a, x b, x c], x d] := by
  rw [linftyJacobiSummand_def]; apply congrArg (l 2); ext j; fin_cases j <;>
    [exact congrArg (l 3) (by ext k; fin_cases k <;> simp [h.1, h.2.1, h.2.2.1]);
      exact congrArg x h.2.2.2]

private lemma summand_35_of {l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L}
    {σ : Equiv.Perm (Fin 5)} (a b c d e : Fin 5)
    (h : σ 0 = a ∧ σ 1 = b ∧ σ 2 = c ∧ σ 3 = d ∧ σ 4 = e) (x : Fin 5 → L) :
    linftyJacobiSummand l 3 (by decide) σ x = l 3 ![l 3 ![x a, x b, x c], x d, x e] := by
  rw [linftyJacobiSummand_def]; apply congrArg (l 3); ext j; fin_cases j <;>
    [exact congrArg (l 3) (by ext k; fin_cases k <;> simp [h.1, h.2.1, h.2.2.1]);
      exact congrArg x h.2.2.2.1; exact congrArg x h.2.2.2.2]

/-- Explicit expansion of `linftyJacobiTerm l 1 d x = -l₁(l₁(x₀))`. -/
theorem linftyJacobiTerm_one_eq
    (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L)
    (d : Fin 1 → ℤ) (x : Fin 1 → L) :
    linftyJacobiTerm l 1 d x = -(l 1 ![l 1 ![x 0]]) := by
  rw [linftyJacobiTerm_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, zero_add, pow_one,
    Finset.sum_singleton, Equiv.Perm.unshuffleFinset_self, antisymmKoszulSign_one, one_smul,
    neg_smul]
  rw [linftyJacobiSummand_def]
  congr 1; apply congrArg (l 1); ext i; fin_cases i; dsimp
  apply congrArg (l 1); ext j; fin_cases j; rfl

/-- Explicit expansion of `linftyJacobiTerm l 2 d x`. -/
theorem linftyJacobiTerm_two_eq
    (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L)
    (d : Fin 2 → ℤ) (x : Fin 2 → L) :
    linftyJacobiTerm l 2 d x =
      -(l 2 ![l 1 ![x 0], x 1] - (d 0 * d 1).negOnePow • l 2 ![l 1 ![x 1], x 0]) +
        l 1 ![l 2 ![x 0, x 1]] := by
  rw [linftyJacobiTerm_def]
  simp only [Fin.sum_univ_two, Fin.val_zero, zero_add, pow_one,
    Equiv.Perm.unshuffleFinset_one_two, Fin.val_one, Nat.reduceAdd,
    Equiv.Perm.unshuffleFinset_self, Finset.sum_singleton, antisymmKoszulSign_one, one_smul]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton, antisymmKoszulSign_one, one_smul,
    show antisymmKoszulSign (Equiv.swap (0 : Fin 2) 1) d = -(d 0 * d 1).negOnePow by
      simpa using antisymmKoszulSign_swap_castSucc_succ (0 : Fin 1) d, Units.neg_smul]
  have t1 : linftyJacobiSummand l 1 (by decide) 1 x = l 2 ![l 1 ![x 0], x 1] := by
    rw [linftyJacobiSummand_def]; apply congrArg (l 2); ext j; fin_cases j <;>
      [exact congrArg (l 1) (fin1_eq_vec _); rfl]
  have t2 : linftyJacobiSummand l 1 (by decide) (Equiv.swap 0 1) x = l 2 ![l 1 ![x 1], x 0] := by
    rw [linftyJacobiSummand_def]; apply congrArg (l 2); ext j; fin_cases j <;>
      [exact congrArg (l 1) (fin1_eq_vec _); rfl]
  have t3 : linftyJacobiSummand l 2 (by decide) 1 x = l 1 ![l 2 ![x 0, x 1]] := by
    rw [linftyJacobiSummand_def]; apply congrArg (l 1); ext j; fin_cases j
    exact congrArg (l 2) (fin2_eq_vec _)
  rw [t1, t2, t3]; simp only [neg_smul, one_smul, sub_eq_add_neg]; abel

/-- Explicit expansion of `linftyJacobiTerm l 3 d x`. -/
theorem linftyJacobiTerm_three_eq
    (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L)
    (d : Fin 3 → ℤ) (x : Fin 3 → L) :
    linftyJacobiTerm l 3 d x =
      -(l 3 ![l 1 ![x 0], x 1, x 2] - (d 0 * d 1).negOnePow • l 3 ![l 1 ![x 1], x 0, x 2] +
          (d 0 * d 2 + d 1 * d 2).negOnePow • l 3 ![l 1 ![x 2], x 0, x 1]) +
        (l 2 ![l 2 ![x 0, x 1], x 2] - (d 1 * d 2).negOnePow • l 2 ![l 2 ![x 0, x 2], x 1] +
          (d 0 * d 1 + d 0 * d 2).negOnePow • l 2 ![l 2 ![x 1, x 2], x 0]) -
        l 1 ![l 3 ![x 0, x 1, x 2]] := by
  rw [linftyJacobiTerm_def]
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, Nat.reduceAdd,
    pow_one, show (-1 : ℤ) ^ 2 = 1 by decide, show (-1 : ℤ) ^ 3 = -1 by decide, neg_smul,
    one_smul, Equiv.Perm.unshuffleFinset_one_three, Equiv.Perm.unshuffleFinset_two_three,
    Equiv.Perm.unshuffleFinset_self, Finset.sum_singleton, antisymmKoszulSign_one]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have s30 : linftyJacobiSummand l 3 (by decide) 1 x = l 1 ![l 3 ![x 0, x 1, x 2]] := by
    rw [linftyJacobiSummand_def]; apply congrArg (l 1); ext j; fin_cases j
    exact congrArg (l 3) (fin3_eq_vec _)
  rw [antisymmKoszulSign_one,
    show antisymmKoszulSign (Equiv.swap (0 : Fin 3) 1) d = -(d 0 * d 1).negOnePow by
      simpa using antisymmKoszulSign_swap_castSucc_succ (0 : Fin 2) d,
    show antisymmKoszulSign (Equiv.swap (1 : Fin 3) 2) d = -(d 1 * d 2).negOnePow by
      simpa using antisymmKoszulSign_swap_castSucc_succ (1 : Fin 2) d,
    sign_fin3_120, sign_fin3_201, s30, summand_13_of 0 1 2 (by decide),
    summand_13_of 1 0 2 (by decide), summand_13_of 2 0 1 (by decide),
    summand_23_of 0 1 2 (by decide), summand_23_of 0 2 1 (by decide),
    summand_23_of 1 2 0 (by decide)]
  simp only [Units.neg_smul, one_smul, sub_eq_add_neg]; abel

/-- Explicit expansion of `linftyJacobiTerm l 4 d x` when `l k = 0` for `4 ≤ k`. -/
theorem linftyJacobiTerm_four_eq
    (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L)
    (hge4 : ∀ ⦃k : ℕ⦄, 4 ≤ k → l k = 0) (d : Fin 4 → ℤ) (x : Fin 4 → L) :
    linftyJacobiTerm l 4 d x =
      (l 3 ![l 2 ![x 0, x 1], x 2, x 3] -
          (d 1 * d 2).negOnePow • l 3 ![l 2 ![x 0, x 2], x 1, x 3] +
          (d 1 * d 3 + d 2 * d 3).negOnePow • l 3 ![l 2 ![x 0, x 3], x 1, x 2] +
          (d 0 * d 1 + d 0 * d 2).negOnePow • l 3 ![l 2 ![x 1, x 2], x 0, x 3] -
          (d 0 * d 1 + d 0 * d 3 + d 2 * d 3).negOnePow • l 3 ![l 2 ![x 1, x 3], x 0, x 2] +
          (d 0 * d 2 + d 0 * d 3 + d 1 * d 2 + d 1 * d 3).negOnePow •
            l 3 ![l 2 ![x 2, x 3], x 0, x 1]) -
        (l 2 ![l 3 ![x 0, x 1, x 2], x 3] -
          (d 2 * d 3).negOnePow • l 2 ![l 3 ![x 0, x 1, x 3], x 2] +
          (d 1 * d 2 + d 1 * d 3).negOnePow • l 2 ![l 3 ![x 0, x 2, x 3], x 1] -
          (d 0 * d 1 + d 0 * d 2 + d 0 * d 3).negOnePow • l 2 ![l 3 ![x 1, x 2, x 3], x 0]) := by
  have h04 : ∀ σ : Equiv.Perm (Fin 4), linftyJacobiSummand l 1 (by decide) σ x = 0 := fun σ ↦ by
    rw [linftyJacobiSummand_def, hge4 (k := 4) (by decide), zero_apply]
  have h34 : ∀ σ : Equiv.Perm (Fin 4), linftyJacobiSummand l 4 (by decide) σ x = 0 := fun σ ↦ by
    rw [linftyJacobiSummand_def, hge4 (k := 4) (by decide), zero_apply,
      MultilinearMap.map_coord_zero _ (0 : Fin 1) (by simp)]
  rw [linftyJacobiTerm_def]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).1 = 3 by rfl, zero_add, Nat.reduceAdd, h04, h34, smul_zero,
    Finset.sum_const_zero, add_zero, show (-1 : ℤ) ^ 2 = 1 by decide,
    show (-1 : ℤ) ^ 3 = -1 by decide, one_smul, neg_smul, Equiv.Perm.unshuffleFinset_two_four,
    Equiv.Perm.unshuffleFinset_three_four]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, antisymmKoszulSign_one,
    show antisymmKoszulSign (Equiv.swap (1 : Fin 4) 2) d = -(d 1 * d 2).negOnePow by
      simpa using antisymmKoszulSign_swap_castSucc_succ (1 : Fin 3) d,
    show antisymmKoszulSign (Equiv.swap (2 : Fin 4) 3) d = -(d 2 * d 3).negOnePow by
      simpa using antisymmKoszulSign_swap_castSucc_succ (2 : Fin 3) d,
    sign_fin4_of 1 false false false false true true (by decide),
    sign_fin4_of 1 true true false false false false (by decide),
    sign_fin4_of (-1) true false true false false true (by decide),
    sign_fin4_of 1 false true true true true false (by decide),
    sign_fin4_of 1 false false false true true false (by decide),
    sign_fin4_of (-1) true true true false false false (by decide),
    summand_24_of 0 1 2 3 (by decide), summand_24_of 0 2 1 3 (by decide),
    summand_24_of 0 3 1 2 (by decide), summand_24_of 1 2 0 3 (by decide),
    summand_24_of 1 3 0 2 (by decide), summand_24_of 2 3 0 1 (by decide),
    summand_34_of 0 1 2 3 (by decide), summand_34_of 0 1 3 2 (by decide),
    summand_34_of 0 2 3 1 (by decide), summand_34_of 1 2 3 0 (by decide)]
  simp only [Bool.cond_true, Bool.cond_false, mul_one, one_mul, neg_mul, ← Int.negOnePow_add,
    add_assoc, Units.neg_smul, one_smul, sub_eq_add_neg]

/-- Explicit expansion of `linftyJacobiTerm l 5 d x` when `l k = 0` for `4 ≤ k`. -/
theorem linftyJacobiTerm_five_eq
    (l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L)
    (hge4 : ∀ ⦃k : ℕ⦄, 4 ≤ k → l k = 0) (d : Fin 5 → ℤ) (x : Fin 5 → L) :
    linftyJacobiTerm l 5 d x =
      -(l 3 ![l 3 ![x 0, x 1, x 2], x 3, x 4] -
          (d 2 * d 3).negOnePow • l 3 ![l 3 ![x 0, x 1, x 3], x 2, x 4] +
          (d 2 * d 4 + d 3 * d 4).negOnePow • l 3 ![l 3 ![x 0, x 1, x 4], x 2, x 3] +
          (d 1 * d 2 + d 1 * d 3).negOnePow • l 3 ![l 3 ![x 0, x 2, x 3], x 1, x 4] -
          (d 1 * d 2 + d 1 * d 4 + d 3 * d 4).negOnePow • l 3 ![l 3 ![x 0, x 2, x 4], x 1, x 3] +
          (d 1 * d 3 + d 1 * d 4 + d 2 * d 3 + d 2 * d 4).negOnePow •
            l 3 ![l 3 ![x 0, x 3, x 4], x 1, x 2] -
          (d 0 * d 1 + d 0 * d 2 + d 0 * d 3).negOnePow • l 3 ![l 3 ![x 1, x 2, x 3], x 0, x 4] +
          (d 0 * d 1 + d 0 * d 2 + d 0 * d 4 + d 3 * d 4).negOnePow •
            l 3 ![l 3 ![x 1, x 2, x 4], x 0, x 3] -
          (d 0 * d 1 + d 0 * d 3 + d 0 * d 4 + d 2 * d 3 + d 2 * d 4).negOnePow •
            l 3 ![l 3 ![x 1, x 3, x 4], x 0, x 2] +
          (d 0 * d 2 + d 0 * d 3 + d 0 * d 4 + d 1 * d 2 + d 1 * d 3 + d 1 * d 4).negOnePow •
            l 3 ![l 3 ![x 2, x 3, x 4], x 0, x 1]) := by
  have h05 : ∀ σ : Equiv.Perm (Fin 5), linftyJacobiSummand l 1 (by decide) σ x = 0 := fun σ ↦ by
    rw [linftyJacobiSummand_def, hge4 (k := 5) (by decide), zero_apply]
  have h15 : ∀ σ : Equiv.Perm (Fin 5), linftyJacobiSummand l 2 (by decide) σ x = 0 := fun σ ↦ by
    rw [linftyJacobiSummand_def, hge4 (k := 4) (by decide), zero_apply]
  have h35 : ∀ σ : Equiv.Perm (Fin 5), linftyJacobiSummand l 4 (by decide) σ x = 0 := fun σ ↦ by
    rw [linftyJacobiSummand_def, hge4 (k := 4) (by decide), zero_apply,
      MultilinearMap.map_coord_zero _ (0 : Fin 2) (by simp)]
  have h45 : ∀ σ : Equiv.Perm (Fin 5), linftyJacobiSummand l 5 (by decide) σ x = 0 := fun σ ↦ by
    rw [linftyJacobiSummand_def, hge4 (k := 5) (by decide), zero_apply,
      MultilinearMap.map_coord_zero _ (0 : Fin 1) (by simp)]
  rw [linftyJacobiTerm_def]
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 5).1 = 3 by rfl, show (4 : Fin 5).1 = 4 by rfl, zero_add, Nat.reduceAdd,
    h05, h15, h35, h45, smul_zero, Finset.sum_const_zero, add_zero,
    show (-1 : ℤ) ^ 3 = -1 by decide, neg_smul, Equiv.Perm.unshuffleFinset_three_five]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, antisymmKoszulSign_one,
    show antisymmKoszulSign (Equiv.swap (2 : Fin 5) 3) d = -(d 2 * d 3).negOnePow by
      simpa using antisymmKoszulSign_swap_castSucc_succ (2 : Fin 4) d,
    sign_fin5_of 1 false false false false false false false false true true (by decide),
    sign_fin5_of 1 false false false false true true false false false false (by decide),
    sign_fin5_of (-1) false false false false true false true false false true (by decide),
    sign_fin5_of 1 false false false false false true true true true false (by decide),
    sign_fin5_of (-1) true true true false false false false false false false (by decide),
    sign_fin5_of 1 true true false true false false false false false true (by decide),
    sign_fin5_of (-1) true false true true false false false true true false (by decide),
    sign_fin5_of 1 false true true true true true true false false false (by decide),
    summand_35_of 0 1 2 3 4 (by decide), summand_35_of 0 1 3 2 4 (by decide),
    summand_35_of 0 1 4 2 3 (by decide), summand_35_of 0 2 3 1 4 (by decide),
    summand_35_of 0 2 4 1 3 (by decide), summand_35_of 0 3 4 1 2 (by decide),
    summand_35_of 1 2 3 0 4 (by decide), summand_35_of 1 2 4 0 3 (by decide),
    summand_35_of 1 3 4 0 2 (by decide), summand_35_of 2 3 4 0 1 (by decide)]
  simp only [Bool.cond_true, Bool.cond_false, mul_one, one_mul, neg_mul,
    ← Int.negOnePow_add, add_assoc, Units.neg_smul, one_smul, sub_eq_add_neg]

end JacobiExpansions

/-! ### 4. Low-arity skew-symmetry and degree/permutation API for `IsLInftyAlgebra` -/

section LowSkewAndOps

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  {ℒ : ℤ → Submodule R L}

/-- Binary graded skew-symmetry for all permutations `σ : Equiv.Perm (Fin 2)` follows from the
single swap `(0 1)`. -/
theorem skew_of_swap2 (f : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ L) L)
    (h : ∀ ⦃d : Fin 2 → ℤ⦄ ⦃x : Fin 2 → L⦄, (∀ i, x i ∈ ℒ (d i)) →
      f ![x 1, x 0] = -(d 0 * d 1).negOnePow • f ![x 0, x 1])
    (σ : Equiv.Perm (Fin 2)) {d : Fin 2 → ℤ} {x : Fin 2 → L} (hx : ∀ i, x i ∈ ℒ (d i)) :
    f (x ∘ σ) = antisymmKoszulSign σ d • f x := by
  refine skew_of_adjacent_swap f (fun {m} hm i d x hx ↦ ?_) σ hx
  rcases m with _ | _ | m'; · exact False.elim (by omega)
  · obtain rfl : i = 0 := Fin.ext (by omega)
    have hcomp : x ∘ Equiv.swap (0 : Fin 2) 1 = ![x 1, x 0] := by ext j; fin_cases j <;> rfl
    have hs : antisymmKoszulSign (Equiv.swap (0 : Fin 2) 1) d = -(d 0 * d 1).negOnePow := by
      simpa using antisymmKoszulSign_swap_castSucc_succ (0 : Fin 1) d
    change f (x ∘ Equiv.swap (0 : Fin 2) 1) = antisymmKoszulSign (Equiv.swap (0 : Fin 2) 1) d • f x
    rw [hcomp, hs]; conv_rhs => rw [fin2_eq_vec x]
    exact h hx
  · exact False.elim (by omega)

/-- Ternary graded skew-symmetry for all permutations `σ : Equiv.Perm (Fin 3)` follows from the
adjacent transpositions `(0 1)` and `(1 2)`. -/
theorem skew_of_swap3 (f : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ L) L)
    (h01 : ∀ ⦃d : Fin 3 → ℤ⦄ ⦃x : Fin 3 → L⦄, (∀ i, x i ∈ ℒ (d i)) →
      f ![x 1, x 0, x 2] = -(d 0 * d 1).negOnePow • f ![x 0, x 1, x 2])
    (h12 : ∀ ⦃d : Fin 3 → ℤ⦄ ⦃x : Fin 3 → L⦄, (∀ i, x i ∈ ℒ (d i)) →
      f ![x 0, x 2, x 1] = -(d 1 * d 2).negOnePow • f ![x 0, x 1, x 2])
    (σ : Equiv.Perm (Fin 3)) {d : Fin 3 → ℤ} {x : Fin 3 → L} (hx : ∀ i, x i ∈ ℒ (d i)) :
    f (x ∘ σ) = antisymmKoszulSign σ d • f x := by
  refine skew_of_adjacent_swap f (fun {m} hm i d x hx ↦ ?_) σ hx
  rcases m with _ | _ | _ | m'; · exact False.elim (by omega)
  · exact False.elim (by omega)
  · rcases (by omega : (i : ℕ) = 0 ∨ (i : ℕ) = 1) with hi | hi
    · obtain rfl : i = 0 := Fin.ext hi
      have hcomp : x ∘ Equiv.swap (0 : Fin 3) 1 = ![x 1, x 0, x 2] := by
        ext j; fin_cases j <;> rfl
      have hs : antisymmKoszulSign (Equiv.swap (0 : Fin 3) 1) d = -(d 0 * d 1).negOnePow := by
        simpa using antisymmKoszulSign_swap_castSucc_succ (0 : Fin 2) d
      change f (x ∘ Equiv.swap (0 : Fin 3) 1) =
        antisymmKoszulSign (Equiv.swap (0 : Fin 3) 1) d • f x
      rw [hcomp, hs]; conv_rhs => rw [fin3_eq_vec x]
      exact h01 hx
    · obtain rfl : i = 1 := Fin.ext hi
      have hcomp : x ∘ Equiv.swap (1 : Fin 3) 2 = ![x 0, x 2, x 1] := by
        ext j; fin_cases j <;> rfl
      have hs : antisymmKoszulSign (Equiv.swap (1 : Fin 3) 2) d = -(d 1 * d 2).negOnePow := by
        simpa using antisymmKoszulSign_swap_castSucc_succ (1 : Fin 2) d
      change f (x ∘ Equiv.swap (1 : Fin 3) 2) =
        antisymmKoszulSign (Equiv.swap (1 : Fin 3) 2) d • f x
      rw [hcomp, hs]; conv_rhs => rw [fin3_eq_vec x]
      exact h12 hx
  · exact False.elim (by omega)

section IsLInftyOps

variable {l : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) L}

/-- Unary bracket degree preservation `l 1 ![a] ∈ ℒ (p + 1)`. -/
theorem IsLInftyAlgebra.mem_one (hL : IsLInftyAlgebra ℒ l) {p : ℤ} {a : L} (ha : a ∈ ℒ p) :
    l 1 ![a] ∈ ℒ (p + 1) := by
  simpa using hL.bracket_mem (k := 1) (by decide) (d := ![p]) (x := ![a])
    (fun i ↦ by fin_cases i; exact ha)

/-- Binary bracket degree preservation `l 2 ![a, b] ∈ ℒ (p + q)`. -/
theorem IsLInftyAlgebra.mem_two (hL : IsLInftyAlgebra ℒ l) {p q : ℤ} {a b : L}
    (ha : a ∈ ℒ p) (hb : b ∈ ℒ q) : l 2 ![a, b] ∈ ℒ (p + q) := by
  simpa [Fin.sum_univ_two] using hL.bracket_mem (k := 2) (by decide) (d := ![p, q])
    (x := ![a, b]) (fun i ↦ by fin_cases i <;> assumption)

/-- Ternary bracket degree preservation `l 3 ![a, b, c] ∈ ℒ (p + q + r - 1)`. -/
theorem IsLInftyAlgebra.mem_three (hL : IsLInftyAlgebra ℒ l) {p q r : ℤ} {a b c : L}
    (ha : a ∈ ℒ p) (hb : b ∈ ℒ q) (hc : c ∈ ℒ r) : l 3 ![a, b, c] ∈ ℒ (p + q + r - 1) := by
  have h := hL.bracket_mem (k := 3) (by decide) (d := ![p, q, r]) (x := ![a, b, c])
    (fun i ↦ by fin_cases i <;> assumption)
  convert h using 2; simp [Fin.sum_univ_three]; ring

/-- Graded skew-symmetry of `l 2` on homogeneous inputs. -/
theorem IsLInftyAlgebra.two_swap (hL : IsLInftyAlgebra ℒ l) {p q : ℤ} {a b : L}
    (ha : a ∈ ℒ p) (hb : b ∈ ℒ q) : l 2 ![b, a] = -(p * q).negOnePow • l 2 ![a, b] := by
  have h := hL.skew (k := 2) (by decide) (Equiv.swap (0 : Fin 2) 1)
    (d := ![p, q]) (x := ![a, b]) (fun i ↦ by fin_cases i <;> assumption)
  have hcomp : ![a, b] ∘ (Equiv.swap (0 : Fin 2) 1) = ![b, a] := by ext i; fin_cases i <;> rfl
  have hs : antisymmKoszulSign (Equiv.swap (0 : Fin 2) 1) ![p, q] = -(p * q).negOnePow := by
    simpa using antisymmKoszulSign_swap_castSucc_succ (0 : Fin 1) ![p, q]
  rwa [hcomp, hs] at h

/-- Graded skew-symmetry of `l 3` under swapping the first two arguments. -/
theorem IsLInftyAlgebra.three_swap_01 (hL : IsLInftyAlgebra ℒ l) {p q r : ℤ} {a b c : L}
    (ha : a ∈ ℒ p) (hb : b ∈ ℒ q) (hc : c ∈ ℒ r) :
    l 3 ![b, a, c] = -(p * q).negOnePow • l 3 ![a, b, c] := by
  have h := hL.skew (k := 3) (by decide) (Equiv.swap (0 : Fin 3) 1)
    (d := ![p, q, r]) (x := ![a, b, c]) (fun i ↦ by fin_cases i <;> assumption)
  have hcomp : ![a, b, c] ∘ (Equiv.swap (0 : Fin 3) 1) = ![b, a, c] := by
    ext i; fin_cases i <;> rfl
  have hs : antisymmKoszulSign (Equiv.swap (0 : Fin 3) 1) ![p, q, r] = -(p * q).negOnePow := by
    simpa using antisymmKoszulSign_swap_castSucc_succ (0 : Fin 2) ![p, q, r]
  rwa [hcomp, hs] at h

/-- Graded skew-symmetry of `l 3` under swapping the last two arguments. -/
theorem IsLInftyAlgebra.three_swap_12 (hL : IsLInftyAlgebra ℒ l) {p q r : ℤ} {a b c : L}
    (ha : a ∈ ℒ p) (hb : b ∈ ℒ q) (hc : c ∈ ℒ r) :
    l 3 ![a, c, b] = -(q * r).negOnePow • l 3 ![a, b, c] := by
  have h := hL.skew (k := 3) (by decide) (Equiv.swap (1 : Fin 3) 2)
    (d := ![p, q, r]) (x := ![a, b, c]) (fun i ↦ by fin_cases i <;> assumption)
  have hcomp : ![a, b, c] ∘ (Equiv.swap (1 : Fin 3) 2) = ![a, c, b] := by
    ext i; fin_cases i <;> rfl
  have hs : antisymmKoszulSign (Equiv.swap (1 : Fin 3) 2) ![p, q, r] = -(q * r).negOnePow := by
    simpa using antisymmKoszulSign_swap_castSucc_succ (1 : Fin 2) ![p, q, r]
  rwa [hcomp, hs] at h

/-- Graded cyclic symmetry `l 3 ![c, a, b] = (-1)^{pr + qr} l 3 ![a, b, c]`. -/
theorem IsLInftyAlgebra.three_cycle_120 (hL : IsLInftyAlgebra ℒ l) {p q r : ℤ} {a b c : L}
    (ha : a ∈ ℒ p) (hb : b ∈ ℒ q) (hc : c ∈ ℒ r) :
    l 3 ![c, a, b] = (p * r + q * r).negOnePow • l 3 ![a, b, c] := by
  rw [hL.three_swap_01 ha hc hb, hL.three_swap_12 ha hb hc, smul_smul, neg_mul_neg,
    ← Int.negOnePow_add]

end IsLInftyOps

end LowSkewAndOps

end PaperLib.LInfty
