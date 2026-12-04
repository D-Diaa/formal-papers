module

public import PaperLib.Algebra.Group.SymmetricMultilinear

import Mathlib.GroupTheory.Perm.Fin

/-!
# Fin-Indexed Slot Permutations for Symmetric Multilinear Pairings

This module complements `PaperLib.Algebra.Group.SymmetricMultilinear` (`MultilinearMap.IsSymmetric`,
`MultilinearMap.evalDiag`) with `Fin`-indexed slot-permutation lemmas tailored for Arakelov
arithmetic intersection pairings and Hodge-index polarization:

1. `PaperLib.AlgebraicGeometry.Arakelov.apply_update_eq_cons_of_isSymmetric`: moving an updated
   slot `j` of a symmetric `(n + 1)`-linear map to slot `0`.
2. `PaperLib.AlgebraicGeometry.Arakelov.cons_cons_swap_of_isSymmetric`: swapping the first two
   entries of `Fin.cons x (Fin.cons y D)`.
3. `PaperLib.AlgebraicGeometry.Arakelov.cons_comp_perm_of_isSymmetric`: permuting the tail `D` of
   `Fin.cons x D`.

All declarations are proved unconditionally under standard Lean axioms.
-/

namespace PaperLib.AlgebraicGeometry.Arakelov

public section

section FinPermutations

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

/-- Moving an updated slot `j` of a symmetric `(n + 1)`-linear map to slot `0` gives
`B (Fin.cons x (fun i ↦ L (j.succAbove i)))`. -/
theorem apply_update_eq_cons_of_isSymmetric {n : ℕ} {B : (Fin (n + 1) → M) →ₘₗ[R] N}
    (hB : B.IsSymmetric) (L : Fin (n + 1) → M) (j : Fin (n + 1)) (x : M) :
    B (Function.update L j x) = B (Fin.cons x (fun i : Fin n ↦ L (j.succAbove i))) := by
  let σ : Equiv.Perm (Fin (n + 1)) :=
    (finSuccEquiv n).trans (finSuccEquiv' j).symm
  have h0 : σ 0 = j := by
    simp [σ]
  have hsucc : ∀ i : Fin n, σ i.succ = j.succAbove i := by
    intro i
    simp [σ]
  have hcomp : Function.update L j x ∘ σ = Fin.cons x (fun i : Fin n ↦ L (j.succAbove i)) := by
    funext k
    refine Fin.cases ?_ ?_ k
    · simp [Function.comp_apply, h0]
    · intro i
      have hne : j.succAbove i ≠ j := Fin.succAbove_ne j i
      simp [Function.comp_apply, hsucc i, hne]
  rw [← hcomp]
  exact (hB.apply_comp σ (Function.update L j x)).symm

/-- Swapping the first two entries of a symmetric `(m + 2)`-linear map preserves its value. -/
theorem cons_cons_swap_of_isSymmetric {m : ℕ} {B : (Fin (m + 2) → M) →ₘₗ[R] N}
    (hB : B.IsSymmetric) (x y : M) (D : Fin m → M) :
    B (Fin.cons x (Fin.cons y D)) = B (Fin.cons y (Fin.cons x D)) := by
  have hcomp : Fin.cons x (Fin.cons y D) ∘ Equiv.swap (0 : Fin (m + 2)) 1 =
      Fin.cons y (Fin.cons x D) := by
    funext k
    refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i) k
    · simp [Function.comp_apply]
    · simp [Function.comp_apply]
    · have h0 : j.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
      have h1 : j.succ.succ ≠ (1 : Fin (m + 2)) := by
        intro h
        exact Fin.succ_ne_zero j (Fin.succ_injective _ h)
      simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h0 h1]
  rw [← hcomp]
  exact (hB.apply_comp (Equiv.swap (0 : Fin (m + 2)) 1) (Fin.cons x (Fin.cons y D))).symm

/-- Permuting the tail of `Fin.cons x D` leaves a symmetric `(n + 1)`-linear map unchanged. -/
theorem cons_comp_perm_of_isSymmetric {n : ℕ} {B : (Fin (n + 1) → M) →ₘₗ[R] N}
    (hB : B.IsSymmetric) (x : M) (D : Fin n → M) (σ : Equiv.Perm (Fin n)) :
    B (Fin.cons x (D ∘ σ)) = B (Fin.cons x D) := by
  let τ : Equiv.Perm (Fin (n + 1)) :=
    (finSuccEquiv n).trans ((Equiv.optionCongr σ).trans (finSuccEquiv n).symm)
  have hcomp : Fin.cons x D ∘ τ = Fin.cons x (D ∘ σ) := by
    funext k
    refine Fin.cases ?_ ?_ k
    · simp [τ, Function.comp_apply]
    · intro i
      simp [τ, Function.comp_apply]
  rw [← hcomp]
  exact hB.apply_comp τ (Fin.cons x D)

end FinPermutations

end

end PaperLib.AlgebraicGeometry.Arakelov
