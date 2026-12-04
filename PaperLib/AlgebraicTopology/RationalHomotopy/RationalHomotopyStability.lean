/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Finiteness.Defs

import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Rational Homotopy Spaces and Contractible Vanishing

Defines the rationalized higher homotopy $\mathbb{Q}$-vector spaces
$\mathbb{Q} \otimes_{\mathbb{Z}} \pi_{j+2}(X, x_0)$ of a pointed topological space and proves
contractible-space triviality, finite-dimensionality, and vanishing of $\mathbb{Q}$-dimension
under standard Lean axioms inside `PaperLib.AlgebraicTopology.RationalHomotopy`.

## Main definitions

* `PaperLib.AlgebraicTopology.RationalHomotopy.RationalHomotopySpace`: the rationalized higher
  homotopy $\mathbb{Q}$-vector space $\mathbb{Q} \otimes_{\mathbb{Z}} \pi_{j+2}(X, x_0)$.

## Main results

* `subsingleton_rationalHomotopySpace_of_contractible`:
  triviality (`Subsingleton`) of `RationalHomotopySpace j X x₀` for any contractible space $X$.
* `finite_rationalHomotopySpace_of_contractible`:
  finite-dimensionality of `RationalHomotopySpace j X x₀` over $\mathbb{Q}$ when $X$ is
  contractible.
* `finrank_rationalHomotopySpace_of_contractible`:
  vanishing of `Module.finrank ℚ (RationalHomotopySpace j X x₀)` for any contractible space $X$.
* `subsingleton_rationalHomotopySpace_of_equiv_zero`:
  triviality (`Subsingleton`) of `RationalHomotopySpace j X x₀` from a $\mathbb{Q}$-linear
  equivalence to `Fin 0 → ℚ`.
* `finrank_fin_fun_rat`:
  finite rank formula $\dim_{\mathbb{Q}}(\mathrm{Fin}\,n \to \mathbb{Q}) = n$.

## References

* K. Igusa, *The stability theorem for smooth pseudoisotopies*, K-Theory **2** (1988), 1–355.

## Tags

rational homotopy, higher homotopy group, contractible space, finrank, tensor product
-/

public section
noncomputable section

open scoped TensorProduct

universe u

namespace PaperLib.AlgebraicTopology.RationalHomotopy

/-- Rationalized higher homotopy $\mathbb{Q}$-vector space
$\mathbb{Q} \otimes_{\mathbb{Z}} \pi_{j+2}(X, x_0)$ ($j \ge 0$). -/
abbrev RationalHomotopySpace (j : ℕ) (X : Type u) [TopologicalSpace X] (x₀ : X) : Type u :=
  ℚ ⊗[ℤ] Additive (HomotopyGroup.Pi (j + 2) X x₀)

/-- In any contractible space $X$, every higher homotopy group $\pi_{j+2}(X, x_0)$ is trivial, so
its rationalized homotopy space `RationalHomotopySpace j X x₀` is a `Subsingleton`. -/
theorem subsingleton_rationalHomotopySpace_of_contractible (j : ℕ) (X : Type u)
    [TopologicalSpace X] [ContractibleSpace X] (x₀ : X) :
    Subsingleton (RationalHomotopySpace j X x₀) := by
  let f : C(X, Unit) := ContinuousMap.const X ()
  have hweq : f.IsWeakHomotopyEquivalence :=
    ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace f
  have hinj : Function.Injective (HomotopyGroup.map (N := Fin (j + 2)) f rfl) :=
    (hweq.bijective (j + 2) x₀).1
  have hsub_punit : Subsingleton (HomotopyGroup.Pi (j + 2) Unit ()) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun p q ↦ congrArg Quotient.mk' <|
      GenLoop.ext _ _ fun _ ↦ Subsingleton.elim _ _⟩
  have hsub_pi : Subsingleton (Additive (HomotopyGroup.Pi (j + 2) X x₀)) :=
    ⟨fun a b ↦ Additive.toMul.injective (hinj (hsub_punit.elim _ _))⟩
  exact ⟨fun z₁ z₂ ↦ by
    have hz : ∀ z : RationalHomotopySpace j X x₀, z = 0 := fun z ↦
      TensorProduct.inductionOn (motive := fun w ↦ w = 0) z
        (fun q m ↦ by rw [hsub_pi.elim m 0, TensorProduct.tmul_zero])
        (fun x y hx hy ↦ by rw [hx, hy, add_zero])
    exact (hz z₁).trans (hz z₂).symm⟩

/-- In any contractible space $X$, `RationalHomotopySpace j X x₀` is finite-dimensional over
$\mathbb{Q}$. -/
theorem finite_rationalHomotopySpace_of_contractible (j : ℕ) (X : Type u) [TopologicalSpace X]
    [ContractibleSpace X] (x₀ : X) :
    Module.Finite ℚ (RationalHomotopySpace j X x₀) := by
  have hsub := subsingleton_rationalHomotopySpace_of_contractible j X x₀
  exact ⟨⟨∅, by ext x; simp [hsub.elim x 0]⟩⟩

/-- In any contractible space $X$, `Module.finrank ℚ (RationalHomotopySpace j X x₀)` vanishes. -/
theorem finrank_rationalHomotopySpace_of_contractible (j : ℕ) (X : Type u) [TopologicalSpace X]
    [ContractibleSpace X] (x₀ : X) :
    Module.finrank ℚ (RationalHomotopySpace j X x₀) = 0 := by
  have := subsingleton_rationalHomotopySpace_of_contractible j X x₀
  exact Module.finrank_zero_of_subsingleton

/-- Any rationalized homotopy space linearly equivalent over $\mathbb{Q}$ to `Fin 0 → ℚ` is a
`Subsingleton`. -/
theorem subsingleton_rationalHomotopySpace_of_equiv_zero {j : ℕ} {X : Type u} [TopologicalSpace X]
    {x₀ : X} (e : RationalHomotopySpace j X x₀ ≃ₗ[ℚ] (Fin 0 → ℚ)) :
    Subsingleton (RationalHomotopySpace j X x₀) :=
  ⟨fun _ _ ↦ e.injective (Subsingleton.elim _ _)⟩

/-- The $\mathbb{Q}$-vector space $\mathrm{Fin}\,n \to \mathbb{Q}$ has $\mathbb{Q}$-dimension equal
to $n$. -/
theorem finrank_fin_fun_rat (n : ℕ) : Module.finrank ℚ (Fin n → ℚ) = n :=
  Module.finrank_fin_fun (R := ℚ)

end PaperLib.AlgebraicTopology.RationalHomotopy
