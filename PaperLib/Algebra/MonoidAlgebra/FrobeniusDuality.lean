/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.GroupTheory.Perm.Fin

/-!
# Symmetric Frobenius Self-Duality of Group Algebras

For any commutative ring `k` and group `G`, the group algebra `MonoidAlgebra k G` carries a
canonical `k`-bilinear pairing `(x, y) ↦ (x * y).coeff 1` induced by extracting the identity
coefficient. This module establishes the fundamental properties of this pairing for arbitrary
(possibly infinite) groups `G` and constructs the explicit symmetric Frobenius self-duality
isomorphism `MonoidAlgebra k G ≃ₗ[k] Module.Dual k (MonoidAlgebra k G)` when `G` is finite:

1. **Frobenius trace pairing (`PaperLib.Algebra.MonoidAlgebra.frobeniusTracePairing`)**: defines
   the `k`-linear map `x ↦ (y ↦ (x * y).coeff 1)` into `Module.Dual k (MonoidAlgebra k G)` and
   gives its monomial evaluation formula `frobeniusTracePairing_single_single`.
2. **Symmetry, Frobenius associativity, and injectivity**: proves
   `frobeniusTracePairing_symm`, `frobeniusTracePairing_mul_left`, and
   `frobeniusTracePairing_injective` for arbitrary (possibly infinite) groups `G`.
3. **Finite-group self-duality equivalence**: upgrades `frobeniusTracePairing` to the `k`-linear
   equivalence `frobeniusTraceLinearEquiv` for `[Finite G]`, with explicit inverse formula
   `φ ↦ ∑ g : G, MonoidAlgebra.single g (φ (MonoidAlgebra.single g⁻¹ 1))` and coefficient
   formula `((frobeniusTraceLinearEquiv k G).symm φ).coeff g = φ (MonoidAlgebra.single g⁻¹ 1)`.

## Main definitions

* `PaperLib.Algebra.MonoidAlgebra.frobeniusTracePairing`: the `k`-linear Frobenius trace pairing
  `MonoidAlgebra k G →ₗ[k] Module.Dual k (MonoidAlgebra k G)` sending `x` to `y ↦ (x * y).coeff 1`.
* `PaperLib.Algebra.MonoidAlgebra.frobeniusTraceLinearEquiv`: the `k`-linear self-duality
  isomorphism `MonoidAlgebra k G ≃ₗ[k] Module.Dual k (MonoidAlgebra k G)` for a finite group `G`.

## Main results

* `PaperLib.Algebra.MonoidAlgebra.frobeniusTracePairing_apply`,
  `PaperLib.Algebra.MonoidAlgebra.frobeniusTracePairing_single_single`: evaluation and monomial
  formulas for `frobeniusTracePairing`.
* `PaperLib.Algebra.MonoidAlgebra.frobeniusTracePairing_symm`,
  `PaperLib.Algebra.MonoidAlgebra.frobeniusTracePairing_mul_left`,
  `PaperLib.Algebra.MonoidAlgebra.frobeniusTracePairing_injective`: symmetry, Frobenius
  associativity, and injectivity for arbitrary groups `G`.
* `PaperLib.Algebra.MonoidAlgebra.frobeniusTraceLinearEquiv_apply`,
  `PaperLib.Algebra.MonoidAlgebra.frobeniusTraceLinearEquiv_symm_apply`,
  `PaperLib.Algebra.MonoidAlgebra.frobeniusTraceLinearEquiv_symm_coeff`: forward evaluation,
  inverse sum formula, and `[Fintype]`-free coefficient formula for `frobeniusTraceLinearEquiv`.

## References

* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics **189**, Springer,
  1999, doi:10.1007/978-1-4612-0525-8.
* W. G. Dwyer, J. P. C. Greenlees, and S. Iyengar, *Duality in algebra and topology*, Adv. Math.
  **200** (2006), no. 2, 357–402, doi:10.1016/j.aim.2005.11.004, arXiv:math/0510247.

## Tags

group algebra, Frobenius algebra, symmetric algebra, Frobenius pairing, self-duality
-/

public section

noncomputable section

namespace PaperLib.Algebra.MonoidAlgebra

universe u v

/-- The canonical Frobenius trace pairing
`MonoidAlgebra k G →ₗ[k] Module.Dual k (MonoidAlgebra k G)` sending `x` to `y ↦ (x * y).coeff 1`. -/
@[expose] def frobeniusTracePairing (k : Type u) [CommRing k] (G : Type v) [Group G] :
    MonoidAlgebra k G →ₗ[k] Module.Dual k (MonoidAlgebra k G) where
  toFun x :=
    { toFun := fun y ↦ (x * y).coeff 1
      map_add' := fun y₁ y₂ ↦ by simp only [mul_add, MonoidAlgebra.coeff_add, Finsupp.add_apply]
      map_smul' := fun c y ↦ by
        simp only [Algebra.mul_smul_comm, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
          smul_eq_mul, RingHom.id_apply] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, add_mul, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, LinearMap.add_apply]
  map_smul' c x := LinearMap.ext fun y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_mul_assoc, MonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.smul_apply]

/-- Evaluation of `frobeniusTracePairing k G x` at `y` is `(x * y).coeff 1`. -/
@[simp] theorem frobeniusTracePairing_apply (k : Type u) [CommRing k] (G : Type v) [Group G]
    (x y : MonoidAlgebra k G) :
    frobeniusTracePairing k G x y = (x * y).coeff 1 := rfl

/-- On monomials `single g a` and `single h b`, `frobeniusTracePairing k G` evaluates to
`a * b` if `g * h = 1` and `0` otherwise. -/
theorem frobeniusTracePairing_single_single (k : Type u) [CommRing k] (G : Type v) [Group G]
    [DecidableEq G] (g h : G) (a b : k) :
    frobeniusTracePairing k G (MonoidAlgebra.single g a) (MonoidAlgebra.single h b) =
      if g * h = 1 then a * b else 0 := by
  rw [frobeniusTracePairing_apply, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, eq_comm]

/-- Symmetry of the Frobenius trace pairing: `frobeniusTracePairing k G x y =
frobeniusTracePairing k G y x` for any (possibly infinite) group `G`. -/
theorem frobeniusTracePairing_symm (k : Type u) [CommRing k] (G : Type v) [Group G]
    (x y : MonoidAlgebra k G) :
    frobeniusTracePairing k G x y = frobeniusTracePairing k G y x := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  | single g a =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, LinearMap.add_apply, hy₁, hy₂]
    | single h b =>
      simp only [frobeniusTracePairing_single_single]
      have hiff : g * h = 1 ↔ h * g = 1 := by
        rw [mul_eq_one_iff_eq_inv, mul_eq_one_iff_inv_eq, eq_comm]
      simp only [hiff, mul_comm a b]

/-- Frobenius associativity: `frobeniusTracePairing k G (x * y) z =
frobeniusTracePairing k G x (y * z)`. -/
theorem frobeniusTracePairing_mul_left (k : Type u) [CommRing k] (G : Type v) [Group G]
    (x y z : MonoidAlgebra k G) :
    frobeniusTracePairing k G (x * y) z = frobeniusTracePairing k G x (y * z) := by
  simp only [frobeniusTracePairing_apply, mul_assoc]

private lemma frobeniusTracePairing_single_inv_one (k : Type u) [CommRing k] (G : Type v) [Group G]
    (x : MonoidAlgebra k G) (g : G) :
    frobeniusTracePairing k G x (MonoidAlgebra.single g⁻¹ (1 : k)) = x.coeff g := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx₁, hx₂]
  | single h a =>
    rw [frobeniusTracePairing_single_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      mul_inv_eq_one, mul_one]

/-- Left nondegeneracy (injectivity) of `frobeniusTracePairing k G` for any (possibly infinite)
group `G`. -/
theorem frobeniusTracePairing_injective (k : Type u) [CommRing k] (G : Type v) [Group G] :
    Function.Injective (frobeniusTracePairing k G) := by
  intro x₁ x₂ h
  ext g
  have hg := congrArg (fun φ : Module.Dual k (MonoidAlgebra k G) ↦
    φ (MonoidAlgebra.single g⁻¹ (1 : k))) h
  simpa only [frobeniusTracePairing_single_inv_one] using hg

/-- Symmetric Frobenius self-duality isomorphism
`MonoidAlgebra k G ≃ₗ[k] Module.Dual k (MonoidAlgebra k G)` for a finite group `G`, extending
`frobeniusTracePairing k G`. -/
def frobeniusTraceLinearEquiv (k : Type u) [CommRing k] (G : Type v) [Group G] [Finite G] :
    MonoidAlgebra k G ≃ₗ[k] Module.Dual k (MonoidAlgebra k G) :=
  let _ : Fintype G := Fintype.ofFinite G
  { toLinearMap := frobeniusTracePairing k G
    invFun := fun φ ↦ ∑ g : G, MonoidAlgebra.single g (φ (MonoidAlgebra.single g⁻¹ 1))
    left_inv := fun x ↦ by
      classical
      ext h
      simp only [LinearMap.toFun_eq_coe, frobeniusTracePairing_single_inv_one,
        MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.coe_finsetSum,
        Finset.sum_apply, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    right_inv := fun φ ↦ LinearMap.ext fun y ↦ by
      classical
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp only [map_zero]
      | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
      | single h b =>
        simp only [LinearMap.toFun_eq_coe, map_sum, LinearMap.sum_apply]
        rw [Finset.sum_eq_single h⁻¹]
        · rw [frobeniusTracePairing_single_single]
          simp only [inv_mul_cancel, ↓reduceIte, inv_inv, mul_comm _ b]
          rw [← smul_eq_mul, ← LinearMap.map_smul, MonoidAlgebra.smul_single', mul_one]
        · intro g _ hg
          rw [frobeniusTracePairing_single_single]
          have hne : g * h ≠ 1 := fun hgh ↦ hg (mul_eq_one_iff_eq_inv.mp hgh)
          simp only [hne, ↓reduceIte]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim }

/-- Forward evaluation of `frobeniusTraceLinearEquiv k G` agrees with
`frobeniusTracePairing k G`. -/
@[simp] theorem frobeniusTraceLinearEquiv_apply (k : Type u) [CommRing k] (G : Type v) [Group G]
    [Finite G] (x : MonoidAlgebra k G) :
    frobeniusTraceLinearEquiv k G x = frobeniusTracePairing k G x := by
  rfl

/-- Coefficient recovery for the inverse of `frobeniusTraceLinearEquiv k G`, without requiring a
`[Fintype G]` instance. -/
theorem frobeniusTraceLinearEquiv_symm_coeff (k : Type u) [CommRing k] (G : Type v) [Group G]
    [Finite G] (φ : Module.Dual k (MonoidAlgebra k G)) (g : G) :
    ((frobeniusTraceLinearEquiv k G).symm φ).coeff g = φ (MonoidAlgebra.single g⁻¹ 1) := by
  rw [← frobeniusTracePairing_single_inv_one k G ((frobeniusTraceLinearEquiv k G).symm φ) g,
    ← frobeniusTraceLinearEquiv_apply k G, LinearEquiv.apply_symm_apply]

/-- Explicit finite-sum formula for `(frobeniusTraceLinearEquiv k G).symm φ` given `[Fintype G]`. -/
theorem frobeniusTraceLinearEquiv_symm_apply (k : Type u) [CommRing k] (G : Type v) [Group G]
    [Fintype G] (φ : Module.Dual k (MonoidAlgebra k G)) :
    (frobeniusTraceLinearEquiv k G).symm φ =
      ∑ g : G, MonoidAlgebra.single g (φ (MonoidAlgebra.single g⁻¹ 1)) := by
  classical
  ext h
  rw [frobeniusTraceLinearEquiv_symm_coeff, MonoidAlgebra.coeff_sum]
  simp only [MonoidAlgebra.coeff_single, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private example :
    let e := frobeniusTraceLinearEquiv ℤ (Equiv.Perm (Fin 3))
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    e (MonoidAlgebra.single σ (3 : ℤ)) (MonoidAlgebra.single σ (5 : ℤ)) = 15 ∧
      e (MonoidAlgebra.single σ (3 : ℤ)) (MonoidAlgebra.single τ (5 : ℤ)) = 0 ∧
      e.symm (e (MonoidAlgebra.single σ (3 : ℤ) + MonoidAlgebra.single 1 (-2 : ℤ))) =
        MonoidAlgebra.single σ (3 : ℤ) + MonoidAlgebra.single 1 (-2 : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [frobeniusTraceLinearEquiv_apply, frobeniusTracePairing_single_single,
      Equiv.swap_mul_self, ↓reduceIte]
    rfl
  · simp only [frobeniusTraceLinearEquiv_apply, frobeniusTracePairing_single_single]
    have hne : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ≠ 1 := by decide
    simp only [hne, ↓reduceIte]
  · exact LinearEquiv.symm_apply_apply _ _

end PaperLib.Algebra.MonoidAlgebra
