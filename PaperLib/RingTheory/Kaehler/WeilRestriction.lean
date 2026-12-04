/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.Algebra.DualNumber.Map
public import TauCeti.RingTheory.WeilRestriction.Basic

import Mathlib.Algebra.Polynomial.Derivation
import TauCeti.RingTheory.Derivation.TrivSqZeroExt

/-!
# Square-Zero Lifts, Derivations, and Kähler Differentials of Weil Restrictions

First-order infinitesimal geometry of Weil restrictions along finite projective algebras via scalar
extension of trivial square-zero extensions through `B ⊗[A] -`, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Scalar extension of trivial square-zero extensions and dual numbers**: endows `B ⊗[A] M` with
   its `(B ⊗[A] R)`-module and symmetric opposite `(B ⊗[A] R)ᵐᵒᵖ`-module structures at semiring
   and commutative semiring generality (`PaperLib.CentralBaseChange`), and constructs canonical
   `B`-algebra isomorphisms `B ⊗[A] TrivSqZeroExt R M ≃ₐ[B] TrivSqZeroExt (B ⊗[A] R) (B ⊗[A] M)`
   (`PaperLib.TrivSqZeroExt.baseChangeAlgEquiv`) and
   `B ⊗[A] DualNumber R ≃ₐ[B] DualNumber (B ⊗[A] R)` (`PaperLib.DualNumber.baseChangeAlgEquiv`),
   natural along `AlgHom.dualNumberMap`.
2. **Dual-number tangent points and square-zero lifts**: relates `A`-algebra dual-number points of
   `WeilRestriction A B C` to `B`-algebra dual-number points of `C` (`dualNumberHomEquiv`),
   naturally in both the test algebra and `C`, and establishes the fiberwise correspondence for
   square-zero lifts (`trivSqZeroExtLiftEquiv`) with explicit universal-coefficient contraction
   formulas.
3. **Relative derivations, Zariski tangent spaces, and Kähler differentials**: establishes a
   `T`-linear equivalence `Derivation A (WeilRestriction A B C) M ≃ₗ[T] Derivation B C N` along a
   compatible point tower (`derivationTowerLinearEquiv`) and in the model tensor case
   (`derivationLinearEquiv`), specializes to Zariski tangent spaces at rational points
   (`zariskiTangentLinearEquiv`), proves generation of `Ω[WeilRestriction A B C⁄A]` by
   differentials of universal coefficients (`span_range_derivation_universalCoefficient`), and
   contrasts terminal vanishing (`C = B`) with nontriviality over `ℤ`, `ℤ × ℤ`, and `(ℤ × ℤ)[X]`.

## Main definitions

* `PaperLib.CentralBaseChange.semiringLsmul`, `PaperLib.CentralBaseChange.semiringModule`,
  `PaperLib.CentralBaseChange.opModule`: scalar-extension and opposite module structures on
  `B ⊗[A] M` at semiring and commutative semiring generality.
* `PaperLib.TrivSqZeroExt.baseChangeAlgEquiv`, `PaperLib.DualNumber.baseChangeAlgEquiv`:
  `B`-algebra isomorphisms for scalar extensions of `TrivSqZeroExt` and `DualNumber`.
* `PaperLib.RingTheory.Kaehler.WeilRestriction.dualNumberHomEquiv`,
  `PaperLib.RingTheory.Kaehler.WeilRestriction.trivSqZeroExtLiftEquiv`: dual-number tangent-point
  bijection and fiberwise square-zero lift correspondence.
* `PaperLib.RingTheory.Kaehler.WeilRestriction.derivationTowerLinearEquiv`,
  `PaperLib.RingTheory.Kaehler.WeilRestriction.derivationLinearEquiv`,
  `PaperLib.RingTheory.Kaehler.WeilRestriction.zariskiTangentLinearEquiv`: relative derivation and
  Zariski tangent space linear equivalences.

## Main results

* `PaperLib.DualNumber.baseChangeAlgEquiv_comp_lTensor_dualNumberMap`: naturality of dual-number
  base change along `AlgHom.dualNumberMap`.
* `PaperLib.RingTheory.Kaehler.WeilRestriction.dualNumberHomEquiv_comp_dualNumberMap`,
  `PaperLib.RingTheory.Kaehler.WeilRestriction.dualNumberHomEquiv_comp_map`,
  `PaperLib.RingTheory.Kaehler.WeilRestriction.fstHom_comp_dualNumberHomEquiv`: functoriality and
  base-point compatibility of `dualNumberHomEquiv`.
* `PaperLib.RingTheory.Kaehler.WeilRestriction.snd_trivSqZeroExtLiftEquiv_universalCoefficient`,
  `PaperLib.RingTheory.Kaehler.WeilRestriction.derivation_ext`,
  `PaperLib.RingTheory.Kaehler.WeilRestriction.derivationTowerLinearEquiv_universalCoefficient`,
  `PaperLib.RingTheory.Kaehler.WeilRestriction.zariskiTangentLinearEquiv_universalCoefficient`:
  universal-coefficient contraction formulas and derivation extensionality.
* `PaperLib.RingTheory.Kaehler.WeilRestriction.span_range_derivation_universalCoefficient`:
  generation of `Ω[WeilRestriction A B C⁄A]` by differentials of universal coefficients.
* `PaperLib.RingTheory.Kaehler.WeilRestriction.subsingleton_derivation_terminal`,
  `PaperLib.RingTheory.Kaehler.WeilRestriction.subsingleton_derivation_int_prod_self`,
  `PaperLib.RingTheory.Kaehler.WeilRestriction.nontrivial_derivation_int_prod_polynomial`,
  `PaperLib.RingTheory.Kaehler.WeilRestriction.nontrivial_kaehlerDifferential_int_prod_polynomial`:
  terminal vanishing and nontriviality witnesses over `ℤ`, `ℤ × ℤ`, and `(ℤ × ℤ)[X]`.

## References

* [S. Bosch, W. Lütkebohmert, and M. Raynaud, *Néron Models*][bosch_lutkebohmert_raynaud_1990]
  (1990), Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 21, Springer-Verlag, Berlin,
  Section 7.6, Proposition 5, ISBN 978-3-540-50587-7.
* [B. Conrad, O. Gabber, and G. Prasad, *Pseudo-reductive Groups*][conrad_gabber_prasad_2015]
  (2015), 2nd ed., New Mathematical Monographs 26, Cambridge University Press, Cambridge,
  Appendix A.5, Proposition A.5.2(3), ISBN 978-1-107-08723-1.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  Ch. 9, §25, doi:10.1017/CBO9781139171762, ISBN 9781139171762.
* [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018), Tag 05YA,
  https://stacks.math.columbia.edu/tag/05YA.

## Tags

Weil restriction, trivial square-zero extension, dual numbers, derivations, Zariski tangent space,
Kähler differentials
-/

public noncomputable section

open scoped TensorProduct Polynomial

namespace PaperLib

namespace CentralBaseChange

section Semiring

variable (A : Type*) [CommSemiring A] (B : Type*) [CommSemiring B] [Algebra A B]
  (R : Type*) [Semiring R] [Algebra A R]
  (M : Type*) [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower A R M]

/-- The action of `B ⊗[A] R` on `B ⊗[A] M` at semiring generality, bundled as a `B`-algebra
homomorphism into `Module.End B (B ⊗[A] M)`. -/
def semiringLsmul : B ⊗[A] R →ₐ[B] Module.End B (B ⊗[A] M) :=
  Algebra.TensorProduct.lift (Algebra.ofId B _)
    ((Module.End.baseChangeHom A B M).comp (Algebra.lsmul A A M))
    fun b _ ↦ by simpa only [Algebra.ofId_apply] using Algebra.commute_algebraMap_left b _

/-- The `(B ⊗[A] R)`-module structure on `B ⊗[A] M` at semiring generality, characterized by
`(b₁ ⊗ₜ r) • (b₂ ⊗ₜ m) = (b₁ * b₂) ⊗ₜ (r • m)`. Activated locally with low priority so that on
`B ⊗[A] R` itself `Semiring.toModule` takes precedence. -/
abbrev semiringModule : Module (B ⊗[A] R) (B ⊗[A] M) :=
  Module.compHom _ (semiringLsmul A B R M).toRingHom

attribute [local instance low] semiringModule

variable {A B R M}

/-- Scalar multiplication on `B ⊗[A] M` under `CentralBaseChange.semiringModule` is given by
evaluating `CentralBaseChange.semiringLsmul`. -/
theorem semiringModule_smul_def (t : B ⊗[A] R) (x : B ⊗[A] M) :
    t • x = semiringLsmul A B R M t x := rfl

/-- On pure tensors, `(b₁ ⊗ₜ r) • (b₂ ⊗ₜ m) = (b₁ * b₂) ⊗ₜ (r • m)` under
`CentralBaseChange.semiringModule`. -/
@[simp, grind =]
theorem semiringModule_tmul_smul_tmul (b₁ b₂ : B) (r : R) (m : M) :
    (b₁ ⊗ₜ[A] r) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (r • m) := by
  rw [semiringModule_smul_def, semiringLsmul, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, AlgHom.comp_apply]
  change (b₁ • (Algebra.lsmul A A M r).baseChange B) (b₂ ⊗ₜ[A] m) = _
  simp [TensorProduct.smul_tmul']

/-- Scalar multiplication by `B` on `B ⊗[A] M` factors through `B → B ⊗[A] R`. -/
scoped instance instIsScalarTowerSemiringModule : IsScalarTower B (B ⊗[A] R) (B ⊗[A] M) where
  smul_assoc b t x := by
    simp only [semiringModule_smul_def, map_smul, LinearMap.smul_apply]

end Semiring

section CommSemiring

variable (A B R M : Type*) [CommSemiring A] [CommSemiring B] [Algebra A B]
  [CommSemiring R] [Algebra A R] [AddCommMonoid M] [Module A M]
  [Module (B ⊗[A] R) (B ⊗[A] M)]

/-- The symmetric opposite `(B ⊗[A] R)ᵐᵒᵖ`-module structure on `B ⊗[A] M` when `B` and `R` are
commutative `A`-algebras. -/
abbrev opModule : Module (B ⊗[A] R)ᵐᵒᵖ (B ⊗[A] M) :=
  Module.compHom _ ((RingHom.id (B ⊗[A] R)).fromOpposite mul_comm)

attribute [local instance low] opModule

variable {A B R M}

/-- Left and right scalar actions of `B ⊗[A] R` on `B ⊗[A] M` coincide. -/
scoped instance instIsCentralScalarOpModule : IsCentralScalar (B ⊗[A] R) (B ⊗[A] M) :=
  ⟨fun _ _ ↦ rfl⟩

end CommSemiring

end CentralBaseChange

namespace TrivSqZeroExt

open _root_.TrivSqZeroExt

section BaseChange

variable (A B R M : Type*) [CommSemiring A] [CommSemiring B] [CommSemiring R]
  [Algebra A B] [Algebra A R] [AddCommMonoid M] [Module A M] [Module R M]
  [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [IsScalarTower A R M]
  [Module (B ⊗[A] R) (B ⊗[A] M)] [Module (B ⊗[A] R)ᵐᵒᵖ (B ⊗[A] M)]
  [IsCentralScalar (B ⊗[A] R) (B ⊗[A] M)] [IsScalarTower B (B ⊗[A] R) (B ⊗[A] M)]

/-- Scalar extension of a trivial square-zero extension along a commutative `A`-algebra `B`:
the canonical `B`-algebra isomorphism
`B ⊗[A] TrivSqZeroExt R M ≃ₐ[B] TrivSqZeroExt (B ⊗[A] R) (B ⊗[A] M)` sending
`b ⊗ₜ x ↦ inl (b ⊗ₜ x.fst) + inr (b ⊗ₜ x.snd)`. -/
def baseChangeAlgEquiv
    (hsmul : ∀ (b₁ b₂ : B) (r : R) (m : M),
      (b₁ ⊗ₜ[A] r) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (r • m) := by simp) :
    B ⊗[A] _root_.TrivSqZeroExt R M ≃ₐ[B] _root_.TrivSqZeroExt (B ⊗[A] R) (B ⊗[A] M) :=
  AlgEquiv.ofLinearEquiv (TensorProduct.prodRight A B B R M)
    (_root_.TrivSqZeroExt.ext rfl (TensorProduct.tmul_zero M (1 : B)))
    (fun x y ↦ by
      let f : B ⊗[A] _root_.TrivSqZeroExt R M →ₗ[B]
          _root_.TrivSqZeroExt (B ⊗[A] R) (B ⊗[A] M) :=
        (TensorProduct.prodRight A B B R M).toLinearMap
      change f (x * y) = f x * f y
      induction x using TensorProduct.inductionOn with
      | tmul b₁ z₁ =>
        induction y using TensorProduct.inductionOn with
        | tmul b₂ z₂ =>
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          refine _root_.TrivSqZeroExt.ext
            (Algebra.TensorProduct.tmul_mul_tmul b₁ b₂ z₁.fst z₂.fst).symm ?_
          change (b₁ * b₂) ⊗ₜ[A] (z₁.fst • z₂.snd + MulOpposite.op z₂.fst • z₁.snd) =
            (b₁ ⊗ₜ[A] z₁.fst) • (b₂ ⊗ₜ[A] z₂.snd) +
              MulOpposite.op (b₂ ⊗ₜ[A] z₂.fst) • (b₁ ⊗ₜ[A] z₁.snd)
          rw [TensorProduct.tmul_add, op_smul_eq_smul, op_smul_eq_smul, hsmul,
            mul_comm b₁ b₂, hsmul]
        | add y₁ y₂ hy₁ hy₂ => rw [mul_add, map_add, map_add, mul_add, hy₁, hy₂]
      | add x₁ x₂ hx₁ hx₂ => rw [add_mul, map_add, map_add, add_mul, hx₁, hx₂])

variable {A B R M}

/-- At the `B`-module level, `TrivSqZeroExt.baseChangeAlgEquiv` is `TensorProduct.prodRight`. -/
theorem baseChangeAlgEquiv_def
    (hsmul : ∀ b₁ b₂ : B, ∀ r : R, ∀ m : M, (b₁ ⊗ₜ[A] r) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (r • m))
    (z : B ⊗[A] _root_.TrivSqZeroExt R M) :
    baseChangeAlgEquiv A B R M hsmul z = TensorProduct.prodRight A B B R M z := by rfl

/-- The first component of `TrivSqZeroExt.baseChangeAlgEquiv` applies
`Algebra.TensorProduct.lTensor B (fstHom A R M)`. -/
@[simp, grind =]
theorem fst_baseChangeAlgEquiv
    (hsmul : ∀ b₁ b₂ : B, ∀ r : R, ∀ m : M, (b₁ ⊗ₜ[A] r) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (r • m))
    (z : B ⊗[A] _root_.TrivSqZeroExt R M) :
    (baseChangeAlgEquiv A B R M hsmul z).fst =
      Algebra.TensorProduct.lTensor (S := B) B (fstHom A R M) z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ hz₁ hz₂ => rw [map_add, fst_add, map_add, hz₁, hz₂]

/-- The second component of `TrivSqZeroExt.baseChangeAlgEquiv` applies `lTensor B` of `sndHom`. -/
@[simp, grind =]
theorem snd_baseChangeAlgEquiv
    (hsmul : ∀ b₁ b₂ : B, ∀ r : R, ∀ m : M, (b₁ ⊗ₜ[A] r) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (r • m))
    (z : B ⊗[A] _root_.TrivSqZeroExt R M) :
    (baseChangeAlgEquiv A B R M hsmul z).snd =
      ((sndHom R M).restrictScalars A).lTensor B z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ hz₁ hz₂ => rw [map_add, snd_add, map_add, hz₁, hz₂]

/-- `TrivSqZeroExt.baseChangeAlgEquiv` sends `b ⊗ₜ inl r` to `inl (b ⊗ₜ r)`. -/
@[simp, grind =]
theorem baseChangeAlgEquiv_tmul_inl
    (hsmul : ∀ b₁ b₂ : B, ∀ r : R, ∀ m : M, (b₁ ⊗ₜ[A] r) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (r • m))
    (b : B) (r : R) :
    baseChangeAlgEquiv A B R M hsmul (b ⊗ₜ[A] inl r) = inl (b ⊗ₜ[A] r) := by ext <;> simp

/-- `TrivSqZeroExt.baseChangeAlgEquiv` sends `b ⊗ₜ inr m` to `inr (b ⊗ₜ m)`. -/
@[simp, grind =]
theorem baseChangeAlgEquiv_tmul_inr
    (hsmul : ∀ b₁ b₂ : B, ∀ r : R, ∀ m : M, (b₁ ⊗ₜ[A] r) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (r • m))
    (b : B) (m : M) :
    baseChangeAlgEquiv A B R M hsmul (b ⊗ₜ[A] inr m) = inr (b ⊗ₜ[A] m) := by ext <;> simp

/-- On pure tensors, `TrivSqZeroExt.baseChangeAlgEquiv` sends `b ⊗ₜ x` to
`inl (b ⊗ₜ x.fst) + inr (b ⊗ₜ x.snd)`. -/
theorem baseChangeAlgEquiv_tmul
    (hsmul : ∀ b₁ b₂ : B, ∀ r : R, ∀ m : M, (b₁ ⊗ₜ[A] r) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (r • m))
    (b : B) (x : _root_.TrivSqZeroExt R M) :
    baseChangeAlgEquiv A B R M hsmul (b ⊗ₜ[A] x) =
      inl (b ⊗ₜ[A] x.fst) + inr (b ⊗ₜ[A] x.snd) := by ext <;> simp

/-- The inverse of `TrivSqZeroExt.baseChangeAlgEquiv` sends `inl u` to
`Algebra.TensorProduct.lTensor B (inlAlgHom A R M) u`. -/
@[simp, grind =]
theorem baseChangeAlgEquiv_symm_inl
    (hsmul : ∀ b₁ b₂ : B, ∀ r : R, ∀ m : M, (b₁ ⊗ₜ[A] r) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (r • m))
    (u : B ⊗[A] R) :
    (baseChangeAlgEquiv A B R M hsmul).symm (inl u) =
      Algebra.TensorProduct.lTensor (S := B) B (inlAlgHom A R M) u := by
  refine (baseChangeAlgEquiv A B R M hsmul).injective ?_
  rw [AlgEquiv.apply_symm_apply]
  induction u using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hu₁ hu₂ => rw [inl_add, map_add, map_add, ← hu₁, ← hu₂]

/-- The inverse of `TrivSqZeroExt.baseChangeAlgEquiv` sends `inr v` to `lTensor B` of `inrHom` at
`v`. -/
@[simp, grind =]
theorem baseChangeAlgEquiv_symm_inr
    (hsmul : ∀ b₁ b₂ : B, ∀ r : R, ∀ m : M, (b₁ ⊗ₜ[A] r) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (r • m))
    (v : B ⊗[A] M) :
    (baseChangeAlgEquiv A B R M hsmul).symm (inr v) =
      ((inrHom R M).restrictScalars A).lTensor B v := by
  refine (baseChangeAlgEquiv A B R M hsmul).injective ?_
  rw [AlgEquiv.apply_symm_apply]
  induction v using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hv₁ hv₂ => rw [inr_add, map_add, map_add, ← hv₁, ← hv₂]

/-- Explicit inverse formula for `TrivSqZeroExt.baseChangeAlgEquiv`: `(u, v)` maps to
`(id_B ⊗ inl)(u) + (id_B ⊗ inr)(v)`. -/
theorem baseChangeAlgEquiv_symm_apply
    (hsmul : ∀ b₁ b₂ : B, ∀ r : R, ∀ m : M, (b₁ ⊗ₜ[A] r) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (r • m))
    (z : _root_.TrivSqZeroExt (B ⊗[A] R) (B ⊗[A] M)) :
    (baseChangeAlgEquiv A B R M hsmul).symm z =
      Algebra.TensorProduct.lTensor (S := B) B (inlAlgHom A R M) z.fst +
        ((inrHom R M).restrictScalars A).lTensor B z.snd := by
  conv_lhs => rw [← inl_fst_add_inr_snd_eq z]
  rw [map_add, baseChangeAlgEquiv_symm_inl, baseChangeAlgEquiv_symm_inr]

/-- `TrivSqZeroExt.baseChangeAlgEquiv` intertwines `id_B ⊗ fst` with `fst`. -/
@[simp, grind =]
theorem fstHom_comp_baseChangeAlgEquiv
    (hsmul : ∀ b₁ b₂ : B, ∀ r : R, ∀ m : M, (b₁ ⊗ₜ[A] r) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (r • m)) :
    (fstHom B (B ⊗[A] R) (B ⊗[A] M)).comp (baseChangeAlgEquiv A B R M hsmul).toAlgHom =
      Algebra.TensorProduct.lTensor B (fstHom A R M) := by ext z <;> rfl

/-- `TrivSqZeroExt.baseChangeAlgEquiv` intertwines `id_B ⊗ inl` with `inl`. -/
@[simp, grind =]
theorem baseChangeAlgEquiv_comp_lTensor_inlAlgHom
    (hsmul : ∀ b₁ b₂ : B, ∀ r : R, ∀ m : M, (b₁ ⊗ₜ[A] r) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (r • m)) :
    (baseChangeAlgEquiv A B R M hsmul).toAlgHom.comp
        (Algebra.TensorProduct.lTensor B (inlAlgHom A R M)) =
      inlAlgHom B (B ⊗[A] R) (B ⊗[A] M) := by
  refine AlgHom.ext fun u ↦ ?_
  change baseChangeAlgEquiv A B R M hsmul
      (Algebra.TensorProduct.lTensor (S := B) B (inlAlgHom A R M) u) = inl u
  rw [← baseChangeAlgEquiv_symm_inl hsmul u, AlgEquiv.apply_symm_apply]

end BaseChange

end TrivSqZeroExt

namespace DualNumber

open _root_.TrivSqZeroExt _root_.DualNumber

section BaseChange

variable (A B R : Type*) [CommSemiring A] [CommSemiring B] [CommSemiring R]
  [Algebra A B] [Algebra A R]

private theorem tmul_smul_tmul_self (b₁ b₂ : B) (r₁ r₂ : R) :
    (b₁ ⊗ₜ[A] r₁) • (b₂ ⊗ₜ[A] r₂) = (b₁ * b₂) ⊗ₜ[A] (r₁ • r₂) :=
  Algebra.TensorProduct.tmul_mul_tmul b₁ b₂ r₁ r₂

/-- Scalar extension of dual numbers along a commutative `A`-algebra `B`: the canonical
`B`-algebra isomorphism `B ⊗[A] DualNumber R ≃ₐ[B] DualNumber (B ⊗[A] R)`. -/
def baseChangeAlgEquiv :
    B ⊗[A] _root_.DualNumber R ≃ₐ[B] _root_.DualNumber (B ⊗[A] R) :=
  TrivSqZeroExt.baseChangeAlgEquiv A B R R (tmul_smul_tmul_self A B R)

variable {A B R}

/-- At the `B`-module level, `DualNumber.baseChangeAlgEquiv` is `TensorProduct.prodRight`. -/
theorem baseChangeAlgEquiv_def (z : B ⊗[A] _root_.DualNumber R) :
    baseChangeAlgEquiv A B R z = TensorProduct.prodRight A B B R R z := by rfl

/-- The first component of `DualNumber.baseChangeAlgEquiv` applies
`Algebra.TensorProduct.lTensor B (fstHom A R R)`. -/
@[simp, grind =]
theorem fst_baseChangeAlgEquiv (z : B ⊗[A] _root_.DualNumber R) :
    (baseChangeAlgEquiv A B R z).fst =
      Algebra.TensorProduct.lTensor (S := B) B (fstHom A R R) z :=
  TrivSqZeroExt.fst_baseChangeAlgEquiv (tmul_smul_tmul_self A B R) z

/-- The second component of `DualNumber.baseChangeAlgEquiv` applies `lTensor B` of `sndHom`. -/
@[simp, grind =]
theorem snd_baseChangeAlgEquiv (z : B ⊗[A] _root_.DualNumber R) :
    (baseChangeAlgEquiv A B R z).snd =
      ((sndHom R R).restrictScalars A).lTensor B z :=
  TrivSqZeroExt.snd_baseChangeAlgEquiv (tmul_smul_tmul_self A B R) z

/-- `DualNumber.baseChangeAlgEquiv` sends `b ⊗ₜ eps` to `inr (b ⊗ₜ 1)`. -/
@[simp, grind =]
theorem baseChangeAlgEquiv_tmul_eps (b : B) :
    baseChangeAlgEquiv A B R (b ⊗ₜ[A] (eps : _root_.DualNumber R)) = inr (b ⊗ₜ[A] (1 : R)) :=
  TrivSqZeroExt.baseChangeAlgEquiv_tmul_inr (tmul_smul_tmul_self A B R) b 1

/-- `DualNumber.baseChangeAlgEquiv` sends `1 ⊗ₜ eps` to `eps` in `DualNumber (B ⊗[A] R)`. -/
@[grind =]
theorem baseChangeAlgEquiv_one_tmul_eps :
    baseChangeAlgEquiv A B R ((1 : B) ⊗ₜ[A] (eps : _root_.DualNumber R)) =
      (eps : _root_.DualNumber (B ⊗[A] R)) := by
  rw [baseChangeAlgEquiv_tmul_eps]; rfl

/-- `DualNumber.baseChangeAlgEquiv` sends `b ⊗ₜ inl r` to `inl (b ⊗ₜ r)`. -/
@[simp, grind =]
theorem baseChangeAlgEquiv_tmul_inl (b : B) (r : R) :
    baseChangeAlgEquiv A B R (b ⊗ₜ[A] (inl r : _root_.DualNumber R)) = inl (b ⊗ₜ[A] r) :=
  TrivSqZeroExt.baseChangeAlgEquiv_tmul_inl (tmul_smul_tmul_self A B R) b r

/-- The inverse of `DualNumber.baseChangeAlgEquiv` sends `inl u` to
`Algebra.TensorProduct.lTensor B (inlAlgHom A R R) u`. -/
@[simp, grind =]
theorem baseChangeAlgEquiv_symm_inl (u : B ⊗[A] R) :
    (baseChangeAlgEquiv A B R).symm (inl u : _root_.DualNumber (B ⊗[A] R)) =
      Algebra.TensorProduct.lTensor (S := B) B (inlAlgHom A R R) u :=
  TrivSqZeroExt.baseChangeAlgEquiv_symm_inl (tmul_smul_tmul_self A B R) u

/-- The inverse of `DualNumber.baseChangeAlgEquiv` sends `eps` to `1 ⊗ₜ eps`. -/
@[simp, grind =]
theorem baseChangeAlgEquiv_symm_eps :
    (baseChangeAlgEquiv A B R).symm (eps : _root_.DualNumber (B ⊗[A] R)) =
      (1 : B) ⊗ₜ[A] (eps : _root_.DualNumber R) := by
  rw [AlgEquiv.symm_apply_eq, baseChangeAlgEquiv_one_tmul_eps]

/-- `DualNumber.baseChangeAlgEquiv` intertwines `id_B ⊗ fstHom` with `fstHom`. -/
@[simp, grind =]
theorem fstHom_comp_baseChangeAlgEquiv :
    (fstHom B (B ⊗[A] R) (B ⊗[A] R)).comp (baseChangeAlgEquiv A B R).toAlgHom =
      Algebra.TensorProduct.lTensor B (fstHom A R R) :=
  TrivSqZeroExt.fstHom_comp_baseChangeAlgEquiv (tmul_smul_tmul_self A B R)

/-- `DualNumber.baseChangeAlgEquiv` intertwines `id_B ⊗ inlAlgHom` with `inlAlgHom`. -/
@[simp, grind =]
theorem baseChangeAlgEquiv_comp_lTensor_inlAlgHom :
    (baseChangeAlgEquiv A B R).toAlgHom.comp
        (Algebra.TensorProduct.lTensor B (inlAlgHom A R R)) =
      inlAlgHom B (B ⊗[A] R) (B ⊗[A] R) :=
  TrivSqZeroExt.baseChangeAlgEquiv_comp_lTensor_inlAlgHom (tmul_smul_tmul_self A B R)

end BaseChange

section Map

variable {A R S : Type*} [CommSemiring A] [CommSemiring R] [CommSemiring S]
  [Algebra A R] [Algebra A S]

/-- `DualNumber.baseChangeAlgEquiv` is natural with respect to `AlgHom.dualNumberMap`. -/
theorem baseChangeAlgEquiv_comp_lTensor_dualNumberMap (B : Type*) [CommSemiring B] [Algebra A B]
    (f : R →ₐ[A] S) :
    (baseChangeAlgEquiv A B S).toAlgHom.comp (Algebra.TensorProduct.lTensor B f.dualNumberMap) =
      (Algebra.TensorProduct.lTensor B f).dualNumberMap.comp
        (baseChangeAlgEquiv A B R).toAlgHom := by
  refine AlgHom.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    change baseChangeAlgEquiv A B S (b ⊗ₜ[A] f.dualNumberMap x) =
      (Algebra.TensorProduct.lTensor B f).dualNumberMap (baseChangeAlgEquiv A B R (b ⊗ₜ[A] x))
    ext <;> simp
  | add _ _ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]

end Map

end DualNumber

namespace RingTheory.Kaehler.WeilRestriction

open TauCeti.Algebra (WeilRestriction)
open TauCeti.Algebra.WeilRestriction

section TangentLifts

variable (A B C : Type*) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Module.Finite A B] [Module.Projective A B]

/-- Dual-number tangent bundle points of the Weil restriction: `A`-algebra homomorphisms
`WeilRestriction A B C →ₐ[A] DualNumber T` correspond bijectively to `B`-algebra homomorphisms
`C →ₐ[B] DualNumber (B ⊗[A] T)` via `WeilRestriction.homEquiv` composed with
`DualNumber.baseChangeAlgEquiv`. -/
def dualNumberHomEquiv (T : Type*) [CommRing T] [Algebra A T] :
    (WeilRestriction A B C →ₐ[A] _root_.DualNumber T) ≃
      (C →ₐ[B] _root_.DualNumber (B ⊗[A] T)) :=
  (homEquiv A B C (_root_.DualNumber T)).trans
    (AlgEquiv.arrowCongr AlgEquiv.refl (DualNumber.baseChangeAlgEquiv A B T))

/-- Definitional characterization of `dualNumberHomEquiv` as `WeilRestriction.homEquiv` composed
with postcomposition by `PaperLib.DualNumber.baseChangeAlgEquiv`. -/
theorem dualNumberHomEquiv_def (T : Type*) [CommRing T] [Algebra A T] :
    dualNumberHomEquiv A B C T =
      (homEquiv A B C (_root_.DualNumber T)).trans
        (AlgEquiv.arrowCongr AlgEquiv.refl (DualNumber.baseChangeAlgEquiv A B T)) := by rfl

variable {A B C}

/-- Applying `dualNumberHomEquiv` evaluates `PaperLib.DualNumber.baseChangeAlgEquiv` on
`WeilRestriction.homEquiv`. -/
@[simp, grind =]
theorem dualNumberHomEquiv_apply {T : Type*} [CommRing T] [Algebra A T]
    (g : WeilRestriction A B C →ₐ[A] _root_.DualNumber T) (c : C) :
    dualNumberHomEquiv A B C T g c =
      DualNumber.baseChangeAlgEquiv A B T (homEquiv A B C (_root_.DualNumber T) g c) := by rfl

/-- The inverse of `dualNumberHomEquiv` precomposes with
`(PaperLib.DualNumber.baseChangeAlgEquiv A B T).symm` before applying `(homEquiv A B C _).symm`. -/
@[simp, grind =]
theorem dualNumberHomEquiv_symm_apply {T : Type*} [CommRing T] [Algebra A T]
    (h : C →ₐ[B] _root_.DualNumber (B ⊗[A] T)) :
    (dualNumberHomEquiv A B C T).symm h =
      (homEquiv A B C (_root_.DualNumber T)).symm
        ((DualNumber.baseChangeAlgEquiv A B T).symm.toAlgHom.comp h) := by rfl

/-- Naturality of `dualNumberHomEquiv` in the test `A`-algebra `T` along
`AlgHom.dualNumberMap`. -/
theorem dualNumberHomEquiv_comp_dualNumberMap {T T' : Type*} [CommRing T] [Algebra A T]
    [CommRing T'] [Algebra A T'] (g : WeilRestriction A B C →ₐ[A] _root_.DualNumber T)
    (f : T →ₐ[A] T') :
    dualNumberHomEquiv A B C T' (f.dualNumberMap.comp g) =
      (Algebra.TensorProduct.lTensor B f).dualNumberMap.comp
        (dualNumberHomEquiv A B C T g) := by
  change (DualNumber.baseChangeAlgEquiv A B T').toAlgHom.comp
      (homEquiv A B C (_root_.DualNumber T') (f.dualNumberMap.comp g)) =
    (Algebra.TensorProduct.lTensor B f).dualNumberMap.comp
      ((DualNumber.baseChangeAlgEquiv A B T).toAlgHom.comp
        (homEquiv A B C (_root_.DualNumber T) g))
  rw [homEquiv_comp, ← AlgHom.comp_assoc, DualNumber.baseChangeAlgEquiv_comp_lTensor_dualNumberMap,
    AlgHom.comp_assoc]

/-- Naturality of `dualNumberHomEquiv` in the source `B`-algebra `C` along
`WeilRestriction.map`. -/
theorem dualNumberHomEquiv_comp_map {D : Type*} [CommRing D] [Algebra B D]
    {T : Type*} [CommRing T] [Algebra A T]
    (φ : C →ₐ[B] D) (g : WeilRestriction A B D →ₐ[A] _root_.DualNumber T) :
    dualNumberHomEquiv A B C T (g.comp (map A B φ)) =
      (dualNumberHomEquiv A B D T g).comp φ := by
  change (DualNumber.baseChangeAlgEquiv A B T).toAlgHom.comp
      (homEquiv A B C (_root_.DualNumber T) (g.comp (map A B φ))) =
    ((DualNumber.baseChangeAlgEquiv A B T).toAlgHom.comp
      (homEquiv A B D (_root_.DualNumber T) g)).comp φ
  rw [homEquiv_comp_map, AlgHom.comp_assoc]

/-- Compatibility of `dualNumberHomEquiv` with the base-point projections
`TrivSqZeroExt.fstHom`. -/
@[simp, grind =]
theorem fstHom_comp_dualNumberHomEquiv {T : Type*} [CommRing T] [Algebra A T]
    (g : WeilRestriction A B C →ₐ[A] _root_.DualNumber T) :
    (_root_.TrivSqZeroExt.fstHom B (B ⊗[A] T) (B ⊗[A] T)).comp (dualNumberHomEquiv A B C T g) =
      homEquiv A B C T ((_root_.TrivSqZeroExt.fstHom A T T).comp g) := by
  change (_root_.TrivSqZeroExt.fstHom B (B ⊗[A] T) (B ⊗[A] T)).comp
      ((DualNumber.baseChangeAlgEquiv A B T).toAlgHom.comp
        (homEquiv A B C (_root_.DualNumber T) g)) = _
  rw [← AlgHom.comp_assoc, DualNumber.fstHom_comp_baseChangeAlgEquiv, homEquiv_comp]

section FiberLift

variable (A B C) (T M : Type*) [CommRing T] [Algebra A T]
  [AddCommGroup M] [Module A M] [Module T M] [Module Tᵐᵒᵖ M] [IsCentralScalar T M]
  [IsScalarTower A T M] [Module (B ⊗[A] T) (B ⊗[A] M)] [Module (B ⊗[A] T)ᵐᵒᵖ (B ⊗[A] M)]
  [IsCentralScalar (B ⊗[A] T) (B ⊗[A] M)] [IsScalarTower B (B ⊗[A] T) (B ⊗[A] M)]

/-- Fiberwise square-zero lift correspondence for Weil restrictions: `A`-algebra lifts
`WeilRestriction A B C →ₐ[A] TrivSqZeroExt T M` of `g : WeilRestriction A B C →ₐ[A] T` correspond
bijectively to `B`-algebra lifts `C →ₐ[B] TrivSqZeroExt (B ⊗[A] T) (B ⊗[A] M)` of
`homEquiv A B C T g`. -/
def trivSqZeroExtLiftEquiv
    (g : WeilRestriction A B C →ₐ[A] T)
    (hsmul : ∀ (b₁ b₂ : B) (t : T) (m : M),
      (b₁ ⊗ₜ[A] t) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (t • m) := by simp) :
    {g' : WeilRestriction A B C →ₐ[A] _root_.TrivSqZeroExt T M //
        (_root_.TrivSqZeroExt.fstHom A T M).comp g' = g} ≃
      {h' : C →ₐ[B] _root_.TrivSqZeroExt (B ⊗[A] T) (B ⊗[A] M) //
        (_root_.TrivSqZeroExt.fstHom B (B ⊗[A] T) (B ⊗[A] M)).comp h' = homEquiv A B C T g} :=
  Equiv.subtypeEquiv
    ((homEquiv A B C (_root_.TrivSqZeroExt T M)).trans
      (AlgEquiv.arrowCongr AlgEquiv.refl (TrivSqZeroExt.baseChangeAlgEquiv A B T M hsmul)))
    fun g' ↦ by
      have hcomp :
          (_root_.TrivSqZeroExt.fstHom B (B ⊗[A] T) (B ⊗[A] M)).comp
              ((AlgEquiv.arrowCongr AlgEquiv.refl
                (TrivSqZeroExt.baseChangeAlgEquiv A B T M hsmul))
                (homEquiv A B C (_root_.TrivSqZeroExt T M) g')) =
            homEquiv A B C T ((_root_.TrivSqZeroExt.fstHom A T M).comp g') := by
        change (_root_.TrivSqZeroExt.fstHom B (B ⊗[A] T) (B ⊗[A] M)).comp
            ((TrivSqZeroExt.baseChangeAlgEquiv A B T M hsmul).toAlgHom.comp
              (homEquiv A B C (_root_.TrivSqZeroExt T M) g')) = _
        rw [← AlgHom.comp_assoc, TrivSqZeroExt.fstHom_comp_baseChangeAlgEquiv, homEquiv_comp]
      dsimp only [Equiv.trans_apply]
      rw [hcomp, (homEquiv A B C T).apply_eq_iff_eq]

variable {A B C T M}

/-- Underlying `B`-algebra homomorphism of `trivSqZeroExtLiftEquiv` as
`PaperLib.TrivSqZeroExt.baseChangeAlgEquiv` composed with `WeilRestriction.homEquiv`. -/
theorem trivSqZeroExtLiftEquiv_def
    (g : WeilRestriction A B C →ₐ[A] T)
    (hsmul : ∀ b₁ b₂ : B, ∀ t : T, ∀ m : M, (b₁ ⊗ₜ[A] t) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (t • m))
    (g' : {g' : WeilRestriction A B C →ₐ[A] _root_.TrivSqZeroExt T M //
      (_root_.TrivSqZeroExt.fstHom A T M).comp g' = g}) :
    (trivSqZeroExtLiftEquiv A B C T M g hsmul g').1 =
      (TrivSqZeroExt.baseChangeAlgEquiv A B T M hsmul).toAlgHom.comp
        (homEquiv A B C (_root_.TrivSqZeroExt T M) g'.1) := by rfl

/-- Pointwise evaluation of the underlying `B`-algebra lift produced by
`trivSqZeroExtLiftEquiv`. -/
@[simp, grind =]
theorem coe_trivSqZeroExtLiftEquiv_apply
    (g : WeilRestriction A B C →ₐ[A] T)
    (hsmul : ∀ b₁ b₂ : B, ∀ t : T, ∀ m : M, (b₁ ⊗ₜ[A] t) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (t • m))
    (g' : {g' : WeilRestriction A B C →ₐ[A] _root_.TrivSqZeroExt T M //
      (_root_.TrivSqZeroExt.fstHom A T M).comp g' = g}) (c : C) :
    (trivSqZeroExtLiftEquiv A B C T M g hsmul g').1 c =
      TrivSqZeroExt.baseChangeAlgEquiv A B T M hsmul
        (homEquiv A B C (_root_.TrivSqZeroExt T M) g'.1 c) := by rfl

/-- Underlying `A`-algebra lift produced by the inverse of `trivSqZeroExtLiftEquiv`. -/
@[simp, grind =]
theorem coe_trivSqZeroExtLiftEquiv_symm_apply
    (g : WeilRestriction A B C →ₐ[A] T)
    (hsmul : ∀ b₁ b₂ : B, ∀ t : T, ∀ m : M, (b₁ ⊗ₜ[A] t) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (t • m))
    (h' : {h' : C →ₐ[B] _root_.TrivSqZeroExt (B ⊗[A] T) (B ⊗[A] M) //
      (_root_.TrivSqZeroExt.fstHom B (B ⊗[A] T) (B ⊗[A] M)).comp h' = homEquiv A B C T g}) :
    ((trivSqZeroExtLiftEquiv A B C T M g hsmul).symm h').1 =
      (homEquiv A B C (_root_.TrivSqZeroExt T M)).symm
        ((TrivSqZeroExt.baseChangeAlgEquiv A B T M hsmul).symm.toAlgHom.comp h'.1) := by rfl

/-- Evaluating the second component of a square-zero lift `g'` on a universal coefficient
`universalCoefficient φ c` contracts the second component of the classified lift against `φ`. -/
theorem snd_trivSqZeroExtLiftEquiv_universalCoefficient
    (g : WeilRestriction A B C →ₐ[A] T)
    (hsmul : ∀ b₁ b₂ : B, ∀ t : T, ∀ m : M, (b₁ ⊗ₜ[A] t) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (t • m))
    (g' : {g' : WeilRestriction A B C →ₐ[A] _root_.TrivSqZeroExt T M //
      (_root_.TrivSqZeroExt.fstHom A T M).comp g' = g})
    (φ : Module.Dual A B) (c : C) :
    (g'.1 (universalCoefficient φ c)).snd =
      LinearMap.tensorComponent φ
        (TensorProduct.comm A B M ((trivSqZeroExtLiftEquiv A B C T M g hsmul g').1 c).snd) := by
  rw [map_universalCoefficient]
  simp only [coe_trivSqZeroExtLiftEquiv_apply, TrivSqZeroExt.snd_baseChangeAlgEquiv]
  induction homEquiv A B C (_root_.TrivSqZeroExt T M) g'.1 c using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hx hy => simp only [map_add, _root_.TrivSqZeroExt.snd_add, hx, hy]

/-- Evaluating the second component of the inverse square-zero lift
`(trivSqZeroExtLiftEquiv A B C T M g hsmul).symm h'` on `universalCoefficient φ c` contracts the
second component of `h'.1 c` against `φ`. -/
@[simp↓, grind =]
theorem snd_trivSqZeroExtLiftEquiv_symm_universalCoefficient
    (g : WeilRestriction A B C →ₐ[A] T)
    (hsmul : ∀ b₁ b₂ : B, ∀ t : T, ∀ m : M, (b₁ ⊗ₜ[A] t) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (t • m))
    (h' : {h' : C →ₐ[B] _root_.TrivSqZeroExt (B ⊗[A] T) (B ⊗[A] M) //
      (_root_.TrivSqZeroExt.fstHom B (B ⊗[A] T) (B ⊗[A] M)).comp h' = homEquiv A B C T g})
    (φ : Module.Dual A B) (c : C) :
    (((trivSqZeroExtLiftEquiv A B C T M g hsmul).symm h').1 (universalCoefficient φ c)).snd =
      LinearMap.tensorComponent φ (TensorProduct.comm A B M (h'.1 c).snd) := by
  have h := snd_trivSqZeroExtLiftEquiv_universalCoefficient g hsmul
    ((trivSqZeroExtLiftEquiv A B C T M g hsmul).symm h') φ c
  rwa [Equiv.apply_symm_apply] at h

end FiberLift

end TangentLifts

section DerivationsAndKaehler

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Module.Finite A B] [Module.Projective A B]

/-- Two `A`-derivations out of `WeilRestriction A B C` are equal if they agree on all universal
linear coefficients `universalCoefficient φ c`. -/
@[ext]
theorem derivation_ext {M : Type*} [AddCommMonoid M] [Module A M]
    [Module (WeilRestriction A B C) M] {D₁ D₂ : Derivation A (WeilRestriction A B C) M}
    (h : ∀ (φ : Module.Dual A B) (c : C),
      D₁ (universalCoefficient φ c) = D₂ (universalCoefficient φ c)) :
    D₁ = D₂ := by
  refine Derivation.ext fun w ↦ ?_
  have hw : w ∈ Algebra.adjoin A
      (Set.range fun p : Module.Dual A B × C ↦ universalCoefficient p.1 p.2) := by
    rw [adjoin_range_universalCoefficient]; trivial
  exact Derivation.eqOn_adjoin (by rintro _ ⟨⟨φ, c⟩, rfl⟩; exact h φ c) hw

section PointTower

attribute [local instance] RingHomInvPair.of_ringEquiv

private abbrev symOpMod (R L : Type*) [CommSemiring R] [AddCommMonoid L] [Module R L] :
    Module Rᵐᵒᵖ L :=
  Module.compHom L ((RingHom.id R).fromOpposite mul_comm)

attribute [local instance low] symOpMod

private local instance instIsCentralScalarSymOpMod
    {R L : Type*} [CommSemiring R] [AddCommMonoid L] [Module R L] :
    IsCentralScalar R L :=
  ⟨fun _ _ ↦ rfl⟩

variable (A B C) (T M S N : Type*) [CommRing T] [Algebra A T]
  [Algebra (WeilRestriction A B C) T] [IsScalarTower A (WeilRestriction A B C) T]
  [AddCommGroup M] [Module A M] [Module (WeilRestriction A B C) M] [Module T M]
  [IsScalarTower A T M] [IsScalarTower (WeilRestriction A B C) T M]
  [Module (B ⊗[A] T) (B ⊗[A] M)] [IsScalarTower B (B ⊗[A] T) (B ⊗[A] M)]
  [CommRing S] [Algebra B S] [Algebra C S] [IsScalarTower B C S]
  [AddCommGroup N] [Module B N] [Module C N] [Module S N]
  [IsScalarTower B S N] [IsScalarTower C S N]

private def tszeSemilinearAlgEquiv
    (e_S : S ≃ₐ[B] B ⊗[A] T) (e_N : N ≃ₛₗ[(e_S.toRingEquiv : S →+* B ⊗[A] T)] B ⊗[A] M) :
    _root_.TrivSqZeroExt S N ≃ₐ[B] _root_.TrivSqZeroExt (B ⊗[A] T) (B ⊗[A] M) where
  toFun z := (e_S z.fst, e_N z.snd)
  invFun w := (e_S.symm w.fst, e_N.symm w.snd)
  left_inv z := _root_.TrivSqZeroExt.ext (e_S.symm_apply_apply z.fst) (e_N.symm_apply_apply z.snd)
  right_inv w :=
    _root_.TrivSqZeroExt.ext (e_S.apply_symm_apply w.fst) (e_N.apply_symm_apply w.snd)
  map_mul' z₁ z₂ := by
    refine _root_.TrivSqZeroExt.ext (map_mul e_S z₁.fst z₂.fst) ?_
    change e_N (z₁.fst • z₂.snd + MulOpposite.op z₂.fst • z₁.snd) =
      (e_S z₁.fst) • (e_N z₂.snd) + MulOpposite.op (e_S z₂.fst) • (e_N z₁.snd)
    rw [map_add, op_smul_eq_smul, op_smul_eq_smul, e_N.map_smulₛₗ, e_N.map_smulₛₗ]; rfl
  map_add' z₁ z₂ :=
    _root_.TrivSqZeroExt.ext (map_add e_S z₁.fst z₂.fst) (map_add e_N z₁.snd z₂.snd)
  commutes' b := _root_.TrivSqZeroExt.ext (e_S.commutes b) (map_zero e_N)

private def derivationTowerEquivAux
    (e_S : S ≃ₐ[B] B ⊗[A] T)
    (heS : e_S.toAlgHom.comp (IsScalarTower.toAlgHom B C S) =
      homEquiv A B C T (IsScalarTower.toAlgHom A (WeilRestriction A B C) T))
    (e_N : N ≃ₛₗ[(e_S.toRingEquiv : S →+* B ⊗[A] T)] B ⊗[A] M)
    (hsmul : ∀ b₁ b₂ : B, ∀ t : T, ∀ m : M, (b₁ ⊗ₜ[A] t) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (t • m)) :
    Derivation A (WeilRestriction A B C) M ≃ Derivation B C N := by
  let eCongr := tszeSemilinearAlgEquiv A B T M S N e_S e_N
  let eSub :
      {h'' : C →ₐ[B] _root_.TrivSqZeroExt (B ⊗[A] T) (B ⊗[A] M) //
          (_root_.TrivSqZeroExt.fstHom B (B ⊗[A] T) (B ⊗[A] M)).comp h'' =
            homEquiv A B C T (IsScalarTower.toAlgHom A (WeilRestriction A B C) T)} ≃
        {h' : C →ₐ[B] _root_.TrivSqZeroExt S N //
          (_root_.TrivSqZeroExt.fstHom B S N).comp h' = IsScalarTower.toAlgHom B C S} :=
    Equiv.subtypeEquiv (AlgEquiv.arrowCongr AlgEquiv.refl eCongr.symm) fun h'' ↦ by
      rw [← heS]
      refine ⟨fun hh ↦ AlgHom.ext fun c ↦ ?_, fun hh ↦ AlgHom.ext fun c ↦ ?_⟩
      · exact e_S.symm_apply_eq.mpr (DFunLike.congr_fun hh c)
      · exact e_S.symm_apply_eq.mp (DFunLike.congr_fun hh c)
  exact (TauCeti.derivationToTrivSqZeroExtEquivLift A (WeilRestriction A B C) T).trans <|
    (trivSqZeroExtLiftEquiv A B C T M
      (IsScalarTower.toAlgHom A (WeilRestriction A B C) T) hsmul).trans <|
      eSub.trans (TauCeti.derivationToTrivSqZeroExtEquivLift B C S).symm

private theorem derivationTowerEquivAux_universalCoefficient
    (e_S : S ≃ₐ[B] B ⊗[A] T)
    (heS : e_S.toAlgHom.comp (IsScalarTower.toAlgHom B C S) =
      homEquiv A B C T (IsScalarTower.toAlgHom A (WeilRestriction A B C) T))
    (e_N : N ≃ₛₗ[(e_S.toRingEquiv : S →+* B ⊗[A] T)] B ⊗[A] M)
    (hsmul : ∀ b₁ b₂ : B, ∀ t : T, ∀ m : M, (b₁ ⊗ₜ[A] t) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (t • m))
    (D : Derivation A (WeilRestriction A B C) M) (φ : Module.Dual A B) (c : C) :
    D (universalCoefficient φ c) =
      LinearMap.tensorComponent φ
        (TensorProduct.comm A B M
          (e_N (derivationTowerEquivAux A B C T M S N e_S heS e_N hsmul D c))) := by
  let g' := TauCeti.derivationToTrivSqZeroExtEquivLift A (WeilRestriction A B C) T D
  have hg' : D (universalCoefficient φ c) = (g'.1 (universalCoefficient φ c)).snd := by simp [g']
  rw [hg', snd_trivSqZeroExtLiftEquiv_universalCoefficient
    (IsScalarTower.toAlgHom A (WeilRestriction A B C) T) hsmul g' φ c]
  congr 2
  have hd : derivationTowerEquivAux A B C T M S N e_S heS e_N hsmul D c =
      e_N.symm (((trivSqZeroExtLiftEquiv A B C T M
        (IsScalarTower.toAlgHom A (WeilRestriction A B C) T) hsmul g').1 c).snd) := by
    dsimp [derivationTowerEquivAux, tszeSemilinearAlgEquiv, g']
    rw [TauCeti.derivationToTrivSqZeroExtEquivLift_symm_apply]; rfl
  rw [hd, e_N.apply_symm_apply]

variable [Module T N] [SMulCommClass B T N] [SMulCommClass T C N]

/-- Relative derivations of `WeilRestriction A B C` along a compatible point tower: given a
`T`-point `WeilRestriction A B C → T`, a `B`-algebra isomorphism `e_S : S ≃ₐ[B] B ⊗[A] T`
identifying the classified `B`-algebra point `C → S`, and an `e_S`-semilinear module isomorphism
`e_N : N ≃ₛₗ[e_S] B ⊗[A] M`, there is a canonical `T`-linear isomorphism
`Derivation A (WeilRestriction A B C) M ≃ₗ[T] Derivation B C N`. -/
def derivationTowerLinearEquiv
    (e_S : S ≃ₐ[B] B ⊗[A] T)
    (heS : e_S.toAlgHom.comp (IsScalarTower.toAlgHom B C S) =
      homEquiv A B C T (IsScalarTower.toAlgHom A (WeilRestriction A B C) T))
    (e_N : N ≃ₛₗ[(e_S.toRingEquiv : S →+* B ⊗[A] T)] B ⊗[A] M)
    (htN : ∀ (t : T) (n : N), t • n = e_S.symm (1 ⊗ₜ[A] t) • n := by simp)
    (hsmul : ∀ (b₁ b₂ : B) (t : T) (m : M),
      (b₁ ⊗ₜ[A] t) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (t • m) := by simp) :
    Derivation A (WeilRestriction A B C) M ≃ₗ[T] Derivation B C N :=
  LinearEquiv.symm
    { toEquiv := (derivationTowerEquivAux A B C T M S N e_S heS e_N hsmul).symm
      map_add' := fun D₁ D₂ ↦ by
        let f := (derivationTowerEquivAux A B C T M S N e_S heS e_N hsmul).symm
        change f (D₁ + D₂) = f D₁ + f D₂
        refine derivation_ext fun φ c ↦ ?_
        have h12 := derivationTowerEquivAux_universalCoefficient A B C T M S N e_S heS e_N hsmul
          (f (D₁ + D₂)) φ c
        have h1 := derivationTowerEquivAux_universalCoefficient A B C T M S N e_S heS e_N hsmul
          (f D₁) φ c
        have h2 := derivationTowerEquivAux_universalCoefficient A B C T M S N e_S heS e_N hsmul
          (f D₂) φ c
        rw [Equiv.apply_symm_apply] at h12 h1 h2
        simp only [h12, h1, h2, add_apply, map_add]
      map_smul' := fun t D' ↦ by
        let f := (derivationTowerEquivAux A B C T M S N e_S heS e_N hsmul).symm
        change f (t • D') = t • f D'
        refine derivation_ext fun φ c ↦ ?_
        have htD := derivationTowerEquivAux_universalCoefficient A B C T M S N e_S heS e_N hsmul
          (f (t • D')) φ c
        have hD := derivationTowerEquivAux_universalCoefficient A B C T M S N e_S heS e_N hsmul
          (f D') φ c
        rw [Equiv.apply_symm_apply] at htD hD
        simp only [htD, hD, smul_apply]
        rw [htN, e_N.map_smulₛₗ]
        change LinearMap.tensorComponent φ
            (TensorProduct.comm A B M (e_S (e_S.symm (1 ⊗ₜ[A] t)) • e_N (D' c))) =
          t • LinearMap.tensorComponent φ (TensorProduct.comm A B M (e_N (D' c)))
        rw [e_S.apply_symm_apply]
        induction e_N (D' c) using TensorProduct.inductionOn with
        | tmul b m =>
          rw [hsmul, one_mul]
          simp [smul_comm (φ b) t m]
        | add _ _ hu hv =>
          rw [smul_add, map_add, map_add, map_add, map_add, smul_add, hu, hv] }

variable {A B C T M S N}

/-- Universal-coefficient evaluation formula for the inverse of `derivationTowerLinearEquiv`. -/
@[simp, grind =]
theorem derivationTowerLinearEquiv_symm_universalCoefficient
    (e_S : S ≃ₐ[B] B ⊗[A] T)
    (heS : e_S.toAlgHom.comp (IsScalarTower.toAlgHom B C S) =
      homEquiv A B C T (IsScalarTower.toAlgHom A (WeilRestriction A B C) T))
    (e_N : N ≃ₛₗ[(e_S.toRingEquiv : S →+* B ⊗[A] T)] B ⊗[A] M)
    (htN : ∀ (t : T) (n : N), t • n = e_S.symm (1 ⊗ₜ[A] t) • n)
    (hsmul : ∀ b₁ b₂ : B, ∀ t : T, ∀ m : M, (b₁ ⊗ₜ[A] t) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (t • m))
    (D' : Derivation B C N) (φ : Module.Dual A B) (c : C) :
    (derivationTowerLinearEquiv A B C T M S N e_S heS e_N htN hsmul).symm D'
        (universalCoefficient φ c) =
      LinearMap.tensorComponent φ (TensorProduct.comm A B M (e_N (D' c))) := by
  have h := derivationTowerEquivAux_universalCoefficient A B C T M S N e_S heS e_N hsmul
    ((derivationTowerEquivAux A B C T M S N e_S heS e_N hsmul).symm D') φ c
  rwa [Equiv.apply_symm_apply] at h

/-- Evaluating an `A`-derivation `D : Derivation A (WeilRestriction A B C) M` on
`universalCoefficient φ c` contracts `e_N` of `derivationTowerLinearEquiv` at `c` against `φ`. -/
theorem derivationTowerLinearEquiv_universalCoefficient
    (e_S : S ≃ₐ[B] B ⊗[A] T)
    (heS : e_S.toAlgHom.comp (IsScalarTower.toAlgHom B C S) =
      homEquiv A B C T (IsScalarTower.toAlgHom A (WeilRestriction A B C) T))
    (e_N : N ≃ₛₗ[(e_S.toRingEquiv : S →+* B ⊗[A] T)] B ⊗[A] M)
    (htN : ∀ (t : T) (n : N), t • n = e_S.symm (1 ⊗ₜ[A] t) • n)
    (hsmul : ∀ b₁ b₂ : B, ∀ t : T, ∀ m : M, (b₁ ⊗ₜ[A] t) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (t • m))
    (D : Derivation A (WeilRestriction A B C) M) (φ : Module.Dual A B) (c : C) :
    D (universalCoefficient φ c) =
      LinearMap.tensorComponent φ
        (TensorProduct.comm A B M
          (e_N (derivationTowerLinearEquiv A B C T M S N e_S heS e_N htN hsmul D c))) :=
  derivationTowerEquivAux_universalCoefficient A B C T M S N e_S heS e_N hsmul D φ c

end PointTower

section ModelDerivations

variable (A B C) (T M : Type*) [CommRing T] [Algebra A T]
  [Algebra (WeilRestriction A B C) T] [IsScalarTower A (WeilRestriction A B C) T]
  [AddCommGroup M] [Module A M] [Module (WeilRestriction A B C) M] [Module T M]
  [IsScalarTower A T M] [IsScalarTower (WeilRestriction A B C) T M]
  [Module (B ⊗[A] T) (B ⊗[A] M)] [IsScalarTower B (B ⊗[A] T) (B ⊗[A] M)]
  [Algebra C (B ⊗[A] T)] [IsScalarTower B C (B ⊗[A] T)]
  [Module C (B ⊗[A] M)] [IsScalarTower C (B ⊗[A] T) (B ⊗[A] M)]
  [Module T (B ⊗[A] M)] [SMulCommClass B T (B ⊗[A] M)] [SMulCommClass T C (B ⊗[A] M)]

/-- Model-case `T`-linear equivalence of relative derivations
`Derivation A (WeilRestriction A B C) M ≃ₗ[T] Derivation B C (B ⊗[A] M)` when `S = B ⊗[A] T` and
`N = B ⊗[A] M`. -/
def derivationLinearEquiv
    (hpt : IsScalarTower.toAlgHom B C (B ⊗[A] T) =
      homEquiv A B C T (IsScalarTower.toAlgHom A (WeilRestriction A B C) T))
    (htM : ∀ (t : T) (x : B ⊗[A] M), t • x = ((1 : B) ⊗ₜ[A] t) • x := by simp)
    (hsmul : ∀ (b₁ b₂ : B) (t : T) (m : M),
      (b₁ ⊗ₜ[A] t) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (t • m) := by simp) :
    Derivation A (WeilRestriction A B C) M ≃ₗ[T] Derivation B C (B ⊗[A] M) :=
  derivationTowerLinearEquiv A B C T M (B ⊗[A] T) (B ⊗[A] M) AlgEquiv.refl
    (by simpa using hpt) (LinearEquiv.refl (B ⊗[A] T) (B ⊗[A] M)) htM hsmul

variable {A B C T M}

/-- Definitional characterization of `derivationLinearEquiv` as the identity-tower specialization of
`derivationTowerLinearEquiv`. -/
theorem derivationLinearEquiv_def
    (hpt : IsScalarTower.toAlgHom B C (B ⊗[A] T) =
      homEquiv A B C T (IsScalarTower.toAlgHom A (WeilRestriction A B C) T))
    (htM : ∀ (t : T) (x : B ⊗[A] M), t • x = ((1 : B) ⊗ₜ[A] t) • x)
    (hsmul : ∀ b₁ b₂ : B, ∀ t : T, ∀ m : M, (b₁ ⊗ₜ[A] t) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (t • m)) :
    derivationLinearEquiv A B C T M hpt htM hsmul =
      derivationTowerLinearEquiv A B C T M (B ⊗[A] T) (B ⊗[A] M) AlgEquiv.refl
        (by simpa using hpt) (LinearEquiv.refl (B ⊗[A] T) (B ⊗[A] M)) htM hsmul := by rfl

/-- Universal-coefficient evaluation formula for the inverse of `derivationLinearEquiv`. -/
@[simp, grind =]
theorem derivationLinearEquiv_symm_universalCoefficient
    (hpt : IsScalarTower.toAlgHom B C (B ⊗[A] T) =
      homEquiv A B C T (IsScalarTower.toAlgHom A (WeilRestriction A B C) T))
    (htM : ∀ (t : T) (x : B ⊗[A] M), t • x = ((1 : B) ⊗ₜ[A] t) • x)
    (hsmul : ∀ b₁ b₂ : B, ∀ t : T, ∀ m : M, (b₁ ⊗ₜ[A] t) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (t • m))
    (D' : Derivation B C (B ⊗[A] M)) (φ : Module.Dual A B) (c : C) :
    (derivationLinearEquiv A B C T M hpt htM hsmul).symm D' (universalCoefficient φ c) =
      LinearMap.tensorComponent φ (TensorProduct.comm A B M (D' c)) :=
  derivationTowerLinearEquiv_symm_universalCoefficient AlgEquiv.refl (by simpa using hpt)
    (LinearEquiv.refl (B ⊗[A] T) (B ⊗[A] M)) htM hsmul D' φ c

/-- Evaluating an `A`-derivation `D : Derivation A (WeilRestriction A B C) M` on
`universalCoefficient φ c` contracts `derivationLinearEquiv` at `c` against `φ`. -/
theorem derivationLinearEquiv_universalCoefficient
    (hpt : IsScalarTower.toAlgHom B C (B ⊗[A] T) =
      homEquiv A B C T (IsScalarTower.toAlgHom A (WeilRestriction A B C) T))
    (htM : ∀ (t : T) (x : B ⊗[A] M), t • x = ((1 : B) ⊗ₜ[A] t) • x)
    (hsmul : ∀ b₁ b₂ : B, ∀ t : T, ∀ m : M, (b₁ ⊗ₜ[A] t) • (b₂ ⊗ₜ[A] m) = (b₁ * b₂) ⊗ₜ[A] (t • m))
    (D : Derivation A (WeilRestriction A B C) M) (φ : Module.Dual A B) (c : C) :
    D (universalCoefficient φ c) =
      LinearMap.tensorComponent φ
        (TensorProduct.comm A B M (derivationLinearEquiv A B C T M hpt htM hsmul D c)) :=
  derivationTowerLinearEquiv_universalCoefficient AlgEquiv.refl (by simpa using hpt)
    (LinearEquiv.refl (B ⊗[A] T) (B ⊗[A] M)) htM hsmul D φ c

end ModelDerivations

section ZariskiTangent

variable (A B C) [Algebra (WeilRestriction A B C) A] [IsScalarTower A (WeilRestriction A B C) A]
  [Algebra C B] [IsScalarTower B C B]

private theorem rid_symm_comp_eq_of_rid_comp_eq
    (hpt : (Algebra.TensorProduct.rid A B B).toAlgHom.comp
        (homEquiv A B C A (IsScalarTower.toAlgHom A (WeilRestriction A B C) A)) =
      IsScalarTower.toAlgHom B C B) :
    (Algebra.TensorProduct.rid A B B).symm.toAlgHom.comp (IsScalarTower.toAlgHom B C B) =
      homEquiv A B C A (IsScalarTower.toAlgHom A (WeilRestriction A B C) A) := by
  refine AlgHom.ext fun c ↦ ?_
  change (Algebra.TensorProduct.rid A B B).symm (IsScalarTower.toAlgHom B C B c) = _
  rw [← hpt]
  exact (Algebra.TensorProduct.rid A B B).symm_apply_apply _

/-- Canonical `A`-linear isomorphism of Zariski tangent spaces at compatible `A`-valued and
`B`-valued rational points (`[Algebra (WeilRestriction A B C) A]` and `[Algebra C B]`):
`Derivation A (WeilRestriction A B C) A ≃ₗ[A] Derivation B C B`. -/
def zariskiTangentLinearEquiv
    (hpt : (Algebra.TensorProduct.rid A B B).toAlgHom.comp
        (homEquiv A B C A (IsScalarTower.toAlgHom A (WeilRestriction A B C) A)) =
      IsScalarTower.toAlgHom B C B) :
    Derivation A (WeilRestriction A B C) A ≃ₗ[A] Derivation B C B :=
  derivationTowerLinearEquiv A B C A A B B (Algebra.TensorProduct.rid A B B).symm
    (rid_symm_comp_eq_of_rid_comp_eq A B C hpt)
    (Algebra.TensorProduct.rid A B B).symm.toRingEquiv.toSemilinearEquiv
    (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)

variable {A B C}

/-- Definitional characterization of `zariskiTangentLinearEquiv` as the right-unitor specialization
of `derivationTowerLinearEquiv`. -/
theorem zariskiTangentLinearEquiv_def
    (hpt : (Algebra.TensorProduct.rid A B B).toAlgHom.comp
        (homEquiv A B C A (IsScalarTower.toAlgHom A (WeilRestriction A B C) A)) =
      IsScalarTower.toAlgHom B C B) :
    zariskiTangentLinearEquiv A B C hpt =
      derivationTowerLinearEquiv A B C A A B B (Algebra.TensorProduct.rid A B B).symm
        (AlgHom.ext fun c ↦ by
          change (Algebra.TensorProduct.rid A B B).symm (IsScalarTower.toAlgHom B C B c) = _
          rw [← hpt]
          exact (Algebra.TensorProduct.rid A B B).symm_apply_apply _)
        (Algebra.TensorProduct.rid A B B).symm.toRingEquiv.toSemilinearEquiv
        (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) := by rfl

/-- The inverse of `zariskiTangentLinearEquiv` sends `D' : Derivation B C B` to the unique
`A`-derivation satisfying `D (universalCoefficient φ c) = φ (D' c)`. -/
@[simp, grind =]
theorem zariskiTangentLinearEquiv_symm_universalCoefficient
    (hpt : (Algebra.TensorProduct.rid A B B).toAlgHom.comp
        (homEquiv A B C A (IsScalarTower.toAlgHom A (WeilRestriction A B C) A)) =
      IsScalarTower.toAlgHom B C B)
    (D' : Derivation B C B) (φ : Module.Dual A B) (c : C) :
    (zariskiTangentLinearEquiv A B C hpt).symm D' (universalCoefficient φ c) = φ (D' c) := by
  have h := derivationTowerLinearEquiv_symm_universalCoefficient
    (Algebra.TensorProduct.rid A B B).symm (rid_symm_comp_eq_of_rid_comp_eq A B C hpt)
    (Algebra.TensorProduct.rid A B B).symm.toRingEquiv.toSemilinearEquiv
    (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) D' φ c
  have heval :
      LinearMap.tensorComponent φ
        (TensorProduct.comm A B A
          ((Algebra.TensorProduct.rid A B B).symm.toRingEquiv.toSemilinearEquiv (D' c))) =
        φ (D' c) := by
    change LinearMap.tensorComponent φ (TensorProduct.comm A B A (D' c ⊗ₜ[A] (1 : A))) = φ (D' c)
    simp
  rw [zariskiTangentLinearEquiv, h, heval]

/-- Evaluating a Zariski tangent vector `D : Derivation A (WeilRestriction A B C) A` on
`universalCoefficient φ c` applies `φ` to `zariskiTangentLinearEquiv` at `c`. -/
theorem zariskiTangentLinearEquiv_universalCoefficient
    (hpt : (Algebra.TensorProduct.rid A B B).toAlgHom.comp
        (homEquiv A B C A (IsScalarTower.toAlgHom A (WeilRestriction A B C) A)) =
      IsScalarTower.toAlgHom B C B)
    (D : Derivation A (WeilRestriction A B C) A) (φ : Module.Dual A B) (c : C) :
    D (universalCoefficient φ c) = φ (zariskiTangentLinearEquiv A B C hpt D c) := by
  have h := zariskiTangentLinearEquiv_symm_universalCoefficient hpt
    (zariskiTangentLinearEquiv A B C hpt D) φ c
  rwa [LinearEquiv.symm_apply_apply] at h

end ZariskiTangent

section Kaehler

variable (A B C)

/-- The module of relative Kähler differentials `Ω[WeilRestriction A B C⁄A]` is generated as a
`WeilRestriction A B C`-module by the differentials of universal linear coefficients
`KaehlerDifferential.D A (WeilRestriction A B C) (universalCoefficient φ c)`. -/
theorem span_range_derivation_universalCoefficient :
    Submodule.span (WeilRestriction A B C)
      (Set.range fun p : Module.Dual A B × C ↦
        KaehlerDifferential.D A (WeilRestriction A B C) (universalCoefficient p.1 p.2)) = ⊤ := by
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  let N := Submodule.span (WeilRestriction A B C)
    (Set.range fun p : Module.Dual A B × C ↦
      KaehlerDifferential.D A (WeilRestriction A B C) (universalCoefficient p.1 p.2))
  change KaehlerDifferential.D A (WeilRestriction A B C) w ∈ N
  have hw : w ∈ Algebra.adjoin A
      (Set.range fun p : Module.Dual A B × C ↦ universalCoefficient p.1 p.2) := by
    rw [adjoin_range_universalCoefficient]; trivial
  refine Algebra.adjoin_induction (fun _ ⟨p, hp⟩ ↦ hp ▸ Submodule.subset_span ⟨p, rfl⟩)
    (fun a ↦ by rw [Derivation.map_algebraMap]; exact N.zero_mem)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact N.add_mem hx hy)
    (fun x y _ _ hx hy ↦ by
      rw [Derivation.leibniz]; exact N.add_mem (N.smul_mem x hy) (N.smul_mem y hx))
    hw

end Kaehler

section TerminalVanishing

/-- For the terminal `B`-algebra `C = B`, every `A`-derivation out of `WeilRestriction A B B` into
any module `M` vanishes, so `Derivation A (WeilRestriction A B B) M` is a subsingleton. -/
theorem subsingleton_derivation_terminal {M : Type*} [AddCommMonoid M] [Module A M]
    [Module (WeilRestriction A B B) M] :
    Subsingleton (Derivation A (WeilRestriction A B B) M) := by
  refine ⟨fun D₁ D₂ ↦ derivation_ext fun φ b ↦ ?_⟩
  have hb : universalPoint A B B b = algebraMap B (B ⊗[A] WeilRestriction A B B) b :=
    (universalPoint A B B).commutes b
  have hu : universalCoefficient (A := A) (B := B) (C := B) φ b =
      algebraMap A (WeilRestriction A B B) (φ b) := by
    rw [universalCoefficient_def, hb, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, TensorProduct.comm_tmul,
      LinearMap.tensorComponent_tmul, Algebra.smul_def, mul_one]
  rw [hu, D₁.map_algebraMap, D₂.map_algebraMap]

end TerminalVanishing

section Witnesses

/-- The `ℤ`-valued rational point of `WeilRestriction ℤ (ℤ × ℤ) (ℤ × ℤ)[X]` classifying
evaluation at `0 : ℤ × ℤ`. -/
def evalZeroIntProdPolyHom : WeilRestriction ℤ (ℤ × ℤ) (ℤ × ℤ)[X] →ₐ[ℤ] ℤ :=
  (homEquiv ℤ (ℤ × ℤ) (ℤ × ℤ)[X] ℤ).symm
    ((Algebra.TensorProduct.rid ℤ (ℤ × ℤ) (ℤ × ℤ)).symm.toAlgHom.comp
      (Polynomial.aeval (0 : ℤ × ℤ)))

/-- Definitional formula for `evalZeroIntProdPolyHom`. -/
theorem evalZeroIntProdPolyHom_def :
    evalZeroIntProdPolyHom =
      (homEquiv ℤ (ℤ × ℤ) (ℤ × ℤ)[X] ℤ).symm
        ((Algebra.TensorProduct.rid ℤ (ℤ × ℤ) (ℤ × ℤ)).symm.toAlgHom.comp
          (Polynomial.aeval (0 : ℤ × ℤ))) := by rfl

/-- The `WeilRestriction ℤ (ℤ × ℤ) (ℤ × ℤ)[X]`-algebra structure on `ℤ` at the origin point
`evalZeroIntProdPolyHom`. -/
abbrev evalZeroIntProdPolyAlgebra : Algebra (WeilRestriction ℤ (ℤ × ℤ) (ℤ × ℤ)[X]) ℤ :=
  evalZeroIntProdPolyHom.toRingHom.toAlgebra

private theorem isScalarTower_evalZeroIntProdPoly :
    let _ : Algebra (WeilRestriction ℤ (ℤ × ℤ) (ℤ × ℤ)[X]) ℤ := evalZeroIntProdPolyAlgebra
    IsScalarTower ℤ (WeilRestriction ℤ (ℤ × ℤ) (ℤ × ℤ)[X]) ℤ :=
  let _ : Algebra (WeilRestriction ℤ (ℤ × ℤ) (ℤ × ℤ)[X]) ℤ := evalZeroIntProdPolyAlgebra
  ⟨fun r w m ↦ by
    change evalZeroIntProdPolyHom.toRingHom (r • w) * m =
      r • (evalZeroIntProdPolyHom.toRingHom w * m)
    rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul, mul_assoc]⟩

/-- Contrasting vanishing witness over `A = ℤ` and `B = C = ℤ × ℤ`: at the canonical `ℤ`-point of
`WeilRestriction ℤ (ℤ × ℤ) (ℤ × ℤ)`, the derivation module
`Derivation ℤ (WeilRestriction ℤ (ℤ × ℤ) (ℤ × ℤ)) ℤ` is a subsingleton. -/
theorem subsingleton_derivation_int_prod_self :
    let _ : Algebra (WeilRestriction ℤ (ℤ × ℤ) (ℤ × ℤ)) ℤ :=
      ((homEquiv ℤ (ℤ × ℤ) (ℤ × ℤ) ℤ).symm (Algebra.ofId (ℤ × ℤ) _)).toRingHom.toAlgebra
    Subsingleton (Derivation ℤ (WeilRestriction ℤ (ℤ × ℤ) (ℤ × ℤ)) ℤ) := by
  let _ : Algebra (WeilRestriction ℤ (ℤ × ℤ) (ℤ × ℤ)) ℤ :=
    ((homEquiv ℤ (ℤ × ℤ) (ℤ × ℤ) ℤ).symm (Algebra.ofId (ℤ × ℤ) _)).toRingHom.toAlgebra
  exact subsingleton_derivation_terminal

/-- Over `A = ℤ`, `B = ℤ × ℤ`, and `C = (ℤ × ℤ)[X]`, the Zariski tangent space of
`WeilRestriction ℤ (ℤ × ℤ) (ℤ × ℤ)[X]` at `evalZeroIntProdPolyHom` is nontrivial, witnessed by the
first-coordinate tangent vector sending `universalCoefficient (LinearMap.fst ℤ ℤ ℤ) X` to `1`. -/
theorem nontrivial_derivation_int_prod_polynomial :
    let _ : Algebra (WeilRestriction ℤ (ℤ × ℤ) (ℤ × ℤ)[X]) ℤ := evalZeroIntProdPolyAlgebra
    Nontrivial (Derivation ℤ (WeilRestriction ℤ (ℤ × ℤ) (ℤ × ℤ)[X]) ℤ) := by
  let _ : Algebra (WeilRestriction ℤ (ℤ × ℤ) (ℤ × ℤ)[X]) ℤ := evalZeroIntProdPolyAlgebra
  have _ := isScalarTower_evalZeroIntProdPoly
  let _ : Algebra (ℤ × ℤ)[X] (ℤ × ℤ) := (Polynomial.aeval (0 : ℤ × ℤ)).toRingHom.toAlgebra
  have _ : IsScalarTower (ℤ × ℤ) (ℤ × ℤ)[X] (ℤ × ℤ) :=
    IsScalarTower.of_algebraMap_eq fun b ↦ ((Polynomial.aeval (0 : ℤ × ℤ)).commutes b).symm
  have hpt :
      (Algebra.TensorProduct.rid ℤ (ℤ × ℤ) (ℤ × ℤ)).toAlgHom.comp
          (homEquiv ℤ (ℤ × ℤ) (ℤ × ℤ)[X] ℤ
            (IsScalarTower.toAlgHom ℤ (WeilRestriction ℤ (ℤ × ℤ) (ℤ × ℤ)[X]) ℤ)) =
        IsScalarTower.toAlgHom (ℤ × ℤ) (ℤ × ℤ)[X] (ℤ × ℤ) := by
    have heq : IsScalarTower.toAlgHom ℤ (WeilRestriction ℤ (ℤ × ℤ) (ℤ × ℤ)[X]) ℤ =
        evalZeroIntProdPolyHom := AlgHom.ext fun _ ↦ rfl
    rw [heq, evalZeroIntProdPolyHom, Equiv.apply_symm_apply]
    exact AlgHom.ext fun p ↦ (Algebra.TensorProduct.rid ℤ (ℤ × ℤ) (ℤ × ℤ)).apply_symm_apply
      (Polynomial.aeval (0 : ℤ × ℤ) p)
  let D := (zariskiTangentLinearEquiv ℤ (ℤ × ℤ) (ℤ × ℤ)[X] hpt).symm
    (Polynomial.mkDerivation (ℤ × ℤ) ((1 : ℤ), (0 : ℤ)))
  refine ⟨⟨D, 0, fun hD ↦ ?_⟩⟩
  have hval : D (universalCoefficient (LinearMap.fst ℤ ℤ ℤ) Polynomial.X) = 1 := by
    simp [D, zariskiTangentLinearEquiv_symm_universalCoefficient]
  have hzero : D (universalCoefficient (LinearMap.fst ℤ ℤ ℤ) Polynomial.X) = 0 := by rw [hD]; rfl
  omega

/-- Over `A = ℤ`, `B = ℤ × ℤ`, and `C = (ℤ × ℤ)[X]`, the module of relative Kähler differentials
`Ω[WeilRestriction ℤ (ℤ × ℤ) (ℤ × ℤ)[X]⁄ℤ]` is nontrivial, witnessed by a nonzero differential. -/
theorem nontrivial_kaehlerDifferential_int_prod_polynomial :
    Nontrivial (KaehlerDifferential ℤ (WeilRestriction ℤ (ℤ × ℤ) (ℤ × ℤ)[X])) := by
  let _ : Algebra (WeilRestriction ℤ (ℤ × ℤ) (ℤ × ℤ)[X]) ℤ := evalZeroIntProdPolyAlgebra
  have _ := isScalarTower_evalZeroIntProdPoly
  have _ := nontrivial_derivation_int_prod_polynomial
  obtain ⟨D, hD⟩ := exists_ne (0 : Derivation ℤ (WeilRestriction ℤ (ℤ × ℤ) (ℤ × ℤ)[X]) ℤ)
  obtain ⟨w, hw⟩ : ∃ w, D w ≠ 0 := by by_contra! h; exact hD (Derivation.ext h)
  exact ⟨⟨KaehlerDifferential.D ℤ _ w, 0,
    fun hDw ↦ hw (by rw [← D.liftKaehlerDifferential_comp_D w, hDw, map_zero])⟩⟩

end Witnesses

end DerivationsAndKaehler

end RingTheory.Kaehler.WeilRestriction

end PaperLib

end
