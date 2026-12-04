/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Twisted Zeroth Hochschild Homology and Permutation-Module Coinvariants

This module develops the general algebraic theory of twisted zeroth Hochschild homology
`HH₀(A; A_σ) = A / [A, A]_σ` and permutation-module coinvariants with Burnside's orbit-counting
dimension formula:

1. **Twisted zeroth Hochschild homology (`Algebra`)**: the twisted commutator submodule
   `Algebra.twistedCommutatorSubmodule σ` spanned by `a * b - b * σ a`, the quotient module
   `Algebra.TwistedHH0 σ`, universal descent `Algebra.twistedHH0Lift`, the algebra-generator
   criterion `Algebra.twistedHH0_lift_cond_of_adjoin`, functoriality `Algebra.twistedHH0Map` and
   `Algebra.twistedHH0Congr`, and commutative untwisted identification
   `Algebra.twistedHH0IdEquivOfComm`.
2. **Permutation-module coinvariants (`MulAction`)**: the coinvariant quotient
   `MulAction.PermCoinvariants R G X`, its explicit orbit-space equivalence
   `MulAction.permCoinvariantsEquivOrbitFinsupp`, the rank identity
   `MulAction.finrank_permCoinvariants`, and Burnside's formulas
   `MulAction.finrank_permCoinvariants_mul_card` and `MulAction.finrank_permCoinvariants_rat`.
3. **Separating benchmarks (`Algebra`)**: on `ℚ × ℚ`, `Algebra.TwistedHH0 (AlgHom.id ℚ (ℚ × ℚ))`
   has dimension `2`, whereas coordinate swap `Algebra.ratProdSwapAlgHom` collapses
   `Algebra.TwistedHH0` to `Subsingleton` (`finrank = 0`).

## Main declarations

* `Algebra.twistedCommutatorSubmodule`, `Algebra.TwistedHH0`, `Algebra.twistedHH0Mk`,
  `Algebra.twistedHH0Lift`, `Algebra.twistedHH0_lift_cond_of_adjoin`,
  `Algebra.twistedHH0Map`, `Algebra.twistedHH0Congr`, `Algebra.twistedHH0IdEquivOfComm`.
* `MulAction.permCoinvariantSubmodule`, `MulAction.PermCoinvariants`,
  `MulAction.permCoinvariantsMk`, `MulAction.permCoinvariantsLift`,
  `MulAction.permCoinvariantsEquivOrbitFinsupp`, `MulAction.finrank_permCoinvariants`,
  `MulAction.finrank_permCoinvariants_mul_card`, `MulAction.finrank_permCoinvariants_rat`.
* `Algebra.ratProdSwapAlgHom`, `Algebra.finrank_twistedHH0_id_rat_prod`,
  `Algebra.subsingleton_twistedHH0_ratProdSwap`, `Algebra.finrank_twistedHH0_ratProdSwap`.
-/

public section

/-! ### 1. Twisted zeroth Hochschild homology -/

namespace Algebra

section TwistedHH0

variable {R A : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]

/-- The `R`-submodule of `A` spanned by twisted commutators `a * b - b * σ a` for an `R`-algebra
endomorphism `σ : A →ₐ[R] A`. -/
def twistedCommutatorSubmodule (σ : A →ₐ[R] A) : Submodule R A :=
  Submodule.span R { x : A | ∃ a b : A, x = a * b - b * σ a }

/-- Definitional unfolding of `Algebra.twistedCommutatorSubmodule`. -/
theorem twistedCommutatorSubmodule_def (σ : A →ₐ[R] A) :
    twistedCommutatorSubmodule σ =
      Submodule.span R { x : A | ∃ a b : A, x = a * b - b * σ a } := by
  rfl

/-- Every twisted commutator `a * b - b * σ a` belongs to `twistedCommutatorSubmodule σ`. -/
theorem mul_sub_mul_apply_mem_twistedCommutatorSubmodule {σ : A →ₐ[R] A} (a b : A) :
    a * b - b * σ a ∈ twistedCommutatorSubmodule σ :=
  Submodule.subset_span ⟨a, b, rfl⟩

/-- The `σ`-twisted zeroth Hochschild homology `HH₀(A; A_σ) = A ⧸ [A, A]_σ`. -/
abbrev TwistedHH0 (σ : A →ₐ[R] A) : Type _ :=
  A ⧸ twistedCommutatorSubmodule σ

/-- The canonical surjective `R`-linear projection `A →ₗ[R] TwistedHH0 σ`. -/
def twistedHH0Mk (σ : A →ₐ[R] A) : A →ₗ[R] TwistedHH0 σ :=
  (twistedCommutatorSubmodule σ).mkQ

/-- Definitional unfolding of `Algebra.twistedHH0Mk`. -/
theorem twistedHH0Mk_def (σ : A →ₐ[R] A) :
    twistedHH0Mk σ = (twistedCommutatorSubmodule σ).mkQ := by
  rfl

/-- The quotient projection `twistedHH0Mk σ` is surjective. -/
theorem twistedHH0Mk_surjective (σ : A →ₐ[R] A) : Function.Surjective (twistedHH0Mk σ) :=
  Submodule.mkQ_surjective (twistedCommutatorSubmodule σ)

/-- The kernel of `twistedHH0Mk σ` is `twistedCommutatorSubmodule σ`. -/
@[simp, grind =]
theorem ker_twistedHH0Mk (σ : A →ₐ[R] A) :
    LinearMap.ker (twistedHH0Mk σ) = twistedCommutatorSubmodule σ :=
  Submodule.ker_mkQ (twistedCommutatorSubmodule σ)

/-- The range of `twistedHH0Mk σ` is `⊤`. -/
@[simp, grind =]
theorem range_twistedHH0Mk (σ : A →ₐ[R] A) : LinearMap.range (twistedHH0Mk σ) = ⊤ :=
  Submodule.range_mkQ (twistedCommutatorSubmodule σ)

/-- An element `x : A` vanishes in `TwistedHH0 σ` iff `x ∈ twistedCommutatorSubmodule σ`. -/
@[simp, grind =]
theorem twistedHH0Mk_eq_zero_iff {σ : A →ₐ[R] A} {x : A} :
    twistedHH0Mk σ x = 0 ↔ x ∈ twistedCommutatorSubmodule σ := by
  rw [← LinearMap.mem_ker, ker_twistedHH0Mk]

/-- Two elements have the same class in `TwistedHH0 σ` iff their difference belongs to
`twistedCommutatorSubmodule σ`. -/
theorem twistedHH0Mk_eq_iff {σ : A →ₐ[R] A} {x y : A} :
    twistedHH0Mk σ x = twistedHH0Mk σ y ↔ x - y ∈ twistedCommutatorSubmodule σ := by
  rw [← sub_eq_zero, ← map_sub, twistedHH0Mk_eq_zero_iff]

/-- The twisted cyclic identity in `TwistedHH0 σ`: `[a * b] = [b * σ a]`. -/
theorem twistedHH0Mk_mul_eq {σ : A →ₐ[R] A} (a b : A) :
    twistedHH0Mk σ (a * b) = twistedHH0Mk σ (b * σ a) :=
  twistedHH0Mk_eq_iff.mpr (mul_sub_mul_apply_mem_twistedCommutatorSubmodule a b)

/-- Extensionality for `R`-linear maps out of `TwistedHH0 σ`. -/
theorem twistedHH0_hom_ext {σ : A →ₐ[R] A} {M : Type*} [AddCommMonoid M] [Module R M]
    {g₁ g₂ : TwistedHH0 σ →ₗ[R] M}
    (h : ∀ x : A, g₁ (twistedHH0Mk σ x) = g₂ (twistedHH0Mk σ x)) : g₁ = g₂ := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := twistedHH0Mk_surjective σ q
  exact h x

/-- An `R`-linear map kills `twistedCommutatorSubmodule σ` iff `f (a * b) = f (b * σ a)` for all
`a, b : A`. -/
theorem twistedCommutatorSubmodule_le_ker_iff {σ : A →ₐ[R] A} {M : Type*} [AddCommGroup M]
    [Module R M] (f : A →ₗ[R] M) :
    twistedCommutatorSubmodule σ ≤ LinearMap.ker f ↔ ∀ a b : A, f (a * b) = f (b * σ a) := by
  rw [twistedCommutatorSubmodule, Submodule.span_le]
  refine ⟨fun h a b ↦ ?_, fun h x hx ↦ ?_⟩
  · have hk : a * b - b * σ a ∈ LinearMap.ker f := h ⟨a, b, rfl⟩
    rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at hk
  · obtain ⟨a, b, rfl⟩ := hx
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, h a b, sub_self]

/-- Universal descent of a `σ`-twisted tracial `R`-linear map `f : A →ₗ[R] M` to
`TwistedHH0 σ →ₗ[R] M`. -/
def twistedHH0Lift (σ : A →ₐ[R] A) {M : Type*} [AddCommGroup M] [Module R M] (f : A →ₗ[R] M)
    (hf : ∀ a b : A, f (a * b) = f (b * σ a)) : TwistedHH0 σ →ₗ[R] M :=
  (twistedCommutatorSubmodule σ).liftQ f ((twistedCommutatorSubmodule_le_ker_iff f).mpr hf)

/-- Definitional unfolding of `Algebra.twistedHH0Lift`. -/
theorem twistedHH0Lift_def (σ : A →ₐ[R] A) {M : Type*} [AddCommGroup M] [Module R M]
    (f : A →ₗ[R] M) (hf : ∀ a b : A, f (a * b) = f (b * σ a)) :
    twistedHH0Lift σ f hf =
      (twistedCommutatorSubmodule σ).liftQ f
        ((twistedCommutatorSubmodule_le_ker_iff f).mpr hf) := by
  rfl

/-- Evaluating `twistedHH0Lift σ f hf` on `twistedHH0Mk σ x` returns `f x`. -/
@[simp, grind =]
theorem twistedHH0Lift_mk {σ : A →ₐ[R] A} {M : Type*} [AddCommGroup M] [Module R M]
    (f : A →ₗ[R] M) (hf : ∀ a b : A, f (a * b) = f (b * σ a)) (x : A) :
    twistedHH0Lift σ f hf (twistedHH0Mk σ x) = f x := by
  rfl

/-- Precomposing `twistedHH0Lift σ f hf` with `twistedHH0Mk σ` recovers `f`. -/
@[simp]
theorem twistedHH0Lift_comp_mk {σ : A →ₐ[R] A} {M : Type*} [AddCommGroup M] [Module R M]
    (f : A →ₗ[R] M) (hf : ∀ a b : A, f (a * b) = f (b * σ a)) :
    (twistedHH0Lift σ f hf).comp (twistedHH0Mk σ) = f :=
  LinearMap.ext fun _ ↦ rfl

/-- Uniqueness of universal descent out of `TwistedHH0 σ`. -/
theorem eq_twistedHH0Lift {σ : A →ₐ[R] A} {M : Type*} [AddCommGroup M] [Module R M]
    (f : A →ₗ[R] M) (hf : ∀ a b : A, f (a * b) = f (b * σ a)) {g : TwistedHH0 σ →ₗ[R] M}
    (hg : g.comp (twistedHH0Mk σ) = f) : g = twistedHH0Lift σ f hf :=
  twistedHH0_hom_ext fun x ↦ by rw [← LinearMap.comp_apply, hg, twistedHH0Lift_mk]

/-- Algebra-generator criterion for twisted traces: if `S` generates `A` as an `R`-algebra and
`f (s * b) = f (b * σ s)` holds for all `s ∈ S` and `b : A`, then `f (a * b) = f (b * σ a)`
holds for all `a, b : A`. -/
theorem twistedHH0_lift_cond_of_adjoin {σ : A →ₐ[R] A} {M : Type*} [AddCommGroup M] [Module R M]
    {S : Set A} (hS : Algebra.adjoin R S = ⊤) (f : A →ₗ[R] M)
    (hf : ∀ s ∈ S, ∀ b : A, f (s * b) = f (b * σ s)) :
    ∀ a b : A, f (a * b) = f (b * σ a) := by
  intro a
  have ha : a ∈ Algebra.adjoin R S := hS ▸ Algebra.mem_top
  refine Algebra.adjoin_induction (fun s hs b ↦ hf s hs b) (fun r b ↦ ?_)
    (fun x y _ _ hx hy b ↦ ?_) (fun x y _ _ hx hy b ↦ ?_) ha
  · rw [AlgHom.commutes, _root_.Algebra.commutes]
  · rw [add_mul, map_add, hx b, hy b, map_add, mul_add, map_add]
  · rw [mul_assoc, hx (y * b), mul_assoc y b (σ x), hy (b * σ x), mul_assoc, ← map_mul σ]

end TwistedHH0

section Functoriality

variable {R A A' : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
  [Ring A'] [_root_.Algebra R A']

/-- Functorial pushforward `TwistedHH0 σ →ₗ[R] TwistedHH0 σ'` along an `R`-algebra homomorphism
`f : A →ₐ[R] A'` intertwining `σ` and `σ'`. -/
def twistedHH0Map {σ : A →ₐ[R] A} {σ' : A' →ₐ[R] A'} (f : A →ₐ[R] A')
    (hf : f.comp σ = σ'.comp f) : TwistedHH0 σ →ₗ[R] TwistedHH0 σ' :=
  twistedHH0Lift σ ((twistedHH0Mk σ').comp f.toLinearMap) fun a b ↦ by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
    rw [twistedHH0Mk_mul_eq, ← AlgHom.comp_apply σ' f a, ← hf, AlgHom.comp_apply]

/-- Definitional unfolding of `Algebra.twistedHH0Map`. -/
theorem twistedHH0Map_def {σ : A →ₐ[R] A} {σ' : A' →ₐ[R] A'} (f : A →ₐ[R] A')
    (hf : f.comp σ = σ'.comp f) :
    twistedHH0Map f hf =
      twistedHH0Lift σ ((twistedHH0Mk σ').comp f.toLinearMap) (fun a b ↦ by
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
        rw [twistedHH0Mk_mul_eq, ← AlgHom.comp_apply σ' f a, ← hf, AlgHom.comp_apply]) := by
  rfl

/-- `twistedHH0Map f hf` sends `[a]` to `[f a]`. -/
@[simp, grind =]
theorem twistedHH0Map_mk {σ : A →ₐ[R] A} {σ' : A' →ₐ[R] A'} (f : A →ₐ[R] A')
    (hf : f.comp σ = σ'.comp f) (a : A) :
    twistedHH0Map f hf (twistedHH0Mk σ a) = twistedHH0Mk σ' (f a) := by
  rfl

/-- Functorial identity law for `Algebra.twistedHH0Map`. -/
@[simp]
theorem twistedHH0Map_id (σ : A →ₐ[R] A) :
    twistedHH0Map (AlgHom.id R A) ((AlgHom.id_comp σ).trans (AlgHom.comp_id σ).symm) =
      LinearMap.id :=
  twistedHH0_hom_ext fun _ ↦ rfl

/-- Composition law for `Algebra.twistedHH0Map`. -/
theorem twistedHH0Map_comp {A'' : Type*} [Ring A''] [_root_.Algebra R A'']
    {σ : A →ₐ[R] A} {σ' : A' →ₐ[R] A'} {σ'' : A'' →ₐ[R] A''}
    (g : A' →ₐ[R] A'') (hg : g.comp σ' = σ''.comp g)
    (f : A →ₐ[R] A') (hf : f.comp σ = σ'.comp f) :
    twistedHH0Map (g.comp f)
        (by rw [AlgHom.comp_assoc, hf, ← AlgHom.comp_assoc, hg, AlgHom.comp_assoc]) =
      (twistedHH0Map g hg).comp (twistedHH0Map f hf) :=
  twistedHH0_hom_ext fun _ ↦ rfl

private lemma algEquiv_symm_comp_eq {σ : A →ₐ[R] A} {σ' : A' →ₐ[R] A'} (e : A ≃ₐ[R] A')
    (he : e.toAlgHom.comp σ = σ'.comp e.toAlgHom) :
    e.symm.toAlgHom.comp σ' = σ.comp e.symm.toAlgHom :=
  AlgHom.ext fun a' ↦ e.injective <| by
    simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] using
      (AlgHom.congr_fun he (e.symm a')).symm

/-- `R`-linear equivalence `TwistedHH0 σ ≃ₗ[R] TwistedHH0 σ'` induced by an `R`-algebra
equivalence `e : A ≃ₐ[R] A'` intertwining `σ` and `σ'`. -/
def twistedHH0Congr {σ : A →ₐ[R] A} {σ' : A' →ₐ[R] A'} (e : A ≃ₐ[R] A')
    (he : e.toAlgHom.comp σ = σ'.comp e.toAlgHom) :
    TwistedHH0 σ ≃ₗ[R] TwistedHH0 σ' :=
  LinearEquiv.ofLinearMap
    (twistedHH0Map e.toAlgHom he)
    (twistedHH0Map e.symm.toAlgHom (algEquiv_symm_comp_eq e he))
    (twistedHH0_hom_ext fun a' ↦ by simp)
    (twistedHH0_hom_ext fun a ↦ by simp)

/-- Underlying `LinearMap` characterization of `Algebra.twistedHH0Congr`. -/
theorem twistedHH0Congr_def {σ : A →ₐ[R] A} {σ' : A' →ₐ[R] A'} (e : A ≃ₐ[R] A')
    (he : e.toAlgHom.comp σ = σ'.comp e.toAlgHom) :
    (twistedHH0Congr e he : TwistedHH0 σ →ₗ[R] TwistedHH0 σ') =
      twistedHH0Map e.toAlgHom he := by
  rfl

/-- `twistedHH0Congr e he` sends `[a]` to `[e a]`. -/
@[simp, grind =]
theorem twistedHH0Congr_mk {σ : A →ₐ[R] A} {σ' : A' →ₐ[R] A'} (e : A ≃ₐ[R] A')
    (he : e.toAlgHom.comp σ = σ'.comp e.toAlgHom) (a : A) :
    twistedHH0Congr e he (twistedHH0Mk σ a) = twistedHH0Mk σ' (e a) := by
  rfl

/-- `(twistedHH0Congr e he).symm` sends `[a']` to `[e.symm a']`. -/
@[simp, grind =]
theorem twistedHH0Congr_symm_mk {σ : A →ₐ[R] A} {σ' : A' →ₐ[R] A'} (e : A ≃ₐ[R] A')
    (he : e.toAlgHom.comp σ = σ'.comp e.toAlgHom) (a' : A') :
    (twistedHH0Congr e he).symm (twistedHH0Mk σ' a') = twistedHH0Mk σ (e.symm a') := by
  rfl

/-- `twistedHH0Congr` along the identity equivalence is `LinearEquiv.refl`. -/
@[simp]
theorem twistedHH0Congr_refl (σ : A →ₐ[R] A)
    (h : (AlgEquiv.refl : A ≃ₐ[R] A).toAlgHom.comp σ =
      σ.comp (AlgEquiv.refl : A ≃ₐ[R] A).toAlgHom) :
    twistedHH0Congr (AlgEquiv.refl : A ≃ₐ[R] A) h = LinearEquiv.refl R (TwistedHH0 σ) :=
  LinearEquiv.toLinearMap_injective <| twistedHH0_hom_ext fun _ ↦ rfl

/-- The inverse of `twistedHH0Congr e he` is `twistedHH0Congr e.symm he'`. -/
theorem twistedHH0Congr_symm {σ : A →ₐ[R] A} {σ' : A' →ₐ[R] A'} (e : A ≃ₐ[R] A')
    (he : e.toAlgHom.comp σ = σ'.comp e.toAlgHom)
    (he' : e.symm.toAlgHom.comp σ' = σ.comp e.symm.toAlgHom) :
    (twistedHH0Congr e he).symm = twistedHH0Congr e.symm he' :=
  LinearEquiv.toLinearMap_injective <| twistedHH0_hom_ext fun _ ↦ rfl

/-- Composition law for `Algebra.twistedHH0Congr`. -/
theorem twistedHH0Congr_trans {A'' : Type*} [Ring A''] [_root_.Algebra R A'']
    {σ : A →ₐ[R] A} {σ' : A' →ₐ[R] A'} {σ'' : A'' →ₐ[R] A''}
    (e₁ : A ≃ₐ[R] A') (he₁ : e₁.toAlgHom.comp σ = σ'.comp e₁.toAlgHom)
    (e₂ : A' ≃ₐ[R] A'') (he₂ : e₂.toAlgHom.comp σ' = σ''.comp e₂.toAlgHom) :
    (twistedHH0Congr e₁ he₁).trans (twistedHH0Congr e₂ he₂) =
      twistedHH0Congr (e₁.trans e₂)
        (by
          change (e₂.toAlgHom.comp e₁.toAlgHom).comp σ =
            σ''.comp (e₂.toAlgHom.comp e₁.toAlgHom)
          rw [AlgHom.comp_assoc, he₁, ← AlgHom.comp_assoc, he₂, AlgHom.comp_assoc]) :=
  LinearEquiv.toLinearMap_injective <| twistedHH0_hom_ext fun _ ↦ rfl

end Functoriality

section CommutativeUntwisted

variable (R A : Type*) [CommRing R] [CommRing A] [_root_.Algebra R A]

/-- For a commutative `R`-algebra `A`, the untwisted commutator submodule
`twistedCommutatorSubmodule (AlgHom.id R A)` vanishes. -/
theorem twistedCommutatorSubmodule_id_eq_bot_of_comm :
    twistedCommutatorSubmodule (AlgHom.id R A) = ⊥ := by
  rw [eq_bot_iff, twistedCommutatorSubmodule, Submodule.span_le]
  rintro _ ⟨a, b, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot, AlgHom.id_apply, mul_comm, sub_self]

/-- For a commutative `R`-algebra `A`, untwisted zeroth Hochschild homology
`TwistedHH0 (AlgHom.id R A)` is canonically `R`-linearly isomorphic to `A`. -/
def twistedHH0IdEquivOfComm : TwistedHH0 (AlgHom.id R A) ≃ₗ[R] A :=
  LinearEquiv.ofLinearMap
    (twistedHH0Lift (AlgHom.id R A) LinearMap.id fun a b ↦ mul_comm a b)
    (twistedHH0Mk (AlgHom.id R A))
    (LinearMap.ext fun _ ↦ rfl)
    (twistedHH0_hom_ext fun _ ↦ rfl)

/-- Evaluating `twistedHH0IdEquivOfComm R A` on `[a]` returns `a`. -/
@[simp, grind =]
theorem twistedHH0IdEquivOfComm_mk (a : A) :
    twistedHH0IdEquivOfComm R A (twistedHH0Mk (AlgHom.id R A) a) = a := by
  rfl

/-- `(twistedHH0IdEquivOfComm R A).symm` sends `a` to `[a]`. -/
@[simp, grind =]
theorem twistedHH0IdEquivOfComm_symm_apply (a : A) :
    (twistedHH0IdEquivOfComm R A).symm a = twistedHH0Mk (AlgHom.id R A) a := by
  rfl

end CommutativeUntwisted

end Algebra

/-! ### 2. Permutation-module coinvariants and Burnside dimension formula -/

namespace MulAction

section Coinvariants

variable (R G X : Type*) [CommRing R] [Group G] [MulAction G X]

/-- The coinvariant `R`-submodule of `X →₀ R` spanned by `single (g • x) 1 - single x 1`. -/
noncomputable def permCoinvariantSubmodule : Submodule R (X →₀ R) :=
  Submodule.span R
    { v : X →₀ R | ∃ (g : G) (x : X), v = Finsupp.single (g • x) 1 - Finsupp.single x 1 }

/-- Definitional unfolding of `MulAction.permCoinvariantSubmodule`. -/
theorem permCoinvariantSubmodule_def :
    permCoinvariantSubmodule R G X =
      Submodule.span R
        { v : X →₀ R | ∃ (g : G) (x : X), v = Finsupp.single (g • x) 1 - Finsupp.single x 1 } := by
  rfl

variable {R G X} in
/-- Every generator `Finsupp.single (g • x) 1 - Finsupp.single x 1` belongs to
`permCoinvariantSubmodule R G X`. -/
theorem single_smul_sub_single_mem_permCoinvariantSubmodule (g : G) (x : X) :
    Finsupp.single (g • x) (1 : R) - Finsupp.single x 1 ∈ permCoinvariantSubmodule R G X :=
  Submodule.subset_span ⟨g, x, rfl⟩

/-- The `G`-coinvariants `(X →₀ R) ⧸ permCoinvariantSubmodule R G X` of the permutation module
`X →₀ R`. -/
abbrev PermCoinvariants : Type _ :=
  (X →₀ R) ⧸ permCoinvariantSubmodule R G X

/-- The canonical surjective `R`-linear projection `(X →₀ R) →ₗ[R] PermCoinvariants R G X`. -/
noncomputable def permCoinvariantsMk : (X →₀ R) →ₗ[R] PermCoinvariants R G X :=
  (permCoinvariantSubmodule R G X).mkQ

/-- Definitional unfolding of `MulAction.permCoinvariantsMk`. -/
theorem permCoinvariantsMk_def :
    permCoinvariantsMk R G X = (permCoinvariantSubmodule R G X).mkQ := by
  rfl

/-- The coinvariant projection `permCoinvariantsMk R G X` is surjective. -/
theorem permCoinvariantsMk_surjective : Function.Surjective (permCoinvariantsMk R G X) :=
  Submodule.mkQ_surjective (permCoinvariantSubmodule R G X)

/-- The kernel of `permCoinvariantsMk R G X` is `permCoinvariantSubmodule R G X`. -/
@[simp, grind =]
theorem ker_permCoinvariantsMk :
    LinearMap.ker (permCoinvariantsMk R G X) = permCoinvariantSubmodule R G X :=
  Submodule.ker_mkQ (permCoinvariantSubmodule R G X)

variable {R G X}

/-- An element `v : X →₀ R` vanishes in `PermCoinvariants R G X` iff
`v ∈ permCoinvariantSubmodule R G X`. -/
@[simp, grind =]
theorem permCoinvariantsMk_eq_zero_iff {v : X →₀ R} :
    permCoinvariantsMk R G X v = 0 ↔ v ∈ permCoinvariantSubmodule R G X := by
  rw [← LinearMap.mem_ker, ker_permCoinvariantsMk]

/-- Two elements have the same coinvariant class iff their difference belongs to
`permCoinvariantSubmodule R G X`. -/
theorem permCoinvariantsMk_eq_iff {u v : X →₀ R} :
    permCoinvariantsMk R G X u = permCoinvariantsMk R G X v ↔
      u - v ∈ permCoinvariantSubmodule R G X := by
  rw [← sub_eq_zero, ← map_sub, permCoinvariantsMk_eq_zero_iff]

/-- Group action invariance of basis coinvariants: `[single (g • x) 1] = [single x 1]`. -/
theorem permCoinvariantsMk_single_smul (g : G) (x : X) :
    permCoinvariantsMk R G X (Finsupp.single (g • x) 1) =
      permCoinvariantsMk R G X (Finsupp.single x 1) :=
  permCoinvariantsMk_eq_iff.mpr (single_smul_sub_single_mem_permCoinvariantSubmodule g x)

/-- Extensionality for `R`-linear maps out of `PermCoinvariants R G X`. -/
theorem permCoinvariants_hom_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f₁ f₂ : PermCoinvariants R G X →ₗ[R] M}
    (h : ∀ v : X →₀ R, f₁ (permCoinvariantsMk R G X v) = f₂ (permCoinvariantsMk R G X v)) :
    f₁ = f₂ := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨v, rfl⟩ := permCoinvariantsMk_surjective R G X q
  exact h v

/-- An `R`-linear map kills `permCoinvariantSubmodule R G X` iff it identifies
`Finsupp.single (g • x) 1` with `Finsupp.single x 1` for all `g : G` and `x : X`. -/
theorem permCoinvariantSubmodule_le_ker_iff {M : Type*} [AddCommGroup M] [Module R M]
    (f : (X →₀ R) →ₗ[R] M) :
    permCoinvariantSubmodule R G X ≤ LinearMap.ker f ↔
      ∀ (g : G) (x : X), f (Finsupp.single (g • x) 1) = f (Finsupp.single x 1) := by
  rw [permCoinvariantSubmodule, Submodule.span_le]
  refine ⟨fun h g x ↦ ?_, fun h v hv ↦ ?_⟩
  · have hk : Finsupp.single (g • x) 1 - Finsupp.single x 1 ∈ LinearMap.ker f := h ⟨g, x, rfl⟩
    rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at hk
  · obtain ⟨g, x, rfl⟩ := hv
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, h g x, sub_self]

variable (R G X)

/-- Universal descent of a `G`-coinvariant `R`-linear map `(X →₀ R) →ₗ[R] M` to
`PermCoinvariants R G X →ₗ[R] M`. -/
noncomputable def permCoinvariantsLift {M : Type*} [AddCommGroup M] [Module R M]
    (f : (X →₀ R) →ₗ[R] M)
    (hf : ∀ (g : G) (x : X), f (Finsupp.single (g • x) 1) = f (Finsupp.single x 1)) :
    PermCoinvariants R G X →ₗ[R] M :=
  (permCoinvariantSubmodule R G X).liftQ f
    ((permCoinvariantSubmodule_le_ker_iff f).mpr hf)

/-- Evaluating `permCoinvariantsLift` on `permCoinvariantsMk R G X v` returns `f v`. -/
@[simp, grind =]
theorem permCoinvariantsLift_mk {M : Type*} [AddCommGroup M] [Module R M]
    (f : (X →₀ R) →ₗ[R] M)
    (hf : ∀ (g : G) (x : X), f (Finsupp.single (g • x) 1) = f (Finsupp.single x 1))
    (v : X →₀ R) :
    permCoinvariantsLift R G X f hf (permCoinvariantsMk R G X v) = f v := by
  rfl

/-- Canonical `R`-linear equivalence `PermCoinvariants R G X ≃ₗ[R] (orbitRel.Quotient G X →₀ R)`
sending `[Finsupp.single x 1]` to `Finsupp.single ⟦x⟧ 1`. -/
noncomputable def permCoinvariantsEquivOrbitFinsupp :
    PermCoinvariants R G X ≃ₗ[R] (MulAction.orbitRel.Quotient G X →₀ R) :=
  let π : X → MulAction.orbitRel.Quotient G X := Quotient.mk (MulAction.orbitRel G X)
  let toFun : PermCoinvariants R G X →ₗ[R] (MulAction.orbitRel.Quotient G X →₀ R) :=
    permCoinvariantsLift R G X (Finsupp.lmapDomain R R π) fun g x ↦ by
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      exact congrArg (fun q ↦ Finsupp.single q (1 : R)) (Quotient.sound ⟨g, rfl⟩)
  let invFun : (MulAction.orbitRel.Quotient G X →₀ R) →ₗ[R] PermCoinvariants R G X :=
    (permCoinvariantsMk R G X).comp (Finsupp.lmapDomain R R Quotient.out)
  LinearEquiv.ofLinearMap toFun invFun
    (Finsupp.lhom_ext' fun q ↦ LinearMap.ext fun r ↦ by
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply, toFun, invFun,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, permCoinvariantsLift_mk]
      dsimp only [π]
      rw [Quotient.out_eq])
    (permCoinvariants_hom_ext fun v ↦ by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add u w hu hw => simp only [map_add] at hu hw ⊢; rw [hu, hw]
      | single x r =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, toFun, invFun,
          permCoinvariantsLift_mk, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        have horb : MulAction.orbitRel G X (π x).out x := Quotient.exact (Quotient.out_eq (π x))
        obtain ⟨g, hg⟩ := horb
        rw [← mul_one r, ← Finsupp.smul_single' r x 1, ← Finsupp.smul_single' r (π x).out 1,
          map_smul, map_smul, ← hg, permCoinvariantsMk_single_smul])

/-- Forward evaluation of `permCoinvariantsEquivOrbitFinsupp` on `permCoinvariantsMk R G X v`. -/
@[simp, grind =]
theorem permCoinvariantsEquivOrbitFinsupp_mk (v : X →₀ R) :
    permCoinvariantsEquivOrbitFinsupp R G X (permCoinvariantsMk R G X v) =
      Finsupp.lmapDomain R R (Quotient.mk (MulAction.orbitRel G X)) v := by
  rfl

/-- `permCoinvariantsEquivOrbitFinsupp` sends `[Finsupp.single x r]` to
`Finsupp.single ⟦x⟧ r`. -/
theorem permCoinvariantsEquivOrbitFinsupp_mk_single (x : X) (r : R) :
    permCoinvariantsEquivOrbitFinsupp R G X (permCoinvariantsMk R G X (Finsupp.single x r)) =
      Finsupp.single (Quotient.mk (MulAction.orbitRel G X) x) r := by
  simp [Finsupp.mapDomain_single]

/-- Inverse evaluation of `permCoinvariantsEquivOrbitFinsupp` on a single orbit basis vector
`Finsupp.single q r`. -/
@[simp, grind =]
theorem permCoinvariantsEquivOrbitFinsupp_symm_single (q : MulAction.orbitRel.Quotient G X)
    (r : R) :
    (permCoinvariantsEquivOrbitFinsupp R G X).symm (Finsupp.single q r) =
      permCoinvariantsMk R G X (Finsupp.single q.out r) := by
  simp [permCoinvariantsEquivOrbitFinsupp, Finsupp.mapDomain_single]

/-- `(permCoinvariantsEquivOrbitFinsupp R G X).symm` sends `Finsupp.single ⟦x⟧ r` to
`[Finsupp.single x r]`. -/
theorem permCoinvariantsEquivOrbitFinsupp_symm_mk_single (x : X) (r : R) :
    (permCoinvariantsEquivOrbitFinsupp R G X).symm
        (Finsupp.single (Quotient.mk (MulAction.orbitRel G X) x) r) =
      permCoinvariantsMk R G X (Finsupp.single x r) := by
  apply (permCoinvariantsEquivOrbitFinsupp R G X).injective
  simp [Finsupp.mapDomain_single]

end Coinvariants

section BurnsideDimension

variable (R G X : Type*) [CommRing R] [Group G] [MulAction G X]

/-- Under `StrongRankCondition R`, the `R`-module rank of `PermCoinvariants R G X` equals the
cardinality `Nat.card (MulAction.orbitRel.Quotient G X)` of the orbit space. -/
theorem finrank_permCoinvariants [StrongRankCondition R] :
    Module.finrank R (PermCoinvariants R G X) = Nat.card (MulAction.orbitRel.Quotient G X) := by
  rw [(permCoinvariantsEquivOrbitFinsupp R G X).finrank_eq,
    Module.finrank_eq_nat_card_basis (Finsupp.basisSingleOne :
      Module.Basis (MulAction.orbitRel.Quotient G X) R (MulAction.orbitRel.Quotient G X →₀ R))]

/-- Burnside product identity: for a finite group `G` acting on a finite type `X`,
`Module.finrank R (PermCoinvariants R G X) * Fintype.card G = ∑ g : G, Nat.card (fixedBy X g)`. -/
theorem finrank_permCoinvariants_mul_card [StrongRankCondition R] [Fintype G] [Finite X] :
    Module.finrank R (PermCoinvariants R G X) * Fintype.card G =
      ∑ g : G, Nat.card (MulAction.fixedBy X g) := by
  classical
  have hfinΩ : Finite (MulAction.orbitRel.Quotient G X) := Quotient.finite _
  let hftΩ : Fintype (MulAction.orbitRel.Quotient G X) := Fintype.ofFinite _
  let hftFix : ∀ g : G, Fintype (MulAction.fixedBy X g) := fun _ ↦ Fintype.ofFinite _
  rw [finrank_permCoinvariants R G X, Nat.card_eq_fintype_card,
    ← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Nat.card_eq_fintype_card]

/-- Rational Burnside orbit-counting formula for the rank of permutation coinvariants:
`(finrank R (PermCoinvariants R G X) : ℚ) = (∑ g : G, (Nat.card (fixedBy X g) : ℚ)) / |G|`. -/
theorem finrank_permCoinvariants_rat [StrongRankCondition R] [Fintype G] [Finite X] :
    (Module.finrank R (PermCoinvariants R G X) : ℚ) =
      (∑ g : G, (Nat.card (MulAction.fixedBy X g) : ℚ)) / (Fintype.card G : ℚ) := by
  have hGpos : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [eq_div_iff hGpos]
  exact_mod_cast finrank_permCoinvariants_mul_card R G X

end BurnsideDimension

end MulAction

/-! ### 3. Concrete positive and separating benchmark witnesses -/

namespace Algebra

/-- The coordinate-swap `ℚ`-algebra automorphism `(a, b) ↦ (b, a)` of `ℚ × ℚ`. -/
noncomputable def ratProdSwapAlgHom : (ℚ × ℚ) →ₐ[ℚ] (ℚ × ℚ) :=
  AlgEquiv.toAlgHom (AlgEquiv.ofRingEquiv (f := RingEquiv.prodComm) fun _ ↦ rfl)

/-- Positive benchmark witness: untwisted zeroth Hochschild homology of `ℚ × ℚ` has `ℚ`-dimension
`2`. -/
theorem finrank_twistedHH0_id_rat_prod :
    Module.finrank ℚ (TwistedHH0 (AlgHom.id ℚ (ℚ × ℚ))) = 2 := by
  rw [(twistedHH0IdEquivOfComm ℚ (ℚ × ℚ)).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- Separating collapse witness: under coordinate swap `ratProdSwapAlgHom` on `ℚ × ℚ`,
`TwistedHH0 ratProdSwapAlgHom` is a subsingleton. -/
theorem subsingleton_twistedHH0_ratProdSwap :
    Subsingleton (TwistedHH0 ratProdSwapAlgHom) := by
  refine ⟨fun x y ↦ ?_⟩
  have h10 : (1, 0) ∈ twistedCommutatorSubmodule ratProdSwapAlgHom := by
    have hm := mul_sub_mul_apply_mem_twistedCommutatorSubmodule
      (σ := ratProdSwapAlgHom) (1, 0) (1, 0)
    have hswap : ratProdSwapAlgHom (1, 0) = (0, 1) := rfl
    simpa [hswap] using hm
  have h01 : (0, 1) ∈ twistedCommutatorSubmodule ratProdSwapAlgHom := by
    have hm := mul_sub_mul_apply_mem_twistedCommutatorSubmodule
      (σ := ratProdSwapAlgHom) (0, 1) (0, 1)
    have hswap : ratProdSwapAlgHom (0, 1) = (1, 0) := rfl
    simpa [hswap] using hm
  have htop : twistedCommutatorSubmodule ratProdSwapAlgHom = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro p
    have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
    rw [hp]
    exact add_mem (Submodule.smul_mem _ p.1 h10) (Submodule.smul_mem _ p.2 h01)
  obtain ⟨a, rfl⟩ := twistedHH0Mk_surjective ratProdSwapAlgHom x
  obtain ⟨b, rfl⟩ := twistedHH0Mk_surjective ratProdSwapAlgHom y
  rw [twistedHH0Mk_eq_iff, htop]
  exact Submodule.mem_top

/-- Separating dimension witness: `Module.finrank ℚ (TwistedHH0 ratProdSwapAlgHom) = 0`. -/
theorem finrank_twistedHH0_ratProdSwap :
    Module.finrank ℚ (TwistedHH0 ratProdSwapAlgHom) = 0 := by
  have hsub : Subsingleton (TwistedHH0 ratProdSwapAlgHom) := subsingleton_twistedHH0_ratProdSwap
  exact Module.finrank_zero_of_subsingleton

end Algebra
