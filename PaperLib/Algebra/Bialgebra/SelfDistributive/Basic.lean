module

public import PaperLib.Algebra.Bialgebra.Infinitesimal
public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Self-Distributive Algebras, Non-Counital Coalgebras, and Bialgebras

This module develops general algebraic foundations for right self-distributive algebras,
non-counital coassociative coalgebras, finite-dimensional algebra--coalgebra duality without unit
or counit assumptions, and non-counital self-distributive bialgebras over commutative rings and
fields.

## Main definitions

- `PaperLib.NonAssocAlgebra.IsSelfDistributive`: right self-distributive algebras and magmas.
- `PaperLib.Coalgebra.IsCounit`, `PaperLib.Coalgebra.HasCounit`,
  `PaperLib.Coalgebra.IsCocommComul`: counit and cocommutativity predicates for coassociative
  non-counital comultiplications `Δ : C →ₗ[R] C ⊗[R] C`.
- `PaperLib.Coalgebra.DualAlg`, `PaperLib.Coalgebra.DualAlg.equiv`,
  `PaperLib.Coalgebra.dualComul`: dual algebra of a non-counital coalgebra and dual
  comultiplication of a finite projective algebra.
- `PaperLib.Bialgebra.IsNonCounitalBialgebra`,
  `PaperLib.Bialgebra.IsNonCounitalBialgebra.toNonUnitalAlgHom`, `PaperLib.Bialgebra.sdMulMap`,
  `PaperLib.Bialgebra.IsSelfDistributiveBialgebra`: non-counital and self-distributive bialgebras.

## Main results

- `PaperLib.NonAssocAlgebra.IsSelfDistributive.mul_mul_mul_eq_zero_of_exists_sq_ne`,
  `PaperLib.NonAssocAlgebra.IsSelfDistributive.mul_mul_mul_eq_zero_of_card_gt_two`,
  `PaperLib.NonAssocAlgebra.IsSelfDistributive.eq_zero_of_isIdempotentElem`,
  `PaperLib.NonAssocAlgebra.IsSelfDistributive.not_surjective_mulRight_of_nontrivial`,
  `PaperLib.NonAssocAlgebra.isSelfDistributive_zmod_two`: right-nilpotency of index `3` over
  fields other than $\mathbb{F}_2$, vanishing of idempotents, rack obstruction, and $\mathbb{F}_2$
  sharpness witness.
- `PaperLib.Coalgebra.DualAlg.mul_assoc_of_isCoassociative`,
  `PaperLib.Coalgebra.DualAlg.isCoassociative_iff_mul_assoc`,
  `PaperLib.Coalgebra.DualAlg.hasUnit_iff_hasCounit`,
  `PaperLib.Coalgebra.dualDistrib_dualComul_apply`,
  `PaperLib.Coalgebra.isCoassociativeComul_dualComul_iff`,
  `PaperLib.Coalgebra.hasCounit_dualComul_iff`: finite-dimensional algebra--coalgebra duality.
- `PaperLib.Bialgebra.isNonCounitalBialgebra_iff_basis`,
  `PaperLib.Bialgebra.isSelfDistributiveBialgebra_iff_basis`,
  `PaperLib.Bialgebra.isSelfDistributiveBialgebra_congr`,
  `PaperLib.Bialgebra.isSelfDistributiveBialgebra_zero_iff`: basis criteria and isomorphism
  invariance for self-distributive bialgebras.

## References

- P. Dehornoy, *Braids and Self-Distributivity*, Progress in Mathematics **192**, Birkhäuser,
  Basel, 2000, DOI `10.1007/978-3-0348-8442-6`.
- S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics **82**, American Mathematical Society, 1993, DOI `10.1090/cbms/082`.
- N. Andruskiewitsch and M. Graña, *From racks to pointed Hopf algebras*, Advances in Mathematics
  **178** (2003), 177–243, DOI `10.1016/S0001-8708(02)00071-3`.
-/

public section

open scoped TensorProduct NonUnitalAlgEquiv

namespace PaperLib

/-! ### 1. Self-distributive algebras and right-nilpotency -/

namespace NonAssocAlgebra

/-- An algebra or magma `(A, *)` is right self-distributive (simply self-distributive) if
`(a * b) * c = (a * c) * (b * c)` for all `a, b, c : A`. -/
class IsSelfDistributive (A : Type*) [Mul A] : Prop where
  /-- Right self-distributivity identity `(a * b) * c = (a * c) * (b * c)`. -/
  self_distrib : ∀ a b c : A, (a * b) * c = (a * c) * (b * c)

/-- Definitional unfolding of `PaperLib.NonAssocAlgebra.IsSelfDistributive`. -/
theorem isSelfDistributive_def (A : Type*) [Mul A] :
    IsSelfDistributive A ↔ ∀ a b c : A, (a * b) * c = (a * c) * (b * c) :=
  ⟨fun h ↦ h.self_distrib, fun h ↦ ⟨h⟩⟩

/-- Equational characterization of `PaperLib.NonAssocAlgebra.IsSelfDistributive`. -/
@[grind =]
theorem isSelfDistributive_iff (A : Type*) [Mul A] :
    IsSelfDistributive A ↔ ∀ a b c : A, (a * b) * c = (a * c) * (b * c) :=
  isSelfDistributive_def A

namespace IsSelfDistributive

/-- Every self-distributive algebra over a field `k` containing an element `α` with `α ^ 2 ≠ α`
satisfies `(a * b) * c = 0` for all `a, b, c`. -/
theorem mul_mul_mul_eq_zero_of_exists_sq_ne {k A : Type*} [Field k] [NonUnitalNonAssocRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] [IsSelfDistributive A]
    (hα : ∃ α : k, α ^ 2 ≠ α) (a b c : A) : (a * b) * c = 0 := by
  obtain ⟨α, hne⟩ := hα
  have h1 : α • ((a * b) * c) = (a * b) * (α • c) := (mul_smul_comm α (a * b) c).symm
  have h2 : (a * b) * (α • c) = (α • (a * c)) * (α • (b * c)) := by
    rw [self_distrib a b (α • c), mul_smul_comm, mul_smul_comm]
  have h3 : (α • (a * c)) * (α • (b * c)) = (α ^ 2) • ((a * b) * c) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, sq, ← self_distrib]
  have hdiff : (α ^ 2 - α) • ((a * b) * c) = 0 := by
    rw [sub_smul, ← h3, ← h2, ← h1, sub_self]
  have hne0 : α ^ 2 - α ≠ 0 := sub_ne_zero.mpr hne
  have hinv := congrArg ((α ^ 2 - α)⁻¹ • ·) hdiff
  rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul, smul_zero] at hinv

/-- Every field `k` with an element distinct from `0` and `1` admits `α` with `α ^ 2 ≠ α`. -/
theorem exists_sq_ne_of_exists_ne_zero_ne_one {k : Type*} [Field k]
    (h : ∃ α : k, α ≠ 0 ∧ α ≠ 1) : ∃ α : k, α ^ 2 ≠ α := by
  obtain ⟨α, h0, h1⟩ := h
  refine ⟨α, fun hsq ↦ ?_⟩
  have hfac : α * (α - 1) = 0 := by
    calc
      α * (α - 1) = α ^ 2 - α := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  rcases mul_eq_zero.mp hfac with rfl | hsub
  · exact h0 rfl
  · exact h1 (sub_eq_zero.mp hsub)

/-- Every finite field `k` with `2 < Fintype.card k` admits `α` with `α ^ 2 ≠ α`. -/
theorem exists_sq_ne_of_card_gt_two {k : Type*} [Field k] [Fintype k]
    (hc : 2 < Fintype.card k) : ∃ α : k, α ^ 2 ≠ α := by
  classical
  refine exists_sq_ne_of_exists_ne_zero_ne_one ?_
  by_contra hall
  push Not at hall
  have hsub : (Finset.univ : Finset k) ⊆ {0, 1} := fun x _ ↦ by
    by_cases hx : x = 0
    · simp [hx]
    · simp [hall x hx]
  have hle : Fintype.card k ≤ ({0, 1} : Finset k).card := Finset.card_le_card hsub
  have h2 : ({0, 1} : Finset k).card ≤ 2 := Finset.card_le_two
  omega

/-- Every infinite field `k` admits `α` with `α ^ 2 ≠ α`. -/
theorem exists_sq_ne_of_infinite {k : Type*} [Field k] [Infinite k] : ∃ α : k, α ^ 2 ≠ α :=
  exists_sq_ne_of_exists_ne_zero_ne_one <| by
    have hfin : ({0, 1} : Set k).Finite := by simp
    obtain ⟨α, hα⟩ := hfin.infinite_compl.nonempty
    exact ⟨α, by simp_all⟩

/-- Over any finite field with `2 < Fintype.card k`, every self-distributive `k`-algebra
satisfies `(a * b) * c = 0`. -/
theorem mul_mul_mul_eq_zero_of_card_gt_two {k A : Type*} [Field k] [Fintype k]
    (hc : 2 < Fintype.card k) [NonUnitalNonAssocRing A] [Module k A] [IsScalarTower k A A]
    [SMulCommClass k A A] [IsSelfDistributive A] (a b c : A) : (a * b) * c = 0 :=
  mul_mul_mul_eq_zero_of_exists_sq_ne (exists_sq_ne_of_card_gt_two hc) a b c

/-- Over any infinite field `k`, every self-distributive `k`-algebra satisfies `(a * b) * c = 0`. -/
theorem mul_mul_mul_eq_zero_of_infinite {k A : Type*} [Field k] [Infinite k]
    [NonUnitalNonAssocRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    [IsSelfDistributive A] (a b c : A) : (a * b) * c = 0 :=
  mul_mul_mul_eq_zero_of_exists_sq_ne (exists_sq_ne_of_infinite (k := k)) a b c

/-- If a non-associative ring `A` satisfies `(a * b) * c = 0` for all `a, b, c`, then every
idempotent element `u` (`u * u = u`) equals `0`. -/
theorem eq_zero_of_isIdempotentElem {A : Type*} [Mul A] [Zero A]
    (hnil : ∀ a b c : A, (a * b) * c = 0) {u : A} (hu : u * u = u) : u = 0 := by
  calc
    u = u * u := hu.symm
    _ = (u * u) * u := congrArg (· * u) hu.symm
    _ = 0 := hnil u u u

/-- In any nontrivial non-unital ring `A` satisfying `(a * b) * c = 0` for all `a, b, c`, right
multiplication `fun z ↦ z * y` cannot be surjective for any `y : A`. -/
theorem not_surjective_mulRight_of_nontrivial {A : Type*} [NonUnitalNonAssocRing A] [Nontrivial A]
    (hnil : ∀ a b c : A, (a * b) * c = 0) (y : A) : ¬ Function.Surjective (fun z ↦ z * y) := by
  intro hsurj
  obtain ⟨v, hv⟩ := exists_ne (0 : A)
  obtain ⟨z₁, hz₁⟩ := hsurj v
  obtain ⟨z₂, hz₂⟩ := hsurj z₁
  have hzero : (z₂ * y) * y = 0 := hnil z₂ y y
  dsimp only at hz₁ hz₂
  rw [hz₂, hz₁] at hzero
  exact hv hzero

end IsSelfDistributive

/-- Sharpness witness over `ZMod 2`: the `1`-dimensional algebra `ZMod 2` is self-distributive yet
satisfies `(1 * 1) * 1 ≠ 0`. -/
theorem isSelfDistributive_zmod_two :
    IsSelfDistributive (ZMod 2) ∧ ((1 : ZMod 2) * 1) * 1 ≠ 0 :=
  ⟨⟨fun a b c ↦ by fin_cases a <;> fin_cases b <;> fin_cases c <;> decide⟩, by decide⟩

end NonAssocAlgebra

/-! ### 2. Non-counital coalgebras and finite-dimensional duality -/

namespace Coalgebra

section NonCounital
variable {R C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]

/-- An `R`-linear functional `ε : C →ₗ[R] R` is a counit for a comultiplication
`Δ : C →ₗ[R] C ⊗[R] C` if `(ε ⊗ id) ∘ Δ = id` and `(id ⊗ ε) ∘ Δ = id` up to `lid`/`rid`. -/
def IsCounit (Δ : C →ₗ[R] C ⊗[R] C) (ε : C →ₗ[R] R) : Prop :=
  (TensorProduct.lid R C).toLinearMap ∘ₗ ε.rTensor C ∘ₗ Δ = LinearMap.id ∧
    (TensorProduct.rid R C).toLinearMap ∘ₗ ε.lTensor C ∘ₗ Δ = LinearMap.id

/-- Definitional unfolding of `PaperLib.Coalgebra.IsCounit`. -/
theorem isCounit_def (Δ : C →ₗ[R] C ⊗[R] C) (ε : C →ₗ[R] R) :
    IsCounit Δ ε =
      ((TensorProduct.lid R C).toLinearMap ∘ₗ ε.rTensor C ∘ₗ Δ = LinearMap.id ∧
        (TensorProduct.rid R C).toLinearMap ∘ₗ ε.lTensor C ∘ₗ Δ = LinearMap.id) := by rfl

/-- Equational characterization of `PaperLib.Coalgebra.IsCounit`. -/
@[grind =]
theorem isCounit_iff (Δ : C →ₗ[R] C ⊗[R] C) (ε : C →ₗ[R] R) :
    IsCounit Δ ε ↔
      (TensorProduct.lid R C).toLinearMap ∘ₗ ε.rTensor C ∘ₗ Δ = LinearMap.id ∧
        (TensorProduct.rid R C).toLinearMap ∘ₗ ε.lTensor C ∘ₗ Δ = LinearMap.id := by
  exact Iff.rfl

/-- Left counit identity applied to an element `c : C`. -/
theorem IsCounit.apply_left {Δ : C →ₗ[R] C ⊗[R] C} {ε : C →ₗ[R] R} (h : IsCounit Δ ε) (c : C) :
    TensorProduct.lid R C (ε.rTensor C (Δ c)) = c :=
  LinearMap.congr_fun h.1 c

/-- Right counit identity applied to an element `c : C`. -/
theorem IsCounit.apply_right {Δ : C →ₗ[R] C ⊗[R] C} {ε : C →ₗ[R] R} (h : IsCounit Δ ε) (c : C) :
    TensorProduct.rid R C (ε.lTensor C (Δ c)) = c :=
  LinearMap.congr_fun h.2 c

/-- A comultiplication `Δ : C →ₗ[R] C ⊗[R] C` admits a counit (`HasCounit Δ`) if there exists
`ε : C →ₗ[R] R` satisfying `IsCounit Δ ε`. -/
def HasCounit (Δ : C →ₗ[R] C ⊗[R] C) : Prop := ∃ ε : C →ₗ[R] R, IsCounit Δ ε

/-- Definitional unfolding of `PaperLib.Coalgebra.HasCounit`. -/
theorem hasCounit_def (Δ : C →ₗ[R] C ⊗[R] C) :
    HasCounit Δ = ∃ ε : C →ₗ[R] R, IsCounit Δ ε := by rfl

/-- Characterization of `PaperLib.Coalgebra.HasCounit`. -/
@[grind =]
theorem hasCounit_iff (Δ : C →ₗ[R] C ⊗[R] C) :
    HasCounit Δ ↔ ∃ ε : C →ₗ[R] R, IsCounit Δ ε := by exact Iff.rfl

/-- A comultiplication `Δ : C →ₗ[R] C ⊗[R] C` is cocommutative if `τ ∘ Δ = Δ`. -/
def IsCocommComul (Δ : C →ₗ[R] C ⊗[R] C) : Prop :=
  (TensorProduct.comm R C C).toLinearMap ∘ₗ Δ = Δ

/-- Definitional unfolding of `PaperLib.Coalgebra.IsCocommComul`. -/
theorem isCocommComul_def (Δ : C →ₗ[R] C ⊗[R] C) :
    IsCocommComul Δ = ((TensorProduct.comm R C C).toLinearMap ∘ₗ Δ = Δ) := by rfl

/-- Equational characterization of `PaperLib.Coalgebra.IsCocommComul`. -/
@[simp, grind =]
theorem isCocommComul_iff (Δ : C →ₗ[R] C ⊗[R] C) :
    IsCocommComul Δ ↔ (TensorProduct.comm R C C).toLinearMap ∘ₗ Δ = Δ := by exact Iff.rfl

/-- In any counital Mathlib coalgebra `[_root_.Coalgebra R C]`, `CoalgebraStruct.counit` satisfies
`IsCounit`. -/
theorem isCounit_comul_counit [_root_.Coalgebra R C] :
    IsCounit (CoalgebraStruct.comul (R := R) (A := C))
      (CoalgebraStruct.counit (R := R) (A := C)) := by
  refine ⟨LinearMap.ext fun c ↦ ?_, LinearMap.ext fun c ↦ ?_⟩
  · simp [_root_.Coalgebra.rTensor_counit_comul]
  · simp [_root_.Coalgebra.lTensor_counit_comul]

private lemma tensorMap_comp_symm_eq {C₁ C₂ : Type*} [AddCommMonoid C₁] [Module R C₁]
    [AddCommMonoid C₂] [Module R C₂] {Δ₁ : C₁ →ₗ[R] C₁ ⊗[R] C₁}
    {Δ₂ : C₂ →ₗ[R] C₂ ⊗[R] C₂} (e : C₁ ≃ₗ[R] C₂)
    (hΔ : TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ Δ₁ = Δ₂ ∘ₗ e.toLinearMap) :
    TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap ∘ₗ Δ₂ =
      Δ₁ ∘ₗ e.symm.toLinearMap := by
  refine LinearMap.ext fun y ↦ ?_
  have hy := congrArg (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap)
    (LinearMap.congr_fun hΔ (e.symm y))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hy
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp] at hy
  have hid : e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id := by ext z; simp
  rw [hid, TensorProduct.map_id, LinearMap.id_apply] at hy
  exact hy.symm

private lemma isCounit_map {C₁ C₂ : Type*} [AddCommMonoid C₁] [Module R C₁] [AddCommMonoid C₂]
    [Module R C₂] {Δ₁ : C₁ →ₗ[R] C₁ ⊗[R] C₁} {Δ₂ : C₂ →ₗ[R] C₂ ⊗[R] C₂} (e : C₁ ≃ₗ[R] C₂)
    (he : TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ Δ₁ = Δ₂ ∘ₗ e.toLinearMap)
    {ε : C₁ →ₗ[R] R} (hε : IsCounit Δ₁ ε) :
    IsCounit Δ₂ (ε ∘ₗ e.symm.toLinearMap) := by
  have hcomp₁ :
      (TensorProduct.lid R C₂).toLinearMap ∘ₗ (ε ∘ₗ e.symm.toLinearMap).rTensor C₂ ∘ₗ
          TensorProduct.map e.toLinearMap e.toLinearMap =
        e.toLinearMap ∘ₗ (TensorProduct.lid R C₁).toLinearMap ∘ₗ ε.rTensor C₁ :=
    TensorProduct.ext' fun a b ↦ by simp
  have hcomp₂ :
      (TensorProduct.rid R C₂).toLinearMap ∘ₗ (ε ∘ₗ e.symm.toLinearMap).lTensor C₂ ∘ₗ
          TensorProduct.map e.toLinearMap e.toLinearMap =
        e.toLinearMap ∘ₗ (TensorProduct.rid R C₁).toLinearMap ∘ₗ ε.lTensor C₁ :=
    TensorProduct.ext' fun a b ↦ by simp
  refine ⟨LinearMap.ext fun y ↦ ?_, LinearMap.ext fun y ↦ ?_⟩
  · have hy : Δ₂ y = TensorProduct.map e.toLinearMap e.toLinearMap (Δ₁ (e.symm y)) := by
      simpa using (LinearMap.congr_fun he (e.symm y)).symm
    calc
      ((TensorProduct.lid R C₂).toLinearMap ∘ₗ (ε ∘ₗ e.symm.toLinearMap).rTensor C₂ ∘ₗ Δ₂) y
          = ((TensorProduct.lid R C₂).toLinearMap ∘ₗ (ε ∘ₗ e.symm.toLinearMap).rTensor C₂ ∘ₗ
              TensorProduct.map e.toLinearMap e.toLinearMap) (Δ₁ (e.symm y)) := by
            simp only [LinearMap.comp_apply, hy]
      _ = (e.toLinearMap ∘ₗ (TensorProduct.lid R C₁).toLinearMap ∘ₗ ε.rTensor C₁)
            (Δ₁ (e.symm y)) := LinearMap.congr_fun hcomp₁ _
      _ = e ((TensorProduct.lid R C₁) (ε.rTensor C₁ (Δ₁ (e.symm y)))) := rfl
      _ = y := by rw [hε.apply_left, LinearEquiv.apply_symm_apply]
  · have hy : Δ₂ y = TensorProduct.map e.toLinearMap e.toLinearMap (Δ₁ (e.symm y)) := by
      simpa using (LinearMap.congr_fun he (e.symm y)).symm
    calc
      ((TensorProduct.rid R C₂).toLinearMap ∘ₗ (ε ∘ₗ e.symm.toLinearMap).lTensor C₂ ∘ₗ Δ₂) y
          = ((TensorProduct.rid R C₂).toLinearMap ∘ₗ (ε ∘ₗ e.symm.toLinearMap).lTensor C₂ ∘ₗ
              TensorProduct.map e.toLinearMap e.toLinearMap) (Δ₁ (e.symm y)) := by
            simp only [LinearMap.comp_apply, hy]
      _ = (e.toLinearMap ∘ₗ (TensorProduct.rid R C₁).toLinearMap ∘ₗ ε.lTensor C₁)
            (Δ₁ (e.symm y)) := LinearMap.congr_fun hcomp₂ _
      _ = e ((TensorProduct.rid R C₁) (ε.lTensor C₁ (Δ₁ (e.symm y)))) := rfl
      _ = y := by rw [hε.apply_right, LinearEquiv.apply_symm_apply]

/-- Existence of a counit is invariant under linear equivalences intertwining comultiplications. -/
theorem hasCounit_congr {C₁ C₂ : Type*} [AddCommMonoid C₁] [Module R C₁] [AddCommMonoid C₂]
    [Module R C₂] {Δ₁ : C₁ →ₗ[R] C₁ ⊗[R] C₁} {Δ₂ : C₂ →ₗ[R] C₂ ⊗[R] C₂} (e : C₁ ≃ₗ[R] C₂)
    (hΔ : TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ Δ₁ = Δ₂ ∘ₗ e.toLinearMap) :
    HasCounit Δ₁ ↔ HasCounit Δ₂ :=
  ⟨fun ⟨ε, hε⟩ ↦ ⟨ε ∘ₗ e.symm.toLinearMap, isCounit_map e hΔ hε⟩,
    fun ⟨ε, hε⟩ ↦ ⟨ε ∘ₗ e.toLinearMap, isCounit_map e.symm (tensorMap_comp_symm_eq e hΔ) hε⟩⟩

end NonCounital

section DualAlgebra

/-- The dual algebra `C*` associated to an `R`-module `C` and comultiplication
`Δ : C →ₗ[R] C ⊗[R] C`, carrying the convolution product
`(f * g)(c) = TensorProduct.dualDistrib R C C (f ⊗ₜ g) (Δ c)`. -/
@[ext]
structure DualAlg (R C : Type*) [CommRing R] [AddCommGroup C] [Module R C]
    (Δ : C →ₗ[R] C ⊗[R] C) where
  /-- Underlying `R`-linear functional on `C`. -/
  toDual : Module.Dual R C

namespace DualAlg

section CommRingDual
variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C] {Δ : C →ₗ[R] C ⊗[R] C}

/-- Zero functional in `DualAlg R C Δ`. -/
instance instZero : Zero (DualAlg R C Δ) := ⟨⟨0⟩⟩

/-- Addition in `DualAlg R C Δ`. -/
instance instAdd : Add (DualAlg R C Δ) := ⟨fun f g ↦ ⟨f.toDual + g.toDual⟩⟩

/-- Negation in `DualAlg R C Δ`. -/
instance instNeg : Neg (DualAlg R C Δ) := ⟨fun f ↦ ⟨-f.toDual⟩⟩

/-- Subtraction in `DualAlg R C Δ`. -/
instance instSub : Sub (DualAlg R C Δ) := ⟨fun f g ↦ ⟨f.toDual - g.toDual⟩⟩

/-- Scalar multiplication by `R` on `DualAlg R C Δ`. -/
instance instSMul : SMul R (DualAlg R C Δ) := ⟨fun r f ↦ ⟨r • f.toDual⟩⟩

/-- Convolution multiplication `(f * g)(c) = dualDistrib (f ⊗ₜ g) (Δ c)` on `DualAlg R C Δ`. -/
instance instMul : Mul (DualAlg R C Δ) :=
  ⟨fun f g ↦ ⟨(TensorProduct.dualDistrib R C C (f.toDual ⊗ₜ[R] g.toDual)).comp Δ⟩⟩

@[simp, grind =] theorem zero_toDual : (0 : DualAlg R C Δ).toDual = 0 := rfl

@[simp, grind =] theorem add_toDual (f g : DualAlg R C Δ) :
    (f + g).toDual = f.toDual + g.toDual := rfl

@[simp, grind =] theorem neg_toDual (f : DualAlg R C Δ) : (-f).toDual = -f.toDual := rfl

@[simp, grind =] theorem sub_toDual (f g : DualAlg R C Δ) :
    (f - g).toDual = f.toDual - g.toDual := rfl

@[simp, grind =] theorem smul_toDual (r : R) (f : DualAlg R C Δ) :
    (r • f).toDual = r • f.toDual := rfl

@[simp, grind =] theorem mul_toDual_apply (f g : DualAlg R C Δ) (c : C) :
    (f * g).toDual c = TensorProduct.dualDistrib R C C (f.toDual ⊗ₜ[R] g.toDual) (Δ c) := rfl

/-- Non-unital non-associative ring structure on `DualAlg R C Δ`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (DualAlg R C Δ) where
  add_assoc _ _ _ := by ext x; simp [add_assoc]
  zero_add _ := by ext x; simp
  add_zero _ := by ext x; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm _ _ := by ext x; simp [add_comm]
  neg_add_cancel _ := by ext x; simp
  sub_eq_add_neg _ _ := by ext x; simp [sub_eq_add_neg]
  left_distrib f g h := by
    ext x
    simp only [mul_toDual_apply, add_toDual, TensorProduct.tmul_add, map_add, LinearMap.add_apply]
  right_distrib f g h := by
    ext x
    simp only [mul_toDual_apply, add_toDual, TensorProduct.add_tmul, map_add, LinearMap.add_apply]
  zero_mul f := by ext x; simp
  mul_zero f := by ext x; simp

/-- `R`-module structure on `DualAlg R C Δ`. -/
instance instModule : Module R (DualAlg R C Δ) where
  one_smul _ := by ext x; simp
  mul_smul _ _ _ := by ext x; simp [mul_assoc]
  smul_zero _ := by ext x; simp
  smul_add _ _ _ := by ext x; simp
  add_smul _ _ _ := by ext x; simp [add_smul]
  zero_smul _ := by ext x; simp

/-- Left scalar compatibility on `DualAlg R C Δ`. -/
instance instIsScalarTower : IsScalarTower R (DualAlg R C Δ) (DualAlg R C Δ) where
  smul_assoc r f g := by
    change (r • f) * g = r • (f * g)
    ext x
    simp only [mul_toDual_apply, smul_toDual, ← TensorProduct.smul_tmul', map_smul,
      LinearMap.smul_apply]

/-- Right scalar compatibility on `DualAlg R C Δ`. -/
instance instSMulCommClass : SMulCommClass R (DualAlg R C Δ) (DualAlg R C Δ) where
  smul_comm r f g := by
    change r • (f * g) = f * (r • g)
    ext x
    simp [TensorProduct.tmul_smul]

variable (R C Δ) in
/-- Canonical `R`-linear equivalence `DualAlg R C Δ ≃ₗ[R] Module.Dual R C`. -/
def equiv : DualAlg R C Δ ≃ₗ[R] Module.Dual R C where
  toFun := toDual
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem equiv_apply (f : DualAlg R C Δ) : equiv R C Δ f = f.toDual := by rfl

@[simp, grind =] theorem equiv_symm_apply (φ : Module.Dual R C) :
    (equiv R C Δ).symm φ = ⟨φ⟩ := by rfl

private lemma dual_eval_assoc (f g h : Module.Dual R C) (t : (C ⊗[R] C) ⊗[R] C) :
    TensorProduct.dualDistrib R (C ⊗[R] C) C
        (TensorProduct.dualDistrib R C C (f ⊗ₜ[R] g) ⊗ₜ[R] h) t =
      TensorProduct.dualDistrib R C (C ⊗[R] C)
        (f ⊗ₜ[R] TensorProduct.dualDistrib R C C (g ⊗ₜ[R] h))
        (TensorProduct.assoc R C C C t) := by
  refine TensorProduct.inductionOn t (fun ab c ↦ ?_) (fun p q hp hq ↦ ?_)
  · refine TensorProduct.inductionOn ab (fun a b ↦ ?_) (fun u v hu hv ↦ ?_)
    · simp [mul_assoc]
    · simp only [TensorProduct.add_tmul, map_add] at hu hv ⊢
      rw [hu, hv]
  · simp only [map_add] at hp hq ⊢
    rw [hp, hq]

private lemma dual_eval_rTensor (φ : Module.Dual R (C ⊗[R] C)) (h : Module.Dual R C)
    (t : C ⊗[R] C) :
    TensorProduct.dualDistrib R (C ⊗[R] C) C (φ ⊗ₜ[R] h) (Δ.rTensor C t) =
      TensorProduct.dualDistrib R C C ((φ ∘ₗ Δ) ⊗ₜ[R] h) t := by
  refine TensorProduct.inductionOn t (fun x y ↦ by simp) (fun u v hu hv ↦ ?_)
  simp only [map_add] at hu hv ⊢
  rw [hu, hv]

private lemma dual_eval_lTensor (f : Module.Dual R C) (ψ : Module.Dual R (C ⊗[R] C))
    (t : C ⊗[R] C) :
    TensorProduct.dualDistrib R C (C ⊗[R] C) (f ⊗ₜ[R] ψ) (Δ.lTensor C t) =
      TensorProduct.dualDistrib R C C (f ⊗ₜ[R] (ψ ∘ₗ Δ)) t := by
  refine TensorProduct.inductionOn t (fun x y ↦ by simp) (fun u v hu hv ↦ ?_)
  simp only [map_add] at hu hv ⊢
  rw [hu, hv]

/-- If `Δ` is coassociative, then `DualAlg R C Δ` is associative. -/
theorem mul_assoc_of_isCoassociative (hΔ : InfinitesimalBialgebra.IsCoassociativeComul Δ)
    (f g h : DualAlg R C Δ) : (f * g) * h = f * (g * h) := by
  ext c
  have h1 :
      ((f * g) * h).toDual c =
        TensorProduct.dualDistrib R (C ⊗[R] C) C
          (TensorProduct.dualDistrib R C C (f.toDual ⊗ₜ[R] g.toDual) ⊗ₜ[R] h.toDual)
          (Δ.rTensor C (Δ c)) :=
    (dual_eval_rTensor (TensorProduct.dualDistrib R C C (f.toDual ⊗ₜ[R] g.toDual)) h.toDual
      (Δ c)).symm
  have h2 :
      (f * (g * h)).toDual c =
        TensorProduct.dualDistrib R C (C ⊗[R] C)
          (f.toDual ⊗ₜ[R] TensorProduct.dualDistrib R C C (g.toDual ⊗ₜ[R] h.toDual))
          (Δ.lTensor C (Δ c)) :=
    (dual_eval_lTensor f.toDual (TensorProduct.dualDistrib R C C (g.toDual ⊗ₜ[R] h.toDual))
      (Δ c)).symm
  rw [h1, h2, dual_eval_assoc, ← hΔ.apply c]

private lemma dual_eval_left_counit (ε f : Module.Dual R C) (t : C ⊗[R] C) :
    TensorProduct.dualDistrib R C C (ε ⊗ₜ[R] f) t =
      f (TensorProduct.lid R C (ε.rTensor C t)) := by
  refine TensorProduct.inductionOn t (fun a b ↦ ?_) (fun u v hu hv ↦ ?_)
  · simp
  · simp only [map_add] at hu hv ⊢
    rw [hu, hv]

private lemma dual_eval_right_counit (f ε : Module.Dual R C) (t : C ⊗[R] C) :
    TensorProduct.dualDistrib R C C (f ⊗ₜ[R] ε) t =
      f (TensorProduct.rid R C (ε.lTensor C t)) := by
  refine TensorProduct.inductionOn t (fun a b ↦ ?_) (fun u v hu hv ↦ ?_)
  · simp [mul_comm]
  · simp only [map_add] at hu hv ⊢
    rw [hu, hv]

end CommRingDual

section FieldFiniteDim
variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [FiniteDimensional k C]
  {Δ : C →ₗ[k] C ⊗[k] C}

/-- Over a field `k` and finite-dimensional space `C`, `DualAlg k C Δ` is associative iff `Δ`
is coassociative. -/
theorem isCoassociative_iff_mul_assoc :
    InfinitesimalBialgebra.IsCoassociativeComul Δ ↔
      ∀ f g h : DualAlg k C Δ, (f * g) * h = f * (g * h) := by
  refine ⟨fun hΔ ↦ mul_assoc_of_isCoassociative hΔ, fun hassoc ↦ LinearMap.ext fun c ↦ ?_⟩
  let e3 : (C ⊗[k] C) ⊗[k] C →ₗ[k] C ⊗[k] (C ⊗[k] C) := (TensorProduct.assoc k C C C).toLinearMap
  have heval : ∀ Φ : Module.Dual k (C ⊗[k] (C ⊗[k] C)),
      Φ (e3 (Δ.rTensor C (Δ c))) = Φ (Δ.lTensor C (Δ c)) := by
    intro Φ
    have hsurj : Function.Surjective
        (TensorProduct.dualDistrib k C (C ⊗[k] C) ∘ₗ
          (TensorProduct.dualDistrib k C C).lTensor (Module.Dual k C)) := by
      have hcomp :
          TensorProduct.dualDistrib k C (C ⊗[k] C) ∘ₗ
              (TensorProduct.dualDistrib k C C).lTensor (Module.Dual k C) =
            (TensorProduct.dualDistribEquiv k C (C ⊗[k] C)).toLinearMap ∘ₗ
              (TensorProduct.dualDistribEquiv k C C).toLinearMap.lTensor (Module.Dual k C) := by
        simp [TensorProduct.toLinearMap_dualDistribEquiv]
      rw [hcomp]
      exact (TensorProduct.dualDistribEquiv k C (C ⊗[k] C)).surjective.comp
        ((LinearEquiv.lTensor (Module.Dual k C) (TensorProduct.dualDistribEquiv k C C)).surjective)
    obtain ⟨w, hw⟩ := hsurj Φ
    rw [← hw]
    clear hw Φ
    refine TensorProduct.inductionOn w (fun f t ↦ ?_) (fun u v hu hv ↦ ?_)
    · refine TensorProduct.inductionOn t (fun g h ↦ ?_) (fun u v hu hv ↦ ?_)
      · have hfg := congrArg (fun x : DualAlg k C Δ ↦ x.toDual c) (hassoc ⟨f⟩ ⟨g⟩ ⟨h⟩)
        have hL :
            ((⟨f⟩ : DualAlg k C Δ) * ⟨g⟩ * ⟨h⟩).toDual c =
              TensorProduct.dualDistrib k C (C ⊗[k] C)
                (f ⊗ₜ[k] TensorProduct.dualDistrib k C C (g ⊗ₜ[k] h))
                (e3 (Δ.rTensor C (Δ c))) := by
          dsimp only [e3]
          change _ = TensorProduct.dualDistrib k C (C ⊗[k] C)
              (f ⊗ₜ[k] TensorProduct.dualDistrib k C C (g ⊗ₜ[k] h))
              (TensorProduct.assoc k C C C (Δ.rTensor C (Δ c)))
          rw [← dual_eval_assoc f g h (Δ.rTensor C (Δ c))]
          exact (dual_eval_rTensor (TensorProduct.dualDistrib k C C (f ⊗ₜ[k] g)) h (Δ c)).symm
        have hR :
            ((⟨f⟩ : DualAlg k C Δ) * (⟨g⟩ * ⟨h⟩)).toDual c =
              TensorProduct.dualDistrib k C (C ⊗[k] C)
                (f ⊗ₜ[k] TensorProduct.dualDistrib k C C (g ⊗ₜ[k] h)) (Δ.lTensor C (Δ c)) :=
          (dual_eval_lTensor f (TensorProduct.dualDistrib k C C (g ⊗ₜ[k] h)) (Δ c)).symm
        simpa [hL, hR] using hfg
      · simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.tmul_add, map_add,
          LinearMap.add_apply] at hu hv ⊢
        rw [hu, hv]
    · simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply] at hu hv ⊢
      rw [hu, hv]
  exact (Module.evalEquiv k (C ⊗[k] (C ⊗[k] C))).injective
    (LinearMap.ext fun Φ ↦ heval Φ)

/-- Over a field `k` and finite-dimensional space `C`, `DualAlg k C Δ` has a two-sided
multiplicative identity iff `Δ` admits a counit. -/
theorem hasUnit_iff_hasCounit :
    (∃ ε : DualAlg k C Δ, ∀ f : DualAlg k C Δ, ε * f = f ∧ f * ε = f) ↔ HasCounit Δ := by
  constructor
  · rintro ⟨⟨ε⟩, hε⟩
    refine ⟨ε, LinearMap.ext fun c ↦ ?_, LinearMap.ext fun c ↦ ?_⟩
    · refine (Module.evalEquiv k C).injective (LinearMap.ext fun f ↦ ?_)
      have hf := congrArg (fun x : DualAlg k C Δ ↦ x.toDual c) (hε ⟨f⟩).1
      simpa [dual_eval_left_counit] using hf
    · refine (Module.evalEquiv k C).injective (LinearMap.ext fun f ↦ ?_)
      have hf := congrArg (fun x : DualAlg k C Δ ↦ x.toDual c) (hε ⟨f⟩).2
      simpa [dual_eval_right_counit] using hf
  · rintro ⟨ε, hε⟩
    refine ⟨⟨ε⟩, fun f ↦ ⟨?_, ?_⟩⟩
    · ext c
      simp [dual_eval_left_counit, hε.apply_left c]
    · ext c
      simp [dual_eval_right_counit, hε.apply_right c]

end FieldFiniteDim
end DualAlg
end DualAlgebra

section DualComul
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [Module.Finite R A] [Module.Projective R A]

variable (R A) in
/-- Dual comultiplication `Δ* : A* →ₗ[R] A* ⊗[R] A*` induced by multiplication on a finite
projective algebra `A`. -/
noncomputable def dualComul : Module.Dual R A →ₗ[R] Module.Dual R A ⊗[R] Module.Dual R A :=
  (TensorProduct.dualDistribEquiv R A A).symm.toLinearMap ∘ₗ (LinearMap.mul' R A).dualMap

/-- Evaluating `TensorProduct.dualDistrib R A A (dualComul R A φ)` at `a ⊗ₜ b` yields
`φ (a * b)`. -/
@[simp, grind =]
theorem dualDistrib_dualComul_apply (φ : Module.Dual R A) (a b : A) :
    TensorProduct.dualDistrib R A A (dualComul R A φ) (a ⊗ₜ[R] b) = φ (a * b) := by
  have h1 :
      TensorProduct.dualDistrib R A A (dualComul R A φ) =
        (LinearMap.mul' R A).dualMap φ := by
    rw [dualComul, LinearMap.comp_apply, ← TensorProduct.toLinearMap_dualDistribEquiv]
    exact (TensorProduct.dualDistribEquiv R A A).apply_symm_apply _
  rw [h1]
  rfl

section FieldDualComul
variable {k B : Type*} [Field k] [NonUnitalNonAssocRing B] [Module k B] [IsScalarTower k B B]
  [SMulCommClass k B B] [FiniteDimensional k B]

omit [IsScalarTower k B B] [SMulCommClass k B B] [FiniteDimensional k B] in
private lemma dualDistrib_evalEquiv_tmul (u a : B) (t : Module.Dual k B ⊗[k] Module.Dual k B) :
    TensorProduct.dualDistrib k (Module.Dual k B) (Module.Dual k B)
        ((Module.Dual.eval k B u) ⊗ₜ[k] (Module.Dual.eval k B a)) t =
      TensorProduct.dualDistrib k B B t (u ⊗ₜ[k] a) := by
  refine TensorProduct.inductionOn t (fun ψ₁ ψ₂ ↦ by simp) (fun p q hp hq ↦ ?_)
  simp only [map_add, LinearMap.add_apply] at hp hq ⊢
  rw [hp, hq]

private lemma evalEquiv_dualAlg_mul (a b : B) :
    (⟨Module.evalEquiv k B a⟩ : DualAlg k (Module.Dual k B) (dualComul k B)) *
        ⟨Module.evalEquiv k B b⟩ =
      ⟨Module.evalEquiv k B (a * b)⟩ := by
  ext φ
  change TensorProduct.dualDistrib k (Module.Dual k B) (Module.Dual k B)
      ((Module.Dual.eval k B a) ⊗ₜ[k] (Module.Dual.eval k B b)) (dualComul k B φ) =
    φ (a * b)
  rw [dualDistrib_evalEquiv_tmul, dualDistrib_dualComul_apply]

/-- For a finite-dimensional `k`-algebra `B`, `dualComul k B` is coassociative iff `B` is
associative. -/
theorem isCoassociativeComul_dualComul_iff :
    InfinitesimalBialgebra.IsCoassociativeComul (dualComul k B) ↔
      ∀ a b c : B, (a * b) * c = a * (b * c) := by
  rw [DualAlg.isCoassociative_iff_mul_assoc]
  constructor
  · intro hassoc a b c
    refine (Module.evalEquiv k B).injective (LinearMap.ext fun φ ↦ ?_)
    have heval := congrArg (fun x : DualAlg k (Module.Dual k B) (dualComul k B) ↦ x.toDual φ)
      (hassoc ⟨Module.evalEquiv k B a⟩ ⟨Module.evalEquiv k B b⟩ ⟨Module.evalEquiv k B c⟩)
    rw [evalEquiv_dualAlg_mul, evalEquiv_dualAlg_mul, evalEquiv_dualAlg_mul,
      evalEquiv_dualAlg_mul] at heval
    exact heval
  · intro hassoc f g h
    obtain ⟨a, ha⟩ := (Module.evalEquiv k B).surjective f.toDual
    obtain ⟨b, hb⟩ := (Module.evalEquiv k B).surjective g.toDual
    obtain ⟨c, hc⟩ := (Module.evalEquiv k B).surjective h.toDual
    have hf : f = ⟨Module.evalEquiv k B a⟩ := by ext ψ; exact congrArg (fun x ↦ x ψ) ha.symm
    have hg : g = ⟨Module.evalEquiv k B b⟩ := by ext ψ; exact congrArg (fun x ↦ x ψ) hb.symm
    have hh : h = ⟨Module.evalEquiv k B c⟩ := by ext ψ; exact congrArg (fun x ↦ x ψ) hc.symm
    subst hf hg hh
    simp only [evalEquiv_dualAlg_mul, hassoc a b c]

/-- For a finite-dimensional `k`-algebra `B`, `dualComul k B` admits a counit iff `B` has a
two-sided multiplicative identity. -/
theorem hasCounit_dualComul_iff :
    HasCounit (dualComul k B) ↔ ∃ u : B, ∀ a : B, u * a = a ∧ a * u = a := by
  rw [← DualAlg.hasUnit_iff_hasCounit]
  constructor
  · rintro ⟨ε, hε⟩
    obtain ⟨u, hu⟩ := (Module.evalEquiv k B).surjective ε.toDual
    have hεeq : ε = ⟨Module.evalEquiv k B u⟩ := by ext ψ; exact congrArg (fun x ↦ x ψ) hu.symm
    subst hεeq
    refine ⟨u, fun a ↦ ⟨?_, ?_⟩⟩
    · refine (Module.evalEquiv k B).injective ?_
      have hl := congrArg DualAlg.toDual (hε ⟨Module.evalEquiv k B a⟩).1
      simpa only [evalEquiv_dualAlg_mul] using hl
    · refine (Module.evalEquiv k B).injective ?_
      have hr := congrArg DualAlg.toDual (hε ⟨Module.evalEquiv k B a⟩).2
      simpa only [evalEquiv_dualAlg_mul] using hr
  · rintro ⟨u, hu⟩
    refine ⟨⟨Module.evalEquiv k B u⟩, fun f ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨a, ha⟩ := (Module.evalEquiv k B).surjective f.toDual
      have hfeq : f = ⟨Module.evalEquiv k B a⟩ := by ext ψ; exact congrArg (fun x ↦ x ψ) ha.symm
      subst hfeq
      simp only [evalEquiv_dualAlg_mul, (hu a).1]
    · obtain ⟨a, ha⟩ := (Module.evalEquiv k B).surjective f.toDual
      have hfeq : f = ⟨Module.evalEquiv k B a⟩ := by ext ψ; exact congrArg (fun x ↦ x ψ) ha.symm
      subst hfeq
      simp only [evalEquiv_dualAlg_mul, (hu a).2]

end FieldDualComul
end DualComul

end Coalgebra

/-! ### 3. Non-counital and self-distributive bialgebras -/

namespace Bialgebra

section Definitions
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- A (possibly non-unital, non-associative, non-counital) bialgebra `(A, Δ)` consists of a
coassociative comultiplication `Δ : A →ₗ[R] A ⊗[R] A` which is a non-unital `R`-algebra
homomorphism into `A ⊗[R] A`. -/
def IsNonCounitalBialgebra (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  InfinitesimalBialgebra.IsCoassociativeComul Δ ∧ ∀ a b : A, Δ (a * b) = Δ a * Δ b

/-- Definitional unfolding of `PaperLib.Bialgebra.IsNonCounitalBialgebra`. -/
theorem isNonCounitalBialgebra_def (Δ : A →ₗ[R] A ⊗[R] A) :
    IsNonCounitalBialgebra Δ =
      (InfinitesimalBialgebra.IsCoassociativeComul Δ ∧ ∀ a b : A, Δ (a * b) = Δ a * Δ b) := by
  rfl

/-- Equational characterization of `PaperLib.Bialgebra.IsNonCounitalBialgebra`. -/
@[grind =]
theorem isNonCounitalBialgebra_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsNonCounitalBialgebra Δ ↔
      InfinitesimalBialgebra.IsCoassociativeComul Δ ∧ ∀ a b : A, Δ (a * b) = Δ a * Δ b := by
  exact Iff.rfl

/-- Bundles the comultiplication of a `IsNonCounitalBialgebra` as a `NonUnitalAlgHom`. -/
def IsNonCounitalBialgebra.toNonUnitalAlgHom {Δ : A →ₗ[R] A ⊗[R] A}
    (h : IsNonCounitalBialgebra Δ) : A →ₙₐ[R] A ⊗[R] A where
  toFun := Δ
  map_smul' := Δ.map_smul
  map_zero' := Δ.map_zero
  map_add' := Δ.map_add
  map_mul' := h.2

/-- Underlying `R`-linear map `u ⊗ₜ v ↦ (a * u) * (b * v)` appearing in the bialgebra
self-distributivity identity `(a * b) * c = ∑ (a * c⁽¹⁾) * (b * c⁽²⁾)`. -/
def sdMulMap (a b : A) : A ⊗[R] A →ₗ[R] A :=
  LinearMap.mul' R A ∘ₗ TensorProduct.map (LinearMap.mul R A a) (LinearMap.mul R A b)

/-- Definitional unfolding of `PaperLib.Bialgebra.sdMulMap`. -/
theorem sdMulMap_def (a b : A) :
    sdMulMap (R := R) a b =
      LinearMap.mul' R A ∘ₗ TensorProduct.map (LinearMap.mul R A a) (LinearMap.mul R A b) := by
  rfl

/-- Evaluating `PaperLib.Bialgebra.sdMulMap` on a pure tensor `u ⊗ₜ[R] v` yields
`(a * u) * (b * v)`. -/
@[simp, grind =]
theorem sdMulMap_tmul (a b u v : A) :
    sdMulMap (R := R) a b (u ⊗ₜ[R] v) = (a * u) * (b * v) := by rfl

@[simp] theorem sdMulMap_zero_left (b : A) : sdMulMap (R := R) 0 b = 0 :=
  TensorProduct.ext' fun _ _ ↦ by simp

@[simp] theorem sdMulMap_zero_right (a : A) : sdMulMap (R := R) a 0 = 0 :=
  TensorProduct.ext' fun _ _ ↦ by simp

theorem sdMulMap_add_left (a₁ a₂ b : A) :
    sdMulMap (R := R) (a₁ + a₂) b = sdMulMap (R := R) a₁ b + sdMulMap (R := R) a₂ b :=
  TensorProduct.ext' fun _ _ ↦ by simp [add_mul]

theorem sdMulMap_add_right (a b₁ b₂ : A) :
    sdMulMap (R := R) a (b₁ + b₂) = sdMulMap (R := R) a b₁ + sdMulMap (R := R) a b₂ :=
  TensorProduct.ext' fun _ _ ↦ by simp [add_mul, mul_add]

theorem sdMulMap_smul_left (r : R) (a b : A) :
    sdMulMap (R := R) (r • a) b = r • sdMulMap (R := R) a b :=
  TensorProduct.ext' fun _ _ ↦ by simp [smul_mul_assoc]

theorem sdMulMap_smul_right (r : R) (a b : A) :
    sdMulMap (R := R) a (r • b) = r • sdMulMap (R := R) a b :=
  TensorProduct.ext' fun _ _ ↦ by simp [smul_mul_assoc, mul_smul_comm]

/-- A non-counital bialgebra `(A, Δ)` is self-distributive if
`(a * b) * c = sdMulMap a b (Δ c)` for all `a, b, c : A`. -/
def IsSelfDistributiveBialgebra (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  IsNonCounitalBialgebra Δ ∧ ∀ a b c : A, (a * b) * c = sdMulMap (R := R) a b (Δ c)

/-- Definitional unfolding of `PaperLib.Bialgebra.IsSelfDistributiveBialgebra`. -/
theorem isSelfDistributiveBialgebra_def (Δ : A →ₗ[R] A ⊗[R] A) :
    IsSelfDistributiveBialgebra Δ =
      (IsNonCounitalBialgebra Δ ∧ ∀ a b c : A, (a * b) * c = sdMulMap (R := R) a b (Δ c)) := by
  rfl

/-- Equational characterization of `PaperLib.Bialgebra.IsSelfDistributiveBialgebra`. -/
@[grind =]
theorem isSelfDistributiveBialgebra_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsSelfDistributiveBialgebra Δ ↔
      IsNonCounitalBialgebra Δ ∧ ∀ a b c : A, (a * b) * c = sdMulMap (R := R) a b (Δ c) := by
  exact Iff.rfl

/-- For the zero comultiplication `Δ = 0`, self-distributive bialgebra holds iff `(a * b) * c = 0`
for all `a, b, c : A`. -/
theorem isSelfDistributiveBialgebra_zero_iff :
    IsSelfDistributiveBialgebra (0 : A →ₗ[R] A ⊗[R] A) ↔
      ∀ a b c : A, (a * b) * c = 0 := by
  simp [IsSelfDistributiveBialgebra, IsNonCounitalBialgebra]

end Definitions

section BasisAndTransport
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

private lemma forall_mul_eq_of_basis {ι : Type*} (b : Module.Basis ι R A)
    (Δ : A →ₗ[R] A ⊗[R] A) (h : ∀ i j : ι, Δ (b i * b j) = Δ (b i) * Δ (b j)) :
    ∀ x y : A, Δ (x * y) = Δ x * Δ y := by
  have h1 : ∀ i : ι, ∀ y : A, Δ (b i * y) = Δ (b i) * Δ y := fun i ↦ by
    have hmap : Δ ∘ₗ LinearMap.mul R A (b i) =
        LinearMap.mul R (A ⊗[R] A) (Δ (b i)) ∘ₗ Δ :=
      b.ext fun j ↦ h i j
    exact LinearMap.congr_fun hmap
  intro x y
  have hmap : Δ ∘ₗ (LinearMap.mul R A).flip y =
      (LinearMap.mul R (A ⊗[R] A)).flip (Δ y) ∘ₗ Δ :=
    b.ext fun i ↦ h1 i y
  exact LinearMap.congr_fun hmap x

/-- Checking multiplicativity of `Δ` on a basis suffices for `IsNonCounitalBialgebra Δ`. -/
theorem isNonCounitalBialgebra_iff_basis {ι : Type*} (b : Module.Basis ι R A)
    (Δ : A →ₗ[R] A ⊗[R] A) :
    IsNonCounitalBialgebra Δ ↔
      InfinitesimalBialgebra.IsCoassociativeComul Δ ∧
        ∀ i j : ι, Δ (b i * b j) = Δ (b i) * Δ (b j) :=
  ⟨fun ⟨hc, hm⟩ ↦ ⟨hc, fun i j ↦ hm (b i) (b j)⟩,
    fun ⟨hc, hb⟩ ↦ ⟨hc, forall_mul_eq_of_basis b Δ hb⟩⟩

/-- Checking self-distributivity on all triples of basis elements suffices for
`IsSelfDistributiveBialgebra Δ`. -/
theorem isSelfDistributiveBialgebra_iff_basis {ι : Type*} (b : Module.Basis ι R A)
    (Δ : A →ₗ[R] A ⊗[R] A) :
    IsSelfDistributiveBialgebra Δ ↔
      InfinitesimalBialgebra.IsCoassociativeComul Δ ∧
        (∀ i j : ι, Δ (b i * b j) = Δ (b i) * Δ (b j)) ∧
        (∀ i j k : ι, (b i * b j) * b k = sdMulMap (R := R) (b i) (b j) (Δ (b k))) := by
  constructor
  · rintro ⟨⟨hc, hm⟩, hsd⟩
    exact ⟨hc, fun i j ↦ hm (b i) (b j), fun i j k ↦ hsd (b i) (b j) (b k)⟩
  · rintro ⟨hc, hm, hsd⟩
    refine ⟨⟨hc, forall_mul_eq_of_basis b Δ hm⟩, fun x y z ↦ ?_⟩
    have hzk : ∀ i j : ι, ∀ c : A, (b i * b j) * c = sdMulMap (R := R) (b i) (b j) (Δ c) :=
      fun i j ↦ LinearMap.congr_fun
        (b.ext fun k ↦ hsd i j k :
          LinearMap.mul R A (b i * b j) = sdMulMap (R := R) (b i) (b j) ∘ₗ Δ)
    have hyk : ∀ i : ι, ∀ y' c : A, (b i * y') * c = sdMulMap (R := R) (b i) y' (Δ c) :=
      fun i y' c ↦ LinearMap.congr_fun (b.ext fun j ↦ hzk i j c :
        (LinearMap.mul R A).flip c ∘ₗ LinearMap.mul R A (b i) =
          { toFun := fun w ↦ sdMulMap (R := R) (b i) w (Δ c)
            map_add' := fun u v ↦ by rw [sdMulMap_add_right, LinearMap.add_apply]
            map_smul' := fun r u ↦ by
              rw [sdMulMap_smul_right, LinearMap.smul_apply, RingHom.id_apply] }) y'
    have hxk : (LinearMap.mul R A).flip z ∘ₗ (LinearMap.mul R A).flip y =
        { toFun := fun w ↦ sdMulMap (R := R) w y (Δ z)
          map_add' := fun u v ↦ by rw [sdMulMap_add_left, LinearMap.add_apply]
          map_smul' := fun r u ↦ by
            rw [sdMulMap_smul_left, LinearMap.smul_apply, RingHom.id_apply] } :=
      b.ext fun i ↦ hyk i y z
    exact LinearMap.congr_fun hxk x

private lemma isSelfDistributiveBialgebra_map {X Y : Type*}
    [NonUnitalNonAssocRing X] [Module R X] [IsScalarTower R X X] [SMulCommClass R X X]
    [NonUnitalNonAssocRing Y] [Module R Y] [IsScalarTower R Y Y] [SMulCommClass R Y Y]
    (e : X ≃ₙₐ[R] Y) {δ₁ : X →ₗ[R] X ⊗[R] X} {δ₂ : Y →ₗ[R] Y ⊗[R] Y}
    (he : TensorProduct.map (_root_.NonAssocAlgebra.toLinearEquiv e).toLinearMap
        (_root_.NonAssocAlgebra.toLinearEquiv e).toLinearMap ∘ₗ δ₁ =
      δ₂ ∘ₗ (_root_.NonAssocAlgebra.toLinearEquiv e).toLinearMap)
    (h1 : IsSelfDistributiveBialgebra δ₁) :
    IsSelfDistributiveBialgebra δ₂ := by
  let φ : X ≃ₗ[R] Y := _root_.NonAssocAlgebra.toLinearEquiv e
  rcases h1 with ⟨⟨hca, hmul⟩, hsd⟩
  have hcomm : ∀ y : Y, δ₂ y = TensorProduct.map φ.toLinearMap φ.toLinearMap (δ₁ (φ.symm y)) :=
    fun y ↦ by
      have hy := LinearMap.congr_fun he (φ.symm y)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hy
      change (TensorProduct.map φ.toLinearMap φ.toLinearMap) (δ₁ (φ.symm y)) = δ₂ (φ (φ.symm y))
        at hy
      rw [φ.apply_symm_apply] at hy
      exact hy.symm
  have map_tprod : ∀ t₁ t₂ : X ⊗[R] X,
      TensorProduct.map φ.toLinearMap φ.toLinearMap (t₁ * t₂) =
        TensorProduct.map φ.toLinearMap φ.toLinearMap t₁ *
          TensorProduct.map φ.toLinearMap φ.toLinearMap t₂ := fun t₁ t₂ ↦ by
    refine TensorProduct.inductionOn t₁ (fun a b ↦ ?_) (fun u v hu hv ↦ ?_)
    · refine TensorProduct.inductionOn t₂ (fun c d ↦ ?_) (fun u v hu hv ↦ ?_)
      · simp [φ, Algebra.TensorProduct.tmul_mul_tmul, map_mul]
      · simp only [mul_add, map_add] at hu hv ⊢
        rw [hu, hv]
    · simp only [add_mul, map_add] at hu hv ⊢
      rw [hu, hv]
  have map_sd : ∀ (a b : X) (t : X ⊗[R] X),
      φ (sdMulMap (R := R) a b t) =
        sdMulMap (R := R) (φ a) (φ b) (TensorProduct.map φ.toLinearMap φ.toLinearMap t) :=
    fun a b t ↦ by
      refine TensorProduct.inductionOn t (fun u v ↦ ?_) (fun u v hu hv ↦ ?_)
      · simp [φ, map_mul]
      · simp only [map_add] at hu hv ⊢
        rw [hu, hv]
  refine ⟨⟨LinearMap.ext fun y ↦ ?_, fun a b ↦ ?_⟩, fun a b c ↦ ?_⟩
  · have hassoc_comm :
        (TensorProduct.assoc R Y Y Y).toLinearMap ∘ₗ
            TensorProduct.map (TensorProduct.map φ.toLinearMap φ.toLinearMap) φ.toLinearMap =
          TensorProduct.map φ.toLinearMap (TensorProduct.map φ.toLinearMap φ.toLinearMap) ∘ₗ
            (TensorProduct.assoc R X X X).toLinearMap :=
      TensorProduct.ext_threefold fun u v w ↦ rfl
    have hr : δ₂.rTensor Y (δ₂ y) =
        TensorProduct.map (TensorProduct.map φ.toLinearMap φ.toLinearMap) φ.toLinearMap
          (δ₁.rTensor X (δ₁ (φ.symm y))) := by
      rw [hcomm y]
      refine TensorProduct.inductionOn (δ₁ (φ.symm y)) (fun u v ↦ ?_) (fun p q hp hq ↦ ?_)
      · simp [hcomm (φ u), φ.symm_apply_apply]
      · simp only [map_add] at hp hq ⊢
        rw [hp, hq]
    have hl : δ₂.lTensor Y (δ₂ y) =
        TensorProduct.map φ.toLinearMap (TensorProduct.map φ.toLinearMap φ.toLinearMap)
          (δ₁.lTensor X (δ₁ (φ.symm y))) := by
      rw [hcomm y]
      refine TensorProduct.inductionOn (δ₁ (φ.symm y)) (fun u v ↦ ?_) (fun p q hp hq ↦ ?_)
      · simp [hcomm (φ v), φ.symm_apply_apply]
      · simp only [map_add] at hp hq ⊢
        rw [hp, hq]
    calc
      ((TensorProduct.assoc R Y Y Y).toLinearMap ∘ₗ δ₂.rTensor Y ∘ₗ δ₂) y
          = ((TensorProduct.assoc R Y Y Y).toLinearMap ∘ₗ
              TensorProduct.map (TensorProduct.map φ.toLinearMap φ.toLinearMap) φ.toLinearMap)
              (δ₁.rTensor X (δ₁ (φ.symm y))) := by
            simp only [LinearMap.comp_apply, hr]
      _ = (TensorProduct.map φ.toLinearMap (TensorProduct.map φ.toLinearMap φ.toLinearMap) ∘ₗ
              (TensorProduct.assoc R X X X).toLinearMap) (δ₁.rTensor X (δ₁ (φ.symm y))) := by
            rw [hassoc_comm]
      _ = (δ₂.lTensor Y ∘ₗ δ₂) y := by
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hca.apply (φ.symm y), hl]
  · rw [hcomm (a * b), hcomm a, hcomm b, ← map_tprod]
    have hsym : φ.symm (a * b) = φ.symm a * φ.symm b := map_mul e.symm a b
    rw [hsym, hmul]
  · have hlhs : (a * b) * c = φ ((φ.symm a * φ.symm b) * φ.symm c) := by
      simp [φ, map_mul]
    rw [hlhs, hsd, map_sd]
    have ha : φ (φ.symm a) = a := φ.apply_symm_apply a
    have hb : φ (φ.symm b) = b := φ.apply_symm_apply b
    rw [ha, hb, ← hcomm c]

variable {B : Type*} [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B]
  [SMulCommClass R B B]

/-- Transport of `IsNonCounitalBialgebra` and `IsSelfDistributiveBialgebra` along a non-unital
algebra equivalence `e : A ≃ₙₐ[R] B`. -/
theorem isSelfDistributiveBialgebra_congr (e : A ≃ₙₐ[R] B) {Δ₁ : A →ₗ[R] A ⊗[R] A}
    {Δ₂ : B →ₗ[R] B ⊗[R] B}
    (hΔ : TensorProduct.map (_root_.NonAssocAlgebra.toLinearEquiv e).toLinearMap
        (_root_.NonAssocAlgebra.toLinearEquiv e).toLinearMap ∘ₗ Δ₁ =
      Δ₂ ∘ₗ (_root_.NonAssocAlgebra.toLinearEquiv e).toLinearMap) :
    IsSelfDistributiveBialgebra Δ₁ ↔ IsSelfDistributiveBialgebra Δ₂ := by
  have he : _root_.NonAssocAlgebra.toLinearEquiv e.symm =
      (_root_.NonAssocAlgebra.toLinearEquiv e).symm := rfl
  exact ⟨isSelfDistributiveBialgebra_map e hΔ,
    isSelfDistributiveBialgebra_map e.symm
      (he ▸ Coalgebra.tensorMap_comp_symm_eq (_root_.NonAssocAlgebra.toLinearEquiv e) hΔ)⟩

end BasisAndTransport

section Witnesses

/-- Positive witness: the zero-multiplication two-dimensional `ℚ`-algebra with `Δ = 0` is a
nontrivial non-counital self-distributive bialgebra. -/
theorem exists_nontrivial_selfDistributiveBialgebra_zero :
    ∃ (M : TwoDimAlgebra.StructMatrix ℚ) (Δ : M.Alg →ₗ[ℚ] M.Alg ⊗[ℚ] M.Alg),
      Nontrivial M.Alg ∧ IsSelfDistributiveBialgebra Δ ∧ ¬ Coalgebra.HasCounit Δ := by
  refine ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, 0, inferInstance,
    isSelfDistributiveBialgebra_zero_iff.mpr fun a b c ↦ ?_, ?_⟩
  · ext <;> simp
  · rintro ⟨ε, hε⟩
    have h1 := hε.apply_left (⟨0, 0, 0, 0, 0, 0, 0, 0⟩ : TwoDimAlgebra.StructMatrix ℚ).e₁
    simp [TwoDimAlgebra.StructMatrix.Alg.ext_iff] at h1

/-- Positive and negative bialgebra witnesses on `ℚ`: the left-unit insertion map `q ↦ 1 ⊗ₜ q`
defines a self-distributive bialgebra, whereas the zero comultiplication does not. -/
theorem isSelfDistributiveBialgebra_rat_id :
    IsSelfDistributiveBialgebra
        ((TensorProduct.mk ℚ ℚ ℚ 1).comp LinearMap.id) ∧
      ¬ IsSelfDistributiveBialgebra (0 : ℚ →ₗ[ℚ] ℚ ⊗[ℚ] ℚ) := by
  constructor
  · refine ⟨⟨LinearMap.ext fun q ↦ by simp, fun a b ↦ ?_⟩, fun a b c ↦ ?_⟩
    · simp
    · simp [sdMulMap_tmul, mul_assoc]
  · rw [isSelfDistributiveBialgebra_zero_iff]
    intro h
    have h1 := h 1 1 1
    simp at h1

end Witnesses

end Bialgebra

end PaperLib
