/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Filtration.CompletePullback
public import PaperLib.RingTheory.TwoSidedIdeal.Mul
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
public import TauCeti.Algebra.Coalgebra.Subcomodule.Quotient

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Descending Comodule Filtrations, Noncommutative Ideal Powers, and Augmentation Duality

General Layer 3 infrastructure for $\mathbb{Z}$-indexed descending filtrations on right comodules
over a bialgebra, their surjective quotient towers and completion bridges, exact-sequence induction
along comodule filtrations with trivial associated graded coaction, noncommutative two-sided
ideal-adic filtrations $I^n M$, and the convolution-dual augmentation ideal characterization of
trivial coactions over a field.

## Main declarations

* `Submodule.DescendingFiltration.{quotientTower,completionEquivLim,equivQuotientTowerLim}`,
  `grToQuotientSucc`, `grToQuotientSucc_injective`, `exact_grToQuotientSucc_transition`,
  `transition_succ_surjective`, `isComplete_of_step_eq_bot`: quotient tower bridge, completion
  isomorphism, associated graded short exact sequences, and finite-termination completeness.
* `Submodule.DescendingFiltration.{IsComoduleFiltration,HasTrivialGradedCoaction,stepSubcomodule}`,
  `transitionComodHom`, `grToQuotientSuccComodHom`, `comodule_filtration_induction`,
  `comodule_filtration_induction_of_isComplete`: comodule filtration predicates, induced comodule
  short exact sequences, and inductive/completeness propagation.
* `Submodule.DescendingFiltration.{ofTwoSidedIdealPow,ofTwoSidedIdealPow_step_nat}`,
  `ofTwoSidedIdealPow_step_zero`, `isNonnegative_ofTwoSidedIdealPow`,
  `smul_mem_ofTwoSidedIdealPow_step`, `isFilteredHom_lsmul_ofTwoSidedIdealPow`,
  `smul_mem_ofTwoSidedIdealPow_succ`, `smul_gr_eq_zero_of_mem_twoSidedIdeal`: noncommutative
  two-sided ideal power filtration over an arbitrary associative `k`-algebra.
* `Coalgebra.{convAugIdeal,mem_convAugIdeal}`,
  `Coalgebra.convolutionAction_eq_zero_of_coact_eq_tmul_one`,
  `Coalgebra.coact_eq_tmul_one_iff_forall_convAugIdeal`,
  `Submodule.DescendingFiltration.hasTrivialGradedCoaction_iff_forall_convAugIdeal`: convolution
  augmentation ideal and its exact field equivalence with trivial coaction.
* `Submodule.DescendingFiltration.noncomm_zmodTwo_twoSidedIdealPow_witness`: concrete nontrivial
  noncommutative `ZMod 2`-algebra witness separating complete and non-complete two-sided `I`-adic
  filtrations.
-/

public section

open CategoryTheory Opposite
open scoped TensorProduct

universe u v

/-! ### Quotient tower bridge and exact-sequence comodule filtration induction -/

namespace Submodule.DescendingFiltration

section TowerBridge
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- The quotient tower `M ⧸ F^0 M ← M ⧸ F^1 M ← ⋯` as a `TauCeti.ModuleTower`. -/
abbrev quotientTower (F : DescendingFiltration R M) : TauCeti.ModuleTower.{v} R where
  obj n := ModuleCat.of R (M ⧸ F.step n.unop)
  map f := ModuleCat.ofHom (Submodule.factor (F.antitone (Int.ofNat_le.mpr (leOfHom f.unop))))
  map_id _ := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ rfl))
  map_comp _ _ := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ rfl))

@[grind =] theorem quotientTower_transition_mk (F : DescendingFiltration R M) (n : ℕ)
    (m : M) : F.quotientTower.transition n (Submodule.Quotient.mk m) = Submodule.Quotient.mk m := by
  rw [TauCeti.ModuleTower.transition_def]; rfl

@[simp, grind =] theorem quotientTower_transitionOfLE_mk (F : DescendingFiltration R M) {k n : ℕ}
    (h : k ≤ n) (m : M) :
    F.quotientTower.transitionOfLE h (Submodule.Quotient.mk m) = Submodule.Quotient.mk m := by
  rw [TauCeti.ModuleTower.transitionOfLE_def]; rfl

/-- Every transition map of `F.quotientTower` is surjective. -/
theorem quotientTower_transition_surjective (F : DescendingFiltration R M) (n : ℕ) :
    Function.Surjective (F.quotientTower.transition n) := fun q ↦ by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨Submodule.Quotient.mk m, F.quotientTower_transition_mk n m⟩

/-- `F.quotientTower` satisfies the Mittag--Leffler condition and has vanishing `lim¹`. -/
theorem subsingleton_quotientTower_limOne (F : DescendingFiltration R M) :
    Subsingleton F.quotientTower.limOne :=
  F.quotientTower.subsingleton_limOne_of_isMittagLeffler
    (F.quotientTower.isMittagLeffler_of_surjective F.quotientTower_transition_surjective)

/-- Canonical `R`-linear equivalence identifying `F.Completion` with `F.quotientTower.lim`. -/
noncomputable def completionEquivLim (F : DescendingFiltration R M) :
    F.Completion ≃ₗ[R] F.quotientTower.lim where
  toFun x := ⟨fun n ↦ F.eval n x, F.quotientTower.mem_lim.mpr fun n ↦ by
    have htr := F.transition_eval (Nat.le_succ n) x
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (F.eval (n + 1) x)
    rw [← hm, transition_mk] at htr; rw [← hm, ← htr, quotientTower_transition_mk]⟩
  map_add' x y := F.quotientTower.lim_ext fun n ↦ by
    rw [F.quotientTower.limπ_apply, F.quotientTower.limπ_apply]; exact map_add (F.eval n) x y
  map_smul' r x := F.quotientTower.lim_ext fun n ↦ by
    rw [F.quotientTower.limπ_apply, F.quotientTower.limπ_apply]; exact map_smul (F.eval n) r x
  invFun y := ⟨fun n ↦ F.quotientTower.limπ n y, (F.mem_completionSubmodule_iff _).mpr
    fun m n hmn ↦ by
      have htr := F.quotientTower.transitionOfLE_coe_lim y hmn
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (F.quotientTower.limπ n y)
      rw [TauCeti.ModuleTower.limπ_apply] at ha; rw [← ha, quotientTower_transitionOfLE_mk] at htr
      rw [TauCeti.ModuleTower.limπ_apply, TauCeti.ModuleTower.limπ_apply, ← ha, ← htr,
        transition_mk]⟩
  left_inv x := F.completion_ext fun n ↦ by rw [F.eval_apply]; exact F.quotientTower.limπ_apply n _
  right_inv y := F.quotientTower.lim_ext fun n ↦ by
    rw [TauCeti.ModuleTower.limπ_apply]; exact F.eval_apply n _

theorem completionEquivLim_def (F : DescendingFiltration R M) (x : F.Completion) :
    (F.completionEquivLim x).1 = fun n ↦ F.eval n x := (rfl)

@[simp, grind =] theorem limπ_completionEquivLim (F : DescendingFiltration R M) (n : ℕ)
    (x : F.Completion) : F.quotientTower.limπ n (F.completionEquivLim x) = F.eval n x := by
  rw [F.quotientTower.limπ_apply]; rfl

@[simp, grind =] theorem coe_completionEquivLim_symm_apply (F : DescendingFiltration R M) (n : ℕ)
    (y : F.quotientTower.lim) :
    (F.completionEquivLim.symm y).1 n = F.quotientTower.limπ n y := (rfl)

@[grind =] theorem eval_completionEquivLim_symm (F : DescendingFiltration R M) (n : ℕ)
    (y : F.quotientTower.lim) :
    F.eval n (F.completionEquivLim.symm y) = F.quotientTower.limπ n y := by
  rw [F.eval_apply]; rfl

/-- For a complete descending filtration `F`, `M ≃ₗ[R] F.quotientTower.lim`. -/
noncomputable def equivQuotientTowerLim {F : DescendingFiltration R M} (hF : F.IsComplete) :
    M ≃ₗ[R] F.quotientTower.lim :=
  (LinearEquiv.ofBijective F.toCompletion (F.isComplete_iff.mp hF)).trans F.completionEquivLim

theorem equivQuotientTowerLim_def {F : DescendingFiltration R M} (hF : F.IsComplete) :
    F.equivQuotientTowerLim hF =
      (LinearEquiv.ofBijective F.toCompletion (F.isComplete_iff.mp hF)).trans
        F.completionEquivLim := (rfl)

@[simp, grind =] theorem limπ_equivQuotientTowerLim {F : DescendingFiltration R M}
    (hF : F.IsComplete) (n : ℕ) (m : M) :
    F.quotientTower.limπ n (F.equivQuotientTowerLim hF m) = Submodule.Quotient.mk m := by
  rw [equivQuotientTowerLim, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
    limπ_completionEquivLim, eval_toCompletion]

/-- Canonical injection `F.gr n →ₗ[R] (M ⧸ F.step (n + 1))`. -/
def grToQuotientSucc (F : DescendingFiltration R M) (n : ℕ) :
    F.gr n →ₗ[R] (M ⧸ F.step (n + 1)) :=
  Submodule.liftQ (F.grSubmodule n) ((F.step (n + 1)).mkQ ∘ₗ (F.step n).subtype) fun x hx ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]; exact (F.mem_grSubmodule_iff n x).mp hx

theorem grToQuotientSucc_def (F : DescendingFiltration R M) (n : ℕ) :
    F.grToQuotientSucc n =
      Submodule.liftQ (F.grSubmodule n) ((F.step (n + 1)).mkQ ∘ₗ (F.step n).subtype)
        (fun x hx ↦ by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]; exact (F.mem_grSubmodule_iff n x).mp hx) := (rfl)

@[simp, grind =] theorem grToQuotientSucc_grMk (F : DescendingFiltration R M) (n : ℕ)
    (x : F.step n) : F.grToQuotientSucc n (F.grMk n x) = Submodule.Quotient.mk x.1 := by
  rw [grToQuotientSucc, F.grMk_def]; rfl

/-- `F.grToQuotientSucc n` is injective. -/
theorem grToQuotientSucc_injective (F : DescendingFiltration R M) (n : ℕ) :
    Function.Injective (F.grToQuotientSucc n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro q hq
  obtain ⟨x, rfl⟩ := F.grMk_surjective n q
  rw [grToQuotientSucc_grMk, Submodule.Quotient.mk_eq_zero] at hq
  exact (F.grMk_eq_zero_iff n x).mpr hq

/-- Short exact sequence `0 → F.gr n → M ⧸ F.step (n + 1) → M ⧸ F.step n → 0`. -/
theorem exact_grToQuotientSucc_transition (F : DescendingFiltration R M) (n : ℕ) :
    Function.Exact (F.grToQuotientSucc n) (F.transition (Nat.le_succ n)) :=
  Function.Exact.of_comp_of_mem_range (by
    ext x; obtain ⟨y, rfl⟩ := F.grMk_surjective n x
    simp only [Function.comp_apply, Pi.zero_apply, grToQuotientSucc_grMk, transition_mk,
      Submodule.Quotient.mk_eq_zero]; exact y.2) fun q hq ↦ by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [transition_mk, Submodule.Quotient.mk_eq_zero] at hq
    exact ⟨F.grMk n ⟨m, hq⟩, grToQuotientSucc_grMk F n ⟨m, hq⟩⟩

/-- The quotient transition map `F.transition (Nat.le_succ n)` is surjective. -/
theorem transition_succ_surjective (F : DescendingFiltration R M) (n : ℕ) :
    Function.Surjective (F.transition (Nat.le_succ n)) := fun q ↦ by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨Submodule.Quotient.mk m, F.transition_mk (Nat.le_succ n) m⟩

/-- Any descending filtration that vanishes at some finite step `N : ℕ` is complete. -/
theorem isComplete_of_step_eq_bot {F : DescendingFiltration R M} {N : ℕ} (hN : F.step N = ⊥) :
    F.IsComplete := by
  rw [isComplete_iff]
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · have h := congrArg (F.eval N) hxy
    rw [eval_toCompletion, eval_toCompletion, Submodule.Quotient.eq, hN, Submodule.mem_bot] at h
    exact sub_eq_zero.mp h
  · obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (F.eval N z)
    refine ⟨m, F.completion_ext fun n ↦ ?_⟩
    rw [eval_toCompletion]
    rcases le_total n N with hle | hle
    · have htr := F.transition_eval hle z
      rw [← hm, transition_mk] at htr; exact htr
    · obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (F.eval n z)
      have htr := F.transition_eval hle z
      rw [← ha, transition_mk, ← hm, Submodule.Quotient.eq, hN, Submodule.mem_bot] at htr
      rw [← ha, sub_eq_zero.mp htr]

end TowerBridge

section ComodulePredicates
variable {R : Type u} (C : Type*) {M : Type v}
variable [CommRing R] [Semiring C] [Bialgebra R C] [AddCommGroup M] [Module R M]
variable [TauCeti.Comodule R C M]

/-- A descending filtration `F` on `M` is a *comodule filtration* if every `F.step n` (`n : ℕ`) is
a right `C`-subcomodule. -/
def IsComoduleFiltration (F : DescendingFiltration R M) : Prop :=
  ∀ (n : ℕ) ⦃m : M⦄, m ∈ F.step n →
    TauCeti.Comodule.coact (R := R) (C := C) (M := M) m ∈
      LinearMap.range (TensorProduct.map (F.step n).subtype (LinearMap.id : C →ₗ[R] C))

/-- A comodule filtration has *trivial graded coaction* if on every `m ∈ F.step n`, the quotient
coaction on `M ⧸ F.step (n + 1)` acts trivially (`mk m ↦ mk m ⊗ 1`). -/
def HasTrivialGradedCoaction (F : DescendingFiltration R M) : Prop :=
  ∀ (n : ℕ) ⦃m : M⦄, m ∈ F.step n →
    TensorProduct.map (F.step (n + 1)).mkQ (LinearMap.id : C →ₗ[R] C)
      (TauCeti.Comodule.coact (R := R) (C := C) (M := M) m) =
      (F.step (n + 1)).mkQ m ⊗ₜ[R] (1 : C)

end ComodulePredicates

section ComoduleInduction
variable {R : Type u} {C : Type*} {M : Type v}
variable [CommRing R] [Semiring C] [Bialgebra R C] [AddCommGroup M] [Module R M]
variable [TauCeti.Comodule R C M]

theorem isComoduleFiltration_def (F : DescendingFiltration R M) :
    F.IsComoduleFiltration C = (∀ (n : ℕ) ⦃m : M⦄, m ∈ F.step n →
      TauCeti.Comodule.coact (R := R) (C := C) (M := M) m ∈
        LinearMap.range (TensorProduct.map (F.step n).subtype (LinearMap.id : C →ₗ[R] C))) := (rfl)

@[simp, grind =] theorem isComoduleFiltration_iff (F : DescendingFiltration R M) :
    F.IsComoduleFiltration C ↔ ∀ (n : ℕ) ⦃m : M⦄, m ∈ F.step n →
      TauCeti.Comodule.coact (R := R) (C := C) (M := M) m ∈
        LinearMap.range (TensorProduct.map (F.step n).subtype (LinearMap.id : C →ₗ[R] C)) :=
  Iff.rfl

/-- The `n`-th filtration step bundled as a `TauCeti.Subcomodule R C M`. -/
abbrev stepSubcomodule {F : DescendingFiltration R M} (hF : F.IsComoduleFiltration C) (n : ℕ) :
    TauCeti.Subcomodule R C M := ⟨F.step n, (F.isComoduleFiltration_iff (C := C)).mp hF n⟩

theorem hasTrivialGradedCoaction_def (F : DescendingFiltration R M) :
    F.HasTrivialGradedCoaction C = (∀ (n : ℕ) ⦃m : M⦄, m ∈ F.step n →
      TensorProduct.map (F.step (n + 1)).mkQ (LinearMap.id : C →ₗ[R] C)
        (TauCeti.Comodule.coact (R := R) (C := C) (M := M) m) =
        (F.step (n + 1)).mkQ m ⊗ₜ[R] (1 : C)) := (rfl)

@[simp, grind =] theorem hasTrivialGradedCoaction_iff (F : DescendingFiltration R M) :
    F.HasTrivialGradedCoaction C ↔ ∀ (n : ℕ) ⦃m : M⦄, m ∈ F.step n →
      TensorProduct.map (F.step (n + 1)).mkQ (LinearMap.id : C →ₗ[R] C)
        (TauCeti.Comodule.coact (R := R) (C := C) (M := M) m) =
        (F.step (n + 1)).mkQ m ⊗ₜ[R] (1 : C) :=
  Iff.rfl

/-- The quotient transition map `M ⧸ F^{n+1} M → M ⧸ F^n M` as a right-comodule morphism. -/
def transitionComodHom {F : DescendingFiltration R M} (hF : F.IsComoduleFiltration C) (n : ℕ) :
    TauCeti.Comodule.Hom R C
      (M ⧸ (F.stepSubcomodule hF (n + 1)).toSubmodule)
      (M ⧸ (F.stepSubcomodule hF n).toSubmodule) where
  toLinearMap := F.transition (Nat.le_succ n)
  map_coact := Submodule.linearMap_qext _ <| LinearMap.ext fun m ↦ by
    change TensorProduct.map (F.transition (Nat.le_succ n)) LinearMap.id
        ((F.stepSubcomodule hF (n + 1)).quotientCoact (Submodule.Quotient.mk m)) =
      (F.stepSubcomodule hF n).quotientCoact
        (F.transition (Nat.le_succ n) (Submodule.Quotient.mk m))
    rw [transition_mk, TauCeti.Subcomodule.quotientCoact_mk]
    change TensorProduct.map (F.transition (Nat.le_succ n)) LinearMap.id
        (TensorProduct.map (F.step (n + 1)).mkQ LinearMap.id (TauCeti.Comodule.coact m)) =
      (F.stepSubcomodule hF n).quotientCoact (Submodule.Quotient.mk m)
    rw [TauCeti.Subcomodule.quotientCoact_mk]
    change TensorProduct.map (F.transition (Nat.le_succ n)) LinearMap.id
        (TensorProduct.map (F.step (n + 1)).mkQ LinearMap.id (TauCeti.Comodule.coact m)) =
      TensorProduct.map (F.step n).mkQ LinearMap.id (TauCeti.Comodule.coact m)
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
    congr 2; exact LinearMap.ext fun x ↦ F.transition_mk (Nat.le_succ n) x

theorem transitionComodHom_def {F : DescendingFiltration R M} (hF : F.IsComoduleFiltration C)
    (n : ℕ) : (F.transitionComodHom hF n).toLinearMap = F.transition (Nat.le_succ n) := (rfl)

@[simp, grind =] theorem transitionComodHom_apply {F : DescendingFiltration R M}
    (hF : F.IsComoduleFiltration C) (n : ℕ) (x : M ⧸ (F.stepSubcomodule hF (n + 1)).toSubmodule) :
    F.transitionComodHom hF n x = F.transition (Nat.le_succ n) x := (rfl)

/-- The inclusion `F.gr n → M ⧸ F^{n+1} M` as a comodule morphism from the trivial comodule
`F.gr n` when `F` has trivial graded coaction. -/
def grToQuotientSuccComodHom {F : DescendingFiltration R M} (hF : F.IsComoduleFiltration C)
    (htriv : F.HasTrivialGradedCoaction C) (n : ℕ) :
    let : TauCeti.Comodule R C (F.gr n) := TauCeti.Comodule.trivial
    TauCeti.Comodule.Hom R C (F.gr n) (M ⧸ (F.stepSubcomodule hF (n + 1)).toSubmodule) :=
  let : TauCeti.Comodule R C (F.gr n) := TauCeti.Comodule.trivial
  { toLinearMap := F.grToQuotientSucc n
    map_coact := Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by
      have hmk : Submodule.Quotient.mk x = F.grMk n x := F.grMk_def n ▸ rfl
      change TensorProduct.map (F.grToQuotientSucc n) LinearMap.id (Submodule.Quotient.mk x ⊗ₜ[R] 1)
        = (F.stepSubcomodule hF (n + 1)).quotientCoact
            (F.grToQuotientSucc n (Submodule.Quotient.mk x))
      rw [hmk, TensorProduct.map_tmul, LinearMap.id_apply, grToQuotientSucc_grMk]
      change (F.step (n + 1)).mkQ x.1 ⊗ₜ[R] (1 : C) =
        (F.stepSubcomodule hF (n + 1)).quotientCoact (Submodule.Quotient.mk x.1)
      rw [TauCeti.Subcomodule.quotientCoact_mk]; exact (htriv n x.2).symm }

theorem grToQuotientSuccComodHom_def {F : DescendingFiltration R M} (hF : F.IsComoduleFiltration C)
    (htriv : F.HasTrivialGradedCoaction C) (n : ℕ) :
    let : TauCeti.Comodule R C (F.gr n) := TauCeti.Comodule.trivial
    (F.grToQuotientSuccComodHom hF htriv n).toLinearMap = F.grToQuotientSucc n := (rfl)

@[simp] theorem grToQuotientSuccComodHom_apply {F : DescendingFiltration R M}
    (hF : F.IsComoduleFiltration C) (htriv : F.HasTrivialGradedCoaction C) (n : ℕ) (x : F.gr n) :
    let : TauCeti.Comodule R C (F.gr n) := TauCeti.Comodule.trivial
    F.grToQuotientSuccComodHom hF htriv n x = F.grToQuotientSucc n x := (rfl)

section InductionPrinciple
variable {F : DescendingFiltration R M} (hnonneg : F.IsNonnegative)
variable (hF : F.IsComoduleFiltration C) (htriv : F.HasTrivialGradedCoaction C)
variable (P : ∀ (X : Type v) [AddCommGroup X] [Module R X] [TauCeti.Comodule R C X], Prop)
variable (hzero : ∀ (X : Type v) [AddCommGroup X] [Module R X] [TauCeti.Comodule R C X],
  Subsingleton X → P X)
variable (htrivP : ∀ (X : Type v) [AddCommGroup X] [Module R X],
  let : TauCeti.Comodule R C X := TauCeti.Comodule.trivial; P X)
variable (hext : ∀ (K E Q : Type v) [AddCommGroup K] [Module R K] [TauCeti.Comodule R C K]
  [AddCommGroup E] [Module R E] [TauCeti.Comodule R C E]
  [AddCommGroup Q] [Module R Q] [TauCeti.Comodule R C Q]
  (i : TauCeti.Comodule.Hom R C K E) (p : TauCeti.Comodule.Hom R C E Q),
  Function.Injective i → Function.Exact i p → Function.Surjective p → P K → P Q → P E)
include hnonneg htriv hzero htrivP hext

/-- **Inductive Propagation along a Comodule Filtration**: if `P` holds on subsingletons and
trivial comodules and is closed under short exact sequences of comodule morphisms, then `P` holds
on every finite quotient `M ⧸ F^n M`. -/
theorem comodule_filtration_induction (n : ℕ) : P (M ⧸ (F.stepSubcomodule hF n).toSubmodule) := by
  induction n with
  | zero =>
    apply hzero; refine ⟨fun a b ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Submodule.Quotient.eq]; change x - y ∈ F.step 0; rw [hnonneg.step_zero]; trivial
  | succ n ih =>
    let : TauCeti.Comodule R C (F.gr n) := TauCeti.Comodule.trivial
    exact hext (F.gr n) (M ⧸ (F.stepSubcomodule hF (n + 1)).toSubmodule)
      (M ⧸ (F.stepSubcomodule hF n).toSubmodule)
      (F.grToQuotientSuccComodHom hF htriv n) (F.transitionComodHom hF n)
      (F.grToQuotientSucc_injective n) (F.exact_grToQuotientSucc_transition n)
      (F.transition_succ_surjective n) (htrivP (F.gr n)) ih

/-- **Completeness Passage for Comodule Filtration Induction**: combining
`comodule_filtration_induction` with `F.IsComplete` yields `P M`. -/
theorem comodule_filtration_induction_of_isComplete (hcomp : F.IsComplete)
    (hlim : (∀ n, P (M ⧸ (F.stepSubcomodule hF n).toSubmodule)) →
      Nonempty (M ≃ₗ[R] F.quotientTower.lim) → P M) : P M :=
  hlim (comodule_filtration_induction hnonneg hF htriv P hzero htrivP hext)
    ⟨F.equivQuotientTowerLim hcomp⟩

end InductionPrinciple
end ComoduleInduction

/-! ### Noncommutative two-sided ideal power filtration -/

section TwoSidedIdealFiltrationDef
variable (k : Type u) {A : Type*} [CommRing k] [Ring A]
variable (I : TwoSidedIdeal A) (M : Type v) [AddCommGroup M] [Module k M] [Module A M]

/-- The noncommutative two-sided `I`-adic descending `k`-module filtration on an `A`-module `M`,
whose `i`-th step is the `k`-submodule generated by `{ a • m | a ∈ I ^ i.toNat, m : M }`. -/
def ofTwoSidedIdealPow : DescendingFiltration k M where
  step i := Submodule.span k { x : M | ∃ a ∈ (I ^ i.toNat : TwoSidedIdeal A), ∃ m : M, a • m = x }
  antitone' _ _ hij := Submodule.span_mono fun _ ⟨a, ha, m, hm⟩ ↦
    ⟨a, TwoSidedIdeal.pow_anti (Int.toNat_le_toNat hij) ha, m, hm⟩

theorem ofTwoSidedIdealPow_def (i : ℤ) :
    (ofTwoSidedIdealPow k I M).step i =
      Submodule.span k { x : M | ∃ a ∈ (I ^ i.toNat : TwoSidedIdeal A), ∃ m : M, a • m = x } :=
  (rfl)

@[simp, grind =] theorem ofTwoSidedIdealPow_step_nat (n : ℕ) :
    (ofTwoSidedIdealPow k I M).step n =
      Submodule.span k { x : M | ∃ a ∈ (I ^ n : TwoSidedIdeal A), ∃ m : M, a • m = x } := (rfl)

/-- Every nonpositive step of `ofTwoSidedIdealPow` equals `⊤`. -/
theorem ofTwoSidedIdealPow_step_of_nonpos {i : ℤ} (hi : i ≤ 0) :
    (ofTwoSidedIdealPow k I M).step i = ⊤ := by
  rw [ofTwoSidedIdealPow_def, Int.toNat_of_nonpos hi, pow_zero, TwoSidedIdeal.one_eq_top,
    eq_top_iff]
  intro m _
  exact Submodule.subset_span ⟨1, TwoSidedIdeal.mem_top A, m, one_smul A m⟩

@[simp, grind =] theorem ofTwoSidedIdealPow_step_zero :
    (ofTwoSidedIdealPow k I M).step 0 = ⊤ :=
  ofTwoSidedIdealPow_step_of_nonpos k I M le_rfl

/-- The two-sided ideal power filtration is nonnegative. -/
theorem isNonnegative_ofTwoSidedIdealPow : (ofTwoSidedIdealPow k I M).IsNonnegative :=
  (isNonnegative_iff _).mpr fun _ hi ↦ ofTwoSidedIdealPow_step_of_nonpos k I M hi

end TwoSidedIdealFiltrationDef

section TwoSidedIdealFiltrationAction
variable (k : Type u) {A : Type*} [CommRing k] [Ring A] [Algebra k A]
variable (I : TwoSidedIdeal A) (M : Type v) [AddCommGroup M] [Module k M] [Module A M]
variable [IsScalarTower k A M]

private lemma smul_smul_comm_algebra (a : A) (c : k) (x : M) : a • (c • x) = c • (a • x) := by
  rw [← algebraMap_smul A c x, smul_smul, ← Algebra.commutes, ← smul_smul, algebraMap_smul]

/-- Each step of `ofTwoSidedIdealPow k I M` is closed under the action of `A`. -/
theorem smul_mem_ofTwoSidedIdealPow_step {i : ℤ} (a : A) {x : M}
    (hx : x ∈ (ofTwoSidedIdealPow k I M).step i) :
    a • x ∈ (ofTwoSidedIdealPow k I M).step i := by
  refine Submodule.span_induction (p := fun y _ ↦ a • y ∈ (ofTwoSidedIdealPow k I M).step i)
    (mem := fun _ h ↦ ?_) (zero := by simp)
    (add := fun _ _ _ _ hx hy ↦ by rw [smul_add]; exact add_mem hx hy)
    (smul := fun c _ _ hx ↦ by rw [smul_smul_comm_algebra]; exact Submodule.smul_mem _ c hx) hx
  rcases h with ⟨b, hb, m, rfl⟩
  rw [smul_smul]
  exact Submodule.subset_span ⟨a * b, (I ^ i.toNat).mul_mem_left a b hb, m, rfl⟩

/-- Left multiplication by any `a : A` is a filtered `k`-linear endomorphism for
`ofTwoSidedIdealPow k I M`. -/
theorem isFilteredHom_lsmul_ofTwoSidedIdealPow (a : A) :
    (ofTwoSidedIdealPow k I M).IsFilteredHom (ofTwoSidedIdealPow k I M) (Algebra.lsmul k k M a) :=
  (isFilteredHom_iff _ _ _).mpr fun _ _ hx ↦ smul_mem_ofTwoSidedIdealPow_step k I M a hx

/-- Action of any `a ∈ I` maps the `n`-th step of `ofTwoSidedIdealPow` into the `(n + 1)`-th step.
-/
theorem smul_mem_ofTwoSidedIdealPow_succ {n : ℕ} {a : A} (ha : a ∈ I) {x : M}
    (hx : x ∈ (ofTwoSidedIdealPow k I M).step n) :
    a • x ∈ (ofTwoSidedIdealPow k I M).step (n + 1) := by
  have hstep : (ofTwoSidedIdealPow k I M).step ((n : ℤ) + 1) =
      (ofTwoSidedIdealPow k I M).step ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hstep]
  refine Submodule.span_induction
    (p := fun y _ ↦ a • y ∈ (ofTwoSidedIdealPow k I M).step (n + 1 : ℕ))
    (mem := fun _ h ↦ ?_) (zero := by simp)
    (add := fun _ _ _ _ hx hy ↦ by rw [smul_add]; exact add_mem hx hy)
    (smul := fun c _ _ hx ↦ by rw [smul_smul_comm_algebra]; exact Submodule.smul_mem _ c hx) hx
  rcases h with ⟨b, hb, m, rfl⟩
  rw [Int.toNat_natCast] at hb
  rw [smul_smul]
  exact Submodule.subset_span
    ⟨a * b, by rw [Int.toNat_natCast, pow_succ']; exact TwoSidedIdeal.mul_mem_mul ha hb, m, rfl⟩

/-- Every element `a ∈ I` annihilates the associated graded `gr n` of `ofTwoSidedIdealPow k I M`. -/
theorem smul_gr_eq_zero_of_mem_twoSidedIdeal {a : A} (ha : a ∈ I) (n : ℕ) :
    (ofTwoSidedIdealPow k I M).grMap (ofTwoSidedIdealPow k I M) (Algebra.lsmul k k M a)
      (isFilteredHom_lsmul_ofTwoSidedIdealPow k I M a) n = 0 := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := (ofTwoSidedIdealPow k I M).grMk_surjective n q
  rw [grMap_grMk, LinearMap.zero_apply, grMk_eq_zero_iff]
  exact smul_mem_ofTwoSidedIdealPow_succ k I M ha x.2

end TwoSidedIdealFiltrationAction
end Submodule.DescendingFiltration

/-! ### Convolution-dual augmentation ideal and trivial coaction equivalence -/

namespace Coalgebra

section ConvAugIdeal
variable (k : Type u) (C : Type v) [CommRing k] [Ring C] [Bialgebra k C]

/-- The **convolution augmentation ideal** of the convolution dual `WithConv (C →ₗ[k] k)`,
consisting of all linear functionals vanishing at `1 : C`. -/
noncomputable def convAugIdeal : TwoSidedIdeal (WithConv (C →ₗ[k] k)) :=
  TwoSidedIdeal.mk' { f : WithConv (C →ₗ[k] k) | f.ofConv (1 : C) = 0 }
    (by simp)
    (fun {x y} hx hy ↦ by
      change x.ofConv 1 = 0 at hx; change y.ofConv 1 = 0 at hy
      change (x + y).ofConv 1 = 0; simp [hx, hy])
    (fun {x} hx ↦ by
      change x.ofConv 1 = 0 at hx; change (-x).ofConv 1 = 0; simp [hx])
    (fun {x y} hy ↦ by
      change y.ofConv 1 = 0 at hy; change (x * y).ofConv (1 : C) = 0
      rw [LinearMap.convMul_eq_comp_tensorComponent, LinearMap.comp_apply, LinearMap.comp_apply,
        Bialgebra.comul_one, Algebra.TensorProduct.one_def, LinearMap.tensorComponent_tmul, hy,
        zero_smul, map_zero])
    (fun {x y} hx ↦ by
      change x.ofConv 1 = 0 at hx; change (x * y).ofConv (1 : C) = 0
      rw [LinearMap.convMul_eq_comp_tensorComponent, LinearMap.comp_apply, LinearMap.comp_apply,
        Bialgebra.comul_one, Algebra.TensorProduct.one_def, LinearMap.tensorComponent_tmul,
        map_smul, hx, smul_zero])

@[simp, grind =] theorem mem_convAugIdeal {f : WithConv (C →ₗ[k] k)} :
    f ∈ convAugIdeal k C ↔ f.ofConv (1 : C) = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ f

theorem convAugIdeal_def :
    (convAugIdeal k C : Set (WithConv (C →ₗ[k] k))) =
      { f : WithConv (C →ₗ[k] k) | f.ofConv (1 : C) = 0 } :=
  Set.ext fun _ ↦ mem_convAugIdeal k C

/-- If an element `m` of a right `C`-comodule has trivial coaction `coact m = m ⊗ₜ 1`, then every
functional in `convAugIdeal k C` annihilates `m` under `TauCeti.Comodule.convolutionAction`. -/
theorem convolutionAction_eq_zero_of_coact_eq_tmul_one {M : Type*}
    [AddCommGroup M] [Module k M] [TauCeti.Comodule k C M] {m : M}
    (hm : TauCeti.Comodule.coact (R := k) (C := C) m = m ⊗ₜ[k] (1 : C))
    {f : WithConv (C →ₗ[k] k)} (hf : f ∈ convAugIdeal k C) :
    TauCeti.Comodule.convolutionAction (R := k) (C := C) (M := M) f m = 0 := by
  rw [TauCeti.Comodule.convolutionAction_apply, hm, LinearMap.tensorComponent_tmul,
    (mem_convAugIdeal k C).mp hf, zero_smul]

end ConvAugIdeal

section FieldEquiv
variable {k : Type u} {C : Type v} {M : Type*}
variable [Field k] [Ring C] [Bialgebra k C] [AddCommGroup M] [Module k M]

private lemma tensor_eq_zero_of_forall_tensorComponent {z : M ⊗[k] C}
    (hz : ∀ φ : C →ₗ[k] k, LinearMap.tensorComponent φ z = 0) : z = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k C
  apply (TensorProduct.equivFinsuppOfBasisRight (M := M) b).injective
  rw [map_zero]
  ext i
  rw [Finsupp.zero_apply]
  have heq : ∀ w : M ⊗[k] C,
      TensorProduct.equivFinsuppOfBasisRight (M := M) b w i =
        LinearMap.tensorComponent (b.coord i) w := fun w ↦
    w.inductionOn
      (fun x c ↦ by
        rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
          LinearMap.tensorComponent_tmul, Module.Basis.coord_apply])
      (fun _ _ h₁ h₂ ↦ by rw [map_add, Finsupp.add_apply, map_add, h₁, h₂])
  rw [heq z, hz (b.coord i)]

/-- **Augmentation-Ideal Characterization of Trivial Coaction**: over a field `k`, an element `m` of
a right `C`-comodule has trivial coaction `coact m = m ⊗ₜ 1` if and only if every element of
`convAugIdeal k C` annihilates `m` under `TauCeti.Comodule.convolutionAction`. -/
theorem coact_eq_tmul_one_iff_forall_convAugIdeal [TauCeti.Comodule k C M] {m : M} :
    TauCeti.Comodule.coact (R := k) (C := C) m = m ⊗ₜ[k] (1 : C) ↔
      ∀ f ∈ convAugIdeal k C,
        TauCeti.Comodule.convolutionAction (R := k) (C := C) (M := M) f m = 0 := by
  refine ⟨fun hm _ hf ↦ convolutionAction_eq_zero_of_coact_eq_tmul_one k C hm hf, fun h ↦ ?_⟩
  refine sub_eq_zero.mp <| tensor_eq_zero_of_forall_tensorComponent fun φ ↦ ?_
  let ψ : C →ₗ[k] k := φ - φ 1 • Coalgebra.counit (R := k) (A := C)
  have hψmem : WithConv.toConv ψ ∈ convAugIdeal k C := by
    rw [mem_convAugIdeal, WithConv.ofConv_toConv]
    simp [ψ, Bialgebra.counit_one]
  have hψ1 : ψ 1 = 0 := by simpa [mem_convAugIdeal] using hψmem
  have hψ0 : LinearMap.tensorComponent ψ (TauCeti.Comodule.coact (R := k) (C := C) m) = 0 := by
    simpa [TauCeti.Comodule.convolutionAction_apply] using h (WithConv.toConv ψ) hψmem
  have hφeq : φ = ψ + φ 1 • Coalgebra.counit (R := k) (A := C) := by simp [ψ]
  have hcounit :
      LinearMap.tensorComponent (Coalgebra.counit (R := k) (A := C))
        (TauCeti.Comodule.coact (R := k) (C := C) m) = m := by
    have h1 := LinearMap.congr_fun
      (TauCeti.Comodule.coactComponent_counit (R := k) (C := C) (M := M)) m
    rwa [TauCeti.Comodule.coactComponent_apply, LinearMap.id_apply] at h1
  rw [map_sub, hφeq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hψ0, zero_add,
    hcounit, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.tensorComponent_tmul, hψ1,
    zero_smul, zero_add, LinearMap.tensorComponent_tmul, Bialgebra.counit_one, one_smul, sub_self]

end FieldEquiv
end Coalgebra

namespace Submodule.DescendingFiltration

/-- Over a field `k`, a comodule filtration `F` has trivial graded coaction if and only if the
convolution augmentation ideal `Coalgebra.convAugIdeal k C` maps `F.step n` into `F.step (n + 1)`
for every `n : ℕ`. -/
theorem hasTrivialGradedCoaction_iff_forall_convAugIdeal {k : Type u} {C : Type v} {M : Type*}
    [Field k] [Ring C] [Bialgebra k C] [AddCommGroup M] [Module k M] [TauCeti.Comodule k C M]
    {F : DescendingFiltration k M} (hF : F.IsComoduleFiltration C) :
    F.HasTrivialGradedCoaction C ↔
      ∀ (n : ℕ) ⦃m : M⦄, m ∈ F.step n → ∀ f ∈ Coalgebra.convAugIdeal k C,
        TauCeti.Comodule.convolutionAction (R := k) (C := C) (M := M) f m ∈ F.step (n + 1) := by
  refine ⟨fun htriv n m hm f hf ↦ ?_, fun hact n m hm ↦ ?_⟩
  · have hq : TauCeti.Comodule.coact (R := k) (C := C)
        (M := M ⧸ (F.stepSubcomodule hF (n + 1)).toSubmodule) (Submodule.Quotient.mk m) =
        Submodule.Quotient.mk m ⊗ₜ[k] (1 : C) := by
      change (F.stepSubcomodule hF (n + 1)).quotientCoact (Submodule.Quotient.mk m) = _
      rw [TauCeti.Subcomodule.quotientCoact_mk]; exact htriv n hm
    have h0 := Coalgebra.convolutionAction_eq_zero_of_coact_eq_tmul_one k C hq hf
    have hmap := TauCeti.Comodule.Hom.map_convolutionAction
      (F.stepSubcomodule hF (n + 1)).mkQ f m
    change Submodule.Quotient.mk (p := F.step (n + 1))
      (TauCeti.Comodule.convolutionAction (R := k) (C := C) (M := M) f m) =
      TauCeti.Comodule.convolutionAction (R := k) (C := C)
        (M := M ⧸ (F.stepSubcomodule hF (n + 1)).toSubmodule) f (Submodule.Quotient.mk m) at hmap
    rw [← Submodule.Quotient.mk_eq_zero (p := F.step (n + 1))]
    exact hmap.trans h0
  · have hq : TauCeti.Comodule.coact (R := k) (C := C)
        (M := M ⧸ (F.stepSubcomodule hF (n + 1)).toSubmodule) (Submodule.Quotient.mk m) =
        Submodule.Quotient.mk m ⊗ₜ[k] (1 : C) := by
      rw [Coalgebra.coact_eq_tmul_one_iff_forall_convAugIdeal]
      intro f hf
      have hmap := TauCeti.Comodule.Hom.map_convolutionAction
        (F.stepSubcomodule hF (n + 1)).mkQ f m
      change Submodule.Quotient.mk (p := F.step (n + 1))
        (TauCeti.Comodule.convolutionAction (R := k) (C := C) (M := M) f m) =
        TauCeti.Comodule.convolutionAction (R := k) (C := C)
          (M := M ⧸ (F.stepSubcomodule hF (n + 1)).toSubmodule) f (Submodule.Quotient.mk m) at hmap
      rw [← hmap]
      exact (Submodule.Quotient.mk_eq_zero (F.step (n + 1))).mpr (hact n hm f hf)
    change (F.stepSubcomodule hF (n + 1)).quotientCoact (Submodule.Quotient.mk m) = _ at hq
    rwa [TauCeti.Subcomodule.quotientCoact_mk] at hq

/-! ### Concrete noncommutative `ZMod 2` sharpness witness -/

section NoncommWitness

/-- Noncommutative `ZMod 2`-algebra `𝔽₂[X] × M₂(𝔽₂)` witnessing noncommutative two-sided `I`-adic
filtrations. -/
abbrev noncommTwoSidedWitnessAlg : Type :=
  Polynomial (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2)

/-- Proper nontrivial two-sided ideal `(X) × {0}` inside `𝔽₂[X] × M₂(𝔽₂)`. -/
noncomputable def noncommTwoSidedWitnessIdeal : TwoSidedIdeal noncommTwoSidedWitnessAlg :=
  TwoSidedIdeal.mk' { x : noncommTwoSidedWitnessAlg | x.1.coeff 0 = 0 ∧ x.2 = 0 }
    ⟨by simp, rfl⟩
    (fun ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ ↦ ⟨by simp [h₁, h₃], by simp [h₂, h₄]⟩)
    (fun ⟨h₁, h₂⟩ ↦ ⟨by simp [h₁], by simp [h₂]⟩)
    (fun {x y} ⟨h₁, h₂⟩ ↦ ⟨by simp [Polynomial.mul_coeff_zero, h₁], by simp [h₂]⟩)
    (fun {x y} ⟨h₁, h₂⟩ ↦ ⟨by simp [Polynomial.mul_coeff_zero, h₁], by simp [h₂]⟩)

@[simp, grind =] theorem mem_noncommTwoSidedWitnessIdeal {x : noncommTwoSidedWitnessAlg} :
    x ∈ noncommTwoSidedWitnessIdeal ↔ x.1.coeff 0 = 0 ∧ x.2 = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-- Module `𝔽₂[X] / (X²)` carrying an action of `𝔽₂[X] × M₂(𝔽₂)` via the first projection. -/
abbrev noncommTwoSidedWitnessCompleteMod : Type :=
  Polynomial (ZMod 2) ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial (ZMod 2)))

/-- Module `𝔽₂[X]` carrying an action of `𝔽₂[X] × M₂(𝔽₂)` via the first projection. -/
abbrev noncommTwoSidedWitnessIncompleteMod : Type := Polynomial (ZMod 2)

private lemma pow_noncommTwoSidedWitnessIdeal_coeff_zero {n : ℕ}
    {x : noncommTwoSidedWitnessAlg} (hx : x ∈ noncommTwoSidedWitnessIdeal ^ n) :
    ∀ k < n, x.1.coeff k = 0 := by
  induction n generalizing x with
  | zero => intro k hk; omega
  | succ n ih =>
    rw [pow_succ'] at hx
    refine TwoSidedIdeal.mul_induction_on hx
      (p := fun z : noncommTwoSidedWitnessAlg ↦ ∀ k < n + 1, z.1.coeff k = 0)
      (fun a ha b hb k hk ↦ ?_) (by simp)
      (fun _ _ h₁ h₂ k hk ↦ by simp [h₁ k hk, h₂ k hk])
      (fun _ h₁ k hk ↦ by simp [h₁ k hk])
    change (a.1 * b.1).coeff k = 0
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases p with ⟨i, j⟩
    by_cases hi : i = 0
    · subst hi; rw [(mem_noncommTwoSidedWitnessIdeal.mp ha).1, zero_mul]
    · have hj : j < n := by omega
      rw [ih hb j hj, mul_zero]

private lemma X_pow_mem_noncommTwoSidedWitnessIdeal_pow (n : ℕ) :
    ((Polynomial.X ^ n : Polynomial (ZMod 2)), (0 : Matrix (Fin 2) (Fin 2) (ZMod 2))) ∈
      noncommTwoSidedWitnessIdeal ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, TwoSidedIdeal.one_eq_top]; exact TwoSidedIdeal.mem_top _
  | succ n ih =>
    rw [pow_succ', pow_succ']
    have hX : ((Polynomial.X : Polynomial (ZMod 2)), (0 : Matrix (Fin 2) (Fin 2) (ZMod 2))) ∈
        noncommTwoSidedWitnessIdeal := mem_noncommTwoSidedWitnessIdeal.mpr ⟨by simp, rfl⟩
    simpa using TwoSidedIdeal.mul_mem_mul hX ih

/-- **Concrete `[Nontrivial]` Noncommutative Witness (`ZMod 2`)**: the algebra `𝔽₂[X] × M₂(𝔽₂)` is
noncommutative, its two-sided ideal `I = (X) × {0}` is proper and nontrivial (`I ≠ ⊥`, `I ≠ ⊤`),
and the `I`-adic filtration `ofTwoSidedIdealPow (ZMod 2) I` is complete on the nontrivial module
`𝔽₂[X] / (X²)` while failing completeness on the nontrivial module `𝔽₂[X]`. -/
theorem noncomm_zmodTwo_twoSidedIdealPow_witness :
    (∃ x y : noncommTwoSidedWitnessAlg, x * y ≠ y * x) ∧
      noncommTwoSidedWitnessIdeal ≠ ⊥ ∧
      noncommTwoSidedWitnessIdeal ≠ ⊤ ∧
      (let : Module noncommTwoSidedWitnessAlg noncommTwoSidedWitnessCompleteMod :=
          Module.compHom _ (RingHom.fst _ _);
        Nontrivial noncommTwoSidedWitnessCompleteMod ∧
          (ofTwoSidedIdealPow (ZMod 2) noncommTwoSidedWitnessIdeal
            noncommTwoSidedWitnessCompleteMod).IsComplete) ∧
      (let : Module noncommTwoSidedWitnessAlg noncommTwoSidedWitnessIncompleteMod :=
          Module.compHom _ (RingHom.fst _ _);
        Nontrivial noncommTwoSidedWitnessIncompleteMod ∧
          ¬ (ofTwoSidedIdealPow (ZMod 2) noncommTwoSidedWitnessIdeal
            noncommTwoSidedWitnessIncompleteMod).IsComplete) := by
  have hnoncomm : ∃ x y : noncommTwoSidedWitnessAlg, x * y ≠ y * x := by
    let e00 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let e01 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    refine ⟨(0, e00), (0, e01), fun h ↦ ?_⟩
    have h01 := congrArg (fun p : noncommTwoSidedWitnessAlg ↦ p.2 0 1) h
    simp only [Prod.snd_mul, Matrix.mul_apply, Fin.sum_univ_two, e00, e01, Matrix.of_apply] at h01
    norm_num at h01
  have hne_bot : noncommTwoSidedWitnessIdeal ≠ ⊥ := fun h ↦ by
    have hX : ((Polynomial.X : Polynomial (ZMod 2)), (0 : Matrix (Fin 2) (Fin 2) (ZMod 2))) ∈
        noncommTwoSidedWitnessIdeal := mem_noncommTwoSidedWitnessIdeal.mpr ⟨by simp, rfl⟩
    rw [h, TwoSidedIdeal.mem_bot] at hX
    exact Polynomial.X_ne_zero (congrArg Prod.fst hX)
  have hne_top : noncommTwoSidedWitnessIdeal ≠ ⊤ := fun h ↦ by
    have h1 : (1 : noncommTwoSidedWitnessAlg) ∈ noncommTwoSidedWitnessIdeal := by
      rw [h]; exact TwoSidedIdeal.mem_top _
    have h0 : (1 : Polynomial (ZMod 2)).coeff 0 = 0 := (mem_noncommTwoSidedWitnessIdeal.mp h1).1
    simp at h0
  refine ⟨hnoncomm, hne_bot, hne_top, ?_, ?_⟩
  · let : Module noncommTwoSidedWitnessAlg noncommTwoSidedWitnessCompleteMod :=
      Module.compHom _ (RingHom.fst _ _)
    refine ⟨?_, isComplete_of_step_eq_bot (N := 2) ?_⟩
    · refine ⟨⟨Ideal.Quotient.mk _ 1, 0, fun h ↦ ?_⟩⟩
      rw [← map_zero (Ideal.Quotient.mk _), Ideal.Quotient.eq, sub_zero,
        Ideal.mem_span_singleton] at h
      obtain ⟨q, hq⟩ := h
      have hc := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 0) hq
      simp [Polynomial.mul_coeff_zero, pow_two] at hc
    · rw [eq_bot_iff, ofTwoSidedIdealPow_step_nat, Submodule.span_le]
      rintro _ ⟨a, ha, m, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_bot]
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective m
      change Ideal.Quotient.mk _ (a.1 * p) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      have hdvd : Polynomial.X ^ 2 ∣ a.1 := by
        rw [Polynomial.X_pow_dvd_iff]
        exact pow_noncommTwoSidedWitnessIdeal_coeff_zero ha
      exact dvd_mul_of_dvd_left hdvd p
  · let : Module noncommTwoSidedWitnessAlg noncommTwoSidedWitnessIncompleteMod :=
      Module.compHom _ (RingHom.fst _ _)
    refine ⟨inferInstance, fun hcomp ↦ ?_⟩
    let F := ofTwoSidedIdealPow (ZMod 2) noncommTwoSidedWitnessIdeal
      noncommTwoSidedWitnessIncompleteMod
    have hcoeff_step (n : ℕ) {q : Polynomial (ZMod 2)} (hq : q ∈ F.step n) :
        ∀ k < n, q.coeff k = 0 := by
      refine Submodule.span_induction (p := fun r _ ↦ ∀ k < n, r.coeff k = 0)
        (mem := fun _ h k hk ↦ ?_) (zero := by simp)
        (add := fun _ _ _ _ h₁ h₂ k hk ↦ by simp [h₁ k hk, h₂ k hk])
        (smul := fun c _ _ h₁ k hk ↦ by simp [h₁ k hk]) hq
      rcases h with ⟨a, ha, m, rfl⟩
      change (a.1 * m).coeff k = 0
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      have hi : p.1 < n := by omega
      rw [pow_noncommTwoSidedWitnessIdeal_coeff_zero ha p.1 hi, zero_mul]
    let s (n : ℕ) : Polynomial (ZMod 2) := ∑ k ∈ Finset.range n, Polynomial.X ^ k
    have hcompat : (fun n : ℕ ↦ Submodule.Quotient.mk (p := F.step n) (s n)) ∈
        F.completionSubmodule := by
      rw [F.mem_completionSubmodule_iff]
      intro m n hmn
      rw [transition_mk, Submodule.Quotient.eq]
      have hdiff : s n - s m =
          Polynomial.X ^ m * ∑ k ∈ Finset.range (n - m), Polynomial.X ^ k := by
        have hsplit : Finset.range n = Finset.range m ∪ (Finset.range (n - m)).image (· + m) := by
          ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
          constructor
          · intro hk
            by_cases hkm : k < m
            · exact Or.inl hkm
            · exact Or.inr ⟨k - m, by omega, by omega⟩
          · rintro (hkm | ⟨j, hj, rfl⟩) <;> omega
        have hdisj : Disjoint (Finset.range m) ((Finset.range (n - m)).image (· + m)) := by
          rw [Finset.disjoint_left]
          intro k hk₁ hk₂
          rw [Finset.mem_range] at hk₁
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk₂
          omega
        simp only [s, hsplit, Finset.sum_union hdisj, add_sub_cancel_left,
          Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [add_comm, pow_add]
      rw [hdiff]
      exact Submodule.subset_span
        ⟨(Polynomial.X ^ m, 0), X_pow_mem_noncommTwoSidedWitnessIdeal_pow m,
          ∑ k ∈ Finset.range (n - m), Polynomial.X ^ k, rfl⟩
    obtain ⟨p, hp⟩ := (F.isComplete_iff.mp hcomp).2
      ⟨fun n : ℕ ↦ Submodule.Quotient.mk (s n), hcompat⟩
    let N := p.natDegree + 2
    have hev := congrArg (F.eval N) hp
    rw [eval_toCompletion, eval_apply, Submodule.Quotient.eq] at hev
    have hzero := hcoeff_step N hev (p.natDegree + 1) (by omega)
    rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_sub,
      neg_eq_zero] at hzero
    have hs1 : (s N).coeff (p.natDegree + 1) = 1 := by
      change Polynomial.lcoeff (ZMod 2) (p.natDegree + 1) (s N) = 1
      simp only [s, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
      rw [Finset.sum_ite_eq (Finset.range N) (p.natDegree + 1)]
      simp [N]
    exact one_ne_zero (hs1.symm.trans hzero)

end NoncommWitness
end Submodule.DescendingFiltration
