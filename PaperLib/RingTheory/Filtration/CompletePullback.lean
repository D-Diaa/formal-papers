/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic

import Mathlib.Algebra.Module.LocalizedModule.Away
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.RingTheory.AdicCompletion.Regular

/-!
# Complete Descending Filtrations, Pullback of Completion, and Arithmetic Fracture

This module develops $\mathbb{Z}$-indexed descending filtrations on modules over a commutative ring,
their filtered completions and pullback-of-completion squares, strictness and injectivity criteria
via associated graded maps, abelian-group arithmetic fracture pullback squares, and binary Chinese
Remainder splittings of module adic completions.

## Main declarations

* `Submodule.DescendingFiltration`, `Submodule.DescendingFiltration.grSubmodule`,
  `Submodule.DescendingFiltration.gr`, `Submodule.DescendingFiltration.grMk`,
  `Submodule.DescendingFiltration.IsExhaustive`, `Submodule.DescendingFiltration.IsSeparated`,
  `Submodule.DescendingFiltration.IsNonnegative`, `Submodule.DescendingFiltration.ofIdealPow`,
  `Submodule.DescendingFiltration.comap`, `Submodule.DescendingFiltration.IsFilteredHom`,
  `Submodule.DescendingFiltration.grMap`: $\mathbb{Z}$-indexed descending filtrations, associated
  graded quotients, canonical constructors, and filtered homomorphism functoriality.
* `Submodule.DescendingFiltration.Completion`, `Submodule.DescendingFiltration.eval`,
  `Submodule.DescendingFiltration.toCompletion`,
  `Submodule.DescendingFiltration.completionFiltration`,
  `Submodule.DescendingFiltration.IsComplete`,
  `Submodule.DescendingFiltration.completionFiltration_isSeparated`,
  `Submodule.DescendingFiltration.completionFiltration_isComplete`,
  `Submodule.DescendingFiltration.gr_toCompletion_bijective`,
  `Submodule.DescendingFiltration.grToCompletionEquiv`,
  `Submodule.DescendingFiltration.step_eq_comap_toCompletion`,
  `Submodule.DescendingFiltration.mapCompletion`: filtered completion, separatedness and
  completeness of the completion filtration, associated graded isomorphism, and the
  pullback-of-completion theorem.
* `Submodule.DescendingFiltration.strict_of_grMap_injective`,
  `Submodule.DescendingFiltration.injective_and_strict_of_grMap_injective`,
  `Submodule.DescendingFiltration.not_injective_fst_of_not_isSeparated`: strictness and injectivity
  detection on associated graded modules together with a non-separated sharpness counterexample.
* `AdicCompletion.arithmeticFractureToLocComp`, `AdicCompletion.arithmeticFractureIncl`,
  `AdicCompletion.arithmeticFracture_comm`, `AdicCompletion.arithmeticFractureIncl_injective`,
  `AdicCompletion.arithmeticFracture_existsUnique`, `AdicCompletion.mulLinearEquivProd`:
  arithmetic fracture pullback square for $N$-torsion-free abelian groups, binary Chinese Remainder
  splitting for comaximal ideals, and nontrivial positive and negative witnesses.
-/

public section

/-! ### $\mathbb{Z}$-indexed descending filtrations and associated graded modules -/

namespace Submodule

/-- A `ℤ`-indexed descending filtration on an `R`-module `M`. -/
@[ext]
structure DescendingFiltration (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] where
  /-- The `i`-th filtration submodule `F^i M ⊆ M`. -/
  step : ℤ → Submodule R M
  /-- Antitonicity `i ≤ j → F^j M ≤ F^i M`. -/
  antitone' : Antitone step

namespace DescendingFiltration

section BasicAPI
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

lemma antitone (F : DescendingFiltration R M) : Antitone F.step := F.antitone'

lemma step_le_step (F : DescendingFiltration R M) {i j : ℤ} (hij : i ≤ j) :
    F.step j ≤ F.step i := F.antitone' hij

lemma step_succ_le (F : DescendingFiltration R M) (i : ℤ) :
    F.step (i + 1) ≤ F.step i := F.antitone' (le_add_of_nonneg_right zero_le_one)

/-- Pullback of `F.step (i + 1)` into `F.step i` along `(F.step i).subtype`. -/
def grSubmodule (F : DescendingFiltration R M) (i : ℤ) : Submodule R (F.step i) :=
  (F.step (i + 1)).comap (F.step i).subtype

lemma grSubmodule_def (F : DescendingFiltration R M) (i : ℤ) :
    F.grSubmodule i = (F.step (i + 1)).comap (F.step i).subtype := (rfl)

@[simp, grind =] lemma mem_grSubmodule_iff (F : DescendingFiltration R M) (i : ℤ) (x : F.step i) :
    x ∈ F.grSubmodule i ↔ x.1 ∈ F.step (i + 1) := by
  rw [grSubmodule_def, Submodule.mem_comap, Submodule.subtype_apply]

/-- The degree-`i` associated graded piece `F.step i ⧸ F.grSubmodule i`. -/
abbrev gr (F : DescendingFiltration R M) (i : ℤ) : Type _ := F.step i ⧸ F.grSubmodule i

/-- Canonical surjective `R`-linear projection `F.step i →ₗ[R] F.gr i`. -/
def grMk (F : DescendingFiltration R M) (i : ℤ) : F.step i →ₗ[R] F.gr i :=
  Submodule.mkQ (F.grSubmodule i)

lemma grMk_def (F : DescendingFiltration R M) (i : ℤ) :
    F.grMk i = Submodule.mkQ (F.grSubmodule i) := (rfl)

/-- The canonical projection `F.grMk i` onto `F.gr i` is surjective. -/
theorem grMk_surjective (F : DescendingFiltration R M) (i : ℤ) :
    Function.Surjective (F.grMk i) := Submodule.mkQ_surjective (F.grSubmodule i)

@[simp, grind =] lemma grMk_eq_zero_iff (F : DescendingFiltration R M) (i : ℤ) (x : F.step i) :
    F.grMk i x = 0 ↔ x.1 ∈ F.step (i + 1) := by
  rw [grMk_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_grSubmodule_iff]

/-- A `ℤ`-indexed descending filtration `F` is exhaustive if `(⨆ i : ℤ, F.step i) = ⊤`. -/
def IsExhaustive (F : DescendingFiltration R M) : Prop := (⨆ i : ℤ, F.step i) = ⊤

lemma isExhaustive_def (F : DescendingFiltration R M) :
    F.IsExhaustive = ((⨆ i : ℤ, F.step i) = ⊤) := (rfl)

@[grind =] lemma isExhaustive_iff (F : DescendingFiltration R M) :
    F.IsExhaustive ↔ (⨆ i : ℤ, F.step i) = ⊤ := Iff.rfl

/-- A `ℤ`-indexed descending filtration `F` is separated if `(⨅ i : ℤ, F.step i) = ⊥`. -/
def IsSeparated (F : DescendingFiltration R M) : Prop := (⨅ i : ℤ, F.step i) = ⊥

lemma isSeparated_def (F : DescendingFiltration R M) :
    F.IsSeparated = ((⨅ i : ℤ, F.step i) = ⊥) := (rfl)

@[grind =] lemma isSeparated_iff (F : DescendingFiltration R M) :
    F.IsSeparated ↔ (⨅ i : ℤ, F.step i) = ⊥ := Iff.rfl

/-- The intersection over `ℤ` of a descending filtration coincides with that over `ℕ`. -/
theorem iInf_step_eq_iInf_nat (F : DescendingFiltration R M) :
    (⨅ i : ℤ, F.step i) = ⨅ n : ℕ, F.step n := by
  refine le_antisymm (le_iInf fun n ↦ iInf_le _ (n : ℤ)) (le_iInf fun i ↦ ?_)
  exact (iInf_le _ (max i 0).toNat).trans <| F.step_le_step <| by
    rw [Int.toNat_of_nonneg (le_max_right i 0)]; exact le_max_left i 0

/-- Separation of a `ℤ`-indexed descending filtration may be checked over `ℕ`. -/
theorem isSeparated_iff_nat (F : DescendingFiltration R M) :
    F.IsSeparated ↔ (⨅ n : ℕ, F.step n) = ⊥ := by
  rw [isSeparated_iff, F.iInf_step_eq_iInf_nat]

/-- In a separated filtration, an element lying in every `F.step n` (`n : ℕ`) is zero. -/
theorem eq_zero_of_forall_mem_step {F : DescendingFiltration R M} (hF : F.IsSeparated) {m : M}
    (hm : ∀ n : ℕ, m ∈ F.step n) : m = 0 := by
  have hmem : m ∈ ⨅ n : ℕ, F.step n := (Submodule.mem_iInf _).mpr hm
  rwa [F.isSeparated_iff_nat.mp hF, Submodule.mem_bot] at hmem

/-- A `ℤ`-indexed descending filtration `F` is nonnegative if `F.step i = ⊤` for `i ≤ 0`. -/
def IsNonnegative (F : DescendingFiltration R M) : Prop := ∀ i : ℤ, i ≤ 0 → F.step i = ⊤

lemma isNonnegative_def (F : DescendingFiltration R M) :
    F.IsNonnegative = (∀ i : ℤ, i ≤ 0 → F.step i = ⊤) := (rfl)

@[grind =] lemma isNonnegative_iff (F : DescendingFiltration R M) :
    F.IsNonnegative ↔ ∀ i : ℤ, i ≤ 0 → F.step i = ⊤ := Iff.rfl

lemma IsNonnegative.step_zero {F : DescendingFiltration R M} (hF : F.IsNonnegative) :
    F.step 0 = ⊤ := hF 0 le_rfl

/-- Every nonnegative descending filtration is exhaustive. -/
theorem IsNonnegative.isExhaustive {F : DescendingFiltration R M} (hF : F.IsNonnegative) :
    F.IsExhaustive := eq_top_iff.mpr <| hF.step_zero ▸ le_iSup (fun i : ℤ ↦ F.step i) 0
end BasicAPI

section OfIdealPow
variable {R : Type*} [CommRing R]

/-- The `I`-adic `ℤ`-indexed descending filtration on `M`, equal to `⊤` for `i ≤ 0`. -/
def ofIdealPow (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    DescendingFiltration R M where
  step i := if 0 ≤ i then I ^ i.toNat • ⊤ else ⊤
  antitone' i j hij := by
    by_cases hi : 0 ≤ i
    · have hj : 0 ≤ j := hi.trans hij
      simp only [hi, hj, ↓reduceIte]
      exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (Int.toNat_le_toNat hij))
    · simp only [hi, ↓reduceIte, le_top]

lemma ofIdealPow_def (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] (i : ℤ) :
    (ofIdealPow I M).step i = if 0 ≤ i then I ^ i.toNat • ⊤ else ⊤ := (rfl)

@[simp, grind =] lemma ofIdealPow_step_of_nonneg (I : Ideal R) (M : Type*) [AddCommGroup M]
    [Module R M] {i : ℤ} (hi : 0 ≤ i) : (ofIdealPow I M).step i = I ^ i.toNat • ⊤ := by
  simp [ofIdealPow_def, hi]

@[grind =] lemma ofIdealPow_step_nat (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]
    (n : ℕ) : (ofIdealPow I M).step n = I ^ n • ⊤ := by simp

@[simp, grind =] lemma ofIdealPow_step_of_nonpos (I : Ideal R) (M : Type*) [AddCommGroup M]
    [Module R M] {i : ℤ} (hi : i ≤ 0) : (ofIdealPow I M).step i = ⊤ := by
  rcases eq_or_lt_of_le hi with rfl | hlt
  · simp
  · simp [ofIdealPow_def, not_le.mpr hlt]

/-- The `I`-adic descending filtration `ofIdealPow I M` is nonnegative. -/
theorem isNonnegative_ofIdealPow (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    (ofIdealPow I M).IsNonnegative := fun _ hi ↦ ofIdealPow_step_of_nonpos I M hi

/-- `ofIdealPow I M` is separated if and only if `M` is `I`-adically Hausdorff. -/
theorem isSeparated_ofIdealPow_iff (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    (ofIdealPow I M).IsSeparated ↔ IsHausdorff I M := by
  rw [isSeparated_iff_nat, isHausdorff_iff, eq_bot_iff]
  refine ⟨fun h x hx ↦ (Submodule.mem_bot R).mp <| h <| (Submodule.mem_iInf _).mpr fun n ↦
      by rw [ofIdealPow_step_nat]; exact SModEq.zero.mp (hx n),
    fun h x hx ↦ (Submodule.mem_bot R).mpr <| h x fun n ↦ SModEq.zero.mpr <|
      by simpa only [ofIdealPow_step_nat] using (Submodule.mem_iInf _).mp hx n⟩
end OfIdealPow

section FilteredHom

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- Pullback of a descending filtration `G` on `N` along an `R`-linear map `f : M →ₗ[R] N`. -/
def comap (f : M →ₗ[R] N) (G : DescendingFiltration R N) : DescendingFiltration R M where
  step i := (G.step i).comap f
  antitone' _ _ hij := Submodule.comap_mono (G.antitone' hij)

lemma comap_def (f : M →ₗ[R] N) (G : DescendingFiltration R N) :
    G.comap f =
      ⟨fun i ↦ (G.step i).comap f,
        fun _ _ hij ↦ Submodule.comap_mono (G.antitone' hij)⟩ := (rfl)

@[simp, grind =] lemma comap_step (f : M →ₗ[R] N) (G : DescendingFiltration R N) (i : ℤ) :
    (G.comap f).step i = (G.step i).comap f := (rfl)

/-- Pullback of a nonnegative filtration along any linear map is nonnegative. -/
theorem IsNonnegative.comap {G : DescendingFiltration R N} (hG : G.IsNonnegative)
    (f : M →ₗ[R] N) : (G.comap f).IsNonnegative := fun i hi ↦ by
  rw [comap_step, hG i hi, Submodule.comap_top]

/-- Predicate that `f : M →ₗ[R] N` is filtered from `F` to `G`
(`F.step i ≤ (G.step i).comap f`). -/
def IsFilteredHom (F : DescendingFiltration R M) (G : DescendingFiltration R N)
    (f : M →ₗ[R] N) : Prop := ∀ i : ℤ, F.step i ≤ (G.step i).comap f

lemma isFilteredHom_def (F : DescendingFiltration R M) (G : DescendingFiltration R N)
    (f : M →ₗ[R] N) :
    IsFilteredHom F G f = (∀ i : ℤ, F.step i ≤ (G.step i).comap f) := (rfl)

@[grind =] lemma isFilteredHom_iff (F : DescendingFiltration R M) (G : DescendingFiltration R N)
    (f : M →ₗ[R] N) :
    IsFilteredHom F G f ↔ ∀ i : ℤ, F.step i ≤ (G.step i).comap f := Iff.rfl

/-- The identity linear map is filtered for any descending filtration `F`. -/
theorem isFilteredHom_id (F : DescendingFiltration R M) :
    IsFilteredHom F F LinearMap.id := fun _ _ hx ↦ hx

/-- The composition of filtered linear maps is filtered. -/
theorem IsFilteredHom.comp {F : DescendingFiltration R M} {G : DescendingFiltration R N}
    {H : DescendingFiltration R P} {g : N →ₗ[R] P} {f : M →ₗ[R] N}
    (hg : IsFilteredHom G H g) (hf : IsFilteredHom F G f) :
    IsFilteredHom F H (g.comp f) :=
  fun i _ hx ↦ (isFilteredHom_iff G H g).mp hg i ((isFilteredHom_iff F G f).mp hf i hx)

/-- Induced degree-`i` associated graded map `F.gr i →ₗ[R] G.gr i` of a filtered map `f`. -/
def grMap (F : DescendingFiltration R M) (G : DescendingFiltration R N) (f : M →ₗ[R] N)
    (hf : IsFilteredHom F G f) (i : ℤ) : F.gr i →ₗ[R] G.gr i :=
  Submodule.mapQ (F.grSubmodule i) (G.grSubmodule i)
    (LinearMap.restrict f ((isFilteredHom_iff F G f).mp hf i))
    (fun _ hx ↦ (isFilteredHom_iff F G f).mp hf (i + 1) hx)

@[simp, grind =] lemma grMap_grMk (F : DescendingFiltration R M) (G : DescendingFiltration R N)
    (f : M →ₗ[R] N) (hf : IsFilteredHom F G f) (i : ℤ) (x : F.step i) :
    grMap F G f hf i (F.grMk i x) = G.grMk i ⟨f x.1, (isFilteredHom_iff F G f).mp hf i x.2⟩ :=
  (rfl)

@[simp] lemma grMap_id (F : DescendingFiltration R M) (i : ℤ) :
    grMap F F LinearMap.id (isFilteredHom_id F) i = LinearMap.id := by ext x; rfl

/-- Functoriality of `grMap` under composition of filtered linear maps. -/
theorem grMap_comp {F : DescendingFiltration R M} {G : DescendingFiltration R N}
    {H : DescendingFiltration R P} {g : N →ₗ[R] P} {f : M →ₗ[R] N}
    (hg : IsFilteredHom G H g) (hf : IsFilteredHom F G f) (i : ℤ) :
    grMap F H (g.comp f) (hg.comp hf) i = (grMap G H g hg i).comp (grMap F G f hf i) := by
  ext x; rfl
end FilteredHom

/-! ### Filtered completion, pullback-of-completion square, and strictness via `gr` -/

section FilteredCompletion
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Canonical quotient transition map `(M ⧸ F.step n) →ₗ[R] (M ⧸ F.step m)` (`m ≤ n`). -/
def transition (F : DescendingFiltration R M) {m n : ℕ} (hmn : m ≤ n) :
    (M ⧸ F.step n) →ₗ[R] (M ⧸ F.step m) :=
  Submodule.factor (F.step_le_step (Int.ofNat_le.mpr hmn))

@[simp, grind =] lemma transition_mk (F : DescendingFiltration R M) {m n : ℕ} (hmn : m ≤ n)
    (x : M) : F.transition hmn (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := (rfl)

/-- Coherent families in `∀ n : ℕ, M ⧸ F.step n` defining the filtered completion. -/
def completionSubmodule (F : DescendingFiltration R M) :
    Submodule R (∀ n : ℕ, M ⧸ F.step n) where
  carrier := { x | ∀ (m n : ℕ) (hmn : m ≤ n), F.transition hmn (x n) = x m }
  zero_mem' := fun _ _ _ ↦ by simp
  add_mem' := fun {_ _} hx hy m n hmn ↦ by simp [hx m n hmn, hy m n hmn]
  smul_mem' := fun _ _ hx m n hmn ↦ by simp [hx m n hmn]

@[simp, grind =] lemma mem_completionSubmodule_iff (F : DescendingFiltration R M)
    (x : ∀ n : ℕ, M ⧸ F.step n) :
    x ∈ F.completionSubmodule ↔
      ∀ (m n : ℕ) (hmn : m ≤ n), F.transition hmn (x n) = x m := Iff.rfl

/-- The filtered completion `varprojlim_n (M ⧸ F.step n)` of `M` with respect to `F`. -/
abbrev Completion (F : DescendingFiltration R M) : Type _ := F.completionSubmodule

/-- Coordinate evaluation `F.Completion →ₗ[R] M ⧸ F.step n` at level `n : ℕ`. -/
def eval (F : DescendingFiltration R M) (n : ℕ) : F.Completion →ₗ[R] (M ⧸ F.step n) where
  toFun x := x.1 n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] lemma eval_apply (F : DescendingFiltration R M) (n : ℕ) (x : F.Completion) :
    F.eval n x = x.1 n := (rfl)

/-- Extensionality for `F.Completion` via levelwise evaluations `F.eval n`. -/
theorem completion_ext {F : DescendingFiltration R M} {x y : F.Completion}
    (h : ∀ n : ℕ, F.eval n x = F.eval n y) : x = y := Subtype.ext (funext h)

@[grind =] lemma transition_eval (F : DescendingFiltration R M) {m n : ℕ} (hmn : m ≤ n)
    (x : F.Completion) : F.transition hmn (F.eval n x) = F.eval m x :=
  (F.mem_completionSubmodule_iff x.1).mp x.2 m n hmn

/-- Canonical `R`-linear completion map `M →ₗ[R] F.Completion`. -/
def toCompletion (F : DescendingFiltration R M) : M →ₗ[R] F.Completion where
  toFun m :=
    ⟨fun _ ↦ Submodule.Quotient.mk m, (F.mem_completionSubmodule_iff _).mpr fun _ _ _ ↦ rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[grind =] lemma eval_toCompletion (F : DescendingFiltration R M) (n : ℕ) (m : M) :
    F.eval n (F.toCompletion m) = Submodule.Quotient.mk m := (rfl)

/-- Every evaluation map `F.eval n : F.Completion →ₗ[R] M ⧸ F.step n` is surjective. -/
theorem eval_surjective (F : DescendingFiltration R M) (n : ℕ) :
    Function.Surjective (F.eval n) := fun q ↦ by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact ⟨F.toCompletion m, rfl⟩

/-- `F.toCompletion` is injective if and only if `F` is separated. -/
theorem toCompletion_injective_iff (F : DescendingFiltration R M) :
    Function.Injective F.toCompletion ↔ F.IsSeparated := by
  rw [← LinearMap.ker_eq_bot, isSeparated_iff_nat]
  refine ⟨fun hker ↦ eq_bot_iff.mpr fun m hm ↦ hker ▸ LinearMap.mem_ker.mpr <|
      completion_ext fun n ↦ by
        rw [eval_toCompletion, map_zero, Submodule.Quotient.mk_eq_zero]
        exact (Submodule.mem_iInf _).mp hm n,
    fun hsep ↦ eq_bot_iff.mpr fun m hm ↦ hsep ▸ (Submodule.mem_iInf _).mpr fun n ↦ by
      have hn := congrArg (F.eval n) (LinearMap.mem_ker.mp hm)
      rwa [eval_toCompletion, map_zero, Submodule.Quotient.mk_eq_zero] at hn⟩

/-- Predicate that `F` is complete, i.e., `F.toCompletion` is bijective. -/
def IsComplete (F : DescendingFiltration R M) : Prop := Function.Bijective F.toCompletion

lemma isComplete_def (F : DescendingFiltration R M) :
    F.IsComplete = Function.Bijective F.toCompletion := (rfl)

@[grind =] lemma isComplete_iff (F : DescendingFiltration R M) :
    F.IsComplete ↔ Function.Bijective F.toCompletion := Iff.rfl

/-- Every complete descending filtration is separated. -/
theorem IsComplete.isSeparated {F : DescendingFiltration R M} (hF : F.IsComplete) :
    F.IsSeparated := F.toCompletion_injective_iff.mp hF.1

/-- Canonical descending filtration on `F.Completion`: `ker (F.eval i.toNat)` (`i ≥ 0`),
and `⊤` (`i < 0`). -/
def completionFiltration (F : DescendingFiltration R M) : DescendingFiltration R F.Completion where
  step i := if 0 ≤ i then LinearMap.ker (F.eval i.toNat) else ⊤
  antitone' i j hij := by
    by_cases hi : 0 ≤ i
    · have hj : 0 ≤ j := hi.trans hij
      simp only [hi, hj, ↓reduceIte]
      intro x hx; rw [LinearMap.mem_ker] at hx ⊢
      rw [← F.transition_eval (Int.toNat_le_toNat hij) x, hx, map_zero]
    · simp only [hi, ↓reduceIte, le_top]

lemma completionFiltration_step_def (F : DescendingFiltration R M) (i : ℤ) :
    F.completionFiltration.step i = if 0 ≤ i then LinearMap.ker (F.eval i.toNat) else ⊤ := (rfl)

@[simp, grind =] lemma mem_completionFiltration_step_of_nonneg (F : DescendingFiltration R M)
    {i : ℤ} (hi : 0 ≤ i) (x : F.Completion) :
    x ∈ F.completionFiltration.step i ↔ F.eval i.toNat x = 0 := by
  simp [completionFiltration_step_def, hi]

@[grind =] lemma mem_completionFiltration_step_nat (F : DescendingFiltration R M) (n : ℕ)
    (x : F.Completion) : x ∈ F.completionFiltration.step n ↔ F.eval n x = 0 := by simp

@[simp, grind =] lemma completionFiltration_step_of_neg (F : DescendingFiltration R M) {i : ℤ}
    (hi : i < 0) : F.completionFiltration.step i = ⊤ := by
  simp [completionFiltration_step_def, not_le.mpr hi]

/-- If `F` is nonnegative, then `F.completionFiltration` is also nonnegative. -/
theorem completionFiltration_isNonnegative {F : DescendingFiltration R M} (hF : F.IsNonnegative) :
    F.completionFiltration.IsNonnegative := fun i hi ↦ by
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rw [eq_top_iff]; intro x _
    rw [F.mem_completionFiltration_step_of_nonneg le_rfl]; change F.eval 0 x = 0
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (F.eval 0 x)
    rw [← hm, Submodule.Quotient.mk_eq_zero, Nat.cast_zero, hF.step_zero]; exact Submodule.mem_top
  · exact F.completionFiltration_step_of_neg hlt

/-- The completion filtration `F.completionFiltration` is unconditionally separated. -/
theorem completionFiltration_isSeparated (F : DescendingFiltration R M) :
    F.completionFiltration.IsSeparated := by
  rw [isSeparated_iff_nat, eq_bot_iff]
  intro x hx; rw [Submodule.mem_bot]
  exact completion_ext fun n ↦ by
    rw [map_zero]
    exact (F.mem_completionFiltration_step_nat n x).mp ((Submodule.mem_iInf _).mp hx n)

/-- The completion filtration `F.completionFiltration` is unconditionally complete. -/
theorem completionFiltration_isComplete (F : DescendingFiltration R M) :
    F.completionFiltration.IsComplete := by
  refine ⟨F.completionFiltration.toCompletion_injective_iff.mpr
      F.completionFiltration_isSeparated, fun y ↦ ?_⟩
  choose a ha using
    fun n : ℕ ↦ Submodule.Quotient.mk_surjective _ (F.completionFiltration.eval n y)
  have hcoh : ∀ {m n : ℕ} (hmn : m ≤ n), F.eval m (a n) = F.eval m (a m) :=
    fun {m n} hmn ↦ by
      have htr := F.completionFiltration.transition_eval hmn y
      rw [← ha n, ← ha m, transition_mk, Submodule.Quotient.eq] at htr
      have hker := (F.mem_completionFiltration_step_nat m _).mp htr
      rwa [map_sub, sub_eq_zero] at hker
  refine ⟨⟨fun n ↦ F.eval n (a n), (F.mem_completionSubmodule_iff _).mpr fun m n hmn ↦ by
      rw [F.transition_eval hmn (a n), hcoh hmn]⟩,
    completion_ext fun n ↦ ?_⟩
  rw [eval_toCompletion, ← ha n, Submodule.Quotient.eq, F.mem_completionFiltration_step_nat n,
    map_sub, sub_eq_zero]; rfl

/-- **Pullback-of-Completion Theorem** in nonnegative degrees: `F.step i` is unconditionally the
preimage of `F.completionFiltration.step i` along `F.toCompletion` for all `i ≥ 0`. -/
theorem step_eq_comap_toCompletion_of_nonneg (F : DescendingFiltration R M) {i : ℤ}
    (hi : 0 ≤ i) : F.step i = (F.completionFiltration.step i).comap F.toCompletion := by
  ext m
  rw [Submodule.mem_comap, F.mem_completionFiltration_step_of_nonneg hi, eval_toCompletion,
    Submodule.Quotient.mk_eq_zero, Int.toNat_of_nonneg hi]

/-- **Pullback-of-Completion Theorem**: for any nonnegative descending filtration `F`, every step
`F.step i` (`i : ℤ`) is the preimage `(F.completionFiltration.step i).comap F.toCompletion`. -/
theorem step_eq_comap_toCompletion {F : DescendingFiltration R M} (hF : F.IsNonnegative) (i : ℤ) :
    F.step i = (F.completionFiltration.step i).comap F.toCompletion := by
  by_cases hi : 0 ≤ i
  · exact F.step_eq_comap_toCompletion_of_nonneg hi
  · rw [hF i (le_of_lt (not_le.mp hi)), F.completionFiltration_step_of_neg (not_le.mp hi),
      Submodule.comap_top]

/-- `F.toCompletion` is a filtered linear map from `F` to `F.completionFiltration` when `F` is
nonnegative. -/
theorem isFilteredHom_toCompletion {F : DescendingFiltration R M} (hF : F.IsNonnegative) :
    IsFilteredHom F F.completionFiltration F.toCompletion := fun i ↦
  (step_eq_comap_toCompletion hF i).le

private lemma subsingleton_gr_of_neg {F : DescendingFiltration R M} (hF : F.IsNonnegative)
    {i : ℤ} (hi : i < 0) : Subsingleton (F.gr i) := ⟨fun a b ↦ by
  obtain ⟨x, rfl⟩ := F.grMk_surjective i a; obtain ⟨y, rfl⟩ := F.grMk_surjective i b
  rw [(F.grMk_eq_zero_iff i x).mpr (by rw [hF (i + 1) (by omega)]; trivial),
    (F.grMk_eq_zero_iff i y).mpr (by rw [hF (i + 1) (by omega)]; trivial)]⟩

/-- For a nonnegative filtration `F`, `F.toCompletion` induces a bijection on associated graded
pieces in every degree `i : ℤ`. -/
theorem gr_toCompletion_bijective {F : DescendingFiltration R M} (hF : F.IsNonnegative) (i : ℤ) :
    Function.Bijective (grMap F F.completionFiltration F.toCompletion
      (isFilteredHom_toCompletion hF) i) := by
  by_cases hi : 0 ≤ i
  · refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz; obtain ⟨x, rfl⟩ := F.grMk_surjective i z
      rw [grMap_grMk, grMk_eq_zero_iff] at hz
      rw [grMk_eq_zero_iff, step_eq_comap_toCompletion hF (i + 1)]; exact hz
    · intro w; obtain ⟨⟨x, hx⟩, rfl⟩ := F.completionFiltration.grMk_surjective i w
      obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (F.eval (i.toNat + 1) x)
      have hm_step : m ∈ F.step i := by
        have htr := F.transition_eval (Nat.le_succ i.toNat) x
        rw [← hm, transition_mk, (F.mem_completionFiltration_step_of_nonneg hi x).mp hx,
          Submodule.Quotient.mk_eq_zero, Int.toNat_of_nonneg hi] at htr
        exact htr
      refine ⟨F.grMk i ⟨m, hm_step⟩, ?_⟩
      rw [grMap_grMk, ← sub_eq_zero, ← map_sub, grMk_eq_zero_iff,
        F.mem_completionFiltration_step_of_nonneg (by omega),
        show (i + 1).toNat = i.toNat + 1 by omega, Submodule.coe_sub, map_sub, eval_toCompletion,
        hm, sub_self]
  · have _ := subsingleton_gr_of_neg hF (not_le.mp hi)
    have _ := subsingleton_gr_of_neg (completionFiltration_isNonnegative hF) (not_le.mp hi)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

/-- Canonical `R`-linear isomorphism `F.gr i ≃ₗ[R] F.completionFiltration.gr i` induced by
`F.toCompletion` for a nonnegative descending filtration `F`. -/
noncomputable def grToCompletionEquiv {F : DescendingFiltration R M} (hF : F.IsNonnegative)
    (i : ℤ) : F.gr i ≃ₗ[R] F.completionFiltration.gr i :=
  LinearEquiv.ofBijective
    (grMap F F.completionFiltration F.toCompletion (isFilteredHom_toCompletion hF) i)
    (gr_toCompletion_bijective hF i)

@[simp, grind =]
lemma grToCompletionEquiv_grMk {F : DescendingFiltration R M} (hF : F.IsNonnegative) (i : ℤ)
    (x : F.step i) :
    grToCompletionEquiv hF i (F.grMk i x) =
      F.completionFiltration.grMk i
        ⟨F.toCompletion x.1,
          (isFilteredHom_iff _ _ _).mp (isFilteredHom_toCompletion hF) i x.2⟩ :=
  (rfl)

/-- Functorial map `F.Completion →ₗ[R] G.Completion` induced by a filtered map `f`. -/
def mapCompletion (F : DescendingFiltration R M) (G : DescendingFiltration R N) (f : M →ₗ[R] N)
    (hf : IsFilteredHom F G f) : F.Completion →ₗ[R] G.Completion where
  toFun x :=
    ⟨fun n ↦ Submodule.mapQ (F.step n) (G.step n) f
        ((isFilteredHom_iff F G f).mp hf n) (F.eval n x),
      (G.mem_completionSubmodule_iff _).mpr fun m n hmn ↦ by
        have htr := F.transition_eval hmn x
        obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (F.eval n x)
        rw [← ha, transition_mk] at htr; rw [← ha, ← htr]; rfl⟩
  map_add' _ _ := completion_ext fun _ ↦ by simp [eval]
  map_smul' _ _ := completion_ext fun _ ↦ by simp [eval]

@[grind =]
lemma eval_mapCompletion (F : DescendingFiltration R M) (G : DescendingFiltration R N)
    (f : M →ₗ[R] N) (hf : IsFilteredHom F G f) (n : ℕ) (x : F.Completion) :
    G.eval n (mapCompletion F G f hf x) =
      Submodule.mapQ (F.step n) (G.step n) f ((isFilteredHom_iff F G f).mp hf n) (F.eval n x) :=
  (rfl)

@[simp, grind =]
lemma mapCompletion_toCompletion (F : DescendingFiltration R M) (G : DescendingFiltration R N)
    (f : M →ₗ[R] N) (hf : IsFilteredHom F G f) (m : M) :
    mapCompletion F G f hf (F.toCompletion m) = G.toCompletion (f m) :=
  completion_ext fun _ ↦ rfl

/-- `mapCompletion F G f hf` is a filtered linear map between completion filtrations. -/
theorem isFilteredHom_mapCompletion (F : DescendingFiltration R M) (G : DescendingFiltration R N)
    (f : M →ₗ[R] N) (hf : IsFilteredHom F G f) :
    IsFilteredHom F.completionFiltration G.completionFiltration (mapCompletion F G f hf) := by
  intro i x hx
  by_cases hi : 0 ≤ i
  · rw [Submodule.mem_comap, G.mem_completionFiltration_step_of_nonneg hi, eval_mapCompletion,
      (F.mem_completionFiltration_step_of_nonneg hi x).mp hx, map_zero]
  · rw [Submodule.mem_comap, G.completionFiltration_step_of_neg (not_le.mp hi)]
    exact Submodule.mem_top

/-- **Strictness via Associated Graded**: if `F` is nonnegative and `grMap F G f hf i` is injective
for all `i ≥ 0`, then `f` is strict (`F.step i = (G.step i).comap f` for all `i : ℤ`). -/
theorem strict_of_grMap_injective {F : DescendingFiltration R M} {G : DescendingFiltration R N}
    {f : M →ₗ[R] N} (hf : IsFilteredHom F G f) (hF : F.IsNonnegative)
    (hgr : ∀ i : ℤ, 0 ≤ i → Function.Injective (grMap F G f hf i)) (i : ℤ) :
    F.step i = (G.step i).comap f := by
  have hnat : ∀ n : ℕ, (G.step n).comap f ≤ F.step n := fun n ↦ by
    induction n with
    | zero => rw [Nat.cast_zero, hF.step_zero]; exact le_top
    | succ n ih =>
      intro m hm
      have hm_n : m ∈ F.step n := ih (G.step_succ_le n hm)
      have hzero : grMap F G f hf n (F.grMk n ⟨m, hm_n⟩) = 0 := by
        rw [grMap_grMk, grMk_eq_zero_iff]; simpa [Nat.cast_add] using hm
      have hmk := hgr n (Int.natCast_nonneg n) (hzero.trans (map_zero _).symm)
      simpa [Nat.cast_add] using (F.grMk_eq_zero_iff n ⟨m, hm_n⟩).mp hmk
  refine le_antisymm ((isFilteredHom_iff F G f).mp hf i) ?_
  by_cases hi : 0 ≤ i
  · simpa only [Int.toNat_of_nonneg hi] using hnat i.toNat
  · rw [hF i (le_of_lt (not_le.mp hi))]; exact le_top

/-- **Injectivity and Strictness via Associated Graded**: if `F` is nonnegative and separated, and
`grMap F G f hf i` is injective for all `i ≥ 0`, then `f` is both injective and strict. -/
theorem injective_and_strict_of_grMap_injective {F : DescendingFiltration R M}
    {G : DescendingFiltration R N} {f : M →ₗ[R] N} (hf : IsFilteredHom F G f)
    (hF_nonneg : F.IsNonnegative) (hF_sep : F.IsSeparated)
    (hgr : ∀ i : ℤ, 0 ≤ i → Function.Injective (grMap F G f hf i)) :
    Function.Injective f ∧ ∀ i : ℤ, F.step i = (G.step i).comap f := by
  have hstrict := strict_of_grMap_injective hf hF_nonneg hgr
  refine ⟨?_, hstrict⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro m hm
  exact F.eq_zero_of_forall_mem_step hF_sep fun n ↦ by
    rw [hstrict n, Submodule.mem_comap, hm]; exact (G.step n).zero_mem

end FilteredCompletion

end DescendingFiltration

end Submodule

/-! ### Arithmetic fracture pullback square and binary Chinese Remainder splitting -/

namespace AdicCompletion

section PrincipalFractureHelpers

variable {R : Type*} [CommRing R]

private noncomputable def principalToLocComp (r : R) (M : Type*) [AddCommGroup M] [Module R M] :
    LocalizedModule (Submonoid.powers r) M →ₗ[R]
      LocalizedModule (Submonoid.powers r) (AdicCompletion (Ideal.span {r}) M) :=
  IsLocalizedModule.map (Submonoid.powers r)
    (LocalizedModule.mkLinearMap (Submonoid.powers r) M)
    (LocalizedModule.mkLinearMap (Submonoid.powers r) (AdicCompletion (Ideal.span {r}) M))
    (AdicCompletion.of (Ideal.span {r}) M)

private lemma principalFracture_comm (r : R) (M : Type*) [AddCommGroup M] [Module R M] (m : M) :
    LocalizedModule.mkLinearMap (Submonoid.powers r) (AdicCompletion (Ideal.span {r}) M)
        (AdicCompletion.of (Ideal.span {r}) M m) =
      principalToLocComp r M (LocalizedModule.mkLinearMap (Submonoid.powers r) M m) :=
  (IsLocalizedModule.map_apply (Submonoid.powers r)
    (LocalizedModule.mkLinearMap (Submonoid.powers r) M)
    (LocalizedModule.mkLinearMap (Submonoid.powers r) (AdicCompletion (Ideal.span {r}) M))
    (AdicCompletion.of (Ideal.span {r}) M) m).symm

private lemma principalFracture_existsUnique {r : R} {M : Type*} [AddCommGroup M] [Module R M]
    (hreg : IsSMulRegular M r) (xHat : AdicCompletion (Ideal.span {r}) M)
    (y : LocalizedModule (Submonoid.powers r) M)
    (hcompat : LocalizedModule.mkLinearMap (Submonoid.powers r)
        (AdicCompletion (Ideal.span {r}) M) xHat =
      principalToLocComp r M y) :
    ∃! m : M, AdicCompletion.of (Ideal.span {r}) M m = xHat ∧
      LocalizedModule.mkLinearMap (Submonoid.powers r) M m = y := by
  let I : Ideal R := Ideal.span {r}; let S : Submonoid R := Submonoid.powers r
  have hregC : IsSMulRegular (AdicCompletion I M) r := hreg.adicCompletion
  have hinjM : Function.Injective (LocalizedModule.mkLinearMap S M) := by
    rw [IsLocalizedModule.injective_iff_isRegular S]; rintro ⟨_, k, rfl⟩; exact hreg.pow k
  have hinjC : Function.Injective (LocalizedModule.mkLinearMap S (AdicCompletion I M)) := by
    rw [IsLocalizedModule.injective_iff_isRegular S]; rintro ⟨_, k, rfl⟩; exact hregC.pow k
  obtain ⟨k, c, hc⟩ := IsLocalizedModule.Away.surj (LocalizedModule.mkLinearMap S M) r y
  have hcb : AdicCompletion.of I M c = r ^ k • xHat := hinjC <| by
    have h1 := congrArg (principalToLocComp r M) hc
    rw [map_smul, ← principalFracture_comm r M c, ← hcompat, ← map_smul] at h1; exact h1.symm
  have hc_eval : AdicCompletion.eval I M k (AdicCompletion.of I M c) = 0 := by
    have hmem : AdicCompletion.of I M c ∈ (I ^ k • ⊤ : Submodule R (AdicCompletion I M)) := by
      rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨xHat, Submodule.mem_top, hcb.symm⟩
    rwa [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton r),
      LinearMap.mem_ker] at hmem
  rw [AdicCompletion.eval_of, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hc_eval
  obtain ⟨m, -, hm⟩ := hc_eval
  have hy : LocalizedModule.mkLinearMap S M m = y :=
    IsLocalizedModule.smul_injective (LocalizedModule.mkLinearMap S M)
      (⟨r ^ k, pow_mem (Submonoid.mem_powers r) k⟩ : S)
      (by change r ^ k • _ = r ^ k • y; rw [← map_smul, hm, hc])
  have hx : AdicCompletion.of I M m = xHat := (hregC.pow k) (by
    change r ^ k • AdicCompletion.of I M m = r ^ k • xHat
    rw [← (AdicCompletion.of I M).map_smul, hm, hcb])
  exact ⟨m, ⟨hx, hy⟩, fun m' hm' ↦ hinjM (hm'.2.trans hy.symm)⟩

end PrincipalFractureHelpers

section ArithmeticFracture

variable (N : ℕ) (M : Type*) [AddCommGroup M]

/-- Canonical `ℤ`-linear map `M[1/N] →ₗ[ℤ] M̂_N[1/N]` induced by `AdicCompletion.of`. -/
noncomputable def arithmeticFractureToLocComp :
    LocalizedModule (Submonoid.powers (N : ℤ)) M →ₗ[ℤ]
      LocalizedModule (Submonoid.powers (N : ℤ)) (AdicCompletion (Ideal.span {(N : ℤ)}) M) :=
  (principalToLocComp (N : ℤ) M).toAddMonoidHom.toIntLinearMap

@[simp, grind =]
lemma arithmeticFractureToLocComp_mk (m : M) (s : Submonoid.powers (N : ℤ)) :
    arithmeticFractureToLocComp N M (LocalizedModule.mk m s) =
      LocalizedModule.mk (AdicCompletion.of (Ideal.span {(N : ℤ)}) M m) s :=
  IsLocalizedModule.map_LocalizedModules (Submonoid.powers (N : ℤ))
    (AdicCompletion.of (Ideal.span {(N : ℤ)}) M) m s

/-- Commutativity of the arithmetic fracture square on elements `m : M`. -/
@[grind =]
theorem arithmeticFracture_comm (m : M) :
    LocalizedModule.mkLinearMap (Submonoid.powers (N : ℤ))
        (AdicCompletion (Ideal.span {(N : ℤ)}) M)
        (AdicCompletion.of (Ideal.span {(N : ℤ)}) M m) =
      arithmeticFractureToLocComp N M
        (LocalizedModule.mkLinearMap (Submonoid.powers (N : ℤ)) M m) :=
  principalFracture_comm (N : ℤ) M m

/-- Product map `M →ₗ[ℤ] M̂_N × M[1/N]` into the two intermediate corners of the arithmetic
fracture square. -/
noncomputable def arithmeticFractureIncl :
    M →ₗ[ℤ] AdicCompletion (Ideal.span {(N : ℤ)}) M ×
      LocalizedModule (Submonoid.powers (N : ℤ)) M :=
  (AdicCompletion.of (Ideal.span {(N : ℤ)}) M).prod
    (LocalizedModule.mkLinearMap (Submonoid.powers (N : ℤ)) M).toAddMonoidHom.toIntLinearMap

@[simp, grind =]
lemma arithmeticFractureIncl_apply (m : M) :
    arithmeticFractureIncl N M m =
      (AdicCompletion.of (Ideal.span {(N : ℤ)}) M m,
        LocalizedModule.mkLinearMap (Submonoid.powers (N : ℤ)) M m) := (rfl)

variable {N M}

private lemma isSMulRegular_of_torsionFree (htors : ∀ m : M, (N : ℤ) • m = 0 → m = 0) :
    IsSMulRegular M (N : ℤ) := fun x y hxy ↦
  sub_eq_zero.mp (htors (x - y) (by rw [smul_sub, show (N : ℤ) • x = (N : ℤ) • y from hxy,
    sub_self]))

/-- **Arithmetic Fracture Pullback Square**: for an `N`-torsion-free abelian group `M`, every
compatible pair `(xHat, y) ∈ M̂_N × M[1/N]` lifts to a unique element `m : M`. -/
theorem arithmeticFracture_existsUnique (htors : ∀ m : M, (N : ℤ) • m = 0 → m = 0)
    (xHat : AdicCompletion (Ideal.span {(N : ℤ)}) M)
    (y : LocalizedModule (Submonoid.powers (N : ℤ)) M)
    (hcompat : LocalizedModule.mkLinearMap (Submonoid.powers (N : ℤ))
        (AdicCompletion (Ideal.span {(N : ℤ)}) M) xHat =
      arithmeticFractureToLocComp N M y) :
    ∃! m : M, AdicCompletion.of (Ideal.span {(N : ℤ)}) M m = xHat ∧
      LocalizedModule.mkLinearMap (Submonoid.powers (N : ℤ)) M m = y :=
  principalFracture_existsUnique (isSMulRegular_of_torsionFree htors) xHat y hcompat

/-- For an `N`-torsion-free abelian group `M`, the diagonal map `M →ₗ[ℤ] M̂_N × M[1/N]` into
the arithmetic fracture corners is injective. -/
theorem arithmeticFractureIncl_injective (htors : ∀ m : M, (N : ℤ) • m = 0 → m = 0) :
    Function.Injective (arithmeticFractureIncl N M) := fun x _ hxy ↦
  (arithmeticFracture_existsUnique htors _ _ (arithmeticFracture_comm N M x)).unique
    ⟨rfl, rfl⟩ ⟨(congrArg Prod.fst hxy).symm, (congrArg Prod.snd hxy).symm⟩

end ArithmeticFracture

section BinaryCRTSplitting

variable {R : Type*} [CommRing R]

private noncomputable def factorIdeal {K L : Ideal R} (hKL : K ≤ L) (M : Type*) [AddCommGroup M]
    [Module R M] : AdicCompletion K M →ₗ[R] AdicCompletion L M :=
  AdicCompletion.lift L
    (fun n ↦ Submodule.factor (Submodule.smul_mono_left (Ideal.pow_right_mono hKL n)) ∘ₗ
      AdicCompletion.eval K M n)
    (fun {_ n} hle ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, AdicCompletion.coe_eval]
      rw [← AdicCompletion.transitionMap_comp_eval_apply K M hle x]
      obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ (x.val n); rw [← hy]; rfl)

private lemma bijective_quotientMulPowProd {I J : Ideal R} (hIJ : I ⊔ J = ⊤) (M : Type*)
    [AddCommGroup M] [Module R M] (n : ℕ) :
    Function.Bijective
      ((Submodule.factor (Submodule.smul_mono_left (Ideal.pow_right_mono Ideal.mul_le_left n) :
          (I * J) ^ n • (⊤ : Submodule R M) ≤ I ^ n • ⊤)).prod
        (Submodule.factor (Submodule.smul_mono_left (Ideal.pow_right_mono Ideal.mul_le_right n) :
          (I * J) ^ n • (⊤ : Submodule R M) ≤ J ^ n • ⊤))) := by
  have hsup : I ^ n ⊔ J ^ n = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.mp (Ideal.isCoprime_iff_sup_eq.mpr hIJ).pow
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : (1 : R) ∈ I ^ n ⊔ J ^ n)
  refine ⟨?_, fun ⟨q₁, q₂⟩ ↦ ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq; obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hmI : m ∈ I ^ n • (⊤ : Submodule R M) := by
      simpa [Submodule.Quotient.mk_eq_zero] using congrArg Prod.fst hq
    have hmJ : m ∈ J ^ n • (⊤ : Submodule R M) := by
      simpa [Submodule.Quotient.mk_eq_zero] using congrArg Prod.snd hq
    have hsmul (K L : Ideal R) {r : R} (hr : r ∈ K) {x : M}
        (hx : x ∈ L • (⊤ : Submodule R M)) : r • x ∈ (K * L) • (⊤ : Submodule R M) :=
      Submodule.smul_induction_on hx
        (fun s hs y _ ↦
          smul_smul r s y ▸ Submodule.smul_mem_smul (Ideal.mul_mem_mul hr hs) trivial)
        (fun u v hu hv ↦ smul_add r u v ▸ Submodule.add_mem _ hu hv)
    rw [Submodule.Quotient.mk_eq_zero, mul_pow,
      show m = a • m + b • m by rw [← add_smul, hab, one_smul]]
    exact Submodule.add_mem _ (hsmul (I ^ n) (J ^ n) ha hmJ)
      (by rw [mul_comm (I ^ n) (J ^ n)]; exact hsmul (J ^ n) (I ^ n) hb hmI)
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    refine ⟨Submodule.Quotient.mk (b • x + a • y), Prod.ext ?_ ?_⟩
    · change Submodule.Quotient.mk (b • x + a • y) = Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq, show b • x + a • y - x = a • (y - x) by
        rw [show b = 1 - a by linear_combination hab, sub_smul, one_smul, smul_sub]; abel]
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    · change Submodule.Quotient.mk (b • x + a • y) = Submodule.Quotient.mk y
      rw [Submodule.Quotient.eq, show b • x + a • y - y = b • (x - y) by
        rw [show a = 1 - b by linear_combination hab, sub_smul, one_smul, smul_sub]; abel]
      exact Submodule.smul_mem_smul hb Submodule.mem_top

private noncomputable def quotientMulPowEquivProd {I J : Ideal R} (hIJ : I ⊔ J = ⊤) (M : Type*)
    [AddCommGroup M] [Module R M] (n : ℕ) :
    (M ⧸ ((I * J) ^ n • (⊤ : Submodule R M))) ≃ₗ[R]
      (M ⧸ (I ^ n • (⊤ : Submodule R M))) × (M ⧸ (J ^ n • (⊤ : Submodule R M))) :=
  LinearEquiv.ofBijective _ (bijective_quotientMulPowProd hIJ M n)

/-- **Binary Chinese Remainder Splitting of Adic Completions**: for comaximal ideals `I ⊔ J = ⊤`
in a commutative ring `R` and any `R`-module `M`, `AdicCompletion (I * J) M` splits canonically as
`AdicCompletion I M × AdicCompletion J M`. -/
noncomputable def mulLinearEquivProd {I J : Ideal R} (hIJ : I ⊔ J = ⊤) (M : Type*)
    [AddCommGroup M] [Module R M] :
    AdicCompletion (I * J) M ≃ₗ[R] AdicCompletion I M × AdicCompletion J M :=
  let fwd : AdicCompletion (I * J) M →ₗ[R] AdicCompletion I M × AdicCompletion J M :=
    (factorIdeal Ideal.mul_le_left M).prod (factorIdeal Ideal.mul_le_right M)
  let lvl (n : ℕ) : AdicCompletion I M × AdicCompletion J M →ₗ[R]
      M ⧸ ((I * J) ^ n • (⊤ : Submodule R M)) :=
    (quotientMulPowEquivProd hIJ M n).symm.toLinearMap ∘ₗ
      ((AdicCompletion.eval I M n).comp (LinearMap.fst R _ _)).prod
        ((AdicCompletion.eval J M n).comp (LinearMap.snd R _ _))
  let hcoh : ∀ {m n : ℕ} (hle : m ≤ n),
      AdicCompletion.transitionMap (I * J) M hle ∘ₗ lvl n = lvl m := fun {m n} hle ↦ by
    apply LinearMap.ext; intro p; apply (quotientMulPowEquivProd hIJ M m).injective
    have hpre := (quotientMulPowEquivProd hIJ M n).apply_symm_apply
      (AdicCompletion.eval I M n p.1, AdicCompletion.eval J M n p.2)
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _
      ((quotientMulPowEquivProd hIJ M n).symm
        (AdicCompletion.eval I M n p.1, AdicCompletion.eval J M n p.2))
    rw [← hx] at hpre
    have hxI : Submodule.Quotient.mk (p := I ^ n • (⊤ : Submodule R M)) x = p.1.val n :=
      congrArg Prod.fst hpre
    have hxJ : Submodule.Quotient.mk (p := J ^ n • (⊤ : Submodule R M)) x = p.2.val n :=
      congrArg Prod.snd hpre
    have hlvl : lvl n p = Submodule.Quotient.mk x := hx.symm
    change quotientMulPowEquivProd hIJ M m (AdicCompletion.transitionMap (I * J) M hle (lvl n p)) =
      quotientMulPowEquivProd hIJ M m ((quotientMulPowEquivProd hIJ M m).symm
        (AdicCompletion.eval I M m p.1, AdicCompletion.eval J M m p.2))
    rw [LinearEquiv.apply_symm_apply, hlvl]
    refine Prod.ext ?_ ?_
    · change Submodule.Quotient.mk x = p.1.val m
      rw [← AdicCompletion.transitionMap_comp_eval_apply I M hle p.1, ← hxI]; rfl
    · change Submodule.Quotient.mk x = p.2.val m
      rw [← AdicCompletion.transitionMap_comp_eval_apply J M hle p.2, ← hxJ]; rfl
  LinearEquiv.ofLinearMap fwd (AdicCompletion.lift (I * J) lvl hcoh)
    (LinearMap.ext fun p ↦ Prod.ext
      (AdicCompletion.ext fun n ↦
        congrArg Prod.fst ((quotientMulPowEquivProd hIJ M n).apply_symm_apply
          (AdicCompletion.eval I M n p.1, AdicCompletion.eval J M n p.2)))
      (AdicCompletion.ext fun n ↦
        congrArg Prod.snd ((quotientMulPowEquivProd hIJ M n).apply_symm_apply
          (AdicCompletion.eval I M n p.1, AdicCompletion.eval J M n p.2))))
    (LinearMap.ext fun x ↦ AdicCompletion.ext fun n ↦
      (quotientMulPowEquivProd hIJ M n).injective
        ((quotientMulPowEquivProd hIJ M n).apply_symm_apply _))

@[simp, grind =]
theorem mulLinearEquivProd_of {I J : Ideal R} (hIJ : I ⊔ J = ⊤) (M : Type*) [AddCommGroup M]
    [Module R M] (m : M) :
    mulLinearEquivProd hIJ M (AdicCompletion.of (I * J) M m) =
      (AdicCompletion.of I M m, AdicCompletion.of J M m) :=
  Prod.ext (AdicCompletion.ext fun _ ↦ rfl) (AdicCompletion.ext fun _ ↦ rfl)

@[simp, grind =]
theorem eval_fst_mulLinearEquivProd {I J : Ideal R} (hIJ : I ⊔ J = ⊤) (M : Type*)
    [AddCommGroup M] [Module R M] (n : ℕ) (x : AdicCompletion (I * J) M) :
    AdicCompletion.eval I M n (mulLinearEquivProd hIJ M x).1 =
      Submodule.factor (Submodule.smul_mono_left (Ideal.pow_right_mono Ideal.mul_le_left n))
        (AdicCompletion.eval (I * J) M n x) := (rfl)

@[simp, grind =]
theorem eval_snd_mulLinearEquivProd {I J : Ideal R} (hIJ : I ⊔ J = ⊤) (M : Type*)
    [AddCommGroup M] [Module R M] (n : ℕ) (x : AdicCompletion (I * J) M) :
    AdicCompletion.eval J M n (mulLinearEquivProd hIJ M x).2 =
      Submodule.factor (Submodule.smul_mono_left (Ideal.pow_right_mono Ideal.mul_le_right n))
        (AdicCompletion.eval (I * J) M n x) := (rfl)

end BinaryCRTSplitting

end AdicCompletion

/-! ### Non-vacuity and sharpness witnesses over `ℤ` -/

namespace Submodule.DescendingFiltration

section FiltrationWitnesses

/-- The `(2)`-adic `ℤ`-indexed descending filtration on `ℤ` is separated. -/
theorem isSeparated_ofIdealPow_two_int :
    (ofIdealPow (Ideal.span {(2 : ℤ)}) ℤ).IsSeparated := by
  rw [isSeparated_iff_nat, eq_bot_iff]
  intro x hx; rw [Submodule.mem_bot]; by_contra hne
  have hmem := (Submodule.mem_iInf _).mp hx x.natAbs
  rw [ofIdealPow_step_nat, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨k, -, hk⟩ := hmem
  have hdvd : (2 : ℤ) ^ x.natAbs ∣ x := ⟨k, by simpa [smul_eq_mul] using hk.symm⟩
  have hle : 2 ^ x.natAbs ≤ x.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp (by simpa using hdvd))
  exact absurd hle (not_le.mpr Nat.lt_two_pow_self)

/-- The `(2)`-adic `ℤ`-indexed descending filtration on `ℤ` is not complete. -/
theorem not_isComplete_ofIdealPow_two_int :
    ¬ (ofIdealPow (Ideal.span {(2 : ℤ)}) ℤ).IsComplete := by
  intro hcomp
  let F := ofIdealPow (Ideal.span {(2 : ℤ)}) ℤ
  have hcop32 : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
  have hcop : ∀ n : ℕ, IsCoprime (3 : ℤ) ((2 : ℤ) ^ n) := fun _ ↦ hcop32.pow_right
  choose a b hab using hcop
  let u : F.Completion := ⟨fun n ↦ Submodule.Quotient.mk (a n),
    (F.mem_completionSubmodule_iff _).mpr fun m n hmn ↦ by
      change Submodule.Quotient.mk (a n) = Submodule.Quotient.mk (a m)
      rw [Submodule.Quotient.eq, ofIdealPow_step_nat, Ideal.span_singleton_pow,
        Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
      have hpow : (2 : ℤ) ^ n = (2 : ℤ) ^ m * (2 : ℤ) ^ (n - m) := by
        rw [← pow_add, Nat.add_sub_of_le hmn]
      refine ⟨a m * (b m - (2 : ℤ) ^ (n - m) * b n) + b m * (a n - a m),
        Submodule.mem_top, ?_⟩
      simp only [smul_eq_mul]
      linear_combination -a m * (hab n - hab m - b n * hpow) + (a n - a m) * hab m⟩
  obtain ⟨z, hz⟩ := hcomp.2 u
  have h3z : (3 : ℤ) • z = 1 :=
    (F.toCompletion_injective_iff.mpr isSeparated_ofIdealPow_two_int) <| completion_ext fun n ↦ by
      rw [map_smul, hz, map_smul, eval_toCompletion]
      change (3 : ℤ) • Submodule.Quotient.mk (a n) = Submodule.Quotient.mk (1 : ℤ)
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, ofIdealPow_step_nat,
        Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists]
      refine ⟨-b n, Submodule.mem_top, ?_⟩; simp only [smul_eq_mul]; linear_combination -hab n
  simp only [smul_eq_mul] at h3z; omega

/-- The constant zero descending filtration on `ℤ` is neither nonnegative nor exhaustive. -/
theorem not_isNonnegative_bot_int :
    ¬ (⟨fun _ ↦ (⊥ : Submodule ℤ ℤ), fun _ _ _ ↦ le_rfl⟩ :
        DescendingFiltration ℤ ℤ).IsNonnegative ∧
      ¬ (⟨fun _ ↦ (⊥ : Submodule ℤ ℤ), fun _ _ _ ↦ le_rfl⟩ :
          DescendingFiltration ℤ ℤ).IsExhaustive := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : (⊥ : Submodule ℤ ℤ) = ⊤ := h 0 le_rfl
    exact one_ne_zero ((Submodule.mem_bot ℤ).mp (h0.symm ▸ Submodule.mem_top))
  · have h1 : (1 : ℤ) ∈ (⨆ _ : ℤ, (⊥ : Submodule ℤ ℤ)) :=
      h.symm ▸ Submodule.mem_top
    simp only [iSup_bot, Submodule.mem_bot] at h1; exact one_ne_zero h1

/-- Sharpness counterexample for `injective_and_strict_of_grMap_injective`: dropping
`F.IsSeparated` on `ℤ × ℤ` allows a filtered map (`LinearMap.fst`) with bijective associated
graded in every degree `i : ℤ` that fails to be injective. -/
theorem not_injective_fst_of_not_isSeparated :
    ∃ (F : DescendingFiltration ℤ (ℤ × ℤ)) (G : DescendingFiltration ℤ ℤ)
      (hf : IsFilteredHom F G (LinearMap.fst ℤ ℤ ℤ)),
      F.IsNonnegative ∧ G.IsNonnegative ∧ G.IsSeparated ∧ ¬ F.IsSeparated ∧
        (∀ i : ℤ, Function.Bijective (grMap F G (LinearMap.fst ℤ ℤ ℤ) hf i)) ∧
        ¬ Function.Injective (LinearMap.fst ℤ ℤ ℤ) := by
  let G : DescendingFiltration ℤ ℤ := ofIdealPow (Ideal.span {(2 : ℤ)}) ℤ
  let f : ℤ × ℤ →ₗ[ℤ] ℤ := LinearMap.fst ℤ ℤ ℤ
  let F : DescendingFiltration ℤ (ℤ × ℤ) := G.comap f
  have hf : IsFilteredHom F G f := fun _ _ hx ↦ hx
  refine ⟨F, G, hf, (isNonnegative_ofIdealPow _ _).comap f, isNonnegative_ofIdealPow _ _,
    isSeparated_ofIdealPow_two_int, ?_, ?_, ?_⟩
  · intro hsep
    have h01 : ((0 : ℤ), (1 : ℤ)) = (0, 0) :=
      F.eq_zero_of_forall_mem_step hsep fun n ↦ by
        rw [comap_step, Submodule.mem_comap]; exact (G.step n).zero_mem
    exact one_ne_zero (congrArg Prod.snd h01)
  · intro i
    refine ⟨?_, fun w ↦ by
      obtain ⟨⟨y, hy⟩, rfl⟩ := G.grMk_surjective i w
      exact ⟨F.grMk i ⟨(y, 0), hy⟩, rfl⟩⟩
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz; obtain ⟨x, rfl⟩ := F.grMk_surjective i z
    rw [grMap_grMk, grMk_eq_zero_iff] at hz; exact (F.grMk_eq_zero_iff i x).mpr hz
  · intro hinj
    have h01 : ((0 : ℤ), (1 : ℤ)) = (0, 0) := hinj (rfl : f (0, 1) = f (0, 0))
    exact one_ne_zero (congrArg Prod.snd h01)

end FiltrationWitnesses

end Submodule.DescendingFiltration

namespace AdicCompletion

section ArithmeticWitnesses

private abbrev PruferModel (R : Type*) [CommRing R] (r : R) : Type _ :=
  Localization.Away r ⧸ LinearMap.range (Algebra.linearMap R (Localization.Away r))

private lemma nontrivial_pruferModel {R : Type*} [CommRing R] {r : R}
    (hr : IsRegular r) (hnu : ¬ IsUnit r) : Nontrivial (PruferModel R r) := by
  have _ : Nontrivial R := ⟨⟨1, 0, fun h ↦ hnu ⟨⟨r, 0, by rw [mul_zero, h],
    by rw [zero_mul, h]⟩, rfl⟩⟩⟩
  refine ⟨⟨Submodule.Quotient.mk (IsLocalization.Away.invSelf r), 0, fun h ↦ hnu ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at h; obtain ⟨z, hz⟩ := h
  refine isUnit_iff_exists_inv.mpr ⟨z, IsLocalization.injective (Localization.Away r)
    (Submonoid.powers_le.mpr (isRegular_iff_mem_nonZeroDivisors.mp hr)) ?_⟩
  rw [map_mul, Algebra.linearMap_apply] at *; rw [hz, IsLocalization.Away.mul_invSelf, map_one]

private lemma subsingleton_loc_pruferModel {R : Type*} [CommRing R] (r : R) :
    Subsingleton (LocalizedModule (Submonoid.powers r) (PruferModel R r)) := by
  rw [LocalizedModule.subsingleton_iff]; intro q
  induction q using Submodule.Quotient.induction_on with | H x =>
  obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj r x
  refine ⟨r ^ n, pow_mem (Submonoid.mem_powers r) n, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  exact ⟨c, by rw [Algebra.linearMap_apply, ← hc, Algebra.smul_def, map_pow, mul_comm]⟩

private lemma subsingleton_comp_pruferModel {R : Type*} [CommRing R] (r : R) :
    Subsingleton (AdicCompletion (Ideal.span {r}) (PruferModel R r)) := by
  have hsurj : Function.Surjective (fun q : PruferModel R r ↦ r • q) := fun q ↦ by
    induction q using Submodule.Quotient.induction_on with | H x =>
    obtain ⟨y, rfl⟩ := (TauCeti.bijective_smul_of_localizationAwayModule
      (R := R) (M := Localization.Away r) (r := r)).2 x
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  refine ⟨fun a b ↦ AdicCompletion.ext fun n ↦ ?_⟩
  have _ : Subsingleton (PruferModel R r ⧸
      ((Ideal.span {r}) ^ n • ⊤ : Submodule R (PruferModel R r))) := by
    rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]; intro q _
    obtain ⟨p, hp⟩ := (hsurj.iterate n) q; rw [smul_iterate] at hp
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨p, Submodule.mem_top, hp⟩
  exact Subsingleton.elim _ _

/-- Positive arithmetic fracture witness at `(ℤ, 2)`: nontrivial corners, injective product map,
and unique lifting of the compatible pair `(of 1, mk 1 1)`. -/
theorem int_two_arithmeticFracture_witness :
    Nontrivial (AdicCompletion (Ideal.span {(2 : ℤ)}) ℤ) ∧
      Nontrivial (LocalizedModule (Submonoid.powers (2 : ℤ)) ℤ) ∧
      Function.Injective (arithmeticFractureIncl 2 ℤ) ∧
      (∃! m : ℤ, AdicCompletion.of (Ideal.span {(2 : ℤ)}) ℤ m =
          AdicCompletion.of (Ideal.span {(2 : ℤ)}) ℤ 1 ∧
        LocalizedModule.mkLinearMap (Submonoid.powers (2 : ℤ)) ℤ m =
          LocalizedModule.mkLinearMap (Submonoid.powers (2 : ℤ)) ℤ 1) := by
  have htors : ∀ m : ℤ, ((2 : ℕ) : ℤ) • m = 0 → m = 0 := fun m hm ↦ by
    simp only [Nat.cast_ofNat, smul_eq_mul] at hm; omega
  refine ⟨⟨⟨AdicCompletion.of _ ℤ 1, 0, fun h10 ↦ ?_⟩⟩,
    ⟨⟨LocalizedModule.mk (1 : ℤ) 1, 0, fun h10 ↦ ?_⟩⟩,
    arithmeticFractureIncl_injective htors,
    arithmeticFracture_existsUnique htors _ _ (arithmeticFracture_comm 2 ℤ 1)⟩
  · have h1 := congrArg (AdicCompletion.eval (Ideal.span {(2 : ℤ)}) ℤ 1) h10
    rw [eval_of, (AdicCompletion.eval (Ideal.span {(2 : ℤ)}) ℤ 1).map_zero, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, pow_one, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at h1
    obtain ⟨k, -, hk⟩ := h1; simp only [smul_eq_mul] at hk; omega
  · rw [← LocalizedModule.zero_mk (1 : Submonoid.powers (2 : ℤ)), LocalizedModule.mk_eq] at h10
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := h10
    simp only [one_smul, smul_zero, Submonoid.smul_def, smul_eq_mul, mul_one] at hk
    exact pow_ne_zero k (by decide : (2 : ℤ) ≠ 0) hk

/-- Negative arithmetic fracture sharpness witness on the Prüfer `2`-group `ℤ[1/2] ⧸ ℤ`:
dropping `2`-torsion-freeness yields a nontrivial abelian group whose map
`arithmeticFractureIncl 2` is not injective. -/
theorem exists_nontrivial_not_injective_arithmeticFractureIncl_two :
    ∃ (P : Type) (inst : AddCommGroup P),
      Nontrivial P ∧ ¬ Function.Injective (@arithmeticFractureIncl 2 P inst) := by
  have hreg2 : IsRegular (2 : ℤ) := isRegular_iff_ne_zero.mpr (by decide)
  have hnu2 : ¬ IsUnit (2 : ℤ) := fun h ↦ by
    rcases Int.isUnit_iff.mp h with h1 | h1 <;> exact absurd h1 (by decide)
  have hnt : Nontrivial (PruferModel ℤ (2 : ℤ)) := nontrivial_pruferModel hreg2 hnu2
  have hsubLoc : Subsingleton (LocalizedModule (Submonoid.powers (2 : ℤ))
      (PruferModel ℤ (2 : ℤ))) := by
    convert subsingleton_loc_pruferModel (2 : ℤ); exact Subsingleton.elim _ _
  have hsubComp : Subsingleton (AdicCompletion (Ideal.span {(2 : ℤ)})
      (PruferModel ℤ (2 : ℤ))) := by
    convert subsingleton_comp_pruferModel (2 : ℤ); exact Subsingleton.elim _ _
  refine ⟨PruferModel ℤ (2 : ℤ), inferInstance, hnt, fun hinj ↦ ?_⟩
  obtain ⟨x, y, hxy⟩ := hnt; exact hxy (hinj (Subsingleton.elim _ _))

/-- Positive binary CRT witness over `ℤ`: `(2)` and `(3)` are comaximal, giving a nontrivial
splitting `AdicCompletion ((2) * (3)) ℤ ≃ₗ[ℤ]`
`AdicCompletion (2) ℤ × AdicCompletion (3) ℤ`. -/
theorem int_six_mulLinearEquivProd_witness :
    ∃ h23 : (Ideal.span {(2 : ℤ)} : Ideal ℤ) ⊔ Ideal.span {(3 : ℤ)} = ⊤,
      Nontrivial (AdicCompletion (Ideal.span {(2 : ℤ)} * Ideal.span {(3 : ℤ)}) ℤ) ∧
        mulLinearEquivProd h23 ℤ (AdicCompletion.of _ ℤ 1) =
          (AdicCompletion.of (Ideal.span {(2 : ℤ)}) ℤ 1,
            AdicCompletion.of (Ideal.span {(3 : ℤ)}) ℤ 1) := by
  have h23 : (Ideal.span {(2 : ℤ)} : Ideal ℤ) ⊔ Ideal.span {(3 : ℤ)} = ⊤ := by
    rw [eq_top_iff]; intro x _
    have h1 : (1 : ℤ) ∈ (Ideal.span {(2 : ℤ)} : Ideal ℤ) ⊔ Ideal.span {(3 : ℤ)} :=
      Submodule.mem_sup.mpr ⟨-2, Ideal.mem_span_singleton.mpr ⟨-1, by norm_num⟩,
        3, Ideal.mem_span_singleton.mpr ⟨1, by norm_num⟩, by norm_num⟩
    simpa only [mul_one] using Ideal.mul_mem_left _ x h1
  refine ⟨h23, ?_, mulLinearEquivProd_of h23 ℤ 1⟩
  obtain ⟨a, b, hab⟩ := int_two_arithmeticFracture_witness.1
  exact ⟨⟨(mulLinearEquivProd h23 ℤ).symm (a, 0), (mulLinearEquivProd h23 ℤ).symm (b, 0),
    fun h ↦ hab <| congrArg Prod.fst <| (mulLinearEquivProd h23 ℤ).symm.injective h⟩⟩

/-- Negative comaximality witness over `ℤ`: `(2)` and `(4)` are not comaximal. -/
theorem span_two_sup_span_four_ne_top :
    (Ideal.span {(2 : ℤ)} : Ideal ℤ) ⊔ Ideal.span {(4 : ℤ)} ≠ ⊤ := fun h ↦ by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp ha
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hb; omega

end ArithmeticWitnesses

end AdicCompletion
