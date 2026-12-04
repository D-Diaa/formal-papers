module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.AbelRuffini
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Topology.Order.IntermediateValue

/-!
# Radical Field Towers, Galois's Solvability Criterion, and an Explicit Quintic

This module develops radical field extensions and radical towers, proves both directions of
Galois's solvability criterion in characteristic zero, establishes the solvability threshold
for symmetric and alternating groups (`n ≥ 5` vs. `n ≤ 4`), and exhibits the explicit
irreducible rational quintic `X ^ 5 - 4 * X + 2` with Galois group `Equiv.Perm (Fin 5)`
which is not solvable by radicals. All results are proved under standard Lean axioms.

## Main definitions and results

* `IsSimpleRadicalStep`, `RadicalTower`, `IsRadicalExtension`, `isRadicalExtension_normalClosure`.
* `IsSolvableByRadicals`, `isSolvableByRadicals_iff_rootSet_subset_solvableByRad`.
* `isSolvable_gal_of_isSolvableByRadicals`, `isSolvableByRadicals_of_isSolvable_gal`,
  `isSolvableByRadicals_iff_isSolvable_gal`.
* `not_isSolvable_perm_fin`, `not_isSolvable_alternatingGroup_fin`,
  `isSolvable_perm_fin_of_le_four`.
* `quinticOverQ`, `quinticOverQ_gal_mulEquiv_perm_fin_five`,
  `quinticOverQ_not_isSolvableByRadicals`, `exists_quinticOverQ_notSolvableByRadicals`.
-/

public section

namespace FieldTheory.KummerKrullRadical

open Polynomial
open scoped IntermediateField

universe u v w

/-! ### Section 1: Simple radical steps, radical towers, and radical extensions -/

section SimpleStep

variable {K : Type u} [Field K] {E : Type v} [Field E] [Algebra K E]

/-- A simple radical step: `M₂ = M₁ ⊔ K⟮α⟯` for some `α : E` and `n > 0` with `α ^ n ∈ M₁`. -/
def IsSimpleRadicalStep (M₁ M₂ : IntermediateField K E) : Prop :=
  ∃ (α : E) (n : ℕ), 0 < n ∧ α ^ n ∈ M₁ ∧ M₂ = M₁ ⊔ IntermediateField.adjoin K {α}

/-- Definitional unfolding of `IsSimpleRadicalStep`. -/
theorem isSimpleRadicalStep_def (M₁ M₂ : IntermediateField K E) :
    IsSimpleRadicalStep M₁ M₂ ↔
      ∃ (α : E) (n : ℕ), 0 < n ∧ α ^ n ∈ M₁ ∧ M₂ = M₁ ⊔ IntermediateField.adjoin K {α} := by rfl

/-- Characterization of `IsSimpleRadicalStep`. -/
theorem isSimpleRadicalStep_iff {M₁ M₂ : IntermediateField K E} :
    IsSimpleRadicalStep M₁ M₂ ↔
      ∃ (α : E) (n : ℕ), 0 < n ∧ α ^ n ∈ M₁ ∧ M₂ = M₁ ⊔ IntermediateField.adjoin K {α} := by rfl

/-- Every intermediate field forms a trivial simple radical step to itself. -/
theorem IsSimpleRadicalStep.refl (M : IntermediateField K E) : IsSimpleRadicalStep M M :=
  ⟨0, 1, Nat.one_pos, by simp, by rw [eq_comm, sup_eq_left, IntermediateField.adjoin_le_iff]; simp⟩

/-- A simple radical step is monotone (`M₁ ≤ M₂`). -/
theorem IsSimpleRadicalStep.le {M₁ M₂ : IntermediateField K E}
    (h : IsSimpleRadicalStep M₁ M₂) : M₁ ≤ M₂ := by
  rcases h with ⟨_, _, -, -, rfl⟩; exact le_sup_left

/-- Simple radical steps are preserved under `K`-algebra homomorphisms. -/
theorem IsSimpleRadicalStep.map {E' : Type w} [Field E'] [Algebra K E'] (f : E →ₐ[K] E')
    {M₁ M₂ : IntermediateField K E} (h : IsSimpleRadicalStep M₁ M₂) :
    IsSimpleRadicalStep (M₁.map f) (M₂.map f) := by
  rcases h with ⟨α, n, hn, hα, rfl⟩
  exact ⟨f α, n, hn, by rw [← map_pow]; exact ⟨α ^ n, hα, rfl⟩,
    by rw [IntermediateField.map_sup, IntermediateField.adjoin_map, Set.image_singleton]⟩

/-- Compositum on the left preserves simple radical steps. -/
theorem IsSimpleRadicalStep.sup_left (L : IntermediateField K E) {M₁ M₂ : IntermediateField K E}
    (h : IsSimpleRadicalStep M₁ M₂) : IsSimpleRadicalStep (L ⊔ M₁) (L ⊔ M₂) := by
  rcases h with ⟨α, n, hn, hα, rfl⟩
  exact ⟨α, n, hn, (le_sup_right : M₁ ≤ L ⊔ M₁) hα, by rw [sup_assoc]⟩

private theorem finiteDimensional_sup (M₁ M₂ : IntermediateField K E)
    [h₁ : FiniteDimensional K M₁] [h₂ : FiniteDimensional K M₂] :
    FiniteDimensional K (M₁ ⊔ M₂ : IntermediateField K E) := by
  let f : Bool → IntermediateField K E := fun b => if b then M₂ else M₁
  have hpair : (M₁ ⊔ M₂ : IntermediateField K E) = ⨆ b ∈ (Finset.univ : Finset Bool), f b := by
    simp [f, iSup_bool_eq, sup_comm]
  rw [hpair]
  exact IntermediateField.finiteDimensional_iSup_of_finset' fun b _ => by
    cases b; · simpa [f] using h₁
    · simpa [f] using h₂

/-- A simple radical step above a finite-dimensional intermediate field is finite-dimensional. -/
theorem IsSimpleRadicalStep.finiteDimensional {M₁ M₂ : IntermediateField K E}
    [FiniteDimensional K M₁] (h : IsSimpleRadicalStep M₁ M₂) : FiniteDimensional K M₂ := by
  rcases h with ⟨α, n, hn, hα, rfl⟩
  have hα_int_M₁ : IsIntegral M₁ α :=
    ⟨X ^ n - C ⟨α ^ n, hα⟩, Polynomial.monic_X_pow_sub_C _ (Nat.ne_of_gt hn), by
      simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]⟩
  have : Algebra.IsIntegral K M₁ := Algebra.IsIntegral.of_finite K M₁
  have : FiniteDimensional K (IntermediateField.adjoin K ({α} : Set E)) :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_trans α hα_int_M₁)
  exact finiteDimensional_sup M₁ (IntermediateField.adjoin K {α})

/-- A simple radical step above a subfield of `solvableByRad` remains inside `solvableByRad`. -/
theorem IsSimpleRadicalStep.le_solvableByRad {M₁ M₂ : IntermediateField K E}
    (h : IsSimpleRadicalStep M₁ M₂) (hM₁ : M₁ ≤ solvableByRad K E) :
    M₂ ≤ solvableByRad K E := by
  rcases h with ⟨α, n, hn, hα, rfl⟩
  refine sup_le hM₁ (IntermediateField.adjoin_le_iff.mpr ?_)
  rintro _ rfl; exact solvableByRad.rad_mem (Nat.ne_of_gt hn) (hM₁ hα)

end SimpleStep

/-- A finite tower of simple radical extensions inside `E / K` starting from `⊥`. -/
structure RadicalTower (K : Type u) [Field K] (E : Type v) [Field E] [Algebra K E] where
  /-- Number of radical steps in the tower. -/
  length : ℕ
  /-- The intermediate fields along the tower, indexed by `0, 1, …, length`. -/
  step : Fin (length + 1) → IntermediateField K E
  /-- The base of the tower is `⊥`. -/
  bot_eq : step 0 = ⊥
  /-- Each consecutive pair of fields is a simple radical step. -/
  step_isRadical : ∀ i : Fin length, IsSimpleRadicalStep (step i.castSucc) (step i.succ)

/-- The trivial zero-step radical tower at `⊥`. -/
def RadicalTower.trivial (K : Type u) [Field K] (E : Type v) [Field E] [Algebra K E] :
    RadicalTower K E where
  length := 0
  step := fun _ => ⊥
  bot_eq := rfl
  step_isRadical := fun i => Fin.elim0 i

/-- Length of the trivial radical tower. -/
@[simp]
theorem RadicalTower.length_trivial (K : Type u) [Field K] (E : Type v) [Field E] [Algebra K E] :
    (RadicalTower.trivial K E).length = 0 := by rfl

/-- The top intermediate field of a `RadicalTower`. -/
def RadicalTower.top {K : Type u} [Field K] {E : Type v} [Field E] [Algebra K E]
    (T : RadicalTower K E) : IntermediateField K E :=
  T.step (Fin.last T.length)

/-- Top field of the trivial radical tower is `⊥`. -/
@[simp]
theorem RadicalTower.top_trivial (K : Type u) [Field K] (E : Type v) [Field E] [Algebra K E] :
    (RadicalTower.trivial K E).top = ⊥ := by rfl

/-- An intermediate field `M` of `E / K` is a radical extension if it is the top of a tower. -/
def IsRadicalExtension (K : Type u) [Field K] {E : Type v} [Field E] [Algebra K E]
    (M : IntermediateField K E) : Prop :=
  ∃ T : RadicalTower K E, T.top = M

/-- Definitional unfolding of `IsRadicalExtension`. -/
theorem isRadicalExtension_def (K : Type u) [Field K] {E : Type v} [Field E] [Algebra K E]
    (M : IntermediateField K E) :
    IsRadicalExtension K M ↔ ∃ T : RadicalTower K E, T.top = M := by rfl

/-- The base field `⊥` is a radical extension. -/
theorem isRadicalExtension_bot (K : Type u) [Field K] (E : Type v) [Field E] [Algebra K E] :
    IsRadicalExtension K (⊥ : IntermediateField K E) :=
  ⟨RadicalTower.trivial K E, RadicalTower.top_trivial K E⟩

section RadicalTowerAPI

variable {K : Type u} [Field K] {E : Type v} [Field E] [Algebra K E]

/-- Definitional equality for `RadicalTower.top`. -/
theorem RadicalTower.top_def (T : RadicalTower K E) : T.top = T.step (Fin.last T.length) := by rfl

/-- The steps of a `RadicalTower` form a monotone chain of intermediate fields. -/
theorem RadicalTower.step_mono (T : RadicalTower K E) : Monotone T.step := by
  intro i j hij
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hij
  induction k generalizing j with
  | zero => have hEq : i = j := Fin.ext (by omega); subst hEq; exact le_rfl
  | succ k ih =>
    have hjlt := j.isLt
    have hlt : i.1 + k < T.length := by omega
    let j' : Fin (T.length + 1) := ⟨i.1 + k, by omega⟩
    have hle1 : T.step i ≤ T.step j' := ih (j := j') (Fin.mk_le_mk.mpr (by omega)) rfl
    have hstep := (T.step_isRadical ⟨i.1 + k, hlt⟩).le
    rw [show j = (⟨i.1 + k, hlt⟩ : Fin T.length).succ from Fin.ext (by simp; omega)]
    exact hle1.trans hstep

/-- Every step of a `RadicalTower` is contained in its top field. -/
@[simp]
theorem RadicalTower.le_top (T : RadicalTower K E) (i : Fin (T.length + 1)) :
    T.step i ≤ T.top :=
  T.step_mono (Fin.le_last i)

private def snocStep (T : RadicalTower K E) (M : IntermediateField K E) :
    Fin (T.length + 2) → IntermediateField K E :=
  fun i => if h : i.1 ≤ T.length then T.step ⟨i.1, Nat.lt_succ_of_le h⟩ else M

private theorem snocStep_isRadical (T : RadicalTower K E) {M : IntermediateField K E}
    (h : IsSimpleRadicalStep T.top M) (i : Fin (T.length + 1)) :
    IsSimpleRadicalStep (snocStep T M i.castSucc) (snocStep T M i.succ) := by
  have hilt := i.isLt
  by_cases hlt : i.1 < T.length
  · have h1 : i.castSucc.1 ≤ T.length := by simp; omega
    have h2 : i.succ.1 ≤ T.length := by simp; omega
    simp only [snocStep, h1, h2, ↓reduceDIte]; exact T.step_isRadical ⟨i.1, hlt⟩
  · have h1 : i.castSucc.1 ≤ T.length := by simp; omega
    have h2 : ¬ i.succ.1 ≤ T.length := by simp; omega
    simp only [snocStep, h1, h2, ↓reduceDIte]
    have hs : T.step ⟨i.castSucc.1, Nat.lt_succ_of_le h1⟩ = T.top := by
      rw [RadicalTower.top_def]; congr 1; exact Fin.ext (by simp; omega)
    rw [hs]; exact h

/-- Append one simple radical step to the top of a `RadicalTower`. -/
def RadicalTower.snoc (T : RadicalTower K E) {M : IntermediateField K E}
    (h : IsSimpleRadicalStep T.top M) : RadicalTower K E where
  length := T.length + 1
  step := snocStep T M
  bot_eq := by simp [snocStep, T.bot_eq]
  step_isRadical := snocStep_isRadical T h

/-- Length of `RadicalTower.snoc`. -/
@[simp]
theorem RadicalTower.length_snoc (T : RadicalTower K E) {M : IntermediateField K E}
    (h : IsSimpleRadicalStep T.top M) : (T.snoc h).length = T.length + 1 := by rfl

/-- Top field of `RadicalTower.snoc`. -/
@[simp]
theorem RadicalTower.top_snoc (T : RadicalTower K E) {M : IntermediateField K E}
    (h : IsSimpleRadicalStep T.top M) : (T.snoc h).top = M := by
  simp [RadicalTower.top, RadicalTower.snoc, snocStep]

private def appendStep (T₁ T₂ : RadicalTower K E) :
    Fin (T₁.length + T₂.length + 1) → IntermediateField K E :=
  fun i => if h : i.1 ≤ T₁.length then T₁.step ⟨i.1, Nat.lt_succ_of_le h⟩
    else T₁.top ⊔ T₂.step ⟨i.1 - T₁.length, by have := i.isLt; omega⟩

private theorem appendStep_isRadical (T₁ T₂ : RadicalTower K E)
    (i : Fin (T₁.length + T₂.length)) :
    IsSimpleRadicalStep (appendStep T₁ T₂ i.castSucc) (appendStep T₁ T₂ i.succ) := by
  have hilt := i.isLt
  by_cases h1 : i.1 < T₁.length
  · have hle1 : i.castSucc.1 ≤ T₁.length := by simp; omega
    have hle2 : i.succ.1 ≤ T₁.length := by simp; omega
    simp only [appendStep, hle1, hle2, ↓reduceDIte]; exact T₁.step_isRadical ⟨i.1, h1⟩
  · by_cases hEq : i.1 = T₁.length
    · have hle1 : i.castSucc.1 ≤ T₁.length := by simp; omega
      have hgt2 : ¬ i.succ.1 ≤ T₁.length := by simp; omega
      simp only [appendStep, hle1, hgt2, ↓reduceDIte]
      have h0 : 0 < T₂.length := by omega
      have hs1 : T₁.step ⟨i.castSucc.1, Nat.lt_succ_of_le hle1⟩ = T₁.top ⊔ T₂.step 0 := by
        rw [T₂.bot_eq, sup_bot_eq, RadicalTower.top_def]; congr 1; exact Fin.ext (by simp [hEq])
      have hs2 : (⟨i.succ.1 - T₁.length, by simp; omega⟩ : Fin (T₂.length + 1)) =
          (⟨0, h0⟩ : Fin T₂.length).succ := Fin.ext (by simp [hEq])
      rw [hs1, hs2]; exact (T₂.step_isRadical ⟨0, h0⟩).sup_left T₁.top
    · have hgt1 : ¬ i.castSucc.1 ≤ T₁.length := by simp; omega
      have hgt2 : ¬ i.succ.1 ≤ T₁.length := by simp; omega
      simp only [appendStep, hgt1, hgt2, ↓reduceDIte]
      have hj : i.1 - T₁.length < T₂.length := by omega
      have hc1 : (⟨i.castSucc.1 - T₁.length, by simp; omega⟩ : Fin (T₂.length + 1)) =
          (⟨i.1 - T₁.length, hj⟩ : Fin T₂.length).castSucc := Fin.ext (by simp)
      have hc2 : (⟨i.succ.1 - T₁.length, by simp; omega⟩ : Fin (T₂.length + 1)) =
          (⟨i.1 - T₁.length, hj⟩ : Fin T₂.length).succ := Fin.ext (by simp; omega)
      rw [hc1, hc2]; exact (T₂.step_isRadical ⟨i.1 - T₁.length, hj⟩).sup_left T₁.top

/-- Concatenate two radical towers by taking the compositum of the second tower with `T₁.top`. -/
def RadicalTower.append (T₁ T₂ : RadicalTower K E) : RadicalTower K E where
  length := T₁.length + T₂.length
  step := appendStep T₁ T₂
  bot_eq := by simp [appendStep, T₁.bot_eq]
  step_isRadical := appendStep_isRadical T₁ T₂

/-- Length of `RadicalTower.append`. -/
@[simp]
theorem RadicalTower.length_append (T₁ T₂ : RadicalTower K E) :
    (T₁.append T₂).length = T₁.length + T₂.length := by rfl

/-- Top field of `RadicalTower.append` is `T₁.top ⊔ T₂.top`. -/
@[simp]
theorem RadicalTower.top_append (T₁ T₂ : RadicalTower K E) :
    (T₁.append T₂).top = T₁.top ⊔ T₂.top := by
  simp only [RadicalTower.top, RadicalTower.append, appendStep, Fin.val_last]
  split_ifs with h
  · have h2 : T₂.length = 0 := by omega
    have htop2 : T₂.step (Fin.last T₂.length) = ⊥ := by
      rw [show Fin.last T₂.length = 0 from Fin.ext (by simp [h2]), T₂.bot_eq]
    rw [htop2, sup_bot_eq]; congr 1; exact Fin.ext (by simp [h2])
  · congr 2; exact Fin.ext (by simp)

/-- Transport a `RadicalTower` along a `K`-algebra homomorphism. -/
def RadicalTower.map {E' : Type w} [Field E'] [Algebra K E'] (f : E →ₐ[K] E')
    (T : RadicalTower K E) : RadicalTower K E' where
  length := T.length
  step := fun i => (T.step i).map f
  bot_eq := by simp [T.bot_eq]
  step_isRadical := fun i => (T.step_isRadical i).map f

/-- Length of `RadicalTower.map`. -/
@[simp]
theorem RadicalTower.length_map {E' : Type w} [Field E'] [Algebra K E'] (f : E →ₐ[K] E')
    (T : RadicalTower K E) : (T.map f).length = T.length := by rfl

/-- Top field of `RadicalTower.map`. -/
@[simp]
theorem RadicalTower.top_map {E' : Type w} [Field E'] [Algebra K E'] (f : E →ₐ[K] E')
    (T : RadicalTower K E) : (T.map f).top = T.top.map f := by rfl

/-- Characterization of `IsRadicalExtension`. -/
theorem isRadicalExtension_iff {M : IntermediateField K E} :
    IsRadicalExtension K M ↔ ∃ T : RadicalTower K E, T.top = M := by rfl

/-- Adjoining `α` with `α ^ n ∈ M` (`n > 0`) to a radical extension yields a radical extension. -/
theorem isRadicalExtension_adjoin_of_pow_mem {M : IntermediateField K E}
    (hM : IsRadicalExtension K M) {α : E} {n : ℕ} (hn : 0 < n) (hα : α ^ n ∈ M) :
    IsRadicalExtension K (M ⊔ IntermediateField.adjoin K {α}) := by
  rcases hM with ⟨T, rfl⟩; exact ⟨T.snoc ⟨α, n, hn, hα, rfl⟩, RadicalTower.top_snoc _ _⟩

/-- Dot-notation version of `isRadicalExtension_adjoin_of_pow_mem`. -/
theorem IsRadicalExtension.adjoin_root {M : IntermediateField K E} (hM : IsRadicalExtension K M)
    {α : E} {n : ℕ} (hn : 0 < n) (hα : α ^ n ∈ M) :
    IsRadicalExtension K (M ⊔ IntermediateField.adjoin K {α}) :=
  isRadicalExtension_adjoin_of_pow_mem hM hn hα

/-- The compositum of two radical extensions is a radical extension. -/
theorem IsRadicalExtension.sup {M₁ M₂ : IntermediateField K E} (h₁ : IsRadicalExtension K M₁)
    (h₂ : IsRadicalExtension K M₂) : IsRadicalExtension K (M₁ ⊔ M₂) := by
  rcases h₁ with ⟨T₁, rfl⟩; rcases h₂ with ⟨T₂, rfl⟩
  exact ⟨T₁.append T₂, RadicalTower.top_append T₁ T₂⟩

/-- A finite supremum of radical extensions is a radical extension. -/
theorem IsRadicalExtension.finset_sup {ι : Type*} (s : Finset ι)
    (f : ι → IntermediateField K E) (hf : ∀ i ∈ s, IsRadicalExtension K (f i)) :
    IsRadicalExtension K (s.sup f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRadicalExtension_bot K E
  | @insert a s _ ih =>
    rw [Finset.sup_insert]
    exact (hf a (Finset.mem_insert_self a s)).sup
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Radical extensions are preserved under `K`-algebra homomorphisms. -/
theorem IsRadicalExtension.map {E' : Type w} [Field E'] [Algebra K E'] (f : E →ₐ[K] E')
    {M : IntermediateField K E} (hM : IsRadicalExtension K M) :
    IsRadicalExtension K (M.map f) := by
  rcases hM with ⟨T, rfl⟩; exact ⟨T.map f, RadicalTower.top_map f T⟩

private theorem radicalTower_step_finiteDimensional (T : RadicalTower K E) :
    ∀ i : Fin (T.length + 1), FiniteDimensional K (T.step i) := fun i => by
  induction i using Fin.induction with
  | zero => rw [T.bot_eq]; infer_instance
  | succ j ih => have := ih; exact (T.step_isRadical j).finiteDimensional

/-- Every radical extension is finite-dimensional over the base field. -/
theorem IsRadicalExtension.finiteDimensional {M : IntermediateField K E}
    (hM : IsRadicalExtension K M) : FiniteDimensional K M := by
  rcases hM with ⟨T, rfl⟩; exact radicalTower_step_finiteDimensional T (Fin.last T.length)

private theorem radicalTower_step_le_solvableByRad (T : RadicalTower K E) :
    ∀ i : Fin (T.length + 1), T.step i ≤ solvableByRad K E := fun i => by
  induction i using Fin.induction with
  | zero => rw [T.bot_eq]; exact bot_le
  | succ j ih => exact (T.step_isRadical j).le_solvableByRad ih

/-- Every radical extension is contained in Mathlib's `solvableByRad K E`. -/
theorem IsRadicalExtension.le_solvableByRad {M : IntermediateField K E}
    (hM : IsRadicalExtension K M) : M ≤ solvableByRad K E := by
  rcases hM with ⟨T, rfl⟩; exact radicalTower_step_le_solvableByRad T (Fin.last T.length)

/-- The normal closure of a radical extension inside a normal extension is again radical. -/
theorem isRadicalExtension_normalClosure [Normal K E] {M : IntermediateField K E}
    (hM : IsRadicalExtension K M) :
    IsRadicalExtension K (IntermediateField.normalClosure K M E) := by
  classical
  have : FiniteDimensional K M := hM.finiteDimensional
  let _ : Fintype (M →ₐ[K] E) := Fintype.ofFinite (M →ₐ[K] E)
  rw [normalClosure_def, ← Finset.sup_univ_eq_iSup]
  refine IsRadicalExtension.finset_sup Finset.univ (fun f : M →ₐ[K] E => f.fieldRange) fun f _ => ?_
  have hmap : M.map (f.liftNormal E) = f.fieldRange := by
    ext x
    exact ⟨fun ⟨y, hy, hxy⟩ =>
        ⟨⟨y, hy⟩, by rw [← hxy]; simpa using (f.liftNormal_commutes E ⟨y, hy⟩).symm⟩,
      fun ⟨⟨y, hy⟩, hxy⟩ => ⟨y, hy, by rw [← hxy]; simpa using f.liftNormal_commutes E ⟨y, hy⟩⟩⟩
  rw [← hmap]; exact hM.map (f.liftNormal E)

end RadicalTowerAPI

/-! ### Section 2: `IsSolvableByRadicals` and bridge to `solvableByRad` -/

/-- A polynomial `p : K[X]` is solvable by radicals if it splits over some radical extension
of `K` inside `AlgebraicClosure K`. -/
def IsSolvableByRadicals {K : Type u} [Field K] (p : K[X]) : Prop :=
  ∃ M : IntermediateField K (AlgebraicClosure K),
    IsRadicalExtension K M ∧ (p.map (algebraMap K M)).Splits

/-- The zero polynomial is solvable by radicals. -/
theorem isSolvableByRadicals_zero (K : Type u) [Field K] : IsSolvableByRadicals (0 : K[X]) :=
  ⟨⊥, isRadicalExtension_bot K _, by simp⟩

section SolvableByRadicals

variable {K : Type u} [Field K]

/-- Definitional unfolding of `IsSolvableByRadicals`. -/
theorem isSolvableByRadicals_def (p : K[X]) :
    IsSolvableByRadicals p ↔
      ∃ M : IntermediateField K (AlgebraicClosure K),
        IsRadicalExtension K M ∧ (p.map (algebraMap K M)).Splits := by rfl

private theorem isSimpleRadicalStep_comap_top {E : Type v} [Field E] [Algebra K E]
    {Ttop M₁ M₂ : IntermediateField K E} (h : IsSimpleRadicalStep M₁ M₂) (h₂ : M₂ ≤ Ttop) :
    IsSimpleRadicalStep (M₁.comap Ttop.val) (M₂.comap Ttop.val) := by
  rcases h with ⟨α, n, hn, hα, rfl⟩
  have hα_top : α ∈ Ttop :=
    h₂ ((le_sup_right : IntermediateField.adjoin K {α} ≤ M₁ ⊔ IntermediateField.adjoin K {α})
      (IntermediateField.mem_adjoin_simple_self K α))
  refine ⟨⟨α, hα_top⟩, n, hn, hα, le_antisymm ?_ ?_⟩
  · intro x hx
    have hmap_eq :
        (M₁.comap Ttop.val ⊔ IntermediateField.adjoin K ({(⟨α, hα_top⟩ : Ttop)} : Set Ttop)).map
          Ttop.val = M₁ ⊔ IntermediateField.adjoin K {α} := by
      rw [IntermediateField.map_sup, IntermediateField.adjoin_map, Set.image_singleton]
      have h1 : (M₁.comap Ttop.val).map Ttop.val = M₁ := by
        ext y
        exact ⟨fun ⟨_, hz, hzy⟩ => hzy ▸ hz, fun hy =>
          ⟨⟨y, h₂ ((le_sup_left : M₁ ≤ M₁ ⊔ IntermediateField.adjoin K {α}) hy)⟩, hy, rfl⟩⟩
      rw [h1]; rfl
    have hx' : (x : E) ∈ (M₁.comap Ttop.val ⊔
        IntermediateField.adjoin K ({(⟨α, hα_top⟩ : Ttop)} : Set Ttop)).map Ttop.val := by
      rw [hmap_eq]; exact hx
    rcases hx' with ⟨y, hy, hyx⟩; exact (Subtype.ext hyx) ▸ hy
  · refine sup_le (fun _ hx => (le_sup_left : M₁ ≤ M₁ ⊔ IntermediateField.adjoin K {α}) hx)
      (IntermediateField.adjoin_le_iff.mpr ?_)
    rintro _ rfl
    exact (le_sup_right : IntermediateField.adjoin K {α} ≤ M₁ ⊔ IntermediateField.adjoin K {α})
      (IntermediateField.mem_adjoin_simple_self K α)

/-- Any polynomial splitting over the top of a radical tower in any field extension `E / K`
(in an arbitrary universe) is solvable by radicals. -/
theorem isSolvableByRadicals_of_radicalTower {E : Type v} [Field E] [Algebra K E] {p : K[X]}
    (T : RadicalTower K E) (hp : (p.map (algebraMap K T.top)).Splits) :
    IsSolvableByRadicals p := by
  have : FiniteDimensional K T.top := IsRadicalExtension.finiteDimensional ⟨T, rfl⟩
  have : Algebra.IsAlgebraic K T.top := Algebra.IsAlgebraic.of_finite K T.top
  let φ : T.top →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let T' : RadicalTower K T.top :=
    { length := T.length
      step := fun i => (T.step i).comap T.top.val
      bot_eq := by
        ext x; change (x : E) ∈ T.step 0 ↔ x ∈ (⊥ : IntermediateField K T.top)
        rw [T.bot_eq, IntermediateField.mem_bot, IntermediateField.mem_bot]
        exact ⟨fun ⟨c, hc⟩ => ⟨c, Subtype.ext hc⟩, fun ⟨c, hc⟩ => ⟨c, congrArg Subtype.val hc⟩⟩
      step_isRadical := fun i =>
        isSimpleRadicalStep_comap_top (T.step_isRadical i) (T.le_top i.succ) }
  let T_alg : RadicalTower K (AlgebraicClosure K) := T'.map φ
  refine ⟨T_alg.top, ⟨T_alg, rfl⟩, ?_⟩
  have htop_eq : T_alg.top = φ.fieldRange := by
    ext y; change y ∈ ((T.step (Fin.last T.length)).comap T.top.val).map φ ↔ y ∈ φ.fieldRange
    simp only [IntermediateField.mem_map, AlgHom.mem_fieldRange]
    exact ⟨fun ⟨x, _, hxy⟩ => ⟨x, hxy⟩, fun ⟨x, hxy⟩ => ⟨x, x.2, hxy⟩⟩
  rw [htop_eq]
  let e : T.top ≃ₐ[K] φ.fieldRange := AlgEquiv.ofInjectiveField φ
  have hcomp : algebraMap K φ.fieldRange =
      (e : T.top →+* φ.fieldRange).comp (algebraMap K T.top) :=
    RingHom.ext fun x => (e.commutes x).symm
  rw [hcomp, ← Polynomial.map_map]; exact hp.map _

/-- A polynomial is solvable by radicals iff it splits over a tower in `AlgebraicClosure K`. -/
theorem isSolvableByRadicals_iff_exists_radicalTower {p : K[X]} :
    IsSolvableByRadicals p ↔
      ∃ T : RadicalTower K (AlgebraicClosure K), (p.map (algebraMap K T.top)).Splits :=
  ⟨fun ⟨_, ⟨T, hT⟩, hsp⟩ => ⟨T, hT ▸ hsp⟩, fun ⟨T,
    hsp⟩ => isSolvableByRadicals_of_radicalTower T hsp⟩

/-- Any polynomial splitting over a radical extension in any field `E / K` is solvable. -/
theorem isSolvableByRadicals_of_isRadicalExtension {E : Type v} [Field E] [Algebra K E] {p : K[X]}
    {M : IntermediateField K E} (hM : IsRadicalExtension K M)
    (hp : (p.map (algebraMap K M)).Splits) : IsSolvableByRadicals p := by
  rcases hM with ⟨T, rfl⟩; exact isSolvableByRadicals_of_radicalTower T hp

private theorem exists_isRadicalExtension_mem_of_mem_solvableByRad {E : Type v} [Field E]
    [Algebra K E] {x : E} (hx : x ∈ solvableByRad K E) :
    ∃ M : IntermediateField K E, IsRadicalExtension K M ∧ x ∈ M :=
  solvableByRad.induction (motive := fun y _ => ∃ M, IsRadicalExtension K M ∧ y ∈ M)
    (fun a => ⟨⊥, isRadicalExtension_bot K E, IntermediateField.algebraMap_mem ⊥ a⟩)
    (fun _ _ _ _ ⟨M₁, h₁, ha⟩ ⟨M₂, h₂, hb⟩ => ⟨M₁ ⊔ M₂, h₁.sup h₂,
      add_mem ((le_sup_left : M₁ ≤ M₁ ⊔ M₂) ha) ((le_sup_right : M₂ ≤ M₁ ⊔ M₂) hb)⟩)
    (fun _ _ _ _ ⟨M₁, h₁, ha⟩ ⟨M₂, h₂, hb⟩ => ⟨M₁ ⊔ M₂, h₁.sup h₂,
      mul_mem ((le_sup_left : M₁ ≤ M₁ ⊔ M₂) ha) ((le_sup_right : M₂ ≤ M₁ ⊔ M₂) hb)⟩)
    (fun _ a hn _ ⟨M, hM, ha⟩ => ⟨M ⊔ IntermediateField.adjoin K {a},
      hM.adjoin_root (Nat.pos_of_ne_zero hn) ha,
      (le_sup_right : IntermediateField.adjoin K {a} ≤ M ⊔ IntermediateField.adjoin K {a})
        (IntermediateField.mem_adjoin_simple_self K a)⟩) hx

private theorem rootSet_subset_range_of_splits {L : Type v} [Field L] [Algebra K L]
    {E : Type w} [Field E] [Algebra K E] (φ : L →ₐ[K] E) {p : K[X]} (hp : p ≠ 0)
    (hsp : (p.map (algebraMap K L)).Splits) : p.rootSet E ⊆ Set.range φ := by
  intro x hx
  have hxroot : (p.map (algebraMap K E)).IsRoot x := by
    rw [Polynomial.mem_rootSet_of_ne hp] at hx
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using hx
  have hmap : p.map (algebraMap K E) = (p.map (algebraMap K L)).map φ.toRingHom := by
    rw [Polynomial.map_map]; congr 1; ext a; simp
  have hne : φ (p.map (algebraMap K L)).leadingCoeff ≠ 0 :=
    (map_ne_zero_iff φ φ.injective).mpr
      (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.map_ne_zero hp))
  have hev : Polynomial.eval x (p.map (algebraMap K E)) = 0 := hxroot
  rw [hmap, hsp.eq_prod_roots, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
    Multiset.map_map, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at hev
  rcases hev with h0 | hprod
  · exact absurd h0 hne
  · rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hprod
    rcases Multiset.mem_map.mp hprod with ⟨_, hg, hgx⟩
    rcases Multiset.mem_map.mp hg with ⟨r, -, rfl⟩
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hgx
    exact ⟨r, hgx.symm⟩

private theorem splits_multiset_prod_linear {F : Type*} [Field F] (s : Multiset F) :
    (s.map (fun r : F => X - C r)).prod.Splits := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => rw [Multiset.map_cons,
    Multiset.prod_cons]; exact (Polynomial.Splits.X_sub_C a).mul ih

private theorem splits_of_rootSet_subset {E : Type v} [Field E] [Algebra K E]
    {M : IntermediateField K E} {p : K[X]} (hsp : (p.map (algebraMap K E)).Splits)
    (hsub : p.rootSet E ⊆ (M : Set E)) : (p.map (algebraMap K M)).Splits := by
  by_cases hp : p = 0
  · subst hp; simp
  have hmap_eq : p.map (algebraMap K E) = (p.map (algebraMap K M)).map M.val.toRingHom := by
    rw [Polynomial.map_map]; rfl
  have hmem_all : ∀ r ∈ (p.map (algebraMap K E)).roots, r ∈ M := fun r hr => by
    apply hsub; rw [Polynomial.mem_rootSet_of_ne hp]
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using
      (Polynomial.mem_roots (Polynomial.map_ne_zero hp)).mp hr
  let s : Multiset M := (p.map (algebraMap K E)).roots.pmap (fun r hr => ⟨r, hr⟩) hmem_all
  have hs_map : s.map M.val.toRingHom = (p.map (algebraMap K E)).roots := by
    change Multiset.map Subtype.val s =
      _; rw [Multiset.map_pmap, Multiset.pmap_eq_map, Multiset.map_id']
  have hq_eq : p.map (algebraMap K M) =
      C (p.map (algebraMap K M)).leadingCoeff * (s.map (fun r => X - C r)).prod := by
    apply Polynomial.map_injective M.val.toRingHom M.val.injective
    rw [← hmap_eq, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
      Multiset.map_map]
    have hlead : M.val.toRingHom (p.map (algebraMap K M)).leadingCoeff =
        (p.map (algebraMap K E)).leadingCoeff := by
      rw [Polynomial.leadingCoeff_map_of_injective (algebraMap K M).injective,
        Polynomial.leadingCoeff_map_of_injective (algebraMap K E).injective]; rfl
    have hprod : (s.map ((Polynomial.map M.val.toRingHom) ∘ fun r => X - C r)).prod =
        ((p.map (algebraMap K E)).roots.map (fun r => X - C r)).prod := by
      rw [← hs_map, Multiset.map_map]; congr 1; congr 1; funext r; simp
    rw [hlead, hprod]; exact hsp.eq_prod_roots
  rw [hq_eq]; exact (Polynomial.Splits.C _).mul (splits_multiset_prod_linear s)

/-- A polynomial is solvable by radicals iff all roots in `AlgebraicClosure K` lie in
`solvableByRad K (AlgebraicClosure K)`. -/
theorem isSolvableByRadicals_iff_rootSet_subset_solvableByRad {p : K[X]} :
    IsSolvableByRadicals p ↔
      p.rootSet (AlgebraicClosure K) ⊆
        (solvableByRad K (AlgebraicClosure K) : Set (AlgebraicClosure K)) := by
  constructor
  · rintro ⟨M, hM, hsp⟩ x hx
    by_cases hp : p = 0
    · simp [hp] at hx
    rcases rootSet_subset_range_of_splits M.val hp hsp hx with ⟨r, rfl⟩
    exact hM.le_solvableByRad r.2
  · intro hsub
    classical
    have hfin := p.rootSet_finite (AlgebraicClosure K)
    let s : Finset (AlgebraicClosure K) := hfin.toFinset
    choose F hFrad hFmem using fun x (hx : x ∈ s) =>
      exists_isRadicalExtension_mem_of_mem_solvableByRad (hsub (hfin.mem_toFinset.mp hx))
    refine ⟨s.attach.sup (fun x => F x.1 x.2),
      IsRadicalExtension.finset_sup s.attach _ (fun x _ => hFrad x.1 x.2),
      splits_of_rootSet_subset (IsAlgClosed.splits _) fun x hx => ?_⟩
    have hxs : x ∈ s := hfin.mem_toFinset.mpr hx
    exact Finset.le_sup (f := fun y : {y // y ∈ s} => F y.1 y.2) (Finset.mem_attach s ⟨x, hxs⟩)
      (hFmem x hxs)

/-- Every constant polynomial is solvable by radicals. -/
theorem isSolvableByRadicals_C (c : K) : IsSolvableByRadicals (C c) :=
  ⟨⊥, isRadicalExtension_bot K _, by rw [Polynomial.map_C]; exact Polynomial.Splits.C _⟩

/-- Every linear polynomial `X - C c` is solvable by radicals. -/
theorem isSolvableByRadicals_X_sub_C (c : K) : IsSolvableByRadicals (X - C c) :=
  ⟨⊥, isRadicalExtension_bot K _, by
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; exact Polynomial.Splits.X_sub_C _⟩

/-- Every binomial `X ^ n - C c` is solvable by radicals. -/
theorem isSolvableByRadicals_X_pow_sub_C (n : ℕ) (c : K) :
    IsSolvableByRadicals (X ^ n - C c) := by
  by_cases hn : n = 0
  · subst hn; simpa [map_sub] using isSolvableByRadicals_C (1 - c)
  · rw [isSolvableByRadicals_iff_rootSet_subset_solvableByRad]
    intro x hx
    rw [Polynomial.mem_rootSet_of_ne (Polynomial.monic_X_pow_sub_C c hn).ne_zero] at hx
    simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hx
    exact solvableByRad.rad_mem hn (hx ▸ IntermediateField.algebraMap_mem _ c)

/-- A product of polynomials solvable by radicals is solvable by radicals. -/
theorem isSolvableByRadicals_mul {p q : K[X]} (hp : IsSolvableByRadicals p)
    (hq : IsSolvableByRadicals q) : IsSolvableByRadicals (p * q) := by
  rcases hp with ⟨M₁, hM₁, hsp₁⟩; rcases hq with ⟨M₂, hM₂, hsp₂⟩
  refine ⟨M₁ ⊔ M₂, hM₁.sup hM₂, ?_⟩
  rw [Polynomial.map_mul]
  have h1 : (p.map (algebraMap K (M₁ ⊔ M₂ : IntermediateField K (AlgebraicClosure K)))).Splits := by
    rw [show algebraMap K (M₁ ⊔ M₂ : IntermediateField K (AlgebraicClosure K)) =
      (IntermediateField.inclusion le_sup_left).toRingHom.comp (algebraMap K M₁) from rfl,
      ← Polynomial.map_map]; exact hsp₁.map _
  have h2 : (q.map (algebraMap K (M₁ ⊔ M₂ : IntermediateField K (AlgebraicClosure K)))).Splits := by
    rw [show algebraMap K (M₁ ⊔ M₂ : IntermediateField K (AlgebraicClosure K)) =
      (IntermediateField.inclusion le_sup_right).toRingHom.comp (algebraMap K M₂) from rfl,
      ← Polynomial.map_map]; exact hsp₂.map _
  exact h1.mul h2

/-- A divisor of a nonzero polynomial solvable by radicals is solvable by radicals. -/
theorem isSolvableByRadicals_of_dvd {p q : K[X]} (hpq : p ∣ q) (hq : q ≠ 0)
    (hs : IsSolvableByRadicals q) : IsSolvableByRadicals p := by
  rcases hs with ⟨M, hM, hsp⟩
  exact ⟨M, hM, hsp.of_dvd (Polynomial.map_ne_zero hq) ((Polynomial.map_dvd_map' _).mpr hpq)⟩

/-- For nonzero polynomials, `p * q` is solvable by radicals iff both `p` and `q` are. -/
theorem isSolvableByRadicals_mul_iff {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    IsSolvableByRadicals (p * q) ↔ IsSolvableByRadicals p ∧ IsSolvableByRadicals q :=
  ⟨fun h => ⟨isSolvableByRadicals_of_dvd (dvd_mul_right p q) (mul_ne_zero hp hq) h,
    isSolvableByRadicals_of_dvd (dvd_mul_left q p) (mul_ne_zero hp hq) h⟩,
   fun ⟨h1, h2⟩ => isSolvableByRadicals_mul h1 h2⟩

end SolvableByRadicals

/-! ### Section 3: Galois's solvability criterion -/

/-- Forward direction of Galois's criterion: solvability by radicals gives solvable Galois group. -/
theorem isSolvable_gal_of_isSolvableByRadicals {K : Type u} [Field K] {p : K[X]}
    (hp : IsSolvableByRadicals p) : Group.IsSolvable p.Gal := by
  classical
  by_cases hp0 : p = 0
  · subst hp0; infer_instance
  have hsub := isSolvableByRadicals_iff_rootSet_subset_solvableByRad.mp hp
  have hfin := p.rootSet_finite (AlgebraicClosure K)
  let s : Multiset K[X] := hfin.toFinset.val.map (fun x => minpoly K x)
  have hs_solv : Group.IsSolvable s.prod.Gal := gal_prod_isSolvable (s := s) fun f hf => by
    rcases Multiset.mem_map.mp hf with ⟨x, hx, rfl⟩
    exact isSolvable_gal_minpoly (hsub (hfin.mem_toFinset.mp hx))
  have hs_ne : s.prod ≠ 0 := Multiset.prod_ne_zero fun h0 => by
    rcases Multiset.mem_map.mp h0 with ⟨x, -, hx0⟩
    exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral x) hx0
  have hsp : (p.map (algebraMap K s.prod.SplittingField)).Splits := by
    let φ : s.prod.SplittingField →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
    have hsp_range : (p.map (algebraMap K φ.fieldRange)).Splits :=
      splits_of_rootSet_subset (IsAlgClosed.splits _) fun x hx => by
        have hmin_dvd : minpoly K x ∣ s.prod :=
          Multiset.dvd_prod (Multiset.mem_map.mpr ⟨x, hfin.mem_toFinset.mpr hx, rfl⟩)
        have hx_q : x ∈ s.prod.rootSet (AlgebraicClosure K) := by
          rw [Polynomial.mem_rootSet_of_ne hs_ne]
          rcases hmin_dvd with ⟨r, hr⟩; rw [hr, map_mul, minpoly.aeval, zero_mul]
        exact rootSet_subset_range_of_splits φ hs_ne (SplittingField.splits s.prod) hx_q
    let e : φ.fieldRange ≃ₐ[K] s.prod.SplittingField := (AlgEquiv.ofInjectiveField φ).symm
    have hcomp : algebraMap K s.prod.SplittingField =
        (e : φ.fieldRange →+* s.prod.SplittingField).comp (algebraMap K φ.fieldRange) :=
      RingHom.ext fun a => (e.commutes a).symm
    rw [hcomp, ← Polynomial.map_map]; exact hsp_range.map _
  exact gal_isSolvable_of_splits ⟨hsp⟩ hs_solv

private theorem exists_subgroup_prime_index_of_commGroup {Q : Type u} [CommGroup Q] [Finite Q]
    (hQ : 1 < Nat.card Q) : ∃ (H : Subgroup Q) (q : ℕ), q.Prime ∧ H.index = q := by
  classical
  suffices ∀ n : ℕ, ∀ (G : Type u) [CommGroup G] [Finite G],
      Nat.card G = n → 1 < n → ∃ (H : Subgroup G) (q : ℕ), q.Prime ∧ H.index = q from
    this (Nat.card Q) Q rfl hQ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard hn
    obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hn)
    have : Fact r.Prime := ⟨hr_prime⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' r (hcard ▸ hr_dvd)
    let C : Subgroup G := Subgroup.zpowers x
    have hC_card : Nat.card C = r := by rw [Nat.card_zpowers, hx]
    have hmul := Subgroup.card_mul_index C
    have hC_pos : 0 < C.index :=
      Nat.pos_of_mul_pos_left (hmul.symm ▸ (by omega : 0 < Nat.card G))
    by_cases h1 : C.index = 1
    · exact ⟨⊥, r, hr_prime, by rw [Subgroup.index_bot, ← hmul, hC_card, h1, mul_one]⟩
    · have hlt : Nat.card (G ⧸ C) < n := by
        rw [← Subgroup.index_eq_card]; have hr_ge : 2 ≤ r := hr_prime.two_le
        rw [← hcard, ← hmul, hC_card]; nlinarith
      obtain ⟨H', q, hq_prime, hq_idx⟩ :=
        ih (Nat.card (G ⧸ C)) hlt (G ⧸ C) rfl (by rw [← Subgroup.index_eq_card]; omega)
      exact ⟨H'.comap (QuotientGroup.mk' C), q, hq_prime, by
        rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective C), hq_idx]⟩

private theorem exists_normal_prime_index_of_isSolvable {G : Type u} [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G] :
    ∃ (H : Subgroup G) (q : ℕ), H.Normal ∧ q.Prime ∧ H.index = q := by
  classical
  have hlt : commutator G < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial G
  let π : G →* G ⧸ commutator G := QuotientGroup.mk' (commutator G)
  have hnt : Nontrivial (G ⧸ commutator G) := by
    obtain ⟨g, hg⟩ : ∃ g : G, g ∉ commutator G := by
      by_contra hall; push Not at hall
      exact (ne_of_lt hlt) (eq_top_iff.mpr fun x _ => hall x)
    refine ⟨⟨1, QuotientGroup.mk g, fun h => hg ?_⟩⟩
    have h' : (QuotientGroup.mk g : G ⧸ commutator G) = QuotientGroup.mk 1 := h.symm
    rw [QuotientGroup.eq, mul_one] at h'; exact (Subgroup.inv_mem_iff _).mp h'
  have hcard : 1 < Nat.card (G ⧸ commutator G) := Finite.one_lt_card
  have hcomm : ∀ a b : G ⧸ commutator G, a * b = b * a := fun a b => by
    induction a using QuotientGroup.induction_on with
    | H x =>
      induction b using QuotientGroup.induction_on with
      | H y =>
        change (QuotientGroup.mk (x * y) : G ⧸ commutator G) = QuotientGroup.mk (y * x)
        rw [QuotientGroup.eq, show (x * y)⁻¹ * (y * x) = y⁻¹ * x⁻¹ * y * x by group]
        change y⁻¹ * x⁻¹ * y * x ∈ (⁅⊤, ⊤⁆ : Subgroup G)
        simpa [commutatorElement_def, mul_assoc] using
          (Subgroup.commutator_mem_commutator (Subgroup.mem_top y⁻¹) (Subgroup.mem_top x⁻¹))
  let _ : CommGroup (G ⧸ commutator G) :=
    { (inferInstance : Group (G ⧸ commutator G)) with mul_comm := hcomm }
  obtain ⟨K, q, hq_prime, hq_idx⟩ := exists_subgroup_prime_index_of_commGroup hcard
  exact ⟨K.comap π, q, inferInstance, hq_prime, by
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _), hq_idx]⟩

private theorem exists_isPrimitiveRoot_of_isAlgClosed {A : Type u} [Field A] [IsAlgClosed A]
    [CharZero A] {m : ℕ} (hm : 0 < m) : ∃ ζ : A, IsPrimitiveRoot ζ m := by
  classical
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  rw [← card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot]
  have hne_poly : (X ^ m - 1 : A[X]) ≠ 0 := by
    simpa [map_one] using Polynomial.X_pow_sub_C_ne_zero hm (1 : A)
  have hsep : (X ^ m - 1 : A[X]).Separable := by
    simpa [map_one] using
      Polynomial.separable_X_pow_sub_C (1 : A) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)) one_ne_zero
  have hcard_roots : ((X ^ m - 1 : A[X]).roots).toFinset.card = m := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _),
      show (1 : A[X]) = C 1 from (map_one Polynomial.C).symm, Polynomial.natDegree_X_pow_sub_C]
  have hmem_iff : ∀ a : A, a ∈ ((X ^ m - 1 : A[X]).roots).toFinset ↔ a ^ m = 1 := fun a => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne_poly, Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
  let e : rootsOfUnity m A ≃ ((X ^ m - 1 : A[X]).roots).toFinset :=
    { toFun := fun u => ⟨((u : Aˣ) : A), (hmem_iff _).mpr (by
        have h1 : (u : Aˣ) ^ m = 1 := (mem_rootsOfUnity m (u : Aˣ)).mp u.2
        simpa using congrArg (Units.val : Aˣ → A) h1)⟩
      invFun := fun r => ⟨Units.mk0 r.1 (fun h0 => by
        have h1 : r.1 ^ m = 1 := (hmem_iff _).mp r.2
        rw [h0, zero_pow (Nat.ne_of_gt hm)] at h1; exact zero_ne_one h1), by
        rw [mem_rootsOfUnity]; ext; simpa using (hmem_iff _).mp r.2⟩
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => by ext; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hcard_roots]

private theorem kummer_adjoin_finrank_eq {K : Type u} [Field K]
    {F N : IntermediateField K (AlgebraicClosure K)} (hFN : F ≤ N)
    [Algebra F N] (hAlg : algebraMap F N = IntermediateField.inclusion hFN)
    (M_sub : IntermediateField F N) {α_sub : M_sub} (hα_top : F⟮α_sub⟯ = ⊤) :
    let M : IntermediateField K (AlgebraicClosure K) :=
      F ⊔ IntermediateField.adjoin K {(α_sub : N).1}
    M ≤ N ∧ ∃ (_ : Algebra F M),
      algebraMap F M = IntermediateField.inclusion (le_sup_left : F ≤ M) ∧
      Module.finrank F M = Module.finrank F M_sub := by
  let α : AlgebraicClosure K := (α_sub : N).1
  let M : IntermediateField K (AlgebraicClosure K) := F ⊔ IntermediateField.adjoin K {α}
  have hFM : F ≤ M := le_sup_left
  have hMN : M ≤ N :=
    sup_le hFN (IntermediateField.adjoin_le_iff.mpr (by rintro _ rfl; exact (α_sub : N).2))
  have halg_val : ∀ c : F, (algebraMap F N c : AlgebraicClosure K) = c.1 := fun c => by
    rw [hAlg]; rfl
  have hmem_M_iff : ∀ x : N, x.1 ∈ M ↔ x ∈ M_sub := fun x => by
    constructor
    · intro hxM
      have : IsScalarTower K F N := IsScalarTower.of_algebraMap_eq fun _ =>
        Subtype.ext (by rw [halg_val]; rfl)
      have hle_img : M ≤ (M_sub.restrictScalars K).map N.val :=
        sup_le (fun y hy => ⟨algebraMap F N ⟨y, hy⟩, M_sub.algebraMap_mem _, halg_val _⟩)
          (IntermediateField.adjoin_le_iff.mpr (by rintro _ rfl; exact ⟨α_sub.1, α_sub.2, rfl⟩))
      rcases hle_img hxM with ⟨z, hz, hzx⟩; exact (Subtype.ext hzx) ▸ hz
    · intro hxMsub
      let S : IntermediateField F M_sub :=
        { carrier := {z : M_sub | (z : N).1 ∈ M}, mul_mem' := fun ha hb => M.mul_mem ha hb
          add_mem' := fun ha hb => M.add_mem ha hb, inv_mem' := fun _ ha => M.inv_mem ha
          algebraMap_mem' := fun c => by
            change (algebraMap F N c : AlgebraicClosure K) ∈ M; rw [halg_val]; exact hFM c.2 }
      have htop_le : (⊤ : IntermediateField F M_sub) ≤ S := by
        rw [← hα_top, IntermediateField.adjoin_le_iff]
        rintro _ rfl; exact (le_sup_right : IntermediateField.adjoin K {α} ≤ M)
          (IntermediateField.mem_adjoin_simple_self K α)
      exact htop_le (IntermediateField.mem_top : (⟨x, hxMsub⟩ : M_sub) ∈ ⊤)
  let instFM : Algebra F M := (IntermediateField.inclusion hFM).toAlgebra
  let eM : M_sub ≃ₐ[F] M :=
    { toFun := fun z => ⟨(z : N).1, (hmem_M_iff z.1).mpr z.2⟩
      invFun := fun y => ⟨⟨y.1, hMN y.2⟩, (hmem_M_iff ⟨y.1, hMN y.2⟩).mp y.2⟩
      left_inv := fun _ => by ext; rfl, right_inv := fun _ => by ext; rfl
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl
      commutes' := fun c => Subtype.ext (halg_val c) }
  exact ⟨hMN, instFM, rfl, eM.toLinearEquiv.finrank_eq.symm⟩

private theorem kummer_radical_step {K : Type u} [Field K]
    {F N : IntermediateField K (AlgebraicClosure K)} (hFN : F ≤ N)
    [Algebra F N] (hAlg : algebraMap F N = IntermediateField.inclusion hFN)
    (hFrad : IsRadicalExtension K F) [FiniteDimensional F N] [IsGalois F N]
    [Group.IsSolvable (N ≃ₐ[F] N)] (hn_gt : 1 < Module.finrank F N)
    (hroots : ∀ q : ℕ, q.Prime → q ∣ Module.finrank F N → (primitiveRoots q F).Nonempty) :
    ∃ (M : IntermediateField K (AlgebraicClosure K)) (_ : F ≤ M) (hMN : M ≤ N),
      IsRadicalExtension K M ∧ ∃ (_ : Algebra M N),
        algebraMap M N = IntermediateField.inclusion hMN ∧
        Module.finrank M N < Module.finrank F N ∧ Module.finrank M N ∣ Module.finrank F N := by
  have hcard_G : Nat.card (N ≃ₐ[F] N) = Module.finrank F N := IsGalois.card_aut_eq_finrank F N
  have : Finite (N ≃ₐ[F] N) := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial (N ≃ₐ[F] N) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨H, q, hH_norm, hq_prime, hq_idx⟩ :=
    exists_normal_prime_index_of_isSolvable (G := N ≃ₐ[F] N)
  have : H.Normal := hH_norm; have : Fact q.Prime := ⟨hq_prime⟩
  let M_sub : IntermediateField F N := IntermediateField.fixedField H
  have : IsGalois F M_sub := IsGalois.of_fixedField_normal_subgroup H
  have hcard_M : Nat.card (M_sub ≃ₐ[F] M_sub) = q := by
    rw [← Nat.card_congr (IsGalois.normalAutEquivQuotient H).toEquiv, ← Subgroup.index_eq_card,
      hq_idx]
  have : IsCyclic (M_sub ≃ₐ[F] M_sub) := isCyclic_of_prime_card hcard_M
  have hfin_FM : Module.finrank F M_sub = q := by rw [← IsGalois.card_aut_eq_finrank, hcard_M]
  have hq_dvd : q ∣ Module.finrank F N :=
    ⟨Module.finrank M_sub N, (hfin_FM ▸ Module.finrank_mul_finrank F M_sub N).symm⟩
  obtain ⟨α_sub, hα_pow, hα_top⟩ :=
    exists_root_adjoin_eq_top_of_isCyclic (K := F) (L := M_sub) (hfin_FM ▸ hroots q hq_prime hq_dvd)
  let α : AlgebraicClosure K := (α_sub : N).1
  have halg_val : ∀ c : F, (algebraMap F N c : AlgebraicClosure K) = c.1 := fun c => by
    rw [hAlg]; rfl
  have hα_pow_F : α ^ q ∈ F := by
    rw [hfin_FM] at hα_pow; rcases hα_pow with ⟨c, hc⟩
    have h1 : (algebraMap F N c : AlgebraicClosure K) = α ^ q := by
      simpa [α] using congrArg (fun z : M_sub => (z : N).1) hc
    rw [halg_val] at h1; exact h1 ▸ c.2
  obtain ⟨hMN, instFM, hAlgFM, hfin_eq⟩ := kummer_adjoin_finrank_eq hFN hAlg M_sub hα_top
  let M : IntermediateField K (AlgebraicClosure K) := F ⊔ IntermediateField.adjoin K {α}
  let instMN : Algebra M N := (IntermediateField.inclusion hMN).toAlgebra
  have : IsScalarTower F M N := IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
    change (algebraMap F N c : AlgebraicClosure K) = (algebraMap F M c : AlgebraicClosure K)
    rw [halg_val, hAlgFM]; rfl)
  have hmul_MN : q * Module.finrank M N = Module.finrank F N := by
    have := Module.finrank_mul_finrank F M N; rwa [hfin_eq, hfin_FM] at this
  have hMN_lt : Module.finrank M N < Module.finrank F N := by
    have hq2 : 2 ≤ q := hq_prime.two_le
    have hpos : 0 < Module.finrank M N := by
      by_contra h0; have : Module.finrank M N = 0 := by omega
      rw [this, mul_zero] at hmul_MN; omega
    nlinarith
  exact ⟨M, le_sup_left, hMN, hFrad.adjoin_root hq_prime.pos hα_pow_F, instMN, rfl, hMN_lt,
    ⟨q, by rw [mul_comm]; exact hmul_MN.symm⟩⟩

private theorem isRadicalExtension_of_gal_isSolvable_aux {K : Type u} [Field K]
    (N : IntermediateField K (AlgebraicClosure K)) :
    ∀ n : ℕ, ∀ (F : IntermediateField K (AlgebraicClosure K)) (hFN : F ≤ N)
      [Algebra F N], algebraMap F N = IntermediateField.inclusion hFN →
      IsRadicalExtension K F → FiniteDimensional F N → IsGalois F N →
      Group.IsSolvable (N ≃ₐ[F] N) → Module.finrank F N = n →
      (∀ q : ℕ, q.Prime → q ∣ n → (primitiveRoots q F).Nonempty) →
      IsRadicalExtension K N := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hFN _ hAlg hFrad hFfin hFgal hFsolv hfinrank hroots
    have hn_pos : 0 < n := hfinrank ▸ Module.finrank_pos
    by_cases hn1 : n = 1
    · have hEq : F = N := le_antisymm hFN fun x hx => by
        have hbot : (⊥ : IntermediateField F N).toSubmodule = ⊤ :=
          Submodule.eq_top_of_finrank_eq
            (by simpa [IntermediateField.finrank_bot] using (hfinrank.trans hn1).symm)
        have hxbot : (⟨x, hx⟩ : N) ∈ (⊥ : IntermediateField F N) := by
          change (⟨x, hx⟩ : N) ∈ (⊥ : IntermediateField F N).toSubmodule; rw [hbot]; trivial
        obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hxbot
        have hyx : (y : AlgebraicClosure K) = x := by
          have := congrArg Subtype.val hy; rwa [hAlg] at this
        exact hyx ▸ y.2
      rwa [← hEq]
    · obtain ⟨M, hFM, hMN, hMrad, instMN, hAlgMN, hMN_lt, hMN_dvd⟩ :=
        kummer_radical_step hFN hAlg hFrad (by omega)
          (fun q hq hqd => hroots q hq (hfinrank ▸ hqd))
      let _ : Algebra F M := (IntermediateField.inclusion hFM).toAlgebra
      have : IsScalarTower F M N := IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
        change (algebraMap F N c : AlgebraicClosure K) =
          (algebraMap M N (IntermediateField.inclusion hFM c) : AlgebraicClosure K)
        rw [hAlg, hAlgMN]; rfl)
      have hsolv_MN : Group.IsSolvable (N ≃ₐ[M] N) := by
        let resF : (N ≃ₐ[M] N) →* (N ≃ₐ[F] N) :=
          { toFun := fun σ => σ.restrictScalars F
            map_one' := by ext x; rfl, map_mul' := fun _ _ => by ext x; rfl }
        exact Group.isSolvable_of_isSolvable_injective (f := resF) fun _ _ hστ =>
          AlgEquiv.ext fun x => congrArg (fun f : N ≃ₐ[F] N => f x) hστ
      refine ih (Module.finrank M N) (hfinrank ▸ hMN_lt) M hMN hAlgMN hMrad
        (FiniteDimensional.right F M N) (IsGalois.tower_top_of_isGalois F M N) hsolv_MN rfl
        fun r hr hr_dvd => ?_
      obtain ⟨ζ_F, hζ_F⟩ := hroots r hr (hr_dvd.trans (hfinrank ▸ hMN_dvd))
      rw [mem_primitiveRoots hr.pos] at hζ_F
      exact ⟨IntermediateField.inclusion hFM ζ_F, (mem_primitiveRoots hr.pos).mpr
        (hζ_F.map_of_injective (IntermediateField.inclusion hFM).injective)⟩

private def algAutMulEquiv {K : Type u} [Field K] {E₁ : Type v} {E₂ : Type w} [Field E₁] [Field E₂]
    [Algebra K E₁] [Algebra K E₂] (e : E₁ ≃ₐ[K] E₂) : (E₁ ≃ₐ[K] E₁) ≃* (E₂ ≃ₐ[K] E₂) where
  toFun σ := (e.symm.trans σ).trans e
  invFun τ := (e.trans τ).trans e.symm
  left_inv σ := AlgEquiv.ext fun x => by simp [AlgEquiv.trans_apply]
  right_inv τ := AlgEquiv.ext fun x => by simp [AlgEquiv.trans_apply]
  map_mul' σ₁ σ₂ := AlgEquiv.ext fun x => by simp [AlgEquiv.trans_apply, AlgEquiv.mul_apply]

/-- Converse direction of Galois's criterion in characteristic zero: if `p.Gal` is solvable,
then `p` is solvable by radicals. -/
theorem isSolvableByRadicals_of_isSolvable_gal {K : Type u} [Field K] [CharZero K]
    {p : K[X]} (hp : Group.IsSolvable p.Gal) : IsSolvableByRadicals p := by
  by_cases hp0 : p = 0
  · subst hp0; exact isSolvableByRadicals_zero K
  let A := AlgebraicClosure K
  let φ : p.SplittingField →ₐ[K] A := IsAlgClosed.lift
  let L : IntermediateField K A := φ.fieldRange
  let eL : p.SplittingField ≃ₐ[K] L := AlgEquiv.ofInjectiveField φ
  have : FiniteDimensional K L := eL.toLinearEquiv.finiteDimensional
  have : Normal K L := Normal.of_algEquiv eL
  have : IsGalois K L := ⟨⟩
  have hsp_L : (p.map (algebraMap K L)).Splits := by
    rw [show algebraMap K L = (eL : p.SplittingField →+* L).comp (algebraMap K p.SplittingField)
      from RingHom.ext fun x => (eL.commutes x).symm, ← Polynomial.map_map]
    exact (SplittingField.splits p).map _
  have : Group.IsSolvable (p.SplittingField ≃ₐ[K] p.SplittingField) := hp
  have hsolv_L : Group.IsSolvable (L ≃ₐ[K] L) :=
    Group.isSolvable_of_surjective (f := (algAutMulEquiv eL).toMonoidHom)
      (algAutMulEquiv eL).surjective
  let m : ℕ := Module.finrank K L
  have hm_pos : 0 < m := Module.finrank_pos
  have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isAlgClosed (A := A) hm_pos
  let Kζ : IntermediateField K A := IntermediateField.adjoin K {ζ}
  have hKζ_rad : IsRadicalExtension K Kζ := by
    have h1 : IsSimpleRadicalStep (RadicalTower.trivial K A).top Kζ := by
      rw [RadicalTower.top_trivial]
      exact ⟨ζ, m, hm_pos, by rw [hζ.pow_eq_one]; exact one_mem _, by rw [bot_sup_eq]⟩
    exact ⟨(RadicalTower.trivial K A).snoc h1, RadicalTower.top_snoc _ _⟩
  let N : IntermediateField K A := Kζ ⊔ L
  have : FiniteDimensional K Kζ := hKζ_rad.finiteDimensional
  have : FiniteDimensional K N := finiteDimensional_sup Kζ L
  have hKN : Kζ ≤ N := le_sup_left
  let _ : Algebra Kζ N := (IntermediateField.inclusion hKN).toAlgebra
  have : IsScalarTower K Kζ N := IsScalarTower.of_algebraMap_eq' rfl
  have hfin_KζN : FiniteDimensional Kζ N := FiniteDimensional.right K Kζ N
  have : Normal K N := by
    rw [IntermediateField.normal_iff_forall_map_le]
    intro σ; rw [IntermediateField.map_sup]
    refine sup_le ?_
      (le_trans (IntermediateField.normal_iff_forall_map_le.mp inferInstance σ) le_sup_right)
    refine le_trans ?_ le_sup_left
    rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff]
    rintro _ rfl
    have hpow : (σ ζ) ^ m = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one hpow
    rw [← hk]; exact pow_mem (IntermediateField.mem_adjoin_simple_self K ζ) k
  have : Normal Kζ N := Normal.tower_top_of_normal K Kζ N
  have hgal_KζN : IsGalois Kζ N := ⟨⟩
  let L_N : IntermediateField K N := L.comap N.val
  let Kζ_N : IntermediateField K N := Kζ.comap N.val
  let eLN : L_N ≃ₐ[K] L :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, (le_sup_right : L ≤ N) y.2⟩, y.2⟩
      left_inv := fun _ => by ext; rfl, right_inv := fun _ => by ext; rfl
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  have : Normal K L_N := Normal.of_algEquiv eLN.symm
  have hsup_top : L_N ⊔ Kζ_N = ⊤ := le_antisymm le_top fun x _ => by
    have hmap_eq : (L_N ⊔ Kζ_N).map N.val = N := by
      rw [IntermediateField.map_sup]
      have h1 : L_N.map N.val = L := by
        ext y; exact ⟨fun ⟨_, hz, hzy⟩ => hzy ▸ hz,
          fun hy => ⟨⟨y, (le_sup_right : L ≤ N) hy⟩, hy, rfl⟩⟩
      have h2 : Kζ_N.map N.val = Kζ := by
        ext y; exact ⟨fun ⟨_, hz, hzy⟩ => hzy ▸ hz,
          fun hy => ⟨⟨y, (le_sup_left : Kζ ≤ N) hy⟩, hy, rfl⟩⟩
      rw [h1, h2, sup_comm]
    have hx' : (x : A) ∈ (L_N ⊔ Kζ_N).map N.val := by rw [hmap_eq]; exact x.2
    rcases hx' with ⟨y, hy, hyx⟩; exact (Subtype.ext hyx) ▸ hy
  let res₁ := IntermediateField.restrictRestrictAlgEquivMapHom K L_N Kζ_N N
  let eKζ_gal : (N ≃ₐ[Kζ] N) ≃* (N ≃ₐ[Kζ_N] N) :=
    { toFun := fun σ =>
        { toEquiv := σ.toEquiv, map_mul' := σ.map_mul', map_add' := σ.map_add',
          commutes' := fun y => σ.commutes ⟨y.1.1, y.2⟩ }
      invFun := fun τ =>
        { toEquiv := τ.toEquiv, map_mul' := τ.map_mul', map_add' := τ.map_add',
          commutes' := fun y => τ.commutes ⟨⟨y.1, hKN y.2⟩, y.2⟩ }
      left_inv := fun _ => by ext; rfl, right_inv := fun _ => by ext; rfl
      map_mul' := fun _ _ => by ext; rfl }
  let res : (N ≃ₐ[Kζ] N) →* (L ≃ₐ[K] L) :=
    (algAutMulEquiv eLN).toMonoidHom.comp (res₁.comp eKζ_gal.toMonoidHom)
  have hres_inj : Function.Injective res := (algAutMulEquiv eLN).injective.comp
    ((IntermediateField.restrictRestrictAlgEquivMapHom_injective L_N Kζ_N hsup_top).comp
      eKζ_gal.injective)
  have hsolv_N : Group.IsSolvable (N ≃ₐ[Kζ] N) :=
    Group.isSolvable_of_isSolvable_injective hres_inj
  have hfin_dvd : Module.finrank Kζ N ∣ m := by
    rw [← IsGalois.card_aut_eq_finrank,
      show m = Nat.card (L ≃ₐ[K] L) from (IsGalois.card_aut_eq_finrank K L).symm,
      Nat.card_congr (Equiv.ofInjective res hres_inj)]
    exact Subgroup.card_subgroup_dvd_card res.range
  have hN_rad : IsRadicalExtension K N := by
    refine isRadicalExtension_of_gal_isSolvable_aux N (Module.finrank Kζ N) Kζ hKN rfl
      hKζ_rad hfin_KζN hgal_KζN hsolv_N rfl fun q hq hqdvd => ?_
    rcases hqdvd.trans hfin_dvd with ⟨k, hk⟩
    refine ⟨⟨ζ ^ k, pow_mem (IntermediateField.mem_adjoin_simple_self K ζ) k⟩, ?_⟩
    rw [mem_primitiveRoots hq.pos]
    have hprim_A : IsPrimitiveRoot (ζ ^ k) q := by
      have hk_ne : k ≠ 0 := by rintro rfl; simp at hk; omega
      have hpow := hζ.pow_of_dvd hk_ne (⟨q, by rw [mul_comm]; exact hk⟩ : k ∣ m)
      rwa [show m / k = q by rw [hk, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk_ne)]] at hpow
    exact IsPrimitiveRoot.of_map_of_injective (f := Kζ.val) (by simpa using hprim_A)
      Kζ.val.injective
  refine ⟨N, hN_rad, ?_⟩
  rw [show algebraMap K N =
    (IntermediateField.inclusion (le_sup_right : L ≤ N)).toRingHom.comp (algebraMap K L) from rfl,
    ← Polynomial.map_map]; exact hsp_L.map _

/-- Galois's solvability criterion in characteristic zero: `p` is solvable by radicals iff
`p.Gal` is a solvable group. -/
theorem isSolvableByRadicals_iff_isSolvable_gal {K : Type u} [Field K] [CharZero K] (p : K[X]) :
    IsSolvableByRadicals p ↔ Group.IsSolvable p.Gal :=
  ⟨isSolvable_gal_of_isSolvableByRadicals, isSolvableByRadicals_of_isSolvable_gal⟩

/-! ### Section 4: Non-solvability of `S_n` and `A_n` for `n ≥ 5` (and sharpness for `n ≤ 4`) -/

/-- The symmetric group `Equiv.Perm (Fin n)` is not solvable for `n ≥ 5`. -/
theorem not_isSolvable_perm_fin {n : ℕ} (hn : 5 ≤ n) :
    ¬ Group.IsSolvable (Equiv.Perm (Fin n)) :=
  Equiv.Perm.not_isSolvable (Fin n) (by simpa using (Nat.cast_le (α := Cardinal.{0})).mpr hn)

/-- The alternating group `alternatingGroup (Fin n)` is not solvable for `n ≥ 5`. -/
theorem not_isSolvable_alternatingGroup_fin {n : ℕ} (hn : 5 ≤ n) :
    ¬ Group.IsSolvable (alternatingGroup (Fin n)) := by
  intro hsolv
  have : Group.IsSolvable (Equiv.Perm (Fin n) ⧸ alternatingGroup (Fin n)) :=
    Group.isSolvable_of_comm fun a b => by
      induction a using QuotientGroup.induction_on with
      | H x =>
        induction b using QuotientGroup.induction_on with
        | H y =>
          change (QuotientGroup.mk (x * y) : _ ⧸ alternatingGroup (Fin n)) =
            QuotientGroup.mk (y * x)
          rw [QuotientGroup.eq, Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, map_mul,
            map_mul, mul_comm (Equiv.Perm.sign y) (Equiv.Perm.sign x), inv_mul_cancel]
  exact not_isSolvable_perm_fin hn
    (Group.isSolvable_of_subgroup_quotient (alternatingGroup (Fin n)))

/-- Sharpness: the symmetric group `Equiv.Perm (Fin n)` is solvable for `n ≤ 4`. -/
theorem isSolvable_perm_fin_of_le_four {n : ℕ} (hn : n ≤ 4) :
    Group.IsSolvable (Equiv.Perm (Fin n)) :=
  Equiv.Perm.isSolvable (by simpa using hn)

/-! ### Section 5: Explicit irreducible rational quintic `X ^ 5 - 4 * X + 2` -/

/-- The explicit quintic polynomial `X ^ 5 - 4 * X + 2` over `ℚ`. -/
noncomputable def quinticOverQ : ℚ[X] := X ^ 5 - C 4 * X + C 2

/-- Definitional equation for `quinticOverQ`. -/
theorem quinticOverQ_def : quinticOverQ = X ^ 5 - C 4 * X + C 2 := by rfl

/-- `quinticOverQ` has degree `5`. -/
@[simp]
theorem quinticOverQ_natDegree : quinticOverQ.natDegree = 5 := by
  rw [quinticOverQ_def]; compute_degree!

private noncomputable def quinticOverZ : ℤ[X] := X ^ 5 - C 4 * X + C 2

private theorem quinticOverZ_natDegree : quinticOverZ.natDegree = 5 := by
  rw [quinticOverZ]; compute_degree!

private theorem quinticOverZ_monic : quinticOverZ.Monic := by
  rw [quinticOverZ]; monicity!

private theorem quinticOverZ_map_rat : quinticOverZ.map (Int.castRingHom ℚ) = quinticOverQ := by
  rw [quinticOverZ, quinticOverQ_def]; simp [map_ofNat]

/-- `quinticOverQ` is irreducible over `ℚ` (by Eisenstein's criterion at `2` and Gauss's lemma). -/
theorem quinticOverQ_irreducible : Irreducible quinticOverQ := by
  rw [← quinticOverZ_map_rat, ← Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    quinticOverZ_monic.isPrimitive]
  have hP : (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  refine Polynomial.irreducible_of_eisenstein_criterion (P := Ideal.span {(2 : ℤ)})
    hP ?_ ?_ ?_ ?_ quinticOverZ_monic.isPrimitive
  · rw [quinticOverZ_monic.leadingCoeff, Ideal.mem_span_singleton]; norm_num
  · intro n hn
    have hdeg : quinticOverZ.degree = 5 := by
      rw [Polynomial.degree_eq_natDegree quinticOverZ_monic.ne_zero, quinticOverZ_natDegree]; rfl
    rw [hdeg] at hn; have hn5 : n < 5 := WithBot.coe_lt_coe.mp hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> simp [quinticOverZ, Polynomial.coeff_X]
  · rw [Polynomial.degree_eq_natDegree quinticOverZ_monic.ne_zero, quinticOverZ_natDegree]; decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; simp [quinticOverZ]

private noncomputable def quinticRealFn (x : ℝ) : ℝ := x ^ 5 - 4 * x + 2

private theorem mem_rootSet_quinticOverQ_real_iff (x : ℝ) :
    x ∈ quinticOverQ.rootSet ℝ ↔ quinticRealFn x = 0 := by
  rw [Polynomial.mem_rootSet_of_ne quinticOverQ_irreducible.ne_zero]
  simp [quinticOverQ_def, quinticRealFn]

private theorem quinticRealFn_continuous : Continuous quinticRealFn := by
  unfold quinticRealFn; fun_prop

private theorem deriv_quinticRealFn (x : ℝ) : deriv quinticRealFn x = 5 * x ^ 4 - 4 := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 5) (5 * x ^ 4) x := by simpa using hasDerivAt_pow 5 x
  have h2 : HasDerivAt (fun t : ℝ => 4 * t) 4 x := by
    simpa using (hasDerivAt_id x).const_mul (4 : ℝ)
  have h : HasDerivAt quinticRealFn (5 * x ^ 4 - 4 + 0) x :=
    (h1.sub h2).add (hasDerivAt_const x (2 : ℝ))
  simpa using h.deriv

/-- `quinticOverQ` has exactly `3` real roots. -/
theorem quinticOverQ_card_real_roots : Fintype.card (quinticOverQ.rootSet ℝ) = 3 := by
  classical
  have hle : 3 ≤ Fintype.card (quinticOverQ.rootSet ℝ) := by
    obtain ⟨r₁, hr₁_mem, hr₁_zero⟩ : ∃ r₁ ∈ Set.Icc (-2 : ℝ) (-1), quinticRealFn r₁ = 0 :=
      intermediate_value_Icc (by norm_num) quinticRealFn_continuous.continuousOn
        (by norm_num [quinticRealFn])
    obtain ⟨r₂, hr₂_mem, hr₂_zero⟩ : ∃ r₂ ∈ Set.Icc (-1 : ℝ) 1, quinticRealFn r₂ = 0 :=
      intermediate_value_Icc' (by norm_num) quinticRealFn_continuous.continuousOn
        (by norm_num [quinticRealFn])
    obtain ⟨r₃, hr₃_mem, hr₃_zero⟩ : ∃ r₃ ∈ Set.Icc (1 : ℝ) 2, quinticRealFn r₃ = 0 :=
      intermediate_value_Icc (by norm_num) quinticRealFn_continuous.continuousOn
        (by norm_num [quinticRealFn])
    have hr₁_lt : r₁ < -1 := lt_of_le_of_ne hr₁_mem.2
      (by rintro rfl; norm_num [quinticRealFn] at hr₁_zero)
    have hr₂_gt : -1 < r₂ := lt_of_le_of_ne hr₂_mem.1
      (by rintro rfl; norm_num [quinticRealFn] at hr₂_zero)
    have hr₂_lt : r₂ < 1 := lt_of_le_of_ne hr₂_mem.2
      (by rintro rfl; norm_num [quinticRealFn] at hr₂_zero)
    have hr₃_gt : 1 < r₃ := lt_of_le_of_ne hr₃_mem.1
      (by rintro rfl; norm_num [quinticRealFn] at hr₃_zero)
    let p₁ : quinticOverQ.rootSet ℝ := ⟨r₁, (mem_rootSet_quinticOverQ_real_iff r₁).mpr hr₁_zero⟩
    let p₂ : quinticOverQ.rootSet ℝ := ⟨r₂, (mem_rootSet_quinticOverQ_real_iff r₂).mpr hr₂_zero⟩
    let p₃ : quinticOverQ.rootSet ℝ := ⟨r₃, (mem_rootSet_quinticOverQ_real_iff r₃).mpr hr₃_zero⟩
    have h12 : p₁ ≠ p₂ := fun h => by have := congrArg Subtype.val h; linarith
    have h13 : p₁ ≠ p₃ := fun h => by have := congrArg Subtype.val h; linarith
    have h23 : p₂ ≠ p₃ := fun h => by have := congrArg Subtype.val h; linarith
    calc 3 = ({p₁, p₂, p₃} : Finset (quinticOverQ.rootSet ℝ)).card := by simp [h12, h13, h23]
      _ ≤ Fintype.card (quinticOverQ.rootSet ℝ) := Finset.card_le_univ _
  have hge : Fintype.card (quinticOverQ.rootSet ℝ) ≤ 3 := by
    by_contra hlt; push Not at hlt
    have hfin := quinticOverQ.rootSet_finite ℝ
    have hs_card : 4 ≤ hfin.toFinset.card := by rw [Set.Finite.card_toFinset hfin]; omega
    obtain ⟨t, hts, ht_card⟩ := Finset.exists_subset_card_eq hs_card
    let e : Fin 4 ↪o ℝ := t.orderEmbOfFin ht_card
    have he_mem : ∀ i : Fin 4, quinticRealFn (e i) = 0 := fun i =>
      (mem_rootSet_quinticOverQ_real_iff (e i)).mp
        (hfin.mem_toFinset.mp (hts (Finset.orderEmbOfFin_mem t ht_card i)))
    obtain ⟨u₁, hu₁_mem, hu₁_deriv⟩ :=
      exists_deriv_eq_zero (e.strictMono (by decide : (0 : Fin 4) < 1))
        quinticRealFn_continuous.continuousOn ((he_mem 0).trans (he_mem 1).symm)
    obtain ⟨u₂, hu₂_mem, hu₂_deriv⟩ :=
      exists_deriv_eq_zero (e.strictMono (by decide : (1 : Fin 4) < 2))
        quinticRealFn_continuous.continuousOn ((he_mem 1).trans (he_mem 2).symm)
    obtain ⟨u₃, hu₃_mem, hu₃_deriv⟩ :=
      exists_deriv_eq_zero (e.strictMono (by decide : (2 : Fin 4) < 3))
        quinticRealFn_continuous.continuousOn ((he_mem 2).trans (he_mem 3).symm)
    rw [deriv_quinticRealFn] at hu₁_deriv hu₂_deriv hu₃_deriv
    have hu12 : u₁ < u₂ := lt_trans hu₁_mem.2 hu₂_mem.1
    have hu23 : u₂ < u₃ := lt_trans hu₂_mem.2 hu₃_mem.1
    have hsq12 : u₁ ^ 2 = u₂ ^ 2 := by
      have : (u₁ ^ 2 - u₂ ^ 2) * (u₁ ^ 2 + u₂ ^ 2) = 0 := by nlinarith
      have : 0 < u₁ ^ 2 + u₂ ^ 2 := by nlinarith [sq_nonneg u₁, sq_nonneg u₂]
      nlinarith
    have hsq23 : u₂ ^ 2 = u₃ ^ 2 := by
      have : (u₂ ^ 2 - u₃ ^ 2) * (u₂ ^ 2 + u₃ ^ 2) = 0 := by nlinarith
      have : 0 < u₂ ^ 2 + u₃ ^ 2 := by nlinarith [sq_nonneg u₂, sq_nonneg u₃]
      nlinarith
    have : u₁ = -u₂ := by nlinarith
    have : u₂ = -u₃ := by nlinarith
    linarith
  exact le_antisymm hge hle

/-- `quinticOverQ` has `5` distinct complex roots. -/
theorem quinticOverQ_card_complex_roots : Fintype.card (quinticOverQ.rootSet ℂ) = 5 := by
  rw [Polynomial.card_rootSet_eq_natDegree quinticOverQ_irreducible.separable
    (IsAlgClosed.splits _), quinticOverQ_natDegree]

/-- The Galois group of `quinticOverQ` over `ℚ` is isomorphic to `S₅`. -/
theorem quinticOverQ_gal_mulEquiv_perm_fin_five :
    Nonempty (quinticOverQ.Gal ≃* Equiv.Perm (Fin 5)) := by
  have : Fact ((quinticOverQ.map (algebraMap ℚ ℂ)).Splits) := Polynomial.Gal.splits_ℚ_ℂ
  have hdeg_prime : quinticOverQ.natDegree.Prime := by rw [quinticOverQ_natDegree]; decide
  have hroots : Fintype.card (quinticOverQ.rootSet ℂ) =
      Fintype.card (quinticOverQ.rootSet ℝ) + 2 := by
    rw [quinticOverQ_card_complex_roots, quinticOverQ_card_real_roots]
  let e1 : quinticOverQ.Gal ≃* Equiv.Perm (quinticOverQ.rootSet ℂ) :=
    MulEquiv.ofBijective _ (Polynomial.Gal.galActionHom_bijective_of_prime_degree
      quinticOverQ_irreducible hdeg_prime hroots)
  let e2 : quinticOverQ.rootSet ℂ ≃ Fin 5 :=
    Fintype.equivFinOfCardEq quinticOverQ_card_complex_roots
  exact ⟨e1.trans
    { toEquiv := Equiv.permCongr e2
      map_mul' := fun _ _ => by ext x; simp [Equiv.permCongr_apply] }⟩

/-- The Galois group of `quinticOverQ` is not solvable. -/
theorem quinticOverQ_not_isSolvable_gal : ¬ Group.IsSolvable quinticOverQ.Gal := by
  intro hsolv; obtain ⟨e⟩ := quinticOverQ_gal_mulEquiv_perm_fin_five
  exact not_isSolvable_perm_fin (by decide)
    (Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective)

/-- `quinticOverQ` is not solvable by radicals over `ℚ`. -/
theorem quinticOverQ_not_isSolvableByRadicals : ¬ IsSolvableByRadicals quinticOverQ :=
  fun h => quinticOverQ_not_isSolvable_gal (isSolvable_gal_of_isSolvableByRadicals h)

/-- Existence of an irreducible rational quintic with Galois group `S₅` not solvable by radicals. -/
theorem exists_quinticOverQ_notSolvableByRadicals :
    ∃ p : ℚ[X], Irreducible p ∧ p.natDegree = 5 ∧
      Nonempty (p.Gal ≃* Equiv.Perm (Fin 5)) ∧ ¬ IsSolvableByRadicals p :=
  ⟨quinticOverQ, quinticOverQ_irreducible, quinticOverQ_natDegree,
    quinticOverQ_gal_mulEquiv_perm_fin_five, quinticOverQ_not_isSolvableByRadicals⟩

/-! ### Section 6: Positive non-vacuity witnesses -/

/-- Positive witness: `X ^ 2 - 2` over `ℚ` is solvable by radicals. -/
theorem isSolvableByRadicals_X_sq_sub_two_rat :
    IsSolvableByRadicals ((X ^ 2 - C 2) : ℚ[X]) :=
  isSolvableByRadicals_X_pow_sub_C 2 (2 : ℚ)

private theorem irreducible_X_pow_sub_two_rat {n : ℕ} (hn : 0 < n) :
    Irreducible ((X ^ n - C 2) : ℚ[X]) := by
  have hmon : (X ^ n - C 2 : ℤ[X]).Monic := Polynomial.monic_X_pow_sub_C 2 (Nat.ne_of_gt hn)
  have hmap : (X ^ n - C 2 : ℤ[X]).map (Int.castRingHom ℚ) = X ^ n - C 2 := by simp [map_ofNat]
  rw [← hmap, ← Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive]
  have hP : (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  refine Polynomial.irreducible_of_eisenstein_criterion (P := Ideal.span {(2 : ℤ)})
    hP ?_ ?_ ?_ ?_ hmon.isPrimitive
  · rw [hmon.leadingCoeff, Ideal.mem_span_singleton]; norm_num
  · intro k hk
    rw [Polynomial.degree_X_pow_sub_C hn] at hk
    have hkn : k < n := WithBot.coe_lt_coe.mp hk
    rw [Ideal.mem_span_singleton, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (fun h => absurd h (Nat.ne_of_lt hkn)), zero_sub, Polynomial.coeff_C]
    split_ifs <;> norm_num
  · rw [Polynomial.degree_X_pow_sub_C hn]; exact WithBot.coe_pos.mpr hn
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h => absurd h.symm (Nat.ne_of_gt hn)),
      zero_sub, Polynomial.coeff_C_zero]; norm_num

/-- Non-vacuity witness: strictly ascending `RadicalTower ℚ (AlgebraicClosure ℚ)` of length `2`. -/
theorem exists_radicalTower_rat_length_two :
    ∃ T : RadicalTower ℚ (AlgebraicClosure ℚ),
      T.length = 2 ∧ T.step 0 < T.step 1 ∧ T.step 1 < T.step 2 := by
  let A := AlgebraicClosure ℚ
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (X ^ 2 - C (algebraMap ℚ A 2) : A[X])
    (by rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < 2)]; decide)
  replace hα : α ^ 2 = algebraMap ℚ A 2 := by simpa [Polynomial.IsRoot.def, sub_eq_zero] using hα
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (X ^ 2 - C α : A[X])
    (by rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < 2)]; decide)
  replace hβ : β ^ 2 = α := by simpa [Polynomial.IsRoot.def, sub_eq_zero] using hβ
  have hstep1 : IsSimpleRadicalStep (RadicalTower.trivial ℚ A).top
      ((⊥ : IntermediateField ℚ A) ⊔ IntermediateField.adjoin ℚ {α}) := by
    rw [RadicalTower.top_trivial]
    exact ⟨α, 2, by decide, by rw [hα]; exact IntermediateField.algebraMap_mem _ 2, rfl⟩
  let T1 : RadicalTower ℚ A := (RadicalTower.trivial ℚ A).snoc hstep1
  have hstep2 : IsSimpleRadicalStep T1.top (T1.top ⊔ IntermediateField.adjoin ℚ {β}) := by
    refine ⟨β, 2, by decide, ?_, rfl⟩
    rw [hβ, RadicalTower.top_snoc]
    exact (le_sup_right : IntermediateField.adjoin ℚ {α} ≤ ⊥ ⊔ IntermediateField.adjoin ℚ {α})
      (IntermediateField.mem_adjoin_simple_self ℚ α)
  let T : RadicalTower ℚ A := T1.snoc hstep2
  have hmin_α : minpoly ℚ α = X ^ 2 - C 2 :=
    (minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_two_rat (by decide))
      (by simp [hα]) (Polynomial.monic_X_pow_sub_C 2 (by decide))).symm
  have hmin_β : minpoly ℚ β = X ^ 4 - C 2 := by
    have hβ4 : β ^ 4 = algebraMap ℚ A 2 := by
      calc β ^ 4 = (β ^ 2) ^ 2 := by ring
        _ = α ^ 2 := by rw [hβ]
        _ = algebraMap ℚ A 2 := hα
    exact (minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_two_rat (by decide))
      (by simp [hβ4]) (Polynomial.monic_X_pow_sub_C 2 (by decide))).symm
  have hlen : T.length = 2 := by simp [T, T1]
  have h01 : (0 : Fin (T.length + 1)) ≤ 1 := by
    change (0 : Fin (T.length + 1)).1 ≤ (1 : Fin (T.length + 1)).1; simp [hlen]
  have h12 : (1 : Fin (T.length + 1)) ≤ 2 := by
    change (1 : Fin (T.length + 1)).1 ≤ (2 : Fin (T.length + 1)).1; simp [hlen]
  have hstep1_eq : T.step 1 = IntermediateField.adjoin ℚ ({α} : Set A) := by
    change snocStep T1 (T1.top ⊔ IntermediateField.adjoin ℚ {β}) 1 = _
    simp [snocStep, T1, RadicalTower.snoc]
  have hstep2_eq : T.step 2 = T1.top ⊔ IntermediateField.adjoin ℚ ({β} : Set A) := by
    change snocStep T1 (T1.top ⊔ IntermediateField.adjoin ℚ {β}) 2 = _
    simp [snocStep, T1, RadicalTower.snoc]
  refine ⟨T, hlen, lt_of_le_of_ne (T.step_mono h01) ?_, lt_of_le_of_ne (T.step_mono h12) ?_⟩
  · intro hEq
    have hα_mem : α ∈ (⊥ : IntermediateField ℚ A) := by
      have h1 : α ∈ T.step 1 := hstep1_eq ▸ IntermediateField.mem_adjoin_simple_self ℚ α
      rw [← hEq, T.bot_eq] at h1; exact h1
    rcases IntermediateField.mem_bot.mp hα_mem with ⟨q, hq⟩
    have hdeg1 : (minpoly ℚ α).natDegree = 1 := by rw [← hq, minpoly.eq_X_sub_C]; simp
    rw [hmin_α, Polynomial.natDegree_X_pow_sub_C] at hdeg1; omega
  · intro hEq
    have hβ_in : β ∈ IntermediateField.adjoin ℚ ({α} : Set A) := by
      have h2 : β ∈ T.step 2 := by
        rw [hstep2_eq]
        exact (le_sup_right : IntermediateField.adjoin ℚ {β} ≤
          T1.top ⊔ IntermediateField.adjoin ℚ {β})
          (IntermediateField.mem_adjoin_simple_self ℚ β)
      rw [← hEq, hstep1_eq] at h2; exact h2
    have hle_sub : IntermediateField.adjoin ℚ ({β} : Set A) ≤
        IntermediateField.adjoin ℚ ({α} : Set A) :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ rfl; exact hβ_in)
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({α} : Set A)) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)
    have hfin_α : Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set A)).toSubmodule = 2 := by
      change Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set A)) = 2
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α), hmin_α,
        Polynomial.natDegree_X_pow_sub_C]
    have hfin_β : Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set A)).toSubmodule = 4 := by
      change Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set A)) = 4
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral β), hmin_β,
        Polynomial.natDegree_X_pow_sub_C]
    have : Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set A)).toSubmodule ≤
        Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set A)).toSubmodule :=
      Submodule.finrank_mono fun x hx => hle_sub hx
    omega

end FieldTheory.KummerKrullRadical

end
