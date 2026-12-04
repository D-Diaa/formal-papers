/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.SubmodularityRatio.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak DR-Submodularity and Two-Sided Weak Submodularity Ratios

Foundational theory of $\alpha$-weakly diminishing-returns ($\alpha$-weakly DR) submodular
functions (Kuhnle et al. 2018) and $(\gamma, \beta)$-weakly submodular set functions
(Thiéry--Ward 2022) on finite subsets `Finset E → ℝ`:

1. **Weak DR-submodularity (`Optimization.IsWeaklyDRSubmodular`)**:
   $\alpha\,\Delta_f(v \mid B) \le \Delta_f(v \mid A)$ for all $A \subseteq B$ and $v \notin B$,
   with exact equivalence to `TauCeti.IsSubmodular f` at $\alpha = 1$.
2. **Lower and upper weak submodularity (`Optimization.IsLowerWeaklySubmodular`,
   `Optimization.IsUpperWeaklySubmodular`, `Optimization.IsWeaklySubmodularPair`)**:
   the lower ratio inequality
   $\gamma\,(f(B) - f(A)) \le \sum_{v \in B \setminus A} \Delta_f(v \mid A)$
   and upper ratio inequality
   $\sum_{v \in B \setminus A} \Delta_f(v \mid B \setminus \{v\}) \le \beta\,(f(B) - f(A))$
   for $A \subseteq B$, together with closure under sums and nonnegative scaling, pair-contraction
   inequality, and equivalence with `submodularityRatio`.
3. **Weak-DR to $(\alpha, \alpha^{-1})$-weakly submodular bridge and Thiéry--Ward lower bound**:
   any $\alpha$-weakly DR-submodular function ($\alpha > 0$) is $(\alpha, \alpha^{-1})$-weakly
   submodular, and $\phi(\gamma, \beta) := \beta(1 - \gamma) + \gamma^2 \ge 3 / 4$ whenever
   $\gamma \le 1$ and $\beta \ge 1$.
4. **Nontrivial finite witnesses**: `Fin 2` quadratic cardinality witnesses separating
   submodularity, weak DR-submodularity (`α = 1 / 3`), and two-sided weak submodularity
   (`(γ, β) = (1 / 2, 3 / 2)`).

## Main declarations

* `Optimization.IsWeaklyDRSubmodular`, `Optimization.IsLowerWeaklySubmodular`,
  `Optimization.IsUpperWeaklySubmodular`, `Optimization.IsWeaklySubmodularPair`,
  `Optimization.weakSubmodularPhi`.
* `Optimization.IsWeaklyDRSubmodular.isLowerWeaklySubmodular`,
  `Optimization.IsWeaklyDRSubmodular.isUpperWeaklySubmodular`,
  `Optimization.IsWeaklyDRSubmodular.isWeaklySubmodularPair`.
* `Optimization.isWeaklyDRSubmodular_one_iff_isSubmodular`,
  `Optimization.isLowerWeaklySubmodular_one_iff_isSubmodular`,
  `Optimization.isLowerWeaklySubmodular_iff_forall_le_submodularityRatio`.
* `Optimization.thieryWard_phi_ge_three_quarters`,
  `Optimization.exists_nontrivial_isWeaklyDRSubmodular_strict`,
  `Optimization.exists_nontrivial_isWeaklySubmodularPair_strict`.
-/

public section

namespace Optimization

/-! ### Definitions and basic algebraic API -/

section WeakSubmodularDefs

variable {E : Type*} [DecidableEq E]

/-- A set function `f : Finset E → ℝ` is `α`-weakly DR-submodular if for all `A ⊆ B` and `v ∉ B`,
`α * marginalReturn f v B ≤ marginalReturn f v A`. -/
def IsWeaklyDRSubmodular (α : ℝ) (f : Finset E → ℝ) : Prop :=
  ∀ ⦃A B : Finset E⦄ ⦃v : E⦄, A ⊆ B → v ∉ B → α * marginalReturn f v B ≤ marginalReturn f v A

/-- Definitional formula for `Optimization.IsWeaklyDRSubmodular`. -/
lemma isWeaklyDRSubmodular_def (α : ℝ) (f : Finset E → ℝ) :
    IsWeaklyDRSubmodular α f =
      (∀ ⦃A B : Finset E⦄ ⦃v : E⦄, A ⊆ B → v ∉ B →
        α * marginalReturn f v B ≤ marginalReturn f v A) := by
  rfl

/-- Characterization of `Optimization.IsWeaklyDRSubmodular`. -/
lemma isWeaklyDRSubmodular_iff {α : ℝ} {f : Finset E → ℝ} :
    IsWeaklyDRSubmodular α f ↔
      ∀ ⦃A B : Finset E⦄ ⦃v : E⦄, A ⊆ B → v ∉ B →
        α * marginalReturn f v B ≤ marginalReturn f v A := by
  rfl

/-- Extract the diminishing-returns inequality from `Optimization.IsWeaklyDRSubmodular`. -/
lemma IsWeaklyDRSubmodular.apply {α : ℝ} {f : Finset E → ℝ} (hf : IsWeaklyDRSubmodular α f)
    {A B : Finset E} {v : E} (hAB : A ⊆ B) (hv : v ∉ B) :
    α * marginalReturn f v B ≤ marginalReturn f v A :=
  hf hAB hv

/-- Monotonicity of `IsWeaklyDRSubmodular` downward in the DR ratio `α` for monotone `f`. -/
theorem IsWeaklyDRSubmodular.anti {α₁ α₂ : ℝ} {f : Finset E → ℝ} (hf_mono : Monotone f)
    (hα : α₁ ≤ α₂) (hf : IsWeaklyDRSubmodular α₂ f) : IsWeaklyDRSubmodular α₁ f := by
  intro A B v hAB hv
  exact (mul_le_mul_of_nonneg_right hα (hf_mono.marginalReturn_nonneg v B)).trans (hf hAB hv)

/-- Sum of `α`-weakly DR-submodular functions is `α`-weakly DR-submodular. -/
theorem IsWeaklyDRSubmodular.add {α : ℝ} {f g : Finset E → ℝ}
    (hf : IsWeaklyDRSubmodular α f) (hg : IsWeaklyDRSubmodular α g) :
    IsWeaklyDRSubmodular α (fun S ↦ f S + g S) := by
  intro A B v hAB hv
  simp only [marginalReturn_add, mul_add]
  exact add_le_add (hf hAB hv) (hg hAB hv)

/-- Nonnegative scalar multiple of an `α`-weakly DR-submodular function is `α`-weakly
DR-submodular. -/
theorem IsWeaklyDRSubmodular.smul {α c : ℝ} {f : Finset E → ℝ} (hc : 0 ≤ c)
    (hf : IsWeaklyDRSubmodular α f) : IsWeaklyDRSubmodular α (fun S ↦ c * f S) := by
  intro A B v hAB hv
  simp only [marginalReturn_def]
  have h1 : α * (c * f (insert v B) - c * f B) = c * (α * marginalReturn f v B) := by
    rw [marginalReturn_def]; ring
  have h2 : c * f (insert v A) - c * f A = c * marginalReturn f v A := by
    rw [marginalReturn_def]; ring
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left (hf hAB hv) hc

/-- Constant set functions are `α`-weakly DR-submodular for any `α`. -/
theorem isWeaklyDRSubmodular_const (α c : ℝ) : IsWeaklyDRSubmodular α (fun _ : Finset E ↦ c) := by
  intro A B v _ _
  simp [marginalReturn_const]

/-- A set function `f : Finset E → ℝ` is `γ`-weakly submodular from below if for all `A ⊆ B`,
`γ * (f B - f A) ≤ ∑ v ∈ B \ A, marginalReturn f v A`. -/
def IsLowerWeaklySubmodular (γ : ℝ) (f : Finset E → ℝ) : Prop :=
  ∀ ⦃A B : Finset E⦄, A ⊆ B → γ * (f B - f A) ≤ ∑ v ∈ B \ A, marginalReturn f v A

/-- Definitional formula for `Optimization.IsLowerWeaklySubmodular`. -/
lemma isLowerWeaklySubmodular_def (γ : ℝ) (f : Finset E → ℝ) :
    IsLowerWeaklySubmodular γ f =
      (∀ ⦃A B : Finset E⦄, A ⊆ B → γ * (f B - f A) ≤ ∑ v ∈ B \ A, marginalReturn f v A) := by
  rfl

/-- Characterization of `Optimization.IsLowerWeaklySubmodular`. -/
lemma isLowerWeaklySubmodular_iff {γ : ℝ} {f : Finset E → ℝ} :
    IsLowerWeaklySubmodular γ f ↔
      ∀ ⦃A B : Finset E⦄, A ⊆ B → γ * (f B - f A) ≤ ∑ v ∈ B \ A, marginalReturn f v A := by
  rfl

/-- Extract the lower weak-submodularity inequality for `A ⊆ B`. -/
lemma IsLowerWeaklySubmodular.apply {γ : ℝ} {f : Finset E → ℝ} (hf : IsLowerWeaklySubmodular γ f)
    {A B : Finset E} (hAB : A ⊆ B) :
    γ * (f B - f A) ≤ ∑ v ∈ B \ A, marginalReturn f v A :=
  hf hAB

/-- Contraction form of `IsLowerWeaklySubmodular`: for disjoint `A` and `S`,
`γ * contractSetFn f A S ≤ ∑ v ∈ S, marginalReturn f v A`. -/
theorem IsLowerWeaklySubmodular.contractSetFn_le {γ : ℝ} {f : Finset E → ℝ}
    (hf : IsLowerWeaklySubmodular γ f) {A S : Finset E} (hAS : Disjoint A S) :
    γ * contractSetFn f A S ≤ ∑ v ∈ S, marginalReturn f v A := by
  have h := hf (Finset.subset_union_left (s₁ := A) (s₂ := S))
  have hsdiff : (A ∪ S) \ A = S := Finset.union_sdiff_cancel_left hAS
  rw [hsdiff] at h
  rw [contractSetFn_def, Finset.union_comm S A]
  exact h

/-- Monotonicity of `IsLowerWeaklySubmodular` downward in `γ` for monotone `f`. -/
theorem IsLowerWeaklySubmodular.anti {γ₁ γ₂ : ℝ} {f : Finset E → ℝ} (hf_mono : Monotone f)
    (hγ : γ₁ ≤ γ₂) (hf : IsLowerWeaklySubmodular γ₂ f) : IsLowerWeaklySubmodular γ₁ f := by
  intro A B hAB
  have hnonneg : 0 ≤ f B - f A := sub_nonneg.mpr (hf_mono hAB)
  exact (mul_le_mul_of_nonneg_right hγ hnonneg).trans (hf hAB)

/-- Sum of `γ`-lower weakly submodular functions is `γ`-lower weakly submodular. -/
theorem IsLowerWeaklySubmodular.add {γ : ℝ} {f g : Finset E → ℝ}
    (hf : IsLowerWeaklySubmodular γ f) (hg : IsLowerWeaklySubmodular γ g) :
    IsLowerWeaklySubmodular γ (fun S ↦ f S + g S) := by
  intro A B hAB
  simp only [marginalReturn_add, Finset.sum_add_distrib]
  have h1 : γ * (f B + g B - (f A + g A)) = γ * (f B - f A) + γ * (g B - g A) := by ring
  rw [h1]
  exact add_le_add (hf hAB) (hg hAB)

/-- Nonnegative scaling preserves `IsLowerWeaklySubmodular`. -/
theorem IsLowerWeaklySubmodular.smul {γ c : ℝ} {f : Finset E → ℝ} (hc : 0 ≤ c)
    (hf : IsLowerWeaklySubmodular γ f) : IsLowerWeaklySubmodular γ (fun S ↦ c * f S) := by
  intro A B hAB
  have h1 : γ * (c * f B - c * f A) = c * (γ * (f B - f A)) := by ring
  have h2 : ∑ v ∈ B \ A, marginalReturn (fun S ↦ c * f S) v A =
      c * ∑ v ∈ B \ A, marginalReturn f v A := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [marginalReturn_def, marginalReturn_def]; ring
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left (hf hAB) hc

/-- Two-element marginal inequality from `IsLowerWeaklySubmodular`:
`γ * marginalReturn f e₁ (insert e₂ B) - (1 - γ) * marginalReturn f e₂ B ≤
marginalReturn f e₁ B`. -/
theorem IsLowerWeaklySubmodular.sub_mul_marginalReturn_pair {γ : ℝ} {f : Finset E → ℝ}
    (hf_mono : Monotone f) (hγ1 : γ ≤ 1) (hf : IsLowerWeaklySubmodular γ f)
    (B : Finset E) (e₁ e₂ : E) :
    γ * marginalReturn f e₁ (insert e₂ B) - (1 - γ) * marginalReturn f e₂ B ≤
      marginalReturn f e₁ B := by
  have he1 : 0 ≤ marginalReturn f e₁ B := hf_mono.marginalReturn_nonneg e₁ B
  have he2 : 0 ≤ marginalReturn f e₂ B := hf_mono.marginalReturn_nonneg e₂ B
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  by_cases heq : e₁ = e₂
  · subst heq
    have hm0 : marginalReturn f e₁ (insert e₁ B) = 0 :=
      marginalReturn_of_mem f (Finset.mem_insert_self e₁ B)
    rw [hm0, mul_zero, zero_sub]
    nlinarith
  · by_cases h2B : e₂ ∈ B
    · rw [Finset.insert_eq_of_mem h2B, marginalReturn_of_mem f h2B, mul_zero, sub_zero]
      nlinarith
    · by_cases h1B : e₁ ∈ B
      · have hm1 : marginalReturn f e₁ (insert e₂ B) = 0 :=
          marginalReturn_of_mem f (Finset.mem_insert_of_mem h1B)
        have hm2 : marginalReturn f e₁ B = 0 := marginalReturn_of_mem f h1B
        rw [hm1, hm2, mul_zero, zero_sub]
        nlinarith
      · have hsub : B ⊆ insert e₁ (insert e₂ B) :=
          (Finset.subset_insert e₂ B).trans (Finset.subset_insert e₁ (insert e₂ B))
        have hlow := hf hsub
        have hsdiff : insert e₁ (insert e₂ B) \ B = ({e₁, e₂} : Finset E) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | hxB, hxnot⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hxB hxnot
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, h1B⟩
            · exact ⟨Or.inr (Or.inl rfl), h2B⟩
        rw [hsdiff, Finset.sum_pair heq] at hlow
        have hdiff : f (insert e₁ (insert e₂ B)) - f B =
            marginalReturn f e₁ (insert e₂ B) + marginalReturn f e₂ B := by
          rw [marginalReturn_def, marginalReturn_def]; ring
        rw [hdiff] at hlow
        linarith

/-- A set function `f : Finset E → ℝ` is `β`-weakly submodular from above if for all `A ⊆ B`,
`∑ v ∈ B \ A, marginalReturn f v (B.erase v) ≤ β * (f B - f A)`. -/
def IsUpperWeaklySubmodular (β : ℝ) (f : Finset E → ℝ) : Prop :=
  ∀ ⦃A B : Finset E⦄, A ⊆ B → ∑ v ∈ B \ A, marginalReturn f v (B.erase v) ≤ β * (f B - f A)

/-- Definitional formula for `Optimization.IsUpperWeaklySubmodular`. -/
lemma isUpperWeaklySubmodular_def (β : ℝ) (f : Finset E → ℝ) :
    IsUpperWeaklySubmodular β f =
      (∀ ⦃A B : Finset E⦄, A ⊆ B →
        ∑ v ∈ B \ A, marginalReturn f v (B.erase v) ≤ β * (f B - f A)) := by
  rfl

/-- Characterization of `Optimization.IsUpperWeaklySubmodular`. -/
lemma isUpperWeaklySubmodular_iff {β : ℝ} {f : Finset E → ℝ} :
    IsUpperWeaklySubmodular β f ↔
      ∀ ⦃A B : Finset E⦄, A ⊆ B →
        ∑ v ∈ B \ A, marginalReturn f v (B.erase v) ≤ β * (f B - f A) := by
  rfl

/-- Extract the upper weak-submodularity inequality for `A ⊆ B`. -/
lemma IsUpperWeaklySubmodular.apply {β : ℝ} {f : Finset E → ℝ} (hf : IsUpperWeaklySubmodular β f)
    {A B : Finset E} (hAB : A ⊆ B) :
    ∑ v ∈ B \ A, marginalReturn f v (B.erase v) ≤ β * (f B - f A) :=
  hf hAB

/-- Monotonicity of `IsUpperWeaklySubmodular` upward in `β` for monotone `f`. -/
theorem IsUpperWeaklySubmodular.mono {β₁ β₂ : ℝ} {f : Finset E → ℝ} (hf_mono : Monotone f)
    (hβ : β₁ ≤ β₂) (hf : IsUpperWeaklySubmodular β₁ f) : IsUpperWeaklySubmodular β₂ f := by
  intro A B hAB
  have hnonneg : 0 ≤ f B - f A := sub_nonneg.mpr (hf_mono hAB)
  exact (hf hAB).trans (mul_le_mul_of_nonneg_right hβ hnonneg)

/-- Sum of `β`-upper weakly submodular functions is `β`-upper weakly submodular. -/
theorem IsUpperWeaklySubmodular.add {β : ℝ} {f g : Finset E → ℝ}
    (hf : IsUpperWeaklySubmodular β f) (hg : IsUpperWeaklySubmodular β g) :
    IsUpperWeaklySubmodular β (fun S ↦ f S + g S) := by
  intro A B hAB
  simp only [marginalReturn_add, Finset.sum_add_distrib]
  have h1 : β * (f B + g B - (f A + g A)) = β * (f B - f A) + β * (g B - g A) := by ring
  rw [h1]
  exact add_le_add (hf hAB) (hg hAB)

/-- Nonnegative scaling preserves `IsUpperWeaklySubmodular`. -/
theorem IsUpperWeaklySubmodular.smul {β c : ℝ} {f : Finset E → ℝ} (hc : 0 ≤ c)
    (hf : IsUpperWeaklySubmodular β f) : IsUpperWeaklySubmodular β (fun S ↦ c * f S) := by
  intro A B hAB
  have h1 : β * (c * f B - c * f A) = c * (β * (f B - f A)) := by ring
  have h2 : ∑ v ∈ B \ A, marginalReturn (fun S ↦ c * f S) v (B.erase v) =
      c * ∑ v ∈ B \ A, marginalReturn f v (B.erase v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [marginalReturn_def, marginalReturn_def]; ring
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left (hf hAB) hc

/-- Two-sided `(γ, β)`-weak submodularity combining lower ratio `γ` and upper ratio `β`. -/
def IsWeaklySubmodularPair (γ β : ℝ) (f : Finset E → ℝ) : Prop :=
  IsLowerWeaklySubmodular γ f ∧ IsUpperWeaklySubmodular β f

/-- Definitional formula for `Optimization.IsWeaklySubmodularPair`. -/
lemma isWeaklySubmodularPair_def (γ β : ℝ) (f : Finset E → ℝ) :
    IsWeaklySubmodularPair γ β f = (IsLowerWeaklySubmodular γ f ∧ IsUpperWeaklySubmodular β f) := by
  rfl

/-- Characterization of `Optimization.IsWeaklySubmodularPair`. -/
@[simp, grind =]
lemma isWeaklySubmodularPair_iff {γ β : ℝ} {f : Finset E → ℝ} :
    IsWeaklySubmodularPair γ β f ↔ IsLowerWeaklySubmodular γ f ∧ IsUpperWeaklySubmodular β f := by
  rfl

/-- Extract lower weak submodularity from `Optimization.IsWeaklySubmodularPair`. -/
lemma IsWeaklySubmodularPair.lower {γ β : ℝ} {f : Finset E → ℝ}
    (hf : IsWeaklySubmodularPair γ β f) : IsLowerWeaklySubmodular γ f := hf.1

/-- Extract upper weak submodularity from `Optimization.IsWeaklySubmodularPair`. -/
lemma IsWeaklySubmodularPair.upper {γ β : ℝ} {f : Finset E → ℝ}
    (hf : IsWeaklySubmodularPair γ β f) : IsUpperWeaklySubmodular β f := hf.2

/-! ### Weak-DR to two-sided weak submodularity and submodular equivalences -/

/-- Every `α`-weakly DR-submodular set function is `α`-weakly submodular from below. -/
theorem IsWeaklyDRSubmodular.isLowerWeaklySubmodular {α : ℝ} {f : Finset E → ℝ}
    (hf : IsWeaklyDRSubmodular α f) : IsLowerWeaklySubmodular α f := by
  intro A B hAB
  have hgen : ∀ S : Finset E, Disjoint A S →
      α * (f (A ∪ S) - f A) ≤ ∑ v ∈ S, marginalReturn f v A := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert v S' hvS ih =>
      intro hAS
      rw [Finset.disjoint_insert_right] at hAS
      have hsub : A ⊆ A ∪ S' := Finset.subset_union_left
      have hvnot : v ∉ A ∪ S' := by simp [hAS.1, hvS]
      have hstep : α * marginalReturn f v (A ∪ S') ≤ marginalReturn f v A := hf hsub hvnot
      have hsplit : f (A ∪ insert v S') - f A =
          marginalReturn f v (A ∪ S') + (f (A ∪ S') - f A) := by
        rw [Finset.union_insert, marginalReturn_def]; ring
      rw [hsplit, mul_add, Finset.sum_insert hvS]
      linarith [ih hAS.2]
  have hBA : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset hAB
  simpa [hBA] using hgen (B \ A) Finset.disjoint_sdiff

/-- Every `α`-weakly DR-submodular set function with `0 < α` is `α⁻¹`-weakly submodular from
above. -/
theorem IsWeaklyDRSubmodular.isUpperWeaklySubmodular {α : ℝ} {f : Finset E → ℝ} (hα : 0 < α)
    (hf : IsWeaklyDRSubmodular α f) : IsUpperWeaklySubmodular α⁻¹ f := by
  intro A B hAB
  have hgen : ∀ S : Finset E, Disjoint A S → A ∪ S ⊆ B →
      α * ∑ v ∈ S, marginalReturn f v (B.erase v) ≤ f (A ∪ S) - f A := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | @insert v S' hvS ih =>
      intro hAS hsubB
      rw [Finset.disjoint_insert_right] at hAS
      have hASB : A ∪ S' ⊆ B :=
        (Finset.union_subset Finset.subset_union_left
          ((Finset.subset_insert v S').trans Finset.subset_union_right)).trans hsubB
      have hv_not_AS : v ∉ A ∪ S' := by simp [hAS.1, hvS]
      have hsub_erase : A ∪ S' ⊆ B.erase v := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun hxv ↦ hv_not_AS (hxv ▸ hx), hASB hx⟩
      have hstep : α * marginalReturn f v (B.erase v) ≤ marginalReturn f v (A ∪ S') :=
        hf hsub_erase (Finset.notMem_erase v B)
      have hsplit : f (A ∪ insert v S') - f A =
          marginalReturn f v (A ∪ S') + (f (A ∪ S') - f A) := by
        rw [Finset.union_insert, marginalReturn_def]; ring
      rw [Finset.sum_insert hvS, mul_add, hsplit]
      exact add_le_add hstep (ih hAS.2 hASB)
  have hBA : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset hAB
  have hbound := hgen (B \ A) Finset.disjoint_sdiff (by rw [hBA])
  rw [hBA] at hbound
  exact (le_inv_mul_iff₀ hα).mpr hbound

/-- For `0 < α`, every `α`-weakly DR-submodular function is `(α, α⁻¹)`-weakly submodular. -/
theorem IsWeaklyDRSubmodular.isWeaklySubmodularPair {α : ℝ} {f : Finset E → ℝ} (hα : 0 < α)
    (hf : IsWeaklyDRSubmodular α f) : IsWeaklySubmodularPair α α⁻¹ f :=
  ⟨hf.isLowerWeaklySubmodular, hf.isUpperWeaklySubmodular hα⟩

/-- A submodular function `f : Finset E → ℝ` is `1`-weakly DR-submodular. -/
theorem isWeaklyDRSubmodular_one_of_isSubmodular {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f) :
    IsWeaklyDRSubmodular 1 f := by
  intro A B v hAB hv
  rw [one_mul]
  exact hf.marginalReturn_le_of_subset hAB hv

/-- `1`-weakly DR-submodular is equivalent to `TauCeti.IsSubmodular`. -/
theorem isWeaklyDRSubmodular_one_iff_isSubmodular {f : Finset E → ℝ} :
    IsWeaklyDRSubmodular 1 f ↔ TauCeti.IsSubmodular f := by
  refine ⟨fun h ↦ ?_, fun h ↦ isWeaklyDRSubmodular_one_of_isSubmodular h⟩
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro A B hAB e heB
  simpa using h hAB heB

/-- `1`-lower weakly submodular is equivalent to `TauCeti.IsSubmodular`. -/
theorem isLowerWeaklySubmodular_one_iff_isSubmodular {f : Finset E → ℝ} :
    IsLowerWeaklySubmodular 1 f ↔ TauCeti.IsSubmodular f := by
  refine ⟨fun h ↦ ?_,
    fun h ↦ (isWeaklyDRSubmodular_one_of_isSubmodular h).isLowerWeaklySubmodular⟩
  rw [isSubmodular_iff_marginalReturn_antitone]
  have hpair : ∀ (A : Finset E) (d e : E), d ∉ A → e ∉ insert d A →
      marginalReturn f e (insert d A) ≤ marginalReturn f e A := by
    intro A d e hdA he_ins
    have hed : e ≠ d := fun heq ↦ he_ins (by simp [heq])
    have heA : e ∉ A := fun hm ↦ he_ins (Finset.mem_insert_of_mem hm)
    have hlow := h ((Finset.subset_insert d A).trans (Finset.subset_insert e (insert d A)))
    have hsdiff : insert e (insert d A) \ A = ({d, e} : Finset E) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | hxA, hxnot⟩
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact absurd hxA hxnot
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hdA⟩
        · exact ⟨Or.inl rfl, heA⟩
    rw [hsdiff, Finset.sum_pair hed.symm, one_mul] at hlow
    rw [marginalReturn_def, marginalReturn_def] at hlow ⊢
    linarith
  intro A B hAB e heB
  have hdiff : ∀ D : Finset E, Disjoint A D → e ∉ A ∪ D →
      marginalReturn f e (A ∪ D) ≤ marginalReturn f e A := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _ _; simp
    | @insert d D' hdD ih =>
      intro hAD heAD
      rw [Finset.disjoint_insert_right] at hAD
      have hdAD' : d ∉ A ∪ D' := by simp [hAD.1, hdD]
      have he_ins : e ∉ insert d (A ∪ D') := by simpa [Finset.union_insert] using heAD
      calc
        marginalReturn f e (A ∪ insert d D') = marginalReturn f e (insert d (A ∪ D')) := by
          rw [Finset.union_insert]
        _ ≤ marginalReturn f e (A ∪ D') := hpair (A ∪ D') d e hdAD' he_ins
        _ ≤ marginalReturn f e A := ih hAD.2 (fun hm ↦ he_ins (Finset.mem_insert_of_mem hm))
  have hBA : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset hAB
  rw [← hBA]
  exact hdiff (B \ A) Finset.disjoint_sdiff (by rwa [hBA])

/-- A submodular function `f : Finset E → ℝ` is `(1, 1)`-weakly submodular. -/
theorem isWeaklySubmodularPair_one_one_of_isSubmodular {f : Finset E → ℝ}
    (hf : TauCeti.IsSubmodular f) : IsWeaklySubmodularPair 1 1 f := by
  simpa using (isWeaklyDRSubmodular_one_of_isSubmodular hf).isWeaklySubmodularPair zero_lt_one

end WeakSubmodularDefs

/-! ### Bridge to `submodularityRatio` -/

section SubmodularityRatioBridge

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Any monotone `γ`-lower weakly submodular function with `γ ≤ 1` satisfies
`γ ≤ submodularityRatio f U k` for all `U` and `k`. -/
theorem IsLowerWeaklySubmodular.le_submodularityRatio {γ : ℝ} {f : Finset E → ℝ}
    (hf_mono : Monotone f) (hf : IsLowerWeaklySubmodular γ f) (hγ : γ ≤ 1)
    (U : Finset E) (k : ℕ) : γ ≤ submodularityRatio f U k := by
  refine le_submodularityRatio_of_le_one hγ fun L S _ _ hLS hne0 ↦ ?_
  have hnonneg : 0 ≤ contractSetFn f L S := by
    rw [contractSetFn_def]
    exact sub_nonneg.mpr (hf_mono Finset.subset_union_right)
  have hpos : 0 < contractSetFn f L S := lt_of_le_of_ne hnonneg (Ne.symm hne0)
  exact (le_div_iff₀ hpos).mpr (hf.contractSetFn_le hLS)

/-- Characterization of `Optimization.IsLowerWeaklySubmodular` for monotone set functions via
`submodularityRatio`. -/
theorem isLowerWeaklySubmodular_iff_forall_le_submodularityRatio {γ : ℝ} {f : Finset E → ℝ}
    (hf_mono : Monotone f) (hγ : γ ≤ 1) :
    IsLowerWeaklySubmodular γ f ↔ ∀ (U : Finset E) (k : ℕ), γ ≤ submodularityRatio f U k := by
  refine ⟨fun h U k ↦ h.le_submodularityRatio hf_mono hγ U k, fun h A B hAB ↦ ?_⟩
  have hdisj : Disjoint A (B \ A) := Finset.disjoint_sdiff
  have hmul := hf_mono.submodularityRatio_mul_contractSetFn_le (U := A)
    (S := B \ A) (k := (B \ A).card) subset_rfl le_rfl hdisj
  have hle : γ ≤ submodularityRatio f A (B \ A).card := h A (B \ A).card
  have hcon : contractSetFn f A (B \ A) = f B - f A := by
    rw [contractSetFn_def, Finset.union_comm, Finset.union_sdiff_of_subset hAB]
  have hnonneg : 0 ≤ contractSetFn f A (B \ A) := by
    rw [hcon]
    exact sub_nonneg.mpr (hf_mono hAB)
  calc
    γ * (f B - f A) = γ * contractSetFn f A (B \ A) := by rw [hcon]
    _ ≤ submodularityRatio f A (B \ A).card * contractSetFn f A (B \ A) :=
      mul_le_mul_of_nonneg_right hle hnonneg
    _ ≤ ∑ v ∈ B \ A, marginalReturn f v A := hmul

end SubmodularityRatioBridge

/-! ### Thiéry--Ward parameter `ϕ(γ, β)` -/

section ThieryWardPhi

/-- Auxiliary Thi\'ery--Ward exponent parameter `ϕ(γ, β) := β * (1 - γ) + γ ^ 2`. -/
def weakSubmodularPhi (γ β : ℝ) : ℝ := β * (1 - γ) + γ ^ 2

/-- Definitional formula for `Optimization.weakSubmodularPhi`. -/
lemma weakSubmodularPhi_def (γ β : ℝ) :
    weakSubmodularPhi γ β = β * (1 - γ) + γ ^ 2 := by
  rfl

/-- **Thi\'ery--Ward Lemma B.1**: for any `γ ≤ 1` and `1 ≤ β`,
`β * (1 - γ) + γ ^ 2 ≥ 3 / 4`. -/
theorem thieryWard_phi_ge_three_quarters {γ β : ℝ} (hγ : γ ≤ 1) (hβ : 1 ≤ β) :
    3 / 4 ≤ weakSubmodularPhi γ β := by
  rw [weakSubmodularPhi_def]
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ
  nlinarith [sq_nonneg (γ - 1 / 2)]

/-- Strict positivity `0 < weakSubmodularPhi γ β` whenever `γ ≤ 1` and `1 ≤ β`. -/
theorem weakSubmodularPhi_pos {γ β : ℝ} (hγ : γ ≤ 1) (hβ : 1 ≤ β) :
    0 < weakSubmodularPhi γ β :=
  lt_of_lt_of_le (by norm_num) (thieryWard_phi_ge_three_quarters hγ hβ)

end ThieryWardPhi

/-! ### Nontrivial finite witnesses -/

section WeakSubmodularWitnesses

/-- The quadratic cardinality function `f S = (S.card : ℝ) ^ 2` on `Fin 2` is monotone and
strictly `(1 / 3)`-weakly DR-submodular (`α = 1 / 3 < 1`, failing `1 / 2`-weak DR-submodularity
and submodularity). -/
theorem exists_nontrivial_isWeaklyDRSubmodular_strict :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (_ : Nontrivial E) (f : Finset E → ℝ),
      f ∅ = 0 ∧ Monotone f ∧ ¬ TauCeti.IsSubmodular f ∧
        IsWeaklyDRSubmodular (1 / 3) f ∧ ¬ IsWeaklyDRSubmodular (1 / 2) f := by
  let sqFn : Finset (Fin 2) → ℝ := fun S ↦ (S.card : ℝ) ^ 2
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, sqFn, by simp [sqFn], ?_, ?_,
    ?_, ?_⟩
  · intro A B hAB
    have hle : (A.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAB)
    dsimp [sqFn]
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card]
  · intro hsub
    have h := hsub.apply ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
    have hu : (({0} : Finset (Fin 2)) ⊔ ({1} : Finset (Fin 2))).card = 2 := by decide
    have hi : (({0} : Finset (Fin 2)) ⊓ ({1} : Finset (Fin 2))).card = 0 := by decide
    simp only [sqFn, hu, hi, Finset.card_singleton, Nat.cast_ofNat, Nat.cast_zero,
      Nat.cast_one] at h
    norm_num at h
  · intro A B v hAB hv
    have hcardA_le : A.card ≤ B.card := Finset.card_le_card hAB
    have hB_le : B.card ≤ 1 := by
      have hss : B ⊂ (Finset.univ : Finset (Fin 2)) :=
        ⟨Finset.subset_univ B, fun h ↦ hv (h (Finset.mem_univ v))⟩
      exact Nat.lt_succ_iff.mp ((Finset.card_lt_card hss).trans_eq (by decide))
    have hvA : v ∉ A := fun h ↦ hv (hAB h)
    rw [marginalReturn_def, marginalReturn_def]
    simp only [sqFn, Finset.card_insert_of_notMem hv, Finset.card_insert_of_notMem hvA]
    have hA0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    have hABr : (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hcardA_le
    have hB1 : (B.card : ℝ) ≤ 1 := by exact_mod_cast hB_le
    push_cast
    nlinarith
  · intro hhalf
    have h := hhalf (A := ∅) (B := ({1} : Finset (Fin 2))) (v := 0)
      (Finset.empty_subset _) (by decide)
    have h01 : (insert (0 : Fin 2) ({1} : Finset (Fin 2))).card = 2 := by decide
    simp only [sqFn, marginalReturn_def, h01, Finset.card_singleton, Finset.card_empty] at h
    norm_num at h

/-- On `Fin 2`, `f S = (S.card : ℝ) ^ 2` is `(1 / 2, 3 / 2)`-weakly submodular (sharpening
`(α, α⁻¹) = (1 / 3, 3)` implied by weak DR-submodularity alone), while failing `(1 / 2, 1)`-weak
submodularity. -/
theorem exists_nontrivial_isWeaklySubmodularPair_strict :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (_ : Nontrivial E) (f : Finset E → ℝ),
      Monotone f ∧ IsWeaklySubmodularPair (1 / 2) (3 / 2) f ∧
        ¬ IsUpperWeaklySubmodular 1 f := by
  let sqFn : Finset (Fin 2) → ℝ := fun S ↦ (S.card : ℝ) ^ 2
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, sqFn, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro A B hAB
    have hle : (A.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAB)
    dsimp [sqFn]
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card]
  · intro A B hAB
    have hcard_B : B.card ≤ 2 := le_trans (Finset.card_le_univ B) (by decide)
    have hcard_A : A.card ≤ B.card := Finset.card_le_card hAB
    have hsum : ∑ v ∈ B \ A, marginalReturn sqFn v A =
        ((B.card - A.card : ℕ) : ℝ) * (2 * (A.card : ℝ) + 1) := by
      have hterm : ∀ v ∈ B \ A, marginalReturn sqFn v A = 2 * (A.card : ℝ) + 1 := by
        intro v hv
        have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
        simp only [sqFn, marginalReturn_def, Finset.card_insert_of_notMem hvA]
        push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_sdiff_of_subset hAB,
        nsmul_eq_mul]
    rw [hsum, Nat.cast_sub hcard_A]
    dsimp [sqFn]
    have hB2 : (B.card : ℝ) ≤ 2 := by exact_mod_cast hcard_B
    have hA0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    have hABr : (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hcard_A
    nlinarith
  · intro A B hAB
    have hcard_B : B.card ≤ 2 := le_trans (Finset.card_le_univ B) (by decide)
    have hcard_A : A.card ≤ B.card := Finset.card_le_card hAB
    have hterm : ∀ v ∈ B \ A, marginalReturn sqFn v (B.erase v) = 2 * (B.card : ℝ) - 1 := by
      intro v hv
      have hvB : v ∈ B := (Finset.mem_sdiff.mp hv).1
      have h1 : 1 ≤ B.card := Finset.card_pos.mpr ⟨v, hvB⟩
      have heq : insert v (B.erase v) = B := Finset.insert_erase hvB
      simp only [sqFn, marginalReturn_def, heq, Finset.card_erase_of_mem hvB]
      rw [Nat.cast_sub h1]; push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_sdiff_of_subset hAB, nsmul_eq_mul,
      Nat.cast_sub hcard_A]
    dsimp [sqFn]
    have hB2 : (B.card : ℝ) ≤ 2 := by exact_mod_cast hcard_B
    have hA0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    have hABr : (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hcard_A
    nlinarith
  · intro h1
    have h := h1 (A := ∅) (B := (Finset.univ : Finset (Fin 2))) (Finset.empty_subset _)
    have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    have hs0 : insert (0 : Fin 2) ({1} : Finset (Fin 2)) = Finset.univ := by decide
    have hs1 : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = Finset.univ := by decide
    simp only [Finset.sdiff_empty, Fin.sum_univ_two, marginalReturn_def, he0, he1, hs0, hs1,
      sqFn, Finset.card_univ, Fintype.card_fin, Finset.card_singleton, Finset.card_empty] at h
    norm_num at h

end WeakSubmodularWitnesses

end Optimization
