module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Antichain

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite Set-Family Recovery: Subset Möbius Inversion, Antichain Minimization, and Union Closure

This module formalizes three elementary recovery principles for finite set families over `Finset α`:

1. **Subset Möbius inversion and uniqueness**: given a family `𝒟 : Finset (Finset α)` and
   functions `a f : Finset α → G` into an additive commutative group (or cancellative additive
   commutative monoid) satisfying `f D = ∑ U ∈ 𝒟.filter (· ⊆ D), a U` on `𝒟`, each `a D` is
   uniquely recovered recursively by `a D = f D - ∑ U ∈ 𝒟.filter (· ⊂ D), a U`, together with
   specializations over `D.powerset` and `D.ssubsets`.
2. **Antichain recovery via minimal accepted sets**: an antichain `𝒜 ⊆ 𝒯` generating an upper
   acceptance predicate `acc` on `𝒯` (`∀ D ∈ 𝒯, acc D ↔ ∃ B ∈ 𝒜, B ⊆ D`) equals the exact
   subfamily of inclusion-minimal accepted members of `𝒯`, with `[Fintype α]` specialization.
3. **Union-closed family recovery**: for a family `ℱ` closed under binary unions, every nonempty
   `D` belongs to `ℱ` if and only if `D` equals the union `Finset.unionBelow ℱ D` of all members
   of `ℱ` contained in `D` (and when every member of `ℱ` is nonempty, `D ∈ ℱ` holds iff
   `D.Nonempty ∧ Finset.unionBelow ℱ D = D`).

## Main declarations

* `Finset.mobius_subset_recovery`, `Finset.eq_of_sum_subset_eq`,
  `Finset.mobius_subset_recovery_powerset`, `Finset.eq_of_sum_powerset_eq`:
  subset Möbius inversion and uniqueness over arbitrary finite families and powersets.
* `Finset.mem_antichain_iff_minimal_accepted`, `Finset.antichain_eq_minimal_accepted`,
  `Finset.antichain_eq_minimal_accepted_univ`: recovery of an antichain of minimal generators from
  an upward-closed acceptance predicate.
* `Finset.unionBelow`, `Finset.unionBelow_def`, `Finset.mem_unionBelow`,
  `Finset.unionBelow_subset`, `Finset.subset_unionBelow_of_mem`,
  `Finset.unionBelow_eq_self_of_mem`, `Finset.mem_unionClosed_iff_biUnion_subset`,
  `Finset.mem_unionClosed_iff_nonempty_and_unionBelow_eq`:
  union of contained members and membership characterization of union-closed families.
* `Finset.mobius_subset_recovery_witness_fin_three`, `Finset.antichain_minimal_witness_fin_three`,
  `Finset.antichain_non_antichain_counterexample_fin_three`,
  `Finset.unionClosed_recovery_witness_fin_three`,
  `Finset.unionClosed_non_closed_counterexample_fin_three`: concrete positive and negative
  witnesses on `Fin 3`.
-/

public section

namespace Finset

section SubsetMobius

private theorem filter_subset_eq_insert_ssubset {α : Type*} [DecidableEq α]
    (𝒟 : Finset (Finset α)) {D : Finset α} (hD : D ∈ 𝒟) :
    𝒟.filter (· ⊆ D) = insert D (𝒟.filter (· ⊂ D)) := by
  ext U
  simp only [mem_filter, mem_insert, ssubset_iff_subset_ne]
  constructor
  · rintro ⟨hU, hUD⟩
    rcases eq_or_ne U D with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr ⟨hU, hUD, hne⟩
  · rintro (rfl | ⟨hU, hUD, _⟩)
    · exact ⟨hD, Subset.rfl⟩
    · exact ⟨hU, hUD⟩

private theorem sum_filter_subset_eq_add_ssubset {α G : Type*} [DecidableEq α] [AddCommMonoid G]
    (𝒟 : Finset (Finset α)) (a : Finset α → G) {D : Finset α} (hD : D ∈ 𝒟) :
    ∑ U ∈ 𝒟.filter (· ⊆ D), a U = a D + ∑ U ∈ 𝒟.filter (· ⊂ D), a U := by
  rw [filter_subset_eq_insert_ssubset 𝒟 hD, sum_insert]
  simp

/-- Subset Möbius inversion on an arbitrary finite family of finite sets: if `f D` equals the sum
of `a U` over all `U ∈ 𝒟` with `U ⊆ D`, then `a D` equals `f D` minus the sum of `a U` over all
strict subsets `U ∈ 𝒟` of `D`. -/
theorem mobius_subset_recovery {α G : Type*} [DecidableEq α] [AddCommGroup G]
    (𝒟 : Finset (Finset α)) (a f : Finset α → G)
    (hf : ∀ D ∈ 𝒟, f D = ∑ U ∈ 𝒟.filter (· ⊆ D), a U) :
    ∀ D ∈ 𝒟, a D = f D - ∑ U ∈ 𝒟.filter (· ⊂ D), a U := by
  intro D hD
  have hsum := hf D hD
  rw [sum_filter_subset_eq_add_ssubset 𝒟 a hD] at hsum
  exact eq_sub_of_add_eq hsum.symm

/-- Uniqueness for subset sums on an arbitrary finite family of finite sets: if two functions
`a₁ a₂ : Finset α → G` into a cancellative additive commutative monoid have equal subset sums
over `𝒟.filter (· ⊆ D)` for every `D ∈ 𝒟`, then they agree on every `D ∈ 𝒟`. -/
theorem eq_of_sum_subset_eq {α G : Type*} [DecidableEq α] [AddCommMonoid G] [IsCancelAdd G]
    (𝒟 : Finset (Finset α)) (a₁ a₂ : Finset α → G)
    (h : ∀ D ∈ 𝒟, ∑ U ∈ 𝒟.filter (· ⊆ D), a₁ U = ∑ U ∈ 𝒟.filter (· ⊆ D), a₂ U) :
    ∀ D ∈ 𝒟, a₁ D = a₂ D := by
  intro D hD
  induction D using Finset.strongInduction with
  | H D ih =>
    have hD_eq := h D hD
    rw [sum_filter_subset_eq_add_ssubset 𝒟 a₁ hD,
      sum_filter_subset_eq_add_ssubset 𝒟 a₂ hD] at hD_eq
    have hsub : ∑ U ∈ 𝒟.filter (· ⊂ D), a₁ U = ∑ U ∈ 𝒟.filter (· ⊂ D), a₂ U := by
      refine sum_congr rfl fun U hU ↦ ?_
      simp only [mem_filter] at hU
      exact ih U hU.2 hU.1
    rw [hsub] at hD_eq
    exact add_right_cancel hD_eq

private theorem powerset_filter_ssubset {α : Type*} [DecidableEq α] (D : Finset α) :
    D.powerset.filter (· ⊂ D) = D.ssubsets := by
  ext U
  rw [mem_filter, mem_powerset, mem_ssubsets]
  exact ⟨fun h ↦ h.2, fun hUD ↦ ⟨hUD.subset, hUD⟩⟩

/-- Subset Möbius inversion specialized to powersets `D.powerset` and strict subsets
`D.ssubsets`. -/
theorem mobius_subset_recovery_powerset {α G : Type*} [DecidableEq α] [AddCommGroup G]
    (a f : Finset α → G) (hf : ∀ D : Finset α, f D = ∑ U ∈ D.powerset, a U) :
    ∀ D : Finset α, a D = f D - ∑ U ∈ D.ssubsets, a U := by
  intro D
  have hrec := mobius_subset_recovery D.powerset a f (fun U hU ↦ by
    rw [mem_powerset] at hU
    have hfilt : D.powerset.filter (· ⊆ U) = U.powerset := by
      ext V
      simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
      exact fun hVU ↦ hVU.trans hU
    rw [hfilt, hf U])
  have hD := hrec D (mem_powerset.mpr Subset.rfl)
  rwa [powerset_filter_ssubset] at hD

/-- Uniqueness for powerset sums over `Finset α`. -/
theorem eq_of_sum_powerset_eq {α G : Type*} [AddCommMonoid G] [IsCancelAdd G]
    (a₁ a₂ : Finset α → G)
    (h : ∀ D : Finset α, ∑ U ∈ D.powerset, a₁ U = ∑ U ∈ D.powerset, a₂ U) :
    a₁ = a₂ := by
  classical
  funext D
  have heq := eq_of_sum_subset_eq D.powerset a₁ a₂ (fun U hU ↦ by
    rw [mem_powerset] at hU
    have h1 := h U
    have hfilt : D.powerset.filter (· ⊆ U) = U.powerset := by
      ext V
      rw [mem_filter, mem_powerset, mem_powerset]
      exact ⟨fun hV ↦ hV.2, fun hVU ↦ ⟨hVU.trans hU, hVU⟩⟩
    rwa [hfilt])
  exact heq D (mem_powerset.mpr Subset.rfl)

end SubsetMobius

section AntichainMinimization

/-- Elementwise characterization of antichain recovery: if `𝒜 ⊆ 𝒯` is an antichain generating an
acceptance predicate `acc` on `𝒯` upward, then `D ∈ 𝒜` if and only if `D ∈ 𝒯` is an
inclusion-minimal accepted element of `𝒯`. -/
theorem mem_antichain_iff_minimal_accepted {α : Type*}
    {𝒜 𝒯 : Finset (Finset α)} (hsub : 𝒜 ⊆ 𝒯)
    (hant : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α)))
    {acc : Finset α → Prop} (hacc : ∀ D ∈ 𝒯, acc D ↔ ∃ B ∈ 𝒜, B ⊆ D) {D : Finset α} :
    D ∈ 𝒜 ↔ D ∈ 𝒯 ∧ acc D ∧ ∀ D' ∈ 𝒯, acc D' → D' ⊆ D → D' = D := by
  constructor
  · intro hD
    have hDT : D ∈ 𝒯 := hsub hD
    refine ⟨hDT, (hacc D hDT).mpr ⟨D, hD, Subset.rfl⟩, ?_⟩
    intro D' hD'T hacc' hD'D
    obtain ⟨B, hBA, hBD'⟩ := (hacc D' hD'T).mp hacc'
    have hBD : B ⊆ D := hBD'.trans hD'D
    have hBeq : B = D := hant.eq hBA hD hBD
    exact Subset.antisymm hD'D (hBeq ▸ hBD')
  · rintro ⟨hDT, haccD, hmin⟩
    obtain ⟨B, hBA, hBD⟩ := (hacc D hDT).mp haccD
    have hBT : B ∈ 𝒯 := hsub hBA
    have haccB : acc B := (hacc B hBT).mpr ⟨B, hBA, Subset.rfl⟩
    have hBeq : B = D := hmin B hBT haccB hBD
    exact hBeq ▸ hBA

/-- Antichain recovery by inclusion-minimal accepted sets: if `𝒜 ⊆ 𝒯` is an antichain and `acc`
characterizes supersets of elements of `𝒜` within `𝒯`, then `𝒜` equals the filter of
inclusion-minimal accepted elements of `𝒯`. -/
theorem antichain_eq_minimal_accepted {α : Type*} [DecidableEq α]
    {𝒜 𝒯 : Finset (Finset α)} (hsub : 𝒜 ⊆ 𝒯)
    (hant : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α)))
    {acc : Finset α → Prop} [DecidablePred acc]
    (hacc : ∀ D ∈ 𝒯, acc D ↔ ∃ B ∈ 𝒜, B ⊆ D) :
    𝒜 = 𝒯.filter (fun D ↦ acc D ∧ ∀ D' ∈ 𝒯, acc D' → D' ⊆ D → D' = D) := by
  ext D
  simp only [mem_filter]
  exact mem_antichain_iff_minimal_accepted hsub hant hacc

/-- Antichain recovery specialized to `𝒯 = Finset.univ` over a finite ground type `α`. -/
theorem antichain_eq_minimal_accepted_univ {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 : Finset (Finset α)} (hant : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α)))
    {acc : Finset α → Prop} [DecidablePred acc]
    (hacc : ∀ D : Finset α, acc D ↔ ∃ B ∈ 𝒜, B ⊆ D) :
    𝒜 = Finset.univ.filter (fun D ↦ acc D ∧ ∀ D' : Finset α, acc D' → D' ⊆ D → D' = D) := by
  simpa using antichain_eq_minimal_accepted (subset_univ 𝒜) hant (fun D _ ↦ hacc D)

end AntichainMinimization

section UnionClosedRecovery

variable {α : Type*} [DecidableEq α]

/-- The union of all members of a finite set family `ℱ` that are subsets of `D`. -/
@[expose] def unionBelow (ℱ : Finset (Finset α)) (D : Finset α) : Finset α :=
  (ℱ.filter (· ⊆ D)).biUnion id

/-- Definitional equation for `Finset.unionBelow`. -/
theorem unionBelow_def (ℱ : Finset (Finset α)) (D : Finset α) :
    unionBelow ℱ D = (ℱ.filter (· ⊆ D)).biUnion id := rfl

@[simp, grind =]
theorem mem_unionBelow {ℱ : Finset (Finset α)} {D : Finset α} {x : α} :
    x ∈ unionBelow ℱ D ↔ ∃ U ∈ ℱ, U ⊆ D ∧ x ∈ U := by
  simp only [unionBelow_def, mem_biUnion, mem_filter, id_eq, and_assoc]

@[simp]
theorem unionBelow_empty (D : Finset α) : unionBelow (∅ : Finset (Finset α)) D = ∅ := by
  ext x
  simp

@[simp]
theorem unionBelow_empty_right (ℱ : Finset (Finset α)) : unionBelow ℱ ∅ = ∅ := by
  ext x
  simp

/-- Every element of `Finset.unionBelow ℱ D` belongs to `D`. -/
theorem unionBelow_subset (ℱ : Finset (Finset α)) (D : Finset α) : unionBelow ℱ D ⊆ D := by
  intro x hx
  obtain ⟨U, _, hUD, hxU⟩ := mem_unionBelow.mp hx
  exact hUD hxU

/-- Any member `U ∈ ℱ` contained in `D` is a subset of `Finset.unionBelow ℱ D`. -/
theorem subset_unionBelow_of_mem {ℱ : Finset (Finset α)} {U D : Finset α}
    (hU : U ∈ ℱ) (hUD : U ⊆ D) : U ⊆ unionBelow ℱ D :=
  fun _ hx ↦ mem_unionBelow.mpr ⟨U, hU, hUD, hx⟩

/-- If `D ∈ ℱ`, then `Finset.unionBelow ℱ D = D`. -/
theorem unionBelow_eq_self_of_mem {ℱ : Finset (Finset α)} {D : Finset α} (hD : D ∈ ℱ) :
    unionBelow ℱ D = D :=
  Subset.antisymm (unionBelow_subset ℱ D) (subset_unionBelow_of_mem hD Subset.rfl)

private theorem biUnion_id_mem_of_unionClosed {ℱ 𝒮 : Finset (Finset α)}
    (huc : ∀ U ∈ ℱ, ∀ V ∈ ℱ, U ∪ V ∈ ℱ) (hne : 𝒮.Nonempty) (hsub : 𝒮 ⊆ ℱ) :
    𝒮.biUnion id ∈ ℱ := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton U =>
    simpa using hsub (mem_singleton_self U)
  | cons U 𝒮' hU hne' ih =>
    have hUℱ : U ∈ ℱ := hsub (mem_cons_self U 𝒮')
    have hsub' : 𝒮' ⊆ ℱ := fun V hV ↦ hsub (mem_cons_of_mem hV)
    rw [cons_eq_insert, biUnion_insert]
    exact huc U hUℱ (𝒮'.biUnion id) (ih hsub')

/-- Union-closed family recovery: if `ℱ` is closed under binary unions, then a nonempty finite
set `D` belongs to `ℱ` if and only if `Finset.unionBelow ℱ D = D`. -/
theorem mem_unionClosed_iff_biUnion_subset {ℱ : Finset (Finset α)}
    (huc : ∀ U ∈ ℱ, ∀ V ∈ ℱ, U ∪ V ∈ ℱ) {D : Finset α} (hD : D.Nonempty) :
    D ∈ ℱ ↔ unionBelow ℱ D = D := by
  constructor
  · exact unionBelow_eq_self_of_mem
  · intro heq
    have hne_sub : (ℱ.filter (· ⊆ D)).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hbot : unionBelow ℱ D = ∅ := by
        rw [unionBelow_def, hempty, biUnion_empty]
      rw [hbot] at heq
      exact hD.ne_empty heq.symm
    have hmem : unionBelow ℱ D ∈ ℱ := by
      rw [unionBelow_def]
      exact biUnion_id_mem_of_unionClosed huc hne_sub (filter_subset _ _)
    exact heq ▸ hmem

/-- Union-closed family recovery when every member of `ℱ` is nonempty: for every `D : Finset α`,
`D ∈ ℱ` if and only if `D` is nonempty and equals `Finset.unionBelow ℱ D`. -/
theorem mem_unionClosed_iff_nonempty_and_unionBelow_eq {ℱ : Finset (Finset α)}
    (hne_mem : ∀ U ∈ ℱ, U.Nonempty) (huc : ∀ U ∈ ℱ, ∀ V ∈ ℱ, U ∪ V ∈ ℱ) (D : Finset α) :
    D ∈ ℱ ↔ D.Nonempty ∧ unionBelow ℱ D = D := by
  refine ⟨fun hD ↦ ⟨hne_mem D hD, unionBelow_eq_self_of_mem hD⟩, fun ⟨hD, heq⟩ ↦ ?_⟩
  exact (mem_unionClosed_iff_biUnion_subset huc hD).mpr heq

end UnionClosedRecovery

section Witnesses

/-- Non-vacuity witness on `Fin 3` (`ℤ`) for subset Möbius inversion and sum uniqueness. -/
theorem mobius_subset_recovery_witness_fin_three :
    let 𝒟 : Finset (Finset (Fin 3)) := {{0}, {1}, {0, 1}, {0, 1, 2}}
    let a : Finset (Fin 3) → ℤ := fun U ↦ if U = {0} then (2 : ℤ) else if U = {1} then -3
      else if U = {0, 1} then 5 else if U = {0, 1, 2} then 7 else 0
    let f : Finset (Fin 3) → ℤ := fun D ↦ ∑ U ∈ 𝒟.filter (· ⊆ D), a U
    (∀ D ∈ 𝒟, a D = f D - ∑ U ∈ 𝒟.filter (· ⊂ D), a U) ∧
      f {0, 1} = 4 ∧ f {0, 1, 2} = 11 := by
  intro 𝒟 a f
  refine ⟨?_, ?_, ?_⟩
  · intro D hD
    exact mobius_subset_recovery 𝒟 a f (fun _ _ ↦ rfl) D hD
  · decide
  · decide

/-- Positive non-vacuity witness on `Fin 3` for antichain minimization. -/
theorem antichain_minimal_witness_fin_three :
    let 𝒜 : Finset (Finset (Fin 3)) := {{0, 1}, {2}}
    let 𝒯 : Finset (Finset (Fin 3)) := Finset.univ
    let acc : Finset (Fin 3) → Prop := fun D ↦ (0 ∈ D ∧ 1 ∈ D) ∨ 2 ∈ D
    𝒜 = 𝒯.filter (fun D ↦ acc D ∧ ∀ D' ∈ 𝒯, acc D' → D' ⊆ D → D' = D) := by
  intro 𝒜 𝒯 acc
  refine antichain_eq_minimal_accepted (acc := acc) (subset_univ 𝒜) ?_ ?_
  · intro A hA B hB hne hsub
    simp only [𝒜, mem_coe, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> revert hne hsub <;> decide
  · intro D _
    revert D
    decide

/-- Negative sharpness witness on `Fin 3`: without the antichain hypothesis, `𝒜` need not equal
the subfamily of minimal accepted sets. -/
theorem antichain_non_antichain_counterexample_fin_three :
    let 𝒜 : Finset (Finset (Fin 3)) := {{0}, {0, 1}}
    let 𝒯 : Finset (Finset (Fin 3)) := Finset.univ
    let acc : Finset (Fin 3) → Prop := fun D ↦ ∃ B ∈ 𝒜, B ⊆ D
    ¬ IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin 3))) ∧
      𝒜 ≠ 𝒯.filter (fun D ↦ acc D ∧ ∀ D' ∈ 𝒯, acc D' → D' ⊆ D → D' = D) := by
  constructor
  · intro h
    have hsub : ({0} : Finset (Fin 3)) ⊆ {0, 1} := by decide
    have hne : ({0} : Finset (Fin 3)) ≠ {0, 1} := by decide
    exact hne (h.eq (by simp) (by simp) hsub)
  · decide

/-- Positive non-vacuity witness on `Fin 3` for union-closed family recovery. -/
theorem unionClosed_recovery_witness_fin_three :
    let ℱ : Finset (Finset (Fin 3)) := {{0}, {1}, {0, 1}}
    (∀ U ∈ ℱ, U.Nonempty) ∧ (∀ U ∈ ℱ, ∀ V ∈ ℱ, U ∪ V ∈ ℱ) ∧
      ({0, 1} ∈ ℱ ∧ unionBelow ℱ {0, 1} = {0, 1}) ∧
      ({0, 2} ∉ ℱ ∧ unionBelow ℱ {0, 2} ≠ {0, 2}) := by
  refine ⟨by decide, by decide, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩
  · ext x; simp only [mem_unionBelow, mem_insert, mem_singleton]; revert x; decide
  · intro h
    have hx : (2 : Fin 3) ∈ unionBelow ({{0}, {1}, {0, 1}} : Finset (Finset (Fin 3))) {0, 2} := by
      rw [h]; decide
    revert hx; simp

/-- Negative sharpness witness on `Fin 3`: dropping union closure allows `unionBelow ℱ D = D`
for a nonempty set `D ∉ ℱ`. -/
theorem unionClosed_non_closed_counterexample_fin_three :
    let ℱ : Finset (Finset (Fin 3)) := {{0}, {1}}
    ({0, 1} : Finset (Fin 3)).Nonempty ∧ {0, 1} ∉ ℱ ∧ unionBelow ℱ {0, 1} = {0, 1} := by
  refine ⟨by decide, by decide, ?_⟩
  ext x; simp

end Witnesses

end Finset
