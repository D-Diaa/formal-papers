/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.CellularAutomaton.Basic
public import PaperLib.Dynamics.PeriodicPts.FurstenbergReturn

import PaperLib.Dynamics.CellularAutomaton.Additive

/-!
# Spatially Periodic One-Dimensional Cellular Automata

This module defines finite-ring cyclic one-dimensional cellular automata `cyclicCA` on `ZMod N → A`,
the periodic extension map `periodicExtend : (ZMod N → A) → (ℤ → A)`, and their dynamical
semiconjugacy with `Dynamics.twoSidedCA`.

## Main definitions

- `PaperLib.Dynamics.CellularAutomata.periodicExtend`: periodic extension of a configuration
  `c : ZMod N → A` to `ℤ → A` (with evaluation lemma `periodicExtend_apply`).
- `PaperLib.Dynamics.CellularAutomata.cyclicWindow`: centered radius-`m` cyclic window on
  `ZMod N → A` (with evaluation lemma `cyclicWindow_apply`).
- `PaperLib.Dynamics.CellularAutomata.cyclicCA`: cyclic radius-`m` cellular automaton on
  `ZMod N → A` (with evaluation lemma `cyclicCA_apply`).

## Main results

- **Periodic extension and continuity**: `periodicExtend_injective`, `periodicExtend_eq_iff`,
  `periodicExtend_add_period`, `periodicExtend_const`, `continuous_periodicExtend`,
  `continuous_cyclicWindow`, and `continuous_cyclicCA_of_continuous`.
- **Semiconjugacy, return times, and recurrence**: `semiconj_periodicExtend_cyclicCA`,
  `twoSidedCA_iterate_periodicExtend`, `returnTimes_twoSidedCA_periodicExtend`,
  `twoSidedCA_periodicExtend_returnTimes_mem_syndetic`, `periodicExtend_mem_periodicPts_iff`, and
  `isTopologicallyRecurrent_cyclicCA_iff`.

## References

- G. A. Hedlund, *Endomorphisms and automorphisms of the shift dynamical system*, Mathematical
  Systems Theory 3 (1969), 320–375.
- T. Ceccherini-Silberstein and M. Coornaert, *Cellular Automata and Groups*, Springer Monographs
  in Mathematics, Springer, Berlin, 2010, Chapter 1.
- P. Kůrka, *Languages, equicontinuity and attractors in cellular automata*, Ergodic Theory and
  Dynamical Systems 17 (1997), 417–433.

## Tags

cellular automata, periodic configuration, semiconjugacy, topological recurrence
-/

public section

open Filter Set Function
open scoped Topology

namespace PaperLib.Dynamics.CellularAutomata

open _root_.Dynamics PaperLib.Dynamics

section CyclicCellularAutomata

/-- Periodic extension of a finite-ring configuration $c : \mathrm{ZMod}\,N \to A$ to a bi-infinite
configuration $\mathbb{Z} \to A$ via $i \mapsto c(i \bmod N)$. -/
@[expose] def periodicExtend {N : ℕ} {A : Type*} (c : ZMod N → A) (i : ℤ) : A :=
  c (i : ZMod N)

/-- Pointwise evaluation of `periodicExtend`. -/
@[grind =]
lemma periodicExtend_apply {N : ℕ} {A : Type*} (c : ZMod N → A) (i : ℤ) :
    periodicExtend c i = c (i : ZMod N) := rfl

/-- `periodicExtend` is injective on `ZMod N → A`. -/
theorem periodicExtend_injective (N : ℕ) (A : Type*) :
    Function.Injective (periodicExtend (N := N) (A := A)) := by
  intro c₁ c₂ h
  funext j
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective j
  exact congrFun h i

/-- Two finite-ring configurations have equal periodic extensions iff they are equal. -/
@[simp]
theorem periodicExtend_eq_iff {N : ℕ} {A : Type*} {c₁ c₂ : ZMod N → A} :
    periodicExtend c₁ = periodicExtend c₂ ↔ c₁ = c₂ :=
  (periodicExtend_injective N A).eq_iff

/-- Periodic extension is invariant under integer shifts by the spatial period `N`. -/
theorem periodicExtend_add_period {N : ℕ} {A : Type*} (c : ZMod N → A) (i : ℤ) :
    periodicExtend c (i + (N : ℤ)) = periodicExtend c i := by
  simp [periodicExtend_apply]

/-- Periodic extension of a constant configuration is constant. -/
theorem periodicExtend_const {N : ℕ} {A : Type*} (a : A) :
    periodicExtend (N := N) (fun _ ↦ a) = fun _ ↦ a := rfl

/-- Periodic extension is continuous for the product topologies on `ZMod N → A` and `ℤ → A`. -/
@[fun_prop]
theorem continuous_periodicExtend (N : ℕ) (A : Type*) [TopologicalSpace A] :
    Continuous (periodicExtend (N := N) (A := A)) :=
  continuous_pi fun i ↦ continuous_apply (i : ZMod N)

/-- Cyclic radius-$m$ window on `ZMod N → A`. -/
@[expose] def cyclicWindow {N : ℕ} {A : Type*} (m : ℕ) (c : ZMod N → A) (i : ZMod N)
    (k : Fin (2 * m + 1)) : A :=
  c (i - (m : ZMod N) + (k.1 : ZMod N))

/-- Pointwise evaluation of `cyclicWindow`. -/
@[grind =]
lemma cyclicWindow_apply {N : ℕ} {A : Type*} (m : ℕ) (c : ZMod N → A) (i : ZMod N)
    (k : Fin (2 * m + 1)) :
    cyclicWindow m c i k = c (i - (m : ZMod N) + (k.1 : ZMod N)) := rfl

/-- Cyclic window extraction at a fixed site `i : ZMod N` is continuous for the product topology. -/
@[fun_prop]
theorem continuous_cyclicWindow {N : ℕ} {A : Type*} [TopologicalSpace A] (m : ℕ) (i : ZMod N) :
    Continuous (fun c : ZMod N → A ↦ cyclicWindow m c i) :=
  continuous_pi fun k ↦ continuous_apply (i - (m : ZMod N) + (k.1 : ZMod N))

/-- Cyclic radius-$m$ cellular automaton induced by a local rule $\tau$ on `ZMod N → A`. -/
@[expose] def cyclicCA {N : ℕ} {A B : Type*} (m : ℕ) (τ : (Fin (2 * m + 1) → A) → B)
    (c : ZMod N → A) (i : ZMod N) : B :=
  τ (cyclicWindow m c i)

/-- Pointwise evaluation of `cyclicCA`. -/
@[grind =]
lemma cyclicCA_apply {N : ℕ} {A B : Type*} (m : ℕ) (τ : (Fin (2 * m + 1) → A) → B)
    (c : ZMod N → A) (i : ZMod N) :
    cyclicCA m τ c i = τ (cyclicWindow m c i) := rfl

/-- A cyclic cellular automaton with continuous local rule `τ` is continuous for the product
topologies on `ZMod N → A` and `ZMod N → B`. -/
@[fun_prop]
theorem continuous_cyclicCA_of_continuous {N : ℕ} {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {m : ℕ} {τ : (Fin (2 * m + 1) → A) → B} (hτ : Continuous τ) :
    Continuous (cyclicCA (N := N) m τ) :=
  continuous_pi fun i ↦ hτ.comp (continuous_cyclicWindow m i)

/-- `periodicExtend` semiconjugates `cyclicCA m τ` on finite rings to `Dynamics.twoSidedCA m τ` on
$\mathbb{Z} \to A$. -/
theorem semiconj_periodicExtend_cyclicCA {N : ℕ} (m : ℕ) {A : Type*}
    (τ : (Fin (2 * m + 1) → A) → A) :
    Function.Semiconj (periodicExtend (N := N)) (cyclicCA m τ) (twoSidedCA m τ) := by
  intro c
  funext i
  simp only [periodicExtend_apply, twoSidedCA_apply, cyclicCA_apply]
  congr 1
  funext k
  simp only [twoSidedWindow_apply, cyclicWindow_apply, periodicExtend_apply]
  push_cast
  rfl

/-- Iterates of `twoSidedCA` on `periodicExtend c` agree with `periodicExtend` of iterates of
`cyclicCA`. -/
@[simp]
theorem twoSidedCA_iterate_periodicExtend {N : ℕ} (m : ℕ) {A : Type*}
    (τ : (Fin (2 * m + 1) → A) → A) (n : ℕ) (c : ZMod N → A) :
    (twoSidedCA m τ)^[n] (periodicExtend c) = periodicExtend ((cyclicCA m τ)^[n] c) :=
  ((semiconj_periodicExtend_cyclicCA m τ).iterate_right n c).symm

/-- Return times of `periodicExtend c` into `periodicExtend '' U` under `twoSidedCA` coincide
with return times of `c` into `U` under `cyclicCA`. -/
theorem returnTimes_twoSidedCA_periodicExtend {N : ℕ} (m : ℕ) {A : Type*}
    (τ : (Fin (2 * m + 1) → A) → A) (c : ZMod N → A) (U : Set (ZMod N → A)) :
    returnTimes (twoSidedCA m τ) (periodicExtend c) (periodicExtend '' U) =
      returnTimes (cyclicCA m τ) c U := by
  ext n
  simp only [mem_returnTimes_iff, twoSidedCA_iterate_periodicExtend]
  exact (periodicExtend_injective N A).mem_set_image

/-- Every finite-ring configuration $c : \mathrm{ZMod}\,N \to A$ ($N \ne 0$, $A$ finite)
becomes periodic under `twoSidedCA m τ` after `cycleEntryTime (cyclicCA m τ) c` steps, with
syndetic return-time sets into any target `periodicExtend '' U` meeting its cycle component. -/
theorem twoSidedCA_periodicExtend_returnTimes_mem_syndetic {N : ℕ} [NeZero N] {A : Type*} [Finite A]
    (m : ℕ) (τ : (Fin (2 * m + 1) → A) → A) {c : ZMod N → A} {U : Set (ZMod N → A)}
    (hcycle : ∃ k : ℕ, ((cyclicCA m τ)^[k]) (cycleEntry (cyclicCA m τ) c) ∈ U) :
    returnTimes (twoSidedCA m τ) (periodicExtend c) (periodicExtend '' U) ∈
      furstenbergSyndetic := by
  rw [returnTimes_twoSidedCA_periodicExtend]
  exact finiteFuncGraph_returnSet_mem_furstenberg (cyclicCA m τ) Set.Subset.rfl hcycle

/-- Periodic-point characterization for spatially periodic configurations under `twoSidedCA`:
`periodicExtend c` is time-periodic iff `c` is periodic under `cyclicCA`. -/
theorem periodicExtend_mem_periodicPts_iff {N : ℕ} (m : ℕ) {A : Type*}
    (τ : (Fin (2 * m + 1) → A) → A) (c : ZMod N → A) :
    periodicExtend c ∈ Function.periodicPts (twoSidedCA m τ) ↔
      c ∈ Function.periodicPts (cyclicCA m τ) := by
  refine ⟨fun ⟨n, hn, hper⟩ ↦ ⟨n, hn, ?_⟩, fun h ↦ ?_⟩
  · have hEq : periodicExtend ((cyclicCA m τ)^[n] c) = periodicExtend c := by
      rw [← twoSidedCA_iterate_periodicExtend]
      exact hper
    exact periodicExtend_injective N A hEq
  · obtain ⟨n, hn, hper⟩ := h
    exact ⟨n, hn, hper.map (semiconj_periodicExtend_cyclicCA m τ)⟩

/-- Under discrete topology on `ZMod N → A`, a finite-ring cellular automaton `cyclicCA m τ` is
topologically recurrent if and only if it is bijective. -/
theorem isTopologicallyRecurrent_cyclicCA_iff (N : ℕ) [NeZero N] {A : Type*} [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] (m : ℕ) (τ : (Fin (2 * m + 1) → A) → A) :
    IsTopologicallyRecurrent (cyclicCA (N := N) m τ) ↔
      Function.Bijective (cyclicCA (N := N) m τ) := by
  rw [isTopologicallyRecurrent_iff_one_infinite continuous_of_discreteTopology]
  exact isTopologicallyLARecurrent_discrete_finite_iff (cyclicCA m τ) le_rfl
    furstenbergSyndetic_subset_furstenbergInfinite Set.Subset.rfl

end CyclicCellularAutomata

section AdditiveExample

-- Concrete check on `ZMod 3 → ZMod 2`: additive rule `w 1 + w 2` exhibits syndetic return
-- along `periodicExtend` despite non-bijectivity of `cyclicCA 1`.
example :
    let τ : (Fin (2 * 1 + 1) → ZMod 2) → ZMod 2 := fun w ↦ w 1 + w 2
    let c₀ : ZMod 3 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
    let c₁ : ZMod 3 → ZMod 2 := fun i ↦ if i = 1 then 0 else 1
    (∀ (x : ℤ → ZMod 2) (i : ℤ), twoSidedCA 1 τ x i = x i + x (i + 1)) ∧
      (cyclicCA 1 τ c₀ = c₁) ∧
      ((cyclicCA 1 τ)^[3] c₁ = c₁) ∧
      returnTimes (twoSidedCA 1 τ) (periodicExtend c₀) {periodicExtend c₁} ∈
        furstenbergSyndetic ∧
      ¬ Function.Bijective (cyclicCA (N := 3) 1 τ) := by
  intro τ c₀ c₁
  have hadd : ∀ (x : ℤ → ZMod 2) (i : ℤ), twoSidedCA 1 τ x i = x i + x (i + 1) := fun x i ↦ by
    have hca : twoSidedCA 1 τ x = addCA 2 x := by
      funext j
      rw [twoSidedCA_apply, addCA_def, memorylessTwoSidedCA_apply, addLocalRule_apply]
      dsimp only [τ]
      rw [twoSidedWindow_apply, twoSidedWindow_apply]
      have h1 : j - (1 : ℕ) + ((1 : Fin 3).1 : ℤ) = j := by change j - 1 + 1 = j; omega
      have h2 : j - (1 : ℕ) + ((2 : Fin 3).1 : ℤ) = j + 1 := by change j - 1 + 2 = j + 1; omega
      rw [h1, h2]
    rw [hca, addCA_apply]
  have hc1 : cyclicCA 1 τ c₀ = c₁ := by funext i; fin_cases i <;> decide
  have hstep1 : cyclicCA 1 τ c₁ = fun i : ZMod 3 ↦ if i = 2 then 0 else 1 := by
    funext i; fin_cases i <;> decide
  have hstep2 : cyclicCA 1 τ (fun i : ZMod 3 ↦ if i = 2 then 0 else 1) =
      fun i : ZMod 3 ↦ if i = 0 then 0 else 1 := by
    funext i; fin_cases i <;> decide
  have hstep3 : cyclicCA 1 τ (fun i : ZMod 3 ↦ if i = 0 then 0 else 1) = c₁ := by
    funext i; fin_cases i <;> decide
  have hc3 : (cyclicCA 1 τ)^[3] c₁ = c₁ := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_zero_apply, hstep1, hstep2, hstep3]
  have hc1_per : c₁ ∈ Function.periodicPts (cyclicCA 1 τ) := ⟨3, by decide, hc3⟩
  have hsyn : returnTimes (twoSidedCA 1 τ) (periodicExtend c₀) {periodicExtend c₁} ∈
      furstenbergSyndetic := by
    have himg : ({periodicExtend c₁} : Set (ℤ → ZMod 2)) = periodicExtend '' {c₁} := by
      simp [Set.image_singleton]
    rw [himg]
    refine twoSidedCA_periodicExtend_returnTimes_mem_syndetic 1 τ (c := c₀) (U := {c₁}) ?_
    have hcentry : cycleEntry (cyclicCA 1 τ) c₀ = c₁ := by
      by_cases h0 : c₀ ∈ Function.periodicPts (cyclicCA 1 τ)
      · obtain ⟨m, hm, hm_eq⟩ := h0
        have hiter1 : ∀ k : ℕ, (cyclicCA 1 τ)^[k + 1] c₀ = (cyclicCA 1 τ)^[k] c₁ := fun k ↦ by
          rw [Function.iterate_succ_apply, hc1]
        have hc0_eq : c₀ = (cyclicCA 1 τ)^[3 * m] c₀ := (hm_eq.const_mul 3).eq.symm
        obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 3 * m ≠ 0)
        have hper : Function.IsPeriodicPt (cyclicCA 1 τ) 3 c₁ := hc3
        have hmod : q % 3 = 2 := by omega
        have h01 : c₀ = fun i : ZMod 3 ↦ if i = 0 then 0 else 1 := by
          calc c₀ = (cyclicCA 1 τ)^[3 * m] c₀ := hc0_eq
            _ = (cyclicCA 1 τ)^[q] c₁ := by rw [hq, hiter1 q]
            _ = (cyclicCA 1 τ)^[q % 3] c₁ := (hper.iterate_mod_apply q).symm
            _ = (cyclicCA 1 τ)^[2] c₁ := by rw [hmod]
            _ = fun i : ZMod 3 ↦ if i = 0 then 0 else 1 := by
                rw [Function.iterate_succ_apply', Function.iterate_one, hstep1, hstep2]
        have hval := congrFun h01 0
        revert hval
        decide
      · rw [← cycleEntry_apply_of_notMem_periodicPts h0, hc1,
          cycleEntry_of_mem_periodicPts hc1_per]
    exact ⟨0, by simp [hcentry]⟩
  have hnot_bij : ¬ Function.Bijective (cyclicCA (N := 3) 1 τ) := by
    intro hbij
    have heq : cyclicCA (N := 3) 1 τ (fun _ ↦ (0 : ZMod 2)) =
        cyclicCA (N := 3) 1 τ (fun _ ↦ (1 : ZMod 2)) := by
      funext i
      fin_cases i <;> decide
    have h01 : (fun _ : ZMod 3 ↦ (0 : ZMod 2)) = (fun _ : ZMod 3 ↦ (1 : ZMod 2)) :=
      hbij.injective heq
    have h0 := congrFun h01 0
    revert h0
    decide
  exact ⟨hadd, hc1, hc3, hsyn, hnot_bij⟩

end AdditiveExample

end PaperLib.Dynamics.CellularAutomata

end
