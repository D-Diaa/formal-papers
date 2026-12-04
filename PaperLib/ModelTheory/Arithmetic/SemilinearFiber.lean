/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Arithmetic.PresburgerTheory

import Mathlib.ModelTheory.Arithmetic.Presburger.Definability

/-!
# Ultimately Periodic Sets, Minimal Periods, and Semilinear Fiber Periodicity

This module develops combinatorial and model-theoretic infrastructure for ultimately periodic
subsets of `ℕ` (`Set.IsUltimatelyPeriodic`), minimal positive eventual periods
(`Set.minimalPeriod`), and uniform vertical fiber periodicity of two-dimensional linear and
semilinear sets (`Set.verticalFiber`, `IsLinearSet.exists_uniform_verticalFiber_period`,
`IsSemilinearSet.exists_uniform_verticalFiber_period`), yielding an effective unbounded fiber
period obstruction to semilinearity and Presburger definability together with a separating
constant-period non-semilinear witness.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Set.IsUltimatelyPeriodic`: ultimate periodicity predicate on `Set ℕ`.
* `Set.minimalPeriod`: minimal positive eventual period of an ultimately periodic subset of `ℕ`
  (with fallback value `0` on non-ultimately periodic sets).
* `Set.verticalFiber`: vertical fiber `{y | (x, y) ∈ S}` of a binary relation `S : Set (α × β)`.

## Main results

* `Set.isSemilinearSet_iff_isUltimatelyPeriodic`, `Set.IsUltimatelyPeriodic.union`:
  equivalence between 1-dimensional semilinearity and ultimate periodicity, and closure under
  binary unions.
* `Set.minimalPeriod_pos`, `Set.exists_threshold_minimalPeriod`,
  `Set.minimalPeriod_le_of_period`, `Set.minimalPeriod_dvd_of_period`,
  `Set.minimalPeriod_eq_of_period`: positivity, attainment, minimality, and divisibility of every
  eventual period by `Set.minimalPeriod`.
* `IsLinearSet.exists_uniform_verticalFiber_period`,
  `IsSemilinearSet.exists_uniform_verticalFiber_period`: uniform eventual period bound across all
  vertical fibers of linear and semilinear subsets of `ℕ × ℕ`.
* `not_isSemilinearSet_of_unbounded_verticalFiber_period`,
  `not_definable_presburger_of_unbounded_verticalFiber_period`,
  `not_definable_orderedPresburger_of_unbounded_verticalFiber_period`: unbounded fiber period
  obstructions to semilinearity and definability in Presburger and ordered Presburger arithmetic.
* `not_isSemilinearSet_of_constant_verticalFiber_period_witness`: separating witness showing that
  uniformly bounded minimal fiber periods alone do not imply semilinearity.

## References

* S. Ginsburg and E. H. Spanier, *Semigroups, Presburger formulas, and languages*, Pacific Journal
  of Mathematics 16 (1966), no. 2, 285–296, doi:10.2140/pjm.1966.16.285.
* S. Eilenberg and M.-P. Schützenberger, *Rational sets in commutative monoids*, Journal of
  Algebra 13 (1969), 173–191.
* C. Michaux and R. Villemaire, *Presburger arithmetic and recognizability of sets of natural
  numbers by automata: New proofs of Cobham's and Semenov's theorems*, Annals of Pure and Applied
  Logic 77 (1996), no. 3, 251–277, doi:10.1016/0168-0072(95)00022-4.

## Tags

Presburger arithmetic, semilinear set, ultimately periodic, minimal period, vertical fiber
-/

public section

open Pointwise AddSubmonoid

namespace Set

/-! ### 1. Ultimately Periodic Subsets of `ℕ` and Minimal Eventual Periods -/

/-- A subset `s : Set ℕ` is ultimately periodic if there exist a threshold `k : ℕ` and a positive
period `p > 0` such that `y ∈ s ↔ y + p ∈ s` for all `y ≥ k`. -/
@[expose] def IsUltimatelyPeriodic (s : Set ℕ) : Prop :=
  ∃ k : ℕ, ∃ p > 0, ∀ y ≥ k, y ∈ s ↔ y + p ∈ s

/-- Definitional unfolding of `Set.IsUltimatelyPeriodic`. -/
@[simp, grind =]
theorem isUltimatelyPeriodic_iff {s : Set ℕ} :
    s.IsUltimatelyPeriodic ↔ ∃ k : ℕ, ∃ p > 0, ∀ y ≥ k, y ∈ s ↔ y + p ∈ s :=
  Iff.rfl

/-- A subset of `ℕ` is semilinear if and only if it is ultimately periodic. -/
theorem isSemilinearSet_iff_isUltimatelyPeriodic {s : Set ℕ} :
    IsSemilinearSet s ↔ s.IsUltimatelyPeriodic :=
  Nat.isSemilinearSet_iff_ultimately_periodic

/-- The empty set of natural numbers is ultimately periodic. -/
theorem isUltimatelyPeriodic_empty : (∅ : Set ℕ).IsUltimatelyPeriodic :=
  ⟨0, 1, zero_lt_one, fun _ _ ↦ Iff.rfl⟩

/-- The full set `Set.univ : Set ℕ` is ultimately periodic. -/
theorem isUltimatelyPeriodic_univ : (Set.univ : Set ℕ).IsUltimatelyPeriodic :=
  ⟨0, 1, zero_lt_one, fun _ _ ↦ Iff.rfl⟩

/-- Iterated period invariance: if `s` is periodic with period `p` from threshold `k`, then
`y ∈ s ↔ y + m * p ∈ s` for all `m : ℕ` and `y ≥ k`. -/
theorem IsUltimatelyPeriodic.add_mul_mem_iff {s : Set ℕ} {k p : ℕ}
    (h : ∀ y ≥ k, y ∈ s ↔ y + p ∈ s) (m : ℕ) {y : ℕ} (hy : k ≤ y) :
    y ∈ s ↔ y + m * p ∈ s := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, ← add_assoc]
    exact ih.trans (h (y + m * p) (le_trans hy (Nat.le_add_right y (m * p))))

/-- Ultimately periodic subsets of `ℕ` are closed under binary union. -/
theorem IsUltimatelyPeriodic.union {s₁ s₂ : Set ℕ}
    (h₁ : s₁.IsUltimatelyPeriodic) (h₂ : s₂.IsUltimatelyPeriodic) :
    (s₁ ∪ s₂).IsUltimatelyPeriodic := by
  obtain ⟨k₁, p₁, hp₁, hs₁⟩ := h₁
  obtain ⟨k₂, p₂, hp₂, hs₂⟩ := h₂
  refine ⟨max k₁ k₂, p₁ * p₂, Nat.mul_pos hp₁ hp₂, fun y hy ↦ ?_⟩
  have hy₁ : k₁ ≤ y := le_trans (le_max_left k₁ k₂) hy
  have hy₂ : k₂ ≤ y := le_trans (le_max_right k₁ k₂) hy
  have hmem₁ : y ∈ s₁ ↔ y + p₁ * p₂ ∈ s₁ := by
    rw [mul_comm p₁ p₂]
    exact IsUltimatelyPeriodic.add_mul_mem_iff hs₁ p₂ hy₁
  have hmem₂ : y ∈ s₂ ↔ y + p₁ * p₂ ∈ s₂ :=
    IsUltimatelyPeriodic.add_mul_mem_iff hs₂ p₁ hy₂
  exact or_congr hmem₁ hmem₂

/-- Extracting a positive eventual period from `Set.IsUltimatelyPeriodic`. -/
theorem IsUltimatelyPeriodic.exists_pos {s : Set ℕ} (hs : s.IsUltimatelyPeriodic) :
    ∃ p : ℕ, 0 < p ∧ ∃ k : ℕ, ∀ y ≥ k, y ∈ s ↔ y + p ∈ s := by
  obtain ⟨k, p, hp, h⟩ := hs
  exact ⟨p, hp, k, h⟩

/-- The minimal positive eventual period of an ultimately periodic subset `s : Set ℕ`, and `0`
if `s` is not ultimately periodic. -/
@[expose] noncomputable def minimalPeriod (s : Set ℕ) : ℕ := by
  classical exact if hs : s.IsUltimatelyPeriodic then Nat.find hs.exists_pos else 0

/-- Definitional unfolding of `Set.minimalPeriod`. -/
theorem minimalPeriod_def (s : Set ℕ) :
    s.minimalPeriod =
      by classical exact if hs : s.IsUltimatelyPeriodic then Nat.find hs.exists_pos else 0 :=
  rfl

/-- When `s` is not ultimately periodic, `s.minimalPeriod = 0`. -/
theorem minimalPeriod_eq_zero_of_not {s : Set ℕ} (hs : ¬ s.IsUltimatelyPeriodic) :
    s.minimalPeriod = 0 := by
  classical rw [minimalPeriod_def, dite_eq_right hs]

/-- Every ultimately periodic subset of `ℕ` has a strictly positive minimal eventual period. -/
theorem minimalPeriod_pos {s : Set ℕ} (hs : s.IsUltimatelyPeriodic) :
    0 < s.minimalPeriod := by
  classical
  rw [minimalPeriod_def, dite_eq_left hs]
  exact (Nat.find_spec hs.exists_pos).1

/-- An ultimately periodic subset of `ℕ` is eventually periodic with period `s.minimalPeriod`. -/
theorem exists_threshold_minimalPeriod {s : Set ℕ} (hs : s.IsUltimatelyPeriodic) :
    ∃ k : ℕ, ∀ y ≥ k, y ∈ s ↔ y + s.minimalPeriod ∈ s := by
  classical
  rw [minimalPeriod_def, dite_eq_left hs]
  exact (Nat.find_spec hs.exists_pos).2

/-- `s.minimalPeriod` is at most any positive eventual period `p` of `s`. -/
theorem minimalPeriod_le_of_period {s : Set ℕ} {p : ℕ} (hp : 0 < p)
    (hper : ∃ k : ℕ, ∀ y ≥ k, y ∈ s ↔ y + p ∈ s) :
    s.minimalPeriod ≤ p := by
  have hs : s.IsUltimatelyPeriodic := by obtain ⟨k, h⟩ := hper; exact ⟨k, p, hp, h⟩
  classical
  rw [minimalPeriod_def, dite_eq_left hs]
  exact Nat.find_le ⟨hp, hper⟩

/-- Every positive eventual period `p` of an ultimately periodic set `s` is a multiple of
`s.minimalPeriod`. -/
theorem minimalPeriod_dvd_of_period {s : Set ℕ} {p : ℕ} (hp : 0 < p)
    (hper : ∃ k : ℕ, ∀ y ≥ k, y ∈ s ↔ y + p ∈ s) :
    s.minimalPeriod ∣ p := by
  have hs : s.IsUltimatelyPeriodic := by obtain ⟨k, h⟩ := hper; exact ⟨k, p, hp, h⟩
  set d := s.minimalPeriod
  have hd_pos : 0 < d := minimalPeriod_pos hs
  obtain ⟨k₁, hk₁⟩ := exists_threshold_minimalPeriod hs
  obtain ⟨k₂, hk₂⟩ := hper
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hmod
  have hmod_pos : 0 < p % d := Nat.pos_of_ne_zero hmod
  have hmod_lt : p % d < d := Nat.mod_lt p hd_pos
  have hrem_per : ∃ k : ℕ, ∀ y ≥ k, y ∈ s ↔ y + p % d ∈ s := by
    refine ⟨max k₁ k₂, fun y hy ↦ ?_⟩
    have hy₁ : k₁ ≤ y + p % d :=
      le_trans (le_trans (le_max_left k₁ k₂) hy) (Nat.le_add_right y (p % d))
    have hy₂ : k₂ ≤ y := le_trans (le_max_right k₁ k₂) hy
    have hp_eq : y + p = (y + p % d) + (p / d) * d := by
      have hdiv : p = p % d + (p / d) * d := by
        simpa [mul_comm] using (Nat.mod_add_div p d).symm
      omega
    have hstep1 : y ∈ s ↔ y + p ∈ s := hk₂ y hy₂
    have hstep2 : y + p % d ∈ s ↔ y + p ∈ s := by
      rw [hp_eq]
      exact IsUltimatelyPeriodic.add_mul_mem_iff hk₁ (p / d) hy₁
    exact hstep1.trans hstep2.symm
  have hle : d ≤ p % d := minimalPeriod_le_of_period hmod_pos hrem_per
  exact Nat.not_le_of_gt hmod_lt hle

/-- Characterization of `s.minimalPeriod` by eventual periodicity and minimality. -/
theorem minimalPeriod_eq_of_period {s : Set ℕ} {p : ℕ} (hp : 0 < p)
    (hper : ∃ k : ℕ, ∀ y ≥ k, y ∈ s ↔ y + p ∈ s)
    (hmin : ∀ q : ℕ, 0 < q → (∃ k : ℕ, ∀ y ≥ k, y ∈ s ↔ y + q ∈ s) → p ≤ q) :
    s.minimalPeriod = p := by
  have hs : s.IsUltimatelyPeriodic := by obtain ⟨k, h⟩ := hper; exact ⟨k, p, hp, h⟩
  exact le_antisymm (minimalPeriod_le_of_period hp hper)
    (hmin s.minimalPeriod (minimalPeriod_pos hs) (exists_threshold_minimalPeriod hs))

/-- The empty set has minimal eventual period `1`. -/
@[simp]
theorem minimalPeriod_empty : (∅ : Set ℕ).minimalPeriod = 1 :=
  minimalPeriod_eq_of_period zero_lt_one ⟨0, fun _ _ ↦ Iff.rfl⟩ fun _ hq _ ↦ hq

/-- `Set.univ : Set ℕ` has minimal eventual period `1`. -/
@[simp]
theorem minimalPeriod_univ : (Set.univ : Set ℕ).minimalPeriod = 1 :=
  minimalPeriod_eq_of_period zero_lt_one ⟨0, fun _ _ ↦ Iff.rfl⟩ fun _ hq _ ↦ hq

/-! ### 2. Vertical Fibers of Two-Dimensional Semilinear Sets -/

/-- The vertical fiber `{y | (x, y) ∈ S}` of a binary relation `S : Set (α × β)` at `x : α`. -/
@[expose] def verticalFiber {α β : Type*} (S : Set (α × β)) (x : α) : Set β :=
  {y | (x, y) ∈ S}

/-- Membership characterization for `Set.verticalFiber`. -/
@[simp, grind =]
theorem mem_verticalFiber_iff {α β : Type*} {S : Set (α × β)} {x : α} {y : β} :
    y ∈ S.verticalFiber x ↔ (x, y) ∈ S :=
  Iff.rfl

/-- Vertical fibers distribute over binary unions. -/
@[simp]
theorem verticalFiber_union {α β : Type*} (S₁ S₂ : Set (α × β)) (x : α) :
    (S₁ ∪ S₂).verticalFiber x = S₁.verticalFiber x ∪ S₂.verticalFiber x :=
  rfl

end Set

section FiberPeriodicity

private lemma prod_closure_split {T : Finset (ℕ × ℕ)} {z : ℕ × ℕ}
    (hz : z ∈ AddSubmonoid.closure (T : Set (ℕ × ℕ))) :
    ∃ (z₀ z₁ : ℕ × ℕ),
      z₀ ∈ AddSubmonoid.closure ((T.filter (fun v : ℕ × ℕ ↦ v.1 = 0) : Finset (ℕ × ℕ)) :
        Set (ℕ × ℕ)) ∧
      z₁ ∈ AddSubmonoid.closure ((T.filter (fun v : ℕ × ℕ ↦ 0 < v.1) : Finset (ℕ × ℕ)) :
        Set (ℕ × ℕ)) ∧
      z = z₀ + z₁ := by
  induction hz using AddSubmonoid.closure_induction with
  | mem v hv =>
    have hv' : v ∈ T := Finset.mem_coe.mp hv
    by_cases hv0 : v.1 = 0
    · refine ⟨v, 0, AddSubmonoid.subset_closure ?_, zero_mem _, (add_zero v).symm⟩
      simp [hv', hv0]
    · refine ⟨0, v, zero_mem _, AddSubmonoid.subset_closure ?_, (zero_add v).symm⟩
      simp [hv', Nat.pos_of_ne_zero hv0]
  | zero => exact ⟨0, 0, zero_mem _, zero_mem _, (add_zero 0).symm⟩
  | add a b _ _ iha ihb =>
    obtain ⟨a₀, a₁, ha₀, ha₁, rfl⟩ := iha
    obtain ⟨b₀, b₁, hb₀, hb₁, rfl⟩ := ihb
    exact ⟨a₀ + b₀, a₁ + b₁, add_mem ha₀ hb₀, add_mem ha₁ hb₁, add_add_add_comm a₀ a₁ b₀ b₁⟩

private lemma prod_closure_fst_eq_zero {T₀ : Finset (ℕ × ℕ)}
    (hT₀ : ∀ v ∈ T₀, v.1 = 0) {z : ℕ × ℕ}
    (hz : z ∈ AddSubmonoid.closure (T₀ : Set (ℕ × ℕ))) : z.1 = 0 := by
  induction hz using AddSubmonoid.closure_induction with
  | mem v hv => exact hT₀ v hv
  | zero => rfl
  | add a b _ _ iha ihb => simp [iha, ihb]

private lemma prod_closure_snd_mem_image {T₀ : Finset (ℕ × ℕ)} {z : ℕ × ℕ}
    (hz : z ∈ AddSubmonoid.closure (T₀ : Set (ℕ × ℕ))) :
    z.2 ∈ AddSubmonoid.closure ((T₀.image Prod.snd : Finset ℕ) : Set ℕ) := by
  induction hz using AddSubmonoid.closure_induction with
  | mem v hv =>
    refine AddSubmonoid.subset_closure ?_
    simp only [Finset.coe_image, Set.mem_image]
    exact ⟨v, hv, rfl⟩
  | zero => exact zero_mem _
  | add a b _ _ iha ihb => simpa using add_mem iha ihb

private lemma exists_prod_closure_of_snd_mem_image {T₀ : Finset (ℕ × ℕ)}
    (hT₀ : ∀ v ∈ T₀, v.1 = 0) {w : ℕ}
    (hw : w ∈ AddSubmonoid.closure ((T₀.image Prod.snd : Finset ℕ) : Set ℕ)) :
    (0, w) ∈ AddSubmonoid.closure (T₀ : Set (ℕ × ℕ)) := by
  induction hw using AddSubmonoid.closure_induction with
  | mem u hu =>
    simp only [Finset.coe_image, Finset.mem_coe, Set.mem_image] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    have hv_eq : (0, v.2) = v := Prod.ext (hT₀ v hv).symm rfl
    rw [hv_eq]
    exact AddSubmonoid.subset_closure hv
  | zero => exact zero_mem _
  | add a b _ _ iha ihb =>
    simpa only [Prod.mk_add_mk, add_zero] using add_mem iha ihb

private lemma prod_closure_pos_fst_snd_le {T₁ : Finset (ℕ × ℕ)}
    (hT₁ : ∀ v ∈ T₁, 0 < v.1) {z : ℕ × ℕ}
    (hz : z ∈ AddSubmonoid.closure (T₁ : Set (ℕ × ℕ))) :
    z.2 ≤ z.1 * (∑ v ∈ T₁, v.2) := by
  induction hz using AddSubmonoid.closure_induction with
  | mem v hv =>
    have hv1 : 1 ≤ v.1 := hT₁ v hv
    have hv2 : v.2 ≤ ∑ w ∈ T₁, w.2 := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv
    calc v.2 ≤ 1 * (∑ w ∈ T₁, w.2) := by simpa using hv2
      _ ≤ v.1 * (∑ w ∈ T₁, w.2) := Nat.mul_le_mul_right _ hv1
  | zero => simp
  | add a b _ _ iha ihb =>
    calc (a + b).2 = a.2 + b.2 := rfl
      _ ≤ a.1 * (∑ v ∈ T₁, v.2) + b.1 * (∑ v ∈ T₁, v.2) := Nat.add_le_add iha ihb
      _ = (a + b).1 * (∑ v ∈ T₁, v.2) := by rw [← Nat.add_mul]; rfl

private lemma mem_verticalFiber_vadd_closure_iff (b : ℕ × ℕ) (T : Finset (ℕ × ℕ)) (x u : ℕ) :
    u ∈ (b +ᵥ (AddSubmonoid.closure (T : Set (ℕ × ℕ)) : Set (ℕ × ℕ))).verticalFiber x ↔
      ∃ a : ℕ,
        a ≤ b.2 + x * (∑ v ∈ T.filter (fun v : ℕ × ℕ ↦ 0 < v.1), v.2) ∧
        (∃ z₁ ∈ AddSubmonoid.closure
            ((T.filter (fun v : ℕ × ℕ ↦ 0 < v.1) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)),
          b.1 + z₁.1 = x ∧ b.2 + z₁.2 = a) ∧
        u - a ∈ (AddSubmonoid.closure
          (((T.filter (fun v : ℕ × ℕ ↦ v.1 = 0)).image Prod.snd : Finset ℕ) : Set ℕ) : Set ℕ) ∧
        a ≤ u := by
  set T₀ : Finset (ℕ × ℕ) := T.filter (fun v : ℕ × ℕ ↦ v.1 = 0)
  set T₁ : Finset (ℕ × ℕ) := T.filter (fun v : ℕ × ℕ ↦ 0 < v.1)
  have hT₀_sub : (T₀ : Set (ℕ × ℕ)) ⊆ (T : Set (ℕ × ℕ)) := Finset.filter_subset _ T
  have hT₁_sub : (T₁ : Set (ℕ × ℕ)) ⊆ (T : Set (ℕ × ℕ)) := Finset.filter_subset _ T
  simp only [Set.mem_verticalFiber_iff, Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
  constructor
  · rintro ⟨z, hz, hxy⟩
    obtain ⟨z₀, z₁, hz₀, hz₁, rfl⟩ := prod_closure_split hz
    have hz₀_fst : z₀.1 = 0 :=
      prod_closure_fst_eq_zero (fun v hv ↦ (Finset.mem_filter.mp hv).2) hz₀
    have hx_eq : b.1 + z₁.1 = x := by
      have h1 := congrArg Prod.fst hxy
      simpa [hz₀_fst] using h1
    have hy_eq : (b.2 + z₁.2) + z₀.2 = u := by
      have h2 := congrArg Prod.snd hxy
      simp only [Prod.snd_add] at h2
      omega
    have hz₁_le : z₁.2 ≤ x * (∑ v ∈ T₁, v.2) := by
      have hle := prod_closure_pos_fst_snd_le (fun v hv ↦ (Finset.mem_filter.mp hv).2) hz₁
      exact le_trans hle (Nat.mul_le_mul_right _ (by omega))
    refine ⟨b.2 + z₁.2, by omega, ⟨z₁, hz₁, hx_eq, rfl⟩, ?_, by omega⟩
    have hsub : u - (b.2 + z₁.2) = z₀.2 := by omega
    rw [hsub]
    exact prod_closure_snd_mem_image hz₀
  · rintro ⟨a, _, ⟨z₁, hz₁, hx_eq, ha_eq⟩, huP, hau⟩
    have hz₀_mem : (0, u - a) ∈ AddSubmonoid.closure (T₀ : Set (ℕ × ℕ)) :=
      exists_prod_closure_of_snd_mem_image (fun v hv ↦ (Finset.mem_filter.mp hv).2) huP
    refine ⟨(0, u - a) + z₁,
      add_mem (AddSubmonoid.closure_mono hT₀_sub hz₀_mem)
        (AddSubmonoid.closure_mono hT₁_sub hz₁), ?_⟩
    ext
    · simpa using hx_eq
    · simp only [Prod.snd_add]; omega

/-- Every linear subset of `ℕ × ℕ` admits a uniform positive eventual period `p > 0` shared by
all of its vertical fibers. -/
theorem IsLinearSet.exists_uniform_verticalFiber_period {L : Set (ℕ × ℕ)} (hL : IsLinearSet L) :
    ∃ p > 0, ∀ x : ℕ, ∃ k : ℕ, ∀ y ≥ k, y ∈ L.verticalFiber x ↔ y + p ∈ L.verticalFiber x := by
  rw [isLinearSet_iff] at hL
  obtain ⟨b, T, rfl⟩ := hL
  let T₀ : Finset (ℕ × ℕ) := T.filter (fun v : ℕ × ℕ ↦ v.1 = 0)
  let P : Set ℕ := (AddSubmonoid.closure ((T₀.image Prod.snd : Finset ℕ) : Set ℕ) : Set ℕ)
  obtain ⟨k₀, p, hp, hP⟩ :=
    Nat.isSemilinearSet_iff_ultimately_periodic.mp (IsSemilinearSet.closure_finset _ :
      IsSemilinearSet P)
  refine ⟨p, hp, fun x ↦ ?_⟩
  let M₁ : ℕ := b.2 + x * (∑ v ∈ T.filter (fun v : ℕ × ℕ ↦ 0 < v.1), v.2)
  refine ⟨M₁ + 1 + k₀, fun y hy ↦ ?_⟩
  rw [mem_verticalFiber_vadd_closure_iff, mem_verticalFiber_vadd_closure_iff]
  refine exists_congr fun a ↦ and_congr_right fun ha_le ↦ and_congr_right fun _ ↦ ?_
  have hay : a ≤ y := by omega
  have hayp : a ≤ y + p := by omega
  have hk_sub : k₀ ≤ y - a := by omega
  have hsub_add : (y + p) - a = (y - a) + p := by omega
  rw [hsub_add]
  exact and_congr (hP (y - a) hk_sub) (by simp [hay, hayp])

/-- Every semilinear subset `S : Set (ℕ × ℕ)` admits a uniform positive constant `M > 0` such
that every vertical fiber `S.verticalFiber x` is ultimately periodic with minimal eventual period
dividing `M`. -/
theorem IsSemilinearSet.exists_uniform_verticalFiber_period {S : Set (ℕ × ℕ)}
    (hS : IsSemilinearSet S) :
    ∃ M > 0, ∀ x : ℕ,
      (S.verticalFiber x).IsUltimatelyPeriodic ∧ (S.verticalFiber x).minimalPeriod ∣ M := by
  rw [isSemilinearSet_iff] at hS
  obtain ⟨F, hF, rfl⟩ := hS
  choose! p hp_pos hp_per using fun L : F ↦ (hF L.1 L.2).exists_uniform_verticalFiber_period
  let M : ℕ := ∏ L : F, p L
  have hM_pos : 0 < M :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun L _ ↦ (hp_pos L).ne')
  refine ⟨M, hM_pos, fun x ↦ ?_⟩
  have h_fiber_per : ∃ k : ℕ, ∀ y ≥ k,
      y ∈ (⋃₀ (F : Set (Set (ℕ × ℕ)))).verticalFiber x ↔
        y + M ∈ (⋃₀ (F : Set (Set (ℕ × ℕ)))).verticalFiber x := by
    choose! k hk using fun L : F ↦ hp_per L x
    refine ⟨Finset.univ.sup k, fun y hy ↦ ?_⟩
    simp only [Set.mem_verticalFiber_iff, Set.mem_sUnion, Finset.mem_coe]
    refine exists_congr fun L ↦ and_congr_right fun hL ↦ ?_
    have hkL : k (⟨L, hL⟩ : F) ≤ y :=
      le_trans (Finset.le_sup (Finset.mem_univ (⟨L, hL⟩ : F))) hy
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem p (Finset.mem_univ (⟨L, hL⟩ : F))
    have hM_eq : M = m * p (⟨L, hL⟩ : F) := by
      simpa [M, Finset.univ_eq_attach, mul_comm] using hm
    change y ∈ L.verticalFiber x ↔ y + M ∈ L.verticalFiber x
    rw [hM_eq]
    exact Set.IsUltimatelyPeriodic.add_mul_mem_iff (hk (⟨L, hL⟩ : F)) m hkL
  obtain ⟨k, hk⟩ := h_fiber_per
  exact ⟨⟨k, M, hM_pos, hk⟩, Set.minimalPeriod_dvd_of_period hM_pos ⟨k, hk⟩⟩

/-- **Unbounded Fiber Period Obstruction**: if the minimal eventual periods of vertical fibers of
`S : Set (ℕ × ℕ)` are unbounded, then `S` is not semilinear. -/
theorem not_isSemilinearSet_of_unbounded_verticalFiber_period {S : Set (ℕ × ℕ)}
    (hunb : ∀ M : ℕ, ∃ x : ℕ, M < (S.verticalFiber x).minimalPeriod) :
    ¬ IsSemilinearSet S := by
  intro hS
  obtain ⟨M, hM_pos, hdiv⟩ := hS.exists_uniform_verticalFiber_period
  obtain ⟨x, hx⟩ := hunb M
  have hdvd : (S.verticalFiber x).minimalPeriod ∣ M := (hdiv x).2
  have hle : (S.verticalFiber x).minimalPeriod ≤ M := Nat.le_of_dvd hM_pos hdvd
  exact Nat.not_lt_of_ge hle hx

/-- **Presburger Undefinability via Unbounded Fiber Periods**: if the minimal eventual periods of
the vertical fibers `{y | ![x, y] ∈ S}` of `S : Set (Fin 2 → ℕ)` are unbounded, then `S` is not
definable in `FirstOrder.Language.presburger` over `ℕ` (with any parameter set `A`). -/
theorem not_definable_presburger_of_unbounded_verticalFiber_period {A : Set ℕ}
    {S : Set (Fin 2 → ℕ)}
    (hunb : ∀ M : ℕ, ∃ x : ℕ, M < ({y : ℕ | ![x, y] ∈ S}).minimalPeriod) :
    ¬ A.Definable FirstOrder.Language.presburger S := by
  intro hdef
  rw [FirstOrder.Language.presburger.definable_iff_isSemilinearSet] at hdef
  let e : (Fin 2 → ℕ) ≃+ ℕ × ℕ :=
    { toFun := fun v ↦ (v 0, v 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hS_prod : IsSemilinearSet (e '' S) := hdef.image e
  apply not_isSemilinearSet_of_unbounded_verticalFiber_period _ hS_prod
  intro M
  obtain ⟨x, hx⟩ := hunb M
  refine ⟨x, ?_⟩
  have hfib : (e '' S).verticalFiber x = {y : ℕ | ![x, y] ∈ S} := by
    ext y
    simp only [Set.mem_verticalFiber_iff, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, hveq⟩
      have h0 : v 0 = x := congrArg Prod.fst hveq
      have h1 : v 1 = y := congrArg Prod.snd hveq
      have hv_eq : v = ![x, y] := by ext i; fin_cases i <;> simp [h0, h1]
      rwa [← hv_eq]
    · intro hxy
      exact ⟨![x, y], hxy, rfl⟩
  rwa [hfib]

/-- **Ordered Presburger Undefinability via Unbounded Fiber Periods**: if the minimal eventual
periods of the vertical fibers `{y | ![x, y] ∈ S}` of `S : Set (Fin 2 → ℕ)` are unbounded, then
`S` is not definable in `FirstOrder.Language.orderedPresburger` over `ℕ`. -/
theorem not_definable_orderedPresburger_of_unbounded_verticalFiber_period {A : Set ℕ}
    {S : Set (Fin 2 → ℕ)}
    (hunb : ∀ M : ℕ, ∃ x : ℕ, M < ({y : ℕ | ![x, y] ∈ S}).minimalPeriod) :
    ¬ A.Definable FirstOrder.Language.orderedPresburger S := by
  rw [FirstOrder.OrderedPresburger.definable_orderedPresburger_iff_definable_presburger]
  exact not_definable_presburger_of_unbounded_verticalFiber_period hunb

/-! ### 3. Separating Witness: Uniformly Bounded Minimal Fiber Periods Are Insufficient -/

/-- The relation `{(x, y) ∈ ℕ × ℕ | ∃ k, x = k * k}` has minimal vertical fiber period `1`
(dividing `M = 1`) for every `x : ℕ`, yet is not semilinear because its first projection is the
set of squares. -/
theorem not_isSemilinearSet_of_constant_verticalFiber_period_witness :
    let S : Set (ℕ × ℕ) := {p : ℕ × ℕ | ∃ k : ℕ, p.1 = k * k}
    (∀ x : ℕ, (S.verticalFiber x).IsUltimatelyPeriodic ∧ (S.verticalFiber x).minimalPeriod = 1) ∧
      ¬ IsSemilinearSet S := by
  intro S
  refine ⟨fun x ↦ ?_, fun hS ↦ ?_⟩
  · by_cases hx : ∃ k : ℕ, x = k * k
    · have hfib : S.verticalFiber x = Set.univ := by
        ext y
        simp [S, hx]
      rw [hfib]
      exact ⟨Set.isUltimatelyPeriodic_univ, Set.minimalPeriod_univ⟩
    · have hfib : S.verticalFiber x = ∅ := by
        ext y
        simp [S, hx]
      rw [hfib]
      exact ⟨Set.isUltimatelyPeriodic_empty, Set.minimalPeriod_empty⟩
  · have hproj : IsSemilinearSet (AddMonoidHom.fst ℕ ℕ '' S) :=
      hS.image (AddMonoidHom.fst ℕ ℕ)
    have himg : AddMonoidHom.fst ℕ ℕ '' S = {n : ℕ | ∃ k : ℕ, n = k * k} := by
      ext n
      simp [S]
    rw [himg, Nat.isSemilinearSet_iff_ultimately_periodic] at hproj
    exact FirstOrder.OrderedPresburger.squares_not_definable₁_orderedPresburger (A := ∅)
      (FirstOrder.OrderedPresburger.definable₁_orderedPresburger_iff_ultimately_periodic.mpr hproj)

end FiberPeriodicity
