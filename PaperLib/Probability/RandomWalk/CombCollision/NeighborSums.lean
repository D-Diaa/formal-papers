module

public import PaperLib.Probability.RandomWalk.CombCollision.Basic

import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore

/-!
# Comb Graph Balls, Horizontal Meeting Times, and Neighbor-Average Formulas

This module defines the horizontal spatial boxes, exit stopping times, horizontal meeting times,
and cumulative horizontal meeting counts on `SimpleGraph.combGraph f` and
`SimpleGraph.halfCombGraph f`, and establishes exact closed-form neighbor-average formulas for the
simple random walk transition matrices `(combGraph f).srwMatrix` and `(halfCombGraph f).srwMatrix`:

1. **Horizontal balls, exit times, and meeting times**:
   `SimpleGraph.combBall`, `SimpleGraph.combExitTime`, `SimpleGraph.combHorizMeetTime`,
   `SimpleGraph.halfCombBall`, `SimpleGraph.halfCombExitTime`, `SimpleGraph.halfCombHorizMeetTime`,
   together with `SimpleGraph.horizMeetCount`, `SimpleGraph.horizMeetTime_le_iff_le_horizMeetCount`,
   `SimpleGraph.exitTime_le_iff`, and `SimpleGraph.exitTime_eq_iff`.
2. **Explicit neighbor-average formulas**:
   `SimpleGraph.sum_srwMatrix_combGraph` and `SimpleGraph.sum_srwMatrix_halfCombGraph`.

## Main declarations

* `SimpleGraph.combBall`, `SimpleGraph.combExitTime`, `SimpleGraph.combHorizMeetTime`.
* `SimpleGraph.halfCombBall`, `SimpleGraph.halfCombExitTime`, `SimpleGraph.halfCombHorizMeetTime`.
* `SimpleGraph.HorizMeetStep`, `SimpleGraph.horizMeetTime`, `SimpleGraph.horizMeetCount`,
  `SimpleGraph.horizMeetTime_le_iff_le_horizMeetCount`.
* `SimpleGraph.exitTime`, `SimpleGraph.exitTime_le_iff`, `SimpleGraph.exitTime_eq_iff`.
* `SimpleGraph.sum_srwMatrix_combGraph`, `SimpleGraph.sum_srwMatrix_halfCombGraph`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators Finset

namespace SimpleGraph

/-! ### 1. Horizontal Balls, Box Exit Times, and Horizontal Meeting Times -/

section Definitions

/-- Horizontal box `B_n = {(x, y) | |x| ≤ n}` in `CombVertex f`. -/
def combBall (f : ℤ → ℕ) (n : ℕ) : Set (CombVertex f) :=
  {u | u.1.1.natAbs ≤ n}

/-- Definitional unfolding of `SimpleGraph.combBall`. -/
theorem combBall_def (f : ℤ → ℕ) (n : ℕ) :
    combBall f n = {u : CombVertex f | u.1.1.natAbs ≤ n} := rfl

@[simp, grind =]
theorem mem_combBall_iff {f : ℤ → ℕ} {n : ℕ} {u : CombVertex f} :
    u ∈ combBall f n ↔ u.1.1.natAbs ≤ n := Iff.rfl

/-- Horizontal box `B*_n = {(x, y) | x ≤ n}` in `HalfCombVertex f`. -/
def halfCombBall (f : ℕ → ℕ) (n : ℕ) : Set (HalfCombVertex f) :=
  {u | u.1.1 ≤ n}

/-- Definitional unfolding of `SimpleGraph.halfCombBall`. -/
theorem halfCombBall_def (f : ℕ → ℕ) (n : ℕ) :
    halfCombBall f n = {u : HalfCombVertex f | u.1.1 ≤ n} := rfl

@[simp, grind =]
theorem mem_halfCombBall_iff {f : ℕ → ℕ} {n : ℕ} {u : HalfCombVertex f} :
    u ∈ halfCombBall f n ↔ u.1.1 ≤ n := Iff.rfl

/-- First exit time `θ_n = inf {m ≥ 0 | |coordX (ω m)| ≥ n}` (with `θ_0 = 0`). -/
noncomputable def exitTime {S : Type*} (coordX : S → ℤ) (n : ℕ) (ω : ℕ → S) : WithTop ℕ :=
  if n = 0 then 0 else hittingAfter (fun m w ↦ w m) {u | n ≤ (coordX u).natAbs} 0 ω

/-- Definitional unfolding of `SimpleGraph.exitTime`. -/
theorem exitTime_def {S : Type*} (coordX : S → ℤ) (n : ℕ) (ω : ℕ → S) :
    exitTime coordX n ω =
      if n = 0 then 0 else hittingAfter (fun m w ↦ w m) {u | n ≤ (coordX u).natAbs} 0 ω := rfl

/-- First exit time `θ_n` of `combBall f (n - 1)` for a path on `CombVertex f`. -/
noncomputable def combExitTime (f : ℤ → ℕ) (n : ℕ) (ω : ℕ → CombVertex f) : WithTop ℕ :=
  exitTime (fun u ↦ u.1.1) n ω

/-- Definitional unfolding of `SimpleGraph.combExitTime`. -/
theorem combExitTime_def (f : ℤ → ℕ) (n : ℕ) (ω : ℕ → CombVertex f) :
    combExitTime f n ω = exitTime (fun u ↦ u.1.1) n ω := rfl

/-- First exit time `θ*_n` of `halfCombBall f (n - 1)` for a path on `HalfCombVertex f`. -/
noncomputable def halfCombExitTime (f : ℕ → ℕ) (n : ℕ) (ω : ℕ → HalfCombVertex f) : WithTop ℕ :=
  exitTime (fun u ↦ (u.1.1 : ℤ)) n ω

/-- Definitional unfolding of `SimpleGraph.halfCombExitTime`. -/
theorem halfCombExitTime_def (f : ℕ → ℕ) (n : ℕ) (ω : ℕ → HalfCombVertex f) :
    halfCombExitTime f n ω = exitTime (fun u ↦ (u.1.1 : ℤ)) n ω := rfl

/-- One-step horizontal alignment predicate: at step `a → b`, the horizontal coordinates agree
and at least one of the two coordinates changed. -/
def HorizMeetStep {S : Type*} (coordX : S → ℤ) (a b : S × S) : Prop :=
  coordX b.1 = coordX b.2 ∧ (coordX b.1 ≠ coordX a.1 ∨ coordX b.2 ≠ coordX a.2)

/-- Definitional unfolding of `SimpleGraph.HorizMeetStep`. -/
theorem horizMeetStep_def {S : Type*} (coordX : S → ℤ) (a b : S × S) :
    HorizMeetStep coordX a b =
      (coordX b.1 = coordX b.2 ∧ (coordX b.1 ≠ coordX a.1 ∨ coordX b.2 ≠ coordX a.2)) := rfl

instance {S : Type*} (coordX : S → ℤ) (a b : S × S) : Decidable (HorizMeetStep coordX a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Recursive sequence of horizontal meeting times `τ_m` (`τ_0 = 0`, and `τ_{m+1}` is the smallest
time `n > τ_m` at which both paths have the same horizontal coordinate and at least one moved
horizontally). -/
noncomputable def horizMeetTime {S : Type*} (coordX : S → ℤ) :
    ℕ → (ℕ → S) → (ℕ → S) → WithTop ℕ
  | 0, _, _ => 0
  | m + 1, ω₁, ω₂ =>
    match horizMeetTime coordX m ω₁ ω₂ with
    | ⊤ => ⊤
    | (k : ℕ) =>
      1 + hittingAfter (fun j (p : ℕ → S × S) ↦ (p j, p (j + 1)))
        {ab | HorizMeetStep coordX ab.1 ab.2} k (fun j ↦ (ω₁ j, ω₂ j))

@[simp]
theorem horizMeetTime_zero {S : Type*} (coordX : S → ℤ) (ω₁ ω₂ : ℕ → S) :
    horizMeetTime coordX 0 ω₁ ω₂ = 0 := rfl

/-- Sequence of horizontal meeting times `τ_m` on `combGraph f`. -/
noncomputable def combHorizMeetTime (f : ℤ → ℕ) (m : ℕ) (ω₁ ω₂ : ℕ → CombVertex f) :
    WithTop ℕ :=
  horizMeetTime (fun u ↦ u.1.1) m ω₁ ω₂

/-- Definitional unfolding of `SimpleGraph.combHorizMeetTime`. -/
theorem combHorizMeetTime_def (f : ℤ → ℕ) (m : ℕ) (ω₁ ω₂ : ℕ → CombVertex f) :
    combHorizMeetTime f m ω₁ ω₂ = horizMeetTime (fun u ↦ u.1.1) m ω₁ ω₂ := rfl

/-- Sequence of horizontal meeting times `τ*_m` on `halfCombGraph f`. -/
noncomputable def halfCombHorizMeetTime (f : ℕ → ℕ) (m : ℕ) (ω₁ ω₂ : ℕ → HalfCombVertex f) :
    WithTop ℕ :=
  horizMeetTime (fun u ↦ (u.1.1 : ℤ)) m ω₁ ω₂

/-- Definitional unfolding of `SimpleGraph.halfCombHorizMeetTime`. -/
theorem halfCombHorizMeetTime_def (f : ℕ → ℕ) (m : ℕ) (ω₁ ω₂ : ℕ → HalfCombVertex f) :
    halfCombHorizMeetTime f m ω₁ ω₂ = horizMeetTime (fun u ↦ (u.1.1 : ℤ)) m ω₁ ω₂ := rfl

/-- Cumulative number of horizontal meeting steps `1 ≤ j ≤ n` along `(ω₁, ω₂)`. -/
def horizMeetCount {S : Type*} (coordX : S → ℤ) (ω₁ ω₂ : ℕ → S) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    horizMeetCount coordX ω₁ ω₂ n +
      if HorizMeetStep coordX (ω₁ n, ω₂ n) (ω₁ (n + 1), ω₂ (n + 1)) then 1 else 0

@[simp]
theorem horizMeetCount_zero {S : Type*} (coordX : S → ℤ) (ω₁ ω₂ : ℕ → S) :
    horizMeetCount coordX ω₁ ω₂ 0 = 0 := rfl

theorem horizMeetCount_succ {S : Type*} (coordX : S → ℤ) (ω₁ ω₂ : ℕ → S) (n : ℕ) :
    horizMeetCount coordX ω₁ ω₂ (n + 1) =
      horizMeetCount coordX ω₁ ω₂ n +
        if HorizMeetStep coordX (ω₁ n, ω₂ n) (ω₁ (n + 1), ω₂ (n + 1)) then 1 else 0 := rfl

theorem horizMeetCount_mono {S : Type*} (coordX : S → ℤ) (ω₁ ω₂ : ℕ → S) :
    Monotone (horizMeetCount coordX ω₁ ω₂) := by
  intro m n hmn
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih => exact ih.trans (Nat.le_add_right _ _)

private lemma one_add_hittingAfter_pair_le_iff {S : Type*} (A : Set ((S × S) × (S × S)))
    (k n : ℕ) (p : ℕ → S × S) :
    1 + hittingAfter (fun j q ↦ (q j, q (j + 1))) A k p ≤ (n : WithTop ℕ) ↔
      ∃ j, k ≤ j ∧ j + 1 ≤ n ∧ (p j, p (j + 1)) ∈ A := by
  cases n with
  | zero =>
    constructor
    · intro h
      cases hhit : hittingAfter (fun j q ↦ (q j, q (j + 1))) A k p with
      | top => simp [hhit] at h
      | coe m =>
        rw [hhit] at h
        have hm : 1 + m ≤ 0 := Nat.cast_le.mp h
        omega
    · rintro ⟨j, _, hj, _⟩; omega
  | succ m =>
    have h1 : (1 + hittingAfter (fun j q ↦ (q j, q (j + 1))) A k p ≤ ((m + 1 : ℕ) : WithTop ℕ)) ↔
        hittingAfter (fun j q ↦ (q j, q (j + 1))) A k p ≤ WithTop.some m := by
      cases hhit : hittingAfter (fun j q ↦ (q j, q (j + 1))) A k p with
      | top => simp
      | coe r =>
        have hadd : (1 : WithTop ℕ) + WithTop.some r = WithTop.some (1 + r) := rfl
        have hsucc : ((m + 1 : ℕ) : WithTop ℕ) = WithTop.some (m + 1) := rfl
        rw [hadd, hsucc, WithTop.coe_le_coe, WithTop.coe_le_coe]
        omega
    rw [h1]
    simpa only [Set.mem_Icc, and_assoc] using
      (hittingAfter_le_iff (i := m) (ω := p)
        (u := fun j (q : ℕ → S × S) ↦ (q j, q (j + 1))) (s := A) (n := k)).trans
      ⟨fun ⟨j, ⟨hkj, hjm⟩, hjA⟩ ↦ ⟨j, hkj, by omega, hjA⟩,
        fun ⟨j, hkj, hjm, hjA⟩ ↦ ⟨j, ⟨hkj, by omega⟩, hjA⟩⟩

private lemma one_add_hittingAfter_pair_eq_iff {S : Type*} (A : Set ((S × S) × (S × S)))
    (k n : ℕ) (p : ℕ → S × S) :
    1 + hittingAfter (fun j q ↦ (q j, q (j + 1))) A k p = (n : WithTop ℕ) ↔
      ∃ j, n = j + 1 ∧ k ≤ j ∧ (p j, p (j + 1)) ∈ A ∧
        ∀ r, k ≤ r → r < j → (p r, p (r + 1)) ∉ A := by
  constructor
  · intro heq
    have hle : 1 + hittingAfter (fun j q ↦ (q j, q (j + 1))) A k p ≤ (n : WithTop ℕ) := heq.le
    obtain ⟨j, hkj, hjn, hjA⟩ := (one_add_hittingAfter_pair_le_iff A k n p).mp hle
    have hle2 : 1 + hittingAfter (fun j q ↦ (q j, q (j + 1))) A k p ≤
        ((j + 1 : ℕ) : WithTop ℕ) :=
      (one_add_hittingAfter_pair_le_iff A k (j + 1) p).mpr ⟨j, hkj, le_rfl, hjA⟩
    have hnj : n = j + 1 := by
      have : n ≤ j + 1 := Nat.cast_le.mp (heq ▸ hle2)
      omega
    refine ⟨j, hnj, hkj, hjA, fun r hkr hrj hrA ↦ ?_⟩
    have hle3 : 1 + hittingAfter (fun j q ↦ (q j, q (j + 1))) A k p ≤
        ((r + 1 : ℕ) : WithTop ℕ) :=
      (one_add_hittingAfter_pair_le_iff A k (r + 1) p).mpr ⟨r, hkr, le_rfl, hrA⟩
    have hnr : n ≤ r + 1 := Nat.cast_le.mp (heq ▸ hle3)
    omega
  · rintro ⟨j, rfl, hkj, hjA, hmin⟩
    apply le_antisymm
    · exact (one_add_hittingAfter_pair_le_iff A k (j + 1) p).mpr ⟨j, hkj, le_rfl, hjA⟩
    · by_contra! hlt
      cases hhit : hittingAfter (fun i q ↦ (q i, q (i + 1))) A k p with
      | top => simp [hhit] at hlt
      | coe r =>
        have hadd : (1 : WithTop ℕ) + WithTop.some r = WithTop.some (1 + r) := rfl
        have hsucc : ((j + 1 : ℕ) : WithTop ℕ) = WithTop.some (j + 1) := rfl
        have hrj : r < j := by
          have : 1 + r < j + 1 := WithTop.coe_lt_coe.mp (hadd ▸ hsucc ▸ hhit ▸ hlt)
          exact Nat.lt_of_succ_lt_succ (by simpa [Nat.add_comm] using this)
        have hle : 1 + hittingAfter (fun i q ↦ (q i, q (i + 1))) A k p ≤ (j : WithTop ℕ) := by
          have h1r : 1 + r ≤ j := by omega
          rw [hhit]
          exact Nat.cast_le.mpr h1r
        obtain ⟨q, hkq, hqj, hqA⟩ := (one_add_hittingAfter_pair_le_iff A k j p).mp hle
        exact hmin q hkq hqj hqA

private lemma horizMeetCount_eq_of_horizMeetTime_eq {S : Type*} (coordX : S → ℤ)
    (ω₁ ω₂ : ℕ → S) {m k : ℕ} (hk : horizMeetTime coordX m ω₁ ω₂ = (k : WithTop ℕ)) :
    horizMeetCount coordX ω₁ ω₂ k = m := by
  induction m generalizing k with
  | zero =>
    rw [horizMeetTime_zero] at hk
    have hk0 : k = 0 := Nat.cast_inj.mp hk.symm
    subst hk0
    rfl
  | succ m ih =>
    dsimp [horizMeetTime] at hk
    cases hm : horizMeetTime coordX m ω₁ ω₂ with
    | top => simp [hm] at hk
    | coe k₀ =>
      rw [hm] at hk
      obtain ⟨j, rfl, hkj, hjA, hmin⟩ :=
        (one_add_hittingAfter_pair_eq_iff _ k₀ k (fun i ↦ (ω₁ i, ω₂ i))).mp hk
      change HorizMeetStep coordX (ω₁ j, ω₂ j) (ω₁ (j + 1), ω₂ (j + 1)) at hjA
      have hc₀ := ih hm
      have hconst : ∀ r, k₀ ≤ r → r ≤ j →
          horizMeetCount coordX ω₁ ω₂ r = horizMeetCount coordX ω₁ ω₂ k₀ := by
        intro r hkr hrj
        induction r with
        | zero =>
          have : k₀ = 0 := by omega
          subst this; rfl
        | succ r ihr =>
          rcases eq_or_lt_of_le hkr with rfl | hlt
          · rfl
          · have hnot : ¬ HorizMeetStep coordX (ω₁ r, ω₂ r) (ω₁ (r + 1), ω₂ (r + 1)) :=
              hmin r (by omega) (by omega)
            rw [horizMeetCount_succ, ite_eq_right hnot, add_zero]
            exact ihr (by omega) (by omega)
      rw [horizMeetCount_succ, ite_eq_left hjA, hconst j hkj le_rfl, hc₀]

/-- `τ_m ≤ n` holds iff at least `m` horizontal meeting steps have occurred by time `n`. -/
theorem horizMeetTime_le_iff_le_horizMeetCount {S : Type*} (coordX : S → ℤ)
    (ω₁ ω₂ : ℕ → S) (m n : ℕ) :
    horizMeetTime coordX m ω₁ ω₂ ≤ (n : WithTop ℕ) ↔ m ≤ horizMeetCount coordX ω₁ ω₂ n := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    dsimp [horizMeetTime]
    cases hm : horizMeetTime coordX m ω₁ ω₂ with
    | top =>
      have hnot_le : ¬ ((⊤ : WithTop ℕ) ≤ (n : WithTop ℕ)) := by simp
      rw [iff_false_left hnot_le]
      intro hle
      have hle' : horizMeetTime coordX m ω₁ ω₂ ≤ (n : WithTop ℕ) :=
        (ih n).mpr ((Nat.le_succ m).trans hle)
      simp [hm] at hle'
    | coe k₀ =>
      rw [one_add_hittingAfter_pair_le_iff]
      constructor
      · rintro ⟨j, hkj, hjn, hjA⟩
        change HorizMeetStep coordX (ω₁ j, ω₂ j) (ω₁ (j + 1), ω₂ (j + 1)) at hjA
        have hc₀ := horizMeetCount_eq_of_horizMeetTime_eq coordX ω₁ ω₂ hm
        have hj_count : m + 1 ≤ horizMeetCount coordX ω₁ ω₂ (j + 1) := by
          rw [horizMeetCount_succ, ite_eq_left hjA]
          exact Nat.add_le_add_right (hc₀ ▸ horizMeetCount_mono coordX ω₁ ω₂ hkj) 1
        exact hj_count.trans (horizMeetCount_mono coordX ω₁ ω₂ hjn)
      · intro hmn
        have hk₀ : k₀ ≤ n := Nat.cast_le.mp (hm ▸ (ih n).mpr ((Nat.le_succ m).trans hmn))
        have hc₀ := horizMeetCount_eq_of_horizMeetTime_eq coordX ω₁ ω₂ hm
        by_contra! hnone
        have hconst : ∀ r, k₀ ≤ r → r ≤ n →
            horizMeetCount coordX ω₁ ω₂ r = horizMeetCount coordX ω₁ ω₂ k₀ := by
          intro r hkr hrn
          induction r with
          | zero =>
            have : k₀ = 0 := by omega
            subst this; rfl
          | succ r ihr =>
            rcases eq_or_lt_of_le hkr with rfl | hlt
            · rfl
            · have hnot : ¬ HorizMeetStep coordX (ω₁ r, ω₂ r) (ω₁ (r + 1), ω₂ (r + 1)) :=
                fun hstep ↦ hnone r (by omega) hrn hstep
              rw [horizMeetCount_succ, ite_eq_right hnot, add_zero]
              exact ihr (by omega) (by omega)
        have hcontr := hconst n hk₀ le_rfl
        omega

/-- Characterization of `exitTime coordX n ω ≤ m` for `n ≥ 1`. -/
theorem exitTime_le_iff {S : Type*} (coordX : S → ℤ) {n : ℕ} (hn : 1 ≤ n)
    (ω : ℕ → S) (m : ℕ) :
    exitTime coordX n ω ≤ (m : WithTop ℕ) ↔ ∃ j ≤ m, n ≤ (coordX (ω j)).natAbs := by
  have hn0 : n ≠ 0 := by omega
  have hm : (m : WithTop ℕ) = WithTop.some m := rfl
  rw [exitTime_def, ite_eq_right hn0, hm]
  simpa only [Set.mem_Icc, Nat.zero_le, true_and, Set.mem_ofPred_eq] using
    (hittingAfter_le_iff (i := m) (ω := ω)
      (u := fun k (w : ℕ → S) ↦ w k) (s := {u | n ≤ (coordX u).natAbs}) (n := 0))

/-- Characterization of `exitTime coordX n ω = m` for `n ≥ 1`. -/
theorem exitTime_eq_iff {S : Type*} (coordX : S → ℤ) {n : ℕ} (hn : 1 ≤ n)
    (ω : ℕ → S) (m : ℕ) :
    exitTime coordX n ω = (m : WithTop ℕ) ↔
      n ≤ (coordX (ω m)).natAbs ∧ ∀ j < m, (coordX (ω j)).natAbs < n := by
  constructor
  · intro heq
    obtain ⟨j, hjm, hjge⟩ := (exitTime_le_iff coordX hn ω m).mp heq.le
    have hmj : m ≤ j := Nat.cast_le.mp (heq ▸ (exitTime_le_iff coordX hn ω j).mpr ⟨j, le_rfl, hjge⟩)
    have heqm : j = m := by omega
    refine ⟨heqm ▸ hjge, fun r hrm ↦ ?_⟩
    by_contra! hrge
    have hle : m ≤ r := Nat.cast_le.mp (heq ▸ (exitTime_le_iff coordX hn ω r).mpr ⟨r, le_rfl, hrge⟩)
    omega
  · rintro ⟨hmge, hlt⟩
    apply le_antisymm
    · exact (exitTime_le_iff coordX hn ω m).mpr ⟨m, le_rfl, hmge⟩
    · by_contra! hlt_top
      cases hex : exitTime coordX n ω with
      | top => simp [hex] at hlt_top
      | coe r =>
        have hrm : r < m := Nat.cast_lt.mp (hex ▸ hlt_top)
        obtain ⟨j, hjr, hjge⟩ := (exitTime_le_iff coordX hn ω r).mp hex.le
        exact absurd hjge (not_le.mpr (hlt j (by omega)))

end Definitions

/-! ### 2. Explicit Neighbor-Sum Formulas on `combGraph` and `halfCombGraph` -/

section NeighborSums

private lemma int_natAbs_sub_eq_one_iff (a b : ℤ) :
    (a - b).natAbs = 1 ↔ b = a + 1 ∨ b = a - 1 := by
  rw [Int.natAbs_eq_iff]
  omega

private lemma comb_neighborFinset_base_zero {f : ℤ → ℕ} {u : CombVertex f}
    (hy : u.1.2 = 0) (hf : f u.1.1 = 0) :
    (combGraph f).neighborFinset u =
      {⟨(u.1.1 + 1, 0), by simp, by simp⟩, ⟨(u.1.1 - 1, 0), by simp, by simp⟩} := by
  obtain ⟨⟨ux, uy⟩, hu1, hu2⟩ := u
  dsimp at hy hf hu1 hu2
  subst hy
  ext ⟨⟨vx, vy⟩, hv1, hv2⟩
  dsimp at hv1 hv2
  rw [mem_neighborFinset, combGraph_adj, int_natAbs_sub_eq_one_iff, int_natAbs_sub_eq_one_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨_, rfl, h⟩) <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr ⟨trivial, rfl, Or.inl rfl⟩
    · exact Or.inr ⟨trivial, rfl, Or.inr rfl⟩

private lemma comb_neighborFinset_base_pos {f : ℤ → ℕ} {u : CombVertex f}
    (hy : u.1.2 = 0) (hf : 1 ≤ f u.1.1) :
    (combGraph f).neighborFinset u =
      {⟨(u.1.1 + 1, 0), by simp, by simp⟩,
       ⟨(u.1.1 - 1, 0), by simp, by simp⟩,
       ⟨(u.1.1, 1), by dsimp; omega, by dsimp; omega⟩,
       ⟨(u.1.1, -1), by dsimp; omega, by dsimp; omega⟩} := by
  obtain ⟨⟨ux, uy⟩, hu1, hu2⟩ := u
  dsimp at hy hf hu1 hu2
  subst hy
  ext ⟨⟨vx, vy⟩, hv1, hv2⟩
  dsimp at hv1 hv2
  rw [mem_neighborFinset, combGraph_adj, int_natAbs_sub_eq_one_iff, int_natAbs_sub_eq_one_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨_, rfl, h⟩) <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr ⟨trivial, rfl, Or.inl rfl⟩
    · exact Or.inr ⟨trivial, rfl, Or.inr rfl⟩
    · exact Or.inl ⟨rfl, Or.inl (by ring)⟩
    · exact Or.inl ⟨rfl, Or.inr (by ring)⟩

private lemma comb_neighborFinset_tooth_pos_lt {f : ℤ → ℕ} {u : CombVertex f}
    (hy : 0 < u.1.2) (hlt : u.1.2 < (f u.1.1 : ℤ)) :
    (combGraph f).neighborFinset u =
      {⟨(u.1.1, u.1.2 + 1), by dsimp; omega, by dsimp; omega⟩,
       ⟨(u.1.1, u.1.2 - 1), by dsimp; omega, by dsimp; omega⟩} := by
  obtain ⟨⟨ux, uy⟩, hu1, hu2⟩ := u
  dsimp at hy hlt hu1 hu2
  ext ⟨⟨vx, vy⟩, hv1, hv2⟩
  dsimp at hv1 hv2
  rw [mem_neighborFinset, combGraph_adj, int_natAbs_sub_eq_one_iff, int_natAbs_sub_eq_one_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨_, _⟩) <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr rfl⟩

private lemma comb_neighborFinset_tooth_pos_top {f : ℤ → ℕ} {u : CombVertex f}
    (hy : 0 < u.1.2) (htop : u.1.2 = (f u.1.1 : ℤ)) :
    (combGraph f).neighborFinset u =
      {⟨(u.1.1, u.1.2 - 1), by dsimp; omega, by dsimp; omega⟩} := by
  obtain ⟨⟨ux, uy⟩, hu1, hu2⟩ := u
  dsimp at hy htop hu1 hu2
  ext ⟨⟨vx, vy⟩, hv1, hv2⟩
  dsimp at hv1 hv2
  rw [mem_neighborFinset, combGraph_adj, int_natAbs_sub_eq_one_iff, int_natAbs_sub_eq_one_iff]
  simp only [Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨_, _⟩) <;> omega
  · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, Or.inr rfl⟩

private lemma comb_neighborFinset_tooth_neg_gt {f : ℤ → ℕ} {u : CombVertex f}
    (hy : u.1.2 < 0) (hgt : -(f u.1.1 : ℤ) < u.1.2) :
    (combGraph f).neighborFinset u =
      {⟨(u.1.1, u.1.2 + 1), by dsimp; omega, by dsimp; omega⟩,
       ⟨(u.1.1, u.1.2 - 1), by dsimp; omega, by dsimp; omega⟩} := by
  obtain ⟨⟨ux, uy⟩, hu1, hu2⟩ := u
  dsimp at hy hgt hu1 hu2
  ext ⟨⟨vx, vy⟩, hv1, hv2⟩
  dsimp at hv1 hv2
  rw [mem_neighborFinset, combGraph_adj, int_natAbs_sub_eq_one_iff, int_natAbs_sub_eq_one_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨_, _⟩) <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr rfl⟩

private lemma comb_neighborFinset_tooth_neg_bot {f : ℤ → ℕ} {u : CombVertex f}
    (hy : u.1.2 < 0) (hbot : u.1.2 = -(f u.1.1 : ℤ)) :
    (combGraph f).neighborFinset u =
      {⟨(u.1.1, u.1.2 + 1), by dsimp; omega, by dsimp; omega⟩} := by
  obtain ⟨⟨ux, uy⟩, hu1, hu2⟩ := u
  dsimp at hy hbot hu1 hu2
  ext ⟨⟨vx, vy⟩, hv1, hv2⟩
  dsimp at hv1 hv2
  rw [mem_neighborFinset, combGraph_adj, int_natAbs_sub_eq_one_iff, int_natAbs_sub_eq_one_iff]
  simp only [Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨_, _⟩) <;> omega
  · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, Or.inl rfl⟩

/-- Exact neighbor-average formula for `(combGraph f).srwMatrix` at any vertex `u`. -/
theorem sum_srwMatrix_combGraph {f : ℤ → ℕ} (φ : CombVertex f → ℝ) (u : CombVertex f) :
    ∑ v ∈ (combGraph f).neighborFinset u, (combGraph f).srwMatrix u v * φ v =
      if hy0 : u.1.2 = 0 then
        if hf : 1 ≤ f u.1.1 then
          (1 / 4 : ℝ) * (φ ⟨(u.1.1 + 1, 0), by simp, by simp⟩ +
            φ ⟨(u.1.1 - 1, 0), by simp, by simp⟩ +
            φ ⟨(u.1.1, 1), by dsimp; omega, by dsimp; omega⟩ +
            φ ⟨(u.1.1, -1), by dsimp; omega, by dsimp; omega⟩)
        else
          (1 / 2 : ℝ) * (φ ⟨(u.1.1 + 1, 0), by simp, by simp⟩ +
            φ ⟨(u.1.1 - 1, 0), by simp, by simp⟩)
      else if hypos : 0 < u.1.2 then
        if hlt : u.1.2 < (f u.1.1 : ℤ) then
          (1 / 2 : ℝ) * (φ ⟨(u.1.1, u.1.2 + 1), by dsimp; omega, by dsimp; omega⟩ +
            φ ⟨(u.1.1, u.1.2 - 1), by dsimp; omega, by dsimp; omega⟩)
        else
          φ ⟨(u.1.1, u.1.2 - 1), by dsimp; omega, by dsimp; have := u.2.2; omega⟩
      else
        if hgt : -(f u.1.1 : ℤ) < u.1.2 then
          (1 / 2 : ℝ) * (φ ⟨(u.1.1, u.1.2 + 1), by dsimp; omega, by dsimp; omega⟩ +
            φ ⟨(u.1.1, u.1.2 - 1), by dsimp; omega, by dsimp; omega⟩)
        else
          φ ⟨(u.1.1, u.1.2 + 1), by dsimp; have := u.2.1; omega, by dsimp; omega⟩ := by
  have hsum : ∑ v ∈ (combGraph f).neighborFinset u, (combGraph f).srwMatrix u v * φ v =
      ((combGraph f).degree u : ℝ)⁻¹ * ∑ v ∈ (combGraph f).neighborFinset u, φ v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [(combGraph f).srwMatrix_of_adj ((mem_neighborFinset _ u v).mp hv)]
  rw [hsum, ← card_neighborFinset_eq_degree]
  by_cases hy : u.1.2 = 0
  · rw [dite_eq_left hy]
    by_cases hf : 1 ≤ f u.1.1
    · rw [dite_eq_left hf, comb_neighborFinset_base_pos hy hf]
      have hne12 : (⟨(u.1.1 + 1, 0), by simp, by simp⟩ : CombVertex f) ∉
          ({⟨(u.1.1 - 1, 0), by simp, by simp⟩,
            ⟨(u.1.1, 1), by dsimp; omega, by dsimp; omega⟩,
            ⟨(u.1.1, -1), by dsimp; omega, by dsimp; omega⟩} : Finset (CombVertex f)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]; omega
      have hne23 : (⟨(u.1.1 - 1, 0), by simp, by simp⟩ : CombVertex f) ∉
          ({⟨(u.1.1, 1), by dsimp; omega, by dsimp; omega⟩,
            ⟨(u.1.1, -1), by dsimp; omega, by dsimp; omega⟩} : Finset (CombVertex f)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]; omega
      have hne34 : (⟨(u.1.1, 1), by dsimp; omega, by dsimp; omega⟩ : CombVertex f) ∉
          ({⟨(u.1.1, -1), by dsimp; omega, by dsimp; omega⟩} : Finset (CombVertex f)) := by
        simp only [Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]; omega
      rw [Finset.card_insert_of_notMem hne12, Finset.card_insert_of_notMem hne23,
        Finset.card_insert_of_notMem hne34, Finset.card_singleton,
        Finset.sum_insert hne12, Finset.sum_insert hne23, Finset.sum_insert hne34,
        Finset.sum_singleton]
      norm_num; ring
    · have hf0 : f u.1.1 = 0 := by omega
      rw [dite_eq_right hf, comb_neighborFinset_base_zero hy hf0]
      have hne : (⟨(u.1.1 + 1, 0), by simp, by simp⟩ : CombVertex f) ∉
          ({⟨(u.1.1 - 1, 0), by simp, by simp⟩} : Finset (CombVertex f)) := by
        simp only [Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]; omega
      rw [Finset.card_insert_of_notMem hne, Finset.card_singleton,
        Finset.sum_insert hne, Finset.sum_singleton]
      norm_num
  · rw [dite_eq_right hy]
    by_cases hypos : 0 < u.1.2
    · rw [dite_eq_left hypos]
      by_cases hlt : u.1.2 < (f u.1.1 : ℤ)
      · rw [dite_eq_left hlt, comb_neighborFinset_tooth_pos_lt hypos hlt]
        have hne : (⟨(u.1.1, u.1.2 + 1), by dsimp; omega, by dsimp; omega⟩ : CombVertex f) ∉
            ({⟨(u.1.1, u.1.2 - 1), by dsimp; omega, by dsimp; omega⟩} : Finset (CombVertex f)) := by
          simp only [Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]; omega
        rw [Finset.card_insert_of_notMem hne, Finset.card_singleton,
          Finset.sum_insert hne, Finset.sum_singleton]
        norm_num
      · have htop : u.1.2 = (f u.1.1 : ℤ) := by have := u.2.2; omega
        rw [dite_eq_right hlt, comb_neighborFinset_tooth_pos_top hypos htop]
        simp
    · rw [dite_eq_right hypos]
      have hyneg : u.1.2 < 0 := by omega
      by_cases hgt : -(f u.1.1 : ℤ) < u.1.2
      · rw [dite_eq_left hgt, comb_neighborFinset_tooth_neg_gt hyneg hgt]
        have hne : (⟨(u.1.1, u.1.2 + 1), by dsimp; omega, by dsimp; omega⟩ : CombVertex f) ∉
            ({⟨(u.1.1, u.1.2 - 1), by dsimp; omega, by dsimp; omega⟩} : Finset (CombVertex f)) := by
          simp only [Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]; omega
        rw [Finset.card_insert_of_notMem hne, Finset.card_singleton,
          Finset.sum_insert hne, Finset.sum_singleton]
        norm_num
      · have hbot : u.1.2 = -(f u.1.1 : ℤ) := by have := u.2.1; omega
        rw [dite_eq_right hgt, comb_neighborFinset_tooth_neg_bot hyneg hbot]
        simp

private lemma halfComb_neighborFinset_origin_zero {f : ℕ → ℕ} {u : HalfCombVertex f}
    (hx : u.1.1 = 0) (hy : u.1.2 = 0) (hf : f 0 = 0) :
    (halfCombGraph f).neighborFinset u = {⟨(1, 0), Nat.zero_le _⟩} := by
  obtain ⟨⟨ux, uy⟩, hu⟩ := u
  dsimp at hx hy hf hu
  subst hx hy
  ext ⟨⟨vx, vy⟩, hv⟩
  dsimp at hv
  rw [mem_neighborFinset, halfCombGraph_adj]
  simp only [Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨_, _, h⟩) <;> omega
  · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨trivial, rfl, Or.inl rfl⟩

private lemma halfComb_neighborFinset_eq_of_iff {f : ℕ → ℕ} {u : HalfCombVertex f}
    {s : Finset (HalfCombVertex f)}
    (h : ∀ v : HalfCombVertex f,
      ((u.1.1 = v.1.1 ∧ (u.1.2 + 1 = v.1.2 ∨ v.1.2 + 1 = u.1.2)) ∨
        (u.1.2 = 0 ∧ v.1.2 = 0 ∧ (u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1))) ↔ v ∈ s) :
    (halfCombGraph f).neighborFinset u = s := by
  ext v
  rw [mem_neighborFinset, halfCombGraph_adj]
  exact h v

private lemma halfComb_neighborFinset_origin_pos {f : ℕ → ℕ} {u : HalfCombVertex f}
    (hx : u.1.1 = 0) (hy : u.1.2 = 0) (hf : 1 ≤ f 0) :
    (halfCombGraph f).neighborFinset u =
      {⟨(1, 0), Nat.zero_le _⟩, ⟨(0, 1), hf⟩} := by
  refine halfComb_neighborFinset_eq_of_iff fun v ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨_, h2, h1⟩) <;> omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨hy, h2, Or.inl (by omega)⟩
    · exact Or.inl ⟨by omega, Or.inl (by omega)⟩

private lemma halfComb_neighborFinset_base_pos_zero {f : ℕ → ℕ} {u : HalfCombVertex f}
    (hx : 1 ≤ u.1.1) (hy : u.1.2 = 0) (hf : f u.1.1 = 0) :
    (halfCombGraph f).neighborFinset u =
      {⟨(u.1.1 + 1, 0), Nat.zero_le _⟩, ⟨(u.1.1 - 1, 0), Nat.zero_le _⟩} := by
  refine halfComb_neighborFinset_eq_of_iff fun v ↦ ?_
  have hv := v.2
  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨_, h2, h1⟩)
    · rw [← h1] at hv; omega
    · omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨hy, h2, Or.inl (by omega)⟩
    · exact Or.inr ⟨hy, h2, Or.inr (by omega)⟩

private lemma halfComb_neighborFinset_base_pos_pos {f : ℕ → ℕ} {u : HalfCombVertex f}
    (hx : 1 ≤ u.1.1) (hy : u.1.2 = 0) (hf : 1 ≤ f u.1.1) :
    (halfCombGraph f).neighborFinset u =
      {⟨(u.1.1 + 1, 0), Nat.zero_le _⟩,
       ⟨(u.1.1 - 1, 0), Nat.zero_le _⟩,
       ⟨(u.1.1, 1), hf⟩} := by
  refine halfComb_neighborFinset_eq_of_iff fun v ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨_, h2, h1⟩) <;> omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨hy, h2, Or.inl (by omega)⟩
    · exact Or.inr ⟨hy, h2, Or.inr (by omega)⟩
    · exact Or.inl ⟨by omega, Or.inl (by omega)⟩

private lemma halfComb_neighborFinset_tooth_lt {f : ℕ → ℕ} {u : HalfCombVertex f}
    (hy : 1 ≤ u.1.2) (hlt : u.1.2 < f u.1.1) :
    (halfCombGraph f).neighborFinset u =
      {⟨(u.1.1, u.1.2 + 1), by dsimp; exact hlt⟩,
       ⟨(u.1.1, u.1.2 - 1), by dsimp; have := u.2; omega⟩} := by
  obtain ⟨⟨ux, uy⟩, hu⟩ := u
  dsimp at hy hlt hu
  ext ⟨⟨vx, vy⟩, hv⟩
  dsimp at hv
  rw [mem_neighborFinset, halfCombGraph_adj]
  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨_, _, h⟩) <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr (by omega)⟩

private lemma halfComb_neighborFinset_tooth_top {f : ℕ → ℕ} {u : HalfCombVertex f}
    (hy : 1 ≤ u.1.2) (htop : u.1.2 = f u.1.1) :
    (halfCombGraph f).neighborFinset u =
      {⟨(u.1.1, u.1.2 - 1), by dsimp; have := u.2; omega⟩} := by
  obtain ⟨⟨ux, uy⟩, hu⟩ := u
  dsimp at hy htop hu
  ext ⟨⟨vx, vy⟩, hv⟩
  dsimp at hv
  rw [mem_neighborFinset, halfCombGraph_adj]
  simp only [Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨_, _, h⟩) <;> omega
  · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, Or.inr (by omega)⟩

/-- Exact neighbor-average formula for `(halfCombGraph f).srwMatrix` at any vertex `u`. -/
theorem sum_srwMatrix_halfCombGraph {f : ℕ → ℕ} (φ : HalfCombVertex f → ℝ) (u : HalfCombVertex f) :
    ∑ v ∈ (halfCombGraph f).neighborFinset u, (halfCombGraph f).srwMatrix u v * φ v =
      if u.1.2 = 0 then
        if u.1.1 = 0 then
          if hf : 1 ≤ f 0 then
            (1 / 2 : ℝ) * (φ ⟨(1, 0), Nat.zero_le _⟩ + φ ⟨(0, 1), hf⟩)
          else
            φ ⟨(1, 0), Nat.zero_le _⟩
        else
          if hf : 1 ≤ f u.1.1 then
            (1 / 3 : ℝ) * (φ ⟨(u.1.1 + 1, 0), Nat.zero_le _⟩ +
              φ ⟨(u.1.1 - 1, 0), Nat.zero_le _⟩ + φ ⟨(u.1.1, 1), hf⟩)
          else
            (1 / 2 : ℝ) * (φ ⟨(u.1.1 + 1, 0), Nat.zero_le _⟩ +
              φ ⟨(u.1.1 - 1, 0), Nat.zero_le _⟩)
      else
        if hlt : u.1.2 < f u.1.1 then
          (1 / 2 : ℝ) * (φ ⟨(u.1.1, u.1.2 + 1), hlt⟩ +
            φ ⟨(u.1.1, u.1.2 - 1), by dsimp; have := u.2; omega⟩)
        else
          φ ⟨(u.1.1, u.1.2 - 1), by dsimp; have := u.2; omega⟩ := by
  have hsum : ∑ v ∈ (halfCombGraph f).neighborFinset u, (halfCombGraph f).srwMatrix u v * φ v =
      ((halfCombGraph f).degree u : ℝ)⁻¹ * ∑ v ∈ (halfCombGraph f).neighborFinset u, φ v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [(halfCombGraph f).srwMatrix_of_adj ((mem_neighborFinset _ u v).mp hv)]
  rw [hsum, ← card_neighborFinset_eq_degree]
  by_cases hy : u.1.2 = 0
  · rw [ite_eq_left hy]
    by_cases hx : u.1.1 = 0
    · rw [ite_eq_left hx]
      by_cases hf : 1 ≤ f 0
      · rw [dite_eq_left hf, halfComb_neighborFinset_origin_pos hx hy hf]
        have hne : (⟨(1, 0), Nat.zero_le _⟩ : HalfCombVertex f) ∉
            ({⟨(0, 1), hf⟩} : Finset (HalfCombVertex f)) := by
          simp only [Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]; omega
        rw [Finset.card_insert_of_notMem hne, Finset.card_singleton,
          Finset.sum_insert hne, Finset.sum_singleton]
        norm_num
      · have hf0 : f 0 = 0 := by omega
        rw [dite_eq_right hf, halfComb_neighborFinset_origin_zero hx hy hf0]
        simp
    · have hxpos : 1 ≤ u.1.1 := by omega
      rw [ite_eq_right hx]
      by_cases hf : 1 ≤ f u.1.1
      · rw [dite_eq_left hf, halfComb_neighborFinset_base_pos_pos hxpos hy hf]
        have hne12 : (⟨(u.1.1 + 1, 0), Nat.zero_le _⟩ : HalfCombVertex f) ∉
            ({⟨(u.1.1 - 1, 0), Nat.zero_le _⟩, ⟨(u.1.1, 1), hf⟩} : Finset (HalfCombVertex f)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]; omega
        have hne23 : (⟨(u.1.1 - 1, 0), Nat.zero_le _⟩ : HalfCombVertex f) ∉
            ({⟨(u.1.1, 1), hf⟩} : Finset (HalfCombVertex f)) := by
          simp only [Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]; omega
        rw [Finset.card_insert_of_notMem hne12, Finset.card_insert_of_notMem hne23,
          Finset.card_singleton, Finset.sum_insert hne12, Finset.sum_insert hne23,
          Finset.sum_singleton]
        norm_num; ring
      · have hf0 : f u.1.1 = 0 := by omega
        rw [dite_eq_right hf, halfComb_neighborFinset_base_pos_zero hxpos hy hf0]
        have hne : (⟨(u.1.1 + 1, 0), Nat.zero_le _⟩ : HalfCombVertex f) ∉
            ({⟨(u.1.1 - 1, 0), Nat.zero_le _⟩} : Finset (HalfCombVertex f)) := by
          simp only [Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]; omega
        rw [Finset.card_insert_of_notMem hne, Finset.card_singleton,
          Finset.sum_insert hne, Finset.sum_singleton]
        norm_num
  · have hypos : 1 ≤ u.1.2 := by omega
    rw [ite_eq_right hy]
    by_cases hlt : u.1.2 < f u.1.1
    · rw [dite_eq_left hlt, halfComb_neighborFinset_tooth_lt hypos hlt]
      have hne : (⟨(u.1.1, u.1.2 + 1), hlt⟩ : HalfCombVertex f) ∉
          ({⟨(u.1.1, u.1.2 - 1), by dsimp; have := u.2; omega⟩} :
            Finset (HalfCombVertex f)) := by
        simp only [Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]; omega
      rw [Finset.card_insert_of_notMem hne, Finset.card_singleton,
        Finset.sum_insert hne, Finset.sum_singleton]
      norm_num
    · have htop : u.1.2 = f u.1.1 := by have := u.2; omega
      rw [dite_eq_right hlt, halfComb_neighborFinset_tooth_top hypos htop]
      simp

end NeighborSums

end SimpleGraph
