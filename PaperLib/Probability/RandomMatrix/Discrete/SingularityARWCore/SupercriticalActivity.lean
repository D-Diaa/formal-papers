/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.InfiniteVolume

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# All-Dimension Supercritical Activity and Critical Density Upper Bound for ARW on `ℤ^d`

This module proves that activated random walk (ARW) on `ℤ^d` stays active almost surely for every
ergodic initial law of density strictly greater than `1`, in every dimension `d ≥ 1` and for every
sleep rate `lam : ℝ`, without appealing to Pólya recurrence. In particular,
`arwCriticalDensity d lam ≤ 1` in all dimensions `d ≥ 1`.

## References

* L. T. Rolla, V. Sidoravicius, and O. Zindy, *Universality and sharpness in absorbing-state
  phase transitions*, Ann. Henri Poincaré 20 (2019), 1823–1835.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

variable {d : ℕ}

/-! ### 1. Parallel frozen-at-`1` excess-jumping dynamics -/

/-- One synchronous step of the frozen-at-`1` excess-jumping dynamics on `ℤ^d`. -/
def excessStep (d : ℕ) (ω : ARWStack (Fin d → ℤ))
    (p : ((Fin d → ℤ) → ℕ) × ((Fin d → ℤ) → ℕ)) :
    ((Fin d → ℤ) → ℕ) × ((Fin d → ℤ) → ℕ) :=
  let odom' : (Fin d → ℤ) → ℕ := fun x ↦ p.1 x + (p.2 x - 1)
  (odom', fun x ↦ min (p.2 x) 1 +
    ∑ y ∈ latticeNeighbors d x, (stepCount ω.move y x (odom' y) - stepCount ω.move y x (p.1 y)))
/-- Definitional expansion of `excessStep`. -/
theorem excessStep_def (d : ℕ) (ω : ARWStack (Fin d → ℤ))
    (p : ((Fin d → ℤ) → ℕ) × ((Fin d → ℤ) → ℕ)) :
    excessStep d ω p = (fun x ↦ p.1 x + (p.2 x - 1), fun x ↦ min (p.2 x) 1 +
      ∑ y ∈ latticeNeighbors d x,
        (stepCount ω.move y x (p.1 y + (p.2 y - 1)) - stepCount ω.move y x (p.1 y))) := by rfl
/-- Iterated `(odom, count)` pair of the parallel frozen-at-`1` excess-jumping dynamics. -/
def excessPair (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ)) :
    ℕ → ((Fin d → ℤ) → ℕ) × ((Fin d → ℤ) → ℕ)
  | 0 => (0, η₀)
  | t + 1 => excessStep d ω (excessPair d η₀ ω t)
/-- Base case of `excessPair` at `t = 0`. -/
@[simp] theorem excessPair_zero (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ)) :
    excessPair d η₀ ω 0 = (0, η₀) := by rfl
/-- Recursive step of `excessPair` at `t + 1`. -/
@[simp] theorem excessPair_succ (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (t : ℕ) : excessPair d η₀ ω (t + 1) = excessStep d ω (excessPair d η₀ ω t) := by rfl
/-- Cumulative number of moves fired from site `x` up to time `t` in the excess-jumping dynamics. -/
def excessOdom (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (t : ℕ) (x : Fin d → ℤ) : ℕ := (excessPair d η₀ ω t).1 x
/-- Particle count at site `x` at time `t` in the excess-jumping dynamics. -/
def excessCount (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (t : ℕ) (x : Fin d → ℤ) : ℕ := (excessPair d η₀ ω t).2 x
/-- Definitional expansion of `excessOdom`. -/
theorem excessOdom_def (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (t : ℕ) (x : Fin d → ℤ) : excessOdom d η₀ ω t x = (excessPair d η₀ ω t).1 x := by rfl
/-- Definitional expansion of `excessCount`. -/
theorem excessCount_def (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (t : ℕ) (x : Fin d → ℤ) : excessCount d η₀ ω t x = (excessPair d η₀ ω t).2 x := by rfl
/-- Initial value of `excessOdom` at `t = 0`. -/
@[simp] theorem excessOdom_zero (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (x : Fin d → ℤ) : excessOdom d η₀ ω 0 x = 0 := by rfl
/-- Initial value of `excessCount` at `t = 0`. -/
@[simp] theorem excessCount_zero (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (x : Fin d → ℤ) : excessCount d η₀ ω 0 x = η₀ x := by rfl
/-- Recursive update of `excessOdom`. -/
@[simp] theorem excessOdom_succ (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (t : ℕ) (x : Fin d → ℤ) :
    excessOdom d η₀ ω (t + 1) x = excessOdom d η₀ ω t x + (excessCount d η₀ ω t x - 1) := by rfl
/-- Recursive update of `excessCount`. -/
@[simp] theorem excessCount_succ (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (t : ℕ) (x : Fin d → ℤ) :
    excessCount d η₀ ω (t + 1) x = min (excessCount d η₀ ω t x) 1 +
      ∑ y ∈ latticeNeighbors d x, (stepCount ω.move y x (excessOdom d η₀ ω (t + 1) y) -
        stepCount ω.move y x (excessOdom d η₀ ω t y)) := by rfl
/-- `excessOdom` is monotone in time `t`. -/
theorem excessOdom_mono (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    Monotone (fun t ↦ excessOdom d η₀ ω t x) :=
  monotone_nat_of_le_succ fun _ ↦ Nat.le_add_right _ _
/-- Exact site-wise mass balance for the excess-jumping dynamics at every time `t`. -/
theorem excess_mass_balance (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (t : ℕ) (x : Fin d → ℤ) :
    η₀ x + ∑ y ∈ latticeNeighbors d x, stepCount ω.move y x (excessOdom d η₀ ω t y) =
      excessCount d η₀ ω t x + excessOdom d η₀ ω t x := by
  induction t with
  | zero => simp [stepCount_zero]
  | succ t ih =>
    have hsplit : ∑ y ∈ latticeNeighbors d x, stepCount ω.move y x (excessOdom d η₀ ω (t + 1) y) =
        (∑ y ∈ latticeNeighbors d x, stepCount ω.move y x (excessOdom d η₀ ω t y)) +
        ∑ y ∈ latticeNeighbors d x, (stepCount ω.move y x (excessOdom d η₀ ω (t + 1) y) -
          stepCount ω.move y x (excessOdom d η₀ ω t y)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hle := stepCount_mono ω.move y x (excessOdom_mono η₀ ω y (Nat.le_add_right t 1))
      dsimp only at hle; omega
    rw [hsplit, ← add_assoc, ih, excessCount_succ, excessOdom_succ]; omega
/-- `excessPair` depends only on `ω.move` and is independent of `ω.sleep`. -/
theorem excessPair_congr_move {η₀ : (Fin d → ℤ) → ℕ} {ω₁ ω₂ : ARWStack (Fin d → ℤ)}
    (h : ω₁.move = ω₂.move) (t : ℕ) : excessPair d η₀ ω₁ t = excessPair d η₀ ω₂ t := by
  induction t with | zero => rfl | succ _ ih => simp only [excessPair_succ, excessStep_def, h, ih]
private lemma stepCount_arwLatticeShift (h y z : Fin d → ℤ) (ω : ARWStack (Fin d → ℤ)) (m : ℕ) :
    stepCount (arwLatticeShift h ω).move y z m = stepCount ω.move (y + h) (z + h) m := by
  induction m with
  | zero => simp [stepCount_zero]
  | succ m ih =>
    simp only [stepCount_succ, ih, arwLatticeShift_move]
    by_cases he : ω.move (y + h) m = z + h <;> simp [he, mt sub_eq_iff_eq_add.mp]
/-- Translation equivariance of `excessOdom` and `excessCount`. -/
theorem excess_shift (h : Fin d → ℤ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (t : ℕ) (x : Fin d → ℤ) :
    excessOdom d (latticeShift h η₀) (arwLatticeShift h ω) t x = excessOdom d η₀ ω t (x + h) ∧
      excessCount d (latticeShift h η₀) (arwLatticeShift h ω) t x =
        excessCount d η₀ ω t (x + h) := by
  induction t generalizing x with
  | zero => simp [latticeShift_apply]
  | succ t ih =>
    refine ⟨by rw [excessOdom_succ, excessOdom_succ, (ih x).1, (ih x).2], ?_⟩
    rw [excessCount_succ, excessCount_succ, (ih x).2, latticeNeighbors_add,
      Finset.sum_image (fun _ _ _ _ hab ↦ add_right_cancel hab)]
    congr 1; exact Finset.sum_congr rfl fun y _ ↦ by
      rw [stepCount_arwLatticeShift, stepCount_arwLatticeShift, excessOdom_succ, excessOdom_succ,
        (ih y).1, (ih y).2]
/-- Box locality: `excessOdom` and `excessCount` on `latticeBox d R` up to time `t` depend only on
`η₀` and `ω.move` inside `latticeBox d (R + t)`. -/
theorem excess_eq_of_eq_on_box {R t : ℕ} {η₁ η₂ : (Fin d → ℤ) → ℕ}
    {ω₁ ω₂ : ARWStack (Fin d → ℤ)}
    (hη : ∀ y ∈ latticeBox d (R + t), η₁ y = η₂ y)
    (hmove : ∀ y ∈ latticeBox d (R + t), ∀ k < excessOdom d η₁ ω₁ t y, ω₁.move y k = ω₂.move y k) :
    ∀ s ≤ t, ∀ x ∈ latticeBox d (R + (t - s)),
      excessOdom d η₁ ω₁ s x = excessOdom d η₂ ω₂ s x ∧
        excessCount d η₁ ω₁ s x = excessCount d η₂ ω₂ s x := by
  have hsc {y x : Fin d → ℤ} {m : ℕ} (hm : ∀ k < m, ω₁.move y k = ω₂.move y k) :
      stepCount ω₁.move y x m = stepCount ω₂.move y x m := by
    induction m with
    | zero => simp [stepCount_zero]
    | succ m ih =>
      rw [stepCount_succ, stepCount_succ, ih fun k hk ↦ hm k (Nat.lt_succ_of_lt hk),
        hm m (Nat.lt_succ_self m)]
  intro s; induction s with
  | zero => intro _ x hx; exact ⟨rfl, hη x (by simpa using hx)⟩
  | succ s ih =>
    intro hst x hx
    have ihx := ih (Nat.le_of_succ_le hst) x
      (latticeBox_mono (M := R + (t - (s + 1))) (N := R + (t - s)) (by omega) hx)
    refine ⟨by rw [excessOdom_succ, excessOdom_succ, ihx.1, ihx.2], ?_⟩
    rw [excessCount_succ, excessCount_succ, ihx.2]; congr 1
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy_prev : y ∈ latticeBox d (R + (t - s)) := mem_latticeBox_iff.mpr <| by
      have := mem_latticeBox_iff.mp hx
      have := siteInfNorm_le_add_one_of_mem_latticeNeighbors hy; omega
    have hy_box := latticeBox_mono (M := R + (t - s)) (N := R + t) (by omega) hy_prev
    have ihy := ih (Nat.le_of_succ_le hst) y hy_prev
    have hody : excessOdom d η₁ ω₁ (s + 1) y = excessOdom d η₂ ω₂ (s + 1) y := by
      rw [excessOdom_succ, excessOdom_succ, ihy.1, ihy.2]
    rw [← hody, ← ihy.1,
      hsc fun k hk ↦ hmove y hy_box k (lt_of_lt_of_le hk (excessOdom_mono η₁ ω₁ y hst)),
      hsc fun k hk ↦ hmove y hy_box k
        (lt_of_lt_of_le hk (excessOdom_mono η₁ ω₁ y (Nat.le_of_succ_le hst)))]
private lemma sum_stepCount_sub_le (ξ : (Fin d → ℤ) → ℕ → Fin d → ℤ) (y : Fin d → ℤ)
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    ∑ x ∈ latticeNeighbors d y, (stepCount ξ y x m₂ - stepCount ξ y x m₁) ≤ m₂ - m₁ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep (x) : stepCount ξ y x (m₁ + (k + 1)) - stepCount ξ y x m₁ =
        (stepCount ξ y x (m₁ + k) - stepCount ξ y x m₁) + if ξ y (m₁ + k) = x then 1 else 0 := by
      have := stepCount_mono ξ y x (Nat.le_add_right m₁ k); rw [← add_assoc, stepCount_succ]; omega
    simp_rw [hstep, Finset.sum_add_distrib]
    have : ∑ x ∈ latticeNeighbors d y, (if ξ y (m₁ + k) = x then 1 else 0) ≤ 1 := by
      by_cases hm : ξ y (m₁ + k) ∈ latticeNeighbors d y <;> simp [hm]
    omega
private lemma excess_support_and_sum_le {R : ℕ} {η₀ : (Fin d → ℤ) → ℕ}
    (hsupp : ∀ z ∉ latticeBox d R, η₀ z = 0) (ω : ARWStack (Fin d → ℤ)) :
    ∀ s : ℕ,
      (∀ z ∉ latticeBox d (R + s), excessOdom d η₀ ω s z = 0 ∧ excessCount d η₀ ω s z = 0) ∧
      ∑ z ∈ latticeBox d (R + s), excessCount d η₀ ω s z ≤ ∑ z ∈ latticeBox d R, η₀ z := by
  intro s; induction s with
  | zero => exact ⟨fun z hz ↦ ⟨rfl, hsupp z hz⟩, by simp⟩
  | succ s ih =>
    rcases ih with ⟨hzero, hsum⟩
    have hsub := latticeBox_mono (d := d) (M := R + s) (N := R + (s + 1)) (by omega)
    refine ⟨fun z hz ↦ ?_, ?_⟩
    · have hz0 := hzero z (mt (@hsub z) hz)
      refine ⟨by simp [hz0.1, hz0.2], ?_⟩
      rw [excessCount_succ, hz0.2, min_eq_left (Nat.zero_le 1), zero_add]
      exact Finset.sum_eq_zero fun y hy ↦ by
        have hy0 := hzero y fun hy_in ↦ hz (mem_latticeBox_iff.mpr <| by
          have := mem_latticeBox_iff.mp hy_in
          have := siteInfNorm_le_add_one_of_mem_latticeNeighbors (latticeNeighbors_symm.mp hy)
          omega)
        simp [hy0.1, hy0.2]
    · simp_rw [excessCount_succ, Finset.sum_add_distrib]
      have hmin : ∑ x ∈ latticeBox d (R + (s + 1)), min (excessCount d η₀ ω s x) 1 =
          ∑ x ∈ latticeBox d (R + s), min (excessCount d η₀ ω s x) 1 :=
        (Finset.sum_subset hsub fun x _ hx ↦ by simp [(hzero x hx).2]).symm
      let f : (Fin d → ℤ) → (Fin d → ℤ) → ℕ := fun y x ↦
        stepCount ω.move y x (excessOdom d η₀ ω (s + 1) y) -
          stepCount ω.move y x (excessOdom d η₀ ω s y)
      have hswap : ∑ x ∈ latticeBox d (R + (s + 1)), ∑ y ∈ latticeNeighbors d x, f y x ≤
          ∑ y ∈ latticeBox d (R + s), (excessCount d η₀ ω s y - 1) := by
        rw [show ∑ x ∈ latticeBox d (R + (s + 1)), ∑ y ∈ latticeNeighbors d x, f y x =
            ∑ x ∈ latticeBox d (R + (s + 1)), ∑ y ∈ latticeBox d (R + s),
              if y ∈ latticeNeighbors d x then f y x else 0 from
          Finset.sum_congr rfl fun x _ ↦ by
            rw [← Finset.sum_filter]
            refine (Finset.sum_subset (fun y hy ↦ (Finset.mem_filter.mp hy).2)
              fun y hy hn ↦ ?_).symm
            have hy0 := hzero y fun h ↦ hn (Finset.mem_filter.mpr ⟨h, hy⟩); simp [f, hy0.1, hy0.2],
          Finset.sum_comm]
        refine Finset.sum_le_sum fun y hy ↦ ?_
        rw [← Finset.sum_filter, show (latticeBox d (R + (s + 1))).filter
            (fun x ↦ y ∈ latticeNeighbors d x) = latticeNeighbors d y by
          ext x; simp only [Finset.mem_filter, latticeNeighbors_symm, and_iff_right_iff_imp]
          intro hxy; rw [mem_latticeBox_iff] at hy ⊢
          have := siteInfNorm_le_add_one_of_mem_latticeNeighbors hxy; omega]
        simpa [f] using sum_stepCount_sub_le ω.move y (excessOdom_mono η₀ ω y (Nat.le_succ s))
      have htot : (∑ x ∈ latticeBox d (R + s), min (excessCount d η₀ ω s x) 1) +
          (∑ y ∈ latticeBox d (R + s), (excessCount d η₀ ω s y - 1)) =
          ∑ x ∈ latticeBox d (R + s), excessCount d η₀ ω s x := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by omega
      dsimp only [f] at hswap; omega
/-- Finite-horizon upper bound on `excessCount` when `η₀ ≤ M` everywhere. -/
theorem excessCount_le_of_bdd {M : ℕ} {η₀ : (Fin d → ℤ) → ℕ} (hη : ∀ x, η₀ x ≤ M)
    (ω : ARWStack (Fin d → ℤ)) (t : ℕ) (x : Fin d → ℤ) :
    excessCount d η₀ ω t x ≤ M * (latticeBox d t).card := by
  let η' : (Fin d → ℤ) → ℕ := fun z ↦ if z ∈ latticeBox d t then latticeShift x η₀ z else 0
  have heq := (excess_eq_of_eq_on_box (R := 0) (t := t) (η₁ := latticeShift x η₀) (η₂ := η')
    (ω₁ := arwLatticeShift x ω) (ω₂ := arwLatticeShift x ω)
    (fun y hy ↦ by rw [zero_add] at hy; simp only [η', hy, ↓reduceIte])
    (fun _ _ _ _ ↦ rfl) t le_rfl 0 (by simp)).2
  have hsh := (excess_shift x η₀ ω t 0).2; rw [zero_add] at hsh; rw [← hsh, heq]
  calc excessCount d η' (arwLatticeShift x ω) t 0
      ≤ ∑ z ∈ latticeBox d (t + t), excessCount d η' (arwLatticeShift x ω) t z :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (zero_mem_latticeBox d (t + t))
    _ ≤ ∑ z ∈ latticeBox d t, η' z :=
        (excess_support_and_sum_le (fun z hz ↦ by simp only [η', hz, ↓reduceIte])
          (arwLatticeShift x ω) t).2
    _ ≤ ∑ _z ∈ latticeBox d t, M :=
        Finset.sum_le_sum fun z hz ↦ by simp only [η', hz, ↓reduceIte]; exact hη _
    _ = M * (latticeBox d t).card := by simp [Nat.mul_comm]
/-- Finite-horizon upper bound on `excessOdom` when `η₀ ≤ M` everywhere. -/
theorem excessOdom_le_of_bdd {M : ℕ} {η₀ : (Fin d → ℤ) → ℕ} (hη : ∀ x, η₀ x ≤ M)
    (ω : ARWStack (Fin d → ℤ)) (t : ℕ) (x : Fin d → ℤ) :
    excessOdom d η₀ ω t x ≤ t * M * (latticeBox d t).card := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [excessOdom_succ]
    have hcnt := le_trans (Nat.sub_le _ 1) (excessCount_le_of_bdd hη ω t x)
    calc excessOdom d η₀ ω t x + (excessCount d η₀ ω t x - 1)
        ≤ t * M * (latticeBox d t).card + M * (latticeBox d t).card := add_le_add ih hcnt
      _ = (t + 1) * M * (latticeBox d t).card := by ring
      _ ≤ (t + 1) * M * (latticeBox d (t + 1)).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card (latticeBox_mono (d := d) (Nat.le_succ t)))
private lemma measurable_apply_nat {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : α → ℕ} {F : α → ℕ → β}
    (hm : Measurable m) (hF : ∀ k, Measurable (fun a ↦ F a k)) :
    Measurable (fun a ↦ F a (m a)) := fun s hs ↦ by
  rw [show (fun a ↦ F a (m a)) ⁻¹' s = ⋃ k, (m ⁻¹' {k}) ∩ ((fun a ↦ F a k) ⁻¹' s) by ext; simp]
  exact MeasurableSet.iUnion fun k ↦ (hm (measurableSet_singleton k)).inter (hF k hs)
private lemma measurable_stepCount_const (y x : Fin d → ℤ) (k : ℕ) :
    Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ stepCount q.2.move y x k) := by
  induction k with
  | zero => simp [stepCount_zero]
  | succ k ih =>
    simp_rw [stepCount_succ]
    exact ih.add ((Measurable.of_discrete (f := fun z : Fin d → ℤ ↦ if z = x then (1 : ℕ) else 0))
      |>.comp ((measurable_pi_apply k).comp ((measurable_pi_apply y).comp
        (measurable_move.comp measurable_snd))))
/-- Joint measurability of `excessOdom` and `excessCount`. -/
theorem measurable_excessOdom_and_excessCount (t : ℕ) :
    (∀ x : Fin d → ℤ, Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      excessOdom d q.1 q.2 t x)) ∧
    (∀ x : Fin d → ℤ, Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      excessCount d q.1 q.2 t x)) := by
  induction t with
  | zero => exact ⟨fun _ ↦ measurable_const, fun x ↦ (measurable_pi_apply x).comp measurable_fst⟩
  | succ t ih =>
    have hod (x : Fin d → ℤ) : Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
        excessOdom d q.1 q.2 (t + 1) x) := by
      simp_rw [excessOdom_succ]; exact (ih.1 x).add ((ih.2 x).sub measurable_const)
    refine ⟨hod, fun x ↦ ?_⟩
    simp_rw [excessCount_succ]
    exact ((ih.2 x).min measurable_const).add
      (Finset.measurable_sum (latticeNeighbors d x) fun y _ ↦
        (measurable_apply_nat (hod y) (measurable_stepCount_const y x)).sub
          (measurable_apply_nat (ih.1 y) (measurable_stepCount_const y x)))
/-- Joint measurability of `excessOdom` at fixed `(t, x)`. -/
theorem measurable_excessOdom (t : ℕ) (x : Fin d → ℤ) :
    Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ excessOdom d q.1 q.2 t x) :=
  (measurable_excessOdom_and_excessCount t).1 x
/-- Joint measurability of `excessCount` at fixed `(t, x)`. -/
theorem measurable_excessCount (t : ℕ) (x : Fin d → ℤ) :
    Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ excessCount d q.1 q.2 t x) :=
  (measurable_excessOdom_and_excessCount t).2 x
private lemma particleCount_ge_two_isActive {s : ARWState} (h : 2 ≤ s.particleCount) :
    s.IsActive := by cases s with | zero | sleepy => simp at h | active _ => rfl
private lemma fire_one_block_legal {V : Type*} [DecidableEq V]
    {Λ : Finset V} {ω : ARWStack V} {η₀ : V → ℕ} {a : V} (ha : a ∈ Λ) {m : ℕ}
    {α : List V} (hα : IsLegalSeq Λ ω (initConfig η₀) α)
    (hu : wordOdom α a = blockStart (ω.sleep a) m)
    (hpc : 2 ≤ (toppleOn Λ ω (initConfig η₀) α a).particleCount) :
    let β := List.replicate (ω.sleep a m + 1) a ++ α
    IsLegalSeq Λ ω (initConfig η₀) β ∧ wordOdom β a = blockStart (ω.sleep a) (m + 1) ∧
      (∀ z ≠ a, wordOdom β z = wordOdom α z) ∧
      (toppleOn Λ ω (initConfig η₀) α a).particleCount - 1 ≤
        (toppleOn Λ ω (initConfig η₀) β a).particleCount ∧
      (∀ z ≠ a, (toppleOn Λ ω (initConfig η₀) α z).particleCount ≤
        (toppleOn Λ ω (initConfig η₀) β z).particleCount) := by
  have hsleeps : ∀ r ≤ ω.sleep a m, IsLegalSeq Λ ω (initConfig η₀) (List.replicate r a ++ α) ∧
      wordOdom (List.replicate r a ++ α) a = blockStart (ω.sleep a) m + r ∧
      toppleOn Λ ω (initConfig η₀) (List.replicate r a ++ α) = toppleOn Λ ω (initConfig η₀) α := by
    intro r; induction r with
    | zero => intro _; exact ⟨hα, by simpa using hu, rfl⟩
    | succ r ih =>
      intro hr; rcases ih (Nat.le_of_succ_le hr) with ⟨hleg, hw, htop⟩
      rw [List.replicate_succ, List.cons_append]
      exact ⟨⟨hleg, ha, htop ▸ particleCount_ge_two_isActive hpc⟩,
        by rw [wordOdom_cons_self, hw]; omega,
        by rw [toppleOn_cons, hw, flatInstr_blockStart_add_eq_sleep _ _ hr,
          applyInstr_sleep, htop, sleepTrans_of_two_le hpc, restrictConfig_toppleOn]⟩
  rcases hsleeps (ω.sleep a m) le_rfl with ⟨hleg_s, hw_s, htop_s⟩
  have hrep : List.replicate (ω.sleep a m + 1) a ++ α =
      a :: (List.replicate (ω.sleep a m) a ++ α) := by rw [List.replicate_succ, List.cons_append]
  have htop_m : toppleOn Λ ω (initConfig η₀) (List.replicate (ω.sleep a m + 1) a ++ α) =
      restrictConfig Λ (moveTrans a (ω.move a m) (toppleOn Λ ω (initConfig η₀) α)) := by
    rw [hrep, toppleOn_cons, hw_s, flatInstr_blockStart_add_eq_move, applyInstr_move, htop_s]
  refine ⟨by rw [hrep]; exact ⟨hleg_s, ha, htop_s ▸ particleCount_ge_two_isActive hpc⟩,
    by rw [hrep, wordOdom_cons_self, hw_s, blockStart_succ]; omega,
    fun z hza ↦ by
      rw [wordOdom_append, (wordOdom_eq_zero_iff (List.replicate (ω.sleep a m + 1) a) z).mpr
        fun hm ↦ hza (List.eq_of_mem_replicate hm), zero_add], ?_, fun z hza ↦ ?_⟩
  · rw [htop_m, restrictConfig_apply, ite_eq_left_iff.mpr fun h ↦ (h ha).elim]
    by_cases hya : ω.move a m = a
    · rw [hya, moveTrans_self_of_isActive (particleCount_ge_two_isActive hpc)]; exact Nat.sub_le _ 1
    · rw [moveTrans_apply_self (Ne.symm hya),
        ARWState.particleCount_subActive (particleCount_ge_two_isActive hpc)]
  · rw [htop_m, restrictConfig_apply]; by_cases hz : z ∈ Λ
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hz).elim]; by_cases hzy : z = ω.move a m
      · rw [hzy, moveTrans_apply_target (Ne.symm (hzy ▸ hza)), ARWState.particleCount_addActive]
        exact Nat.le_succ _
      · rw [moveTrans_apply_of_ne hza hzy]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hz h).elim, toppleOn_apply_of_notMem _ _ _ _ hz]
private lemma fire_k_blocks_legal {V : Type*} [DecidableEq V]
    {Λ : Finset V} {ω : ARWStack V} {η₀ : V → ℕ} {a : V} (ha : a ∈ Λ) :
    ∀ (k m : ℕ) (α : List V), IsLegalSeq Λ ω (initConfig η₀) α →
      wordOdom α a = blockStart (ω.sleep a) m →
      (0 < k → k + 1 ≤ (toppleOn Λ ω (initConfig η₀) α a).particleCount) →
      ∃ β : List V, IsLegalSeq Λ ω (initConfig η₀) β ∧
        wordOdom β a = blockStart (ω.sleep a) (m + k) ∧ (∀ z ≠ a, wordOdom β z = wordOdom α z) ∧
        (∀ z ≠ a, (toppleOn Λ ω (initConfig η₀) α z).particleCount ≤
          (toppleOn Λ ω (initConfig η₀) β z).particleCount) := by
  intro k; induction k with
  | zero => intro m α hα hu _; exact ⟨α, hα, by simpa using hu, fun _ _ ↦ rfl, fun _ _ ↦ le_rfl⟩
  | succ k ih =>
    intro m α hα hu hpc; have := hpc (Nat.succ_pos k)
    rcases fire_one_block_legal ha hα hu (by omega) with ⟨hleg1, hw1, hne1, hpc1, hother1⟩
    rcases ih (m + 1) _ hleg1 hw1 (fun _ ↦ by omega) with ⟨β₂, hleg2, hw2, hne2, hother2⟩
    exact ⟨β₂, hleg2, by rw [hw2, Nat.add_right_comm, Nat.add_assoc],
      fun z hza ↦ (hne2 z hza).trans (hne1 z hza),
      fun z hza ↦ le_trans (hother1 z hza) (hother2 z hza)⟩
private lemma exists_legal_realizing_excess {R t : ℕ} {η₀ : (Fin d → ℤ) → ℕ}
    {ω : ARWStack (Fin d → ℤ)} (hω : ∀ z k, ω.move z k ∈ latticeNeighbors d z) :
    ∀ s ≤ t, ∃ α : List (Fin d → ℤ), IsLegalSeq (latticeBox d (R + t)) ω (initConfig η₀) α ∧
      ∀ z ∈ latticeBox d (R + (t - s)),
        wordOdom α z = blockStart (ω.sleep z) (excessOdom d η₀ ω s z) := by
  let Λ := latticeBox d (R + t); intro s; induction s with
  | zero =>
    intro _; exact ⟨[], isLegalSeq_nil Λ ω (initConfig η₀), fun _ _ ↦ by simp [blockStart_zero]⟩
  | succ s ih =>
    intro hst; rcases ih (Nat.le_of_succ_le hst) with ⟨α₀, hleg₀, hw₀⟩
    let B := latticeBox d (R + (t - (s + 1)))
    have hB_prev : B ⊆ latticeBox d (R + (t - s)) := latticeBox_mono (by omega)
    have hB_Λ : B ⊆ Λ := latticeBox_mono (by omega)
    have hpc₀ (z) (hz : z ∈ B) :
        (toppleOn Λ ω (initConfig η₀) α₀ z).particleCount = excessCount d η₀ ω s z := by
      have hmb := particleCount_toppleOn_mass_balance (Λ := Λ) (ω := ω) (η₀ := η₀) hleg₀ (hB_Λ hz)
      have hnb : latticeNeighbors d z ⊆ latticeBox d (R + (t - s)) := fun y hy ↦
        mem_latticeBox_iff.mpr <| by
          have := mem_latticeBox_iff.mp hz
          have := siteInfNorm_le_add_one_of_mem_latticeNeighbors hy; omega
      have hsum : ∑ y ∈ Λ, stepCount ω.move y z (blockIndex (ω.sleep y) (wordOdom α₀ y)) =
          ∑ y ∈ latticeNeighbors d z, stepCount ω.move y z (excessOdom d η₀ ω s y) := by
        rw [← Finset.sum_subset (hnb.trans (latticeBox_mono (by omega)))]
        · exact Finset.sum_congr rfl fun y hy ↦ by rw [hw₀ y (hnb hy), blockIndex_blockStart]
        · exact fun y _ hnot ↦ stepCount_eq_zero_of_forall_ne ω.move fun k _ hEq ↦
            hnot (latticeNeighbors_symm.mp (hEq ▸ hω y k))
      have := excess_mass_balance η₀ ω s z
      rw [hsum, hw₀ z (hB_prev hz), blockIndex_blockStart] at hmb; omega
    have hind : ∀ S : Finset (Fin d → ℤ), S ⊆ B → ∃ α : List (Fin d → ℤ),
        IsLegalSeq Λ ω (initConfig η₀) α ∧
        (∀ z ∈ S, wordOdom α z = blockStart (ω.sleep z) (excessOdom d η₀ ω (s + 1) z)) ∧
        (∀ z ∈ B \ S, wordOdom α z = blockStart (ω.sleep z) (excessOdom d η₀ ω s z) ∧
          excessCount d η₀ ω s z ≤ (toppleOn Λ ω (initConfig η₀) α z).particleCount) := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; exact ⟨α₀, hleg₀, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun z hz ↦
          ⟨hw₀ z (hB_prev (Finset.mem_sdiff.mp hz).1),
            le_of_eq (hpc₀ z (Finset.mem_sdiff.mp hz).1).symm⟩⟩
      | @insert a S ha ihS =>
        intro hsub; have haB := hsub (Finset.mem_insert_self a S)
        rcases ihS ((Finset.subset_insert a S).trans hsub) with ⟨α, hleg, hdone, hrem⟩
        rcases hrem a (Finset.mem_sdiff.mpr ⟨haB, ha⟩) with ⟨har1, har2⟩
        rcases fire_k_blocks_legal (hB_Λ haB) (excessCount d η₀ ω s a - 1) (excessOdom d η₀ ω s a)
          α hleg har1 (fun hk ↦ by omega) with ⟨β, hlegβ, hwa, hne, hpc_ge⟩
        refine ⟨β, hlegβ, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
        · rcases Finset.mem_insert.mp hz with rfl | hzS
          · exact hwa
          · rw [hne z (fun h ↦ ha (h ▸ hzS))]; exact hdone z hzS
        · rcases Finset.mem_sdiff.mp hz with ⟨hzB, hzn⟩
          have hzna : z ≠ a := fun h ↦ hzn (h ▸ Finset.mem_insert_self a S)
          have hzr := hrem z (Finset.mem_sdiff.mpr ⟨hzB, fun h ↦ hzn (Finset.mem_insert_of_mem h)⟩)
          exact ⟨(hne z hzna).trans hzr.1, le_trans hzr.2 (hpc_ge z hzna)⟩
    rcases hind B Finset.Subset.rfl with ⟨α, hleg, hdone, _⟩; exact ⟨α, hleg, hdone⟩

/-- Legal realizability: whenever all moves go to nearest neighbors, `excessOdom` is bounded above
by `infiniteMoveOdometer` at every site and every finite time. -/
theorem excessOdom_le_infiniteMoveOdometer {η₀ : (Fin d → ℤ) → ℕ}
    {ω : ARWStack (Fin d → ℤ)} (hω : ∀ z k, ω.move z k ∈ latticeNeighbors d z)
    (t : ℕ) (x : Fin d → ℤ) :
    (excessOdom d η₀ ω t x : ℕ∞) ≤ infiniteMoveOdometer d η₀ ω x := by
  rcases exists_legal_realizing_excess (R := siteInfNorm x) (t := t) hω t le_rfl with ⟨α, hleg, hw⟩
  have hbi : blockIndex (ω.sleep x) (wordOdom α x) = excessOdom d η₀ ω t x := by
    rw [hw x (by rw [Nat.sub_self, add_zero, mem_latticeBox_iff]), blockIndex_blockStart]
  calc (excessOdom d η₀ ω t x : ℕ∞) = (blockIndex (ω.sleep x) (wordOdom α x) : ℕ∞) := by rw [hbi]
    _ ≤ leastActionMoveOdometer (latticeBox d (siteInfNorm x + t)) (initConfig η₀) ω x := by
        rw [leastActionMoveOdometer_def]
        exact le_iSup₂ (f := fun β _ ↦ (blockIndex (ω.sleep x) (wordOdom β x) : ℕ∞)) α hleg
    _ ≤ infiniteMoveOdometer d η₀ ω x := leastActionMoveOdometer_le_infiniteMoveOdometer _ η₀ ω x

/-- Under `FixatesLocally` and nearest-neighbor moves, `excessCount` at the origin is eventually
at most `1`. -/
theorem eventually_excessCount_le_one_of_fixatesLocally {η₀ : (Fin d → ℤ) → ℕ}
    {ω : ARWStack (Fin d → ℤ)} (hω : ∀ z k, ω.move z k ∈ latticeNeighbors d z)
    (hfix : FixatesLocally d η₀ ω) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀, excessCount d η₀ ω t 0 ≤ 1 := by
  classical
  let S : Finset (Fin d → ℤ) := insert 0 (latticeNeighbors d 0)
  have hconst (y) : ∃ Ty, ∀ t ≥ Ty, excessOdom d η₀ ω t y = excessOdom d η₀ ω Ty y := by
    have hbdd : BddAbove (Set.range fun t ↦ excessOdom d η₀ ω t y) := ⟨_, by
      rintro _ ⟨t, rfl⟩
      have hle := excessOdom_le_infiniteMoveOdometer (η₀ := η₀) hω t y
      rw [← ENat.natCast_toNat (hfix y).ne] at hle; exact Nat.cast_le.mp hle⟩
    rcases Nat.sSup_mem (⟨_, 0, rfl⟩ : (Set.range _).Nonempty) hbdd with ⟨T₀, hT₀⟩
    exact ⟨T₀, fun t ht ↦ le_antisymm
      (le_trans (le_csSup hbdd ⟨t, rfl⟩) (le_of_eq hT₀.symm)) (excessOdom_mono η₀ ω y ht)⟩
  choose Ty hTy using hconst; refine ⟨S.sup Ty + 1, fun t ht ↦ ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  rw [excessCount_succ, Finset.sum_eq_zero fun y hy ↦ by
      have : Ty y ≤ S.sup Ty := Finset.le_sup (Finset.mem_insert_of_mem hy)
      rw [hTy y (u + 1) (by omega), hTy y u (by omega), Nat.sub_self], add_zero]
  exact min_le_right _ _

/-! ### 2. Exact shift-invariant mass conservation at every finite time `t` -/

private abbrev ARWProd (d : ℕ) := ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)
private lemma integrable_of_ae_nonneg_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ}
    (h0 : ∀ᵐ a ∂μ, 0 ≤ f a) (hC : ∀ᵐ a ∂μ, f a ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C <|
    (h0.and hC).mono fun _ ⟨h1, h2⟩ ↦ by rwa [Real.norm_of_nonneg h1]
private lemma integrable_natCast_of_ae_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℕ} (hf : Measurable f) {C : ℕ} (hC : ∀ᵐ a ∂μ, f a ≤ C) :
    Integrable (fun a ↦ (f a : ℝ)) μ :=
  integrable_of_ae_nonneg_le (measurable_from_top.comp hf)
    (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) (hC.mono fun _ h ↦ Nat.cast_le.mpr h)
private lemma sum_finset_int {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ ∧ ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rcases ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj) with ⟨hiS, hI⟩
    have hfi := hf i (Finset.mem_insert_self i s)
    simp_rw [Finset.sum_insert hi]; exact ⟨hfi.add hiS, by rw [integral_add hfi hiS, hI]⟩
private lemma neg_mem_latticeNeighbors_zero {y : Fin d → ℤ} (hy : y ∈ latticeNeighbors d 0) :
    -y ∈ latticeNeighbors d 0 := by
  have h1 : (0 : Fin d → ℤ) + (-y) ∈ (latticeNeighbors d y).image (· + (-y)) :=
    Finset.mem_image_of_mem _ (latticeNeighbors_symm.mp hy)
  rwa [← latticeNeighbors_add, add_neg_cancel, zero_add] at h1

/-- Exact shift-invariant mass conservation for the excess-jumping dynamics: for any bounded
ergodic initial law of density `ζ` and any finite time `t`, the expected particle count at the
origin equals `ζ`. -/
theorem integral_excessCount_eq_density [NeZero d] (lam : ℝ)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ} (hν : IsErgodicInitialLawOfDensity d ν ζ)
    {M : ℕ} (hbdd : ∀ᵐ η ∂ν, ∀ x, η x ≤ M) (t : ℕ) :
    ∫ q, (excessCount d q.1 q.2 t 0 : ℝ)
      ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam) = ζ := by
  let μ := arwStackMeasure (latticeNeighbors d) lam; let P := ν.prod μ
  have : IsProbabilityMeasure ν := hν.1.isProbabilityMeasure
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  have : IsProbabilityMeasure P := Measure.prod.instIsProbabilityMeasure ν μ
  have hae_bdd : ∀ᵐ q ∂P, ∀ x, q.1 x ≤ M := Measure.quasiMeasurePreserving_fst.ae hbdd
  have hae_adj : ∀ᵐ q ∂P, ∀ x k, q.2.move x k ∈ latticeNeighbors d x :=
    Measure.quasiMeasurePreserving_snd.ae (ae_forall_move_mem_adj (latticeNeighbors_nonempty d) lam)
  have hint_init : Integrable (fun q : ARWProd d ↦ (q.1 0 : ℝ)) P :=
    integrable_natCast_of_ae_le ((measurable_pi_apply 0).comp measurable_fst)
      (hae_bdd.mono fun _ h ↦ h 0)
  have hint_sc (y x) : Integrable
      (fun q : ARWProd d ↦ (stepCount q.2.move y x (excessOdom d q.1 q.2 t y) : ℝ)) P :=
    integrable_natCast_of_ae_le
      (measurable_apply_nat (measurable_excessOdom t y) (measurable_stepCount_const y x))
      (hae_bdd.mono fun q h ↦ le_trans (by
        induction excessOdom d q.1 q.2 t y with
        | zero => simp [stepCount_zero]
        | succ m ih => rw [stepCount_succ]; split_ifs <;> omega) (excessOdom_le_of_bdd h q.2 t y))
  have hshift_eq (y) : ∫ q, (stepCount q.2.move y 0 (excessOdom d q.1 q.2 t y) : ℝ) ∂P =
        ∫ q, (stepCount q.2.move 0 (-y) (excessOdom d q.1 q.2 t 0) : ℝ) ∂P := by
    have hmp := measurePreserving_arwProdShift hν.1.isLatticeShiftInvariant lam y
    have hm : Measurable (fun q : ARWProd d ↦
        (stepCount q.2.move 0 (-y) (excessOdom d q.1 q.2 t 0) : ℝ)) :=
      measurable_from_top.comp (measurable_apply_nat (measurable_excessOdom t 0)
        (measurable_stepCount_const 0 (-y)))
    calc ∫ q, (stepCount q.2.move y 0 (excessOdom d q.1 q.2 t y) : ℝ) ∂P
        = ∫ q, (stepCount (arwProdShift y q).2.move 0 (-y)
            (excessOdom d (arwProdShift y q).1 (arwProdShift y q).2 t 0) : ℝ) ∂P := by
          congr 1; funext ⟨η, ω⟩
          simp [arwProdShift_apply, (excess_shift y η ω t 0).1, stepCount_arwLatticeShift]
      _ = ∫ q, (stepCount q.2.move 0 (-y) (excessOdom d q.1 q.2 t 0) : ℝ) ∂P.map (arwProdShift y) :=
          (integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable).symm
      _ = ∫ q, (stepCount q.2.move 0 (-y) (excessOdom d q.1 q.2 t 0) : ℝ) ∂P := by rw [hmp.map_eq]
  have hsum_in_eq_od : ∫ q, (∑ y ∈ latticeNeighbors d 0,
          (stepCount q.2.move y 0 (excessOdom d q.1 q.2 t y) : ℝ)) ∂P =
        ∫ q, (excessOdom d q.1 q.2 t 0 : ℝ) ∂P := by
    rw [(sum_finset_int fun y _ ↦ hint_sc y 0).2]; simp_rw [hshift_eq]
    have hneg : ∑ y ∈ latticeNeighbors d 0,
          ∫ q, (stepCount q.2.move 0 (-y) (excessOdom d q.1 q.2 t 0) : ℝ) ∂P =
        ∑ z ∈ latticeNeighbors d 0,
          ∫ q, (stepCount q.2.move 0 z (excessOdom d q.1 q.2 t 0) : ℝ) ∂P :=
      Finset.sum_bij (fun y _ ↦ -y) (fun _ hy ↦ neg_mem_latticeNeighbors_zero hy)
        (fun _ _ _ _ h ↦ neg_inj.mp h)
        (fun z hz ↦ ⟨-z, neg_mem_latticeNeighbors_zero hz, neg_neg z⟩) (fun _ _ ↦ rfl)
    rw [hneg, ← (sum_finset_int fun z _ ↦ hint_sc 0 z).2]
    exact integral_congr_ae (hae_adj.mono fun q hq ↦ by
      simpa [Nat.cast_sum] using congrArg (Nat.cast (R := ℝ))
        (sum_stepCount_eq q.2.move 0 fun k _ ↦ hq 0 k))
  have hbal : ∫ q, ((q.1 0 : ℝ) + ∑ y ∈ latticeNeighbors d 0,
          (stepCount q.2.move y 0 (excessOdom d q.1 q.2 t y) : ℝ)) ∂P =
        ∫ q, ((excessCount d q.1 q.2 t 0 : ℝ) + (excessOdom d q.1 q.2 t 0 : ℝ)) ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
      simpa [Nat.cast_add, Nat.cast_sum] using
        congrArg (Nat.cast (R := ℝ)) (excess_mass_balance q.1 q.2 t 0))
  rw [integral_add hint_init (sum_finset_int fun y _ ↦ hint_sc y 0).1,
    integral_add (integrable_natCast_of_ae_le (measurable_excessCount t 0)
      (hae_bdd.mono fun q h ↦ excessCount_le_of_bdd h q.2 t 0))
      (integrable_natCast_of_ae_le (measurable_excessOdom t 0)
        (hae_bdd.mono fun q h ↦ excessOdom_le_of_bdd h q.2 t 0)), hsum_in_eq_od] at hbal
  have hinit_eq : ∫ q, (q.1 0 : ℝ) ∂P = ζ := by
    rw [integral_prod _ hint_init]
    simp [integral_const, ((isErgodicInitialLawOfDensity_iff d ν ζ).mp hν).2.2]
  linarith

/-! ### 3. Uniform second-moment bound via site-stack vs particle-stack coupling -/

private lemma avg_comp_restrict {X Y β : Type*} [Fintype X] [Fintype Y] [Fintype β]
    [DecidableEq X] [DecidableEq Y] [Nonempty β]
    {e : X → Y} (he : Function.Injective e) (G : (X → β) → ℝ) :
    (Fintype.card (Y → β) : ℝ)⁻¹ * ∑ g : Y → β, G (g ∘ e) =
      (Fintype.card (X → β) : ℝ)⁻¹ * ∑ v : X → β, G v := by
  classical
  let P : Y → Prop := fun y ↦ y ∈ Set.range e
  let eSplit := Equiv.piEquivPiSubtypeProd P (fun _ : Y ↦ β)
  let eLeft : ({y : Y // P y} → β) ≃ (X → β) :=
    Equiv.arrowCongr (Equiv.ofInjective e he).symm (Equiv.refl β)
  have hcard : Fintype.card (Y → β) =
      Fintype.card (X → β) * Fintype.card ({y : Y // ¬ P y} → β) := by
    rw [Fintype.card_congr eSplit, Fintype.card_prod, Fintype.card_congr eLeft]
  have hsum : ∑ g : Y → β, G (g ∘ e) =
      (Fintype.card ({y : Y // ¬ P y} → β) : ℝ) * ∑ v : X → β, G v := by
    rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
    have hcomp (p : ({y : Y // P y} → β) × ({y : Y // ¬ P y} → β)) :
        (eSplit.symm p) ∘ e = eLeft p.1 := funext fun x ↦ by
      simp only [Function.comp_apply, eSplit, eLeft, Equiv.piEquivPiSubtypeProd,
        Equiv.coe_fn_symm_mk, Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.symm_symm]
      split_ifs with h
      · rfl
      · exact (h ⟨x, rfl⟩).elim
    simp_rw [hcomp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Equiv.sum_comp eLeft, mul_comm]
  have hpos : (Fintype.card ({y : Y // ¬ P y} → β) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hcard, hsum, Nat.cast_mul, mul_inv]; field_simp [hpos]
private lemma sum_filter_pi_split {I β : Type*} [Fintype I] [DecidableEq I] [Fintype β]
    (P : I → Prop) [DecidablePred P] (F : Finset (I → β))
    (Aset : Finset ({q : I // P q} → β))
    (hF : ∀ a b, (Equiv.piEquivPiSubtypeProd P (fun _ ↦ β)).symm (a, b) ∈ F ↔ a ∈ Aset)
    (g : (I → β) → ℝ) :
    ∑ ω ∈ F, g ω = ∑ a ∈ Aset, ∑ b : {q : I // ¬ P q} → β,
      g ((Equiv.piEquivPiSubtypeProd P (fun _ ↦ β)).symm (a, b)) := by
  classical
  let eSplit := Equiv.piEquivPiSubtypeProd P (fun _ : I ↦ β)
  rw [show ∑ ω ∈ F, g ω = ∑ ω : I → β, if ω ∈ F then g ω else 0 by
      rw [← Finset.sum_filter]; congr 1; ext; simp,
    ← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type,
    show ∑ a ∈ Aset, ∑ b : {q : I // ¬ P q} → β, g (eSplit.symm (a, b)) =
        ∑ a : {q : I // P q} → β, if a ∈ Aset then ∑ b, g (eSplit.symm (a, b)) else 0 by
      rw [← Finset.sum_filter]; congr 1; ext; simp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ Aset <;> simp [ha, show ∀ b, (eSplit.symm (a, b) ∈ F) ↔ a ∈ Aset from hF a]
private lemma card_filter_bool {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (b : α → Bool) :
    (Finset.univ.filter P).card = (Finset.univ.filter fun x ↦ P x ∧ b x = true).card +
      (Finset.univ.filter fun x ↦ P x ∧ b x = false).card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases b x <;> simp
  · rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1.2] at h2; cases h2.2
private lemma card_filter_lt_bij {N : ℕ} (A : Finset (Fin N)) :
    Set.BijOn (fun p : Fin N ↦ (A.filter (· < p)).card) ↑A ↑(Finset.range A.card) := by
  classical
  have hlt : ∀ p ∈ A, ∀ q ∈ A, p < q → (A.filter (· < p)).card < (A.filter (· < q)).card :=
    fun p hp q hq hpq ↦ Finset.card_lt_card ⟨fun x hx ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, lt_trans (Finset.mem_filter.mp hx).2 hpq⟩,
      fun hsub ↦ lt_irrefl p (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hp, hpq⟩))).2⟩
  have hmaps : Set.MapsTo (fun p : Fin N ↦ (A.filter (· < p)).card) ↑A ↑(Finset.range A.card) :=
    fun p hp ↦ Finset.mem_range.mpr <| Finset.card_lt_card
      ⟨Finset.filter_subset _ _, fun hsub ↦ lt_irrefl p (Finset.mem_filter.mp (hsub hp)).2⟩
  have hinj : Set.InjOn (fun p : Fin N ↦ (A.filter (· < p)).card) ↑A := fun p hp q hq heq ↦ by
    rcases lt_trichotomy p q with h | rfl | h
    · exact absurd heq (ne_of_lt (hlt p hp q hq h))
    · rfl
    · exact absurd heq.symm (ne_of_lt (hlt q hq p hp h))
  have himg : A.image (fun p ↦ (A.filter (· < p)).card) = Finset.range A.card :=
    Finset.eq_of_subset_of_card_le
      (fun k hk ↦ by rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩; exact hmaps hp)
      (by rw [Finset.card_image_of_injOn hinj, Finset.card_range])
  exact ⟨hmaps, hinj, fun k hk ↦ by
    rw [Finset.mem_coe, ← himg, Finset.mem_image] at hk
    rcases hk with ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩⟩
private lemma stepCount_sub_eq_card_Ico {V : Type*} [DecidableEq V] (ξ : V → ℕ → V) (y x : V)
    {a b : ℕ} (hab : a ≤ b) :
    stepCount ξ y x b - stepCount ξ y x a = ((Finset.Ico a b).filter (fun k ↦ ξ y k = x)).card := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hle := stepCount_mono ξ y x (Nat.le_add_right a k)
    rw [show Finset.Ico a (a + (k + 1)) = insert (a + k) (Finset.Ico a (a + k)) by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
      Finset.filter_insert, ← add_assoc, stepCount_succ]
    by_cases h : ξ y (a + k) = x
    · simp [h, Finset.card_insert_of_notMem]; omega
    · simp [h]; omega
private abbrev Step (d : ℕ) := ↥(latticeNeighbors d 0)
private abbrev BoxIdx (d R K : ℕ) := ↥(latticeBox d R) × Fin K
private abbrev PState (d N : ℕ) := Fin N → Bool × (Fin d → ℤ)
private abbrev SiteΩ (d t N : ℕ) := BoxIdx d (2 * t) (t * N) → Step d
private abbrev PartΩ (d t N : ℕ) := (Fin N × Fin t) → Step d
private lemma add_step_mem_latticeNeighbors (x : Fin d → ℤ) (s : Step d) :
    x + s.val ∈ latticeNeighbors d x := by
  have h : s.val + x ∈ (latticeNeighbors d 0).image (· + x) := Finset.mem_image_of_mem _ s.2
  rw [← latticeNeighbors_add, zero_add, add_comm] at h; exact h
private lemma sub_mem_latticeNeighbors_zero {x y : Fin d → ℤ} (h : y ∈ latticeNeighbors d x) :
    y - x ∈ latticeNeighbors d 0 := by
  have h1 : y + (-x) ∈ (latticeNeighbors d x).image (· + (-x)) := Finset.mem_image_of_mem _ h
  rw [← latticeNeighbors_add, add_neg_cancel, ← sub_eq_add_neg] at h1; exact h1
private noncomputable def defaultStep (d : ℕ) [NeZero d] : Step d :=
  ⟨(latticeNeighbors_nonempty d 0).choose, (latticeNeighbors_nonempty d 0).choose_spec⟩
private noncomputable def incOfMove (d : ℕ) [NeZero d] (x y : Fin d → ℤ) : Step d :=
  if h : y - x ∈ latticeNeighbors d 0 then ⟨y - x, h⟩ else defaultStep d

section TrackedParticles

variable {N : ℕ}

private def countAt (st : PState d N) (x : Fin d → ℤ) : ℕ :=
  (Finset.univ.filter (fun p : Fin N ↦ (st p).2 = x)).card
private def AtMostOneLocked (st : PState d N) : Prop :=
  ∀ p q : Fin N, (st p).2 = (st q).2 → (st p).1 = true → (st q).1 = true → p = q
private def nextLocked (st : PState d N) (p : Fin N) : Bool :=
  (st p).1 || (decide (¬ ∃ q : Fin N, (st q).2 = (st p).2 ∧ (st q).1 = true) &&
    decide (∀ q : Fin N, (st q).2 = (st p).2 → p ≤ q))
private def moveRank (st : PState d N) (p : Fin N) : ℕ :=
  (Finset.univ.filter (fun q : Fin N ↦ (st q).2 = (st p).2 ∧ nextLocked st q = false ∧ q < p)).card
private def applyInc (st : PState d N) (inc : Fin N → Step d) : PState d N :=
  fun p ↦ if nextLocked st p then (true, (st p).2) else (false, (st p).2 + (inc p).val)

private lemma nextLocked_unique_at_site {st : PState d N} (h1 : AtMostOneLocked st)
    (x : Fin d → ℤ) :
    (∀ p q, (st p).2 = x → (st q).2 = x →
      nextLocked st p = true → nextLocked st q = true → p = q) ∧
    ((Finset.univ.filter (fun p ↦ (st p).2 = x ∧ nextLocked st p = true)).card =
      min (countAt st x) 1) ∧
    ((Finset.univ.filter (fun p ↦ (st p).2 = x ∧ nextLocked st p = false)).card =
      countAt st x - 1) := by
  classical
  let S := Finset.univ.filter (fun p : Fin N ↦ (st p).2 = x)
  have huniq : ∀ p q, (st p).2 = x → (st q).2 = x →
      nextLocked st p = true → nextLocked st q = true → p = q := fun p q hp hq hnp hnq ↦ by
    simp only [nextLocked, hp, hq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hnp hnq
    rcases hnp with hpl | ⟨hno, hpmin⟩ <;> rcases hnq with hql | ⟨hno', hqmin⟩
    · exact h1 p q (hp.trans hq.symm) hpl hql
    · exact (hno' ⟨p, hp, hpl⟩).elim
    · exact (hno ⟨q, hq, hql⟩).elim
    · exact le_antisymm (hpmin q hq) (hqmin p hp)
  have hlock : (Finset.univ.filter (fun p ↦ (st p).2 = x ∧ nextLocked st p = true)).card =
      min (countAt st x) 1 := by
    by_cases hne : S.Nonempty
    · have hex : ∃ p₀, (st p₀).2 = x ∧ nextLocked st p₀ = true := by
        by_cases hloc : ∃ q, (st q).2 = x ∧ (st q).1 = true
        · rcases hloc with ⟨q, hqx, hql⟩; exact ⟨q, hqx, by simp [nextLocked, hql]⟩
        · let p₀ := S.min' hne
          have hp₀x : (st p₀).2 = x := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
          exact ⟨p₀, hp₀x, by
            simp only [nextLocked, hp₀x, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            exact Or.inr ⟨hloc, fun q hq ↦
              Finset.min'_le S q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)⟩⟩
      rcases hex with ⟨p₀, hp₀x, hp₀l⟩
      rw [show Finset.univ.filter (fun p ↦ (st p).2 = x ∧ nextLocked st p = true) = {p₀} by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨hpx, hpl⟩ ↦ huniq p p₀ hpx hp₀x hpl hp₀l, fun h ↦ h ▸ ⟨hp₀x, hp₀l⟩⟩,
        Finset.card_singleton]
      have : 1 ≤ countAt st x := Finset.card_pos.mpr hne; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [show Finset.univ.filter (fun p ↦ (st p).2 = x ∧ nextLocked st p = true) = ∅ by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        exact fun hpx ↦ (Finset.notMem_empty p
          (hne ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpx⟩)).elim,
        Finset.card_empty, show countAt st x = 0 by simp [countAt, S, hne]]; simp
  have := card_filter_bool (fun p : Fin N ↦ (st p).2 = x) (nextLocked st)
  exact ⟨huniq, hlock, by dsimp only [countAt] at hlock ⊢; omega⟩
private lemma moveRank_bijOn {st : PState d N} (h1 : AtMostOneLocked st) (y : Fin d → ℤ) :
    Set.BijOn (moveRank st)
      ↑(Finset.univ.filter fun q : Fin N ↦ (st q).2 = y ∧ nextLocked st q = false)
      ↑(Finset.range (countAt st y - 1)) := by
  let Mset := Finset.univ.filter fun q : Fin N ↦ (st q).2 = y ∧ nextLocked st q = false
  have hbij := card_filter_lt_bij Mset; rw [(nextLocked_unique_at_site h1 y).2.2] at hbij
  refine hbij.congr fun p hp ↦ ?_
  have hpy : (st p).2 = y := (Finset.mem_filter.mp hp).2.1
  dsimp only [moveRank]; congr 1; ext q; simp [Mset, hpy, and_assoc]
private lemma atMostOneLocked_applyInc {st : PState d N} (h1 : AtMostOneLocked st)
    (inc : Fin N → Step d) : AtMostOneLocked (applyInc st inc) := fun p q hpos hp hq ↦ by
  simp only [applyInc] at hpos hp hq
  have hnp : nextLocked st p = true := by cases h : nextLocked st p <;> simp_all
  have hnq : nextLocked st q = true := by cases h : nextLocked st q <;> simp_all
  exact (nextLocked_unique_at_site h1 (st p).2).1 p q rfl
    (by simp [hnp, hnq] at hpos; exact hpos.symm) hnp hnq
private noncomputable def stepExpect (f : PState d N → ℝ) (st : PState d N) : ℝ :=
  (Fintype.card (Fin N → Step d) : ℝ)⁻¹ * ∑ inc : Fin N → Step d, f (applyInc st inc)
private noncomputable def iterExpect : ℕ → (PState d N → ℝ) → PState d N → ℝ
  | 0, f => f
  | k + 1, f => iterExpect k (stepExpect f)
variable [NeZero d]
private noncomputable def siteIncFin (t : ℕ) (dirFin : SiteΩ d t N)
    (odom : (Fin d → ℤ) → ℕ) (st : PState d N) : Fin N → Step d := fun q ↦
  let x := (st q).2; let k := odom x + moveRank st q
  if h : x ∈ latticeBox d (2 * t) ∧ k < t * N then dirFin (⟨x, h.1⟩, ⟨k, h.2⟩) else defaultStep d
private noncomputable def siteRunFin (initPos : Fin N → Fin d → ℤ) (t : ℕ) (dirFin : SiteΩ d t N) :
    ℕ → ((Fin d → ℤ) → ℕ) × PState d N
  | 0 => (0, fun p ↦ (false, initPos p))
  | s + 1 =>
    let c := siteRunFin initPos t dirFin s
    (fun x ↦ c.1 x + (countAt c.2 x - 1), applyInc c.2 (siteIncFin t dirFin c.1 c.2))
private noncomputable def partRunFin (initPos : Fin N → Fin d → ℤ) (t : ℕ) (W : PartΩ d t N) :
    ℕ → PState d N
  | 0 => fun p ↦ (false, initPos p)
  | s + 1 =>
    applyInc (partRunFin initPos t W s) fun p ↦ if hs : s < t then W (p, ⟨s, hs⟩) else defaultStep d
private lemma siteRunFin_invariants (initPos : Fin N → Fin d → ℤ) (t : ℕ)
    (hinit : ∀ p, initPos p ∈ latticeBox d t) (dirFin : SiteΩ d t N) :
    ∀ s ≤ t, AtMostOneLocked (siteRunFin initPos t dirFin s).2 ∧
      (∀ p, ((siteRunFin initPos t dirFin s).2 p).2 ∈ latticeBox d (t + s)) ∧
      (∀ x, (siteRunFin initPos t dirFin s).1 x ≤ s * N) := by
  intro s; induction s with
  | zero => intro _; exact ⟨fun _ _ _ hp _ ↦ by simp [siteRunFin] at hp,
      fun p ↦ by simpa [siteRunFin] using hinit p, fun _ ↦ by simp [siteRunFin]⟩
  | succ s ih =>
    intro hst; rcases ih (Nat.le_of_succ_le hst) with ⟨hlock, hpos, hod⟩
    refine ⟨atMostOneLocked_applyInc hlock _, fun p ↦ ?_, fun x ↦ ?_⟩
    · simp only [siteRunFin, applyInc]; split_ifs
      · exact latticeBox_mono (M := t + s) (N := t + (s + 1)) (by omega) (hpos p)
      · rw [mem_latticeBox_iff]; dsimp only; have := mem_latticeBox_iff.mp (hpos p)
        exact le_trans (siteInfNorm_le_add_one_of_mem_latticeNeighbors
          (add_step_mem_latticeNeighbors _ _)) (by omega)
    · simp only [siteRunFin]
      have hcnt : countAt (siteRunFin initPos t dirFin s).2 x ≤ N := by
        simpa [countAt] using Finset.card_le_univ (Finset.univ.filter fun p : Fin N ↦
          ((siteRunFin initPos t dirFin s).2 p).2 = x)
      calc (siteRunFin initPos t dirFin s).1 x + (countAt (siteRunFin initPos t dirFin s).2 x - 1)
          ≤ s * N + N := add_le_add (hod x) (le_trans (Nat.sub_le _ 1) hcnt)
        _ = (s + 1) * N := by ring
private lemma siteRunFin_congr_used (initPos : Fin N → Fin d → ℤ) (t : ℕ)
    (hinit : ∀ p, initPos p ∈ latticeBox d t) {dir₁ dir₂ : SiteΩ d t N} {s : ℕ} (hs : s ≤ t)
    (hagree : ∀ q : BoxIdx d (2 * t) (t * N),
      q.2.val < (siteRunFin initPos t dir₁ s).1 q.1.val → dir₁ q = dir₂ q) :
    ∀ r ≤ s, siteRunFin initPos t dir₁ r = siteRunFin initPos t dir₂ r := by
  have hod_mono (x) : Monotone (fun r ↦ (siteRunFin initPos t dir₁ r).1 x) :=
    monotone_nat_of_le_succ fun _ ↦ Nat.le_add_right _ _
  intro r; induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hrs; rcases siteRunFin_invariants initPos t hinit dir₁ r (by omega) with ⟨hlock, _, _⟩
    simp only [siteRunFin, ← ih (Nat.le_of_succ_le hrs)]
    congr 1; funext p; simp only [applyInc]; split_ifs with hnl
    · rfl
    · congr 2; simp only [siteIncFin]; split_ifs with hb
      · apply congrArg Subtype.val; apply hagree
        have hmr := Finset.mem_range.mp ((moveRank_bijOn hlock _).1
          (Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl, by simpa using hnl⟩))
        have hle_s := hod_mono ((siteRunFin initPos t dir₁ r).2 p).2 hrs
        simp only [siteRunFin] at hle_s
        have hlt : (siteRunFin initPos t dir₁ r).1 ((siteRunFin initPos t dir₁ r).2 p).2 +
            moveRank (siteRunFin initPos t dir₁ r).2 p <
          (siteRunFin initPos t dir₁ s).1 ((siteRunFin initPos t dir₁ r).2 p).2 := by omega
        exact hlt
      · rfl
private lemma sum_siteRunFin_succ_fiber {t s : ℕ} (hs : s < t) {odom : (Fin d → ℤ) → ℕ}
    {st : PState d N} (hlock : AtMostOneLocked st) (hpos : ∀ p, (st p).2 ∈ latticeBox d (t + s))
    (hod : ∀ x, odom x ≤ s * N)
    (a : {q : BoxIdx d (2 * t) (t * N) // q.2.val < odom q.1.val} → Step d) (f : PState d N → ℝ) :
    let Pused : BoxIdx d (2 * t) (t * N) → Prop := fun q ↦ q.2.val < odom q.1.val
    let eSplit := Equiv.piEquivPiSubtypeProd Pused (fun _ : BoxIdx d (2 * t) (t * N) ↦ Step d)
    ∑ b : {q : BoxIdx d (2 * t) (t * N) // ¬ Pused q} → Step d,
        f (applyInc st (siteIncFin t (eSplit.symm (a, b)) odom st)) =
      (Fintype.card ({q : BoxIdx d (2 * t) (t * N) // ¬ Pused q} → Step d) : ℝ) *
        stepExpect f st := by
  classical
  have : Nonempty (Step d) := ⟨defaultStep d⟩
  intro Pused eSplit; let I := BoxIdx d (2 * t) (t * N)
  let U := {p : Fin N // nextLocked st p = false}
  have hidx_mem (u : U) : (st u.1).2 ∈ latticeBox d (2 * t) ∧
      odom (st u.1).2 + moveRank st u.1 < t * N := by
    refine ⟨latticeBox_mono (M := t + s) (N := 2 * t) (by omega) (hpos u.1), ?_⟩
    have := Finset.mem_range.mp ((moveRank_bijOn hlock (st u.1).2).1
      (Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, rfl, u.2⟩))
    have : countAt st (st u.1).2 ≤ N := by
      simpa [countAt] using Finset.card_le_univ (Finset.univ.filter fun q : Fin N ↦ (st q).2 =
        (st u.1).2)
    have := hod (st u.1).2
    have : s * N + N ≤ t * N := by rw [← add_one_mul]; exact Nat.mul_le_mul_right N hs
    omega
  let eC : U → {q : I // ¬ Pused q} := fun u ↦
    ⟨(⟨(st u.1).2, (hidx_mem u).1⟩, ⟨odom (st u.1).2 + moveRank st u.1, (hidx_mem u).2⟩),
     by simp only [Pused, not_lt]; exact Nat.le_add_right _ _⟩
  have heC_inj : Function.Injective eC := fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq ↦ by
    have h1 : (st p₁).2 = (st p₂).2 := by
      simpa [eC] using congrArg (fun z : {q : I // ¬ Pused q} ↦ z.1.1.val) heq
    have h2 : odom (st p₁).2 + moveRank st p₁ = odom (st p₂).2 + moveRank st p₂ := by
      simpa [eC] using congrArg (fun z : {q : I // ¬ Pused q} ↦ z.1.2.val) heq
    rw [h1] at h2
    exact Subtype.ext ((moveRank_bijOn hlock (st p₂).2).2.1
      (Finset.mem_filter.mpr ⟨Finset.mem_univ p₁, h1, hp₁⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ p₂, rfl, hp₂⟩) (Nat.add_left_cancel h2))
  let G : (U → Step d) → ℝ := fun v ↦
    f (applyInc st fun p ↦ if hp : nextLocked st p = false then v ⟨p, hp⟩ else defaultStep d)
  have hLHS_eq (b : {q : I // ¬ Pused q} → Step d) :
      f (applyInc st (siteIncFin t (eSplit.symm (a, b)) odom st)) = G (b ∘ eC) := by
    congr 1; funext p; simp only [applyInc]
    by_cases hnl : nextLocked st p = true
    · simp [hnl]
    · have hnlf := Bool.eq_false_iff.mpr hnl; have hmem := hidx_mem ⟨p, hnlf⟩
      simp only [hnlf, Bool.false_eq_true, ite_false]; congr 2; dsimp only [siteIncFin]
      simp only [dite_true]; split_ifs with h1
      · simp only [eSplit, Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk]
        split_ifs with h2 <;> first | (exfalso; simp only [Pused] at h2; omega) | rfl
      · exact (h1 hmem).elim
  have hG_inc (inc : Fin N → Step d) : f (applyInc st inc) = G (inc ∘ Subtype.val) := by
    congr 1; funext p; simp only [applyInc]
    by_cases hnl : nextLocked st p = true <;> simp [hnl, Bool.eq_false_iff.mpr]
  simp_rw [hLHS_eq, stepExpect, hG_inc]
  rw [avg_comp_restrict (Subtype.val_injective (p := fun p : Fin N ↦ nextLocked st p = false)) G,
    ← avg_comp_restrict heC_inj G, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := _ → Step d))), one_mul]
private lemma sum_siteRunFin_succ (initPos : Fin N → Fin d → ℤ) (t : ℕ)
    (hinit : ∀ p, initPos p ∈ latticeBox d t) {s : ℕ} (hs : s < t) (f : PState d N → ℝ) :
    ∑ dirFin : SiteΩ d t N, f (siteRunFin initPos t dirFin (s + 1)).2 =
      ∑ dirFin : SiteΩ d t N, stepExpect f (siteRunFin initPos t dirFin s).2 := by
  classical
  let I := BoxIdx d (2 * t) (t * N)
  let state (dirFin : SiteΩ d t N) := siteRunFin initPos t dirFin s
  have hpart (g : SiteΩ d t N → ℝ) : ∑ ω : SiteΩ d t N, g ω =
      ∑ v ∈ Finset.univ.image state, ∑ ω ∈ Finset.univ.filter (fun ω ↦ state ω = v), g ω :=
    (Finset.sum_fiberwise_of_maps_to (f := g)
      fun ω _ ↦ Finset.mem_image_of_mem state (Finset.mem_univ ω)).symm
  rw [hpart, hpart]; refine Finset.sum_congr rfl fun v hv ↦ ?_
  rcases Finset.mem_image.mp hv with ⟨ω₀, _, rfl⟩
  set odom := (state ω₀).1; set st := (state ω₀).2
  rcases siteRunFin_invariants initPos t hinit ω₀ s (Nat.le_of_lt hs) with ⟨hlock, hpos, hod⟩
  let Pused : I → Prop := fun q ↦ q.2.val < odom q.1.val
  let eSplit := Equiv.piEquivPiSubtypeProd Pused (fun _ : I ↦ Step d)
  let F := Finset.univ.filter (fun ω : SiteΩ d t N ↦ state ω = (odom, st))
  let Aset := Finset.univ.filter fun a : {q : I // Pused q} → Step d ↦
    ∃ b : {q : I // ¬ Pused q} → Step d, eSplit.symm (a, b) ∈ F
  have hFiff (a : {q : I // Pused q} → Step d) (b : {q : I // ¬ Pused q} → Step d) :
      eSplit.symm (a, b) ∈ F ↔ a ∈ Aset :=
    ⟨fun hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ a, b, hm⟩, fun ha ↦ by
      rcases (Finset.mem_filter.mp ha).2 with ⟨b₀, hb₀⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hb₀ ⊢
      refine (siteRunFin_congr_used initPos t hinit (Nat.le_of_lt hs)
        (fun q hq ↦ ?_) s le_rfl).symm.trans hb₀
      have hq' : Pused q := by
        have := congrArg Prod.fst hb₀; simpa [Pused, state, this] using hq
      simp only [eSplit, Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk]; split_ifs; rfl⟩
  rw [sum_filter_pi_split Pused F Aset hFiff, sum_filter_pi_split Pused F Aset hFiff]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hst_ab (b : {q : I // ¬ Pused q} → Step d) : state (eSplit.symm (a, b)) = (odom, st) :=
    (Finset.mem_filter.mp ((hFiff a b).mpr ha)).2
  calc ∑ b, f (siteRunFin initPos t (eSplit.symm (a, b)) (s + 1)).2
      = ∑ b, f (applyInc st (siteIncFin t (eSplit.symm (a, b)) odom st)) :=
          Finset.sum_congr rfl fun b _ ↦ by
            change f (applyInc (state (eSplit.symm (a, b))).2 (siteIncFin t (eSplit.symm (a, b))
              (state (eSplit.symm (a, b))).1 (state (eSplit.symm (a, b))).2)) = _; rw [hst_ab b]
    _ = (Fintype.card ({q : I // ¬ Pused q} → Step d) : ℝ) * stepExpect f st :=
          sum_siteRunFin_succ_fiber hs hlock hpos hod a f
    _ = ∑ b : {q : I // ¬ Pused q} → Step d,
          stepExpect f (siteRunFin initPos t (eSplit.symm (a, b)) s).2 := by
        symm; exact (Finset.sum_congr rfl fun b _ ↦
          congrArg (stepExpect f ∘ Prod.snd) (hst_ab b)).trans (by simp [Finset.sum_const])
private lemma sum_partRunFin_succ (initPos : Fin N → Fin d → ℤ) (t : ℕ) {s : ℕ} (hs : s < t)
    (f : PState d N → ℝ) :
    ∑ W : PartΩ d t N, f (partRunFin initPos t W (s + 1)) =
      ∑ W : PartΩ d t N, stepExpect f (partRunFin initPos t W s) := by
  classical
  have : Nonempty (Step d) := ⟨defaultStep d⟩
  let Pstep : Fin N × Fin t → Prop := fun q ↦ q.2.val = s
  let eSplit := Equiv.piEquivPiSubtypeProd Pstep (fun _ : Fin N × Fin t ↦ Step d)
  let eSlice : Fin N ≃ {q : Fin N × Fin t // Pstep q} :=
    ⟨fun p ↦ ⟨(p, ⟨s, hs⟩), rfl⟩, fun q ↦ q.1.1, fun _ ↦ rfl,
     fun ⟨⟨_, _⟩, hj⟩ ↦ Subtype.ext (Prod.ext rfl (Fin.ext hj.symm))⟩
  let eFun := Equiv.arrowCongr eSlice.symm (Equiv.refl (Step d))
  have hdep (a₁ a₂) (b) : ∀ r ≤ s, partRunFin initPos t (eSplit.symm (a₁, b)) r =
      partRunFin initPos t (eSplit.symm (a₂, b)) r := by
    intro r; induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hrs; simp only [partRunFin, ih (Nat.le_of_succ_le hrs)]; congr 1; funext p
      split_ifs with hrt
      · simp only [eSplit, Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk]
        split_ifs with h1 <;> first | (simp [Pstep] at h1; omega) | rfl
      · rfl
  rw [← Equiv.sum_comp eSplit.symm, ← Equiv.sum_comp eSplit.symm,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  set st := partRunFin initPos t (eSplit.symm (fun _ ↦ defaultStep d, b)) s
  have hst_eq (a) : partRunFin initPos t (eSplit.symm (a, b)) s = st := hdep a _ b s le_rfl
  have hnext (a) : partRunFin initPos t (eSplit.symm (a, b)) (s + 1) = applyInc st (eFun a) := by
    simp only [partRunFin, hst_eq a]; congr 1; funext p
    simp only [eSplit, eFun, eSlice, Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk,
      Equiv.arrowCongr_apply, Equiv.coe_fn_mk, Equiv.symm_symm]
    split_ifs with h1 <;> first | rfl | exact (h1 rfl).elim
  simp_rw [hnext, hst_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, stepExpect]
  rw [Equiv.sum_comp eFun (fun inc ↦ f (applyInc st inc)), Fintype.card_congr eFun]
  field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Fin N → Step d))]
omit [NeZero d] in
private lemma iter_sum_step {Ω : Type*} [Fintype Ω] (run : Ω → ℕ → PState d N) {t : ℕ}
    (hstep : ∀ s < t, ∀ g : PState d N → ℝ,
      ∑ ω : Ω, g (run ω (s + 1)) = ∑ ω : Ω, stepExpect g (run ω s)) :
    ∀ k s, s + k ≤ t → ∀ g, ∑ ω : Ω, g (run ω (s + k)) = ∑ ω : Ω, iterExpect k g (run ω s) := by
  intro k; induction k with | zero => intro _ _ _; rfl | succ k ih =>
    intro s hsk g; rw [show s + (k + 1) = (s + k) + 1 by omega,
      hstep (s + k) (by omega) g, ih s (by omega) (stepExpect g)]; rfl
private lemma avg_siteRunFin_eq_avg_partRunFin (initPos : Fin N → Fin d → ℤ) (t : ℕ)
    (hinit : ∀ p, initPos p ∈ latticeBox d t) (f : PState d N → ℝ) :
    (Fintype.card (SiteΩ d t N) : ℝ)⁻¹ *
        ∑ dirFin : SiteΩ d t N, f (siteRunFin initPos t dirFin t).2 =
      (Fintype.card (PartΩ d t N) : ℝ)⁻¹ * ∑ W : PartΩ d t N, f (partRunFin initPos t W t) := by
  have : Nonempty (Step d) := ⟨defaultStep d⟩
  have hs := iter_sum_step (fun dirFin s ↦ (siteRunFin initPos t dirFin s).2)
    (fun _ h g ↦ sum_siteRunFin_succ initPos t hinit h g) t 0 (by omega) f
  have hp := iter_sum_step (partRunFin initPos t)
    (fun _ h g ↦ sum_partRunFin_succ initPos t h g) t 0 (by omega) f
  simp only [zero_add, siteRunFin, partRunFin, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hs hp
  rw [hs, hp]
  field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := SiteΩ d t N)),
    Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := PartΩ d t N))]
private lemma siteRunFin_eq_excess (initPos : Fin N → Fin d → ℤ) (t : ℕ)
    (hinit : ∀ p, initPos p ∈ latticeBox d t) {ω : ARWStack (Fin d → ℤ)}
    (hω : ∀ x k, ω.move x k ∈ latticeNeighbors d x) :
    let η' : (Fin d → ℤ) → ℕ := fun x ↦ (Finset.univ.filter (fun p : Fin N ↦ initPos p = x)).card
    let dirFin : SiteΩ d t N := fun q ↦ incOfMove d q.1.val (ω.move q.1.val q.2.val)
    ∀ s ≤ t, (∀ x, (siteRunFin initPos t dirFin s).1 x = excessOdom d η' ω s x) ∧
      (∀ x, countAt (siteRunFin initPos t dirFin s).2 x = excessCount d η' ω s x) := by
  classical
  intro η' dirFin s; induction s with
  | zero => intro _; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | succ s ih =>
    intro hst; rcases ih (Nat.le_of_succ_le hst) with ⟨ih_od, ih_cnt⟩
    rcases siteRunFin_invariants initPos t hinit dirFin s (Nat.le_of_succ_le hst) with
      ⟨hlock, hpos, hod_bdd⟩
    refine ⟨fun x ↦ by simp only [siteRunFin, excessOdom_succ]; rw [ih_od x, ih_cnt x], fun x ↦ ?_⟩
    set odom := (siteRunFin initPos t dirFin s).1; set st := (siteRunFin initPos t dirFin s).2
    let st' := applyInc st (siteIncFin t dirFin odom st)
    rw [excessCount_succ, ← ih_cnt x]; change countAt st' x = _
    rw [countAt, card_filter_bool (fun p : Fin N ↦ (st' p).2 = x) (nextLocked st),
      show (Finset.univ.filter (fun p : Fin N ↦ (st' p).2 = x ∧ nextLocked st p = true)).card =
        min (countAt st x) 1 by
      rw [show Finset.univ.filter (fun p : Fin N ↦ (st' p).2 = x ∧ nextLocked st p = true) =
          Finset.univ.filter (fun p : Fin N ↦ (st p).2 = x ∧ nextLocked st p = true) by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, st', applyInc]
        by_cases h2 : nextLocked st p = true <;> simp [h2]]
      exact (nextLocked_unique_at_site hlock x).2.1]
    congr 1
    let U_arr := Finset.univ.filter (fun p : Fin N ↦ (st' p).2 = x ∧ nextLocked st p = false)
    rw [Finset.card_eq_sum_card_fiberwise (t := latticeNeighbors d x) (f := fun p ↦ (st p).2)
      fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨_, hpx, hnl⟩
        simp only [st', applyInc, hnl, Bool.false_eq_true, ite_false] at hpx
        exact Finset.mem_coe.mpr (latticeNeighbors_symm.mp
          (hpx ▸ add_step_mem_latticeNeighbors _ _))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hbij := moveRank_bijOn hlock y
    have hmv_eq (y : Fin d → ℤ) (k : ℕ) : y + (incOfMove d y (ω.move y k)).val = ω.move y k := by
      dsimp only [incOfMove]
      split_ifs with h <;> first | exact add_sub_cancel _ _ |
        exact (h (sub_mem_latticeNeighbors_zero (hω y k))).elim
    have hcard_eq : (U_arr.filter (fun p ↦ (st p).2 = y)).card =
        ((Finset.Ico (odom y) (odom y + (countAt st y - 1))).filter
          (fun k ↦ ω.move y k = x)).card := by
      have : countAt st y ≤ N := by
        simpa [countAt] using Finset.card_le_univ (Finset.univ.filter fun q : Fin N ↦ (st q).2 = y)
      have := hod_bdd y
      have : s * N + N ≤ t * N := by rw [← add_one_mul]; exact Nat.mul_le_mul_right N hst
      refine Finset.card_bij (fun p _ ↦ odom y + moveRank st p) ?_ ?_ ?_
      · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpU, hpy⟩
        rcases Finset.mem_filter.mp hpU with ⟨_, hpx, hnl⟩
        have := Finset.mem_range.mp (hbij.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpy, hnl⟩))
        have hbox := latticeBox_mono (M := t + s) (N := 2 * t) (by omega) (hpos p)
        have hklt : odom (st p).2 + moveRank st p < t * N := by rw [hpy]; omega
        simp only [Finset.mem_filter, Finset.mem_Ico]; refine ⟨⟨Nat.le_add_right _ _, by omega⟩, ?_⟩
        simp only [st', applyInc, hnl, Bool.false_eq_true, ite_false, siteIncFin] at hpx
        split_ifs at hpx with hmem <;> first
          | (simp only [dirFin, hpy] at hpx; exact (hmv_eq y _).symm.trans hpx)
          | exact (hmem ⟨hbox, hklt⟩).elim
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_filter.mp hp₁ with ⟨hp₁U, hp₁y⟩
        rcases Finset.mem_filter.mp hp₂ with ⟨hp₂U, hp₂y⟩
        exact hbij.2.1
          (Finset.mem_filter.mpr ⟨Finset.mem_univ p₁, hp₁y, (Finset.mem_filter.mp hp₁U).2.2⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ p₂, hp₂y, (Finset.mem_filter.mp hp₂U).2.2⟩)
          (Nat.add_left_cancel heq)
      · intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkIco, hkmv⟩
        rcases Finset.mem_Ico.mp hkIco with ⟨hk1, hk2⟩
        have hkr : k - odom y ∈ (Finset.range (countAt st y - 1) : Set ℕ) :=
          Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
        rcases hbij.2.2 hkr with ⟨p, hpM, hmr⟩; rcases Finset.mem_filter.mp hpM with ⟨_, hpy, hnl⟩
        have hadd : odom y + moveRank st p = k := by omega
        have hbox := latticeBox_mono (M := t + s) (N := 2 * t) (by omega) (hpos p)
        have hklt : odom (st p).2 + moveRank st p < t * N := by rw [hpy, hadd]; omega
        refine ⟨p, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_, hnl⟩, hpy⟩, hadd⟩
        simp only [st', applyInc, hnl, Bool.false_eq_true, ite_false, siteIncFin]
        split_ifs with hmem <;> first
          | (simp only [dirFin, hpy, hadd]; exact (hmv_eq y k).trans hkmv)
          | exact (hmem ⟨hbox, hklt⟩).elim
    rw [hcard_eq, ← stepCount_sub_eq_card_Ico _ _ _ (Nat.le_add_right _ _), ih_od y,
      excessOdom_succ, ih_cnt y]
private def stepWalkFin (d t : ℕ) (w : Fin t → Step d) : ℕ → Fin d → ℤ
  | 0 => 0
  | s + 1 => if hs : s < t then stepWalkFin d t w s + (w ⟨s, hs⟩).val else stepWalkFin d t w s
private lemma countAt_partRunFin_le (initPos : Fin N → Fin d → ℤ) (t : ℕ) (W : PartΩ d t N) :
    countAt (partRunFin initPos t W t) 0 ≤ 1 + (Finset.univ.filter
      (fun p : Fin N ↦ initPos p + stepWalkFin d t (fun j ↦ W (p, j)) t = 0)).card := by
  classical
  have hunlocked : ∀ s ≤ t, ∀ p : Fin N, (partRunFin initPos t W s p).1 = false →
      (partRunFin initPos t W s p).2 = initPos p + stepWalkFin d t (fun j ↦ W (p, j)) s := by
    intro s; induction s with
    | zero => intro _ _ _; simp [partRunFin, stepWalkFin]
    | succ s ih =>
      intro hst p hp; simp only [partRunFin, applyInc] at hp ⊢
      cases hnl : nextLocked (partRunFin initPos t W s) p <;> rw [hnl] at hp
      · have hp_prev : (partRunFin initPos t W s p).1 = false := by
          cases h : (partRunFin initPos t W s p).1 <;> simp_all [nextLocked]
        have hs_lt : s < t := Nat.lt_of_succ_le hst
        simp only [Bool.false_eq_true, ite_false, stepWalkFin, ih (Nat.le_of_succ_le hst) p hp_prev]
        split_ifs; rw [add_assoc]
      · simp at hp
  have hlock : ∀ s, AtMostOneLocked (partRunFin initPos t W s) :=
    Nat.rec (fun _ _ _ hp _ ↦ by simp [partRunFin] at hp) (fun _ ih ↦ atMostOneLocked_applyInc ih _)
  let st := partRunFin initPos t W t
  have := card_filter_bool (fun p : Fin N ↦ (st p).2 = 0) (fun p ↦ (st p).1)
  have : (Finset.univ.filter (fun p : Fin N ↦ (st p).2 = 0 ∧ (st p).1 = true)).card ≤ 1 :=
    Finset.card_le_one.mpr fun p hp q hq ↦
      hlock t p q ((Finset.mem_filter.mp hp).2.1.trans (Finset.mem_filter.mp hq).2.1.symm)
        (Finset.mem_filter.mp hp).2.2 (Finset.mem_filter.mp hq).2.2
  have : (Finset.univ.filter (fun p : Fin N ↦ (st p).2 = 0 ∧ (st p).1 = false)).card ≤
      (Finset.univ.filter (fun p : Fin N ↦
        initPos p + stepWalkFin d t (fun j ↦ W (p, j)) t = 0)).card :=
    Finset.card_le_card fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ p, by
      rw [← hunlocked t le_rfl p (Finset.mem_filter.mp hp).2.2, (Finset.mem_filter.mp hp).2.1]⟩
  change (Finset.univ.filter (fun p : Fin N ↦ (st p).2 = 0)).card ≤ _; omega
private lemma avg_partRunFin_sq_le (initPos : Fin N → Fin d → ℤ) (t M : ℕ)
    (hM : ∀ x, (Finset.univ.filter (fun p : Fin N ↦ initPos p = x)).card ≤ M) :
    (Fintype.card (PartΩ d t N) : ℝ)⁻¹ *
        ∑ W : PartΩ d t N, (countAt (partRunFin initPos t W t) 0 : ℝ) ^ 2 ≤
      1 + 3 * (M : ℝ) + (M : ℝ) ^ 2 := by
  classical
  have : Nonempty (Step d) := ⟨defaultStep d⟩
  let Ω := PartΩ d t N; let α := Fin t → Step d
  let ind (x : Fin d → ℤ) (w : α) : ℝ := if x + stepWalkFin d t w t = 0 then 1 else 0
  let Z (p : Fin N) (W : Ω) : ℝ := ind (initPos p) (fun j ↦ W (p, j))
  let q (x : Fin d → ℤ) : ℝ := (Fintype.card α : ℝ)⁻¹ * ∑ w : α, ind x w
  have hq0 (x) : 0 ≤ q x := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ by dsimp only [ind]; split_ifs <;> norm_num)
  have hZ_avg (p : Fin N) : (Fintype.card Ω : ℝ)⁻¹ * ∑ W : Ω, Z p W = q (initPos p) :=
    avg_comp_restrict (e := fun j : Fin t ↦ (p, j)) (fun _ _ h ↦ (Prod.mk.inj h).2)
      (ind (initPos p))
  have hZ_mul {p₁ p₂ : Fin N} (hne : p₁ ≠ p₂) :
      (Fintype.card Ω : ℝ)⁻¹ * ∑ W : Ω, Z p₁ W * Z p₂ W = q (initPos p₁) * q (initPos p₂) := by
    let e : Fin t ⊕ Fin t → Fin N × Fin t := Sum.elim (fun j ↦ (p₁, j)) (fun j ↦ (p₂, j))
    have he : Function.Injective e := by
      rintro (j₁ | j₁) (j₂ | j₂) h <;> simp only [e, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
        <;> first | exact congrArg _ h.2 | exact (hne h.1).elim | exact (hne h.1.symm).elim
    let G (v : Fin t ⊕ Fin t → Step d) : ℝ :=
      ind (initPos p₁) (v ∘ Sum.inl) * ind (initPos p₂) (v ∘ Sum.inr)
    refine (avg_comp_restrict he G).trans ?_
    let eProd := Equiv.sumArrowEquivProdArrow (Fin t) (Fin t) (Step d)
    rw [Fintype.card_congr eProd, Fintype.card_prod, ← Equiv.sum_comp eProd.symm,
      Fintype.sum_prod_type]
    have hG (p : α × α) : G (eProd.symm p) = ind (initPos p₁) p.1 * ind (initPos p₂) p.2 := rfl
    simp_rw [hG, ← Finset.mul_sum]; rw [← Finset.sum_mul, Nat.cast_mul, mul_inv]; dsimp only [q]
    ring
  have havg : (Fintype.card Ω : ℝ)⁻¹ * ∑ W : Ω, (1 + ∑ p : Fin N, Z p W) ^ 2 ≤
      1 + 3 * (∑ p : Fin N, q (initPos p)) + (∑ p : Fin N, q (initPos p)) ^ 2 := by
    simp_rw [show ∀ W, (1 + ∑ p : Fin N, Z p W) ^ 2 =
        1 + 2 * ∑ p : Fin N, Z p W + ∑ p₁ : Fin N, ∑ p₂ : Fin N, Z p₁ W * Z p₂ W from fun W ↦ by
      rw [add_sq, one_pow, mul_one, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum],
      Finset.sum_add_distrib]
    have h1 : (Fintype.card Ω : ℝ)⁻¹ * ∑ _W : Ω, (1 : ℝ) = 1 := by
      simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Ω))]
    have h2 : (Fintype.card Ω : ℝ)⁻¹ * ∑ W : Ω, (2 * ∑ p : Fin N, Z p W) =
        2 * ∑ p : Fin N, q (initPos p) := by
      rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc,
        Finset.mul_sum]
      exact congrArg (2 * ·) (Finset.sum_congr rfl fun p _ ↦ hZ_avg p)
    have h3 : (Fintype.card Ω : ℝ)⁻¹ * ∑ W : Ω, ∑ p₁ : Fin N, ∑ p₂ : Fin N, Z p₁ W * Z p₂ W ≤
        (∑ p : Fin N, q (initPos p)) + (∑ p : Fin N, q (initPos p)) ^ 2 := by
      rw [Finset.sum_comm, Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.mul_sum]
      calc ∑ p₁ : Fin N, (Fintype.card Ω : ℝ)⁻¹ * ∑ p₂ : Fin N, ∑ W : Ω, Z p₁ W * Z p₂ W
          ≤ ∑ p₁ : Fin N, (q (initPos p₁) + q (initPos p₁) * ∑ p₂ : Fin N, q (initPos p₂)) :=
            Finset.sum_le_sum fun p₁ _ ↦ by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ p₁)]
              have hdiag : (Fintype.card Ω : ℝ)⁻¹ * ∑ W : Ω, Z p₁ W * Z p₁ W = q (initPos p₁) := by
                simp_rw [show ∀ W, Z p₁ W * Z p₁ W = Z p₁ W from fun W ↦ by
                  dsimp only [Z, ind]; split_ifs <;> norm_num]; exact hZ_avg p₁
              rw [hdiag]; refine add_le_add le_rfl ?_
              rw [Finset.sum_congr rfl fun p₂ hp₂ ↦ hZ_mul (Finset.ne_of_mem_erase hp₂).symm]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                fun _ _ _ ↦ mul_nonneg (hq0 _) (hq0 _)
        _ = (∑ p₁ : Fin N, q (initPos p₁)) + (∑ p₁ : Fin N, q (initPos p₁)) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, sq]
    rw [mul_add, mul_add, h1, h2]; linarith
  have hS_le : ∑ p : Fin N, q (initPos p) ≤ (M : ℝ) := by
    simp only [q, ← Finset.mul_sum]; rw [Finset.sum_comm]
    calc (Fintype.card α : ℝ)⁻¹ * ∑ w : α, ∑ p : Fin N, ind (initPos p) w
        ≤ (Fintype.card α : ℝ)⁻¹ * ∑ _w : α, (M : ℝ) := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun w _ ↦ by
            have heq : (Finset.univ.filter fun p : Fin N ↦ initPos p + stepWalkFin d t w t = 0) =
                Finset.univ.filter fun p : Fin N ↦ initPos p = -stepWalkFin d t w t := by
              ext p; simp [add_eq_zero_iff_eq_neg]
            simpa [ind, Finset.sum_boole, heq] using
              (Nat.cast_le (α := ℝ)).mpr (hM (-stepWalkFin d t w t)))
          (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = (M : ℝ) := by simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := α))]
  have hS0 : 0 ≤ ∑ p : Fin N, q (initPos p) := Finset.sum_nonneg fun _ _ ↦ hq0 _
  calc (Fintype.card Ω : ℝ)⁻¹ * ∑ W : Ω, (countAt (partRunFin initPos t W t) 0 : ℝ) ^ 2
      ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ W : Ω, (1 + ∑ p : Fin N, Z p W) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun W _ ↦
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by
            have : ((Finset.univ.filter (fun p : Fin N ↦
              initPos p + stepWalkFin d t (fun j ↦ W (p, j)) t = 0)).card : ℝ) =
                ∑ p : Fin N, Z p W := by simp [Z, ind]
            rw [← this]; exact_mod_cast countAt_partRunFin_le initPos t W) 2)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ 1 + 3 * (∑ p : Fin N, q (initPos p)) + (∑ p : Fin N, q (initPos p)) ^ 2 := havg
    _ ≤ 1 + 3 * (M : ℝ) + (M : ℝ) ^ 2 := by nlinarith
end TrackedParticles

private lemma map_restrictBox_arwStackMeasure (d R K : ℕ) [NeZero d] (lam : ℝ) :
    (arwStackMeasure (latticeNeighbors d) lam).map
        (fun (ω : ARWStack (Fin d → ℤ)) (q : BoxIdx d R K) ↦
          incOfMove d q.1.val (ω.move q.1.val q.2.val)) =
      uniformOn (Set.univ : Set (BoxIdx d R K → Step d)) := by
  classical
  have : Nonempty (Step d) := ⟨defaultStep d⟩
  let μ := arwStackMeasure (latticeNeighbors d) lam
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  have hmeas_q (q : BoxIdx d R K) :
      Measurable (fun ω : ARWStack (Fin d → ℤ) ↦ incOfMove d q.1.val (ω.move q.1.val q.2.val)) :=
    (Measurable.of_discrete (f := incOfMove d q.1.val)).comp
      ((measurable_pi_apply q.2.val).comp ((measurable_pi_apply q.1.val).comp measurable_move))
  have hmarg (q : BoxIdx d R K) :
      μ.map (fun ω ↦ incOfMove d q.1.val (ω.move q.1.val q.2.val)) =
        uniformOn (Set.univ : Set (Step d)) := by
    refine Measure.ext_of_singleton fun s ↦ ?_
    rw [Measure.map_apply (hmeas_q q) (measurableSet_singleton s)]
    have hae : (fun ω : ARWStack (Fin d → ℤ) ↦ incOfMove d q.1.val (ω.move q.1.val q.2.val)) ⁻¹' {s}
        =ᵐ[μ] {ω | ω.move q.1.val q.2.val = q.1.val + s.val} := by
      refine (ae_move_mem_adj (latticeNeighbors_nonempty d) lam q.1.val q.2.val).mono fun ω hω ↦ ?_
      have := sub_mem_latticeNeighbors_zero hω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, incOfMove]; split_ifs
      exact ⟨fun heq ↦ eq_add_of_sub_eq' (congrArg Subtype.val heq),
        fun heq ↦ Subtype.ext (by simp [heq])⟩
    rw [measure_congr hae, measure_move_eq_inv_card (latticeNeighbors_nonempty d) lam
        (add_step_mem_latticeNeighbors q.1.val s),
      card_latticeNeighbors, uniformOn_univ, Measure.count_singleton]
    simp [Fintype.card_coe, card_latticeNeighbors, one_div]
  have hpi : Measure.pi (fun _ : BoxIdx d R K ↦ uniformOn (Set.univ : Set (Step d))) =
      uniformOn (Set.univ : Set (BoxIdx d R K → Step d)) := by
    refine Measure.ext_of_singleton fun f ↦ ?_
    have hsing : ({f} : Set (BoxIdx d R K → Step d)) = Set.univ.pi (fun i ↦ {f i}) := by
      ext g; simp [funext_iff]
    rw [hsing, Measure.pi_pi, ← hsing, uniformOn_univ, Measure.count_singleton]
    simp [uniformOn_univ, ENNReal.inv_pow, one_div]
  have hind : iIndepFun (fun q : BoxIdx d R K ↦
      fun ω : ARWStack (Fin d → ℤ) ↦ incOfMove d q.1.val (ω.move q.1.val q.2.val)) μ :=
    ((iIndepFun_move_uncurry (latticeNeighbors_nonempty d) lam).precomp
      (g := fun q : BoxIdx d R K ↦ (q.1.val, q.2.val))
      fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ h ↦ by
        simp only [Prod.mk.injEq] at h; exact Prod.ext (Subtype.ext h.1) (Fin.ext h.2)).comp
      (fun q ↦ incOfMove d q.1.val) (fun _ ↦ Measurable.of_discrete)
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun q ↦ (hmeas_q q).aemeasurable).mp hind, ← hpi]
  congr 1; funext q; exact hmarg q
private lemma integral_uniformOn_fintype {α : Type*} [Fintype α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (g : α → ℝ) :
    ∫ a, g a ∂uniformOn (Set.univ : Set α) = (Fintype.card α : ℝ)⁻¹ * ∑ a : α, g a := by
  have hmu : uniformOn (Set.univ : Set α) = ((Fintype.card α : ℝ≥0∞)⁻¹) • Measure.count :=
    Measure.ext_of_singleton fun a ↦ by simp [uniformOn_univ]
  rw [hmu, integral_smul_measure, integral_fintype Integrable.of_finite]
  simp [Measure.real, ENNReal.toReal_inv, smul_eq_mul]

/-- Uniform second-moment bound for the excess-jumping dynamics in every dimension `d ≥ 1`:
for any deterministic initial configuration `η₀ ≤ M` and any finite time `t`, the second moment of
`excessCount d η₀ ω t 0` is at most `1 + 3 * M + M ^ 2`. -/
theorem integral_excessCount_sq_le_of_bdd [NeZero d] (lam : ℝ) {M : ℕ}
    {η₀ : (Fin d → ℤ) → ℕ} (hη : ∀ x, η₀ x ≤ M) (t : ℕ) :
    ∫ ω, (excessCount d η₀ ω t 0 : ℝ) ^ 2 ∂arwStackMeasure (latticeNeighbors d) lam ≤
      1 + 3 * (M : ℝ) + (M : ℝ) ^ 2 := by
  classical
  have : Nonempty (Step d) := ⟨defaultStep d⟩
  let Ptype := {q : BoxIdx d t M // q.2.val < η₀ q.1.val}
  let N := Fintype.card Ptype; let eP : Ptype ≃ Fin N := Fintype.equivFin Ptype
  let initPos : Fin N → Fin d → ℤ := fun p ↦ (eP.symm p).1.1.val
  have hinit : ∀ p : Fin N, initPos p ∈ latticeBox d t := fun p ↦ (eP.symm p).1.1.2
  let η' : (Fin d → ℤ) → ℕ := fun x ↦ (Finset.univ.filter (fun p : Fin N ↦ initPos p = x)).card
  have hη'_eq (x : Fin d → ℤ) : η' x = if x ∈ latticeBox d t then η₀ x else 0 := by
    by_cases hx : x ∈ latticeBox d t
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, ← Finset.card_range (η₀ x)]
      refine Finset.card_bij (fun p _ ↦ (eP.symm p).1.2.val)
        (fun p hp ↦ Finset.mem_range.mpr ((Finset.mem_filter.mp hp).2 ▸ (eP.symm p).2))
        (fun p₁ hp₁ p₂ hp₂ heq ↦ eP.symm.injective (Subtype.ext (Prod.ext
          (Subtype.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm))
          (Fin.ext heq)))) fun j hj ↦ ?_
      have hjlt := Finset.mem_range.mp hj
      let q : Ptype := ⟨(⟨x, hx⟩, ⟨j, lt_of_lt_of_le hjlt (hη x)⟩), hjlt⟩
      exact ⟨eP q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [initPos, q]⟩, by simp [q]⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
      exact Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun p _ hpx ↦ hx (hpx ▸ hinit p))
  have hM' (x) : (Finset.univ.filter (fun p : Fin N ↦ initPos p = x)).card ≤ M := by
    change η' x ≤ M; rw [hη'_eq x]; split_ifs
    · exact hη x
    · exact Nat.zero_le M
  let φ : ARWStack (Fin d → ℤ) → SiteΩ d t N :=
    fun ω q ↦ incOfMove d q.1.val (ω.move q.1.val q.2.val)
  have hφ : Measurable φ := Measurable.of_eval fun q ↦
    (Measurable.of_discrete (f := incOfMove d q.1.val)).comp
      ((measurable_pi_apply q.2.val).comp ((measurable_pi_apply q.1.val).comp measurable_move))
  let gFin (dirFin : SiteΩ d t N) : ℝ := (countAt (siteRunFin initPos t dirFin t).2 0 : ℝ) ^ 2
  have hae_eq : (fun ω : ARWStack (Fin d → ℤ) ↦ (excessCount d η₀ ω t 0 : ℝ) ^ 2) =ᵐ[
      arwStackMeasure (latticeNeighbors d) lam] fun ω ↦ gFin (φ ω) := by
    filter_upwards [ae_forall_move_mem_adj (latticeNeighbors_nonempty d) lam] with ω hω
    have hloc := (excess_eq_of_eq_on_box (R := 0) (t := t) (η₁ := η₀) (η₂ := η')
      (ω₁ := ω) (ω₂ := ω) (fun y hy ↦ by rw [zero_add] at hy; simp [hη'_eq y, hy])
      (fun _ _ _ _ ↦ rfl) t le_rfl 0 (by simp)).2
    have hrun := (siteRunFin_eq_excess initPos t hinit hω t le_rfl).2 0
    simp only [gFin, φ, hloc, hrun]; rfl
  rw [integral_congr_ae hae_eq,
    ← integral_map hφ.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    map_restrictBox_arwStackMeasure d (2 * t) (t * N) lam, integral_uniformOn_fintype gFin,
    avg_siteRunFin_eq_avg_partRunFin initPos t hinit (fun st ↦ (countAt st 0 : ℝ) ^ 2)]
  exact avg_partRunFin_sq_le initPos t M hM'

/-! ### 4. All-dimension supercritical activity, critical density `≤ 1`, and `d = 3` witnesses -/

private lemma staysActive_ae_of_gt_one_of_bdd [NeZero d] (lam : ℝ)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ} (hν : IsErgodicInitialLawOfDensity d ν ζ) (hζ : 1 < ζ)
    {M : ℕ} (hbdd : ∀ᵐ η ∂ν, ∀ x, η x ≤ M) :
    ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2 := by
  let μ := arwStackMeasure (latticeNeighbors d) lam; let P := ν.prod μ
  have : IsProbabilityMeasure ν := hν.1.isProbabilityMeasure
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  have : IsProbabilityMeasure P := Measure.prod.instIsProbabilityMeasure ν μ
  rcases staysActive_ae_or_fixatesLocally_ae hν.1 lam with hact | hfix
  · exact hact
  · exfalso
    have hae_bdd : ∀ᵐ q ∂P, ∀ x, q.1 x ≤ M := Measure.quasiMeasurePreserving_fst.ae hbdd
    have hae_adj : ∀ᵐ q ∂P, ∀ x k, q.2.move x k ∈ latticeNeighbors d x :=
      Measure.quasiMeasurePreserving_snd.ae
        (ae_forall_move_mem_adj (latticeNeighbors_nonempty d) lam)
    let A (t : ℕ) : Set (ARWProd d) := {q | 1 < excessCount d q.1 q.2 t 0}
    have hA_meas (t : ℕ) : MeasurableSet (A t) :=
      measurable_excessCount t 0 (MeasurableSet.of_discrete (s := {n : ℕ | 1 < n}))
    set K : ℝ := 1 + 3 * (M : ℝ) + (M : ℝ) ^ 2; have hKpos : 0 < K := by positivity
    have hbound (t : ℕ) : (ζ - 1) ^ 2 ≤ K * P.real (A t) := by
      let X (q : ARWProd d) : ℝ := (excessCount d q.1 q.2 t 0 : ℝ)
      let I := (A t).indicator (fun _ ↦ (1 : ℝ))
      have hX_meas : Measurable X := measurable_from_top.comp (measurable_excessCount t 0)
      have hI_meas : Measurable I := measurable_const.indicator (hA_meas t)
      have hX_int : Integrable X P := integrable_natCast_of_ae_le (measurable_excessCount t 0)
        (hae_bdd.mono fun q h ↦ excessCount_le_of_bdd h q.2 t 0)
      have hX2_int : Integrable (fun q ↦ X q ^ 2) P := integrable_of_ae_nonneg_le
        (hX_meas.pow_const 2) (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hae_bdd.mono fun q h ↦ pow_le_pow_left₀ (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (excessCount_le_of_bdd h q.2 t 0)) 2)
      have hI2_int : Integrable (fun q ↦ I q ^ 2) P := integrable_of_ae_nonneg_le (C := 1)
        (hI_meas.pow_const 2) (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall fun _ ↦ by
          simp only [I, Set.indicator_apply]; split_ifs <;> norm_num)
      have hXI_int : Integrable (fun q ↦ X q * I q) P := integrable_of_ae_nonneg_le
        (hX_meas.mul hI_meas) (Filter.Eventually.of_forall fun _ ↦
          mul_nonneg (Nat.cast_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
        (hae_bdd.mono fun q h ↦ by
          simp only [I, Set.indicator_apply]; split_ifs
          · simpa using Nat.cast_le.mpr (excessCount_le_of_bdd h q.2 t 0)
          · rw [mul_zero]; positivity)
      have hζ_le : ζ ≤ 1 + ∫ q, X q * I q ∂P := by
        have hmean := integral_excessCount_eq_density lam hν hbdd t
        have hle := integral_mono hX_int
          (show Integrable (fun q ↦ (1 : ℝ) + X q * I q) P from (integrable_const 1).add hXI_int)
          fun q ↦ by
            simp only [I, Set.indicator_apply, A, Set.mem_ofPred_eq]; split_ifs with hgt
            · linarith
            · have : X q ≤ 1 := by simpa [X] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_not_lt hgt)
              linarith
        rw [integral_add (integrable_const (1 : ℝ)) hXI_int] at hle
        simp only [integral_const, probReal_univ, one_smul] at hle; linarith
      have hI2_eq : ∫ q, I q ^ 2 ∂P = P.real (A t) := by
        rw [show (fun q ↦ I q ^ 2) = (A t).indicator (fun _ ↦ (1 : ℝ)) from funext fun _ ↦ by
          simp only [I, Set.indicator_apply]; split_ifs <;> norm_num,
          integral_indicator_const _ (hA_meas t), smul_eq_mul, mul_one]
      have hX2_le : ∫ q, X q ^ 2 ∂P ≤ K := by
        rw [integral_prod _ hX2_int]
        simpa [integral_const, probReal_univ] using integral_mono_ae hX2_int.integral_prod_left
          (integrable_const _) (hbdd.mono fun _ hη ↦ integral_excessCount_sq_le_of_bdd lam hη t)
      let r : ℝ := (∫ q, X q * I q ∂P) / K
      have h0 : 0 ≤ ∫ q, (r * X q - I q) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have hs : Integrable (fun q ↦ r ^ 2 * X q ^ 2 - 2 * r * (X q * I q)) P :=
        (hX2_int.const_mul (r ^ 2)).sub (hXI_int.const_mul (2 * r))
      rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ show (r * X _ - I _) ^ 2 =
            (r ^ 2 * X _ ^ 2 - 2 * r * (X _ * I _)) + I _ ^ 2 by ring),
        integral_add hs hI2_int,
        integral_sub (hX2_int.const_mul (r ^ 2)) (hXI_int.const_mul (2 * r)),
        integral_const_mul, integral_const_mul, hI2_eq] at h0
      have hq : 0 ≤ r ^ 2 * K - 2 * r * (∫ q, X q * I q ∂P) + P.real (A t) := by
        nlinarith [sq_nonneg r]
      have hcs : (∫ q, X q * I q ∂P) ^ 2 ≤ K * P.real (A t) := by
        have := mul_nonneg hKpos.le hq
        have : K * (r ^ 2 * K - 2 * r * (∫ q, X q * I q ∂P) + P.real (A t)) =
            K * P.real (A t) - (∫ q, X q * I q ∂P) ^ 2 := by
          dsimp only [r]; field_simp [hKpos.ne']; ring
        linarith
      exact le_trans (pow_le_pow_left₀ (by linarith) (by linarith) 2) hcs
    have hA_zero : Tendsto (fun t ↦ P.real (A t)) atTop (𝓝 0) := by
      simp_rw [show ∀ t, P.real (A t) = ∫ q, (A t).indicator (fun _ ↦ (1 : ℝ)) q ∂P from fun t ↦ by
        rw [integral_indicator_const _ (hA_meas t), smul_eq_mul, mul_one]]
      simpa using tendsto_integral_of_dominated_convergence (F := fun t ↦ (A t).indicator fun _ ↦ 1)
        (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
        (fun t ↦ (measurable_const.indicator (hA_meas t)).aestronglyMeasurable) (integrable_const 1)
        (fun t ↦ Filter.Eventually.of_forall fun _ ↦ by
          simp only [Set.indicator_apply]; split_ifs <;> norm_num)
        (by filter_upwards [hfix, hae_adj] with q hqfix hqadj
            rcases eventually_excessCount_le_one_of_fixatesLocally hqadj hqfix with ⟨T₀, hT₀⟩
            exact tendsto_atTop_of_eventually_const (i₀ := T₀) fun t ht ↦ by
              simp [show q ∉ A t from by simp [A, not_lt.mpr (hT₀ t ht)]])
    have hle0 : (ζ - 1) ^ 2 ≤ 0 :=
      ge_of_tendsto (by simpa using hA_zero.const_mul K) (Filter.Eventually.of_forall hbound)
    linarith [sq_pos_of_pos (show 0 < ζ - 1 by linarith)]

/-- All-dimension supercritical activity above density `1`: for every `d ≥ 1`, every sleep rate
`lam : ℝ`, and every ergodic initial law `ν` of density `ζ > 1`, ARW on `ℤ^d` stays active almost
surely. -/
theorem arw_staysActive_ae_of_gt_one_all_dim [NeZero d] (lam : ℝ)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (hζ : 1 < ζ) :
    ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2 := by
  let trunc : ℕ → ((Fin d → ℤ) → ℕ) → ((Fin d → ℤ) → ℕ) := fun M η x ↦ min (η x) M
  have htrunc_meas (M : ℕ) : Measurable (trunc M) :=
    Measurable.of_eval fun x ↦ (measurable_pi_apply x).min measurable_const
  have htend : Tendsto (fun M : ℕ ↦ ∫ η, ((trunc M η 0 : ℕ) : ℝ) ∂ν) atTop (𝓝 ζ) := by
    rw [← ((isErgodicInitialLawOfDensity_iff d ν ζ).mp hν).2.2]
    exact tendsto_integral_of_dominated_convergence (fun η ↦ (η 0 : ℝ))
      (fun M ↦ (measurable_from_top.comp
        ((measurable_pi_apply 0).min measurable_const)).aestronglyMeasurable)
      ((isErgodicInitialLawOfDensity_iff d ν ζ).mp hν).2.1
      (fun M ↦ Filter.Eventually.of_forall fun η ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact Nat.cast_le.mpr (min_le_left _ _))
      (Filter.Eventually.of_forall fun η ↦
        tendsto_atTop_of_eventually_const (i₀ := η 0) fun M hM ↦ by simp [trunc, min_eq_left hM])
  rcases (htend.eventually (lt_mem_nhds hζ)).exists with ⟨M, hMζ⟩; let νM := ν.map (trunc M)
  have : IsProbabilityMeasure ν := hν.1.isProbabilityMeasure
  have : IsProbabilityMeasure νM :=
    (Measure.isProbabilityMeasure_map_iff (htrunc_meas M).aemeasurable).mpr inferInstance
  have hbddM : ∀ᵐ η ∂νM, ∀ x, η x ≤ M := by
    have hms : MeasurableSet {η : (Fin d → ℤ) → ℕ | ∀ x, η x ≤ M} := by
      rw [show {η : (Fin d → ℤ) → ℕ | ∀ x, η x ≤ M} = ⋂ x, {η | η x ≤ M} by ext; simp]
      exact MeasurableSet.iInter fun x ↦
        show MeasurableSet ((fun η : (Fin d → ℤ) → ℕ ↦ η x) ⁻¹' {n : ℕ | n ≤ M}) from
          measurable_pi_apply x MeasurableSet.of_discrete
    rw [ae_iff]; change (ν.map (trunc M)) ({η | ∀ x, η x ≤ M}ᶜ) = 0
    rw [Measure.map_apply (htrunc_meas M) hms.compl,
      show trunc M ⁻¹' {η | ∀ x, η x ≤ M}ᶜ = ∅ by ext; simp [trunc], measure_empty]
  have hνM_erg : IsErgodicLatticeShift d νM := (isErgodicLatticeShift_iff d).mpr
    ⟨inferInstance, fun h ↦ ⟨measurable_latticeShift h, by
        rw [Measure.map_map (measurable_latticeShift h) (htrunc_meas M),
          show latticeShift h ∘ trunc M = trunc M ∘ latticeShift h from rfl,
          ← Measure.map_map (htrunc_meas M) (measurable_latticeShift h),
          (hν.1.isLatticeShiftInvariant h).map_eq]⟩,
      fun s hs hinv ↦ by
        rw [Measure.map_apply (htrunc_meas M) hs]
        exact hν.1.measure_eq_zero_or_one (htrunc_meas M hs) fun h ↦ by
          ext η; exact Set.ext_iff.mp (hinv h) (trunc M η)⟩
  have hνM : IsErgodicInitialLawOfDensity d νM (∫ η, ((trunc M η 0 : ℕ) : ℝ) ∂ν) :=
    (isErgodicInitialLawOfDensity_iff d νM _).mpr
      ⟨hνM_erg, integrable_natCast_of_ae_le (measurable_pi_apply 0) (hbddM.mono fun _ h ↦ h 0),
        integral_map (htrunc_meas M).aemeasurable
          (measurable_from_top.comp (measurable_pi_apply 0)).aestronglyMeasurable⟩
  have hactM := staysActive_ae_of_gt_one_of_bdd lam hνM hMζ hbddM
  let μ := arwStackMeasure (latticeNeighbors d) lam
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  have hact_pull : ∀ᵐ q ∂ν.prod μ, StaysActive d (trunc M q.1) q.2 := by
    rw [ae_iff] at hactM ⊢; change (νM.prod μ) ({q | StaysActive d q.1 q.2}ᶜ) = 0 at hactM
    rwa [show νM.prod μ = (ν.prod μ).map (Prod.map (trunc M) id) by
        rw [← Measure.map_prod_map ν μ (htrunc_meas M) measurable_id, Measure.map_id],
      Measure.map_apply ((htrunc_meas M).prodMap measurable_id)
        (measurableSet_staysActive d).compl] at hactM
  exact hact_pull.mono fun _ hq ↦ hq.mono fun _ ↦ min_le_left _ _

/-- The ARW critical density is at most `1` in every dimension `d ≥ 1` and for every sleep rate
`lam : ℝ`. -/
theorem arw_criticalDensity_le_one_all_dim (d : ℕ) [NeZero d] (lam : ℝ) :
    arwCriticalDensity d lam ≤ 1 :=
  arwCriticalDensity_le_of_forall_staysActive d lam zero_le_one
    fun _ _ hν hζ ↦ arw_staysActive_ae_of_gt_one_all_dim lam hν hζ

/-- Supercritical activity in all dimensions `d ≥ 1`: every ergodic initial law whose density
strictly exceeds `arwCriticalDensity d lam` stays active almost surely. -/
theorem arw_supercritical_staysActive_all_dim (d : ℕ) [NeZero d] (lam : ℝ)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (hζ : arwCriticalDensity d lam < ζ) :
    ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2 :=
  staysActive_ae_of_arwCriticalDensity_lt d lam
    ⟨1, zero_le_one, fun _ _ hν' hζ' ↦ arw_staysActive_ae_of_gt_one_all_dim lam hν' hζ'⟩ hν hζ

/-- Non-degenerate positive and negative witnesses in dimension `d = 3` (strictly beyond the `d ≤ 2`
Pólya-recurrence regime): `0 ≤ arwCriticalDensity 3 1 ≤ 1`, constant density `2` stays active
almost surely, and constant density `0` fixates locally (and does not stay active) almost surely. -/
private theorem exists_nontrivial_arw_supercritical_dim3_witness :
    0 ≤ arwCriticalDensity 3 1 ∧ arwCriticalDensity 3 1 ≤ 1 ∧
    (∀ᵐ q ∂(Measure.dirac (fun _ : Fin 3 → ℤ ↦ (2 : ℕ))).prod
        (arwStackMeasure (latticeNeighbors 3) 1), StaysActive 3 q.1 q.2) ∧
    (∀ᵐ q ∂(Measure.dirac (fun _ : Fin 3 → ℤ ↦ (0 : ℕ))).prod
        (arwStackMeasure (latticeNeighbors 3) 1), FixatesLocally 3 q.1 q.2) ∧
    ¬ (∀ᵐ q ∂(Measure.dirac (fun _ : Fin 3 → ℤ ↦ (0 : ℕ))).prod
        (arwStackMeasure (latticeNeighbors 3) 1), StaysActive 3 q.1 q.2) := by
  have hle1 := arw_criticalDensity_le_one_all_dim 3 1
  have hact2 := arw_supercritical_staysActive_all_dim 3 1
    (isErgodicInitialLawOfDensity_dirac_const 3 2) (lt_of_le_of_lt hle1 (by norm_num))
  have hfix0 := fixatesLocally_ae_of_density_zero
    (by simpa using isErgodicInitialLawOfDensity_dirac_const 3 0) 1
  have hnotact0 := (staysActive_ae_iff_not_fixatesLocally_ae
    (isErgodicLatticeShift_dirac_const 3 (0 : ℕ)) 1).not.mpr (not_not.mpr hfix0)
  exact ⟨arwCriticalDensity_nonneg 3 1, hle1, hact2, hfix0, hnotact0⟩

end PaperLib.ProbabilityTheory
