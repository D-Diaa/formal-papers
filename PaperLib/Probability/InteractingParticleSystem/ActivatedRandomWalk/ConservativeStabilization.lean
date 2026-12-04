/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.Abelian
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.InfiniteVolume
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.StackMeasure
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.State
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Data.List.Chain
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.Stabilization
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Conservative Finite-Graph Stabilization and Torus Universality for Activated Random Walk

This module develops conservative finite-graph activated random walk (ARW) on `V` (`Finset.univ`)
without boundary killing, the nearest-neighbor discrete torus `Fin d → ZMod L`, and the
Levine–Silvestri dense indistinguishability conjecture under standard Lean axioms.

## Main declarations

- **Connectivity and conservative mass balance**: `IsAdjConnected`, `isAdjConnected_def`,
  `isAdjConnected_iff`, `sum_particleCount_toppleOn_univ`,
  `sum_sleepCount_toppleOn_univ_of_isStabilizingSeq`, `totalSleepingCount_univ_eq_sum`,
  `not_stabilizesOn_univ_of_card_lt_sum`, `exists_leastActionMoveOdometer_univ_eq_top`,
  `sum_leastActionMoveOdometer_univ_eq_top`, `leastActionMoveOdometer_univ_eq_top`,
  `leastActionFlatOdometer_univ_eq_top`.
- **Conservative stabilization and reachability**: `ae_stabilizesOn_univ_of_sum_le_card`,
  `measure_sleepField_univ_eq_pos`.
- **Discrete torus, conjecture, and witness**: `torusNeighbors`, `torusNeighbors_def`,
  `mem_torusNeighbors`, `torusNeighbors_nonempty`, `torusNeighbors_symm`, `torusNeighbors_add`,
  `isAdjConnected_torusNeighbors`, `torusSleepLaw`, `torusSleepLaw_def`,
  `instIsProbabilityMeasureTorusSleepLaw`, `ARWDenseIndistinguishableConjecture`,
  `arwDenseIndistinguishableConjecture_def`, `arwDenseIndistinguishableConjecture_iff`,
  `exists_nontrivial_conservativeStabilization_witness`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Directed adjacency connectivity and conservative mass conservation -/

/-- Strong directed connectivity of a finite out-neighborhood map `adj : V → Finset V`: every pair
of vertices `x, y : V` is joined by a finite `adj`-chain starting at `x` and ending at `y`. -/
def IsAdjConnected {V : Type*} (adj : V → Finset V) : Prop :=
  ∀ x y : V, ∃ p : List V, p.IsChain (fun u v ↦ v ∈ adj u) ∧ p.head? = some x ∧ p.getLast? = some y

/-- Definitional expansion of `IsAdjConnected`. -/
theorem isAdjConnected_def {V : Type*} (adj : V → Finset V) :
    IsAdjConnected adj = ∀ x y : V, ∃ p : List V,
      p.IsChain (fun u v ↦ v ∈ adj u) ∧ p.head? = some x ∧ p.getLast? = some y := by rfl

/-- Characterization of `IsAdjConnected` via directed `adj`-chains between all vertex pairs. -/
@[simp]
theorem isAdjConnected_iff {V : Type*} {adj : V → Finset V} :
    IsAdjConnected adj ↔ ∀ x y : V, ∃ p : List V,
      p.IsChain (fun u v ↦ v ∈ adj u) ∧ p.head? = some x ∧ p.getLast? = some y := by rfl

private lemma sum_eq_of_eq_off_pair {V : Type*} [Fintype V] {x y : V} (hxy : x ≠ y)
    (f g : V → ℕ) (hfg : ∀ z, z ≠ x → z ≠ y → f z = g z) :
    (∑ z : V, f z) + (g x + g y) = (∑ z : V, g z) + (f x + f y) := by
  classical
  have hy : y ∈ (Finset.univ : Finset V).erase x :=
    Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩
  have hcongr : ∑ z ∈ (Finset.univ.erase x).erase y, f z =
      ∑ z ∈ (Finset.univ.erase x).erase y, g z :=
    Finset.sum_congr rfl fun z hz ↦
      hfg z (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1 (Finset.mem_erase.mp hz).1
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ x),
    ← Finset.add_sum_erase (Finset.univ.erase x) f hy,
    ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ x),
    ← Finset.add_sum_erase (Finset.univ.erase x) g hy, hcongr]; omega

section FiniteMass
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma restrictConfig_univ (η : V → ARWState) :
    restrictConfig (Finset.univ : Finset V) η = η := by ext z; simp

private lemma sum_particleCount_applyInstr {x : V} (ι : ARWInstr V) {η : V → ARWState}
    (hx : (η x).IsActive) :
    ∑ z : V, (applyInstr x ι η z).particleCount = ∑ z : V, (η z).particleCount := by
  cases ι with
  | sleep => simp
  | move y =>
    rw [applyInstr_move]; by_cases hxy : x = y
    · subst hxy; rw [moveTrans_self_of_isActive hx]
    · have hpair := sum_eq_of_eq_off_pair hxy (fun z ↦ (moveTrans x y η z).particleCount)
        (fun z ↦ (η z).particleCount) fun z hzx hzy ↦ by rw [moveTrans_apply_of_ne hzx hzy]
      rw [moveTrans_apply_self hxy, moveTrans_apply_target hxy,
        ARWState.particleCount_subActive hx, ARWState.particleCount_addActive] at hpair
      rcases ARWState.isActive_iff_exists.mp hx with ⟨n, hn⟩; rw [hn] at hpair; simp at hpair; omega

/-- Conservative mass invariance: along any legal firing word `α` on `Finset.univ`, the total
particle count across `V` equals the initial total particle count. -/
theorem sum_particleCount_toppleOn_univ {ω : ARWStack V} {η₀ : V → ARWState} {α : List V}
    (hα : IsLegalSeq Finset.univ ω η₀ α) :
    ∑ x : V, (toppleOn Finset.univ ω η₀ α x).particleCount = ∑ x : V, (η₀ x).particleCount := by
  induction α with
  | nil => simp
  | cons x α ih =>
    rcases (isLegalSeq_cons Finset.univ ω η₀ x α).mp hα with ⟨hα', _, hxact⟩
    rw [toppleOn_cons, restrictConfig_univ, sum_particleCount_applyInstr _ hxact, ih hα']

/-- Upon stabilization on `Finset.univ` via `β`, the total sleeping count equals the initial total
particle count. -/
theorem sum_sleepCount_toppleOn_univ_of_isStabilizingSeq {ω : ARWStack V} {η₀ : V → ARWState}
    {β : List V} (hβ : IsStabilizingSeq Finset.univ ω η₀ β) :
    ∑ x : V, (toppleOn Finset.univ ω η₀ β x).sleepCount = ∑ x : V, (η₀ x).particleCount := by
  rcases (isStabilizingSeq_iff Finset.univ ω η₀ β).mp hβ with ⟨hleg, hstab⟩
  rw [← sum_particleCount_toppleOn_univ hleg]
  exact Finset.sum_congr rfl fun x hx ↦ (particleCount_eq_sleepCount_of_isStableOn hstab hx).symm

/-- For an all-active initial profile `η₀ : V → ℕ` that stabilizes on `Finset.univ`,
`totalSleepingCount Finset.univ η₀ ω` equals `∑ x : V, η₀ x`. -/
theorem totalSleepingCount_univ_eq_sum {ω : ARWStack V} {η₀ : V → ℕ}
    (hstab : StabilizesOn Finset.univ ω (initConfig η₀)) :
    totalSleepingCount Finset.univ η₀ ω = ∑ x : V, η₀ x := by
  rcases (stabilizesOn_iff Finset.univ ω (initConfig η₀)).mp hstab with ⟨β, hβ⟩
  rw [totalSleepingCount_def, Finset.sum_congr rfl fun x _ ↦ sleepField_eq_of_isStabilizingSeq hβ x,
    sum_sleepCount_toppleOn_univ_of_isStabilizingSeq hβ]
  exact Finset.sum_congr rfl fun x _ ↦ particleCount_initConfig η₀ x

/-- Deterministic supercritical non-stabilization: if the initial particle count exceeds
`Fintype.card V`, then `(ω, η₀)` cannot stabilize on `Finset.univ`. -/
theorem not_stabilizesOn_univ_of_card_lt_sum {ω : ARWStack V} {η₀ : V → ARWState}
    (hgt : Fintype.card V < ∑ x : V, (η₀ x).particleCount) :
    ¬ StabilizesOn Finset.univ ω η₀ := fun hstab ↦ by
  rcases (stabilizesOn_iff Finset.univ ω η₀).mp hstab with ⟨β, hβ⟩
  have hsum := sum_sleepCount_toppleOn_univ_of_isStabilizingSeq hβ
  have hle : ∑ x : V, (toppleOn Finset.univ ω η₀ β x).sleepCount ≤ Fintype.card V :=
    (Finset.sum_le_sum fun _ _ ↦ ARWState.sleepCount_le_one _).trans (by simp)
  omega

private lemma moveOdom_eq_top_of_flatOdom_eq_top {ω : ARWStack V} {η₀ : V → ARWState} {x : V}
    (hflat : leastActionFlatOdometer Finset.univ η₀ ω x = ⊤) :
    leastActionMoveOdometer Finset.univ η₀ ω x = ⊤ := by
  by_contra hne; have hM := (ENat.natCast_toNat hne).symm
  have hbd : leastActionFlatOdometer Finset.univ η₀ ω x ≤
      (blockStart (ω.sleep x) ((leastActionMoveOdometer Finset.univ η₀ ω x).toNat + 1) : ℕ∞) := by
    rw [leastActionFlatOdometer_def]; refine iSup₂_le fun α hα ↦ ?_
    have hbi : blockIndex (ω.sleep x) (wordOdom α x) ≤
        (leastActionMoveOdometer Finset.univ η₀ ω x).toNat := ENat.natCast_le_natCast.mp <| by
      rw [← hM, leastActionMoveOdometer_def]
      exact le_iSup₂ (f := fun β _ ↦ (blockIndex (ω.sleep x) (wordOdom β x) : ℕ∞)) α hα
    exact ENat.natCast_le_natCast.mpr ((Nat.le_of_lt (lt_blockStart_blockIndex_succ _ _)).trans
      ((blockStart_strictMono (ω.sleep x)).monotone (Nat.succ_le_succ hbi)))
  rw [hflat] at hbd; exact absurd (top_le_iff.mp hbd) (ENat.natCast_ne_top _)

/-- In the supercritical regime `Fintype.card V < ∑ x, (η₀ x).particleCount`, at least one vertex
has infinite extended movement odometer `leastActionMoveOdometer Finset.univ η₀ ω x = ⊤`. -/
theorem exists_leastActionMoveOdometer_univ_eq_top {ω : ARWStack V} {η₀ : V → ARWState}
    (hgt : Fintype.card V < ∑ x : V, (η₀ x).particleCount) :
    ∃ x : V, leastActionMoveOdometer Finset.univ η₀ ω x = ⊤ := by
  have hns := not_stabilizesOn_univ_of_card_lt_sum (ω := ω) hgt
  rw [stabilizesOn_iff_forall_leastActionFlatOdometer_lt_top] at hns; push Not at hns
  rcases hns with ⟨x, _, htop⟩; exact ⟨x, moveOdom_eq_top_of_flatOdom_eq_top (top_le_iff.mp htop)⟩

/-- In the supercritical regime `Fintype.card V < ∑ x, (η₀ x).particleCount`, the total extended
movement odometer across `V` is `⊤`. -/
theorem sum_leastActionMoveOdometer_univ_eq_top {ω : ARWStack V} {η₀ : V → ARWState}
    (hgt : Fintype.card V < ∑ x : V, (η₀ x).particleCount) :
    ∑ x : V, leastActionMoveOdometer Finset.univ η₀ ω x = ⊤ := by
  rcases exists_leastActionMoveOdometer_univ_eq_top (ω := ω) hgt with ⟨x, hx⟩
  exact top_le_iff.mp (hx ▸ Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ x))

private lemma particleCount_univ_site_balance {ω : ARWStack V} {η₀ : V → ARWState} {α : List V}
    (hα : IsLegalSeq Finset.univ ω η₀ α) (x : V) :
    (η₀ x).particleCount + ∑ y : V, stepCount ω.move y x (blockIndex (ω.sleep y) (wordOdom α y)) =
      (toppleOn Finset.univ ω η₀ α x).particleCount + blockIndex (ω.sleep x) (wordOdom α x) := by
  induction α with
  | nil => simp
  | cons w α ih =>
    rcases (isLegalSeq_cons Finset.univ ω η₀ w α).mp hα with ⟨hα', _, hwact⟩; have hprev := ih hα'
    cases hι : flatInstr (ω.move w) (ω.sleep w) (wordOdom α w) with
    | sleep =>
      have hbi (y : V) : blockIndex (ω.sleep y) (wordOdom (w :: α) y) =
          blockIndex (ω.sleep y) (wordOdom α y) := by
        by_cases h : w = y
        · subst h; rw [wordOdom_cons_self, blockIndex_succ_of_flatInstr_sleep hι]
        · rw [wordOdom_cons_of_ne h]
      simp_rw [hbi]
      rwa [toppleOn_cons, restrictConfig_univ, hι, applyInstr_sleep, particleCount_sleepTrans]
    | move v =>
      have hv := ((flatInstr_eq_move_iff (ω.move w) (ω.sleep w) (wordOdom α w) v).mp hι).2
      have hbw : blockIndex (ω.sleep w) (wordOdom (w :: α) w) =
          blockIndex (ω.sleep w) (wordOdom α w) + 1 :=
        wordOdom_cons_self w α ▸ blockIndex_succ_of_flatInstr_move hι
      have hsum : ∑ y : V, stepCount ω.move y x (blockIndex (ω.sleep y) (wordOdom (w :: α) y)) =
          (∑ y : V, stepCount ω.move y x (blockIndex (ω.sleep y) (wordOdom α y))) +
            if v = x then 1 else 0 := by
        rw [Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) ↦ (by
          by_cases h : y = w <;> [ (subst h; rw [hbw, stepCount_succ, hv]; simp);
            simp [wordOdom_cons_of_ne (Ne.symm h), h] ] :
          stepCount ω.move y x (blockIndex (ω.sleep y) (wordOdom (w :: α) y)) =
            stepCount ω.move y x (blockIndex (ω.sleep y) (wordOdom α y)) +
              if y = w then (if v = x then 1 else 0) else 0),
          Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
      rw [hsum, toppleOn_cons, restrictConfig_univ, hι, applyInstr_move]
      by_cases hwx : x = w <;> by_cases hvx : v = x
      · subst hwx hvx; simp only [↓reduceIte]; rw [hbw, moveTrans_self_of_isActive hwact]; omega
      · subst hwx; simp only [hvx, ↓reduceIte]
        rw [hbw, moveTrans_apply_self (Ne.symm hvx), ARWState.particleCount_subActive hwact]
        rcases ARWState.isActive_iff_exists.mp hwact with ⟨n, hn⟩; simp [hn] at hprev ⊢; omega
      · subst hvx; simp only [↓reduceIte]
        rw [wordOdom_cons_of_ne (Ne.symm hwx), moveTrans_apply_target (Ne.symm hwx),
          ARWState.particleCount_addActive]; omega
      · simp only [hvx, ↓reduceIte]
        rw [wordOdom_cons_of_ne (Ne.symm hwx), moveTrans_apply_of_ne hwx (Ne.symm hvx)]; omega

private lemma moveOdom_step_top {ω : ARWStack V} {η₀ : V → ARWState} {u v : V}
    (htend : Tendsto (stepCount ω.move u v) atTop atTop)
    (hu : leastActionMoveOdometer Finset.univ η₀ ω u = ⊤) :
    leastActionMoveOdometer Finset.univ η₀ ω v = ⊤ := by
  by_contra hne; let B : ℕ := (leastActionMoveOdometer Finset.univ η₀ ω v).toNat
  have hB : leastActionMoveOdometer Finset.univ η₀ ω v = (B : ℕ∞) := (ENat.natCast_toNat hne).symm
  let S₀ : ℕ := ∑ w : V, (η₀ w).particleCount
  rcases (tendsto_stepCount_iff_forall_exists ω u v).mp htend (S₀ + B) with ⟨M, hM⟩
  have hexα : ∃ α : List V, IsLegalSeq Finset.univ ω η₀ α ∧
      M ≤ blockIndex (ω.sleep u) (wordOdom α u) := by
    by_contra hno; push Not at hno
    have hle : leastActionMoveOdometer Finset.univ η₀ ω u ≤ (M : ℕ∞) := by
      rw [leastActionMoveOdometer_def]
      exact iSup₂_le fun α hα ↦ ENat.natCast_le_natCast.mpr (le_of_lt (hno α hα))
    rw [hu] at hle; exact absurd (top_le_iff.mp hle) (ENat.natCast_ne_top _)
  rcases hexα with ⟨α, hα, hαM⟩
  have hbal := particleCount_univ_site_balance hα v
  have hpc : (toppleOn Finset.univ ω η₀ α v).particleCount ≤ S₀ :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)).trans
      (sum_particleCount_toppleOn_univ hα).le
  have hbv : blockIndex (ω.sleep v) (wordOdom α v) ≤ B := ENat.natCast_le_natCast.mp <| by
    rw [← hB, leastActionMoveOdometer_def]
    exact le_iSup₂ (f := fun β _ ↦ (blockIndex (ω.sleep v) (wordOdom β v) : ℕ∞)) α hα
  have hin := (stepCount_mono ω.move u v hαM).trans (Finset.single_le_sum
    (f := fun y ↦ stepCount ω.move y v (blockIndex (ω.sleep y) (wordOdom α y)))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u))
  omega

/-- On a strongly connected graph where every directed edge `y ∈ adj x` is taken infinitely often,
supercritical initial mass `Fintype.card V < ∑ x, (η₀ x).particleCount` forces
`leastActionMoveOdometer Finset.univ η₀ ω z = ⊤` at every vertex `z : V`. -/
theorem leastActionMoveOdometer_univ_eq_top {adj : V → Finset V} (hconn : IsAdjConnected adj)
    {ω : ARWStack V} (htend : ∀ x : V, ∀ y ∈ adj x, Tendsto (stepCount ω.move x y) atTop atTop)
    {η₀ : V → ARWState} (hgt : Fintype.card V < ∑ x : V, (η₀ x).particleCount) (z : V) :
    leastActionMoveOdometer Finset.univ η₀ ω z = ⊤ := by
  rcases exists_leastActionMoveOdometer_univ_eq_top (ω := ω) hgt with ⟨x₀, hx₀⟩
  rcases hconn x₀ z with ⟨p, hch, hhd, hlt⟩
  suffices ∀ (q : List V), q.IsChain (fun u v ↦ v ∈ adj u) →
      ∀ a b : V, q.head? = some a → q.getLast? = some b →
        leastActionMoveOdometer Finset.univ η₀ ω a = ⊤ →
        leastActionMoveOdometer Finset.univ η₀ ω b = ⊤ from this p hch x₀ z hhd hlt hx₀
  intro q; induction q with
  | nil => intro _ _ _ h _; simp at h
  | cons u r ih =>
    intro hqr a b ha hb htop; simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
    rcases r with _ | ⟨v, s⟩
    · simp only [List.getLast?_singleton, Option.some.injEq] at hb; subst hb; exact htop
    · rw [List.isChain_cons_cons] at hqr
      exact ih hqr.2 v b rfl (by simpa using hb) (moveOdom_step_top (htend u v hqr.1) htop)

/-- On a strongly connected graph where every directed edge `y ∈ adj x` is taken infinitely often,
supercritical initial mass `Fintype.card V < ∑ x, (η₀ x).particleCount` forces
`leastActionFlatOdometer Finset.univ η₀ ω z = ⊤` at every vertex `z : V`. -/
theorem leastActionFlatOdometer_univ_eq_top {adj : V → Finset V} (hconn : IsAdjConnected adj)
    {ω : ARWStack V} (htend : ∀ x : V, ∀ y ∈ adj x, Tendsto (stepCount ω.move x y) atTop atTop)
    {η₀ : V → ARWState} (hgt : Fintype.card V < ∑ x : V, (η₀ x).particleCount) (z : V) :
    leastActionFlatOdometer Finset.univ η₀ ω z = ⊤ := by
  refine top_le_iff.mp (leastActionMoveOdometer_univ_eq_top hconn htend hgt z ▸ ?_)
  rw [leastActionMoveOdometer_def, leastActionFlatOdometer_def]
  exact iSup₂_le fun α hα ↦ le_trans (ENat.natCast_le_natCast.mpr
    ((le_blockStart (ω.sleep z) _).trans (blockStart_blockIndex_le (ω.sleep z) _)))
    (le_iSup₂ (f := fun β _ ↦ (wordOdom β z : ℕ∞)) α hα)

end FiniteMass

/-! ### 2. Flattened instruction cylinder probabilities -/

section FlatCylinder

/-- Finite enumeration of `ARWInstr V` when `V` is finite. -/
local instance instFintypeARWInstr {V : Type*} [Fintype V] : Fintype (ARWInstr V) :=
  Fintype.ofEquiv (Option V)
    { toFun := fun o ↦ o.elim .sleep .move
      invFun := fun | .sleep => none | .move y => some y
      left_inv := fun o ↦ by cases o <;> rfl
      right_inv := fun ι ↦ by cases ι <;> rfl }

private noncomputable def instrProb {V : Type*} [DecidableEq V] (adj : V → Finset V) (lam : ℝ)
    (x : V) : ARWInstr V → ℝ≥0∞
  | .sleep => ENNReal.ofReal (lam / (1 + lam))
  | .move y => if y ∈ adj x then ENNReal.ofReal (1 / (1 + lam)) * ((adj x).card : ℝ≥0∞)⁻¹ else 0

private lemma forall_lt_flatInstr_eq_sleep_iff {V : Type*} (ξ₀ : ℕ → V) (g₀ : ℕ → ℕ) (n : ℕ) :
    (∀ t < n, flatInstr ξ₀ g₀ t = .sleep) ↔ n ≤ g₀ 0 := by
  refine ⟨fun h ↦ ?_, fun hn t ht ↦ ?_⟩
  · by_contra hlt; have hm := flatInstr_blockStart_add_eq_move ξ₀ g₀ 0
    rw [blockStart_zero, zero_add] at hm
    exact absurd (h (g₀ 0) (by omega)) (by rw [hm]; intro hc; cases hc)
  · simpa [blockStart_zero] using
      flatInstr_blockStart_add_eq_sleep ξ₀ g₀ (m := 0) (r := t) (lt_of_lt_of_le ht hn)

private lemma forall_lt_flatInstr_split_move {V : Type*} (ξ₀ : ℕ → V) (g₀ : ℕ → ℕ)
    {n k : ℕ} {y : V} {ι : ℕ → ARWInstr V} (hk : k < n)
    (hs : ∀ t < k, ι t = .sleep) (hm : ι k = .move y) :
    (∀ t < n, flatInstr ξ₀ g₀ t = ι t) ↔
      ξ₀ 0 = y ∧ g₀ 0 = k ∧ ∀ r < n - (k + 1),
        flatInstr (fun j ↦ ξ₀ (1 + j)) (fun j ↦ g₀ (1 + j)) r = ι (k + 1 + r) := by
  refine ⟨fun hall ↦ ?_, fun ⟨hy0, hg0, htail⟩ t ht ↦ ?_⟩
  · have hgk : k ≤ g₀ 0 := (forall_lt_flatInstr_eq_sleep_iff ξ₀ g₀ k).mp
      fun t ht ↦ by rw [hall t (lt_trans ht hk), hs t ht]
    have hg0 : g₀ 0 = k := by
      by_contra hne
      have hsleep : flatInstr ξ₀ g₀ k = .sleep := by
        simpa [blockStart_zero] using flatInstr_blockStart_add_eq_sleep ξ₀ g₀ (m := 0) (by omega)
      rw [hall k hk, hm] at hsleep; cases hsleep
    have hmv := flatInstr_blockStart_add_eq_move ξ₀ g₀ 0
    rw [blockStart_zero, zero_add, hg0, hall k hk, hm] at hmv
    refine ⟨(ARWInstr.move.inj hmv).symm, hg0, fun r hr ↦ ?_⟩
    rw [← flatInstr_shift ξ₀ g₀ 1 r, blockStart_succ, blockStart_zero, zero_add, hg0]
    exact hall (k + 1 + r) (by omega)
  · subst hy0; by_cases htk : t < k
    · rw [hs t htk]
      simpa [blockStart_zero] using flatInstr_blockStart_add_eq_sleep ξ₀ g₀ (m := 0) (hg0 ▸ htk)
    · by_cases hteq : t = k
      · subst hteq; rw [hm]
        simpa [blockStart_zero, hg0] using flatInstr_blockStart_add_eq_move ξ₀ g₀ 0
      · have hb1 : blockStart g₀ 1 = k + 1 := by
          rw [blockStart_succ, blockStart_zero, zero_add, hg0]
        rw [show t = blockStart g₀ 1 + (t - (k + 1)) by omega,
          flatInstr_shift, htail (t - (k + 1)) (by omega)]
        exact congrArg ι (by omega)

private lemma measure_sleep_ge_eq {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V]
    {adj : V → Finset V} (hadj : ∀ x, (adj x).Nonempty) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : V) (r tail : ℕ) :
    arwStackMeasure adj lam {ω | tail ≤ ω.sleep x r} =
      (ENNReal.ofReal (lam / (1 + lam))) ^ tail := by
  have hm : Measurable (fun ω : ARWStack V ↦ ω.sleep x r) :=
    (measurable_pi_apply r).comp ((measurable_pi_apply x).comp measurable_sleep)
  rw [show {ω : ARWStack V | tail ≤ ω.sleep x r} = (fun ω ↦ ω.sleep x r) ⁻¹' {k | tail ≤ k}
      from rfl, ← Measure.map_apply hm MeasurableSet.of_discrete,
    map_sleep_eval_arwStackMeasure hadj lam x r]
  have hr := TauCeti.Probability.geometricMeasure_real_Ici (sleepSuccessProb_ne_zero lam) tail
  rw [one_sub_sleepSuccessProb_coe hlam] at hr
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, hr,
    ENNReal.ofReal_pow (div_nonneg hlam (by linarith))]

section SingleSiteCyl
variable {V : Type*} [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

private lemma move_single_prob {adj : V → Finset V} (hadj : ∀ x, (adj x).Nonempty)
    (lam : ℝ) (x y : V) (j : ℕ) :
    arwStackMeasure adj lam {ω | ω.move x j = y} =
      if y ∈ adj x then ((adj x).card : ℝ≥0∞)⁻¹ else 0 := by
  by_cases hy : y ∈ adj x <;>
    simp [hy, measure_move_eq_inv_card, measure_move_eq_zero_of_notMem, hadj]

private lemma exists_site_flat_cyl {adj : V → Finset V} (hadj : ∀ x, (adj x).Nonempty)
    {lam : ℝ} (hlam : 0 ≤ lam) (x : V) :
    ∀ (n : ℕ) (ι : ℕ → ARWInstr V), ∃ (r : ℕ) (ym : ℕ → V) (gs : ℕ → ℕ) (tail : ℕ),
      (∀ (ξ₀ : ℕ → V) (g₀ : ℕ → ℕ), (∀ t < n, flatInstr ξ₀ g₀ t = ι t) ↔
        (∀ j < r, ξ₀ j = ym j) ∧ (∀ j < r, g₀ j = gs j) ∧ tail ≤ g₀ r) ∧
      (∏ j ∈ Finset.range r, arwStackMeasure adj lam {ω | ω.move x j = ym j}) *
        ((∏ j ∈ Finset.range r, arwStackMeasure adj lam {ω | ω.sleep x j = gs j}) *
          arwStackMeasure adj lam {ω | tail ≤ ω.sleep x r}) =
        ∏ t ∈ Finset.range n, instrProb adj lam x (ι t) := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ι; by_cases hall : ∀ t < n, ι t = .sleep
    · refine ⟨0, fun _ ↦ x, fun _ ↦ 0, n, fun ξ₀ g₀ ↦ ?_, ?_⟩
      · rw [show ((∀ t < n, flatInstr ξ₀ g₀ t = ι t) ↔ ∀ t < n, flatInstr ξ₀ g₀ t = .sleep) from
          ⟨fun h t ht ↦ h t ht ▸ hall t ht, fun h t ht ↦ (hall t ht).symm ▸ h t ht⟩,
          forall_lt_flatInstr_eq_sleep_iff]; simp
      · rw [Finset.range_zero, Finset.prod_empty, Finset.prod_empty, one_mul, one_mul,
          measure_sleep_ge_eq hadj hlam x 0 n,
          Finset.prod_congr rfl fun t ht ↦ by rw [hall t (Finset.mem_range.mp ht), instrProb],
          Finset.prod_const, Finset.card_range]
    · push Not at hall; let k := Nat.find hall; have hk : k < n := (Nat.find_spec hall).1
      have hs (t : ℕ) (ht : t < k) : ι t = .sleep := by
        by_contra hne; exact Nat.find_min hall ht ⟨lt_trans ht hk, hne⟩
      cases hιk : ι k with
      | sleep => exact absurd hιk (Nat.find_spec hall).2
      | move y =>
        rcases ih (n - (k + 1)) (by omega) (fun s ↦ ι (k + 1 + s)) with
          ⟨r', ym', gs', tail', hiff', hprod'⟩
        let ym : ℕ → V := fun | 0 => y | j + 1 => ym' j
        let gs : ℕ → ℕ := fun | 0 => k | j + 1 => gs' j
        refine ⟨r' + 1, ym, gs, tail', fun ξ₀ g₀ ↦ ?_, ?_⟩
        · rw [forall_lt_flatInstr_split_move ξ₀ g₀ hk hs hιk, hiff']
          refine ⟨fun ⟨hy0, hg0, hym, hgs, htl⟩ ↦ ⟨fun j hj ↦ ?_, fun j hj ↦ ?_,
              by simpa [Nat.add_comm] using htl⟩,
            fun ⟨hym, hgs, htl⟩ ↦ ⟨hym 0 (Nat.succ_pos _), hgs 0 (Nat.succ_pos _),
              fun j hj ↦ by simpa [ym, Nat.add_comm] using hym (j + 1) (by omega),
              fun j hj ↦ by simpa [gs, Nat.add_comm] using hgs (j + 1) (by omega),
              by simpa [Nat.add_comm] using htl⟩⟩
          · rcases j with _ | j <;> [exact hy0; simpa [ym, Nat.add_comm] using hym j (by omega)]
          · rcases j with _ | j <;> [exact hg0; simpa [gs, Nat.add_comm] using hgs j (by omega)]
        · have hm_eq : ∏ j ∈ Finset.range (r' + 1),
              arwStackMeasure adj lam {ω | ω.move x j = ym j} =
              arwStackMeasure adj lam {ω | ω.move x 0 = y} *
                ∏ j ∈ Finset.range r', arwStackMeasure adj lam {ω | ω.move x j = ym' j} := by
            rw [Finset.prod_range_succ', mul_comm]; congr 1; exact Finset.prod_congr rfl fun j _ ↦
              by rw [move_single_prob hadj lam x _ (j + 1), move_single_prob hadj lam x _ j]
          have hs_eq : ∏ j ∈ Finset.range (r' + 1),
              arwStackMeasure adj lam {ω | ω.sleep x j = gs j} =
              arwStackMeasure adj lam {ω | ω.sleep x 0 = k} *
                ∏ j ∈ Finset.range r', arwStackMeasure adj lam {ω | ω.sleep x j = gs' j} := by
            rw [Finset.prod_range_succ', mul_comm]; congr 1; exact Finset.prod_congr rfl fun j _ ↦
              by rw [measure_sleep_eq hadj hlam x (j + 1), measure_sleep_eq hadj hlam x j]
          have ht_eq : arwStackMeasure adj lam {ω | tail' ≤ ω.sleep x (r' + 1)} =
              arwStackMeasure adj lam {ω | tail' ≤ ω.sleep x r'} := by
            rw [measure_sleep_ge_eq hadj hlam x (r' + 1), measure_sleep_ge_eq hadj hlam x r']
          have hhead : arwStackMeasure adj lam {ω | ω.move x 0 = y} *
              arwStackMeasure adj lam {ω | ω.sleep x 0 = k} =
              ∏ t ∈ Finset.range (k + 1), instrProb adj lam x (ι t) := by
            rw [Finset.prod_range_succ,
              Finset.prod_congr rfl fun t ht ↦ by rw [hs t (Finset.mem_range.mp ht), instrProb],
              Finset.prod_const, Finset.card_range, hιk, instrProb,
              move_single_prob hadj lam x y 0, measure_sleep_eq hadj hlam x 0 k,
              ENNReal.ofReal_mul (pow_nonneg (div_nonneg hlam (by linarith)) _),
              ENNReal.ofReal_pow (div_nonneg hlam (by linarith))]
            by_cases hy : y ∈ adj x <;> [simp only [hy, ↓reduceIte]; simp [hy]]; ac_rfl
          have hassoc (a p b q t : ℝ≥0∞) : (a * p) * ((b * q) * t) = (a * b) * (p * (q * t)) := by
            ac_rfl
          rw [hm_eq, hs_eq, ht_eq, hassoc, hhead, hprod', ← Finset.prod_range_add,
            show k + 1 + (n - (k + 1)) = n by omega]
end SingleSiteCyl

private lemma measure_forall_flatInstr_eq {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    {adj : V → Finset V} (hadj : ∀ x, (adj x).Nonempty) {lam : ℝ} (hlam : 0 ≤ lam)
    (m : V → ℕ) (ι : V → ℕ → ARWInstr V) :
    arwStackMeasure adj lam
        {ω | ∀ x : V, ∀ t < m x, flatInstr (ω.move x) (ω.sleep x) t = ι x t} =
      ∏ x : V, ∏ t ∈ Finset.range (m x), instrProb adj lam x (ι x t) := by
  let μ := arwStackMeasure adj lam
  choose r ym gs tail hiff hprod using fun x ↦ exists_site_flat_cyl hadj hlam x (m x) (ι x)
  let Am (x : V) : Set (ℕ → V) := ⋂ j ∈ Finset.range (r x), (fun s : ℕ → V ↦ s j) ⁻¹' {ym x j}
  let Bs (x : V) : Set (ℕ → ℕ) := (⋂ j ∈ Finset.range (r x), (fun s : ℕ → ℕ ↦ s j) ⁻¹' {gs x j}) ∩
    (fun s : ℕ → ℕ ↦ s (r x)) ⁻¹' {k | tail x ≤ k}
  have hAm (x : V) : MeasurableSet (Am x) := Finset.measurableSet_biInter _ fun j _ ↦
    (measurableSet_singleton _).preimage (measurable_pi_apply j)
  have hBs (x : V) : MeasurableSet (Bs x) := (Finset.measurableSet_biInter _ fun j _ ↦
    (measurableSet_singleton _).preimage (measurable_pi_apply j)).inter
    (MeasurableSet.of_discrete.preimage (measurable_pi_apply (r x)))
  let AmAll : Set (V → ℕ → V) := ⋂ x ∈ (Finset.univ : Finset V), (fun ξ : V → ℕ → V ↦ ξ x) ⁻¹' Am x
  let BsAll : Set (V → ℕ → ℕ) := ⋂ x ∈ (Finset.univ : Finset V), (fun g : V → ℕ → ℕ ↦ g x) ⁻¹' Bs x
  have hEqSet : {ω : ARWStack V | ∀ x : V, ∀ t < m x,
        flatInstr (ω.move x) (ω.sleep x) t = ι x t} =
      ARWStack.move ⁻¹' AmAll ∩ ARWStack.sleep ⁻¹' BsAll := by
    ext ω; simp only [Set.mem_ofPred_eq, hiff, Set.mem_inter_iff, Set.mem_preimage, AmAll, BsAll,
      Am, Bs, Set.mem_iInter, Finset.mem_univ, Finset.mem_range, Set.mem_singleton_iff,
      true_implies]
    exact ⟨fun h ↦ ⟨fun x ↦ (h x).1, fun x ↦ ⟨(h x).2.1, (h x).2.2⟩⟩,
      fun ⟨h1, h2⟩ x ↦ ⟨h1 x, (h2 x).1, (h2 x).2⟩⟩
  rw [hEqSet, (indepFun_move_sleep_arwStackMeasure hadj lam).measure_inter_preimage_eq_mul AmAll
    BsAll (Finset.measurableSet_biInter _ fun x _ ↦ (hAm x).preimage (measurable_pi_apply x))
    (Finset.measurableSet_biInter _ fun x _ ↦ (hBs x).preimage (measurable_pi_apply x))]
  have hMoveProd : μ (ARWStack.move ⁻¹' AmAll) =
      ∏ x : V, ∏ j ∈ Finset.range (r x), μ {ω | ω.move x j = ym x j} := by
    rw [show ARWStack.move ⁻¹' AmAll = ⋂ x ∈ (Finset.univ : Finset V),
        (fun ω : ARWStack V ↦ ω.move x) ⁻¹' Am x by ext; simp [AmAll],
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp (iIndepFun_move_sites hadj lam)
        Finset.univ (fun x _ ↦ hAm x)]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [show (fun ω : ARWStack V ↦ ω.move x) ⁻¹' Am x = ⋂ j ∈ Finset.range (r x),
        (fun ω : ARWStack V ↦ ω.move x j) ⁻¹' {ym x j} by ext; simp [Am],
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp (iIndepFun_move_site_step hadj lam x)
        (Finset.range (r x)) (fun _ _ ↦ measurableSet_singleton _)]
    exact Finset.prod_congr rfl fun _ _ ↦ rfl
  have hSleepProd : μ (ARWStack.sleep ⁻¹' BsAll) =
      ∏ x : V, ((∏ j ∈ Finset.range (r x), μ {ω | ω.sleep x j = gs x j}) *
        μ {ω | tail x ≤ ω.sleep x (r x)}) := by
    rw [show ARWStack.sleep ⁻¹' BsAll = ⋂ x ∈ (Finset.univ : Finset V),
        (fun ω : ARWStack V ↦ ω.sleep x) ⁻¹' Bs x by ext; simp [BsAll],
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp (iIndepFun_sleep_sites hadj lam)
        Finset.univ (fun x _ ↦ hBs x)]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have hind_x : iIndepFun (fun k (ω : ARWStack V) ↦ ω.sleep x k) μ :=
      (iIndepFun_sleep_site_step hadj lam).precomp
        (fun _ _ h ↦ (Prod.mk.inj h).2 : Function.Injective (fun k : ℕ ↦ (x, k)))
    let tset (j : ℕ) : Set ℕ := if j < r x then {gs x j} else {k | tail x ≤ k}
    have hpre_x : (fun ω : ARWStack V ↦ ω.sleep x) ⁻¹' Bs x =
        ⋂ j ∈ Finset.range (r x + 1), (fun ω : ARWStack V ↦ ω.sleep x j) ⁻¹' tset j := by
      ext ω; simp only [Bs, tset, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range]
      refine ⟨fun ⟨h1, h2⟩ j hj ↦ ?_,
        fun h ↦ ⟨fun j hj ↦ by simpa [hj] using h j (by omega), by simpa using h (r x) (by omega)⟩⟩
      by_cases hjr : j < r x <;>
        [simp [hjr, h1 j hjr]; (rw [show j = r x by omega]; simpa using h2)]
    rw [hpre_x, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_x (Finset.range (r x + 1))
      (fun _ _ ↦ MeasurableSet.of_discrete), Finset.prod_range_succ]; congr 1
    · exact Finset.prod_congr rfl fun j hj ↦ by
        rw [show tset j = {gs x j} by simp [tset, Finset.mem_range.mp hj]]; rfl
    · rw [show tset (r x) = {k | tail x ≤ k} by simp [tset]]; rfl
  change μ (ARWStack.move ⁻¹' AmAll) * μ (ARWStack.sleep ⁻¹' BsAll) = _
  rw [hMoveProd, hSleepProd, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun x _ ↦ hprod x

/-! ### 3. Deterministic target routing and positive reachability -/

private def ValidInstr {V : Type*} (adj : V → Finset V) (x : V) : ARWInstr V → Prop
  | .sleep => True | .move y => y ∈ adj x

private lemma instrProb_pos {V : Type*} [DecidableEq V] {adj : V → Finset V} {lam : ℝ}
    (hlam : 0 < lam) {x : V} {ι : ARWInstr V} (hι : ValidInstr adj x ι) :
    0 < instrProb adj lam x ι := by
  cases ι with
  | sleep => exact ENNReal.ofReal_pos.mpr (div_pos hlam (by linarith))
  | move y =>
    have hy : y ∈ adj x := hι; simp only [instrProb, hy, ↓reduceIte]
    exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (div_pos one_pos (by linarith))))
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))

private def moveNat {W : Type*} [DecidableEq W] (x y : W) (η : W → ℕ) : W → ℕ :=
  let η₁ := Function.update η x (η x - 1); Function.update η₁ y (η₁ y + 1)

private lemma moveTrans_initConfig {W : Type*} [DecidableEq W] {x y : W} {η : W → ℕ}
    (hx : 0 < η x) : moveTrans x y (initConfig η) = initConfig (moveNat x y η) := by
  ext z; have hx_act : (initConfig η x).IsActive := (initConfig_isActive_iff η x).mpr hx
  by_cases hxy : x = y
  · subst hxy; rw [moveTrans_self_of_isActive hx_act]; dsimp [moveNat]
    by_cases hzx : z = x <;> [ (subst hzx; simp [Function.update_self, Nat.sub_add_cancel hx]);
      simp [Function.update_of_ne hzx] ]
  · by_cases hzy : z = y
    · subst hzy; rw [moveTrans_apply_target hxy]; dsimp [moveNat]
      simp only [Function.update_self, Function.update_of_ne (Ne.symm hxy)]; cases η z <;> rfl
    · by_cases hzx : z = x
      · subst hzx; rw [moveTrans_apply_self hxy]; dsimp [moveNat]
        simp only [Function.update_of_ne hxy, Function.update_self]
        cases h : η z with | zero => omega | succ n => cases n <;> rfl
      · rw [moveTrans_apply_of_ne hzx hzy]; simp [moveNat, Function.update_of_ne, hzx, hzy]

private lemma moveNat_chain_eq {W : Type*} [DecidableEq W] (u v w : W) (η : W → ℕ) :
    0 < moveNat u v η v ∧ moveNat v w (moveNat u v η) = moveNat u w η := by
  refine ⟨by dsimp [moveNat]; simp, funext fun z ↦ ?_⟩
  by_cases hzu : z = u <;> by_cases hzv : z = v <;> by_cases hzw : z = w <;>
    by_cases huv : u = v <;> by_cases hvw : v = w <;> by_cases huw : u = w
  all_goals (subst_vars; simp [moveNat])

section Routing
variable {V : Type*} [Fintype V] [DecidableEq V]

private def ExecutesStep (adj : V → Finset V) (η₁ η₂ : V → ARWState) : Prop :=
  ∃ (α : List V) (ι : V → ℕ → ARWInstr V),
    (∀ x : V, ∀ t < wordOdom α x, ValidInstr adj x (ι x t)) ∧
    ∀ (u₀ : V → ℕ) (ω : ARWStack V),
      (∀ x : V, ∀ t < wordOdom α x, flatInstr (ω.move x) (ω.sleep x) (u₀ x + t) = ι x t) →
      IsLegalSeqFrom Finset.univ ω u₀ η₁ α ∧ toppleOnFrom Finset.univ ω u₀ η₁ α = η₂

private lemma ExecutesStep.refl (adj : V → Finset V) (η : V → ARWState) : ExecutesStep adj η η :=
  ⟨[], fun _ _ ↦ .sleep, fun _ _ ht ↦ absurd ht (by simp),
    fun _ _ _ ↦ ⟨trivial, restrictConfig_univ η⟩⟩

private lemma ExecutesStep.trans {adj : V → Finset V} {η₁ η₂ η₃ : V → ARWState}
    (h₁₂ : ExecutesStep adj η₁ η₂) (h₂₃ : ExecutesStep adj η₂ η₃) : ExecutesStep adj η₁ η₃ := by
  rcases h₁₂ with ⟨α, ι₁, hv₁, hex₁⟩; rcases h₂₃ with ⟨β, ι₂, hv₂, hex₂⟩
  let ι (x : V) (t : ℕ) : ARWInstr V := if t < wordOdom α x then ι₁ x t else ι₂ x (t - wordOdom α x)
  refine ⟨β ++ α, ι, fun x t ht ↦ ?_, fun u₀ ω hω ↦ ?_⟩
  · rw [wordOdom_append, Nat.add_comm] at ht; dsimp [ι]
    split_ifs with hlt <;> [exact hv₁ x t hlt; exact hv₂ x (t - wordOdom α x) (by omega)]
  · rcases hex₁ u₀ ω (fun x t ht ↦ by
      simpa [ι, ht] using hω x t (by rw [wordOdom_append]; omega)) with ⟨hleg₁, htop₁⟩
    rcases hex₂ (fun x ↦ u₀ x + wordOdom α x) ω (fun x s hs ↦ by
      have h := hω x (wordOdom α x + s) (by rw [wordOdom_append]; omega)
      rw [← Nat.add_assoc] at h; simpa [ι] using h) with ⟨hleg₂, htop₂⟩
    rw [isLegalSeqFrom_append, toppleOnFrom_append, htop₁]; exact ⟨⟨hleg₁, hleg₂⟩, htop₂⟩

private lemma executesStep_single (adj : V → Finset V) (x : V) (κ : ARWInstr V)
    (hκ : ValidInstr adj x κ) {η : V → ARWState} (hx : (η x).IsActive) :
    ExecutesStep adj η (applyInstr x κ η) := by
  refine ⟨[x], fun _ _ ↦ κ, fun z _ ht ↦ ?_, fun u₀ ω hω ↦ ?_⟩
  · by_cases hzx : x = z <;> [exact hzx ▸ hκ; simp [wordOdom_cons, hzx] at ht]
  · have hfi : flatInstr (ω.move x) (ω.sleep x) (u₀ x) = κ := by simpa using hω x 0 (by simp)
    exact ⟨⟨trivial, Finset.mem_univ x, by rwa [toppleOnFrom_nil, restrictConfig_univ]⟩,
      by rw [toppleOnFrom_cons, toppleOnFrom_nil, wordOdom_nil, add_zero, hfi,
        restrictConfig_univ, restrictConfig_univ]⟩

private lemma executesStep_move_path {adj : V → Finset V} :
    ∀ {p : List V}, p.IsChain (fun a b ↦ b ∈ adj a) →
      ∀ {u z : V}, p.head? = some u → p.getLast? = some z →
      ∀ {η : V → ℕ}, 0 < η u → ExecutesStep adj (initConfig η) (initConfig (moveNat u z η))
  | [], _, _, _, hhd, _, _, _ => by simp at hhd
  | [u'], _, u, z, hhd, hlt, η, hu => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhd hlt; subst u z
    rw [show moveNat u' u' η = η from funext fun w ↦ by
      by_cases hwu : w = u' <;> [subst hwu; skip] <;> simp [moveNat, *]; omega]
    exact ExecutesStep.refl adj _
  | u' :: v :: r, hch, u, z, hhd, hlt, η, hu => by
    injection hhd with hhd; subst u; rw [List.isChain_cons_cons] at hch
    rcases moveNat_chain_eq u' v z η with ⟨hv_pos, hcomp⟩; rw [← hcomp]
    have h₁ : ExecutesStep adj (initConfig η) (initConfig (moveNat u' v η)) := by
      rw [← moveTrans_initConfig hu, ← applyInstr_move]
      exact executesStep_single adj u' (.move v) hch.1 ((initConfig_isActive_iff η u').mpr hu)
    exact h₁.trans (executesStep_move_path hch.2 rfl (by simpa using hlt) hv_pos)

private lemma executesStep_route_target {adj : V → Finset V} (hconn : IsAdjConnected adj)
    (S : Finset V) : ∀ (k : ℕ) {η : V → ℕ}, ∑ x : V, η x = S.card →
      (∑ x : V, (η x - if x ∈ S then 1 else 0)) ≤ k →
      ExecutesStep adj (initConfig η) (initConfig (fun x ↦ if x ∈ S then 1 else 0))
  | 0, η, hsum, hle => by
    let τ (x : V) : ℕ := if x ∈ S then 1 else 0
    have hle_pt (x : V) : η x ≤ τ x := by
      have := Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun y ↦ η y - τ y)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)).trans hle); omega
    have hsum_τ : ∑ x : V, τ x = S.card := by simp [τ]
    rw [show η = τ from funext fun x ↦ by
      by_contra hne; have := Finset.sum_lt_sum (fun y _ ↦ hle_pt y)
        ⟨x, Finset.mem_univ x, by have := hle_pt x; omega⟩; omega]
    exact ExecutesStep.refl adj _
  | k + 1, η, hsum, hle => by
    let τ (x : V) : ℕ := if x ∈ S then 1 else 0
    change (∑ x : V, (η x - τ x)) ≤ k + 1 at hle
    by_cases hex : ∃ u : V, τ u < η u
    · rcases hex with ⟨u, hu⟩
      obtain ⟨z, hz⟩ : ∃ z : V, η z < τ z := by
        by_contra hno; push Not at hno
        have := Finset.sum_lt_sum (fun x _ ↦ hno x) ⟨u, Finset.mem_univ u, hu⟩
        have hτS : ∑ x : V, τ x = S.card := by simp [τ]
        omega
      have huz : u ≠ z := fun h ↦ by subst h; omega
      have hτz : τ z = 1 := by simp [τ, show z ∈ S by by_contra hns; simp [τ, hns] at hz]
      have hz0 : η z = 0 := by omega
      rcases hconn u z with ⟨p, hch, hhd, hlt⟩
      have hη'u : moveNat u z η u = η u - 1 := by simp [moveNat, Function.update_of_ne huz]
      have hη'z : moveNat u z η z = 1 := by simp [moveNat, Function.update_of_ne (Ne.symm huz), hz0]
      have hsum_pair := sum_eq_of_eq_off_pair huz (moveNat u z η) η fun x hxu hxz ↦ by
        simp [moveNat, Function.update_of_ne, hxu, hxz]
      have hex_pair := sum_eq_of_eq_off_pair huz (fun x ↦ moveNat u z η x - τ x)
        (fun x ↦ η x - τ x) fun x hxu hxz ↦ by simp [moveNat, Function.update_of_ne, hxu, hxz]
      rw [hη'u, hη'z, hz0] at hsum_pair; rw [hη'u, hη'z, hz0, hτz] at hex_pair
      exact (executesStep_move_path hch hhd hlt (by omega)).trans (executesStep_route_target
        hconn S k (by omega) (by change ∑ x, (moveNat u z η x - τ x) ≤ k; omega))
    · push Not at hex; exact executesStep_route_target hconn S 0 hsum
        (Nat.le_zero.mpr (Finset.sum_eq_zero fun x _ ↦ Nat.sub_eq_zero_of_le (hex x)))

private lemma executesStep_sleep_finset (adj : V → Finset V) (A : Finset V) :
    ∀ {η : V → ARWState}, (∀ x ∈ A, η x = .active 0) →
      ExecutesStep adj η (fun z ↦ if z ∈ A then .sleepy else η z) := by
  induction A using Finset.induction_on with
  | empty => intro η _; simpa using ExecutesStep.refl adj η
  | @insert x A' hxA' ih =>
    intro η hη; have hx0 : η x = .active 0 := hη x (Finset.mem_insert_self x A')
    let η₁ : V → ARWState := Function.update η x .sleepy
    have hstep₁ : ExecutesStep adj η η₁ := by
      have hs := executesStep_single adj x .sleep trivial (hx0 ▸ ARWState.isActive_active_prop 0)
      rwa [show applyInstr x .sleep η = η₁ from funext fun z ↦ by
        rw [applyInstr_sleep, sleepTrans_apply]
        by_cases hzx : z = x <;> [ (subst hzx; simp [η₁, hx0]); simp [η₁, hzx] ]] at hs
    rw [show (fun z ↦ if z ∈ insert x A' then .sleepy else η z) =
        (fun z ↦ if z ∈ A' then .sleepy else η₁ z) from funext fun z ↦ by
      dsimp [η₁]; by_cases hzx : z = x <;> by_cases hzA : z ∈ A' <;> simp [hzx, hzA]]
    exact hstep₁.trans (ih fun y hy ↦ by
      dsimp only [η₁]; rw [Function.update_of_ne (fun h : y = x ↦ hxA' (h ▸ hy))]
      exact hη y (Finset.mem_insert_of_mem hy))

/-- Positive transition probability to any target sleeper configuration `S : Finset V` of matching
cardinality `∑ x, η₀ x = S.card` on a finite strongly connected graph at sleep rate `0 < lam`. -/
theorem measure_sleepField_univ_eq_pos [MeasurableSpace V] [MeasurableSingletonClass V]
    {adj : V → Finset V} (hadj : ∀ x : V, (adj x).Nonempty) (hconn : IsAdjConnected adj)
    {lam : ℝ} (hlam : 0 < lam) (η₀ : V → ℕ) (S : Finset V) (hsum : ∑ x : V, η₀ x = S.card) :
    0 < arwStackMeasure adj lam
      {ω | StabilizesOn Finset.univ ω (initConfig η₀) ∧
        ∀ x : V, (sleepField Finset.univ η₀ ω x = 1 ↔ x ∈ S)} := by
  let τ (x : V) : ℕ := if x ∈ S then 1 else 0
  rcases (executesStep_route_target hconn S (∑ x : V, (η₀ x - τ x)) hsum le_rfl).trans
    (executesStep_sleep_finset adj S (η := initConfig τ) fun x hx ↦ by simp [τ, hx])
    with ⟨β, ι, hvalid, hexec⟩
  refine lt_of_lt_of_le (b := arwStackMeasure adj lam
      {ω | ∀ x : V, ∀ t < wordOdom β x, flatInstr (ω.move x) (ω.sleep x) t = ι x t}) (by
      rw [measure_forall_flatInstr_eq hadj hlam.le (wordOdom β) ι]
      exact pos_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun x _ ↦
        Finset.prod_ne_zero_iff.mpr fun t ht ↦
          ne_of_gt (instrProb_pos hlam (hvalid x t (Finset.mem_range.mp ht))))
    (measure_mono fun ω hω ↦ ?_)
  rcases hexec 0 ω (fun x t ht ↦ by simpa using hω x t ht) with ⟨hleg0, htop0⟩
  rw [isLegalSeqFrom_zero] at hleg0; rw [toppleOnFrom_zero] at htop0
  have hstab_seq : IsStabilizingSeq Finset.univ ω (initConfig η₀) β :=
    (isStabilizingSeq_iff Finset.univ ω (initConfig η₀) β).mpr ⟨hleg0, by
      rw [isStableOn_iff, htop0]; intro x _; by_cases hxS : x ∈ S <;> simp [τ, hxS]⟩
  refine ⟨(stabilizesOn_iff Finset.univ ω (initConfig η₀)).mpr ⟨β, hstab_seq⟩, fun x ↦ ?_⟩
  rw [sleepField_eq_of_isStabilizingSeq hstab_seq x, htop0]; by_cases hxS : x ∈ S <;> simp [τ, hxS]

end Routing

/-! ### 4. Potential descent and almost-sure conservative stabilization -/

private lemma exists_chain_len {V : Type*} {adj : V → Finset V} (hconn : IsAdjConnected adj)
    (u z : V) : ∃ k : ℕ, ∃ p : List V, p.length = k + 1 ∧
      p.IsChain (fun a b ↦ b ∈ adj a) ∧ p.head? = some u ∧ p.getLast? = some z := by
  rcases hconn u z with ⟨p, hch, hhd, hlt⟩
  cases p with | nil => simp at hhd | cons a q => exact ⟨q.length, a :: q, rfl, hch, hhd, hlt⟩

private noncomputable def adjDist {V : Type*} {adj : V → Finset V} (hconn : IsAdjConnected adj)
    (u z : V) : ℕ := @Nat.find _ (Classical.decPred _) (exists_chain_len hconn u z)

private lemma exists_adj_adjDist_lt {V : Type*} {adj : V → Finset V} (hconn : IsAdjConnected adj)
    {u z : V} (huz : u ≠ z) : ∃ y ∈ adj u, adjDist hconn y z < adjDist hconn u z := by
  rcases @Nat.find_spec _ (Classical.decPred _) (exists_chain_len hconn u z) with
    ⟨_ | ⟨a, _ | ⟨y, r⟩⟩, hlen, hch, hhd, hlt⟩
  · simp at hlen
  · simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhd hlt
    exact absurd (hhd.symm.trans hlt) huz
  · injection hhd with hhd; subst hhd; rw [List.isChain_cons_cons] at hch
    have hle : adjDist hconn y z ≤ r.length :=
      @Nat.find_min' _ (Classical.decPred _) (exists_chain_len hconn y z) r.length
        ⟨y :: r, rfl, hch.2, rfl, by simpa using hlt⟩
    refine ⟨y, hch.1, ?_⟩
    change adjDist hconn y z < @Nat.find _ (Classical.decPred _) (exists_chain_len hconn a z)
    simp only [List.length_cons] at hlen; omega

private def zeroSites {V : Type*} [Fintype V] (η : V → ARWState) : Finset V :=
  Finset.univ.filter fun z ↦ (match η z with | .zero => true | _ => false) = true

private lemma mem_zeroSites {V : Type*} [Fintype V] {η : V → ARWState} {z : V} :
    z ∈ zeroSites η ↔ η z = .zero := by
  simp only [zeroSites, Finset.mem_filter, Finset.mem_univ, true_and]; cases η z <;> simp

private noncomputable def maxDiam {V : Type*} [Fintype V] {adj : V → Finset V}
    (hconn : IsAdjConnected adj) : ℕ :=
  (Finset.univ : Finset (V × V)).sup fun p ↦ adjDist hconn p.1 p.2

private noncomputable def setDist {V : Type*} {adj : V → Finset V} (hconn : IsAdjConnected adj)
    (Z : Finset V) (v : V) : ℕ := if h : Z.Nonempty then Z.inf' h (adjDist hconn v) else 0

private lemma setDist_le_maxDiam {V : Type*} [Fintype V] {adj : V → Finset V}
    (hconn : IsAdjConnected adj) (Z : Finset V) (v : V) : setDist hconn Z v ≤ maxDiam hconn := by
  dsimp [setDist]; split_ifs with h <;> [skip; exact Nat.zero_le _]; rcases h with ⟨z, hz⟩
  exact (Finset.inf'_le _ hz).trans
    (Finset.le_sup (f := fun p : V × V ↦ adjDist hconn p.1 p.2) (Finset.mem_univ (v, z)))

private lemma exists_adj_setDist_lt {V : Type*} [Fintype V] {adj : V → Finset V}
    (hconn : IsAdjConnected adj) {η : V → ARWState} (hne : (zeroSites η).Nonempty) {v : V}
    (hv : η v ≠ .zero) :
    ∃ y ∈ adj v, setDist hconn (zeroSites η) y < setDist hconn (zeroSites η) v := by
  rcases Finset.exists_mem_eq_inf' hne (adjDist hconn v) with ⟨z₀, hz₀_mem, hz₀_eq⟩
  rcases exists_adj_adjDist_lt hconn (fun h : v = z₀ ↦ hv (h ▸ mem_zeroSites.mp hz₀_mem)) with
    ⟨y, hy_adj, hy_lt⟩
  have h1 : setDist hconn (zeroSites η) y ≤ adjDist hconn y z₀ := by
    simp only [setDist, hne, ↓reduceDIte]; exact Finset.inf'_le _ hz₀_mem
  have h2 : setDist hconn (zeroSites η) v = adjDist hconn v z₀ := by simp [setDist, hne, hz₀_eq]
  exact ⟨y, hy_adj, by omega⟩

private noncomputable def configPotential {V : Type*} [Fintype V] {adj : V → Finset V}
    (hconn : IsAdjConnected adj) (η : V → ARWState) : ℕ :=
  (zeroSites η).card * ((Fintype.card V * maxDiam hconn + 1) * (Fintype.card V + 1)) +
    (∑ v : V, (η v).particleCount * setDist hconn (zeroSites η) v) * (Fintype.card V + 1) +
    ∑ v : V, (η v).activeCount

private noncomputable def potentialBound {V : Type*} [Fintype V] {adj : V → Finset V}
    (hconn : IsAdjConnected adj) : ℕ :=
  (Fintype.card V + 1) * ((Fintype.card V * maxDiam hconn + 1) * (Fintype.card V + 1))

private lemma potential_lower_lt {V : Type*} [Fintype V] {adj : V → Finset V}
    (hconn : IsAdjConnected adj) {η : V → ARWState}
    (hsum : ∑ v : V, (η v).particleCount ≤ Fintype.card V) :
    (∑ v : V, (η v).particleCount * setDist hconn (zeroSites η) v) * (Fintype.card V + 1) +
      ∑ v : V, (η v).activeCount <
      (Fintype.card V * maxDiam hconn + 1) * (Fintype.card V + 1) := by
  have hd : ∑ v : V, (η v).particleCount * setDist hconn (zeroSites η) v ≤
      Fintype.card V * maxDiam hconn :=
    (Finset.sum_le_sum fun v _ ↦ Nat.mul_le_mul_left _ (setDist_le_maxDiam hconn _ v)).trans
      ((Finset.sum_mul _ _ _).symm.trans_le (Nat.mul_le_mul_right _ hsum))
  have ha : ∑ v : V, (η v).activeCount ≤ Fintype.card V :=
    (Finset.sum_le_sum fun v _ ↦ by cases η v <;> simp).trans hsum
  have := Nat.mul_le_mul_right (Fintype.card V + 1) hd; rw [Nat.add_one_mul]; omega

private lemma configPotential_lt_bound {V : Type*} [Fintype V] {adj : V → Finset V}
    (hconn : IsAdjConnected adj) {η : V → ARWState}
    (hsum : ∑ v : V, (η v).particleCount ≤ Fintype.card V) :
    configPotential hconn η < potentialBound hconn := by
  have hlow := potential_lower_lt hconn hsum; dsimp only [configPotential, potentialBound]
  set W := (Fintype.card V * maxDiam hconn + 1) * (Fintype.card V + 1)
  have hmul : ((zeroSites η).card + 1) * W ≤ (Fintype.card V + 1) * W :=
    Nat.mul_le_mul_right W (Nat.succ_le_succ (zeroSites η).card_le_univ)
  rw [Nat.add_one_mul] at hmul; omega

private lemma exists_validInstr_potential_lt {V : Type*} [Fintype V] [DecidableEq V]
    {adj : V → Finset V} (hconn : IsAdjConnected adj) {η : V → ARWState}
    (hsum : ∑ v : V, (η v).particleCount ≤ Fintype.card V) {x : V} (hx : (η x).IsActive) :
    ∃ κ : ARWInstr V, ValidInstr adj x κ ∧
      configPotential hconn (applyInstr x κ η) < configPotential hconn η := by
  rcases ARWState.isActive_iff_exists.mp hx with ⟨_ | m, hn⟩
  · refine ⟨.sleep, trivial, ?_⟩; rw [applyInstr_sleep]; set η' := sleepTrans x η with hη'
    have hzs : zeroSites η' = zeroSites η := by
      ext z; simp only [mem_zeroSites, hη']
      by_cases hzx : z = x <;> [ (subst hzx; rw [sleepTrans_apply]; simp [hn]);
        rw [sleepTrans_apply_of_ne hzx] ]
    have hpc : ∑ v : V, (η' v).particleCount * setDist hconn (zeroSites η) v =
        ∑ v : V, (η v).particleCount * setDist hconn (zeroSites η) v :=
      Finset.sum_congr rfl fun v _ ↦ by rw [hη', particleCount_sleepTrans]
    have hac : ∑ v : V, (η' v).activeCount + 1 = ∑ v : V, (η v).activeCount := by
      rw [← Finset.add_sum_erase Finset.univ (fun v ↦ (η' v).activeCount) (Finset.mem_univ x),
        ← Finset.add_sum_erase Finset.univ (fun v ↦ (η v).activeCount) (Finset.mem_univ x),
        Finset.sum_congr rfl fun v hv ↦ by
          rw [hη', sleepTrans_apply_of_ne (Finset.mem_erase.mp hv).1],
        show (η' x).activeCount = 0 by rw [hη', sleepTrans_apply, hn]; simp,
        hn, zero_add, ARWState.activeCount_active, Nat.add_comm]
    dsimp only [configPotential]; rw [hzs, hpc]; omega
  · have hzne : (zeroSites η).Nonempty := by
      by_contra hno; rw [Finset.not_nonempty_iff_eq_empty] at hno
      have hge1 (v : V) : 1 ≤ (η v).particleCount := by
        cases hv : η v <;> [exact absurd (hno ▸ mem_zeroSites.mpr hv) (Finset.notMem_empty v);
          simp; simp]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)] at hsum
      have her : Fintype.card V - 1 ≤ ∑ v ∈ Finset.univ.erase x, (η v).particleCount :=
        (by simp [Finset.card_erase_of_mem] :
          Fintype.card V - 1 = ∑ _ ∈ Finset.univ.erase x, 1).trans_le
          (Finset.sum_le_sum fun v _ ↦ hge1 v)
      have := Fintype.card_pos_iff.mpr ⟨x⟩; rw [hn, ARWState.particleCount_active] at hsum; omega
    have hx_nz : η x ≠ .zero := by rw [hn]; intro h; cases h
    rcases exists_adj_setDist_lt hconn hzne hx_nz with ⟨y, hy_adj, hd_lt⟩
    have hxy : x ≠ y := fun h ↦ (h ▸ hd_lt).false
    refine ⟨.move y, hy_adj, ?_⟩; rw [applyInstr_move]; set η' := moveTrans x y η with hη'
    have hsum' : ∑ v : V, (η' v).particleCount ≤ Fintype.card V := by
      rw [hη', ← applyInstr_move]; exact (sum_particleCount_applyInstr _ hx).trans_le hsum
    have hη'x : η' x = .active m := by rw [hη', moveTrans_apply_self hxy, hn]; rfl
    have hη'y : η' y = (η y).addActive := by rw [hη', moveTrans_apply_target hxy]
    have hη'z {z : V} (hzx : z ≠ x) (hzy : z ≠ y) : η' z = η z := by
      rw [hη', moveTrans_apply_of_ne hzx hzy]
    have hη'y_nz : η' y ≠ .zero := by rw [hη'y]; cases η y <;> intro h <;> cases h
    by_cases hy0 : η y = .zero
    · have hzs : zeroSites η' = (zeroSites η).erase y := by
        ext z; simp only [mem_zeroSites, Finset.mem_erase]
        by_cases hzy : z = y <;> [ (subst hzy; simp [hη'y_nz]);
          (by_cases hzx : z = x <;> [ (subst hzx; simp [hxy, hη'x, hx_nz]);
            simp [hzy, hη'z hzx hzy] ]) ]
      have hcard : (zeroSites η').card + 1 = (zeroSites η).card :=
        hzs ▸ Finset.card_erase_add_one (mem_zeroSites.mpr hy0)
      have hlow' := potential_lower_lt hconn hsum'; dsimp only [configPotential]
      set W := (Fintype.card V * maxDiam hconn + 1) * (Fintype.card V + 1)
      have : (zeroSites η).card * W = (zeroSites η').card * W + W := by
        rw [← hcard, Nat.add_one_mul]
      omega
    · have hzs : zeroSites η' = zeroSites η := by
        ext z; simp only [mem_zeroSites]
        by_cases hzy : z = y <;> [ (subst hzy; simp [hη'y_nz, hy0]);
          (by_cases hzx : z = x <;> [ (subst hzx; simp [hη'x, hx_nz]); rw [hη'z hzx hzy] ]) ]
      dsimp only [configPotential]; rw [hzs]; set d := setDist hconn (zeroSites η)
      have hpair := sum_eq_of_eq_off_pair hxy (fun v ↦ (η' v).particleCount * d v)
        (fun v ↦ (η v).particleCount * d v) fun z hzx hzy ↦ by rw [hη'z hzx hzy]
      rw [hη'x, hη'y, hn, ARWState.particleCount_active, ARWState.particleCount_active,
        ARWState.particleCount_addActive, Nat.add_one_mul (m + 1),
        Nat.add_one_mul (η y).particleCount] at hpair
      have hsd : (∑ v : V, (η' v).particleCount * d v) + 1 ≤ ∑ v : V, (η v).particleCount * d v :=
        by have : d y < d x := hd_lt; omega
      have hac' : ∑ v : V, (η' v).activeCount ≤ Fintype.card V :=
        (Finset.sum_le_sum fun v _ ↦ by cases η' v <;> simp).trans hsum'
      have hmul := Nat.mul_le_mul_right (Fintype.card V + 1) hsd
      rw [Nat.add_one_mul] at hmul; omega

private noncomputable def activePick {V : Type*} (η : V → ARWState) : Option V :=
  @dite _ (∃ x : V, (η x).IsActive) (Classical.propDecidable _)
    (fun h ↦ some (Classical.choose h)) (fun _ ↦ none)

private lemma activePick_eq_none_iff {V : Type*} [Fintype V] (η : V → ARWState) :
    activePick η = none ↔ IsStableOn Finset.univ η := by
  dsimp [activePick]; split_ifs with h
  · exact ⟨fun hc ↦ (by cases hc), fun hst ↦
      absurd (Classical.choose_spec h) (hst (Classical.choose h) (Finset.mem_univ _))⟩
  · push Not at h; exact ⟨fun _ x _ ↦ h x, fun _ ↦ rfl⟩

private lemma activePick_eq_some_isActive {V : Type*} {η : V → ARWState} {x : V}
    (hp : activePick η = some x) : (η x).IsActive := by
  dsimp [activePick] at hp; split_ifs at hp with h; injection hp with hx
  exact hx ▸ Classical.choose_spec h

private noncomputable def flatPrefix {V : Type*} (u : V → ℕ) (ω : ARWStack V) :
    (x : V) → Fin (u x) → ARWInstr V := fun x t ↦ flatInstr (ω.move x) (ω.sleep x) t.val

private lemma measurableSet_flatPrefix_eq {V : Type*} [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (u : V → ℕ) (ι₀ : (x : V) → Fin (u x) → ARWInstr V) :
    MeasurableSet {ω : ARWStack V | flatPrefix u ω = ι₀} := by
  rw [show {ω : ARWStack V | flatPrefix u ω = ι₀} =
    ⋂ x : V, ⋂ t : Fin (u x), {ω | flatInstr (ω.move x) (ω.sleep x) t.val = ι₀ x t}
    by ext ω; simp [flatPrefix, funext_iff]]
  refine MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun t ↦ ?_
  have hmBS (m : ℕ) : Measurable (fun ω : ARWStack V ↦ blockStart (ω.sleep x) m + ω.sleep x m) :=
    (measurable_blockStart x m).add
      ((measurable_pi_apply m).comp ((measurable_pi_apply x).comp measurable_sleep))
  cases ι₀ x t with
  | sleep =>
    rw [show {ω : ARWStack V | flatInstr (ω.move x) (ω.sleep x) t.val = .sleep} =
      ⋃ m : ℕ, {ω | blockIndex (ω.sleep x) t.val = m} ∩
        ((fun ω : ARWStack V ↦ blockStart (ω.sleep x) m + ω.sleep x m) ⁻¹' {n | t.val < n})
      by ext ω; simp [flatInstr_eq_sleep_iff]]
    exact MeasurableSet.iUnion fun m ↦ (measurable_blockIndex x t.val
      (measurableSet_singleton m)).inter (hmBS m MeasurableSet.of_discrete)
  | move y =>
    rw [show {ω : ARWStack V | flatInstr (ω.move x) (ω.sleep x) t.val = .move y} =
      ⋃ m : ℕ, {ω | blockIndex (ω.sleep x) t.val = m} ∩
        {ω | blockStart (ω.sleep x) m + ω.sleep x m = t.val} ∩ {ω | ω.move x m = y} by
      ext ω; simp only [flatInstr_eq_move_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨_, ⟨rfl, h1.symm⟩, h2⟩, fun ⟨_, ⟨rfl, h1⟩, h2⟩ ↦ ⟨h1.symm, h2⟩⟩]
    exact MeasurableSet.iUnion fun m ↦ ((measurable_blockIndex x t.val
      (measurableSet_singleton m)).inter (hmBS m (measurableSet_singleton t.val))).inter
      (((measurable_pi_apply m).comp ((measurable_pi_apply x).comp measurable_move))
        (measurableSet_singleton y))

section GreedyEpoch
variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def goodInstr {adj : V → Finset V} (hconn : IsAdjConnected adj)
    (η : V → ARWState) (x : V) : ARWInstr V :=
  @dite _ ((η x).IsActive ∧ ∑ v : V, (η v).particleCount ≤ Fintype.card V)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_validInstr_potential_lt hconn h.2 h.1)) (fun _ ↦ .sleep)

private lemma goodInstr_spec {adj : V → Finset V} (hconn : IsAdjConnected adj) {η : V → ARWState}
    (hsum : ∑ v : V, (η v).particleCount ≤ Fintype.card V) {x : V} (hx : (η x).IsActive) :
    ValidInstr adj x (goodInstr hconn η x) ∧
      configPotential hconn (applyInstr x (goodInstr hconn η x) η) < configPotential hconn η := by
  have hc : (η x).IsActive ∧ ∑ v : V, (η v).particleCount ≤ Fintype.card V := ⟨hx, hsum⟩
  dsimp [goodInstr]; split_ifs
  exact Classical.choose_spec (exists_validInstr_potential_lt hconn hc.2 hc.1)

private noncomputable def greedyWord (η₀ : V → ARWState) : ℕ → ARWStack V → List V
  | 0, _ => []
  | n + 1, ω =>
    let α := greedyWord η₀ n ω
    match activePick (toppleOn Finset.univ ω η₀ α) with | none => α | some x => x :: α

private lemma isLegalSeq_greedyWord (η₀ : V → ARWState) :
    ∀ (n : ℕ) (ω : ARWStack V), IsLegalSeq Finset.univ ω η₀ (greedyWord η₀ n ω)
  | 0, _ => trivial
  | n + 1, ω => by
    dsimp only [greedyWord]
    cases hp : activePick (toppleOn Finset.univ ω η₀ (greedyWord η₀ n ω)) with
    | none => exact isLegalSeq_greedyWord η₀ n ω
    | some x =>
      exact (isLegalSeq_cons Finset.univ ω η₀ x _).mpr
        ⟨isLegalSeq_greedyWord η₀ n ω, Finset.mem_univ x, activePick_eq_some_isActive hp⟩

private lemma length_greedyWord_le (η₀ : V → ARWState) :
    ∀ (n : ℕ) (ω : ARWStack V), (greedyWord η₀ n ω).length ≤ n
  | 0, _ => le_rfl
  | n + 1, ω => by
    have ih := length_greedyWord_le η₀ n ω; dsimp only [greedyWord]
    cases activePick (toppleOn Finset.univ ω η₀ (greedyWord η₀ n ω)) with
    | none => exact le_trans ih (Nat.le_succ n) | some _ => exact Nat.succ_le_succ ih

private lemma greedyWord_congr (η₀ : V → ARWState) :
    ∀ (n : ℕ) {ω₁ ω₂ : ARWStack V},
      flatPrefix (wordOdom (greedyWord η₀ n ω₁)) ω₁ =
        flatPrefix (wordOdom (greedyWord η₀ n ω₁)) ω₂ →
      greedyWord η₀ n ω₂ = greedyWord η₀ n ω₁ ∧
        toppleOn Finset.univ ω₂ η₀ (greedyWord η₀ n ω₁) =
          toppleOn Finset.univ ω₁ η₀ (greedyWord η₀ n ω₁)
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, ω₁, ω₂, hpre => by
    have hle (z : V) : wordOdom (greedyWord η₀ n ω₁) z ≤ wordOdom (greedyWord η₀ (n + 1) ω₁) z := by
      dsimp only [greedyWord]
      cases activePick (toppleOn Finset.univ ω₁ η₀ (greedyWord η₀ n ω₁)) with
      | none => exact le_rfl | some x => rw [wordOdom_cons]; omega
    rcases greedyWord_congr η₀ n (funext fun z ↦ funext fun t ↦
        congrFun (congrFun hpre z) ⟨t.val, lt_of_lt_of_le t.isLt (hle z)⟩) with ⟨hgw, htop⟩
    dsimp only [greedyWord]; rw [hgw, htop]
    cases hp : activePick (toppleOn Finset.univ ω₁ η₀ (greedyWord η₀ n ω₁)) with
    | none => exact ⟨rfl, htop⟩
    | some x =>
      have hlt : wordOdom (greedyWord η₀ n ω₁) x < wordOdom (greedyWord η₀ (n + 1) ω₁) x := by
        dsimp only [greedyWord]; rw [hp]; dsimp only; rw [wordOdom_cons_self]; omega
      have hfi : flatInstr (ω₁.move x) (ω₁.sleep x) (wordOdom (greedyWord η₀ n ω₁) x) =
          flatInstr (ω₂.move x) (ω₂.sleep x) (wordOdom (greedyWord η₀ n ω₁) x) :=
        congrFun (congrFun hpre x) ⟨wordOdom (greedyWord η₀ n ω₁) x, hlt⟩
      exact ⟨rfl, by rw [toppleOn_cons, toppleOn_cons, htop, hfi]⟩

private lemma greedyWord_add_of_stable (η₀ : V → ARWState) (n : ℕ) (ω : ARWStack V)
    (hst : IsStableOn Finset.univ (toppleOn Finset.univ ω η₀ (greedyWord η₀ n ω))) :
    ∀ k : ℕ, greedyWord η₀ (n + k) ω = greedyWord η₀ n ω
  | 0 => rfl
  | k + 1 => by
    rw [Nat.add_succ]; dsimp only [greedyWord]
    rw [greedyWord_add_of_stable η₀ n ω hst k, (activePick_eq_none_iff _).mpr hst]

private noncomputable def detRun {adj : V → Finset V} (hconn : IsAdjConnected adj)
    (η : V → ARWState) : ℕ → (V → ARWState) × List V × (V → ℕ → ARWInstr V)
  | 0 => (η, [], fun _ _ ↦ .sleep)
  | k + 1 =>
    let r := detRun hconn η k
    match activePick r.1 with
    | none => r
    | some x =>
      let κ := goodInstr hconn r.1 x
      (applyInstr x κ r.1, x :: r.2.1,
        fun z t ↦ if z = x ∧ t = wordOdom r.2.1 x then κ else r.2.2 z t)

private lemma detRun_spec {adj : V → Finset V} (hconn : IsAdjConnected adj) {η : V → ARWState}
    (hsum : ∑ v : V, (η v).particleCount ≤ Fintype.card V) :
    ∀ k : ℕ, (∑ v : V, ((detRun hconn η k).1 v).particleCount ≤ Fintype.card V) ∧
      (IsStableOn Finset.univ (detRun hconn η k).1 ∨
        configPotential hconn (detRun hconn η k).1 + k ≤ configPotential hconn η) ∧
      (∀ z : V, ∀ t < wordOdom (detRun hconn η k).2.1 z,
        ValidInstr adj z ((detRun hconn η k).2.2 z t)) ∧ (detRun hconn η k).2.1.length ≤ k
  | 0 => ⟨hsum, Or.inr (Nat.add_zero _).le, fun _ _ ht ↦ absurd ht (by simp [detRun]), le_rfl⟩
  | k + 1 => by
    rcases detRun_spec hconn hsum k with ⟨hm_k, hpot_k, hv_k, hlen_k⟩; dsimp only [detRun]
    cases hp : activePick (detRun hconn η k).1 with
    | none =>
      exact ⟨hm_k, Or.inl ((activePick_eq_none_iff _).mp hp), hv_k, le_trans hlen_k (Nat.le_succ k)⟩
    | some x =>
      dsimp only; have hx := activePick_eq_some_isActive hp
      rcases goodInstr_spec hconn hm_k hx with ⟨hκ_val, hκ_lt⟩
      have hpot' := hpot_k.resolve_left (fun hst ↦ hst x (Finset.mem_univ x) hx)
      refine ⟨(sum_particleCount_applyInstr _ hx).trans_le hm_k, Or.inr (by omega),
        fun z t ht ↦ ?_, Nat.succ_le_succ hlen_k⟩
      split_ifs with hzt
      · exact hzt.1 ▸ hκ_val
      · refine hv_k z t ?_; by_cases hzx : x = z
        · subst hzx; rw [wordOdom_cons_self] at ht
          have : t ≠ wordOdom (detRun hconn η k).2.1 x := fun h ↦ hzt ⟨rfl, h⟩; omega
        · rwa [wordOdom_cons_of_ne hzx] at ht

private lemma detRun_eq_greedyWord {adj : V → Finset V} (hconn : IsAdjConnected adj)
    (η₀ : V → ARWState) (n₀ : ℕ) (ω : ARWStack V) :
    let α₀ := greedyWord η₀ n₀ ω; let η := toppleOn Finset.univ ω η₀ α₀
    ∀ k : ℕ, (∀ z : V, ∀ t < wordOdom (detRun hconn η k).2.1 z,
        flatInstr (ω.move z) (ω.sleep z) (wordOdom α₀ z + t) = (detRun hconn η k).2.2 z t) →
      greedyWord η₀ (n₀ + k) ω = (detRun hconn η k).2.1 ++ α₀ ∧
        toppleOn Finset.univ ω η₀ (greedyWord η₀ (n₀ + k) ω) = (detRun hconn η k).1 := by
  intro α₀ η k; induction k with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro hω; dsimp only [detRun] at hω ⊢
    cases hp : activePick (detRun hconn η k).1 with
    | none =>
      rw [hp] at hω; rcases ih hω with ⟨hgw, htop⟩
      rw [Nat.add_succ]; dsimp only [greedyWord]; rw [htop, hp]; exact ⟨hgw, htop⟩
    | some x =>
      rw [hp] at hω
      rcases ih fun z t ht ↦ by
        have ht' : t < wordOdom (x :: (detRun hconn η k).2.1) z := by
          by_cases hzx : x = z <;> [ (subst hzx; simp [wordOdom_cons]; omega);
            simpa [wordOdom_cons, hzx] using ht ]
        have hne : ¬ (z = x ∧ t = wordOdom (detRun hconn η k).2.1 x) := by
          rintro ⟨rfl, rfl⟩; exact lt_irrefl _ ht
        simpa [hne] using hω z t ht' with ⟨hgw, htop⟩
      have hgw1 : greedyWord η₀ (n₀ + (k + 1)) ω = x :: (detRun hconn η k).2.1 ++ α₀ := by
        rw [Nat.add_succ]; dsimp only [greedyWord]; rw [htop, hp, hgw, List.cons_append]
      have hfi : flatInstr (ω.move x) (ω.sleep x)
          (wordOdom ((detRun hconn η k).2.1 ++ α₀) x) = goodInstr hconn (detRun hconn η k).1 x := by
        rw [wordOdom_append, Nat.add_comm]
        simpa using hω x (wordOdom (detRun hconn η k).2.1 x) (by rw [wordOdom_cons_self]; omega)
      exact ⟨hgw1, by rw [hgw1, List.cons_append, toppleOn_cons, restrictConfig_univ, hfi, ← hgw,
        htop]⟩

private def wordsUpTo : ℕ → Finset (List V)
  | 0 => {[]}
  | n + 1 => wordsUpTo n ∪ (Finset.univ ×ˢ wordsUpTo n).image (fun p ↦ p.1 :: p.2)

private lemma mem_wordsUpTo_of_length_le : ∀ {n : ℕ} {α : List V}, α.length ≤ n → α ∈ wordsUpTo n
  | 0, α, h => by simp [wordsUpTo, List.length_eq_zero_iff.mp (Nat.le_zero.mp h)]
  | n + 1, [], _ => Finset.mem_union_left _ (mem_wordsUpTo_of_length_le (Nat.zero_le _))
  | n + 1, x :: α, h => Finset.mem_union_right _ <| Finset.mem_image.mpr
      ⟨(x, α), Finset.mem_product.mpr ⟨Finset.mem_univ x,
        mem_wordsUpTo_of_length_le (Nat.le_of_succ_le_succ h)⟩, rfl⟩

private lemma minStepProb_le_toReal {adj : V → Finset V}
    (hadj : ∀ x : V, (adj x).Nonempty) {lam : ℝ} (hlam : 0 < lam) {x : V}
    {ι : ARWInstr V} (hι : ValidInstr adj x ι) :
    min (lam / (1 + lam)) (1 / ((1 + lam) * Fintype.card V)) ≤ (instrProb adj lam x ι).toReal := by
  cases ι with
  | sleep =>
    rw [instrProb, ENNReal.toReal_ofReal (div_nonneg hlam.le (by linarith))]; exact min_le_left _ _
  | move y =>
    have hy : y ∈ adj x := hι
    simp only [instrProb, hy, ↓reduceIte, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    rw [ENNReal.toReal_ofReal (div_nonneg zero_le_one (by linarith)),
      show 1 / (1 + lam) * ((adj x).card : ℝ)⁻¹ = 1 / ((1 + lam) * (adj x).card) by field_simp]
    exact (min_le_right _ _).trans <|
      one_div_le_one_div_of_le (mul_pos (by linarith) (Nat.cast_pos.mpr (hadj x).card_pos))
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (adj x).card_le_univ) (by linarith))

private lemma measure_flatPrefix_inter_suffix_eq [MeasurableSpace V] [MeasurableSingletonClass V]
    {adj : V → Finset V} (hadj : ∀ x, (adj x).Nonempty) {lam : ℝ} (hlam : 0 ≤ lam)
    (u m : V → ℕ) (ι₀ : (x : V) → Fin (u x) → ARWInstr V) (κ : V → ℕ → ARWInstr V) :
    MeasurableSet ({ω | flatPrefix u ω = ι₀} ∩
        {ω | ∀ x : V, ∀ s < m x, flatInstr (ω.move x) (ω.sleep x) (u x + s) = κ x s}) ∧
      arwStackMeasure adj lam ({ω | flatPrefix u ω = ι₀} ∩
          {ω | ∀ x : V, ∀ s < m x, flatInstr (ω.move x) (ω.sleep x) (u x + s) = κ x s}) =
        arwStackMeasure adj lam {ω | flatPrefix u ω = ι₀} *
          ∏ x : V, ∏ s ∈ Finset.range (m x), instrProb adj lam x (κ x s) := by
  let ιComb (x : V) (t : ℕ) : ARWInstr V := if h : t < u x then ι₀ x ⟨t, h⟩ else κ x (t - u x)
  have h1 : {ω : ARWStack V | flatPrefix u ω = ι₀} =
      {ω | ∀ x : V, ∀ t < u x, flatInstr (ω.move x) (ω.sleep x) t = ιComb x t} := by
    ext ω; simp only [Set.mem_ofPred_eq, flatPrefix, funext_iff, ιComb]
    exact ⟨fun h x t ht ↦ by simpa [ht] using h x ⟨t, ht⟩,
      fun h x ⟨t, ht⟩ ↦ by simpa [ht] using h x t ht⟩
  have h2f : {ω : ARWStack V | flatPrefix u ω = ι₀} ∩
        {ω | ∀ x : V, ∀ s < m x, flatInstr (ω.move x) (ω.sleep x) (u x + s) = κ x s} =
      {ω | flatPrefix (fun x ↦ u x + m x) ω = fun x t ↦ ιComb x t.val} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, flatPrefix, funext_iff, ιComb]
    refine ⟨fun ⟨hp, hsuf⟩ x ⟨t, ht⟩ ↦ ?_,
      fun hall ↦ ⟨fun x ⟨t, ht⟩ ↦ by simpa [ht] using hall x ⟨t, by omega⟩,
        fun x s hs ↦ by simpa using hall x ⟨u x + s, by omega⟩⟩⟩
    by_cases htu : t < u x <;> [simpa [htu] using hp x ⟨t, htu⟩;
      (have h := hsuf x (t - u x) (by omega)
       rw [show u x + (t - u x) = t by omega] at h; simpa [htu] using h)]
  have h2 : {ω : ARWStack V | flatPrefix (fun x ↦ u x + m x) ω = fun x t ↦ ιComb x t.val} =
      {ω | ∀ x : V, ∀ t < u x + m x, flatInstr (ω.move x) (ω.sleep x) t = ιComb x t} := by
    ext ω; simp only [Set.mem_ofPred_eq, flatPrefix, funext_iff]
    exact ⟨fun h x t ht ↦ h x ⟨t, ht⟩, fun h x ⟨t, ht⟩ ↦ h x t ht⟩
  refine ⟨h2f ▸ measurableSet_flatPrefix_eq _ _, ?_⟩
  rw [h2f, h2, h1, measure_forall_flatInstr_eq hadj hlam (fun x ↦ u x + m x) ιComb,
    measure_forall_flatInstr_eq hadj hlam u ιComb, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [Finset.prod_range_add]; congr 1; exact Finset.prod_congr rfl fun s _ ↦ by simp [ιComb]

/-- Almost-sure conservative stabilization: on any finite vertex set `V` with nonempty strongly
connected out-neighborhoods `adj`, positive sleep rate `0 < lam`, and initial configuration `η₀`
satisfying `∑ x, (η₀ x).particleCount ≤ Fintype.card V`, `arwStackMeasure adj lam`-almost every
stack stabilizes `(ω, η₀)` on `Finset.univ`. -/
theorem ae_stabilizesOn_univ_of_sum_le_card [MeasurableSpace V] [MeasurableSingletonClass V]
    {adj : V → Finset V} (hadj : ∀ x : V, (adj x).Nonempty) (hconn : IsAdjConnected adj)
    {lam : ℝ} (hlam : 0 < lam) {η₀ : V → ARWState}
    (hsum : ∑ x : V, (η₀ x).particleCount ≤ Fintype.card V) :
    ∀ᵐ ω ∂arwStackMeasure adj lam, StabilizesOn Finset.univ ω η₀ := by
  classical
  let μ := arwStackMeasure adj lam
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_arwStackMeasure hadj lam
  by_cases hV : Nonempty V
  · let B : ℕ := potentialBound hconn
    let ew (r : ℕ) (ω : ARWStack V) : List V := greedyWord η₀ (r * B) ω
    let NotStab (r : ℕ) : Set (ARWStack V) :=
      {ω | ¬ IsStableOn Finset.univ (toppleOn Finset.univ ω η₀ (ew r ω))}
    let idx := Σ α : List V, ((x : V) → Fin (wordOdom α x) → ARWInstr V)
    let S_idx (r : ℕ) : Finset idx := (wordsUpTo (r * B)).sigma fun _ ↦ Finset.univ
    let piece (r : ℕ) (q : idx) : Set (ARWStack V) :=
      if ∃ ω₀ ∈ NotStab r, ew r ω₀ = q.1 ∧ flatPrefix (wordOdom q.1) ω₀ = q.2 then
        {ω | flatPrefix (wordOdom q.1) ω = q.2} else ∅
    have hNS_eq (r : ℕ) : NotStab r = ⋃ q ∈ S_idx r, piece r q := by
      ext ω; simp only [Set.mem_iUnion]
      refine ⟨fun hω ↦ ⟨⟨ew r ω, flatPrefix (wordOdom (ew r ω)) ω⟩,
        Finset.mem_sigma.mpr ⟨mem_wordsUpTo_of_length_le (length_greedyWord_le η₀ (r * B) ω),
          Finset.mem_univ _⟩, by
            dsimp only [piece]
            split_ifs with h <;> [rfl; exact absurd ⟨ω, hω, rfl, rfl⟩ h]⟩, fun ⟨q, _, hq⟩ ↦ ?_⟩
      dsimp only [piece] at hq; split_ifs at hq with hex
      · rcases hex with ⟨ω₀, hω₀, hew₀, hp₀⟩
        rcases q with ⟨α_q, f_q⟩; dsimp only at hew₀ hp₀ hq; subst hew₀ hp₀
        rcases greedyWord_congr η₀ (r * B) hq.symm with ⟨hgw, htop⟩
        simp only [NotStab, ew, Set.mem_ofPred_eq] at hω₀ ⊢; rwa [hgw, htop]
      · exact hq.elim
    have hmeas_p (r : ℕ) : ∀ q ∈ S_idx r, MeasurableSet (piece r q) := fun q _ ↦ by
      dsimp only [piece]; split_ifs <;> [exact measurableSet_flatPrefix_eq _ _; exact .empty]
    set pmin := min (lam / (1 + lam)) (1 / ((1 + lam) * Fintype.card V))
    have hpmin_pos : 0 < pmin := lt_min (div_pos hlam (by linarith))
      (div_pos one_pos (mul_pos (by linarith) (Nat.cast_pos.mpr Fintype.card_pos)))
    have hpmin_lt1 : pmin < 1 :=
      lt_of_le_of_lt (min_le_left _ _) ((div_lt_one (by linarith)).mpr (by linarith))
    have hq_nn : 0 ≤ 1 - pmin ^ B := sub_nonneg.mpr (pow_le_one₀ hpmin_pos.le hpmin_lt1.le)
    have hq_lt1 : 1 - pmin ^ B < 1 := sub_lt_self 1 (pow_pos hpmin_pos B)
    have hepoch_decay (r : ℕ) : μ.real (NotStab r) ≤ (1 - pmin ^ B) ^ r := by
      induction r with
      | zero => simp
      | succ r ih =>
        have hdisj : (S_idx r : Set idx).PairwiseDisjoint (piece r) := fun q₁ _ q₂ _ hne ↦
          Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne <| by
            rcases q₁ with ⟨α₁, f₁⟩; rcases q₂ with ⟨α₂, f₂⟩; dsimp only [piece] at h₁ h₂
            split_ifs at h₁ with hex₁ <;> split_ifs at h₂ with hex₂
            · rcases hex₁ with ⟨ω₁, _, hew₁, hp₁⟩; rcases hex₂ with ⟨ω₂, _, hew₂, hp₂⟩
              dsimp only [ew] at hew₁ hp₁ hew₂ hp₂ h₁ h₂
              have hα : α₁ = α₂ :=
                ((greedyWord_congr η₀ (r * B) (ω₁ := ω₁) (ω₂ := ω)
                    (by rw [hew₁]; exact hp₁.trans h₁.symm)).1.trans hew₁).symm.trans
                ((greedyWord_congr η₀ (r * B) (ω₁ := ω₂) (ω₂ := ω)
                    (by rw [hew₂]; exact hp₂.trans h₂.symm)).1.trans hew₂)
              subst hα; exact Sigma.ext rfl (heq_of_eq (h₁.symm.trans h₂))
            all_goals contradiction
        have hNS_sub : NotStab (r + 1) ⊆ NotStab r := fun ω hω hst ↦ by
          simp only [NotStab, ew, Set.mem_ofPred_eq] at hω ⊢
          rw [Nat.succ_mul, greedyWord_add_of_stable η₀ (r * B) ω hst B] at hω; exact hω hst
        have hlhs_le : μ.real (NotStab (r + 1)) ≤
            ∑ q ∈ S_idx r, μ.real (piece r q ∩ NotStab (r + 1)) :=
          (congrArg _ (by rw [← Set.iUnion₂_inter, ← hNS_eq r,
            Set.inter_eq_right.mpr hNS_sub])).trans_le (measureReal_biUnion_finset_le _ _)
        have hstep_le : ∑ q ∈ S_idx r, μ.real (piece r q ∩ NotStab (r + 1)) ≤
            (1 - pmin ^ B) * μ.real (NotStab r) := by
          rw [hNS_eq r, measureReal_biUnion_finset hdisj (hmeas_p r) (fun _ _ ↦ measure_ne_top _ _),
            Finset.mul_sum]
          refine Finset.sum_le_sum fun q _ ↦ ?_
          dsimp only [piece]; split_ifs with hex
          · rcases hex with ⟨ω₀, _, hew₀, hp₀⟩
            rcases q with ⟨α, f₀⟩; dsimp only at hew₀ hp₀ ⊢; subst hew₀
            let η := toppleOn Finset.univ ω₀ η₀ (ew r ω₀)
            have hm : ∑ v : V, (η v).particleCount ≤ Fintype.card V :=
              (sum_particleCount_toppleOn_univ (isLegalSeq_greedyWord η₀ (r * B) ω₀)).trans_le hsum
            rcases detRun_spec hconn hm B with ⟨_, hpot_B, hv_B, hlen_B⟩
            have hst_B : IsStableOn Finset.univ (detRun hconn η B).1 :=
              hpot_B.resolve_right (by have := configPotential_lt_bound hconn hm; dsimp [B]; omega)
            let β := (detRun hconn η B).2.1; let κ := (detRun hconn η B).2.2
            let Pre : Set (ARWStack V) := {ω | flatPrefix (wordOdom (ew r ω₀)) ω = f₀}
            let Suf : Set (ARWStack V) := {ω | ∀ x : V, ∀ s < wordOdom β x,
              flatInstr (ω.move x) (ω.sleep x) (wordOdom (ew r ω₀) x + s) = κ x s}
            rcases measure_flatPrefix_inter_suffix_eq hadj hlam.le
              (wordOdom (ew r ω₀)) (wordOdom β) f₀ κ with ⟨hSuf_meas, hSuf_eq⟩
            have hSuf_disj : Disjoint (Pre ∩ NotStab (r + 1)) (Pre ∩ Suf) :=
              Set.disjoint_left.mpr fun ω ⟨hωp, hωns⟩ ⟨_, hωsuf⟩ ↦ by
                rcases greedyWord_congr η₀ (r * B) (hp₀.trans hωp.symm) with ⟨hgw, htop⟩
                have hωsuf' : ∀ z : V, ∀ t < wordOdom (detRun hconn
                    (toppleOn Finset.univ ω η₀ (greedyWord η₀ (r * B) ω)) B).2.1 z,
                    flatInstr (ω.move z) (ω.sleep z) (wordOdom (greedyWord η₀ (r * B) ω) z + t) =
                    (detRun hconn (toppleOn Finset.univ ω η₀
                      (greedyWord η₀ (r * B) ω)) B).2.2 z t := by rw [hgw, htop]; exact hωsuf
                have hdet := (detRun_eq_greedyWord hconn η₀ (r * B) ω B hωsuf').2
                simp only [NotStab, ew, Set.mem_ofPred_eq] at hωns
                rw [Nat.succ_mul, hdet, hgw, htop] at hωns; exact hωns hst_B
            have hunion_le : μ.real (Pre ∩ NotStab (r + 1)) + μ.real (Pre ∩ Suf) ≤ μ.real Pre := by
              rw [← measureReal_union hSuf_disj hSuf_meas]
              exact measureReal_mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
            have hSuf_prob : pmin ^ B * μ.real Pre ≤ μ.real (Pre ∩ Suf) := by
              simp only [measureReal_def, μ, Pre, Suf]
              rw [hSuf_eq, ENNReal.toReal_mul, mul_comm ((arwStackMeasure adj lam) _).toReal]
              refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg; rw [ENNReal.toReal_prod]
              have hprod_ge : pmin ^ (∑ x : V, wordOdom β x) ≤
                  ∏ x : V, (∏ s ∈ Finset.range (wordOdom β x),
                    instrProb adj lam x (κ x s)).toReal := by
                rw [← Finset.prod_pow_eq_pow_sum]
                refine Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg hpmin_pos.le _) fun x _ ↦ ?_
                rw [ENNReal.toReal_prod, show pmin ^ wordOdom β x =
                    ∏ _ ∈ Finset.range (wordOdom β x), pmin by simp]
                exact Finset.prod_le_prod₀ (fun _ _ ↦ hpmin_pos.le) fun s hs ↦
                  minStepProb_le_toReal hadj hlam (hv_B x s (Finset.mem_range.mp hs))
              have hlen_eq : ∑ x : V, wordOdom β x = β.length := by
                induction β with | nil => simp | cons _ _ ihl => simp [Finset.sum_add_distrib, ihl]
              exact (pow_le_pow_of_le_one hpmin_pos.le hpmin_lt1.le
                (hlen_eq ▸ hlen_B)).trans hprod_ge
            linarith
          · simp
        exact hlhs_le.trans (hstep_le.trans
          (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left ih hq_nn))
    have hreal_zero : μ.real {ω : ARWStack V | ¬ StabilizesOn Finset.univ ω η₀} = 0 :=
      le_antisymm (ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1)
        (Filter.Eventually.of_forall fun r ↦
          le_trans (measureReal_mono (μ := μ) (s₁ := {ω | ¬ StabilizesOn Finset.univ ω η₀})
              (s₂ := NotStab r) (h₂ := measure_ne_top _ _) fun ω hns hst ↦
            hns ((stabilizesOn_iff _ _ _).mpr ⟨ew r ω,
              (isStabilizingSeq_iff _ _ _ _).mpr ⟨isLegalSeq_greedyWord η₀ (r * B) ω, hst⟩⟩))
            (hepoch_decay r))) measureReal_nonneg
    rw [ae_iff]; exact (measureReal_eq_zero_iff (h := measure_ne_top _ _)).mp hreal_zero
  · rw [not_nonempty_iff] at hV
    exact Filter.Eventually.of_forall fun ω ↦ (stabilizesOn_iff _ _ _).mpr
      ⟨[], (isStabilizingSeq_iff _ _ _ _).mpr ⟨trivial, fun x _ ↦ hV.elim x⟩⟩

end GreedyEpoch
end FlatCylinder

/-! ### 5. Discrete torus `Fin d → ZMod L` and dense indistinguishability conjecture -/

section DiscreteTorus

/-- Nearest-neighbor out-neighborhood on the discrete torus `Fin d → ZMod L`, obtained by adding
`+1` or `-1` in a single coordinate `i : Fin d`. -/
def torusNeighbors (d L : ℕ) (x : Fin d → ZMod L) : Finset (Fin d → ZMod L) :=
  (Finset.univ : Finset (Fin d × Bool)).image
    (fun p ↦ Function.update x p.1 (if p.2 then x p.1 + 1 else x p.1 - 1))

/-- Definitional expansion of `torusNeighbors`. -/
theorem torusNeighbors_def (d L : ℕ) (x : Fin d → ZMod L) :
    torusNeighbors d L x = (Finset.univ : Finset (Fin d × Bool)).image
      (fun p ↦ Function.update x p.1 (if p.2 then x p.1 + 1 else x p.1 - 1)) := by rfl

/-- Membership characterization for `torusNeighbors d L x`. -/
@[simp]
theorem mem_torusNeighbors {d L : ℕ} {x y : Fin d → ZMod L} :
    y ∈ torusNeighbors d L x ↔
      ∃ p : Fin d × Bool, Function.update x p.1 (if p.2 then x p.1 + 1 else x p.1 - 1) = y := by
  simp [torusNeighbors]

/-- In dimension `d ≥ 1`, every torus site has at least one nearest neighbor. -/
theorem torusNeighbors_nonempty (d L : ℕ) [NeZero d] (x : Fin d → ZMod L) :
    (torusNeighbors d L x).Nonempty :=
  ⟨Function.update x 0 (x 0 + 1), mem_torusNeighbors.mpr ⟨(0, true), rfl⟩⟩

/-- Nearest-neighbor adjacency on `Fin d → ZMod L` is symmetric. -/
theorem torusNeighbors_symm {d L : ℕ} {x y : Fin d → ZMod L} :
    y ∈ torusNeighbors d L x ↔ x ∈ torusNeighbors d L y := by
  have h (u v : Fin d → ZMod L) (huv : v ∈ torusNeighbors d L u) : u ∈ torusNeighbors d L v := by
    rcases mem_torusNeighbors.mp huv with ⟨⟨i, b⟩, rfl⟩; refine mem_torusNeighbors.mpr ⟨(i, !b), ?_⟩
    ext j; by_cases hj : j = i <;> [ (subst hj; cases b <;> simp); simp [Function.update_of_ne hj] ]
  exact ⟨h x y, h y x⟩

/-- Nearest-neighbor adjacency on `Fin d → ZMod L` is translation-equivariant. -/
theorem torusNeighbors_add (d L : ℕ) (x h : Fin d → ZMod L) :
    torusNeighbors d L (x + h) = (torusNeighbors d L x).image (· + h) := by
  ext y; simp only [mem_torusNeighbors, Finset.mem_image]
  have hstep (p : Fin d × Bool) :
      Function.update (x + h) p.1 (if p.2 then (x + h) p.1 + 1 else (x + h) p.1 - 1) =
        Function.update x p.1 (if p.2 then x p.1 + 1 else x p.1 - 1) + h := by
    ext j; by_cases hj : j = p.1 <;>
      [ (subst hj; cases p.2 <;> simp <;> ring); simp [Function.update_of_ne hj] ]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨_, ⟨p, rfl⟩, by rw [← hp, hstep]⟩,
    fun ⟨_, ⟨p, rfl⟩, hp⟩ ↦ ⟨p, by rw [hstep, hp]⟩⟩

private lemma chain_append_overlap {V : Type*} {R : V → V → Prop} {p q : List V} {x y z : V}
    (hp : p.IsChain R ∧ p.head? = some x ∧ p.getLast? = some y)
    (hq : q.IsChain R ∧ q.head? = some y ∧ q.getLast? = some z) :
    ∃ r : List V, r.IsChain R ∧ r.head? = some x ∧ r.getLast? = some z := by
  rcases q with _ | ⟨y', _ | ⟨w, q''⟩⟩
  · simp at hq
  · rcases hq with ⟨_, hq_hd, hq_lt⟩
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hq_hd hq_lt
    subst y' z; exact ⟨p, hp⟩
  · rcases hq with ⟨hq_ch, hq_hd, hq_lt⟩
    simp only [List.head?_cons, Option.some.injEq] at hq_hd; subst y'
    rw [List.isChain_cons_cons] at hq_ch; refine ⟨p ++ w :: q'', ?_, ?_, ?_⟩
    · rw [List.isChain_append]; refine ⟨hp.1, hq_ch.2, fun a ha b hb ↦ ?_⟩
      rw [Option.mem_def, hp.2.2, Option.some.injEq] at ha; subst ha
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb; subst hb; exact hq_ch.1
    · cases p with | nil => simp at hp | cons _ _ => simpa using hp.2.1
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil w q'')]; simpa using hq_lt

private lemma torus_coord_steps {d L : ℕ} (i : Fin d) (b : Bool) :
    ∀ (m : ℕ) (x : Fin d → ZMod L), ∃ p : List (Fin d → ZMod L),
      p.IsChain (fun u v ↦ v ∈ torusNeighbors d L u) ∧ p.head? = some x ∧
      p.getLast? = some (Function.update x i (x i + if b then (m : ZMod L) else -(m : ZMod L)))
  | 0, x => ⟨[x], List.isChain_singleton _, rfl, by simp⟩
  | m + 1, x => by
    let x₁ := Function.update x i (if b then x i + 1 else x i - 1)
    have h₁ : [x, x₁].IsChain (fun u v ↦ v ∈ torusNeighbors d L u) ∧
        [x, x₁].head? = some x ∧ [x, x₁].getLast? = some x₁ :=
      ⟨List.isChain_cons_cons.mpr ⟨mem_torusNeighbors.mpr ⟨(i, b), rfl⟩,
        List.isChain_singleton _⟩, rfl, rfl⟩
    rcases torus_coord_steps i b m x₁ with ⟨q, hq⟩
    rw [show Function.update x₁ i (x₁ i + if b then (m : ZMod L) else -(m : ZMod L)) =
        Function.update x i (x i + if b then ((m + 1 : ℕ) : ZMod L) else -((m + 1 : ℕ) : ZMod L))
      by ext j; by_cases hj : j = i <;> [ (subst hj; dsimp [x₁]; cases b <;> simp <;> ring);
        (dsimp [x₁]; simp [Function.update_of_ne hj]) ]] at hq
    exact chain_append_overlap h₁ hq

/-- The discrete torus `(Fin d → ZMod L, torusNeighbors d L)` is strongly connected. -/
theorem isAdjConnected_torusNeighbors (d L : ℕ) : IsAdjConnected (torusNeighbors d L) := by
  have hint (a : ZMod L) : ∃ z : ℤ, (z : ZMod L) = a := by
    cases L with | zero => exact ⟨a, Int.cast_id⟩ | succ _ => exact ⟨a.val, by simp⟩
  have hcoord (i : Fin d) (x : Fin d → ZMod L) (c : ZMod L) : ∃ p : List (Fin d → ZMod L),
      p.IsChain (fun u v ↦ v ∈ torusNeighbors d L u) ∧ p.head? = some x ∧
      p.getLast? = some (Function.update x i c) := by
    rcases hint (c - x i) with ⟨m | m, hz⟩
    · rw [Int.ofNat_eq_natCast, Int.cast_natCast] at hz
      rcases torus_coord_steps (d := d) (L := L) i true m x with ⟨p, hp1, hp2, hp3⟩
      simp only [↓reduceIte, show x i + (m : ZMod L) = c by rw [hz]; ring] at hp3
      exact ⟨p, hp1, hp2, hp3⟩
    · rw [Int.cast_negSucc] at hz
      rcases torus_coord_steps (d := d) (L := L) i false (m + 1) x with ⟨p, hp1, hp2, hp3⟩
      simp only [Bool.false_eq_true, ↓reduceIte,
        show x i + -((m + 1 : ℕ) : ZMod L) = c by rw [hz]; ring] at hp3
      exact ⟨p, hp1, hp2, hp3⟩
  suffices ∀ k : ℕ, k ≤ d → ∀ x y : Fin d → ZMod L, (∀ j : Fin d, k ≤ j.val → x j = y j) →
      ∃ p : List (Fin d → ZMod L),
        p.IsChain (fun u v ↦ v ∈ torusNeighbors d L u) ∧ p.head? = some x ∧ p.getLast? = some y from
    fun x y ↦ this d le_rfl x y fun j hj ↦ absurd j.isLt (not_lt_of_ge hj)
  intro k; induction k with
  | zero =>
    intro _ x y hxy; obtain rfl : x = y := funext fun j ↦ hxy j (Nat.zero_le _)
    exact ⟨[x], List.isChain_singleton _, rfl, rfl⟩
  | succ k ih =>
    intro hkd x y hxy; let i : Fin d := ⟨k, hkd⟩
    rcases hcoord i x (y i) with ⟨p, hp⟩
    rcases ih (Nat.le_of_succ_le hkd) (Function.update x i (y i)) y (fun j hj ↦ by
      by_cases hji : j = i <;> [ (subst hji; simp);
        (have : j.val ≠ k := fun h ↦ hji (Fin.ext h)
         simp [Function.update_of_ne hji, hxy j (by omega)]) ]) with ⟨q, hq⟩
    exact chain_append_overlap hp hq

/-- Law of the terminal sleeping indicator configuration `(Fin d → ZMod L) → Bool` on the discrete
torus `(ZMod L)^d` (`L ≥ 1`) at sleep rate `lam` from initial profile `η₀`. -/
noncomputable def torusSleepLaw (d L : ℕ) [NeZero L] (lam : ℝ)
    (η₀ : (Fin d → ZMod L) → ℕ) : Measure ((Fin d → ZMod L) → Bool) :=
  (arwStackMeasure (torusNeighbors d L) lam).map
    (fun ω x ↦ decide (sleepField Finset.univ η₀ ω x = 1))

/-- Definitional expansion of `torusSleepLaw`. -/
theorem torusSleepLaw_def (d L : ℕ) [NeZero L] (lam : ℝ) (η₀ : (Fin d → ZMod L) → ℕ) :
    torusSleepLaw d L lam η₀ = (arwStackMeasure (torusNeighbors d L) lam).map
      (fun ω x ↦ decide (sleepField Finset.univ η₀ ω x = 1)) := by rfl

/-- For `d ≥ 1` and `L ≥ 1`, `torusSleepLaw d L lam η₀` is a probability measure. -/
instance instIsProbabilityMeasureTorusSleepLaw (d L : ℕ) [NeZero d] [NeZero L] (lam : ℝ)
    (η₀ : (Fin d → ZMod L) → ℕ) : IsProbabilityMeasure (torusSleepLaw d L lam η₀) := by
  have _ := isProbabilityMeasure_arwStackMeasure (torusNeighbors_nonempty d L) lam
  have hm : Measurable (fun (ω : ARWStack (Fin d → ZMod L)) (x : Fin d → ZMod L) ↦
      decide (sleepField Finset.univ η₀ ω x = 1)) :=
    Measurable.of_eval fun x ↦ (Measurable.of_discrete (f := fun n : ℕ ↦ decide (n = 1))).comp
      (measurable_sleepField Finset.univ η₀ x)
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- **Dense indistinguishability conjecture for activated random walk on the discrete torus**
(L. Levine and V. Silvestri, "Universality Conjectures for Activated Random Walk",
*Probability Surveys* 21 (2024), 1–27, DOI `10.1214/24-PS25`): for every particle density
`ζ ∈ (arwCriticalDensity d lam, 1]` and `ε > 0`, on sufficiently large tori `(ZMod L)^d` any two
initial profiles `η₁, η₂` of equal total mass in `[ζ L^d, L^d]` induce terminal sleeping laws at
total variation distance strictly below `ε`. -/
def ARWDenseIndistinguishableConjecture (d : ℕ) (lam : ℝ) : Prop :=
  ∀ ζ : ℝ, arwCriticalDensity d lam < ζ → ζ ≤ 1 →
    ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 2 ≤ L →
      ∀ η₁ η₂ : (Fin d → ZMod L) → ℕ, ∑ x, η₁ x = ∑ x, η₂ x →
        ζ * (L ^ d : ℝ) ≤ (∑ x, η₁ x : ℝ) → ∑ x, η₁ x ≤ L ^ d →
        probTvDist (torusSleepLaw d L lam η₁) (torusSleepLaw d L lam η₂) < ε

/-- Definitional expansion of `ARWDenseIndistinguishableConjecture`. -/
theorem arwDenseIndistinguishableConjecture_def (d : ℕ) (lam : ℝ) :
    ARWDenseIndistinguishableConjecture d lam =
      ∀ ζ : ℝ, arwCriticalDensity d lam < ζ → ζ ≤ 1 →
        ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 2 ≤ L →
          ∀ η₁ η₂ : (Fin d → ZMod L) → ℕ, ∑ x, η₁ x = ∑ x, η₂ x →
            ζ * (L ^ d : ℝ) ≤ (∑ x, η₁ x : ℝ) → ∑ x, η₁ x ≤ L ^ d →
            probTvDist (torusSleepLaw d L lam η₁) (torusSleepLaw d L lam η₂) < ε := by rfl

/-- Characterization of `ARWDenseIndistinguishableConjecture`. -/
@[simp]
theorem arwDenseIndistinguishableConjecture_iff {d : ℕ} {lam : ℝ} :
    ARWDenseIndistinguishableConjecture d lam ↔
      ∀ ζ : ℝ, arwCriticalDensity d lam < ζ → ζ ≤ 1 →
        ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 2 ≤ L →
          ∀ η₁ η₂ : (Fin d → ZMod L) → ℕ, ∑ x, η₁ x = ∑ x, η₂ x →
            ζ * (L ^ d : ℝ) ≤ (∑ x, η₁ x : ℝ) → ∑ x, η₁ x ≤ L ^ d →
            probTvDist (torusSleepLaw d L lam η₁) (torusSleepLaw d L lam η₂) < ε := by rfl

/-! ### 6. Non-vacuity witness on `Fin 2 → ZMod 2` -/

/-- Non-vacuity witness on the `2`-dimensional discrete torus `Fin 2 → ZMod 2` at sleep rate
`lam = 1`: `torusNeighbors 2 2` is strongly connected, a `2`-particle configuration stabilizes
almost surely on `Finset.univ`, every `2`-site target sleeper set is reached with strictly positive
probability, a `5`-particle configuration deterministically fails to stabilize, and `torusSleepLaw`
is a probability measure. -/
theorem exists_nontrivial_conservativeStabilization_witness :
    IsAdjConnected (torusNeighbors 2 2) ∧
    (∀ᵐ ω ∂arwStackMeasure (torusNeighbors 2 2) 1,
      StabilizesOn Finset.univ ω (initConfig (fun x : Fin 2 → ZMod 2 ↦ if x = 0 then 2 else 0))) ∧
    0 < arwStackMeasure (torusNeighbors 2 2) 1
      {ω | StabilizesOn Finset.univ ω
            (initConfig (fun x : Fin 2 → ZMod 2 ↦ if x = 0 then 2 else 0)) ∧
        ∀ x : Fin 2 → ZMod 2,
          (sleepField Finset.univ (fun y : Fin 2 → ZMod 2 ↦ if y = 0 then 2 else 0) ω x = 1 ↔
            x ∈ ({0, fun _ ↦ 1} : Finset (Fin 2 → ZMod 2)))} ∧
    (∀ ω : ARWStack (Fin 2 → ZMod 2),
      ¬ StabilizesOn Finset.univ ω (initConfig (fun x : Fin 2 → ZMod 2 ↦ if x = 0 then 5 else 0))) ∧
    IsProbabilityMeasure
      (torusSleepLaw 2 2 1 (fun x : Fin 2 → ZMod 2 ↦ if x = 0 then 2 else 0)) := by
  let η₂ (x : Fin 2 → ZMod 2) : ℕ := if x = 0 then 2 else 0
  let S : Finset (Fin 2 → ZMod 2) := {0, fun _ ↦ 1}
  have hcard : Fintype.card (Fin 2 → ZMod 2) = 4 := by simp
  have hS : ∑ x : Fin 2 → ZMod 2, η₂ x = S.card := by
    have hne : (0 : Fin 2 → ZMod 2) ≠ (fun _ ↦ 1) := fun h ↦ absurd (congrFun h 0) (by decide)
    simp [η₂, S, Finset.card_pair hne]
  exact ⟨isAdjConnected_torusNeighbors 2 2,
    ae_stabilizesOn_univ_of_sum_le_card (torusNeighbors_nonempty 2 2)
      (isAdjConnected_torusNeighbors 2 2) one_pos (by simp [hcard]),
    measure_sleepField_univ_eq_pos (torusNeighbors_nonempty 2 2)
      (isAdjConnected_torusNeighbors 2 2) one_pos η₂ S hS,
    fun ω ↦ not_stabilizesOn_univ_of_card_lt_sum (by simp [hcard]), inferInstance⟩

end DiscreteTorus

end ProbabilityTheory
