module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Zebra Optimization Algorithm and Block Coordinate Ascent

Reusable optimization infrastructure for the Zebra Optimization Algorithm (ZOA) and alternating
two-block coordinate ascent over finite nonempty linearly ordered ensembles `ι` and real vector
and normed spaces `E`:

1. **Schedules and states**: `PaperLib.Optimization.ZebraOptimization.ZebraCoeffs`,
   `PaperLib.Optimization.ZebraOptimization.IsAdmissibleSchedule`, and
   `PaperLib.Optimization.ZebraOptimization.ZebraState`.
2. **Phase 1 foraging and Phase 2 predator-defense operators**:
   `PaperLib.Optimization.ZebraOptimization.foragingUpdate`,
   `PaperLib.Optimization.ZebraOptimization.foragingUpdate_eq_add_smul`,
   `PaperLib.Optimization.ZebraOptimization.norm_foragingUpdate_le`,
   `PaperLib.Optimization.ZebraOptimization.norm_foragingUpdate_le_add_of_admissible`,
   `PaperLib.Optimization.ZebraOptimization.defenseUpdate`,
   `PaperLib.Optimization.ZebraOptimization.defenseUpdate_eq_self_of_iter_eq`,
   `PaperLib.Optimization.ZebraOptimization.norm_defenseUpdate_le_of_le_half`, and
   `PaperLib.Optimization.ZebraOptimization.norm_defenseUpdate_le_of_half_lt`.
3. **Canonical pioneer selection, feasible greedy updates, and population trajectories**:
   `PaperLib.Optimization.ZebraOptimization.bestZebraIdx`,
   `PaperLib.Optimization.ZebraOptimization.greedyMaximize`,
   `PaperLib.Optimization.ZebraOptimization.zebraInit`,
   `PaperLib.Optimization.ZebraOptimization.zebraStep`,
   `PaperLib.Optimization.ZebraOptimization.zebraTrajectory`,
   monotone ascent of pioneer and individual objectives, persistent feasibility, `ciSup`
   convergence (`PaperLib.Optimization.ZebraOptimization.tendsto_f_zebraTrajectory_pioneer`), and
   vanishing consecutive increments
   (`PaperLib.Optimization.ZebraOptimization.exists_zebraTrajectory_diff_le`).
4. **Alternating two-block coordinate ascent and concrete witnesses**:
   `PaperLib.Optimization.ZebraOptimization.bcdTrajectory`, monotone ascent, persistent feasibility,
   `ciSup` convergence (`PaperLib.Optimization.ZebraOptimization.tendsto_f_bcdTrajectory`),
   vanishing increments (`PaperLib.Optimization.ZebraOptimization.exists_bcdTrajectory_diff_le`),
   `PaperLib.Optimization.ZebraOptimization.foragingUpdate_unitInterval_escape`,
   `PaperLib.Optimization.ZebraOptimization.sampleZebraCoeffs`, and
   `PaperLib.Optimization.ZebraOptimization.coupledBlockLocalMax_lt_globalMax`.

## Main declarations

- `PaperLib.Optimization.ZebraOptimization.ZebraCoeffs`,
  `PaperLib.Optimization.ZebraOptimization.IsAdmissibleSchedule`,
  `PaperLib.Optimization.ZebraOptimization.isAdmissibleSchedule_def`,
  `PaperLib.Optimization.ZebraOptimization.isAdmissibleSchedule_iff`,
  `PaperLib.Optimization.ZebraOptimization.ZebraState`.
- `PaperLib.Optimization.ZebraOptimization.foragingUpdate`,
  `PaperLib.Optimization.ZebraOptimization.foragingUpdate_def`,
  `PaperLib.Optimization.ZebraOptimization.foragingUpdate_eq_add_smul`,
  `PaperLib.Optimization.ZebraOptimization.foragingUpdate_zero_rand`,
  `PaperLib.Optimization.ZebraOptimization.foragingUpdate_self_one`,
  `PaperLib.Optimization.ZebraOptimization.norm_foragingUpdate_le`,
  `PaperLib.Optimization.ZebraOptimization.norm_foragingUpdate_le_add_of_admissible`.
- `PaperLib.Optimization.ZebraOptimization.defenseUpdate`,
  `PaperLib.Optimization.ZebraOptimization.defenseUpdate_def`,
  `PaperLib.Optimization.ZebraOptimization.defenseUpdate_of_le_half`,
  `PaperLib.Optimization.ZebraOptimization.defenseUpdate_of_half_lt`,
  `PaperLib.Optimization.ZebraOptimization.defenseUpdate_eq_self_of_iter_eq`,
  `PaperLib.Optimization.ZebraOptimization.norm_defenseUpdate_le_of_le_half`,
  `PaperLib.Optimization.ZebraOptimization.norm_defenseUpdate_le_of_half_lt`.
- `PaperLib.Optimization.ZebraOptimization.bestZebraIdx`,
  `PaperLib.Optimization.ZebraOptimization.f_bestZebraIdx_eq_sup'`,
  `PaperLib.Optimization.ZebraOptimization.le_f_bestZebraIdx`,
  `PaperLib.Optimization.ZebraOptimization.bestZebraIdx_eq_iff`,
  `PaperLib.Optimization.ZebraOptimization.greedyMaximize`,
  `PaperLib.Optimization.ZebraOptimization.greedyMaximize_def`,
  `PaperLib.Optimization.ZebraOptimization.f_le_f_greedyMaximize`,
  `PaperLib.Optimization.ZebraOptimization.feasible_greedyMaximize`,
  `PaperLib.Optimization.ZebraOptimization.zebraInit`,
  `PaperLib.Optimization.ZebraOptimization.zebraStep`,
  `PaperLib.Optimization.ZebraOptimization.zebraTrajectory`,
  `PaperLib.Optimization.ZebraOptimization.f_zebraTrajectory_pioneer_monotone`,
  `PaperLib.Optimization.ZebraOptimization.f_zebraTrajectory_pop_monotone`,
  `PaperLib.Optimization.ZebraOptimization.zebraTrajectory_feasible`,
  `PaperLib.Optimization.ZebraOptimization.tendsto_f_zebraTrajectory_pioneer`,
  `PaperLib.Optimization.ZebraOptimization.exists_zebraTrajectory_diff_le`.
- `PaperLib.Optimization.ZebraOptimization.bcdTrajectory`,
  `PaperLib.Optimization.ZebraOptimization.f_bcdTrajectory_monotone`,
  `PaperLib.Optimization.ZebraOptimization.bcdTrajectory_feasible`,
  `PaperLib.Optimization.ZebraOptimization.tendsto_f_bcdTrajectory`,
  `PaperLib.Optimization.ZebraOptimization.exists_bcdTrajectory_diff_le`,
  `PaperLib.Optimization.ZebraOptimization.foragingUpdate_unitInterval_escape`,
  `PaperLib.Optimization.ZebraOptimization.sampleZebraCoeffs`,
  `PaperLib.Optimization.ZebraOptimization.isAdmissibleSchedule_sampleZebraCoeffs`,
  `PaperLib.Optimization.ZebraOptimization.coupledBlockObj`,
  `PaperLib.Optimization.ZebraOptimization.coupledBlockLocalMax_lt_globalMax`.
-/

public section

namespace PaperLib.Optimization.ZebraOptimization

/-! ### Schedules and states -/

section SchedulesAndStates

variable {ι : Type*}

/-- Parameter schedule for the Zebra Optimization Algorithm over population index type `ι`. -/
@[ext] structure ZebraCoeffs (ι : Type*) where
  /-- Foraging scaling factor `ω` (typically in `[1, 2]`). -/
  omega : ℝ
  /-- Predator-defense neighborhood scale `R` (typically in `[0, 1]`). -/
  defenseScale : ℝ
  /-- Maximum iteration horizon `Tmax`. -/
  maxIter : ℕ
  /-- Phase 1 foraging stochastic multiplier `r₁(t, i)` at iteration `t` for zebra `i`. -/
  forageRand : ℕ → ι → ℝ
  /-- Phase 2 predator-defense stochastic multiplier `r₂(t, i)` at iteration `t` for zebra `i`. -/
  defenseRand : ℕ → ι → ℝ

/-- Admissibility predicate for `c : ZebraCoeffs ι`: `c.omega ∈ [1, 2]`,
`c.defenseScale ∈ [0, 1]`, `0 < c.maxIter`, and `c.forageRand t i, c.defenseRand t i ∈ [0, 1]`. -/
@[expose] def IsAdmissibleSchedule (c : ZebraCoeffs ι) : Prop :=
  c.omega ∈ Set.Icc (1 : ℝ) 2 ∧ c.defenseScale ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < c.maxIter ∧
    (∀ t i, c.forageRand t i ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ t i, c.defenseRand t i ∈ Set.Icc (0 : ℝ) 1)

/-- Definitional equality for `PaperLib.Optimization.ZebraOptimization.IsAdmissibleSchedule`. -/
theorem isAdmissibleSchedule_def (c : ZebraCoeffs ι) :
    IsAdmissibleSchedule c =
      (c.omega ∈ Set.Icc (1 : ℝ) 2 ∧ c.defenseScale ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < c.maxIter ∧
        (∀ t i, c.forageRand t i ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ t i, c.defenseRand t i ∈ Set.Icc (0 : ℝ) 1)) := rfl

/-- Logical equivalence unfolding `PaperLib.Optimization.ZebraOptimization.IsAdmissibleSchedule`. -/
theorem isAdmissibleSchedule_iff {c : ZebraCoeffs ι} :
    IsAdmissibleSchedule c ↔
      c.omega ∈ Set.Icc (1 : ℝ) 2 ∧ c.defenseScale ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < c.maxIter ∧
        (∀ t i, c.forageRand t i ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ t i, c.defenseRand t i ∈ Set.Icc (0 : ℝ) 1) := Iff.rfl

/-- Foraging scale `c.omega` of an admissible schedule lies in `Set.Icc 1 2`. -/
theorem IsAdmissibleSchedule.omega_mem_Icc {c : ZebraCoeffs ι} (h : IsAdmissibleSchedule c) :
    c.omega ∈ Set.Icc (1 : ℝ) 2 := h.1

/-- Foraging scale `c.omega` of an admissible schedule satisfies `1 ≤ c.omega`. -/
theorem IsAdmissibleSchedule.one_le_omega {c : ZebraCoeffs ι} (h : IsAdmissibleSchedule c) :
    1 ≤ c.omega := h.1.1

/-- Foraging scale `c.omega` of an admissible schedule satisfies `c.omega ≤ 2`. -/
theorem IsAdmissibleSchedule.omega_le_two {c : ZebraCoeffs ι} (h : IsAdmissibleSchedule c) :
    c.omega ≤ 2 := h.1.2

/-- Defense scale `c.defenseScale` of an admissible schedule lies in `Set.Icc 0 1`. -/
theorem IsAdmissibleSchedule.defenseScale_mem_Icc {c : ZebraCoeffs ι}
    (h : IsAdmissibleSchedule c) : c.defenseScale ∈ Set.Icc (0 : ℝ) 1 := h.2.1

/-- Defense scale `c.defenseScale` of an admissible schedule is nonnegative. -/
theorem IsAdmissibleSchedule.defenseScale_nonneg {c : ZebraCoeffs ι}
    (h : IsAdmissibleSchedule c) : 0 ≤ c.defenseScale := h.2.1.1

/-- Defense scale `c.defenseScale` of an admissible schedule is at most `1`. -/
theorem IsAdmissibleSchedule.defenseScale_le_one {c : ZebraCoeffs ι}
    (h : IsAdmissibleSchedule c) : c.defenseScale ≤ 1 := h.2.1.2

/-- Maximum iteration horizon `c.maxIter` of an admissible schedule is strictly positive. -/
theorem IsAdmissibleSchedule.maxIter_pos {c : ZebraCoeffs ι} (h : IsAdmissibleSchedule c) :
    0 < c.maxIter := h.2.2.1

/-- Foraging random multiplier `c.forageRand t i` of an admissible schedule lies in `[0, 1]`. -/
theorem IsAdmissibleSchedule.forageRand_mem_Icc {c : ZebraCoeffs ι}
    (h : IsAdmissibleSchedule c) (t : ℕ) (i : ι) :
    c.forageRand t i ∈ Set.Icc (0 : ℝ) 1 := h.2.2.2.1 t i

/-- Foraging random multiplier `c.forageRand t i` of an admissible schedule is nonnegative. -/
theorem IsAdmissibleSchedule.forageRand_nonneg {c : ZebraCoeffs ι}
    (h : IsAdmissibleSchedule c) (t : ℕ) (i : ι) :
    0 ≤ c.forageRand t i := (h.2.2.2.1 t i).1

/-- Foraging random multiplier `c.forageRand t i` of an admissible schedule is at most `1`. -/
theorem IsAdmissibleSchedule.forageRand_le_one {c : ZebraCoeffs ι}
    (h : IsAdmissibleSchedule c) (t : ℕ) (i : ι) :
    c.forageRand t i ≤ 1 := (h.2.2.2.1 t i).2

/-- Defense random multiplier `c.defenseRand t i` of an admissible schedule lies in `[0, 1]`. -/
theorem IsAdmissibleSchedule.defenseRand_mem_Icc {c : ZebraCoeffs ι}
    (h : IsAdmissibleSchedule c) (t : ℕ) (i : ι) :
    c.defenseRand t i ∈ Set.Icc (0 : ℝ) 1 := h.2.2.2.2 t i

/-- Defense random multiplier `c.defenseRand t i` of an admissible schedule is nonnegative. -/
theorem IsAdmissibleSchedule.defenseRand_nonneg {c : ZebraCoeffs ι}
    (h : IsAdmissibleSchedule c) (t : ℕ) (i : ι) :
    0 ≤ c.defenseRand t i := (h.2.2.2.2 t i).1

/-- Defense random multiplier `c.defenseRand t i` of an admissible schedule is at most `1`. -/
theorem IsAdmissibleSchedule.defenseRand_le_one {c : ZebraCoeffs ι}
    (h : IsAdmissibleSchedule c) (t : ℕ) (i : ι) :
    c.defenseRand t i ≤ 1 := (h.2.2.2.2 t i).2

/-- Instantaneous population state for ZOA over index type `ι` and search space `E`. -/
@[ext] structure ZebraState (ι E : Type*) where
  /-- Current population positions `pop i` for `i : ι`. -/
  pop : ι → E
  /-- Current pioneer zebra position `pioneer`. -/
  pioneer : E

end SchedulesAndStates

/-! ### Phase 1 foraging and Phase 2 predator-defense operators -/

section PhaseOperators

section VectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Phase 1 foraging candidate update `x + η • (xBest - ω • x)` toward the pioneer zebra
`xBest`. -/
@[expose] def foragingUpdate (η ω : ℝ) (x xBest : E) : E :=
  x + η • (xBest - ω • x)

/-- Definitional formula for `PaperLib.Optimization.ZebraOptimization.foragingUpdate`. -/
theorem foragingUpdate_def (η ω : ℝ) (x xBest : E) :
    foragingUpdate η ω x xBest = x + η • (xBest - ω • x) := rfl

/-- Linear-combination form `(1 - η * ω) • x + η • xBest` of
`PaperLib.Optimization.ZebraOptimization.foragingUpdate`. -/
theorem foragingUpdate_eq_add_smul (η ω : ℝ) (x xBest : E) :
    foragingUpdate η ω x xBest = (1 - η * ω) • x + η • xBest := by
  rw [foragingUpdate_def, smul_sub, smul_smul, sub_smul, one_smul]
  abel

/-- Zero random multiplier leaves `x` unchanged under
`PaperLib.Optimization.ZebraOptimization.foragingUpdate`. -/
@[simp, grind =]
theorem foragingUpdate_zero_rand (ω : ℝ) (x xBest : E) :
    foragingUpdate 0 ω x xBest = x := by
  simp [foragingUpdate]

/-- At consensus `xBest = x` with unit scale `ω = 1`,
`PaperLib.Optimization.ZebraOptimization.foragingUpdate` fixes `x`. -/
@[simp, grind =]
theorem foragingUpdate_self_one (η : ℝ) (x : E) :
    foragingUpdate η 1 x x = x := by
  simp [foragingUpdate]

/-- Phase 2 predator-defense candidate update: local shrinking perturbation when `η ≤ 1 / 2`,
and offensive pursuit/escape relative to `xAttack` when `1 / 2 < η`. -/
@[expose] noncomputable def defenseUpdate (η R ω : ℝ) (t Tmax : ℕ) (xNew xAttack : E) : E :=
  if η ≤ 1 / 2 then
    xNew + (R * (2 * η - 1) * (1 - (t : ℝ) / (Tmax : ℝ))) • xNew
  else
    xNew + η • (xAttack - ω • xNew)

/-- Definitional formula for `PaperLib.Optimization.ZebraOptimization.defenseUpdate`. -/
theorem defenseUpdate_def (η R ω : ℝ) (t Tmax : ℕ) (xNew xAttack : E) :
    defenseUpdate η R ω t Tmax xNew xAttack =
      if η ≤ 1 / 2 then
        xNew + (R * (2 * η - 1) * (1 - (t : ℝ) / (Tmax : ℝ))) • xNew
      else
        xNew + η • (xAttack - ω • xNew) := rfl

/-- Branch formula for `PaperLib.Optimization.ZebraOptimization.defenseUpdate` when `η ≤ 1 / 2`. -/
theorem defenseUpdate_of_le_half {η : ℝ} (R ω : ℝ) (t Tmax : ℕ) (xNew xAttack : E)
    (hη : η ≤ 1 / 2) :
    defenseUpdate η R ω t Tmax xNew xAttack =
      xNew + (R * (2 * η - 1) * (1 - (t : ℝ) / (Tmax : ℝ))) • xNew := by
  rw [defenseUpdate_def]
  split_ifs
  rfl

/-- Branch formula for `PaperLib.Optimization.ZebraOptimization.defenseUpdate` when `1 / 2 < η`. -/
theorem defenseUpdate_of_half_lt {η : ℝ} (R ω : ℝ) (t Tmax : ℕ) (xNew xAttack : E)
    (hη : 1 / 2 < η) :
    defenseUpdate η R ω t Tmax xNew xAttack = xNew + η • (xAttack - ω • xNew) := by
  rw [defenseUpdate_def]
  split_ifs with h
  · exact absurd h (not_le_of_gt hη)
  · rfl

/-- At the final iteration `t = Tmax` with `0 < Tmax` and `η ≤ 1 / 2`,
`PaperLib.Optimization.ZebraOptimization.defenseUpdate` reduces to `xNew`. -/
theorem defenseUpdate_eq_self_of_iter_eq (η R ω : ℝ) {Tmax : ℕ} (hT : 0 < Tmax)
    (hη : η ≤ 1 / 2) (xNew xAttack : E) :
    defenseUpdate η R ω Tmax Tmax xNew xAttack = xNew := by
  have hTne : (Tmax : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rw [defenseUpdate_of_le_half R ω Tmax Tmax xNew xAttack hη, div_self hTne, sub_self,
    mul_zero, zero_smul, add_zero]

end VectorSpace

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_foragingUpdate_le (η ω : ℝ) (x xBest : E) :
    ‖foragingUpdate η ω x xBest‖ ≤ |1 - η * ω| * ‖x‖ + |η| * ‖xBest‖ := by
  rw [foragingUpdate_eq_add_smul]
  refine (norm_add_le _ _).trans ?_
  simp [norm_smul]

/-- Admissible-schedule norm bound `‖foragingUpdate η ω x xBest‖ ≤ ‖x‖ + ‖xBest‖` for
`η ∈ [0, 1]` and `ω ∈ [1, 2]`. -/
theorem norm_foragingUpdate_le_add_of_admissible {η ω : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) 1) (hω : ω ∈ Set.Icc (1 : ℝ) 2) (x xBest : E) :
    ‖foragingUpdate η ω x xBest‖ ≤ ‖x‖ + ‖xBest‖ := by
  have hω0 : 0 ≤ ω := by linarith [hω.1]
  have hprod_nonneg : 0 ≤ η * ω := mul_nonneg hη.1 hω0
  have hprod_le : η * ω ≤ 2 := by
    have hmul := mul_le_mul hη.2 hω.2 hω0 zero_le_one
    linarith
  have habs1 : |1 - η * ω| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs2 : |η| ≤ 1 := abs_le.mpr ⟨by linarith [hη.1], hη.2⟩
  have h1 : |1 - η * ω| * ‖x‖ ≤ ‖x‖ := by
    simpa using mul_le_of_le_one_left (norm_nonneg x) habs1
  have h2 : |η| * ‖xBest‖ ≤ ‖xBest‖ := by
    simpa using mul_le_of_le_one_left (norm_nonneg xBest) habs2
  exact (norm_foragingUpdate_le η ω x xBest).trans (add_le_add h1 h2)

/-- Two-sided radial scaling bound for `PaperLib.Optimization.ZebraOptimization.defenseUpdate` in
the defensive branch `η ∈ [0, 1 / 2]`. -/
theorem norm_defenseUpdate_le_of_le_half {η R : ℝ} (ω : ℝ) {t Tmax : ℕ}
    (hη : η ∈ Set.Icc (0 : ℝ) (1 / 2)) (hR : R ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ≤ Tmax) (hT : 0 < Tmax) (xNew xAttack : E) :
    (1 - R) * ‖xNew‖ ≤ ‖defenseUpdate η R ω t Tmax xNew xAttack‖ ∧
      ‖defenseUpdate η R ω t Tmax xNew xAttack‖ ≤ ‖xNew‖ := by
  have hTpos : (0 : ℝ) < (Tmax : ℝ) := Nat.cast_pos.mpr hT
  have ht_le : (t : ℝ) ≤ (Tmax : ℝ) := Nat.cast_le.mpr ht
  have hdiv_nonneg : 0 ≤ (t : ℝ) / (Tmax : ℝ) := div_nonneg (Nat.cast_nonneg t) hTpos.le
  have hdiv_le : (t : ℝ) / (Tmax : ℝ) ≤ 1 := (div_le_one hTpos).mpr ht_le
  set decay : ℝ := 1 - (t : ℝ) / (Tmax : ℝ)
  have hdecay_nonneg : 0 ≤ decay := sub_nonneg.mpr hdiv_le
  have hdecay_le : decay ≤ 1 := sub_le_self 1 hdiv_nonneg
  have h2η_nonpos : 2 * η - 1 ≤ 0 := by linarith [hη.2]
  have h2η_ge : -1 ≤ 2 * η - 1 := by linarith [hη.1]
  have hmid_nonpos : (2 * η - 1) * decay ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg h2η_nonpos hdecay_nonneg
  have hmid_ge : -1 ≤ (2 * η - 1) * decay := by nlinarith
  have hterm_nonpos : R * (2 * η - 1) * decay ≤ 0 := by
    rw [mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos hR.1 hmid_nonpos
  have hterm_ge : -R ≤ R * (2 * η - 1) * decay := by nlinarith [hR.1]
  set scale : ℝ := 1 + R * (2 * η - 1) * decay
  have hscale_ge : 1 - R ≤ scale := by dsimp [scale]; linarith
  have hscale_nonneg : 0 ≤ scale := by linarith [hR.2]
  have hscale_le : scale ≤ 1 := by dsimp [scale]; linarith
  have hdef : defenseUpdate η R ω t Tmax xNew xAttack = scale • xNew := by
    rw [defenseUpdate_of_le_half R ω t Tmax xNew xAttack hη.2]
    dsimp [scale, decay]
    rw [add_smul, one_smul]
  rw [hdef, norm_smul, Real.norm_of_nonneg hscale_nonneg]
  exact ⟨mul_le_mul_of_nonneg_right hscale_ge (norm_nonneg xNew),
    by simpa using mul_le_mul_of_nonneg_right hscale_le (norm_nonneg xNew)⟩

/-- Norm bound `‖defenseUpdate η R ω t Tmax xNew xAttack‖ ≤ ‖xNew‖ + ‖xAttack‖` in the
predator-evasion branch `1 / 2 < η ≤ 1` with `ω ∈ [1, 2]`. -/
theorem norm_defenseUpdate_le_of_half_lt {η : ℝ} (R : ℝ) {ω : ℝ} (t Tmax : ℕ)
    (hη₁ : 1 / 2 < η) (hη₂ : η ≤ 1) (hω : ω ∈ Set.Icc (1 : ℝ) 2) (xNew xAttack : E) :
    ‖defenseUpdate η R ω t Tmax xNew xAttack‖ ≤ ‖xNew‖ + ‖xAttack‖ := by
  rw [defenseUpdate_of_half_lt R ω t Tmax xNew xAttack hη₁]
  exact norm_foragingUpdate_le_add_of_admissible ⟨by linarith, hη₂⟩ hω xNew xAttack

end NormedSpace

end PhaseOperators

/-! ### Canonical pioneer selection, feasible greedy updates, and ZOA trajectories -/

section TrajectoryConvergence

section PioneerAndGreedy

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]

/-- Deterministic least-index maximizer attaining
`Finset.univ.sup' Finset.univ_nonempty (f ∘ pop)`. -/
@[expose] noncomputable def bestZebraIdx (f : E → ℝ) (pop : ι → E) : ι := by
  classical
  exact (Finset.univ.filter fun i ↦
      f (pop i) = Finset.univ.sup' Finset.univ_nonempty (f ∘ pop)).min' (by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (f ∘ pop)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩)

theorem f_bestZebraIdx_eq_sup' (f : E → ℝ) (pop : ι → E) :
    f (pop (bestZebraIdx f pop)) = Finset.univ.sup' Finset.univ_nonempty (f ∘ pop) := by
  classical
  have hmem := Finset.min'_mem (Finset.univ.filter fun i ↦
    f (pop i) = Finset.univ.sup' Finset.univ_nonempty (f ∘ pop)) (by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (f ∘ pop)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩)
  exact (Finset.mem_filter.mp hmem).2

/-- Every population member has objective value at most that of
`PaperLib.Optimization.ZebraOptimization.bestZebraIdx`. -/
theorem le_f_bestZebraIdx (f : E → ℝ) (pop : ι → E) (i : ι) :
    f (pop i) ≤ f (pop (bestZebraIdx f pop)) := by
  rw [f_bestZebraIdx_eq_sup' f pop]
  exact Finset.le_sup' (f ∘ pop) (Finset.mem_univ i)

/-- Any maximizer index `i` of `f ∘ pop` satisfies `bestZebraIdx f pop ≤ i`. -/
theorem bestZebraIdx_le_of_forall_ge {f : E → ℝ} {pop : ι → E} {i : ι}
    (hmax : ∀ j : ι, f (pop j) ≤ f (pop i)) : bestZebraIdx f pop ≤ i := by
  classical
  refine Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩)
  exact le_antisymm (Finset.le_sup' (f ∘ pop) (Finset.mem_univ i))
    (Finset.sup'_le Finset.univ_nonempty (f ∘ pop) fun j _ ↦ hmax j)

/-- Every index strictly below `bestZebraIdx f pop` has strictly smaller objective value. -/
theorem f_lt_bestZebraIdx_of_lt {f : E → ℝ} {pop : ι → E} {j : ι}
    (hj : j < bestZebraIdx f pop) : f (pop j) < f (pop (bestZebraIdx f pop)) := by
  by_contra hle
  push Not at hle
  exact (not_le_of_gt hj)
    (bestZebraIdx_le_of_forall_ge fun k ↦ (le_f_bestZebraIdx f pop k).trans hle)

/-- Unique characterization of `PaperLib.Optimization.ZebraOptimization.bestZebraIdx`. -/
theorem bestZebraIdx_eq_iff {f : E → ℝ} {pop : ι → E} {i : ι} :
    bestZebraIdx f pop = i ↔
      (∀ j : ι, f (pop j) ≤ f (pop i)) ∧ ∀ j < i, f (pop j) < f (pop i) := by
  refine ⟨?_, fun ⟨hmax, hstrict⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨le_f_bestZebraIdx f pop, fun _ hj ↦ f_lt_bestZebraIdx_of_lt hj⟩
  · apply le_antisymm (bestZebraIdx_le_of_forall_ge hmax)
    by_contra hlt
    push Not at hlt
    exact (not_le_of_gt (hstrict _ hlt)) (le_f_bestZebraIdx f pop i)

end PioneerAndGreedy

section GreedySelection

/-- Feasible greedy maximization update: accepts `cand` iff `feasible cand` and
`f cur < f cand`, retaining `cur` otherwise. -/
@[expose] noncomputable def greedyMaximize {E : Type*} (f : E → ℝ) (feasible : E → Prop)
    [DecidablePred feasible] (cur cand : E) : E :=
  if feasible cand ∧ f cur < f cand then cand else cur

/-- Definitional formula for `PaperLib.Optimization.ZebraOptimization.greedyMaximize`. -/
theorem greedyMaximize_def {E : Type*} (f : E → ℝ) (feasible : E → Prop)
    [DecidablePred feasible] (cur cand : E) :
    greedyMaximize f feasible cur cand =
      if feasible cand ∧ f cur < f cand then cand else cur := rfl

/-- When `cand` is feasible and strictly improves `f cur`,
`PaperLib.Optimization.ZebraOptimization.greedyMaximize` selects `cand`. -/
theorem greedyMaximize_of_lt {E : Type*} {f : E → ℝ} {feasible : E → Prop}
    [DecidablePred feasible] {cur cand : E} (hfeas : feasible cand) (hlt : f cur < f cand) :
    greedyMaximize f feasible cur cand = cand := by
  rw [greedyMaximize_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hfeas, hlt⟩ h

theorem greedyMaximize_of_not_feasible {E : Type*} {f : E → ℝ} {feasible : E → Prop}
    [DecidablePred feasible] {cur cand : E} (hfeas : ¬ feasible cand) :
    greedyMaximize f feasible cur cand = cur := by
  rw [greedyMaximize_def]
  split_ifs with h
  · exact absurd h.1 hfeas
  · rfl

theorem greedyMaximize_of_le {E : Type*} {f : E → ℝ} {feasible : E → Prop}
    [DecidablePred feasible] {cur cand : E} (hle : f cand ≤ f cur) :
    greedyMaximize f feasible cur cand = cur := by
  rw [greedyMaximize_def]
  split_ifs with h
  · exact absurd h.2 (not_lt.mpr hle)
  · rfl

@[simp, grind =]
theorem greedyMaximize_self {E : Type*} (f : E → ℝ) (feasible : E → Prop)
    [DecidablePred feasible] (x : E) :
    greedyMaximize f feasible x x = x :=
  greedyMaximize_of_le le_rfl

/-- `PaperLib.Optimization.ZebraOptimization.greedyMaximize` never decreases the objective value. -/
theorem f_le_f_greedyMaximize {E : Type*} (f : E → ℝ) (feasible : E → Prop)
    [DecidablePred feasible] (cur cand : E) :
    f cur ≤ f (greedyMaximize f feasible cur cand) := by
  rw [greedyMaximize_def]
  split_ifs with h
  · exact h.2.le
  · exact le_rfl

/-- `PaperLib.Optimization.ZebraOptimization.greedyMaximize` preserves feasibility of `cur`. -/
theorem feasible_greedyMaximize {E : Type*} {f : E → ℝ} {feasible : E → Prop}
    [DecidablePred feasible] {cur cand : E} (hcur : feasible cur) :
    feasible (greedyMaximize f feasible cur cand) := by
  rw [greedyMaximize_def]
  split_ifs with h
  · exact h.1
  · exact hcur

/-- If `cand` is feasible, then `f cand ≤ f (greedyMaximize f feasible cur cand)`. -/
theorem le_f_greedyMaximize_of_feasible {E : Type*} {f : E → ℝ} {feasible : E → Prop}
    [DecidablePred feasible] {cur cand : E} (hcand : feasible cand) :
    f cand ≤ f (greedyMaximize f feasible cur cand) := by
  rw [greedyMaximize_def]
  split_ifs with h
  · exact le_rfl
  · exact not_lt.mp fun hlt ↦ h ⟨hcand, hlt⟩

end GreedySelection

section ZebraRecursion

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]

/-- Initial ZOA state constructed from initial population `pop₀` and its canonical pioneer. -/
@[expose] noncomputable def zebraInit (f : E → ℝ) (pop₀ : ι → E) : ZebraState ι E :=
  ⟨pop₀, pop₀ (bestZebraIdx f pop₀)⟩

/-- Initial population of `PaperLib.Optimization.ZebraOptimization.zebraInit` equals `pop₀`. -/
@[simp, grind =]
theorem zebraInit_pop (f : E → ℝ) (pop₀ : ι → E) :
    (zebraInit f pop₀).pop = pop₀ := rfl

/-- Initial pioneer of `PaperLib.Optimization.ZebraOptimization.zebraInit` equals
`pop₀ (bestZebraIdx f pop₀)`. -/
@[simp, grind =]
theorem zebraInit_pioneer (f : E → ℝ) (pop₀ : ι → E) :
    (zebraInit f pop₀).pioneer = pop₀ (bestZebraIdx f pop₀) := rfl

variable [AddCommGroup E] [Module ℝ E]

/-- Single ZOA transition step: applies Phase 1 foraging with feasible greedy selection, then
Phase 2 predator defense with feasible greedy selection for each `i : ι`, and finally updates
`pioneer` via feasible greedy selection against the new population's canonical best member. -/
@[expose] noncomputable def zebraStep (f : E → ℝ) (feasible : E → Prop) [DecidablePred feasible]
    (c : ZebraCoeffs ι) (attackSel : ℕ → ι → ZebraState ι E → E) (t : ℕ)
    (s : ZebraState ι E) : ZebraState ι E :=
  let xNew : ι → E := fun i ↦
    greedyMaximize f feasible (s.pop i)
      (foragingUpdate (c.forageRand t i) c.omega (s.pop i) s.pioneer)
  let pop' : ι → E := fun i ↦
    greedyMaximize f feasible (xNew i)
      (defenseUpdate (c.defenseRand t i) c.defenseScale c.omega t c.maxIter
        (xNew i) (attackSel t i s))
  { pop := pop'
    pioneer := greedyMaximize f feasible s.pioneer (pop' (bestZebraIdx f pop')) }

/-- Population update formula after one `PaperLib.Optimization.ZebraOptimization.zebraStep`. -/
theorem zebraStep_pop (f : E → ℝ) (feasible : E → Prop) [DecidablePred feasible]
    (c : ZebraCoeffs ι) (attackSel : ℕ → ι → ZebraState ι E → E) (t : ℕ)
    (s : ZebraState ι E) (i : ι) :
    (zebraStep f feasible c attackSel t s).pop i =
      let xNew := greedyMaximize f feasible (s.pop i)
        (foragingUpdate (c.forageRand t i) c.omega (s.pop i) s.pioneer)
      greedyMaximize f feasible xNew
        (defenseUpdate (c.defenseRand t i) c.defenseScale c.omega t c.maxIter
          xNew (attackSel t i s)) := rfl

/-- Pioneer update formula after one `PaperLib.Optimization.ZebraOptimization.zebraStep`. -/
theorem zebraStep_pioneer (f : E → ℝ) (feasible : E → Prop) [DecidablePred feasible]
    (c : ZebraCoeffs ι) (attackSel : ℕ → ι → ZebraState ι E → E) (t : ℕ)
    (s : ZebraState ι E) :
    (zebraStep f feasible c attackSel t s).pioneer =
      greedyMaximize f feasible s.pioneer
        ((zebraStep f feasible c attackSel t s).pop
          (bestZebraIdx f (zebraStep f feasible c attackSel t s).pop)) := rfl

/-- Single-step objective improvement for each zebra `i` under
`PaperLib.Optimization.ZebraOptimization.zebraStep`. -/
theorem f_pop_le_f_zebraStep_pop (f : E → ℝ) (feasible : E → Prop) [DecidablePred feasible]
    (c : ZebraCoeffs ι) (attackSel : ℕ → ι → ZebraState ι E → E) (t : ℕ)
    (s : ZebraState ι E) (i : ι) :
    f (s.pop i) ≤ f ((zebraStep f feasible c attackSel t s).pop i) := by
  rw [zebraStep_pop]
  exact (f_le_f_greedyMaximize f feasible _ _).trans (f_le_f_greedyMaximize f feasible _ _)

/-- Single-step objective improvement for the pioneer under
`PaperLib.Optimization.ZebraOptimization.zebraStep`. -/
theorem f_pioneer_le_f_zebraStep_pioneer (f : E → ℝ) (feasible : E → Prop)
    [DecidablePred feasible] (c : ZebraCoeffs ι) (attackSel : ℕ → ι → ZebraState ι E → E)
    (t : ℕ) (s : ZebraState ι E) :
    f s.pioneer ≤ f (zebraStep f feasible c attackSel t s).pioneer := by
  rw [zebraStep_pioneer]
  exact f_le_f_greedyMaximize f feasible _ _

/-- Single-step feasibility preservation for each zebra `i` under
`PaperLib.Optimization.ZebraOptimization.zebraStep`. -/
theorem zebraStep_pop_feasible {f : E → ℝ} {feasible : E → Prop} [DecidablePred feasible]
    (c : ZebraCoeffs ι) (attackSel : ℕ → ι → ZebraState ι E → E) (t : ℕ)
    {s : ZebraState ι E} {i : ι} (hi : feasible (s.pop i)) :
    feasible ((zebraStep f feasible c attackSel t s).pop i) := by
  rw [zebraStep_pop]
  exact feasible_greedyMaximize (feasible_greedyMaximize hi)

/-- Single-step feasibility preservation for the pioneer under
`PaperLib.Optimization.ZebraOptimization.zebraStep`. -/
theorem zebraStep_pioneer_feasible {f : E → ℝ} {feasible : E → Prop} [DecidablePred feasible]
    (c : ZebraCoeffs ι) (attackSel : ℕ → ι → ZebraState ι E → E) (t : ℕ)
    {s : ZebraState ι E} (hp : feasible s.pioneer) :
    feasible (zebraStep f feasible c attackSel t s).pioneer := by
  rw [zebraStep_pioneer]
  exact feasible_greedyMaximize hp

/-- Multi-step ZOA population trajectory defined by recursion on `t : ℕ`. -/
@[expose] noncomputable def zebraTrajectory (f : E → ℝ) (feasible : E → Prop)
    [DecidablePred feasible] (c : ZebraCoeffs ι) (attackSel : ℕ → ι → ZebraState ι E → E)
    (pop₀ : ι → E) : ℕ → ZebraState ι E
  | 0 => zebraInit f pop₀
  | t + 1 => zebraStep f feasible c attackSel t
      (zebraTrajectory f feasible c attackSel pop₀ t)

/-- Step 0 state of `PaperLib.Optimization.ZebraOptimization.zebraTrajectory`. -/
@[simp, grind =]
theorem zebraTrajectory_zero (f : E → ℝ) (feasible : E → Prop) [DecidablePred feasible]
    (c : ZebraCoeffs ι) (attackSel : ℕ → ι → ZebraState ι E → E) (pop₀ : ι → E) :
    zebraTrajectory f feasible c attackSel pop₀ 0 = zebraInit f pop₀ := rfl

/-- Step `t + 1` transition of `PaperLib.Optimization.ZebraOptimization.zebraTrajectory`. -/
@[simp, grind =]
theorem zebraTrajectory_succ (f : E → ℝ) (feasible : E → Prop) [DecidablePred feasible]
    (c : ZebraCoeffs ι) (attackSel : ℕ → ι → ZebraState ι E → E) (pop₀ : ι → E) (t : ℕ) :
    zebraTrajectory f feasible c attackSel pop₀ (t + 1) =
      zebraStep f feasible c attackSel t (zebraTrajectory f feasible c attackSel pop₀ t) := rfl

/-- Monotonicity of the pioneer objective value along
`PaperLib.Optimization.ZebraOptimization.zebraTrajectory`. -/
theorem f_zebraTrajectory_pioneer_monotone (f : E → ℝ) (feasible : E → Prop)
    [DecidablePred feasible] (c : ZebraCoeffs ι) (attackSel : ℕ → ι → ZebraState ι E → E)
    (pop₀ : ι → E) :
    Monotone fun t ↦ f (zebraTrajectory f feasible c attackSel pop₀ t).pioneer :=
  monotone_nat_of_le_succ fun t ↦ by
    rw [zebraTrajectory_succ]
    exact f_pioneer_le_f_zebraStep_pioneer f feasible c attackSel t _

/-- Monotonicity of each individual zebra's objective value along
`PaperLib.Optimization.ZebraOptimization.zebraTrajectory`. -/
theorem f_zebraTrajectory_pop_monotone (f : E → ℝ) (feasible : E → Prop)
    [DecidablePred feasible] (c : ZebraCoeffs ι) (attackSel : ℕ → ι → ZebraState ι E → E)
    (pop₀ : ι → E) (i : ι) :
    Monotone fun t ↦ f ((zebraTrajectory f feasible c attackSel pop₀ t).pop i) :=
  monotone_nat_of_le_succ fun t ↦ by
    rw [zebraTrajectory_succ]
    exact f_pop_le_f_zebraStep_pop f feasible c attackSel t _ i

/-- Persistent feasibility of both the pioneer and every population member along
`PaperLib.Optimization.ZebraOptimization.zebraTrajectory`. -/
theorem zebraTrajectory_feasible (f : E → ℝ) (feasible : E → Prop) [DecidablePred feasible]
    (c : ZebraCoeffs ι) (attackSel : ℕ → ι → ZebraState ι E → E) {pop₀ : ι → E}
    (hpop₀ : ∀ i, feasible (pop₀ i)) (t : ℕ) :
    feasible (zebraTrajectory f feasible c attackSel pop₀ t).pioneer ∧
      ∀ i, feasible ((zebraTrajectory f feasible c attackSel pop₀ t).pop i) := by
  induction t with
  | zero =>
    simp only [zebraTrajectory_zero, zebraInit_pioneer, zebraInit_pop]
    exact ⟨hpop₀ (bestZebraIdx f pop₀), hpop₀⟩
  | succ t ih =>
    simp only [zebraTrajectory_succ]
    exact ⟨zebraStep_pioneer_feasible c attackSel t ih.1,
      fun i ↦ zebraStep_pop_feasible c attackSel t (ih.2 i)⟩

/-- Dominance of the pioneer objective over every feasible population member along
`PaperLib.Optimization.ZebraOptimization.zebraTrajectory`. -/
theorem f_zebraTrajectory_pop_le_pioneer (f : E → ℝ) (feasible : E → Prop)
    [DecidablePred feasible] (c : ZebraCoeffs ι) (attackSel : ℕ → ι → ZebraState ι E → E)
    {pop₀ : ι → E} (hpop₀ : ∀ i, feasible (pop₀ i)) (t : ℕ) (i : ι) :
    f ((zebraTrajectory f feasible c attackSel pop₀ t).pop i) ≤
      f (zebraTrajectory f feasible c attackSel pop₀ t).pioneer := by
  cases t with
  | zero =>
    simp only [zebraTrajectory_zero, zebraInit_pop, zebraInit_pioneer]
    exact le_f_bestZebraIdx f pop₀ i
  | succ t =>
    have hfeas := zebraTrajectory_feasible f feasible c attackSel hpop₀ (t + 1)
    rw [zebraTrajectory_succ, zebraStep_pioneer]
    exact (le_f_bestZebraIdx f _ i).trans
      (le_f_greedyMaximize_of_feasible (hfeas.2 (bestZebraIdx f _)))

/-- Consensus equilibrium law: when `c.omega = 1`, `0 < c.maxIter`, `t = c.maxIter`,
all population positions coincide with `s.pioneer`, and `attackSel t i s = s.pioneer`,
`PaperLib.Optimization.ZebraOptimization.zebraStep` fixes `s`. -/
theorem zebraStep_eq_self_of_consensus (f : E → ℝ) (feasible : E → Prop)
    [DecidablePred feasible] (c : ZebraCoeffs ι) (attackSel : ℕ → ι → ZebraState ι E → E)
    (t : ℕ) (s : ZebraState ι E) (hω : c.omega = 1) (hT : 0 < c.maxIter) (ht : t = c.maxIter)
    (hpop : ∀ i, s.pop i = s.pioneer) (hatt : ∀ i, attackSel t i s = s.pioneer) :
    zebraStep f feasible c attackSel t s = s := by
  have hxNew : ∀ i, greedyMaximize f feasible (s.pop i)
      (foragingUpdate (c.forageRand t i) c.omega (s.pop i) s.pioneer) = s.pioneer := fun i ↦ by
    rw [hpop i, hω, foragingUpdate_self_one, greedyMaximize_self]
  have hpop' : (zebraStep f feasible c attackSel t s).pop = fun _ ↦ s.pioneer := by
    funext i
    rw [zebraStep_pop, hxNew i]
    dsimp only
    by_cases hη : c.defenseRand t i ≤ 1 / 2
    · subst ht
      rw [defenseUpdate_eq_self_of_iter_eq _ _ _ hT hη, greedyMaximize_self]
    · rw [defenseUpdate_of_half_lt _ _ _ _ _ _ (lt_of_not_ge hη), hatt i, hω, one_smul, sub_self,
        smul_zero, add_zero, greedyMaximize_self]
  ext i
  · rw [hpop', hpop i]
  · rw [zebraStep_pioneer, hpop', greedyMaximize_self]

private theorem exists_succ_sub_le_of_tendsto {g : ℕ → ℝ} {L : ℝ}
    (hg : Filter.Tendsto g Filter.atTop (nhds L)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T, g (t + 1) - g t ≤ ε := by
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hg (ε / 2) (half_pos hε)
  refine ⟨T, fun t ht ↦ ?_⟩
  have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hT (t + 1) (by omega))
  have h2 := abs_lt.mp (by simpa [Real.dist_eq] using hT t ht)
  linarith

/-- Monotone `ciSup` convergence of the pioneer objective along
`PaperLib.Optimization.ZebraOptimization.zebraTrajectory` when `f` is bounded above on feasible
points. -/
theorem tendsto_f_zebraTrajectory_pioneer (f : E → ℝ) (feasible : E → Prop)
    [DecidablePred feasible] (c : ZebraCoeffs ι) (attackSel : ℕ → ι → ZebraState ι E → E)
    {pop₀ : ι → E} (hpop₀ : ∀ i, feasible (pop₀ i))
    (hbdd : BddAbove {v | ∃ x, feasible x ∧ f x = v}) :
    Filter.Tendsto (fun t ↦ f (zebraTrajectory f feasible c attackSel pop₀ t).pioneer)
      Filter.atTop (nhds (⨆ t, f (zebraTrajectory f feasible c attackSel pop₀ t).pioneer)) := by
  refine tendsto_atTop_ciSup (f_zebraTrajectory_pioneer_monotone f feasible c attackSel pop₀) ?_
  refine hbdd.mono ?_
  rintro v ⟨t, rfl⟩
  exact ⟨(zebraTrajectory f feasible c attackSel pop₀ t).pioneer,
    (zebraTrajectory_feasible f feasible c attackSel hpop₀ t).1, rfl⟩

/-- Vanishing consecutive pioneer objective increments along
`PaperLib.Optimization.ZebraOptimization.zebraTrajectory` when `f` is bounded above on feasible
points. -/
theorem exists_zebraTrajectory_diff_le (f : E → ℝ) (feasible : E → Prop)
    [DecidablePred feasible] (c : ZebraCoeffs ι) (attackSel : ℕ → ι → ZebraState ι E → E)
    {pop₀ : ι → E} (hpop₀ : ∀ i, feasible (pop₀ i))
    (hbdd : BddAbove {v | ∃ x, feasible x ∧ f x = v}) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T,
      f (zebraTrajectory f feasible c attackSel pop₀ (t + 1)).pioneer -
        f (zebraTrajectory f feasible c attackSel pop₀ t).pioneer ≤ ε :=
  exists_succ_sub_le_of_tendsto
    (tendsto_f_zebraTrajectory_pioneer f feasible c attackSel hpop₀ hbdd) hε

end ZebraRecursion

end TrajectoryConvergence

/-! ### Alternating two-block coordinate ascent and concrete witnesses -/

section AlternatingBlockCoordinateAscent

/-- Alternating (Gauss–Seidel) two-block coordinate trajectory on `X × Y`: at each step, updates
`x' := stepA x y` and then `y' := stepB x' y`. -/
@[expose] def bcdTrajectory {X Y : Type*} (stepA : X → Y → X) (stepB : X → Y → Y)
    (x₀ : X) (y₀ : Y) : ℕ → X × Y
  | 0 => (x₀, y₀)
  | t + 1 =>
    let p := bcdTrajectory stepA stepB x₀ y₀ t
    let x' := stepA p.1 p.2
    (x', stepB x' p.2)

/-- Step 0 pair of `PaperLib.Optimization.ZebraOptimization.bcdTrajectory`. -/
@[simp, grind =]
theorem bcdTrajectory_zero {X Y : Type*} (stepA : X → Y → X) (stepB : X → Y → Y)
    (x₀ : X) (y₀ : Y) :
    bcdTrajectory stepA stepB x₀ y₀ 0 = (x₀, y₀) := rfl

/-- Step `t + 1` transition of `PaperLib.Optimization.ZebraOptimization.bcdTrajectory`. -/
@[simp, grind =]
theorem bcdTrajectory_succ {X Y : Type*} (stepA : X → Y → X) (stepB : X → Y → Y)
    (x₀ : X) (y₀ : Y) (t : ℕ) :
    bcdTrajectory stepA stepB x₀ y₀ (t + 1) =
      let p := bcdTrajectory stepA stepB x₀ y₀ t
      let x' := stepA p.1 p.2
      (x', stepB x' p.2) := rfl

/-- Monotone objective ascent along `PaperLib.Optimization.ZebraOptimization.bcdTrajectory` when
each coordinate update improves `F`. -/
theorem f_bcdTrajectory_monotone {X Y : Type*} (F : X × Y → ℝ)
    (stepA : X → Y → X) (stepB : X → Y → Y)
    (hA : ∀ x y, F (x, y) ≤ F (stepA x y, y))
    (hB : ∀ x y, F (x, y) ≤ F (x, stepB x y))
    (x₀ : X) (y₀ : Y) :
    Monotone fun t ↦ F (bcdTrajectory stepA stepB x₀ y₀ t) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [bcdTrajectory_succ]
  exact (hA _ _).trans (hB _ _)

/-- Persistent feasibility along `PaperLib.Optimization.ZebraOptimization.bcdTrajectory` when both
block updates preserve `feasible`. -/
theorem bcdTrajectory_feasible {X Y : Type*} (feasible : X × Y → Prop)
    (stepA : X → Y → X) (stepB : X → Y → Y)
    (hA : ∀ x y, feasible (x, y) → feasible (stepA x y, y))
    (hB : ∀ x y, feasible (x, y) → feasible (x, stepB x y))
    {x₀ : X} {y₀ : Y} (h₀ : feasible (x₀, y₀)) (t : ℕ) :
    feasible (bcdTrajectory stepA stepB x₀ y₀ t) := by
  induction t with
  | zero => exact h₀
  | succ t ih =>
    rw [bcdTrajectory_succ]
    exact hB _ _ (hA _ _ ih)

/-- Monotone objective ascent along `PaperLib.Optimization.ZebraOptimization.bcdTrajectory` when
block updates preserve `feasible` and improve `F` on feasible pairs. -/
theorem f_bcdTrajectory_monotone_of_feasible {X Y : Type*} (F : X × Y → ℝ)
    (feasible : X × Y → Prop) (stepA : X → Y → X) (stepB : X → Y → Y)
    (hA_feas : ∀ x y, feasible (x, y) → feasible (stepA x y, y))
    (hB_feas : ∀ x y, feasible (x, y) → feasible (x, stepB x y))
    (hA : ∀ x y, feasible (x, y) → F (x, y) ≤ F (stepA x y, y))
    (hB : ∀ x y, feasible (x, y) → F (x, y) ≤ F (x, stepB x y))
    {x₀ : X} {y₀ : Y} (h₀ : feasible (x₀, y₀)) :
    Monotone fun t ↦ F (bcdTrajectory stepA stepB x₀ y₀ t) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  have hfeas := bcdTrajectory_feasible feasible stepA stepB hA_feas hB_feas h₀ t
  rw [bcdTrajectory_succ]
  exact (hA _ _ hfeas).trans (hB _ _ (hA_feas _ _ hfeas))

/-- Monotone `ciSup` convergence of `PaperLib.Optimization.ZebraOptimization.bcdTrajectory` when
`F` is bounded above on feasible pairs. -/
theorem tendsto_f_bcdTrajectory {X Y : Type*} (F : X × Y → ℝ)
    (feasible : X × Y → Prop) (stepA : X → Y → X) (stepB : X → Y → Y)
    (hA_feas : ∀ x y, feasible (x, y) → feasible (stepA x y, y))
    (hB_feas : ∀ x y, feasible (x, y) → feasible (x, stepB x y))
    (hA : ∀ x y, feasible (x, y) → F (x, y) ≤ F (stepA x y, y))
    (hB : ∀ x y, feasible (x, y) → F (x, y) ≤ F (x, stepB x y))
    (hbdd : BddAbove {v | ∃ p : X × Y, feasible p ∧ F p = v})
    {x₀ : X} {y₀ : Y} (h₀ : feasible (x₀, y₀)) :
    Filter.Tendsto (fun t ↦ F (bcdTrajectory stepA stepB x₀ y₀ t))
      Filter.atTop (nhds (⨆ t, F (bcdTrajectory stepA stepB x₀ y₀ t))) := by
  refine tendsto_atTop_ciSup
    (f_bcdTrajectory_monotone_of_feasible F feasible stepA stepB hA_feas hB_feas hA hB h₀) ?_
  refine hbdd.mono ?_
  rintro v ⟨t, rfl⟩
  exact ⟨bcdTrajectory stepA stepB x₀ y₀ t,
    bcdTrajectory_feasible feasible stepA stepB hA_feas hB_feas h₀ t, rfl⟩

/-- Vanishing consecutive increments along `PaperLib.Optimization.ZebraOptimization.bcdTrajectory`
when `F` is bounded above on feasible pairs. -/
theorem exists_bcdTrajectory_diff_le {X Y : Type*} (F : X × Y → ℝ)
    (feasible : X × Y → Prop) (stepA : X → Y → X) (stepB : X → Y → Y)
    (hA_feas : ∀ x y, feasible (x, y) → feasible (stepA x y, y))
    (hB_feas : ∀ x y, feasible (x, y) → feasible (x, stepB x y))
    (hA : ∀ x y, feasible (x, y) → F (x, y) ≤ F (stepA x y, y))
    (hB : ∀ x y, feasible (x, y) → F (x, y) ≤ F (x, stepB x y))
    (hbdd : BddAbove {v | ∃ p : X × Y, feasible p ∧ F p = v})
    {x₀ : X} {y₀ : Y} (h₀ : feasible (x₀, y₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T,
      F (bcdTrajectory stepA stepB x₀ y₀ (t + 1)) -
        F (bcdTrajectory stepA stepB x₀ y₀ t) ≤ ε :=
  exists_succ_sub_le_of_tendsto
    (tendsto_f_bcdTrajectory F feasible stepA stepB hA_feas hB_feas hA hB hbdd h₀) hε

end AlternatingBlockCoordinateAscent

section ConcreteWitnesses

/-- Unconstrained foraging escape witness on `ℝ`: with `x = 1`, `xBest = 0`, `η = 1`, `ω = 2`,
`foragingUpdate 1 2 1 0 = -1 ∉ Set.Icc 0 1`, demonstrating why feasible greedy selection is
needed to preserve unit-interval feasibility. -/
theorem foragingUpdate_unitInterval_escape :
    foragingUpdate (1 : ℝ) 2 (1 : ℝ) 0 = -1 ∧
      foragingUpdate (1 : ℝ) 2 (1 : ℝ) 0 ∉ Set.Icc (0 : ℝ) 1 := by
  have hval : foragingUpdate (1 : ℝ) 2 (1 : ℝ) 0 = -1 := by
    rw [foragingUpdate_def]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  intro hmem
  linarith [hmem.1]

/-- Concrete admissible ZOA parameter schedule on `Fin 2`. -/
@[expose] noncomputable def sampleZebraCoeffs : ZebraCoeffs (Fin 2) where
  omega := 3 / 2
  defenseScale := 1 / 100
  maxIter := 10
  forageRand _ i := if i = 0 then 3 / 4 else 1 / 2
  defenseRand _ i := if i = 0 then 1 / 4 else 3 / 4

theorem isAdmissibleSchedule_sampleZebraCoeffs : IsAdmissibleSchedule sampleZebraCoeffs := by
  refine ⟨⟨by norm_num [sampleZebraCoeffs], by norm_num [sampleZebraCoeffs]⟩,
    ⟨by norm_num [sampleZebraCoeffs], by norm_num [sampleZebraCoeffs]⟩,
    by norm_num [sampleZebraCoeffs], fun _ i ↦ ?_, fun _ i ↦ ?_⟩
  · fin_cases i <;> norm_num [sampleZebraCoeffs]
  · fin_cases i <;> norm_num [sampleZebraCoeffs]

/-- Negative admissibility witness: `omega = 3` violates `omega ≤ 2`. -/
theorem not_isAdmissibleSchedule_omega_three :
    ¬ IsAdmissibleSchedule { sampleZebraCoeffs with omega := 3 } := by
  intro h
  have hle := h.omega_le_two
  norm_num at hle

/-- Negative admissibility witness: `maxIter = 0` violates `0 < maxIter`. -/
theorem not_isAdmissibleSchedule_maxIter_zero :
    ¬ IsAdmissibleSchedule { sampleZebraCoeffs with maxIter := 0 } := by
  intro h
  have hpos := h.maxIter_pos
  dsimp [sampleZebraCoeffs] at hpos
  omega

/-- Continuous coupled quadratic objective `(x, y) ↦ 3 * x * y - x ^ 2 - y ^ 2` on `ℝ × ℝ`
exhibiting a strict coordinate-wise local maximum at `(0, 0)` strictly below `(1, 1)`. -/
@[expose] def coupledBlockObj (p : ℝ × ℝ) : ℝ := 3 * p.1 * p.2 - p.1 ^ 2 - p.2 ^ 2

/-- Definitional formula for `PaperLib.Optimization.ZebraOptimization.coupledBlockObj`. -/
theorem coupledBlockObj_def (p : ℝ × ℝ) :
    coupledBlockObj p = 3 * p.1 * p.2 - p.1 ^ 2 - p.2 ^ 2 := rfl

/-- Local-vs-global gap witness for alternating block coordinate ascent: `coupledBlockObj` is
continuous on `ℝ × ℝ`, `(0, 0)` and `(1, 1)` lie in `Set.Icc 0 1 ×ˢ Set.Icc 0 1`, `(0, 0)` is
a strict coordinate-wise maximizer along both blocks, and
`coupledBlockObj (0, 0) < coupledBlockObj (1, 1)`. -/
theorem coupledBlockLocalMax_lt_globalMax :
    Continuous coupledBlockObj ∧
      ((0 : ℝ × ℝ) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
        ((1 : ℝ), (1 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, x ≠ 0 →
        coupledBlockObj (x, 0) < coupledBlockObj (0, 0)) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1, y ≠ 0 →
        coupledBlockObj (0, y) < coupledBlockObj (0, 0)) ∧
      coupledBlockObj (0, 0) < coupledBlockObj (1, 1) := by
  refine ⟨?_, ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩,
      ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩⟩, ?_, ?_, ?_⟩
  · rw [show coupledBlockObj = fun p : ℝ × ℝ ↦ 3 * p.1 * p.2 - p.1 ^ 2 - p.2 ^ 2 from rfl]
    fun_prop
  · intro x hx hx0
    have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    simp only [coupledBlockObj_def]
    nlinarith
  · intro y hy hy0
    have hypos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
    simp only [coupledBlockObj_def]
    nlinarith
  · simp only [coupledBlockObj_def]
    norm_num

end ConcreteWitnesses

end PaperLib.Optimization.ZebraOptimization

end
