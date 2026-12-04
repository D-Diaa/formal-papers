module

public import PaperLib.Optimization.Control.Willems.FundamentalLemma

import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Two-Dimensional Witnesses and Sharpness Counterexamples for Willems' Fundamental Lemma

Explicit `2`-dimensional witnesses confirming non-vacuity of Willems' fundamental lemma,
Markovsky--Rapisarda state uniqueness, and quantitative `ℓ₁` / `ℓ∞` state-estimation bounds,
together with explicit counterexamples demonstrating sharpness of the excitation order `L + n`,
Kalman controllability, prefix depth `T_ini ≥ n`, and Kalman observability.

## Main declarations

- `Matrix.willemsShiftA`, `Matrix.willemsShiftB`, `Matrix.willemsShiftC`,
  `Matrix.willemsDoubleIntA`, `Matrix.willemsUnobsA`, `Matrix.willemsUnobsC`.
- `Matrix.shiftPulse`, `Matrix.shiftState`, `Matrix.shiftOut`,
  `Matrix.threePeriodic`, `Matrix.threePeriodicState`, `Matrix.threePeriodicOut`,
  `Matrix.unobsUnctrlState`, `Matrix.unobsUnctrlOut`,
  `Matrix.unobsState`, `Matrix.unobsOut`.
- `Matrix.willemsShiftWitness`, `Matrix.willemsDoubleIntegratorWitness`,
  `Matrix.willemsExcitationSharpCounterexample`, `Matrix.willemsUncontrollableCounterexample`,
  `Matrix.willemsPrefixDepthCounterexample`, `Matrix.willemsUnobservableCounterexample`.

## Source notes

None.
-/

@[expose] public section

namespace Matrix

section Witnesses

/-- Shift-integrator state matrix `[[0, 1], [0, 0]]`. -/
def willemsShiftA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

@[simp, grind =]
lemma willemsShiftA_apply (i j : Fin 2) :
    willemsShiftA i j = if i = 0 ∧ j = 1 then 1 else 0 := rfl

/-- Single-channel shift input matrix `[[0], [1]]`. -/
def willemsShiftB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

@[simp, grind =]
lemma willemsShiftB_apply (i : Fin 2) (j : Fin 1) :
    willemsShiftB i j = if i = 1 then 1 else 0 := rfl

/-- First-coordinate output matrix `[[1, 0]]`. -/
def willemsShiftC : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

@[simp, grind =]
lemma willemsShiftC_apply (i : Fin 1) (j : Fin 2) :
    willemsShiftC i j = if j = 0 then 1 else 0 := rfl

/-- Coupled double-integrator state matrix `[[1, 2], [0, 1]]`. -/
def willemsDoubleIntA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 2 else 0

@[simp, grind =]
lemma willemsDoubleIntA_apply (i j : Fin 2) :
    willemsDoubleIntA i j = if i = j then 1 else if i = 0 ∧ j = 1 then 2 else 0 := rfl

/-- Unobservable test state matrix `[[1, 1], [0, 0]]`. -/
def willemsUnobsA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

@[simp, grind =]
lemma willemsUnobsA_apply (i j : Fin 2) :
    willemsUnobsA i j = if i = 0 then 1 else 0 := rfl

/-- Second-coordinate output matrix `[[0, 1]]`. -/
def willemsUnobsC : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 1 then 1 else 0

@[simp, grind =]
lemma willemsUnobsC_apply (i : Fin 1) (j : Fin 2) :
    willemsUnobsC i j = if j = 1 then 1 else 0 := rfl

/-- Unit-impulse signal supported at time `k0`. -/
def shiftPulse (k0 : ℕ) : ℕ → Fin 1 → ℝ :=
  fun k _ ↦ if k = k0 then 1 else 0

@[simp, grind =]
lemma shiftPulse_apply (k0 k : ℕ) (r : Fin 1) :
    shiftPulse k0 k r = if k = k0 then 1 else 0 := rfl

/-- State trajectory of `(willemsShiftA, willemsShiftB)` from `0` under `shiftPulse k0`. -/
def shiftState (k0 : ℕ) : ℕ → Fin 2 → ℝ
  | 0 => 0
  | k + 1 => willemsShiftA *ᵥ shiftState k0 k + willemsShiftB *ᵥ shiftPulse k0 k

@[simp, grind =]
lemma shiftState_zero (k0 : ℕ) : shiftState k0 0 = 0 := rfl

@[simp, grind =]
lemma shiftState_succ (k0 k : ℕ) :
    shiftState k0 (k + 1) = willemsShiftA *ᵥ shiftState k0 k + willemsShiftB *ᵥ shiftPulse k0 k :=
  rfl

/-- Output trajectory of `(willemsShiftA, willemsShiftB, willemsShiftC, 0)` under
`shiftPulse k0`. -/
def shiftOut (k0 : ℕ) : ℕ → Fin 1 → ℝ :=
  seqLtiOutput willemsShiftC 0 (shiftState k0) (shiftPulse k0)

@[simp, grind =]
lemma shiftOut_apply (k0 k : ℕ) :
    shiftOut k0 k = seqLtiOutput willemsShiftC 0 (shiftState k0) (shiftPulse k0) k := rfl

/-- `3`-periodic binary scalar input `1_{3 ∣ k}`. -/
def threePeriodic : ℕ → Fin 1 → ℝ :=
  fun k _ ↦ if k % 3 = 0 then 1 else 0

@[simp, grind =]
lemma threePeriodic_apply (k : ℕ) (r : Fin 1) :
    threePeriodic k r = if k % 3 = 0 then 1 else 0 := rfl

/-- State trajectory of `(willemsShiftA, willemsShiftB)` from `0` under `threePeriodic`. -/
def threePeriodicState : ℕ → Fin 2 → ℝ
  | 0 => 0
  | k + 1 => willemsShiftA *ᵥ threePeriodicState k + willemsShiftB *ᵥ threePeriodic k

@[simp, grind =]
lemma threePeriodicState_zero : threePeriodicState 0 = 0 := rfl

@[simp, grind =]
lemma threePeriodicState_succ (k : ℕ) :
    threePeriodicState (k + 1) =
      willemsShiftA *ᵥ threePeriodicState k + willemsShiftB *ᵥ threePeriodic k := rfl

/-- Output trajectory of `(willemsShiftA, willemsShiftB, willemsShiftC, 0)` under
`threePeriodic`. -/
def threePeriodicOut : ℕ → Fin 1 → ℝ :=
  seqLtiOutput willemsShiftC 0 threePeriodicState threePeriodic

@[simp, grind =]
lemma threePeriodicOut_apply (k : ℕ) :
    threePeriodicOut k = seqLtiOutput willemsShiftC 0 threePeriodicState threePeriodic k := rfl

/-- State trajectory of `(1, willemsShiftB)` from `0` under `shiftPulse 3`. -/
def unobsUnctrlState : ℕ → Fin 2 → ℝ
  | 0 => 0
  | k + 1 => (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ unobsUnctrlState k +
      willemsShiftB *ᵥ shiftPulse 3 k

@[simp, grind =]
lemma unobsUnctrlState_zero : unobsUnctrlState 0 = 0 := rfl

@[simp, grind =]
lemma unobsUnctrlState_succ (k : ℕ) :
    unobsUnctrlState (k + 1) = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ unobsUnctrlState k +
      willemsShiftB *ᵥ shiftPulse 3 k := rfl

/-- Full-state output trajectory of `(1, willemsShiftB, 1, 0)` under `shiftPulse 3`. -/
def unobsUnctrlOut : ℕ → Fin 2 → ℝ :=
  seqLtiOutput 1 0 unobsUnctrlState (shiftPulse 3)

@[simp, grind =]
lemma unobsUnctrlOut_apply (k : ℕ) :
    unobsUnctrlOut k = seqLtiOutput 1 0 unobsUnctrlState (shiftPulse 3) k := rfl

/-- State trajectory of `(willemsUnobsA, willemsShiftB)` from `0` under `shiftPulse 3`. -/
def unobsState : ℕ → Fin 2 → ℝ
  | 0 => 0
  | k + 1 => willemsUnobsA *ᵥ unobsState k + willemsShiftB *ᵥ shiftPulse 3 k

@[simp, grind =]
lemma unobsState_zero : unobsState 0 = 0 := rfl

@[simp, grind =]
lemma unobsState_succ (k : ℕ) :
    unobsState (k + 1) = willemsUnobsA *ᵥ unobsState k + willemsShiftB *ᵥ shiftPulse 3 k := rfl

/-- Output trajectory of `(willemsUnobsA, willemsShiftB, willemsUnobsC, 0)` under `shiftPulse 3`. -/
def unobsOut : ℕ → Fin 1 → ℝ :=
  seqLtiOutput willemsUnobsC 0 unobsState (shiftPulse 3)

@[simp, grind =]
lemma unobsOut_apply (k : ℕ) :
    unobsOut k = seqLtiOutput willemsUnobsC 0 unobsState (shiftPulse 3) k := rfl

private lemma willemsShift_controllable : IsControllable willemsShiftA willemsShiftB := by
  rw [isControllable_iff_reachableSubmoduleUpTo_card, Submodule.eq_top_iff']
  intro v
  have h0 := pow_mul_mulVec_mem_reachableSubmoduleUpTo (A := willemsShiftA) (B := willemsShiftB)
    (by decide : 1 < 2) ![1]
  have h1 := pow_mul_mulVec_mem_reachableSubmoduleUpTo (A := willemsShiftA) (B := willemsShiftB)
    (by decide : 0 < 2) ![1]
  have hv : v = v 0 • ((willemsShiftA ^ 1 * willemsShiftB) *ᵥ ![1]) +
      v 1 • ((willemsShiftA ^ 0 * willemsShiftB) *ᵥ ![1]) := by
    ext i; fin_cases i <;>
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hv]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)

private lemma willemsShift_observable : IsObservable willemsShiftA willemsShiftC := by
  rw [isObservable_iff_unobservableSubmoduleUpTo_card, Submodule.eq_bot_iff]
  intro v hv
  rw [mem_unobservableSubmoduleUpTo_iff] at hv
  have h0 := congrFun (hv 0 (by decide)) 0
  have h1 := congrFun (hv 1 (by decide)) 0
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  ext i; fin_cases i <;> assumption

private lemma willemsDoubleInt_controllable :
    IsControllable willemsDoubleIntA willemsShiftB := by
  rw [isControllable_iff_reachableSubmoduleUpTo_card, Submodule.eq_top_iff']
  intro v
  have h0 := pow_mul_mulVec_mem_reachableSubmoduleUpTo (A := willemsDoubleIntA) (B := willemsShiftB)
    (by decide : 1 < 2) ![1]
  have h1 := pow_mul_mulVec_mem_reachableSubmoduleUpTo (A := willemsDoubleIntA) (B := willemsShiftB)
    (by decide : 0 < 2) ![1]
  have hv : v = (v 0 / 2) • ((willemsDoubleIntA ^ 1 * willemsShiftB) *ᵥ ![1]) +
      (v 1 - v 0 / 2) • ((willemsDoubleIntA ^ 0 * willemsShiftB) *ᵥ ![1]) := by
    ext i; fin_cases i <;>
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hv]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)

private lemma willemsDoubleInt_observable :
    IsObservable willemsDoubleIntA willemsShiftC := by
  rw [isObservable_iff_unobservableSubmoduleUpTo_card, Submodule.eq_bot_iff]
  intro v hv
  rw [mem_unobservableSubmoduleUpTo_iff] at hv
  have h0 : v 0 = 0 := by
    have h := congrFun (hv 0 (by decide)) 0
    simp only [pow_zero, Matrix.mul_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      willemsShiftC_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, Pi.zero_apply] at h
    norm_num at h
    exact h
  have h1 : v 0 + 2 * v 1 = 0 := by
    have h := congrFun (hv 1 (by decide)) 0
    simp only [pow_one, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      willemsShiftC_apply, willemsDoubleIntA_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one,
      Pi.zero_apply] at h
    norm_num at h
    linarith
  have hv1 : v 1 = 0 := by linarith
  ext i; fin_cases i <;> assumption

private lemma shiftState_pulse_eq (k0 k : ℕ) :
    shiftState k0 k = if k = k0 + 1 then ![0, 1] else if k = k0 + 2 then ![1, 0] else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [shiftState_succ, ih]
    ext i
    rcases i with ⟨i, hi⟩
    interval_cases i <;>
    · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
        willemsShiftA_apply, willemsShiftB_apply, shiftPulse_apply, Fin.ext_iff, Fin.val_zero,
        Fin.val_one]
      norm_num
      split_ifs <;> first | (norm_num; done) | omega

private lemma shiftOut_pulse_eq (k0 k : ℕ) :
    shiftOut k0 k = fun _ ↦ if k = k0 + 2 then 1 else 0 := by
  ext a; fin_cases a
  simp only [shiftOut_apply, seqLtiOutput_apply, Matrix.zero_mulVec, add_zero, shiftState_pulse_eq]
  by_cases hk1 : k = k0 + 1 <;> by_cases hk2 : k = k0 + 2 <;>
  simp [hk1, hk2, Matrix.mulVec, dotProduct]

private lemma rank_three_of_left_null_and_submatrix {ι : Type*} [Fintype ι] {M : ℕ}
    (H : Matrix ι (Fin M) ℝ) (hcard : Fintype.card ι = 4)
    (v : ι → ℝ) (hv0 : v ≠ 0) (hvH : v ᵥ* H = 0)
    (f : Fin 3 → ι) (hsurj : Function.Surjective (H.submatrix f id).mulVec) :
    H.rank = 3 := by
  have hle : H.rank ≤ 3 := by
    have hne : H.rank ≠ 4 := fun h4 ↦
      hv0 ((Matrix.rank_eq_card_iff_vecMul_injective H).mp (h4.trans hcard.symm)
        (by simpa using hvH))
    have hle4 := H.rank_le_card_height
    omega
  have hr3 : (H.submatrix f id).rank = 3 := by
    simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj
  have hge : 3 ≤ H.rank := hr3 ▸ Matrix.rank_submatrix_le _ _ _
  exact le_antisymm hle hge

/-- **Shift-integrator positive witness** (`\label{prop:ctrl-willems-witnesses}`(1)). -/
theorem willemsShiftWitness :
    IsControllable willemsShiftA willemsShiftB ∧
    IsObservable willemsShiftA willemsShiftC ∧
    IsColPersistentlyExciting (shiftPulse 3) 4 4 ∧
    (Matrix.fromRows ((colBlockHankel (shiftState 3) 1 6).submatrix (Prod.mk 0) id)
      (colBlockHankel (shiftPulse 3) 2 6)).rank = 4 ∧
    (Matrix.fromRows (colBlockHankel (shiftPulse 3) 2 6)
      (colBlockHankel (shiftOut 3) 2 6)).rank = 4 ∧
    seqLtiBehavior willemsShiftA willemsShiftB willemsShiftC 0 2 = ⊤ ∧
    IsColPersistentlyExciting (shiftPulse 4) 5 5 ∧
    (Matrix.fromRows (colBlockHankel (shiftPulse 4) 3 7)
      (colBlockHankel (shiftOut 4) 3 7)).rank = 5 ∧
    (∀ (uIni : Fin 2 × Fin 1 → ℝ) (yIni : Fin 2 × Fin 1 → ℝ) (uF : Fin 1 × Fin 1 → ℝ),
      (uIni, yIni) ∈ seqLtiBehavior willemsShiftA willemsShiftB willemsShiftC 0 2 →
      ∃ g : Fin 7 → ℝ, ∀ c₀ c₁ : ℝ,
        let g' : Fin 7 → ℝ := g + c₀ • Pi.single 0 1 + c₁ • Pi.single 1 1
        (∀ i : Fin 2, (colBlockHankel (shiftPulse 4) 3 7 *ᵥ g') (Fin.castAdd 1 i, 0) =
          uIni (i, 0)) ∧
        (∀ i : Fin 2, (colBlockHankel (shiftOut 4) 3 7 *ᵥ g') (Fin.castAdd 1 i, 0) =
          yIni (i, 0)) ∧
        (colBlockHankel (shiftPulse 4) 3 7 *ᵥ g') (Fin.natAdd 2 (0 : Fin 1), 0) = uF (0, 0) ∧
        (colBlockHankel (shiftOut 4) 3 7 *ᵥ g') (Fin.natAdd 2 (0 : Fin 1), 0) = uIni (0, 0)) := by
  have hctrl := willemsShift_controllable
  have hobs := willemsShift_observable
  have hpe4 : IsColPersistentlyExciting (shiftPulse 3) 4 4 := by
    rw [isColPersistentlyExciting_iff_mulVec_surjective]
    intro w; refine ⟨fun j ↦ w (⟨3 - j.1, by omega⟩, 0), ?_⟩
    ext ⟨i, r⟩; fin_cases r
    have hi4 : i.1 < 4 := i.isLt
    rw [colBlockHankel_mulVec_apply, Finset.sum_eq_single ⟨3 - i.1, by omega⟩]
    · have hi_eq : (⟨3 - (3 - i.1), by omega⟩ : Fin 4) = i :=
        Fin.ext (show 3 - (3 - i.1) = i.1 by omega)
      simp [show i.1 + (3 - i.1) = 3 by omega, hi_eq]
    · intro j _ hj
      have hj4 : j.1 < 4 := j.isLt
      have hne' : j.1 ≠ 3 - i.1 := fun h ↦ hj (Fin.ext h)
      have hne : i.1 + j.1 ≠ 3 := by omega
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have htraj7 : IsLtiTrajectory willemsShiftA willemsShiftB willemsShiftC 0
      (shiftState 3) (shiftPulse 3) (shiftOut 3) 7 := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hr_xu := rank_fromRows_blockHankel_state_input_eq hctrl (by omega : 1 ≤ 2)
    (by simp : 2 + Fintype.card (Fin 2) ≤ 7) htraj7.1 (by simpa using hpe4)
  have hr_uy := rank_fromRows_blockHankel_io_eq hctrl hobs (by omega : 1 ≤ 2)
    (by decide : Fintype.card (Fin 2) ≤ 2) (by simp : 2 + Fintype.card (Fin 2) ≤ 7)
    htraj7 (by simpa using hpe4)
  have hbeh_top : seqLtiBehavior willemsShiftA willemsShiftB willemsShiftC 0 2 = ⊤ := by
    rw [Submodule.eq_top_iff']; rintro ⟨uBar, yBar⟩
    rw [mem_seqLtiBehavior_iff_eq_extendedObservability_add_ltiToeplitz]
    refine ⟨fun i ↦ yBar (⟨i.1, i.isLt⟩, 0), ?_⟩
    ext ⟨i, r⟩; fin_cases r; fin_cases i <;>
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hpe5 : IsColPersistentlyExciting (shiftPulse 4) 5 5 := by
    rw [isColPersistentlyExciting_iff_mulVec_surjective]
    intro w; refine ⟨fun j ↦ w (⟨4 - j.1, by omega⟩, 0), ?_⟩
    ext ⟨i, r⟩; fin_cases r
    have hi5 : i.1 < 5 := i.isLt
    rw [colBlockHankel_mulVec_apply, Finset.sum_eq_single ⟨4 - i.1, by omega⟩]
    · have hi_eq : (⟨4 - (4 - i.1), by omega⟩ : Fin 5) = i :=
        Fin.ext (show 4 - (4 - i.1) = i.1 by omega)
      simp [show i.1 + (4 - i.1) = 4 by omega, hi_eq]
    · intro j _ hj
      have hj5 : j.1 < 5 := j.isLt
      have hne' : j.1 ≠ 4 - i.1 := fun h ↦ hj (Fin.ext h)
      have hne : i.1 + j.1 ≠ 4 := by omega
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have htraj9 : IsLtiTrajectory willemsShiftA willemsShiftB willemsShiftC 0
      (shiftState 4) (shiftPulse 4) (shiftOut 4) 9 := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hr_uy9 := rank_fromRows_blockHankel_io_eq hctrl hobs (by omega : 1 ≤ 3)
    (by decide : Fintype.card (Fin 2) ≤ 3) (by simp : 3 + Fintype.card (Fin 2) ≤ 9)
    htraj9 (by simpa using hpe5)
  refine ⟨hctrl, hobs, hpe4, by simpa using hr_xu, by simpa using hr_uy, hbeh_top, hpe5,
    by simpa using hr_uy9, ?_⟩
  intro uIni yIni uF hini
  obtain ⟨g, hgu, hgy, hgf⟩ := exists_hankel_simulation_multiplier hctrl
    (by omega : 1 ≤ 1) (by simp : 2 + 1 + Fintype.card (Fin 2) ≤ 9) htraj9
    (by simpa using hpe5) hini uF
  refine ⟨g, fun c₀ c₁ ↦ ?_⟩
  let g' : Fin 7 → ℝ := g + c₀ • Pi.single 0 1 + c₁ • Pi.single 1 1
  have hu_g' : ∀ i : Fin 3,
      (colBlockHankel (shiftPulse 4) 3 7 *ᵥ g') (i, 0) =
        (colBlockHankel (shiftPulse 4) 3 7 *ᵥ g) (i, 0) := fun i ↦ by
    have hkill : (colBlockHankel (shiftPulse 4) 3 7 *ᵥ
        (c₀ • Pi.single 0 1 + c₁ • Pi.single 1 1)) (i, 0) = 0 := by
      rw [colBlockHankel_mulVec_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      fin_cases i <;> fin_cases j <;> simp
    have hg_eq : g' = g + (c₀ • Pi.single 0 1 + c₁ • Pi.single 1 1) := by
      simp [g', add_assoc]
    rw [hg_eq, mulVec_add, Pi.add_apply, hkill, add_zero]
  have hy_g' : ∀ i : Fin 3,
      (colBlockHankel (shiftOut 4) 3 7 *ᵥ g') (i, 0) =
        (colBlockHankel (shiftOut 4) 3 7 *ᵥ g) (i, 0) := fun i ↦ by
    have hkill : (colBlockHankel (shiftOut 4) 3 7 *ᵥ
        (c₀ • Pi.single 0 1 + c₁ • Pi.single 1 1)) (i, 0) = 0 := by
      rw [colBlockHankel_mulVec_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [shiftOut_pulse_eq]
      have hij : i.1 + j.1 < 6 ∨ 1 < j.1 := by omega
      rcases hij with hlt | hjgt
      · simp [show i.1 + j.1 ≠ 4 + 2 by omega]
      · simp [Fin.ext_iff, show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega]
    have hg_eq : g' = g + (c₀ • Pi.single 0 1 + c₁ • Pi.single 1 1) := by
      simp [g', add_assoc]
    rw [hg_eq, mulVec_add, Pi.add_apply, hkill, add_zero]
  have hrow_eq : (colBlockHankel (shiftOut 4) 3 7 *ᵥ g) (Fin.natAdd 2 (0 : Fin 1), 0) =
      (colBlockHankel (shiftPulse 4) 3 7 *ᵥ g) (Fin.castAdd 1 0, 0) := by
    simp only [colBlockHankel_mulVec_apply, Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero,
      zero_add, shiftOut_pulse_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [show 2 + j.1 = 6 ↔ j.1 = 4 by omega]
  refine ⟨fun i ↦ (hu_g' _).trans (hgu i 0), fun i ↦ (hy_g' _).trans (hgy i 0),
    (hu_g' _).trans (hgf 0 0), ?_⟩
  rw [hy_g', hrow_eq, hgu 0 0]

private lemma sum_fin_card_two {α : Type*} [AddCommMonoid α]
    (f : Fin (Fintype.card (Fin 2)) → α) :
    ∑ i : Fin (Fintype.card (Fin 2)), f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  have h01 : (⟨0, by decide⟩ : Fin (Fintype.card (Fin 2))) ≠ ⟨1, by decide⟩ := by decide
  have hu : (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  rw [hu, Finset.sum_pair h01]

/-- **Coupled double-integrator `ℓ₁ / ℓ∞` separation and state-recovery witness**
(`\label{prop:ctrl-willems-witnesses}`(2)). -/
theorem willemsDoubleIntegratorWitness :
    IsControllable willemsDoubleIntA willemsShiftB ∧
    IsObservable willemsDoubleIntA willemsShiftC ∧
    maxRowL1Norm (extendedObservabilityMatrix willemsDoubleIntA willemsShiftC 2) = 3 ∧
    maxColL1Norm (extendedObservabilityMatrix willemsDoubleIntA willemsShiftC 2) = 2 ∧
    maxRowL1Norm (observabilityGramianLeftInv willemsDoubleIntA willemsShiftC) = 1 ∧
    maxColL1Norm (observabilityGramianLeftInv willemsDoubleIntA willemsShiftC) = 3 / 2 ∧
    (∀ (x : ℕ → Fin 2 → ℝ) (u y : ℕ → Fin 1 → ℝ),
      (∀ k < 2, x (k + 1) = willemsDoubleIntA *ᵥ x k + willemsShiftB *ᵥ u k) →
      (∀ k < 2, y k = seqLtiOutput willemsShiftC 1 x u k) →
      x 0 = ![y 0 0 - u 0 0, (y 1 0 - y 0 0 - u 1 0 + u 0 0) / 2] ∧
      x 2 = ![-y 0 0 + 2 * y 1 0 + 3 * u 0 0 - 2 * u 1 0,
        -(1 / 2 : ℝ) * y 0 0 + (1 / 2 : ℝ) * y 1 0 +
          (3 / 2 : ℝ) * u 0 0 + (1 / 2 : ℝ) * u 1 0]) ∧
    (∀ (x : ℕ → Fin 2 → ℝ) (u y : ℕ → Fin 1 → ℝ),
      IsLtiTrajectory willemsDoubleIntA willemsShiftB willemsShiftC 1 x u y 2 →
      ∀ ε : ℝ, 0 ≤ ε →
        let uT : Fin (Fintype.card (Fin 2)) × Fin 1 → ℝ :=
          stackedWindow u 0 (Fintype.card (Fin 2))
        let yInf : Fin (Fintype.card (Fin 2)) × Fin 1 → ℝ :=
          stackedWindow y 0 (Fintype.card (Fin 2)) + fun q ↦ if q.1.1 = 0 then -ε else ε
        let yOne : Fin (Fintype.card (Fin 2)) × Fin 1 → ℝ :=
          stackedWindow y 0 (Fintype.card (Fin 2)) + fun q ↦ if q.1.1 = 0 then ε else 0
        ‖initStateEstimator willemsDoubleIntA willemsShiftB willemsShiftC 1
            (observabilityGramianLeftInv willemsDoubleIntA willemsShiftC) uT yInf - x 0‖ =
          maxRowL1Norm (observabilityGramianLeftInv willemsDoubleIntA willemsShiftC) *
            ‖yInf - stackedWindow y 0 (Fintype.card (Fin 2))‖ ∧
        (∑ i : Fin 2, ‖(initStateEstimator willemsDoubleIntA willemsShiftB willemsShiftC 1
            (observabilityGramianLeftInv willemsDoubleIntA willemsShiftC) uT yOne - x 0) i‖) =
          maxColL1Norm (observabilityGramianLeftInv willemsDoubleIntA willemsShiftC) *
            ∑ q, ‖(yOne - stackedWindow y 0 (Fintype.card (Fin 2))) q‖) := by
  have hctrl := willemsDoubleInt_controllable
  have hobs := willemsDoubleInt_observable
  let O2 := extendedObservabilityMatrix willemsDoubleIntA willemsShiftC 2
  let O2c := extendedObservabilityMatrix willemsDoubleIntA willemsShiftC (Fintype.card (Fin 2))
  let Mobs := observabilityGramianLeftInv willemsDoubleIntA willemsShiftC
  let Minv : Matrix (Fin 2) (Fin (Fintype.card (Fin 2)) × Fin 1) ℝ :=
    Matrix.of fun i q ↦ if i.1 = 0 then (if q.1.1 = 0 then 1 else 0)
      else (if q.1.1 = 0 then -(1 / 2 : ℝ) else (1 / 2 : ℝ))
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hO2_apply : ∀ (i : Fin 2) (r : Fin 1) (j : Fin 2),
      O2 (i, r) j = if i.1 = 0 then (if j.1 = 0 then 1 else 0) else (if j.1 = 0 then 1 else 2) := by
    intro i r j
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;>
    simp [O2, Matrix.mul_apply, Fin.sum_univ_two, h01, h10]
  have hO2c_apply : ∀ (i : Fin (Fintype.card (Fin 2))) (r : Fin 1) (j : Fin 2),
      O2c (i, r) j = if i.1 = 0 then (if j.1 = 0 then 1 else 0)
        else (if j.1 = 0 then 1 else 2) := by
    intro i r j
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    have hi2 : i < 2 := by simpa using hi
    interval_cases i <;> interval_cases j <;>
    simp [O2c, Matrix.mul_apply, Fin.sum_univ_two, h01, h10]
  have hMobs_eq : Mobs = Minv := by
    have hleft := observabilityGramianLeftInv_mul_extendedObservabilityMatrix hobs
    have hR : O2c * Minv = 1 := by
      ext ⟨i, r⟩ ⟨j, s⟩
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      have hi2 : i < 2 := by simpa using hi
      have hj2 : j < 2 := by simpa using hj
      rcases r with ⟨r, hr⟩; rcases s with ⟨s, hs⟩
      interval_cases r; interval_cases s
      rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
      simp only [hO2c_apply, Minv, Matrix.of_apply, Fin.val_zero, Fin.val_one, Prod.mk.injEq,
        Fin.ext_iff, and_true]
      interval_cases i <;> interval_cases j <;> norm_num
    calc Mobs = Mobs * 1 := (Matrix.mul_one Mobs).symm
      _ = Mobs * (O2c * Minv) := by rw [hR]
      _ = (Mobs * O2c) * Minv := (Matrix.mul_assoc Mobs O2c Minv).symm
      _ = Minv := by rw [hleft, Matrix.one_mul]
  have hO2_row : maxRowL1Norm O2 = 3 := by
    refine le_antisymm ((maxRowL1Norm_le_iff O2).mpr ⟨by norm_num, fun ⟨i, r⟩ ↦ ?_⟩) ?_
    · rcases i with ⟨i, hi⟩; interval_cases i <;>
      simp [rowL1Norm_def, hO2_apply, Fin.sum_univ_two]; norm_num
    · have h1 := rowL1Norm_le_maxRowL1Norm O2 (1, 0)
      have h1eq : rowL1Norm O2 (1, 0) = 3 := by
        simp [rowL1Norm_def, hO2_apply, Fin.sum_univ_two]; norm_num
      exact h1eq ▸ h1
  have hO2_col : maxColL1Norm O2 = 2 := by
    refine le_antisymm ((maxColL1Norm_le_iff O2).mpr ⟨by norm_num, fun j ↦ ?_⟩) ?_
    · rcases j with ⟨j, hj⟩; interval_cases j <;>
      simp [colL1Norm_def, Fintype.sum_prod_type, Fin.sum_univ_two, hO2_apply]
    · have h1 := colL1Norm_le_maxColL1Norm O2 1
      have h1eq : colL1Norm O2 1 = 2 := by
        simp [colL1Norm_def, Fintype.sum_prod_type, Fin.sum_univ_two, hO2_apply]
      exact h1eq ▸ h1
  have hMobs_row : maxRowL1Norm Mobs = 1 := by
    rw [hMobs_eq]
    refine le_antisymm ((maxRowL1Norm_le_iff Minv).mpr ⟨by norm_num, fun i ↦ ?_⟩) ?_
    · rw [rowL1Norm_def, Fintype.sum_prod_type, sum_fin_card_two]
      rcases i with ⟨i, hi⟩; interval_cases i <;> simp [Minv]; norm_num
    · have h0 := rowL1Norm_le_maxRowL1Norm Minv 0
      have h0eq : rowL1Norm Minv 0 = 1 := by
        rw [rowL1Norm_def, Fintype.sum_prod_type, sum_fin_card_two]
        simp [Minv]
      exact h0eq ▸ h0
  have hMobs_col : maxColL1Norm Mobs = 3 / 2 := by
    rw [hMobs_eq]
    refine le_antisymm ((maxColL1Norm_le_iff Minv).mpr ⟨by norm_num, fun ⟨i, r⟩ ↦ ?_⟩) ?_
    · rw [colL1Norm_def, Fin.sum_univ_two]
      rcases i with ⟨i, hi⟩; have hi2 : i < 2 := by simpa using hi
      interval_cases i <;>
      · simp [Minv]; norm_num
    · have h0 := colL1Norm_le_maxColL1Norm Minv (0, 0)
      have h0eq : colL1Norm Minv (0, 0) = 3 / 2 := by
        rw [colL1Norm_def, Fin.sum_univ_two]
        simp [Minv]; norm_num
      exact h0eq ▸ h0
  refine ⟨hctrl, hobs, hO2_row, hO2_col, hMobs_row, hMobs_col, ?_, ?_⟩
  · intro x u y hx hy
    have hst := state_zero_eq_observabilityGramianLeftInv_of_isObservable hobs hx hy
    have h0 : x 0 = ![y 0 0 - u 0 0, (y 1 0 - y 0 0 - u 1 0 + u 0 0) / 2] := by
      rw [hst.1, initStateEstimator_def, show observabilityGramianLeftInv willemsDoubleIntA
          willemsShiftC = Minv from hMobs_eq]
      ext i
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, sum_fin_card_two,
        Fin.sum_univ_one, Pi.sub_apply, stackedWindow_apply, zero_add, ltiToeplitzMatrix_apply,
        Fin.lt_def, Fin.ext_iff, Matrix.mul_apply, Fin.sum_univ_two, willemsShiftC_apply,
        willemsShiftB_apply, Matrix.one_apply, Minv, Matrix.of_apply]
      rcases i with ⟨i, hi⟩; interval_cases i <;> simp; ring
    have h2 : x 2 = ![-y 0 0 + 2 * y 1 0 + 3 * u 0 0 - 2 * u 1 0,
        -(1 / 2 : ℝ) * y 0 0 + (1 / 2 : ℝ) * y 1 0 +
          (3 / 2 : ℝ) * u 0 0 + (1 / 2 : ℝ) * u 1 0] := by
      have h2' := state_eq_pow_add_revControllabilityMatrix (A := willemsDoubleIntA)
        (B := willemsShiftB) (L := 2) hx
      rw [h2', h0]
      ext i; fin_cases i <;>
      · simp [revControllabilityMatrix_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          Fin.sum_univ_two, Matrix.mul_apply, sq]
        ring
    exact ⟨h0, h2⟩
  · intro x u y htraj ε hε uT yInf yOne
    dsimp only [uT, yInf, yOne]
    have hsub_inf := initStateEstimator_sub_eq
      (observabilityGramianLeftInv_mul_extendedObservabilityMatrix hobs) htraj
      (stackedWindow u 0 (Fintype.card (Fin 2)))
      (stackedWindow y 0 (Fintype.card (Fin 2)) + fun q ↦ if q.1.1 = 0 then -ε else ε)
    have hsub_one := initStateEstimator_sub_eq
      (observabilityGramianLeftInv_mul_extendedObservabilityMatrix hobs) htraj
      (stackedWindow u 0 (Fintype.card (Fin 2)))
      (stackedWindow y 0 (Fintype.card (Fin 2)) + fun q ↦ if q.1.1 = 0 then ε else 0)
    simp only [sub_self, Matrix.mulVec_zero, sub_zero, add_sub_cancel_left] at hsub_inf hsub_one
    constructor
    · rw [hsub_inf, hMobs_row, one_mul, add_sub_cancel_left]
      have hl : ‖Mobs *ᵥ fun q : Fin (Fintype.card (Fin 2)) × Fin 1 ↦
          if q.1.1 = 0 then -ε else ε‖ = ε := by
        have hvec : (Mobs *ᵥ fun q : Fin (Fintype.card (Fin 2)) × Fin 1 ↦
            if q.1.1 = 0 then -ε else ε) = ![-ε, ε] := by
          ext i
          rw [hMobs_eq, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, sum_fin_card_two]
          rcases i with ⟨i, hi⟩; interval_cases i <;> simp [Minv]; ring
        rw [hvec]
        refine le_antisymm ((pi_norm_le_iff_of_nonneg hε).mpr fun i ↦ ?_) ?_
        · rcases i with ⟨i, hi⟩; interval_cases i <;> simp [abs_of_nonneg hε]
        · calc ε = ‖(![-ε, ε] : Fin 2 → ℝ) 1‖ := by simp [abs_of_nonneg hε]
            _ ≤ ‖![-ε, ε]‖ := norm_le_pi_norm _ 1
      have hr : ‖fun q : Fin (Fintype.card (Fin 2)) × Fin 1 ↦
          if q.1.1 = 0 then -ε else ε‖ = ε := by
        let vInf : Fin (Fintype.card (Fin 2)) × Fin 1 → ℝ :=
          fun q ↦ if q.1.1 = 0 then -ε else ε
        change ‖vInf‖ = ε
        refine le_antisymm ((pi_norm_le_iff_of_nonneg hε).mpr fun ⟨i, r⟩ ↦ ?_) ?_
        · rcases i with ⟨i, hi⟩; have hi2 : i < 2 := by simpa using hi
          interval_cases i <;> simp [vInf, abs_of_nonneg hε]
        · calc ε = ‖vInf (⟨1, by decide⟩, 0)‖ := by simp [vInf, abs_of_nonneg hε]
            _ ≤ ‖vInf‖ := norm_le_pi_norm vInf (⟨1, by decide⟩, 0)
      exact hl.trans hr.symm
    · rw [hsub_one, hMobs_col, add_sub_cancel_left]
      have hl : ∑ i : Fin 2, ‖(Mobs *ᵥ fun q : Fin (Fintype.card (Fin 2)) × Fin 1 ↦
          if q.1.1 = 0 then ε else 0) i‖ = (3 / 2 : ℝ) * ε := by
        have hvec : (Mobs *ᵥ fun q : Fin (Fintype.card (Fin 2)) × Fin 1 ↦
            if q.1.1 = 0 then ε else 0) = ![ε, -(1 / 2 : ℝ) * ε] := by
          ext i
          rw [hMobs_eq, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, sum_fin_card_two]
          rcases i with ⟨i, hi⟩; interval_cases i <;> simp [Minv]
        rw [hvec, Fin.sum_univ_two]
        simp [abs_of_nonneg hε]; ring
      have hr : (∑ q : Fin (Fintype.card (Fin 2)) × Fin 1,
          ‖if q.1.1 = 0 then ε else 0‖) = ε := by
        rw [Fintype.sum_prod_type, sum_fin_card_two]
        simp [abs_of_nonneg hε]
      rw [hl, hr]

private lemma threePeriodicOut_eq (k : ℕ) :
    threePeriodicOut k 0 = threePeriodic (k + 1) 0 := by
  have hx1 : ∀ t, threePeriodicState (t + 1) 1 = threePeriodic t 0 := fun t ↦ by
    simp [Matrix.mulVec, dotProduct]
  have hx0 : ∀ t, threePeriodicState (t + 2) 0 = threePeriodic t 0 := fun t ↦ by
    calc threePeriodicState (t + 2) 0
        = threePeriodicState (t + 1) 1 := by simp [Matrix.mulVec, dotProduct]
      _ = threePeriodic t 0 := hx1 t
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  match k with
  | 0 =>
    simp
  | 1 =>
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  | k + 2 =>
    have hC : (willemsShiftC *ᵥ threePeriodicState (k + 2)) 0 = threePeriodicState (k + 2) 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10]
    rw [threePeriodicOut_apply, seqLtiOutput_apply, Matrix.zero_mulVec, add_zero, hC, hx0 k]
    simp [show (k + 2 + 1) % 3 = k % 3 by omega]

/-- **Sharpness of excitation order `L + n`** (`\label{prop:ctrl-willems-witnesses}`(3)). -/
theorem willemsExcitationSharpCounterexample :
    IsColPersistentlyExciting threePeriodic 3 7 ∧
    ¬ IsColPersistentlyExciting threePeriodic 4 6 ∧
    (Matrix.fromRows (colBlockHankel threePeriodic 2 8)
      (colBlockHankel threePeriodicOut 2 8)).rank = 3 ∧
    let uBar : Fin 2 × Fin 1 → ℝ := 0
    let yBar : Fin 2 × Fin 1 → ℝ := fun q ↦ if q.1 = 0 then 1 else 0
    (uBar, yBar) ∈ seqLtiBehavior willemsShiftA willemsShiftB willemsShiftC 0 2 ∧
      ¬ ∃ g : Fin 8 → ℝ,
        colBlockHankel threePeriodic 2 8 *ᵥ g = uBar ∧
          colBlockHankel threePeriodicOut 2 8 *ᵥ g = yBar := by
  have hpe3 : IsColPersistentlyExciting threePeriodic 3 7 := by
    rw [isColPersistentlyExciting_iff_mulVec_surjective]
    intro w; refine ⟨![w (0, 0), w (2, 0), w (1, 0), 0, 0, 0, 0], ?_⟩
    ext ⟨i, r⟩; fin_cases r; fin_cases i <;>
    simp [colBlockHankel_mulVec_apply, Fin.sum_univ_succ]
  have hnpe4 : ¬ IsColPersistentlyExciting threePeriodic 4 6 := by
    rw [isColPersistentlyExciting_iff_vecMul_injective]
    intro hinj
    let v : Fin 4 × Fin 1 → ℝ := fun q ↦ if q.1 = 0 then 1 else if q.1 = 3 then -1 else 0
    have hv0 : v ᵥ* colBlockHankel threePeriodic 4 6 = 0 := by
      ext j
      have hj : j.1 < 6 := j.isLt
      interval_cases hj' : j.1 <;>
      simp [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four, v, hj']
    have hveq : v = 0 := hinj (by simpa using hv0)
    have h0 := congrFun hveq (0, 0)
    norm_num [v] at h0
  let H := Matrix.fromRows (colBlockHankel threePeriodic 2 8) (colBlockHankel threePeriodicOut 2 8)
  let v : (Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1) → ℝ := fun s ↦
    if s = Sum.inl (1, 0) then 1 else if s = Sum.inr (0, 0) then -1 else 0
  have hrank3 : H.rank = 3 := by
    refine rank_three_of_left_null_and_submatrix H (by decide) v ?_ ?_
      ![Sum.inl (0, 0), Sum.inl (1, 0), Sum.inr (1, 0)] ?_
    · intro h; have h1 := congrFun h (Sum.inl (1, 0)); norm_num [v] at h1
    · ext j
      have hv00 : v (Sum.inl (0, 0)) = 0 := by simp [v]
      have hv10 : v (Sum.inl (1, 0)) = 1 := by simp [v]
      have hvr0 : v (Sum.inr (0, 0)) = -1 := by simp [v]
      have hvr1 : v (Sum.inr (1, 0)) = 0 := by simp [v]
      simp only [H, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, colBlockHankel_apply,
        Fin.sum_univ_two, Fin.sum_univ_one, Fin.val_zero, Fin.val_one, zero_add,
        threePeriodicOut_eq, hv00, hv10, hvr0, hvr1, zero_mul, one_mul, neg_one_mul,
        add_zero, Pi.zero_apply, threePeriodic_apply]
      simp [show 1 + j.1 = j.1 + 1 by omega]
    · intro w; refine ⟨![w 0, w 2, w 1, 0, 0, 0, 0, 0], ?_⟩
      ext i
      fin_cases i <;>
      · simp [H, threePeriodicOut_eq, -threePeriodicOut_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_eight]
  refine ⟨hpe3, hnpe4, hrank3, ?_, ?_⟩
  · rw [mem_seqLtiBehavior_iff_eq_extendedObservability_add_ltiToeplitz]
    refine ⟨![1, 0], ?_⟩
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    ext ⟨i, r⟩; fin_cases r; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, h01, h10]
  · rintro ⟨g, hg_u, hg_y⟩
    have h0 := congrFun hg_u (1, 0); have h1 := congrFun hg_y (0, 0)
    have heq : (colBlockHankel threePeriodicOut 2 8 *ᵥ g) (0, 0) =
        (colBlockHankel threePeriodic 2 8 *ᵥ g) (1, 0) := by
      simp only [colBlockHankel_mulVec_apply, Fin.val_zero, Fin.val_one, zero_add,
        threePeriodicOut_eq, Nat.add_comm]
    rw [h0, h1] at heq; norm_num at heq

private lemma unobsUnctrlState_zero_coord (k : ℕ) : unobsUnctrlState k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Matrix.mulVec, dotProduct, ih]

private lemma unobsUnctrlState_one_coord (k : ℕ) :
    unobsUnctrlState k 1 = if 4 ≤ k then 1 else 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [unobsUnctrlState_succ, Matrix.one_mulVec, Pi.add_apply, ih, Matrix.mulVec,
      dotProduct, Fin.sum_univ_one, willemsShiftB_apply, Fin.isValue, ↓reduceIte, shiftPulse_apply,
      one_mul]
    split_ifs <;> norm_num <;> omega

/-- **Sharpness of Kalman controllability** (`\label{prop:ctrl-willems-witnesses}`(4)). -/
theorem willemsUncontrollableCounterexample :
    ¬ IsControllable (1 : Matrix (Fin 2) (Fin 2) ℝ) willemsShiftB ∧
    IsColPersistentlyExciting (shiftPulse 3) 4 4 ∧
    (Matrix.fromRows ((colBlockHankel unobsUnctrlState 1 6).submatrix (Prod.mk 0) id)
      (colBlockHankel (shiftPulse 3) 2 6)).rank = 3 ∧
    let uBar : Fin 2 × Fin 1 → ℝ := 0
    let yBar : Fin 2 × Fin 2 → ℝ := fun q ↦ if q.2 = 0 then 1 else 0
    (uBar, yBar) ∈ seqLtiBehavior (1 : Matrix (Fin 2) (Fin 2) ℝ) willemsShiftB 1 0 2 ∧
      ¬ ∃ g : Fin 6 → ℝ,
        colBlockHankel (shiftPulse 3) 2 6 *ᵥ g = uBar ∧
          colBlockHankel unobsUnctrlOut 2 6 *ᵥ g = yBar := by
  have hnctrl : ¬ IsControllable (1 : Matrix (Fin 2) (Fin 2) ℝ) willemsShiftB := by
    rw [isControllable_iff_forall_exists_control_zero]
    intro h; obtain ⟨N, u_ctl, hu_ctl⟩ := h ![1, 0]
    have h0 : ∀ k, controlTrajectory (1 : Matrix (Fin 2) (Fin 2) ℝ) willemsShiftB 0 u_ctl k 0 =
        0 := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [controlTrajectory_succ, Matrix.one_mulVec, Pi.add_apply, ih, zero_add]
        simp [Matrix.mulVec, dotProduct]
    have h1 := congrFun hu_ctl 0; rw [h0 N] at h1; norm_num at h1
  have hpe4 : IsColPersistentlyExciting (shiftPulse 3) 4 4 := willemsShiftWitness.2.2.1
  let H := Matrix.fromRows ((colBlockHankel unobsUnctrlState 1 6).submatrix (Prod.mk 0) id)
    (colBlockHankel (shiftPulse 3) 2 6)
  let v : Fin 2 ⊕ (Fin 2 × Fin 1) → ℝ := fun s ↦ if s = Sum.inl 0 then 1 else 0
  have hrank3 : H.rank = 3 := by
    refine rank_three_of_left_null_and_submatrix H (by decide) v ?_ ?_
      ![Sum.inl 1, Sum.inr (0, 0), Sum.inr (1, 0)] ?_
    · intro h; have h0 := congrFun h (Sum.inl 0); norm_num [v] at h0
    · ext j; simp [H, Matrix.vecMul, dotProduct, v, unobsUnctrlState_zero_coord]
    · intro w; refine ⟨![0, 0, w 2, w 1, w 0, 0], ?_⟩
      ext i; fin_cases i <;>
      simp [H, Matrix.mulVec, dotProduct, Fin.sum_univ_six, unobsUnctrlState_one_coord]
  refine ⟨hnctrl, hpe4, hrank3, ?_, ?_⟩
  · rw [mem_seqLtiBehavior_iff_eq_extendedObservability_add_ltiToeplitz]
    refine ⟨![1, 0], ?_⟩
    ext ⟨i, r⟩; fin_cases i <;> fin_cases r <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rintro ⟨g, -, hg_y⟩
    have hy0 := congrFun hg_y (0, 0)
    have hzero : (colBlockHankel unobsUnctrlOut 2 6 *ᵥ g) (0, 0) = 0 := by
      rw [colBlockHankel_mulVec_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp [Matrix.one_mulVec, unobsUnctrlState_zero_coord]
    rw [hzero] at hy0; norm_num at hy0

/-- **Sharpness of prefix depth `T_ini ≥ n`** (`\label{prop:ctrl-willems-witnesses}`(5a)). -/
theorem willemsPrefixDepthCounterexample :
    ∃ (x₁ x₂ : ℕ → Fin 2 → ℝ) (u y : ℕ → Fin 1 → ℝ),
      IsLtiTrajectory willemsShiftA willemsShiftB willemsShiftC 0 x₁ u y 2 ∧
      IsLtiTrajectory willemsShiftA willemsShiftB willemsShiftC 0 x₂ u y 1 ∧
      (∀ k, k + 1 < 2 → x₂ (k + 1) = willemsShiftA *ᵥ x₂ k + willemsShiftB *ᵥ u k) ∧
      stackedWindow u 0 1 = 0 ∧ stackedWindow y 0 1 = 0 ∧
      x₁ 0 ≠ x₂ 0 ∧ x₁ 1 ≠ x₂ 1 ∧
      seqLtiOutput willemsShiftC 0 x₁ u 1 ≠ seqLtiOutput willemsShiftC 0 x₂ u 1 ∧
      (Matrix.fromRows (colBlockHankel (shiftPulse 3) 1 7)
        (colBlockHankel (shiftOut 3) 1 7)).rank < 3 := by
  let x₁ : ℕ → Fin 2 → ℝ := fun _ ↦ 0
  let x₂ : ℕ → Fin 2 → ℝ := controlTrajectory willemsShiftA willemsShiftB ![0, 1] 0
  let u : ℕ → Fin 1 → ℝ := 0
  let y : ℕ → Fin 1 → ℝ := 0
  refine ⟨x₁, x₂, u, y, isLtiTrajectory_zero_traj _ _ _ _ 2, ?_, fun k _ ↦ rfl, rfl, rfl,
    ?_, ?_, ?_, ?_⟩
  · refine ⟨fun k hk ↦ (by omega : False).elim, fun k hk ↦ ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0; ext r; fin_cases r
    simp [x₂, u, y, Matrix.mulVec, dotProduct]
  · intro h; have h1 := congrFun h 1; norm_num [x₁, x₂] at h1
  · intro h; have h0 := congrFun h 0; simp [x₁, x₂, Matrix.mulVec, dotProduct] at h0
  · intro h; have h0 := congrFun h 0
    simp [x₁, x₂, u, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] at h0
  · exact Nat.lt_of_le_of_lt
      ((Matrix.fromRows (colBlockHankel (shiftPulse 3) 1 7)
        (colBlockHankel (shiftOut 3) 1 7)).rank_le_card_height) (by decide)

private lemma unobsState_one_coord (k : ℕ) :
    unobsState k 1 = if k = 4 then 1 else 0 := by
  have hstep : ∀ t, unobsState (t + 1) 1 = if t = 3 then 1 else 0 := fun t ↦ by
    rw [unobsState_succ, Pi.add_apply]
    simp [Matrix.mulVec, dotProduct]
  cases k with
  | zero => rfl
  | succ t =>
    rw [hstep t]
    split_ifs <;> first | rfl | omega

private lemma unobsOut_eq (k : ℕ) : unobsOut k = shiftPulse 3 (k - 1) := by
  ext a; fin_cases a
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [unobsOut_apply, seqLtiOutput_apply, Matrix.zero_mulVec, add_zero, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, willemsUnobsC_apply, h01, ↓reduceIte, zero_mul,
    unobsState_one_coord, one_mul, zero_add, shiftPulse_apply]
  by_cases hk : k = 4
  · subst hk; norm_num
  · simp [hk, show k - 1 ≠ 3 by omega]

/-- **Sharpness of Kalman observability** (`\label{prop:ctrl-willems-witnesses}`(5b)). -/
theorem willemsUnobservableCounterexample :
    IsControllable willemsUnobsA willemsShiftB ∧
    ¬ IsObservable willemsUnobsA willemsUnobsC ∧
    (∀ T_ini : ℕ, 2 ≤ T_ini →
      IsLtiTrajectory willemsUnobsA willemsShiftB willemsUnobsC 0 0 0 0 T_ini ∧
      IsLtiTrajectory willemsUnobsA willemsShiftB willemsUnobsC 0
        (fun _ ↦ ![1, 0]) 0 0 T_ini) ∧
    (Matrix.fromRows (colBlockHankel (shiftPulse 3) 2 6)
      (colBlockHankel unobsOut 2 6)).rank = 3 ∧
    (∀ uBar yBar, (uBar, yBar) ∈ seqLtiBehavior willemsUnobsA willemsShiftB willemsUnobsC 0 2 ↔
      ∃ g : Fin 6 → ℝ,
        colBlockHankel (shiftPulse 3) 2 6 *ᵥ g = uBar ∧
          colBlockHankel unobsOut 2 6 *ᵥ g = yBar) := by
  have hctrl : IsControllable willemsUnobsA willemsShiftB := by
    rw [isControllable_iff_reachableSubmoduleUpTo_card, Submodule.eq_top_iff']
    intro v
    have h0 := pow_mul_mulVec_mem_reachableSubmoduleUpTo (A := willemsUnobsA) (B := willemsShiftB)
      (by decide : 1 < 2) ![1]
    have h1 := pow_mul_mulVec_mem_reachableSubmoduleUpTo (A := willemsUnobsA) (B := willemsShiftB)
      (by decide : 0 < 2) ![1]
    have hv : v = v 0 • ((willemsUnobsA ^ 1 * willemsShiftB) *ᵥ ![1]) +
        v 1 • ((willemsUnobsA ^ 0 * willemsShiftB) *ᵥ ![1]) := by
      ext i; fin_cases i <;>
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)
  have hnobs : ¬ IsObservable willemsUnobsA willemsUnobsC := by
    rw [isObservable_iff_unobservableSubmoduleUpTo_card]
    intro hbot
    change unobservableSubmoduleUpTo willemsUnobsA willemsUnobsC 2 = ⊥ at hbot
    have hmem : (![1, 0] : Fin 2 → ℝ) ∈
        unobservableSubmoduleUpTo willemsUnobsA willemsUnobsC 2 := by
      rw [mem_unobservableSubmoduleUpTo_iff]
      intro k hk
      interval_cases k <;>
      · ext i; fin_cases i
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hbot] at hmem
    have h0 := congrFun hmem 0; norm_num at h0
  let H := Matrix.fromRows (colBlockHankel (shiftPulse 3) 2 6) (colBlockHankel unobsOut 2 6)
  let v : (Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1) → ℝ := fun s ↦
    if s = Sum.inl (0, 0) then 1 else if s = Sum.inr (1, 0) then -1 else 0
  have hrank3 : H.rank = 3 := by
    refine rank_three_of_left_null_and_submatrix H (by decide) v ?_ ?_
      ![Sum.inl (0, 0), Sum.inl (1, 0), Sum.inr (0, 0)] ?_
    · intro h; have h0 := congrFun h (Sum.inl (0, 0)); norm_num [v] at h0
    · ext j
      have hv00 : v (Sum.inl (0, 0)) = 1 := by simp [v]
      have hv10 : v (Sum.inl (1, 0)) = 0 := by simp [v]
      have hvr0 : v (Sum.inr (0, 0)) = 0 := by simp [v]
      have hvr1 : v (Sum.inr (1, 0)) = -1 := by simp [v]
      simp only [H, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, colBlockHankel_apply,
        Fin.sum_univ_two, Fin.sum_univ_one, Fin.val_zero, Fin.val_one, zero_add,
        unobsOut_eq, hv00, hv10, hvr0, hvr1, zero_mul, one_mul, neg_one_mul,
        add_zero, Pi.zero_apply, shiftPulse_apply]
      simp [show 1 + j.1 - 1 = j.1 by omega]
    · intro w; refine ⟨![0, 0, w 1, w 0, w 2, 0], ?_⟩
      ext i
      fin_cases i <;>
      · simp [H, unobsOut_eq, -unobsOut_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  have htraj7 : IsLtiTrajectory willemsUnobsA willemsShiftB willemsUnobsC 0
      unobsState (shiftPulse 3) unobsOut 7 := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  refine ⟨hctrl, hnobs, fun T_ini _ ↦ ?_, hrank3, ?_⟩
  · refine ⟨isLtiTrajectory_zero_traj _ _ _ _ T_ini, ?_⟩
    refine ⟨fun k _ ↦ ?_, fun k _ ↦ ?_⟩
    · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
    · ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]
  · exact seq_willems_fundamental_lemma hctrl (by omega : 1 ≤ 2)
      (by simp : 2 + Fintype.card (Fin 2) ≤ 7) htraj7
      (by simpa using willemsShiftWitness.2.2.1)

end Witnesses

end Matrix
