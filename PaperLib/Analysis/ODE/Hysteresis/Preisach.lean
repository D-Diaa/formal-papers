/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Hysteresis.Relay
public import PaperLib.Analysis.ODE.Hysteresis.Visintin
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Preisach Plane, Monotone Interfaces, Play Equivalence, and Hysteresis Properties

This module develops the measure-theoretic and geometric theory of the scalar Preisach hysteresis
operator on the open Preisach half-plane `PaperLib.Hysteresis.preisachPlane = {(α, β) : ℝ × ℝ | β <
α}`:

1. **Preisach plane and monotone staircase interfaces** (`PaperLib.Hysteresis.preisachPlane`,
   `PaperLib.Hysteresis.PreisachInterface`, `PaperLib.Hysteresis.preisachInitState`): canonical
   `1`-Lipschitz midpoint parameterization `m(r) = (α + β) / 2` in terms of half-gap `r = (α - β) /
   2 ≥ 0`, staircase monotonicity `add_mono`/`sub_anti`, and geometric initial-relay assignment.
2. **Play-state evolution and Preisach operator** (`PaperLib.Hysteresis.preisachPlayState`,
   `PaperLib.Hysteresis.preisachInterfaceAt`, `PaperLib.Hysteresis.preisachOperator`,
   `PaperLib.Hysteresis.preisachStaticOutput`): equivalence with generalized play operators on `[0,
   ∞)` away from a Lebesgue-null boundary curve
   (`PaperLib.Hysteresis.preisachOperator_eq_interfaceIntegral`), semigroup evolution
   (`PaperLib.Hysteresis.preisachInterfaceAt_add`), negation duality, causality, rate independence,
   continuity, periodicity, and uniform interface convergence.

## Main declarations

* `PaperLib.Hysteresis.preisachPlane`, `PaperLib.Hysteresis.PreisachInterface`,
  `PaperLib.Hysteresis.preisachInitState`
* `PaperLib.Hysteresis.preisachPlayState`, `PaperLib.Hysteresis.preisachInterfaceAt`,
  `PaperLib.Hysteresis.preisachOperator`, `PaperLib.Hysteresis.preisachStaticOutput`
* `PaperLib.Hysteresis.relayCCW_eq_one_of_lt_generalizedPlay`,
  `PaperLib.Hysteresis.relayCCW_eq_neg_one_of_generalizedPlay_lt`,
  `PaperLib.Hysteresis.volume_preisach_graph_eq_zero`,
  `PaperLib.Hysteresis.integrableOn_preisachStaticOutput`,
  `PaperLib.Hysteresis.ae_relayCCW_eq_interfaceSgn`,
  `PaperLib.Hysteresis.integrableOn_preisachOperator`,
  `PaperLib.Hysteresis.preisachOperator_eq_interfaceIntegral`,
  `PaperLib.Hysteresis.preisachOperator_eq_staticOutput`,
  `PaperLib.Hysteresis.preisachOperator_const_zero_eq_staticOutput`,
  `PaperLib.Hysteresis.preisachOperator_neg`
* `PaperLib.Hysteresis.isCausal_preisachOperator`,
  `PaperLib.Hysteresis.isRateIndependentContinuous_preisachOperator`,
  `PaperLib.Hysteresis.isRateIndependent_preisachOperator`,
  `PaperLib.Hysteresis.isHysteresisOperator_preisachOperator`,
  `PaperLib.Hysteresis.preisachOperator_periodic_of_periodic`,
  `PaperLib.Hysteresis.abs_preisachInterfaceAt_mid_sub_le`,
  `PaperLib.Hysteresis.continuousOn_preisachOperator`,
  `PaperLib.Hysteresis.preisachInterfaceAt_tendsto_of_tendsto`
-/

public section

namespace PaperLib.Hysteresis

open Filter MeasureTheory Set
open scoped NNReal Topology Interval

private lemma continuous_sub_right' (r : ℝ) : Continuous (fun x : ℝ ↦ x - r) :=
  continuous_id.sub continuous_const

private lemma continuous_add_right' (r : ℝ) : Continuous (fun x : ℝ ↦ x + r) :=
  continuous_id.add continuous_const

private lemma monotone_add_right' (r : ℝ) : Monotone (fun x : ℝ ↦ x + r) :=
  fun _ _ h ↦ by linarith

/-! ### 1. The open Preisach plane -/

section PreisachPlane

/-- The open **Preisach half-plane** `{(α, β) ∈ ℝ × ℝ | β < α}` of admissible switching
thresholds. -/
def preisachPlane : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.2 < p.1}

/-- Definitional expansion of `PaperLib.Hysteresis.preisachPlane`. -/
theorem preisachPlane_def : preisachPlane = {p : ℝ × ℝ | p.2 < p.1} := by rfl

/-- Membership characterization for `PaperLib.Hysteresis.preisachPlane`. -/
@[simp, grind =]
theorem mem_preisachPlane {p : ℝ × ℝ} : p ∈ preisachPlane ↔ p.2 < p.1 := by exact Iff.rfl

/-- `PaperLib.Hysteresis.preisachPlane` is open in `ℝ × ℝ`. -/
theorem isOpen_preisachPlane : IsOpen preisachPlane :=
  isOpen_lt continuous_snd continuous_fst

/-- `PaperLib.Hysteresis.preisachPlane` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_preisachPlane : MeasurableSet preisachPlane :=
  isOpen_preisachPlane.measurableSet

end PreisachPlane

/-! ### 2. Staircase interfaces and initial relay states -/

section PreisachInterfaces

/-- A **Preisach staircase interface** separating `+1` and `-1` relays in `preisachPlane`,
canonically encoded by its `1`-Lipschitz midpoint profile `mid r = (α + β) / 2` in terms of the
half-gap `r = (α - β) / 2 ≥ 0` (extended constantly to `r ≤ 0`). -/
@[ext]
structure PreisachInterface where
  /-- Midpoint profile `m(r) = (α + β) / 2` as a function of `r = (α - β) / 2 ≥ 0`. -/
  mid : ℝ → ℝ
  /-- `1`-Lipschitz condition on `[0, ∞)`, equivalent to staircase monotonicity. -/
  lipschitzOn_Ici : LipschitzOnWith 1 mid (Ici 0)
  /-- Canonical constant extension `mid r = mid 0` for `r ≤ 0`. -/
  eq_zero_of_nonpos : ∀ r ≤ 0, mid r = mid 0

namespace PreisachInterface

/-- Two Preisach interfaces agreeing on `[0, ∞)` are equal. -/
theorem ext_of_Ici {L₁ L₂ : PreisachInterface} (h : ∀ r ≥ 0, L₁.mid r = L₂.mid r) :
    L₁ = L₂ := by
  ext r
  by_cases hr : 0 ≤ r
  · exact h r hr
  · exact (L₁.eq_zero_of_nonpos r (le_of_not_ge hr)).trans
      ((h 0 le_rfl).trans (L₂.eq_zero_of_nonpos r (le_of_not_ge hr)).symm)

/-- Construct a `PreisachInterface` from any `1`-Lipschitz function on `[0, ∞)` by constant
extension to `(-∞, 0]`. -/
noncomputable def ofLipschitzOn (m : ℝ → ℝ) (hm : LipschitzOnWith 1 m (Ici 0)) :
    PreisachInterface where
  mid := fun r ↦ if r ≤ 0 then m 0 else m r
  lipschitzOn_Ici := by
    refine LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ ↦ ?_
    have hr₁_eq : (if r₁ ≤ 0 then m 0 else m r₁) = m r₁ := by
      split_ifs with h
      · rw [le_antisymm h hr₁]
      · rfl
    have hr₂_eq : (if r₂ ≤ 0 then m 0 else m r₂) = m r₂ := by
      split_ifs with h
      · rw [le_antisymm h hr₂]
      · rfl
    rw [hr₁_eq, hr₂_eq]
    simpa using hm.dist_le_mul r₁ hr₁ r₂ hr₂
  eq_zero_of_nonpos := fun r hr ↦ by simp [hr]

/-- Evaluation of `PreisachInterface.ofLipschitzOn` on `[0, ∞)`. -/
@[simp, grind =]
theorem ofLipschitzOn_mid {m : ℝ → ℝ} (hm : LipschitzOnWith 1 m (Ici 0)) {r : ℝ} (hr : 0 ≤ r) :
    (ofLipschitzOn m hm).mid r = m r := by
  change (if r ≤ 0 then m 0 else m r) = m r
  split_ifs with h
  · rw [le_antisymm h hr]
  · rfl

/-- Constant midpoint interface `m(r) = c` starting at `(c, c)` on the diagonal. -/
def const (c : ℝ) : PreisachInterface where
  mid := fun _ ↦ c
  lipschitzOn_Ici := LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp
  eq_zero_of_nonpos := fun _ _ ↦ rfl

@[simp, grind =]
theorem const_mid (c r : ℝ) : (const c).mid r = c := by rfl

/-- Negated interface `(-L).mid r = -L.mid r`, corresponding to reflection across the diagonal
anti-axis `(α, β) ↦ (-β, -α)`. -/
def neg (L : PreisachInterface) : PreisachInterface where
  mid := fun r ↦ -L.mid r
  lipschitzOn_Ici := by
    refine LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ ↦ ?_
    simpa [Real.dist_eq, abs_neg] using L.lipschitzOn_Ici.dist_le_mul r₁ hr₁ r₂ hr₂
  eq_zero_of_nonpos := fun r hr ↦ congrArg Neg.neg (L.eq_zero_of_nonpos r hr)

@[simp, grind =]
theorem neg_mid (L : PreisachInterface) (r : ℝ) : L.neg.mid r = -L.mid r := by rfl

/-- The upper coordinate `r ↦ L.mid r + r` is nondecreasing on `[0, ∞)`. -/
theorem add_mono (L : PreisachInterface) : MonotoneOn (fun r ↦ L.mid r + r) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ h₁₂
  have hdist : |L.mid r₁ - L.mid r₂| ≤ |r₁ - r₂| := by
    simpa [Real.dist_eq] using L.lipschitzOn_Ici.dist_le_mul r₁ hr₁ r₂ hr₂
  rw [abs_sub_comm r₁ r₂, abs_of_nonneg (sub_nonneg.mpr h₁₂), abs_le] at hdist
  linarith [hdist.2]

/-- The lower coordinate `r ↦ L.mid r - r` is nonincreasing on `[0, ∞)`. -/
theorem sub_anti (L : PreisachInterface) : AntitoneOn (fun r ↦ L.mid r - r) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ h₁₂
  have hdist : |L.mid r₁ - L.mid r₂| ≤ |r₁ - r₂| := by
    simpa [Real.dist_eq] using L.lipschitzOn_Ici.dist_le_mul r₁ hr₁ r₂ hr₂
  rw [abs_sub_comm r₁ r₂, abs_of_nonneg (sub_nonneg.mpr h₁₂), abs_le] at hdist
  linarith [hdist.1]

/-- For every `r ≥ 0`, `L.mid r` lies in `[L.mid 0 - r, L.mid 0 + r]`. -/
theorem mem_Icc_mid_zero (L : PreisachInterface) {r : ℝ} (hr : 0 ≤ r) :
    L.mid r ∈ Icc (L.mid 0 - r) (L.mid 0 + r) := by
  have hadd := L.add_mono self_mem_Ici hr hr
  have hsub := L.sub_anti self_mem_Ici hr hr
  simp only [add_zero, sub_zero] at hadd hsub
  exact ⟨by linarith, by linarith⟩

/-- `L.mid` is continuous on all of `ℝ`. -/
theorem continuous (L : PreisachInterface) : Continuous L.mid := by
  rw [← continuousOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
  refine ContinuousOn.union_of_isClosed ?_ L.lipschitzOn_Ici.continuousOn
    isClosed_Iic isClosed_Ici
  exact continuousOn_const.congr fun r hr ↦ L.eq_zero_of_nonpos r hr

/-- `L.mid` is `1`-Lipschitz on all of `ℝ`. -/
theorem lipschitzWith (L : PreisachInterface) : LipschitzWith 1 L.mid := by
  refine LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_
  rcases le_total r₁ 0 with h₁ | h₁ <;> rcases le_total r₂ 0 with h₂ | h₂
  · rw [L.eq_zero_of_nonpos r₁ h₁, L.eq_zero_of_nonpos r₂ h₂, dist_self]
    exact mul_nonneg zero_le_one dist_nonneg
  · rw [L.eq_zero_of_nonpos r₁ h₁]
    have hle := L.lipschitzOn_Ici.dist_le_mul 0 self_mem_Ici r₂ h₂
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg h₂] at hle ⊢
    have habs : r₂ ≤ |r₁ - r₂| := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ r₂ - r₁)]
      linarith
    exact hle.trans habs
  · rw [L.eq_zero_of_nonpos r₂ h₂]
    have hle := L.lipschitzOn_Ici.dist_le_mul r₁ h₁ 0 self_mem_Ici
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, sub_zero, abs_of_nonneg h₁] at hle ⊢
    have habs : r₁ ≤ |r₁ - r₂| := by
      rw [abs_of_nonneg (by linarith : 0 ≤ r₁ - r₂)]; linarith
    exact hle.trans habs
  · exact L.lipschitzOn_Ici.dist_le_mul r₁ h₁ r₂ h₂

/-- Parametric curve `r ↦ (L.mid r + r, L.mid r - r)` tracing the staircase interface. -/
def curve (L : PreisachInterface) (r : ℝ) : ℝ × ℝ :=
  (L.mid r + r, L.mid r - r)

/-- Open-plane subset traced by `L.curve` for `r > 0`. -/
def toSet (L : PreisachInterface) : Set (ℝ × ℝ) :=
  L.curve '' Ioi 0

/-- Closed staircase curve traced by `L.curve` for `r ≥ 0`. -/
def toClosedSet (L : PreisachInterface) : Set (ℝ × ℝ) :=
  L.curve '' Ici 0

theorem toSet_subset_preisachPlane (L : PreisachInterface) : L.toSet ⊆ preisachPlane := by
  rintro _ ⟨r, hr, rfl⟩
  simp only [mem_preisachPlane, curve]
  linarith [mem_Ioi.mp hr]

end PreisachInterface

/-- Initial relay state `r_{α, β}(L₀) ∈ {-1, +1}` determined by the position of `(α, β)` relative
to the staircase interface `L₀`: `+1` when `L₀ ∩ {(α₁, β₁) ∈ P | α ≤ α₁ ∧ β ≤ β₁}` is nonempty
and `-1` otherwise. -/
noncomputable def preisachInitState (L₀ : PreisachInterface) (α β : ℝ) : ℝ := by
  classical
  exact if (L₀.toSet ∩ {p : ℝ × ℝ | α ≤ p.1 ∧ β ≤ p.2}).Nonempty then 1 else -1

/-- `preisachInitState` takes values in `{-1, +1}`. -/
theorem preisachInitState_mem_pair (L₀ : PreisachInterface) (α β : ℝ) :
    preisachInitState L₀ α β = 1 ∨ preisachInitState L₀ α β = -1 := by
  classical
  unfold preisachInitState
  split_ifs <;> simp

/-- `|preisachInitState L₀ α β| ≤ 1`. -/
theorem abs_preisachInitState_le_one (L₀ : PreisachInterface) (α β : ℝ) :
    |preisachInitState L₀ α β| ≤ 1 := by
  rcases preisachInitState_mem_pair L₀ α β with h | h <;> simp [h]

/-- Below-left of `L₀`: if `(α + β) / 2 < L₀.mid ((α - β) / 2)` for `(α, β) ∈ preisachPlane`,
then `preisachInitState L₀ α β = 1`. -/
theorem preisachInitState_of_lt {L₀ : PreisachInterface} {α β : ℝ} (hβα : β < α)
    (hm : (α + β) / 2 < L₀.mid ((α - β) / 2)) : preisachInitState L₀ α β = 1 := by
  classical
  set r : ℝ := (α - β) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hβα)
  have hne : (L₀.toSet ∩ {p : ℝ × ℝ | α ≤ p.1 ∧ β ≤ p.2}).Nonempty := by
    refine ⟨L₀.curve r, ⟨r, hr, rfl⟩, ?_, ?_⟩
    · change α ≤ L₀.mid r + r
      dsimp [r]; linarith
    · change β ≤ L₀.mid r - r
      dsimp [r]; linarith
  simp [preisachInitState, hne]

/-- Above-right of `L₀`: if `L₀.mid ((α - β) / 2) < (α + β) / 2` for `(α, β) ∈ preisachPlane`,
then `preisachInitState L₀ α β = -1`. -/
theorem preisachInitState_of_gt {L₀ : PreisachInterface} {α β : ℝ} (hβα : β < α)
    (hm : L₀.mid ((α - β) / 2) < (α + β) / 2) : preisachInitState L₀ α β = -1 := by
  classical
  set r : ℝ := (α - β) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hβα)
  have hempty : ¬ (L₀.toSet ∩ {p : ℝ × ℝ | α ≤ p.1 ∧ β ≤ p.2}).Nonempty := by
    rintro ⟨p, ⟨r₁, hr₁, rfl⟩, hp1, hp2⟩
    change α ≤ L₀.mid r₁ + r₁ at hp1
    change β ≤ L₀.mid r₁ - r₁ at hp2
    rcases le_total r₁ r with hle | hge
    · have hadd := L₀.add_mono (le_of_lt hr₁) (le_of_lt hr) hle
      dsimp [r] at hadd hm; linarith
    · have hsub := L₀.sub_anti (le_of_lt hr) (le_of_lt hr₁) hge
      dsimp [r] at hsub hm; linarith
  simp [preisachInitState, hempty]

/-- Negation duality for `preisachInitState` away from the interface curve. -/
theorem preisachInitState_neg {L₀ : PreisachInterface} {α β : ℝ} (hβα : β < α)
    (hne : (α + β) / 2 ≠ L₀.mid ((α - β) / 2)) :
    preisachInitState L₀.neg (-β) (-α) = -preisachInitState L₀ α β := by
  have hβα' : -α < -β := neg_lt_neg hβα
  have hr_eq : ((-β) - (-α)) / 2 = (α - β) / 2 := by ring
  have hm_eq : ((-β) + (-α)) / 2 = -((α + β) / 2) := by ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [preisachInitState_of_lt hβα hlt,
      preisachInitState_of_gt hβα' (by rw [hr_eq, hm_eq, PreisachInterface.neg_mid]; linarith)]
  · rw [preisachInitState_of_gt hβα hgt,
      preisachInitState_of_lt hβα' (by rw [hr_eq, hm_eq, PreisachInterface.neg_mid]; linarith)]
    ring

end PreisachInterfaces

/-! ### 3. Generalized play interface evolution -/

section InterfaceEvolution

/-- Raw generalized play midpoint value at time `t` and half-gap `r` starting from `L₀`. -/
noncomputable def preisachPlayState (u : ℝ → ℝ) (L₀ : PreisachInterface) (t r : ℝ) : ℝ :=
  if r ≤ 0 then generalizedPlay id id u (L₀.mid 0) t
  else generalizedPlay (fun x ↦ x - r) (fun x ↦ x + r) u (L₀.mid r) t

private lemma generalizedPlay_id_id_eq {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) (w₀ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) : generalizedPlay id id u w₀ t = u t := by
  have h := mem_Icc_generalizedPlay monotone_id monotone_id le_rfl continuous_id continuous_id
    hu w₀ ht
  exact le_antisymm h.2 h.1

theorem preisachPlayState_of_nonpos {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    (L₀ : PreisachInterface) {t r : ℝ} (ht : 0 ≤ t) (hr : r ≤ 0) :
    preisachPlayState u L₀ t r = u t := by
  simp only [preisachPlayState, hr, ↓reduceIte]
  exact generalizedPlay_id_id_eq hu (L₀.mid 0) ht

/-- For strictly positive `r`, `preisachPlayState u L₀ t r` equals the generalized play operator
with symmetric deadzone half-width `r`. -/
theorem preisachPlayState_of_pos (u : ℝ → ℝ) (L₀ : PreisachInterface) {t r : ℝ} (hr : 0 < r) :
    preisachPlayState u L₀ t r =
      generalizedPlay (fun x ↦ x - r) (fun x ↦ x + r) u (L₀.mid r) t := by
  simp only [preisachPlayState, not_le.mpr hr, ↓reduceIte]

private lemma playClamp_radius_add_mono {r₁ r₂ x w₁ w₂ : ℝ} (hr : r₁ ≤ r₂)
    (hw : w₁ + r₁ ≤ w₂ + r₂) :
    playClamp (fun y ↦ y - r₁) (fun y ↦ y + r₁) x w₁ + r₁ ≤
      playClamp (fun y ↦ y - r₂) (fun y ↦ y + r₂) x w₂ + r₂ := by
  rw [playClamp_apply, playClamp_apply]
  suffices h : min (x + r₁) (max (x - r₁) w₁) + r₁ - r₂ ≤ min (x + r₂) (max (x - r₂) w₂) by
    linarith
  have hl := min_le_left (x + r₁) (max (x - r₁) w₁)
  have hr_m := min_le_right (x + r₁) (max (x - r₁) w₁)
  refine le_min (by linarith) ?_
  rcases le_total (x - r₁) w₁ with h1 | h1
  · rw [max_eq_right h1] at hr_m ⊢
    linarith [le_max_right (x - r₂) w₂]
  · rw [max_eq_left h1] at hr_m ⊢
    linarith [le_max_left (x - r₂) w₂]

private lemma playClamp_radius_sub_mono {r₁ r₂ x w₁ w₂ : ℝ} (hr : r₁ ≤ r₂)
    (hw : w₂ - r₂ ≤ w₁ - r₁) :
    playClamp (fun y ↦ y - r₂) (fun y ↦ y + r₂) x w₂ - r₂ ≤
      playClamp (fun y ↦ y - r₁) (fun y ↦ y + r₁) x w₁ - r₁ := by
  rw [playClamp_apply, playClamp_apply]
  suffices h : min (x + r₂) (max (x - r₂) w₂) - r₂ + r₁ ≤ min (x + r₁) (max (x - r₁) w₁) by
    linarith
  have hl := min_le_left (x + r₂) (max (x - r₂) w₂)
  have hr_m := min_le_right (x + r₂) (max (x - r₂) w₂)
  refine le_min (by linarith) ?_
  rcases le_total (x - r₂) w₂ with h2 | h2
  · rw [max_eq_right h2] at hr_m ⊢
    linarith [le_max_right (x - r₁) w₁]
  · rw [max_eq_left h2] at hr_m ⊢
    linarith [le_max_left (x - r₁) w₁]

private lemma generalizedPlay_radius_add_mono {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) {w₁₀ w₂₀ : ℝ} (hw₀ : w₁₀ + r₁ ≤ w₂₀ + r₂)
    {t : ℝ} (ht : 0 ≤ t) :
    generalizedPlay (fun y ↦ y - r₁) (fun y ↦ y + r₁) u w₁₀ t + r₁ ≤
      generalizedPlay (fun y ↦ y - r₂) (fun y ↦ y + r₂) u w₂₀ t + r₂ := by
  have hr₂ : 0 ≤ r₂ := le_trans hr₁ hr
  have hnodes : ∀ n k : ℕ,
      playDyadicNodes (fun y ↦ y - r₁) (fun y ↦ y + r₁) u w₁₀ n k + r₁ ≤
        playDyadicNodes (fun y ↦ y - r₂) (fun y ↦ y + r₂) u w₂₀ n k + r₂ := by
    intro n k
    induction k with
    | zero =>
      rw [playDyadicNodes_zero, playDyadicNodes_zero]
      exact playClamp_radius_add_mono hr hw₀
    | succ k ih =>
      rw [playDyadicNodes_succ, playDyadicNodes_succ]
      exact playClamp_radius_add_mono hr ih
  have hdyad : ∀ n : ℕ,
      playDyadic (fun y ↦ y - r₁) (fun y ↦ y + r₁) u w₁₀ n t + r₁ ≤
        playDyadic (fun y ↦ y - r₂) (fun y ↦ y + r₂) u w₂₀ n t + r₂ := by
    intro n
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [playDyadic_of_nonpos _ _ _ _ n ht0, playDyadic_of_nonpos _ _ _ _ n ht0]
      exact hnodes n 0
    · simp only [playDyadic_def, not_le.mpr ht0, ↓reduceIte]
      exact playClamp_radius_add_mono hr (hnodes n _)
  have h1 : Tendsto (fun n ↦ playDyadic (fun y ↦ y - r₁) (fun y ↦ y + r₁) u w₁₀ n t + r₁)
      atTop (𝓝 (generalizedPlay (fun y ↦ y - r₁) (fun y ↦ y + r₁) u w₁₀ t + r₁)) :=
    ((tendstoUniformlyOn_playDyadic_of_continuousOn_Ici (fun _ _ h ↦ sub_le_sub_right h r₁)
      (monotone_add_right' r₁) (fun x ↦ by linarith) (continuous_sub_right' r₁)
      (continuous_add_right' r₁) w₁₀ t hu).tendsto_at ⟨ht, le_rfl⟩).add
      tendsto_const_nhds
  have h2 : Tendsto (fun n ↦ playDyadic (fun y ↦ y - r₂) (fun y ↦ y + r₂) u w₂₀ n t + r₂)
      atTop (𝓝 (generalizedPlay (fun y ↦ y - r₂) (fun y ↦ y + r₂) u w₂₀ t + r₂)) :=
    ((tendstoUniformlyOn_playDyadic_of_continuousOn_Ici (fun _ _ h ↦ sub_le_sub_right h r₂)
      (monotone_add_right' r₂) (fun x ↦ by linarith) (continuous_sub_right' r₂)
      (continuous_add_right' r₂) w₂₀ t hu).tendsto_at ⟨ht, le_rfl⟩).add
      tendsto_const_nhds
  exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall hdyad)

private lemma generalizedPlay_radius_sub_mono {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) {w₁₀ w₂₀ : ℝ} (hw₀ : w₂₀ - r₂ ≤ w₁₀ - r₁)
    {t : ℝ} (ht : 0 ≤ t) :
    generalizedPlay (fun y ↦ y - r₂) (fun y ↦ y + r₂) u w₂₀ t - r₂ ≤
      generalizedPlay (fun y ↦ y - r₁) (fun y ↦ y + r₁) u w₁₀ t - r₁ := by
  have hr₂ : 0 ≤ r₂ := le_trans hr₁ hr
  have hnodes : ∀ n k : ℕ,
      playDyadicNodes (fun y ↦ y - r₂) (fun y ↦ y + r₂) u w₂₀ n k - r₂ ≤
        playDyadicNodes (fun y ↦ y - r₁) (fun y ↦ y + r₁) u w₁₀ n k - r₁ := by
    intro n k
    induction k with
    | zero =>
      rw [playDyadicNodes_zero, playDyadicNodes_zero]
      exact playClamp_radius_sub_mono hr hw₀
    | succ k ih =>
      rw [playDyadicNodes_succ, playDyadicNodes_succ]
      exact playClamp_radius_sub_mono hr ih
  have hdyad : ∀ n : ℕ,
      playDyadic (fun y ↦ y - r₂) (fun y ↦ y + r₂) u w₂₀ n t - r₂ ≤
        playDyadic (fun y ↦ y - r₁) (fun y ↦ y + r₁) u w₁₀ n t - r₁ := by
    intro n
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [playDyadic_of_nonpos _ _ _ _ n ht0, playDyadic_of_nonpos _ _ _ _ n ht0]
      exact hnodes n 0
    · simp only [playDyadic_def, not_le.mpr ht0, ↓reduceIte]
      exact playClamp_radius_sub_mono hr (hnodes n _)
  have h1 : Tendsto (fun n ↦ playDyadic (fun y ↦ y - r₂) (fun y ↦ y + r₂) u w₂₀ n t - r₂)
      atTop (𝓝 (generalizedPlay (fun y ↦ y - r₂) (fun y ↦ y + r₂) u w₂₀ t - r₂)) :=
    ((tendstoUniformlyOn_playDyadic_of_continuousOn_Ici (fun _ _ h ↦ sub_le_sub_right h r₂)
      (monotone_add_right' r₂) (fun x ↦ by linarith) (continuous_sub_right' r₂)
      (continuous_add_right' r₂) w₂₀ t hu).tendsto_at ⟨ht, le_rfl⟩).sub
      tendsto_const_nhds
  have h2 : Tendsto (fun n ↦ playDyadic (fun y ↦ y - r₁) (fun y ↦ y + r₁) u w₁₀ n t - r₁)
      atTop (𝓝 (generalizedPlay (fun y ↦ y - r₁) (fun y ↦ y + r₁) u w₁₀ t - r₁)) :=
    ((tendstoUniformlyOn_playDyadic_of_continuousOn_Ici (fun _ _ h ↦ sub_le_sub_right h r₁)
      (monotone_add_right' r₁) (fun x ↦ by linarith) (continuous_sub_right' r₁)
      (continuous_add_right' r₁) w₁₀ t hu).tendsto_at ⟨ht, le_rfl⟩).sub
      tendsto_const_nhds
  exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall hdyad)

private lemma lipschitzOn_preisachPlayState {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    (L₀ : PreisachInterface) {t : ℝ} (ht : 0 ≤ t) :
    LipschitzOnWith 1 (preisachPlayState u L₀ t) (Ici 0) := by
  refine LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ ↦ ?_
  have hpair : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      |preisachPlayState u L₀ t a - preisachPlayState u L₀ t b| ≤ b - a := by
    intro a b ha hab
    have hadd : preisachPlayState u L₀ t a + a ≤ preisachPlayState u L₀ t b + b := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [preisachPlayState_of_nonpos hu L₀ ht le_rfl, add_zero]
        rcases eq_or_lt_of_le hab with rfl | hb_pos
        · rw [preisachPlayState_of_nonpos hu L₀ ht le_rfl, add_zero]
        · simp only [preisachPlayState, not_le.mpr hb_pos, ↓reduceIte]
          have hmem := mem_Icc_generalizedPlay (fun _ _ h ↦ sub_le_sub_right h b)
            (monotone_add_right' b) (fun x ↦ by linarith)
            (continuous_sub_right' b) (continuous_add_right' b) hu
            (L₀.mid b) ht
          linarith [hmem.1]
      · have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
        simp only [preisachPlayState, not_le.mpr ha_pos, not_le.mpr hb_pos, ↓reduceIte]
        exact generalizedPlay_radius_add_mono ha hab hu
          (L₀.add_mono ha (le_trans ha hab) hab) ht
    have hsub : preisachPlayState u L₀ t b - b ≤ preisachPlayState u L₀ t a - a := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [preisachPlayState_of_nonpos hu L₀ ht le_rfl, sub_zero]
        rcases eq_or_lt_of_le hab with rfl | hb_pos
        · rw [preisachPlayState_of_nonpos hu L₀ ht le_rfl, sub_zero]
        · simp only [preisachPlayState, not_le.mpr hb_pos, ↓reduceIte]
          have hmem := mem_Icc_generalizedPlay (fun _ _ h ↦ sub_le_sub_right h b)
            (monotone_add_right' b) (fun x ↦ by linarith)
            (continuous_sub_right' b) (continuous_add_right' b) hu
            (L₀.mid b) ht
          linarith [hmem.2]
      · have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
        simp only [preisachPlayState, not_le.mpr ha_pos, not_le.mpr hb_pos, ↓reduceIte]
        exact generalizedPlay_radius_sub_mono ha hab hu
          (L₀.sub_anti ha (le_trans ha hab) hab) ht
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total r₁ r₂ with hle | hge
  · rw [abs_sub_comm r₁ r₂, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hpair r₁ r₂ hr₁ hle
  · rw [abs_sub_comm (preisachPlayState u L₀ t r₁) _, abs_of_nonneg (sub_nonneg.mpr hge)]
    exact hpair r₂ r₁ hr₂ hge

/-- Evolved **Preisach staircase interface** at time `t ≥ 0` induced by a continuous input `u` on
`[0, ∞)` starting from `L₀`. -/
noncomputable def preisachInterfaceAt (u : ℝ → ℝ) (L₀ : PreisachInterface) (t : ℝ) :
    PreisachInterface := by
  classical
  exact if h : ContinuousOn u (Ici 0) ∧ 0 ≤ t then
    PreisachInterface.ofLipschitzOn (preisachPlayState u L₀ t)
      (lipschitzOn_preisachPlayState h.1 L₀ h.2)
  else L₀

/-- On `[0, ∞)`, `(preisachInterfaceAt u L₀ t).mid` agrees with `preisachPlayState u L₀ t`. -/
@[simp]
theorem preisachInterfaceAt_mid {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) (L₀ : PreisachInterface)
    {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (preisachInterfaceAt u L₀ t).mid r = preisachPlayState u L₀ t r := by
  classical
  simp [preisachInterfaceAt, hu, ht, hr]

/-- For `0 ≤ t` and `0 < r`, `(preisachInterfaceAt u L₀ t).mid r` equals the generalized play
operator with symmetric deadzone half-width `r`. -/
theorem preisachInterfaceAt_mid_of_pos {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    (L₀ : PreisachInterface) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) :
    (preisachInterfaceAt u L₀ t).mid r =
      generalizedPlay (fun x ↦ x - r) (fun x ↦ x + r) u (L₀.mid r) t := by
  rw [preisachInterfaceAt_mid hu L₀ ht hr.le, preisachPlayState_of_pos u L₀ hr]

/-- At the diagonal `r = 0`, `(preisachInterfaceAt u L₀ t).mid 0 = u t`. -/
theorem preisachInterfaceAt_mid_zero {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    (L₀ : PreisachInterface) {t : ℝ} (ht : 0 ≤ t) :
    (preisachInterfaceAt u L₀ t).mid 0 = u t := by
  rw [preisachInterfaceAt_mid hu L₀ ht le_rfl, preisachPlayState_of_nonpos hu L₀ ht le_rfl]

/-- If `L₀.mid 0 = u 0`, then `preisachInterfaceAt u L₀ 0 = L₀`. -/
theorem preisachInterfaceAt_zero_of_eq {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    {L₀ : PreisachInterface} (h0 : L₀.mid 0 = u 0) :
    preisachInterfaceAt u L₀ 0 = L₀ := by
  refine PreisachInterface.ext_of_Ici fun r hr ↦ ?_
  rw [preisachInterfaceAt_mid hu L₀ le_rfl hr]
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [preisachPlayState_of_nonpos hu L₀ le_rfl le_rfl, h0]
  · simp only [preisachPlayState, not_le.mpr hr_pos, ↓reduceIte]
    exact generalizedPlay_zero_eq_of_mem_Icc (h0 ▸ L₀.mem_Icc_mid_zero hr)

/-- **Semigroup shift law** for `preisachInterfaceAt`. -/
theorem preisachInterfaceAt_add {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) (L₀ : PreisachInterface)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    preisachInterfaceAt u L₀ (t₁ + t₂) =
      preisachInterfaceAt (fun s ↦ u (t₁ + s)) (preisachInterfaceAt u L₀ t₁) t₂ := by
  have hu' : ContinuousOn (fun s ↦ u (t₁ + s)) (Ici 0) :=
    hu.comp (continuousOn_const.add continuousOn_id) fun _ hs ↦ add_nonneg ht₁ hs
  refine PreisachInterface.ext_of_Ici fun r hr ↦ ?_
  rw [preisachInterfaceAt_mid hu L₀ (add_nonneg ht₁ ht₂) hr,
    preisachInterfaceAt_mid hu' (preisachInterfaceAt u L₀ t₁) ht₂ hr]
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [preisachPlayState_of_nonpos hu L₀ (add_nonneg ht₁ ht₂) le_rfl,
      preisachPlayState_of_nonpos hu' (preisachInterfaceAt u L₀ t₁) ht₂ le_rfl]
  · have hmid : (preisachInterfaceAt u L₀ t₁).mid r =
        generalizedPlay (fun x ↦ x - r) (fun x ↦ x + r) u (L₀.mid r) t₁ := by
      rw [preisachInterfaceAt_mid hu L₀ ht₁ hr]
      simp [preisachPlayState, not_le.mpr hr_pos]
    simp only [preisachPlayState, not_le.mpr hr_pos, ↓reduceIte, hmid]
    exact generalizedPlay_add (fun _ _ h ↦ sub_le_sub_right h r)
      (monotone_add_right' r) (fun x ↦ by linarith)
      (continuous_sub_right' r) (continuous_add_right' r) hu
      (L₀.mid r) ht₁ ht₂

private lemma generalizedPlay_radius_neg {r : ℝ} (hr : 0 ≤ r) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ici 0)) (w₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    generalizedPlay (fun x ↦ x - r) (fun x ↦ x + r) (-u) (-w₀) t =
      -generalizedPlay (fun x ↦ x - r) (fun x ↦ x + r) u w₀ t := by
  have hclamp : ∀ x w : ℝ,
      playClamp (fun y ↦ y - r) (fun y ↦ y + r) (-x) (-w) =
        -playClamp (fun y ↦ y - r) (fun y ↦ y + r) x w := by
    intro x w
    simp only [playClamp_apply]
    by_cases h1 : w ≤ x - r
    · have ha : max (x - r) w = x - r := max_eq_left h1
      have hb : min (x + r) (x - r) = x - r := min_eq_right (by linarith)
      have hc : max (-x - r) (-w) = -w := max_eq_right (by linarith)
      have hd : min (-x + r) (-w) = -x + r := min_eq_left (by linarith)
      rw [ha, hb, hc, hd]; ring
    · have h1gt : x - r < w := lt_of_not_ge h1
      by_cases h2 : x + r ≤ w
      · have ha : max (x - r) w = w := max_eq_right h1gt.le
        have hb : min (x + r) w = x + r := min_eq_left h2
        have hc : max (-x - r) (-w) = -x - r := max_eq_left (by linarith)
        have hd : min (-x + r) (-x - r) = -x - r := min_eq_right (by linarith)
        rw [ha, hb, hc, hd]; ring
      · have h2lt : w < x + r := lt_of_not_ge h2
        have ha : max (x - r) w = w := max_eq_right h1gt.le
        have hb : min (x + r) w = w := min_eq_right h2lt.le
        have hc : max (-x - r) (-w) = -w := max_eq_right (by linarith)
        have hd : min (-x + r) (-w) = -w := min_eq_right (by linarith)
        rw [ha, hb, hc, hd]
  have hnodes : ∀ n k : ℕ,
      playDyadicNodes (fun y ↦ y - r) (fun y ↦ y + r) (-u) (-w₀) n k =
        -playDyadicNodes (fun y ↦ y - r) (fun y ↦ y + r) u w₀ n k := by
    intro n k
    induction k with
    | zero => simp only [playDyadicNodes_zero]; exact hclamp _ _
    | succ k ih => simp only [playDyadicNodes_succ, ih]; exact hclamp _ _
  have hinterp : ∀ n : ℕ, dyadicInterp (-u) n t = -dyadicInterp u n t := by
    intro n
    rcases le_or_gt t 0 with ht0 | ht0
    · simp [dyadicInterp_of_nonpos _ n ht0]
    · simp only [dyadicInterp_def, not_le.mpr ht0, ↓reduceIte, Pi.neg_apply]
      ring
  have hdyad : ∀ n : ℕ,
      playDyadic (fun y ↦ y - r) (fun y ↦ y + r) (-u) (-w₀) n t =
        -playDyadic (fun y ↦ y - r) (fun y ↦ y + r) u w₀ n t := by
    intro n
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [playDyadic_of_nonpos _ _ _ _ n ht0, playDyadic_of_nonpos _ _ _ _ n ht0]
      exact hnodes n 0
    · simp only [playDyadic_def, not_le.mpr ht0, ↓reduceIte, hinterp, hnodes]
      exact hclamp _ _
  have h1 : Tendsto (fun n ↦ playDyadic (fun y ↦ y - r) (fun y ↦ y + r) u w₀ n t)
      atTop (𝓝 (generalizedPlay (fun y ↦ y - r) (fun y ↦ y + r) u w₀ t)) :=
    (tendstoUniformlyOn_playDyadic_of_continuousOn_Ici (fun _ _ h ↦ sub_le_sub_right h r)
      (monotone_add_right' r) (fun x ↦ by linarith) (continuous_sub_right' r)
      (continuous_add_right' r) w₀ t hu).tendsto_at ⟨ht, le_rfl⟩
  have h2 : Tendsto (fun n ↦ playDyadic (fun y ↦ y - r) (fun y ↦ y + r) (-u) (-w₀) n t)
      atTop (𝓝 (generalizedPlay (fun y ↦ y - r) (fun y ↦ y + r) (-u) (-w₀) t)) :=
    (tendstoUniformlyOn_playDyadic_of_continuousOn_Ici (fun _ _ h ↦ sub_le_sub_right h r)
      (monotone_add_right' r) (fun x ↦ by linarith) (continuous_sub_right' r)
      (continuous_add_right' r) (-w₀) t hu.neg).tendsto_at ⟨ht, le_rfl⟩
  exact tendsto_nhds_unique (h2.congr hdyad) h1.neg

/-- Negation duality for `preisachInterfaceAt`. -/
theorem preisachInterfaceAt_neg {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    (L₀ : PreisachInterface) {t : ℝ} (ht : 0 ≤ t) :
    preisachInterfaceAt (-u) L₀.neg t = (preisachInterfaceAt u L₀ t).neg := by
  refine PreisachInterface.ext_of_Ici fun r hr ↦ ?_
  rw [preisachInterfaceAt_mid hu.neg L₀.neg ht hr, PreisachInterface.neg_mid,
    preisachInterfaceAt_mid hu L₀ ht hr]
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [preisachPlayState_of_nonpos hu.neg L₀.neg ht le_rfl,
      preisachPlayState_of_nonpos hu L₀ ht le_rfl, Pi.neg_apply]
  · simp only [preisachPlayState, not_le.mpr hr_pos, ↓reduceIte, PreisachInterface.neg_mid]
    exact generalizedPlay_radius_neg hr hu (L₀.mid r) ht

end InterfaceEvolution

/-! ### 4. Play-interface equivalence, Preisach operator, and hysteresis properties -/

section PreisachOperatorSection

private lemma mem_closed_of_mem_closure_of_continuousOn' {u : ℝ → ℝ} {A C : Set ℝ} {x : ℝ}
    (hu : ContinuousOn u (Ici 0)) (hx0 : 0 ≤ x) (hx : x ∈ closure A) (hA : A ⊆ Ici 0)
    (hC : IsClosed C) (hmap : ∀ r ∈ A, u r ∈ C) : u x ∈ C := by
  have hcont : ContinuousWithinAt u A x := (hu x hx0).mono hA
  refine (hC.closure_subset_iff.mpr ?_) (hcont.mem_closure_image hx)
  rintro _ ⟨r, hr, rfl⟩
  exact hmap r hr

/-- Strictly below the evolved midpoint interface `(preisachInterfaceAt u L₀ t).mid ((α - β)/2)`,
the counterclockwise relay `relayCCW α β u (preisachInitState L₀ α β) t` equals `1`. -/
theorem relayCCW_eq_one_of_lt_generalizedPlay {α β : ℝ} (hβα : β < α)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) (L₀ : PreisachInterface)
    {t : ℝ} (ht : 0 ≤ t)
    (hlt : (α + β) / 2 < (preisachInterfaceAt u L₀ t).mid ((α - β) / 2)) :
    relayCCW α β u (preisachInitState L₀ α β) t = 1 := by
  set r : ℝ := (α - β) / 2
  set m : ℝ := (α + β) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hβα)
  have hmα : m + r = α := by dsimp [m, r]; ring
  have hmβ : m - r = β := by dsimp [m, r]; ring
  have hmid : (preisachInterfaceAt u L₀ t).mid r =
      generalizedPlay (fun x ↦ x - r) (fun x ↦ x + r) u (L₀.mid r) t := by
    rw [preisachInterfaceAt_mid hu L₀ ht hr.le]
    simp [preisachPlayState, not_le.mpr hr]
  rw [hmid] at hlt
  by_cases hgt : α < u t
  · exact relayCCW_of_gt hgt
  · by_cases hltβ : u t < β
    · have hmem := mem_Icc_generalizedPlay (fun _ _ h ↦ sub_le_sub_right h r)
        (monotone_add_right' r) (fun x ↦ by linarith)
        (continuous_sub_right' r) (continuous_add_right' r) hu
        (L₀.mid r) ht
      exfalso; linarith [hmem.2]
    · by_cases hne : (relaySwitchSet α β u t).Nonempty
      · rw [relayCCW_of_mem_Icc_nonempty hgt hltβ hne]
        set S := relaySwitchSet α β u t
        have hbdd : BddAbove S := ⟨t, fun _ hs ↦ (mem_relaySwitchSet.mp hs).1.2⟩
        set sStar := sSup S
        have hs0 : 0 ≤ sStar :=
          le_trans (mem_relaySwitchSet.mp hne.some_mem).1.1 (le_csSup hbdd hne.some_mem)
        have hst : sStar ≤ t := csSup_le hne fun _ hs ↦ (mem_relaySwitchSet.mp hs).1.2
        by_cases hαs : α ≤ u sStar
        · simp [hαs]
        · exfalso
          have hu_cl : u sStar ∈ Ici α ∪ Iic β :=
            mem_closed_of_mem_closure_of_continuousOn' hu hs0 (csSup_mem_closure hne hbdd)
              (fun _ hs ↦ (mem_relaySwitchSet.mp hs).1.1) (isClosed_Ici.union isClosed_Iic)
              fun _ hs ↦ (mem_relaySwitchSet.mp hs).2.elim
                (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.le)
          have hu_le_β : u sStar ≤ β := hu_cl.elim (fun h ↦ (hαs h).elim) id
          have hmem_sStar := mem_Icc_generalizedPlay (fun _ _ h ↦ sub_le_sub_right h r)
            (monotone_add_right' r) (fun x ↦ by linarith)
            (continuous_sub_right' r) (continuous_add_right' r) hu
            (L₀.mid r) hs0
          have hw_le_m :
              generalizedPlay (fun x ↦ x - r) (fun x ↦ x + r) u (L₀.mid r) sStar ≤ m := by
            linarith [hmem_sStar.2]
          let c : ℝ → ℝ := fun τ ↦ max (u (sStar + min τ (t - sStar))) β
          have hc_cont : ContinuousOn c (Ici 0) := by
            refine ContinuousOn.sup (hu.comp ?_ ?_) continuousOn_const
            · exact continuousOn_const.add (continuousOn_id.inf continuousOn_const)
            · intro τ hτ; exact add_nonneg hs0 (le_min hτ (sub_nonneg.mpr hst))
          have hτ : 0 ≤ t - sStar := sub_nonneg.mpr hst
          have hc_mem : ∀ τ ∈ Icc 0 (t - sStar), m ∈ Icc (c τ - r) (c τ + r) := by
            intro τ hτ_mem
            have hmin_eq : min τ (t - sStar) = τ := min_eq_left hτ_mem.2
            have hc_lo : β ≤ c τ := le_max_right _ _
            have hc_hi : c τ ≤ α := by
              refine max_le ?_ hβα.le
              rw [hmin_eq]
              rcases eq_or_lt_of_le hτ_mem.1 with h0 | hpos
              · rw [← h0, add_zero]; exact hu_le_β.trans hβα.le
              · by_contra hgtα
                push Not at hgtα
                have hmemS : sStar + τ ∈ S :=
                  mem_relaySwitchSet.mpr
                    ⟨⟨add_nonneg hs0 hτ_mem.1, by linarith [hτ_mem.2]⟩, Or.inl hgtα⟩
                linarith [le_csSup hbdd hmemS]
            exact ⟨by linarith, by linarith⟩
          have hc_const :
              generalizedPlay (fun x ↦ x - r) (fun x ↦ x + r) c m (t - sStar) = m :=
            generalizedPlay_eq_of_mem_Icc (fun _ _ h ↦ sub_le_sub_right h r)
              (monotone_add_right' r) (fun x ↦ by linarith)
              (continuous_sub_right' r) (continuous_add_right' r)
              hc_cont hτ hc_mem
          have hu' : ContinuousOn (fun τ ↦ u (sStar + τ)) (Ici 0) :=
            hu.comp (continuousOn_const.add continuousOn_id) fun _ h ↦ add_nonneg hs0 h
          have hadd := generalizedPlay_add (fun _ _ h ↦ sub_le_sub_right h r)
            (monotone_add_right' r) (fun x ↦ by linarith)
            (continuous_sub_right' r) (continuous_add_right' r) hu
            (L₀.mid r) hs0 hτ
          rw [add_sub_cancel] at hadd
          have hmono := generalizedPlay_mono (fun _ _ h ↦ sub_le_sub_right h r)
            (monotone_add_right' r) (fun x ↦ by linarith)
            (continuous_sub_right' r) (continuous_add_right' r)
            (fun _ _ h ↦ sub_le_sub_right h r) (monotone_add_right' r)
            (fun x ↦ by linarith) (continuous_sub_right' r)
            (continuous_add_right' r) le_rfl le_rfl hu' hc_cont hw_le_m hτ
            fun τ hτ_mem ↦ by
              dsimp only [c]; rw [min_eq_left hτ_mem.2]; exact le_max_left _ _
          linarith
      · rw [relayCCW_of_mem_Icc_empty hgt hltβ hne]
        by_cases hm_lt : m < L₀.mid r
        · exact preisachInitState_of_lt hβα hm_lt
        · have hle_m : L₀.mid r ≤ m := le_of_not_gt hm_lt
          have hno : ∀ s ∈ Icc 0 t, m ∈ Icc (u s - r) (u s + r) := fun s hs ↦ by
            have h1 : ¬ α < u s := fun h ↦ hne ⟨s, mem_relaySwitchSet.mpr ⟨hs, Or.inl h⟩⟩
            have h2 : ¬ u s < β := fun h ↦ hne ⟨s, mem_relaySwitchSet.mpr ⟨hs, Or.inr h⟩⟩
            exact ⟨by linarith, by linarith⟩
          have hconst := generalizedPlay_eq_of_mem_Icc (fun _ _ h ↦ sub_le_sub_right h r)
            (monotone_add_right' r) (fun x ↦ by linarith)
            (continuous_sub_right' r) (continuous_add_right' r) hu ht hno
          have hmono := generalizedPlay_mono (fun _ _ h ↦ sub_le_sub_right h r)
            (monotone_add_right' r) (fun x ↦ by linarith)
            (continuous_sub_right' r) (continuous_add_right' r)
            (fun _ _ h ↦ sub_le_sub_right h r) (monotone_add_right' r)
            (fun x ↦ by linarith) (continuous_sub_right' r)
            (continuous_add_right' r) le_rfl le_rfl hu hu hle_m ht fun _ _ ↦ le_rfl
          exfalso; linarith

private lemma relayCCW_eq_of_switch {α β : ℝ} {u : ℝ → ℝ} {t : ℝ}
    (h : (relaySwitchSet α β u t).Nonempty ∨ α < u t ∨ u t < β) (r₁ r₂ : ℝ) :
    relayCCW α β u r₁ t = relayCCW α β u r₂ t := by
  by_cases hgt : α < u t
  · rw [relayCCW_of_gt hgt, relayCCW_of_gt hgt]
  · by_cases hlt : u t < β
    · rw [relayCCW_of_not_gt_of_lt hgt hlt, relayCCW_of_not_gt_of_lt hgt hlt]
    · have hne : (relaySwitchSet α β u t).Nonempty := h.resolve_right (not_or.mpr ⟨hgt, hlt⟩)
      rw [relayCCW_of_mem_Icc_nonempty hgt hlt hne, relayCCW_of_mem_Icc_nonempty hgt hlt hne]

/-- Strictly above the evolved midpoint interface `(preisachInterfaceAt u L₀ t).mid ((α - β)/2)`,
the counterclockwise relay `relayCCW α β u (preisachInitState L₀ α β) t` equals `-1`. -/
theorem relayCCW_eq_neg_one_of_generalizedPlay_lt {α β : ℝ} (hβα : β < α)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) (L₀ : PreisachInterface)
    {t : ℝ} (ht : 0 ≤ t)
    (hlt : (preisachInterfaceAt u L₀ t).mid ((α - β) / 2) < (α + β) / 2) :
    relayCCW α β u (preisachInitState L₀ α β) t = -1 := by
  set r : ℝ := (α - β) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hβα)
  have hr' : ((-β) - (-α)) / 2 = r := by dsimp [r]; ring
  have hm' : ((-β) + (-α)) / 2 < (preisachInterfaceAt (-u) L₀.neg t).mid (((-β) - (-α)) / 2) := by
    rw [hr', preisachInterfaceAt_neg hu L₀ ht, PreisachInterface.neg_mid]
    linarith
  have hccw := relayCCW_eq_one_of_lt_generalizedPlay (neg_lt_neg hβα) hu.neg L₀.neg ht hm'
  have hneg := relayCCW_neg hβα hu (-preisachInitState L₀.neg (-β) (-α)) t
  rw [neg_neg] at hneg
  have h1 : relayCCW α β u (-preisachInitState L₀.neg (-β) (-α)) t = -1 := by linarith
  by_cases hne : (α + β) / 2 = L₀.mid r
  · have hsw : (relaySwitchSet α β u t).Nonempty := by
      by_contra hempty
      have hno : ∀ s ∈ Icc 0 t, L₀.mid r ∈ Icc (u s - r) (u s + r) := fun s hs ↦ by
        have ha : ¬ α < u s := fun h ↦ hempty ⟨s, mem_relaySwitchSet.mpr ⟨hs, Or.inl h⟩⟩
        have hb : ¬ u s < β := fun h ↦ hempty ⟨s, mem_relaySwitchSet.mpr ⟨hs, Or.inr h⟩⟩
        have hma : α = (α + β) / 2 + r := by dsimp [r]; ring
        have hmb : β = (α + β) / 2 - r := by dsimp [r]; ring
        exact ⟨by linarith, by linarith⟩
      have hmid : (preisachInterfaceAt u L₀ t).mid r = L₀.mid r := by
        rw [preisachInterfaceAt_mid hu L₀ ht hr.le]
        simp only [preisachPlayState, not_le.mpr hr, ↓reduceIte]
        exact generalizedPlay_eq_of_mem_Icc (fun _ _ h ↦ sub_le_sub_right h r)
          (monotone_add_right' r)
          (fun x ↦ by linarith) (continuous_sub_right' r)
          (continuous_add_right' r) hu ht hno
      linarith
    rw [relayCCW_eq_of_switch (Or.inl hsw) (preisachInitState L₀ α β)
      (-preisachInitState L₀.neg (-β) (-α)), h1]
  · rwa [preisachInitState_neg hβα hne, neg_neg] at h1

private noncomputable def preisachMidLinearEquiv : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun q := ((q.1 + q.2) / 2, (q.1 - q.2) / 2)
  map_add' p₁ p₂ := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp <;> ring

private noncomputable def preisachMidEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  preisachMidLinearEquiv.toContinuousLinearEquiv

private lemma preisachMidEquiv_apply (p : ℝ × ℝ) :
    preisachMidEquiv p = (p.1 + p.2, p.1 - p.2) := rfl

private lemma preisachMidEquiv_symm_apply (q : ℝ × ℝ) :
    preisachMidEquiv.symm q = ((q.1 + q.2) / 2, (q.1 - q.2) / 2) := rfl

/-- For every Preisach interface `L`, the dividing curve in `preisachPlane` where
`(α + β) / 2 = L.mid ((α - β) / 2)` has two-dimensional Lebesgue measure zero. -/
theorem volume_preisach_graph_eq_zero (L : PreisachInterface) :
    volume {p : ℝ × ℝ | p ∈ preisachPlane ∧ (p.1 + p.2) / 2 = L.mid ((p.1 - p.2) / 2)} = 0 := by
  let S₀ : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 = L.mid q.2}
  have hS₀_closed : IsClosed S₀ :=
    isClosed_eq continuous_fst (L.continuous.comp continuous_snd)
  have hS₀_vol : volume S₀ = 0 := by
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply_symm hS₀_closed.measurableSet]
    refine (lintegral_eq_zero_iff' ?_).mpr (Eventually.of_forall fun r ↦ ?_)
    · exact (measurable_measure_prodMk_right hS₀_closed.measurableSet).aemeasurable
    · have hpre : (fun x : ℝ ↦ (x, r)) ⁻¹' S₀ = {L.mid r} := by ext m; simp [S₀]
      change volume ((fun x : ℝ ↦ (x, r)) ⁻¹' S₀) = 0
      rw [hpre, Real.volume_singleton]
  have himg_vol : volume (preisachMidEquiv '' S₀) = 0 := by
    rw [Measure.addHaar_image_continuousLinearEquiv volume preisachMidEquiv S₀, hS₀_vol, mul_zero]
  refine measure_mono_null (fun p hp ↦ ?_) himg_vol
  refine ⟨preisachMidEquiv.symm p, ?_, preisachMidEquiv.apply_symm_apply p⟩
  simpa [S₀, preisachMidEquiv_symm_apply] using hp.2

/-- Static Preisach output `S_μ(L)` evaluated at a staircase interface `L`. -/
noncomputable def preisachStaticOutput (μ : ℝ × ℝ → ℝ) (L : PreisachInterface) : ℝ :=
  ∫ p in preisachPlane,
    μ p * if (p.1 + p.2) / 2 < L.mid ((p.1 - p.2) / 2) then (1 : ℝ) else -1

/-- Definitional expansion of `PaperLib.Hysteresis.preisachStaticOutput`. -/
theorem preisachStaticOutput_def (μ : ℝ × ℝ → ℝ) (L : PreisachInterface) :
    preisachStaticOutput μ L = ∫ p in preisachPlane,
      μ p * if (p.1 + p.2) / 2 < L.mid ((p.1 - p.2) / 2) then (1 : ℝ) else -1 := by rfl

/-- The scalar Preisach hysteresis operator `P_μ(u, L₀)(t)` integrating `μ(α, β)` weighted by the
counterclockwise relays `relayCCW α β u (preisachInitState L₀ α β) t` over `preisachPlane`. -/
noncomputable def preisachOperator (μ : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (L₀ : PreisachInterface)
    (t : ℝ) : ℝ :=
  ∫ p in preisachPlane, μ p * relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) t

/-- Definitional expansion of `PaperLib.Hysteresis.preisachOperator`. -/
theorem preisachOperator_def (μ : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (L₀ : PreisachInterface) (t : ℝ) :
    preisachOperator μ u L₀ t =
      ∫ p in preisachPlane, μ p * relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) t := by rfl

private lemma aestronglyMeasurable_sgnMid (L : PreisachInterface) :
    AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ if (p.1 + p.2) / 2 < L.mid ((p.1 - p.2) / 2) then (1 : ℝ) else -1)
      (volume.restrict preisachPlane) := by
  refine Measurable.aestronglyMeasurable ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt ((measurable_fst.add measurable_snd).div_const 2)
    (L.continuous.measurable.comp ((measurable_fst.sub measurable_snd).div_const 2))

/-- When `μ` is integrable on `preisachPlane`, the static Preisach integrand for any
`PreisachInterface` is integrable on `preisachPlane`. -/
theorem integrableOn_preisachStaticOutput {μ : ℝ × ℝ → ℝ} (hμ : IntegrableOn μ preisachPlane)
    (L : PreisachInterface) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      μ p * if (p.1 + p.2) / 2 < L.mid ((p.1 - p.2) / 2) then (1 : ℝ) else -1)
      preisachPlane := by
  refine Integrable.mono' hμ.norm (hμ.aestronglyMeasurable.mul (aestronglyMeasurable_sgnMid L)) ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  split_ifs <;> simp

/-- For continuous `u` on `[0, ∞)` and `t ≥ 0`, the counterclockwise relay at `(α, β)` agrees
almost everywhere on `preisachPlane` with the sign relative to `preisachInterfaceAt u L₀ t`. -/
theorem ae_relayCCW_eq_interfaceSgn {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    (L₀ : PreisachInterface) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ p ∂(volume.restrict preisachPlane),
      relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) t =
        if (p.1 + p.2) / 2 < (preisachInterfaceAt u L₀ t).mid ((p.1 - p.2) / 2)
        then (1 : ℝ) else -1 := by
  set L := preisachInterfaceAt u L₀ t
  have hnull : volume.restrict preisachPlane
      {p : ℝ × ℝ | p ∈ preisachPlane ∧ (p.1 + p.2) / 2 = L.mid ((p.1 - p.2) / 2)} = 0 :=
    le_antisymm ((Measure.restrict_le_self _).trans (volume_preisach_graph_eq_zero L).le) bot_le
  have hae_not : ∀ᵐ p ∂(volume.restrict preisachPlane),
      ¬ (p ∈ preisachPlane ∧ (p.1 + p.2) / 2 = L.mid ((p.1 - p.2) / 2)) :=
    ae_iff.mpr (by simpa using hnull)
  filter_upwards [ae_restrict_mem measurableSet_preisachPlane, hae_not] with p hp hne
  have hne' : (p.1 + p.2) / 2 ≠ L.mid ((p.1 - p.2) / 2) := fun heq ↦ hne ⟨hp, heq⟩
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    exact relayCCW_eq_one_of_lt_generalizedPlay (mem_preisachPlane.mp hp) hu L₀ ht hlt
  · simp only [not_lt.mpr hgt.le, ↓reduceIte]
    exact relayCCW_eq_neg_one_of_generalizedPlay_lt (mem_preisachPlane.mp hp) hu L₀ ht hgt

/-- When `μ` is integrable on `preisachPlane` and `u` is continuous on `[0, ∞)`, the dynamic
Preisach relay integrand is integrable on `preisachPlane` for every `t ≥ 0`. -/
theorem integrableOn_preisachOperator {μ : ℝ × ℝ → ℝ} (hμ : IntegrableOn μ preisachPlane)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) (L₀ : PreisachInterface) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      μ p * relayCCW p.1 p.2 u (preisachInitState L₀ p.1 p.2) t) preisachPlane := by
  refine (integrableOn_preisachStaticOutput hμ (preisachInterfaceAt u L₀ t)).congr_fun_ae ?_
  filter_upwards [ae_relayCCW_eq_interfaceSgn hu L₀ ht] with p hp
  rw [hp]

/-- Play-interface representation: for continuous `u` on `[0, ∞)` and `t ≥ 0`,
`preisachOperator μ u L₀ t` equals the integral of `μ` against the sign relative to
`preisachInterfaceAt u L₀ t`. -/
theorem preisachOperator_eq_interfaceIntegral (μ : ℝ × ℝ → ℝ)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) (L₀ : PreisachInterface) {t : ℝ} (ht : 0 ≤ t) :
    preisachOperator μ u L₀ t = ∫ p in preisachPlane, μ p *
      if (p.1 + p.2) / 2 < (preisachInterfaceAt u L₀ t).mid ((p.1 - p.2) / 2)
      then (1 : ℝ) else -1 := by
  rw [preisachOperator_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_relayCCW_eq_interfaceSgn hu L₀ ht] with p hp
  rw [hp]

/-- Equivalence between `preisachOperator` and `preisachStaticOutput` at the evolved interface. -/
theorem preisachOperator_eq_staticOutput (μ : ℝ × ℝ → ℝ) {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    (L₀ : PreisachInterface) {t : ℝ} (ht : 0 ≤ t) :
    preisachOperator μ u L₀ t = preisachStaticOutput μ (preisachInterfaceAt u L₀ t) :=
  preisachOperator_eq_interfaceIntegral μ hu L₀ ht

/-- Constant-input evaluation at `t = 0`: when `L.mid 0 = c`, `preisachOperator` at the constant
signal `c` and `t = 0` equals `preisachStaticOutput μ L`. -/
theorem preisachOperator_const_zero_eq_staticOutput (μ : ℝ × ℝ → ℝ) {L : PreisachInterface} {c : ℝ}
    (hc : L.mid 0 = c) :
    preisachOperator μ (fun _ ↦ c) L 0 = preisachStaticOutput μ L := by
  rw [preisachOperator_eq_staticOutput μ continuousOn_const L le_rfl,
    preisachInterfaceAt_zero_of_eq continuousOn_const hc]

private noncomputable def preisachSwapNegLinearEquiv : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (-p.2, -p.1)
  invFun q := (-q.2, -q.1)
  map_add' p₁ p₂ := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

private noncomputable def preisachSwapNegEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  preisachSwapNegLinearEquiv.toContinuousLinearEquiv

private lemma det_preisachSwapNegLinearEquiv :
    LinearMap.det (preisachSwapNegLinearEquiv : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = -1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, preisachSwapNegLinearEquiv]

private lemma image_preisachSwapNegEquiv :
    preisachSwapNegEquiv '' preisachPlane = preisachPlane := by
  ext q
  refine ⟨fun ⟨p, hp, hq⟩ ↦ ?_, fun hq ↦ ?_⟩
  · subst hq; simpa [mem_preisachPlane, preisachSwapNegEquiv, preisachSwapNegLinearEquiv] using hp
  · refine ⟨preisachSwapNegEquiv.symm q, ?_, preisachSwapNegEquiv.apply_symm_apply q⟩
    simpa [mem_preisachPlane, preisachSwapNegEquiv, preisachSwapNegLinearEquiv] using hq

/-- Input-reflection duality for `preisachOperator`. -/
theorem preisachOperator_neg {μ : ℝ × ℝ → ℝ}
    {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) (L₀ : PreisachInterface) {t : ℝ} (ht : 0 ≤ t) :
    preisachOperator (fun p ↦ μ (-p.2, -p.1)) (-u) L₀.neg t =
      -preisachOperator μ u L₀ t := by
  let L := preisachInterfaceAt u L₀ t
  have h1 : preisachOperator (fun p ↦ μ (-p.2, -p.1)) (-u) L₀.neg t =
      ∫ p in preisachPlane, μ (-p.2, -p.1) *
        if (p.1 + p.2) / 2 < L.neg.mid ((p.1 - p.2) / 2) then (1 : ℝ) else -1 := by
    rw [preisachOperator_eq_interfaceIntegral _ hu.neg L₀.neg ht, preisachInterfaceAt_neg hu L₀ ht]
  have h2 : preisachOperator μ u L₀ t =
      ∫ p in preisachPlane,
        μ p * if (p.1 + p.2) / 2 < L.mid ((p.1 - p.2) / 2) then (1 : ℝ) else -1 :=
    preisachOperator_eq_interfaceIntegral μ hu L₀ ht
  have hswap :
      (∫ q in preisachPlane,
        μ q * if (q.1 + q.2) / 2 < L.mid ((q.1 - q.2) / 2) then (1 : ℝ) else -1) =
      ∫ p in preisachPlane, μ (-p.2, -p.1) *
        if (-p.2 + -p.1) / 2 < L.mid ((-p.2 - -p.1) / 2) then (1 : ℝ) else -1 := by
    conv_lhs => rw [← image_preisachSwapNegEquiv]
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      measurableSet_preisachPlane
      (fun p _ ↦ preisachSwapNegEquiv.hasFDerivWithinAt) preisachSwapNegEquiv.injective.injOn]
    refine setIntegral_congr_fun measurableSet_preisachPlane fun p _ ↦ ?_
    change |(LinearMap.det (preisachSwapNegLinearEquiv : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)))| • _ = _
    rw [det_preisachSwapNegLinearEquiv, abs_neg, abs_one, one_smul]
    rfl
  rw [h1, h2, hswap, ← integral_neg]
  refine integral_congr_ae ?_
  have hnull : volume.restrict preisachPlane
      {p : ℝ × ℝ | p ∈ preisachPlane ∧ (p.1 + p.2) / 2 = L.neg.mid ((p.1 - p.2) / 2)} = 0 :=
    le_antisymm ((Measure.restrict_le_self _).trans (volume_preisach_graph_eq_zero L.neg).le)
      bot_le
  have hae_not : ∀ᵐ p ∂(volume.restrict preisachPlane),
      ¬ (p ∈ preisachPlane ∧ (p.1 + p.2) / 2 = L.neg.mid ((p.1 - p.2) / 2)) :=
    ae_iff.mpr (by simpa using hnull)
  filter_upwards [ae_restrict_mem measurableSet_preisachPlane, hae_not] with p hp hne
  have hne' : (p.1 + p.2) / 2 ≠ L.neg.mid ((p.1 - p.2) / 2) := fun heq ↦ hne ⟨hp, heq⟩
  have hr : (-p.2 - -p.1) / 2 = (p.1 - p.2) / 2 := by ring
  have hm : (-p.2 + -p.1) / 2 = -((p.1 + p.2) / 2) := by ring
  rw [PreisachInterface.neg_mid] at hne'
  rw [hr, hm, PreisachInterface.neg_mid]
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have hgt' : ¬ -((p.1 + p.2) / 2) < L.mid ((p.1 - p.2) / 2) := not_lt.mpr (by linarith)
    simp [hlt, hgt']
  · have hlt' : -((p.1 + p.2) / 2) < L.mid ((p.1 - p.2) / 2) := by linarith
    simp [not_lt.mpr hgt.le, hlt']

/-- Volterra causality of `preisachOperator`: inputs agreeing on `[0, τ]` produce equal outputs. -/
theorem preisachOperator_eq_of_eqOn (μ : ℝ × ℝ → ℝ) {u₁ u₂ : ℝ → ℝ} (L₀ : PreisachInterface)
    {τ t : ℝ} (heq : ∀ s ∈ Icc 0 τ, u₁ s = u₂ s) (ht : t ∈ Icc 0 τ) :
    preisachOperator μ u₁ L₀ t = preisachOperator μ u₂ L₀ t := by
  refine setIntegral_congr_fun measurableSet_preisachPlane fun p _ ↦ ?_
  rw [relayCCW_eq_of_eqOn heq ht]

/-- Rate independence of `preisachOperator`: commutes with every admissible time transformation. -/
theorem preisachOperator_comp_timeTransformation (μ : ℝ × ℝ → ℝ) (u : ℝ → ℝ)
    (L₀ : PreisachInterface) {φ : ℝ → ℝ} (hφ : IsTimeTransformation φ) {t : ℝ} (ht : 0 ≤ t) :
    preisachOperator μ (u ∘ φ) L₀ t = preisachOperator μ u L₀ (φ t) := by
  refine setIntegral_congr_fun measurableSet_preisachPlane fun p _ ↦ ?_
  rw [relayCCW_comp_timeTransformation p.1 p.2 u (preisachInitState L₀ p.1 p.2) hφ ht]

/-- `preisachOperator μ · L₀` is Volterra causal. -/
theorem isCausal_preisachOperator (μ : ℝ × ℝ → ℝ) (L₀ : PreisachInterface) :
    IsCausal (fun u ↦ preisachOperator μ u L₀) :=
  (isCausal_iff _).mpr fun _ _ _ _ _ _ heq _ ht ↦ preisachOperator_eq_of_eqOn μ L₀ heq ht

/-- `preisachOperator μ · L₀` is rate independent on continuous inputs on `[0, ∞)`. -/
theorem isRateIndependentContinuous_preisachOperator (μ : ℝ × ℝ → ℝ) (L₀ : PreisachInterface) :
    IsRateIndependentContinuous (fun u ↦ preisachOperator μ u L₀) :=
  (isRateIndependentContinuous_iff _).mpr fun u _ _ hφ _ ht ↦
    preisachOperator_comp_timeTransformation μ u L₀ hφ ht

/-- `preisachOperator μ · L₀` is rate independent on locally AC inputs on `[0, ∞)`. -/
theorem isRateIndependent_preisachOperator (μ : ℝ × ℝ → ℝ) (L₀ : PreisachInterface) :
    IsRateIndependent (fun u ↦ preisachOperator μ u L₀) :=
  (isRateIndependentContinuous_preisachOperator μ L₀).isRateIndependent

/-- `preisachOperator μ · L₀` is a hysteresis operator. -/
theorem isHysteresisOperator_preisachOperator (μ : ℝ × ℝ → ℝ) (L₀ : PreisachInterface) :
    IsHysteresisOperator (fun u ↦ preisachOperator μ u L₀) :=
  (isHysteresisOperator_iff _).mpr
    ⟨isCausal_preisachOperator μ L₀, isRateIndependent_preisachOperator μ L₀⟩

/-- For a `T`-periodic input on `[0, ∞)` (`T ≥ 0`), `preisachOperator μ u L₀` is `T`-periodic
for `t ≥ T`. -/
theorem preisachOperator_periodic_of_periodic (μ : ℝ × ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℝ} (hu : ∀ t ≥ 0, u (t + T) = u t) (L₀ : PreisachInterface) {t : ℝ} (ht : T ≤ t) :
    preisachOperator μ u L₀ (t + T) = preisachOperator μ u L₀ t := by
  refine setIntegral_congr_fun measurableSet_preisachPlane fun p _ ↦ ?_
  rw [relayCCW_periodic_of_periodic hT hu (preisachInitState L₀ p.1 p.2) ht]

/-- Uniform interface oscillation estimate on `[t₁, t₂] ⊆ [0, ∞)`:
`|(preisachInterfaceAt u L₀ t₂).mid r - (preisachInterfaceAt u L₀ t₁).mid r| ≤ D`
whenever `|u τ - u t₁| ≤ D` on `[t₁, t₂]`. -/
theorem abs_preisachInterfaceAt_mid_sub_le {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    (L₀ : PreisachInterface) {t₁ t₂ D : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hD : ∀ τ ∈ Icc t₁ t₂, |u τ - u t₁| ≤ D) {r : ℝ} (hr : 0 ≤ r) :
    |(preisachInterfaceAt u L₀ t₂).mid r - (preisachInterfaceAt u L₀ t₁).mid r| ≤ D := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [preisachInterfaceAt_mid_zero hu L₀ (le_trans ht₁ ht₁₂),
      preisachInterfaceAt_mid_zero hu L₀ ht₁]
    exact hD t₂ ⟨ht₁₂, le_rfl⟩
  · have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (hD t₁ ⟨le_rfl, ht₁₂⟩)
    have hτ : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht₁₂
    have ht₂_eq : t₂ = t₁ + (t₂ - t₁) := (add_sub_cancel t₁ t₂).symm
    have hu' : ContinuousOn (fun s ↦ u (t₁ + s)) (Ici 0) :=
      hu.comp (continuousOn_const.add continuousOn_id) fun _ h ↦ add_nonneg ht₁ h
    rw [ht₂_eq, preisachInterfaceAt_add hu L₀ ht₁ hτ,
      preisachInterfaceAt_mid hu' _ hτ hr,
      preisachInterfaceAt_mid hu L₀ ht₁ hr]
    simp only [preisachPlayState, not_le.mpr hr_pos, ↓reduceIte]
    set w₁ := generalizedPlay (fun x ↦ x - r) (fun x ↦ x + r) u (L₀.mid r) t₁
    have hw₁_mem : w₁ ∈ Icc (u t₁ - r) (u t₁ + r) :=
      mem_Icc_generalizedPlay (fun _ _ h ↦ sub_le_sub_right h r)
        (monotone_add_right' r)
        (fun x ↦ by linarith) (continuous_sub_right' r)
        (continuous_add_right' r) hu (L₀.mid r) ht₁
    have hconst : generalizedPlay (fun x ↦ x - r) (fun x ↦ x + r) (fun _ ↦ u t₁) w₁ (t₂ - t₁) =
        w₁ :=
      generalizedPlay_eq_of_mem_Icc (fun _ _ h ↦ sub_le_sub_right h r)
        (monotone_add_right' r)
        (fun x ↦ by linarith) (continuous_sub_right' r)
        (continuous_add_right' r) continuousOn_const hτ fun _ _ ↦ hw₁_mem
    have hlip_r : LipschitzWith 1 (fun x : ℝ ↦ x - r) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by simp [Real.dist_eq]
    have hlip_l : LipschitzWith 1 (fun x : ℝ ↦ x + r) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by simp [Real.dist_eq]
    have hstab := abs_generalizedPlay_sub_le_of_lipschitzWith
      (fun _ _ h ↦ sub_le_sub_right h r) (monotone_add_right' r)
      (fun x ↦ by linarith) hlip_r hlip_l hu' continuousOn_const w₁ w₁ le_rfl hτ hD0
      fun s hs ↦ hD (t₁ + s) ⟨le_add_of_nonneg_right hs.1, by linarith [hs.2]⟩
    have hw₁_eq : (preisachInterfaceAt u L₀ t₁).mid r = w₁ := by
      rw [preisachInterfaceAt_mid hu L₀ ht₁ hr]
      simp [w₁, preisachPlayState, not_le.mpr hr_pos]
    rw [hw₁_eq]
    rw [hconst, generalizedPlay_zero_eq_of_mem_Icc (by simpa using hw₁_mem : _),
      generalizedPlay_zero_eq_of_mem_Icc hw₁_mem, sub_self, abs_zero] at hstab
    simpa [max_eq_right hD0] using hstab

private lemma tendsto_preisachStaticOutput_of_pointwise {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {μ : ℝ × ℝ → ℝ} (hμ : IntegrableOn μ preisachPlane)
    {L : ι → PreisachInterface} {LBar : PreisachInterface}
    (hL : ∀ r ≥ 0, Tendsto (fun i ↦ (L i).mid r) l (𝓝 (LBar.mid r))) :
    Tendsto (fun i ↦ preisachStaticOutput μ (L i)) l (𝓝 (preisachStaticOutput μ LBar)) := by
  let F : ι → ℝ × ℝ → ℝ := fun i p ↦
    μ p * if (p.1 + p.2) / 2 < (L i).mid ((p.1 - p.2) / 2) then (1 : ℝ) else -1
  let f : ℝ × ℝ → ℝ := fun p ↦
    μ p * if (p.1 + p.2) / 2 < LBar.mid ((p.1 - p.2) / 2) then (1 : ℝ) else -1
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖μ p‖)
    (Eventually.of_forall fun i ↦
      hμ.aestronglyMeasurable.mul (aestronglyMeasurable_sgnMid (L i)))
    (Eventually.of_forall fun i ↦ Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]; split_ifs <;> simp)
    hμ.norm ?_
  have hnull : volume.restrict preisachPlane
      {p : ℝ × ℝ | p ∈ preisachPlane ∧ (p.1 + p.2) / 2 = LBar.mid ((p.1 - p.2) / 2)} = 0 :=
    le_antisymm ((Measure.restrict_le_self _).trans (volume_preisach_graph_eq_zero LBar).le)
      bot_le
  have hae_not : ∀ᵐ p ∂(volume.restrict preisachPlane),
      ¬ (p ∈ preisachPlane ∧ (p.1 + p.2) / 2 = LBar.mid ((p.1 - p.2) / 2)) :=
    ae_iff.mpr (by simpa using hnull)
  filter_upwards [ae_restrict_mem measurableSet_preisachPlane, hae_not] with p hp hne
  have hne' : (p.1 + p.2) / 2 ≠ LBar.mid ((p.1 - p.2) / 2) := fun heq ↦ hne ⟨hp, heq⟩
  have hr : 0 ≤ (p.1 - p.2) / 2 := (half_pos (sub_pos.mpr (mem_preisachPlane.mp hp))).le
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · filter_upwards [(hL _ hr).eventually (Ioi_mem_nhds hlt)] with i hi
    simp [hlt, hi]
  · filter_upwards [(hL _ hr).eventually (Iio_mem_nhds hgt)] with i hi
    simp [not_lt.mpr hgt.le, not_lt.mpr hi.le]

/-- Continuity of `preisachOperator μ u L₀` on `[0, ∞)` when `μ` is integrable on
`preisachPlane` and `u` is continuous on `[0, ∞)`. -/
theorem continuousOn_preisachOperator {μ : ℝ × ℝ → ℝ} (hμ : IntegrableOn μ preisachPlane)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) (L₀ : PreisachInterface) :
    ContinuousOn (preisachOperator μ u L₀) (Ici 0) := by
  intro t₀ ht₀
  have hmid_tendsto : ∀ r ≥ 0,
      Tendsto (fun s ↦ (preisachInterfaceAt u L₀ s).mid r) (𝓝[Ici 0] t₀)
        (𝓝 ((preisachInterfaceAt u L₀ t₀).mid r)) := by
    intro r hr
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ_u⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hu t₀ ht₀) (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun s hs_mem hs_dist ↦ ?_⟩
    rw [Real.dist_eq]
    rcases le_total t₀ s with hts | hst
    · refine lt_of_le_of_lt (abs_preisachInterfaceAt_mid_sub_le (D := ε / 3) hu L₀ ht₀ hts ?_ hr)
        (by linarith)
      intro τ hτ
      have hτ_dist : dist τ t₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
        have hsd : |s - t₀| < δ := hs_dist
        rw [abs_of_nonneg (sub_nonneg.mpr hts)] at hsd
        linarith [hτ.2]
      exact (hδ_u (le_trans ht₀ hτ.1) hτ_dist).le
    · rw [abs_sub_comm]
      refine lt_of_le_of_lt
        (abs_preisachInterfaceAt_mid_sub_le (D := 2 * (ε / 3)) hu L₀ hs_mem hst ?_ hr)
        (by linarith)
      intro τ hτ
      have hτ_dist : dist τ t₀ < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
        have hsd : |s - t₀| < δ := hs_dist
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at hsd
        linarith [hτ.1]
      have h1 := hδ_u (le_trans hs_mem hτ.1) hτ_dist
      have h2 := hδ_u hs_mem hs_dist
      rw [Real.dist_eq] at h1 h2
      calc |u τ - u s| = |(u τ - u t₀) + (u t₀ - u s)| := by ring_nf
        _ ≤ |u τ - u t₀| + |u t₀ - u s| := abs_add_le _ _
        _ ≤ ε / 3 + ε / 3 := by rw [abs_sub_comm (u t₀) (u s)]; linarith
        _ = 2 * (ε / 3) := by ring
  have hstatic := tendsto_preisachStaticOutput_of_pointwise hμ hmid_tendsto
  rw [← preisachOperator_eq_staticOutput μ hu L₀ ht₀] at hstatic
  refine hstatic.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (preisachOperator_eq_staticOutput μ hu L₀ hs).symm

/-- Asymptotic convergence of evolved Preisach interfaces and outputs: if `u` is continuous on
`[0, ∞)` and converges to `uBar` as `t → ∞`, then `preisachInterfaceAt u L₀ t` converges uniformly
on `ℝ` to a limiting interface `LBar` with `LBar.mid 0 = uBar`, and `preisachOperator μ u L₀ t`
converges to `preisachStaticOutput μ LBar`. -/
theorem preisachInterfaceAt_tendsto_of_tendsto {μ : ℝ × ℝ → ℝ}
    (hμ : IntegrableOn μ preisachPlane) {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    (L₀ : PreisachInterface) {uBar : ℝ} (htend : Tendsto u atTop (𝓝 uBar)) :
    ∃ LBar : PreisachInterface, LBar.mid 0 = uBar ∧
      (∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ r,
        |(preisachInterfaceAt u L₀ t).mid r - LBar.mid r| ≤ ε) ∧
      Tendsto (preisachOperator μ u L₀) atTop (𝓝 (preisachStaticOutput μ LBar)) := by
  have hcauchy_unif : ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ s ≥ t, ∀ r : ℝ,
      |(preisachInterfaceAt u L₀ s).mid r - (preisachInterfaceAt u L₀ t).mid r| ≤ ε := by
    intro ε hε
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
    refine ⟨max T₀ 0, le_max_right _ _, fun t ht s hts r ↦ ?_⟩
    have hD : ∀ τ ∈ Icc t s, |u τ - u t| ≤ ε := fun τ hτ ↦ by
      have h1 : |u τ - uBar| < ε / 2 :=
        hT₀ τ (le_trans (le_max_left _ _) (le_trans ht hτ.1))
      have h2 : |u t - uBar| < ε / 2 := hT₀ t (le_trans (le_max_left _ _) ht)
      calc |u τ - u t| = |(u τ - uBar) + (uBar - u t)| := by ring_nf
        _ ≤ |u τ - uBar| + |uBar - u t| := abs_add_le _ _
        _ ≤ ε / 2 + ε / 2 := by rw [abs_sub_comm uBar (u t)]; linarith
        _ = ε := by ring
    rcases le_total 0 r with hr | hr
    · exact abs_preisachInterfaceAt_mid_sub_le hu L₀ (le_trans (le_max_right _ _) ht) hts hD hr
    · rw [(preisachInterfaceAt u L₀ s).eq_zero_of_nonpos r hr,
        (preisachInterfaceAt u L₀ t).eq_zero_of_nonpos r hr]
      exact abs_preisachInterfaceAt_mid_sub_le hu L₀ (le_trans (le_max_right _ _) ht) hts hD le_rfl
  let mBar : ℝ → ℝ := fun r ↦ limUnder atTop (fun t ↦ (preisachInterfaceAt u L₀ t).mid r)
  have hmBar_tendsto : ∀ r : ℝ,
      Tendsto (fun t ↦ (preisachInterfaceAt u L₀ t).mid r) atTop (𝓝 (mBar r)) := by
    intro r
    have hca : Cauchy (Filter.map (fun t ↦ (preisachInterfaceAt u L₀ t).mid r) atTop) := by
      rw [Metric.cauchy_iff]
      refine ⟨inferInstance, fun ε hε ↦ ?_⟩
      obtain ⟨T, _, hT⟩ := hcauchy_unif (ε / 2) (half_pos hε)
      refine ⟨Set.image (fun t ↦ (preisachInterfaceAt u L₀ t).mid r) (Ici T),
        Filter.mem_map.mpr (Filter.mem_atTop_sets.mpr ⟨T, fun t ht ↦ ⟨t, ht, rfl⟩⟩), ?_⟩
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
      rcases le_total t₁ t₂ with h12 | h21
      · rw [Real.dist_eq, abs_sub_comm]
        exact (hT t₁ ht₁ t₂ h12 r).trans_lt (by linarith)
      · rw [Real.dist_eq]
        exact (hT t₂ ht₂ t₁ h21 r).trans_lt (by linarith)
    exact tendsto_nhds_limUnder (CompleteSpace.complete hca)
  have hmBar_lip : LipschitzOnWith 1 mBar (Ici 0) := by
    refine LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ ↦ ?_
    have hle : ∀ t : ℝ, 0 ≤ t →
        dist ((preisachInterfaceAt u L₀ t).mid r₁) ((preisachInterfaceAt u L₀ t).mid r₂) ≤
          1 * dist r₁ r₂ := fun t _ ↦ by
      simpa using (preisachInterfaceAt u L₀ t).lipschitzOn_Ici.dist_le_mul r₁ hr₁ r₂ hr₂
    have hlim_dist : Tendsto (fun t ↦ dist ((preisachInterfaceAt u L₀ t).mid r₁)
        ((preisachInterfaceAt u L₀ t).mid r₂)) atTop (𝓝 (dist (mBar r₁) (mBar r₂))) :=
      (hmBar_tendsto r₁).dist (hmBar_tendsto r₂)
    exact le_of_tendsto hlim_dist (Filter.eventually_ge_atTop (0 : ℝ) |>.mono hle)
  let LBar : PreisachInterface := PreisachInterface.ofLipschitzOn mBar hmBar_lip
  have hmBar_zero : mBar 0 = uBar := by
    have h0 : Tendsto (fun t ↦ (preisachInterfaceAt u L₀ t).mid 0) atTop (𝓝 uBar) :=
      htend.congr' ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        (preisachInterfaceAt_mid_zero hu L₀ ht).symm)
    exact tendsto_nhds_unique (hmBar_tendsto 0) h0
  have hLBar_zero : LBar.mid 0 = uBar := by
    dsimp only [LBar]
    rw [PreisachInterface.ofLipschitzOn_mid hmBar_lip le_rfl, hmBar_zero]
  refine ⟨LBar, hLBar_zero, fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨T, hT0, hT⟩ := hcauchy_unif ε hε
    refine ⟨T, hT0, fun t ht r ↦ ?_⟩
    have hlim_r : Tendsto (fun s ↦ |(preisachInterfaceAt u L₀ s).mid r -
        (preisachInterfaceAt u L₀ t).mid r|) atTop
        (𝓝 |mBar r - (preisachInterfaceAt u L₀ t).mid r|) :=
      ((hmBar_tendsto r).sub tendsto_const_nhds).abs
    have hbound : |mBar r - (preisachInterfaceAt u L₀ t).mid r| ≤ ε :=
      le_of_tendsto hlim_r ((Filter.eventually_ge_atTop t).mono fun s hts ↦ hT t ht s hts r)
    rw [abs_sub_comm] at hbound
    rcases le_total 0 r with hr | hr
    · dsimp only [LBar]; rwa [PreisachInterface.ofLipschitzOn_mid hmBar_lip hr]
    · rw [(preisachInterfaceAt u L₀ t).eq_zero_of_nonpos r hr, LBar.eq_zero_of_nonpos r hr,
        hLBar_zero, ← hmBar_zero]
      have hbound0 : |(preisachInterfaceAt u L₀ t).mid 0 - mBar 0| ≤ ε := by
        have hlim0 : Tendsto (fun s ↦ |(preisachInterfaceAt u L₀ s).mid 0 -
            (preisachInterfaceAt u L₀ t).mid 0|) atTop
            (𝓝 |mBar 0 - (preisachInterfaceAt u L₀ t).mid 0|) :=
          ((hmBar_tendsto 0).sub tendsto_const_nhds).abs
        have hb0 := le_of_tendsto hlim0
          ((Filter.eventually_ge_atTop t).mono fun s hts ↦ hT t ht s hts 0)
        rwa [abs_sub_comm] at hb0
      exact hbound0
  · have hL_tendsto : ∀ r ≥ 0,
        Tendsto (fun t ↦ (preisachInterfaceAt u L₀ t).mid r) atTop (𝓝 (LBar.mid r)) := by
      intro r hr
      dsimp only [LBar]
      rw [PreisachInterface.ofLipschitzOn_mid hmBar_lip hr]
      exact hmBar_tendsto r
    refine (tendsto_preisachStaticOutput_of_pointwise hμ hL_tendsto).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact (preisachOperator_eq_staticOutput μ hu L₀ ht).symm

end PreisachOperatorSection

end PaperLib.Hysteresis

end
