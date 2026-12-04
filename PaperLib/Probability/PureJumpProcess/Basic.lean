module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval
public import PaperLib.Probability.LargeDeviations.Basic
public import PaperLib.Probability.MarkovProcess.JumpLyapunov

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import PaperLib.Probability.Concentration.Bennett

/-!
# Pure-Jump Process Interpolation, Poisson Modulus Tails, Dynkin Exit Bounds, and Path Tightness

This module develops reusable path-space and large-deviation infrastructure for pure-jump processes
on real normed spaces, covering five complementary components:

1. **Piecewise-constant finite-jump paths and piecewise-linear interpolation
   (`ProbabilityTheory.StepPath`)**: a right-continuous step path on $[0,1]$ with finitely many
   strictly ordered jump times $0 < t_1 < \dots < t_n < 1$ (`StepPath.eval`), interval jump counts
   (`StepPath.jumpCount`), and continuous piecewise-linear interpolation (`StepPath.linearInterp`)
   across the sentinel partition $0 = t_0 < t_1 < \dots < t_n < t_{n+1} = 1$. We prove the uniform
   supremum-norm approximation bound `StepPath.norm_eval_sub_linearInterp_le` and the modulus-of-
   continuity jump-count bound `StepPath.norm_linearInterp_sub_le_jumpCount`.
2. **Poisson Chernoff upper-tail bound and sliding-window superexponential decay**: using
   `ProbabilityTheory.poissonMeasure` and `ProbabilityTheory.poissonMeasure_real_sub_ge_le`, we
   establish the exact Cramér–Chernoff upper-tail inequality `poissonMeasure_Ici_le`, the
   monotone sliding-window covering lemma `sup_interval_le_max_sliding_windows`, and the
   superexponential double limit `tendsto_limsup_poisson_modulus`.
3. **Dynkin Lyapunov exponential exit bound**: for a continuous coercive Lyapunov function
   $U \ge 1$ with compact sublevel sets, we prove the uniform exponential exit-probability bound
   `lyapunov_exit_limsup_le` from abstract Markov and stopped-Dynkin inequalities, together with
   the sublevel-compactness helper `jumpOp_rpow_le_of_compact_sublevel` for
   `ProbabilityTheory.jumpOp`.
4. **Arzelà–Ascoli exponential tightness criterion on `C(unitInterval, E)`**: on a proper real
   normed space $E$, uniform-norm confinement plus uniform-on-a-filter-set modulus tails imply
   `TauCeti.Probability.IsExponentiallyTight`
   (`isExponentiallyTight_continuousMap_of_modulus_uniform`), and for any cofinite-dominating
   filter (in particular sequential `atTop : Filter ℕ`) with finite Borel measures, pointwise-in-
   $\eta$ `limsup` modulus tails alone suffice
   (`isExponentiallyTight_continuousMap_of_modulus_of_cofinite_le`,
   `isExponentiallyTight_continuousMap_of_modulus`). We also prove a sharpness counterexample
   (`exists_not_isExponentiallyTight_continuousMap_atTop_real`) showing that along the continuous
   filter `atTop : Filter ℝ`, pointwise-in-$\eta$ `limsup` bounds alone do not imply exponential
   tightness even for probability Dirac measures.
5. **Non-vacuity and sharpness witnesses**: concrete `StepPath ℝ` interpolation witness, explicit
   Poisson tail witness, and Dirac vs. escaping-Dirac witnesses for exponential tightness on
   `C(unitInterval, ℝ)`.

## Main declarations

* `ProbabilityTheory.StepPath`, `ProbabilityTheory.StepPath.sentinel`,
  `ProbabilityTheory.StepPath.activeIdx`, `ProbabilityTheory.StepPath.eval`,
  `ProbabilityTheory.StepPath.jumpCount`, `ProbabilityTheory.StepPath.linearInterpFun`,
  `ProbabilityTheory.StepPath.linearInterp`,
  `ProbabilityTheory.StepPath.norm_eval_sub_linearInterp_le`,
  `ProbabilityTheory.StepPath.norm_linearInterp_sub_le_jumpCount`
* `ProbabilityTheory.poissonMeasure_Ici_le`,
  `ProbabilityTheory.sup_interval_le_max_sliding_windows`,
  `ProbabilityTheory.tendsto_limsup_poisson_modulus`
* `ProbabilityTheory.lyapunov_exit_limsup_le`,
  `ProbabilityTheory.jumpOp_rpow_le_of_compact_sublevel`
* `ProbabilityTheory.isExponentiallyTight_continuousMap_of_modulus_uniform`,
  `ProbabilityTheory.isExponentiallyTight_continuousMap_of_modulus_of_cofinite_le`,
  `ProbabilityTheory.isExponentiallyTight_continuousMap_of_modulus`,
  `ProbabilityTheory.exists_not_isExponentiallyTight_continuousMap_atTop_real`
* `ProbabilityTheory.exists_stepPath_interp_witness`,
  `ProbabilityTheory.exists_poissonMeasure_Ici_witness`,
  `ProbabilityTheory.isExponentiallyTight_dirac_continuousMap_real`,
  `ProbabilityTheory.not_isExponentiallyTight_escaping_dirac_continuousMap_real`
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal unitInterval BoundedContinuousFunction

namespace ProbabilityTheory

/-! ### Piecewise-Constant Finite-Jump Paths and Piecewise-Linear Interpolation -/

section StepPathSection

/-- A finite-jump right-continuous step path on $[0, 1]$ valued in a type `E`, specified by its
number of jumps `numJumps`, strictly increasing interior jump times `jumpTime` in $(0, 1)$, and
state values `val` on each of the `numJumps + 1` inter-jump intervals. -/
@[ext]
structure StepPath (E : Type*) where
  /-- Number of interior jumps in $(0, 1)$. -/
  numJumps : ℕ
  /-- Strictly increasing jump times in $(0, 1)$. -/
  jumpTime : Fin numJumps → ℝ
  /-- Strict monotonicity of the jump times. -/
  strictMono_jumpTime : StrictMono jumpTime
  /-- All jump times are strictly positive. -/
  jumpTime_pos : ∀ i, 0 < jumpTime i
  /-- All jump times are strictly less than `1`. -/
  jumpTime_lt_one : ∀ i, jumpTime i < 1
  /-- State values on the `numJumps + 1` intervals `[t_k, t_{k+1})`. -/
  val : Fin (numJumps + 1) → E

namespace StepPath

variable {E : Type*}

/-- Augmented sentinel times `0 = t_0 < t_1 < ... < t_n < t_{n+1} = 1` indexed by
`Fin (p.numJumps + 2)`. -/
def sentinel (p : StepPath E) : Fin (p.numJumps + 2) → ℝ := fun k ↦
  if k.1 = 0 then 0
  else if h1 : k.1 - 1 < p.numJumps then p.jumpTime ⟨k.1 - 1, h1⟩
  else 1

/-- Definitional expansion of `StepPath.sentinel`. -/
lemma sentinel_def (p : StepPath E) (k : Fin (p.numJumps + 2)) :
    p.sentinel k = if k.1 = 0 then 0 else if h1 : k.1 - 1 < p.numJumps then
      p.jumpTime ⟨k.1 - 1, h1⟩ else 1 := rfl

/-- The initial sentinel time is `0`. -/
@[simp, grind =] lemma sentinel_zero (p : StepPath E) : p.sentinel 0 = 0 := by simp [sentinel]

/-- The terminal sentinel time is `1`. -/
@[simp, grind =]
lemma sentinel_last (p : StepPath E) : p.sentinel (Fin.last (p.numJumps + 1)) = 1 := by
  simp [sentinel, Fin.last]

/-- At interior indices `i.succ.castSucc`, the sentinel equals `p.jumpTime i`. -/
@[grind =]
lemma sentinel_succ_castSucc (p : StepPath E) (i : Fin p.numJumps) :
    p.sentinel i.succ.castSucc = p.jumpTime i := by simp [sentinel, i.2]

/-- The augmented sentinel times are strictly increasing. -/
lemma strictMono_sentinel (p : StepPath E) : StrictMono p.sentinel := by
  intro a b hab
  have hval : a.1 < b.1 := hab
  dsimp only [sentinel]
  split_ifs with ha0 hb0 hb1 ha1 hb0' hb1' ha1' hb0''
  · omega
  · exact p.jumpTime_pos _
  · exact zero_lt_one
  · omega
  · exact p.strictMono_jumpTime (show (⟨a.1 - 1, ha1⟩ : Fin p.numJumps) < ⟨b.1 - 1, hb1'⟩ by
      change a.1 - 1 < b.1 - 1; omega)
  · exact p.jumpTime_lt_one _
  · omega
  · omega
  · omega

/-- Every sentinel time lies in `[0, 1]`. -/
lemma sentinel_mem_Icc (p : StepPath E) (k : Fin (p.numJumps + 2)) :
    p.sentinel k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨p.sentinel_zero ▸ p.strictMono_sentinel.monotone (Fin.zero_le k),
    p.sentinel_last ▸ p.strictMono_sentinel.monotone (Fin.le_last k)⟩

/-- Count of jump times less than or equal to `t : ℝ`, giving the active interval index in
`Fin (p.numJumps + 1)` for right-continuous evaluation. -/
noncomputable def activeIdx (p : StepPath E) (t : ℝ) : Fin (p.numJumps + 1) := by
  classical
  exact ⟨(Finset.univ.filter fun i : Fin p.numJumps ↦ p.jumpTime i ≤ t).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin p.numJumps))⟩

/-- Definitional characterization of `(p.activeIdx t).1`. -/
lemma activeIdx_val (p : StepPath E) (t : ℝ) [DecidablePred fun i : Fin p.numJumps ↦
    p.jumpTime i ≤ t] :
    (p.activeIdx t : ℕ) = (Finset.univ.filter fun i : Fin p.numJumps ↦ p.jumpTime i ≤ t).card := by
  unfold activeIdx; dsimp only; congr 1; ext i; simp

/-- Right-continuous piecewise-constant evaluation of `p : StepPath E` on `unitInterval`. -/
noncomputable def eval (p : StepPath E) (t : unitInterval) : E := p.val (p.activeIdx t)

/-- Definitional expansion of `StepPath.eval`. -/
lemma eval_def (p : StepPath E) : p.eval = fun t : unitInterval ↦ p.val (p.activeIdx t) := rfl

/-- Pointwise evaluation of `StepPath.eval`. -/
@[simp, grind =]
lemma eval_apply (p : StepPath E) (t : unitInterval) : p.eval t = p.val (p.activeIdx t) := rfl

/-- Number of jumps of `p` occurring in the closed interval `[s, t]`. -/
noncomputable def jumpCount (p : StepPath E) (s t : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin p.numJumps ↦ s ≤ p.jumpTime i ∧ p.jumpTime i ≤ t).card

/-- Definitional expansion of `StepPath.jumpCount`. -/
lemma jumpCount_def (p : StepPath E) (s t : ℝ) [DecidablePred fun i : Fin p.numJumps ↦
    s ≤ p.jumpTime i ∧ p.jumpTime i ≤ t] :
    p.jumpCount s t =
      (Finset.univ.filter fun i : Fin p.numJumps ↦ s ≤ p.jumpTime i ∧ p.jumpTime i ≤ t).card := by
  unfold jumpCount; congr 1; ext i; simp

/-- `StepPath.jumpCount` is monotone in interval inclusion. -/
lemma jumpCount_mono (p : StepPath E) {s₁ s₂ t₁ t₂ : ℝ} (hs : s₁ ≤ s₂) (ht : t₂ ≤ t₁) :
    p.jumpCount s₂ t₂ ≤ p.jumpCount s₁ t₁ := by
  classical
  rw [jumpCount_def, jumpCount_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hs.trans hi.1, hi.2.trans ht⟩

/-- At `t = 0`, the active interval index is `0` since all jump times are strictly positive. -/
@[simp, grind =]
lemma activeIdx_zero (p : StepPath E) : p.activeIdx 0 = 0 := by
  classical
  ext; rw [activeIdx_val]
  simp only [Fin.val_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, not_le]
  exact p.jumpTime_pos

/-- At `t = 1`, the active interval index is `Fin.last p.numJumps`. -/
@[simp, grind =]
lemma activeIdx_one (p : StepPath E) : p.activeIdx 1 = Fin.last p.numJumps := by
  classical
  ext; rw [activeIdx_val]
  have hfilt : (Finset.univ.filter fun i : Fin p.numJumps ↦ p.jumpTime i ≤ 1) = Finset.univ := by
    ext i; simp [(p.jumpTime_lt_one i).le]
  simp [hfilt]

/-- Right-continuous evaluation at `0` yields `p.val 0`. -/
@[grind =]
lemma eval_zero (p : StepPath E) : p.eval 0 = p.val 0 := by simp [eval_apply]

/-- Right-continuous evaluation at `1` yields `p.val (Fin.last p.numJumps)`. -/
@[grind =]
lemma eval_one (p : StepPath E) : p.eval 1 = p.val (Fin.last p.numJumps) := by simp [eval_apply]

/-- Lower sentinel bound for `p.activeIdx t`: for every `t ≥ 0`,
`p.sentinel (p.activeIdx t).castSucc ≤ t`. -/
lemma sentinel_activeIdx_le (p : StepPath E) {t : ℝ} (ht0 : 0 ≤ t) :
    p.sentinel (p.activeIdx t).castSucc ≤ t := by
  classical
  set k := p.activeIdx t
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · rw [show k.castSucc = 0 from Fin.ext hk0, sentinel_zero]; exact ht0
  · let i : Fin p.numJumps := ⟨k.1 - 1, by omega⟩
    rw [show k.castSucc = i.succ.castSucc by
      ext; simp only [Fin.val_castSucc, Fin.val_succ, i]; omega, sentinel_succ_castSucc]
    by_contra hlt; push Not at hlt
    have hsub : (Finset.univ.filter fun j : Fin p.numJumps ↦ p.jumpTime j ≤ t) ⊆
        Finset.univ.filter fun j : Fin p.numJumps ↦ j.1 < i.1 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge; push Not at hge
      linarith [p.strictMono_jumpTime.monotone (show i ≤ j from hge)]
    have hcard_le := Finset.card_le_card hsub
    have hcard_lt : (Finset.univ.filter fun j : Fin p.numJumps ↦ j.1 < i.1).card ≤ i.1 :=
      (Finset.card_le_card_of_injOn (fun j : Fin p.numJumps ↦ j.1)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Finset.card_range i.1)
    have hk_eq : k.1 = (Finset.univ.filter fun j : Fin p.numJumps ↦ p.jumpTime j ≤ t).card :=
      p.activeIdx_val t
    have hi_val : i.1 = k.1 - 1 := rfl
    omega

/-- Strict upper sentinel bound for `p.activeIdx t`: for every `t < 1`,
`t < p.sentinel (p.activeIdx t).succ`. -/
lemma lt_sentinel_activeIdx_succ (p : StepPath E) {t : ℝ} (ht1 : t < 1) :
    t < p.sentinel (p.activeIdx t).succ := by
  classical
  set k := p.activeIdx t
  by_cases hlast : k.1 = p.numJumps
  · rw [show k.succ = Fin.last (p.numJumps + 1) by ext; simp [Fin.last, hlast], sentinel_last]
    exact ht1
  · have hlt_n : k.1 < p.numJumps := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) hlast
    let i : Fin p.numJumps := ⟨k.1, hlt_n⟩
    rw [show k.succ = i.succ.castSucc by ext; simp [i], sentinel_succ_castSucc]
    by_contra hle; push Not at hle
    have hsub : (Finset.univ.filter fun j : Fin p.numJumps ↦ j.1 ≤ i.1) ⊆
        Finset.univ.filter fun j : Fin p.numJumps ↦ p.jumpTime j ≤ t := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (p.strictMono_jumpTime.monotone (show j ≤ i from hj)).trans hle
    have hcard_ge : i.1 + 1 ≤ (Finset.univ.filter fun j : Fin p.numJumps ↦ j.1 ≤ i.1).card := by
      let g : ℕ → Fin p.numJumps := fun m ↦ if h : m < p.numJumps then ⟨m, h⟩ else i
      have hinj : (Finset.range (i.1 + 1)).card ≤
          (Finset.univ.filter fun j : Fin p.numJumps ↦ j.1 ≤ i.1).card :=
        Finset.card_le_card_of_injOn g
          (fun m hm ↦ by
            have hm_lt : m < i.1 + 1 := Finset.mem_range.mp hm
            have hm' : m < p.numJumps := by omega
            have hg : g m = ⟨m, hm'⟩ := dite_eq_left hm'
            rw [hg]
            exact Finset.mem_coe.mpr
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp hm_lt⟩))
          (fun m₁ hm₁ m₂ hm₂ h ↦ by
            have h1 : m₁ < p.numJumps := by have := Finset.mem_range.mp hm₁; omega
            have h2 : m₂ < p.numJumps := by have := Finset.mem_range.mp hm₂; omega
            have hg1 : g m₁ = ⟨m₁, h1⟩ := dite_eq_left h1
            have hg2 : g m₂ = ⟨m₂, h2⟩ := dite_eq_left h2
            rw [hg1, hg2] at h; exact congrArg Fin.val h)
      exact (Finset.card_range (i.1 + 1)).symm.trans_le hinj
    have hcard_le := Finset.card_le_card hsub
    have hk_eq : k.1 = (Finset.univ.filter fun j : Fin p.numJumps ↦ p.jumpTime j ≤ t).card :=
      p.activeIdx_val t
    have hi_val : i.1 = k.1 := rfl
    omega

/-- Non-strict upper sentinel bound for `p.activeIdx t` on `[0, 1]`. -/
lemma le_sentinel_activeIdx_succ (p : StepPath E) {t : ℝ} (ht1 : t ≤ 1) :
    t ≤ p.sentinel (p.activeIdx t).succ := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · simp
  · exact (p.lt_sentinel_activeIdx_succ hlt).le

/-- Monotonicity of `StepPath.activeIdx`. -/
lemma monotone_activeIdx (p : StepPath E) : Monotone p.activeIdx := by
  classical
  intro s t hst
  change (p.activeIdx s : ℕ) ≤ (p.activeIdx t : ℕ)
  rw [activeIdx_val, activeIdx_val]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans hst

/-- For `t ∈ [p.sentinel k.castSucc, p.sentinel k.succ)`, the active index equals `k`. -/
lemma activeIdx_eq_of_mem_Ico (p : StepPath E) (k : Fin (p.numJumps + 1)) {t : ℝ}
    (hl : p.sentinel k.castSucc ≤ t) (hu : t < p.sentinel k.succ) :
    p.activeIdx t = k := by
  have ht0 : 0 ≤ t := (p.sentinel_mem_Icc k.castSucc).1.trans hl
  have ht1 : t < 1 := hu.trans_le (p.sentinel_mem_Icc k.succ).2
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    have hle : k.succ ≤ (p.activeIdx t).castSucc := by change k.1 + 1 ≤ (p.activeIdx t).1; exact hgt
    linarith [(p.strictMono_sentinel.monotone hle).trans (p.sentinel_activeIdx_le ht0)]
  · by_contra hlt; push Not at hlt
    have hle : (p.activeIdx t).succ ≤ k.castSucc := by change (p.activeIdx t).1 + 1 ≤ k.1; exact hlt
    linarith [(p.lt_sentinel_activeIdx_succ ht1).trans_le (p.strictMono_sentinel.monotone hle)]

/-- On a real normed space, the piecewise-linear interpolation of `p : StepPath E` across its
sentinel partition `0 = t_0 < t_1 < ... < t_n < t_{n+1} = 1`, expressed as a sum of clamped
ramp increments:
`p.val 0 + ∑ k : Fin p.numJumps, clamp((t - t_k) / (t_{k+1} - t_k)) • (p.val (k+1) - p.val k)`. -/
noncomputable def linearInterpFun [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : StepPath E) (t : ℝ) : E :=
  p.val 0 + ∑ k : Fin p.numJumps,
    (max (0 : ℝ) (min (1 : ℝ) ((t - p.sentinel k.castSucc.castSucc) /
      (p.sentinel k.castSucc.succ - p.sentinel k.castSucc.castSucc)))) •
      (p.val k.succ - p.val k.castSucc)

/-- Definitional expansion of `StepPath.linearInterpFun`. -/
lemma linearInterpFun_def [NormedAddCommGroup E] [NormedSpace ℝ E] (p : StepPath E) (t : ℝ) :
    p.linearInterpFun t =
      p.val 0 + ∑ k : Fin p.numJumps,
        (max (0 : ℝ) (min (1 : ℝ) ((t - p.sentinel k.castSucc.castSucc) /
          (p.sentinel k.castSucc.succ - p.sentinel k.castSucc.castSucc)))) •
          (p.val k.succ - p.val k.castSucc) :=
  rfl

/-- Continuity of `StepPath.linearInterpFun`. -/
lemma continuous_linearInterpFun [NormedAddCommGroup E] [NormedSpace ℝ E] (p : StepPath E) :
    Continuous p.linearInterpFun := by
  unfold linearInterpFun; fun_prop

/-- Bundled continuous piecewise-linear interpolation `p.linearInterp : C(unitInterval, E)` of a
finite-jump step path `p : StepPath E`. -/
noncomputable def linearInterp [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : StepPath E) : C(unitInterval, E) :=
  ⟨fun t ↦ p.linearInterpFun t, p.continuous_linearInterpFun.comp continuous_subtype_val⟩

/-- Definitional expansion of `StepPath.linearInterp`. -/
lemma linearInterp_def [NormedAddCommGroup E] [NormedSpace ℝ E] (p : StepPath E) :
    p.linearInterp =
      ⟨fun t ↦ p.linearInterpFun t, p.continuous_linearInterpFun.comp continuous_subtype_val⟩ :=
  rfl

/-- Pointwise evaluation of `StepPath.linearInterp`. -/
@[simp, grind =]
lemma linearInterp_apply [NormedAddCommGroup E] [NormedSpace ℝ E] (p : StepPath E)
    (t : unitInterval) :
    p.linearInterp t = p.linearInterpFun t :=
  rfl

private lemma ramp_eq_zero_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    max (0 : ℝ) (min (1 : ℝ) ((t - a) / (b - a))) = 0 := by
  have hle : (t - a) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hab).le
  rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]

private lemma ramp_eq_one_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    max (0 : ℝ) (min (1 : ℝ) ((t - a) / (b - a))) = 1 := by
  have hge : 1 ≤ (t - a) / (b - a) := (one_le_div (sub_pos.mpr hab)).mpr (by linarith)
  rw [min_eq_left hge, max_eq_right zero_le_one]

private lemma ramp_mem_Icc (a b t : ℝ) :
    max (0 : ℝ) (min (1 : ℝ) ((t - a) / (b - a))) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma ramp_sub_le_one (a b s t : ℝ) :
    |max (0 : ℝ) (min (1 : ℝ) ((t - a) / (b - a))) -
      max (0 : ℝ) (min (1 : ℝ) ((s - a) / (b - a)))| ≤ 1 := by
  have hs := ramp_mem_Icc a b s
  have ht := ramp_mem_Icc a b t
  rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

private lemma telescoping_val [NormedAddCommGroup E] (p : StepPath E) (m : ℕ)
    (hm : m ≤ p.numJumps) :
    p.val 0 + ∑ k ∈ Finset.univ.filter (fun k : Fin p.numJumps ↦ k.1 < m),
      (p.val k.succ - p.val k.castSucc) = p.val ⟨m, Nat.lt_succ_of_le hm⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m ≤ p.numJumps := Nat.le_of_succ_le hm
    let km : Fin p.numJumps := ⟨m, hm⟩
    have hsplit : (Finset.univ.filter fun k : Fin p.numJumps ↦ k.1 < m + 1) =
        insert km (Finset.univ.filter fun k : Fin p.numJumps ↦ k.1 < m) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, km]; omega
    rw [hsplit, Finset.sum_insert (by simp [km]), add_left_comm, ih hm',
      show km.castSucc = ⟨m, Nat.lt_succ_of_le hm'⟩ from Fin.ext rfl,
      show km.succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ from Fin.ext rfl]
    abel

/-- Evaluation of `StepPath.linearInterp` at `t = 0` equals `p.val 0`. -/
@[grind =]
lemma linearInterp_zero [NormedAddCommGroup E] [NormedSpace ℝ E] (p : StepPath E) :
    p.linearInterp 0 = p.val 0 := by
  rw [linearInterp_apply, linearInterpFun_def]
  have hzero : ∀ k : Fin p.numJumps,
      max (0 : ℝ) (min (1 : ℝ) (((0 : ℝ) - p.sentinel k.castSucc.castSucc) /
        (p.sentinel k.castSucc.succ - p.sentinel k.castSucc.castSucc))) = 0 := fun k ↦
    ramp_eq_zero_of_le (p.strictMono_sentinel Fin.castSucc_lt_succ) (p.sentinel_mem_Icc _).1
  have hcoe : ((0 : unitInterval) : ℝ) = 0 := rfl
  simp_rw [hcoe, hzero, zero_smul, Finset.sum_const_zero, add_zero]

/-- Evaluation of `StepPath.linearInterp` at `t = 1` equals `p.val (Fin.last p.numJumps)`. -/
@[grind =]
lemma linearInterp_one [NormedAddCommGroup E] [NormedSpace ℝ E] (p : StepPath E) :
    p.linearInterp 1 = p.val (Fin.last p.numJumps) := by
  rw [linearInterp_apply, linearInterpFun_def]
  have hone : ∀ k : Fin p.numJumps,
      max (0 : ℝ) (min (1 : ℝ) (((1 : ℝ) - p.sentinel k.castSucc.castSucc) /
        (p.sentinel k.castSucc.succ - p.sentinel k.castSucc.castSucc))) = 1 := fun k ↦
    ramp_eq_one_of_ge (p.strictMono_sentinel Fin.castSucc_lt_succ) (p.sentinel_mem_Icc _).2
  have hcoe : ((1 : unitInterval) : ℝ) = 1 := rfl
  simp_rw [hcoe, hone, one_smul]
  have hall : (Finset.univ : Finset (Fin p.numJumps)) =
      Finset.univ.filter fun k : Fin p.numJumps ↦ k.1 < p.numJumps := by ext k; simp
  rw [hall]
  exact p.telescoping_val p.numJumps le_rfl

/-- Evaluation of `StepPath.linearInterpFun` at every interior jump time `p.jumpTime i` agrees
with `p.val i.succ`. -/
@[simp, grind =]
lemma linearInterpFun_jumpTime [NormedAddCommGroup E] [NormedSpace ℝ E] (p : StepPath E)
    (i : Fin p.numJumps) :
    p.linearInterpFun (p.jumpTime i) = p.val i.succ := by
  rw [linearInterpFun_def]
  let sLe := Finset.univ.filter fun k : Fin p.numJumps ↦ k.1 < i.1 + 1
  have hsum :
      ∑ k : Fin p.numJumps,
        (max (0 : ℝ) (min (1 : ℝ) ((p.jumpTime i - p.sentinel k.castSucc.castSucc) /
          (p.sentinel k.castSucc.succ - p.sentinel k.castSucc.castSucc)))) •
          (p.val k.succ - p.val k.castSucc) =
        ∑ k ∈ sLe, (p.val k.succ - p.val k.castSucc) := by
    rw [← Finset.sum_subset (Finset.subset_univ sLe) (fun k _ hk ↦ by
      simp only [sLe, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      have hle : p.jumpTime i ≤ p.sentinel k.castSucc.castSucc := by
        rw [← p.sentinel_succ_castSucc i]
        exact p.strictMono_sentinel.monotone (by change i.1 + 1 ≤ k.1; exact hk)
      rw [ramp_eq_zero_of_le (p.strictMono_sentinel Fin.castSucc_lt_succ) hle, zero_smul])]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [sLe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hge : p.sentinel k.castSucc.succ ≤ p.jumpTime i := by
      rw [← p.sentinel_succ_castSucc i]
      exact p.strictMono_sentinel.monotone (by change k.1 + 1 ≤ i.1 + 1; omega)
    rw [ramp_eq_one_of_ge (p.strictMono_sentinel Fin.castSucc_lt_succ) hge, one_smul]
  rw [hsum]
  exact p.telescoping_val (i.1 + 1) i.2

/-- **Uniform supremum-distance bound** between the right-continuous step path `p.eval` and its
piecewise-linear interpolation `p.linearInterp`: if every single jump has norm at most `Δ`, then
`‖p.eval t - p.linearInterp t‖ ≤ Δ` for all `t ∈ [0, 1]`. -/
theorem norm_eval_sub_linearInterp_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : StepPath E) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hstep : ∀ k : Fin p.numJumps, ‖p.val k.succ - p.val k.castSucc‖ ≤ Δ)
    (t : unitInterval) :
    ‖p.eval t - p.linearInterp t‖ ≤ Δ := by
  set m := p.activeIdx t
  have hlow : p.sentinel m.castSucc ≤ (t : ℝ) := p.sentinel_activeIdx_le t.2.1
  have hhigh : (t : ℝ) ≤ p.sentinel m.succ := p.le_sentinel_activeIdx_succ t.2.2
  have hlt_one : ∀ k : Fin p.numJumps, k.1 < m.1 →
      max (0 : ℝ) (min (1 : ℝ) (((t : ℝ) - p.sentinel k.castSucc.castSucc) /
        (p.sentinel k.castSucc.succ - p.sentinel k.castSucc.castSucc))) = 1 := fun k hk ↦
    ramp_eq_one_of_ge (p.strictMono_sentinel Fin.castSucc_lt_succ)
      ((p.strictMono_sentinel.monotone (by change k.1 + 1 ≤ m.1; exact hk)).trans hlow)
  have hgt_zero : ∀ k : Fin p.numJumps, m.1 < k.1 →
      max (0 : ℝ) (min (1 : ℝ) (((t : ℝ) - p.sentinel k.castSucc.castSucc) /
        (p.sentinel k.castSucc.succ - p.sentinel k.castSucc.castSucc))) = 0 := fun k hk ↦
    ramp_eq_zero_of_le (p.strictMono_sentinel Fin.castSucc_lt_succ)
      (hhigh.trans (p.strictMono_sentinel.monotone (by change m.1 + 1 ≤ k.1; exact hk)))
  rw [eval_apply, linearInterp_apply, linearInterpFun_def]
  have hm_le : m.1 ≤ p.numJumps := Nat.lt_succ_iff.mp m.2
  by_cases hlast : m.1 = p.numJumps
  · have hall : ∀ k : Fin p.numJumps, k.1 < m.1 := fun k ↦ by omega
    simp_rw [fun k ↦ hlt_one k (hall k), one_smul]
    have hfilt : (Finset.univ : Finset (Fin p.numJumps)) =
        Finset.univ.filter fun k : Fin p.numJumps ↦ k.1 < m.1 := by ext k; simp [hall k]
    rw [hfilt, p.telescoping_val m.1 hm_le,
      show (⟨m.1, Nat.lt_succ_of_le hm_le⟩ : Fin (p.numJumps + 1)) = m from Fin.ext rfl,
      sub_self, norm_zero]
    exact hΔ
  · have hm_lt : m.1 < p.numJumps := Nat.lt_of_le_of_ne hm_le hlast
    let km : Fin p.numJumps := ⟨m.1, hm_lt⟩
    let sLt := Finset.univ.filter fun k : Fin p.numJumps ↦ k.1 < m.1
    have hsum :
        ∑ k : Fin p.numJumps,
          (max (0 : ℝ) (min (1 : ℝ) (((t : ℝ) - p.sentinel k.castSucc.castSucc) /
            (p.sentinel k.castSucc.succ - p.sentinel k.castSucc.castSucc)))) •
            (p.val k.succ - p.val k.castSucc) =
          (∑ k ∈ sLt, (p.val k.succ - p.val k.castSucc)) +
            (max (0 : ℝ) (min (1 : ℝ) (((t : ℝ) - p.sentinel km.castSucc.castSucc) /
              (p.sentinel km.castSucc.succ - p.sentinel km.castSucc.castSucc)))) •
              (p.val km.succ - p.val km.castSucc) := by
      rw [← Finset.sum_subset (Finset.subset_univ (insert km sLt)) (fun k _ hk ↦ by
        simp only [Finset.mem_insert, sLt, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
          not_lt, Fin.ext_iff, km] at hk
        rw [hgt_zero k (Nat.lt_of_le_of_ne hk.2 (Ne.symm hk.1)), zero_smul])]
      rw [Finset.sum_insert (by simp [sLt, km]), add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hlt_one k (Finset.mem_filter.mp hk).2, one_smul]
    rw [hsum, ← add_assoc, p.telescoping_val m.1 hm_le,
      show (⟨m.1, Nat.lt_succ_of_le hm_le⟩ : Fin (p.numJumps + 1)) = m from Fin.ext rfl,
      sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs]
    have hcoeff := ramp_mem_Icc (p.sentinel km.castSucc.castSucc) (p.sentinel km.castSucc.succ) t
    rw [abs_of_nonneg hcoeff.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hcoeff.2).trans (hstep km)

/-- **Modulus-of-continuity jump-count bound** for `StepPath.linearInterp`: if every jump has norm
at most `Δ`, then for all `s, t ∈ [0, 1]` with `s ≤ t`,
`‖p.linearInterp t - p.linearInterp s‖ ≤ Δ * (p.jumpCount s t + 1)`. -/
theorem norm_linearInterp_sub_le_jumpCount [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : StepPath E) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hstep : ∀ k : Fin p.numJumps, ‖p.val k.succ - p.val k.castSucc‖ ≤ Δ)
    {s t : unitInterval} (hst : (s : ℝ) ≤ (t : ℝ)) :
    ‖p.linearInterp t - p.linearInterp s‖ ≤ Δ * ((p.jumpCount s t : ℝ) + 1) := by
  classical
  rw [linearInterp_apply, linearInterp_apply, linearInterpFun_def, linearInterpFun_def,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  set r : Fin p.numJumps → ℝ → ℝ := fun k u ↦
    max (0 : ℝ) (min (1 : ℝ) ((u - p.sentinel k.castSucc.castSucc) /
      (p.sentinel k.castSucc.succ - p.sentinel k.castSucc.castSucc)))
  rw [Finset.sum_congr rfl fun k _ ↦ (sub_smul (r k t) (r k s) _).symm]
  set S : Finset (Fin p.numJumps) :=
    Finset.univ.filter fun k : Fin p.numJumps ↦
      p.sentinel k.castSucc.castSucc < (t : ℝ) ∧ (s : ℝ) < p.sentinel k.castSucc.succ
  have hzero_out : ∀ k : Fin p.numJumps, k ∉ S → r k t - r k s = 0 := by
    intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hk
    have hab : p.sentinel k.castSucc.castSucc < p.sentinel k.castSucc.succ :=
      p.strictMono_sentinel Fin.castSucc_lt_succ
    rcases hk with htk | hsk
    · simp only [r, ramp_eq_zero_of_le hab htk, ramp_eq_zero_of_le hab (hst.trans htk), sub_self]
    · simp only [r, ramp_eq_one_of_ge hab (hsk.trans hst), ramp_eq_one_of_ge hab hsk, sub_self]
  rw [← Finset.sum_subset (Finset.subset_univ S)
    (fun k _ hk ↦ by rw [hzero_out k hk, zero_smul])]
  have hnorm_le :
      ‖∑ k ∈ S, (r k t - r k s) • (p.val k.succ - p.val k.castSucc)‖ ≤ (S.card : ℝ) * Δ := by
    have h1 : ∑ k ∈ S, ‖(r k t - r k s) • (p.val k.succ - p.val k.castSucc)‖ ≤ ∑ _k ∈ S, Δ :=
      Finset.sum_le_sum fun k _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ramp_sub_le_one _ _ _ _)).trans (hstep k)
    exact (norm_sum_le _ _).trans (h1.trans (by simp))
  have hcard_S : S.card ≤ p.jumpCount s t + 1 := by
    set J : Finset (Fin p.numJumps) :=
      Finset.univ.filter fun i : Fin p.numJumps ↦ (s : ℝ) ≤ p.jumpTime i ∧ p.jumpTime i ≤ (t : ℝ)
    rw [show p.jumpCount s t = J.card from p.jumpCount_def s t]
    by_cases hS_empty : S = ∅
    · simp [hS_empty]
    · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
      let kmax : Fin p.numJumps := S.max' hS_ne
      have hkmax_mem : kmax ∈ S := Finset.max'_mem S hS_ne
      have hsub : S.erase kmax ⊆ J := by
        intro k hk
        have hkS : k ∈ S := Finset.mem_of_mem_erase hk
        have hklt : k < kmax := lt_of_le_of_ne (Finset.le_max' S k hkS) (Finset.ne_of_mem_erase hk)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hkS hkmax_mem
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsent_eq : p.sentinel k.castSucc.succ = p.jumpTime k := by
          rw [show k.castSucc.succ = k.succ.castSucc from Fin.ext rfl, sentinel_succ_castSucc]
        have hle_sent : p.sentinel k.castSucc.succ ≤ p.sentinel kmax.castSucc.castSucc :=
          p.strictMono_sentinel.monotone (by change k.1 + 1 ≤ kmax.1; exact hklt)
        rw [← hsent_eq]; exact ⟨hkS.2.le, hle_sent.trans hkmax_mem.1.le⟩
      have hcard_erase := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hkmax_mem] at hcard_erase
      omega
  exact hnorm_le.trans <| (mul_comm _ _).trans_le <|
    mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_S) hΔ

end StepPath

end StepPathSection

/-! ### Poisson Chernoff Upper-Tail Bound and Sliding-Window Superexponential Decay -/

section PoissonModulus

/-- **Exact Poisson Chernoff upper-tail bound**: for rate `μ > 0` and threshold `a > μ`,
`poissonMeasure μ (Set.Ici ⌈a⌉₊) ≤ ENNReal.ofReal (Real.exp (-(a * Real.log (a / μ) - a + μ)))`. -/
theorem poissonMeasure_Ici_le {μ : ℝ≥0} (hμ : 0 < μ) {a : ℝ} (ha : (μ : ℝ) < a) :
    poissonMeasure μ (Set.Ici ⌈a⌉₊) ≤
      ENNReal.ofReal (Real.exp (-(a * Real.log (a / (μ : ℝ)) - a + (μ : ℝ)))) := by
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := NNReal.coe_pos.mpr hμ
  set t : ℝ := a - (μ : ℝ)
  have hsub : Set.Ici ⌈a⌉₊ ⊆ {k : ℕ | t ≤ (k : ℝ) - (μ : ℝ)} := by
    intro k hk
    simp only [Set.mem_Ici] at hk
    simp only [Set.mem_ofPred_eq, t]
    linarith [(Nat.le_ceil a).trans (Nat.cast_le.mpr hk)]
  have hben := poissonMeasure_real_sub_ge_le hμ (sub_nonneg.mpr ha.le)
  have hrate : -(μ : ℝ) * bennettRate (t / (μ : ℝ)) =
      -(a * Real.log (a / (μ : ℝ)) - a + (μ : ℝ)) := by
    rw [bennettRate_def]
    have h1 : 1 + t / (μ : ℝ) = a / (μ : ℝ) := by dsimp only [t]; field_simp [hμ_pos.ne']; ring
    rw [h1]; field_simp [hμ_pos.ne']; ring
  rw [hrate] at hben
  calc
    poissonMeasure μ (Set.Ici ⌈a⌉₊)
      = ENNReal.ofReal ((poissonMeasure μ).real (Set.Ici ⌈a⌉₊)) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal ((poissonMeasure μ).real {k : ℕ | t ≤ (k : ℝ) - (μ : ℝ)}) :=
          ENNReal.ofReal_le_ofReal (measureReal_mono hsub)
    _ ≤ ENNReal.ofReal (Real.exp (-(a * Real.log (a / (μ : ℝ)) - a + (μ : ℝ)))) :=
          ENNReal.ofReal_le_ofReal hben

/-- **Sliding-window covering lemma**: for any interval function `M : ℝ → ℝ → ℕ` monotone in
interval inclusion, any `δ ∈ (0, 1]`, and any `0 ≤ s ≤ t ≤ min (s + δ) 1`, there exists an index
`i < ⌊1 / δ⌋₊ + 1` such that `M s t ≤ M (i * δ) ((i + 2) * δ)`. -/
theorem sup_interval_le_max_sliding_windows (M : ℝ → ℝ → ℕ)
    (hM : ∀ {s₁ s₂ t₁ t₂ : ℝ}, s₁ ≤ s₂ → t₂ ≤ t₁ → M s₂ t₂ ≤ M s₁ t₁)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ min (s + δ) 1) :
    ∃ i < ⌊1 / δ⌋₊ + 1, M s t ≤ M ((i : ℝ) * δ) (((i : ℝ) + 2) * δ) := by
  have hδ_pos : 0 < δ := hδ.1
  set i : ℕ := ⌊s / δ⌋₊
  have hs1 : s ≤ 1 := hst.trans (ht.trans (min_le_right _ _))
  refine ⟨i, Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hs1 hδ_pos.le)),
    hM ((le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg hs hδ_pos.le))) ?_⟩
  have hs_lt : s < ((i : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one (s / δ))
  linarith [ht.trans (min_le_left _ _)]

/-- **Superexponential double limit for the Poisson sliding-window modulus**: for `Λ > 0` and
`ε > 0`, letting
`p δ v = (⌊1 / δ⌋₊ + 1) * poissonMeasure (Real.toNNReal (2 * δ * v * Λ)) (Set.Ici ⌈v * ε⌉₊)`,
the scaled logarithmic upper limit as `v → ∞` converges to `⊥` as `δ → 0⁺`. -/
theorem tendsto_limsup_poisson_modulus {Λ ε : ℝ} (hΛ : 0 < Λ) (hε : 0 < ε) :
    Tendsto
      (fun δ : ℝ ↦
        limsup
          (fun v : ℝ ↦
            ((v⁻¹ : ℝ) : EReal) *
              ENNReal.log
                (((⌊1 / δ⌋₊ + 1 : ℕ) : ℝ≥0∞) *
                  poissonMeasure (Real.toNNReal (2 * δ * v * Λ)) (Set.Ici ⌈v * ε⌉₊)))
          atTop)
      (𝓝[>] 0) (𝓝 ⊥) := by
  rw [EReal.tendsto_nhds_bot_iff_real]
  intro M
  set R : ℝ := max 1 (Real.exp ((|M| + 2) / ε + 1))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set δ₀ : ℝ := ε / (2 * Λ * R)
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < δ₀)] with δ hδ
  have hδ_pos : 0 < δ := hδ.1
  set c : ℝ := 2 * δ * Λ
  have hc_pos : 0 < c := by positivity
  have hratio_gt : R < ε / c := by
    have hmul := mul_lt_mul_of_pos_right hδ.2 (by positivity : 0 < 2 * Λ * R)
    have hsimp : δ₀ * (2 * Λ * R) = ε := by dsimp only [δ₀]; field_simp [hΛ.ne', hR_pos.ne']
    exact (lt_div_iff₀ hc_pos).mpr (by
      linarith [show c * R = δ * (2 * Λ * R) by dsimp only [c]; ring])
  have hc_lt_ε : c < ε := (one_lt_div hc_pos).mp (lt_of_le_of_lt (le_max_left _ _) hratio_gt)
  set r : ℝ := ε * Real.log (ε / c) - ε + c
  have hr_gt : |M| + 2 < r := by
    have hlogR : (|M| + 2) / ε + 1 ≤ Real.log R := by
      rw [← Real.log_exp ((|M| + 2) / ε + 1)]
      exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
    have hmul := mul_lt_mul_of_pos_left (lt_of_le_of_lt hlogR (Real.log_lt_log hR_pos hratio_gt)) hε
    have hsimp : ε * ((|M| + 2) / ε + 1) = |M| + 2 + ε := by field_simp [hε.ne']
    linarith
  set N : ℕ := ⌊1 / δ⌋₊ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hev : ∀ᶠ v : ℝ in atTop,
      ((v⁻¹ : ℝ) : EReal) *
        ENNReal.log
          (((N : ℕ) : ℝ≥0∞) *
            poissonMeasure (Real.toNNReal (2 * δ * v * Λ)) (Set.Ici ⌈v * ε⌉₊)) ≤
        ((M - 1 : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop (max 1 (Real.log (N : ℝ) + 1))] with v hv
    have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hv)
    have hμ_val : ((Real.toNNReal (2 * δ * v * Λ) : ℝ≥0) : ℝ) = c * v := by
      rw [Real.coe_toNNReal _ (by positivity)]; dsimp only [c]; ring
    have hμ_pos : 0 < Real.toNNReal (2 * δ * v * Λ) := by rw [← NNReal.coe_pos, hμ_val]; positivity
    have htail := poissonMeasure_Ici_le hμ_pos (by rw [hμ_val]; nlinarith : _ < v * ε)
    have hexp_eq :
        v * ε * Real.log (v * ε / ((Real.toNNReal (2 * δ * v * Λ) : ℝ≥0) : ℝ)) - v * ε +
            ((Real.toNNReal (2 * δ * v * Λ) : ℝ≥0) : ℝ) = v * r := by
      rw [hμ_val, show v * ε / (c * v) = ε / c by field_simp [hv_pos.ne', hc_pos.ne']]
      dsimp only [r]; ring
    rw [hexp_eq] at htail
    have hprod :
        ((N : ℕ) : ℝ≥0∞) *
            poissonMeasure (Real.toNNReal (2 * δ * v * Λ)) (Set.Ici ⌈v * ε⌉₊) ≤
          ENNReal.ofReal ((N : ℝ) * Real.exp (-(v * r))) :=
      (mul_le_mul_right htail _).trans_eq (by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)])
    have hlog_le :
        ENNReal.log
            (((N : ℕ) : ℝ≥0∞) *
              poissonMeasure (Real.toNNReal (2 * δ * v * Λ)) (Set.Ici ⌈v * ε⌉₊)) ≤
          ((Real.log (N : ℝ) - v * r : ℝ) : EReal) :=
      (ENNReal.log_monotone hprod).trans_eq (by
        rw [ENNReal.log_ofReal_of_pos (by positivity),
          Real.log_mul hN_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring_nf)
    refine (mul_le_mul_of_nonneg_left hlog_le
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr hv_pos.le))).trans ?_
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
    have hdiv_le : v⁻¹ * Real.log (N : ℝ) ≤ 1 := by
      rw [inv_mul_le_iff₀ hv_pos]; linarith [(le_max_right (1 : ℝ) (Real.log (N : ℝ) + 1)).trans hv]
    have hcancel : v⁻¹ * (Real.log (N : ℝ) - v * r) = v⁻¹ * Real.log (N : ℝ) - r := by
      field_simp [hv_pos.ne']
    rw [hcancel]; linarith [neg_abs_le M]
  exact (limsup_le_of_le (by isBoundedDefault) hev).trans_lt
    (EReal.coe_lt_coe_iff.mpr (by linarith))

end PoissonModulus

/-! ### Dynkin Lyapunov Exponential Exit Bound -/

section DynkinLyapunovExit

/-- **Dynkin Lyapunov uniform exponential exit bound**: let $U : E \to \mathbb{R}$ be continuous
with $U \ge 1$ and compact sublevel sets $\{x \mid U(x) \le \ell\}$. Suppose a family of exit
probabilities `P_exit` and stopped Lyapunov expectations `E_stop` satisfies:
1. Markov inequality `P_exit v x₀ T ρ ≤ ENNReal.ofReal (ℓ ^ (-v) * E_stop v x₀ T ρ)` whenever
   `{x | U x ≤ ℓ} ⊆ {x | ‖x‖ ≤ ρ}`, `v > 0`, and `ℓ > 0`, and
2. Stopped Dynkin estimate `E_stop v x₀ T ρ ≤ (U x₀) ^ v + T * Real.exp (b * v)` for all
   sufficiently large `v`, all `T ≥ 0`, and all `‖x₀‖ ≤ ρ`.

Then for all `α β γ : ℝ`, there exists `ρ ≥ γ` such that the uniform scaled logarithmic exit
probability over `{x₀ | ‖x₀‖ ≤ γ}` up to horizon `T = exp (β * v)` has `limsup ≤ -α`. -/
theorem lyapunov_exit_limsup_le {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {U : E → ℝ} (hU_cont : Continuous U) (hU_ge_one : ∀ x, 1 ≤ U x)
    (hU_compact : ∀ ℓ : ℝ, IsCompact {x : E | U x ≤ ℓ})
    (P_exit : ℝ → E → ℝ → ℝ → ℝ≥0∞) (E_stop : ℝ → E → ℝ → ℝ → ℝ) (b : ℝ)
    (hMarkov : ∀ (v : ℝ) (x₀ : E) (T ρ ℓ : ℝ), 0 < v → 0 < ℓ →
      ({x : E | U x ≤ ℓ} ⊆ {x : E | ‖x‖ ≤ ρ}) →
      P_exit v x₀ T ρ ≤ ENNReal.ofReal (ℓ ^ (-v) * E_stop v x₀ T ρ))
    (hDynkin : ∀ (ρ : ℝ), ∃ v₀ : ℝ, ∀ (v : ℝ) (x₀ : E) (T : ℝ),
      v₀ ≤ v → ‖x₀‖ ≤ ρ → 0 ≤ T →
      E_stop v x₀ T ρ ≤ (U x₀) ^ v + T * Real.exp (b * v))
    (α β γ : ℝ) :
    ∃ ρ : ℝ, γ ≤ ρ ∧
      limsup
        (fun v : ℝ ↦
          ((v⁻¹ : ℝ) : EReal) *
            ENNReal.log (⨆ (x₀ : E) (_ : ‖x₀‖ ≤ γ), P_exit v x₀ (Real.exp (β * v)) ρ))
        atTop ≤ -(α : EReal) := by
  obtain ⟨C', hC'⟩ :=
    ((isCompact_closedBall (0 : E) (max γ 0)).image hU_cont).isBounded.subset_closedBall (0 : ℝ)
  set C : ℝ := max 1 C'
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hU_le_C : ∀ x : E, ‖x‖ ≤ γ → U x ≤ C := fun x hx ↦ by
    have hmem := hC' (Set.mem_image_of_mem U (by
      simp only [Metric.mem_closedBall, dist_zero_right]; exact hx.trans (le_max_left _ _)))
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact (le_abs_self _).trans (hmem.trans (le_max_right _ _))
  set m : ℝ := max (Real.log C) (β + b)
  set ℓ : ℝ := Real.exp (m + α)
  have hℓ_pos : 0 < ℓ := Real.exp_pos _
  obtain ⟨ρ', hρ'⟩ := (hU_compact ℓ).isBounded.subset_closedBall (0 : E)
  set ρ : ℝ := max γ ρ'
  have hγ_le_ρ : γ ≤ ρ := le_max_left _ _
  have hsub_ρ : {x : E | U x ≤ ℓ} ⊆ {x : E | ‖x‖ ≤ ρ} := fun x hx ↦ by
    have hmem := hρ' hx
    simp only [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_right _ _)
  obtain ⟨v₀, hv₀⟩ := hDynkin ρ
  refine ⟨ρ, hγ_le_ρ, EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_⟩
  have hδ_pos : 0 < z - (-α) := sub_pos.mpr (EReal.coe_lt_coe_iff.mp (EReal.coe_neg α ▸ hz))
  set δ : ℝ := z - (-α)
  have hev : ∀ᶠ v : ℝ in atTop,
      ((v⁻¹ : ℝ) : EReal) *
        ENNReal.log (⨆ (x₀ : E) (_ : ‖x₀‖ ≤ γ), P_exit v x₀ (Real.exp (β * v)) ρ) ≤
      (z : EReal) := by
    filter_upwards [eventually_ge_atTop (max (max v₀ 1) (Real.log 2 / δ))] with v hv
    have hv_v₀ : v₀ ≤ v := ((le_max_left _ _).trans (le_max_left _ _)).trans hv
    have hv_pos : 0 < v :=
      zero_lt_one.trans_le (((le_max_right _ _).trans (le_max_left _ _)).trans hv)
    have hsup_le :
        (⨆ (x₀ : E) (_ : ‖x₀‖ ≤ γ), P_exit v x₀ (Real.exp (β * v)) ρ) ≤
          ENNReal.ofReal (2 * Real.exp (-α * v)) := by
      refine iSup₂_le fun x₀ hx₀ ↦ (hMarkov v x₀ _ ρ ℓ hv_pos hℓ_pos hsub_ρ).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hD := hv₀ v x₀ (Real.exp (β * v)) hv_v₀ (hx₀.trans hγ_le_ρ) (Real.exp_pos _).le
      have hUx₀ : (U x₀) ^ v ≤ Real.exp (m * v) :=
        (Real.rpow_le_rpow (zero_le_one.trans (hU_ge_one x₀)) (hU_le_C x₀ hx₀) hv_pos.le).trans
          ((Real.rpow_def_of_pos hC_pos v).trans_le
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hv_pos.le)))
      have hT : Real.exp (β * v) * Real.exp (b * v) ≤ Real.exp (m * v) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by have := le_max_right (Real.log C) (β + b); nlinarith)
      have hℓ_neg : ℓ ^ (-v) = Real.exp (-(m + α) * v) := by
        dsimp only [ℓ]; rw [← Real.exp_mul]; congr 1; ring
      calc
        ℓ ^ (-v) * E_stop v x₀ (Real.exp (β * v)) ρ
          ≤ ℓ ^ (-v) * (2 * Real.exp (m * v)) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hℓ_pos.le _)
        _ = 2 * (Real.exp (-(m + α) * v) * Real.exp (m * v)) := by rw [hℓ_neg]; ring
        _ = 2 * Real.exp (-α * v) := by rw [← Real.exp_add]; congr 2; ring
    have hlog_le :
        ENNReal.log (⨆ (x₀ : E) (_ : ‖x₀‖ ≤ γ), P_exit v x₀ (Real.exp (β * v)) ρ) ≤
          ((Real.log 2 - α * v : ℝ) : EReal) :=
      (ENNReal.log_monotone hsup_le).trans_eq (by
        rw [ENNReal.log_ofReal_of_pos (by positivity),
          Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]; ring_nf)
    refine (mul_le_mul_of_nonneg_left hlog_le
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr hv_pos.le))).trans ?_
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
    have hdiv_le : v⁻¹ * Real.log 2 ≤ δ := by
      rw [inv_mul_le_iff₀ hv_pos]
      linarith [(div_le_iff₀ hδ_pos).mp ((le_max_right _ _).trans hv)]
    have hcancel : v⁻¹ * (Real.log 2 - α * v) = v⁻¹ * Real.log 2 - α := by
      field_simp [hv_pos.ne']
    rw [hcancel]; linarith
  exact limsup_le_of_le (by isBoundedDefault) hev

/-- Pure-jump generator sublevel-compactness helper: if a finite-type pure-jump family satisfies
`jumpOp (Δ v) (Φ v) (fun x ↦ (U x) ^ v) x ≤ Real.exp (b * v)` whenever `v ≥ φ ‖x‖` for a monotone
threshold `φ : ℝ → ℝ`, then on every compact sublevel set `{x | U x ≤ ℓ}` there exists a uniform
radius `ρ` such that `{x | U x ≤ ℓ} ⊆ {x | ‖x‖ ≤ ρ}` and the exponential drift bound holds for all
`v ≥ φ ρ` and all `x` with `‖x‖ ≤ ρ`. -/
theorem jumpOp_rpow_le_of_compact_sublevel {E ι : Type*} [Fintype ι] [NormedAddCommGroup E]
    {U : E → ℝ} (hU_compact : ∀ ℓ : ℝ, IsCompact {x : E | U x ≤ ℓ})
    (Δ : ℝ → ι → E → E) (Φ : ℝ → ι → E → ℝ) {b : ℝ} {φ : ℝ → ℝ} (hφ : Monotone φ)
    (hdrift : ∀ (v : ℝ) (x : E), φ ‖x‖ ≤ v →
      jumpOp (Δ v) (Φ v) (fun y ↦ (U y) ^ v) x ≤ Real.exp (b * v))
    (ℓ : ℝ) :
    ∃ ρ : ℝ, ({x : E | U x ≤ ℓ} ⊆ {x : E | ‖x‖ ≤ ρ}) ∧
      ∀ (v : ℝ) (x : E), φ ρ ≤ v → ‖x‖ ≤ ρ →
        jumpOp (Δ v) (Φ v) (fun y ↦ (U y) ^ v) x ≤ Real.exp (b * v) := by
  obtain ⟨ρ, hρ⟩ := (hU_compact ℓ).isBounded.subset_closedBall (0 : E)
  refine ⟨ρ, fun x hx ↦ ?_, fun v x hv hx ↦ hdrift v x ((hφ hx).trans hv)⟩
  have hmem := hρ hx
  simp only [Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem

end DynkinLyapunovExit

/-! ### Arzelà–Ascoli Exponential Tightness Criterion on `C(unitInterval, E)` -/

section ArzelaAscoliTightness

private lemma isCompact_equicontinuous_closedBall {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E]
    {R : ℝ} {δ : ℕ → ℝ} (hδ_pos : ∀ n : ℕ, 0 < δ n) :
    IsCompact
      ({f : C(unitInterval, E) | ∀ t : unitInterval, ‖f t‖ ≤ R} ∩
        ⋂ n : ℕ, {f : C(unitInterval, E) |
          ∀ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ δ n →
            ‖f t - f s‖ ≤ 1 / ((n : ℝ) + 1)}) := by
  let A₀ : Set C(unitInterval, E) := {f | ∀ t : unitInterval, ‖f t‖ ≤ R}
  let A : ℕ → Set C(unitInterval, E) := fun n ↦
    {f | ∀ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ δ n → ‖f t - f s‖ ≤ 1 / ((n : ℝ) + 1)}
  let K : Set C(unitInterval, E) := A₀ ∩ ⋂ n : ℕ, A n
  have hA₀_closed : IsClosed A₀ := by
    have hEq : A₀ = ⋂ t : unitInterval, {f : C(unitInterval, E) | ‖f t‖ ≤ R} := by ext f; simp [A₀]
    rw [hEq]
    exact isClosed_iInter fun t ↦
      isClosed_le (continuous_norm.comp (continuous_eval_const t)) continuous_const
  have hA_closed : ∀ n : ℕ, IsClosed (A n) := fun n ↦ by
    have hEq : A n = ⋂ (s : unitInterval) (t : unitInterval)
        (_ : |(s : ℝ) - (t : ℝ)| ≤ δ n),
        {f : C(unitInterval, E) | ‖f t - f s‖ ≤ 1 / ((n : ℝ) + 1)} := by
      ext f; simp only [A, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hEq]
    exact isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_norm.comp
        ((continuous_eval_const t).sub (continuous_eval_const s))) continuous_const
  have hK_closed : IsClosed K := hA₀_closed.inter (isClosed_iInter hA_closed)
  let e := ContinuousMap.isometryEquivBoundedOfCompact unitInterval E
  let K' : Set (unitInterval →ᵇ E) := e '' K
  have hK'_closed : IsClosed K' := e.toHomeomorph.isClosed_image.mpr hK_closed
  have hK'_in : ∀ (f : unitInterval →ᵇ E) (t : unitInterval),
      f ∈ K' → f t ∈ Metric.closedBall (0 : E) R := by
    rintro f t ⟨g, hg, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact hg.1 t
  have hK'_equi : Equicontinuous ((↑) : K' → unitInterval → E) := by
    intro t₀
    rw [Metric.equicontinuousAt_iff_right]
    intro η hη
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ n, hδ_pos n, fun t ht ⟨f, hf⟩ ↦ ?_⟩
    rcases hf with ⟨g, hg, rfl⟩
    have hdist : |(t : ℝ) - (t₀ : ℝ)| ≤ δ n := by
      simpa only [Subtype.dist_eq, Real.dist_eq] using ht.le
    have hle : ‖g t₀ - g t‖ ≤ 1 / ((n : ℝ) + 1) := (Set.mem_iInter.mp hg.2) n t t₀ hdist
    calc
      dist (e g t₀) (e g t) = ‖g t₀ - g t‖ := by rw [dist_eq_norm]; rfl
      _ ≤ 1 / ((n : ℝ) + 1) := hle
      _ < η := hn
  have hK'_cpt : IsCompact K' :=
    BoundedContinuousFunction.arzela_ascoli₂ (Metric.closedBall (0 : E) R)
      (isCompact_closedBall 0 R) K' hK'_closed hK'_in hK'_equi
  have hK_eq : K = e.symm '' K' := by ext f; simp [K']
  rw [show A₀ ∩ ⋂ n : ℕ, A n = K from rfl, hK_eq]
  exact hK'_cpt.image e.symm.continuous

/-- **General-filter Arzelà–Ascoli exponential tightness criterion on `C(unitInterval, E)`**:
on a proper real normed space `E`, if `μ : ι → Measure C(unitInterval, E)` along a filter `l`
with speed `ε : ι → ℝ≥0` (`Tendsto ε l (𝓝 0)` and eventually `0 < ε i`) satisfies
1. uniform-norm confinement at every exponential scale (`hbound`), and
2. uniform-on-a-filter-set modulus tail decay (`hmod`: there exists `S ∈ l` such that for every
   `η > 0` and rate `L : ℝ`, some `δ > 0` gives `μ i {∃ |s - t| ≤ δ, η ≤ ‖f t - f s‖} ≤
   ENNReal.ofReal (exp (-L / ε i))` for all `i ∈ S`),
then `TauCeti.Probability.IsExponentiallyTight l ε μ`. -/
theorem isExponentiallyTight_continuousMap_of_modulus_uniform {ι E : Type*}
    [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace C(unitInterval, E)]
    {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (μ : ι → Measure C(unitInterval, E))
    (hbound : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
      limsup (fun i ↦ ((ε i : ℝ) : EReal) *
        ENNReal.log (μ i {f : C(unitInterval, E) | ∃ t : unitInterval, R < ‖f t‖})) l ≤
        -(M : EReal))
    (hmod : ∃ S ∈ l, ∀ η : ℝ, 0 < η → ∀ L : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ i ∈ S, μ i {f : C(unitInterval, E) |
        ∃ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ δ ∧ η ≤ ‖f t - f s‖} ≤
        ENNReal.ofReal (Real.exp (-L / (ε i : ℝ)))) :
    TauCeti.Probability.IsExponentiallyTight l ε μ := by
  rw [TauCeti.Probability.isExponentiallyTight_def]
  rcases eq_or_neBot l with rfl | hl
  · intro M; exact ⟨∅, isCompact_empty, by simp [← EReal.coe_neg]⟩
  obtain ⟨S, hS_mem, hS_mod⟩ := hmod
  intro M
  obtain ⟨R, _, hR_lim⟩ := hbound ((M : ℝ) + 2)
  have hmod_choice : ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ i ∈ S, μ i {f : C(unitInterval, E) |
        ∃ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ δ ∧
          (1 / ((n : ℝ) + 1)) ≤ ‖f t - f s‖} ≤
        ENNReal.ofReal (Real.exp (-(((M : ℝ) + 2 + (n : ℝ)) / (ε i : ℝ)))) := fun n ↦ by
    obtain ⟨δ, hδ_pos, hδ⟩ := hS_mod (1 / ((n : ℝ) + 1)) (by positivity) ((M : ℝ) + 2 + (n : ℝ))
    refine ⟨δ, hδ_pos, fun i hi ↦ (hδ i hi).trans_eq ?_⟩
    congr 2; ring
  choose δ hδ_pos hδ_le using hmod_choice
  let A₀ : Set C(unitInterval, E) := {f | ∀ t : unitInterval, ‖f t‖ ≤ R}
  let A : ℕ → Set C(unitInterval, E) := fun n ↦
    {f | ∀ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ δ n → ‖f t - f s‖ ≤ 1 / ((n : ℝ) + 1)}
  let K : Set C(unitInterval, E) := A₀ ∩ ⋂ n : ℕ, A n
  refine ⟨K, isCompact_equicontinuous_closedBall hδ_pos, ?_⟩
  let B₀ : Set C(unitInterval, E) := {f | ∃ t : unitInterval, R < ‖f t‖}
  let B : ℕ → Set C(unitInterval, E) := fun n ↦
    {f | ∃ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ δ n ∧ (1 / ((n : ℝ) + 1)) ≤ ‖f t - f s‖}
  have hKc_sub : Kᶜ ⊆ B₀ ∪ ⋃ n : ℕ, B n := fun f hf ↦ by
    by_cases h0 : f ∈ A₀
    · right
      have hnot_all : ¬ ∀ n : ℕ, f ∈ A n := fun hall ↦ hf ⟨h0, Set.mem_iInter.mpr hall⟩
      push Not at hnot_all
      obtain ⟨n, hn⟩ := hnot_all
      simp only [A, Set.mem_ofPred_eq, not_forall, not_le] at hn
      obtain ⟨s, t, hst, hlt⟩ := hn
      exact Set.mem_iUnion.mpr ⟨n, s, t, hst, hlt.le⟩
    · left; simp only [A₀, Set.mem_ofPred_eq, not_forall, not_le] at h0; exact h0
  have hR_ev : ∀ᶠ i in l,
      ((ε i : ℝ) : EReal) * ENNReal.log (μ i B₀) < -(((M : ℝ) + 3 / 2 : ℝ) : EReal) :=
    eventually_lt_of_limsup_lt (hR_lim.trans_lt (by
      rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith))
  have hε_small : ∀ᶠ i in l, (ε i : ℝ) < min 1 ((1 / 2) / (Real.log 3 + 1)) := by
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    exact (tendsto_order.1 (NNReal.tendsto_coe.2 hε)).2 _ (by positivity)
  have hev : ∀ᶠ i in l,
      ((ε i : ℝ) : EReal) * ENNReal.log (μ i Kᶜ) ≤ -(((M : ℝ) + 1 : ℝ) : EReal) := by
    filter_upwards [hS_mem, hε_pos, hR_ev, hε_small] with i hiS hi_pos hiR hi_sm
    have he_pos : (0 : ℝ) < (ε i : ℝ) := NNReal.coe_pos.2 hi_pos
    have he_lt_one : (ε i : ℝ) < 1 := hi_sm.trans_le (min_le_left _ _)
    have he_log3 : (ε i : ℝ) * Real.log 3 ≤ 1 / 2 := by
      have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have h2 := (lt_div_iff₀ (by linarith : 0 < Real.log 3 + 1)).mp
        (hi_sm.trans_le (min_le_right _ _))
      nlinarith
    have hB0_le : μ i B₀ ≤ ENNReal.ofReal (Real.exp (-((M : ℝ) + 3 / 2) / (ε i : ℝ))) := by
      rw [← ENNReal.log_le_log_iff, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
      by_contra hlt; push Not at hlt
      have hmul := mul_le_mul_of_nonneg_left hlt.le (EReal.coe_nonneg.mpr he_pos.le)
      have heq : ((ε i : ℝ) : EReal) * ((-((M : ℝ) + 3 / 2) / (ε i : ℝ) : ℝ) : EReal) =
          -(((M : ℝ) + 3 / 2 : ℝ) : EReal) := by
        rw [← EReal.coe_mul, ← EReal.coe_neg]; congr 1; field_simp [he_pos.ne']
      rw [heq] at hmul; exact not_le_of_gt hiR hmul
    set q : ℝ := Real.exp (-(1 : ℝ) / (ε i : ℝ))
    have hq_le_half : q ≤ 1 / 2 := by
      have h1 : -(1 : ℝ) / (ε i : ℝ) ≤ -1 := (div_le_iff₀ he_pos).mpr (by linarith)
      refine (Real.exp_le_exp.mpr h1).trans ?_
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hq_lt_one : q < 1 := hq_le_half.trans_lt (by norm_num)
    have htsum_eq :
        (∑' n : ℕ, ENNReal.ofReal (Real.exp (-(((M : ℝ) + 2 + (n : ℝ)) / (ε i : ℝ))))) =
          ENNReal.ofReal (Real.exp (-((M : ℝ) + 2) / (ε i : ℝ)) * (1 - q)⁻¹) := by
      have hterm : ∀ n : ℕ,
          Real.exp (-(((M : ℝ) + 2 + (n : ℝ)) / (ε i : ℝ))) =
            Real.exp (-((M : ℝ) + 2) / (ε i : ℝ)) * q ^ n := fun n ↦ by
        dsimp only [q]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          ((summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt_one).mul_left _),
        tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hq_lt_one]
    have hsum_le :
        (∑' n : ℕ, μ i (B n)) ≤
          ENNReal.ofReal (2 * Real.exp (-((M : ℝ) + 3 / 2) / (ε i : ℝ))) :=
      (tsum_le_tsum (fun n ↦ hδ_le n i hiS)).trans <| htsum_eq.trans_le <|
        ENNReal.ofReal_le_ofReal <| by
          have hinv_le : (1 - q)⁻¹ ≤ 2 :=
            (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
          have hexp_le :
              Real.exp (-((M : ℝ) + 2) / (ε i : ℝ)) ≤
                Real.exp (-((M : ℝ) + 3 / 2) / (ε i : ℝ)) :=
            Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) he_pos.le)
          linarith [mul_le_mul hexp_le hinv_le (inv_nonneg.mpr (by linarith)) (Real.exp_pos _).le]
    have hKc_le : μ i Kᶜ ≤ ENNReal.ofReal (3 * Real.exp (-((M : ℝ) + 3 / 2) / (ε i : ℝ))) := by
      calc
        μ i Kᶜ ≤ μ i (B₀ ∪ ⋃ n : ℕ, B n) := measure_mono hKc_sub
        _ ≤ μ i B₀ + μ i (⋃ n : ℕ, B n) := measure_union_le _ _
        _ ≤ μ i B₀ + ∑' n : ℕ, μ i (B n) := add_le_add_right (measure_iUnion_le B) _
        _ ≤ ENNReal.ofReal (Real.exp (-((M : ℝ) + 3 / 2) / (ε i : ℝ))) +
              ENNReal.ofReal (2 * Real.exp (-((M : ℝ) + 3 / 2) / (ε i : ℝ))) :=
              add_le_add hB0_le hsum_le
        _ = ENNReal.ofReal (3 * Real.exp (-((M : ℝ) + 3 / 2) / (ε i : ℝ))) := by
              rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]; congr 1; ring
    have hlog_Kc :
        ENNReal.log (μ i Kᶜ) ≤ ((Real.log 3 - ((M : ℝ) + 3 / 2) / (ε i : ℝ) : ℝ) : EReal) :=
      (ENNReal.log_monotone hKc_le).trans_eq (by
        rw [ENNReal.log_ofReal_of_pos (by positivity),
          Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]; ring_nf)
    refine (mul_le_mul_of_nonneg_left hlog_Kc (EReal.coe_nonneg.mpr he_pos.le)).trans ?_
    rw [← EReal.coe_mul, ← EReal.coe_neg, EReal.coe_le_coe_iff]
    have hcancel :
        (ε i : ℝ) * (Real.log 3 - ((M : ℝ) + 3 / 2) / (ε i : ℝ)) =
          (ε i : ℝ) * Real.log 3 - ((M : ℝ) + 3 / 2) := by field_simp [he_pos.ne']
    rw [hcancel]; linarith
  exact (limsup_le_of_le (by isBoundedDefault) hev).trans_lt
    (by rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith)

/-- **Cofinite-filter Arzelà–Ascoli exponential tightness criterion on `C(unitInterval, E)`**:
for any filter `l` satisfying `cofinite ≤ l` (for example `atTop : Filter ℕ`) and any family of
finite Borel measures `μ : ι → Measure C(unitInterval, E)` on a proper real normed space `E`,
uniform-norm confinement plus pointwise-in-$\eta$ `limsup` modulus tails imply
`TauCeti.Probability.IsExponentiallyTight l ε μ`. -/
theorem isExponentiallyTight_continuousMap_of_modulus_of_cofinite_le {ι E : Type*}
    [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace C(unitInterval, E)] [BorelSpace C(unitInterval, E)]
    {l : Filter ι} (hl_cof : cofinite ≤ l) {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (μ : ι → Measure C(unitInterval, E)) [∀ i, IsFiniteMeasure (μ i)]
    (hbound : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
      limsup (fun i ↦ ((ε i : ℝ) : EReal) *
        ENNReal.log (μ i {f : C(unitInterval, E) | ∃ t : unitInterval, R < ‖f t‖})) l ≤
        -(M : EReal))
    (hmod : ∀ η : ℝ, 0 < η → ∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧
      limsup (fun i ↦ ((ε i : ℝ) : EReal) *
        ENNReal.log (μ i {f : C(unitInterval, E) |
          ∃ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ δ ∧ η ≤ ‖f t - f s‖})) l ≤
        -(M : EReal)) :
    TauCeti.Probability.IsExponentiallyTight l ε μ := by
  classical
  refine isExponentiallyTight_continuousMap_of_modulus_uniform hε hε_pos μ hbound ?_
  refine ⟨{i : ι | 0 < ε i}, hε_pos, fun η hη L ↦ ?_⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lim⟩ := hmod η hη (L + 1)
  have hev : ∀ᶠ i in l,
      ((ε i : ℝ) : EReal) * ENNReal.log (μ i {f : C(unitInterval, E) |
        ∃ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ δ₀ ∧ η ≤ ‖f t - f s‖}) <
        -((L : ℝ) : EReal) :=
    eventually_lt_of_limsup_lt (hδ₀_lim.trans_lt (by
      rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith))
  set S_ev : Set ι := {i : ι |
    ((ε i : ℝ) : EReal) * ENNReal.log (μ i {f : C(unitInterval, E) |
      ∃ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ δ₀ ∧ η ≤ ‖f t - f s‖}) <
      -((L : ℝ) : EReal)}
  have hbad_fin : ({i : ι | 0 < ε i} \ S_ev).Finite :=
    (hl_cof hev).subset (Set.sdiff_subset_compl _ _)
  let U : ℕ → Set C(unitInterval, E) := fun m ↦
    {f | ∃ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ 1 / ((m : ℝ) + 1) ∧ η / 2 < ‖f t - f s‖}
  have hU_open : ∀ m : ℕ, IsOpen (U m) := fun m ↦ by
    have hEq : U m = ⋃ (s : unitInterval) (t : unitInterval)
        (_ : |(s : ℝ) - (t : ℝ)| ≤ 1 / ((m : ℝ) + 1)),
        {f : C(unitInterval, E) | η / 2 < ‖f t - f s‖} := by
      ext f; simp only [U, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    rw [hEq]
    exact isOpen_iUnion fun s ↦ isOpen_iUnion fun t ↦ isOpen_iUnion fun _ ↦
      isOpen_lt continuous_const
        (continuous_norm.comp ((continuous_eval_const t).sub (continuous_eval_const s)))
  have hU_anti : Antitone U := fun m₁ m₂ hm f ⟨s, t, hst, hnorm⟩ ↦
    ⟨s, t, hst.trans (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hm 1)), hnorm⟩
  have hU_iInter : (⋂ m : ℕ, U m) = ∅ := by
    ext f
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨δf, hδf_pos, hδf⟩ :=
      Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous f.continuous)
        (η / 2) (half_pos hη)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδf_pos
    refine ⟨m, ?_⟩
    rintro ⟨s, t, hst, hnorm⟩
    have hlt := hδf (by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]; exact hst.trans_lt hm : dist t s < δf)
    rw [dist_eq_norm] at hlt; linarith
  have hbad_choice : ∀ i : ι, 0 < ε i →
      ∃ m : ℕ, μ i (U m) ≤ ENNReal.ofReal (Real.exp (-L / (ε i : ℝ))) := fun i _ ↦ by
    have htend : Tendsto (fun m : ℕ ↦ μ i (U m)) atTop (𝓝 (μ i (⋂ m : ℕ, U m))) :=
      tendsto_measure_iInter_atTop (fun m ↦ (hU_open m).measurableSet.nullMeasurableSet) hU_anti
        ⟨0, measure_ne_top (μ i) (U 0)⟩
    rw [hU_iInter, measure_empty] at htend
    obtain ⟨m, hm⟩ := ((tendsto_order.1 htend).2 _
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _))).exists
    exact ⟨m, hm.le⟩
  let m_fn : ι → ℕ := fun i ↦ if h : 0 < ε i then (hbad_choice i h).choose else 0
  let M_fin : ℕ := hbad_fin.toFinset.sup m_fn
  set δ : ℝ := min δ₀ (1 / ((M_fin : ℝ) + 1))
  refine ⟨δ, lt_min hδ₀_pos (by positivity), fun i hi_pos ↦ ?_⟩
  have hi_pos' : 0 < ε i := hi_pos
  have he_pos : (0 : ℝ) < (ε i : ℝ) := NNReal.coe_pos.2 hi_pos'
  by_cases hiS : i ∈ S_ev
  · have hsub :
        {f : C(unitInterval, E) |
          ∃ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ δ ∧ η ≤ ‖f t - f s‖} ⊆
        {f : C(unitInterval, E) |
          ∃ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ δ₀ ∧ η ≤ ‖f t - f s‖} :=
      fun _ ⟨s, t, hst, hnorm⟩ ↦ ⟨s, t, hst.trans (min_le_left _ _), hnorm⟩
    refine (measure_mono hsub).trans ?_
    rw [← ENNReal.log_le_log_iff, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
    by_contra hlt; push Not at hlt
    have hmul := mul_le_mul_of_nonneg_left hlt.le (EReal.coe_nonneg.mpr he_pos.le)
    have heq : ((ε i : ℝ) : EReal) * ((-L / (ε i : ℝ) : ℝ) : EReal) = -((L : ℝ) : EReal) := by
      rw [← EReal.coe_mul, ← EReal.coe_neg]; congr 1; field_simp [he_pos.ne']
    rw [heq] at hmul; exact not_le_of_gt hiS hmul
  · have hm_le : m_fn i ≤ M_fin :=
      Finset.le_sup (f := m_fn) (hbad_fin.mem_toFinset.mpr ⟨hi_pos, hiS⟩)
    have hspec : μ i (U (m_fn i)) ≤ ENNReal.ofReal (Real.exp (-L / (ε i : ℝ))) := by
      dsimp only [m_fn]; rw [dite_eq_left hi_pos']; exact (hbad_choice i hi_pos').choose_spec
    have hsub :
        {f : C(unitInterval, E) |
          ∃ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ δ ∧ η ≤ ‖f t - f s‖} ⊆ U (m_fn i) :=
      fun _ ⟨s, t, hst, hnorm⟩ ↦
        ⟨s, t, hst.trans ((min_le_right _ _).trans (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hm_le 1))), by linarith⟩
    exact (measure_mono hsub).trans hspec

/-- **Sequential Arzelà–Ascoli exponential tightness criterion on `C(unitInterval, E)`**:
for a sequence of finite Borel measures `μ : ℕ → Measure C(unitInterval, E)` on a proper real
normed space `E` with speed `ε : ℕ → ℝ≥0` (`Tendsto ε atTop (𝓝 0)` and eventually `0 < ε n`),
uniform-norm confinement plus equicontinuity modulus tails at every exponential scale imply
`TauCeti.Probability.IsExponentiallyTight atTop ε μ`. -/
theorem isExponentiallyTight_continuousMap_of_modulus {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace C(unitInterval, E)] [BorelSpace C(unitInterval, E)]
    {ε : ℕ → ℝ≥0} (hε : Tendsto ε atTop (𝓝 0)) (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (μ : ℕ → Measure C(unitInterval, E)) [∀ n, IsFiniteMeasure (μ n)]
    (hbound : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
      limsup (fun n ↦ ((ε n : ℝ) : EReal) *
        ENNReal.log (μ n {f : C(unitInterval, E) | ∃ t : unitInterval, R < ‖f t‖})) atTop ≤
        -(M : EReal))
    (hmod : ∀ η : ℝ, 0 < η → ∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧
      limsup (fun n ↦ ((ε n : ℝ) : EReal) *
        ENNReal.log (μ n {f : C(unitInterval, E) |
          ∃ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ δ ∧ η ≤ ‖f t - f s‖})) atTop ≤
        -(M : EReal)) :
    TauCeti.Probability.IsExponentiallyTight atTop ε μ :=
  isExponentiallyTight_continuousMap_of_modulus_of_cofinite_le
    (Nat.cofinite_eq_atTop.le) hε hε_pos μ hbound hmod

/-- **Sharpness counterexample along `atTop : Filter ℝ`**: along the continuous index filter
`atTop : Filter ℝ` (which does not dominate `cofinite`), there exists a family of probability
Dirac measures `μ : ℝ → Measure C(unitInterval, ℝ)` with speed `ε v = Real.toNNReal v⁻¹`
satisfying both uniform-norm confinement (`limsup = ⊥`) and pointwise-in-$\eta$ modulus-of-
continuity tail decay (`limsup = ⊥`), yet failing `TauCeti.Probability.IsExponentiallyTight`. -/
theorem exists_not_isExponentiallyTight_continuousMap_atTop_real :
    ∃ (ε : ℝ → ℝ≥0) (μ : ℝ → Measure C(unitInterval, ℝ)),
      Tendsto ε atTop (𝓝 0) ∧ (∀ᶠ v in atTop, 0 < ε v) ∧
      (∀ v, IsProbabilityMeasure (μ v)) ∧
      (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
        limsup (fun v ↦ ((ε v : ℝ) : EReal) *
          ENNReal.log (μ v {f : C(unitInterval, ℝ) | ∃ t : unitInterval, R < ‖f t‖})) atTop ≤
          -(M : EReal)) ∧
      (∀ η : ℝ, 0 < η → ∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧
        limsup (fun v ↦ ((ε v : ℝ) : EReal) *
          ENNReal.log (μ v {f : C(unitInterval, ℝ) |
            ∃ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ δ ∧ η ≤ ‖f t - f s‖})) atTop ≤
          -(M : EReal)) ∧
      ¬ TauCeti.Probability.IsExponentiallyTight atTop ε μ := by
  let ε : ℝ → ℝ≥0 := fun v ↦ Real.toNNReal v⁻¹
  let f : ℝ → C(unitInterval, ℝ) := fun v ↦
    if hv : 1 ≤ v ∧ (⌊v⌋₊ : ℝ) < v then
      ⟨fun t ↦ (1 / (⌊v⌋₊ : ℝ)) * Real.sin ((t : ℝ) / (v - (⌊v⌋₊ : ℝ))), by fun_prop⟩
    else 0
  let μ : ℝ → Measure C(unitInterval, ℝ) := fun v ↦ Measure.dirac (f v)
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    refine tendsto_inv_atTop_zero.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
    dsimp only [ε]; rw [Real.coe_toNNReal _ (inv_nonneg.mpr (by linarith))]
  have hε_pos : ∀ᶠ v : ℝ in atTop, 0 < ε v := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    rw [← NNReal.coe_pos, Real.coe_toNNReal _ (inv_nonneg.mpr hv.le)]; exact inv_pos.mpr hv
  have hf_bound : ∀ v : ℝ, ∀ t : unitInterval, ‖f v t‖ ≤ 1 := fun v t ↦ by
    dsimp only [f]
    split_ifs with hv
    · have hfl_ge : (1 : ℝ) ≤ (⌊v⌋₊ : ℝ) := by
        exact_mod_cast (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hv.1)
      change |(1 / (⌊v⌋₊ : ℝ)) * Real.sin ((t : ℝ) / (v - (⌊v⌋₊ : ℝ)))| ≤ 1
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul (div_le_one_of_le₀ hfl_ge (by positivity)) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · simp
  have hdirac_zero : ∀ (v : ℝ) (S : Set C(unitInterval, ℝ)), f v ∉ S → μ v S = 0 := fun v S hnot ↦
    le_antisymm ((measure_mono (Set.subset_compl_singleton_iff.mpr hnot)).trans (by
      simp [μ, Measure.dirac_apply' _ (MeasurableSet.compl (measurableSet_singleton _))])) bot_le
  refine ⟨ε, μ, hε_tend, hε_pos, fun _ ↦ inferInstance, ?_, ?_, ?_⟩
  · intro M; refine ⟨2, by norm_num, ?_⟩
    have hzero : ∀ᶠ v : ℝ in atTop,
        ((ε v : ℝ) : EReal) *
          ENNReal.log (μ v {g : C(unitInterval, ℝ) | ∃ t : unitInterval, 2 < ‖g t‖}) = ⊥ := by
      filter_upwards [hε_pos] with v hv
      have hnot : f v ∉ {g : C(unitInterval, ℝ) | ∃ t : unitInterval, 2 < ‖g t‖} := by
        rintro ⟨t, ht⟩; linarith [hf_bound v t]
      rw [hdirac_zero v _ hnot, ENNReal.log_zero,
        EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 hv))]
    rw [limsup_congr hzero, limsup_const_bot]; exact bot_le
  · intro η hη M; refine ⟨1, zero_lt_one, ?_⟩
    have hzero : ∀ᶠ v : ℝ in atTop,
        ((ε v : ℝ) : EReal) *
          ENNReal.log (μ v {g : C(unitInterval, ℝ) |
            ∃ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ 1 ∧ η ≤ ‖g t - g s‖}) = ⊥ := by
      filter_upwards [hε_pos, eventually_ge_atTop (max 1 (2 / η + 2))] with v hv hv_big
      have hvη : 2 / η + 2 ≤ v := (le_max_right _ _).trans hv_big
      have hnot : f v ∉ {g : C(unitInterval, ℝ) |
          ∃ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ 1 ∧ η ≤ ‖g t - g s‖} := by
        rintro ⟨s, t, _, hnorm⟩; dsimp only [f] at hnorm
        split_ifs at hnorm with hcond
        · have hfl_gt : 2 / η < (⌊v⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one v]
          have hfl_pos : (0 : ℝ) < (⌊v⌋₊ : ℝ) := lt_trans (by positivity) hfl_gt
          have h2div : 2 / (⌊v⌋₊ : ℝ) < η :=
            (div_lt_iff₀ hfl_pos).mpr (by linarith [(div_lt_iff₀ hη).mp hfl_gt])
          have hle_pt : ∀ u : unitInterval,
              |(1 / (⌊v⌋₊ : ℝ)) * Real.sin ((u : ℝ) / (v - (⌊v⌋₊ : ℝ)))| ≤ 1 / (⌊v⌋₊ : ℝ) :=
            fun u ↦ by
              rw [abs_mul, abs_of_nonneg (by positivity)]
              exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
          change η ≤ |(1 / (⌊v⌋₊ : ℝ)) * Real.sin ((t : ℝ) / (v - (⌊v⌋₊ : ℝ))) -
            (1 / (⌊v⌋₊ : ℝ)) * Real.sin ((s : ℝ) / (v - (⌊v⌋₊ : ℝ)))| at hnorm
          have htri : _ ≤ 2 / (⌊v⌋₊ : ℝ) :=
            (abs_sub _ _).trans <| (add_le_add (hle_pt t) (hle_pt s)).trans_eq (by ring)
          linarith
        · simp at hnorm; linarith
      rw [hdirac_zero v _ hnot, ENNReal.log_zero,
        EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 hv))]
    rw [limsup_congr hzero, limsup_const_bot]; exact bot_le
  · intro htight
    obtain ⟨K, hK_cpt, hK_lim⟩ := (TauCeti.Probability.isExponentiallyTight_def _ _ _).mp htight 1
    have hK_equi : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
        ∀ g ∈ K, ∀ t : unitInterval, (t : ℝ) ≤ δ → ‖g t - g 0‖ < η := fun η hη ↦ by
      obtain ⟨F, _, hF_fin, hF_cov⟩ :=
        finite_cover_balls_of_compact hK_cpt (by linarith : 0 < η / 3)
      have hcont_at : ∀ g : C(unitInterval, ℝ), ∃ δg : ℝ, 0 < δg ∧
          ∀ t : unitInterval, (t : ℝ) ≤ δg → ‖g t - g 0‖ < η / 3 := fun g ↦ by
        obtain ⟨δg, hδg_pos, hδg⟩ :=
          Metric.continuousAt_iff.mp g.continuous.continuousAt (η / 3) (by linarith)
        refine ⟨δg / 2, half_pos hδg_pos, fun t ht ↦ ?_⟩
        have hdt : dist t 0 < δg := by
          rw [Subtype.dist_eq, Real.dist_eq]; change |(t : ℝ) - 0| < δg
          rw [sub_zero, abs_of_nonneg t.2.1]; linarith
        simpa [dist_eq_norm] using hδg hdt
      choose δg hδg_pos hδg using hcont_at
      by_cases hFe : F = ∅
      · exact ⟨1, zero_lt_one, fun g hg ↦ by have := hF_cov hg; simp [hFe] at this⟩
      · have hF_ne : hF_fin.toFinset.Nonempty := by
          rwa [Set.Finite.toFinset_nonempty, Set.nonempty_iff_ne_empty]
        refine ⟨hF_fin.toFinset.inf' hF_ne δg,
          (Finset.lt_inf'_iff hF_ne).mpr fun g _ ↦ hδg_pos g, fun g hg t ht ↦ ?_⟩
        have hmem := hF_cov hg
        simp only [Set.mem_iUnion, Metric.mem_ball] at hmem
        obtain ⟨c, hcF, hdist_gc⟩ := hmem
        have h1 : ‖g t - c t‖ < η / 3 := (ContinuousMap.dist_apply_le_dist t).trans_lt hdist_gc
        have h2 : ‖c 0 - g 0‖ < η / 3 := by
          rw [norm_sub_rev]; exact (ContinuousMap.dist_apply_le_dist 0).trans_lt hdist_gc
        have h3 : ‖c t - c 0‖ < η / 3 :=
          hδg c t (ht.trans (Finset.inf'_le δg (hF_fin.mem_toFinset.mpr hcF)))
        calc
          ‖g t - g 0‖ = ‖(g t - c t) + (c t - c 0) + (c 0 - g 0)‖ := by congr 1; abel
          _ ≤ ‖g t - c t‖ + ‖c t - c 0‖ + ‖c 0 - g 0‖ :=
              (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
          _ < η := by linarith
    have hfreq : ∃ᶠ v : ℝ in atTop,
        (0 : EReal) ≤ ((ε v : ℝ) : EReal) * ENNReal.log (μ v Kᶜ) := by
      rw [frequently_atTop]; intro B
      set n : ℕ := max 1 (Nat.ceil B)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left 1 ⌈B⌉₊
      have hnB : B ≤ (n : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast le_max_right 1 ⌈B⌉₊)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      obtain ⟨δn, hδn_pos, hδn⟩ := hK_equi (1 / (2 * (n : ℝ))) (by positivity)
      set r : ℝ := min (1 / 2) (δn / Real.pi)
      have hr_pos : 0 < r := lt_min (by norm_num) (div_pos hδn_pos Real.pi_pos)
      have hr_half : r ≤ 1 / 2 := min_le_left _ _
      set v : ℝ := (n : ℝ) + r
      have hfloor_v : ⌊v⌋₊ = n := (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩
      have hcond : 1 ≤ v ∧ (⌊v⌋₊ : ℝ) < v := by rw [hfloor_v]; exact ⟨by linarith, by linarith⟩
      set t₀_val : ℝ := r * (Real.pi / 2)
      have ht₀_mem : t₀_val ∈ unitInterval := by
        refine ⟨by positivity, ?_⟩
        have hmul : t₀_val ≤ (1 / 2) * (4 / 2) :=
          mul_le_mul hr_half (by linarith [Real.pi_le_four]) (by positivity) (by norm_num)
        linarith
      have ht₀_le_δ : t₀_val ≤ δn := by
        have h1 : t₀_val ≤ (δn / Real.pi) * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        have hsimp : δn / Real.pi * (Real.pi / 2) = δn / 2 := by field_simp [Real.pi_pos.ne']
        linarith
      have hfv_notK : f v ∉ K := by
        intro hmem
        have hlt := hδn (f v) hmem ⟨t₀_val, ht₀_mem⟩ ht₀_le_δ
        dsimp only [f] at hlt; rw [dite_eq_left hcond] at hlt
        have hsub_eq : v - (⌊v⌋₊ : ℝ) = r := by rw [hfloor_v]; dsimp only [v]; ring
        have hvalt : (1 / (⌊v⌋₊ : ℝ)) * Real.sin (t₀_val / (v - (⌊v⌋₊ : ℝ))) = 1 / (n : ℝ) := by
          rw [hsub_eq, hfloor_v, show t₀_val / r = Real.pi / 2 by
            dsimp only [t₀_val]; field_simp [hr_pos.ne'], Real.sin_pi_div_two, mul_one]
        change |(1 / (⌊v⌋₊ : ℝ)) * Real.sin (t₀_val / (v - (⌊v⌋₊ : ℝ))) -
          (1 / (⌊v⌋₊ : ℝ)) * Real.sin ((0 : ℝ) / (v - (⌊v⌋₊ : ℝ)))| < 1 / (2 * (n : ℝ)) at hlt
        rw [hvalt, zero_div, Real.sin_zero, mul_zero, sub_zero, abs_of_pos (by positivity)] at hlt
        have hbad : 1 / (2 * (n : ℝ)) < 1 / (n : ℝ) :=
          (one_div_lt_one_div (by positivity) hn_pos).mpr (by linarith)
        linarith
      have hμ_one : μ v Kᶜ = 1 := by
        dsimp only [μ]
        rw [Measure.dirac_apply' _ hK_cpt.isClosed.isOpen_compl.measurableSet]; simp [hfv_notK]
      exact ⟨v, by linarith, by simp [hμ_one]⟩
    have hge0 := le_limsup_of_frequently_le hfreq (by isBoundedDefault)
    have hlt0 : limsup (fun v ↦ ((ε v : ℝ) : EReal) * ENNReal.log (μ v Kᶜ)) atTop < (0 : EReal) :=
      hK_lim.trans (by rw [← EReal.coe_neg]; exact EReal.coe_lt_coe_iff.mpr (by norm_num))
    exact not_le_of_gt hlt0 hge0

end ArzelaAscoliTightness

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for `StepPath`: a one-jump real step path jumping from `0` to `2` at
`t = 1 / 2` satisfies `‖p.eval (1 / 4) - p.linearInterp (1 / 4)‖ = 1 ≤ 2`, with exact midpoint
interpolation value `1` and jump count `1` on `[0, 1]`. -/
theorem exists_stepPath_interp_witness :
    ∃ p : StepPath ℝ, p.numJumps = 1 ∧
      (∀ k : Fin p.numJumps, ‖p.val k.succ - p.val k.castSucc‖ ≤ 2) ∧
      p.eval ⟨1 / 4, by norm_num⟩ = 0 ∧ p.linearInterp ⟨1 / 4, by norm_num⟩ = 1 ∧
      ‖p.eval ⟨1 / 4, by norm_num⟩ - p.linearInterp ⟨1 / 4, by norm_num⟩‖ = 1 ∧
      p.jumpCount 0 1 = 1 := by
  let p : StepPath ℝ :=
    { numJumps := 1, jumpTime := fun _ ↦ 1 / 2, strictMono_jumpTime := fun a b hab ↦ by omega,
      jumpTime_pos := fun _ ↦ by norm_num, jumpTime_lt_one := fun _ ↦ by norm_num, val := ![0, 2] }
  have hact : p.activeIdx (1 / 4) = 0 := by
    refine p.activeIdx_eq_of_mem_Ico 0 (by simp [p]) ?_
    rw [show (0 : Fin 2).succ = (0 : Fin 1).succ.castSucc from Fin.ext rfl,
      StepPath.sentinel_succ_castSucc]; norm_num [p]
  have heval : p.eval ⟨1 / 4, by norm_num⟩ = 0 := by rw [StepPath.eval_apply, hact]; simp [p]
  have hinterp : p.linearInterp ⟨1 / 4, by norm_num⟩ = 1 := by
    rw [StepPath.linearInterp_apply, StepPath.linearInterpFun_def, Fin.sum_univ_one]
    have hsent0 : p.sentinel (0 : Fin 1).castSucc.castSucc = 0 := by
      rw [show (0 : Fin 1).castSucc.castSucc = 0 from Fin.ext rfl, StepPath.sentinel_zero]
    have hsent1 : p.sentinel (0 : Fin 1).castSucc.succ = 1 / 2 := by
      rw [show (0 : Fin 1).castSucc.succ = (0 : Fin 1).succ.castSucc from Fin.ext rfl,
        StepPath.sentinel_succ_castSucc]
    rw [hsent0, hsent1]; norm_num [p]
  have hjc : p.jumpCount 0 1 = 1 := by
    classical
    rw [StepPath.jumpCount_def]
    have hfilt : (Finset.univ.filter fun i : Fin 1 ↦ (0 : ℝ) ≤ p.jumpTime i ∧ p.jumpTime i ≤ 1) =
        Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; norm_num [p]
    rw [hfilt]; simp
  refine ⟨p, rfl, fun k ↦ by fin_cases k; norm_num [p], heval, hinterp,
    by rw [heval, hinterp]; norm_num, hjc⟩

/-- Non-vacuity witness for `poissonMeasure_Ici_le`: for rate `μ = 1` and threshold `a = 2`, the
Poisson upper tail `poissonMeasure 1 (Set.Ici 2)` is strictly positive and satisfies the exact
Chernoff upper bound `≤ ENNReal.ofReal (Real.exp (-(2 * Real.log 2 - 1)))`. -/
theorem exists_poissonMeasure_Ici_witness :
    0 < poissonMeasure 1 (Set.Ici ⌈(2 : ℝ)⌉₊) ∧
      poissonMeasure 1 (Set.Ici ⌈(2 : ℝ)⌉₊) ≤
        ENNReal.ofReal (Real.exp (-(2 * Real.log 2 - 1))) := by
  have hpos : 0 < poissonMeasure 1 {2} := by
    rw [poissonMeasure_singleton]; exact ENNReal.ofReal_pos.mpr (by positivity)
  refine ⟨lt_of_lt_of_le hpos (measure_mono (Set.singleton_subset_iff.mpr (by norm_num))), ?_⟩
  refine (poissonMeasure_Ici_le (μ := 1) zero_lt_one (a := 2) (by norm_num)).trans_eq
    (congrArg ENNReal.ofReal (congrArg Real.exp ?_))
  norm_num; ring

/-- Positive witness for `isExponentiallyTight_continuousMap_of_modulus`: constant zero Dirac paths
in `C(unitInterval, ℝ)` at speed `((n + 1 : ℝ≥0))⁻¹` satisfy exponential tightness. -/
theorem isExponentiallyTight_dirac_continuousMap_real :
    TauCeti.Probability.IsExponentiallyTight atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun _ : ℕ ↦ Measure.dirac (0 : C(unitInterval, ℝ))) := by
  have hε_tend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    have hcomp : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using hcomp
  have hε_pos : ∀ᶠ n : ℕ in atTop, 0 < ((n + 1 : ℝ≥0))⁻¹ :=
    Eventually.of_forall fun n ↦ inv_pos.mpr (by positivity)
  have hdirac0 : ∀ (S : Set C(unitInterval, ℝ)), (0 : C(unitInterval, ℝ)) ∉ S →
      Measure.dirac (0 : C(unitInterval, ℝ)) S = 0 := fun S hnot ↦
    le_antisymm ((measure_mono (Set.subset_compl_singleton_iff.mpr hnot)).trans (by
      simp [Measure.dirac_apply' _ (MeasurableSet.compl (measurableSet_singleton _))])) bot_le
  refine isExponentiallyTight_continuousMap_of_modulus hε_tend hε_pos _ ?_ ?_
  · intro M; refine ⟨1, zero_lt_one, ?_⟩
    have hnot : (0 : C(unitInterval, ℝ)) ∉
        {f : C(unitInterval, ℝ) | ∃ t : unitInterval, 1 < ‖f t‖} := by
      rintro ⟨t, ht⟩; simp at ht; linarith
    have hbot : ∀ n : ℕ,
        (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
          ENNReal.log (Measure.dirac (0 : C(unitInterval, ℝ))
            {f : C(unitInterval, ℝ) | ∃ t : unitInterval, 1 < ‖f t‖}) = ⊥ := fun n ↦ by
      rw [hdirac0 _ hnot, ENNReal.log_zero, EReal.mul_bot_of_pos (EReal.coe_pos.2 (by positivity))]
    simp_rw [hbot]; rw [limsup_const_bot]; exact bot_le
  · intro η hη M; refine ⟨1, zero_lt_one, ?_⟩
    have hnot : (0 : C(unitInterval, ℝ)) ∉ {f : C(unitInterval, ℝ) |
        ∃ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ 1 ∧ η ≤ ‖f t - f s‖} := by
      rintro ⟨s, t, _, hnorm⟩; simp at hnorm; linarith
    have hbot : ∀ n : ℕ,
        (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
          ENNReal.log (Measure.dirac (0 : C(unitInterval, ℝ))
            {f : C(unitInterval, ℝ) |
              ∃ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ 1 ∧ η ≤ ‖f t - f s‖}) = ⊥ := fun n ↦ by
      rw [hdirac0 _ hnot, ENNReal.log_zero, EReal.mul_bot_of_pos (EReal.coe_pos.2 (by positivity))]
    simp_rw [hbot]; rw [limsup_const_bot]; exact bot_le

/-- Negative witness: constant paths `ContinuousMap.const unitInterval (n : ℝ)` escaping to
`+∞` in `C(unitInterval, ℝ)` fail `IsExponentiallyTight`, illustrating sharpness of the
uniform-norm confinement hypothesis in `isExponentiallyTight_continuousMap_of_modulus`. -/
theorem not_isExponentiallyTight_escaping_dirac_continuousMap_real :
    ¬ TauCeti.Probability.IsExponentiallyTight atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ Measure.dirac (ContinuousMap.const unitInterval (n : ℝ))) := by
  intro htight
  obtain ⟨K, hK_cpt, hK_lim⟩ := (TauCeti.Probability.isExponentiallyTight_def _ _ _).mp htight 1
  obtain ⟨R, hR⟩ := hK_cpt.isBounded.subset_closedBall (0 : C(unitInterval, ℝ))
  have hev : ∀ᶠ n : ℕ in atTop,
      (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (Measure.dirac (ContinuousMap.const unitInterval (n : ℝ)) Kᶜ) = 0 := by
    filter_upwards [eventually_gt_atTop (Nat.ceil (max R 0))] with n hn
    have hnotK : ContinuousMap.const unitInterval (n : ℝ) ∉ K := by
      intro hmem
      have hball := hR hmem; simp only [Metric.mem_closedBall, dist_zero_right] at hball
      have hpt : ‖(ContinuousMap.const unitInterval (n : ℝ)) 0‖ ≤ R :=
        (ContinuousMap.norm_coe_le_norm _ 0).trans hball
      simp only [ContinuousMap.const_apply, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hpt
      have h3 : (⌈max R 0⌉₊ : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn
      linarith [le_max_left R 0, Nat.le_ceil (max R 0)]
    have h1 : Measure.dirac (ContinuousMap.const unitInterval (n : ℝ)) Kᶜ = 1 := by
      rw [Measure.dirac_apply' _ hK_cpt.isClosed.isOpen_compl.measurableSet]; simp [hnotK]
    simp [h1]
  rw [limsup_congr hev, limsup_const] at hK_lim
  exact not_lt_of_ge (by rw [← EReal.coe_neg]; exact EReal.coe_le_coe_iff.mpr (by norm_num)) hK_lim

end Witnesses

end ProbabilityTheory
