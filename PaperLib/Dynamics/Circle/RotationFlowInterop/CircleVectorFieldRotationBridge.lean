module

public import PaperLib.Dynamics.Circle.VectorFieldFlow
public import Mathlib.Dynamics.OmegaLimit
public import TauCeti.Dynamics.Flow.LevelCrossing

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Dynamics.Flow.Stable

/-!
# Rotation-Flow Interoperability for $C^1$ Circle Vector Fields

Bridges $C^1$ circle vector fields $f \in C^1(\mathbb{S}^1)$ (`CircleC1VectorField`) and their
real and quotient flows (`CircleC1VectorField.realFlow`, `CircleC1VectorField.circleFlow`) with
the period subgroup, minimal period, periodic trajectories, closed orbits, stable/unstable sets,
level-crossing times, and $\omega$-limit sets of continuous flows (`Flow.periods`,
`Flow.minimalPeriod`, `Flow.PeriodicTrajectory`, `Flow.ClosedOrbit`, `Flow.stableSet`,
`Flow.unstableSet`, `Flow.levelCrossingTime`, `omegaLimit`).

## Main declarations

- `Dynamics.ClosedOrbitInterop.circleVectorField_to_continuousFlow`: canonical
  `Flow ℝ UnitAddCircle` bridge together with `circleVectorField_to_continuousFlow_def`,
  `circleVectorField_to_continuousFlow_coe`,
  `circleVectorField_to_continuousFlow_isSemiconjugacy`, `circleVectorField_to_continuousFlow_neg`,
  `circleVectorField_to_continuousFlow_const`, and real/circle period subgroup lemmas.
- `Dynamics.ClosedOrbitInterop.signedPeriodIntegral`, `Dynamics.ClosedOrbitInterop.rectifyLift`,
  `Dynamics.ClosedOrbitInterop.rectifyLiftHomeomorph`,
  `Dynamics.ClosedOrbitInterop.rectifyCircleHomeomorph`,
  `Dynamics.ClosedOrbitInterop.rectifyCircleHomeomorphPos`,
  `Dynamics.ClosedOrbitInterop.nonvanishingCircleField_closedOrbit_exactPeriod`,
  `Dynamics.ClosedOrbitInterop.nonvanishingCircleField_pos_exactPeriod_eq_inv_integral`:
  global $C^1$ rectification conjugating a nowhere-vanishing circle vector field to constant
  rotation, exact minimal period $T(f)$, unique primitive closed orbit, and level-crossing time.
- `Dynamics.ClosedOrbitInterop.exists_bracketing_zeros_of_ne_zero`,
  `Dynamics.ClosedOrbitInterop.omegaLimit_singleton_eq_of_tendsto`,
  `Dynamics.ClosedOrbitInterop.vanishingCircleField_omegaLimit_equilibrium`,
  `Dynamics.ClosedOrbitInterop.circleVectorField_global_dichotomy`: bracketing-zero theorem,
  $\omega$-limit and $\alpha$-limit equilibrium convergence for vanishing vector fields, and global
  dichotomy.
- Concrete non-vacuity and sharpness witnesses:
  `Dynamics.ClosedOrbitInterop.const_nonvanishing_witness`,
  `Dynamics.ClosedOrbitInterop.twoAddSinTwoPi`,
  `Dynamics.ClosedOrbitInterop.sinTwoPi_vanishing_witness`, and
  `Dynamics.ClosedOrbitInterop.oneSubCosTwoPi_homoclinic_witness`.
-/

public section

namespace Dynamics.ClosedOrbitInterop

open Filter Function Set Topology
open scoped ContDiff omegaLimit

section FlowBridge

/-- Canonical continuous circle flow associated with a $C^1$ circle vector field
$f \in C^1(\mathbb{S}^1)$ on `UnitAddCircle`. -/
@[nolint defsWithUnderscore]
noncomputable def circleVectorField_to_continuousFlow (f : CircleC1VectorField) :
    Flow ℝ UnitAddCircle :=
  f.circleFlow

/-- Definitional unfolding of `circleVectorField_to_continuousFlow`. -/
lemma circleVectorField_to_continuousFlow_def (f : CircleC1VectorField) :
    circleVectorField_to_continuousFlow f = f.circleFlow := by
  unfold circleVectorField_to_continuousFlow
  rfl

/-- Evaluation of `circleVectorField_to_continuousFlow f` on `(x : UnitAddCircle)` recovers the
projection of `f.realFlow t x`. -/
@[simp]
lemma circleVectorField_to_continuousFlow_coe (f : CircleC1VectorField) (t x : ℝ) :
    circleVectorField_to_continuousFlow f t (x : UnitAddCircle) =
      (f.realFlow t x : UnitAddCircle) := by
  rw [circleVectorField_to_continuousFlow_def, f.circleFlow_coe]

/-- The quotient projection $\mathbb{R} \to \mathbb{S}^1$ is a semiconjugacy from `f.realFlow`
to `circleVectorField_to_continuousFlow f`. -/
@[simp]
theorem circleVectorField_to_continuousFlow_isSemiconjugacy (f : CircleC1VectorField) :
    Flow.IsSemiconjugacy ((↑) : ℝ → UnitAddCircle) f.realFlow
      (circleVectorField_to_continuousFlow f) :=
  ⟨AddCircle.continuous_mk' 1, QuotientAddGroup.mk_surjective, fun _ _ ↦ rfl⟩

/-- Time-reversal symmetry for `circleVectorField_to_continuousFlow`: flowing along $-f$ for time
$t$ equals flowing along $f$ for time $-t$. -/
@[simp]
theorem circleVectorField_to_continuousFlow_neg (f : CircleC1VectorField) (t : ℝ)
    (p : UnitAddCircle) :
    circleVectorField_to_continuousFlow (-f) t p =
      circleVectorField_to_continuousFlow f (-t) p := by
  rw [circleVectorField_to_continuousFlow_def, circleVectorField_to_continuousFlow_def,
    f.circleFlow_neg]

/-- Evaluation of `circleVectorField_to_continuousFlow` on a constant circle vector field
`CircleC1VectorField.const c`. -/
@[simp]
theorem circleVectorField_to_continuousFlow_const (c t : ℝ) (p : UnitAddCircle) :
    circleVectorField_to_continuousFlow (CircleC1VectorField.const c) t p =
      p + ((c * t : ℝ) : UnitAddCircle) := by
  rw [circleVectorField_to_continuousFlow_def, CircleC1VectorField.circleFlow_const]

private lemma eq_of_realFlow_eq_of_ne_zero (f : CircleC1VectorField) {x : ℝ} (hx : f x ≠ 0)
    {s t : ℝ} (hst : f.realFlow s x = f.realFlow t x) : s = t := by
  by_contra hne
  have hcont : Continuous (fun u : ℝ ↦ f.realFlow u x) :=
    f.realFlow.continuous continuous_id continuous_const
  have hex : ∃ c : ℝ, deriv (fun u : ℝ ↦ f.realFlow u x) c = 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero hlt hcont.continuousOn hst
      exact ⟨c, hc⟩
    · obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero hlt hcont.continuousOn hst.symm
      exact ⟨c, hc⟩
  obtain ⟨c, hc⟩ := hex
  rw [f.deriv_realFlow] at hc
  have hall : ∀ u : ℝ, f.realFlow u x = x := by
    rw [CircleC1VectorField.realFlow_def] at hc ⊢
    exact fun u ↦ TauCeti.flowOfLipschitz_eq_self_of_vectorField_flow_eq_zero f.lipschitzWith hc u
  exact hx ((f.forall_realFlow_eq_self_iff x).mp hall)

/-- A point $x \in \mathbb{R}$ has period subgroup `⊤` under `f.realFlow` iff $f(x) = 0$. -/
theorem periods_realFlow_eq_top_iff (f : CircleC1VectorField) (x : ℝ) :
    f.realFlow.periods x = ⊤ ↔ f x = 0 := by
  rw [← f.realFlow.isStationaryPt_iff_periods_eq_top, f.isStationaryPt_realFlow_iff]

/-- If $f(x) \ne 0$, then the real trajectory $t \mapsto \Phi_f(t, x)$ is never periodic and has
trivial period subgroup `⊥`. -/
theorem periods_realFlow_eq_bot_of_ne_zero (f : CircleC1VectorField) {x : ℝ} (hx : f x ≠ 0) :
    f.realFlow.periods x = ⊥ := by
  rw [eq_bot_iff]
  intro t ht
  rw [Flow.mem_periods] at ht
  exact eq_of_realFlow_eq_of_ne_zero f hx (ht.trans (f.realFlow_zero x).symm)

/-- The minimal period of every point $x \in \mathbb{R}$ under the real flow `f.realFlow` is $0$. -/
theorem minimalPeriod_realFlow_eq_zero (f : CircleC1VectorField) (x : ℝ) :
    f.realFlow.minimalPeriod x = 0 := by
  by_cases hx : f x = 0
  · exact Flow.minimalPeriod_eq_zero_of_forall_apply_eq f.realFlow
      ((f.forall_realFlow_eq_self_iff x).mpr hx)
  · refine le_antisymm ?_ (f.realFlow.minimalPeriod_nonneg x)
    by_contra! hpos
    obtain ⟨-, t, ht0, ht⟩ := f.realFlow.minimalPeriod_pos_iff.mp hpos
    have hmem : t ∈ f.realFlow.periods x := (Flow.mem_periods _).mpr ht
    rw [periods_realFlow_eq_bot_of_ne_zero f hx, AddSubgroup.mem_bot] at hmem
    exact ht0 hmem

/-- The real flow `f.realFlow` of any $f \in C^1(\mathbb{S}^1)$ has no periodic trajectories. -/
theorem isEmpty_periodicTrajectory_realFlow (f : CircleC1VectorField) :
    IsEmpty (Flow.PeriodicTrajectory f.realFlow) :=
  ⟨fun γ ↦ (minimalPeriod_realFlow_eq_zero f γ.point).not_gt γ.minimalPeriod_pos⟩

/-- A point $p \in \mathbb{S}^1$ has period subgroup `⊤` under
`circleVectorField_to_continuousFlow f` iff $\bar{f}(p) = 0$. -/
theorem periods_circleFlow_eq_top_iff (f : CircleC1VectorField) (p : UnitAddCircle) :
    (circleVectorField_to_continuousFlow f).periods p = ⊤ ↔ f.toCircle p = 0 := by
  rw [circleVectorField_to_continuousFlow_def, ← f.circleFlow.isStationaryPt_iff_periods_eq_top,
    f.isStationaryPt_circleFlow_iff]

end FlowBridge

section NowhereVanishingRectification

/-- The signed period integral $\int_0^1 f(u)^{-1}\,du$ of a circle vector field
$f \in C^1(\mathbb{S}^1)$. For nowhere-vanishing $f$, its sign matches the sign of $f$ and its
absolute value equals `f.periodIntegral`. -/
noncomputable def signedPeriodIntegral (f : CircleC1VectorField) : ℝ :=
  ∫ u in (0 : ℝ)..1, (f u)⁻¹

/-- Definitional unfolding of `signedPeriodIntegral`. -/
lemma signedPeriodIntegral_def (f : CircleC1VectorField) :
    signedPeriodIntegral f = ∫ u in (0 : ℝ)..1, (f u)⁻¹ := by
  unfold signedPeriodIntegral
  rfl

/-- If $f > 0$ everywhere, then `signedPeriodIntegral f = f.periodIntegral`. -/
theorem signedPeriodIntegral_eq_periodIntegral_of_pos (f : CircleC1VectorField)
    (hpos : ∀ u : ℝ, 0 < f u) :
    signedPeriodIntegral f = f.periodIntegral := by
  rw [signedPeriodIntegral_def, CircleC1VectorField.periodIntegral_def]
  exact intervalIntegral.integral_congr fun u _ ↦ by rw [abs_of_pos (hpos u)]

/-- If $f < 0$ everywhere, then `signedPeriodIntegral f = -f.periodIntegral`. -/
theorem signedPeriodIntegral_eq_neg_periodIntegral_of_neg (f : CircleC1VectorField)
    (hneg : ∀ u : ℝ, f u < 0) :
    signedPeriodIntegral f = -f.periodIntegral := by
  rw [signedPeriodIntegral_def, CircleC1VectorField.periodIntegral_def,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [abs_of_neg (hneg u), inv_neg, neg_neg]

/-- For every nowhere-vanishing $f \in C^1(\mathbb{S}^1)$,
`|signedPeriodIntegral f| = f.periodIntegral`. -/
theorem abs_signedPeriodIntegral_eq_periodIntegral (f : CircleC1VectorField)
    (hne : ∀ u : ℝ, f u ≠ 0) :
    |signedPeriodIntegral f| = f.periodIntegral := by
  have hT := (f.periodIntegral_pos hne).le
  rcases f.forall_pos_or_forall_neg_of_ne_zero hne with hpos | hneg
  · rw [signedPeriodIntegral_eq_periodIntegral_of_pos f hpos, abs_of_nonneg hT]
  · rw [signedPeriodIntegral_eq_neg_periodIntegral_of_neg f hneg, abs_neg, abs_of_nonneg hT]

/-- The rectifying phase lift
$H_f(x) = T(f)^{-1} \int_0^x |f(u)|^{-1}\,du$ of a circle vector field
$f \in C^1(\mathbb{S}^1)$. For nowhere-vanishing $f$, $H_f$ is a $C^1$ degree-one diffeomorphism
of $\mathbb{R}$ linearizing `f.realFlow`. -/
noncomputable def rectifyLift (f : CircleC1VectorField) (x : ℝ) : ℝ :=
  f.periodIntegral⁻¹ * ∫ u in (0 : ℝ)..x, |f u|⁻¹

/-- Definitional unfolding of `rectifyLift`. -/
lemma rectifyLift_def (f : CircleC1VectorField) (x : ℝ) :
    rectifyLift f x = f.periodIntegral⁻¹ * ∫ u in (0 : ℝ)..x, |f u|⁻¹ := by
  unfold rectifyLift
  rfl

/-- Normalization at the origin: `rectifyLift f 0 = 0`. -/
@[simp]
lemma rectifyLift_zero (f : CircleC1VectorField) : rectifyLift f 0 = 0 := by
  rw [rectifyLift_def, intervalIntegral.integral_same, mul_zero]

/-- Unit normalization for nowhere-vanishing $f$: `rectifyLift f 1 = 1`. -/
@[simp]
theorem rectifyLift_one (f : CircleC1VectorField) (hne : ∀ u : ℝ, f u ≠ 0) :
    rectifyLift f 1 = 1 := by
  rw [rectifyLift_def, ← CircleC1VectorField.periodIntegral_def,
    inv_mul_cancel₀ (f.periodIntegral_pos hne).ne']

/-- Degree-one equivariance of `rectifyLift f` for nowhere-vanishing $f$:
$H_f(x + 1) = H_f(x) + 1$. -/
theorem rectifyLift_add_one (f : CircleC1VectorField) (hne : ∀ u : ℝ, f u ≠ 0) (x : ℝ) :
    rectifyLift f (x + 1) = rectifyLift f x + 1 := by
  have hcont : Continuous (fun u : ℝ ↦ |f u|⁻¹) :=
    f.continuous_coe.abs.inv₀ fun u ↦ abs_ne_zero.mpr (hne u)
  have hper : Periodic (fun u : ℝ ↦ |f u|⁻¹) 1 := fun u ↦ by
    dsimp only
    rw [f.map_add_one]
  have hadd :
      (∫ u in (0 : ℝ)..x + 1, |f u|⁻¹) =
        (∫ u in (0 : ℝ)..x, |f u|⁻¹) + f.periodIntegral := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x (x + 1)),
      hper.intervalIntegral_add_eq x 0, zero_add, CircleC1VectorField.periodIntegral_def]
  rw [rectifyLift_def, hadd, mul_add, inv_mul_cancel₀ (f.periodIntegral_pos hne).ne',
    ← rectifyLift_def]

/-- Integer-translation equivariance of `rectifyLift f` for nowhere-vanishing $f$:
$H_f(x + k) = H_f(x) + k$ for all $k \in \mathbb{Z}$. -/
theorem rectifyLift_add_int (f : CircleC1VectorField) (hne : ∀ u : ℝ, f u ≠ 0) (x : ℝ) (k : ℤ) :
    rectifyLift f (x + k) = rectifyLift f x + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hadd : x + ((k + 1 : ℤ) : ℝ) = (x + ((k : ℤ) : ℝ)) + 1 := by
      push_cast
      ring
    rw [hadd, rectifyLift_add_one f hne, ih]
    push_cast
    ring
  | pred k ih =>
    have hstep := rectifyLift_add_one f hne (x + ((-(k : ℤ) - 1 : ℤ) : ℝ))
    have heq : x + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = x + ((-(k : ℤ) : ℤ) : ℝ) := by
      push_cast
      ring
    rw [heq, ih] at hstep
    push_cast at hstep ⊢
    linarith

/-- Pointwise derivative of `rectifyLift f` for nowhere-vanishing $f$:
$H_f'(x) = T(f)^{-1} |f(x)|^{-1}$. -/
theorem hasDerivAt_rectifyLift (f : CircleC1VectorField) (hne : ∀ u : ℝ, f u ≠ 0) (x : ℝ) :
    HasDerivAt (rectifyLift f) (f.periodIntegral⁻¹ * |f x|⁻¹) x := by
  have hcont : Continuous (fun u : ℝ ↦ |f u|⁻¹) :=
    f.continuous_coe.abs.inv₀ fun u ↦ abs_ne_zero.mpr (hne u)
  have hint :
      HasDerivAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, |f u|⁻¹) |f x|⁻¹ x :=
    (hcont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hfun : rectifyLift f = fun t : ℝ ↦ f.periodIntegral⁻¹ * ∫ u in (0 : ℝ)..t, |f u|⁻¹ :=
    funext (rectifyLift_def f)
  rw [hfun]
  exact hint.const_mul f.periodIntegral⁻¹

private lemma deriv_rectifyLift (f : CircleC1VectorField) (hne : ∀ u : ℝ, f u ≠ 0) (x : ℝ) :
    deriv (rectifyLift f) x = f.periodIntegral⁻¹ * |f x|⁻¹ :=
  (hasDerivAt_rectifyLift f hne x).deriv

/-- Continuous differentiability of class $C^1$ of `rectifyLift f` for nowhere-vanishing $f$. -/
theorem contDiff_rectifyLift (f : CircleC1VectorField) (hne : ∀ u : ℝ, f u ≠ 0) :
    ContDiff ℝ 1 (rectifyLift f) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_rectifyLift f hne x).differentiableAt, ?_⟩
  have hder : deriv (rectifyLift f) = fun x : ℝ ↦ f.periodIntegral⁻¹ * |f x|⁻¹ :=
    funext (deriv_rectifyLift f hne)
  rw [hder]
  exact continuous_const.mul (f.continuous_coe.abs.inv₀ fun x ↦ abs_ne_zero.mpr (hne x))

/-- Strict monotonicity of `rectifyLift f` on $\mathbb{R}$ for nowhere-vanishing $f$. -/
theorem strictMono_rectifyLift (f : CircleC1VectorField) (hne : ∀ u : ℝ, f u ≠ 0) :
    StrictMono (rectifyLift f) := by
  refine strictMono_of_hasDerivAt_pos (hasDerivAt_rectifyLift f hne) fun x ↦ ?_
  exact mul_pos (inv_pos.mpr (f.periodIntegral_pos hne))
    (inv_pos.mpr (abs_pos.mpr (hne x)))

/-- Global bijectivity of `rectifyLift f : ℝ → ℝ` for nowhere-vanishing $f$. -/
theorem bijective_rectifyLift (f : CircleC1VectorField) (hne : ∀ u : ℝ, f u ≠ 0) :
    Bijective (rectifyLift f) := by
  refine ⟨(strictMono_rectifyLift f hne).injective, fun y ↦ ?_⟩
  have hm : ∃ m : ℝ, 0 < m ∧ ∀ u : ℝ, m ≤ f.periodIntegral⁻¹ * |f u|⁻¹ := by
    obtain ⟨u₀, -, hu₀⟩ := isCompact_Icc.exists_isMaxOn
      (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : (Icc (0 : ℝ) 1).Nonempty) f.continuous_coe.abs.continuousOn
    have hM_pos : 0 < |f u₀| := abs_pos.mpr (hne u₀)
    refine ⟨f.periodIntegral⁻¹ * |f u₀|⁻¹,
      mul_pos (inv_pos.mpr (f.periodIntegral_pos hne)) (inv_pos.mpr hM_pos), fun u ↦ ?_⟩
    have hle : |f u| ≤ |f u₀| := by
      rw [← f.map_fract u]
      exact hu₀ ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (abs_pos.mpr (hne u)) hle) (inv_pos.mpr (f.periodIntegral_pos hne)).le
  obtain ⟨m, hm_pos, hm_le⟩ := hm
  have hderiv : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ rectifyLift f t - m * t)
      (f.periodIntegral⁻¹ * |f u|⁻¹ - m) u := fun u ↦
    (hasDerivAt_rectifyLift f hne u).sub (by simpa using (hasDerivAt_id u).const_mul m)
  have hmono : Monotone (fun t : ℝ ↦ rectifyLift f t - m * t) :=
    monotone_of_deriv_nonneg (fun u ↦ (hderiv u).differentiableAt) fun u ↦ by
      rw [(hderiv u).deriv]
      exact sub_nonneg.mpr (hm_le u)
  let t₁ : ℝ := min 0 (y / m)
  let t₂ : ℝ := max 0 (y / m)
  have ht₁ : rectifyLift f t₁ ≤ y := by
    have h1 := hmono (min_le_left 0 (y / m))
    dsimp only at h1
    rw [rectifyLift_zero, mul_zero, sub_zero] at h1
    have h2 : m * t₁ ≤ y := (le_div_iff₀' hm_pos).mp (min_le_right 0 (y / m))
    linarith
  have ht₂ : y ≤ rectifyLift f t₂ := by
    have h1 := hmono (le_max_left 0 (y / m))
    dsimp only at h1
    rw [rectifyLift_zero, mul_zero, sub_zero] at h1
    have h2 : y ≤ m * t₂ := (div_le_iff₀' hm_pos).mp (le_max_right 0 (y / m))
    linarith
  have hcont : Continuous (rectifyLift f) := (contDiff_rectifyLift f hne).continuous
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc ((min_le_left _ _).trans (le_max_left _ _))
    hcont.continuousOn ⟨ht₁, ht₂⟩
  exact ⟨t, ht⟩

/-- Linearization of `f.realFlow` under `rectifyLift f`: for nowhere-vanishing $f$,
`rectifyLift f (f.realFlow t x) = rectifyLift f x + (signedPeriodIntegral f)⁻¹ * t`. -/
theorem rectifyLift_realFlow (f : CircleC1VectorField) (hne : ∀ u : ℝ, f u ≠ 0)
    (t x : ℝ) :
    rectifyLift f (f.realFlow t x) = rectifyLift f x + (signedPeriodIntegral f)⁻¹ * t := by
  let g : ℝ → ℝ := fun s ↦ rectifyLift f (f.realFlow s x)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (signedPeriodIntegral f)⁻¹ s := fun s ↦ by
    have hcomp :
        HasDerivAt g ((f.periodIntegral⁻¹ * |f (f.realFlow s x)|⁻¹) * f (f.realFlow s x)) s :=
      HasDerivAt.comp (h₂ := rectifyLift f) s (hasDerivAt_rectifyLift f hne (f.realFlow s x))
        (f.hasDerivAt_realFlow x s)
    rcases f.forall_pos_or_forall_neg_of_ne_zero hne with hpos | hneg
    · have hval :
          (f.periodIntegral⁻¹ * |f (f.realFlow s x)|⁻¹) * f (f.realFlow s x) =
            (signedPeriodIntegral f)⁻¹ := by
        rw [abs_of_pos (hpos _), signedPeriodIntegral_eq_periodIntegral_of_pos f hpos,
          mul_assoc, inv_mul_cancel₀ (hpos _).ne', mul_one]
      rwa [hval] at hcomp
    · have hval :
          (f.periodIntegral⁻¹ * |f (f.realFlow s x)|⁻¹) * f (f.realFlow s x) =
            (signedPeriodIntegral f)⁻¹ := by
        rw [abs_of_neg (hneg _), signedPeriodIntegral_eq_neg_periodIntegral_of_neg f hneg,
          inv_neg, mul_assoc, inv_neg, neg_mul,
          inv_mul_cancel₀ (hneg (f.realFlow s x)).ne, mul_neg_one]
      rwa [hval] at hcomp
  let h : ℝ → ℝ := fun s ↦ g s - (signedPeriodIntegral f)⁻¹ * s
  have hh_deriv : ∀ s : ℝ, HasDerivAt h 0 s := fun s ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ (signedPeriodIntegral f)⁻¹ * u)
        (signedPeriodIntegral f)⁻¹ s := by
      simpa using (hasDerivAt_id s).const_mul (signedPeriodIntegral f)⁻¹
    have hsub := (hg_deriv s).sub hlin
    have hfun : (fun s : ℝ ↦ g s - (signedPeriodIntegral f)⁻¹ * s) = h := rfl
    rw [sub_self] at hsub
    exact hsub
  have hh_diff : Differentiable ℝ h := fun s ↦ (hh_deriv s).differentiableAt
  have hh_zero : ∀ s : ℝ, deriv h s = 0 := fun s ↦ (hh_deriv s).deriv
  have hconst := is_const_of_deriv_eq_zero hh_diff hh_zero t 0
  dsimp only [h, g] at hconst
  rw [f.realFlow_zero, mul_zero, sub_zero] at hconst
  linarith

/-- Positive-sign specialization of `rectifyLift_realFlow`: if $f > 0$ everywhere, then
`rectifyLift f (f.realFlow t x) = rectifyLift f x + f.periodIntegral⁻¹ * t`. -/
theorem rectifyLift_realFlow_pos (f : CircleC1VectorField) (hpos : ∀ u : ℝ, 0 < f u)
    (t x : ℝ) :
    rectifyLift f (f.realFlow t x) = rectifyLift f x + f.periodIntegral⁻¹ * t := by
  rw [rectifyLift_realFlow f (fun u ↦ (hpos u).ne') t x,
    signedPeriodIntegral_eq_periodIntegral_of_pos f hpos]

/-- Global $C^1$ rectifying homeomorphism `ℝ ≃ₜ ℝ` induced by `rectifyLift f` for a
nowhere-vanishing circle vector field $f \in C^1(\mathbb{S}^1)$. -/
noncomputable def rectifyLiftHomeomorph (f : CircleC1VectorField) (hne : ∀ u : ℝ, f u ≠ 0) :
    ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (rectifyLift f) (strictMono_rectifyLift f hne)
    (bijective_rectifyLift f hne).2).toHomeomorph

/-- Forward evaluation formula for `rectifyLiftHomeomorph`. -/
@[simp]
lemma rectifyLiftHomeomorph_apply (f : CircleC1VectorField) (hne : ∀ u : ℝ, f u ≠ 0) (x : ℝ) :
    rectifyLiftHomeomorph f hne x = rectifyLift f x := by
  unfold rectifyLiftHomeomorph
  rfl

/-- Left-inverse property of `(rectifyLiftHomeomorph f hne).symm` on `rectifyLift f`. -/
@[simp]
lemma rectifyLiftHomeomorph_symm_rectifyLift (f : CircleC1VectorField)
    (hne : ∀ u : ℝ, f u ≠ 0) (x : ℝ) :
    (rectifyLiftHomeomorph f hne).symm (rectifyLift f x) = x :=
  (rectifyLiftHomeomorph f hne).symm_apply_apply x

/-- Right-inverse property of `(rectifyLiftHomeomorph f hne).symm` on `rectifyLift f`. -/
@[simp]
lemma rectifyLift_rectifyLiftHomeomorph_symm (f : CircleC1VectorField)
    (hne : ∀ u : ℝ, f u ≠ 0) (y : ℝ) :
    rectifyLift f ((rectifyLiftHomeomorph f hne).symm y) = y :=
  (rectifyLiftHomeomorph f hne).apply_symm_apply y

/-- Unit-shift equivariance of `(rectifyLiftHomeomorph f hne).symm`:
$H_f^{-1}(y + 1) = H_f^{-1}(y) + 1$. -/
theorem rectifyLiftHomeomorph_symm_add_one (f : CircleC1VectorField)
    (hne : ∀ u : ℝ, f u ≠ 0) (y : ℝ) :
    (rectifyLiftHomeomorph f hne).symm (y + 1) = (rectifyLiftHomeomorph f hne).symm y + 1 := by
  apply (rectifyLiftHomeomorph f hne).injective
  rw [rectifyLiftHomeomorph_apply, rectifyLiftHomeomorph_apply,
    rectifyLift_rectifyLiftHomeomorph_symm, rectifyLift_add_one f hne,
    rectifyLift_rectifyLiftHomeomorph_symm]

/-- Both `rectifyLiftHomeomorph f hne` and its inverse `(rectifyLiftHomeomorph f hne).symm` are of
class $C^1$ on $\mathbb{R}$, proved via the 1D inverse function theorem. -/
theorem contDiff_rectifyLiftHomeomorph_and_symm (f : CircleC1VectorField)
    (hne : ∀ u : ℝ, f u ≠ 0) :
    ContDiff ℝ 1 (rectifyLiftHomeomorph f hne) ∧
      ContDiff ℝ 1 (rectifyLiftHomeomorph f hne).symm := by
  refine ⟨contDiff_rectifyLift f hne, ?_⟩
  rw [contDiff_iff_contDiffAt]
  intro y
  set g := (rectifyLiftHomeomorph f hne).symm
  set a := g y
  have hf_at : ContDiffAt ℝ 1 (rectifyLift f) a := (contDiff_rectifyLift f hne).contDiffAt
  have hf'_ne : f.periodIntegral⁻¹ * |f a|⁻¹ ≠ 0 :=
    mul_ne_zero (inv_ne_zero (f.periodIntegral_pos hne).ne')
      (inv_ne_zero (abs_ne_zero.mpr (hne a)))
  have hstrict : HasStrictDerivAt (rectifyLift f) (f.periodIntegral⁻¹ * |f a|⁻¹) a :=
    hf_at.hasStrictDerivAt (hasDerivAt_rectifyLift f hne a) one_ne_zero
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 (f.periodIntegral⁻¹ * |f a|⁻¹) hf'_ne)
  have hf_fderiv : HasFDerivAt (rectifyLift f) (L : ℝ →L[ℝ] ℝ) a :=
    (hasDerivAt_rectifyLift f hne a).hasFDerivAt_equiv hf'_ne
  have hloc_cd : ContDiffAt ℝ 1 (hf_at.localInverse hf_fderiv one_ne_zero) (rectifyLift f a) :=
    hf_at.to_localInverse hf_fderiv one_ne_zero
  have hay : rectifyLift f a = y := rectifyLift_rectifyLiftHomeomorph_symm f hne y
  rw [hay] at hloc_cd
  have heq : ⇑g =ᶠ[𝓝 y] hf_at.localInverse hf_fderiv one_ne_zero := by
    have hinv_eq : ∀ᶠ z in 𝓝 y, rectifyLift f (g z) = z :=
      Eventually.of_forall fun z ↦ rectifyLift_rectifyLiftHomeomorph_symm f hne z
    have hcont_g : ContinuousAt g y := (rectifyLiftHomeomorph f hne).symm.continuous.continuousAt
    have hnear := hcont_g.eventually
      (hstrict.hasStrictFDerivAt_equiv hf'_ne |>.eventually_left_inverse)
    have heq' : ∀ᶠ z in 𝓝 y,
        g z = (hstrict.hasStrictFDerivAt_equiv hf'_ne).localInverse (rectifyLift f) L a z := by
      filter_upwards [hinv_eq, hnear] with z hz hzg
      have h1 : (hstrict.hasStrictFDerivAt_equiv hf'_ne).localInverse (rectifyLift f) L a
          (rectifyLift f (g z)) = g z := hzg
      rwa [hz, eq_comm] at h1
    exact heq'
  exact hloc_cd.congr_of_eventuallyEq heq

/-- The descended $C^1$ rectifying circle homeomorphism `UnitAddCircle ≃ₜ UnitAddCircle`
associated with a nowhere-vanishing circle vector field $f \in C^1(\mathbb{S}^1)$. -/
noncomputable def rectifyCircleHomeomorph (f : CircleC1VectorField) (hne : ∀ u : ℝ, f u ≠ 0) :
    UnitAddCircle ≃ₜ UnitAddCircle :=
  let fwd : CircleDeg1Lift :=
    { toFun := rectifyLift f
      monotone' := (strictMono_rectifyLift f hne).monotone
      map_add_one' := rectifyLift_add_one f hne }
  fwd.toHomeomorphOfBijective (bijective_rectifyLift f hne)

/-- Projection compatibility of `rectifyCircleHomeomorph f hne` on `(x : UnitAddCircle)`. -/
@[simp]
theorem rectifyCircleHomeomorph_coe (f : CircleC1VectorField) (hne : ∀ u : ℝ, f u ≠ 0)
    (x : ℝ) :
    rectifyCircleHomeomorph f hne (x : UnitAddCircle) =
      ((rectifyLift f x : ℝ) : UnitAddCircle) := by
  unfold rectifyCircleHomeomorph
  rw [CircleDeg1Lift.coe_toHomeomorphOfBijective, CircleDeg1Lift.toCircle_coe]
  rfl

/-- Projection compatibility of `(rectifyCircleHomeomorph f hne).symm` on `(y : UnitAddCircle)`. -/
@[simp]
theorem rectifyCircleHomeomorph_symm_coe (f : CircleC1VectorField) (hne : ∀ u : ℝ, f u ≠ 0)
    (y : ℝ) :
    (rectifyCircleHomeomorph f hne).symm (y : UnitAddCircle) =
      (((rectifyLiftHomeomorph f hne).symm y : ℝ) : UnitAddCircle) := by
  apply (rectifyCircleHomeomorph f hne).injective
  rw [Homeomorph.apply_symm_apply, rectifyCircleHomeomorph_coe,
    rectifyLift_rectifyLiftHomeomorph_symm]

/-- Global smooth conjugacy: `rectifyCircleHomeomorph f hne` conjugates
`circleVectorField_to_continuousFlow f` to the constant-speed circle rotation flow
`circleVectorField_to_continuousFlow (CircleC1VectorField.const (signedPeriodIntegral f)⁻¹)`. -/
theorem rectifyCircleHomeomorph_isSemiconjugacy (f : CircleC1VectorField)
    (hne : ∀ u : ℝ, f u ≠ 0) :
    Flow.IsSemiconjugacy (rectifyCircleHomeomorph f hne)
      (circleVectorField_to_continuousFlow f)
      (circleVectorField_to_continuousFlow
        (CircleC1VectorField.const (signedPeriodIntegral f)⁻¹)) := by
  refine ⟨(rectifyCircleHomeomorph f hne).continuous, (rectifyCircleHomeomorph f hne).surjective,
    fun t p ↦ ?_⟩
  induction p using QuotientAddGroup.induction_on with | H x =>
  rw [circleVectorField_to_continuousFlow_coe, rectifyCircleHomeomorph_coe,
    rectifyCircleHomeomorph_coe, rectifyLift_realFlow f hne t x,
    circleVectorField_to_continuousFlow_const, AddCircle.coe_add]

/-- Orientation-preserving (or reversing when $f < 0$) circle homeomorphism conjugating
`circleVectorField_to_continuousFlow f` to positive constant rotation
`circleVectorField_to_continuousFlow (CircleC1VectorField.const f.periodIntegral⁻¹)`. -/
noncomputable def rectifyCircleHomeomorphPos (f : CircleC1VectorField)
    (hne : ∀ u : ℝ, f u ≠ 0) :
    UnitAddCircle ≃ₜ UnitAddCircle :=
  @ite _ (∀ u : ℝ, 0 < f u) (Classical.propDecidable _)
    (rectifyCircleHomeomorph f hne)
    ((rectifyCircleHomeomorph f hne).trans (Homeomorph.neg UnitAddCircle))

/-- When $f > 0$ everywhere, `rectifyCircleHomeomorphPos f hne` equals
`rectifyCircleHomeomorph f hne`. -/
theorem rectifyCircleHomeomorphPos_eq_of_pos (f : CircleC1VectorField) (hne : ∀ u : ℝ, f u ≠ 0)
    (hpos : ∀ u : ℝ, 0 < f u) :
    rectifyCircleHomeomorphPos f hne = rectifyCircleHomeomorph f hne := by
  unfold rectifyCircleHomeomorphPos
  have := Classical.propDecidable (∀ u : ℝ, 0 < f u)
  convert ite_eq_left_iff.mpr fun h ↦ absurd hpos h

/-- When $f < 0$ everywhere, `rectifyCircleHomeomorphPos f hne` equals
`(rectifyCircleHomeomorph f hne).trans (Homeomorph.neg UnitAddCircle)`. -/
theorem rectifyCircleHomeomorphPos_eq_of_neg (f : CircleC1VectorField) (hne : ∀ u : ℝ, f u ≠ 0)
    (hneg : ∀ u : ℝ, f u < 0) :
    rectifyCircleHomeomorphPos f hne =
      (rectifyCircleHomeomorph f hne).trans (Homeomorph.neg UnitAddCircle) := by
  have hnot : ¬ ∀ u : ℝ, 0 < f u := fun h ↦ (hneg 0).not_gt (h 0)
  unfold rectifyCircleHomeomorphPos
  have := Classical.propDecidable (∀ u : ℝ, 0 < f u)
  convert ite_eq_right_iff.mpr fun h ↦ absurd h hnot

/-- Global conjugacy of any nowhere-vanishing circle vector field to the positive constant
rotation flow `CircleC1VectorField.const f.periodIntegral⁻¹`. -/
theorem rectifyCircleHomeomorphPos_isSemiconjugacy (f : CircleC1VectorField)
    (hne : ∀ u : ℝ, f u ≠ 0) :
    Flow.IsSemiconjugacy (rectifyCircleHomeomorphPos f hne)
      (circleVectorField_to_continuousFlow f)
      (circleVectorField_to_continuousFlow (CircleC1VectorField.const f.periodIntegral⁻¹)) := by
  rcases f.forall_pos_or_forall_neg_of_ne_zero hne with hpos | hneg
  · rw [rectifyCircleHomeomorphPos_eq_of_pos f hne hpos,
      ← signedPeriodIntegral_eq_periodIntegral_of_pos f hpos]
    exact rectifyCircleHomeomorph_isSemiconjugacy f hne
  · rw [rectifyCircleHomeomorphPos_eq_of_neg f hne hneg]
    have hneg_conj : Flow.IsSemiconjugacy (Homeomorph.neg UnitAddCircle)
        (circleVectorField_to_continuousFlow
          (CircleC1VectorField.const (signedPeriodIntegral f)⁻¹))
        (circleVectorField_to_continuousFlow (CircleC1VectorField.const f.periodIntegral⁻¹)) :=
      ⟨(Homeomorph.neg UnitAddCircle).continuous,
        (Homeomorph.neg UnitAddCircle).surjective, fun t p ↦ by
        dsimp only [Homeomorph.coe_neg]
        rw [circleVectorField_to_continuousFlow_const, circleVectorField_to_continuousFlow_const,
          signedPeriodIntegral_eq_neg_periodIntegral_of_neg f hneg, inv_neg, neg_mul,
          AddCircle.coe_neg, neg_add, neg_neg]⟩
    exact (rectifyCircleHomeomorph_isSemiconjugacy f hne).comp _ _ _ hneg_conj

/-- For a nowhere-vanishing circle vector field $f \in C^1(\mathbb{S}^1)$, every point
$p \in \mathbb{S}^1$ has period subgroup `AddSubgroup.zmultiples f.periodIntegral`. -/
theorem periods_circleFlow_of_ne_zero (f : CircleC1VectorField) (hne : ∀ u : ℝ, f u ≠ 0)
    (p : UnitAddCircle) :
    (circleVectorField_to_continuousFlow f).periods p =
      AddSubgroup.zmultiples f.periodIntegral := by
  have hne_pt : ∃ t : ℝ, (circleVectorField_to_continuousFlow f) t p ≠ p := by
    have hT := f.periodIntegral_pos hne
    exact ⟨f.periodIntegral / 2, by
      rw [circleVectorField_to_continuousFlow_def]
      exact f.circleFlow_ne_self_of_mem_Ioo_periodIntegral hne p ⟨half_pos hT, half_lt_self hT⟩⟩
  rw [circleVectorField_to_continuousFlow_def,
    f.circleFlow.periods_eq_zmultiples_minimalPeriod hne_pt,
    f.minimalPeriod_circleFlow_eq_periodIntegral hne p]

/-- Canonical primitive closed orbit of a nowhere-vanishing circle vector field
$f \in C^1(\mathbb{S}^1)$. -/
noncomputable def primitiveClosedOrbitOfNeZero (f : CircleC1VectorField)
    (hne : ∀ u : ℝ, f u ≠ 0) :
    Flow.ClosedOrbit (circleVectorField_to_continuousFlow f) :=
  Flow.ClosedOrbit.mk
    { point := (0 : UnitAddCircle)
      period := f.periodIntegral
      period_pos := f.periodIntegral_pos hne
      apply_period := by
        rw [circleVectorField_to_continuousFlow_def]
        exact f.circleFlow_periodIntegral hne 0
      exists_apply_ne :=
        ⟨f.periodIntegral / 2, by
          rw [circleVectorField_to_continuousFlow_def]
          exact f.circleFlow_ne_self_of_mem_Ioo_periodIntegral hne 0
            ⟨half_pos (f.periodIntegral_pos hne), half_lt_self (f.periodIntegral_pos hne)⟩⟩ }

private lemma period_primitiveClosedOrbitOfNeZero (f : CircleC1VectorField)
    (hne : ∀ u : ℝ, f u ≠ 0) :
    (primitiveClosedOrbitOfNeZero f hne).period = f.periodIntegral := by
  unfold primitiveClosedOrbitOfNeZero
  rw [Flow.ClosedOrbit.period_mk]

/-- Every primitive closed orbit of `circleVectorField_to_continuousFlow f` for a
nowhere-vanishing circle vector field $f$ is equal to `primitiveClosedOrbitOfNeZero f hne`. -/
theorem closedOrbit_primitive_unique_of_ne_zero (f : CircleC1VectorField)
    (hne : ∀ u : ℝ, f u ≠ 0)
    (γ : Flow.ClosedOrbit (circleVectorField_to_continuousFlow f)) (hprim : γ.IsPrimitive) :
    γ = primitiveClosedOrbitOfNeZero f hne := by
  induction γ using Flow.ClosedOrbit.ind with | h γ =>
  have hsup : (Flow.ClosedOrbit.mk γ).support =
      (primitiveClosedOrbitOfNeZero f hne).support := by
    rw [Flow.ClosedOrbit.support_mk]
    unfold primitiveClosedOrbitOfNeZero
    rw [Flow.ClosedOrbit.support_mk]
    change f.circleFlow.orbit γ.point = f.circleFlow.orbit (0 : UnitAddCircle)
    rw [f.orbit_circleFlow_eq_univ hne γ.point, f.orbit_circleFlow_eq_univ hne 0]
  have hper : (Flow.ClosedOrbit.mk γ).period =
      (primitiveClosedOrbitOfNeZero f hne).period := by
    rw [Flow.ClosedOrbit.isPrimitive_iff] at hprim
    rw [hprim, Flow.ClosedOrbit.minimalPeriod_mk, period_primitiveClosedOrbitOfNeZero]
    change f.circleFlow.minimalPeriod γ.point = f.periodIntegral
    exact f.minimalPeriod_circleFlow_eq_periodIntegral hne γ.point
  exact Flow.ClosedOrbit.ext hsup hper

/-- Level-crossing time identity: for $f > 0$ everywhere and any $x \in \mathbb{R}$, the unique
time at which the reversed real trajectory crosses level $x - 1$ equals `f.periodIntegral`. -/
theorem levelCrossingTime_realFlow_eq_periodIntegral_of_pos (f : CircleC1VectorField)
    (hpos : ∀ u : ℝ, 0 < f u) (x : ℝ) :
    Flow.levelCrossingTime f.realFlow.reverse id (x - 1) x = f.periodIntegral := by
  have hanti : StrictAnti (fun t : ℝ ↦ id (f.realFlow.reverse t x)) := by
    have hmono := f.strictMono_realFlow_time_of_pos hpos x
    intro a b hab
    exact hmono (neg_lt_neg hab)
  have hcross : f.realFlow.reverse f.periodIntegral x = x - 1 := by
    rw [Flow.reverse_apply]
    have h := f.realFlow_periodIntegral_of_pos hpos (x - 1)
    have happly := congr_arg (f.realFlow (-f.periodIntegral)) h.symm
    have hsub : x - 1 + 1 = x := by ring
    rw [hsub, ← f.realFlow_add, neg_add_cancel, f.realFlow_zero] at happly
    exact happly
  exact ((Flow.eq_levelCrossingTime_iff hanti ⟨f.periodIntegral, hcross⟩).mpr hcross).symm

/-- **Exact-period and $C^1$-rectification theorem for nowhere-vanishing circle vector fields**:
if $f \in C^1(\mathbb{S}^1)$ satisfies $f(x) \ne 0$ for all $x \in \mathbb{R}$, then:
(a) $T(f) > 0$ satisfies $T(f) = \int_0^1 |f(u)|^{-1}\,du = \left|\int_0^1 f(u)^{-1}\,du\right|$;
(b) every $p \in \mathbb{S}^1$ has minimal period $T(f)$ and period subgroup $\mathbb{Z} \cdot
T(f)$;
(c) there exists a circle homeomorphism $e : \mathbb{S}^1 \simeq_t \mathbb{S}^1$ lifted by globally
$C^1$ inverse maps $H, H^{-1} : \mathbb{R} \to \mathbb{R}$ conjugating the circle flow of $f$ to
the constant-speed rotation flow $\mathrm{const}(T(f)^{-1})$. -/
theorem nonvanishingCircleField_closedOrbit_exactPeriod (f : CircleC1VectorField)
    (hne : ∀ x : ℝ, f x ≠ 0) :
    (0 < f.periodIntegral ∧
      f.periodIntegral = (∫ u in (0 : ℝ)..1, |f u|⁻¹) ∧
      f.periodIntegral = |∫ u in (0 : ℝ)..1, (f u)⁻¹|) ∧
    (∀ p : UnitAddCircle,
      (circleVectorField_to_continuousFlow f).minimalPeriod p = f.periodIntegral ∧
      (circleVectorField_to_continuousFlow f).periods p =
        AddSubgroup.zmultiples f.periodIntegral) ∧
    (∃ (e : UnitAddCircle ≃ₜ UnitAddCircle) (H H_inv : ℝ → ℝ),
      ContDiff ℝ 1 H ∧ ContDiff ℝ 1 H_inv ∧
      Function.LeftInverse H_inv H ∧ Function.RightInverse H_inv H ∧
      (∀ x : ℝ, e (x : UnitAddCircle) = (H x : UnitAddCircle)) ∧
      Flow.IsSemiconjugacy e (circleVectorField_to_continuousFlow f)
        (circleVectorField_to_continuousFlow
          (CircleC1VectorField.const f.periodIntegral⁻¹))) := by
  refine ⟨⟨f.periodIntegral_pos hne, f.periodIntegral_def,
    (abs_signedPeriodIntegral_eq_periodIntegral f hne).symm⟩, ?_, ?_⟩
  · intro p
    exact ⟨by
      rw [circleVectorField_to_continuousFlow_def]
      exact f.minimalPeriod_circleFlow_eq_periodIntegral hne p,
      periods_circleFlow_of_ne_zero f hne p⟩
  · obtain ⟨hcd, hcd_symm⟩ := contDiff_rectifyLiftHomeomorph_and_symm f hne
    rcases f.forall_pos_or_forall_neg_of_ne_zero hne with hpos | hneg
    · refine ⟨rectifyCircleHomeomorphPos f hne, rectifyLift f,
        (rectifyLiftHomeomorph f hne).symm, hcd, hcd_symm,
        (rectifyLiftHomeomorph f hne).symm_apply_apply,
        (rectifyLiftHomeomorph f hne).apply_symm_apply, ?_,
        rectifyCircleHomeomorphPos_isSemiconjugacy f hne⟩
      intro x
      rw [rectifyCircleHomeomorphPos_eq_of_pos f hne hpos, rectifyCircleHomeomorph_coe]
    · refine ⟨rectifyCircleHomeomorphPos f hne,
        fun x ↦ -(rectifyLift f x), fun y ↦ (rectifyLiftHomeomorph f hne).symm (-y),
        hcd.neg, hcd_symm.comp contDiff_neg, ?_, ?_, ?_,
        rectifyCircleHomeomorphPos_isSemiconjugacy f hne⟩
      · intro x
        dsimp only
        rw [neg_neg, rectifyLiftHomeomorph_symm_rectifyLift]
      · intro y
        dsimp only
        rw [rectifyLift_rectifyLiftHomeomorph_symm, neg_neg]
      · intro x
        rw [rectifyCircleHomeomorphPos_eq_of_neg f hne hneg, Homeomorph.trans_apply,
          rectifyCircleHomeomorph_coe, Homeomorph.coe_neg, AddCircle.coe_neg]

/-- Positive-field specialization: when $f(x) > 0$ everywhere, the minimal period of every point
equals $\int_0^1 f(u)^{-1}\,du$, and `rectifyCircleHomeomorph f hne` conjugates directly to
`CircleC1VectorField.const (∫ u in (0 : ℝ)..1, (f u)⁻¹)⁻¹`. -/
theorem nonvanishingCircleField_pos_exactPeriod_eq_inv_integral (f : CircleC1VectorField)
    (hpos : ∀ x : ℝ, 0 < f x) :
    (∀ p : UnitAddCircle,
      (circleVectorField_to_continuousFlow f).minimalPeriod p = ∫ u in (0 : ℝ)..1, (f u)⁻¹) ∧
    Flow.IsSemiconjugacy (rectifyCircleHomeomorph f fun x ↦ (hpos x).ne')
      (circleVectorField_to_continuousFlow f)
      (circleVectorField_to_continuousFlow
        (CircleC1VectorField.const (∫ u in (0 : ℝ)..1, (f u)⁻¹)⁻¹)) := by
  have hne : ∀ x : ℝ, f x ≠ 0 := fun x ↦ (hpos x).ne'
  have hsig : signedPeriodIntegral f = ∫ u in (0 : ℝ)..1, (f u)⁻¹ :=
    signedPeriodIntegral_def f
  refine ⟨fun p ↦ ?_, ?_⟩
  · rw [circleVectorField_to_continuousFlow_def, f.minimalPeriod_circleFlow_eq_periodIntegral hne p,
      ← signedPeriodIntegral_eq_periodIntegral_of_pos f hpos, hsig]
  · simpa only [hsig] using rectifyCircleHomeomorph_isSemiconjugacy f hne

end NowhereVanishingRectification

section VanishingEquilibriumDichotomy

/-- Bracketing zeros lemma: if $f \in C^1(\mathbb{S}^1)$ has a circle zero and $f(x) \ne 0$,
then there exist zeros $a < x < b$ with $b - a \le 1$ such that $f$ has constant strict sign on
$(a, b)$. -/
theorem exists_bracketing_zeros_of_ne_zero (f : CircleC1VectorField)
    (hzero : ∃ p₀ : UnitAddCircle, f.toCircle p₀ = 0) {x : ℝ} (hx : f x ≠ 0) :
    ∃ a b : ℝ, a < x ∧ x < b ∧ b - a ≤ 1 ∧ f a = 0 ∧ f b = 0 ∧
      ((∀ u ∈ Set.Ioo a b, 0 < f u) ∨ (∀ u ∈ Set.Ioo a b, f u < 0)) := by
  obtain ⟨p₀, hp₀⟩ := hzero
  induction p₀ using QuotientAddGroup.induction_on with | H x₀ =>
  rw [f.toCircle_coe] at hp₀
  let k : ℤ := ⌊x - x₀⌋
  let zL : ℝ := x₀ + k
  let zR : ℝ := x₀ + (k + 1)
  have hzL_le : zL ≤ x := by
    have hk : (k : ℝ) ≤ x - x₀ := Int.floor_le (x - x₀)
    dsimp only [zL]
    linarith
  have hx_lt_zR : x < zR := by
    have hk : x - x₀ < (k : ℝ) + 1 := Int.lt_floor_add_one (x - x₀)
    dsimp only [zR]
    linarith
  have hzL_zero : f zL = 0 := by
    simpa only [zL, f.map_add_int] using hp₀
  have hzR_zero : f zR = 0 := by
    have hz := f.map_add_int x₀ (k + 1)
    push_cast at hz
    simpa only [zR, hz] using hp₀
  have hzL_lt : zL < x := lt_of_le_of_ne hzL_le fun h ↦ hx (h ▸ hzL_zero)
  let Z : Set ℝ := {u : ℝ | f u = 0}
  have hZ_closed : IsClosed Z := isClosed_eq f.continuous_coe continuous_const
  let SL : Set ℝ := Z ∩ Set.Icc zL x
  let SR : Set ℝ := Z ∩ Set.Icc x zR
  have hSL_closed : IsClosed SL := hZ_closed.inter isClosed_Icc
  have hSR_closed : IsClosed SR := hZ_closed.inter isClosed_Icc
  have hSL_ne : SL.Nonempty := ⟨zL, hzL_zero, le_rfl, hzL_lt.le⟩
  have hSR_ne : SR.Nonempty := ⟨zR, hzR_zero, hx_lt_zR.le, le_rfl⟩
  have hSL_bdd : BddAbove SL := ⟨x, fun _ h ↦ h.2.2⟩
  have hSR_bdd : BddBelow SR := ⟨x, fun _ h ↦ h.2.1⟩
  let a : ℝ := sSup SL
  let b : ℝ := sInf SR
  have ha_mem : a ∈ SL := hSL_closed.csSup_mem hSL_ne hSL_bdd
  have hb_mem : b ∈ SR := hSR_closed.csInf_mem hSR_ne hSR_bdd
  have ha_lt : a < x := lt_of_le_of_ne ha_mem.2.2 fun h ↦ hx (h ▸ ha_mem.1)
  have hx_lt_b : x < b := lt_of_le_of_ne hb_mem.2.1 fun h ↦ hx (h.symm ▸ hb_mem.1)
  have hba_le : b - a ≤ 1 := by
    have ha_ge : zL ≤ a := ha_mem.2.1
    have hb_le : b ≤ zR := hb_mem.2.2
    have hz : zR - zL = 1 := by
      dsimp only [zL, zR]
      ring
    linarith
  have hne_Ioo : ∀ u ∈ Set.Ioo a b, f u ≠ 0 := fun u hu hfu ↦ by
    rcases le_or_gt u x with hux | hxu
    · have hu_mem : u ∈ SL := ⟨hfu, ha_mem.2.1.trans hu.1.le, hux⟩
      exact hu.1.not_ge (le_csSup hSL_bdd hu_mem)
    · have hu_mem : u ∈ SR := ⟨hfu, hxu.le, hu.2.le.trans hb_mem.2.2⟩
      exact hu.2.not_ge (csInf_le hSR_bdd hu_mem)
  have hsign : (∀ u ∈ Set.Ioo a b, 0 < f u) ∨ (∀ u ∈ Set.Ioo a b, f u < 0) := by
    rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
    · refine Or.inr fun u hu ↦ ?_
      by_contra! hnonneg
      have hmem : (0 : ℝ) ∈ Set.uIcc (f u) (f x) := by
        rw [Set.uIcc_of_ge (hx_neg.le.trans hnonneg)]
        exact ⟨hx_neg.le, hnonneg⟩
      obtain ⟨c, hc, hfc⟩ := intermediate_value_uIcc f.continuous_coe.continuousOn hmem
      have hc_mem : c ∈ Set.Ioo a b :=
        Set.ordConnected_Ioo.uIcc_subset hu ⟨ha_lt, hx_lt_b⟩ hc
      exact hne_Ioo c hc_mem hfc
    · refine Or.inl fun u hu ↦ ?_
      by_contra! hnonpos
      have hmem : (0 : ℝ) ∈ Set.uIcc (f x) (f u) := by
        rw [Set.uIcc_of_ge (hnonpos.trans hx_pos.le)]
        exact ⟨hnonpos, hx_pos.le⟩
      obtain ⟨c, hc, hfc⟩ := intermediate_value_uIcc f.continuous_coe.continuousOn hmem
      have hc_mem : c ∈ Set.Ioo a b :=
        Set.ordConnected_Ioo.uIcc_subset ⟨ha_lt, hx_lt_b⟩ hu hc
      exact hne_Ioo c hc_mem hfc
  exact ⟨a, b, ha_lt, hx_lt_b, hba_le, ha_mem.1, hb_mem.1, hsign⟩

/-- If $f \in C^1(\mathbb{S}^1)$ has a zero and $f(x) \ne 0$, then the orbit map
$t \mapsto \varphi_f(t, e(x))$ on `UnitAddCircle` is injective. -/
theorem injective_circleFlow_of_exists_zero_of_ne_zero (f : CircleC1VectorField)
    (hzero : ∃ p₀ : UnitAddCircle, f.toCircle p₀ = 0) {x : ℝ} (hx : f x ≠ 0) :
    Injective (fun t : ℝ ↦ circleVectorField_to_continuousFlow f t (x : UnitAddCircle)) := by
  obtain ⟨a, b, hax, hxb, hba, ha, hb, hsign⟩ := exists_bracketing_zeros_of_ne_zero f hzero hx
  intro s t hst
  dsimp only at hst
  rw [circleVectorField_to_continuousFlow_coe, circleVectorField_to_continuousFlow_coe] at hst
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (f.realFlow s x)
    (f.realFlow t x)).mp hst
  have hs_mem := f.realFlow_mem_Ioo_of_zeros ha hb ⟨hax, hxb⟩ s
  have ht_mem := f.realFlow_mem_Ioo_of_zeros ha hb ⟨hax, hxb⟩ t
  have hlt1 : (-1 : ℝ) < f.realFlow s x - f.realFlow t x := by linarith [hs_mem.1, ht_mem.2]
  have hlt2 : f.realFlow s x - f.realFlow t x < 1 := by linarith [hs_mem.2, ht_mem.1]
  have hk1 : (-1 : ℤ) < k := by exact_mod_cast hk ▸ hlt1
  have hk2 : k < (1 : ℤ) := by exact_mod_cast hk ▸ hlt2
  have hk0 : k = 0 := by omega
  have hreal : f.realFlow s x = f.realFlow t x := by
    rw [hk0, Int.cast_zero] at hk
    linarith
  rcases hsign with hpos | hneg
  · exact (f.strictMono_realFlow_of_pos_on_Ioo ha hb ⟨hax, hxb⟩ hpos).injective hreal
  · exact (f.strictAnti_realFlow_of_neg_on_Ioo ha hb ⟨hax, hxb⟩ hneg).injective hreal

/-- If $f \in C^1(\mathbb{S}^1)$ has a zero and $\bar{f}(p) \ne 0$, then the period subgroup of
$p$ under `circleVectorField_to_continuousFlow f` is `⊥`. -/
theorem periods_circleFlow_eq_bot_of_exists_zero_of_ne_zero (f : CircleC1VectorField)
    (hzero : ∃ p₀ : UnitAddCircle, f.toCircle p₀ = 0) {p : UnitAddCircle}
    (hp : f.toCircle p ≠ 0) :
    (circleVectorField_to_continuousFlow f).periods p = ⊥ := by
  induction p using QuotientAddGroup.induction_on with | H x =>
  rw [f.toCircle_coe] at hp
  have hinj := injective_circleFlow_of_exists_zero_of_ne_zero f hzero hp
  rw [eq_bot_iff]
  intro t ht
  rw [Flow.mem_periods] at ht
  exact hinj (ht.trans ((circleVectorField_to_continuousFlow f).map_zero_apply _).symm)

/-- If $f \in C^1(\mathbb{S}^1)$ has at least one zero, then every $p \in \mathbb{S}^1$ has
`minimalPeriod p = 0` under `circleVectorField_to_continuousFlow f`. -/
theorem minimalPeriod_circleFlow_eq_zero_of_exists_zero (f : CircleC1VectorField)
    (hzero : ∃ p₀ : UnitAddCircle, f.toCircle p₀ = 0) (p : UnitAddCircle) :
    (circleVectorField_to_continuousFlow f).minimalPeriod p = 0 := by
  by_cases hp : f.toCircle p = 0
  · exact Flow.minimalPeriod_eq_zero_of_forall_apply_eq (circleVectorField_to_continuousFlow f)
      ((f.forall_circleFlow_eq_self_iff p).mpr hp)
  · refine le_antisymm ?_ ((circleVectorField_to_continuousFlow f).minimalPeriod_nonneg p)
    by_contra! hpos
    obtain ⟨-, t, ht0, ht⟩ := (circleVectorField_to_continuousFlow f).minimalPeriod_pos_iff.mp hpos
    have hmem : t ∈ (circleVectorField_to_continuousFlow f).periods p :=
      (Flow.mem_periods _).mpr ht
    rw [periods_circleFlow_eq_bot_of_exists_zero_of_ne_zero f hzero hp,
      AddSubgroup.mem_bot] at hmem
    exact ht0 hmem

/-- If $f \in C^1(\mathbb{S}^1)$ has at least one zero, then
`circleVectorField_to_continuousFlow f` has no periodic trajectories. -/
theorem isEmpty_periodicTrajectory_circleFlow_of_exists_zero (f : CircleC1VectorField)
    (hzero : ∃ p₀ : UnitAddCircle, f.toCircle p₀ = 0) :
    IsEmpty (Flow.PeriodicTrajectory (circleVectorField_to_continuousFlow f)) :=
  ⟨fun γ ↦ (minimalPeriod_circleFlow_eq_zero_of_exists_zero f hzero γ.point).not_gt
    γ.minimalPeriod_pos⟩

/-- If $f \in C^1(\mathbb{S}^1)$ has at least one zero, then
`circleVectorField_to_continuousFlow f` has no closed orbits. -/
theorem isEmpty_closedOrbit_circleFlow_of_exists_zero (f : CircleC1VectorField)
    (hzero : ∃ p₀ : UnitAddCircle, f.toCircle p₀ = 0) :
    IsEmpty (Flow.ClosedOrbit (circleVectorField_to_continuousFlow f)) :=
  ⟨fun γ ↦ γ.ind fun τ ↦
    (isEmpty_periodicTrajectory_circleFlow_of_exists_zero f hzero).false τ⟩

/-- In a Hausdorff space, if a trajectory $t \mapsto \phi(t, x)$ converges to $q$ along a
nontrivial filter $l$, then `omegaLimit l ϕ {x} = {q}`. -/
theorem omegaLimit_singleton_eq_of_tendsto {τ α : Type*} [TopologicalSpace α]
    [T2Space α] {l : Filter τ} [NeBot l] (ϕ : τ → α → α) {x q : α}
    (hlim : Tendsto (fun t ↦ ϕ t x) l (𝓝 q)) :
    omegaLimit l ϕ {x} = {q} := by
  ext y
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, mem_singleton_iff]
  constructor
  · intro hy
    have hmap : Tendsto (fun t ↦ ϕ t x) l (𝓝 q) := hlim
    have hy' : ClusterPt y (Filter.map (fun t ↦ ϕ t x) l) := hy
    by_contra hne
    obtain ⟨U, V, hU, hV, hyU, hqV, hdisj⟩ := t2_separation hne
    have hev : ∀ᶠ z in Filter.map (fun t ↦ ϕ t x) l, z ∈ V :=
      hmap (hV.mem_nhds hqV)
    have hfreq : ∃ᶠ z in Filter.map (fun t ↦ ϕ t x) l, z ∈ U :=
      hy'.frequently (hU.mem_nhds hyU)
    obtain ⟨z, hzU, hzV⟩ := (hfreq.and_eventually hev).exists
    exact hdisj.le_bot ⟨hzU, hzV⟩
  · rintro rfl
    exact ClusterPt.of_le_nhds hlim

/-- **Equilibrium $\omega$- and $\alpha$-limit dichotomy for vanishing circle vector fields**: if
$f \in C^1(\mathbb{S}^1)$ vanishes at some point $p_0 \in \mathbb{S}^1$, then:
(a) `circleVectorField_to_continuousFlow f` admits no periodic trajectories and every point has
minimal period $0$;
(b) for every $x \in \mathbb{R}$, the real trajectory $t \mapsto \Phi_f(t, x)$ is monotone or
antitone, and its circle projection converges in both forward and backward time to equilibria
$q_+, q_- \in \mathbb{S}^1$ with $\omega^+(\{e(x)\}) = \{q_+\}$ and
$\omega^-(\{e(x)\}) = \{q_-\}$. -/
theorem vanishingCircleField_omegaLimit_equilibrium (f : CircleC1VectorField)
    (hzero : ∃ p₀ : UnitAddCircle, f.toCircle p₀ = 0) :
    (IsEmpty (Flow.PeriodicTrajectory (circleVectorField_to_continuousFlow f)) ∧
      ∀ p : UnitAddCircle, (circleVectorField_to_continuousFlow f).minimalPeriod p = 0) ∧
    (∀ x : ℝ,
      (Monotone (fun t : ℝ ↦ f.realFlow t x) ∨ Antitone (fun t : ℝ ↦ f.realFlow t x)) ∧
      ∃ qPos qNeg : UnitAddCircle,
        f.toCircle qPos = 0 ∧ f.toCircle qNeg = 0 ∧
        (x : UnitAddCircle) ∈ (circleVectorField_to_continuousFlow f).stableSet qPos ∧
        (x : UnitAddCircle) ∈ (circleVectorField_to_continuousFlow f).unstableSet qNeg ∧
        omegaLimit Filter.atTop (circleVectorField_to_continuousFlow f) {(x : UnitAddCircle)} =
          {qPos} ∧
        omegaLimit Filter.atBot (circleVectorField_to_continuousFlow f) {(x : UnitAddCircle)} =
          {qNeg}) := by
  refine ⟨⟨isEmpty_periodicTrajectory_circleFlow_of_exists_zero f hzero,
    minimalPeriod_circleFlow_eq_zero_of_exists_zero f hzero⟩, fun x ↦ ?_⟩
  by_cases hx : f x = 0
  · have hconst : ∀ t : ℝ, f.realFlow t x = x := (f.forall_realFlow_eq_self_iff x).mpr hx
    have hconst_circle : ∀ t : ℝ,
        circleVectorField_to_continuousFlow f t (x : UnitAddCircle) = (x : UnitAddCircle) :=
      fun t ↦ by rw [circleVectorField_to_continuousFlow_coe, hconst t]
    have htop : Tendsto
        (fun t : ℝ ↦ circleVectorField_to_continuousFlow f t (x : UnitAddCircle))
        Filter.atTop (𝓝 (x : UnitAddCircle)) :=
      tendsto_const_nhds.congr fun t ↦ (hconst_circle t).symm
    have hbot : Tendsto
        (fun t : ℝ ↦ circleVectorField_to_continuousFlow f t (x : UnitAddCircle))
        Filter.atBot (𝓝 (x : UnitAddCircle)) :=
      tendsto_const_nhds.congr fun t ↦ (hconst_circle t).symm
    have hmono : Monotone (fun t : ℝ ↦ f.realFlow t x) := fun s t _ ↦ by
      dsimp only
      rw [hconst s, hconst t]
    refine ⟨Or.inl hmono, (x : UnitAddCircle), (x : UnitAddCircle),
      by rwa [f.toCircle_coe], by rwa [f.toCircle_coe],
      (Flow.mem_stableSet).mpr htop, (Flow.mem_unstableSet).mpr hbot,
      omegaLimit_singleton_eq_of_tendsto _ htop,
      omegaLimit_singleton_eq_of_tendsto _ hbot⟩
  · obtain ⟨a, b, hax, hxb, -, ha, hb, hsign⟩ := exists_bracketing_zeros_of_ne_zero f hzero hx
    have hcont : Continuous ((↑) : ℝ → UnitAddCircle) := AddCircle.continuous_mk' 1
    rcases hsign with hpos | hneg
    · have hmono : Monotone (fun t : ℝ ↦ f.realFlow t x) :=
        (f.strictMono_realFlow_of_pos_on_Ioo ha hb ⟨hax, hxb⟩ hpos).monotone
      have htop : Tendsto
          (fun t : ℝ ↦ circleVectorField_to_continuousFlow f t (x : UnitAddCircle))
          Filter.atTop (𝓝 (b : UnitAddCircle)) := by
        simpa only [Function.comp_def, circleVectorField_to_continuousFlow_coe] using
          (hcont.tendsto b).comp (f.tendsto_realFlow_atTop_of_pos_on_Ioo ha hb ⟨hax, hxb⟩ hpos)
      have hbot : Tendsto
          (fun t : ℝ ↦ circleVectorField_to_continuousFlow f t (x : UnitAddCircle))
          Filter.atBot (𝓝 (a : UnitAddCircle)) := by
        simpa only [Function.comp_def, circleVectorField_to_continuousFlow_coe] using
          (hcont.tendsto a).comp (f.tendsto_realFlow_atBot_of_pos_on_Ioo ha hb ⟨hax, hxb⟩ hpos)
      refine ⟨Or.inl hmono, (b : UnitAddCircle), (a : UnitAddCircle),
        by rwa [f.toCircle_coe], by rwa [f.toCircle_coe],
        (Flow.mem_stableSet).mpr htop, (Flow.mem_unstableSet).mpr hbot,
        omegaLimit_singleton_eq_of_tendsto _ htop,
        omegaLimit_singleton_eq_of_tendsto _ hbot⟩
    · have hanti : Antitone (fun t : ℝ ↦ f.realFlow t x) :=
        (f.strictAnti_realFlow_of_neg_on_Ioo ha hb ⟨hax, hxb⟩ hneg).antitone
      have htop : Tendsto
          (fun t : ℝ ↦ circleVectorField_to_continuousFlow f t (x : UnitAddCircle))
          Filter.atTop (𝓝 (a : UnitAddCircle)) := by
        simpa only [Function.comp_def, circleVectorField_to_continuousFlow_coe] using
          (hcont.tendsto a).comp (f.tendsto_realFlow_atTop_of_neg_on_Ioo ha hb ⟨hax, hxb⟩ hneg)
      have hbot : Tendsto
          (fun t : ℝ ↦ circleVectorField_to_continuousFlow f t (x : UnitAddCircle))
          Filter.atBot (𝓝 (b : UnitAddCircle)) := by
        simpa only [Function.comp_def, circleVectorField_to_continuousFlow_coe] using
          (hcont.tendsto b).comp (f.tendsto_realFlow_atBot_of_neg_on_Ioo ha hb ⟨hax, hxb⟩ hneg)
      refine ⟨Or.inr hanti, (a : UnitAddCircle), (b : UnitAddCircle),
        by rwa [f.toCircle_coe], by rwa [f.toCircle_coe],
        (Flow.mem_stableSet).mpr htop, (Flow.mem_unstableSet).mpr hbot,
        omegaLimit_singleton_eq_of_tendsto _ htop,
        omegaLimit_singleton_eq_of_tendsto _ hbot⟩

/-- **Global Poincaré–Bendixson dichotomy on $\mathbb{S}^1$**: every $f \in C^1(\mathbb{S}^1)$
either vanishes nowhere (in which case every point has minimal period $T(f) > 0$ and its flow is
$C^1$-conjugate to constant rotation) or vanishes at some point on $\mathbb{S}^1$ (in which case
there are no periodic trajectories and every trajectory converges monotonically in $\pm\infty$ to
equilibria). -/
theorem circleVectorField_global_dichotomy (f : CircleC1VectorField) :
    ((∀ x : ℝ, f x ≠ 0) ∧
      (∀ p : UnitAddCircle,
        (circleVectorField_to_continuousFlow f).minimalPeriod p = f.periodIntegral) ∧
      0 < f.periodIntegral) ∨
    ((∃ p₀ : UnitAddCircle, f.toCircle p₀ = 0) ∧
      IsEmpty (Flow.PeriodicTrajectory (circleVectorField_to_continuousFlow f)) ∧
      (∀ x : ℝ, ∃ qPos qNeg : UnitAddCircle,
        f.toCircle qPos = 0 ∧ f.toCircle qNeg = 0 ∧
        (x : UnitAddCircle) ∈ (circleVectorField_to_continuousFlow f).stableSet qPos ∧
        (x : UnitAddCircle) ∈ (circleVectorField_to_continuousFlow f).unstableSet qNeg)) := by
  by_cases hzero : ∃ p₀ : UnitAddCircle, f.toCircle p₀ = 0
  · obtain ⟨⟨hempty, -⟩, hlim⟩ := vanishingCircleField_omegaLimit_equilibrium f hzero
    refine Or.inr ⟨hzero, hempty, fun x ↦ ?_⟩
    obtain ⟨-, qPos, qNeg, hqPos, hqNeg, hst, hun, -, -⟩ := hlim x
    exact ⟨qPos, qNeg, hqPos, hqNeg, hst, hun⟩
  · have hne : ∀ x : ℝ, f x ≠ 0 := fun x hx ↦ hzero ⟨(x : UnitAddCircle), by rwa [f.toCircle_coe]⟩
    obtain ⟨⟨hpos, -, -⟩, hper, -⟩ := nonvanishingCircleField_closedOrbit_exactPeriod f hne
    exact Or.inl ⟨hne, fun p ↦ (hper p).1, hpos⟩

end VanishingEquilibriumDichotomy

section Witnesses

/-- Concrete constant non-vanishing witness: for $c \ne 0$, `CircleC1VectorField.const c` has
minimal period $|c|^{-1}$ and period subgroup $\mathbb{Z} \cdot |c|^{-1}$ at every point. -/
theorem const_nonvanishing_witness {c : ℝ} (hc : c ≠ 0) (p : UnitAddCircle) :
    (circleVectorField_to_continuousFlow (CircleC1VectorField.const c)).minimalPeriod p = |c|⁻¹ ∧
      (circleVectorField_to_continuousFlow (CircleC1VectorField.const c)).periods p =
        AddSubgroup.zmultiples |c|⁻¹ := by
  have hne : ∀ x : ℝ, CircleC1VectorField.const c x ≠ 0 := fun _ ↦ hc
  obtain ⟨-, hper, -⟩ :=
    nonvanishingCircleField_closedOrbit_exactPeriod (CircleC1VectorField.const c) hne
  have hT := CircleC1VectorField.periodIntegral_const hc
  simpa only [hT] using hper p

/-- Non-constant nowhere-vanishing circle vector field $x \mapsto 2 + \sin(2\pi x)$. -/
noncomputable def twoAddSinTwoPi : CircleC1VectorField :=
  CircleC1VectorField.const 2 + CircleC1VectorField.sinTwoPi

/-- Definitional unfolding of `twoAddSinTwoPi`. -/
lemma twoAddSinTwoPi_def :
    twoAddSinTwoPi = CircleC1VectorField.const 2 + CircleC1VectorField.sinTwoPi := by
  unfold twoAddSinTwoPi
  rfl

/-- Pointwise evaluation of `twoAddSinTwoPi`. -/
@[simp]
lemma twoAddSinTwoPi_apply (x : ℝ) : twoAddSinTwoPi x = 2 + Real.sin (2 * Real.pi * x) := by
  rw [twoAddSinTwoPi_def, CircleC1VectorField.add_apply, CircleC1VectorField.const_apply,
    CircleC1VectorField.sinTwoPi_apply]

/-- Positivity and exact period-integral witness for the non-constant vector field
`twoAddSinTwoPi`. -/
theorem twoAddSinTwoPi_pos_and_exactPeriod :
    (∀ x : ℝ, 0 < twoAddSinTwoPi x) ∧
    0 < twoAddSinTwoPi.periodIntegral ∧
    (∀ p : UnitAddCircle,
      (circleVectorField_to_continuousFlow twoAddSinTwoPi).minimalPeriod p =
        twoAddSinTwoPi.periodIntegral) := by
  have hpos : ∀ x : ℝ, 0 < twoAddSinTwoPi x := fun x ↦ by
    rw [twoAddSinTwoPi_apply]
    linarith [Real.neg_one_le_sin (2 * Real.pi * x)]
  obtain ⟨⟨hTpos, -, -⟩, hper, -⟩ :=
    nonvanishingCircleField_closedOrbit_exactPeriod twoAddSinTwoPi fun x ↦ (hpos x).ne'
  exact ⟨hpos, hTpos, fun p ↦ (hper p).1⟩

/-- Vanishing witness for `CircleC1VectorField.sinTwoPi`: it has no periodic trajectories, and
at $x = 1/4$ its forward and backward $\omega$-limit sets are $\{e(1/2)\}$ and $\{0\}$. -/
theorem sinTwoPi_vanishing_witness :
    IsEmpty (Flow.PeriodicTrajectory
      (circleVectorField_to_continuousFlow CircleC1VectorField.sinTwoPi)) ∧
    omegaLimit Filter.atTop (circleVectorField_to_continuousFlow CircleC1VectorField.sinTwoPi)
      {((1 / 4 : ℝ) : UnitAddCircle)} = {((1 / 2 : ℝ) : UnitAddCircle)} ∧
    omegaLimit Filter.atBot (circleVectorField_to_continuousFlow CircleC1VectorField.sinTwoPi)
      {((1 / 4 : ℝ) : UnitAddCircle)} = {(0 : UnitAddCircle)} := by
  have h0 : CircleC1VectorField.sinTwoPi 0 = 0 := by
    rw [CircleC1VectorField.sinTwoPi_apply, mul_zero, Real.sin_zero]
  have hhalf : CircleC1VectorField.sinTwoPi (1 / 2) = 0 := by
    rw [CircleC1VectorField.sinTwoPi_apply,
      show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi]
  have hpos : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < CircleC1VectorField.sinTwoPi u := fun u hu ↦ by
    rw [CircleC1VectorField.sinTwoPi_apply]
    have hlo : 0 < 2 * Real.pi * u := mul_pos (mul_pos two_pos Real.pi_pos) hu.1
    have hhi : 2 * Real.pi * u < Real.pi := by
      have h2u : 2 * u < 1 := by linarith [hu.2]
      calc
        2 * Real.pi * u = Real.pi * (2 * u) := by ring
        _ < Real.pi * 1 := mul_lt_mul_of_pos_left h2u Real.pi_pos
        _ = Real.pi := mul_one Real.pi
    exact Real.sin_pos_of_pos_of_lt_pi hlo hhi
  have hx : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hcont : Continuous ((↑) : ℝ → UnitAddCircle) := AddCircle.continuous_mk' 1
  have htop : Tendsto
      (fun t : ℝ ↦ circleVectorField_to_continuousFlow CircleC1VectorField.sinTwoPi t
        ((1 / 4 : ℝ) : UnitAddCircle))
      Filter.atTop (𝓝 ((1 / 2 : ℝ) : UnitAddCircle)) := by
    simpa only [Function.comp_def, circleVectorField_to_continuousFlow_coe] using
      (hcont.tendsto (1 / 2)).comp
        (CircleC1VectorField.sinTwoPi.tendsto_realFlow_atTop_of_pos_on_Ioo h0 hhalf hx hpos)
  have hbot : Tendsto
      (fun t : ℝ ↦ circleVectorField_to_continuousFlow CircleC1VectorField.sinTwoPi t
        ((1 / 4 : ℝ) : UnitAddCircle))
      Filter.atBot (𝓝 (0 : UnitAddCircle)) := by
    have h0' := (hcont.tendsto 0).comp
      (CircleC1VectorField.sinTwoPi.tendsto_realFlow_atBot_of_pos_on_Ioo h0 hhalf hx hpos)
    have hcoe0 : ((0 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_zero (1 : ℝ)
    simpa only [Function.comp_def, circleVectorField_to_continuousFlow_coe, hcoe0] using h0'
  refine ⟨isEmpty_periodicTrajectory_circleFlow_of_exists_zero CircleC1VectorField.sinTwoPi
    ⟨(0 : UnitAddCircle), by
      rw [← AddCircle.coe_zero (1 : ℝ), CircleC1VectorField.toCircle_coe,
        CircleC1VectorField.sinTwoPi_apply, mul_zero, Real.sin_zero]⟩,
    omegaLimit_singleton_eq_of_tendsto _ htop,
    omegaLimit_singleton_eq_of_tendsto _ hbot⟩

/-- Non-hyperbolic homoclinic witness for `CircleC1VectorField.oneSubCosTwoPi`: the trajectory of
$1/2$ lies in both the stable and unstable sets of $0 \in \mathbb{S}^1$, and both forward and
backward $\omega$-limit sets equal $\{0\}$. -/
theorem oneSubCosTwoPi_homoclinic_witness :
    ¬ CircleC1VectorField.oneSubCosTwoPi.IsHyperbolicZero (0 : UnitAddCircle) ∧
    ((1 / 2 : ℝ) : UnitAddCircle) ∈
      (circleVectorField_to_continuousFlow CircleC1VectorField.oneSubCosTwoPi).stableSet
        (0 : UnitAddCircle) ∧
    ((1 / 2 : ℝ) : UnitAddCircle) ∈
      (circleVectorField_to_continuousFlow CircleC1VectorField.oneSubCosTwoPi).unstableSet
        (0 : UnitAddCircle) ∧
    omegaLimit Filter.atTop
      (circleVectorField_to_continuousFlow CircleC1VectorField.oneSubCosTwoPi)
      {((1 / 2 : ℝ) : UnitAddCircle)} = {(0 : UnitAddCircle)} ∧
    omegaLimit Filter.atBot
      (circleVectorField_to_continuousFlow CircleC1VectorField.oneSubCosTwoPi)
      {((1 / 2 : ℝ) : UnitAddCircle)} = {(0 : UnitAddCircle)} := by
  have h0 : CircleC1VectorField.oneSubCosTwoPi 0 = 0 := by
    rw [CircleC1VectorField.oneSubCosTwoPi_apply, mul_zero, Real.cos_zero, sub_self]
  have h1 : CircleC1VectorField.oneSubCosTwoPi 1 = 0 := by
    rw [CircleC1VectorField.oneSubCosTwoPi_apply, mul_one, Real.cos_two_pi, sub_self]
  have hpos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < CircleC1VectorField.oneSubCosTwoPi u := fun u hu ↦ by
    rw [CircleC1VectorField.oneSubCosTwoPi_apply, sub_pos]
    refine lt_of_le_of_ne (Real.cos_le_one _) fun hcos ↦ ?_
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (2 * Real.pi * u)).mp hcos
    have hun : u = n := by
      have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      exact mul_left_cancel₀ hpi (by linarith)
    have hn0 : (0 : ℤ) < n := by exact_mod_cast hun ▸ hu.1
    have hn1 : n < (1 : ℤ) := by exact_mod_cast hun ▸ hu.2
    omega
  have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcont : Continuous ((↑) : ℝ → UnitAddCircle) := AddCircle.continuous_mk' 1
  have htop : Tendsto
      (fun t : ℝ ↦ circleVectorField_to_continuousFlow CircleC1VectorField.oneSubCosTwoPi t
        ((1 / 2 : ℝ) : UnitAddCircle))
      Filter.atTop (𝓝 (0 : UnitAddCircle)) := by
    have hlim := (hcont.tendsto 1).comp
      (CircleC1VectorField.oneSubCosTwoPi.tendsto_realFlow_atTop_of_pos_on_Ioo h0 h1 hx hpos)
    have hcoe1 : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period (1 : ℝ)
    simpa only [Function.comp_def, circleVectorField_to_continuousFlow_coe, hcoe1] using hlim
  have hbot : Tendsto
      (fun t : ℝ ↦ circleVectorField_to_continuousFlow CircleC1VectorField.oneSubCosTwoPi t
        ((1 / 2 : ℝ) : UnitAddCircle))
      Filter.atBot (𝓝 (0 : UnitAddCircle)) := by
    have hlim := (hcont.tendsto 0).comp
      (CircleC1VectorField.oneSubCosTwoPi.tendsto_realFlow_atBot_of_pos_on_Ioo h0 h1 hx hpos)
    have hcoe0 : ((0 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_zero (1 : ℝ)
    simpa only [Function.comp_def, circleVectorField_to_continuousFlow_coe, hcoe0] using hlim
  exact ⟨CircleC1VectorField.not_isHyperbolicZero_oneSubCosTwoPi_zero,
    (Flow.mem_stableSet).mpr htop, (Flow.mem_unstableSet).mpr hbot,
    omegaLimit_singleton_eq_of_tendsto _ htop,
    omegaLimit_singleton_eq_of_tendsto _ hbot⟩

end Witnesses

end Dynamics.ClosedOrbitInterop
