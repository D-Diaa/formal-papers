module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Adapted

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PaperLib.Probability.FunctionalLimit.Donsker
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Pathwise Time-Dependent Additive-Noise SDEs in Banach Spaces

This module formalizes pathwise time-dependent additive-noise integral equations
$Y_t = y_0 + \int_0^t b(s, Y_s)\,\mathrm{d}s + (w_t - w_0)$ in a real Banach space $E$ driven by
continuous trajectories $w : \mathbb{R}_{\ge 0} \to E$, together with multivariate standard
Brownian motion on $\mathbb{R}^d$, proved entirely under standard Lean axioms:

1. **Pathwise time-dependent and autonomous additive-noise SDEs**
   (`ProbabilityTheory.SolvesPathwiseTimeAdditiveSDE`,
   `ProbabilityTheory.SolvesPathwiseAutonomousAdditiveSDE`,
   `ProbabilityTheory.solvesPathwiseTimeAdditiveSDE_zero_drift`): sample-path continuity and the
   Bochner integral identity on $\mathbb{R}_{\ge 0}$, initial-value evaluation, congruence, and
   the zero-drift closed form.
2. **Quantitative Grönwall stability and pathwise uniqueness**
   (`ProbabilityTheory.norm_sub_le_of_solvesPathwiseTimeAdditiveSDE_of_bound`,
   `ProbabilityTheory.SolvesPathwiseTimeAdditiveSDE.unique`): integrating-factor Grönwall
   estimates on finite horizons $[0, T]$ under time-continuous, locally-in-time Lipschitz drifts,
   yielding global pathwise uniqueness.
3. **Global Picard–Bielecki well-posedness and autonomous specialization**
   (`ProbabilityTheory.picardTimeAdditiveSDE`,
   `ProbabilityTheory.pathwiseTimeAdditiveSDESolution`,
   `ProbabilityTheory.solvesPathwiseTimeAdditiveSDE_pathwiseTimeAdditiveSDESolution`,
   `ProbabilityTheory.eq_pathwiseTimeAdditiveSDESolution_of_solvesPathwiseTimeAdditiveSDE`,
   `ProbabilityTheory.existsUnique_solvesPathwiseTimeAdditiveSDE`,
   `ProbabilityTheory.solvesPathwiseAutonomousAdditiveSDE_pathwiseTimeAdditiveSDESolution`,
   `ProbabilityTheory.existsUnique_solvesPathwiseAutonomousAdditiveSDE`): Bielecki-weighted
   contraction bounds on each $[0, T]$, uniform convergence of Picard iterates in complete normed
   spaces, global existence and uniqueness, and autonomous `LipschitzWith` corollaries.
4. **Strong filtration adaptedness**
   (`ProbabilityTheory.stronglyAdapted_pathwiseTimeAdditiveSDESolution`): preservation of strong
   $(\mathcal{F}_t)$-adaptedness for random $\mathcal{F}_0$-measurable initial states and
   continuous strongly $(\mathcal{F}_t)$-adapted drivers in arbitrary Banach spaces.
5. **Multivariate standard Brownian motion**
   (`ProbabilityTheory.IsStandardBrownianMotion`,
   `ProbabilityTheory.IsStandardBrownianMotion.ae_continuous`,
   `ProbabilityTheory.IsStandardBrownianMotion.zero_ae_eq`): coordinatewise real Brownian motion
   with independent coordinate trajectories in `EuclideanSpace ℝ (Fin d)`.
6. **Non-vacuity and finite-time blowup witnesses**
   (`ProbabilityTheory.solvesPathwiseTimeAdditiveSDE_exp_id`,
   `ProbabilityTheory.not_solvesPathwiseTimeAdditiveSDE_const_id`,
   `ProbabilityTheory.not_exists_solvesPathwiseTimeAdditiveSDE_sq`): explicit linear-drift
   exponential solution, constant-path counterexample, and quadratic Riccati blowup obstruction.

## Main declarations

* `ProbabilityTheory.SolvesPathwiseTimeAdditiveSDE`,
  `ProbabilityTheory.SolvesPathwiseAutonomousAdditiveSDE`,
  `ProbabilityTheory.solvesPathwiseTimeAdditiveSDE_zero_drift`: pathwise time-dependent and
  autonomous additive-noise integral SDE predicates and zero-drift characterization.
* `ProbabilityTheory.picardTimeAdditiveSDE`,
  `ProbabilityTheory.pathwiseTimeAdditiveSDESolution`: Picard iteration and canonical pathwise
  solution map in Banach spaces.
* `ProbabilityTheory.norm_sub_le_of_solvesPathwiseTimeAdditiveSDE_of_bound`,
  `ProbabilityTheory.SolvesPathwiseTimeAdditiveSDE.unique`: quantitative Grönwall stability and
  pathwise uniqueness.
* `ProbabilityTheory.solvesPathwiseTimeAdditiveSDE_pathwiseTimeAdditiveSDESolution`,
  `ProbabilityTheory.eq_pathwiseTimeAdditiveSDESolution_of_solvesPathwiseTimeAdditiveSDE`,
  `ProbabilityTheory.existsUnique_solvesPathwiseTimeAdditiveSDE`,
  `ProbabilityTheory.solvesPathwiseAutonomousAdditiveSDE_pathwiseTimeAdditiveSDESolution`,
  `ProbabilityTheory.existsUnique_solvesPathwiseAutonomousAdditiveSDE`: global Picard–Bielecki
  existence and uniqueness and autonomous `LipschitzWith` specializations.
* `ProbabilityTheory.stronglyAdapted_pathwiseTimeAdditiveSDESolution`: strong filtration
  adaptedness of the pathwise solution map.
* `ProbabilityTheory.IsStandardBrownianMotion`: multivariate standard Brownian motion on
  `EuclideanSpace ℝ (Fin d)`.
* `ProbabilityTheory.solvesPathwiseTimeAdditiveSDE_exp_id`,
  `ProbabilityTheory.not_solvesPathwiseTimeAdditiveSDE_const_id`,
  `ProbabilityTheory.not_exists_solvesPathwiseTimeAdditiveSDE_sq`,
  `ProbabilityTheory.exists_isStandardBrownianMotion`,
  `ProbabilityTheory.not_isStandardBrownianMotion_zero`: positive and negative carrier
  witnesses.
-/

public section

namespace ProbabilityTheory

open MeasureTheory Filter Set Real
open scoped NNReal ENNReal Topology

universe u

section Definition

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A trajectory $Y : \mathbb{R}_{\ge 0} \to E$ in a real normed space $E$ solves the pathwise
time-dependent additive-noise integral SDE with drift $b : \mathbb{R} \to E \to E$, initial state
$y_0 \in E$, and driving path $w : \mathbb{R}_{\ge 0} \to E$ if $Y$ is continuous and satisfies
$Y_t = y_0 + \int_0^t b(s, Y_s)\,\mathrm{d}s + (w_t - w_0)$ for every $t \ge 0$. -/
def SolvesPathwiseTimeAdditiveSDE (b : ℝ → E → E) (y₀ : E) (w Y : ℝ≥0 → E) : Prop :=
  Continuous Y ∧
    ∀ t : ℝ≥0, Y t = y₀ + (∫ s in (0 : ℝ)..(t : ℝ), b s (Y s.toNNReal)) + (w t - w 0)

/-- Definitional equation unfolding `ProbabilityTheory.SolvesPathwiseTimeAdditiveSDE`. -/
lemma solvesPathwiseTimeAdditiveSDE_def (b : ℝ → E → E) (y₀ : E) (w Y : ℝ≥0 → E) :
    SolvesPathwiseTimeAdditiveSDE b y₀ w Y = (Continuous Y ∧
      ∀ t : ℝ≥0, Y t = y₀ + (∫ s in (0 : ℝ)..(t : ℝ), b s (Y s.toNNReal)) + (w t - w 0)) := by
  rfl

/-- Logical characterization of `ProbabilityTheory.SolvesPathwiseTimeAdditiveSDE` as path
continuity together with the Bochner integral identity at every nonnegative time. -/
lemma solvesPathwiseTimeAdditiveSDE_iff {b : ℝ → E → E} {y₀ : E} {w Y : ℝ≥0 → E} :
    SolvesPathwiseTimeAdditiveSDE b y₀ w Y ↔ Continuous Y ∧
      ∀ t : ℝ≥0, Y t = y₀ + (∫ s in (0 : ℝ)..(t : ℝ), b s (Y s.toNNReal)) + (w t - w 0) :=
  Iff.rfl

namespace SolvesPathwiseTimeAdditiveSDE

variable {b : ℝ → E → E} {y₀ : E} {w Y : ℝ≥0 → E}

/-- Sample-path continuity of a solution to a pathwise time-dependent additive-noise SDE. -/
protected lemma continuous (hY : SolvesPathwiseTimeAdditiveSDE b y₀ w Y) : Continuous Y := hY.1

/-- Pointwise Bochner integral identity of a pathwise time-dependent additive-noise SDE
solution. -/
protected lemma eq_at (hY : SolvesPathwiseTimeAdditiveSDE b y₀ w Y) (t : ℝ≥0) :
    Y t = y₀ + (∫ s in (0 : ℝ)..(t : ℝ), b s (Y s.toNNReal)) + (w t - w 0) := hY.2 t

/-- Every pathwise time-dependent additive-noise SDE solution starts at $Y_0 = y_0$. -/
protected lemma apply_zero (hY : SolvesPathwiseTimeAdditiveSDE b y₀ w Y) : Y 0 = y₀ := by
  simpa using hY.eq_at 0

/-- Congruence of `ProbabilityTheory.SolvesPathwiseTimeAdditiveSDE` under pointwise equality of
the drift, driving trajectory, and solution trajectory. -/
lemma congr {b' : ℝ → E → E} {w' Y' : ℝ≥0 → E}
    (hY : SolvesPathwiseTimeAdditiveSDE b y₀ w Y)
    (hb : ∀ t y, b t y = b' t y) (hw : ∀ t, w t = w' t) (hYY' : ∀ t, Y t = Y' t) :
    SolvesPathwiseTimeAdditiveSDE b' y₀ w' Y' := by
  have hYeq : Y = Y' := funext hYY'
  subst hYeq
  refine ⟨hY.continuous, fun t ↦ ?_⟩
  simpa [hb, hw] using hY.eq_at t

end SolvesPathwiseTimeAdditiveSDE

/-- For zero drift $b \equiv 0$ and a continuous driving trajectory $w$, the unique pathwise
additive-noise SDE solution starting at $y_0$ is $t \mapsto y_0 + (w_t - w_0)$. -/
theorem solvesPathwiseTimeAdditiveSDE_zero_drift {y₀ : E} {w Y : ℝ≥0 → E} (hw : Continuous w) :
    SolvesPathwiseTimeAdditiveSDE 0 y₀ w Y ↔ ∀ t : ℝ≥0, Y t = y₀ + (w t - w 0) := by
  constructor
  · intro hY t
    simpa using hY.eq_at t
  · intro hY
    have hYeq : Y = fun t ↦ y₀ + (w t - w 0) := funext hY
    rw [hYeq, solvesPathwiseTimeAdditiveSDE_iff]
    exact ⟨continuous_const.add (hw.sub continuous_const), fun t ↦ by simp⟩

/-- A trajectory $Y : \mathbb{R}_{\ge 0} \to E$ solves the pathwise autonomous additive-noise
integral SDE with drift $b : E \to E$, initial state $y_0 \in E$, and driving path $w$ if it
solves `ProbabilityTheory.SolvesPathwiseTimeAdditiveSDE` for the time-independent drift
$(s, y) \mapsto b(y)$. -/
def SolvesPathwiseAutonomousAdditiveSDE (b : E → E) (y₀ : E) (w Y : ℝ≥0 → E) : Prop :=
  SolvesPathwiseTimeAdditiveSDE (fun _ ↦ b) y₀ w Y

/-- Definitional equation unfolding `ProbabilityTheory.SolvesPathwiseAutonomousAdditiveSDE`. -/
lemma solvesPathwiseAutonomousAdditiveSDE_def (b : E → E) (y₀ : E) (w Y : ℝ≥0 → E) :
    SolvesPathwiseAutonomousAdditiveSDE b y₀ w Y =
      SolvesPathwiseTimeAdditiveSDE (fun _ ↦ b) y₀ w Y := by
  rfl

/-- Logical characterization of `ProbabilityTheory.SolvesPathwiseAutonomousAdditiveSDE` as path
continuity together with the autonomous Bochner integral identity at every nonnegative time. -/
lemma solvesPathwiseAutonomousAdditiveSDE_iff {b : E → E} {y₀ : E} {w Y : ℝ≥0 → E} :
    SolvesPathwiseAutonomousAdditiveSDE b y₀ w Y ↔ Continuous Y ∧
      ∀ t : ℝ≥0, Y t = y₀ + (∫ s in (0 : ℝ)..(t : ℝ), b (Y s.toNNReal)) + (w t - w 0) :=
  Iff.rfl

/-- Picard iteration sequence for the pathwise time-dependent additive-noise integral SDE:
$Y_t^{[0]} = y_0$ and
$Y_t^{[n+1]} = y_0 + \int_0^t b(s, Y_s^{[n]})\,\mathrm{d}s + (w_t - w_0)$. -/
noncomputable def picardTimeAdditiveSDE (b : ℝ → E → E) (y₀ : E) (w : ℝ≥0 → E) :
    ℕ → ℝ≥0 → E
  | 0 => fun _ ↦ y₀
  | n + 1 => fun t ↦
      y₀ + (∫ s in (0 : ℝ)..(t : ℝ), b s (picardTimeAdditiveSDE b y₀ w n s.toNNReal)) +
        (w t - w 0)

/-- Definitional recursion equality for `ProbabilityTheory.picardTimeAdditiveSDE`. -/
lemma picardTimeAdditiveSDE_def (b : ℝ → E → E) (y₀ : E) (w : ℝ≥0 → E) :
    picardTimeAdditiveSDE b y₀ w = Nat.rec (fun _ ↦ y₀) (fun _ Yn t ↦
      y₀ + (∫ s in (0 : ℝ)..(t : ℝ), b s (Yn s.toNNReal)) + (w t - w 0)) := by
  ext n t
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have hfun : picardTimeAdditiveSDE b y₀ w n =
        Nat.rec (fun _ ↦ y₀) (fun _ Yn r ↦
          y₀ + (∫ s in (0 : ℝ)..(r : ℝ), b s (Yn s.toNNReal)) + (w r - w 0)) n := funext ih
    simp [picardTimeAdditiveSDE, hfun]

/-- Zeroth Picard iterate of `ProbabilityTheory.picardTimeAdditiveSDE` is constantly $y_0$. -/
@[simp, grind =]
lemma picardTimeAdditiveSDE_zero (b : ℝ → E → E) (y₀ : E) (w : ℝ≥0 → E) (t : ℝ≥0) :
    picardTimeAdditiveSDE b y₀ w 0 t = y₀ := by
  rfl

/-- Successor step of `ProbabilityTheory.picardTimeAdditiveSDE` updating via the time-dependent
drift integral and driving path increment. -/
@[simp, grind =]
lemma picardTimeAdditiveSDE_succ (b : ℝ → E → E) (y₀ : E) (w : ℝ≥0 → E) (n : ℕ) (t : ℝ≥0) :
    picardTimeAdditiveSDE b y₀ w (n + 1) t =
      y₀ + (∫ s in (0 : ℝ)..(t : ℝ), b s (picardTimeAdditiveSDE b y₀ w n s.toNNReal)) +
        (w t - w 0) := by
  rfl

/-- Every Picard iterate of `ProbabilityTheory.picardTimeAdditiveSDE` takes value $y_0$ at
$t = 0$. -/
@[simp, grind =]
lemma picardTimeAdditiveSDE_apply_zero (b : ℝ → E → E) (y₀ : E) (w : ℝ≥0 → E) (n : ℕ) :
    picardTimeAdditiveSDE b y₀ w n 0 = y₀ := by
  cases n <;> simp

/-- Canonical pathwise solution trajectory of the time-dependent additive-noise integral SDE,
defined pointwise as the limit of the Picard iterates
`ProbabilityTheory.picardTimeAdditiveSDE`. -/
noncomputable def pathwiseTimeAdditiveSDESolution (b : ℝ → E → E) (y₀ : E) (w : ℝ≥0 → E)
    (t : ℝ≥0) : E :=
  limUnder atTop (fun n ↦ picardTimeAdditiveSDE b y₀ w n t)

/-- Definitional function equality for `ProbabilityTheory.pathwiseTimeAdditiveSDESolution`. -/
lemma pathwiseTimeAdditiveSDESolution_def (b : ℝ → E → E) (y₀ : E) (w : ℝ≥0 → E) :
    pathwiseTimeAdditiveSDESolution b y₀ w =
      fun t ↦ limUnder atTop (fun n ↦ picardTimeAdditiveSDE b y₀ w n t) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.pathwiseTimeAdditiveSDESolution` as a limit of
Picard iterates. -/
lemma pathwiseTimeAdditiveSDESolution_apply (b : ℝ → E → E) (y₀ : E) (w : ℝ≥0 → E) (t : ℝ≥0) :
    pathwiseTimeAdditiveSDESolution b y₀ w t =
      limUnder atTop (fun n ↦ picardTimeAdditiveSDE b y₀ w n t) := by
  rfl

/-- The canonical pathwise solution `ProbabilityTheory.pathwiseTimeAdditiveSDESolution` starts at
$y_0$ when $t = 0$. -/
@[simp, grind =]
lemma pathwiseTimeAdditiveSDESolution_apply_zero (b : ℝ → E → E) (y₀ : E) (w : ℝ≥0 → E) :
    pathwiseTimeAdditiveSDESolution b y₀ w 0 = y₀ := by
  simpa [pathwiseTimeAdditiveSDESolution_apply] using
    (tendsto_const_nhds (x := y₀) (f := atTop (α := ℕ))).limUnder_eq

end Definition

section Stability

private lemma continuousOn_drift_comp {E : Type u} [NormedAddCommGroup E]
    {b : ℝ → E → E} {T : ℝ≥0} {L : ℝ}
    (hb_cont : ∀ y, Continuous (fun t : ℝ ↦ b t y))
    (hb_lip : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ y₁ y₂, ‖b t y₁ - b t y₂‖ ≤ L * ‖y₁ - y₂‖)
    {Y : ℝ≥0 → E} (hY : Continuous Y) :
    ContinuousOn (fun s : ℝ ↦ b s (Y s.toNNReal)) (Icc (0 : ℝ) (T : ℝ)) := by
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  have hLpos : 0 < max L 0 + 1 := by positivity
  have h1 := Metric.continuous_iff.mp (hb_cont (Y s₀.toNNReal)) s₀ (ε / 2) (half_pos hε)
  rcases h1 with ⟨δ₁, hδ₁, hδ₁_le⟩
  have h2 := Metric.continuous_iff.mp (hY.comp continuous_real_toNNReal) s₀
    (ε / (2 * (max L 0 + 1))) (div_pos hε (by positivity))
  rcases h2 with ⟨δ₂, hδ₂, hδ₂_le⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist ↦ ?_⟩
  rw [dist_eq_norm]
  have htri : ‖b s (Y s.toNNReal) - b s₀ (Y s₀.toNNReal)‖ ≤
      ‖b s (Y s.toNNReal) - b s (Y s₀.toNNReal)‖ +
        ‖b s (Y s₀.toNNReal) - b s₀ (Y s₀.toNNReal)‖ := by
    have hsplit : b s (Y s.toNNReal) - b s₀ (Y s₀.toNNReal) =
        (b s (Y s.toNNReal) - b s (Y s₀.toNNReal)) +
          (b s (Y s₀.toNNReal) - b s₀ (Y s₀.toNNReal)) := by abel
    rw [hsplit]
    exact norm_add_le _ _
  have hterm1 : ‖b s (Y s.toNNReal) - b s (Y s₀.toNNReal)‖ < ε / 2 := by
    have hlip_s := hb_lip s hs (Y s.toNNReal) (Y s₀.toNNReal)
    have hy_lt : ‖Y s.toNNReal - Y s₀.toNNReal‖ < ε / (2 * (max L 0 + 1)) := by
      simpa [dist_eq_norm] using hδ₂_le s (lt_of_lt_of_le hdist (min_le_right _ _))
    have hL_le : L ≤ max L 0 + 1 := by linarith [le_max_left L 0]
    calc ‖b s (Y s.toNNReal) - b s (Y s₀.toNNReal)‖
        ≤ L * ‖Y s.toNNReal - Y s₀.toNNReal‖ := hlip_s
      _ ≤ (max L 0 + 1) * ‖Y s.toNNReal - Y s₀.toNNReal‖ :=
          mul_le_mul_of_nonneg_right hL_le (norm_nonneg _)
      _ < (max L 0 + 1) * (ε / (2 * (max L 0 + 1))) :=
          mul_lt_mul_of_pos_left hy_lt hLpos
      _ = ε / 2 := by field_simp [hLpos.ne']
  have hterm2 : ‖b s (Y s₀.toNNReal) - b s₀ (Y s₀.toNNReal)‖ < ε / 2 := by
    simpa [dist_eq_norm] using hδ₁_le s (lt_of_lt_of_le hdist (min_le_left _ _))
  linarith

private lemma intervalIntegrable_drift_comp {E : Type u} [NormedAddCommGroup E]
    {b : ℝ → E → E} {T : ℝ≥0} {L : ℝ}
    (hb_cont : ∀ y, Continuous (fun t : ℝ ↦ b t y))
    (hb_lip : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ y₁ y₂, ‖b t y₁ - b t y₂‖ ≤ L * ‖y₁ - y₂‖)
    {Y : ℝ≥0 → E} (hY : Continuous Y) {a c : ℝ}
    (ha : a ∈ Icc (0 : ℝ) (T : ℝ)) (hc : c ∈ Icc (0 : ℝ) (T : ℝ)) :
    IntervalIntegrable (fun s : ℝ ↦ b s (Y s.toNNReal)) volume a c :=
  ((continuousOn_drift_comp hb_cont hb_lip hY).mono
    (uIcc_subset_Icc ha hc)).intervalIntegrable

private lemma gronwall_integrating_factor {u : ℝ → ℝ} {L C T : ℝ}
    (hu_cont : Continuous u) (hL : 0 ≤ L)
    (hu_le : ∀ t ∈ Icc (0 : ℝ) T, u t ≤ C + L * ∫ s in (0 : ℝ)..t, u s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    u t ≤ C * Real.exp (L * t) := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · simpa using hu_le t ht
  · let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, u s
    let F : ℝ → ℝ := fun r ↦ Real.exp (-L * r) * I r
    have hI_cont : Continuous I :=
      intervalIntegral.continuous_primitive (fun a c ↦ hu_cont.intervalIntegrable a c) 0
    have hF_deriv : ∀ r : ℝ,
        HasDerivAt F (Real.exp (-L * r) * (u r - L * I r)) r := fun r ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-L * x)) (Real.exp (-L * r) * (-L)) r := by
        simpa using ((hasDerivAt_id r).const_mul (-L)).exp
      have h2 : HasDerivAt I (u r) r := (hu_cont.integral_hasStrictDerivAt 0 r).hasDerivAt
      convert h1.mul h2 using 1
      ring
    have hF'_cont : Continuous (fun r ↦ Real.exp (-L * r) * (u r - L * I r)) := by fun_prop
    have hftc : ∫ r in (0 : ℝ)..t, Real.exp (-L * r) * (u r - L * I r) = F t - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ hF_deriv r) (hF'_cont.intervalIntegrable 0 t)
    have hF0 : F 0 = 0 := by simp [F, I]
    have hmono : ∫ r in (0 : ℝ)..t, Real.exp (-L * r) * (u r - L * I r) ≤
        ∫ r in (0 : ℝ)..t, C * Real.exp (-L * r) := by
      refine intervalIntegral.integral_mono_on ht.1
        (hF'_cont.intervalIntegrable 0 t)
        ((by fun_prop : Continuous fun r ↦ C * Real.exp (-L * r)).intervalIntegrable 0 t)
        fun r hr ↦ ?_
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1, hr.2.trans ht.2⟩
      have hur : u r - L * I r ≤ C := by linarith [hu_le r hrT]
      nlinarith [Real.exp_pos (-L * r)]
    have hexp_int : ∫ r in (0 : ℝ)..t, C * Real.exp (-L * r) =
        C / L * (1 - Real.exp (-L * t)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun x ↦ Real.exp x) (neg_ne_zero.mpr hL_pos.ne'),
        integral_exp]
      simp only [mul_zero, Real.exp_zero, smul_eq_mul]
      field_simp [hL_pos.ne']
      ring
    have hFt_le : Real.exp (-L * t) * I t ≤ C / L * (1 - Real.exp (-L * t)) := by
      linarith [hftc, hF0, hmono, hexp_int]
    have hLIt_le : L * I t ≤ C * (Real.exp (L * t) - 1) := by
      have hmul := mul_le_mul_of_nonneg_left hFt_le (mul_nonneg hL (Real.exp_nonneg (L * t)))
      have hprod : Real.exp (L * t) * Real.exp (-L * t) = 1 := by
        rw [← Real.exp_add]; simp
      have lhs_eq : L * Real.exp (L * t) * (Real.exp (-L * t) * I t) = L * I t := by
        calc L * Real.exp (L * t) * (Real.exp (-L * t) * I t)
            = L * (Real.exp (L * t) * Real.exp (-L * t)) * I t := by ring
          _ = L * I t := by rw [hprod]; ring
      have rhs_eq : L * Real.exp (L * t) * (C / L * (1 - Real.exp (-L * t))) =
          C * (Real.exp (L * t) - 1) := by
        calc L * Real.exp (L * t) * (C / L * (1 - Real.exp (-L * t)))
            = (L * (C / L)) * (Real.exp (L * t) - Real.exp (L * t) * Real.exp (-L * t)) := by ring
          _ = C * (Real.exp (L * t) - 1) := by
              rw [hprod, mul_div_cancel₀ C hL_pos.ne']
      linarith
    have hut := hu_le t ht
    dsimp [I] at hLIt_le
    linarith

/-- Quantitative Grönwall stability for pathwise time-dependent additive-noise integral SDEs in
a real normed space $E$: if $b$ is continuous in time and $L$-Lipschitz in state on $[0, T]$
($L \ge 0$), $Y_1, Y_2$ solve the SDEs driven by $w_1, w_2$ from $y_1, y_2$, and
$\|(w_1(s) - w_1(0)) - (w_2(s) - w_2(0))\| \le C$ for all $s \le T$, then
$\|Y_1(t) - Y_2(t)\| \le (\|y_1 - y_2\| + C) e^{L t}$ for all $t \le T$. -/
theorem norm_sub_le_of_solvesPathwiseTimeAdditiveSDE_of_bound
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ → E → E} {T : ℝ≥0} {L : ℝ}
    (hb_cont : ∀ y, Continuous (fun t : ℝ ↦ b t y))
    (hL : 0 ≤ L)
    (hb_lip : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ y₁ y₂, ‖b t y₁ - b t y₂‖ ≤ L * ‖y₁ - y₂‖)
    {y₁ y₂ : E} {w₁ w₂ Y₁ Y₂ : ℝ≥0 → E}
    (hY₁ : SolvesPathwiseTimeAdditiveSDE b y₁ w₁ Y₁)
    (hY₂ : SolvesPathwiseTimeAdditiveSDE b y₂ w₂ Y₂)
    {C : ℝ} (hC : ∀ s ≤ T, ‖(w₁ s - w₁ 0) - (w₂ s - w₂ 0)‖ ≤ C)
    {t : ℝ≥0} (ht : t ≤ T) :
    ‖Y₁ t - Y₂ t‖ ≤ (‖y₁ - y₂‖ + C) * Real.exp (L * (t : ℝ)) := by
  let u : ℝ → ℝ := fun r ↦ ‖Y₁ r.toNNReal - Y₂ r.toNNReal‖
  have hu_cont : Continuous u :=
    continuous_norm.comp ((hY₁.continuous.comp continuous_real_toNNReal).sub
      (hY₂.continuous.comp continuous_real_toNNReal))
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) := ⟨le_rfl, T.coe_nonneg⟩
  have hu_bound : ∀ r ∈ Icc (0 : ℝ) (T : ℝ),
      u r ≤ (‖y₁ - y₂‖ + C) + L * ∫ s in (0 : ℝ)..r, u s := by
    intro r hr
    let r₀ : ℝ≥0 := r.toNNReal
    have hr₀_coe : (r₀ : ℝ) = r := Real.coe_toNNReal r hr.1
    have hr₀_le : r₀ ≤ T := by exact_mod_cast hr₀_coe.le.trans hr.2
    have hdiff : Y₁ r₀ - Y₂ r₀ = (y₁ - y₂) +
        ((∫ s in (0 : ℝ)..r, b s (Y₁ s.toNNReal)) - ∫ s in (0 : ℝ)..r, b s (Y₂ s.toNNReal)) +
        ((w₁ r₀ - w₁ 0) - (w₂ r₀ - w₂ 0)) := by
      have h1 := hY₁.eq_at r₀
      have h2 := hY₂.eq_at r₀
      rw [hr₀_coe] at h1 h2
      rw [h1, h2]
      abel
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ b s (Y₁ s.toNNReal)) volume 0 r :=
      intervalIntegrable_drift_comp hb_cont hb_lip hY₁.continuous h0T hr
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ b s (Y₂ s.toNNReal)) volume 0 r :=
      intervalIntegrable_drift_comp hb_cont hb_lip hY₂.continuous h0T hr
    rw [← intervalIntegral.integral_sub hint1 hint2] at hdiff
    have hnorm1 : ‖Y₁ r₀ - Y₂ r₀‖ ≤ ‖y₁ - y₂‖ +
        ‖∫ s in (0 : ℝ)..r, (b s (Y₁ s.toNNReal) - b s (Y₂ s.toNNReal))‖ +
        ‖(w₁ r₀ - w₁ 0) - (w₂ r₀ - w₂ 0)‖ := by
      rw [hdiff]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hnorm_diff_cont :
        ContinuousOn (fun s : ℝ ↦ ‖b s (Y₁ s.toNNReal) - b s (Y₂ s.toNNReal)‖)
          (Icc (0 : ℝ) (T : ℝ)) :=
      continuous_norm.comp_continuousOn
        ((continuousOn_drift_comp hb_cont hb_lip hY₁.continuous).sub
          (continuousOn_drift_comp hb_cont hb_lip hY₂.continuous))
    have hnorm_int : ‖∫ s in (0 : ℝ)..r, (b s (Y₁ s.toNNReal) - b s (Y₂ s.toNNReal))‖ ≤
        L * ∫ s in (0 : ℝ)..r, u s := by
      calc ‖∫ s in (0 : ℝ)..r, (b s (Y₁ s.toNNReal) - b s (Y₂ s.toNNReal))‖
          ≤ ∫ s in (0 : ℝ)..r, ‖b s (Y₁ s.toNNReal) - b s (Y₂ s.toNNReal)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hr.1
        _ ≤ ∫ s in (0 : ℝ)..r, L * u s := by
            refine intervalIntegral.integral_mono_on hr.1
              ((hnorm_diff_cont.mono (uIcc_subset_Icc h0T hr)).intervalIntegrable)
              ((hu_cont.const_mul L).intervalIntegrable 0 r)
              fun s hs ↦ hb_lip s ⟨hs.1, hs.2.trans hr.2⟩ _ _
        _ = L * ∫ s in (0 : ℝ)..r, u s := intervalIntegral.integral_const_mul L _
    have hw_le : ‖(w₁ r₀ - w₁ 0) - (w₂ r₀ - w₂ 0)‖ ≤ C := hC r₀ hr₀_le
    dsimp [u, r₀] at hnorm1 ⊢
    linarith
  have ht_mem : (t : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  simpa [u] using gronwall_integrating_factor hu_cont hL hu_bound ht_mem

/-- Pathwise uniqueness for time-dependent additive-noise integral SDEs in a real normed space
$E$: if $b$ is continuous in time and locally-in-time Lipschitz in state, then any two solutions
with the same initial state $y_0$ and driving path $w$ coincide everywhere on
$\mathbb{R}_{\ge 0}$. -/
theorem SolvesPathwiseTimeAdditiveSDE.unique
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ → E → E}
    (hb_cont : ∀ y, Continuous (fun t : ℝ ↦ b t y))
    (hb_lip : ∀ T : ℝ≥0, ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ y₁ y₂, ‖b t y₁ - b t y₂‖ ≤ L * ‖y₁ - y₂‖)
    {y₀ : E} {w Y₁ Y₂ : ℝ≥0 → E}
    (hY₁ : SolvesPathwiseTimeAdditiveSDE b y₀ w Y₁)
    (hY₂ : SolvesPathwiseTimeAdditiveSDE b y₀ w Y₂) : Y₁ = Y₂ := by
  ext t
  rcases hb_lip t with ⟨L, hL, hlip⟩
  have hle := norm_sub_le_of_solvesPathwiseTimeAdditiveSDE_of_bound
    hb_cont hL hlip hY₁ hY₂ (C := 0) (fun _ _ ↦ by simp) le_rfl
  rw [sub_self, norm_zero, add_zero, zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end Stability

section WellPosedness

private lemma continuous_primitive_drift {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ → E → E}
    (hb_cont : ∀ y, Continuous (fun t : ℝ ↦ b t y))
    (hb_lip : ∀ T : ℝ≥0, ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ y₁ y₂, ‖b t y₁ - b t y₂‖ ≤ L * ‖y₁ - y₂‖)
    {Y : ℝ≥0 → E} (hY : Continuous Y) :
    Continuous (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), b s (Y s.toNNReal)) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let T : ℝ≥0 := t₀ + 1
  rcases hb_lip T with ⟨L, _, hlip⟩
  have hg_cont : ContinuousOn (fun s : ℝ ↦ b s (Y s.toNNReal)) (Icc (0 : ℝ) (T : ℝ)) :=
    continuousOn_drift_comp hb_cont hlip hY
  have hIcc_ne : (Icc (0 : ℝ) (T : ℝ)).Nonempty := nonempty_Icc.mpr T.coe_nonneg
  rcases isCompact_Icc.exists_isMaxOn hIcc_ne (continuous_norm.comp_continuousOn hg_cont) with
    ⟨s₀, _, hmax⟩
  let M : ℝ := ‖b s₀ (Y s₀.toNNReal)‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) := ⟨le_rfl, T.coe_nonneg⟩
  have hcontOn : ContinuousOn
      (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), b s (Y s.toNNReal)) (Icc (0 : ℝ≥0) T) := by
    rw [Metric.continuousOn_iff]
    intro r₁ hr₁ ε hε
    refine ⟨ε / (M + 1), div_pos hε (by positivity), fun r₂ hr₂ hdist ↦ ?_⟩
    have hr₁' : (r₁ : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) := ⟨r₁.coe_nonneg, NNReal.coe_le_coe.mpr hr₁.2⟩
    have hr₂' : (r₂ : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) := ⟨r₂.coe_nonneg, NNReal.coe_le_coe.mpr hr₂.2⟩
    have hdiff : (∫ s in (0 : ℝ)..(r₂ : ℝ), b s (Y s.toNNReal)) -
        (∫ s in (0 : ℝ)..(r₁ : ℝ), b s (Y s.toNNReal)) =
        ∫ s in (r₁ : ℝ)..(r₂ : ℝ), b s (Y s.toNNReal) := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_drift_comp hb_cont hlip hY h0T hr₁')
        (intervalIntegrable_drift_comp hb_cont hlip hY hr₁' hr₂')
      exact (eq_sub_of_add_eq' hadj).symm
    rw [dist_eq_norm, hdiff]
    have hbound : ‖∫ s in (r₁ : ℝ)..(r₂ : ℝ), b s (Y s.toNNReal)‖ ≤
        M * |(r₂ : ℝ) - (r₁ : ℝ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      have hsT : s ∈ Icc (0 : ℝ) (T : ℝ) :=
        uIcc_subset_Icc hr₁' hr₂' (uIoc_subset_uIcc hs)
      exact hmax hsT
    have hdist_r : |(r₂ : ℝ) - (r₁ : ℝ)| < ε / (M + 1) := by
      simpa [NNReal.dist_eq, Real.dist_eq] using hdist
    calc ‖∫ s in (r₁ : ℝ)..(r₂ : ℝ), b s (Y s.toNNReal)‖
        ≤ M * |(r₂ : ℝ) - (r₁ : ℝ)| := hbound
      _ ≤ (M + 1) * |(r₂ : ℝ) - (r₁ : ℝ)| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hdist_r (by positivity)
      _ = ε := by field_simp [(by positivity : (0 : ℝ) < M + 1).ne']
  have hnhds : Icc (0 : ℝ≥0) T ∈ 𝓝 t₀ :=
    mem_of_superset (Iio_mem_nhds (lt_add_one t₀)) fun s hs ↦ ⟨by positivity, le_of_lt hs⟩
  exact hcontOn.continuousAt hnhds

private lemma continuous_picardTimeAdditiveSDE {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ → E → E}
    (hb_cont : ∀ y, Continuous (fun t : ℝ ↦ b t y))
    (hb_lip : ∀ T : ℝ≥0, ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ y₁ y₂, ‖b t y₁ - b t y₂‖ ≤ L * ‖y₁ - y₂‖)
    (y₀ : E) {w : ℝ≥0 → E} (hw : Continuous w) :
    ∀ n : ℕ, Continuous (picardTimeAdditiveSDE b y₀ w n)
  | 0 => continuous_const
  | n + 1 => by
    have ih := continuous_picardTimeAdditiveSDE hb_cont hb_lip y₀ hw n
    have hcomp := continuous_primitive_drift hb_cont hb_lip ih
    exact (continuous_const.add hcomp).add (hw.sub continuous_const)

private lemma bielecki_picard_step_bound {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ → E → E}
    (hb_cont : ∀ y, Continuous (fun t : ℝ ↦ b t y))
    (hb_lip : ∀ T : ℝ≥0, ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ y₁ y₂, ‖b t y₁ - b t y₂‖ ≤ L * ‖y₁ - y₂‖)
    (y₀ : E) {w : ℝ≥0 → E} (hw : Continuous w) (T : ℝ≥0) :
    ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧ ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      Real.exp (-(L + 1) * (t : ℝ)) *
          ‖picardTimeAdditiveSDE b y₀ w (n + 1) t - picardTimeAdditiveSDE b y₀ w n t‖ ≤
        M * (L / (L + 1)) ^ n := by
  rcases hb_lip T with ⟨L, hL, hlip⟩
  let g₀ : ℝ≥0 → ℝ := fun t ↦
    Real.exp (-(L + 1) * (t : ℝ)) *
      ‖picardTimeAdditiveSDE b y₀ w 1 t - picardTimeAdditiveSDE b y₀ w 0 t‖
  have hg₀_cont : Continuous g₀ := by
    have h1 := continuous_picardTimeAdditiveSDE hb_cont hb_lip y₀ hw 1
    have h0 := continuous_picardTimeAdditiveSDE hb_cont hb_lip y₀ hw 0
    exact (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      (continuous_norm.comp (h1.sub h0))
  have hIcc_ne : (Icc (0 : ℝ≥0) T).Nonempty := nonempty_Icc.mpr (by positivity)
  rcases isCompact_Icc.exists_isMaxOn hIcc_ne hg₀_cont.continuousOn with ⟨s₀, -, hmax⟩
  let M : ℝ := g₀ s₀
  have hM_nonneg : 0 ≤ M := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) := ⟨le_rfl, T.coe_nonneg⟩
  refine ⟨L, M, hL, hM_nonneg, fun n ↦ ?_⟩
  induction n with
  | zero =>
    intro t ht
    simpa [M, g₀] using hmax ht
  | succ n ih =>
    intro t ht
    have hlam_pos : 0 < L + 1 := by linarith
    have htT : (t : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht.2⟩
    have hc1 := continuous_picardTimeAdditiveSDE hb_cont hb_lip y₀ hw (n + 1)
    have hc0 := continuous_picardTimeAdditiveSDE hb_cont hb_lip y₀ hw n
    have h_sub : picardTimeAdditiveSDE b y₀ w (n + 2) t - picardTimeAdditiveSDE b y₀ w (n + 1) t =
        ∫ s in (0 : ℝ)..(t : ℝ),
          (b s (picardTimeAdditiveSDE b y₀ w (n + 1) s.toNNReal) -
            b s (picardTimeAdditiveSDE b y₀ w n s.toNNReal)) := by
      have hi1 := intervalIntegrable_drift_comp hb_cont hlip hc1 h0T htT
      have hi0 := intervalIntegrable_drift_comp hb_cont hlip hc0 h0T htT
      have halg : picardTimeAdditiveSDE b y₀ w (n + 2) t -
          picardTimeAdditiveSDE b y₀ w (n + 1) t =
          (∫ s in (0 : ℝ)..(t : ℝ), b s (picardTimeAdditiveSDE b y₀ w (n + 1) s.toNNReal)) -
            ∫ s in (0 : ℝ)..(t : ℝ), b s (picardTimeAdditiveSDE b y₀ w n s.toNNReal) := by
        rw [picardTimeAdditiveSDE_succ, picardTimeAdditiveSDE_succ]
        abel
      rw [halg, ← intervalIntegral.integral_sub hi1 hi0]
    have hnorm_diff_cont :
        ContinuousOn (fun s : ℝ ↦
          ‖b s (picardTimeAdditiveSDE b y₀ w (n + 1) s.toNNReal) -
            b s (picardTimeAdditiveSDE b y₀ w n s.toNNReal)‖)
          (Icc (0 : ℝ) (T : ℝ)) :=
      continuous_norm.comp_continuousOn
        ((continuousOn_drift_comp hb_cont hlip hc1).sub
          (continuousOn_drift_comp hb_cont hlip hc0))
    have hnorm_int : ‖picardTimeAdditiveSDE b y₀ w (n + 2) t -
        picardTimeAdditiveSDE b y₀ w (n + 1) t‖ ≤
        L * (M * (L / (L + 1)) ^ n) * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp ((L + 1) * s) := by
      rw [h_sub]
      calc ‖∫ s in (0 : ℝ)..(t : ℝ),
            (b s (picardTimeAdditiveSDE b y₀ w (n + 1) s.toNNReal) -
              b s (picardTimeAdditiveSDE b y₀ w n s.toNNReal))‖
          ≤ ∫ s in (0 : ℝ)..(t : ℝ),
              ‖b s (picardTimeAdditiveSDE b y₀ w (n + 1) s.toNNReal) -
                b s (picardTimeAdditiveSDE b y₀ w n s.toNNReal)‖ :=
            intervalIntegral.norm_integral_le_integral_norm t.coe_nonneg
        _ ≤ ∫ s in (0 : ℝ)..(t : ℝ),
              L * (M * (L / (L + 1)) ^ n) * Real.exp ((L + 1) * s) := by
            refine intervalIntegral.integral_mono_on t.coe_nonneg
              ((hnorm_diff_cont.mono (uIcc_subset_Icc h0T htT)).intervalIntegrable)
              ((by fun_prop : Continuous fun s : ℝ ↦
                L * (M * (L / (L + 1)) ^ n) * Real.exp ((L + 1) * s)).intervalIntegrable 0 (t : ℝ))
              fun s hs ↦ ?_
            have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
            have hs_le_T : (s.toNNReal : ℝ) ≤ (T : ℝ) :=
              hs_coe.le.trans (hs.2.trans (NNReal.coe_le_coe.mpr ht.2))
            have hs_mem : s.toNNReal ∈ Icc (0 : ℝ≥0) T :=
              ⟨by positivity, NNReal.coe_le_coe.mp hs_le_T⟩
            have hstep := ih s.toNNReal hs_mem
            rw [hs_coe] at hstep
            have hmul_exp := mul_le_mul_of_nonneg_right hstep (Real.exp_nonneg ((L + 1) * s))
            have hexp_cancel : Real.exp (-(L + 1) * s) * Real.exp ((L + 1) * s) = 1 := by
              rw [← Real.exp_add]
              have hzero : -(L + 1) * s + (L + 1) * s = 0 := by ring
              rw [hzero, Real.exp_zero]
            have hlhs_cancel :
                Real.exp (-(L + 1) * s) *
                  ‖picardTimeAdditiveSDE b y₀ w (n + 1) s.toNNReal -
                    picardTimeAdditiveSDE b y₀ w n s.toNNReal‖ *
                  Real.exp ((L + 1) * s) =
                ‖picardTimeAdditiveSDE b y₀ w (n + 1) s.toNNReal -
                  picardTimeAdditiveSDE b y₀ w n s.toNNReal‖ := by
              calc Real.exp (-(L + 1) * s) *
                    ‖picardTimeAdditiveSDE b y₀ w (n + 1) s.toNNReal -
                      picardTimeAdditiveSDE b y₀ w n s.toNNReal‖ *
                    Real.exp ((L + 1) * s)
                  = (Real.exp (-(L + 1) * s) * Real.exp ((L + 1) * s)) *
                      ‖picardTimeAdditiveSDE b y₀ w (n + 1) s.toNNReal -
                        picardTimeAdditiveSDE b y₀ w n s.toNNReal‖ := by ring
                _ = ‖picardTimeAdditiveSDE b y₀ w (n + 1) s.toNNReal -
                      picardTimeAdditiveSDE b y₀ w n s.toNNReal‖ := by rw [hexp_cancel, one_mul]
            have hdiff_le :
                ‖picardTimeAdditiveSDE b y₀ w (n + 1) s.toNNReal -
                    picardTimeAdditiveSDE b y₀ w n s.toNNReal‖ ≤
                  (M * (L / (L + 1)) ^ n) * Real.exp ((L + 1) * s) := by
              linarith [hmul_exp, hlhs_cancel]
            exact (hlip s ⟨hs.1, hs.2.trans htT.2⟩ _ _).trans (by
              simpa [mul_assoc] using mul_le_mul_of_nonneg_left hdiff_le hL)
        _ = L * (M * (L / (L + 1)) ^ n) * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp ((L + 1) * s) :=
            intervalIntegral.integral_const_mul _ _
    have hexp_int : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp ((L + 1) * s) =
        (Real.exp ((L + 1) * (t : ℝ)) - 1) / (L + 1) := by
      rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.exp x) hlam_pos.ne',
        integral_exp]
      simp only [mul_zero, Real.exp_zero, smul_eq_mul]
      field_simp [hlam_pos.ne']
    have hmul_w := mul_le_mul_of_nonneg_left hnorm_int (Real.exp_nonneg (-(L + 1) * (t : ℝ)))
    rw [hexp_int] at hmul_w
    have hexp_prod : Real.exp (-(L + 1) * (t : ℝ)) * Real.exp ((L + 1) * (t : ℝ)) = 1 := by
      rw [← Real.exp_add]
      have hzero : -(L + 1) * (t : ℝ) + (L + 1) * (t : ℝ) = 0 := by ring
      rw [hzero, Real.exp_zero]
    have h_one_sub : Real.exp (-(L + 1) * (t : ℝ)) * (Real.exp ((L + 1) * (t : ℝ)) - 1) ≤ 1 := by
      have hexp_nn : 0 ≤ Real.exp (-(L + 1) * (t : ℝ)) := Real.exp_nonneg _
      nlinarith [hexp_prod, hexp_nn]
    have hcoeff_nn : 0 ≤ L / (L + 1) * (M * (L / (L + 1)) ^ n) := by positivity
    calc Real.exp (-(L + 1) * (t : ℝ)) *
          ‖picardTimeAdditiveSDE b y₀ w (n + 2) t - picardTimeAdditiveSDE b y₀ w (n + 1) t‖
        ≤ Real.exp (-(L + 1) * (t : ℝ)) *
            (L * (M * (L / (L + 1)) ^ n) * ((Real.exp ((L + 1) * (t : ℝ)) - 1) / (L + 1))) :=
          hmul_w
      _ = (L / (L + 1) * (M * (L / (L + 1)) ^ n)) *
            (Real.exp (-(L + 1) * (t : ℝ)) * (Real.exp ((L + 1) * (t : ℝ)) - 1)) := by
          field_simp [hlam_pos.ne']
      _ ≤ (L / (L + 1) * (M * (L / (L + 1)) ^ n)) * 1 :=
          mul_le_mul_of_nonneg_left h_one_sub hcoeff_nn
      _ = M * (L / (L + 1)) ^ (n + 1) := by rw [pow_succ]; ring

private lemma tendstoUniformlyOn_picardTimeAdditiveSDE
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b : ℝ → E → E}
    (hb_cont : ∀ y, Continuous (fun t : ℝ ↦ b t y))
    (hb_lip : ∀ T : ℝ≥0, ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ y₁ y₂, ‖b t y₁ - b t y₂‖ ≤ L * ‖y₁ - y₂‖)
    (y₀ : E) {w : ℝ≥0 → E} (hw : Continuous w) (T : ℝ≥0) :
    TendstoUniformlyOn (picardTimeAdditiveSDE b y₀ w)
      (pathwiseTimeAdditiveSDESolution b y₀ w) atTop (Icc (0 : ℝ≥0) T) := by
  rcases bielecki_picard_step_bound hb_cont hb_lip y₀ hw T with ⟨L, M, hL, hM, hstep⟩
  let r : ℝ := L / (L + 1)
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := (div_lt_one (by linarith : 0 < L + 1)).mpr (by linarith)
  let C : ℝ := Real.exp ((L + 1) * (T : ℝ)) * M
  have hdist_step : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      dist (picardTimeAdditiveSDE b y₀ w n t) (picardTimeAdditiveSDE b y₀ w (n + 1) t) ≤
        C * r ^ n := by
    intro n t ht
    have h1 := mul_le_mul_of_nonneg_left (hstep n t ht) (Real.exp_nonneg ((L + 1) * (T : ℝ)))
    have hexp_ge : 1 ≤ Real.exp ((L + 1) * (T : ℝ)) * Real.exp (-(L + 1) * (t : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have htT : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht.2
      nlinarith
    rw [dist_eq_norm, norm_sub_rev]
    have hnorm_nn : 0 ≤ ‖picardTimeAdditiveSDE b y₀ w (n + 1) t -
        picardTimeAdditiveSDE b y₀ w n t‖ := norm_nonneg _
    calc ‖picardTimeAdditiveSDE b y₀ w (n + 1) t - picardTimeAdditiveSDE b y₀ w n t‖
        ≤ (Real.exp ((L + 1) * (T : ℝ)) * Real.exp (-(L + 1) * (t : ℝ))) *
            ‖picardTimeAdditiveSDE b y₀ w (n + 1) t - picardTimeAdditiveSDE b y₀ w n t‖ :=
          le_mul_of_one_le_left hnorm_nn hexp_ge
      _ = Real.exp ((L + 1) * (T : ℝ)) *
            (Real.exp (-(L + 1) * (t : ℝ)) *
              ‖picardTimeAdditiveSDE b y₀ w (n + 1) t - picardTimeAdditiveSDE b y₀ w n t‖) := by
          ring
      _ ≤ Real.exp ((L + 1) * (T : ℝ)) * (M * r ^ n) := h1
      _ = C * r ^ n := by ring
  have hpt : ∀ t ∈ Icc (0 : ℝ≥0) T,
      Tendsto (fun n ↦ picardTimeAdditiveSDE b y₀ w n t) atTop
        (𝓝 (pathwiseTimeAdditiveSDESolution b y₀ w t)) := by
    intro t ht
    have hcauchy : CauchySeq (fun n ↦ picardTimeAdditiveSDE b y₀ w n t) :=
      cauchySeq_of_le_geometric r C hr_lt (fun n ↦ hdist_step n t ht)
    exact hcauchy.tendsto_limUnder
  have htail : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ≥0) T,
      dist (picardTimeAdditiveSDE b y₀ w n t) (pathwiseTimeAdditiveSDESolution b y₀ w t) ≤
        C * r ^ n / (1 - r) := fun n t ht ↦
    dist_le_of_le_geometric_of_tendsto r C hr_lt (fun k ↦ hdist_step k t ht) (hpt t ht) n
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim0 : Tendsto (fun n : ℕ ↦ C * r ^ n / (1 - r)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).const_mul C).div_const (1 - r)
  filter_upwards [hlim0.eventually (gt_mem_nhds hε)] with n hn t ht
  rw [dist_comm]
  exact (htail n t ht).trans_lt hn

/-- Global pathwise existence in Banach spaces: for a time-continuous, locally-in-time Lipschitz
drift $b : \mathbb{R} \to E \to E$, initial state $y_0 \in E$, and continuous driving path
$w : \mathbb{R}_{\ge 0} \to E$, `ProbabilityTheory.pathwiseTimeAdditiveSDESolution` solves the
pathwise time-dependent additive-noise integral SDE on $\mathbb{R}_{\ge 0}$. -/
theorem solvesPathwiseTimeAdditiveSDE_pathwiseTimeAdditiveSDESolution
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b : ℝ → E → E}
    (hb_cont : ∀ y, Continuous (fun t : ℝ ↦ b t y))
    (hb_lip : ∀ T : ℝ≥0, ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ y₁ y₂, ‖b t y₁ - b t y₂‖ ≤ L * ‖y₁ - y₂‖)
    (y₀ : E) {w : ℝ≥0 → E} (hw : Continuous w) :
    SolvesPathwiseTimeAdditiveSDE b y₀ w (pathwiseTimeAdditiveSDESolution b y₀ w) := by
  have hY_contOn : ∀ T : ℝ≥0,
      ContinuousOn (pathwiseTimeAdditiveSDESolution b y₀ w) (Icc (0 : ℝ≥0) T) := fun T ↦
    (tendstoUniformlyOn_picardTimeAdditiveSDE hb_cont hb_lip y₀ hw T).continuousOn
      (Frequently.of_forall fun n ↦
        (continuous_picardTimeAdditiveSDE hb_cont hb_lip y₀ hw n).continuousOn)
  have hY_cont : Continuous (pathwiseTimeAdditiveSDESolution b y₀ w) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hnhds : Icc (0 : ℝ≥0) (t + 1) ∈ 𝓝 t :=
      mem_of_superset (Iio_mem_nhds (lt_add_one t)) fun s hs ↦ ⟨by positivity, le_of_lt hs⟩
    exact (hY_contOn (t + 1)).continuousAt hnhds
  refine ⟨hY_cont, fun t ↦ ?_⟩
  rcases hb_lip t with ⟨L, hL, hlip⟩
  have h0t : (0 : ℝ) ∈ Icc (0 : ℝ) (t : ℝ) := ⟨le_rfl, t.coe_nonneg⟩
  have htt : (t : ℝ) ∈ Icc (0 : ℝ) (t : ℝ) := ⟨t.coe_nonneg, le_rfl⟩
  have hunif := tendstoUniformlyOn_picardTimeAdditiveSDE hb_cont hb_lip y₀ hw t
  have hpt_t : Tendsto (fun n ↦ picardTimeAdditiveSDE b y₀ w n t) atTop
      (𝓝 (pathwiseTimeAdditiveSDESolution b y₀ w t)) :=
    hunif.tendsto_at ⟨by positivity, le_rfl⟩
  have hint_conv : Tendsto
      (fun n ↦ ∫ s in (0 : ℝ)..(t : ℝ), b s (picardTimeAdditiveSDE b y₀ w n s.toNNReal)) atTop
      (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), b s (pathwiseTimeAdditiveSDESolution b y₀ w s.toNNReal))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpos : 0 < (L + 1) * ((t : ℝ) + 1) := by positivity
    have hε' : 0 < ε / ((L + 1) * ((t : ℝ) + 1)) := div_pos hε hpos
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    filter_upwards [hunif (ε / ((L + 1) * ((t : ℝ) + 1))) hε'] with n hn
    have hcn := continuous_picardTimeAdditiveSDE hb_cont hb_lip y₀ hw n
    have hi_n := intervalIntegrable_drift_comp hb_cont hlip hcn h0t htt
    have hi_Y := intervalIntegrable_drift_comp hb_cont hlip hY_cont h0t htt
    rw [dist_eq_norm, ← intervalIntegral.integral_sub hi_n hi_Y]
    have hnorm_le :
        ‖∫ s in (0 : ℝ)..(t : ℝ),
          (b s (picardTimeAdditiveSDE b y₀ w n s.toNNReal) -
            b s (pathwiseTimeAdditiveSDESolution b y₀ w s.toNNReal))‖ ≤
          L * (ε / ((L + 1) * ((t : ℝ) + 1))) * |(t : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [uIoc_of_le t.coe_nonneg] at hs
      have hs_mem : s.toNNReal ∈ Icc (0 : ℝ≥0) t :=
        ⟨by positivity, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
      have hdist_s : ‖picardTimeAdditiveSDE b y₀ w n s.toNNReal -
          pathwiseTimeAdditiveSDESolution b y₀ w s.toNNReal‖ ≤
            ε / ((L + 1) * ((t : ℝ) + 1)) := by
        rw [norm_sub_rev, ← dist_eq_norm]
        exact (hn s.toNNReal hs_mem).le
      exact (hlip s ⟨hs.1.le, hs.2⟩ _ _).trans (mul_le_mul_of_nonneg_left hdist_s hL)
    rw [sub_zero, abs_of_nonneg t.coe_nonneg] at hnorm_le
    have hstrict : L * (ε / ((L + 1) * ((t : ℝ) + 1))) * (t : ℝ) < ε := by
      have hnum : L * (t : ℝ) < (L + 1) * ((t : ℝ) + 1) := by nlinarith [t.coe_nonneg, hL]
      calc L * (ε / ((L + 1) * ((t : ℝ) + 1))) * (t : ℝ)
          = ε * ((L * (t : ℝ)) / ((L + 1) * ((t : ℝ) + 1))) := by ring
        _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hpos).mpr hnum) hε
        _ = ε := mul_one ε
    exact hnorm_le.trans_lt hstrict
  have hrhs_conv : Tendsto
      (fun n ↦ y₀ + (∫ s in (0 : ℝ)..(t : ℝ), b s (picardTimeAdditiveSDE b y₀ w n s.toNNReal)) +
        (w t - w 0))
      atTop
      (𝓝 (y₀ + (∫ s in (0 : ℝ)..(t : ℝ),
        b s (pathwiseTimeAdditiveSDESolution b y₀ w s.toNNReal)) + (w t - w 0))) :=
    (tendsto_const_nhds.add hint_conv).add tendsto_const_nhds
  have hlhs_conv : Tendsto (fun n ↦ picardTimeAdditiveSDE b y₀ w (n + 1) t) atTop
      (𝓝 (pathwiseTimeAdditiveSDESolution b y₀ w t)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hpt_t
  exact tendsto_nhds_unique hlhs_conv hrhs_conv

/-- Any solution of the pathwise time-dependent additive-noise integral SDE under a
time-continuous, locally-in-time Lipschitz drift and continuous driver $w$ equals
`ProbabilityTheory.pathwiseTimeAdditiveSDESolution`. -/
theorem eq_pathwiseTimeAdditiveSDESolution_of_solvesPathwiseTimeAdditiveSDE
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b : ℝ → E → E}
    (hb_cont : ∀ y, Continuous (fun t : ℝ ↦ b t y))
    (hb_lip : ∀ T : ℝ≥0, ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ y₁ y₂, ‖b t y₁ - b t y₂‖ ≤ L * ‖y₁ - y₂‖)
    {y₀ : E} {w Y : ℝ≥0 → E} (hw : Continuous w)
    (hY : SolvesPathwiseTimeAdditiveSDE b y₀ w Y) :
    Y = pathwiseTimeAdditiveSDESolution b y₀ w :=
  hY.unique hb_cont hb_lip
    (solvesPathwiseTimeAdditiveSDE_pathwiseTimeAdditiveSDESolution hb_cont hb_lip y₀ hw)

/-- Global pathwise existence and uniqueness for time-dependent additive-noise integral SDEs in a
real Banach space $E$ under a time-continuous, locally-in-time Lipschitz drift and a continuous
driving path $w$. -/
theorem existsUnique_solvesPathwiseTimeAdditiveSDE
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b : ℝ → E → E}
    (hb_cont : ∀ y, Continuous (fun t : ℝ ↦ b t y))
    (hb_lip : ∀ T : ℝ≥0, ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ y₁ y₂, ‖b t y₁ - b t y₂‖ ≤ L * ‖y₁ - y₂‖)
    (y₀ : E) {w : ℝ≥0 → E} (hw : Continuous w) :
    ∃! Y : ℝ≥0 → E, SolvesPathwiseTimeAdditiveSDE b y₀ w Y :=
  ⟨pathwiseTimeAdditiveSDESolution b y₀ w,
    solvesPathwiseTimeAdditiveSDE_pathwiseTimeAdditiveSDESolution hb_cont hb_lip y₀ hw,
    fun _ hY ↦
      eq_pathwiseTimeAdditiveSDESolution_of_solvesPathwiseTimeAdditiveSDE hb_cont hb_lip hw hY⟩

/-- Autonomous specialization of global existence: for a globally Lipschitz drift $b : E \to E$
in a real Banach space $E$, initial state $y_0$, and continuous driving path $w$,
`ProbabilityTheory.pathwiseTimeAdditiveSDESolution` solves the autonomous additive-noise SDE. -/
theorem solvesPathwiseAutonomousAdditiveSDE_pathwiseTimeAdditiveSDESolution
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b : E → E} {K : ℝ≥0} (hb : LipschitzWith K b)
    (y₀ : E) {w : ℝ≥0 → E} (hw : Continuous w) :
    SolvesPathwiseAutonomousAdditiveSDE b y₀ w
      (pathwiseTimeAdditiveSDESolution (fun _ ↦ b) y₀ w) := by
  rw [solvesPathwiseAutonomousAdditiveSDE_def]
  exact solvesPathwiseTimeAdditiveSDE_pathwiseTimeAdditiveSDESolution (b := fun _ ↦ b)
    (fun _ ↦ continuous_const)
    (fun _ ↦ ⟨K, K.coe_nonneg, fun _ _ y₁ y₂ ↦ by simpa [dist_eq_norm] using hb.dist_le_mul y₁ y₂⟩)
    y₀ hw

/-- Autonomous specialization of global existence and uniqueness: a globally Lipschitz drift
$b : E \to E$ and continuous driving path $w$ determine a unique global pathwise solution of the
autonomous additive-noise SDE in a real Banach space $E$. -/
theorem existsUnique_solvesPathwiseAutonomousAdditiveSDE
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b : E → E} {K : ℝ≥0} (hb : LipschitzWith K b)
    (y₀ : E) {w : ℝ≥0 → E} (hw : Continuous w) :
    ∃! Y : ℝ≥0 → E, SolvesPathwiseAutonomousAdditiveSDE b y₀ w Y := by
  simp_rw [solvesPathwiseAutonomousAdditiveSDE_def]
  exact existsUnique_solvesPathwiseTimeAdditiveSDE (b := fun _ ↦ b)
    (fun _ ↦ continuous_const)
    (fun _ ↦ ⟨K, K.coe_nonneg, fun _ _ y₁ y₂ ↦ by simpa [dist_eq_norm] using hb.dist_le_mul y₁ y₂⟩)
    y₀ hw

end WellPosedness

section Adaptedness

private lemma continuous_drift_at_nnreal {E : Type u} [NormedAddCommGroup E]
    {b : ℝ → E → E}
    (hb_cont : ∀ y, Continuous (fun t : ℝ ↦ b t y))
    (hb_lip : ∀ T : ℝ≥0, ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ y₁ y₂, ‖b t y₁ - b t y₂‖ ≤ L * ‖y₁ - y₂‖)
    {Y : ℝ≥0 → E} (hY : Continuous Y) :
    Continuous (fun s : ℝ≥0 ↦ b (s : ℝ) (Y s)) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  rcases hb_lip (s₀ + 1) with ⟨L, _, hlip⟩
  have hc : ContinuousOn (fun s : ℝ≥0 ↦ b (s : ℝ) (Y s)) (Icc (0 : ℝ≥0) (s₀ + 1)) := by
    have hmaps : MapsTo ((↑) : ℝ≥0 → ℝ) (Icc (0 : ℝ≥0) (s₀ + 1))
        (Icc (0 : ℝ) ((s₀ + 1 : ℝ≥0) : ℝ)) :=
      fun s hs ↦ ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩
    have hcomp := (continuousOn_drift_comp hb_cont hlip hY).comp
      NNReal.continuous_coe.continuousOn hmaps
    simpa [Function.comp_def] using hcomp
  have hnhds : Icc (0 : ℝ≥0) (s₀ + 1) ∈ 𝓝 s₀ :=
    mem_of_superset (Iio_mem_nhds (lt_add_one s₀)) fun s hs ↦ ⟨by positivity, le_of_lt hs⟩
  exact hc.continuousAt hnhds

private lemma continuous_drift_state {E : Type u} [NormedAddCommGroup E]
    {b : ℝ → E → E}
    (hb_lip : ∀ T : ℝ≥0, ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ y₁ y₂, ‖b t y₁ - b t y₂‖ ≤ L * ‖y₁ - y₂‖)
    (s : ℝ≥0) : Continuous (b (s : ℝ)) := by
  rcases hb_lip s with ⟨L, hL, hlip⟩
  have hlip' : LipschitzWith (Real.toNNReal L) (b (s : ℝ)) := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm]
    exact hlip (s : ℝ) ⟨s.coe_nonneg, le_rfl⟩ y₁ y₂
  exact hlip'.continuous

private lemma stronglyAdapted_picardTimeAdditiveSDE
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℝ≥0 mΩ} {b : ℝ → E → E}
    (hb_cont : ∀ y, Continuous (fun t : ℝ ↦ b t y))
    (hb_lip : ∀ T : ℝ≥0, ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ y₁ y₂, ‖b t y₁ - b t y₂‖ ≤ L * ‖y₁ - y₂‖)
    {Y₀ : Ω → E} (hY₀ : StronglyMeasurable[ℱ 0] Y₀)
    {W : ℝ≥0 → Ω → E} (hW_adap : StronglyAdapted ℱ W)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) :
    ∀ n : ℕ, StronglyAdapted ℱ
      (fun t ω ↦ picardTimeAdditiveSDE b (Y₀ ω) (fun s ↦ W s ω) n t)
  | 0 => fun t ↦ hY₀.mono (ℱ.mono (by positivity))
  | n + 1 => by
    have ih := stronglyAdapted_picardTimeAdditiveSDE hb_cont hb_lip hY₀ hW_adap hW_cont n
    have hprog_n : IsStronglyProgressive ℱ
        (fun s ω ↦ b (s : ℝ) (picardTimeAdditiveSDE b (Y₀ ω) (fun r ↦ W r ω) n s)) := by
      have hadap_b : StronglyAdapted ℱ
          (fun s ω ↦ b (s : ℝ) (picardTimeAdditiveSDE b (Y₀ ω) (fun r ↦ W r ω) n s)) :=
        fun s ↦ (continuous_drift_state hb_lip s).comp_stronglyMeasurable (ih s)
      exact hadap_b.isStronglyProgressive_of_isRightContinuous fun ω ↦
        (continuous_drift_at_nnreal hb_cont hb_lip
          (continuous_picardTimeAdditiveSDE hb_cont hb_lip (Y₀ ω) (hW_cont ω) n)).isRightContinuous
    intro t
    have hint_nn : StronglyMeasurable[ℱ t]
        (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ),
          b (s.toNNReal : ℝ)
            (picardTimeAdditiveSDE b (Y₀ ω) (fun r ↦ W r ω) n s.toNNReal)) :=
      hprog_n.stronglyAdapted_timeIntegral t
    have hint_eq : (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ),
          b (s.toNNReal : ℝ)
            (picardTimeAdditiveSDE b (Y₀ ω) (fun r ↦ W r ω) n s.toNNReal)) =
        (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ),
          b s (picardTimeAdditiveSDE b (Y₀ ω) (fun r ↦ W r ω) n s.toNNReal)) := by
      funext ω
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le t.coe_nonneg] at hs
      rw [Real.coe_toNNReal s hs.1]
    have hint : StronglyMeasurable[ℱ t]
        (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ),
          b s (picardTimeAdditiveSDE b (Y₀ ω) (fun r ↦ W r ω) n s.toNNReal)) :=
      hint_eq ▸ hint_nn
    have hY₀_t : StronglyMeasurable[ℱ t] Y₀ := hY₀.mono (ℱ.mono (by positivity))
    have hW0 : StronglyMeasurable[ℱ t] (W 0) := (hW_adap 0).mono (ℱ.mono (by positivity))
    exact (hY₀_t.add hint).add ((hW_adap t).sub hW0)

/-- Strong $(\mathcal{F}_t)$-adaptedness of the Banach-space pathwise time-dependent
additive-noise SDE solution map: if $Y_0$ is strongly $\mathcal{F}_0$-measurable, $W$ is strongly
$(\mathcal{F}_t)$-adapted with everywhere continuous sample paths, and $b$ is continuous in time
and locally-in-time Lipschitz in state, then
$(t, \omega) \mapsto \Phi(Y_0(\omega), W(\cdot, \omega))_t$ is strongly
$(\mathcal{F}_t)$-adapted. -/
theorem stronglyAdapted_pathwiseTimeAdditiveSDESolution
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {b : ℝ → E → E}
    (hb_cont : ∀ y, Continuous (fun t : ℝ ↦ b t y))
    (hb_lip : ∀ T : ℝ≥0, ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Icc (0 : ℝ) (T : ℝ), ∀ y₁ y₂, ‖b t y₁ - b t y₂‖ ≤ L * ‖y₁ - y₂‖)
    {Y₀ : Ω → E} (hY₀ : StronglyMeasurable[ℱ 0] Y₀)
    {W : ℝ≥0 → Ω → E} (hW_adap : StronglyAdapted ℱ W)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) :
    StronglyAdapted ℱ
      (fun t ω ↦ pathwiseTimeAdditiveSDESolution b (Y₀ ω) (fun s ↦ W s ω) t) := by
  have hadap_pic := stronglyAdapted_picardTimeAdditiveSDE hb_cont hb_lip hY₀ hW_adap hW_cont
  intro t
  let : MeasurableSpace Ω := ℱ t
  refine stronglyMeasurable_of_tendsto atTop (fun n ↦ hadap_pic n t)
    (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  exact (tendstoUniformlyOn_picardTimeAdditiveSDE hb_cont hb_lip (Y₀ ω)
    (hW_cont ω) t).tendsto_at ⟨by positivity, le_rfl⟩

end Adaptedness

section MultivariateBrownianMotion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}

/-- A stochastic process $B : \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{R}^d$ on
`EuclideanSpace ℝ (Fin d)` is a $d$-dimensional standard Brownian motion under $P$ if each
coordinate process $t \mapsto (B_t)_i$ is a real Brownian motion
(`ProbabilityTheory.IsBrownianReal`) and the coordinate trajectories are mutually independent
(`ProbabilityTheory.iIndepFun`). -/
def IsStandardBrownianMotion (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (P : Measure Ω := by volume_tac) : Prop :=
  (∀ i : Fin d, IsBrownianReal (fun t ω ↦ (B t ω).ofLp i) P) ∧
    iIndepFun (fun (i : Fin d) ω (t : ℝ≥0) ↦ (B t ω).ofLp i) P

/-- Definitional equation unfolding `ProbabilityTheory.IsStandardBrownianMotion`. -/
lemma isStandardBrownianMotion_def (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) :
    IsStandardBrownianMotion B P =
      ((∀ i : Fin d, IsBrownianReal (fun t ω ↦ (B t ω).ofLp i) P) ∧
        iIndepFun (fun (i : Fin d) ω (t : ℝ≥0) ↦ (B t ω).ofLp i) P) := by
  rfl

/-- Logical characterization of `ProbabilityTheory.IsStandardBrownianMotion` as coordinatewise
real Brownian motion together with mutual independence of coordinate paths. -/
@[simp, grind =]
lemma isStandardBrownianMotion_iff {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω} :
    IsStandardBrownianMotion B P ↔
      (∀ i : Fin d, IsBrownianReal (fun t ω ↦ (B t ω).ofLp i) P) ∧
        iIndepFun (fun (i : Fin d) ω (t : ℝ≥0) ↦ (B t ω).ofLp i) P :=
  Iff.rfl

namespace IsStandardBrownianMotion

variable {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}

/-- Every coordinate of a multivariate standard Brownian motion is a one-dimensional real
Brownian motion. -/
protected lemma coord (hB : IsStandardBrownianMotion B P) (i : Fin d) :
    IsBrownianReal (fun t ω ↦ (B t ω).ofLp i) P :=
  hB.1 i

/-- The coordinate path processes of a multivariate standard Brownian motion are mutually
independent. -/
protected lemma iIndepFun (hB : IsStandardBrownianMotion B P) :
    iIndepFun (fun (i : Fin d) ω (t : ℝ≥0) ↦ (B t ω).ofLp i) P :=
  hB.2

/-- A multivariate standard Brownian motion has almost surely continuous sample paths in
`EuclideanSpace ℝ (Fin d)`. -/
lemma ae_continuous (hB : IsStandardBrownianMotion B P) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω) := by
  have hcoord : ∀ᵐ ω ∂P, ∀ i : Fin d, Continuous (fun t ↦ (B t ω).ofLp i) :=
    ae_all_iff.mpr fun i ↦ (hB.coord i).cont
  filter_upwards [hcoord] with ω hω
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi hω)

/-- A multivariate standard Brownian motion vanishes almost surely at time $t = 0$. -/
lemma zero_ae_eq (hB : IsStandardBrownianMotion B P) :
    B 0 =ᵐ[P] 0 := by
  have h0 : ∀ᵐ ω ∂P, ∀ i : Fin d, (B 0 ω).ofLp i = 0 :=
    ae_all_iff.mpr fun i ↦ (hB.coord i).eval_zero_ae_eq_zero
  filter_upwards [h0] with ω hω
  ext i
  exact hω i

end IsStandardBrownianMotion

end MultivariateBrownianMotion

section Witnesses

/-- Non-vacuity positive witness: for linear drift $b(t, y) = y$, initial state $y_0 = 1$, and
zero driving path $w \equiv 0$, the exponential trajectory $Y(t) = e^t$ solves the pathwise
time-dependent additive-noise SDE on $\mathbb{R}$. -/
theorem solvesPathwiseTimeAdditiveSDE_exp_id :
    SolvesPathwiseTimeAdditiveSDE (fun _ y : ℝ ↦ y) 1 0
      (fun t : ℝ≥0 ↦ Real.exp (t : ℝ)) := by
  refine ⟨Real.continuous_exp.comp NNReal.continuous_coe, fun t ↦ ?_⟩
  have hcongr : ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (s.toNNReal : ℝ) =
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    rw [Real.coe_toNNReal s hs.1]
  rw [hcongr, integral_exp, Real.exp_zero]
  simp

/-- Non-tautology negative witness: the constant trajectory $Y(t) \equiv 1$ fails to solve the
pathwise additive-noise SDE for linear drift $b(t, y) = y$, nonzero initial state $y_0 = 1$, and
zero driving path. -/
theorem not_solvesPathwiseTimeAdditiveSDE_const_id :
    ¬ SolvesPathwiseTimeAdditiveSDE (fun _ y : ℝ ↦ y) 1 0 (fun _ : ℝ≥0 ↦ (1 : ℝ)) := by
  intro h
  have h1 := h.eq_at 1
  simp only [NNReal.coe_one, Pi.zero_apply, sub_zero, intervalIntegral.integral_const,
    smul_eq_mul, add_zero] at h1
  norm_num at h1

/-- Osgood/Riccati finite-time blowup obstruction: for the quadratic drift $b(t, y) = y^2$,
initial state $y_0 = 1$, and zero driving path $w \equiv 0$, no global continuous solution
$Y : \mathbb{R}_{\ge 0} \to \mathbb{R}$ exists on $\mathbb{R}_{\ge 0}$. -/
theorem not_exists_solvesPathwiseTimeAdditiveSDE_sq :
    ¬ ∃ Y : ℝ≥0 → ℝ, SolvesPathwiseTimeAdditiveSDE (fun _ y : ℝ ↦ y ^ 2) 1 0 Y := by
  rintro ⟨Y, hY⟩
  let Z : ℝ → ℝ := fun t ↦ 1 + ∫ s in (0 : ℝ)..t, Y s.toNNReal ^ 2
  have hYq_cont : Continuous (fun s : ℝ ↦ Y s.toNNReal ^ 2) :=
    (hY.continuous.comp continuous_real_toNNReal).pow 2
  have hZ_eq : ∀ t : ℝ≥0, Z (t : ℝ) = Y t := fun t ↦ by
    simpa [Z] using (hY.eq_at t).symm
  have hZ_ge_one : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ Z t := by
    intro t ht
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, Y s.toNNReal ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun s _ ↦ sq_nonneg _
    dsimp [Z]
    linarith
  have hZ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Z (Z t ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt Z (Y t.toNNReal ^ 2) t := by
      simpa [Z] using ((hYq_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add 1
    have hZY : Z t = Y t.toNNReal := by
      have h := hZ_eq t.toNNReal
      rwa [Real.coe_toNNReal t ht.1] at h
    rwa [← hZY] at h1
  let G : ℝ → ℝ := fun t ↦ -(Z t)⁻¹
  have hG_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt G 1 t := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have hZt_pos : 0 < Z t := lt_of_lt_of_le zero_lt_one (hZ_ge_one t ht)
    have hinv : HasDerivAt (fun r ↦ (Z r)⁻¹) (-(Z t ^ 2) / Z t ^ 2) t :=
      (hZ_deriv t ht).inv hZt_pos.ne'
    have hneg : HasDerivAt G (-(-(Z t ^ 2) / Z t ^ 2)) t := hinv.neg
    have hval : -(-(Z t ^ 2) / Z t ^ 2) = 1 := by field_simp [hZt_pos.ne']
    rwa [hval] at hneg
  have hftc : ∫ t in (0 : ℝ)..1, (1 : ℝ) = G 1 - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
      (intervalIntegrable_const (μ := volume))
  have hint1 : ∫ t in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp
  have hZ0 : Z 0 = 1 := by simp [Z]
  have hG0 : G 0 = -1 := by simp [G, hZ0]
  have hG1_zero : G 1 = 0 := by linarith [hftc, hint1, hG0]
  have hZ1_pos : 0 < Z 1 := lt_of_lt_of_le zero_lt_one (hZ_ge_one 1 ⟨zero_le_one, le_rfl⟩)
  have hG1_ne : G 1 ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hZ1_pos.ne')
  exact hG1_ne hG1_zero

/-- Positive non-degenerate witness for `ProbabilityTheory.IsStandardBrownianMotion`: for any
dimension $d \in \mathbb{N}$, the canonical glued Wiener product space carries an explicit
$d$-dimensional standard Brownian motion. -/
theorem exists_isStandardBrownianMotion (d : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ IsStandardBrownianMotion B P := by
  let Ω := Fin d → ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := Measure.pi fun _ : Fin d ↦ stdWienerInfinitePi
  let B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ WithLp.toLp 2 (fun i : Fin d ↦ gluedWienerProcess t (ω i))
  refine ⟨Ω, inferInstance, P, B, inferInstance, ?_⟩
  rw [isStandardBrownianMotion_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hmp : MeasurePreserving (Function.eval i) P stdWienerInfinitePi :=
      measurePreserving_eval _ i
    exact ⟨⟨fun I ↦ (isPreBrownianReal_gluedWienerProcess.hasLaw I).comp hmp.hasLaw⟩,
      Eventually.of_forall fun ω ↦ continuous_gluedWienerProcess (ω i)⟩
  · exact (iIndepFun_pi fun _ ↦ aemeasurable_id).comp
      (fun _ path t ↦ gluedWienerProcess t path)
      (fun _ ↦ Measurable.of_eval fun t ↦ measurable_gluedWienerProcess t)

/-- Negative sharpness witness for `ProbabilityTheory.IsStandardBrownianMotion`: in any positive
dimension $d > 0$, the identically zero process is never a $d$-dimensional standard Brownian
motion under any probability measure. -/
theorem not_isStandardBrownianMotion_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 0 < d)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ¬ IsStandardBrownianMotion (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : EuclideanSpace ℝ (Fin d))) P := by
  intro hB
  let i₀ : Fin d := ⟨0, hd⟩
  have hcoord : IsBrownianReal (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) P := by
    simpa [i₀] using hB.coord i₀
  have hlaw : HasLaw (fun _ : Ω ↦ (0 : ℝ) - (0 : ℝ)) (gaussianReal 0 (nndist (1 : ℝ≥0) 0)) P :=
    hcoord.toIsPreBrownianReal.hasLaw_sub 1 0
  have hmap : Measure.map (fun _ : Ω ↦ (0 : ℝ)) P = gaussianReal 0 1 := by
    simpa using hlaw.map_eq
  have hvar : Var[id; Measure.map (fun _ : Ω ↦ (0 : ℝ)) P] = Var[id; gaussianReal 0 1] := by
    rw [hmap]
  have hleft : Var[id; Measure.map (fun _ : Ω ↦ (0 : ℝ)) P] = 0 := by
    rw [Measure.map_const, measure_univ, one_smul]
    exact variance_dirac (0 : ℝ)
  have hright : Var[id; gaussianReal 0 1] = 1 := by
    simp
  linarith

end Witnesses

end ProbabilityTheory
