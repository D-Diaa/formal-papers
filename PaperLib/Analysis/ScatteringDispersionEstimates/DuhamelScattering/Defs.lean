module

public import PaperLib.Analysis.ScatteringDispersionEstimates.WaveOperator.CookMethod
public import PaperLib.Analysis.ScatteringDispersionEstimates.WaveOperator.Defs
public import PaperLib.Analysis.ScatteringDispersionEstimates.WaveOperator.Scattering

/-!
# Inhomogeneous Duhamel Solutions, Interaction Profiles, and Scattering Predicates

This module introduces the foundational definitions and algebraic API for time-dependent
inhomogeneous scattering driven by a strongly continuous one-parameter group $U_0$
(`StronglyContinuousGroup`) on a real normed space $X$, together with the bridge to Møller wave
operators (`WaveOperator.lean`).

A trajectory $u : \mathbb{R} \to X$ satisfies the inhomogeneous Duhamel equation anchored at
$t_0 \in \mathbb{R}$ with forcing $F : \mathbb{R} \to X$ (`SatisfiesDuhamel`) when
$s \mapsto U_0(-s) F(s)$ is locally Bochner interval-integrable from $t_0$ to every $t$ and
$u(t) = U_0(t - t_0) u(t_0) + \int_{t_0}^t U_0(t - s) F(s)\,ds$. The pull-back interaction profile
$v(t) = U_0(-t) u(t)$ (`interactionProfile`) transforms free orbits into constant profiles, while
forward and backward asymptotic scattering (`ScattersToAtTop`, `ScattersToAtBot`, `ScattersAtTop`,
`ScattersAtBot`) are linked directly to Møller wave comparison limits when the interacting group
acts by isometries.

## Main declarations

* `StronglyContinuousGroup.SatisfiesDuhamel`, `StronglyContinuousGroup.satisfiesDuhamel_orbit`,
  `StronglyContinuousGroup.SatisfiesDuhamel.add`, `StronglyContinuousGroup.SatisfiesDuhamel.smul`:
  inhomogeneous Duhamel solutions and their linear closure properties.
* `StronglyContinuousGroup.interactionProfile`: pull-back interaction profile
  $v(t) = U_0(-t) u(t)$.
* `StronglyContinuousGroup.ScattersToAtTop`, `StronglyContinuousGroup.ScattersToAtBot`,
  `StronglyContinuousGroup.ScattersAtTop`, `StronglyContinuousGroup.ScattersAtBot`: forward and
  backward asymptotic scattering predicates and vector-space closure rules.
* `StronglyContinuousGroup.scattersToAtTop_orbit_iff_tendsto_waveComparison`,
  `StronglyContinuousGroup.hasWaveLimitAtTop_iff_exists_scattersToAtTop_orbit`,
  `StronglyContinuousGroup.HasWaveLimitAtTop.scattersToAtTop_waveLimitAtTop`,
  `StronglyContinuousGroup.HasWaveLimitAtBot.scattersToAtBot_waveLimitAtBot`: equivalence between
  interacting-orbit scattering and Møller wave comparison convergence for isometric groups.
* `StronglyContinuousGroup.not_satisfiesDuhamel_const_idGroup`,
  `StronglyContinuousGroup.not_scattersToAtTop_const_idGroup`,
  `StronglyContinuousGroup.not_scattersToAtBot_const_idGroup`: non-tautology negative witnesses for
  `SatisfiesDuhamel`, `ScattersToAtTop`, and `ScattersToAtBot` under `idGroup`.
-/

@[expose] public section

open Filter MeasureTheory Topology

namespace TauCeti.Semigroups.StronglyContinuousGroup

/-! ### Inhomogeneous Duhamel solutions, interaction profiles, and asymptotic scattering -/

section RealNormedSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A trajectory $u : \mathbb{R} \to X$ **satisfies the inhomogeneous Duhamel equation** for the
strongly continuous group $U_0$ with forcing $F : \mathbb{R} \to X$ anchored at $t_0 \in \mathbb{R}$
if $s \mapsto U_0(-s) F(s)$ is locally Bochner interval-integrable from $t_0$ to every $t$ and
$u(t) = U_0(t - t_0) u(t_0) + \int_{t_0}^t U_0(t - s) F(s)\,ds$ holds for all $t \in \mathbb{R}$. -/
def SatisfiesDuhamel (U₀ : StronglyContinuousGroup X) (F : ℝ → X) (t₀ : ℝ) (u : ℝ → X) : Prop :=
  ∀ t : ℝ, IntervalIntegrable (fun s ↦ U₀ (-s) (F s)) volume t₀ t ∧
    u t = U₀ (t - t₀) (u t₀) + ∫ s in t₀..t, U₀ (t - s) (F s)

/-- Definitional equality for `SatisfiesDuhamel`. -/
theorem satisfiesDuhamel_def (U₀ : StronglyContinuousGroup X) (F : ℝ → X) (t₀ : ℝ) (u : ℝ → X) :
    SatisfiesDuhamel U₀ F t₀ u =
      ∀ t : ℝ, IntervalIntegrable (fun s ↦ U₀ (-s) (F s)) volume t₀ t ∧
        u t = U₀ (t - t₀) (u t₀) + ∫ s in t₀..t, U₀ (t - s) (F s) := rfl

/-- Unfolding characterization of `SatisfiesDuhamel`. -/
@[grind =]
theorem satisfiesDuhamel_iff {U₀ : StronglyContinuousGroup X} {F : ℝ → X} {t₀ : ℝ} {u : ℝ → X} :
    SatisfiesDuhamel U₀ F t₀ u ↔
      ∀ t : ℝ, IntervalIntegrable (fun s ↦ U₀ (-s) (F s)) volume t₀ t ∧
        u t = U₀ (t - t₀) (u t₀) + ∫ s in t₀..t, U₀ (t - s) (F s) := Iff.rfl

/-- Interval integrability of the pull-back forcing $s \mapsto U_0(-s) F(s)$ on $t_0..t$. -/
theorem SatisfiesDuhamel.intervalIntegrable {U₀ : StronglyContinuousGroup X} {F : ℝ → X} {t₀ : ℝ}
    {u : ℝ → X} (hu : SatisfiesDuhamel U₀ F t₀ u) (t : ℝ) :
    IntervalIntegrable (fun s ↦ U₀ (-s) (F s)) volume t₀ t := (hu t).1

/-- Integral Duhamel representation $u(t) = U_0(t - t_0) u(t_0) + \int_{t_0}^t U_0(t - s) F(s)\,ds$
at time $t$. -/
theorem SatisfiesDuhamel.eq_add_intervalIntegral {U₀ : StronglyContinuousGroup X} {F : ℝ → X}
    {t₀ : ℝ} {u : ℝ → X} (hu : SatisfiesDuhamel U₀ F t₀ u) (t : ℝ) :
    u t = U₀ (t - t₀) (u t₀) + ∫ s in t₀..t, U₀ (t - s) (F s) := (hu t).2

/-- Interval integrability of the retarded integrand $s \mapsto U_0(t - s) F(s)$ is equivalent to
interval integrability of the pull-back integrand $s \mapsto U_0(-s) F(s)$. -/
theorem intervalIntegrable_group_sub_iff (U₀ : StronglyContinuousGroup X) (F : ℝ → X)
    (a b t : ℝ) :
    IntervalIntegrable (fun s ↦ U₀ (t - s) (F s)) volume a b ↔
      IntervalIntegrable (fun s ↦ U₀ (-s) (F s)) volume a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcomp : IntervalIntegrable (fun s ↦ U₀ (-t) (U₀ (t - s) (F s))) volume a b :=
      ⟨(U₀ (-t)).integrable_comp h.1, (U₀ (-t)).integrable_comp h.2⟩
    refine hcomp.congr fun s _ ↦ ?_
    rw [sub_eq_add_neg, U₀.map_add_apply, U₀.map_neg_apply_map_apply]
  · have hcomp : IntervalIntegrable (fun s ↦ U₀ t (U₀ (-s) (F s))) volume a b :=
      ⟨(U₀ t).integrable_comp h.1, (U₀ t).integrable_comp h.2⟩
    refine hcomp.congr fun s _ ↦ ?_
    rw [← U₀.map_add_apply, ← sub_eq_add_neg]

/-- Every free orbit $t \mapsto U_0(t) x$ satisfies the homogeneous Duhamel equation ($F = 0$) at
any anchor time $t_0$. -/
@[simp]
theorem satisfiesDuhamel_orbit (U₀ : StronglyContinuousGroup X) (t₀ : ℝ) (x : X) :
    SatisfiesDuhamel U₀ 0 t₀ (fun t ↦ U₀ t x) := fun t ↦
  ⟨by simp, by simp only [Pi.zero_apply, _root_.map_zero, intervalIntegral.integral_zero, add_zero,
    ← U₀.map_add_apply, sub_add_cancel]⟩

/-- Duhamel solutions are closed under pointwise addition of trajectories and forcing terms. -/
theorem SatisfiesDuhamel.add {U₀ : StronglyContinuousGroup X} {F G : ℝ → X} {t₀ : ℝ}
    {u v : ℝ → X} (hu : SatisfiesDuhamel U₀ F t₀ u) (hv : SatisfiesDuhamel U₀ G t₀ v) :
    SatisfiesDuhamel U₀ (F + G) t₀ (u + v) := fun t ↦ by
  have hF_ret := (intervalIntegrable_group_sub_iff U₀ F t₀ t t).mpr (hu.intervalIntegrable t)
  have hG_ret := (intervalIntegrable_group_sub_iff U₀ G t₀ t t).mpr (hv.intervalIntegrable t)
  refine ⟨((hu.intervalIntegrable t).add (hv.intervalIntegrable t)).congr fun s _ ↦ by
      simp only [Pi.add_apply, _root_.map_add], ?_⟩
  have hint_add : (∫ s in t₀..t, U₀ (t - s) ((F + G) s)) =
      (∫ s in t₀..t, U₀ (t - s) (F s)) + ∫ s in t₀..t, U₀ (t - s) (G s) :=
    (intervalIntegral.integral_congr fun s _ ↦ by simp only [Pi.add_apply, _root_.map_add]).trans
      (intervalIntegral.integral_add hF_ret hG_ret)
  rw [hint_add]
  simp only [Pi.add_apply, _root_.map_add, hu.eq_add_intervalIntegral t,
    hv.eq_add_intervalIntegral t]
  abel

/-- Duhamel solutions are closed under real scalar multiplication. -/
theorem SatisfiesDuhamel.smul {U₀ : StronglyContinuousGroup X} {F : ℝ → X} {t₀ : ℝ}
    {u : ℝ → X} (hu : SatisfiesDuhamel U₀ F t₀ u) (c : ℝ) :
    SatisfiesDuhamel U₀ (c • F) t₀ (c • u) := fun t ↦ by
  refine ⟨((hu.intervalIntegrable t).smul c).congr fun s _ ↦ by
      simp only [Pi.smul_apply, _root_.map_smul], ?_⟩
  have hint_smul : (∫ s in t₀..t, U₀ (t - s) ((c • F) s)) =
      c • ∫ s in t₀..t, U₀ (t - s) (F s) :=
    (intervalIntegral.integral_congr fun s _ ↦ by
      simp only [Pi.smul_apply, _root_.map_smul]).trans (intervalIntegral.integral_smul c _)
  rw [hint_smul]
  simp only [Pi.smul_apply, _root_.map_smul, hu.eq_add_intervalIntegral t, smul_add]

/-- Duhamel solutions are closed under negation. -/
theorem SatisfiesDuhamel.neg {U₀ : StronglyContinuousGroup X} {F : ℝ → X} {t₀ : ℝ}
    {u : ℝ → X} (hu : SatisfiesDuhamel U₀ F t₀ u) :
    SatisfiesDuhamel U₀ (-F) t₀ (-u) := by simpa only [neg_one_smul] using hu.smul (-1 : ℝ)

/-- Duhamel solutions are closed under subtraction of trajectories and forcing terms. -/
theorem SatisfiesDuhamel.sub {U₀ : StronglyContinuousGroup X} {F G : ℝ → X} {t₀ : ℝ}
    {u v : ℝ → X} (hu : SatisfiesDuhamel U₀ F t₀ u) (hv : SatisfiesDuhamel U₀ G t₀ v) :
    SatisfiesDuhamel U₀ (F - G) t₀ (u - v) := by simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- The **interaction profile** $v(t) = U_0(-t) u(t)$ obtained by pulling a trajectory
$u : \mathbb{R} \to X$ back along the free reference evolution $U_0$. -/
def interactionProfile (U₀ : StronglyContinuousGroup X) (u : ℝ → X) (t : ℝ) : X := U₀ (-t) (u t)

/-- Definitional equality for `interactionProfile`. -/
theorem interactionProfile_def (U₀ : StronglyContinuousGroup X) (u : ℝ → X) :
    interactionProfile U₀ u = fun t ↦ U₀ (-t) (u t) := rfl

/-- Pointwise evaluation of `interactionProfile`: $v(t) = U_0(-t) u(t)$. -/
@[simp, grind =]
theorem interactionProfile_apply (U₀ : StronglyContinuousGroup X) (u : ℝ → X) (t : ℝ) :
    interactionProfile U₀ u t = U₀ (-t) (u t) := rfl

/-- The interaction profile of the identically zero trajectory is zero. -/
@[simp]
theorem interactionProfile_zero (U₀ : StronglyContinuousGroup X) :
    interactionProfile U₀ (0 : ℝ → X) = 0 := by ext t; simp

/-- Pulling a free orbit $t \mapsto U_0(t) x$ back into the interaction frame yields the constant
profile $x$. -/
@[simp]
theorem interactionProfile_orbit (U₀ : StronglyContinuousGroup X) (x : X) :
    interactionProfile U₀ (fun t ↦ U₀ t x) = fun _ ↦ x := by ext t; simp

/-- A trajectory $u : \mathbb{R} \to X$ **scatters forward** to the asymptotic state $u_+ \in X$
relative to $U_0$ if $\lVert u(t) - U_0(t) u_+ \rVert \to 0$ as $t \to +\infty$. -/
def ScattersToAtTop (U₀ : StronglyContinuousGroup X) (u : ℝ → X) (uPlus : X) : Prop :=
  Tendsto (fun t ↦ ‖u t - U₀ t uPlus‖) atTop (𝓝 0)

/-- A trajectory $u : \mathbb{R} \to X$ **scatters backward** to the asymptotic state $u_- \in X$
relative to $U_0$ if $\lVert u(t) - U_0(t) u_- \rVert \to 0$ as $t \to -\infty$. -/
def ScattersToAtBot (U₀ : StronglyContinuousGroup X) (u : ℝ → X) (uMinus : X) : Prop :=
  Tendsto (fun t ↦ ‖u t - U₀ t uMinus‖) atBot (𝓝 0)

/-- A trajectory $u : \mathbb{R} \to X$ **scatters at $+\infty$** relative to $U_0$ if it scatters
forward to some asymptotic state $u_+ \in X$. -/
def ScattersAtTop (U₀ : StronglyContinuousGroup X) (u : ℝ → X) : Prop :=
  ∃ uPlus : X, ScattersToAtTop U₀ u uPlus

/-- A trajectory $u : \mathbb{R} \to X$ **scatters at $-\infty$** relative to $U_0$ if it scatters
backward to some asymptotic state $u_- \in X$. -/
def ScattersAtBot (U₀ : StronglyContinuousGroup X) (u : ℝ → X) : Prop :=
  ∃ uMinus : X, ScattersToAtBot U₀ u uMinus

/-- Definitional equality for `ScattersToAtTop`. -/
theorem scattersToAtTop_def (U₀ : StronglyContinuousGroup X) (u : ℝ → X) (uPlus : X) :
    ScattersToAtTop U₀ u uPlus = Tendsto (fun t ↦ ‖u t - U₀ t uPlus‖) atTop (𝓝 0) := rfl

/-- Definitional equality for `ScattersToAtBot`. -/
theorem scattersToAtBot_def (U₀ : StronglyContinuousGroup X) (u : ℝ → X) (uMinus : X) :
    ScattersToAtBot U₀ u uMinus = Tendsto (fun t ↦ ‖u t - U₀ t uMinus‖) atBot (𝓝 0) := rfl

/-- Definitional equality for `ScattersAtTop`. -/
theorem scattersAtTop_def (U₀ : StronglyContinuousGroup X) (u : ℝ → X) :
    ScattersAtTop U₀ u = ∃ uPlus : X, ScattersToAtTop U₀ u uPlus := rfl

/-- Definitional equality for `ScattersAtBot`. -/
theorem scattersAtBot_def (U₀ : StronglyContinuousGroup X) (u : ℝ → X) :
    ScattersAtBot U₀ u = ∃ uMinus : X, ScattersToAtBot U₀ u uMinus := rfl

/-- Unfolding characterization of `ScattersToAtTop`. -/
@[grind =]
theorem scattersToAtTop_iff {U₀ : StronglyContinuousGroup X} {u : ℝ → X} {uPlus : X} :
    ScattersToAtTop U₀ u uPlus ↔ Tendsto (fun t ↦ ‖u t - U₀ t uPlus‖) atTop (𝓝 0) := Iff.rfl

/-- Unfolding characterization of `ScattersToAtBot`. -/
@[grind =]
theorem scattersToAtBot_iff {U₀ : StronglyContinuousGroup X} {u : ℝ → X} {uMinus : X} :
    ScattersToAtBot U₀ u uMinus ↔ Tendsto (fun t ↦ ‖u t - U₀ t uMinus‖) atBot (𝓝 0) := Iff.rfl

/-- Unfolding characterization of `ScattersAtTop`. -/
@[grind =]
theorem scattersAtTop_iff {U₀ : StronglyContinuousGroup X} {u : ℝ → X} :
    ScattersAtTop U₀ u ↔ ∃ uPlus : X, ScattersToAtTop U₀ u uPlus := Iff.rfl

/-- Unfolding characterization of `ScattersAtBot`. -/
@[grind =]
theorem scattersAtBot_iff {U₀ : StronglyContinuousGroup X} {u : ℝ → X} :
    ScattersAtBot U₀ u ↔ ∃ uMinus : X, ScattersToAtBot U₀ u uMinus := Iff.rfl

/-- Witnessing existential forward scattering from an explicit asymptotic state. -/
theorem ScattersToAtTop.scattersAtTop {U₀ : StronglyContinuousGroup X} {u : ℝ → X} {uPlus : X}
    (h : ScattersToAtTop U₀ u uPlus) : ScattersAtTop U₀ u := ⟨uPlus, h⟩

/-- Witnessing existential backward scattering from an explicit asymptotic state. -/
theorem ScattersToAtBot.scattersAtBot {U₀ : StronglyContinuousGroup X} {u : ℝ → X} {uMinus : X}
    (h : ScattersToAtBot U₀ u uMinus) : ScattersAtBot U₀ u := ⟨uMinus, h⟩

/-- Every free orbit $t \mapsto U_0(t) x$ scatters forward to its initial state $x$. -/
@[simp]
theorem scattersToAtTop_orbit (U₀ : StronglyContinuousGroup X) (x : X) :
    ScattersToAtTop U₀ (fun t ↦ U₀ t x) x := by simp [scattersToAtTop_iff]

/-- Every free orbit $t \mapsto U_0(t) x$ scatters at $+\infty$. -/
@[simp]
theorem scattersAtTop_orbit (U₀ : StronglyContinuousGroup X) (x : X) :
    ScattersAtTop U₀ (fun t ↦ U₀ t x) := (scattersToAtTop_orbit U₀ x).scattersAtTop

/-- Backward scattering of $u$ relative to $U_0$ is equivalent to forward scattering of the
time-reversed trajectory $t \mapsto u(-t)$ relative to $U_0^{\mathrm{reflect}}$. -/
@[simp]
theorem scattersToAtBot_iff_reflect (U₀ : StronglyContinuousGroup X) (u : ℝ → X) (uMinus : X) :
    ScattersToAtBot U₀ u uMinus ↔ ScattersToAtTop U₀.reflect (fun t ↦ u (-t)) uMinus := by
  simp only [scattersToAtBot_iff, scattersToAtTop_iff, ← tendsto_comp_neg_atTop_iff,
    U₀.reflect_apply]

/-- Forward scattering is closed under vector addition. -/
theorem ScattersToAtTop.add {U₀ : StronglyContinuousGroup X} {u v : ℝ → X} {uPlus vPlus : X}
    (hu : ScattersToAtTop U₀ u uPlus) (hv : ScattersToAtTop U₀ v vPlus) :
    ScattersToAtTop U₀ (u + v) (uPlus + vPlus) := by
  rw [scattersToAtTop_iff]
  have hsum : Tendsto (fun t ↦ ‖u t - U₀ t uPlus‖ + ‖v t - U₀ t vPlus‖) atTop (𝓝 0) := by
    simpa only [add_zero] using Filter.Tendsto.add hu hv
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hsum
  calc ‖(u + v) t - U₀ t (uPlus + vPlus)‖
      = ‖(u t - U₀ t uPlus) + (v t - U₀ t vPlus)‖ := by
          rw [Pi.add_apply, _root_.map_add]; congr 1; abel
    _ ≤ ‖u t - U₀ t uPlus‖ + ‖v t - U₀ t vPlus‖ := norm_add_le _ _

/-- Forward scattering is closed under real scalar multiplication. -/
theorem ScattersToAtTop.smul {U₀ : StronglyContinuousGroup X} {u : ℝ → X} {uPlus : X}
    (hu : ScattersToAtTop U₀ u uPlus) (c : ℝ) :
    ScattersToAtTop U₀ (c • u) (c • uPlus) := by
  rw [scattersToAtTop_iff]
  have hlim : Tendsto (fun t ↦ ‖c‖ * ‖u t - U₀ t uPlus‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using hu.const_mul ‖c‖
  exact hlim.congr fun t ↦ by rw [← norm_smul, smul_sub, Pi.smul_apply, _root_.map_smul]

/-- Forward scattering is closed under negation. -/
theorem ScattersToAtTop.neg {U₀ : StronglyContinuousGroup X} {u : ℝ → X} {uPlus : X}
    (hu : ScattersToAtTop U₀ u uPlus) :
    ScattersToAtTop U₀ (-u) (-uPlus) := by simpa only [neg_one_smul] using hu.smul (-1 : ℝ)

/-- Forward scattering is closed under subtraction. -/
theorem ScattersToAtTop.sub {U₀ : StronglyContinuousGroup X} {u v : ℝ → X} {uPlus vPlus : X}
    (hu : ScattersToAtTop U₀ u uPlus) (hv : ScattersToAtTop U₀ v vPlus) :
    ScattersToAtTop U₀ (u - v) (uPlus - vPlus) := by simpa only [sub_eq_add_neg] using hu.add hv.neg

/-! #### Bridge to Møller wave operators (`WaveOperator.lean`) -/

/-- **Wave-comparison / orbit-scattering equivalence**: when $U$ acts by isometries, the interacting
orbit $t \mapsto U(t) y$ scatters forward to $x$ relative to $U_0$ if and only if the Møller wave
comparison orbit $t \mapsto W(t) x = U(-t) U_0(t) x$ converges to $y$ as $t \to +\infty$. -/
theorem scattersToAtTop_orbit_iff_tendsto_waveComparison {U U₀ : StronglyContinuousGroup X}
    (hU_iso : ∀ t z, ‖U t z‖ = ‖z‖) (x y : X) :
    ScattersToAtTop U₀ (fun t ↦ U t y) x ↔
      Tendsto (fun t ↦ waveComparison U U₀ t x) atTop (𝓝 y) := by
  rw [scattersToAtTop_iff]
  conv_rhs => rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_congr fun t ↦ ?_
  rw [← hU_iso (-t) (U t y - U₀ t x), _root_.map_sub, U.map_neg_apply_map_apply,
    waveComparison_apply, norm_sub_rev]

/-- When $U$ acts by isometries, $x$ lies in the forward Møller wave domain of $(U, U_0)$ if and
only if some $U$-orbit $t \mapsto U(t) y$ scatters forward to $x$ relative to $U_0$. -/
theorem hasWaveLimitAtTop_iff_exists_scattersToAtTop_orbit {U U₀ : StronglyContinuousGroup X}
    (hU_iso : ∀ t z, ‖U t z‖ = ‖z‖) (x : X) :
    HasWaveLimitAtTop U U₀ x ↔ ∃ y : X, ScattersToAtTop U₀ (fun t ↦ U t y) x :=
  (hasWaveLimitAtTop_iff U U₀ x).trans <|
    exists_congr fun y ↦ (scattersToAtTop_orbit_iff_tendsto_waveComparison hU_iso x y).symm

/-- **Møller wave limit scattering bridge**: when $U$ acts by isometries and $x$ has a forward
Møller wave limit $\Omega_+(U, U_0) x$, the orbit $t \mapsto U(t) \Omega_+(U, U_0) x$ scatters
forward to $x$ relative to $U_0$. -/
theorem HasWaveLimitAtTop.scattersToAtTop_waveLimitAtTop {U U₀ : StronglyContinuousGroup X}
    (hU_iso : ∀ t z, ‖U t z‖ = ‖z‖) {x : X} (hx : HasWaveLimitAtTop U U₀ x) :
    ScattersToAtTop U₀ (fun t ↦ U t (waveLimitAtTop U U₀ x)) x :=
  (scattersToAtTop_orbit_iff_tendsto_waveComparison hU_iso x _).mpr hx.tendsto

/-- Backward Møller wave limit scattering bridge for isometric $U$. -/
theorem HasWaveLimitAtBot.scattersToAtBot_waveLimitAtBot {U U₀ : StronglyContinuousGroup X}
    (hU_iso : ∀ t z, ‖U t z‖ = ‖z‖) {x : X} (hx : HasWaveLimitAtBot U U₀ x) :
    ScattersToAtBot U₀ (fun t ↦ U t (waveLimitAtBot U U₀ x)) x := by
  rw [scattersToAtBot_iff_reflect, waveLimitAtBot_eq_reflect]
  have hU_refl : ∀ t z, ‖U.reflect t z‖ = ‖z‖ := fun t z ↦ by rw [U.reflect_apply]; exact hU_iso _ _
  simpa only [U.reflect_apply, neg_neg] using
    ((hasWaveLimitAtBot_iff_reflect U U₀ x).mp hx).scattersToAtTop_waveLimitAtTop hU_refl

/-! #### Non-tautology negative witnesses -/

/-- Non-tautology witness for `SatisfiesDuhamel`: on a complete real normed space $X$ with the
identity group `idGroup X`, no constant trajectory $t \mapsto x$ satisfies the inhomogeneous
Duhamel equation driven by a nonzero constant forcing $c \ne 0$. -/
theorem not_satisfiesDuhamel_const_idGroup [CompleteSpace X] (t₀ : ℝ) (x : X) {c : X}
    (hc : c ≠ 0) :
    ¬ SatisfiesDuhamel (idGroup X) (fun _ ↦ c) t₀ (fun _ ↦ x) := by
  intro h
  have heq := (h (t₀ + 1)).2
  simp only [idGroup_apply, ContinuousLinearMap.id_apply, intervalIntegral.integral_const,
    add_sub_cancel_left, one_smul] at heq
  exact hc (add_left_cancel (heq.symm.trans (add_zero x).symm))

/-- Non-tautology witness for `ScattersToAtTop`: under the identity group `idGroup X`, a constant
trajectory $t \mapsto x$ does not scatter forward to any state $y \ne x$. -/
theorem not_scattersToAtTop_const_idGroup {x y : X} (hxy : x ≠ y) :
    ¬ ScattersToAtTop (idGroup X) (fun _ ↦ x) y := by
  intro h
  rw [scattersToAtTop_iff] at h
  simp only [idGroup_apply, ContinuousLinearMap.id_apply] at h
  exact hxy (sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h)))

/-- Non-tautology witness for `ScattersToAtBot`: under the identity group `idGroup X`, a constant
trajectory $t \mapsto x$ does not scatter backward to any state $y \ne x$. -/
theorem not_scattersToAtBot_const_idGroup {x y : X} (hxy : x ≠ y) :
    ¬ ScattersToAtBot (idGroup X) (fun _ ↦ x) y := by
  rw [scattersToAtBot_iff_reflect, idGroup_reflect]
  exact not_scattersToAtTop_const_idGroup hxy

end RealNormedSpace

end TauCeti.Semigroups.StronglyContinuousGroup

end
