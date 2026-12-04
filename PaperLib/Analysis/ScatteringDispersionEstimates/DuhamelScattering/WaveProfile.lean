module

public import PaperLib.Analysis.ScatteringDispersionEstimates.DuhamelScattering.Basic

/-!
# Inverse Duhamel Tail Wave Profiles and Resonant Non-Scattering Witnesses

This module constructs inverse Duhamel trajectories attaining prescribed asymptotic scattering
states (`duhamelTailTrajectory`), proves their uniqueness and quantitative $L^1$ tail bounds, and
establishes forward and backward non-scattering witnesses under persistent co-moving resonant
forcing $F(s) = U_0(s) v_0$.

Given a forcing $F : \mathbb{R} \to X$ with Bochner-integrable tails $s \mapsto U_0(-s) F(s)$ on
$(a, +\infty)$, the tail trajectory
$u(t) = U_0(t)\bigl(u_+ - \int_t^{+\infty} U_0(-s) F(s)\,ds\bigr)$ solves the inhomogeneous Duhamel
equation globally and scatters forward to $u_+$, uniquely characterizing all forward-scattering
Duhamel solutions for isometric $U_0$. Conversely, persistent resonant forcing $F(s) = U_0(s) v_0$
($v_0 \ne 0$) drives exact secular profile drift $U_0(-t) u(t) = u_0 + t v_0$ and prevents
scattering at both $+\infty$ and $-\infty$, instantiated concretely on $\mathbb{C}$ for
`unitPhaseGroup` alongside a Cauchy-decaying positive scattering witness.

## Main declarations

* `Semigroups.StronglyContinuousGroup.duhamelTailTrajectory`,
  `Semigroups.StronglyContinuousGroup.duhamelTailTrajectory_def`,
  `Semigroups.StronglyContinuousGroup.duhamelTailTrajectory_zero_forcing`,
  `Semigroups.StronglyContinuousGroup.interactionProfile_duhamelTailTrajectory`:
  inverse Duhamel tail trajectory and its interaction profile.
* `Semigroups.StronglyContinuousGroup.scattersToAtTop_duhamelTailTrajectory`,
  `Semigroups.StronglyContinuousGroup.scatteringStateAtTop_duhamelTailTrajectory`,
  `Semigroups.StronglyContinuousGroup.duhamelTailTrajectory_eq_orbit_sub_integral_Ioi`,
  `Semigroups.StronglyContinuousGroup.norm_duhamelTailTrajectory_sub_orbit_le`,
  `Semigroups.StronglyContinuousGroup.duhamelTailTrajectory_eq_add_intervalIntegral`,
  `Semigroups.StronglyContinuousGroup.satisfiesDuhamel_duhamelTailTrajectory`,
  `Semigroups.StronglyContinuousGroup.SatisfiesDuhamel.eq_duhamelTailTrajectory_of_scattersToAtTop`:
  prescribed forward scattering, quantitative tail rate, global Duhamel evolution, and uniqueness.
* `Semigroups.StronglyContinuousGroup.interactionProfile_orbit_add_smul`,
  `Semigroups.StronglyContinuousGroup.interactionProfile_resonantForcing`,
  `Semigroups.StronglyContinuousGroup.not_scattersAtTop_resonantForcing`,
  `Semigroups.StronglyContinuousGroup.not_scattersAtBot_resonantForcing`,
  `Semigroups.StronglyContinuousGroup.satisfiesDuhamel_resonantForcing`,
  `Semigroups.StronglyContinuousGroup.SatisfiesDuhamel.eq_resonantForcing`,
  `Semigroups.StronglyContinuousGroup.SatisfiesDuhamel.not_scattersAtTop_of_resonantForcing`,
  `Semigroups.StronglyContinuousGroup.SatisfiesDuhamel.not_scattersAtBot_of_resonantForcing`,
  `Semigroups.StronglyContinuousGroup.exists_satisfiesDuhamel_not_scattersAtTop`:
  secular resonant forcing and bidirectional non-scattering theorems.
* `Semigroups.StronglyContinuousGroup.scattersToAtTop_unitPhaseGroup_cauchyForcing`,
  `Semigroups.StronglyContinuousGroup.not_scattersAtTop_unitPhaseGroup_resonant`,
  `Semigroups.StronglyContinuousGroup.not_scattersAtBot_unitPhaseGroup_resonant`:
  concrete positive scattering and resonant non-scattering witnesses on $\mathbb{C}$.
-/

public section

open Filter MeasureTheory Topology

namespace Semigroups.StronglyContinuousGroup

open TauCeti.Semigroups
open TauCeti.Semigroups.StronglyContinuousGroup

/-! ### Inverse Duhamel wave-profile construction and non-scattering witnesses -/

section DuhamelTailWaveProfile

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The **inverse Duhamel tail trajectory**
$u(t) = U_0(t)\bigl(u_+ - \int_t^{+\infty} U_0(-s) F(s)\,ds\bigr)$ engineered to scatter forward to
a prescribed asymptotic state $u_+ \in X$ under forcing $F : \mathbb{R} \to X$. -/
noncomputable def duhamelTailTrajectory (U₀ : StronglyContinuousGroup X) (F : ℝ → X)
    (uPlus : X) (t : ℝ) : X := U₀ t (uPlus - ∫ s in Set.Ioi t, U₀ (-s) (F s))

/-- Definitional unfolding of `duhamelTailTrajectory`. -/
theorem duhamelTailTrajectory_def (U₀ : StronglyContinuousGroup X) (F : ℝ → X) (uPlus : X)
    (t : ℝ) :
    duhamelTailTrajectory U₀ F uPlus t = U₀ t (uPlus - ∫ s in Set.Ioi t, U₀ (-s) (F s)) := by rfl

/-- For zero forcing, `duhamelTailTrajectory` reduces to the free orbit $t \mapsto U_0(t) u_+$. -/
@[simp]
theorem duhamelTailTrajectory_zero_forcing (U₀ : StronglyContinuousGroup X) (uPlus : X) (t : ℝ) :
    duhamelTailTrajectory U₀ 0 uPlus t = U₀ t uPlus := by simp [duhamelTailTrajectory_def]

/-- The interaction profile of `duhamelTailTrajectory U₀ F uPlus` at time $t$ is
$u_+ - \int_t^{+\infty} U_0(-s) F(s)\,ds$. -/
@[simp]
theorem interactionProfile_duhamelTailTrajectory (U₀ : StronglyContinuousGroup X) (F : ℝ → X)
    (uPlus : X) :
    interactionProfile U₀ (duhamelTailTrajectory U₀ F uPlus) =
      fun t ↦ uPlus - ∫ s in Set.Ioi t, U₀ (-s) (F s) := by
  ext t; rw [interactionProfile_apply, duhamelTailTrajectory_def, U₀.map_neg_apply_map_apply]

/-- Linear-in-time interaction-profile drift $U_0(-t) u(t) = u_0 + t v_0$ in expanded orbit form. -/
@[simp]
theorem interactionProfile_orbit_add_smul (U₀ : StronglyContinuousGroup X) (u₀ v₀ : X) :
    interactionProfile U₀ (fun s ↦ U₀ s u₀ + s • U₀ s v₀) = fun t ↦ u₀ + t • v₀ := by
  ext t
  rw [interactionProfile_apply, _root_.map_add, _root_.map_smul, U₀.map_neg_apply_map_apply,
    U₀.map_neg_apply_map_apply]

/-- Linear-in-time interaction-profile drift $U_0(-t) u(t) = u_0 + t v_0$ for the resonant
trajectory $t \mapsto U_0(t)(u_0 + t v_0)$ starting from an arbitrary initial state $u_0 \in X$. -/
theorem interactionProfile_resonantForcing (U₀ : StronglyContinuousGroup X) (u₀ v₀ : X) (t : ℝ) :
    interactionProfile U₀ (fun s ↦ U₀ s (u₀ + s • v₀)) t = u₀ + t • v₀ := by
  rw [interactionProfile_apply, U₀.map_neg_apply_map_apply]

/-- **Forward resonant non-scattering**: for any isometric group $U_0$, initial state $u_0 \in X$,
and nonzero vector $v_0 \ne 0$, the trajectory $u(t) = U_0(t)(u_0 + t v_0)$ fails to scatter at
$+\infty$ because its interaction profile $t \mapsto u_0 + t v_0$ drifts linearly in time. -/
theorem not_scattersAtTop_resonantForcing {U₀ : StronglyContinuousGroup X}
    (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖) (u₀ : X) {v₀ : X} (hv₀ : v₀ ≠ 0) :
    ¬ ScattersAtTop U₀ (fun t ↦ U₀ t (u₀ + t • v₀)) := by
  intro h
  obtain ⟨uPlus, hscat⟩ := scattersAtTop_iff.mp h
  have htend : Tendsto (fun t ↦ u₀ + t • v₀) atTop (𝓝 uPlus) :=
    ((scattersToAtTop_iff_tendsto_interactionProfile hiso _ uPlus).mp hscat).congr
      (interactionProfile_resonantForcing U₀ u₀ v₀)
  have hstep : Tendsto (fun _ : ℝ ↦ v₀) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun t : ℝ ↦ (u₀ + (t + 1) • v₀) - (u₀ + t • v₀)) atTop (𝓝 0) := by
      simpa only [sub_self, Function.comp_def, id_eq] using
        (htend.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).sub htend
    refine hdiff.congr fun t ↦ ?_
    rw [add_smul, one_smul]
    abel
  exact hv₀ (tendsto_nhds_unique tendsto_const_nhds hstep)

/-- **Backward resonant non-scattering**: for any isometric group $U_0$, initial state $u_0 \in X$,
and nonzero vector $v_0 \ne 0$, the trajectory $u(t) = U_0(t)(u_0 + t v_0)$ fails to scatter at
$-\infty$. -/
theorem not_scattersAtBot_resonantForcing {U₀ : StronglyContinuousGroup X}
    (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖) (u₀ : X) {v₀ : X} (hv₀ : v₀ ≠ 0) :
    ¬ ScattersAtBot U₀ (fun t ↦ U₀ t (u₀ + t • v₀)) := by
  intro h
  obtain ⟨uMinus, hscat⟩ := scattersAtBot_iff.mp h
  rw [scattersToAtBot_iff_reflect] at hscat
  have hiso_refl : ∀ t x, ‖U₀.reflect t x‖ = ‖x‖ := fun t x ↦ by
    rw [U₀.reflect_apply]; exact hiso (-t) x
  have hrew : (fun t ↦ U₀ (-t) (u₀ + (-t) • v₀)) =
      fun t ↦ U₀.reflect t (u₀ + t • (-v₀)) := by
    ext t; simp [U₀.reflect_apply]
  rw [hrew] at hscat
  exact not_scattersAtTop_resonantForcing hiso_refl u₀ (neg_ne_zero.mpr hv₀)
    hscat.scattersAtTop

/-- **Prescribed forward scattering of `duhamelTailTrajectory`**: when $U_0$ acts by isometries and
$s \mapsto U_0(-s) F(s)$ is Bochner-integrable on $(T, +\infty)$, `duhamelTailTrajectory U₀ F uPlus`
scatters forward to $u_+$. -/
theorem scattersToAtTop_duhamelTailTrajectory {U₀ : StronglyContinuousGroup X}
    (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖) {F : ℝ → X} {T : ℝ} (uPlus : X)
    (hF : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Ioi T) volume) :
    ScattersToAtTop U₀ (duhamelTailTrajectory U₀ F uPlus) uPlus := by
  rw [scattersToAtTop_iff_tendsto_interactionProfile hiso,
    interactionProfile_duhamelTailTrajectory]
  have htail : Tendsto (fun t ↦ ∫ s in Set.Ioi t, U₀ (-s) (F s)) atTop (𝓝 0) := by
    have hdiff : Tendsto
        (fun t ↦ (∫ s in Set.Ioi T, U₀ (-s) (F s)) - ∫ s in T..t, U₀ (-s) (F s)) atTop (𝓝 0) := by
      simpa only [sub_self, id_eq] using
        (tendsto_const_nhds (x := ∫ s in Set.Ioi T, U₀ (-s) (F s))).sub
          (intervalIntegral_tendsto_integral_Ioi T hF tendsto_id)
    refine hdiff.congr' ?_
    filter_upwards [eventually_ge_atTop T] with t ht
    rw [sub_eq_iff_eq_add',
      intervalIntegral.integral_interval_add_Ioi hF (hF.mono_set (Set.Ioi_subset_Ioi ht))]
  simpa only [sub_zero] using (tendsto_const_nhds (x := uPlus)).sub htail

/-- Under tail integrability on $(T, +\infty)$ and isometric $U_0$, the forward asymptotic
scattering state of `duhamelTailTrajectory U₀ F uPlus` equals $u_+$. -/
theorem scatteringStateAtTop_duhamelTailTrajectory {U₀ : StronglyContinuousGroup X}
    (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖) {F : ℝ → X} {T : ℝ} (uPlus : X)
    (hF : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Ioi T) volume) :
    scatteringStateAtTop U₀ (duhamelTailTrajectory U₀ F uPlus) = uPlus :=
  (scattersToAtTop_duhamelTailTrajectory hiso uPlus hF).scatteringStateAtTop_eq hiso

section CompleteSpace

variable [CompleteSpace X]

/-- Retarded improper-integral representation of `duhamelTailTrajectory`: when
$s \mapsto U_0(-s) F(s)$ is Bochner-integrable on $(T, +\infty)$, every $t \ge T$ satisfies
$u(t) = U_0(t) u_+ - \int_t^{+\infty} U_0(t - s) F(s)\,ds$. -/
theorem duhamelTailTrajectory_eq_orbit_sub_integral_Ioi {U₀ : StronglyContinuousGroup X}
    {F : ℝ → X} {uPlus : X} {T t : ℝ}
    (hF : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Ioi T) volume) (ht : T ≤ t) :
    duhamelTailTrajectory U₀ F uPlus t = U₀ t uPlus - ∫ s in Set.Ioi t, U₀ (t - s) (F s) := by
  rw [duhamelTailTrajectory_def, _root_.map_sub,
    setIntegral_group_sub_eq U₀ (hF.mono_set (Set.Ioi_subset_Ioi ht)) t]

/-- **Quantitative tail rate for `duhamelTailTrajectory`**: when $U_0$ acts by isometries and
$s \mapsto U_0(-s) F(s)$ is Bochner-integrable on $(T, +\infty)$, every $t \ge T$ obeys
$\lVert u(t) - U_0(t) u_+ \rVert \le \int_t^{+\infty} \lVert F(s) \rVert\,ds$. -/
theorem norm_duhamelTailTrajectory_sub_orbit_le {U₀ : StronglyContinuousGroup X}
    (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖) {F : ℝ → X} {uPlus : X} {T t : ℝ}
    (hF : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Ioi T) volume) (ht : T ≤ t) :
    ‖duhamelTailTrajectory U₀ F uPlus t - U₀ t uPlus‖ ≤ ∫ s in Set.Ioi t, ‖F s‖ := by
  rw [duhamelTailTrajectory_eq_orbit_sub_integral_Ioi hF ht, sub_sub_cancel_left, norm_neg]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [show (fun s ↦ ‖U₀ (t - s) (F s)‖) = fun s ↦ ‖F s‖ from funext fun s ↦ hiso (t - s) (F s)]

/-- **Finite-time Duhamel evolution of `duhamelTailTrajectory`**: when $s \mapsto U_0(-s) F(s)$ is
Bochner-integrable on $(T, +\infty)$, all times $t_1, t_2 \ge T$ satisfy
$u(t_2) = U_0(t_2 - t_1) u(t_1) + \int_{t_1}^{t_2} U_0(t_2 - s) F(s)\,ds$. -/
theorem duhamelTailTrajectory_eq_add_intervalIntegral {U₀ : StronglyContinuousGroup X}
    {F : ℝ → X} (uPlus : X) {T t₁ t₂ : ℝ}
    (hF : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Ioi T) volume)
    (ht₁ : T ≤ t₁) (ht₂ : T ≤ t₂) :
    duhamelTailTrajectory U₀ F uPlus t₂ =
      U₀ (t₂ - t₁) (duhamelTailTrajectory U₀ F uPlus t₁) +
        ∫ s in t₁..t₂, U₀ (t₂ - s) (F s) := by
  have hF₁ := hF.mono_set (Set.Ioi_subset_Ioi ht₁)
  have hF₂ := hF.mono_set (Set.Ioi_subset_Ioi ht₂)
  have hint : IntervalIntegrable (fun s ↦ U₀ (-s) (F s)) volume t₁ t₂ :=
    ⟨hF₁.mono_set Set.Ioc_subset_Ioi_self, hF₂.mono_set Set.Ioc_subset_Ioi_self⟩
  have hv : uPlus - (∫ s in Set.Ioi t₂, U₀ (-s) (F s)) =
      (uPlus - ∫ s in Set.Ioi t₁, U₀ (-s) (F s)) + ∫ s in t₁..t₂, U₀ (-s) (F s) := by
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' hF₁ hF₂]; abel
  rw [duhamelTailTrajectory_def U₀ F uPlus t₂, hv, _root_.map_add,
    ← intervalIntegral_group_sub_eq U₀ hint t₂, duhamelTailTrajectory_def U₀ F uPlus t₁,
    ← U₀.map_add_apply, show t₂ - t₁ + t₁ = t₂ by ring]

/-- **Global Duhamel solution with prescribed scattering state**: if $s \mapsto U_0(-s) F(s)$ is
Bochner-integrable on $(a, +\infty)$ for every $a \in \mathbb{R}$, then
`duhamelTailTrajectory U₀ F uPlus` satisfies the Duhamel equation on all of $\mathbb{R}$ at every
anchor $t_0$. -/
theorem satisfiesDuhamel_duhamelTailTrajectory {U₀ : StronglyContinuousGroup X} {F : ℝ → X}
    (uPlus : X) (t₀ : ℝ)
    (hF : ∀ a : ℝ, IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Ioi a) volume) :
    SatisfiesDuhamel U₀ F t₀ (duhamelTailTrajectory U₀ F uPlus) :=
  satisfiesDuhamel_iff.mpr fun t ↦
    ⟨⟨(hF t₀).mono_set Set.Ioc_subset_Ioi_self, (hF t).mono_set Set.Ioc_subset_Ioi_self⟩,
      duhamelTailTrajectory_eq_add_intervalIntegral uPlus (hF (min t₀ t))
        (min_le_left t₀ t) (min_le_right t₀ t)⟩

/-- **Unique inverse Duhamel wave-profile representation**: when $U_0$ acts by isometries and
$s \mapsto U_0(-s) F(s)$ is Bochner-integrable on every $(a, +\infty)$, any Duhamel solution $u$
that scatters forward to $u_+$ equals `duhamelTailTrajectory U₀ F uPlus`. -/
theorem SatisfiesDuhamel.eq_duhamelTailTrajectory_of_scattersToAtTop
    {U₀ : StronglyContinuousGroup X} (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖) {F : ℝ → X} {t₀ : ℝ}
    {u : ℝ → X} {uPlus : X} (hu : SatisfiesDuhamel U₀ F t₀ u)
    (hF : ∀ a : ℝ, IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Ioi a) volume)
    (hu_scat : ScattersToAtTop U₀ u uPlus) :
    u = duhamelTailTrajectory U₀ F uPlus :=
  hu.eq_of_scattersToAtTop hiso (satisfiesDuhamel_duhamelTailTrajectory uPlus t₀ hF) hu_scat
    (scattersToAtTop_duhamelTailTrajectory hiso uPlus (hF t₀))

/-- **Secular resonant Duhamel trajectory**: on a Banach space $X$, for any initial state
$u_0 \in X$ and forcing vector $v_0 \in X$, the persistent co-moving forcing $F(s) = U_0(s) v_0$
drives the exact Duhamel solution $u(t) = U_0(t)(u_0 + t v_0)$ anchored at $t_0 = 0$. -/
theorem satisfiesDuhamel_resonantForcing (U₀ : StronglyContinuousGroup X) (u₀ v₀ : X) :
    SatisfiesDuhamel U₀ (fun s ↦ U₀ s v₀) 0 (fun t ↦ U₀ t (u₀ + t • v₀)) :=
  satisfiesDuhamel_iff.mpr fun t ↦ by
    refine ⟨by simpa only [U₀.map_neg_apply_map_apply] using
        intervalIntegrable_const (μ := volume) (c := v₀), ?_⟩
    have hconst : (∫ s in (0 : ℝ)..t, U₀ (t - s) (U₀ s v₀)) = t • U₀ t v₀ := by
      rw [intervalIntegral.integral_congr fun s _ ↦ by rw [← U₀.map_add_apply, sub_add_cancel],
        intervalIntegral.integral_const, sub_zero]
    rw [zero_smul, add_zero, U₀.map_zero_apply, sub_zero, hconst, _root_.map_add, _root_.map_smul]

/-- Every Duhamel solution $u$ on a Banach space $X$ driven by the persistent co-moving forcing
$F(s) = U_0(s) v_0$ anchored at $0$ has the explicit secular form $u(t) = U_0(t)(u(0) + t v_0)$. -/
theorem SatisfiesDuhamel.eq_resonantForcing {U₀ : StronglyContinuousGroup X} {v₀ : X} {u : ℝ → X}
    (hu : SatisfiesDuhamel U₀ (fun s ↦ U₀ s v₀) 0 u) (t : ℝ) :
    u t = U₀ t (u 0 + t • v₀) := by
  have hv := hu.interactionProfile_eq t
  rw [interactionProfile_apply, interactionProfile_apply, neg_zero, U₀.map_zero_apply,
    intervalIntegral.integral_congr fun s _ ↦ U₀.map_neg_apply_map_apply s v₀,
    intervalIntegral.integral_const, sub_zero] at hv
  calc u t = U₀ t (U₀ (-t) (u t)) := (U₀.map_apply_map_neg_apply t (u t)).symm
    _ = U₀ t (u 0 + t • v₀) := by rw [hv]

/-- On a Banach space $X$ with isometric $U_0$, **every** Duhamel solution $u$ driven by persistent
resonant forcing $F(s) = U_0(s) v_0$ with $v_0 \ne 0$ at any anchor $t_0 \in \mathbb{R}$ fails to
scatter forward at $+\infty$. -/
theorem SatisfiesDuhamel.not_scattersAtTop_of_resonantForcing {U₀ : StronglyContinuousGroup X}
    (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖) {v₀ : X} (hv₀ : v₀ ≠ 0) {t₀ : ℝ} {u : ℝ → X}
    (hu : SatisfiesDuhamel U₀ (fun s ↦ U₀ s v₀) t₀ u) :
    ¬ ScattersAtTop U₀ u := by
  have hu_eq : u = fun t ↦ U₀ t ((U₀ (-t₀) (u t₀) - t₀ • v₀) + t • v₀) := by
    funext t
    have hv := hu.interactionProfile_eq t
    rw [interactionProfile_apply, interactionProfile_apply,
      intervalIntegral.integral_congr fun s _ ↦ U₀.map_neg_apply_map_apply s v₀,
      intervalIntegral.integral_const, sub_smul] at hv
    have harg : U₀ (-t₀) (u t₀) + (t • v₀ - t₀ • v₀) =
        (U₀ (-t₀) (u t₀) - t₀ • v₀) + t • v₀ := by abel
    calc u t = U₀ t (U₀ (-t) (u t)) := (U₀.map_apply_map_neg_apply t (u t)).symm
      _ = U₀ t ((U₀ (-t₀) (u t₀) - t₀ • v₀) + t • v₀) := by rw [hv, harg]
  rw [hu_eq]
  exact not_scattersAtTop_resonantForcing hiso (U₀ (-t₀) (u t₀) - t₀ • v₀) hv₀

/-- On a Banach space $X$ with isometric $U_0$, **every** Duhamel solution $u$ driven by persistent
resonant forcing $F(s) = U_0(s) v_0$ with $v_0 \ne 0$ at any anchor $t_0 \in \mathbb{R}$ fails to
scatter backward at $-\infty$. -/
theorem SatisfiesDuhamel.not_scattersAtBot_of_resonantForcing {U₀ : StronglyContinuousGroup X}
    (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖) {v₀ : X} (hv₀ : v₀ ≠ 0) {t₀ : ℝ} {u : ℝ → X}
    (hu : SatisfiesDuhamel U₀ (fun s ↦ U₀ s v₀) t₀ u) :
    ¬ ScattersAtBot U₀ u := by
  have hu_eq : u = fun t ↦ U₀ t ((U₀ (-t₀) (u t₀) - t₀ • v₀) + t • v₀) := by
    funext t
    have hv := hu.interactionProfile_eq t
    rw [interactionProfile_apply, interactionProfile_apply,
      intervalIntegral.integral_congr fun s _ ↦ U₀.map_neg_apply_map_apply s v₀,
      intervalIntegral.integral_const, sub_smul] at hv
    have harg : U₀ (-t₀) (u t₀) + (t • v₀ - t₀ • v₀) =
        (U₀ (-t₀) (u t₀) - t₀ • v₀) + t • v₀ := by abel
    calc u t = U₀ t (U₀ (-t) (u t)) := (U₀.map_apply_map_neg_apply t (u t)).symm
      _ = U₀ t ((U₀ (-t₀) (u t₀) - t₀ • v₀) + t • v₀) := by rw [hv, harg]
  rw [hu_eq]
  exact not_scattersAtBot_resonantForcing hiso (U₀ (-t₀) (u t₀) - t₀ • v₀) hv₀

/-- On every nontrivial Banach space $X$ and isometric strongly continuous group $U_0$, there exists
an inhomogeneous Duhamel solution anchored at $0$ that fails to scatter both forward at $+\infty$
and backward at $-\infty$. -/
theorem exists_satisfiesDuhamel_not_scattersAtTop [Nontrivial X] {U₀ : StronglyContinuousGroup X}
    (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖) :
    ∃ F u : ℝ → X, SatisfiesDuhamel U₀ F 0 u ∧ ¬ ScattersAtTop U₀ u ∧ ¬ ScattersAtBot U₀ u := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : X)
  exact ⟨fun s ↦ U₀ s v₀, fun t ↦ U₀ t (0 + t • v₀), satisfiesDuhamel_resonantForcing U₀ 0 v₀,
    not_scattersAtTop_resonantForcing hiso 0 hv₀, not_scattersAtBot_resonantForcing hiso 0 hv₀⟩

/-- Concrete unconditional positive witness on the nontrivial Hilbert space $\mathbb{C}$:
`duhamelTailTrajectory` driven by the Cauchy-decaying forcing
$F(s) = (1 + s^2)^{-1} e^{i s}$ scatters forward to $1 \in \mathbb{C}$ under `unitPhaseGroup`. -/
theorem scattersToAtTop_unitPhaseGroup_cauchyForcing :
    SatisfiesDuhamel unitPhaseGroup
        (fun s ↦ (1 + s ^ 2)⁻¹ • unitPhaseGroup s (1 : ℂ)) 0
        (duhamelTailTrajectory unitPhaseGroup
          (fun s ↦ (1 + s ^ 2)⁻¹ • unitPhaseGroup s (1 : ℂ)) (1 : ℂ)) ∧
      ScattersToAtTop unitPhaseGroup
        (duhamelTailTrajectory unitPhaseGroup
          (fun s ↦ (1 + s ^ 2)⁻¹ • unitPhaseGroup s (1 : ℂ)) (1 : ℂ)) (1 : ℂ) := by
  have hint : Integrable
      (fun s : ℝ ↦ unitPhaseGroup (-s) ((1 + s ^ 2)⁻¹ • unitPhaseGroup s (1 : ℂ))) volume := by
    simpa only [_root_.map_smul, unitPhaseGroup.map_neg_apply_map_apply] using
      integrable_inv_one_add_sq.smul_const (1 : ℂ)
  exact ⟨satisfiesDuhamel_duhamelTailTrajectory (1 : ℂ) 0 (fun _ ↦ hint.integrableOn),
    scattersToAtTop_duhamelTailTrajectory (T := 0) isUnitary_unitPhaseGroup.norm_map (1 : ℂ)
      hint.integrableOn⟩

/-- Concrete unconditional forward non-scattering witness on the nontrivial Hilbert space
$\mathbb{C}$: for every initial state $u_0 \in \mathbb{C}$, resonant forcing $F(s) = e^{i s}$ drives
a Duhamel solution $t \mapsto e^{i t}(u_0 + t)$ for `unitPhaseGroup` that does not scatter at
$+\infty$. -/
theorem not_scattersAtTop_unitPhaseGroup_resonant (u₀ : ℂ) :
    SatisfiesDuhamel unitPhaseGroup (fun s ↦ unitPhaseGroup s (1 : ℂ)) 0
        (fun t ↦ unitPhaseGroup t (u₀ + t • (1 : ℂ))) ∧
      ¬ ScattersAtTop unitPhaseGroup (fun t ↦ unitPhaseGroup t (u₀ + t • (1 : ℂ))) :=
  ⟨satisfiesDuhamel_resonantForcing unitPhaseGroup u₀ (1 : ℂ),
    not_scattersAtTop_resonantForcing isUnitary_unitPhaseGroup.norm_map u₀ one_ne_zero⟩

/-- Concrete unconditional backward non-scattering witness on the nontrivial Hilbert space
$\mathbb{C}$: for every initial state $u_0 \in \mathbb{C}$, resonant forcing $F(s) = e^{i s}$ drives
a Duhamel solution $t \mapsto e^{i t}(u_0 + t)$ for `unitPhaseGroup` that does not scatter at
$-\infty$. -/
theorem not_scattersAtBot_unitPhaseGroup_resonant (u₀ : ℂ) :
    SatisfiesDuhamel unitPhaseGroup (fun s ↦ unitPhaseGroup s (1 : ℂ)) 0
        (fun t ↦ unitPhaseGroup t (u₀ + t • (1 : ℂ))) ∧
      ¬ ScattersAtBot unitPhaseGroup (fun t ↦ unitPhaseGroup t (u₀ + t • (1 : ℂ))) :=
  ⟨satisfiesDuhamel_resonantForcing unitPhaseGroup u₀ (1 : ℂ),
    not_scattersAtBot_resonantForcing isUnitary_unitPhaseGroup.norm_map u₀ one_ne_zero⟩

end CompleteSpace

end DuhamelTailWaveProfile

end Semigroups.StronglyContinuousGroup

end
