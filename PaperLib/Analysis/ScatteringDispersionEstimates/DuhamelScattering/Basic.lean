module

public import PaperLib.Analysis.ScatteringDispersionEstimates.DuhamelScattering.Defs

/-!
# Interaction-Profile Calculus, Isometric Scattering States, and $L^1$ Duhamel Scattering

This module develops interaction-profile calculus, isometric asymptotic scattering states, and
improper $L^1$-in-time Duhamel scattering theory for strongly continuous groups
(`StronglyContinuousGroup`).

On any Banach space, pulling the group $U_0(t)$ out of retarded Bochner integrals converts the
Duhamel equation into the additive interaction-profile identity
$v(t) = v(t_0) + \int_{t_0}^t U_0(-s) F(s)\,ds$, yielding unconditional basepoint re-anchoring.
When $U_0$ acts by isometries, forward and backward scattering are equivalent to norm convergence
of $v(t) = U_0(-t) u(t)$ toward unique asymptotic states `scatteringStateAtTop` and
`scatteringStateAtBot`, and two Duhamel solutions with the same forcing and forward asymptotic
state coincide identically. Under improper Bochner integrability of $s \mapsto U_0(-s) F(s)$ on
$(t_0, +\infty)$, $(-\infty, t_0]$, or $(-\infty, t_0)$, every Duhamel solution scatters with exact
tail representations, quantitative $L^1$ tail bounds, and the two-sided transition identity
$u_+ - u_- = \int_{\mathbb{R}} U_0(-s) F(s)\,ds$.

## Main declarations

* `StronglyContinuousGroup.intervalIntegral_group_sub_eq`,
  `StronglyContinuousGroup.setIntegral_group_sub_eq`,
  `StronglyContinuousGroup.SatisfiesDuhamel.interactionProfile_eq`,
  `StronglyContinuousGroup.satisfiesDuhamel_iff_interactionProfile_eq`,
  `StronglyContinuousGroup.SatisfiesDuhamel.reanchor`: interaction-profile calculus and basepoint
  re-anchoring on Banach spaces.
* `StronglyContinuousGroup.norm_sub_orbit_eq_norm_interactionProfile_sub`,
  `StronglyContinuousGroup.scattersToAtTop_iff_tendsto_interactionProfile`,
  `StronglyContinuousGroup.scattersToAtBot_iff_tendsto_interactionProfile`,
  `StronglyContinuousGroup.scatteringStateAtTop`, `StronglyContinuousGroup.scatteringStateAtBot`,
  `StronglyContinuousGroup.SatisfiesDuhamel.eq_of_scattersToAtTop`: isometric interaction-profile
  convergence equivalence, asymptotic scattering states, and uniqueness of Duhamel trajectories.
* `StronglyContinuousGroup.SatisfiesDuhamel.scattersToAtTop_of_integrableOn`,
  `StronglyContinuousGroup.SatisfiesDuhamel.norm_sub_orbit_scatteringStateAtTop_le`,
  `StronglyContinuousGroup.SatisfiesDuhamel.scattersToAtBot_of_integrableOn`,
  `StronglyContinuousGroup.SatisfiesDuhamel.scattersToAtBot_of_integrableOn_Iio`,
  `StronglyContinuousGroup.SatisfiesDuhamel.eq_orbit_add_integral_Iio`,
  `StronglyContinuousGroup.SatisfiesDuhamel.norm_sub_orbit_scatteringStateAtBot_le`,
  `StronglyContinuousGroup.SatisfiesDuhamel.scatteringStateAtTop_sub_scatteringStateAtBot`:
  improper $L^1$-in-time forward and backward Duhamel scattering, tail representations,
  quantitative tail rates, and the two-sided asymptotic transition identity.
-/

@[expose] public section

open Filter MeasureTheory Topology

namespace TauCeti.Semigroups.StronglyContinuousGroup

/-! ### Interaction-profile equivalence, re-anchoring, and $L^1$-in-time Duhamel scattering -/

section CompleteNormedSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Pulling $U_0(t)$ out of a retarded Duhamel interval integral:
$\int_a^b U_0(t - s) F(s)\,ds = U_0(t) \int_a^b U_0(-s) F(s)\,ds$. -/
theorem intervalIntegral_group_sub_eq (U₀ : StronglyContinuousGroup X) {F : ℝ → X} {a b : ℝ}
    (hF : IntervalIntegrable (fun s ↦ U₀ (-s) (F s)) volume a b) (t : ℝ) :
    ∫ s in a..b, U₀ (t - s) (F s) = U₀ t (∫ s in a..b, U₀ (-s) (F s)) := by
  rw [intervalIntegral.integral_congr fun s _ ↦ by rw [sub_eq_add_neg, U₀.map_add_apply],
    (U₀ t).intervalIntegral_comp_comm hF]

/-- Pulling $U_0(t)$ out of an improper set integral:
$\int_S U_0(t - s) F(s)\,ds = U_0(t) \int_S U_0(-s) F(s)\,ds$. -/
theorem setIntegral_group_sub_eq (U₀ : StronglyContinuousGroup X) {F : ℝ → X} {S : Set ℝ}
    (hF : IntegrableOn (fun s ↦ U₀ (-s) (F s)) S volume) (t : ℝ) :
    ∫ s in S, U₀ (t - s) (F s) = U₀ t (∫ s in S, U₀ (-s) (F s)) := by
  have hfun : (fun s ↦ U₀ (t - s) (F s)) = fun s ↦ U₀ t (U₀ (-s) (F s)) :=
    funext fun s ↦ by rw [sub_eq_add_neg, U₀.map_add_apply]
  rw [hfun, (U₀ t).integral_comp_comm hF]

/-- **Interaction-profile identity**: on a Banach space, any Duhamel solution $u$ satisfies
$v(t) = v(t_0) + \int_{t_0}^t U_0(-s) F(s)\,ds$ where $v(t) = U_0(-t) u(t)$. -/
theorem SatisfiesDuhamel.interactionProfile_eq {U₀ : StronglyContinuousGroup X} {F : ℝ → X}
    {t₀ : ℝ} {u : ℝ → X} (hu : SatisfiesDuhamel U₀ F t₀ u) (t : ℝ) :
    interactionProfile U₀ u t =
      interactionProfile U₀ u t₀ + ∫ s in t₀..t, U₀ (-s) (F s) := by
  rw [interactionProfile_apply, hu.eq_add_intervalIntegral t,
    intervalIntegral_group_sub_eq U₀ (hu.intervalIntegrable t) t, _root_.map_add,
    U₀.map_neg_apply_map_apply, ← U₀.map_add_apply, show -t + (t - t₀) = -t₀ by ring,
    ← interactionProfile_apply]

/-- Characterization of `SatisfiesDuhamel` via the additive interaction-profile integral equation
on a Banach space. -/
theorem satisfiesDuhamel_iff_interactionProfile_eq (U₀ : StronglyContinuousGroup X) (F : ℝ → X)
    (t₀ : ℝ) (u : ℝ → X) :
    SatisfiesDuhamel U₀ F t₀ u ↔
      ∀ t : ℝ, IntervalIntegrable (fun s ↦ U₀ (-s) (F s)) volume t₀ t ∧
        interactionProfile U₀ u t =
          interactionProfile U₀ u t₀ + ∫ s in t₀..t, U₀ (-s) (F s) := by
  refine ⟨fun hu t ↦ ⟨hu.intervalIntegrable t, hu.interactionProfile_eq t⟩,
    fun h ↦ satisfiesDuhamel_iff.mpr fun t ↦ ?_⟩
  obtain ⟨hint, hv⟩ := h t
  refine ⟨hint, ?_⟩
  calc u t = U₀ t (interactionProfile U₀ u t) := by
          rw [interactionProfile_apply, U₀.map_apply_map_neg_apply]
    _ = U₀ t (interactionProfile U₀ u t₀) + U₀ t (∫ s in t₀..t, U₀ (-s) (F s)) := by
          rw [hv, _root_.map_add]
    _ = U₀ (t - t₀) (u t₀) + ∫ s in t₀..t, U₀ (t - s) (F s) := by
          rw [interactionProfile_apply, ← U₀.map_add_apply, ← sub_eq_add_neg,
            ← intervalIntegral_group_sub_eq U₀ hint t]

/-- **Basepoint re-anchoring**: on a Banach space, if $u$ satisfies the Duhamel equation anchored at
$t_0$, then $u$ satisfies the Duhamel equation with the same forcing $F$ anchored at *every*
$t_1 \in \mathbb{R}$. -/
theorem SatisfiesDuhamel.reanchor {U₀ : StronglyContinuousGroup X} {F : ℝ → X} {t₀ : ℝ}
    {u : ℝ → X} (hu : SatisfiesDuhamel U₀ F t₀ u) (t₁ : ℝ) :
    SatisfiesDuhamel U₀ F t₁ u := by
  rw [satisfiesDuhamel_iff_interactionProfile_eq]
  intro t
  have hint₁ := (hu.intervalIntegrable t₁).symm.trans (hu.intervalIntegrable t)
  refine ⟨hint₁, ?_⟩
  rw [hu.interactionProfile_eq t, hu.interactionProfile_eq t₁,
    ← intervalIntegral.integral_add_adjacent_intervals (hu.intervalIntegrable t₁) hint₁, add_assoc]

end CompleteNormedSpace

/-! ### Isometric scattering profiles and asymptotic scattering states -/

section IsometricScattering

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- When $U_0$ acts by isometries, the physical-space distance to the free orbit $U_0(t) u_+$ equals
the interaction-frame distance $\lVert v(t) - u_+ \rVert$ at every time $t$. -/
theorem norm_sub_orbit_eq_norm_interactionProfile_sub {U₀ : StronglyContinuousGroup X}
    (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖) (u : ℝ → X) (uPlus : X) (t : ℝ) :
    ‖u t - U₀ t uPlus‖ = ‖interactionProfile U₀ u t - uPlus‖ := by
  rw [← hiso (-t) (u t - U₀ t uPlus), _root_.map_sub, U₀.map_neg_apply_map_apply,
    interactionProfile_apply]

/-- **Interaction-profile forward scattering equivalence**: for an isometric group $U_0$,
$u$ scatters forward to $u_+$ if and only if its interaction profile $t \mapsto U_0(-t) u(t)$
converges to $u_+$ in norm as $t \to +\infty$. -/
theorem scattersToAtTop_iff_tendsto_interactionProfile {U₀ : StronglyContinuousGroup X}
    (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖) (u : ℝ → X) (uPlus : X) :
    ScattersToAtTop U₀ u uPlus ↔ Tendsto (interactionProfile U₀ u) atTop (𝓝 uPlus) := by
  rw [scattersToAtTop_iff]
  conv_rhs => rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_congr fun t ↦ norm_sub_orbit_eq_norm_interactionProfile_sub hiso u uPlus t

/-- **Interaction-profile backward scattering equivalence**: for an isometric group $U_0$,
$u$ scatters backward to $u_-$ if and only if its interaction profile $t \mapsto U_0(-t) u(t)$
converges to $u_-$ in norm as $t \to -\infty$. -/
theorem scattersToAtBot_iff_tendsto_interactionProfile {U₀ : StronglyContinuousGroup X}
    (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖) (u : ℝ → X) (uMinus : X) :
    ScattersToAtBot U₀ u uMinus ↔ Tendsto (interactionProfile U₀ u) atBot (𝓝 uMinus) := by
  rw [scattersToAtBot_iff]
  conv_rhs => rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_congr fun t ↦ norm_sub_orbit_eq_norm_interactionProfile_sub hiso u uMinus t

/-- Uniqueness of the forward asymptotic scattering state for an isometric group $U_0$. -/
theorem ScattersToAtTop.eq {U₀ : StronglyContinuousGroup X} (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖)
    {u : ℝ → X} {u₁ u₂ : X} (h₁ : ScattersToAtTop U₀ u u₁) (h₂ : ScattersToAtTop U₀ u u₂) :
    u₁ = u₂ :=
  tendsto_nhds_unique ((scattersToAtTop_iff_tendsto_interactionProfile hiso u u₁).mp h₁)
    ((scattersToAtTop_iff_tendsto_interactionProfile hiso u u₂).mp h₂)

/-- Uniqueness of the backward asymptotic scattering state for an isometric group $U_0$. -/
theorem ScattersToAtBot.eq {U₀ : StronglyContinuousGroup X} (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖)
    {u : ℝ → X} {u₁ u₂ : X} (h₁ : ScattersToAtBot U₀ u u₁) (h₂ : ScattersToAtBot U₀ u u₂) :
    u₁ = u₂ :=
  tendsto_nhds_unique ((scattersToAtBot_iff_tendsto_interactionProfile hiso u u₁).mp h₁)
    ((scattersToAtBot_iff_tendsto_interactionProfile hiso u u₂).mp h₂)

/-- The **forward asymptotic scattering state** $u_+ = \lim_{t \to +\infty} U_0(-t) u(t)$, totalized
via `Filter.limUnder`. -/
noncomputable def scatteringStateAtTop (U₀ : StronglyContinuousGroup X) (u : ℝ → X) : X :=
  limUnder atTop (interactionProfile U₀ u)

/-- The **backward asymptotic scattering state** $u_- = \lim_{t \to -\infty} U_0(-t) u(t)$,
totalized via `Filter.limUnder`. -/
noncomputable def scatteringStateAtBot (U₀ : StronglyContinuousGroup X) (u : ℝ → X) : X :=
  limUnder atBot (interactionProfile U₀ u)

/-- Definitional unfolding of `scatteringStateAtTop`. -/
theorem scatteringStateAtTop_def (U₀ : StronglyContinuousGroup X) (u : ℝ → X) :
    scatteringStateAtTop U₀ u = limUnder atTop (interactionProfile U₀ u) := rfl

/-- Definitional unfolding of `scatteringStateAtBot`. -/
theorem scatteringStateAtBot_def (U₀ : StronglyContinuousGroup X) (u : ℝ → X) :
    scatteringStateAtBot U₀ u = limUnder atBot (interactionProfile U₀ u) := rfl

/-- The forward asymptotic scattering state of a free orbit $t \mapsto U_0(t) x$ is $x$. -/
@[simp]
theorem scatteringStateAtTop_orbit (U₀ : StronglyContinuousGroup X) (x : X) :
    scatteringStateAtTop U₀ (fun t ↦ U₀ t x) = x := by
  rw [scatteringStateAtTop_def, interactionProfile_orbit]; exact tendsto_const_nhds.limUnder_eq

/-- The backward asymptotic scattering state of a free orbit $t \mapsto U_0(t) x$ is $x$. -/
@[simp]
theorem scatteringStateAtBot_orbit (U₀ : StronglyContinuousGroup X) (x : X) :
    scatteringStateAtBot U₀ (fun t ↦ U₀ t x) = x := by
  rw [scatteringStateAtBot_def, interactionProfile_orbit]; exact tendsto_const_nhds.limUnder_eq

/-- If $u$ scatters at $+\infty$ under an isometric group $U_0$, then $u$ scatters forward to
`scatteringStateAtTop U₀ u`. -/
theorem ScattersAtTop.scattersToAtTop {U₀ : StronglyContinuousGroup X}
    (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖) {u : ℝ → X} (hu : ScattersAtTop U₀ u) :
    ScattersToAtTop U₀ u (scatteringStateAtTop U₀ u) := by
  obtain ⟨uPlus, h⟩ := scattersAtTop_iff.mp hu
  exact (scattersToAtTop_iff_tendsto_interactionProfile hiso u _).mpr
    (tendsto_nhds_limUnder ⟨uPlus,
      (scattersToAtTop_iff_tendsto_interactionProfile hiso u uPlus).mp h⟩)

/-- Identification of `scatteringStateAtTop U₀ u` from an explicit forward scattering proof. -/
theorem ScattersToAtTop.scatteringStateAtTop_eq {U₀ : StronglyContinuousGroup X}
    (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖) {u : ℝ → X} {uPlus : X} (hu : ScattersToAtTop U₀ u uPlus) :
    scatteringStateAtTop U₀ u = uPlus :=
  ((scattersToAtTop_iff_tendsto_interactionProfile hiso u uPlus).mp hu).limUnder_eq

/-- If $u$ scatters at $-\infty$ under an isometric group $U_0$, then $u$ scatters backward to
`scatteringStateAtBot U₀ u`. -/
theorem ScattersAtBot.scattersToAtBot {U₀ : StronglyContinuousGroup X}
    (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖) {u : ℝ → X} (hu : ScattersAtBot U₀ u) :
    ScattersToAtBot U₀ u (scatteringStateAtBot U₀ u) := by
  obtain ⟨uMinus, h⟩ := scattersAtBot_iff.mp hu
  exact (scattersToAtBot_iff_tendsto_interactionProfile hiso u _).mpr
    (tendsto_nhds_limUnder ⟨uMinus,
      (scattersToAtBot_iff_tendsto_interactionProfile hiso u uMinus).mp h⟩)

/-- Identification of `scatteringStateAtBot U₀ u` from an explicit backward scattering proof. -/
theorem ScattersToAtBot.scatteringStateAtBot_eq {U₀ : StronglyContinuousGroup X}
    (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖) {u : ℝ → X} {uMinus : X} (hu : ScattersToAtBot U₀ u uMinus) :
    scatteringStateAtBot U₀ u = uMinus :=
  ((scattersToAtBot_iff_tendsto_interactionProfile hiso u uMinus).mp hu).limUnder_eq

/-- **Asymptotic uniqueness of Duhamel solutions**: for an isometric group $U_0$, two Duhamel
solutions driven by the same forcing $F$ (anchored at $t_0$) that scatter forward to the same
asymptotic state $u_+$ coincide identically on $\mathbb{R}$. -/
theorem SatisfiesDuhamel.eq_of_scattersToAtTop {U₀ : StronglyContinuousGroup X}
    (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖) {F : ℝ → X} {t₀ : ℝ} {u v : ℝ → X} {uPlus : X}
    (hu : SatisfiesDuhamel U₀ F t₀ u) (hv : SatisfiesDuhamel U₀ F t₀ v)
    (hu_scat : ScattersToAtTop U₀ u uPlus) (hv_scat : ScattersToAtTop U₀ v uPlus) :
    u = v := by
  have hdiff (t : ℝ) : u t - v t = U₀ (t - t₀) (u t₀ - v t₀) := by
    rw [hu.eq_add_intervalIntegral t, hv.eq_add_intervalIntegral t, (U₀ (t - t₀)).map_sub]; abel
  have hnorm_le (t : ℝ) : ‖u t₀ - v t₀‖ ≤ ‖u t - U₀ t uPlus‖ + ‖v t - U₀ t uPlus‖ := by
    calc ‖u t₀ - v t₀‖ = ‖U₀ (t - t₀) (u t₀ - v t₀)‖ := (hiso (t - t₀) _).symm
      _ = ‖(u t - U₀ t uPlus) - (v t - U₀ t uPlus)‖ := by rw [← hdiff t]; congr 1; abel
      _ ≤ ‖u t - U₀ t uPlus‖ + ‖v t - U₀ t uPlus‖ := norm_sub_le _ _
  have hsum : Tendsto (fun t ↦ ‖u t - U₀ t uPlus‖ + ‖v t - U₀ t uPlus‖) atTop (𝓝 0) := by
    simpa only [add_zero] using
      Filter.Tendsto.add (scattersToAtTop_iff.mp hu_scat) (scattersToAtTop_iff.mp hv_scat)
  have hzero : u t₀ - v t₀ = 0 := norm_eq_zero.mp
    (tendsto_nhds_unique tendsto_const_nhds (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le hsum))
  ext t
  exact sub_eq_zero.mp (by rw [hdiff t, hzero, _root_.map_zero])

end IsometricScattering

/-! #### Improper $L^1$-in-time Duhamel scattering -/

section ImproperL1Scattering

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {U₀ : StronglyContinuousGroup X}

/-- **$L^1$-in-time forward Duhamel scattering**: on a Banach space with isometric $U_0$, if $u$
satisfies the Duhamel equation anchored at $t_0$ and $s \mapsto U_0(-s) F(s)$ is Bochner-integrable
on $(t_0, +\infty)$, then $u$ scatters forward to
$u_+ = U_0(-t_0) u(t_0) + \int_{t_0}^{+\infty} U_0(-s) F(s)\,ds$. -/
theorem SatisfiesDuhamel.scattersToAtTop_of_integrableOn (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖)
    {F : ℝ → X} {t₀ : ℝ} {u : ℝ → X} (hu : SatisfiesDuhamel U₀ F t₀ u)
    (hF : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Ioi t₀) volume) :
    ScattersToAtTop U₀ u (interactionProfile U₀ u t₀ + ∫ s in Set.Ioi t₀, U₀ (-s) (F s)) := by
  rw [scattersToAtTop_iff_tendsto_interactionProfile hiso]
  have hlim : Tendsto (fun t ↦ interactionProfile U₀ u t₀ + ∫ s in t₀..t, U₀ (-s) (F s)) atTop
      (𝓝 (interactionProfile U₀ u t₀ + ∫ s in Set.Ioi t₀, U₀ (-s) (F s))) :=
    Filter.Tendsto.add tendsto_const_nhds (intervalIntegral_tendsto_integral_Ioi t₀ hF tendsto_id)
  exact hlim.congr fun t ↦ (hu.interactionProfile_eq t).symm

/-- Explicit improper-integral formula for `scatteringStateAtTop U₀ u` under $L^1$-in-time forward
integrability. -/
theorem SatisfiesDuhamel.scatteringStateAtTop_eq_of_integrableOn (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖)
    {F : ℝ → X} {t₀ : ℝ} {u : ℝ → X} (hu : SatisfiesDuhamel U₀ F t₀ u)
    (hF : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Ioi t₀) volume) :
    scatteringStateAtTop U₀ u =
      interactionProfile U₀ u t₀ + ∫ s in Set.Ioi t₀, U₀ (-s) (F s) :=
  (hu.scattersToAtTop_of_integrableOn hiso hF).scatteringStateAtTop_eq hiso

/-- Forward interaction-profile tail representation: for every $t \ge t_0$,
$v(t) = u_+ - \int_t^{+\infty} U_0(-s) F(s)\,ds$. -/
theorem SatisfiesDuhamel.interactionProfile_eq_scatteringStateAtTop_sub
    (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖) {F : ℝ → X} {t₀ t : ℝ} {u : ℝ → X}
    (hu : SatisfiesDuhamel U₀ F t₀ u)
    (hF : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Ioi t₀) volume) (ht : t₀ ≤ t) :
    interactionProfile U₀ u t =
      scatteringStateAtTop U₀ u - ∫ s in Set.Ioi t, U₀ (-s) (F s) := by
  have hsplit := intervalIntegral.integral_interval_add_Ioi hF
    (hF.mono_set (Set.Ioi_subset_Ioi ht))
  rw [hu.scatteringStateAtTop_eq_of_integrableOn hiso hF, hu.interactionProfile_eq t, ← hsplit]
  abel

/-- Forward Duhamel tail representation in pulled-out form: for every $t \ge t_0$,
$u(t) = U_0(t) u_+ - U_0(t) \int_t^{+\infty} U_0(-s) F(s)\,ds$. -/
theorem SatisfiesDuhamel.eq_orbit_sub_group_integral_Ioi (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖)
    {F : ℝ → X} {t₀ t : ℝ} {u : ℝ → X} (hu : SatisfiesDuhamel U₀ F t₀ u)
    (hF : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Ioi t₀) volume) (ht : t₀ ≤ t) :
    u t = U₀ t (scatteringStateAtTop U₀ u) - U₀ t (∫ s in Set.Ioi t, U₀ (-s) (F s)) := by
  calc u t = U₀ t (interactionProfile U₀ u t) := by
          rw [interactionProfile_apply, U₀.map_apply_map_neg_apply]
    _ = U₀ t (scatteringStateAtTop U₀ u) - U₀ t (∫ s in Set.Ioi t, U₀ (-s) (F s)) := by
          rw [hu.interactionProfile_eq_scatteringStateAtTop_sub hiso hF ht, _root_.map_sub]

/-- Forward Duhamel tail representation in retarded form: for every $t \ge t_0$,
$u(t) = U_0(t) u_+ - \int_t^{+\infty} U_0(t - s) F(s)\,ds$. -/
theorem SatisfiesDuhamel.eq_orbit_sub_integral_Ioi (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖)
    {F : ℝ → X} {t₀ t : ℝ} {u : ℝ → X} (hu : SatisfiesDuhamel U₀ F t₀ u)
    (hF : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Ioi t₀) volume) (ht : t₀ ≤ t) :
    u t = U₀ t (scatteringStateAtTop U₀ u) - ∫ s in Set.Ioi t, U₀ (t - s) (F s) := by
  rw [hu.eq_orbit_sub_group_integral_Ioi hiso hF ht,
    setIntegral_group_sub_eq U₀ (hF.mono_set (Set.Ioi_subset_Ioi ht)) t]

/-- **Quantitative $L^1$-in-time forward scattering tail bound**: for every $t \ge t_0$,
$\lVert u(t) - U_0(t) u_+ \rVert \le \int_t^{+\infty} \lVert F(s) \rVert\,ds$. -/
theorem SatisfiesDuhamel.norm_sub_orbit_scatteringStateAtTop_le (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖)
    {F : ℝ → X} {t₀ t : ℝ} {u : ℝ → X} (hu : SatisfiesDuhamel U₀ F t₀ u)
    (hF : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Ioi t₀) volume) (ht : t₀ ≤ t) :
    ‖u t - U₀ t (scatteringStateAtTop U₀ u)‖ ≤ ∫ s in Set.Ioi t, ‖F s‖ := by
  rw [norm_sub_orbit_eq_norm_interactionProfile_sub hiso,
    hu.interactionProfile_eq_scatteringStateAtTop_sub hiso hF ht, sub_sub_cancel_left, norm_neg]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [show (fun s ↦ ‖U₀ (-s) (F s)‖) = fun s ↦ ‖F s‖ from funext fun s ↦ hiso (-s) (F s)]

/-- **$L^1$-in-time backward Duhamel scattering**: on a Banach space with isometric $U_0$, if $u$
satisfies the Duhamel equation anchored at $t_0$ and $s \mapsto U_0(-s) F(s)$ is Bochner-integrable
on $(-\infty, t_0]$, then $u$ scatters backward to
$u_- = U_0(-t_0) u(t_0) - \int_{-\infty}^{t_0} U_0(-s) F(s)\,ds$. -/
theorem SatisfiesDuhamel.scattersToAtBot_of_integrableOn (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖)
    {F : ℝ → X} {t₀ : ℝ} {u : ℝ → X} (hu : SatisfiesDuhamel U₀ F t₀ u)
    (hF : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Iic t₀) volume) :
    ScattersToAtBot U₀ u (interactionProfile U₀ u t₀ - ∫ s in Set.Iic t₀, U₀ (-s) (F s)) := by
  rw [scattersToAtBot_iff_tendsto_interactionProfile hiso]
  have hlim : Tendsto (fun t ↦ interactionProfile U₀ u t₀ - ∫ s in t..t₀, U₀ (-s) (F s)) atBot
      (𝓝 (interactionProfile U₀ u t₀ - ∫ s in Set.Iic t₀, U₀ (-s) (F s))) :=
    tendsto_const_nhds.sub (intervalIntegral_tendsto_integral_Iic t₀ hF tendsto_id)
  refine hlim.congr fun t ↦ ?_
  rw [hu.interactionProfile_eq t, intervalIntegral.integral_symm t t₀, sub_eq_add_neg]

/-- Explicit improper-integral formula for `scatteringStateAtBot U₀ u` under $L^1$-in-time backward
integrability on $(-\infty, t_0]$. -/
theorem SatisfiesDuhamel.scatteringStateAtBot_eq_of_integrableOn (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖)
    {F : ℝ → X} {t₀ : ℝ} {u : ℝ → X} (hu : SatisfiesDuhamel U₀ F t₀ u)
    (hF : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Iic t₀) volume) :
    scatteringStateAtBot U₀ u =
      interactionProfile U₀ u t₀ - ∫ s in Set.Iic t₀, U₀ (-s) (F s) :=
  (hu.scattersToAtBot_of_integrableOn hiso hF).scatteringStateAtBot_eq hiso

/-- **$L^1$-in-time backward Duhamel scattering on $(-\infty, t_0)$**: on a Banach space with
isometric $U_0$, if $u$ satisfies the Duhamel equation anchored at $t_0$ and
$s \mapsto U_0(-s) F(s)$ is Bochner-integrable on $(-\infty, t_0)$, then $u$ scatters backward to
$u_- = U_0(-t_0) u(t_0) - \int_{-\infty}^{t_0} U_0(-s) F(s)\,ds$. -/
theorem SatisfiesDuhamel.scattersToAtBot_of_integrableOn_Iio (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖)
    {F : ℝ → X} {t₀ : ℝ} {u : ℝ → X} (hu : SatisfiesDuhamel U₀ F t₀ u)
    (hF : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Iio t₀) volume) :
    ScattersToAtBot U₀ u (interactionProfile U₀ u t₀ - ∫ s in Set.Iio t₀, U₀ (-s) (F s)) := by
  have hF_Iic : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Iic t₀) volume := by
    rwa [integrableOn_Iic_iff_integrableOn_Iio]
  rw [← integral_Iic_eq_integral_Iio]
  exact hu.scattersToAtBot_of_integrableOn hiso hF_Iic

/-- Explicit improper-integral formula for `scatteringStateAtBot U₀ u` under $L^1$-in-time backward
integrability on $(-\infty, t_0)$. -/
theorem SatisfiesDuhamel.scatteringStateAtBot_eq_of_integrableOn_Iio (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖)
    {F : ℝ → X} {t₀ : ℝ} {u : ℝ → X} (hu : SatisfiesDuhamel U₀ F t₀ u)
    (hF : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Iio t₀) volume) :
    scatteringStateAtBot U₀ u =
      interactionProfile U₀ u t₀ - ∫ s in Set.Iio t₀, U₀ (-s) (F s) :=
  (hu.scattersToAtBot_of_integrableOn_Iio hiso hF).scatteringStateAtBot_eq hiso

/-- Backward interaction-profile tail representation: for every $t \le t_0$,
$v(t) = u_- + \int_{-\infty}^t U_0(-s) F(s)\,ds$. -/
theorem SatisfiesDuhamel.interactionProfile_eq_scatteringStateAtBot_add
    (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖) {F : ℝ → X} {t₀ t : ℝ} {u : ℝ → X}
    (hu : SatisfiesDuhamel U₀ F t₀ u)
    (hF : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Iio t₀) volume) (ht : t ≤ t₀) :
    interactionProfile U₀ u t =
      scatteringStateAtBot U₀ u + ∫ s in Set.Iio t, U₀ (-s) (F s) := by
  have hF_Iic : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Iic t₀) volume := by
    rwa [integrableOn_Iic_iff_integrableOn_Iio]
  have ht_Iic : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Iic t) volume :=
    hF_Iic.mono_set (Set.Iic_subset_Iic.mpr ht)
  have hsplit := intervalIntegral.integral_Iic_sub_Iic ht_Iic hF_Iic
  rw [hu.scatteringStateAtBot_eq_of_integrableOn hiso hF_Iic, ← integral_Iic_eq_integral_Iio,
    hu.interactionProfile_eq t, intervalIntegral.integral_symm t t₀, ← hsplit]
  abel

/-- Backward Duhamel tail representation in pulled-out form: for every $t \le t_0$,
$u(t) = U_0(t) u_- + U_0(t) \int_{-\infty}^t U_0(-s) F(s)\,ds$. -/
theorem SatisfiesDuhamel.eq_orbit_add_group_integral_Iio (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖)
    {F : ℝ → X} {t₀ t : ℝ} {u : ℝ → X} (hu : SatisfiesDuhamel U₀ F t₀ u)
    (hF : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Iio t₀) volume) (ht : t ≤ t₀) :
    u t = U₀ t (scatteringStateAtBot U₀ u) + U₀ t (∫ s in Set.Iio t, U₀ (-s) (F s)) := by
  calc u t = U₀ t (interactionProfile U₀ u t) := by
          rw [interactionProfile_apply, U₀.map_apply_map_neg_apply]
    _ = U₀ t (scatteringStateAtBot U₀ u) + U₀ t (∫ s in Set.Iio t, U₀ (-s) (F s)) := by
          rw [hu.interactionProfile_eq_scatteringStateAtBot_add hiso hF ht, _root_.map_add]

/-- Backward Duhamel tail representation in retarded form: for every $t \le t_0$,
$u(t) = U_0(t) u_- + \int_{-\infty}^t U_0(t - s) F(s)\,ds$. -/
theorem SatisfiesDuhamel.eq_orbit_add_integral_Iio (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖)
    {F : ℝ → X} {t₀ t : ℝ} {u : ℝ → X} (hu : SatisfiesDuhamel U₀ F t₀ u)
    (hF : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Iio t₀) volume) (ht : t ≤ t₀) :
    u t = U₀ t (scatteringStateAtBot U₀ u) + ∫ s in Set.Iio t, U₀ (t - s) (F s) := by
  rw [hu.eq_orbit_add_group_integral_Iio hiso hF ht,
    setIntegral_group_sub_eq U₀ (hF.mono_set (Set.Iio_subset_Iio ht)) t]

/-- **Quantitative $L^1$-in-time backward scattering tail bound**: for every $t \le t_0$,
$\lVert u(t) - U_0(t) u_- \rVert \le \int_{-\infty}^t \lVert F(s) \rVert\,ds$. -/
theorem SatisfiesDuhamel.norm_sub_orbit_scatteringStateAtBot_le (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖)
    {F : ℝ → X} {t₀ t : ℝ} {u : ℝ → X} (hu : SatisfiesDuhamel U₀ F t₀ u)
    (hF : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Iio t₀) volume) (ht : t ≤ t₀) :
    ‖u t - U₀ t (scatteringStateAtBot U₀ u)‖ ≤ ∫ s in Set.Iio t, ‖F s‖ := by
  rw [norm_sub_orbit_eq_norm_interactionProfile_sub hiso,
    hu.interactionProfile_eq_scatteringStateAtBot_add hiso hF ht, add_sub_cancel_left]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [show (fun s ↦ ‖U₀ (-s) (F s)‖) = fun s ↦ ‖F s‖ from funext fun s ↦ hiso (-s) (F s)]

/-- Quantitative $L^1$-in-time backward scattering tail bound on $(-\infty, t]$: for every
$t \le t_0$, $\lVert u(t) - U_0(t) u_- \rVert \le \int_{-\infty}^t \lVert F(s) \rVert\,ds$ under
Bochner integrability on $(-\infty, t_0]$. -/
theorem SatisfiesDuhamel.norm_sub_orbit_scatteringStateAtBot_le_integral_Iic
    (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖) {F : ℝ → X} {t₀ t : ℝ} {u : ℝ → X}
    (hu : SatisfiesDuhamel U₀ F t₀ u)
    (hF : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Iic t₀) volume) (ht : t ≤ t₀) :
    ‖u t - U₀ t (scatteringStateAtBot U₀ u)‖ ≤ ∫ s in Set.Iic t, ‖F s‖ := by
  have hF_Iio : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Iio t₀) volume := by
    rwa [← integrableOn_Iic_iff_integrableOn_Iio]
  rw [integral_Iic_eq_integral_Iio]
  exact hu.norm_sub_orbit_scatteringStateAtBot_le hiso hF_Iio ht

/-- **Two-sided asymptotic transition identity**: if $u$ satisfies the Duhamel equation on a Banach
space with isometric $U_0$ and $s \mapsto U_0(-s) F(s)$ is globally Bochner-integrable on
$\mathbb{R}$, then $u$ scatters at both $+\infty$ and $-\infty$ and
$u_+ - u_- = \int_{\mathbb{R}} U_0(-s) F(s)\,ds$. -/
theorem SatisfiesDuhamel.scatteringStateAtTop_sub_scatteringStateAtBot
    (hiso : ∀ t x, ‖U₀ t x‖ = ‖x‖) {F : ℝ → X} {t₀ : ℝ} {u : ℝ → X}
    (hu : SatisfiesDuhamel U₀ F t₀ u) (hF : Integrable (fun s ↦ U₀ (-s) (F s)) volume) :
    ScattersAtTop U₀ u ∧ ScattersAtBot U₀ u ∧
      scatteringStateAtTop U₀ u - scatteringStateAtBot U₀ u = ∫ s, U₀ (-s) (F s) := by
  have hIoi : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Ioi t₀) volume := hF.integrableOn
  have hIic : IntegrableOn (fun s ↦ U₀ (-s) (F s)) (Set.Iic t₀) volume := hF.integrableOn
  refine ⟨(hu.scattersToAtTop_of_integrableOn hiso hIoi).scattersAtTop,
    (hu.scattersToAtBot_of_integrableOn hiso hIic).scattersAtBot, ?_⟩
  rw [hu.scatteringStateAtTop_eq_of_integrableOn hiso hIoi,
    hu.scatteringStateAtBot_eq_of_integrableOn hiso hIic]
  have hdiff : (interactionProfile U₀ u t₀ + ∫ s in Set.Ioi t₀, U₀ (-s) (F s)) -
        (interactionProfile U₀ u t₀ - ∫ s in Set.Iic t₀, U₀ (-s) (F s)) =
      (∫ s in Set.Iic t₀, U₀ (-s) (F s)) + ∫ s in Set.Ioi t₀, U₀ (-s) (F s) := by abel
  rw [hdiff, intervalIntegral.integral_Iic_add_Ioi hIic hIoi]

end ImproperL1Scattering

end TauCeti.Semigroups.StronglyContinuousGroup

end
