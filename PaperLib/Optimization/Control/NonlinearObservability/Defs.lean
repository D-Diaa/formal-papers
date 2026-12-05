module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.LocalFlow

/-!
# Nonlinear Control-Affine Observability, Observation Spaces, and Observability Matrices

Geometric and real-analytic observability foundations for continuous-time control-affine systems
$\dot{x} = h_0(x) + \sum_{i=1}^k u_i h_i(x)$, $y = g(x)$ on $\mathbb{R}^n$, following Hermann and
Krener (1977) and Anguelova (2004).

## Main declarations

- **Systems & trajectories**: `PaperLib.Dynamics.ControlAffineODE`,
  `PaperLib.Dynamics.ControlAffineODE.rhs`, `PaperLib.Dynamics.ControlAffineODE.autonomous`,
  `PaperLib.Dynamics.ControlAffineODE.IsAnalyticOn`,
  `PaperLib.Dynamics.IsBoundedMeasurableInputOn`,
  `PaperLib.Dynamics.ControlAffineODE.IsTrajectoryOn`,
  `PaperLib.Dynamics.ControlAffineODE.IsTrajectoryOn.append`,
  `PaperLib.Dynamics.ControlAffineODE.IsTrajectoryOn.eqOn_of_isAnalyticOn`,
  `PaperLib.Dynamics.ControlAffineODE.IsCompleteOn`.
- **Distinguishability & observability**: `PaperLib.Dynamics.ControlAffineODE.DistinguishableOn`,
  `PaperLib.Dynamics.ControlAffineODE.distinguishableOn_iff_pos_horizon`,
  `PaperLib.Dynamics.ControlAffineODE.indistinguishableSet`,
  `PaperLib.Dynamics.ControlAffineODE.mem_indistinguishableSet_of_isTrajectoryOn`,
  `PaperLib.Dynamics.ControlAffineODE.IsObservableAt`,
  `PaperLib.Dynamics.ControlAffineODE.IsLocallyObservableAt`,
  `PaperLib.Dynamics.ControlAffineODE.IsWeaklyObservableAt`,
  `PaperLib.Dynamics.ControlAffineODE.IsLocallyWeaklyObservableAt`,
  `PaperLib.Dynamics.ControlAffineODE.IsGenericallyLocallyWeaklyObservable`,
  `PaperLib.Dynamics.quadReadoutSystem`.
- **Lie calculus, observation space & NOM**: `PaperLib.Dynamics.lieDerivVec`,
  `PaperLib.Dynamics.lieDerivMap`, `PaperLib.Dynamics.iterLieDerivVec`,
  `PaperLib.Dynamics.iterLieDerivMap`, `PaperLib.Dynamics.multiLieDerivMap`,
  `PaperLib.Dynamics.ControlAffineODE.vecField`,
  `PaperLib.Dynamics.ControlAffineODE.wordLieDeriv`,
  `PaperLib.Dynamics.ControlAffineODE.obsSpace`,
  `PaperLib.Dynamics.ControlAffineODE.eq_on_indistinguishableSet_of_mem_obsSpace`,
  `PaperLib.Dynamics.ControlAffineODE.obsCodist`,
  `PaperLib.Dynamics.ControlAffineODE.genericObsRank`,
  `PaperLib.Dynamics.iterLieObsMatrix`.
-/

public section

open scoped ContDiff Matrix Topology

namespace PaperLib.Dynamics

/-! ### Control-affine systems, admissible inputs, and Carathéodory trajectories -/

/-- A continuous-time control-affine dynamical system
$\dot{x} = h_0(x) + \sum_{i=1}^k u_i h_i(x)$ with output $y = g(x)$, state dimension `n`,
control input dimension `k`, and output dimension `m`. -/
@[ext]
structure ControlAffineODE (n k m : ℕ) where
  /-- Autonomous drift vector field $h_0 : \mathbb{R}^n \to \mathbb{R}^n$. -/
  drift : (Fin n → ℝ) → (Fin n → ℝ)
  /-- Control input vector fields $h_1, \dots, h_k : \mathbb{R}^n \to \mathbb{R}^n$. -/
  control : Fin k → (Fin n → ℝ) → (Fin n → ℝ)
  /-- Output (measurement) map $g : \mathbb{R}^n \to \mathbb{R}^m$. -/
  output : (Fin n → ℝ) → (Fin m → ℝ)

/-- A control signal `u : ℝ → Fin k → ℝ` is Borel measurable and uniformly bounded on `[0, T]`. -/
@[expose] def IsBoundedMeasurableInputOn {k : ℕ} (u : ℝ → Fin k → ℝ) (T : ℝ) : Prop :=
  Measurable u ∧ ∃ B : ℝ, ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ B

theorem isBoundedMeasurableInputOn_def {k : ℕ} (u : ℝ → Fin k → ℝ) (T : ℝ) :
    IsBoundedMeasurableInputOn u T =
      (Measurable u ∧ ∃ B : ℝ, ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ B) := rfl

@[simp] theorem isBoundedMeasurableInputOn_const {k : ℕ} (u₀ : Fin k → ℝ) (T : ℝ) :
    IsBoundedMeasurableInputOn (fun _ : ℝ ↦ u₀) T := ⟨measurable_const, ‖u₀‖, fun _ _ ↦ le_rfl⟩

/-- Restricting a bounded measurable input on `[0, T₂]` to a shorter horizon `[0, T₁]`. -/
theorem IsBoundedMeasurableInputOn.mono {k : ℕ} {u : ℝ → Fin k → ℝ} {T₁ T₂ : ℝ}
    (hu : IsBoundedMeasurableInputOn u T₂) (hT : T₁ ≤ T₂) : IsBoundedMeasurableInputOn u T₁ :=
  let ⟨hm, B, hB⟩ := hu; ⟨hm, B, fun t ht ↦ hB t (Set.Icc_subset_Icc_right hT ht)⟩

/-- Piecewise concatenation of two bounded measurable inputs on `[0, t₁]` and `[0, T₂]` yields a
bounded measurable input on `[0, t₁ + T₂]`. -/
theorem IsBoundedMeasurableInputOn.piecewise_shift {k : ℕ} {u₁ u₂ : ℝ → Fin k → ℝ} {t₁ T₂ : ℝ}
    (hu₁ : IsBoundedMeasurableInputOn u₁ t₁) (hu₂ : IsBoundedMeasurableInputOn u₂ T₂) :
    IsBoundedMeasurableInputOn (fun t ↦ if t ≤ t₁ then u₁ t else u₂ (t - t₁)) (t₁ + T₂) := by
  obtain ⟨hm₁, B₁, hB₁⟩ := hu₁; obtain ⟨hm₂, B₂, hB₂⟩ := hu₂
  refine ⟨Measurable.ite measurableSet_Iic hm₁ (hm₂.comp (measurable_id.sub_const t₁)),
    max B₁ B₂, fun t ht ↦ ?_⟩
  by_cases hle : t ≤ t₁
  · simp only [hle, ↓reduceIte]; exact (hB₁ t ⟨ht.1, hle⟩).trans (le_max_left _ _)
  · simp only [hle, ↓reduceIte]
    exact (hB₂ (t - t₁) ⟨by linarith, by linarith [ht.2]⟩).trans (le_max_right _ _)

namespace ControlAffineODE

section SystemDefs
variable {n k m : ℕ}

/-- Control-affine right-hand side $h_0(x) + \sum_{i=1}^k u_i h_i(x)$. -/
@[expose] noncomputable def rhs (sys : ControlAffineODE n k m) (x : Fin n → ℝ) (u : Fin k → ℝ) :
    Fin n → ℝ := sys.drift x + ∑ i : Fin k, u i • sys.control i x

theorem rhs_def (sys : ControlAffineODE n k m) :
    sys.rhs = fun x u ↦ sys.drift x + ∑ i : Fin k, u i • sys.control i x := rfl

@[simp, grind =] theorem rhs_apply (sys : ControlAffineODE n k m) (x : Fin n → ℝ)
    (u : Fin k → ℝ) : sys.rhs x u = sys.drift x + ∑ i : Fin k, u i • sys.control i x := rfl

/-- At zero control input, `sys.rhs x 0` reduces to the drift `sys.drift x`. -/
theorem rhs_zero (sys : ControlAffineODE n k m) (x : Fin n → ℝ) :
    sys.rhs x 0 = sys.drift x := by simp

/-- Right-hand side of `sys` evaluated at a scaled coordinate basis input `Pi.single i c`. -/
theorem rhs_single (sys : ControlAffineODE n k m) (x : Fin n → ℝ) (i : Fin k) (c : ℝ) :
    sys.rhs x (Pi.single i c) = sys.drift x + c • sys.control i x := by
  rw [rhs_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · simp

/-- Autonomous nonlinear system $\dot{x} = f(x)$, $y = g(x)$ viewed as a `ControlAffineODE`
with `k = 0` control inputs. -/
@[expose] def autonomous (f : (Fin n → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ)) :
    ControlAffineODE n 0 m := ⟨f, Fin.elim0, g⟩

theorem autonomous_def (f : (Fin n → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ)) :
    autonomous f g = ⟨f, Fin.elim0, g⟩ := rfl

@[simp, grind =] theorem drift_autonomous (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ)) : (autonomous f g).drift = f := rfl

@[simp, grind =] theorem output_autonomous (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ)) : (autonomous f g).output = g := rfl

/-- The right-hand side of an autonomous system `autonomous f g` evaluates to `f x`. -/
@[grind =] theorem rhs_autonomous (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) (u : Fin 0 → ℝ) :
    (autonomous f g).rhs x u = f x := by simp

/-- Real analyticity of a control-affine system on a state domain `M`: the drift vector field,
every control vector field, and the output map are real-analytic on a neighborhood of `M`. -/
@[expose] def IsAnalyticOn (sys : ControlAffineODE n k m) (M : Set (Fin n → ℝ)) : Prop :=
  AnalyticOnNhd ℝ sys.drift M ∧ (∀ i : Fin k, AnalyticOnNhd ℝ (sys.control i) M) ∧
    AnalyticOnNhd ℝ sys.output M

theorem isAnalyticOn_def (sys : ControlAffineODE n k m) (M : Set (Fin n → ℝ)) :
    sys.IsAnalyticOn M = (AnalyticOnNhd ℝ sys.drift M ∧
      (∀ i : Fin k, AnalyticOnNhd ℝ (sys.control i) M) ∧ AnalyticOnNhd ℝ sys.output M) := rfl

@[grind =] theorem isAnalyticOn_iff {sys : ControlAffineODE n k m}
    {M : Set (Fin n → ℝ)} : sys.IsAnalyticOn M ↔ AnalyticOnNhd ℝ sys.drift M ∧
      (∀ i : Fin k, AnalyticOnNhd ℝ (sys.control i) M) ∧ AnalyticOnNhd ℝ sys.output M := Iff.rfl

/-- An autonomous system `autonomous f g` is real-analytic on `M` iff both `f` and `g` are. -/
@[grind =] theorem isAnalyticOn_autonomous_iff {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ)} {M : Set (Fin n → ℝ)} :
    (autonomous f g).IsAnalyticOn M ↔ AnalyticOnNhd ℝ f M ∧ AnalyticOnNhd ℝ g M := by
  simp [isAnalyticOn_iff]

/-- Real analyticity of `sys` is monotone with respect to state domain inclusion `N ⊆ M`. -/
theorem IsAnalyticOn.mono {sys : ControlAffineODE n k m} {M N : Set (Fin n → ℝ)}
    (hsys : sys.IsAnalyticOn M) (hNM : N ⊆ M) : sys.IsAnalyticOn N :=
  ⟨hsys.1.mono hNM, fun i ↦ (hsys.2.1 i).mono hNM, hsys.2.2.mono hNM⟩

/-- For any constant input `u`, `x ↦ sys.rhs x u` of an analytic system is real-analytic on `M`. -/
theorem IsAnalyticOn.rhs_const {sys : ControlAffineODE n k m} {M : Set (Fin n → ℝ)}
    (hsys : sys.IsAnalyticOn M) (u : Fin k → ℝ) : AnalyticOnNhd ℝ (fun x ↦ sys.rhs x u) M :=
  hsys.1.add (Finset.analyticOnNhd_fun_sum Finset.univ fun i _ ↦ (hsys.2.1 i).const_smul (c := u i))

/-- Continuity of `sys.drift` on `M` from `sys.IsAnalyticOn M`. -/
theorem IsAnalyticOn.continuousOn_drift {sys : ControlAffineODE n k m} {M : Set (Fin n → ℝ)}
    (hsys : sys.IsAnalyticOn M) : ContinuousOn sys.drift M := hsys.1.continuousOn

/-- Continuity of `sys.control i` on `M` from `sys.IsAnalyticOn M`. -/
theorem IsAnalyticOn.continuousOn_control {sys : ControlAffineODE n k m} {M : Set (Fin n → ℝ)}
    (hsys : sys.IsAnalyticOn M) (i : Fin k) : ContinuousOn (sys.control i) M :=
  (hsys.2.1 i).continuousOn

/-- Continuity of `sys.output` on `M` from `sys.IsAnalyticOn M`. -/
theorem IsAnalyticOn.continuousOn_output {sys : ControlAffineODE n k m} {M : Set (Fin n → ℝ)}
    (hsys : sys.IsAnalyticOn M) : ContinuousOn sys.output M := hsys.2.2.continuousOn

/-- Carathéodory trajectory of `sys` under input `u` on `[0, T]` within `U` starting at `x₀`:
`γ` is continuous on `[0, T]`, stays in `U`, and satisfies the integral equation
`γ t = x₀ + ∫ s in 0..t, sys.rhs (γ s) (u s)` for all `t ∈ [0, T]`. Note that interval
integrability of `s ↦ sys.rhs (γ s) (u s)` is not bundled into this predicate; it holds
automatically whenever `sys.drift` and `sys.control` are continuous on `U` and `u` satisfies
`IsBoundedMeasurableInputOn u T`. -/
@[expose] def IsTrajectoryOn (sys : ControlAffineODE n k m) (u : ℝ → Fin k → ℝ)
    (γ : ℝ → Fin n → ℝ) (x₀ : Fin n → ℝ) (U : Set (Fin n → ℝ)) (T : ℝ) : Prop :=
  0 ≤ T ∧ ContinuousOn γ (Set.Icc 0 T) ∧ γ 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, γ t ∈ U) ∧
    ∀ t ∈ Set.Icc 0 T, γ t = x₀ + ∫ s in (0 : ℝ)..t, sys.rhs (γ s) (u s)

theorem isTrajectoryOn_def (sys : ControlAffineODE n k m) (u : ℝ → Fin k → ℝ)
    (γ : ℝ → Fin n → ℝ) (x₀ : Fin n → ℝ) (U : Set (Fin n → ℝ)) (T : ℝ) :
    sys.IsTrajectoryOn u γ x₀ U T =
      (0 ≤ T ∧ ContinuousOn γ (Set.Icc 0 T) ∧ γ 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, γ t ∈ U) ∧
        ∀ t ∈ Set.Icc 0 T, γ t = x₀ + ∫ s in (0 : ℝ)..t, sys.rhs (γ s) (u s)) := rfl

@[simp, grind =] theorem isTrajectoryOn_zero (sys : ControlAffineODE n k m) (u : ℝ → Fin k → ℝ)
    (x₀ : Fin n → ℝ) (U : Set (Fin n → ℝ)) :
    sys.IsTrajectoryOn u (fun _ ↦ x₀) x₀ U 0 ↔ x₀ ∈ U := by simp [IsTrajectoryOn]

/-- Enlarging the state constraint set `U ⊆ V` preserves `IsTrajectoryOn`. -/
theorem IsTrajectoryOn.mono_set {sys : ControlAffineODE n k m} {u : ℝ → Fin k → ℝ}
    {γ : ℝ → Fin n → ℝ} {x₀ : Fin n → ℝ} {U V : Set (Fin n → ℝ)} {T : ℝ}
    (hγ : sys.IsTrajectoryOn u γ x₀ U T) (hUV : U ⊆ V) : sys.IsTrajectoryOn u γ x₀ V T :=
  ⟨hγ.1, hγ.2.1, hγ.2.2.1, fun t ht ↦ hUV (hγ.2.2.2.1 t ht), hγ.2.2.2.2⟩

/-- Restricting a Carathéodory trajectory on `[0, T]` to a sub-horizon `[0, t₁]`. -/
theorem IsTrajectoryOn.mono_time {sys : ControlAffineODE n k m} {u : ℝ → Fin k → ℝ}
    {γ : ℝ → Fin n → ℝ} {x₀ : Fin n → ℝ} {U : Set (Fin n → ℝ)} {T t₁ : ℝ}
    (hγ : sys.IsTrajectoryOn u γ x₀ U T) (ht₁ : t₁ ∈ Set.Icc 0 T) :
    sys.IsTrajectoryOn u γ x₀ U t₁ :=
  have hsub := Set.Icc_subset_Icc_right ht₁.2
  ⟨ht₁.1, hγ.2.1.mono hsub, hγ.2.2.1, fun t ht ↦ hγ.2.2.2.1 t (hsub ht),
    fun t ht ↦ hγ.2.2.2.2 t (hsub ht)⟩

/-- Classical constant-control bridge: a curve `γ` on `[0, T]` staying in `U` with `γ 0 = x₀` and
derivative `sys.rhs (γ t) u₀` within `[0, T]` is a Carathéodory trajectory under `fun _ ↦ u₀`. -/
theorem isTrajectoryOn_of_hasDerivWithinAt_const {sys : ControlAffineODE n k m}
    {u₀ : Fin k → ℝ} {γ : ℝ → Fin n → ℝ} {x₀ : Fin n → ℝ} {U : Set (Fin n → ℝ)} {T : ℝ}
    (hT : 0 ≤ T) (hγ0 : γ 0 = x₀) (hγU : ∀ t ∈ Set.Icc 0 T, γ t ∈ U)
    (hrhs : ContinuousOn (fun x ↦ sys.rhs x u₀) U)
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ (sys.rhs (γ t) u₀) (Set.Icc 0 T) t) :
    sys.IsTrajectoryOn (fun _ ↦ u₀) γ x₀ U T := by
  have hcont : ContinuousOn γ (Set.Icc 0 T) := fun t ht ↦ (hderiv t ht).continuousWithinAt
  have hint_all : ContinuousOn (fun s ↦ sys.rhs (γ s) u₀) (Set.Icc 0 T) := hrhs.comp hcont hγU
  refine ⟨hT, hcont, hγ0, hγU, fun t ht ↦ ?_⟩
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hint : IntervalIntegrable (fun s ↦ sys.rhs (γ s) u₀) MeasureTheory.volume 0 t :=
    (hint_all.mono (by rw [Set.uIcc_of_le ht.1]; exact hsub)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 (hcont.mono hsub)
    (fun s hs ↦ ((hderiv s ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))).hasDerivWithinAt) hint
  rw [hftc, hγ0, add_sub_cancel]

private lemma intervalIntegrable_rhs_of_continuousOn {sys : ControlAffineODE n k m}
    {u : ℝ → Fin k → ℝ} {γ : ℝ → Fin n → ℝ} {U : Set (Fin n → ℝ)} {T a b : ℝ}
    (hd : ContinuousOn sys.drift U) (hc : ∀ i : Fin k, ContinuousOn (sys.control i) U)
    (hu : IsBoundedMeasurableInputOn u T) (hγ : ContinuousOn γ (Set.Icc 0 T))
    (hγU : ∀ t ∈ Set.Icc 0 T, γ t ∈ U) (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun s ↦ sys.rhs (γ s) (u s)) MeasureTheory.volume a b := by
  have hsub : Set.uIcc a b ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ha hb
  obtain ⟨hmu, B, hB⟩ := hu
  have hdrift : IntervalIntegrable (fun s ↦ sys.drift (γ s)) MeasureTheory.volume a b :=
    ((hd.comp hγ hγU).mono hsub).intervalIntegrable
  have hctrl : ∀ i : Fin k,
      IntervalIntegrable (fun s ↦ u s i • sys.control i (γ s)) MeasureTheory.volume a b := by
    intro i
    have hci : ContinuousOn (fun s ↦ sys.control i (γ s)) (Set.uIcc a b) :=
      (hc i |>.comp hγ hγU).mono hsub
    obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hci
    have hconst := intervalIntegrable_iff.mp
      (intervalIntegrable_const (μ := MeasureTheory.volume) (a := a) (b := b)
        (c := max B 0 * max C 0))
    rw [intervalIntegrable_iff]
    have hmeas_u : MeasureTheory.AEStronglyMeasurable (fun s ↦ u s i)
        (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
      ((continuous_apply i).measurable.comp hmu).aestronglyMeasurable
    have hmeas_c : MeasureTheory.AEStronglyMeasurable (fun s ↦ sys.control i (γ s))
        (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
      (hci.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    refine hconst.mono' (hmeas_u.smul hmeas_c) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
    have hsIcc : s ∈ Set.uIcc a b := Set.uIoc_subset_uIcc hs
    rw [norm_smul]
    exact mul_le_mul
      (((norm_le_pi_norm (u s) i).trans (hB s (hsub hsIcc))).trans (le_max_left _ _))
      ((hC s hsIcc).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  have hsum := IntervalIntegrable.sum Finset.univ fun i _ ↦ hctrl i
  simpa only [rhs_apply, Finset.sum_apply] using hdrift.add hsum

/-- Trajectory concatenation: gluing a Carathéodory trajectory `γ` on `[0, t₁]` with a trajectory
`η` on `[0, T₂]` satisfying `η 0 = γ t₁` yields a Carathéodory trajectory on `[0, t₁ + T₂]`. -/
theorem IsTrajectoryOn.append {sys : ControlAffineODE n k m} {u₁ u₂ : ℝ → Fin k → ℝ}
    {γ η : ℝ → Fin n → ℝ} {x₀ : Fin n → ℝ} {U : Set (Fin n → ℝ)} {t₁ T₂ : ℝ}
    (hd : ContinuousOn sys.drift U) (hc : ∀ i : Fin k, ContinuousOn (sys.control i) U)
    (hu₁ : IsBoundedMeasurableInputOn u₁ t₁) (hu₂ : IsBoundedMeasurableInputOn u₂ T₂)
    (hγ : sys.IsTrajectoryOn u₁ γ x₀ U t₁) (hη : sys.IsTrajectoryOn u₂ η (γ t₁) U T₂) :
    sys.IsTrajectoryOn (fun t ↦ if t ≤ t₁ then u₁ t else u₂ (t - t₁))
      (fun t ↦ if t ≤ t₁ then γ t else η (t - t₁)) x₀ U (t₁ + T₂) := by
  set u := fun t ↦ if t ≤ t₁ then u₁ t else u₂ (t - t₁)
  set ζ := fun t ↦ if t ≤ t₁ then γ t else η (t - t₁)
  have ht₁ : 0 ≤ t₁ := hγ.1; have hT₂ : 0 ≤ T₂ := hη.1; have hT : 0 ≤ t₁ + T₂ := add_nonneg ht₁ hT₂
  have hζU : ∀ t ∈ Set.Icc 0 (t₁ + T₂), ζ t ∈ U := fun t ht ↦ by
    by_cases hle : t ≤ t₁
    · simp only [ζ, hle, ↓reduceIte]; exact hγ.2.2.2.1 t ⟨ht.1, hle⟩
    · simp only [ζ, hle, ↓reduceIte]; exact hη.2.2.2.1 (t - t₁) ⟨by linarith, by linarith [ht.2]⟩
  have hζ_cont : ContinuousOn ζ (Set.Icc 0 (t₁ + T₂)) := by
    rw [(Set.Icc_union_Icc_eq_Icc ht₁ (by linarith : t₁ ≤ t₁ + T₂)).symm]
    refine ContinuousOn.union_of_isClosed (hγ.2.1.congr fun t ht ↦ by simp [ζ, ht.2]) ?_
      isClosed_Icc isClosed_Icc
    refine (hη.2.1.comp (continuousOn_id.sub (continuousOn_const (c := t₁))) fun t ht ↦
      ⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2]⟩).congr fun t ht ↦ ?_
    by_cases hle : t ≤ t₁
    · obtain rfl : t = t₁ := le_antisymm hle ht.1; simp [ζ, hη.2.2.1]
    · simp [ζ, hle]
  have hu : IsBoundedMeasurableInputOn u (t₁ + T₂) := hu₁.piecewise_shift hu₂
  refine ⟨hT, hζ_cont, by simp [ζ, ht₁, hγ.2.2.1], hζU, fun t ht ↦ ?_⟩
  by_cases hle : t ≤ t₁
  · simp only [ζ, hle, ↓reduceIte]; rw [hγ.2.2.2.2 t ⟨ht.1, hle⟩]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hs_le : s ≤ t₁ := hs.2.trans hle
    simp only [u, hs_le, ↓reduceIte]
  · simp only [ζ, hle, ↓reduceIte]
    have ht_gt : t₁ < t := not_le.mp hle
    have hint1 := intervalIntegrable_rhs_of_continuousOn hd hc hu hζ_cont hζU
      ⟨le_rfl, hT⟩ ⟨ht₁, by linarith⟩
    have hint2 := intervalIntegrable_rhs_of_continuousOn hd hc hu hζ_cont hζU
      ⟨ht₁, by linarith⟩ ht
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have h1 : (∫ s in (0 : ℝ)..t₁, sys.rhs (ζ s) (u s)) =
        ∫ s in (0 : ℝ)..t₁, sys.rhs (γ s) (u₁ s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht₁] at hs; simp only [ζ, u, hs.2, ↓reduceIte]
    have h2 : (∫ s in t₁..t, sys.rhs (ζ s) (u s)) =
        ∫ s in (0 : ℝ)..(t - t₁), sys.rhs (η s) (u₂ s) := by
      have hae : (∫ s in t₁..t, sys.rhs (ζ s) (u s)) =
          ∫ s in t₁..t, sys.rhs (η (s - t₁)) (u₂ (s - t₁)) :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ by
          rw [Set.uIoc_of_le ht_gt.le] at hs
          have hns : ¬ s ≤ t₁ := not_le.mpr hs.1
          simp only [ζ, u, hns, ↓reduceIte])
      rw [hae, intervalIntegral.integral_comp_sub_right (fun s ↦ sys.rhs (η s) (u₂ s)) t₁,
        sub_self]
    rw [h1, h2, ← add_assoc, ← hγ.2.2.2.2 t₁ ⟨ht₁, le_rfl⟩,
      hη.2.2.2.2 (t - t₁) ⟨by linarith, by linarith [ht.2]⟩]

private lemma exists_lipschitzOnWith_of_analyticOnNhd {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {M K : Set (Fin n → ℝ)} (hM : IsOpen M) (hf : AnalyticOnNhd ℝ f M) (hK : IsCompact K)
    (hKM : K ⊆ M) : ∃ L : NNReal, LipschitzOnWith L f K := by
  have hloc : LocallyLipschitzOn K f := fun x hx ↦ by
    obtain ⟨L, t, ht, hfL⟩ := ((hf.contDiffOn_of_completeSpace (n := 1)).contDiffAt
      (hM.mem_nhds (hKM hx))).exists_lipschitzOnWith
    exact ⟨L, t, nhdsWithin_le_nhds ht, hfL⟩
  exact hloc.exists_lipschitzOnWith_of_compact hK

/-- Grönwall uniqueness of Carathéodory trajectories for a real-analytic control-affine system on
an open domain `M`: any two trajectories in `U ⊆ M` under the same bounded measurable input `u`
with the same initial state `x₀` agree on `[0, T]`. -/
theorem IsTrajectoryOn.eqOn_of_isAnalyticOn {sys : ControlAffineODE n k m}
    {M U : Set (Fin n → ℝ)} {u : ℝ → Fin k → ℝ} {γ₀ γ₁ : ℝ → Fin n → ℝ} {x₀ : Fin n → ℝ}
    {T : ℝ} (hM : IsOpen M) (hsys : sys.IsAnalyticOn M) (hUM : U ⊆ M)
    (hu : IsBoundedMeasurableInputOn u T) (hγ₀ : sys.IsTrajectoryOn u γ₀ x₀ U T)
    (hγ₁ : sys.IsTrajectoryOn u γ₁ x₀ U T) : Set.EqOn γ₀ γ₁ (Set.Icc 0 T) := by
  set K : Set (Fin n → ℝ) := γ₀ '' Set.Icc 0 T ∪ γ₁ '' Set.Icc 0 T
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hγ₀.2.1).union
    (isCompact_Icc.image_of_continuousOn hγ₁.2.1)
  have hKM : K ⊆ M := by
    rintro y (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact hUM (hγ₀.2.2.2.1 s hs)
    · exact hUM (hγ₁.2.2.2.1 s hs)
  obtain ⟨L₀, hL₀⟩ := exists_lipschitzOnWith_of_analyticOnNhd hM hsys.1 hK hKM
  choose L hL using fun i : Fin k ↦ exists_lipschitzOnWith_of_analyticOnNhd hM (hsys.2.1 i) hK hKM
  obtain ⟨hmu, B, hB⟩ := hu
  set C : ℝ := (L₀ : ℝ) + max B 0 * ∑ i : Fin k, (L i : ℝ)
  have hcont_diff : ContinuousOn (fun s ↦ ‖γ₀ s - γ₁ s‖) (Set.Icc 0 T) :=
    (hγ₀.2.1.sub hγ₁.2.1).norm
  have hbound : ∀ t ∈ Set.Icc 0 T,
      ‖γ₀ t - γ₁ t‖ ≤ 0 + C * ∫ s in (0 : ℝ)..t, ‖γ₀ s - γ₁ s‖ := by
    intro t ht
    have hint0 := intervalIntegrable_rhs_of_continuousOn (hsys.continuousOn_drift.mono hUM)
      (fun i ↦ (hsys.continuousOn_control i).mono hUM) ⟨hmu, B, hB⟩ hγ₀.2.1 hγ₀.2.2.2.1
      ⟨le_rfl, hγ₀.1⟩ ht
    have hint1 := intervalIntegrable_rhs_of_continuousOn (hsys.continuousOn_drift.mono hUM)
      (fun i ↦ (hsys.continuousOn_control i).mono hUM) ⟨hmu, B, hB⟩ hγ₁.2.1 hγ₁.2.2.2.1
      ⟨le_rfl, hγ₁.1⟩ ht
    rw [hγ₀.2.2.2.2 t ht, hγ₁.2.2.2.2 t ht, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub hint0 hint1, zero_add, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1
      (Filter.Eventually.of_forall fun s hs ↦ ?_)
      ((hcont_diff.const_smul (c := C)).mono
        (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
    have hsIcc : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hsK₀ : γ₀ s ∈ K := Set.mem_union_left _ ⟨s, hsIcc, rfl⟩
    have hsK₁ : γ₁ s ∈ K := Set.mem_union_right _ ⟨s, hsIcc, rfl⟩
    have hct : ∀ i : Fin k,
        ‖u s i • sys.control i (γ₀ s) - u s i • sys.control i (γ₁ s)‖ ≤
          max B 0 * (L i : ℝ) * ‖γ₀ s - γ₁ s‖ := fun i ↦ by
      rw [← smul_sub, norm_smul, mul_assoc]
      exact mul_le_mul
        (((norm_le_pi_norm (u s) i).trans (hB s hsIcc)).trans (le_max_left _ _))
        ((hL i).norm_sub_le hsK₀ hsK₁) (norm_nonneg _) (le_max_right _ _)
    calc ‖sys.rhs (γ₀ s) (u s) - sys.rhs (γ₁ s) (u s)‖
        = ‖(sys.drift (γ₀ s) - sys.drift (γ₁ s)) +
            ∑ i : Fin k, (u s i • sys.control i (γ₀ s) - u s i • sys.control i (γ₁ s))‖ := by
          simp [rhs_apply, Finset.sum_sub_distrib, add_sub_add_comm]
      _ ≤ ‖sys.drift (γ₀ s) - sys.drift (γ₁ s)‖ +
            ∑ i : Fin k, ‖u s i • sys.control i (γ₀ s) - u s i • sys.control i (γ₁ s)‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ (L₀ : ℝ) * ‖γ₀ s - γ₁ s‖ + ∑ i : Fin k, max B 0 * (L i : ℝ) * ‖γ₀ s - γ₁ s‖ :=
          add_le_add (hL₀.norm_sub_le hsK₀ hsK₁) (Finset.sum_le_sum fun i _ ↦ hct i)
      _ = C * ‖γ₀ s - γ₁ s‖ := by simp only [C, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hcont_diff (by positivity) hbound
  exact fun t ht ↦ sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hgr t ht))

/-- Completeness of a control-affine system `sys` on `M`: every globally bounded measurable control
and initial state `x₀ ∈ M` generate a global continuous solution `γ : ℝ → Fin n → ℝ` in `M`
satisfying `γ t = x₀ + ∫ s in 0..t, sys.rhs (γ s) (u s)` for all `t : ℝ`. Note that interval
integrability of `s ↦ sys.rhs (γ s) (u s)` is not bundled into this predicate; it holds
automatically whenever `sys.drift` and `sys.control` are continuous on `M`. -/
@[expose] def IsCompleteOn (sys : ControlAffineODE n k m) (M : Set (Fin n → ℝ)) : Prop :=
  ∀ u : ℝ → Fin k → ℝ, Measurable u → (∃ B : ℝ, ∀ t : ℝ, ‖u t‖ ≤ B) →
    ∀ x₀ ∈ M, ∃ γ : ℝ → Fin n → ℝ, Continuous γ ∧ γ 0 = x₀ ∧ (∀ t : ℝ, γ t ∈ M) ∧
      ∀ t : ℝ, γ t = x₀ + ∫ s in (0 : ℝ)..t, sys.rhs (γ s) (u s)

theorem isCompleteOn_def (sys : ControlAffineODE n k m) (M : Set (Fin n → ℝ)) :
    sys.IsCompleteOn M =
      (∀ u : ℝ → Fin k → ℝ, Measurable u → (∃ B : ℝ, ∀ t : ℝ, ‖u t‖ ≤ B) →
        ∀ x₀ ∈ M, ∃ γ : ℝ → Fin n → ℝ, Continuous γ ∧ γ 0 = x₀ ∧ (∀ t : ℝ, γ t ∈ M) ∧
          ∀ t : ℝ, γ t = x₀ + ∫ s in (0 : ℝ)..t, sys.rhs (γ s) (u s)) := rfl

/-! ### Distinguishability, indistinguishability sets, and observability notions -/

/-- Two states `x₀, x₁` are `U`-distinguishable for `sys` if some bounded measurable control on
`[0, T]` generates Carathéodory trajectories in `U` from `x₀` and `x₁` whose outputs disagree at
some time `t ∈ [0, T]`. -/
@[expose] def DistinguishableOn (sys : ControlAffineODE n k m) (U : Set (Fin n → ℝ))
    (x₀ x₁ : Fin n → ℝ) : Prop :=
  ∃ (T : ℝ) (u : ℝ → Fin k → ℝ) (γ₀ γ₁ : ℝ → Fin n → ℝ),
    IsBoundedMeasurableInputOn u T ∧ sys.IsTrajectoryOn u γ₀ x₀ U T ∧
      sys.IsTrajectoryOn u γ₁ x₁ U T ∧ ∃ t ∈ Set.Icc 0 T, sys.output (γ₀ t) ≠ sys.output (γ₁ t)

theorem distinguishableOn_def (sys : ControlAffineODE n k m) (U : Set (Fin n → ℝ))
    (x₀ x₁ : Fin n → ℝ) : sys.DistinguishableOn U x₀ x₁ =
      ∃ (T : ℝ) (u : ℝ → Fin k → ℝ) (γ₀ γ₁ : ℝ → Fin n → ℝ),
        IsBoundedMeasurableInputOn u T ∧ sys.IsTrajectoryOn u γ₀ x₀ U T ∧
          sys.IsTrajectoryOn u γ₁ x₁ U T ∧
          ∃ t ∈ Set.Icc 0 T, sys.output (γ₀ t) ≠ sys.output (γ₁ t) := rfl

/-- Symmetry of `U`-distinguishability. -/
theorem DistinguishableOn.symm {sys : ControlAffineODE n k m} {U : Set (Fin n → ℝ)}
    {x₀ x₁ : Fin n → ℝ} (h : sys.DistinguishableOn U x₀ x₁) : sys.DistinguishableOn U x₁ x₀ :=
  let ⟨T, u, γ₀, γ₁, hu, hγ₀, hγ₁, t, ht, hne⟩ := h; ⟨T, u, γ₁, γ₀, hu, hγ₁, hγ₀, t, ht, hne.symm⟩

/-- Monotonicity of `DistinguishableOn` with respect to `V ⊆ U`. -/
theorem DistinguishableOn.mono {sys : ControlAffineODE n k m} {V U : Set (Fin n → ℝ)}
    {x₀ x₁ : Fin n → ℝ} (h : sys.DistinguishableOn V x₀ x₁) (hVU : V ⊆ U) :
    sys.DistinguishableOn U x₀ x₁ :=
  let ⟨T, u, γ₀, γ₁, hu, hγ₀, hγ₁, ht⟩ := h
  ⟨T, u, γ₀, γ₁, hu, hγ₀.mono_set hVU, hγ₁.mono_set hVU, ht⟩

/-- Instantaneous `U`-distinguishability when `x₀, x₁ ∈ U` already produce distinct outputs. -/
theorem distinguishableOn_of_output_ne {sys : ControlAffineODE n k m} {U : Set (Fin n → ℝ)}
    {x₀ x₁ : Fin n → ℝ} (hx₀ : x₀ ∈ U) (hx₁ : x₁ ∈ U) (hne : sys.output x₀ ≠ sys.output x₁) :
    sys.DistinguishableOn U x₀ x₁ :=
  ⟨0, fun _ ↦ 0, fun _ ↦ x₀, fun _ ↦ x₁, isBoundedMeasurableInputOn_const 0 0,
    (sys.isTrajectoryOn_zero _ x₀ U).mpr hx₀, (sys.isTrajectoryOn_zero _ x₁ U).mpr hx₁,
    0, by simp, hne⟩

/-- Irreflexivity of `U`-distinguishability for a real-analytic system on open `M ⊇ U`. -/
theorem not_distinguishableOn_self {sys : ControlAffineODE n k m} {M U : Set (Fin n → ℝ)}
    (hM : IsOpen M) (hsys : sys.IsAnalyticOn M) (hUM : U ⊆ M) (x₀ : Fin n → ℝ) :
    ¬ sys.DistinguishableOn U x₀ x₀ := by
  rintro ⟨T, u, γ₀, γ₁, hu, hγ₀, hγ₁, t, ht, hne⟩
  exact hne (congrArg sys.output (hγ₀.eqOn_of_isAnalyticOn hM hsys hUM hu hγ₁ ht))

private lemma exists_pos_hasDerivAt_single {sys : ControlAffineODE n k m}
    {M V : Set (Fin n → ℝ)} {z : Fin n → ℝ} (hM : IsOpen M) (hsys : sys.IsAnalyticOn M)
    (hV : IsOpen V) (hVM : V ⊆ M) (hz : z ∈ V) (u₀ : Fin k → ℝ) :
    ∃ (δ : ℝ) (γ : ℝ → Fin n → ℝ), 0 < δ ∧ γ 0 = z ∧
      ∀ t ∈ Set.Icc 0 δ, γ t ∈ V ∧ HasDerivAt γ (sys.rhs (γ t) u₀) t := by
  have hv : ContDiffOn ℝ ((⊤ : ℕ∞) + 1) (fun x ↦ sys.rhs x u₀) M :=
    (hsys.rhs_const u₀).contDiffOn_of_completeSpace
  obtain ⟨Φ, hΦ_smooth, hΦ0, -, hΦ_deriv⟩ :=
    ODE.exists_contDiffAt_localFlow (fun x ↦ sys.rhs x u₀) hv (hM.mem_nhds (hVM hz))
  have htends : Filter.Tendsto (fun t : ℝ ↦ (z, t)) (𝓝 0) (𝓝 (z, 0)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hV_ev : ∀ᶠ t in 𝓝 (0 : ℝ), Φ z t ∈ V :=
    (hΦ_smooth.continuousAt.comp (f := fun t : ℝ ↦ (z, t)) htends).eventually_mem
      (by simpa only [Function.comp_apply, hΦ0 z] using hV.mem_nhds hz)
  obtain ⟨r, hr, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hV_ev.and (htends.eventually hΦ_deriv))
  refine ⟨r / 2, Φ z, half_pos hr, hΦ0 z, fun t ht ↦ hball t ?_⟩
  rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg ht.1]; linarith [ht.2]

private lemma exists_pos_hasDerivAt_pair {sys : ControlAffineODE n k m}
    {M V : Set (Fin n → ℝ)} {z₀ z₁ : Fin n → ℝ} (hM : IsOpen M) (hsys : sys.IsAnalyticOn M)
    (hV : IsOpen V) (hVM : V ⊆ M) (hz₀ : z₀ ∈ V) (hz₁ : z₁ ∈ V) (u₀ : Fin k → ℝ) :
    ∃ (τ : ℝ) (γ₀ γ₁ : ℝ → Fin n → ℝ), 0 < τ ∧ γ₀ 0 = z₀ ∧ γ₁ 0 = z₁ ∧
      (∀ t ∈ Set.Icc 0 τ, HasDerivAt γ₀ (sys.rhs (γ₀ t) u₀) t ∧
        HasDerivAt γ₁ (sys.rhs (γ₁ t) u₀) t) ∧
      sys.IsTrajectoryOn (fun _ ↦ u₀) γ₀ z₀ V τ ∧
      sys.IsTrajectoryOn (fun _ ↦ u₀) γ₁ z₁ V τ := by
  obtain ⟨δ₀, γ₀, hδ₀, hγ₀0, hγ₀⟩ := exists_pos_hasDerivAt_single hM hsys hV hVM hz₀ u₀
  obtain ⟨δ₁, γ₁, hδ₁, hγ₁0, hγ₁⟩ := exists_pos_hasDerivAt_single hM hsys hV hVM hz₁ u₀
  have hτ : 0 < min δ₀ δ₁ := lt_min hδ₀ hδ₁
  have hrhs_cont : ContinuousOn (fun x ↦ sys.rhs x u₀) V :=
    ((hsys.rhs_const u₀).mono hVM).continuousOn
  have hsub₀ : Set.Icc 0 (min δ₀ δ₁) ⊆ Set.Icc 0 δ₀ :=
    Set.Icc_subset_Icc_right (min_le_left δ₀ δ₁)
  have hsub₁ : Set.Icc 0 (min δ₀ δ₁) ⊆ Set.Icc 0 δ₁ :=
    Set.Icc_subset_Icc_right (min_le_right δ₀ δ₁)
  exact ⟨min δ₀ δ₁, γ₀, γ₁, hτ, hγ₀0, hγ₁0,
    fun t ht ↦ ⟨(hγ₀ t (hsub₀ ht)).2, (hγ₁ t (hsub₁ ht)).2⟩,
    isTrajectoryOn_of_hasDerivWithinAt_const hτ.le hγ₀0 (fun t ht ↦ (hγ₀ t (hsub₀ ht)).1)
      hrhs_cont (fun t ht ↦ (hγ₀ t (hsub₀ ht)).2.hasDerivWithinAt),
    isTrajectoryOn_of_hasDerivWithinAt_const hτ.le hγ₁0 (fun t ht ↦ (hγ₁ t (hsub₁ ht)).1)
      hrhs_cont (fun t ht ↦ (hγ₁ t (hsub₁ ht)).2.hasDerivWithinAt)⟩

/-- Positive-horizon equivalence of `U`-distinguishability for a real-analytic control-affine
system on an open subset `U ⊆ M`. -/
theorem distinguishableOn_iff_pos_horizon {sys : ControlAffineODE n k m}
    {M U : Set (Fin n → ℝ)} {x₀ x₁ : Fin n → ℝ} (hU : IsOpen U) (hM : IsOpen M)
    (hUM : U ⊆ M) (hx₀ : x₀ ∈ U) (hx₁ : x₁ ∈ U) (hsys : sys.IsAnalyticOn M) :
    sys.DistinguishableOn U x₀ x₁ ↔
      ∃ (T : ℝ) (u : ℝ → Fin k → ℝ) (γ₀ γ₁ : ℝ → Fin n → ℝ),
        0 < T ∧ IsBoundedMeasurableInputOn u T ∧
          sys.IsTrajectoryOn u γ₀ x₀ U T ∧ sys.IsTrajectoryOn u γ₁ x₁ U T ∧
          ∃ t ∈ Set.Icc 0 T, sys.output (γ₀ t) ≠ sys.output (γ₁ t) := by
  refine ⟨fun h ↦ ?_, fun ⟨T, u, γ₀, γ₁, _, hu, hγ₀, hγ₁, ht⟩ ↦ ⟨T, u, γ₀, γ₁, hu, hγ₀, hγ₁, ht⟩⟩
  obtain ⟨T, u, γ₀, γ₁, hu, hγ₀, hγ₁, t, ht, hne⟩ := h
  rcases hγ₀.1.eq_or_lt with rfl | hTpos
  · rw [le_antisymm ht.2 ht.1, hγ₀.2.2.1, hγ₁.2.2.1] at hne
    obtain ⟨τ, η₀, η₁, hτ, hη₀0, hη₁0, -, htr₀, htr₁⟩ :=
      exists_pos_hasDerivAt_pair hM hsys hU hUM hx₀ hx₁ 0
    exact ⟨τ, fun _ ↦ 0, η₀, η₁, hτ, isBoundedMeasurableInputOn_const 0 τ, htr₀, htr₁,
      0, ⟨le_rfl, hτ.le⟩, by rwa [hη₀0, hη₁0]⟩
  · exact ⟨T, u, γ₀, γ₁, hTpos, hu, hγ₀, hγ₁, t, ht, hne⟩

/-- The `U`-indistinguishability set $I(x_0, U)$ of states in `U` that are not `U`-distinguishable
from `x₀`. -/
@[expose] def indistinguishableSet (sys : ControlAffineODE n k m) (x₀ : Fin n → ℝ)
    (U : Set (Fin n → ℝ)) : Set (Fin n → ℝ) := {x₁ ∈ U | ¬ sys.DistinguishableOn U x₀ x₁}

theorem indistinguishableSet_def (sys : ControlAffineODE n k m) (x₀ : Fin n → ℝ)
    (U : Set (Fin n → ℝ)) :
    sys.indistinguishableSet x₀ U = {x₁ ∈ U | ¬ sys.DistinguishableOn U x₀ x₁} := rfl

@[simp, grind =] theorem mem_indistinguishableSet_iff {sys : ControlAffineODE n k m}
    {x₀ x₁ : Fin n → ℝ} {U : Set (Fin n → ℝ)} :
    x₁ ∈ sys.indistinguishableSet x₀ U ↔ x₁ ∈ U ∧ ¬ sys.DistinguishableOn U x₀ x₁ := Iff.rfl

/-- Every `x₀ ∈ U` belongs to its own `U`-indistinguishability set when `sys` is real-analytic on
an open superset `M ⊇ U`. -/
theorem self_mem_indistinguishableSet {sys : ControlAffineODE n k m} {M U : Set (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} (hM : IsOpen M) (hsys : sys.IsAnalyticOn M) (hUM : U ⊆ M) (hx₀ : x₀ ∈ U) :
    x₀ ∈ sys.indistinguishableSet x₀ U := ⟨hx₀, not_distinguishableOn_self hM hsys hUM x₀⟩

/-- For `V ⊆ U`, intersecting `I(x₀, U)` with `V` is contained in `I(x₀, V)`. -/
theorem indistinguishableSet_inter_subset {sys : ControlAffineODE n k m} {x₀ : Fin n → ℝ}
    {V U : Set (Fin n → ℝ)} (hVU : V ⊆ U) :
    sys.indistinguishableSet x₀ U ∩ V ⊆ sys.indistinguishableSet x₀ V :=
  fun _ ⟨⟨_, hnd⟩, hxV⟩ ↦ ⟨hxV, fun hd ↦ hnd (hd.mono hVU)⟩

/-- Trajectory concatenation invariance of indistinguishability: if `x₁ ∈ I(x₀, V)` and `γ₀, γ₁`
are Carathéodory trajectories in `V` on `[0, τ]` under the same bounded measurable input `u`, then
`γ₁ t ∈ I(γ₀ t, V)` for every `t ∈ [0, τ]`. -/
theorem mem_indistinguishableSet_of_isTrajectoryOn {sys : ControlAffineODE n k m}
    {V : Set (Fin n → ℝ)} {x₀ x₁ : Fin n → ℝ} {u : ℝ → Fin k → ℝ} {γ₀ γ₁ : ℝ → Fin n → ℝ}
    {τ : ℝ} (hd : ContinuousOn sys.drift V) (hc : ∀ i : Fin k, ContinuousOn (sys.control i) V)
    (hx₁ : x₁ ∈ sys.indistinguishableSet x₀ V) (hu : IsBoundedMeasurableInputOn u τ)
    (hγ₀ : sys.IsTrajectoryOn u γ₀ x₀ V τ) (hγ₁ : sys.IsTrajectoryOn u γ₁ x₁ V τ) :
    ∀ t ∈ Set.Icc 0 τ, γ₁ t ∈ sys.indistinguishableSet (γ₀ t) V := by
  intro t₁ ht₁; refine ⟨hγ₁.2.2.2.1 t₁ ht₁, ?_⟩
  rintro ⟨T₂, u₂, η₀, η₁, hu₂, hη₀, hη₁, s, hs, hne⟩; apply hx₁.2
  have hu₁ : IsBoundedMeasurableInputOn u t₁ := hu.mono ht₁.2
  refine ⟨t₁ + T₂, fun t ↦ if t ≤ t₁ then u t else u₂ (t - t₁),
    fun t ↦ if t ≤ t₁ then γ₀ t else η₀ (t - t₁),
    fun t ↦ if t ≤ t₁ then γ₁ t else η₁ (t - t₁),
    hu₁.piecewise_shift hu₂, (hγ₀.mono_time ht₁).append hd hc hu₁ hu₂ hη₀,
    (hγ₁.mono_time ht₁).append hd hc hu₁ hu₂ hη₁,
    t₁ + s, ⟨by linarith [ht₁.1, hs.1], by linarith [hs.2]⟩, ?_⟩
  rcases hs.1.eq_or_lt with rfl | hs_pos
  · simpa [hη₀.2.2.1, hη₁.2.2.1] using hne
  · have hnot : ¬ t₁ + s ≤ t₁ := by linarith
    simpa [hnot] using hne

/-- Global observability of `sys` at `x₀` on `M`: `x₀ ∈ M` and $I(x_0, M) = \{x_0\}$. -/
@[expose] def IsObservableAt (sys : ControlAffineODE n k m) (M : Set (Fin n → ℝ))
    (x₀ : Fin n → ℝ) : Prop := x₀ ∈ M ∧ sys.indistinguishableSet x₀ M = {x₀}

theorem isObservableAt_def (sys : ControlAffineODE n k m) (M : Set (Fin n → ℝ))
    (x₀ : Fin n → ℝ) :
    sys.IsObservableAt M x₀ = (x₀ ∈ M ∧ sys.indistinguishableSet x₀ M = {x₀}) := rfl

@[simp, grind =] theorem isObservableAt_iff {sys : ControlAffineODE n k m}
    {M : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ} :
    sys.IsObservableAt M x₀ ↔ x₀ ∈ M ∧ sys.indistinguishableSet x₀ M = {x₀} := Iff.rfl

/-- Local observability of `sys` at `x₀` on `M`: for every open neighborhood `U ⊆ M` of `x₀`,
$I(x_0, U) = \{x_0\}$. -/
@[expose] def IsLocallyObservableAt (sys : ControlAffineODE n k m) (M : Set (Fin n → ℝ))
    (x₀ : Fin n → ℝ) : Prop :=
  x₀ ∈ M ∧ ∀ U : Set (Fin n → ℝ), IsOpen U → U ⊆ M → x₀ ∈ U →
    sys.indistinguishableSet x₀ U = {x₀}

theorem isLocallyObservableAt_def (sys : ControlAffineODE n k m) (M : Set (Fin n → ℝ))
    (x₀ : Fin n → ℝ) : sys.IsLocallyObservableAt M x₀ =
      (x₀ ∈ M ∧ ∀ U : Set (Fin n → ℝ), IsOpen U → U ⊆ M → x₀ ∈ U →
        sys.indistinguishableSet x₀ U = {x₀}) := rfl

@[grind =] theorem isLocallyObservableAt_iff {sys : ControlAffineODE n k m}
    {M : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ} : sys.IsLocallyObservableAt M x₀ ↔
      x₀ ∈ M ∧ ∀ U : Set (Fin n → ℝ), IsOpen U → U ⊆ M → x₀ ∈ U →
        sys.indistinguishableSet x₀ U = {x₀} := Iff.rfl

/-- Weak observability of `sys` at `x₀` on `M`: there exists an open neighborhood `U ⊆ M` of `x₀`
such that $I(x_0, M) \cap U = \{x_0\}$. -/
@[expose] def IsWeaklyObservableAt (sys : ControlAffineODE n k m) (M : Set (Fin n → ℝ))
    (x₀ : Fin n → ℝ) : Prop :=
  x₀ ∈ M ∧ ∃ U : Set (Fin n → ℝ), IsOpen U ∧ U ⊆ M ∧ x₀ ∈ U ∧
    sys.indistinguishableSet x₀ M ∩ U = {x₀}

theorem isWeaklyObservableAt_def (sys : ControlAffineODE n k m) (M : Set (Fin n → ℝ))
    (x₀ : Fin n → ℝ) : sys.IsWeaklyObservableAt M x₀ =
      (x₀ ∈ M ∧ ∃ U : Set (Fin n → ℝ), IsOpen U ∧ U ⊆ M ∧ x₀ ∈ U ∧
        sys.indistinguishableSet x₀ M ∩ U = {x₀}) := rfl

@[grind =] theorem isWeaklyObservableAt_iff {sys : ControlAffineODE n k m}
    {M : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ} : sys.IsWeaklyObservableAt M x₀ ↔
      x₀ ∈ M ∧ ∃ U : Set (Fin n → ℝ), IsOpen U ∧ U ⊆ M ∧ x₀ ∈ U ∧
        sys.indistinguishableSet x₀ M ∩ U = {x₀} := Iff.rfl

/-- Local weak observability of `sys` at `x₀` on `M`: there exists an open neighborhood `U ⊆ M`
of `x₀` such that $I(x_0, V) = \{x_0\}$ for every open neighborhood `V ⊆ U` of `x₀`. -/
@[expose] def IsLocallyWeaklyObservableAt (sys : ControlAffineODE n k m) (M : Set (Fin n → ℝ))
    (x₀ : Fin n → ℝ) : Prop :=
  x₀ ∈ M ∧ ∃ U : Set (Fin n → ℝ), IsOpen U ∧ U ⊆ M ∧ x₀ ∈ U ∧
    ∀ V : Set (Fin n → ℝ), IsOpen V → V ⊆ U → x₀ ∈ V → sys.indistinguishableSet x₀ V = {x₀}

theorem isLocallyWeaklyObservableAt_def (sys : ControlAffineODE n k m) (M : Set (Fin n → ℝ))
    (x₀ : Fin n → ℝ) : sys.IsLocallyWeaklyObservableAt M x₀ =
      (x₀ ∈ M ∧ ∃ U : Set (Fin n → ℝ), IsOpen U ∧ U ⊆ M ∧ x₀ ∈ U ∧
        ∀ V : Set (Fin n → ℝ), IsOpen V → V ⊆ U → x₀ ∈ V →
          sys.indistinguishableSet x₀ V = {x₀}) := rfl

@[grind =] theorem isLocallyWeaklyObservableAt_iff {sys : ControlAffineODE n k m}
    {M : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ} : sys.IsLocallyWeaklyObservableAt M x₀ ↔
      x₀ ∈ M ∧ ∃ U : Set (Fin n → ℝ), IsOpen U ∧ U ⊆ M ∧ x₀ ∈ U ∧
        ∀ V : Set (Fin n → ℝ), IsOpen V → V ⊆ U → x₀ ∈ V →
          sys.indistinguishableSet x₀ V = {x₀} := Iff.rfl

/-- Generic local weak observability of `sys` on `M`: there exists an open subset `W ⊆ M` dense in
`M` (`M ⊆ closure W`) such that `sys` is locally weakly observable on `M` at every `x ∈ W`. -/
@[expose] def IsGenericallyLocallyWeaklyObservable (sys : ControlAffineODE n k m)
    (M : Set (Fin n → ℝ)) : Prop :=
  ∃ W : Set (Fin n → ℝ), IsOpen W ∧ W ⊆ M ∧ M ⊆ closure W ∧
    ∀ x ∈ W, sys.IsLocallyWeaklyObservableAt M x

theorem isGenericallyLocallyWeaklyObservable_def (sys : ControlAffineODE n k m)
    (M : Set (Fin n → ℝ)) : sys.IsGenericallyLocallyWeaklyObservable M =
      ∃ W : Set (Fin n → ℝ), IsOpen W ∧ W ⊆ M ∧ M ⊆ closure W ∧
        ∀ x ∈ W, sys.IsLocallyWeaklyObservableAt M x := rfl

@[grind =] theorem isGenericallyLocallyWeaklyObservable_iff {sys : ControlAffineODE n k m}
    {M : Set (Fin n → ℝ)} : sys.IsGenericallyLocallyWeaklyObservable M ↔
      ∃ W : Set (Fin n → ℝ), IsOpen W ∧ W ⊆ M ∧ M ⊆ closure W ∧
        ∀ x ∈ W, sys.IsLocallyWeaklyObservableAt M x := Iff.rfl

/-- On an open state domain `M`, local observability at `x₀` implies observability at `x₀`. -/
theorem IsLocallyObservableAt.isObservableAt {sys : ControlAffineODE n k m}
    {M : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ} (hM : IsOpen M)
    (h : sys.IsLocallyObservableAt M x₀) : sys.IsObservableAt M x₀ :=
  ⟨h.1, h.2 M hM Set.Subset.rfl h.1⟩

/-- On an open state domain `M`, local observability at `x₀` implies local weak observability. -/
theorem IsLocallyObservableAt.isLocallyWeaklyObservableAt {sys : ControlAffineODE n k m}
    {M : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ} (hM : IsOpen M)
    (h : sys.IsLocallyObservableAt M x₀) : sys.IsLocallyWeaklyObservableAt M x₀ :=
  ⟨h.1, M, hM, Set.Subset.rfl, h.1, fun V hV hVM hxV ↦ h.2 V hV hVM hxV⟩

/-- On an open state domain `M`, observability at `x₀` implies weak observability at `x₀`. -/
theorem IsObservableAt.isWeaklyObservableAt {sys : ControlAffineODE n k m}
    {M : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ} (hM : IsOpen M)
    (h : sys.IsObservableAt M x₀) : sys.IsWeaklyObservableAt M x₀ :=
  ⟨h.1, M, hM, Set.Subset.rfl, h.1, by rw [h.2, Set.singleton_inter_of_mem h.1]⟩

/-- For a real-analytic system on open `M`, local weak observability implies weak observability. -/
theorem IsLocallyWeaklyObservableAt.isWeaklyObservableAt {sys : ControlAffineODE n k m}
    {M : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ} (hM : IsOpen M) (hsys : sys.IsAnalyticOn M)
    (h : sys.IsLocallyWeaklyObservableAt M x₀) : sys.IsWeaklyObservableAt M x₀ := by
  obtain ⟨hxM, U, hU, hUM, hxU, hV⟩ := h
  refine ⟨hxM, U, hU, hUM, hxU, Set.Subset.antisymm ?_ ?_⟩
  · rw [← hV U hU Set.Subset.rfl hxU]; exact sys.indistinguishableSet_inter_subset hUM
  · rw [Set.singleton_subset_iff]
    exact ⟨sys.self_mem_indistinguishableSet hM hsys Set.Subset.rfl hxM, hxU⟩

end SystemDefs

end ControlAffineODE

/-! ### Separation witness on `Fin 1`: stationary dynamics with quadratic readout -/

/-- Stationary scalar autonomous system $\dot{x} = 0$, $y = x^2$ on $\mathbb{R}^1$, separating
weak and local weak observability from global and local observability at `![1]`. -/
@[expose] def quadReadoutSystem : ControlAffineODE 1 0 1 :=
  ControlAffineODE.autonomous 0 fun x ↦ ![(x 0) ^ 2]

theorem quadReadoutSystem_def :
    quadReadoutSystem = ControlAffineODE.autonomous 0 fun x ↦ ![(x 0) ^ 2] := rfl

/-- `PaperLib.Dynamics.quadReadoutSystem` is real-analytic on all of `ℝ¹`. -/
theorem isAnalyticOn_quadReadoutSystem : quadReadoutSystem.IsAnalyticOn Set.univ := by
  rw [quadReadoutSystem, ControlAffineODE.isAnalyticOn_autonomous_iff]
  refine ⟨analyticOnNhd_const, analyticOnNhd_pi_iff.mpr fun i ↦ ?_⟩
  fin_cases i
  let p : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  simpa [p, Matrix.cons_val_zero, pow_two] using
    (p.analyticOnNhd Set.univ).mul (p.analyticOnNhd Set.univ)

private lemma eq_init_of_isTrajectoryOn_quadReadoutSystem {u : ℝ → Fin 0 → ℝ}
    {γ : ℝ → Fin 1 → ℝ} {x₀ : Fin 1 → ℝ} {U : Set (Fin 1 → ℝ)} {T t : ℝ}
    (hγ : quadReadoutSystem.IsTrajectoryOn u γ x₀ U T) (ht : t ∈ Set.Icc 0 T) : γ t = x₀ := by
  simpa [quadReadoutSystem] using hγ.2.2.2.2 t ht

/-- `PaperLib.Dynamics.quadReadoutSystem` is locally weakly observable at `![1]` on `Set.univ`. -/
theorem isLocallyWeaklyObservableAt_quadReadoutSystem_one :
    quadReadoutSystem.IsLocallyWeaklyObservableAt Set.univ ![1] := by
  refine ⟨Set.mem_univ _, {x | 0 < x 0}, isOpen_lt continuous_const (continuous_apply 0),
    Set.subset_univ _, by simp, fun V _ hVU hxV ↦ Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    have hxpos : 0 < x 0 := hVU hx.1
    have hsq : (1 : ℝ) ^ 2 = (x 0) ^ 2 := by
      by_contra hne
      exact hx.2 (quadReadoutSystem.distinguishableOn_of_output_ne hxV hx.1 fun hout ↦
        hne (by simpa [quadReadoutSystem] using congr_fun hout 0))
    have hx1 : x 0 = 1 := by nlinarith
    ext i; fin_cases i; simpa using hx1
  · rw [Set.singleton_subset_iff]
    exact quadReadoutSystem.self_mem_indistinguishableSet isOpen_univ
      isAnalyticOn_quadReadoutSystem (Set.subset_univ _) hxV

/-- `PaperLib.Dynamics.quadReadoutSystem` is weakly observable at `![1]` on `Set.univ`. -/
theorem isWeaklyObservableAt_quadReadoutSystem_one :
    quadReadoutSystem.IsWeaklyObservableAt Set.univ ![1] :=
  isLocallyWeaklyObservableAt_quadReadoutSystem_one.isWeaklyObservableAt isOpen_univ
    isAnalyticOn_quadReadoutSystem

/-- The antipodal state `![-1]` is indistinguishable from `![1]` on `Set.univ` for
`PaperLib.Dynamics.quadReadoutSystem`. -/
theorem neg_one_mem_indistinguishableSet_quadReadoutSystem_one :
    ![-1] ∈ quadReadoutSystem.indistinguishableSet ![1] Set.univ := by
  refine ⟨Set.mem_univ _, ?_⟩
  rintro ⟨T, u, γ₀, γ₁, -, hγ₀, hγ₁, t, ht, hne⟩
  rw [eq_init_of_isTrajectoryOn_quadReadoutSystem hγ₀ ht,
    eq_init_of_isTrajectoryOn_quadReadoutSystem hγ₁ ht] at hne
  exact hne (by simp [quadReadoutSystem])

/-- `PaperLib.Dynamics.quadReadoutSystem` is not observable at `![1]` on `Set.univ`. -/
theorem not_isObservableAt_quadReadoutSystem_one :
    ¬ quadReadoutSystem.IsObservableAt Set.univ ![1] := by
  intro h
  have hmem := neg_one_mem_indistinguishableSet_quadReadoutSystem_one
  rw [h.2, Set.mem_singleton_iff] at hmem
  have h0 := congr_fun hmem 0; norm_num at h0

/-- `PaperLib.Dynamics.quadReadoutSystem` is not locally observable at `![1]` on `Set.univ`. -/
theorem not_isLocallyObservableAt_quadReadoutSystem_one :
    ¬ quadReadoutSystem.IsLocallyObservableAt Set.univ ![1] :=
  fun h ↦ not_isObservableAt_quadReadoutSystem_one (h.isObservableAt isOpen_univ)

/-! ### Lie derivatives, observation space $\mathcal{H}$, codistribution $d\mathcal{H}$, and NOM -/

section LieDerivatives
variable {n m : ℕ}

/-- Directional (Lie) derivative $(L_f \varphi)(x) = D\varphi(x)(f(x))$ of a scalar function
$\varphi : \mathbb{R}^n \to \mathbb{R}$ along a vector field $f : \mathbb{R}^n \to \mathbb{R}^n$. -/
@[expose] noncomputable def lieDerivVec (f : (Fin n → ℝ) → (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ := fderiv ℝ φ x (f x)

theorem lieDerivVec_def (f : (Fin n → ℝ) → (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) :
    lieDerivVec f φ = fun x ↦ fderiv ℝ φ x (f x) := rfl

@[simp, grind =] theorem lieDerivVec_apply (f : (Fin n → ℝ) → (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : lieDerivVec f φ x = fderiv ℝ φ x (f x) := rfl

@[simp] theorem lieDerivVec_zero_left (φ : (Fin n → ℝ) → ℝ) :
    lieDerivVec (0 : (Fin n → ℝ) → (Fin n → ℝ)) φ = 0 := by ext x; simp

/-- Additivity of `PaperLib.Dynamics.lieDerivVec` in the vector field argument. -/
theorem lieDerivVec_add_left (f₁ f₂ : (Fin n → ℝ) → (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    lieDerivVec (f₁ + f₂) φ x = lieDerivVec f₁ φ x + lieDerivVec f₂ φ x := by simp [map_add]

/-- Scalar-multiplication linearity of `PaperLib.Dynamics.lieDerivVec` in the vector field. -/
theorem lieDerivVec_smul_left (c : ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : lieDerivVec (c • f) φ x = c * lieDerivVec f φ x := by simp [map_smul]

/-- Finite-sum linearity of `PaperLib.Dynamics.lieDerivVec` in the vector field argument. -/
theorem lieDerivVec_sum_left {ι : Type*} (s : Finset ι) (F : ι → (Fin n → ℝ) → (Fin n → ℝ))
    (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    lieDerivVec (fun y ↦ ∑ a ∈ s, F a y) φ x = ∑ a ∈ s, lieDerivVec (F a) φ x := by simp [map_sum]

/-- Additivity of `PaperLib.Dynamics.lieDerivVec` in differentiable scalar functions at `x`. -/
theorem lieDerivVec_add_right (f : (Fin n → ℝ) → (Fin n → ℝ)) {φ₁ φ₂ : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (h₁ : DifferentiableAt ℝ φ₁ x) (h₂ : DifferentiableAt ℝ φ₂ x) :
    lieDerivVec f (φ₁ + φ₂) x = lieDerivVec f φ₁ x + lieDerivVec f φ₂ x := by
  simp [fderiv_add h₁ h₂]

/-- Scalar homogeneity of `PaperLib.Dynamics.lieDerivVec` in a differentiable function at `x`. -/
theorem lieDerivVec_smul_right (f : (Fin n → ℝ) → (Fin n → ℝ)) (c : ℝ) {φ : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (h : DifferentiableAt ℝ φ x) :
    lieDerivVec f (c • φ) x = c * lieDerivVec f φ x := by simp [fderiv_const_smul h]

/-- Real analyticity is preserved by scalar Lie differentiation `PaperLib.Dynamics.lieDerivVec`. -/
theorem analyticOnNhd_lieDerivVec {f : (Fin n → ℝ) → (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    {M : Set (Fin n → ℝ)} (hf : AnalyticOnNhd ℝ f M) (hφ : AnalyticOnNhd ℝ φ M) :
    AnalyticOnNhd ℝ (lieDerivVec f φ) M := fun x hx ↦
  ((ContinuousLinearMap.id ℝ ((Fin n → ℝ) →L[ℝ] ℝ)).analyticAt_bilinear
    (fderiv ℝ φ x, f x)).comp₂ (hφ.fderiv x hx) (hf x hx)

/-- Directional (Lie) derivative $(L_f g)(x) = Dg(x)(f(x))$ of a vector-valued map
$g : \mathbb{R}^n \to \mathbb{R}^m$ along a vector field $f : \mathbb{R}^n \to \mathbb{R}^n$. -/
@[expose]
noncomputable def lieDerivMap (f : (Fin n → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) : Fin m → ℝ := fderiv ℝ g x (f x)

theorem lieDerivMap_def (f : (Fin n → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ)) :
    lieDerivMap f g = fun x ↦ fderiv ℝ g x (f x) := rfl

@[simp, grind =] theorem lieDerivMap_apply (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) : lieDerivMap f g x = fderiv ℝ g x (f x) := rfl

@[simp] theorem lieDerivMap_zero_left (g : (Fin n → ℝ) → (Fin m → ℝ)) :
    lieDerivMap (0 : (Fin n → ℝ) → (Fin n → ℝ)) g = 0 := by ext x ℓ; simp

/-- Coordinatewise agreement `(lieDerivMap f g x) ℓ = lieDerivVec f (fun y ↦ g y ℓ) x` when `g` is
differentiable at `x`. -/
theorem lieDerivMap_apply_eq_lieDerivVec (f : (Fin n → ℝ) → (Fin n → ℝ))
    {g : (Fin n → ℝ) → (Fin m → ℝ)} {x : Fin n → ℝ} (hg : DifferentiableAt ℝ g x) (ℓ : Fin m) :
    lieDerivMap f g x ℓ = lieDerivVec f (fun y ↦ g y ℓ) x := by
  have hcomp : (fun y ↦ g y ℓ) = ContinuousLinearMap.proj (R := ℝ) ℓ ∘ g := rfl
  rw [lieDerivVec_apply, hcomp, fderiv_comp x (ContinuousLinearMap.differentiableAt _) hg,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, lieDerivMap_apply]

/-- Additivity of `PaperLib.Dynamics.lieDerivMap` in the vector field argument. -/
theorem lieDerivMap_add_left (f₁ f₂ : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    lieDerivMap (f₁ + f₂) g x = lieDerivMap f₁ g x + lieDerivMap f₂ g x := by simp [map_add]

/-- Scalar-multiplication linearity of `PaperLib.Dynamics.lieDerivMap` in the vector field. -/
theorem lieDerivMap_smul_left (c : ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    lieDerivMap (c • f) g x = c • lieDerivMap f g x := by simp [map_smul]

/-- Finite-sum linearity of `PaperLib.Dynamics.lieDerivMap` in the vector field argument. -/
theorem lieDerivMap_sum_left {ι : Type*} (s : Finset ι) (F : ι → (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    lieDerivMap (fun y ↦ ∑ a ∈ s, F a y) g x = ∑ a ∈ s, lieDerivMap (F a) g x := by simp [map_sum]

/-- Finite-sum linearity of `PaperLib.Dynamics.lieDerivMap` in differentiable maps `G a` at `x`. -/
theorem lieDerivMap_sum_right {ι : Type*} (f : (Fin n → ℝ) → (Fin n → ℝ)) (s : Finset ι)
    {G : ι → (Fin n → ℝ) → (Fin m → ℝ)} {x : Fin n → ℝ}
    (hG : ∀ a ∈ s, DifferentiableAt ℝ (G a) x) :
    lieDerivMap f (fun y ↦ ∑ a ∈ s, G a y) x = ∑ a ∈ s, lieDerivMap f (G a) x := by
  simp [fderiv_fun_sum hG]

/-- Real analyticity is preserved by vector-valued Lie differentiation
`PaperLib.Dynamics.lieDerivMap`. -/
theorem analyticOnNhd_lieDerivMap {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ)} {M : Set (Fin n → ℝ)} (hf : AnalyticOnNhd ℝ f M)
    (hg : AnalyticOnNhd ℝ g M) : AnalyticOnNhd ℝ (lieDerivMap f g) M := fun x hx ↦
  ((ContinuousLinearMap.id ℝ ((Fin n → ℝ) →L[ℝ] (Fin m → ℝ))).analyticAt_bilinear
    (fderiv ℝ g x, f x)).comp₂ (hg.fderiv x hx) (hf x hx)

/-- Iterated scalar Lie derivative $L_f^r \varphi$ along a vector field `f`, with
$L_f^0 \varphi = \varphi$ and $L_f^{r+1} \varphi = L_f(L_f^r \varphi)$. -/
@[expose] noncomputable def iterLieDerivVec (f : (Fin n → ℝ) → (Fin n → ℝ)) :
    ℕ → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | 0, φ => φ
  | r + 1, φ => lieDerivVec f (iterLieDerivVec f r φ)

theorem iterLieDerivVec_def (f : (Fin n → ℝ) → (Fin n → ℝ)) (r : ℕ) (φ : (Fin n → ℝ) → ℝ) :
    iterLieDerivVec f r φ = Nat.rec φ (fun _ ψ ↦ lieDerivVec f ψ) r := by
  induction r with | zero => rfl | succ r ih => simp only [iterLieDerivVec, ih]

@[simp, grind =] theorem iterLieDerivVec_zero (f : (Fin n → ℝ) → (Fin n → ℝ))
    (φ : (Fin n → ℝ) → ℝ) : iterLieDerivVec f 0 φ = φ := rfl

@[simp, grind =] theorem iterLieDerivVec_succ (f : (Fin n → ℝ) → (Fin n → ℝ)) (r : ℕ)
    (φ : (Fin n → ℝ) → ℝ) :
    iterLieDerivVec f (r + 1) φ = lieDerivVec f (iterLieDerivVec f r φ) := rfl

/-- Real analyticity is preserved by `PaperLib.Dynamics.iterLieDerivVec`. -/
theorem analyticOnNhd_iterLieDerivVec {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → ℝ} {M : Set (Fin n → ℝ)} (hf : AnalyticOnNhd ℝ f M)
    (hφ : AnalyticOnNhd ℝ φ M) (r : ℕ) : AnalyticOnNhd ℝ (iterLieDerivVec f r φ) M := by
  induction r with
  | zero => exact hφ
  | succ _ ih => exact analyticOnNhd_lieDerivVec hf ih

/-- Iterated vector-valued Lie derivative $L_f^r g$ along a vector field `f`, with $L_f^0 g = g$
and $L_f^{r+1} g = L_f(L_f^r g)$. -/
@[expose] noncomputable def iterLieDerivMap (f : (Fin n → ℝ) → (Fin n → ℝ)) :
    ℕ → ((Fin n → ℝ) → (Fin m → ℝ)) → (Fin n → ℝ) → (Fin m → ℝ)
  | 0, g => g
  | r + 1, g => lieDerivMap f (iterLieDerivMap f r g)

theorem iterLieDerivMap_def (f : (Fin n → ℝ) → (Fin n → ℝ)) (r : ℕ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) :
    iterLieDerivMap f r g = Nat.rec g (fun _ h ↦ lieDerivMap f h) r := by
  induction r with | zero => rfl | succ r ih => simp only [iterLieDerivMap, ih]

@[simp, grind =] theorem iterLieDerivMap_zero (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ)) : iterLieDerivMap f 0 g = g := rfl

@[simp, grind =] theorem iterLieDerivMap_succ (f : (Fin n → ℝ) → (Fin n → ℝ)) (r : ℕ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) :
    iterLieDerivMap f (r + 1) g = lieDerivMap f (iterLieDerivMap f r g) := rfl

/-- Real analyticity is preserved by `PaperLib.Dynamics.iterLieDerivMap`. -/
theorem analyticOnNhd_iterLieDerivMap {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ)} {M : Set (Fin n → ℝ)} (hf : AnalyticOnNhd ℝ f M)
    (hg : AnalyticOnNhd ℝ g M) (r : ℕ) : AnalyticOnNhd ℝ (iterLieDerivMap f r g) M := by
  induction r with
  | zero => exact hg
  | succ _ ih => exact analyticOnNhd_lieDerivMap hf ih

/-- On an open domain `M` where `f` and `g` are real-analytic, the `ℓ`-th coordinate of
`iterLieDerivMap f r g` agrees with `iterLieDerivVec f r (fun y ↦ g y ℓ)`. -/
theorem iterLieDerivMap_apply_eq_iterLieDerivVec {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ)} {M : Set (Fin n → ℝ)} (hM : IsOpen M)
    (hf : AnalyticOnNhd ℝ f M) (hg : AnalyticOnNhd ℝ g M) (r : ℕ) (ℓ : Fin m)
    {x : Fin n → ℝ} (hx : x ∈ M) :
    iterLieDerivMap f r g x ℓ = iterLieDerivVec f r (fun y ↦ g y ℓ) x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [iterLieDerivMap_succ,
      lieDerivMap_apply_eq_lieDerivVec f
        ((analyticOnNhd_iterLieDerivMap hf hg r x hx).differentiableAt) ℓ,
      iterLieDerivVec_succ, lieDerivVec_apply, lieDerivVec_apply]
    have hev : (fun y ↦ iterLieDerivMap f r g y ℓ) =ᶠ[𝓝 x] iterLieDerivVec f r (fun y ↦ g y ℓ) :=
      Filter.eventually_of_mem (hM.mem_nhds hx) fun y hy ↦ ih hy
    rw [hev.fderiv_eq]

/-- Mixed `r`-fold Lie derivative $L_{F(\alpha_{r-1})} \cdots L_{F(\alpha_0)} g$ indexed by a
tuple `α : Fin r → ι`. -/
@[expose] noncomputable def multiLieDerivMap {ι : Type*} (F : ι → (Fin n → ℝ) → (Fin n → ℝ)) :
    ∀ {r : ℕ}, (Fin r → ι) → ((Fin n → ℝ) → (Fin m → ℝ)) → (Fin n → ℝ) → (Fin m → ℝ)
  | 0, _, g => g
  | r + 1, α, g => lieDerivMap (F (α (Fin.last r))) (multiLieDerivMap F (Fin.init α) g)

@[simp, grind =] theorem multiLieDerivMap_zero {ι : Type*} (F : ι → (Fin n → ℝ) → (Fin n → ℝ))
    (α : Fin 0 → ι) (g : (Fin n → ℝ) → (Fin m → ℝ)) : multiLieDerivMap F α g = g := rfl

@[simp, grind =] theorem multiLieDerivMap_succ {ι : Type*} (F : ι → (Fin n → ℝ) → (Fin n → ℝ))
    {r : ℕ} (α : Fin (r + 1) → ι) (g : (Fin n → ℝ) → (Fin m → ℝ)) :
    multiLieDerivMap F α g =
      lieDerivMap (F (α (Fin.last r))) (multiLieDerivMap F (Fin.init α) g) := rfl

/-- Real analyticity is preserved by `PaperLib.Dynamics.multiLieDerivMap`. -/
theorem analyticOnNhd_multiLieDerivMap {ι : Type*} {F : ι → (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ)} {M : Set (Fin n → ℝ)} {r : ℕ} {α : Fin r → ι}
    (hF : ∀ j : Fin r, AnalyticOnNhd ℝ (F (α j)) M) (hg : AnalyticOnNhd ℝ g M) :
    AnalyticOnNhd ℝ (multiLieDerivMap F α g) M := by
  induction r with
  | zero => exact hg
  | succ r ih => exact analyticOnNhd_lieDerivMap (hF (Fin.last r)) (ih fun j ↦ hF j.castSucc)

/-- Multi-sum expansion of $L_{\sum_{a \in s} F_a}^r g$ for real-analytic summand vector fields
`F a` and output `g` on `M`. -/
theorem iterLieDerivMap_sum_left {ι : Type*} (s : Finset ι)
    {F : ι → (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {M : Set (Fin n → ℝ)} (hF : ∀ a ∈ s, AnalyticOnNhd ℝ (F a) M) (hg : AnalyticOnNhd ℝ g M)
    (r : ℕ) {x : Fin n → ℝ} (hx : x ∈ M) :
    iterLieDerivMap (fun y ↦ ∑ a ∈ s, F a y) r g x =
      ∑ α ∈ Fintype.piFinset (fun _ : Fin r ↦ s), multiLieDerivMap F α g x := by
  classical
  induction r generalizing M x with
  | zero =>
    have huniq : Fintype.piFinset (fun _ : Fin 0 ↦ s) = {Fin.elim0} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Fintype.mem_piFinset.mpr fun i ↦ i.elim0, fun α _ ↦ Subsingleton.elim α Fin.elim0⟩
    rw [huniq, Finset.sum_singleton]; rfl
  | succ r ih =>
    have hmem_an : ∀ β ∈ Fintype.piFinset (fun _ : Fin r ↦ s),
        AnalyticOnNhd ℝ (multiLieDerivMap F β g) M :=
      fun β hβ ↦ analyticOnNhd_multiLieDerivMap
        (fun j ↦ hF (β j) ((Fintype.mem_piFinset.mp hβ) j)) hg
    have hev : iterLieDerivMap (fun y ↦ ∑ a ∈ s, F a y) r g =ᶠ[𝓝 x]
        fun y ↦ ∑ β ∈ Fintype.piFinset (fun _ : Fin r ↦ s), multiLieDerivMap F β g y := by
      choose V hV_nhds hV_an using
        fun p : s ↦ (hF p.1 p.2 x hx).exists_mem_nhds_analyticOnNhd
      obtain ⟨U₁, hU₁, hg_U₁⟩ := (hg x hx).exists_mem_nhds_analyticOnNhd
      filter_upwards [Filter.iInter_mem.mpr hV_nhds, hU₁] with y hy₀ hy₁
      exact ih (M := (⋂ p : s, V p) ∩ U₁)
        (fun a ha ↦ ((hV_an ⟨a, ha⟩).mono (Set.iInter_subset V ⟨a, ha⟩)).mono
          Set.inter_subset_left) (hg_U₁.mono Set.inter_subset_right) ⟨hy₀, hy₁⟩
    rw [iterLieDerivMap_succ, lieDerivMap_sum_left]
    have hstep : ∀ a ∈ s,
        lieDerivMap (F a) (iterLieDerivMap (fun y ↦ ∑ b ∈ s, F b y) r g) x =
          ∑ β ∈ Fintype.piFinset (fun _ : Fin r ↦ s),
            lieDerivMap (F a) (multiLieDerivMap F β g) x := fun a _ ↦ by
      rw [lieDerivMap_apply, hev.fderiv_eq, ← lieDerivMap_apply,
        lieDerivMap_sum_right (F a) _ fun β hβ ↦ (hmem_an β hβ x hx).differentiableAt]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_product']; symm
    refine Finset.sum_bij' (fun α _ ↦ (α (Fin.last r), Fin.init α))
      (fun p _ ↦ Fin.snoc p.2 p.1) ?_ ?_ ?_ ?_ ?_
    · intro α hα; rw [Finset.mem_product]
      exact ⟨(Fintype.mem_piFinset.mp hα) (Fin.last r),
        Fintype.mem_piFinset.mpr fun j ↦ (Fintype.mem_piFinset.mp hα) j.castSucc⟩
    · intro p hp; rw [Finset.mem_product] at hp
      refine Fintype.mem_piFinset.mpr fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa using hp.1
      · simpa using Fintype.mem_piFinset.mp hp.2 i
    · intro α _; exact Fin.snoc_init_self α
    · intro p _; exact Prod.ext (by simp) (by ext j; simp)
    · intro _ _; rfl

end LieDerivatives

namespace ControlAffineODE

section ObsSpace
variable {n k m : ℕ}

/-- Generating vector fields of `sys`: index `0` is `sys.drift` and `i.succ` is `sys.control i`. -/
@[expose] def vecField (sys : ControlAffineODE n k m) : Fin (k + 1) → (Fin n → ℝ) → (Fin n → ℝ) :=
  Fin.cases sys.drift sys.control

theorem vecField_def (sys : ControlAffineODE n k m) :
    sys.vecField = Fin.cases sys.drift sys.control := rfl

@[simp, grind =] theorem vecField_zero (sys : ControlAffineODE n k m) :
    sys.vecField 0 = sys.drift := rfl

@[simp, grind =] theorem vecField_succ (sys : ControlAffineODE n k m) (i : Fin k) :
    sys.vecField i.succ = sys.control i := rfl

/-- Every generating vector field `sys.vecField a` of an analytic system is real-analytic on `M`. -/
theorem IsAnalyticOn.vecField {sys : ControlAffineODE n k m} {M : Set (Fin n → ℝ)}
    (hsys : sys.IsAnalyticOn M) (a : Fin (k + 1)) : AnalyticOnNhd ℝ (sys.vecField a) M :=
  Fin.cases hsys.1 hsys.2.1 a

/-- Iterated Lie derivative $L_{h_{a_1}} \cdots L_{h_{a_r}} g_\ell$ along a word
`w : List (Fin (k + 1))` of system vector fields applied to the `ℓ`-th output component. -/
@[expose] noncomputable def wordLieDeriv (sys : ControlAffineODE n k m) :
    List (Fin (k + 1)) → Fin m → (Fin n → ℝ) → ℝ
  | [], ℓ => fun x ↦ sys.output x ℓ
  | a :: w, ℓ => lieDerivVec (sys.vecField a) (sys.wordLieDeriv w ℓ)

theorem wordLieDeriv_def (sys : ControlAffineODE n k m) (w : List (Fin (k + 1))) (ℓ : Fin m) :
    sys.wordLieDeriv w ℓ = List.rec (fun ℓ x ↦ sys.output x ℓ)
      (fun a _ ih ℓ ↦ lieDerivVec (sys.vecField a) (ih ℓ)) w ℓ := by
  induction w with | nil => rfl | cons _ _ ih => simp only [wordLieDeriv, ih]

@[simp, grind =] theorem wordLieDeriv_nil (sys : ControlAffineODE n k m) (ℓ : Fin m) :
    sys.wordLieDeriv [] ℓ = fun x ↦ sys.output x ℓ := rfl

@[simp, grind =] theorem wordLieDeriv_cons (sys : ControlAffineODE n k m) (a : Fin (k + 1))
    (w : List (Fin (k + 1))) (ℓ : Fin m) :
    sys.wordLieDeriv (a :: w) ℓ = lieDerivVec (sys.vecField a) (sys.wordLieDeriv w ℓ) := rfl

/-- The Hermann–Krener observation space $\mathcal{H}$ of `sys`, consisting of all word Lie
derivatives of the output coordinate functions along `sys.vecField`. -/
@[expose] def obsSpace (sys : ControlAffineODE n k m) : Set ((Fin n → ℝ) → ℝ) :=
  {φ | ∃ (w : List (Fin (k + 1))) (ℓ : Fin m), φ = sys.wordLieDeriv w ℓ}

theorem obsSpace_def (sys : ControlAffineODE n k m) :
    sys.obsSpace = {φ | ∃ (w : List (Fin (k + 1))) (ℓ : Fin m), φ = sys.wordLieDeriv w ℓ} := rfl

@[grind =] theorem mem_obsSpace_iff {sys : ControlAffineODE n k m}
    {φ : (Fin n → ℝ) → ℝ} :
    φ ∈ sys.obsSpace ↔ ∃ (w : List (Fin (k + 1))) (ℓ : Fin m), φ = sys.wordLieDeriv w ℓ := Iff.rfl

/-- Every output coordinate function `x ↦ sys.output x ℓ` belongs to `sys.obsSpace`. -/
theorem output_coord_mem_obsSpace (sys : ControlAffineODE n k m) (ℓ : Fin m) :
    (fun x ↦ sys.output x ℓ) ∈ sys.obsSpace := ⟨[], ℓ, rfl⟩

/-- The observation space `sys.obsSpace` is closed under Lie derivatives along `sys.vecField a`. -/
theorem lieDerivVec_vecField_mem_obsSpace {sys : ControlAffineODE n k m}
    {φ : (Fin n → ℝ) → ℝ} (hφ : φ ∈ sys.obsSpace) (a : Fin (k + 1)) :
    lieDerivVec (sys.vecField a) φ ∈ sys.obsSpace :=
  let ⟨w, ℓ, hw⟩ := hφ; ⟨a :: w, ℓ, by rw [hw]; rfl⟩

/-- Every function in `sys.obsSpace` of an analytic system is real-analytic on `M`. -/
theorem analyticOnNhd_of_mem_obsSpace {sys : ControlAffineODE n k m} {M : Set (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → ℝ} (hsys : sys.IsAnalyticOn M) (hφ : φ ∈ sys.obsSpace) :
    AnalyticOnNhd ℝ φ M := by
  obtain ⟨w, ℓ, rfl⟩ := hφ
  induction w with
  | nil => exact (analyticOnNhd_pi_iff.mp hsys.2.2) ℓ
  | cons a _ ih => exact analyticOnNhd_lieDerivVec (hsys.vecField a) ih

/-- For `autonomous f g`, a word Lie derivative of length `w.length` equals `iterLieDerivVec`. -/
theorem wordLieDeriv_autonomous_eq_iterLieDerivVec (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (w : List (Fin 1)) (ℓ : Fin m) :
    (autonomous f g).wordLieDeriv w ℓ = iterLieDerivVec f w.length (fun x ↦ g x ℓ) := by
  induction w with
  | nil => rfl
  | cons a w ih => obtain rfl : a = 0 := Subsingleton.elim a 0; simp [ih]

/-- For `autonomous f g`, `obsSpace` consists of `iterLieDerivVec f r (fun x ↦ g x ℓ)`. -/
theorem obsSpace_autonomous_eq (f : (Fin n → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ)) :
    (autonomous f g).obsSpace =
      {φ | ∃ (r : ℕ) (ℓ : Fin m), φ = iterLieDerivVec f r (fun x ↦ g x ℓ)} := by
  ext φ
  refine ⟨fun ⟨w, ℓ, hw⟩ ↦ ⟨w.length, ℓ,
      hw.trans (wordLieDeriv_autonomous_eq_iterLieDerivVec f g w ℓ)⟩,
    fun ⟨r, ℓ, hr⟩ ↦ ⟨List.replicate r 0, ℓ, ?_⟩⟩
  rw [hr, wordLieDeriv_autonomous_eq_iterLieDerivVec, List.length_replicate]

/-- Membership in the observation space of `autonomous f g` in terms of `iterLieDerivVec`. -/
@[grind =] theorem mem_obsSpace_autonomous_iff {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ)} {φ : (Fin n → ℝ) → ℝ} :
    φ ∈ (autonomous f g).obsSpace ↔
      ∃ (r : ℕ) (ℓ : Fin m), φ = iterLieDerivVec f r (fun x ↦ g x ℓ) := by
  rw [obsSpace_autonomous_eq, Set.mem_ofPred_eq]

/-- **Fundamental bridge theorem**: every observation function `φ ∈ sys.obsSpace` of a
real-analytic system `sys` on open `M` is constant on every local indistinguishability set
`I(x₀, V)` (`V ⊆ M` open). -/
theorem eq_on_indistinguishableSet_of_mem_obsSpace {sys : ControlAffineODE n k m}
    {M V : Set (Fin n → ℝ)} {x₀ x₁ : Fin n → ℝ} {φ : (Fin n → ℝ) → ℝ} (hM : IsOpen M)
    (hsys : sys.IsAnalyticOn M) (hV : IsOpen V) (hVM : V ⊆ M) (hx₀ : x₀ ∈ V)
    (hx₁ : x₁ ∈ sys.indistinguishableSet x₀ V) (hφ : φ ∈ sys.obsSpace) : φ x₀ = φ x₁ := by
  obtain ⟨w, ℓ, rfl⟩ := hφ
  induction w generalizing x₀ x₁ with
  | nil =>
    by_contra hne
    exact hx₁.2 (sys.distinguishableOn_of_output_ne hx₀ hx₁.1 fun h ↦ hne (congr_fun h ℓ))
  | cons a w ih =>
    set ψ := sys.wordLieDeriv w ℓ
    have hψ_an : AnalyticOnNhd ℝ ψ M := sys.analyticOnNhd_of_mem_obsSpace hsys ⟨w, ℓ, rfl⟩
    have h_const_rhs : ∀ u₀ : Fin k → ℝ,
        lieDerivVec (fun x ↦ sys.rhs x u₀) ψ x₀ = lieDerivVec (fun x ↦ sys.rhs x u₀) ψ x₁ := by
      intro u₀
      obtain ⟨τ, γ₀, γ₁, hτ, hγ₀0, hγ₁0, hderiv, htr₀, htr₁⟩ :=
        exists_pos_hasDerivAt_pair hM hsys hV hVM hx₀ hx₁.1 u₀
      have hind := sys.mem_indistinguishableSet_of_isTrajectoryOn
        (hsys.continuousOn_drift.mono hVM) (fun i ↦ (hsys.continuousOn_control i).mono hVM)
        hx₁ (isBoundedMeasurableInputOn_const u₀ τ) htr₀ htr₁
      have heq : Set.EqOn (ψ ∘ γ₀) (ψ ∘ γ₁) (Set.Icc 0 τ) :=
        fun t ht ↦ ih (htr₀.2.2.2.1 t ht) (hind t ht)
      have h0_mem : (0 : ℝ) ∈ Set.Icc 0 τ := ⟨le_rfl, hτ.le⟩
      have hψ₀ : HasFDerivAt ψ (fderiv ℝ ψ (γ₀ 0)) (γ₀ 0) := by
        rw [hγ₀0]; exact (hψ_an x₀ (hVM hx₀)).differentiableAt.hasFDerivAt
      have hψ₁ : HasFDerivAt ψ (fderiv ℝ ψ (γ₁ 0)) (γ₁ 0) := by
        rw [hγ₁0]; exact (hψ_an x₁ (hVM hx₁.1)).differentiableAt.hasFDerivAt
      have hd₀ : HasDerivWithinAt (ψ ∘ γ₀) (lieDerivVec (fun x ↦ sys.rhs x u₀) ψ x₀)
          (Set.Icc 0 τ) 0 := by
        simpa [hγ₀0, lieDerivVec_apply] using
          (hψ₀.comp_hasDerivAt 0 (hderiv 0 h0_mem).1).hasDerivWithinAt (s := Set.Icc 0 τ)
      have hd₁ : HasDerivWithinAt (ψ ∘ γ₁) (lieDerivVec (fun x ↦ sys.rhs x u₀) ψ x₁)
          (Set.Icc 0 τ) 0 := by
        simpa [hγ₁0, lieDerivVec_apply] using
          (hψ₁.comp_hasDerivAt 0 (hderiv 0 h0_mem).2).hasDerivWithinAt (s := Set.Icc 0 τ)
      exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hτ 0 h0_mem) hd₀
        (hd₁.congr heq (heq h0_mem))
    have h0 : lieDerivVec sys.drift ψ x₀ = lieDerivVec sys.drift ψ x₁ := by
      simpa using h_const_rhs 0
    refine Fin.cases ?_ (fun i ↦ ?_) a
    · simpa [wordLieDeriv_cons, vecField_zero] using h0
    · have hi := h_const_rhs (Pi.single i 1)
      have hexp : ∀ z, lieDerivVec (fun x ↦ sys.rhs x (Pi.single i 1)) ψ z =
          lieDerivVec sys.drift ψ z + lieDerivVec (sys.control i) ψ z := fun z ↦ by
        have hfun : (fun x ↦ sys.rhs x (Pi.single i 1)) = sys.drift + sys.control i := by
          ext x j; rw [rhs_single, one_smul]; rfl
        rw [hfun, lieDerivVec_add_left]
      rw [hexp x₀, hexp x₁, h0] at hi
      simpa [wordLieDeriv_cons, vecField_succ] using add_left_cancel hi

/-- Pointwise observation codistribution $d\mathcal{H}(x) \subseteq (\mathbb{R}^n)^*$ spanned by
the Fréchet derivatives at `x` of all functions in `sys.obsSpace`. -/
@[expose] noncomputable def obsCodist (sys : ControlAffineODE n k m) (x : Fin n → ℝ) :
    Submodule ℝ ((Fin n → ℝ) →L[ℝ] ℝ) :=
  Submodule.span ℝ ((fun φ ↦ fderiv ℝ φ x) '' sys.obsSpace)

theorem obsCodist_def (sys : ControlAffineODE n k m) (x : Fin n → ℝ) :
    sys.obsCodist x = Submodule.span ℝ ((fun φ ↦ fderiv ℝ φ x) '' sys.obsSpace) := rfl

/-- The Fréchet derivative at `x` of any `φ ∈ sys.obsSpace` belongs to `sys.obsCodist x`. -/
theorem fderiv_mem_obsCodist {sys : ControlAffineODE n k m} {φ : (Fin n → ℝ) → ℝ}
    (hφ : φ ∈ sys.obsSpace) (x : Fin n → ℝ) : fderiv ℝ φ x ∈ sys.obsCodist x :=
  Submodule.subset_span ⟨φ, hφ, rfl⟩

end ObsSpace

end ControlAffineODE

/-- Standard-basis evaluation isomorphism $(\mathbb{R}^n \to_L \mathbb{R}) \simeq_\mathbb{R}
\mathbb{R}^n$, sending $L \mapsto (L(e_0), \dots, L(e_{n-1}))$. -/
@[expose] noncomputable def clmToVecLinearEquiv (n : ℕ) :
    ((Fin n → ℝ) →L[ℝ] ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun L j := L (Pi.single j 1)
  map_add' L₁ L₂ := by ext j; simp
  map_smul' c L := by ext j; simp
  invFun v := ∑ j : Fin n, v j • ContinuousLinearMap.proj (R := ℝ) j
  left_inv L := by
    ext w
    have hw : (∑ j : Fin n, w j • Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ)) = w := by
      ext i; simp [Pi.single_apply]
    calc (∑ j : Fin n, L (Pi.single j 1) • ContinuousLinearMap.proj (R := ℝ) j) w
        = ∑ j : Fin n, w j * L (Pi.single j 1) := by simp [mul_comm]
      _ = L (∑ j : Fin n, w j • Pi.single j 1) := by simp [map_sum, map_smul]
      _ = L w := by rw [hw]
  right_inv v := by ext j; simp [Pi.single_apply]

namespace ControlAffineODE

section RankBounds
variable {n k m : ℕ}

/-- The dimension of the pointwise observation codistribution `sys.obsCodist x` is at most `n`. -/
theorem finrank_obsCodist_le (sys : ControlAffineODE n k m) (x : Fin n → ℝ) :
    Module.finrank ℝ (sys.obsCodist x) ≤ n := by
  have htop : Module.finrank ℝ ((Fin n → ℝ) →L[ℝ] ℝ) = n := by
    rw [(clmToVecLinearEquiv n).finrank_eq, Module.finrank_fin_fun]
  exact (Submodule.finrank_le (sys.obsCodist x)).trans_eq htop

/-- Generic (maximal) observation rank $\sup_{x \in M} \dim_\mathbb{R} d\mathcal{H}(x)$ of `sys`
on `M`. -/
@[expose]
noncomputable def genericObsRank (sys : ControlAffineODE n k m) (M : Set (Fin n → ℝ)) : ℕ :=
  sSup ((fun x ↦ Module.finrank ℝ (sys.obsCodist x)) '' M)

theorem genericObsRank_def (sys : ControlAffineODE n k m) (M : Set (Fin n → ℝ)) :
    sys.genericObsRank M = sSup ((fun x ↦ Module.finrank ℝ (sys.obsCodist x)) '' M) := rfl

/-- At every `x ∈ M`, `Module.finrank ℝ (sys.obsCodist x)` is at most `sys.genericObsRank M`. -/
theorem finrank_obsCodist_le_genericObsRank (sys : ControlAffineODE n k m)
    {M : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∈ M) :
    Module.finrank ℝ (sys.obsCodist x) ≤ sys.genericObsRank M :=
  le_csSup ⟨n, by rintro _ ⟨y, -, rfl⟩; exact sys.finrank_obsCodist_le y⟩ ⟨x, hx, rfl⟩

/-- The generic observation rank `sys.genericObsRank M` is bounded above by `n`. -/
theorem genericObsRank_le (sys : ControlAffineODE n k m) (M : Set (Fin n → ℝ)) :
    sys.genericObsRank M ≤ n := by
  rcases M.eq_empty_or_nonempty with rfl | hne
  · simp [genericObsRank]
  · exact csSup_le (hne.image _) (by rintro _ ⟨y, -, rfl⟩; exact sys.finrank_obsCodist_le y)

/-- On any nonempty domain `M`, the generic observation rank is attained at some `x ∈ M`. -/
theorem exists_mem_finrank_obsCodist_eq_genericObsRank (sys : ControlAffineODE n k m)
    {M : Set (Fin n → ℝ)} (hM : M.Nonempty) :
    ∃ x ∈ M, Module.finrank ℝ (sys.obsCodist x) = sys.genericObsRank M := by
  obtain ⟨x, hx, heq⟩ := Nat.sSup_mem (hM.image fun x ↦ Module.finrank ℝ (sys.obsCodist x))
    ⟨n, by rintro _ ⟨y, -, rfl⟩; exact sys.finrank_obsCodist_le y⟩
  exact ⟨x, hx, heq⟩

end RankBounds

end ControlAffineODE

section NonlinearObsMatrix
variable {n m : ℕ}

/-- Autonomous order-`r` nonlinear observability matrix $\mathcal{O}_r(x) \in
M_{((r+1)m) \times n}(\mathbb{R})$, whose row `finProdFinEquiv (q, ℓ)` is the gradient of
`y ↦ iterLieDerivMap f q.1 g y ℓ` at `x`. -/
@[expose] noncomputable def iterLieObsMatrix (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (r : ℕ) (x : Fin n → ℝ) :
    Matrix (Fin ((r + 1) * m)) (Fin n) ℝ :=
  Matrix.of fun row j ↦ fderiv ℝ (fun y ↦ iterLieDerivMap f (finProdFinEquiv.symm row).1.1 g y
    (finProdFinEquiv.symm row).2) x (Pi.single j 1)

theorem iterLieObsMatrix_def (f : (Fin n → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (r : ℕ) (x : Fin n → ℝ) : iterLieObsMatrix f g r x = Matrix.of fun row j ↦
      fderiv ℝ (fun y ↦ iterLieDerivMap f (finProdFinEquiv.symm row).1.1 g y
        (finProdFinEquiv.symm row).2) x (Pi.single j 1) := rfl

@[simp, grind =] theorem iterLieObsMatrix_finProdFinEquiv_apply (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (r : ℕ) (x : Fin n → ℝ) (q : Fin (r + 1)) (ℓ : Fin m)
    (j : Fin n) : iterLieObsMatrix f g r x (finProdFinEquiv (q, ℓ)) j =
      fderiv ℝ (fun y ↦ iterLieDerivMap f q.1 g y ℓ) x (Pi.single j 1) := by
  rw [iterLieObsMatrix, Matrix.of_apply, Equiv.symm_apply_apply]

/-- The matrix rank of `iterLieObsMatrix f g r x` equals the dimension of the codistribution
spanned by `{fderiv ℝ (fun y ↦ iterLieDerivMap f q.1 g y ℓ) x | q : Fin (r + 1), ℓ : Fin m}`. -/
theorem rank_iterLieObsMatrix_eq_finrank_span (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (r : ℕ) (x : Fin n → ℝ) :
    (iterLieObsMatrix f g r x).rank =
      Module.finrank ℝ (Submodule.span ℝ
        {L : (Fin n → ℝ) →L[ℝ] ℝ | ∃ (q : Fin (r + 1)) (ℓ : Fin m),
          L = fderiv ℝ (fun y ↦ iterLieDerivMap f q.1 g y ℓ) x}) := by
  set S : Set ((Fin n → ℝ) →L[ℝ] ℝ) :=
    {L | ∃ (q : Fin (r + 1)) (ℓ : Fin m), L = fderiv ℝ (fun y ↦ iterLieDerivMap f q.1 g y ℓ) x}
  have hspan : Submodule.span ℝ (Set.range (iterLieObsMatrix f g r x).row) =
      (Submodule.span ℝ S).map (clmToVecLinearEquiv n).toLinearMap := by
    rw [Submodule.map_span]
    congr 1; ext v; constructor
    · rintro ⟨row, rfl⟩; obtain ⟨⟨q, ℓ⟩, rfl⟩ := finProdFinEquiv.surjective row
      refine ⟨fderiv ℝ (fun y ↦ iterLieDerivMap f q.1 g y ℓ) x, ⟨q, ℓ, rfl⟩, ?_⟩
      ext j; simp [clmToVecLinearEquiv, Matrix.row]
    · rintro ⟨L, ⟨q, ℓ, rfl⟩, rfl⟩; refine ⟨finProdFinEquiv (q, ℓ), ?_⟩
      ext j; simp [clmToVecLinearEquiv, Matrix.row]
  rw [Matrix.rank_eq_finrank_span_row, hspan]
  exact (clmToVecLinearEquiv n).finrank_map_eq (Submodule.span ℝ S)

/-- For an autonomous real-analytic system `(f, g)` on open `M`, the rank of `iterLieObsMatrix`
at any `x ∈ M` is bounded above by `Module.finrank ℝ ((autonomous f g).obsCodist x)`. -/
theorem rank_iterLieObsMatrix_le_finrank_obsCodist {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ)} {M : Set (Fin n → ℝ)} (hM : IsOpen M)
    (hf : AnalyticOnNhd ℝ f M) (hg : AnalyticOnNhd ℝ g M) (r : ℕ) {x : Fin n → ℝ} (hx : x ∈ M) :
    (iterLieObsMatrix f g r x).rank ≤
      Module.finrank ℝ ((ControlAffineODE.autonomous f g).obsCodist x) := by
  rw [rank_iterLieObsMatrix_eq_finrank_span]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro L ⟨q, ℓ, rfl⟩
  have hev : (fun y ↦ iterLieDerivMap f q.1 g y ℓ) =ᶠ[𝓝 x] iterLieDerivVec f q.1 (fun y ↦ g y ℓ) :=
    Filter.eventually_of_mem (hM.mem_nhds hx) fun y hy ↦
      iterLieDerivMap_apply_eq_iterLieDerivVec hM hf hg q.1 ℓ hy
  rw [hev.fderiv_eq]
  exact ControlAffineODE.fderiv_mem_obsCodist
    (ControlAffineODE.mem_obsSpace_autonomous_iff.mpr ⟨q.1, ℓ, rfl⟩) x

/-- Linear-system specialization of `iterLieDerivMap`: for $f(x) = A x$ and $g(x) = C x$, one has
$(L_f^q g)(x) = (C A^q) x$ for all `q : ℕ`. -/
theorem iterLieDerivMap_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (q : ℕ) : iterLieDerivMap (fun y ↦ A *ᵥ y) q (fun y ↦ C *ᵥ y) = fun x ↦ (C * A ^ q) *ᵥ x := by
  induction q with
  | zero => ext x ℓ; simp
  | succ q ih =>
    ext x ℓ
    let L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
      (Matrix.mulVecLin (C * A ^ q)).toContinuousLinearMap
    have hL : (fun y ↦ (C * A ^ q) *ᵥ y) = L := rfl
    rw [iterLieDerivMap_succ, ih, lieDerivMap_apply, hL, ContinuousLinearMap.fderiv]
    simp [L, Matrix.mulVec_mulVec, ← pow_succ]

/-- Linear-system specialization of `iterLieObsMatrix`: for $f(x) = A x$ and $g(x) = C x$, the
`(q, ℓ)` row of `iterLieObsMatrix` at every `x` equals the `ℓ`-th row of $C A^q$ (Kalman's
observability matrix). -/
theorem iterLieObsMatrix_mulVec_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) (x : Fin n → ℝ) (q : Fin (r + 1)) (ℓ : Fin m)
    (j : Fin n) :
    iterLieObsMatrix (fun y ↦ A *ᵥ y) (fun y ↦ C *ᵥ y) r x (finProdFinEquiv (q, ℓ)) j =
      (C * A ^ q.1) ℓ j := by
  rw [iterLieObsMatrix_finProdFinEquiv_apply, iterLieDerivMap_mulVec]
  let L : (Fin n → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) ℓ).comp
      (Matrix.mulVecLin (C * A ^ q.1)).toContinuousLinearMap
  have hL : (fun y ↦ ((C * A ^ q.1) *ᵥ y) ℓ) = L := rfl
  rw [hL, ContinuousLinearMap.fderiv]
  exact congr_fun (Matrix.mulVec_single_one (C * A ^ q.1) j) ℓ

end NonlinearObsMatrix

end PaperLib.Dynamics
