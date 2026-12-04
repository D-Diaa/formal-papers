module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Continuous-Time Birkhoff Integrals, Bowen Pseudometrics, and Topological Pressure

This module develops continuous-time Birkhoff integrals, orbit-wise continuity, bounded flow
cohomology, finite partition sums, continuous-time Bowen pseudometrics and open Bowen balls,
$(T, \varepsilon)$-separated and $(T, \varepsilon)$-spanning subsets, separated partition suprema,
and Bowen topological pressure.

## Main declarations

* `Dynamics.flowBirkhoffIntegral`, `Dynamics.IsOrbitContinuous`, `Dynamics.IsFlowCohomologousOn`:
  continuous-time Birkhoff integrals, orbit-wise continuity, cocycle and periodic-orbit identities,
  and bounded flow cohomology.
* `Dynamics.flowFinitePartitionSum`, `Dynamics.flowBowenDist`, `Dynamics.flowBowenBall`,
  `Dynamics.isOpen_flowBowenBall`, `Dynamics.disjoint_flowBowenBall`, `Dynamics.IsFlowSeparated`,
  `Dynamics.IsFlowSpanning`,
  `Dynamics.exists_finite_isFlowSeparated_and_isFlowSpanning_of_isCompact`: continuous-time Bowen
  pseudometrics, open Bowen balls, and compact separated-spanning sets.
* `Dynamics.flowPartitionSup`, `Dynamics.flowPressureAt`, `Dynamics.flowTopologicalPressure`:
  separated partition suprema and Bowen topological pressure.
-/

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace Dynamics

section BirkhoffAndCohomology

variable {X : Type*}

/-- Continuous-time Birkhoff integral $\varphi^T(v) = \int_0^T \varphi(g^t(v))\,\mathrm{d}t$ of an
observable $\varphi : X \to \mathbb{R}$ along $g : \mathbb{R} \to X \to X$ over horizon
$T \in \mathbb{R}$. -/
noncomputable def flowBirkhoffIntegral (g : ℝ → X → X) (φ : X → ℝ) (T : ℝ) (v : X) : ℝ :=
  ∫ t in (0 : ℝ)..T, φ (g t v)

/-- Definitional equality for `Dynamics.flowBirkhoffIntegral`. -/
lemma flowBirkhoffIntegral_def (g : ℝ → X → X) (φ : X → ℝ) (T : ℝ) (v : X) :
    flowBirkhoffIntegral g φ T v = ∫ t in (0 : ℝ)..T, φ (g t v) := rfl

/-- The Birkhoff integral over zero time horizon vanishes. -/
@[simp, grind =]
theorem flowBirkhoffIntegral_zero (g : ℝ → X → X) (φ : X → ℝ) (v : X) :
    flowBirkhoffIntegral g φ 0 v = 0 := by simp [flowBirkhoffIntegral_def]

/-- The Birkhoff integral of the identically zero potential vanishes. -/
@[simp, grind =]
theorem flowBirkhoffIntegral_zero_potential (g : ℝ → X → X) (T : ℝ) (v : X) :
    flowBirkhoffIntegral g 0 T v = 0 := by simp [flowBirkhoffIntegral_def]

/-- The Birkhoff integral of a constant potential $c$ over horizon $T$ equals $T c$. -/
@[simp]
theorem flowBirkhoffIntegral_const (g : ℝ → X → X) (c T : ℝ) (v : X) :
    flowBirkhoffIntegral g (fun _ ↦ c) T v = T * c := by
  simp [flowBirkhoffIntegral_def, intervalIntegral.integral_const, smul_eq_mul]

/-- Scalar homogeneity of `Dynamics.flowBirkhoffIntegral` in the potential. -/
@[simp, grind =]
theorem flowBirkhoffIntegral_smul (g : ℝ → X → X) (a : ℝ) (φ : X → ℝ) (T : ℝ) (v : X) :
    flowBirkhoffIntegral g (a • φ) T v = a * flowBirkhoffIntegral g φ T v := by
  simp [flowBirkhoffIntegral_def, intervalIntegral.integral_const_mul]

/-- Negation of the potential negates `Dynamics.flowBirkhoffIntegral`. -/
@[simp, grind =]
theorem flowBirkhoffIntegral_neg_potential (g : ℝ → X → X) (φ : X → ℝ) (T : ℝ) (v : X) :
    flowBirkhoffIntegral g (-φ) T v = -flowBirkhoffIntegral g φ T v := by
  simp [flowBirkhoffIntegral_def, intervalIntegral.integral_neg]

/-- Orbit-wise continuity of an observable $\varphi : X \to \mathbb{R}$ along
$g : \mathbb{R} \to X \to X$: for every $v \in X$, the map $t \mapsto \varphi(g^t(v))$ is
continuous on $\mathbb{R}$. -/
def IsOrbitContinuous (g : ℝ → X → X) (φ : X → ℝ) : Prop :=
  ∀ v : X, Continuous fun t : ℝ ↦ φ (g t v)

/-- Definitional equality for `Dynamics.IsOrbitContinuous`. -/
lemma isOrbitContinuous_def (g : ℝ → X → X) (φ : X → ℝ) :
    IsOrbitContinuous g φ = ∀ v : X, Continuous fun t : ℝ ↦ φ (g t v) := rfl

/-- Characterization of `Dynamics.IsOrbitContinuous`. -/
@[simp, grind =]
lemma isOrbitContinuous_iff {g : ℝ → X → X} {φ : X → ℝ} :
    IsOrbitContinuous g φ ↔ ∀ v : X, Continuous fun t : ℝ ↦ φ (g t v) := Iff.rfl

/-- Every continuous observable $\varphi : X \to \mathbb{R}$ is orbit-continuous along any
continuous flow $\phi$ on $X$. -/
theorem _root_.Continuous.isOrbitContinuous [TopologicalSpace X] {φ : X → ℝ}
    (hφ : Continuous φ) (ϕ : Flow ℝ X) : IsOrbitContinuous ϕ φ :=
  fun _ ↦ Continuous.comp hφ (ϕ.continuous continuous_id continuous_const)

/-- Every constant observable is orbit-continuous along any map $g : \mathbb{R} \to X \to X$. -/
lemma isOrbitContinuous_const (g : ℝ → X → X) (c : ℝ) :
    IsOrbitContinuous g (fun _ ↦ c) := fun _ ↦ continuous_const

/-- Scalar multiples preserve `Dynamics.IsOrbitContinuous`. -/
lemma IsOrbitContinuous.smul {g : ℝ → X → X} {φ : X → ℝ} (hφ : IsOrbitContinuous g φ) (a : ℝ) :
    IsOrbitContinuous g (a • φ) := fun v ↦ continuous_const.mul (hφ v)

/-- Negation preserves `Dynamics.IsOrbitContinuous`. -/
lemma IsOrbitContinuous.neg {g : ℝ → X → X} {φ : X → ℝ} (hφ : IsOrbitContinuous g φ) :
    IsOrbitContinuous g (-φ) := fun v ↦ (hφ v).neg

/-- Pointwise addition preserves `Dynamics.IsOrbitContinuous`. -/
lemma IsOrbitContinuous.add {g : ℝ → X → X} {φ ψ : X → ℝ}
    (hφ : IsOrbitContinuous g φ) (hψ : IsOrbitContinuous g ψ) :
    IsOrbitContinuous g (φ + ψ) := fun v ↦ (hφ v).add (hψ v)

/-- Pointwise subtraction preserves `Dynamics.IsOrbitContinuous`. -/
lemma IsOrbitContinuous.sub {g : ℝ → X → X} {φ ψ : X → ℝ}
    (hφ : IsOrbitContinuous g φ) (hψ : IsOrbitContinuous g ψ) :
    IsOrbitContinuous g (φ - ψ) := fun v ↦ (hφ v).sub (hψ v)

/-- An orbit-continuous observable is interval-integrable along every orbit on every $[a, b]$. -/
lemma IsOrbitContinuous.intervalIntegrable {g : ℝ → X → X} {φ : X → ℝ}
    (hφ : IsOrbitContinuous g φ) (v : X) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ φ (g t v)) volume a b :=
  (hφ v).intervalIntegrable a b

/-- Additivity of `Dynamics.flowBirkhoffIntegral` in orbit-continuous potentials. -/
lemma flowBirkhoffIntegral_add_potential {g : ℝ → X → X} {φ ψ : X → ℝ}
    (hφ : IsOrbitContinuous g φ) (hψ : IsOrbitContinuous g ψ) (T : ℝ) (v : X) :
    flowBirkhoffIntegral g (φ + ψ) T v =
      flowBirkhoffIntegral g φ T v + flowBirkhoffIntegral g ψ T v :=
  intervalIntegral.integral_add (hφ.intervalIntegrable v 0 T) (hψ.intervalIntegrable v 0 T)

/-- Subtractivity of `Dynamics.flowBirkhoffIntegral` in orbit-continuous potentials. -/
lemma flowBirkhoffIntegral_sub_potential {g : ℝ → X → X} {φ ψ : X → ℝ}
    (hφ : IsOrbitContinuous g φ) (hψ : IsOrbitContinuous g ψ) (T : ℝ) (v : X) :
    flowBirkhoffIntegral g (φ - ψ) T v =
      flowBirkhoffIntegral g φ T v - flowBirkhoffIntegral g ψ T v :=
  intervalIntegral.integral_sub (hφ.intervalIntegrable v 0 T) (hψ.intervalIntegrable v 0 T)

/-- Additive cocycle identity $\varphi^{S+T}(v) = \varphi^S(v) + \varphi^T(g^S(v))$ for an
orbit-continuous observable along any map $g : \mathbb{R} \to X \to X$ satisfying
$g^{s+t}(x) = g^s(g^t(x))$. -/
theorem flowBirkhoffIntegral_add {g : ℝ → X → X} (hadd : ∀ s t x, g (s + t) x = g s (g t x))
    {φ : X → ℝ} (hφ : IsOrbitContinuous g φ) (S T : ℝ) (v : X) :
    flowBirkhoffIntegral g φ (S + T) v =
      flowBirkhoffIntegral g φ S v + flowBirkhoffIntegral g φ T (g S v) := by
  rw [flowBirkhoffIntegral_def, flowBirkhoffIntegral_def, flowBirkhoffIntegral_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable v 0 S) (hφ.intervalIntegrable v S (S + T))]
  congr 1
  have hshift :=
    intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ φ (g t v)) S (a := 0) (b := T)
  rw [zero_add, add_comm T S] at hshift
  rw [← hshift]
  exact intervalIntegral.integral_congr fun t _ ↦ congrArg φ (hadd t S v)

/-- Time-reversal identity $\varphi^{-T}(g^T(v)) = -\varphi^T(v)$ for an orbit-continuous
observable along any map $g : \mathbb{R} \to X \to X$ satisfying $g^{s+t}(x) = g^s(g^t(x))$. -/
theorem flowBirkhoffIntegral_neg_apply {g : ℝ → X → X}
    (hadd : ∀ s t x, g (s + t) x = g s (g t x))
    {φ : X → ℝ} (hφ : IsOrbitContinuous g φ) (T : ℝ) (v : X) :
    flowBirkhoffIntegral g φ (-T) (g T v) = -flowBirkhoffIntegral g φ T v := by
  have h := flowBirkhoffIntegral_add hadd hφ T (-T) v
  rw [add_neg_cancel, flowBirkhoffIntegral_zero] at h
  linarith

/-- Time-reversal identity $\varphi^{-T}(v) = -\varphi^T(g^{-T}(v))$ for an orbit-continuous
observable along any map $g : \mathbb{R} \to X \to X$ satisfying $g^{s+t}(x) = g^s(g^t(x))$. -/
theorem flowBirkhoffIntegral_neg {g : ℝ → X → X} (hadd : ∀ s t x, g (s + t) x = g s (g t x))
    {φ : X → ℝ} (hφ : IsOrbitContinuous g φ) (T : ℝ) (v : X) :
    flowBirkhoffIntegral g φ (-T) v = -flowBirkhoffIntegral g φ T (g (-T) v) := by
  have h := flowBirkhoffIntegral_add hadd hφ (-T) T v
  rw [neg_add_cancel, flowBirkhoffIntegral_zero] at h
  linarith

/-- Periodic-orbit scaling $\varphi^{n p}(v) = n \varphi^p(v)$ for all $n \in \mathbb{N}$ whenever
$g^p(v) = v$, $g^{s+t}(x) = g^s(g^t(x))$, and $\varphi$ is orbit-continuous along $g$. -/
theorem flowBirkhoffIntegral_nat_mul_period {g : ℝ → X → X}
    (hadd : ∀ s t x, g (s + t) x = g s (g t x)) {φ : X → ℝ} (hφ : IsOrbitContinuous g φ)
    {p : ℝ} {v : X} (hper : g p v = v) (n : ℕ) :
    flowBirkhoffIntegral g φ ((n : ℝ) * p) v = (n : ℝ) * flowBirkhoffIntegral g φ p v := by
  rcases n with _ | m
  · simp
  · suffices h : g (((m + 1 : ℕ) : ℝ) * p) v = v ∧
        flowBirkhoffIntegral g φ (((m + 1 : ℕ) : ℝ) * p) v =
          ((m + 1 : ℕ) : ℝ) * flowBirkhoffIntegral g φ p v from h.2
    induction m with
    | zero => simpa using hper
    | succ k ih =>
      have hsplit : (((k + 1 + 1 : ℕ) : ℝ) * p) = (((k + 1 : ℕ) : ℝ) * p) + p := by
        push_cast; ring
      refine ⟨by rw [hsplit, hadd, hper, ih.1], ?_⟩
      rw [hsplit, flowBirkhoffIntegral_add hadd hφ, ih.1, ih.2]
      push_cast; ring

/-- Two observables $\psi, \varphi : X \to \mathbb{R}$ are boundedly flow-cohomologous on
$\Lambda \subseteq X$ along $g : \mathbb{R} \to X \to X$ (`IsFlowCohomologousOn`) if there exist a
transfer function $\eta : X \to \mathbb{R}$ and a uniform bound $B \in \mathbb{R}$ such that
$|\eta(u)| \le B$ on $\Lambda$ and $\psi^T(v) - \varphi^T(v) = \eta(g^T(v)) - \eta(v)$ for all
$T \in \mathbb{R}$ and $v \in \Lambda$. -/
def IsFlowCohomologousOn (g : ℝ → X → X) (Λ : Set X) (ψ φ : X → ℝ) : Prop :=
  ∃ η : X → ℝ, ∃ B : ℝ, (∀ u ∈ Λ, |η u| ≤ B) ∧
    ∀ T : ℝ, ∀ v ∈ Λ,
      flowBirkhoffIntegral g ψ T v - flowBirkhoffIntegral g φ T v = η (g T v) - η v

/-- Definitional equality for `Dynamics.IsFlowCohomologousOn`. -/
lemma isFlowCohomologousOn_def (g : ℝ → X → X) (Λ : Set X) (ψ φ : X → ℝ) :
    IsFlowCohomologousOn g Λ ψ φ =
      (∃ η : X → ℝ, ∃ B : ℝ, (∀ u ∈ Λ, |η u| ≤ B) ∧
        ∀ T : ℝ, ∀ v ∈ Λ,
          flowBirkhoffIntegral g ψ T v - flowBirkhoffIntegral g φ T v = η (g T v) - η v) := rfl

/-- Characterization of `Dynamics.IsFlowCohomologousOn`. -/
@[simp, grind =]
lemma isFlowCohomologousOn_iff {g : ℝ → X → X} {Λ : Set X} {ψ φ : X → ℝ} :
    IsFlowCohomologousOn g Λ ψ φ ↔
      ∃ η : X → ℝ, ∃ B : ℝ, (∀ u ∈ Λ, |η u| ≤ B) ∧
        ∀ T : ℝ, ∀ v ∈ Λ,
          flowBirkhoffIntegral g ψ T v - flowBirkhoffIntegral g φ T v = η (g T v) - η v :=
  Iff.rfl

/-- Reflexivity of `Dynamics.IsFlowCohomologousOn`. -/
theorem IsFlowCohomologousOn.refl (g : ℝ → X → X) (Λ : Set X) (φ : X → ℝ) :
    IsFlowCohomologousOn g Λ φ φ :=
  ⟨0, 0, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Symmetry of `Dynamics.IsFlowCohomologousOn`. -/
theorem IsFlowCohomologousOn.symm {g : ℝ → X → X} {Λ : Set X} {ψ φ : X → ℝ}
    (h : IsFlowCohomologousOn g Λ ψ φ) :
    IsFlowCohomologousOn g Λ φ ψ := by
  rcases h with ⟨η, B, hB, hcob⟩
  exact ⟨-η, B, fun u hu ↦ by simpa using hB u hu,
    fun T v hv ↦ by simp only [Pi.neg_apply]; linarith [hcob T v hv]⟩

/-- Transitivity of `Dynamics.IsFlowCohomologousOn`. -/
theorem IsFlowCohomologousOn.trans {g : ℝ → X → X} {Λ : Set X} {χ ψ φ : X → ℝ}
    (h₁ : IsFlowCohomologousOn g Λ χ ψ) (h₂ : IsFlowCohomologousOn g Λ ψ φ) :
    IsFlowCohomologousOn g Λ χ φ := by
  rcases h₁ with ⟨η₁, B₁, hB₁, hcob₁⟩
  rcases h₂ with ⟨η₂, B₂, hB₂, hcob₂⟩
  refine ⟨η₁ + η₂, B₁ + B₂, fun u hu ↦ ?_, fun T v hv ↦ ?_⟩
  · exact (abs_add_le (η₁ u) (η₂ u)).trans (add_le_add (hB₁ u hu) (hB₂ u hu))
  · simp only [Pi.add_apply]; linarith [hcob₁ T v hv, hcob₂ T v hv]

/-- Finite continuous-time partition sum $Z_T(\varphi, E) = \sum_{v \in E} e^{\varphi^T(v)}$ over a
finite set $E$. -/
noncomputable def flowFinitePartitionSum (g : ℝ → X → X) (φ : X → ℝ) (T : ℝ)
    (E : Finset X) : ℝ :=
  ∑ v ∈ E, Real.exp (flowBirkhoffIntegral g φ T v)

/-- Definitional equality for `Dynamics.flowFinitePartitionSum`. -/
lemma flowFinitePartitionSum_def (g : ℝ → X → X) (φ : X → ℝ) (T : ℝ) (E : Finset X) :
    flowFinitePartitionSum g φ T E = ∑ v ∈ E, Real.exp (flowBirkhoffIntegral g φ T v) := rfl

/-- The finite partition sum over the empty set is $0$. -/
@[simp, grind =]
theorem flowFinitePartitionSum_empty (g : ℝ → X → X) (φ : X → ℝ) (T : ℝ) :
    flowFinitePartitionSum g φ T ∅ = 0 := by simp [flowFinitePartitionSum_def]

/-- The finite partition sum over a singleton $\{v\}$ is $e^{\varphi^T(v)}$. -/
@[simp, grind =]
theorem flowFinitePartitionSum_singleton (g : ℝ → X → X) (φ : X → ℝ) (T : ℝ) (v : X) :
    flowFinitePartitionSum g φ T {v} = Real.exp (flowBirkhoffIntegral g φ T v) := by
  simp [flowFinitePartitionSum_def]

/-- Every finite partition sum is nonnegative. -/
lemma flowFinitePartitionSum_nonneg (g : ℝ → X → X) (φ : X → ℝ) (T : ℝ) (E : Finset X) :
    0 ≤ flowFinitePartitionSum g φ T E :=
  Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _

end BirkhoffAndCohomology

section BowenPseudometricsAndPressure

variable {X : Type*} [PseudoMetricSpace X]

/-- Continuous-time Bowen pseudometric
$d_T(v, w) = \sup_{t \in [0, \max(T, 0)]} d(g^t(v), g^t(w))$ along $g : \mathbb{R} \to X \to X$. -/
noncomputable def flowBowenDist (g : ℝ → X → X) (T : ℝ) (v w : X) : ℝ :=
  sSup ((fun t : ℝ ↦ dist (g t v) (g t w)) '' Icc 0 (max T 0))

/-- Definitional equality for `Dynamics.flowBowenDist`. -/
lemma flowBowenDist_def (g : ℝ → X → X) (T : ℝ) (v w : X) :
    flowBowenDist g T v w = sSup ((fun t : ℝ ↦ dist (g t v) (g t w)) '' Icc 0 (max T 0)) := rfl

/-- For $T \ge 0$, `Dynamics.flowBowenDist` is the supremum of $d(g^t(v), g^t(w))$ over $[0, T]$. -/
lemma flowBowenDist_eq_sSup_Icc (g : ℝ → X → X) {T : ℝ} (hT : 0 ≤ T) (v w : X) :
    flowBowenDist g T v w = sSup ((fun t : ℝ ↦ dist (g t v) (g t w)) '' Icc 0 T) := by
  rw [flowBowenDist_def, max_eq_left hT]

/-- The Bowen distance from a point to itself vanishes. -/
@[simp, grind =]
theorem flowBowenDist_self (g : ℝ → X → X) (T : ℝ) (v : X) :
    flowBowenDist g T v v = 0 := by
  have hne : (Icc (0 : ℝ) (max T 0)).Nonempty := nonempty_Icc.mpr (le_max_right T 0)
  have himg : ((fun t : ℝ ↦ dist (g t v) (g t v)) '' Icc 0 (max T 0)) = {0} := by
    simp [hne.image_const]
  rw [flowBowenDist_def, himg, csSup_singleton]

/-- For nonpositive horizon $T \le 0$, `Dynamics.flowBowenDist` reduces to $d(g^0(v), g^0(w))$. -/
lemma flowBowenDist_of_nonpos (g : ℝ → X → X) {T : ℝ} (hT : T ≤ 0) (v w : X) :
    flowBowenDist g T v w = dist (g 0 v) (g 0 w) := by
  rw [flowBowenDist_def, max_eq_right hT, Icc_self, image_singleton, csSup_singleton]

/-- At horizon $T = 0$, `Dynamics.flowBowenDist` equals $d(g^0(v), g^0(w))$. -/
@[simp, grind =]
theorem flowBowenDist_zero (g : ℝ → X → X) (v w : X) :
    flowBowenDist g 0 v w = dist (g 0 v) (g 0 w) :=
  flowBowenDist_of_nonpos g le_rfl v w

/-- `Dynamics.flowBowenDist` is always nonnegative. -/
theorem flowBowenDist_nonneg (g : ℝ → X → X) (T : ℝ) (v w : X) :
    0 ≤ flowBowenDist g T v w :=
  Real.sSup_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ dist_nonneg

/-- Symmetry of `Dynamics.flowBowenDist`. -/
theorem flowBowenDist_comm (g : ℝ → X → X) (T : ℝ) (v w : X) :
    flowBowenDist g T v w = flowBowenDist g T w v := by
  simp_rw [flowBowenDist_def, dist_comm]

private lemma bddAbove_dist_flow_Icc (ϕ : Flow ℝ X) (M : ℝ) (v w : X) :
    BddAbove ((fun t : ℝ ↦ dist (ϕ t v) (ϕ t w)) '' Icc 0 M) :=
  (isCompact_Icc.image_of_continuousOn
    ((ϕ.continuous continuous_id continuous_const).dist
      (ϕ.continuous continuous_id continuous_const)).continuousOn).bddAbove

/-- Along a continuous flow $\phi$, the instantaneous distance $d(\phi_t(v), \phi_t(w))$ for
$t \in [0, \max(T, 0)]$ is bounded above by `Dynamics.flowBowenDist`. -/
theorem dist_le_flowBowenDist (ϕ : Flow ℝ X) {T t : ℝ} (ht : t ∈ Icc 0 (max T 0)) (v w : X) :
    dist (ϕ t v) (ϕ t w) ≤ flowBowenDist ϕ T v w :=
  le_csSup (bddAbove_dist_flow_Icc ϕ (max T 0) v w) ⟨t, ht, rfl⟩

/-- Triangle inequality $d_T(u, w) \le d_T(u, v) + d_T(v, w)$ for `Dynamics.flowBowenDist` along
a continuous flow $\phi$. -/
theorem flowBowenDist_triangle (ϕ : Flow ℝ X) (T : ℝ) (u v w : X) :
    flowBowenDist ϕ T u w ≤ flowBowenDist ϕ T u v + flowBowenDist ϕ T v w := by
  have hne : (Icc (0 : ℝ) (max T 0)).Nonempty := nonempty_Icc.mpr (le_max_right T 0)
  rw [flowBowenDist_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (dist_triangle (ϕ t u) (ϕ t v) (ϕ t w)).trans
    (add_le_add (dist_le_flowBowenDist ϕ ht u v) (dist_le_flowBowenDist ϕ ht v w))

/-- Monotonicity of `Dynamics.flowBowenDist` in the time horizon $T_1 \le T_2$ along a continuous
flow $\phi$. -/
theorem flowBowenDist_mono (ϕ : Flow ℝ X) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) (v w : X) :
    flowBowenDist ϕ T₁ v w ≤ flowBowenDist ϕ T₂ v w := by
  have hne : (Icc (0 : ℝ) (max T₁ 0)).Nonempty := nonempty_Icc.mpr (le_max_right T₁ 0)
  have hsub : Icc 0 (max T₁ 0) ⊆ Icc 0 (max T₂ 0) :=
    Icc_subset_Icc_right (max_le_max_right 0 hT)
  rw [flowBowenDist_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact dist_le_flowBowenDist ϕ (hsub ht) v w

/-- Open continuous-time Bowen ball
$B_T(v, \varepsilon) = \{w \in X \mid d_T(v, w) < \varepsilon\}$ around $v \in X$ over horizon
$T \in \mathbb{R}$ at scale $\varepsilon \in \mathbb{R}$. -/
def flowBowenBall (g : ℝ → X → X) (T : ℝ) (v : X) (ε : ℝ) : Set X :=
  {w : X | flowBowenDist g T v w < ε}

/-- Definitional equality for `Dynamics.flowBowenBall`. -/
lemma flowBowenBall_def (g : ℝ → X → X) (T : ℝ) (v : X) (ε : ℝ) :
    flowBowenBall g T v ε = {w : X | flowBowenDist g T v w < ε} := rfl

/-- Membership characterization for `Dynamics.flowBowenBall`. -/
@[simp, grind =]
lemma mem_flowBowenBall_iff {g : ℝ → X → X} {T : ℝ} {v w : X} {ε : ℝ} :
    w ∈ flowBowenBall g T v ε ↔ flowBowenDist g T v w < ε := Iff.rfl

/-- The center $v$ belongs to its own Bowen ball $B_T(v, \varepsilon)$ whenever
$\varepsilon > 0$. -/
lemma self_mem_flowBowenBall (g : ℝ → X → X) (T : ℝ) (v : X) {ε : ℝ} (hε : 0 < ε) :
    v ∈ flowBowenBall g T v ε := by simpa using hε

/-- Along any continuous flow $\phi$, every continuous-time Bowen ball $B_T(v, \varepsilon)$ is
open in $X$. -/
theorem isOpen_flowBowenBall (ϕ : Flow ℝ X) (T : ℝ) (v : X) (ε : ℝ) :
    IsOpen (flowBowenBall ϕ T v ε) := by
  set M := max T 0
  have hne : (Icc (0 : ℝ) M).Nonempty := nonempty_Icc.mpr (le_max_right T 0)
  have heq : flowBowenBall ϕ T v ε = {w : X | ∀ t ∈ Icc (0 : ℝ) M, dist (ϕ t v) (ϕ t w) < ε} := by
    ext w
    rw [mem_flowBowenBall_iff, flowBowenDist_def, Set.mem_ofPred]
    have hcw : ContinuousOn (fun t : ℝ ↦ dist (ϕ t v) (ϕ t w)) (Icc 0 M) :=
      ((ϕ.continuous continuous_id continuous_const).dist
        (ϕ.continuous continuous_id continuous_const)).continuousOn
    obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcw
    have hsSup :
        sSup ((fun t : ℝ ↦ dist (ϕ t v) (ϕ t w)) '' Icc 0 M) = dist (ϕ t₀ v) (ϕ t₀ w) :=
      le_antisymm (csSup_le (hne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact hmax ht))
        (le_csSup (bddAbove_dist_flow_Icc ϕ M v w) ⟨t₀, ht₀, rfl⟩)
    rw [hsSup]
    exact ⟨fun hlt t ht ↦ (hmax ht).trans_lt hlt, fun hall ↦ hall t₀ ht₀⟩
  rw [heq, isOpen_iff_mem_nhds]
  intro w₀ hw₀
  let U : Set (ℝ × X) := {p : ℝ × X | dist (ϕ p.1 v) (ϕ p.1 p.2) < ε}
  have hUo : IsOpen U := isOpen_lt
    ((ϕ.continuous continuous_fst continuous_const).dist
      (ϕ.continuous continuous_fst continuous_snd))
    continuous_const
  have hprod : ∀ t : ℝ, ∃ A : Set ℝ, ∃ B : Set X, IsOpen A ∧ IsOpen B ∧
      (t ∈ Icc (0 : ℝ) M → t ∈ A ∧ w₀ ∈ B ∧ A ×ˢ B ⊆ U) := fun t ↦ by
    by_cases ht : t ∈ Icc (0 : ℝ) M
    · obtain ⟨A, B, hAo, hBo, htA, hwB, hAB⟩ := isOpen_prod_iff.mp hUo t w₀ (hw₀ t ht)
      exact ⟨A, B, hAo, hBo, fun _ ↦ ⟨htA, hwB, hAB⟩⟩
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, fun h ↦ False.elim (ht h)⟩
  choose A B hAo hBo hAB using hprod
  obtain ⟨F, hFIcc, hFfin, hcov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun t _ ↦ hAo t) (fun t ht ↦ mem_biUnion ht (hAB t ht).1)
  have hnhds : (⋂ t ∈ hFfin.toFinset, B t) ∈ 𝓝 w₀ :=
    (Filter.biInter_finset_mem hFfin.toFinset).mpr fun t ht ↦
      (hBo t).mem_nhds (hAB t (hFIcc (hFfin.mem_toFinset.mp ht))).2.1
  filter_upwards [hnhds] with w hw t ht
  obtain ⟨t₁, ht₁F, htt₁⟩ := mem_iUnion₂.mp (hcov ht)
  have hp : (t, w) ∈ A t₁ ×ˢ B t₁ := ⟨htt₁, mem_iInter₂.mp hw t₁ (hFfin.mem_toFinset.mpr ht₁F)⟩
  exact (hAB t₁ (hFIcc ht₁F)).2.2 hp

/-- Along any continuous flow $\phi$, if $2 \varepsilon \le d_T(v_1, v_2)$, then the Bowen balls
$B_T(v_1, \varepsilon)$ and $B_T(v_2, \varepsilon)$ are disjoint. -/
theorem disjoint_flowBowenBall (ϕ : Flow ℝ X) {T ε : ℝ} {v₁ v₂ : X}
    (hsep : 2 * ε ≤ flowBowenDist ϕ T v₁ v₂) :
    Disjoint (flowBowenBall ϕ T v₁ ε) (flowBowenBall ϕ T v₂ ε) := by
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  rw [mem_flowBowenBall_iff] at hw₁ hw₂
  rw [flowBowenDist_comm] at hw₂
  linarith [flowBowenDist_triangle ϕ T v₁ w v₂]

/-- A subset $E \subseteq X$ is $(T, \varepsilon)$-separated along $g : \mathbb{R} \to X \to X$
(`IsFlowSeparated`) if distinct $v_1 \neq v_2$ in $E$ satisfy $d_T(v_1, v_2) \ge \varepsilon$. -/
def IsFlowSeparated (g : ℝ → X → X) (T ε : ℝ) (E : Set X) : Prop :=
  E.Pairwise fun v₁ v₂ ↦ ε ≤ flowBowenDist g T v₁ v₂

/-- Definitional equality for `Dynamics.IsFlowSeparated`. -/
lemma isFlowSeparated_def (g : ℝ → X → X) (T ε : ℝ) (E : Set X) :
    IsFlowSeparated g T ε E = E.Pairwise (fun v₁ v₂ ↦ ε ≤ flowBowenDist g T v₁ v₂) := rfl

/-- Characterization of `Dynamics.IsFlowSeparated`. -/
@[simp, grind =]
lemma isFlowSeparated_iff {g : ℝ → X → X} {T ε : ℝ} {E : Set X} :
    IsFlowSeparated g T ε E ↔ E.Pairwise fun v₁ v₂ ↦ ε ≤ flowBowenDist g T v₁ v₂ := Iff.rfl

/-- The empty set is vacuously $(T, \varepsilon)$-separated. -/
lemma isFlowSeparated_empty (g : ℝ → X → X) (T ε : ℝ) :
    IsFlowSeparated g T ε ∅ := pairwise_empty _

/-- Every singleton set is vacuously $(T, \varepsilon)$-separated. -/
lemma isFlowSeparated_singleton (g : ℝ → X → X) (T ε : ℝ) (v : X) :
    IsFlowSeparated g T ε {v} := pairwise_singleton v _

/-- Antitonicity of `Dynamics.IsFlowSeparated` in the subset and scale. -/
lemma IsFlowSeparated.mono {g : ℝ → X → X} {T ε₁ ε₂ : ℝ} {E₁ E₂ : Set X}
    (h : IsFlowSeparated g T ε₂ E₂) (hE : E₁ ⊆ E₂) (hε : ε₁ ≤ ε₂) :
    IsFlowSeparated g T ε₁ E₁ :=
  fun _ hx _ hy hxy ↦ hε.trans (h (hE hx) (hE hy) hxy)

/-- A subset $F \subseteq X$ is $(T, \varepsilon)$-spanning for $\Lambda \subseteq X$ along
$g : \mathbb{R} \to X \to X$ (`IsFlowSpanning`) if $\Lambda \subseteq \bigcup_{w \in F}
B_T(w, \varepsilon)$. -/
def IsFlowSpanning (g : ℝ → X → X) (T ε : ℝ) (Λ F : Set X) : Prop :=
  Λ ⊆ ⋃ w ∈ F, flowBowenBall g T w ε

/-- Definitional equality for `Dynamics.IsFlowSpanning`. -/
lemma isFlowSpanning_def (g : ℝ → X → X) (T ε : ℝ) (Λ F : Set X) :
    IsFlowSpanning g T ε Λ F = (Λ ⊆ ⋃ w ∈ F, flowBowenBall g T w ε) := rfl

/-- Characterization of `Dynamics.IsFlowSpanning`. -/
@[simp, grind =]
lemma isFlowSpanning_iff {g : ℝ → X → X} {T ε : ℝ} {Λ F : Set X} :
    IsFlowSpanning g T ε Λ F ↔ Λ ⊆ ⋃ w ∈ F, flowBowenBall g T w ε := Iff.rfl

private lemma card_le_of_separated_two_mul_spanning (ϕ : Flow ℝ X) {T δ : ℝ}
    {Λ : Set X} {E F : Finset X} (hEsub : (E : Set X) ⊆ Λ)
    (hEsep : IsFlowSeparated ϕ T (2 * δ) E) (hFspan : IsFlowSpanning ϕ T δ Λ F) :
    E.card ≤ F.card := by
  classical
  have hex : ∀ x : X, x ∈ E → ∃ w ∈ F, x ∈ flowBowenBall ϕ T w δ := fun x hx ↦ by
    simpa using mem_iUnion₂.mp (hFspan (hEsub hx))
  let f : X → X := fun x ↦ if hx : x ∈ E then (hex x hx).choose else x
  have hfx_eq : ∀ x (hx : x ∈ E), f x = (hex x hx).choose :=
    fun x hx ↦ by simp [f, hx]
  have hmaps : MapsTo f E F := fun x hx ↦
    (hfx_eq x hx) ▸ (hex x hx).choose_spec.1
  have hinj : InjOn f E := fun x hx y hy hxy ↦ by
    by_contra hne
    have hbx : x ∈ flowBowenBall ϕ T (f x) δ :=
      (hfx_eq x hx) ▸ (hex x hx).choose_spec.2
    have hby : y ∈ flowBowenBall ϕ T (f x) δ := by
      rw [hxy, hfx_eq y hy]; exact (hex y hy).choose_spec.2
    rw [mem_flowBowenBall_iff, flowBowenDist_comm] at hbx
    rw [mem_flowBowenBall_iff] at hby
    have hsep := hEsep hx hy hne
    linarith [flowBowenDist_triangle ϕ T x (f x) y]
  exact Finset.card_le_card_of_injOn f hmaps hinj

/-- On any compact subset $\Lambda \subseteq X$ under a continuous flow $\phi$, for every
$T \in \mathbb{R}$ and $\varepsilon > 0$ there exists a finite subset $E \subseteq \Lambda$ that is
simultaneously $(T, \varepsilon)$-separated and $(T, \varepsilon)$-spanning for $\Lambda$. -/
theorem exists_finite_isFlowSeparated_and_isFlowSpanning_of_isCompact (ϕ : Flow ℝ X)
    {Λ : Set X} (hK : IsCompact Λ) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set X, E ⊆ Λ ∧ E.Finite ∧ IsFlowSeparated ϕ T ε E ∧ IsFlowSpanning ϕ T ε Λ E := by
  classical
  obtain ⟨F₀, hF₀sub, hF₀fin, hF₀cov⟩ := hK.elim_finite_subcover_image
    (fun v _ ↦ isOpen_flowBowenBall ϕ T v (ε / 2))
    (fun v hv ↦ mem_biUnion hv (self_mem_flowBowenBall ϕ T v (half_pos hε)))
  have hF₀span : IsFlowSpanning ϕ T (ε / 2) Λ hF₀fin.toFinset := by
    simpa [isFlowSpanning_iff] using hF₀cov
  have hcard_bdd : ∀ E : Finset X, (E : Set X) ⊆ Λ → IsFlowSeparated ϕ T ε E →
      E.card ≤ hF₀fin.toFinset.card := fun E hEsub hEsep ↦ by
    have hE2 : IsFlowSeparated ϕ T (2 * (ε / 2)) E := by ring_nf; exact hEsep
    exact card_le_of_separated_two_mul_spanning ϕ hEsub hE2 hF₀span
  let S : Set ℕ :=
    {k : ℕ | ∃ E : Finset X, (E : Set X) ⊆ Λ ∧ IsFlowSeparated ϕ T ε E ∧ E.card = k}
  have hSne : S.Nonempty := ⟨0, ∅, by simp, by simp, rfl⟩
  have hSbdd : BddAbove S :=
    ⟨hF₀fin.toFinset.card, fun _ ⟨E, hEsub, hEsep, hk⟩ ↦ hk ▸ hcard_bdd E hEsub hEsep⟩
  obtain ⟨E, hEsub, hEsep, hEcard⟩ := Nat.sSup_mem hSne hSbdd
  refine ⟨E, hEsub, E.finite_toSet, hEsep, fun v hv ↦ ?_⟩
  by_contra hnot
  have hall : ∀ w ∈ E, ε ≤ flowBowenDist ϕ T w v := fun w hw ↦ by
    by_contra hlt
    push Not at hlt
    exact hnot (mem_iUnion₂.mpr ⟨w, hw, hlt⟩)
  have hv_notMem : v ∉ E := fun hvE ↦ by
    have h0 := hall v hvE; rw [flowBowenDist_self] at h0; linarith
  have hins_sub : ((insert v E : Finset X) : Set X) ⊆ Λ := by
    rw [Finset.coe_insert]; exact insert_subset hv hEsub
  have hins_sep : IsFlowSeparated ϕ T ε (insert v E : Finset X) := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hxE <;>
      rcases Finset.mem_insert.mp hy with rfl | hyE
    · exact False.elim (hxy rfl)
    · rw [flowBowenDist_comm]; exact hall y hyE
    · exact hall x hxE
    · exact hEsep hxE hyE hxy
  have hle_sup : (insert v E).card ≤ sSup S :=
    le_csSup hSbdd ⟨insert v E, hins_sub, hins_sep, rfl⟩
  rw [Finset.card_insert_of_notMem hv_notMem, hEcard] at hle_sup
  omega

/-- Supremum $N(\varphi, \Lambda, T, \delta)$ of finite $(T, \delta)$-separated partition sums
inside $\Lambda \subseteq X$. -/
noncomputable def flowPartitionSup (g : ℝ → X → X) (Λ : Set X) (φ : X → ℝ) (T δ : ℝ) : ℝ :=
  sSup ((flowFinitePartitionSum g φ T) ''
    {E : Finset X | (E : Set X) ⊆ Λ ∧ IsFlowSeparated g T δ E})

/-- Definitional equality for `Dynamics.flowPartitionSup`. -/
lemma flowPartitionSup_def (g : ℝ → X → X) (Λ : Set X) (φ : X → ℝ) (T δ : ℝ) :
    flowPartitionSup g Λ φ T δ =
      sSup ((flowFinitePartitionSum g φ T) ''
        {E : Finset X | (E : Set X) ⊆ Λ ∧ IsFlowSeparated g T δ E}) := rfl

/-- The separated partition-sum supremum `Dynamics.flowPartitionSup` is nonnegative. -/
lemma flowPartitionSup_nonneg (g : ℝ → X → X) (Λ : Set X) (φ : X → ℝ) (T δ : ℝ) :
    0 ≤ flowPartitionSup g Λ φ T δ :=
  Real.sSup_nonneg fun _ ⟨E, _, hEq⟩ ↦ hEq ▸ flowFinitePartitionSum_nonneg g φ T E

/-- On a nonempty set $\Lambda$, the separated partition-sum supremum `Dynamics.flowPartitionSup`
is strictly positive whenever the family of separated partition sums is bounded above. -/
lemma flowPartitionSup_pos {g : ℝ → X → X} {Λ : Set X} (hΛ : Λ.Nonempty) (φ : X → ℝ) (T δ : ℝ)
    (hbdd : BddAbove ((flowFinitePartitionSum g φ T) ''
      {E : Finset X | (E : Set X) ⊆ Λ ∧ IsFlowSeparated g T δ E})) :
    0 < flowPartitionSup g Λ φ T δ := by
  rcases hΛ with ⟨v₀, hv₀⟩
  have hmem : ({v₀} : Finset X) ∈ {E : Finset X | (E : Set X) ⊆ Λ ∧ IsFlowSeparated g T δ E} :=
    ⟨by simpa using hv₀, by simp⟩
  have hle := le_csSup hbdd ⟨{v₀}, hmem, rfl⟩
  rw [flowFinitePartitionSum_singleton] at hle
  exact (Real.exp_pos _).trans_le hle

/-- Scale-$\delta$ Bowen topological pressure
$P_{\mathrm{top}}(g, \Lambda, \varphi, \delta) =
\inf_{T_0 > 0} \sup_{T \ge T_0} \frac{1}{T} \log N(\varphi, \Lambda, T, \delta)$. -/
noncomputable def flowPressureAt (g : ℝ → X → X) (Λ : Set X) (φ : X → ℝ) (δ : ℝ) : ℝ :=
  sInf ((fun T₀ : ℝ ↦
    sSup ((fun T : ℝ ↦ Real.log (flowPartitionSup g Λ φ T δ) / T) '' Ici T₀)) '' Ioi 0)

/-- Definitional equality for `Dynamics.flowPressureAt`. -/
lemma flowPressureAt_def (g : ℝ → X → X) (Λ : Set X) (φ : X → ℝ) (δ : ℝ) :
    flowPressureAt g Λ φ δ =
      sInf ((fun T₀ : ℝ ↦
        sSup ((fun T : ℝ ↦ Real.log (flowPartitionSup g Λ φ T δ) / T) '' Ici T₀)) '' Ioi 0) := rfl

/-- Bowen topological pressure
$P_{\mathrm{top}}(g, \Lambda, \varphi) = \sup_{\delta > 0} P_{\mathrm{top}}(g, \Lambda, \varphi,
\delta)$ on $\Lambda \subseteq X$. -/
noncomputable def flowTopologicalPressure (g : ℝ → X → X) (Λ : Set X) (φ : X → ℝ) : ℝ :=
  sSup ((flowPressureAt g Λ φ) '' Ioi 0)

/-- Definitional equality for `Dynamics.flowTopologicalPressure`. -/
lemma flowTopologicalPressure_def (g : ℝ → X → X) (Λ : Set X) (φ : X → ℝ) :
    flowTopologicalPressure g Λ φ = sSup ((flowPressureAt g Λ φ) '' Ioi 0) := rfl

end BowenPseudometricsAndPressure

end Dynamics
