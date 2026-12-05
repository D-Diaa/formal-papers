module

public import PaperLib.Optimization.Control.PoincareCartanCalibration

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Isaacs' Usable Part, Minimum-Time Control, and Double-Integrator Envelopes

Domain-agnostic foundations for Isaacs' usable-part boundary geometry, minimum-time target
reachability with retrograde time-reversal and affine non-dimensionalization, and universal
envelope bounds for the controlled double integrator on `EuclideanSpace ℝ (Fin 2)`:

1. **Isaacs' Usable Part (`UP`), Boundary (`BUP`), and Non-Usable Part (`NUP`)**: normal drift
   infimum (`Dynamics.isaacsNormalDrift`), the three-way boundary partition
   (`Dynamics.IsInUsablePart`, `Dynamics.IsInBoundaryUsablePart`, `Dynamics.IsInNonUsablePart`),
   exact disjoint trichotomy (`Dynamics.isaacs_usablePart_trichotomy`), compact-continuous
   infimum characterizations, Isaacs' time-optimal Hamiltonian (`Dynamics.isaacsTimeHamiltonian`),
   unique positive terminal costate characterization on `UP`
   (`Dynamics.isaacs_terminal_costate_existsUnique`) with non-existence on `NUP`/`BUP`, and smooth
   sublevel non-penetration along trajectories approaching `NUP`
   (`Dynamics.not_approach_of_isInNonUsablePart`,
   `Dynamics.not_approach_caratheodory_of_isInNonUsablePart`).
2. **Minimum-Time Target Reachability, Retrograde Duality, and Affine Scaling**: Carathéodory
   minimum-time admissibility and global time-optimality (`Dynamics.IsMinTimeAdmissibleToTarget`,
   `Dynamics.IsTimeOptimalToTarget`), piecewise-admissible process bridge, retrograde curve
   involution and Carathéodory ODE duality (`Dynamics.retrogradeCurve`,
   `Dynamics.hasDerivAt_retrogradeCurve`, `Dynamics.isCaratheodoryAdmissibleOn_retrograde_iff`),
   and affine time-state rescaling (`Dynamics.isCaratheodoryAdmissibleOn_timeState_rescale`).
3. **Double-Integrator Dynamics, Universal Envelopes, and Witnesses**: the planar double
   integrator (`Dynamics.doubleIntegratorField`), exact integral representations, velocity and
   position envelopes, two-phase tent upper and lower position bounds
   (`Dynamics.doubleIntegrator_fst_le_twoPhase_tent`,
   `Dynamics.doubleIntegrator_twoPhase_tent_le_fst`), the linear-adjoint pairing inequality
   (`Dynamics.doubleIntegrator_adjoint_pairing_ge`), unit-disk `UP`/`BUP`/`NUP` witnesses, and
   concrete minimum-time optimality witnesses.

## Main declarations

- **Sec. 1**: `Dynamics.isaacsNormalDrift`, `Dynamics.IsInUsablePart`,
  `Dynamics.IsInNonUsablePart`, `Dynamics.IsInBoundaryUsablePart`,
  `Dynamics.isaacs_usablePart_trichotomy`, `Dynamics.isInUsablePart_iff_isaacsNormalDrift_lt_zero`,
  `Dynamics.isInBoundaryUsablePart_iff_isaacsNormalDrift_eq_zero`,
  `Dynamics.isInNonUsablePart_iff_isaacsNormalDrift_pos`, `Dynamics.isaacsTimeHamiltonian`,
  `Dynamics.isaacs_terminal_costate_existsUnique`,
  `Dynamics.not_isaacs_terminal_costate_of_nonUsablePart`,
  `Dynamics.not_isaacs_terminal_costate_of_boundaryUsablePart`,
  `Dynamics.not_approach_of_isInNonUsablePart`,
  `Dynamics.not_approach_caratheodory_of_isInNonUsablePart`.
- **Sec. 2**: `Dynamics.IsMinTimeAdmissibleToTarget`,
  `Dynamics.IsMinTimeAdmissibleToTarget.of_isPiecewiseAdmissibleProcess`,
  `Dynamics.IsTimeOptimalToTarget`, `Dynamics.retrogradeCurve`,
  `Dynamics.hasDerivAt_retrogradeCurve`, `Dynamics.isCaratheodoryAdmissibleOn_retrograde_iff`,
  `Dynamics.isCaratheodoryAdmissibleOn_timeState_rescale`.
- **Sec. 3**: `Dynamics.doubleIntegratorField`, `Dynamics.doubleIntegrator_snd_eq_add_integral`,
  `Dynamics.doubleIntegrator_fst_eq_add_integral`, `Dynamics.doubleIntegrator_abs_snd_sub_le`,
  `Dynamics.doubleIntegrator_fst_bounds`, `Dynamics.doubleIntegrator_fst_le_twoPhase_tent`,
  `Dynamics.doubleIntegrator_twoPhase_tent_le_fst`, `Dynamics.doubleIntegrator_adjoint_pairing_ge`,
  `Dynamics.doubleIntegrator_unitDisk_usablePart_witness`,
  `Dynamics.doubleIntegrator_unitDisk_boundaryUsablePart_witness`,
  `Dynamics.doubleIntegrator_unitDisk_nonUsablePart_witness`,
  `Dynamics.isTimeOptimalToTarget_doubleIntegrator_bangBang`,
  `Dynamics.not_isMinTimeAdmissibleToTarget_doubleIntegrator_lt_two`,
  `Dynamics.isTimeOptimalToTarget_doubleIntegrator_halfSpace`.
-/

public section

open Filter MeasureTheory Set Topology TauCeti
open scoped Interval

namespace Dynamics

/-! ### 1. Isaacs' Usable Part (`UP`), Boundary (`BUP`), and Non-Usable Part (`NUP`) -/

section IsaacsUsablePart

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Infimal outward normal drift `inf_{u ∈ Ω} ⟪n, f(x, u)⟫` at state `x` with normal `n`. -/
noncomputable def isaacsNormalDrift (f : E → U → E) (Ω : Set U) (x n : E) : ℝ :=
  sInf ((fun u ↦ inner ℝ n (f x u)) '' Ω)

lemma isaacsNormalDrift_def (f : E → U → E) (Ω : Set U) :
    isaacsNormalDrift f Ω = fun x n ↦ sInf ((fun u ↦ inner ℝ n (f x u)) '' Ω) := by rfl

@[simp, grind =] lemma isaacsNormalDrift_apply (f : E → U → E) (Ω : Set U) (x n : E) :
    isaacsNormalDrift f Ω x n = sInf ((fun u ↦ inner ℝ n (f x u)) '' Ω) := by rfl

/-- `x` lies in **Isaacs' usable part** (`UP`) for outward normal `n` when some control `u ∈ Ω`
yields strictly inward velocity `⟪n, f(x, u)⟫ < 0`. -/
@[expose] def IsInUsablePart (f : E → U → E) (Ω : Set U) (x n : E) : Prop :=
  ∃ u ∈ Ω, inner ℝ n (f x u) < 0

lemma isInUsablePart_def (f : E → U → E) (Ω : Set U) (x n : E) :
    IsInUsablePart f Ω x n = (∃ u ∈ Ω, inner ℝ n (f x u) < 0) := by rfl

lemma isInUsablePart_iff {f : E → U → E} {Ω : Set U} {x n : E} :
    IsInUsablePart f Ω x n ↔ ∃ u ∈ Ω, inner ℝ n (f x u) < 0 := by rfl

/-- `x` lies in the **non-usable part** (`NUP`) for outward normal `n` when outward normal drift is
uniformly bounded below by some `c > 0` across `Ω`. -/
@[expose] def IsInNonUsablePart (f : E → U → E) (Ω : Set U) (x n : E) : Prop :=
  ∃ c > 0, ∀ u ∈ Ω, c ≤ inner ℝ n (f x u)

lemma isInNonUsablePart_def (f : E → U → E) (Ω : Set U) (x n : E) :
    IsInNonUsablePart f Ω x n = (∃ c > 0, ∀ u ∈ Ω, c ≤ inner ℝ n (f x u)) := by rfl

lemma isInNonUsablePart_iff {f : E → U → E} {Ω : Set U} {x n : E} :
    IsInNonUsablePart f Ω x n ↔ ∃ c > 0, ∀ u ∈ Ω, c ≤ inner ℝ n (f x u) := by rfl

/-- `x` lies in the **boundary of the usable part** (`BUP`) for outward normal `n` when no
control in `Ω` points strictly inward (`0 ≤ ⟪n, f(x, u)⟫` on `Ω`) and `x ∉ NUP`. -/
@[expose] def IsInBoundaryUsablePart (f : E → U → E) (Ω : Set U) (x n : E) : Prop :=
  (∀ u ∈ Ω, 0 ≤ inner ℝ n (f x u)) ∧ ¬ IsInNonUsablePart f Ω x n

lemma isInBoundaryUsablePart_def (f : E → U → E) (Ω : Set U) (x n : E) :
    IsInBoundaryUsablePart f Ω x n =
      ((∀ u ∈ Ω, 0 ≤ inner ℝ n (f x u)) ∧ ¬ IsInNonUsablePart f Ω x n) := by rfl

lemma isInBoundaryUsablePart_iff {f : E → U → E} {Ω : Set U} {x n : E} :
    IsInBoundaryUsablePart f Ω x n ↔
      (∀ u ∈ Ω, 0 ≤ inner ℝ n (f x u)) ∧ ¬ IsInNonUsablePart f Ω x n := by rfl

/-- **Exact disjoint trichotomy** partitioning boundary points into `UP`, `BUP`, and `NUP`. -/
theorem isaacs_usablePart_trichotomy (f : E → U → E) (Ω : Set U) (x n : E) :
    (IsInUsablePart f Ω x n ∨ IsInBoundaryUsablePart f Ω x n ∨ IsInNonUsablePart f Ω x n) ∧
      ¬ (IsInUsablePart f Ω x n ∧ IsInBoundaryUsablePart f Ω x n) ∧
      ¬ (IsInUsablePart f Ω x n ∧ IsInNonUsablePart f Ω x n) ∧
      ¬ (IsInBoundaryUsablePart f Ω x n ∧ IsInNonUsablePart f Ω x n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hup : IsInUsablePart f Ω x n
    · exact Or.inl hup
    · have hnn : ∀ u ∈ Ω, 0 ≤ inner ℝ n (f x u) := fun u hu ↦ by
        by_contra hlt; push Not at hlt; exact hup ⟨u, hu, hlt⟩
      by_cases hnup : IsInNonUsablePart f Ω x n
      · exact Or.inr (Or.inr hnup)
      · exact Or.inr (Or.inl ⟨hnn, hnup⟩)
  · rintro ⟨⟨u, hu, hlt⟩, ⟨hnn, -⟩⟩; exact absurd (hnn u hu) (not_le_of_gt hlt)
  · rintro ⟨⟨u, hu, hlt⟩, ⟨c, hc, hle⟩⟩; linarith [hle u hu]
  · rintro ⟨⟨-, hnot⟩, hnup⟩; exact hnot hnup

/-- On compact nonempty `Ω` with continuous `f x`, the infimal normal drift `isaacsNormalDrift`
is attained at some `u₀ ∈ Ω`. -/
theorem exists_isMinOn_isaacsNormalDrift [TopologicalSpace U] {f : E → U → E} {Ω : Set U}
    {x n : E} (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (hf : ContinuousOn (f x) Ω) :
    ∃ u₀ ∈ Ω, inner ℝ n (f x u₀) = isaacsNormalDrift f Ω x n ∧
      ∀ u ∈ Ω, isaacsNormalDrift f Ω x n ≤ inner ℝ n (f x u) := by
  have hcont : ContinuousOn (fun u ↦ inner ℝ n (f x u)) Ω :=
    (continuous_const.inner continuous_id).comp_continuousOn hf
  obtain ⟨u₀, hu₀, hmin⟩ := hΩ_comp.exists_isMinOn hΩ_ne hcont
  have hbdd : BddBelow ((fun u ↦ inner ℝ n (f x u)) '' Ω) :=
    ⟨inner ℝ n (f x u₀), by rintro _ ⟨u, hu, rfl⟩; exact hmin hu⟩
  have hinf : isaacsNormalDrift f Ω x n = inner ℝ n (f x u₀) :=
    le_antisymm (csInf_le hbdd ⟨u₀, hu₀, rfl⟩)
      (le_csInf (hΩ_ne.image _) fun _ ⟨u, hu, hy⟩ ↦ hy ▸ hmin hu)
  exact ⟨u₀, hu₀, hinf.symm, fun u hu ↦ hinf ▸ hmin hu⟩

/-- Compact-continuous characterization of `UP`:
`IsInUsablePart f Ω x n ↔ isaacsNormalDrift f Ω x n < 0`. -/
theorem isInUsablePart_iff_isaacsNormalDrift_lt_zero [TopologicalSpace U] {f : E → U → E}
    {Ω : Set U} {x n : E} (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hf : ContinuousOn (f x) Ω) :
    IsInUsablePart f Ω x n ↔ isaacsNormalDrift f Ω x n < 0 := by
  obtain ⟨u₀, hu₀, hu₀_eq, hmin⟩ := exists_isMinOn_isaacsNormalDrift (n := n) hΩ_comp hΩ_ne hf
  exact ⟨fun ⟨u, hu, hlt⟩ ↦ (hmin u hu).trans_lt hlt, fun hlt ↦ ⟨u₀, hu₀, hu₀_eq.symm ▸ hlt⟩⟩

/-- Compact-continuous characterization of `NUP`:
`IsInNonUsablePart f Ω x n ↔ 0 < isaacsNormalDrift f Ω x n`. -/
theorem isInNonUsablePart_iff_isaacsNormalDrift_pos [TopologicalSpace U] {f : E → U → E}
    {Ω : Set U} {x n : E} (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hf : ContinuousOn (f x) Ω) :
    IsInNonUsablePart f Ω x n ↔ 0 < isaacsNormalDrift f Ω x n := by
  obtain ⟨u₀, hu₀, hu₀_eq, hmin⟩ := exists_isMinOn_isaacsNormalDrift (n := n) hΩ_comp hΩ_ne hf
  exact ⟨fun ⟨c, hc, hle⟩ ↦ hc.trans_le (hu₀_eq ▸ hle u₀ hu₀),
    fun hpos ↦ ⟨isaacsNormalDrift f Ω x n, hpos, hmin⟩⟩

/-- Compact-continuous characterization of `BUP`:
`IsInBoundaryUsablePart f Ω x n ↔ isaacsNormalDrift f Ω x n = 0`. -/
theorem isInBoundaryUsablePart_iff_isaacsNormalDrift_eq_zero [TopologicalSpace U] {f : E → U → E}
    {Ω : Set U} {x n : E} (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hf : ContinuousOn (f x) Ω) :
    IsInBoundaryUsablePart f Ω x n ↔ isaacsNormalDrift f Ω x n = 0 := by
  rw [isInBoundaryUsablePart_iff,
    isInNonUsablePart_iff_isaacsNormalDrift_pos hΩ_comp hΩ_ne hf]
  obtain ⟨u₀, hu₀, hu₀_eq, hmin⟩ := exists_isMinOn_isaacsNormalDrift (n := n) hΩ_comp hΩ_ne hf
  exact ⟨fun ⟨hnn, hnot⟩ ↦ le_antisymm (not_lt.mp hnot) (hu₀_eq ▸ hnn u₀ hu₀),
    fun hzero ↦ ⟨fun u hu ↦ hzero ▸ hmin u hu, by rw [hzero]; exact lt_irrefl 0⟩⟩

/-- Compact-continuous attainment characterization of `BUP`: drift is nonnegative on `Ω` and
vanishes at some `u₀ ∈ Ω`. -/
theorem isInBoundaryUsablePart_iff_attains_zero [TopologicalSpace U] {f : E → U → E}
    {Ω : Set U} {x n : E} (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hf : ContinuousOn (f x) Ω) :
    IsInBoundaryUsablePart f Ω x n ↔
      (∀ u ∈ Ω, 0 ≤ inner ℝ n (f x u)) ∧ ∃ u₀ ∈ Ω, inner ℝ n (f x u₀) = 0 := by
  rw [isInBoundaryUsablePart_iff_isaacsNormalDrift_eq_zero hΩ_comp hΩ_ne hf]
  obtain ⟨u₀, hu₀, hu₀_eq, hmin⟩ := exists_isMinOn_isaacsNormalDrift (n := n) hΩ_comp hΩ_ne hf
  exact ⟨fun hzero ↦ ⟨fun u hu ↦ hzero ▸ hmin u hu, u₀, hu₀, hu₀_eq.trans hzero⟩,
    fun ⟨hnn, u₁, hu₁, hzero₁⟩ ↦ le_antisymm (hzero₁ ▸ hmin u₁ hu₁) (hu₀_eq ▸ hnn u₀ hu₀)⟩

/-- Isaacs' minimum-time control Hamiltonian `1 + ⟪p, f(x, u)⟫`. -/
def isaacsTimeHamiltonian (f : E → U → E) (x p : E) (u : U) : ℝ :=
  1 + inner ℝ p (f x u)

lemma isaacsTimeHamiltonian_def (f : E → U → E) :
    isaacsTimeHamiltonian f = fun x p u ↦ 1 + inner ℝ p (f x u) := by rfl

@[simp, grind =] lemma isaacsTimeHamiltonian_apply (f : E → U → E) (x p : E) (u : U) :
    isaacsTimeHamiltonian f x p u = 1 + inner ℝ p (f x u) := by rfl

/-- Explicit multiplier formula `a = -(isaacsNormalDrift f Ω x n)⁻¹` for Isaacs' terminal
costate on `UP`. -/
theorem isaacs_terminal_costate_mem [TopologicalSpace U] {f : E → U → E} {Ω : Set U}
    {x n : E} (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (hf : ContinuousOn (f x) Ω)
    (hup : IsInUsablePart f Ω x n) :
    let a := -(isaacsNormalDrift f Ω x n)⁻¹
    0 < a ∧ (∀ u ∈ Ω, 0 ≤ isaacsTimeHamiltonian f x (a • n) u) ∧
      ∃ u ∈ Ω, isaacsTimeHamiltonian f x (a • n) u = 0 := by
  have hd_lt := (isInUsablePart_iff_isaacsNormalDrift_lt_zero (n := n) hΩ_comp hΩ_ne hf).mp hup
  obtain ⟨u₀, hu₀, hu₀_eq, hmin⟩ := exists_isMinOn_isaacsNormalDrift (n := n) hΩ_comp hΩ_ne hf
  have ha_pos : 0 < -(isaacsNormalDrift f Ω x n)⁻¹ := by rw [neg_pos, inv_lt_zero]; exact hd_lt
  refine ⟨ha_pos, fun u hu ↦ ?_, u₀, hu₀, ?_⟩
  · simp only [isaacsTimeHamiltonian_apply, inner_smul_left, RCLike.conj_to_real]
    have hmul := mul_le_mul_of_nonneg_left (hmin u hu) ha_pos.le
    rw [neg_mul, inv_mul_cancel₀ hd_lt.ne] at hmul; linarith
  · simp only [isaacsTimeHamiltonian_apply, inner_smul_left, RCLike.conj_to_real, hu₀_eq,
      neg_mul, inv_mul_cancel₀ hd_lt.ne, add_neg_cancel]

/-- Uniqueness equation for any positive Isaacs terminal costate multiplier `a > 0` on `UP`. -/
theorem isaacs_terminal_costate_eq [TopologicalSpace U] {f : E → U → E} {Ω : Set U}
    {x n : E} (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (hf : ContinuousOn (f x) Ω)
    (hup : IsInUsablePart f Ω x n) {a : ℝ} (ha_pos : 0 < a)
    (hnonneg : ∀ u ∈ Ω, 0 ≤ isaacsTimeHamiltonian f x (a • n) u)
    (hatt : ∃ u ∈ Ω, isaacsTimeHamiltonian f x (a • n) u = 0) :
    a = -(isaacsNormalDrift f Ω x n)⁻¹ := by
  have hd_lt := (isInUsablePart_iff_isaacsNormalDrift_lt_zero (n := n) hΩ_comp hΩ_ne hf).mp hup
  obtain ⟨u₀, hu₀, hu₀_eq, hmin⟩ := exists_isMinOn_isaacsNormalDrift (n := n) hΩ_comp hΩ_ne hf
  obtain ⟨u₁, hu₁, hu₁_eq⟩ := hatt
  have h1 := hnonneg u₀ hu₀
  simp only [isaacsTimeHamiltonian_apply, inner_smul_left, RCLike.conj_to_real] at h1 hu₁_eq
  rw [hu₀_eq] at h1
  have h3 := mul_le_mul_of_nonneg_left (hmin u₁ hu₁) ha_pos.le
  have hprod : a * isaacsNormalDrift f Ω x n = -1 := by linarith
  calc a = a * (isaacsNormalDrift f Ω x n * (isaacsNormalDrift f Ω x n)⁻¹) := by
          rw [mul_inv_cancel₀ hd_lt.ne, mul_one]
    _ = -(isaacsNormalDrift f Ω x n)⁻¹ := by rw [← mul_assoc, hprod, neg_one_mul]

/-- **Isaacs terminal costate theorem.** On `IsInUsablePart f Ω x n` (with compact nonempty `Ω`
and continuous `f x`), there exists a unique `a > 0` satisfying
`∀ u ∈ Ω, 0 ≤ isaacsTimeHamiltonian f x (a • n) u` and
`∃ u ∈ Ω, isaacsTimeHamiltonian f x (a • n) u = 0`, namely `a = -(isaacsNormalDrift f Ω x n)⁻¹`.
-/
theorem isaacs_terminal_costate_existsUnique [TopologicalSpace U] {f : E → U → E} {Ω : Set U}
    {x n : E} (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (hf : ContinuousOn (f x) Ω)
    (hup : IsInUsablePart f Ω x n) :
    ∃! a : ℝ, 0 < a ∧ (∀ u ∈ Ω, 0 ≤ isaacsTimeHamiltonian f x (a • n) u) ∧
      ∃ u ∈ Ω, isaacsTimeHamiltonian f x (a • n) u = 0 :=
  ⟨-(isaacsNormalDrift f Ω x n)⁻¹, isaacs_terminal_costate_mem hΩ_comp hΩ_ne hf hup,
    fun _ ha ↦ isaacs_terminal_costate_eq hΩ_comp hΩ_ne hf hup ha.1 ha.2.1 ha.2.2⟩

private lemma not_isaacs_terminal_costate_of_forall_inner_nonneg {f : E → U → E} {Ω : Set U}
    {x n : E} (hnn : ∀ u ∈ Ω, 0 ≤ inner ℝ n (f x u)) {a : ℝ} (ha : 0 ≤ a) :
    ¬ ((∀ u ∈ Ω, 0 ≤ isaacsTimeHamiltonian f x (a • n) u) ∧
      ∃ u ∈ Ω, isaacsTimeHamiltonian f x (a • n) u = 0) := by
  rintro ⟨-, u, hu, hzero⟩
  simp only [isaacsTimeHamiltonian_apply, inner_smul_left, RCLike.conj_to_real] at hzero
  linarith [mul_nonneg ha (hnn u hu)]

/-- On `IsInNonUsablePart`, no `a ≥ 0` (in particular no `a > 0`) satisfies the Isaacs terminal
costate conditions. -/
theorem not_isaacs_terminal_costate_of_nonUsablePart {f : E → U → E} {Ω : Set U} {x n : E}
    (hnup : IsInNonUsablePart f Ω x n) {a : ℝ} (ha : 0 ≤ a) :
    ¬ ((∀ u ∈ Ω, 0 ≤ isaacsTimeHamiltonian f x (a • n) u) ∧
      ∃ u ∈ Ω, isaacsTimeHamiltonian f x (a • n) u = 0) :=
  let ⟨_, hc, hle⟩ := hnup
  not_isaacs_terminal_costate_of_forall_inner_nonneg (fun u hu ↦ hc.le.trans (hle u hu)) ha

/-- On `IsInBoundaryUsablePart`, no nonnegative multiplier `a ≥ 0` satisfies the Isaacs terminal
costate conditions. -/
theorem not_isaacs_terminal_costate_of_boundaryUsablePart {f : E → U → E} {Ω : Set U} {x n : E}
    (hbup : IsInBoundaryUsablePart f Ω x n) {a : ℝ} (ha : 0 ≤ a) :
    ¬ ((∀ u ∈ Ω, 0 ≤ isaacsTimeHamiltonian f x (a • n) u) ∧
      ∃ u ∈ Ω, isaacsTimeHamiltonian f x (a • n) u = 0) :=
  not_isaacs_terminal_costate_of_forall_inner_nonneg hbup.1 ha

/-- When the normal drift vanishes identically on `Ω` (`∀ u ∈ Ω, ⟪n, f(x, u)⟫ = 0`), no `a : ℝ`
of either sign satisfies the Isaacs terminal costate conditions. -/
theorem not_isaacs_terminal_costate_of_inner_eq_zero {f : E → U → E} {Ω : Set U} {x n : E}
    (hzero : ∀ u ∈ Ω, inner ℝ n (f x u) = 0) (a : ℝ) :
    ¬ ((∀ u ∈ Ω, 0 ≤ isaacsTimeHamiltonian f x (a • n) u) ∧
      ∃ u ∈ Ω, isaacsTimeHamiltonian f x (a • n) u = 0) := by
  rintro ⟨-, u, hu, hH⟩
  simp only [isaacsTimeHamiltonian_apply, inner_smul_left, RCLike.conj_to_real,
    hzero u hu, mul_zero, add_zero, one_ne_zero] at hH

/-- **Smooth sublevel non-penetration theorem.** If `g : E → ℝ` has Fréchet derivative `inner ℝ n ·`
at `x`, `g x = 0`, and `x` lies in `IsInNonUsablePart f Ω x n`, then any trajectory `γ` arriving at
`x = γ t_f` from the left (`a < t_f`) with left derivative `f x u_f` (`u_f ∈ Ω`) must already lie in
`{y | g y < 0}` at some `t ∈ (a, t_f)`, ruling out approach from `{y | g y ≥ 0}` or with `g ∘ γ`
decreasing on `[a, t_f]`. -/
theorem not_approach_of_isInNonUsablePart {f : E → U → E} {Ω : Set U} {x n : E} {g : E → ℝ}
    {γ : ℝ → E} {a t_f : ℝ} {u_f : U}
    (hg_deriv : HasFDerivAt g (innerSL ℝ n) x) (hgx : g x = 0)
    (hnup : IsInNonUsablePart f Ω x n) (hat : a < t_f) (hend : γ t_f = x)
    (hu_f : u_f ∈ Ω) (hderiv : HasDerivWithinAt γ (f x u_f) (Iic t_f) t_f) :
    ∃ t ∈ Ioo a t_f, g (γ t) < 0 := by
  obtain ⟨c, hc, hle⟩ := hnup
  have hcomp : HasDerivWithinAt (g ∘ γ) (inner ℝ n (f x u_f)) (Iic t_f) t_f := by
    simpa only [innerSL_apply_apply] using (hend ▸ hg_deriv).comp_hasDerivWithinAt t_f hderiv
  have hIio : Iic t_f \ {t_f} = Iio t_f := by ext s; simp [lt_iff_le_and_ne]
  have hslope : Tendsto (slope (g ∘ γ) t_f) (𝓝[<] t_f) (𝓝 (inner ℝ n (f x u_f))) := by
    have htend := hasDerivWithinAt_iff_tendsto_slope.mp hcomp
    rwa [hIio] at htend
  have hev_pos := hslope.eventually (Ioi_mem_nhds (hc.trans_le (hle u_f hu_f)))
  have hev_Ioo : ∀ᶠ t in 𝓝[<] t_f, t ∈ Ioo a t_f := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hat), self_mem_nhdsWithin] with t ht1 ht2
    exact ⟨ht1, ht2⟩
  obtain ⟨t, ht_Ioo, ht_slope⟩ := (hev_Ioo.and hev_pos).exists
  simp only [slope_def_field, Function.comp_apply, hend, hgx, sub_zero, div_pos_iff]
    at ht_slope
  rcases ht_slope with ⟨_, hgt⟩ | ⟨hlt, _⟩
  · exact absurd hgt (not_lt_of_gt (sub_neg.mpr ht_Ioo.2))
  · exact ⟨t, ht_Ioo, hlt⟩

private lemma exists_nhds_inner_ge_and_norm_le [TopologicalSpace U] {f : E → U → E}
    {Ω : Set U} {V : Set E} {x n : E} {c : ℝ}
    (hV : IsOpen V) (hxV : x ∈ V) (hΩ_comp : IsCompact Ω)
    (hf_cont : ContinuousOn (Function.uncurry f) (V ×ˢ Ω))
    (hc : 0 < c) (hle : ∀ u ∈ Ω, c ≤ inner ℝ n (f x u)) :
    ∃ W ∈ 𝓝 x, ∃ M > 0, ∀ y ∈ W, ∀ v ∈ Ω, c / 2 ≤ inner ℝ n (f y v) ∧ ‖f y v‖ ≤ M := by
  classical
  by_cases hΩ_ne : Ω.Nonempty
  · have hfx_cont : ContinuousOn (fun u ↦ ‖f x u‖) Ω :=
      (hf_cont.comp (continuousOn_const.prodMk continuousOn_id) fun u hu ↦ ⟨hxV, hu⟩).norm
    obtain ⟨u_m, _, hmax_fx⟩ := hΩ_comp.exists_isMaxOn hΩ_ne hfx_cont
    have hf_in_cont : ContinuousOn (fun q : E × U ↦ inner ℝ n (f q.1 q.2)) (V ×ˢ Ω) :=
      (continuous_const.inner continuous_id).comp_continuousOn hf_cont
    have hopen_sub : ∀ v : U, ∃ (W_v : Set E) (O_v : Set U),
        IsOpen W_v ∧ IsOpen O_v ∧ x ∈ W_v ∧ (v ∉ Ω → O_v = ∅) ∧
          (v ∈ Ω → v ∈ O_v ∧ ∀ y ∈ W_v, ∀ w ∈ O_v ∩ Ω,
            c / 2 < inner ℝ n (f y w) ∧ ‖f y w‖ < ‖f x u_m‖ + 1) := by
      intro v
      by_cases hv : v ∈ Ω
      · have hlt1 : c / 2 < (fun q : E × U ↦ inner ℝ n (f q.1 q.2)) (x, v) := by
          dsimp only; linarith [hle v hv]
        have hlt2 : ‖(Function.uncurry f) (x, v)‖ < ‖f x u_m‖ + 1 := by
          have hle_fx : ‖f x v‖ ≤ ‖f x u_m‖ := hmax_fx hv
          simp only [Function.uncurry_apply_pair]; linarith
        have hcont1 := (hf_in_cont.continuousWithinAt ⟨hxV, hv⟩).eventually (Ioi_mem_nhds hlt1)
        have hcont2 := (hf_cont.norm.continuousWithinAt ⟨hxV, hv⟩).eventually (Iio_mem_nhds hlt2)
        have hcont_at := hcont1.and hcont2
        rw [nhdsWithin_prod_eq, eventually_prod_iff] at hcont_at
        rcases hcont_at with ⟨p₁, hp₁, p₂, hp₂, hp_imp⟩
        rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp₁ with ⟨W₁, hW₁, hW₁_sub⟩
        rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp₂ with ⟨O₁, hO₁, hO₁_sub⟩
        rcases mem_nhds_iff.mp (inter_mem hW₁ (hV.mem_nhds hxV)) with ⟨W_v, hW_v, hW_o, hxW⟩
        rcases mem_nhds_iff.mp hO₁ with ⟨O_v, hO_v, hO_o, hvO⟩
        exact ⟨W_v, O_v, hW_o, hO_o, hxW, fun hnv ↦ absurd hv hnv, fun _ ↦ ⟨hvO,
          fun y hy w hw ↦ hp_imp (hW₁_sub (hW_v hy)) (hO₁_sub ⟨hO_v hw.1, hw.2⟩)⟩⟩
      · exact ⟨V, ∅, hV, isOpen_empty, hxV, fun _ ↦ rfl, fun hv' ↦ absurd hv' hv⟩
    choose W_v O_v hW_o hO_o hxW hO_empty hspec using hopen_sub
    obtain ⟨F, hF_cov⟩ := hΩ_comp.elim_finite_subcover O_v hO_o
      fun v hv ↦ mem_iUnion.mpr ⟨v, (hspec v hv).1⟩
    let W₀ : Set E := V ∩ ⋂ v ∈ F, W_v v
    have hW₀_open : IsOpen W₀ :=
      hV.inter (F.finite_toSet.isOpen_biInter fun v _ ↦ hW_o v)
    have hW₀_mem : x ∈ W₀ := ⟨hxV, mem_iInter₂.mpr fun v _ ↦ hxW v⟩
    refine ⟨W₀, hW₀_open.mem_nhds hW₀_mem, max (‖f x u_m‖ + 1) 1, by positivity,
      fun y hy v hv ↦ ?_⟩
    obtain ⟨w, hwF, hvw⟩ := mem_iUnion₂.mp (hF_cov hv)
    have hwΩ : w ∈ Ω := by by_contra hnw; rw [hO_empty w hnw] at hvw; exact hvw
    have hpair := (hspec w hwΩ).2 y (mem_iInter₂.mp hy.2 w hwF) v ⟨hvw, hv⟩
    exact ⟨hpair.1.le, hpair.2.le.trans (le_max_left _ _)⟩
  · rw [not_nonempty_iff_eq_empty] at hΩ_ne
    exact ⟨V, hV.mem_nhds hxV, 1, one_pos, fun _ _ v hv ↦ by simp [hΩ_ne] at hv⟩

/-- **Carathéodory sublevel non-penetration theorem.** When `Ω` is compact, `f` is jointly
continuous near `{x} ×ˢ Ω`, `g` has Fréchet derivative `inner ℝ n ·` at `x` with `g x = 0`, and
`IsInNonUsablePart f Ω x n` holds, every Carathéodory trajectory `(γ, u)` arriving at `γ t_f = x`
from `a < t_f` satisfies `g (γ t) < 0` for all `t` in a left neighborhood `[t₀, t_f)` of `t_f`. -/
theorem not_approach_caratheodory_of_isInNonUsablePart [TopologicalSpace U] [CompleteSpace E]
    {f : E → U → E} {φ : E → U → ℝ} {Ω : Set U} {V : Set E} {x n : E} {g : E → ℝ}
    {γ : ℝ → E} {u : ℝ → U} {a t_f : ℝ}
    (hV : IsOpen V) (hxV : x ∈ V) (hΩ_comp : IsCompact Ω)
    (hf_cont : ContinuousOn (Function.uncurry f) (V ×ˢ Ω))
    (hg_deriv : HasFDerivAt g (innerSL ℝ n) x) (hgx : g x = 0)
    (hnup : IsInNonUsablePart f Ω x n) (hat : a < t_f)
    (hadm : IsCaratheodoryAdmissibleOn f φ Ω a t_f γ u) (hend : γ t_f = x) :
    ∃ t₀ ∈ Ioo a t_f, ∀ t ∈ Ico t₀ t_f, g (γ t) < 0 := by
  obtain ⟨c, hc, hle⟩ := hnup
  obtain ⟨-, hγ_cont, hu_ae, hf_int, -, hγ_int⟩ := isCaratheodoryAdmissibleOn_iff.mp hadm
  obtain ⟨W, hW_nhds, M, hM_pos, hW_bd⟩ :=
    exists_nhds_inner_ge_and_norm_le hV hxV hΩ_comp hf_cont hc hle
  let ε : ℝ := c / (4 * M)
  have hε_pos : 0 < ε := by positivity
  have hlo : ∀ᶠ y in 𝓝 x, ‖g y - inner ℝ n (y - x)‖ ≤ ε * ‖y - x‖ := by
    filter_upwards [(Asymptotics.isLittleO_iff.mp hg_deriv.isLittleO) hε_pos] with y hy
    simpa only [hgx, sub_zero, innerSL_apply_apply] using hy
  have hγ_tend : Tendsto γ (𝓝[Icc a t_f] t_f) (𝓝 x) :=
    hend ▸ (hγ_cont t_f (right_mem_Icc.mpr hat.le)).tendsto
  have hev := hγ_tend.eventually (inter_mem hW_nhds hlo)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let t₀ : ℝ := max ((a + t_f) / 2) (t_f - δ / 2)
  have ht₀_Ioo : t₀ ∈ Ioo a t_f :=
    ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith) (by linarith)⟩
  refine ⟨t₀, ht₀_Ioo, fun t ht ↦ ?_⟩
  have hsub_t : Icc t t_f ⊆ Icc a t_f := Icc_subset_Icc (ht₀_Ioo.1.le.trans ht.1) le_rfl
  have hmem_U : ∀ s ∈ Icc t t_f,
      γ s ∈ W ∧ ‖g (γ s) - inner ℝ n (γ s - x)‖ ≤ ε * ‖γ s - x‖ := fun s hs ↦ by
    refine hδ ?_ (hsub_t hs)
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    linarith [le_max_right ((a + t_f) / 2) (t_f - δ / 2), ht.1, hs.1]
  have hint_sub : IntervalIntegrable (fun s ↦ f (γ s) (u s)) volume t t_f :=
    hf_int.mono_set (uIcc_subset_uIcc
      ((uIcc_of_le hat.le).symm ▸ (hsub_t (left_mem_Icc.mpr ht.2.le))) right_mem_uIcc)
  have hdiff_eq : x - γ t = ∫ s in t..t_f, f (γ s) (u s) := by
    rw [← hend, hγ_int t_f (right_mem_Icc.mpr hat.le),
      hγ_int t (hsub_t (left_mem_Icc.mpr ht.2.le)), add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left hf_int
      (hf_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
        ((uIcc_of_le hat.le).symm ▸ (hsub_t (left_mem_Icc.mpr ht.2.le)))))
  have hu_sub : ∀ᵐ s ∂volume.restrict (Icc t t_f), u s ∈ Ω :=
    ae_restrict_of_ae_restrict_of_subset hsub_t hu_ae
  have hnorm_le : ‖γ t - x‖ ≤ M * (t_f - t) := by
    rw [norm_sub_rev, hdiff_eq]
    have hpt : ∀ᵐ s, s ∈ Ioc t t_f → ‖f (γ s) (u s)‖ ≤ M := by
      rw [← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hu_sub,
        ae_restrict_mem measurableSet_Ioc] with s hs_u hs_Ioc
      exact (hW_bd (γ s) (hmem_U s (Ioc_subset_Icc_self hs_Ioc)).1 (u s) hs_u).2
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      intervalIntegral.norm_integral_le_of_norm_le ht.2.le hpt intervalIntegrable_const
  have hinner_ge : (c / 2) * (t_f - t) ≤ inner ℝ n (x - γ t) := by
    rw [hdiff_eq]
    change (c / 2) * (t_f - t) ≤ innerSL ℝ n (∫ s in t..t_f, f (γ s) (u s))
    rw [← (innerSL ℝ n).intervalIntegral_comp_comm hint_sub]
    have hint_in : IntervalIntegrable (fun s ↦ innerSL ℝ n (f (γ s) (u s))) volume t t_f :=
      ⟨(innerSL ℝ n).integrable_comp hint_sub.1, (innerSL ℝ n).integrable_comp hint_sub.2⟩
    have hpt : ∀ᵐ s ∂volume.restrict (Icc t t_f), c / 2 ≤ innerSL ℝ n (f (γ s) (u s)) := by
      filter_upwards [hu_sub, ae_restrict_mem measurableSet_Icc] with s hs_u hs_Icc
      simpa only [innerSL_apply_apply] using (hW_bd (γ s) (hmem_U s hs_Icc).1 (u s) hs_u).1
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      intervalIntegral.integral_mono_ae_restrict ht.2.le intervalIntegrable_const hint_in hpt
  have hg_err : |g (γ t) - inner ℝ n (γ t - x)| ≤ (c / 4) * (t_f - t) := by
    have h1 := (hmem_U t (left_mem_Icc.mpr ht.2.le)).2
    have h2 : ε * ‖γ t - x‖ ≤ ε * (M * (t_f - t)) := mul_le_mul_of_nonneg_left hnorm_le hε_pos.le
    have h3 : ε * (M * (t_f - t)) = (c / 4) * (t_f - t) := by
      dsimp only [ε]; field_simp [hM_pos.ne']
    exact (Real.norm_eq_abs _).symm.trans_le (h1.trans (h2.trans_eq h3))
  have hneg_in : inner ℝ n (γ t - x) ≤ -(c / 2) * (t_f - t) := by
    rw [show γ t - x = -(x - γ t) by abel, inner_neg_right]; linarith
  linarith [(abs_le.mp hg_err).2, mul_pos hc (sub_pos.mpr ht.2)]

end IsaacsUsablePart

/-! ### 2. Minimum-Time Target Reachability, Retrograde Duality, and Scaling -/

section MinTimeAndRetrograde

section Reachability

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A pair `(x, u)` is **minimum-time admissible to target `T`** from `x₀` in horizon `t_f ≥ 0`
under `(f, Ω)` if it is Carathéodory admissible for `(f, 1)` on `[0, t_f]` with `x 0 = x₀` and
`x t_f ∈ T`. -/
@[expose] def IsMinTimeAdmissibleToTarget (f : E → U → E) (Ω : Set U) (x₀ : E) (T : Set E)
    (t_f : ℝ) (x : ℝ → E) (u : ℝ → U) : Prop :=
  0 ≤ t_f ∧ IsCaratheodoryAdmissibleOn f (fun _ _ ↦ 1) Ω 0 t_f x u ∧ x 0 = x₀ ∧ x t_f ∈ T

lemma isMinTimeAdmissibleToTarget_def (f : E → U → E) (Ω : Set U) (x₀ : E) (T : Set E)
    (t_f : ℝ) (x : ℝ → E) (u : ℝ → U) :
    IsMinTimeAdmissibleToTarget f Ω x₀ T t_f x u =
      (0 ≤ t_f ∧ IsCaratheodoryAdmissibleOn f (fun _ _ ↦ 1) Ω 0 t_f x u ∧
        x 0 = x₀ ∧ x t_f ∈ T) := by rfl

lemma isMinTimeAdmissibleToTarget_iff {f : E → U → E} {Ω : Set U} {x₀ : E}
    {T : Set E} {t_f : ℝ} {x : ℝ → E} {u : ℝ → U} :
    IsMinTimeAdmissibleToTarget f Ω x₀ T t_f x u ↔
      0 ≤ t_f ∧ IsCaratheodoryAdmissibleOn f (fun _ _ ↦ 1) Ω 0 t_f x u ∧
        x 0 = x₀ ∧ x t_f ∈ T := by rfl

/-- `(t_f, x, u)` is **globally time-optimal to `T`** from `x₀` under `(f, Ω)` if it is
minimum-time admissible to `T` at time `t_f` and `t_f ≤ t'` for every competing admissible pair. -/
@[expose] def IsTimeOptimalToTarget (f : E → U → E) (Ω : Set U) (x₀ : E) (T : Set E)
    (t_f : ℝ) (x : ℝ → E) (u : ℝ → U) : Prop :=
  IsMinTimeAdmissibleToTarget f Ω x₀ T t_f x u ∧
    ∀ t' x' u', IsMinTimeAdmissibleToTarget f Ω x₀ T t' x' u' → t_f ≤ t'

lemma isTimeOptimalToTarget_def (f : E → U → E) (Ω : Set U) (x₀ : E) (T : Set E)
    (t_f : ℝ) (x : ℝ → E) (u : ℝ → U) :
    IsTimeOptimalToTarget f Ω x₀ T t_f x u =
      (IsMinTimeAdmissibleToTarget f Ω x₀ T t_f x u ∧
        ∀ t' x' u', IsMinTimeAdmissibleToTarget f Ω x₀ T t' x' u' → t_f ≤ t') := by rfl

lemma isTimeOptimalToTarget_iff {f : E → U → E} {Ω : Set U} {x₀ : E}
    {T : Set E} {t_f : ℝ} {x : ℝ → E} {u : ℝ → U} :
    IsTimeOptimalToTarget f Ω x₀ T t_f x u ↔
      IsMinTimeAdmissibleToTarget f Ω x₀ T t_f x u ∧
        ∀ t' x' u', IsMinTimeAdmissibleToTarget f Ω x₀ T t' x' u' → t_f ≤ t' := by rfl

end Reachability

/-- Bridge from `Dynamics.IsPiecewiseAdmissibleProcess` to `Dynamics.IsMinTimeAdmissibleToTarget`.
-/
theorem IsMinTimeAdmissibleToTarget.of_isPiecewiseAdmissibleProcess
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → U → H} {L : ℝ → H → U → ℝ} {Ω : Set U} {x₀ : H} {T : Set H}
    {t_f : ℝ} {x : ℝ → H} {u : ℝ → U}
    (htf : 0 ≤ t_f) (hproc : IsPiecewiseAdmissibleProcess (fun _ ↦ f) L Ω 0 t_f x₀ x u)
    (hterm : x t_f ∈ T) :
    IsMinTimeAdmissibleToTarget f Ω x₀ T t_f x u := by
  obtain ⟨hx0, hx_cont, hu_mem, hf_int, -, F, hode⟩ := isPiecewiseAdmissibleProcess_iff.mp hproc
  refine isMinTimeAdmissibleToTarget_iff.mpr ⟨htf, isCaratheodoryAdmissibleOn_iff.mpr ⟨htf, hx_cont,
    (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall hu_mem),
    hf_int, intervalIntegrable_const, fun t ht ↦ ?_⟩, hx0, hterm⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
    (hx_cont.mono ((uIcc_of_le ht.1).symm ▸ Icc_subset_Icc_right ht.2))
    (fun s hs ↦ hode s ⟨⟨by simpa only [min_eq_left ht.1] using hs.1.1,
      (by simpa only [max_eq_right ht.1] using hs.1.2 : s < t).trans_le ht.2⟩, hs.2⟩)
    (hf_int.mono_set (uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le htf).symm ▸ ht))),
    add_sub_cancel]

section RetrogradeAndScaling

/-- **Retrograde time-reversal** `τ ↦ γ (t_f - τ)` of a curve `γ : ℝ → X`. -/
def retrogradeCurve {X : Type*} (t_f : ℝ) (γ : ℝ → X) (τ : ℝ) : X :=
  γ (t_f - τ)

lemma retrogradeCurve_def {X : Type*} (t_f : ℝ) (γ : ℝ → X) :
    retrogradeCurve t_f γ = fun τ ↦ γ (t_f - τ) := by rfl

@[simp, grind =] lemma retrogradeCurve_apply {X : Type*} (t_f : ℝ) (γ : ℝ → X) (τ : ℝ) :
    retrogradeCurve t_f γ τ = γ (t_f - τ) := by rfl

@[simp, grind =] lemma retrogradeCurve_retrogradeCurve {X : Type*} (t_f : ℝ) (γ : ℝ → X) :
    retrogradeCurve t_f (retrogradeCurve t_f γ) = γ := by ext τ; simp [retrogradeCurve]

/-- Differentiation rule for `Dynamics.retrogradeCurve`:
`(d/dτ) γ(t_f - τ) = -γ'(t_f - τ)`. -/
theorem hasDerivAt_retrogradeCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t_f τ : ℝ} {γ : ℝ → E} {v : E} (hγ : HasDerivAt γ v (t_f - τ)) :
    HasDerivAt (retrogradeCurve t_f γ) (-v) τ := by
  have hd : HasDerivAt (fun s : ℝ ↦ t_f - s) (-1) τ := (hasDerivAt_id τ).const_sub t_f
  simpa only [retrogradeCurve_def, Function.comp_def, neg_smul, one_smul] using hγ.scomp τ hd

private lemma measurePreserving_sub_left_Icc (t_f : ℝ) :
    MeasurePreserving (fun τ ↦ t_f - τ)
      (volume.restrict (Icc 0 t_f)) (volume.restrict (Icc 0 t_f)) := by
  have hpre : (fun τ ↦ t_f - τ) ⁻¹' Icc 0 t_f = Icc 0 t_f := by
    ext τ; simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t_f).restrict_preimage
    (s := Icc 0 t_f) measurableSet_Icc
  rwa [hpre] at hmp

private lemma isCaratheodoryAdmissibleOn_retrograde_mp
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {φ : E → U → ℝ} {Ω : Set U} {t_f : ℝ} (htf : 0 ≤ t_f)
    {x : ℝ → E} {u : ℝ → U}
    (h : IsCaratheodoryAdmissibleOn f φ Ω 0 t_f x u) :
    IsCaratheodoryAdmissibleOn (fun y v ↦ -f y v) φ Ω 0 t_f
      (retrogradeCurve t_f x) (fun τ ↦ u (t_f - τ)) := by
  obtain ⟨-, hx_cont, hu_ae, hf_int, hφ_int, hx_int⟩ := isCaratheodoryAdmissibleOn_iff.mp h
  have hmap : MapsTo (fun τ ↦ t_f - τ) (Icc 0 t_f) (Icc 0 t_f) :=
    fun τ hτ ↦ ⟨sub_nonneg.mpr hτ.2, sub_le_self t_f hτ.1⟩
  have hf_rev : IntervalIntegrable (fun τ ↦ f (x (t_f - τ)) (u (t_f - τ))) volume 0 t_f := by
    simpa only [sub_zero, sub_self] using (hf_int.comp_sub_left t_f).symm
  have hφ_rev : IntervalIntegrable (fun τ ↦ φ (x (t_f - τ)) (u (t_f - τ))) volume 0 t_f := by
    simpa only [sub_zero, sub_self] using (hφ_int.comp_sub_left t_f).symm
  refine isCaratheodoryAdmissibleOn_iff.mpr ⟨htf,
    hx_cont.comp (continuous_const.sub continuous_id).continuousOn hmap,
    (measurePreserving_sub_left_Icc t_f).quasiMeasurePreserving.ae hu_ae,
    hf_rev.neg, hφ_rev, fun τ hτ ↦ ?_⟩
  have hcomp : (∫ σ in (0 : ℝ)..τ, -f (retrogradeCurve t_f x σ) (u (t_f - σ))) =
      -∫ s in (t_f - τ)..t_f, f (x s) (u s) := by
    rw [intervalIntegral.integral_neg]; congr 1
    simpa only [retrogradeCurve_apply, sub_zero] using
      intervalIntegral.integral_comp_sub_left (fun s ↦ f (x s) (u s)) t_f (a := 0) (b := τ)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf_int.mono_set (uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le htf).symm ▸ hmap hτ)))
    (hf_int.mono_set (uIcc_subset_uIcc ((uIcc_of_le htf).symm ▸ hmap hτ) right_mem_uIcc))
  rw [retrogradeCurve_apply, retrogradeCurve_apply, sub_zero, hcomp, ← sub_eq_add_neg,
    hx_int t_f (right_mem_Icc.mpr htf), ← hsplit, hx_int (t_f - τ) (hmap hτ)]; abel

/-- **Retrograde Carathéodory ODE duality.** For `0 ≤ t_f`, `(x, u)` is Carathéodory admissible
for `(f, φ)` on `[0, t_f]` if and only if `(retrogradeCurve t_f x, fun τ ↦ u (t_f - τ))` is
Carathéodory admissible for `(fun y v ↦ -f y v, φ)` on `[0, t_f]`. -/
theorem isCaratheodoryAdmissibleOn_retrograde_iff
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {φ : E → U → ℝ} {Ω : Set U} {t_f : ℝ} (htf : 0 ≤ t_f)
    {x : ℝ → E} {u : ℝ → U} :
    IsCaratheodoryAdmissibleOn f φ Ω 0 t_f x u ↔
      IsCaratheodoryAdmissibleOn (fun y v ↦ -f y v) φ Ω 0 t_f
        (retrogradeCurve t_f x) (fun τ ↦ u (t_f - τ)) :=
  ⟨isCaratheodoryAdmissibleOn_retrograde_mp htf, fun hrev ↦ by
    simpa only [neg_neg, retrogradeCurve_retrogradeCurve, sub_sub_cancel] using
      isCaratheodoryAdmissibleOn_retrograde_mp htf hrev⟩

private lemma intervalIntegrable_comp_mul_left_iff {G : Type*} [NormedAddCommGroup G]
    {g : ℝ → G} {a b c : ℝ} (hc_ne : c ≠ 0) :
    IntervalIntegrable (fun τ ↦ g (c * τ)) volume a b ↔
      IntervalIntegrable g volume (c * a) (c * b) := by
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · have h1 := hi.comp_mul_left (c := c⁻¹)
    simp only [div_inv_eq_mul, mul_comm _ c] at h1
    exact h1.congr fun t _ ↦ by simp [mul_inv_cancel_left₀ hc_ne]
  · have h1 := hi.comp_mul_left (c := c)
    rwa [mul_div_cancel_left₀ a hc_ne, mul_div_cancel_left₀ b hc_ne] at h1

/-- **General affine time-state scaling (non-dimensionalization).** Given `L > 0` and `V > 0`,
rescaling `x̃(τ) = L⁻¹ • x ((L / V) * τ)` and `ũ(τ) = u ((L / V) * τ)` on `[a, b]` transforms
Carathéodory admissibility for `(fun y v ↦ V⁻¹ • f (L • y) v, fun y v ↦ φ (L • y) v)` on
`[a, b]` equivalently to Carathéodory admissibility for `(f, φ)` on `[(L / V) * a, (L / V) * b]`.
-/
theorem isCaratheodoryAdmissibleOn_timeState_rescale
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {φ : E → U → ℝ} {Ω : Set U} {L V a b : ℝ}
    (hL : 0 < L) (hV : 0 < V) {x : ℝ → E} {u : ℝ → U} :
    IsCaratheodoryAdmissibleOn (fun y v ↦ V⁻¹ • f (L • y) v) (fun y v ↦ φ (L • y) v) Ω
        a b (fun τ ↦ L⁻¹ • x ((L / V) * τ)) (fun τ ↦ u ((L / V) * τ)) ↔
      IsCaratheodoryAdmissibleOn f φ Ω ((L / V) * a) ((L / V) * b) x u := by
  let c : ℝ := L / V
  have hc_pos : 0 < c := div_pos hL hV
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hL_ne : L ≠ 0 := hL.ne'
  have hV_ne : V ≠ 0 := hV.ne'
  have hmap_ab : MapsTo (fun τ ↦ c * τ) (Icc a b) (Icc (c * a) (c * b)) :=
    fun τ hτ ↦ ⟨mul_le_mul_of_nonneg_left hτ.1 hc_pos.le,
      mul_le_mul_of_nonneg_left hτ.2 hc_pos.le⟩
  have hmap_inv : MapsTo (fun t ↦ c⁻¹ * t) (Icc (c * a) (c * b)) (Icc a b) := fun t ht ↦
    ⟨by simpa only [inv_mul_cancel_left₀ hc_ne] using
        mul_le_mul_of_nonneg_left ht.1 (inv_nonneg.mpr hc_pos.le),
      by simpa only [inv_mul_cancel_left₀ hc_ne] using
        mul_le_mul_of_nonneg_left ht.2 (inv_nonneg.mpr hc_pos.le)⟩
  rw [isCaratheodoryAdmissibleOn_iff, isCaratheodoryAdmissibleOn_iff]
  have hle_iff : a ≤ b ↔ c * a ≤ c * b := (mul_le_mul_iff_right₀ hc_pos).symm
  have hcont_iff : ContinuousOn (fun τ ↦ L⁻¹ • x (c * τ)) (Icc a b) ↔
      ContinuousOn x (Icc (c * a) (c * b)) := by
    refine ⟨fun hc_on ↦ ((hc_on.comp (continuous_const.mul continuous_id).continuousOn
        hmap_inv).const_smul L).congr fun t _ ↦ ?_,
      fun hc_on ↦ (hc_on.comp (continuous_const.mul continuous_id).continuousOn
        hmap_ab).const_smul L⁻¹⟩
    simp only [Pi.smul_apply, Function.comp_apply, Pi.mul_apply, id_eq,
      mul_inv_cancel_left₀ hc_ne, smul_inv_smul₀ hL_ne]
  have hae_iff : (∀ᵐ τ ∂volume.restrict (Icc a b), u (c * τ) ∈ Ω) ↔
      ∀ᵐ t ∂volume.restrict (Icc (c * a) (c * b)), u t ∈ Ω := by
    have hq1 : QuasiMeasurePreserving (c * ·) volume volume :=
      ⟨(measurable_const_mul c).aemeasurable, by
        rw [Real.map_volume_mul_left hc_ne]; exact Measure.smul_absolutelyContinuous⟩
    have hq2 : QuasiMeasurePreserving (c⁻¹ * ·) volume volume :=
      ⟨(measurable_const_mul c⁻¹).aemeasurable, by
        rw [Real.map_volume_mul_left (inv_ne_zero hc_ne)]; exact Measure.smul_absolutelyContinuous⟩
    rw [ae_restrict_iff' measurableSet_Icc, ae_restrict_iff' measurableSet_Icc]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · filter_upwards [hq2.ae h] with t ht ht_mem
      have h1 := ht (hmap_inv ht_mem)
      rwa [mul_inv_cancel_left₀ hc_ne] at h1
    · filter_upwards [hq1.ae h] with τ hτ hτ_mem
      exact hτ (hmap_ab hτ_mem)
  have hf_int_iff :
      IntervalIntegrable (fun τ ↦ V⁻¹ • f (L • (L⁻¹ • x (c * τ))) (u (c * τ))) volume a b ↔
        IntervalIntegrable (fun t ↦ f (x t) (u t)) volume (c * a) (c * b) := by
    simp_rw [smul_inv_smul₀ hL_ne]
    refine ⟨fun hi ↦ (intervalIntegrable_comp_mul_left_iff hc_ne).mp ?_,
      fun hi ↦ ((intervalIntegrable_comp_mul_left_iff hc_ne).mpr hi).smul V⁻¹⟩
    exact (hi.smul V).congr fun τ _ ↦ by simp only [Pi.smul_apply, smul_inv_smul₀ hV_ne]
  have hφ_int_iff :
      IntervalIntegrable (fun τ ↦ φ (L • (L⁻¹ • x (c * τ))) (u (c * τ))) volume a b ↔
        IntervalIntegrable (fun t ↦ φ (x t) (u t)) volume (c * a) (c * b) := by
    simp_rw [smul_inv_smul₀ hL_ne]
    exact intervalIntegrable_comp_mul_left_iff (g := fun t ↦ φ (x t) (u t)) hc_ne
  have hint_iff :
      (∀ τ ∈ Icc a b, L⁻¹ • x (c * τ) = L⁻¹ • x (c * a) +
        ∫ σ in a..τ, V⁻¹ • f (L • (L⁻¹ • x (c * σ))) (u (c * σ))) ↔
      (∀ t ∈ Icc (c * a) (c * b), x t = x (c * a) + ∫ s in (c * a)..t, f (x s) (u s)) := by
    simp_rw [smul_inv_smul₀ hL_ne]
    have hcomp_eq : ∀ τ : ℝ, (∫ σ in a..τ, V⁻¹ • f (x (c * σ)) (u (c * σ))) =
        L⁻¹ • ∫ s in (c * a)..(c * τ), f (x s) (u s) := fun τ ↦ by
      rw [intervalIntegral.integral_smul,
        intervalIntegral.integral_comp_mul_left (fun s ↦ f (x s) (u s)) hc_ne, smul_smul]
      congr 1; dsimp only [c]; field_simp [hL_ne, hV_ne]
    refine ⟨fun h t ht ↦ ?_, fun h τ hτ ↦ ?_⟩
    · have hτ := h (c⁻¹ * t) (hmap_inv ht)
      rw [mul_inv_cancel_left₀ hc_ne, hcomp_eq, ← smul_add] at hτ
      have hL_app := congrArg (L • ·) hτ
      rw [mul_inv_cancel_left₀ hc_ne] at hL_app
      simpa only [smul_inv_smul₀ hL_ne] using hL_app
    · rw [hcomp_eq, ← smul_add]
      exact congrArg (L⁻¹ • ·) (h (c * τ) (hmap_ab hτ))
  exact and_congr hle_iff (and_congr hcont_iff (and_congr hae_iff
    (and_congr hf_int_iff (and_congr hφ_int_iff hint_iff))))

end RetrogradeAndScaling

end MinTimeAndRetrograde

/-! ### 3. Double-Integrator Dynamics, Universal Envelopes, and Witnesses -/

section DoubleIntegrator

/-- Planar **double-integrator control vector field** `x' = (x₂, α u)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def doubleIntegratorField (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 1 else α * u)

lemma doubleIntegratorField_def (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    doubleIntegratorField α x u =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 1 else α * u) := by rfl

@[simp, grind =] lemma doubleIntegratorField_zero (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    doubleIntegratorField α x u 0 = x 1 := by rfl

@[simp, grind =] lemma doubleIntegratorField_one (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    doubleIntegratorField α x u 1 = α * u := by rfl

private noncomputable def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

@[simp] private lemma coordCLM_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordCLM i x = x i := by rfl

private lemma intervalIntegrable_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {g : ℝ → E}
    (L : E →L[ℝ] F) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t ↦ L (g t)) volume a b :=
  ⟨L.integrable_comp hg.1, L.integrable_comp hg.2⟩

private lemma doubleIntegrator_intervalIntegrable_vel {α T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    {u : ℝ → ℝ}
    (hadm : IsCaratheodoryAdmissibleOn (doubleIntegratorField α) (fun _ _ ↦ (1 : ℝ))
      (Icc (-1) 1) 0 T x u) :
    IntervalIntegrable (fun s ↦ α * u s) volume 0 T := by
  have hf_int := (isCaratheodoryAdmissibleOn_iff.mp hadm).2.2.2.1
  simpa only [coordCLM_apply, doubleIntegratorField_one] using
    intervalIntegrable_clm_comp (coordCLM 1) hf_int

/-- Along any Carathéodory admissible double-integrator trajectory on `[0, T]`, the velocity
coordinate satisfies `x t 1 = x 0 1 + α * ∫ s in 0..t, u s`. -/
theorem doubleIntegrator_snd_eq_add_integral {α T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    {u : ℝ → ℝ}
    (hadm : IsCaratheodoryAdmissibleOn (doubleIntegratorField α) (fun _ _ ↦ (1 : ℝ))
      (Icc (-1) 1) 0 T x u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t 1 = x 0 1 + α * ∫ s in (0 : ℝ)..t, u s := by
  obtain ⟨hT, -, -, hf_int, -, hx_int⟩ := isCaratheodoryAdmissibleOn_iff.mp hadm
  have hint_t := hf_int.mono_set (uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le hT).symm ▸ ht))
  have hcoord := congrArg (coordCLM 1) (hx_int t ht)
  rw [map_add, ← (coordCLM 1).intervalIntegral_comp_comm hint_t] at hcoord
  simpa only [coordCLM_apply, doubleIntegratorField_one,
    intervalIntegral.integral_const_mul] using hcoord

/-- Along any Carathéodory admissible double-integrator trajectory on `[0, T]`, the position
coordinate satisfies `x t 0 = x 0 0 + ∫ s in 0..t, x s 1`. -/
theorem doubleIntegrator_fst_eq_add_integral {α T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    {u : ℝ → ℝ}
    (hadm : IsCaratheodoryAdmissibleOn (doubleIntegratorField α) (fun _ _ ↦ (1 : ℝ))
      (Icc (-1) 1) 0 T x u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t 0 = x 0 0 + ∫ s in (0 : ℝ)..t, x s 1 := by
  obtain ⟨hT, -, -, hf_int, -, hx_int⟩ := isCaratheodoryAdmissibleOn_iff.mp hadm
  have hint_t := hf_int.mono_set (uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le hT).symm ▸ ht))
  have hcoord := congrArg (coordCLM 0) (hx_int t ht)
  rw [map_add, ← (coordCLM 0).intervalIntegral_comp_comm hint_t] at hcoord
  simpa only [coordCLM_apply, doubleIntegratorField_zero] using hcoord

/-- General subinterval velocity-change bound `|x b 1 - x a 1| ≤ α * (b - a)` for
`0 ≤ a ≤ b ≤ T`. -/
theorem doubleIntegrator_abs_snd_sub_snd_le {α T : ℝ} (hα : 0 ≤ α)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → ℝ}
    (hadm : IsCaratheodoryAdmissibleOn (doubleIntegratorField α) (fun _ _ ↦ (1 : ℝ))
      (Icc (-1) 1) 0 T x u) {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) :
    |x b 1 - x a 1| ≤ α * (b - a) := by
  have hu_ae := (isCaratheodoryAdmissibleOn_iff.mp hadm).2.2.1
  have hT := (isCaratheodoryAdmissibleOn_iff.mp hadm).1
  have hvel_int := doubleIntegrator_intervalIntegrable_vel hadm
  have ha_eq := doubleIntegrator_snd_eq_add_integral hadm ha
  have hb_eq := doubleIntegrator_snd_eq_add_integral hadm hb
  have hsub_eq : x b 1 - x a 1 = ∫ s in a..b, α * u s := by
    rw [hb_eq, ha_eq, add_sub_add_left_eq_sub, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_interval_sub_left
      (hvel_int.mono_set (uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le hT).symm ▸ hb)))
      (hvel_int.mono_set (uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le hT).symm ▸ ha)))
  rw [hsub_eq]
  have hpt : ∀ᵐ s, s ∈ Ioc a b → ‖α * u s‖ ≤ α := by
    rw [← ae_restrict_iff' measurableSet_Ioc]
    have hsub_Icc : Ioc a b ⊆ Icc 0 T := fun s hs ↦ ⟨ha.1.trans hs.1.le, hs.2.trans hb.2⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Icc hu_ae] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hα]
    exact mul_le_of_le_one_right hα (abs_le.mpr hs)
  simpa only [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
    intervalIntegral.norm_integral_le_of_norm_le hab hpt intervalIntegrable_const

/-- Velocity Lipschitz bounds `|x t 1 - x 0 1| ≤ α * t` and `|x T 1 - x t 1| ≤ α * (T - t)` on
`[0, T]`. -/
theorem doubleIntegrator_abs_snd_sub_le {α T : ℝ} (hα : 0 ≤ α)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → ℝ}
    (hadm : IsCaratheodoryAdmissibleOn (doubleIntegratorField α) (fun _ _ ↦ (1 : ℝ))
      (Icc (-1) 1) 0 T x u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |x t 1 - x 0 1| ≤ α * t ∧ |x T 1 - x t 1| ≤ α * (T - t) := by
  have hT := (isCaratheodoryAdmissibleOn_iff.mp hadm).1
  refine ⟨?_, doubleIntegrator_abs_snd_sub_snd_le hα hadm ht (right_mem_Icc.mpr hT) ht.2⟩
  simpa only [sub_zero] using doubleIntegrator_abs_snd_sub_snd_le hα hadm
    (left_mem_Icc.mpr hT) ht ht.1

/-- Quadratic position envelope bounds
`x 0 0 + x 0 1 * t - (α / 2) * t ^ 2 ≤ x t 0 ≤ x 0 0 + x 0 1 * t + (α / 2) * t ^ 2`
for all `t ∈ [0, T]`. -/
theorem doubleIntegrator_fst_bounds {α T : ℝ} (hα : 0 ≤ α)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → ℝ}
    (hadm : IsCaratheodoryAdmissibleOn (doubleIntegratorField α) (fun _ _ ↦ (1 : ℝ))
      (Icc (-1) 1) 0 T x u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    x 0 0 + x 0 1 * t - (α / 2) * t ^ 2 ≤ x t 0 ∧
      x t 0 ≤ x 0 0 + x 0 1 * t + (α / 2) * t ^ 2 := by
  have hx_cont := (isCaratheodoryAdmissibleOn_iff.mp hadm).2.1
  have hv_int : IntervalIntegrable (fun s ↦ x s 1) volume 0 t :=
    (uIcc_of_le ht.1 ▸ (((coordCLM 1).continuous.comp_continuousOn hx_cont).mono
      (Icc_subset_Icc_right ht.2))).intervalIntegrable
  have hlo_int : IntervalIntegrable (fun s ↦ x 0 1 - α * s) volume 0 t :=
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).intervalIntegrable
  have hhi_int : IntervalIntegrable (fun s ↦ x 0 1 + α * s) volume 0 t :=
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).intervalIntegrable
  have hmono_lo : (∫ s in (0 : ℝ)..t, (x 0 1 - α * s)) ≤ ∫ s in (0 : ℝ)..t, x s 1 :=
    intervalIntegral.integral_mono_on ht.1 hlo_int hv_int fun s hs ↦ by
      linarith [(abs_le.mp (doubleIntegrator_abs_snd_sub_le hα hadm
        ⟨hs.1, hs.2.trans ht.2⟩).1).1]
  have hmono_hi : (∫ s in (0 : ℝ)..t, x s 1) ≤ ∫ s in (0 : ℝ)..t, (x 0 1 + α * s) :=
    intervalIntegral.integral_mono_on ht.1 hv_int hhi_int fun s hs ↦ by
      linarith [(abs_le.mp (doubleIntegrator_abs_snd_sub_le hα hadm
        ⟨hs.1, hs.2.trans ht.2⟩).1).2]
  have hcalc_lo : (∫ s in (0 : ℝ)..t, (x 0 1 - α * s)) = x 0 1 * t - (α / 2) * t ^ 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (f := fun s ↦ x 0 1 * s - (α / 2) * s ^ 2) (fun s _ ↦
        (((hasDerivAt_id s).const_mul (x 0 1)).sub
          (((hasDerivAt_pow 2 s).const_mul (α / 2)))).congr_deriv (by ring)) hlo_int
    simpa [mul_zero] using h
  have hcalc_hi : (∫ s in (0 : ℝ)..t, (x 0 1 + α * s)) = x 0 1 * t + (α / 2) * t ^ 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (f := fun s ↦ x 0 1 * s + (α / 2) * s ^ 2) (fun s _ ↦
        (((hasDerivAt_id s).const_mul (x 0 1)).add
          (((hasDerivAt_pow 2 s).const_mul (α / 2)))).congr_deriv (by ring)) hhi_int
    simpa [mul_zero] using h
  rw [doubleIntegrator_fst_eq_add_integral hadm ht]
  exact ⟨by linarith, by linarith⟩

/-- Two-phase tent velocity upper envelope: when `x T 1 ≤ v_end`,
`x t 1 ≤ min (x 0 1 + α * t) (v_end + α * (T - t))` on `[0, T]`. -/
theorem doubleIntegrator_snd_le_tent {α T v_end : ℝ} (hα : 0 ≤ α)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → ℝ}
    (hadm : IsCaratheodoryAdmissibleOn (doubleIntegratorField α) (fun _ _ ↦ (1 : ℝ))
      (Icc (-1) 1) 0 T x u) (hend : x T 1 ≤ v_end) {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t 1 ≤ x 0 1 + α * t ∧ x t 1 ≤ v_end + α * (T - t) :=
  let hbd := doubleIntegrator_abs_snd_sub_le hα hadm ht
  ⟨by linarith [(abs_le.mp hbd.1).2], by linarith [(abs_le.mp hbd.2).1]⟩

/-- Two-phase tent velocity lower envelope: when `v_end ≤ x T 1`,
`max (x 0 1 - α * t) (v_end - α * (T - t)) ≤ x t 1` on `[0, T]`. -/
theorem doubleIntegrator_tent_le_snd {α T v_end : ℝ} (hα : 0 ≤ α)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → ℝ}
    (hadm : IsCaratheodoryAdmissibleOn (doubleIntegratorField α) (fun _ _ ↦ (1 : ℝ))
      (Icc (-1) 1) 0 T x u) (hend : v_end ≤ x T 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    x 0 1 - α * t ≤ x t 1 ∧ v_end - α * (T - t) ≤ x t 1 :=
  let hbd := doubleIntegrator_abs_snd_sub_le hα hadm ht
  ⟨by linarith [(abs_le.mp hbd.1).1], by linarith [(abs_le.mp hbd.2).2]⟩

/-- **Two-phase tent position upper bound.** If `0 < α`, `x T 1 ≤ v_end`, and the tent corner
`t_sw = (α * T + v_end - x 0 1) / (2 * α)` lies in `[0, T]`, then
`x T 0 ≤ x 0 0 + ((α * T + x 0 1 + v_end) ^ 2 / 4 - (x 0 1 ^ 2 + v_end ^ 2) / 2) / α`. -/
theorem doubleIntegrator_fst_le_twoPhase_tent {α T v_end : ℝ} (hα : 0 < α)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → ℝ}
    (hadm : IsCaratheodoryAdmissibleOn (doubleIntegratorField α) (fun _ _ ↦ (1 : ℝ))
      (Icc (-1) 1) 0 T x u) (hend : x T 1 ≤ v_end)
    (ht_sw : (α * T + v_end - x 0 1) / (2 * α) ∈ Icc 0 T) :
    x T 0 ≤ x 0 0 + ((α * T + x 0 1 + v_end) ^ 2 / 4 - (x 0 1 ^ 2 + v_end ^ 2) / 2) / α := by
  set t_sw : ℝ := (α * T + v_end - x 0 1) / (2 * α)
  have hT := (isCaratheodoryAdmissibleOn_iff.mp hadm).1
  have hv_cont : ContinuousOn (fun s ↦ x s 1) (Icc 0 T) :=
    (coordCLM 1).continuous.comp_continuousOn (isCaratheodoryAdmissibleOn_iff.mp hadm).2.1
  have hv_int1 : IntervalIntegrable (fun s ↦ x s 1) volume 0 t_sw :=
    (uIcc_of_le ht_sw.1 ▸ hv_cont.mono (Icc_subset_Icc_right ht_sw.2)).intervalIntegrable
  have hv_int2 : IntervalIntegrable (fun s ↦ x s 1) volume t_sw T :=
    (uIcc_of_le ht_sw.2 ▸ hv_cont.mono (Icc_subset_Icc_left ht_sw.1)).intervalIntegrable
  have henv1 : IntervalIntegrable (fun s ↦ x 0 1 + α * s) volume 0 t_sw :=
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).intervalIntegrable
  have henv2 : IntervalIntegrable (fun s ↦ v_end + α * (T - s)) volume t_sw T :=
    (continuousOn_const.add (continuousOn_const.mul
      (continuousOn_const.sub continuousOn_id))).intervalIntegrable
  have hmono1 : (∫ s in (0 : ℝ)..t_sw, x s 1) ≤ ∫ s in (0 : ℝ)..t_sw, (x 0 1 + α * s) :=
    intervalIntegral.integral_mono_on ht_sw.1 hv_int1 henv1 fun s hs ↦
      (doubleIntegrator_snd_le_tent hα.le hadm hend ⟨hs.1, hs.2.trans ht_sw.2⟩).1
  have hmono2 : (∫ s in t_sw..T, x s 1) ≤ ∫ s in t_sw..T, (v_end + α * (T - s)) :=
    intervalIntegral.integral_mono_on ht_sw.2 hv_int2 henv2 fun s hs ↦
      (doubleIntegrator_snd_le_tent hα.le hadm hend ⟨ht_sw.1.trans hs.1, hs.2⟩).2
  have hcalc1 : (∫ s in (0 : ℝ)..t_sw, (x 0 1 + α * s)) = x 0 1 * t_sw + (α / 2) * t_sw ^ 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t_sw)
      (f := fun s ↦ x 0 1 * s + (α / 2) * s ^ 2) (fun s _ ↦
        (((hasDerivAt_id s).const_mul (x 0 1)).add
          ((hasDerivAt_pow 2 s).const_mul (α / 2))).congr_deriv (by ring)) henv1
    simpa [mul_zero] using h
  have hcalc2 : (∫ s in t_sw..T, (v_end + α * (T - s))) =
      v_end * (T - t_sw) + (α / 2) * (T - t_sw) ^ 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t_sw) (b := T)
      (f := fun s ↦ v_end * s - (α / 2) * (T - s) ^ 2) (fun s _ ↦
        (((hasDerivAt_id' s).const_mul v_end).sub
          ((((hasDerivAt_id' s).const_sub T).pow 2).const_mul (α / 2))).congr_deriv
            (by ring)) henv2
    rw [h]; ring
  have halg : x 0 1 * t_sw + (α / 2) * t_sw ^ 2 +
      (v_end * (T - t_sw) + (α / 2) * (T - t_sw) ^ 2) =
      ((α * T + x 0 1 + v_end) ^ 2 / 4 - (x 0 1 ^ 2 + v_end ^ 2) / 2) / α := by
    dsimp only [t_sw]; field_simp [hα.ne']; ring
  rw [doubleIntegrator_fst_eq_add_integral hadm (right_mem_Icc.mpr hT),
    ← intervalIntegral.integral_add_adjacent_intervals hv_int1 hv_int2]
  linarith

/-- **Two-phase tent position lower bound.** If `0 < α`, `v_end ≤ x T 1`, and the tent corner
`t_sw = (α * T + x 0 1 - v_end) / (2 * α)` lies in `[0, T]`, then
`x 0 0 - ((α * T - x 0 1 - v_end) ^ 2 / 4 - (x 0 1 ^ 2 + v_end ^ 2) / 2) / α ≤ x T 0`. -/
theorem doubleIntegrator_twoPhase_tent_le_fst {α T v_end : ℝ} (hα : 0 < α)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → ℝ}
    (hadm : IsCaratheodoryAdmissibleOn (doubleIntegratorField α) (fun _ _ ↦ (1 : ℝ))
      (Icc (-1) 1) 0 T x u) (hend : v_end ≤ x T 1)
    (ht_sw : (α * T + x 0 1 - v_end) / (2 * α) ∈ Icc 0 T) :
    x 0 0 - ((α * T - x 0 1 - v_end) ^ 2 / 4 - (x 0 1 ^ 2 + v_end ^ 2) / 2) / α ≤ x T 0 := by
  obtain ⟨hT, hx_cont, hu_ae, hf_int, hφ_int, hx_int⟩ := isCaratheodoryAdmissibleOn_iff.mp hadm
  have hneg_adm : IsCaratheodoryAdmissibleOn (doubleIntegratorField α) (fun _ _ ↦ (1 : ℝ))
      (Icc (-1) 1) 0 T (fun t ↦ -x t) (fun t ↦ -u t) := by
    refine isCaratheodoryAdmissibleOn_iff.mpr ⟨hT, hx_cont.neg, ?_, ?_, hφ_int, ?_⟩
    · filter_upwards [hu_ae] with t ht; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · refine hf_int.neg.congr fun t _ ↦ ?_
      ext i; fin_cases i <;> simp [doubleIntegratorField]
    · intro t ht
      have hneg_eq : -x t = -x 0 + ∫ s in (0 : ℝ)..t, -doubleIntegratorField α (x s) (u s) := by
        rw [intervalIntegral.integral_neg, hx_int t ht, neg_add]
      rw [hneg_eq]; congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ext i; fin_cases i <;> simp [doubleIntegratorField]
  have hneg_tsw : (α * T + (-v_end) - (-x 0) 1) / (2 * α) ∈ Icc 0 T := by
    simpa only [PiLp.neg_apply, show α * T + -v_end - -(x 0 1) = α * T + x 0 1 - v_end by ring]
      using ht_sw
  have hup := doubleIntegrator_fst_le_twoPhase_tent hα hneg_adm (by simp [hend]) hneg_tsw
  simp only [PiLp.neg_apply, neg_sq] at hup
  rw [show α * T + -(x 0 1) + -v_end = α * T - x 0 1 - v_end by ring] at hup
  linarith

/-- Specialization of `doubleIntegrator_fst_le_twoPhase_tent` when `x T 1 = v_end`. -/
theorem doubleIntegrator_fst_le_twoPhase_tent_of_eq {α T v_end : ℝ} (hα : 0 < α)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → ℝ}
    (hadm : IsCaratheodoryAdmissibleOn (doubleIntegratorField α) (fun _ _ ↦ (1 : ℝ))
      (Icc (-1) 1) 0 T x u) (hend : x T 1 = v_end) :
    x T 0 ≤ x 0 0 + ((α * T + x 0 1 + v_end) ^ 2 / 4 - (x 0 1 ^ 2 + v_end ^ 2) / 2) / α := by
  have hT := (isCaratheodoryAdmissibleOn_iff.mp hadm).1
  have hbd := (doubleIntegrator_abs_snd_sub_le hα.le hadm (right_mem_Icc.mpr hT)).1
  rw [hend] at hbd; obtain ⟨hlo, hhi⟩ := abs_le.mp hbd
  exact doubleIntegrator_fst_le_twoPhase_tent hα hadm hend.le
    ⟨div_nonneg (by linarith) (by positivity), (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

/-- Specialization of `doubleIntegrator_twoPhase_tent_le_fst` when `x T 1 = v_end`. -/
theorem doubleIntegrator_twoPhase_tent_le_fst_of_eq {α T v_end : ℝ} (hα : 0 < α)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → ℝ}
    (hadm : IsCaratheodoryAdmissibleOn (doubleIntegratorField α) (fun _ _ ↦ (1 : ℝ))
      (Icc (-1) 1) 0 T x u) (hend : x T 1 = v_end) :
    x 0 0 - ((α * T - x 0 1 - v_end) ^ 2 / 4 - (x 0 1 ^ 2 + v_end ^ 2) / 2) / α ≤ x T 0 := by
  have hT := (isCaratheodoryAdmissibleOn_iff.mp hadm).1
  have hbd := (doubleIntegrator_abs_snd_sub_le hα.le hadm (right_mem_Icc.mpr hT)).1
  rw [hend] at hbd; obtain ⟨hlo, hhi⟩ := abs_le.mp hbd
  exact doubleIntegrator_twoPhase_tent_le_fst hα hadm hend.ge
    ⟨div_nonneg (by linarith) (by positivity), (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

/-- **Adjoint pairing identity** along any Carathéodory admissible double-integrator trajectory
with linear costate `lam₂(t) = lam₂₀ - lam₁ * t`. -/
theorem doubleIntegrator_adjoint_pairing_eq {α T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → ℝ}
    (hadm : IsCaratheodoryAdmissibleOn (doubleIntegratorField α) (fun _ _ ↦ (1 : ℝ))
      (Icc (-1) 1) 0 T x u) (lam₁ lam₂₀ : ℝ) :
    let lam₂ : ℝ → ℝ := fun t ↦ lam₂₀ - lam₁ * t
    lam₁ * (x T 0 - x 0 0) + (lam₂ T * x T 1 - lam₂ 0 * x 0 1) =
      α * ∫ t in (0 : ℝ)..T, lam₂ t * u t := by
  intro lam₂
  obtain ⟨hx_ac, hx_ae⟩ := hadm.absolutelyContinuousOnInterval_and_ae_hasDerivAt
  have hx0_ac := (coordCLM 0).lipschitzWith.comp_absolutelyContinuousOnInterval hx_ac
  have hx1_ac := (coordCLM 1).lipschitzWith.comp_absolutelyContinuousOnInterval hx_ac
  have hlam₂_lip : LipschitzWith ‖lam₁‖₊ lam₂ := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [Real.dist_eq, Real.dist_eq, show lam₂ a - lam₂ b = -lam₁ * (a - b) by ring, abs_mul,
      abs_neg, coe_nnNorm, Real.norm_eq_abs]
  have hlam₂_ac : AbsolutelyContinuousOnInterval lam₂ 0 T :=
    hlam₂_lip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hF_ac : AbsolutelyContinuousOnInterval (fun t ↦ lam₁ * x t 0 + lam₂ t * x t 1) 0 T :=
    (hx0_ac.const_smul lam₁).add (hlam₂_ac.mul hx1_ac)
  have hderiv_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      deriv (fun s ↦ lam₁ * x s 0 + lam₂ s * x s 1) t = α * (lam₂ t * u t) := by
    filter_upwards [hx_ae] with t ht
    have hd0 : HasDerivAt (fun s ↦ x s 0) (x t 1) t :=
      ((coordCLM 0).hasFDerivAt.comp_hasDerivAt t ht).congr_deriv (by simp)
    have hd1 : HasDerivAt (fun s ↦ x s 1) (α * u t) t :=
      ((coordCLM 1).hasFDerivAt.comp_hasDerivAt t ht).congr_deriv (by simp)
    have hdlam : HasDerivAt lam₂ (-lam₁) t := by
      simpa only [zero_sub, mul_one] using
        ((hasDerivAt_id' t).const_mul lam₁).const_sub lam₂₀
    exact (((hd0.const_mul lam₁).add (hdlam.mul hd1)).congr_deriv (by ring)).deriv
  have hftc := hF_ac.integral_deriv_eq_sub
  rw [show (lam₁ * x T 0 + lam₂ T * x T 1) - (lam₁ * x 0 0 + lam₂ 0 * x 0 1) =
      lam₁ * (x T 0 - x 0 0) + (lam₂ T * x T 1 - lam₂ 0 * x 0 1) by ring] at hftc
  rw [← hftc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  rw [ae_restrict_iff' measurableSet_Icc] at hderiv_ae
  filter_upwards [hderiv_ae] with t ht ht_uIoc
  exact ht (uIcc_of_le (isCaratheodoryAdmissibleOn_iff.mp hadm).1 ▸ uIoc_subset_uIcc ht_uIoc)

/-- **Adjoint pairing inequality** along any Carathéodory admissible double-integrator trajectory
with `0 ≤ α` and linear costate `lam₂(t) = lam₂₀ - lam₁ * t`. -/
theorem doubleIntegrator_adjoint_pairing_ge {α T : ℝ} (hα : 0 ≤ α)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → ℝ}
    (hadm : IsCaratheodoryAdmissibleOn (doubleIntegratorField α) (fun _ _ ↦ (1 : ℝ))
      (Icc (-1) 1) 0 T x u) (lam₁ lam₂₀ : ℝ) :
    let lam₂ : ℝ → ℝ := fun t ↦ lam₂₀ - lam₁ * t
    lam₁ * (x T 0 - x 0 0) + (lam₂ T * x T 1 - lam₂ 0 * x 0 1) =
        α * ∫ t in (0 : ℝ)..T, lam₂ t * u t ∧
      -α * ∫ t in (0 : ℝ)..T, |lam₂ t| ≤
        lam₁ * (x T 0 - x 0 0) + (lam₂ T * x T 1 - lam₂ 0 * x 0 1) := by
  intro lam₂
  have heq := doubleIntegrator_adjoint_pairing_eq hadm lam₁ lam₂₀
  refine ⟨heq, ?_⟩; rw [heq]
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp
  · have hT := (isCaratheodoryAdmissibleOn_iff.mp hadm).1
    have hu_ae := (isCaratheodoryAdmissibleOn_iff.mp hadm).2.2.1
    have hvel_int := doubleIntegrator_intervalIntegrable_vel hadm
    have hlam₂_cont : Continuous lam₂ := continuous_const.sub (continuous_const.mul continuous_id)
    have hint_prod : IntervalIntegrable (fun t ↦ lam₂ t * u t) volume 0 T := by
      have hc : ContinuousOn lam₂ (uIcc 0 T) := hlam₂_cont.continuousOn
      refine ((hvel_int.continuousOn_mul hc).smul α⁻¹).congr fun t _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hα_pos.ne']
    have hint_abs : IntervalIntegrable (fun t ↦ -|lam₂ t|) volume 0 T :=
      hlam₂_cont.abs.neg.intervalIntegrable 0 T
    have hpt : ∀ᵐ t ∂volume.restrict (Icc 0 T), -|lam₂ t| ≤ lam₂ t * u t := by
      filter_upwards [hu_ae] with t ht
      have h_abs : |lam₂ t * u t| ≤ |lam₂ t| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ht)
      linarith [(abs_le.mp h_abs).1]
    have hmono := intervalIntegral.integral_mono_ae_restrict hT hint_abs hint_prod hpt
    rw [intervalIntegral.integral_neg] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono hα_pos.le
    change -α * ∫ t in (0 : ℝ)..T, |lam₂ t| ≤ α * ∫ t in (0 : ℝ)..T, lam₂ t * u t
    linarith

/-! ### Domain-Authentic Witnesses -/

section Witnesses

private lemma continuous_toLp2 {g₁ g₂ : ℝ → ℝ} (h₁ : Continuous g₁) (h₂ : Continuous g₂) :
    Continuous (fun t ↦ (WithLp.toLp 2 ![g₁ t, g₂ t] : EuclideanSpace ℝ (Fin 2))) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> simpa using ‹_›)

private lemma hasDerivAt_toLp2 {g₁ g₂ : ℝ → ℝ} {d₁ d₂ t : ℝ}
    (h₁ : HasDerivAt g₁ d₁ t) (h₂ : HasDerivAt g₂ d₂ t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![g₁ s, g₂ s] : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![d₁, d₂]) t := by
  let e : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap
  have hd_pi : HasDerivAt (fun s : ℝ ↦ ![g₁ s, g₂ s]) ![d₁, d₂] t :=
    hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> simpa using ‹_›
  exact e.hasFDerivAt.comp_hasDerivAt t hd_pi

private lemma continuousOn_doubleIntegrator_x {α : ℝ} (x : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (doubleIntegratorField α x) (Icc (-1) 1) := by
  have hfun : doubleIntegratorField α x = fun u ↦ WithLp.toLp 2 ![x 1, α * u] := by
    ext u i; fin_cases i <;> simp [doubleIntegratorField]
  rw [hfun]
  exact (continuous_toLp2 continuous_const (continuous_const.mul continuous_id)).continuousOn

/-- Positive `UP` witness on the unit disk (`x = !₂[0, 1]`, `n = x`, `α = 1/2`):
`x` lies on the unit circle and in `IsInUsablePart`, has normal drift `-1/2`, excludes `BUP` and
`NUP`, and admits the unique positive Isaacs terminal costate multiplier `a = 2`. -/
theorem doubleIntegrator_unitDisk_usablePart_witness :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      IsInUsablePart (doubleIntegratorField (1 / 2)) (Icc (-1) 1) x x ∧
      ¬ IsInBoundaryUsablePart (doubleIntegratorField (1 / 2)) (Icc (-1) 1) x x ∧
      ¬ IsInNonUsablePart (doubleIntegratorField (1 / 2)) (Icc (-1) 1) x x ∧
      isaacsNormalDrift (doubleIntegratorField (1 / 2)) (Icc (-1) 1) x x = -(1 / 2) ∧
      ∃! a : ℝ, 0 < a ∧
        (∀ u ∈ Icc (-1 : ℝ) 1,
          0 ≤ isaacsTimeHamiltonian (doubleIntegratorField (1 / 2)) x (a • x) u) ∧
        ∃ u ∈ Icc (-1 : ℝ) 1,
          isaacsTimeHamiltonian (doubleIntegratorField (1 / 2)) x (a • x) u = 0 := by
  intro x
  have hx_sph : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp [x, Fin.sum_univ_two]
  have hup : IsInUsablePart (doubleIntegratorField (1 / 2)) (Icc (-1) 1) x x :=
    ⟨-1, ⟨le_rfl, by norm_num⟩, by
      simp [x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]⟩
  have htri := isaacs_usablePart_trichotomy (doubleIntegratorField (1 / 2)) (Icc (-1) 1) x x
  have hcont := continuousOn_doubleIntegrator_x (α := 1 / 2) x
  have hdrift : isaacsNormalDrift (doubleIntegratorField (1 / 2)) (Icc (-1) 1) x x = -(1 / 2) := by
    obtain ⟨u₀, hu₀, hu₀_eq, hmin⟩ := exists_isMinOn_isaacsNormalDrift (n := x) isCompact_Icc
      (nonempty_Icc.mpr (by norm_num)) hcont
    have h1 : inner ℝ x (doubleIntegratorField (1 / 2) x (-1)) = -(1 / 2) := by
      simp [x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have h2 : -(1 / 2) ≤ inner ℝ x (doubleIntegratorField (1 / 2) x u₀) := by
      have := hu₀.1
      simp only [x, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, doubleIntegratorField_zero, doubleIntegratorField_one]
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    linarith [hmin (-1) ⟨le_rfl, by norm_num⟩]
  exact ⟨hx_sph, hup, fun hb ↦ htri.2.1 ⟨hup, hb⟩, fun hn ↦ htri.2.2.1 ⟨hup, hn⟩, hdrift,
    isaacs_terminal_costate_existsUnique isCompact_Icc (nonempty_Icc.mpr (by norm_num)) hcont hup⟩

/-- `BUP` witness on the unit disk (`x = !₂[1, 0]`, `n = x`, `α = 1/2`):
`x` lies on the unit circle and in `IsInBoundaryUsablePart`, has zero normal drift, excludes `UP`
and `NUP`, and admits no Isaacs terminal costate multiplier `a : ℝ` of either sign. -/
theorem doubleIntegrator_unitDisk_boundaryUsablePart_witness :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      IsInBoundaryUsablePart (doubleIntegratorField (1 / 2)) (Icc (-1) 1) x x ∧
      ¬ IsInUsablePart (doubleIntegratorField (1 / 2)) (Icc (-1) 1) x x ∧
      ¬ IsInNonUsablePart (doubleIntegratorField (1 / 2)) (Icc (-1) 1) x x ∧
      isaacsNormalDrift (doubleIntegratorField (1 / 2)) (Icc (-1) 1) x x = 0 ∧
      ∀ a : ℝ, ¬ ((∀ u ∈ Icc (-1 : ℝ) 1,
          0 ≤ isaacsTimeHamiltonian (doubleIntegratorField (1 / 2)) x (a • x) u) ∧
        ∃ u ∈ Icc (-1 : ℝ) 1,
          isaacsTimeHamiltonian (doubleIntegratorField (1 / 2)) x (a • x) u = 0) := by
  intro x
  have hx_sph : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp [x, Fin.sum_univ_two]
  have hzero : ∀ u : ℝ, inner ℝ x (doubleIntegratorField (1 / 2) x u) = 0 := fun u ↦ by
    simp [x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hbup : IsInBoundaryUsablePart (doubleIntegratorField (1 / 2)) (Icc (-1) 1) x x :=
    ⟨fun u _ ↦ (hzero u).ge, fun ⟨c, hc, hle⟩ ↦ by
      linarith [hle 0 ⟨by norm_num, by norm_num⟩, hzero 0]⟩
  have htri := isaacs_usablePart_trichotomy (doubleIntegratorField (1 / 2)) (Icc (-1) 1) x x
  have hdrift : isaacsNormalDrift (doubleIntegratorField (1 / 2)) (Icc (-1) 1) x x = 0 := by
    rw [isaacsNormalDrift_apply]; simp_rw [hzero]
    rw [Set.Nonempty.image_const (nonempty_Icc.mpr (by norm_num))]
    exact csInf_singleton 0
  exact ⟨hx_sph, hbup, fun hup ↦ htri.2.1 ⟨hup, hbup⟩, fun hnup ↦ htri.2.2.2 ⟨hbup, hnup⟩,
    hdrift, fun a ↦ not_isaacs_terminal_costate_of_inner_eq_zero (fun u _ ↦ hzero u) a⟩

/-- Sharpness witness for `0 ≤ a` in `not_isaacs_terminal_costate_of_boundaryUsablePart`:
on `Ω = [0, 1]` with `f _ u = u`, `x = 0` lies in `BUP` for `n = 1`, yet `a = -1 < 0` satisfies
both Hamiltonian conditions. -/
theorem exists_neg_terminal_costate_of_isInBoundaryUsablePart :
    IsInBoundaryUsablePart (fun (_ u : ℝ) ↦ u) (Icc 0 1) 0 1 ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        0 ≤ isaacsTimeHamiltonian (fun (_ u : ℝ) ↦ u) 0 ((-1 : ℝ) • (1 : ℝ)) u) ∧
      ∃ u ∈ Icc (0 : ℝ) 1,
        isaacsTimeHamiltonian (fun (_ u : ℝ) ↦ u) 0 ((-1 : ℝ) • (1 : ℝ)) u = 0 := by
  refine ⟨⟨fun u hu ↦ by simpa using hu.1, fun ⟨c, hc, hle⟩ ↦ ?_⟩,
    fun u hu ↦ by simp only [isaacsTimeHamiltonian_apply, smul_eq_mul, mul_one,
      RCLike.inner_apply, conj_trivial]; linarith [hu.2],
    1, ⟨by norm_num, le_rfl⟩, by simp [isaacsTimeHamiltonian_apply]⟩
  have h0 := hle 0 ⟨le_rfl, zero_le_one⟩
  simp only [RCLike.inner_apply, conj_trivial] at h0; linarith

/-- Positive `NUP` and unit-disk non-penetration witness at `x = !₂[cos(π/6), sin(π/6)]` with
`n = x` and `α = 1/2`: `x` lies in `IsInNonUsablePart`, has infimal normal drift `(√3 - 1)/4 > 0`,
and no Carathéodory trajectory can enter `x` from outside `Metric.closedBall 0 1`. -/
theorem doubleIntegrator_unitDisk_nonUsablePart_witness :
    let x : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![Real.cos (Real.pi / 6), Real.sin (Real.pi / 6)]
    x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      IsInNonUsablePart (doubleIntegratorField (1 / 2)) (Icc (-1) 1) x x ∧
      ¬ IsInUsablePart (doubleIntegratorField (1 / 2)) (Icc (-1) 1) x x ∧
      ¬ IsInBoundaryUsablePart (doubleIntegratorField (1 / 2)) (Icc (-1) 1) x x ∧
      isaacsNormalDrift (doubleIntegratorField (1 / 2)) (Icc (-1) 1) x x =
        (Real.sqrt 3 - 1) / 4 ∧
      ∀ {a t_f : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → ℝ},
        a < t_f →
        IsCaratheodoryAdmissibleOn (doubleIntegratorField (1 / 2)) (fun _ _ ↦ (1 : ℝ))
          (Icc (-1) 1) a t_f γ u →
        γ t_f = x →
        ∃ t₀ ∈ Ioo a t_f, ∀ t ∈ Ico t₀ t_f, γ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  intro x
  have hx_sph : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [x, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.cos_pi_div_six, Real.sin_pi_div_six]
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hinner_val : ∀ u : ℝ,
      inner ℝ x (doubleIntegratorField (1 / 2) x u) = (Real.sqrt 3 + u) / 4 := fun u ↦ by
    simp only [x, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, doubleIntegratorField_zero, doubleIntegratorField_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
  have hsqrt3_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hnup : IsInNonUsablePart (doubleIntegratorField (1 / 2)) (Icc (-1) 1) x x :=
    ⟨(Real.sqrt 3 - 1) / 4, by linarith, fun u hu ↦ by rw [hinner_val]; linarith [hu.1]⟩
  have htri := isaacs_usablePart_trichotomy (doubleIntegratorField (1 / 2)) (Icc (-1) 1) x x
  have hcont := continuousOn_doubleIntegrator_x (α := 1 / 2) x
  have hdrift : isaacsNormalDrift (doubleIntegratorField (1 / 2)) (Icc (-1) 1) x x =
      (Real.sqrt 3 - 1) / 4 := by
    obtain ⟨u₀, hu₀, hu₀_eq, hmin⟩ := exists_isMinOn_isaacsNormalDrift (n := x) isCompact_Icc
      (nonempty_Icc.mpr (by norm_num)) hcont
    have h1 : inner ℝ x (doubleIntegratorField (1 / 2) x (-1)) = (Real.sqrt 3 - 1) / 4 := by
      rw [hinner_val]; ring
    have h2 : (Real.sqrt 3 - 1) / 4 ≤ inner ℝ x (doubleIntegratorField (1 / 2) x u₀) := by
      rw [hinner_val]; linarith [hu₀.1]
    linarith [hmin (-1) ⟨le_rfl, by norm_num⟩]
  refine ⟨hx_sph, hnup, fun hup ↦ htri.2.2.1 ⟨hup, hnup⟩,
    fun hbup ↦ htri.2.2.2 ⟨hbup, hnup⟩, hdrift, fun {a t_f γ u} hat hadm hγ_end ↦ ?_⟩
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2 : ℝ) * (‖y‖ ^ 2 - 1)
  have hg_deriv : HasFDerivAt g (innerSL ℝ x) x := by
    have hsq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = fun y ↦ inner ℝ y y := by
      ext y; exact (real_inner_self_eq_norm_sq y).symm
    have hd_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ x) x := by
      rw [hsq]
      refine (HasFDerivAt.inner ℝ (hasFDerivAt_id x) (hasFDerivAt_id x)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [real_inner_comm, two_mul]
    refine ((hd_sq.sub_const 1).const_mul (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_smul]
  have hgx : g x = 0 := by
    have hnorm : ‖x‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx_sph
    simp [g, hnorm]
  have hf_cont : ContinuousOn (Function.uncurry (doubleIntegratorField (1 / 2)))
      (Set.univ ×ˢ Icc (-1) 1) := by
    have hfun : Function.uncurry (doubleIntegratorField (1 / 2)) =
        fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ WithLp.toLp 2 ![q.1 1, (1 / 2) * q.2] := by
      ext ⟨y, v⟩ i; fin_cases i <;> simp [doubleIntegratorField]
    rw [hfun]
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact (coordCLM 1).continuous.comp continuous_fst
      · exact continuous_const.mul continuous_snd)).continuousOn
  obtain ⟨t₀, ht₀, hneg⟩ := not_approach_caratheodory_of_isInNonUsablePart isOpen_univ trivial
    isCompact_Icc hf_cont hg_deriv hgx hnup hat hadm hγ_end
  refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  have hsq_lt : ‖γ t‖ ^ 2 < 1 := by have := hneg t ht; dsimp only [g] at this; linarith
  rw [Metric.mem_ball, dist_zero_right]
  nlinarith [norm_nonneg (γ t)]

/-- Time-optimal rest-to-rest bang-bang trajectory steering `!₂[-1, 0]` to `0` on `[0, 2]`. -/
noncomputable def bangBangTraj (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![if t ≤ 1 then -1 + t ^ 2 / 2 else -(2 - t) ^ 2 / 2,
    if t ≤ 1 then t else 2 - t]

lemma bangBangTraj_def (t : ℝ) : bangBangTraj t =
    WithLp.toLp 2 ![if t ≤ 1 then -1 + t ^ 2 / 2 else -(2 - t) ^ 2 / 2,
      if t ≤ 1 then t else 2 - t] := by rfl

@[simp, grind =] lemma bangBangTraj_zero (t : ℝ) :
    bangBangTraj t 0 = if t ≤ 1 then -1 + t ^ 2 / 2 else -(2 - t) ^ 2 / 2 := by rfl

@[simp, grind =] lemma bangBangTraj_one (t : ℝ) :
    bangBangTraj t 1 = if t ≤ 1 then t else 2 - t := by rfl

/-- Time-optimal bang-bang control (`+1` on `[0, 1]`, `-1` on `(1, 2]`) for `bangBangTraj`. -/
noncomputable def bangBangCtrl (t : ℝ) : ℝ :=
  if t ≤ 1 then 1 else -1

lemma bangBangCtrl_def (t : ℝ) : bangBangCtrl t = if t ≤ 1 then 1 else -1 := by rfl

@[simp, grind =] lemma bangBangCtrl_of_le {t : ℝ} (ht : t ≤ 1) : bangBangCtrl t = 1 := by
  simp [bangBangCtrl, ht]

@[simp, grind =] lemma bangBangCtrl_of_gt {t : ℝ} (ht : 1 < t) : bangBangCtrl t = -1 := by
  simp [bangBangCtrl, not_le.mpr ht]

/-- **Concrete rest-to-rest bang-bang minimum-time optimality witness** from `!₂[-1, 0]` to `{0}`
under `doubleIntegratorField 1` and `u ∈ [-1, 1]`, attaining `t_f = 2`. -/
theorem isTimeOptimalToTarget_doubleIntegrator_bangBang :
    IsTimeOptimalToTarget (doubleIntegratorField 1) (Icc (-1) 1) (WithLp.toLp 2 ![-1, 0])
      {(0 : EuclideanSpace ℝ (Fin 2))} 2 bangBangTraj bangBangCtrl := by
  have hadm : IsMinTimeAdmissibleToTarget (doubleIntegratorField 1) (Icc (-1) 1)
      (WithLp.toLp 2 ![-1, 0]) {(0 : EuclideanSpace ℝ (Fin 2))} 2 bangBangTraj bangBangCtrl := by
    have hcont1 : Continuous (fun t : ℝ ↦ if t ≤ 1 then -1 + t ^ 2 / 2 else -(2 - t) ^ 2 / 2) :=
      Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht ↦ by
        rw [ht]; norm_num
    have hcont2 : Continuous (fun t : ℝ ↦ if t ≤ 1 then t else 2 - t) :=
      Continuous.if_le continuous_id (by fun_prop) continuous_id continuous_const fun t ht ↦ by
        rw [ht]; norm_num
    have hL_f : IntervalIntegrable
        (fun t ↦ doubleIntegratorField 1 (bangBangTraj t) (bangBangCtrl t)) volume 0 1 := by
      have hc : Continuous (fun t : ℝ ↦
          (WithLp.toLp 2 ![t, (1 : ℝ)] : EuclideanSpace ℝ (Fin 2))) :=
        continuous_toLp2 continuous_id continuous_const
      refine (hc.intervalIntegrable 0 1).congr_ae ?_
      rw [uIoc_of_le zero_le_one]
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦ ?_)
      ext i; fin_cases i <;> simp [bangBangTraj, bangBangCtrl, ht.2]
    have hR_f : IntervalIntegrable
        (fun t ↦ doubleIntegratorField 1 (bangBangTraj t) (bangBangCtrl t)) volume 1 2 := by
      have hc : Continuous (fun t : ℝ ↦
          (WithLp.toLp 2 ![2 - t, (-1 : ℝ)] : EuclideanSpace ℝ (Fin 2))) :=
        continuous_toLp2 (continuous_const.sub continuous_id) continuous_const
      refine (hc.intervalIntegrable 1 2).congr_ae ?_
      rw [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦ ?_)
      have hnot : ¬ t ≤ 1 := not_le.mpr ht.1
      ext i; fin_cases i <;> simp [bangBangTraj, bangBangCtrl, hnot]
    have hproc : IsPiecewiseAdmissibleProcess (fun _ ↦ doubleIntegratorField 1)
        (fun _ _ _ ↦ 0) (Icc (-1) 1) 0 2 (WithLp.toLp 2 ![-1, 0]) bangBangTraj bangBangCtrl := by
      refine isPiecewiseAdmissibleProcess_iff.mpr
        ⟨by ext i; fin_cases i <;> norm_num [bangBangTraj],
        (continuous_toLp2 hcont1 hcont2).continuousOn,
        fun t _ ↦ by by_cases ht1 : t ≤ 1 <;> simp [bangBangCtrl, ht1],
        hL_f.trans hR_f, intervalIntegrable_const, {1}, fun t ht ↦ ?_⟩
      have hne1 : t ≠ 1 := fun h ↦ ht.2 (by simp [h])
      rcases lt_or_gt_of_ne hne1 with ht1 | ht1
      · have hev : bangBangTraj =ᶠ[𝓝 t]
            fun s ↦ (WithLp.toLp 2 ![-1 + s ^ 2 / 2, s] : EuclideanSpace ℝ (Fin 2)) := by
          filter_upwards [Iio_mem_nhds ht1] with s hs
          ext i; fin_cases i <;> simp [bangBangTraj, hs.le]
        have hd := hasDerivAt_toLp2
          ((((hasDerivAt_pow 2 t).div_const 2).const_add (-1)).congr_deriv (by ring))
          (hasDerivAt_id' t)
        refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
        ext i; fin_cases i <;> simp [bangBangTraj, bangBangCtrl, ht1.le]
      · have hnot : ¬ t ≤ 1 := not_le.mpr ht1
        have hev : bangBangTraj =ᶠ[𝓝 t]
            fun s ↦ (WithLp.toLp 2 ![-(2 - s) ^ 2 / 2, 2 - s] : EuclideanSpace ℝ (Fin 2)) := by
          filter_upwards [Ioi_mem_nhds ht1] with s hs
          ext i; fin_cases i <;> simp [bangBangTraj, not_le.mpr hs]
        have hd := hasDerivAt_toLp2
          (((((hasDerivAt_id' t).const_sub 2).pow 2).neg).div_const 2)
          ((hasDerivAt_id' t).const_sub 2)
        refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
        ext i; fin_cases i <;> simp [bangBangTraj, bangBangCtrl, hnot]
    exact IsMinTimeAdmissibleToTarget.of_isPiecewiseAdmissibleProcess (by norm_num) hproc
      (mem_singleton_iff.mpr (by ext i; fin_cases i <;> norm_num [bangBangTraj]))
  refine ⟨hadm, fun t' x' u' hadm' ↦ ?_⟩
  obtain ⟨ht'_nn, hadm'_c, hx'0, hx't'⟩ := isMinTimeAdmissibleToTarget_iff.mp hadm'
  have hx't'_0 : x' t' = 0 := mem_singleton_iff.mp hx't'
  have hbd := doubleIntegrator_fst_le_twoPhase_tent_of_eq (α := 1) (T := t') (v_end := 0)
    one_pos hadm'_c (by simp [hx't'_0])
  rw [hx'0, hx't'_0] at hbd
  simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, add_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_one] at hbd
  nlinarith

/-- **Negative minimum-time admissibility witness:** no Carathéodory admissible trajectory steers
`!₂[-1, 0]` to `{0}` under `doubleIntegratorField 1` and `u ∈ [-1, 1]` in time `t' < 2`. -/
theorem not_isMinTimeAdmissibleToTarget_doubleIntegrator_lt_two {t' : ℝ} (ht' : t' < 2)
    (x' : ℝ → EuclideanSpace ℝ (Fin 2)) (u' : ℝ → ℝ) :
    ¬ IsMinTimeAdmissibleToTarget (doubleIntegratorField 1) (Icc (-1) 1)
      (WithLp.toLp 2 ![-1, 0]) {(0 : EuclideanSpace ℝ (Fin 2))} t' x' u' := fun h ↦ by
  linarith [(isTimeOptimalToTarget_iff.mp isTimeOptimalToTarget_doubleIntegrator_bangBang).2
    t' x' u' h]

/-- **Half-space minimum-time optimality witness** using `doubleIntegrator_fst_bounds`: starting
from `0` under `doubleIntegratorField 1`, reaching `{y | 1 ≤ y 0}` requires `√2 ≤ t'`, attained
at `t_f = √2` by `u ≡ 1`. -/
theorem isTimeOptimalToTarget_doubleIntegrator_halfSpace :
    IsTimeOptimalToTarget (doubleIntegratorField 1) (Icc (-1) 1) 0
      {y : EuclideanSpace ℝ (Fin 2) | 1 ≤ y 0} (Real.sqrt 2)
      (fun t ↦ WithLp.toLp 2 ![t ^ 2 / 2, t]) (fun _ ↦ 1) := by
  have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hadm : IsMinTimeAdmissibleToTarget (doubleIntegratorField 1) (Icc (-1) 1) 0
      {y : EuclideanSpace ℝ (Fin 2) | 1 ≤ y 0} (Real.sqrt 2)
      (fun t ↦ WithLp.toLp 2 ![t ^ 2 / 2, t]) (fun _ ↦ 1) := by
    have hproc : IsPiecewiseAdmissibleProcess (fun _ ↦ doubleIntegratorField 1)
        (fun _ _ _ ↦ 0) (Icc (-1) 1) 0 (Real.sqrt 2) 0
        (fun t ↦ WithLp.toLp 2 ![t ^ 2 / 2, t]) (fun _ ↦ 1) := by
      refine isPiecewiseAdmissibleProcess_iff.mpr ⟨by ext i; fin_cases i <;> simp,
        (continuous_toLp2 (by fun_prop) continuous_id).continuousOn,
        fun _ _ ↦ ⟨by norm_num, le_rfl⟩, ?_, intervalIntegrable_const, ∅, fun t _ ↦ ?_⟩
      · have hfun : (fun t : ℝ ↦ doubleIntegratorField 1 (WithLp.toLp 2 ![t ^ 2 / 2, t]) 1) =
            fun t ↦ WithLp.toLp 2 ![t, 1] := by
          ext t i; fin_cases i <;> simp [doubleIntegratorField]
        rw [hfun]
        exact (continuous_toLp2 continuous_id continuous_const).intervalIntegrable 0 (Real.sqrt 2)
      · have hd := hasDerivAt_toLp2
          (((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)) (hasDerivAt_id' t)
        refine hd.congr_deriv ?_
        ext i; fin_cases i <;> simp
    refine IsMinTimeAdmissibleToTarget.of_isPiecewiseAdmissibleProcess hsqrt_nn hproc ?_
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨hadm, fun t' x' u' hadm' ↦ ?_⟩
  obtain ⟨ht'_nn, hadm'_c, hx'0, hx't'⟩ := isMinTimeAdmissibleToTarget_iff.mp hadm'
  have hbd := (doubleIntegrator_fst_bounds zero_le_one hadm'_c (right_mem_Icc.mpr ht'_nn)).2
  rw [hx'0] at hbd
  simp only [PiLp.zero_apply, zero_mul, add_zero, zero_add, one_div] at hbd
  have h1 : 1 ≤ x' t' 0 := hx't'
  rw [← Real.sqrt_sq ht'_nn]
  exact Real.sqrt_le_sqrt (by linarith)

end Witnesses

end DoubleIntegrator

end Dynamics
