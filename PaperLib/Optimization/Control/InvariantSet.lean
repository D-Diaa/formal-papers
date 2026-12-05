module

public import PaperLib.Optimization.Control.StateRollout

/-!
# Positive and Control Invariant Sets, Precursor Iteration, and Causal Disturbance Feedback

Two foundational pillars of discrete-time robust control theory:

1. **Invariant sets and robust precursor fixed-point iterations (`namespace Dynamics`)**: positive,
   robust positive, control, and robust control invariant set predicates on arbitrary types
   `X`, `U`, `W`; singleton/zero recovery bridges; constraint and disturbance monotonicity; closure
   under arbitrary unions; state-feedback policy bridges; autonomous and controlled robust precursor
   operators and decreasing fixed-point iterations; stabilization, exact fixed-point iff, and
   `IsGreatest` maximality; plus `[Nontrivial]` positive/negative witnesses on `Fin 2 → ℚ`.
2. **Linear uncertain trajectories and Goulart–Kerrigan–Maciejowski causal disturbance feedback
   (`namespace Matrix`)**: recursive linear uncertain state trajectories
   `Matrix.disturbanceTrajectory` over semirings and commutative rings, strict causality, time-shift
   semigroup identities, linearity, variation-of-constants convolution unwinding, exact bridges to
   `Matrix.controlTrajectory` and `PaperLib.Dynamics.stateRollout`, causal affine
   disturbance-feedback policies `Matrix.causalDisturbanceFeedback`, nominal trajectories and
   disturbance sensitivity matrices, explicit parameterized state unwinding, and exact equivalence
   with closed-loop affine state-feedback laws $u_k = K x_k + b_k$.

## Main declarations

- `Dynamics.IsPositiveInvariantSet`, `Dynamics.IsRobustPositiveInvariantSet`,
  `Dynamics.IsControlInvariantSet`, `Dynamics.IsRobustControlInvariantSet`,
  `Dynamics.isRobustPositiveInvariantSet_singleton_iff`,
  `Dynamics.isRobustPositiveInvariantSet_singleton_zero_iff`,
  `Dynamics.isRobustControlInvariantSet_singleton_iff`,
  `Dynamics.isRobustControlInvariantSet_singleton_zero_iff`,
  `Dynamics.IsRobustPositiveInvariantSet.isRobustControlInvariantSet_of_policy`.
- `Dynamics.robustPrecursorAut`, `Dynamics.robustPrecursorAutIter`,
  `Dynamics.robustPrecursorAutIter_antitone`, `Dynamics.robustPrecursorAutIter_succ_eq_iff`,
  `Dynamics.isGreatest_robustPrecursorAutIter_of_succ_eq`,
  `Dynamics.robustPrecursorCtrl`, `Dynamics.robustPrecursorCtrlIter`,
  `Dynamics.robustPrecursorCtrlIter_antitone`, `Dynamics.robustPrecursorCtrlIter_succ_eq_iff`,
  `Dynamics.isGreatest_robustPrecursorCtrlIter_of_succ_eq`,
  `Dynamics.robustPrecursorAutIter_subset_robustPrecursorCtrlIter`.
- `Matrix.disturbanceTrajectory`, `Matrix.disturbanceTrajectory_congr`,
  `Matrix.disturbanceTrajectory_add_time`, `Matrix.disturbanceTrajectory_add_one_eq_shift`,
  `Matrix.disturbanceTrajectory_zero_disturbance_eq_controlTrajectory`,
  `Matrix.disturbanceTrajectory_eq_controlTrajectory_add_controlTrajectory`,
  `Matrix.disturbanceTrajectory_eq_stateRollout`, `Matrix.disturbanceTrajectory_eq_pow_add_sum`.
- `Matrix.causalDisturbanceFeedback`, `Matrix.nominalDisturbanceTraj`,
  `Matrix.disturbanceSensitivityMatrix`,
  `Matrix.disturbanceTrajectory_causalDisturbanceFeedback_eq`,
  `Matrix.closedLoopFeedbackOffset`, `Matrix.closedLoopFeedbackGain`,
  `Matrix.disturbanceTrajectory_closedLoopFeedback_eq`,
  `Matrix.closedLoopStateFeedback_eq_causalDisturbanceFeedback`.
-/

@[expose] public section

/-! ## Part 1: Positive and Control Invariant Sets and Precursor Iterations -/

namespace Dynamics

section InvariantSetPredicates
variable {X U W : Type*}

/-- `Ω ⊆ 𝕏` is a *positive invariant set* for `g : X → X` inside `𝕏` if `g` maps `Ω` into `Ω`. -/
def IsPositiveInvariantSet (g : X → X) (𝕏 Ω : Set X) : Prop :=
  Ω ⊆ 𝕏 ∧ ∀ x ∈ Ω, g x ∈ Ω

/-- Definitional characterization of `Dynamics.IsPositiveInvariantSet`. -/
theorem isPositiveInvariantSet_def (g : X → X) (𝕏 Ω : Set X) :
    IsPositiveInvariantSet g 𝕏 Ω = (Ω ⊆ 𝕏 ∧ ∀ x ∈ Ω, g x ∈ Ω) := rfl

@[simp, grind =] lemma isPositiveInvariantSet_iff {g : X → X} {𝕏 Ω : Set X} :
    IsPositiveInvariantSet g 𝕏 Ω ↔ Ω ⊆ 𝕏 ∧ ∀ x ∈ Ω, g x ∈ Ω := Iff.rfl

lemma IsPositiveInvariantSet.subset {g : X → X} {𝕏 Ω : Set X}
    (h : IsPositiveInvariantSet g 𝕏 Ω) : Ω ⊆ 𝕏 := h.1

lemma IsPositiveInvariantSet.mapsTo {g : X → X} {𝕏 Ω : Set X}
    (h : IsPositiveInvariantSet g 𝕏 Ω) : Set.MapsTo g Ω Ω := h.2

/-- `Ω ⊆ 𝕏` is a *robust positive invariant set* for `g : X → W → X` inside `𝕏` under `𝕎` if
`g x w ∈ Ω` for all `x ∈ Ω` and `w ∈ 𝕎`. -/
def IsRobustPositiveInvariantSet (g : X → W → X) (𝕏 : Set X) (𝕎 : Set W) (Ω : Set X) : Prop :=
  Ω ⊆ 𝕏 ∧ ∀ x ∈ Ω, ∀ w ∈ 𝕎, g x w ∈ Ω

/-- Definitional characterization of `Dynamics.IsRobustPositiveInvariantSet`. -/
theorem isRobustPositiveInvariantSet_def (g : X → W → X) (𝕏 : Set X) (𝕎 : Set W) (Ω : Set X) :
    IsRobustPositiveInvariantSet g 𝕏 𝕎 Ω = (Ω ⊆ 𝕏 ∧ ∀ x ∈ Ω, ∀ w ∈ 𝕎, g x w ∈ Ω) := rfl

@[simp, grind =]
lemma isRobustPositiveInvariantSet_iff {g : X → W → X} {𝕏 : Set X} {𝕎 : Set W} {Ω : Set X} :
    IsRobustPositiveInvariantSet g 𝕏 𝕎 Ω ↔ Ω ⊆ 𝕏 ∧ ∀ x ∈ Ω, ∀ w ∈ 𝕎, g x w ∈ Ω := Iff.rfl

lemma IsRobustPositiveInvariantSet.subset {g : X → W → X} {𝕏 : Set X} {𝕎 : Set W} {Ω : Set X}
    (h : IsRobustPositiveInvariantSet g 𝕏 𝕎 Ω) : Ω ⊆ 𝕏 := h.1

lemma IsRobustPositiveInvariantSet.step_mem {g : X → W → X} {𝕏 : Set X} {𝕎 : Set W} {Ω : Set X}
    (h : IsRobustPositiveInvariantSet g 𝕏 𝕎 Ω) {x : X} (hx : x ∈ Ω) {w : W} (hw : w ∈ 𝕎) :
    g x w ∈ Ω := h.2 x hx w hw

/-- `Ω ⊆ 𝕏` is a *control invariant set* for `f : X → U → X` inside `𝕏` under `𝕌` if every
`x ∈ Ω` admits `u ∈ 𝕌` with `f x u ∈ Ω`. -/
def IsControlInvariantSet (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (Ω : Set X) : Prop :=
  Ω ⊆ 𝕏 ∧ ∀ x ∈ Ω, ∃ u ∈ 𝕌, f x u ∈ Ω

/-- Definitional characterization of `Dynamics.IsControlInvariantSet`. -/
theorem isControlInvariantSet_def (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (Ω : Set X) :
    IsControlInvariantSet f 𝕏 𝕌 Ω = (Ω ⊆ 𝕏 ∧ ∀ x ∈ Ω, ∃ u ∈ 𝕌, f x u ∈ Ω) := rfl

@[simp, grind =]
lemma isControlInvariantSet_iff {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {Ω : Set X} :
    IsControlInvariantSet f 𝕏 𝕌 Ω ↔ Ω ⊆ 𝕏 ∧ ∀ x ∈ Ω, ∃ u ∈ 𝕌, f x u ∈ Ω := Iff.rfl

lemma IsControlInvariantSet.subset {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {Ω : Set X}
    (h : IsControlInvariantSet f 𝕏 𝕌 Ω) : Ω ⊆ 𝕏 := h.1

lemma IsControlInvariantSet.exists_step_mem {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {Ω : Set X}
    (h : IsControlInvariantSet f 𝕏 𝕌 Ω) {x : X} (hx : x ∈ Ω) : ∃ u ∈ 𝕌, f x u ∈ Ω := h.2 x hx

/-- `Ω ⊆ 𝕏` is a *robust control invariant set* for `f : X → U → W → X` inside `𝕏` under `(𝕌, 𝕎)`
if every `x ∈ Ω` admits `u ∈ 𝕌` such that `f x u w ∈ Ω` for all `w ∈ 𝕎`. -/
def IsRobustControlInvariantSet (f : X → U → W → X) (𝕏 : Set X) (𝕌 : Set U) (𝕎 : Set W)
    (Ω : Set X) : Prop :=
  Ω ⊆ 𝕏 ∧ ∀ x ∈ Ω, ∃ u ∈ 𝕌, ∀ w ∈ 𝕎, f x u w ∈ Ω

/-- Definitional characterization of `Dynamics.IsRobustControlInvariantSet`. -/
theorem isRobustControlInvariantSet_def (f : X → U → W → X) (𝕏 : Set X) (𝕌 : Set U) (𝕎 : Set W)
    (Ω : Set X) :
    IsRobustControlInvariantSet f 𝕏 𝕌 𝕎 Ω =
      (Ω ⊆ 𝕏 ∧ ∀ x ∈ Ω, ∃ u ∈ 𝕌, ∀ w ∈ 𝕎, f x u w ∈ Ω) := rfl

@[simp, grind =]
lemma isRobustControlInvariantSet_iff {f : X → U → W → X} {𝕏 : Set X} {𝕌 : Set U} {𝕎 : Set W}
    {Ω : Set X} :
    IsRobustControlInvariantSet f 𝕏 𝕌 𝕎 Ω ↔
      Ω ⊆ 𝕏 ∧ ∀ x ∈ Ω, ∃ u ∈ 𝕌, ∀ w ∈ 𝕎, f x u w ∈ Ω := Iff.rfl

lemma IsRobustControlInvariantSet.subset {f : X → U → W → X} {𝕏 : Set X} {𝕌 : Set U} {𝕎 : Set W}
    {Ω : Set X} (h : IsRobustControlInvariantSet f 𝕏 𝕌 𝕎 Ω) : Ω ⊆ 𝕏 := h.1

lemma IsRobustControlInvariantSet.exists_step_mem {f : X → U → W → X} {𝕏 : Set X} {𝕌 : Set U}
    {𝕎 : Set W} {Ω : Set X} (h : IsRobustControlInvariantSet f 𝕏 𝕌 𝕎 Ω) {x : X} (hx : x ∈ Ω) :
    ∃ u ∈ 𝕌, ∀ w ∈ 𝕎, f x u w ∈ Ω := h.2 x hx

/-! ### Singleton recovery, monotonicity, union closure, and policy bridges -/

/-- Singleton disturbance `{w₀}` reduces robust positive invariance to positive invariance. -/
theorem isRobustPositiveInvariantSet_singleton_iff (g : X → W → X) (𝕏 Ω : Set X) (w₀ : W) :
    IsRobustPositiveInvariantSet g 𝕏 {w₀} Ω ↔ IsPositiveInvariantSet (fun x ↦ g x w₀) 𝕏 Ω := by
  simp

/-- Zero disturbance `{0}` reduces robust positive invariance to nominal positive invariance. -/
theorem isRobustPositiveInvariantSet_singleton_zero_iff [Zero W] (g : X → W → X) (𝕏 Ω : Set X) :
    IsRobustPositiveInvariantSet g 𝕏 {0} Ω ↔ IsPositiveInvariantSet (fun x ↦ g x 0) 𝕏 Ω :=
  isRobustPositiveInvariantSet_singleton_iff g 𝕏 Ω 0

/-- Singleton disturbance `{w₀}` reduces robust control invariance to control invariance. -/
theorem isRobustControlInvariantSet_singleton_iff (f : X → U → W → X) (𝕏 : Set X) (𝕌 : Set U)
    (Ω : Set X) (w₀ : W) :
    IsRobustControlInvariantSet f 𝕏 𝕌 {w₀} Ω ↔
      IsControlInvariantSet (fun x u ↦ f x u w₀) 𝕏 𝕌 Ω := by
  simp

/-- Zero disturbance `{0}` reduces robust control invariance to nominal control invariance. -/
theorem isRobustControlInvariantSet_singleton_zero_iff [Zero W] (f : X → U → W → X) (𝕏 : Set X)
    (𝕌 : Set U) (Ω : Set X) :
    IsRobustControlInvariantSet f 𝕏 𝕌 {0} Ω ↔
      IsControlInvariantSet (fun x u ↦ f x u 0) 𝕏 𝕌 Ω :=
  isRobustControlInvariantSet_singleton_iff f 𝕏 𝕌 Ω 0

/-- Shrinking the disturbance set preserves robust positive invariance. -/
theorem IsRobustPositiveInvariantSet.mono_disturbance {g : X → W → X} {𝕏 Ω : Set X}
    {𝕎₁ 𝕎₂ : Set W} (h : IsRobustPositiveInvariantSet g 𝕏 𝕎₂ Ω) (hW : 𝕎₁ ⊆ 𝕎₂) :
    IsRobustPositiveInvariantSet g 𝕏 𝕎₁ Ω :=
  ⟨h.1, fun x hx w hw ↦ h.2 x hx w (hW hw)⟩

/-- Shrinking the disturbance set preserves robust control invariance. -/
theorem IsRobustControlInvariantSet.mono_disturbance {f : X → U → W → X} {𝕏 Ω : Set X}
    {𝕌 : Set U} {𝕎₁ 𝕎₂ : Set W} (h : IsRobustControlInvariantSet f 𝕏 𝕌 𝕎₂ Ω) (hW : 𝕎₁ ⊆ 𝕎₂) :
    IsRobustControlInvariantSet f 𝕏 𝕌 𝕎₁ Ω :=
  ⟨h.1, fun x hx ↦ let ⟨u, hu, hstep⟩ := h.2 x hx; ⟨u, hu, fun w hw ↦ hstep w (hW hw)⟩⟩

/-- Enlarging the state constraint set preserves robust positive invariance. -/
theorem IsRobustPositiveInvariantSet.mono_state {g : X → W → X} {𝕏₁ 𝕏₂ Ω : Set X} {𝕎 : Set W}
    (h : IsRobustPositiveInvariantSet g 𝕏₁ 𝕎 Ω) (hX : 𝕏₁ ⊆ 𝕏₂) :
    IsRobustPositiveInvariantSet g 𝕏₂ 𝕎 Ω :=
  ⟨h.1.trans hX, h.2⟩

/-- Enlarging the state constraint set preserves robust control invariance. -/
theorem IsRobustControlInvariantSet.mono_state {f : X → U → W → X} {𝕏₁ 𝕏₂ Ω : Set X}
    {𝕌 : Set U} {𝕎 : Set W} (h : IsRobustControlInvariantSet f 𝕏₁ 𝕌 𝕎 Ω) (hX : 𝕏₁ ⊆ 𝕏₂) :
    IsRobustControlInvariantSet f 𝕏₂ 𝕌 𝕎 Ω :=
  ⟨h.1.trans hX, h.2⟩

/-- Enlarging the input constraint set preserves robust control invariance. -/
theorem IsRobustControlInvariantSet.mono_input {f : X → U → W → X} {𝕏 Ω : Set X}
    {𝕌₁ 𝕌₂ : Set U} {𝕎 : Set W} (h : IsRobustControlInvariantSet f 𝕏 𝕌₁ 𝕎 Ω) (hU : 𝕌₁ ⊆ 𝕌₂) :
    IsRobustControlInvariantSet f 𝕏 𝕌₂ 𝕎 Ω :=
  ⟨h.1, fun x hx ↦ let ⟨u, hu, hstep⟩ := h.2 x hx; ⟨u, hU hu, hstep⟩⟩

/-- Arbitrary unions of robust positive invariant sets are robust positive invariant. -/
theorem isRobustPositiveInvariantSet_sUnion {g : X → W → X} {𝕏 : Set X} {𝕎 : Set W}
    {𝒮 : Set (Set X)} (h : ∀ Ω ∈ 𝒮, IsRobustPositiveInvariantSet g 𝕏 𝕎 Ω) :
    IsRobustPositiveInvariantSet g 𝕏 𝕎 (⋃₀ 𝒮) := by
  refine ⟨Set.sUnion_subset fun Ω hΩ ↦ (h Ω hΩ).1, fun x hx w hw ↦ ?_⟩
  rcases Set.mem_sUnion.mp hx with ⟨Ω, hΩ, hxΩ⟩
  exact Set.mem_sUnion.mpr ⟨Ω, hΩ, (h Ω hΩ).2 x hxΩ w hw⟩

/-- Indexed unions of robust positive invariant sets are robust positive invariant. -/
theorem isRobustPositiveInvariantSet_iUnion {ι : Sort*} {g : X → W → X} {𝕏 : Set X} {𝕎 : Set W}
    {Ω : ι → Set X} (h : ∀ i, IsRobustPositiveInvariantSet g 𝕏 𝕎 (Ω i)) :
    IsRobustPositiveInvariantSet g 𝕏 𝕎 (⋃ i, Ω i) := by
  rw [← Set.sUnion_range]
  exact isRobustPositiveInvariantSet_sUnion <| by rintro _ ⟨i, rfl⟩; exact h i

/-- Arbitrary unions of robust control invariant sets are robust control invariant. -/
theorem isRobustControlInvariantSet_sUnion {f : X → U → W → X} {𝕏 : Set X} {𝕌 : Set U}
    {𝕎 : Set W} {𝒮 : Set (Set X)} (h : ∀ Ω ∈ 𝒮, IsRobustControlInvariantSet f 𝕏 𝕌 𝕎 Ω) :
    IsRobustControlInvariantSet f 𝕏 𝕌 𝕎 (⋃₀ 𝒮) := by
  refine ⟨Set.sUnion_subset fun Ω hΩ ↦ (h Ω hΩ).1, fun x hx ↦ ?_⟩
  rcases Set.mem_sUnion.mp hx with ⟨Ω, hΩ, hxΩ⟩
  rcases (h Ω hΩ).2 x hxΩ with ⟨u, hu, hstep⟩
  exact ⟨u, hu, fun w hw ↦ Set.mem_sUnion.mpr ⟨Ω, hΩ, hstep w hw⟩⟩

/-- Indexed unions of robust control invariant sets are robust control invariant. -/
theorem isRobustControlInvariantSet_iUnion {ι : Sort*} {f : X → U → W → X} {𝕏 : Set X}
    {𝕌 : Set U} {𝕎 : Set W} {Ω : ι → Set X}
    (h : ∀ i, IsRobustControlInvariantSet f 𝕏 𝕌 𝕎 (Ω i)) :
    IsRobustControlInvariantSet f 𝕏 𝕌 𝕎 (⋃ i, Ω i) := by
  rw [← Set.sUnion_range]
  exact isRobustControlInvariantSet_sUnion <| by rintro _ ⟨i, rfl⟩; exact h i

/-- **Feedback policy bridge**: robust positive invariance of `Ω` for `(x, w) ↦ f x (π x) w`
with `π '' Ω ⊆ 𝕌` implies robust control invariance of `Ω` for `f`. -/
theorem IsRobustPositiveInvariantSet.isRobustControlInvariantSet_of_policy
    {f : X → U → W → X} {π : X → U} {𝕏 : Set X} {𝕌 : Set U} {𝕎 : Set W} {Ω : Set X}
    (hinv : IsRobustPositiveInvariantSet (fun x w ↦ f x (π x) w) 𝕏 𝕎 Ω)
    (hπ : ∀ x ∈ Ω, π x ∈ 𝕌) :
    IsRobustControlInvariantSet f 𝕏 𝕌 𝕎 Ω :=
  ⟨hinv.1, fun x hx ↦ ⟨π x, hπ x hx, hinv.2 x hx⟩⟩

/-! ### Autonomous and controlled robust precursor operators and fixed-point iterations -/

/-- Autonomous robust one-step precursor $\mathrm{Pre}_{\mathrm{aut}}(\Omega)$. -/
def robustPrecursorAut (g : X → W → X) (𝕎 : Set W) (Ω : Set X) : Set X :=
  {x | ∀ w ∈ 𝕎, g x w ∈ Ω}

/-- Definitional characterization of `Dynamics.robustPrecursorAut`. -/
theorem robustPrecursorAut_def (g : X → W → X) (𝕎 : Set W) (Ω : Set X) :
    robustPrecursorAut g 𝕎 Ω = {x | ∀ w ∈ 𝕎, g x w ∈ Ω} := rfl

@[simp, grind =] lemma mem_robustPrecursorAut_iff {g : X → W → X} {𝕎 : Set W} {Ω : Set X} {x : X} :
    x ∈ robustPrecursorAut g 𝕎 Ω ↔ ∀ w ∈ 𝕎, g x w ∈ Ω := Iff.rfl

/-- Monotonicity of `Dynamics.robustPrecursorAut` in `Ω`. -/
theorem robustPrecursorAut_mono {g : X → W → X} {𝕎 : Set W} {Ω₁ Ω₂ : Set X} (h : Ω₁ ⊆ Ω₂) :
    robustPrecursorAut g 𝕎 Ω₁ ⊆ robustPrecursorAut g 𝕎 Ω₂ :=
  fun _ hx w hw ↦ h (hx w hw)

/-- Antitonicity of `Dynamics.robustPrecursorAut` in `𝕎`. -/
theorem robustPrecursorAut_anti_disturbance {g : X → W → X} {𝕎₁ 𝕎₂ : Set W} {Ω : Set X}
    (hW : 𝕎₁ ⊆ 𝕎₂) :
    robustPrecursorAut g 𝕎₂ Ω ⊆ robustPrecursorAut g 𝕎₁ Ω :=
  fun _ hx w hw ↦ hx w (hW hw)

/-- `Dynamics.robustPrecursorAut` distributes over binary intersection. -/
theorem robustPrecursorAut_inter (g : X → W → X) (𝕎 : Set W) (Ω₁ Ω₂ : Set X) :
    robustPrecursorAut g 𝕎 (Ω₁ ∩ Ω₂) =
      robustPrecursorAut g 𝕎 Ω₁ ∩ robustPrecursorAut g 𝕎 Ω₂ := by
  ext x; simp only [mem_robustPrecursorAut_iff, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun w hw ↦ (h w hw).1, fun w hw ↦ (h w hw).2⟩,
    fun ⟨h₁, h₂⟩ w hw ↦ ⟨h₁ w hw, h₂ w hw⟩⟩

/-- Recursive autonomous robust precursor iteration: $\Omega_0 = \mathbb{X}$ and
$\Omega_{k+1} = \mathrm{Pre}_{\mathrm{aut}}(\Omega_k) \cap \Omega_k$. -/
def robustPrecursorAutIter (g : X → W → X) (𝕏 : Set X) (𝕎 : Set W) : ℕ → Set X
  | 0 => 𝕏
  | k + 1 =>
    robustPrecursorAut g 𝕎 (robustPrecursorAutIter g 𝕏 𝕎 k) ∩ robustPrecursorAutIter g 𝕏 𝕎 k

/-- Structural `Nat.rec` characterization of `Dynamics.robustPrecursorAutIter`. -/
theorem robustPrecursorAutIter_def (g : X → W → X) (𝕏 : Set X) (𝕎 : Set W) :
    robustPrecursorAutIter g 𝕏 𝕎 = Nat.rec 𝕏 (fun _ Ω ↦ robustPrecursorAut g 𝕎 Ω ∩ Ω) := by
  funext k; induction k with | zero => rfl | succ k ih => simp only [robustPrecursorAutIter, ih]

@[simp, grind =] lemma robustPrecursorAutIter_zero (g : X → W → X) (𝕏 : Set X) (𝕎 : Set W) :
    robustPrecursorAutIter g 𝕏 𝕎 0 = 𝕏 := rfl

@[simp, grind =]
lemma robustPrecursorAutIter_succ (g : X → W → X) (𝕏 : Set X) (𝕎 : Set W) (k : ℕ) :
    robustPrecursorAutIter g 𝕏 𝕎 (k + 1) =
      robustPrecursorAut g 𝕎 (robustPrecursorAutIter g 𝕏 𝕎 k) ∩
        robustPrecursorAutIter g 𝕏 𝕎 k := rfl

/-- One-step inclusion `robustPrecursorAutIter g 𝕏 𝕎 (k + 1) ⊆ robustPrecursorAutIter g 𝕏 𝕎 k`. -/
theorem robustPrecursorAutIter_succ_subset (g : X → W → X) (𝕏 : Set X) (𝕎 : Set W) (k : ℕ) :
    robustPrecursorAutIter g 𝕏 𝕎 (k + 1) ⊆ robustPrecursorAutIter g 𝕏 𝕎 k :=
  Set.inter_subset_right

/-- The autonomous robust precursor iteration is antitone in the step index. -/
theorem robustPrecursorAutIter_antitone (g : X → W → X) (𝕏 : Set X) (𝕎 : Set W) :
    Antitone (robustPrecursorAutIter g 𝕏 𝕎) :=
  antitone_nat_of_succ_le (robustPrecursorAutIter_succ_subset g 𝕏 𝕎)

/-- Every autonomous precursor iterate is contained in `𝕏`. -/
theorem robustPrecursorAutIter_subset_init (g : X → W → X) (𝕏 : Set X) (𝕎 : Set W) (k : ℕ) :
    robustPrecursorAutIter g 𝕏 𝕎 k ⊆ 𝕏 :=
  robustPrecursorAutIter_antitone g 𝕏 𝕎 (Nat.zero_le k)

/-- Antitonicity of `Dynamics.robustPrecursorAutIter` in `𝕎`. -/
theorem robustPrecursorAutIter_anti_disturbance {g : X → W → X} {𝕏 : Set X} {𝕎₁ 𝕎₂ : Set W}
    (hW : 𝕎₁ ⊆ 𝕎₂) (k : ℕ) :
    robustPrecursorAutIter g 𝕏 𝕎₂ k ⊆ robustPrecursorAutIter g 𝕏 𝕎₁ k := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih =>
    exact Set.inter_subset_inter
      ((robustPrecursorAut_anti_disturbance hW).trans (robustPrecursorAut_mono ih)) ih

/-- Exact fixed-point iff: `Ω_{k+1} = Ω_k` iff `Ω_k` is robust positive invariant. -/
theorem robustPrecursorAutIter_succ_eq_iff (g : X → W → X) (𝕏 : Set X) (𝕎 : Set W) (k : ℕ) :
    robustPrecursorAutIter g 𝕏 𝕎 (k + 1) = robustPrecursorAutIter g 𝕏 𝕎 k ↔
      IsRobustPositiveInvariantSet g 𝕏 𝕎 (robustPrecursorAutIter g 𝕏 𝕎 k) := by
  refine ⟨fun heq ↦ ⟨robustPrecursorAutIter_subset_init g 𝕏 𝕎 k, fun x hx ↦ ?_⟩, fun hinv ↦ ?_⟩
  · exact ((Set.mem_inter_iff _ _ _).mp (heq.symm ▸ hx)).1
  · exact Set.Subset.antisymm (robustPrecursorAutIter_succ_subset g 𝕏 𝕎 k)
      fun x hx ↦ ⟨fun w hw ↦ hinv.2 x hx w hw, hx⟩

/-- Stabilization: once `Ω_{k+1} = Ω_k`, every later iterate `m ≥ k` equals `Ω_k`. -/
theorem robustPrecursorAutIter_eq_of_succ_eq {g : X → W → X} {𝕏 : Set X} {𝕎 : Set W} {k : ℕ}
    (hfix : robustPrecursorAutIter g 𝕏 𝕎 (k + 1) = robustPrecursorAutIter g 𝕏 𝕎 k)
    {m : ℕ} (hm : k ≤ m) :
    robustPrecursorAutIter g 𝕏 𝕎 m = robustPrecursorAutIter g 𝕏 𝕎 k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
  induction d with
  | zero => simp
  | succ d ih => rw [← Nat.add_assoc, robustPrecursorAutIter_succ, ih]; exact hfix

/-- Maximality bound: every robust positive invariant set `Ω` satisfies `Ω ⊆ Ω_k`. -/
theorem subset_robustPrecursorAutIter_of_isRobustPositiveInvariantSet
    {g : X → W → X} {𝕏 : Set X} {𝕎 : Set W} {Ω : Set X}
    (hinv : IsRobustPositiveInvariantSet g 𝕏 𝕎 Ω) (k : ℕ) :
    Ω ⊆ robustPrecursorAutIter g 𝕏 𝕎 k := by
  induction k with
  | zero => exact hinv.1
  | succ k ih => exact Set.subset_inter (fun x hx w hw ↦ ih (hinv.2 x hx w hw)) ih

/-- Any fixed point `robustPrecursorAutIter g 𝕏 𝕎 k` is the greatest robust positive invariant
set for `g` inside `𝕏` under `𝕎`. -/
theorem isGreatest_robustPrecursorAutIter_of_succ_eq {g : X → W → X} {𝕏 : Set X} {𝕎 : Set W}
    {k : ℕ} (hfix : robustPrecursorAutIter g 𝕏 𝕎 (k + 1) = robustPrecursorAutIter g 𝕏 𝕎 k) :
    IsGreatest {Ω : Set X | IsRobustPositiveInvariantSet g 𝕏 𝕎 Ω}
      (robustPrecursorAutIter g 𝕏 𝕎 k) :=
  ⟨(robustPrecursorAutIter_succ_eq_iff g 𝕏 𝕎 k).mp hfix,
    fun _ hΩ ↦ subset_robustPrecursorAutIter_of_isRobustPositiveInvariantSet hΩ k⟩

/-- Controlled robust one-step precursor $\mathrm{Pre}_{\mathrm{ctrl}}(\Omega)$. -/
def robustPrecursorCtrl (f : X → U → W → X) (𝕌 : Set U) (𝕎 : Set W) (Ω : Set X) : Set X :=
  {x | ∃ u ∈ 𝕌, ∀ w ∈ 𝕎, f x u w ∈ Ω}

/-- Definitional characterization of `Dynamics.robustPrecursorCtrl`. -/
theorem robustPrecursorCtrl_def (f : X → U → W → X) (𝕌 : Set U) (𝕎 : Set W) (Ω : Set X) :
    robustPrecursorCtrl f 𝕌 𝕎 Ω = {x | ∃ u ∈ 𝕌, ∀ w ∈ 𝕎, f x u w ∈ Ω} := rfl

@[simp, grind =]
lemma mem_robustPrecursorCtrl_iff {f : X → U → W → X} {𝕌 : Set U} {𝕎 : Set W} {Ω : Set X}
    {x : X} : x ∈ robustPrecursorCtrl f 𝕌 𝕎 Ω ↔ ∃ u ∈ 𝕌, ∀ w ∈ 𝕎, f x u w ∈ Ω := Iff.rfl

/-- Monotonicity of `Dynamics.robustPrecursorCtrl` in `Ω`. -/
theorem robustPrecursorCtrl_mono {f : X → U → W → X} {𝕌 : Set U} {𝕎 : Set W} {Ω₁ Ω₂ : Set X}
    (h : Ω₁ ⊆ Ω₂) : robustPrecursorCtrl f 𝕌 𝕎 Ω₁ ⊆ robustPrecursorCtrl f 𝕌 𝕎 Ω₂ :=
  fun _ ⟨u, hu, hstep⟩ ↦ ⟨u, hu, fun w hw ↦ h (hstep w hw)⟩

/-- Monotonicity of `Dynamics.robustPrecursorCtrl` in `𝕌`. -/
theorem robustPrecursorCtrl_mono_input {f : X → U → W → X} {𝕌₁ 𝕌₂ : Set U} {𝕎 : Set W}
    {Ω : Set X} (hU : 𝕌₁ ⊆ 𝕌₂) :
    robustPrecursorCtrl f 𝕌₁ 𝕎 Ω ⊆ robustPrecursorCtrl f 𝕌₂ 𝕎 Ω :=
  fun _ ⟨u, hu, hstep⟩ ↦ ⟨u, hU hu, hstep⟩

/-- Antitonicity of `Dynamics.robustPrecursorCtrl` in `𝕎`. -/
theorem robustPrecursorCtrl_anti_disturbance {f : X → U → W → X} {𝕌 : Set U} {𝕎₁ 𝕎₂ : Set W}
    {Ω : Set X} (hW : 𝕎₁ ⊆ 𝕎₂) :
    robustPrecursorCtrl f 𝕌 𝕎₂ Ω ⊆ robustPrecursorCtrl f 𝕌 𝕎₁ Ω :=
  fun _ ⟨u, hu, hstep⟩ ↦ ⟨u, hu, fun w hw ↦ hstep w (hW hw)⟩

/-- Recursive controlled robust precursor iteration: $\Omega_0 = \mathbb{X}$ and
$\Omega_{k+1} = \mathrm{Pre}_{\mathrm{ctrl}}(\Omega_k) \cap \Omega_k$. -/
def robustPrecursorCtrlIter (f : X → U → W → X) (𝕏 : Set X) (𝕌 : Set U) (𝕎 : Set W) :
    ℕ → Set X
  | 0 => 𝕏
  | k + 1 =>
    robustPrecursorCtrl f 𝕌 𝕎 (robustPrecursorCtrlIter f 𝕏 𝕌 𝕎 k) ∩
      robustPrecursorCtrlIter f 𝕏 𝕌 𝕎 k

/-- Structural `Nat.rec` characterization of `Dynamics.robustPrecursorCtrlIter`. -/
theorem robustPrecursorCtrlIter_def (f : X → U → W → X) (𝕏 : Set X) (𝕌 : Set U) (𝕎 : Set W) :
    robustPrecursorCtrlIter f 𝕏 𝕌 𝕎 =
      Nat.rec 𝕏 (fun _ Ω ↦ robustPrecursorCtrl f 𝕌 𝕎 Ω ∩ Ω) := by
  funext k; induction k with | zero => rfl | succ k ih => simp only [robustPrecursorCtrlIter, ih]

@[simp, grind =]
lemma robustPrecursorCtrlIter_zero (f : X → U → W → X) (𝕏 : Set X) (𝕌 : Set U) (𝕎 : Set W) :
    robustPrecursorCtrlIter f 𝕏 𝕌 𝕎 0 = 𝕏 := rfl

@[simp, grind =]
lemma robustPrecursorCtrlIter_succ (f : X → U → W → X) (𝕏 : Set X) (𝕌 : Set U) (𝕎 : Set W)
    (k : ℕ) :
    robustPrecursorCtrlIter f 𝕏 𝕌 𝕎 (k + 1) =
      robustPrecursorCtrl f 𝕌 𝕎 (robustPrecursorCtrlIter f 𝕏 𝕌 𝕎 k) ∩
        robustPrecursorCtrlIter f 𝕏 𝕌 𝕎 k := rfl

/-- One-step inclusion `robustPrecursorCtrlIter ... (k + 1) ⊆ robustPrecursorCtrlIter ... k`. -/
theorem robustPrecursorCtrlIter_succ_subset (f : X → U → W → X) (𝕏 : Set X) (𝕌 : Set U)
    (𝕎 : Set W) (k : ℕ) :
    robustPrecursorCtrlIter f 𝕏 𝕌 𝕎 (k + 1) ⊆ robustPrecursorCtrlIter f 𝕏 𝕌 𝕎 k :=
  Set.inter_subset_right

/-- The controlled robust precursor iteration is antitone in the step index. -/
theorem robustPrecursorCtrlIter_antitone (f : X → U → W → X) (𝕏 : Set X) (𝕌 : Set U)
    (𝕎 : Set W) : Antitone (robustPrecursorCtrlIter f 𝕏 𝕌 𝕎) :=
  antitone_nat_of_succ_le (robustPrecursorCtrlIter_succ_subset f 𝕏 𝕌 𝕎)

/-- Every controlled precursor iterate is contained in `𝕏`. -/
theorem robustPrecursorCtrlIter_subset_init (f : X → U → W → X) (𝕏 : Set X) (𝕌 : Set U)
    (𝕎 : Set W) (k : ℕ) : robustPrecursorCtrlIter f 𝕏 𝕌 𝕎 k ⊆ 𝕏 :=
  robustPrecursorCtrlIter_antitone f 𝕏 𝕌 𝕎 (Nat.zero_le k)

/-- Antitonicity of `Dynamics.robustPrecursorCtrlIter` in `𝕎`. -/
theorem robustPrecursorCtrlIter_anti_disturbance {f : X → U → W → X} {𝕏 : Set X} {𝕌 : Set U}
    {𝕎₁ 𝕎₂ : Set W} (hW : 𝕎₁ ⊆ 𝕎₂) (k : ℕ) :
    robustPrecursorCtrlIter f 𝕏 𝕌 𝕎₂ k ⊆ robustPrecursorCtrlIter f 𝕏 𝕌 𝕎₁ k := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih =>
    exact Set.inter_subset_inter
      ((robustPrecursorCtrl_anti_disturbance hW).trans (robustPrecursorCtrl_mono ih)) ih

/-- **Policy inclusion**: if `𝕏_aut ⊆ 𝕏` and `π` maps `𝕏_aut` into `𝕌`, then every closed-loop
autonomous iterate lies in the corresponding controlled iterate. -/
theorem robustPrecursorAutIter_subset_robustPrecursorCtrlIter {f : X → U → W → X} {π : X → U}
    {𝕏_aut 𝕏 : Set X} {𝕌 : Set U} {𝕎 : Set W}
    (hX : 𝕏_aut ⊆ 𝕏) (hπ : ∀ x ∈ 𝕏_aut, π x ∈ 𝕌) (k : ℕ) :
    robustPrecursorAutIter (fun x w ↦ f x (π x) w) 𝕏_aut 𝕎 k ⊆
      robustPrecursorCtrlIter f 𝕏 𝕌 𝕎 k := by
  induction k with
  | zero => exact hX
  | succ k ih =>
    intro x ⟨hpre, hx⟩
    exact ⟨⟨π x, hπ x (robustPrecursorAutIter_subset_init _ 𝕏_aut 𝕎 k hx),
      fun w hw ↦ ih (hpre w hw)⟩, ih hx⟩

/-- Exact fixed-point iff: `Ω_{k+1} = Ω_k` iff `Ω_k` is robust control invariant. -/
theorem robustPrecursorCtrlIter_succ_eq_iff (f : X → U → W → X) (𝕏 : Set X) (𝕌 : Set U)
    (𝕎 : Set W) (k : ℕ) :
    robustPrecursorCtrlIter f 𝕏 𝕌 𝕎 (k + 1) = robustPrecursorCtrlIter f 𝕏 𝕌 𝕎 k ↔
      IsRobustControlInvariantSet f 𝕏 𝕌 𝕎 (robustPrecursorCtrlIter f 𝕏 𝕌 𝕎 k) := by
  refine ⟨fun heq ↦ ⟨robustPrecursorCtrlIter_subset_init f 𝕏 𝕌 𝕎 k, fun x hx ↦ ?_⟩, fun hinv ↦ ?_⟩
  · exact ((Set.mem_inter_iff _ _ _).mp (heq.symm ▸ hx)).1
  · exact Set.Subset.antisymm (robustPrecursorCtrlIter_succ_subset f 𝕏 𝕌 𝕎 k)
      fun x hx ↦ ⟨hinv.2 x hx, hx⟩

/-- Stabilization: once `Ω_{k+1} = Ω_k`, every later iterate `m ≥ k` equals `Ω_k`. -/
theorem robustPrecursorCtrlIter_eq_of_succ_eq {f : X → U → W → X} {𝕏 : Set X} {𝕌 : Set U}
    {𝕎 : Set W} {k : ℕ}
    (hfix : robustPrecursorCtrlIter f 𝕏 𝕌 𝕎 (k + 1) = robustPrecursorCtrlIter f 𝕏 𝕌 𝕎 k)
    {m : ℕ} (hm : k ≤ m) :
    robustPrecursorCtrlIter f 𝕏 𝕌 𝕎 m = robustPrecursorCtrlIter f 𝕏 𝕌 𝕎 k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
  induction d with
  | zero => simp
  | succ d ih => rw [← Nat.add_assoc, robustPrecursorCtrlIter_succ, ih]; exact hfix

/-- Maximality bound: every robust control invariant set `Ω` satisfies `Ω ⊆ Ω_k`. -/
theorem subset_robustPrecursorCtrlIter_of_isRobustControlInvariantSet
    {f : X → U → W → X} {𝕏 : Set X} {𝕌 : Set U} {𝕎 : Set W} {Ω : Set X}
    (hinv : IsRobustControlInvariantSet f 𝕏 𝕌 𝕎 Ω) (k : ℕ) :
    Ω ⊆ robustPrecursorCtrlIter f 𝕏 𝕌 𝕎 k := by
  induction k with
  | zero => exact hinv.1
  | succ k ih =>
    refine Set.subset_inter (fun x hx ↦ ?_) ih
    rcases hinv.2 x hx with ⟨u, hu, hstep⟩
    exact ⟨u, hu, fun w hw ↦ ih (hstep w hw)⟩

/-- Any fixed point `robustPrecursorCtrlIter f 𝕏 𝕌 𝕎 k` is the greatest robust control invariant
set for `f` inside `𝕏` under `(𝕌, 𝕎)`. -/
theorem isGreatest_robustPrecursorCtrlIter_of_succ_eq {f : X → U → W → X} {𝕏 : Set X} {𝕌 : Set U}
    {𝕎 : Set W} {k : ℕ}
    (hfix : robustPrecursorCtrlIter f 𝕏 𝕌 𝕎 (k + 1) = robustPrecursorCtrlIter f 𝕏 𝕌 𝕎 k) :
    IsGreatest {Ω : Set X | IsRobustControlInvariantSet f 𝕏 𝕌 𝕎 Ω}
      (robustPrecursorCtrlIter f 𝕏 𝕌 𝕎 k) :=
  ⟨(robustPrecursorCtrlIter_succ_eq_iff f 𝕏 𝕌 𝕎 k).mp hfix,
    fun _ hΩ ↦ subset_robustPrecursorCtrlIter_of_isRobustControlInvariantSet hΩ k⟩

end InvariantSetPredicates

/-! ### Nontrivial positive and negative witnesses on `Fin 2 → ℚ` -/

section InvariantSetWitnesses

/-- Non-vacuity witness for `Dynamics.IsPositiveInvariantSet` on `Fin 2 → ℚ`. -/
theorem exists_isPositiveInvariantSet_witness :
    ∃ (g : (Fin 2 → ℚ) → (Fin 2 → ℚ)) (𝕏 Ω : Set (Fin 2 → ℚ)),
      IsPositiveInvariantSet g 𝕏 Ω :=
  ⟨fun _ ↦ 0, Set.univ, {0}, Set.subset_univ _, fun _ _ ↦ rfl⟩

/-- Non-tautology witness for `Dynamics.IsPositiveInvariantSet` on `Fin 2 → ℚ`. -/
theorem exists_not_isPositiveInvariantSet_witness :
    ∃ (g : (Fin 2 → ℚ) → (Fin 2 → ℚ)) (𝕏 Ω : Set (Fin 2 → ℚ)),
      ¬ IsPositiveInvariantSet g 𝕏 Ω := by
  refine ⟨fun x ↦ x + fun _ ↦ 1, Set.univ, {0}, fun h ↦ ?_⟩
  have h0 := congr_fun (show ((0 : Fin 2 → ℚ) + fun _ ↦ 1) = 0 from h.2 0 rfl) 0
  norm_num at h0

/-- Non-vacuity witness for `Dynamics.IsRobustPositiveInvariantSet` on `Fin 2 → ℚ`. -/
theorem exists_isRobustPositiveInvariantSet_witness :
    ∃ (g : (Fin 2 → ℚ) → (Fin 2 → ℚ) → (Fin 2 → ℚ)) (𝕏 𝕎 Ω : Set (Fin 2 → ℚ)),
      IsRobustPositiveInvariantSet g 𝕏 𝕎 Ω :=
  ⟨fun x w ↦ x + w, Set.univ, {0}, {0}, Set.subset_univ _,
    fun _ hx _ hw ↦ by simp [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hw]⟩

/-- Non-tautology witness for `Dynamics.IsRobustPositiveInvariantSet` on `Fin 2 → ℚ`. -/
theorem exists_not_isRobustPositiveInvariantSet_witness :
    ∃ (g : (Fin 2 → ℚ) → (Fin 2 → ℚ) → (Fin 2 → ℚ)) (𝕏 𝕎 Ω : Set (Fin 2 → ℚ)),
      ¬ IsRobustPositiveInvariantSet g 𝕏 𝕎 Ω := by
  refine ⟨fun x w ↦ x + w, Set.univ, {fun _ ↦ 1}, {0}, fun h ↦ ?_⟩
  have h0 := congr_fun (show ((0 : Fin 2 → ℚ) + fun _ ↦ 1) = 0 from h.2 0 rfl _ rfl) 0
  norm_num at h0

/-- Non-vacuity witness for `Dynamics.IsControlInvariantSet` on `Fin 2 → ℚ`. -/
theorem exists_isControlInvariantSet_witness :
    ∃ (f : (Fin 2 → ℚ) → (Fin 2 → ℚ) → (Fin 2 → ℚ)) (𝕏 𝕌 Ω : Set (Fin 2 → ℚ)),
      IsControlInvariantSet f 𝕏 𝕌 Ω :=
  ⟨fun x u ↦ x + u, Set.univ, {0}, {0}, Set.subset_univ _,
    fun _ hx ↦ ⟨0, rfl, by simp [Set.mem_singleton_iff.mp hx]⟩⟩

/-- Non-tautology witness for `Dynamics.IsControlInvariantSet` on `Fin 2 → ℚ`. -/
theorem exists_not_isControlInvariantSet_witness :
    ∃ (f : (Fin 2 → ℚ) → (Fin 2 → ℚ) → (Fin 2 → ℚ)) (𝕏 𝕌 Ω : Set (Fin 2 → ℚ)),
      ¬ IsControlInvariantSet f 𝕏 𝕌 Ω := by
  refine ⟨fun x u ↦ x + u, Set.univ, {fun _ ↦ 1}, {0}, fun h ↦ ?_⟩
  rcases h.2 0 rfl with ⟨u, hu, hstep⟩
  have h0 := congr_fun (show ((0 : Fin 2 → ℚ) + fun _ ↦ 1) = 0 from
    (Set.mem_singleton_iff.mp hu) ▸ hstep) 0
  norm_num at h0

/-- Non-vacuity witness for `Dynamics.IsRobustControlInvariantSet` on `Fin 2 → ℚ`. -/
theorem exists_isRobustControlInvariantSet_witness :
    ∃ (f : (Fin 2 → ℚ) → (Fin 2 → ℚ) → (Fin 2 → ℚ) → (Fin 2 → ℚ))
      (𝕏 𝕌 𝕎 Ω : Set (Fin 2 → ℚ)), IsRobustControlInvariantSet f 𝕏 𝕌 𝕎 Ω :=
  ⟨fun x u w ↦ x + u + w, Set.univ, {0}, {0}, {0}, Set.subset_univ _,
    fun _ hx ↦ ⟨0, rfl, fun _ hw ↦ by
      simp [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hw]⟩⟩

/-- Non-tautology witness for `Dynamics.IsRobustControlInvariantSet` on `Fin 2 → ℚ`. -/
theorem exists_not_isRobustControlInvariantSet_witness :
    ∃ (f : (Fin 2 → ℚ) → (Fin 2 → ℚ) → (Fin 2 → ℚ) → (Fin 2 → ℚ))
      (𝕏 𝕌 𝕎 Ω : Set (Fin 2 → ℚ)), ¬ IsRobustControlInvariantSet f 𝕏 𝕌 𝕎 Ω := by
  refine ⟨fun x u w ↦ x + u + w, Set.univ, {0}, {fun _ ↦ 1}, {0}, fun h ↦ ?_⟩
  rcases h.2 0 rfl with ⟨u, hu, hstep⟩
  have h0 := congr_fun (show ((0 : Fin 2 → ℚ) + 0 + fun _ ↦ 1) = 0 from
    (Set.mem_singleton_iff.mp hu) ▸ hstep _ rfl) 0
  norm_num at h0

end InvariantSetWitnesses

end Dynamics

/-! ## Part 2: Linear Uncertain Trajectories and Causal Affine Disturbance Feedback -/

namespace Matrix

/-! ### Linear uncertain state trajectory -/

section DisturbanceTrajectorySemiring
variable {R n_x n_u n_w : Type*} [Semiring R] [Fintype n_x] [Fintype n_u] [Fintype n_w]

/-- Discrete-time linear uncertain state trajectory $x_{k+1} = A x_k + B u_k + E w_k$ starting
at $x_0 \in R^{n_x}$. -/
def disturbanceTrajectory (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (E : Matrix n_x n_w R)
    (x₀ : n_x → R) (u : ℕ → n_u → R) (w : ℕ → n_w → R) : ℕ → n_x → R
  | 0 => x₀
  | k + 1 => A *ᵥ disturbanceTrajectory A B E x₀ u w k + B *ᵥ u k + E *ᵥ w k

/-- Structural `Nat.rec` characterization of `Matrix.disturbanceTrajectory`. -/
theorem disturbanceTrajectory_def (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (E : Matrix n_x n_w R) (x₀ : n_x → R) (u : ℕ → n_u → R) (w : ℕ → n_w → R) :
    disturbanceTrajectory A B E x₀ u w =
      Nat.rec x₀ (fun k xk ↦ A *ᵥ xk + B *ᵥ u k + E *ᵥ w k) := by
  funext k; induction k with | zero => rfl | succ k ih => simp only [disturbanceTrajectory, ih]

@[simp, grind =] lemma disturbanceTrajectory_zero (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (E : Matrix n_x n_w R) (x₀ : n_x → R) (u : ℕ → n_u → R) (w : ℕ → n_w → R) :
    disturbanceTrajectory A B E x₀ u w 0 = x₀ := rfl

@[simp, grind =] lemma disturbanceTrajectory_succ (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (E : Matrix n_x n_w R) (x₀ : n_x → R) (u : ℕ → n_u → R) (w : ℕ → n_w → R) (k : ℕ) :
    disturbanceTrajectory A B E x₀ u w (k + 1) =
      A *ᵥ disturbanceTrajectory A B E x₀ u w k + B *ᵥ u k + E *ᵥ w k := rfl

/-- **Strict causality** of `Matrix.disturbanceTrajectory`: step `k` depends only on `u t`, `w t`
for `t < k`. -/
theorem disturbanceTrajectory_congr {A : Matrix n_x n_x R} {B : Matrix n_x n_u R}
    {E : Matrix n_x n_w R} {x₀ : n_x → R} {u₁ u₂ : ℕ → n_u → R} {w₁ w₂ : ℕ → n_w → R} {k : ℕ}
    (hu : ∀ t < k, u₁ t = u₂ t) (hw : ∀ t < k, w₁ t = w₂ t) :
    disturbanceTrajectory A B E x₀ u₁ w₁ k = disturbanceTrajectory A B E x₀ u₂ w₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [disturbanceTrajectory_succ, disturbanceTrajectory_succ,
      ih (fun t ht ↦ hu t (Nat.lt_succ_of_lt ht)) (fun t ht ↦ hw t (Nat.lt_succ_of_lt ht)),
      hu k (Nat.lt_succ_self k), hw k (Nat.lt_succ_self k)]

/-- **Time-shift semigroup property** of `Matrix.disturbanceTrajectory`. -/
theorem disturbanceTrajectory_add_time (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (E : Matrix n_x n_w R) (x₀ : n_x → R) (u : ℕ → n_u → R) (w : ℕ → n_w → R) (m k : ℕ) :
    disturbanceTrajectory A B E x₀ u w (m + k) =
      disturbanceTrajectory A B E (disturbanceTrajectory A B E x₀ u w m)
        (fun j ↦ u (m + j)) (fun j ↦ w (m + j)) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc, disturbanceTrajectory_succ, disturbanceTrajectory_succ, ih]

/-- **One-step time-shift identity** for `Matrix.disturbanceTrajectory`. -/
theorem disturbanceTrajectory_add_one_eq_shift (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (E : Matrix n_x n_w R) (x₀ : n_x → R) (u : ℕ → n_u → R) (w : ℕ → n_w → R) (k : ℕ) :
    disturbanceTrajectory A B E x₀ u w (k + 1) =
      disturbanceTrajectory A B E (A *ᵥ x₀ + B *ᵥ u 0 + E *ᵥ w 0)
        (fun j ↦ u (j + 1)) (fun j ↦ w (j + 1)) k := by
  simpa [Nat.add_comm] using disturbanceTrajectory_add_time A B E x₀ u w 1 k

/-- Joint additivity (superposition) of `Matrix.disturbanceTrajectory`. -/
theorem disturbanceTrajectory_add (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (E : Matrix n_x n_w R) (x₀ y₀ : n_x → R) (u₁ u₂ : ℕ → n_u → R) (w₁ w₂ : ℕ → n_w → R)
    (k : ℕ) :
    disturbanceTrajectory A B E (x₀ + y₀) (u₁ + u₂) (w₁ + w₂) k =
      disturbanceTrajectory A B E x₀ u₁ w₁ k + disturbanceTrajectory A B E y₀ u₂ w₂ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [disturbanceTrajectory_succ, ih, Pi.add_apply, mulVec_add]; ac_rfl

/-- Bridge from `Matrix.disturbanceTrajectory` to `PaperLib.Dynamics.stateRollout`. -/
theorem disturbanceTrajectory_eq_stateRollout (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (E : Matrix n_x n_w R) (x₀ : n_x → R) (u : ℕ → n_u → R) (w : ℕ → n_w → R) :
    disturbanceTrajectory A B E x₀ u w =
      PaperLib.Dynamics.stateRollout (fun _ x p ↦ A *ᵥ x + B *ᵥ p.1 + E *ᵥ p.2) x₀
        (fun k ↦ (u k, w k)) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [ih]

end DisturbanceTrajectorySemiring

private lemma mulVec_finset_sum {R ι n m : Type*} [Semiring R] [Fintype m]
    (M : Matrix n m R) (s : Finset ι) (v : ι → m → R) :
    M *ᵥ (∑ j ∈ s, v j) = ∑ j ∈ s, M *ᵥ v j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, mulVec_add, ih]

section DisturbanceTrajectoryCommSemiring
variable {R n_x n_u n_w : Type*} [CommSemiring R] [Fintype n_x] [Fintype n_u] [Fintype n_w]

/-- Joint scalar homogeneity of `Matrix.disturbanceTrajectory` over a commutative semiring. -/
theorem disturbanceTrajectory_smul (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (E : Matrix n_x n_w R) (c : R) (x₀ : n_x → R) (u : ℕ → n_u → R) (w : ℕ → n_w → R)
    (k : ℕ) :
    disturbanceTrajectory A B E (c • x₀) (c • u) (c • w) k =
      c • disturbanceTrajectory A B E x₀ u w k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [disturbanceTrajectory_succ, ih, Pi.smul_apply, mulVec_smul, smul_add]

/-- **Variation-of-constants convolution unwinding** for `Matrix.disturbanceTrajectory`:
$x_k = A^k x_0 + \sum_{j=0}^{k-1} A^{k - 1 - j} (B u_j + E w_j)$. -/
theorem disturbanceTrajectory_eq_pow_add_sum [DecidableEq n_x]
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (E : Matrix n_x n_w R)
    (x₀ : n_x → R) (u : ℕ → n_u → R) (w : ℕ → n_w → R) (k : ℕ) :
    disturbanceTrajectory A B E x₀ u w k =
      (A ^ k) *ᵥ x₀ +
        ∑ j ∈ Finset.range k, (A ^ (k - 1 - j)) *ᵥ (B *ᵥ u j + E *ᵥ w j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [disturbanceTrajectory_succ, ih, mulVec_add, mulVec_mulVec, ← pow_succ',
      mulVec_finset_sum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      one_mulVec, add_assoc, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [mulVec_mulVec, ← pow_succ', show k - j = k - 1 - j + 1 by omega]

end DisturbanceTrajectoryCommSemiring

section DisturbanceTrajectoryCommRing
variable {R n_x n_u n_w : Type*} [CommRing R] [Fintype n_x] [Fintype n_u] [Fintype n_w]

/-- Under zero disturbance `w = 0`, `Matrix.disturbanceTrajectory` equals
`Matrix.controlTrajectory`. -/
theorem disturbanceTrajectory_zero_disturbance_eq_controlTrajectory
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (E : Matrix n_x n_w R)
    (x₀ : n_x → R) (u : ℕ → n_u → R) (k : ℕ) :
    disturbanceTrajectory A B E x₀ u 0 k = controlTrajectory A B x₀ u k := by
  induction k with | zero => rfl | succ k ih => simp [ih]

/-- Superposition decomposition into `Matrix.controlTrajectory A B x₀ u` plus
`Matrix.controlTrajectory A E 0 w`. -/
theorem disturbanceTrajectory_eq_controlTrajectory_add_controlTrajectory
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (E : Matrix n_x n_w R)
    (x₀ : n_x → R) (u : ℕ → n_u → R) (w : ℕ → n_w → R) (k : ℕ) :
    disturbanceTrajectory A B E x₀ u w k =
      controlTrajectory A B x₀ u k + controlTrajectory A E 0 w k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [disturbanceTrajectory_succ, controlTrajectory_succ, ih, mulVec_add]
    abel

end DisturbanceTrajectoryCommRing

/-! ### Causal affine disturbance feedback and Goulart–Kerrigan–Maciejowski equivalence -/

section CausalDisturbanceFeedbackDef
variable {R n_u n_s : Type*} [Semiring R] [Fintype n_s]

/-- **Causal affine disturbance-feedback policy** at step `k`:
$\tilde{\pi}_k(s) = p_k + \sum_{j=0}^{k-1} P_{k, j} s_j$. -/
def causalDisturbanceFeedback (p : ℕ → n_u → R) (P : ℕ → ℕ → Matrix n_u n_s R)
    (s : ℕ → n_s → R) (k : ℕ) : n_u → R :=
  p k + ∑ j ∈ Finset.range k, P k j *ᵥ s j

/-- Function-level definitional identity for `Matrix.causalDisturbanceFeedback`. -/
theorem causalDisturbanceFeedback_def (p : ℕ → n_u → R) (P : ℕ → ℕ → Matrix n_u n_s R)
    (s : ℕ → n_s → R) :
    causalDisturbanceFeedback p P s = fun k ↦ p k + ∑ j ∈ Finset.range k, P k j *ᵥ s j := rfl

@[simp, grind =] lemma causalDisturbanceFeedback_apply (p : ℕ → n_u → R)
    (P : ℕ → ℕ → Matrix n_u n_s R) (s : ℕ → n_s → R) (k : ℕ) :
    causalDisturbanceFeedback p P s k = p k + ∑ j ∈ Finset.range k, P k j *ᵥ s j := rfl

/-- At step `0`, causal affine disturbance feedback reduces to the open-loop term `p 0`. -/
lemma causalDisturbanceFeedback_zero (p : ℕ → n_u → R) (P : ℕ → ℕ → Matrix n_u n_s R)
    (s : ℕ → n_s → R) : causalDisturbanceFeedback p P s 0 = p 0 := by
  simp [causalDisturbanceFeedback_apply]

/-- **Strict causality** of `Matrix.causalDisturbanceFeedback`: step `k` depends only on `s j`
for `j < k`. -/
theorem causalDisturbanceFeedback_congr {p : ℕ → n_u → R} {P : ℕ → ℕ → Matrix n_u n_s R}
    {s₁ s₂ : ℕ → n_s → R} {k : ℕ} (hs : ∀ j < k, s₁ j = s₂ j) :
    causalDisturbanceFeedback p P s₁ k = causalDisturbanceFeedback p P s₂ k := by
  simp only [causalDisturbanceFeedback_apply]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hs j (Finset.mem_range.mp hj)]

end CausalDisturbanceFeedbackDef

section SensitivityAndNominalSemiring
variable {R n_x n_u n_w n_s : Type*} [Semiring R] [Fintype n_x] [Fintype n_u] [Fintype n_w]

/-- Nominal state trajectory $x^{\mathrm{nom}}_{k+1} = A x^{\mathrm{nom}}_k + B p_k + E y_k$. -/
def nominalDisturbanceTraj (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (E : Matrix n_x n_w R)
    (x₀ : n_x → R) (p : ℕ → n_u → R) (y : ℕ → n_w → R) : ℕ → n_x → R
  | 0 => x₀
  | k + 1 => A *ᵥ nominalDisturbanceTraj A B E x₀ p y k + B *ᵥ p k + E *ᵥ y k

/-- Structural `Nat.rec` characterization of `Matrix.nominalDisturbanceTraj`. -/
theorem nominalDisturbanceTraj_def (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (E : Matrix n_x n_w R) (x₀ : n_x → R) (p : ℕ → n_u → R) (y : ℕ → n_w → R) :
    nominalDisturbanceTraj A B E x₀ p y =
      Nat.rec x₀ (fun k xk ↦ A *ᵥ xk + B *ᵥ p k + E *ᵥ y k) := by
  funext k; induction k with | zero => rfl | succ k ih => simp only [nominalDisturbanceTraj, ih]

@[simp, grind =] lemma nominalDisturbanceTraj_zero (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (E : Matrix n_x n_w R) (x₀ : n_x → R) (p : ℕ → n_u → R) (y : ℕ → n_w → R) :
    nominalDisturbanceTraj A B E x₀ p y 0 = x₀ := rfl

@[simp, grind =] lemma nominalDisturbanceTraj_succ (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (E : Matrix n_x n_w R) (x₀ : n_x → R) (p : ℕ → n_u → R) (y : ℕ → n_w → R) (k : ℕ) :
    nominalDisturbanceTraj A B E x₀ p y (k + 1) =
      A *ᵥ nominalDisturbanceTraj A B E x₀ p y k + B *ᵥ p k + E *ᵥ y k := rfl

/-- `Matrix.nominalDisturbanceTraj` coincides with `Matrix.disturbanceTrajectory` on `(p, y)`. -/
theorem nominalDisturbanceTraj_eq_disturbanceTrajectory (A : Matrix n_x n_x R)
    (B : Matrix n_x n_u R) (E : Matrix n_x n_w R) (x₀ : n_x → R) (p : ℕ → n_u → R)
    (y : ℕ → n_w → R) :
    nominalDisturbanceTraj A B E x₀ p y = disturbanceTrajectory A B E x₀ p y := by
  funext k; induction k with | zero => rfl | succ k ih => simp [ih]

/-- Recursive disturbance sensitivity matrices $\Phi_{k, j} \in M_{n_x \times n_s}(R)$:
$\Phi_{0, j} = 0$, $\Phi_{k+1, k} = E Y_k$, $\Phi_{k+1, j} = A \Phi_{k, j} + B P_{k, j}$ for
$j < k$, and $0$ for $j > k$. -/
def disturbanceSensitivityMatrix (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (E : Matrix n_x n_w R) (P : ℕ → ℕ → Matrix n_u n_s R) (Y : ℕ → Matrix n_w n_s R) :
    ℕ → ℕ → Matrix n_x n_s R
  | 0, _ => 0
  | k + 1, j =>
    if j = k then E * Y k
    else if j < k then A * disturbanceSensitivityMatrix A B E P Y k j + B * P k j
    else 0

/-- Structural `Nat.rec` characterization of `Matrix.disturbanceSensitivityMatrix`. -/
theorem disturbanceSensitivityMatrix_def (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (E : Matrix n_x n_w R) (P : ℕ → ℕ → Matrix n_u n_s R) (Y : ℕ → Matrix n_w n_s R) :
    disturbanceSensitivityMatrix A B E P Y =
      Nat.rec (fun _ ↦ 0)
        (fun k Φk j ↦ if j = k then E * Y k else if j < k then A * Φk j + B * P k j else 0) := by
  funext k j; induction k generalizing j with
  | zero => rfl
  | succ k ih => simp only [disturbanceSensitivityMatrix, ih]

@[simp, grind =] lemma disturbanceSensitivityMatrix_zero (A : Matrix n_x n_x R)
    (B : Matrix n_x n_u R) (E : Matrix n_x n_w R) (P : ℕ → ℕ → Matrix n_u n_s R)
    (Y : ℕ → Matrix n_w n_s R) (j : ℕ) :
    disturbanceSensitivityMatrix A B E P Y 0 j = 0 := rfl

@[simp, grind =] lemma disturbanceSensitivityMatrix_succ_self (A : Matrix n_x n_x R)
    (B : Matrix n_x n_u R) (E : Matrix n_x n_w R) (P : ℕ → ℕ → Matrix n_u n_s R)
    (Y : ℕ → Matrix n_w n_s R) (k : ℕ) :
    disturbanceSensitivityMatrix A B E P Y (k + 1) k = E * Y k := by
  simp [disturbanceSensitivityMatrix]

/-- Strictly causal sensitivity recurrence for `j < k`:
$\Phi_{k+1, j} = A \Phi_{k, j} + B P_{k, j}$. -/
theorem disturbanceSensitivityMatrix_succ_of_lt (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (E : Matrix n_x n_w R) (P : ℕ → ℕ → Matrix n_u n_s R) (Y : ℕ → Matrix n_w n_s R)
    {k j : ℕ} (hjk : j < k) :
    disturbanceSensitivityMatrix A B E P Y (k + 1) j =
      A * disturbanceSensitivityMatrix A B E P Y k j + B * P k j := by
  simp [disturbanceSensitivityMatrix, hjk.ne, hjk]

/-- Vanishing of `Matrix.disturbanceSensitivityMatrix` for non-causal indices `k ≤ j`. -/
theorem disturbanceSensitivityMatrix_eq_zero_of_le (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (E : Matrix n_x n_w R) (P : ℕ → ℕ → Matrix n_u n_s R) (Y : ℕ → Matrix n_w n_s R)
    {k j : ℕ} (hkj : k ≤ j) :
    disturbanceSensitivityMatrix A B E P Y k j = 0 := by
  cases k with
  | zero => rfl
  | succ k => simp [disturbanceSensitivityMatrix, show j ≠ k by omega, show ¬ j < k by omega]

/-- Closed-loop feedforward offsets $p^{\mathrm{cl}}_k = K x^{\mathrm{cl,nom}}_k + b_k$ for affine
state feedback $u_k = K x_k + b_k$ under nominal disturbances `y`. -/
def closedLoopFeedbackOffset (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (E : Matrix n_x n_w R)
    (K : Matrix n_u n_x R) (b : ℕ → n_u → R) (x₀ : n_x → R) (y : ℕ → n_w → R) (k : ℕ) :
    n_u → R :=
  K *ᵥ disturbanceTrajectory (A + B * K) B E x₀ b y k + b k

/-- Function-level definitional identity for `Matrix.closedLoopFeedbackOffset`. -/
theorem closedLoopFeedbackOffset_def (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (E : Matrix n_x n_w R) (K : Matrix n_u n_x R) (b : ℕ → n_u → R) (x₀ : n_x → R)
    (y : ℕ → n_w → R) :
    closedLoopFeedbackOffset A B E K b x₀ y =
      fun k ↦ K *ᵥ disturbanceTrajectory (A + B * K) B E x₀ b y k + b k := rfl

@[simp, grind =] lemma closedLoopFeedbackOffset_apply (A : Matrix n_x n_x R)
    (B : Matrix n_x n_u R) (E : Matrix n_x n_w R) (K : Matrix n_u n_x R) (b : ℕ → n_u → R)
    (x₀ : n_x → R) (y : ℕ → n_w → R) (k : ℕ) :
    closedLoopFeedbackOffset A B E K b x₀ y k =
      K *ᵥ disturbanceTrajectory (A + B * K) B E x₀ b y k + b k := rfl

/-- Closed-loop causal disturbance-feedback gains
$P^{\mathrm{cl}}_{k, j} = K \Phi^{\mathrm{cl}}_{k, j}$ for $u_k = K x_k + b_k$. -/
def closedLoopFeedbackGain (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (E : Matrix n_x n_w R)
    (K : Matrix n_u n_x R) (Y : ℕ → Matrix n_w n_s R) (k j : ℕ) : Matrix n_u n_s R :=
  K * disturbanceSensitivityMatrix (A + B * K) B E (fun _ _ ↦ 0) Y k j

/-- Function-level definitional identity for `Matrix.closedLoopFeedbackGain`. -/
theorem closedLoopFeedbackGain_def (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (E : Matrix n_x n_w R) (K : Matrix n_u n_x R) (Y : ℕ → Matrix n_w n_s R) :
    closedLoopFeedbackGain A B E K Y =
      fun k j ↦ K * disturbanceSensitivityMatrix (A + B * K) B E (fun _ _ ↦ 0) Y k j := rfl

@[simp, grind =] lemma closedLoopFeedbackGain_apply (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (E : Matrix n_x n_w R) (K : Matrix n_u n_x R) (Y : ℕ → Matrix n_w n_s R) (k j : ℕ) :
    closedLoopFeedbackGain A B E K Y k j =
      K * disturbanceSensitivityMatrix (A + B * K) B E (fun _ _ ↦ 0) Y k j := rfl

end SensitivityAndNominalSemiring

section CausalDisturbanceFeedbackCommSemiring
variable {R n_x n_u n_w n_s : Type*} [CommSemiring R]
  [Fintype n_x] [Fintype n_u] [Fintype n_w] [Fintype n_s]

/-- **Explicit state unwinding under causal affine disturbance feedback**: for $w_j = Y_j s_j + y_j$
and $u_k = p_k + \sum_{j < k} P_{k, j} s_j$,
$x_k(s) = x^{\mathrm{nom}}_k + \sum_{j=0}^{k-1} \Phi_{k, j} s_j$. -/
theorem disturbanceTrajectory_causalDisturbanceFeedback_eq
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (E : Matrix n_x n_w R)
    (x₀ : n_x → R) (p : ℕ → n_u → R) (P : ℕ → ℕ → Matrix n_u n_s R)
    (Y : ℕ → Matrix n_w n_s R) (y : ℕ → n_w → R) (s : ℕ → n_s → R) (k : ℕ) :
    disturbanceTrajectory A B E x₀ (causalDisturbanceFeedback p P s)
        (fun j ↦ Y j *ᵥ s j + y j) k =
      nominalDisturbanceTraj A B E x₀ p y k +
        ∑ j ∈ Finset.range k, disturbanceSensitivityMatrix A B E P Y k j *ᵥ s j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [disturbanceTrajectory_succ, ih, causalDisturbanceFeedback_apply,
      nominalDisturbanceTraj_succ, Finset.sum_range_succ,
      disturbanceSensitivityMatrix_succ_self, mulVec_add, mulVec_add, mulVec_add,
      mulVec_finset_sum, mulVec_finset_sum, mulVec_mulVec]
    have hsum :
        ∑ j ∈ Finset.range k, disturbanceSensitivityMatrix A B E P Y (k + 1) j *ᵥ s j =
          (∑ j ∈ Finset.range k, A *ᵥ (disturbanceSensitivityMatrix A B E P Y k j *ᵥ s j)) +
            ∑ j ∈ Finset.range k, B *ᵥ (P k j *ᵥ s j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [disturbanceSensitivityMatrix_succ_of_lt A B E P Y (Finset.mem_range.mp hj),
        add_mulVec, mulVec_mulVec, mulVec_mulVec]
    rw [hsum]; ac_rfl

/-- **Goulart–Kerrigan–Maciejowski closed-loop control identity**: along the closed-loop trajectory
under $u_k = K x_k + b_k$, the applied feedback equals the causal affine disturbance-feedback
policy `(closedLoopFeedbackOffset, closedLoopFeedbackGain)`. -/
theorem closedLoopStateFeedback_eq_causalDisturbanceFeedback
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (E : Matrix n_x n_w R)
    (K : Matrix n_u n_x R) (b : ℕ → n_u → R) (x₀ : n_x → R)
    (Y : ℕ → Matrix n_w n_s R) (y : ℕ → n_w → R) (s : ℕ → n_s → R) (k : ℕ) :
    K *ᵥ disturbanceTrajectory (A + B * K) B E x₀ b (fun j ↦ Y j *ᵥ s j + y j) k + b k =
      causalDisturbanceFeedback
        (closedLoopFeedbackOffset A B E K b x₀ y)
        (closedLoopFeedbackGain A B E K Y) s k := by
  have hzero : causalDisturbanceFeedback b (fun _ _ ↦ (0 : Matrix n_u n_s R)) s = b := by
    funext j; simp [causalDisturbanceFeedback_apply]
  have hunwind :=
    disturbanceTrajectory_causalDisturbanceFeedback_eq (A + B * K) B E x₀ b (fun _ _ ↦ 0) Y y s k
  rw [hzero, nominalDisturbanceTraj_eq_disturbanceTrajectory] at hunwind
  rw [hunwind, mulVec_add, mulVec_finset_sum, causalDisturbanceFeedback_apply,
    closedLoopFeedbackOffset_apply]
  have hsum :
      ∑ j ∈ Finset.range k, closedLoopFeedbackGain A B E K Y k j *ᵥ s j =
        ∑ j ∈ Finset.range k,
          K *ᵥ (disturbanceSensitivityMatrix (A + B * K) B E (fun _ _ ↦ 0) Y k j *ᵥ s j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [closedLoopFeedbackGain_apply, mulVec_mulVec]
  rw [hsum]; ac_rfl

/-- **Goulart–Kerrigan–Maciejowski closed-loop state equivalence**: driving $(A, B, E)$ with
`(closedLoopFeedbackOffset, closedLoopFeedbackGain)` reproduces the closed-loop trajectory under
affine state feedback $u_k = K x_k + b_k$. -/
theorem disturbanceTrajectory_closedLoopFeedback_eq
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (E : Matrix n_x n_w R)
    (K : Matrix n_u n_x R) (b : ℕ → n_u → R) (x₀ : n_x → R)
    (Y : ℕ → Matrix n_w n_s R) (y : ℕ → n_w → R) (s : ℕ → n_s → R) (k : ℕ) :
    disturbanceTrajectory A B E x₀
        (causalDisturbanceFeedback
          (closedLoopFeedbackOffset A B E K b x₀ y)
          (closedLoopFeedbackGain A B E K Y) s)
        (fun j ↦ Y j *ᵥ s j + y j) k =
      disturbanceTrajectory (A + B * K) B E x₀ b (fun j ↦ Y j *ᵥ s j + y j) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [disturbanceTrajectory_succ, ih, disturbanceTrajectory_succ,
      ← closedLoopStateFeedback_eq_causalDisturbanceFeedback A B E K b x₀ Y y s k,
      add_mulVec, mulVec_add, mulVec_mulVec]
    ac_rfl

end CausalDisturbanceFeedbackCommSemiring

end Matrix
