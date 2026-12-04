module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Dihedral Corner Reflections, Corner Collision Sequences, and Improper Flight Bounds

This module formalizes dihedral reflection continuations at corner wedges of planar billiard tables,
the $\gamma = \pi / n$ flow-continuation uniqueness characterization, cross-section exit branches,
uniform length bounds on immediate corner collision sequences, and improper collision and
first-order sector count bounds under a bounded free-flight horizon:

- Unfolded and folded dihedral reflection angles (`Dynamics.unfoldedCornerAngle`,
  `Dynamics.leftReflectedAngle`), terminal reflection counts (`Dynamics.leftBounceCount`,
  `Dynamics.rightBounceCount`), terminal continuation set `Dynamics.flowContinuations`, and the
  uniqueness characterization `Dynamics.uniqueFlowContinuation_iff_exists_nat_eq_pi_div`.
- Cross-section corner exit branches `Dynamics.leftMapBranch` and `Dynamics.rightMapBranch` and
  branch distinctness `Dynamics.mapBranches_ne_of_distinct_walls`.
- Immediate corner collision sequences `Dynamics.IsInCornerSequence`, grazing termination
  `Dynamics.IsImmediateGrazingCollision`, and uniform bounce bounds
  `Dynamics.le_floor_pi_div_of_isInCornerSequence`.
- Total free flight time `Dynamics.totalFlightTime`, bounded improper collision flight mixin
  `Dynamics.IsBoundedImproperFlight`, improper collision count bound
  `Dynamics.improperCount_le_floor_div`, and first-order sector count bound
  `Dynamics.sectorCount_cast_le_two_mul_div_add_one`.

## Main declarations

- `Dynamics.unfoldedCornerAngle`, `Dynamics.leftReflectedAngle`, `Dynamics.leftBounceCount`,
  `Dynamics.rightBounceCount`, `Dynamics.leftFlowContinuationAngle`,
  `Dynamics.rightFlowContinuationAngle`, `Dynamics.IsTerminalFlowContinuation`,
  `Dynamics.flowContinuations`, `Dynamics.HasUniqueFlowContinuation`,
  `Dynamics.forall_existsUnique_mem_flowContinuations_iff`,
  `Dynamics.uniqueFlowContinuation_iff_exists_nat_eq_pi_div`: dihedral corner reflection branches
  and the $\gamma = \pi / n$ flow-continuation uniqueness equivalence.
- `Dynamics.leftExitWall`, `Dynamics.rightExitWall`, `Dynamics.leftExitNormalAngle`,
  `Dynamics.rightExitNormalAngle`, `Dynamics.leftMapBranch`, `Dynamics.rightMapBranch`,
  `Dynamics.mapBranches_ne_of_distinct_walls`: cross-section exit branches and distinctness for
  $w_- \ne w_+$.
- `Dynamics.IsInCornerSequence`, `Dynamics.IsImmediateGrazingCollision`,
  `Dynamics.le_floor_pi_div_of_isInCornerSequence`,
  `Dynamics.not_isInCornerSequence_of_isImmediateGrazingCollision_of_le`: immediate corner sequence
  bounds and grazing termination.
- `Dynamics.totalFlightTime`, `Dynamics.IsBoundedImproperFlight`,
  `Dynamics.improperCount_mul_le_totalFlightTime`, `Dynamics.improperCount_cast_le_div`,
  `Dynamics.improperCount_le_floor_div`, `Dynamics.sectorCount_cast_le_two_mul_div_add_one`:
  improper collision count and first-order sector bounds under bounded free-flight horizon.
-/

@[expose] public section

namespace Dynamics

section DihedralCornerContinuations

/-- The unfolded ray angle $\theta_k = \theta_0 + k \gamma$ after $k$ consecutive reflections in a
corner of interior angle $\gamma$ starting from initial angle $\theta_0$. -/
def unfoldedCornerAngle (θ₀ γ : ℝ) (k : ℕ) : ℝ := θ₀ + (k : ℝ) * γ

/-- Definitional formula for `Dynamics.unfoldedCornerAngle`. -/
lemma unfoldedCornerAngle_def (θ₀ γ : ℝ) (k : ℕ) :
    unfoldedCornerAngle θ₀ γ k = θ₀ + (k : ℝ) * γ := rfl

/-- At step $k = 0$, `Dynamics.unfoldedCornerAngle` equals the initial angle $\theta_0$. -/
@[simp, grind =]
lemma unfoldedCornerAngle_zero (θ₀ γ : ℝ) : unfoldedCornerAngle θ₀ γ 0 = θ₀ := by
  simp [unfoldedCornerAngle]

/-- Each reflection in a corner collision sequence increments the unfolded ray angle by $\gamma$. -/
lemma unfoldedCornerAngle_succ (θ₀ γ : ℝ) (k : ℕ) :
    unfoldedCornerAngle θ₀ γ (k + 1) = unfoldedCornerAngle θ₀ γ k + γ := by
  rw [unfoldedCornerAngle, unfoldedCornerAngle, Nat.cast_add, Nat.cast_one]
  ring

/-- Folded ray direction angle in $\mathbb{R}$ after $k$ alternating reflections across the left
wall $\Gamma_-$ (angle $0$) and right wall $\Gamma_+$ (angle $\gamma$) starting from incoming
velocity direction $\theta - \pi$. -/
noncomputable def leftReflectedAngle (γ : ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  if Even k then θ + (k : ℝ) * γ - Real.pi else Real.pi - (θ + ((k : ℝ) - 1) * γ)

/-- Definitional parity-branched formula for `Dynamics.leftReflectedAngle`. -/
lemma leftReflectedAngle_def (γ : ℝ) (k : ℕ) (θ : ℝ) :
    leftReflectedAngle γ k θ =
      if Even k then θ + (k : ℝ) * γ - Real.pi else Real.pi - (θ + ((k : ℝ) - 1) * γ) := rfl

/-- At $k = 0$, `Dynamics.leftReflectedAngle` equals the incoming direction $\theta - \pi$. -/
@[simp, grind =]
lemma leftReflectedAngle_zero (γ θ : ℝ) : leftReflectedAngle γ 0 θ = θ - Real.pi := by
  simp [leftReflectedAngle]

/-- From an even bounce step, the next step reflects across the left wall $\Gamma_-$ at angle
$0$. -/
lemma leftReflectedAngle_succ_of_even (γ : ℝ) {k : ℕ} (hk : Even k) (θ : ℝ) :
    leftReflectedAngle γ (k + 1) θ = -leftReflectedAngle γ k θ := by
  have hodd : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
  simp only [leftReflectedAngle, hk, hodd, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  ring

/-- From an odd bounce step, the next step reflects across the right wall $\Gamma_+$ at angle
$\gamma$. -/
lemma leftReflectedAngle_succ_of_odd (γ : ℝ) {k : ℕ} (hk : ¬ Even k) (θ : ℝ) :
    leftReflectedAngle γ (k + 1) θ = 2 * γ - leftReflectedAngle γ k θ := by
  have heven : Even (k + 1) := by simpa [Nat.even_add_one] using hk
  simp only [leftReflectedAngle, hk, heven, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  ring

/-- Terminal reflection count $N_-(\gamma, \theta) = \lfloor (\pi - \theta) / \gamma \rfloor + 1$
along the left-wall-initiated dihedral sequence from interior ray angle $\theta$. -/
noncomputable def leftBounceCount (γ θ : ℝ) : ℕ := ⌊(Real.pi - θ) / γ⌋₊ + 1

/-- Definitional floor formula for `Dynamics.leftBounceCount`. -/
lemma leftBounceCount_def (γ θ : ℝ) : leftBounceCount γ θ = ⌊(Real.pi - θ) / γ⌋₊ + 1 := rfl

/-- Totalized value of `Dynamics.leftBounceCount` at $\gamma = 0$. -/
@[simp, grind =]
lemma leftBounceCount_zero (θ : ℝ) : leftBounceCount 0 θ = 1 := by simp [leftBounceCount]

/-- Terminal reflection count $N_+(\gamma, \theta) = N_-(\gamma, \gamma - \theta)$ along the
right-wall-initiated dihedral sequence from interior ray angle $\theta$. -/
noncomputable def rightBounceCount (γ θ : ℝ) : ℕ := leftBounceCount γ (γ - θ)

/-- Definitional reflection-symmetry formula for `Dynamics.rightBounceCount`. -/
lemma rightBounceCount_def (γ θ : ℝ) : rightBounceCount γ θ = leftBounceCount γ (γ - θ) := rfl

/-- Totalized value of `Dynamics.rightBounceCount` at $\gamma = 0$. -/
@[simp, grind =]
lemma rightBounceCount_zero (θ : ℝ) : rightBounceCount 0 θ = 1 := by simp [rightBounceCount]

/-- Terminal outgoing ray angle $\psi_-(\gamma, \theta) \in [0, \gamma]$ along the
left-wall-initiated dihedral reflection branch. -/
noncomputable def leftFlowContinuationAngle (γ θ : ℝ) : ℝ :=
  leftReflectedAngle γ (leftBounceCount γ θ) θ

/-- Definitional formula for `Dynamics.leftFlowContinuationAngle`. -/
lemma leftFlowContinuationAngle_def (γ θ : ℝ) :
    leftFlowContinuationAngle γ θ = leftReflectedAngle γ (leftBounceCount γ θ) θ := rfl

/-- Terminal outgoing ray angle $\psi_+(\gamma, \theta) = \gamma - \psi_-(\gamma, \gamma - \theta)$
along the right-wall-initiated dihedral reflection branch. -/
noncomputable def rightFlowContinuationAngle (γ θ : ℝ) : ℝ :=
  γ - leftFlowContinuationAngle γ (γ - θ)

/-- Definitional formula for `Dynamics.rightFlowContinuationAngle`. -/
lemma rightFlowContinuationAngle_def (γ θ : ℝ) :
    rightFlowContinuationAngle γ θ = γ - leftFlowContinuationAngle γ (γ - θ) := rfl

/-- An outgoing ray angle $\psi \in \mathbb{R}$ is a terminal corner continuation from incoming ray
angle $\theta$ at interior angle $\gamma$ if it arises at the first bounce count $k \ge 1$ whose
unfolded angle exceeds $\pi$ along either dihedral reflection sequence. -/
def IsTerminalFlowContinuation (γ θ ψ : ℝ) : Prop :=
  (∃ k : ℕ, 1 ≤ k ∧ unfoldedCornerAngle θ γ (k - 1) ≤ Real.pi ∧
    Real.pi < unfoldedCornerAngle θ γ k ∧ ψ = leftReflectedAngle γ k θ) ∨
  (∃ k : ℕ, 1 ≤ k ∧ unfoldedCornerAngle (γ - θ) γ (k - 1) ≤ Real.pi ∧
    Real.pi < unfoldedCornerAngle (γ - θ) γ k ∧ ψ = γ - leftReflectedAngle γ k (γ - θ))

/-- Unfolding characterization of `Dynamics.IsTerminalFlowContinuation`. -/
@[simp, grind =]
lemma isTerminalFlowContinuation_iff (γ θ ψ : ℝ) :
    IsTerminalFlowContinuation γ θ ψ ↔
      (∃ k : ℕ, 1 ≤ k ∧ unfoldedCornerAngle θ γ (k - 1) ≤ Real.pi ∧
        Real.pi < unfoldedCornerAngle θ γ k ∧ ψ = leftReflectedAngle γ k θ) ∨
      (∃ k : ℕ, 1 ≤ k ∧ unfoldedCornerAngle (γ - θ) γ (k - 1) ≤ Real.pi ∧
        Real.pi < unfoldedCornerAngle (γ - θ) γ k ∧ ψ = γ - leftReflectedAngle γ k (γ - θ)) :=
  Iff.rfl

/-- The set of dynamically terminating outgoing flow continuation angles at a corner of interior
angle $\gamma$ for incoming ray angle $\theta$. -/
def flowContinuations (γ θ : ℝ) : Set ℝ := {ψ : ℝ | IsTerminalFlowContinuation γ θ ψ}

/-- Definitional set formula for `Dynamics.flowContinuations`. -/
lemma flowContinuations_def (γ θ : ℝ) :
    flowContinuations γ θ = {ψ : ℝ | IsTerminalFlowContinuation γ θ ψ} := rfl

/-- Membership characterization for `Dynamics.flowContinuations`. -/
@[simp, grind =]
lemma mem_flowContinuations_iff (γ θ ψ : ℝ) :
    ψ ∈ flowContinuations γ θ ↔ IsTerminalFlowContinuation γ θ ψ := Iff.rfl

/-- For $\gamma > 0$ and $\theta \le \pi$, $k = N_-(\gamma, \theta)$ is the unique bounce count
$k \ge 1$ at which the unfolded corner angle crosses $\pi$. -/
lemma terminalBounce_iff_eq_leftBounceCount {γ θ : ℝ} (hγ : 0 < γ) (hθ : θ ≤ Real.pi) (k : ℕ) :
    (1 ≤ k ∧ unfoldedCornerAngle θ γ (k - 1) ≤ Real.pi ∧ Real.pi < unfoldedCornerAngle θ γ k) ↔
      k = leftBounceCount γ θ := by
  have hnonneg : 0 ≤ (Real.pi - θ) / γ := div_nonneg (sub_nonneg.mpr hθ) hγ.le
  constructor
  · rintro ⟨hk1, hle, hlt⟩
    rw [unfoldedCornerAngle] at hle hlt
    have h1 : ((k - 1 : ℕ) : ℝ) ≤ (Real.pi - θ) / γ := (le_div_iff₀ hγ).mpr (by linarith)
    have h2 : (Real.pi - θ) / γ < ((k - 1 : ℕ) : ℝ) + 1 := by
      have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk1
      rw [hk_cast, div_lt_iff₀ hγ]
      linarith
    have hfl : ⌊(Real.pi - θ) / γ⌋₊ = k - 1 := (Nat.floor_eq_iff hnonneg).mpr ⟨h1, h2⟩
    rw [leftBounceCount, hfl, Nat.sub_add_cancel hk1]
  · rintro rfl
    refine ⟨Nat.succ_le_succ (Nat.zero_le _), ?_, ?_⟩
    · rw [leftBounceCount, Nat.add_sub_cancel, unfoldedCornerAngle]
      linarith [(le_div_iff₀ hγ).mp (Nat.floor_le hnonneg)]
    · rw [leftBounceCount, unfoldedCornerAngle, Nat.cast_add, Nat.cast_one]
      linarith [(div_lt_iff₀ hγ).mp (Nat.lt_floor_add_one ((Real.pi - θ) / γ))]

/-- At a zero-angle cusp ($\gamma = 0$), unfolded angles never advance, so the set of terminal flow
continuations is empty. -/
@[simp, grind =]
lemma flowContinuations_zero (θ : ℝ) : flowContinuations 0 θ = ∅ := by
  ext ψ
  simp only [flowContinuations, IsTerminalFlowContinuation, unfoldedCornerAngle,
    mul_zero, add_zero, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
  rintro (⟨_, _, hle, hlt, _⟩ | ⟨_, _, hle, hlt, _⟩) <;> linarith

/-- For a non-cusp corner $\gamma \in (0, \pi]$ and interior incoming ray $\theta \in (0, \gamma)$,
the terminal continuation set equals the pair of left and right outgoing continuation angles. -/
theorem flowContinuations_eq_pair {γ θ : ℝ} (hγ0 : 0 < γ) (hγpi : γ ≤ Real.pi)
    (hθ0 : 0 < θ) (hθγ : θ < γ) :
    flowContinuations γ θ = {leftFlowContinuationAngle γ θ, rightFlowContinuationAngle γ θ} := by
  ext ψ
  simp only [flowContinuations, IsTerminalFlowContinuation, Set.mem_ofPred,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  have hθpi : θ ≤ Real.pi := hθγ.le.trans hγpi
  have hγθpi : γ - θ ≤ Real.pi := by linarith
  constructor
  · rintro (⟨k, hk1, hle, hlt, rfl⟩ | ⟨k, hk1, hle, hlt, rfl⟩)
    · exact Or.inl
        (by rw [(terminalBounce_iff_eq_leftBounceCount hγ0 hθpi k).mp ⟨hk1, hle, hlt⟩]; rfl)
    · exact Or.inr
        (by rw [(terminalBounce_iff_eq_leftBounceCount hγ0 hγθpi k).mp ⟨hk1, hle, hlt⟩]; rfl)
  · rintro (rfl | rfl)
    · obtain ⟨hk1, hle, hlt⟩ :=
        (terminalBounce_iff_eq_leftBounceCount hγ0 hθpi (leftBounceCount γ θ)).mpr rfl
      exact Or.inl ⟨leftBounceCount γ θ, hk1, hle, hlt, rfl⟩
    · obtain ⟨hk1, hle, hlt⟩ :=
        (terminalBounce_iff_eq_leftBounceCount hγ0 hγθpi (leftBounceCount γ (γ - θ))).mpr rfl
      exact Or.inr ⟨leftBounceCount γ (γ - θ), hk1, hle, hlt, rfl⟩

/-- At any non-cusp corner $\gamma \in (0, \pi]$, every interior incoming ray
$\theta \in (0, \gamma)$ admits at most $2$ terminal flow continuation branches. -/
theorem card_flowContinuations_le_two {γ θ : ℝ} (hγ0 : 0 < γ) (hγpi : γ ≤ Real.pi)
    (hθ0 : 0 < θ) (hθγ : θ < γ) : (flowContinuations γ θ).ncard ≤ 2 := by
  rw [flowContinuations_eq_pair hγ0 hγpi hθ0 hθγ]
  exact (Set.ncard_insert_le _ _).trans (by simp)

/-- For $\gamma > 0$ and $\theta \le \pi$, the left terminal outgoing angle lies in
$[0, \gamma]$. -/
lemma leftFlowContinuationAngle_mem_Icc {γ θ : ℝ} (hγ0 : 0 < γ) (hθpi : θ ≤ Real.pi) :
    leftFlowContinuationAngle γ θ ∈ Set.Icc 0 γ := by
  obtain ⟨hk1, hle, hlt⟩ :=
    (terminalBounce_iff_eq_leftBounceCount hγ0 hθpi (leftBounceCount γ θ)).mpr rfl
  rw [unfoldedCornerAngle] at hle hlt
  have hk_cast : ((leftBounceCount γ θ - 1 : ℕ) : ℝ) + 1 = (leftBounceCount γ θ : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hk1
  rw [leftFlowContinuationAngle, leftReflectedAngle]
  split_ifs <;> exact ⟨by nlinarith, by nlinarith⟩

/-- For $\gamma > 0$ and $\gamma - \theta \le \pi$, the right terminal outgoing angle lies in
$[0, \gamma]$. -/
lemma rightFlowContinuationAngle_mem_Icc {γ θ : ℝ} (hγ0 : 0 < γ) (hγθpi : γ - θ ≤ Real.pi) :
    rightFlowContinuationAngle γ θ ∈ Set.Icc 0 γ := by
  have h := leftFlowContinuationAngle_mem_Icc hγ0 hγθpi
  rw [rightFlowContinuationAngle]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Non-vacuity witness for `Dynamics.IsTerminalFlowContinuation` at a right-angled corner
$\gamma = \pi / 2$. -/
lemma exists_isTerminalFlowContinuation :
    ∃ γ θ ψ : ℝ, 0 < γ ∧ γ ≤ Real.pi ∧ 0 < θ ∧ θ < γ ∧ IsTerminalFlowContinuation γ θ ψ := by
  refine ⟨Real.pi / 2, Real.pi / 4, leftFlowContinuationAngle (Real.pi / 2) (Real.pi / 4),
    by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_⟩
  rw [← mem_flowContinuations_iff, flowContinuations_eq_pair (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  exact Set.mem_insert _ _

/-- Non-tautology witness for `Dynamics.IsTerminalFlowContinuation` at a right-angled corner
$\gamma = \pi / 2$ for an exterior angle $\psi = -1 \notin [0, \gamma]$. -/
lemma exists_not_isTerminalFlowContinuation :
    ∃ γ θ ψ : ℝ, 0 < γ ∧ γ ≤ Real.pi ∧ 0 < θ ∧ θ < γ ∧ ¬ IsTerminalFlowContinuation γ θ ψ := by
  refine ⟨Real.pi / 2, Real.pi / 4, -1, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], by linarith [Real.pi_pos], fun h ↦ ?_⟩
  rw [← mem_flowContinuations_iff, flowContinuations_eq_pair (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h
  rcases h with hL | hR
  · linarith [(leftFlowContinuationAngle_mem_Icc (γ := Real.pi / 2) (θ := Real.pi / 4)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).1]
  · rw [Set.mem_singleton_iff] at hR
    linarith [(rightFlowContinuationAngle_mem_Icc (γ := Real.pi / 2) (θ := Real.pi / 4)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).1]

/-- Modulo $2\pi$ (`Real.Angle`), the left and right terminal outgoing angles for
$\gamma \in (0, \pi]$ and $\theta \in (0, \gamma)$ define the same planar direction if and only if
they are equal in $\mathbb{R}$. -/
lemma flowContinuationAngle_coe_angle_eq_iff {γ θ : ℝ} (hγ0 : 0 < γ) (hγpi : γ ≤ Real.pi)
    (hθ0 : 0 < θ) (hθγ : θ < γ) :
    (leftFlowContinuationAngle γ θ : Real.Angle) =
      (rightFlowContinuationAngle γ θ : Real.Angle) ↔
      leftFlowContinuationAngle γ θ = rightFlowContinuationAngle γ θ := by
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg _ h⟩
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  have hL := leftFlowContinuationAngle_mem_Icc hγ0 (hθγ.le.trans hγpi)
  have hR := rightFlowContinuationAngle_mem_Icc (θ := θ) hγ0 (by linarith)
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hklt | hkgt
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hklt
      nlinarith [Real.pi_pos, hL.1, hL.2, hR.1, hR.2]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkgt
      nlinarith [Real.pi_pos, hL.1, hL.2, hR.1, hR.2]
  subst hk0
  simp only [Int.cast_zero, mul_zero] at hk
  linarith

/-- A simple corner of interior angle $\gamma$ possesses a unique flow continuation if the left and
right terminal outgoing angles coincide for every interior incoming ray $\theta \in (0, \gamma)$. -/
def HasUniqueFlowContinuation (γ : ℝ) : Prop :=
  ∀ θ ∈ Set.Ioo 0 γ, leftFlowContinuationAngle γ θ = rightFlowContinuationAngle γ θ

/-- Unfolding characterization of `Dynamics.HasUniqueFlowContinuation`. -/
@[simp, grind =]
lemma hasUniqueFlowContinuation_iff (γ : ℝ) :
    HasUniqueFlowContinuation γ ↔
      ∀ θ ∈ Set.Ioo 0 γ, leftFlowContinuationAngle γ θ = rightFlowContinuationAngle γ θ := Iff.rfl

/-- For a non-cusp corner $\gamma \in (0, \pi]$, every interior ray $\theta \in (0, \gamma)$ admits
a unique terminal continuation angle in `Dynamics.flowContinuations` if and only if
`Dynamics.HasUniqueFlowContinuation` holds at $\gamma$. -/
theorem forall_existsUnique_mem_flowContinuations_iff {γ : ℝ} (hγ0 : 0 < γ) (hγpi : γ ≤ Real.pi) :
    (∀ θ ∈ Set.Ioo 0 γ, ∃! ψ, ψ ∈ flowContinuations γ θ) ↔ HasUniqueFlowContinuation γ := by
  refine ⟨fun h θ hθ ↦ ?_, fun h θ hθ ↦ ?_⟩
  · obtain ⟨ψ, _, huniq⟩ := h θ hθ
    have hpair := flowContinuations_eq_pair hγ0 hγpi hθ.1 hθ.2
    have hL : leftFlowContinuationAngle γ θ ∈ flowContinuations γ θ := by
      rw [hpair]; exact Set.mem_insert _ _
    have hR : rightFlowContinuationAngle γ θ ∈ flowContinuations γ θ := by
      rw [hpair]; exact Set.mem_insert_of_mem _ rfl
    exact (huniq _ hL).trans (huniq _ hR).symm
  · refine ⟨leftFlowContinuationAngle γ θ, ?_, fun ψ hψ ↦ ?_⟩
    · rw [flowContinuations_eq_pair hγ0 hγpi hθ.1 hθ.2]
      exact Set.mem_insert _ _
    · rw [flowContinuations_eq_pair hγ0 hγpi hθ.1 hθ.2, h θ hθ, Set.pair_eq_singleton,
        Set.mem_singleton_iff] at hψ
      exact hψ.trans (h θ hθ).symm

/-- At the sector bisector $\theta = \gamma / 2$, the left and right continuation angles coincide if
and only if $N_-(\gamma, \gamma / 2) \cdot \gamma = \pi$. -/
@[simp, grind =]
lemma leftFlowContinuationAngle_bisector_eq_right_iff (γ : ℝ) :
    leftFlowContinuationAngle γ (γ / 2) = rightFlowContinuationAngle γ (γ / 2) ↔
      (leftBounceCount γ (γ / 2) : ℝ) * γ = Real.pi := by
  have hsub : γ - γ / 2 = γ / 2 := by ring
  rw [rightFlowContinuationAngle, hsub]
  dsimp [leftFlowContinuationAngle, leftReflectedAngle]
  split_ifs <;> constructor <;> intro h <;> linarith

/-- At a corner of angle $\gamma = \pi / n$ ($n \ge 1$), every interior ray $\theta \in (0, \gamma)$
undergoes exactly $n$ dihedral reflections. -/
lemma leftBounceCount_pi_div_nat {n : ℕ} (hn1 : 1 ≤ n) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ : θ < Real.pi / (n : ℝ)) :
    leftBounceCount (Real.pi / (n : ℝ)) θ = n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hγ_pos : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos hn_pos
  have hθpi : θ ≤ Real.pi := hθ.le.trans (div_le_self Real.pi_pos.le (by exact_mod_cast hn1))
  symm
  rw [← terminalBounce_iff_eq_leftBounceCount hγ_pos hθpi n]
  refine ⟨hn1, ?_, ?_⟩
  · rw [unfoldedCornerAngle, Nat.cast_sub hn1]
    have hmul : (n : ℝ) * (Real.pi / (n : ℝ)) = Real.pi := mul_div_cancel₀ _ hn_pos.ne'
    nlinarith
  · rw [unfoldedCornerAngle, mul_div_cancel₀ _ hn_pos.ne']
    linarith

/-- For any positive corner angle $\gamma > 0$, the left and right continuation angles coincide
across all $\theta \in (0, \gamma)$ (`Dynamics.HasUniqueFlowContinuation`) if and only if
$\gamma = \pi / n$ for some natural number $n \ge 1$. -/
theorem uniqueFlowContinuation_iff_exists_nat_eq_pi_div {γ : ℝ} (hγ0 : 0 < γ) :
    HasUniqueFlowContinuation γ ↔ ∃ n : ℕ, 1 ≤ n ∧ γ = Real.pi / (n : ℝ) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hbis := h (γ / 2) ⟨half_pos hγ0, half_lt_self hγ0⟩
    rw [leftFlowContinuationAngle_bisector_eq_right_iff] at hbis
    refine ⟨leftBounceCount γ (γ / 2), Nat.succ_le_succ (Nat.zero_le _), ?_⟩
    have hn_pos : (0 : ℝ) < (leftBounceCount γ (γ / 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.succ_le_succ (Nat.zero_le _))
    rw [eq_div_iff hn_pos.ne', mul_comm]
    exact hbis
  · rintro ⟨n, hn1, rfl⟩ θ ⟨hθ0, hθγ⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hL := leftBounceCount_pi_div_nat hn1 hθ0 hθγ
    have hR := leftBounceCount_pi_div_nat hn1 (θ := Real.pi / (n : ℝ) - θ)
      (by linarith) (by linarith)
    rw [rightFlowContinuationAngle, leftFlowContinuationAngle, leftFlowContinuationAngle, hL, hR]
    dsimp [leftReflectedAngle]
    have hmul : (n : ℝ) * (Real.pi / (n : ℝ)) = Real.pi := mul_div_cancel₀ _ hn_pos.ne'
    split_ifs <;> nlinarith

/-- Non-vacuity witness: a right-angled corner $\gamma = \pi / 2 \in (0, \pi]$ possesses a unique
flow continuation. -/
lemma exists_hasUniqueFlowContinuation :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ Real.pi ∧ HasUniqueFlowContinuation γ := by
  refine ⟨Real.pi / 2, by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_⟩
  rw [uniqueFlowContinuation_iff_exists_nat_eq_pi_div (by linarith [Real.pi_pos])]
  exact ⟨2, by norm_num, by norm_num⟩

/-- Non-tautology witness: $\gamma = 2\pi / 3 \in (0, \pi]$ does not possess a unique flow
continuation. -/
lemma exists_not_hasUniqueFlowContinuation :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ Real.pi ∧ ¬ HasUniqueFlowContinuation γ := by
  refine ⟨2 * Real.pi / 3, by linarith [Real.pi_pos], by linarith [Real.pi_pos], fun h ↦ ?_⟩
  obtain ⟨n, hn1, heq⟩ :=
    (uniqueFlowContinuation_iff_exists_nat_eq_pi_div (by linarith [Real.pi_pos])).mp h
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [eq_div_iff hn_pos.ne'] at heq
  have hr : 2 * (n : ℝ) = 3 := mul_right_cancel₀ Real.pi_pos.ne' (by linarith)
  have hnat : 2 * n = 3 := by exact_mod_cast hr
  omega

/-- Parity-dependent exiting wall of the left-wall-initiated corner reflection branch (`wRight` when
$N_-(\gamma, \theta)$ is even, `wLeft` when odd). -/
noncomputable def leftExitWall {W : Type*} (wLeft wRight : W) (γ θ : ℝ) : W :=
  if Even (leftBounceCount γ θ) then wRight else wLeft

/-- Definitional parity-branched formula for `Dynamics.leftExitWall`. -/
lemma leftExitWall_def {W : Type*} (wLeft wRight : W) (γ θ : ℝ) :
    leftExitWall wLeft wRight γ θ = if Even (leftBounceCount γ θ) then wRight else wLeft := rfl

/-- When both wall labels coincide, `Dynamics.leftExitWall` returns that wall label. -/
@[simp, grind =]
lemma leftExitWall_self {W : Type*} (w : W) (γ θ : ℝ) : leftExitWall w w γ θ = w := by
  simp [leftExitWall]

/-- Parity-dependent exiting wall of the right-wall-initiated corner reflection branch (`wLeft` when
$N_+(\gamma, \theta)$ is even, `wRight` when odd). -/
noncomputable def rightExitWall {W : Type*} (wLeft wRight : W) (γ θ : ℝ) : W :=
  if Even (rightBounceCount γ θ) then wLeft else wRight

/-- Definitional parity-branched formula for `Dynamics.rightExitWall`. -/
lemma rightExitWall_def {W : Type*} (wLeft wRight : W) (γ θ : ℝ) :
    rightExitWall wLeft wRight γ θ = if Even (rightBounceCount γ θ) then wLeft else wRight := rfl

/-- When both wall labels coincide, `Dynamics.rightExitWall` returns that wall label. -/
@[simp, grind =]
lemma rightExitWall_self {W : Type*} (w : W) (γ θ : ℝ) : rightExitWall w w γ θ = w := by
  simp [rightExitWall]

/-- Outgoing cross-section normal angle $\varphi \in [-\pi/2, \pi/2]$ on the exiting wall of the
left-wall-initiated corner reflection branch. -/
noncomputable def leftExitNormalAngle (γ θ : ℝ) : ℝ :=
  if Even (leftBounceCount γ θ) then
    leftFlowContinuationAngle γ θ - γ + Real.pi / 2
  else
    leftFlowContinuationAngle γ θ - Real.pi / 2

/-- Definitional parity-branched formula for `Dynamics.leftExitNormalAngle`. -/
lemma leftExitNormalAngle_def (γ θ : ℝ) :
    leftExitNormalAngle γ θ =
      if Even (leftBounceCount γ θ) then
        leftFlowContinuationAngle γ θ - γ + Real.pi / 2
      else
        leftFlowContinuationAngle γ θ - Real.pi / 2 := rfl

/-- Outgoing cross-section normal angle $\varphi \in [-\pi/2, \pi/2]$ on the exiting wall of the
right-wall-initiated corner reflection branch. -/
noncomputable def rightExitNormalAngle (γ θ : ℝ) : ℝ :=
  if Even (rightBounceCount γ θ) then
    rightFlowContinuationAngle γ θ - Real.pi / 2
  else
    rightFlowContinuationAngle γ θ - γ + Real.pi / 2

/-- Definitional parity-branched formula for `Dynamics.rightExitNormalAngle`. -/
lemma rightExitNormalAngle_def (γ θ : ℝ) :
    rightExitNormalAngle γ θ =
      if Even (rightBounceCount γ θ) then
        rightFlowContinuationAngle γ θ - Real.pi / 2
      else
        rightFlowContinuationAngle γ θ - γ + Real.pi / 2 := rfl

/-- Cross-section corner exit branch `(exitingWall, outgoingNormalAngle)` of the left-wall-initiated
dihedral sequence. -/
noncomputable def leftMapBranch {W : Type*} (wLeft wRight : W) (γ θ : ℝ) : W × ℝ :=
  (leftExitWall wLeft wRight γ θ, leftExitNormalAngle γ θ)

/-- Definitional pair formula for `Dynamics.leftMapBranch`. -/
lemma leftMapBranch_def {W : Type*} (wLeft wRight : W) (γ θ : ℝ) :
    leftMapBranch wLeft wRight γ θ = (leftExitWall wLeft wRight γ θ, leftExitNormalAngle γ θ) := rfl

/-- Exiting wall coordinate of `Dynamics.leftMapBranch`. -/
@[simp, grind =]
lemma leftMapBranch_fst {W : Type*} (wLeft wRight : W) (γ θ : ℝ) :
    (leftMapBranch wLeft wRight γ θ).1 = leftExitWall wLeft wRight γ θ := rfl

/-- Outgoing normal angle coordinate of `Dynamics.leftMapBranch`. -/
@[simp, grind =]
lemma leftMapBranch_snd {W : Type*} (wLeft wRight : W) (γ θ : ℝ) :
    (leftMapBranch wLeft wRight γ θ).2 = leftExitNormalAngle γ θ := rfl

/-- Cross-section corner exit branch `(exitingWall, outgoingNormalAngle)` of the
right-wall-initiated dihedral sequence. -/
noncomputable def rightMapBranch {W : Type*} (wLeft wRight : W) (γ θ : ℝ) : W × ℝ :=
  (rightExitWall wLeft wRight γ θ, rightExitNormalAngle γ θ)

/-- Definitional pair formula for `Dynamics.rightMapBranch`. -/
lemma rightMapBranch_def {W : Type*} (wLeft wRight : W) (γ θ : ℝ) :
    rightMapBranch wLeft wRight γ θ =
      (rightExitWall wLeft wRight γ θ, rightExitNormalAngle γ θ) := rfl

/-- Exiting wall coordinate of `Dynamics.rightMapBranch`. -/
@[simp, grind =]
lemma rightMapBranch_fst {W : Type*} (wLeft wRight : W) (γ θ : ℝ) :
    (rightMapBranch wLeft wRight γ θ).1 = rightExitWall wLeft wRight γ θ := rfl

/-- Outgoing normal angle coordinate of `Dynamics.rightMapBranch`. -/
@[simp, grind =]
lemma rightMapBranch_snd {W : Type*} (wLeft wRight : W) (γ θ : ℝ) :
    (rightMapBranch wLeft wRight γ θ).2 = rightExitNormalAngle γ θ := rfl

/-- For $\gamma \in (0, \pi]$ and $\theta \le \pi$, the left-branch outgoing normal angle lies in
$[-\pi/2, \pi/2]$. -/
lemma leftExitNormalAngle_mem_Icc {γ θ : ℝ} (hγ0 : 0 < γ) (hγpi : γ ≤ Real.pi)
    (hθpi : θ ≤ Real.pi) : leftExitNormalAngle γ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  have h := leftFlowContinuationAngle_mem_Icc hγ0 hθpi
  rw [leftExitNormalAngle]
  split_ifs <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

/-- For $\gamma \in (0, \pi]$ and $\gamma - \theta \le \pi$, the right-branch outgoing normal angle
lies in $[-\pi/2, \pi/2]$. -/
lemma rightExitNormalAngle_mem_Icc {γ θ : ℝ} (hγ0 : 0 < γ) (hγpi : γ ≤ Real.pi)
    (hγθpi : γ - θ ≤ Real.pi) :
    rightExitNormalAngle γ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  have h := rightFlowContinuationAngle_mem_Icc hγ0 hγθpi
  rw [rightExitNormalAngle]
  split_ifs <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

/-- For $\gamma \in (0, \pi]$ and $\theta \in (0, \gamma)$, the left bounce count exceeds the right
bounce count by at most $1$. -/
lemma leftBounceCount_le_rightBounceCount_add_one {γ θ : ℝ} (hγ0 : 0 < γ) (hγpi : γ ≤ Real.pi)
    (hθ0 : 0 < θ) (hθγ : θ < γ) :
    leftBounceCount γ θ ≤ rightBounceCount γ θ + 1 := by
  have hθpi : θ ≤ Real.pi := hθγ.le.trans hγpi
  obtain ⟨_, _, hltR⟩ := (terminalBounce_iff_eq_leftBounceCount hγ0
    (show γ - θ ≤ Real.pi by linarith) (rightBounceCount γ θ)).mpr rfl
  obtain ⟨_, hleL, _⟩ :=
    (terminalBounce_iff_eq_leftBounceCount hγ0 hθpi (leftBounceCount γ θ)).mpr rfl
  rw [unfoldedCornerAngle] at hleL hltR
  by_contra hgt
  have hle_real : ((rightBounceCount γ θ : ℝ) + 1) * γ ≤
      ((leftBounceCount γ θ - 1 : ℕ) : ℝ) * γ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show rightBounceCount γ θ + 1 ≤
      leftBounceCount γ θ - 1 by omega)) hγ0.le
  linarith

/-- Symmetric upper bound bounding the right bounce count by the left bounce count plus $1$. -/
lemma rightBounceCount_le_leftBounceCount_add_one {γ θ : ℝ} (hγ0 : 0 < γ) (hγpi : γ ≤ Real.pi)
    (hθ0 : 0 < θ) (hθγ : θ < γ) :
    rightBounceCount γ θ ≤ leftBounceCount γ θ + 1 := by
  simpa [rightBounceCount] using
    leftBounceCount_le_rightBounceCount_add_one (γ := γ) (θ := γ - θ) hγ0 hγpi
      (by linarith) (by linarith)

/-- When the left and right bounce counts have opposite parity for $\theta \in (0, \gamma)$, the
terminal outgoing ray angles are distinct. -/
lemma leftFlowContinuationAngle_ne_right_of_parity_ne {γ θ : ℝ} (hγ0 : 0 < γ) (hγpi : γ ≤ Real.pi)
    (hθ0 : 0 < θ) (hθγ : θ < γ)
    (hpar : ¬ (Even (leftBounceCount γ θ) ↔ Even (rightBounceCount γ θ))) :
    leftFlowContinuationAngle γ θ ≠ rightFlowContinuationAngle γ θ := by
  intro heq
  have hLR := leftBounceCount_le_rightBounceCount_add_one hγ0 hγpi hθ0 hθγ
  have hRL := rightBounceCount_le_leftBounceCount_add_one hγ0 hγpi hθ0 hθγ
  have hne : leftBounceCount γ θ ≠ rightBounceCount γ θ := fun h ↦ hpar (by rw [h])
  have hcases : leftBounceCount γ θ = rightBounceCount γ θ + 1 ∨
      rightBounceCount γ θ = leftBounceCount γ θ + 1 := by omega
  rw [rightFlowContinuationAngle, leftFlowContinuationAngle, leftFlowContinuationAngle] at heq
  dsimp [leftReflectedAngle] at heq
  by_cases heL : Even (leftBounceCount γ θ)
  · have heR : ¬ Even (leftBounceCount γ (γ - θ)) := fun h ↦ hpar ⟨fun _ ↦ h, fun _ ↦ heL⟩
    simp only [heL, heR, ↓reduceIte] at heq
    rcases hcases with h1 | h2 <;> rw [rightBounceCount] at * <;>
      [rw [h1] at heq; rw [h2] at heq] <;> push_cast at heq <;> nlinarith
  · have heR : Even (leftBounceCount γ (γ - θ)) :=
      Classical.byContradiction fun h ↦
        hpar ⟨fun hc ↦ False.elim (heL hc), fun hc ↦ False.elim (h hc)⟩
    simp only [heL, heR, ↓reduceIte] at heq
    rcases hcases with h1 | h2 <;> rw [rightBounceCount] at * <;>
      [rw [h1] at heq; rw [h2] at heq] <;> push_cast at heq <;> nlinarith

/-- For distinct walls $w_- \ne w_+$ meeting at a corner of angle $\gamma \in (0, \pi]$ and any
interior incoming ray $\theta \in (0, \gamma)$, the two cross-section corner exit branches are
distinct, whether they exit from opposite walls (equal bounce parity, including all $\gamma = \pi/n$
corners) or from the same wall at distinct normal angles (opposite bounce parity). -/
theorem mapBranches_ne_of_distinct_walls {W : Type*} {wLeft wRight : W} (hw : wLeft ≠ wRight)
    {γ θ : ℝ} (hγ0 : 0 < γ) (hγpi : γ ≤ Real.pi) (hθ0 : 0 < θ) (hθγ : θ < γ) :
    leftMapBranch wLeft wRight γ θ ≠ rightMapBranch wLeft wRight γ θ := by
  intro heq
  have hfst := congrArg Prod.fst heq
  have hsnd := congrArg Prod.snd heq
  rw [leftMapBranch_fst, rightMapBranch_fst, leftExitWall, rightExitWall] at hfst
  rw [leftMapBranch_snd, rightMapBranch_snd, leftExitNormalAngle, rightExitNormalAngle] at hsnd
  by_cases heL : Even (leftBounceCount γ θ) <;> by_cases heR : Even (rightBounceCount γ θ)
  · simp only [heL, heR, ↓reduceIte] at hfst
    exact hw hfst.symm
  · simp only [heL, heR, ↓reduceIte] at hsnd
    exact leftFlowContinuationAngle_ne_right_of_parity_ne hγ0 hγpi hθ0 hθγ
      (fun h ↦ heR (h.mp heL)) (by linarith)
  · simp only [heL, heR, ↓reduceIte] at hsnd
    exact leftFlowContinuationAngle_ne_right_of_parity_ne hγ0 hγpi hθ0 hθγ
      (fun h ↦ heL (h.mpr heR)) (by linarith)
  · simp only [heL, heR, ↓reduceIte] at hfst
    exact hw hfst

/-- On any nontrivial wall-label type $W$, there exist distinct walls whose cross-section corner
exit branches at $\gamma = \pi / 2$, $\theta = \pi / 4$ are distinct even though the flow
continuation angle is unique. -/
lemma exists_nontrivial_mapBranches_ne (W : Type*) [Nontrivial W] :
    ∃ wLeft wRight : W, wLeft ≠ wRight ∧
      leftMapBranch wLeft wRight (Real.pi / 2) (Real.pi / 4) ≠
        rightMapBranch wLeft wRight (Real.pi / 2) (Real.pi / 4) := by
  obtain ⟨wLeft, wRight, hw⟩ := exists_pair_ne W
  exact ⟨wLeft, wRight, hw, mapBranches_ne_of_distinct_walls hw (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])⟩

/-- Step $k \in \mathbb{N}$ belongs to the immediate corner collision sequence at a corner of angle
$\gamma$ from initial angle $\theta_0 \in (0, \gamma)$ if $\theta_0 + k \gamma < \pi$. -/
def IsInCornerSequence (θ₀ γ : ℝ) (k : ℕ) : Prop :=
  0 < θ₀ ∧ θ₀ < γ ∧ unfoldedCornerAngle θ₀ γ k < Real.pi

/-- Characterization of `Dynamics.IsInCornerSequence`. -/
@[simp, grind =]
lemma isInCornerSequence_iff (θ₀ γ : ℝ) (k : ℕ) :
    IsInCornerSequence θ₀ γ k ↔ 0 < θ₀ ∧ θ₀ < γ ∧ unfoldedCornerAngle θ₀ γ k < Real.pi := Iff.rfl

/-- Step $k \in \mathbb{N}$ is an immediate grazing collision at a corner of angle $\gamma$ from
initial angle $\theta_0 \in (0, \gamma)$ if $\theta_0 + k \gamma = \pi$. -/
def IsImmediateGrazingCollision (θ₀ γ : ℝ) (k : ℕ) : Prop :=
  0 < θ₀ ∧ θ₀ < γ ∧ unfoldedCornerAngle θ₀ γ k = Real.pi

/-- Characterization of `Dynamics.IsImmediateGrazingCollision`. -/
@[simp, grind =]
lemma isImmediateGrazingCollision_iff (θ₀ γ : ℝ) (k : ℕ) :
    IsImmediateGrazingCollision θ₀ γ k ↔
      0 < θ₀ ∧ θ₀ < γ ∧ unfoldedCornerAngle θ₀ γ k = Real.pi := Iff.rfl

/-- If step $k$ belongs to the corner sequence at angle $\gamma > 0$, then $k < \pi / \gamma$. -/
lemma lt_pi_div_of_isInCornerSequence {θ₀ γ : ℝ} {k : ℕ} (hγ : 0 < γ)
    (hk : IsInCornerSequence θ₀ γ k) : (k : ℝ) < Real.pi / γ := by
  rcases hk with ⟨hθ0, _, hlt⟩
  rw [unfoldedCornerAngle] at hlt
  rw [lt_div_iff₀ hγ]
  linarith

/-- If step $k$ belongs to the corner collision sequence at angle $\gamma > 0$, then
$k \le \lfloor \pi / \gamma \rfloor$. -/
theorem le_floor_pi_div_of_isInCornerSequence {θ₀ γ : ℝ} {k : ℕ} (hγ : 0 < γ)
    (hk : IsInCornerSequence θ₀ γ k) : k ≤ ⌊Real.pi / γ⌋₊ :=
  Nat.le_floor (lt_pi_div_of_isInCornerSequence hγ hk).le

/-- When all corners have interior angle $\gamma \ge \gamma_{\min} > 0$, the number of consecutive
immediate collisions up to step $k$ in a corner sequence is uniformly bounded above by
$\lfloor \pi / \gamma_{\min} \rfloor + 1$. -/
theorem add_one_le_floor_pi_div_add_one_of_isInCornerSequence {θ₀ γ γMin : ℝ} {k : ℕ}
    (hγMin : 0 < γMin) (hle : γMin ≤ γ) (hk : IsInCornerSequence θ₀ γ k) :
    k + 1 ≤ ⌊Real.pi / γMin⌋₊ + 1 := by
  have hγ : 0 < γ := lt_of_lt_of_le hγMin hle
  have hk_lt : (k : ℝ) < Real.pi / γ := lt_pi_div_of_isInCornerSequence hγ hk
  have hdiv : Real.pi / γ ≤ Real.pi / γMin :=
    div_le_div_of_nonneg_left Real.pi_pos.le hγMin hle
  exact Nat.add_le_add_right (Nat.le_floor (hk_lt.le.trans hdiv)) 1

/-- An immediate grazing collision terminates the corner collision sequence: if step $k$ is an
immediate grazing collision ($\theta_0 + k \gamma = \pi$), then neither step $k$ nor any subsequent
step $m \ge k$ belongs to the corner sequence. -/
theorem not_isInCornerSequence_of_isImmediateGrazingCollision_of_le {θ₀ γ : ℝ} {k m : ℕ}
    (hgraz : IsImmediateGrazingCollision θ₀ γ k) (hkm : k ≤ m) :
    ¬ IsInCornerSequence θ₀ γ m := by
  rcases hgraz with ⟨hθ0, hθγ, heq⟩
  rintro ⟨_, _, hlt⟩
  rw [unfoldedCornerAngle] at heq hlt
  have hγ : 0 ≤ γ := (hθ0.trans hθγ).le
  have hmul : (k : ℝ) * γ ≤ (m : ℝ) * γ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkm) hγ
  linarith

/-- Non-vacuity witness for immediate corner collision sequences. -/
lemma exists_isInCornerSequence :
    ∃ (θ₀ γ : ℝ) (k : ℕ), 0 < γ ∧ γ ≤ Real.pi ∧ 1 ≤ k ∧ IsInCornerSequence θ₀ γ k := by
  refine ⟨Real.pi / 6, Real.pi / 3, 1, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    le_rfl, ?_⟩
  rw [isInCornerSequence_iff, unfoldedCornerAngle]
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    by push_cast; linarith [Real.pi_pos]⟩

/-- Non-tautology witness for immediate corner collision sequences with interior incoming ray
$0 < \theta_0 < \gamma \le \pi$. -/
lemma exists_not_isInCornerSequence :
    ∃ (θ₀ γ : ℝ) (k : ℕ), 0 < θ₀ ∧ θ₀ < γ ∧ γ ≤ Real.pi ∧ ¬ IsInCornerSequence θ₀ γ k := by
  refine ⟨Real.pi / 6, Real.pi / 3, 3, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], ?_⟩
  rw [isInCornerSequence_iff, unfoldedCornerAngle]
  rintro ⟨_, _, hlt⟩
  push_cast at hlt
  linarith [Real.pi_pos]

/-- Non-vacuity witness for immediate grazing collisions in a corner sequence. -/
lemma exists_isImmediateGrazingCollision :
    ∃ (θ₀ γ : ℝ) (k : ℕ), 0 < γ ∧ γ ≤ Real.pi ∧ 1 ≤ k ∧ IsImmediateGrazingCollision θ₀ γ k := by
  refine ⟨Real.pi / 3, 2 * Real.pi / 3, 1, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    le_rfl, ?_⟩
  rw [isImmediateGrazingCollision_iff, unfoldedCornerAngle]
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos], by push_cast; ring⟩

/-- Non-tautology witness for immediate grazing collisions with interior incoming ray
$0 < \theta_0 < \gamma \le \pi$. -/
lemma exists_not_isImmediateGrazingCollision :
    ∃ (θ₀ γ : ℝ) (k : ℕ), 0 < θ₀ ∧ θ₀ < γ ∧ γ ≤ Real.pi ∧ ¬ IsImmediateGrazingCollision θ₀ γ k := by
  refine ⟨Real.pi / 6, 2 * Real.pi / 3, 1, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], ?_⟩
  rw [isImmediateGrazingCollision_iff, unfoldedCornerAngle]
  rintro ⟨_, _, heq⟩
  push_cast at heq
  linarith [Real.pi_pos]

end DihedralCornerContinuations

section ImproperFlightBounds

/-- The total free flight time $\sum_{j=0}^{m-1} \tau(j)$ across $m \in \mathbb{N}$ consecutive
free-flight segments of a billiard trajectory. -/
def totalFlightTime (m : ℕ) (τ : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range m, τ j

/-- Definitional formula for `Dynamics.totalFlightTime`. -/
lemma totalFlightTime_def (m : ℕ) (τ : ℕ → ℝ) :
    totalFlightTime m τ = ∑ j ∈ Finset.range m, τ j := rfl

/-- The total free flight time across $0$ segments is $0$. -/
@[simp, grind =]
lemma totalFlightTime_zero (τ : ℕ → ℝ) : totalFlightTime 0 τ = 0 := by simp [totalFlightTime]

/-- Recurrence for `Dynamics.totalFlightTime` upon adding one free-flight segment. -/
@[simp, grind =]
lemma totalFlightTime_succ (m : ℕ) (τ : ℕ → ℝ) :
    totalFlightTime (m + 1) τ = totalFlightTime m τ + τ m := Finset.sum_range_succ τ m

/-- Bounded improper collision flight mixin on a count $m \in \mathbb{N}$ of intermediate improper
collisions and free-flight sequence $\tau : \mathbb{N} \to \mathbb{R}$ with minimum improper free
path $\tau_* > 0$ and horizon bound $\tau_{\max} > 0$: every intermediate flight time satisfies
$\tau_* \le \tau(j)$ for $0 \le j < m$, and $\sum_{j=0}^{m-1} \tau(j) \le \tau_{\max}$. -/
class IsBoundedImproperFlight (m : ℕ) (τ : ℕ → ℝ) (τStar τMax : ℝ) : Prop where
  /-- The minimum improper free path $\tau_*$ is strictly positive. -/
  tauStar_pos : 0 < τStar
  /-- The maximum horizon bound $\tau_{\max}$ is strictly positive. -/
  tauMax_pos : 0 < τMax
  /-- Each intermediate improper free-flight segment $j < m$ has length at least $\tau_*$. -/
  tauStar_le_flightTime : ∀ j < m, τStar ≤ τ j
  /-- The total free flight time across all $m$ segments is bounded above by $\tau_{\max}$. -/
  totalFlightTime_le : totalFlightTime m τ ≤ τMax

/-- Unfolding characterization of `Dynamics.IsBoundedImproperFlight`. -/
@[simp, grind =]
lemma isBoundedImproperFlight_iff (m : ℕ) (τ : ℕ → ℝ) (τStar τMax : ℝ) :
    IsBoundedImproperFlight m τ τStar τMax ↔
      0 < τStar ∧ 0 < τMax ∧
        (∀ j < m, τStar ≤ τ j) ∧ totalFlightTime m τ ≤ τMax :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- Whenever every intermediate flight time satisfies $\tau_* \le \tau(j)$ for $0 \le j < m$,
$m \cdot \tau_*$ is bounded above by the total flight time $\sum_{j=0}^{m-1} \tau(j)$. -/
lemma improperCount_mul_le_totalFlightTime {m : ℕ} {τ : ℕ → ℝ} {τStar : ℝ}
    (hτ : ∀ j < m, τStar ≤ τ j) :
    (m : ℝ) * τStar ≤ totalFlightTime m τ := by
  calc (m : ℝ) * τStar
      = ∑ _ ∈ Finset.range m, τStar := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range m, τ j :=
        Finset.sum_le_sum (fun _ hj ↦ hτ _ (Finset.mem_range.mp hj))
    _ = totalFlightTime m τ := rfl

/-- Under `Dynamics.IsBoundedImproperFlight`, $m \cdot \tau_* \le \tau_{\max}$. -/
theorem improperCount_mul_le_maxHorizon {m : ℕ} {τ : ℕ → ℝ} {τStar τMax : ℝ}
    (hF : IsBoundedImproperFlight m τ τStar τMax) : (m : ℝ) * τStar ≤ τMax :=
  (improperCount_mul_le_totalFlightTime hF.tauStar_le_flightTime).trans hF.totalFlightTime_le

/-- Under `Dynamics.IsBoundedImproperFlight`, the number $m$ of improper collisions satisfies
$m \le \tau_{\max} / \tau_*$. -/
theorem improperCount_cast_le_div {m : ℕ} {τ : ℕ → ℝ} {τStar τMax : ℝ}
    (hF : IsBoundedImproperFlight m τ τStar τMax) : (m : ℝ) ≤ τMax / τStar :=
  (le_div_iff₀ hF.tauStar_pos).mpr (improperCount_mul_le_maxHorizon hF)

/-- Under `Dynamics.IsBoundedImproperFlight`, the integer number $m$ of improper collisions
satisfies $m \le \lfloor \tau_{\max} / \tau_* \rfloor$. -/
theorem improperCount_le_floor_div {m : ℕ} {τ : ℕ → ℝ} {τStar τMax : ℝ}
    (hF : IsBoundedImproperFlight m τ τStar τMax) : m ≤ ⌊τMax / τStar⌋₊ :=
  Nat.le_floor (improperCount_cast_le_div hF)

/-- First-order sector count bound: if the $m$ improper collisions and $1$ proper collision along a
reference trajectory segment create $k_1 \le 2(m + 1)$ sectors of order $1$ around a multiple point
$z$, then $k_1 \le 2(\tau_{\max} / \tau_* + 1)$. -/
theorem sectorCount_cast_le_two_mul_div_add_one {m : ℕ} {τ : ℕ → ℝ}
    {τStar τMax : ℝ} (hF : IsBoundedImproperFlight m τ τStar τMax) {k₁ : ℕ}
    (hk₁ : k₁ ≤ 2 * (m + 1)) : (k₁ : ℝ) ≤ 2 * (τMax / τStar + 1) := by
  have hm : (m : ℝ) ≤ τMax / τStar := improperCount_cast_le_div hF
  have hk_real : (k₁ : ℝ) ≤ ((2 * (m + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hk₁
  push_cast at hk_real
  linarith

/-- Non-vacuity witness for `Dynamics.IsBoundedImproperFlight` with $m \ge 1$ active segments. -/
lemma exists_isBoundedImproperFlight :
    ∃ (m : ℕ) (τ : ℕ → ℝ) (τStar τMax : ℝ), 1 ≤ m ∧ IsBoundedImproperFlight m τ τStar τMax := by
  refine ⟨2, fun _ ↦ 1, 1, 3, by norm_num, ?_⟩
  rw [isBoundedImproperFlight_iff, totalFlightTime_def]
  exact ⟨by norm_num, by norm_num, fun _ _ ↦ le_rfl, by norm_num⟩

/-- Non-tautology witness for `Dynamics.IsBoundedImproperFlight` with positive parameters
$\tau_* > 0$, $\tau_{\max} > 0$, and $m \ge 1$ violating the total horizon bound. -/
lemma exists_not_isBoundedImproperFlight :
    ∃ (m : ℕ) (τ : ℕ → ℝ) (τStar τMax : ℝ),
      1 ≤ m ∧ 0 < τStar ∧ 0 < τMax ∧ ¬ IsBoundedImproperFlight m τ τStar τMax := by
  refine ⟨2, fun _ ↦ 2, 1, 3, by norm_num, by norm_num, by norm_num, fun h ↦ ?_⟩
  have htot := h.totalFlightTime_le
  rw [totalFlightTime_def] at htot
  norm_num at htot

end ImproperFlightBounds

end Dynamics
