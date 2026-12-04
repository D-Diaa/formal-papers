module

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Dynamics.HybridSystem.Stability
public import PaperLib.LinearAlgebra.Matrix.JointSpectralRadius
public import PaperLib.Optimization.Control.PathComplete.Digraph
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Path-Complete Lyapunov Stability, Preorders, and Converse Theory

Stability, order-theoretic, spectral-radius, and converse Lyapunov results for discrete-time
switched dynamical systems $x_{k+1} = f_{\sigma(k)}(x_k)$ certified by path-complete Lyapunov
functions (PCLFs) over labeled directed graphs `Control.LabeledDigraph`:

1. **Discrete-time switched systems (`Control.switchedTrajectory`, `Control.IsSwitchedUGAS`,
   `Control.IsSwitchedUGES`)**: trajectories along switching signals, uniform global asymptotic
   stability (UGAS), uniform global exponential stability (UGES), and their equivalence for
   continuous linear maps (`Control.IsSwitchedUGES.isSwitchedUGAS` and
   `Control.IsSwitchedUGAS.isSwitchedUGES_of_continuousLinear`).
2. **Candidate and path-complete Lyapunov functions (`Control.IsCandidateLyapunov`,
   `Control.IsPathCompleteLyapunov`, `Control.IsAdmissiblePCLF`)**: radial
   class-$\mathcal{K}_\infty$ sandwiches, closure under addition and homeomorphisms/linear
   equivalences fixing the origin, and graph-indexed decay certificates.
3. **Stability, joint spectral radius, and simulation preorders (`Control.GraphPreorder`)**:
   UGAS from `1 < γ` (`Control.IsPathCompleteLyapunov.isSwitchedUGAS`), joint spectral radius
   upper bounds (`Control.IsPathCompleteLyapunov.jointSpectralRadius_le`), reflexivity and
   transitivity of `Control.GraphPreorder`, simulation sufficiency
   (`Control.GraphPreorder.of_simulates`), and necessity over general templates
   (`Control.simulates_of_forall_graphPreorder`).
4. **Converse Lyapunov theorem (`Control.exists_pclf_compositionalClosure_of_isSwitchedUGAS`)**:
   existence of a finite-vertex expanded-form path-complete Lyapunov certificate inside the
   forward compositional closure of $x \mapsto \|x\|^2$ with strict block contraction $c \in [0, 1)$
   for any UGAS switched family of invertible continuous linear maps over a finite alphabet.

## Main declarations

- `Control.switchedTrajectory`, `Control.switchedWordApply`, `Control.IsSwitchedUGAS`,
  `Control.IsSwitchedUGES`, `Control.IsSwitchedUGES.isSwitchedUGAS`,
  `Control.IsSwitchedUGAS.isSwitchedUGES_of_continuousLinear`.
- `Control.IsCandidateLyapunov`, `Control.isCandidateLyapunov_norm_sq`,
  `Control.IsCandidateLyapunov.add`, `Control.IsCandidateLyapunov.comp_continuousLinearEquiv`,
  `Control.IsCandidateLyapunov.comp_homeomorph`.
- `Control.IsPathCompleteLyapunov`, `Control.IsAdmissiblePCLF`,
  `Control.IsPathCompleteLyapunov.isSwitchedUGAS`,
  `Control.IsPathCompleteLyapunov.jointSpectralRadius_le`.
- `Control.GraphPreorder`, `Control.GraphPreorder.refl`, `Control.GraphPreorder.trans`,
  `Control.GraphPreorder.of_simulates`, `Control.simulates_of_forall_graphPreorder`.
- `Control.forwardCompositionalClosure`,
  `Control.exists_pclf_compositionalClosure_of_isSwitchedUGAS`.
-/

open scoped Pointwise Matrix.Norms.Operator

namespace Control

universe u v w

public section

/-! ### 1. Discrete-Time Switched Systems and Stability -/

section SwitchedSystems

variable {α : Type v} {E : Type*}

/-- Trajectory `k ↦ x_k` of the discrete-time switched system `x_{k+1} = F (σ k) x_k` starting at
`x₀` under switching signal `σ : ℕ → α`. -/
@[expose] def switchedTrajectory (F : α → E → E) (σ : ℕ → α) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => F (σ k) (switchedTrajectory F σ x₀ k)

theorem switchedTrajectory_def (F : α → E → E) (σ : ℕ → α) (x₀ : E) :
    switchedTrajectory F σ x₀ = Nat.rec x₀ (fun k ih ↦ F (σ k) ih) := by
  ext k
  induction k with
  | zero => rfl
  | succ k ih => simp [switchedTrajectory, ih]

@[simp, grind =]
theorem switchedTrajectory_zero (F : α → E → E) (σ : ℕ → α) (x₀ : E) :
    switchedTrajectory F σ x₀ 0 = x₀ :=
  rfl

@[simp, grind =]
theorem switchedTrajectory_succ (F : α → E → E) (σ : ℕ → α) (x₀ : E) (k : ℕ) :
    switchedTrajectory F σ x₀ (k + 1) = F (σ k) (switchedTrajectory F σ x₀ k) :=
  rfl

/-- Semigroup property of discrete-time switched trajectories under time shifts. -/
theorem switchedTrajectory_add (F : α → E → E) (σ : ℕ → α) (x₀ : E) (m k : ℕ) :
    switchedTrajectory F σ x₀ (m + k) =
      switchedTrajectory F (fun j ↦ σ (m + j)) (switchedTrajectory F σ x₀ m) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, switchedTrajectory_succ, ih, switchedTrajectory_succ]

/-- Sequential application `F i_{k-1} ∘ ⋯ ∘ F i_0` of a switched family `F` along a finite word
`w = [i_0, ..., i_{k-1}] : List α`. -/
@[expose] def switchedWordApply (F : α → E → E) : List α → E → E
  | [], x => x
  | i :: w, x => switchedWordApply F w (F i x)

theorem switchedWordApply_def (F : α → E → E) :
    switchedWordApply F = List.rec id (fun i _ ih x ↦ ih (F i x)) := by
  ext w x
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => simp [switchedWordApply, ih]

@[simp, grind =]
theorem switchedWordApply_nil (F : α → E → E) (x : E) :
    switchedWordApply F [] x = x :=
  rfl

@[simp, grind =]
theorem switchedWordApply_cons (F : α → E → E) (i : α) (w : List α) (x : E) :
    switchedWordApply F (i :: w) x = switchedWordApply F w (F i x) :=
  rfl

theorem switchedWordApply_append (F : α → E → E) (w₁ w₂ : List α) (x : E) :
    switchedWordApply F (w₁ ++ w₂) x = switchedWordApply F w₂ (switchedWordApply F w₁ x) := by
  induction w₁ generalizing x with
  | nil => simp
  | cons i w₁ ih => simp [ih]

theorem switchedWordApply_ofFn (F : α → E → E) {k : ℕ} (w : Fin k → α) (σ : ℕ → α)
    (hσ : ∀ j : Fin k, σ j.1 = w j) (x₀ : E) :
    switchedWordApply F (List.ofFn w) x₀ = switchedTrajectory F σ x₀ k := by
  induction k generalizing σ x₀ with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, switchedWordApply_cons]
    have hshift : switchedTrajectory F σ x₀ (k + 1) =
        switchedTrajectory F (fun m ↦ σ (m + 1)) (F (σ 0) x₀) k := by
      have h1 : k + 1 = 1 + k := Nat.add_comm k 1
      rw [h1, switchedTrajectory_add]
      simp [Nat.add_comm]
    rw [hshift, ← hσ 0]
    exact ih (fun j ↦ w j.succ) (fun m ↦ σ (m + 1)) (fun j ↦ hσ j.succ) (F (σ 0) x₀)

theorem switchedTrajectory_continuousLinear_smul [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : α → E →L[ℝ] E) (σ : ℕ → α) (c : ℝ) (x₀ : E) (k : ℕ) :
    switchedTrajectory (fun i x ↦ A i x) σ (c • x₀) k =
      c • switchedTrajectory (fun i x ↦ A i x) σ x₀ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih, map_smul]

theorem switchedTrajectory_continuousLinear_zero [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : α → E →L[ℝ] E) (σ : ℕ → α) (k : ℕ) :
    switchedTrajectory (fun i x ↦ A i x) σ 0 k = 0 := by
  simpa using switchedTrajectory_continuousLinear_smul A σ 0 0 k

/-- Uniform global asymptotic stability (UGAS) of the origin for a discrete-time switched system
`x_{k+1} = F (σ k) x_k`: uniform Lyapunov stability at `0` together with uniform global
attractivity. -/
def IsSwitchedUGAS [NormedAddCommGroup E] (F : α → E → E) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (x₀ : E) (σ : ℕ → α), ‖x₀‖ < δ → ∀ k : ℕ, ‖switchedTrajectory F σ x₀ k‖ < ε) ∧
  (∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ,
    ∀ (x₀ : E) (σ : ℕ → α), ‖x₀‖ ≤ r → ∀ k : ℕ, K ≤ k → ‖switchedTrajectory F σ x₀ k‖ < ε)

@[simp, grind =]
theorem isSwitchedUGAS_iff [NormedAddCommGroup E] {F : α → E → E} :
    IsSwitchedUGAS F ↔
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (x₀ : E) (σ : ℕ → α), ‖x₀‖ < δ → ∀ k : ℕ, ‖switchedTrajectory F σ x₀ k‖ < ε) ∧
      (∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ,
        ∀ (x₀ : E) (σ : ℕ → α), ‖x₀‖ ≤ r → ∀ k : ℕ, K ≤ k → ‖switchedTrajectory F σ x₀ k‖ < ε) :=
  Iff.rfl

theorem isSwitchedUGAS_def [NormedAddCommGroup E] (F : α → E → E) :
    IsSwitchedUGAS F =
      ((∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (x₀ : E) (σ : ℕ → α), ‖x₀‖ < δ → ∀ k : ℕ, ‖switchedTrajectory F σ x₀ k‖ < ε) ∧
      (∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ,
        ∀ (x₀ : E) (σ : ℕ → α), ‖x₀‖ ≤ r → ∀ k : ℕ, K ≤ k → ‖switchedTrajectory F σ x₀ k‖ < ε)) :=
  propext isSwitchedUGAS_iff

/-- Uniform global exponential stability (UGES) of the origin for a discrete-time switched system
`x_{k+1} = F (σ k) x_k`: there exist `M > 0` and `ρ ∈ (0, 1)` such that
`‖switchedTrajectory F σ x₀ k‖ ≤ M * ρ ^ k * ‖x₀‖` for all `x₀`, `σ`, and `k`. -/
def IsSwitchedUGES [NormedAddCommGroup E] (F : α → E → E) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ (x₀ : E) (σ : ℕ → α) (k : ℕ), ‖switchedTrajectory F σ x₀ k‖ ≤ M * ρ ^ k * ‖x₀‖

@[simp, grind =]
theorem isSwitchedUGES_iff [NormedAddCommGroup E] {F : α → E → E} :
    IsSwitchedUGES F ↔
      ∃ M : ℝ, 0 < M ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
        ∀ (x₀ : E) (σ : ℕ → α) (k : ℕ), ‖switchedTrajectory F σ x₀ k‖ ≤ M * ρ ^ k * ‖x₀‖ :=
  Iff.rfl

theorem isSwitchedUGES_def [NormedAddCommGroup E] (F : α → E → E) :
    IsSwitchedUGES F =
      (∃ M : ℝ, 0 < M ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
        ∀ (x₀ : E) (σ : ℕ → α) (k : ℕ), ‖switchedTrajectory F σ x₀ k‖ ≤ M * ρ ^ k * ‖x₀‖) :=
  propext isSwitchedUGES_iff

/-- Uniform global exponential stability implies uniform global asymptotic stability. -/
theorem IsSwitchedUGES.isSwitchedUGAS [NormedAddCommGroup E] {F : α → E → E}
    (h : IsSwitchedUGES F) : IsSwitchedUGAS F := by
  obtain ⟨M, hM, ρ, hρ0, hρ1, hbound⟩ := h
  refine ⟨fun ε hε ↦ ⟨ε / M, div_pos hε hM, fun x₀ σ hx₀ k ↦ ?_⟩, fun r hr ε hε ↦ ?_⟩
  · have hpow : ρ ^ k ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    calc ‖switchedTrajectory F σ x₀ k‖
        ≤ M * ρ ^ k * ‖x₀‖ := hbound x₀ σ k
      _ ≤ M * 1 * ‖x₀‖ := by gcongr
      _ = M * ‖x₀‖ := by ring
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hx₀ hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  · have htend : Filter.Tendsto (fun k : ℕ ↦ M * ρ ^ k * r) Filter.atTop (nhds 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
      simpa using (h0.const_mul M).mul_const r
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend ε hε
    refine ⟨K, fun x₀ σ hx₀ k hk ↦ ?_⟩
    have hKr : M * ρ ^ k * r < ε := by
      have hdist := hK k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      exact hdist
    calc ‖switchedTrajectory F σ x₀ k‖
        ≤ M * ρ ^ k * ‖x₀‖ := hbound x₀ σ k
      _ ≤ M * ρ ^ k * r := by gcongr
      _ < ε := hKr

/-- For discrete-time switched linear systems, uniform global asymptotic stability implies uniform
global exponential stability. -/
theorem IsSwitchedUGAS.isSwitchedUGES_of_continuousLinear [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : α → E →L[ℝ] E} (h : IsSwitchedUGAS (fun i x ↦ A i x)) :
    IsSwitchedUGES (fun i x ↦ A i x) := by
  let F : α → E → E := fun i x ↦ A i x
  obtain ⟨δ, hδ, hstab⟩ := h.1 1 zero_lt_one
  obtain ⟨K, hattr⟩ := h.2 1 zero_lt_one (1 / 2 : ℝ) (by norm_num)
  let T : ℕ := max K 1
  have hT_pos : 0 < T := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right K 1)
  have hT_ge : K ≤ T := le_max_left K 1
  have hblock : ∀ (x : E) (σ : ℕ → α) (m : ℕ), ‖switchedTrajectory F σ x m‖ ≤ (2 / δ) * ‖x‖ := by
    intro x σ m
    by_cases hx : x = 0
    · subst hx
      simp [F, switchedTrajectory_continuousLinear_zero]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let c : ℝ := (δ / 2) / ‖x‖
      have hc_pos : 0 < c := div_pos (half_pos hδ) hx_pos
      have hcx_norm : ‖c • x‖ < δ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
        dsimp [c]
        rw [div_mul_cancel₀ _ hx_pos.ne']
        exact half_lt_self hδ
      have hlt1 : ‖switchedTrajectory F σ (c • x) m‖ < 1 := hstab (c • x) σ hcx_norm m
      rw [switchedTrajectory_continuousLinear_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos hc_pos] at hlt1
      have hle : ‖switchedTrajectory F σ x m‖ ≤ (2 / δ) * ‖x‖ := by
        have h1 : ((δ / 2) / ‖x‖) * ‖switchedTrajectory F σ x m‖ ≤ 1 := hlt1.le
        rw [div_mul_eq_mul_div, div_le_one hx_pos] at h1
        rw [div_mul_eq_mul_div, le_div_iff₀' hδ]
        linarith
      exact hle
  have hstepT : ∀ (x : E) (σ : ℕ → α), ‖switchedTrajectory F σ x T‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
    intro x σ
    by_cases hx : x = 0
    · subst hx
      simp [F, switchedTrajectory_continuousLinear_zero]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : E := ‖x‖⁻¹ • x
      have hy_norm : ‖y‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
          inv_mul_cancel₀ hx_pos.ne']
      have hlt : ‖switchedTrajectory F σ y T‖ < 1 / 2 := hattr y σ hy_norm T hT_ge
      rw [switchedTrajectory_continuousLinear_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hx_pos)] at hlt
      exact ((inv_mul_le_iff₀ hx_pos).mp hlt.le).trans_eq (mul_comm _ _)
  have hiterT : ∀ (q : ℕ) (x : E) (σ : ℕ → α),
      ‖switchedTrajectory F σ x (q * T)‖ ≤ (1 / 2 : ℝ) ^ q * ‖x‖ := by
    intro q
    induction q with
    | zero =>
      intro x σ
      simp
    | succ q ih =>
      intro x σ
      rw [Nat.succ_mul, switchedTrajectory_add, pow_succ']
      refine (hstepT _ _).trans ?_
      have hih := ih x σ
      linarith
  let ρ : ℝ := (1 / 2 : ℝ) ^ ((T : ℝ)⁻¹)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ_lt_one : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  refine ⟨2 * (2 / δ), by positivity, ρ, hρ_pos, hρ_lt_one, fun x₀ σ k ↦ ?_⟩
  let q : ℕ := k / T
  let r : ℕ := k % T
  have hk_eq : k = q * T + r := (Nat.div_add_mod' k T).symm
  have hbound_qr : ‖switchedTrajectory F σ x₀ k‖ ≤ (2 / δ) * ((1 / 2 : ℝ) ^ q * ‖x₀‖) := by
    rw [hk_eq, switchedTrajectory_add]
    refine (hblock _ _ r).trans ?_
    exact mul_le_mul_of_nonneg_left (hiterT q x₀ σ) (by positivity)
  have hT_real : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hk_le : (k : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (T : ℝ) := by
    have hk_nat : k ≤ (q + 1) * T := by
      have hr_lt : k % T < T := Nat.mod_lt k hT_pos
      have hdiv : k = (k / T) * T + k % T := (Nat.div_add_mod' k T).symm
      have hmul : (k / T + 1) * T = (k / T) * T + T := Nat.succ_mul (k / T) T
      dsimp [q]
      omega
    exact_mod_cast hk_nat
  have hpow_le : (1 / 2 : ℝ) ^ q ≤ 2 * ρ ^ k := by
    have hq_rpow : (1 / 2 : ℝ) ^ q = (1 / 2 : ℝ) ^ (q : ℝ) := (Real.rpow_natCast _ q).symm
    have hρ_rpow : ρ ^ k = (1 / 2 : ℝ) ^ ((k : ℝ) * (T : ℝ)⁻¹) := by
      dsimp [ρ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm ((T : ℝ)⁻¹)]
    rw [hq_rpow, hρ_rpow]
    have hexp : (k : ℝ) * (T : ℝ)⁻¹ - 1 ≤ (q : ℝ) := by
      rw [sub_le_iff_le_add, mul_inv_le_iff₀ hT_real]
      push_cast at hk_le
      linarith
    calc (1 / 2 : ℝ) ^ (q : ℝ)
        ≤ (1 / 2 : ℝ) ^ ((k : ℝ) * (T : ℝ)⁻¹ - 1) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp
      _ = (1 / 2 : ℝ) ^ ((k : ℝ) * (T : ℝ)⁻¹) / (1 / 2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_sub (by norm_num) _ _
      _ = 2 * (1 / 2 : ℝ) ^ ((k : ℝ) * (T : ℝ)⁻¹) := by
          rw [Real.rpow_one]
          ring
  calc ‖switchedTrajectory F σ x₀ k‖
      ≤ (2 / δ) * ((1 / 2 : ℝ) ^ q * ‖x₀‖) := hbound_qr
    _ ≤ (2 / δ) * ((2 * ρ ^ k) * ‖x₀‖) := by gcongr
    _ = 2 * (2 / δ) * ρ ^ k * ‖x₀‖ := by ring

end SwitchedSystems

/-! ### 2. Candidate Lyapunov Functions -/

section CandidateLyapunov

private theorem exists_isClassKInf_ge {f : ℝ → ℝ} (hf_nonneg : ∀ r, 0 ≤ r → 0 ≤ f r)
    (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_zero : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∃ α : ℝ → ℝ, ODE.IsClassKInf α ∧ ∀ r, 0 ≤ r → f r ≤ α r := by
  let F : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, f u
  let α : ℝ → ℝ := fun r ↦ if r ≤ 0 then 0 else (F (2 * r) - F r) / r + r
  have hα0 : α 0 = 0 := by simp [α]
  have hα_pos : ∀ {r : ℝ}, 0 < r → α r = (F (2 * r) - F r) / r + r := fun hr ↦ by
    simp [α, not_le.mpr hr]
  have hint : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → IntervalIntegrable f MeasureTheory.volume a b :=
    fun ha hab ↦ (hf_mono.mono fun _ hx ↦ ha.trans (Set.uIcc_of_le hab ▸ hx).1).intervalIntegrable
  have hF_sub : ∀ {r : ℝ}, 0 < r → F (2 * r) - F r = ∫ u in r..(2 * r), f u := fun hr ↦
    sub_eq_iff_eq_add'.mpr ((intervalIntegral.integral_add_adjacent_intervals
      (hint le_rfl hr.le) (hint hr.le (by linarith))).symm)
  have hα_eq_avg : ∀ {r : ℝ}, 0 < r →
      (F (2 * r) - F r) / r = ∫ s in (0 : ℝ)..1, f ((1 + s) * r) := fun {r} hr ↦ by
    rw [hF_sub hr, div_eq_inv_mul]
    have hcomp := intervalIntegral.integral_comp_mul_right f hr.ne' (a := (1 : ℝ)) (b := 2)
    have hadd := intervalIntegral.integral_comp_add_left
      (fun x ↦ f (x * r)) (1 : ℝ) (a := 0) (b := 1)
    simp only [one_mul, smul_eq_mul, add_zero] at hcomp hadd
    norm_num at hadd
    rw [← hcomp, ← hadd]
  have hF_cont : ContinuousOn F (Set.Ici 0) := fun x₀ hx₀ ↦ by
    have h0x : (0 : ℝ) ≤ x₀ + 1 := by change (0 : ℝ) ≤ x₀ at hx₀; linarith
    have hint_uIcc : MeasureTheory.IntegrableOn f (Set.uIcc 0 (x₀ + 1)) MeasureTheory.volume :=
      (hf_mono.mono fun _ hx ↦ le_rfl.trans (Set.uIcc_of_le h0x ▸ hx).1).integrableOn_isCompact
        isCompact_uIcc
    have hcont : ContinuousOn F (Set.Icc 0 (x₀ + 1)) := by
      simpa [Set.uIcc_of_le h0x] using intervalIntegral.continuousOn_primitive_interval hint_uIcc
    have hmem : Set.Icc 0 (x₀ + 1) ∈ nhdsWithin x₀ (Set.Ici 0) :=
      mem_nhdsWithin.mpr ⟨Set.Iio (x₀ + 1), isOpen_Iio, by change x₀ < x₀ + 1; linarith,
        fun _ hy ↦ ⟨hy.2, (Set.mem_Iio.mp hy.1).le⟩⟩
    exact (hcont x₀ ⟨hx₀, by linarith⟩).mono_of_mem_nhdsWithin hmem
  have hα_pos_bounds : ∀ {r : ℝ}, 0 < r → f r ≤ (F (2 * r) - F r) / r ∧
      (F (2 * r) - F r) / r ≤ f (2 * r) := fun {r} hr ↦ by
    rw [hF_sub hr, le_div_iff₀ hr, div_le_iff₀ hr]
    have hi : IntervalIntegrable f MeasureTheory.volume r (2 * r) := hint hr.le (by linarith)
    constructor
    · calc f r * r = ∫ _ in r..(2 * r), f r := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ u in r..(2 * r), f u := intervalIntegral.integral_mono_on (by linarith)
            intervalIntegrable_const hi fun _ hu ↦ hf_mono hr.le (hr.le.trans hu.1) hu.1
    · calc ∫ u in r..(2 * r), f u ≤ ∫ _ in r..(2 * r), f (2 * r) :=
            intervalIntegral.integral_mono_on (by linarith) hi intervalIntegrable_const
              fun _ hu ↦ hf_mono (hr.le.trans hu.1) (by change 0 ≤ 2 * r; linarith) hu.2
        _ = f (2 * r) * r := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hα_strict : StrictMonoOn α (Set.Ici 0) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
    · have hnonneg := (hf_nonneg r₂ hlt.le).trans (hα_pos_bounds hlt).1
      rw [hα0, hα_pos hlt]
      linarith
    · have hr₂_pos : 0 < r₂ := hr₁_pos.trans hlt
      rw [hα_pos hr₁_pos, hα_pos hr₂_pos, hα_eq_avg hr₁_pos, hα_eq_avg hr₂_pos]
      have hmono : ∀ r ≥ (0 : ℝ), MonotoneOn (fun s ↦ f ((1 + s) * r)) (Set.uIcc 0 1) :=
        fun r hr a ha b hb hab ↦ by
          rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ha hb
          exact hf_mono (by change 0 ≤ _; nlinarith [ha.1])
            (by change 0 ≤ _; nlinarith [hb.1]) (by nlinarith)
      have hle_int := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
        (hmono r₁ hr₁_pos.le).intervalIntegrable (hmono r₂ hr₂_pos.le).intervalIntegrable
        fun _ hs ↦ hf_mono (by change 0 ≤ _; nlinarith [hs.1])
          (by change 0 ≤ _; nlinarith [hs.1]) (by nlinarith [hs.1])
      linarith
  have hα_cont : ContinuousOn α (Set.Ici 0) := fun r₀ hr₀ ↦ by
    rcases eq_or_lt_of_le hr₀ with rfl | hr₀_pos
    · rw [ContinuousWithinAt, hα0]
      have h20 : Filter.Tendsto (fun r : ℝ ↦ 2 * r)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using ((continuous_const_mul (2 : ℝ)).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0)
      have h2 : Filter.Tendsto (fun r : ℝ ↦ 2 * r)
          (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h20
          (eventually_nhdsWithin_of_forall fun _ hr ↦ by
            change 0 < 2 * _; linarith [Set.mem_Ioi.mp hr])
      have hid0 : Filter.Tendsto (fun r : ℝ ↦ r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have hf2 : Filter.Tendsto (fun r ↦ f (2 * r) + r)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using (hf_zero.comp h2).add hid0
      have hlim_pos : Filter.Tendsto α (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := squeeze_zero'
        (eventually_nhdsWithin_of_forall fun r hr ↦ by
          have hr0 : 0 < r := Set.mem_Ioi.mp hr
          rw [hα_pos hr0]
          linarith [(hf_nonneg r hr0.le).trans (hα_pos_bounds hr0).1])
        (eventually_nhdsWithin_of_forall fun r hr ↦ by
          have hr0 : 0 < r := Set.mem_Ioi.mp hr
          rw [hα_pos hr0]
          linarith [(hα_pos_bounds hr0).2]) hf2
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim_pos ⊢
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := hlim_pos ε hε
      refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simpa [hα0] using hε
      · exact hball hr_pos hdist
    · have hnbhd : Set.Ioi 0 ∈ nhdsWithin r₀ (Set.Ici 0) :=
        nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr₀_pos)
      have hF2 : ContinuousWithinAt (fun r ↦ F (2 * r)) (Set.Ioi 0) r₀ :=
        (hF_cont (2 * r₀) (by change 0 ≤ 2 * r₀; linarith)).comp
          (continuous_const_mul 2).continuousWithinAt
          fun _ hx ↦ by change 0 ≤ 2 * _; linarith [Set.mem_Ioi.mp hx]
      have hcont_pos : ContinuousWithinAt (fun r ↦ (F (2 * r) - F r) / r + r) (Set.Ioi 0) r₀ :=
        ((hF2.sub ((hF_cont r₀ hr₀).mono Set.Ioi_subset_Ici_self)).div
          continuousWithinAt_id hr₀_pos.ne').add continuousWithinAt_id
      exact (hcont_pos.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun _ hr ↦ hα_pos hr)
        (hα_pos hr₀_pos)).mono_of_mem_nhdsWithin hnbhd
  have hα_tendsto : Filter.Tendsto α Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨max B 1, fun r hr ↦ by
      have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_right B 1).trans hr)
      rw [hα_pos hr0]
      have := (hf_nonneg r hr0.le).trans (hα_pos_bounds hr0).1
      linarith [le_max_left B 1]⟩
  refine ⟨α, ⟨⟨hα_cont, hα0, hα_strict⟩, hα_tendsto⟩, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hr0
  · rw [hα0]
    exact ge_of_tendsto hf_zero (eventually_nhdsWithin_of_forall fun _ hs ↦
      hf_mono le_rfl (Set.mem_Ioi.mp hs).le (Set.mem_Ioi.mp hs).le)
  · rw [hα_pos hr0]
    linarith [(hα_pos_bounds hr0).1]

private theorem exists_isClassKInf_radial_bound {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {φ : E → ℝ} (hcont : Continuous φ) (hzero : φ 0 = 0) (hnonneg : ∀ x : E, 0 ≤ φ x) :
    ∃ ψ : ℝ → ℝ, ODE.IsClassKInf ψ ∧ ∀ x : E, φ x ≤ ψ ‖x‖ := by
  let f : ℝ → ℝ := fun r ↦ sSup (φ '' Metric.closedBall (0 : E) r)
  have hbdd : ∀ r : ℝ, BddAbove (φ '' Metric.closedBall (0 : E) r) := fun r ↦
    ((isCompact_closedBall (0 : E) r).image hcont).bddAbove
  have hf_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ f r := fun r hr ↦ by
    have h0mem : (0 : ℝ) ∈ φ '' Metric.closedBall (0 : E) r :=
      ⟨0, Metric.mem_closedBall.mpr (by simpa using hr), hzero⟩
    exact le_csSup (hbdd r) h0mem
  have hf_mono : MonotoneOn f (Set.Ici 0) := fun r₁ hr₁ r₂ _ hle ↦ by
    refine csSup_le ?_ ?_
    · exact ⟨0, ⟨0, Metric.mem_closedBall.mpr (by simpa using hr₁), hzero⟩⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact le_csSup (hbdd r₂) ⟨x, Metric.closedBall_subset_closedBall hle hx, rfl⟩
  have hf_zero : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcont0 := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) (ε / 2) (half_pos hε)
    obtain ⟨δ, hδ, hball⟩ := hcont0
    refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
    have hr0 : 0 < r := Set.mem_Ioi.mp hr
    have hr_lt : r < δ := by
      have h1 : |r - 0| < δ := by simpa [Real.dist_eq] using hdist
      rwa [sub_zero, abs_of_pos hr0] at h1
    have hfr_le : f r ≤ ε / 2 := by
      refine csSup_le ⟨0, ⟨0, Metric.mem_closedBall.mpr (by simpa using hr0.le), hzero⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx_dist : dist x 0 < δ := (Metric.mem_closedBall.mp hx).trans_lt hr_lt
      have hφx := hball hx_dist
      rw [hzero, Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg x)] at hφx
      exact hφx.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nonneg r hr0.le)]
    linarith
  obtain ⟨ψ, hψ, hle⟩ := exists_isClassKInf_ge hf_nonneg hf_mono hf_zero
  refine ⟨ψ, hψ, fun x ↦ ?_⟩
  have hx_mem : φ x ∈ φ '' Metric.closedBall (0 : E) ‖x‖ :=
    ⟨x, Metric.mem_closedBall.mpr (by simp), rfl⟩
  exact (le_csSup (hbdd ‖x‖) hx_mem).trans (hle ‖x‖ (norm_nonneg x))

/-- A candidate Lyapunov function `V : E → ℝ` around `0 : E`: continuous, vanishing at `0`,
strictly positive away from `0`, and radially bounded between two class-$\mathcal{K}_\infty$
comparison functions of `‖x‖`. -/
def IsCandidateLyapunov {E : Type*} [NormedAddCommGroup E] (V : E → ℝ) : Prop :=
  Continuous V ∧ V 0 = 0 ∧ (∀ x : E, 0 ≤ V x) ∧ (∀ x : E, x ≠ 0 → 0 < V x) ∧
    ∃ α₁ α₂ : ℝ → ℝ, ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧
      ∀ x : E, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖

@[simp, grind =]
theorem isCandidateLyapunov_iff {E : Type*} [NormedAddCommGroup E] {V : E → ℝ} :
    IsCandidateLyapunov V ↔
      Continuous V ∧ V 0 = 0 ∧ (∀ x : E, 0 ≤ V x) ∧ (∀ x : E, x ≠ 0 → 0 < V x) ∧
        ∃ α₁ α₂ : ℝ → ℝ, ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧
          ∀ x : E, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖ :=
  Iff.rfl

theorem isCandidateLyapunov_def {E : Type*} [NormedAddCommGroup E] (V : E → ℝ) :
    IsCandidateLyapunov V =
      (Continuous V ∧ V 0 = 0 ∧ (∀ x : E, 0 ≤ V x) ∧ (∀ x : E, x ≠ 0 → 0 < V x) ∧
        ∃ α₁ α₂ : ℝ → ℝ, ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧
          ∀ x : E, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) :=
  propext isCandidateLyapunov_iff

/-- The squared norm `x ↦ ‖x‖ ^ 2` is a candidate Lyapunov function on any normed additive
commutative group. -/
theorem isCandidateLyapunov_norm_sq {E : Type*} [NormedAddCommGroup E] :
    IsCandidateLyapunov (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨continuous_norm.pow 2, by simp, fun _ ↦ sq_nonneg _,
    fun x hx ↦ sq_pos_of_pos (norm_pos_iff.mpr hx),
    fun r : ℝ ↦ r ^ 2, fun r : ℝ ↦ r ^ 2,
    ODE.isClassKInf_pow two_ne_zero, ODE.isClassKInf_pow two_ne_zero,
    fun x ↦ ⟨le_rfl, le_rfl⟩⟩

/-- Pointwise sum of two candidate Lyapunov functions is a candidate Lyapunov function. -/
theorem IsCandidateLyapunov.add {E : Type*} [NormedAddCommGroup E] {V₁ V₂ : E → ℝ}
    (h₁ : IsCandidateLyapunov V₁) (h₂ : IsCandidateLyapunov V₂) :
    IsCandidateLyapunov (fun x ↦ V₁ x + V₂ x) := by
  obtain ⟨hc₁, hz₁, hnn₁, hpos₁, α₁, α₂, hα₁, hα₂, hb₁⟩ := h₁
  obtain ⟨hc₂, hz₂, hnn₂, hpos₂, β₁, β₂, hβ₁, hβ₂, hb₂⟩ := h₂
  refine ⟨hc₁.add hc₂, by simp [hz₁, hz₂], fun x ↦ add_nonneg (hnn₁ x) (hnn₂ x),
    fun x hx ↦ add_pos (hpos₁ x hx) (hpos₂ x hx),
    fun r ↦ α₁ r + β₁ r, fun r ↦ α₂ r + β₂ r, hα₁.add hβ₁, hα₂.add hβ₂, fun x ↦ ?_⟩
  exact ⟨add_le_add (hb₁ x).1 (hb₂ x).1, add_le_add (hb₁ x).2 (hb₂ x).2⟩

/-- Precomposition of a candidate Lyapunov function with a continuous linear equivalence yields a
candidate Lyapunov function. -/
theorem IsCandidateLyapunov.comp_continuousLinearEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : E → ℝ} (hV : IsCandidateLyapunov V) (e : E ≃L[ℝ] E) :
    IsCandidateLyapunov (V ∘ e) := by
  obtain ⟨hc, hz, hnn, hpos, α₁, α₂, hα₁, hα₂, hb⟩ := hV
  let C : ℝ := max 1 ‖(e : E →L[ℝ] E)‖
  let Cinv : ℝ := max 1 ‖(e.symm : E →L[ℝ] E)‖
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCinv : 0 < Cinv := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨hc.comp e.continuous, by simp [hz], fun x ↦ hnn (e x),
    fun x hx ↦ hpos (e x) (fun h ↦ hx (e.injective (h.trans (map_zero e).symm))),
    α₁ ∘ (fun r ↦ Cinv⁻¹ * r), α₂ ∘ (fun r ↦ C * r),
    hα₁.comp (ODE.isClassKInf_mul_left (inv_pos.mpr hCinv)),
    hα₂.comp (ODE.isClassKInf_mul_left hC), fun x ↦ ?_⟩
  have hnorm_upper : ‖e x‖ ≤ C * ‖x‖ :=
    ((e : E →L[ℝ] E).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x))
  have hnorm_lower : Cinv⁻¹ * ‖x‖ ≤ ‖e x‖ := by
    rw [inv_mul_le_iff₀ hCinv]
    calc ‖x‖ = ‖e.symm (e x)‖ := by simp
      _ ≤ ‖(e.symm : E →L[ℝ] E)‖ * ‖e x‖ := (e.symm : E →L[ℝ] E).le_opNorm (e x)
      _ ≤ Cinv * ‖e x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  refine ⟨?_, ?_⟩
  · exact (hα₁.isClassK.monotoneOn
      (mul_nonneg (inv_nonneg.mpr hCinv.le) (norm_nonneg x)) (norm_nonneg _) hnorm_lower).trans
      (hb (e x)).1
  · exact (hb (e x)).2.trans
      (hα₂.isClassK.monotoneOn (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg x)) hnorm_upper)

/-- Precomposition of a candidate Lyapunov function with a homeomorphism fixing `0` on a proper
normed additive commutative group yields a candidate Lyapunov function. -/
theorem IsCandidateLyapunov.comp_homeomorph {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {V : E → ℝ} (hV : IsCandidateLyapunov V) (e : E ≃ₜ E) (he0 : e 0 = 0) :
    IsCandidateLyapunov (V ∘ e) := by
  obtain ⟨hc, hz, hnn, hpos, α₁, _, hα₁, _, hb⟩ := hV
  have he_symm0 : e.symm 0 = 0 := by
    simpa [he0] using e.symm_apply_apply 0
  obtain ⟨ψ₁, hψ₁, hψ₁_le⟩ := exists_isClassKInf_radial_bound
    (continuous_norm.comp e.symm.continuous) (by simp [he_symm0]) (fun _ ↦ norm_nonneg _)
  obtain ⟨β₂, hβ₂, hβ₂_le⟩ := exists_isClassKInf_radial_bound
    (hc.comp e.continuous) (by simp [he0, hz]) (fun x ↦ hnn (e x))
  let β₁ : ℝ → ℝ := α₁ ∘ Dynamics.invClassKInf ψ₁ hψ₁
  have hβ₁ : ODE.IsClassKInf β₁ := hα₁.comp (Dynamics.isClassKInf_invClassKInf hψ₁)
  refine ⟨hc.comp e.continuous, by simp [he0, hz], fun x ↦ hnn (e x),
    fun x hx ↦ hpos (e x) (fun h ↦ hx (e.injective (h.trans he0.symm))),
    β₁, β₂, hβ₁, hβ₂, fun x ↦ ⟨?_, hβ₂_le x⟩⟩
  have hinv_le : Dynamics.invClassKInf ψ₁ hψ₁ ‖x‖ ≤ ‖e x‖ := by
    calc Dynamics.invClassKInf ψ₁ hψ₁ ‖x‖
        ≤ Dynamics.invClassKInf ψ₁ hψ₁ (ψ₁ ‖e x‖) :=
          (Dynamics.invClassKInf_strictMonoOn hψ₁).monotoneOn (norm_nonneg x)
            (hψ₁.isClassK.nonneg (norm_nonneg (e x))) (by simpa using hψ₁_le (e x))
      _ = ‖e x‖ := Dynamics.invClassKInf_apply hψ₁ (norm_nonneg (e x))
  exact (hα₁.isClassK.monotoneOn (Dynamics.invClassKInf_mem_Ici hψ₁ (norm_nonneg x))
    (norm_nonneg _) hinv_le).trans (hb (e x)).1

end CandidateLyapunov

/-! ### 3. Path-Complete Lyapunov Functions, Stability, and JSR Upper Bounds -/

section PathCompleteLyapunov

/-- A path-complete Lyapunov function (PCLF) certificate `(V, γ)` on a labeled digraph `G` for a
discrete-time switched system `F : α → E → E`: `G` is path-complete, `0 < γ`, each `V s` is a
candidate Lyapunov function, and every edge `(a, b, i)` of `G` satisfies
`γ * V b (F i x) ≤ V a x` for all `x : E`. -/
def IsPathCompleteLyapunov {S : Type u} {α : Type v} {E : Type*} [NormedAddCommGroup E]
    (G : LabeledDigraph S α) (V : S → E → ℝ) (γ : ℝ) (F : α → E → E) : Prop :=
  G.IsPathComplete ∧ 0 < γ ∧ (∀ s : S, IsCandidateLyapunov (V s)) ∧
    ∀ a b : S, ∀ i : α, G.adj a b i → ∀ x : E, γ * V b (F i x) ≤ V a x

@[simp, grind =]
theorem isPathCompleteLyapunov_iff {S : Type u} {α : Type v} {E : Type*} [NormedAddCommGroup E]
    {G : LabeledDigraph S α} {V : S → E → ℝ} {γ : ℝ} {F : α → E → E} :
    IsPathCompleteLyapunov G V γ F ↔
      G.IsPathComplete ∧ 0 < γ ∧ (∀ s : S, IsCandidateLyapunov (V s)) ∧
        ∀ a b : S, ∀ i : α, G.adj a b i → ∀ x : E, γ * V b (F i x) ≤ V a x :=
  Iff.rfl

theorem isPathCompleteLyapunov_def {S : Type u} {α : Type v} {E : Type*} [NormedAddCommGroup E]
    (G : LabeledDigraph S α) (V : S → E → ℝ) (γ : ℝ) (F : α → E → E) :
    IsPathCompleteLyapunov G V γ F =
      (G.IsPathComplete ∧ 0 < γ ∧ (∀ s : S, IsCandidateLyapunov (V s)) ∧
        ∀ a b : S, ∀ i : α, G.adj a b i → ∀ x : E, γ * V b (F i x) ≤ V a x) :=
  propext isPathCompleteLyapunov_iff

/-- Admissibility of `(V, γ)` for `G`, a function template `𝒱 : Set (E → ℝ)`, and `F`:
`(V, γ)` is a path-complete Lyapunov function for `(G, F)` with `V s ∈ 𝒱` for every `s : S`. -/
def IsAdmissiblePCLF {S : Type u} {α : Type v} {E : Type*} [NormedAddCommGroup E]
    (G : LabeledDigraph S α) (𝒱 : Set (E → ℝ)) (V : S → E → ℝ) (γ : ℝ) (F : α → E → E) : Prop :=
  IsPathCompleteLyapunov G V γ F ∧ ∀ s : S, V s ∈ 𝒱

@[simp, grind =]
theorem isAdmissiblePCLF_iff {S : Type u} {α : Type v} {E : Type*} [NormedAddCommGroup E]
    {G : LabeledDigraph S α} {𝒱 : Set (E → ℝ)} {V : S → E → ℝ} {γ : ℝ} {F : α → E → E} :
    IsAdmissiblePCLF G 𝒱 V γ F ↔ IsPathCompleteLyapunov G V γ F ∧ ∀ s : S, V s ∈ 𝒱 :=
  Iff.rfl

theorem isAdmissiblePCLF_def {S : Type u} {α : Type v} {E : Type*} [NormedAddCommGroup E]
    (G : LabeledDigraph S α) (𝒱 : Set (E → ℝ)) (V : S → E → ℝ) (γ : ℝ) (F : α → E → E) :
    IsAdmissiblePCLF G 𝒱 V γ F = (IsPathCompleteLyapunov G V γ F ∧ ∀ s : S, V s ∈ 𝒱) :=
  propext isAdmissiblePCLF_iff

private lemma isPathCompleteLyapunov_walk_bound {S : Type u} {α : Type v} {E : Type*}
    [NormedAddCommGroup E] {G : LabeledDigraph S α} {V : S → E → ℝ} {γ : ℝ} {F : α → E → E}
    (hV : IsPathCompleteLyapunov G V γ F) {w : List α} {s : Fin (w.length + 1) → S}
    (hs : G.IsWalk w s) (x₀ : E) :
    γ ^ w.length * V (s (Fin.last w.length)) (switchedWordApply F w x₀) ≤ V (s 0) x₀ := by
  have hwalk := LabeledDigraph.isWalk_iff.mp hs
  have hstep : ∀ (j : ℕ) (hj : j ≤ w.length),
      γ ^ j * V (s ⟨j, Nat.lt_succ_of_le hj⟩) (switchedWordApply F (w.take j) x₀) ≤ V (s 0) x₀ := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hj
      have hj_lt : j < w.length := Nat.lt_of_succ_le hj
      have htake : w.take (j + 1) = w.take j ++ [w[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj_lt]
        rfl
      rw [htake, switchedWordApply_append, switchedWordApply_cons, switchedWordApply_nil,
        pow_succ, mul_assoc]
      have hadj :
          G.adj (s ⟨j, Nat.lt_succ_of_le hj_lt.le⟩) (s ⟨j + 1, Nat.lt_succ_of_le hj⟩) w[j] :=
        hwalk ⟨j, hj_lt⟩
      have hdec := hV.2.2.2 _ _ w[j] hadj (switchedWordApply F (w.take j) x₀)
      exact (mul_le_mul_of_nonneg_left hdec (pow_nonneg hV.2.1.le j)).trans (ih hj_lt.le)
  simpa [Fin.last] using hstep w.length le_rfl

private theorem exists_uniform_classKInf_bounds {S : Type u} {E : Type*} [NormedAddCommGroup E]
    [Finite S] [Nonempty S] {V : S → E → ℝ} (hV : ∀ s : S, IsCandidateLyapunov (V s)) :
    ∃ α_min α_max : ℝ → ℝ, ODE.IsClassKInf α_min ∧ ODE.IsClassKInf α_max ∧
      ∀ (s : S) (x : E), α_min ‖x‖ ≤ V s x ∧ V s x ≤ α_max ‖x‖ := by
  classical
  have : Fintype S := Fintype.ofFinite S
  choose α₁ α₂ hα₁ hα₂ hb using fun s : S ↦ (hV s).2.2.2.2
  let α_min : ℝ → ℝ := fun r ↦ Finset.univ.inf' Finset.univ_nonempty (fun s ↦ α₁ s r)
  let α_max : ℝ → ℝ := fun r ↦ Finset.univ.sup' Finset.univ_nonempty (fun s ↦ α₂ s r)
  have hmin_cont_set : ∀ t : Finset S, (ht : t.Nonempty) →
      ContinuousOn (fun r ↦ t.inf' ht (fun s ↦ α₁ s r)) (Set.Ici 0) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro ht; exact absurd ht Finset.not_nonempty_empty
    | @insert a t ha ih =>
      intro _
      by_cases ht : t.Nonempty
      · exact (((hα₁ a).isClassK.continuousOn).inf (ih ht)).congr
          fun r _ ↦ Finset.inf'_insert ht (fun s ↦ α₁ s r)
      · have hemp : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
        subst hemp
        simpa using (hα₁ a).isClassK.continuousOn
  have hmax_cont_set : ∀ t : Finset S, (ht : t.Nonempty) →
      ContinuousOn (fun r ↦ t.sup' ht (fun s ↦ α₂ s r)) (Set.Ici 0) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro ht; exact absurd ht Finset.not_nonempty_empty
    | @insert a t ha ih =>
      intro _
      by_cases ht : t.Nonempty
      · exact (((hα₂ a).isClassK.continuousOn).sup (ih ht)).congr
          fun r _ ↦ Finset.sup'_insert ht (fun s ↦ α₂ s r)
      · have hemp : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
        subst hemp
        simpa using (hα₂ a).isClassK.continuousOn
  have hmin_cont : ContinuousOn α_min (Set.Ici 0) := hmin_cont_set Finset.univ Finset.univ_nonempty
  have hmax_cont : ContinuousOn α_max (Set.Ici 0) := hmax_cont_set Finset.univ Finset.univ_nonempty
  have hmin_zero : α_min 0 = 0 := by
    dsimp [α_min]
    simp_rw [fun s ↦ (hα₁ s).isClassK.map_zero]
    exact Finset.inf'_const Finset.univ_nonempty 0
  have hmax_zero : α_max 0 = 0 := by
    dsimp [α_max]
    simp_rw [fun s ↦ (hα₂ s).isClassK.map_zero]
    exact Finset.sup'_const Finset.univ_nonempty 0
  have hmin_strict : StrictMonoOn α_min (Set.Ici 0) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun s ↦ α₁ s r₂)
    dsimp [α_min]
    rw [hs₀]
    exact (Finset.inf'_le (fun s ↦ α₁ s r₁) (Finset.mem_univ s₀)).trans_lt
      ((hα₁ s₀).isClassK.strictMonoOn hr₁ hr₂ hlt)
  have hmax_strict : StrictMonoOn α_max (Set.Ici 0) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s ↦ α₂ s r₁)
    dsimp [α_max]
    rw [hs₀]
    exact ((hα₂ s₀).isClassK.strictMonoOn hr₁ hr₂ hlt).trans_le
      (Finset.le_sup' (fun s ↦ α₂ s r₂) (Finset.mem_univ s₀))
  have hmin_top : Filter.Tendsto α_min Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
    choose R hR using fun s : S ↦ Filter.tendsto_atTop_atTop.mp (hα₁ s).tendsto_atTop B
    refine ⟨Finset.univ.sup' Finset.univ_nonempty R, fun r hr ↦ ?_⟩
    refine Finset.le_inf' Finset.univ_nonempty _ fun s _ ↦ ?_
    exact hR s r ((Finset.le_sup' R (Finset.mem_univ s)).trans hr)
  have hmax_top : Filter.Tendsto α_max Filter.atTop Filter.atTop := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨R, hR⟩ := Filter.tendsto_atTop_atTop.mp (hα₂ s₀).tendsto_atTop B
    refine ⟨R, fun r hr ↦ ?_⟩
    exact (hR r hr).trans (Finset.le_sup' (fun s ↦ α₂ s r) (Finset.mem_univ s₀))
  refine ⟨α_min, α_max, ⟨⟨hmin_cont, hmin_zero, hmin_strict⟩, hmin_top⟩,
    ⟨⟨hmax_cont, hmax_zero, hmax_strict⟩, hmax_top⟩, fun s x ↦ ⟨?_, ?_⟩⟩
  · exact (Finset.inf'_le (fun s' ↦ α₁ s' ‖x‖) (Finset.mem_univ s)).trans (hb s x).1
  · exact (hb s x).2.trans (Finset.le_sup' (fun s' ↦ α₂ s' ‖x‖) (Finset.mem_univ s))

/-- **Path-complete Lyapunov UGAS theorem**: if `(V, γ)` is a path-complete Lyapunov function on a
finite-vertex graph `G` with strict contraction rate `1 < γ`, then `F` is uniformly globally
asymptotically stable. -/
theorem IsPathCompleteLyapunov.isSwitchedUGAS {S : Type u} {α : Type v} {E : Type*}
    [NormedAddCommGroup E] [Finite S] {G : LabeledDigraph S α} {V : S → E → ℝ} {γ : ℝ}
    {F : α → E → E} (hV : IsPathCompleteLyapunov G V γ F) (hγ : 1 < γ) :
    IsSwitchedUGAS F := by
  have : Nonempty S := hV.1.nonempty
  obtain ⟨α_min, α_max, hα_min, hα_max, hunif⟩ := exists_uniform_classKInf_bounds hV.2.2.1
  have htraj_bound : ∀ (x₀ : E) (σ : ℕ → α) (k : ℕ),
      α_min ‖switchedTrajectory F σ x₀ k‖ ≤ (γ⁻¹) ^ k * α_max ‖x₀‖ := by
    intro x₀ σ k
    let w : List α := List.ofFn (fun j : Fin k ↦ σ j.1)
    obtain ⟨s, hs⟩ := LabeledDigraph.isPathComplete_iff.mp hV.1 w
    have hwalk := isPathCompleteLyapunov_walk_bound hV hs x₀
    have hw_len : w.length = k := List.length_ofFn
    have hword : switchedWordApply F w x₀ = switchedTrajectory F σ x₀ k :=
      switchedWordApply_ofFn F (fun j : Fin k ↦ σ j.1) σ (fun _ ↦ rfl) x₀
    rw [hword] at hwalk
    have hpow_eq : γ ^ w.length = γ ^ k := by rw [hw_len]
    rw [hpow_eq] at hwalk
    have hγ_pos : 0 < γ ^ k := pow_pos (zero_lt_one.trans hγ) k
    have h1 : γ ^ k * α_min ‖switchedTrajectory F σ x₀ k‖ ≤ α_max ‖x₀‖ := by
      calc γ ^ k * α_min ‖switchedTrajectory F σ x₀ k‖
          ≤ γ ^ k * V (s (Fin.last w.length)) (switchedTrajectory F σ x₀ k) :=
            mul_le_mul_of_nonneg_left (hunif _ _).1 hγ_pos.le
        _ ≤ V (s 0) x₀ := hwalk
        _ ≤ α_max ‖x₀‖ := (hunif _ _).2
    rw [inv_pow, inv_mul_eq_div, le_div_iff₀' hγ_pos]
    exact h1
  refine ⟨fun ε hε ↦ ?_, fun r hr ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hδ_lt⟩ := hα_max.isClassK.exists_pos_forall_lt (hα_min.isClassK.pos hε)
    refine ⟨δ, hδ, fun x₀ σ hx₀ k ↦ ?_⟩
    have hinv_le : (γ⁻¹) ^ k ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hγ.le)
    have hlt_min : α_min ‖switchedTrajectory F σ x₀ k‖ < α_min ε := by
      calc α_min ‖switchedTrajectory F σ x₀ k‖
          ≤ (γ⁻¹) ^ k * α_max ‖x₀‖ := htraj_bound x₀ σ k
        _ ≤ 1 * α_max ‖x₀‖ :=
            mul_le_mul_of_nonneg_right hinv_le (hα_max.isClassK.nonneg (norm_nonneg x₀))
        _ = α_max ‖x₀‖ := one_mul _
        _ < α_min ε := hδ_lt ‖x₀‖ ⟨norm_nonneg x₀, hx₀⟩
    exact hα_min.isClassK.lt_of_apply_lt (norm_nonneg _) hε.le hlt_min
  · have hinv_lt : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ
    have htend : Filter.Tendsto (fun k : ℕ ↦ (γ⁻¹) ^ k * α_max r) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt).mul_const
        (α_max r)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend (α_min ε) (hα_min.isClassK.pos hε)
    refine ⟨K, fun x₀ σ hx₀ k hk ↦ ?_⟩
    have hKr : (γ⁻¹) ^ k * α_max r < α_min ε := by
      have hdist := hK k hk
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (by positivity) (hα_max.isClassK.nonneg hr.le))] at hdist
      exact hdist
    have hlt_min : α_min ‖switchedTrajectory F σ x₀ k‖ < α_min ε := by
      calc α_min ‖switchedTrajectory F σ x₀ k‖
          ≤ (γ⁻¹) ^ k * α_max ‖x₀‖ := htraj_bound x₀ σ k
        _ ≤ (γ⁻¹) ^ k * α_max r :=
            mul_le_mul_of_nonneg_left
              (hα_max.isClassK.monotoneOn (norm_nonneg x₀) hr.le hx₀) (by positivity)
        _ < α_min ε := hKr
    exact hα_min.isClassK.lt_of_apply_lt (norm_nonneg _) hε.le hlt_min

private lemma switchedWordApply_toEuclideanLin_rev {α : Type v} {n : ℕ}
    (B : α → Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (w : Fin k → α) (x : EuclideanSpace ℝ (Fin n)) :
    switchedWordApply (fun i z ↦ Matrix.toEuclideanLin (B i) z) (List.ofFn w) x =
      Matrix.toEuclideanLin (List.ofFn fun j : Fin k ↦ B (w j.rev)).prod x := by
  induction k generalizing x with
  | zero =>
    simp [Matrix.toEuclideanLin]
  | succ k ih =>
    rw [List.ofFn_succ, switchedWordApply_cons, ih]
    have hrev : (List.ofFn fun j : Fin (k + 1) ↦ B (w j.rev)) =
        (List.ofFn fun j : Fin k ↦ B (w j.rev.succ)) ++ [B (w 0)] := by
      rw [List.ofFn_succ']
      simp [Fin.rev_castSucc, Fin.rev_last]
    rw [hrev, List.prod_append, List.prod_singleton]
    ext p
    simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

/-- **Path-complete Lyapunov joint spectral radius upper bound**: if `(V, 1)` is a path-complete
Lyapunov function on a finite-vertex graph `G` for the scaled matrix family `r⁻¹ • A` (`r > 0`),
then `Matrix.jointSpectralRadius (Set.range A) ≤ r`. -/
theorem IsPathCompleteLyapunov.jointSpectralRadius_le {S : Type u} {α : Type v} [Finite S]
    {n : ℕ} {G : LabeledDigraph S α} {V : S → EuclideanSpace ℝ (Fin n) → ℝ}
    {A : α → Matrix (Fin n) (Fin n) ℝ} {r : ℝ} (hr : 0 < r)
    (hV : IsPathCompleteLyapunov G V 1
      (fun i (x : EuclideanSpace ℝ (Fin n)) ↦ Matrix.toEuclideanLin (r⁻¹ • A i) x)) :
    Matrix.jointSpectralRadius (Set.range A) ≤ r := by
  by_cases hn : n = 0
  · subst hn
    rw [Matrix.jointSpectralRadius_of_isEmpty]
    exact hr.le
  by_cases hα : IsEmpty α
  · have hrange : Set.range A = ∅ := Set.range_eq_empty A
    rw [hrange, Matrix.jointSpectralRadius_empty]
    exact hr.le
  by_cases hSb : Bornology.IsBounded (Set.range A)
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have : Nonempty α := not_isEmpty_iff.mp hα
    have : Nonempty S := hV.1.nonempty
    obtain ⟨α_min, α_max, hα_min, hα_max, hunif⟩ := exists_uniform_classKInf_bounds hV.2.2.1
    let B : α → Matrix (Fin n) (Fin n) ℝ := fun i ↦ r⁻¹ • A i
    have hrangeB : r⁻¹ • Set.range A = Set.range B := by
      ext M
      simp only [B, Set.mem_smul_set, Set.mem_range]
      exact ⟨fun ⟨_, ⟨i, rfl⟩, hEq⟩ ↦ ⟨i, hEq⟩, fun ⟨i, hEq⟩ ↦ ⟨A i, ⟨i, rfl⟩, hEq⟩⟩
    have hBb : Bornology.IsBounded (Set.range B) := by
      obtain ⟨M, hM⟩ := (Matrix.isBounded_iff_bddAbove_linfty_opNorm (Set.range A)).mp hSb
      refine (Matrix.isBounded_iff_bddAbove_linfty_opNorm (Set.range B)).mpr ⟨|r⁻¹| * max M 0, ?_⟩
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      dsimp [B]
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hM ⟨A i, ⟨i, rfl⟩, rfl⟩).trans (le_max_left M 0))
        (abs_nonneg _)
    let C : ℝ := Dynamics.invClassKInf α_min hα_min (α_max 1)
    have hC_nn : 0 ≤ C :=
      Dynamics.invClassKInf_mem_Ici hα_min (hα_max.isClassK.nonneg zero_le_one)
    have hprod_norm : ∀ (k : ℕ) (f : Fin k → Matrix (Fin n) (Fin n) ℝ),
        (∀ j, f j ∈ Set.range B) → ‖(List.ofFn f).prod‖ ≤ (n : ℝ) * C := by
      intro k f hf
      choose u hu using hf
      let w : Fin k → α := fun j ↦ u j.rev
      obtain ⟨s, hs⟩ := LabeledDigraph.isPathComplete_iff.mp hV.1 (List.ofFn w)
      have hcol : ∀ q : Fin n,
          ‖Matrix.toEuclideanLin (List.ofFn f).prod (EuclideanSpace.single q 1)‖ ≤ C := by
        intro q
        let eq_vec : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single q 1
        have heq_norm : ‖eq_vec‖ = 1 := by
          simp [eq_vec, PiLp.norm_single]
        have hwalk := isPathCompleteLyapunov_walk_bound hV hs eq_vec
        simp only [one_pow, one_mul] at hwalk
        have happ : switchedWordApply (fun i z ↦ Matrix.toEuclideanLin (B i) z)
            (List.ofFn w) eq_vec =
            Matrix.toEuclideanLin (List.ofFn f).prod eq_vec := by
          rw [switchedWordApply_toEuclideanLin_rev B w eq_vec]
          congr 2
          ext j
          simp [w, hu]
        rw [happ] at hwalk
        have hα_le : α_min ‖Matrix.toEuclideanLin (List.ofFn f).prod eq_vec‖ ≤ α_max 1 := by
          calc α_min ‖Matrix.toEuclideanLin (List.ofFn f).prod eq_vec‖
              ≤ V (s (Fin.last (List.ofFn w).length))
                  (Matrix.toEuclideanLin (List.ofFn f).prod eq_vec) := (hunif _ _).1
            _ ≤ V (s 0) eq_vec := hwalk
            _ ≤ α_max ‖eq_vec‖ := (hunif _ _).2
            _ = α_max 1 := by rw [heq_norm]
        exact Dynamics.le_invClassKInf_of_le hα_min (norm_nonneg _)
          (hα_max.isClassK.nonneg zero_le_one) hα_le
      rw [Matrix.linfty_opNorm_def]
      let M_nn : NNReal := ⟨(n : ℝ) * C, mul_nonneg (Nat.cast_nonneg n) hC_nn⟩
      change ((Finset.univ.sup fun p : Fin n ↦
        ∑ q : Fin n, ‖(List.ofFn f).prod p q‖₊ : NNReal) : ℝ) ≤ (M_nn : ℝ)
      rw [NNReal.coe_le_coe]
      refine Finset.sup_le fun p _ ↦ ?_
      rw [← NNReal.coe_le_coe, NNReal.coe_sum]
      change (∑ q : Fin n, (‖(List.ofFn f).prod p q‖₊ : ℝ)) ≤ (n : ℝ) * C
      calc ∑ q : Fin n, (‖(List.ofFn f).prod p q‖₊ : ℝ)
          ≤ ∑ _q : Fin n, C := by
            refine Finset.sum_le_sum fun q _ ↦ ?_
            have hentry : ((List.ofFn f).prod p q) =
                (Matrix.toEuclideanLin (List.ofFn f).prod (EuclideanSpace.single q 1)).ofLp p := by
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
            rw [coe_nnNorm, hentry]
            exact (PiLp.norm_apply_le _ p).trans (hcol q)
        _ = (n : ℝ) * C := by simp
    have hsup_le : ∀ k : ℕ, 0 < k → Matrix.jointProductOpNormSup (Set.range B) k ≤ (n : ℝ) * C := by
      intro k hk
      rw [Matrix.jointProductOpNormSup_def]
      obtain ⟨B₀, hB₀⟩ := Set.range_nonempty B
      refine csSup_le ⟨‖(List.ofFn fun _ : Fin k ↦ B₀).prod‖,
        ‹Nonempty (Fin n)›, Set.range_nonempty B, hBb, fun _ ↦ B₀, fun _ ↦ hB₀, rfl⟩ ?_
      rintro _ ⟨_, _, _, f, hf, rfl⟩
      exact hprod_norm k f hf
    have hJSR_B : Matrix.jointSpectralRadius (Set.range B) ≤ 1 := by
      have hlim := Matrix.tendsto_jointSpectralRadius_opNorm (Set.range B)
      by_cases hnC : (n : ℝ) * C = 0
      · refine le_of_tendsto_of_tendsto hlim tendsto_const_nhds ?_
        filter_upwards [Filter.eventually_gt_atTop 0] with k hk
        have h0 : Matrix.jointProductOpNormSup (Set.range B) k = 0 :=
          le_antisymm (hnC ▸ hsup_le k hk) (Matrix.jointProductOpNormSup_nonneg _ k)
        rw [h0, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hk.ne'))]
        exact zero_le_one
      · have hnC_pos : 0 < (n : ℝ) * C := lt_of_le_of_ne
          (mul_nonneg (Nat.cast_nonneg n) hC_nn) (Ne.symm hnC)
        have hlim_rhs : Filter.Tendsto (fun k : ℕ ↦ ((n : ℝ) * C) ^ (k : ℝ)⁻¹)
            Filter.atTop (nhds 1) := by
          simpa [Function.comp_def] using
            (Real.continuousAt_const_rpow hnC_pos.ne').tendsto.comp
              tendsto_inv_atTop_nhds_zero_nat
        refine le_of_tendsto_of_tendsto hlim hlim_rhs ?_
        filter_upwards [Filter.eventually_gt_atTop 0] with k hk
        exact Real.rpow_le_rpow (Matrix.jointProductOpNormSup_nonneg _ k)
          (hsup_le k hk) (by positivity)
    rw [← hrangeB, Matrix.jointSpectralRadius_smul, abs_of_pos (inv_pos.mpr hr)] at hJSR_B
    exact ((inv_mul_le_iff₀ hr).mp hJSR_B).trans_eq (mul_one r)
  · rw [Matrix.jointSpectralRadius_of_not_isBounded hSb]
    exact hr.le

end PathCompleteLyapunov

/-! ### 4. Preorder Relation and Equivalence with Graph Simulation -/

section PreorderAndSimulation

/-- Preorder relation `G₁ ⪯_{(Γ, 𝒱, ℱ)} G₂` on labeled directed graphs over alphabet `α`: whenever a
switched system `F : α → E → E` with `∀ i, F i ∈ ℱ` admits an admissible PCLF `(V₁, γ)` on `G₁`
with `γ ∈ Γ` and `V₁ s ∈ 𝒱`, it also admits an admissible PCLF `(V₂, γ)` on `G₂` with the same
decay rate `γ` and template `𝒱`. -/
def GraphPreorder {S₁ : Type u} {S₂ : Type w} {α : Type v} {E : Type*} [NormedAddCommGroup E]
    (G₁ : LabeledDigraph S₁ α) (G₂ : LabeledDigraph S₂ α)
    (Γ : Set ℝ) (𝒱 : Set (E → ℝ)) (ℱ : Set (E → E)) : Prop :=
  ∀ F : α → E → E, (∀ i : α, F i ∈ ℱ) →
    (∃ (V₁ : S₁ → E → ℝ) (γ : ℝ), γ ∈ Γ ∧ IsAdmissiblePCLF G₁ 𝒱 V₁ γ F) →
    (∃ (V₂ : S₂ → E → ℝ) (γ : ℝ), γ ∈ Γ ∧ IsAdmissiblePCLF G₂ 𝒱 V₂ γ F)

@[simp, grind =]
theorem graphPreorder_iff {S₁ : Type u} {S₂ : Type w} {α : Type v} {E : Type*}
    [NormedAddCommGroup E] {G₁ : LabeledDigraph S₁ α} {G₂ : LabeledDigraph S₂ α}
    {Γ : Set ℝ} {𝒱 : Set (E → ℝ)} {ℱ : Set (E → E)} :
    GraphPreorder G₁ G₂ Γ 𝒱 ℱ ↔
      ∀ F : α → E → E, (∀ i : α, F i ∈ ℱ) →
        (∃ (V₁ : S₁ → E → ℝ) (γ : ℝ), γ ∈ Γ ∧ IsAdmissiblePCLF G₁ 𝒱 V₁ γ F) →
        (∃ (V₂ : S₂ → E → ℝ) (γ : ℝ), γ ∈ Γ ∧ IsAdmissiblePCLF G₂ 𝒱 V₂ γ F) :=
  Iff.rfl

theorem graphPreorder_def {S₁ : Type u} {S₂ : Type w} {α : Type v} {E : Type*}
    [NormedAddCommGroup E] (G₁ : LabeledDigraph S₁ α) (G₂ : LabeledDigraph S₂ α)
    (Γ : Set ℝ) (𝒱 : Set (E → ℝ)) (ℱ : Set (E → E)) :
    GraphPreorder G₁ G₂ Γ 𝒱 ℱ =
      (∀ F : α → E → E, (∀ i : α, F i ∈ ℱ) →
        (∃ (V₁ : S₁ → E → ℝ) (γ : ℝ), γ ∈ Γ ∧ IsAdmissiblePCLF G₁ 𝒱 V₁ γ F) →
        (∃ (V₂ : S₂ → E → ℝ) (γ : ℝ), γ ∈ Γ ∧ IsAdmissiblePCLF G₂ 𝒱 V₂ γ F)) :=
  propext graphPreorder_iff

/-- Reflexivity of `Control.GraphPreorder`. -/
theorem GraphPreorder.refl {S : Type u} {α : Type v} {E : Type*} [NormedAddCommGroup E]
    (G : LabeledDigraph S α) (Γ : Set ℝ) (𝒱 : Set (E → ℝ)) (ℱ : Set (E → E)) :
    GraphPreorder G G Γ 𝒱 ℱ :=
  fun _ _ h ↦ h

/-- Transitivity of `Control.GraphPreorder`. -/
theorem GraphPreorder.trans {S₁ : Type u} {S₂ : Type w} {S₃ : Type*} {α : Type v} {E : Type*}
    [NormedAddCommGroup E] {G₁ : LabeledDigraph S₁ α} {G₂ : LabeledDigraph S₂ α}
    {G₃ : LabeledDigraph S₃ α} {Γ : Set ℝ} {𝒱 : Set (E → ℝ)} {ℱ : Set (E → E)}
    (h₁₂ : GraphPreorder G₁ G₂ Γ 𝒱 ℱ) (h₂₃ : GraphPreorder G₂ G₃ Γ 𝒱 ℱ) :
    GraphPreorder G₁ G₃ Γ 𝒱 ℱ :=
  fun F hF h₁ ↦ h₂₃ F hF (h₁₂ F hF h₁)

/-- If `G₁` simulates `G₂` and `G₂` is path-complete, then `G₁ ⪯_{(Γ, 𝒱, ℱ)} G₂` for every
choice of rate set `Γ`, template `𝒱`, and map family `ℱ`. -/
theorem GraphPreorder.of_simulates {S₁ : Type u} {S₂ : Type w} {α : Type v} {E : Type*}
    [NormedAddCommGroup E] {G₁ : LabeledDigraph S₁ α} {G₂ : LabeledDigraph S₂ α}
    (hsim : G₁.Simulates G₂) (hG₂ : G₂.IsPathComplete)
    (Γ : Set ℝ) (𝒱 : Set (E → ℝ)) (ℱ : Set (E → E)) :
    GraphPreorder G₁ G₂ Γ 𝒱 ℱ := by
  rintro F _ ⟨V₁, γ, hγ, ⟨_, hγ_pos, hcand, hdec⟩, hmem⟩
  obtain ⟨R, hR⟩ := LabeledDigraph.simulates_iff.mp hsim
  refine ⟨fun s ↦ V₁ (R s), γ, hγ, ⟨hG₂, hγ_pos, fun s ↦ hcand (R s), ?_⟩, fun s ↦ hmem (R s)⟩
  exact fun a b i hab x ↦ hdec (R a) (R b) i (hR a b i hab) x

/-- If `G₁` is path-complete on a finite vertex set `S₁` and `G₁ ⪯_{(\{1\}, 𝒱, ℱ)} G₂` holds
for all templates `𝒱` and map families `ℱ` on `ℝ^{|S₁| + 1}`, then `G₁` simulates `G₂`. -/
theorem simulates_of_forall_graphPreorder {S₁ : Type u} {S₂ : Type w} {α : Type v} [Finite S₁]
    {G₁ : LabeledDigraph S₁ α} {G₂ : LabeledDigraph S₂ α} (hG₁ : G₁.IsPathComplete)
    (hord : ∀ (𝒱 : Set (EuclideanSpace ℝ (Fin (Nat.card S₁ + 1)) → ℝ))
      (ℱ : Set (EuclideanSpace ℝ (Fin (Nat.card S₁ + 1)) →
        EuclideanSpace ℝ (Fin (Nat.card S₁ + 1)))),
      GraphPreorder G₁ G₂ {1} 𝒱 ℱ) :
    G₁.Simulates G₂ := by
  classical
  have : Fintype S₁ := Fintype.ofFinite S₁
  have : Nonempty S₁ := hG₁.nonempty
  let m : ℕ := Nat.card S₁
  have hm_eq : m = Fintype.card S₁ := Nat.card_eq_fintype_card
  have hm_pos : 0 < m := by
    rw [hm_eq]
    exact Fintype.card_pos
  let e : S₁ ≃ Fin m := (Fintype.equivFin S₁).trans (finCongr hm_eq.symm)
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let coord : S₁ → E → ℝ := fun s x ↦ x.ofLp (Fin.castSucc (e s))
  let V₁ : S₁ → E → ℝ := fun s x ↦ ‖x‖ ^ 2 + (coord s x) ^ 2
  have hV₁_cand : ∀ s : S₁, IsCandidateLyapunov (V₁ s) := by
    intro s
    have hcoord_cont : Continuous (coord s) :=
      (continuous_apply (Fin.castSucc (e s))).comp (PiLp.continuous_ofLp 2 _)
    refine ⟨(continuous_norm.pow 2).add (hcoord_cont.pow 2), by simp [V₁, coord],
      fun x ↦ add_nonneg (sq_nonneg _) (sq_nonneg _),
      fun x hx ↦ add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hx)) (sq_nonneg _),
      fun r : ℝ ↦ r ^ 2, fun r : ℝ ↦ 2 * r ^ 2,
      ODE.isClassKInf_pow two_ne_zero, (ODE.isClassKInf_pow two_ne_zero).const_mul two_pos,
      fun x ↦ ⟨by dsimp [V₁]; linarith [sq_nonneg (coord s x)], ?_⟩⟩
    have hcoord_le : |coord s x| ≤ ‖x‖ := PiLp.norm_apply_le x (Fin.castSucc (e s))
    have hcoord_sq : (coord s x) ^ 2 ≤ ‖x‖ ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg x)])
    dsimp [V₁]
    linarith
  let inSet : S₁ → α → Finset S₁ := fun b i ↦ Finset.univ.filter (fun u : S₁ ↦ G₁.adj u b i)
  let zVal : S₁ → α → E → ℝ := fun b i x ↦
    if h : (inSet b i).Nonempty then (inSet b i).inf' h (fun u ↦ |coord u x|) else ‖x‖
  have hzVal_bounds : ∀ (b : S₁) (i : α) (x : E), 0 ≤ zVal b i x ∧ zVal b i x ≤ ‖x‖ := by
    intro b i x
    dsimp [zVal]
    split_ifs with h
    · refine ⟨Finset.le_inf' h _ fun _ _ ↦ abs_nonneg _, ?_⟩
      obtain ⟨u₀, _⟩ := h
      exact (Finset.inf'_le (fun u ↦ |coord u x|) ‹u₀ ∈ inSet b i›).trans
        (PiLp.norm_apply_le x (Fin.castSucc (e u₀)))
    · exact ⟨norm_nonneg x, le_rfl⟩
  let c : ℝ := Real.sqrt (2 * ((m : ℝ) + 1))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = 2 * ((m : ℝ) + 1) := Real.sq_sqrt (by positivity)
  let yCoord : S₁ → α → E → ℝ := fun b i x ↦ zVal b i x / c
  let yLast : α → E → ℝ := fun i x ↦
    Real.sqrt (max 0 (‖x‖ ^ 2 - ∑ b : S₁, (yCoord b i x) ^ 2))
  let F : α → E → E := fun i x ↦
    WithLp.toLp 2 (Fin.lastCases (yLast i x) (fun j : Fin m ↦ yCoord (e.symm j) i x))
  have hF_coord : ∀ (b : S₁) (i : α) (x : E), coord b (F i x) = yCoord b i x := by
    intro b i x
    simp [coord, F, Fin.lastCases_castSucc]
  have hF_norm_sq : ∀ (i : α) (x : E), ‖F i x‖ ^ 2 = ‖x‖ ^ 2 := by
    intro i x
    have hsum_le : ∑ b : S₁, (yCoord b i x) ^ 2 ≤ ‖x‖ ^ 2 := by
      have hterm : ∀ b : S₁, (yCoord b i x) ^ 2 ≤ ‖x‖ ^ 2 / (2 * ((m : ℝ) + 1)) := by
        intro b
        dsimp [yCoord]
        rw [div_pow, hc_sq]
        have hz := hzVal_bounds b i x
        have hz_sq : (zVal b i x) ^ 2 ≤ ‖x‖ ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg hz.1, abs_of_nonneg (norm_nonneg x)]; exact hz.2)
        exact div_le_div_of_nonneg_right hz_sq (by positivity)
      calc ∑ b : S₁, (yCoord b i x) ^ 2
          ≤ ∑ _b : S₁, ‖x‖ ^ 2 / (2 * ((m : ℝ) + 1)) := Finset.sum_le_sum fun b _ ↦ hterm b
        _ = (m : ℝ) * (‖x‖ ^ 2 / (2 * ((m : ℝ) + 1))) := by simp [m]
        _ ≤ ‖x‖ ^ 2 := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith [sq_nonneg ‖x‖]
    have hnorm_def : ‖F i x‖ ^ 2 =
        (∑ j : Fin m, (yCoord (e.symm j) i x) ^ 2) + (yLast i x) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      simp [F, Fin.lastCases_castSucc, Fin.lastCases_last, Real.norm_eq_abs, sq_abs]
    have hreidx : (∑ j : Fin m, (yCoord (e.symm j) i x) ^ 2) = ∑ b : S₁, (yCoord b i x) ^ 2 :=
      Equiv.sum_comp e.symm (fun b : S₁ ↦ (yCoord b i x) ^ 2)
    have hlast_sq : (yLast i x) ^ 2 = ‖x‖ ^ 2 - ∑ b : S₁, (yCoord b i x) ^ 2 := by
      dsimp [yLast]
      rw [Real.sq_sqrt (le_max_left _ _), max_eq_right (sub_nonneg.mpr hsum_le)]
    rw [hnorm_def, hreidx, hlast_sq]
    ring
  have hF_edge : ∀ (a b : S₁) (i : α), G₁.adj a b i → ∀ x : E, V₁ b (F i x) ≤ V₁ a x := by
    intro a b i hab x
    have ha_mem : a ∈ inSet b i := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
    have hne : (inSet b i).Nonempty := ⟨a, ha_mem⟩
    have hz_le : zVal b i x ≤ |coord a x| := by
      simp only [zVal, hne, ↓reduceDIte]
      exact Finset.inf'_le (fun u ↦ |coord u x|) ha_mem
    have hz_nn : 0 ≤ zVal b i x := (hzVal_bounds b i x).1
    have hy_sq : (yCoord b i x) ^ 2 ≤ (coord a x) ^ 2 := by
      dsimp [yCoord]
      rw [div_pow, hc_sq]
      have hz_sq : (zVal b i x) ^ 2 ≤ (coord a x) ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_nonneg hz_nn])
      have hc_ge_one : (1 : ℝ) ≤ 2 * ((m : ℝ) + 1) := by
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      calc (zVal b i x) ^ 2 / (2 * ((m : ℝ) + 1))
          ≤ (coord a x) ^ 2 / (2 * ((m : ℝ) + 1)) :=
            div_le_div_of_nonneg_right hz_sq (by positivity)
        _ ≤ (coord a x) ^ 2 / 1 :=
            div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one hc_ge_one
        _ = (coord a x) ^ 2 := div_one _
    dsimp [V₁]
    rw [hF_norm_sq, hF_coord]
    linarith
  have hF_nonedge : ∀ (a b : S₁) (i : α), ¬ G₁.adj a b i →
      ∃ x : E, V₁ a x < V₁ b (F i x) := by
    intro a b i hnot
    let xa : E := WithLp.toLp 2
      (Fin.lastCases 1 (fun j : Fin m ↦ if e.symm j = a then 0 else 1))
    refine ⟨xa, ?_⟩
    have hxa_a : coord a xa = 0 := by
      simp [coord, xa, Fin.lastCases_castSucc]
    have hxa_ne : ∀ u : S₁, u ≠ a → coord u xa = 1 := by
      intro u hu
      simp [coord, xa, Fin.lastCases_castSucc, hu]
    have hxa_norm_ge : 1 ≤ ‖xa‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      have hnonneg : 0 ≤ ∑ j : Fin m, ‖xa.ofLp j.castSucc‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hlast : ‖xa.ofLp (Fin.last m)‖ ^ 2 = 1 := by
        simp [xa, Fin.lastCases_last]
      linarith
    have hz_pos : 0 < zVal b i xa := by
      dsimp [zVal]
      split_ifs with hne
      · obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := Finset.exists_mem_eq_inf' hne (fun u ↦ |coord u xa|)
        rw [hu₀_eq]
        have hu_ne : u₀ ≠ a := fun heq ↦ hnot (heq ▸ (Finset.mem_filter.mp hu₀_mem).2)
        rw [hxa_ne u₀ hu_ne, abs_one]
        exact zero_lt_one
      · exact norm_pos_iff.mpr fun h0 ↦ by
          rw [h0, norm_zero] at hxa_norm_ge
          norm_num at hxa_norm_ge
    have hy_pos : 0 < (yCoord b i xa) ^ 2 := sq_pos_of_pos (div_pos hz_pos hc_pos)
    dsimp [V₁]
    rw [hF_norm_sq, hF_coord, hxa_a]
    linarith
  have hPCLF₁ : IsAdmissiblePCLF G₁ (Set.range V₁) V₁ 1 F := by
    refine ⟨⟨hG₁, zero_lt_one, hV₁_cand, fun a b i hab x ↦ ?_⟩, fun s ↦ ⟨s, rfl⟩⟩
    rw [one_mul]
    exact hF_edge a b i hab x
  obtain ⟨V₂, γ, hγ_mem, hPCLF₂, hV₂_mem⟩ :=
    hord (Set.range V₁) (Set.range F) F (fun i ↦ ⟨i, rfl⟩) ⟨V₁, 1, rfl, hPCLF₁⟩
  rw [Set.mem_singleton_iff] at hγ_mem
  subst hγ_mem
  choose R hR using fun s : S₂ ↦ hV₂_mem s
  rw [LabeledDigraph.simulates_iff]
  refine ⟨R, fun a b i hab ↦ ?_⟩
  by_contra hnot
  obtain ⟨x, hx_lt⟩ := hF_nonedge (R a) (R b) i hnot
  have hdec := hPCLF₂.2.2.2 a b i hab x
  rw [one_mul, ← hR a, ← hR b] at hdec
  linarith

end PreorderAndSimulation

/-! ### 5. Forward Compositional Closure and Converse Lyapunov Theorem -/

section ConverseLyapunov

/-- Forward compositional closure of `V₀ : E → ℝ` under a switched family `F : α → E → E`: the
set of functions `x ↦ V₀ (switchedWordApply F w x)` as `w` ranges over all finite words
`w : List α` (including the empty word `w = []`, yielding `V₀`). -/
def forwardCompositionalClosure {α : Type v} {E : Type*} (V₀ : E → ℝ) (F : α → E → E) :
    Set (E → ℝ) :=
  {V | ∃ w : List α, V = fun x ↦ V₀ (switchedWordApply F w x)}

theorem forwardCompositionalClosure_def {α : Type v} {E : Type*} (V₀ : E → ℝ) (F : α → E → E) :
    forwardCompositionalClosure V₀ F =
      {V | ∃ w : List α, V = fun x ↦ V₀ (switchedWordApply F w x)} := by
  ext V
  rfl

@[simp, grind =]
theorem mem_forwardCompositionalClosure_iff {α : Type v} {E : Type*}
    {V₀ V : E → ℝ} {F : α → E → E} :
    V ∈ forwardCompositionalClosure V₀ F ↔
      ∃ w : List α, V = fun x ↦ V₀ (switchedWordApply F w x) :=
  Iff.rfl

private def wordLinearEquiv {α : Type v} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : α → (E ≃L[ℝ] E)) : List α → (E ≃L[ℝ] E)
  | [] => ContinuousLinearEquiv.refl ℝ E
  | i :: w => (A i).trans (wordLinearEquiv A w)

private lemma wordLinearEquiv_apply {α : Type v} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : α → (E ≃L[ℝ] E)) (w : List α) (x : E) :
    wordLinearEquiv A w x = switchedWordApply (fun i z ↦ A i z) w x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => simp [wordLinearEquiv, ih]

private def expandedWordGraph (α : Type v) (K : ℕ) :
    LabeledDigraph {u : List α // u.length < K} α where
  adj a b i := a.1 = i :: b.1 ∨ (a.1 = [] ∧ b.1.length + 1 = K)

private lemma expandedWordGraph_isPathComplete (α : Type v) {K : ℕ} (hK : 1 ≤ K) :
    (expandedWordGraph α K).IsPathComplete := by
  let S := {u : List α // u.length < K}
  let sEmpty : S := ⟨[], by simp only [List.length_nil]; omega⟩
  suffices hmain : ∀ (n : ℕ) (w : List α), w.length = n →
      ∃ s : Fin (w.length + 1) → S,
        (expandedWordGraph α K).IsWalk w s ∧ s (Fin.last w.length) = sEmpty by
    rw [LabeledDigraph.isPathComplete_iff]
    intro w
    obtain ⟨s, hs, _⟩ := hmain w.length w rfl
    exact ⟨s, hs⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hw_len
    by_cases hlt : w.length < K
    · refine ⟨fun r ↦ ⟨w.drop r.1, by simp; omega⟩, LabeledDigraph.isWalk_iff.mpr fun j ↦ ?_, ?_⟩
      · left
        dsimp [expandedWordGraph]
        exact List.drop_eq_getElem_cons j.2
      · apply Subtype.ext
        simp [sEmpty]
    · have hge : K ≤ w.length := Nat.not_lt.mp hlt
      let m : ℕ := w.length - K
      have hm_lt : m < n := by omega
      let w₁ : List α := w.take m
      let w₂ : List α := w.drop m
      have hw₁_len : w₁.length = m := by simp [w₁]; omega
      have hw₂_len : w₂.length = K := by simp [w₂]; omega
      have hw_split : w₁ ++ w₂ = w := List.take_append_drop m w
      obtain ⟨s₁, hs₁_walk, hs₁_end⟩ := ih m hm_lt w₁ hw₁_len
      have hs₁ := LabeledDigraph.isWalk_iff.mp hs₁_walk
      have hw₂_ne : w₂ ≠ [] := by intro h; simp [h] at hw₂_len; omega
      let i₀ : α := w₂[0]'(by omega)
      let u : List α := w₂.tail
      have hu_len : u.length = K - 1 := by simp [u, hw₂_len]
      have hw₂_eq : i₀ :: u = w₂ := by
        simpa [i₀, u, List.head_eq_getElem] using List.cons_head_tail hw₂_ne
      let s₂ : Fin (w₂.length + 1) → S := fun r ↦
        if hr0 : r.1 = 0 then sEmpty else ⟨u.drop (r.1 - 1), by simp [u]; omega⟩
      have hs₂_zero : s₂ 0 = sEmpty := by simp [s₂]
      have hs₂_end : s₂ (Fin.last w₂.length) = sEmpty := by
        apply Subtype.ext
        dsimp [s₂, sEmpty]
        split_ifs
        · rfl
        · simp [hw₂_len, hu_len]
      have hs₂_walk : ∀ j : Fin w₂.length,
          (expandedWordGraph α K).adj (s₂ j.castSucc) (s₂ j.succ) w₂[j] := by
        rintro ⟨_ | k, hk⟩
        · right
          have hs_prev : (s₂ (⟨0, hk⟩ : Fin w₂.length).castSucc).1 = [] := by
            simp [s₂, sEmpty]
          have hs_next : (s₂ (⟨0, hk⟩ : Fin w₂.length).succ).1 = u := by
            simp [s₂]
          rw [hs_prev, hs_next, hu_len]
          exact ⟨rfl, by omega⟩
        · left
          have hs_prev : (s₂ ⟨k + 1, Nat.lt_succ_of_lt hk⟩).1 = u.drop k := by
            simp [s₂]
          have hs_next : (s₂ ⟨k + 1 + 1, Nat.succ_lt_succ hk⟩).1 = u.drop (k + 1) := by
            simp [s₂]
          have hk_tail : k < u.length := by omega
          have hw_val : w₂[k + 1] = u[k]'hk_tail := by
            have hget := congrArg (fun l : List α ↦ l[k + 1]?) hw₂_eq
            simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem hk_tail,
              List.getElem?_eq_getElem hk] at hget
            exact (Option.some.inj hget).symm
          dsimp [expandedWordGraph]
          rw [hs_prev, hs_next, hw_val]
          exact List.drop_eq_getElem_cons hk_tail
      let s : Fin (w.length + 1) → S := fun r ↦
        if hr : r.1 ≤ w₁.length then s₁ ⟨r.1, Nat.lt_succ_of_le hr⟩
        else s₂ ⟨r.1 - w₁.length, by omega⟩
      refine ⟨s, LabeledDigraph.isWalk_iff.mpr fun j ↦ ?_, ?_⟩
      · by_cases hj_lt : j.1 < w₁.length
        · have hw_val : w[j] = w₁[j.1]'hj_lt := by
            have hget := congrArg (fun l : List α ↦ l[j.1]?) hw_split
            rw [List.getElem?_append_left hj_lt, List.getElem?_eq_getElem hj_lt,
              List.getElem?_eq_getElem j.2] at hget
            exact (Option.some.inj hget).symm
          have hs_prev : s j.castSucc = s₁ ⟨j.1, Nat.lt_succ_of_le hj_lt.le⟩ := by
            simp [s, hj_lt.le]
          have hs_next : s j.succ = s₁ ⟨j.1 + 1, Nat.lt_succ_of_le hj_lt⟩ := by
            simp [s, hj_lt]
          rw [hs_prev, hs_next, hw_val]
          exact hs₁ ⟨j.1, hj_lt⟩
        · have hj_ge : w₁.length ≤ j.1 := Nat.not_lt.mp hj_lt
          have hj₂_lt : j.1 - w₁.length < w₂.length := by omega
          have hw_val : w[j] = w₂[j.1 - w₁.length]'hj₂_lt := by
            have hget := congrArg (fun l : List α ↦ l[j.1]?) hw_split
            rw [List.getElem?_append_right hj_ge, List.getElem?_eq_getElem hj₂_lt,
              List.getElem?_eq_getElem j.2] at hget
            exact (Option.some.inj hget).symm
          have hs_prev : s j.castSucc = s₂ ⟨j.1 - w₁.length, Nat.lt_succ_of_le hj₂_lt.le⟩ := by
            by_cases heq : j.1 = w₁.length
            · have h1 : s j.castSucc = s₁ (Fin.last w₁.length) := by
                simp [s, heq, Fin.last]
              have h2 : s₂ ⟨j.1 - w₁.length, Nat.lt_succ_of_le hj₂_lt.le⟩ = s₂ 0 := by
                congr 1; ext; simp [heq]
              rw [h1, hs₁_end, h2, hs₂_zero]
            · simp [s, Nat.not_le_of_gt (lt_of_le_of_ne hj_ge (Ne.symm heq))]
          have hs_next : s j.succ = s₂ ⟨j.1 - w₁.length + 1, Nat.lt_succ_of_le hj₂_lt⟩ := by
            have hnot_le : ¬ j.1 + 1 ≤ w₁.length := by omega
            have hsub : j.1 + 1 - w₁.length = j.1 - w₁.length + 1 := by omega
            simp [s, hnot_le, hsub]
          rw [hs_prev, hs_next, hw_val]
          exact hs₂_walk ⟨j.1 - w₁.length, hj₂_lt⟩
      · have hnot_le : ¬ w.length ≤ w₁.length := by omega
        have hsub : w.length - w₁.length = w₂.length := by omega
        dsimp [s, Fin.last]
        split_ifs
        convert hs₂_end
        simp [Fin.last, hsub]

/-- **Converse path-complete Lyapunov theorem**: if `α` is finite and the origin is uniformly
globally asymptotically stable for a discrete-time switched system of invertible continuous linear
maps `A : α → (E ≃L[ℝ] E)`, then there exist a finite-vertex path-complete labeled digraph `G`,
vertex Lyapunov functions `V` in the forward compositional closure of `x ↦ ‖x‖ ^ 2`, a block
horizon `K ≥ 1`, a strict contraction constant `c ∈ [0, 1)`, and a common anchor vertex `s₀ : S`
certifying stability: `(V, 1)` is an admissible PCLF on `(G, F)` and every length-`K` word `w`
is realized by a closed walk `s` with `s 0 = s₀`, `s (Fin.last w.length) = s₀`, and
`V (s (Fin.last w.length)) (switchedWordApply F w x) ≤ c * V (s 0) x`. -/
theorem exists_pclf_compositionalClosure_of_isSwitchedUGAS
    {α : Type v} {E : Type*} [Finite α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : α → (E ≃L[ℝ] E))
    (hugas : IsSwitchedUGAS (fun i x ↦ A i x)) :
    ∃ (S : Type v) (_ : Finite S) (G : LabeledDigraph S α) (V : S → E → ℝ),
      IsAdmissiblePCLF G
        (forwardCompositionalClosure (fun x : E ↦ ‖x‖ ^ 2) (fun i x ↦ A i x))
        V 1 (fun i x ↦ A i x) ∧
      ∃ (K : ℕ) (c : ℝ) (s₀ : S), 0 < K ∧ 0 ≤ c ∧ c < 1 ∧
        ∀ (w : List α), w.length = K →
          ∃ s : Fin (w.length + 1) → S, G.IsWalk w s ∧
            s 0 = s₀ ∧ s (Fin.last w.length) = s₀ ∧
            ∀ x : E, V (s (Fin.last w.length))
              (switchedWordApply (fun i z ↦ A i z) w x) ≤ c * V (s 0) x := by
  let F : α → E → E := fun i x ↦ A i x
  obtain ⟨M, hM, ρ, hρ0, hρ1, huges⟩ :=
    IsSwitchedUGAS.isSwitchedUGES_of_continuousLinear (A := fun i ↦ (A i : E →L[ℝ] E)) hugas
  have htend : Filter.Tendsto (fun k : ℕ ↦ M * ρ ^ k) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul M
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  let K : ℕ := max K₀ 1
  have hK_pos : 1 ≤ K := le_max_right K₀ 1
  have hMK_lt : M * ρ ^ K < 1 := by
    have hdist := hK₀ K (le_max_left K₀ 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist
  let S := {u : List α // u.length < K}
  have hS_fin : Finite S := by
    have : Finite (Σ k : Fin K, (Fin k.1 → α)) := inferInstance
    refine Finite.of_injective
      (fun u : S ↦ (⟨⟨u.1.length, u.2⟩, fun j ↦ u.1[j.1]⟩ : Σ k : Fin K, (Fin k.1 → α))) ?_
    rintro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ heq
    apply Subtype.ext
    have hlist := congrArg (fun p : Σ k : Fin K, (Fin k.1 → α) ↦ List.ofFn p.2) heq
    simpa [List.ofFn_getElem] using hlist
  let G : LabeledDigraph S α := expandedWordGraph α K
  let V : S → E → ℝ := fun s x ↦ ‖switchedWordApply F s.1 x‖ ^ 2
  refine ⟨S, hS_fin, G, V,
    ⟨⟨expandedWordGraph_isPathComplete α hK_pos, zero_lt_one, fun s ↦ ?_, ?_⟩,
      fun s ↦ ⟨s.1, rfl⟩⟩, ?_⟩
  · have heq : V s = (fun z : E ↦ ‖z‖ ^ 2) ∘ (wordLinearEquiv A s.1) := by
      ext x; simp [V, F, wordLinearEquiv_apply]
    rw [heq]
    exact isCandidateLyapunov_norm_sq.comp_continuousLinearEquiv (wordLinearEquiv A s.1)
  · intro a b i hadj x
    rw [one_mul]
    rcases hadj with hcons | ⟨ha_nil, hb_len⟩
    · dsimp [V]; rw [hcons, switchedWordApply_cons]
    · have hw_len : (i :: b.1).length = K := by simpa using hb_len
      let w : Fin K → α := fun j ↦ (i :: b.1)[j.1]'(hw_len.symm ▸ j.2)
      have hw_ofFn : List.ofFn w = i :: b.1 :=
        List.ext_getElem (by simp [hw_len]) fun j _ _ ↦ by simp [w]
      let σ : ℕ → α := fun m ↦ if hm : m < K then w ⟨m, hm⟩ else i
      have happ : switchedWordApply F b.1 (F i x) = switchedTrajectory F σ x K := by
        rw [← switchedWordApply_cons, ← hw_ofFn]
        exact switchedWordApply_ofFn F w σ (fun j ↦ by simp [σ]) x
      have hnorm_le : ‖switchedWordApply F b.1 (F i x)‖ ≤ ‖x‖ := by
        rw [happ]
        calc ‖switchedTrajectory F σ x K‖
            ≤ M * ρ ^ K * ‖x‖ := huges x σ K
          _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hMK_lt.le (norm_nonneg x)
          _ = ‖x‖ := one_mul _
      dsimp [V]; rw [ha_nil, switchedWordApply_nil]
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  · let sEmpty : S := ⟨[], by simp only [List.length_nil]; omega⟩
    refine ⟨K, (M * ρ ^ K) ^ 2, sEmpty, hK_pos, sq_nonneg _, ?_, fun w hw_len ↦ ?_⟩
    · have hMK_nn : 0 ≤ M * ρ ^ K := mul_nonneg hM.le (pow_nonneg hρ0.le K)
      nlinarith
    · let wf : Fin K → α := fun j ↦ w[j.1]'(hw_len.symm ▸ j.2)
      have hwf_ofFn : List.ofFn wf = w :=
        List.ext_getElem (by simp [hw_len]) fun j _ _ ↦ by simp [wf]
      have hw_ne : w ≠ [] := by intro h; simp [h] at hw_len; omega
      let i₀ : α := w[0]'(by omega)
      let u : List α := w.tail
      have hu_len : u.length = K - 1 := by simp [u, hw_len]
      have hw_eq : i₀ :: u = w := by
        simpa [i₀, u, List.head_eq_getElem] using List.cons_head_tail hw_ne
      let s : Fin (w.length + 1) → S := fun r ↦
        if hr0 : r.1 = 0 then sEmpty else ⟨u.drop (r.1 - 1), by simp [u]; omega⟩
      have hs_zero : s 0 = sEmpty := by simp [s]
      have hs_last : s (Fin.last w.length) = sEmpty := by
        apply Subtype.ext
        dsimp [s, sEmpty, Fin.last]
        split_ifs
        · rfl
        · simp [hw_len, hu_len]
      refine ⟨s, LabeledDigraph.isWalk_iff.mpr fun j ↦ ?_, hs_zero, hs_last, fun x ↦ ?_⟩
      · rcases j with ⟨_ | k, hk⟩
        · right
          have hs_prev : (s (⟨0, hk⟩ : Fin w.length).castSucc).1 = [] := by simp [s, sEmpty]
          have hs_next : (s (⟨0, hk⟩ : Fin w.length).succ).1 = u := by simp [s]
          rw [hs_prev, hs_next, hu_len]
          exact ⟨rfl, by omega⟩
        · left
          have hs_prev : (s ⟨k + 1, Nat.lt_succ_of_lt hk⟩).1 = u.drop k := by simp [s]
          have hs_next : (s ⟨k + 1 + 1, Nat.succ_lt_succ hk⟩).1 = u.drop (k + 1) := by simp [s]
          have hk_tail : k < u.length := by omega
          have hw_val : w[k + 1]'hk = u[k]'hk_tail := by
            have hget := congrArg (fun l : List α ↦ l[k + 1]?) hw_eq
            simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem hk_tail,
              List.getElem?_eq_getElem hk] at hget
            exact (Option.some.inj hget).symm
          dsimp [G, expandedWordGraph]
          rw [hs_prev, hs_next, hw_val]
          exact List.drop_eq_getElem_cons hk_tail
      · let σ : ℕ → α := fun m ↦ if hm : m < K then wf ⟨m, hm⟩ else i₀
        have happ : switchedWordApply F w x = switchedTrajectory F σ x K := by
          rw [← hwf_ofFn]
          exact switchedWordApply_ofFn F wf σ (fun j ↦ by simp [σ]) x
        have hnorm_le : ‖switchedWordApply F w x‖ ≤ M * ρ ^ K * ‖x‖ := by
          rw [happ]; exact huges x σ K
        have h1 : ‖switchedWordApply F w x‖ ^ 2 ≤ (M * ρ ^ K * ‖x‖) ^ 2 := by
          refine sq_le_sq.mpr ?_
          have hmr_nn : 0 ≤ M * ρ ^ K * ‖x‖ :=
            mul_nonneg (mul_nonneg hM.le (pow_nonneg hρ0.le K)) (norm_nonneg x)
          rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hmr_nn]
        have hnorm_sq : ‖switchedWordApply F w x‖ ^ 2 ≤ (M * ρ ^ K) ^ 2 * ‖x‖ ^ 2 := by
          linarith [show (M * ρ ^ K * ‖x‖) ^ 2 = (M * ρ ^ K) ^ 2 * ‖x‖ ^ 2 by ring]
        dsimp [V]
        rw [hs_zero, hs_last]
        simpa [sEmpty, switchedWordApply_nil] using hnorm_sq

end ConverseLyapunov

end

end Control
