module

public import PaperLib.Probability.PointProcess.CountingIntensity.Basic
public import PaperLib.Probability.Martingale.Transform.Basic
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.Identity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Probability.Martingale.Centering

import PaperLib.Probability.Martingale.Transform.Isometry
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Multiplicative Operator Random Evolutions

Foundational deterministic and stochastic theory of Banach-space multiplicative operator random
evolutions (`V_L`, `V_R`), piecewise-classical Cauchy integral representations and uniqueness,
contractive norm monotonicity, compact-embedding tightness, and Bochner compensated martingales
with exact weak predictable quadratic variation.

## Main declarations

- `PaperLib.ProbabilityTheory.jumpArrival`, `PaperLib.ProbabilityTheory.jumpInterarrival`,
  `PaperLib.ProbabilityTheory.switchedState`,
  `PaperLib.ProbabilityTheory.continuousWithinAt_Ici_switchedState`
- `PaperLib.ProbabilityTheory.leftDiscreteEvolution`,
  `PaperLib.ProbabilityTheory.leftPreJumpEvolution`,
  `PaperLib.ProbabilityTheory.leftRandomEvolution`,
  `PaperLib.ProbabilityTheory.rightDiscreteEvolution`,
  `PaperLib.ProbabilityTheory.rightPreJumpEvolution`,
  `PaperLib.ProbabilityTheory.rightRandomEvolution`,
  `PaperLib.ProbabilityTheory.leftRandomEvolution_eq_rightRandomEvolution_of_commute`,
  `PaperLib.ProbabilityTheory.exists_leftRandomEvolution_ne_rightRandomEvolution`
- `PaperLib.ProbabilityTheory.rightRandomEvolution_eq_add_integral_add_sum`,
  `PaperLib.ProbabilityTheory.leftRandomEvolution_eq_add_integral_add_sum`,
  `PaperLib.ProbabilityTheory.leftRandomEvolution_ofBounded_eq_add_integral_add_sum`,
  `PaperLib.ProbabilityTheory.eq_leftRandomEvolution_of_piecewise_hasDerivWithinAt`,
  `PaperLib.ProbabilityTheory.exists_postJump_integral_eq_inconsistent`
- `PaperLib.ProbabilityTheory.antitoneOn_norm_leftRandomEvolution`,
  `PaperLib.ProbabilityTheory.exists_isCompact_forall_mem_leftRandomEvolution`,
  `PaperLib.ProbabilityTheory.exists_isCompact_forall_mem_rightRandomEvolution`,
  `PaperLib.ProbabilityTheory.exists_isCompact_probReal_forall_Icc_leftRandomEvolution_ge`
- `PaperLib.ProbabilityTheory.compensatedMartingaleSeq`,
  `PaperLib.ProbabilityTheory.martingale_compensatedMartingaleSeq`,
  `PaperLib.ProbabilityTheory.compensatedMartingaleSeq_ae_eq_sum_sub_condExp`,
  `PaperLib.ProbabilityTheory.predictableQuadVariation_map_compensatedMartingaleSeq_ae_eq`,
  `PaperLib.ProbabilityTheory.martingale_sq_map_compensatedMartingaleSeq_sub`,
  `PaperLib.ProbabilityTheory.exists_uncentered_weak_quadVariation_not_martingale`

## References

- R. J. Griego and R. Hersh, *Random evolutions, Markov chains, and systems of partial
  differential equations*, Proc. Nat. Acad. Sci. U.S.A. **62** (1969), 305–308,
  `doi:10.1073/pnas.62.2.305`.
- R. Griego and R. Hersh, *Theory of random evolutions with applications to partial differential
  equations*, Trans. Amer. Math. Soc. **156** (1971), 405–418,
  `doi:10.1090/s0002-9947-1971-0275507-7`.
- T. G. Kurtz, *A limit theorem for perturbed operator semigroups with applications to random
  evolutions*, J. Funct. Anal. **12** (1973), 55–67,
  `doi:10.1016/0022-1236(73)90089-x`.
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*,
  John Wiley & Sons, New York, 1986, `doi:10.1002/9780470316658`.
- M. A. Pinsky, *Lectures on Random Evolution*, World Scientific, River Edge, NJ, 1991,
  `doi:10.1142/1328`.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Jump-epoch geometry and switched media -/

section JumpEpochGeometry
/-- Extended arrival sequence `jumpArrival τ : ℕ → ℝ` prepending `0` to `τ`:
`jumpArrival τ 0 = 0` and `jumpArrival τ (k + 1) = τ k`. -/
def jumpArrival (τ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => τ k
/-- Defining equation for `jumpArrival`. -/
theorem jumpArrival_def (τ : ℕ → ℝ) (n : ℕ) :
    jumpArrival τ n = match n with | 0 => 0 | k + 1 => τ k := by cases n <;> rfl
@[simp, grind =] theorem jumpArrival_zero (τ : ℕ → ℝ) : jumpArrival τ 0 = 0 := by rfl
@[simp, grind =] theorem jumpArrival_succ (τ : ℕ → ℝ) (k : ℕ) : jumpArrival τ (k + 1) = τ k := by
  rfl
/-- Inter-arrival holding time `θ_k = jumpArrival τ (k + 1) - jumpArrival τ k`. -/
def jumpInterarrival (τ : ℕ → ℝ) (k : ℕ) : ℝ := jumpArrival τ (k + 1) - jumpArrival τ k
/-- Defining equation for `jumpInterarrival`. -/
theorem jumpInterarrival_def (τ : ℕ → ℝ) (k : ℕ) :
    jumpInterarrival τ k = jumpArrival τ (k + 1) - jumpArrival τ k := by rfl
@[grind =] theorem jumpInterarrival_apply (τ : ℕ → ℝ) (k : ℕ) :
    jumpInterarrival τ k = jumpArrival τ (k + 1) - jumpArrival τ k := by rfl
@[grind =] theorem jumpInterarrival_zero (τ : ℕ → ℝ) : jumpInterarrival τ 0 = τ 0 := by
  simp [jumpInterarrival_apply]
@[simp, grind =] theorem jumpInterarrival_succ (τ : ℕ → ℝ) (k : ℕ) :
    jumpInterarrival τ (k + 1) = τ (k + 1) - τ k := by rfl
/-- Telescoping sum of inter-arrival holding times recovers `jumpArrival τ n`. -/
@[grind =]
theorem sum_range_jumpInterarrival (τ : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, jumpInterarrival τ k = jumpArrival τ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, jumpInterarrival_apply, add_sub_cancel]
/-- Strict monotonicity of `jumpArrival τ` for orderly `τ` with `0 < τ 0`. -/
theorem strictMono_jumpArrival {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) (hτ0 : 0 < τ 0) :
    StrictMono (jumpArrival τ) :=
  strictMono_nat_of_lt_succ fun k ↦ match k with
    | 0 => by simpa using hτ0
    | j + 1 => hτ.strictMono (Nat.lt_succ_self j)
/-- Monotonicity of `jumpArrival τ` for an orderly jump sequence `τ`. -/
theorem monotone_jumpArrival {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) : Monotone (jumpArrival τ) :=
  monotone_nat_of_le_succ fun k ↦ match k with
    | 0 => by simpa using hτ.zero_nonneg
    | j + 1 => (hτ.strictMono (Nat.lt_succ_self j)).le
/-- Non-negativity of `jumpArrival τ n` for an orderly jump sequence `τ`. -/
theorem jumpArrival_nonneg {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) : ∀ n, 0 ≤ jumpArrival τ n
  | 0 => le_rfl
  | k + 1 => hτ.nonneg k
/-- Non-negativity of `jumpInterarrival τ k` for an orderly jump sequence `τ`. -/
theorem jumpInterarrival_nonneg {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) (k : ℕ) :
    0 ≤ jumpInterarrival τ k := sub_nonneg.mpr (monotone_jumpArrival hτ (Nat.le_succ k))
/-- Strict positivity of every holding time `jumpInterarrival τ k` for orderly `τ` (`0 < τ 0`). -/
theorem jumpInterarrival_pos {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) (hτ0 : 0 < τ 0) (k : ℕ) :
    0 < jumpInterarrival τ k := sub_pos.mpr (strictMono_jumpArrival hτ hτ0 (Nat.lt_succ_self k))
/-- Exact epoch-count evaluation at `jumpArrival τ n` when `τ` is orderly with `0 < τ 0`. -/
@[grind =]
theorem epochCount_jumpArrival {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) (hτ0 : 0 < τ 0) (n : ℕ) :
    epochCount τ (jumpArrival τ n) = n := by
  cases n with
  | zero => simpa using epochCount_zero_of_pos hτ hτ0
  | succ k =>
    exact le_antisymm
      ((epochCount_le_iff_lt hτ (k + 1) (τ k)).mpr (hτ.strictMono (Nat.lt_succ_self k)))
      ((add_one_le_epochCount_iff hτ k (τ k)).mpr le_rfl)
/-- Exact epoch-count evaluation at `τ k`: `epochCount τ (τ k) = k + 1` for orderly `τ`. -/
theorem epochCount_apply_jump {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) (k : ℕ) :
    epochCount τ (τ k) = k + 1 :=
  le_antisymm ((epochCount_le_iff_lt hτ (k + 1) (τ k)).mpr (hτ.strictMono (Nat.lt_succ_self k)))
    ((add_one_le_epochCount_iff hτ k (τ k)).mpr le_rfl)
/-- Lower bracketing of nonnegative real time `t` by `jumpArrival τ (epochCount τ t)`. -/
theorem jumpArrival_epochCount_le {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) {t : ℝ} (ht : 0 ≤ t) :
    jumpArrival τ (epochCount τ t) ≤ t := by
  cases hk : epochCount τ t with
  | zero => exact ht
  | succ m => exact (add_one_le_epochCount_iff hτ m t).mp (hk ▸ le_rfl)
/-- Non-negativity of the elapsed current-regime age `t - jumpArrival τ (epochCount τ t)`. -/
theorem sub_jumpArrival_epochCount_nonneg {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ t - jumpArrival τ (epochCount τ t) :=
  sub_nonneg.mpr (jumpArrival_epochCount_le hτ ht)
/-- Strict upper bracketing `t < jumpArrival τ (epochCount τ t + 1)` for all `t ∈ ℝ`. -/
theorem lt_jumpArrival_epochCount_succ {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) (t : ℝ) :
    t < jumpArrival τ (epochCount τ t + 1) := (epochCount_le_iff_lt hτ (epochCount τ t) t).mp le_rfl
/-- Exact characterization `epochCount τ t = k ↔ jumpArrival τ k ≤ t ∧ t < jumpArrival τ (k + 1)`
for `t ≥ 0` and an orderly jump sequence `τ`. -/
theorem epochCount_eq_iff_mem_Ico_jumpArrival {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) {t : ℝ}
    (ht : 0 ≤ t) (k : ℕ) :
    epochCount τ t = k ↔ jumpArrival τ k ≤ t ∧ t < jumpArrival τ (k + 1) := by
  refine ⟨fun h ↦ h ▸ ⟨jumpArrival_epochCount_le hτ ht, lt_jumpArrival_epochCount_succ hτ t⟩,
    fun ⟨hlo, hhi⟩ ↦ le_antisymm ((epochCount_le_iff_lt hτ k t).mpr hhi) ?_⟩
  cases k with
  | zero => exact Nat.zero_le _
  | succ j => exact (add_one_le_epochCount_iff hτ j t).mpr hlo
/-- On `[jumpArrival τ k, jumpArrival τ (k + 1))`, `epochCount τ t = k`. -/
theorem epochCount_of_lt {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) {k : ℕ} {t : ℝ}
    (hlo : jumpArrival τ k ≤ t) (hhi : t < jumpArrival τ (k + 1)) : epochCount τ t = k :=
  (epochCount_eq_iff_mem_Ico_jumpArrival hτ ((jumpArrival_nonneg hτ k).trans hlo) k).mpr ⟨hlo, hhi⟩
/-- Switched medium state `switchedState τ x t = x (epochCount τ t)`. -/
def switchedState {X : Type*} (τ : ℕ → ℝ) (x : ℕ → X) (t : ℝ) : X := x (epochCount τ t)
/-- Defining equation for `switchedState`. -/
theorem switchedState_def {X : Type*} (τ : ℕ → ℝ) (x : ℕ → X) (t : ℝ) :
    switchedState τ x t = x (epochCount τ t) := by rfl
@[grind =] theorem switchedState_apply {X : Type*} (τ : ℕ → ℝ) (x : ℕ → X) (t : ℝ) :
    switchedState τ x t = x (epochCount τ t) := by rfl
@[grind =] theorem switchedState_zero_of_pos {X : Type*} {τ : ℕ → ℝ}
    (hτ : IsOrderlyJumpSeq τ) (hτ0 : 0 < τ 0) (x : ℕ → X) : switchedState τ x 0 = x 0 := by
  rw [switchedState_apply, epochCount_zero_of_pos hτ hτ0]
@[grind =] theorem switchedState_jumpArrival {X : Type*} {τ : ℕ → ℝ}
    (hτ : IsOrderlyJumpSeq τ) (hτ0 : 0 < τ 0) (x : ℕ → X) (n : ℕ) :
    switchedState τ x (jumpArrival τ n) = x n := by
  rw [switchedState_apply, epochCount_jumpArrival hτ hτ0 n]
/-- On `[jumpArrival τ k, jumpArrival τ (k + 1))`, `switchedState τ x t = x k`. -/
theorem switchedState_of_lt {X : Type*} {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) (x : ℕ → X)
    {k : ℕ} {t : ℝ} (hlo : jumpArrival τ k ≤ t) (hhi : t < jumpArrival τ (k + 1)) :
    switchedState τ x t = x k := by rw [switchedState_apply, epochCount_of_lt hτ hlo hhi]
/-- Right-continuity of `switchedState τ x` at every `t ∈ ℝ`. -/
theorem continuousWithinAt_Ici_switchedState {X : Type*} [TopologicalSpace X] {τ : ℕ → ℝ}
    (hτ : IsOrderlyJumpSeq τ) (x : ℕ → X) (t : ℝ) :
    ContinuousWithinAt (switchedState τ x) (Ici t) t :=
  (continuous_of_discreteTopology (f := x)).continuousAt.comp_continuousWithinAt
    (continuousWithinAt_Ici_epochCount hτ t)

end JumpEpochGeometry
/-! ### Section 2: Left (forward) and right (backward) operator random evolutions -/

section Evolutions
variable {X B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
/-- Discrete post-jump **left (forward) random evolution** `V_n`: `V_0 = id` and
`V_{k+1} = D(x_{k+1}) ∘L Γ(x_k)(θ_k) ∘L V_k`. -/
def leftDiscreteEvolution (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B)) :
    ℕ → (B →L[ℝ] B)
  | 0 => ContinuousLinearMap.id ℝ B
  | k + 1 =>
      (D (x (k + 1))).comp
        (((Γ (x k)).realOperator (jumpInterarrival τ k)).comp (leftDiscreteEvolution τ x Γ D k))
/-- Defining equation for `leftDiscreteEvolution`. -/
theorem leftDiscreteEvolution_def (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B)) (n : ℕ) :
    leftDiscreteEvolution τ x Γ D n = match n with
      | 0 => ContinuousLinearMap.id ℝ B
      | k + 1 => (D (x (k + 1))).comp
          (((Γ (x k)).realOperator (jumpInterarrival τ k)).comp
            (leftDiscreteEvolution τ x Γ D k)) := by cases n <;> rfl
@[simp, grind =] theorem leftDiscreteEvolution_zero (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B)) :
    leftDiscreteEvolution τ x Γ D 0 = ContinuousLinearMap.id ℝ B := by rfl
@[simp, grind =] theorem leftDiscreteEvolution_succ (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B)) (k : ℕ) :
    leftDiscreteEvolution τ x Γ D (k + 1) =
      (D (x (k + 1))).comp (((Γ (x k)).realOperator (jumpInterarrival τ k)).comp
        (leftDiscreteEvolution τ x Γ D k)) := by rfl
/-- Discrete pre-jump **left random evolution** `V(τ_{k+1}⁻) = Γ_{x_k}(θ_k) ∘L V_k`. -/
def leftPreJumpEvolution (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B)) (k : ℕ) :
    B →L[ℝ] B :=
  ((Γ (x k)).realOperator (jumpInterarrival τ k)).comp (leftDiscreteEvolution τ x Γ D k)
/-- Defining equation for `leftPreJumpEvolution`. -/
theorem leftPreJumpEvolution_def (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B)) (k : ℕ) :
    leftPreJumpEvolution τ x Γ D k =
      ((Γ (x k)).realOperator (jumpInterarrival τ k)).comp
        (leftDiscreteEvolution τ x Γ D k) := by rfl
@[grind =] theorem leftPreJumpEvolution_apply (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B))
    (k : ℕ) (f : B) :
    leftPreJumpEvolution τ x Γ D k f =
      (Γ (x k)).realOperator (jumpInterarrival τ k) (leftDiscreteEvolution τ x Γ D k f) := by rfl
/-- Continuous-time **left (forward) operator random evolution**
`V_L(t) = Γ_{x(t)}(t - τ_{N(t)}) ∘L V_{N(t)}`. -/
def leftRandomEvolution (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B)) (t : ℝ) :
    B →L[ℝ] B :=
  ((Γ (switchedState τ x t)).realOperator (t - jumpArrival τ (epochCount τ t))).comp
    (leftDiscreteEvolution τ x Γ D (epochCount τ t))
/-- Defining equation for `leftRandomEvolution`. -/
theorem leftRandomEvolution_def (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B)) (t : ℝ) :
    leftRandomEvolution τ x Γ D t =
      ((Γ (switchedState τ x t)).realOperator (t - jumpArrival τ (epochCount τ t))).comp
        (leftDiscreteEvolution τ x Γ D (epochCount τ t)) := by rfl
@[grind =] theorem leftRandomEvolution_apply (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B))
    (t : ℝ) (f : B) :
    leftRandomEvolution τ x Γ D t f =
      (Γ (switchedState τ x t)).realOperator (t - jumpArrival τ (epochCount τ t))
        (leftDiscreteEvolution τ x Γ D (epochCount τ t) f) := by rfl
/-- Dual discrete post-jump **right (backward / pullback) random evolution** `V_R,n`:
`V_{R,0} = id` and `V_{R,k+1} = V_{R,k} ∘L Γ(x_k)(θ_k) ∘L D(x_{k+1})`. -/
def rightDiscreteEvolution (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B)) :
    ℕ → (B →L[ℝ] B)
  | 0 => ContinuousLinearMap.id ℝ B
  | k + 1 =>
      (rightDiscreteEvolution τ x Γ D k).comp
        (((Γ (x k)).realOperator (jumpInterarrival τ k)).comp (D (x (k + 1))))
/-- Defining equation for `rightDiscreteEvolution`. -/
theorem rightDiscreteEvolution_def (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B)) (n : ℕ) :
    rightDiscreteEvolution τ x Γ D n = match n with
      | 0 => ContinuousLinearMap.id ℝ B
      | k + 1 => (rightDiscreteEvolution τ x Γ D k).comp
          (((Γ (x k)).realOperator (jumpInterarrival τ k)).comp (D (x (k + 1)))) := by
  cases n <;> rfl
@[simp, grind =] theorem rightDiscreteEvolution_zero (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B)) :
    rightDiscreteEvolution τ x Γ D 0 = ContinuousLinearMap.id ℝ B := by rfl
@[simp, grind =] theorem rightDiscreteEvolution_succ (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B)) (k : ℕ) :
    rightDiscreteEvolution τ x Γ D (k + 1) =
      (rightDiscreteEvolution τ x Γ D k).comp
        (((Γ (x k)).realOperator (jumpInterarrival τ k)).comp (D (x (k + 1)))) := by rfl
/-- Discrete pre-jump **right random evolution** `V_R(τ_{k+1}⁻) = V_{R,k} ∘L Γ_{x_k}(θ_k)`. -/
def rightPreJumpEvolution (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B)) (k : ℕ) :
    B →L[ℝ] B :=
  (rightDiscreteEvolution τ x Γ D k).comp ((Γ (x k)).realOperator (jumpInterarrival τ k))
/-- Defining equation for `rightPreJumpEvolution`. -/
theorem rightPreJumpEvolution_def (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B)) (k : ℕ) :
    rightPreJumpEvolution τ x Γ D k =
      (rightDiscreteEvolution τ x Γ D k).comp
        ((Γ (x k)).realOperator (jumpInterarrival τ k)) := by rfl
@[grind =] theorem rightPreJumpEvolution_apply (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B))
    (k : ℕ) (f : B) :
    rightPreJumpEvolution τ x Γ D k f =
      rightDiscreteEvolution τ x Γ D k
        ((Γ (x k)).realOperator (jumpInterarrival τ k) f) := by rfl
/-- Continuous-time **right (backward / pullback) operator random evolution**
`V_R(t) = V_{R,N(t)} ∘L Γ_{x(t)}(t - τ_{N(t)})`. -/
def rightRandomEvolution (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B)) (t : ℝ) :
    B →L[ℝ] B :=
  (rightDiscreteEvolution τ x Γ D (epochCount τ t)).comp
    ((Γ (switchedState τ x t)).realOperator (t - jumpArrival τ (epochCount τ t)))
/-- Defining equation for `rightRandomEvolution`. -/
theorem rightRandomEvolution_def (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B)) (t : ℝ) :
    rightRandomEvolution τ x Γ D t =
      (rightDiscreteEvolution τ x Γ D (epochCount τ t)).comp
        ((Γ (switchedState τ x t)).realOperator (t - jumpArrival τ (epochCount τ t))) := by rfl
@[grind =] theorem rightRandomEvolution_apply (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B))
    (t : ℝ) (f : B) :
    rightRandomEvolution τ x Γ D t f =
      rightDiscreteEvolution τ x Γ D (epochCount τ t)
        ((Γ (switchedState τ x t)).realOperator (t - jumpArrival τ (epochCount τ t)) f) := by rfl

@[grind =] theorem leftRandomEvolution_zero_of_pos {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ)
    (hτ0 : 0 < τ 0) (x : ℕ → X) (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B)
    (D : X → (B →L[ℝ] B)) : leftRandomEvolution τ x Γ D 0 = ContinuousLinearMap.id ℝ B := by
  rw [leftRandomEvolution_def, switchedState_zero_of_pos hτ hτ0, epochCount_zero_of_pos hτ hτ0]
  simp
@[grind =] theorem rightRandomEvolution_zero_of_pos {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ)
    (hτ0 : 0 < τ 0) (x : ℕ → X) (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B)
    (D : X → (B →L[ℝ] B)) : rightRandomEvolution τ x Γ D 0 = ContinuousLinearMap.id ℝ B := by
  rw [rightRandomEvolution_def, switchedState_zero_of_pos hτ hτ0, epochCount_zero_of_pos hτ hτ0]
  simp
@[grind =] theorem leftRandomEvolution_jumpArrival {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ)
    (hτ0 : 0 < τ 0) (x : ℕ → X) (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B)
    (D : X → (B →L[ℝ] B)) (n : ℕ) :
    leftRandomEvolution τ x Γ D (jumpArrival τ n) = leftDiscreteEvolution τ x Γ D n := by
  rw [leftRandomEvolution_def, switchedState_jumpArrival hτ hτ0, epochCount_jumpArrival hτ hτ0]
  simp
@[grind =] theorem rightRandomEvolution_jumpArrival {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ)
    (hτ0 : 0 < τ 0) (x : ℕ → X) (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B)
    (D : X → (B →L[ℝ] B)) (n : ℕ) :
    rightRandomEvolution τ x Γ D (jumpArrival τ n) = rightDiscreteEvolution τ x Γ D n := by
  rw [rightRandomEvolution_def, switchedState_jumpArrival hτ hτ0, epochCount_jumpArrival hτ hτ0]
  simp
/-- On `[jumpArrival τ k, jumpArrival τ (k + 1))`, `leftRandomEvolution` evolves along `Γ (x k)`
from `leftDiscreteEvolution τ x Γ D k`. -/
theorem leftRandomEvolution_of_lt {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B))
    {k : ℕ} {t : ℝ} (hlo : jumpArrival τ k ≤ t) (hhi : t < jumpArrival τ (k + 1)) :
    leftRandomEvolution τ x Γ D t =
      ((Γ (x k)).realOperator (t - jumpArrival τ k)).comp (leftDiscreteEvolution τ x Γ D k) := by
  rw [leftRandomEvolution_def, switchedState_of_lt hτ x hlo hhi, epochCount_of_lt hτ hlo hhi]
/-- On `[jumpArrival τ k, jumpArrival τ (k + 1))`, `rightRandomEvolution` evolves along `Γ (x k)`
under `rightDiscreteEvolution τ x Γ D k`. -/
theorem rightRandomEvolution_of_lt {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B))
    {k : ℕ} {t : ℝ} (hlo : jumpArrival τ k ≤ t) (hhi : t < jumpArrival τ (k + 1)) :
    rightRandomEvolution τ x Γ D t =
      (rightDiscreteEvolution τ x Γ D k).comp ((Γ (x k)).realOperator (t - jumpArrival τ k)) := by
  rw [rightRandomEvolution_def, switchedState_of_lt hτ x hlo hhi, epochCount_of_lt hτ hlo hhi]
/-- Right-continuity of `s ↦ leftRandomEvolution τ x Γ D s f` at every `t ≥ 0`. -/
theorem continuousWithinAt_Ici_leftRandomEvolution {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ)
    (x : ℕ → X) (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B)
    (D : X → (B →L[ℝ] B)) (f : B) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt (fun s ↦ leftRandomEvolution τ x Γ D s f) (Ici t) t := by
  set k := epochCount τ t
  have hlo : jumpArrival τ k ≤ t := jumpArrival_epochCount_le hτ ht
  have hhi : t < jumpArrival τ (k + 1) := lt_jumpArrival_epochCount_succ hτ t
  set g : B := leftDiscreteEvolution τ x Γ D k f
  have hcont : ContinuousAt
      (fun s : ℝ ↦ (Γ (x k)).realOperator (t - jumpArrival τ k)
        ((Γ (x k)).realOperator (s - t) g)) t :=
    ((Γ (x k)).realOperator (t - jumpArrival τ k)).continuous.continuousAt.comp
      (((Γ (x k)).realOperator_continuousAt_zero g).comp_of_eq
        (continuous_sub_right t).continuousAt (sub_self t))
  refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hhi),
      self_mem_nhdsWithin] with s hs_lt hs_ge
    rw [leftRandomEvolution_of_lt hτ x Γ D (hlo.trans hs_ge) hs_lt,
      ContinuousLinearMap.comp_apply, ← (Γ (x k)).realOperator_add_apply (t - jumpArrival τ k)
        (s - t) (sub_nonneg.mpr hlo) (sub_nonneg.mpr hs_ge),
      show t - jumpArrival τ k + (s - t) = s - jumpArrival τ k by ring]
  · simp [leftRandomEvolution_apply, switchedState_apply, sub_self, g, k]
/-- Right-continuity of `s ↦ rightRandomEvolution τ x Γ D s f` at every `t ≥ 0`. -/
theorem continuousWithinAt_Ici_rightRandomEvolution {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ)
    (x : ℕ → X) (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B)
    (D : X → (B →L[ℝ] B)) (f : B) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt (fun s ↦ rightRandomEvolution τ x Γ D s f) (Ici t) t := by
  set k := epochCount τ t
  have hlo : jumpArrival τ k ≤ t := jumpArrival_epochCount_le hτ ht
  have hhi : t < jumpArrival τ (k + 1) := lt_jumpArrival_epochCount_succ hτ t
  have hcont : ContinuousAt
      (fun s : ℝ ↦ rightDiscreteEvolution τ x Γ D k
        ((Γ (x k)).realOperator (t - jumpArrival τ k) ((Γ (x k)).realOperator (s - t) f))) t :=
    (rightDiscreteEvolution τ x Γ D k).continuous.continuousAt.comp
      (((Γ (x k)).realOperator (t - jumpArrival τ k)).continuous.continuousAt.comp
        (((Γ (x k)).realOperator_continuousAt_zero f).comp_of_eq
          (continuous_sub_right t).continuousAt (sub_self t)))
  refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hhi),
      self_mem_nhdsWithin] with s hs_lt hs_ge
    rw [rightRandomEvolution_of_lt hτ x Γ D (hlo.trans hs_ge) hs_lt,
      ContinuousLinearMap.comp_apply, ← (Γ (x k)).realOperator_add_apply (t - jumpArrival τ k)
        (s - t) (sub_nonneg.mpr hlo) (sub_nonneg.mpr hs_ge),
      show t - jumpArrival τ k + (s - t) = s - jumpArrival τ k by ring]
  · simp [rightRandomEvolution_apply, switchedState_apply, sub_self, k]
/-- Left-limit convergence of `leftRandomEvolution` at `jumpArrival τ (k + 1)` to
`leftPreJumpEvolution τ x Γ D k f` on a Banach space `B`. -/
theorem tendsto_leftRandomEvolution_nhdsWithin_Iio [CompleteSpace B] {τ : ℕ → ℝ}
    (hτ : IsOrderlyJumpSeq τ) (hτ0 : 0 < τ 0) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B))
    (k : ℕ) (f : B) :
    Tendsto (fun s ↦ leftRandomEvolution τ x Γ D s f)
      (𝓝[<] (jumpArrival τ (k + 1))) (𝓝 (leftPreJumpEvolution τ x Γ D k f)) := by
  have hlt := strictMono_jumpArrival hτ hτ0 (Nat.lt_succ_self k)
  have hcont : ContinuousAt
      (fun s : ℝ ↦ (Γ (x k)).realOperator (s - jumpArrival τ k)
        (leftDiscreteEvolution τ x Γ D k f)) (jumpArrival τ (k + 1)) :=
    (((Γ (x k)).continuous_realOperator_apply _).comp (continuous_sub_right _)).continuousAt
  refine (hcont.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
  rw [leftRandomEvolution_of_lt hτ x Γ D hs.1.le hs.2, ContinuousLinearMap.comp_apply]
/-- Left-limit convergence of `rightRandomEvolution` at `jumpArrival τ (k + 1)` to
`rightPreJumpEvolution τ x Γ D k f` on a Banach space `B`. -/
theorem tendsto_rightRandomEvolution_nhdsWithin_Iio [CompleteSpace B] {τ : ℕ → ℝ}
    (hτ : IsOrderlyJumpSeq τ) (hτ0 : 0 < τ 0) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B))
    (k : ℕ) (f : B) :
    Tendsto (fun s ↦ rightRandomEvolution τ x Γ D s f)
      (𝓝[<] (jumpArrival τ (k + 1))) (𝓝 (rightPreJumpEvolution τ x Γ D k f)) := by
  have hlt := strictMono_jumpArrival hτ hτ0 (Nat.lt_succ_self k)
  have hcont : ContinuousAt
      (fun s : ℝ ↦ rightDiscreteEvolution τ x Γ D k
        ((Γ (x k)).realOperator (s - jumpArrival τ k) f)) (jumpArrival τ (k + 1)) :=
    ((rightDiscreteEvolution τ x Γ D k).continuous.comp
      (((Γ (x k)).continuous_realOperator_apply f).comp (continuous_sub_right _))).continuousAt
  refine (hcont.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
  rw [rightRandomEvolution_of_lt hτ x Γ D hs.1.le hs.2, ContinuousLinearMap.comp_apply]
/-- Post-jump one-step multiplicative increment identity for `leftDiscreteEvolution`. -/
theorem leftDiscreteEvolution_succ_sub (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B)) (k : ℕ) :
    leftDiscreteEvolution τ x Γ D (k + 1) - leftDiscreteEvolution τ x Γ D k =
      ((D (x (k + 1))).comp ((Γ (x k)).realOperator (jumpInterarrival τ k)) -
        ContinuousLinearMap.id ℝ B).comp (leftDiscreteEvolution τ x Γ D k) := by ext f; simp
/-- Pre-jump one-step multiplicative increment identity for `leftPreJumpEvolution`:
`V(τ_{k+2}⁻) - V(τ_{k+1}⁻) = (Γ_{x_{k+1}}(θ_{k+1}) ∘L D(x_{k+1}) - id) ∘L V(τ_{k+1}⁻)`. -/
theorem leftPreJumpEvolution_succ_sub (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B)) (k : ℕ) :
    leftPreJumpEvolution τ x Γ D (k + 1) - leftPreJumpEvolution τ x Γ D k =
      (((Γ (x (k + 1))).realOperator (jumpInterarrival τ (k + 1))).comp (D (x (k + 1))) -
        ContinuousLinearMap.id ℝ B).comp (leftPreJumpEvolution τ x Γ D k) := by
  ext f; simp [leftPreJumpEvolution_apply]
/-- Post-jump one-step increment identity for `rightDiscreteEvolution`. -/
theorem rightDiscreteEvolution_succ_sub (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B)) (k : ℕ) :
    rightDiscreteEvolution τ x Γ D (k + 1) - rightDiscreteEvolution τ x Γ D k =
      (rightDiscreteEvolution τ x Γ D k).comp
        (((Γ (x k)).realOperator (jumpInterarrival τ k)).comp (D (x (k + 1))) -
          ContinuousLinearMap.id ℝ B) := by ext f; simp

@[simp, grind =] theorem leftRandomEvolution_const_id_semigroup (τ : ℕ → ℝ) (x : ℕ → X)
    (D : X → (B →L[ℝ] B)) (t : ℝ) :
    leftRandomEvolution τ x (fun _ ↦ TauCeti.Semigroups.StronglyContinuousSemigroup.id B) D t =
      leftDiscreteEvolution τ x (fun _ ↦ TauCeti.Semigroups.StronglyContinuousSemigroup.id B) D
        (epochCount τ t) := by
  ext f
  simp [leftRandomEvolution_apply, TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
@[grind =] theorem leftDiscreteEvolution_const_id_semigroup_succ (τ : ℕ → ℝ) (x : ℕ → X)
    (D : X → (B →L[ℝ] B)) (k : ℕ) :
    leftDiscreteEvolution τ x (fun _ ↦ TauCeti.Semigroups.StronglyContinuousSemigroup.id B) D
      (k + 1) = (D (x (k + 1))).comp
        (leftDiscreteEvolution τ x (fun _ ↦ TauCeti.Semigroups.StronglyContinuousSemigroup.id B)
          D k) := by ext f; simp [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
@[simp, grind =] theorem rightRandomEvolution_const_id_semigroup (τ : ℕ → ℝ) (x : ℕ → X)
    (D : X → (B →L[ℝ] B)) (t : ℝ) :
    rightRandomEvolution τ x (fun _ ↦ TauCeti.Semigroups.StronglyContinuousSemigroup.id B) D t =
      rightDiscreteEvolution τ x (fun _ ↦ TauCeti.Semigroups.StronglyContinuousSemigroup.id B) D
        (epochCount τ t) := by
  ext f
  simp [rightRandomEvolution_apply, TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
/-- Continuous evolution specialization (`D ≡ id`) for `leftRandomEvolution` along a single
semigroup `S`. -/
theorem leftRandomEvolution_const_semigroup_id_jump {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ)
    (x : ℕ → X) (S : TauCeti.Semigroups.StronglyContinuousSemigroup B) {t : ℝ} (ht : 0 ≤ t) :
    leftRandomEvolution τ x (fun _ ↦ S) (fun _ ↦ ContinuousLinearMap.id ℝ B) t =
      S.realOperator t := by
  have hdisc : ∀ n,
      leftDiscreteEvolution τ x (fun _ ↦ S) (fun _ ↦ ContinuousLinearMap.id ℝ B) n =
        S.realOperator (jumpArrival τ n) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [leftDiscreteEvolution_succ, ContinuousLinearMap.id_comp, ih,
        ← S.realOperator_add _ _ (jumpInterarrival_nonneg hτ k) (jumpArrival_nonneg hτ k),
        jumpInterarrival_apply, sub_add_cancel]
  rw [leftRandomEvolution_def, hdisc, ← S.realOperator_add _ _
    (sub_jumpArrival_epochCount_nonneg hτ ht) (jumpArrival_nonneg hτ (epochCount τ t)),
    sub_add_cancel]
/-- Continuous evolution specialization (`D ≡ id`) for `rightRandomEvolution` along a single
semigroup `S`. -/
theorem rightRandomEvolution_const_semigroup_id_jump {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ)
    (x : ℕ → X) (S : TauCeti.Semigroups.StronglyContinuousSemigroup B) {t : ℝ} (ht : 0 ≤ t) :
    rightRandomEvolution τ x (fun _ ↦ S) (fun _ ↦ ContinuousLinearMap.id ℝ B) t =
      S.realOperator t := by
  have hdisc : ∀ n,
      rightDiscreteEvolution τ x (fun _ ↦ S) (fun _ ↦ ContinuousLinearMap.id ℝ B) n =
        S.realOperator (jumpArrival τ n) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [rightDiscreteEvolution_succ, ContinuousLinearMap.comp_id, ih,
        ← S.realOperator_add _ _ (jumpArrival_nonneg hτ k) (jumpInterarrival_nonneg hτ k),
        jumpInterarrival_apply, add_sub_cancel]
  rw [rightRandomEvolution_def, hdisc, ← S.realOperator_add _ _
    (jumpArrival_nonneg hτ (epochCount τ t)) (sub_jumpArrival_epochCount_nonneg hτ ht),
    add_sub_cancel]
/-- Commutation equality for continuous-time random evolutions: when all semigroup and jump
operators pairwise commute, `leftRandomEvolution = rightRandomEvolution` at all times `t`. -/
theorem leftRandomEvolution_eq_rightRandomEvolution_of_commute (τ : ℕ → ℝ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B))
    (hΓΓ : ∀ y z : X, ∀ s t : ℝ,
      ((Γ y).realOperator s).comp ((Γ z).realOperator t) =
        ((Γ z).realOperator t).comp ((Γ y).realOperator s))
    (hΓD : ∀ y z : X, ∀ s : ℝ,
      ((Γ y).realOperator s).comp (D z) = (D z).comp ((Γ y).realOperator s))
    (hDD : ∀ y z : X, (D y).comp (D z) = (D z).comp (D y)) (t : ℝ) :
    leftRandomEvolution τ x Γ D t = rightRandomEvolution τ x Γ D t := by
  have hcomm_R : ∀ (m : ℕ) (S : B →L[ℝ] B),
      (∀ y : X, ∀ s : ℝ, S.comp ((Γ y).realOperator s) = ((Γ y).realOperator s).comp S) →
      (∀ y : X, S.comp (D y) = (D y).comp S) →
      S.comp (rightDiscreteEvolution τ x Γ D m) = (rightDiscreteEvolution τ x Γ D m).comp S := by
    intro m; induction m with
    | zero => intro S _ _; ext f; simp
    | succ k ih =>
      intro S hSΓ hSD
      have hcomp := ih S hSΓ hSD
      ext f; simp only [rightDiscreteEvolution_succ, ContinuousLinearMap.comp_apply] at hcomp ⊢
      have h1 := DFunLike.congr_fun hcomp
        ((Γ (x k)).realOperator (jumpInterarrival τ k) (D (x (k + 1)) f))
      have h2 := DFunLike.congr_fun (hSΓ (x k) (jumpInterarrival τ k)) (D (x (k + 1)) f)
      have h3 := DFunLike.congr_fun (hSD (x (k + 1))) f
      simp only [ContinuousLinearMap.comp_apply] at h1 h2 h3
      rw [h1, h2, h3]
  have hdisc : ∀ n, leftDiscreteEvolution τ x Γ D n = rightDiscreteEvolution τ x Γ D n := by
    intro n; induction n with
    | zero => rfl
    | succ k ih =>
      have hT := hcomm_R k ((D (x (k + 1))).comp ((Γ (x k)).realOperator (jumpInterarrival τ k)))
        (fun y s ↦ by
          ext f; simp only [ContinuousLinearMap.comp_apply]
          have a1 := DFunLike.congr_fun (hΓΓ (x k) y (jumpInterarrival τ k) s) f
          have a2 := DFunLike.congr_fun (hΓD y (x (k + 1)) s)
            ((Γ (x k)).realOperator (jumpInterarrival τ k) f)
          simp only [ContinuousLinearMap.comp_apply] at a1 a2; rw [a1, ← a2])
        (fun y ↦ by
          ext f; simp only [ContinuousLinearMap.comp_apply]
          have a1 := DFunLike.congr_fun (hΓD (x k) y (jumpInterarrival τ k)) f
          have a2 := DFunLike.congr_fun (hDD (x (k + 1)) y)
            ((Γ (x k)).realOperator (jumpInterarrival τ k) f)
          simp only [ContinuousLinearMap.comp_apply] at a1 a2; rw [a1, a2])
      rw [leftDiscreteEvolution_succ, ih]
      calc (D (x (k + 1))).comp (((Γ (x k)).realOperator (jumpInterarrival τ k)).comp
              (rightDiscreteEvolution τ x Γ D k))
          = ((D (x (k + 1))).comp ((Γ (x k)).realOperator (jumpInterarrival τ k))).comp
              (rightDiscreteEvolution τ x Γ D k) := rfl
        _ = (rightDiscreteEvolution τ x Γ D k).comp
              ((D (x (k + 1))).comp ((Γ (x k)).realOperator (jumpInterarrival τ k))) := hT
        _ = rightDiscreteEvolution τ x Γ D (k + 1) := by
            ext f; simp only [rightDiscreteEvolution_succ, ContinuousLinearMap.comp_apply]
            have a1 := DFunLike.congr_fun (hΓD (x k) (x (k + 1)) (jumpInterarrival τ k)) f
            simp only [ContinuousLinearMap.comp_apply] at a1; rw [← a1]
  rw [leftRandomEvolution_def, rightRandomEvolution_def, hdisc]
  exact hcomm_R (epochCount τ t)
    ((Γ (switchedState τ x t)).realOperator (t - jumpArrival τ (epochCount τ t)))
    (fun y s ↦ hΓΓ _ y _ s) (fun y ↦ hΓD _ y _)
/-- Non-commuting 2D witness on `EuclideanSpace ℝ (Fin 2)` separating `leftRandomEvolution` and
`rightRandomEvolution` at the second jump epoch `τ 1`. -/
theorem exists_leftRandomEvolution_ne_rightRandomEvolution :
    ∃ (τ : ℕ → ℝ) (x : ℕ → Bool)
      (Γ : Bool → TauCeti.Semigroups.StronglyContinuousSemigroup (EuclideanSpace ℝ (Fin 2)))
      (D : Bool → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))),
      IsOrderlyJumpSeq τ ∧ 0 < τ 0 ∧
      leftRandomEvolution τ x Γ D (τ 1) ≠ rightRandomEvolution τ x Γ D (τ 1) := by
  let τ : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hτ : IsOrderlyJumpSeq τ := ⟨by simp [τ], fun a b hab ↦ by
    dsimp [τ]; linarith [Nat.cast_lt (α := ℝ).mpr hab],
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨⌈b⌉₊, fun n hn ↦ by
      dsimp [τ]; linarith [Nat.le_ceil b, Nat.cast_le (α := ℝ).mpr hn]⟩⟩
  let x : ℕ → Bool := fun n ↦ match n with | 1 => false | _ => true
  let Γ : Bool → TauCeti.Semigroups.StronglyContinuousSemigroup (EuclideanSpace ℝ (Fin 2)) :=
    fun _ ↦ TauCeti.Semigroups.StronglyContinuousSemigroup.id (EuclideanSpace ℝ (Fin 2))
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then v 0 else 0
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  let swap01 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then v 1 else v 0
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  refine ⟨τ, x, Γ, fun b ↦ if b then swap01 else proj0, hτ, by simp [τ], fun heq ↦ ?_⟩
  rw [show τ 1 = jumpArrival τ 2 from rfl, leftRandomEvolution_jumpArrival hτ (by simp [τ]),
    rightRandomEvolution_jumpArrival hτ (by simp [τ])] at heq
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else 1
  have heval := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    (T e1) 0) heq
  simp [Γ, x, proj0, swap01, e1,
    TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def] at heval

end Evolutions
/-! ### Section 3: Operator integral equations, uniqueness, and post-jump sharpness -/

section IntegralEquations
section DomainInvariance
variable {X B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
/-- Orbit domain membership for `leftRandomEvolution`. -/
theorem leftRandomEvolution_mem_domain {τ : ℕ → ℝ} (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B))
    {f : B} (hdom : ∀ k : ℕ, leftDiscreteEvolution τ x Γ D k f ∈ (Γ (x k)).domain) (s : ℝ) :
    leftRandomEvolution τ x Γ D s f ∈ (Γ (switchedState τ x s)).domain := by
  rw [leftRandomEvolution_apply, switchedState_apply]
  exact (Γ (x (epochCount τ s))).realOperator_mem_domain (hdom (epochCount τ s))
/-- Invariant common-core criterion: if `B₀ ≤ ⨅ y, (Γ y).domain` is invariant under all
`(Γ y).realOperator s` (`s ≥ 0`) and `D y`, then any `f ∈ B₀` stays in `(Γ (x k)).domain`. -/
theorem leftDiscreteEvolution_mem_domain_of_invariant_submodule {τ : ℕ → ℝ}
    (hτ : IsOrderlyJumpSeq τ) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B))
    (B₀ : Submodule ℝ B) (hB₀_dom : ∀ y : X, B₀ ≤ (Γ y).domain)
    (hB₀_Γ : ∀ (y : X) {s : ℝ}, 0 ≤ s → ∀ g ∈ B₀, (Γ y).realOperator s g ∈ B₀)
    (hB₀_D : ∀ (y : X), ∀ g ∈ B₀, D y g ∈ B₀) {f : B} (hf : f ∈ B₀) (k : ℕ) :
    leftDiscreteEvolution τ x Γ D k f ∈ (Γ (x k)).domain := by
  suffices hk : ∀ m : ℕ, leftDiscreteEvolution τ x Γ D m f ∈ B₀ from hB₀_dom (x k) (hk k)
  intro m; induction m with
  | zero => simpa using hf
  | succ j ih =>
    rw [leftDiscreteEvolution_succ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact hB₀_D (x (j + 1)) _ (hB₀_Γ (x j) (jumpInterarrival_nonneg hτ j) _ ih)

end DomainInvariance
section CompleteIntegralEquations
variable {X B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

private lemma intervalIntegral_congr_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hfg : ∀ s ∈ Ioo a b, f s = g s) :
    ∫ s in a..b, f s = ∫ s in a..b, g s := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [Ioo_ae_eq_Ioc (a := a) (b := b)] with s hs_eq hs_ioc
  exact hfg s (hs_eq.mpr hs_ioc)

private lemma intervalIntegrable_congr_Ioo {E : Type*} [NormedAddCommGroup E]
    {f g : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hg : IntervalIntegrable g volume a b)
    (hfg : ∀ s ∈ Ioo a b, f s = g s) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hg ⊢
  refine hg.congr_fun_ae ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [Ioo_ae_eq_Ioc (a := a) (b := b)] with s hs_eq hs_ioc
  exact (hfg s (hs_eq.mpr hs_ioc)).symm

private lemma integral_split_at_epochCount {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℕ → ℝ} {F : ℝ → E} (t : ℝ)
    (hfull : ∀ k < epochCount τ t, IntervalIntegrable F volume (jumpArrival τ k)
      (jumpArrival τ (k + 1)))
    (hrem : IntervalIntegrable F volume (jumpArrival τ (epochCount τ t)) t) :
    ∫ s in (0 : ℝ)..t, F s =
      (∑ k ∈ Finset.range (epochCount τ t),
        ∫ s in (jumpArrival τ k)..(jumpArrival τ (k + 1)), F s) +
      ∫ s in (jumpArrival τ (epochCount τ t))..t, F s := by
  set n := epochCount τ t
  have hadj := intervalIntegral.sum_integral_adjacent_intervals hfull
  have h0n : IntervalIntegrable F volume (jumpArrival τ 0) (jumpArrival τ n) := by
    have h0n_aux : ∀ m,
        (∀ k < m, IntervalIntegrable F volume (jumpArrival τ k) (jumpArrival τ (k + 1))) →
        IntervalIntegrable F volume (jumpArrival τ 0) (jumpArrival τ m) := by
      intro m; induction m with
      | zero => intro _; exact IntervalIntegrable.refl
      | succ m ihm =>
        intro hm; exact (ihm fun k hk ↦ hm k (hk.trans (Nat.lt_succ_self m))).trans
          (hm m (Nat.lt_succ_self m))
    exact h0n_aux n hfull
  rw [hadj, jumpArrival_zero, intervalIntegral.integral_add_adjacent_intervals
    (by simpa using h0n) hrem]

private lemma shifted_semigroup_integral_eq (S : TauCeti.Semigroups.StronglyContinuousSemigroup B)
    {g : B} (hg : g ∈ S.domain) {a b : ℝ} (hab : a ≤ b) :
    ∫ s in a..b, S.realOperator (s - a)
      (S.generator ⟨g, by rw [S.generator_domain]; exact hg⟩) = S.realOperator (b - a) g - g := by
  set z : B := S.generator ⟨g, by rw [S.generator_domain]; exact hg⟩
  have hcont : ContinuousOn (fun s ↦ S.realOperator (s - a) g) (Icc a b) :=
    ((S.continuous_realOperator_apply g).comp (continuous_sub_right a)).continuousOn
  have hderiv : ∀ s ∈ Ioo a b,
      HasDerivWithinAt (fun s ↦ S.realOperator (s - a) g) (S.realOperator (s - a) z) (Ioi s) s := by
    intro s hs
    have hd := S.realOperator_hasDerivWithinAt_Ici ⟨g, hg⟩ (sub_pos.mpr hs.1).le
    rw [S.realOperator_generator_map ⟨g, hg⟩] at hd
    exact ((hd.hasDerivAt (Ici_mem_nhds (sub_pos.mpr hs.1))).comp_sub_const s a).hasDerivWithinAt
  have hint : IntervalIntegrable (fun s ↦ S.realOperator (s - a) z) volume a b :=
    ((S.continuous_realOperator_apply z).comp (continuous_sub_right a)).intervalIntegrable a b
  simpa only [sub_self, S.realOperator_zero_apply] using
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hcont hderiv hint
/-- **Right Random Evolution Integral Equation**: for `f` in the common generator domain
`∀ y, f ∈ (Γ y).domain` and `t ≥ 0` along orderly `τ`, `rightRandomEvolution` satisfies the
pullback Bochner integral equation with pre-jump evaluations `rightPreJumpEvolution`. -/
theorem rightRandomEvolution_eq_add_integral_add_sum {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ)
    (x : ℕ → X) (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B))
    {f : B} (hf : ∀ y : X, f ∈ (Γ y).domain) {t : ℝ} (ht : 0 ≤ t) :
    rightRandomEvolution τ x Γ D t f =
      f + (∫ s in (0 : ℝ)..t,
        rightRandomEvolution τ x Γ D s
          ((Γ (switchedState τ x s)).generator
            ⟨f, by rw [(Γ _).generator_domain]; exact hf _⟩)) +
      ∑ k ∈ Finset.range (epochCount τ t),
        rightPreJumpEvolution τ x Γ D k ((D (x (k + 1)) - ContinuousLinearMap.id ℝ B) f) := by
  let F : ℝ → B := fun s ↦ rightRandomEvolution τ x Γ D s
    ((Γ (switchedState τ x s)).generator ⟨f, by rw [(Γ _).generator_domain]; exact hf _⟩)
  have hpiece : ∀ (k : ℕ) {b : ℝ}, jumpArrival τ k ≤ b → b ≤ jumpArrival τ (k + 1) →
      IntervalIntegrable F volume (jumpArrival τ k) b ∧
      ∫ s in (jumpArrival τ k)..b, F s =
        rightDiscreteEvolution τ x Γ D k ((Γ (x k)).realOperator (b - jumpArrival τ k) f) -
          rightDiscreteEvolution τ x Γ D k f := by
    intro k b hlo hhi
    set zk : B := (Γ (x k)).generator ⟨f, by rw [(Γ (x k)).generator_domain]; exact hf (x k)⟩
    let hk_inner : ℝ → B := fun s ↦ (Γ (x k)).realOperator (s - jumpArrival τ k) zk
    have hinner_int : IntervalIntegrable hk_inner volume (jumpArrival τ k) b :=
      (((Γ (x k)).continuous_realOperator_apply zk).comp
        (continuous_sub_right _)).intervalIntegrable _ _
    have hGk_int : IntervalIntegrable
        (fun s ↦ rightDiscreteEvolution τ x Γ D k (hk_inner s)) volume (jumpArrival τ k) b :=
      ((rightDiscreteEvolution τ x Γ D k).continuous.comp
        (((Γ (x k)).continuous_realOperator_apply zk).comp
          (continuous_sub_right _))).intervalIntegrable _ _
    have hae : EqOn F (fun s ↦ rightDiscreteEvolution τ x Γ D k (hk_inner s))
        (Ioo (jumpArrival τ k) b) := by
      intro s hs
      have hs_lt : s < jumpArrival τ (k + 1) := hs.2.trans_le hhi
      have hgen_helper : ∀ (y₁ y₂ : X) (_ : y₁ = y₂)
          (hm₁ : f ∈ (Γ y₁).generator.domain) (hm₂ : f ∈ (Γ y₂).generator.domain),
          (Γ y₁).generator ⟨f, hm₁⟩ = (Γ y₂).generator ⟨f, hm₂⟩ := by rintro y _ rfl _ _; rfl
      have hgen_eq := hgen_helper _ _ (switchedState_of_lt hτ x hs.1.le hs_lt)
        (by rw [(Γ _).generator_domain]; exact hf _) (by rw [(Γ _).generator_domain]; exact hf _)
      dsimp only [F, hk_inner]
      rw [hgen_eq, rightRandomEvolution_of_lt hτ x Γ D hs.1.le hs_lt,
        ContinuousLinearMap.comp_apply]
    refine ⟨intervalIntegrable_congr_Ioo hlo hGk_int hae, ?_⟩
    rw [intervalIntegral_congr_Ioo hlo hae,
      (rightDiscreteEvolution τ x Γ D k).intervalIntegral_comp_comm hinner_int,
      shifted_semigroup_integral_eq (Γ (x k)) (hf (x k)) hlo, map_sub]
  set n := epochCount τ t
  have hsum_int := integral_split_at_epochCount t
    (fun k _ ↦ (hpiece k (monotone_jumpArrival hτ (Nat.le_succ k)) le_rfl).1)
    (hpiece n (jumpArrival_epochCount_le hτ ht) (lt_jumpArrival_epochCount_succ hτ t).le).1
  have hsum_eval : rightDiscreteEvolution τ x Γ D n f =
      f + (∑ k ∈ Finset.range n, ∫ s in (jumpArrival τ k)..(jumpArrival τ (k + 1)), F s) +
      ∑ k ∈ Finset.range n,
        rightPreJumpEvolution τ x Γ D k ((D (x (k + 1)) - ContinuousLinearMap.id ℝ B) f) := by
    have hterm : ∀ k ∈ Finset.range n,
        (∫ s in (jumpArrival τ k)..(jumpArrival τ (k + 1)), F s) +
          rightPreJumpEvolution τ x Γ D k ((D (x (k + 1)) - ContinuousLinearMap.id ℝ B) f) =
        rightDiscreteEvolution τ x Γ D (k + 1) f - rightDiscreteEvolution τ x Γ D k f := by
      intro k _
      rw [(hpiece k (monotone_jumpArrival hτ (Nat.le_succ k)) le_rfl).2]
      simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub, rightPreJumpEvolution_apply,
        rightDiscreteEvolution_succ, ContinuousLinearMap.comp_apply, jumpInterarrival_apply]
      abel
    have htel := Finset.sum_congr rfl hterm
    rw [Finset.sum_range_sub (fun k ↦ rightDiscreteEvolution τ x Γ D k f),
      rightDiscreteEvolution_zero, ContinuousLinearMap.id_apply, Finset.sum_add_distrib] at htel
    calc rightDiscreteEvolution τ x Γ D n f = f + (rightDiscreteEvolution τ x Γ D n f - f) := by
          abel
      _ = _ := by rw [← htel]; abel
  have hlast := (hpiece n (jumpArrival_epochCount_le hτ ht)
    (lt_jumpArrival_epochCount_succ hτ t).le).2
  have hVt : rightRandomEvolution τ x Γ D t f =
      rightDiscreteEvolution τ x Γ D n ((Γ (x n)).realOperator (t - jumpArrival τ n) f) := by
    rw [rightRandomEvolution_of_lt hτ x Γ D (jumpArrival_epochCount_le hτ ht)
      (lt_jumpArrival_epochCount_succ hτ t), ContinuousLinearMap.comp_apply]
  rw [hsum_int, hlast, hVt]
  calc rightDiscreteEvolution τ x Γ D n ((Γ (x n)).realOperator (t - jumpArrival τ n) f)
      = rightDiscreteEvolution τ x Γ D n f +
          (rightDiscreteEvolution τ x Γ D n ((Γ (x n)).realOperator (t - jumpArrival τ n) f) -
            rightDiscreteEvolution τ x Γ D n f) := by abel
    _ = _ := by rw [hsum_eval]; abel
/-- **Left Random Evolution Integral Equation**: for `f : B` whose post-jump trajectory stays in the
active generator domains (`∀ k, leftDiscreteEvolution τ x Γ D k f ∈ (Γ (x k)).domain`), and `t ≥ 0`
along orderly `τ`, `leftRandomEvolution` satisfies the forward Bochner integral equation with
pre-jump evaluations `leftPreJumpEvolution τ x Γ D k f`. -/
theorem leftRandomEvolution_eq_add_integral_add_sum {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ)
    (x : ℕ → X) (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B))
    {f : B} (hdom : ∀ k : ℕ, leftDiscreteEvolution τ x Γ D k f ∈ (Γ (x k)).domain)
    {t : ℝ} (ht : 0 ≤ t) :
    leftRandomEvolution τ x Γ D t f =
      f + (∫ s in (0 : ℝ)..t,
        (Γ (switchedState τ x s)).generator
          ⟨leftRandomEvolution τ x Γ D s f, by
            rw [(Γ _).generator_domain]; exact leftRandomEvolution_mem_domain x Γ D hdom s⟩) +
      ∑ k ∈ Finset.range (epochCount τ t),
        (D (x (k + 1)) - ContinuousLinearMap.id ℝ B) (leftPreJumpEvolution τ x Γ D k f) := by
  let F : ℝ → B := fun s ↦ (Γ (switchedState τ x s)).generator
    ⟨leftRandomEvolution τ x Γ D s f, by
      rw [(Γ _).generator_domain]; exact leftRandomEvolution_mem_domain x Γ D hdom s⟩
  have hpiece : ∀ (k : ℕ) {b : ℝ}, jumpArrival τ k ≤ b → b ≤ jumpArrival τ (k + 1) →
      IntervalIntegrable F volume (jumpArrival τ k) b ∧
      ∫ s in (jumpArrival τ k)..b, F s =
        (Γ (x k)).realOperator (b - jumpArrival τ k) (leftDiscreteEvolution τ x Γ D k f) -
          leftDiscreteEvolution τ x Γ D k f := by
    intro k b hlo hhi
    set gk : B := leftDiscreteEvolution τ x Γ D k f
    set zk : B := (Γ (x k)).generator ⟨gk, by rw [(Γ (x k)).generator_domain]; exact hdom k⟩
    let Gk : ℝ → B := fun s ↦ (Γ (x k)).realOperator (s - jumpArrival τ k) zk
    have hGk_int : IntervalIntegrable Gk volume (jumpArrival τ k) b :=
      (((Γ (x k)).continuous_realOperator_apply zk).comp
        (continuous_sub_right _)).intervalIntegrable _ _
    have hae : EqOn F Gk (Ioo (jumpArrival τ k) b) := by
      intro s hs
      have hs_lt : s < jumpArrival τ (k + 1) := hs.2.trans_le hhi
      have hgen_helper : ∀ (y₁ y₂ : X) (_ : y₁ = y₂) (v₁ v₂ : B) (_ : v₁ = v₂)
          (hm₁ : v₁ ∈ (Γ y₁).generator.domain) (hm₂ : v₂ ∈ (Γ y₂).generator.domain),
          (Γ y₁).generator ⟨v₁, hm₁⟩ = (Γ y₂).generator ⟨v₂, hm₂⟩ := by
        rintro y _ rfl v _ rfl _ _; rfl
      have hev_s : leftRandomEvolution τ x Γ D s f =
          (Γ (x k)).realOperator (s - jumpArrival τ k) gk := by
        rw [leftRandomEvolution_of_lt hτ x Γ D hs.1.le hs_lt, ContinuousLinearMap.comp_apply]
      have hsub_eq := hgen_helper _ _ (switchedState_of_lt hτ x hs.1.le hs_lt) _ _ hev_s
        (by rw [(Γ _).generator_domain]; exact leftRandomEvolution_mem_domain x Γ D hdom s)
        (by rw [(Γ (x k)).generator_domain]; exact (Γ (x k)).realOperator_mem_domain (hdom k))
      change F s = (Γ (x k)).generator
        ⟨(Γ (x k)).realOperator (s - jumpArrival τ k) gk, _⟩ at hsub_eq
      rw [hsub_eq, (Γ (x k)).realOperator_generator_map ⟨gk, hdom k⟩]
    refine ⟨intervalIntegrable_congr_Ioo hlo hGk_int hae, ?_⟩
    rw [intervalIntegral_congr_Ioo hlo hae]
    exact shifted_semigroup_integral_eq (Γ (x k)) (hdom k) hlo
  set n := epochCount τ t
  have hsum_int := integral_split_at_epochCount t
    (fun k _ ↦ (hpiece k (monotone_jumpArrival hτ (Nat.le_succ k)) le_rfl).1)
    (hpiece n (jumpArrival_epochCount_le hτ ht) (lt_jumpArrival_epochCount_succ hτ t).le).1
  have hsum_eval : leftDiscreteEvolution τ x Γ D n f =
      f + (∑ k ∈ Finset.range n, ∫ s in (jumpArrival τ k)..(jumpArrival τ (k + 1)), F s) +
      ∑ k ∈ Finset.range n,
        (D (x (k + 1)) - ContinuousLinearMap.id ℝ B) (leftPreJumpEvolution τ x Γ D k f) := by
    have hterm : ∀ k ∈ Finset.range n,
        (∫ s in (jumpArrival τ k)..(jumpArrival τ (k + 1)), F s) +
          (D (x (k + 1)) - ContinuousLinearMap.id ℝ B) (leftPreJumpEvolution τ x Γ D k f) =
        leftDiscreteEvolution τ x Γ D (k + 1) f - leftDiscreteEvolution τ x Γ D k f := by
      intro k _
      rw [(hpiece k (monotone_jumpArrival hτ (Nat.le_succ k)) le_rfl).2]
      simp only [sub_apply, ContinuousLinearMap.id_apply, leftPreJumpEvolution_apply,
        leftDiscreteEvolution_succ, ContinuousLinearMap.comp_apply, jumpInterarrival_apply]
      abel
    have htel := Finset.sum_congr rfl hterm
    rw [Finset.sum_range_sub (fun k ↦ leftDiscreteEvolution τ x Γ D k f),
      leftDiscreteEvolution_zero, ContinuousLinearMap.id_apply, Finset.sum_add_distrib] at htel
    calc leftDiscreteEvolution τ x Γ D n f = f + (leftDiscreteEvolution τ x Γ D n f - f) := by
          abel
      _ = _ := by rw [← htel]; abel
  have hlast := (hpiece n (jumpArrival_epochCount_le hτ ht)
    (lt_jumpArrival_epochCount_succ hτ t).le).2
  have hVt : leftRandomEvolution τ x Γ D t f =
      (Γ (x n)).realOperator (t - jumpArrival τ n) (leftDiscreteEvolution τ x Γ D n f) := by
    rw [leftRandomEvolution_of_lt hτ x Γ D (jumpArrival_epochCount_le hτ ht)
      (lt_jumpArrival_epochCount_succ hτ t), ContinuousLinearMap.comp_apply]
  rw [hsum_int, hlast, hVt]
  calc (Γ (x n)).realOperator (t - jumpArrival τ n) (leftDiscreteEvolution τ x Γ D n f)
      = leftDiscreteEvolution τ x Γ D n f +
          ((Γ (x n)).realOperator (t - jumpArrival τ n) (leftDiscreteEvolution τ x Γ D n f) -
            leftDiscreteEvolution τ x Γ D n f) := by abel
    _ = _ := by rw [hsum_eval]; abel
/-- **Left Integral Equation for Bounded Generators (`ofBounded`)**: when each regime semigroup is
generated by `A y : B →L[ℝ] B`, every `f : B` satisfies the forward integral equation. -/
theorem leftRandomEvolution_ofBounded_eq_add_integral_add_sum {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ)
    (x : ℕ → X) (A D : X → (B →L[ℝ] B)) (f : B) {t : ℝ} (ht : 0 ≤ t) :
    leftRandomEvolution τ x
        (fun y ↦ TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (A y)) D t f =
      f + (∫ s in (0 : ℝ)..t,
        A (switchedState τ x s)
          (leftRandomEvolution τ x
            (fun y ↦ TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (A y)) D s f)) +
      ∑ k ∈ Finset.range (epochCount τ t),
        (D (x (k + 1)) - ContinuousLinearMap.id ℝ B)
          (leftPreJumpEvolution τ x
            (fun y ↦ TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (A y)) D k f) := by
  let Γ := fun y ↦ TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (A y)
  have hdom : ∀ k : ℕ, leftDiscreteEvolution τ x Γ D k f ∈ (Γ (x k)).domain := fun k ↦
    TauCeti.Semigroups.StronglyContinuousSemigroup.mem_ofBounded_domain (A (x k)) _
  refine (leftRandomEvolution_eq_add_integral_add_sum hτ x Γ D hdom ht).trans ?_
  congr 2
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  exact (LinearPMap.ext_iff.mp (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_generator
    (A (switchedState τ x s)))).2 (hf := _) (hg := Submodule.mem_top)
/-- **Uniqueness of Piecewise-Classical Solutions for Left Random Evolutions**: if `u : ℝ → B`
starts at `u 0 = f`, satisfies `u'(s) = Γ(x_k) u(s)` on `[jumpArrival τ k, jumpArrival τ (k + 1))`,
and obeys `u (jumpArrival τ (k + 1)) = D (x (k + 1)) (lim_{s → τ_k⁻} u(s))`, then `u t` equals
`leftRandomEvolution τ x Γ D t f` for all `t ≥ 0`. -/
theorem eq_leftRandomEvolution_of_piecewise_hasDerivWithinAt {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ)
    (hτ0 : 0 < τ 0) (x : ℕ → X)
    (Γ : X → TauCeti.Semigroups.StronglyContinuousSemigroup B) (D : X → (B →L[ℝ] B))
    {f : B} {u : ℝ → B} (hu0 : u 0 = f)
    (hdom : ∀ (k : ℕ) {s : ℝ}, jumpArrival τ k ≤ s → s < jumpArrival τ (k + 1) →
      u s ∈ (Γ (x k)).domain)
    (hcont : ∀ (k : ℕ), ContinuousOn u (Ico (jumpArrival τ k) (jumpArrival τ (k + 1))))
    (hderiv : ∀ (k : ℕ) {s : ℝ} (hlo : jumpArrival τ k ≤ s) (hhi : s < jumpArrival τ (k + 1)),
      HasDerivWithinAt u
        ((Γ (x k)).generator ⟨u s, by rw [(Γ (x k)).generator_domain]; exact hdom k hlo hhi⟩)
        (Ici s) s)
    (hjump : ∀ (k : ℕ), ∃ u_pre : B,
      Tendsto u (𝓝[<] (jumpArrival τ (k + 1))) (𝓝 u_pre) ∧
      u (jumpArrival τ (k + 1)) = D (x (k + 1)) u_pre)
    {t : ℝ} (ht : 0 ≤ t) :
    u t = leftRandomEvolution τ x Γ D t f := by
  have hinterval : ∀ (k : ℕ) {r : ℝ}, jumpArrival τ k ≤ r → r < jumpArrival τ (k + 1) →
      u r = (Γ (x k)).realOperator (r - jumpArrival τ k) (u (jumpArrival τ k)) := by
    intro k r hlo hhi
    rcases hlo.eq_or_lt with rfl | _hlt_r
    · simp
    · let S := Γ (x k)
      have hφ_cont : ContinuousOn (fun s ↦ S.realOperator (r - s) (u s))
          (Icc (jumpArrival τ k) r) :=
        S.continuousOn_realOperator_apply (continuous_sub_left r).continuousOn
          ((hcont k).mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt hhi⟩)
      have hφ_deriv : ∀ s ∈ Ico (jumpArrival τ k) r,
          HasDerivWithinAt (fun v ↦ S.realOperator (r - v) (u v)) 0 (Ici s) s := by
        intro s hs
        have hs_hi : s < jumpArrival τ (k + 1) := hs.2.trans hhi
        have hus_dom : u s ∈ S.domain := hdom k hs.1 hs_hi
        set a : B := S.generator ⟨u s, by rw [S.generator_domain]; exact hus_dom⟩
        have hfull := S.realOperator_hasDerivWithinAt_Ici ⟨u s, hus_dom⟩ (sub_pos.mpr hs.2).le
        rw [S.realOperator_generator_map ⟨u s, hus_dom⟩] at hfull
        have hback : HasDerivWithinAt (fun v ↦ S.realOperator (r - v) (u s))
            (-S.realOperator (r - s) a) (Ici s) s :=
          ((hfull.hasDerivAt (Ici_mem_nhds (sub_pos.mpr hs.2))).comp_const_sub r s).hasDerivWithinAt
        have hquot := hderiv k hs.1 hs_hi
        rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hquot hback ⊢
        have htime : Tendsto (fun v : ℝ ↦ r - v) (𝓝[>] s) (𝓝 (r - s)) :=
          ((continuous_sub_left r).tendsto s).mono_left nhdsWithin_le_nhds
        have hsum := (S.tendsto_realOperator_apply htime hquot).add hback
        rw [add_neg_cancel] at hsum
        refine hsum.congr fun v ↦ ?_
        simp only [slope_def_module, map_smul, map_sub, smul_sub]
        abel
      have hconst := constant_of_has_deriv_right_zero hφ_cont hφ_deriv r (right_mem_Icc.mpr hlo)
      simpa only [sub_self, S.realOperator_zero_apply] using hconst
  have hdisc : ∀ n : ℕ, u (jumpArrival τ n) = leftDiscreteEvolution τ x Γ D n f := by
    intro n; induction n with
    | zero => simpa using hu0
    | succ k ih =>
      obtain ⟨u_pre, hlim, hjk⟩ := hjump k
      have hlt_k := strictMono_jumpArrival hτ hτ0 (Nat.lt_succ_self k)
      have hlim_model : Tendsto u (𝓝[<] (jumpArrival τ (k + 1)))
          (𝓝 ((Γ (x k)).realOperator (jumpInterarrival τ k) (u (jumpArrival τ k)))) := by
        have hc : ContinuousAt
            (fun s : ℝ ↦ (Γ (x k)).realOperator (s - jumpArrival τ k) (u (jumpArrival τ k)))
            (jumpArrival τ (k + 1)) :=
          (((Γ (x k)).continuous_realOperator_apply _).comp (continuous_sub_right _)).continuousAt
        refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hlt_k] with s hs
        exact (hinterval k hs.1.le hs.2).symm
      rw [hjk, tendsto_nhds_unique hlim hlim_model, ih, leftDiscreteEvolution_succ,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  set n := epochCount τ t
  rw [hinterval n (jumpArrival_epochCount_le hτ ht) (lt_jumpArrival_epochCount_succ hτ t),
    hdisc n, leftRandomEvolution_of_lt hτ x Γ D (jumpArrival_epochCount_le hτ ht)
      (lt_jumpArrival_epochCount_succ hτ t), ContinuousLinearMap.comp_apply]

end CompleteIntegralEquations
/-- **Post-Jump vs Pre-Jump Left-Limit Sharpness Counterexample**: on `B = ℝ` with `τ k = k + 1`
and `f = 1`, replacing pre-jump `leftPreJumpEvolution` by post-jump `V(τ_k)` yields `1 ≠ 0` when
`D = 0` (`1/2 ≠ 0` for any putative solution) and has no solution when `D = 2 • id`. -/
theorem exists_postJump_integral_eq_inconsistent :
    ∃ (τ : ℕ → ℝ) (x : ℕ → Unit),
      IsOrderlyJumpSeq τ ∧ 0 < τ 0 ∧
      (let Γ : Unit → TauCeti.Semigroups.StronglyContinuousSemigroup ℝ :=
          fun _ ↦ TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ;
        let D0 : Unit → (ℝ →L[ℝ] ℝ) := fun _ ↦ 0;
        leftRandomEvolution τ x Γ D0 (τ 0) 1 = 0 ∧
        (1 : ℝ) + ∑ k ∈ Finset.range (epochCount τ (τ 0)),
          (D0 (x (k + 1)) - ContinuousLinearMap.id ℝ ℝ)
            (leftRandomEvolution τ x Γ D0 (τ k) 1) = 1 ∧
        ∀ u : ℝ → ℝ,
          u (τ 0) = (1 : ℝ) + ∑ k ∈ Finset.range (epochCount τ (τ 0)),
            (D0 (x (k + 1)) - ContinuousLinearMap.id ℝ ℝ) (u (τ k)) →
          u (τ 0) = 1 / 2 ∧ u (τ 0) ≠ leftRandomEvolution τ x Γ D0 (τ 0) 1) ∧
      (let D2 : Unit → (ℝ →L[ℝ] ℝ) := fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ;
        ¬ ∃ u : ℝ → ℝ, ∀ t : ℝ, 0 ≤ t →
          u t = (1 : ℝ) + ∑ k ∈ Finset.range (epochCount τ t),
            (D2 (x (k + 1)) - ContinuousLinearMap.id ℝ ℝ) (u (τ k))) := by
  let τ : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hτ : IsOrderlyJumpSeq τ := ⟨by simp [τ], fun a b hab ↦ by
    dsimp [τ]; linarith [Nat.cast_lt (α := ℝ).mpr hab],
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨⌈b⌉₊, fun n hn ↦ by
      dsimp [τ]; linarith [Nat.le_ceil b, Nat.cast_le (α := ℝ).mpr hn]⟩⟩
  have hτ0 : 0 < τ 0 := by simp [τ]
  refine ⟨τ, fun _ ↦ (), hτ, hτ0, ?_, ?_⟩
  · dsimp only
    have hV0 : leftRandomEvolution τ (fun _ ↦ ())
        (fun _ ↦ TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ) (fun _ ↦ 0) (τ 0) 1 = 0 := by
      rw [show τ 0 = jumpArrival τ 1 from rfl, leftRandomEvolution_jumpArrival hτ hτ0]; simp
    refine ⟨hV0, ?_, ?_⟩
    · rw [epochCount_apply_jump hτ 0, Finset.sum_range_one, hV0]; simp
    · intro u hu
      rw [epochCount_apply_jump hτ 0, Finset.sum_range_one] at hu
      simp only [zero_sub, neg_apply, ContinuousLinearMap.id_apply] at hu
      have hu_half : u (τ 0) = 1 / 2 :=
        (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr (by linarith)
      exact ⟨hu_half, by rw [hu_half, hV0]; norm_num⟩
  · dsimp only
    rintro ⟨u, hu⟩
    have h1 := hu (τ 0) (hτ.nonneg 0)
    rw [epochCount_apply_jump hτ 0, Finset.sum_range_one] at h1
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at h1
    linarith

end IntegralEquations
/-! ### Section 4: Contraction norm monotonicity and compact-embedding tightness -/

section ContractionAndCompactTightness
variable {X H B : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

private lemma norm_apply_le_of_opNorm_le_one {T : H →L[ℝ] H} (hT : ‖T‖ ≤ 1) (h : H) :
    ‖T h‖ ≤ ‖h‖ := (T.le_opNorm h).trans (mul_le_of_le_one_left (norm_nonneg h) hT)
/-- Operator-norm contractivity of `leftDiscreteEvolution` under contraction semigroups `Γc` and
contractive jumps `∀ y, ‖D y‖ ≤ 1`. -/
theorem opNorm_leftDiscreteEvolution_le_one (τ : ℕ → ℝ) (x : ℕ → X)
    (Γc : X → TauCeti.Semigroups.ContractionSemigroup H)
    {D : X → (H →L[ℝ] H)} (hD : ∀ y : X, ‖D y‖ ≤ 1) (n : ℕ) :
    ‖leftDiscreteEvolution τ x (fun y ↦ (Γc y).toStronglyContinuousSemigroup) D n‖ ≤ 1 := by
  induction n with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [leftDiscreteEvolution_succ]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hD _) (ContinuousLinearMap.opNorm_comp_le _ _)
        (norm_nonneg _) zero_le_one).trans
        (by simpa using mul_le_mul ((Γc (x k)).contracting_real _) ih (norm_nonneg _) zero_le_one))
/-- Operator-norm contractivity of `rightDiscreteEvolution` under contraction semigroups `Γc` and
contractive jumps `∀ y, ‖D y‖ ≤ 1`. -/
theorem opNorm_rightDiscreteEvolution_le_one (τ : ℕ → ℝ) (x : ℕ → X)
    (Γc : X → TauCeti.Semigroups.ContractionSemigroup H)
    {D : X → (H →L[ℝ] H)} (hD : ∀ y : X, ‖D y‖ ≤ 1) (n : ℕ) :
    ‖rightDiscreteEvolution τ x (fun y ↦ (Γc y).toStronglyContinuousSemigroup) D n‖ ≤ 1 := by
  induction n with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [rightDiscreteEvolution_succ]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul ih (ContinuousLinearMap.opNorm_comp_le _ _)
      (norm_nonneg _) zero_le_one).trans ?_
    have hmul : ‖(Γc (x k)).realOperator (jumpInterarrival τ k)‖ * ‖D (x (k + 1))‖ ≤ 1 * 1 :=
      mul_le_mul ((Γc (x k)).contracting_real _) (hD _) (norm_nonneg _) zero_le_one
    nlinarith [norm_nonneg ((Γc (x k)).realOperator (jumpInterarrival τ k)),
      norm_nonneg (D (x (k + 1)))]
/-- Operator-norm contractivity of `leftRandomEvolution` at every real time `t`. -/
theorem opNorm_leftRandomEvolution_le_one (τ : ℕ → ℝ) (x : ℕ → X)
    (Γc : X → TauCeti.Semigroups.ContractionSemigroup H)
    {D : X → (H →L[ℝ] H)} (hD : ∀ y : X, ‖D y‖ ≤ 1) (t : ℝ) :
    ‖leftRandomEvolution τ x (fun y ↦ (Γc y).toStronglyContinuousSemigroup) D t‖ ≤ 1 := by
  rw [leftRandomEvolution_def]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
    simpa using mul_le_mul ((Γc _).contracting_real _)
      (opNorm_leftDiscreteEvolution_le_one τ x Γc hD _) (norm_nonneg _) zero_le_one
/-- Operator-norm contractivity of `rightRandomEvolution` at every real time `t`. -/
theorem opNorm_rightRandomEvolution_le_one (τ : ℕ → ℝ) (x : ℕ → X)
    (Γc : X → TauCeti.Semigroups.ContractionSemigroup H)
    {D : X → (H →L[ℝ] H)} (hD : ∀ y : X, ‖D y‖ ≤ 1) (t : ℝ) :
    ‖rightRandomEvolution τ x (fun y ↦ (Γc y).toStronglyContinuousSemigroup) D t‖ ≤ 1 := by
  rw [rightRandomEvolution_def]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
    simpa using mul_le_mul (opNorm_rightDiscreteEvolution_le_one τ x Γc hD _)
      ((Γc _).contracting_real _) (norm_nonneg _) zero_le_one
/-- Pointwise norm bound `‖leftRandomEvolution τ x Γc D t h‖ ≤ ‖h‖`. -/
theorem norm_leftRandomEvolution_le (τ : ℕ → ℝ) (x : ℕ → X)
    (Γc : X → TauCeti.Semigroups.ContractionSemigroup H)
    {D : X → (H →L[ℝ] H)} (hD : ∀ y : X, ‖D y‖ ≤ 1) (t : ℝ) (h : H) :
    ‖leftRandomEvolution τ x (fun y ↦ (Γc y).toStronglyContinuousSemigroup) D t h‖ ≤ ‖h‖ :=
  norm_apply_le_of_opNorm_le_one (opNorm_leftRandomEvolution_le_one τ x Γc hD t) h
/-- Pointwise norm bound `‖rightRandomEvolution τ x Γc D t h‖ ≤ ‖h‖`. -/
theorem norm_rightRandomEvolution_le (τ : ℕ → ℝ) (x : ℕ → X)
    (Γc : X → TauCeti.Semigroups.ContractionSemigroup H)
    {D : X → (H →L[ℝ] H)} (hD : ∀ y : X, ‖D y‖ ≤ 1) (t : ℝ) (h : H) :
    ‖rightRandomEvolution τ x (fun y ↦ (Γc y).toStronglyContinuousSemigroup) D t h‖ ≤ ‖h‖ :=
  norm_apply_le_of_opNorm_le_one (opNorm_rightRandomEvolution_le_one τ x Γc hD t) h
/-- Pathwise norm antitonicity of `t ↦ ‖leftRandomEvolution τ x Γc D t h‖` on `[0, ∞)`. -/
theorem antitoneOn_norm_leftRandomEvolution {τ : ℕ → ℝ} (hτ : IsOrderlyJumpSeq τ)
    (x : ℕ → X) (Γc : X → TauCeti.Semigroups.ContractionSemigroup H)
    {D : X → (H →L[ℝ] H)} (hD : ∀ y : X, ‖D y‖ ≤ 1) (h : H) :
    AntitoneOn (fun t ↦
      ‖leftRandomEvolution τ x (fun y ↦ (Γc y).toStronglyContinuousSemigroup) D t h‖) (Ici 0) := by
  let Γ := fun y ↦ (Γc y).toStronglyContinuousSemigroup
  intro s hs t _ht hst
  set m := epochCount τ s
  set n := epochCount τ t
  have hmn : m ≤ n := epochCount_mono hτ hst
  rcases hmn.eq_or_lt with h_eq | h_lt
  · have hs_lo := jumpArrival_epochCount_le hτ hs
    have hs_hi := lt_jumpArrival_epochCount_succ hτ s
    have ht_hi : t < jumpArrival τ (m + 1) := h_eq ▸ lt_jumpArrival_epochCount_succ hτ t
    change ‖leftRandomEvolution τ x Γ D t h‖ ≤ ‖leftRandomEvolution τ x Γ D s h‖
    rw [leftRandomEvolution_of_lt hτ x Γ D hs_lo hs_hi,
      leftRandomEvolution_of_lt hτ x Γ D (hs_lo.trans hst) ht_hi,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hsplit : t - jumpArrival τ m = (t - s) + (s - jumpArrival τ m) := by ring
    rw [hsplit, (Γ (x m)).realOperator_add_apply (t - s) (s - jumpArrival τ m)
      (sub_nonneg.mpr hst) (sub_nonneg.mpr hs_lo)]
    exact norm_apply_le_of_opNorm_le_one ((Γc (x m)).contracting_real (t - s)) _
  · have hstep_disc : ∀ {a b : ℕ}, a ≤ b →
        ‖leftDiscreteEvolution τ x Γ D b h‖ ≤ ‖leftDiscreteEvolution τ x Γ D a h‖ := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ k _ ih =>
        rw [leftDiscreteEvolution_succ, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply]
        exact (norm_apply_le_of_opNorm_le_one (hD _) _).trans
          ((norm_apply_le_of_opNorm_le_one ((Γc (x k)).contracting_real _) _).trans ih)
    have hfirst : ‖leftDiscreteEvolution τ x Γ D (m + 1) h‖ ≤
        ‖leftRandomEvolution τ x Γ D s h‖ := by
      have hs_lo := jumpArrival_epochCount_le hτ hs
      have hs_hi := lt_jumpArrival_epochCount_succ hτ s
      change _ ≤ ‖leftRandomEvolution τ x Γ D s h‖
      rw [leftRandomEvolution_of_lt hτ x Γ D hs_lo hs_hi, ContinuousLinearMap.comp_apply,
        leftDiscreteEvolution_succ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      have hsplit : jumpInterarrival τ m =
          (jumpArrival τ (m + 1) - s) + (s - jumpArrival τ m) := by
        rw [jumpInterarrival_apply]; ring
      rw [hsplit, (Γ (x m)).realOperator_add_apply _ _ (sub_nonneg.mpr hs_hi.le)
        (sub_nonneg.mpr hs_lo)]
      exact (norm_apply_le_of_opNorm_le_one (hD _) _).trans
        (norm_apply_le_of_opNorm_le_one ((Γc (x m)).contracting_real _) _)
    have hlast : ‖leftRandomEvolution τ x Γ D t h‖ ≤ ‖leftDiscreteEvolution τ x Γ D n h‖ := by
      rw [leftRandomEvolution_apply]
      exact norm_apply_le_of_opNorm_le_one ((Γc _).contracting_real _) _
    exact hlast.trans ((hstep_disc (Nat.succ_le_of_lt h_lt)).trans hfirst)
/-- **Deterministic Compact-Containment via Compact Embedding**: under a compact linear map
`j : H →L[ℝ] B`, a single compact set `K ⊆ B` contains `j (leftRandomEvolution τ x Γc D t h)`
uniformly across all `τ, x, Γc, D` (`‖D y‖ ≤ 1`) and `t ∈ ℝ`. -/
theorem exists_isCompact_forall_mem_leftRandomEvolution {j : H →L[ℝ] B}
    (hj : IsCompactOperator j) (h : H) :
    ∃ K : Set B, IsCompact K ∧
      ∀ (X : Type*) (τ : ℕ → ℝ) (x : ℕ → X)
        (Γc : X → TauCeti.Semigroups.ContractionSemigroup H)
        (D : X → (H →L[ℝ] H)),
        (∀ y : X, ‖D y‖ ≤ 1) → ∀ t : ℝ,
          j (leftRandomEvolution τ x
            (fun y ↦ (Γc y).toStronglyContinuousSemigroup) D t h) ∈ K := by
  obtain ⟨K, hK_comp, hK_sub⟩ :=
    (hj : IsCompactOperator (j : H →ₗ[ℝ] B)).image_closedBall_subset_compact ‖h‖
  refine ⟨K, hK_comp, fun X τ x Γc D hD t ↦ hK_sub ⟨_, ?_, rfl⟩⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_leftRandomEvolution_le τ x Γc hD t h
/-- **Deterministic Compact-Containment for Right Random Evolutions**: under a compact linear map
`j : H →L[ℝ] B`, a single compact set `K ⊆ B` contains `j (rightRandomEvolution τ x Γc D t h)`
uniformly across all `τ, x, Γc, D` (`‖D y‖ ≤ 1`) and `t ∈ ℝ`. -/
theorem exists_isCompact_forall_mem_rightRandomEvolution {j : H →L[ℝ] B}
    (hj : IsCompactOperator j) (h : H) :
    ∃ K : Set B, IsCompact K ∧
      ∀ (X : Type*) (τ : ℕ → ℝ) (x : ℕ → X)
        (Γc : X → TauCeti.Semigroups.ContractionSemigroup H)
        (D : X → (H →L[ℝ] H)),
        (∀ y : X, ‖D y‖ ≤ 1) → ∀ t : ℝ,
          j (rightRandomEvolution τ x
            (fun y ↦ (Γc y).toStronglyContinuousSemigroup) D t h) ∈ K := by
  obtain ⟨K, hK_comp, hK_sub⟩ :=
    (hj : IsCompactOperator (j : H →ₗ[ℝ] B)).image_closedBall_subset_compact ‖h‖
  refine ⟨K, hK_comp, fun X τ x Γc D hD t ↦ hK_sub ⟨_, ?_, rfl⟩⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_rightRandomEvolution_le τ x Γc hD t h
/-- **Probabilistic Compact-Containment (Tightness) of Stochastic Random Evolutions**: for any
probability measure `P`, compact operator `j : H →L[ℝ] B`, initial vector `h : H`, and `Δ ≥ 0`,
there exists a compact set `K ⊆ B` containing `t ↦ j (V_L(t) h)` on `[0, T]` with
`P.real`-probability at least `1 - Δ`. -/
theorem exists_isCompact_probReal_forall_Icc_leftRandomEvolution_ge {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {j : H →L[ℝ] B}
    (hj : IsCompactOperator j) (h : H) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ K : Set B, IsCompact K ∧
      ∀ (τ : Ω → ℕ → ℝ) (x : Ω → ℕ → X)
        (Γc : X → TauCeti.Semigroups.ContractionSemigroup H)
        (D : X → (H →L[ℝ] H)),
        (∀ y : X, ‖D y‖ ≤ 1) → ∀ T : ℝ,
          1 - Δ ≤ P.real {ω | ∀ t ∈ Icc 0 T,
            j (leftRandomEvolution (τ ω) (x ω)
              (fun y ↦ (Γc y).toStronglyContinuousSemigroup) D t h) ∈ K} := by
  obtain ⟨K, hK_comp, hK_mem⟩ := exists_isCompact_forall_mem_leftRandomEvolution hj h
  refine ⟨K, hK_comp, fun τ x Γc D hD T ↦ ?_⟩
  have huniv : {ω : Ω | ∀ t ∈ Icc 0 T,
      j (leftRandomEvolution (τ ω) (x ω)
        (fun y ↦ (Γc y).toStronglyContinuousSemigroup) D t h) ∈ K} = univ :=
    eq_univ_of_forall fun ω t _ ↦ hK_mem X (τ ω) (x ω) Γc D hD t
  rw [huniv, probReal_univ]; linarith

end ContractionAndCompactTightness
/-! ### Section 5: Bochner compensated discrete martingale & weak predictable quadratic variation -/

section CompensatedMartingale
variable {Ω B : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup B] [NormedSpace ℝ B]
/-- Bochner **compensated discrete martingale**:
`compensatedMartingaleSeq ℱ P Y n ω = Y n ω - Y 0 ω - ∑ k ∈ range n, P[Y (k+1) - Y k | ℱ k] ω`. -/
def compensatedMartingaleSeq (ℱ : Filtration ℕ m) (P : Measure Ω) (Y : ℕ → Ω → B)
    (n : ℕ) (ω : Ω) : B :=
  Y n ω - Y 0 ω - ∑ k ∈ Finset.range n, P[Y (k + 1) - Y k | ℱ k] ω
/-- Defining equation for `compensatedMartingaleSeq`. -/
theorem compensatedMartingaleSeq_def (ℱ : Filtration ℕ m) (P : Measure Ω) (Y : ℕ → Ω → B)
    (n : ℕ) (ω : Ω) :
    compensatedMartingaleSeq ℱ P Y n ω =
      Y n ω - Y 0 ω - ∑ k ∈ Finset.range n, P[Y (k + 1) - Y k | ℱ k] ω := by rfl
@[simp, grind =] theorem compensatedMartingaleSeq_zero (ℱ : Filtration ℕ m) (P : Measure Ω)
    (Y : ℕ → Ω → B) (ω : Ω) : compensatedMartingaleSeq ℱ P Y 0 ω = 0 := by
  simp [compensatedMartingaleSeq_def]
@[simp, grind =] theorem compensatedMartingaleSeq_succ (ℱ : Filtration ℕ m) (P : Measure Ω)
    (Y : ℕ → Ω → B) (n : ℕ) (ω : Ω) :
    compensatedMartingaleSeq ℱ P Y (n + 1) ω =
      compensatedMartingaleSeq ℱ P Y n ω +
        (Y (n + 1) ω - Y n ω - P[Y (n + 1) - Y n | ℱ n] ω) := by
  rw [compensatedMartingaleSeq_def, compensatedMartingaleSeq_def, Finset.sum_range_succ]; abel
/-- One-step martingale-difference increment of `compensatedMartingaleSeq`. -/
theorem compensatedMartingaleSeq_sub_prev (ℱ : Filtration ℕ m) (P : Measure Ω) (Y : ℕ → Ω → B)
    (n : ℕ) (ω : Ω) :
    compensatedMartingaleSeq ℱ P Y (n + 1) ω - compensatedMartingaleSeq ℱ P Y n ω =
      Y (n + 1) ω - Y n ω - P[Y (n + 1) - Y n | ℱ n] ω := by
  rw [compensatedMartingaleSeq_succ]; abel
/-- Relation to Mathlib's `martingalePart`:
`compensatedMartingaleSeq ℱ P Y n = martingalePart Y ℱ P n - Y 0`. -/
theorem compensatedMartingaleSeq_eq_martingalePart_sub_zero (ℱ : Filtration ℕ m) (P : Measure Ω)
    (Y : ℕ → Ω → B) (n : ℕ) :
    compensatedMartingaleSeq ℱ P Y n = martingalePart Y ℱ P n - Y 0 := by
  ext ω
  simp only [compensatedMartingaleSeq_def, martingalePart, predictablePart, Pi.sub_apply,
    Finset.sum_apply]; abel
/-- Strong `ℱ`-adaptedness of `compensatedMartingaleSeq ℱ P Y`. -/
theorem stronglyAdapted_compensatedMartingaleSeq {ℱ : Filtration ℕ m} (P : Measure Ω)
    {Y : ℕ → Ω → B} (hY : StronglyAdapted ℱ Y) :
    StronglyAdapted ℱ (compensatedMartingaleSeq ℱ P Y) := fun n ↦ by
  rw [compensatedMartingaleSeq_eq_martingalePart_sub_zero]
  exact (stronglyAdapted_martingalePart hY n).sub ((hY 0).mono (ℱ.mono (Nat.zero_le n)))

section CompleteMartingale
variable [CompleteSpace B]
/-- Integrability of `compensatedMartingaleSeq ℱ P Y n` when each `Y k` is `P`-integrable. -/
theorem integrable_compensatedMartingaleSeq {ℱ : Filtration ℕ m} {P : Measure Ω}
    {Y : ℕ → Ω → B} (hY_int : ∀ n, Integrable (Y n) P) (n : ℕ) :
    Integrable (compensatedMartingaleSeq ℱ P Y n) P := by
  rw [compensatedMartingaleSeq_eq_martingalePart_sub_zero]
  exact (integrable_martingalePart hY_int n).sub (hY_int 0)
/-- **Bochner Compensated Discrete Martingale Theorem**: `compensatedMartingaleSeq ℱ P Y` is an
`(ℱ, P)`-martingale starting at `0`. -/
theorem martingale_compensatedMartingaleSeq {ℱ : Filtration ℕ m} {P : Measure Ω}
    [SigmaFiniteFiltration P ℱ] {Y : ℕ → Ω → B}
    (hY_adap : StronglyAdapted ℱ Y) (hY_int : ∀ n, Integrable (Y n) P) :
    Martingale (compensatedMartingaleSeq ℱ P Y) ℱ P := by
  have hM0 : Martingale (fun _ ↦ Y 0) ℱ P :=
    ⟨fun n ↦ (hY_adap 0).mono (ℱ.mono (Nat.zero_le n)), fun i _ _ ↦
      (condExp_of_stronglyMeasurable (ℱ.le i)
        ((hY_adap 0).mono (ℱ.mono (Nat.zero_le i))) (hY_int 0)).eventuallyEq⟩
  refine ((martingale_martingalePart hY_adap hY_int).sub hM0).congr
    (stronglyAdapted_compensatedMartingaleSeq P hY_adap) fun n ↦ EventuallyEq.of_eq ?_
  ext ω; simp only [Pi.sub_apply, compensatedMartingaleSeq_eq_martingalePart_sub_zero]
/-- **Martingale-Difference Representation**: `compensatedMartingaleSeq ℱ P Y n =ᵐ[P]
∑ k ∈ range n, (Y (k + 1) - P[Y (k + 1) | ℱ k])`. -/
theorem compensatedMartingaleSeq_ae_eq_sum_sub_condExp {ℱ : Filtration ℕ m} {P : Measure Ω}
    [SigmaFiniteFiltration P ℱ] {Y : ℕ → Ω → B}
    (hY_adap : StronglyAdapted ℱ Y) (hY_int : ∀ n, Integrable (Y n) P) (n : ℕ) :
    compensatedMartingaleSeq ℱ P Y n =ᵐ[P]
      fun ω ↦ ∑ k ∈ Finset.range n, (Y (k + 1) ω - P[Y (k + 1) | ℱ k] ω) := by
  have hterm : ∀ k ∈ Finset.range n,
      (Y (k + 1) - Y k - P[Y (k + 1) - Y k | ℱ k]) =ᵐ[P] (Y (k + 1) - P[Y (k + 1) | ℱ k]) := by
    intro k _
    have hYk := condExp_of_stronglyMeasurable (ℱ.le k) (hY_adap k) (hY_int k)
    filter_upwards [condExp_sub (hY_int (k + 1)) (hY_int k) (ℱ k)] with ω hsub
    simp only [Pi.sub_apply, hYk] at hsub ⊢; rw [hsub]; abel
  filter_upwards [eventuallyEq_sum hterm] with ω hω
  rw [compensatedMartingaleSeq_def, (Finset.sum_range_sub (fun k ↦ Y k ω) n).symm,
    ← Finset.sum_sub_distrib]
  simpa only [Finset.sum_apply, Pi.sub_apply] using hω
/-- Dual-pairing commutation for `compensatedMartingaleSeq`. -/
theorem map_compensatedMartingaleSeq_ae_eq {ℱ : Filtration ℕ m} {P : Measure Ω}
    {Y : ℕ → Ω → B} (hY_int : ∀ n, Integrable (Y n) P) (l : B →L[ℝ] ℝ) (n : ℕ) :
    (fun ω ↦ l (compensatedMartingaleSeq ℱ P Y n ω)) =ᵐ[P]
      compensatedMartingaleSeq ℱ P (fun k ω ↦ l (Y k ω)) n := by
  have hterm : ∀ k ∈ Finset.range n,
      (fun ω ↦ l (P[Y (k + 1) - Y k | ℱ k] ω)) =ᵐ[P]
        P[(fun ω ↦ l (Y (k + 1) ω)) - (fun ω ↦ l (Y k ω)) | ℱ k] := by
    intro k _
    have hcomm := l.comp_condExp_comm (m := ℱ k) ((hY_int (k + 1)).sub (hY_int k))
    have hfn : l ∘ (Y (k + 1) - Y k) = (fun ω ↦ l (Y (k + 1) ω)) - fun ω ↦ l (Y k ω) := by
      ext ω; simp [Function.comp_apply, map_sub]
    rwa [hfn] at hcomm
  filter_upwards [eventuallyEq_sum hterm] with ω hω
  simp only [Finset.sum_apply] at hω
  rw [compensatedMartingaleSeq_def, compensatedMartingaleSeq_def, map_sub, map_sub, map_sum, hω]
/-- **Exact Weak Predictable Quadratic Variation Identity**: for `l : B →L[ℝ] ℝ` with
`∀ n, MemLp (fun ω ↦ l (Y n ω)) 2 P` on a `σ`-finite filtration `(ℱ, P)`,
`⟨l(M)⟩_n =ᵐ[P] ∑_{k < n} (P[(l(Y_{k+1} - Y_k))^2 | ℱ_k] - (P[l(Y_{k+1} - Y_k) | ℱ_k])^2)`. -/
theorem predictableQuadVariation_map_compensatedMartingaleSeq_ae_eq {ℱ : Filtration ℕ m}
    {P : Measure Ω} [IsFiniteMeasure P] {Y : ℕ → Ω → B}
    (hY_int : ∀ n, Integrable (Y n) P)
    (l : B →L[ℝ] ℝ) (hL2 : ∀ n, MemLp (fun ω ↦ l (Y n ω)) 2 P) (n : ℕ) :
    predictableQuadVariation (fun k ω ↦ l (compensatedMartingaleSeq ℱ P Y k ω)) ℱ P n =ᵐ[P]
      fun ω ↦ ∑ k ∈ Finset.range n,
        (P[fun ω' ↦ (l (Y (k + 1) ω' - Y k ω')) ^ 2 | ℱ k] ω -
          (P[fun ω' ↦ l (Y (k + 1) ω' - Y k ω') | ℱ k] ω) ^ 2) := by
  have hterm : ∀ k ∈ Finset.range n,
      P[fun ω' ↦ ‖l (compensatedMartingaleSeq ℱ P Y (k + 1) ω') -
          l (compensatedMartingaleSeq ℱ P Y k ω')‖ ^ 2 | ℱ k] =ᵐ[P]
        (P[fun ω' ↦ (l (Y (k + 1) ω' - Y k ω')) ^ 2 | ℱ k] -
          fun ω ↦ (P[fun ω' ↦ l (Y (k + 1) ω' - Y k ω') | ℱ k] ω) ^ 2) := by
    intro k _
    let Δ : Ω → ℝ := fun ω ↦ l (Y (k + 1) ω - Y k ω)
    let c : Ω → ℝ := P[Δ | ℱ k]
    have hΔ_L2 : MemLp Δ 2 P := by
      have heq : Δ = (fun ω ↦ l (Y (k + 1) ω)) - fun ω ↦ l (Y k ω) := by
        ext ω; simp [Δ, map_sub]
      rw [heq]; exact (hL2 (k + 1)).sub (hL2 k)
    have hc_L2 : MemLp c 2 P := hΔ_L2.condExp one_le_two
    have hΔ2_int : Integrable (fun ω ↦ Δ ω ^ 2) P := by
      simpa only [Real.norm_eq_abs, sq_abs] using hΔ_L2.integrable_norm_pow (by norm_num)
    have hc2_int : Integrable (fun ω ↦ c ω ^ 2) P := by
      simpa only [Real.norm_eq_abs, sq_abs] using hc_L2.integrable_norm_pow (by norm_num)
    have hcross_int : Integrable (fun ω ↦ c ω * Δ ω) P :=
      hc_L2.integrable_mul hΔ_L2 (p := 2) (q := 2)
    have hl_comm : (fun ω ↦ l (P[Y (k + 1) - Y k | ℱ k] ω)) =ᵐ[P] c := by
      have hcomm := l.comp_condExp_comm (m := ℱ k) ((hY_int (k + 1)).sub (hY_int k))
      have hfn : l ∘ (Y (k + 1) - Y k) = Δ := by ext ω; simp [Function.comp_apply, Δ]
      rwa [hfn] at hcomm
    have hinc_ae : (fun ω' ↦ ‖l (compensatedMartingaleSeq ℱ P Y (k + 1) ω') -
          l (compensatedMartingaleSeq ℱ P Y k ω')‖ ^ 2) =ᵐ[P]
        fun ω' ↦ Δ ω' ^ 2 - 2 * (c ω' * Δ ω') + c ω' ^ 2 := by
      filter_upwards [hl_comm] with ω hω
      have hdiff : l (compensatedMartingaleSeq ℱ P Y (k + 1) ω) -
          l (compensatedMartingaleSeq ℱ P Y k ω) = Δ ω - c ω := by
        rw [← map_sub, compensatedMartingaleSeq_sub_prev, map_sub, hω]
      rw [hdiff, Real.norm_eq_abs, sq_abs]; ring
    have hc_meas : StronglyMeasurable[ℱ k] c := stronglyMeasurable_condExp
    have hpull_cross : P[fun ω' ↦ 2 * (c ω' * Δ ω') | ℱ k] =ᵐ[P] fun ω ↦ 2 * c ω ^ 2 := by
      have hsmul : (fun ω' ↦ 2 * (c ω' * Δ ω')) = (2 : ℝ) • (c * Δ) := by
        ext ω'; simp [smul_eq_mul]
      rw [hsmul]
      refine (condExp_smul (2 : ℝ) (c * Δ) (ℱ k)).trans ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hc_meas hcross_int
        (hΔ_L2.integrable one_le_two)] with ω hω
      simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at hω ⊢; rw [hω, sq]
    have hc2_cond : P[fun ω' ↦ c ω' ^ 2 | ℱ k] = fun ω' ↦ c ω' ^ 2 :=
      condExp_of_stronglyMeasurable (ℱ.le k) (hc_meas.pow 2) hc2_int
    have hcond_exp := (condExp_add (hΔ2_int.sub (hcross_int.const_mul 2)) hc2_int (ℱ k)).trans
      ((condExp_sub hΔ2_int (hcross_int.const_mul 2) (ℱ k)).add EventuallyEq.rfl)
    refine (condExp_congr_ae hinc_ae).trans (hcond_exp.trans ?_)
    filter_upwards [hpull_cross] with ω hcr
    rw [hc2_cond]; simp only [Pi.add_apply, Pi.sub_apply, hcr]; ring
  filter_upwards [eventuallyEq_sum hterm] with ω hω
  rw [predictableQuadVariation_def]; simpa only [Finset.sum_apply, Pi.sub_apply] using hω
/-- **Weak Compensated Square Martingale Identity**: `(l(M_n))^2 -
∑_{k < n} (P[(l(ΔY_k))^2 | ℱ_k] - (P[l(ΔY_k) | ℱ_k])^2)` is a real `(ℱ, P)`-martingale. -/
theorem martingale_sq_map_compensatedMartingaleSeq_sub {ℱ : Filtration ℕ m} {P : Measure Ω}
    [IsFiniteMeasure P] {Y : ℕ → Ω → B}
    (hY_adap : StronglyAdapted ℱ Y) (hY_int : ∀ n, Integrable (Y n) P)
    (l : B →L[ℝ] ℝ) (hL2 : ∀ n, MemLp (fun ω ↦ l (Y n ω)) 2 P) :
    Martingale (fun n ω ↦
      (l (compensatedMartingaleSeq ℱ P Y n ω)) ^ 2 -
        ∑ k ∈ Finset.range n,
          (P[fun ω' ↦ (l (Y (k + 1) ω' - Y k ω')) ^ 2 | ℱ k] ω -
            (P[fun ω' ↦ l (Y (k + 1) ω' - Y k ω') | ℱ k] ω) ^ 2)) ℱ P := by
  let M_l : ℕ → Ω → ℝ := fun n ω ↦ l (compensatedMartingaleSeq ℱ P Y n ω)
  have hMl_mart : Martingale M_l ℱ P :=
    (martingale_compensatedMartingaleSeq (ℱ := ℱ) (P := P) (Y := fun k ω ↦ l (Y k ω))
      (fun k ↦ l.continuous.comp_stronglyMeasurable (hY_adap k))
      (fun k ↦ (hL2 k).integrable one_le_two)).congr
      (fun k ↦ l.continuous.comp_stronglyMeasurable
        (stronglyAdapted_compensatedMartingaleSeq P hY_adap k))
      fun k ↦ (map_compensatedMartingaleSeq_ae_eq hY_int l k).symm
  have hMl_L2 : ∀ n, MemLp (M_l n) 2 P := fun n ↦ by
    have hsc_L2 : MemLp (compensatedMartingaleSeq ℱ P (fun k ω ↦ l (Y k ω)) n) 2 P := by
      have hfn : compensatedMartingaleSeq ℱ P (fun k ω ↦ l (Y k ω)) n =
          ((fun ω ↦ l (Y n ω)) - fun ω ↦ l (Y 0 ω)) -
            ∑ k ∈ Finset.range n, P[(fun ω ↦ l (Y (k + 1) ω)) - fun ω ↦ l (Y k ω) | ℱ k] := by
        ext ω; simp [compensatedMartingaleSeq_def]
      rw [hfn]
      exact ((hL2 n).sub (hL2 0)).sub
        (memLp_finsetSum' _ fun k _ ↦ ((hL2 (k + 1)).sub (hL2 k)).condExp one_le_two)
    exact hsc_L2.ae_eq (map_compensatedMartingaleSeq_ae_eq hY_int l n).symm
  have hquad := hMl_mart.martingale_norm_sq_sub_predictableQuadVariation hMl_L2
  have hadap_target : StronglyAdapted ℱ (fun n ω ↦
      (l (compensatedMartingaleSeq ℱ P Y n ω)) ^ 2 -
        ∑ k ∈ Finset.range n,
          (P[fun ω' ↦ (l (Y (k + 1) ω' - Y k ω')) ^ 2 | ℱ k] ω -
            (P[fun ω' ↦ l (Y (k + 1) ω' - Y k ω') | ℱ k] ω) ^ 2)) := fun n ↦ by
    refine ((hMl_mart.stronglyAdapted n).pow 2).sub ?_
    have hsum_fn : (fun ω ↦ ∑ k ∈ Finset.range n,
        (P[fun ω' ↦ (l (Y (k + 1) ω' - Y k ω')) ^ 2 | ℱ k] ω -
          (P[fun ω' ↦ l (Y (k + 1) ω' - Y k ω') | ℱ k] ω) ^ 2)) =
        ∑ k ∈ Finset.range n,
          (P[fun ω' ↦ (l (Y (k + 1) ω' - Y k ω')) ^ 2 | ℱ k] -
            fun ω ↦ (P[fun ω' ↦ l (Y (k + 1) ω' - Y k ω') | ℱ k] ω) ^ 2) := by
      ext ω; simp [Finset.sum_apply]
    rw [hsum_fn]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      (stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.pow 2)).mono
        (ℱ.mono (Finset.mem_range.mp hk).le)
  refine hquad.congr hadap_target fun n ↦ ?_
  filter_upwards [predictableQuadVariation_map_compensatedMartingaleSeq_ae_eq
    hY_int l hL2 n] with ω hω
  dsimp only [M_l] at hω ⊢; rw [Real.norm_eq_abs, sq_abs, hω]

end CompleteMartingale
/-- **Sharpness Counterexample for Uncentered Weak Quadratic Variation (`eq. (19)`)**: for
`Y n _ = n` on `(Unit, Measure.dirac ())` and `l = id`, `M_n = 0` while the uncentered sum equals
`n`, so `(l(M_n))^2 - ∑_{k < n} E[(l(ΔY_k))^2 | ℱ_k] = -n` is not a martingale. -/
theorem exists_uncentered_weak_quadVariation_not_martingale :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (P : Measure Unit) (_ : IsProbabilityMeasure P) (_ : SigmaFiniteFiltration P ℱ)
      (Y : ℕ → Unit → ℝ) (l : ℝ →L[ℝ] ℝ),
      StronglyAdapted ℱ Y ∧
      (∀ n, MemLp (fun ω ↦ l (Y n ω)) 2 P) ∧
      (∀ n ω, compensatedMartingaleSeq ℱ P Y n ω = 0) ∧
      (∀ n ω, ∑ k ∈ Finset.range n,
        P[fun ω' ↦ (l (Y (k + 1) ω' - Y k ω')) ^ 2 | ℱ k] ω = (n : ℝ)) ∧
      ¬ Martingale (fun n ω ↦
        (l (compensatedMartingaleSeq ℱ P Y n ω)) ^ 2 -
          ∑ k ∈ Finset.range n, P[fun ω' ↦ (l (Y (k + 1) ω' - Y k ω')) ^ 2 | ℱ k] ω) ℱ P := by
  let P : Measure Unit := Measure.dirac ()
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) := ⊤
  let Y : ℕ → Unit → ℝ := fun n _ ↦ (n : ℝ)
  let l : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have hM0 : ∀ n ω, compensatedMartingaleSeq ℱ P Y n ω = 0 := fun n ω ↦ by
    rw [compensatedMartingaleSeq_def]
    have hsum : ∑ k ∈ Finset.range n, P[Y (k + 1) - Y k | ℱ k] ω = (n : ℝ) := by
      have hc : ∀ k ∈ Finset.range n, P[Y (k + 1) - Y k | ℱ k] ω = 1 := fun k _ ↦ by
        rw [show Y (k + 1) - Y k = fun _ ↦ (1 : ℝ) from by ext _; simp [Y],
          condExp_const (ℱ.le k) (1 : ℝ)]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    change Y n ω - Y 0 ω - ∑ k ∈ Finset.range n, P[Y (k + 1) - Y k | ℱ k] ω = 0
    rw [hsum]; simp [Y]
  have huncent : ∀ n ω, ∑ k ∈ Finset.range n,
      P[fun ω' ↦ (l (Y (k + 1) ω' - Y k ω')) ^ 2 | ℱ k] ω = (n : ℝ) := fun n ω ↦ by
    have hc : ∀ k ∈ Finset.range n,
        P[fun ω' ↦ (l (Y (k + 1) ω' - Y k ω')) ^ 2 | ℱ k] ω = 1 := fun k _ ↦ by
      rw [show (fun ω' : Unit ↦ (l (Y (k + 1) ω' - Y k ω')) ^ 2) = fun _ ↦ (1 : ℝ) from by
        ext _; simp [Y, l], condExp_const (ℱ.le k) (1 : ℝ)]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  refine ⟨ℱ, P, inferInstance, inferInstance, Y, l, fun _ ↦ stronglyMeasurable_const,
    fun n ↦ memLp_const (n : ℝ), hM0, huncent, fun hmart ↦ ?_⟩
  have heq := hmart.setIntegral_eq (Nat.zero_le 1) (@MeasurableSet.univ Unit (ℱ 0))
  simp only [Measure.restrict_univ, hM0, ContinuousLinearMap.id_apply, l] at heq
  have h01 : (fun ω : Unit ↦ 0 ^ 2 - ∑ k ∈ Finset.range 1,
      P[fun ω' ↦ (Y (k + 1) ω' - Y k ω') ^ 2 | ℱ k] ω) = fun _ ↦ (-1 : ℝ) := by
    ext ω
    have h1 := huncent 1 ω
    simp only [ContinuousLinearMap.id_apply, l] at h1
    rw [h1]
    norm_num
  have h00 : (fun ω : Unit ↦ (0 : ℝ) ^ 2 - ∑ k ∈ Finset.range 0,
      P[fun ω' ↦ (Y (k + 1) ω' - Y k ω') ^ 2 | ℱ k] ω) = 0 := by
    ext _; simp
  rw [h01, h00] at heq
  simp only [integral_const, probReal_univ, smul_eq_mul] at heq
  norm_num at heq
end CompensatedMartingale
end PaperLib.ProbabilityTheory
end
