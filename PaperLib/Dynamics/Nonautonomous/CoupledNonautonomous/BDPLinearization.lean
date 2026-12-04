module

public import PaperLib.Dynamics.Nonautonomous.CoupledNonautonomous.CoupledEvol
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Backes–Dragičević–Palmer Topological Linearization of Coupled Systems

This module proves the general Backes–Dragičević–Palmer (BDP) topological linearization theorem for
two-sided $\mathbb{Z}$-indexed coupled nonautonomous discrete systems
$x_{k+1} = A_k x_k + f_k(x_k, y_k)$, $y_{k+1} = g_k(y_k)$ on a real Banach space $X$ over a
topological base space $Y$, using an arbitrary bounded linear operator sequence
$P : \mathbb{Z} \to \mathcal{L}(X)$ (neither idempotency nor commutation with $A_n$ is assumed):

- Standing conditions `(B1)`–`(B4)` (`PaperLib.Dynamics.HasFiberBoundLip`,
  `PaperLib.Dynamics.HasFiniteGreenSum`, `PaperLib.Dynamics.HasContractiveGreenSum`,
  `PaperLib.Dynamics.HasInvStepContraction`, `PaperLib.Dynamics.HasFiberContSnd`) together with
  `ENNReal`-to-real summability and uniform-bound bridges.
- The Green conjugacy contraction operator `PaperLib.Dynamics.bdpContractionOp` on
  $\ell^\infty(\mathbb{Z}, X)$ and its unique fixed-point sequence
  `PaperLib.Dynamics.bdpFixedSeq`.
- Canonical fiber-preserving forward and backward conjugacies `PaperLib.Dynamics.bdpForwardConj`
  ($H_n$) and `PaperLib.Dynamics.bdpBackwardConj` ($\bar{H}_n$) with displacements
  `PaperLib.Dynamics.bdpForwardDisp` ($h_n$) and `PaperLib.Dynamics.bdpBackwardDisp` ($\bar{h}_n$).
- Complete proof of `PaperLib.Dynamics.bdp_topological_conjugacy`: uniform boundedness by $N$,
  trajectory intertwining, mutual global inverses, fiberwise continuity in $\xi$ (without
  `HasFiberContSnd`), and joint homeomorphism conjugacy `PaperLib.Dynamics.bdpHomeoConj` on
  $X \times Y$ (with `HasFiberContSnd`).

## Main declarations

- `PaperLib.Dynamics.HasFiberBoundLip`, `PaperLib.Dynamics.greenWeightedRowSumENN`,
  `PaperLib.Dynamics.greenBoundN`, `PaperLib.Dynamics.HasFiniteGreenSum`,
  `PaperLib.Dynamics.HasContractiveGreenSum`, `PaperLib.Dynamics.HasInvStepContraction`,
  `PaperLib.Dynamics.HasFiberContSnd`.
- `PaperLib.Dynamics.bdpContractionOp`, `PaperLib.Dynamics.contractingWith_bdpContractionOp`,
  `PaperLib.Dynamics.bdpFixedSeq`, `PaperLib.Dynamics.bdpForwardDisp`,
  `PaperLib.Dynamics.bdpBackwardDisp`, `PaperLib.Dynamics.bdpForwardConj`,
  `PaperLib.Dynamics.bdpBackwardConj`, `PaperLib.Dynamics.bdpHomeoConj`.
- `PaperLib.Dynamics.isCoupledDiscreteTrajectory_bdpForwardConj`,
  `PaperLib.Dynamics.isUncoupledDiscreteTrajectory_bdpBackwardConj`,
  `PaperLib.Dynamics.bdpBackwardConj_bdpForwardConj`,
  `PaperLib.Dynamics.bdpForwardConj_bdpBackwardConj`,
  `PaperLib.Dynamics.continuous_bdpBackwardDisp_fst`,
  `PaperLib.Dynamics.continuous_bdpForwardDisp_fst`,
  `PaperLib.Dynamics.continuous_bdpBackwardConj`, `PaperLib.Dynamics.continuous_bdpForwardConj`,
  `PaperLib.Dynamics.bdp_topological_conjugacy`.
- `PaperLib.Dynamics.bdpWitnessRotEquiv`, `PaperLib.Dynamics.bdpWitnessStepFamily`,
  `PaperLib.Dynamics.bdpWitnessProj`, `PaperLib.Dynamics.bdpWitnessForce`.
-/

public section

open Filter
open scoped Topology

namespace PaperLib.Dynamics

/-! ### Private `ENNReal` summability helpers -/

section Helpers

private lemma summable_real_of_tsum_ofReal_lt_top {α : Type*} {f : α → ℝ}
    (hf0 : ∀ a : α, 0 ≤ f a) (hlt : (∑' a : α, ENNReal.ofReal (f a)) < ⊤) :
    Summable f := by
  simp only [ENNReal.ofReal_eq_coe_nnreal (hf0 _)] at hlt
  exact NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hlt.ne)

private lemma tsum_real_le_of_tsum_ofReal_le {α : Type*} {f : α → ℝ}
    (hf0 : ∀ a : α, 0 ≤ f a) {C : ℝ} (hC : 0 ≤ C)
    (hle : (∑' a : α, ENNReal.ofReal (f a)) ≤ ENNReal.ofReal C) :
    Summable f ∧ (∑' a : α, f a) ≤ C := by
  have hs : Summable f :=
    summable_real_of_tsum_ofReal_lt_top hf0 (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hC, ENNReal.ofReal_tsum_of_nonneg hf0 hs]
  exact hle

end Helpers

/-! ### Standing hypotheses `(B1)`–`(B4)` and `ENNReal` Green-sum API -/

section StandingHypotheses

/-- Standing hypothesis `(B1)`: for every time `n : ℤ`, `μ n` and `γ n` are nonnegative,
`‖f n (x, y)‖ ≤ μ n` uniformly on `X × Y`, and `x ↦ f n (x, y)` is `γ n`-Lipschitz uniformly in
`y`. -/
def HasFiberBoundLip {X Y : Type*} [SeminormedAddCommGroup X]
    (f : ℤ → X × Y → X) (μ γ : ℤ → ℝ) : Prop :=
  (∀ n : ℤ, 0 ≤ μ n ∧ 0 ≤ γ n) ∧
    (∀ (n : ℤ) (x : X) (y : Y), ‖f n (x, y)‖ ≤ μ n) ∧
    (∀ (n : ℤ) (x₁ x₂ : X) (y : Y), ‖f n (x₁, y) - f n (x₂, y)‖ ≤ γ n * ‖x₁ - x₂‖)

/-- Definitional formula for `HasFiberBoundLip`. -/
lemma hasFiberBoundLip_def {X Y : Type*} [SeminormedAddCommGroup X]
    (f : ℤ → X × Y → X) (μ γ : ℤ → ℝ) :
    HasFiberBoundLip f μ γ =
      ((∀ n : ℤ, 0 ≤ μ n ∧ 0 ≤ γ n) ∧
        (∀ (n : ℤ) (x : X) (y : Y), ‖f n (x, y)‖ ≤ μ n) ∧
        (∀ (n : ℤ) (x₁ x₂ : X) (y : Y), ‖f n (x₁, y) - f n (x₂, y)‖ ≤ γ n * ‖x₁ - x₂‖)) := by
  rfl

@[grind =]
lemma hasFiberBoundLip_iff {X Y : Type*} [SeminormedAddCommGroup X]
    {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ} :
    HasFiberBoundLip f μ γ ↔
      (∀ n : ℤ, 0 ≤ μ n ∧ 0 ≤ γ n) ∧
        (∀ (n : ℤ) (x : X) (y : Y), ‖f n (x, y)‖ ≤ μ n) ∧
        (∀ (n : ℤ) (x₁ x₂ : X) (y : Y), ‖f n (x₁, y) - f n (x₂, y)‖ ≤ γ n * ‖x₁ - x₂‖) := by
  exact Iff.rfl

namespace HasFiberBoundLip

variable {X Y : Type*} [SeminormedAddCommGroup X] {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}

lemma mu_nonneg (h : HasFiberBoundLip f μ γ) (n : ℤ) : 0 ≤ μ n := (h.1 n).1

lemma gamma_nonneg (h : HasFiberBoundLip f μ γ) (n : ℤ) : 0 ≤ γ n := (h.1 n).2

lemma norm_le (h : HasFiberBoundLip f μ γ) (n : ℤ) (x : X) (y : Y) : ‖f n (x, y)‖ ≤ μ n :=
  h.2.1 n x y

lemma lipschitz_fst (h : HasFiberBoundLip f μ γ) (n : ℤ) (x₁ x₂ : X) (y : Y) :
    ‖f n (x₁, y) - f n (x₂, y)‖ ≤ γ n * ‖x₁ - x₂‖ :=
  h.2.2 n x₁ x₂ y

lemma lipschitzWith_fst (h : HasFiberBoundLip f μ γ) (n : ℤ) (y : Y) :
    LipschitzWith ⟨γ n, h.gamma_nonneg n⟩ (fun x : X ↦ f n (x, y)) :=
  LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact h.lipschitz_fst n x₁ x₂ y

end HasFiberBoundLip

section GreenBounds

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Extended nonnegative row sum `∑' n : ℤ, ENNReal.ofReal (‖G(m, n)‖ * w (n - 1))` of the
two-sided discrete Green kernel weighted by `w : ℤ → ℝ`. -/
noncomputable def greenWeightedRowSumENN (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    (w : ℤ → ℝ) (m : ℤ) : ENNReal :=
  ∑' n : ℤ, ENNReal.ofReal (‖twoSidedGreenKernel A P m n‖ * w (n - 1))

/-- Definitional formula for `greenWeightedRowSumENN`. -/
lemma greenWeightedRowSumENN_def (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    (w : ℤ → ℝ) (m : ℤ) :
    greenWeightedRowSumENN A P w m =
      ∑' n : ℤ, ENNReal.ofReal (‖twoSidedGreenKernel A P m n‖ * w (n - 1)) := by rfl

/-- Shift-reindexing of `greenWeightedRowSumENN` by `n = k + 1`. -/
lemma greenWeightedRowSumENN_eq_tsum_succ (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    (w : ℤ → ℝ) (m : ℤ) :
    greenWeightedRowSumENN A P w m =
      ∑' k : ℤ, ENNReal.ofReal (‖twoSidedGreenKernel A P m (k + 1)‖ * w k) := by
  rw [greenWeightedRowSumENN_def, ← Equiv.tsum_eq (Equiv.addRight (1 : ℤ))]
  simp [Equiv.addRight]

/-- Uniform supremum over `m : ℤ` of the `ENNReal` Green-weighted row sums. -/
noncomputable def greenBoundN (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (w : ℤ → ℝ) : ENNReal :=
  ⨆ m : ℤ, greenWeightedRowSumENN A P w m

/-- Definitional formula for `greenBoundN`. -/
lemma greenBoundN_def (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (w : ℤ → ℝ) :
    greenBoundN A P w = ⨆ m : ℤ, greenWeightedRowSumENN A P w m := by rfl

/-- Finiteness condition `(B4a)`: the uniform supremum of Green-weighted row sums for `μ` is
finite in `ENNReal`. -/
def HasFiniteGreenSum (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (μ : ℤ → ℝ) : Prop :=
  greenBoundN A P μ < ⊤

/-- Definitional formula for `HasFiniteGreenSum`. -/
lemma hasFiniteGreenSum_def (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (μ : ℤ → ℝ) :
    HasFiniteGreenSum A P μ = (greenBoundN A P μ < ⊤) := by rfl

@[simp, grind =]
lemma hasFiniteGreenSum_iff {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {μ : ℤ → ℝ} :
    HasFiniteGreenSum A P μ ↔ greenBoundN A P μ < ⊤ := by exact Iff.rfl

/-- Contraction condition `(B4b)`: the uniform supremum of Green-weighted row sums for `γ` is
strictly less than `1` in `ENNReal`. -/
def HasContractiveGreenSum (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (γ : ℤ → ℝ) : Prop :=
  greenBoundN A P γ < 1

/-- Definitional formula for `HasContractiveGreenSum`. -/
lemma hasContractiveGreenSum_def (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (γ : ℤ → ℝ) :
    HasContractiveGreenSum A P γ = (greenBoundN A P γ < 1) := by rfl

@[simp, grind =]
lemma hasContractiveGreenSum_iff {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {γ : ℤ → ℝ} :
    HasContractiveGreenSum A P γ ↔ greenBoundN A P γ < 1 := by exact Iff.rfl

/-- Under `HasFiniteGreenSum` and `∀ k, 0 ≤ μ k`, every shifted row series
`k ↦ ‖twoSidedGreenKernel A P m (k + 1)‖ * μ k` is `Summable` in `ℝ`. -/
lemma HasFiniteGreenSum.summable {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {μ : ℤ → ℝ}
    (h : HasFiniteGreenSum A P μ) (hμ : ∀ k : ℤ, 0 ≤ μ k) (m : ℤ) :
    Summable (fun k : ℤ ↦ ‖twoSidedGreenKernel A P m (k + 1)‖ * μ k) := by
  have hlt : (∑' k : ℤ, ENNReal.ofReal (‖twoSidedGreenKernel A P m (k + 1)‖ * μ k)) < ⊤ := by
    rw [← greenWeightedRowSumENN_eq_tsum_succ]
    exact lt_of_le_of_lt (le_iSup (greenWeightedRowSumENN A P μ) m) h
  exact summable_real_of_tsum_ofReal_lt_top (fun k ↦ mul_nonneg (norm_nonneg _) (hμ k)) hlt

/-- Unshifted `n`-indexed summability corollary of `HasFiniteGreenSum`. -/
lemma HasFiniteGreenSum.summable_sub_one {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {μ : ℤ → ℝ}
    (h : HasFiniteGreenSum A P μ) (hμ : ∀ k : ℤ, 0 ≤ μ k) (m : ℤ) :
    Summable (fun n : ℤ ↦ ‖twoSidedGreenKernel A P m n‖ * μ (n - 1)) := by
  rw [← (Equiv.addRight (1 : ℤ)).summable_iff]
  simpa [Function.comp_def, Equiv.addRight, add_sub_cancel_right] using h.summable hμ m

/-- Row-sum bound `∑' k, ‖G(m, k + 1)‖ * μ k ≤ (greenBoundN A P μ).toReal`. -/
lemma HasFiniteGreenSum.tsum_le_toReal {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {μ : ℤ → ℝ}
    (h : HasFiniteGreenSum A P μ) (hμ : ∀ k : ℤ, 0 ≤ μ k) (m : ℤ) :
    (∑' k : ℤ, ‖twoSidedGreenKernel A P m (k + 1)‖ * μ k) ≤ (greenBoundN A P μ).toReal := by
  have hle : (∑' k : ℤ, ENNReal.ofReal (‖twoSidedGreenKernel A P m (k + 1)‖ * μ k)) ≤
      ENNReal.ofReal (greenBoundN A P μ).toReal := by
    rw [← greenWeightedRowSumENN_eq_tsum_succ, ENNReal.ofReal_toReal h.ne]
    exact le_iSup (greenWeightedRowSumENN A P μ) m
  exact (tsum_real_le_of_tsum_ofReal_le (fun k ↦ mul_nonneg (norm_nonneg _) (hμ k))
    ENNReal.toReal_nonneg hle).2

/-- Bridge from `HasFiniteGreenSum` to an explicit nonnegative real uniform row-sum bound `N`. -/
lemma HasFiniteGreenSum.exists_real_bound {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {μ : ℤ → ℝ}
    (h : HasFiniteGreenSum A P μ) (hμ : ∀ k : ℤ, 0 ≤ μ k) :
    ∃ N : ℝ, 0 ≤ N ∧
      (∀ m : ℤ, Summable (fun k : ℤ ↦ ‖twoSidedGreenKernel A P m (k + 1)‖ * μ k)) ∧
      ∀ m : ℤ, (∑' k : ℤ, ‖twoSidedGreenKernel A P m (k + 1)‖ * μ k) ≤ N :=
  ⟨(greenBoundN A P μ).toReal, ENNReal.toReal_nonneg, h.summable hμ, h.tsum_le_toReal hμ⟩

/-- Converse bridge constructing `HasFiniteGreenSum` from uniform real summability and bound `N`. -/
lemma hasFiniteGreenSum_of_real_bound {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {μ : ℤ → ℝ}
    (hμ : ∀ k : ℤ, 0 ≤ μ k) {N : ℝ}
    (hs : ∀ m : ℤ, Summable (fun k : ℤ ↦ ‖twoSidedGreenKernel A P m (k + 1)‖ * μ k))
    (hb : ∀ m : ℤ, (∑' k : ℤ, ‖twoSidedGreenKernel A P m (k + 1)‖ * μ k) ≤ N) :
    HasFiniteGreenSum A P μ := by
  rw [hasFiniteGreenSum_iff, greenBoundN_def]
  refine lt_of_le_of_lt (iSup_le fun m ↦ ?_) (ENNReal.ofReal_lt_top (r := N))
  rw [greenWeightedRowSumENN_eq_tsum_succ,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (norm_nonneg _) (hμ k)) (hs m)]
  exact ENNReal.ofReal_le_ofReal (hb m)

/-- Every contractive Green sum is in particular a finite Green sum. -/
lemma HasContractiveGreenSum.hasFiniteGreenSum {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X}
    {γ : ℤ → ℝ} (h : HasContractiveGreenSum A P γ) : HasFiniteGreenSum A P γ :=
  lt_trans h ENNReal.one_lt_top

/-- Under `HasContractiveGreenSum` and `∀ k, 0 ≤ γ k`, every shifted row series is `Summable`. -/
lemma HasContractiveGreenSum.summable {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {γ : ℤ → ℝ}
    (h : HasContractiveGreenSum A P γ) (hγ : ∀ k : ℤ, 0 ≤ γ k) (m : ℤ) :
    Summable (fun k : ℤ ↦ ‖twoSidedGreenKernel A P m (k + 1)‖ * γ k) :=
  h.hasFiniteGreenSum.summable hγ m

/-- Under `HasContractiveGreenSum`, `(greenBoundN A P γ).toReal < 1`. -/
lemma HasContractiveGreenSum.toReal_lt_one {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X}
    {γ : ℤ → ℝ} (h : HasContractiveGreenSum A P γ) :
    (greenBoundN A P γ).toReal < 1 := by
  apply ENNReal.toReal_lt_of_lt_ofReal
  rw [ENNReal.ofReal_one]
  exact h

/-- Bridge from `HasContractiveGreenSum` to an explicit real contraction constant `q ∈ [0, 1)`. -/
lemma HasContractiveGreenSum.exists_real_bound {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X}
    {γ : ℤ → ℝ} (h : HasContractiveGreenSum A P γ) (hγ : ∀ k : ℤ, 0 ≤ γ k) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      (∀ m : ℤ, Summable (fun k : ℤ ↦ ‖twoSidedGreenKernel A P m (k + 1)‖ * γ k)) ∧
      ∀ m : ℤ, (∑' k : ℤ, ‖twoSidedGreenKernel A P m (k + 1)‖ * γ k) ≤ q :=
  ⟨(greenBoundN A P γ).toReal, ENNReal.toReal_nonneg, h.toReal_lt_one, h.summable hγ,
    h.hasFiniteGreenSum.tsum_le_toReal hγ⟩

/-- Converse bridge constructing `HasContractiveGreenSum` from a uniform real bound `q < 1`. -/
lemma hasContractiveGreenSum_of_real_bound {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X}
    {γ : ℤ → ℝ} {q : ℝ} (hq : q < 1) (hγ : ∀ k : ℤ, 0 ≤ γ k)
    (hs : ∀ m : ℤ, Summable (fun k : ℤ ↦ ‖twoSidedGreenKernel A P m (k + 1)‖ * γ k))
    (hb : ∀ m : ℤ, (∑' k : ℤ, ‖twoSidedGreenKernel A P m (k + 1)‖ * γ k) ≤ q) :
    HasContractiveGreenSum A P γ := by
  rw [hasContractiveGreenSum_iff, greenBoundN_def]
  refine lt_of_le_of_lt (iSup_le fun m ↦ ?_) (ENNReal.ofReal_lt_one.mpr hq)
  rw [greenWeightedRowSumENN_eq_tsum_succ,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (norm_nonneg _) (hγ k)) (hs m)]
  exact ENNReal.ofReal_le_ofReal (hb m)

/-- Standing hypothesis `(B2)`: `‖A_n⁻¹‖ * γ n < 1` for every `n : ℤ`. -/
def HasInvStepContraction (A : ℤ → X ≃L[ℝ] X) (γ : ℤ → ℝ) : Prop :=
  ∀ n : ℤ, ‖((A n).symm : X →L[ℝ] X)‖ * γ n < 1

/-- Definitional formula for `HasInvStepContraction`. -/
lemma hasInvStepContraction_def (A : ℤ → X ≃L[ℝ] X) (γ : ℤ → ℝ) :
    HasInvStepContraction A γ = ∀ n : ℤ, ‖((A n).symm : X →L[ℝ] X)‖ * γ n < 1 := by rfl

@[grind =]
lemma hasInvStepContraction_iff {A : ℤ → X ≃L[ℝ] X} {γ : ℤ → ℝ} :
    HasInvStepContraction A γ ↔ ∀ n : ℤ, ‖((A n).symm : X →L[ℝ] X)‖ * γ n < 1 := by
  exact Iff.rfl

namespace HasInvStepContraction

lemma lt_one {A : ℤ → X ≃L[ℝ] X} {γ : ℤ → ℝ} (h : HasInvStepContraction A γ) (n : ℤ) :
    ‖((A n).symm : X →L[ℝ] X)‖ * γ n < 1 := h n

lemma one_sub_pos {A : ℤ → X ≃L[ℝ] X} {γ : ℤ → ℝ} (h : HasInvStepContraction A γ) (n : ℤ) :
    0 < 1 - γ n * ‖((A n).symm : X →L[ℝ] X)‖ := by rw [mul_comm]; exact sub_pos.mpr (h n)

lemma inv_step_factor_nonneg {A : ℤ → X ≃L[ℝ] X} {γ : ℤ → ℝ}
    (h : HasInvStepContraction A γ) (n : ℤ) :
    0 ≤ ‖((A n).symm : X →L[ℝ] X)‖ / (1 - γ n * ‖((A n).symm : X →L[ℝ] X)‖) :=
  div_nonneg (norm_nonneg _) (h.one_sub_pos n).le

end HasInvStepContraction

end GreenBounds

/-- Fiber continuity in the second variable `(B3)`: for every `n : ℤ` and `x : X`, the map
`y ↦ f n (x, y)` is continuous on `Y`. -/
def HasFiberContSnd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : ℤ → X × Y → X) : Prop :=
  ∀ (n : ℤ) (x : X), Continuous (fun y : Y ↦ f n (x, y))

/-- Definitional formula for `HasFiberContSnd`. -/
lemma hasFiberContSnd_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : ℤ → X × Y → X) :
    HasFiberContSnd f = ∀ (n : ℤ) (x : X), Continuous (fun y : Y ↦ f n (x, y)) := by rfl

@[grind =]
lemma hasFiberContSnd_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : ℤ → X × Y → X} :
    HasFiberContSnd f ↔ ∀ (n : ℤ) (x : X), Continuous (fun y : Y ↦ f n (x, y)) := by
  exact Iff.rfl

end StandingHypotheses

/-! ### Green conjugacy contraction operator, fixed point, and conjugacy maps -/

section ConjugacyOperators

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace Y]

/-- Green conjugacy contraction operator `T_{n, ξ, η} : ℓ^∞(ℤ, X) → ℓ^∞(ℤ, X)` defined at
bounded output rows by `(T_{n, ξ, η}(u))_m = ∑' k, G(m, k + 1) f_k(Φ_A(k, n) ξ + u_k, Ψ_g(k,
n, η))`, and `0` outside the `ℓ^∞` domain. -/
noncomputable def bdpContractionOp
    (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (ξ : X) (η : Y) (u : lp (fun _ : ℤ ↦ X) ⊤) : lp (fun _ : ℤ ↦ X) ⊤ := by
  classical
  let s : ℤ → X := fun m ↦
    ∑' k : ℤ, twoSidedGreenKernel A P m (k + 1)
      (f k (twoSidedDiscreteEvol A k n ξ + u k, twoSidedHomeomorphEvol g k n η))
  exact if hs : Memℓp s ⊤ then ⟨s, hs⟩ else 0

/-- Definitional formula for `bdpContractionOp`. -/
lemma bdpContractionOp_def
    (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (ξ : X) (η : Y) (u : lp (fun _ : ℤ ↦ X) ⊤) :
    bdpContractionOp A P f g n ξ η u =
      (by classical
        let s : ℤ → X := fun m ↦
          ∑' k : ℤ, twoSidedGreenKernel A P m (k + 1)
            (f k (twoSidedDiscreteEvol A k n ξ + u k, twoSidedHomeomorphEvol g k n η))
        exact if hs : Memℓp s ⊤ then ⟨s, hs⟩ else 0) := by rfl

omit [TopologicalSpace Y] in
private lemma summable_bdpContractionOp_term [CompleteSpace X]
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (φ : ℤ → X) (ψ : ℤ → Y) (m : ℤ) :
    Summable (fun k : ℤ ↦ twoSidedGreenKernel A P m (k + 1) (f k (φ k, ψ k))) := by
  refine Summable.of_norm_bounded (hB2.summable hB1.mu_nonneg m) fun k ↦ ?_
  calc
    ‖twoSidedGreenKernel A P m (k + 1) (f k (φ k, ψ k))‖
      ≤ ‖twoSidedGreenKernel A P m (k + 1)‖ * ‖f k (φ k, ψ k)‖ :=
        (twoSidedGreenKernel A P m (k + 1)).le_opNorm _
    _ ≤ ‖twoSidedGreenKernel A P m (k + 1)‖ * μ k :=
        mul_le_mul_of_nonneg_left (hB1.norm_le k _ _) (norm_nonneg _)

omit [TopologicalSpace Y] in
private lemma norm_tsum_green_le_toReal
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (φ : ℤ → X) (ψ : ℤ → Y) (m : ℤ) :
    ‖∑' k : ℤ, twoSidedGreenKernel A P m (k + 1) (f k (φ k, ψ k))‖ ≤
      (greenBoundN A P μ).toReal := by
  have hs := hB2.summable hB1.mu_nonneg m
  have hb : ∀ k : ℤ, ‖twoSidedGreenKernel A P m (k + 1) (f k (φ k, ψ k))‖ ≤
      ‖twoSidedGreenKernel A P m (k + 1)‖ * μ k := fun k ↦
    ((twoSidedGreenKernel A P m (k + 1)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hB1.norm_le k _ _) (norm_nonneg _))
  exact (tsum_of_norm_bounded hs.hasSum hb).trans (hB2.tsum_le_toReal hB1.mu_nonneg m)

/-- Under `(B1)` and `(B4a)`, `bdpContractionOp` evaluates coordinatewise as the Green series. -/
@[simp]
lemma bdpContractionOp_apply
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) (ξ : X) (η : Y) (u : lp (fun _ : ℤ ↦ X) ⊤) (m : ℤ) :
    bdpContractionOp A P f g n ξ η u m =
      ∑' k : ℤ, twoSidedGreenKernel A P m (k + 1)
        (f k (twoSidedDiscreteEvol A k n ξ + u k, twoSidedHomeomorphEvol g k n η)) := by
  classical
  have hmem : Memℓp (fun m' : ℤ ↦
      ∑' k : ℤ, twoSidedGreenKernel A P m' (k + 1)
        (f k (twoSidedDiscreteEvol A k n ξ + u k, twoSidedHomeomorphEvol g k n η))) ⊤ :=
    memℓp_infty ⟨(greenBoundN A P μ).toReal, Set.forall_mem_range.mpr fun m' ↦
      norm_tsum_green_le_toReal hB1 hB2 _ _ m'⟩
  rw [bdpContractionOp_def, dite_eq_left hmem]

/-- Uniform `ℓ^∞` norm bound `‖bdpContractionOp A P f g n ξ η u‖ ≤ (greenBoundN A P μ).toReal`. -/
lemma norm_bdpContractionOp_le
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) (ξ : X) (η : Y) (u : lp (fun _ : ℤ ↦ X) ⊤) :
    ‖bdpContractionOp A P f g n ξ η u‖ ≤ (greenBoundN A P μ).toReal := by
  refine lp.norm_le_of_forall_le ENNReal.toReal_nonneg fun m ↦ ?_
  rw [bdpContractionOp_apply hB1 hB2]
  exact norm_tsum_green_le_toReal hB1 hB2 _ _ m

/-- Under `(B1)` and `(B4)`, `bdpContractionOp A P f g n ξ η` is a global strict contraction on
`ℓ^∞(ℤ, X)` with constant `(greenBoundN A P γ).toReal < 1`. -/
theorem contractingWith_bdpContractionOp [CompleteSpace X]
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB3 : HasContractiveGreenSum A P γ)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) (ξ : X) (η : Y) :
    ContractingWith ⟨(greenBoundN A P γ).toReal, ENNReal.toReal_nonneg⟩
      (bdpContractionOp A P f g n ξ η) := by
  refine ⟨by exact_mod_cast hB3.toReal_lt_one, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine lp.norm_le_of_forall_le (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) fun m ↦ ?_
  rw [lp.coeFn_sub, Pi.sub_apply, bdpContractionOp_apply hB1 hB2, bdpContractionOp_apply hB1 hB2]
  have hu : Summable (fun k : ℤ ↦ twoSidedGreenKernel A P m (k + 1)
      (f k (twoSidedDiscreteEvol A k n ξ + u k, twoSidedHomeomorphEvol g k n η))) :=
    summable_bdpContractionOp_term hB1 hB2 _ _ m
  have hv : Summable (fun k : ℤ ↦ twoSidedGreenKernel A P m (k + 1)
      (f k (twoSidedDiscreteEvol A k n ξ + v k, twoSidedHomeomorphEvol g k n η))) :=
    summable_bdpContractionOp_term hB1 hB2 _ _ m
  rw [← hu.tsum_sub hv]
  have hterm : ∀ k : ℤ,
      ‖twoSidedGreenKernel A P m (k + 1)
          (f k (twoSidedDiscreteEvol A k n ξ + u k, twoSidedHomeomorphEvol g k n η)) -
        twoSidedGreenKernel A P m (k + 1)
          (f k (twoSidedDiscreteEvol A k n ξ + v k, twoSidedHomeomorphEvol g k n η))‖ ≤
      (‖twoSidedGreenKernel A P m (k + 1)‖ * γ k) * ‖u - v‖ := by
    intro k
    rw [← map_sub]
    calc
      ‖twoSidedGreenKernel A P m (k + 1) _‖
        ≤ ‖twoSidedGreenKernel A P m (k + 1)‖ *
            ‖f k (twoSidedDiscreteEvol A k n ξ + u k, twoSidedHomeomorphEvol g k n η) -
              f k (twoSidedDiscreteEvol A k n ξ + v k, twoSidedHomeomorphEvol g k n η)‖ :=
          (twoSidedGreenKernel A P m (k + 1)).le_opNorm _
      _ ≤ ‖twoSidedGreenKernel A P m (k + 1)‖ *
            (γ k * ‖(twoSidedDiscreteEvol A k n ξ + u k) -
              (twoSidedDiscreteEvol A k n ξ + v k)‖) :=
          mul_le_mul_of_nonneg_left (hB1.lipschitz_fst k _ _ _) (norm_nonneg _)
      _ = (‖twoSidedGreenKernel A P m (k + 1)‖ * γ k) * ‖u k - v k‖ := by
          rw [add_sub_add_left_eq_sub, mul_assoc]
      _ ≤ (‖twoSidedGreenKernel A P m (k + 1)‖ * γ k) * ‖u - v‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (hB1.gamma_nonneg k))
          simpa only [lp.coeFn_sub, Pi.sub_apply] using
            lp.norm_apply_le_norm (by simp) (u - v) k
  have hsum : Summable (fun k : ℤ ↦ (‖twoSidedGreenKernel A P m (k + 1)‖ * γ k) * ‖u - v‖) :=
    (hB3.summable hB1.gamma_nonneg m).mul_right ‖u - v‖
  calc
    ‖∑' k : ℤ, (twoSidedGreenKernel A P m (k + 1) _ -
        twoSidedGreenKernel A P m (k + 1) _)‖
      ≤ ∑' k : ℤ, (‖twoSidedGreenKernel A P m (k + 1)‖ * γ k) * ‖u - v‖ :=
        tsum_of_norm_bounded hsum.hasSum hterm
    _ = (∑' k : ℤ, ‖twoSidedGreenKernel A P m (k + 1)‖ * γ k) * ‖u - v‖ := tsum_mul_right
    _ ≤ (greenBoundN A P γ).toReal * ‖u - v‖ :=
        mul_le_mul_of_nonneg_right (hB3.hasFiniteGreenSum.tsum_le_toReal hB1.gamma_nonneg m)
          (norm_nonneg _)

/-- Cocycle shift invariance of `bdpContractionOp`: shifting `(n, ξ, η)` to
`(m, Φ_A(m, n) ξ, Ψ_g(m, n, η))` yields the identical operator on `ℓ^∞(ℤ, X)`. -/
lemma bdpContractionOp_shift
    (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (m n : ℤ) (ξ : X) (η : Y) :
    bdpContractionOp A P f g m (twoSidedDiscreteEvol A m n ξ) (twoSidedHomeomorphEvol g m n η) =
      bdpContractionOp A P f g n ξ η := by
  funext u
  have hs :
      (fun m' : ℤ ↦ ∑' k : ℤ, twoSidedGreenKernel A P m' (k + 1)
        (f k (twoSidedDiscreteEvol A k m (twoSidedDiscreteEvol A m n ξ) + u k,
          twoSidedHomeomorphEvol g k m (twoSidedHomeomorphEvol g m n η)))) =
      fun m' : ℤ ↦ ∑' k : ℤ, twoSidedGreenKernel A P m' (k + 1)
        (f k (twoSidedDiscreteEvol A k n ξ + u k, twoSidedHomeomorphEvol g k n η)) := by
    funext m'
    refine tsum_congr fun k ↦ ?_
    rw [twoSidedDiscreteEvol_apply_comp, twoSidedHomeomorphEvol_apply_comp]
  rw [bdpContractionOp_def, bdpContractionOp_def]
  dsimp only
  rw [hs]

/-- Canonical unique fixed point `u^{(n, ξ, η)} ∈ ℓ^∞(ℤ, X)` of `bdpContractionOp A P f g n ξ η`
(returning `0` when no unique fixed point exists). -/
noncomputable def bdpFixedSeq
    (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (ξ : X) (η : Y) : lp (fun _ : ℤ ↦ X) ⊤ := by
  classical
  exact if h : ∃! u : lp (fun _ : ℤ ↦ X) ⊤,
      Function.IsFixedPt (bdpContractionOp A P f g n ξ η) u then
    Classical.choose h.exists
  else 0

/-- Definitional formula for `bdpFixedSeq`. -/
lemma bdpFixedSeq_def
    (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (ξ : X) (η : Y) :
    bdpFixedSeq A P f g n ξ η =
      (by classical
        exact if h : ∃! u : lp (fun _ : ℤ ↦ X) ⊤,
            Function.IsFixedPt (bdpContractionOp A P f g n ξ η) u then
          Classical.choose h.exists
        else 0) := by rfl

/-- Under `(B1)` and `(B4)`, `bdpFixedSeq` is the unique fixed point of `bdpContractionOp`. -/
lemma bdpFixedSeq_isFixedPt [CompleteSpace X]
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB3 : HasContractiveGreenSum A P γ)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) (ξ : X) (η : Y) :
    Function.IsFixedPt (bdpContractionOp A P f g n ξ η) (bdpFixedSeq A P f g n ξ η) := by
  classical
  have hc := contractingWith_bdpContractionOp hB1 hB2 hB3 g n ξ η
  have huniq : ∃! u : lp (fun _ : ℤ ↦ X) ⊤,
      Function.IsFixedPt (bdpContractionOp A P f g n ξ η) u :=
    ⟨hc.fixedPoint _, hc.fixedPoint_isFixedPt, fun u hu ↦ hc.fixedPoint_unique hu⟩
  rw [bdpFixedSeq_def, dite_eq_left huniq]; exact Classical.choose_spec huniq.exists

/-- Any fixed point of `bdpContractionOp` coincides with `bdpFixedSeq` under `(B1)` and `(B4)`. -/
lemma bdpFixedSeq_eq_of_isFixedPt [CompleteSpace X]
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB3 : HasContractiveGreenSum A P γ)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) (ξ : X) (η : Y) {v : lp (fun _ : ℤ ↦ X) ⊤}
    (hv : Function.IsFixedPt (bdpContractionOp A P f g n ξ η) v) :
    v = bdpFixedSeq A P f g n ξ η := by
  have hc := contractingWith_bdpContractionOp hB1 hB2 hB3 g n ξ η
  exact (hc.fixedPoint_unique hv).trans
    (hc.fixedPoint_unique (bdpFixedSeq_isFixedPt hB1 hB2 hB3 g n ξ η)).symm

/-- `bdpFixedSeq` equals `hc.fixedPoint` for the contraction `bdpContractionOp`. -/
lemma bdpFixedSeq_eq_fixedPoint [CompleteSpace X]
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB3 : HasContractiveGreenSum A P γ)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) (ξ : X) (η : Y) :
    bdpFixedSeq A P f g n ξ η =
      (contractingWith_bdpContractionOp hB1 hB2 hB3 g n ξ η).fixedPoint _ :=
  (bdpFixedSeq_eq_of_isFixedPt hB1 hB2 hB3 g n ξ η
    (contractingWith_bdpContractionOp hB1 hB2 hB3 g n ξ η).fixedPoint_isFixedPt).symm

/-- Cocycle shift invariance of `bdpFixedSeq`. -/
lemma bdpFixedSeq_shift
    (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (m n : ℤ) (ξ : X) (η : Y) :
    bdpFixedSeq A P f g m (twoSidedDiscreteEvol A m n ξ) (twoSidedHomeomorphEvol g m n η) =
      bdpFixedSeq A P f g n ξ η := by
  rw [bdpFixedSeq_def, bdpFixedSeq_def, bdpContractionOp_shift]

/-- Uniform `ℓ^∞` bound `‖bdpFixedSeq A P f g n ξ η‖ ≤ (greenBoundN A P μ).toReal`. -/
lemma norm_bdpFixedSeq_le [CompleteSpace X]
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB3 : HasContractiveGreenSum A P γ)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) (ξ : X) (η : Y) :
    ‖bdpFixedSeq A P f g n ξ η‖ ≤ (greenBoundN A P μ).toReal := by
  rw [← (bdpFixedSeq_isFixedPt hB1 hB2 hB3 g n ξ η).eq]
  exact norm_bdpContractionOp_le hB1 hB2 g n ξ η _

/-- Forward BDP displacement map `h_n(ξ, η) = u^{(n, ξ, η)}_n`. -/
noncomputable def bdpForwardDisp
    (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (ξ : X) (η : Y) : X :=
  bdpFixedSeq A P f g n ξ η n

/-- Definitional formula for `bdpForwardDisp`. -/
lemma bdpForwardDisp_def
    (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (ξ : X) (η : Y) :
    bdpForwardDisp A P f g n ξ η = bdpFixedSeq A P f g n ξ η n := by rfl

/-- Cocycle evaluation identity `h_m(Φ_A(m, n) ξ, Ψ_g(m, n, η)) = u^{(n, ξ, η)}_m`. -/
lemma bdpForwardDisp_apply_shift
    (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (m n : ℤ) (ξ : X) (η : Y) :
    bdpForwardDisp A P f g m (twoSidedDiscreteEvol A m n ξ) (twoSidedHomeomorphEvol g m n η) =
      bdpFixedSeq A P f g n ξ η m := by
  rw [bdpForwardDisp_def, bdpFixedSeq_shift]

/-- Uniform norm bound `‖h_n(ξ, η)‖ ≤ (greenBoundN A P μ).toReal`. -/
theorem norm_bdpForwardDisp_le [CompleteSpace X]
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB3 : HasContractiveGreenSum A P γ)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) (ξ : X) (η : Y) :
    ‖bdpForwardDisp A P f g n ξ η‖ ≤ (greenBoundN A P μ).toReal :=
  (lp.norm_apply_le_norm (by simp) _ n).trans (norm_bdpFixedSeq_le hB1 hB2 hB3 g n ξ η)

/-- Explicit backward BDP displacement map
`\bar{h}_n(ξ, η) = -∑' k, G(n, k + 1) f_k(x_2(k, n, ξ, η), Ψ_g(k, n, η))`. -/
noncomputable def bdpBackwardDisp
    (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (ξ : X) (η : Y) : X :=
  -∑' k : ℤ, twoSidedGreenKernel A P n (k + 1)
    (f k (coupledDiscreteEvol A f g k n ξ η, twoSidedHomeomorphEvol g k n η))

/-- Definitional formula for `bdpBackwardDisp`. -/
lemma bdpBackwardDisp_def
    (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (ξ : X) (η : Y) :
    bdpBackwardDisp A P f g n ξ η =
      -∑' k : ℤ, twoSidedGreenKernel A P n (k + 1)
        (f k (coupledDiscreteEvol A f g k n ξ η, twoSidedHomeomorphEvol g k n η)) := by
  rfl

/-- Absolute summability of the series defining `bdpBackwardDisp` under `(B1)` and `(B4a)`. -/
lemma summable_bdpBackwardDisp [CompleteSpace X]
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) (ξ : X) (η : Y) :
    Summable (fun k : ℤ ↦ twoSidedGreenKernel A P n (k + 1)
      (f k (coupledDiscreteEvol A f g k n ξ η, twoSidedHomeomorphEvol g k n η))) :=
  summable_bdpContractionOp_term hB1 hB2 _ _ n

/-- Uniform norm bound `‖\bar{h}_n(ξ, η)‖ ≤ (greenBoundN A P μ).toReal`. -/
theorem norm_bdpBackwardDisp_le
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) (ξ : X) (η : Y) :
    ‖bdpBackwardDisp A P f g n ξ η‖ ≤ (greenBoundN A P μ).toReal := by
  rw [bdpBackwardDisp_def, norm_neg]; exact norm_tsum_green_le_toReal hB1 hB2 _ _ n

/-- Forward BDP conjugacy `H_n(ξ, η) = (ξ + h_n(ξ, η), η)`. -/
noncomputable def bdpForwardConj
    (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (p : X × Y) : X × Y :=
  (p.1 + bdpForwardDisp A P f g n p.1 p.2, p.2)

/-- Definitional formula for `bdpForwardConj`. -/
lemma bdpForwardConj_def
    (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (p : X × Y) :
    bdpForwardConj A P f g n p = (p.1 + bdpForwardDisp A P f g n p.1 p.2, p.2) := by rfl

@[simp]
lemma bdpForwardConj_apply
    (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (ξ : X) (η : Y) :
    bdpForwardConj A P f g n (ξ, η) = (ξ + bdpForwardDisp A P f g n ξ η, η) := by rfl

@[simp]
lemma bdpForwardConj_fst
    (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (p : X × Y) :
    (bdpForwardConj A P f g n p).1 = p.1 + bdpForwardDisp A P f g n p.1 p.2 := by rfl

@[simp]
lemma bdpForwardConj_snd
    (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (p : X × Y) :
    (bdpForwardConj A P f g n p).2 = p.2 := by rfl

/-- Backward BDP conjugacy `\bar{H}_n(ξ, η) = (ξ + \bar{h}_n(ξ, η), η)`. -/
noncomputable def bdpBackwardConj
    (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (p : X × Y) : X × Y :=
  (p.1 + bdpBackwardDisp A P f g n p.1 p.2, p.2)

/-- Definitional formula for `bdpBackwardConj`. -/
lemma bdpBackwardConj_def
    (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (p : X × Y) :
    bdpBackwardConj A P f g n p = (p.1 + bdpBackwardDisp A P f g n p.1 p.2, p.2) := by rfl

@[simp]
lemma bdpBackwardConj_apply
    (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (ξ : X) (η : Y) :
    bdpBackwardConj A P f g n (ξ, η) = (ξ + bdpBackwardDisp A P f g n ξ η, η) := by rfl

@[simp]
lemma bdpBackwardConj_fst
    (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (p : X × Y) :
    (bdpBackwardConj A P f g n p).1 = p.1 + bdpBackwardDisp A P f g n p.1 p.2 := by rfl

@[simp]
lemma bdpBackwardConj_snd
    (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (f : ℤ → X × Y → X) (g : ℤ → Y ≃ₜ Y)
    (n : ℤ) (p : X × Y) :
    (bdpBackwardConj A P f g n p).2 = p.2 := by rfl

end ConjugacyOperators

/-! ### BDP intertwining, mutual global inverses, and continuity -/

section TopologicalConjugacy

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [TopologicalSpace Y]

/-- Intertwining `(ii)(a)`: `bdpForwardConj` maps uncoupled trajectories of `(A, g)` to coupled
trajectories of `(A, f, g)`. -/
theorem isCoupledDiscreteTrajectory_bdpForwardConj
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB3 : HasContractiveGreenSum A P γ)
    {g : ℤ → Y ≃ₜ Y} {x : ℤ → X} {y : ℤ → Y}
    (htraj : IsUncoupledDiscreteTrajectory A g x y) :
    IsCoupledDiscreteTrajectory A f g
      (fun k ↦ (bdpForwardConj A P f g k (x k, y k)).1) y := by
  refine isCoupledDiscreteTrajectory_iff.mpr fun m ↦ ?_
  have hx : ∀ k : ℤ, x k = twoSidedDiscreteEvol A k 0 (x 0) :=
    fun k ↦ eq_twoSidedDiscreteEvol_of_isUncoupledDiscreteTrajectory htraj k 0
  have hy : ∀ k : ℤ, y k = twoSidedHomeomorphEvol g k 0 (y 0) :=
    fun k ↦ eq_twoSidedHomeomorphEvol_of_step
      (fun j ↦ (isUncoupledDiscreteTrajectory_iff.mp htraj j).2) k 0
  set u := bdpFixedSeq A P f g 0 (x 0) (y 0)
  have hu_fix := bdpFixedSeq_isFixedPt hB1 hB2 hB3 g 0 (x 0) (y 0)
  have hdisp : ∀ k : ℤ, bdpForwardDisp A P f g k (x k) (y k) = u k := fun k ↦ by
    rw [hx k, hy k, bdpForwardDisp_apply_shift]
  have hsum : ∀ r : ℤ, Summable (fun k : ℤ ↦ twoSidedGreenKernel A P r (k + 1)
      (f k (x k + u k, y k))) := fun r ↦ by
    simpa only [← hx, ← hy] using summable_bdpContractionOp_term hB1 hB2
      (fun k ↦ twoSidedDiscreteEvol A k 0 (x 0) + u k)
      (fun k ↦ twoSidedHomeomorphEvol g k 0 (y 0)) r
  have hu_eval : ∀ r : ℤ, u r =
      ∑' k : ℤ, twoSidedGreenKernel A P r (k + 1) (f k (x k + u k, y k)) := fun r ↦ by
    have h0 := congrArg (fun seq : lp (fun _ : ℤ ↦ X) ⊤ ↦ seq r) hu_fix.eq
    change (bdpContractionOp A P f g 0 (x 0) (y 0) u) r = u r at h0
    rw [bdpContractionOp_apply hB1 hB2] at h0
    simpa only [← hx, ← hy] using h0.symm
  have hdiff : u (m + 1) - A m (u m) = f m (x m + u m, y m) := by
    nth_rw 1 [hu_eval (m + 1), hu_eval m]
    exact twoSidedGreenKernel_tsum_sub_apply A P (fun k ↦ f k (x k + u k, y k)) m
      (hsum m) (hsum (m + 1))
  refine ⟨?_, (isUncoupledDiscreteTrajectory_iff.mp htraj m).2⟩
  simp only [bdpForwardConj_fst, hdisp]
  calc
    x (m + 1) + u (m + 1)
      = A m (x m) + (A m (u m) + f m (x m + u m, y m)) := by
        rw [(isUncoupledDiscreteTrajectory_iff.mp htraj m).1, eq_add_of_sub_eq' hdiff]
    _ = A m (x m + u m) + f m (x m + u m, y m) := by
        rw [map_add, add_assoc]

/-- Intertwining `(ii)(b)`: `bdpBackwardConj` maps coupled trajectories of `(A, f, g)` to
uncoupled trajectories of `(A, g)`. -/
theorem isUncoupledDiscreteTrajectory_bdpBackwardConj
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB4 : HasInvStepContraction A γ)
    {g : ℤ → Y ≃ₜ Y} {x : ℤ → X} {y : ℤ → Y}
    (htraj : IsCoupledDiscreteTrajectory A f g x y) :
    IsUncoupledDiscreteTrajectory A g
      (fun k ↦ (bdpBackwardConj A P f g k (x k, y k)).1) y := by
  refine isUncoupledDiscreteTrajectory_iff.mpr fun m ↦ ?_
  have hx : ∀ k r : ℤ, x k = coupledDiscreteEvol A f g k r (x r) (y r) :=
    fun k r ↦ eq_coupledDiscreteEvol_of_isCoupledDiscreteTrajectory A f g
      (fun j y₀ x₁ x₂ ↦ hB1.lipschitz_fst j x₁ x₂ y₀) hB1.gamma_nonneg hB4 htraj k r
  have hy : ∀ k r : ℤ, y k = twoSidedHomeomorphEvol g k r (y r) :=
    fun k r ↦ eq_twoSidedHomeomorphEvol_of_isCoupledDiscreteTrajectory htraj k r
  have hdisp : ∀ r : ℤ, bdpBackwardDisp A P f g r (x r) (y r) =
      ∑' k : ℤ, twoSidedGreenKernel A P r (k + 1) (-f k (x k, y k)) := fun r ↦ by
    rw [bdpBackwardDisp_def, ← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    rw [← map_neg, ← hx k r, ← hy k r]
  have hsum : ∀ r : ℤ,
      Summable (fun k : ℤ ↦ twoSidedGreenKernel A P r (k + 1) (-f k (x k, y k))) := fun r ↦ by
    have hs := summable_bdpBackwardDisp hB1 hB2 g r (x r) (y r)
    have hfun : (fun k : ℤ ↦ twoSidedGreenKernel A P r (k + 1) (-f k (x k, y k))) =
        fun k : ℤ ↦ -(twoSidedGreenKernel A P r (k + 1)
          (f k (coupledDiscreteEvol A f g k r (x r) (y r),
            twoSidedHomeomorphEvol g k r (y r)))) := by
      funext k
      rw [← hx k r, ← hy k r, map_neg]
    rw [hfun]
    exact hs.neg
  have hdiff : bdpBackwardDisp A P f g (m + 1) (x (m + 1)) (y (m + 1)) -
      A m (bdpBackwardDisp A P f g m (x m) (y m)) = -f m (x m, y m) := by
    rw [hdisp (m + 1), hdisp m]
    exact twoSidedGreenKernel_tsum_sub_apply A P (fun k ↦ -f k (x k, y k)) m
      (hsum m) (hsum (m + 1))
  have hx_step : x (m + 1) = A m (x m) + f m (x m, y m) :=
    (isCoupledDiscreteTrajectory_iff.mp htraj m).1
  refine ⟨?_, (isCoupledDiscreteTrajectory_iff.mp htraj m).2⟩
  simp only [bdpBackwardConj_fst]
  calc
    x (m + 1) + bdpBackwardDisp A P f g (m + 1) (x (m + 1)) (y (m + 1))
      = x (m + 1) + (A m (bdpBackwardDisp A P f g m (x m) (y m)) + (-f m (x m, y m))) := by
        rw [eq_add_of_sub_eq' hdiff]
    _ = (A m (x m) + f m (x m, y m)) +
          (A m (bdpBackwardDisp A P f g m (x m) (y m)) + (-f m (x m, y m))) := by
        rw [hx_step]
    _ = A m (x m + bdpBackwardDisp A P f g m (x m) (y m)) := by
        rw [map_add]
        abel

/-- Left displacement inverse identity `\bar{h}_n(ξ + h_n(ξ, η), η) = -h_n(ξ, η)`. -/
theorem bdpBackwardDisp_add_bdpForwardDisp
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB3 : HasContractiveGreenSum A P γ) (hB4 : HasInvStepContraction A γ)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) (ξ : X) (η : Y) :
    bdpBackwardDisp A P f g n (ξ + bdpForwardDisp A P f g n ξ η) η =
      -bdpForwardDisp A P f g n ξ η := by
  let x : ℤ → X := fun k ↦ twoSidedDiscreteEvol A k n ξ
  let y : ℤ → Y := fun k ↦ twoSidedHomeomorphEvol g k n η
  have hunc : IsUncoupledDiscreteTrajectory A g x y :=
    isUncoupledDiscreteTrajectory_iff.mpr fun k ↦
      ⟨twoSidedDiscreteEvol_apply_succ_left A k n ξ, twoSidedHomeomorphEvol_apply_succ_left g k n η⟩
  have hcpl := isCoupledDiscreteTrajectory_bdpForwardConj hB1 hB2 hB3 hunc
  set z : ℤ → X := fun k ↦ (bdpForwardConj A P f g k (x k, y k)).1
  have hz_eq : ∀ k : ℤ, z k = x k + bdpFixedSeq A P f g n ξ η k := fun k ↦ by
    simp only [z, bdpForwardConj_fst, x, y, bdpForwardDisp_apply_shift]
  have huniq : ∀ k : ℤ, z k =
      coupledDiscreteEvol A f g k n (ξ + bdpForwardDisp A P f g n ξ η) η := fun k ↦ by
    have hzn : z n = ξ + bdpForwardDisp A P f g n ξ η := by
      simp [z, x, y]
    have hyn : y n = η := by simp [y]
    rw [← hzn, ← hyn]
    exact eq_coupledDiscreteEvol_of_isCoupledDiscreteTrajectory A f g
      (fun j y₀ x₁ x₂ ↦ hB1.lipschitz_fst j x₁ x₂ y₀) hB1.gamma_nonneg hB4 hcpl k n
  have hu_fix := (bdpFixedSeq_isFixedPt hB1 hB2 hB3 g n ξ η).eq
  have hun : bdpForwardDisp A P f g n ξ η =
      (bdpContractionOp A P f g n ξ η (bdpFixedSeq A P f g n ξ η)) n :=
    congrArg (fun seq : lp (fun _ : ℤ ↦ X) ⊤ ↦ seq n) hu_fix.symm
  rw [bdpContractionOp_apply hB1 hB2] at hun
  have harg : ∀ k : ℤ,
      coupledDiscreteEvol A f g k n (ξ + bdpForwardDisp A P f g n ξ η) η =
        twoSidedDiscreteEvol A k n ξ + bdpFixedSeq A P f g n ξ η k := fun k ↦
    (huniq k).symm.trans (hz_eq k)
  rw [bdpBackwardDisp_def]
  simp_rw [harg]
  rw [← hun]

/-- Left inverse `(iii)(a)`: `\bar{H}_n (H_n (ξ, η)) = (ξ, η)`. -/
theorem bdpBackwardConj_bdpForwardConj
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB3 : HasContractiveGreenSum A P γ) (hB4 : HasInvStepContraction A γ)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) (p : X × Y) :
    bdpBackwardConj A P f g n (bdpForwardConj A P f g n p) = p := by
  rcases p with ⟨ξ, η⟩
  rw [bdpForwardConj_apply, bdpBackwardConj_apply,
    bdpBackwardDisp_add_bdpForwardDisp hB1 hB2 hB3 hB4]
  ext <;> simp

/-- Right displacement inverse identity `h_n(ξ + \bar{h}_n(ξ, η), η) = -\bar{h}_n(ξ, η)`. -/
theorem bdpForwardDisp_add_bdpBackwardDisp
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB3 : HasContractiveGreenSum A P γ) (hB4 : HasInvStepContraction A γ)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) (ξ : X) (η : Y) :
    bdpForwardDisp A P f g n (ξ + bdpBackwardDisp A P f g n ξ η) η =
      -bdpBackwardDisp A P f g n ξ η := by
  let w : ℤ → X := fun k ↦ coupledDiscreteEvol A f g k n ξ η
  let y : ℤ → Y := fun k ↦ twoSidedHomeomorphEvol g k n η
  have hcpl : IsCoupledDiscreteTrajectory A f g w y :=
    isCoupledDiscreteTrajectory_coupledDiscreteEvol A f g
      (fun j y₀ x₁ x₂ ↦ hB1.lipschitz_fst j x₁ x₂ y₀) hB1.gamma_nonneg hB4 n ξ η
  have hunc := isUncoupledDiscreteTrajectory_bdpBackwardConj hB1 hB2 hB4 hcpl
  let ξtilde : X := ξ + bdpBackwardDisp A P f g n ξ η
  have hlin : ∀ k : ℤ, w k + bdpBackwardDisp A P f g k (w k) (y k) =
      twoSidedDiscreteEvol A k n ξtilde := fun k ↦ by
    have hn_eq : w n + bdpBackwardDisp A P f g n (w n) (y n) = ξtilde := by
      simp [w, y, ξtilde]
    simpa [hn_eq] using eq_twoSidedDiscreteEvol_of_isUncoupledDiscreteTrajectory hunc k n
  let vseq : ℤ → X := fun k ↦ -bdpBackwardDisp A P f g k (w k) (y k)
  have hvmem : Memℓp vseq ⊤ :=
    memℓp_infty ⟨(greenBoundN A P μ).toReal, Set.forall_mem_range.mpr fun k ↦ by
      dsimp only [vseq]
      rw [norm_neg]
      exact norm_bdpBackwardDisp_le hB1 hB2 g k (w k) (y k)⟩
  let v : lp (fun _ : ℤ ↦ X) ⊤ := ⟨vseq, hvmem⟩
  have hv_apply : ∀ k : ℤ, v k = -bdpBackwardDisp A P f g k (w k) (y k) := fun _ ↦ rfl
  have hlin_v : ∀ k : ℤ, twoSidedDiscreteEvol A k n ξtilde + v k = w k := fun k ↦ by
    rw [hv_apply, ← hlin k]
    abel
  have hv_fix : Function.IsFixedPt (bdpContractionOp A P f g n ξtilde η) v := by
    ext m
    rw [bdpContractionOp_apply hB1 hB2]
    have hwk : ∀ k : ℤ, w k = coupledDiscreteEvol A f g k m (w m) (y m) :=
      fun k ↦ (coupledDiscreteEvol_comp A f g
        (fun j y₀ x₁ x₂ ↦ hB1.lipschitz_fst j x₁ x₂ y₀) hB1.gamma_nonneg hB4 k m n ξ η).symm
    have hyk' : ∀ k : ℤ, twoSidedHomeomorphEvol g k n η = twoSidedHomeomorphEvol g k m (y m) :=
      fun k ↦ (twoSidedHomeomorphEvol_apply_comp g k m n η).symm
    rw [hv_apply, bdpBackwardDisp_def, neg_neg]
    refine tsum_congr fun k ↦ ?_
    rw [hlin_v k, hwk k, hyk' k]
  have hveq := bdpFixedSeq_eq_of_isFixedPt hB1 hB2 hB3 g n ξtilde η hv_fix
  have hvn := congrArg (fun seq : lp (fun _ : ℤ ↦ X) ⊤ ↦ seq n) hveq
  change v n = bdpForwardDisp A P f g n ξtilde η at hvn
  rw [← hvn, hv_apply]
  simp [w, y]

/-- Right inverse `(iii)(b)`: `H_n (\bar{H}_n (ξ, η)) = (ξ, η)`. -/
theorem bdpForwardConj_bdpBackwardConj
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB3 : HasContractiveGreenSum A P γ) (hB4 : HasInvStepContraction A γ)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) (p : X × Y) :
    bdpForwardConj A P f g n (bdpBackwardConj A P f g n p) = p := by
  rcases p with ⟨ξ, η⟩
  rw [bdpBackwardConj_apply, bdpForwardConj_apply,
    bdpForwardDisp_add_bdpBackwardDisp hB1 hB2 hB3 hB4]
  ext <;> simp

section Continuity

private lemma continuous_bdpBackwardDisp_param
    {Z : Type*} [TopologicalSpace Z]
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) (px : Z → X) (py : Z → Y)
    (hx2_cont : ∀ k : ℤ, Continuous (fun z ↦ coupledDiscreteEvol A f g k n (px z) (py z)))
    (hf_comp : ∀ (k : ℤ) (φ : Z → X), Continuous φ →
      Continuous (fun z ↦ f k (φ z, twoSidedHomeomorphEvol g k n (py z)))) :
    Continuous (fun z ↦ bdpBackwardDisp A P f g n (px z) (py z)) := by
  have htsum_cont : Continuous (fun z ↦ -∑' k : ℤ, twoSidedGreenKernel A P n (k + 1)
      (f k (coupledDiscreteEvol A f g k n (px z) (py z),
        twoSidedHomeomorphEvol g k n (py z)))) := by
    refine Continuous.neg ?_
    refine continuous_tsum (u := fun k : ℤ ↦ ‖twoSidedGreenKernel A P n (k + 1)‖ * μ k)
      (fun k ↦ (twoSidedGreenKernel A P n (k + 1)).continuous.comp (hf_comp k _ (hx2_cont k)))
      (hB2.summable hB1.mu_nonneg n) fun k z ↦ ?_
    exact ((twoSidedGreenKernel A P n (k + 1)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hB1.norm_le k _ _) (norm_nonneg _))
  simpa only [bdpBackwardDisp_def] using htsum_cont

private lemma continuous_bdpForwardDisp_param
    {Z : Type*} [TopologicalSpace Z]
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB3 : HasContractiveGreenSum A P γ)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) (px : Z → X) (py : Z → Y)
    (hpx : Continuous px)
    (hf_comp : ∀ (k : ℤ) (φ : Z → X), Continuous φ →
      Continuous (fun z ↦ f k (φ z, twoSidedHomeomorphEvol g k n (py z)))) :
    Continuous (fun z ↦ bdpForwardDisp A P f g n (px z) (py z)) := by
  let T : Z → lp (fun _ : ℤ ↦ X) ⊤ → lp (fun _ : ℤ ↦ X) ⊤ :=
    fun z ↦ bdpContractionOp A P f g n (px z) (py z)
  have hpicard_cont : ∀ j : ℕ, ∀ m : ℤ, Continuous (fun z ↦ ((T z)^[j] 0) m) := by
    intro j
    induction j with
    | zero =>
      intro m
      simpa using continuous_const
    | succ j ih =>
      intro m
      have hterm : ∀ z : Z, ((T z)^[j + 1] 0) m =
          ∑' k : ℤ, twoSidedGreenKernel A P m (k + 1)
            (f k (twoSidedDiscreteEvol A k n (px z) + ((T z)^[j] 0) k,
              twoSidedHomeomorphEvol g k n (py z))) := by
        intro z
        rw [Function.iterate_succ_apply']
        exact bdpContractionOp_apply hB1 hB2 g n (px z) (py z) _ m
      simp_rw [hterm]
      refine continuous_tsum (u := fun k : ℤ ↦ ‖twoSidedGreenKernel A P m (k + 1)‖ * μ k)
        (fun k ↦ (twoSidedGreenKernel A P m (k + 1)).continuous.comp (hf_comp k _
          (((twoSidedDiscreteEvol A k n : X →L[ℝ] X).continuous.comp hpx).add (ih k))))
        (hB2.summable hB1.mu_nonneg m) fun k z ↦ ?_
      exact ((twoSidedGreenKernel A P m (k + 1)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hB1.norm_le k _ _) (norm_nonneg _))
  let q : ℝ := (greenBoundN A P γ).toReal
  let N : ℝ := (greenBoundN A P μ).toReal
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q < 1 := hB3.toReal_lt_one
  have hunif : TendstoUniformly (fun j : ℕ ↦ fun z : Z ↦ ((T z)^[j] 0) n)
      (fun z : Z ↦ bdpForwardDisp A P f g n (px z) (py z)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hden : 0 < 1 - q := sub_pos.mpr hq1
    have htend : Tendsto (fun j : ℕ ↦ N * q ^ j / (1 - q)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun j : ℕ ↦ q ^ j) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
      simpa using (tendsto_const_nhds.mul h0).div_const (1 - q)
    filter_upwards [htend (Iio_mem_nhds hε)] with j hj z
    rw [dist_comm]
    let hcw := contractingWith_bdpContractionOp hB1 hB2 hB3 g n (px z) (py z)
    have hfix : hcw.fixedPoint (T z) = bdpFixedSeq A P f g n (px z) (py z) :=
      (bdpFixedSeq_eq_fixedPoint hB1 hB2 hB3 g n (px z) (py z)).symm
    have hdist0 : dist (0 : lp (fun _ : ℤ ↦ X) ⊤) (T z 0) ≤ N := by
      rw [dist_zero_left]
      exact norm_bdpContractionOp_le hB1 hB2 g n (px z) (py z) 0
    have hapr := hcw.apriori_dist_iterate_fixedPoint_le (0 : lp (fun _ : ℤ ↦ X) ⊤) j
    rw [hfix] at hapr
    have hcoord : dist (((T z)^[j] 0) n) (bdpForwardDisp A P f g n (px z) (py z)) ≤
        dist ((T z)^[j] 0) (bdpFixedSeq A P f g n (px z) (py z)) := by
      rw [bdpForwardDisp_def, dist_eq_norm, dist_eq_norm]
      simpa only [lp.coeFn_sub, Pi.sub_apply] using
        lp.norm_apply_le_norm (by simp) (((T z)^[j] 0) - bdpFixedSeq A P f g n (px z) (py z)) n
    have hqpow : 0 ≤ q ^ j / (1 - q) := div_nonneg (pow_nonneg hq0 j) hden.le
    calc
      dist (((T z)^[j] 0) n) (bdpForwardDisp A P f g n (px z) (py z))
        ≤ dist (0 : lp (fun _ : ℤ ↦ X) ⊤) (T z 0) * q ^ j / (1 - q) := hcoord.trans hapr
      _ = dist (0 : lp (fun _ : ℤ ↦ X) ⊤) (T z 0) * (q ^ j / (1 - q)) := mul_div_assoc _ _ _
      _ ≤ N * (q ^ j / (1 - q)) := mul_le_mul_of_nonneg_right hdist0 hqpow
      _ = N * q ^ j / (1 - q) := (mul_div_assoc _ _ _).symm
      _ < ε := hj
  exact hunif.continuous (Frequently.of_forall fun j ↦ hpicard_cont j n)

private lemma continuous_coupledDiscreteEvol_fst
    {A : ℤ → X ≃L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB4 : HasInvStepContraction A γ)
    (g : ℤ → Y ≃ₜ Y) (k n : ℤ) (η : Y) :
    Continuous (fun ξ : X ↦ coupledDiscreteEvol A f g k n ξ η) := by
  have hfwd : ∀ d : ℕ, Continuous (fun ξ : X ↦ coupledDiscreteEvolFwd A f g n ξ η d) := by
    intro d
    induction d with
    | zero =>
      have hid : (fun ξ : X ↦ coupledDiscreteEvolFwd A f g n ξ η 0) = id :=
        funext fun _ ↦ coupledDiscreteEvolFwd_zero _ _ _ _ _ _
      rw [hid]
      exact continuous_id
    | succ d ih =>
      simp only [coupledDiscreteEvolFwd_succ]
      exact ((A (n + d) : X →L[ℝ] X).continuous.comp ih).add
        ((hB1.lipschitzWith_fst (n + d) _).continuous.comp ih)
  have hbwd : ∀ d : ℕ, Continuous (fun ξ : X ↦ coupledDiscreteEvolBwd A f g n ξ η d) := by
    intro d
    induction d with
    | zero =>
      have hid : (fun ξ : X ↦ coupledDiscreteEvolBwd A f g n ξ η 0) = id :=
        funext fun _ ↦ coupledDiscreteEvolBwd_zero _ _ _ _ _ _
      rw [hid]
      exact continuous_id
    | succ d ih =>
      simp only [coupledDiscreteEvolBwd_succ]
      have hT := (lipschitzWith_perturbedLinearStepInv_fst (A (n - d - 1)) (f (n - d - 1))
        (fun y₀ x₁ x₂ ↦ hB1.lipschitz_fst _ x₁ x₂ y₀) (hB1.gamma_nonneg _) (hB4 _)
        (twoSidedHomeomorphEvol g (n - d - 1) n η)).continuous
      exact hT.comp ih
  by_cases hnk : n ≤ k
  · simpa only [coupledDiscreteEvol_of_le A f g hnk] using hfwd (k - n).toNat
  · simpa only [coupledDiscreteEvol_of_lt A f g (not_le.mp hnk)] using hbwd (n - k).toNat

/-- Fiberwise continuity of `ξ ↦ bdpBackwardDisp A P f g n ξ η` (requires only `(B1)`, `(B2)`,
`(B4a)`, without `HasFiberContSnd`). -/
theorem continuous_bdpBackwardDisp_fst
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB4 : HasInvStepContraction A γ)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) (η : Y) :
    Continuous (fun ξ : X ↦ bdpBackwardDisp A P f g n ξ η) :=
  continuous_bdpBackwardDisp_param hB1 hB2 g n id (fun _ ↦ η)
    (fun k ↦ continuous_coupledDiscreteEvol_fst hB1 hB4 g k n η)
    fun k _ hφ ↦ (hB1.lipschitzWith_fst k _).continuous.comp hφ

/-- Fiberwise continuity of `ξ ↦ bdpBackwardConj A P f g n (ξ, η)` (without
`HasFiberContSnd`). -/
theorem continuous_bdpBackwardConj_fst
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB4 : HasInvStepContraction A γ)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) (η : Y) :
    Continuous (fun ξ : X ↦ bdpBackwardConj A P f g n (ξ, η)) :=
  (continuous_id.add (continuous_bdpBackwardDisp_fst hB1 hB2 hB4 g n η)).prodMk continuous_const

/-- Fiberwise continuity of `ξ ↦ bdpForwardDisp A P f g n ξ η` (requires only `(B1)`, `(B4)`,
without `HasFiberContSnd`). -/
theorem continuous_bdpForwardDisp_fst
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB3 : HasContractiveGreenSum A P γ)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) (η : Y) :
    Continuous (fun ξ : X ↦ bdpForwardDisp A P f g n ξ η) :=
  continuous_bdpForwardDisp_param hB1 hB2 hB3 g n id (fun _ ↦ η) continuous_id
    fun k _ hφ ↦ (hB1.lipschitzWith_fst k _).continuous.comp hφ

/-- Fiberwise continuity of `ξ ↦ bdpForwardConj A P f g n (ξ, η)` (without
`HasFiberContSnd`). -/
theorem continuous_bdpForwardConj_fst
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB3 : HasContractiveGreenSum A P γ)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) (η : Y) :
    Continuous (fun ξ : X ↦ bdpForwardConj A P f g n (ξ, η)) :=
  (continuous_id.add (continuous_bdpForwardDisp_fst hB1 hB2 hB3 g n η)).prodMk continuous_const

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma continuous_f_of_hasFiberBoundLip_and_hasFiberContSnd
    {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB3c : HasFiberContSnd f) (j : ℤ) :
    Continuous (f j) := by
  refine continuous_iff_continuousAt.mpr fun p₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  have hx_ev : ∀ᶠ p : X × Y in 𝓝 p₀, γ j * ‖p.1 - p₀.1‖ < ε / 2 := by
    rcases eq_or_lt_of_le (hB1.gamma_nonneg j) with h0 | hpos
    · exact Filter.Eventually.of_forall fun _ ↦ by rw [← h0, zero_mul]; exact hε2
    · have hball : Metric.ball p₀.1 (ε / (2 * γ j)) ∈ 𝓝 p₀.1 :=
        Metric.ball_mem_nhds _ (div_pos hε (mul_pos two_pos hpos))
      filter_upwards [continuousAt_fst.preimage_mem_nhds hball] with p hp
      rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hp
      calc
        γ j * ‖p.1 - p₀.1‖ < γ j * (ε / (2 * γ j)) := mul_lt_mul_of_pos_left hp hpos
        _ = ε / 2 := by field_simp
  have hy_ev : ∀ᶠ p : X × Y in 𝓝 p₀, ‖f j (p₀.1, p.2) - f j (p₀.1, p₀.2)‖ < ε / 2 := by
    have hc : ContinuousAt (fun p : X × Y ↦ f j (p₀.1, p.2)) p₀ :=
      (hB3c j p₀.1).continuousAt.comp continuousAt_snd
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hc _ hε2
  filter_upwards [hx_ev.and hy_ev] with p ⟨hx, hy⟩
  rw [dist_eq_norm]
  calc
    ‖f j p - f j p₀‖
      ≤ ‖f j (p.1, p.2) - f j (p₀.1, p.2)‖ + ‖f j (p₀.1, p.2) - f j (p₀.1, p₀.2)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ γ j * ‖p.1 - p₀.1‖ + ‖f j (p₀.1, p.2) - f j (p₀.1, p₀.2)‖ :=
        add_le_add (hB1.lipschitz_fst j p.1 p₀.1 p.2) le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add hx hy
    _ = ε := add_halves ε

/-- Joint continuity of `(ξ, η) ↦ bdpBackwardDisp A P f g n ξ η` on `X × Y` under `(B1)`, `(B2)`,
`(B3)`, `(B4a)`. -/
theorem continuous_bdpBackwardDisp
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB4 : HasInvStepContraction A γ) (hB3c : HasFiberContSnd f)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) :
    Continuous (fun p : X × Y ↦ bdpBackwardDisp A P f g n p.1 p.2) := by
  refine continuous_bdpBackwardDisp_param hB1 hB2 g n Prod.fst Prod.snd
    (fun k ↦ continuous_coupledDiscreteEvol A f g
      (fun j y₀ x₁ x₂ ↦ hB1.lipschitz_fst j x₁ x₂ y₀) hB1.gamma_nonneg hB4 hB3c k n)
    fun k φ hφ ↦ (continuous_f_of_hasFiberBoundLip_and_hasFiberContSnd hB1 hB3c k).comp
      (hφ.prodMk ((twoSidedHomeomorphEvol g k n).continuous.comp continuous_snd))

/-- Joint continuity of `bdpBackwardConj A P f g n` on `X × Y`. -/
theorem continuous_bdpBackwardConj
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB4 : HasInvStepContraction A γ) (hB3c : HasFiberContSnd f)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) :
    Continuous (bdpBackwardConj A P f g n) :=
  (continuous_fst.add (continuous_bdpBackwardDisp hB1 hB2 hB4 hB3c g n)).prodMk continuous_snd

/-- Joint continuity of `(ξ, η) ↦ bdpForwardDisp A P f g n ξ η` on `X × Y` under `(B1)`–`(B4)`. -/
theorem continuous_bdpForwardDisp
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB3 : HasContractiveGreenSum A P γ) (hB3c : HasFiberContSnd f)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) :
    Continuous (fun p : X × Y ↦ bdpForwardDisp A P f g n p.1 p.2) :=
  continuous_bdpForwardDisp_param hB1 hB2 hB3 g n Prod.fst Prod.snd continuous_fst
    fun k _ hφ ↦ (continuous_f_of_hasFiberBoundLip_and_hasFiberContSnd hB1 hB3c k).comp
      (hφ.prodMk ((twoSidedHomeomorphEvol g k n).continuous.comp continuous_snd))

/-- Joint continuity of `bdpForwardConj A P f g n` on `X × Y`. -/
theorem continuous_bdpForwardConj
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB3 : HasContractiveGreenSum A P γ) (hB3c : HasFiberContSnd f)
    (g : ℤ → Y ≃ₜ Y) (n : ℤ) :
    Continuous (bdpForwardConj A P f g n) :=
  (continuous_fst.add (continuous_bdpForwardDisp hB1 hB2 hB3 hB3c g n)).prodMk continuous_snd

end Continuity

/-- The global homeomorphism `(X × Y) ≃ₜ (X × Y)` formed by `bdpForwardConj` and
`bdpBackwardConj` under `(B1)`–`(B4)`. -/
noncomputable def bdpHomeoConj
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB3 : HasContractiveGreenSum A P γ) (hB4 : HasInvStepContraction A γ)
    (hB3c : HasFiberContSnd f) (g : ℤ → Y ≃ₜ Y) (n : ℤ) : (X × Y) ≃ₜ (X × Y) where
  toFun := bdpForwardConj A P f g n
  invFun := bdpBackwardConj A P f g n
  left_inv := bdpBackwardConj_bdpForwardConj hB1 hB2 hB3 hB4 g n
  right_inv := bdpForwardConj_bdpBackwardConj hB1 hB2 hB3 hB4 g n
  continuous_toFun := continuous_bdpForwardConj hB1 hB2 hB3 hB3c g n
  continuous_invFun := continuous_bdpBackwardConj hB1 hB2 hB4 hB3c g n

@[simp]
lemma bdpHomeoConj_apply
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB3 : HasContractiveGreenSum A P γ) (hB4 : HasInvStepContraction A γ)
    (hB3c : HasFiberContSnd f) (g : ℤ → Y ≃ₜ Y) (n : ℤ) (p : X × Y) :
    bdpHomeoConj hB1 hB2 hB3 hB4 hB3c g n p = bdpForwardConj A P f g n p := by rfl

@[simp]
lemma bdpHomeoConj_symm_apply
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB3 : HasContractiveGreenSum A P γ) (hB4 : HasInvStepContraction A γ)
    (hB3c : HasFiberContSnd f) (g : ℤ → Y ≃ₜ Y) (n : ℤ) (p : X × Y) :
    (bdpHomeoConj hB1 hB2 hB3 hB4 hB3c g n).symm p = bdpBackwardConj A P f g n p := by rfl

/-- Backes–Dragičević–Palmer topological linearization theorem for coupled nonautonomous discrete
systems on `X × Y` under `(B1)`–`(B4)`: uniform displacement bounds, trajectory intertwining,
global mutual inversion, joint continuity, and one-step conjugacy intertwining. -/
theorem bdp_topological_conjugacy
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : ℤ → X × Y → X} {μ γ : ℤ → ℝ}
    (hB1 : HasFiberBoundLip f μ γ) (hB2 : HasFiniteGreenSum A P μ)
    (hB3 : HasContractiveGreenSum A P γ) (hB4 : HasInvStepContraction A γ)
    (hB3c : HasFiberContSnd f) (g : ℤ → Y ≃ₜ Y) :
    (∀ n ξ η, ‖bdpForwardDisp A P f g n ξ η‖ ≤ (greenBoundN A P μ).toReal ∧
        ‖bdpBackwardDisp A P f g n ξ η‖ ≤ (greenBoundN A P μ).toReal) ∧
      (∀ {x y}, IsUncoupledDiscreteTrajectory A g x y →
        IsCoupledDiscreteTrajectory A f g (fun k ↦ (bdpForwardConj A P f g k (x k, y k)).1) y) ∧
      (∀ {x y}, IsCoupledDiscreteTrajectory A f g x y →
        IsUncoupledDiscreteTrajectory A g
          (fun k ↦ (bdpBackwardConj A P f g k (x k, y k)).1) y) ∧
      (∀ n p, bdpBackwardConj A P f g n (bdpForwardConj A P f g n p) = p ∧
        bdpForwardConj A P f g n (bdpBackwardConj A P f g n p) = p) ∧
      (∀ n, Continuous (bdpForwardConj A P f g n) ∧ Continuous (bdpBackwardConj A P f g n)) ∧
      (∀ n ξ η,
        let p' := bdpForwardConj A P f g n (ξ, η)
        bdpForwardConj A P f g (n + 1) (A n ξ, g n η) =
          (A n p'.1 + f n (p'.1, p'.2), g n p'.2)) := by
  refine ⟨fun n ξ η ↦ ⟨norm_bdpForwardDisp_le hB1 hB2 hB3 g n ξ η,
      norm_bdpBackwardDisp_le hB1 hB2 g n ξ η⟩,
    fun hunc ↦ isCoupledDiscreteTrajectory_bdpForwardConj hB1 hB2 hB3 hunc,
    fun hcpl ↦ isUncoupledDiscreteTrajectory_bdpBackwardConj hB1 hB2 hB4 hcpl,
    fun n p ↦ ⟨bdpBackwardConj_bdpForwardConj hB1 hB2 hB3 hB4 g n p,
      bdpForwardConj_bdpBackwardConj hB1 hB2 hB3 hB4 g n p⟩,
    fun n ↦ ⟨continuous_bdpForwardConj hB1 hB2 hB3 hB3c g n,
      continuous_bdpBackwardConj hB1 hB2 hB4 hB3c g n⟩, ?_⟩
  intro n ξ η p'
  let x : ℤ → X := fun k ↦ twoSidedDiscreteEvol A k n ξ
  let y : ℤ → Y := fun k ↦ twoSidedHomeomorphEvol g k n η
  have hunc : IsUncoupledDiscreteTrajectory A g x y :=
    isUncoupledDiscreteTrajectory_iff.mpr fun k ↦
      ⟨twoSidedDiscreteEvol_apply_succ_left A k n ξ, twoSidedHomeomorphEvol_apply_succ_left g k n η⟩
  have hcpl := isCoupledDiscreteTrajectory_bdpForwardConj hB1 hB2 hB3 hunc
  have hstep := (isCoupledDiscreteTrajectory_iff.mp hcpl n).1
  simp only [bdpForwardConj_fst, x, y, twoSidedDiscreteEvol_self, twoSidedHomeomorphEvol_self,
    ContinuousLinearEquiv.refl_apply, Homeomorph.refl_apply, id_eq,
    twoSidedDiscreteEvol_apply_succ_left, twoSidedHomeomorphEvol_apply_succ_left] at hstep ⊢
  ext <;> simp [hstep, p']

end TopologicalConjugacy

/-! ### Non-idempotent, non-commuting planar conjugacy witness -/

section Witness

/-- Quarter-turn rotation automorphism `(x₀, x₁) ↦ (-x₁, x₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def bdpWitnessRotEquiv :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![-v 1, v 0]
      invFun := fun v ↦ ![v 1, -v 0]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    (e.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm)

/-- Evaluation formula for `bdpWitnessRotEquiv`. -/
lemma bdpWitnessRotEquiv_apply (x : EuclideanSpace ℝ (Fin 2)) :
    bdpWitnessRotEquiv x = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-x 1, x 0] := by
  ext i; fin_cases i <;> simp [bdpWitnessRotEquiv]

/-- Alternating linear family equal to `bdpWitnessRotEquiv` at even times and `noncommSwapEquiv`
at odd times. -/
noncomputable def bdpWitnessStepFamily (n : ℤ) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  if Even n then bdpWitnessRotEquiv else noncommSwapEquiv

/-- Definitional formula for `bdpWitnessStepFamily`. -/
lemma bdpWitnessStepFamily_def (n : ℤ) :
    bdpWitnessStepFamily n = if Even n then bdpWitnessRotEquiv else noncommSwapEquiv := by rfl

@[simp]
lemma bdpWitnessStepFamily_of_even {n : ℤ} (hn : Even n) :
    bdpWitnessStepFamily n = bdpWitnessRotEquiv := by simp [bdpWitnessStepFamily_def, hn]

@[simp]
lemma bdpWitnessStepFamily_of_odd {n : ℤ} (hn : ¬ Even n) :
    bdpWitnessStepFamily n = noncommSwapEquiv := by simp [bdpWitnessStepFamily_def, hn]

/-- Non-idempotent operator sequence `P_n(x₀, x₁) = (2 * x₀, 0)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def bdpWitnessProj (_ : ℤ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  2 • noncommProj

/-- Evaluation formula for `bdpWitnessProj`. -/
lemma bdpWitnessProj_apply (n : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    bdpWitnessProj n x = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2 * x 0, 0] := by
  rw [bdpWitnessProj, smul_apply, noncommProj_apply]
  ext i; fin_cases i <;> simp [two_smul, two_mul]

/-- Smooth forcing `f_k((x₀, x₁), y) = (1 / 10) * 2^(-|k|) * (sin (x₀ + y), 0)` on
`EuclideanSpace ℝ (Fin 2) × ℝ`. -/
noncomputable def bdpWitnessForce (k : ℤ)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ((1 / 10 : ℝ) * (2 : ℝ) ^ (-|k|)) •
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.sin (p.1 0 + p.2), 0]

/-- Evaluation formula for `bdpWitnessForce`. -/
lemma bdpWitnessForce_apply (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    bdpWitnessForce k (x, y) =
      ((1 / 10 : ℝ) * (2 : ℝ) ^ (-|k|)) •
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.sin (x 0 + y), 0] := by rfl

private lemma norm_bdpWitnessStepFamily_eq (j : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖bdpWitnessStepFamily j x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  congr 1
  by_cases hj : Even j
  · simp [hj, bdpWitnessRotEquiv_apply, Real.norm_eq_abs, sq_abs]; ring
  · simp [hj, noncommSwapEquiv_apply, Real.norm_eq_abs, sq_abs]; ring

private lemma norm_bdpWitnessStepFamily_symm_eq (j : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖(bdpWitnessStepFamily j).symm x‖ = ‖x‖ := by
  have h := norm_bdpWitnessStepFamily_eq j ((bdpWitnessStepFamily j).symm x)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h; exact h.symm

private lemma norm_twoSidedDiscreteEvol_witness_eq (m n : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖twoSidedDiscreteEvol bdpWitnessStepFamily m n x‖ = ‖x‖ := by
  suffices h : ∀ d : ℤ, ‖twoSidedDiscreteEvol bdpWitnessStepFamily (n + d) n x‖ = ‖x‖ by
    simpa only [add_sub_cancel] using h (m - n)
  intro d
  induction d using Int.induction_on with
  | zero => simp
  | succ d ih =>
    rw [show n + (↑d + 1) = n + ↑d + 1 by omega, twoSidedDiscreteEvol_apply_succ_left,
      norm_bdpWitnessStepFamily_eq, ih]
  | pred d ih =>
    rw [show n + (-(↑d : ℤ) - 1) = n + -(↑d : ℤ) - 1 by omega,
      twoSidedDiscreteEvol_apply_pred_left, norm_bdpWitnessStepFamily_symm_eq, ih]

private lemma tsum_two_pow_neg_abs :
    Summable (fun k : ℤ ↦ (2 : ℝ) ^ (-|k|)) ∧ (∑' k : ℤ, (2 : ℝ) ^ (-|k|)) = 3 := by
  let φ : ℤ → ℝ := fun k ↦ (2 : ℝ) ^ (-|k|)
  have hhalf : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 2 := by
    have h0 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rwa [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at h0
  have hpos : HasSum (fun n : ℕ ↦ φ ((n : ℤ) + 1)) 1 := by
    have heq : (fun n : ℕ ↦ φ ((n : ℤ) + 1)) = fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      funext n
      dsimp only [φ]
      rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (n : ℤ) + 1), neg_add,
        zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_neg_one, zpow_neg, zpow_natCast,
        ← inv_pow, one_div, mul_comm]
    rw [heq]
    have hm := hhalf.mul_left (1 / 2 : ℝ)
    rwa [show (1 / 2 : ℝ) * 2 = 1 by norm_num] at hm
  have hneg : HasSum (fun n : ℕ ↦ φ (-((n : ℤ) + 1))) 1 := by simpa only [φ, abs_neg] using hpos
  have hint := HasSum.of_add_one_of_neg_add_one (f := φ) hpos hneg
  have hzero : φ 0 = 1 := by simp only [φ, abs_zero, neg_zero, zpow_zero]
  refine ⟨hint.summable, ?_⟩
  rw [hint.tsum_eq, hzero]; norm_num

/-- Non-idempotent, non-commuting planar witness verifying all hypotheses `(B1)`–`(B4)` and
global homeomorphism conjugacy `bdp_topological_conjugacy` on `EuclideanSpace ℝ (Fin 2) × ℝ`. -/
private theorem bdp_nonidempotent_witness :
    let A := bdpWitnessStepFamily
    let P := bdpWitnessProj
    let f := bdpWitnessForce
    let _g : ℤ → ℝ ≃ₜ ℝ := fun _ ↦ noncommBaseTranslate
    let μ : ℤ → ℝ := fun k ↦ (1 / 10 : ℝ) * (2 : ℝ) ^ (-|k|)
    (bdpWitnessRotEquiv.trans noncommSwapEquiv ≠ noncommSwapEquiv.trans bdpWitnessRotEquiv) ∧
      (∀ n, ¬ IsIdempotentElem (P n)) ∧
      (A 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp (P 0) ≠
        (P 1).comp (A 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ∧
      HasFiberBoundLip f μ μ ∧
      HasFiniteGreenSum A P μ ∧
      HasContractiveGreenSum A P μ ∧
      HasInvStepContraction A μ ∧
      HasFiberContSnd f ∧
      (greenBoundN A P μ).toReal ≤ (3 / 5 : ℝ) := by
  intro A P f _g μ
  let e0 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  have hnoncomm :
      bdpWitnessRotEquiv.trans noncommSwapEquiv ≠ noncommSwapEquiv.trans bdpWitnessRotEquiv := by
    intro h
    have h0 := congrArg (fun T ↦ T e0 0) h
    simp [e0, bdpWitnessRotEquiv_apply, noncommSwapEquiv_apply] at h0; norm_num at h0
  have hnonidem : ∀ n : ℤ, ¬ IsIdempotentElem (P n) := by
    intro n hidem
    have h0 := congrArg (fun T ↦ T e0 0) hidem
    change P n (P n e0) 0 = P n e0 0 at h0
    simp [P, e0, bdpWitnessProj_apply] at h0
  have hnoninter :
      (A 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp (P 0) ≠
        (P 1).comp (A 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    intro h
    have h0 := congrArg (fun T ↦ T e0 1) h
    simp [A, P, e0, bdpWitnessProj_apply, bdpWitnessRotEquiv_apply] at h0
  have hμ0 : ∀ k : ℤ, 0 ≤ μ k := fun k ↦ by dsimp [μ]; positivity
  have hnorm_single : ∀ a : ℝ, ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, 0]‖ = |a| := fun a ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq_eq_abs]
  have hB1 : HasFiberBoundLip f μ μ := by
    refine ⟨fun k ↦ ⟨hμ0 k, hμ0 k⟩, fun k x y ↦ ?_, fun k x₁ x₂ y ↦ ?_⟩
    · dsimp only [f]
      rw [bdpWitnessForce_apply, norm_smul, Real.norm_of_nonneg (hμ0 k), hnorm_single]
      exact mul_le_of_le_one_right (hμ0 k) (Real.abs_sin_le_one _)
    · dsimp only [f]
      rw [bdpWitnessForce_apply, bdpWitnessForce_apply, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (hμ0 k)]
      refine mul_le_mul_of_nonneg_left ?_ (hμ0 k)
      have hdiff : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.sin (x₁ 0 + y), 0]) -
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.sin (x₂ 0 + y), 0]) =
          (EuclideanSpace.equiv (Fin 2) ℝ).symm
            ![Real.sin (x₁ 0 + y) - Real.sin (x₂ 0 + y), 0] := by ext i; fin_cases i <;> simp
      rw [hdiff, hnorm_single]
      calc
        |Real.sin (x₁ 0 + y) - Real.sin (x₂ 0 + y)|
          ≤ |(x₁ 0 + y) - (x₂ 0 + y)| := Real.abs_sin_sub_sin_le _ _
        _ = |x₁ 0 - x₂ 0| := by ring_nf
        _ ≤ ‖x₁ - x₂‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x₁ - x₂) (0 : Fin 2)
  have hB4 : HasInvStepContraction A μ := by
    intro k
    have hnormA : ‖((A k).symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        rw [one_mul]; exact (norm_bdpWitnessStepFamily_symm_eq k x).le
    have hpow : (2 : ℝ) ^ (-|k|) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by norm_num) (neg_nonpos.mpr (abs_nonneg k))
    calc
      ‖((A k).symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ * μ k
        ≤ 1 * ((1 / 10 : ℝ) * (2 : ℝ) ^ (-|k|)) := mul_le_mul_of_nonneg_right hnormA (hμ0 k)
      _ ≤ 1 * ((1 / 10 : ℝ) * 1) := by gcongr
      _ < 1 := by norm_num
  have hB3c : HasFiberContSnd f := by
    intro k x
    let e0x : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    have heq : (fun y : ℝ ↦ f k (x, y)) = fun y : ℝ ↦ (μ k * Real.sin (x 0 + y)) • e0x := by
      ext y i; fin_cases i
      · simp [f, μ, e0x, bdpWitnessForce_apply, smul_eq_mul]
      · simp [f, μ, e0x, bdpWitnessForce_apply]
    rw [heq]
    exact (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.add continuous_id))).smul continuous_const
  have hG_bound : ∀ m r : ℤ, ‖twoSidedGreenKernel A P m r‖ ≤ 2 := by
    intro m r
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    by_cases hrm : r ≤ m
    · rw [twoSidedGreenKernel_of_le A P hrm, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, norm_twoSidedDiscreteEvol_witness_eq]
      have hP : ‖P r x‖ = 2 * |x 0| := by
        dsimp only [P]; rw [bdpWitnessProj_apply, hnorm_single, abs_mul, abs_of_pos two_pos]
      have hx0 : |x 0| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2)
      linarith
    · rw [twoSidedGreenKernel_of_lt A P (not_le.mp hrm), neg_apply,
        norm_neg, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        norm_twoSidedDiscreteEvol_witness_eq, sub_apply, ContinuousLinearMap.id_apply]
      have hidP : ‖x - P r x‖ = ‖x‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        congr 1; dsimp only [P]; simp [bdpWitnessProj_apply, Real.norm_eq_abs, sq_abs]; ring
      rw [hidP]; linarith [norm_nonneg x]
  have hs_sum : ∀ m : ℤ, Summable (fun k : ℤ ↦ ‖twoSidedGreenKernel A P m (k + 1)‖ * μ k) :=
    fun m ↦ Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (hμ0 k))
      (fun k ↦ mul_le_mul_of_nonneg_right (hG_bound m (k + 1)) (hμ0 k))
      ((tsum_two_pow_neg_abs.1.mul_left ((2 : ℝ) * (1 / 10 : ℝ))).congr fun k ↦ by
        simp [μ]; ring)
  have hs_bound : ∀ m : ℤ, (∑' k : ℤ, ‖twoSidedGreenKernel A P m (k + 1)‖ * μ k) ≤ 3 / 5 := by
    intro m
    calc
      ∑' k : ℤ, ‖twoSidedGreenKernel A P m (k + 1)‖ * μ k
        ≤ ∑' k : ℤ, 2 * μ k := (hs_sum m).tsum_le_tsum
          (fun k ↦ mul_le_mul_of_nonneg_right (hG_bound m (k + 1)) (hμ0 k))
          ((tsum_two_pow_neg_abs.1.mul_left (1 / 10 : ℝ)).mul_left 2)
      _ = 2 * ((1 / 10 : ℝ) * ∑' k : ℤ, (2 : ℝ) ^ (-|k|)) := by simp only [μ, tsum_mul_left]
      _ = 3 / 5 := by rw [tsum_two_pow_neg_abs.2]; norm_num
  have hB2 : HasFiniteGreenSum A P μ := hasFiniteGreenSum_of_real_bound hμ0 hs_sum hs_bound
  have hB3 : HasContractiveGreenSum A P μ :=
    hasContractiveGreenSum_of_real_bound (by norm_num : (3 / 5 : ℝ) < 1) hμ0 hs_sum hs_bound
  have hN_le : (greenBoundN A P μ).toReal ≤ 3 / 5 := by
    refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_
    rw [greenBoundN_def]
    refine iSup_le fun m ↦ ?_
    rw [greenWeightedRowSumENN_eq_tsum_succ, ← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (norm_nonneg _) (hμ0 k)) (hs_sum m)]
    exact ENNReal.ofReal_le_ofReal (hs_bound m)
  exact ⟨hnoncomm, hnonidem, hnoninter, hB1, hB2, hB3, hB4, hB3c, hN_le⟩

end Witness

end PaperLib.Dynamics
