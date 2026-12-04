module

public import PaperLib.Combinatorics.Discrepancy.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Self-Balancing Walk for Online Vector Balancing

This module formalizes the self-balancing walk algorithm for online Komlós vector balancing
and its potential-based martingale analysis (`[ALS21]` / `[LSS22]`):

1. **Real scalar clipping and two-point step distribution (`Discrepancy.clipReal`,
   `Discrepancy.selfBalancingStepPMF`)**: symmetric interval clipping $z \mapsto \max(-c,
   \min(c, z))$ and the two-point sign distribution on `Bool` with bias parameter
   $\delta \in \mathbb{R}$.
2. **Self-balancing walk distribution (`Discrepancy.selfBalancingWalkPrefixPMF`,
   `Discrepancy.selfBalancingWalkBoolPMF`, `Discrepancy.selfBalancingWalkPMF`)**: inductive prefix
   `PMF` construction on $\mathrm{Fin}\,t \to \mathrm{Bool}$, Boolean and real sign-vector walk
   distributions, and unconditional sign-vector support
   (`Discrepancy.selfBalancingWalk_ae_isSignVector`).
3. **Exact operation count (`Discrepancy.selfBalancingWalkOps`)**: step-by-step arithmetic operation
   count and input-sparsity bound `Discrepancy.selfBalancingWalkOps_le` ($6\,\mathrm{nnz}(w) + 4n$).
4. **Two-point Hoeffding inequality (`Discrepancy.two_point_hoeffding_le`)**: sharp quadratic
   exponential moment bound $((1 - \delta)/2) e^u + ((1 + \delta)/2) e^{-u} \le
   \exp(-\delta u + u^2 / 2)$ for all $|\delta| \le 1$ and $u \in \mathbb{R}$.
5. **Stopped exponential potential supermartingale (`Discrepancy.stoppedExp`,
   `Discrepancy.sum_selfBalancingWalk_stoppedExp_le`)**: backward-updated test vector potential
   $\Phi_t$ proving $\mathbb{E}[\exp(\lambda \langle S_n, \theta \rangle)\,\mathbf{1}_{G_n}] \le
   \exp(\lambda^2 c \|\theta\|_2^2 / 2)$ whenever $c \ge 1$ and $\|w_t\|_2 \le 1$.
6. **High-probability online Komlós balancing (`Discrepancy.selfBalancingWalk_discrepancy_prob_ge`,
   `Discrepancy.selfBalancingWalk_matrix_prob_ge`)**: with $c = 4\log(400n + 4)$, the
   self-balancing walk outputs a sign vector $\varepsilon \in \{-1, 1\}^n$ with
   $\|\sum_t \varepsilon_t w_t\|_\infty \le 4\sqrt{\log(400m + 4)\log(400n + 4)}$ with
   probability at least $99/100$, together with matrix specializations and a concrete non-vacuity
   witness on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,4$.

## Main declarations

- `Discrepancy.clipReal`, `Discrepancy.abs_clipReal_le`, `Discrepancy.clipReal_eq_self`,
  `Discrepancy.abs_clipReal_one_le`: symmetric clipping on $\mathbb{R}$.
- `Discrepancy.selfBalancingWalkPrefixPMF`, `Discrepancy.selfBalancingWalkBoolPMF`,
  `Discrepancy.selfBalancingWalkPMF`, `Discrepancy.selfBalancingWalk_ae_isSignVector`:
  self-balancing walk `PMF` construction and hypercube sign-vector support.
- `Discrepancy.selfBalancingWalkOps`, `Discrepancy.selfBalancingWalkOps_le`: exact arithmetic
  operation count and $6\,\mathrm{nnz}(w) + 4n$ bound.
- `Discrepancy.two_point_hoeffding_le`: two-point Hoeffding exponential inequality.
- `Discrepancy.stoppedExp`, `Discrepancy.sum_selfBalancingWalk_stoppedExp_le`: stopped exponential
  potential supermartingale inequality.
- `Discrepancy.selfBalancingWalk_discrepancy_prob_ge`,
  `Discrepancy.selfBalancingWalk_matrix_prob_ge`,
  `Discrepancy.selfBalancingWalk_scaledMatrix_prob_ge`,
  `Discrepancy.selfBalancingWalkWitnessMatrix`: main $99/100$ high-probability Komlós discrepancy
  theorem, matrix specializations, and $\mathrm{Fin}\,2 \times \mathrm{Fin}\,4$ non-vacuity witness.
-/

@[expose] public section

open scoped ENNReal NNReal Matrix

namespace Discrepancy

private lemma ite_eq_left' {α : Sort*} {P : Prop} {d : Decidable P} {a b : α} (h : P) :
    @ite α P d a b = a := by
  cases d with | isTrue _ => rfl | isFalse hn => exact absurd h hn

private lemma ite_eq_right' {α : Sort*} {P : Prop} {d : Decidable P} {a b : α} (h : ¬ P) :
    @ite α P d a b = b := by
  cases d with | isTrue hp => exact absurd hp h | isFalse _ => rfl

private lemma ite_zero_nonneg' {P : Prop} {d : Decidable P} {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ @ite ℝ P d x 0 := by
  cases d with | isTrue _ => exact hx | isFalse _ => exact le_rfl

/-! ### Section 1: Real Scalar Clipping -/

section ClipReal

/-- Clip a real number $z$ to the symmetric interval $[-c, c]$ via $\max(-c, \min(c, z))$. -/
def clipReal (z c : ℝ) : ℝ := max (-c) (min c z)

/-- Explicit definitional formula for `Discrepancy.clipReal`. -/
lemma clipReal_def (z c : ℝ) : clipReal z c = max (-c) (min c z) := rfl

/-- Pointwise evaluation formula for `Discrepancy.clipReal`. -/
@[simp, grind =] lemma clipReal_apply (z c : ℝ) : clipReal z c = max (-c) (min c z) := rfl

/-- When $0 \le c$, clipping $z$ to $[-c, c]$ produces a number of absolute value at most $c$. -/
lemma abs_clipReal_le {z c : ℝ} (hc : 0 ≤ c) : |clipReal z c| ≤ c := by
  rw [clipReal_apply, abs_le]
  exact ⟨le_max_left _ _, max_le (neg_le_self hc) (min_le_left c z)⟩

/-- When $|z| \le c$, clipping $z$ to $[-c, c]$ returns $z$ unchanged. -/
lemma clipReal_eq_self {z c : ℝ} (hz : |z| ≤ c) : clipReal z c = z := by
  obtain ⟨hcz, hzc⟩ := abs_le.mp hz
  rw [clipReal_apply, min_eq_right hzc, max_eq_right hcz]

/-- Clipping any real number $z$ to $[-1, 1]$ yields absolute value at most $1$. -/
lemma abs_clipReal_one_le (z : ℝ) : |clipReal z 1| ≤ 1 :=
  abs_clipReal_le zero_le_one

lemma one_sub_clipReal_div_two_nonneg (z : ℝ) : 0 ≤ (1 - clipReal z 1) / 2 := by
  linarith [(abs_le.mp (abs_clipReal_one_le z)).2]

lemma one_sub_clipReal_div_two_le_one (z : ℝ) : (1 - clipReal z 1) / 2 ≤ 1 := by
  linarith [(abs_le.mp (abs_clipReal_one_le z)).1]

end ClipReal

/-! ### Section 2: Self-Balancing Walk Distribution and Operation Count -/

section WalkDistribution

/-- Nonnegative step probability $(1 - \mathrm{clipReal}(\delta, 1)) / 2 \in \mathbb{R}_{\ge 0}$. -/
noncomputable def stepProbNNReal (δ : ℝ) : ℝ≥0 :=
  ⟨(1 - clipReal δ 1) / 2, one_sub_clipReal_div_two_nonneg δ⟩

/-- Definitional formula for `Discrepancy.stepProbNNReal`. -/
lemma stepProbNNReal_def (δ : ℝ) :
    stepProbNNReal δ = ⟨(1 - clipReal δ 1) / 2, one_sub_clipReal_div_two_nonneg δ⟩ := rfl

/-- Real coercion of `Discrepancy.stepProbNNReal`. -/
@[simp, grind =] lemma coe_stepProbNNReal (δ : ℝ) :
    (stepProbNNReal δ : ℝ) = (1 - clipReal δ 1) / 2 := rfl

lemma stepProbNNReal_le_one (δ : ℝ) : stepProbNNReal δ ≤ 1 :=
  one_sub_clipReal_div_two_le_one δ

lemma stepProbNNReal_sum (δ : ℝ) :
    ∑ b : Bool, cond b (stepProbNNReal δ : ℝ≥0∞) ((1 - stepProbNNReal δ : ℝ≥0) : ℝ≥0∞) = 1 := by
  have hp : stepProbNNReal δ ≤ 1 := stepProbNNReal_le_one δ
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
  rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one]

/-- Two-point step distribution on `Bool` for bias parameter $\delta \in \mathbb{R}$, assigning
probability $(1 - \mathrm{clipReal}(\delta, 1)) / 2$ to `true` and
$(1 + \mathrm{clipReal}(\delta, 1)) / 2$ to `false`. -/
noncomputable def selfBalancingStepPMF (δ : ℝ) : PMF Bool :=
  PMF.ofFintype
    (fun b : Bool ↦ cond b (stepProbNNReal δ : ℝ≥0∞) ((1 - stepProbNNReal δ : ℝ≥0) : ℝ≥0∞))
    (stepProbNNReal_sum δ)

/-- Explicit definitional formula for `Discrepancy.selfBalancingStepPMF`. -/
lemma selfBalancingStepPMF_def (δ : ℝ) :
    selfBalancingStepPMF δ =
      PMF.ofFintype
        (fun b : Bool ↦
          cond b (stepProbNNReal δ : ℝ≥0∞) ((1 - stepProbNNReal δ : ℝ≥0) : ℝ≥0∞))
        (stepProbNNReal_sum δ) := rfl

/-- Pointwise evaluation formula for `Discrepancy.selfBalancingStepPMF`. -/
@[simp, grind =] lemma selfBalancingStepPMF_apply (δ : ℝ) (b : Bool) :
    selfBalancingStepPMF δ b =
      cond b (stepProbNNReal δ : ℝ≥0∞) ((1 - stepProbNNReal δ : ℝ≥0) : ℝ≥0∞) :=
  PMF.ofFintype_apply _ _

/-- Probability of sampling `true` under `Discrepancy.selfBalancingStepPMF`. -/
@[grind =] lemma toReal_selfBalancingStepPMF_true (δ : ℝ) :
    (selfBalancingStepPMF δ true).toReal = (1 - clipReal δ 1) / 2 := by
  simp

/-- Probability of sampling `false` under `Discrepancy.selfBalancingStepPMF`. -/
@[grind =] lemma toReal_selfBalancingStepPMF_false (δ : ℝ) :
    (selfBalancingStepPMF δ false).toReal = (1 + clipReal δ 1) / 2 := by
  have hp : stepProbNNReal δ ≤ 1 := stepProbNNReal_le_one δ
  simp only [selfBalancingStepPMF_apply, Bool.cond_false, ENNReal.coe_toReal,
    NNReal.coe_sub hp, NNReal.coe_one, coe_stepProbNNReal]
  ring

/-- Prefix Boolean distribution of the self-balancing walk after $t$ steps on
$w : \mathbb{N} \to \mathrm{Fin}\,m \to \mathbb{R}$ with threshold $c$. -/
noncomputable def selfBalancingWalkPrefixPMF (m : ℕ) (c : ℝ) (w : ℕ → Fin m → ℝ) :
    (t : ℕ) → PMF (Fin t → Bool)
  | 0 => PMF.pure Fin.elim0
  | t + 1 =>
    (selfBalancingWalkPrefixPMF m c w t).bind fun b ↦
      let S : Fin m → ℝ := fun i ↦ ∑ r : Fin t, signVecOfBool b r * w r.1 i
      let δ : ℝ := (∑ i : Fin m, S i * w t i) / c
      (selfBalancingStepPMF δ).map fun σ ↦ Fin.snoc b σ

/-- Base case $t = 0$ of `Discrepancy.selfBalancingWalkPrefixPMF`. -/
@[simp, grind =] lemma selfBalancingWalkPrefixPMF_zero (m : ℕ) (c : ℝ) (w : ℕ → Fin m → ℝ) :
    selfBalancingWalkPrefixPMF m c w 0 = PMF.pure Fin.elim0 := rfl

/-- Recursive step $t + 1$ of `Discrepancy.selfBalancingWalkPrefixPMF`. -/
lemma selfBalancingWalkPrefixPMF_succ (m : ℕ) (c : ℝ) (w : ℕ → Fin m → ℝ) (t : ℕ) :
    selfBalancingWalkPrefixPMF m c w (t + 1) =
      (selfBalancingWalkPrefixPMF m c w t).bind fun b ↦
        let S : Fin m → ℝ := fun i ↦ ∑ r : Fin t, signVecOfBool b r * w r.1 i
        let δ : ℝ := (∑ i : Fin m, S i * w t i) / c
        (selfBalancingStepPMF δ).map fun σ ↦ Fin.snoc b σ := rfl

private lemma fin_snoc_bool_eq_iff {t : ℕ} {b b₀ : Fin t → Bool} {σ σ₀ : Bool} :
    (Fin.snoc (α := fun _ ↦ Bool) b σ = Fin.snoc (α := fun _ ↦ Bool) b₀ σ₀) ↔
      (b = b₀ ∧ σ = σ₀) := by
  refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, ?_⟩, ?_⟩
  · simpa only [Fin.snoc_castSucc] using congr_fun h (Fin.castSucc i)
  · simpa only [Fin.snoc_last] using congr_fun h (Fin.last t)
  · rintro ⟨rfl, rfl⟩; rfl

/-- Pointwise mass formula for `Discrepancy.selfBalancingWalkPrefixPMF` at `Fin.snoc b σ`. -/
@[simp, grind =] lemma selfBalancingWalkPrefixPMF_snoc (m : ℕ) (c : ℝ) (w : ℕ → Fin m → ℝ)
    (t : ℕ) (b : Fin t → Bool) (σ : Bool) :
    selfBalancingWalkPrefixPMF m c w (t + 1) (Fin.snoc b σ) =
      selfBalancingWalkPrefixPMF m c w t b *
        selfBalancingStepPMF
          ((∑ i : Fin m, (∑ r : Fin t, signVecOfBool b r * w r.1 i) * w t i) / c) σ := by
  classical
  rw [selfBalancingWalkPrefixPMF_succ, PMF.bind_apply,
    tsum_eq_sum fun x h ↦ absurd (Finset.mem_univ x) h]
  refine (Finset.sum_eq_single b
      (fun b₀ _ hb₀ ↦ ?_) (fun hb ↦ absurd (Finset.mem_univ b) hb)).trans ?_
  · rw [PMF.map_apply, tsum_eq_sum fun x h ↦ absurd (Finset.mem_univ x) h]
    have hzero : (∑ σ₀ : Bool,
        @ite ℝ≥0∞ (Fin.snoc (α := fun _ ↦ Bool) b σ = Fin.snoc (α := fun _ ↦ Bool) b₀ σ₀)
          (Classical.propDecidable _)
          (selfBalancingStepPMF
            ((∑ i : Fin m, (∑ r : Fin t, signVecOfBool b₀ r * w r.1 i) * w t i) / c) σ₀)
          0) = 0 := by
      refine Finset.sum_eq_zero fun σ₀ _ ↦ ?_
      exact ite_eq_right' fun h ↦ hb₀ (fin_snoc_bool_eq_iff.mp h).1.symm
    exact mul_eq_zero_of_right _ hzero
  · dsimp only; congr 1
    rw [PMF.map_apply, tsum_eq_sum fun x h ↦ absurd (Finset.mem_univ x) h]
    refine (Finset.sum_eq_single σ (fun σ₀ _ hσ₀ ↦ ?_)
      (fun hσ ↦ absurd (Finset.mem_univ σ) hσ)).trans (by simp)
    exact ite_eq_right' fun h ↦ hσ₀ (fin_snoc_bool_eq_iff.mp h).2.symm

/-- Real-valued mass formula for `Discrepancy.selfBalancingWalkPrefixPMF` at `Fin.snoc b σ`. -/
lemma toReal_selfBalancingWalkPrefixPMF_snoc (m : ℕ) (c : ℝ) (w : ℕ → Fin m → ℝ)
    (t : ℕ) (b : Fin t → Bool) (σ : Bool) :
    (selfBalancingWalkPrefixPMF m c w (t + 1) (Fin.snoc b σ)).toReal =
      (selfBalancingWalkPrefixPMF m c w t b).toReal *
        (selfBalancingStepPMF
          ((∑ i : Fin m, (∑ r : Fin t, signVecOfBool b r * w r.1 i) * w t i) / c) σ).toReal := by
  rw [selfBalancingWalkPrefixPMF_snoc, ENNReal.toReal_mul]

/-- Zero-extension of a finite sequence $w : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$
to $\mathbb{N} \to \mathrm{Fin}\,m \to \mathbb{R}$. -/
def extendWalkSeq {m n : ℕ} (w : Fin n → Fin m → ℝ) (t : ℕ) : Fin m → ℝ :=
  if ht : t < n then w ⟨t, ht⟩ else 0

/-- Definitional formula for `Discrepancy.extendWalkSeq`. -/
lemma extendWalkSeq_def {m n : ℕ} (w : Fin n → Fin m → ℝ) (t : ℕ) :
    extendWalkSeq w t = if ht : t < n then w ⟨t, ht⟩ else 0 := rfl

@[simp, grind =] lemma extendWalkSeq_lt {m n : ℕ} (w : Fin n → Fin m → ℝ) {t : ℕ} (ht : t < n) :
    extendWalkSeq w t = w ⟨t, ht⟩ :=
  dite_eq_left ht

@[simp, grind =] lemma extendWalkSeq_ge {m n : ℕ} (w : Fin n → Fin m → ℝ) {t : ℕ} (ht : n ≤ t) :
    extendWalkSeq w t = 0 :=
  dite_eq_right (not_lt.mpr ht)

/-- Boolean sign-choice distribution of the self-balancing walk of horizon $n$ and dimension $m$
with threshold $c$ on $w : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$. -/
noncomputable def selfBalancingWalkBoolPMF (m n : ℕ) (c : ℝ)
    (w : Fin n → Fin m → ℝ) : PMF (Fin n → Bool) :=
  selfBalancingWalkPrefixPMF m c (extendWalkSeq w) n

/-- Definitional formula for `Discrepancy.selfBalancingWalkBoolPMF`. -/
lemma selfBalancingWalkBoolPMF_def (m n : ℕ) (c : ℝ) (w : Fin n → Fin m → ℝ) :
    selfBalancingWalkBoolPMF m n c w = selfBalancingWalkPrefixPMF m c (extendWalkSeq w) n := rfl

/-- Pointwise evaluation formula for `Discrepancy.selfBalancingWalkBoolPMF`. -/
@[simp, grind =] lemma selfBalancingWalkBoolPMF_apply (m n : ℕ) (c : ℝ)
    (w : Fin n → Fin m → ℝ) (b : Fin n → Bool) :
    selfBalancingWalkBoolPMF m n c w b = selfBalancingWalkPrefixPMF m c (extendWalkSeq w) n b := rfl

/-- Sign-vector distribution of the self-balancing walk of horizon $n$ and dimension $m$ with
threshold $c$ on $w : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$. -/
noncomputable def selfBalancingWalkPMF (m n : ℕ) (c : ℝ)
    (w : Fin n → Fin m → ℝ) : PMF (Fin n → ℝ) :=
  (selfBalancingWalkBoolPMF m n c w).map signVecOfBool

/-- Definitional formula for `Discrepancy.selfBalancingWalkPMF`. -/
lemma selfBalancingWalkPMF_def (m n : ℕ) (c : ℝ) (w : Fin n → Fin m → ℝ) :
    selfBalancingWalkPMF m n c w = (selfBalancingWalkBoolPMF m n c w).map signVecOfBool := rfl

/-- Pointwise evaluation formula for `Discrepancy.selfBalancingWalkPMF`. -/
@[simp, grind =] lemma selfBalancingWalkPMF_apply (m n : ℕ) (c : ℝ)
    (w : Fin n → Fin m → ℝ) (v : Fin n → ℝ) :
    selfBalancingWalkPMF m n c w v =
      ((selfBalancingWalkBoolPMF m n c w).map signVecOfBool) v := rfl

/-- Support characterization of `Discrepancy.selfBalancingWalkPMF`. -/
@[simp, grind =] lemma support_selfBalancingWalkPMF (m n : ℕ) (c : ℝ)
    (w : Fin n → Fin m → ℝ) :
    (selfBalancingWalkPMF m n c w).support =
      signVecOfBool '' (selfBalancingWalkBoolPMF m n c w).support :=
  PMF.support_map _ _

/-- Every vector in the support of `Discrepancy.selfBalancingWalkPMF` is a hypercube sign vector
in $\{-1, 1\}^n$. -/
theorem selfBalancingWalk_ae_isSignVector (m n : ℕ) (c : ℝ) (w : Fin n → Fin m → ℝ) :
    ∀ v ∈ (selfBalancingWalkPMF m n c w).support, IsSignVector v := by
  intro v hv
  rw [support_selfBalancingWalkPMF, Set.mem_image] at hv
  obtain ⟨b, _, rfl⟩ := hv
  exact isSignVector_signVecOfBool b

/-- Exact arithmetic operation count of the self-balancing walk on
$w : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$. -/
noncomputable def selfBalancingWalkOps {m n : ℕ} (w : Fin n → Fin m → ℝ) : ℕ :=
  have := Classical.propDecidable
  ∑ t : Fin n, (6 * (Finset.univ.filter fun i : Fin m ↦ w t i ≠ 0).card + 4)

/-- Explicit definitional formula for `Discrepancy.selfBalancingWalkOps`. -/
lemma selfBalancingWalkOps_def {m n : ℕ} (w : Fin n → Fin m → ℝ)
    [∀ t : Fin n, DecidablePred fun i : Fin m ↦ w t i ≠ 0] :
    selfBalancingWalkOps w =
      ∑ t : Fin n, (6 * (Finset.univ.filter fun i : Fin m ↦ w t i ≠ 0).card + 4) := by
  dsimp only [selfBalancingWalkOps]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hsub : ∀ p q : DecidablePred (fun i : Fin m ↦ w t i ≠ 0),
      @Finset.filter (Fin m) (fun i ↦ w t i ≠ 0) p Finset.univ =
        @Finset.filter (Fin m) (fun i ↦ w t i ≠ 0) q Finset.univ := fun p q ↦ by congr 1
  rw [hsub]

/-- Pointwise evaluation formula for `Discrepancy.selfBalancingWalkOps`. -/
@[simp, grind =] lemma selfBalancingWalkOps_apply {m n : ℕ} (w : Fin n → Fin m → ℝ)
    [∀ t : Fin n, DecidablePred fun i : Fin m ↦ w t i ≠ 0] :
    selfBalancingWalkOps w =
      ∑ t : Fin n, (6 * (Finset.univ.filter fun i : Fin m ↦ w t i ≠ 0).card + 4) :=
  selfBalancingWalkOps_def w

/-- Input-sparsity upper bound on `Discrepancy.selfBalancingWalkOps`: at most
$6\,\mathrm{nnz}(w) + 4n$ arithmetic operations. -/
theorem selfBalancingWalkOps_le {m n : ℕ} (w : Fin n → Fin m → ℝ)
    [∀ t : Fin n, DecidablePred fun i : Fin m ↦ w t i ≠ 0] :
    selfBalancingWalkOps w ≤
      6 * (∑ t : Fin n, (Finset.univ.filter fun i : Fin m ↦ w t i ≠ 0).card) + 4 * n := by
  rw [selfBalancingWalkOps_def, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm n 4]

end WalkDistribution

/-! ### Section 3: Two-Point Hoeffding Inequality -/

section Hoeffding

/-- Two-point Hoeffding exponential moment bound: for every $\delta \in [-1, 1]$ and
$u \in \mathbb{R}$,
$\frac{1 - \delta}{2} e^u + \frac{1 + \delta}{2} e^{-u} \le \exp(-\delta u + u^2 / 2)$. -/
theorem two_point_hoeffding_le {δ : ℝ} (hδ : |δ| ≤ 1) (u : ℝ) :
    ((1 - δ) / 2) * Real.exp u + ((1 + δ) / 2) * Real.exp (-u) ≤
      Real.exp (-δ * u + u ^ 2 / 2) := by
  obtain ⟨hδ_ge, hδ_le⟩ := abs_le.mp hδ
  rcases eq_or_lt_of_le hδ_le with rfl | hδ_lt_one
  · simp only [sub_self, zero_div, zero_mul, zero_add, one_add_one_eq_two,
      div_self (two_ne_zero (α := ℝ)), one_mul, neg_mul]
    exact Real.exp_le_exp.mpr (by linarith [sq_nonneg u])
  rcases eq_or_lt_of_le hδ_ge with rfl | hneg_one_lt_δ
  · simp only [sub_neg_eq_add, one_add_one_eq_two, div_self (two_ne_zero (α := ℝ)), one_mul,
      add_neg_cancel, zero_div, zero_mul, add_zero, neg_neg]
    exact Real.exp_le_exp.mpr (by linarith [sq_nonneg u])
  let p : ℝ := (1 - δ) / 2
  let q : ℝ := (1 + δ) / 2
  have hp : 0 < p := by dsimp only [p]; linarith
  have hq : 0 < q := by dsimp only [q]; linarith
  have hpq : p + q = 1 := by dsimp only [p, q]; ring
  have hqp : p - q = -δ := by dsimp only [p, q]; ring
  let g : ℝ → ℝ := fun x ↦ p * Real.exp x + q * Real.exp (-x)
  let dg : ℝ → ℝ := fun x ↦ p * Real.exp x - q * Real.exp (-x)
  have hg_pos : ∀ x : ℝ, 0 < g x := fun x ↦
    add_pos (mul_pos hp (Real.exp_pos x)) (mul_pos hq (Real.exp_pos (-x)))
  have hexp_neg : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := fun x ↦ by
    simpa [Function.comp_def, mul_neg_one] using
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  have hdg : ∀ x : ℝ, HasDerivAt g (dg x) x := fun x ↦ by
    simpa [g, dg, sub_eq_add_neg, mul_neg] using
      ((Real.hasDerivAt_exp x).const_mul p).fun_add ((hexp_neg x).const_mul q)
  have hddg : ∀ x : ℝ, HasDerivAt dg (g x) x := fun x ↦ by
    simpa [g, dg, sub_eq_add_neg, mul_neg] using
      ((Real.hasDerivAt_exp x).const_mul p).fun_sub ((hexp_neg x).const_mul q)
  let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - δ * x - Real.log (g x)
  let df : ℝ → ℝ := fun x ↦ x - δ - dg x / g x
  have hdf : ∀ x : ℝ, HasDerivAt f (df x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - δ * t) (x - δ) x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2).fun_sub ((hasDerivAt_id x).const_mul δ)
    exact h1.fun_sub ((hdg x).log (hg_pos x).ne')
  have hddf : ∀ x : ℝ, HasDerivAt df (1 - (g x * g x - dg x * dg x) / (g x) ^ 2) x := fun x ↦ by
    have hq := (hddg x).div (hdg x) (hg_pos x).ne'
    simpa [df] using ((hasDerivAt_id x).sub_const δ).fun_sub hq
  have hddf_nonneg : ∀ x : ℝ, 0 ≤ 1 - (g x * g x - dg x * dg x) / (g x) ^ 2 := fun x ↦ by
    have hg_ne : g x ≠ 0 := (hg_pos x).ne'
    have hsq : 1 - (g x * g x - dg x * dg x) / (g x) ^ 2 = (dg x) ^ 2 / (g x) ^ 2 := by
      field_simp [hg_ne]; ring
    rw [hsq]; exact div_nonneg (sq_nonneg (dg x)) (sq_nonneg (g x))
  have hdf_mono : Monotone df := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hab'
    · exact le_rfl
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope df
      (fun t ↦ 1 - (g t * g t - dg t * dg t) / (g t) ^ 2) hab'
      (fun t _ ↦ (hddf t).continuousAt.continuousWithinAt) (fun t _ ↦ hddf t)
    have hmul := mul_le_mul_of_nonneg_right (hc ▸ hddf_nonneg c) (sub_pos.mpr hab').le
    rw [zero_mul, div_mul_cancel₀ _ (sub_pos.mpr hab').ne'] at hmul
    linarith
  have hf0 : f 0 = 0 := by simp [f, g, hpq]
  have hdf0 : df 0 = 0 := by simp [df, g, dg, hpq, hqp]
  have hf_nonneg : 0 ≤ f u := by
    rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
    · obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope f df hu_neg
        (fun t _ ↦ (hdf t).continuousAt.continuousWithinAt) (fun t _ ↦ hdf t)
      have hslope : (0 - f u) / (0 - u) ≤ 0 := by
        have h1 : df c ≤ 0 := hdf0 ▸ hdf_mono hc_mem.2.le
        rw [hc, hf0] at h1; exact h1
      have hmul := mul_le_mul_of_nonneg_right hslope (sub_pos.mpr hu_neg).le
      rw [zero_mul, div_mul_cancel₀ _ (sub_pos.mpr hu_neg).ne'] at hmul
      linarith
    · exact hf0.ge
    · obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope f df hu_pos
        (fun t _ ↦ (hdf t).continuousAt.continuousWithinAt) (fun t _ ↦ hdf t)
      have hslope : 0 ≤ (f u - 0) / (u - 0) := by
        have h1 : 0 ≤ df c := hdf0 ▸ hdf_mono hc_mem.1.le
        rw [hc, hf0] at h1; exact h1
      have hmul := mul_le_mul_of_nonneg_right hslope (sub_pos.mpr hu_pos).le
      rw [zero_mul, div_mul_cancel₀ _ (sub_pos.mpr hu_pos).ne'] at hmul
      linarith
  have hlog : Real.log (g u) ≤ -δ * u + u ^ 2 / 2 := by
    dsimp only [f] at hf_nonneg; linarith
  calc
    ((1 - δ) / 2) * Real.exp u + ((1 + δ) / 2) * Real.exp (-u) = g u := rfl
    _ = Real.exp (Real.log (g u)) := (Real.exp_log (hg_pos u)).symm
    _ ≤ Real.exp (-δ * u + u ^ 2 / 2) := Real.exp_le_exp.mpr hlog

end Hoeffding

/-! ### Section 4: Stopped Exponential Potential Supermartingale -/

section StoppedExponential

/-- Prefix step inner product $\langle S_t, w_t \rangle$ along Boolean history `b` at step $t$. -/
def stepInner {m n : ℕ} (w : Fin n → Fin m → ℝ) (b : Fin n → Bool) (t : Fin n) : ℝ :=
  ∑ i : Fin m, (∑ r : Fin t,
    signVecOfBool b ⟨r.1, Nat.lt_trans r.2 t.2⟩ *
      w ⟨r.1, Nat.lt_trans r.2 t.2⟩ i) * w t i

/-- Definitional formula for `Discrepancy.stepInner`. -/
lemma stepInner_def {m n : ℕ} (w : Fin n → Fin m → ℝ) (b : Fin n → Bool) (t : Fin n) :
    stepInner w b t = ∑ i : Fin m, (∑ r : Fin t,
      signVecOfBool b ⟨r.1, Nat.lt_trans r.2 t.2⟩ *
        w ⟨r.1, Nat.lt_trans r.2 t.2⟩ i) * w t i := rfl

/-- Pointwise evaluation formula for `Discrepancy.stepInner`. -/
@[simp, grind =] lemma stepInner_apply {m n : ℕ} (w : Fin n → Fin m → ℝ)
    (b : Fin n → Bool) (t : Fin n) :
    stepInner w b t = ∑ i : Fin m, (∑ r : Fin t,
      signVecOfBool b ⟨r.1, Nat.lt_trans r.2 t.2⟩ *
        w ⟨r.1, Nat.lt_trans r.2 t.2⟩ i) * w t i := rfl

/-- Predicate that all prefix step inner products of history `b` lie in `[-c, c]`. -/
def GoodWalkPred {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ) (b : Fin n → Bool) : Prop :=
  ∀ t : Fin n, |stepInner w b t| ≤ c

noncomputable instance instDecidableGoodWalkPred {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ)
    (b : Fin n → Bool) : Decidable (GoodWalkPred c w b) :=
  inferInstanceAs (Decidable (∀ t : Fin n, |stepInner w b t| ≤ c))

/-- Explicit definitional formula for `Discrepancy.GoodWalkPred`. -/
lemma goodWalkPred_def {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ) (b : Fin n → Bool) :
    GoodWalkPred c w b = ∀ t : Fin n, |stepInner w b t| ≤ c := rfl

/-- Characterization of `Discrepancy.GoodWalkPred`. -/
@[simp, grind =] lemma goodWalkPred_iff {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ)
    (b : Fin n → Bool) :
    GoodWalkPred c w b ↔ ∀ t : Fin n, |stepInner w b t| ≤ c := Iff.rfl

/-- Stopped exponential potential for test vector $\theta \in \mathbb{R}^m$, parameter
$\lambda \in \mathbb{R}$, threshold $c$, and input sequence $w : \mathrm{Fin}\,n \to
\mathrm{Fin}\,m \to \mathbb{R}$: equals $\exp(\lambda \langle S_n, \theta \rangle)$ on
histories $b$ whose prefix inner products $|\langle S_t, w_t \rangle| \le c$ hold for all
$t < n$, and $0$ otherwise. -/
noncomputable def stoppedExp {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ)
    (θ : Fin m → ℝ) (lam : ℝ) (b : Fin n → Bool) : ℝ :=
  @ite ℝ (GoodWalkPred c w b) (Classical.propDecidable _)
    (Real.exp (lam * ∑ i : Fin m, (∑ t : Fin n, signVecOfBool b t * w t i) * θ i)) 0

/-- Explicit definitional formula for `Discrepancy.stoppedExp`. -/
lemma stoppedExp_def {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ)
    (θ : Fin m → ℝ) (lam : ℝ) (b : Fin n → Bool) [Decidable (GoodWalkPred c w b)] :
    stoppedExp c w θ lam b =
      if GoodWalkPred c w b
      then Real.exp (lam * ∑ i : Fin m, (∑ t : Fin n, signVecOfBool b t * w t i) * θ i)
      else 0 := by
  dsimp only [stoppedExp]; congr 1

/-- Pointwise evaluation formula for `Discrepancy.stoppedExp`. -/
@[simp, grind =] lemma stoppedExp_apply {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ)
    (θ : Fin m → ℝ) (lam : ℝ) (b : Fin n → Bool) [Decidable (GoodWalkPred c w b)] :
    stoppedExp c w θ lam b =
      if GoodWalkPred c w b
      then Real.exp (lam * ∑ i : Fin m, (∑ t : Fin n, signVecOfBool b t * w t i) * θ i)
      else 0 :=
  stoppedExp_def c w θ lam b

/-- `Discrepancy.stoppedExp` is everywhere nonnegative. -/
lemma stoppedExp_nonneg {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ)
    (θ : Fin m → ℝ) (lam : ℝ) (b : Fin n → Bool) :
    0 ≤ stoppedExp c w θ lam b := by
  dsimp only [stoppedExp]; split_ifs <;> positivity

private lemma stoppedExp_eq_exp {m n : ℕ} {c : ℝ} {w : Fin n → Fin m → ℝ}
    (θ : Fin m → ℝ) (lam : ℝ) {b : Fin n → Bool} (hb : GoodWalkPred c w b) :
    stoppedExp c w θ lam b =
      Real.exp (lam * ∑ i : Fin m, (∑ t : Fin n, signVecOfBool b t * w t i) * θ i) :=
  ite_eq_left' hb

private lemma stoppedExp_eq_zero {m n : ℕ} {c : ℝ} {w : Fin n → Fin m → ℝ}
    (θ : Fin m → ℝ) (lam : ℝ) {b : Fin n → Bool} (hb : ¬ GoodWalkPred c w b) :
    stoppedExp c w θ lam b = 0 :=
  ite_eq_right' hb

private noncomputable def walkBackVec (m n : ℕ) (c : ℝ) (w : Fin n → Fin m → ℝ)
    (θ : Fin m → ℝ) : ℕ → Fin m → ℝ
  | 0 => θ
  | d + 1 =>
    let v := walkBackVec m n c w θ d
    if ht : n - (d + 1) < n then
      let wt := w ⟨n - (d + 1), ht⟩
      let ip := ∑ i : Fin m, wt i * v i
      fun i ↦ v i - (ip / c) * wt i
    else v

private lemma walkBackVec_zero (m n : ℕ) (c : ℝ) (w : Fin n → Fin m → ℝ) (θ : Fin m → ℝ) :
    walkBackVec m n c w θ 0 = θ := rfl

private lemma walkBackVec_step {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ) (θ : Fin m → ℝ)
    {t : ℕ} (ht : t < n) :
    walkBackVec m n c w θ (n - t) =
      let v := walkBackVec m n c w θ (n - (t + 1))
      let ip := ∑ i : Fin m, w ⟨t, ht⟩ i * v i
      fun i ↦ v i - (ip / c) * w ⟨t, ht⟩ i := by
  have hsub : n - t = (n - (t + 1)) + 1 := by omega
  have hidx : n - ((n - (t + 1)) + 1) = t := by omega
  rw [hsub, walkBackVec]; dsimp only
  split_ifs with hlt
  · rw [show (⟨n - ((n - (t + 1)) + 1), hlt⟩ : Fin n) = ⟨t, ht⟩ from Fin.ext hidx]
  · rw [hidx] at hlt; exact absurd ht hlt

private lemma walkBackVec_sq_sum_le {m n : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (w : Fin n → Fin m → ℝ) (θ : Fin m → ℝ) (lam : ℝ)
    {t : ℕ} (ht : t < n) (hw_t : ∑ i : Fin m, (w ⟨t, ht⟩ i) ^ 2 ≤ 1) :
    let u := walkBackVec m n c w θ (n - (t + 1))
    let u' := walkBackVec m n c w θ (n - t)
    let ip := ∑ i : Fin m, w ⟨t, ht⟩ i * u i
    (lam * ip) ^ 2 / 2 ≤
      (lam ^ 2 * c / 2) * (∑ i : Fin m, (u i) ^ 2) -
        (lam ^ 2 * c / 2) * (∑ i : Fin m, (u' i) ^ 2) := by
  intro u u' ip
  have hu' : ∀ i : Fin m, u' i = u i - (ip / c) * w ⟨t, ht⟩ i :=
    fun i ↦ congr_fun (walkBackVec_step c w θ ht) i
  have hexpand : ∑ i : Fin m, (u' i) ^ 2 =
      (∑ i : Fin m, (u i) ^ 2) - 2 * (ip / c) * ip +
        (ip / c) ^ 2 * (∑ i : Fin m, (w ⟨t, ht⟩ i) ^ 2) := by
    have hpt : ∀ i : Fin m, (u' i) ^ 2 =
        (u i) ^ 2 - (2 * (ip / c)) * (w ⟨t, ht⟩ i * u i) +
          (ip / c) ^ 2 * (w ⟨t, ht⟩ i) ^ 2 := fun i ↦ by rw [hu' i]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hle1 : ∑ i : Fin m, (u' i) ^ 2 ≤
      (∑ i : Fin m, (u i) ^ 2) - 2 * (ip / c) * ip + (ip / c) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hw_t (sq_nonneg (ip / c))]
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hdiv_sq : ip ^ 2 / c ^ 2 ≤ ip ^ 2 / c :=
    div_le_div_of_nonneg_left (sq_nonneg ip) hc_pos (by nlinarith)
  have hle2 : ip ^ 2 / c ≤ (∑ i : Fin m, (u i) ^ 2) - (∑ i : Fin m, (u' i) ^ 2) := by
    have hid : 2 * (ip / c) * ip - (ip / c) ^ 2 = 2 * (ip ^ 2 / c) - ip ^ 2 / c ^ 2 := by ring
    linarith
  have hmul2 := mul_le_mul_of_nonneg_left hle2 (by positivity : 0 ≤ lam ^ 2 * c / 2)
  have hsimp : (lam ^ 2 * c / 2) * (ip ^ 2 / c) = (lam * ip) ^ 2 / 2 := by
    field_simp [hc_pos.ne']
  linarith

private def walkPrefixSum {m : ℕ} (w : ℕ → Fin m → ℝ) {k : ℕ}
    (b : Fin k → Bool) (i : Fin m) : ℝ :=
  ∑ r : Fin k, signVecOfBool b r * w r.1 i

private lemma walkPrefixSum_snoc {m : ℕ} (w : ℕ → Fin m → ℝ) {t : ℕ}
    (b : Fin t → Bool) (σ : Bool) (i : Fin m) :
    walkPrefixSum w (Fin.snoc b σ) i =
      walkPrefixSum w b i + (if σ then (1 : ℝ) else -1) * w t i := by
  rw [walkPrefixSum, Fin.sum_univ_castSucc, walkPrefixSum]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private def walkGoodPrefix {m : ℕ} (c : ℝ) (w : ℕ → Fin m → ℝ) :
    (k : ℕ) → (Fin k → Bool) → Prop
  | 0, _ => True
  | k + 1, b =>
    walkGoodPrefix c w k (fun r ↦ b (Fin.castSucc r)) ∧
      |∑ i : Fin m, walkPrefixSum w (fun r ↦ b (Fin.castSucc r)) i * w k i| ≤ c

private lemma walkGoodPrefix_snoc {m : ℕ} (c : ℝ) (w : ℕ → Fin m → ℝ) {t : ℕ}
    (b : Fin t → Bool) (σ : Bool) :
    walkGoodPrefix c w (t + 1) (Fin.snoc b σ) ↔
      walkGoodPrefix c w t b ∧ |∑ i : Fin m, walkPrefixSum w b i * w t i| ≤ c := by
  have hinit : (fun r : Fin t ↦ Fin.snoc (α := fun _ ↦ Bool) b σ (Fin.castSucc r)) = b :=
    funext fun r ↦ by simp only [Fin.snoc_castSucc]
  rw [walkGoodPrefix, hinit]

private lemma walkGoodPrefix_iff_aux {m : ℕ} (c : ℝ) (w : ℕ → Fin m → ℝ) :
    ∀ (k : ℕ) (b : Fin k → Bool),
      walkGoodPrefix c w k b ↔
        ∀ s : Fin k, |∑ i : Fin m, (∑ r : Fin s,
          signVecOfBool b ⟨r.1, Nat.lt_trans r.2 s.2⟩ * w r.1 i) * w s.1 i| ≤ c
  | 0, _ => by simp [walkGoodPrefix]
  | k + 1, b => by
    rw [walkGoodPrefix, walkGoodPrefix_iff_aux c w k (fun r ↦ b (Fin.castSucc r)),
      Fin.forall_fin_succ']
    simp only [signVecOfBool_apply, walkPrefixSum, Fin.val_castSucc, Fin.val_last]
    exact Iff.rfl

private lemma walkGoodPrefix_iff {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ)
    (b : Fin n → Bool) :
    walkGoodPrefix c (extendWalkSeq w) n b ↔ GoodWalkPred c w b := by
  rw [walkGoodPrefix_iff_aux]
  refine forall_congr' fun t ↦ ?_
  have hsum : (∑ i : Fin m, (∑ r : Fin t,
      signVecOfBool b ⟨r.1, Nat.lt_trans r.2 t.2⟩ * extendWalkSeq w r.1 i) *
      extendWalkSeq w t.1 i) = stepInner w b t := by
    rw [extendWalkSeq_lt w t.2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [extendWalkSeq_lt w (Nat.lt_trans r.2 t.2)]
  rw [hsum]

private noncomputable def walkPot {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ)
    (θ : Fin m → ℝ) (lam : ℝ) (k : ℕ) (b : Fin k → Bool) : ℝ :=
  @ite ℝ (walkGoodPrefix c (extendWalkSeq w) k b) (Classical.propDecidable _)
    (Real.exp (lam * (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i *
        walkBackVec m n c w θ (n - k) i) -
      (lam ^ 2 * c / 2) * (∑ i : Fin m, (walkBackVec m n c w θ (n - k) i) ^ 2))) 0

private lemma walkPot_eq_exp {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ)
    (θ : Fin m → ℝ) (lam : ℝ) (k : ℕ) (b : Fin k → Bool)
    (hb : walkGoodPrefix c (extendWalkSeq w) k b) :
    walkPot c w θ lam k b =
      Real.exp (lam * (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i *
          walkBackVec m n c w θ (n - k) i) -
        (lam ^ 2 * c / 2) * (∑ i : Fin m, (walkBackVec m n c w θ (n - k) i) ^ 2)) :=
  ite_eq_left' hb

private lemma walkPot_eq_zero {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ)
    (θ : Fin m → ℝ) (lam : ℝ) (k : ℕ) (b : Fin k → Bool)
    (hb : ¬ walkGoodPrefix c (extendWalkSeq w) k b) :
    walkPot c w θ lam k b = 0 :=
  ite_eq_right' hb

private lemma walkPot_nonneg {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ)
    (θ : Fin m → ℝ) (lam : ℝ) (k : ℕ) (b : Fin k → Bool) :
    0 ≤ walkPot c w θ lam k b := by
  dsimp only [walkPot]; split_ifs <;> positivity

private lemma walkPot_zero_le {m n : ℕ} {c : ℝ} (hc : 1 ≤ c) (w : Fin n → Fin m → ℝ)
    (θ : Fin m → ℝ) (lam : ℝ) (b : Fin 0 → Bool) :
    walkPot c w θ lam 0 b ≤ 1 := by
  rw [walkPot_eq_exp c w θ lam 0 b trivial]
  have hsum0 : ∀ i : Fin m, walkPrefixSum (extendWalkSeq w) b i = 0 := fun i ↦ by
    simp [walkPrefixSum]
  have hneg : lam * (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i *
      walkBackVec m n c w θ (n - 0) i) -
      (lam ^ 2 * c / 2) * (∑ i : Fin m, (walkBackVec m n c w θ (n - 0) i) ^ 2) ≤ 0 := by
    simp only [hsum0, zero_mul, Finset.sum_const_zero, mul_zero, zero_sub, neg_nonpos]
    exact mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg lam) (zero_le_one.trans hc)) zero_le_two)
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  exact Real.exp_le_one_iff.mpr hneg

private lemma walkPot_snoc_eq {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ)
    (θ : Fin m → ℝ) (lam : ℝ) {t : ℕ} (ht : t < n) (b : Fin t → Bool) (σ : Bool)
    (hgp : walkGoodPrefix c (extendWalkSeq w) (t + 1) (Fin.snoc b σ)) :
    let u := walkBackVec m n c w θ (n - (t + 1))
    let ip := ∑ i : Fin m, w ⟨t, ht⟩ i * u i
    let base := lam * (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i * u i) -
      (lam ^ 2 * c / 2) * (∑ i : Fin m, (u i) ^ 2)
    walkPot c w θ lam (t + 1) (Fin.snoc b σ) =
      Real.exp base * Real.exp ((if σ then (1 : ℝ) else -1) * (lam * ip)) := by
  intro u ip base
  rw [walkPot_eq_exp c w θ lam (t + 1) (Fin.snoc b σ) hgp, ← Real.exp_add]
  congr 1
  have hwt_eq : extendWalkSeq w t = w ⟨t, ht⟩ := extendWalkSeq_lt w ht
  have hsum : (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) (Fin.snoc b σ) i * u i) =
      (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i * u i) +
        (if σ then (1 : ℝ) else -1) * ip := by
    simp_rw [walkPrefixSum_snoc, hwt_eq, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
    rfl
  rw [hsum]; dsimp only [base, u, ip]; ring

private lemma walkPot_step_le {m n : ℕ} {c : ℝ} (hc : 1 ≤ c) (w : Fin n → Fin m → ℝ)
    (θ : Fin m → ℝ) (lam : ℝ) {t : ℕ} (ht : t < n)
    (hw_t : ∑ i : Fin m, (w ⟨t, ht⟩ i) ^ 2 ≤ 1) (b : Fin t → Bool) :
    let δ : ℝ := (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i * extendWalkSeq w t i) / c
    (selfBalancingStepPMF δ true).toReal * walkPot c w θ lam (t + 1) (Fin.snoc b true) +
      (selfBalancingStepPMF δ false).toReal * walkPot c w θ lam (t + 1) (Fin.snoc b false) ≤
        walkPot c w θ lam t b := by
  intro δ
  by_cases hgood : walkGoodPrefix c (extendWalkSeq w) t b ∧
      |∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i * extendWalkSeq w t i| ≤ c
  · obtain ⟨hgp, hip_le⟩ := hgood
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
    have hδ_le : |δ| ≤ 1 := by
      rw [abs_div, abs_of_pos hc_pos]
      exact div_le_one_of_le₀ hip_le hc_pos.le
    rw [toReal_selfBalancingStepPMF_true, toReal_selfBalancingStepPMF_false,
      clipReal_eq_self hδ_le]
    let u := walkBackVec m n c w θ (n - (t + 1))
    let u' := walkBackVec m n c w θ (n - t)
    let wt := w ⟨t, ht⟩
    let ip := ∑ i : Fin m, wt i * u i
    have hwt_eq : extendWalkSeq w t = wt := extendWalkSeq_lt w ht
    have hu'_pt : ∀ i : Fin m, u' i = u i - (ip / c) * wt i :=
      fun i ↦ congr_fun (walkBackVec_step c w θ ht) i
    have hsnoc_true : walkGoodPrefix c (extendWalkSeq w) (t + 1) (Fin.snoc b true) :=
      (walkGoodPrefix_snoc c (extendWalkSeq w) b true).mpr ⟨hgp, hip_le⟩
    have hsnoc_false : walkGoodPrefix c (extendWalkSeq w) (t + 1) (Fin.snoc b false) :=
      (walkGoodPrefix_snoc c (extendWalkSeq w) b false).mpr ⟨hgp, hip_le⟩
    rw [walkPot_snoc_eq c w θ lam ht b true hsnoc_true,
      walkPot_snoc_eq c w θ lam ht b false hsnoc_false]
    have h1 : (if true = true then (1 : ℝ) else -1) = 1 := ite_eq_left' rfl
    have h2 : (if false = true then (1 : ℝ) else -1) = -1 := ite_eq_right' Bool.false_ne_true
    rw [h1, one_mul, h2, neg_mul]
    set base : ℝ := lam * (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i * u i) -
      (lam ^ 2 * c / 2) * (∑ i : Fin m, (u i) ^ 2)
    have h1m : -(1 * (lam * ∑ i : Fin m, w ⟨t, ht⟩ i * u i)) = -(lam * ip) := by
      dsimp only [ip, wt]; ring
    rw [h1m]
    have hfactor :
        ((1 - δ) / 2) * (Real.exp base * Real.exp (lam * ∑ i : Fin m, w ⟨t, ht⟩ i * u i)) +
          ((1 + δ) / 2) * (Real.exp base * Real.exp (-(lam * ip))) =
        Real.exp base * (((1 - δ) / 2) * Real.exp (lam * ip) +
          ((1 + δ) / 2) * Real.exp (-(lam * ip))) := by
      dsimp only [ip, wt]; ring
    rw [hfactor]
    refine (mul_le_mul_of_nonneg_left (two_point_hoeffding_le hδ_le (lam * ip))
      (Real.exp_pos base).le).trans ?_
    rw [← Real.exp_add, walkPot_eq_exp c w θ lam t b hgp]
    refine Real.exp_le_exp.mpr ?_
    have hcross : lam * (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i * u i) - δ * (lam * ip) =
        lam * (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i * u' i) := by
      have hδ_ip : δ * (lam * ip) =
          lam * (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i * ((ip / c) * wt i)) := by
        dsimp only [δ]; rw [hwt_eq]
        have hmul_sum : (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i * ((ip / c) * wt i)) =
            (ip / c) * ∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i * wt i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        rw [hmul_sum]; ring
      rw [hδ_ip, ← mul_sub]; congr 1; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hu'_pt i]; ring
    have hnorm := walkBackVec_sq_sum_le hc w θ lam ht hw_t
    dsimp only [base, u, u', ip] at hcross hnorm ⊢
    linarith
  · have hnt : ¬ walkGoodPrefix c (extendWalkSeq w) (t + 1) (Fin.snoc b true) := by
      rwa [walkGoodPrefix_snoc]
    have hnf : ¬ walkGoodPrefix c (extendWalkSeq w) (t + 1) (Fin.snoc b false) := by
      rwa [walkGoodPrefix_snoc]
    rw [walkPot_eq_zero c w θ lam (t + 1) (Fin.snoc b true) hnt,
      walkPot_eq_zero c w θ lam (t + 1) (Fin.snoc b false) hnf, mul_zero, mul_zero, add_zero]
    exact walkPot_nonneg c w θ lam t b

private def finSnocEquiv (t : ℕ) : (Fin t → Bool) × Bool ≃ (Fin (t + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun b := (fun i ↦ b (Fin.castSucc i), b (Fin.last t))
  left_inv p := by ext i <;> simp
  right_inv b := by
    ext i; induction i using Fin.lastCases with | cast j => simp | last => simp

private lemma sum_prefixPMF_succ_eq {m : ℕ} (c : ℝ) (w : ℕ → Fin m → ℝ) (t : ℕ)
    (f : (Fin (t + 1) → Bool) → ℝ) :
    ∑ b' : Fin (t + 1) → Bool, (selfBalancingWalkPrefixPMF m c w (t + 1) b').toReal * f b' =
      ∑ b : Fin t → Bool, (selfBalancingWalkPrefixPMF m c w t b).toReal *
        ((selfBalancingStepPMF
            ((∑ i : Fin m, (∑ r : Fin t, signVecOfBool b r * w r.1 i) * w t i) / c) true).toReal *
            f (Fin.snoc b true) +
          (selfBalancingStepPMF
            ((∑ i : Fin m, (∑ r : Fin t, signVecOfBool b r * w r.1 i) * w t i) / c) false).toReal *
            f (Fin.snoc b false)) := by
  rw [← Fintype.sum_equiv (finSnocEquiv t)
    (fun p : (Fin t → Bool) × Bool ↦
      (selfBalancingWalkPrefixPMF m c w (t + 1) (Fin.snoc p.1 p.2)).toReal *
        f (Fin.snoc p.1 p.2))
    (fun b' : Fin (t + 1) → Bool ↦
      (selfBalancingWalkPrefixPMF m c w (t + 1) b').toReal * f b')
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_bool, toReal_selfBalancingWalkPrefixPMF_snoc,
    toReal_selfBalancingWalkPrefixPMF_snoc]
  ring

private lemma sum_prefixPMF_walkPot_le {m n : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (w : Fin n → Fin m → ℝ) (hw : ∀ t : Fin n, ∑ i : Fin m, (w t i) ^ 2 ≤ 1)
    (θ : Fin m → ℝ) (lam : ℝ) :
    ∀ k : ℕ, k ≤ n →
      ∑ b : Fin k → Bool,
        (selfBalancingWalkPrefixPMF m c (extendWalkSeq w) k b).toReal *
          walkPot c w θ lam k b ≤ 1
  | 0, _ => by
    have huniq : ∀ b : Fin 0 → Bool, b = Fin.elim0 := fun b ↦ Subsingleton.elim b Fin.elim0
    rw [Finset.sum_eq_single Fin.elim0 (fun b _ hb ↦ absurd (huniq b) hb)
      (fun h ↦ absurd (Finset.mem_univ Fin.elim0) h)]
    simp only [selfBalancingWalkPrefixPMF_zero, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    exact walkPot_zero_le hc w θ lam Fin.elim0
  | k + 1, hk => by
    have hk_lt : k < n := hk
    rw [sum_prefixPMF_succ_eq]
    have hstep : ∑ b : Fin k → Bool,
        (selfBalancingWalkPrefixPMF m c (extendWalkSeq w) k b).toReal *
          ((selfBalancingStepPMF
              ((∑ i : Fin m, (∑ r : Fin k, signVecOfBool b r * extendWalkSeq w r.1 i) *
                extendWalkSeq w k i) / c) true).toReal *
              walkPot c w θ lam (k + 1) (Fin.snoc b true) +
            (selfBalancingStepPMF
              ((∑ i : Fin m, (∑ r : Fin k, signVecOfBool b r * extendWalkSeq w r.1 i) *
                extendWalkSeq w k i) / c) false).toReal *
              walkPot c w θ lam (k + 1) (Fin.snoc b false)) ≤
        ∑ b : Fin k → Bool,
          (selfBalancingWalkPrefixPMF m c (extendWalkSeq w) k b).toReal *
            walkPot c w θ lam k b :=
      Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
        (walkPot_step_le hc w θ lam hk_lt (hw ⟨k, hk_lt⟩) b) ENNReal.toReal_nonneg
    exact hstep.trans (sum_prefixPMF_walkPot_le hc w hw θ lam k (Nat.le_of_lt hk_lt))

/-- Stopped exponential potential supermartingale inequality (`[LSS22]`): for $c \ge 1$,
$\|w_t\|_2^2 \le 1$ for all $t < n$, any test vector $\theta \in \mathbb{R}^m$, and any
$\lambda \in \mathbb{R}$,
$\mathbb{E}[\mathrm{stoppedExp}(c, w, \theta, \lambda)] \le
\exp\bigl(\frac{\lambda^2 c}{2} \sum_{i=0}^{m-1} \theta_i^2\bigr)$. -/
theorem sum_selfBalancingWalk_stoppedExp_le {m n : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (w : Fin n → Fin m → ℝ) (hw : ∀ t : Fin n, ∑ i : Fin m, (w t i) ^ 2 ≤ 1)
    (θ : Fin m → ℝ) (lam : ℝ) :
    ∑ b : Fin n → Bool, (selfBalancingWalkBoolPMF m n c w b).toReal * stoppedExp c w θ lam b ≤
      Real.exp (lam ^ 2 * c / 2 * ∑ i : Fin m, (θ i) ^ 2) := by
  have hpot := sum_prefixPMF_walkPot_le hc w hw θ lam n le_rfl
  have hmul := mul_le_mul_of_nonneg_right hpot
    (Real.exp_pos (lam ^ 2 * c / 2 * ∑ i : Fin m, (θ i) ^ 2)).le
  rw [one_mul, Finset.sum_mul] at hmul
  simp_rw [mul_assoc, ← selfBalancingWalkBoolPMF_apply] at hmul
  refine le_of_eq_of_le (Finset.sum_congr rfl fun b _ ↦ ?_) hmul
  congr 1
  rcases Classical.em (GoodWalkPred c w b) with hb | hb
  · have hgp : walkGoodPrefix c (extendWalkSeq w) n b := (walkGoodPrefix_iff c w b).mpr hb
    rw [stoppedExp_eq_exp θ lam hb, walkPot_eq_exp c w θ lam n b hgp, ← Real.exp_add]
    congr 1; simp only [Nat.sub_self, walkBackVec_zero]
    have hsum : (∑ i : Fin m, walkPrefixSum (extendWalkSeq w) b i * θ i) =
        ∑ i : Fin m, (∑ t : Fin n, signVecOfBool b t * w t i) * θ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [extendWalkSeq_lt w t.2]
    rw [hsum]; ring
  · have hngp : ¬ walkGoodPrefix c (extendWalkSeq w) n b := by rwa [walkGoodPrefix_iff c w b]
    rw [stoppedExp_eq_zero θ lam hb, walkPot_eq_zero c w θ lam n b hngp, zero_mul]

/-- Unit-ball specialization of `Discrepancy.sum_selfBalancingWalk_stoppedExp_le` when
$\sum_{i=0}^{m-1} \theta_i^2 \le 1$. -/
theorem sum_selfBalancingWalk_stoppedExp_le_one {m n : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (w : Fin n → Fin m → ℝ) (hw : ∀ t : Fin n, ∑ i : Fin m, (w t i) ^ 2 ≤ 1)
    {θ : Fin m → ℝ} (hθ : ∑ i : Fin m, (θ i) ^ 2 ≤ 1) (lam : ℝ) :
    ∑ b : Fin n → Bool, (selfBalancingWalkBoolPMF m n c w b).toReal * stoppedExp c w θ lam b ≤
      Real.exp (lam ^ 2 * c / 2) :=
  (sum_selfBalancingWalk_stoppedExp_le hc w hw θ lam).trans
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hθ))

end StoppedExponential

/-! ### Section 5: High-Probability Online Komlós Discrepancy Theorem -/

section MainTheorem

private lemma sum_prefixPMF_prefix_eq {m : ℕ} (c : ℝ) (w : ℕ → Fin m → ℝ) :
    ∀ (n : ℕ) (t : Fin n) (f : (Fin t.1 → Bool) → ℝ),
      ∑ b : Fin n → Bool,
        (selfBalancingWalkPrefixPMF m c w n b).toReal *
          f (fun r : Fin t.1 ↦ b ⟨r.1, Nat.lt_trans r.2 t.2⟩) =
      ∑ b₀ : Fin t.1 → Bool, (selfBalancingWalkPrefixPMF m c w t.1 b₀).toReal * f b₀
  | 0, t, _ => t.elim0
  | n + 1, t, f => by
    rcases Fin.eq_castSucc_or_eq_last t with ⟨t', rfl⟩ | rfl
    · rw [sum_prefixPMF_succ_eq]
      have hstep : ∀ b : Fin n → Bool,
          ((selfBalancingStepPMF
              ((∑ i : Fin m, (∑ r : Fin n, signVecOfBool b r * w r.1 i) * w n i) / c)
              true).toReal *
              f (fun r : Fin (Fin.castSucc t').1 ↦ Fin.snoc (α := fun _ ↦ Bool) b true
                ⟨r.1, Nat.lt_trans r.2 (Fin.castSucc t').2⟩) +
            (selfBalancingStepPMF
              ((∑ i : Fin m, (∑ r : Fin n, signVecOfBool b r * w r.1 i) * w n i) / c)
              false).toReal *
              f (fun r : Fin (Fin.castSucc t').1 ↦ Fin.snoc (α := fun _ ↦ Bool) b false
                ⟨r.1, Nat.lt_trans r.2 (Fin.castSucc t').2⟩)) =
          f (fun r : Fin (Fin.castSucc t').1 ↦ b ⟨r.1, Nat.lt_trans r.2 t'.2⟩) := by
        intro b
        have hbt : (fun r : Fin (Fin.castSucc t').1 ↦ Fin.snoc (α := fun _ ↦ Bool) b true
            ⟨r.1, Nat.lt_trans r.2 (Fin.castSucc t').2⟩) =
            (fun r : Fin (Fin.castSucc t').1 ↦ b ⟨r.1, Nat.lt_trans r.2 t'.2⟩) := by
          ext r
          change Fin.snoc (α := fun _ ↦ Bool) b true
            (Fin.castSucc ⟨r.1, Nat.lt_trans r.2 t'.2⟩) = b ⟨r.1, Nat.lt_trans r.2 t'.2⟩
          exact Fin.snoc_castSucc _ _ _
        have hbf : (fun r : Fin (Fin.castSucc t').1 ↦ Fin.snoc (α := fun _ ↦ Bool) b false
            ⟨r.1, Nat.lt_trans r.2 (Fin.castSucc t').2⟩) =
            (fun r : Fin (Fin.castSucc t').1 ↦ b ⟨r.1, Nat.lt_trans r.2 t'.2⟩) := by
          ext r
          change Fin.snoc (α := fun _ ↦ Bool) b false
            (Fin.castSucc ⟨r.1, Nat.lt_trans r.2 t'.2⟩) = b ⟨r.1, Nat.lt_trans r.2 t'.2⟩
          exact Fin.snoc_castSucc _ _ _
        rw [hbt, hbf, toReal_selfBalancingStepPMF_true, toReal_selfBalancingStepPMF_false]
        ring
      simp_rw [hstep]
      exact sum_prefixPMF_prefix_eq c w n t' f
    · rw [sum_prefixPMF_succ_eq]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hbt : (fun r : Fin (Fin.last n).1 ↦ Fin.snoc (α := fun _ ↦ Bool) b true
          ⟨r.1, Nat.lt_trans r.2 (Fin.last n).2⟩) = b := by
        ext r; change Fin.snoc (α := fun _ ↦ Bool) b true (Fin.castSucc r) = b r
        exact Fin.snoc_castSucc _ _ _
      have hbf : (fun r : Fin (Fin.last n).1 ↦ Fin.snoc (α := fun _ ↦ Bool) b false
          ⟨r.1, Nat.lt_trans r.2 (Fin.last n).2⟩) = b := by
        ext r; change Fin.snoc (α := fun _ ↦ Bool) b false (Fin.castSucc r) = b r
        exact Fin.snoc_castSucc _ _ _
      rw [hbt, hbf, toReal_selfBalancingStepPMF_true, toReal_selfBalancingStepPMF_false]
      have hlin :
          (selfBalancingWalkPrefixPMF m c w n b).toReal *
            ((1 - clipReal ((∑ i : Fin m, (∑ r : Fin n, signVecOfBool b r * w r.1 i) * w n i) / c)
                1) / 2 * f b +
              (1 + clipReal ((∑ i : Fin m, (∑ r : Fin n, signVecOfBool b r * w r.1 i) * w n i) / c)
                1) / 2 * f b) =
          (selfBalancingWalkPrefixPMF m c w n b).toReal * f b := by ring
      exact hlin

private lemma prefixPMF_extendWalkSeq_eq {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ)
    (t : Fin n) :
    let wt : Fin t.1 → Fin m → ℝ := fun r ↦ w ⟨r.1, Nat.lt_trans r.2 t.2⟩
    ∀ k : ℕ, k ≤ t.1 →
      selfBalancingWalkPrefixPMF m c (extendWalkSeq w) k =
        selfBalancingWalkPrefixPMF m c (extendWalkSeq wt) k
  | 0, _ => rfl
  | k + 1, hk => by
    have hk_lt : k < t.1 := hk
    rw [selfBalancingWalkPrefixPMF_succ, selfBalancingWalkPrefixPMF_succ,
      prefixPMF_extendWalkSeq_eq c w t k (Nat.le_of_lt hk_lt)]
    congr 1 with b
    have hwk : extendWalkSeq w k =
        extendWalkSeq (fun r : Fin t.1 ↦ w ⟨r.1, Nat.lt_trans r.2 t.2⟩) k := by
      rw [extendWalkSeq_lt w (Nat.lt_trans hk_lt t.2), extendWalkSeq_lt _ hk_lt]
    have hwr : ∀ r : Fin k, extendWalkSeq w r.1 =
        extendWalkSeq (fun r' : Fin t.1 ↦ w ⟨r'.1, Nat.lt_trans r'.2 t.2⟩) r.1 := fun r ↦ by
      rw [extendWalkSeq_lt w (Nat.lt_trans (Nat.lt_trans r.2 hk_lt) t.2),
        extendWalkSeq_lt _ (Nat.lt_trans r.2 hk_lt)]
    simp_rw [hwk, hwr]

private lemma sum_boolPMF_prefix_eq {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ)
    (t : Fin n) (f : (Fin t.1 → Bool) → ℝ) :
    let wt : Fin t.1 → Fin m → ℝ := fun r ↦ w ⟨r.1, Nat.lt_trans r.2 t.2⟩
    ∑ b : Fin n → Bool,
      (selfBalancingWalkBoolPMF m n c w b).toReal *
        f (fun r : Fin t.1 ↦ b ⟨r.1, Nat.lt_trans r.2 t.2⟩) =
    ∑ b₀ : Fin t.1 → Bool, (selfBalancingWalkBoolPMF m t.1 c wt b₀).toReal * f b₀ := by
  intro wt
  rw [selfBalancingWalkBoolPMF_def, selfBalancingWalkBoolPMF_def,
    sum_prefixPMF_prefix_eq c (extendWalkSeq w) n t f,
    prefixPMF_extendWalkSeq_eq c w t t.1 le_rfl]

private lemma one_lt_log_four_hundred_mul_add_four (k : ℕ) :
    1 < Real.log (400 * (k : ℝ) + 4) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hexp : Real.exp 1 < 400 * (k : ℝ) + 4 := by linarith [Real.exp_one_lt_three]
  exact (Real.lt_log_iff_exp_lt (by linarith)).mpr hexp

private lemma exp_nat_mul_log {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.exp ((k : ℝ) * Real.log x) = x ^ k := by
  rw [← Real.log_pow, Real.exp_log (pow_pos hx k)]

private lemma sum_boolPMF_toReal_eq_one {m n : ℕ} (c : ℝ) (w : Fin n → Fin m → ℝ) :
    ∑ b : Fin n → Bool, (selfBalancingWalkBoolPMF m n c w b).toReal = 1 := by
  have htsum : (∑ b : Fin n → Bool, selfBalancingWalkBoolPMF m n c w b) = 1 :=
    (tsum_eq_sum fun x h ↦ absurd (Finset.mem_univ x) h).symm.trans
      (selfBalancingWalkBoolPMF m n c w).tsum_coe
  have hne : ∀ b ∈ (Finset.univ : Finset (Fin n → Bool)),
      selfBalancingWalkBoolPMF m n c w b ≠ ⊤ := fun b _ ↦ PMF.apply_ne_top _ b
  have hsum_eq : (∑ b : Fin n → Bool, (selfBalancingWalkBoolPMF m n c w b).toReal) =
      (∑ b : Fin n → Bool, selfBalancingWalkBoolPMF m n c w b).toReal :=
    (ENNReal.toReal_sum hne).symm
  rw [hsum_eq, htsum, ENNReal.toReal_one]

private lemma toReal_toOuterMeasure_selfBalancingWalkPMF {m n : ℕ} (c : ℝ)
    (w : Fin n → Fin m → ℝ) (s : Set (Fin n → ℝ)) [DecidablePred (· ∈ s)] :
    ((selfBalancingWalkPMF m n c w).toOuterMeasure s).toReal =
      ∑ b : Fin n → Bool,
        if signVecOfBool b ∈ s then (selfBalancingWalkBoolPMF m n c w b).toReal else 0 := by
  classical
  rw [selfBalancingWalkPMF_def, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype]
  have hne : ∀ b ∈ (Finset.univ : Finset (Fin n → Bool)),
      (signVecOfBool ⁻¹' s).indicator (selfBalancingWalkBoolPMF m n c w) b ≠ ⊤ := fun b _ ↦
    ne_top_of_le_ne_top (PMF.apply_ne_top _ b) (Set.indicator_le_self _ _ b)
  rw [ENNReal.toReal_sum hne]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rcases Classical.em (signVecOfBool b ∈ s) with hb | hb
  · have hmem : b ∈ signVecOfBool ⁻¹' s := hb
    rw [Set.indicator_of_mem hmem, ite_eq_left' hb]
  · have hnmem : b ∉ signVecOfBool ⁻¹' s := hb
    rw [Set.indicator_of_notMem hnmem, ENNReal.toReal_zero, ite_eq_right' hb]

private lemma exp_le_stoppedExp_add_neg {m n : ℕ} {c : ℝ} {w : Fin n → Fin m → ℝ}
    {θ : Fin m → ℝ} {lam : ℝ} {b : Fin n → Bool} (hb : GoodWalkPred c w b)
    {M : ℝ} (hM : M ≤ |lam * ∑ i : Fin m, (∑ t : Fin n, signVecOfBool b t * w t i) * θ i|) :
    Real.exp M ≤ stoppedExp c w θ lam b + stoppedExp c w (-θ) lam b := by
  let s : ℝ := lam * ∑ i : Fin m, (∑ t : Fin n, signVecOfBool b t * w t i) * θ i
  have hpos : stoppedExp c w θ lam b = Real.exp s := stoppedExp_eq_exp θ lam hb
  have hneg : stoppedExp c w (-θ) lam b = Real.exp (-s) := by
    rw [stoppedExp_eq_exp (-θ) lam hb]
    congr 1; simp only [s, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  rw [hpos, hneg]
  rcases le_total 0 s with hs | hs
  · exact (Real.exp_le_exp.mpr (hM.trans_eq (abs_of_nonneg hs))).trans
      (le_add_of_nonneg_right (Real.exp_pos (-s)).le)
  · exact (Real.exp_le_exp.mpr (hM.trans_eq (abs_of_nonpos hs))).trans
      (le_add_of_nonneg_left (Real.exp_pos s).le)

private lemma prob_event_mul_exp_le {n : ℕ} (p : (Fin n → Bool) → ℝ)
    (hp : ∀ b, 0 ≤ p b) (P : (Fin n → Bool) → Prop) [DecidablePred P]
    {M : ℝ} (f g : (Fin n → Bool) → ℝ)
    (hfg : ∀ b, P b → Real.exp M ≤ f b + g b)
    (hnn : ∀ b, 0 ≤ f b ∧ 0 ≤ g b) :
    (∑ b : Fin n → Bool, if P b then p b else 0) * Real.exp M ≤
      (∑ b : Fin n → Bool, p b * f b) + (∑ b : Fin n → Bool, p b * g b) := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rcases Classical.em (P b) with hb | hb
  · rw [ite_eq_left' hb, ← mul_add]; exact mul_le_mul_of_nonneg_left (hfg b hb) (hp b)
  · rw [ite_eq_right' hb, zero_mul, ← mul_add]
    exact mul_nonneg (hp b) (add_nonneg (hnn b).1 (hnn b).2)

private lemma bad_prefix_prob_le {m n : ℕ} (w : Fin n → Fin m → ℝ)
    (hw : ∀ t : Fin n, ∑ i : Fin m, (w t i) ^ 2 ≤ 1) :
    let c := 4 * Real.log (400 * n + 4)
    ∑ b : Fin n → Bool,
      (if ¬ GoodWalkPred c w b then (selfBalancingWalkBoolPMF m n c w b).toReal else 0) ≤
      (1 / 200 : ℝ) := by
  classical
  intro c
  have hc_ge : 1 ≤ c := by
    have := one_lt_log_four_hundred_mul_add_four n
    dsimp only [c]; linarith
  let ExceedsAt : Fin n → (Fin n → Bool) → Prop := fun t b ↦
    (∀ s : Fin t, |stepInner w b ⟨s.1, Nat.lt_trans s.2 t.2⟩| ≤ c) ∧ c < |stepInner w b t|
  have hexists_first : ∀ b : Fin n → Bool, ¬ GoodWalkPred c w b → ∃ t : Fin n, ExceedsAt t b := by
    intro b hb
    dsimp only [GoodWalkPred] at hb; push Not at hb
    let S : Finset (Fin n) := Finset.univ.filter fun t : Fin n ↦ c < |stepInner w b t|
    have hS : S.Nonempty := by
      obtain ⟨t, ht⟩ := hb; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
    let t₀ := S.min' hS
    refine ⟨t₀, fun s ↦ ?_, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2⟩
    by_contra! hgt
    have hle : t₀ ≤ ⟨s.1, Nat.lt_trans s.2 t₀.2⟩ :=
      Finset.min'_le S _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    exact absurd (Fin.lt_def.mpr s.2) (not_lt.mpr hle)
  have hpoint : ∀ b : Fin n → Bool,
      (if ¬ GoodWalkPred c w b then (selfBalancingWalkBoolPMF m n c w b).toReal else 0) ≤
      ∑ t : Fin n, if ExceedsAt t b then (selfBalancingWalkBoolPMF m n c w b).toReal else 0 := by
    intro b
    rcases Classical.em (GoodWalkPred c w b) with hb | hb
    · rw [ite_eq_right' (not_not.mpr hb)]
      exact Finset.sum_nonneg fun t _ ↦ ite_zero_nonneg' ENNReal.toReal_nonneg
    · obtain ⟨t₀, ht₀⟩ := hexists_first b hb
      rw [ite_eq_left' hb]
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun t : Fin n ↦
          if ExceedsAt t b then (selfBalancingWalkBoolPMF m n c w b).toReal else 0)
        (fun t _ ↦ ite_zero_nonneg' ENNReal.toReal_nonneg) (Finset.mem_univ t₀))
      exact (ite_eq_left' ht₀).symm.le
  refine (Finset.sum_le_sum fun b _ ↦ hpoint b).trans ?_
  rw [Finset.sum_comm]
  have ht_bound : ∀ t : Fin n,
      (∑ b : Fin n → Bool,
        if ExceedsAt t b then (selfBalancingWalkBoolPMF m n c w b).toReal else 0) ≤
      2 / (400 * (n : ℝ) + 4) ^ 2 := by
    intro t
    let wt : Fin t.1 → Fin m → ℝ := fun r ↦ w ⟨r.1, Nat.lt_trans r.2 t.2⟩
    have hwt : ∀ r : Fin t.1, ∑ i : Fin m, (wt r i) ^ 2 ≤ 1 :=
      fun r ↦ hw ⟨r.1, Nat.lt_trans r.2 t.2⟩
    let P₀ : (Fin t.1 → Bool) → Prop := fun b₀ ↦
      GoodWalkPred c wt b₀ ∧
        c < |∑ i : Fin m, (∑ r : Fin t.1, signVecOfBool b₀ r * wt r i) * w t i|
    have hrewrite : (∑ b : Fin n → Bool,
        if ExceedsAt t b then (selfBalancingWalkBoolPMF m n c w b).toReal else 0) =
        ∑ b₀ : Fin t.1 → Bool,
          if P₀ b₀ then (selfBalancingWalkBoolPMF m t.1 c wt b₀).toReal else 0 := by
      have hrhs : (∑ b₀ : Fin t.1 → Bool,
          if P₀ b₀ then (selfBalancingWalkBoolPMF m t.1 c wt b₀).toReal else 0) =
          ∑ b₀ : Fin t.1 → Bool,
            (selfBalancingWalkBoolPMF m t.1 c wt b₀).toReal * if P₀ b₀ then 1 else 0 :=
        Finset.sum_congr rfl fun b₀ _ ↦ by
          rcases Classical.em (P₀ b₀) with h | h
          · rw [ite_eq_left' h, ite_eq_left' h, mul_one]
          · rw [ite_eq_right' h, ite_eq_right' h, mul_zero]
      have hmarg := sum_boolPMF_prefix_eq c w t (fun b₀ ↦ if P₀ b₀ then 1 else 0)
      dsimp only [wt] at hmarg; rw [hrhs, ← hmarg]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have heq : ExceedsAt t b ↔ P₀ (fun r : Fin t.1 ↦ b ⟨r.1, Nat.lt_trans r.2 t.2⟩) := by
        dsimp only [ExceedsAt, P₀, GoodWalkPred, stepInner, wt]; rfl
      rcases Classical.em (ExceedsAt t b) with h1 | h1
      · rw [ite_eq_left' h1, ite_eq_left' (heq.mp h1), mul_one]
      · rw [ite_eq_right' h1, ite_eq_right' (mt heq.mpr h1), mul_zero]
    have hexp_bound :
        (∑ b₀ : Fin t.1 → Bool,
          if P₀ b₀ then (selfBalancingWalkBoolPMF m t.1 c wt b₀).toReal else 0) *
          Real.exp c ≤
        2 * Real.exp (c / 2) := by
      have hmarkov := prob_event_mul_exp_le
        (fun b₀ ↦ (selfBalancingWalkBoolPMF m t.1 c wt b₀).toReal)
        (fun _ ↦ ENNReal.toReal_nonneg) P₀ (M := c)
        (stoppedExp c wt (w t) 1) (stoppedExp c wt (-w t) 1)
        (fun b₀ hb₀ ↦ exp_le_stoppedExp_add_neg hb₀.1 (by simpa [wt] using hb₀.2.le))
        (fun b₀ ↦ ⟨stoppedExp_nonneg _ _ _ _ _, stoppedExp_nonneg _ _ _ _ _⟩)
      refine hmarkov.trans ?_
      have h1 := sum_selfBalancingWalk_stoppedExp_le hc_ge wt hwt (w t) 1
      have h2 := sum_selfBalancingWalk_stoppedExp_le hc_ge wt hwt (-w t) 1
      simp only [Pi.neg_apply, neg_sq] at h2
      have hw1 : 1 ^ 2 * c / 2 * ∑ i : Fin m, (w t i) ^ 2 ≤ c / 2 := by
        simpa using mul_le_of_le_one_right (by positivity) (hw t)
      linarith [Real.exp_le_exp.mpr hw1]
    have h4n_pos : (0 : ℝ) < 400 * n + 4 := by positivity
    have hexp_c : Real.exp c = (400 * (n : ℝ) + 4) ^ 4 := by
      rw [show c = ((4 : ℕ) : ℝ) * Real.log (400 * n + 4) by dsimp only [c]; norm_num,
        exp_nat_mul_log h4n_pos 4]
    have hexp_half : Real.exp (c / 2) = (400 * (n : ℝ) + 4) ^ 2 := by
      rw [show c / 2 = ((2 : ℕ) : ℝ) * Real.log (400 * n + 4) by dsimp only [c]; ring,
        exp_nat_mul_log h4n_pos 2]
    rw [← hrewrite, hexp_c, hexp_half] at hexp_bound
    have hdiv := (le_div_iff₀ (pow_pos h4n_pos 4)).mpr hexp_bound
    have hpow_eq : (2 : ℝ) * (400 * (n : ℝ) + 4) ^ 2 / (400 * (n : ℝ) + 4) ^ 4 =
        2 / (400 * (n : ℝ) + 4) ^ 2 := by field_simp [h4n_pos.ne']
    rwa [hpow_eq] at hdiv
  calc
    ∑ t : Fin n, ∑ b : Fin n → Bool,
        (if ExceedsAt t b then (selfBalancingWalkBoolPMF m n c w b).toReal else 0)
      ≤ ∑ _t : Fin n, (2 / (400 * (n : ℝ) + 4) ^ 2) := Finset.sum_le_sum fun t _ ↦ ht_bound t
    _ = (n : ℝ) * (2 / (400 * (n : ℝ) + 4) ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 / 200 := by
        have h4n_pos : (0 : ℝ) < 400 * n + 4 := by positivity
        have h4n_ge : (1 : ℝ) ≤ 400 * n + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hsq : 400 * (n : ℝ) + 4 ≤ (400 * (n : ℝ) + 4) ^ 2 := by nlinarith
        rw [mul_div_assoc', div_le_div_iff₀ (pow_pos h4n_pos 2) (by norm_num)]
        linarith

private lemma bad_coord_prob_le {m n : ℕ} (w : Fin n → Fin m → ℝ)
    (hw : ∀ t : Fin n, ∑ i : Fin m, (w t i) ^ 2 ≤ 1) :
    let c := 4 * Real.log (400 * n + 4)
    let B := 4 * √(Real.log (400 * m + 4) * Real.log (400 * n + 4))
    ∑ b : Fin n → Bool,
      (if GoodWalkPred c w b ∧ ∃ i : Fin m, B < |∑ t : Fin n, signVecOfBool b t * w t i|
        then (selfBalancingWalkBoolPMF m n c w b).toReal else 0) ≤
      (1 / 200 : ℝ) := by
  classical
  intro c B
  have hlog_n : 1 < Real.log (400 * n + 4) := one_lt_log_four_hundred_mul_add_four n
  have hlog_m : 1 < Real.log (400 * m + 4) := one_lt_log_four_hundred_mul_add_four m
  have hc_ge : 1 ≤ c := by dsimp only [c]; linarith
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc_ge
  have hpoint : ∀ b : Fin n → Bool,
      (if GoodWalkPred c w b ∧ ∃ i : Fin m, B < |∑ t : Fin n, signVecOfBool b t * w t i|
        then (selfBalancingWalkBoolPMF m n c w b).toReal else 0) ≤
      ∑ i : Fin m,
        if GoodWalkPred c w b ∧ B < |∑ t : Fin n, signVecOfBool b t * w t i|
        then (selfBalancingWalkBoolPMF m n c w b).toReal else 0 := by
    intro b
    rcases Classical.em
        (GoodWalkPred c w b ∧ ∃ i : Fin m, B < |∑ t : Fin n, signVecOfBool b t * w t i|) with
      hb | hb
    · obtain ⟨i₀, hi₀⟩ := hb.2
      have hmem : GoodWalkPred c w b ∧ B < |∑ t : Fin n, signVecOfBool b t * w t i₀| :=
        ⟨hb.1, hi₀⟩
      rw [ite_eq_left' hb]
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun i : Fin m ↦
          if GoodWalkPred c w b ∧ B < |∑ t : Fin n, signVecOfBool b t * w t i|
          then (selfBalancingWalkBoolPMF m n c w b).toReal else 0)
        (fun i _ ↦ ite_zero_nonneg' ENNReal.toReal_nonneg) (Finset.mem_univ i₀))
      exact (ite_eq_left' hmem).symm.le
    · rw [ite_eq_right' hb]
      exact Finset.sum_nonneg fun i _ ↦ ite_zero_nonneg' ENNReal.toReal_nonneg
  refine (Finset.sum_le_sum fun b _ ↦ hpoint b).trans ?_
  rw [Finset.sum_comm]
  let lam : ℝ := √(2 * Real.log (400 * m + 4) / c)
  have hlam_nonneg : 0 ≤ lam := Real.sqrt_nonneg _
  have hi_bound : ∀ i : Fin m,
      (∑ b : Fin n → Bool,
        if GoodWalkPred c w b ∧ B < |∑ t : Fin n, signVecOfBool b t * w t i|
        then (selfBalancingWalkBoolPMF m n c w b).toReal else 0) ≤
      2 / (400 * (m : ℝ) + 4) := by
    intro i
    let θ : Fin m → ℝ := Pi.single i 1
    have hθ_sq : ∑ j : Fin m, (θ j) ^ 2 = 1 := by
      rw [Fintype.sum_eq_single i (fun j hj ↦ by simp [θ, hj])]; simp [θ]
    have hexp_bound :
        (∑ b : Fin n → Bool,
          if GoodWalkPred c w b ∧ B < |∑ t : Fin n, signVecOfBool b t * w t i|
          then (selfBalancingWalkBoolPMF m n c w b).toReal else 0) * Real.exp (lam * B) ≤
        2 * Real.exp (lam ^ 2 * c / 2) := by
      have hmarkov := prob_event_mul_exp_le
        (fun b ↦ (selfBalancingWalkBoolPMF m n c w b).toReal)
        (fun _ ↦ ENNReal.toReal_nonneg)
        (fun b ↦ GoodWalkPred c w b ∧ B < |∑ t : Fin n, signVecOfBool b t * w t i|)
        (M := lam * B) (stoppedExp c w θ lam) (stoppedExp c w (-θ) lam)
        (fun b hb ↦ by
          refine exp_le_stoppedExp_add_neg hb.1 ?_
          have hdot : (∑ j : Fin m, (∑ t : Fin n, signVecOfBool b t * w t j) * θ j) =
              ∑ t : Fin n, signVecOfBool b t * w t i := by
            rw [Fintype.sum_eq_single i (fun j hj ↦ by simp [θ, hj])]; simp [θ]
          rw [hdot, abs_mul, abs_of_nonneg hlam_nonneg]
          exact mul_le_mul_of_nonneg_left hb.2.le hlam_nonneg)
        (fun b ↦ ⟨stoppedExp_nonneg _ _ _ _ _, stoppedExp_nonneg _ _ _ _ _⟩)
      refine hmarkov.trans ?_
      have h1 := sum_selfBalancingWalk_stoppedExp_le hc_ge w hw θ lam
      have h2 := sum_selfBalancingWalk_stoppedExp_le hc_ge w hw (-θ) lam
      simp only [Pi.neg_apply, neg_sq] at h2
      rw [hθ_sq, mul_one] at h1 h2
      linarith
    have h4m_pos : (0 : ℝ) < 400 * m + 4 := by positivity
    have hlam_sq : lam ^ 2 = 2 * Real.log (400 * m + 4) / c := Real.sq_sqrt (by positivity)
    have hrhs_eq : Real.exp (lam ^ 2 * c / 2) = 400 * (m : ℝ) + 4 := by
      rw [hlam_sq]
      have hdiv_eq : 2 * Real.log (400 * m + 4) / c * c / 2 = Real.log (400 * m + 4) := by
        field_simp [hc_pos.ne']
      rw [hdiv_eq, Real.exp_log h4m_pos]
    have hB_nonneg : 0 ≤ B := by dsimp only [B]; positivity
    have hsq_cmp : (2 * Real.log (400 * m + 4)) ^ 2 ≤ (lam * B) ^ 2 := by
      have hB_sq : B ^ 2 = 16 * (Real.log (400 * m + 4) * Real.log (400 * n + 4)) := by
        dsimp only [B]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [mul_pow lam B 2, hlam_sq, hB_sq]
      dsimp only [c]
      have hln_ne : Real.log (400 * (n : ℝ) + 4) ≠ 0 := (by linarith : (0 : ℝ) < Real.log _).ne'
      have hid : 2 * Real.log (400 * m + 4) / (4 * Real.log (400 * n + 4)) *
          (16 * (Real.log (400 * m + 4) * Real.log (400 * n + 4))) =
          8 * (Real.log (400 * m + 4)) ^ 2 := by field_simp [hln_ne]; ring
      rw [hid]; nlinarith [sq_nonneg (Real.log (400 * (m : ℝ) + 4))]
    have hexp_lamB_ge : (400 * (m : ℝ) + 4) ^ 2 ≤ Real.exp (lam * B) := by
      rw [← exp_nat_mul_log h4m_pos 2]
      exact Real.exp_le_exp.mpr
        (by simpa using (abs_le_of_sq_le_sq' hsq_cmp (mul_nonneg hlam_nonneg hB_nonneg)).2)
    rw [hrhs_eq] at hexp_bound
    have hsum_nonneg : 0 ≤ ∑ b : Fin n → Bool,
        if GoodWalkPred c w b ∧ B < |∑ t : Fin n, signVecOfBool b t * w t i|
        then (selfBalancingWalkBoolPMF m n c w b).toReal else 0 :=
      Finset.sum_nonneg fun b _ ↦ ite_zero_nonneg' ENNReal.toReal_nonneg
    have hdiv := (le_div_iff₀ (pow_pos h4m_pos 2)).mpr
      ((mul_le_mul_of_nonneg_left hexp_lamB_ge hsum_nonneg).trans hexp_bound)
    have hpow_eq : (2 : ℝ) * (400 * (m : ℝ) + 4) / (400 * (m : ℝ) + 4) ^ 2 =
        2 / (400 * (m : ℝ) + 4) := by field_simp [h4m_pos.ne']
    rwa [hpow_eq] at hdiv
  calc
    ∑ i : Fin m, ∑ b : Fin n → Bool,
        (if GoodWalkPred c w b ∧ B < |∑ t : Fin n, signVecOfBool b t * w t i|
          then (selfBalancingWalkBoolPMF m n c w b).toReal else 0)
      ≤ ∑ _i : Fin m, (2 / (400 * (m : ℝ) + 4)) := Finset.sum_le_sum fun i _ ↦ hi_bound i
    _ = (m : ℝ) * (2 / (400 * (m : ℝ) + 4)) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 / 200 := by
        have h4m_pos : (0 : ℝ) < 400 * m + 4 := by positivity
        rw [mul_div_assoc', div_le_div_iff₀ h4m_pos (by norm_num)]
        linarith

/-- Main Self-Balancing Walk Theorem (`[ALS21, Theorem 1.2]` / `[LSS22]`): for any sequence
$w : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to \mathbb{R}$ of vectors in the Euclidean unit ball
($\sum_{i=0}^{m-1} w_{t,i}^2 \le 1$ for every $t < n$), running the self-balancing walk with
threshold $c = 4\log(400n + 4)$ produces a sign vector $\varepsilon \in \{-1, 1\}^n$ satisfying
$\bigl|\sum_{t=0}^{n-1} \varepsilon_t w_{t,i}\bigr| \le
4\sqrt{\log(400m + 4)\log(400n + 4)}$ for all $i < m$ with probability at least $99/100$. -/
theorem selfBalancingWalk_discrepancy_prob_ge {m n : ℕ} (w : Fin n → Fin m → ℝ)
    (hw : ∀ t : Fin n, ∑ i : Fin m, (w t i) ^ 2 ≤ 1) :
    (99 / 100 : ℝ) ≤
      ((selfBalancingWalkPMF m n (4 * Real.log (400 * n + 4)) w).toOuterMeasure
        {v : Fin n → ℝ | IsSignVector v ∧
          ∀ i : Fin m, |∑ t : Fin n, v t * w t i| ≤
            4 * √(Real.log (400 * m + 4) * Real.log (400 * n + 4))}).toReal := by
  classical
  let c : ℝ := 4 * Real.log (400 * n + 4)
  let B : ℝ := 4 * √(Real.log (400 * m + 4) * Real.log (400 * n + 4))
  rw [toReal_toOuterMeasure_selfBalancingWalkPMF]
  let GoodDisc : (Fin n → Bool) → Prop := fun b ↦
    ∀ i : Fin m, |∑ t : Fin n, signVecOfBool b t * w t i| ≤ B
  have hsplit : ∀ b : Fin n → Bool,
      (selfBalancingWalkBoolPMF m n c w b).toReal ≤
        (if signVecOfBool b ∈ {v : Fin n → ℝ | IsSignVector v ∧
            ∀ i : Fin m, |∑ t : Fin n, v t * w t i| ≤ B}
          then (selfBalancingWalkBoolPMF m n c w b).toReal else 0) +
        (if ¬ GoodWalkPred c w b then (selfBalancingWalkBoolPMF m n c w b).toReal else 0) +
        (if GoodWalkPred c w b ∧ ∃ i : Fin m, B < |∑ t : Fin n, signVecOfBool b t * w t i|
          then (selfBalancingWalkBoolPMF m n c w b).toReal else 0) := by
    intro b
    have hp : 0 ≤ (selfBalancingWalkBoolPMF m n c w b).toReal := ENNReal.toReal_nonneg
    have h1 : 0 ≤ if signVecOfBool b ∈ {v : Fin n → ℝ | IsSignVector v ∧
        ∀ i : Fin m, |∑ t : Fin n, v t * w t i| ≤ B}
        then (selfBalancingWalkBoolPMF m n c w b).toReal else 0 := ite_zero_nonneg' hp
    have h2 : 0 ≤ if ¬ GoodWalkPred c w b
        then (selfBalancingWalkBoolPMF m n c w b).toReal else 0 := ite_zero_nonneg' hp
    have h3 : 0 ≤ if GoodWalkPred c w b ∧ ∃ i : Fin m,
        B < |∑ t : Fin n, signVecOfBool b t * w t i|
        then (selfBalancingWalkBoolPMF m n c w b).toReal else 0 := ite_zero_nonneg' hp
    rcases Classical.em (GoodDisc b) with hd | hd
    · have hmem : signVecOfBool b ∈ {v : Fin n → ℝ | IsSignVector v ∧
          ∀ i : Fin m, |∑ t : Fin n, v t * w t i| ≤ B} :=
        ⟨isSignVector_signVecOfBool b, hd⟩
      rw [ite_eq_left' hmem]; linarith
    · have hex : ∃ i : Fin m, B < |∑ t : Fin n, signVecOfBool b t * w t i| := by
        dsimp only [GoodDisc] at hd; push Not at hd; exact hd
      rcases Classical.em (GoodWalkPred c w b) with hw_good | hw_good
      · rw [ite_eq_left' (⟨hw_good, hex⟩ : GoodWalkPred c w b ∧
          ∃ i : Fin m, B < |∑ t : Fin n, signVecOfBool b t * w t i|)]; linarith
      · rw [ite_eq_left' hw_good]; linarith
  have hsum_le :
      (∑ b : Fin n → Bool, (selfBalancingWalkBoolPMF m n c w b).toReal) ≤
        ∑ b : Fin n → Bool,
          ((if signVecOfBool b ∈ {v : Fin n → ℝ | IsSignVector v ∧
              ∀ i : Fin m, |∑ t : Fin n, v t * w t i| ≤ B}
            then (selfBalancingWalkBoolPMF m n c w b).toReal else 0) +
          (if ¬ GoodWalkPred c w b then (selfBalancingWalkBoolPMF m n c w b).toReal else 0) +
          (if GoodWalkPred c w b ∧ ∃ i : Fin m, B < |∑ t : Fin n, signVecOfBool b t * w t i|
            then (selfBalancingWalkBoolPMF m n c w b).toReal else 0)) :=
    Finset.sum_le_sum fun b _ ↦ hsplit b
  simp_rw [Finset.sum_add_distrib] at hsum_le
  rw [sum_boolPMF_toReal_eq_one] at hsum_le
  have hbad1 := bad_prefix_prob_le w hw
  have hbad2 := bad_coord_prob_le w hw
  dsimp only [c, B] at hsum_le hbad1 hbad2 ⊢
  linarith

end MainTheorem

/-! ### Section 6: Matrix Specializations and Non-Vacuity Witness -/

section MatrixAndWitness

/-- Matrix specialization of `Discrepancy.selfBalancingWalk_discrepancy_prob_ge`: for any
matrix $A \in \mathbb{R}^{m \times n}$ whose columns each have Euclidean norm at most $1$
($\sum_{i=0}^{m-1} A_{i,t}^2 \le 1$ for all $t < n$), the self-balancing walk on $A^{\mathsf{T}}$
outputs $v \in \{-1, 1\}^n$ with $\|A v\|_\infty \le 4\sqrt{\log(400m + 4)\log(400n + 4)}$
with probability at least $99/100$. -/
theorem selfBalancingWalk_matrix_prob_ge {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : ∀ t : Fin n, ∑ i : Fin m, (A i t) ^ 2 ≤ 1) :
    (99 / 100 : ℝ) ≤
      ((selfBalancingWalkPMF m n (4 * Real.log (400 * n + 4)) Aᵀ).toOuterMeasure
        {v : Fin n → ℝ | IsSignVector v ∧
          ∀ i : Fin m, |(A *ᵥ v) i| ≤
            4 * √(Real.log (400 * m + 4) * Real.log (400 * n + 4))}).toReal := by
  have hw : ∀ t : Fin n, ∑ i : Fin m, (Aᵀ t i) ^ 2 ≤ 1 := fun t ↦ by
    simpa only [Matrix.transpose_apply] using hA t
  have hmain := selfBalancingWalk_discrepancy_prob_ge Aᵀ hw
  have hset :
      {v : Fin n → ℝ | IsSignVector v ∧
        ∀ i : Fin m, |∑ t : Fin n, v t * Aᵀ t i| ≤
          4 * √(Real.log (400 * m + 4) * Real.log (400 * n + 4))} =
      {v : Fin n → ℝ | IsSignVector v ∧
        ∀ i : Fin m, |(A *ᵥ v) i| ≤
          4 * √(Real.log (400 * m + 4) * Real.log (400 * n + 4))} := by
    ext v; refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
    have hmul : (∑ t : Fin n, v t * Aᵀ t i) = (A *ᵥ v) i := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Matrix.transpose_apply, mul_comm]
    rw [hmul]
  rwa [hset] at hmain

/-- Scaled column-$\ell_2$ matrix specialization (`[ALS21, Theorem 1.2]`): if $K > 0$ and every
column of $A \in \mathbb{R}^{m \times n}$ has Euclidean norm at most $K$
($\sum_{i=0}^{m-1} A_{i,t}^2 \le K^2$), running the self-balancing walk on $K^{-1} A^{\mathsf{T}}$
outputs $v \in \{-1, 1\}^n$ with $\|A v\|_\infty \le 4 K \sqrt{\log(400m + 4)\log(400n + 4)}$
with probability at least $99/100$. -/
theorem selfBalancingWalk_scaledMatrix_prob_ge {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {K : ℝ} (hK : 0 < K) (hA : ∀ t : Fin n, ∑ i : Fin m, (A i t) ^ 2 ≤ K ^ 2) :
    (99 / 100 : ℝ) ≤
      ((selfBalancingWalkPMF m n (4 * Real.log (400 * n + 4))
          (fun t i ↦ A i t / K)).toOuterMeasure
        {v : Fin n → ℝ | IsSignVector v ∧
          ∀ i : Fin m, |(A *ᵥ v) i| ≤
            4 * K * √(Real.log (400 * m + 4) * Real.log (400 * n + 4))}).toReal := by
  let w : Fin n → Fin m → ℝ := fun t i ↦ A i t / K
  have hw : ∀ t : Fin n, ∑ i : Fin m, (w t i) ^ 2 ≤ 1 := fun t ↦ by
    have hdiv : ∑ i : Fin m, (A i t / K) ^ 2 = (∑ i : Fin m, (A i t) ^ 2) / K ^ 2 := by
      simp_rw [div_pow, ← Finset.sum_div]
    rw [show ∑ i : Fin m, (w t i) ^ 2 = ∑ i : Fin m, (A i t / K) ^ 2 from rfl, hdiv]
    exact (div_le_one (sq_pos_of_pos hK)).mpr (hA t)
  have hmain := selfBalancingWalk_discrepancy_prob_ge w hw
  have hset :
      {v : Fin n → ℝ | IsSignVector v ∧
        ∀ i : Fin m, |∑ t : Fin n, v t * w t i| ≤
          4 * √(Real.log (400 * m + 4) * Real.log (400 * n + 4))} =
      {v : Fin n → ℝ | IsSignVector v ∧
        ∀ i : Fin m, |(A *ᵥ v) i| ≤
          4 * K * √(Real.log (400 * m + 4) * Real.log (400 * n + 4))} := by
    ext v; refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
    have hmul : (A *ᵥ v) i = K * ∑ t : Fin n, v t * w t i := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_; dsimp only [w]; field_simp [hK.ne']
    rw [hmul, abs_mul, abs_of_pos hK]
    refine ⟨fun h ↦ ?_, fun h ↦ le_of_mul_le_mul_left (by linarith) hK⟩
    calc K * |∑ t : Fin n, v t * w t i|
        ≤ K * (4 * √(Real.log (400 * m + 4) * Real.log (400 * n + 4))) :=
          mul_le_mul_of_nonneg_left h hK.le
      _ = 4 * K * √(Real.log (400 * m + 4) * Real.log (400 * n + 4)) := by ring
  rwa [hset] at hmain

/-- Operation count bound for `Aᵀ` in terms of the column-wise nonzero count of `A`. -/
theorem selfBalancingWalkOps_matrix_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    [inst : ∀ t : Fin n, DecidablePred fun i : Fin m ↦ A i t ≠ 0] :
    selfBalancingWalkOps Aᵀ ≤
      6 * (∑ t : Fin n, (Finset.univ.filter fun i : Fin m ↦ A i t ≠ 0).card) + 4 * n :=
  @selfBalancingWalkOps_le m n Aᵀ inst

/-- Concrete non-vacuity witness matrix on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,4$ with columns
$(3/5, 4/5)^{\mathsf{T}}$, $(4/5, -3/5)^{\mathsf{T}}$, $(-3/5, 4/5)^{\mathsf{T}}$, and
$(-4/5, -3/5)^{\mathsf{T}}$, each having Euclidean norm $1$ and $\ell_1$ norm $7/5 > 1$. -/
noncomputable def selfBalancingWalkWitnessMatrix : Matrix (Fin 2) (Fin 4) ℝ :=
  !![3 / 5, 4 / 5, -3 / 5, -4 / 5; 4 / 5, -3 / 5, 4 / 5, -3 / 5]

/-- Explicit definitional formula for `Discrepancy.selfBalancingWalkWitnessMatrix`. -/
lemma selfBalancingWalkWitnessMatrix_def :
    selfBalancingWalkWitnessMatrix =
      !![(3 / 5 : ℝ), 4 / 5, -3 / 5, -4 / 5; 4 / 5, -3 / 5, 4 / 5, -3 / 5] := rfl

/-- Pointwise evaluation formula for `Discrepancy.selfBalancingWalkWitnessMatrix`. -/
@[simp, grind =] lemma selfBalancingWalkWitnessMatrix_apply (i : Fin 2) (t : Fin 4) :
    selfBalancingWalkWitnessMatrix i t =
      (!![(3 / 5 : ℝ), 4 / 5, -3 / 5, -4 / 5; 4 / 5, -3 / 5, 4 / 5, -3 / 5]) i t := rfl

/-- The witness matrix `Discrepancy.selfBalancingWalkWitnessMatrix` is nonzero. -/
lemma selfBalancingWalkWitnessMatrix_ne_zero : selfBalancingWalkWitnessMatrix ≠ 0 := by
  intro h
  have h00 : selfBalancingWalkWitnessMatrix 0 0 = 0 := congr_fun (congr_fun h 0) 0
  norm_num at h00

/-- Every column of `Discrepancy.selfBalancingWalkWitnessMatrix` has Euclidean norm squared at most
$1$. -/
lemma selfBalancingWalkWitnessMatrix_col_sq_le_one (t : Fin 4) :
    ∑ i : Fin 2, (selfBalancingWalkWitnessMatrix i t) ^ 2 ≤ 1 := by
  fin_cases t <;> norm_num [Fin.sum_univ_two]

/-- Non-vacuity instantiation of `Discrepancy.selfBalancingWalk_matrix_prob_ge` on
$\mathrm{Fin}\,2 \times \mathrm{Fin}\,4$. -/
theorem selfBalancingWalkWitnessMatrix_prob_ge :
    (99 / 100 : ℝ) ≤
      ((selfBalancingWalkPMF 2 4 (4 * Real.log (400 * 4 + 4))
          selfBalancingWalkWitnessMatrixᵀ).toOuterMeasure
        {v : Fin 4 → ℝ | IsSignVector v ∧
          ∀ i : Fin 2, |(selfBalancingWalkWitnessMatrix *ᵥ v) i| ≤
            4 * √(Real.log (400 * 2 + 4) * Real.log (400 * 4 + 4))}).toReal := by
  simpa using selfBalancingWalk_matrix_prob_ge selfBalancingWalkWitnessMatrix
    selfBalancingWalkWitnessMatrix_col_sq_le_one

end MatrixAndWitness

end Discrepancy
