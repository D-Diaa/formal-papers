/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan
public import PaperLib.Probability.Decision.MarkovDecisionProcess.AverageCost

import Mathlib.Algebra.Order.Group.CompleteLattice
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Minorization Span Contraction, Stationary Ergodicity, and Relative Value Iteration

Finite-state Markov chain ergodicity and average-cost Markov decision process (MDP) relative value
iteration (RVI) convergence under standard Lean axioms, built on `Matrix.spanSeminorm`,
`Matrix.rowStochastic`, `IsRowStochasticKernel`, `pinnedValueIter`, and `supNormDist`.

## Main definitions

* `ProbabilityTheory.discreteBellmanOp`: discrete-time average-cost Bellman operator.
* `ProbabilityTheory.policyKernelProd`: multi-step transition matrix along a nonstationary
  deterministic policy sequence.
* `ProbabilityTheory.IsMultiStepDoeblin`: uniform multi-step Doeblin minorization condition for
  action-indexed row-stochastic kernels.
* `ProbabilityTheory.dampedDecomposedOp`: damped continuous-time decomposed arrival--departure
  Bellman operator at uniformization rate `ν`.

## Main results

* `ProbabilityTheory.mem_rowStochastic_of_isRowStochasticKernel`,
  `ProbabilityTheory.isRowStochasticKernel_of_mem_rowStochastic`,
  `ProbabilityTheory.spanSeminorm_apply_le_of_minorized`,
  `ProbabilityTheory.spanSeminorm_kernel_le_of_minorized`,
  `ProbabilityTheory.spanSeminorm_kernel_le`,
  `ProbabilityTheory.supNormDist_le_spanSeminorm_of_eq`,
  `ProbabilityTheory.spanSeminorm_sub_le_two_mul_supNormDist`,
  `ProbabilityTheory.supNormDist_smul`: row-stochastic kernel bridge, two-kernel minorization span
  contraction, and pinned supremum-norm comparisons.
* `ProbabilityTheory.exists_isDTMCStationary_and_tendsto_of_pow_minorized`,
  `ProbabilityTheory.existsUnique_isDTMCStationary_of_pow_minorized`,
  `ProbabilityTheory.existsUnique_isCTMCGlobalBalance_of_uniformized_minorized`: stationary
  existence, uniqueness, and uniform convergence under multi-step minorization.
* `ProbabilityTheory.pinnedValueIter_eq_iterate_sub`,
  `ProbabilityTheory.existsUnique_pinned_fixed_and_tendsto_of_span_contraction`: abstract
  shift-equivariant multi-step span-contraction fixed-point and geometric RVI convergence theorem.
* `ProbabilityTheory.spanSeminorm_iterate_discreteBellmanOp_le`,
  `ProbabilityTheory.existsUnique_isDiscreteAvgBellmanSol_pinned_of_isMultiStepDoeblin`,
  `ProbabilityTheory.tendsto_pinnedValueIter_discreteBellmanOp`: multi-step Bellman span
  contraction without compactness of the action space and discrete-time RVI convergence.
* `ProbabilityTheory.dampedDecomposedOp_eq_inv_mul_discreteBellmanOp`,
  `ProbabilityTheory.pinnedValueIter_dampedDecomposedOp_eq_smul`,
  `ProbabilityTheory.existsUnique_isDecomposedAvgBellmanSol_pinned_of_uniformized_doeblin`,
  `ProbabilityTheory.tendsto_pinnedValueIter_dampedDecomposedOp`: uniformization rescaling and
  damped continuous-time decomposed RVI convergence.

## Implementation notes

The 1-to-1 textbook outline with `\lean{...}` declaration anchors lives.

## References

* M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*,
  John Wiley & Sons, 1994, Chapter 8.
* D. P. Bertsekas, *Dynamic Programming and Optimal Control*, Vol. II, 4th ed.,
  Athena Scientific, 2012, Sections 4.2--4.3.
* P. J. Schweitzer, *Iterative solution of the functional equations of undiscounted Markov renewal
  programming*, J. Math. Anal. Appl. 34 (1971), 495--501.
* R. L. Dobrushin, *Central limit theorem for nonstationary Markov chains. I*,
  Theory Probab. Appl. 1 (1956), 65--80.
-/

public section
noncomputable section
open Filter
open scoped BigOperators Matrix Topology
namespace ProbabilityTheory

/-! ### Section 1: Row-Stochastic Bridge and Two-Kernel Minorization Span Contraction -/

section RowStochasticBridge
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A finite-state row-stochastic kernel defines a matrix in `Matrix.rowStochastic ℝ S`. -/
theorem mem_rowStochastic_of_isRowStochasticKernel {P : S → S → ℝ}
    (hP : IsRowStochasticKernel P) : Matrix.of P ∈ Matrix.rowStochastic ℝ S :=
  Matrix.mem_rowStochastic_iff_sum.mpr ⟨hP.1, hP.2⟩

/-- Every matrix in `Matrix.rowStochastic ℝ S` defines a row-stochastic transition kernel. -/
theorem isRowStochasticKernel_of_mem_rowStochastic {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) : IsRowStochasticKernel (fun x y ↦ P x y) :=
  ⟨fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hP, Matrix.sum_row_of_mem_rowStochastic hP⟩

private lemma iterate_mulVec_eq_pow_mulVec (P : Matrix S S ℝ) (n : ℕ) (u : S → ℝ) :
    (fun v ↦ P *ᵥ v)^[n] u = P ^ n *ᵥ u := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ', Matrix.mulVec_mulVec]

end RowStochasticBridge

section MinorizationSpan
variable {S : Type*} [Fintype S] [Nonempty S]

private lemma sum_mul_le_minorized_sup {P : S → S → ℝ} (hP : IsRowStochasticKernel P)
    {z₀ : S} {δ : ℝ} {x : S} (h : δ ≤ P x z₀) (u : S → ℝ) :
    ∑ z : S, P x z * u z ≤ δ * u z₀ + (1 - δ) * Finset.univ.sup' Finset.univ_nonempty u := by
  classical
  set M := Finset.univ.sup' Finset.univ_nonempty u
  have hrow := hP.2 x; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z₀)] at hrow
  have hrem : (P x z₀ - δ) * u z₀ + ∑ z ∈ Finset.univ.erase z₀, P x z * u z ≤
      (P x z₀ - δ) * M + ∑ z ∈ Finset.univ.erase z₀, P x z * M :=
    add_le_add (mul_le_mul_of_nonneg_left (Finset.le_sup' u (Finset.mem_univ z₀))
      (sub_nonneg.mpr h)) (Finset.sum_le_sum fun z _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' u (Finset.mem_univ z)) (hP.1 x z))
  rw [← Finset.sum_mul, ← add_mul, show (P x z₀ - δ) + ∑ z ∈ Finset.univ.erase z₀, P x z =
    1 - δ by linarith] at hrem
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z₀)]; linarith

/-- Two-kernel single-state minorization span contraction: if `δ ≤ P₁ x z₀` and `δ ≤ P₂ y z₀`,
then `(∑ z, P₁ x z * u z) - (∑ z, P₂ y z * u z) ≤ (1 - δ) * Matrix.spanSeminorm u`. -/
theorem spanSeminorm_apply_le_of_minorized {P₁ P₂ : S → S → ℝ}
    (hP₁ : IsRowStochasticKernel P₁) (hP₂ : IsRowStochasticKernel P₂)
    {z₀ : S} {δ : ℝ} {x y : S} (h₁ : δ ≤ P₁ x z₀) (h₂ : δ ≤ P₂ y z₀) (u : S → ℝ) :
    (∑ z : S, P₁ x z * u z) - (∑ z : S, P₂ y z * u z) ≤ (1 - δ) * Matrix.spanSeminorm u := by
  have hup := sum_mul_le_minorized_sup hP₁ h₁ u
  have hlo := sum_mul_le_minorized_sup hP₂ h₂ (-u)
  have hsup_neg : Finset.univ.sup' Finset.univ_nonempty (-u) =
      -(Finset.univ.inf' Finset.univ_nonempty u) := le_antisymm
    (Finset.sup'_le _ _ fun z _ ↦ neg_le_neg (Finset.inf'_le u (Finset.mem_univ z)))
    (neg_le.mp (Finset.le_inf' _ _ fun z _ ↦ neg_le.mp (Finset.le_sup' (-u) (Finset.mem_univ z))))
  rw [show ∑ z : S, P₂ y z * (-u) z = -(∑ z : S, P₂ y z * u z) by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib], Pi.neg_apply, hsup_neg] at hlo
  rw [Matrix.spanSeminorm_def]; linarith

/-- Single-kernel span contraction under uniform minorization on a reference state `z₀`. -/
theorem spanSeminorm_kernel_le_of_minorized {P : S → S → ℝ} (hP : IsRowStochasticKernel P)
    {z₀ : S} {δ : ℝ} (hmin : ∀ x, δ ≤ P x z₀) (u : S → ℝ) :
    Matrix.spanSeminorm (fun x ↦ ∑ z : S, P x z * u z) ≤ (1 - δ) * Matrix.spanSeminorm u :=
  Matrix.spanSeminorm_le_iff.mpr fun x y ↦
    spanSeminorm_apply_le_of_minorized hP hP (hmin x) (hmin y) u

/-- Every finite-state row-stochastic kernel is `1`-Lipschitz in `Matrix.spanSeminorm`. -/
theorem spanSeminorm_kernel_le {P : S → S → ℝ} (hP : IsRowStochasticKernel P) (u : S → ℝ) :
    Matrix.spanSeminorm (fun x ↦ ∑ z : S, P x z * u z) ≤ Matrix.spanSeminorm u :=
  let ⟨z₀⟩ := ‹Nonempty S›
  by simpa using spanSeminorm_kernel_le_of_minorized hP (z₀ := z₀) (δ := 0) (fun x ↦ hP.1 x z₀) u

/-- If `V s₀ = W s₀`, then `supNormDist V W ≤ Matrix.spanSeminorm (V - W)`. -/
theorem supNormDist_le_spanSeminorm_of_eq {V W : S → ℝ} {s₀ : S} (h0 : V s₀ = W s₀) :
    supNormDist V W ≤ Matrix.spanSeminorm (V - W) :=
  (supNormDist_le_iff V W _).mpr fun s ↦ by
    rw [show V s - W s = (V - W) s - (V - W) s₀ by simp [h0]]
    exact Matrix.abs_sub_le_spanSeminorm (V - W) s s₀

/-- The span seminorm of `V - W` is at most twice `supNormDist V W`. -/
theorem spanSeminorm_sub_le_two_mul_supNormDist (V W : S → ℝ) :
    Matrix.spanSeminorm (V - W) ≤ 2 * supNormDist V W :=
  Matrix.spanSeminorm_le_iff.mpr fun x y ↦ by
    have hx := (le_abs_self (V x - W x)).trans (abs_sub_le_supNormDist V W x)
    have hy := (neg_le_abs (V y - W y)).trans (abs_sub_le_supNormDist V W y)
    simp only [Pi.sub_apply]; linarith

/-- Scalar homogeneity of `supNormDist`: `supNormDist (c • V) (c • W) = |c| * supNormDist V W`. -/
@[simp, grind =] theorem supNormDist_smul (c : ℝ) (V W : S → ℝ) :
    supNormDist (c • V) (c • W) = |c| * supNormDist V W := by
  refine le_antisymm ((supNormDist_le_iff ..).mpr fun s ↦ ?_) ?_
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_supNormDist V W s) (abs_nonneg c)
  · obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun u ↦ |V u - W u|)
    rw [supNormDist_def, hs, ← abs_mul, mul_sub]
    simpa only [Pi.smul_apply, smul_eq_mul] using abs_sub_le_supNormDist (c • V) (c • W) s

private lemma tendsto_pow_div_nhds_zero {m : ℕ} (hm : 1 ≤ m) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Tendsto (fun n : ℕ ↦ γ ^ (n / m)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).comp <| tendsto_atTop_atTop.mpr fun b ↦
    ⟨m * b, fun n hn ↦ (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact hn)⟩

private lemma spanSeminorm_iterate_sub_le {T : (S → ℝ) → (S → ℝ)} {m : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hspan_one : ∀ V W, Matrix.spanSeminorm (T V - T W) ≤ Matrix.spanSeminorm (V - W))
    (hspan_m : ∀ V W, Matrix.spanSeminorm (T^[m] V - T^[m] W) ≤ γ * Matrix.spanSeminorm (V - W))
    (n : ℕ) (V W : S → ℝ) :
    Matrix.spanSeminorm (T^[n] V - T^[n] W) ≤ γ ^ (n / m) * Matrix.spanSeminorm (V - W) := by
  have hstep : ∀ k U Z, Matrix.spanSeminorm (T^[k] U - T^[k] Z) ≤ Matrix.spanSeminorm (U - Z) := by
    intro k
    induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro U Z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hspan_one _ _).trans (ih U Z)
  have hblock : ∀ q U Z,
      Matrix.spanSeminorm (T^[m * q] U - T^[m * q] Z) ≤ γ ^ q * Matrix.spanSeminorm (U - Z) := by
    intro q
    induction q with
    | zero => intro _ _; simp
    | succ q ih =>
      intro U Z; rw [show m * (q + 1) = m + m * q by ring, Function.iterate_add_apply,
        Function.iterate_add_apply, pow_succ', mul_assoc]
      exact (hspan_m _ _).trans (mul_le_mul_of_nonneg_left (ih U Z) hγ0)
  conv_lhs =>
    rw [(Nat.div_add_mod n m).symm, Function.iterate_add_apply, Function.iterate_add_apply]
  exact (hblock (n / m) _ _).trans
    (mul_le_mul_of_nonneg_left (hstep (n % m) V W) (pow_nonneg hγ0 _))

private lemma dist_eq_supNormDist (V W : S → ℝ) : dist V W = supNormDist V W :=
  le_antisymm ((dist_pi_le_iff (supNormDist_nonneg V W)).mpr fun s ↦ by
    rw [Real.dist_eq]; exact abs_sub_le_supNormDist V W s)
    ((supNormDist_le_iff V W _).mpr fun s ↦ by rw [← Real.dist_eq]; exact dist_le_pi_dist V W s)

end MinorizationSpan

/-! ### Section 2: Stationary Distributions and Uniform Convergence under Multi-Step Minorization -/

section StationaryErgodicity
variable {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]

private lemma tendsto_pow_mulVec_const_of_pow_minorized {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) {z₀ : S}
    (hmin : ∀ x, δ ≤ (P ^ m) x z₀) (u : S → ℝ) :
    ∃ L : ℝ, ∀ x : S, Tendsto (fun n : ℕ ↦ (P ^ n *ᵥ u) x) atTop (𝓝 L) := by
  have hPm := Submonoid.pow_mem _ hP m
  have hδ1 : δ ≤ 1 := (hmin z₀).trans (Matrix.le_one_of_mem_rowStochastic hPm)
  let low : ℕ → ℝ := fun n ↦ Finset.univ.inf' Finset.univ_nonempty (P ^ n *ᵥ u)
  let high : ℕ → ℝ := fun n ↦ Finset.univ.sup' Finset.univ_nonempty (P ^ n *ᵥ u)
  -- Step 1: Monotonicity of coordinate extrema and convergence of the lower envelope.
  have hlow_mono : Monotone low := monotone_nat_of_le_succ fun n ↦
    Finset.le_inf' Finset.univ_nonempty _ fun x _ ↦ by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      calc low n = ∑ z : S, P x z * low n := by
            rw [← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic hP x, one_mul]
        _ ≤ (P *ᵥ (P ^ n *ᵥ u)) x := Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
            (Finset.inf'_le _ (Finset.mem_univ z)) (Matrix.nonneg_of_mem_rowStochastic hP)
  have hhigh_anti : Antitone high := antitone_nat_of_succ_le fun n ↦
    Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      calc (P *ᵥ (P ^ n *ᵥ u)) x ≤ ∑ z : S, P x z * high n := Finset.sum_le_sum fun z _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' _ (Finset.mem_univ z))
              (Matrix.nonneg_of_mem_rowStochastic hP)
        _ = high n := by rw [← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic hP x, one_mul]
  have hle : ∀ n, low n ≤ high n := fun n ↦ let ⟨x₀⟩ := ‹Nonempty S›;
    (Finset.inf'_le _ (Finset.mem_univ x₀)).trans (Finset.le_sup' _ (Finset.mem_univ x₀))
  have hlow_lim : Tendsto low atTop (𝓝 (⨆ n, low n)) := tendsto_atTop_ciSup hlow_mono
    ⟨high 0, by rintro _ ⟨n, rfl⟩; exact (hle n).trans (hhigh_anti (Nat.zero_le n))⟩
  -- Step 2: Span decay to 0 and squeezing all coordinates to the common limit.
  have hgap : ∀ n, high n - low n ≤ (1 - δ) ^ (n / m) * Matrix.spanSeminorm u := fun n ↦ by
    have hsp : high n - low n = Matrix.spanSeminorm (P ^ n *ᵥ u) := (Matrix.spanSeminorm_def _).symm
    rw [hsp]
    simpa [iterate_mulVec_eq_pow_mulVec] using spanSeminorm_iterate_sub_le (T := fun v ↦ P *ᵥ v)
      (sub_nonneg.mpr hδ1)
      (fun V W ↦ by
        rw [← Matrix.mulVec_sub]
        exact spanSeminorm_kernel_le (isRowStochasticKernel_of_mem_rowStochastic hP) (V - W))
      (fun V W ↦ by
        rw [iterate_mulVec_eq_pow_mulVec, iterate_mulVec_eq_pow_mulVec, ← Matrix.mulVec_sub]
        exact spanSeminorm_kernel_le_of_minorized
          (isRowStochasticKernel_of_mem_rowStochastic hPm) hmin (V - W)) n u 0
  have hgap0 : Tendsto (fun n ↦ high n - low n) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ sub_nonneg.mpr (hle n)) hgap
      (by simpa using ((tendsto_pow_div_nhds_zero hm (sub_nonneg.mpr hδ1)
        (by linarith)).mul_const (Matrix.spanSeminorm u)))
  exact ⟨⨆ n, low n, fun x ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim
    (by simpa only [add_sub_cancel, add_zero] using hlow_lim.add hgap0)
    (fun n ↦ Finset.inf'_le _ (Finset.mem_univ x)) (fun n ↦ Finset.le_sup' _ (Finset.mem_univ x))⟩

/-- Existence, uniqueness, and uniform convergence to the stationary distribution for a finite-state
row-stochastic matrix whose `m`-th power (`m ≥ 1`) is minorized by `δ > 0` at a state `z₀`. -/
theorem exists_isDTMCStationary_and_tendsto_of_pow_minorized {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) {z₀ : S}
    (hmin : ∀ x, δ ≤ (P ^ m) x z₀) :
    ∃ μ : S → ℝ, IsDTMCStationary (fun x y ↦ P x y) μ ∧
      (∀ ν, IsDTMCStationary (fun x y ↦ P x y) ν → ν = μ) ∧
      ∀ x y : S, Tendsto (fun n : ℕ ↦ (P ^ n) x y) atTop (𝓝 (μ y)) := by
  -- Step 1: Entrywise convergence `(P ^ n) x y → μ y` via indicator vectors.
  have hex : ∀ y : S, ∃ c, ∀ x, Tendsto (fun n : ℕ ↦ (P ^ n) x y) atTop (𝓝 c) := fun y ↦ by
    obtain ⟨L, hL⟩ := tendsto_pow_mulVec_const_of_pow_minorized hP hm hδ hmin (Pi.single y 1)
    exact ⟨L, fun x ↦ by simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hL x⟩
  let μ : S → ℝ := fun y ↦ Classical.choose (hex y)
  have hconv : ∀ x y, Tendsto (fun n : ℕ ↦ (P ^ n) x y) atTop (𝓝 (μ y)) :=
    fun x y ↦ Classical.choose_spec (hex y) x
  obtain ⟨x₀⟩ := ‹Nonempty S›
  -- Step 2: Verify `μ` is a stationary probability distribution for `P`.
  have hμ_stat : IsDTMCStationary (fun x y ↦ P x y) μ := by
    refine ⟨⟨fun y ↦ ge_of_tendsto' (hconv x₀ y) fun n ↦
        Matrix.nonneg_of_mem_rowStochastic (Submonoid.pow_mem _ hP n), ?_⟩, fun t ↦ ?_⟩
    · have hlim := tendsto_finsetSum Finset.univ fun y _ ↦ hconv x₀ y
      rw [show (fun n : ℕ ↦ ∑ y : S, (P ^ n) x₀ y) = fun _ ↦ (1 : ℝ) from funext fun n ↦
        Matrix.sum_row_of_mem_rowStochastic (Submonoid.pow_mem _ hP n) x₀] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    · have hlhs := tendsto_finsetSum Finset.univ fun s _ ↦ (hconv x₀ s).mul_const (P s t)
      rw [show (fun n : ℕ ↦ ∑ s : S, (P ^ n) x₀ s * P s t) = fun n ↦ (P ^ (n + 1)) x₀ t from
        funext fun n ↦ by rw [pow_succ, Matrix.mul_apply]] at hlhs
      exact tendsto_nhds_unique hlhs ((hconv x₀ t).comp (tendsto_add_atTop_nat 1))
  -- Step 3: Uniqueness of stationary distributions via invariance under `P ^ n`.
  refine ⟨μ, hμ_stat, fun ν hν ↦ funext fun t ↦ ?_, hconv⟩
  have hpow : ∀ n t, ∑ x : S, ν x * (P ^ n) x t = ν t := fun n ↦ by
    induction n with
    | zero => intro t; simp [Matrix.one_apply]
    | succ n ih =>
      intro t; calc ∑ x : S, ν x * (P ^ (n + 1)) x t
          = ∑ x : S, ν x * ∑ s : S, (P ^ n) x s * P s t :=
            Finset.sum_congr rfl fun x _ ↦ by rw [pow_succ, Matrix.mul_apply]
        _ = ∑ s : S, (∑ x : S, ν x * (P ^ n) x s) * P s t := by
            simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul ..).symm
        _ = ν t := by simp_rw [ih]; exact hν.2 t
  have hlim := tendsto_finsetSum Finset.univ fun x _ ↦ (hconv x t).const_mul (ν x)
  rw [← Finset.sum_mul, hν.1.2, one_mul, show (fun n : ℕ ↦ ∑ x : S, ν x * (P ^ n) x t) =
    fun _ ↦ ν t from funext fun n ↦ hpow n t] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- Existence and uniqueness of a stationary distribution under multi-step minorization. -/
theorem existsUnique_isDTMCStationary_of_pow_minorized {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) {z₀ : S}
    (hmin : ∀ x, δ ≤ (P ^ m) x z₀) : ∃! μ : S → ℝ, IsDTMCStationary (fun x y ↦ P x y) μ :=
  let ⟨μ, hμ, huniq, _⟩ := exists_isDTMCStationary_and_tendsto_of_pow_minorized hP hm hδ hmin
  ⟨μ, hμ, huniq⟩

/-- Existence and uniqueness of a CTMC global-balance stationary distribution when the uniformized
transition matrix satisfies multi-step single-state minorization. -/
theorem existsUnique_isCTMCGlobalBalance_of_uniformized_minorized {Q : S → S → ℝ} {ν : ℝ}
    (hQ : IsNonnegOffDiag Q) (hν : IsUniformizationBound Q ν) {m : ℕ} (hm : 1 ≤ m) {δ : ℝ}
    (hδ : 0 < δ) {z₀ : S} (hmin : ∀ x, δ ≤ (Matrix.of (uniformizedMatrix Q ν) ^ m) x z₀) :
    ∃! μ : S → ℝ, IsCTMCGlobalBalance Q μ := by
  obtain ⟨μ, hμ, huniq⟩ := existsUnique_isDTMCStationary_of_pow_minorized
    (mem_rowStochastic_of_isRowStochasticKernel (isRowStochasticKernel_uniformizedMatrix hQ hν))
    hm hδ hmin
  have hiff := isDTMCStationary_uniformizedMatrix_iff_isCTMCGlobalBalance Q hν.1.ne'
  exact ⟨μ, (hiff μ).mp hμ, fun σ hσ ↦ huniq σ ((hiff σ).mpr hσ)⟩

end StationaryErgodicity

/-! ### Section 3: Shift-Equivariant Span-Contraction Fixed-Point and Pinned RVI Convergence -/

section ShiftEquivariantRVI

/-- For any shift-equivariant operator `T`, the `n`-th pinned relative value iterate (`n ≥ 1`)
equals `T^[n] V x - T^[n] V s₀`. -/
theorem pinnedValueIter_eq_iterate_sub {S : Type*} {T : (S → ℝ) → (S → ℝ)}
    (hshift : ∀ V c x, T (fun y ↦ V y + c) x = T V x + c)
    (s₀ : S) {n : ℕ} (hn : 1 ≤ n) (V : S → ℝ) (x : S) :
    pinnedValueIter T s₀ n V x = T^[n] V x - T^[n] V s₀ := by
  induction n generalizing x with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [pinnedValueIter_succ, pinnedValueIter_zero]
    | succ k =>
      have hk : pinnedValueIter T s₀ (k + 1) V = fun y ↦ T^[k + 1] V y + (-T^[k + 1] V s₀) :=
        funext fun y ↦ by rw [ih (Nat.succ_le_succ (Nat.zero_le k)) y]; ring
      rw [pinnedValueIter_succ, hk, hshift, hshift]; simp only [Function.iterate_succ_apply']; ring

private lemma pinnedValueIter_eq_iterate_one {S : Type*} (T : (S → ℝ) → (S → ℝ)) (s₀ : S)
    (n : ℕ) (V : S → ℝ) :
    pinnedValueIter T s₀ n V = (fun U ↦ pinnedValueIter T s₀ 1 U)^[n] V := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]; funext x
    simp [pinnedValueIter_succ, pinnedValueIter_zero]

/-- **Multi-step span-contraction fixed-point and RVI convergence theorem**: a shift-equivariant
operator `T` on `S → ℝ` that is `1`-Lipschitz in `Matrix.spanSeminorm`, contracts
`Matrix.spanSeminorm` by `γ ∈ [0, 1)` over `m ≥ 1` steps, and is `L`-Lipschitz in `supNormDist`
admits a unique pinned fixed point `hStar` (`hStar s₀ = 0`), a unique pinned average-cost solution
`(T hStar s₀, hStar)`, and global geometric RVI convergence at rate `γ ^ (n / m)`. -/
theorem existsUnique_pinned_fixed_and_tendsto_of_span_contraction {S : Type*} [Fintype S]
    [Nonempty S] {T : (S → ℝ) → (S → ℝ)} (s₀ : S) {m : ℕ} (hm : 1 ≤ m) {γ L : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hshift : ∀ V c x, T (fun y ↦ V y + c) x = T V x + c)
    (hspan_one : ∀ V W, Matrix.spanSeminorm (T V - T W) ≤ Matrix.spanSeminorm (V - W))
    (hspan_m : ∀ V W, Matrix.spanSeminorm (T^[m] V - T^[m] W) ≤ γ * Matrix.spanSeminorm (V - W))
    (hlip : ∀ V W, supNormDist (T V) (T W) ≤ L * supNormDist V W) :
    ∃ hStar : S → ℝ,
      (hStar s₀ = 0 ∧ pinnedValueIter T s₀ 1 hStar = hStar) ∧
      (∀ V : S → ℝ, pinnedValueIter T s₀ 1 V = V → V = hStar) ∧
      (∀ (J : ℝ) (V : S → ℝ), V s₀ = 0 → (∀ x, J + V x = T V x) → J = T hStar s₀ ∧ V = hStar) ∧
      ∀ V₀ : S → ℝ,
        (∀ n, 1 ≤ n → supNormDist (pinnedValueIter T s₀ n V₀) hStar ≤
            γ ^ (n / m) * Matrix.spanSeminorm (V₀ - hStar)) ∧
        Tendsto (fun n : ℕ ↦ supNormDist (pinnedValueIter T s₀ n V₀) hStar) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ T (pinnedValueIter T s₀ n V₀) s₀) atTop (𝓝 (T hStar s₀)) ∧
        ∀ ε > 0, ∀ᶠ n in atTop,
          supNormDist (pinnedValueIter T s₀ (n + 1) V₀) (pinnedValueIter T s₀ n V₀) < ε := by
  let R : (S → ℝ) → (S → ℝ) := fun V ↦ pinnedValueIter T s₀ 1 V
  -- Step 1: `n`-step pinned difference bound via shift equivariance.
  have hdist_iter : ∀ n, 1 ≤ n → ∀ V W,
      supNormDist (R^[n] V) (R^[n] W) ≤ γ ^ (n / m) * Matrix.spanSeminorm (V - W) := by
    intro n hn V W; rw [← pinnedValueIter_eq_iterate_one, ← pinnedValueIter_eq_iterate_one]
    have hsub : pinnedValueIter T s₀ n V - pinnedValueIter T s₀ n W =
        (T^[n] V - T^[n] W) + Function.const S (-(T^[n] V s₀ - T^[n] W s₀)) :=
      funext fun x ↦ by
        simp only [Pi.sub_apply, Pi.add_apply, Function.const_apply,
          pinnedValueIter_eq_iterate_sub hshift s₀ hn]; ring
    calc _ ≤ Matrix.spanSeminorm (pinnedValueIter T s₀ n V - pinnedValueIter T s₀ n W) :=
          supNormDist_le_spanSeminorm_of_eq (by rw [pinnedValueIter_ref_eq_zero T s₀ hn V,
            pinnedValueIter_ref_eq_zero T s₀ hn W])
      _ = Matrix.spanSeminorm (T^[n] V - T^[n] W) := by rw [hsub, Matrix.spanSeminorm_add_const]
      _ ≤ _ := spanSeminorm_iterate_sub_le hγ0 hspan_one hspan_m n V W
  -- Step 2: Obtain a Banach contraction on an iterate `R^[K]` and its unique fixed point `hStar`.
  obtain ⟨k, hk1, hk_lt⟩ := (eventually_ge_atTop 1 |>.and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))).exists
  let K : ℕ := m * k; let ρ : NNReal := ⟨2 * γ ^ k, by positivity⟩
  have hcontr : ContractingWith ρ (R^[K]) := by
    refine ⟨by change (2 * γ ^ k : ℝ) < 1; linarith, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
    rw [dist_eq_supNormDist, dist_eq_supNormDist]
    have h1 := hdist_iter K (Nat.mul_le_mul hm hk1) V W; rw [Nat.mul_div_right k hm] at h1
    calc _ ≤ γ ^ k * Matrix.spanSeminorm (V - W) := h1
      _ ≤ γ ^ k * (2 * supNormDist V W) :=
          mul_le_mul_of_nonneg_left (spanSeminorm_sub_le_two_mul_supNormDist V W) (pow_nonneg hγ0 k)
      _ = (ρ : ℝ) * supNormDist V W := by change _ = (2 * γ ^ k) * _; ring
  set hStar : S → ℝ := hcontr.fixedPoint (R^[K])
  have hfixR : R hStar = hStar := hcontr.isFixedPt_fixedPoint_iterate
  have huniqR : ∀ V, pinnedValueIter T s₀ 1 V = V → V = hStar :=
    fun V hV ↦ hcontr.fixedPoint_unique (Function.IsFixedPt.iterate hV K)
  refine ⟨hStar, ⟨(gain_add_eq_of_pinnedValueIter_one_eq hfixR).1, hfixR⟩, huniqR,
    fun J V hV0 hEq ↦ ?_, fun V₀ ↦ ?_⟩
  -- Step 3: Uniqueness of pinned average-cost solutions `(J, V)`.
  · have hJ : J = T V s₀ := by have hs := hEq s₀; rw [hV0, add_zero] at hs; exact hs
    have hVeq : V = hStar := huniqR V (funext fun x ↦ by
      simp only [pinnedValueIter_succ, pinnedValueIter_zero]; linarith [hEq x, hJ])
    exact ⟨hVeq ▸ hJ, hVeq⟩
  -- Step 4: Global geometric convergence of iterates, gain estimates, and Cauchy steps.
  · have hgeom : ∀ n, 1 ≤ n → supNormDist (pinnedValueIter T s₀ n V₀) hStar ≤
        γ ^ (n / m) * Matrix.spanSeminorm (V₀ - hStar) := fun n hn ↦ by
      have hfix_n : R^[n] hStar = hStar := Function.IsFixedPt.iterate hfixR n
      conv_lhs => rw [pinnedValueIter_eq_iterate_one, ← hfix_n]
      exact hdist_iter n hn V₀ hStar
    have hconv_dist : Tendsto (fun n ↦ supNormDist (pinnedValueIter T s₀ n V₀) hStar) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ supNormDist_nonneg _ _)
        (eventually_ge_atTop 1 |>.mono fun n hn ↦ hgeom n hn)
        (by simpa using ((tendsto_pow_div_nhds_zero hm hγ0 hγ1).mul_const
          (Matrix.spanSeminorm (V₀ - hStar))))
    refine ⟨hgeom, hconv_dist, tendsto_iff_norm_sub_tendsto_zero.mpr (by
      simpa [Real.norm_eq_abs] using squeeze_zero (fun _ ↦ abs_nonneg _)
        (fun n ↦ (abs_sub_le_supNormDist _ _ s₀).trans (hlip _ _))
        (by simpa using hconv_dist.const_mul L)), fun ε hε ↦ (squeeze_zero
      (fun _ ↦ supNormDist_nonneg _ _)
      (fun n ↦ (supNormDist_triangle _ hStar _).trans_eq (by rw [supNormDist_comm hStar]))
      (by simpa using (hconv_dist.comp (tendsto_add_atTop_nat 1)).add hconv_dist)).eventually
      (Iio_mem_nhds hε)⟩

end ShiftEquivariantRVI

/-! ### Section 4: Discrete-Time and Damped Continuous-Time Average-Cost Bellman RVI -/

section DiscreteBellmanOp
variable {S A : Type*} [Fintype S]

/-- Discrete-time average-cost Bellman operator
`V ↦ (x ↦ cost x + ⨅ a : A, ∑ y : S, P_act x a y * V y)`. -/
@[expose] def discreteBellmanOp (cost : S → ℝ) (P_act : S → A → S → ℝ) (V : S → ℝ) (x : S) : ℝ :=
  cost x + ⨅ a : A, ∑ y : S, P_act x a y * V y

lemma discreteBellmanOp_def (cost : S → ℝ) (P_act : S → A → S → ℝ) (V : S → ℝ) (x : S) :
    discreteBellmanOp cost P_act V x = cost x + ⨅ a : A, ∑ y : S, P_act x a y * V y := rfl

/-- Action-indexed expectations under row-stochastic kernels are bounded below. -/
theorem bddBelow_range_sum_mul_of_isRowStochasticKernel [Nonempty S]
    {P_act : S → A → S → ℝ} (hP : ∀ a, IsRowStochasticKernel (fun x y ↦ P_act x a y))
    (V : S → ℝ) (x : S) : BddBelow (Set.range fun a : A ↦ ∑ y : S, P_act x a y * V y) := by
  refine ⟨Finset.univ.inf' Finset.univ_nonempty V, ?_⟩; rintro _ ⟨a, rfl⟩
  calc _ = ∑ y : S, P_act x a y * Finset.univ.inf' Finset.univ_nonempty V := by
        rw [← Finset.sum_mul, (hP a).2 x, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le V (Finset.mem_univ y)) ((hP a).1 x y)

/-- Under row-stochastic action kernels, `IsDiscreteAvgBellmanSol` reduces to
`∀ x, J + V x = discreteBellmanOp cost P_act V x`. -/
theorem isDiscreteAvgBellmanSol_iff_discreteBellmanOp [Nonempty S]
    {P_act : S → A → S → ℝ} (hP : ∀ a, IsRowStochasticKernel (fun x y ↦ P_act x a y))
    (cost : S → ℝ) (J : ℝ) (V : S → ℝ) :
    IsDiscreteAvgBellmanSol cost P_act J V ↔ ∀ x, J + V x = discreteBellmanOp cost P_act V x := by
  simp only [isDiscreteAvgBellmanSol_iff, discreteBellmanOp_def]
  exact forall_congr' fun x ↦ and_iff_right (bddBelow_range_sum_mul_of_isRowStochasticKernel hP V x)

/-- Shift equivariance of `discreteBellmanOp` for row-stochastic action kernels. -/
theorem discreteBellmanOp_add_const [Nonempty S] [Nonempty A]
    {P_act : S → A → S → ℝ} (hP : ∀ a, IsRowStochasticKernel (fun x y ↦ P_act x a y))
    (cost V : S → ℝ) (c : ℝ) (x : S) :
    discreteBellmanOp cost P_act (fun y ↦ V y + c) x = discreteBellmanOp cost P_act V x + c := by
  have hfun : (fun a : A ↦ ∑ y : S, P_act x a y * (V y + c)) =
      fun a : A ↦ (∑ y : S, P_act x a y * V y) + c := funext fun a ↦ by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hP a).2 x, one_mul]
  rw [discreteBellmanOp_def, discreteBellmanOp_def, hfun,
    ← ciInf_add (bddBelow_range_sum_mul_of_isRowStochasticKernel hP V x) c, add_assoc]

private lemma discreteBellmanOp_sub_le [Nonempty S] [Nonempty A]
    {P_act : S → A → S → ℝ} (hP : ∀ a, IsRowStochasticKernel (fun x y ↦ P_act x a y))
    (cost : S → ℝ) {U Z : S → ℝ} {C : ℝ} (hC : ∀ z, U z - Z z ≤ C) (x : S) :
    discreteBellmanOp cost P_act U x - discreteBellmanOp cost P_act Z x ≤ C := by
  have hinf : ⨅ a : A, ∑ z : S, P_act x a z * U z ≤
      (⨅ a : A, ∑ z : S, P_act x a z * Z z) + C := by
    rw [ciInf_add (bddBelow_range_sum_mul_of_isRowStochasticKernel hP Z x)]
    refine le_ciInf fun a ↦ (ciInf_le
      (bddBelow_range_sum_mul_of_isRowStochasticKernel hP U x) a).trans ?_
    have hd : ∑ z : S, P_act x a z * U z - ∑ z : S, P_act x a z * Z z ≤ C :=
      calc _ = ∑ z : S, P_act x a z * (U z - Z z) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ z : S, P_act x a z * C :=
            Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hC z) ((hP a).1 x z)
        _ = C := by rw [← Finset.sum_mul, (hP a).2 x, one_mul]
    linarith
  rw [discreteBellmanOp_def, discreteBellmanOp_def]; linarith

/-- The discrete-time Bellman operator is `1`-Lipschitz in `supNormDist`. -/
theorem supNormDist_discreteBellmanOp_le [Nonempty S] [Nonempty A]
    {P_act : S → A → S → ℝ} (hP : ∀ a, IsRowStochasticKernel (fun x y ↦ P_act x a y))
    (cost V W : S → ℝ) :
    supNormDist (discreteBellmanOp cost P_act V) (discreteBellmanOp cost P_act W) ≤
      supNormDist V W :=
  (supNormDist_le_iff ..).mpr fun x ↦ abs_sub_le_iff.mpr
    ⟨discreteBellmanOp_sub_le hP cost
        (fun z ↦ (le_abs_self _).trans (abs_sub_le_supNormDist V W z)) x,
      discreteBellmanOp_sub_le hP cost
        (fun z ↦ (le_abs_self _).trans (supNormDist_comm V W ▸ abs_sub_le_supNormDist W V z)) x⟩

/-- The discrete-time Bellman operator is `1`-Lipschitz in `Matrix.spanSeminorm`. -/
theorem spanSeminorm_discreteBellmanOp_le [Nonempty S] [Nonempty A]
    {P_act : S → A → S → ℝ} (hP : ∀ a, IsRowStochasticKernel (fun x y ↦ P_act x a y))
    (cost V W : S → ℝ) :
    Matrix.spanSeminorm (discreteBellmanOp cost P_act V - discreteBellmanOp cost P_act W) ≤
      Matrix.spanSeminorm (V - W) :=
  Matrix.spanSeminorm_le_iff.mpr fun x y ↦ by
    have hup := discreteBellmanOp_sub_le hP cost (U := V) (Z := W)
      (C := Finset.univ.sup' Finset.univ_nonempty (V - W))
      (fun z ↦ Finset.le_sup' (V - W) (Finset.mem_univ z)) x
    have hlo := discreteBellmanOp_sub_le hP cost (U := W) (Z := V)
      (C := -(Finset.univ.inf' Finset.univ_nonempty (V - W)))
      (fun z ↦ by
        have hz : Finset.univ.inf' Finset.univ_nonempty (V - W) ≤ V z - W z :=
          Finset.inf'_le (V - W) (Finset.mem_univ z)
        linarith) y
    have hsp := Matrix.spanSeminorm_def (V - W)
    change (discreteBellmanOp cost P_act V x - discreteBellmanOp cost P_act W x) -
      (discreteBellmanOp cost P_act V y - discreteBellmanOp cost P_act W y) ≤
      Matrix.spanSeminorm (V - W)
    rw [hsp]; linarith

end DiscreteBellmanOp

section MultiStepDoeblin
variable {S A : Type*} [Fintype S] [DecidableEq S]

/-- Multi-step transition matrix along a nonstationary deterministic policy sequence
`π : Fin m → S → A`. -/
@[expose] def policyKernelProd (P_act : S → A → S → ℝ) :
    (m : ℕ) → (Fin m → S → A) → Matrix S S ℝ
  | 0, _ => 1
  | m + 1, π =>
      Matrix.of (fun x y ↦ P_act x (π 0 x) y) * policyKernelProd P_act m (fun k ↦ π k.succ)

@[simp, grind =] lemma policyKernelProd_zero (P_act : S → A → S → ℝ) (π : Fin 0 → S → A) :
    policyKernelProd P_act 0 π = 1 := rfl

@[simp, grind =] lemma policyKernelProd_succ (P_act : S → A → S → ℝ) (m : ℕ)
    (π : Fin (m + 1) → S → A) : policyKernelProd P_act (m + 1) π =
      Matrix.of (fun x y ↦ P_act x (π 0 x) y) * policyKernelProd P_act m (fun k ↦ π k.succ) := rfl

/-- For a constant policy sequence, `policyKernelProd` reduces to the `m`-th matrix power. -/
theorem policyKernelProd_const (P_act : S → A → S → ℝ) (m : ℕ) (π₀ : S → A) :
    policyKernelProd P_act m (fun _ ↦ π₀) = Matrix.of (fun x y ↦ P_act x (π₀ x) y) ^ m := by
  induction m with | zero => simp | succ m ih => rw [policyKernelProd_succ, ih, pow_succ']

/-- Every multi-step policy kernel product of row-stochastic action kernels is row-stochastic. -/
theorem policyKernelProd_mem_rowStochastic {P_act : S → A → S → ℝ}
    (hP : ∀ a, IsRowStochasticKernel (fun x y ↦ P_act x a y)) (m : ℕ) (π : Fin m → S → A) :
    policyKernelProd P_act m π ∈ Matrix.rowStochastic ℝ S := by
  induction m with
  | zero => exact Submonoid.one_mem _
  | succ m ih =>
    rw [policyKernelProd_succ]
    exact Submonoid.mul_mem _ (Matrix.mem_rowStochastic_iff_sum.mpr
      ⟨fun x y ↦ (hP (π 0 x)).1 x y, fun x ↦ (hP (π 0 x)).2 x⟩) (ih _)

/-- Multi-step Doeblin minorization: `1 ≤ m`, `0 < δ`, and every `m`-step policy sequence `π`
hits `z₀` from every initial state `x` with probability at least `δ`. -/
@[expose] def IsMultiStepDoeblin (P_act : S → A → S → ℝ) (m : ℕ) (δ : ℝ) (z₀ : S) : Prop :=
  1 ≤ m ∧ 0 < δ ∧ ∀ (π : Fin m → S → A) (x : S), δ ≤ policyKernelProd P_act m π x z₀

lemma isMultiStepDoeblin_def (P_act : S → A → S → ℝ) (m : ℕ) (δ : ℝ) (z₀ : S) :
    IsMultiStepDoeblin P_act m δ z₀ =
      (1 ≤ m ∧ 0 < δ ∧ ∀ (π : Fin m → S → A) (x : S), δ ≤ policyKernelProd P_act m π x z₀) := rfl

@[simp, grind =] lemma isMultiStepDoeblin_iff (P_act : S → A → S → ℝ) (m : ℕ) (δ : ℝ) (z₀ : S) :
    IsMultiStepDoeblin P_act m δ z₀ ↔
      1 ≤ m ∧ 0 < δ ∧ ∀ (π : Fin m → S → A) (x : S), δ ≤ policyKernelProd P_act m π x z₀ :=
  Iff.rfl

/-- Under row-stochastic action kernels and nonempty action space, any Doeblin constant satisfies
`δ ≤ 1`. -/
theorem IsMultiStepDoeblin.le_one [Nonempty A] {P_act : S → A → S → ℝ}
    {m : ℕ} {δ : ℝ} {z₀ : S} (hD : IsMultiStepDoeblin P_act m δ z₀)
    (hP : ∀ a, IsRowStochasticKernel (fun x y ↦ P_act x a y)) : δ ≤ 1 :=
  let ⟨a₀⟩ := ‹Nonempty A›; (hD.2.2 (fun _ _ ↦ a₀) z₀).trans
    (Matrix.le_one_of_mem_rowStochastic (policyKernelProd_mem_rowStochastic hP m _))

private lemma exists_policyKernelProd_iterate_sub_le [Nonempty S] [Nonempty A]
    {P_act : S → A → S → ℝ} (hP : ∀ a, IsRowStochasticKernel (fun x y ↦ P_act x a y))
    (cost V W : S → ℝ) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ π : Fin k → S → A, ∀ x : S,
      (discreteBellmanOp cost P_act)^[k] V x - (discreteBellmanOp cost P_act)^[k] W x ≤
        (policyKernelProd P_act k π *ᵥ (V - W)) x + (k : ℝ) * ε := by
  let T := discreteBellmanOp cost P_act
  induction k with
  | zero => exact ⟨Fin.elim0, fun x ↦ by simp [policyKernelProd_zero]⟩
  | succ k ih =>
    obtain ⟨π_tail, htail⟩ := ih
    have hhead : ∀ x : S, ∃ a : A, ∑ y : S, P_act x a y * T^[k] W y ≤
        (⨅ b : A, ∑ y : S, P_act x b y * T^[k] W y) + ε :=
      fun x ↦ let ⟨a, ha⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hε); ⟨a, ha.le⟩
    let π_head : S → A := fun x ↦ Classical.choose (hhead x)
    refine ⟨Fin.cons π_head π_tail, fun x ↦ ?_⟩
    have hV_le : T^[k + 1] V x ≤ cost x + ∑ y : S, P_act x (π_head x) y * T^[k] V y := by
      rw [Function.iterate_succ_apply']; dsimp only [T]; rw [discreteBellmanOp_def]
      exact add_le_add_right
        (ciInf_le (bddBelow_range_sum_mul_of_isRowStochasticKernel hP _ x) (π_head x)) _
    have hW_ge : cost x + ∑ y : S, P_act x (π_head x) y * T^[k] W y - ε ≤ T^[k + 1] W x := by
      rw [Function.iterate_succ_apply']; dsimp only [T]; rw [discreteBellmanOp_def]
      linarith [Classical.choose_spec (hhead x)]
    have hstep_sum : ∑ y : S, P_act x (π_head x) y * (T^[k] V y - T^[k] W y) ≤
        (policyKernelProd P_act (k + 1) (Fin.cons π_head π_tail) *ᵥ (V - W)) x + (k : ℝ) * ε :=
      calc _ ≤ ∑ y : S, P_act x (π_head x) y *
              ((policyKernelProd P_act k π_tail *ᵥ (V - W)) y + (k : ℝ) * ε) :=
            Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (htail y) ((hP (π_head x)).1 x y)
        _ = (∑ y : S, P_act x (π_head x) y * (policyKernelProd P_act k π_tail *ᵥ (V - W)) y) +
              (∑ y : S, P_act x (π_head x) y) * ((k : ℝ) * ε) := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        _ = _ := by
            rw [(hP (π_head x)).2 x, one_mul, policyKernelProd_succ, ← Matrix.mulVec_mulVec]; rfl
    have hdiff : ∑ y : S, P_act x (π_head x) y * T^[k] V y -
        ∑ y : S, P_act x (π_head x) y * T^[k] W y =
        ∑ y : S, P_act x (π_head x) y * (T^[k] V y - T^[k] W y) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    push_cast; linarith

/-- **Multi-step Bellman span contraction**: under row-stochastic action kernels and
`IsMultiStepDoeblin P_act m δ z₀`, `(discreteBellmanOp cost P_act)^[m]` contracts
`Matrix.spanSeminorm` by `1 - δ` without requiring compactness of `A`. -/
theorem spanSeminorm_iterate_discreteBellmanOp_le [Nonempty S] [Nonempty A]
    {P_act : S → A → S → ℝ} (hP : ∀ a, IsRowStochasticKernel (fun x y ↦ P_act x a y))
    {m : ℕ} {δ : ℝ} {z₀ : S} (hD : IsMultiStepDoeblin P_act m δ z₀) (cost V W : S → ℝ) :
    Matrix.spanSeminorm
        ((discreteBellmanOp cost P_act)^[m] V - (discreteBellmanOp cost P_act)^[m] W) ≤
      (1 - δ) * Matrix.spanSeminorm (V - W) := by
  refine Matrix.spanSeminorm_le_iff.mpr fun x y ↦ le_of_forall_pos_le_add fun η hη ↦ ?_
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hD.1; omega)
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hD.1
    linarith
  set ε : ℝ := η / (2 * (m : ℝ))
  obtain ⟨π₁, hπ₁⟩ := exists_policyKernelProd_iterate_sub_le hP cost V W (div_pos hη hm_pos) m
  obtain ⟨π₂, hπ₂⟩ := exists_policyKernelProd_iterate_sub_le hP cost W V (div_pos hη hm_pos) m
  set P₁ := policyKernelProd P_act m π₁; set P₂ := policyKernelProd P_act m π₂
  have hspan := spanSeminorm_apply_le_of_minorized
    (isRowStochasticKernel_of_mem_rowStochastic (policyKernelProd_mem_rowStochastic hP m π₁))
    (isRowStochasticKernel_of_mem_rowStochastic (policyKernelProd_mem_rowStochastic hP m π₂))
    (hD.2.2 π₁ x) (hD.2.2 π₂ y) (V - W)
  have h1 := hπ₁ x; have h2 := hπ₂ y
  rw [show (P₂ *ᵥ (W - V)) y = -(P₂ *ᵥ (V - W)) y by
    rw [show W - V = -(V - W) by ext; simp, Matrix.mulVec_neg, Pi.neg_apply]] at h2
  have h2mε : 2 * ((m : ℝ) * ε) = η := by dsimp [ε]; field_simp [hm0]
  have hmul₁ : (P₁ *ᵥ (V - W)) x = ∑ z : S, P₁ x z * (V - W) z := rfl
  have hmul₂ : (P₂ *ᵥ (V - W)) y = ∑ z : S, P₂ y z * (V - W) z := rfl
  simp only [Pi.sub_apply]; linarith

/-- Existence and uniqueness of a pinned solution `(J*, W*)` (`W* s₀ = 0`) to the discrete-time
average-cost Bellman equation under multi-step Doeblin minorization. -/
theorem existsUnique_isDiscreteAvgBellmanSol_pinned_of_isMultiStepDoeblin [Nonempty S] [Nonempty A]
    {P_act : S → A → S → ℝ} (hP : ∀ a, IsRowStochasticKernel (fun x y ↦ P_act x a y))
    {m : ℕ} {δ : ℝ} {z₀ : S} (hD : IsMultiStepDoeblin P_act m δ z₀) (cost : S → ℝ) (s₀ : S) :
    ∃! p : ℝ × (S → ℝ), p.2 s₀ = 0 ∧ IsDiscreteAvgBellmanSol cost P_act p.1 p.2 := by
  obtain ⟨hStar, ⟨hh0, hfix⟩, -, huniqSol, -⟩ :=
    existsUnique_pinned_fixed_and_tendsto_of_span_contraction (T := discreteBellmanOp cost P_act)
      (L := 1) s₀ hD.1 (sub_nonneg.mpr (hD.le_one hP)) (by linarith [hD.2.1])
      (discreteBellmanOp_add_const hP cost) (spanSeminorm_discreteBellmanOp_le hP cost)
      (spanSeminorm_iterate_discreteBellmanOp_le hP hD cost)
      (fun V W ↦ by simpa only [one_mul] using supNormDist_discreteBellmanOp_le hP cost V W)
  refine ⟨(discreteBellmanOp cost P_act hStar s₀, hStar),
    ⟨hh0, (isDiscreteAvgBellmanSol_iff_discreteBellmanOp hP cost _ _).mpr
      (gain_add_eq_of_pinnedValueIter_one_eq hfix).2⟩, fun ⟨J, V⟩ ⟨hV0, hsol⟩ ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := huniqSol J V hV0
    ((isDiscreteAvgBellmanSol_iff_discreteBellmanOp hP cost J V).mp hsol)
  rfl

/-- Global geometric convergence of pinned relative value iteration for `discreteBellmanOp` under
multi-step Doeblin minorization. -/
theorem tendsto_pinnedValueIter_discreteBellmanOp [Nonempty S] [Nonempty A]
    {P_act : S → A → S → ℝ} (hP : ∀ a, IsRowStochasticKernel (fun x y ↦ P_act x a y))
    {m : ℕ} {δ : ℝ} {z₀ : S} (hD : IsMultiStepDoeblin P_act m δ z₀)
    {cost : S → ℝ} {s₀ : S} {JStar : ℝ} {WStar : S → ℝ}
    (hpin : WStar s₀ = 0) (hsol : IsDiscreteAvgBellmanSol cost P_act JStar WStar) (W₀ : S → ℝ) :
    (∀ n, 1 ≤ n → supNormDist (pinnedValueIter (discreteBellmanOp cost P_act) s₀ n W₀) WStar ≤
        (1 - δ) ^ (n / m) * Matrix.spanSeminorm (W₀ - WStar)) ∧
      Tendsto (fun n ↦ supNormDist (pinnedValueIter (discreteBellmanOp cost P_act) s₀ n W₀) WStar)
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ discreteBellmanOp cost P_act
        (pinnedValueIter (discreteBellmanOp cost P_act) s₀ n W₀) s₀) atTop (𝓝 JStar) ∧
      ∀ ε > 0, ∀ᶠ n in atTop,
        supNormDist (pinnedValueIter (discreteBellmanOp cost P_act) s₀ (n + 1) W₀)
          (pinnedValueIter (discreteBellmanOp cost P_act) s₀ n W₀) < ε := by
  obtain ⟨hStar, -, -, huniqSol, hconv⟩ :=
    existsUnique_pinned_fixed_and_tendsto_of_span_contraction (T := discreteBellmanOp cost P_act)
      (L := 1) s₀ hD.1 (sub_nonneg.mpr (hD.le_one hP)) (by linarith [hD.2.1])
      (discreteBellmanOp_add_const hP cost) (spanSeminorm_discreteBellmanOp_le hP cost)
      (spanSeminorm_iterate_discreteBellmanOp_le hP hD cost)
      (fun V W ↦ by simpa only [one_mul] using supNormDist_discreteBellmanOp_le hP cost V W)
  obtain ⟨rfl, rfl⟩ := huniqSol JStar WStar hpin
    ((isDiscreteAvgBellmanSol_iff_discreteBellmanOp hP cost JStar WStar).mp hsol)
  exact hconv W₀

end MultiStepDoeblin

section DampedContinuousBellman
variable {S A : Type*} [Fintype S] [DecidableEq S]

/-- Damped continuous-time decomposed arrival--departure Bellman operator at rate `ν`. -/
@[expose] def dampedDecomposedOp (cost : S → ℝ) (Q_arr : S → S → ℝ) (Q_dep : S → A → S → ℝ)
    (ν : ℝ) (V : S → ℝ) (x : S) : ℝ :=
  (1 - ν⁻¹) * V x + ν⁻¹ * (arrivalBellmanOp cost Q_arr V x + departureBellmanOp Q_dep V x)

lemma dampedDecomposedOp_def (cost : S → ℝ) (Q_arr : S → S → ℝ) (Q_dep : S → A → S → ℝ)
    (ν : ℝ) (V : S → ℝ) (x : S) : dampedDecomposedOp cost Q_arr Q_dep ν V x =
      (1 - ν⁻¹) * V x + ν⁻¹ * (arrivalBellmanOp cost Q_arr V x + departureBellmanOp Q_dep V x) :=
  rfl

@[simp, grind =] lemma dampedDecomposedOp_one (cost : S → ℝ) (Q_arr : S → S → ℝ)
    (Q_dep : S → A → S → ℝ) (V : S → ℝ) (x : S) :
    dampedDecomposedOp cost Q_arr Q_dep 1 V x =
      arrivalBellmanOp cost Q_arr V x + departureBellmanOp Q_dep V x := by
  simp [dampedDecomposedOp_def]

private lemma uniformized_pos_and_stochastic [Nonempty A]
    {Q_arr : S → S → ℝ} {Q_dep : S → A → S → ℝ} {ν : ℝ}
    (hOff : ∀ a, IsNonnegOffDiag (fun u v ↦ Q_arr u v + Q_dep u a v))
    (hUnif : ∀ a, IsUniformizationBound (fun u v ↦ Q_arr u v + Q_dep u a v) ν) :
    0 < ν ∧ ∀ a, IsRowStochasticKernel
      (fun u y ↦ uniformizedMatrix (fun s t ↦ Q_arr s t + Q_dep s a t) ν u y) :=
  let ⟨a₀⟩ := ‹Nonempty A›
  ⟨(hUnif a₀).1, fun a ↦ isRowStochasticKernel_uniformizedMatrix (hOff a) (hUnif a)⟩

/-- Exact uniformization rescaling identity relating `dampedDecomposedOp` at rate `ν` to
`discreteBellmanOp` on the uniformized combined transition kernel evaluated at `ν • V`. -/
theorem dampedDecomposedOp_eq_inv_mul_discreteBellmanOp [Nonempty S] [Nonempty A]
    {Q_arr : S → S → ℝ} {Q_dep : S → A → S → ℝ} {ν : ℝ}
    (hOff : ∀ a, IsNonnegOffDiag (fun u v ↦ Q_arr u v + Q_dep u a v))
    (hUnif : ∀ a, IsUniformizationBound (fun u v ↦ Q_arr u v + Q_dep u a v) ν)
    (cost V : S → ℝ) (x : S) :
    dampedDecomposedOp cost Q_arr Q_dep ν V x =
      ν⁻¹ * discreteBellmanOp cost
        (fun u a y ↦ uniformizedMatrix (fun s t ↦ Q_arr s t + Q_dep s a t) ν u y) (ν • V) x := by
  obtain ⟨hν, hP⟩ := uniformized_pos_and_stochastic hOff hUnif
  have hterm : ∀ a : A,
      ∑ y : S, uniformizedMatrix (fun s t ↦ Q_arr s t + Q_dep s a t) ν x y * (ν • V) y =
        (ν * V x + rateDiffSum Q_arr V x) + rateDiffSum (fun s t ↦ Q_dep s a t) V x := fun a ↦ by
    rw [sum_uniformizedMatrix_mul (fun s t ↦ Q_arr s t + Q_dep s a t) hν.ne' (ν • V) x,
      rateDiffSum_smul_val, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hν.ne',
      rateDiffSum_add_kernel, add_assoc]
  have hbdd_dep : BddBelow (Set.range fun a : A ↦ rateDiffSum (fun s t ↦ Q_dep s a t) V x) := by
    obtain ⟨B, hB⟩ := bddBelow_range_sum_mul_of_isRowStochasticKernel hP (ν • V) x
    refine ⟨B - (ν * V x + rateDiffSum Q_arr V x), ?_⟩; rintro _ ⟨a, rfl⟩
    have hBa : B ≤ _ := hB ⟨a, rfl⟩; dsimp only at hBa; rw [hterm a] at hBa; linarith
  rw [dampedDecomposedOp_def, discreteBellmanOp_def, arrivalBellmanOp_def, departureBellmanOp_def,
    show (fun a : A ↦ ∑ y : S, uniformizedMatrix (fun s t ↦ Q_arr s t + Q_dep s a t) ν x y *
      (ν • V) y) = fun a : A ↦ (ν * V x + rateDiffSum Q_arr V x) +
      rateDiffSum (fun s t ↦ Q_dep s a t) V x from funext hterm, ← add_ciInf hbdd_dep]
  field_simp [hν.ne']; ring

/-- Pinned relative value iterates of `dampedDecomposedOp` equal `ν⁻¹` times the pinned iterates of
the uniformized `discreteBellmanOp` started from `ν • V₀`. -/
theorem pinnedValueIter_dampedDecomposedOp_eq_smul [Nonempty S] [Nonempty A]
    {Q_arr : S → S → ℝ} {Q_dep : S → A → S → ℝ} {ν : ℝ}
    (hOff : ∀ a, IsNonnegOffDiag (fun u v ↦ Q_arr u v + Q_dep u a v))
    (hUnif : ∀ a, IsUniformizationBound (fun u v ↦ Q_arr u v + Q_dep u a v) ν)
    (cost : S → ℝ) (s₀ : S) (n : ℕ) (V₀ : S → ℝ) :
    pinnedValueIter (dampedDecomposedOp cost Q_arr Q_dep ν) s₀ n V₀ =
      ν⁻¹ • pinnedValueIter (discreteBellmanOp cost
        (fun u a y ↦ uniformizedMatrix (fun s t ↦ Q_arr s t + Q_dep s a t) ν u y))
        s₀ n (ν • V₀) := by
  have hν : 0 < ν := (uniformized_pos_and_stochastic hOff hUnif).1
  induction n with
  | zero => ext x; simp [pinnedValueIter_zero, inv_mul_cancel_left₀ hν.ne']
  | succ n ih =>
    have hsmul : ν • pinnedValueIter (dampedDecomposedOp cost Q_arr Q_dep ν) s₀ n V₀ =
        pinnedValueIter (discreteBellmanOp cost
          (fun u a y ↦ uniformizedMatrix (fun s t ↦ Q_arr s t + Q_dep s a t) ν u y))
          s₀ n (ν • V₀) := by rw [ih, smul_smul, mul_inv_cancel₀ hν.ne', one_smul]
    ext x; simp only [pinnedValueIter_succ, Pi.smul_apply, smul_eq_mul,
      dampedDecomposedOp_eq_inv_mul_discreteBellmanOp hOff hUnif, hsmul]; ring

/-- Existence and uniqueness of a pinned solution `(J*, V*)` (`V* s₀ = 0`) to the decomposed
continuous-time average-cost Bellman equation under uniformized multi-step Doeblin minorization. -/
theorem existsUnique_isDecomposedAvgBellmanSol_pinned_of_uniformized_doeblin [Nonempty S]
    [Nonempty A] {Q_arr : S → S → ℝ} {Q_dep : S → A → S → ℝ} {ν : ℝ}
    (hOff : ∀ a, IsNonnegOffDiag (fun u v ↦ Q_arr u v + Q_dep u a v))
    (hUnif : ∀ a, IsUniformizationBound (fun u v ↦ Q_arr u v + Q_dep u a v) ν)
    {m : ℕ} {δ : ℝ} {z₀ : S}
    (hD : IsMultiStepDoeblin
      (fun u a y ↦ uniformizedMatrix (fun s t ↦ Q_arr s t + Q_dep s a t) ν u y) m δ z₀)
    (cost : S → ℝ) (s₀ : S) :
    ∃! p : ℝ × (S → ℝ), p.2 s₀ = 0 ∧ IsDecomposedAvgBellmanSol cost Q_arr Q_dep p.1 p.2 := by
  obtain ⟨hν, hP⟩ := uniformized_pos_and_stochastic hOff hUnif
  obtain ⟨⟨JStar, WStar⟩, ⟨hW0, hWsol⟩, huniq⟩ :=
    existsUnique_isDiscreteAvgBellmanSol_pinned_of_isMultiStepDoeblin hP hD cost s₀
  dsimp only at hW0 hWsol
  have hscale : ν • (ν⁻¹ • WStar) = WStar := by rw [smul_smul, mul_inv_cancel₀ hν.ne', one_smul]
  refine ⟨(JStar, ν⁻¹ • WStar), ⟨by simp [hW0],
    (isDiscreteAvgBellmanSol_uniformized_scale_iff_isDecomposedAvgBellmanSol
      cost Q_arr Q_dep hν JStar (ν⁻¹ • WStar)).mp (hscale.symm ▸ hWsol)⟩, ?_⟩
  rintro ⟨J, V⟩ ⟨hV0, hVsol⟩; dsimp only at hV0 hVsol
  have hEq := huniq (J, ν • V) ⟨by simp [hV0],
    (isDiscreteAvgBellmanSol_uniformized_scale_iff_isDecomposedAvgBellmanSol
      cost Q_arr Q_dep hν J V).mpr hVsol⟩
  have hJ : J = JStar := congrArg Prod.fst hEq
  have hV : ν • V = WStar := congrArg Prod.snd hEq
  exact Prod.ext hJ (by rw [← hV, smul_smul, inv_mul_cancel₀ hν.ne', one_smul])

/-- Global geometric convergence of pinned relative value iteration for `dampedDecomposedOp`. -/
theorem tendsto_pinnedValueIter_dampedDecomposedOp [Nonempty S] [Nonempty A]
    {Q_arr : S → S → ℝ} {Q_dep : S → A → S → ℝ} {ν : ℝ}
    (hOff : ∀ a, IsNonnegOffDiag (fun u v ↦ Q_arr u v + Q_dep u a v))
    (hUnif : ∀ a, IsUniformizationBound (fun u v ↦ Q_arr u v + Q_dep u a v) ν)
    {m : ℕ} {δ : ℝ} {z₀ : S}
    (hD : IsMultiStepDoeblin
      (fun u a y ↦ uniformizedMatrix (fun s t ↦ Q_arr s t + Q_dep s a t) ν u y) m δ z₀)
    {cost : S → ℝ} {s₀ : S} {JStar : ℝ} {VStar : S → ℝ}
    (hpin : VStar s₀ = 0) (hsol : IsDecomposedAvgBellmanSol cost Q_arr Q_dep JStar VStar)
    (V₀ : S → ℝ) :
    (∀ n, 1 ≤ n →
        supNormDist (pinnedValueIter (dampedDecomposedOp cost Q_arr Q_dep ν) s₀ n V₀) VStar ≤
          (1 - δ) ^ (n / m) * Matrix.spanSeminorm (V₀ - VStar)) ∧
      Tendsto (fun n ↦
        supNormDist (pinnedValueIter (dampedDecomposedOp cost Q_arr Q_dep ν) s₀ n V₀) VStar)
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦
        arrivalBellmanOp cost Q_arr
          (pinnedValueIter (dampedDecomposedOp cost Q_arr Q_dep ν) s₀ n V₀) s₀ +
        departureBellmanOp Q_dep
          (pinnedValueIter (dampedDecomposedOp cost Q_arr Q_dep ν) s₀ n V₀) s₀)
        atTop (𝓝 JStar) ∧
      ∀ ε > 0, ∀ᶠ n in atTop,
        supNormDist (pinnedValueIter (dampedDecomposedOp cost Q_arr Q_dep ν) s₀ (n + 1) V₀)
          (pinnedValueIter (dampedDecomposedOp cost Q_arr Q_dep ν) s₀ n V₀) < ε := by
  -- Step 1: Transfer convergence bounds from the uniformized discrete Bellman operator.
  obtain ⟨hν, hP⟩ := uniformized_pos_and_stochastic hOff hUnif
  let P_unif := fun u a y ↦ uniformizedMatrix (fun s t ↦ Q_arr s t + Q_dep s a t) ν u y
  obtain ⟨hgeomW, hdistW, hgainW, hstepW⟩ :=
    tendsto_pinnedValueIter_discreteBellmanOp (s₀ := s₀) hP hD (by simp [hpin])
      ((isDiscreteAvgBellmanSol_uniformized_scale_iff_isDecomposedAvgBellmanSol
        cost Q_arr Q_dep hν JStar VStar).mpr hsol) (ν • V₀)
  -- Step 2: Rescale sup-norm distance, span seminorm, and gain estimates by `ν⁻¹`.
  have hdist_eq : ∀ n,
      supNormDist (pinnedValueIter (dampedDecomposedOp cost Q_arr Q_dep ν) s₀ n V₀) VStar =
        ν⁻¹ * supNormDist (pinnedValueIter (discreteBellmanOp cost P_unif) s₀ n (ν • V₀))
          (ν • VStar) := fun n ↦ by
    conv_lhs => rw [pinnedValueIter_dampedDecomposedOp_eq_smul hOff hUnif,
      show VStar = ν⁻¹ • (ν • VStar) by rw [smul_smul, inv_mul_cancel₀ hν.ne', one_smul],
      supNormDist_smul, abs_of_pos (inv_pos.mpr hν)]
  refine ⟨fun n hn ↦ ?_, by simp_rw [hdist_eq]; simpa using hdistW.const_mul ν⁻¹, ?_,
    fun ε hε ↦ ?_⟩
  · rw [hdist_eq n]
    have hsp : Matrix.spanSeminorm (ν • V₀ - ν • VStar) = ν * Matrix.spanSeminorm (V₀ - VStar) := by
      rw [← smul_sub, Matrix.spanSeminorm_smul, abs_of_pos hν]
    calc _ ≤ ν⁻¹ * ((1 - δ) ^ (n / m) * Matrix.spanSeminorm (ν • V₀ - ν • VStar)) :=
          mul_le_mul_of_nonneg_left (hgeomW n hn) (inv_nonneg.mpr hν.le)
      _ = _ := by rw [hsp]; field_simp [hν.ne']
  · refine hgainW.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hsmul_n : ν • pinnedValueIter (dampedDecomposedOp cost Q_arr Q_dep ν) s₀ n V₀ =
        pinnedValueIter (discreteBellmanOp cost P_unif) s₀ n (ν • V₀) := by
      rw [pinnedValueIter_dampedDecomposedOp_eq_smul hOff hUnif, smul_smul,
        mul_inv_cancel₀ hν.ne', one_smul]
    have hresc := dampedDecomposedOp_eq_inv_mul_discreteBellmanOp hOff hUnif cost
      (pinnedValueIter (dampedDecomposedOp cost Q_arr Q_dep ν) s₀ n V₀) s₀
    rw [dampedDecomposedOp_def, pinnedValueIter_ref_eq_zero _ s₀ hn V₀, mul_zero, zero_add,
      hsmul_n] at hresc
    exact mul_left_cancel₀ (inv_ne_zero hν.ne') hresc.symm
  · filter_upwards [hstepW (ν * ε) (mul_pos hν hε)] with n hn
    rw [pinnedValueIter_dampedDecomposedOp_eq_smul hOff hUnif,
      pinnedValueIter_dampedDecomposedOp_eq_smul hOff hUnif,
      supNormDist_smul, abs_of_pos (inv_pos.mpr hν), inv_mul_lt_iff₀ hν]; exact hn

end DampedContinuousBellman

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

private def twoStateControlledKernel (x a y : Fin 2) : ℝ :=
  if x = 0 then if a = 0 then (if y = 0 then 1 / 2 else 1 / 2) else (if y = 0 then 1 / 4 else 3 / 4)
  else if a = 0 then (if y = 0 then 3 / 4 else 1 / 4) else (if y = 0 then 1 / 2 else 1 / 2)

private lemma isRowStochasticKernel_twoStateControlledKernel (a : Fin 2) :
    IsRowStochasticKernel (fun x y ↦ twoStateControlledKernel x a y) :=
  ⟨fun x y ↦ by fin_cases a <;> fin_cases x <;> fin_cases y <;> norm_num [twoStateControlledKernel],
    fun x ↦ by fin_cases a <;> fin_cases x <;>
      norm_num [twoStateControlledKernel, Fin.sum_univ_two]⟩

private lemma isMultiStepDoeblin_twoStateControlledKernel :
    IsMultiStepDoeblin twoStateControlledKernel 1 (1 / 4) 0 := by
  refine ⟨le_rfl, by norm_num, fun π x ↦ ?_⟩
  rw [policyKernelProd_succ, policyKernelProd_zero, Matrix.mul_one, Matrix.of_apply]
  generalize π 0 x = a; fin_cases x <;> fin_cases a <;> norm_num [twoStateControlledKernel]

/-- Positive witness for `IsMultiStepDoeblin` on a nontrivial controlled two-state MDP. -/
theorem exists_isMultiStepDoeblin_fin_two :
    ∃ (P_act : Fin 2 → Fin 2 → Fin 2 → ℝ) (m : ℕ) (δ : ℝ) (z₀ : Fin 2),
      (∀ a, IsRowStochasticKernel (fun x y ↦ P_act x a y)) ∧ IsMultiStepDoeblin P_act m δ z₀ :=
  ⟨twoStateControlledKernel, 1, 1 / 4, 0,
    isRowStochasticKernel_twoStateControlledKernel, isMultiStepDoeblin_twoStateControlledKernel⟩

/-- Negative witness for `IsMultiStepDoeblin`: the identity kernel on `Fin 2` fails multi-step
Doeblin minorization for every `m`, `δ`, and `z₀`. -/
theorem exists_not_isMultiStepDoeblin_fin_two :
    ∃ P_act : Fin 2 → Fin 2 → Fin 2 → ℝ, (∀ a, IsRowStochasticKernel (fun x y ↦ P_act x a y)) ∧
      ∀ (m : ℕ) (δ : ℝ) (z₀ : Fin 2), ¬ IsMultiStepDoeblin P_act m δ z₀ := by
  let P_id : Fin 2 → Fin 2 → Fin 2 → ℝ := fun x _ y ↦ if x = y then 1 else 0
  refine ⟨P_id, fun _ ↦ ⟨fun x y ↦ by dsimp [P_id]; split_ifs <;> norm_num,
    fun x ↦ by fin_cases x <;> norm_num [P_id, Fin.sum_univ_two]⟩, fun m δ z₀ hD ↦ ?_⟩
  have hid : ∀ k, ∀ π : Fin k → Fin 2 → Fin 2, policyKernelProd P_id k π = 1 := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro π; rw [policyKernelProd_succ, ih, Matrix.mul_one]
      ext x y; simp [P_id, Matrix.one_apply]
  have hle := hD.2.2 (fun _ _ ↦ 0) (if z₀ = 0 then 1 else 0)
  rw [hid] at hle; fin_cases z₀ <;> norm_num [Matrix.one_apply] at hle <;> linarith [hD.2.1]

/-- Active witness on `Fin 2` applying
`existsUnique_isDiscreteAvgBellmanSol_pinned_of_isMultiStepDoeblin` and
`tendsto_pinnedValueIter_discreteBellmanOp` to a non-degenerate controlled two-state MDP. -/
theorem exists_discreteAvgBellman_rvi_fin_two :
    ∃ (cost : Fin 2 → ℝ) (P_act : Fin 2 → Fin 2 → Fin 2 → ℝ) (JStar : ℝ) (WStar : Fin 2 → ℝ),
      (WStar 0 = 0 ∧ IsDiscreteAvgBellmanSol cost P_act JStar WStar) ∧ ∀ W₀ : Fin 2 → ℝ,
        Tendsto (fun n ↦ supNormDist (pinnedValueIter (discreteBellmanOp cost P_act) 0 n W₀) WStar)
          atTop (𝓝 0) ∧
        Tendsto (fun n ↦ discreteBellmanOp cost P_act
          (pinnedValueIter (discreteBellmanOp cost P_act) 0 n W₀) 0) atTop (𝓝 JStar) := by
  let cost : Fin 2 → ℝ := fun i ↦ (i : ℝ)
  obtain ⟨⟨JStar, WStar⟩, ⟨hpin, hsol⟩, -⟩ :=
    existsUnique_isDiscreteAvgBellmanSol_pinned_of_isMultiStepDoeblin
      isRowStochasticKernel_twoStateControlledKernel isMultiStepDoeblin_twoStateControlledKernel
      cost 0
  have hconv := fun W₀ ↦ tendsto_pinnedValueIter_discreteBellmanOp
    isRowStochasticKernel_twoStateControlledKernel isMultiStepDoeblin_twoStateControlledKernel
    hpin hsol W₀
  exact ⟨cost, twoStateControlledKernel, JStar, WStar, ⟨hpin, hsol⟩,
    fun W₀ ↦ ⟨(hconv W₀).2.1, (hconv W₀).2.2.1⟩⟩

/-- Active witness on `Fin 2` applying
`existsUnique_isDecomposedAvgBellmanSol_pinned_of_uniformized_doeblin` and
`tendsto_pinnedValueIter_dampedDecomposedOp` to a controlled two-state birth--death queue. -/
theorem exists_decomposedAvgBellman_rvi_fin_two :
    ∃ (cost : Fin 2 → ℝ) (Q_arr : Fin 2 → Fin 2 → ℝ) (Q_dep : Fin 2 → Fin 2 → Fin 2 → ℝ)
      (ν JStar : ℝ) (VStar : Fin 2 → ℝ),
      (VStar 0 = 0 ∧ IsDecomposedAvgBellmanSol cost Q_arr Q_dep JStar VStar) ∧ ∀ V₀ : Fin 2 → ℝ,
        Tendsto (fun n ↦
          supNormDist (pinnedValueIter (dampedDecomposedOp cost Q_arr Q_dep ν) 0 n V₀) VStar)
          atTop (𝓝 0) ∧
        Tendsto (fun n ↦
          arrivalBellmanOp cost Q_arr
            (pinnedValueIter (dampedDecomposedOp cost Q_arr Q_dep ν) 0 n V₀) 0 +
          departureBellmanOp Q_dep
            (pinnedValueIter (dampedDecomposedOp cost Q_arr Q_dep ν) 0 n V₀) 0)
          atTop (𝓝 JStar) := by
  let cost : Fin 2 → ℝ := fun i ↦ (i : ℝ)
  let Q_arr : Fin 2 → Fin 2 → ℝ := fun s t ↦ if s = 0 ∧ t = 1 then 1 else 0
  let Q_dep : Fin 2 → Fin 2 → Fin 2 → ℝ :=
    fun s a t ↦ if s = 1 ∧ t = 0 then (if a = 0 then 1 else 2) else 0
  have hOff : ∀ a : Fin 2, IsNonnegOffDiag (fun u v ↦ Q_arr u v + Q_dep u a v) := fun a s t _ ↦ by
    fin_cases a <;> fin_cases s <;> fin_cases t <;> norm_num [Q_arr, Q_dep]
  have hUnif : ∀ a : Fin 2, IsUniformizationBound (fun u v ↦ Q_arr u v + Q_dep u a v) 3 :=
    fun a ↦ ⟨by norm_num, fun s ↦ by fin_cases a <;> fin_cases s <;>
      norm_num [outgoingRate_def, Q_arr, Q_dep, Finset.sum_erase_eq_sub, Fin.sum_univ_two]⟩
  have hD : IsMultiStepDoeblin
      (fun u a y ↦ uniformizedMatrix (fun s t ↦ Q_arr s t + Q_dep s a t) 3 u y) 1 (1 / 3) 0 := by
    refine ⟨le_rfl, by norm_num, fun π x ↦ ?_⟩
    rw [policyKernelProd_succ, policyKernelProd_zero, Matrix.mul_one, Matrix.of_apply]
    generalize π 0 x = a; fin_cases x <;> fin_cases a <;>
      norm_num [uniformizedMatrix_def, outgoingRate_def, Q_arr, Q_dep, Finset.sum_erase_eq_sub,
        Fin.sum_univ_two]
  obtain ⟨⟨JStar, VStar⟩, ⟨hpin, hsol⟩, -⟩ :=
    existsUnique_isDecomposedAvgBellmanSol_pinned_of_uniformized_doeblin hOff hUnif hD cost 0
  have hconv := fun V₀ ↦ tendsto_pinnedValueIter_dampedDecomposedOp hOff hUnif hD hpin hsol V₀
  exact ⟨cost, Q_arr, Q_dep, 3, JStar, VStar, ⟨hpin, hsol⟩,
    fun V₀ ↦ ⟨(hconv V₀).2.1, (hconv V₀).2.2.1⟩⟩

end Witnesses

end ProbabilityTheory
