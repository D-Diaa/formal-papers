/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.NeuralNetwork.ReluArithmetic

import Mathlib.Topology.TietzeExtension

/-!
# Bounded-Width ReLU Universal Approximation

This module formalizes the bounded-width universal approximation hypothesis of Hanin and Sellke
(2017, *Approximating continuous functions by ReLU nets of minimal width*) on canonical
`NeuralNetwork.ANN` architectures using `NeuralNetwork.ANN.maxHiddenWidth`, proves the
degenerate `d = 0` case and the full univariate `d = 1` case unconditionally under standard Lean
axioms via Tietze extension and a two-channel width-`2` piecewise-linear ReLU construction, and
establishes a depth-1 affine non-approximability witness for `x ↦ |x|` on `[-1, 1]`.

## Main definitions

* `NeuralNetwork.HaninSellkeWidthApproxHypothesis`: canonical proposition stating that every
  continuous function on a compact subset `K ⊆ EuclideanSpace ℝ (Fin d)` can be uniformly
  approximated to arbitrary tolerance `ε > 0` by a ReLU network `Φ : NeuralNetwork.ANN` of input
  dimension `d`, output dimension `1`, positive hidden-layer widths, and
  `Φ.maxHiddenWidth ≤ d + 1`.

## Main results

* `NeuralNetwork.haninSellkeWidthApproxHypothesis_def`,
  `NeuralNetwork.haninSellkeWidthApproxHypothesis_iff`: definitional unfolding lemmas.
* `NeuralNetwork.HaninSellkeWidthApproxHypothesis.exists_hasPosDims`: derives `Φ.HasPosDims`
  alongside `Φ.maxHiddenWidth ≤ d + 1` whenever `1 ≤ d`.
* `NeuralNetwork.haninSellkeWidthApproxHypothesis_zero`: unconditional verification for `d = 0`.
* `NeuralNetwork.haninSellkeWidthApproxHypothesis_one`: unconditional proof for `d = 1` using a
  two-channel ReLU network of hidden width at most `2` realizing a piecewise-linear interpolant.
* `NeuralNetwork.not_exists_affine_approx_abs_Icc`: sharpness witness showing depth-`1` affine
  networks (`maxHiddenWidth = 0`) cannot approximate `x ↦ |x|` within `< 1 / 2` on `[-1, 1]`.

## References

* B. Hanin and M. Sellke, *Approximating continuous functions by ReLU nets of minimal width*,
  preprint (2017), `doi:10.48550/arxiv.1710.11278`.
* R. DeVore, B. Hanin, and G. Petrova, *Neural network approximation*, Acta Numer. **30**
  (2021), 327–444, `doi:10.1017/s0962492921000052`.

## Tags

neural network, ReLU, bounded width, universal approximation, Tietze extension
-/

public section

namespace NeuralNetwork

open scoped Topology

/-! ### Bounded-Width ReLU Universal Approximation Hypothesis -/

/-- Canonical width-`(d + 1)` ReLU universal approximation property in dimension `d` (Hanin and
Sellke, 2017): every continuous real-valued function on a compact subset `K` of
`EuclideanSpace ℝ (Fin d)` can be uniformly approximated within `ε > 0` by a ReLU neural network
`Φ : ANN` with `Φ.inDim = d`, `Φ.outDim = 1`, positive hidden-layer dimensions, and
`Φ.maxHiddenWidth ≤ d + 1`. -/
@[expose]
def HaninSellkeWidthApproxHypothesis (d : ℕ) : Prop :=
  ∀ (K : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ),
    IsCompact K → ContinuousOn f K → 0 < ε →
      ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
        Φ.maxHiddenWidth ≤ d + 1 ∧
          (∀ k, 1 ≤ k → k < Φ.length → 0 < Φ.dimAt k) ∧
          ∀ x ∈ K, |Φ.realizeEuclidScalar relu hin hout x - f x| < ε

/-- Definitional unfolding of `HaninSellkeWidthApproxHypothesis`. -/
lemma haninSellkeWidthApproxHypothesis_def (d : ℕ) :
    HaninSellkeWidthApproxHypothesis d ↔
      ∀ (K : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ),
        IsCompact K → ContinuousOn f K → 0 < ε →
          ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
            Φ.maxHiddenWidth ≤ d + 1 ∧
              (∀ k, 1 ≤ k → k < Φ.length → 0 < Φ.dimAt k) ∧
              ∀ x ∈ K, |Φ.realizeEuclidScalar relu hin hout x - f x| < ε :=
  Iff.rfl

/-- Equivalence characterization of `HaninSellkeWidthApproxHypothesis`. -/
theorem haninSellkeWidthApproxHypothesis_iff (d : ℕ) :
    HaninSellkeWidthApproxHypothesis d ↔
      ∀ (K : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ),
        IsCompact K → ContinuousOn f K → 0 < ε →
          ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
            Φ.maxHiddenWidth ≤ d + 1 ∧
              (∀ k, 1 ≤ k → k < Φ.length → 0 < Φ.dimAt k) ∧
              ∀ x ∈ K, |Φ.realizeEuclidScalar relu hin hout x - f x| < ε :=
  Iff.rfl

/-- When `1 ≤ d`, `HaninSellkeWidthApproxHypothesis d` supplies approximating networks satisfying
`Φ.HasPosDims` together with `Φ.maxHiddenWidth ≤ d + 1`. -/
theorem HaninSellkeWidthApproxHypothesis.exists_hasPosDims {d : ℕ}
    (hHS : HaninSellkeWidthApproxHypothesis d) (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.HasPosDims ∧ Φ.maxHiddenWidth ≤ d + 1 ∧
        ∀ x ∈ K, |Φ.realizeEuclidScalar relu hin hout x - f x| < ε := by
  obtain ⟨Φ, hin, hout, hmax, hhidden, happrox⟩ := hHS K f ε hK hf hε
  refine ⟨Φ, hin, hout, Φ.hasPosDims_iff.mpr fun k hk ↦ ?_, hmax, happrox⟩
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · rw [ANN.dimAt_zero, hin]
    omega
  · rcases eq_or_lt_of_le hk with rfl | hk_lt
    · rw [ANN.dimAt_length, hout]
      exact Nat.zero_lt_one
    · exact hhidden k hk_pos hk_lt

/-! ### Degenerate `d = 0` Case -/

/-- Unconditional verification of `HaninSellkeWidthApproxHypothesis 0`: every function on a
subset of `EuclideanSpace ℝ (Fin 0)` is constant, hence exactly realized by a depth-1 affine
network with `maxHiddenWidth = 0 ≤ 1`. -/
theorem haninSellkeWidthApproxHypothesis_zero : HaninSellkeWidthApproxHypothesis 0 := by
  intro K f ε _ _ hε
  let c : ℝ := f 0
  let Φ : ANN := ANN.affineANN (0 : Matrix (Fin 1) (Fin 0) ℝ) (fun _ ↦ c)
  have hin : Φ.inDim = 0 := rfl
  have hout : Φ.outDim = 1 := rfl
  refine ⟨Φ, hin, hout, by simp [Φ], fun k hk₁ hk₂ ↦ ?_, fun x _ ↦ ?_⟩
  · have hlen : Φ.length = 1 := rfl
    omega
  · have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    have hval : Φ.realizeEuclidScalar relu hin hout 0 = c := by
      rw [ANN.realizeEuclidScalar_apply, ANN.realizeAt_apply]
      dsimp only [Φ]
      simp [ANN.realize_affineANN]
    rw [hval]
    dsimp only [c]
    rw [sub_self, abs_zero]
    exact hε

/-! ### Unconditional Width-2 ReLU Approximation in Dimension `d = 1` -/

section DimOneConstruction

private noncomputable def plGridNode (a h : ℝ) (j : ℕ) : ℝ :=
  a + (j : ℝ) * h

private lemma plGridNode_succ (a h : ℝ) (j : ℕ) :
    plGridNode a h (j + 1) = plGridNode a h j + h := by
  simp only [plGridNode]
  push_cast
  ring

private noncomputable def plGridSlope (f : ℝ → ℝ) (a h : ℝ) (j : ℕ) : ℝ :=
  (f (plGridNode a h (j + 1)) - f (plGridNode a h j)) / h

private noncomputable def plGridCoeff (f : ℝ → ℝ) (a h : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then plGridSlope f a h 0 else plGridSlope f a h j - plGridSlope f a h (j - 1)

private noncomputable def plInterpPartial (f : ℝ → ℝ) (a h : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  f a + ∑ j ∈ Finset.range r, plGridCoeff f a h j * relu (x - plGridNode a h j)

private lemma plInterpPartial_zero (f : ℝ → ℝ) (a h x : ℝ) :
    plInterpPartial f a h 0 x = f a := by
  simp [plInterpPartial]

private lemma plInterpPartial_succ (f : ℝ → ℝ) (a h : ℝ) (r : ℕ) (x : ℝ) :
    plInterpPartial f a h (r + 1) x =
      plInterpPartial f a h r x + plGridCoeff f a h r * relu (x - plGridNode a h r) := by
  simp [plInterpPartial, Finset.sum_range_succ, add_assoc]

private lemma linear_plInterp_identity (f : ℝ → ℝ) (a h : ℝ) (hh : h ≠ 0) (k : ℕ) (x : ℝ) :
    f a + ∑ j ∈ Finset.range (k + 1), plGridCoeff f a h j * (x - plGridNode a h j) =
      f (plGridNode a h k) + plGridSlope f a h k * (x - plGridNode a h k) := by
  induction k with
  | zero =>
    simp [plGridCoeff, plGridNode]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have hcoeff : plGridCoeff f a h (k + 1) =
        plGridSlope f a h (k + 1) - plGridSlope f a h k := by
      simp [plGridCoeff]
    have hstep : f (plGridNode a h (k + 1)) - f (plGridNode a h k) =
        plGridSlope f a h k * h := by
      rw [plGridSlope, div_mul_cancel₀ _ hh]
    rw [hcoeff]
    calc f (plGridNode a h k) + plGridSlope f a h k * (x - plGridNode a h k) +
          (plGridSlope f a h (k + 1) - plGridSlope f a h k) * (x - plGridNode a h (k + 1))
        = f (plGridNode a h k) + plGridSlope f a h k * h +
            plGridSlope f a h (k + 1) * (x - plGridNode a h (k + 1)) := by
          rw [plGridNode_succ]; ring
      _ = f (plGridNode a h (k + 1)) +
            plGridSlope f a h (k + 1) * (x - plGridNode a h (k + 1)) := by
          linarith

private lemma plInterpPartial_eq_convex_of_mem_cell (f : ℝ → ℝ) (a h : ℝ) (hh : 0 < h)
    {N k : ℕ} (hk : k < N) {x : ℝ}
    (hx₁ : plGridNode a h k ≤ x) (hx₂ : x ≤ plGridNode a h (k + 1)) :
    plInterpPartial f a h N x =
      (1 - (x - plGridNode a h k) / h) * f (plGridNode a h k) +
        ((x - plGridNode a h k) / h) * f (plGridNode a h (k + 1)) := by
  have hsum :
      ∑ j ∈ Finset.range N, plGridCoeff f a h j * relu (x - plGridNode a h j) =
        ∑ j ∈ Finset.range (k + 1), plGridCoeff f a h j * (x - plGridNode a h j) := by
    have hsplit : N = (k + 1) + (N - (k + 1)) := by omega
    rw [hsplit, Finset.sum_range_add]
    have htail :
        ∑ j ∈ Finset.range (N - (k + 1)),
          plGridCoeff f a h (k + 1 + j) * relu (x - plGridNode a h (k + 1 + j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hle : x ≤ plGridNode a h (k + 1 + j) := by
        refine hx₂.trans ?_
        simp only [plGridNode]
        have hj : (k + 1 : ℝ) ≤ ((k + 1 + j : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_add_right (k + 1) j
        have hmul : (k + 1 : ℝ) * h ≤ ((k + 1 + j : ℕ) : ℝ) * h :=
          mul_le_mul_of_nonneg_right hj hh.le
        push_cast at hmul ⊢
        linarith
      rw [relu_eq_zero_of_nonpos (sub_nonpos.mpr hle), mul_zero]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hge : plGridNode a h j ≤ x := by
      refine le_trans ?_ hx₁
      simp only [plGridNode]
      have hj' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hj
      have hmul : (j : ℝ) * h ≤ (k : ℝ) * h := mul_le_mul_of_nonneg_right hj' hh.le
      linarith
    rw [relu_eq_self_of_nonneg (sub_nonneg.mpr hge)]
  rw [plInterpPartial, hsum, linear_plInterp_identity f a h hh.ne' k x, plGridSlope]
  calc f (plGridNode a h k) +
        (f (plGridNode a h (k + 1)) - f (plGridNode a h k)) / h * (x - plGridNode a h k)
      = f (plGridNode a h k) +
          ((x - plGridNode a h k) / h) * (f (plGridNode a h (k + 1)) - f (plGridNode a h k)) := by
        field_simp [hh.ne']
    _ = (1 - (x - plGridNode a h k) / h) * f (plGridNode a h k) +
          ((x - plGridNode a h k) / h) * f (plGridNode a h (k + 1)) := by ring

private lemma plInterpPartial_abs_le (f : ℝ → ℝ) {a b h : ℝ} (hh : 0 ≤ h) {N r : ℕ}
    (hr : r ≤ N) {x : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) :
    |plInterpPartial f a h r x| ≤
      |f a| + ∑ j ∈ Finset.range N, |plGridCoeff f a h j| * (b - a) := by
  rw [plInterpPartial]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  calc |∑ j ∈ Finset.range r, plGridCoeff f a h j * relu (x - plGridNode a h j)|
      ≤ ∑ j ∈ Finset.range r, |plGridCoeff f a h j * relu (x - plGridNode a h j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range r, |plGridCoeff f a h j| * (b - a) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hrel_nonneg : 0 ≤ relu (x - plGridNode a h j) := relu_nonneg _
        have haj : a ≤ plGridNode a h j := by
          simp only [plGridNode]
          nlinarith [hh, show (0 : ℝ) ≤ j by positivity]
        have hrel_le : relu (x - plGridNode a h j) ≤ b - a := by
          rw [relu_def, max_le_iff]
          exact ⟨by linarith [hxa.trans hxb], by linarith⟩
        rwa [abs_of_nonneg hrel_nonneg]
    _ ≤ ∑ j ∈ Finset.range N, |plGridCoeff f a h j| * (b - a) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr) fun _ _ _ ↦
          mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hxa.trans hxb))

private lemma relu_sub_shift_eq {x t h : ℝ} (hh : 0 ≤ h) :
    relu (relu (x - t) - h) = relu (x - (t + h)) := by
  by_cases h1 : t ≤ x
  · rw [relu_eq_self_of_nonneg (sub_nonneg.mpr h1), show x - t - h = x - (t + h) by ring]
  · have hlt : x < t := lt_of_not_ge h1
    rw [relu_eq_zero_of_nonpos (sub_nonpos.mpr hlt.le)]
    rw [relu_eq_zero_of_nonpos (by linarith), relu_eq_zero_of_nonpos (by linarith)]

private noncomputable def widthTwoStepLayer (f : ℝ → ℝ) (a h : ℝ) (r : ℕ) : AffineLayer 2 2 :=
  ⟨Matrix.of fun i j ↦
      if i = (0 : Fin 2) then (if j = 0 then 1 else 0)
      else (if j = 0 then plGridCoeff f a h r else 1),
    fun i ↦ if i = (0 : Fin 2) then -h else 0⟩

private noncomputable def widthTwoTail (f : ℝ → ℝ) (a h M : ℝ) : ℕ → ℕ → ANNChain 2 1
  | r, 0 =>
    ANNChain.single
      ⟨Matrix.of fun _ j ↦ if j = (0 : Fin 2) then plGridCoeff f a h r else 1, fun _ ↦ -M⟩
  | r, d + 1 =>
    ANNChain.cons (widthTwoStepLayer f a h r) (widthTwoTail f a h M (r + 1) d)

private lemma widthTwoTail_length (f : ℝ → ℝ) (a h M : ℝ) (r d : ℕ) :
    (widthTwoTail f a h M r d).length = d + 1 := by
  induction d generalizing r with
  | zero => rfl
  | succ d ih => simp [widthTwoTail, ih]

private lemma widthTwoTail_dimAt (f : ℝ → ℝ) (a h M : ℝ) (r d k : ℕ)
    (hk₁ : 1 ≤ k) (hk₂ : k < d + 1) :
    (widthTwoTail f a h M r d).dimAt k = 2 := by
  induction d generalizing r k with
  | zero => omega
  | succ d ih =>
    rcases k with _ | k'
    · omega
    · rcases k' with _ | k''
      · rfl
      · exact ih (r + 1) (k'' + 1) (Nat.succ_pos _) (by omega)

private lemma realize_widthTwoTail (f : ℝ → ℝ) (a h M : ℝ) (hh : 0 ≤ h)
    {N : ℕ} (hbound : ∀ s ≤ N, ∀ x : ℝ, a ≤ x → x ≤ plGridNode a h N →
      0 ≤ plInterpPartial f a h s x + M)
    {x : ℝ} (hxa : a ≤ x) (hxb : x ≤ plGridNode a h N) :
    ∀ (d r : ℕ), r + d + 1 = N →
      (widthTwoTail f a h M r d).realize relu
        (fun i ↦ if i = 0 then relu (x - plGridNode a h r) else plInterpPartial f a h r x + M) 0 =
        plInterpPartial f a h N x := by
  intro d
  induction d with
  | zero =>
    intro r hr
    have hrN : r + 1 = N := by omega
    subst hrN
    simp only [widthTwoTail, ANNChain.realize_single, AffineLayer.eval_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, one_mul]
    rw [plInterpPartial_succ]
    ring
  | succ d ih =>
    intro r hr
    rw [widthTwoTail, ANNChain.realize_cons]
    have harg :
        multidimAct relu ((widthTwoStepLayer f a h r).eval (fun i : Fin 2 ↦
          if i = 0 then relu (x - plGridNode a h r) else plInterpPartial f a h r x + M)) =
        fun i : Fin 2 ↦
          if i = 0 then relu (x - plGridNode a h (r + 1))
          else plInterpPartial f a h (r + 1) x + M := by
      ext i
      fin_cases i
      · change relu (((widthTwoStepLayer f a h r).eval _) 0) = relu (x - plGridNode a h (r + 1))
        simp only [widthTwoStepLayer, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
          Nat.reduceEqDiff, one_mul, zero_mul, add_zero]
        rw [show relu (x - plGridNode a h r) + -h = relu (x - plGridNode a h r) - h by ring,
          relu_sub_shift_eq hh]
        congr 2
        exact (plGridNode_succ a h r).symm
      · change relu (((widthTwoStepLayer f a h r).eval _) 1) =
            plInterpPartial f a h (r + 1) x + M
        have hnonneg : 0 ≤ plInterpPartial f a h (r + 1) x + M :=
          hbound (r + 1) (by omega) x hxa hxb
        simp only [widthTwoStepLayer, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, Fin.one_eq_zero_iff,
          Nat.reduceEqDiff, ↓reduceIte, one_mul, add_zero]
        rw [show plGridCoeff f a h r * relu (x - plGridNode a h r) +
            (plInterpPartial f a h r x + M) = plInterpPartial f a h (r + 1) x + M by
          rw [plInterpPartial_succ]; ring]
        exact relu_eq_self_of_nonneg hnonneg
    rw [harg]
    exact ih (r + 1) (by omega)

private theorem exists_widthTwo_relu_approx_Icc {a b ε : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
      Φ.HasPosDims ∧ Φ.maxHiddenWidth ≤ 2 ∧
        ∀ x ∈ Set.Icc a b, |Φ.realizeAt relu hin hout (fun _ ↦ x) 0 - f x| < ε := by
  rcases lt_or_ge a b with hab | hba
  · -- Step 1: Partition `[a, b]` uniformly using uniform continuity of `f` on `[a, b]`.
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / 2) (by positivity)
    let N : ℕ := Nat.floor ((b - a) / δ) + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    have hN_real : (0 : ℝ) < N := by exact_mod_cast hN_pos
    let h : ℝ := (b - a) / N
    have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hN_real
    have hNb : plGridNode a h N = b := by
      simp only [plGridNode, h]
      rw [mul_div_cancel₀ _ hN_real.ne']
      ring
    let M : ℝ := |f a| + (∑ j ∈ Finset.range N, |plGridCoeff f a h j| * (b - a)) + 1
    have hM_bound : ∀ s ≤ N, ∀ x : ℝ, a ≤ x → x ≤ plGridNode a h N →
        0 ≤ plInterpPartial f a h s x + M := fun s hs x hxa hxb ↦ by
      have habs := plInterpPartial_abs_le f hh_pos.le hs hxa (hNb ▸ hxb)
      have h1 := (abs_le.mp habs).1
      linarith [show (0 : ℝ) < 1 by norm_num]
    -- Step 2: Assemble the two-channel width-2 ReLU network `Φ` and verify width/positivity.
    let head : AffineLayer 1 2 :=
      ⟨Matrix.of fun i _ ↦ if i = (0 : Fin 2) then 1 else 0,
        fun i ↦ if i = (0 : Fin 2) then -a else f a + M⟩
    let tail := widthTwoTail f a h M 0 (N - 1)
    let chain : ANNChain 1 1 := ANNChain.cons head tail
    let Φ : ANN := ANN.mk 1 1 chain
    have hdimAt_hidden : ∀ k, 1 ≤ k → k < chain.length → chain.dimAt k = 2 := by
      intro k hk₁ hk₂
      rcases k with _ | k'
      · omega
      · change (ANNChain.cons head tail).dimAt (k' + 1) = 2
        rw [ANNChain.dimAt_cons_succ]
        rcases k' with _ | k''
        · simp [tail]
        · have hk_tail : k'' + 1 < (N - 1) + 1 := by
            change k'' + 2 < (ANNChain.cons head tail).length at hk₂
            rw [ANNChain.length_cons, widthTwoTail_length] at hk₂
            omega
          exact widthTwoTail_dimAt f a h M 0 (N - 1) (k'' + 1) (Nat.succ_pos _) hk_tail
    have hpos : Φ.HasPosDims := by
      rw [ANN.hasPosDims_iff]
      intro k hk
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk₁
      · change 0 < chain.dimAt 0
        norm_num
      · rcases eq_or_lt_of_le (show k ≤ chain.length from hk) with hlen | hk₂
        · change 0 < chain.dimAt k
          rw [hlen, ANNChain.dimAt_length]
          norm_num
        · change 0 < chain.dimAt k
          rw [hdimAt_hidden k hk₁ hk₂]
          norm_num
    have hmax : Φ.maxHiddenWidth ≤ 2 := by
      rw [ANN.maxHiddenWidth_le_iff]
      intro k hk₁ hk₂
      change chain.dimAt k ≤ 2
      rw [hdimAt_hidden k hk₁ hk₂]
    refine ⟨Φ, rfl, rfl, hpos, hmax, fun x hx ↦ ?_⟩
    -- Step 3: Show `Φ` realizes the piecewise-linear interpolant `plInterpPartial f a h N x`.
    have hfa_nonneg : 0 ≤ f a + M := by
      have := hM_bound 0 (Nat.zero_le _) a le_rfl (hNb.symm ▸ hab.le)
      simpa [plInterpPartial_zero] using this
    have hhead : multidimAct relu (head.eval fun _ : Fin 1 ↦ x) = fun i : Fin 2 ↦
        if i = 0 then relu (x - plGridNode a h 0) else plInterpPartial f a h 0 x + M := by
      ext i
      fin_cases i
      · simp [head, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, plGridNode, sub_eq_add_neg]
      · simp [head, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, plInterpPartial_zero,
          relu_eq_self_of_nonneg hfa_nonneg]
    have hreal : Φ.realizeAt relu rfl rfl (fun _ ↦ x) 0 = plInterpPartial f a h N x := by
      rw [ANN.realizeAt_rfl]
      change (ANNChain.cons head tail).realize relu (fun _ ↦ x) 0 = _
      rw [ANNChain.realize_cons, hhead]
      exact realize_widthTwoTail f a h M hh_pos.le hM_bound hx.1 (hNb.symm ▸ hx.2)
        (N - 1) 0 (by omega)
    rw [hreal]
    -- Step 4: Locate `x` in cell `[t_k, t_{k+1}]` and bound the convex-combination error.
    let k : ℕ := min (Nat.floor ((x - a) / h)) (N - 1)
    have hk_lt : k < N := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN_pos Nat.one_pos)
    have hk_le_floor : (k : ℝ) ≤ (x - a) / h := by
      have hnonneg : 0 ≤ (x - a) / h := div_nonneg (sub_nonneg.mpr hx.1) hh_pos.le
      exact le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le hnonneg)
    have hxk₁ : plGridNode a h k ≤ x := by
      simp only [plGridNode]
      have hmul := (le_div_iff₀ hh_pos).mp hk_le_floor
      linarith
    have hxk₂ : x ≤ plGridNode a h (k + 1) := by
      by_cases hmin : Nat.floor ((x - a) / h) ≤ N - 1
      · have hk_eq : k = Nat.floor ((x - a) / h) := min_eq_left hmin
        have hlt : (x - a) / h < (k + 1 : ℝ) := by
          rw [hk_eq]
          exact Nat.lt_floor_add_one _
        have hmul := (div_lt_iff₀ hh_pos).mp hlt
        simp only [plGridNode]; push_cast; linarith
      · have hk_eq : k = N - 1 := min_eq_right (le_of_not_ge hmin)
        have hk1 : k + 1 = N := by omega
        rw [hk1, hNb]
        exact hx.2
    rw [plInterpPartial_eq_convex_of_mem_cell f a h hh_pos hk_lt hxk₁ hxk₂]
    set θ : ℝ := (x - plGridNode a h k) / h
    have hnode : plGridNode a h (k + 1) = plGridNode a h k + h := plGridNode_succ a h k
    have hθ₀ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hxk₁) hh_pos.le
    have hθ₁ : θ ≤ 1 := by
      rw [div_le_one hh_pos]
      linarith
    have hh_lt : h < δ := by
      have hfloor : (b - a) / δ < (N : ℝ) := by
        change (b - a) / δ < (Nat.floor ((b - a) / δ) + 1 : ℕ)
        push_cast
        exact Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hδ_pos] at hfloor
      exact (div_lt_iff₀ hN_real).mpr (by linarith)
    have htk_mem : plGridNode a h k ∈ Set.Icc a b := by
      refine ⟨?_, hxk₁.trans hx.2⟩
      simp only [plGridNode]; nlinarith [hh_pos.le, show (0 : ℝ) ≤ k by positivity]
    have htk1_mem : plGridNode a h (k + 1) ∈ Set.Icc a b := by
      refine ⟨hx.1.trans hxk₂, ?_⟩
      rw [← hNb]
      simp only [plGridNode]
      have hle : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk_lt
      have hmul : ((k + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hle hh_pos.le
      push_cast at hmul ⊢
      linarith
    have hd1 : |f (plGridNode a h k) - f x| < ε / 2 := by
      refine hδ (plGridNode a h k) htk_mem x hx ?_
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxk₁), neg_sub]
      linarith
    have hd2 : |f (plGridNode a h (k + 1)) - f x| < ε / 2 := by
      refine hδ (plGridNode a h (k + 1)) htk1_mem x hx ?_
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxk₂)]
      linarith
    have hcomb : (1 - θ) * f (plGridNode a h k) + θ * f (plGridNode a h (k + 1)) - f x =
        (1 - θ) * (f (plGridNode a h k) - f x) + θ * (f (plGridNode a h (k + 1)) - f x) := by
      ring
    rw [hcomb]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ₁), abs_of_nonneg hθ₀]
    have hb1 : (1 - θ) * |f (plGridNode a h k) - f x| ≤ (1 - θ) * (ε / 2) :=
      mul_le_mul_of_nonneg_left hd1.le (sub_nonneg.mpr hθ₁)
    have hb2 : θ * |f (plGridNode a h (k + 1)) - f x| ≤ θ * (ε / 2) :=
      mul_le_mul_of_nonneg_left hd2.le hθ₀
    linarith
  · let c : ℝ := f a
    let Φ : ANN := ANN.affineANN (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ c)
    have hin : Φ.inDim = 1 := rfl
    have hout : Φ.outDim = 1 := rfl
    refine ⟨Φ, hin, hout, by simp [Φ], by simp [Φ], fun x hx ↦ ?_⟩
    have hxa : x = a := le_antisymm (hx.2.trans hba) hx.1
    subst hxa
    have hval : Φ.realizeAt relu hin hout (fun _ ↦ x) 0 = c := by
      rw [ANN.realizeAt_apply]
      dsimp only [Φ]
      simp [ANN.realize_affineANN]
    rw [hval]
    dsimp only [c]
    rw [sub_self, abs_zero]
    exact hε

end DimOneConstruction

/-- **Unconditional width-2 ReLU universal approximation in dimension `1`**: for every compact
`K ⊆ EuclideanSpace ℝ (Fin 1)`, continuous `f` on `K`, and `ε > 0`, there is a ReLU `ANN` of
input dimension `1`, output dimension `1`, positive layer dimensions, and `maxHiddenWidth ≤ 2`
approximating `f` uniformly on `K` within `ε`. -/
theorem haninSellkeWidthApproxHypothesis_one : HaninSellkeWidthApproxHypothesis 1 := by
  intro K f ε hK hf hε
  let proj : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  let lift : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
  have hproj_cont : Continuous proj := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have hlift_cont : Continuous lift :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)
  have hK' : IsCompact (proj '' K) := hK.image hproj_cont
  have hK'_closed : IsClosed (proj '' K) := hK'.isClosed
  let g_sub : C(proj '' K, ℝ) :=
    ⟨fun y ↦ f (lift y.1), by
      refine hf.comp_continuous (hlift_cont.comp continuous_subtype_val) fun y ↦ ?_
      rcases y.2 with ⟨x, hx, hxy⟩
      have hEq : lift (y.1) = x := by
        ext i
        fin_cases i
        simpa [lift, proj] using hxy.symm
      simpa [hEq] using hx⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK'_closed g_sub
  obtain ⟨a, b, hsub⟩ : ∃ a b : ℝ, proj '' K ⊆ Set.Icc a b := by
    obtain ⟨M, hM⟩ := hK'.isBounded.subset_closedBall 0
    refine ⟨-M, M, fun t ht ↦ ?_⟩
    have hball := hM ht
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hball
    exact abs_le.mp hball
  obtain ⟨Φ, hin, hout, hpos, hmax, happrox⟩ :=
    exists_widthTwo_relu_approx_Icc (a := a) (b := b) (f := g)
      g.continuous.continuousOn hε
  refine ⟨Φ, hin, hout, le_trans hmax (by norm_num), fun k _hk₁ hk₂ ↦ ?_, fun x hx ↦ ?_⟩
  · exact (Φ.hasPosDims_iff.mp hpos) k hk₂.le
  · have hmem : proj x ∈ Set.Icc a b := hsub ⟨x, hx, rfl⟩
    have hg_eq : g (proj x) = f x := by
      have h1 := ContinuousMap.congr_fun hg ⟨proj x, ⟨x, hx, rfl⟩⟩
      change g (proj x) = f (lift (proj x)) at h1
      have h2 : lift (proj x) = x := by ext i; fin_cases i; rfl
      simpa [h2] using h1
    rw [← hg_eq, ANN.realizeEuclidScalar_apply]
    have hcast : (fun _ : Fin 1 ↦ proj x) = x.ofLp := by
      ext i; fin_cases i; rfl
    rw [← hcast]
    exact happrox (proj x) hmem

/-! ### Depth-1 Affine Non-Approximability Sharpness Witness -/

/-- **Sharpness witness (`maxHiddenWidth = 0` insufficiency)**: no single-layer affine network
`Φ : ANN` with `Φ.length = 1` (hence `Φ.maxHiddenWidth = 0`) can uniformly approximate `x ↦ |x|` on
`[-1, 1]` within `< 1 / 2`. -/
theorem not_exists_affine_approx_abs_Icc (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1)
    (hlen : Φ.length = 1) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      1 / 2 ≤ |Φ.realizeAt relu hin hout (fun _ ↦ x) 0 - abs x| := by
  by_contra! h
  rcases Φ with ⟨m, n, c⟩
  cases c with
  | single L =>
    dsimp only at hin hout
    subst hin hout
    have hneg := abs_lt.mp (h (-1) ⟨by norm_num, by norm_num⟩)
    have hzero := abs_lt.mp (h 0 ⟨by norm_num, by norm_num⟩)
    have hpos := abs_lt.mp (h 1 ⟨by norm_num, by norm_num⟩)
    simp only [ANN.realizeAt_rfl, ANN.realize_mk, ANNChain.realize_single,
      AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one] at hneg hzero hpos
    norm_num at hneg hzero hpos
    linarith
  | cons _ tail =>
    have := tail.one_le_length
    change tail.length + 1 = 1 at hlen
    omega

end NeuralNetwork
