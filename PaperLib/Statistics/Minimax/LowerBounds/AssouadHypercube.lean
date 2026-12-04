/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Minimax.LowerBounds.LeCamMixture
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Assouad's Hypercube Lemma for Minimax Lower Bounds

This module formalizes Assouad's hypercube method for minimax risk lower bounds on the Boolean
hypercube $\{0, 1\}^d$:

- Boolean hypercube coordinate flips (`PaperLib.Statistics.MinimaxBounds.flipCoord`), coordinate
  slices (`PaperLib.Statistics.MinimaxBounds.hypercubeSlice`), and uniform slice mixtures
  (`PaperLib.Statistics.MinimaxBounds.hypercubeSliceMixture`);
- Assouad's master mixture total-variation lower bound
  (`PaperLib.Statistics.MinimaxBounds.assouad_hypercube_sliceMixture_tv`) and adjacent-edge
  total-variation bounds (`PaperLib.Statistics.MinimaxBounds.assouad_hypercube_tv_sum`,
  `PaperLib.Statistics.MinimaxBounds.assouad_hypercube_tv`);
- KL-divergence, Bretagnolle–Huber, and Hellinger-affinity corollaries
  (`PaperLib.Statistics.MinimaxBounds.assouad_hypercube_kl`,
  `PaperLib.Statistics.MinimaxBounds.assouad_hypercube_bretagnolleHuber`,
  `PaperLib.Statistics.MinimaxBounds.assouad_hypercube_hellinger`,
  `PaperLib.Statistics.MinimaxBounds.assouad_hypercube_hellinger_product`);
- Quadratic upper bound on binary Kullback–Leibler divergence
  (`PaperLib.Statistics.MinimaxBounds.toReal_binaryKL_le_sq_div`) and canonical minimax lower
  bounds for Gaussian location models
  (`PaperLib.Statistics.MinimaxBounds.gaussianLocation_minimax_lower`) and Bernoulli product models
  (`PaperLib.Statistics.MinimaxBounds.bernoulliProduct_minimax_lower`).

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Statistics.MinimaxBounds.flipCoord`: coordinate flip involution on `Fin d → Bool`.
* `PaperLib.Statistics.MinimaxBounds.hypercubeSlice`: codimension-one slice
  `{v : Fin d → Bool | v i = b}`.
* `PaperLib.Statistics.MinimaxBounds.hypercubeSliceMixture`: uniform mixture of measures indexed by
  a codimension-one slice `hypercubeSlice i b`.

## Main results

* `PaperLib.Statistics.MinimaxBounds.assouad_hypercube_sliceMixture_tv`,
  `PaperLib.Statistics.MinimaxBounds.assouad_hypercube_tv_sum`,
  `PaperLib.Statistics.MinimaxBounds.assouad_hypercube_tv`: slice-mixture, edge-sum, and uniform
  total-variation forms of Assouad's hypercube lemma.
* `PaperLib.Statistics.MinimaxBounds.assouad_hypercube_kl`,
  `PaperLib.Statistics.MinimaxBounds.assouad_hypercube_bretagnolleHuber`,
  `PaperLib.Statistics.MinimaxBounds.assouad_hypercube_hellinger`,
  `PaperLib.Statistics.MinimaxBounds.assouad_hypercube_hellinger_product`: Pinsker KL,
  Bretagnolle–Huber, Hellinger affinity, and `n`-fold i.i.d. product forms of Assouad's lemma.
* `PaperLib.Statistics.MinimaxBounds.toReal_binaryKL_le_sq_div`,
  `PaperLib.Statistics.MinimaxBounds.gaussianLocation_minimax_lower`,
  `PaperLib.Statistics.MinimaxBounds.bernoulliProduct_minimax_lower`: binary KL quadratic bound
  and minimax lower bounds for Gaussian location and Bernoulli product models.

## References

* [P. Assouad, *Densité et dimension*][assouad1983] (1983), Annales de l'Institut Fourier 33(3),
  233--282, doi:10.5802/aif.938.

## Tags

Assouad, hypercube, minimax risk, total variation, Kullback-Leibler, Hellinger
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open _root_.Statistics.MinimaxBounds (minimaxRisk le_minimaxRisk_iff estimatorRisk
  estimatorRisk_def estimatorRisk_le_maxRisk maxRisk finsetMixture finsetMixture_apply
  isProbabilityMeasure_finsetMixture measureReal_sub_le_half_tvDist
  one_sub_half_tvDist_le_measureReal_compl_add half_tvDist_le_sqrt_half_klDiv
  half_tvDist_le_sqrt_one_sub_sq_hellingerAffinity hellingerAffinity_pi_const klDiv_pi
  klDiv_pi_const)
open scoped ENNReal NNReal

namespace PaperLib.Statistics.MinimaxBounds

/-! ### Boolean Hypercube Coordinates, Flips, and Adjacent Slices -/

section Hypercube

variable {d : ℕ}

/-- Flip the `i`-th Boolean coordinate of a vertex `v : Fin d → Bool`. -/
def flipCoord (v : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  Function.update v i (!v i)

/-- Definitional unfolding of `flipCoord`. -/
theorem flipCoord_def (v : Fin d → Bool) (i : Fin d) :
    flipCoord v i = Function.update v i (!v i) := by rfl

/-- Evaluating `flipCoord v i` at the flipped coordinate `i` negates `v i`. -/
@[simp]
theorem flipCoord_apply_same (v : Fin d → Bool) (i : Fin d) :
    flipCoord v i i = !v i := by
  simp [flipCoord_def]

/-- Evaluating `flipCoord v i` at any coordinate `j ≠ i` leaves `v j` unchanged. -/
@[simp]
theorem flipCoord_apply_ne (v : Fin d → Bool) {i j : Fin d} (hij : j ≠ i) :
    flipCoord v i j = v j := by
  simp [flipCoord_def, hij]

/-- Flipping coordinate `i` twice recovers the original vertex. -/
@[simp]
theorem flipCoord_flipCoord (v : Fin d → Bool) (i : Fin d) :
    flipCoord (flipCoord v i) i = v := by
  ext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- Flipping coordinate `i` is a bijection on `Fin d → Bool`. -/
theorem flipCoord_bijective (i : Fin d) :
    Function.Bijective (fun v : Fin d → Bool ↦ flipCoord v i) :=
  Function.Involutive.bijective fun v ↦ flipCoord_flipCoord v i

/-- The codimension-one slice of `{0, 1}^d` consisting of vertices `v` with `v i = b`. -/
def hypercubeSlice (i : Fin d) (b : Bool) : Finset (Fin d → Bool) :=
  Finset.univ.filter fun v ↦ v i = b

/-- Definitional unfolding of `hypercubeSlice`. -/
theorem hypercubeSlice_def (i : Fin d) (b : Bool) :
    hypercubeSlice i b = Finset.univ.filter fun v ↦ v i = b := by rfl

/-- Membership characterization for `hypercubeSlice`. -/
@[simp]
theorem mem_hypercubeSlice_iff {i : Fin d} {b : Bool} {v : Fin d → Bool} :
    v ∈ hypercubeSlice i b ↔ v i = b := by
  simp [hypercubeSlice_def]

private theorem sum_hypercubeSlice_not {M : Type*} [AddCommMonoid M]
    (i : Fin d) (b : Bool) (f : (Fin d → Bool) → M) :
    ∑ v ∈ hypercubeSlice i (!b), f v = ∑ v ∈ hypercubeSlice i b, f (flipCoord v i) := by
  refine (Finset.sum_nbij' (fun v ↦ flipCoord v i) (fun w ↦ flipCoord w i)
    ?_ ?_ ?_ ?_ ?_).symm
  · intro v hv
    simp only [mem_hypercubeSlice_iff] at hv ⊢
    simp [hv]
  · intro w hw
    simp only [mem_hypercubeSlice_iff] at hw ⊢
    simp [hw]
  · intro v _
    exact flipCoord_flipCoord v i
  · intro w _
    exact flipCoord_flipCoord w i
  · intro _ _
    rfl

private theorem card_hypercubeSlice_not (i : Fin d) (b : Bool) :
    (hypercubeSlice i (!b)).card = (hypercubeSlice i b).card := by
  simpa using sum_hypercubeSlice_not i b (fun _ ↦ (1 : ℕ))

private theorem disjoint_hypercubeSlice_false_true (i : Fin d) :
    Disjoint (hypercubeSlice i false) (hypercubeSlice i true) := by
  rw [Finset.disjoint_left]
  intro v hv0 hv1
  simp only [mem_hypercubeSlice_iff] at hv0 hv1
  rw [hv0] at hv1
  cases hv1

private theorem union_hypercubeSlice_false_true (i : Fin d) :
    hypercubeSlice i false ∪ hypercubeSlice i true = Finset.univ := by
  ext v
  simp only [Finset.mem_union, mem_hypercubeSlice_iff, Finset.mem_univ, iff_true]
  exact (Bool.eq_false_or_eq_true (v i)).symm

/-- Every codimension-one slice of `{0, 1}^d` has cardinality `2 ^ (d - 1)`. -/
theorem card_hypercubeSlice (i : Fin d) (b : Bool) :
    (hypercubeSlice i b).card = 2 ^ (d - 1) := by
  have hsum : (hypercubeSlice i false).card + (hypercubeSlice i true).card = 2 ^ d := by
    rw [← Finset.card_union_of_disjoint (disjoint_hypercubeSlice_false_true i),
      union_hypercubeSlice_false_true i, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have heq : (hypercubeSlice i true).card = (hypercubeSlice i false).card := by
    simpa using card_hypercubeSlice_not i false
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := (mul_pow_sub_one i.pos.ne' 2).symm
  cases b <;> omega

/-- A sum over the Boolean hypercube decomposes into paired edges across coordinate `i`. -/
theorem sum_hypercube_eq_sum_slices {M : Type*} [AddCommMonoid M]
    (i : Fin d) (f : (Fin d → Bool) → M) :
    ∑ v : Fin d → Bool, f v =
      ∑ v ∈ hypercubeSlice i false, (f v + f (flipCoord v i)) := by
  have huniv : ∑ v : Fin d → Bool, f v =
      ∑ v ∈ hypercubeSlice i false, f v + ∑ v ∈ hypercubeSlice i true, f v := by
    rw [← Finset.sum_union (disjoint_hypercubeSlice_false_true i),
      union_hypercubeSlice_false_true i]
  have htrue : ∑ v ∈ hypercubeSlice i true, f v =
      ∑ v ∈ hypercubeSlice i false, f (flipCoord v i) := by
    simpa using sum_hypercubeSlice_not i false f
  rw [huniv, htrue, ← Finset.sum_add_distrib]

/-- The uniform mixture of measures indexed by the codimension-one slice `{v | v i = b}`. -/
noncomputable def hypercubeSliceMixture {X : Type*} [MeasurableSpace X]
    (P : (Fin d → Bool) → Measure X) (i : Fin d) (b : Bool) : Measure X :=
  finsetMixture (hypercubeSlice i b) (fun _ ↦ (2 ^ (d - 1) : ℝ≥0)⁻¹) P

/-- Definitional unfolding of `hypercubeSliceMixture`. -/
theorem hypercubeSliceMixture_def {X : Type*} [MeasurableSpace X]
    (P : (Fin d → Bool) → Measure X) (i : Fin d) (b : Bool) :
    hypercubeSliceMixture P i b =
      finsetMixture (hypercubeSlice i b) (fun _ ↦ (2 ^ (d - 1) : ℝ≥0)⁻¹) P := by rfl

/-- Evaluation of `hypercubeSliceMixture` on a set `A`. -/
theorem hypercubeSliceMixture_apply {X : Type*} [MeasurableSpace X]
    (P : (Fin d → Bool) → Measure X) (i : Fin d) (b : Bool) (A : Set X) :
    hypercubeSliceMixture P i b A =
      ∑ v ∈ hypercubeSlice i b, (2 ^ (d - 1) : ℝ≥0∞)⁻¹ * P v A := by
  rw [hypercubeSliceMixture_def, finsetMixture_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [ENNReal.coe_inv (pow_ne_zero (d - 1) two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat]

/-- Every uniform slice mixture of probability measures is a probability measure. -/
theorem isProbabilityMeasure_hypercubeSliceMixture {X : Type*} [MeasurableSpace X]
    (P : (Fin d → Bool) → Measure X) [∀ v, IsProbabilityMeasure (P v)]
    (i : Fin d) (b : Bool) :
    IsProbabilityMeasure (hypercubeSliceMixture P i b) := by
  rw [hypercubeSliceMixture_def]
  refine isProbabilityMeasure_finsetMixture _ _ ?_ P
  rw [Finset.sum_const, card_hypercubeSlice i b, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ (pow_ne_zero (d - 1) two_ne_zero)

end Hypercube

/-! ### Assouad's Hypercube Lemma -/

section AssouadBounds

private theorem isFiniteMeasure_finsetMixture {ι X : Type*} [MeasurableSpace X]
    (s : Finset ι) (w : ι → ℝ≥0) (η : ι → Measure X) [∀ j, IsFiniteMeasure (η j)] :
    IsFiniteMeasure (finsetMixture s w η) := by
  constructor
  rw [finsetMixture_apply]
  exact ENNReal.sum_lt_top.mpr fun j _ ↦
    lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top (η j) Set.univ))

private theorem tvDist_finsetMixture_le {ι X : Type*} [MeasurableSpace X]
    (s : Finset ι) (w : ι → ℝ≥0) (μ ν : ι → Measure X)
    [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)] :
    tvDist (finsetMixture s w μ) (finsetMixture s w ν) ≤
      ∑ j ∈ s, (w j : ℝ) * tvDist (μ j) (ν j) := by
  have : IsFiniteMeasure (finsetMixture s w μ) := isFiniteMeasure_finsetMixture s w μ
  have : IsFiniteMeasure (finsetMixture s w ν) := isFiniteMeasure_finsetMixture s w ν
  obtain ⟨E, hE⟩ := exists_isHahnDecomposition (finsetMixture s w μ) (finsetMixture s w ν)
  have hreal : ∀ (η : ι → Measure X) [∀ j, IsFiniteMeasure (η j)] (A : Set X),
      (finsetMixture s w η).real A = ∑ j ∈ s, (w j : ℝ) * (η j).real A := by
    intro η _ A
    simp only [Measure.real, finsetMixture_apply]
    rw [ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
    · intro j _
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top (η j) A)
  rw [hE.tvDist_eq, hreal ν E, hreal μ E, hreal μ Eᶜ, hreal ν Eᶜ]
  calc
    (∑ j ∈ s, (w j : ℝ) * (ν j).real E) - (∑ j ∈ s, (w j : ℝ) * (μ j).real E) +
        ((∑ j ∈ s, (w j : ℝ) * (μ j).real Eᶜ) - (∑ j ∈ s, (w j : ℝ) * (ν j).real Eᶜ))
      = ∑ j ∈ s,
          (w j : ℝ) * (((ν j).real E - (μ j).real E) + ((μ j).real Eᶜ - (ν j).real Eᶜ)) := by
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, mul_sub, mul_add]
    _ ≤ ∑ j ∈ s, (w j : ℝ) * (tvDist (μ j) (ν j) / 2 + tvDist (μ j) (ν j) / 2) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
          refine add_le_add ?_ (measureReal_sub_le_half_tvDist (μ j) (ν j) hE.measurableSet.compl)
          rw [tvDist_comm (μ j) (ν j)]
          exact measureReal_sub_le_half_tvDist (ν j) (μ j) hE.measurableSet
    _ = ∑ j ∈ s, (w j : ℝ) * tvDist (μ j) (ν j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring

private theorem sum_slice_error_eq_sliceMixture {Θ X : Type*} [MeasurableSpace X]
    {d : ℕ} (P : Θ → Measure X) (θ : (Fin d → Bool) → Θ) (i : Fin d) (E : Set X) :
    (∑ v ∈ hypercubeSlice i false, P (θ v) E) +
      (∑ v ∈ hypercubeSlice i true, P (θ v) Eᶜ) =
    (2 ^ (d - 1) : ℝ≥0∞) *
      (hypercubeSliceMixture (P ∘ θ) i false E + hypercubeSliceMixture (P ∘ θ) i true Eᶜ) := by
  have h0 : (2 ^ (d - 1) : ℝ≥0∞) ≠ 0 := pow_ne_zero _ two_ne_zero
  have htop : (2 ^ (d - 1) : ℝ≥0∞) ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hcoeff : (2 ^ (d - 1) : ℝ≥0∞) * (2 ^ (d - 1) : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel h0 htop
  simp only [hypercubeSliceMixture_apply, Function.comp_apply, ← Finset.mul_sum, mul_add,
    ← mul_assoc, hcoeff, one_mul]

private theorem hamming_error_sum_le_estimatorRisk {Θ X A : Type*}
    [MeasurableSpace X] [MeasurableSpace A]
    (P : Θ → Measure X) (L : Θ → A → ℝ≥0∞) {d : ℕ} (θ : (Fin d → Bool) → Θ)
    (ψ : Fin d → A → Bool) (hψ : ∀ i, Measurable (ψ i)) {α : ℝ}
    (hham : ∀ (v : Fin d → Bool) (a : A),
      ENNReal.ofReal α * ∑ i : Fin d, (if ψ i a ≠ v i then (1 : ℝ≥0∞) else 0) ≤ L (θ v) a)
    {T : X → A} (hT : Measurable T) (v : Fin d → Bool) :
    ENNReal.ofReal α * ∑ i : Fin d, P (θ v) {x | ψ i (T x) ≠ v i} ≤
      estimatorRisk P L T (θ v) := by
  have hmeas : ∀ i : Fin d, MeasurableSet {x | ψ i (T x) ≠ v i} := fun i ↦
    (hψ i |>.comp hT) (MeasurableSet.singleton (v i)).compl
  have hind : ∀ i : Fin d,
      (fun x ↦ ENNReal.ofReal α * (if ψ i (T x) ≠ v i then (1 : ℝ≥0∞) else 0)) =
        Set.indicator {x | ψ i (T x) ≠ v i} (fun _ ↦ ENNReal.ofReal α) := by
    intro i
    ext x
    by_cases hx : ψ i (T x) ≠ v i <;> simp [hx]
  rw [estimatorRisk_def]
  calc
    ENNReal.ofReal α * ∑ i : Fin d, P (θ v) {x | ψ i (T x) ≠ v i}
      = ∑ i : Fin d,
          ∫⁻ x, ENNReal.ofReal α * (if ψ i (T x) ≠ v i then (1 : ℝ≥0∞) else 0) ∂(P (θ v)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hind i, lintegral_indicator_const (hmeas i)]
    _ = ∫⁻ x, ENNReal.ofReal α *
          ∑ i : Fin d, (if ψ i (T x) ≠ v i then (1 : ℝ≥0∞) else 0) ∂(P (θ v)) := by
            symm
            simp only [Finset.mul_sum]
            refine lintegral_finsetSum Finset.univ fun i _ ↦ ?_
            rw [hind i]
            exact measurable_const.indicator (hmeas i)
    _ ≤ ∫⁻ x, L (θ v) (T x) ∂(P (θ v)) := lintegral_mono fun x ↦ hham v (T x)

private theorem sliceMixture_tv_le_sum_error {Θ X A : Type*}
    [MeasurableSpace X] [MeasurableSpace A]
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    {d : ℕ} (θ : (Fin d → Bool) → Θ) (ψ : Fin d → A → Bool) (hψ : ∀ i, Measurable (ψ i))
    {T : X → A} (hT : Measurable T) (i : Fin d) :
    (2 ^ (d - 1) : ℝ≥0∞) * ENNReal.ofReal
        (1 - tvDist (hypercubeSliceMixture (P ∘ θ) i false)
          (hypercubeSliceMixture (P ∘ θ) i true) / 2) ≤
      ∑ v : Fin d → Bool, P (θ v) {x | ψ i (T x) ≠ v i} := by
  let E : Set X := {x | ψ i (T x) = true}
  have hE : MeasurableSet E := (hψ i |>.comp hT) (MeasurableSet.singleton true)
  have hEc : Eᶜ = {x | ψ i (T x) = false} := by
    ext x
    simp [E]
  have : IsProbabilityMeasure (hypercubeSliceMixture (P ∘ θ) i false) :=
    isProbabilityMeasure_hypercubeSliceMixture (P := fun v ↦ P (θ v)) i false
  have : IsProbabilityMeasure (hypercubeSliceMixture (P ∘ θ) i true) :=
    isProbabilityMeasure_hypercubeSliceMixture (P := fun v ↦ P (θ v)) i true
  have htv := one_sub_half_tvDist_le_measureReal_compl_add
    (hypercubeSliceMixture (P ∘ θ) i true) (hypercubeSliceMixture (P ∘ θ) i false) hE
  rw [tvDist_comm] at htv
  have htv_enn : ENNReal.ofReal
      (1 - tvDist (hypercubeSliceMixture (P ∘ θ) i false)
        (hypercubeSliceMixture (P ∘ θ) i true) / 2) ≤
      hypercubeSliceMixture (P ∘ θ) i false E + hypercubeSliceMixture (P ∘ θ) i true Eᶜ := by
    calc
      ENNReal.ofReal
          (1 - tvDist (hypercubeSliceMixture (P ∘ θ) i false)
            (hypercubeSliceMixture (P ∘ θ) i true) / 2)
        ≤ ENNReal.ofReal ((hypercubeSliceMixture (P ∘ θ) i true).real Eᶜ +
            (hypercubeSliceMixture (P ∘ θ) i false).real E) := ENNReal.ofReal_le_ofReal htv
      _ = hypercubeSliceMixture (P ∘ θ) i false E + hypercubeSliceMixture (P ∘ θ) i true Eᶜ := by
            rw [ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
              ofReal_measureReal, ofReal_measureReal, add_comm]
  have hsplit : ∑ v : Fin d → Bool, P (θ v) {x | ψ i (T x) ≠ v i} =
      (∑ v ∈ hypercubeSlice i false, P (θ v) E) +
        (∑ v ∈ hypercubeSlice i true, P (θ v) Eᶜ) := by
    rw [← union_hypercubeSlice_false_true i,
      Finset.sum_union (disjoint_hypercubeSlice_false_true i)]
    congr 1
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      simp only [mem_hypercubeSlice_iff] at hv
      congr 1 with x
      simp [E, hv]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      simp only [mem_hypercubeSlice_iff] at hv
      rw [hEc]
      congr 1 with x
      simp [hv]
  rw [hsplit, sum_slice_error_eq_sliceMixture]
  exact mul_le_mul_right htv_enn _

variable {Θ X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
  (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)] (L : Θ → A → ℝ≥0∞)

/-- **Assouad's hypercube lemma (master slice-mixture form)**: if the loss decomposes additively
across `d > 0` binary coordinates with separation `α ≥ 0`, the minimax risk is bounded below by
`(α / 2) * ∑ i, (1 - tvDist (P̄_{i,0}) (P̄_{i,1}) / 2)`. -/
theorem assouad_hypercube_sliceMixture_tv {d : ℕ} (hd : 0 < d) (θ : (Fin d → Bool) → Θ)
    (ψ : Fin d → A → Bool) (hψ : ∀ i, Measurable (ψ i)) {α : ℝ} (hα : 0 ≤ α)
    (hham : ∀ (v : Fin d → Bool) (a : A),
      ENNReal.ofReal α * ∑ i : Fin d, (if ψ i a ≠ v i then (1 : ℝ≥0∞) else 0) ≤ L (θ v) a) :
    ENNReal.ofReal ((α / 2) * ∑ i : Fin d,
      (1 - tvDist (hypercubeSliceMixture (P ∘ θ) i false)
        (hypercubeSliceMixture (P ∘ θ) i true) / 2)) ≤ minimaxRisk P L := by
  rw [le_minimaxRisk_iff]
  intro T hT
  -- Step 1: Sum coordinatewise Hamming error probabilities and bound by `2^d * maxRisk P L T`.
  have hsum_risk :
      ENNReal.ofReal α * ∑ i : Fin d, ∑ v : Fin d → Bool, P (θ v) {x | ψ i (T x) ≠ v i} ≤
        (2 ^ d : ℝ≥0∞) * maxRisk P L T := by
    calc
      ENNReal.ofReal α * ∑ i : Fin d, ∑ v : Fin d → Bool, P (θ v) {x | ψ i (T x) ≠ v i}
        = ∑ v : Fin d → Bool,
            ENNReal.ofReal α * ∑ i : Fin d, P (θ v) {x | ψ i (T x) ≠ v i} := by
            rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _v : Fin d → Bool, maxRisk P L T :=
            Finset.sum_le_sum fun v _ ↦
              le_trans (hamming_error_sum_le_estimatorRisk P L θ ψ hψ hham hT v)
                (estimatorRisk_le_maxRisk P L T (θ v))
      _ = (2 ^ d : ℝ≥0∞) * maxRisk P L T := by
            simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
  -- Step 2: Apply Le Cam's two-point testing inequality on each coordinate slice pair.
  have hnonneg : ∀ i : Fin d,
      0 ≤ 1 - tvDist (hypercubeSliceMixture (P ∘ θ) i false)
        (hypercubeSliceMixture (P ∘ θ) i true) / 2 := fun i ↦ by
    have : IsProbabilityMeasure (hypercubeSliceMixture (P ∘ θ) i false) :=
      isProbabilityMeasure_hypercubeSliceMixture (P := fun v ↦ P (θ v)) i false
    have : IsProbabilityMeasure (hypercubeSliceMixture (P ∘ θ) i true) :=
      isProbabilityMeasure_hypercubeSliceMixture (P := fun v ↦ P (θ v)) i true
    have hadd := tvDist_le_add (μ := hypercubeSliceMixture (P ∘ θ) i false)
      (ν := hypercubeSliceMixture (P ∘ θ) i true)
    simp only [probReal_univ] at hadd
    linarith
  have hpow0 : (2 ^ (d - 1) : ℝ≥0∞) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hpowtop : (2 ^ (d - 1) : ℝ≥0∞) ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hpow2 : (2 ^ d : ℝ≥0∞) = (2 ^ (d - 1) : ℝ≥0∞) * 2 :=
    (pow_sub_one_mul hd.ne' (2 : ℝ≥0∞)).symm
  have htot :
      (2 ^ (d - 1) : ℝ≥0∞) *
        ENNReal.ofReal (α * ∑ i : Fin d,
          (1 - tvDist (hypercubeSliceMixture (P ∘ θ) i false)
            (hypercubeSliceMixture (P ∘ θ) i true) / 2)) ≤
      (2 ^ (d - 1) : ℝ≥0∞) * (2 * maxRisk P L T) := by
    calc
      (2 ^ (d - 1) : ℝ≥0∞) *
          ENNReal.ofReal (α * ∑ i : Fin d,
            (1 - tvDist (hypercubeSliceMixture (P ∘ θ) i false)
              (hypercubeSliceMixture (P ∘ θ) i true) / 2))
        = ENNReal.ofReal α * ∑ i : Fin d,
            (2 ^ (d - 1) : ℝ≥0∞) * ENNReal.ofReal
              (1 - tvDist (hypercubeSliceMixture (P ∘ θ) i false)
                (hypercubeSliceMixture (P ∘ θ) i true) / 2) := by
            rw [ENNReal.ofReal_mul hα,
              ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnonneg i, ← Finset.mul_sum]
            ring
      _ ≤ ENNReal.ofReal α * ∑ i : Fin d, ∑ v : Fin d → Bool, P (θ v) {x | ψ i (T x) ≠ v i} :=
            mul_le_mul_right (Finset.sum_le_sum fun i _ ↦
              sliceMixture_tv_le_sum_error P θ ψ hψ hT i) _
      _ ≤ (2 ^ d : ℝ≥0∞) * maxRisk P L T := hsum_risk
      _ = (2 ^ (d - 1) : ℝ≥0∞) * (2 * maxRisk P L T) := by rw [hpow2, mul_assoc]
  -- Step 3: Cancel `2 ^ (d - 1)` and divide by `2`.
  have hcancel : ENNReal.ofReal (α * ∑ i : Fin d,
      (1 - tvDist (hypercubeSliceMixture (P ∘ θ) i false)
        (hypercubeSliceMixture (P ∘ θ) i true) / 2)) ≤ 2 * maxRisk P L T :=
    (ENNReal.mul_le_mul_iff_right hpow0 hpowtop).mp htot
  have hhalf : ENNReal.ofReal ((α / 2) * ∑ i : Fin d,
      (1 - tvDist (hypercubeSliceMixture (P ∘ θ) i false)
        (hypercubeSliceMixture (P ∘ θ) i true) / 2)) =
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (α * ∑ i : Fin d,
        (1 - tvDist (hypercubeSliceMixture (P ∘ θ) i false)
          (hypercubeSliceMixture (P ∘ θ) i true) / 2)) := by
    have hrew : (α / 2) * ∑ i : Fin d,
        (1 - tvDist (hypercubeSliceMixture (P ∘ θ) i false)
          (hypercubeSliceMixture (P ∘ θ) i true) / 2) =
        2⁻¹ * (α * ∑ i : Fin d,
          (1 - tvDist (hypercubeSliceMixture (P ∘ θ) i false)
            (hypercubeSliceMixture (P ∘ θ) i true) / 2)) := by ring
    rw [hrew, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat]
  rw [hhalf]
  calc
    (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (α * ∑ i : Fin d,
        (1 - tvDist (hypercubeSliceMixture (P ∘ θ) i false)
          (hypercubeSliceMixture (P ∘ θ) i true) / 2))
      ≤ (2 : ℝ≥0∞)⁻¹ * (2 * maxRisk P L T) := mul_le_mul_right hcancel _
    _ = maxRisk P L T := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- **Assouad's hypercube lemma (sum over adjacent hypercube edges)**: bounds the minimax risk
from below by `(α / 2^d)` times the sum of `1 - tvDist (P (θ v)) (P (θ (flipCoord v i))) / 2`
over all coordinates `i` and vertices `v` with `v i = false`. -/
theorem assouad_hypercube_tv_sum {d : ℕ} (θ : (Fin d → Bool) → Θ)
    (ψ : Fin d → A → Bool) (hψ : ∀ i, Measurable (ψ i)) {α : ℝ} (hα : 0 ≤ α)
    (hham : ∀ (v : Fin d → Bool) (a : A),
      ENNReal.ofReal α * ∑ i : Fin d, (if ψ i a ≠ v i then (1 : ℝ≥0∞) else 0) ≤ L (θ v) a) :
    ENNReal.ofReal ((α / (2 ^ d : ℝ)) * ∑ i : Fin d, ∑ v ∈ hypercubeSlice i false,
      (1 - tvDist (P (θ v)) (P (θ (flipCoord v i))) / 2)) ≤ minimaxRisk P L := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hpow_real : (2 ^ d : ℝ) = 2 * (2 ^ (d - 1) : ℝ) := (mul_pow_sub_one hd.ne' 2).symm
    have hslice_true : ∀ i : Fin d,
        hypercubeSliceMixture (P ∘ θ) i true =
          finsetMixture (hypercubeSlice i false) (fun _ ↦ (2 ^ (d - 1) : ℝ≥0)⁻¹)
            (fun v ↦ P (θ (flipCoord v i))) := by
      intro i
      ext A _
      simp only [hypercubeSliceMixture_apply, finsetMixture_apply, Function.comp_apply]
      have hc : (((2 ^ (d - 1) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) = (2 ^ (d - 1) : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.coe_inv (pow_ne_zero (d - 1) two_ne_zero), ENNReal.coe_pow,
          ENNReal.coe_ofNat]
      simp only [hc]
      simpa using sum_hypercubeSlice_not i false (fun v ↦ (2 ^ (d - 1) : ℝ≥0∞)⁻¹ * P (θ v) A)
    have hcoord : ∀ i : Fin d,
        (2 ^ (d - 1) : ℝ)⁻¹ * ∑ v ∈ hypercubeSlice i false,
          (1 - tvDist (P (θ v)) (P (θ (flipCoord v i))) / 2) ≤
        1 - tvDist (hypercubeSliceMixture (P ∘ θ) i false)
          (hypercubeSliceMixture (P ∘ θ) i true) / 2 := by
      intro i
      have htv := tvDist_finsetMixture_le (hypercubeSlice i false)
        (fun _ ↦ (2 ^ (d - 1) : ℝ≥0)⁻¹) (fun v ↦ P (θ v)) (fun v ↦ P (θ (flipCoord v i)))
      have hfalse_eq : finsetMixture (hypercubeSlice i false) (fun _ ↦ (2 ^ (d - 1) : ℝ≥0)⁻¹)
          (fun v ↦ P (θ v)) = hypercubeSliceMixture (P ∘ θ) i false := rfl
      rw [hfalse_eq, ← hslice_true i] at htv
      simp only [NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, ← Finset.mul_sum] at htv
      have hcard : (∑ _v ∈ hypercubeSlice i false, (1 : ℝ)) = (2 ^ (d - 1) : ℝ) := by
        simp [card_hypercubeSlice i false]
      calc
        (2 ^ (d - 1) : ℝ)⁻¹ * ∑ v ∈ hypercubeSlice i false,
            (1 - tvDist (P (θ v)) (P (θ (flipCoord v i))) / 2)
          = (2 ^ (d - 1) : ℝ)⁻¹ *
              ((∑ _v ∈ hypercubeSlice i false, (1 : ℝ)) -
                (∑ v ∈ hypercubeSlice i false, tvDist (P (θ v)) (P (θ (flipCoord v i)))) / 2) := by
              rw [Finset.sum_sub_distrib, Finset.sum_div]
        _ = 1 - ((2 ^ (d - 1) : ℝ)⁻¹ *
              ∑ v ∈ hypercubeSlice i false, tvDist (P (θ v)) (P (θ (flipCoord v i)))) / 2 := by
              rw [hcard]
              field_simp
        _ ≤ 1 - tvDist (hypercubeSliceMixture (P ∘ θ) i false)
              (hypercubeSliceMixture (P ∘ θ) i true) / 2 := by
              linarith
    have hle :
        (α / (2 ^ d : ℝ)) * ∑ i : Fin d, ∑ v ∈ hypercubeSlice i false,
          (1 - tvDist (P (θ v)) (P (θ (flipCoord v i))) / 2) ≤
        (α / 2) * ∑ i : Fin d,
          (1 - tvDist (hypercubeSliceMixture (P ∘ θ) i false)
            (hypercubeSliceMixture (P ∘ θ) i true) / 2) := by
      have hrew : (α / (2 ^ d : ℝ)) * ∑ i : Fin d, ∑ v ∈ hypercubeSlice i false,
          (1 - tvDist (P (θ v)) (P (θ (flipCoord v i))) / 2) =
          (α / 2) * ∑ i : Fin d, ((2 ^ (d - 1) : ℝ)⁻¹ * ∑ v ∈ hypercubeSlice i false,
            (1 - tvDist (P (θ v)) (P (θ (flipCoord v i))) / 2)) := by
        rw [hpow_real, ← Finset.mul_sum]
        field_simp
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcoord i) (by positivity)
    exact le_trans (ENNReal.ofReal_le_ofReal hle)
      (assouad_hypercube_sliceMixture_tv P L hd θ ψ hψ hα hham)

/-- **Assouad's hypercube lemma (uniform total-variation bound)**: if every adjacent hypercube
pair satisfies `tvDist (P (θ v)) (P (θ (flipCoord v i))) / 2 ≤ τ`, then
`ENNReal.ofReal ((d : ℝ) * α / 2 * (1 - τ)) ≤ minimaxRisk P L`. -/
theorem assouad_hypercube_tv {d : ℕ} (θ : (Fin d → Bool) → Θ)
    (ψ : Fin d → A → Bool) (hψ : ∀ i, Measurable (ψ i)) {α : ℝ} (hα : 0 ≤ α)
    (hham : ∀ (v : Fin d → Bool) (a : A),
      ENNReal.ofReal α * ∑ i : Fin d, (if ψ i a ≠ v i then (1 : ℝ≥0∞) else 0) ≤ L (θ v) a)
    {τ : ℝ} (htv : ∀ (v : Fin d → Bool) (i : Fin d),
      tvDist (P (θ v)) (P (θ (flipCoord v i))) / 2 ≤ τ) :
    ENNReal.ofReal ((d : ℝ) * α / 2 * (1 - τ)) ≤ minimaxRisk P L := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hpow_real : (2 ^ d : ℝ) = 2 * (2 ^ (d - 1) : ℝ) := (mul_pow_sub_one hd.ne' 2).symm
    have hsum : (d : ℝ) * (2 ^ (d - 1) : ℝ) * (1 - τ) ≤
        ∑ i : Fin d, ∑ v ∈ hypercubeSlice i false,
          (1 - tvDist (P (θ v)) (P (θ (flipCoord v i))) / 2) := by
      calc
        (d : ℝ) * (2 ^ (d - 1) : ℝ) * (1 - τ)
          = ∑ _i : Fin d, ∑ _v ∈ hypercubeSlice _i false, (1 - τ) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, card_hypercubeSlice,
                nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
              ring
        _ ≤ ∑ i : Fin d, ∑ v ∈ hypercubeSlice i false,
              (1 - tvDist (P (θ v)) (P (θ (flipCoord v i))) / 2) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
              linarith [htv v i]
    have hle : (d : ℝ) * α / 2 * (1 - τ) ≤
        (α / (2 ^ d : ℝ)) * ∑ i : Fin d, ∑ v ∈ hypercubeSlice i false,
          (1 - tvDist (P (θ v)) (P (θ (flipCoord v i))) / 2) := by
      have hrew : (d : ℝ) * α / 2 * (1 - τ) =
          (α / (2 ^ d : ℝ)) * ((d : ℝ) * (2 ^ (d - 1) : ℝ) * (1 - τ)) := by
        rw [hpow_real]
        field_simp
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    exact le_trans (ENNReal.ofReal_le_ofReal hle)
      (assouad_hypercube_tv_sum P L θ ψ hψ hα hham)

/-- **Assouad's hypercube lemma (KL-Pinsker form)**: if every adjacent hypercube pair satisfies
`klDiv (P (θ v)) (P (θ (flipCoord v i))) ≤ ENNReal.ofReal β`, then
`ENNReal.ofReal ((d : ℝ) * α / 2 * (1 - Real.sqrt (β / 2))) ≤ minimaxRisk P L`. -/
theorem assouad_hypercube_kl {d : ℕ} (θ : (Fin d → Bool) → Θ)
    (ψ : Fin d → A → Bool) (hψ : ∀ i, Measurable (ψ i)) {α : ℝ} (hα : 0 ≤ α)
    (hham : ∀ (v : Fin d → Bool) (a : A),
      ENNReal.ofReal α * ∑ i : Fin d, (if ψ i a ≠ v i then (1 : ℝ≥0∞) else 0) ≤ L (θ v) a)
    {β : ℝ} (hfin : ∀ (v : Fin d → Bool) (i : Fin d),
      klDiv (P (θ v)) (P (θ (flipCoord v i))) ≠ ∞)
    (hkl : ∀ (v : Fin d → Bool) (i : Fin d),
      (klDiv (P (θ v)) (P (θ (flipCoord v i)))).toReal ≤ β) :
    ENNReal.ofReal ((d : ℝ) * α / 2 * (1 - Real.sqrt (β / 2))) ≤ minimaxRisk P L := by
  refine assouad_hypercube_tv P L θ ψ hψ hα hham fun v i ↦ ?_
  calc
    tvDist (P (θ v)) (P (θ (flipCoord v i))) / 2
      ≤ Real.sqrt ((klDiv (P (θ v)) (P (θ (flipCoord v i)))).toReal / 2) :=
          half_tvDist_le_sqrt_half_klDiv (P (θ v)) (P (θ (flipCoord v i))) (hfin v i)
    _ ≤ Real.sqrt (β / 2) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hkl v i) zero_le_two)

/-- **Assouad's hypercube lemma (Bretagnolle–Huber form)**: for large KL radii `β`,
`ENNReal.ofReal ((d : ℝ) * α / 4 * Real.exp (-β)) ≤ minimaxRisk P L`. -/
theorem assouad_hypercube_bretagnolleHuber {d : ℕ} (θ : (Fin d → Bool) → Θ)
    (ψ : Fin d → A → Bool) (hψ : ∀ i, Measurable (ψ i)) {α : ℝ} (hα : 0 ≤ α)
    (hham : ∀ (v : Fin d → Bool) (a : A),
      ENNReal.ofReal α * ∑ i : Fin d, (if ψ i a ≠ v i then (1 : ℝ≥0∞) else 0) ≤ L (θ v) a)
    {β : ℝ} (hfin : ∀ (v : Fin d → Bool) (i : Fin d),
      klDiv (P (θ v)) (P (θ (flipCoord v i))) ≠ ∞)
    (hkl : ∀ (v : Fin d → Bool) (i : Fin d),
      (klDiv (P (θ v)) (P (θ (flipCoord v i)))).toReal ≤ β) :
    ENNReal.ofReal ((d : ℝ) * α / 4 * Real.exp (-β)) ≤ minimaxRisk P L := by
  have heq : (d : ℝ) * α / 4 * Real.exp (-β) =
      (d : ℝ) * α / 2 * (1 - (1 - Real.exp (-β) / 2)) := by ring
  rw [heq]
  refine assouad_hypercube_tv P L θ ψ hψ hα hham fun v i ↦ ?_
  have hbh := tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv (hfin v i)
  have hexp : Real.exp (-β) ≤ Real.exp (-(klDiv (P (θ v)) (P (θ (flipCoord v i)))).toReal) :=
    Real.exp_le_exp.mpr (neg_le_neg (hkl v i))
  have hnonneg : 0 ≤ 1 - Real.exp (-β) / 2 := by
    have hβ : 0 ≤ β := le_trans ENNReal.toReal_nonneg (hkl v i)
    have hexp1 : Real.exp (-β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith [hexp1]
  have hquad : (tvDist (P (θ v)) (P (θ (flipCoord v i))) / 2) ^ 2 ≤
      (1 - Real.exp (-β) / 2) ^ 2 := by
    have hpos : 0 ≤ Real.exp (-β) ^ 2 / 4 := by positivity
    nlinarith [hbh, hexp, hpos]
  exact (sq_le_sq₀ (div_nonneg tvDist_nonneg zero_le_two) hnonneg).mp hquad

/-- **Assouad's hypercube lemma (Hellinger affinity form)**: if every adjacent hypercube pair
satisfies `γ ≤ hellingerAffinity (P (θ v)) (P (θ (flipCoord v i)))` with `0 ≤ γ`, then
`ENNReal.ofReal ((d : ℝ) * α / 2 * (1 - Real.sqrt (1 - γ ^ 2))) ≤ minimaxRisk P L`. -/
theorem assouad_hypercube_hellinger {d : ℕ} (θ : (Fin d → Bool) → Θ)
    (ψ : Fin d → A → Bool) (hψ : ∀ i, Measurable (ψ i)) {α : ℝ} (hα : 0 ≤ α)
    (hham : ∀ (v : Fin d → Bool) (a : A),
      ENNReal.ofReal α * ∑ i : Fin d, (if ψ i a ≠ v i then (1 : ℝ≥0∞) else 0) ≤ L (θ v) a)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hH : ∀ (v : Fin d → Bool) (i : Fin d),
      γ ≤ hellingerAffinity (P (θ v)) (P (θ (flipCoord v i)))) :
    ENNReal.ofReal ((d : ℝ) * α / 2 * (1 - Real.sqrt (1 - γ ^ 2))) ≤ minimaxRisk P L := by
  refine assouad_hypercube_tv P L θ ψ hψ hα hham fun v i ↦ ?_
  calc
    tvDist (P (θ v)) (P (θ (flipCoord v i))) / 2
      ≤ Real.sqrt (1 - hellingerAffinity (P (θ v)) (P (θ (flipCoord v i))) ^ 2) :=
          half_tvDist_le_sqrt_one_sub_sq_hellingerAffinity (P (θ v)) (P (θ (flipCoord v i)))
    _ ≤ Real.sqrt (1 - γ ^ 2) := by
          refine Real.sqrt_le_sqrt (sub_le_sub_left ?_ 1)
          exact pow_le_pow_left₀ hγ (hH v i) 2

/-- **Assouad's hypercube lemma for `n`-fold i.i.d. product experiments**: tensorizes the
adjacent-edge Hellinger affinity `γ` to `γ ^ n`, giving the minimax lower bound
`ENNReal.ofReal ((d : ℝ) * α / 2 * (1 - Real.sqrt (1 - γ ^ (2 * n))))`. -/
theorem assouad_hypercube_hellinger_product (n : ℕ) {d : ℕ} (θ : (Fin d → Bool) → Θ)
    (ψ : Fin d → A → Bool) (hψ : ∀ i, Measurable (ψ i)) {α : ℝ} (hα : 0 ≤ α)
    (hham : ∀ (v : Fin d → Bool) (a : A),
      ENNReal.ofReal α * ∑ i : Fin d, (if ψ i a ≠ v i then (1 : ℝ≥0∞) else 0) ≤ L (θ v) a)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hH : ∀ (v : Fin d → Bool) (i : Fin d),
      γ ≤ hellingerAffinity (P (θ v)) (P (θ (flipCoord v i)))) :
    ENNReal.ofReal ((d : ℝ) * α / 2 * (1 - Real.sqrt (1 - γ ^ (2 * n)))) ≤
      minimaxRisk (fun θ ↦ Measure.pi fun _ : Fin n ↦ P θ) L := by
  have hpow : γ ^ (2 * n) = (γ ^ n) ^ 2 := by
    rw [mul_comm, pow_mul]
  rw [hpow]
  refine assouad_hypercube_hellinger (fun θ ↦ Measure.pi fun _ : Fin n ↦ P θ) L θ ψ hψ hα hham
    (pow_nonneg hγ n) fun v i ↦ ?_
  rw [hellingerAffinity_pi_const]
  exact pow_le_pow_left₀ hγ (hH v i) n

end AssouadBounds

/-! ### Binary KL Quadratic Bound and Gaussian/Bernoulli Minimax Lower Bounds -/

section Applications

private theorem mul_log_div_le_mul_sub_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * Real.log (a / b) ≤ a * (a / b - 1) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · exact mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos ha_pos hb)) ha

/-- Quadratic upper bound `(binaryKL p q).toReal ≤ ((p : ℝ) - q) ^ 2 / ((q : ℝ) * (1 - q))`
for interior success probability `0 < (q : ℝ) < 1`. -/
theorem toReal_binaryKL_le_sq_div (p q : unitInterval) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    (binaryKL p q).toReal ≤ ((p : ℝ) - q) ^ 2 / ((q : ℝ) * (1 - q)) := by
  rw [binaryKL_of_pos_of_lt_one p hq0 hq1]
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hq1' : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  have hbound :
      (p : ℝ) * Real.log ((p : ℝ) / q) + (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q)) ≤
        ((p : ℝ) - q) ^ 2 / ((q : ℝ) * (1 - q)) := by
    calc
      (p : ℝ) * Real.log ((p : ℝ) / q) + (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q))
        ≤ (p : ℝ) * ((p : ℝ) / q - 1) + (1 - (p : ℝ)) * ((1 - (p : ℝ)) / (1 - q) - 1) :=
            add_le_add (mul_log_div_le_mul_sub_one hp0 hq0)
              (mul_log_div_le_mul_sub_one hp1 hq1')
      _ = ((p : ℝ) - q) ^ 2 / ((q : ℝ) * (1 - q)) := by
            have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq0
            have hq1_ne : 1 - (q : ℝ) ≠ 0 := ne_of_gt hq1'
            field_simp
            ring
  have hnonneg : 0 ≤ ((p : ℝ) - q) ^ 2 / ((q : ℝ) * (1 - q)) := by positivity
  by_cases hlhs : 0 ≤ (p : ℝ) * Real.log ((p : ℝ) / q) +
      (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q))
  · rw [ENNReal.toReal_ofReal hlhs]
    exact hbound
  · push Not at hlhs
    rw [ENNReal.ofReal_of_nonpos (le_of_lt hlhs), ENNReal.toReal_zero]
    exact hnonneg

private theorem measurable_thresholdDecoder {d : ℕ} (c : ℝ) (i : Fin d) :
    Measurable (fun a : Fin d → ℝ ↦ decide (c ≤ a i)) := by
  refine measurable_to_countable fun a ↦ ?_
  cases h : decide (c ≤ a i)
  · have hpre : (fun x : Fin d → ℝ ↦ decide (c ≤ x i)) ⁻¹' {false} =
        {x : Fin d → ℝ | x i < c} := by
      ext x
      simp
    rw [hpre]
    exact measurableSet_lt (measurable_pi_apply i) measurable_const
  · have hpre : (fun x : Fin d → ℝ ↦ decide (c ≤ x i)) ⁻¹' {true} =
        {x : Fin d → ℝ | c ≤ x i} := by
      ext x
      simp
    rw [hpre]
    exact measurableSet_le measurable_const (measurable_pi_apply i)

private theorem hamming_le_sq_threshold {d : ℕ} (c : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (θ : (Fin d → Bool) → (Fin d → ℝ)) (hθ : ∀ v i, θ v i = if v i then c + δ else c - δ)
    (v : Fin d → Bool) (a : Fin d → ℝ) :
    ENNReal.ofReal (δ ^ 2) *
        ∑ i : Fin d, (if decide (c ≤ a i) ≠ v i then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (∑ i : Fin d, (a i - θ v i) ^ 2) := by
  have hcoord : ∀ i : Fin d,
      (if decide (c ≤ a i) ≠ v i then δ ^ 2 else 0) ≤ (a i - θ v i) ^ 2 := by
    intro i
    by_cases hne : decide (c ≤ a i) ≠ v i
    · rw [ite_eq_left_iff.mpr fun hnc ↦ absurd hne hnc, hθ v i]
      cases hvi : v i <;> simp only [hvi, ne_eq, decide_eq_false_iff_not, not_le,
        decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte] at hne ⊢ <;> nlinarith
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hne]
      exact sq_nonneg _
  have hsum_real :
      δ ^ 2 * ∑ i : Fin d, (if decide (c ≤ a i) ≠ v i then (1 : ℝ) else 0) ≤
        ∑ i : Fin d, (a i - θ v i) ^ 2 := by
    calc
      δ ^ 2 * ∑ i : Fin d, (if decide (c ≤ a i) ≠ v i then (1 : ℝ) else 0)
        = ∑ i : Fin d, (if decide (c ≤ a i) ≠ v i then δ ^ 2 else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> ring
      _ ≤ ∑ i : Fin d, (a i - θ v i) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
  calc
    ENNReal.ofReal (δ ^ 2) *
        ∑ i : Fin d, (if decide (c ≤ a i) ≠ v i then (1 : ℝ≥0∞) else 0)
      = ENNReal.ofReal (δ ^ 2 * ∑ i : Fin d, (if decide (c ≤ a i) ≠ v i then (1 : ℝ) else 0)) := by
          rw [ENNReal.ofReal_mul (sq_nonneg δ),
            ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by split_ifs <;> norm_num]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp
    _ ≤ ENNReal.ofReal (∑ i : Fin d, (a i - θ v i) ^ 2) := ENNReal.ofReal_le_ofReal hsum_real

/-- **Gaussian location minimax lower bound**: for `n` i.i.d. observations in `ℝ^d` with noise
variance `σ ^ 2 > 0` under squared `ℓ^2` loss, the minimax risk is strictly positive and bounded
below by `σ ^ 2 * d / (16 * n)`. -/
theorem gaussianLocation_minimax_lower
    (d n : ℕ) (hd : 0 < d) (hn : 0 < n) (σ : ℝ) (hσ : 0 < σ) :
    let P : (Fin d → ℝ) → Measure (Fin n → Fin d → ℝ) :=
      fun θ ↦ Measure.pi fun _ : Fin n ↦
        Measure.pi fun i : Fin d ↦ gaussianReal (θ i) (Real.toNNReal (σ ^ 2))
    let L : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞ :=
      fun θ a ↦ ENNReal.ofReal (∑ i : Fin d, (a i - θ i) ^ 2)
    0 < ENNReal.ofReal (σ ^ 2 * (d : ℝ) / (16 * (n : ℝ))) ∧
      ENNReal.ofReal (σ ^ 2 * (d : ℝ) / (16 * (n : ℝ))) ≤ minimaxRisk P L := by
  intro P L
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨ENNReal.ofReal_pos.mpr (by positivity), ?_⟩
  let δ : ℝ := σ / (2 * Real.sqrt (n : ℝ))
  have hδ_pos : 0 < δ := by positivity
  let θ : (Fin d → Bool) → (Fin d → ℝ) := fun v i ↦ if v i then δ else -δ
  let ψ : Fin d → (Fin d → ℝ) → Bool := fun i a ↦ decide (0 ≤ a i)
  have hψ : ∀ i, Measurable (ψ i) := fun i ↦ measurable_thresholdDecoder 0 i
  have hham : ∀ (v : Fin d → Bool) (a : Fin d → ℝ),
      ENNReal.ofReal (δ ^ 2) * ∑ i : Fin d, (if ψ i a ≠ v i then (1 : ℝ≥0∞) else 0) ≤
        L (θ v) a :=
    fun v a ↦ hamming_le_sq_threshold 0 hδ_pos.le θ (fun u i ↦ by simp [θ]) v a
  let var : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hvar_coe : (var : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have hvar_ne : var ≠ 0 := by
    intro h0
    have h0' : (var : ℝ) = 0 := congrArg NNReal.toReal h0
    rw [hvar_coe] at h0'
    nlinarith
  have hfin : ∀ (v : Fin d → Bool) (i : Fin d),
      klDiv (P (θ v)) (P (θ (flipCoord v i))) ≠ ∞ := fun v i ↦ by
    dsimp only [P]
    rw [klDiv_pi_const]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n)
      (klDiv_pi_gaussianReal_ne_top _ _ (fun _ ↦ hvar_ne) (fun _ ↦ hvar_ne))
  have hδ_sq : δ ^ 2 = σ ^ 2 / (4 * (n : ℝ)) := by
    dsimp only [δ]
    rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
    ring
  have hkl : ∀ (v : Fin d → Bool) (i : Fin d),
      (klDiv (P (θ v)) (P (θ (flipCoord v i)))).toReal ≤ 1 / 2 := fun v i ↦ by
    dsimp only [P]
    rw [klDiv_pi_const, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      toReal_klDiv_pi_gaussianReal _ _ (fun _ ↦ hvar_ne) (fun _ ↦ hvar_ne)]
    have hvar_pos : (0 : ℝ) < var := by
      rw [hvar_coe]
      positivity
    have hvar_ne_real : (var : ℝ) ≠ 0 := ne_of_gt hvar_pos
    have hsum_i :
        (∑ j : Fin d,
          (Real.log ((var : ℝ) / var) +
            ((var : ℝ) + (θ v j - θ (flipCoord v i) j) ^ 2) / var - 1)) =
          (4 * δ ^ 2) / σ ^ 2 := by
      rw [Finset.sum_eq_single i]
      · rw [div_self hvar_ne_real, Real.log_one, zero_add, hvar_coe]
        have hdiff : (θ v i - θ (flipCoord v i) i) ^ 2 = 4 * δ ^ 2 := by
          cases hvi : v i <;> simp [θ, hvi] <;> ring
        rw [hdiff]
        field_simp [pow_ne_zero 2 hσ.ne']
        ring
      · intro j _ hji
        simp only [θ, flipCoord_apply_ne _ hji, sub_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero, div_self hvar_ne_real, Real.log_one]
        ring
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rw [hsum_i, hδ_sq]
    have hσ_ne : σ ≠ 0 := ne_of_gt hσ
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hval : (n : ℝ) * (2⁻¹ * (4 * (σ ^ 2 / (4 * (n : ℝ))) / σ ^ 2)) = 1 / 2 := by
      field_simp
    linarith
  have hassouad := assouad_hypercube_kl P L θ ψ hψ (sq_nonneg δ) hham hfin hkl
  have hsqrt : Real.sqrt ((1 / 2 : ℝ) / 2) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) / 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hconst : (d : ℝ) * δ ^ 2 / 2 * (1 - Real.sqrt ((1 / 2 : ℝ) / 2)) =
      σ ^ 2 * (d : ℝ) / (16 * (n : ℝ)) := by
    rw [hsqrt, hδ_sq]
    ring
  rwa [hconst] at hassouad

/-- **Bernoulli product minimax lower bound**: for `n` i.i.d. observations in `{0, 1}^d` under
squared `ℓ^2` loss, the minimax risk is strictly positive and bounded below by `d / (256 * n)`. -/
theorem bernoulliProduct_minimax_lower
    (d n : ℕ) (hd : 0 < d) (hn : 0 < n) :
    let P : (Fin d → unitInterval) → Measure (Fin n → Fin d → Bool) :=
      fun p ↦ Measure.pi fun _ : Fin n ↦
        Measure.pi fun i : Fin d ↦ bernoulliMeasure true false (p i)
    let L : (Fin d → unitInterval) → (Fin d → ℝ) → ℝ≥0∞ :=
      fun p a ↦ ENNReal.ofReal (∑ i : Fin d, (a i - (p i : ℝ)) ^ 2)
    0 < ENNReal.ofReal ((d : ℝ) / (256 * (n : ℝ))) ∧
      ENNReal.ofReal ((d : ℝ) / (256 * (n : ℝ))) ≤ minimaxRisk P L := by
  intro P L
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨ENNReal.ofReal_pos.mpr (by positivity), ?_⟩
  let δ : ℝ := 1 / (8 * Real.sqrt (n : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hsqrt_ge : 1 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
  have hδ_le : δ ≤ 1 / 8 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let pPlus : unitInterval := ⟨1 / 2 + δ, by constructor <;> linarith⟩
  let pMinus : unitInterval := ⟨1 / 2 - δ, by constructor <;> linarith⟩
  let θ : (Fin d → Bool) → (Fin d → unitInterval) := fun v i ↦ if v i then pPlus else pMinus
  let ψ : Fin d → (Fin d → ℝ) → Bool := fun i a ↦ decide (1 / 2 ≤ a i)
  have hψ : ∀ i, Measurable (ψ i) := fun i ↦ measurable_thresholdDecoder (1 / 2) i
  have hham : ∀ (v : Fin d → Bool) (a : Fin d → ℝ),
      ENNReal.ofReal (δ ^ 2) * ∑ i : Fin d, (if ψ i a ≠ v i then (1 : ℝ≥0∞) else 0) ≤
        L (θ v) a :=
    fun v a ↦ hamming_le_sq_threshold (1 / 2) hδ_pos.le (fun u i ↦ (θ u i : ℝ))
      (fun u i ↦ by cases hu : u i <;> simp [θ, pPlus, pMinus, hu]) v a
  have hq_bounds : ∀ (v : Fin d → Bool) (j : Fin d),
      (3 / 8 : ℝ) ≤ (θ v j : ℝ) ∧ (θ v j : ℝ) ≤ 5 / 8 := fun v j ↦ by
    cases hvj : v j <;>
      simp only [θ, pPlus, pMinus, hvj, Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith
  have hfin_j : ∀ (v : Fin d → Bool) (i j : Fin d),
      klDiv (bernoulliMeasure true false (θ v j))
        (bernoulliMeasure true false (θ (flipCoord v i) j)) ≠ ∞ := fun v i j ↦ by
    rw [← binaryKL_def]
    obtain ⟨hlo, hhi⟩ := hq_bounds (flipCoord v i) j
    exact binaryKL_ne_top_of_pos_of_lt_one _ (by linarith) (by linarith)
  have hfin : ∀ (v : Fin d → Bool) (i : Fin d),
      klDiv (P (θ v)) (P (θ (flipCoord v i))) ≠ ∞ := fun v i ↦ by
    dsimp only [P]
    rw [klDiv_pi_const, klDiv_pi]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n)
      (ENNReal.sum_ne_top.mpr fun j _ ↦ hfin_j v i j)
  have hδ_sq : δ ^ 2 = 1 / (64 * (n : ℝ)) := by
    dsimp only [δ]
    rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
    ring
  have hkl : ∀ (v : Fin d → Bool) (i : Fin d),
      (klDiv (P (θ v)) (P (θ (flipCoord v i)))).toReal ≤ 1 / 2 := fun v i ↦ by
    dsimp only [P]
    rw [klDiv_pi_const, klDiv_pi, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_sum fun j _ ↦ hfin_j v i j]
    have hsum_i :
        (∑ j : Fin d,
          (klDiv (bernoulliMeasure true false (θ v j))
            (bernoulliMeasure true false (θ (flipCoord v i) j))).toReal) ≤ 64 / 3 * δ ^ 2 := by
      rw [Finset.sum_eq_single i]
      · rw [← binaryKL_def]
        obtain ⟨hlo, hhi⟩ := hq_bounds (flipCoord v i) i
        have hq0 : 0 < (θ (flipCoord v i) i : ℝ) := by linarith
        have hq1 : (θ (flipCoord v i) i : ℝ) < 1 := by linarith
        have hdenom : (3 / 16 : ℝ) ≤
            (θ (flipCoord v i) i : ℝ) * (1 - (θ (flipCoord v i) i : ℝ)) := by nlinarith
        have hnum : ((θ v i : ℝ) - (θ (flipCoord v i) i : ℝ)) ^ 2 = 4 * δ ^ 2 := by
          cases hvi : v i <;> simp [θ, pPlus, pMinus, hvi] <;> ring
        calc
          (binaryKL (θ v i) (θ (flipCoord v i) i)).toReal
            ≤ ((θ v i : ℝ) - (θ (flipCoord v i) i : ℝ)) ^ 2 /
                ((θ (flipCoord v i) i : ℝ) * (1 - (θ (flipCoord v i) i : ℝ))) :=
                  toReal_binaryKL_le_sq_div _ _ hq0 hq1
          _ ≤ (4 * δ ^ 2) / (3 / 16) := by
                rw [hnum]
                exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hdenom
          _ = 64 / 3 * δ ^ 2 := by ring
      · intro j _ hji
        rw [← binaryKL_def]
        simp only [θ, flipCoord_apply_ne _ hji, binaryKL_self, ENNReal.toReal_zero]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    calc
      (n : ℝ) * ∑ j : Fin d,
          (klDiv (bernoulliMeasure true false (θ v j))
            (bernoulliMeasure true false (θ (flipCoord v i) j))).toReal
        ≤ (n : ℝ) * (64 / 3 * δ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_i (le_of_lt hn_pos)
      _ = 1 / 3 := by
            rw [hδ_sq]
            field_simp
      _ ≤ 1 / 2 := by norm_num
  have hassouad := assouad_hypercube_kl P L θ ψ hψ (sq_nonneg δ) hham hfin hkl
  have hsqrt : Real.sqrt ((1 / 2 : ℝ) / 2) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) / 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hconst : (d : ℝ) * δ ^ 2 / 2 * (1 - Real.sqrt ((1 / 2 : ℝ) / 2)) =
      (d : ℝ) / (256 * (n : ℝ)) := by
    rw [hsqrt, hδ_sq]
    ring
  rwa [hconst] at hassouad

end Applications

end PaperLib.Statistics.MinimaxBounds
