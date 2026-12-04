module

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import PaperLib.Probability.Distributions.ChenStein.Approximation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Non-Uniform Birthday Collisions, Schur-Convexity, and Chen–Stein Poisson Bounds

This module develops the non-uniform (weighted) birthday problem for `k` independent draws from
`Fin n` with bin probabilities `θ : Fin n → ℝ`:

1. **Weighted product sampling and exact collision identities**: defines the tuple probability
   mass `PaperLib.ProbabilityTheory.weightedTuplePMF`, the product measure
   `PaperLib.ProbabilityTheory.weightedTupleMeasure`, the elementary symmetric function
   `PaperLib.ProbabilityTheory.elemSymmReal` (bridged to `MvPolynomial.esymm`), and the weighted
   collision probability `PaperLib.ProbabilityTheory.weightedCollisionProb`. Establishes the exact
   formula `weightedCollisionProb θ k = 1 - k! * elemSymmReal k θ`, its measure-theoretic
   realization `(weightedTupleMeasure θ k).real {τ | ¬ Function.Injective τ} =`
   `weightedCollisionProb θ k`, and the pairwise union bound
   `weightedCollisionProb θ k ≤ Nat.choose k 2 * ∑ i, θ i ^ 2`.
2. **Schur-concavity and Schur-convexity**: proves monotonicity of `elemSymmReal k` under a single
   antitone Robin Hood transfer (`TauCeti.IsAntitoneRobinHoodStep`) on nonnegative tuples, then
   deduces via `TauCeti.exists_antitone_robinHood_chain_of_majorizedBy` that `elemSymmReal k` is
   Schur-concave on nonnegative vectors, `weightedCollisionProb · k` is Schur-convex on finite
   probability distributions, and the uniform distribution minimizes the collision probability.
3. **Quantitative Chen–Stein / Arratia–Goldstein–Gordon approximation**: defines the maximum bin
   weight `PaperLib.ProbabilityTheory.maxWeight` and applies
   `PaperLib.ProbabilityTheory.tvDist_map_sum_indicator_poissonMeasure_le` to pairwise collision
   indicators to prove the explicit non-asymptotic Poisson error bound
   `PaperLib.ProbabilityTheory.abs_weightedCollisionProb_sub_poisson_le`.
4. **Asymptotic non-uniform birthday Poisson limit**: deduces
   `PaperLib.ProbabilityTheory.tendsto_weightedCollisionProb_poisson` under convergence of the
   expected pair-collision rate and vanishing `k m * maxWeight (θ m)` (or zero limiting rate).
5. **Concrete witnesses**: exhibits strict Schur-convexity on `Fin 2` and sharpness of the
   vanishing-maximum-weight condition in the asymptotic Poisson limit.

## Main declarations

- `PaperLib.ProbabilityTheory.weightedTuplePMF`,
  `PaperLib.ProbabilityTheory.weightedTupleMeasure`,
  `PaperLib.ProbabilityTheory.elemSymmReal`,
  `PaperLib.ProbabilityTheory.weightedCollisionProb`,
  `PaperLib.ProbabilityTheory.maxWeight`
- `PaperLib.ProbabilityTheory.sum_weightedTuplePMF_eq_one`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_weightedTupleMeasure`,
  `PaperLib.ProbabilityTheory.weightedTupleMeasure_singleton`,
  `PaperLib.ProbabilityTheory.elemSymmReal_eq_mvPolynomial_esymm`,
  `PaperLib.ProbabilityTheory.sum_injective_weightedTuplePMF_eq_factorial_mul_elemSymmReal`,
  `PaperLib.ProbabilityTheory.weightedCollisionProb_eq_one_sub_factorial_mul_elemSymmReal`,
  `PaperLib.ProbabilityTheory.weightedTupleMeasure_not_injective_toReal`,
  `PaperLib.ProbabilityTheory.weightedCollisionProb_nonneg`,
  `PaperLib.ProbabilityTheory.weightedCollisionProb_le_choose_two_mul_sum_sq`
- `PaperLib.ProbabilityTheory.elemSymmReal_robinHood_ge`,
  `PaperLib.ProbabilityTheory.elemSymmReal_le_of_majorizedBy`,
  `PaperLib.ProbabilityTheory.weightedCollisionProb_le_of_majorizedBy`,
  `PaperLib.ProbabilityTheory.weightedCollisionProb_uniform_le`
- `PaperLib.ProbabilityTheory.le_maxWeight`,
  `PaperLib.ProbabilityTheory.maxWeight_nonneg`,
  `PaperLib.ProbabilityTheory.maxWeight_le_iff`,
  `PaperLib.ProbabilityTheory.sum_pow_three_le_maxWeight_mul_sum_sq`,
  `PaperLib.ProbabilityTheory.abs_weightedCollisionProb_sub_poisson_le`,
  `PaperLib.ProbabilityTheory.abs_weightedCollisionProb_sub_poisson_le_four_mul`
- `PaperLib.ProbabilityTheory.tendsto_weightedCollisionProb_poisson`
- `PaperLib.ProbabilityTheory.exists_strict_schur_convex_weightedCollisionProb_fin2`,
  `PaperLib.ProbabilityTheory.exists_nonUniform_birthday_poisson_limit_failure`
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Weighted Product Sampling and Elementary Symmetric Functions -/

section WeightedSampling

/-- The product weight `∏ j, θ (τ j)` of a length-`k` sample tuple `τ : Fin k → Fin n`
under bin weights `θ : Fin n → ℝ`. -/
@[expose]
def weightedTuplePMF {n : ℕ} (θ : Fin n → ℝ) (k : ℕ) (τ : Fin k → Fin n) : ℝ :=
  ∏ j : Fin k, θ (τ j)

theorem weightedTuplePMF_def {n : ℕ} (θ : Fin n → ℝ) (k : ℕ) :
    weightedTuplePMF θ k = fun τ ↦ ∏ j : Fin k, θ (τ j) :=
  rfl

@[simp, grind =]
theorem weightedTuplePMF_apply {n : ℕ} (θ : Fin n → ℝ) (k : ℕ) (τ : Fin k → Fin n) :
    weightedTuplePMF θ k τ = ∏ j : Fin k, θ (τ j) :=
  rfl

/-- Every tuple weight is nonnegative when all bin weights are nonnegative. -/
theorem weightedTuplePMF_nonneg {n : ℕ} {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i) (k : ℕ)
    (τ : Fin k → Fin n) : 0 ≤ weightedTuplePMF θ k τ :=
  Finset.prod_nonneg fun j _ ↦ hθ (τ j)

/-- Every tuple weight is strictly positive when all bin weights are strictly positive. -/
theorem weightedTuplePMF_pos {n : ℕ} {θ : Fin n → ℝ} (hθ : ∀ i, 0 < θ i) (k : ℕ)
    (τ : Fin k → Fin n) : 0 < weightedTuplePMF θ k τ :=
  Finset.prod_pos fun j _ ↦ hθ (τ j)

/-- The product weights over all length-`k` tuples sum to `1` whenever `θ` is a probability
distribution on `Fin n`. -/
theorem sum_weightedTuplePMF_eq_one {n : ℕ} {θ : Fin n → ℝ} (hθ : IsProbDist θ) (k : ℕ) :
    ∑ τ : Fin k → Fin n, weightedTuplePMF θ k τ = 1 := by
  simp_rw [weightedTuplePMF_apply]
  rw [← Fintype.prod_sum]
  simp [hθ.sum_eq_one]

/-- The `k`-fold product measure on `Fin k → Fin n` with marginal bin weights `θ : Fin n → ℝ`. -/
@[expose]
noncomputable def weightedTupleMeasure {n : ℕ} (θ : Fin n → ℝ) (k : ℕ) :
    Measure (Fin k → Fin n) :=
  Measure.pi fun _ : Fin k ↦ ∑ i : Fin n, ENNReal.ofReal (θ i) • Measure.dirac i

theorem weightedTupleMeasure_def {n : ℕ} (θ : Fin n → ℝ) (k : ℕ) :
    weightedTupleMeasure θ k =
      Measure.pi fun _ : Fin k ↦ ∑ i : Fin n, ENNReal.ofReal (θ i) • Measure.dirac i :=
  rfl

private lemma weightedMarginal_apply_singleton {n : ℕ} (θ : Fin n → ℝ) (x : Fin n) :
    (∑ i : Fin n, ENNReal.ofReal (θ i) • Measure.dirac i) {x} = ENNReal.ofReal (θ x) := by
  rw [sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton x),
    Set.indicator_singleton, Pi.one_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma isFiniteMeasure_weightedMarginal {n : ℕ} (θ : Fin n → ℝ) :
    IsFiniteMeasure (∑ i : Fin n, ENNReal.ofReal (θ i) • Measure.dirac i) := by
  refine ⟨?_⟩
  rw [sum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.ofReal_lt_top

private lemma isProbabilityMeasure_weightedMarginal {n : ℕ} {θ : Fin n → ℝ} (hθ : IsProbDist θ) :
    IsProbabilityMeasure (∑ i : Fin n, ENNReal.ofReal (θ i) • Measure.dirac i) := by
  refine ⟨?_⟩
  rw [sum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact hθ.sum_ofReal

/-- When `θ` is a probability distribution on `Fin n`, `weightedTupleMeasure θ k` is a probability
measure on `Fin k → Fin n`. -/
theorem isProbabilityMeasure_weightedTupleMeasure {n : ℕ} {θ : Fin n → ℝ} (hθ : IsProbDist θ)
    (k : ℕ) : IsProbabilityMeasure (weightedTupleMeasure θ k) := by
  have := isProbabilityMeasure_weightedMarginal hθ
  rw [weightedTupleMeasure_def]
  infer_instance

/-- For nonnegative bin weights `θ`, the mass of a singleton `{τ}` under `weightedTupleMeasure θ k`
equals `ENNReal.ofReal (weightedTuplePMF θ k τ)`. -/
theorem weightedTupleMeasure_singleton {n : ℕ} {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i) (k : ℕ)
    (τ : Fin k → Fin n) :
    weightedTupleMeasure θ k {τ} = ENNReal.ofReal (weightedTuplePMF θ k τ) := by
  have := isFiniteMeasure_weightedMarginal θ
  rw [weightedTupleMeasure_def, Measure.pi_singleton]
  simp_rw [weightedMarginal_apply_singleton]
  rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hθ (τ j), weightedTuplePMF_apply]

/-- For nonnegative bin weights `θ`, the real mass of a finite set `S : Finset (Fin k → Fin n)`
under `weightedTupleMeasure θ k` is `∑ τ ∈ S, weightedTuplePMF θ k τ`. -/
theorem weightedTupleMeasure_real_finset {n : ℕ} {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i) (k : ℕ)
    (S : Finset (Fin k → Fin n)) :
    (weightedTupleMeasure θ k).real (S : Set (Fin k → Fin n)) =
      ∑ τ ∈ S, weightedTuplePMF θ k τ := by
  have hS : (S : Set (Fin k → Fin n)) = ⋃ τ ∈ S, ({τ} : Set _) := by
    ext τ; simp
  rw [measureReal_def, hS, measure_biUnion_finset]
  · simp_rw [weightedTupleMeasure_singleton hθ]
    rw [← ENNReal.ofReal_sum_of_nonneg fun τ _ ↦ weightedTuplePMF_nonneg hθ k τ,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun τ _ ↦ weightedTuplePMF_nonneg hθ k τ)]
  · intro τ₁ _ τ₂ _ hne
    exact Set.disjoint_singleton.mpr hne
  · intro τ _
    exact measurableSet_singleton τ

/-- The `k`-th elementary symmetric function `e_k(x)` of a real tuple `x : Fin n → ℝ`. -/
@[expose]
def elemSymmReal {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ s ∈ Finset.powersetCard k Finset.univ, ∏ i ∈ s, x i

theorem elemSymmReal_def {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    elemSymmReal k x = ∑ s ∈ Finset.powersetCard k Finset.univ, ∏ i ∈ s, x i :=
  rfl

@[simp, grind =]
theorem elemSymmReal_zero {n : ℕ} (x : Fin n → ℝ) : elemSymmReal 0 x = 1 := by
  simp [elemSymmReal_def]

@[simp, grind =]
theorem elemSymmReal_one {n : ℕ} (x : Fin n → ℝ) : elemSymmReal 1 x = ∑ i, x i := by
  simp [elemSymmReal_def, Finset.powersetCard_one]

/-- `elemSymmReal k x` vanishes whenever `n < k`. -/
theorem elemSymmReal_eq_zero_of_lt {n k : ℕ} (hk : n < k) (x : Fin n → ℝ) :
    elemSymmReal k x = 0 := by
  rw [elemSymmReal_def, Finset.powersetCard_eq_empty.mpr (by simpa using hk), Finset.sum_empty]

/-- `elemSymmReal k x` is nonnegative whenever every coordinate of `x` is nonnegative. -/
theorem elemSymmReal_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (k : ℕ) :
    0 ≤ elemSymmReal k x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ hx i

/-- `elemSymmReal k` is invariant under coordinate permutations. -/
theorem elemSymmReal_comp_perm {n : ℕ} (k : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    elemSymmReal k (x ∘ σ) = elemSymmReal k x := by
  rw [elemSymmReal_def, elemSymmReal_def]
  refine Finset.sum_bij (fun s _ ↦ s.map σ.toEmbedding) (fun s hs ↦ ?_)
    (fun _ _ _ _ h ↦ Finset.map_injective σ.toEmbedding h) (fun t ht ↦ ?_)
    (fun s _ ↦ by rw [Finset.prod_map]; rfl)
  · rw [Finset.mem_powersetCard] at hs ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hs.2]⟩
  · refine ⟨t.map σ.symm.toEmbedding, ?_, by ext i; simp⟩
    rw [Finset.mem_powersetCard] at ht ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, ht.2]⟩

/-- Bridge from `elemSymmReal` to Mathlib's multivariate elementary symmetric polynomial
`MvPolynomial.esymm`. -/
theorem elemSymmReal_eq_mvPolynomial_esymm {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    elemSymmReal k x = MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) ℝ k) := by
  rw [elemSymmReal_def, MvPolynomial.esymm, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

/-- The weighted birthday collision probability for `k` independent draws from `Fin n` with bin
weights `θ : Fin n → ℝ`, defined as `1` minus the total weight of injective `k`-tuples. -/
@[expose]
def weightedCollisionProb {n : ℕ} (θ : Fin n → ℝ) (k : ℕ) : ℝ :=
  1 - ∑ τ : Fin k → Fin n, if Function.Injective τ then weightedTuplePMF θ k τ else 0

theorem weightedCollisionProb_def {n : ℕ} (θ : Fin n → ℝ) (k : ℕ) :
    weightedCollisionProb θ k =
      1 - ∑ τ : Fin k → Fin n, if Function.Injective τ then weightedTuplePMF θ k τ else 0 :=
  rfl

private lemma card_injective_image_eq {n k : ℕ} {s : Finset (Fin n)} (hs : s.card = k) :
    (Finset.univ.filter fun τ : Fin k → Fin n ↦
      Function.Injective τ ∧ Finset.univ.image τ = s).card = k.factorial := by
  classical
  let F := Finset.univ.filter fun τ : Fin k → Fin n ↦
    Function.Injective τ ∧ Finset.univ.image τ = s
  let toEquiv : ∀ τ ∈ F, Fin k ≃ s := fun τ hτ ↦
    let hmem := (Finset.mem_filter.mp hτ).2
    let f : Fin k → s := fun j ↦
      ⟨τ j, hmem.2 ▸ Finset.mem_image_of_mem τ (Finset.mem_univ j)⟩
    Equiv.ofBijective f
      ⟨fun a b hab ↦ hmem.1 (congrArg Subtype.val hab), fun ⟨y, hy⟩ ↦ by
        rw [← hmem.2, Finset.mem_image] at hy
        obtain ⟨j, _, hj⟩ := hy
        exact ⟨j, Subtype.ext hj⟩⟩
  have heq : F.card = Fintype.card (Fin k ≃ s) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij toEquiv (fun _ _ ↦ Finset.mem_univ _)
      (fun τ₁ hτ₁ τ₂ hτ₂ h ↦ funext fun j ↦
        congrArg Subtype.val (Equiv.congr_fun h j))
      (fun e _ ↦ ⟨fun j ↦ (e j).val, ?_, ?_⟩)
    · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun a b hab ↦ e.injective (Subtype.ext hab), ?_⟩
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
    · ext j; rfl
  rw [heq]
  have e_s : s ≃ Fin k := Fintype.equivFinOfCardEq (by simp [hs])
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k)) e_s), Fintype.card_perm,
    Fintype.card_fin]

/-- Exact combinatorial identity: the sum of product weights over all injective `k`-tuples equals
`k! * e_k(θ)`. -/
theorem sum_injective_weightedTuplePMF_eq_factorial_mul_elemSymmReal {n : ℕ} (θ : Fin n → ℝ)
    (k : ℕ) :
    (∑ τ : Fin k → Fin n, if Function.Injective τ then weightedTuplePMF θ k τ else 0) =
      (k.factorial : ℝ) * elemSymmReal k θ := by
  classical
  rw [← Finset.sum_filter, elemSymmReal_def, Finset.mul_sum]
  have hmaps : ∀ τ ∈ Finset.univ.filter (fun τ : Fin k → Fin n ↦ Function.Injective τ),
      Finset.univ.image τ ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    intro τ hτ
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hτ).2, Finset.card_fin]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hscard : s.card = k := (Finset.mem_powersetCard.mp hs).2
  have hconst : ∀ τ ∈ (Finset.univ.filter fun τ : Fin k → Fin n ↦ Function.Injective τ).filter
      (fun τ ↦ Finset.univ.image τ = s), weightedTuplePMF θ k τ = ∏ i ∈ s, θ i := by
    intro τ hτ
    rw [Finset.mem_filter, Finset.mem_filter] at hτ
    rw [weightedTuplePMF_apply, ← hτ.2, Finset.prod_image fun a _ b _ h ↦ hτ.1.2 h]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
  congr 1
  exact_mod_cast card_injective_image_eq hscard

/-- Exact formula expressing the weighted birthday collision probability in terms of `elemSymmReal`:
`weightedCollisionProb θ k = 1 - k! * e_k(θ)`. -/
theorem weightedCollisionProb_eq_one_sub_factorial_mul_elemSymmReal {n : ℕ} (θ : Fin n → ℝ)
    (k : ℕ) :
    weightedCollisionProb θ k = 1 - (k.factorial : ℝ) * elemSymmReal k θ := by
  rw [weightedCollisionProb_def, sum_injective_weightedTuplePMF_eq_factorial_mul_elemSymmReal]

@[simp, grind =]
theorem weightedCollisionProb_zero {n : ℕ} (θ : Fin n → ℝ) : weightedCollisionProb θ 0 = 0 := by
  rw [weightedCollisionProb_eq_one_sub_factorial_mul_elemSymmReal]
  simp

/-- For a single draw under a probability distribution `θ`, the collision probability is `0`. -/
theorem weightedCollisionProb_one {n : ℕ} {θ : Fin n → ℝ} (hθ : IsProbDist θ) :
    weightedCollisionProb θ 1 = 0 := by
  rw [weightedCollisionProb_eq_one_sub_factorial_mul_elemSymmReal, elemSymmReal_one, hθ.sum_eq_one]
  norm_num

/-- Measure-theoretic realization: under `weightedTupleMeasure θ k` (for `IsProbDist θ`), the
probability of a non-injective tuple equals `weightedCollisionProb θ k`. -/
theorem weightedTupleMeasure_not_injective_toReal {n : ℕ} {θ : Fin n → ℝ} (hθ : IsProbDist θ)
    (k : ℕ) :
    (weightedTupleMeasure θ k).real {τ | ¬ Function.Injective τ} = weightedCollisionProb θ k := by
  classical
  have := isProbabilityMeasure_weightedTupleMeasure hθ k
  let S : Finset (Fin k → Fin n) := Finset.univ.filter fun τ ↦ Function.Injective τ
  have hS : {τ : Fin k → Fin n | Function.Injective τ} = (S : Set _) := by
    ext τ; simp [S]
  have hcompl : {τ : Fin k → Fin n | ¬ Function.Injective τ} =
      ({τ : Fin k → Fin n | Function.Injective τ})ᶜ := rfl
  rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet, hS,
    weightedTupleMeasure_real_finset hθ.nonneg, weightedCollisionProb_def, Finset.sum_filter]

/-- For any finite probability distribution `θ`, `0 ≤ weightedCollisionProb θ k`. -/
theorem weightedCollisionProb_nonneg {n : ℕ} {θ : Fin n → ℝ} (hθ : IsProbDist θ) (k : ℕ) :
    0 ≤ weightedCollisionProb θ k := by
  rw [← weightedTupleMeasure_not_injective_toReal hθ k]
  exact measureReal_nonneg

/-- For any finite probability distribution `θ`, `weightedCollisionProb θ k ≤ 1`. -/
theorem weightedCollisionProb_le_one {n : ℕ} {θ : Fin n → ℝ} (hθ : IsProbDist θ) (k : ℕ) :
    weightedCollisionProb θ k ≤ 1 := by
  rw [weightedCollisionProb_eq_one_sub_factorial_mul_elemSymmReal]
  have hnn : 0 ≤ (k.factorial : ℝ) * elemSymmReal k θ :=
    mul_nonneg (Nat.cast_nonneg _) (elemSymmReal_nonneg hθ.nonneg k)
  linarith

private lemma weightedTupleMeasure_real_all_eq {n k : ℕ} {θ : Fin n → ℝ} (hθ : IsProbDist θ)
    {S : Finset (Fin k)} (hS : S.Nonempty) :
    (weightedTupleMeasure θ k).real {τ | ∃ i : Fin n, ∀ j ∈ S, τ j = i} =
      ∑ i : Fin n, θ i ^ S.card := by
  have := isProbabilityMeasure_weightedMarginal hθ
  have := isProbabilityMeasure_weightedTupleMeasure hθ k
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n))
      (fun i : Fin n ↦ {τ : Fin k → Fin n | ∀ j ∈ S, τ j = i}) := by
    intro i₁ _ i₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro τ h₁ h₂
    obtain ⟨j₀, hj₀⟩ := hS
    exact hne ((h₁ j₀ hj₀).symm.trans (h₂ j₀ hj₀))
  have hunion : {τ : Fin k → Fin n | ∃ i : Fin n, ∀ j ∈ S, τ j = i} =
      ⋃ i ∈ (Finset.univ : Finset (Fin n)), {τ | ∀ j ∈ S, τ j = i} := by
    ext τ; simp
  rw [hunion, measureReal_biUnion_finset hdisj (fun i _ ↦ (Set.toFinite _).measurableSet)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi : {τ : Fin k → Fin n | ∀ j ∈ S, τ j = i} = (S : Set (Fin k)).pi (fun _ ↦ {i}) := by
    ext τ; simp [Set.mem_pi]
  rw [measureReal_def, hpi, weightedTupleMeasure_def, Measure.pi_pi_finset]
  simp_rw [weightedMarginal_apply_singleton]
  rw [Finset.prod_const, ← ENNReal.ofReal_pow (hθ.nonneg i),
    ENNReal.toReal_ofReal (pow_nonneg (hθ.nonneg i) S.card)]

private lemma weightedTupleMeasure_real_pair_eq {n k : ℕ} {θ : Fin n → ℝ} (hθ : IsProbDist θ)
    {a b : Fin k} (hab : a ≠ b) :
    (weightedTupleMeasure θ k).real {τ | τ a = τ b} = ∑ i : Fin n, θ i ^ 2 := by
  have hset : {τ : Fin k → Fin n | τ a = τ b} =
      {τ : Fin k → Fin n | ∃ i : Fin n, ∀ j ∈ ({a, b} : Finset (Fin k)), τ j = i} := by
    ext τ
    simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ ⟨τ a, fun j hj ↦ by rcases hj with rfl | rfl <;> [rfl; exact h.symm]⟩,
      fun ⟨i, hi⟩ ↦ (hi a (Or.inl rfl)).trans (hi b (Or.inr rfl)).symm⟩
  rw [hset, weightedTupleMeasure_real_all_eq hθ (Finset.insert_nonempty _ _), Finset.card_pair hab]

private lemma pairSet_injective {k : ℕ} :
    Function.Injective
      (fun p : {p : Fin k × Fin k // p.1 < p.2} ↦ ({p.1.1, p.1.2} : Finset (Fin k))) := by
  rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ h
  dsimp only at h
  have ha : a ∈ ({c, d} : Finset (Fin k)) := h ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset (Fin k)) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hc : c ∈ ({a, b} : Finset (Fin k)) := h.symm ▸ Finset.mem_insert_self c {d}
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  have hac : a = c := by
    rcases ha with rfl | rfl
    · rfl
    · rcases hc with rfl | rfl
      · exact absurd hcd (lt_irrefl _)
      · exact absurd (hcd.trans hab) (lt_irrefl _)
  subst hac
  have hbd : b = d := by
    rcases hb with rfl | rfl
    · exact absurd hab (lt_irrefl _)
    · rfl
  subst hbd
  rfl

private lemma image_pairSet_univ (k : ℕ) :
    Finset.univ.image (fun p : {p : Fin k × Fin k // p.1 < p.2} ↦ ({p.1.1, p.1.2} : Finset _)) =
      Finset.powersetCard 2 (Finset.univ : Finset (Fin k)) := by
  ext s
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_powersetCard,
    Finset.subset_univ]
  constructor
  · rintro ⟨⟨⟨a, b⟩, hab⟩, rfl⟩
    exact Finset.card_pair hab.ne
  · intro hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨⟨(a, b), hlt⟩, rfl⟩
    · exact ⟨⟨(b, a), hgt⟩, Finset.pair_comm b a⟩

private lemma card_orderedPairs (k : ℕ) :
    Fintype.card {p : Fin k × Fin k // p.1 < p.2} = Nat.choose k 2 := by
  rw [← Finset.card_univ, ← Finset.card_image_of_injective Finset.univ pairSet_injective,
    image_pairSet_univ, Finset.card_powersetCard, Finset.card_fin]

/-- For two draws under a probability distribution `θ`, the collision probability equals
`∑ i, θ i ^ 2`. -/
theorem weightedCollisionProb_two {n : ℕ} {θ : Fin n → ℝ} (hθ : IsProbDist θ) :
    weightedCollisionProb θ 2 = ∑ i, θ i ^ 2 := by
  rw [← weightedTupleMeasure_not_injective_toReal hθ 2]
  have heq : {τ : Fin 2 → Fin n | ¬ Function.Injective τ} = {τ : Fin 2 → Fin n | τ 0 = τ 1} := by
    ext τ
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hni
      by_contra hne
      refine hni fun a b hab ↦ ?_
      fin_cases a <;> fin_cases b <;> simp_all
    · intro h01 hinj
      exact absurd (hinj h01) (by decide)
  rw [heq, weightedTupleMeasure_real_pair_eq hθ (by decide)]

/-- Pairwise union bound for the weighted birthday collision probability:
`weightedCollisionProb θ k ≤ Nat.choose k 2 * ∑ i, θ i ^ 2`. -/
theorem weightedCollisionProb_le_choose_two_mul_sum_sq {n : ℕ} {θ : Fin n → ℝ}
    (hθ : IsProbDist θ) (k : ℕ) :
    weightedCollisionProb θ k ≤ (Nat.choose k 2 : ℝ) * ∑ i, θ i ^ 2 := by
  have := isProbabilityMeasure_weightedTupleMeasure hθ k
  rw [← weightedTupleMeasure_not_injective_toReal hθ k]
  let ι := {p : Fin k × Fin k // p.1 < p.2}
  have hunion : {τ : Fin k → Fin n | ¬ Function.Injective τ} =
      ⋃ p ∈ (Finset.univ : Finset ι), {τ | τ p.1.1 = τ p.1.2} := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
    constructor
    · intro hni
      rw [Function.Injective] at hni
      push Not at hni
      obtain ⟨a, b, hab, hne⟩ := hni
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨⟨(a, b), hlt⟩, hab⟩
      · exact ⟨⟨(b, a), hgt⟩, hab.symm⟩
    · rintro ⟨⟨⟨a, b⟩, hab⟩, heq⟩ hinj
      exact hab.ne (hinj heq)
  rw [hunion]
  refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  have hpair : ∀ p : ι, (weightedTupleMeasure θ k).real {τ | τ p.1.1 = τ p.1.2} = ∑ i, θ i ^ 2 :=
    fun p ↦ weightedTupleMeasure_real_pair_eq hθ p.2.ne
  simp_rw [hpair, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact congrArg (· * _) (by dsimp only [ι]; exact_mod_cast card_orderedPairs k)

end WeightedSampling

/-! ### 2. Schur-Concavity of `elemSymmReal` and Schur-Convexity of `weightedCollisionProb` -/

section SchurConvexity

private def elemSymmOn {n : ℕ} (S : Finset (Fin n)) (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ s ∈ S.powersetCard k, ∏ i ∈ s, x i

private lemma elemSymmOn_insert_succ {n : ℕ} {S : Finset (Fin n)} {a : Fin n} (ha : a ∉ S)
    (k : ℕ) (x : Fin n → ℝ) :
    elemSymmOn (insert a S) (k + 1) x = elemSymmOn S (k + 1) x + x a * elemSymmOn S k x := by
  rw [elemSymmOn, elemSymmOn, elemSymmOn, Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hat : a ∉ t := fun hmem ↦ ha ((Finset.mem_powersetCard.mp ht).1 hmem)
      rw [Finset.prod_insert hat]
    · intro t₁ ht₁ t₂ ht₂ h
      have h1 : a ∉ t₁ := fun hmem ↦ ha ((Finset.mem_powersetCard.mp ht₁).1 hmem)
      have h2 : a ∉ t₂ := fun hmem ↦ ha ((Finset.mem_powersetCard.mp ht₂).1 hmem)
      have := congrArg (fun u ↦ u.erase a) h
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  · rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rw [Finset.mem_image] at ht₂
    obtain ⟨u, _, rfl⟩ := ht₂
    exact ha ((Finset.mem_powersetCard.mp ht₁).1 (Finset.mem_insert_self a u))

private lemma elemSymmReal_decomp_two {n : ℕ} {a b : Fin n} (hab : a ≠ b) (m : ℕ)
    (x : Fin n → ℝ) :
    let S : Finset (Fin n) := (Finset.univ.erase a).erase b
    elemSymmReal (m + 2) x =
      elemSymmOn S (m + 2) x + (x a + x b) * elemSymmOn S (m + 1) x +
        (x a * x b) * elemSymmOn S m x := by
  intro S
  have hbS : b ∉ S := by simp [S]
  have ha_ins : a ∉ insert b S := by simp [S, hab]
  have huniv : insert a (insert b S) = Finset.univ := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_univ, iff_true, S, Finset.mem_erase, and_true]
    tauto
  have h0 : elemSymmReal (m + 2) x = elemSymmOn (insert a (insert b S)) (m + 2) x := by
    rw [huniv, elemSymmReal_def, elemSymmOn]
  rw [h0, elemSymmOn_insert_succ ha_ins (m + 1), elemSymmOn_insert_succ hbS (m + 1),
    elemSymmOn_insert_succ hbS m]
  ring

/-- A single antitone Robin Hood transfer on a nonnegative vector does not decrease
`elemSymmReal k`. -/
theorem elemSymmReal_robinHood_ge {n : ℕ} {u v : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hstep : TauCeti.IsAntitoneRobinHoodStep u v) (k : ℕ) :
    elemSymmReal k u ≤ elemSymmReal k v := by
  rcases TauCeti.isAntitoneRobinHoodStep_iff.mp hstep with ⟨_, _, a, b, δ, hab, hδ, hδ', rfl⟩
  cases k with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp [TauCeti.sum_robinHood]
    | succ m =>
      let S : Finset (Fin n) := (Finset.univ.erase a).erase b
      have hS_eq : ∀ r, elemSymmOn S r (TauCeti.robinHood u a b δ) = elemSymmOn S r u := by
        intro r
        refine Finset.sum_congr rfl fun t ht ↦ Finset.prod_congr rfl fun i hi ↦ ?_
        have hiS := (Finset.mem_powersetCard.mp ht).1 hi
        have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hiS).2).1
        have hib : i ≠ b := (Finset.mem_erase.mp hiS).1
        exact TauCeti.robinHood_apply_of_ne u hia hib δ
      have hS_nn : 0 ≤ elemSymmOn S m u :=
        Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ hu i
      rw [elemSymmReal_decomp_two hab.ne m u, elemSymmReal_decomp_two hab.ne m _,
        hS_eq (m + 2), hS_eq (m + 1), hS_eq m, TauCeti.robinHood_apply_left u hab.ne δ,
        TauCeti.robinHood_apply_right u hab.ne δ]
      have hdiff : ((u a - δ) * (u b + δ) - u a * u b) * elemSymmOn S m u ≥ 0 := by
        have hquad : (u a - δ) * (u b + δ) - u a * u b = δ * (u a - u b - δ) := by ring
        rw [hquad]
        exact mul_nonneg (mul_nonneg hδ (sub_nonneg.mpr hδ')) hS_nn
      linarith

private lemma robinHood_nonneg_of_step {n : ℕ} {u v : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hstep : TauCeti.IsAntitoneRobinHoodStep u v) : ∀ i, 0 ≤ v i := by
  rcases TauCeti.isAntitoneRobinHoodStep_iff.mp hstep with ⟨_, _, a, b, δ, hab, hδ, hδ', rfl⟩
  intro i
  rcases eq_or_ne i a with rfl | hia
  · rw [TauCeti.robinHood_apply_left u hab.ne δ]
    linarith [hu b]
  · rcases eq_or_ne i b with rfl | hib
    · rw [TauCeti.robinHood_apply_right u hab.ne δ]
      linarith [hu i]
    · rw [TauCeti.robinHood_apply_of_ne u hia hib δ]
      exact hu i

/-- **Schur-concavity of elementary symmetric functions on nonnegative tuples:** if `y` has
nonnegative coordinates and `x ≺ y` (which implies `0 ≤ x i` for all `i`), then
`elemSymmReal k y ≤ elemSymmReal k x`. -/
theorem elemSymmReal_le_of_majorizedBy {n : ℕ} {x y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i)
    (hxy : TauCeti.MajorizedBy x y) (k : ℕ) :
    elemSymmReal k y ≤ elemSymmReal k x := by
  obtain ⟨σx, hσx⟩ := TauCeti.exists_perm_decSort x
  obtain ⟨σy, hσy⟩ := TauCeti.exists_perm_decSort y
  have hmaj' : TauCeti.MajorizedBy (TauCeti.decSort x) (TauCeti.decSort y) := by
    rw [hσx, hσy]
    exact (hxy.comp_perm_left σx).comp_perm_right σy
  obtain ⟨m, u, _, _, hu0, hulast, _, hustep⟩ :=
    TauCeti.exists_antitone_robinHood_chain_of_majorizedBy (TauCeti.decSort_antitone x)
      (TauCeti.decSort_antitone y) hmaj'
  have hy_nn : ∀ i, 0 ≤ TauCeti.decSort y i := fun i ↦ by rw [hσy]; exact hy (σy i)
  have hchain : ∀ t (ht : t ≤ m),
      (∀ i, 0 ≤ u ⟨t, Nat.lt_succ_of_le ht⟩ i) ∧
        elemSymmReal k (TauCeti.decSort y) ≤ elemSymmReal k (u ⟨t, Nat.lt_succ_of_le ht⟩) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hz : (⟨0, Nat.lt_succ_of_le (Nat.zero_le m)⟩ : Fin (m + 1)) = 0 := rfl
      rw [hz, hu0]
      exact ⟨hy_nn, le_rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨hnn_t, hle_t⟩ := ih (Nat.le_of_succ_le ht)
      let idx : Fin m := ⟨t, ht⟩
      have hst : TauCeti.IsAntitoneRobinHoodStep (u idx.castSucc) (u idx.succ) := hustep idx
      refine ⟨robinHood_nonneg_of_step hnn_t hst,
        hle_t.trans (elemSymmReal_robinHood_ge hnn_t hst k)⟩
  have hlast := (hchain m le_rfl).2
  have hfl : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [hfl, hulast, hσx, hσy, elemSymmReal_comp_perm, elemSymmReal_comp_perm] at hlast
  exact hlast

/-- **Schur-convexity of the weighted birthday collision probability:** if `x` and `y` are finite
probability distributions with `x ≺ y`, then
`weightedCollisionProb x k ≤ weightedCollisionProb y k`. -/
theorem weightedCollisionProb_le_of_majorizedBy {n : ℕ} {x y : Fin n → ℝ}
    (hy : IsProbDist y) (hxy : TauCeti.MajorizedBy x y) (k : ℕ) :
    weightedCollisionProb x k ≤ weightedCollisionProb y k := by
  rw [weightedCollisionProb_eq_one_sub_factorial_mul_elemSymmReal,
    weightedCollisionProb_eq_one_sub_factorial_mul_elemSymmReal]
  have he := elemSymmReal_le_of_majorizedBy hy.nonneg hxy k
  have hfac : 0 ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma isProbDist_uniform {n : ℕ} (hn : 0 < n) :
    IsProbDist (fun _ : Fin n ↦ (n : ℝ)⁻¹) := by
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ by positivity, ?_⟩
  simp [ne_of_gt (Nat.cast_pos.mpr hn)]

private lemma majorizedBy_uniform_of_isProbDist {n : ℕ} (hn : 0 < n) {θ : Fin n → ℝ}
    (hθ : IsProbDist θ) :
    TauCeti.MajorizedBy (fun _ : Fin n ↦ (n : ℝ)⁻¹) θ := by
  let u : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
  have hu_anti : Antitone u := fun _ _ _ ↦ le_rfl
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun m ↦ ?_,
    (isProbDist_uniform hn).sum_eq_one.trans hθ.sum_eq_one.symm⟩
  rw [TauCeti.decSort_eq_self_of_antitone hu_anti, ← TauCeti.prefixSum_min m u,
    ← TauCeti.prefixSum_min m (TauCeti.decSort θ)]
  set r := min m n
  have hr_le : r ≤ n := min_le_right m n
  have hfilt_card : (Finset.univ.filter fun i : Fin n ↦ i.val < r).card = r := by
    have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < r) =
        Finset.univ.map (Fin.castLEEmb hr_le) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, Finset.card_map, Finset.card_fin]
  have hps_u : TauCeti.prefixSum r u = (r : ℝ) * (n : ℝ)⁻¹ := by
    rw [TauCeti.prefixSum_def]; simp [u, hfilt_card]
  rw [hps_u]
  set d := TauCeti.decSort θ
  have hd_anti : Antitone d := TauCeti.decSort_antitone θ
  have hd_sum : ∑ i : Fin n, d i = 1 := by simpa [d] using hθ.sum_eq_one
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · simp [hr0]
  · rcases hr_le.eq_or_lt with hr_eq | hrlt
    · rw [hr_eq, TauCeti.prefixSum_of_le le_rfl, hd_sum,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]
    · set c := d ⟨r, hrlt⟩
      have hhead : (r : ℝ) * c ≤ TauCeti.prefixSum r d := by
        rw [TauCeti.prefixSum_def]
        have hle := Finset.card_nsmul_le_sum (Finset.univ.filter fun i : Fin n ↦ i.val < r) d c
          fun i hi ↦ hd_anti (Fin.le_def.mpr (le_of_lt (Finset.mem_filter.mp hi).2))
        simpa [hfilt_card, nsmul_eq_mul] using hle
      have htail_card : (Finset.univ.filter fun i : Fin n ↦ ¬ i.val < r).card = n - r := by
        have hcompl : (Finset.univ.filter fun i : Fin n ↦ ¬ i.val < r) =
            (Finset.univ.filter fun i : Fin n ↦ i.val < r)ᶜ := by ext i; simp
        rw [hcompl, Finset.card_compl, hfilt_card, Fintype.card_fin]
      have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < r), d i ≤
          ((n - r : ℕ) : ℝ) * c := by
        have hle := Finset.sum_le_card_nsmul (Finset.univ.filter fun i : Fin n ↦ ¬ i.val < r) d c
          fun i hi ↦ hd_anti (Fin.le_def.mpr (not_lt.mp (Finset.mem_filter.mp hi).2))
        rw [htail_card, nsmul_eq_mul] at hle
        exact hle
      have hsplit : TauCeti.prefixSum r d +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < r), d i = 1 := by
        rw [TauCeti.prefixSum_def, Finset.sum_filter_add_sum_filter_not, hd_sum]
      rw [mul_inv_le_iff₀ (Nat.cast_pos.mpr hn)]
      have hcast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hr_le
      rw [hcast] at htail
      nlinarith

/-- **Minimality of the uniform distribution:** among all probability distributions `θ` on `Fin n`
(`0 < n`), the uniform distribution minimizes the weighted birthday collision probability. -/
theorem weightedCollisionProb_uniform_le {n : ℕ} (hn : 0 < n) {θ : Fin n → ℝ}
    (hθ : IsProbDist θ) (k : ℕ) :
    weightedCollisionProb (fun _ : Fin n ↦ (n : ℝ)⁻¹) k ≤ weightedCollisionProb θ k :=
  weightedCollisionProb_le_of_majorizedBy hθ (majorizedBy_uniform_of_isProbDist hn hθ) k

end SchurConvexity

/-! ### 3. Maximum Weight and Quantitative Chen–Stein Poisson Approximation -/

section ChenSteinBound

/-- The maximum nonnegative weight `max(0, max_i θ i)` of a finite weight vector `θ : Fin n → ℝ`. -/
@[expose]
def maxWeight {n : ℕ} (θ : Fin n → ℝ) : ℝ :=
  Finset.univ.fold max 0 θ

theorem maxWeight_def {n : ℕ} (θ : Fin n → ℝ) :
    maxWeight θ = Finset.univ.fold max 0 θ :=
  rfl

/-- `maxWeight θ` is always nonnegative. -/
theorem maxWeight_nonneg {n : ℕ} (θ : Fin n → ℝ) : 0 ≤ maxWeight θ :=
  ((Finset.fold_max_le (s := Finset.univ) (b := (0 : ℝ)) (f := θ) (c := maxWeight θ)).mp
    le_rfl).1

/-- Every coordinate `θ i` is bounded above by `maxWeight θ`. -/
theorem le_maxWeight {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) : θ i ≤ maxWeight θ :=
  ((Finset.fold_max_le (s := Finset.univ) (b := (0 : ℝ)) (f := θ) (c := maxWeight θ)).mp
    le_rfl).2 i (Finset.mem_univ i)

/-- For `0 ≤ M`, `maxWeight θ ≤ M` if and only if every coordinate `θ i` is at most `M`. -/
theorem maxWeight_le_iff {n : ℕ} {θ : Fin n → ℝ} {M : ℝ} (hM : 0 ≤ M) :
    maxWeight θ ≤ M ↔ ∀ i : Fin n, θ i ≤ M := by
  rw [maxWeight_def, Finset.fold_max_le]
  simp [hM]

/-- For any real weight vector `θ : Fin n → ℝ`, `∑ i, θ i ^ 3 ≤ maxWeight θ * ∑ i, θ i ^ 2`. -/
theorem sum_pow_three_le_maxWeight_mul_sum_sq {n : ℕ} (θ : Fin n → ℝ) :
    ∑ i, θ i ^ 3 ≤ maxWeight θ * ∑ i, θ i ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc θ i ^ 3 = θ i * θ i ^ 2 := by ring
    _ ≤ maxWeight θ * θ i ^ 2 := mul_le_mul_of_nonneg_right (le_maxWeight θ i) (sq_nonneg _)

/-- For a probability distribution `θ`, `∑ i, θ i ^ 2 ≤ maxWeight θ`. -/
theorem sum_sq_le_maxWeight {n : ℕ} {θ : Fin n → ℝ} (hθ : IsProbDist θ) :
    ∑ i, θ i ^ 2 ≤ maxWeight θ := by
  calc ∑ i, θ i ^ 2 = ∑ i, θ i * θ i := by simp [sq]
    _ ≤ ∑ i, maxWeight θ * θ i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (le_maxWeight θ i) (hθ.nonneg i)
    _ = maxWeight θ * ∑ i, θ i := by rw [← Finset.mul_sum]
    _ = maxWeight θ := by rw [hθ.sum_eq_one, mul_one]

private lemma choose_two_add_two_mul_add_one (m : ℕ) :
    Nat.choose (m + 2) 2 = Nat.choose m 2 + (2 * m + 1) := by
  rw [Nat.choose_succ_succ (m + 1) 1, Nat.choose_succ_succ m 1, Nat.choose_one_right,
    Nat.choose_one_right]
  change m + 1 + (m + Nat.choose m 2) = Nat.choose m 2 + (2 * m + 1)
  omega

private lemma six_mul_choose_three (k : ℕ) :
    6 * Nat.choose k 3 = Nat.choose k 2 * (2 * (k - 2)) := by
  have h3 : k.descFactorial 3 = 6 * Nat.choose k 3 := by
    simpa [Nat.factorial] using Nat.descFactorial_eq_factorial_mul_choose k 3
  have h2 : k.descFactorial 2 = 2 * Nat.choose k 2 := by
    simpa [Nat.factorial] using Nat.descFactorial_eq_factorial_mul_choose k 2
  have hstep : k.descFactorial 3 = (k - 2) * k.descFactorial 2 := Nat.descFactorial_succ k 2
  rw [h2] at hstep
  rw [← h3, hstep]
  ring

private lemma card_pairNeighborhood {k : ℕ} (p : {p : Fin k × Fin k // p.1 < p.2}) :
    (Finset.univ.filter fun q : {q : Fin k × Fin k // q.1 < q.2} ↦
      q.1.1 = p.1.1 ∨ q.1.1 = p.1.2 ∨ q.1.2 = p.1.1 ∨ q.1.2 = p.1.2).card =
      2 * (k - 2) + 1 := by
  let ι := {p : Fin k × Fin k // p.1 < p.2}
  let B : Finset ι := Finset.univ.filter fun q : ι ↦
    q.1.1 = p.1.1 ∨ q.1.1 = p.1.2 ∨ q.1.2 = p.1.1 ∨ q.1.2 = p.1.2
  have hdisj_iff : ∀ q : ι, q ∈ Bᶜ ↔
      Disjoint ({q.1.1, q.1.2} : Finset (Fin k)) ({p.1.1, p.1.2} : Finset (Fin k)) := by
    intro q
    simp only [B, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h x hx
      rcases hx with rfl | rfl <;> tauto
    · intro h hor
      rcases hor with h1 | h2 | h3 | h4
      · exact h (Or.inl rfl) (Or.inl h1)
      · exact h (Or.inl rfl) (Or.inr h2)
      · exact h (Or.inr rfl) (Or.inl h3)
      · exact h (Or.inr rfl) (Or.inr h4)
  have himg : Bᶜ.image (fun q : ι ↦ ({q.1.1, q.1.2} : Finset (Fin k))) =
      Finset.powersetCard 2 (Finset.univ \ ({p.1.1, p.1.2} : Finset (Fin k))) := by
    ext s
    simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.subset_sdiff, Finset.subset_univ,
      true_and]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(hdisj_iff q).mp hq, Finset.card_pair q.2.ne⟩
    · rintro ⟨hdisj, hcard⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨⟨(a, b), hlt⟩, (hdisj_iff ⟨(a, b), hlt⟩).mpr hdisj, rfl⟩
      · refine ⟨⟨(b, a), hgt⟩, (hdisj_iff ⟨(b, a), hgt⟩).mpr ?_, Finset.pair_comm b a⟩
        rwa [Finset.pair_comm b a]
  have hcompl_card : Bᶜ.card = Nat.choose (k - 2) 2 := by
    rw [← Finset.card_image_of_injective Bᶜ pairSet_injective, himg, Finset.card_powersetCard,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, Finset.card_pair p.2.ne]
  have htot : B.card + Bᶜ.card = Nat.choose k 2 := by
    rw [Finset.card_add_card_compl]
    exact card_orderedPairs k
  have hk2 : 2 ≤ k := by
    have h1 : p.1.1.val < p.1.2.val := p.2
    have h2 : p.1.2.val < k := p.1.2.isLt
    omega
  have hpascal : Nat.choose k 2 = Nat.choose (k - 2) 2 + (2 * (k - 2) + 1) := by
    have hk_eq : k = (k - 2) + 2 := by omega
    nth_rw 1 [hk_eq]
    exact choose_two_add_two_mul_add_one (k - 2)
  change B.card = 2 * (k - 2) + 1
  omega

private lemma weightedTupleMeasure_real_pair_inter {n k : ℕ} {θ : Fin n → ℝ} (hθ : IsProbDist θ)
    {p q : {p : Fin k × Fin k // p.1 < p.2}} (hne : q ≠ p)
    (hshare : q.1.1 = p.1.1 ∨ q.1.1 = p.1.2 ∨ q.1.2 = p.1.1 ∨ q.1.2 = p.1.2) :
    (weightedTupleMeasure θ k).real ({τ | τ p.1.1 = τ p.1.2} ∩ {τ | τ q.1.1 = τ q.1.2}) =
      ∑ i : Fin n, θ i ^ 3 := by
  let Sp : Finset (Fin k) := {p.1.1, p.1.2}
  let Sq : Finset (Fin k) := {q.1.1, q.1.2}
  have hSp_ne_Sq : Sp ≠ Sq := fun h ↦ hne (pairSet_injective h.symm)
  have hinter_ne : (Sp ∩ Sq).Nonempty := by
    rcases hshare with h | h | h | h
    · exact ⟨p.1.1, Finset.mem_inter.mpr ⟨by simp [Sp], by simp [Sq, h]⟩⟩
    · exact ⟨p.1.2, Finset.mem_inter.mpr ⟨by simp [Sp], by simp [Sq, h]⟩⟩
    · exact ⟨p.1.1, Finset.mem_inter.mpr ⟨by simp [Sp], by simp [Sq, h]⟩⟩
    · exact ⟨p.1.2, Finset.mem_inter.mpr ⟨by simp [Sp], by simp [Sq, h]⟩⟩
  have hinter_lt : (Sp ∩ Sq).card < 2 := by
    by_contra hge
    push Not at hge
    have hcard_eq : (Sp ∩ Sq).card = 2 := le_antisymm
      ((Finset.card_le_card Finset.inter_subset_left).trans_eq (Finset.card_pair p.2.ne)) hge
    have h1 : Sp ∩ Sq = Sp :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [Finset.card_pair p.2.ne, hcard_eq])
    have h2 : Sp ∩ Sq = Sq :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [Finset.card_pair q.2.ne, hcard_eq])
    exact hSp_ne_Sq (h1.symm.trans h2)
  have hinter_card : (Sp ∩ Sq).card = 1 := by
    have hpos : 0 < (Sp ∩ Sq).card := Finset.card_pos.mpr hinter_ne
    omega
  have hU_card : (Sp ∪ Sq).card = 3 := by
    have hu := Finset.card_union_add_card_inter Sp Sq
    rw [Finset.card_pair p.2.ne, Finset.card_pair q.2.ne, hinter_card] at hu
    omega
  have hset : ({τ : Fin k → Fin n | τ p.1.1 = τ p.1.2} ∩ {τ | τ q.1.1 = τ q.1.2}) =
      {τ | ∃ i : Fin n, ∀ j ∈ Sp ∪ Sq, τ j = i} := by
    ext τ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Sp, Sq, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hq'⟩
      refine ⟨τ p.1.1, fun j hj ↦ ?_⟩
      rcases hj with (rfl | rfl) | (rfl | rfl)
      · rfl
      · exact hp.symm
      · rcases hshare with h | h | h | h <;> simp_all
      · rcases hshare with h | h | h | h <;> simp_all
    · rintro ⟨i, hi⟩
      exact ⟨(hi p.1.1 (Or.inl (Or.inl rfl))).trans (hi p.1.2 (Or.inl (Or.inr rfl))).symm,
        (hi q.1.1 (Or.inr (Or.inl rfl))).trans (hi q.1.2 (Or.inr (Or.inr rfl))).symm⟩
  rw [hset, weightedTupleMeasure_real_all_eq hθ (Finset.card_pos.mp (by omega)), hU_card]

private lemma indepFun_pairIndicator_compl_neighborhood {n k : ℕ} {θ : Fin n → ℝ}
    (hθ : IsProbDist θ) (p : {p : Fin k × Fin k // p.1 < p.2}) :
    let ι := {p : Fin k × Fin k // p.1 < p.2}
    let E : ι → Set (Fin k → Fin n) := fun q ↦ {τ | τ q.1.1 = τ q.1.2}
    let B : Finset ι :=
      Finset.univ.filter fun q ↦ q.1.1 = p.1.1 ∨ q.1.1 = p.1.2 ∨ q.1.2 = p.1.1 ∨ q.1.2 = p.1.2
    IndepFun ((E p).indicator (fun _ ↦ (1 : ℕ)))
      (fun τ ↦ ∑ q ∈ Bᶜ, (E q).indicator (fun _ ↦ (1 : ℕ)) τ) (weightedTupleMeasure θ k) := by
  intro ι E B
  have hmarg_prob := isProbabilityMeasure_weightedMarginal hθ
  let S : Finset (Fin k) := {p.1.1, p.1.2}
  let T : Finset (Fin k) := Sᶜ
  have hind_coord : iIndepFun (fun j : Fin k ↦ fun τ : Fin k → Fin n ↦ τ j)
      (weightedTupleMeasure θ k) := by
    rw [weightedTupleMeasure_def]
    exact iIndepFun_pi (μ := fun _ : Fin k ↦ ∑ i : Fin n, ENNReal.ofReal (θ i) • Measure.dirac i)
      (X := fun _ : Fin k ↦ (id : Fin n → Fin n)) fun _ ↦ aemeasurable_id
  have hsplit := hind_coord.indepFun_finset S T disjoint_compl_right
    (fun j ↦ measurable_pi_apply j)
  let g : (S → Fin n) → ℕ := fun u ↦
    if u ⟨p.1.1, Finset.mem_insert_self _ _⟩ =
      u ⟨p.1.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ then 1 else 0
  have hq_mem : ∀ q ∈ Bᶜ, q.1.1 ∈ T ∧ q.1.2 ∈ T := by
    intro q hq
    simp only [B, T, S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    tauto
  let h : (T → Fin n) → ℕ := fun v ↦
    ∑ q ∈ Bᶜ.attach,
      if v ⟨q.1.1.1, (hq_mem q.1 q.2).1⟩ = v ⟨q.1.1.2, (hq_mem q.1 q.2).2⟩ then 1 else 0
  have hg_meas : Measurable g := fun _ _ ↦ (Set.toFinite _).measurableSet
  have hh_meas : Measurable h := fun _ _ ↦ (Set.toFinite _).measurableSet
  convert hsplit.comp hg_meas hh_meas using 1
  · ext τ
    simp only [Function.comp_apply, g, E, Set.indicator_apply, Set.mem_ofPred_eq]
  · ext τ
    simp only [Function.comp_apply, h, E, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [← Finset.sum_attach Bᶜ]

private lemma two_mul_abs_measureReal_sub_le_tvDist {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set α} (hA : MeasurableSet A) :
    2 * |μ.real A - ν.real A| ≤ tvDist μ ν := by
  have htv : etvDist μ ν ≤ 2 * ENNReal.ofReal (tvDist μ ν / 2) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero,
      tvDist, ENNReal.ofReal_toReal (etvDist_ne_top μ ν)]
  have hle := (etvDist_le_two_mul_iff (μ := μ) (ν := ν) (by simp)).mp htv
  have hbound {S : Set α} (hS : MeasurableSet S) : μ.real S ≤ ν.real S + tvDist μ ν / 2 := by
    have htr := ENNReal.toReal_mono (by finiteness) (hle S hS)
    rwa [ENNReal.toReal_add (measure_ne_top ν S) (by finiteness),
      ENNReal.toReal_ofReal (div_nonneg tvDist_nonneg zero_le_two)] at htr
  have hu (ρ : Measure α) [IsProbabilityMeasure ρ] : ρ.real A + ρ.real Aᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hA.compl, union_compl_self, probReal_univ]
  linarith [abs_le.mpr (⟨by linarith [hbound hA.compl, hu μ, hu ν], by linarith [hbound hA]⟩ :
    -(tvDist μ ν / 2) ≤ μ.real A - ν.real A ∧ μ.real A - ν.real A ≤ tvDist μ ν / 2)]

/-- **Quantitative Chen–Stein / Arratia–Goldstein–Gordon non-uniform birthday Poisson bound:**
for any probability distribution `θ` on `Fin n` and sample size `k`,
`|weightedCollisionProb θ k - (1 - exp (-choose k 2 * ∑ i, θ i ^ 2))|` is bounded by
`choose k 2 * (2 * (k - 2) + 1) * (∑ i, θ i ^ 2) ^ 2 + 6 * choose k 3 * ∑ i, θ i ^ 3`. -/
theorem abs_weightedCollisionProb_sub_poisson_le {n : ℕ} {θ : Fin n → ℝ} (hθ : IsProbDist θ)
    (k : ℕ) :
    |weightedCollisionProb θ k - (1 - Real.exp (-((Nat.choose k 2 : ℝ) * ∑ i, θ i ^ 2)))| ≤
      (Nat.choose k 2 : ℝ) * ((2 * (k - 2) + 1 : ℕ) : ℝ) * (∑ i, θ i ^ 2) ^ 2 +
        6 * (Nat.choose k 3 : ℝ) * ∑ i, θ i ^ 3 := by
  let P : Measure (Fin k → Fin n) := weightedTupleMeasure θ k
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_weightedTupleMeasure hθ k
  let ι := {p : Fin k × Fin k // p.1 < p.2}
  let E : ι → Set (Fin k → Fin n) := fun p ↦ {τ | τ p.1.1 = τ p.1.2}
  let B : ι → Finset ι := fun p ↦
    Finset.univ.filter fun q ↦ q.1.1 = p.1.1 ∨ q.1.1 = p.1.2 ∨ q.1.2 = p.1.1 ∨ q.1.2 = p.1.2
  have hE_meas : ∀ p : ι, MeasurableSet (E p) := fun p ↦ (Set.toFinite (E p)).measurableSet
  have hB_self : ∀ p : ι, p ∈ B p := fun p ↦ by simp [B]
  have hagg := PaperLib.ProbabilityTheory.tvDist_map_sum_indicator_poissonMeasure_le hE_meas hB_self
    (fun p ↦ indepFun_pairIndicator_compl_neighborhood hθ p)
  dsimp only at hagg
  set r : ℝ≥0 := ∑ p : ι, ⟨P.real (E p), measureReal_nonneg⟩
  set b₁ : ℝ := ∑ p : ι, ∑ q ∈ B p, P.real (E p) * P.real (E q)
  set b₂ : ℝ := ∑ p : ι, ∑ q ∈ (B p).erase p, P.real (E p ∩ E q)
  let W : (Fin k → Fin n) → ℕ := fun τ ↦ ∑ p : ι, (E p).indicator (fun _ ↦ (1 : ℕ)) τ
  have hW_meas : Measurable W :=
    Finset.measurable_sum Finset.univ fun p _ ↦ measurable_const.indicator (hE_meas p)
  have hPW_prob : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hW_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprob_E : ∀ p : ι, P.real (E p) = ∑ i, θ i ^ 2 := fun p ↦
    weightedTupleMeasure_real_pair_eq hθ p.2.ne
  have hcard_ι : (Finset.univ : Finset ι).card = Nat.choose k 2 := by
    rw [Finset.card_univ]; exact card_orderedPairs k
  have hr_coe : (r : ℝ) = (Nat.choose k 2 : ℝ) * ∑ i, θ i ^ 2 := by
    have hr_sum : (r : ℝ) = ∑ p : ι, P.real (E p) :=
      NNReal.coe_sum Finset.univ fun p : ι ↦ (⟨P.real (E p), measureReal_nonneg⟩ : ℝ≥0)
    rw [hr_sum]
    simp_rw [hprob_E, Finset.sum_const, nsmul_eq_mul, hcard_ι]
  have hb1_eq : b₁ = (Nat.choose k 2 : ℝ) * ((2 * (k - 2) + 1 : ℕ) : ℝ) * (∑ i, θ i ^ 2) ^ 2 := by
    have hinner : ∀ p : ι,
        ∑ q ∈ B p, P.real (E p) * P.real (E q) =
          ((2 * (k - 2) + 1 : ℕ) : ℝ) * (∑ i, θ i ^ 2) ^ 2 := by
      intro p
      simp_rw [hprob_E, Finset.sum_const, nsmul_eq_mul]
      rw [card_pairNeighborhood p, sq]
    simp_rw [b₁, hinner, Finset.sum_const, nsmul_eq_mul, hcard_ι]
    ring
  have hb2_eq : b₂ = 6 * (Nat.choose k 3 : ℝ) * ∑ i, θ i ^ 3 := by
    have hinner : ∀ p : ι,
        ∑ q ∈ (B p).erase p, P.real (E p ∩ E q) = ((2 * (k - 2) : ℕ) : ℝ) * ∑ i, θ i ^ 3 := by
      intro p
      have hterm : ∀ q ∈ (B p).erase p, P.real (E p ∩ E q) = ∑ i, θ i ^ 3 := fun q hq ↦
        weightedTupleMeasure_real_pair_inter hθ (Finset.mem_erase.mp hq).1
          (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (hB_self p), card_pairNeighborhood p, Nat.add_sub_cancel]
    simp_rw [b₂, hinner, Finset.sum_const, nsmul_eq_mul, hcard_ι]
    have hnat : 6 * (Nat.choose k 3 : ℝ) = (Nat.choose k 2 : ℝ) * ((2 * (k - 2) : ℕ) : ℝ) := by
      exact_mod_cast six_mul_choose_three k
    rw [← mul_assoc, ← hnat]
  have hW_zero : (P.map W).real {0} = 1 - weightedCollisionProb θ k := by
    rw [measureReal_def, Measure.map_apply hW_meas (measurableSet_singleton 0), ← measureReal_def]
    have hpre : W ⁻¹' {0} = ({τ : Fin k → Fin n | ¬ Function.Injective τ})ᶜ := by
      ext τ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
        not_not, W, Finset.sum_eq_zero_iff, Finset.mem_univ, true_imp_iff, Set.indicator_apply,
        E, ite_eq_right_iff, one_ne_zero, imp_false]
      constructor
      · intro h a b hab
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact h ⟨(a, b), hlt⟩ hab
        · exact h ⟨(b, a), hgt⟩ hab.symm
      · intro hinj ⟨⟨a, b⟩, hab⟩ heq
        exact hab.ne (hinj heq)
    rw [hpre, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
      weightedTupleMeasure_not_injective_toReal hθ k]
  have hPo_zero : (poissonMeasure r).real {0} =
      Real.exp (-((Nat.choose k 2 : ℝ) * ∑ i, θ i ^ 2)) := by
    rw [TauCeti.Probability.poissonMeasure_real_singleton_zero, hr_coe]
  have h2 := two_mul_abs_measureReal_sub_le_tvDist (μ := P.map W) (ν := poissonMeasure r)
    (A := {0}) (measurableSet_singleton 0)
  rw [hW_zero, hPo_zero] at h2
  have habs_eq : |weightedCollisionProb θ k -
      (1 - Real.exp (-((Nat.choose k 2 : ℝ) * ∑ i, θ i ^ 2)))| =
      |1 - weightedCollisionProb θ k - Real.exp (-((Nat.choose k 2 : ℝ) * ∑ i, θ i ^ 2))| := by
    rw [← abs_neg]; congr 1; ring
  rw [habs_eq]
  linarith [hagg, hb1_eq, hb2_eq]

/-- Simplified Chen–Stein Poisson approximation error bound in terms of `k * maxWeight θ` and
the expected collision-pair rate `choose k 2 * ∑ i, θ i ^ 2`. -/
theorem abs_weightedCollisionProb_sub_poisson_le_four_mul {n : ℕ} {θ : Fin n → ℝ}
    (hθ : IsProbDist θ) (k : ℕ) :
    |weightedCollisionProb θ k - (1 - Real.exp (-((Nat.choose k 2 : ℝ) * ∑ i, θ i ^ 2)))| ≤
      4 * ((k : ℝ) * maxWeight θ) * ((Nat.choose k 2 : ℝ) * ∑ i, θ i ^ 2) := by
  refine (abs_weightedCollisionProb_sub_poisson_le hθ k).trans ?_
  set S₂ := ∑ i, θ i ^ 2
  set M := maxWeight θ
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hS₂_le : S₂ ≤ M := sum_sq_le_maxWeight hθ
  have hM_nn : 0 ≤ M := maxWeight_nonneg θ
  have h1 : (Nat.choose k 2 : ℝ) * ((2 * (k - 2) + 1 : ℕ) : ℝ) * S₂ ^ 2 ≤
      2 * ((k : ℝ) * M) * ((Nat.choose k 2 : ℝ) * S₂) := by
    rcases lt_or_ge k 2 with hk | hk
    · rw [Nat.choose_eq_zero_of_lt hk]; simp
    · have hlin : ((2 * (k - 2) + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        exact_mod_cast (by omega : 2 * (k - 2) + 1 ≤ 2 * k)
      calc (Nat.choose k 2 : ℝ) * ((2 * (k - 2) + 1 : ℕ) : ℝ) * S₂ ^ 2
          = ((Nat.choose k 2 : ℝ) * S₂) * (((2 * (k - 2) + 1 : ℕ) : ℝ) * S₂) := by ring
        _ ≤ ((Nat.choose k 2 : ℝ) * S₂) * ((2 * (k : ℝ)) * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hlin hS₂_le hS₂_nn (by positivity))
            (mul_nonneg (Nat.cast_nonneg _) hS₂_nn)
        _ = 2 * ((k : ℝ) * M) * ((Nat.choose k 2 : ℝ) * S₂) := by ring
  have h2 : 6 * (Nat.choose k 3 : ℝ) * ∑ i, θ i ^ 3 ≤
      2 * ((k : ℝ) * M) * ((Nat.choose k 2 : ℝ) * S₂) := by
    have hnat : 6 * Nat.choose k 3 ≤ Nat.choose k 2 * (2 * k) := by
      rw [six_mul_choose_three]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (Nat.sub_le k 2))
    have hreal : 6 * (Nat.choose k 3 : ℝ) ≤ (Nat.choose k 2 : ℝ) * (2 * (k : ℝ)) := by
      exact_mod_cast hnat
    have hS₃_nn : 0 ≤ ∑ i, θ i ^ 3 := Finset.sum_nonneg fun i _ ↦ pow_nonneg (hθ.nonneg i) 3
    calc 6 * (Nat.choose k 3 : ℝ) * ∑ i, θ i ^ 3
        ≤ ((Nat.choose k 2 : ℝ) * (2 * (k : ℝ))) * (M * S₂) :=
          mul_le_mul hreal (sum_pow_three_le_maxWeight_mul_sum_sq θ) hS₃_nn (by positivity)
      _ = 2 * ((k : ℝ) * M) * ((Nat.choose k 2 : ℝ) * S₂) := by ring
  linarith

end ChenSteinBound

/-! ### 4. Asymptotic Non-Uniform Birthday Poisson Limit -/

section AsymptoticLimit

/-- **Asymptotic non-uniform birthday Poisson limit:** if the expected number of colliding pairs
`choose (k m) 2 * ∑ i, (θ m i) ^ 2` converges to `lam` and either `lam = 0` or
`k m * maxWeight (θ m) → 0`, then `weightedCollisionProb (θ m) (k m) → 1 - exp (-lam)`. -/
theorem tendsto_weightedCollisionProb_poisson
    (n k : ℕ → ℕ) (θ : ∀ m, Fin (n m) → ℝ) (hθ : ∀ m, IsProbDist (θ m)) (lam : ℝ)
    (hlam : Tendsto (fun m ↦ (Nat.choose (k m) 2 : ℝ) * ∑ i, (θ m i) ^ 2) atTop (𝓝 lam))
    (hsmall : lam = 0 ∨ Tendsto (fun m ↦ (k m : ℝ) * maxWeight (θ m)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ weightedCollisionProb (θ m) (k m)) atTop (𝓝 (1 - Real.exp (-lam))) := by
  rcases hsmall with rfl | hkm
  · rw [neg_zero, Real.exp_zero, sub_self]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlam
      (fun m ↦ weightedCollisionProb_nonneg (hθ m) (k m))
      (fun m ↦ weightedCollisionProb_le_choose_two_mul_sum_sq (hθ m) (k m))
  · let rate : ℕ → ℝ := fun m ↦ (Nat.choose (k m) 2 : ℝ) * ∑ i, (θ m i) ^ 2
    let err : ℕ → ℝ := fun m ↦ 4 * ((k m : ℝ) * maxWeight (θ m)) * rate m
    have hpois : Tendsto (fun m ↦ 1 - Real.exp (-rate m)) atTop (𝓝 (1 - Real.exp (-lam))) :=
      tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp hlam.neg)
    have herr : Tendsto err atTop (𝓝 0) := by
      have h0 : Tendsto (fun m ↦ (4 : ℝ) * ((k m : ℝ) * maxWeight (θ m)) * rate m) atTop
          (𝓝 (4 * 0 * lam)) := (tendsto_const_nhds.mul hkm).mul hlam
      simpa [err] using h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using hpois.sub herr) (by simpa using hpois.add herr)
      (fun m ↦ by
        have hb := abs_le.mp (abs_weightedCollisionProb_sub_poisson_le_four_mul (hθ m) (k m))
        linarith [hb.1])
      (fun m ↦ by
        have hb := abs_le.mp (abs_weightedCollisionProb_sub_poisson_le_four_mul (hθ m) (k m))
        linarith [hb.2])

end AsymptoticLimit

/-! ### 5. Concrete Witnesses -/

section Witnesses

/-- Strict Schur-convexity witness on `Fin 2` at `k = 2`: `![1/2, 1/2] ≺ ![3/4, 1/4]` with
`weightedCollisionProb ![1/2, 1/2] 2 = 1/2 < 5/8 = weightedCollisionProb ![3/4, 1/4] 2`. -/
theorem exists_strict_schur_convex_weightedCollisionProb_fin2 :
    ∃ x y : Fin 2 → ℝ,
      IsProbDist x ∧ IsProbDist y ∧ TauCeti.MajorizedBy x y ∧
        weightedCollisionProb x 2 = 1 / 2 ∧
        weightedCollisionProb y 2 = 5 / 8 ∧
        weightedCollisionProb x 2 < weightedCollisionProb y 2 := by
  let x : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let y : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  have hx : IsProbDist x := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x], ?_⟩
    simp [x, Fin.sum_univ_two]; norm_num
  have hy : IsProbDist y := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [y], ?_⟩
    simp [y, Fin.sum_univ_two]; norm_num
  have hmaj : TauCeti.MajorizedBy x y := by rw [TauCeti.majorizedBy_fin2_iff]; norm_num
  have hpx : weightedCollisionProb x 2 = 1 / 2 := by
    rw [weightedCollisionProb_two hx, Fin.sum_univ_two]; simp [x]; norm_num
  have hpy : weightedCollisionProb y 2 = 5 / 8 := by
    rw [weightedCollisionProb_two hy, Fin.sum_univ_two]; simp [y]; norm_num
  exact ⟨x, y, hx, hy, hmaj, hpx, hpy, by linarith⟩

/-- Sharpness witness for `tendsto_weightedCollisionProb_poisson`: without the small-maximum-weight
condition, a sequence of distributions with `k m = 2`, `θ m 0 = 1/2`, and uniform remaining mass
`1 / (2 * (m + 1))` has pair-collision rate tending to `1/4`, yet `weightedCollisionProb` also
tends to `1/4 ≠ 1 - exp (-1/4)`. -/
theorem exists_nonUniform_birthday_poisson_limit_failure :
    ∃ (n k : ℕ → ℕ) (θ : ∀ m, Fin (n m) → ℝ) (lam : ℝ),
      (∀ m, IsProbDist (θ m)) ∧
      Tendsto (fun m ↦ (Nat.choose (k m) 2 : ℝ) * ∑ i, (θ m i) ^ 2) atTop (𝓝 lam) ∧
      Tendsto (fun m ↦ weightedCollisionProb (θ m) (k m)) atTop (𝓝 lam) ∧
      lam ≠ 1 - Real.exp (-lam) ∧
      ¬ Tendsto (fun m ↦ weightedCollisionProb (θ m) (k m)) atTop (𝓝 (1 - Real.exp (-lam))) := by
  let n : ℕ → ℕ := fun m ↦ m + 2
  let k : ℕ → ℕ := fun _ ↦ 2
  let θ : ∀ m, Fin (n m) → ℝ := fun m i ↦ if i = 0 then (1 / 2 : ℝ) else 1 / (2 * (m + 1 : ℝ))
  have hθ : ∀ m, IsProbDist (θ m) := by
    intro m
    rw [isProbDist_iff]
    refine ⟨fun i ↦ by dsimp only [θ]; split_ifs <;> positivity, ?_⟩
    rw [Fin.sum_univ_succ]
    have hsucc : ∀ j : Fin (m + 1), θ m j.succ = 1 / (2 * (m + 1 : ℝ)) := fun j ↦ by simp [θ]
    simp_rw [hsucc, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [show θ m 0 = 1 / 2 by simp [θ]]
    have hpos : (m + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have hsq : ∀ m, ∑ i : Fin (n m), (θ m i) ^ 2 = 1 / 4 + 1 / (4 * (m + 1 : ℝ)) := by
    intro m
    rw [Fin.sum_univ_succ]
    have hsucc : ∀ j : Fin (m + 1), (θ m j.succ) ^ 2 = (1 / (2 * (m + 1 : ℝ))) ^ 2 := fun j ↦ by
      simp [θ]
    simp_rw [hsucc, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [show θ m 0 = 1 / 2 by simp [θ]]
    have hpos : (m + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have htend : Tendsto (fun m : ℕ ↦ (1 / 4 : ℝ) + 1 / (4 * (m + 1 : ℝ))) atTop (𝓝 (1 / 4 : ℝ)) := by
    have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (4 * (m + 1 : ℝ))) atTop (𝓝 0) := by
      have hgrow : Tendsto (fun m : ℕ ↦ (4 : ℝ) * ((m : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hgrow
    simpa using tendsto_const_nhds.add hinv
  have hrate : Tendsto (fun m ↦ (Nat.choose (k m) 2 : ℝ) * ∑ i, (θ m i) ^ 2) atTop
      (𝓝 (1 / 4 : ℝ)) := by
    have hchoose : (Nat.choose 2 2 : ℝ) = 1 := by norm_num
    simpa [k, hchoose, hsq] using htend
  have hprob : Tendsto (fun m ↦ weightedCollisionProb (θ m) (k m)) atTop (𝓝 (1 / 4 : ℝ)) := by
    simpa [k, weightedCollisionProb_two (hθ _), hsq] using htend
  have hne : (1 / 4 : ℝ) ≠ 1 - Real.exp (-(1 / 4 : ℝ)) := by
    have hlt := Real.add_one_lt_exp (by norm_num : -(1 / 4 : ℝ) ≠ 0)
    linarith
  exact ⟨n, k, θ, 1 / 4, hθ, hrate, hprob, hne,
    fun hbad ↦ hne (tendsto_nhds_unique hprob hbad)⟩

end Witnesses

end PaperLib.ProbabilityTheory
