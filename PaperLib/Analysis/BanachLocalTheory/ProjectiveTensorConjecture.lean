module

public import PaperLib.Analysis.BanachLocalTheory.ProjectiveTensor
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Random Tensor Injective Norm Hypothesis and Log-Free Embedding Conjecture

This module supplies slice $L^2$ maxima and conjecture/hypothesis predicates for the local theory
of three-fold projective tensor products $\ell_p^n \otimes_\pi \ell_q^n \otimes_\pi \ell_r^n$:

1. **Slice $L^2$ maxima (`NormedSpace.sliceL2Max₁`, `NormedSpace.sliceL2Max₂`,
   `NormedSpace.sliceL2Max₃`)**: defines the three maximal one-dimensional fiber $L^2$ norms of a
   random order-3 tensor $X$.
2. **Literature hypothesis and open conjecture
   (`NormedSpace.BoedihardjoRandomTensorInjectiveNormHypothesis`,
   `NormedSpace.LogFreeProjectiveEmbeddingConjecture`)**: records the nonasymptotic injective norm
   bound for order-3 random tensors with independent centered bounded entries and the conjectured
   log-free asymptotic scaling of the canonical identification operator
   `PaperLib.piLpProjectiveTripleIdCLM p q r (Fin n)` for $1 \le p \le q \le 2 \le r \le \infty$.

## Main declarations

- `NormedSpace.sliceL2Max₁`, `NormedSpace.sliceL2Max₂`, `NormedSpace.sliceL2Max₃`: the three
  one-dimensional coordinate-fiber $L^2$ maxima of a random order-3 tensor `X`, with `_def` and
  `_le_iff` characterization lemmas.
- `NormedSpace.BoedihardjoRandomTensorInjectiveNormHypothesis`: the expected Hilbertian injective
  norm inequality for order-3 random tensors with independent centered entries bounded by `1`, with
  `@[simp]` unfolding lemma `BoedihardjoRandomTensorInjectiveNormHypothesis_def`.
- `NormedSpace.LogFreeProjectiveEmbeddingConjecture`: the conjectured log-free two-sided scaling
  for `‖PaperLib.piLpProjectiveTripleIdCLM p q r (Fin n)‖`, with `@[simp]` unfolding lemma
  `LogFreeProjectiveEmbeddingConjecture_def`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace NormedSpace

section SliceL2Maxima

/-- First-mode slice $L^2$ maximum
`max_{j, k} (∑ i, ∫ ω, (X i j k ω) ^ 2)^{1/2}` of a random order-3 tensor `X`. -/
@[expose]
noncomputable def sliceL2Max₁ {n : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (X : Fin n → Fin n → Fin n → Ω → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ j k : Fin n, r = Real.sqrt (∑ i : Fin n, ∫ ω, (X i j k ω) ^ 2)}

/-- Second-mode slice $L^2$ maximum
`max_{i, k} (∑ j, ∫ ω, (X i j k ω) ^ 2)^{1/2}` of a random order-3 tensor `X`. -/
@[expose]
noncomputable def sliceL2Max₂ {n : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (X : Fin n → Fin n → Fin n → Ω → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ i k : Fin n, r = Real.sqrt (∑ j : Fin n, ∫ ω, (X i j k ω) ^ 2)}

/-- Third-mode slice $L^2$ maximum
`max_{i, j} (∑ k, ∫ ω, (X i j k ω) ^ 2)^{1/2}` of a random order-3 tensor `X`. -/
@[expose]
noncomputable def sliceL2Max₃ {n : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (X : Fin n → Fin n → Fin n → Ω → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ i j : Fin n, r = Real.sqrt (∑ k : Fin n, ∫ ω, (X i j k ω) ^ 2)}

/-- Unfolding formula for `sliceL2Max₁`. -/
theorem sliceL2Max₁_def {n : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (X : Fin n → Fin n → Fin n → Ω → ℝ) :
    sliceL2Max₁ X =
      sSup {r : ℝ | ∃ j k : Fin n, r = Real.sqrt (∑ i : Fin n, ∫ ω, (X i j k ω) ^ 2)} :=
  rfl

/-- Unfolding formula for `sliceL2Max₂`. -/
theorem sliceL2Max₂_def {n : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (X : Fin n → Fin n → Fin n → Ω → ℝ) :
    sliceL2Max₂ X =
      sSup {r : ℝ | ∃ i k : Fin n, r = Real.sqrt (∑ j : Fin n, ∫ ω, (X i j k ω) ^ 2)} :=
  rfl

/-- Unfolding formula for `sliceL2Max₃`. -/
theorem sliceL2Max₃_def {n : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (X : Fin n → Fin n → Fin n → Ω → ℝ) :
    sliceL2Max₃ X =
      sSup {r : ℝ | ∃ i j : Fin n, r = Real.sqrt (∑ k : Fin n, ∫ ω, (X i j k ω) ^ 2)} :=
  rfl

private lemma bddAbove_sliceSet {n : ℕ} (f : Fin n → Fin n → ℝ) :
    BddAbove {r : ℝ | ∃ p q : Fin n, r = f p q} := by
  refine ⟨∑ p : Fin n, ∑ q : Fin n, |f p q|, ?_⟩
  rintro r ⟨p, q, rfl⟩
  calc f p q ≤ |f p q| := le_abs_self _
    _ ≤ ∑ q' : Fin n, |f p q'| :=
        Finset.single_le_sum (f := fun q' : Fin n ↦ |f p q'|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ q)
    _ ≤ ∑ p' : Fin n, ∑ q' : Fin n, |f p' q'| :=
        Finset.single_le_sum (f := fun p' : Fin n ↦ ∑ q' : Fin n, |f p' q'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p)

/-- Upper-bound characterization of `sliceL2Max₁` for `1 ≤ n`. -/
theorem sliceL2Max₁_le_iff {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasureSpace Ω]
    (X : Fin n → Fin n → Fin n → Ω → ℝ) {C : ℝ} :
    sliceL2Max₁ X ≤ C ↔
      ∀ j k : Fin n, Real.sqrt (∑ i : Fin n, ∫ ω, (X i j k ω) ^ 2) ≤ C := by
  let i₀ : Fin n := ⟨0, hn⟩
  rw [sliceL2Max₁_def, csSup_le_iff (bddAbove_sliceSet _)
    ⟨_, i₀, i₀, rfl⟩]
  aesop

/-- Upper-bound characterization of `sliceL2Max₂` for `1 ≤ n`. -/
theorem sliceL2Max₂_le_iff {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasureSpace Ω]
    (X : Fin n → Fin n → Fin n → Ω → ℝ) {C : ℝ} :
    sliceL2Max₂ X ≤ C ↔
      ∀ i k : Fin n, Real.sqrt (∑ j : Fin n, ∫ ω, (X i j k ω) ^ 2) ≤ C := by
  let i₀ : Fin n := ⟨0, hn⟩
  rw [sliceL2Max₂_def, csSup_le_iff (bddAbove_sliceSet _)
    ⟨_, i₀, i₀, rfl⟩]
  aesop

/-- Upper-bound characterization of `sliceL2Max₃` for `1 ≤ n`. -/
theorem sliceL2Max₃_le_iff {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasureSpace Ω]
    (X : Fin n → Fin n → Fin n → Ω → ℝ) {C : ℝ} :
    sliceL2Max₃ X ≤ C ↔
      ∀ i j : Fin n, Real.sqrt (∑ k : Fin n, ∫ ω, (X i j k ω) ^ 2) ≤ C := by
  let i₀ : Fin n := ⟨0, hn⟩
  rw [sliceL2Max₃_def, csSup_le_iff (bddAbove_sliceSet _)
    ⟨_, i₀, i₀, rfl⟩]
  aesop

end SliceL2Maxima

section ConjecturesAndHypotheses

universe u

/-- **Boedihardjo's Injective Norm Bound for Order-3 Random Tensors** (Corollary 1.4 of
M. T. Boedihardjo, *Injective norm of random tensors with independent entries*,
`arXiv:2412.21193` (2024), unrefereed 2024 preprint, specialized to order-3 tensors of side
length `n ≥ 1` with entries bounded by `K = 1`).

There exists a universal constant `C₀ > 0` such that for every `n ≥ 1` and every family
`X : Fin n → Fin n → Fin n → Ω → ℝ` of independent centered measurable real random variables on
a probability space `(Ω, volume)` satisfying `|X i j k ω| ≤ 1`, the expected Hilbertian injective
norm of `X` is bounded by
`12 * √3 * max {σ₁(X), σ₂(X), σ₃(X)} + C₀ * (log (e * n))^2`. -/
def BoedihardjoRandomTensorInjectiveNormHypothesis : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (n : ℕ), 1 ≤ n →
      ∀ {Ω : Type u} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
        (X : Fin n → Fin n → Fin n → Ω → ℝ),
        (∀ i j k, Measurable (X i j k)) →
        ProbabilityTheory.iIndepFun
          (fun p : Fin n × Fin n × Fin n ↦ X p.1 p.2.1 p.2.2) volume →
        (∀ i j k, ∫ ω, X i j k ω = 0) →
        (∀ i j k ω, |X i j k ω| ≤ 1) →
        ∫ ω, MultilinearMap.finiteMultilinearNorm ![2, 2, 2]
          (PaperLib.trilinearOfArray (fun t : Fin n × Fin n × Fin n ↦ X t.1 t.2.1 t.2.2 ω)) ≤
          12 * Real.sqrt 3 * max (sliceL2Max₁ X) (max (sliceL2Max₂ X) (sliceL2Max₃ X)) +
            C₀ * (Real.log (Real.exp 1 * n)) ^ 2

/-- Unfolding lemma for `BoedihardjoRandomTensorInjectiveNormHypothesis`. -/
@[simp]
theorem BoedihardjoRandomTensorInjectiveNormHypothesis_def :
    BoedihardjoRandomTensorInjectiveNormHypothesis.{u} ↔
      ∃ C₀ : ℝ, 0 < C₀ ∧
        ∀ (n : ℕ), 1 ≤ n →
          ∀ {Ω : Type u} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
            (X : Fin n → Fin n → Fin n → Ω → ℝ),
            (∀ i j k, Measurable (X i j k)) →
            ProbabilityTheory.iIndepFun
              (fun p : Fin n × Fin n × Fin n ↦ X p.1 p.2.1 p.2.2) volume →
            (∀ i j k, ∫ ω, X i j k ω = 0) →
            (∀ i j k ω, |X i j k ω| ≤ 1) →
            ∫ ω, MultilinearMap.finiteMultilinearNorm ![2, 2, 2]
              (PaperLib.trilinearOfArray
                (fun t : Fin n × Fin n × Fin n ↦ X t.1 t.2.1 t.2.2 ω)) ≤
              12 * Real.sqrt 3 * max (sliceL2Max₁ X) (max (sliceL2Max₂ X) (sliceL2Max₃ X)) +
                C₀ * (Real.log (Real.exp 1 * n)) ^ 2 :=
  Iff.rfl

/-- **Log-Free Projective Embedding Conjecture**.

For all exponents `1 ≤ p ≤ q ≤ 2 ≤ r ≤ ∞`, the operator norm of the canonical continuous linear
identification `PaperLib.piLpProjectiveTripleIdCLM p q r (Fin n)` from
`EuclideanSpace ℝ (Fin n × Fin n × Fin n)` into
`(ℓ^p(Fin n) ⊗̂_π ℓ^q(Fin n)) ⊗̂_π ℓ^r(Fin n)` satisfies the log-free two-sided scaling
`‖PaperLib.piLpProjectiveTripleIdCLM p q r (Fin n)‖ ≍_{p,q,r} n ^ min (1/q + 1/r) 1`
for all `n ≥ 1` (with `1 / ∞ = 0`).
-/
def LogFreeProjectiveEmbeddingConjecture : Prop :=
  ∀ p q r : ℝ≥0∞, 1 ≤ p → p ≤ q → q ≤ 2 → 2 ≤ r →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)],
          c * (n : ℝ) ^ min ((q⁻¹).toReal + (r⁻¹).toReal) 1 ≤
            ‖PaperLib.piLpProjectiveTripleIdCLM p q r (Fin n)‖ ∧
          ‖PaperLib.piLpProjectiveTripleIdCLM p q r (Fin n)‖ ≤
            C * (n : ℝ) ^ min ((q⁻¹).toReal + (r⁻¹).toReal) 1

/-- Unfolding lemma for `LogFreeProjectiveEmbeddingConjecture`. -/
@[simp]
theorem LogFreeProjectiveEmbeddingConjecture_def :
    LogFreeProjectiveEmbeddingConjecture ↔
      ∀ p q r : ℝ≥0∞, 1 ≤ p → p ≤ q → q ≤ 2 → 2 ≤ r →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ (n : ℕ), 1 ≤ n →
            ∀ [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)],
              c * (n : ℝ) ^ min ((q⁻¹).toReal + (r⁻¹).toReal) 1 ≤
                ‖PaperLib.piLpProjectiveTripleIdCLM p q r (Fin n)‖ ∧
              ‖PaperLib.piLpProjectiveTripleIdCLM p q r (Fin n)‖ ≤
                C * (n : ℝ) ^ min ((q⁻¹).toReal + (r⁻¹).toReal) 1 :=
  Iff.rfl

end ConjecturesAndHypotheses

end NormedSpace
