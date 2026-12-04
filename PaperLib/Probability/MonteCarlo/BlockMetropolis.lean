module

public import PaperLib.Probability.MonteCarlo.BoltzmannAnnealing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Partial-Coordinate Block Proposals and Block Metropolis–Hastings Kernels

Measure-theoretic infrastructure for partial-coordinate (blockwise) proposal kernels and
Metropolis–Hastings transition kernels on finite-dimensional Euclidean spaces
`EuclideanSpace ℝ ι`:

1. **Partial-coordinate block proposals**: coordinatewise subset updates
   `ProbabilityTheory.blockCoordUpdate`, single-subset proposal kernels
   `ProbabilityTheory.blockSubsetProposal`, nonnegative subset-mixture proposal kernels
   `ProbabilityTheory.blockMixtureProposal`, and uniform $d$-element subset weights
   `ProbabilityTheory.uniformSubsetWeights`.
2. **Lebesgue reversibility**: volume-reversibility of `ProbabilityTheory.blockSubsetProposal` and
   `ProbabilityTheory.blockMixtureProposal` whenever coordinate increment laws are symmetric under
   negation (`ProbabilityTheory.isReversible_blockSubsetProposal_volume`,
   `ProbabilityTheory.isReversible_blockMixtureProposal_volume`).
3. **Partial-coordinate Metropolis–Hastings**: `ProbabilityTheory.partialCoordMHKernel` with Gibbs
   acceptance at temperature parameter $T$, Markov conservation, detailed balance and stationarity
   with respect to unnormalized Boltzmann tilts, `ProbabilityTheory.normalizedDensityMeasure`, and
   `ProbabilityTheory.boltzmannTempMeasure`, together with isotropic centered Gaussian coordinate
   increments `ProbabilityTheory.gaussianCoordMeasures`.
4. **Non-vacuity and sharpness witnesses**: concrete planar (`Fin 2`, $d = 1$) Gaussian
   partial-coordinate Metropolis–Hastings targeting `ProbabilityTheory.stdGaussian` and an
   asymmetric Dirac-increment counterexample refuting Lebesgue reversibility without symmetry.

## Main declarations

* **Block proposals and subset mixtures**: `ProbabilityTheory.blockCoordUpdate`,
  `ProbabilityTheory.blockSubsetProposal`, `ProbabilityTheory.blockMixtureProposal`,
  `ProbabilityTheory.uniformSubsetWeights`,
  `ProbabilityTheory.isMarkovKernel_blockSubsetProposal`,
  `ProbabilityTheory.isMarkovKernel_blockMixtureProposal`,
  `ProbabilityTheory.sum_powersetCard_uniformSubsetWeights`.
* **Lebesgue reversibility**: `ProbabilityTheory.isReversible_blockSubsetProposal_volume`,
  `ProbabilityTheory.isReversible_blockMixtureProposal_volume`.
* **Partial-coordinate Metropolis–Hastings**: `ProbabilityTheory.partialCoordMHKernel`,
  `ProbabilityTheory.gaussianCoordMeasures`,
  `ProbabilityTheory.isMarkovKernel_partialCoordMHKernel`,
  `ProbabilityTheory.isReversible_partialCoordMHKernel_withDensity`,
  `ProbabilityTheory.invariant_partialCoordMHKernel_withDensity`,
  `ProbabilityTheory.isReversible_partialCoordMHKernel_normalizedDensityMeasure`,
  `ProbabilityTheory.invariant_partialCoordMHKernel_normalizedDensityMeasure`,
  `ProbabilityTheory.isReversible_partialCoordMHKernel_boltzmannTempMeasure`,
  `ProbabilityTheory.invariant_partialCoordMHKernel_boltzmannTempMeasure`.
* **Non-vacuity and sharpness witnesses**:
  `ProbabilityTheory.isMarkovKernel_fin2_gaussian_partialCoordMH`,
  `ProbabilityTheory.isReversible_fin2_gaussian_partialCoordMH`,
  `ProbabilityTheory.invariant_fin2_gaussian_partialCoordMH`,
  `ProbabilityTheory.not_isReversible_blockSubsetProposal_asymmetric`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Partial-Coordinate Block Proposals on `EuclideanSpace ℝ ι` -/

section BlockCoordUpdate

variable {ι : Type*}

/-- Partial-coordinate update on `EuclideanSpace ℝ ι`: perturbs coordinates $i \in S$ by
$\delta_i$ while leaving coordinates $i \notin S$ unchanged. -/
def blockCoordUpdate (S : Finset ι) (x : EuclideanSpace ℝ ι) (δ : S → ℝ) :
    EuclideanSpace ℝ ι :=
  let _ := Classical.decEq ι
  WithLp.toLp 2 (fun i ↦ if h : i ∈ S then x i + δ ⟨i, h⟩ else x i)

/-- Definitional unfolding of `ProbabilityTheory.blockCoordUpdate`. -/
theorem blockCoordUpdate_def (S : Finset ι) (x : EuclideanSpace ℝ ι) (δ : S → ℝ) :
    blockCoordUpdate S x δ =
      let _ := Classical.decEq ι
      WithLp.toLp 2 (fun i ↦ if h : i ∈ S then x i + δ ⟨i, h⟩ else x i) := by rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.blockCoordUpdate`. -/
@[simp, grind =]
theorem blockCoordUpdate_apply (S : Finset ι) (x : EuclideanSpace ℝ ι) (δ : S → ℝ) (i : ι) :
    blockCoordUpdate S x δ i =
      let _ := Classical.decEq ι
      if h : i ∈ S then x i + δ ⟨i, h⟩ else x i := by rfl

/-- Active-coordinate evaluation of `ProbabilityTheory.blockCoordUpdate` for $i \in S$. -/
theorem blockCoordUpdate_apply_mem {S : Finset ι} (x : EuclideanSpace ℝ ι) (δ : S → ℝ) {i : ι}
    (hi : i ∈ S) : blockCoordUpdate S x δ i = x i + δ ⟨i, hi⟩ := by
  classical
  simp [blockCoordUpdate_apply, hi]

/-- Inactive-coordinate evaluation of `ProbabilityTheory.blockCoordUpdate` for $i \notin S$. -/
theorem blockCoordUpdate_apply_not_mem {S : Finset ι} (x : EuclideanSpace ℝ ι) (δ : S → ℝ) {i : ι}
    (hi : i ∉ S) : blockCoordUpdate S x δ i = x i := by
  classical
  simp [blockCoordUpdate_apply, hi]

/-- Applying the negated increment `-δ` after `blockCoordUpdate S x δ` recovers `x`. -/
theorem blockCoordUpdate_neg_self (S : Finset ι) (x : EuclideanSpace ℝ ι) (δ : S → ℝ) :
    blockCoordUpdate S (blockCoordUpdate S x δ) (-δ) = x := by
  classical
  ext i
  by_cases hi : i ∈ S
  · simp [blockCoordUpdate_apply, hi]
  · simp [blockCoordUpdate_apply, hi]

/-- Joint continuity of `(x, δ) ↦ blockCoordUpdate S x δ` in the product topology. -/
theorem continuous_blockCoordUpdate (S : Finset ι) :
    Continuous (fun p : EuclideanSpace ℝ ι × (S → ℝ) ↦ blockCoordUpdate S p.1 p.2) := by
  classical
  refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  by_cases hi : i ∈ S
  · simp only [hi, dite_true]
    exact ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp continuous_fst).add
      ((continuous_apply (⟨i, hi⟩ : S)).comp continuous_snd)
  · simp only [hi, dite_false]
    exact (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp continuous_fst

/-- Joint measurability of `(x, δ) ↦ blockCoordUpdate S x δ` when `ι` is finite. -/
theorem measurable_blockCoordUpdate [Finite ι] (S : Finset ι) :
    Measurable (fun p : EuclideanSpace ℝ ι × (S → ℝ) ↦ blockCoordUpdate S p.1 p.2) := by
  exact (continuous_blockCoordUpdate S).measurable

/-- Measurability of `δ ↦ blockCoordUpdate S x δ` for fixed `x` when `ι` is finite. -/
theorem measurable_blockCoordUpdate_right [Finite ι] (S : Finset ι)
    (x : EuclideanSpace ℝ ι) : Measurable (blockCoordUpdate S x) := by
  exact (measurable_blockCoordUpdate S).comp measurable_prodMk_left

end BlockCoordUpdate

section BlockProposals

variable {ι : Type*}

/-- Partial-coordinate proposal kernel on `EuclideanSpace ℝ ι` updating coordinates in `S` by an
independent draw from `Measure.pi (fun i : S ↦ ν i.1)`. -/
def blockSubsetProposal (S : Finset ι) (ν : ι → Measure ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ ι) (Measure.pi (fun i : S ↦ ν i.1))).map
    (fun p : EuclideanSpace ℝ ι × (S → ℝ) ↦ blockCoordUpdate S p.1 p.2)

/-- Definitional unfolding of `ProbabilityTheory.blockSubsetProposal`. -/
theorem blockSubsetProposal_def (S : Finset ι) (ν : ι → Measure ℝ) :
    blockSubsetProposal S ν =
      (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ ι) (Measure.pi (fun i : S ↦ ν i.1))).map
        (fun p : EuclideanSpace ℝ ι × (S → ℝ) ↦ blockCoordUpdate S p.1 p.2) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.blockSubsetProposal` as a pushforward of the
coordinate product law when `ι` is finite. -/
@[simp, grind =]
theorem blockSubsetProposal_apply [Finite ι] (S : Finset ι) (ν : ι → Measure ℝ)
    [SFinite (Measure.pi (fun i : S ↦ ν i.1))] (x : EuclideanSpace ℝ ι) :
    blockSubsetProposal S ν x =
      (Measure.pi (fun i : S ↦ ν i.1)).map (blockCoordUpdate S x) := by
  rw [blockSubsetProposal_def,
    Kernel.map_apply _ (measurable_blockCoordUpdate S), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_blockCoordUpdate S) measurable_prodMk_left]
  rfl

/-- Setwise evaluation of `ProbabilityTheory.blockSubsetProposal` on measurable sets when `ι` is
finite. -/
theorem blockSubsetProposal_apply' [Finite ι] (S : Finset ι) (ν : ι → Measure ℝ)
    [SFinite (Measure.pi (fun i : S ↦ ν i.1))] (x : EuclideanSpace ℝ ι)
    {A : Set (EuclideanSpace ℝ ι)} (hA : MeasurableSet A) :
    blockSubsetProposal S ν x A =
      Measure.pi (fun i : S ↦ ν i.1) (blockCoordUpdate S x ⁻¹' A) := by
  rw [blockSubsetProposal_apply, Measure.map_apply (measurable_blockCoordUpdate_right S x) hA]

/-- Every `ProbabilityTheory.blockSubsetProposal` is an s-finite kernel. -/
instance instIsSFiniteKernelBlockSubsetProposal (S : Finset ι) (ν : ι → Measure ℝ) :
    IsSFiniteKernel (blockSubsetProposal S ν) := by
  rw [blockSubsetProposal_def]
  infer_instance

/-- When `ι` is finite and each coordinate increment measure is finite,
`ProbabilityTheory.blockSubsetProposal` is a finite kernel. -/
theorem isFiniteKernel_blockSubsetProposal [Finite ι] (S : Finset ι) (ν : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (ν i)] : IsFiniteKernel (blockSubsetProposal S ν) := by
  refine ⟨⟨∏ i : S, ν i.1 Set.univ,
    ENNReal.prod_lt_top fun i _ ↦ measure_lt_top (ν i.1) Set.univ, fun x ↦ ?_⟩⟩
  rw [blockSubsetProposal_apply' S ν x MeasurableSet.univ, Set.preimage_univ, Measure.pi_univ]

/-- When `ι` is finite and each coordinate increment measure is a probability measure,
`ProbabilityTheory.blockSubsetProposal` is a Markov kernel. -/
theorem isMarkovKernel_blockSubsetProposal [Finite ι] (S : Finset ι) (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] : IsMarkovKernel (blockSubsetProposal S ν) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [blockSubsetProposal_apply' S ν x MeasurableSet.univ, Set.preimage_univ, Measure.pi_univ]
  simp

/-- Mixture of partial-coordinate block proposals over a finite collection `F` of coordinate
subsets with nonnegative weights `w`. -/
def blockMixtureProposal (F : Finset (Finset ι)) (w : Finset ι → ℝ≥0)
    (ν : ι → Measure ℝ) : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) where
  toFun x := ∑ S ∈ F, (w S : ℝ≥0∞) • blockSubsetProposal S ν x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [sum_apply, smul_apply, smul_eq_mul]
    exact Finset.measurable_sum F fun S _ ↦
      ((blockSubsetProposal S ν).measurable_coe hs).const_mul _

/-- Definitional unfolding of `ProbabilityTheory.blockMixtureProposal`. -/
theorem blockMixtureProposal_def (F : Finset (Finset ι)) (w : Finset ι → ℝ≥0)
    (ν : ι → Measure ℝ) (x : EuclideanSpace ℝ ι) :
    blockMixtureProposal F w ν x =
      ∑ S ∈ F, (w S : ℝ≥0∞) • blockSubsetProposal S ν x := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.blockMixtureProposal`. -/
@[simp, grind =]
theorem blockMixtureProposal_apply (F : Finset (Finset ι)) (w : Finset ι → ℝ≥0)
    (ν : ι → Measure ℝ) (x : EuclideanSpace ℝ ι) :
    blockMixtureProposal F w ν x =
      ∑ S ∈ F, (w S : ℝ≥0∞) • blockSubsetProposal S ν x := by rfl

/-- Setwise evaluation of `ProbabilityTheory.blockMixtureProposal`. -/
theorem blockMixtureProposal_apply' (F : Finset (Finset ι)) (w : Finset ι → ℝ≥0)
    (ν : ι → Measure ℝ) (x : EuclideanSpace ℝ ι) (s : Set (EuclideanSpace ℝ ι)) :
    blockMixtureProposal F w ν x s =
      ∑ S ∈ F, (w S : ℝ≥0∞) * blockSubsetProposal S ν x s := by
  simp only [blockMixtureProposal_apply, sum_apply, smul_apply, smul_eq_mul]

/-- `ProbabilityTheory.blockMixtureProposal` is a finite kernel whenever every coordinate
increment measure is finite. -/
theorem isFiniteKernel_blockMixtureProposal [Finite ι] (F : Finset (Finset ι))
    (w : Finset ι → ℝ≥0) (ν : ι → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)] :
    IsFiniteKernel (blockMixtureProposal F w ν) := by
  have hfin (S : Finset ι) : IsFiniteKernel (blockSubsetProposal S ν) :=
    isFiniteKernel_blockSubsetProposal S ν
  refine ⟨⟨∑ S ∈ F, (w S : ℝ≥0∞) * (blockSubsetProposal S ν).bound,
    ENNReal.sum_lt_top.mpr fun S _ ↦
      ENNReal.mul_lt_top ENNReal.coe_lt_top (Kernel.bound_lt_top _), fun x ↦ ?_⟩⟩
  rw [blockMixtureProposal_apply']
  refine Finset.sum_le_sum fun S _ ↦ ?_
  gcongr
  exact Kernel.measure_le_bound _ x Set.univ

/-- `ProbabilityTheory.blockMixtureProposal` is a Markov kernel whenever every coordinate increment
measure is a probability measure and `∑ S ∈ F, w S = 1`. -/
theorem isMarkovKernel_blockMixtureProposal [Finite ι] (F : Finset (Finset ι))
    (w : Finset ι → ℝ≥0) (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hw : ∑ S ∈ F, w S = 1) : IsMarkovKernel (blockMixtureProposal F w ν) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  have hmark (S : Finset ι) : IsMarkovKernel (blockSubsetProposal S ν) :=
    isMarkovKernel_blockSubsetProposal S ν
  rw [blockMixtureProposal_apply']
  simp_rw [measure_univ, mul_one, ← ENNReal.ofNNReal_finsetSum, hw, ENNReal.coe_one]

end BlockProposals

section UniformSubsetWeights

variable {ι : Type*} [Fintype ι]

/-- Uniform probability weights on subsets `S : Finset ι` of cardinality `d`. -/
def uniformSubsetWeights (d : ℕ) (S : Finset ι) : ℝ≥0 :=
  if S.card = d then (Nat.choose (Fintype.card ι) d : ℝ≥0)⁻¹ else 0

/-- Definitional unfolding of `ProbabilityTheory.uniformSubsetWeights`. -/
theorem uniformSubsetWeights_def (d : ℕ) :
    uniformSubsetWeights (ι := ι) d =
      fun S ↦ if S.card = d then (Nat.choose (Fintype.card ι) d : ℝ≥0)⁻¹ else 0 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.uniformSubsetWeights`. -/
@[simp, grind =]
theorem uniformSubsetWeights_apply (d : ℕ) (S : Finset ι) :
    uniformSubsetWeights (ι := ι) d S =
      if S.card = d then (Nat.choose (Fintype.card ι) d : ℝ≥0)⁻¹ else 0 := by rfl

/-- For `d ≤ Fintype.card ι`, `ProbabilityTheory.uniformSubsetWeights d` sums to `1` over all
`d`-element subsets of `ι`. -/
theorem sum_powersetCard_uniformSubsetWeights {d : ℕ} (hd : d ≤ Fintype.card ι) :
    ∑ S ∈ Finset.powersetCard d (Finset.univ : Finset ι), uniformSubsetWeights (ι := ι) d S =
      1 := by
  have hpos : (Nat.choose (Fintype.card ι) d : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hd).ne'
  calc
    ∑ S ∈ Finset.powersetCard d (Finset.univ : Finset ι), uniformSubsetWeights (ι := ι) d S
      = ∑ _S ∈ Finset.powersetCard d (Finset.univ : Finset ι),
          (Nat.choose (Fintype.card ι) d : ℝ≥0)⁻¹ :=
        Finset.sum_congr rfl fun S hS ↦ by
          simp [(Finset.mem_powersetCard.mp hS).2]
    _ = ((Finset.powersetCard d (Finset.univ : Finset ι)).card : ℝ≥0) *
          (Nat.choose (Fintype.card ι) d : ℝ≥0)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 1 := by
        rw [Finset.card_powersetCard, Finset.card_univ, mul_inv_cancel₀ hpos]

end UniformSubsetWeights

/-! ### 2. Lebesgue Reversibility of Symmetric Block Proposals -/

section BlockReversibility

private theorem measurePreserving_neg_pi {ι : Type*} (S : Finset ι) (ν : ι → Measure ℝ)
    [∀ i, SigmaFinite (ν i)] (hsymm : ∀ i ∈ S, (ν i).map (-·) = ν i) :
    MeasurePreserving (fun δ : S → ℝ ↦ -δ)
      (Measure.pi (fun i : S ↦ ν i.1)) (Measure.pi (fun i : S ↦ ν i.1)) := by
  refine ⟨measurable_neg, ?_⟩
  have hmap_sf (i : S) : SigmaFinite ((ν i.1).map (fun x : ℝ ↦ -x)) := by
    rw [hsymm i.1 i.2]; infer_instance
  rw [show (fun δ : S → ℝ ↦ -δ) = fun δ i ↦ -δ i from rfl,
    Measure.pi_map_pi (fun _ ↦ measurable_neg.aemeasurable)]
  congr 1
  ext i s hs
  exact congrArg (fun μ : Measure ℝ ↦ μ s) (hsymm i.1 i.2)

private theorem measurePreserving_shear_volume_prod {ι : Type*} (S : Finset ι)
    [Fintype {i // i ∈ S}] [Fintype {i // i ∉ S}]
    (μS : Measure ({i // i ∈ S} → ℝ)) [SFinite μS] :
    MeasurePreserving
      (fun p : (({i // i ∈ S} → ℝ) × ({i // i ∉ S} → ℝ)) × ({i // i ∈ S} → ℝ) ↦
        ((p.1.1 + p.2, p.1.2), p.2))
      ((volume : Measure (({i // i ∈ S} → ℝ) × ({i // i ∉ S} → ℝ))).prod μS)
      ((volume : Measure (({i // i ∈ S} → ℝ) × ({i // i ∉ S} → ℝ))).prod μS) := by
  let ψ : (({i // i ∈ S} → ℝ) × ({i // i ∉ S} → ℝ)) × ({i // i ∈ S} → ℝ) →
      (({i // i ∈ S} → ℝ) × ({i // i ∉ S} → ℝ)) × ({i // i ∈ S} → ℝ) :=
    fun p ↦ ((p.1.1 + p.2, p.1.2), p.2)
  have hψ_meas : Measurable ψ :=
    (((measurable_fst.comp measurable_fst).add measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  refine ⟨hψ_meas, ?_⟩
  ext C hC
  rw [Measure.map_apply hψ_meas hC,
    Measure.prod_apply_symm (hψ_meas hC), Measure.prod_apply_symm hC]
  refine lintegral_congr fun δ ↦ ?_
  let φ : ({i // i ∈ S} → ℝ) × ({i // i ∉ S} → ℝ) →
      ({i // i ∈ S} → ℝ) × ({i // i ∉ S} → ℝ) :=
    Prod.map (· + δ) id
  have hφ : MeasurePreserving φ volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_add_right volume δ).prod (MeasurePreserving.id volume)
  have hpre : (fun q ↦ (q, δ)) ⁻¹' (ψ ⁻¹' C) = φ ⁻¹' ((fun q ↦ (q, δ)) ⁻¹' C) := rfl
  rw [hpre, hφ.measure_preimage (hC.preimage measurable_prodMk_right).nullMeasurableSet]

private theorem measurePreserving_blockFlip {ι : Type*} [Fintype ι]
    (S : Finset ι) (ν : ι → Measure ℝ) [∀ i, SigmaFinite (ν i)]
    (hsymm : ∀ i ∈ S, (ν i).map (-·) = ν i) :
    MeasurePreserving
      (fun p : EuclideanSpace ℝ ι × (S → ℝ) ↦ (blockCoordUpdate S p.1 p.2, -p.2))
      (volume.prod (Measure.pi (fun i : S ↦ ν i.1)))
      (volume.prod (Measure.pi (fun i : S ↦ ν i.1))) := by
  classical
  let e : EuclideanSpace ℝ ι ≃ᵐ ({i // i ∈ S} → ℝ) × ({i // i ∉ S} → ℝ) :=
    (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.trans
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (· ∈ S))
  have he : MeasurePreserving e volume volume := by
    have he1 : MeasurePreserving (MeasurableEquiv.toLp 2 (ι → ℝ)).symm volume volume :=
      PiLp.volume_preserving_ofLp ι
    have he2 : MeasurePreserving
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (· ∈ S)) volume volume := by
      have := volume_preserving_piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (· ∈ S)
      convert this
    exact he2.comp he1
  let eProd : EuclideanSpace ℝ ι × (S → ℝ) ≃ᵐ
      (({i // i ∈ S} → ℝ) × ({i // i ∉ S} → ℝ)) × ({i // i ∈ S} → ℝ) :=
    e.prodCongr (MeasurableEquiv.refl ({i // i ∈ S} → ℝ))
  have heProd : MeasurePreserving eProd (volume.prod (Measure.pi (fun i : S ↦ ν i.1)))
      (volume.prod (Measure.pi (fun i : S ↦ ν i.1))) :=
    he.prod (MeasurePreserving.id _)
  let ψ₁ : (({i // i ∈ S} → ℝ) × ({i // i ∉ S} → ℝ)) × ({i // i ∈ S} → ℝ) →
      (({i // i ∈ S} → ℝ) × ({i // i ∉ S} → ℝ)) × ({i // i ∈ S} → ℝ) :=
    fun p ↦ ((p.1.1 + p.2, p.1.2), p.2)
  let ψ₂ : (({i // i ∈ S} → ℝ) × ({i // i ∉ S} → ℝ)) × ({i // i ∈ S} → ℝ) →
      (({i // i ∈ S} → ℝ) × ({i // i ∉ S} → ℝ)) × ({i // i ∈ S} → ℝ) :=
    Prod.map id (-·)
  have hψ₁ : MeasurePreserving ψ₁ (volume.prod (Measure.pi (fun i : S ↦ ν i.1)))
      (volume.prod (Measure.pi (fun i : S ↦ ν i.1))) :=
    measurePreserving_shear_volume_prod S _
  have hψ₂ : MeasurePreserving ψ₂ (volume.prod (Measure.pi (fun i : S ↦ ν i.1)))
      (volume.prod (Measure.pi (fun i : S ↦ ν i.1))) :=
    (MeasurePreserving.id _).prod (measurePreserving_neg_pi S ν hsymm)
  have hcomp :
      (fun p : EuclideanSpace ℝ ι × (S → ℝ) ↦ (blockCoordUpdate S p.1 p.2, -p.2)) =
        eProd.symm ∘ ψ₂ ∘ ψ₁ ∘ eProd := by
    ext ⟨x, δ⟩
    · have he_upd : e (blockCoordUpdate S x δ) = ((e x).1 + δ, (e x).2) := by
        ext i
        · simp [e]
        · simp [e, i.2]
      have hfst : (eProd.symm (ψ₂ (ψ₁ (eProd (x, δ))))).1 =
          e.symm ((e x).1 + δ, (e x).2) := rfl
      change (blockCoordUpdate S x δ).ofLp _ = ((eProd.symm (ψ₂ (ψ₁ (eProd (x, δ))))).1).ofLp _
      rw [hfst, ← he_upd, e.symm_apply_apply]
    · rfl
  rw [hcomp]
  exact heProd.symm.comp (hψ₂.comp (hψ₁.comp heProd))

variable {ι : Type*} [Fintype ι]

/-- **Lebesgue reversibility of symmetric partial-coordinate proposals**: whenever every
$\sigma$-finite coordinate increment measure `ν i` ($i \in S$) is symmetric under negation,
`blockSubsetProposal S ν` is reversible with respect to `volume` on `EuclideanSpace ℝ ι`. -/
theorem isReversible_blockSubsetProposal_volume (S : Finset ι) (ν : ι → Measure ℝ)
    [∀ i, SigmaFinite (ν i)] (hsymm : ∀ i ∈ S, (ν i).map (-·) = ν i) :
    (blockSubsetProposal S ν).IsReversible (volume : Measure (EuclideanSpace ℝ ι)) := by
  classical
  let μS : Measure (S → ℝ) := Measure.pi (fun i : S ↦ ν i.1)
  let F : EuclideanSpace ℝ ι × (S → ℝ) → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    fun p ↦ (p.1, blockCoordUpdate S p.1 p.2)
  have hF_meas : Measurable F := measurable_fst.prodMk (measurable_blockCoordUpdate S)
  have hcompProd : (volume : Measure (EuclideanSpace ℝ ι)) ⊗ₘ blockSubsetProposal S ν =
      (volume.prod μS).map F := by
    ext C hC
    rw [Measure.compProd_apply hC, Measure.map_apply hF_meas hC,
      Measure.prod_apply (hF_meas hC)]
    refine lintegral_congr fun x ↦ ?_
    rw [blockSubsetProposal_apply' S ν x (hC.preimage measurable_prodMk_left)]
    rfl
  have hswap :
      ((volume : Measure (EuclideanSpace ℝ ι)) ⊗ₘ blockSubsetProposal S ν).map Prod.swap =
        volume ⊗ₘ blockSubsetProposal S ν := by
    let Φ : EuclideanSpace ℝ ι × (S → ℝ) → EuclideanSpace ℝ ι × (S → ℝ) :=
      fun p ↦ (blockCoordUpdate S p.1 p.2, -p.2)
    have hΦ := measurePreserving_blockFlip S ν hsymm
    have hswapF : Prod.swap ∘ F = F ∘ Φ := by
      ext ⟨x, δ⟩ i <;> simp [F, Φ, blockCoordUpdate_neg_self]
    rw [hcompProd, Measure.map_map measurable_swap hF_meas, hswapF,
      ← Measure.map_map hF_meas hΦ.measurable, hΦ.map_eq]
  exact isReversible_of_map_swap_compProd hswap

/-- **Lebesgue reversibility of block-mixture proposals**: when every $\sigma$-finite coordinate
increment measure `ν i` is symmetric under negation, `blockMixtureProposal F w ν` is reversible
with respect to `volume` on `EuclideanSpace ℝ ι`. -/
theorem isReversible_blockMixtureProposal_volume (F : Finset (Finset ι)) (w : Finset ι → ℝ≥0)
    (ν : ι → Measure ℝ) [∀ i, SigmaFinite (ν i)] (hsymm : ∀ i, (ν i).map (-·) = ν i) :
    (blockMixtureProposal F w ν).IsReversible (volume : Measure (EuclideanSpace ℝ ι)) := by
  intro A B hA hB
  simp_rw [blockMixtureProposal_apply']
  have hmeas (C : Set (EuclideanSpace ℝ ι)) (hC : MeasurableSet C) (S : Finset ι) :
      Measurable (fun x ↦ (w S : ℝ≥0∞) * blockSubsetProposal S ν x C) :=
    ((blockSubsetProposal S ν).measurable_coe hC).const_mul _
  rw [lintegral_finsetSum _ fun S _ ↦ hmeas B hB S,
    lintegral_finsetSum _ fun S _ ↦ hmeas A hA S]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [lintegral_const_mul _ ((blockSubsetProposal S ν).measurable_coe hB),
    lintegral_const_mul _ ((blockSubsetProposal S ν).measurable_coe hA),
    isReversible_blockSubsetProposal_volume S ν (fun i _ ↦ hsymm i) hA hB]

end BlockReversibility

/-! ### 3. Partial-Coordinate Metropolis–Hastings Kernels -/

section PartialCoordMH

section General

variable {ι : Type*}

/-- The **partial-coordinate Metropolis–Hastings transition kernel** on `EuclideanSpace ℝ ι` at
temperature parameter $T \in \mathbb{R}$ for potential $f$: draws a coordinate subset $S \in F$
with weight $w(S)$, proposes increments from $\nu$ on $S$, and accepts with Gibbs probability
$\min\bigl(1, \exp(f(x) / T - f(y) / T)\bigr)$. -/
def partialCoordMHKernel (F : Finset (Finset ι)) (w : Finset ι → ℝ≥0) (ν : ι → Measure ℝ)
    (f : EuclideanSpace ℝ ι → ℝ) (T : ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  acceptRejectKernel (blockMixtureProposal F w ν) (gibbsAcceptProb (fun x ↦ f x / T))

/-- Definitional unfolding of `ProbabilityTheory.partialCoordMHKernel`. -/
theorem partialCoordMHKernel_def (F : Finset (Finset ι)) (w : Finset ι → ℝ≥0)
    (ν : ι → Measure ℝ) (f : EuclideanSpace ℝ ι → ℝ) (T : ℝ) :
    partialCoordMHKernel F w ν f T =
      acceptRejectKernel (blockMixtureProposal F w ν)
        (gibbsAcceptProb (fun x ↦ f x / T)) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.partialCoordMHKernel`. -/
@[simp, grind =]
theorem partialCoordMHKernel_apply (F : Finset (Finset ι)) (w : Finset ι → ℝ≥0)
    (ν : ι → Measure ℝ) (f : EuclideanSpace ℝ ι → ℝ) (T : ℝ) (x : EuclideanSpace ℝ ι) :
    partialCoordMHKernel F w ν f T x =
      acceptRejectKernel (blockMixtureProposal F w ν)
        (gibbsAcceptProb (fun y ↦ f y / T)) x := by rfl

/-- `ProbabilityTheory.partialCoordMHKernel` is a Markov kernel when `ι` is finite, every
coordinate increment measure is a probability measure, `∑ S ∈ F, w S = 1`, and `f` is measurable.
-/
theorem isMarkovKernel_partialCoordMHKernel [Finite ι] (F : Finset (Finset ι))
    (w : Finset ι → ℝ≥0) (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hw : ∑ S ∈ F, w S = 1) {f : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f) (T : ℝ) :
    IsMarkovKernel (partialCoordMHKernel F w ν f T) := by
  have : IsMarkovKernel (blockMixtureProposal F w ν) :=
    isMarkovKernel_blockMixtureProposal F w ν hw
  exact isMarkovKernel_acceptRejectKernel _
    (measurable_uncurry_gibbsAcceptProb (hf.div_const T)) (gibbsAcceptProb_le_one _)

end General

private theorem gibbsAcceptProb_div_eq_targetRatioAcceptProb {ι : Type*}
    (f : EuclideanSpace ℝ ι → ℝ) (T : ℝ) :
    gibbsAcceptProb (fun x ↦ f x / T) =
      targetRatioAcceptProb (fun x ↦ ENNReal.ofReal (Real.exp (-f x / T))) := by
  ext x y
  rw [gibbsAcceptProb_eq_targetRatioAcceptProb]
  simp only [neg_div]

section ReversibilityAndInvariance

variable {ι : Type*} [Fintype ι]

/-- Detailed balance of `ProbabilityTheory.partialCoordMHKernel` with respect to the unnormalized
Boltzmann measure `volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-f x / T)))` for symmetric
finite coordinate increment measures and measurable `f`. -/
theorem isReversible_partialCoordMHKernel_withDensity (F : Finset (Finset ι))
    (w : Finset ι → ℝ≥0) (ν : ι → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)]
    (hsymm : ∀ i, (ν i).map (-·) = ν i) {f : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f)
    (T : ℝ) :
    (partialCoordMHKernel F w ν f T).IsReversible
      (volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-f x / T)))) := by
  have : IsFiniteKernel (blockMixtureProposal F w ν) :=
    isFiniteKernel_blockMixtureProposal F w ν
  have hrev := isReversible_blockMixtureProposal_volume F w ν hsymm
  rw [partialCoordMHKernel_def, gibbsAcceptProb_div_eq_targetRatioAcceptProb]
  exact isReversible_acceptRejectKernel_withDensity hrev
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hf.neg.div_const T)))
    (fun _ ↦ ENNReal.ofReal_ne_top)

/-- Stationarity of the unnormalized Boltzmann measure under
`ProbabilityTheory.partialCoordMHKernel` when coordinate increments are symmetric probability
measures and `∑ S ∈ F, w S = 1`. -/
theorem invariant_partialCoordMHKernel_withDensity (F : Finset (Finset ι))
    (w : Finset ι → ℝ≥0) (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hw : ∑ S ∈ F, w S = 1) (hsymm : ∀ i, (ν i).map (-·) = ν i) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : Measurable f) (T : ℝ) :
    (partialCoordMHKernel F w ν f T).Invariant
      (volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-f x / T)))) := by
  have : IsMarkovKernel (partialCoordMHKernel F w ν f T) :=
    isMarkovKernel_partialCoordMHKernel F w ν hw hf T
  exact (isReversible_partialCoordMHKernel_withDensity F w ν hsymm hf T).invariant

/-- Detailed balance of `ProbabilityTheory.partialCoordMHKernel` with respect to
`normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-f x / T)))` for symmetric
finite coordinate increment measures and measurable `f`. -/
theorem isReversible_partialCoordMHKernel_normalizedDensityMeasure (F : Finset (Finset ι))
    (w : Finset ι → ℝ≥0) (ν : ι → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)]
    (hsymm : ∀ i, (ν i).map (-·) = ν i) {f : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f)
    (T : ℝ) :
    (partialCoordMHKernel F w ν f T).IsReversible
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-f x / T)))) := by
  rw [normalizedDensityMeasure_def]
  exact isReversible_smul_measure
    (isReversible_partialCoordMHKernel_withDensity F w ν hsymm hf T) _

/-- Stationarity of `normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-f x / T)))`
under `ProbabilityTheory.partialCoordMHKernel` when coordinate increments are symmetric probability
measures and `∑ S ∈ F, w S = 1`. -/
theorem invariant_partialCoordMHKernel_normalizedDensityMeasure (F : Finset (Finset ι))
    (w : Finset ι → ℝ≥0) (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hw : ∑ S ∈ F, w S = 1) (hsymm : ∀ i, (ν i).map (-·) = ν i) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : Measurable f) (T : ℝ) :
    (partialCoordMHKernel F w ν f T).Invariant
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-f x / T)))) := by
  have : IsMarkovKernel (partialCoordMHKernel F w ν f T) :=
    isMarkovKernel_partialCoordMHKernel F w ν hw hf T
  exact (isReversible_partialCoordMHKernel_normalizedDensityMeasure F w ν hsymm hf T).invariant

/-- Detailed balance of `ProbabilityTheory.partialCoordMHKernel` with respect to
`ProbabilityTheory.boltzmannTempMeasure volume f T` for symmetric finite coordinate increment
measures and measurable `f`. -/
theorem isReversible_partialCoordMHKernel_boltzmannTempMeasure (F : Finset (Finset ι))
    (w : Finset ι → ℝ≥0) (ν : ι → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)]
    (hsymm : ∀ i, (ν i).map (-·) = ν i) {f : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f)
    (T : ℝ) :
    (partialCoordMHKernel F w ν f T).IsReversible (boltzmannTempMeasure volume f T) := by
  rw [boltzmannTempMeasure_def]
  simp_rw [boltzmannUnnormDensity_apply]
  exact isReversible_partialCoordMHKernel_normalizedDensityMeasure F w ν hsymm hf T

/-- Stationarity of `ProbabilityTheory.boltzmannTempMeasure volume f T` under
`ProbabilityTheory.partialCoordMHKernel` when coordinate increments are symmetric probability
measures and `∑ S ∈ F, w S = 1`. -/
theorem invariant_partialCoordMHKernel_boltzmannTempMeasure (F : Finset (Finset ι))
    (w : Finset ι → ℝ≥0) (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hw : ∑ S ∈ F, w S = 1) (hsymm : ∀ i, (ν i).map (-·) = ν i) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : Measurable f) (T : ℝ) :
    (partialCoordMHKernel F w ν f T).Invariant (boltzmannTempMeasure volume f T) := by
  rw [boltzmannTempMeasure_def]
  simp_rw [boltzmannUnnormDensity_apply]
  exact invariant_partialCoordMHKernel_normalizedDensityMeasure F w ν hw hsymm hf T

end ReversibilityAndInvariance

section GaussianSpecialization

/-- Coordinatewise centered Gaussian increment family $\nu_i = \mathcal{N}(0, \sigma^2)$. -/
def gaussianCoordMeasures {ι : Type*} (σ : ℝ) : ι → Measure ℝ :=
  fun _ ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))

/-- Definitional unfolding of `ProbabilityTheory.gaussianCoordMeasures`. -/
theorem gaussianCoordMeasures_def {ι : Type*} (σ : ℝ) :
    gaussianCoordMeasures (ι := ι) σ =
      fun _ ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.gaussianCoordMeasures`. -/
@[simp, grind =]
theorem gaussianCoordMeasures_apply {ι : Type*} (σ : ℝ) (i : ι) :
    gaussianCoordMeasures (ι := ι) σ i =
      gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by rfl

/-- Every coordinate law in `ProbabilityTheory.gaussianCoordMeasures` is a probability measure. -/
instance instIsProbabilityMeasureGaussianCoordMeasures {ι : Type*} (σ : ℝ) (i : ι) :
    IsProbabilityMeasure (gaussianCoordMeasures (ι := ι) σ i) := by
  rw [gaussianCoordMeasures_apply]
  exact inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))))

/-- Every coordinate law in `ProbabilityTheory.gaussianCoordMeasures` is symmetric under negation.
-/
theorem gaussianCoordMeasures_map_neg {ι : Type*} (σ : ℝ) (i : ι) :
    (gaussianCoordMeasures (ι := ι) σ i).map (-·) = gaussianCoordMeasures (ι := ι) σ i := by
  rw [gaussianCoordMeasures_apply]
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  change (gaussianReal 0 v).map (-·) = gaussianReal 0 v
  exact IsGaussian.map_neg_eq_self (gaussianReal 0 v) (by simp [integral_id_gaussianReal])

/-- Gaussian partial-coordinate Metropolis–Hastings is a Markov kernel when `∑ S ∈ F, w S = 1` and
`f` is measurable. -/
theorem isMarkovKernel_partialCoordMHKernel_gaussian {ι : Type*} [Finite ι]
    (F : Finset (Finset ι)) (w : Finset ι → ℝ≥0) (σ : ℝ) (hw : ∑ S ∈ F, w S = 1)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f) (T : ℝ) :
    IsMarkovKernel (partialCoordMHKernel F w (gaussianCoordMeasures σ) f T) := by
  exact isMarkovKernel_partialCoordMHKernel F w (gaussianCoordMeasures σ) hw hf T

/-- Gaussian partial-coordinate Metropolis–Hastings is reversible with respect to
`normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-f x / T)))` for measurable
`f`. -/
theorem isReversible_partialCoordMHKernel_gaussian_normalizedDensityMeasure {ι : Type*}
    [Fintype ι] (F : Finset (Finset ι)) (w : Finset ι → ℝ≥0) (σ : ℝ)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f) (T : ℝ) :
    (partialCoordMHKernel F w (gaussianCoordMeasures σ) f T).IsReversible
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-f x / T)))) := by
  exact isReversible_partialCoordMHKernel_normalizedDensityMeasure F w (gaussianCoordMeasures σ)
    (gaussianCoordMeasures_map_neg σ) hf T

/-- Gaussian partial-coordinate Metropolis–Hastings leaves
`normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-f x / T)))` invariant when
`∑ S ∈ F, w S = 1` and `f` is measurable. -/
theorem invariant_partialCoordMHKernel_gaussian_normalizedDensityMeasure {ι : Type*}
    [Fintype ι] (F : Finset (Finset ι)) (w : Finset ι → ℝ≥0) (σ : ℝ)
    (hw : ∑ S ∈ F, w S = 1) {f : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f) (T : ℝ) :
    (partialCoordMHKernel F w (gaussianCoordMeasures σ) f T).Invariant
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-f x / T)))) := by
  exact invariant_partialCoordMHKernel_normalizedDensityMeasure F w (gaussianCoordMeasures σ) hw
    (gaussianCoordMeasures_map_neg σ) hf T

/-- Gaussian partial-coordinate Metropolis–Hastings is reversible with respect to
`ProbabilityTheory.boltzmannTempMeasure volume f T` for measurable `f`. -/
theorem isReversible_partialCoordMHKernel_gaussian_boltzmannTempMeasure {ι : Type*}
    [Fintype ι] (F : Finset (Finset ι)) (w : Finset ι → ℝ≥0) (σ : ℝ)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f) (T : ℝ) :
    (partialCoordMHKernel F w (gaussianCoordMeasures σ) f T).IsReversible
      (boltzmannTempMeasure volume f T) := by
  exact isReversible_partialCoordMHKernel_boltzmannTempMeasure F w (gaussianCoordMeasures σ)
    (gaussianCoordMeasures_map_neg σ) hf T

/-- Gaussian partial-coordinate Metropolis–Hastings leaves
`ProbabilityTheory.boltzmannTempMeasure volume f T` invariant when `∑ S ∈ F, w S = 1` and `f` is
measurable. -/
theorem invariant_partialCoordMHKernel_gaussian_boltzmannTempMeasure {ι : Type*}
    [Fintype ι] (F : Finset (Finset ι)) (w : Finset ι → ℝ≥0) (σ : ℝ)
    (hw : ∑ S ∈ F, w S = 1) {f : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f) (T : ℝ) :
    (partialCoordMHKernel F w (gaussianCoordMeasures σ) f T).Invariant
      (boltzmannTempMeasure volume f T) := by
  exact invariant_partialCoordMHKernel_boltzmannTempMeasure F w (gaussianCoordMeasures σ) hw
    (gaussianCoordMeasures_map_neg σ) hf T

end GaussianSpecialization

end PartialCoordMH

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma stdGaussian_fin2_eq_normalized_boltzmann :
    normalizedDensityMeasure volume
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2 / 2) / 1))) =
      stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
  let p : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2 / 2) / 1))
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  have hstd := TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin 2)
  have hp_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      ENNReal.ofReal
        ((2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) =
        ENNReal.ofReal c * p x := fun x ↦ by
    rw [← ENNReal.ofReal_mul hc_pos.le]
    congr 2; ring_nf
  have hp_meas : Measurable p := by fun_prop
  have h1 : (stdGaussian (EuclideanSpace ℝ (Fin 2))) Set.univ = 1 := measure_univ
  rw [hstd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hZ : ∫⁻ x, p x ∂volume = ENNReal.ofReal (c⁻¹) := by
    have h1' : ENNReal.ofReal c * ∫⁻ x, p x ∂volume = 1 := by
      simpa only [hp_eq, lintegral_const_mul _ hp_meas] using h1
    calc
      ∫⁻ x, p x ∂volume
        = ENNReal.ofReal (c⁻¹) * (ENNReal.ofReal c * ∫⁻ x, p x ∂volume) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le),
            inv_mul_cancel₀ hc_pos.ne', ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal (c⁻¹) := by rw [h1', mul_one]
  rw [normalizedDensityMeasure_def, hstd]
  change (∫⁻ x, p x ∂volume)⁻¹ • volume.withDensity p = _
  rw [hZ, ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hc_pos), inv_inv,
    ← withDensity_smul _ hp_meas]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, ← hp_eq]

/-- **Planar Gaussian single-coordinate MH Markov witness**: on `EuclideanSpace ℝ (Fin 2)` with
$d = 1$, uniform subset weights, unit Gaussian coordinate increments, quadratic potential
$f(x) = \|x\|^2 / 2$, and $T = 1$, `partialCoordMHKernel` is a Markov kernel. -/
theorem isMarkovKernel_fin2_gaussian_partialCoordMH :
    IsMarkovKernel (partialCoordMHKernel
      (Finset.powersetCard 1 (Finset.univ : Finset (Fin 2)))
      (uniformSubsetWeights 1) (gaussianCoordMeasures 1)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) 1) := by
  exact isMarkovKernel_partialCoordMHKernel_gaussian _ _ 1
    (sum_powersetCard_uniformSubsetWeights (by decide))
    ((continuous_norm.pow 2).div_const 2).measurable 1

/-- Reversibility of the `Fin 2`, `d = 1` Gaussian partial-coordinate MH kernel with respect to
`stdGaussian (EuclideanSpace ℝ (Fin 2))`. -/
theorem isReversible_fin2_gaussian_partialCoordMH :
    (partialCoordMHKernel
      (Finset.powersetCard 1 (Finset.univ : Finset (Fin 2)))
      (uniformSubsetWeights 1) (gaussianCoordMeasures 1)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) 1).IsReversible
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  rw [← stdGaussian_fin2_eq_normalized_boltzmann]
  exact isReversible_partialCoordMHKernel_gaussian_normalizedDensityMeasure _ _ 1
    ((continuous_norm.pow 2).div_const 2).measurable 1

/-- Stationarity of `stdGaussian (EuclideanSpace ℝ (Fin 2))` under the `Fin 2`, `d = 1` Gaussian
partial-coordinate MH kernel. -/
theorem invariant_fin2_gaussian_partialCoordMH :
    (partialCoordMHKernel
      (Finset.powersetCard 1 (Finset.univ : Finset (Fin 2)))
      (uniformSubsetWeights 1) (gaussianCoordMeasures 1)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) 1).Invariant
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  have : IsMarkovKernel (partialCoordMHKernel
      (Finset.powersetCard 1 (Finset.univ : Finset (Fin 2)))
      (uniformSubsetWeights 1) (gaussianCoordMeasures 1)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) 1) :=
    isMarkovKernel_fin2_gaussian_partialCoordMH
  exact isReversible_fin2_gaussian_partialCoordMH.invariant

/-- **Sharpness witness (symmetry required for Lebesgue reversibility)**: for the asymmetric
point-mass increment $\nu = \delta_1$ on `EuclideanSpace ℝ (Fin 1)`, `blockSubsetProposal` is not
`volume`-reversible. -/
theorem not_isReversible_blockSubsetProposal_asymmetric :
    let ν : Fin 1 → Measure ℝ := fun _ ↦ Measure.dirac 1
    ¬ (blockSubsetProposal (Finset.univ : Finset (Fin 1)) ν).IsReversible
        (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
  intro ν hrev
  have : ∀ i : Fin 1, IsProbabilityMeasure (ν i) := fun _ ↦ inferInstance
  let A : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
  let B : Set (EuclideanSpace ℝ (Fin 1)) := {x | 1 ≤ x 0 ∧ x 0 ≤ 2}
  have hA : MeasurableSet A :=
    (measurableSet_le measurable_const
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable).inter
      (measurableSet_le (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
        measurable_const)
  have hB : MeasurableSet B :=
    (measurableSet_le measurable_const
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable).inter
      (measurableSet_le (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
        measurable_const)
  have hdirac_pi :
      Measure.pi (fun _ : (Finset.univ : Finset (Fin 1)) ↦ (Measure.dirac 1 : Measure ℝ)) =
        Measure.dirac (fun _ ↦ 1) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    by_cases h1 : (fun _ : (Finset.univ : Finset (Fin 1)) ↦ (1 : ℝ)) ∈ Set.pi Set.univ s
    · rw [Set.indicator_of_mem h1, Pi.one_apply]
      exact (Finset.prod_eq_one fun i _ ↦ by
        rw [Measure.dirac_apply_of_mem (Set.mem_univ_pi.mp h1 i)]).symm
    · rw [Set.indicator_of_notMem h1]
      obtain ⟨i, hi⟩ := not_forall.mp (mt Set.mem_univ_pi.mpr h1)
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi])).symm
  have hLHS : ∫⁻ x in A, blockSubsetProposal Finset.univ ν x B ∂volume = volume A := by
    have hpt : ∀ x ∈ A, blockSubsetProposal Finset.univ ν x B = 1 := fun x hx ↦ by
      rw [blockSubsetProposal_apply' Finset.univ ν x hB, hdirac_pi,
        Measure.dirac_apply' _ (hB.preimage (measurable_blockCoordUpdate_right _ _))]
      have hmem : (fun _ : (Finset.univ : Finset (Fin 1)) ↦ (1 : ℝ)) ∈
          blockCoordUpdate Finset.univ x ⁻¹' B := by
        simp only [Set.mem_preimage, B, Set.mem_ofPred_eq]
        rw [blockCoordUpdate_apply_mem _ _ (Finset.mem_univ (0 : Fin 1))]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp [hmem]
    rw [setLIntegral_congr_fun hA hpt, setLIntegral_one]
  have hRHS : ∫⁻ x in B, blockSubsetProposal Finset.univ ν x A ∂volume = 0 := by
    have hpt : ∀ x ∈ B, blockSubsetProposal Finset.univ ν x A = 0 := fun x hx ↦ by
      rw [blockSubsetProposal_apply' Finset.univ ν x hA, hdirac_pi,
        Measure.dirac_apply' _ (hA.preimage (measurable_blockCoordUpdate_right _ _))]
      have hnmem : (fun _ : (Finset.univ : Finset (Fin 1)) ↦ (1 : ℝ)) ∉
          blockCoordUpdate Finset.univ x ⁻¹' A := by
        simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, not_and, not_le]
        rw [blockCoordUpdate_apply_mem _ _ (Finset.mem_univ (0 : Fin 1))]
        intro _; linarith [hx.1]
      simp [hnmem]
    rw [setLIntegral_congr_fun hB hpt, lintegral_zero]
  have heq := hrev hA hB
  rw [hLHS, hRHS] at heq
  have hvol_pos : (0 : ℝ≥0∞) < volume A := by
    rw [← (PiLp.volume_preserving_toLp (Fin 1)).map_eq,
      Measure.map_apply (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable hA]
    have hpre : (WithLp.toLp 2 ⁻¹' A) = Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) := by
      ext y
      simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
      exact ⟨fun h i ↦ Fin.fin_one_eq_zero i ▸ h, fun h ↦ h 0⟩
    rw [hpre, MeasureTheory.volume_pi_pi]
    norm_num
  exact hvol_pos.ne' heq

end Witnesses

end ProbabilityTheory
