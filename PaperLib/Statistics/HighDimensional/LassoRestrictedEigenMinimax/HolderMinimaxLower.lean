module

public import PaperLib.Statistics.HighDimensional.LassoRestrictedEigenMinimax.FanoAssouadMinimax
public import PaperLib.Statistics.Nonparametric.HolderSmoothness
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.Statistics.HighDimensional.SparsePacking
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Tsybakov Hölder Nonparametric Regression Model and Minimax Lower Bounds

Nonparametric regression model, squared $L^2([0, 1]^d)$ loss, exact Kullback–Leibler divergence
identity, and all-order Tsybakov–Varshamov–Gilbert minimax lower bounds over the `(β, Kβ)`-Hölder
smoothness ball `holderBall d β Kβ` on `EuclideanSpace.closedUnitCube d` under i.i.d. uniform
covariates and additive Gaussian noise `N(0, σ²)`:

1. **Model, $L^2$ loss, and exact KL formula**: `holderBall`, `holderRegressionFamily`,
   `holderL2Loss`, `klDiv_holderRegressionFamily_eq`, and `klDiv_holderRegressionFamily_le`.
2. **All-order Tsybakov–Varshamov–Gilbert lower bound (`β > 0`)**: smooth compactly supported
   bumps on a `2h`-separated hypercube grid paired with binary Varshamov–Gilbert packing and
   Fano's inequality (`tsybakovHolder_varshamovGilbert_lowerBound`,
   `tsybakovHolder_varshamovGilbert_lowerBound_rate`).

All results are verified under standard Lean axioms.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal BigOperators ContDiff Topology

namespace Statistics.SnellQuantileLassoMinimax

/-! ### Section 1: Hölder Ball, Regression Model, L² Loss, and KL Divergence -/

section HolderRegressionModel

/-- The `(β, Kβ)`-Hölder smoothness ball of measurable regression functions on
`EuclideanSpace.closedUnitCube d`. -/
def holderBall (d : ℕ) (β Kβ : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | Measurable f ∧ ProbabilityTheory.IsHolderSmoothOn β Kβ f (EuclideanSpace.closedUnitCube d)}

/-- Definitional unfolding of `holderBall`. -/
theorem holderBall_def (d : ℕ) (β Kβ : ℝ) : holderBall d β Kβ =
    {f | Measurable f ∧
      ProbabilityTheory.IsHolderSmoothOn β Kβ f (EuclideanSpace.closedUnitCube d)} := by rfl

/-- Membership characterization for `holderBall`. -/
@[simp, grind =] theorem mem_holderBall {d : ℕ} {β Kβ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ holderBall d β Kβ ↔
      Measurable f ∧
        ProbabilityTheory.IsHolderSmoothOn β Kβ f (EuclideanSpace.closedUnitCube d) := Iff.rfl

/-- Every constant function lies in `holderBall d β Kβ` for `0 < β` and `0 ≤ Kβ`. -/
theorem const_mem_holderBall (d : ℕ) {β Kβ : ℝ} (hβ : 0 < β) (hKβ : 0 ≤ Kβ) (c : ℝ) :
    (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) ∈ holderBall d β Kβ :=
  ⟨measurable_const, ProbabilityTheory.isHolderSmoothOn_const hβ hKβ c _⟩

/-- Monotonicity of `holderBall` in the Hölder radius `Kβ`. -/
theorem holderBall_mono_const (d : ℕ) {β K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) :
    holderBall d β K₁ ⊆ holderBall d β K₂ := fun _ hf ↦ ⟨hf.1, hf.2.mono_const hK⟩

/-- The `n`-sample nonparametric regression law of i.i.d. pairs `(X_i, f(X_i) + ε_i)` with
`X_i ~ Unif([0, 1]^d)` and independent `ε_i ~ N(0, σ²)`. -/
def holderRegressionFamily (d : ℕ) (σ : ℝ) (n : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
  ((Measure.pi fun _ : Fin n ↦
      (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (EuclideanSpace.closedUnitCube d)).prod
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)).map
    fun p i ↦ (p.1 i, f (p.1 i) + p.2 i)

/-- Definitional unfolding of `holderRegressionFamily`. -/
theorem holderRegressionFamily_def (d : ℕ) (σ : ℝ) (n : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    holderRegressionFamily d σ n f =
      ((Measure.pi fun _ : Fin n ↦
          (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
            (EuclideanSpace.closedUnitCube d)).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)).map
        fun p i ↦ (p.1 i, f (p.1 i) + p.2 i) := by rfl

private lemma isProb_cube (d : ℕ) :
    IsProbabilityMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (EuclideanSpace.closedUnitCube d)) :=
  ⟨by rw [Measure.restrict_apply_univ, EuclideanSpace.volume_closedUnitCube]⟩

private lemma isProb_pi' {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (Measure.pi μ) := ⟨by rw [Measure.pi_univ]; simp⟩

private lemma lintegral_finset_sum' {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measurable_regSampleMap (d n : ℕ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) :
    Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ↦
      fun i : Fin n ↦ (p.1 i, f (p.1 i) + p.2 i) :=
  measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((hf.comp ((measurable_pi_apply i).comp measurable_fst)).add
        ((measurable_pi_apply i).comp measurable_snd))

/-- Evaluation of `holderRegressionFamily` on a measurable set. -/
theorem holderRegressionFamily_apply (d : ℕ) (σ : ℝ) (n : ℕ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) {s : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)} (hs : MeasurableSet s) :
    holderRegressionFamily d σ n f s =
      ((Measure.pi fun _ : Fin n ↦
          (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
            (EuclideanSpace.closedUnitCube d)).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩))
        ((fun p i ↦ (p.1 i, f (p.1 i) + p.2 i)) ⁻¹' s) := by
  rw [holderRegressionFamily_def, Measure.map_apply (measurable_regSampleMap d n hf) hs]

/-- `holderRegressionFamily d σ n f` is a probability measure whenever `f` is measurable. -/
theorem isProbabilityMeasure_holderRegressionFamily (d : ℕ) (σ : ℝ) (n : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    IsProbabilityMeasure (holderRegressionFamily d σ n f) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have := isProb_cube d
  have := isProb_pi' (fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
    (EuclideanSpace.closedUnitCube d))
  have : ∀ _ : Fin n, IsProbabilityMeasure (gaussianReal 0 v) :=
    fun _ ↦ instIsProbabilityMeasureGaussianReal 0 v
  have := isProb_pi' (fun _ : Fin n ↦ gaussianReal 0 v)
  exact ⟨by rw [holderRegressionFamily_def,
    Measure.map_apply (measurable_regSampleMap d n hf) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Squared $L^2([0, 1]^d)$ loss in `ℝ≥0∞`, returning `⊤` when `f - g` is not a.e.-measurable
on `EuclideanSpace.closedUnitCube d`. -/
def holderL2Loss (d : ℕ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  @ite _ (AEMeasurable (fun x ↦ f x - g x)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (EuclideanSpace.closedUnitCube d)))
    (Classical.propDecidable _)
    (∫⁻ x in EuclideanSpace.closedUnitCube d, ENNReal.ofReal ((f x - g x) ^ 2)) ⊤

/-- Definitional unfolding of `holderL2Loss`. -/
theorem holderL2Loss_def (d : ℕ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    holderL2Loss d f g =
      @ite _ (AEMeasurable (fun x ↦ f x - g x)
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
            (EuclideanSpace.closedUnitCube d)))
        (Classical.propDecidable _)
        (∫⁻ x in EuclideanSpace.closedUnitCube d, ENNReal.ofReal ((f x - g x) ^ 2)) ⊤ := by rfl

/-- Evaluation of `holderL2Loss` when `f - g` is a.e.-measurable on `closedUnitCube d`. -/
theorem holderL2Loss_of_aemeasurable (d : ℕ) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : AEMeasurable (fun x ↦ f x - g x)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (EuclideanSpace.closedUnitCube d))) :
    holderL2Loss d f g =
      ∫⁻ x in EuclideanSpace.closedUnitCube d, ENNReal.ofReal ((f x - g x) ^ 2) := by
  classical
  rw [holderL2Loss_def]
  exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hm h

/-- Zero self-loss for `holderL2Loss`. -/
@[simp, grind =] theorem holderL2Loss_self (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    holderL2Loss d f f = 0 := by
  have h : (fun x : EuclideanSpace ℝ (Fin d) ↦ f x - f x) = fun _ ↦ 0 := by ext; ring
  rw [holderL2Loss_of_aemeasurable d (h ▸ aemeasurable_const)]; simp

/-- Symmetry of `holderL2Loss`. -/
theorem holderL2Loss_comm (d : ℕ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    holderL2Loss d f g = holderL2Loss d g f := by
  classical
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (EuclideanSpace.closedUnitCube d)
  have hiff : AEMeasurable (fun x ↦ f x - g x) μ ↔ AEMeasurable (fun x ↦ g x - f x) μ :=
    ⟨fun h ↦ (show (fun x ↦ g x - f x) = fun x ↦ -(f x - g x) from funext fun _ ↦ by ring) ▸ h.neg,
     fun h ↦ (show (fun x ↦ f x - g x) = fun x ↦ -(g x - f x) from funext fun _ ↦ by ring) ▸ h.neg⟩
  rw [holderL2Loss_def, holderL2Loss_def]
  split_ifs with h1 h2 h2
  · exact lintegral_congr fun x ↦ congrArg ENNReal.ofReal (by ring)
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-- When `f - g` is a.e.-measurable and `(f - g) ^ 2` is integrable on `closedUnitCube d`,
`holderL2Loss d f g` equals `ENNReal.ofReal (∫ x in closedUnitCube d, (f x - g x) ^ 2)`. -/
theorem holderL2Loss_eq_ofReal_integral (d : ℕ) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : AEMeasurable (fun x ↦ f x - g x)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (EuclideanSpace.closedUnitCube d)))
    (hint : IntegrableOn (fun x ↦ (f x - g x) ^ 2) (EuclideanSpace.closedUnitCube d) volume) :
    holderL2Loss d f g =
      ENNReal.ofReal (∫ x in EuclideanSpace.closedUnitCube d, (f x - g x) ^ 2) := by
  rw [holderL2Loss_of_aemeasurable d hm]
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm

/-- Quasi-triangle separation inequality for `holderL2Loss`: unconditionally for all functions
`f₁, f₂, g`, `holderL2Loss d f₁ f₂ ≤ 4 * max (holderL2Loss d f₁ g) (holderL2Loss d f₂ g)`. -/
theorem holderL2Loss_le_four_mul_max (d : ℕ) (f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ) :
    holderL2Loss d f₁ f₂ ≤ 4 * max (holderL2Loss d f₁ g) (holderL2Loss d f₂ g) := by
  classical
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (EuclideanSpace.closedUnitCube d)
  by_cases h1 : AEMeasurable (fun x ↦ f₁ x - g x) μ
  · by_cases h2 : AEMeasurable (fun x ↦ f₂ x - g x) μ
    · have h12 : AEMeasurable (fun x ↦ f₁ x - f₂ x) μ :=
        (show (fun x ↦ f₁ x - f₂ x) = fun x ↦ (f₁ x - g x) - (f₂ x - g x) from
          funext fun _ ↦ by ring) ▸ h1.sub h2
      rw [holderL2Loss_of_aemeasurable d h12, holderL2Loss_of_aemeasurable d h1,
        holderL2Loss_of_aemeasurable d h2]
      have hpw : ∀ x, ENNReal.ofReal ((f₁ x - f₂ x) ^ 2) ≤
          2 * ENNReal.ofReal ((f₁ x - g x) ^ 2) + 2 * ENNReal.ofReal ((f₂ x - g x) ^ 2) :=
            fun x ↦ by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (f₁ x + f₂ x - 2 * g x)])
      let I₁ := ∫⁻ x, ENNReal.ofReal ((f₁ x - g x) ^ 2) ∂μ
      let I₂ := ∫⁻ x, ENNReal.ofReal ((f₂ x - g x) ^ 2) ∂μ
      calc ∫⁻ x, ENNReal.ofReal ((f₁ x - f₂ x) ^ 2) ∂μ
          ≤ ∫⁻ x, (2 * ENNReal.ofReal ((f₁ x - g x) ^ 2) +
              2 * ENNReal.ofReal ((f₂ x - g x) ^ 2)) ∂μ := lintegral_mono hpw
        _ = 2 * I₁ + 2 * I₂ := by
            rw [lintegral_add_left' (((h1.pow_const 2).ennreal_ofReal).const_mul 2),
              lintegral_const_mul'' 2 (h1.pow_const 2).ennreal_ofReal,
              lintegral_const_mul'' 2 (h2.pow_const 2).ennreal_ofReal]
        _ ≤ 2 * max I₁ I₂ + 2 * max I₁ I₂ :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left I₁ I₂) bot_le)
              (mul_le_mul_of_nonneg_left (le_max_right I₁ I₂) bot_le)
        _ = 4 * max I₁ I₂ := by rw [← add_mul]; norm_num
    · rw [holderL2Loss_def d f₂ g]; split_ifs with h; · exact absurd h h2
      rw [max_eq_right le_top, ENNReal.mul_top (by norm_num)]; exact le_top
  · rw [holderL2Loss_def d f₁ g]; split_ifs with h; · exact absurd h h1
    rw [max_eq_left le_top, ENNReal.mul_top (by norm_num)]; exact le_top

private lemma klDiv_map_measurableEquiv' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable,
    show (⇑e.symm ∘ ⇑e) = id from funext e.left_inv, Measure.map_id, Measure.map_id] at h

private lemma map_pi_gaussianReal_add {n : ℕ} (μ : Fin n → ℝ) (v : ℝ≥0) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 v).map (fun ε i ↦ μ i + ε i) =
      Measure.pi fun i : Fin n ↦ gaussianReal (μ i) v := by
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  have hm : Measurable fun (ε : Fin n → ℝ) (i : Fin n) ↦ μ i + ε i :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.add (measurable_pi_apply i)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),
    show (fun ε i ↦ μ i + ε i) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i ↦ (fun e ↦ μ i + e) ⁻¹' s i by ext ε; simp, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hm1 : Measurable fun e : ℝ ↦ μ i + e := measurable_const.add measurable_id
  rw [← Measure.map_apply hm1 (hs i), gaussianReal_map_const_add, zero_add]

/-- Exact Kullback–Leibler divergence between two `n`-sample nonparametric regression laws with
noise level `0 < σ` and measurable mean functions `f, g` whose squared difference is integrable
on `EuclideanSpace.closedUnitCube d`. -/
theorem klDiv_holderRegressionFamily_eq (d : ℕ) {σ : ℝ} (hσ : 0 < σ) (n : ℕ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hint : IntegrableOn (fun x ↦ (f x - g x) ^ 2) (EuclideanSpace.closedUnitCube d) volume) :
    klDiv (holderRegressionFamily d σ n f) (holderRegressionFamily d σ n g) =
      ENNReal.ofReal ((n : ℝ) / (2 * σ ^ 2) *
        ∫ x in EuclideanSpace.closedUnitCube d, (f x - g x) ^ 2) := by
  let μX : Measure (EuclideanSpace ℝ (Fin d)) :=
    (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (EuclideanSpace.closedUnitCube d)
  have : IsProbabilityMeasure μX := isProb_cube d
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ by have : σ ^ 2 = 0 := congrArg NNReal.toReal h; nlinarith
  let μXn : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ μX
  let νn : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 v
  have : IsProbabilityMeasure μXn := isProb_pi' _
  have : ∀ _ : Fin n, IsProbabilityMeasure (gaussianReal 0 v) := fun _ ↦ inferInstance
  have : IsProbabilityMeasure νn := isProb_pi' _
  let K : (EuclideanSpace ℝ (Fin d) → ℝ) → Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (Fin n → ℝ) :=
    fun h ↦ (Kernel.id ×ₖ Kernel.const _ νn).map fun p i ↦ h (p.1 i) + p.2 i
  have hK_m : ∀ (h : EuclideanSpace ℝ (Fin d) → ℝ), Measurable h →
      Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ↦
        fun i : Fin n ↦ h (p.1 i) + p.2 i := fun _ hh ↦ measurable_pi_iff.mpr fun i ↦
    (hh.comp ((measurable_pi_apply i).comp measurable_fst)).add
      ((measurable_pi_apply i).comp measurable_snd)
  have hK_ap : ∀ (h : EuclideanSpace ℝ (Fin d) → ℝ) (hh : Measurable h) (x),
      K h x = Measure.pi fun i : Fin n ↦ gaussianReal (h (x i)) v := fun h hh x ↦ by
    dsimp only [K]
    rw [Kernel.map_apply _ (hK_m h hh), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      ← map_pi_gaussianReal_add (fun i ↦ h (x i)) v]
    ext s hs
    have h1 : Measurable fun (ε : Fin n → ℝ) (i : Fin n) ↦ h (x i) + ε i :=
      measurable_pi_iff.mpr fun i ↦ measurable_const.add (measurable_pi_apply i)
    rw [Measure.map_apply (hK_m h hh) hs, Measure.map_apply h1 hs,
      Measure.prod_apply ((hK_m h hh) hs)]
    simp only [lintegral_dirac]; rfl
  have hK_mk : ∀ (h : EuclideanSpace ℝ (Fin d) → ℝ) (hh : Measurable h), IsMarkovKernel (K h) :=
    fun h hh ↦ ⟨fun x ↦ by
      rw [hK_ap h hh x]
      have : ∀ i : Fin n, IsProbabilityMeasure (gaussianReal (h (x i)) v) := fun _ ↦ inferInstance
      exact isProb_pi' _⟩
  let Φ : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)) ≃ᵐ
      (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    { toFun := fun p i ↦ (p.1 i, p.2 i), invFun := fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_iff.mpr fun i ↦
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)
      measurable_invFun := (measurable_pi_iff.mpr fun i ↦
        measurable_fst.comp (measurable_pi_apply i)).prodMk
        (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)) }
  have hlaw : ∀ (h : EuclideanSpace ℝ (Fin d) → ℝ) (hh : Measurable h),
      holderRegressionFamily d σ n h = (μXn ⊗ₘ K h).map Φ := fun h hh ↦ by
    have := hK_mk h hh; ext s hs
    rw [holderRegressionFamily_apply d σ n hh hs, Measure.map_apply Φ.measurable hs,
      Measure.compProd_apply (Φ.measurable hs)]
    change (μXn.prod νn) ((fun p i ↦ (p.1 i, h (p.1 i) + p.2 i)) ⁻¹' s) = _
    rw [Measure.prod_apply ((measurable_regSampleMap d n hh) hs)]
    refine lintegral_congr fun x ↦ ?_
    have h1 : Measurable fun (ε : Fin n → ℝ) (i : Fin n) ↦ h (x i) + ε i :=
      measurable_pi_iff.mpr fun i ↦ measurable_const.add (measurable_pi_apply i)
    rw [hK_ap h hh x, ← map_pi_gaussianReal_add (fun i ↦ h (x i)) v,
      Measure.map_apply h1 (measurable_prodMk_left (Φ.measurable hs))]; rfl
  have := hK_mk f hf; have := hK_mk g hg
  rw [hlaw f hf, hlaw g hg, klDiv_map_measurableEquiv' Φ, TauCeti.klDiv_compProd_right]
  have hcongr : ∀ x, klDiv (K f x) (K g x) =
      ∑ i : Fin n, ENNReal.ofReal ((f (x i) - g (x i)) ^ 2 / (2 * σ ^ 2)) := fun x ↦ by
    rw [hK_ap f hf x, hK_ap g hg x,
      InformationTheory.klDiv_pi_gaussianReal _ _ (fun _ ↦ hv) (fun _ ↦ hv)]
    have hv_ne : (v : ℝ) ≠ 0 := by exact_mod_cast hv
    rw [show 2⁻¹ * ∑ i : Fin n, (Real.log ((v : ℝ) / v) +
        ((v : ℝ) + (f (x i) - g (x i)) ^ 2) / v - 1) =
        ∑ i : Fin n, (f (x i) - g (x i)) ^ 2 / (2 * σ ^ 2) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_self hv_ne, Real.log_one, zero_add]
      change 2⁻¹ * ((σ ^ 2 + (f (x i) - g (x i)) ^ 2) / σ ^ 2 - 1) = _
      field_simp [hσ.ne']; ring, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  simp_rw [hcongr]
  rw [lintegral_finset_sum' μXn Finset.univ
    (f := fun i x ↦ ENNReal.ofReal ((f (x i) - g (x i)) ^ 2 / (2 * σ ^ 2)))
    fun i _ ↦ ENNReal.measurable_ofReal.comp
      ((((hf.comp (measurable_pi_apply i)).sub
        (hg.comp (measurable_pi_apply i))).pow_const 2).div_const (2 * σ ^ 2))]
  have heach : ∀ i : Fin n,
      ∫⁻ x, ENNReal.ofReal ((f (x i) - g (x i)) ^ 2 / (2 * σ ^ 2)) ∂μXn =
        ENNReal.ofReal ((1 / (2 * σ ^ 2)) *
          ∫ u in EuclideanSpace.closedUnitCube d, (f u - g u) ^ 2) := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ μX) i
    dsimp only [μXn]
    have hmg : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal ((f u - g u) ^ 2 / (2 * σ ^ 2)) :=
      ENNReal.measurable_ofReal.comp (((hf.sub hg).pow_const 2).div_const (2 * σ ^ 2))
    rw [hmp.lintegral_comp hmg,
      ← ofReal_integral_eq_lintegral_ofReal (hint.div_const (2 * σ ^ 2))
        (Filter.Eventually.of_forall fun _ ↦ by positivity)]
    congr 1; rw [integral_div]; ring
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]; congr 1; ring

/-- Upper-bound form of `klDiv_holderRegressionFamily_eq`. -/
theorem klDiv_holderRegressionFamily_le (d : ℕ) {σ : ℝ} (hσ : 0 < σ) (n : ℕ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hint : IntegrableOn (fun x ↦ (f x - g x) ^ 2) (EuclideanSpace.closedUnitCube d) volume) :
    klDiv (holderRegressionFamily d σ n f) (holderRegressionFamily d σ n g) ≤
      ENNReal.ofReal ((n : ℝ) / (2 * σ ^ 2) *
        ∫ x in EuclideanSpace.closedUnitCube d, (f x - g x) ^ 2) :=
  (klDiv_holderRegressionFamily_eq d hσ n hf hg hint).le

end HolderRegressionModel

/-! ### Section 2: Smooth Bump Construction and Tsybakov–Varshamov–Gilbert Lower Bound -/

section TsybakovLowerBound

private lemma card_boolHammingBall_eq (M : ℕ) (u : Fin M → Bool) (r : ℕ) :
    (Finset.univ.filter fun v : Fin M → Bool ↦ hammingDist u v ≤ r).card =
      ∑ k ∈ Finset.range (r + 1), M.choose k := by
  let diff : (Fin M → Bool) → Finset (Fin M) := fun v ↦ Finset.univ.filter fun i ↦ u i ≠ v i
  let flip : Finset (Fin M) → (Fin M → Bool) := fun S i ↦ if i ∈ S then !(u i) else u i
  have hbij : (Finset.univ.filter fun v : Fin M → Bool ↦ hammingDist u v ≤ r).card =
      (Finset.univ.filter fun S : Finset (Fin M) ↦ S.card ≤ r).card :=
    Finset.card_bij (fun v _ ↦ diff v)
      (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
      (fun v₁ _ v₂ _ heq ↦ funext fun i ↦ by
        have : u i ≠ v₁ i ↔ u i ≠ v₂ i := by simpa [diff] using Finset.ext_iff.mp heq i
        cases h0 : u i <;> cases h1 : v₁ i <;> cases h2 : v₂ i <;> simp_all)
      (fun S hS ↦ ⟨flip S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hds : diff (flip S) = S := by ext i; by_cases hi : i ∈ S <;> simp [diff, flip, hi]
        change (diff (flip S)).card ≤ r; rw [hds]; exact (Finset.mem_filter.mp hS).2⟩,
        by ext i; by_cases hi : i ∈ S <;> simp [diff, flip, hi]⟩)
  have hunion : (Finset.univ.filter fun S : Finset (Fin M) ↦ S.card ≤ r) =
      (Finset.range (r + 1)).biUnion fun k ↦
        Finset.powersetCard k (Finset.univ : Finset (Fin M)) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h ↦ ⟨S.card, Nat.lt_succ_of_le h, rfl⟩, fun ⟨k, hk, hc⟩ ↦ by omega⟩
  rw [hbij, hunion, Finset.card_biUnion fun k₁ _ k₂ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    exact fun S h1 h2 ↦
      hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma sum_choose_mul_two_rpow_le_two_pow (M : ℕ) :
    (∑ k ∈ Finset.range (M / 8 + 1), (M.choose k : ℝ)) * (2 : ℝ) ^ ((M : ℝ) / 8) ≤ (2 : ℝ) ^ M := by
  have hsum : (1 / 2 : ℝ) ^ (M / 8) * ∑ k ∈ Finset.range (M / 8 + 1), (M.choose k : ℝ) ≤
      (3 / 2 : ℝ) ^ M := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range (M / 8 + 1), (1 / 2 : ℝ) ^ (M / 8) * (M.choose k : ℝ)
        ≤ ∑ k ∈ Finset.range (M / 8 + 1), (1 / 2 : ℝ) ^ k * (M.choose k : ℝ) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by norm_num) (by norm_num)
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (Nat.cast_nonneg _)
      _ ≤ ∑ k ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ k * (M.choose k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ ↦ by positivity
      _ = (3 / 2 : ℝ) ^ M := by
          have h := add_pow (1 / 2 : ℝ) 1 M
          rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h
          rw [h]; exact Finset.sum_congr rfl fun k _ ↦ by simp only [one_pow, mul_one]
  have h2pow : (2 : ℝ) ^ (M / 8) ≤ (2 : ℝ) ^ ((M : ℝ) / 8) := by
    rw [← Real.rpow_natCast (2 : ℝ) (M / 8)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : (8 : ℝ) * ((M / 8 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 8 * (M / 8) ≤ M)
    linarith
  have hbase : (3 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    have h4 : ((3 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ (2 : ℝ) ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul zero_le_two]
      norm_num
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)) 2,
      sq_nonneg (((3 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 - 4),
      sq_nonneg ((3 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) - 2)]
  have hle1 : ∑ k ∈ Finset.range (M / 8 + 1), (M.choose k : ℝ) ≤
    (2 : ℝ) ^ (M / 8) * (3 / 2 : ℝ) ^ M := by
    have hinv : (2 : ℝ) ^ (M / 8) * (1 / 2 : ℝ) ^ (M / 8) = 1 := by rw [← mul_pow]; norm_num
    exact (show _ =
      (2 : ℝ) ^ (M / 8) * ((1 / 2 : ℝ) ^ (M / 8) * _) by rw [← mul_assoc, hinv, one_mul]).trans_le
      (mul_le_mul_of_nonneg_left hsum (by positivity))
  calc (∑ k ∈ Finset.range (M / 8 + 1), (M.choose k : ℝ)) * (2 : ℝ) ^ ((M : ℝ) / 8)
      ≤ ((2 : ℝ) ^ ((M : ℝ) / 8) * (3 / 2 : ℝ) ^ M) * (2 : ℝ) ^ ((M : ℝ) / 8) :=
        mul_le_mul_of_nonneg_right (hle1.trans (mul_le_mul_of_nonneg_right h2pow (by positivity)))
          (by positivity)
    _ = ((3 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ M := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) M, ← Real.rpow_mul zero_le_two,
          mul_right_comm, ← Real.rpow_add zero_lt_two, mul_comm]; congr 2; ring
    _ ≤ (2 : ℝ) ^ M := pow_le_pow_left₀ (by positivity) hbase M

private lemma exists_binary_vg_ge_sixteen {M : ℕ} (hM : 16 ≤ M) :
    ∃ B : Finset (Fin M → Bool), 2 ≤ B.card ∧ (M : ℝ) / 8 * Real.log 2 ≤ Real.log (B.card : ℝ) ∧
      ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → (M : ℝ) / 8 ≤ (hammingDist b b' : ℝ) := by
  let vol := ∑ k ∈ Finset.range (M / 8 + 1), M.choose k
  obtain ⟨B, _, hsep, hcard⟩ := ProbabilityTheory.exists_maximal_separated_subset_card_ge
    (Finset.univ : Finset (Fin M → Bool)) hammingDist
    (fun u _ ↦ hammingDist_self u) (fun u _ v _ ↦ hammingDist_comm u v) (M / 8) vol
    (fun u _ ↦ (card_boolHammingBall_eq M u (M / 8)).le)
  have hcard_r : (2 : ℝ) ^ M ≤ (B.card : ℝ) * (vol : ℝ) := by
    exact_mod_cast (by simpa using hcard : 2 ^ M ≤ B.card * vol)
  have hvol_pos : (0 : ℝ) < (vol : ℝ) := by
    have h1 : 1 ≤ vol := by
      simpa [vol] using Finset.single_le_sum (f := fun k ↦ M.choose k)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos (M / 8)))
    exact_mod_cast (by omega : 0 < vol)
  have hvol_cast : (vol : ℝ) = ∑ k ∈ Finset.range (M / 8 + 1), (M.choose k : ℝ) := by simp [vol]
  have hcard_ge : (2 : ℝ) ^ ((M : ℝ) / 8) ≤ (B.card : ℝ) := le_of_mul_le_mul_right
    (by have hb := sum_choose_mul_two_rpow_le_two_pow M; rw [← hvol_cast, mul_comm] at hb
        exact hb.trans hcard_r) hvol_pos
  have htwo_le : (2 : ℝ) ≤ (B.card : ℝ) := by
    have hM16 : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hm := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : (1 : ℝ) ≤
      (M : ℝ) / 8)
    rw [Real.rpow_one] at hm; exact hm.trans hcard_ge
  refine ⟨B, by exact_mod_cast htwo_le, ?_, fun b hb b' hb' hne ↦ ?_⟩
  · have hle := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((M : ℝ) / 8)) hcard_ge
    rwa [Real.log_rpow zero_lt_two] at hle
  · have hlt : M / 8 < hammingDist b b' := hsep b hb b' hb' hne
    have hreal : (M : ℝ) < 8 * (hammingDist b b' : ℝ) := by
      exact_mod_cast (by omega : M < 8 * hammingDist b b')
    linarith

private def gridPoint {d m : ℕ} (h : ℝ) (j : Fin (m ^ d)) : EuclideanSpace ℝ (Fin d) :=
  let e : Fin (m ^ d) ≃ (Fin d → Fin m) := (Fintype.equivFinOfCardEq (by simp)).symm
  WithLp.toLp 2 fun i ↦ (2 * ((e j i : ℕ) : ℝ) + 1) * h

private lemma dist_gridPoint_ge {d m : ℕ} {h : ℝ} (hh : 0 ≤ h) {j k : Fin (m ^ d)} (hjk : j ≠ k) :
    2 * h ≤ dist (gridPoint h j) (gridPoint h k) := by
  let e : Fin (m ^ d) ≃ (Fin d → Fin m) := (Fintype.equivFinOfCardEq (by simp)).symm
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (e.injective.ne hjk)
  have hcoord : 1 ≤ |((e j i : ℕ) : ℝ) - ((e k i : ℕ) : ℝ)| := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
    · have : ((e j i : ℕ) : ℝ) + 1 ≤ ((e k i : ℕ) : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]; linarith
    · have : ((e k i : ℕ) : ℝ) + 1 ≤ ((e j i : ℕ) : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]; linarith
  refine le_trans ?_ (PiLp.dist_apply_le _ _ i)
  rw [Real.dist_eq]
  change 2 * h ≤ |(2 * ((e j i : ℕ) : ℝ) + 1) * h - (2 * ((e k i : ℕ) : ℝ) + 1) * h|
  rw [show (2 * ((e j i : ℕ) : ℝ) + 1) * h - (2 * ((e k i : ℕ) : ℝ) + 1) * h =
      2 * h * (((e j i : ℕ) : ℝ) - ((e k i : ℕ) : ℝ)) by ring,
    abs_mul, abs_of_nonneg (by linarith)]; nlinarith

private lemma closedBall_gridPoint_subset {d m : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (hm : (m : ℝ) * (2 * h) ≤ 1) (j : Fin (m ^ d)) :
    Metric.closedBall (gridPoint h j) h ⊆ EuclideanSpace.closedUnitCube d := by
  let e : Fin (m ^ d) ≃ (Fin d → Fin m) := (Fintype.equivFinOfCardEq (by simp)).symm
  intro x hx; rw [EuclideanSpace.mem_closedUnitCube]; intro i
  have hbounds := abs_le.mp <| (Real.dist_eq _ _ ▸ PiLp.dist_apply_le x (gridPoint h j) i).trans
    (Metric.mem_closedBall.mp hx)
  change -h ≤ x i - (2 * ((e j i : ℕ) : ℝ) + 1) * h ∧
    x i - (2 * ((e j i : ℕ) : ℝ) + 1) * h ≤ h at hbounds
  have : (0 : ℝ) ≤ ((e j i : ℕ) : ℝ) := Nat.cast_nonneg _
  have : ((e j i : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (e j i).isLt
  exact ⟨by nlinarith, by nlinarith⟩

private lemma iteratedFDeriv_zero_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (x : E) : iteratedFDeriv ℝ k (0 : E → ℝ) x = 0 := by
  cases k with
  | zero => ext m; simp
  | succ m =>
    exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E) (Nat.succ_ne_zero m) (0 : ℝ)) x

private lemma iteratedFDeriv_comp_smul_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {k : ℕ} (hf : ContDiff ℝ k f) (a : ℝ) (z x : E) :
    iteratedFDeriv ℝ k (fun y ↦ f (a • (y - z))) x =
      a ^ k • iteratedFDeriv ℝ k f (a • (x - z)) := by
  let L : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  let g : E → ℝ := fun u ↦ f (u - a • z)
  have hg_cd : ContDiff ℝ k g := hf.comp (contDiff_id.sub contDiff_const)
  rw [show (fun y ↦ f (a • (y - z))) = g ∘ L by ext y; simp [g, L, smul_sub],
    L.iteratedFDeriv_comp_right hg_cd x le_rfl,
    show iteratedFDeriv ℝ k g (L x) = iteratedFDeriv ℝ k f (a • (x - z)) by
      simpa [g, L, smul_sub] using iteratedFDeriv_comp_sub (𝕜 := ℝ) (n := k) (f := f) (a := a • z)
        (x := L x)]
  ext v; simp [L, ContinuousMultilinearMap.map_smul_univ]

private def stdBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma stdBump_contDiff (d k : ℕ) :
    ContDiff ℝ (k : WithTop ℕ∞) (stdBump d : EuclideanSpace ℝ (Fin d) → ℝ) := (stdBump d).contDiff

private lemma stdBump_zero_of_notMem_ball (d : ℕ) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∉ Metric.ball 0 (1 / 2)) : (stdBump d : EuclideanSpace ℝ (Fin d) → ℝ) u = 0 :=
  (stdBump d).zero_of_le_dist (by simpa [stdBump, Metric.mem_ball, not_lt] using hu)

private lemma integral_stdBump_sq_pos (d : ℕ) :
    0 < ∫ u, ((stdBump d : EuclideanSpace ℝ (Fin d) → ℝ) u) ^ 2 ∂volume := by
  have hint : Integrable (fun u ↦ ((stdBump d : EuclideanSpace ℝ (Fin d) → ℝ) u) ^ 2) volume :=
    ((stdBump d).continuous.pow 2).integrable_of_hasCompactSupport <|
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 2)) fun u hu ↦ by
        rw [Function.mem_support, ne_eq, Pi.pow_apply, sq_eq_zero_iff] at hu
        by_contra hnot
        exact hu (stdBump_zero_of_notMem_ball d fun hb ↦ hnot (Metric.ball_subset_closedBall hb))
  let s : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (1 / 4)
  have hs_pos : 0 < volume.real s := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume 0 (by norm_num : (0 : ℝ) < 1 / 4)).ne'
    measure_closedBall_lt_top.ne
  have hind_int : Integrable (s.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne)
  have hmono := integral_mono hind_int hint fun u ↦ by
      by_cases hu : u ∈ s
      · rw [Set.indicator_of_mem hu]; dsimp only
        rw [(stdBump d).one_of_mem_closedBall hu]; norm_num
      · rw [Set.indicator_of_notMem hu]; exact sq_nonneg _
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one] at hmono
  exact hs_pos.trans_le hmono

private lemma exists_stdBump_iteratedFDeriv_holder (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ L : ℝ≥0, 1 ≤ (L : ℝ) ∧
      HolderWith L (NNReal.mk (β - (⌊β⌋₊ : ℝ)) (sub_nonneg.mpr (Nat.floor_le hβ.le)))
        (iteratedFDeriv ℝ ⌊β⌋₊ (stdBump d : EuclideanSpace ℝ (Fin d) → ℝ)) := by
  classical
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := stdBump d
  let k : ℕ := ⌊β⌋₊; let α : ℝ := β - (k : ℝ)
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Nat.floor_le hβ.le)
  have hα1 : α ≤ 1 := by have := Nat.lt_floor_add_one β; dsimp only [α, k]; linarith
  let g := iteratedFDeriv ℝ k ψ
  have hg_cd1 : ContDiff ℝ 1 g := (stdBump_contDiff d (k + 1)).iteratedFDeriv_right (i := k) (m :=
    1)
    (by exact_mod_cast (by omega : 1 + k ≤ k + 1))
  have hvan : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      g x = 0 ∧ fderiv ℝ g x = 0 := fun x hx ↦ by
    have hev_ψ : ψ =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem
      (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx) fun y hy ↦
        stdBump_zero_of_notMem_ball d fun hb ↦
          (Set.mem_compl_iff _ _).mp hy (Metric.ball_subset_closedBall hb)
    have hev_g : g =ᶠ[𝓝 x] 0 := (hev_ψ.iteratedFDeriv ℝ k).mono fun y hy ↦ by
      change iteratedFDeriv ℝ k ψ y = 0; rw [hy, iteratedFDeriv_zero_eq]
    exact ⟨hev_g.eq_of_nhds, by rw [hev_g.fderiv_eq]; simp⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
    (1 / 2)).exists_bound_of_continuousOn hg_cd1.continuous.norm.continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
    (1 / 2)).exists_bound_of_continuousOn (hg_cd1.continuous_fderiv one_ne_zero).norm.continuousOn
  let M₀' : ℝ := max M₀ 0; let M₁' : ℝ := max M₁ 0
  have hg_b : ∀ x, ‖g x‖ ≤ M₀' := fun x ↦ if hx : x ∈ Metric.closedBall 0 (1 / 2) then
    (by simpa using hM₀ x hx : ‖g x‖ ≤ M₀).trans (le_max_left _ _)
    else by rw [(hvan x hx).1, norm_zero]; exact le_max_right _ _
  have hfg_b : ∀ x, ‖fderiv ℝ g x‖ ≤ M₁' := fun x ↦ if hx : x ∈ Metric.closedBall 0 (1 / 2) then
    (by simpa using hM₁ x hx : ‖fderiv ℝ g x‖ ≤ M₁).trans (le_max_left _ _)
    else by rw [(hvan x hx).2, norm_zero]; exact le_max_right _ _
  have hlip : LipschitzWith (NNReal.mk M₁' (le_max_right _ _)) g :=
    lipschitzWith_of_nnNorm_fderiv_le (hg_cd1.differentiable one_ne_zero)
      fun x ↦ by exact_mod_cast hfg_b x
  let Lr : ℝ := max 1 (max M₁' (2 * M₀'))
  have hL1 : 1 ≤ Lr := le_max_left _ _
  refine ⟨NNReal.mk Lr (by linarith), hL1, fun x y ↦ ?_⟩
  rw [edist_dist, edist_dist]
  simp only [NNReal.coe_mk]
  rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα0,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  change dist (g x) (g y) ≤ Lr * dist x y ^ α
  rcases le_total (dist x y) 1 with hle | hge
  · calc dist (g x) (g y) ≤ M₁' * dist x y := by simpa using hlip.dist_le_mul x y
      _ ≤ Lr * dist x y := mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) dist_nonneg
      _ ≤ Lr * dist x y ^ α := mul_le_mul_of_nonneg_left ((Real.rpow_one _).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hle hα0 hα1)) (by linarith)
  · calc dist (g x) (g y) ≤ 2 * M₀' := by
          rw [dist_eq_norm]; linarith [norm_sub_le (g x) (g y), hg_b x, hg_b y]
      _ ≤ Lr * 1 := by rw [mul_one]; exact (le_max_right _ _).trans (le_max_right _ _)
      _ ≤ Lr * dist x y ^ α := mul_le_mul_of_nonneg_left (Real.one_le_rpow hge hα0) (by linarith)

private def scaledStdBump {d : ℕ} (cAmp β h : ℝ) (z x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  cAmp * h ^ β * (stdBump d) (h⁻¹ • (x - z))

private lemma scaledStdBump_contDiff {d : ℕ} (cAmp β h : ℝ) (z : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ContDiff ℝ (k : WithTop ℕ∞) (scaledStdBump cAmp β h z) :=
  contDiff_const.mul ((stdBump_contDiff d k).comp ((contDiff_id.sub contDiff_const).const_smul h⁻¹))

private lemma scaledStdBump_zero_of_notMem_ball {d : ℕ} {cAmp β h : ℝ} (hh : 0 < h)
    {z x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Metric.ball z h) :
    scaledStdBump cAmp β h z x = 0 := by
  have hdist : h ≤ dist x z := by simpa [Metric.mem_ball, not_lt] using hx
  have hu : h⁻¹ • (x - z) ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hh), ← dist_eq_norm, not_lt, inv_mul_eq_div, le_div_iff₀ hh]
    linarith
  simp [scaledStdBump, stdBump_zero_of_notMem_ball d hu]

private lemma scaledStdBump_eventually_zero {d : ℕ} {cAmp β h : ℝ} (hh : 0 < h)
    {z x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Metric.ball z h) :
    scaledStdBump cAmp β h z =ᶠ[𝓝 x] 0 := by
  have hdist : h ≤ dist x z := by simpa [Metric.mem_ball, not_lt] using hx
  refine Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds
    (by simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le]; linarith :
      x ∈ (Metric.closedBall z (h / 2))ᶜ)) fun y hy ↦ ?_
  have hy_gt : h / 2 < dist y z := by
    simpa [Set.mem_compl_iff, Metric.mem_closedBall, not_le] using hy
  have hu : h⁻¹ • (y - z) ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hh), ← dist_eq_norm, not_lt, inv_mul_eq_div, le_div_iff₀ hh]
    linarith
  simp [scaledStdBump, stdBump_zero_of_notMem_ball d hu]

private lemma scaledStdBump_iteratedFDeriv_holder {d : ℕ} {cAmp β h : ℝ} {L : ℝ≥0}
    (hcAmp : 0 < cAmp) (hβ : 0 < β) (hh : 0 < h)
    (hH : HolderWith L (NNReal.mk (β - (⌊β⌋₊ : ℝ)) (sub_nonneg.mpr (Nat.floor_le hβ.le)))
      (iteratedFDeriv ℝ ⌊β⌋₊ (stdBump d : EuclideanSpace ℝ (Fin d) → ℝ)))
    (z x y : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ ⌊β⌋₊ (scaledStdBump cAmp β h z) x -
        iteratedFDeriv ℝ ⌊β⌋₊ (scaledStdBump cAmp β h z) y‖ ≤
      cAmp * (L : ℝ) * ‖x - y‖ ^ (β - (⌊β⌋₊ : ℝ)) := by
  let k := ⌊β⌋₊; let α : ℝ := β - (k : ℝ)
  have hderiv : ∀ w, iteratedFDeriv ℝ k (scaledStdBump cAmp β h z) w = (cAmp * h ^ α) •
      iteratedFDeriv ℝ k (stdBump d : EuclideanSpace ℝ (Fin d) → ℝ) (h⁻¹ • (w - z)) := fun w ↦ by
    have hcd : ContDiff ℝ (k : WithTop ℕ∞)
        (fun u : EuclideanSpace ℝ (Fin d) ↦
          (stdBump d : EuclideanSpace ℝ (Fin d) → ℝ) (h⁻¹ • (u - z))) :=
      (stdBump_contDiff d k).comp ((contDiff_id.sub contDiff_const).const_smul h⁻¹)
    change iteratedFDeriv ℝ k
        (fun u : EuclideanSpace ℝ (Fin d) ↦
          (cAmp * h ^ β) • (stdBump d : EuclideanSpace ℝ (Fin d) → ℝ) (h⁻¹ • (u - z))) w = _
    rw [iteratedFDeriv_const_smul_apply' (a := cAmp * h ^ β) hcd.contDiffAt,
      iteratedFDeriv_comp_smul_sub (stdBump_contDiff d k) h⁻¹ z w, smul_smul]
    congr 1; rw [mul_assoc, inv_pow, ← Real.rpow_natCast h k, ← Real.rpow_neg hh.le,
      ← Real.rpow_add hh, ← sub_eq_add_neg]
  rw [hderiv x, hderiv y, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hcAmp.le (Real.rpow_nonneg hh.le α))]
  have hhd := hH.dist_le (h⁻¹ • (x - z)) (h⁻¹ • (y - z))
  rw [dist_eq_norm, dist_eq_norm,
    show ‖h⁻¹ • (x - z) - h⁻¹ • (y - z)‖ = h⁻¹ * ‖x - y‖ by
      rw [show h⁻¹ • (x - z) - h⁻¹ • (y - z) = h⁻¹ • (x - y) by rw [← smul_sub]; congr 1; abel,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)],
    Real.mul_rpow (inv_nonneg.mpr hh.le) (norm_nonneg _)] at hhd
  refine (mul_le_mul_of_nonneg_left hhd
    (mul_nonneg hcAmp.le (Real.rpow_nonneg hh.le α))).trans_eq ?_
  calc cAmp * h ^ α * ((L : ℝ) * ((h⁻¹) ^ α * ‖x - y‖ ^ α))
      = cAmp * (L : ℝ) * ((h * h⁻¹) ^ α * ‖x - y‖ ^ α) := by
          rw [Real.mul_rpow hh.le (inv_nonneg.mpr hh.le)]; ring
    _ = cAmp * (L : ℝ) * ‖x - y‖ ^ α := by rw [mul_inv_cancel₀ hh.ne', Real.one_rpow, one_mul]

private def smoothBumpCombo {d M : ℕ} (cAmp β h : ℝ) (z : Fin M → EuclideanSpace ℝ (Fin d))
    (b : Fin M → Bool) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin M, (if b j then (1 : ℝ) else 0) * scaledStdBump cAmp β h (z j) x

private lemma smoothBumpCombo_mem_holderBall {d M : ℕ} {β Kβ h : ℝ} {L : ℝ≥0} (hβ : 0 < β)
    (hKβ : 0 < Kβ) (hL : 1 ≤ (L : ℝ)) (hh : 0 < h)
    (hH : HolderWith L (NNReal.mk (β - (⌊β⌋₊ : ℝ)) (sub_nonneg.mpr (Nat.floor_le hβ.le)))
      (iteratedFDeriv ℝ ⌊β⌋₊ (stdBump d : EuclideanSpace ℝ (Fin d) → ℝ)))
    {z : Fin M → EuclideanSpace ℝ (Fin d)}
    (hsep : ∀ j k : Fin M, j ≠ k → 2 * h ≤ dist (z j) (z k)) (b : Fin M → Bool) :
    smoothBumpCombo (Kβ / (2 * (L : ℝ))) β h z b ∈ holderBall d β Kβ := by
  let k : ℕ := ⌊β⌋₊; let α : ℝ := β - (k : ℝ); let cAmp : ℝ := Kβ / (2 * (L : ℝ))
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Nat.floor_le hβ.le); have hcAmp_pos : 0 < cAmp := by
    positivity
  have hfb_cd : ContDiff ℝ (k : WithTop ℕ∞) (smoothBumpCombo cAmp β h z b) :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul (scaledStdBump_contDiff cAmp β h (z j) k)
  have hdisj_ball : ∀ {j l : Fin M} {w}, j ≠ l → w ∈ Metric.ball (z j) h →
    w ∉ Metric.ball (z l) h :=
    fun {j l w} hjl hw hwl ↦ by
      have h1 : dist (z j) w < h := by simpa [Metric.mem_ball, dist_comm] using hw
      have h2 : dist w (z l) < h := by simpa [Metric.mem_ball] using hwl
      linarith [hsep j l hjl, dist_triangle (z j) w (z l)]
  have hφ_zero : ∀ j x, x ∉ Metric.ball (z j) h →
      iteratedFDeriv ℝ k (scaledStdBump cAmp β h (z j)) x = 0 := fun j x hx ↦ by
    rw [((scaledStdBump_eventually_zero hh hx).iteratedFDeriv ℝ k).eq_of_nhds,
      iteratedFDeriv_zero_eq]
  have hfb_single : ∀ x j, x ∈ Metric.ball (z j) h →
      iteratedFDeriv ℝ k (smoothBumpCombo cAmp β h z b) x =
        (if b j then (1 : ℝ) else 0) • iteratedFDeriv ℝ k (scaledStdBump cAmp β h (z j)) x := by
    intro x j hj
    have hev : smoothBumpCombo cAmp β h z b =ᶠ[𝓝 x]
        fun y ↦ (if b j then (1 : ℝ) else 0) • scaledStdBump cAmp β h (z j) y := by
      have hall : ∀ᶠ y in 𝓝 x, ∀ l : Fin M, l ≠ j → scaledStdBump cAmp β h (z l) y = 0 :=
        Filter.eventually_all.mpr fun l ↦ by
          by_cases hlj : l = j
          · exact Filter.Eventually.of_forall fun _ h ↦ absurd hlj h
          · exact (scaledStdBump_eventually_zero hh (hdisj_ball (Ne.symm hlj) hj)).mono
              fun _ hy _ ↦ hy
      filter_upwards [hall] with y hy
      dsimp only [smoothBumpCombo, smul_eq_mul]
      exact Finset.sum_eq_single j (fun l _ hlj ↦ by rw [hy l hlj, mul_zero])
        (fun hnot ↦ absurd (Finset.mem_univ j) hnot)
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds,
      iteratedFDeriv_const_smul_apply' (a := if b j then (1 : ℝ) else 0)
        (scaledStdBump_contDiff cAmp β h (z j) k).contDiffAt]
  have hfb_zero : ∀ x, (∀ j, x ∉ Metric.ball (z j) h) →
      iteratedFDeriv ℝ k (smoothBumpCombo cAmp β h z b) x = 0 := fun x hx ↦ by
    have hev : smoothBumpCombo cAmp β h z b =ᶠ[𝓝 x] 0 := by
      filter_upwards [Filter.eventually_all.mpr fun j ↦ scaledStdBump_eventually_zero hh (hx j)]
        with y hy
      dsimp only [smoothBumpCombo, Pi.zero_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hyj : scaledStdBump cAmp β h (z j) y = 0 := hy j
        rw [hyj, mul_zero]
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero_eq]
  have hcoef : ∀ j : Fin M, |(if b j then (1 : ℝ) else 0)| ≤ 1 := fun j ↦ by split_ifs <;> norm_num
  have hnout : ∀ {j x y}, y ∉ Metric.ball (z j) h →
      ‖(if b j then (1 : ℝ) else 0) • iteratedFDeriv ℝ k (scaledStdBump cAmp β h (z j)) x‖ ≤
        cAmp * (L : ℝ) * ‖x - y‖ ^ α := fun {j x y} hy ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    have hn : ‖iteratedFDeriv ℝ k (scaledStdBump cAmp β h (z j)) x‖ ≤
        cAmp * (L : ℝ) * ‖x - y‖ ^ α := by
      have hraw : ‖iteratedFDeriv ℝ k (scaledStdBump cAmp β h (z j)) x -
          iteratedFDeriv ℝ k (scaledStdBump cAmp β h (z j)) y‖ ≤
          cAmp * (L : ℝ) * ‖x - y‖ ^ α :=
        scaledStdBump_iteratedFDeriv_holder hcAmp_pos hβ hh hH (z j) x y
      rwa [hφ_zero j y hy, sub_zero] at hraw
    exact (mul_le_mul (hcoef j) hn (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hfb_holder : HolderWith (NNReal.mk (2 * cAmp * (L : ℝ)) (by positivity))
      (NNReal.mk α hα0) (iteratedFDeriv ℝ k (smoothBumpCombo cAmp β h z b)) := fun x y ↦ by
    rw [edist_dist, edist_dist]
    simp only [NNReal.coe_mk]
    rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα0,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, dist_eq_norm]
    change ‖iteratedFDeriv ℝ k (smoothBumpCombo cAmp β h z b) x -
        iteratedFDeriv ℝ k (smoothBumpCombo cAmp β h z b) y‖ ≤ (2 * cAmp * (L : ℝ)) * ‖x - y‖ ^ α
    have hnn : 0 ≤ cAmp * (L : ℝ) * ‖x - y‖ ^ α := by positivity
    by_cases hx : ∃ j, x ∈ Metric.ball (z j) h
    · obtain ⟨j, hj⟩ := hx; rw [hfb_single x j hj]
      by_cases hy : ∃ l, y ∈ Metric.ball (z l) h
      · obtain ⟨l, hl⟩ := hy; rw [hfb_single y l hl]
        by_cases hjl : j = l
        · subst hjl; rw [← smul_sub, norm_smul, Real.norm_eq_abs]
          linarith [mul_le_mul (hcoef j)
            (scaledStdBump_iteratedFDeriv_holder hcAmp_pos hβ hh hH (z j) x y)
            (norm_nonneg _) zero_le_one]
        · have h2 : ‖(if b l then (1 : ℝ) else 0) •
              iteratedFDeriv ℝ k (scaledStdBump cAmp β h (z l)) y‖ ≤
                cAmp * (L : ℝ) * ‖x - y‖ ^ α := by
            simpa [norm_sub_rev] using hnout (x := y) (y := x) (hdisj_ball hjl hj)
          linarith [norm_sub_le ((if b j then (1 : ℝ) else 0) •
              iteratedFDeriv ℝ k (scaledStdBump cAmp β h (z j)) x)
            ((if b l then (1 : ℝ) else 0) •
              iteratedFDeriv ℝ k (scaledStdBump cAmp β h (z l)) y),
            hnout (x := x) (hdisj_ball (Ne.symm hjl) hl)]
      · push Not at hy; rw [hfb_zero y hy, sub_zero]; linarith [hnout (x := x) (hy j)]
    · push Not at hx; rw [hfb_zero x hx, zero_sub, norm_neg]
      by_cases hy : ∃ l, y ∈ Metric.ball (z l) h
      · obtain ⟨l, hl⟩ := hy; rw [hfb_single y l hl]
        have h2 : ‖(if b l then (1 : ℝ) else 0) •
            iteratedFDeriv ℝ k (scaledStdBump cAmp β h (z l)) y‖ ≤
              cAmp * (L : ℝ) * ‖x - y‖ ^ α := by
          simpa [norm_sub_rev] using hnout (x := y) (y := x) (hx l)
        linarith
      · push Not at hy; rw [hfb_zero y hy, norm_zero]; positivity
  refine mem_holderBall.mpr ⟨hfb_cd.continuous.measurable,
    ProbabilityTheory.isHolderSmoothOn_iff.mpr
    ⟨hβ, hKβ.le, hfb_cd.contDiffOn, fun x _ y _ ↦ ?_⟩⟩
  have htay := TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le_of_holderWith hfb_cd hfb_holder x (y -
    x)
  rw [add_sub_cancel, Real.norm_eq_abs, norm_sub_rev] at htay
  simp only [smul_eq_mul, NNReal.coe_mk] at htay
  rw [← EuclideanSpace.taylorPolyOrder_def] at htay
  rw [show 2 * cAmp * (L : ℝ) = Kβ by dsimp only [cAmp]; field_simp [(by linarith : (L : ℝ) ≠ 0)],
    show (k : ℝ) + α = β by dsimp only [α]; ring] at htay
  exact htay.trans ((div_le_div_of_nonneg_left (by positivity) zero_lt_one
    (by exact_mod_cast Nat.factorial_pos k)).trans_eq (div_one _))

private lemma integral_scaledStdBump_sq {d : ℕ} {cAmp β h : ℝ} (hh : 0 < h)
    {z : EuclideanSpace ℝ (Fin d)} (hsub : Metric.closedBall z h ⊆ EuclideanSpace.closedUnitCube d)
      :
    ∫ x in EuclideanSpace.closedUnitCube d, (scaledStdBump cAmp β h z x) ^ 2 =
      cAmp ^ 2 * h ^ (2 * β + (d : ℝ)) *
        ∫ u, ((stdBump d : EuclideanSpace ℝ (Fin d) → ℝ) u) ^ 2 ∂volume := by
  have hset : ∫ x in EuclideanSpace.closedUnitCube d, (scaledStdBump cAmp β h z x) ^ 2 =
      ∫ x, (scaledStdBump cAmp β h z x) ^ 2 ∂volume := by
    rw [← integral_indicator (EuclideanSpace.measurableSet_closedUnitCube d)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ EuclideanSpace.closedUnitCube d
    · simp [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]; dsimp only
      rw [scaledStdBump_zero_of_notMem_ball hh
        fun hb ↦ hx (hsub (Metric.ball_subset_closedBall hb))]
      norm_num
  rw [hset, show (fun x ↦ (scaledStdBump cAmp β h z x) ^ 2) =
      fun x ↦ (cAmp ^ 2 * (h ^ β) ^ 2) *
        ((stdBump d : EuclideanSpace ℝ (Fin d) → ℝ) (h⁻¹ • (x - z))) ^ 2 by
      ext x; simp [scaledStdBump]; ring,
    integral_const_mul, integral_sub_right_eq_self
      (fun y ↦ ((stdBump d : EuclideanSpace ℝ (Fin d) → ℝ) (h⁻¹ • y)) ^ 2) z,
    Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
      (fun u ↦ ((stdBump d : EuclideanSpace ℝ (Fin d) → ℝ) u) ^ 2) hh.le,
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, mul_assoc (cAmp ^ 2)]
  congr 2
  rw [← Real.rpow_natCast (h ^ β) 2, ← Real.rpow_mul hh.le,
    ← Real.rpow_natCast h d, ← Real.rpow_add hh]; congr 1; norm_num; ring

private lemma integral_smoothBumpCombo_sub_sq {d M : ℕ} {cAmp β h : ℝ} (hh : 0 < h)
    {z : Fin M → EuclideanSpace ℝ (Fin d)}
    (hsep : ∀ j k : Fin M, j ≠ k → 2 * h ≤ dist (z j) (z k))
    (hsub : ∀ j : Fin M, Metric.closedBall (z j) h ⊆ EuclideanSpace.closedUnitCube d)
    (b b' : Fin M → Bool) :
    ∫ x in EuclideanSpace.closedUnitCube d,
      (smoothBumpCombo cAmp β h z b x - smoothBumpCombo cAmp β h z b' x) ^ 2 =
      (hammingDist b b' : ℝ) * cAmp ^ 2 * h ^ (2 * β + (d : ℝ)) *
        ∫ u, ((stdBump d : EuclideanSpace ℝ (Fin d) → ℝ) u) ^ 2 ∂volume := by
  have hpw : ∀ x, (smoothBumpCombo cAmp β h z b x - smoothBumpCombo cAmp β h z b' x) ^ 2 =
      ∑ j : Fin M, (if b j ≠ b' j then (1 : ℝ) else 0) * (scaledStdBump cAmp β h (z j) x) ^ 2 := by
    intro x; by_cases hex : ∃ j, x ∈ Metric.ball (z j) h
    · obtain ⟨j, hj⟩ := hex
      have hother : ∀ l : Fin M, l ≠ j → scaledStdBump cAmp β h (z l) x = 0 := fun l hlj ↦
        scaledStdBump_zero_of_notMem_ball hh fun hxl ↦ by
          have h1 : dist (z j) x < h := by simpa [Metric.mem_ball, dist_comm] using hj
          have h2 : dist x (z l) < h := by simpa [Metric.mem_ball] using hxl
          linarith [hsep j l hlj.symm, dist_triangle (z j) x (z l)]
      rw [show smoothBumpCombo cAmp β h z b x =
            (if b j then (1 : ℝ) else 0) * scaledStdBump cAmp β h (z j) x from
            Finset.sum_eq_single j (fun l _ hlj ↦ by rw [hother l hlj, mul_zero])
              (fun hnot ↦ absurd (Finset.mem_univ j) hnot),
        show smoothBumpCombo cAmp β h z b' x =
            (if b' j then (1 : ℝ) else 0) * scaledStdBump cAmp β h (z j) x from
            Finset.sum_eq_single j (fun l _ hlj ↦ by rw [hother l hlj, mul_zero])
              (fun hnot ↦ absurd (Finset.mem_univ j) hnot),
        show ∑ l : Fin M, (if b l ≠ b' l then (1 : ℝ) else 0) *
              (scaledStdBump cAmp β h (z l) x) ^ 2 =
            (if b j ≠ b' j then (1 : ℝ) else 0) * (scaledStdBump cAmp β h (z j) x) ^ 2 from
            Finset.sum_eq_single j (fun l _ hlj ↦ by rw [hother l hlj]; ring)
              (fun hnot ↦ absurd (Finset.mem_univ j) hnot)]
      cases b j <;> cases b' j <;> simp
    · push Not at hex
      have hz : ∀ l, scaledStdBump cAmp β h (z l) x = 0 :=
        fun l ↦ scaledStdBump_zero_of_notMem_ball hh (hex l)
      simp only [smoothBumpCombo, hz, mul_zero, Finset.sum_const_zero, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hφ_int : ∀ j, IntegrableOn (fun x ↦ (scaledStdBump cAmp β h (z j) x) ^ 2)
      (EuclideanSpace.closedUnitCube d) volume := fun j ↦
    ((scaledStdBump_contDiff cAmp β h (z j) 0).continuous.pow 2).continuousOn.integrableOn_compact
      (EuclideanSpace.isCompact_closedUnitCube d)
  simp_rw [hpw]
  rw [integral_finset_sum' _ fun j _ ↦ (hφ_int j).const_mul _]
  rw [Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_const_mul, integral_scaledStdBump_sq hh (hsub j)]]
  rw [← Finset.sum_mul]
  rw [show ∑ j : Fin M, (if b j ≠ b' j then (1 : ℝ) else 0) = (hammingDist b b' : ℝ) by
    rw [Finset.sum_boole]; rfl]
  ring

/-- **Tsybakov–Varshamov–Gilbert nonparametric regression minimax lower bound for all `β > 0`**:
for every dimension `1 ≤ d` and smoothness order `0 < β`, there exist dimension-and-smoothness
constants `0 < c₁, c₂` such that for all `0 < Kβ`, `0 < σ`, and `1 ≤ n`,
`min (c₁ * Kβ ^ 2) (c₂ * Kβ ^ (2 * d / (2 * β + d)) * (σ ^ 2 / n) ^ (2 * β / (2 * β + d)))`
lower-bounds `minimaxRiskENNReal (holderBall d β Kβ) (holderRegressionFamily d σ n)
  (holderL2Loss d)`. -/
theorem tsybakovHolder_varshamovGilbert_lowerBound {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {Kβ σ : ℝ} {n : ℕ}, 0 < Kβ → 0 < σ → 1 ≤ n →
        ENNReal.ofReal (min (c₁ * Kβ ^ 2)
          (c₂ * Kβ ^ (2 * (d : ℝ) / (2 * β + d)) *
            (σ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + d)))) ≤
          minimaxRiskENNReal (holderBall d β Kβ) (holderRegressionFamily d σ n)
            (holderL2Loss d) := by
  classical
  obtain ⟨L, hL1, hH⟩ := exists_stdBump_iteratedFDeriv_holder d hβ
  let Iψ : ℝ := ∫ u, ((stdBump d : EuclideanSpace ℝ (Fin d) → ℝ) u) ^ 2 ∂volume
  have hIψ_pos : 0 < Iψ := integral_stdBump_sq_pos d
  have hL_pos : 0 < (L : ℝ) := by linarith
  have hden_pos : 0 < 2 * β + (d : ℝ) := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c₁ : ℝ := ((1 / 4 : ℝ) ^ d / 128) * (1 / (2 * (L : ℝ))) ^ 2 * Iψ * (1 / 32 : ℝ) ^ (2 * β)
  let c₂ : ℝ := ((1 / 4 : ℝ) ^ d / 128) *
    ((1 / (2 * (L : ℝ))) ^ 2 * Iψ) ^ ((d : ℝ) / (2 * β + d)) *
    (Real.log 2 / 16) ^ (2 * β / (2 * β + d))
  refine ⟨c₁, c₂, by dsimp only [c₁]; positivity, by dsimp only [c₂]; positivity,
    fun {Kβ σ n} hKβ hσ hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let cAmp : ℝ := Kβ / (2 * (L : ℝ)); have hcAmp_pos : 0 < cAmp := by positivity
  let A : ℝ := ((Real.log 2 / 16) * σ ^ 2 / ((n : ℝ) * cAmp ^ 2 * Iψ)) ^ (1 / (2 * β + d))
  let h : ℝ := min (1 / 32 : ℝ) A
  have hh_pos : 0 < h := lt_min (by norm_num) (by dsimp only [A]; positivity)
  let m : ℕ := Nat.floor (1 / (2 * h)); let M : ℕ := m ^ d
  have hm_ge16 : 16 ≤ m := Nat.le_floor (by
    rw [Nat.cast_ofNat, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * h)]
    linarith [min_le_left (1 / 32 : ℝ) A])
  have hM_ge16 : 16 ≤ M :=
    (pow_one 16).symm.trans_le
      ((pow_le_pow_left' hm_ge16 1).trans (Nat.pow_le_pow_right (by omega) hd))
  have hm_fit : (m : ℝ) * (2 * h) ≤ 1 :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * h)).mp (Nat.floor_le (by positivity))
  have hM_ge : (1 / (4 * h)) ^ d ≤ (M : ℝ) := by
    have hu : 2 ≤ 1 / (2 * h) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith [min_le_left (1 / 32 : ℝ) A])
    have hbase : 1 / (4 * h) ≤ (m : ℝ) := by
      have := Nat.lt_floor_add_one (1 / (2 * h))
      rw [show 1 / (4 * h) = (1 / (2 * h)) / 2 by ring]; linarith
    simpa only [M, Nat.cast_pow] using pow_le_pow_left₀ (by positivity) hbase d
  obtain ⟨B, hB_card, hB_log, hB_sep⟩ := exists_binary_vg_ge_sixteen hM_ge16
  let z : Fin M → EuclideanSpace ℝ (Fin d) := gridPoint h
  have hz_sep : ∀ j k : Fin M, j ≠ k → 2 * h ≤ dist (z j) (z k) :=
    fun _ _ ↦ dist_gridPoint_ge hh_pos.le
  have hz_sub : ∀ j : Fin M, Metric.closedBall (z j) h ⊆ EuclideanSpace.closedUnitCube d :=
    closedBall_gridPoint_subset hh_pos.le hm_fit
  let emb : (Fin M → Bool) → (EuclideanSpace ℝ (Fin d) → ℝ) := smoothBumpCombo cAmp β h z
  have hemb_mem : ∀ b, emb b ∈ holderBall d β Kβ :=
    smoothBumpCombo_mem_holderBall hβ hKβ hL1 hh_pos hH hz_sep
  have hemb_int : ∀ b b', IntegrableOn (fun x ↦ (emb b x - emb b' x) ^ 2)
      (EuclideanSpace.closedUnitCube d) volume := fun b b' ↦
    (((ProbabilityTheory.isHolderSmoothOn_iff.mp (hemb_mem b).2).2.2.1.continuousOn.sub
      (ProbabilityTheory.isHolderSmoothOn_iff.mp (hemb_mem b').2).2.2.1.continuousOn).pow
      2).integrableOn_compact (EuclideanSpace.isCompact_closedUnitCube d)
  let r : ℝ := ((1 / 4 : ℝ) ^ d / 32) * cAmp ^ 2 * Iψ * h ^ (2 * β)
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hMh_ge : (1 / 4 : ℝ) ^ d * h ^ (2 * β) ≤ (M : ℝ) * h ^ (2 * β + (d : ℝ)) :=
    (show (1 / 4 : ℝ) ^ d * h ^ (2 * β) = (1 / (4 * h)) ^ d * h ^ (2 * β + (d : ℝ)) by
      rw [Real.rpow_add hh_pos, Real.rpow_natCast, div_pow, div_pow, one_pow, mul_pow]
      field_simp [hh_pos.ne']).trans_le (mul_le_mul_of_nonneg_right hM_ge (by positivity))
  have hemb_sep : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' →
      4 * r ≤ ∫ x in EuclideanSpace.closedUnitCube d, (emb b x - emb b' x) ^ 2 :=
        fun b hb b' hb' hne ↦ by
    rw [integral_smoothBumpCombo_sub_sq hh_pos hz_sep hz_sub b b']
    have := hB_sep b hb b' hb' hne
    calc 4 * r = (1 / 8 : ℝ) * ((1 / 4 : ℝ) ^ d * h ^ (2 * β)) * (cAmp ^ 2 * Iψ) := by
          dsimp only [r]; ring
      _ ≤ (1 / 8 : ℝ) * ((M : ℝ) * h ^ (2 * β + (d : ℝ))) * (cAmp ^ 2 * Iψ) := by gcongr
      _ = ((M : ℝ) / 8) * cAmp ^ 2 * h ^ (2 * β + (d : ℝ)) * Iψ := by ring
      _ ≤ (hammingDist b b' : ℝ) * cAmp ^ 2 * h ^ (2 * β + (d : ℝ)) * Iψ := by gcongr
  have hemb_inj : Set.InjOn emb (B : Set (Fin M → Bool)) := fun b hb b' hb' heq ↦ by
    by_contra hne; have h4r := hemb_sep b hb b' hb' hne; rw [heq] at h4r
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero] at h4r
    linarith
  let S : Finset (EuclideanSpace ℝ (Fin d) → ℝ) := B.image emb
  have hS_card : S.card = B.card := Finset.card_image_of_injOn hemb_inj
  have hS_sub : (S : Set (EuclideanSpace ℝ (Fin d) → ℝ)) ⊆ holderBall d β Kβ := fun f hf ↦ by
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf); exact hemb_mem b
  have hS_sep : ∀ f₁ ∈ S, ∀ f₂ ∈ S, f₁ ≠ f₂ → ∀ g,
      ENNReal.ofReal r ≤ max (holderL2Loss d f₁ g) (holderL2Loss d f₂ g) :=
        fun f₁ hf₁ f₂ hf₂ hne g ↦ by
    obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp hf₁; obtain ⟨b₂, hb₂, rfl⟩ :=
      Finset.mem_image.mp hf₂
    have hloss : ENNReal.ofReal (4 * r) ≤ holderL2Loss d (emb b₁) (emb b₂) := by
      rw [holderL2Loss_eq_ofReal_integral d ((hemb_mem b₁).1.sub (hemb_mem b₂).1).aemeasurable
        (hemb_int b₁ b₂)]
      exact ENNReal.ofReal_le_ofReal (hemb_sep b₁ hb₁ b₂ hb₂ fun h ↦ hne (congrArg emb h))
    have htri := hloss.trans (holderL2Loss_le_four_mul_max d (emb b₁) (emb b₂) g)
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at htri
    exact (ENNReal.mul_le_mul_iff_right (by norm_num : (4 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top).mp htri
  let Q := holderRegressionFamily d σ n (fun _ ↦ (0 : ℝ)); let βKL : ℝ := (M : ℝ) / 32 * Real.log 2
  have hkl_le : ∀ f ∈ S, klDiv (holderRegressionFamily d σ n f) Q ≤ ENNReal.ofReal βKL :=
    fun f hf ↦ by
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hf
    have h0_eq : emb (fun _ ↦ false) = (fun _ ↦ (0 : ℝ)) := by ext x; simp [emb, smoothBumpCombo]
    have hint0 : IntegrableOn (fun x ↦ (emb b x - (fun _ ↦ (0 : ℝ)) x) ^ 2)
        (EuclideanSpace.closedUnitCube d) volume := h0_eq ▸ hemb_int b (fun _ ↦ false)
    dsimp only [Q]
    rw [klDiv_holderRegressionFamily_eq d hσ n (hemb_mem b).1 measurable_const hint0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show ∫ x in EuclideanSpace.closedUnitCube d, (emb b x - (fun _ ↦ (0 : ℝ)) x) ^ 2 =
        (hammingDist b (fun _ ↦ false) : ℝ) * cAmp ^ 2 * h ^ (2 * β + (d : ℝ)) * Iψ by
      simpa [emb, Iψ, h0_eq] using integral_smoothBumpCombo_sub_sq (cAmp := cAmp) (β := β)
        hh_pos hz_sep hz_sub b (fun _ ↦ false)]
    have hhd_le : (hammingDist b (fun _ ↦ false) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (by simpa [Fintype.card_fin] using
        hammingDist_le_card_fintype (x := b) (y := fun _ ↦ false) : hammingDist b _ ≤ M)
    have hh_pow : h ^ (2 * β + (d : ℝ)) ≤ (Real.log 2 / 16) * σ ^ 2 / ((n : ℝ) * cAmp ^ 2 * Iψ) :=
      (Real.rpow_le_rpow hh_pos.le (min_le_right _ _) hden_pos.le).trans_eq <| by
        dsimp only [A]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hden_pos.ne', Real.rpow_one]
    calc (n : ℝ) / (2 * σ ^ 2) *
          ((hammingDist b (fun _ ↦ false) : ℝ) * cAmp ^ 2 * h ^ (2 * β + (d : ℝ)) * Iψ)
        ≤ (n : ℝ) / (2 * σ ^ 2) * ((M : ℝ) * cAmp ^ 2 *
            ((Real.log 2 / 16) * σ ^ 2 / ((n : ℝ) * cAmp ^ 2 * Iψ)) * Iψ) := by gcongr
      _ = βKL := by dsimp only [βKL]; field_simp [hσ.ne', hn_pos.ne', hcAmp_pos.ne',
        hIψ_pos.ne']; ring
  obtain ⟨-, hFano, -⟩ := fanoAssouad_klHamming_minimaxLowerBound
    (Θ₀ := holderBall d β Kβ) (P := holderRegressionFamily d σ n) (L := holderL2Loss d)
  have hfano := hFano hr_pos.le (by dsimp only [βKL]; positivity) hS_sub (hS_card ▸ hB_card) hS_sep
    (isProbabilityMeasure_holderRegressionFamily d σ n measurable_const)
    (fun f hf ↦ isProbabilityMeasure_holderRegressionFamily d σ n (hS_sub hf).1) hkl_le
  have hlogS_ge : (M : ℝ) / 8 * Real.log 2 ≤ Real.log (S.card : ℝ) := hS_card ▸ hB_log
  have hM16 : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge16
  have hfactor : (1 / 4 : ℝ) ≤ max (1 - (βKL + Real.log 2) / Real.log (S.card : ℝ)) 0 :=
    le_max_of_le_left <| by
      have hfrac : (βKL + Real.log 2) / Real.log (S.card : ℝ) ≤ 3 / 4 := by
        rw [div_le_iff₀ (by nlinarith)]; dsimp only [βKL]; nlinarith
      linarith
  have hmin_le : min (c₁ * Kβ ^ 2)
      (c₂ * Kβ ^ (2 * (d : ℝ) / (2 * β + d)) * (σ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + d))) ≤
      r * (1 / 4 : ℝ) := by
    rw [show r * (1 / 4 : ℝ) =
      ((1 / 4 : ℝ) ^ d / 128) * cAmp ^ 2 * Iψ * h ^ (2 * β) by dsimp only [r]; ring]
    rcases le_total (1 / 32 : ℝ) A with hle | hge
    · refine min_le_of_left_le ?_; rw [show h = 1 / 32 from min_eq_left hle]
      dsimp only [c₁, cAmp]; rw [div_pow, one_div, inv_pow]; ring_nf; exact le_rfl
    · refine min_le_of_right_le ?_; rw [show h = A from min_eq_right hge]
      have hA_pow : A ^ (2 * β) = (Real.log 2 / 16) ^ (2 * β / (2 * β + d)) *
          (σ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + d)) * (cAmp ^ 2 * Iψ) ^ (-(2 * β / (2 * β +
            d))) := by
        dsimp only [A]
        rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div,
          show (Real.log 2 / 16) * σ ^ 2 / ((n : ℝ) * cAmp ^ 2 * Iψ) =
            ((Real.log 2 / 16) * (σ ^ 2 / (n : ℝ))) * (cAmp ^ 2 * Iψ)⁻¹ by ring,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
      have hcomb : cAmp ^ 2 * Iψ * (cAmp ^ 2 * Iψ) ^ (-(2 * β / (2 * β + d))) =
          Kβ ^ (2 * (d : ℝ) / (2 * β + d)) *
            ((1 / (2 * (L : ℝ))) ^ 2 * Iψ) ^ ((d : ℝ) / (2 * β + d)) := by
        nth_rw 1 [← Real.rpow_one (cAmp ^ 2 * Iψ)]
        rw [← Real.rpow_add (by positivity),
          show (1 : ℝ) + -(2 * β / (2 * β + (d : ℝ))) = (d : ℝ) / (2 * β + (d : ℝ)) by
            field_simp [hden_pos.ne']; ring,
          show cAmp ^ 2 * Iψ = Kβ ^ 2 * ((1 / (2 * (L : ℝ))) ^ 2 * Iψ) by dsimp only [cAmp]; ring,
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast Kβ 2,
          ← Real.rpow_mul hKβ.le]
        congr 2; push_cast; ring
      rw [hA_pow, show ((1 / 4 : ℝ) ^ d / 128) * cAmp ^ 2 * Iψ *
          ((Real.log 2 / 16) ^ (2 * β / (2 * β + d)) * (σ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + d)) *
            (cAmp ^ 2 * Iψ) ^ (-(2 * β / (2 * β + d)))) =
          ((1 / 4 : ℝ) ^ d / 128) * (cAmp ^ 2 * Iψ * (cAmp ^ 2 * Iψ) ^ (-(2 * β / (2 * β + d)))) *
            (Real.log 2 / 16) ^ (2 * β / (2 * β + d)) *
            (σ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + d)) by ring, hcomb]
      dsimp only [c₂]; ring_nf; exact le_rfl
  exact (ENNReal.ofReal_le_ofReal
    (hmin_le.trans (mul_le_mul_of_nonneg_left hfactor hr_pos.le))).trans hfano

/-- Pure rate corollary of `tsybakovHolder_varshamovGilbert_lowerBound` valid for all `1 ≤ n`. -/
theorem tsybakovHolder_varshamovGilbert_lowerBound_rate {d : ℕ} (hd : 1 ≤ d) {β Kβ σ : ℝ}
    (hβ : 0 < β) (hKβ : 0 < Kβ) (hσ : 0 < σ) :
    ∃ cLo : ℝ, 0 < cLo ∧ ∀ {n : ℕ}, 1 ≤ n →
      ENNReal.ofReal (cLo * (n : ℝ) ^ (-(2 * β) / (2 * β + d))) ≤
        minimaxRiskENNReal (holderBall d β Kβ) (holderRegressionFamily d σ n) (holderL2Loss d) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hlb⟩ := tsybakovHolder_varshamovGilbert_lowerBound hd hβ
  let B₁ : ℝ := c₁ * Kβ ^ 2
  let B₂ : ℝ := c₂ * Kβ ^ (2 * (d : ℝ) / (2 * β + d)) * (σ ^ 2) ^ (2 * β / (2 * β + d))
  have hB₁ : 0 < B₁ := by dsimp only [B₁]; positivity
  refine ⟨min B₁ B₂, lt_min hB₁ (by dsimp only [B₂]; positivity), fun {n} hn ↦ ?_⟩
  have hrn_le1 : (n : ℝ) ^ (-(2 * β) / (2 * β + (d : ℝ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
      (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  refine (ENNReal.ofReal_le_ofReal (le_min ?_ ?_)).trans (hlb hKβ hσ hn)
  · exact (mul_le_mul (min_le_left _ _) hrn_le1 (by positivity) hB₁.le).trans_eq (mul_one _)
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq ?_
    dsimp only [B₂]
    rw [mul_assoc, Real.div_rpow (by positivity) (by positivity), neg_div,
      Real.rpow_neg (by positivity), ← div_eq_mul_inv]

end TsybakovLowerBound

end Statistics.SnellQuantileLassoMinimax
