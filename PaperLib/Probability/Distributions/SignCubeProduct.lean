module

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Probability.Distributions.FourParamBeta
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Probability.Distributions.BetaDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Biased Boolean Measures, Scaled Sign-Cube Products, and Symmetric Beta Priors

This module develops basic probability theory on the scaled sign cube
`{-1 / √d, +1 / √d}^d ⊂ EuclideanSpace ℝ (Fin d)` and symmetric Beta priors on `[-1, 1]^d`:

1. **Biased Boolean measures**: `ProbabilityTheory.biasedBoolMeasure`, assigning mass
   `(1 + t) / 2` to `true` and `(1 - t) / 2` to `false`, together with singleton evaluations,
   normalization on `[-1, 1]`, reflection under `Bool.not`, and Bochner expectations.
2. **Scaled sign cube and mean vector**: `ProbabilityTheory.signCubeEmbed`,
   `ProbabilityTheory.signCube`, and `ProbabilityTheory.signCubeMean`, with norm identities,
   measurability, and sign-flip symmetry.
3. **Sign-cube product laws**: `ProbabilityTheory.signCubeProductMeasure`, defined as the
   pushforward of `Measure.pi fun k ↦ biasedBoolMeasure (p k)` under `signCubeEmbed d`, with
   support properties, exact coordinate and inner-product expectations, exact directional
   variance `∑ k, (θ k)^2 * (1 - (p k)^2) / d`, the directional variance bound `‖θ‖^2 / d`,
   and antipodal reflection symmetry.
4. **Symmetric Beta priors**: `ProbabilityTheory.symmBetaPrior`, the `d`-fold product of
   `ProbabilityTheory.fourParamBetaMeasure (κ / 2) (κ / 2) (-1) 1`, with almost-sure support
   in `(-1, 1)^d`, zero mean, second moment `1 / (κ + 1)`, and expected squared norm
   `1 / (κ + 1)` of `signCubeMean d`.

All results are proved under standard Lean axioms.
-/

open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

public section

/-! ### Biased Boolean measures -/

/-- The biased Boolean measure with parameter `t ∈ ℝ`, assigning mass `(1 + t) / 2` to `true`
and `(1 - t) / 2` to `false`. For `t ∈ [-1, 1]`, this is a probability measure on `Bool` whose
associated `±1` sign variable has mean `t`. -/
noncomputable def biasedBoolMeasure (t : ℝ) : Measure Bool :=
  ENNReal.ofReal ((1 + t) / 2) • Measure.dirac true +
    ENNReal.ofReal ((1 - t) / 2) • Measure.dirac false

/-- Definitional unfolding of `biasedBoolMeasure`. -/
theorem biasedBoolMeasure_def (t : ℝ) :
    biasedBoolMeasure t =
      ENNReal.ofReal ((1 + t) / 2) • Measure.dirac true +
        ENNReal.ofReal ((1 - t) / 2) • Measure.dirac false := by
  rfl

/-- Mass of `{true}` under `biasedBoolMeasure t`. -/
@[simp]
theorem biasedBoolMeasure_singleton_true (t : ℝ) :
    biasedBoolMeasure t {true} = ENNReal.ofReal ((1 + t) / 2) := by
  simp [biasedBoolMeasure_def]

/-- Mass of `{false}` under `biasedBoolMeasure t`. -/
@[simp]
theorem biasedBoolMeasure_singleton_false (t : ℝ) :
    biasedBoolMeasure t {false} = ENNReal.ofReal ((1 - t) / 2) := by
  simp [biasedBoolMeasure_def]

/-- At `t = 0`, `biasedBoolMeasure 0` coincides with `InformationTheory.uniformBoolMeasure`. -/
theorem biasedBoolMeasure_zero :
    biasedBoolMeasure 0 = InformationTheory.uniformBoolMeasure := by
  rw [biasedBoolMeasure_def, InformationTheory.uniformBoolMeasure_def, add_comm]
  have hhalf : ENNReal.ofReal ((1 + (0 : ℝ)) / 2) = (2⁻¹ : ℝ≥0) := by
    rw [add_zero, one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hhalf' : ENNReal.ofReal ((1 - (0 : ℝ)) / 2) = (2⁻¹ : ℝ≥0) := by
    rw [sub_zero, one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hhalf, hhalf']
  rfl

/-- For `t ∈ [-1, 1]`, `biasedBoolMeasure t` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_biasedBoolMeasure {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    IsProbabilityMeasure (biasedBoolMeasure t) := by
  constructor
  rw [biasedBoolMeasure_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith [ht.1]) (by linarith [ht.2])]
  have hsum : (1 + t) / 2 + (1 - t) / 2 = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

/-- Negation of a Boolean reflects the bias parameter `t ↦ -t`. -/
theorem biasedBoolMeasure_map_not (t : ℝ) :
    (biasedBoolMeasure t).map Bool.not = biasedBoolMeasure (-t) := by
  rw [biasedBoolMeasure_def, biasedBoolMeasure_def]
  have hnot : Measurable Bool.not := measurable_of_finite Bool.not
  rw [Measure.map_add _ _ hnot, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' hnot true, Measure.map_dirac' hnot false]
  · simp only [Bool.not_true, Bool.not_false]
    rw [add_comm]
    ring_nf
  · exact hnot.aemeasurable
  · exact hnot.aemeasurable

/-- Bochner expectation under `biasedBoolMeasure t` for `t ∈ [-1, 1]`. -/
theorem integral_biasedBoolMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (f : Bool → E) :
    ∫ b, f b ∂biasedBoolMeasure t = ((1 + t) / 2) • f true + ((1 - t) / 2) • f false := by
  have : IsProbabilityMeasure (biasedBoolMeasure t) := isProbabilityMeasure_biasedBoolMeasure ht
  rw [integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_bool, Measure.real, biasedBoolMeasure_singleton_true,
    biasedBoolMeasure_singleton_false,
    ENNReal.toReal_ofReal (by linarith [ht.1] : 0 ≤ (1 + t) / 2),
    ENNReal.toReal_ofReal (by linarith [ht.2] : 0 ≤ (1 - t) / 2)]

/-- The signed coordinate `true ↦ 1, false ↦ -1` has expectation `t` under `biasedBoolMeasure t`. -/
theorem integral_sign_biasedBoolMeasure {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ b, (if b then (1 : ℝ) else -1) ∂biasedBoolMeasure t = t := by
  rw [integral_biasedBoolMeasure ht]
  simp only [Bool.false_eq_true, ↓reduceIte, smul_eq_mul]
  ring

/-! ### Scaled sign cube and mean vector -/

/-- Embedding of `Fin d → Bool` into the scaled sign cube `{-1 / √d, +1 / √d}^d` inside
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def signCubeEmbed (d : ℕ) (b : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k ↦ (if b k then (1 : ℝ) else -1) / Real.sqrt d)

/-- Definitional unfolding of `signCubeEmbed`. -/
theorem signCubeEmbed_def (d : ℕ) (b : Fin d → Bool) :
    signCubeEmbed d b = WithLp.toLp 2 (fun k ↦ (if b k then (1 : ℝ) else -1) / Real.sqrt d) := by
  rfl

/-- Coordinate evaluation of `signCubeEmbed d b`. -/
@[simp]
theorem signCubeEmbed_apply (d : ℕ) (b : Fin d → Bool) (k : Fin d) :
    (signCubeEmbed d b).ofLp k = (if b k then (1 : ℝ) else -1) / Real.sqrt d := by
  rfl

/-- `signCubeEmbed d` is measurable (since its domain `Fin d → Bool` is finite discrete). -/
theorem measurable_signCubeEmbed (d : ℕ) : Measurable (signCubeEmbed d) :=
  measurable_of_finite _

/-- Every point of the scaled sign cube has Euclidean norm `1` when `0 < d`. -/
theorem norm_signCubeEmbed {d : ℕ} (hd : 0 < d) (b : Fin d → Bool) :
    ‖signCubeEmbed d b‖ = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq : ‖signCubeEmbed d b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [signCubeEmbed_apply, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hd_pos.le]
    have hterm : ∀ k : Fin d, ((if b k then (1 : ℝ) else -1) ^ 2) / (d : ℝ) = 1 / (d : ℝ) := by
      intro k
      cases b k <;> norm_num
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  nlinarith [norm_nonneg (signCubeEmbed d b)]

/-- Every point of the scaled sign cube has Euclidean norm at most `1` for all `d : ℕ`. -/
theorem norm_signCubeEmbed_le_one (d : ℕ) (b : Fin d → Bool) :
    ‖signCubeEmbed d b‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : signCubeEmbed 0 b = 0 := Subsingleton.elim _ _
    simp [this]
  · exact (norm_signCubeEmbed hd b).le

/-- Bitwise negation reflects `signCubeEmbed d b` through the origin. -/
theorem signCubeEmbed_not (d : ℕ) (b : Fin d → Bool) :
    signCubeEmbed d (fun k ↦ !b k) = -signCubeEmbed d b := by
  ext k
  simp only [signCubeEmbed_apply, PiLp.neg_apply]
  cases b k <;> simp [neg_div]

private theorem signCubeEmbed_injective (d : ℕ) : Function.Injective (signCubeEmbed d) := by
  intro b₁ b₂ h
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Subsingleton.elim b₁ b₂
  · have hsqrt : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
    ext k
    have hk := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp k) h
    simp only [signCubeEmbed_apply] at hk
    have hk' := div_left_inj₀ hsqrt |>.mp hk
    cases h1 : b₁ k <;> cases h2 : b₂ k <;> simp [h1, h2] at hk' ⊢
    · norm_num at hk'
    · norm_num at hk'

/-- The scaled sign cube `{-1 / √d, +1 / √d}^d` as a subset of `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def signCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range (signCubeEmbed d)

/-- Definitional unfolding of `signCube`. -/
theorem signCube_def (d : ℕ) : signCube d = Set.range (signCubeEmbed d) := by
  rfl

/-- The scaled sign cube lies inside the closed unit ball centered at the origin. -/
theorem signCube_subset_closedBall (d : ℕ) :
    signCube d ⊆ Metric.closedBall 0 1 := by
  rw [signCube_def]
  rintro z ⟨b, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using norm_signCubeEmbed_le_one d b

/-- Every point of `signCube d` has unit Euclidean norm when `0 < d`. -/
theorem norm_eq_one_of_mem_signCube {d : ℕ} (hd : 0 < d) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ signCube d) : ‖z‖ = 1 := by
  rw [signCube_def] at hz
  rcases hz with ⟨b, rfl⟩
  exact norm_signCubeEmbed hd b

/-- The mean vector `p / √d ∈ EuclideanSpace ℝ (Fin d)` associated with coordinate biases
`p : Fin d → ℝ`. -/
noncomputable def signCubeMean (d : ℕ) (p : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k ↦ p k / Real.sqrt d)

/-- Definitional unfolding of `signCubeMean`. -/
theorem signCubeMean_def (d : ℕ) (p : Fin d → ℝ) :
    signCubeMean d p = WithLp.toLp 2 (fun k ↦ p k / Real.sqrt d) := by
  rfl

/-- Coordinate evaluation of `signCubeMean d p`. -/
@[simp]
theorem signCubeMean_apply (d : ℕ) (p : Fin d → ℝ) (k : Fin d) :
    (signCubeMean d p).ofLp k = p k / Real.sqrt d := by
  rfl

/-- `signCubeMean d` is measurable (in fact continuous). -/
theorem measurable_signCubeMean (d : ℕ) : Measurable (signCubeMean d) := by
  have hcont : Continuous (signCubeMean d) := by
    have hfun : signCubeMean d =
        fun p ↦ WithLp.toLp 2 (fun k ↦ p k / Real.sqrt d) := by
      ext p k
      rfl
    rw [hfun]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (continuous_pi fun k ↦
        (continuous_apply k : Continuous fun p : Fin d → ℝ ↦ p k).div_const (Real.sqrt d))
  exact hcont.measurable

/-- Squared Euclidean norm of `signCubeMean d p` for `0 < d`. -/
theorem norm_sq_signCubeMean {d : ℕ} (hd : 0 < d) (p : Fin d → ℝ) :
    ‖signCubeMean d p‖ ^ 2 = (∑ k : Fin d, (p k) ^ 2) / d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [EuclideanSpace.norm_sq_eq]
  simp only [signCubeMean_apply, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hd_pos.le]
  rw [Finset.sum_div]

/-- For coordinate biases `p ∈ [-1, 1]^d`, the mean vector `signCubeMean d p` has norm at most
`1`. -/
theorem norm_signCubeMean_le_one {d : ℕ} {p : Fin d → ℝ}
    (hp : ∀ k, p k ∈ Set.Icc (-1 : ℝ) 1) : ‖signCubeMean d p‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : signCubeMean 0 p = 0 := Subsingleton.elim _ _
    simp [this]
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hsq : ‖signCubeMean d p‖ ^ 2 ≤ 1 := by
      rw [norm_sq_signCubeMean hd p, div_le_one hd_pos]
      calc
        ∑ k : Fin d, (p k) ^ 2 ≤ ∑ _k : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          nlinarith [(hp k).1, (hp k).2]
        _ = d := by simp
    nlinarith [norm_nonneg (signCubeMean d p)]

/-- Negating the bias vector negates `signCubeMean d`. -/
theorem signCubeMean_neg (d : ℕ) (p : Fin d → ℝ) :
    signCubeMean d (-p) = -signCubeMean d p := by
  ext k
  simp [signCubeMean_apply, neg_div]

/-! ### Sign-cube product law -/

/-- The product distribution on the scaled sign cube `{-1 / √d, +1 / √d}^d` with coordinate
biases `p : Fin d → ℝ`, defined as the pushforward of `Measure.pi fun k ↦ biasedBoolMeasure (p k)`
under `signCubeEmbed d`. -/
noncomputable def signCubeProductMeasure (d : ℕ) (p : Fin d → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun k ↦ biasedBoolMeasure (p k)).map (signCubeEmbed d)

/-- Definitional unfolding of `signCubeProductMeasure`. -/
theorem signCubeProductMeasure_def (d : ℕ) (p : Fin d → ℝ) :
    signCubeProductMeasure d p =
      (Measure.pi fun k ↦ biasedBoolMeasure (p k)).map (signCubeEmbed d) := by
  rfl

/-- For `p ∈ [-1, 1]^d`, `signCubeProductMeasure d p` is a probability measure. -/
theorem isProbabilityMeasure_signCubeProductMeasure {d : ℕ} {p : Fin d → ℝ}
    (hp : ∀ k, p k ∈ Set.Icc (-1 : ℝ) 1) :
    IsProbabilityMeasure (signCubeProductMeasure d p) := by
  have : ∀ k, IsProbabilityMeasure (biasedBoolMeasure (p k)) := fun k ↦
    isProbabilityMeasure_biasedBoolMeasure (hp k)
  rw [signCubeProductMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_signCubeEmbed d).aemeasurable).mpr
    inferInstance

/-- `signCubeProductMeasure d p` is supported almost surely on `signCube d`. -/
theorem ae_mem_signCube_signCubeProductMeasure {d : ℕ} {p : Fin d → ℝ}
    (hp : ∀ k, p k ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ᵐ z ∂signCubeProductMeasure d p, z ∈ signCube d := by
  have : ∀ k, IsProbabilityMeasure (biasedBoolMeasure (p k)) := fun k ↦
    isProbabilityMeasure_biasedBoolMeasure (hp k)
  rw [signCubeProductMeasure_def, signCube_def]
  have hmeas : MeasurableSet (Set.range (signCubeEmbed d)) :=
    (Set.finite_range (signCubeEmbed d)).measurableSet
  exact (ae_map_iff (measurable_signCubeEmbed d).aemeasurable hmeas).mpr
    (Filter.Eventually.of_forall fun b ↦ ⟨b, rfl⟩)

/-- Almost every point under `signCubeProductMeasure d p` has Euclidean norm at most `1`. -/
theorem ae_norm_le_one_signCubeProductMeasure {d : ℕ} {p : Fin d → ℝ}
    (hp : ∀ k, p k ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ᵐ z ∂signCubeProductMeasure d p, ‖z‖ ≤ 1 := by
  filter_upwards [ae_mem_signCube_signCubeProductMeasure hp] with z hz
  have hmem := signCube_subset_closedBall d hz
  simpa [Metric.mem_closedBall, dist_zero_right] using hmem

/-- Almost every point under `signCubeProductMeasure d p` has Euclidean norm `1` when `0 < d`. -/
theorem ae_norm_eq_one_signCubeProductMeasure {d : ℕ} (hd : 0 < d) {p : Fin d → ℝ}
    (hp : ∀ k, p k ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ᵐ z ∂signCubeProductMeasure d p, ‖z‖ = 1 := by
  filter_upwards [ae_mem_signCube_signCubeProductMeasure hp] with z hz
  exact norm_eq_one_of_mem_signCube hd hz

private theorem aestronglyMeasurable_signCubeProductMeasure {E : Type*} [NormedAddCommGroup E]
    {d : ℕ} {p : Fin d → ℝ} (hp : ∀ k, p k ∈ Set.Icc (-1 : ℝ) 1)
    (f : EuclideanSpace ℝ (Fin d) → E) :
    AEStronglyMeasurable f (signCubeProductMeasure d p) := by
  let g : EuclideanSpace ℝ (Fin d) → E :=
    fun z ↦ ∑ b : Fin d → Bool, Set.indicator {signCubeEmbed d b} (fun _ ↦ f (signCubeEmbed d b)) z
  have hg_meas : StronglyMeasurable g := by
    refine Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d → Bool))
      (f := fun b z ↦ Set.indicator {signCubeEmbed d b} (fun _ ↦ f (signCubeEmbed d b)) z) ?_
    intro b _
    exact stronglyMeasurable_const.indicator (measurableSet_singleton _)
  refine hg_meas.aestronglyMeasurable.congr ?_
  filter_upwards [ae_mem_signCube_signCubeProductMeasure hp] with z hz
  rw [signCube_def] at hz
  rcases hz with ⟨b₀, rfl⟩
  simp only [g]
  rw [Finset.sum_eq_single b₀]
  · simp
  · intro b _ hb
    have hne : signCubeEmbed d b₀ ≠ signCubeEmbed d b := fun h ↦
      hb (signCubeEmbed_injective d h).symm
    simp [Set.indicator_of_notMem, hne]
  · intro hb0
    exact (hb0 (Finset.mem_univ b₀)).elim

/-- Change-of-variables formula expressing any Bochner integral against `signCubeProductMeasure d p`
as an integral over the Boolean product measure. -/
theorem integral_signCubeProductMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {p : Fin d → ℝ} (hp : ∀ k, p k ∈ Set.Icc (-1 : ℝ) 1)
    (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ z, f z ∂signCubeProductMeasure d p =
      ∫ b, f (signCubeEmbed d b) ∂Measure.pi fun k ↦ biasedBoolMeasure (p k) := by
  rw [signCubeProductMeasure_def]
  exact integral_map (measurable_signCubeEmbed d).aemeasurable
    (aestronglyMeasurable_signCubeProductMeasure hp f)

private theorem integral_pi_prod_biasedBool {d : ℕ} {p : Fin d → ℝ}
    (hp : ∀ k, p k ∈ Set.Icc (-1 : ℝ) 1) (g : Fin d → Bool → ℝ) :
    ∫ b, (∏ k : Fin d, g k (b k)) ∂Measure.pi (fun k ↦ biasedBoolMeasure (p k)) =
      ∏ k : Fin d, ∫ x, g k x ∂biasedBoolMeasure (p k) := by
  have : ∀ k, IsProbabilityMeasure (biasedBoolMeasure (p k)) := fun k ↦
    isProbabilityMeasure_biasedBoolMeasure (hp k)
  rw [integral_fintype Integrable.of_finite]
  have hsingle : ∀ b : Fin d → Bool,
      (Measure.pi fun k ↦ biasedBoolMeasure (p k)).real {b} =
        ∏ k : Fin d, (biasedBoolMeasure (p k)).real {b k} := by
    intro b
    have hset : ({b} : Set (Fin d → Bool)) = Set.univ.pi fun k ↦ {b k} := by
      ext b'
      simp [funext_iff]
    rw [Measure.real, hset, Measure.pi_pi]
    simp only [Measure.real, ENNReal.toReal_prod]
  simp_rw [hsingle, smul_eq_mul, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k x ↦ (biasedBoolMeasure (p k)).real {x} * g k x)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [integral_fintype Integrable.of_finite]
  simp [smul_eq_mul]

private theorem integral_pi_eval_biasedBool {d : ℕ} {p : Fin d → ℝ}
    (hp : ∀ k, p k ∈ Set.Icc (-1 : ℝ) 1) (k : Fin d) (g : Bool → ℝ) :
    ∫ b, g (b k) ∂Measure.pi (fun i ↦ biasedBoolMeasure (p i)) =
      ∫ x, g x ∂biasedBoolMeasure (p k) := by
  have : ∀ i, IsProbabilityMeasure (biasedBoolMeasure (p i)) := fun i ↦
    isProbabilityMeasure_biasedBoolMeasure (hp i)
  have hfn : (fun b : Fin d → Bool ↦ g (b k)) =
      fun b ↦ ∏ i : Fin d, (if i = k then g (b i) else 1) := by
    ext b
    rw [Finset.prod_ite_eq' Finset.univ k (fun i ↦ g (b i))]
    simp
  rw [hfn, integral_pi_prod_biasedBool hp (fun i x ↦ if i = k then g x else 1)]
  rw [Finset.prod_eq_single k]
  · simp
  · intro i _ hik
    simp only [hik, ↓reduceIte, integral_const, probReal_univ, smul_eq_mul, mul_one]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

private theorem integral_pi_eval_mul_biasedBool {d : ℕ} {p : Fin d → ℝ}
    (hp : ∀ k, p k ∈ Set.Icc (-1 : ℝ) 1) {k j : Fin d} (hkj : k ≠ j)
    (g₁ g₂ : Bool → ℝ) :
    ∫ b, g₁ (b k) * g₂ (b j) ∂Measure.pi (fun i ↦ biasedBoolMeasure (p i)) =
      (∫ x, g₁ x ∂biasedBoolMeasure (p k)) * (∫ x, g₂ x ∂biasedBoolMeasure (p j)) := by
  have : ∀ i, IsProbabilityMeasure (biasedBoolMeasure (p i)) := fun i ↦
    isProbabilityMeasure_biasedBoolMeasure (hp i)
  let h : Fin d → Bool → ℝ := fun i x ↦ if i = k then g₁ x else if i = j then g₂ x else 1
  have hfn : (fun b : Fin d → Bool ↦ g₁ (b k) * g₂ (b j)) =
      fun b ↦ ∏ i : Fin d, h i (b i) := by
    ext b
    have hprod := Finset.mul_prod_erase Finset.univ (fun i ↦ h i (b i)) (Finset.mem_univ k)
    rw [← hprod]
    have hprod2 := Finset.mul_prod_erase (Finset.univ.erase k) (fun i ↦ h i (b i))
      (Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩)
    rw [← hprod2]
    have hrest : ∏ i ∈ (Finset.univ.erase k).erase j, h i (b i) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [h, hik, hij]
    rw [hrest, mul_one]
    simp [h, hkj.symm]
  rw [hfn, integral_pi_prod_biasedBool hp]
  have hprod := Finset.mul_prod_erase Finset.univ
    (fun i ↦ ∫ x, h i x ∂biasedBoolMeasure (p i)) (Finset.mem_univ k)
  rw [← hprod]
  have hprod2 := Finset.mul_prod_erase (Finset.univ.erase k)
    (fun i ↦ ∫ x, h i x ∂biasedBoolMeasure (p i))
    (Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩)
  rw [← hprod2]
  have hrest : ∏ i ∈ (Finset.univ.erase k).erase j, ∫ x, h i x ∂biasedBoolMeasure (p i) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp only [h, hik, hij, ↓reduceIte, integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [hrest, mul_one]
  simp [h, hkj.symm]

/-- Expectation of the `k`-th coordinate under `signCubeProductMeasure d p`. -/
theorem integral_coord_signCubeProductMeasure {d : ℕ} {p : Fin d → ℝ}
    (hp : ∀ k, p k ∈ Set.Icc (-1 : ℝ) 1) (k : Fin d) :
    ∫ z, z.ofLp k ∂signCubeProductMeasure d p = p k / Real.sqrt d := by
  rw [integral_signCubeProductMeasure hp]
  simp only [signCubeEmbed_apply]
  rw [integral_pi_eval_biasedBool hp k (fun x ↦ (if x then (1 : ℝ) else -1) / Real.sqrt d)]
  rw [integral_div, integral_sign_biasedBoolMeasure (hp k)]

/-- Expectation of the linear functional `z ↦ ⟪θ, z⟫_ℝ` under `signCubeProductMeasure d p`. -/
theorem integral_inner_signCubeProductMeasure {d : ℕ} {p : Fin d → ℝ}
    (hp : ∀ k, p k ∈ Set.Icc (-1 : ℝ) 1) (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ z, ⟪θ, z⟫_ℝ ∂signCubeProductMeasure d p = ⟪θ, signCubeMean d p⟫_ℝ := by
  have : ∀ k, IsProbabilityMeasure (biasedBoolMeasure (p k)) := fun k ↦
    isProbabilityMeasure_biasedBoolMeasure (hp k)
  rw [integral_signCubeProductMeasure hp]
  simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_mul_const]
  have hcoord : ∫ b, (signCubeEmbed d b).ofLp k ∂Measure.pi (fun i ↦ biasedBoolMeasure (p i)) =
      (signCubeMean d p).ofLp k := by
    rw [← integral_signCubeProductMeasure hp (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp k)]
    exact integral_coord_signCubeProductMeasure hp k
  rw [hcoord]

/-- Exact directional variance of `signCubeProductMeasure d p` along `θ`. -/
theorem integral_inner_sub_mean_sq_signCubeProductMeasure {d : ℕ} (hd : 0 < d) {p : Fin d → ℝ}
    (hp : ∀ k, p k ∈ Set.Icc (-1 : ℝ) 1) (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ z, ⟪θ, z - signCubeMean d p⟫_ℝ ^ 2 ∂signCubeProductMeasure d p =
      ∑ k : Fin d, (θ.ofLp k) ^ 2 * ((1 - (p k) ^ 2) / d) := by
  have : ∀ k, IsProbabilityMeasure (biasedBoolMeasure (p k)) := fun k ↦
    isProbabilityMeasure_biasedBoolMeasure (hp k)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [integral_signCubeProductMeasure hp]
  let c : Fin d → Bool → ℝ := fun k x ↦ ((if x then (1 : ℝ) else -1) - p k) / Real.sqrt d
  have hc_mean : ∀ k, ∫ x, c k x ∂biasedBoolMeasure (p k) = 0 := by
    intro k
    simp only [c]
    rw [integral_div, integral_sub Integrable.of_finite Integrable.of_finite,
      integral_sign_biasedBoolMeasure (hp k), integral_const, probReal_univ, smul_eq_mul, one_mul,
      sub_self, zero_div]
  have hc_sq : ∀ k, ∫ x, (c k x) ^ 2 ∂biasedBoolMeasure (p k) = (1 - (p k) ^ 2) / d := by
    intro k
    simp only [c]
    rw [integral_biasedBoolMeasure (hp k)]
    simp only [Bool.false_eq_true, ↓reduceIte, smul_eq_mul, div_pow, Real.sq_sqrt hd_pos.le]
    ring
  have hinner : ∀ b : Fin d → Bool,
      ⟪θ, signCubeEmbed d b - signCubeMean d p⟫_ℝ ^ 2 =
        ∑ k : Fin d, ∑ j : Fin d, (θ.ofLp k * θ.ofLp j) * (c k (b k) * c j (b j)) := by
    intro b
    have hlin : ⟪θ, signCubeEmbed d b - signCubeMean d p⟫_ℝ =
        ∑ k : Fin d, c k (b k) * θ.ofLp k := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, signCubeEmbed_apply,
        signCubeMean_apply, c, sub_div]
    rw [hlin, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hinner]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  rw [Finset.sum_eq_single k]
  · rw [integral_const_mul, ← sq]
    simp_rw [← sq]
    rw [integral_pi_eval_biasedBool hp k (fun x ↦ (c k x) ^ 2), hc_sq k]
  · intro j _ hjk
    rw [integral_const_mul, integral_pi_eval_mul_biasedBool hp hjk.symm (c k) (c j),
      hc_mean k, hc_mean j]
    ring
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- Directional variance bound `E[⟪θ, Z - μ_p⟫^2] ≤ ‖θ‖^2 / d` for `signCubeProductMeasure d p`. -/
theorem integral_inner_sub_mean_sq_le {d : ℕ} (hd : 0 < d) {p : Fin d → ℝ}
    (hp : ∀ k, p k ∈ Set.Icc (-1 : ℝ) 1) (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ z, ⟪θ, z - signCubeMean d p⟫_ℝ ^ 2 ∂signCubeProductMeasure d p ≤ ‖θ‖ ^ 2 / d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [integral_inner_sub_mean_sq_signCubeProductMeasure hd hp θ, EuclideanSpace.norm_sq_eq,
    Finset.sum_div]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs]
  rw [mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hd_pos.le
  have h1 : 1 - (p k) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p k)]
  nlinarith [sq_nonneg (θ.ofLp k)]

/-- Second-moment upper bound `E[⟪θ, Z⟫^2] ≤ ⟪θ, μ_p⟫^2 + ‖θ‖^2 / d` for
`signCubeProductMeasure d p`. -/
theorem integral_inner_sq_signCubeProductMeasure_le {d : ℕ} (hd : 0 < d) {p : Fin d → ℝ}
    (hp : ∀ k, p k ∈ Set.Icc (-1 : ℝ) 1) (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ z, ⟪θ, z⟫_ℝ ^ 2 ∂signCubeProductMeasure d p ≤
      ⟪θ, signCubeMean d p⟫_ℝ ^ 2 + ‖θ‖ ^ 2 / d := by
  have : ∀ k, IsProbabilityMeasure (biasedBoolMeasure (p k)) := fun k ↦
    isProbabilityMeasure_biasedBoolMeasure (hp k)
  have : IsProbabilityMeasure (signCubeProductMeasure d p) :=
    isProbabilityMeasure_signCubeProductMeasure hp
  have hdecomp : (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪θ, z⟫_ℝ ^ 2) =
      fun z ↦ ⟪θ, z - signCubeMean d p⟫_ℝ ^ 2 +
        2 * ⟪θ, signCubeMean d p⟫_ℝ * ⟪θ, z - signCubeMean d p⟫_ℝ +
        ⟪θ, signCubeMean d p⟫_ℝ ^ 2 := by
    ext z
    have hsplit : ⟪θ, z⟫_ℝ = ⟪θ, z - signCubeMean d p⟫_ℝ + ⟪θ, signCubeMean d p⟫_ℝ := by
      rw [inner_sub_right]
      ring
    rw [hsplit]
    ring
  have hcross : ∫ z, ⟪θ, z - signCubeMean d p⟫_ℝ ∂signCubeProductMeasure d p = 0 := by
    simp_rw [inner_sub_right]
    rw [integral_signCubeProductMeasure hp]
    rw [integral_sub Integrable.of_finite Integrable.of_finite]
    rw [← integral_signCubeProductMeasure hp (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪θ, z⟫_ℝ),
      integral_inner_signCubeProductMeasure hp θ, integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  have h_eq : ∫ z, ⟪θ, z⟫_ℝ ^ 2 ∂signCubeProductMeasure d p =
      (∫ z, ⟪θ, z - signCubeMean d p⟫_ℝ ^ 2 ∂signCubeProductMeasure d p) +
        ⟪θ, signCubeMean d p⟫_ℝ ^ 2 := by
    rw [hdecomp]
    rw [integral_signCubeProductMeasure hp]
    rw [integral_add (Integrable.of_finite) (Integrable.of_finite)]
    rw [integral_add (Integrable.of_finite) (Integrable.of_finite)]
    rw [← integral_signCubeProductMeasure hp
        (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪θ, z - signCubeMean d p⟫_ℝ ^ 2)]
    rw [integral_const_mul,
      ← integral_signCubeProductMeasure hp
        (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪θ, z - signCubeMean d p⟫_ℝ),
      hcross, mul_zero, add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [h_eq, add_comm]
  gcongr
  exact integral_inner_sub_mean_sq_le hd hp θ

/-- Reflection through the origin pushes `signCubeProductMeasure d p` to
`signCubeProductMeasure d (-p)`. -/
theorem map_neg_signCubeProductMeasure {d : ℕ} {p : Fin d → ℝ}
    (hp : ∀ k, p k ∈ Set.Icc (-1 : ℝ) 1) :
    (signCubeProductMeasure d p).map Neg.neg = signCubeProductMeasure d (-p) := by
  have : ∀ k, IsProbabilityMeasure (biasedBoolMeasure (p k)) := fun k ↦
    isProbabilityMeasure_biasedBoolMeasure (hp k)
  have : ∀ k, IsProbabilityMeasure (biasedBoolMeasure ((-p) k)) := fun k ↦
    isProbabilityMeasure_biasedBoolMeasure
      ⟨by simp only [Pi.neg_apply]; linarith [(hp k).2],
       by simp only [Pi.neg_apply]; linarith [(hp k).1]⟩
  rw [signCubeProductMeasure_def, signCubeProductMeasure_def]
  rw [Measure.map_map continuous_neg.measurable (measurable_signCubeEmbed d)]
  have hcomp : Neg.neg ∘ signCubeEmbed d = signCubeEmbed d ∘ (fun b k ↦ !b k) := by
    ext b k
    simp [Function.comp, signCubeEmbed_not]
  rw [hcomp, ← Measure.map_map (measurable_signCubeEmbed d) (measurable_of_finite _)]
  congr 1
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.univ_pi hs)]
  have hpre : (fun (b : Fin d → Bool) k ↦ !b k) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun k ↦ Bool.not ⁻¹' s k := by
    ext b
    simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Measure.map_apply (measurable_of_finite _) (hs k), biasedBoolMeasure_map_not]
  rfl

/-! ### Symmetric Beta prior -/

/-- The `d`-fold product of symmetric Beta distributions on `[-1, 1]` with shape parameters
`(κ / 2, κ / 2)`. -/
noncomputable def symmBetaPrior (d : ℕ) (κ : ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ fourParamBetaMeasure (κ / 2) (κ / 2) (-1) 1

/-- Definitional unfolding of `symmBetaPrior`. -/
theorem symmBetaPrior_def (d : ℕ) (κ : ℝ) :
    symmBetaPrior d κ =
      Measure.pi fun _ : Fin d ↦ fourParamBetaMeasure (κ / 2) (κ / 2) (-1) 1 := by
  rfl

/-- For `0 < κ`, `symmBetaPrior d κ` is a probability measure on `Fin d → ℝ`. -/
theorem isProbabilityMeasure_symmBetaPrior (d : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    IsProbabilityMeasure (symmBetaPrior d κ) := by
  have : IsProbabilityMeasure (fourParamBetaMeasure (κ / 2) (κ / 2) (-1) 1) :=
    isProbabilityMeasure_fourParamBetaMeasure (half_pos hκ) (half_pos hκ) (-1) 1
  rw [symmBetaPrior_def]
  infer_instance

private theorem measurePreserving_eval_symmBetaPrior (d : ℕ) {κ : ℝ} (hκ : 0 < κ) (k : Fin d) :
    MeasurePreserving (Function.eval k) (symmBetaPrior d κ)
      (fourParamBetaMeasure (κ / 2) (κ / 2) (-1) 1) := by
  have : IsProbabilityMeasure (fourParamBetaMeasure (κ / 2) (κ / 2) (-1) 1) :=
    isProbabilityMeasure_fourParamBetaMeasure (half_pos hκ) (half_pos hκ) (-1) 1
  rw [symmBetaPrior_def]
  exact MeasureTheory.measurePreserving_eval
    (fun _ : Fin d ↦ fourParamBetaMeasure (κ / 2) (κ / 2) (-1) 1) k

/-- Under `symmBetaPrior d κ` (`0 < κ`), almost every sample lies in the open cube `(-1, 1)^d`. -/
theorem ae_mem_Ioo_symmBetaPrior (d : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᵐ p ∂symmBetaPrior d κ, ∀ k : Fin d, p k ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [ae_all_iff]
  intro k
  exact (measurePreserving_eval_symmBetaPrior d hκ k).quasiMeasurePreserving.ae
    (ae_mem_Ioo_fourParamBetaMeasure (by norm_num : (-1 : ℝ) < 1))

/-- Under `symmBetaPrior d κ` (`0 < κ`), almost every sample lies in the closed cube
`[-1, 1]^d`. -/
theorem ae_mem_Icc_symmBetaPrior (d : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᵐ p ∂symmBetaPrior d κ, ∀ k : Fin d, p k ∈ Set.Icc (-1 : ℝ) 1 := by
  filter_upwards [ae_mem_Ioo_symmBetaPrior d hκ] with p hp k
  exact Set.Ioo_subset_Icc_self (hp k)

/-- Each coordinate has mean `0` under `symmBetaPrior d κ` (`0 < κ`). -/
theorem integral_coord_symmBetaPrior {d : ℕ} {κ : ℝ} (hκ : 0 < κ) (k : Fin d) :
    ∫ p, p k ∂symmBetaPrior d κ = 0 := by
  have hmp := measurePreserving_eval_symmBetaPrior d hκ k
  have hcomp : ∫ p, p k ∂symmBetaPrior d κ =
      ∫ x, x ∂fourParamBetaMeasure (κ / 2) (κ / 2) (-1) 1 := by
    rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable continuous_id.aestronglyMeasurable).symm
  rw [hcomp, integral_id_fourParamBetaMeasure (half_pos hκ) (half_pos hκ) (-1) 1]
  have hκne : κ ≠ 0 := hκ.ne'
  field_simp
  ring

/-- Each coordinate has second moment `1 / (κ + 1)` under `symmBetaPrior d κ` (`0 < κ`). -/
theorem integral_coord_sq_symmBetaPrior {d : ℕ} {κ : ℝ} (hκ : 0 < κ) (k : Fin d) :
    ∫ p, (p k) ^ 2 ∂symmBetaPrior d κ = 1 / (κ + 1) := by
  have hmp := measurePreserving_eval_symmBetaPrior d hκ k
  have hcomp : ∫ p, (p k) ^ 2 ∂symmBetaPrior d κ =
      ∫ x, x ^ 2 ∂fourParamBetaMeasure (κ / 2) (κ / 2) (-1) 1 := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (continuous_pow 2).aestronglyMeasurable]
  rw [hcomp, integral_sq_fourParamBetaMeasure_neg_one_one (half_pos hκ) (half_pos hκ)]
  have hκne : κ ≠ 0 := hκ.ne'
  have hκ1 : κ + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Expected squared norm of `signCubeMean d p` under `symmBetaPrior d κ` (`0 < d`, `0 < κ`). -/
theorem integral_norm_sq_signCubeMean_symmBetaPrior {d : ℕ} (hd : 0 < d) {κ : ℝ} (hκ : 0 < κ) :
    ∫ p, ‖signCubeMean d p‖ ^ 2 ∂symmBetaPrior d κ = 1 / (κ + 1) := by
  have : IsProbabilityMeasure (symmBetaPrior d κ) := isProbabilityMeasure_symmBetaPrior d hκ
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp_rw [norm_sq_signCubeMean hd]
  rw [integral_div, integral_finsetSum]
  · simp_rw [integral_coord_sq_symmBetaPrior hκ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro k _
    refine Integrable.of_bound
      ((continuous_apply k).pow 2).measurable.aestronglyMeasurable 1 ?_
    filter_upwards [ae_mem_Icc_symmBetaPrior d hκ] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [(hp k).1, (hp k).2]

end

end ProbabilityTheory
