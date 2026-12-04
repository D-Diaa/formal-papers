/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.GenericChaining.SudakovGrowth
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.GenericChaining.HalfSpaceCover
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.L2

/-!
# Random Hyperplane Tessellations: Basic Activations, Orthogonal Invariance, and Separation

Defines scalar threshold and sign activations, coordinatewise zero indicators, the canonical
product probability law of random threshold feature layers `(g, τ)` with `g_k ~ N(0, I_d)` and
`τ_k ~ Unif([-λ, λ])` (degenerating weakly to `δ_0` at `λ = 0`), orthogonal invariance of
standard Gaussian measure and `gaussianWidth`, and the Dirksen–Finke–Genzel point-pair separation
lower bound.

## Main definitions

* `PaperLib.ProbabilityTheory.thresholdActivation`: scalar threshold activation `1[t > 0]`.
* `PaperLib.ProbabilityTheory.signActivation`: scalar sign activation `±1`.
* `PaperLib.ProbabilityTheory.zeroIndicator`: coordinatewise zero indicator `1[x_i = 0]`.
* `PaperLib.ProbabilityTheory.symmetricUniformMeasure`: symmetric uniform law on `[-λ, λ]`
  (degenerating to `δ_0` for `λ ≤ 0`).
* `PaperLib.ProbabilityTheory.randomThresholdLayer`: random threshold feature map
  `Ψ(x)_k = σ(⟪g_k, x⟫ + τ_k)`.
* `PaperLib.ProbabilityTheory.randomThresholdLaw`: product probability law of `(g, τ)`.

## Main results

* `PaperLib.ProbabilityTheory.abs_thresholdActivation_sub_le`: slab jump decomposition for
  threshold activations.
* `PaperLib.ProbabilityTheory.symmetricUniformMeasure_Icc_sub_le`,
  `PaperLib.ProbabilityTheory.symmetricUniformMeasure_Ioc_ge`: slab and interval bounds for
  the symmetric uniform offset law.
* `PaperLib.ProbabilityTheory.measurePreserving_linearIsometryEquiv_stdGaussian`,
  `PaperLib.ProbabilityTheory.gaussianWidth_orthogonal_image`: orthogonal invariance of
  `stdGaussian` and `gaussianWidth`.
* `PaperLib.ProbabilityTheory.iIndepFun_randomThresholdLaw_coord`,
  `PaperLib.ProbabilityTheory.measurePreserving_subBlock_randomThresholdLaw`: coordinate
  independence and sub-block Gaussian projection invariance.
* `PaperLib.ProbabilityTheory.exists_randomThresholdLayer_lower_bound`: uniform point-pair
  Hamming separation lower bound for random threshold layers.

## References

* S. Dirksen and S. Mendelson, *Non-Gaussian hyperplane tessellations and robust one-bit
  compressed sensing*, J. Eur. Math. Soc. **23** (2021), 2913–2947, DOI: 10.4171/jems/1066.
* Y. Plan and R. Vershynin, *Dimension reduction by random hyperplane tessellations*, Discrete
  Comput. Geom. **51** (2014), 438–461, DOI: 10.1007/s00454-013-9561-6.
* R. Vershynin, *High-Dimensional Probability*, Cambridge Univ. Press, 2018,
  DOI: 10.1017/9781108231596.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Threshold Activation, Sign Activation, and Zero Indicator -/

section Activations

/-- Scalar threshold activation `σ(t) = 1` if `t > 0` and `0` if `t ≤ 0`. -/
def thresholdActivation (t : ℝ) : ℝ := if 0 < t then 1 else 0

/-- Definitional unfolding of `thresholdActivation`. -/
theorem thresholdActivation_def (t : ℝ) :
    thresholdActivation t = if 0 < t then 1 else 0 := by
  unfold thresholdActivation; rfl

@[simp, grind =]
theorem thresholdActivation_of_pos {t : ℝ} (ht : 0 < t) : thresholdActivation t = 1 :=
  ite_eq_left ht

@[simp, grind =]
theorem thresholdActivation_of_nonpos {t : ℝ} (ht : t ≤ 0) : thresholdActivation t = 0 :=
  ite_eq_right (not_lt.mpr ht)

theorem thresholdActivation_nonneg (t : ℝ) : 0 ≤ thresholdActivation t := by
  rw [thresholdActivation_def]
  split_ifs <;> norm_num

theorem thresholdActivation_le_one (t : ℝ) : thresholdActivation t ≤ 1 := by
  rw [thresholdActivation_def]
  split_ifs <;> norm_num

theorem thresholdActivation_eq_zero_or_one (t : ℝ) :
    thresholdActivation t = 0 ∨ thresholdActivation t = 1 := by
  rw [thresholdActivation_def]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

@[simp]
theorem thresholdActivation_eq_zero_iff (t : ℝ) : thresholdActivation t = 0 ↔ t ≤ 0 := by
  rw [thresholdActivation_def]
  split_ifs with h
  · exact ⟨fun h1 ↦ by norm_num at h1, fun ht ↦ absurd ht (not_le.mpr h)⟩
  · exact ⟨fun _ ↦ not_lt.mp h, fun _ ↦ rfl⟩

@[simp]
theorem thresholdActivation_eq_one_iff (t : ℝ) : thresholdActivation t = 1 ↔ 0 < t := by
  rw [thresholdActivation_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ by norm_num at h0, fun ht ↦ absurd ht h⟩

theorem abs_thresholdActivation_sub_le_one (a b : ℝ) :
    |thresholdActivation a - thresholdActivation b| ≤ 1 := by
  rw [abs_sub_le_iff]
  constructor <;> linarith [thresholdActivation_nonneg a, thresholdActivation_le_one a,
    thresholdActivation_nonneg b, thresholdActivation_le_one b]

/-- Slab decomposition for threshold activation jumps: if `σ(a) ≠ σ(a + b)`, then either
`|a| ≤ u` or `u < |b|`. -/
theorem abs_thresholdActivation_sub_le (a b u : ℝ) :
    |thresholdActivation a - thresholdActivation (a + b)| ≤
      (if |a| ≤ u then 1 else 0) + (if u < |b| then 1 else 0) := by
  by_cases ha : |a| ≤ u
  · rw [ite_eq_left ha]
    have hnonneg : (0 : ℝ) ≤ if u < |b| then 1 else 0 := by split_ifs <;> norm_num
    linarith [abs_thresholdActivation_sub_le_one a (a + b)]
  · rw [ite_eq_right ha]
    by_cases hb : u < |b|
    · rw [ite_eq_left hb]
      linarith [abs_thresholdActivation_sub_le_one a (a + b)]
    · rw [ite_eq_right hb, zero_add]
      have ha_gt : u < |a| := not_le.mp ha
      have hb_le : |b| ≤ u := not_lt.mp hb
      rcases lt_or_ge 0 a with ha_pos | ha_nonpos
      · have hab : 0 < a + b := by
          have := neg_le_abs b
          rw [abs_of_pos ha_pos] at ha_gt
          linarith
        rw [thresholdActivation_of_pos ha_pos, thresholdActivation_of_pos hab]
        simp
      · have ha_neg : a < 0 := lt_of_le_of_ne ha_nonpos fun h0 ↦ by
          rw [h0, abs_zero] at ha_gt
          linarith [abs_nonneg b]
        have hab : a + b ≤ 0 := by
          have := le_abs_self b
          rw [abs_of_neg ha_neg] at ha_gt
          linarith
        rw [thresholdActivation_of_nonpos ha_nonpos, thresholdActivation_of_nonpos hab]
        simp

/-- Scalar sign activation `sign(t) = +1` if `t > 0` and `-1` if `t ≤ 0`. -/
def signActivation (t : ℝ) : ℝ := if 0 < t then 1 else -1

/-- Definitional unfolding of `signActivation`. -/
theorem signActivation_def (t : ℝ) : signActivation t = if 0 < t then 1 else -1 := by
  unfold signActivation; rfl

@[simp, grind =]
theorem signActivation_of_pos {t : ℝ} (ht : 0 < t) : signActivation t = 1 :=
  ite_eq_left ht

@[simp, grind =]
theorem signActivation_of_nonpos {t : ℝ} (ht : t ≤ 0) : signActivation t = -1 :=
  ite_eq_right (not_lt.mpr ht)

theorem signActivation_eq_one_or_neg_one (t : ℝ) :
    signActivation t = 1 ∨ signActivation t = -1 := by
  rw [signActivation_def]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Coordinatewise zero-indicator vector `1[x = 0]`. -/
def zeroIndicator {ι : Type*} (x : ι → ℝ) : ι → ℝ := fun i ↦ if x i = 0 then 1 else 0

/-- Definitional unfolding of `zeroIndicator`. -/
theorem zeroIndicator_def {ι : Type*} (x : ι → ℝ) :
    zeroIndicator x = fun i ↦ if x i = 0 then 1 else 0 := by
  unfold zeroIndicator; rfl

@[simp, grind =]
theorem zeroIndicator_apply {ι : Type*} (x : ι → ℝ) (i : ι) :
    zeroIndicator x i = if x i = 0 then 1 else 0 := by
  unfold zeroIndicator; rfl

theorem zeroIndicator_nonneg {ι : Type*} (x : ι → ℝ) (i : ι) : 0 ≤ zeroIndicator x i := by
  rw [zeroIndicator_apply]
  split_ifs <;> norm_num

theorem zeroIndicator_le_one {ι : Type*} (x : ι → ℝ) (i : ι) : zeroIndicator x i ≤ 1 := by
  rw [zeroIndicator_apply]
  split_ifs <;> norm_num

theorem abs_zeroIndicator_le_one {ι : Type*} (x : ι → ℝ) (i : ι) : |zeroIndicator x i| ≤ 1 :=
  abs_le.mpr ⟨by linarith [zeroIndicator_nonneg x i], zeroIndicator_le_one x i⟩

theorem abs_zeroIndicator_sub_eq_of_zero_or_one {a b : ℝ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    |(if a = 0 then (1 : ℝ) else 0) - (if b = 0 then 1 else 0)| = |a - b| := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

end Activations

/-! ### 2. Symmetric Uniform Offset Law -/

section UniformOffset

/-- Symmetric uniform probability measure on `[-λ, λ]` for `λ > 0`, degenerating to `δ_0` at
`λ ≤ 0`. -/
def symmetricUniformMeasure (lam : ℝ) : Measure ℝ :=
  if 0 < lam then TauCeti.Probability.uniformMeasure (-lam) lam else Measure.dirac 0

/-- Definitional unfolding of `symmetricUniformMeasure`. -/
theorem symmetricUniformMeasure_def (lam : ℝ) :
    symmetricUniformMeasure lam =
      if 0 < lam then TauCeti.Probability.uniformMeasure (-lam) lam else Measure.dirac 0 := by
  unfold symmetricUniformMeasure; rfl

@[simp, grind =]
theorem symmetricUniformMeasure_of_pos {lam : ℝ} (hlam : 0 < lam) :
    symmetricUniformMeasure lam = TauCeti.Probability.uniformMeasure (-lam) lam :=
  ite_eq_left hlam

@[simp, grind =]
theorem symmetricUniformMeasure_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) :
    symmetricUniformMeasure lam = Measure.dirac 0 :=
  ite_eq_right (not_lt.mpr hlam)

instance instIsProbabilityMeasureSymmetricUniformMeasure (lam : ℝ) :
    IsProbabilityMeasure (symmetricUniformMeasure lam) := by
  rw [symmetricUniformMeasure_def]
  split_ifs with hlam
  · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  · infer_instance

theorem symmetricUniformMeasure_Icc_sub_le {lam : ℝ} (hlam : 0 < lam) (a : ℝ) {u : ℝ}
    (hu : 0 ≤ u) :
    (symmetricUniformMeasure lam).real {τ : ℝ | |a + τ| ≤ u} ≤ u / lam := by
  rw [symmetricUniformMeasure_of_pos hlam, measureReal_def,
    TauCeti.Probability.uniformMeasure_apply, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith)]
  have hsub : {τ : ℝ | |a + τ| ≤ u} ∩ Set.Ioc (-lam) lam ⊆ Set.Icc (-a - u) (-a + u) := by
    intro τ hτ
    have habs : |a + τ| ≤ u := hτ.1
    rw [abs_le] at habs
    exact ⟨by linarith, by linarith⟩
  have hvol : (volume ({τ : ℝ | |a + τ| ≤ u} ∩ Set.Ioc (-lam) lam)).toReal ≤ 2 * u := by
    have hm : volume ({τ : ℝ | |a + τ| ≤ u} ∩ Set.Ioc (-lam) lam) ≤
        volume (Set.Icc (-a - u) (-a + u)) := measure_mono hsub
    rw [Real.volume_Icc] at hm
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal (by linarith)] at htr
    linarith
  have hinv_nn : (0 : ℝ) ≤ (lam - -lam)⁻¹ := inv_nonneg.mpr (by linarith)
  calc (lam - -lam)⁻¹ * (volume ({τ : ℝ | |a + τ| ≤ u} ∩ Set.Ioc (-lam) lam)).toReal
      ≤ (lam - -lam)⁻¹ * (2 * u) := mul_le_mul_of_nonneg_left hvol hinv_nn
    _ = u / lam := by field_simp [hlam.ne']; ring

theorem symmetricUniformMeasure_Ioc_ge {lam : ℝ} (hlam : 0 < lam) {a b : ℝ}
    (ha : -lam ≤ a) (hb : b ≤ lam) (hab : a ≤ b) :
    (b - a) / (2 * lam) ≤ (symmetricUniformMeasure lam).real (Set.Ioc a b) := by
  rw [symmetricUniformMeasure_of_pos hlam, measureReal_def,
    TauCeti.Probability.uniformMeasure_apply, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith)]
  have hinter : Set.Ioc a b ∩ Set.Ioc (-lam) lam = Set.Ioc a b := by
    ext τ
    simp only [Set.mem_inter_iff, Set.mem_Ioc, and_iff_left_iff_imp]
    intro hτ
    exact ⟨lt_of_le_of_lt ha hτ.1, hτ.2.trans hb⟩
  rw [hinter, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  exact le_of_eq (by field_simp [hlam.ne']; ring)

end UniformOffset

/-! ### 3. Orthogonal Invariance of Standard Gaussian Measure and Gaussian Width -/

section OrthogonalInvariance

/-- Any linear isometry equivalence `e : E ≃ₗᵢ[ℝ] F` between finite-dimensional real inner product
spaces preserves the standard Gaussian measure. -/
theorem measurePreserving_linearIsometryEquiv_stdGaussian
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (e : E ≃ₗᵢ[ℝ] F) :
    MeasurePreserving e (stdGaussian E) (stdGaussian F) :=
  ⟨e.continuous.measurable, stdGaussian_map e⟩

private def orthogonalLinearIsometryEquiv (d : ℕ) (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 (Q.1.mulVec x.ofLp)
      invFun := fun x ↦ WithLp.toLp 2 (Q.1ᵀ.mulVec x.ofLp)
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul]
      left_inv := fun x ↦ by
        ext i
        have hmul : Q.1ᵀ * Q.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp Q.2
        simp [Matrix.mulVec_mulVec, hmul]
      right_inv := fun x ↦ by
        ext i
        have hmul : Q.1 * Q.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp Q.2
        simp [Matrix.mulVec_mulVec, hmul] }
  norm_map' := fun x ↦ by
    have hmul : Q.1ᵀ * Q.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp Q.2
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs]
    have hdot : dotProduct (Q.1.mulVec x.ofLp) (Q.1.mulVec x.ofLp) =
        dotProduct x.ofLp x.ofLp := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hmul,
        Matrix.vecMul_one]
    simpa [dotProduct, sq] using hdot

/-- Orthogonal transformations preserve the Euclidean Gaussian width of any finite subset of
`Fin d → ℝ`. -/
theorem gaussianWidth_orthogonal_image (d : ℕ) (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (A : Finset (Fin d → ℝ)) :
    gaussianWidth d (A.image (Q.1.mulVec)) = gaussianWidth d A := by
  classical
  by_cases hA : A.Nonempty
  · have hQA : (A.image (Q.1.mulVec)).Nonempty := hA.image _
    rw [gaussianWidth_def, gaussianWidth_def, dite_eq_left hQA, dite_eq_left hA]
    set γ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
    set QT : Matrix.orthogonalGroup (Fin d) ℝ :=
      ⟨Q.1ᵀ, (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mpr
        (by simpa [Matrix.transpose_transpose] using
          (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp Q.2)⟩
    have hmp_toLp : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
        γ (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      ⟨by fun_prop, map_pi_eq_stdGaussian⟩
    have hmp_rot := measurePreserving_linearIsometryEquiv_stdGaussian
      (orthogonalLinearIsometryEquiv d QT)
    have hmp_ofLp : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
        (stdGaussian (EuclideanSpace ℝ (Fin d))) γ := by
      refine ⟨by fun_prop, ?_⟩
      have hcomp : (WithLp.ofLp ∘ WithLp.toLp 2 : (Fin d → ℝ) → (Fin d → ℝ)) = id := rfl
      rw [← map_pi_eq_stdGaussian (ι := Fin d), Measure.map_map (by fun_prop) (by fun_prop),
        hcomp, Measure.map_id]
    have hmp : MeasurePreserving (fun g : Fin d → ℝ ↦ Q.1ᵀ.mulVec g) γ γ := by
      have hcomp : (fun g : Fin d → ℝ ↦ Q.1ᵀ.mulVec g) =
          WithLp.ofLp ∘ ⇑(orthogonalLinearIsometryEquiv d QT) ∘ WithLp.toLp 2 := rfl
      rw [hcomp]
      exact hmp_ofLp.comp (hmp_rot.comp hmp_toLp)
    have hcont : Continuous (fun g : Fin d → ℝ ↦ A.sup' hA (fun t ↦ ∑ i : Fin d, g i * t i)) :=
      Continuous.finset_sup'_apply hA fun t _ ↦ by fun_prop
    have hint : ∫ y : Fin d → ℝ, A.sup' hA (fun t ↦ ∑ i : Fin d, y i * t i) ∂γ =
        ∫ x : Fin d → ℝ, A.sup' hA (fun t ↦ ∑ i : Fin d, (Q.1ᵀ.mulVec x) i * t i) ∂γ := by
      conv_lhs => rw [← hmp.map_eq]
      exact integral_map hmp.aemeasurable hcont.aestronglyMeasurable
    rw [hint]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    dsimp only
    rw [Finset.sup'_image]
    refine Finset.sup'_congr hA rfl fun t _ ↦ ?_
    simp only [Function.comp_apply]
    calc ∑ i : Fin d, g i * (Q.1.mulVec t) i
        = dotProduct g (Q.1.mulVec t) := rfl
      _ = dotProduct (Q.1.vecMul g) t := Matrix.dotProduct_mulVec g Q.1 t
      _ = dotProduct (Q.1ᵀ.mulVec g) t := by rw [← Matrix.mulVec_transpose]
      _ = ∑ j : Fin d, (Q.1ᵀ.mulVec g) j * t j := rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    simp

end OrthogonalInvariance

/-! ### 4. Random Threshold Layers and Point-Pair Separation Lower Bound -/

section ThresholdLayer

/-- Random threshold feature map `Ψ(x)_k = σ(⟪g_k, x⟫ + τ_k)` for
`g : Fin K → EuclideanSpace ℝ (Fin d)` and `τ : Fin K → ℝ`. -/
def randomThresholdLayer (d K : ℕ) (g : Fin K → EuclideanSpace ℝ (Fin d)) (τ : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin K → ℝ :=
  fun k ↦ thresholdActivation (⟪g k, x⟫ + τ k)

/-- Definitional unfolding of `randomThresholdLayer`. -/
theorem randomThresholdLayer_def (d K : ℕ) (g : Fin K → EuclideanSpace ℝ (Fin d)) (τ : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    randomThresholdLayer d K g τ x = fun k ↦ thresholdActivation (⟪g k, x⟫ + τ k) := by
  unfold randomThresholdLayer; rfl

@[simp, grind =]
theorem randomThresholdLayer_apply (d K : ℕ) (g : Fin K → EuclideanSpace ℝ (Fin d)) (τ : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    randomThresholdLayer d K g τ x k = thresholdActivation (⟪g k, x⟫ + τ k) := by
  unfold randomThresholdLayer; rfl

/-- Exact self-orthogonality `⟪Ψ(x), 1[Ψ(x) = 0]⟫ = 0` for every realization of `(g, τ)`. -/
theorem sum_randomThresholdLayer_mul_zeroIndicator_self (d K : ℕ)
    (g : Fin K → EuclideanSpace ℝ (Fin d)) (τ : Fin K → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin K, randomThresholdLayer d K g τ x k *
      zeroIndicator (randomThresholdLayer d K g τ x) k = 0 := by
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [zeroIndicator_apply]
  split_ifs with hk
  · rw [hk, zero_mul]
  · simp

/-- Canonical product probability measure on `(g, τ)` with independent `g_k ~ N(0, I_d)` and
`τ_k ~ Unif([-λ, λ])` (`δ_0` when `λ ≤ 0`). -/
def randomThresholdLaw (d K : ℕ) (lam : ℝ) :
    Measure ((Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ)) :=
  (Measure.pi fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ (Fin d))).prod
    (Measure.pi fun _ : Fin K ↦ symmetricUniformMeasure lam)

/-- Definitional unfolding of `randomThresholdLaw`. -/
theorem randomThresholdLaw_def (d K : ℕ) (lam : ℝ) :
    randomThresholdLaw d K lam =
      (Measure.pi fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (Measure.pi fun _ : Fin K ↦ symmetricUniformMeasure lam) := by
  unfold randomThresholdLaw; rfl

instance instIsProbabilityMeasureRandomThresholdLaw (d K : ℕ) (lam : ℝ) :
    IsProbabilityMeasure (randomThresholdLaw d K lam) := by
  rw [randomThresholdLaw_def]
  infer_instance

private lemma measureReal_Ici_one_gaussianReal_ge :
    (1 / 10 : ℝ) ≤ (gaussianReal 0 1).real (Set.Ici (1 : ℝ)) := by
  have h0 : (gaussianReal 0 1).real (Set.Ici (0 : ℝ)) = 1 / 2 :=
    measureReal_Ici_gaussianReal_zero
  have hsplit : Set.Ici (0 : ℝ) = Set.Ico 0 1 ∪ Set.Ici 1 := by
    ext x
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ico]
    constructor
    · intro hx
      rcases lt_or_ge x 1 with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact le_trans (by norm_num) hx
  have hdisj : Disjoint (Set.Ico (0 : ℝ) 1) (Set.Ici 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2 h2
  have hunion : (gaussianReal 0 1).real (Set.Ici (0 : ℝ)) =
      (gaussianReal 0 1).real (Set.Ico 0 1) + (gaussianReal 0 1).real (Set.Ici 1) := by
    rw [hsplit]
    exact measureReal_union hdisj measurableSet_Ici
  have hIco : (gaussianReal 0 1).real (Set.Ico 0 1) ≤ 2 / 5 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, measureReal_def,
      withDensity_apply _ measurableSet_Ico]
    have hle : (∫⁻ x in Set.Ico (0 : ℝ) 1, gaussianPDF 0 1 x ∂volume) ≤
        ENNReal.ofReal (2 / 5) := by
      calc (∫⁻ x in Set.Ico (0 : ℝ) 1, gaussianPDF 0 1 x ∂volume)
          ≤ ∫⁻ _x in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (2 / 5) ∂volume := by
            refine setLIntegral_mono' measurableSet_Ico fun x _ ↦ ?_
            rw [gaussianPDF_def]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [TauCeti.Probability.gaussianPDFReal_zero_one]
            have hpi : (25 / 4 : ℝ) < 2 * π := by nlinarith [Real.pi_gt_d2]
            have hsqrt : (5 / 2 : ℝ) < √(2 * π) := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
              exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
            have hinv : (√(2 * π))⁻¹ ≤ 2 / 5 :=
              inv_le_of_inv_le₀ (by norm_num) (by linarith)
            have hexp : Real.exp (-(x ^ 2 / 2)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
            have hmul : (√(2 * π))⁻¹ * Real.exp (-(x ^ 2 / 2)) ≤ (2 / 5) * 1 :=
              mul_le_mul hinv hexp (Real.exp_pos _).le (by norm_num)
            exact hmul.trans_eq (mul_one _)
        _ = ENNReal.ofReal (2 / 5) := by
            simp [Real.volume_Ico]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hle
  linarith

private lemma measureReal_abs_inner_gt_stdGaussian_le {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real {g | lam < |⟪g, x⟫|} ≤
      ‖x‖ ^ 2 / lam ^ 2 := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hsub : {g : EuclideanSpace ℝ (Fin d) | lam < |⟪g, x⟫|} ⊆
      {g : EuclideanSpace ℝ (Fin d) | lam ^ 2 ≤ ⟪x, g⟫ ^ 2} := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rw [real_inner_comm] at hg
    nlinarith [abs_nonneg ⟪x, g⟫, sq_abs ⟪x, g⟫]
  have hint : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪x, g⟫ ^ 2) γ :=
    (TauCeti.Probability.memLp_inner_stdGaussian x 2 (by simp)).integrable_norm_pow (by norm_num)
    |>.congr (.of_forall fun g ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := γ)
    (ae_of_all _ fun g ↦ sq_nonneg ⟪x, g⟫) hint (lam ^ 2)
  rw [TauCeti.Probability.integral_sq_inner_stdGaussian] at hmarkov
  have hmono : γ.real {g | lam < |⟪g, x⟫|} ≤ γ.real {g | lam ^ 2 ≤ ⟪x, g⟫ ^ 2} :=
    measureReal_mono hsub
  rw [le_div_iff₀ (sq_pos_of_pos hlam)]
  nlinarith

private lemma hasLaw_inner_unit_stdGaussian {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) :
    HasLaw (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪g, u⟫) (gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hu_sq : ∑ i : Fin d, u.ofLp i ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hmap1 : Measure.map (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) =
      Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 := by
    rw [← map_pi_eq_stdGaussian (ι := Fin d), Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  have hfn : (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪g, u⟫) =
      (fun y : Fin d → ℝ ↦ ∑ i : Fin d, u.ofLp i * y i) ∘ WithLp.ofLp := by
    ext g
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hmeas : Measurable (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪g, u⟫) := by
    have hcont : Continuous (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪g, u⟫) := by
      simpa [real_inner_comm] using (innerSL ℝ u).continuous
    exact hcont.measurable
  refine ⟨hmeas.aemeasurable, ?_⟩
  rw [hfn, ← Measure.map_map (by fun_prop) (by fun_prop), hmap1,
    map_sum_mul_pi_gaussianReal_of_sum_sq_eq_one hu_sq]

private lemma lintegral_pi_prod_eq_prod {E : Type*} [MeasurableSpace E] (K : ℕ)
    (γ : Measure E) [IsProbabilityMeasure γ] (f : Fin K → E → ℝ≥0∞)
    (hf : ∀ k, Measurable (f k)) :
    (∫⁻ x : Fin K → E, ∏ k : Fin K, f k (x k) ∂Measure.pi fun _ : Fin K ↦ γ) =
      ∏ k : Fin K, ∫⁻ x : E, f k x ∂γ := by
  induction K with
  | zero => simp
  | succ K ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ E) 0).symm
    have hmp : MeasurePreserving e (γ.prod (Measure.pi fun _ : Fin K ↦ γ))
        (Measure.pi fun _ : Fin (K + 1) ↦ γ) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) ↦ γ) 0).symm
    rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ,
      cast_eq]
    have hprod_meas : Measurable (fun x : Fin K → E ↦ ∏ i : Fin K, f i.succ (x i)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ (hf i.succ).comp (measurable_pi_apply i)
    rw [lintegral_prod_mul (hf 0).aemeasurable hprod_meas.aemeasurable,
      ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)]

private lemma iIndepFun_prod_eval {E : Type*} [MeasurableSpace E] (K : ℕ)
    (γ : Measure E) [IsProbabilityMeasure γ] (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    iIndepFun (fun (k : Fin K) (p : (Fin K → E) × (Fin K → ℝ)) ↦ (p.1 k, p.2 k))
      ((Measure.pi fun _ : Fin K ↦ γ).prod (Measure.pi fun _ : Fin K ↦ ν)) := by
  set P1 : Measure (Fin K → E) := Measure.pi fun _ : Fin K ↦ γ
  set P2 : Measure (Fin K → ℝ) := Measure.pi fun _ : Fin K ↦ ν
  set P : Measure ((Fin K → E) × (Fin K → ℝ)) := P1.prod P2
  have hcoord : ∀ k : Fin K, Measurable (fun p : (Fin K → E) × (Fin K → ℝ) ↦ (p.1 k, p.2 k)) :=
    fun k ↦ ((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd)
  refine (iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (hcoord k).aemeasurable).mpr ?_
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_pi_iff.mpr hcoord) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (Fin K → E) × (Fin K → ℝ) ↦ fun k ↦ (p.1 k, p.2 k)) ⁻¹'
      (Set.univ.pi s) = ⋂ k : Fin K, (fun p ↦ (p.1 k, p.2 k)) ⁻¹' s k := by
    ext p; simp
  rw [hpre, Measure.prod_apply (MeasurableSet.iInter fun k ↦ (hcoord k) (hs k))]
  have hsec : ∀ g : Fin K → E,
      P2 (Prod.mk g ⁻¹' ⋂ k : Fin K, (fun p : (Fin K → E) × (Fin K → ℝ) ↦ (p.1 k, p.2 k)) ⁻¹' s k) =
        ∏ k : Fin K, ν (Prod.mk (g k) ⁻¹' s k) := by
    intro g
    have hset : Prod.mk g ⁻¹' ⋂ k : Fin K,
        (fun p : (Fin K → E) × (Fin K → ℝ) ↦ (p.1 k, p.2 k)) ⁻¹' s k =
        Set.univ.pi (fun k : Fin K ↦ Prod.mk (g k) ⁻¹' s k) := by
      ext τ; simp
    rw [hset, Measure.pi_pi]
  simp_rw [hsec]
  rw [lintegral_pi_prod_eq_prod K γ (fun k (x : E) ↦ ν (Prod.mk x ⁻¹' s k))
    (fun k ↦ measurable_measure_prodMk_left (hs k))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hmp1 := measurePreserving_eval (fun _ : Fin K ↦ γ) k
  have hmp2 := measurePreserving_eval (fun _ : Fin K ↦ ν) k
  have hmap_k : P.map (fun p : (Fin K → E) × (Fin K → ℝ) ↦ (p.1 k, p.2 k)) = γ.prod ν :=
    (hmp1.prod hmp2).map_eq
  rw [hmap_k, Measure.prod_apply (hs k)]

private lemma single_pair_lower_bound {d K : ℕ} {R_rad δ lam : ℝ}
    (hδ : 0 < δ) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ ≤ R_rad) (hy : ‖y‖ ≤ R_rad) (hxy : δ ≤ ‖x - y‖)
    (hlam : 5 * R_rad ≤ lam) {t : ℝ} (ht : 0 < t)
    (hK : 400 * (δ⁻¹ * lam * t) ≤ K) :
    (randomThresholdLaw d K lam).real {p |
      ∑ k : Fin K, randomThresholdLayer d K p.1 p.2 y k *
        zeroIndicator (randomThresholdLayer d K p.1 p.2 x) k <
        (1 / 400 : ℝ) * ‖y - x‖ * lam⁻¹ * K} ≤ Real.exp (-t) := by
  set P := randomThresholdLaw d K lam
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  set ν := symmetricUniformMeasure lam
  set Δ : ℝ := ‖y - x‖
  have hΔ_ge : δ ≤ Δ := by simpa [Δ, norm_sub_rev] using hxy
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le hδ hΔ_ge
  have hR_pos : 0 < R_rad := by
    have htri : Δ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
    linarith
  have hlam_pos : 0 < lam := by linarith
  rcases Nat.eq_zero_or_pos K with rfl | _
  · have hle0 : (400 : ℝ) * (δ⁻¹ * lam * t) ≤ 0 := by simpa using hK
    have hpos0 : 0 < (400 : ℝ) * (δ⁻¹ * lam * t) := by positivity
    exact absurd hpos0 (not_lt.mpr hle0)
  set u : EuclideanSpace ℝ (Fin d) := Δ⁻¹ • (y - x)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΔ_pos.le), inv_mul_cancel₀ hΔ_pos.ne']
  let Z : Fin K → ((Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ)) → ℝ := fun k p ↦
    randomThresholdLayer d K p.1 p.2 y k * zeroIndicator (randomThresholdLayer d K p.1 p.2 x) k
  have hZ_ind : ∀ k p, Z k p =
      if ⟪p.1 k, x⟫ + p.2 k ≤ 0 ∧ 0 < ⟪p.1 k, y⟫ + p.2 k then 1 else 0 := by
    intro k p
    dsimp [Z]
    by_cases hx0 : ⟪p.1 k, x⟫ + p.2 k ≤ 0 <;> by_cases hy0 : 0 < ⟪p.1 k, y⟫ + p.2 k
    · simp [hx0, hy0]
    · have hy' : ⟪p.1 k, y⟫ + p.2 k ≤ 0 := not_lt.mp hy0
      simp [hx0, hy0, hy']
    · have hx' : 0 < ⟪p.1 k, x⟫ + p.2 k := not_le.mp hx0
      simp [hx0, hx']
    · have hy' : ⟪p.1 k, y⟫ + p.2 k ≤ 0 := not_lt.mp hy0
      simp [hx0, hy']
  let f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun q ↦
    if ⟪q.1, x⟫ + q.2 ≤ 0 ∧ 0 < ⟪q.1, y⟫ + q.2 then 1 else 0
  have hqx_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪q.1, x⟫ + q.2) := by
    have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪x, q.1⟫ + q.2) :=
      ((innerSL ℝ x).continuous.comp continuous_fst).add continuous_snd
    simpa [real_inner_comm] using hcont.measurable
  have hqy_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪q.1, y⟫ + q.2) := by
    have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪y, q.1⟫ + q.2) :=
      ((innerSL ℝ y).continuous.comp continuous_fst).add continuous_snd
    simpa [real_inner_comm] using hcont.measurable
  have hf_meas : Measurable f :=
    Measurable.ite ((measurableSet_le hqx_meas measurable_const).inter
      (measurableSet_lt measurable_const hqy_meas)) measurable_const measurable_const
  have hcoord_meas : ∀ k : Fin K, Measurable
      (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦ (p.1 k, p.2 k)) :=
    fun k ↦ ((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd)
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦ by
    have hZ_eq : Z k = fun p ↦ f (p.1 k, p.2 k) := funext (hZ_ind k)
    rw [hZ_eq]
    exact hf_meas.comp (hcoord_meas k)
  have hZ_01 : ∀ k p, Z k p = 0 ∨ Z k p = 1 := fun k p ↦ by
    rw [hZ_ind k p]; split_ifs <;> simp
  have hZ_exp_mean : ∀ k : Fin K, Δ / (100 * lam) ≤ ∫ p, Z k p ∂P := by
    intro k
    have hmap_k : P.map (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦
        (p.1 k, p.2 k)) = γ.prod ν :=
      ((measurePreserving_eval (fun _ : Fin K ↦ γ) k).prod
        (measurePreserving_eval (fun _ : Fin K ↦ ν) k)).map_eq
    have hf_int : Integrable f (γ.prod ν) :=
      Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun q ↦ by
        dsimp [f]; split_ifs <;> simp)
    have hZk_eq : Z k = fun p ↦ f (p.1 k, p.2 k) := funext (hZ_ind k)
    rw [hZk_eq, ← integral_map (hcoord_meas k).aemeasurable hf_meas.aestronglyMeasurable,
      hmap_k, integral_prod _ hf_int]
    set Eg : Set (EuclideanSpace ℝ (Fin d)) :=
      {g | 1 ≤ ⟪g, u⟫ ∧ |⟪g, x⟫| ≤ lam ∧ |⟪g, y⟫| ≤ lam}
    have hgu_meas : Measurable (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪g, u⟫) := by
      have hcont : Continuous (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪u, g⟫) :=
        (innerSL ℝ u).continuous
      simpa [real_inner_comm] using hcont.measurable
    have hgx_meas : Measurable (fun g : EuclideanSpace ℝ (Fin d) ↦ |⟪g, x⟫|) := by
      have hcont : Continuous (fun g : EuclideanSpace ℝ (Fin d) ↦ |⟪x, g⟫|) :=
        (innerSL ℝ x).continuous.abs
      simpa [real_inner_comm] using hcont.measurable
    have hgy_meas : Measurable (fun g : EuclideanSpace ℝ (Fin d) ↦ |⟪g, y⟫|) := by
      have hcont : Continuous (fun g : EuclideanSpace ℝ (Fin d) ↦ |⟪y, g⟫|) :=
        (innerSL ℝ y).continuous.abs
      simpa [real_inner_comm] using hcont.measurable
    have hEg_meas : MeasurableSet Eg :=
      (measurableSet_le measurable_const hgu_meas).inter
        ((measurableSet_le hgx_meas measurable_const).inter
          (measurableSet_le hgy_meas measurable_const))
    have hinner_nn : ∀ g, 0 ≤ ∫ τ, f (g, τ) ∂ν := fun g ↦
      integral_nonneg fun τ ↦ by dsimp [f]; split_ifs <;> norm_num
    have hinner_Eg : ∀ g ∈ Eg, Δ / (2 * lam) ≤ ∫ τ, f (g, τ) ∂ν := by
      intro g hg
      rcases hg with ⟨hgu, hgx, hgy⟩
      rw [abs_le] at hgx hgy
      have hab : -⟪g, y⟫ ≤ -⟪g, x⟫ := by
        have hdiff : -⟪g, x⟫ - -⟪g, y⟫ = Δ * ⟪g, u⟫ := by
          simp only [u, inner_smul_right, inner_sub_right]
          field_simp [hΔ_pos.ne']; ring
        nlinarith
      have hset : (fun τ ↦ f (g, τ)) = Set.indicator (Set.Ioc (-⟪g, y⟫) (-⟪g, x⟫)) 1 := by
        ext τ
        dsimp [f, Set.indicator]
        by_cases h1 : ⟪g, x⟫ + τ ≤ 0 <;> by_cases h2 : 0 < ⟪g, y⟫ + τ
        · have hm : τ ∈ Set.Ioc (-⟪g, y⟫) (-⟪g, x⟫) := ⟨by linarith, by linarith⟩
          simp [h1, h2, hm]
        · have hm : τ ∉ Set.Ioc (-⟪g, y⟫) (-⟪g, x⟫) := fun h ↦ h2 (by linarith [h.1])
          simp [h1, h2, hm]
        · have hm : τ ∉ Set.Ioc (-⟪g, y⟫) (-⟪g, x⟫) := fun h ↦ h1 (by linarith [h.2])
          simp [h1, h2, hm]
        · have hm : τ ∉ Set.Ioc (-⟪g, y⟫) (-⟪g, x⟫) := fun h ↦ h2 (by linarith [h.1])
          simp [h1, h2, hm]
      rw [hset, integral_indicator_one measurableSet_Ioc]
      change Δ / (2 * lam) ≤ ν.real (Set.Ioc (-⟪g, y⟫) (-⟪g, x⟫))
      have hsub_len : Δ ≤ -⟪g, x⟫ - -⟪g, y⟫ := by
        have hdiff : -⟪g, x⟫ - -⟪g, y⟫ = Δ * ⟪g, u⟫ := by
          simp only [u, inner_smul_right, inner_sub_right]
          field_simp [hΔ_pos.ne']; ring
        nlinarith
      have hgeo := symmetricUniformMeasure_Ioc_ge hlam_pos (by linarith : -lam ≤ -⟪g, y⟫)
        (by linarith : -⟪g, x⟫ ≤ lam) hab
      exact le_trans (div_le_div_of_nonneg_right hsub_len (by positivity)) hgeo
    have hEg_prob : (1 / 50 : ℝ) ≤ γ.real Eg := by
      have hu_law := hasLaw_inner_unit_stdGaussian hu_norm
      have hu_ge : (1 / 10 : ℝ) ≤ γ.real {g | 1 ≤ ⟪g, u⟫} := by
        have hpre : {g : EuclideanSpace ℝ (Fin d) | 1 ≤ ⟪g, u⟫} =
            (fun g ↦ ⟪g, u⟫) ⁻¹' Set.Ici 1 := rfl
        have hm_eq : γ.real ((fun g ↦ ⟪g, u⟫) ⁻¹' Set.Ici 1) =
            (gaussianReal 0 1).real (Set.Ici 1) := by
          simp only [Measure.real, ← hu_law.map_eq]
          rw [Measure.map_apply hgu_meas measurableSet_Ici]
        rw [hpre, hm_eq]
        exact measureReal_Ici_one_gaussianReal_ge
      have hx_le : γ.real {g | lam < |⟪g, x⟫|} ≤ 1 / 25 := by
        have h1 := measureReal_abs_inner_gt_stdGaussian_le x hlam_pos
        have h2 : ‖x‖ ^ 2 / lam ^ 2 ≤ 1 / 25 := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hlam_pos) (by norm_num)]
          nlinarith [norm_nonneg x]
        exact h1.trans h2
      have hy_le : γ.real {g | lam < |⟪g, y⟫|} ≤ 1 / 25 := by
        have h1 := measureReal_abs_inner_gt_stdGaussian_le y hlam_pos
        have h2 : ‖y‖ ^ 2 / lam ^ 2 ≤ 1 / 25 := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hlam_pos) (by norm_num)]
          nlinarith [norm_nonneg y]
        exact h1.trans h2
      have hcomp_sub : {g : EuclideanSpace ℝ (Fin d) | 1 ≤ ⟪g, u⟫} ⊆
          Eg ∪ ({g | lam < |⟪g, x⟫|} ∪ {g | lam < |⟪g, y⟫|}) := by
        intro g hg
        by_cases h1 : |⟪g, x⟫| ≤ lam
        · by_cases h2 : |⟪g, y⟫| ≤ lam
          · exact Or.inl ⟨hg, h1, h2⟩
          · exact Or.inr (Or.inr (not_le.mp h2))
        · exact Or.inr (Or.inl (not_le.mp h1))
      have hun1 := measureReal_union_le (μ := γ) Eg ({g | lam < |⟪g, x⟫|} ∪ {g | lam < |⟪g, y⟫|})
      have hun2 := measureReal_union_le (μ := γ) {g | lam < |⟪g, x⟫|} {g | lam < |⟪g, y⟫|}
      have hmono := measureReal_mono (μ := γ) hcomp_sub
      linarith
    have hout_int : Integrable (fun g ↦ ∫ τ, f (g, τ) ∂ν) γ :=
      hf_int.integral_prod_left
    calc Δ / (100 * lam)
        = (1 / 50 : ℝ) * (Δ / (2 * lam)) := by ring
      _ ≤ γ.real Eg * (Δ / (2 * lam)) :=
          mul_le_mul_of_nonneg_right hEg_prob (by positivity)
      _ = ∫ g in Eg, (Δ / (2 * lam)) ∂γ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ g in Eg, (∫ τ, f (g, τ) ∂ν) ∂γ :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top γ Eg))
            hout_int.integrableOn hEg_meas hinner_Eg
      _ ≤ ∫ g, (∫ τ, f (g, τ) ∂ν) ∂γ :=
          setIntegral_le_integral hout_int (ae_of_all _ hinner_nn)
  have hindep : iIndepFun Z P := by
    have hcoord_ind := iIndepFun_prod_eval K γ ν
    have hcomp_eq : Z = fun k ↦ (fun _ : Fin K ↦ f) k ∘
        (fun (k : Fin K) (p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ)) ↦
          (p.1 k, p.2 k)) k :=
      funext fun k ↦ funext (hZ_ind k)
    rw [hcomp_eq]
    exact hcoord_ind.comp (fun _ q ↦ f q) fun _ ↦ hf_meas
  have hexp_k : ∀ k : Fin K, ∫ p, Real.exp (-Z k p) ∂P ≤ Real.exp (-(Δ / (200 * lam))) := by
    intro k
    have hint_zk : Integrable (Z k) P :=
      Integrable.of_bound (hZ_meas k).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
        rcases hZ_01 k p with h0 | h1
        · rw [h0]; norm_num
        · rw [h1]; norm_num)
    have hlin : (fun p ↦ Real.exp (-Z k p)) =
        fun p ↦ 1 - (1 - Real.exp (-1)) * Z k p := by
      ext p
      rcases hZ_01 k p with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hlin, integral_sub (integrable_const 1) (hint_zk.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    have he1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    have hμ_ge := hZ_exp_mean k
    have hΔlam_nn : 0 ≤ Δ / (100 * lam) := by positivity
    have h12 : (1 / 2 : ℝ) ≤ 1 - Real.exp (-1) := by linarith
    have hstep1 : 1 - (1 - Real.exp (-1)) * (∫ p, Z k p ∂P) ≤
        Real.exp (-((1 - Real.exp (-1)) * (∫ p, Z k p ∂P))) := by
      linarith [Real.add_one_le_exp (-((1 - Real.exp (-1)) * (∫ p, Z k p ∂P)))]
    have hstep2 : Real.exp (-((1 - Real.exp (-1)) * (∫ p, Z k p ∂P))) ≤
        Real.exp (-(Δ / (200 * lam))) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul : (1 / 2 : ℝ) * (Δ / (100 * lam)) ≤ (1 - Real.exp (-1)) * (∫ p, Z k p ∂P) :=
        mul_le_mul h12 hμ_ge hΔlam_nn (by positivity)
      have hhalf : (1 / 2 : ℝ) * (Δ / (100 * lam)) = Δ / (200 * lam) := by ring
      linarith
    exact hstep1.trans hstep2
  have hprod_int : (∫ p, ∏ k : Fin K, Real.exp (-Z k p) ∂P) =
      ∏ k : Fin K, ∫ p, Real.exp (-Z k p) ∂P :=
    iIndepFun.integral_fun_prod_comp (f := fun (_ : Fin K) (x : ℝ) ↦ Real.exp (-x))
      hindep (fun k ↦ (hZ_meas k).aemeasurable) fun _ ↦ measurable_neg.exp.aestronglyMeasurable
  have hprod_le : (∫ p, Real.exp (-∑ k : Fin K, Z k p) ∂P) ≤
      Real.exp (-(Δ * K / (200 * lam))) := by
    have hrew : (fun p ↦ Real.exp (-∑ k : Fin K, Z k p)) =
        fun p ↦ ∏ k : Fin K, Real.exp (-Z k p) := by
      ext p
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
    rw [hrew, hprod_int]
    have hprod_bound : ∏ k : Fin K, ∫ p, Real.exp (-Z k p) ∂P ≤
        ∏ _k : Fin K, Real.exp (-(Δ / (200 * lam))) := by
      refine Finset.induction_on (Finset.univ : Finset (Fin K)) (by simp) fun a s ha ih ↦ ?_
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hexp_k a) ih
        (Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
        (Real.exp_pos _).le
    calc ∏ k : Fin K, ∫ p, Real.exp (-Z k p) ∂P
        ≤ ∏ _k : Fin K, Real.exp (-(Δ / (200 * lam))) := hprod_bound
      _ = Real.exp (-(Δ / (200 * lam))) ^ K := by simp
      _ = Real.exp (K * -(Δ / (200 * lam))) := (Real.exp_nat_mul _ K).symm
      _ = Real.exp (-(Δ * K / (200 * lam))) := by ring_nf
  set thr : ℝ := (1 / 400 : ℝ) * Δ * lam⁻¹ * K
  have hsub_markov : {p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) |
      ∑ k : Fin K, Z k p < thr} ⊆
      {p | Real.exp (-thr) ≤ Real.exp (-∑ k : Fin K, Z k p)} := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    exact Real.exp_le_exp.mpr (by linarith)
  have hint_sum : Integrable (fun p ↦ Real.exp (-∑ k : Fin K, Z k p)) P := by
    refine Integrable.of_bound
      ((Finset.measurable_sum Finset.univ fun k _ ↦ hZ_meas k).neg.exp).aestronglyMeasurable
      1 (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have hsum_nn : 0 ≤ ∑ k : Fin K, Z k p :=
      Finset.sum_nonneg fun k _ ↦ by rcases hZ_01 k p with h0 | h1 <;> linarith
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (ae_of_all _ fun p ↦ (Real.exp_pos _).le) hint_sum (Real.exp (-thr))
  have hmeas_le : P.real {p | ∑ k : Fin K, Z k p < thr} ≤
      Real.exp thr * Real.exp (-(Δ * K / (200 * lam))) := by
    have h1 : Real.exp (-thr) * P.real {p | ∑ k : Fin K, Z k p < thr} ≤
        Real.exp (-(Δ * K / (200 * lam))) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub_markov)
        (Real.exp_pos (-thr)).le).trans (hmarkov.trans hprod_le)
    rw [← mul_le_mul_iff_of_pos_left (Real.exp_pos (-thr))]
    calc Real.exp (-thr) * P.real {p | ∑ k : Fin K, Z k p < thr}
        ≤ Real.exp (-(Δ * K / (200 * lam))) := h1
      _ = Real.exp (-thr) * (Real.exp thr * Real.exp (-(Δ * K / (200 * lam)))) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  refine hmeas_le.trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h_exponent_le : thr + -(Δ * K / (200 * lam)) ≤ -t := by
    have hrew : thr + -(Δ * K / (200 * lam)) = -(Δ * K / (400 * lam)) := by
      dsimp [thr]; field_simp [hlam_pos.ne']; ring
    rw [hrew, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    calc t * (400 * lam) = δ * (400 * (δ⁻¹ * lam * t)) := by
          field_simp [hδ.ne']
      _ ≤ Δ * K := mul_le_mul hΔ_ge hK (by positivity) hΔ_pos.le
  exact h_exponent_le

private lemma measurable_inner_sum_zeroIndicator (d K : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦
      ∑ k : Fin K, randomThresholdLayer d K p.1 p.2 y k *
        zeroIndicator (randomThresholdLayer d K p.1 p.2 x) k) := by
  have hinner_y : ∀ k : Fin K,
      Measurable (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦ ⟪p.1 k, y⟫) := by
    intro k
    have hcont : Continuous
        (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦ ⟪y, p.1 k⟫) :=
      (innerSL ℝ y).continuous.comp ((continuous_apply k).comp continuous_fst)
    simpa [real_inner_comm] using hcont.measurable
  have hinner_x : ∀ k : Fin K,
      Measurable (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦ ⟪p.1 k, x⟫) := by
    intro k
    have hcont : Continuous
        (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦ ⟪x, p.1 k⟫) :=
      (innerSL ℝ x).continuous.comp ((continuous_apply k).comp continuous_fst)
    simpa [real_inner_comm] using hcont.measurable
  refine Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.mul ?_ ?_
  · refine Measurable.ite (measurableSet_lt measurable_const ?_) measurable_const measurable_const
    exact (hinner_y k).add ((measurable_pi_apply k).comp measurable_snd)
  · have hrew : (fun p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) ↦
        zeroIndicator (randomThresholdLayer d K p.1 p.2 x) k) =
        fun p ↦ if ⟪p.1 k, x⟫ + p.2 k ≤ 0 then 1 else 0 := by
      ext p
      simp [zeroIndicator_apply, randomThresholdLayer_apply, thresholdActivation_eq_zero_iff]
    rw [hrew]
    refine Measurable.ite (measurableSet_le ?_ measurable_const) measurable_const measurable_const
    exact (hinner_x k).add ((measurable_pi_apply k).comp measurable_snd)

/-- **Dirksen–Finke–Genzel Point-Pair Separation Lower Bound**: with high probability over the
random threshold layer `(g, τ)`, every pair `(x⁺, x⁻) ∈ X⁺ × X⁻` at Euclidean distance `≥ δ`
satisfies `⟪Ψ(x⁺), 1[Ψ(x⁺) = 0]⟫ = 0` and `⟪Ψ(x⁻), 1[Ψ(x⁺) = 0]⟫ ≥ c_lb ‖x⁻ - x⁺‖₂ λ⁻¹ K`. -/
theorem exists_randomThresholdLayer_lower_bound :
    ∃ C_lam > 0, ∃ C_K > 0, ∃ c_lb > 0,
      ∀ {d K : ℕ} {X_pos X_neg : Finset (EuclideanSpace ℝ (Fin d))}
        {R_rad δ lam η : ℝ},
        0 < δ →
        0 < η →
        (∀ x ∈ X_pos, ‖x‖ ≤ R_rad) →
        (∀ x ∈ X_neg, ‖x‖ ≤ R_rad) →
        (∀ x ∈ X_pos, ∀ y ∈ X_neg, δ ≤ ‖x - y‖) →
        C_lam * R_rad ≤ lam →
        C_K * (δ⁻¹ * lam * Real.log (2 * (X_pos.card : ℝ) * (X_neg.card : ℝ) / η)) ≤ K →
        (randomThresholdLaw d K lam).real {p |
          (∀ x ∈ X_pos, ∑ k : Fin K, randomThresholdLayer d K p.1 p.2 x k *
            zeroIndicator (randomThresholdLayer d K p.1 p.2 x) k = 0) ∧
          (∀ x ∈ X_pos, ∀ y ∈ X_neg,
            c_lb * ‖y - x‖ * lam⁻¹ * K ≤
              ∑ k : Fin K, randomThresholdLayer d K p.1 p.2 y k *
                zeroIndicator (randomThresholdLayer d K p.1 p.2 x) k)} ≥ 1 - η := by
  refine ⟨5, by norm_num, 400, by norm_num, 1 / 400, by norm_num, ?_⟩
  intro d K X_pos X_neg R_rad δ lam η hδ hη hX_pos hX_neg hsep hlam hK
  by_cases hne : X_pos.Nonempty ∧ X_neg.Nonempty
  · rcases hne with ⟨hpos_ne, hneg_ne⟩
    have hcard_pos : 1 ≤ X_pos.card := hpos_ne.card_pos
    have hcard_neg : 1 ≤ X_neg.card := hneg_ne.card_pos
    rcases le_or_gt η 1 with hη1 | _
    · set t : ℝ := Real.log (2 * (X_pos.card : ℝ) * (X_neg.card : ℝ) / η)
      have harg_ge2 : 2 ≤ 2 * (X_pos.card : ℝ) * (X_neg.card : ℝ) / η := by
        have hp1 : (1 : ℝ) ≤ X_pos.card := by exact_mod_cast hcard_pos
        have hn1 : (1 : ℝ) ≤ X_neg.card := by exact_mod_cast hcard_neg
        rw [le_div_iff₀ hη]
        nlinarith
      have ht_pos : 0 < t := Real.log_pos (by linarith)
      let bad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          Set ((Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ)) := fun x y ↦
        {p | ∑ k : Fin K, randomThresholdLayer d K p.1 p.2 y k *
          zeroIndicator (randomThresholdLayer d K p.1 p.2 x) k <
          (1 / 400 : ℝ) * ‖y - x‖ * lam⁻¹ * K}
      have hbad_pair : ∀ x ∈ X_pos, ∀ y ∈ X_neg,
          (randomThresholdLaw d K lam).real (bad x y) ≤
            η / (2 * (X_pos.card : ℝ) * (X_neg.card : ℝ)) := by
        intro x hx y hy
        have h1 := single_pair_lower_bound hδ (hX_pos x hx) (hX_neg y hy) (hsep x hx y hy)
          hlam ht_pos hK
        have hexp : Real.exp (-t) = η / (2 * (X_pos.card : ℝ) * (X_neg.card : ℝ)) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        exact h1.trans_eq hexp
      let good : Set ((Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ)) :=
        {p | (∀ x ∈ X_pos, ∑ k : Fin K, randomThresholdLayer d K p.1 p.2 x k *
            zeroIndicator (randomThresholdLayer d K p.1 p.2 x) k = 0) ∧
          (∀ x ∈ X_pos, ∀ y ∈ X_neg,
            (1 / 400 : ℝ) * ‖y - x‖ * lam⁻¹ * K ≤
              ∑ k : Fin K, randomThresholdLayer d K p.1 p.2 y k *
                zeroIndicator (randomThresholdLayer d K p.1 p.2 x) k)}
      have hcomp : goodᶜ ⊆ ⋃ x ∈ X_pos, ⋃ y ∈ X_neg, bad x y := by
        intro p hp
        simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_forall, not_le] at hp
        have hself : ∀ x ∈ X_pos, ∑ k : Fin K, randomThresholdLayer d K p.1 p.2 x k *
            zeroIndicator (randomThresholdLayer d K p.1 p.2 x) k = 0 :=
          fun x _ ↦ sum_randomThresholdLayer_mul_zeroIndicator_self d K p.1 p.2 x
        obtain ⟨x, hx, y, hy, hlt⟩ := hp hself
        exact Set.mem_iUnion₂.mpr ⟨x, hx, Set.mem_iUnion₂.mpr ⟨y, hy, hlt⟩⟩
      have hunion_enn : (randomThresholdLaw d K lam) (goodᶜ) ≤
          ∑ x ∈ X_pos, ∑ y ∈ X_neg, (randomThresholdLaw d K lam) (bad x y) :=
        (measure_mono hcomp).trans ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ measure_biUnion_finset_le _ _))
      have hunion_real : (randomThresholdLaw d K lam).real (goodᶜ) ≤
          ∑ x ∈ X_pos, ∑ y ∈ X_neg, (randomThresholdLaw d K lam).real (bad x y) := by
        have hfin : ∑ x ∈ X_pos, ∑ y ∈ X_neg, (randomThresholdLaw d K lam) (bad x y) ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦
            measure_ne_top (randomThresholdLaw d K lam) _
        simpa only [measureReal_def,
          ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top (randomThresholdLaw d K lam) _),
          ENNReal.toReal_sum (fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦
            measure_ne_top (randomThresholdLaw d K lam) _)]
          using ENNReal.toReal_mono hfin hunion_enn
      have hbad_sum : ∑ x ∈ X_pos, ∑ y ∈ X_neg, (randomThresholdLaw d K lam).real (bad x y) ≤
          η / 2 := by
        calc ∑ x ∈ X_pos, ∑ y ∈ X_neg, (randomThresholdLaw d K lam).real (bad x y)
            ≤ ∑ _x ∈ X_pos, ∑ _y ∈ X_neg, η / (2 * (X_pos.card : ℝ) * (X_neg.card : ℝ)) :=
              Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hbad_pair x hx y hy
          _ = (X_pos.card : ℝ) * ((X_neg.card : ℝ) *
                (η / (2 * (X_pos.card : ℝ) * (X_neg.card : ℝ)))) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
          _ = η / 2 := by
              have hp0 : (X_pos.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hn0 : (X_neg.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp
      have hgood_meas : MeasurableSet good := by
        have heq : good = ⋂ x ∈ X_pos, ⋂ y ∈ X_neg, (bad x y)ᶜ := by
          ext p
          simp only [good, bad, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, not_lt]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun x _ ↦
            sum_randomThresholdLayer_mul_zeroIndicator_self d K p.1 p.2 x, h⟩⟩
        rw [heq]
        refine MeasurableSet.biInter X_pos.countable_toSet fun x _ ↦
          MeasurableSet.biInter X_neg.countable_toSet fun y _ ↦ ?_
        exact (measurableSet_lt (measurable_inner_sum_zeroIndicator d K x y) measurable_const).compl
      have hprob_comp : (randomThresholdLaw d K lam).real good =
          1 - (randomThresholdLaw d K lam).real (goodᶜ) := by
        rw [measureReal_compl hgood_meas, probReal_univ]
        ring
      linarith
    · have h1_sub_le : 1 - η ≤ 0 := by linarith
      exact h1_sub_le.trans measureReal_nonneg
  · have huniv : {p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ) |
        (∀ x ∈ X_pos, ∑ k : Fin K, randomThresholdLayer d K p.1 p.2 x k *
          zeroIndicator (randomThresholdLayer d K p.1 p.2 x) k = 0) ∧
        (∀ x ∈ X_pos, ∀ y ∈ X_neg,
          (1 / 400 : ℝ) * ‖y - x‖ * lam⁻¹ * K ≤
            ∑ k : Fin K, randomThresholdLayer d K p.1 p.2 y k *
              zeroIndicator (randomThresholdLayer d K p.1 p.2 x) k)} = Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨fun x _ ↦ sum_randomThresholdLayer_mul_zeroIndicator_self d K p.1 p.2 x, ?_⟩
      intro x hx y hy
      exfalso
      exact hne ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    rw [huniv, probReal_univ]
    linarith

/-- Coordinate pairs `(g_k, τ_k)` are mutually independent under `randomThresholdLaw d K lam`. -/
theorem iIndepFun_randomThresholdLaw_coord (d K : ℕ) (lam : ℝ) :
    iIndepFun
      (fun (k : Fin K) (p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ)) ↦
        (p.1 k, p.2 k))
      (randomThresholdLaw d K lam) :=
  iIndepFun_prod_eval K _ _

/-- Restricting the Gaussian weights of `randomThresholdLaw d K lam` along an embedding
`f : Fin ℓ ↪ Fin K` and flattening `Fin ℓ × Fin d` yields standard i.i.d. `N(0, 1)` coordinates. -/
theorem measurePreserving_subBlock_randomThresholdLaw {d K ℓ : ℕ} (lam : ℝ)
    (f : Fin ℓ ↪ Fin K) :
    MeasurePreserving
      (fun (p : (Fin K → EuclideanSpace ℝ (Fin d)) × (Fin K → ℝ)) (a : Fin ℓ × Fin d) ↦
        (p.1 (f a.1)).ofLp a.2)
      (randomThresholdLaw d K lam)
      (Measure.pi fun _ : Fin ℓ × Fin d ↦ gaussianReal 0 1) := by
  classical
  have hofLp : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    have hcomp : (WithLp.ofLp ∘ WithLp.toLp 2 : (Fin d → ℝ) → (Fin d → ℝ)) = id := rfl
    rw [← map_pi_eq_stdGaussian (ι := Fin d), Measure.map_map (by fun_prop) (by fun_prop),
      hcomp, Measure.map_id]
  let φ : (Fin K → EuclideanSpace ℝ (Fin d)) → (Fin ℓ × Fin d → ℝ) :=
    fun g a ↦ (g (f a.1)).ofLp a.2
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun a ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a.2).measurable.comp
        (measurable_pi_apply (f a.1))
  have hφ_mp : MeasurePreserving φ
      (Measure.pi fun _ : Fin K ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
      (Measure.pi fun _ : Fin ℓ × Fin d ↦ gaussianReal 0 1) := by
    refine ⟨hφ_meas, ?_⟩
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hφ_meas (MeasurableSet.univ_pi hs)]
    let t : Fin K → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
      if hk : ∃ a : Fin ℓ, f a = k then
        (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ⁻¹'
          Set.univ.pi (fun i : Fin d ↦ s (Classical.choose hk, i))
      else Set.univ
    have hpre : φ ⁻¹' Set.univ.pi s = Set.univ.pi t := by
      ext g
      simp only [φ, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, t]
      constructor
      · intro hg k
        split_ifs with hk
        · obtain ⟨a, rfl⟩ := hk
          have ha : Classical.choose (⟨a, rfl⟩ : ∃ b, f b = f a) = a :=
            f.injective (Classical.choose_spec (⟨a, rfl⟩ : ∃ b, f b = f a))
          rw [ha]
          intro i _
          exact hg (a, i)
        · exact Set.mem_univ _
      · intro hg a
        have hk : ∃ b : Fin ℓ, f b = f a.1 := ⟨a.1, rfl⟩
        have ha : Classical.choose hk = a.1 := f.injective (Classical.choose_spec hk)
        have hgk := hg (f a.1)
        rw [dite_eq_left hk, ha] at hgk
        exact hgk a.2 (Set.mem_univ _)
    rw [hpre, Measure.pi_pi]
    have hsub : (Finset.univ : Finset (Fin ℓ)).image f ⊆ Finset.univ := Finset.subset_univ _
    have hprod_sub :
        ∏ k ∈ (Finset.univ : Finset (Fin ℓ)).image f,
            stdGaussian (EuclideanSpace ℝ (Fin d)) (t k) =
          ∏ k : Fin K, stdGaussian (EuclideanSpace ℝ (Fin d)) (t k) := by
      refine Finset.prod_subset hsub fun k _ hk_not ↦ ?_
      have hnot : ¬ ∃ a : Fin ℓ, f a = k := fun ⟨a, ha⟩ ↦
        hk_not (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
      dsimp only [t]
      rw [dite_eq_right hnot, measure_univ]
    rw [← hprod_sub, Finset.prod_image (fun a _ b _ h ↦ f.injective h)]
    have hterm : ∀ a : Fin ℓ, stdGaussian (EuclideanSpace ℝ (Fin d)) (t (f a)) =
        ∏ i : Fin d, gaussianReal 0 1 (s (a, i)) := by
      intro a
      have hk : ∃ b : Fin ℓ, f b = f a := ⟨a, rfl⟩
      have ha : Classical.choose hk = a := f.injective (Classical.choose_spec hk)
      dsimp only [t]
      rw [dite_eq_left hk, ha,
        hofLp.measure_preimage (MeasurableSet.univ_pi fun i ↦ hs (a, i)).nullMeasurableSet,
        Measure.pi_pi]
    simp_rw [hterm]
    exact (Fintype.prod_prod_type (f := fun p : Fin ℓ × Fin d ↦ gaussianReal 0 1 (s p))).symm
  exact hφ_mp.comp measurePreserving_fst

end ThresholdLayer

end PaperLib.ProbabilityTheory
