module

public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Concentration.JohnsonLindenstrauss
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Failure-Probability Lower Bound for Oblivious Subspace Embeddings

This module establishes the failure-probability lower bound
`s ≥ c · min(m, log(1 / δ) / ε²)` for oblivious subspace embeddings on `ℝ^m` via a radial
Gaussian dilation argument along the kernel of a fixed sketching matrix. All results are proved
under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.stdGaussian_smul_ge_of_forall_mem`: Gaussian mass lower bound under radial
  dilation `A ↦ c • A` (`c ≥ 1`) for measurable sets contained in a ball `‖x‖² ≤ R`.
- `Matrix.stdGaussian_not_norm_mem_ge_of_mul_le`: fixed-matrix Gaussian anti-concentration bound
  showing that any `s × m` matrix with `200 * s ≤ m` and `1000 ≤ m` must distort a non-negligible
  standard Gaussian fraction of vectors in `ℝ^m`.
- `Matrix.IsObliviousSubspaceEmbedding.log_inv_delta_div_eps_sq_le`: lower bound
  `(1 / 10 ^ 13) * min m (log (1 / δ) / ε²) ≤ s` for any `(r, ε, δ)`-oblivious subspace embedding
  with `1 ≤ r ≤ m`, `0 < ε < 1 / 2`, and `0 < δ < 1 / 3`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace ProbabilityTheory

/-! ### Gaussian mass under radial dilation -/

/-- Radial dilation lower bound for the standard Gaussian measure on a finite-dimensional real
inner product space: if `1 ≤ c` and every `x ∈ A` satisfies `‖x‖ ^ 2 ≤ R`, then dilating `A` by
`c` multiplies the standard Gaussian mass by at least
`c ^ (Module.finrank ℝ E) * Real.exp (-(c ^ 2 - 1) * R / 2)`. -/
theorem stdGaussian_smul_ge_of_forall_mem {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {c R : ℝ} (hc : 1 ≤ c) {A : Set E} (hA : MeasurableSet A)
    (hbound : ∀ x ∈ A, ‖x‖ ^ 2 ≤ R) :
    c ^ (Module.finrank ℝ E) * Real.exp (-(c ^ 2 - 1) * R / 2) * (stdGaussian E).real A ≤
      (stdGaussian E).real (c • A) := by
  have hc0 : 0 < c := by linarith
  have hc_ne : c ≠ 0 := hc0.ne'
  let d : ℕ := Module.finrank ℝ E
  let u : ℝˣ := Units.mk0 c hc_ne
  have hsmul_eq : c • A = (Homeomorph.smul u) '' A := by
    ext y
    simp [Set.mem_smul_set, u]
  have hsmulA : MeasurableSet (c • A) := by
    rw [hsmul_eq]
    exact (Homeomorph.smul u).measurableEmbedding.measurableSet_image.mpr hA
  let f : E → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))
  have hf_meas : Measurable f := by
    refine Measurable.ennreal_ofReal ?_
    exact measurable_const.mul ((measurable_norm.pow_const 2).neg.div_const 2).exp
  have hdens : stdGaussian E = volume.withDensity f := by
    simpa [f, d] using TauCeti.Probability.stdGaussian_eq_withDensity_norm E
  have hmap : Measure.map (c • ·) (volume : Measure E) =
      ENNReal.ofReal (|(c ^ d)⁻¹|) • (volume : Measure E) := by
    simpa [d] using (Measure.map_addHaar_smul (μ := (volume : Measure E)) hc_ne)
  have hind_comp : ∀ x : E, (c • A).indicator f (c • x) = A.indicator (fun z ↦ f (c • z)) x := by
    intro x
    by_cases hx : x ∈ A
    · have hcx : c • x ∈ c • A := Set.smul_mem_smul_set hx
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem hcx]
    · have hcx : c • x ∉ c • A := by
        rintro ⟨z, hz, hcz⟩
        exact hx ((smul_right_injective E hc_ne hcz) ▸ hz)
      simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hcx]
  have hcov : ∫⁻ x in A, f (c • x) ∂(volume : Measure E) =
      ENNReal.ofReal (c ^ d)⁻¹ * ∫⁻ y in c • A, f y ∂(volume : Measure E) := by
    have hmeas_smul : Measurable (fun x : E ↦ c • x) := measurable_const_smul c
    have h1 : ∫⁻ y, (c • A).indicator f y ∂(Measure.map (c • ·) (volume : Measure E)) =
        ∫⁻ x, (c • A).indicator f (c • x) ∂(volume : Measure E) :=
      lintegral_map (hf_meas.indicator hsmulA) hmeas_smul
    rw [hmap, lintegral_smul_measure, smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos hc0 d)),
      lintegral_indicator hsmulA] at h1
    rw [← lintegral_indicator hA, h1]
    exact lintegral_congr fun x ↦ (hind_comp x).symm
  have hpoint : ∀ x ∈ A,
      ENNReal.ofReal (Real.exp (-(c ^ 2 - 1) * R / 2)) * f x ≤ f (c • x) := by
    intro x hx
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnorm : ‖c • x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0, mul_pow]
    have hexp_le : -(c ^ 2 - 1) * R / 2 + -‖x‖ ^ 2 / 2 ≤ -‖c • x‖ ^ 2 / 2 := by
      have hR := hbound x hx
      have hc2 : 0 ≤ c ^ 2 - 1 := by nlinarith
      rw [hnorm]
      nlinarith
    have hpi : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) := by positivity
    calc
      Real.exp (-(c ^ 2 - 1) * R / 2) *
          ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))
        = (2 * Real.pi) ^ (-(d : ℝ) / 2) *
            Real.exp (-(c ^ 2 - 1) * R / 2 + -‖x‖ ^ 2 / 2) := by
          rw [Real.exp_add]; ring
      _ ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖c • x‖ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hpi
  have hint_le :
      ENNReal.ofReal (Real.exp (-(c ^ 2 - 1) * R / 2)) * (stdGaussian E) A ≤
        ENNReal.ofReal (c ^ d)⁻¹ * (stdGaussian E) (c • A) := by
    rw [hdens, withDensity_apply _ hA, withDensity_apply _ hsmulA, ← hcov,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono_ae (hf_meas.comp (measurable_const_smul c)).aemeasurable
      (Filter.Eventually.of_forall hpoint)
  have hmul_le :
      ENNReal.ofReal (c ^ d * Real.exp (-(c ^ 2 - 1) * R / 2)) * (stdGaussian E) A ≤
        (stdGaussian E) (c • A) := by
    have hmul :
        ENNReal.ofReal (c ^ d) * (ENNReal.ofReal (Real.exp (-(c ^ 2 - 1) * R / 2)) *
          (stdGaussian E) A) ≤
        ENNReal.ofReal (c ^ d) * (ENNReal.ofReal (c ^ d)⁻¹ * (stdGaussian E) (c • A)) := by
      gcongr
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hc0.le d)] at hmul
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hc0.le d),
      mul_inv_cancel₀ (pow_pos hc0 d).ne', ENNReal.ofReal_one, one_mul] at hmul
    exact hmul
  have hreal := ENNReal.toReal_mono (measure_ne_top (stdGaussian E) (c • A)) hmul_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  simpa [Measure.real_def, d] using hreal

end ProbabilityTheory

namespace Matrix

open ProbabilityTheory

/-! ### Fixed-matrix Gaussian anti-concentration -/

section FixedMatrixLowerBound

private lemma log_one_add_ge_sub_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (t ^ 2 / (1 + t)) t := fun t ht ↦ by
    have ht1 : (0 : ℝ) < 1 + t := by linarith [show 0 ≤ t from ht]
    exact ((((hasDerivAt_id' t).const_add 1).log ht1.ne').sub
      ((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const 2))).congr_deriv
      (by field_simp; ring)
  have hle : g 0 ≤ g x := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ by have ht' : 0 ≤ t := interior_subset ht; positivity)
    (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  simp only [g, add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero] at hle
  linarith

private lemma exp_neg_seven_le : Real.exp (-7 : ℝ) ≤ 1 / 128 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h128 : (128 : ℝ) ≤ Real.exp 7 := by
    calc
      (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
      _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) h2 7
      _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h128

private lemma integrable_id_chiSquaredMeasure (d : ℕ) :
    Integrable (fun x : ℝ ↦ x) (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Nat.cast_zero, TauCeti.Probability.chiSquaredMeasure_zero]
    exact integrable_dirac (by simp)
  · have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hq : -((d : ℝ) / 2) < (1 : ℝ) := by linarith
    have hrpow : Integrable (fun x : ℝ ↦ x ^ (1 : ℝ))
        (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) :=
      (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hdpos 1).mpr hq
    refine hrpow.congr ?_
    filter_upwards [TauCeti.Probability.ae_nonneg_chiSquaredMeasure (d : ℝ)] with x _
    exact Real.rpow_one x

private lemma chiSquaredMeasure_ge_le_div {d : ℕ} {t : ℝ} (ht : 0 < t) :
    (TauCeti.Probability.chiSquaredMeasure (d : ℝ)).real {x : ℝ | t ≤ x} ≤ (d : ℝ) / t := by
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (TauCeti.Probability.ae_nonneg_chiSquaredMeasure (d : ℝ))
    (integrable_id_chiSquaredMeasure d) t
  rw [TauCeti.Probability.integral_id_chiSquaredMeasure (Nat.cast_nonneg d)] at hmarkov
  have hle : t * (TauCeti.Probability.chiSquaredMeasure (d : ℝ)).real {x : ℝ | t ≤ x} ≤
      (d : ℝ) := by
    simpa [Measure.real_def] using hmarkov
  exact (le_div_iff₀' ht).mpr hle

private lemma map_add_prod_stdGaussian_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (K : Submodule ℝ E) :
    ((stdGaussian Kᗮ).prod (stdGaussian K)).map (fun p : Kᗮ × K ↦ (p.1 : E) + (p.2 : E)) =
      stdGaussian E := by
  let F : Bool → Submodule ℝ E := fun b ↦ if b then Kᗮ else K
  have hF : Pairwise fun i j : Bool ↦ F i ⟂ F j := by
    intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · exact Submodule.isOrtho_orthogonal_right K
    · exact Submodule.isOrtho_orthogonal_left K
    · exact absurd rfl hij
  have hindep :
      IndepFun (Kᗮ.orthogonalProjectionOnto) (K.orthogonalProjectionOnto) (stdGaussian E) := by
    have hi := TauCeti.Probability.iIndepFun_orthogonalProjectionOnto_stdGaussian F hF
    simpa [F] using hi.indepFun (show true ≠ false by decide)
  have hprod :
      (stdGaussian E).map
          (fun x ↦ (Kᗮ.orthogonalProjectionOnto x, K.orthogonalProjectionOnto x)) =
        (stdGaussian Kᗮ).prod (stdGaussian K) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
      Kᗮ.orthogonalProjectionOnto.continuous.measurable.aemeasurable
      K.orthogonalProjectionOnto.continuous.measurable.aemeasurable] at hindep
    rw [hindep, Submodule.map_orthogonalProjectionOnto_stdGaussian,
      Submodule.map_orthogonalProjectionOnto_stdGaussian]
  have hadd_meas : Measurable (fun p : Kᗮ × K ↦ (p.1 : E) + (p.2 : E)) :=
    (continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd) |>.measurable
  have hproj_meas :
      Measurable (fun x : E ↦ (Kᗮ.orthogonalProjectionOnto x, K.orthogonalProjectionOnto x)) :=
    Kᗮ.orthogonalProjectionOnto.continuous.measurable.prodMk
      K.orthogonalProjectionOnto.continuous.measurable
  rw [← hprod, Measure.map_map hadd_meas hproj_meas]
  have hcomp :
      (fun p : Kᗮ × K ↦ (p.1 : E) + (p.2 : E)) ∘
        (fun x : E ↦ (Kᗮ.orthogonalProjectionOnto x, K.orthogonalProjectionOnto x)) = id := by
    funext x
    simp only [Function.comp_apply, id_eq]
    have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := K) x
    rw [add_comm] at hsum
    simp [Submodule.coe_orthogonalProjectionOnto_apply]
  rw [hcomp, Measure.map_id]

private lemma stdGaussian_real_norm_sq_preimage {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : Set ℝ} (hS : MeasurableSet S) :
    (stdGaussian E).real {x : E | ‖x‖ ^ 2 ∈ S} =
      (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ E : ℝ)).real S := by
  rw [← TauCeti.Probability.stdGaussian_map_norm_sq E, Measure.real_def, Measure.real_def,
    Measure.map_apply (measurable_norm.pow_const 2) hS]
  rfl

/-- Fixed-matrix Gaussian anti-concentration bound: for any `s × m` real matrix `S` with
`1000 ≤ m` and `200 * s ≤ m`, and any `0 < ε < 1 / 2`, the standard Gaussian mass of vectors
whose Euclidean norm is distorted by more than `ε` under `S` satisfies an explicit exponential
lower bound in terms of the non-distorted mass minus `1 / 30`. -/
theorem stdGaussian_not_norm_mem_ge_of_mul_le {s m : ℕ} (S : Matrix (Fin s) (Fin m) ℝ)
    (hm : 1000 ≤ m) (hsm : 200 * s ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let G : Set (EuclideanSpace ℝ (Fin m)) :=
      {x | (1 - ε) * ‖x‖ ≤ ‖S.toEuclideanLin x‖ ∧ ‖S.toEuclideanLin x‖ ≤ (1 + ε) * ‖x‖}
    Real.exp (-100 * ε ^ 2 * (m : ℝ) - 210 * ε * Real.sqrt (m : ℝ)) *
        ((stdGaussian (EuclideanSpace ℝ (Fin m))).real G - 1 / 30) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin m))).real Gᶜ := by
  intro G
  let E := EuclideanSpace ℝ (Fin m)
  let K : Submodule ℝ E := LinearMap.ker S.toEuclideanLin
  let k : ℕ := Module.finrank ℝ K
  let d : ℕ := Module.finrank ℝ Kᗮ
  have hdk_eq : k + d = m := by
    have h := Submodule.finrank_add_finrank_orthogonal K
    simpa [E, k, d, finrank_euclideanSpace_fin] using h
  have hrange_le : Module.finrank ℝ (LinearMap.range S.toEuclideanLin) ≤ s := by
    have h := Submodule.finrank_le (LinearMap.range S.toEuclideanLin)
    simpa [finrank_euclideanSpace_fin] using h
  have hrn : Module.finrank ℝ (LinearMap.range S.toEuclideanLin) + k = m := by
    have h := LinearMap.finrank_range_add_finrank_ker S.toEuclideanLin
    simpa [E, K, k, finrank_euclideanSpace_fin] using h
  have hds : d ≤ s := by omega
  have hk_le_m : k ≤ m := by omega
  have h199d : 199 * d ≤ k := by omega
  have hk_ge : 995 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hsqrtk_ge : (30 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg k)]
    have : (900 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 900 ≤ k by omega)
    linarith
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := by linarith
  -- Measurability of `G` and product decomposition of `stdGaussian E`.
  have hS_cont : Continuous (fun x : E ↦ ‖S.toEuclideanLin x‖) :=
    S.toEuclideanLin.continuous_of_finiteDimensional.norm
  have hG_closed : IsClosed G :=
    (isClosed_le (continuous_const.mul continuous_norm) hS_cont).inter
      (isClosed_le hS_cont (continuous_const.mul continuous_norm))
  have hG_meas : MeasurableSet G := hG_closed.measurableSet
  let addMap : Kᗮ × K → E := fun p ↦ (p.1 : E) + (p.2 : E)
  have hadd_cont : Continuous addMap :=
    (continuous_subtype_val.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)
  have hadd_meas : Measurable addMap := hadd_cont.measurable
  let μprod : Measure (Kᗮ × K) := (stdGaussian Kᗮ).prod (stdGaussian K)
  have hmap_add : μprod.map addMap = stdGaussian E := map_add_prod_stdGaussian_eq K
  have hmeas_G : (stdGaussian E).real G = μprod.real (addMap ⁻¹' G) := by
    rw [← hmap_add, Measure.real_def, Measure.map_apply hadd_meas hG_meas, Measure.real_def]
  have hmeas_Gc : (stdGaussian E).real Gᶜ = μprod.real (addMap ⁻¹' Gᶜ) := by
    rw [← hmap_add, Measure.real_def, Measure.map_apply hadd_meas hG_meas.compl, Measure.real_def]
  -- Typical set `B` in `Kᗮ × K` and bound `μprod.real Bᶜ ≤ 1 / 30`.
  let R : ℝ := (1 + 6 / Real.sqrt (k : ℝ)) * (k : ℝ)
  let B : Set (Kᗮ × K) :=
    {p | ‖p.1‖ ^ 2 ≤ ‖p.2‖ ^ 2 ∧ (k : ℝ) / 2 ≤ ‖p.2‖ ^ 2 ∧ ‖p.2‖ ^ 2 ≤ R}
  have hB_closed : IsClosed B := by
    have h1 : Continuous (fun p : Kᗮ × K ↦ ‖p.1‖ ^ 2) := (continuous_fst.norm).pow 2
    have h2 : Continuous (fun p : Kᗮ × K ↦ ‖p.2‖ ^ 2) := (continuous_snd.norm).pow 2
    exact (isClosed_le h1 h2).inter ((isClosed_le continuous_const h2).inter
      (isClosed_le h2 continuous_const))
  have hB_meas : MeasurableSet B := hB_closed.measurableSet
  have hBc_sub : Bᶜ ⊆
      {p : Kᗮ × K | ‖p.2‖ ^ 2 ≤ (1 - 1 / 2) * (k : ℝ)} ∪
      ({p : Kᗮ × K | R ≤ ‖p.2‖ ^ 2} ∪
        {p : Kᗮ × K | (k : ℝ) / 2 ≤ ‖p.1‖ ^ 2}) := by
    intro p hp
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    apply hp
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hB_low : μprod.real {p : Kᗮ × K | ‖p.2‖ ^ 2 ≤ (1 - 1 / 2) * (k : ℝ)} ≤ 1 / 128 := by
    have hset : {p : Kᗮ × K | ‖p.2‖ ^ 2 ≤ (1 - 1 / 2) * (k : ℝ)} =
        (Set.univ : Set Kᗮ) ×ˢ {w : K | ‖w‖ ^ 2 ≤ (1 - 1 / 2) * (k : ℝ)} := by
      ext p; simp
    rw [hset, Measure.real_def, Measure.prod_prod, measure_univ, one_mul, ← Measure.real_def]
    have hm1 : MeasurableSet {x : ℝ | x ≤ (1 - 1 / 2) * (k : ℝ)} :=
      (isClosed_le continuous_id continuous_const).measurableSet
    change (stdGaussian K).real {w : K | ‖w‖ ^ 2 ∈ {x : ℝ | x ≤ (1 - 1 / 2) * (k : ℝ)}} ≤ 1 / 128
    rw [stdGaussian_real_norm_sq_preimage (E := K) hm1]
    have htail := chiSquaredMeasure_le_le_exp_sq (Nat.cast_nonneg k) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine htail.trans ?_
    have hexp : -(k : ℝ) * (1 / 2 : ℝ) ^ 2 / 4 ≤ -7 := by
      have : (995 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
      linarith
    exact (Real.exp_le_exp.mpr hexp).trans exp_neg_seven_le
  have hB_high : μprod.real {p : Kᗮ × K | R ≤ ‖p.2‖ ^ 2} ≤ 1 / 128 := by
    have hset : {p : Kᗮ × K | R ≤ ‖p.2‖ ^ 2} =
        (Set.univ : Set Kᗮ) ×ˢ {w : K | R ≤ ‖w‖ ^ 2} := by
      ext p; simp
    rw [hset, Measure.real_def, Measure.prod_prod, measure_univ, one_mul, ← Measure.real_def]
    have hm2 : MeasurableSet {x : ℝ | R ≤ x} :=
      (isClosed_le continuous_const continuous_id).measurableSet
    change (stdGaussian K).real {w : K | ‖w‖ ^ 2 ∈ {x : ℝ | R ≤ x}} ≤ 1 / 128
    rw [stdGaussian_real_norm_sq_preimage (E := K) hm2]
    let η : ℝ := 6 / Real.sqrt (k : ℝ)
    have hη0 : 0 ≤ η := by positivity
    have htail := chiSquaredMeasure_ge_le_exp (Nat.cast_nonneg k) hη0
    refine htail.trans ?_
    have hsq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    have hkη2 : (k : ℝ) * η ^ 2 = 36 := by
      dsimp only [η]
      rw [div_pow, hsq]
      field_simp [hk_pos.ne']
      ring
    have hkη3 : (k : ℝ) * η ^ 3 = 216 / Real.sqrt (k : ℝ) := by
      have : (k : ℝ) * η ^ 3 = ((k : ℝ) * η ^ 2) * η := by ring
      rw [this, hkη2]
      dsimp only [η]
      ring
    have h216 : 216 / Real.sqrt (k : ℝ) ≤ 216 / 30 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrtk_ge
    have hexp : -(k : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2 ≤ -7 := by
      have hrew : -(k : ℝ) * (η ^ 2 / 2 - η ^ 3 / 3) / 2 =
          -(((k : ℝ) * η ^ 2) / 4 - ((k : ℝ) * η ^ 3) / 6) := by ring
      rw [hrew, hkη2, hkη3]
      linarith
    exact (Real.exp_le_exp.mpr hexp).trans exp_neg_seven_le
  have hB_u : μprod.real {p : Kᗮ × K | (k : ℝ) / 2 ≤ ‖p.1‖ ^ 2} ≤ 2 / 199 := by
    have hset : {p : Kᗮ × K | (k : ℝ) / 2 ≤ ‖p.1‖ ^ 2} =
        {u : Kᗮ | (k : ℝ) / 2 ≤ ‖u‖ ^ 2} ×ˢ (Set.univ : Set K) := by
      ext p; simp
    rw [hset, Measure.real_def, Measure.prod_prod, measure_univ, mul_one, ← Measure.real_def]
    have hm3 : MeasurableSet {x : ℝ | (k : ℝ) / 2 ≤ x} :=
      (isClosed_le continuous_const continuous_id).measurableSet
    change (stdGaussian Kᗮ).real {u : Kᗮ | ‖u‖ ^ 2 ∈ {x : ℝ | (k : ℝ) / 2 ≤ x}} ≤ 2 / 199
    rw [stdGaussian_real_norm_sq_preimage (E := Kᗮ) hm3]
    refine (chiSquaredMeasure_ge_le_div (by positivity : (0 : ℝ) < (k : ℝ) / 2)).trans ?_
    have h199d' : 199 * (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast h199d
    rw [div_div_eq_mul_div, div_le_div_iff₀ hk_pos (by norm_num)]
    linarith
  have hBc_le : μprod.real Bᶜ ≤ 1 / 30 := by
    have h1 := measureReal_mono (μ := μprod) hBc_sub
    have h2 := measureReal_union_le (μ := μprod)
      {p : Kᗮ × K | ‖p.2‖ ^ 2 ≤ (1 - 1 / 2) * (k : ℝ)}
      ({p : Kᗮ × K | R ≤ ‖p.2‖ ^ 2} ∪ {p : Kᗮ × K | (k : ℝ) / 2 ≤ ‖p.1‖ ^ 2})
    have h3 := measureReal_union_le (μ := μprod)
      {p : Kᗮ × K | R ≤ ‖p.2‖ ^ 2}
      {p : Kᗮ × K | (k : ℝ) / 2 ≤ ‖p.1‖ ^ 2}
    linarith
  -- Radial dilation along `K` sends every slice of `addMap ⁻¹' G ∩ B` into `addMap ⁻¹' Gᶜ`.
  let c : ℝ := 1 + 10 * ε
  have hc1 : 1 ≤ c := by linarith
  have hc_pos : 0 < c := by linarith
  let Egood : Set (Kᗮ × K) := addMap ⁻¹' G ∩ B
  let Ebad : Set (Kᗮ × K) := addMap ⁻¹' Gᶜ
  have hEgood_meas : MeasurableSet Egood := (hG_meas.preimage hadd_meas).inter hB_meas
  have hEbad_meas : MeasurableSet Ebad := hG_meas.compl.preimage hadd_meas
  have hslice_sub : ∀ u : Kᗮ, c • (Prod.mk u ⁻¹' Egood) ⊆ Prod.mk u ⁻¹' Ebad := by
    rintro u _ ⟨w, ⟨hwG, hwB⟩, rfl⟩
    change addMap (u, c • w) ∉ G
    intro hcwG
    have hSw : S.toEuclideanLin (w : E) = 0 := w.2
    have hSu_eq : S.toEuclideanLin (addMap (u, c • w)) = S.toEuclideanLin (addMap (u, w)) := by
      simp [addMap, map_add, map_smul, hSw]
    have hinner : ⟪(u : E), (w : E)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact u.2 (w : E) w.2
    have hnorm_uw : ‖addMap (u, w)‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
      change ‖(u : E) + (w : E)‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2
      rw [norm_add_sq_real, hinner]
      simp
    have hnorm_ucw : ‖addMap (u, c • w)‖ ^ 2 = ‖u‖ ^ 2 + c ^ 2 * ‖w‖ ^ 2 := by
      change ‖(u : E) + (c • (w : E))‖ ^ 2 = ‖u‖ ^ 2 + c ^ 2 * ‖w‖ ^ 2
      rw [norm_add_sq_real, inner_smul_right, hinner, norm_smul, Real.norm_eq_abs,
        abs_of_pos hc_pos, mul_pow]
      simp
    have hle_norm : (1 - ε) * ‖addMap (u, c • w)‖ ≤ (1 + ε) * ‖addMap (u, w)‖ := by
      have h1 := hcwG.1
      rw [hSu_eq] at h1
      exact h1.trans hwG.2
    have hsq_le :
        (1 - ε) ^ 2 * (‖u‖ ^ 2 + c ^ 2 * ‖w‖ ^ 2) ≤ (1 + ε) ^ 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
      have h1 : ((1 - ε) * ‖addMap (u, c • w)‖) ^ 2 ≤ ((1 + ε) * ‖addMap (u, w)‖) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) hle_norm 2
      rw [mul_pow, mul_pow, hnorm_ucw, hnorm_uw] at h1
      exact h1
    have hprod_gt : 1 + 4 * ε < (1 - ε) * c := by
      dsimp only [c]
      nlinarith only [hε0, hε1]
    have hsq_gt : (1 + 4 * ε) ^ 2 < ((1 - ε) * c) ^ 2 := by nlinarith only [hprod_gt, hε0]
    have hpoly_pos : 0 < (1 - ε) ^ 2 * c ^ 2 - (1 + ε) ^ 2 - 4 * ε := by
      have hmul : ((1 - ε) * c) ^ 2 = (1 - ε) ^ 2 * c ^ 2 := mul_pow _ _ 2
      nlinarith only [hsq_gt, hmul, hε0]
    have hw_pos : 0 < ‖w‖ ^ 2 := by linarith [hwB.2.1]
    have hu_le_w : ‖u‖ ^ 2 ≤ ‖w‖ ^ 2 := hwB.1
    have hdiff_pos : 0 < (1 - ε) ^ 2 * (‖u‖ ^ 2 + c ^ 2 * ‖w‖ ^ 2) -
        (1 + ε) ^ 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
      have hrew : (1 - ε) ^ 2 * (‖u‖ ^ 2 + c ^ 2 * ‖w‖ ^ 2) -
          (1 + ε) ^ 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) =
          4 * ε * (‖w‖ ^ 2 - ‖u‖ ^ 2) +
            ((1 - ε) ^ 2 * c ^ 2 - (1 + ε) ^ 2 - 4 * ε) * ‖w‖ ^ 2 := by ring
      rw [hrew]
      have hterm1 : 0 ≤ 4 * ε * (‖w‖ ^ 2 - ‖u‖ ^ 2) :=
        mul_nonneg (by linarith only [hε0]) (sub_nonneg.mpr hu_le_w)
      have hterm2 : 0 < ((1 - ε) ^ 2 * c ^ 2 - (1 + ε) ^ 2 - 4 * ε) * ‖w‖ ^ 2 :=
        mul_pos hpoly_pos hw_pos
      linarith only [hterm1, hterm2]
    linarith only [hsq_le, hdiff_pos]
  -- Integrate the slice inequality over `u : Kᗮ`.
  let α : ℝ := c ^ k * Real.exp (-(c ^ 2 - 1) * R / 2)
  have hα_nonneg : 0 ≤ α := by positivity
  have hslice_enn : ∀ u : Kᗮ,
      ENNReal.ofReal α * (stdGaussian K) (Prod.mk u ⁻¹' Egood) ≤
        (stdGaussian K) (Prod.mk u ⁻¹' Ebad) := by
    intro u
    have hAu_meas : MeasurableSet (Prod.mk u ⁻¹' Egood) :=
      hEgood_meas.preimage (measurable_const.prodMk measurable_id)
    have hbound : ∀ w ∈ Prod.mk u ⁻¹' Egood, ‖w‖ ^ 2 ≤ R := fun w hw ↦ hw.2.2.2
    have hdil := stdGaussian_smul_ge_of_forall_mem hc1 hAu_meas hbound
    have hmono : (stdGaussian K).real (c • (Prod.mk u ⁻¹' Egood)) ≤
        (stdGaussian K).real (Prod.mk u ⁻¹' Ebad) :=
      measureReal_mono (hslice_sub u)
    have hreal : α * (stdGaussian K).real (Prod.mk u ⁻¹' Egood) ≤
        (stdGaussian K).real (Prod.mk u ⁻¹' Ebad) := hdil.trans hmono
    have henn := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul hα_nonneg, Measure.real_def, Measure.real_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal (measure_ne_top _ _)] at henn
    exact henn
  have hprod_enn : ENNReal.ofReal α * μprod Egood ≤ μprod Ebad := by
    rw [Measure.prod_apply hEgood_meas, Measure.prod_apply hEbad_meas,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono hslice_enn
  have hprod_real : α * μprod.real Egood ≤ μprod.real Ebad := by
    have h := ENNReal.toReal_mono (measure_ne_top μprod Ebad) hprod_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα_nonneg] at h
    simpa [Measure.real_def] using h
  -- Relate `μprod.real Egood` to `(stdGaussian E).real G - 1 / 30` and lower-bound `α`.
  have hG_sub : addMap ⁻¹' G ⊆ Egood ∪ Bᶜ := by
    intro p hp
    by_cases hB : p ∈ B
    · exact Or.inl ⟨hp, hB⟩
    · exact Or.inr hB
  have hgood_ge : (stdGaussian E).real G - 1 / 30 ≤ μprod.real Egood := by
    have h1 := measureReal_mono (μ := μprod) hG_sub
    have h2 := measureReal_union_le (μ := μprod) Egood Bᶜ
    rw [hmeas_G]
    linarith
  have hα_ge : Real.exp (-100 * ε ^ 2 * (m : ℝ) - 210 * ε * Real.sqrt (m : ℝ)) ≤ α := by
    have hlog := log_one_add_ge_sub_sq_div_two (by positivity : (0 : ℝ) ≤ 10 * ε)
    have hck : c ^ k = Real.exp ((k : ℝ) * Real.log c) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hc_pos, mul_comm]
    have hR_eq : R = (k : ℝ) + 6 * Real.sqrt (k : ℝ) := by
      dsimp only [R]
      have hdiv : (k : ℝ) / Real.sqrt (k : ℝ) = Real.sqrt (k : ℝ) := by
        rw [div_eq_iff hsqrtk_pos.ne', Real.mul_self_sqrt (Nat.cast_nonneg k)]
      calc
        (1 + 6 / Real.sqrt (k : ℝ)) * (k : ℝ) =
            (k : ℝ) + 6 * ((k : ℝ) / Real.sqrt (k : ℝ)) := by ring
        _ = (k : ℝ) + 6 * Real.sqrt (k : ℝ) := by rw [hdiv]
    have hα_exp : α = Real.exp ((k : ℝ) * Real.log c - (c ^ 2 - 1) * R / 2) := by
      dsimp only [α]
      rw [hck, ← Real.exp_add]
      congr 1
      ring
    rw [hα_exp]
    refine Real.exp_le_exp.mpr ?_
    have hk_le_m' : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_le_m
    have hsqrt_le : Real.sqrt (k : ℝ) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hk_le_m'
    have h1 : (k : ℝ) * (10 * ε - (10 * ε) ^ 2 / 2) ≤ (k : ℝ) * Real.log c :=
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)
    have h2 : (c ^ 2 - 1) * R / 2 =
        10 * ε * (k : ℝ) + 50 * ε ^ 2 * (k : ℝ) + 60 * ε * Real.sqrt (k : ℝ) +
          300 * ε ^ 2 * Real.sqrt (k : ℝ) := by
      rw [hR_eq]
      dsimp only [c]
      ring
    have h3 : 300 * ε ^ 2 * Real.sqrt (k : ℝ) ≤ 150 * ε * Real.sqrt (k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right (by linarith only [hε1] : 2 * ε ≤ 1)
        (mul_nonneg hε0.le hsqrtk_pos.le)
      have h150 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 150)
      linarith only [h150]
    have h4 : -100 * ε ^ 2 * (m : ℝ) ≤ -100 * ε ^ 2 * (k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hk_le_m' (by positivity : 0 ≤ 100 * ε ^ 2)
      linarith only [hmul]
    have h5 : -210 * ε * Real.sqrt (m : ℝ) ≤ -210 * ε * Real.sqrt (k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 210 * ε)
      linarith only [hmul]
    linarith only [h1, h2, h3, h4, h5]
  by_cases hpos : 0 ≤ (stdGaussian E).real G - 1 / 30
  · rw [hmeas_Gc]
    calc
      Real.exp (-100 * ε ^ 2 * (m : ℝ) - 210 * ε * Real.sqrt (m : ℝ)) *
          ((stdGaussian E).real G - 1 / 30)
        ≤ α * ((stdGaussian E).real G - 1 / 30) := mul_le_mul_of_nonneg_right hα_ge hpos
      _ ≤ α * μprod.real Egood := mul_le_mul_of_nonneg_left hgood_ge hα_nonneg
      _ ≤ μprod.real Ebad := hprod_real
  · push Not at hpos
    have hlhs : Real.exp (-100 * ε ^ 2 * (m : ℝ) - 210 * ε * Real.sqrt (m : ℝ)) *
        ((stdGaussian E).real G - 1 / 30) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hpos.le
    exact hlhs.trans measureReal_nonneg

end FixedMatrixLowerBound

/-! ### Failure-probability lower bound for oblivious subspace embeddings -/

section ObliviousLowerBound

private noncomputable def padZeroLinearMap (m₀ m : ℕ) :
    EuclideanSpace ℝ (Fin m₀) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
  { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin m ↦ if hi : i.1 < m₀ then x.ofLp ⟨i.1, hi⟩ else 0)
    map_add' := fun x y ↦ by
      apply WithLp.ofLp_injective 2
      ext i
      by_cases hi : i.1 < m₀ <;> simp [hi]
    map_smul' := fun r x ↦ by
      apply WithLp.ofLp_injective 2
      ext i
      by_cases hi : i.1 < m₀ <;> simp [hi] }

private lemma norm_padZeroLinearMap {m₀ m : ℕ} (h : m₀ ≤ m)
    (x : EuclideanSpace ℝ (Fin m₀)) :
    ‖padZeroLinearMap m₀ m x‖ = ‖x‖ := by
  have hsq : ‖padZeroLinearMap m₀ m x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ i.1 < m₀)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < m₀),
        ‖(padZeroLinearMap m₀ m x) i‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hnot : ¬ i.1 < m₀ := (Finset.mem_filter.mp hi).2
      simp [padZeroLinearMap, hnot]
    rw [hzero, add_zero]
    symm
    refine Finset.sum_bij (fun j _ ↦ Fin.castLE h j) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
    · intro j₁ _ j₂ _ hEq
      exact Fin.castLE_injective h hEq
    · intro i hi
      have hlt : i.1 < m₀ := (Finset.mem_filter.mp hi).2
      exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _
      simp [padZeroLinearMap]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma submatrix_toEuclideanLin_eq_padZero {s m₀ m : ℕ} (h : m₀ ≤ m)
    (S : Matrix (Fin s) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m₀)) :
    (S.submatrix id (Fin.castLE h)).toEuclideanLin x =
      S.toEuclideanLin (padZeroLinearMap m₀ m x) := by
  apply WithLp.ofLp_injective 2
  ext i
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, submatrix_apply, id_eq,
    padZeroLinearMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ j.1 < m₀)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 < m₀),
      S i j * (if hi : j.1 < m₀ then x.ofLp ⟨j.1, hi⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hnot : ¬ j.1 < m₀ := (Finset.mem_filter.mp hj).2
    simp [hnot]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun j _ ↦ Fin.castLE h j) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  · intro j₁ _ j₂ _ hEq
    exact Fin.castLE_injective h hEq
  · intro j hj
    have hlt : j.1 < m₀ := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _
    simp

private lemma exists_slice_le_of_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (α × β)} (hE : MeasurableSet E) {δ : ℝ}
    (hprod : (μ.prod ν) E ≤ ENNReal.ofReal δ) :
    ∃ a : α, ν (Prod.mk a ⁻¹' E) ≤ ENNReal.ofReal δ := by
  by_contra hnot
  push Not at hnot
  let g : α → ℝ≥0∞ := fun a ↦ ν (Prod.mk a ⁻¹' E) - ENNReal.ofReal δ
  have hf_meas : Measurable (fun a : α ↦ ν (Prod.mk a ⁻¹' E)) :=
    measurable_measure_prodMk_left hE
  have hg_meas : Measurable g := hf_meas.sub measurable_const
  have hadd : ∀ a : α, ν (Prod.mk a ⁻¹' E) = ENNReal.ofReal δ + g a := fun a ↦
    (add_tsub_cancel_of_le (hnot a).le).symm
  have hint : ∫⁻ a, ν (Prod.mk a ⁻¹' E) ∂μ = ENNReal.ofReal δ + ∫⁻ a, g a ∂μ := by
    calc
      ∫⁻ a, ν (Prod.mk a ⁻¹' E) ∂μ = ∫⁻ a, (ENNReal.ofReal δ + g a) ∂μ :=
        lintegral_congr hadd
      _ = (∫⁻ _ : α, ENNReal.ofReal δ ∂μ) + ∫⁻ a, g a ∂μ :=
        lintegral_add_left measurable_const _
      _ = ENNReal.ofReal δ + ∫⁻ a, g a ∂μ := by
        rw [lintegral_const, measure_univ, mul_one]
  rw [Measure.prod_apply hE, hint] at hprod
  have hg0 : ∫⁻ a, g a ∂μ = 0 := by
    have hle : ENNReal.ofReal δ + ∫⁻ a, g a ∂μ ≤ ENNReal.ofReal δ + 0 := by
      simpa using hprod
    exact nonpos_iff_eq_zero.mp
      ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle)
  have hae : g =ᵐ[μ] 0 := (lintegral_eq_zero_iff hg_meas).mp hg0
  have hne : ∃ a : α, g a = 0 := by
    by_contra hall
    push Not at hall
    have hzero : μ Set.univ = 0 := by
      have hsub : (Set.univ : Set α) ⊆ {a | g a ≠ 0} := fun a _ ↦ hall a
      exact measure_mono_null hsub hae
    rw [measure_univ] at hzero
    exact one_ne_zero hzero
  obtain ⟨a, ha⟩ := hne
  have hpos : 0 < g a := tsub_pos_of_lt (hnot a)
  exact hpos.ne' ha

/-- Failure-probability lower bound for oblivious subspace embeddings: any `(r, ε, δ)`-oblivious
subspace embedding into `ℝ^s` on `ℝ^m` with `1 ≤ r ≤ m`, `0 < ε < 1 / 2`, and `0 < δ < 1 / 3`
requires `s ≥ (1 / 10 ^ 13) * min m (Real.log (1 / δ) / ε ^ 2)`. -/
theorem IsObliviousSubspaceEmbedding.log_inv_delta_div_eps_sq_le
    {m s r : ℕ} {μ : Measure (Matrix (Fin s) (Fin m) ℝ)} {ε δ : ℝ}
    (hr : 1 ≤ r) (hrm : r ≤ m) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3)
    (hμ : IsObliviousSubspaceEmbedding μ r ε δ) :
    (1 / 10 ^ 13 : ℝ) * min (m : ℝ) (Real.log (1 / δ) / ε ^ 2) ≤ (s : ℝ) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hμ1 : IsObliviousSubspaceEmbedding μ 1 ε δ := hμ.mono_rank hr hrm
  -- Step 1: `1 ≤ s`, since a 1D subspace must be embedded injectively by some matrix `S`.
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have hs_eq : s = 0 := by omega
    subst hs_eq
    let e0 : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he0_ne : e0 ≠ 0 := by
      intro h0
      have hval := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v ⟨0, by omega⟩) h0
      simp [e0, EuclideanSpace.single] at hval
    let W0 : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ ({e0} : Set _)
    have hW0 : Module.finrank ℝ W0 = 1 := finrank_span_singleton he0_ne
    have hprob := hμ1.prob_subspace_ge hW0
    have hne : {S : Matrix (Fin 0) (Fin m) ℝ | S.IsNormSubspaceEmbedding W0 ε}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, measureReal_empty] at hprob
      linarith
    obtain ⟨S, hS⟩ := hne
    have hS0 : S.toEuclideanLin e0 = 0 := Subsingleton.elim _ _
    exact he0_ne (hS.eq_zero_of_apply_eq_zero (Submodule.subset_span rfl) hS0)
  -- Step 2: choose the effective dimension `m₀ = ⌊min(m, K₀ · log(1 / δ) / ε²)⌋`.
  let L : ℝ := Real.log (1 / δ)
  have hL_pos : 0 < L := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  let K₀ : ℝ := 1 / 10 ^ 9
  let M : ℝ := min (m : ℝ) (K₀ * L / ε ^ 2)
  have hM_nonneg : 0 ≤ M := le_min (Nat.cast_nonneg m) (by positivity)
  let m₀ : ℕ := Nat.floor M
  have hm₀_le_M : (m₀ : ℝ) ≤ M := Nat.floor_le hM_nonneg
  have hM_lt : M < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one M
  have hm₀_le_m : m₀ ≤ m := by
    have : (m₀ : ℝ) ≤ (m : ℝ) := hm₀_le_M.trans (min_le_left _ _)
    exact_mod_cast this
  have hK₀_min_le_M : K₀ * min (m : ℝ) (L / ε ^ 2) ≤ M := by
    refine le_min ?_ ?_
    · calc
        K₀ * min (m : ℝ) (L / ε ^ 2) ≤ K₀ * (m : ℝ) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right (by norm_num [K₀]) (Nat.cast_nonneg m)
        _ = (m : ℝ) := one_mul _
    · calc
        K₀ * min (m : ℝ) (L / ε ^ 2) ≤ K₀ * (L / ε ^ 2) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = K₀ * L / ε ^ 2 := by ring
  -- Step 3: small-`m₀` case is immediate from `1 ≤ s`.
  by_cases hm₀_small : m₀ < 1000
  · have hM_lt_1000 : M < 1000 := by
      have : (m₀ : ℝ) + 1 ≤ 1000 := by exact_mod_cast hm₀_small
      linarith
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
    have : K₀ * min (m : ℝ) (L / ε ^ 2) < 1000 := hK₀_min_le_M.trans_lt hM_lt_1000
    have : (1 / 10 ^ 13 : ℝ) * min (m : ℝ) (L / ε ^ 2) < 1 := by
      dsimp only [K₀] at this
      linarith
    linarith
  -- Step 4: large-`m₀` case (`1000 ≤ m₀`), argue by contradiction via Fubini + fixed-matrix bound.
  have hm₀_ge : 1000 ≤ m₀ := by omega
  by_contra hlt
  push Not at hlt
  have h200s : 200 * s ≤ m₀ := by
    have hm₀_ge' : (1000 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_ge
    have hM_le : M ≤ 2 * (m₀ : ℝ) := by linarith
    have hs_lt : (s : ℝ) < (1 / 10 ^ 4 : ℝ) * (K₀ * min (m : ℝ) (L / ε ^ 2)) := by
      dsimp only [K₀]
      linarith
    have hs_lt2 : 200 * (s : ℝ) < (m₀ : ℝ) := by linarith
    exact_mod_cast hs_lt2.le
  -- Joint bad event on `Matrix (Fin s) (Fin m) ℝ × EuclideanSpace ℝ (Fin m₀)`.
  let Egood : Set (Matrix (Fin s) (Fin m) ℝ × EuclideanSpace ℝ (Fin m₀)) :=
    {p | (1 - ε) * ‖p.2‖ ≤ ‖(p.1.submatrix id (Fin.castLE hm₀_le_m)).toEuclideanLin p.2‖ ∧
      ‖(p.1.submatrix id (Fin.castLE hm₀_le_m)).toEuclideanLin p.2‖ ≤ (1 + ε) * ‖p.2‖}
  have hcont_norm : Continuous (fun p : Matrix (Fin s) (Fin m) ℝ × EuclideanSpace ℝ (Fin m₀) ↦
      ‖(p.1.submatrix id (Fin.castLE hm₀_le_m)).toEuclideanLin p.2‖) := by
    refine Continuous.norm ?_
    refine (PiLp.continuous_toLp 2 (fun _ : Fin s ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    change Continuous (fun p : Matrix (Fin s) (Fin m) ℝ × EuclideanSpace ℝ (Fin m₀) ↦
      ∑ j : Fin m₀, p.1 i (Fin.castLE hm₀_le_m j) * p.2.ofLp j)
    fun_prop
  have hEgood_closed : IsClosed Egood :=
    (isClosed_le (continuous_const.mul continuous_snd.norm) hcont_norm).inter
      (isClosed_le hcont_norm (continuous_const.mul continuous_snd.norm))
  have hEbad_meas : MeasurableSet Egoodᶜ := hEgood_closed.measurableSet.compl
  -- Every `x`-slice of `Egoodᶜ` has `μ`-measure at most `δ`.
  have hslice_x : ∀ x : EuclideanSpace ℝ (Fin m₀),
      μ {S : Matrix (Fin s) (Fin m) ℝ | (S, x) ∈ Egoodᶜ} ≤ ENNReal.ofReal δ := by
    intro x
    have hgood_meas : MeasurableSet {S : Matrix (Fin s) (Fin m) ℝ | (S, x) ∈ Egood} :=
      hEgood_closed.measurableSet.preimage (measurable_id.prodMk measurable_const)
    have hgood_ge : 1 - δ ≤ μ.real {S : Matrix (Fin s) (Fin m) ℝ | (S, x) ∈ Egood} := by
      by_cases hx0 : x = 0
      · subst hx0
        have huniv :
            {S : Matrix (Fin s) (Fin m) ℝ | (S, (0 : EuclideanSpace ℝ (Fin m₀))) ∈ Egood} =
              Set.univ := by
          ext S
          simp [Egood]
        rw [huniv, probReal_univ]
        linarith
      · let y : EuclideanSpace ℝ (Fin m) := padZeroLinearMap m₀ m x
        have hy_norm : ‖y‖ = ‖x‖ := norm_padZeroLinearMap hm₀_le_m x
        have hy_ne : y ≠ 0 := by
          intro hy0
          apply hx0
          rw [← norm_eq_zero, ← hy_norm, hy0, norm_zero]
        let W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ ({y} : Set _)
        have hW : Module.finrank ℝ W = 1 := finrank_span_singleton hy_ne
        have hsub : {S : Matrix (Fin s) (Fin m) ℝ | S.IsNormSubspaceEmbedding W ε} ⊆
            {S : Matrix (Fin s) (Fin m) ℝ | (S, x) ∈ Egood} := by
          intro S hS
          have hSy := hS.2.2 y (Submodule.subset_span rfl)
          rw [hy_norm, ← submatrix_toEuclideanLin_eq_padZero hm₀_le_m S x] at hSy
          exact hSy
        exact (hμ1.prob_subspace_ge hW).trans (measureReal_mono hsub)
    have hcompl_real : μ.real {S : Matrix (Fin s) (Fin m) ℝ | (S, x) ∈ Egoodᶜ} ≤ δ := by
      have hcompl_eq : {S : Matrix (Fin s) (Fin m) ℝ | (S, x) ∈ Egoodᶜ} =
          {S : Matrix (Fin s) (Fin m) ℝ | (S, x) ∈ Egood}ᶜ := rfl
      rw [hcompl_eq, measureReal_compl hgood_meas, probReal_univ]
      linarith
    have henn := ENNReal.ofReal_le_ofReal hcompl_real
    rwa [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at henn
  -- Apply Fubini to `μ.prod (stdGaussian (EuclideanSpace ℝ (Fin m₀)))` to extract a good `S`.
  let γ := stdGaussian (EuclideanSpace ℝ (Fin m₀))
  have hprod_le : (μ.prod γ) Egoodᶜ ≤ ENNReal.ofReal δ := by
    rw [Measure.prod_apply_symm hEbad_meas]
    calc
      ∫⁻ x, μ ((fun S ↦ (S, x)) ⁻¹' Egoodᶜ) ∂γ
        ≤ ∫⁻ _ : EuclideanSpace ℝ (Fin m₀), ENNReal.ofReal δ ∂γ := lintegral_mono hslice_x
      _ = ENNReal.ofReal δ := by rw [lintegral_const, measure_univ, mul_one]
  obtain ⟨S, hS_enn⟩ := exists_slice_le_of_prod_le hEbad_meas hprod_le
  let S₀ : Matrix (Fin s) (Fin m₀) ℝ := S.submatrix id (Fin.castLE hm₀_le_m)
  let G : Set (EuclideanSpace ℝ (Fin m₀)) :=
    {x | (1 - ε) * ‖x‖ ≤ ‖S₀.toEuclideanLin x‖ ∧ ‖S₀.toEuclideanLin x‖ ≤ (1 + ε) * ‖x‖}
  have hGc_le : γ.real Gᶜ ≤ δ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS_enn
    rw [ENNReal.toReal_ofReal hδ0.le] at h
    simpa [Measure.real_def, G, S₀, Egood] using h
  have hG_meas : MeasurableSet G := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin m₀) ↦ ‖S₀.toEuclideanLin x‖) :=
      S₀.toEuclideanLin.continuous_of_finiteDimensional.norm
    exact ((isClosed_le (continuous_const.mul continuous_norm) hcont).inter
      (isClosed_le hcont (continuous_const.mul continuous_norm))).measurableSet
  have hG_sub_ge : 19 / 30 < γ.real G - 1 / 30 := by
    have hcompl : γ.real Gᶜ = 1 - γ.real G := by
      rw [measureReal_compl hG_meas, probReal_univ]
    linarith
  have hfixed := stdGaussian_not_norm_mem_ge_of_mul_le S₀ hm₀_ge h200s hε0 hε1
  have hmain :
      Real.exp (-100 * ε ^ 2 * (m₀ : ℝ) - 210 * ε * Real.sqrt (m₀ : ℝ)) * (19 / 30) < δ := by
    have h1 : Real.exp (-100 * ε ^ 2 * (m₀ : ℝ) - 210 * ε * Real.sqrt (m₀ : ℝ)) * (19 / 30) <
        Real.exp (-100 * ε ^ 2 * (m₀ : ℝ) - 210 * ε * Real.sqrt (m₀ : ℝ)) *
          (γ.real G - 1 / 30) :=
      mul_lt_mul_of_pos_left hG_sub_ge (Real.exp_pos _)
    exact h1.trans_le (hfixed.trans hGc_le)
  -- Step 5: numerical contradiction using `ε² · m₀ ≤ K₀ · L`.
  have hε2m₀ : ε ^ 2 * (m₀ : ℝ) ≤ K₀ * L := by
    have hm₀_le : (m₀ : ℝ) ≤ K₀ * L / ε ^ 2 := hm₀_le_M.trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hm₀_le (sq_nonneg ε)
    rwa [mul_div_cancel₀ _ (pow_pos hε0 2).ne'] at hmul
  by_cases hL_le : L ≤ 1000
  · have hε2_small : ε ^ 2 * (m₀ : ℝ) ≤ 1 / 10 ^ 6 := by
      have h1 : K₀ * L ≤ K₀ * 1000 := mul_le_mul_of_nonneg_left hL_le (by positivity)
      have h2 : ε ^ 2 * (m₀ : ℝ) ≤ K₀ * 1000 := hε2m₀.trans h1
      dsimp only [K₀] at h2
      linarith only [h2]
    have hεsqrt_small : ε * Real.sqrt (m₀ : ℝ) ≤ 1 / 1000 := by
      have hsq : (ε * Real.sqrt (m₀ : ℝ)) ^ 2 = ε ^ 2 * (m₀ : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m₀)]
      have hle : (ε * Real.sqrt (m₀ : ℝ)) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
        rw [hsq]
        linarith only [hε2_small]
      nlinarith only [hle, mul_nonneg hε0.le (Real.sqrt_nonneg (m₀ : ℝ))]
    have hexp_ge : (-1 / 4 : ℝ) ≤ -100 * ε ^ 2 * (m₀ : ℝ) - 210 * ε * Real.sqrt (m₀ : ℝ) := by
      linarith only [hε2_small, hεsqrt_small]
    have h34 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
    have h34_le :
        (3 / 4 : ℝ) ≤ Real.exp (-100 * ε ^ 2 * (m₀ : ℝ) - 210 * ε * Real.sqrt (m₀ : ℝ)) :=
      h34.trans (Real.exp_le_exp.mpr hexp_ge)
    have : (3 / 4 : ℝ) * (19 / 30) < δ :=
      (mul_le_mul_of_nonneg_right h34_le (by norm_num)).trans_lt hmain
    linarith only [this, hδ1]
  · push Not at hL_le
    have hamgm : 210 * ε * Real.sqrt (m₀ : ℝ) ≤ 11025 * ε ^ 2 * (m₀ : ℝ) + 1 := by
      have hsq : (105 * ε * Real.sqrt (m₀ : ℝ) - 1) ^ 2 ≥ 0 := sq_nonneg _
      have hsqrt_sq : Real.sqrt (m₀ : ℝ) ^ 2 = (m₀ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m₀)
      nlinarith [hsqrt_sq]
    have hexp_ge : -(L / 2) ≤ -100 * ε ^ 2 * (m₀ : ℝ) - 210 * ε * Real.sqrt (m₀ : ℝ) := by
      have h1 : 11125 * (ε ^ 2 * (m₀ : ℝ)) ≤ 11125 * (K₀ * L) :=
        mul_le_mul_of_nonneg_left hε2m₀ (by norm_num)
      dsimp only [K₀] at h1
      linarith
    have h19 : Real.exp (-1 : ℝ) ≤ 19 / 30 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hinv : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) h2
      linarith
    have hδ_eq : δ = Real.exp (-L) := by
      dsimp only [L]
      rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
    have hlt_exp : Real.exp (-L) < Real.exp (-(L / 2) + -1) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hprod_ge :
        Real.exp (-(L / 2) + -1) ≤
          Real.exp (-100 * ε ^ 2 * (m₀ : ℝ) - 210 * ε * Real.sqrt (m₀ : ℝ)) * (19 / 30) := by
      rw [Real.exp_add]
      exact mul_le_mul (Real.exp_le_exp.mpr hexp_ge) h19 (Real.exp_pos _).le (Real.exp_pos _).le
    rw [← hδ_eq] at hlt_exp
    linarith

end ObliviousLowerBound

end Matrix
