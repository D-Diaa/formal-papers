module

public import PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint
public import PaperLib.Probability.FreeProbability.BooleanConvolution.Basic
public import PaperLib.Probability.ConditionallyFreeProbability.Boolean.Characterization
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Vector States, Spectral Laws, and the Operator–Boolean Convolution Theorem

This module develops the operator-algebraic realization of analytic Boolean convolution for bounded
self-adjoint operators on a complex Hilbert space `H`. Given a vector `ξ : H` and a bounded
self-adjoint operator `X : H →L[ℂ] H`, the vector state `φ_ξ(T) = ⟪ξ, T ξ⟫_ℂ` and the diagonal
spectral measure `spectralLaw X hX ξ = (X.realSpectralPVM hX).diag ξ` satisfy the moment identity
`∫ x ^ k d(spectralLaw X hX ξ) = φ_ξ(X ^ k)` for all `k : ℕ`, with topological support contained
in `[-‖X‖, ‖X‖]`. Using the convergent resolvent power series at infinity and analytic continuation
on `ℂ⁺`, we establish moment uniqueness for bounded-support finite Borel measures on `ℝ`, deduce
covariance of `spectralLaw` under real scalar multiplication, negation, parity symmetry, and
squaring, and prove Speicher–Woroudi's theorem: the spectral law of the sum of Boolean independent
self-adjoint operators in a unit vector state is the Boolean convolution of their individual
spectral laws. Finally, we construct an explicit non-commuting pair of Boolean independent
self-adjoint operators on `EuclideanSpace ℂ (Fin 3)` with Rademacher spectral laws.

## Main declarations

* `PaperLib.ProbabilityTheory.vectorState`: the vector functional `T ↦ ⟪ξ, T ξ⟫_ℂ` on `H →L[ℂ] H`.
* `PaperLib.ProbabilityTheory.spectralLaw`: the real spectral distribution
  `(X.realSpectralPVM hX).diag ξ` of a bounded self-adjoint operator `X` in the vector `ξ`.
* `PaperLib.ProbabilityTheory.isProbabilityMeasure_spectralLaw`,
  `PaperLib.ProbabilityTheory.spectralLaw_compl_Icc_norm_eq_zero`,
  `PaperLib.ProbabilityTheory.isBounded_support_spectralLaw`,
  `PaperLib.ProbabilityTheory.spectralLaw_zero`: normalization, compact support in `[-‖X‖, ‖X‖]`,
  and evaluation at `0`.
* `PaperLib.ProbabilityTheory.integrable_pow_spectralLaw`,
  `PaperLib.ProbabilityTheory.integral_ofReal_pow_spectralLaw`,
  `PaperLib.ProbabilityTheory.ofReal_integral_pow_spectralLaw`: integrability and operator-moment
  identities.
* `PaperLib.ProbabilityTheory.eq_of_moments_eq_of_isBounded_support`: finite Borel measures on `ℝ`
  with bounded support and equal moments coincide.
* `PaperLib.ProbabilityTheory.spectralLaw_smul_real`,
  `PaperLib.ProbabilityTheory.spectralLaw_neg`,
  `PaperLib.ProbabilityTheory.isNegInvariant_spectralLaw_iff`,
  `PaperLib.ProbabilityTheory.spectralLaw_sq`: pushforward and symmetry laws for `spectralLaw`.
* `PaperLib.ProbabilityTheory.nonUnitalAlgebra_adjoin_singleton_eq_toNonUnitalSubalgebra`,
  `PaperLib.ProbabilityTheory.isBooleanIndependentElements_vectorState_iff`,
  `PaperLib.ProbabilityTheory.IsBooleanIndependentElements.smul_real`: star-subalgebra equivalence
  and scalar rescaling stability for Boolean independent self-adjoint operators.
* `PaperLib.ProbabilityTheory.hasSum_selfEnergy_spectralLaw`,
  `PaperLib.ProbabilityTheory.selfEnergy_spectralLaw_sum`,
  `PaperLib.ProbabilityTheory.spectralLaw_add`,
  `PaperLib.ProbabilityTheory.spectralLaw_sum_eq_booleanConvPow`: Boolean cumulant expansion of the
  self-energy and Speicher–Woroudi's operator–Boolean convolution theorem.
* `PaperLib.ProbabilityTheory.booleanSwapVec`, `PaperLib.ProbabilityTheory.booleanSwapLeft`,
  `PaperLib.ProbabilityTheory.booleanSwapRight`,
  `PaperLib.ProbabilityTheory.isBooleanIndependentElements_booleanSwap`,
  `PaperLib.ProbabilityTheory.spectralLaw_booleanSwapLeft`,
  `PaperLib.ProbabilityTheory.spectralLaw_booleanSwapRight`: concrete non-commuting Boolean
  independent Rademacher operators on `EuclideanSpace ℂ (Fin 3)`.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set Finset Function ProbabilityTheory
open scoped Topology InnerProductSpace ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### Vector states on bounded operators -/

section VectorState

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The vector functional `T ↦ ⟪ξ, T ξ⟫_ℂ` on `H →L[ℂ] H` determined by a vector `ξ : H`. -/
def vectorState (ξ : H) : (H →L[ℂ] H) →ₗ[ℂ] ℂ where
  toFun T := ⟪ξ, T ξ⟫_ℂ
  map_add' S T := inner_add_right ξ (S ξ) (T ξ)
  map_smul' _ _ := by simp

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.vectorState`. -/
theorem vectorState_def (ξ : H) :
    ⇑(vectorState ξ) = fun T : H →L[ℂ] H ↦ ⟪ξ, T ξ⟫_ℂ := by
  rfl

@[simp, grind =]
theorem vectorState_apply (ξ : H) (T : H →L[ℂ] H) :
    vectorState ξ T = ⟪ξ, T ξ⟫_ℂ := by
  rfl

/-- At a unit vector `ξ`, `vectorState ξ` is normalized (`vectorState ξ 1 = 1`). -/
theorem vectorState_one {ξ : H} (hξ : ‖ξ‖ = 1) :
    vectorState ξ 1 = 1 := by
  rw [vectorState_apply, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hξ]
  simp

/-- At a unit vector `ξ`, `vectorState ξ` has norm bounded by the operator norm:
`‖vectorState ξ T‖ ≤ ‖T‖`. -/
theorem norm_vectorState_apply_le {ξ : H} (hξ : ‖ξ‖ = 1) (T : H →L[ℂ] H) :
    ‖vectorState ξ T‖ ≤ ‖T‖ := by
  calc ‖vectorState ξ T‖ = ‖⟪ξ, T ξ⟫_ℂ‖ := by rw [vectorState_apply]
    _ ≤ ‖ξ‖ * ‖T ξ‖ := norm_inner_le_norm ξ (T ξ)
    _ ≤ ‖ξ‖ * (‖T‖ * ‖ξ‖) := by gcongr; exact T.le_opNorm ξ
    _ = ‖T‖ := by rw [hξ]; ring

end VectorState

/-! ### Spectral distribution of a bounded self-adjoint operator -/

section SpectralLaw

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The spectral distribution (law) of a bounded self-adjoint operator `X : H →L[ℂ] H` in a vector
`ξ : H`, defined as the diagonal scalar Borel measure `(X.realSpectralPVM hX).diag ξ` on `ℝ`. -/
def spectralLaw (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (ξ : H) : Measure ℝ :=
  (X.realSpectralPVM hX).diag ξ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.spectralLaw`. -/
theorem spectralLaw_def (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (ξ : H) :
    spectralLaw X hX ξ = (X.realSpectralPVM hX).diag ξ := by
  rfl

/-- Every spectral law `spectralLaw X hX ξ` is a finite Borel measure on `ℝ`. -/
instance instIsFiniteMeasureSpectralLaw (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (ξ : H) :
    IsFiniteMeasure (spectralLaw X hX ξ) := by
  rw [spectralLaw_def]
  infer_instance

@[simp]
theorem spectralLaw_univ (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (ξ : H) :
    spectralLaw X hX ξ Set.univ = ‖ξ‖ₑ ^ 2 := by
  rw [spectralLaw_def, TauCeti.ProjValMeasure.diag_univ]

@[simp]
theorem spectralLaw_real_univ (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (ξ : H) :
    (spectralLaw X hX ξ).real Set.univ = ‖ξ‖ ^ 2 := by
  rw [spectralLaw_def, TauCeti.ProjValMeasure.diag_real_univ]

/-- When `ξ` is a unit vector (`‖ξ‖ = 1`), `spectralLaw X hX ξ` is a Borel probability measure
on `ℝ`. -/
theorem isProbabilityMeasure_spectralLaw (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) {ξ : H}
    (hξ : ‖ξ‖ = 1) : IsProbabilityMeasure (spectralLaw X hX ξ) := by
  refine ⟨?_⟩
  rw [spectralLaw_univ, ← ofReal_norm, hξ, ENNReal.ofReal_one, one_pow]

/-- The spectral law of `X` assigns mass `0` to the complement of `[-‖X‖, ‖X‖]`. -/
theorem spectralLaw_compl_Icc_norm_eq_zero (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (ξ : H) :
    spectralLaw X hX ξ (Set.Icc (-‖X‖) ‖X‖)ᶜ = 0 := by
  have := hX.isStarNormal
  have hκ : Measurable (fun z : spectrum ℂ X ↦ (z : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtype_coe
  rw [spectralLaw_def, X.realSpectralPVM_diag hX ξ,
    Measure.map_apply hκ measurableSet_Icc.compl]
  have hpre : (fun z : spectrum ℂ X ↦ (z : ℂ).re) ⁻¹' (Set.Icc (-‖X‖) ‖X‖)ᶜ = ∅ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
    by_cases hH : Nontrivial H
    · exact abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans (spectrum.norm_le_norm_of_mem z.2))
    · have : Subsingleton H := not_nontrivial_iff_subsingleton.1 hH
      exact False.elim (by simpa [spectrum.of_subsingleton] using z.2)
  rw [hpre, measure_empty]

/-- The topological support of `spectralLaw X hX ξ` is contained in `[-‖X‖, ‖X‖]`. -/
theorem support_spectralLaw_subset_Icc (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (ξ : H) :
    (spectralLaw X hX ξ).support ⊆ Set.Icc (-‖X‖) ‖X‖ :=
  Measure.support_subset_of_isClosed isClosed_Icc (spectralLaw_compl_Icc_norm_eq_zero X hX ξ)

/-- The topological support of `spectralLaw X hX ξ` is bounded in `ℝ`. -/
theorem isBounded_support_spectralLaw (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (ξ : H) :
    Bornology.IsBounded (spectralLaw X hX ξ).support :=
  (Metric.isBounded_Icc (-‖X‖) ‖X‖).subset (support_spectralLaw_subset_Icc X hX ξ)

/-- For a unit vector `ξ`, the spectral law of the zero operator is `Measure.dirac 0`. -/
@[simp]
theorem spectralLaw_zero {ξ : H} (hξ : ‖ξ‖ = 1) :
    spectralLaw (0 : H →L[ℂ] H) (.zero _) ξ = Measure.dirac 0 := by
  have hprob : IsProbabilityMeasure (spectralLaw (0 : H →L[ℂ] H) (.zero _) ξ) :=
    isProbabilityMeasure_spectralLaw 0 (.zero _) hξ
  have hcompl : spectralLaw (0 : H →L[ℂ] H) (.zero _) ξ ({0} : Set ℝ)ᶜ = 0 := by
    simpa [norm_zero] using spectralLaw_compl_Icc_norm_eq_zero (0 : H →L[ℂ] H) (.zero _) ξ
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.dirac_apply' 0 hB]
  by_cases h0 : (0 : ℝ) ∈ B
  · have hBc : spectralLaw (0 : H →L[ℂ] H) (.zero _) ξ Bᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 h0)) hcompl
    have huniv := measure_add_measure_compl (μ := spectralLaw (0 : H →L[ℂ] H) (.zero _) ξ) hB
    rw [hBc, add_zero, measure_univ] at huniv
    simpa [Set.indicator_of_mem h0] using huniv
  · have hsub : B ⊆ ({0} : Set ℝ)ᶜ := fun x hx hx0 ↦
      h0 (by rw [Set.mem_singleton_iff.1 hx0] at hx; exact hx)
    have hB0 : spectralLaw (0 : H →L[ℂ] H) (.zero _) ξ B = 0 :=
      measure_mono_null hsub hcompl
    simpa [Set.indicator_of_notMem h0] using hB0

/-- Every monomial `x ↦ x ^ k` (`k : ℕ`) is integrable with respect to `spectralLaw X hX ξ`. -/
theorem integrable_pow_spectralLaw (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (ξ : H) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (spectralLaw X hX ξ) := by
  refine Integrable.of_bound (by fun_prop) (‖X‖ ^ k) ?_
  have hae : (Set.Icc (-‖X‖) ‖X‖ : Set ℝ) ∈ ae (spectralLaw X hX ξ) :=
    spectralLaw_compl_Icc_norm_eq_zero X hX ξ
  filter_upwards [hae] with x hx
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.2 hx) k

/-- Complex-valued moment identity for `spectralLaw`:
`∫ x, (x : ℂ) ^ k ∂(spectralLaw X hX ξ) = vectorState ξ (X ^ k)` for all `k : ℕ`. -/
theorem integral_ofReal_pow_spectralLaw (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (ξ : H) (k : ℕ) :
    (∫ x : ℝ, (x : ℂ) ^ k ∂(spectralLaw X hX ξ)) = vectorState ξ (X ^ k) := by
  have := hX.isStarNormal
  have hκ : Measurable (fun z : spectrum ℂ X ↦ (z : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtype_coe
  rw [spectralLaw_def, X.realSpectralPVM_diag hX ξ,
    integral_map hκ.aemeasurable (by fun_prop), vectorState_apply]
  let f : C(spectrum ℂ X, ℂ) := ((ContinuousMap.id ℂ).restrict (spectrum ℂ X)) ^ k
  have hf_eq : ∀ z : spectrum ℂ X, (((z : ℂ).re : ℂ) ^ k) = f z := fun z ↦ by
    have hz : ((z : ℂ).re : ℂ) = (z : ℂ) := (hX.mem_spectrum_eq_re z.2).symm
    simp [f, hz]
  simp_rw [hf_eq]
  rw [X.integral_diagMeasure_eq_inner_cfcHom ξ f]
  simp [f, map_pow, cfcHom_id]

/-- Real moment identity for `spectralLaw`, coerced to `ℂ`:
`((∫ x, x ^ k ∂(spectralLaw X hX ξ) : ℝ) : ℂ) = vectorState ξ (X ^ k)` for all `k : ℕ`. -/
theorem ofReal_integral_pow_spectralLaw (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (ξ : H) (k : ℕ) :
    ((∫ x : ℝ, x ^ k ∂(spectralLaw X hX ξ) : ℝ) : ℂ) = vectorState ξ (X ^ k) := by
  rw [← integral_complex_ofReal]
  simpa only [Complex.ofReal_pow] using integral_ofReal_pow_spectralLaw X hX ξ k

/-- Real moment identity for `spectralLaw`:
`∫ x, x ^ k ∂(spectralLaw X hX ξ) = (vectorState ξ (X ^ k)).re` for all `k : ℕ`. -/
theorem integral_pow_spectralLaw (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (ξ : H) (k : ℕ) :
    (∫ x : ℝ, x ^ k ∂(spectralLaw X hX ξ)) = (vectorState ξ (X ^ k)).re := by
  have h := congrArg Complex.re (ofReal_integral_pow_spectralLaw X hX ξ k)
  simpa using h

end SpectralLaw

/-! ### Moment uniqueness under bounded support and pushforward identities -/

private lemma isPreconnected_upperHalfPlaneSet :
    IsPreconnected UpperHalfPlane.upperHalfPlaneSet := by
  refine Convex.isPreconnected fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_
  change 0 < (a • z₁ + b • z₂).im
  have hz₁' : 0 < z₁.im := hz₁
  have hz₂' : 0 < z₂.im := hz₂
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hz₂'
  · have : 0 ≤ b * z₂.im := mul_nonneg hb hz₂'.le
    linarith [mul_pos ha_pos hz₁']

private lemma eqOn_upperHalfPlaneSet_of_differentiableOn {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    {R : ℝ} (hR : 0 ≤ R)
    (heq : ∀ z : ℂ, 0 < z.im → R < ‖z‖ → f z = g z) :
    ∀ z : ℂ, 0 < z.im → f z = g z := by
  have hf_an : AnalyticOnNhd ℂ f UpperHalfPlane.upperHalfPlaneSet :=
    hf.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hg_an : AnalyticOnNhd ℂ g UpperHalfPlane.upperHalfPlaneSet :=
    hg.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet
  let z₀ : ℂ := ((R + 1 : ℝ) : ℂ) * I
  have hz₀_pos : 0 < R + 1 := by linarith
  have hz₀_mem : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < z₀.im
    simpa [z₀] using hz₀_pos
  have hz₀_norm : R < ‖z₀‖ := by
    have : ‖z₀‖ = R + 1 := by
      dsimp only [z₀]
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_of_pos hz₀_pos]
    linarith
  have hopen : IsOpen (UpperHalfPlane.upperHalfPlaneSet ∩ {w : ℂ | R < ‖w‖}) :=
    UpperHalfPlane.isOpen_upperHalfPlaneSet.inter (isOpen_lt continuous_const continuous_norm)
  have hev : f =ᶠ[𝓝 z₀] g :=
    Filter.eventually_of_mem (hopen.mem_nhds ⟨hz₀_mem, hz₀_norm⟩) fun w hw ↦ heq w hw.1 hw.2
  intro z hz
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an isPreconnected_upperHalfPlaneSet
    hz₀_mem hev hz

/-- **Moment uniqueness for finite Borel measures with bounded support.**
If `μ` and `ν` are finite Borel measures on `ℝ` with bounded topological supports and identical
moments `∫ x, x ^ k ∂μ = ∫ x, x ^ k ∂ν` for all `k : ℕ`, then `μ = ν`. -/
theorem eq_of_moments_eq_of_isBounded_support {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Bornology.IsBounded μ.support) (hν : Bornology.IsBounded ν.support)
    (hmom : ∀ k : ℕ, ∫ x : ℝ, x ^ k ∂μ = ∫ x : ℝ, x ^ k ∂ν) :
    μ = ν := by
  obtain ⟨R₀, hR₀⟩ := (hμ.union hν).subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  have hae_μ : ∀ᵐ x : ℝ ∂μ, ‖(x : ℂ) - 0‖ ≤ R := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    have hxB : |x| ≤ R₀ := by
      simpa [Real.dist_eq] using Metric.mem_closedBall.1 (hR₀ (Or.inl hx))
    rw [sub_zero, Complex.norm_real, Real.norm_eq_abs]
    exact hxB.trans (le_max_left R₀ 0)
  have hae_ν : ∀ᵐ x : ℝ ∂ν, ‖(x : ℂ) - 0‖ ≤ R := by
    filter_upwards [Measure.support_mem_ae (μ := ν)] with x hx
    have hxB : |x| ≤ R₀ := by
      simpa [Real.dist_eq] using Metric.mem_closedBall.1 (hR₀ (Or.inr hx))
    rw [sub_zero, Complex.norm_real, Real.norm_eq_abs]
    exact hxB.trans (le_max_left R₀ 0)
  refine Measure.ext_of_cauchyTransform ?_
  refine eqOn_upperHalfPlaneSet_of_differentiableOn differentiableOn_cauchyTransform
    differentiableOn_cauchyTransform hR_nonneg fun z _ hzR ↦ ?_
  have hsμ := hasSum_resolventTransform_of_ae_norm_le (μ := μ) (c := 0) hae_μ (by simpa using hzR)
  have hsν := hasSum_resolventTransform_of_ae_norm_le (μ := ν) (c := 0) hae_ν (by simpa using hzR)
  have hterm : (fun n : ℕ ↦ -(∫ x : ℝ, ((x : ℂ) - 0) ^ n ∂μ) * (z - 0)⁻¹ ^ (n + 1)) =
      (fun n : ℕ ↦ -(∫ x : ℝ, ((x : ℂ) - 0) ^ n ∂ν) * (z - 0)⁻¹ ^ (n + 1)) := by
    ext n
    have h1 : (∫ x : ℝ, ((x : ℂ) - 0) ^ n ∂μ) = ((∫ x : ℝ, x ^ n ∂μ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      simp
    have h2 : (∫ x : ℝ, ((x : ℂ) - 0) ^ n ∂ν) = ((∫ x : ℝ, x ^ n ∂ν : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      simp
    rw [h1, h2, hmom n]
  rw [hterm] at hsμ
  rw [cauchyTransform_def, cauchyTransform_def, hsμ.unique hsν]

private lemma isBounded_support_map_of_continuous {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hμ : Bornology.IsBounded μ.support) :
    Bornology.IsBounded (μ.map f).support := by
  have hcomp : IsCompact (f '' μ.support) :=
    (Metric.isCompact_of_isClosed_isBounded Measure.isClosed_support hμ).image hf
  have hcompl : (μ.map f) (f '' μ.support)ᶜ = 0 := by
    rw [Measure.map_apply hf.measurable hcomp.isClosed.measurableSet.compl]
    have hsub : f ⁻¹' (f '' μ.support)ᶜ ⊆ μ.supportᶜ := fun x hx hx_supp ↦ hx ⟨x, hx_supp, rfl⟩
    exact measure_mono_null hsub Measure.measure_compl_support
  exact hcomp.isBounded.subset (Measure.support_subset_of_isClosed hcomp.isClosed hcompl)

section SpectralLawTransformations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Real scalar multiplication pushes `spectralLaw` forward along `x ↦ a * x` (for every `a : ℝ`,
including `a = 0`). -/
theorem spectralLaw_smul_real (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (a : ℝ) (ξ : H) :
    spectralLaw (a • X) ((IsSelfAdjoint.all a).smul hX) ξ =
      (spectralLaw X hX ξ).map (fun x : ℝ ↦ a * x) := by
  refine eq_of_moments_eq_of_isBounded_support
    (isBounded_support_spectralLaw (a • X) ((IsSelfAdjoint.all a).smul hX) ξ)
    (isBounded_support_map_of_continuous (continuous_const_mul a)
      (isBounded_support_spectralLaw X hX ξ))
    fun k ↦ ?_
  apply Complex.ofReal_injective
  rw [ofReal_integral_pow_spectralLaw,
    integral_map (measurable_const_mul a).aemeasurable (by fun_prop)]
  have haX : (a • X) ^ k = (a : ℂ) ^ k • X ^ k := by
    rw [← algebraMap_smul ℂ a X, Complex.coe_algebraMap, smul_pow]
  have hint : (∫ x : ℝ, (a * x) ^ k ∂(spectralLaw X hX ξ)) =
      a ^ k * ∫ x : ℝ, x ^ k ∂(spectralLaw X hX ξ) := by
    simp_rw [mul_pow]
    exact integral_const_mul (a ^ k) _
  rw [haX, map_smul, smul_eq_mul, hint, Complex.ofReal_mul, Complex.ofReal_pow,
    ofReal_integral_pow_spectralLaw]

/-- Negating a self-adjoint operator pushes its spectral law forward along `Neg.neg`. -/
theorem spectralLaw_neg (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (ξ : H) :
    spectralLaw (-X) hX.neg ξ = (spectralLaw X hX ξ).map Neg.neg := by
  have hsmul := spectralLaw_smul_real X hX (-1 : ℝ) ξ
  have hfun : (fun x : ℝ ↦ (-1 : ℝ) * x) = Neg.neg := by ext x; ring
  have hop : (-1 : ℝ) • X = -X := neg_one_smul ℝ X
  simpa only [hop, hfun] using hsmul

/-- `spectralLaw X hX ξ` is reflection-invariant (`Measure.IsNegInvariant`) if and only if all odd
operator moments `vectorState ξ (X ^ k)` (`Odd k`) vanish. -/
theorem isNegInvariant_spectralLaw_iff (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (ξ : H) :
    (spectralLaw X hX ξ).IsNegInvariant ↔
      ∀ k : ℕ, Odd k → vectorState ξ (X ^ k) = 0 := by
  refine ⟨fun hinv k hk ↦ ?_, fun hodd ↦ ⟨?_⟩⟩
  · have hmap : (spectralLaw X hX ξ).map Neg.neg = spectralLaw X hX ξ := hinv.neg_eq_self
    have hneg_eq : spectralLaw (-X) hX.neg ξ = spectralLaw X hX ξ :=
      (spectralLaw_neg X hX ξ).trans hmap
    have hmom := congrArg (fun μ ↦ ((∫ x : ℝ, x ^ k ∂μ : ℝ) : ℂ)) hneg_eq
    rw [ofReal_integral_pow_spectralLaw, ofReal_integral_pow_spectralLaw,
      neg_pow, hk.neg_one_pow, neg_one_mul, map_neg] at hmom
    linear_combination -hmom / 2
  · rw [Measure.neg_def, ← spectralLaw_neg X hX ξ]
    refine eq_of_moments_eq_of_isBounded_support
      (isBounded_support_spectralLaw (-X) hX.neg ξ)
      (isBounded_support_spectralLaw X hX ξ) fun k ↦ ?_
    apply Complex.ofReal_injective
    rw [ofReal_integral_pow_spectralLaw, ofReal_integral_pow_spectralLaw]
    rcases Nat.even_or_odd k with hk | hk
    · rw [neg_pow, hk.neg_one_pow, one_mul]
    · rw [neg_pow, hk.neg_one_pow, neg_one_mul, map_neg, hodd k hk, neg_zero]

/-- Squaring a self-adjoint operator pushes its spectral law forward along `x ↦ x ^ 2`. -/
theorem spectralLaw_sq (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (ξ : H) :
    spectralLaw (X ^ 2) (hX.pow 2) ξ = (spectralLaw X hX ξ).map (fun x : ℝ ↦ x ^ 2) := by
  refine eq_of_moments_eq_of_isBounded_support
    (isBounded_support_spectralLaw (X ^ 2) (hX.pow 2) ξ)
    (isBounded_support_map_of_continuous (continuous_pow 2)
      (isBounded_support_spectralLaw X hX ξ))
    fun k ↦ ?_
  apply Complex.ofReal_injective
  rw [ofReal_integral_pow_spectralLaw,
    integral_map (continuous_pow 2).measurable.aemeasurable (by fun_prop)]
  simp_rw [← pow_mul]
  rw [ofReal_integral_pow_spectralLaw]

end SpectralLawTransformations

/-! ### Boolean independence of self-adjoint operators and Speicher–Woroudi's theorem -/

section BooleanIndependence

/-- For a self-adjoint element `X` of a non-unital star `R`-algebra `A`, the non-unital subalgebra
generated by `{X}` coincides with the underlying non-unital subalgebra of the non-unital star
subalgebra generated by `{X}`. -/
theorem nonUnitalAlgebra_adjoin_singleton_eq_toNonUnitalSubalgebra
    {R A : Type*} [CommSemiring R] [StarRing R] [NonUnitalSemiring A] [StarRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
    {X : A} (hX : IsSelfAdjoint X) :
    NonUnitalAlgebra.adjoin R ({X} : Set A) =
      (NonUnitalStarAlgebra.adjoin R ({X} : Set A)).toNonUnitalSubalgebra := by
  rw [NonUnitalStarAlgebra.adjoin_toNonUnitalSubalgebra, Set.star_singleton, hX.star_eq,
    Set.union_self]

/-- For a family of self-adjoint elements `X : ι → A` in a star `R`-algebra `A`, element Boolean
independence is equivalent to Boolean independence of the non-unital star subalgebras they
generate. -/
theorem isBooleanIndependentElements_iff_nonUnitalStarAlgebra_adjoin
    {R A ι : Type*} [CommSemiring R] [StarRing R] [Semiring A] [StarRing A]
    [Algebra R A] [StarModule R A] (φ : A →ₗ[R] R) {X : ι → A}
    (hX : ∀ i, IsSelfAdjoint (X i)) :
    IsBooleanIndependentElements φ X ↔
      IsBooleanIndependent φ
        (fun i ↦ (NonUnitalStarAlgebra.adjoin R ({X i} : Set A)).toNonUnitalSubalgebra) := by
  rw [isBooleanIndependentElements_iff]
  have heq : (fun i ↦ NonUnitalAlgebra.adjoin R ({X i} : Set A)) =
      fun i ↦ (NonUnitalStarAlgebra.adjoin R ({X i} : Set A)).toNonUnitalSubalgebra :=
    funext fun i ↦ nonUnitalAlgebra_adjoin_singleton_eq_toNonUnitalSubalgebra (hX i)
  rw [heq]

/-- For bounded self-adjoint operators `X : ι → (H →L[ℂ] H)` on a complex Hilbert space,
`IsBooleanIndependentElements (vectorState ξ) X` is equivalent to Boolean independence of the
generated non-unital star subalgebras `NonUnitalStarAlgebra.adjoin ℂ {X i}`. -/
theorem isBooleanIndependentElements_vectorState_iff
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ξ : H) {X : ι → (H →L[ℂ] H)} (hX : ∀ i, IsSelfAdjoint (X i)) :
    IsBooleanIndependentElements (vectorState ξ) X ↔
      IsBooleanIndependent (vectorState ξ)
        (fun i ↦
          (NonUnitalStarAlgebra.adjoin ℂ ({X i} : Set (H →L[ℂ] H))).toNonUnitalSubalgebra) :=
  isBooleanIndependentElements_iff_nonUnitalStarAlgebra_adjoin (vectorState ξ) hX

/-- Element Boolean independence is preserved under arbitrary `R`-scalar rescaling `i ↦ c i • X i`
(including zero scalars). -/
theorem IsBooleanIndependentElements.smul {R A ι : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] {φ : A →ₗ[R] R} {X : ι → A} (h : IsBooleanIndependentElements φ X)
    (c : ι → R) :
    IsBooleanIndependentElements φ (fun i ↦ c i • X i) := by
  rw [isBooleanIndependentElements_iff] at h ⊢
  refine h.mono fun i ↦ NonUnitalAlgebra.adjoin_le (Set.singleton_subset_iff.2 ?_)
  exact SMulMemClass.smul_mem (c i) (NonUnitalAlgebra.self_mem_adjoin_singleton R (X i))

/-- Element Boolean independence over `ℂ` is preserved under real scalar rescaling
`i ↦ (a i : ℂ) • X i`. -/
theorem IsBooleanIndependentElements.smul_ofReal {A ι : Type*} [Semiring A] [Algebra ℂ A]
    {φ : A →ₗ[ℂ] ℂ} {X : ι → A} (h : IsBooleanIndependentElements φ X) (a : ι → ℝ) :
    IsBooleanIndependentElements φ (fun i ↦ (a i : ℂ) • X i) :=
  IsBooleanIndependentElements.smul h fun i ↦ (a i : ℂ)

/-- Element Boolean independence over `ℂ` is preserved under real scalar action `i ↦ a i • X i`
on any `ℝ`-`ℂ` scalar tower (such as `H →L[ℂ] H`). -/
theorem IsBooleanIndependentElements.smul_real {A ι : Type*} [Semiring A] [Algebra ℂ A]
    [SMul ℝ A] [IsScalarTower ℝ ℂ A] {φ : A →ₗ[ℂ] ℂ} {X : ι → A}
    (h : IsBooleanIndependentElements φ X) (a : ι → ℝ) :
    IsBooleanIndependentElements φ (fun i ↦ a i • X i) := by
  have heq : (fun i ↦ a i • X i) = fun i ↦ (a i : ℂ) • X i := by
    ext i
    rw [← mul_one (a i : ℂ), ← Complex.real_smul, smul_assoc, one_smul]
  rw [heq]
  exact IsBooleanIndependentElements.smul_ofReal h a

end BooleanIndependence

/-! ### Univariate Boolean cumulant recurrence and Speicher–Woroudi convolution theorem -/

section SpeicherWoroudi

private lemma range_succ_succ_erase_zero (k : ℕ) :
    (Finset.range (k + 2)).erase 0 = (Finset.range (k + 1)).image (· + 1) := by
  ext m
  simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_image]
  refine ⟨fun ⟨hm0, hlt⟩ ↦ ⟨m - 1, by omega, by omega⟩, ?_⟩
  rintro ⟨j, hj, rfl⟩
  omega

private lemma min'_range_pos {n : ℕ} (hn : 0 < n) :
    (Finset.range n).min' (nonempty_range_iff.2 hn.ne') = 0 :=
  le_antisymm (min'_le _ 0 (Finset.mem_range.2 hn)) (Nat.zero_le _)

private lemma min'_erase_zero_range (k : ℕ)
    (h : ((Finset.range (k + 2)).erase 0).Nonempty) :
    ((Finset.range (k + 2)).erase 0).min' h = 1 := by
  refine le_antisymm
    (min'_le _ 1 (Finset.mem_erase.2 ⟨Nat.one_ne_zero, Finset.mem_range.2 (by omega)⟩))
    (le_min' _ _ _ fun m hm ↦ ?_)
  have hm0 : m ≠ 0 := (Finset.mem_erase.1 hm).1
  omega

/-- Auxiliary shifted first-element expansion for powers of a single element `X` in `A`. -/
private lemma booleanCumulant_update_zero_pow {R A : Type*} [CommRing R] [Monoid A]
    (φ : A → R) (X : A) :
    ∀ (k r : ℕ),
      booleanCumulant φ (Function.update (fun _ : ℕ ↦ X) 0 (X ^ r)) (Finset.range (k + 1)) =
        φ (X ^ (r + k)) -
          ∑ j ∈ Finset.range k,
            φ (X ^ (r + j)) *
              booleanCumulant φ (fun _ : ℕ ↦ X) (Finset.range (k - 1 - j + 1))
  | 0, r => by
    have hr1 : Finset.range 1 = ({0} : Finset ℕ) := rfl
    rw [hr1, booleanCumulant_singleton, update_self, add_zero, sum_range_zero, sub_zero]
  | k + 1, r => by
    have hs1 : 1 < #(Finset.range (k + 2)) := by rw [card_range]; omega
    have hs : (Finset.range (k + 2)).Nonempty := nonempty_range_iff.2 (by omega)
    have hmin0 : (Finset.range (k + 2)).min' hs = 0 := min'_range_pos (by omega)
    have hs' : ((Finset.range (k + 2)).erase ((Finset.range (k + 2)).min' hs)).Nonempty := by
      rw [hmin0]
      exact ⟨1, Finset.mem_erase.2 ⟨Nat.one_ne_zero, Finset.mem_range.2 (by omega)⟩⟩
    have hrec := booleanCumulant_eq_sub φ (Function.update (fun _ : ℕ ↦ X) 0 (X ^ r)) hs1 hs hs'
    rw [hrec]
    simp only [hmin0, min'_erase_zero_range, update_self]
    have hu1 : Function.update (fun _ : ℕ ↦ X) 0 (X ^ r) 1 = X :=
      update_of_ne Nat.one_ne_zero _ _
    rw [hu1, ← pow_succ, range_succ_succ_erase_zero k]
    have hmono : StrictMonoOn (fun i : ℕ ↦ i + 1) (Finset.range (k + 1)) :=
      fun _ _ _ _ h ↦ Nat.add_lt_add_right h 1
    rw [← booleanCumulant_comp_of_strictMonoOn φ hmono,
      ← booleanCumulant_comp_of_strictMonoOn φ hmono]
    have hcomp1 :
        ((Function.update (Function.update (fun _ : ℕ ↦ X) 0 (X ^ r)) 1 (X ^ (r + 1))) ∘
          (fun i : ℕ ↦ i + 1)) = Function.update (fun _ : ℕ ↦ X) 0 (X ^ (r + 1)) := by
      ext i
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi]
    have hcomp2 :
        ((Function.update (fun _ : ℕ ↦ X) 0 (X ^ r)) ∘ (fun i : ℕ ↦ i + 1)) =
          fun _ : ℕ ↦ X := by
      ext i
      simp
    rw [hcomp1, hcomp2, booleanCumulant_update_zero_pow φ X k (r + 1)]
    rw [Nat.add_sub_cancel, Finset.sum_range_succ']
    have hsub_idx : ∀ i ∈ Finset.range k,
        φ (X ^ (r + (i + 1))) *
            booleanCumulant φ (fun _ : ℕ ↦ X) (Finset.range (k - (i + 1) + 1)) =
          φ (X ^ (r + 1 + i)) *
            booleanCumulant φ (fun _ : ℕ ↦ X) (Finset.range (k - 1 - i + 1)) := by
      intro i hi
      have hik : i < k := Finset.mem_range.1 hi
      have h1 : r + (i + 1) = r + 1 + i := by omega
      have h2 : k - (i + 1) = k - 1 - i := by omega
      rw [h1, h2]
    rw [sum_congr rfl hsub_idx]
    have hrk : r + 1 + k = r + (k + 1) := by omega
    rw [hrk, add_zero, Nat.sub_zero]
    ring

/-- Univariate Boolean moment–cumulant recurrence: for any `n : ℕ`,
`b_{n + 1}(X) = φ (X ^ (n + 1)) - ∑ j ∈ range n, φ (X ^ (j + 1)) * b_{n - j}(X)`. -/
private lemma booleanCumulant_range_succ_eq {R A : Type*} [CommRing R] [Monoid A]
    (φ : A → R) (X : A) (n : ℕ) :
    booleanCumulant φ (fun _ : ℕ ↦ X) (Finset.range (n + 1)) =
      φ (X ^ (n + 1)) -
        ∑ j ∈ Finset.range n,
          φ (X ^ (j + 1)) *
            booleanCumulant φ (fun _ : ℕ ↦ X) (Finset.range (n - 1 - j + 1)) := by
  have h := booleanCumulant_update_zero_pow φ X n 1
  have hupd : Function.update (fun _ : ℕ ↦ X) 0 (X ^ 1) = fun _ : ℕ ↦ X := by
    ext i; by_cases hi : i = 0 <;> simp [hi]
  rw [hupd] at h
  simpa only [Nat.add_comm 1] using h

/-- Convolution form of the Boolean moment–cumulant identity for a normalized functional `φ 1 = 1`:
`φ (X ^ (n + 1)) = ∑ p ∈ antidiagonal n, b_{p.1 + 1}(X) * φ (X ^ p.2)`. -/
private lemma apply_pow_succ_eq_sum_antidiagonal {R A : Type*} [CommRing R] [Monoid A]
    {φ : A → R} (hφ1 : φ 1 = 1) (X : A) (n : ℕ) :
    φ (X ^ (n + 1)) =
      ∑ p ∈ Finset.antidiagonal n,
        booleanCumulant φ (fun _ : ℕ ↦ X) (Finset.range (p.1 + 1)) * φ (X ^ p.2) := by
  have hrec := booleanCumulant_range_succ_eq φ X n
  have hanti :
      (∑ p ∈ Finset.antidiagonal n,
        booleanCumulant φ (fun _ : ℕ ↦ X) (Finset.range (p.1 + 1)) * φ (X ^ p.2)) =
      ∑ l ∈ Finset.range (n + 1),
        booleanCumulant φ (fun _ : ℕ ↦ X) (Finset.range (n - l + 1)) * φ (X ^ l) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ booleanCumulant φ (fun _ : ℕ ↦ X) (Finset.range (k + 1)) * φ (X ^ l)),
      ← Finset.sum_range_reflect]
    refine sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have hsub : n + 1 - 1 - l = n - l := by omega
    have hsub2 : n - (n - l) = l := by omega
    rw [hsub, hsub2]
  rw [hanti, Finset.sum_range_succ']
  have hsum_eq :
      (∑ j ∈ Finset.range n,
        booleanCumulant φ (fun _ : ℕ ↦ X) (Finset.range (n - (j + 1) + 1)) * φ (X ^ (j + 1))) =
      ∑ j ∈ Finset.range n,
        φ (X ^ (j + 1)) *
          booleanCumulant φ (fun _ : ℕ ↦ X) (Finset.range (n - 1 - j + 1)) := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j < n := Finset.mem_range.1 hj
    have hsub : n - (j + 1) = n - 1 - j := by omega
    rw [hsub, mul_comm]
  rw [hsum_eq, Nat.sub_zero, pow_zero, hφ1, mul_one]
  linear_combination -hrec

private lemma one_add_sum_range_two_pow (n : ℕ) :
    (1 : ℝ) + ∑ i ∈ Finset.range n, (2 : ℝ) ^ i = (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]
    ring

private lemma norm_booleanCumulant_vectorState_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ξ : H} (hξ : ‖ξ‖ = 1) (X : H →L[ℂ] H) :
    ∀ n : ℕ,
      ‖booleanCumulant (vectorState ξ) (fun _ : ℕ ↦ X) (Finset.range (n + 1))‖ ≤
        (2 : ℝ) ^ n * ‖X‖ ^ (n + 1) := by
  have : Nontrivial H := ⟨⟨ξ, 0, fun h ↦ by simp [h] at hξ⟩⟩
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  rw [booleanCumulant_range_succ_eq (vectorState ξ) X n]
  have h1 : ‖vectorState ξ (X ^ (n + 1))‖ ≤ ‖X‖ ^ (n + 1) :=
    (norm_vectorState_apply_le hξ (X ^ (n + 1))).trans (norm_pow_le X (n + 1))
  calc ‖vectorState ξ (X ^ (n + 1)) -
        ∑ j ∈ Finset.range n,
          vectorState ξ (X ^ (j + 1)) *
            booleanCumulant (vectorState ξ) (fun _ : ℕ ↦ X) (Finset.range (n - 1 - j + 1))‖
      ≤ ‖vectorState ξ (X ^ (n + 1))‖ +
          ‖∑ j ∈ Finset.range n,
            vectorState ξ (X ^ (j + 1)) *
              booleanCumulant (vectorState ξ) (fun _ : ℕ ↦ X) (Finset.range (n - 1 - j + 1))‖ :=
        norm_sub_le _ _
    _ ≤ ‖X‖ ^ (n + 1) +
          ∑ j ∈ Finset.range n,
            ‖vectorState ξ (X ^ (j + 1)) *
              booleanCumulant (vectorState ξ) (fun _ : ℕ ↦ X) (Finset.range (n - 1 - j + 1))‖ :=
        add_le_add h1 (norm_sum_le _ _)
    _ ≤ ‖X‖ ^ (n + 1) +
          ∑ j ∈ Finset.range n, (2 : ℝ) ^ (n - 1 - j) * ‖X‖ ^ (n + 1) := by
        gcongr with j hj
        have hjn : j < n := Finset.mem_range.1 hj
        rw [norm_mul]
        have hm : ‖vectorState ξ (X ^ (j + 1))‖ ≤ ‖X‖ ^ (j + 1) :=
          (norm_vectorState_apply_le hξ (X ^ (j + 1))).trans (norm_pow_le X (j + 1))
        have hb := ih (n - 1 - j) (by omega)
        calc ‖vectorState ξ (X ^ (j + 1))‖ *
              ‖booleanCumulant (vectorState ξ) (fun _ : ℕ ↦ X) (Finset.range (n - 1 - j + 1))‖
            ≤ ‖X‖ ^ (j + 1) * ((2 : ℝ) ^ (n - 1 - j) * ‖X‖ ^ (n - 1 - j + 1)) :=
              mul_le_mul hm hb (norm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (n - 1 - j) * (‖X‖ ^ (j + 1) * ‖X‖ ^ (n - 1 - j + 1)) := by ring
          _ = (2 : ℝ) ^ (n - 1 - j) * ‖X‖ ^ (n + 1) := by
              rw [← pow_add]
              congr 2
              omega
    _ = (1 + ∑ j ∈ Finset.range n, (2 : ℝ) ^ (n - 1 - j)) * ‖X‖ ^ (n + 1) := by
        rw [← sum_mul]; ring
    _ = (2 : ℝ) ^ n * ‖X‖ ^ (n + 1) := by
        rw [Finset.sum_range_reflect (fun i ↦ (2 : ℝ) ^ i) n, one_add_sum_range_two_pow n]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Boolean cumulant Laurent expansion of the self-energy.**
For a bounded self-adjoint operator `X : H →L[ℂ] H`, a unit vector `ξ : H` (`‖ξ‖ = 1`), and any
`z : ℂ` with `0 < z.im` and `2 * ‖X‖ + 1 < ‖z‖`, the Boolean self-energy of `spectralLaw X hX ξ`
expands as the convergent series
`selfEnergy (spectralLaw X hX ξ) z = ∑_{k ≥ 0} b_{k + 1}(X) z ^ (-k)`. -/
theorem hasSum_selfEnergy_spectralLaw (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) {ξ : H}
    (hξ : ‖ξ‖ = 1) {z : ℂ} (hz_im : 0 < z.im) (hz_norm : 2 * ‖X‖ + 1 < ‖z‖) :
    HasSum
      (fun k : ℕ ↦
        booleanCumulant (vectorState ξ) (fun _ : ℕ ↦ X) (Finset.range (k + 1)) * z⁻¹ ^ k)
      (selfEnergy (spectralLaw X hX ξ) z) := by
  have : Nontrivial H := ⟨⟨ξ, 0, fun h ↦ by simp [h] at hξ⟩⟩
  set μ := spectralLaw X hX ξ
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_spectralLaw X hX hξ
  have hz_pos : 0 < ‖z‖ := by linarith [norm_nonneg X]
  have hz_ne : z ≠ 0 := norm_pos_iff.1 hz_pos
  -- Step 1: Convergent moment expansion of `G_μ(z)` and `z * G_μ(z)`.
  have hae : ∀ᵐ x : ℝ ∂μ, ‖(x : ℂ) - 0‖ ≤ ‖X‖ := by
    have hIcc : (Set.Icc (-‖X‖) ‖X‖ : Set ℝ) ∈ ae μ :=
      spectralLaw_compl_Icc_norm_eq_zero X hX ξ
    filter_upwards [hIcc] with x hx
    simpa [Complex.norm_real, Real.norm_eq_abs] using abs_le.2 hx
  have hX_lt_z : ‖X‖ < ‖z - 0‖ := by simpa using (by linarith [norm_nonneg X] : ‖X‖ < ‖z‖)
  have hG_sum : HasSum (fun n : ℕ ↦ vectorState ξ (X ^ n) * z⁻¹ ^ (n + 1))
      (cauchyTransform μ z) := by
    have hres := (hasSum_resolventTransform_of_ae_norm_le (μ := μ) hae hX_lt_z).neg
    rw [← cauchyTransform_def] at hres
    refine hres.congr_fun fun n ↦ ?_
    simp only [sub_zero, neg_mul, neg_neg]
    rw [integral_ofReal_pow_spectralLaw X hX ξ n]
  have hzG_sum : HasSum (fun n : ℕ ↦ vectorState ξ (X ^ n) * z⁻¹ ^ n)
      (z * cauchyTransform μ z) := by
    refine (hG_sum.mul_left z).congr_fun fun n ↦ ?_
    rw [pow_succ']
    exact (calc z * (vectorState ξ (X ^ n) * (z⁻¹ * z⁻¹ ^ n))
        = vectorState ξ (X ^ n) * ((z * z⁻¹) * z⁻¹ ^ n) := by ring
      _ = vectorState ξ (X ^ n) * z⁻¹ ^ n := by rw [mul_inv_cancel₀ hz_ne, one_mul]).symm
  have hzG_sub_one : HasSum (fun n : ℕ ↦ vectorState ξ (X ^ (n + 1)) * z⁻¹ ^ (n + 1))
      (z * cauchyTransform μ z - 1) := by
    have hshift := (hasSum_nat_add_iff' 1).2 hzG_sum
    rw [Finset.sum_range_one, pow_zero, pow_zero, mul_one, vectorState_one hξ] at hshift
    exact hshift
  -- Step 2: Absolute summability of the cumulant series `B(z)` and moment series `z * G_μ(z)`.
  let f : ℕ → ℂ := fun k ↦
    booleanCumulant (vectorState ξ) (fun _ : ℕ ↦ X) (Finset.range (k + 1)) * z⁻¹ ^ (k + 1)
  let g : ℕ → ℂ := fun l ↦ vectorState ξ (X ^ l) * z⁻¹ ^ l
  set r : ℝ := (2 * ‖X‖) * ‖z‖⁻¹
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := by
    dsimp only [r]
    rw [← div_eq_mul_inv, div_lt_one hz_pos]
    linarith
  have hf_norm : Summable (fun k : ℕ ↦ ‖f k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left r)
    dsimp only [f]
    rw [norm_mul, norm_pow, norm_inv]
    have hb := norm_booleanCumulant_vectorState_le hξ X k
    calc ‖booleanCumulant (vectorState ξ) (fun _ : ℕ ↦ X) (Finset.range (k + 1))‖ * ‖z‖⁻¹ ^ (k + 1)
        ≤ ((2 : ℝ) ^ k * ‖X‖ ^ (k + 1)) * ‖z‖⁻¹ ^ (k + 1) := by gcongr
      _ ≤ ((2 : ℝ) ^ (k + 1) * ‖X‖ ^ (k + 1)) * ‖z‖⁻¹ ^ (k + 1) := by
          gcongr <;> norm_num
      _ = r * r ^ k := by dsimp only [r]; ring
  have hg_norm : Summable (fun l : ℕ ↦ ‖g l‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
      (summable_geometric_of_lt_one hr_nonneg hr_lt_one)
    dsimp only [g]
    rw [norm_mul, norm_pow, norm_inv]
    have hm : ‖vectorState ξ (X ^ l)‖ ≤ (2 * ‖X‖) ^ l :=
      ((norm_vectorState_apply_le hξ (X ^ l)).trans (norm_pow_le X l)).trans
        (pow_le_pow_left₀ (norm_nonneg X) (by linarith [norm_nonneg X]) l)
    calc ‖vectorState ξ (X ^ l)‖ * ‖z‖⁻¹ ^ l
        ≤ (2 * ‖X‖) ^ l * ‖z‖⁻¹ ^ l := by gcongr
      _ = r ^ l := by dsimp only [r]; ring
  -- Step 3: Cauchy product `(∑' k, f k) * (z * G_μ(z)) = z * G_μ(z) - 1`.
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm
  have hanti_eq : ∀ n : ℕ,
      (∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2) =
        vectorState ξ (X ^ (n + 1)) * z⁻¹ ^ (n + 1) := fun n ↦ by
    have hcongr : ∀ kl ∈ Finset.antidiagonal n,
        f kl.1 * g kl.2 =
          (booleanCumulant (vectorState ξ) (fun _ : ℕ ↦ X) (Finset.range (kl.1 + 1)) *
            vectorState ξ (X ^ kl.2)) * z⁻¹ ^ (n + 1) := by
      intro kl hkl
      have hsum_idx : kl.1 + 1 + kl.2 = n + 1 := by
        have := Finset.mem_antidiagonal.1 hkl
        omega
      dsimp only [f, g]
      calc (booleanCumulant (vectorState ξ) (fun _ : ℕ ↦ X) (Finset.range (kl.1 + 1)) *
            z⁻¹ ^ (kl.1 + 1)) * (vectorState ξ (X ^ kl.2) * z⁻¹ ^ kl.2)
          = (booleanCumulant (vectorState ξ) (fun _ : ℕ ↦ X) (Finset.range (kl.1 + 1)) *
              vectorState ξ (X ^ kl.2)) * (z⁻¹ ^ (kl.1 + 1) * z⁻¹ ^ kl.2) := by ring
        _ = (booleanCumulant (vectorState ξ) (fun _ : ℕ ↦ X) (Finset.range (kl.1 + 1)) *
              vectorState ξ (X ^ kl.2)) * z⁻¹ ^ (n + 1) := by rw [← pow_add, hsum_idx]
    rw [sum_congr rfl hcongr, ← sum_mul,
      ← apply_pow_succ_eq_sum_antidiagonal (φ := vectorState ξ) (vectorState_one hξ) X n]
  simp_rw [hanti_eq] at hprod
  rw [hzG_sum.tsum_eq, hzG_sub_one.tsum_eq] at hprod
  -- Step 4: Multiply `f` by `z` and divide `hprod` by `G_μ(z) ≠ 0`.
  have hf_hasSum : HasSum f (∑' k : ℕ, f k) := hf_norm.of_norm.hasSum
  have hzf_hasSum : HasSum
      (fun k : ℕ ↦
        booleanCumulant (vectorState ξ) (fun _ : ℕ ↦ X) (Finset.range (k + 1)) * z⁻¹ ^ k)
      (z * ∑' k : ℕ, f k) := by
    refine (hf_hasSum.mul_left z).congr_fun fun k ↦ ?_
    dsimp only [f]
    rw [pow_succ']
    exact (calc z * (booleanCumulant (vectorState ξ) (fun _ : ℕ ↦ X) (Finset.range (k + 1)) *
          (z⁻¹ * z⁻¹ ^ k))
        = booleanCumulant (vectorState ξ) (fun _ : ℕ ↦ X) (Finset.range (k + 1)) *
            ((z * z⁻¹) * z⁻¹ ^ k) := by ring
      _ = booleanCumulant (vectorState ξ) (fun _ : ℕ ↦ X) (Finset.range (k + 1)) * z⁻¹ ^ k := by
          rw [mul_inv_cancel₀ hz_ne, one_mul]).symm
  have hG_ne : cauchyTransform μ z ≠ 0 :=
    cauchyTransform_ne_zero (IsProbabilityMeasure.ne_zero μ) hz_im
  have hself_eq : z * ∑' k : ℕ, f k = selfEnergy μ z := by
    rw [selfEnergy_def, recipCauchyTransform_def]
    apply mul_right_cancel₀ hG_ne
    rw [sub_mul, inv_mul_cancel₀ hG_ne]
    calc (z * ∑' k : ℕ, f k) * cauchyTransform μ z
        = (∑' k : ℕ, f k) * (z * cauchyTransform μ z) := by ring
      _ = z * cauchyTransform μ z - 1 := hprod
  rwa [hself_eq] at hzf_hasSum

/-- **Speicher–Woroudi Operator–Boolean Convolution Theorem (self-energy form).**
If `X : ι → (H →L[ℂ] H)` is a family of bounded self-adjoint operators that is Boolean independent
in a unit vector state `ξ` (`‖ξ‖ = 1`), then for every finite set `A : Finset ι` and every
`z : ℂ` in the upper half-plane (`0 < z.im`),
`selfEnergy (spectralLaw (∑ i ∈ A, X i) _ ξ) z = ∑ i ∈ A, selfEnergy (spectralLaw (X i) _ ξ) z`. -/
theorem selfEnergy_spectralLaw_sum {ι : Type*} {ξ : H} (hξ : ‖ξ‖ = 1)
    {X : ι → (H →L[ℂ] H)} (hX : ∀ i, IsSelfAdjoint (X i))
    (hind : IsBooleanIndependentElements (vectorState ξ) X) (A : Finset ι)
    {z : ℂ} (hz : 0 < z.im) :
    selfEnergy (spectralLaw (∑ i ∈ A, X i) (isSelfAdjoint_sum A fun i _ ↦ hX i) ξ) z =
      ∑ i ∈ A, selfEnergy (spectralLaw (X i) (hX i) ξ) z := by
  set S := ∑ i ∈ A, X i
  have hS : IsSelfAdjoint S := isSelfAdjoint_sum A fun i _ ↦ hX i
  have hprobS : IsProbabilityMeasure (spectralLaw S hS ξ) :=
    isProbabilityMeasure_spectralLaw S hS hξ
  have hprobi : ∀ i, IsProbabilityMeasure (spectralLaw (X i) (hX i) ξ) :=
    fun i ↦ isProbabilityMeasure_spectralLaw (X i) (hX i) hξ
  let R : ℝ := 2 * (‖S‖ + ∑ i ∈ A, ‖X i‖) + 1
  have hR_nonneg : 0 ≤ R := by
    have : 0 ≤ ∑ i ∈ A, ‖X i‖ := sum_nonneg fun i _ ↦ norm_nonneg (X i)
    positivity
  have hdiff_lhs : DifferentiableOn ℂ (selfEnergy (spectralLaw S hS ξ))
      UpperHalfPlane.upperHalfPlaneSet :=
    differentiableOn_selfEnergy (IsProbabilityMeasure.ne_zero (spectralLaw S hS ξ))
  have hdiff_rhs : DifferentiableOn ℂ
      (fun w ↦ ∑ i ∈ A, selfEnergy (spectralLaw (X i) (hX i) ξ) w)
      UpperHalfPlane.upperHalfPlaneSet := by
    suffices ∀ B : Finset ι, DifferentiableOn ℂ
        (fun w ↦ ∑ i ∈ B, selfEnergy (spectralLaw (X i) (hX i) ξ) w)
        UpperHalfPlane.upperHalfPlaneSet from this A
    intro B
    induction B using Finset.cons_induction with
    | empty => simp
    | cons a C _ ih =>
      simp_rw [Finset.sum_cons]
      exact (differentiableOn_selfEnergy
        (IsProbabilityMeasure.ne_zero (spectralLaw (X a) (hX a) ξ))).add ih
  refine eqOn_upperHalfPlaneSet_of_differentiableOn hdiff_lhs hdiff_rhs hR_nonneg
    (fun w hw_im hw_norm ↦ ?_) z hz
  have hsum_nonneg : 0 ≤ ∑ i ∈ A, ‖X i‖ := sum_nonneg fun i _ ↦ norm_nonneg (X i)
  have hwS : 2 * ‖S‖ + 1 < ‖w‖ := by dsimp only [R] at hw_norm; linarith
  have hsS := hasSum_selfEnergy_spectralLaw S hS hξ hw_im hwS
  have hsi : ∀ i ∈ A, HasSum
      (fun k : ℕ ↦
        booleanCumulant (vectorState ξ) (fun _ : ℕ ↦ X i) (Finset.range (k + 1)) * w⁻¹ ^ k)
      (selfEnergy (spectralLaw (X i) (hX i) ξ) w) := by
    intro i hi
    have hi_le : ‖X i‖ ≤ ∑ j ∈ A, ‖X j‖ :=
      single_le_sum (fun j _ ↦ norm_nonneg (X j)) hi
    have hwi : 2 * ‖X i‖ + 1 < ‖w‖ := by
      dsimp only [R] at hw_norm
      linarith [norm_nonneg S]
    exact hasSum_selfEnergy_spectralLaw (X i) (hX i) hξ hw_im hwi
  have hs_rhs := hasSum_sum hsi
  have hterm :
      (fun k : ℕ ↦
        booleanCumulant (vectorState ξ) (fun _ : ℕ ↦ S) (Finset.range (k + 1)) * w⁻¹ ^ k) =
      (fun k : ℕ ↦
        ∑ i ∈ A,
          booleanCumulant (vectorState ξ) (fun _ : ℕ ↦ X i) (Finset.range (k + 1)) * w⁻¹ ^ k) := by
    ext k
    rw [← sum_mul,
      hind.booleanCumulant_sum A (nonempty_range_iff.2 (Nat.succ_ne_zero k))]
  rw [hterm] at hsS
  exact hsS.unique hs_rhs

/-- **Speicher–Woroudi Operator–Boolean Convolution Theorem (binary measure form).**
If `X` and `Y` are bounded self-adjoint operators on `H` that are Boolean independent in a unit
vector state `ξ` (`‖ξ‖ = 1`), then the spectral law of `X + Y` in `ξ` equals the Boolean
convolution of `spectralLaw X hX ξ` and `spectralLaw Y hY ξ`. -/
theorem spectralLaw_add {ξ : H} (hξ : ‖ξ‖ = 1) {X Y : H →L[ℂ] H}
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hind : IsBooleanIndependentElements (vectorState ξ) ![X, Y]) :
    spectralLaw (X + Y) (hX.add hY) ξ =
      booleanConv (spectralLaw X hX ξ) (spectralLaw Y hY ξ) := by
  have hprobX : IsProbabilityMeasure (spectralLaw X hX ξ) :=
    isProbabilityMeasure_spectralLaw X hX hξ
  have hprobY : IsProbabilityMeasure (spectralLaw Y hY ξ) :=
    isProbabilityMeasure_spectralLaw Y hY hξ
  have hprobXY : IsProbabilityMeasure (spectralLaw (X + Y) (hX.add hY) ξ) :=
    isProbabilityMeasure_spectralLaw (X + Y) (hX.add hY) hξ
  refine eq_booleanConv_of_recipCauchyTransform fun z hz ↦ ?_
  have hpair_sa : ∀ i : Fin 2, IsSelfAdjoint (![X, Y] i) := by
    intro i; fin_cases i <;> assumption
  have hse := selfEnergy_spectralLaw_sum hξ hpair_sa hind (Finset.univ : Finset (Fin 2)) hz
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hse
  rw [recipCauchyTransform_eq_sub_selfEnergy, hse, recipCauchyTransform_eq_sub_selfEnergy,
    recipCauchyTransform_eq_sub_selfEnergy]
  ring

/-- For an identically distributed family of Boolean independent self-adjoint operators in a unit
vector state `ξ`, the spectral law of `∑ i ∈ A, X i` is the `#A`-fold Boolean convolution power
`booleanConvPow μ #A`. -/
theorem spectralLaw_sum_eq_booleanConvPow {ι : Type*} {ξ : H} (hξ : ‖ξ‖ = 1)
    {X : ι → (H →L[ℂ] H)} (hX : ∀ i, IsSelfAdjoint (X i))
    (hind : IsBooleanIndependentElements (vectorState ξ) X)
    (A : Finset ι) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ i ∈ A, spectralLaw (X i) (hX i) ξ = μ) :
    spectralLaw (∑ i ∈ A, X i) (isSelfAdjoint_sum A fun i _ ↦ hX i) ξ =
      booleanConvPow μ #A := by
  have hprobS : IsProbabilityMeasure
      (spectralLaw (∑ i ∈ A, X i) (isSelfAdjoint_sum A fun i _ ↦ hX i) ξ) :=
    isProbabilityMeasure_spectralLaw _ _ hξ
  refine Measure.ext_of_recipCauchyTransform fun z hz ↦ ?_
  have hse := selfEnergy_spectralLaw_sum hξ hX hind A hz
  have hrhs : (∑ i ∈ A, selfEnergy (spectralLaw (X i) (hX i) ξ) z) =
      (#A : ℂ) * selfEnergy μ z := by
    rw [sum_congr rfl (fun i hi ↦ by rw [hμ i hi]), sum_const, nsmul_eq_mul]
  rw [recipCauchyTransform_eq_sub_selfEnergy, hse, hrhs,
    recipCauchyTransform_eq_sub_selfEnergy (booleanConvPow μ #A),
    selfEnergy_booleanConvPow μ #A hz]

end SpeicherWoroudi

/-! ### Concrete Hilbert-space witness on `EuclideanSpace ℂ (Fin 3)` -/

section ConcreteWitness

private abbrev Mat3C := Matrix (Fin 3) (Fin 3) ℂ

private def matSwap01 : Mat3C := Matrix.single 0 1 1 + Matrix.single 1 0 1

private def matSwap02 : Mat3C := Matrix.single 0 2 1 + Matrix.single 2 0 1

private def matProj01 : Mat3C := Matrix.single 0 0 1 + Matrix.single 1 1 1

private def matProj02 : Mat3C := Matrix.single 0 0 1 + Matrix.single 2 2 1

private def stateZeroZeroC : Mat3C →ₗ[ℂ] ℂ where
  toFun M := M 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma matSwap01_sq : matSwap01 * matSwap01 = matProj01 := by
  simp [matSwap01, matProj01, add_mul, mul_add, add_comm]

private lemma matSwap02_sq : matSwap02 * matSwap02 = matProj02 := by
  simp [matSwap02, matProj02, add_mul, mul_add, add_comm]

private lemma span_pair_closed_mat3C {g p : Mat3C} (hg2 : g * g = p) (hgp : g * p = g)
    (hpg : p * g = g) (hp2 : p * p = p) {x y : Mat3C}
    (hx : x ∈ Submodule.span ℂ ({g, p} : Set Mat3C))
    (hy : y ∈ Submodule.span ℂ ({g, p} : Set Mat3C)) :
    x * y ∈ Submodule.span ℂ ({g, p} : Set Mat3C) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [add_mul]; exact add_mem ha hb)
    (fun r a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha) hx
  intro a ha
  refine Submodule.span_induction ?_ (by simp)
    (fun c d _ _ hc hd ↦ by rw [mul_add]; exact add_mem hc hd)
    (fun r c _ hc ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hc) hy
  intro b hb
  rcases Set.mem_insert_iff.1 ha with rfl | ha' <;>
    rcases Set.mem_insert_iff.1 hb with rfl | hb'
  · rw [hg2]; exact Submodule.subset_span (by simp)
  · rw [Set.mem_singleton_iff.1 hb', hgp]; exact Submodule.subset_span (by simp)
  · rw [Set.mem_singleton_iff.1 ha', hpg]; exact Submodule.subset_span (by simp)
  · rw [Set.mem_singleton_iff.1 ha', Set.mem_singleton_iff.1 hb', hp2]
    exact Submodule.subset_span (by simp)

private lemma exists_linear_comb_of_mem_adjoin_mat3C {g p : Mat3C} (hg2 : g * g = p)
    (hgp : g * p = g) (hpg : p * g = g) (hp2 : p * p = p) {x : Mat3C}
    (hx : x ∈ NonUnitalAlgebra.adjoin ℂ ({g} : Set Mat3C)) :
    ∃ α β : ℂ, x = α • g + β • p := by
  have hle : NonUnitalAlgebra.adjoin ℂ ({g} : Set Mat3C) ≤
      (Submodule.span ℂ ({g, p} : Set Mat3C)).toNonUnitalSubalgebra
        (fun _ _ ↦ span_pair_closed_mat3C hg2 hgp hpg hp2) :=
    NonUnitalAlgebra.adjoin_le_iff.2 (Set.singleton_subset_iff.2 (Submodule.subset_span (by simp)))
  obtain ⟨α, β, heq⟩ := Submodule.mem_span_pair.1 (hle hx)
  exact ⟨α, β, heq.symm⟩

private lemma exists_linear_comb_swap_mat3C {i : Fin 2} {x : Mat3C}
    (hx : x ∈ NonUnitalAlgebra.adjoin ℂ ({![matSwap01, matSwap02] i} : Set Mat3C)) :
    (i = 0 → ∃ α β : ℂ, x = α • matSwap01 + β • matProj01) ∧
    (i = 1 → ∃ α β : ℂ, x = α • matSwap02 + β • matProj02) := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · refine ⟨fun _ ↦ exists_linear_comb_of_mem_adjoin_mat3C matSwap01_sq
      (by simp [matSwap01, matProj01, add_mul, mul_add, add_comm])
      (by simp [matSwap01, matProj01, add_mul, mul_add, add_comm])
      (by simp [matProj01, add_mul, mul_add, add_comm]) (by simpa using hx), fun h ↦ by simp at h⟩
  · obtain rfl : j = 0 := Subsingleton.elim j 0
    refine ⟨fun h ↦ by simp at h, fun _ ↦ exists_linear_comb_of_mem_adjoin_mat3C matSwap02_sq
      (by simp [matSwap02, matProj02, add_mul, mul_add, add_comm])
      (by simp [matSwap02, matProj02, add_mul, mul_add, add_comm])
      (by simp [matProj02, add_mul, mul_add, add_comm]) (by simpa using hx)⟩

private lemma mul_zero_zero_of_alternating_mat3C :
    ∀ {w : List (Fin 2 × Mat3C)} (hne : w ≠ []),
      (w.map Prod.fst).IsChain (· ≠ ·) →
      (∀ p ∈ w, p.2 ∈ NonUnitalAlgebra.adjoin ℂ ({![matSwap01, matSwap02] p.1} : Set Mat3C)) →
      ((w.map Prod.snd).prod 0 0 = (w.map fun p ↦ p.2 0 0).prod) ∧
      ((w.head hne).1 = 0 → (w.map Prod.snd).prod 2 0 = 0) ∧
      ((w.head hne).1 = 1 → (w.map Prod.snd).prod 1 0 = 0)
  | [], hne, _, _ => (hne rfl).elim
  | [(i, x)], _, _, hw => by
    obtain ⟨h0, h1⟩ := exists_linear_comb_swap_mat3C (hw (i, x) (by simp))
    refine ⟨by simp, fun hi ↦ ?_, fun hi ↦ ?_⟩
    · obtain ⟨α, β, rfl⟩ := h0 hi; simp [matSwap01, matProj01]
    · obtain ⟨α, β, rfl⟩ := h1 hi; simp [matSwap02, matProj02]
  | (i, x) :: (j, y) :: rest, _, halt, hw => by
    simp only [List.map_cons, List.isChain_cons_cons] at halt
    obtain ⟨ih_diag, ih_20, ih_10⟩ :=
      mul_zero_zero_of_alternating_mat3C (List.cons_ne_nil (j, y) rest) halt.2
        fun p hp ↦ hw p (List.mem_cons_of_mem (i, x) hp)
    set P : Mat3C := (((j, y) :: rest).map Prod.snd).prod
    obtain ⟨hx0, hx1⟩ := exists_linear_comb_swap_mat3C (hw (i, x) (by simp))
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact (halt.1 rfl).elim
    · obtain rfl : j' = 0 := Subsingleton.elim j' 0
      obtain ⟨α, β, rfl⟩ := hx0 rfl
      let X : Mat3C := α • matSwap01 + β • matProj01
      refine ⟨?_, fun _ ↦ ?_, fun h ↦ by simp at h⟩
      · change (X * P) 0 0 = X 0 0 * (((Fin.succ 0, y) :: rest).map fun p ↦ p.2 0 0).prod
        rw [Matrix.mul_apply, Fin.sum_univ_three, ← ih_diag, ih_10 rfl]
        have hx02 : X 0 2 = 0 := by simp [X, matSwap01, matProj01]
        rw [hx02, mul_zero, zero_mul, add_zero, add_zero]
      · change (X * P) 2 0 = 0
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        have h2 : X 2 0 = 0 ∧ X 2 1 = 0 ∧ X 2 2 = 0 := by simp [X, matSwap01, matProj01]
        rw [h2.1, h2.2.1, h2.2.2, zero_mul, zero_mul, zero_mul, add_zero, add_zero]
    · obtain rfl : i' = 0 := Subsingleton.elim i' 0
      obtain ⟨α, β, rfl⟩ := hx1 rfl
      let X : Mat3C := α • matSwap02 + β • matProj02
      refine ⟨?_, fun h ↦ by simp at h, fun _ ↦ ?_⟩
      · change (X * P) 0 0 = X 0 0 * ((((0 : Fin 2), y) :: rest).map fun p ↦ p.2 0 0).prod
        rw [Matrix.mul_apply, Fin.sum_univ_three, ← ih_diag, ih_20 rfl]
        have hx01 : X 0 1 = 0 := by simp [X, matSwap02, matProj02]
        rw [hx01, zero_mul, mul_zero, add_zero, add_zero]
      · change (X * P) 1 0 = 0
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        have h1 : X 1 0 = 0 ∧ X 1 1 = 0 ∧ X 1 2 = 0 := by simp [X, matSwap02, matProj02]
        rw [h1.1, h1.2.1, h1.2.2, zero_mul, zero_mul, zero_mul, add_zero, add_zero]
    · obtain rfl : i' = 0 := Subsingleton.elim i' 0
      obtain rfl : j' = 0 := Subsingleton.elim j' 0
      exact (halt.1 rfl).elim

/-- The canonical unit vacuum vector `e₀ = EuclideanSpace.single 0 1` in
`EuclideanSpace ℂ (Fin 3)` for the concrete Hilbert-space witness of Boolean independence. -/
def booleanSwapVec : EuclideanSpace ℂ (Fin 3) :=
  EuclideanSpace.single 0 1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.booleanSwapVec`. -/
theorem booleanSwapVec_def :
    booleanSwapVec = EuclideanSpace.single (0 : Fin 3) (1 : ℂ) := by
  rfl

@[simp]
theorem norm_booleanSwapVec : ‖booleanSwapVec‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 3)).1 0

/-- Bounded self-adjoint operator on `EuclideanSpace ℂ (Fin 3)` swapping `e₀ ↔ e₁` and
annihilating `e₂`. -/
def booleanSwapLeft : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) matSwap01

/-- Bounded self-adjoint operator on `EuclideanSpace ℂ (Fin 3)` swapping `e₀ ↔ e₂` and
annihilating `e₁`. -/
def booleanSwapRight : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) matSwap02

private lemma vectorState_booleanSwapVec_toEuclideanCLM (M : Mat3C) :
    vectorState booleanSwapVec (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) M) = M 0 0 := by
  rw [vectorState_apply, booleanSwapVec_def, EuclideanSpace.inner_single_left]
  simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_single]

@[simp]
theorem booleanSwapLeft_single_zero :
    booleanSwapLeft (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1 := by
  ext i
  rw [booleanSwapLeft, Matrix.ofLp_toEuclideanCLM]
  fin_cases i <;> simp [matSwap01, Matrix.mulVec_single]

@[simp]
theorem booleanSwapLeft_single_one :
    booleanSwapLeft (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 := by
  ext i
  rw [booleanSwapLeft, Matrix.ofLp_toEuclideanCLM]
  fin_cases i <;> simp [matSwap01, Matrix.mulVec_single]

@[simp]
theorem booleanSwapLeft_single_two :
    booleanSwapLeft (EuclideanSpace.single 2 1) = 0 := by
  ext i
  rw [booleanSwapLeft, Matrix.ofLp_toEuclideanCLM]
  fin_cases i <;> simp [matSwap01, Matrix.mulVec_single]

@[simp]
theorem booleanSwapRight_single_zero :
    booleanSwapRight (EuclideanSpace.single 0 1) = EuclideanSpace.single 2 1 := by
  ext i
  rw [booleanSwapRight, Matrix.ofLp_toEuclideanCLM]
  fin_cases i <;> simp [matSwap02, Matrix.mulVec_single]

@[simp]
theorem booleanSwapRight_single_one :
    booleanSwapRight (EuclideanSpace.single 1 1) = 0 := by
  ext i
  rw [booleanSwapRight, Matrix.ofLp_toEuclideanCLM]
  fin_cases i <;> simp [matSwap02, Matrix.mulVec_single]

@[simp]
theorem booleanSwapRight_single_two :
    booleanSwapRight (EuclideanSpace.single 2 1) = EuclideanSpace.single 0 1 := by
  ext i
  rw [booleanSwapRight, Matrix.ofLp_toEuclideanCLM]
  fin_cases i <;> simp [matSwap02, Matrix.mulVec_single]

/-- `booleanSwapLeft` is self-adjoint on `EuclideanSpace ℂ (Fin 3)`. -/
theorem isSelfAdjoint_booleanSwapLeft : IsSelfAdjoint booleanSwapLeft := by
  rw [isSelfAdjoint_iff, booleanSwapLeft, ← map_star]
  congr 1
  simp [matSwap01, Matrix.star_eq_conjTranspose, add_comm]

/-- `booleanSwapRight` is self-adjoint on `EuclideanSpace ℂ (Fin 3)`. -/
theorem isSelfAdjoint_booleanSwapRight : IsSelfAdjoint booleanSwapRight := by
  rw [isSelfAdjoint_iff, booleanSwapRight, ← map_star]
  congr 1
  simp [matSwap02, Matrix.star_eq_conjTranspose, add_comm]

/-- `booleanSwapLeft` and `booleanSwapRight` do not commute on `EuclideanSpace ℂ (Fin 3)`. -/
theorem not_commute_booleanSwapLeft_booleanSwapRight :
    ¬ Commute booleanSwapLeft booleanSwapRight := by
  intro hcomm
  have hv := congrArg (fun T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) ↦
    (T (EuclideanSpace.single 1 1)).ofLp 2) hcomm.eq
  simp only [mul_apply_eq_comp, booleanSwapRight_single_one, map_zero,
    WithLp.ofLp_zero, Pi.zero_apply, booleanSwapLeft_single_one,
    booleanSwapRight_single_zero, PiLp.ofLp_single, Pi.single_eq_same] at hv
  exact one_ne_zero hv.symm

/-- The self-adjoint swap operators `![booleanSwapLeft, booleanSwapRight]` on
`EuclideanSpace ℂ (Fin 3)` are Boolean independent in the vacuum vector state `booleanSwapVec`. -/
theorem isBooleanIndependentElements_booleanSwap :
    IsBooleanIndependentElements (vectorState booleanSwapVec)
      ![booleanSwapLeft, booleanSwapRight] := by
  have hmat : IsBooleanIndependentElements stateZeroZeroC ![matSwap01, matSwap02] := by
    rw [isBooleanIndependentElements_iff, isBooleanIndependent_iff]
    exact fun w hne halt hw ↦ (mul_zero_zero_of_alternating_mat3C hne halt hw).1
  let Φ : Mat3C →ₙₐ[ℂ] (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) :=
    (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)).toNonUnitalStarAlgHom.toNonUnitalAlgHom
  have hcomp : (vectorState booleanSwapVec).comp (LinearMap.ofClass Φ) = stateZeroZeroC := by
    ext M
    exact vectorState_booleanSwapVec_toEuclideanCLM M
  have himg := hmat.map Φ hcomp
  have hpair : Φ ∘ ![matSwap01, matSwap02] = ![booleanSwapLeft, booleanSwapRight] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rwa [hpair] at himg

private lemma swap_pow_zero_zero {g p : Mat3C} (hg0 : g 0 0 = 0) (hp0 : p 0 0 = 1)
    (hg2 : g * g = p) (hpg : p * g = g) :
    ∀ k : ℕ, (g ^ k) 0 0 = if Even k then 1 else 0 := by
  have hpow : ∀ m : ℕ, g ^ (2 * m + 1) = g ∧ g ^ (2 * m + 2) = p := by
    intro m
    induction m with
    | zero => exact ⟨pow_one g, by simpa [sq] using hg2⟩
    | succ m ih =>
      have h1 : g ^ (2 * (m + 1) + 1) = g := by
        calc g ^ (2 * (m + 1) + 1) = g ^ (2 * m + 2) * g := by rw [← pow_succ]; rfl
          _ = p * g := by rw [ih.2]
          _ = g := hpg
      have h2 : g ^ (2 * (m + 1) + 2) = p := by
        calc g ^ (2 * (m + 1) + 2) = g ^ (2 * (m + 1) + 1) * g := pow_succ g _
          _ = g * g := by rw [h1]
          _ = p := hg2
      exact ⟨h1, h2⟩
  intro k
  rcases k.eq_zero_or_pos with rfl | hk_pos
  · simp
  · rcases Nat.even_or_odd k with hk_even | hk_odd
    · obtain ⟨m, rfl⟩ := hk_even
      have hm_pos : 0 < m := by omega
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      have heq : r + 1 + (r + 1) = 2 * r + 2 := by omega
      have hev : Even (r + 1 + (r + 1)) := ⟨r + 1, rfl⟩
      rw [ite_eq_left hev, heq, (hpow r).2, hp0]
    · have hnot_even : ¬ Even k := Nat.not_even_iff_odd.2 hk_odd
      obtain ⟨m, rfl⟩ := hk_odd
      rw [ite_eq_right hnot_even, (hpow m).1, hg0]

private lemma isBounded_support_rademacherMeasure :
    Bornology.IsBounded TauCeti.Probability.rademacherMeasure.support := by
  rw [TauCeti.Probability.support_rademacherMeasure]
  exact (Set.finite_insert.2 (Set.finite_singleton 1)).isBounded

/-- The spectral law of `booleanSwapLeft` in `booleanSwapVec` is the Rademacher law
`TauCeti.Probability.rademacherMeasure`. -/
@[simp]
theorem spectralLaw_booleanSwapLeft :
    spectralLaw booleanSwapLeft isSelfAdjoint_booleanSwapLeft booleanSwapVec =
      TauCeti.Probability.rademacherMeasure := by
  have hprob : IsProbabilityMeasure
      (spectralLaw booleanSwapLeft isSelfAdjoint_booleanSwapLeft booleanSwapVec) :=
    isProbabilityMeasure_spectralLaw _ _ norm_booleanSwapVec
  refine eq_of_moments_eq_of_isBounded_support
    (isBounded_support_spectralLaw _ _ _) isBounded_support_rademacherMeasure fun k ↦ ?_
  rw [TauCeti.Probability.integral_pow_rademacherMeasure k]
  apply Complex.ofReal_injective
  rw [ofReal_integral_pow_spectralLaw, booleanSwapLeft,
    ← map_pow (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)),
    vectorState_booleanSwapVec_toEuclideanCLM]
  have hm := swap_pow_zero_zero (g := matSwap01) (p := matProj01)
    (by simp [matSwap01]) (by simp [matProj01]) matSwap01_sq
    (by simp [matSwap01, matProj01, add_mul, mul_add, add_comm]) k
  rw [hm]
  split_ifs <;> simp

/-- The spectral law of `booleanSwapRight` in `booleanSwapVec` is the Rademacher law
`TauCeti.Probability.rademacherMeasure`. -/
@[simp]
theorem spectralLaw_booleanSwapRight :
    spectralLaw booleanSwapRight isSelfAdjoint_booleanSwapRight booleanSwapVec =
      TauCeti.Probability.rademacherMeasure := by
  have hprob : IsProbabilityMeasure
      (spectralLaw booleanSwapRight isSelfAdjoint_booleanSwapRight booleanSwapVec) :=
    isProbabilityMeasure_spectralLaw _ _ norm_booleanSwapVec
  refine eq_of_moments_eq_of_isBounded_support
    (isBounded_support_spectralLaw _ _ _) isBounded_support_rademacherMeasure fun k ↦ ?_
  rw [TauCeti.Probability.integral_pow_rademacherMeasure k]
  apply Complex.ofReal_injective
  rw [ofReal_integral_pow_spectralLaw, booleanSwapRight,
    ← map_pow (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)),
    vectorState_booleanSwapVec_toEuclideanCLM]
  have hm := swap_pow_zero_zero (g := matSwap02) (p := matProj02)
    (by simp [matSwap02]) (by simp [matProj02]) matSwap02_sq
    (by simp [matSwap02, matProj02, add_mul, mul_add, add_comm]) k
  rw [hm]
  split_ifs <;> simp

/-- Concrete verification of Speicher–Woroudi's theorem on `EuclideanSpace ℂ (Fin 3)`:
the spectral law of `booleanSwapLeft + booleanSwapRight` in `booleanSwapVec` is the Boolean
convolution of `rademacherMeasure` with itself. -/
theorem spectralLaw_booleanSwapLeft_add_booleanSwapRight :
    spectralLaw (booleanSwapLeft + booleanSwapRight)
        (isSelfAdjoint_booleanSwapLeft.add isSelfAdjoint_booleanSwapRight) booleanSwapVec =
      booleanConv TauCeti.Probability.rademacherMeasure
        TauCeti.Probability.rademacherMeasure := by
  rw [spectralLaw_add norm_booleanSwapVec isSelfAdjoint_booleanSwapLeft
    isSelfAdjoint_booleanSwapRight isBooleanIndependentElements_booleanSwap,
    spectralLaw_booleanSwapLeft, spectralLaw_booleanSwapRight]

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 3)`: there exist a unit vector `ξ` and two
non-commuting bounded self-adjoint operators `X₁, X₂` that are Boolean independent in
`vectorState ξ`, each having spectral law equal to `TauCeti.Probability.rademacherMeasure`. -/
theorem exists_booleanIndependent_rademacher_operators :
    ∃ (ξ : EuclideanSpace ℂ (Fin 3))
      (X₁ X₂ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))
      (hX₁ : IsSelfAdjoint X₁) (hX₂ : IsSelfAdjoint X₂),
      ‖ξ‖ = 1 ∧
      ¬ Commute X₁ X₂ ∧
      IsBooleanIndependentElements (vectorState ξ) ![X₁, X₂] ∧
      spectralLaw X₁ hX₁ ξ = TauCeti.Probability.rademacherMeasure ∧
      spectralLaw X₂ hX₂ ξ = TauCeti.Probability.rademacherMeasure :=
  ⟨booleanSwapVec, booleanSwapLeft, booleanSwapRight, isSelfAdjoint_booleanSwapLeft,
    isSelfAdjoint_booleanSwapRight, norm_booleanSwapVec,
    not_commute_booleanSwapLeft_booleanSwapRight, isBooleanIndependentElements_booleanSwap,
    spectralLaw_booleanSwapLeft, spectralLaw_booleanSwapRight⟩

end ConcreteWitness

end PaperLib.ProbabilityTheory

end
