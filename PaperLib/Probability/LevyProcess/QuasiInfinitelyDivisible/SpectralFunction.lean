module

public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation

/-!
# Spectral Functions and Signed Lebesgue–Stieltjes Integration

Develops the theory of real spectral functions (Khartov's class $V$ of right-continuous functions on
$\mathbb{R}$ of bounded variation vanishing at $-\infty$), their bijection with finite Borel signed
measures on $\mathbb{R}$, their Jordan variation decomposition, and real/complex signed
Lebesgue–Stieltjes integration:

1. **Spectral function class** (`PaperLib.ProbabilityTheory.IsSpectralFunction`): right-continuous
   functions $G : \mathbb{R} \to \mathbb{R}$ with `BoundedVariationOn G Set.univ` and
   $\lim_{x \to -\infty} G(x) = 0$; closure as a real vector space (`0`, `-`, `+`, `-`, `•`),
   monotone and cumulative distribution constructors (`IsSpectralFunction.of_monotone`,
   `isSpectralFunction_measureReal_Iic`, `isSpectralFunction_cdf`), and asymptotic/uniform bounds.
2. **Signed-measure bijection and Jordan variation** (`IsSpectralFunction.toSignedMeasure`,
   `PaperLib.ProbabilityTheory.signedMeasureCdf`): exact inverse correspondence between spectral
   functions and `SignedMeasure ℝ` determined by values on $(-\infty, x]$; positive, negative, and
   total variation functions (`IsSpectralFunction.posVar`, `IsSpectralFunction.negVar`,
   `IsSpectralFunction.totalVarAt`, `IsSpectralFunction.totalVar`) and monotone Stieltjes
   compatibility.
3. **Signed Lebesgue–Stieltjes integration** (`PaperLib.ProbabilityTheory.spectralIntegral`):
   scalar integration $\int_{\mathbb{R}} \varphi(x)\,\mathrm{d}G(x)$ over `RCLike` fields
   $\mathbb{K}$ via `VectorMeasure.scalarMeasureOfReal`, Jordan splitting into Bochner integrals
   over `posPart` and `negPart`, $\mathbb{K}$-linearity in the integrand and $\mathbb{R}$-linearity
   in $G$, total variation norm bounds, and dominated convergence.
4. **Non-vacuity and sharpness witnesses**: standard Gaussian CDF witness, non-monotone spectral
   function witness, and counterexamples showing nonzero constants and the identity are not spectral
   functions.

## Main declarations

* `PaperLib.ProbabilityTheory.IsSpectralFunction`,
  `PaperLib.ProbabilityTheory.isSpectralFunction_def`,
  `PaperLib.ProbabilityTheory.isSpectralFunction_iff`,
  `PaperLib.ProbabilityTheory.IsSpectralFunction.of_monotone`,
  `PaperLib.ProbabilityTheory.isSpectralFunction_measureReal_Iic`,
  `PaperLib.ProbabilityTheory.isSpectralFunction_cdf`.
* `PaperLib.ProbabilityTheory.IsSpectralFunction.toSignedMeasure`,
  `PaperLib.ProbabilityTheory.signedMeasureCdf`,
  `PaperLib.ProbabilityTheory.isSpectralFunction_signedMeasureCdf`,
  `PaperLib.ProbabilityTheory.toSignedMeasure_signedMeasureCdf`,
  `PaperLib.ProbabilityTheory.IsSpectralFunction.signedMeasureCdf_toSignedMeasure`.
* `PaperLib.ProbabilityTheory.IsSpectralFunction.posVar`,
  `PaperLib.ProbabilityTheory.IsSpectralFunction.negVar`,
  `PaperLib.ProbabilityTheory.IsSpectralFunction.totalVarAt`,
  `PaperLib.ProbabilityTheory.IsSpectralFunction.totalVar`,
  `PaperLib.ProbabilityTheory.IsSpectralFunction.exists_jordan_decomp`.
* `PaperLib.ProbabilityTheory.spectralIntegral`,
  `PaperLib.ProbabilityTheory.spectralIntegral_eq_integral_posPart_sub_negPart`,
  `PaperLib.ProbabilityTheory.norm_spectralIntegral_le`,
  `PaperLib.ProbabilityTheory.tendsto_spectralIntegral_of_dominated_convergence`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set ContinuousLinearMap
open scoped ENNReal NNReal Topology ComplexConjugate

namespace PaperLib.ProbabilityTheory

/-! ### Helper lemmas for signed measures and bounded variation -/

section Helpers

private lemma signedMeasure_ext_of_Iic {σ₁ σ₂ : SignedMeasure ℝ}
    (h : ∀ x : ℝ, σ₁ (Set.Iic x) = σ₂ (Set.Iic x)) : σ₁ = σ₂ := by
  set j₁ := σ₁.toJordanDecomposition
  set j₂ := σ₂.toJordanDecomposition
  have hmeas : j₁.posPart + j₂.negPart = j₂.posPart + j₁.negPart := by
    refine Measure.ext_of_Iic _ _ fun x ↦ ?_
    have h₁ := σ₁.apply_eq_posPart_real_sub_negPart_real (measurableSet_Iic (a := x))
    have h₂ := σ₂.apply_eq_posPart_real_sub_negPart_real (measurableSet_Iic (a := x))
    have hreal : (j₁.posPart + j₂.negPart).real (Set.Iic x) =
        (j₂.posPart + j₁.negPart).real (Set.Iic x) := by
      rw [measureReal_add_apply, measureReal_add_apply]
      linarith [h x]
    rw [← ofReal_measureReal (μ := j₁.posPart + j₂.negPart),
      ← ofReal_measureReal (μ := j₂.posPart + j₁.negPart), hreal]
  ext s hs
  have hs' : (j₁.posPart + j₂.negPart).real s = (j₂.posPart + j₁.negPart).real s :=
    congrArg (fun ν : Measure ℝ ↦ ν.real s) hmeas
  rw [measureReal_add_apply, measureReal_add_apply] at hs'
  rw [σ₁.apply_eq_posPart_real_sub_negPart_real hs, σ₂.apply_eq_posPart_real_sub_negPart_real hs]
  linarith

private lemma jordanDecomposition_toSignedMeasure_measure (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ.toSignedMeasure.toJordanDecomposition = ⟨μ, 0, Measure.MutuallySingular.zero_right⟩ := by
  refine JordanDecomposition.toSignedMeasure_injective ?_
  rw [SignedMeasure.toSignedMeasure_toJordanDecomposition]
  simp [JordanDecomposition.toSignedMeasure]

private lemma variation_toSignedMeasure_measure (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ.toSignedMeasure.variation = μ := by
  rw [← SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation,
    jordanDecomposition_toSignedMeasure_measure]
  simp

private lemma boundedVariationOn_zero_univ : BoundedVariationOn (0 : ℝ → ℝ) Set.univ := by
  simp only [BoundedVariationOn]
  rw [eVariationOn.constant_on]
  · simp
  · rintro _ ⟨_, -, rfl⟩ _ ⟨_, -, rfl⟩; rfl

private lemma boundedVariationOn_add_univ {G₁ G₂ : ℝ → ℝ}
    (h₁ : BoundedVariationOn G₁ Set.univ) (h₂ : BoundedVariationOn G₂ Set.univ) :
    BoundedVariationOn (G₁ + G₂) Set.univ := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) (iSup_le ?_)
  rintro ⟨n, u, hu, hus⟩
  calc
    (∑ i ∈ Finset.range n, edist ((G₁ + G₂) (u (i + 1))) ((G₁ + G₂) (u i)))
        ≤ ∑ i ∈ Finset.range n,
            (edist (G₁ (u (i + 1))) (G₁ (u i)) + edist (G₂ (u (i + 1))) (G₂ (u i))) :=
      Finset.sum_le_sum fun i _ ↦ edist_add_add_le _ _ _ _
    _ = (∑ i ∈ Finset.range n, edist (G₁ (u (i + 1))) (G₁ (u i))) +
          (∑ i ∈ Finset.range n, edist (G₂ (u (i + 1))) (G₂ (u i))) := Finset.sum_add_distrib
    _ ≤ eVariationOn G₁ Set.univ + eVariationOn G₂ Set.univ :=
      add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)

private lemma boundedVariationOn_smul_univ {G : ℝ → ℝ} (hG : BoundedVariationOn G Set.univ)
    (c : ℝ) : BoundedVariationOn (c • G) Set.univ := by
  have hlip : LipschitzWith ‖c‖₊ (fun y : ℝ ↦ c * y) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp [dist_eq_norm, ← mul_sub, norm_mul]
  exact hlip.comp_boundedVariationOn hG

private lemma continuousWithinAt_measureReal_Ici (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    ContinuousWithinAt (fun y : ℝ ↦ μ.real (Set.Iic y)) (Set.Ici x) x := by
  obtain ⟨u, u_anti, u_gt, u_lim⟩ := exists_seq_strictAnti_tendsto x
  have hInter : (⋂ n : ℕ, Set.Iic (u n)) = Set.Iic x := by
    ext z
    simp only [Set.mem_iInter, Set.mem_Iic]
    exact ⟨fun hz ↦ ge_of_tendsto' u_lim hz, fun hzx n ↦ hzx.trans (u_gt n).le⟩
  have hseq : Tendsto (fun n : ℕ ↦ μ (Set.Iic (u n))) atTop (𝓝 (μ (Set.Iic x))) := by
    rw [← hInter]
    exact tendsto_measure_iInter_atTop (fun n ↦ (measurableSet_Iic (a := u n)).nullMeasurableSet)
      (fun m n hmn ↦ Set.Iic_subset_Iic.mpr (u_anti.antitone hmn)) ⟨0, measure_ne_top μ _⟩
  have hseqR : Tendsto (fun n : ℕ ↦ μ.real (Set.Iic (u n))) atTop (𝓝 (μ.real (Set.Iic x))) := by
    simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hseq
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hseqR) ε hε
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (u_gt N)), self_mem_nhdsWithin] with y hy₁ hy₂
  have hle₁ : μ.real (Set.Iic x) ≤ μ.real (Set.Iic y) :=
    measureReal_mono (Set.Iic_subset_Iic.mpr hy₂)
  have hle₂ : μ.real (Set.Iic y) ≤ μ.real (Set.Iic (u N)) :=
    measureReal_mono (Set.Iic_subset_Iic.mpr hy₁.le)
  have hd := hN N le_rfl
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hle₁.trans hle₂))] at hd
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle₁)]
  linarith

private lemma tendsto_measureReal_Iic_atBot (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun x : ℝ ↦ μ.real (Set.Iic x)) atBot (𝓝 0) := by
  have hInter : (⋂ n : ℕ, Set.Iic (-(n : ℝ))) = ∅ := by
    ext z
    simp only [Set.mem_iInter, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt (-z)
    exact ⟨n, by linarith⟩
  have hseq : Tendsto (fun n : ℕ ↦ μ (Set.Iic (-(n : ℝ)))) atTop (𝓝 (μ ∅)) := by
    rw [← hInter]
    exact tendsto_measure_iInter_atTop
      (fun n ↦ (measurableSet_Iic (a := -(n : ℝ))).nullMeasurableSet)
      (fun m n hmn ↦ Set.Iic_subset_Iic.mpr (neg_le_neg (Nat.cast_le.mpr hmn)))
      ⟨0, measure_ne_top μ _⟩
  rw [measure_empty] at hseq
  have hseqR : Tendsto (fun n : ℕ ↦ μ.real (Set.Iic (-(n : ℝ)))) atTop (𝓝 0) := by
    simp only [measureReal_def]
    exact ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hseq
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hseqR) ε hε
  rw [Filter.eventually_atBot]
  refine ⟨-(N : ℝ), fun x hx ↦ ?_⟩
  have h0 : 0 ≤ μ.real (Set.Iic x) := measureReal_nonneg
  have hle : μ.real (Set.Iic x) ≤ μ.real (Set.Iic (-(N : ℝ))) :=
    measureReal_mono (Set.Iic_subset_Iic.mpr hx)
  have hd := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith

private lemma scalarIntegral_toSignedMeasure_eq_integral {𝕜 : Type*} [RCLike 𝕜]
    (ν : Measure ℝ) [IsFiniteMeasure ν] (φ : ℝ → 𝕜) :
    ∫ᵛ x, φ x ∂[mul ℝ 𝕜; VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure] = ∫ x, φ x ∂ν := by
  set μs : VectorMeasure ℝ 𝕜 := VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure
  have hvar : μs.variation = ν := by
    rw [VectorMeasure.variation_scalarMeasureOfReal, variation_toSignedMeasure_measure]
  by_cases hφ : Integrable φ ν
  · have hre : Integrable (fun x ↦ RCLike.re (φ x)) ν := RCLike.reCLM.integrable_comp hφ
    have him : Integrable (fun x ↦ RCLike.im (φ x)) ν := RCLike.imCLM.integrable_comp hφ
    let φ₁ : ℝ → 𝕜 := fun x ↦ (RCLike.re (φ x) : 𝕜)
    let φ₂ : ℝ → 𝕜 := fun x ↦ (RCLike.I : 𝕜) * (RCLike.im (φ x) : 𝕜)
    have hre_v : μs.Integrable φ₁ := by rw [VectorMeasure.Integrable, hvar]; exact hre.ofReal
    have him_v : μs.Integrable φ₂ := by
      rw [VectorMeasure.Integrable, hvar]; exact him.ofReal.const_mul RCLike.I
    have hdecomp : φ = φ₁ + φ₂ := by
      ext x; simpa [φ₁, φ₂, mul_comm] using (RCLike.re_add_im (φ x)).symm
    conv_lhs => rw [hdecomp]
    rw [VectorMeasure.integral_add hre_v him_v]
    simp only [φ₁, φ₂]
    rw [VectorMeasure.integral_const_mul, VectorMeasure.integral_ofReal_scalarMeasureOfReal,
      VectorMeasure.integral_ofReal_scalarMeasureOfReal, VectorMeasure.integral_mul_toSignedMeasure,
      VectorMeasure.integral_mul_toSignedMeasure]
    conv_rhs => rw [hdecomp]
    rw [Pi.add_def, integral_add hre.ofReal (him.ofReal.const_mul RCLike.I)]
    simp only [φ₁, φ₂, integral_const_mul, integral_ofReal]
  · have hφ_v : ¬ μs.Integrable φ := by rwa [VectorMeasure.Integrable, hvar]
    rw [VectorMeasure.integral_undef hφ_v, MeasureTheory.integral_undef hφ]

end Helpers

/-! ### Spectral functions (class $V$) and algebraic closure -/

section SpectralFunction

/-- Khartov's class $V$ of spectral functions on $\mathbb{R}$: functions
$G : \mathbb{R} \to \mathbb{R}$ of bounded total variation on $\mathbb{R}$ that are
right-continuous everywhere and satisfy $\lim_{x \to -\infty} G(x) = 0$. -/
class IsSpectralFunction (G : ℝ → ℝ) : Prop where
  /-- Bounded total variation on all of $\mathbb{R}$. -/
  boundedVariation : BoundedVariationOn G Set.univ
  /-- Right-continuity at every point $x \in \mathbb{R}$. -/
  continuousWithinAt_Ici : ∀ x : ℝ, ContinuousWithinAt G (Set.Ici x) x
  /-- Vanishing limit $\lim_{x \to -\infty} G(x) = 0$. -/
  tendsto_atBot : Tendsto G atBot (𝓝 0)

/-- Defining equivalence for `PaperLib.ProbabilityTheory.IsSpectralFunction`. -/
theorem isSpectralFunction_def (G : ℝ → ℝ) :
    IsSpectralFunction G ↔ BoundedVariationOn G Set.univ ∧
      (∀ x : ℝ, ContinuousWithinAt G (Set.Ici x) x) ∧ Tendsto G atBot (𝓝 0) :=
  ⟨fun h ↦ ⟨h.boundedVariation, h.continuousWithinAt_Ici, h.tendsto_atBot⟩,
    fun ⟨hbv, hrc, hbot⟩ ↦ ⟨hbv, hrc, hbot⟩⟩

/-- Characterization of `PaperLib.ProbabilityTheory.IsSpectralFunction`. -/
@[grind =]
theorem isSpectralFunction_iff {G : ℝ → ℝ} :
    IsSpectralFunction G ↔ BoundedVariationOn G Set.univ ∧
      (∀ x : ℝ, ContinuousWithinAt G (Set.Ici x) x) ∧ Tendsto G atBot (𝓝 0) :=
  isSpectralFunction_def G

/-- The zero function is a spectral function. -/
instance instIsSpectralFunctionZero : IsSpectralFunction (0 : ℝ → ℝ) where
  boundedVariation := boundedVariationOn_zero_univ
  continuousWithinAt_Ici _ := continuousWithinAt_const
  tendsto_atBot := tendsto_const_nhds

/-- Explicit spectral-function witness for the zero function. -/
theorem isSpectralFunction_zero : IsSpectralFunction (0 : ℝ → ℝ) := inferInstance

/-- Spectral functions are closed under real scalar multiplication. -/
theorem IsSpectralFunction.smul {G : ℝ → ℝ} (hG : IsSpectralFunction G) (c : ℝ) :
    IsSpectralFunction (c • G) where
  boundedVariation := boundedVariationOn_smul_univ hG.boundedVariation c
  continuousWithinAt_Ici x := continuousWithinAt_const.smul (hG.continuousWithinAt_Ici x)
  tendsto_atBot := by simpa [Pi.smul_def] using hG.tendsto_atBot.const_smul c

/-- Spectral functions are closed under negation. -/
theorem IsSpectralFunction.neg {G : ℝ → ℝ} (hG : IsSpectralFunction G) :
    IsSpectralFunction (-G) := by
  simpa using hG.smul (-1)

/-- Spectral functions are closed under pointwise addition. -/
theorem IsSpectralFunction.add {G₁ G₂ : ℝ → ℝ} (hG₁ : IsSpectralFunction G₁)
    (hG₂ : IsSpectralFunction G₂) : IsSpectralFunction (G₁ + G₂) where
  boundedVariation := boundedVariationOn_add_univ hG₁.boundedVariation hG₂.boundedVariation
  continuousWithinAt_Ici x := (hG₁.continuousWithinAt_Ici x).add (hG₂.continuousWithinAt_Ici x)
  tendsto_atBot := by simpa [Pi.add_def] using hG₁.tendsto_atBot.add hG₂.tendsto_atBot

/-- Spectral functions are closed under pointwise subtraction. -/
theorem IsSpectralFunction.sub {G₁ G₂ : ℝ → ℝ} (hG₁ : IsSpectralFunction G₁)
    (hG₂ : IsSpectralFunction G₂) : IsSpectralFunction (G₁ - G₂) := by
  rw [sub_eq_add_neg]
  exact hG₁.add hG₂.neg

/-- Every monotone right-continuous function on $\mathbb{R}$ vanishing at $-\infty$ and bounded
above is a spectral function. -/
theorem IsSpectralFunction.of_monotone {G : ℝ → ℝ} (hmono : Monotone G)
    (hrc : ∀ x : ℝ, ContinuousWithinAt G (Set.Ici x) x) (hbot : Tendsto G atBot (𝓝 0))
    (hbdd : BddAbove (Set.range G)) : IsSpectralFunction G := by
  obtain ⟨C, hC⟩ := hbdd
  have hnonneg : ∀ x : ℝ, 0 ≤ G x := fun x ↦
    le_of_tendsto hbot (eventually_atBot.mpr ⟨x, fun _ hy ↦ hmono hy⟩)
  refine ⟨(hmono.monotoneOn Set.univ).boundedVariationOn (C := max C 0) fun x _ ↦ ?_, hrc, hbot⟩
  rw [abs_of_nonneg (hnonneg x)]
  exact (hC ⟨x, rfl⟩).trans (le_max_left C 0)

/-- For every finite Borel measure $\mu$ on $\mathbb{R}$, the cumulative mass function
$x \mapsto \mu((-\infty, x])$ is a spectral function. -/
theorem isSpectralFunction_measureReal_Iic (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsSpectralFunction (fun x : ℝ ↦ μ.real (Set.Iic x)) :=
  IsSpectralFunction.of_monotone
    (fun _ _ hxy ↦ measureReal_mono (Set.Iic_subset_Iic.mpr hxy))
    (continuousWithinAt_measureReal_Ici μ)
    (tendsto_measureReal_Iic_atBot μ)
    ⟨μ.real Set.univ, by rintro _ ⟨x, rfl⟩; exact measureReal_mono (Set.subset_univ _)⟩

/-- Every probability cumulative distribution function `ProbabilityTheory.cdf μ` is a spectral
function. -/
instance instIsSpectralFunctionCdf (μ : Measure ℝ) : IsSpectralFunction (cdf μ) :=
  IsSpectralFunction.of_monotone (monotone_cdf μ) (cdf μ).right_continuous
    (tendsto_cdf_atBot μ)
    ⟨1, by
      rintro _ ⟨x, rfl⟩
      exact ge_of_tendsto (tendsto_cdf_atTop μ)
        (eventually_atTop.mpr ⟨x, fun _ hy ↦ monotone_cdf μ hy⟩)⟩

/-- Explicit spectral-function witness for `ProbabilityTheory.cdf μ`. -/
theorem isSpectralFunction_cdf (μ : Measure ℝ) : IsSpectralFunction (cdf μ) := inferInstance

/-- Right-continuity identifies the right limit of a spectral function at every point with its
pointwise value. -/
theorem IsSpectralFunction.rightLim_eq {G : ℝ → ℝ} (hG : IsSpectralFunction G) (x : ℝ) :
    Function.rightLim G x = G x :=
  (hG.continuousWithinAt_Ici x).rightLim_eq

/-- The limit of a spectral function at $-\infty$ recorded via `Filter.limUnder` is $0$. -/
theorem IsSpectralFunction.limUnder_atBot {G : ℝ → ℝ} (hG : IsSpectralFunction G) :
    limUnder atBot G = 0 :=
  hG.tendsto_atBot.limUnder_eq

/-- Every spectral function admits a finite limit at $+\infty$. -/
theorem IsSpectralFunction.tendsto_atTop_limUnder {G : ℝ → ℝ} (hG : IsSpectralFunction G) :
    Tendsto G atTop (𝓝 (limUnder atTop G)) :=
  hG.boundedVariation.tendsto_atTop_limUnder

end SpectralFunction

/-! ### Signed Lebesgue–Stieltjes measure bijection and Jordan variation -/

section SignedMeasureBridge

/-- The finite Borel signed measure on $\mathbb{R}$ associated with a spectral function
$G \in V$. -/
def IsSpectralFunction.toSignedMeasure {G : ℝ → ℝ} (hG : IsSpectralFunction G) : SignedMeasure ℝ :=
  hG.boundedVariation.vectorMeasure

/-- Defining equation for `PaperLib.ProbabilityTheory.IsSpectralFunction.toSignedMeasure`. -/
theorem IsSpectralFunction.toSignedMeasure_def {G : ℝ → ℝ} (hG : IsSpectralFunction G) :
    hG.toSignedMeasure = hG.boundedVariation.vectorMeasure := (rfl)

@[simp, grind =]
theorem IsSpectralFunction.toSignedMeasure_Iic {G : ℝ → ℝ} (hG : IsSpectralFunction G) (x : ℝ) :
    hG.toSignedMeasure (Set.Iic x) = G x := by
  rw [toSignedMeasure_def, BoundedVariationOn.vectorMeasure_Iic, hG.rightLim_eq,
    hG.limUnder_atBot, sub_zero]

@[simp, grind =]
theorem IsSpectralFunction.toSignedMeasure_Ioc {G : ℝ → ℝ} (hG : IsSpectralFunction G)
    {a b : ℝ} (hab : a ≤ b) : hG.toSignedMeasure (Set.Ioc a b) = G b - G a := by
  rw [toSignedMeasure_def, BoundedVariationOn.vectorMeasure_Ioc _ hab, hG.rightLim_eq,
    hG.rightLim_eq]

@[simp, grind =]
theorem IsSpectralFunction.toSignedMeasure_univ {G : ℝ → ℝ} (hG : IsSpectralFunction G) :
    hG.toSignedMeasure Set.univ = limUnder atTop G := by
  rw [toSignedMeasure_def, BoundedVariationOn.vectorMeasure_univ, hG.limUnder_atBot, sub_zero]

/-- Two spectral functions induce the same signed measure if and only if they are equal. -/
theorem IsSpectralFunction.toSignedMeasure_eq_iff {G₁ G₂ : ℝ → ℝ}
    (hG₁ : IsSpectralFunction G₁) (hG₂ : IsSpectralFunction G₂) :
    hG₁.toSignedMeasure = hG₂.toSignedMeasure ↔ G₁ = G₂ := by
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ ?_⟩
  · rw [← hG₁.toSignedMeasure_Iic, ← hG₂.toSignedMeasure_Iic, h]
  · subst h; rfl

/-- Injectivity of the Stieltjes signed-measure assignment on spectral functions. -/
theorem IsSpectralFunction.eq_of_toSignedMeasure_eq {G₁ G₂ : ℝ → ℝ}
    (hG₁ : IsSpectralFunction G₁) (hG₂ : IsSpectralFunction G₂)
    (h : hG₁.toSignedMeasure = hG₂.toSignedMeasure) : G₁ = G₂ :=
  (hG₁.toSignedMeasure_eq_iff hG₂).mp h

@[simp, grind =]
theorem toSignedMeasure_zero : isSpectralFunction_zero.toSignedMeasure = 0 :=
  signedMeasure_ext_of_Iic fun x ↦ by simp

/-- Compatibility of `toSignedMeasure` with negation. -/
theorem IsSpectralFunction.toSignedMeasure_neg {G : ℝ → ℝ} (hG : IsSpectralFunction G) :
    hG.neg.toSignedMeasure = -hG.toSignedMeasure :=
  signedMeasure_ext_of_Iic fun x ↦ by simp

/-- Compatibility of `toSignedMeasure` with addition. -/
theorem IsSpectralFunction.toSignedMeasure_add {G₁ G₂ : ℝ → ℝ}
    (hG₁ : IsSpectralFunction G₁) (hG₂ : IsSpectralFunction G₂) :
    (hG₁.add hG₂).toSignedMeasure = hG₁.toSignedMeasure + hG₂.toSignedMeasure :=
  signedMeasure_ext_of_Iic fun x ↦ by simp

/-- Compatibility of `toSignedMeasure` with subtraction. -/
theorem IsSpectralFunction.toSignedMeasure_sub {G₁ G₂ : ℝ → ℝ}
    (hG₁ : IsSpectralFunction G₁) (hG₂ : IsSpectralFunction G₂) :
    (hG₁.sub hG₂).toSignedMeasure = hG₁.toSignedMeasure - hG₂.toSignedMeasure :=
  signedMeasure_ext_of_Iic fun x ↦ by simp

/-- Compatibility of `toSignedMeasure` with real scalar multiplication. -/
theorem IsSpectralFunction.toSignedMeasure_smul {G : ℝ → ℝ} (hG : IsSpectralFunction G) (c : ℝ) :
    (hG.smul c).toSignedMeasure = c • hG.toSignedMeasure :=
  signedMeasure_ext_of_Iic fun x ↦ by simp

/-- For a finite Borel measure $\mu$ on $\mathbb{R}$, the signed Stieltjes measure of
$x \mapsto \mu((-\infty, x])$ is `μ.toSignedMeasure`. -/
@[simp]
theorem toSignedMeasure_measureReal_Iic (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (isSpectralFunction_measureReal_Iic μ).toSignedMeasure = μ.toSignedMeasure :=
  signedMeasure_ext_of_Iic fun x ↦ by
    rw [IsSpectralFunction.toSignedMeasure_Iic,
      Measure.toSignedMeasure_apply_measurable measurableSet_Iic]

/-- The cumulative distribution function $x \mapsto \sigma((-\infty, x])$ of a Borel signed measure
$\sigma$ on $\mathbb{R}$. -/
def signedMeasureCdf (σ : SignedMeasure ℝ) (x : ℝ) : ℝ :=
  σ (Set.Iic x)

/-- Defining equation for `PaperLib.ProbabilityTheory.signedMeasureCdf`. -/
theorem signedMeasureCdf_def (σ : SignedMeasure ℝ) :
    signedMeasureCdf σ = fun x : ℝ ↦ σ (Set.Iic x) := (rfl)

@[simp, grind =]
theorem signedMeasureCdf_apply (σ : SignedMeasure ℝ) (x : ℝ) :
    signedMeasureCdf σ x = σ (Set.Iic x) := (rfl)

/-- Every Borel signed measure $\sigma$ on $\mathbb{R}$ has a spectral cumulative distribution
function `signedMeasureCdf σ`. -/
instance instIsSpectralFunctionSignedMeasureCdf (σ : SignedMeasure ℝ) :
    IsSpectralFunction (signedMeasureCdf σ) := by
  have heq : signedMeasureCdf σ =
      (fun x ↦ σ.toJordanDecomposition.posPart.real (Set.Iic x)) -
        (fun x ↦ σ.toJordanDecomposition.negPart.real (Set.Iic x)) := by
    ext x
    exact σ.apply_eq_posPart_real_sub_negPart_real measurableSet_Iic
  rw [heq]
  exact (isSpectralFunction_measureReal_Iic _).sub (isSpectralFunction_measureReal_Iic _)

/-- Explicit spectral-function witness for `PaperLib.ProbabilityTheory.signedMeasureCdf σ`. -/
theorem isSpectralFunction_signedMeasureCdf (σ : SignedMeasure ℝ) :
    IsSpectralFunction (signedMeasureCdf σ) := inferInstance

/-- Taking the signed Stieltjes measure of `signedMeasureCdf σ` recovers $\sigma$. -/
@[simp, grind =]
theorem toSignedMeasure_signedMeasureCdf (σ : SignedMeasure ℝ) :
    (isSpectralFunction_signedMeasureCdf σ).toSignedMeasure = σ :=
  signedMeasure_ext_of_Iic fun x ↦ by simp

/-- Taking `signedMeasureCdf` of `hG.toSignedMeasure` recovers $G$. -/
@[simp, grind =]
theorem IsSpectralFunction.signedMeasureCdf_toSignedMeasure {G : ℝ → ℝ}
    (hG : IsSpectralFunction G) : signedMeasureCdf hG.toSignedMeasure = G :=
  funext fun x ↦ hG.toSignedMeasure_Iic x

/-- Positive Jordan variation spectral function $G^+(x) = \mu_G^+((-\infty, x])$ of $G \in V$. -/
def IsSpectralFunction.posVar {G : ℝ → ℝ} (hG : IsSpectralFunction G) (x : ℝ) : ℝ :=
  hG.toSignedMeasure.toJordanDecomposition.posPart.real (Set.Iic x)

/-- Negative Jordan variation spectral function $G^-(x) = \mu_G^-((-\infty, x])$ of $G \in V$. -/
def IsSpectralFunction.negVar {G : ℝ → ℝ} (hG : IsSpectralFunction G) (x : ℝ) : ℝ :=
  hG.toSignedMeasure.toJordanDecomposition.negPart.real (Set.Iic x)

/-- Cumulative total variation $|G|(x) = |\mu_G|((-\infty, x])$ of $G \in V$ on $(-\infty, x]$. -/
def IsSpectralFunction.totalVarAt {G : ℝ → ℝ} (hG : IsSpectralFunction G) (x : ℝ) : ℝ :=
  hG.toSignedMeasure.variation.real (Set.Iic x)

/-- Total variation norm $\|G\| = |\mu_G|(\mathbb{R})$ of a spectral function $G \in V$. -/
def IsSpectralFunction.totalVar {G : ℝ → ℝ} (hG : IsSpectralFunction G) : ℝ :=
  hG.toSignedMeasure.variation.real Set.univ

/-- Defining equation for `PaperLib.ProbabilityTheory.IsSpectralFunction.posVar`. -/
theorem IsSpectralFunction.posVar_def {G : ℝ → ℝ} (hG : IsSpectralFunction G) (x : ℝ) :
    hG.posVar x = hG.toSignedMeasure.toJordanDecomposition.posPart.real (Set.Iic x) := (rfl)

/-- Defining equation for `PaperLib.ProbabilityTheory.IsSpectralFunction.negVar`. -/
theorem IsSpectralFunction.negVar_def {G : ℝ → ℝ} (hG : IsSpectralFunction G) (x : ℝ) :
    hG.negVar x = hG.toSignedMeasure.toJordanDecomposition.negPart.real (Set.Iic x) := (rfl)

/-- Defining equation for `PaperLib.ProbabilityTheory.IsSpectralFunction.totalVarAt`. -/
theorem IsSpectralFunction.totalVarAt_def {G : ℝ → ℝ} (hG : IsSpectralFunction G) (x : ℝ) :
    hG.totalVarAt x = hG.toSignedMeasure.variation.real (Set.Iic x) := (rfl)

/-- Defining equation for `PaperLib.ProbabilityTheory.IsSpectralFunction.totalVar`. -/
theorem IsSpectralFunction.totalVar_def {G : ℝ → ℝ} (hG : IsSpectralFunction G) :
    hG.totalVar = hG.toSignedMeasure.variation.real Set.univ := (rfl)

/-- The positive Jordan variation `hG.posVar` is a spectral function. -/
theorem IsSpectralFunction.isSpectralFunction_posVar {G : ℝ → ℝ} (hG : IsSpectralFunction G) :
    IsSpectralFunction hG.posVar :=
  isSpectralFunction_measureReal_Iic _

/-- The negative Jordan variation `hG.negVar` is a spectral function. -/
theorem IsSpectralFunction.isSpectralFunction_negVar {G : ℝ → ℝ} (hG : IsSpectralFunction G) :
    IsSpectralFunction hG.negVar :=
  isSpectralFunction_measureReal_Iic _

/-- The cumulative total variation `hG.totalVarAt` is a spectral function. -/
theorem IsSpectralFunction.isSpectralFunction_totalVarAt {G : ℝ → ℝ} (hG : IsSpectralFunction G) :
    IsSpectralFunction hG.totalVarAt :=
  isSpectralFunction_measureReal_Iic _

/-- Monotonicity of `hG.posVar`. -/
theorem IsSpectralFunction.monotone_posVar {G : ℝ → ℝ} (hG : IsSpectralFunction G) :
    Monotone hG.posVar :=
  fun _ _ hxy ↦ measureReal_mono (Set.Iic_subset_Iic.mpr hxy)

/-- Monotonicity of `hG.negVar`. -/
theorem IsSpectralFunction.monotone_negVar {G : ℝ → ℝ} (hG : IsSpectralFunction G) :
    Monotone hG.negVar :=
  fun _ _ hxy ↦ measureReal_mono (Set.Iic_subset_Iic.mpr hxy)

/-- Monotonicity of `hG.totalVarAt`. -/
theorem IsSpectralFunction.monotone_totalVarAt {G : ℝ → ℝ} (hG : IsSpectralFunction G) :
    Monotone hG.totalVarAt :=
  fun _ _ hxy ↦ measureReal_mono (Set.Iic_subset_Iic.mpr hxy)

/-- Pointwise Jordan decomposition $G(x) = G^+(x) - G^-(x)$. -/
@[simp, grind =]
theorem IsSpectralFunction.posVar_sub_negVar {G : ℝ → ℝ} (hG : IsSpectralFunction G) (x : ℝ) :
    hG.posVar x - hG.negVar x = G x := by
  rw [posVar_def, negVar_def,
    ← hG.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real measurableSet_Iic,
    hG.toSignedMeasure_Iic]

/-- Pointwise total variation identity $G^+(x) + G^-(x) = |G|(x)$. -/
@[simp, grind =]
theorem IsSpectralFunction.posVar_add_negVar {G : ℝ → ℝ} (hG : IsSpectralFunction G) (x : ℝ) :
    hG.posVar x + hG.negVar x = hG.totalVarAt x := by
  rw [posVar_def, negVar_def, totalVarAt_def, ← measureReal_add_apply,
    ← SignedMeasure.totalVariation, SignedMeasure.totalVariation_eq_variation]

/-- **Jordan decomposition of spectral functions**: every $G \in V$ decomposes as $G = G_1 - G_2$
with $G_1, G_2 \in V$ monotone non-decreasing. -/
theorem IsSpectralFunction.exists_jordan_decomp {G : ℝ → ℝ} (hG : IsSpectralFunction G) :
    ∃ G₁ G₂ : ℝ → ℝ, IsSpectralFunction G₁ ∧ Monotone G₁ ∧
      IsSpectralFunction G₂ ∧ Monotone G₂ ∧ G = G₁ - G₂ :=
  ⟨hG.posVar, hG.negVar, hG.isSpectralFunction_posVar, hG.monotone_posVar,
    hG.isSpectralFunction_negVar, hG.monotone_negVar,
    funext fun x ↦ (hG.posVar_sub_negVar x).symm⟩

/-- Nonnegativity of `hG.totalVarAt`. -/
theorem IsSpectralFunction.totalVarAt_nonneg {G : ℝ → ℝ} (hG : IsSpectralFunction G) (x : ℝ) :
    0 ≤ hG.totalVarAt x :=
  measureReal_nonneg

/-- Nonnegativity of `hG.totalVar`. -/
theorem IsSpectralFunction.totalVar_nonneg {G : ℝ → ℝ} (hG : IsSpectralFunction G) :
    0 ≤ hG.totalVar :=
  measureReal_nonneg

/-- Pointwise domination $|G(x)| \le |G|(x)$. -/
theorem IsSpectralFunction.abs_le_totalVarAt {G : ℝ → ℝ} (hG : IsSpectralFunction G) (x : ℝ) :
    |G x| ≤ hG.totalVarAt x := by
  rw [← hG.posVar_sub_negVar x, ← hG.posVar_add_negVar x]
  have hp : 0 ≤ hG.posVar x := measureReal_nonneg
  have hn : 0 ≤ hG.negVar x := measureReal_nonneg
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Cumulative total variation is bounded by total variation $\|G\|$. -/
theorem IsSpectralFunction.totalVarAt_le_totalVar {G : ℝ → ℝ} (hG : IsSpectralFunction G) (x : ℝ) :
    hG.totalVarAt x ≤ hG.totalVar :=
  measureReal_mono (Set.subset_univ _)

/-- Uniform pointwise bound $|G(x)| \le \|G\|$ for every spectral function $G \in V$. -/
theorem IsSpectralFunction.abs_le_totalVar {G : ℝ → ℝ} (hG : IsSpectralFunction G) (x : ℝ) :
    |G x| ≤ hG.totalVar :=
  (hG.abs_le_totalVarAt x).trans (hG.totalVarAt_le_totalVar x)

/-- Every spectral function is bounded above on $\mathbb{R}$. -/
theorem IsSpectralFunction.bddAbove {G : ℝ → ℝ} (hG : IsSpectralFunction G) :
    BddAbove (Set.range G) :=
  ⟨hG.totalVar, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (hG.abs_le_totalVar x)⟩

/-- Every spectral function is bounded below on $\mathbb{R}$. -/
theorem IsSpectralFunction.bddBelow {G : ℝ → ℝ} (hG : IsSpectralFunction G) :
    BddBelow (Set.range G) :=
  ⟨-hG.totalVar, by rintro _ ⟨x, rfl⟩; linarith [neg_abs_le (G x), hG.abs_le_totalVar x]⟩

/-- The cumulative total variation $|G|(x)$ converges to $\|G\|$ as $x \to +\infty$. -/
theorem IsSpectralFunction.tendsto_totalVarAt_atTop {G : ℝ → ℝ} (hG : IsSpectralFunction G) :
    Tendsto hG.totalVarAt atTop (𝓝 hG.totalVar) := by
  have hUnion : (⋃ n : ℕ, Set.Iic (n : ℝ)) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
    exact exists_nat_ge z
  have hseq : Tendsto (fun n : ℕ ↦ hG.toSignedMeasure.variation (Set.Iic (n : ℝ))) atTop
      (𝓝 (hG.toSignedMeasure.variation Set.univ)) := by
    rw [← hUnion]
    exact tendsto_measure_iUnion_atTop fun m n hmn ↦ Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn)
  have hseqR : Tendsto (fun n : ℕ ↦ hG.totalVarAt (n : ℝ)) atTop (𝓝 hG.totalVar) := by
    simp only [totalVarAt_def, totalVar_def, measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hseq
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hseqR) ε hε
  rw [Filter.eventually_atTop]
  refine ⟨(N : ℝ), fun x hx ↦ ?_⟩
  have hle₁ := hG.monotone_totalVarAt hx
  have hle₂ := hG.totalVarAt_le_totalVar x
  have hd := hN N le_rfl
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hG.totalVarAt_le_totalVar _))] at hd
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle₂)]
  linarith

/-- The total variation $\|G\|$ vanishes if and only if $G = 0$. -/
@[simp, grind =]
theorem IsSpectralFunction.totalVar_eq_zero_iff {G : ℝ → ℝ} (hG : IsSpectralFunction G) :
    hG.totalVar = 0 ↔ G = 0 := by
  refine ⟨fun h0 ↦ funext fun x ↦ abs_eq_zero.mp (le_antisymm
    ((hG.abs_le_totalVar x).trans_eq h0) (abs_nonneg _)), fun hG0 ↦ ?_⟩
  subst hG0
  have hsub : hG = isSpectralFunction_zero := Subsingleton.elim _ _
  rw [hsub, totalVar_def, toSignedMeasure_zero]
  simp

/-- Bundled `StieltjesFunction ℝ` associated with a monotone spectral function. -/
def IsSpectralFunction.toStieltjesFunction {G : ℝ → ℝ} (hG : IsSpectralFunction G)
    (hmono : Monotone G) : StieltjesFunction ℝ where
  toFun := G
  mono' := hmono
  right_continuous' := hG.continuousWithinAt_Ici

/-- Defining equation for `PaperLib.ProbabilityTheory.IsSpectralFunction.toStieltjesFunction`. -/
theorem IsSpectralFunction.toStieltjesFunction_def {G : ℝ → ℝ} (hG : IsSpectralFunction G)
    (hmono : Monotone G) :
    hG.toStieltjesFunction hmono = ⟨G, hmono, hG.continuousWithinAt_Ici⟩ := (rfl)

@[simp, grind =]
theorem IsSpectralFunction.coe_toStieltjesFunction {G : ℝ → ℝ} (hG : IsSpectralFunction G)
    (hmono : Monotone G) : ((hG.toStieltjesFunction hmono : StieltjesFunction ℝ) : ℝ → ℝ) = G :=
  (rfl)

/-- The positive Stieltjes measure of a monotone spectral function is finite. -/
theorem IsSpectralFunction.isFiniteMeasure_stieltjesMeasure {G : ℝ → ℝ} (hG : IsSpectralFunction G)
    (hmono : Monotone G) : IsFiniteMeasure (hG.toStieltjesFunction hmono).measure :=
  ⟨by
    rw [(hG.toStieltjesFunction hmono).measure_univ hG.tendsto_atBot hG.tendsto_atTop_limUnder]
    exact ENNReal.ofReal_lt_top⟩

/-- For a monotone spectral function $G$, `hG.toSignedMeasure` coincides with the positive
Stieltjes measure `(hG.toStieltjesFunction hmono).measure` viewed as a signed measure. -/
theorem IsSpectralFunction.toSignedMeasure_eq_of_monotone {G : ℝ → ℝ} (hG : IsSpectralFunction G)
    (hmono : Monotone G) :
    hG.toSignedMeasure =
      @Measure.toSignedMeasure ℝ _ (hG.toStieltjesFunction hmono).measure
        (hG.isFiniteMeasure_stieltjesMeasure hmono) := by
  have : IsFiniteMeasure (hG.toStieltjesFunction hmono).measure :=
    hG.isFiniteMeasure_stieltjesMeasure hmono
  exact (hG.toStieltjesFunction hmono).vectorMeasure_eq_toSignedMeasure hG.boundedVariation

/-- For a monotone spectral function $G$, the variation measure `hG.toSignedMeasure.variation`
equals its positive Stieltjes measure. -/
theorem IsSpectralFunction.variation_eq_of_monotone {G : ℝ → ℝ} (hG : IsSpectralFunction G)
    (hmono : Monotone G) :
    hG.toSignedMeasure.variation = (hG.toStieltjesFunction hmono).measure := by
  have : IsFiniteMeasure (hG.toStieltjesFunction hmono).measure :=
    hG.isFiniteMeasure_stieltjesMeasure hmono
  rw [hG.toSignedMeasure_eq_of_monotone hmono, variation_toSignedMeasure_measure]

/-- For a monotone spectral function $G$, $\|G\| = \lim_{x \to +\infty} G(x)$. -/
theorem IsSpectralFunction.totalVar_eq_limUnder_of_monotone {G : ℝ → ℝ} (hG : IsSpectralFunction G)
    (hmono : Monotone G) : hG.totalVar = limUnder atTop G := by
  have : IsFiniteMeasure (hG.toStieltjesFunction hmono).measure :=
    hG.isFiniteMeasure_stieltjesMeasure hmono
  have hnonneg : 0 ≤ limUnder atTop G :=
    ge_of_tendsto' hG.tendsto_atTop_limUnder fun x ↦
      le_of_tendsto hG.tendsto_atBot (eventually_atBot.mpr ⟨x, fun _ hy ↦ hmono hy⟩)
  rw [totalVar_def, hG.variation_eq_of_monotone hmono, measureReal_def,
    (hG.toStieltjesFunction hmono).measure_univ hG.tendsto_atBot hG.tendsto_atTop_limUnder,
    sub_zero, ENNReal.toReal_ofReal hnonneg]

end SignedMeasureBridge

/-! ### Signed Lebesgue–Stieltjes integration (`spectralIntegral`) -/

section SpectralIntegral

/-- Signed Lebesgue–Stieltjes integral $\int_{\mathbb{R}} \varphi(x)\,\mathrm{d}G(x)$ of a scalar
function $\varphi : \mathbb{R} \to \mathbb{K}$ (`RCLike 𝕜`) against a spectral function
$G \in V$. -/
def spectralIntegral {𝕜 : Type*} [RCLike 𝕜] {G : ℝ → ℝ} (hG : IsSpectralFunction G)
    (φ : ℝ → 𝕜) : 𝕜 :=
  ∫ᵛ x, φ x ∂[mul ℝ 𝕜; VectorMeasure.scalarMeasureOfReal hG.toSignedMeasure]

/-- Defining equation for `PaperLib.ProbabilityTheory.spectralIntegral`. -/
theorem spectralIntegral_def {𝕜 : Type*} [RCLike 𝕜] {G : ℝ → ℝ} (hG : IsSpectralFunction G)
    (φ : ℝ → 𝕜) :
    spectralIntegral hG φ =
      ∫ᵛ x, φ x ∂[mul ℝ 𝕜; VectorMeasure.scalarMeasureOfReal hG.toSignedMeasure] := (rfl)

/-- Every continuous bounded function on $\mathbb{R}$ is integrable with respect to the variation
measure of any spectral function. -/
theorem IsSpectralFunction.integrable_of_continuous_bounded {E : Type*} [NormedAddCommGroup E]
    {G : ℝ → ℝ} (hG : IsSpectralFunction G) {φ : ℝ → E} (hφ : Continuous φ)
    {C : ℝ} (hC : ∀ x : ℝ, ‖φ x‖ ≤ C) :
    Integrable φ hG.toSignedMeasure.variation :=
  Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ hC)

/-- **Jordan decomposition of the spectral integral**: for every integrand integrable against
`hG.toSignedMeasure.variation`, `spectralIntegral hG φ` splits as the difference of Bochner
integrals against `posPart` and `negPart`. -/
theorem spectralIntegral_eq_integral_posPart_sub_negPart {𝕜 : Type*} [RCLike 𝕜] {G : ℝ → ℝ}
    (hG : IsSpectralFunction G) {φ : ℝ → 𝕜} (hφ : Integrable φ hG.toSignedMeasure.variation) :
    spectralIntegral hG φ =
      (∫ x, φ x ∂hG.toSignedMeasure.toJordanDecomposition.posPart) -
        (∫ x, φ x ∂hG.toSignedMeasure.toJordanDecomposition.negPart) := by
  set j := hG.toSignedMeasure.toJordanDecomposition
  have hv : j.posPart + j.negPart = hG.toSignedMeasure.variation :=
    SignedMeasure.totalVariation_eq_variation hG.toSignedMeasure
  have hφ' : Integrable φ (j.posPart + j.negPart) := hv ▸ hφ
  have hp : (VectorMeasure.scalarMeasureOfReal j.posPart.toSignedMeasure :
      VectorMeasure ℝ 𝕜).Integrable φ := by
    rw [VectorMeasure.Integrable, VectorMeasure.variation_scalarMeasureOfReal,
      variation_toSignedMeasure_measure]
    exact hφ'.left_of_add_measure
  have hn : (VectorMeasure.scalarMeasureOfReal j.negPart.toSignedMeasure :
      VectorMeasure ℝ 𝕜).Integrable φ := by
    rw [VectorMeasure.Integrable, VectorMeasure.variation_scalarMeasureOfReal,
      variation_toSignedMeasure_measure]
    exact hφ'.right_of_add_measure
  have hsm : (VectorMeasure.scalarMeasureOfReal hG.toSignedMeasure : VectorMeasure ℝ 𝕜) =
      VectorMeasure.scalarMeasureOfReal j.posPart.toSignedMeasure -
        VectorMeasure.scalarMeasureOfReal j.negPart.toSignedMeasure := by
    conv_lhs => rw [← hG.toSignedMeasure.toSignedMeasure_toJordanDecomposition]
    exact map_sub VectorMeasure.scalarMeasureOfReal j.posPart.toSignedMeasure
      j.negPart.toSignedMeasure
  rw [spectralIntegral_def, hsm, VectorMeasure.integral_sub_vectorMeasure hp hn,
    scalarIntegral_toSignedMeasure_eq_integral, scalarIntegral_toSignedMeasure_eq_integral]

/-- For a monotone spectral function $G$, `spectralIntegral hG φ` equals the Bochner integral
against its positive Stieltjes measure. -/
theorem spectralIntegral_eq_integral_of_monotone {𝕜 : Type*} [RCLike 𝕜] {G : ℝ → ℝ}
    (hG : IsSpectralFunction G) (hmono : Monotone G) (φ : ℝ → 𝕜) :
    spectralIntegral hG φ = ∫ x, φ x ∂(hG.toStieltjesFunction hmono).measure := by
  have : IsFiniteMeasure (hG.toStieltjesFunction hmono).measure :=
    hG.isFiniteMeasure_stieltjesMeasure hmono
  rw [spectralIntegral_def, hG.toSignedMeasure_eq_of_monotone hmono,
    scalarIntegral_toSignedMeasure_eq_integral]

/-- Integrating against $x \mapsto \mu((-\infty, x])$ for a finite measure $\mu$ recovers the
Bochner integral against $\mu$. -/
@[simp]
theorem spectralIntegral_measureReal_Iic {𝕜 : Type*} [RCLike 𝕜] (μ : Measure ℝ)
    [IsFiniteMeasure μ] (φ : ℝ → 𝕜) :
    spectralIntegral (isSpectralFunction_measureReal_Iic μ) φ = ∫ x, φ x ∂μ := by
  rw [spectralIntegral_def, toSignedMeasure_measureReal_Iic,
    scalarIntegral_toSignedMeasure_eq_integral]

/-- Pointwise congruence for `spectralIntegral` under almost-everywhere equality with respect to
`hG.toSignedMeasure.variation`. -/
theorem spectralIntegral_congr_ae {𝕜 : Type*} [RCLike 𝕜] {G : ℝ → ℝ}
    (hG : IsSpectralFunction G) {φ ψ : ℝ → 𝕜}
    (h : φ =ᵐ[hG.toSignedMeasure.variation] ψ) :
    spectralIntegral hG φ = spectralIntegral hG ψ := by
  refine VectorMeasure.integral_congr_ae ?_
  rwa [VectorMeasure.variation_scalarMeasureOfReal]

@[simp, grind =]
theorem spectralIntegral_zero {𝕜 : Type*} [RCLike 𝕜] {G : ℝ → ℝ} (hG : IsSpectralFunction G) :
    spectralIntegral hG (0 : ℝ → 𝕜) = 0 := by
  simp [spectralIntegral_def]

@[simp, grind =]
theorem spectralIntegral_zero_spectral {𝕜 : Type*} [RCLike 𝕜] (φ : ℝ → 𝕜) :
    spectralIntegral isSpectralFunction_zero φ = 0 := by
  simp [spectralIntegral_def]

/-- Scalar homogeneity of `spectralIntegral` in the integrand. -/
theorem spectralIntegral_const_mul {𝕜 : Type*} [RCLike 𝕜] {G : ℝ → ℝ}
    (hG : IsSpectralFunction G) (c : 𝕜) (φ : ℝ → 𝕜) :
    spectralIntegral hG (fun x ↦ c * φ x) = c * spectralIntegral hG φ :=
  VectorMeasure.integral_const_mul _ c φ

/-- Right scalar multiplication in `spectralIntegral`. -/
theorem spectralIntegral_mul_const {𝕜 : Type*} [RCLike 𝕜] {G : ℝ → ℝ}
    (hG : IsSpectralFunction G) (φ : ℝ → 𝕜) (c : 𝕜) :
    spectralIntegral hG (fun x ↦ φ x * c) = spectralIntegral hG φ * c := by
  simp_rw [mul_comm _ c]
  rw [spectralIntegral_const_mul, mul_comm]

@[simp]
theorem spectralIntegral_neg {𝕜 : Type*} [RCLike 𝕜] {G : ℝ → ℝ}
    (hG : IsSpectralFunction G) (φ : ℝ → 𝕜) :
    spectralIntegral hG (fun x ↦ -φ x) = -spectralIntegral hG φ := by
  simpa using spectralIntegral_const_mul hG (-1 : 𝕜) φ

/-- Additivity of `spectralIntegral` in the integrand. -/
theorem spectralIntegral_add {𝕜 : Type*} [RCLike 𝕜] {G : ℝ → ℝ}
    (hG : IsSpectralFunction G) {φ ψ : ℝ → 𝕜}
    (hφ : Integrable φ hG.toSignedMeasure.variation)
    (hψ : Integrable ψ hG.toSignedMeasure.variation) :
    spectralIntegral hG (fun x ↦ φ x + ψ x) = spectralIntegral hG φ + spectralIntegral hG ψ := by
  refine VectorMeasure.integral_add ?_ ?_
  · rwa [VectorMeasure.integrable_scalarMeasureOfReal_iff]
  · rwa [VectorMeasure.integrable_scalarMeasureOfReal_iff]

/-- Subtractivity of `spectralIntegral` in the integrand. -/
theorem spectralIntegral_sub {𝕜 : Type*} [RCLike 𝕜] {G : ℝ → ℝ}
    (hG : IsSpectralFunction G) {φ ψ : ℝ → 𝕜}
    (hφ : Integrable φ hG.toSignedMeasure.variation)
    (hψ : Integrable ψ hG.toSignedMeasure.variation) :
    spectralIntegral hG (fun x ↦ φ x - ψ x) = spectralIntegral hG φ - spectralIntegral hG ψ := by
  refine VectorMeasure.integral_fun_sub ?_ ?_
  · rwa [VectorMeasure.integrable_scalarMeasureOfReal_iff]
  · rwa [VectorMeasure.integrable_scalarMeasureOfReal_iff]

/-- Compatibility of `spectralIntegral` with real-to-scalar coercion `ℝ → 𝕜`. -/
theorem spectralIntegral_ofReal {𝕜 : Type*} [RCLike 𝕜] {G : ℝ → ℝ}
    (hG : IsSpectralFunction G) (f : ℝ → ℝ) :
    spectralIntegral hG (fun x ↦ (f x : 𝕜)) = (spectralIntegral (𝕜 := ℝ) hG f : 𝕜) := by
  rw [spectralIntegral_def, spectralIntegral_def, VectorMeasure.integral_ofReal_scalarMeasureOfReal]
  have hid : (VectorMeasure.scalarMeasureOfReal hG.toSignedMeasure : SignedMeasure ℝ) =
      hG.toSignedMeasure := by ext s; simp
  rw [hid]

/-- Real part of `spectralIntegral` for an integrable integrand. -/
theorem re_spectralIntegral {𝕜 : Type*} [RCLike 𝕜] {G : ℝ → ℝ}
    (hG : IsSpectralFunction G) {φ : ℝ → 𝕜} (hφ : Integrable φ hG.toSignedMeasure.variation) :
    RCLike.re (spectralIntegral hG φ) =
      spectralIntegral (𝕜 := ℝ) hG (fun x ↦ RCLike.re (φ x)) := by
  set j := hG.toSignedMeasure.toJordanDecomposition
  have hv : j.posPart + j.negPart = hG.toSignedMeasure.variation :=
    SignedMeasure.totalVariation_eq_variation hG.toSignedMeasure
  have hφ' : Integrable φ (j.posPart + j.negPart) := hv ▸ hφ
  have hre : Integrable (fun x ↦ RCLike.re (φ x)) hG.toSignedMeasure.variation :=
    RCLike.reCLM.integrable_comp hφ
  rw [spectralIntegral_eq_integral_posPart_sub_negPart hG hφ,
    spectralIntegral_eq_integral_posPart_sub_negPart hG hre]
  change RCLike.reCLM (∫ x, φ x ∂j.posPart - ∫ x, φ x ∂j.negPart) =
    (∫ x, RCLike.re (φ x) ∂j.posPart) - ∫ x, RCLike.re (φ x) ∂j.negPart
  rw [map_sub, ← RCLike.reCLM.integral_comp_comm hφ'.left_of_add_measure,
    ← RCLike.reCLM.integral_comp_comm hφ'.right_of_add_measure]
  rfl

/-- Imaginary part of `spectralIntegral` for an integrable integrand. -/
theorem im_spectralIntegral {𝕜 : Type*} [RCLike 𝕜] {G : ℝ → ℝ}
    (hG : IsSpectralFunction G) {φ : ℝ → 𝕜} (hφ : Integrable φ hG.toSignedMeasure.variation) :
    RCLike.im (spectralIntegral hG φ) =
      spectralIntegral (𝕜 := ℝ) hG (fun x ↦ RCLike.im (φ x)) := by
  set j := hG.toSignedMeasure.toJordanDecomposition
  have hv : j.posPart + j.negPart = hG.toSignedMeasure.variation :=
    SignedMeasure.totalVariation_eq_variation hG.toSignedMeasure
  have hφ' : Integrable φ (j.posPart + j.negPart) := hv ▸ hφ
  have him : Integrable (fun x ↦ RCLike.im (φ x)) hG.toSignedMeasure.variation :=
    RCLike.imCLM.integrable_comp hφ
  rw [spectralIntegral_eq_integral_posPart_sub_negPart hG hφ,
    spectralIntegral_eq_integral_posPart_sub_negPart hG him]
  change RCLike.imCLM (∫ x, φ x ∂j.posPart - ∫ x, φ x ∂j.negPart) =
    (∫ x, RCLike.im (φ x) ∂j.posPart) - ∫ x, RCLike.im (φ x) ∂j.negPart
  rw [map_sub, ← RCLike.imCLM.integral_comp_comm hφ'.left_of_add_measure,
    ← RCLike.imCLM.integral_comp_comm hφ'.right_of_add_measure]
  rfl

/-- Conjugation symmetry $\overline{\int \varphi\,\mathrm{d}G} =
\int \overline{\varphi}\,\mathrm{d}G$ for every `RCLike` scalar field $\mathbb{K}$. -/
theorem conj_spectralIntegral {𝕜 : Type*} [RCLike 𝕜] {G : ℝ → ℝ}
    (hG : IsSpectralFunction G) (φ : ℝ → 𝕜) :
    conj (spectralIntegral hG φ) = spectralIntegral hG (fun x ↦ conj (φ x)) := by
  by_cases hφ : Integrable φ hG.toSignedMeasure.variation
  · set j := hG.toSignedMeasure.toJordanDecomposition
    have hv : j.posPart + j.negPart = hG.toSignedMeasure.variation :=
      SignedMeasure.totalVariation_eq_variation hG.toSignedMeasure
    have hφ' : Integrable φ (j.posPart + j.negPart) := hv ▸ hφ
    have hconj : Integrable (fun x ↦ conj (φ x)) hG.toSignedMeasure.variation :=
      (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap.integrable_comp hφ
    rw [spectralIntegral_eq_integral_posPart_sub_negPart hG hφ,
      spectralIntegral_eq_integral_posPart_sub_negPart hG hconj, map_sub, integral_conj,
      integral_conj]
  · have hconj : ¬ Integrable (fun x ↦ conj (φ x)) hG.toSignedMeasure.variation := fun hc ↦ hφ <| by
      simpa using (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap.integrable_comp hc
    have h1 : ¬ (VectorMeasure.scalarMeasureOfReal hG.toSignedMeasure :
        VectorMeasure ℝ 𝕜).Integrable φ := by
      rwa [VectorMeasure.integrable_scalarMeasureOfReal_iff]
    have h2 : ¬ (VectorMeasure.scalarMeasureOfReal hG.toSignedMeasure :
        VectorMeasure ℝ 𝕜).Integrable (fun x ↦ conj (φ x)) := by
      rwa [VectorMeasure.integrable_scalarMeasureOfReal_iff]
    rw [spectralIntegral_def, spectralIntegral_def, VectorMeasure.integral_undef h1,
      VectorMeasure.integral_undef h2, map_zero]

/-- Negation of the spectral function negates `spectralIntegral`. -/
@[simp, grind =]
theorem spectralIntegral_neg_spectral {𝕜 : Type*} [RCLike 𝕜] {G : ℝ → ℝ}
    (hG : IsSpectralFunction G) (φ : ℝ → 𝕜) :
    spectralIntegral hG.neg φ = -spectralIntegral hG φ := by
  rw [spectralIntegral_def, spectralIntegral_def, hG.toSignedMeasure_neg, map_neg,
    VectorMeasure.integral_neg_vectorMeasure]

/-- Additivity of `spectralIntegral` in the spectral function $G$. -/
theorem spectralIntegral_add_spectral {𝕜 : Type*} [RCLike 𝕜] {G₁ G₂ : ℝ → ℝ}
    (hG₁ : IsSpectralFunction G₁) (hG₂ : IsSpectralFunction G₂) {φ : ℝ → 𝕜}
    (hφ₁ : Integrable φ hG₁.toSignedMeasure.variation)
    (hφ₂ : Integrable φ hG₂.toSignedMeasure.variation) :
    spectralIntegral (hG₁.add hG₂) φ = spectralIntegral hG₁ φ + spectralIntegral hG₂ φ := by
  rw [spectralIntegral_def, spectralIntegral_def, spectralIntegral_def,
    hG₁.toSignedMeasure_add hG₂, map_add]
  refine VectorMeasure.integral_add_vectorMeasure ?_ ?_
  · rwa [VectorMeasure.integrable_scalarMeasureOfReal_iff]
  · rwa [VectorMeasure.integrable_scalarMeasureOfReal_iff]

/-- Subtractivity of `spectralIntegral` in the spectral function $G$. -/
theorem spectralIntegral_sub_spectral {𝕜 : Type*} [RCLike 𝕜] {G₁ G₂ : ℝ → ℝ}
    (hG₁ : IsSpectralFunction G₁) (hG₂ : IsSpectralFunction G₂) {φ : ℝ → 𝕜}
    (hφ₁ : Integrable φ hG₁.toSignedMeasure.variation)
    (hφ₂ : Integrable φ hG₂.toSignedMeasure.variation) :
    spectralIntegral (hG₁.sub hG₂) φ = spectralIntegral hG₁ φ - spectralIntegral hG₂ φ := by
  rw [spectralIntegral_def, spectralIntegral_def, spectralIntegral_def,
    hG₁.toSignedMeasure_sub hG₂, map_sub]
  refine VectorMeasure.integral_sub_vectorMeasure ?_ ?_
  · rwa [VectorMeasure.integrable_scalarMeasureOfReal_iff]
  · rwa [VectorMeasure.integrable_scalarMeasureOfReal_iff]

/-- Real scalar homogeneity of `spectralIntegral` in the spectral function $G$. -/
theorem spectralIntegral_smul_spectral {𝕜 : Type*} [RCLike 𝕜] {G : ℝ → ℝ}
    (hG : IsSpectralFunction G) (c : ℝ) (φ : ℝ → 𝕜) :
    spectralIntegral (hG.smul c) φ = (c : 𝕜) * spectralIntegral hG φ := by
  have hsm : (VectorMeasure.scalarMeasureOfReal (c • hG.toSignedMeasure) : VectorMeasure ℝ 𝕜) =
      (c : 𝕜) • VectorMeasure.scalarMeasureOfReal hG.toSignedMeasure := by
    ext s
    simp [RCLike.real_smul_eq_coe_mul]
  rw [spectralIntegral_def, spectralIntegral_def, hG.toSignedMeasure_smul, hsm,
    VectorMeasure.integral_smul_vectorMeasure_mul]

/-- **Total-variation norm bound**: $\left\|\int_{\mathbb{R}} \varphi\,\mathrm{d}G\right\| \le
\int_{\mathbb{R}} \|\varphi\|\,\mathrm{d}|\mu_G|$. -/
theorem norm_spectralIntegral_le {𝕜 : Type*} [RCLike 𝕜] {G : ℝ → ℝ}
    (hG : IsSpectralFunction G) (φ : ℝ → 𝕜) :
    ‖spectralIntegral hG φ‖ ≤ ∫ x, ‖φ x‖ ∂hG.toSignedMeasure.variation := by
  by_cases hφ : Integrable φ hG.toSignedMeasure.variation
  · set j := hG.toSignedMeasure.toJordanDecomposition
    have hv : j.posPart + j.negPart = hG.toSignedMeasure.variation :=
      SignedMeasure.totalVariation_eq_variation hG.toSignedMeasure
    have hφ' : Integrable φ (j.posPart + j.negPart) := hv ▸ hφ
    rw [spectralIntegral_eq_integral_posPart_sub_negPart hG hφ, ← hv,
      integral_add_measure hφ'.left_of_add_measure.norm hφ'.right_of_add_measure.norm]
    exact (norm_sub_le _ _).trans (add_le_add (norm_integral_le_integral_norm _)
      (norm_integral_le_integral_norm _))
  · have h1 : ¬ (VectorMeasure.scalarMeasureOfReal hG.toSignedMeasure :
        VectorMeasure ℝ 𝕜).Integrable φ := by
      rwa [VectorMeasure.integrable_scalarMeasureOfReal_iff]
    rw [spectralIntegral_def, VectorMeasure.integral_undef h1, norm_zero]
    exact integral_nonneg fun _ ↦ norm_nonneg _

/-- Uniform-bound norm estimate $\left\|\int_{\mathbb{R}} \varphi\,\mathrm{d}G\right\| \le C \|G\|$
whenever $\|\varphi(x)\| \le C$ for all $x \in \mathbb{R}$. -/
theorem norm_spectralIntegral_le_of_forall_le {𝕜 : Type*} [RCLike 𝕜] {G : ℝ → ℝ}
    (hG : IsSpectralFunction G) {φ : ℝ → 𝕜} {C : ℝ} (hC : ∀ x : ℝ, ‖φ x‖ ≤ C) :
    ‖spectralIntegral hG φ‖ ≤ C * hG.totalVar := by
  have hC0 : 0 ≤ C := (norm_nonneg (φ 0)).trans (hC 0)
  by_cases hint : Integrable (fun x ↦ ‖φ x‖) hG.toSignedMeasure.variation
  · refine (norm_spectralIntegral_le hG φ).trans ?_
    calc
      (∫ x, ‖φ x‖ ∂hG.toSignedMeasure.variation)
          ≤ ∫ _, C ∂hG.toSignedMeasure.variation :=
        integral_mono hint (integrable_const C) hC
      _ = C * hG.totalVar := by rw [integral_const, smul_eq_mul, mul_comm, hG.totalVar_def]
  · calc
      ‖spectralIntegral hG φ‖ ≤ ∫ x, ‖φ x‖ ∂hG.toSignedMeasure.variation :=
        norm_spectralIntegral_le hG φ
      _ = 0 := MeasureTheory.integral_undef hint
      _ ≤ C * hG.totalVar := mul_nonneg hC0 hG.totalVar_nonneg

/-- **Dominated convergence theorem for `spectralIntegral`**. -/
theorem tendsto_spectralIntegral_of_dominated_convergence {𝕜 : Type*} [RCLike 𝕜] {G : ℝ → ℝ}
    (hG : IsSpectralFunction G) {F : ℕ → ℝ → 𝕜} {f : ℝ → 𝕜} (bound : ℝ → ℝ)
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) hG.toSignedMeasure.variation)
    (hbound : Integrable bound hG.toSignedMeasure.variation)
    (hF_le : ∀ n, ∀ᵐ x ∂hG.toSignedMeasure.variation, ‖F n x‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂hG.toSignedMeasure.variation, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ spectralIntegral hG (F n)) atTop (𝓝 (spectralIntegral hG f)) := by
  set j := hG.toSignedMeasure.toJordanDecomposition
  have hv : j.posPart + j.negPart = hG.toSignedMeasure.variation :=
    SignedMeasure.totalVariation_eq_variation hG.toSignedMeasure
  have hle_pos : j.posPart ≤ hG.toSignedMeasure.variation := hv ▸ Measure.le_add_right le_rfl
  have hle_neg : j.negPart ≤ hG.toSignedMeasure.variation := hv ▸ Measure.le_add_left le_rfl
  have hFn_int : ∀ n, Integrable (F n) hG.toSignedMeasure.variation :=
    fun n ↦ hbound.mono' (hF_meas n) (hF_le n)
  have hf_meas : AEStronglyMeasurable f hG.toSignedMeasure.variation :=
    aestronglyMeasurable_of_tendsto_ae _ hF_meas hlim
  have hf_le : ∀ᵐ x ∂hG.toSignedMeasure.variation, ‖f x‖ ≤ bound x := by
    filter_upwards [ae_all_iff.mpr hF_le, hlim] with x hx hxlim
    exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hxlim)
      (Eventually.of_forall hx)
  have hf_int : Integrable f hG.toSignedMeasure.variation := hbound.mono' hf_meas hf_le
  simp_rw [fun n ↦ spectralIntegral_eq_integral_posPart_sub_negPart hG (hFn_int n),
    spectralIntegral_eq_integral_posPart_sub_negPart hG hf_int]
  refine Tendsto.sub ?_ ?_
  · exact tendsto_integral_of_dominated_convergence bound
      (fun n ↦ (hF_meas n).mono_measure hle_pos)
      (hbound.mono_measure hle_pos)
      (fun n ↦ ae_mono hle_pos (hF_le n))
      (ae_mono hle_pos hlim)
  · exact tendsto_integral_of_dominated_convergence bound
      (fun n ↦ (hF_meas n).mono_measure hle_neg)
      (hbound.mono_measure hle_neg)
      (fun n ↦ ae_mono hle_neg (hF_le n))
      (ae_mono hle_neg hlim)

/-- Uniformly bounded continuous dominated convergence for `spectralIntegral`. -/
theorem tendsto_spectralIntegral_of_forall_norm_le {𝕜 : Type*} [RCLike 𝕜] {G : ℝ → ℝ}
    (hG : IsSpectralFunction G) {F : ℕ → ℝ → 𝕜} {f : ℝ → 𝕜} {C : ℝ}
    (hF_cont : ∀ n, Continuous (F n)) (hF_le : ∀ n x, ‖F n x‖ ≤ C)
    (hlim : ∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ spectralIntegral hG (F n)) atTop (𝓝 (spectralIntegral hG f)) :=
  tendsto_spectralIntegral_of_dominated_convergence hG (fun _ ↦ C)
    (fun n ↦ (hF_cont n).aestronglyMeasurable) (integrable_const C)
    (fun n ↦ ae_of_all _ (hF_le n)) (ae_of_all _ hlim)

end SpectralIntegral

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness: the cumulative distribution function of the standard Gaussian law
$\mathcal{N}(0, 1)$ is a spectral function with total variation $1$. -/
theorem isSpectralFunction_cdf_gaussianReal :
    IsSpectralFunction (cdf (gaussianReal 0 1)) ∧
      (isSpectralFunction_cdf (gaussianReal 0 1)).totalVar = 1 := by
  refine ⟨isSpectralFunction_cdf _, ?_⟩
  rw [(isSpectralFunction_cdf _).totalVar_eq_limUnder_of_monotone (monotone_cdf _),
    (tendsto_cdf_atTop (gaussianReal 0 1)).limUnder_eq]

/-- Separation witness: there exists a spectral function in $V$ that is not monotone. -/
theorem exists_isSpectralFunction_not_monotone :
    ∃ G : ℝ → ℝ, IsSpectralFunction G ∧ ¬ Monotone G := by
  let G : ℝ → ℝ := cdf (Measure.dirac 0) - cdf (Measure.dirac 1)
  refine ⟨G, (isSpectralFunction_cdf _).sub (isSpectralFunction_cdf _), fun hmono ↦ ?_⟩
  have h0 : G 0 = 1 := by simp [G, cdf_eq_real]
  have h1 : G 1 = 0 := by simp [G, cdf_eq_real]
  have hle := hmono (zero_le_one : (0 : ℝ) ≤ 1)
  linarith

/-- Sharpness witness: no nonzero constant function belongs to $V$ (violating $G(-\infty) = 0$). -/
theorem not_isSpectralFunction_const {c : ℝ} (hc : c ≠ 0) :
    ¬ IsSpectralFunction (fun _ : ℝ ↦ c) := fun h ↦
  hc (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atBot)

/-- Sharpness witness: the identity function $x \mapsto x$ is not a spectral function. -/
theorem not_isSpectralFunction_id : ¬ IsSpectralFunction (id : ℝ → ℝ) := by
  intro h
  obtain ⟨C, hC⟩ := h.bddAbove
  have hle : C + 1 ≤ C := hC ⟨C + 1, rfl⟩
  linarith

end Witnesses

end PaperLib.ProbabilityTheory
