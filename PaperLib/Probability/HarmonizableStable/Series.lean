module

public import PaperLib.Probability.HarmonizableStable.Basic
public import PaperLib.Probability.HarmonizableStable.LePageConst
public import Mathlib.Probability.Independence.InfinitePi

import PaperLib.Probability.HarmonizableStable.CharFun
import Mathlib.Probability.Independence.Integration

/-!
# LePage Series Representation and Existence of Complex Isotropic Stable Integrals

Canonical product-space construction and (under standard Lean axioms) realization of complex
rotationally invariant
(isotropic) $\alpha$-stable stochastic integrals on $L^\alpha(\mathbb{R})$ for $\alpha \in (0, 2)$
via Gaussian-modulated LePage random series.

## Main declarations

- `ProbabilityTheory.lepageMeasure`, `ProbabilityTheory.isProbabilityMeasure_lepageMeasure`,
  `ProbabilityTheory.lepageExp`, `ProbabilityTheory.lepageSample`, `ProbabilityTheory.lepageGauss`,
  and their measurability, marginal law, and mutual independence API.
- `ProbabilityTheory.lepageSeriesPartialSum` and `ProbabilityTheory.lepageSeriesIntegral`:
  truncated LePage series partial sums and their unconditionally measurable limit integral.
- `ProbabilityTheory.ae_tendsto_lepageSeries`: almost-sure convergence of the LePage series for
  every $L^\alpha(\mathbb{R})$ integrand ($\alpha \in (0, 2)$).
- `ProbabilityTheory.isComplexIsotropicStableIntegral_lepageSeries` and
  `ProbabilityTheory.isComplexIsotropicStableIntegral_lepageMeasure`: verification that the LePage
  series defines a complex isotropic $\alpha$-stable stochastic integral.
- `ProbabilityTheory.exists_complexIsotropicStableIntegral`: existence of a complex isotropic
  $\alpha$-stable stochastic integral for every $\alpha \in (0, 2)$.
- `ProbabilityTheory.lepageSeries_map_countable_eq`: distributional equivalence on arbitrary
  families of $L^\alpha(\mathbb{R})$ integrands between any complex isotropic $\alpha$-stable
  integral and any LePage series realization.
-/

public section

noncomputable section

open Filter Function MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Canonical LePage Product Space and Measure -/

section CanonicalSpace

/-- The canonical LePage product probability measure on
$(\mathbb{N} \to \mathbb{R}) \times (\mathbb{N} \to \mathbb{R}) \times (\mathbb{N} \to \mathbb{C})$
consisting of independent i.i.d.\ $\mathrm{Exp}(1)$ arrival increments, symmetric log-Pareto
samples $\nu_\varepsilon$, and normalized isotropic complex Gaussians $\gamma_{\sigma_\alpha}$. -/
def lepageMeasure (α ε : ℝ) : Measure ((ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℂ)) :=
  (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).prod
    ((Measure.infinitePi (fun _ : ℕ ↦ logParetoMeasure ε)).prod
      (Measure.infinitePi (fun _ : ℕ ↦ complexGaussianMeasure (isotropicGaussianScale α))))

theorem lepageMeasure_def (α ε : ℝ) :
    lepageMeasure α ε =
      (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).prod
        ((Measure.infinitePi (fun _ : ℕ ↦ logParetoMeasure ε)).prod
          (Measure.infinitePi
            (fun _ : ℕ ↦ complexGaussianMeasure (isotropicGaussianScale α)))) := by
  rfl

/-- For every $\alpha \in \mathbb{R}$ and $\varepsilon > 0$, `ProbabilityTheory.lepageMeasure α ε`
is a probability measure. -/
theorem isProbabilityMeasure_lepageMeasure (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (lepageMeasure α ε) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (logParetoMeasure ε) := isProbabilityMeasure_logParetoMeasure hε
  rw [lepageMeasure_def]
  infer_instance

/-- The $n$-th exponential increment coordinate on the canonical LePage product space. -/
def lepageExp (n : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℂ)) : ℝ := ω.1 n

theorem lepageExp_def (n : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℂ)) : lepageExp n ω = ω.1 n := by rfl

@[simp, grind =]
theorem lepageExp_mk (n : ℕ) (e z : ℕ → ℝ) (g : ℕ → ℂ) : lepageExp n (e, z, g) = e n := by rfl

/-- The $n$-th log-Pareto frequency sample coordinate on the canonical LePage product space. -/
def lepageSample (n : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℂ)) : ℝ := ω.2.1 n

theorem lepageSample_def (n : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℂ)) :
    lepageSample n ω = ω.2.1 n := by rfl

@[simp, grind =]
theorem lepageSample_mk (n : ℕ) (e z : ℕ → ℝ) (g : ℕ → ℂ) :
    lepageSample n (e, z, g) = z n := by rfl

/-- The $n$-th isotropic complex Gaussian coordinate on the canonical LePage product space. -/
def lepageGauss (n : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℂ)) : ℂ := ω.2.2 n

theorem lepageGauss_def (n : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℂ)) :
    lepageGauss n ω = ω.2.2 n := by rfl

@[simp, grind =]
theorem lepageGauss_mk (n : ℕ) (e z : ℕ → ℝ) (g : ℕ → ℂ) :
    lepageGauss n (e, z, g) = g n := by rfl

/-- Measurability of `ProbabilityTheory.lepageExp n`. -/
@[fun_prop]
theorem measurable_lepageExp (n : ℕ) : Measurable (lepageExp n) :=
  (measurable_pi_apply n).comp measurable_fst

/-- Measurability of `ProbabilityTheory.lepageSample n`. -/
@[fun_prop]
theorem measurable_lepageSample (n : ℕ) : Measurable (lepageSample n) :=
  (measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)

/-- Measurability of `ProbabilityTheory.lepageGauss n`. -/
@[fun_prop]
theorem measurable_lepageGauss (n : ℕ) : Measurable (lepageGauss n) :=
  (measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)

private lemma map_fst_lepageMeasure (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (lepageMeasure α ε).map Prod.fst = Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (logParetoMeasure ε) := isProbabilityMeasure_logParetoMeasure hε
  rw [lepageMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_snd_lepageMeasure (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (lepageMeasure α ε).map Prod.snd =
      (Measure.infinitePi (fun _ : ℕ ↦ logParetoMeasure ε)).prod
        (Measure.infinitePi (fun _ : ℕ ↦ complexGaussianMeasure (isotropicGaussianScale α))) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (logParetoMeasure ε) := isProbabilityMeasure_logParetoMeasure hε
  rw [lepageMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]

private lemma map_sample_seq_lepageMeasure (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (lepageMeasure α ε).map (fun ω ↦ ω.2.1) =
      Measure.infinitePi (fun _ : ℕ ↦ logParetoMeasure ε) := by
  let _ : IsProbabilityMeasure (logParetoMeasure ε) := isProbabilityMeasure_logParetoMeasure hε
  change (lepageMeasure α ε).map (Prod.fst ∘ Prod.snd) = _
  rw [← Measure.map_map measurable_fst measurable_snd, map_snd_lepageMeasure α hε,
    Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_gauss_seq_lepageMeasure (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (lepageMeasure α ε).map (fun ω ↦ ω.2.2) =
      Measure.infinitePi (fun _ : ℕ ↦ complexGaussianMeasure (isotropicGaussianScale α)) := by
  let _ : IsProbabilityMeasure (logParetoMeasure ε) := isProbabilityMeasure_logParetoMeasure hε
  change (lepageMeasure α ε).map (Prod.snd ∘ Prod.snd) = _
  rw [← Measure.map_map measurable_snd measurable_snd, map_snd_lepageMeasure α hε,
    Measure.map_snd_prod, measure_univ, one_smul]

/-- Each coordinate `ProbabilityTheory.lepageExp n` has law $\mathrm{Exp}(1)$ under
`ProbabilityTheory.lepageMeasure α ε`. -/
theorem hasLaw_lepageExp (α : ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    HasLaw (lepageExp n) (expMeasure 1) (lepageMeasure α ε) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine ⟨(measurable_lepageExp n).aemeasurable, ?_⟩
  change (lepageMeasure α ε).map ((fun e : ℕ → ℝ ↦ e n) ∘ Prod.fst) = _
  rw [← Measure.map_map (measurable_pi_apply n) measurable_fst, map_fst_lepageMeasure α hε,
    Measure.infinitePi_map_eval]

/-- Each coordinate `ProbabilityTheory.lepageSample n` has law
`ProbabilityTheory.logParetoMeasure ε` under `ProbabilityTheory.lepageMeasure α ε`. -/
theorem hasLaw_lepageSample (α : ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    HasLaw (lepageSample n) (logParetoMeasure ε) (lepageMeasure α ε) := by
  let _ : IsProbabilityMeasure (logParetoMeasure ε) := isProbabilityMeasure_logParetoMeasure hε
  refine ⟨(measurable_lepageSample n).aemeasurable, ?_⟩
  change (lepageMeasure α ε).map ((fun z : ℕ → ℝ ↦ z n) ∘ (Prod.fst ∘ Prod.snd)) = _
  rw [← Measure.map_map (measurable_pi_apply n) (measurable_fst.comp measurable_snd)]
  change ((lepageMeasure α ε).map (fun ω ↦ ω.2.1)).map (fun z : ℕ → ℝ ↦ z n) = _
  rw [map_sample_seq_lepageMeasure α hε, Measure.infinitePi_map_eval]

/-- Each coordinate `ProbabilityTheory.lepageGauss n` has the normalized isotropic complex Gaussian
law under `ProbabilityTheory.lepageMeasure α ε`. -/
theorem hasLaw_lepageGauss (α : ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    HasLaw (lepageGauss n) (complexGaussianMeasure (isotropicGaussianScale α))
      (lepageMeasure α ε) := by
  refine ⟨(measurable_lepageGauss n).aemeasurable, ?_⟩
  change (lepageMeasure α ε).map ((fun g : ℕ → ℂ ↦ g n) ∘ (Prod.snd ∘ Prod.snd)) = _
  rw [← Measure.map_map (measurable_pi_apply n) (measurable_snd.comp measurable_snd)]
  change ((lepageMeasure α ε).map (fun ω ↦ ω.2.2)).map (fun g : ℕ → ℂ ↦ g n) = _
  rw [map_gauss_seq_lepageMeasure α hε, Measure.infinitePi_map_eval]

/-- The exponential increments `ProbabilityTheory.lepageExp` are mutually independent under
`ProbabilityTheory.lepageMeasure α ε`. -/
theorem iIndepFun_lepageExp (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    iIndepFun lepageExp (lepageMeasure α ε) := by
  let _ : IsProbabilityMeasure (lepageMeasure α ε) := isProbabilityMeasure_lepageMeasure α hε
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_lepageExp]
  simp_rw [(hasLaw_lepageExp α hε _).map_eq]
  exact map_fst_lepageMeasure α hε

/-- The log-Pareto frequency samples `ProbabilityTheory.lepageSample` are mutually independent under
`ProbabilityTheory.lepageMeasure α ε`. -/
theorem iIndepFun_lepageSample (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    iIndepFun lepageSample (lepageMeasure α ε) := by
  let _ : IsProbabilityMeasure (lepageMeasure α ε) := isProbabilityMeasure_lepageMeasure α hε
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_lepageSample]
  simp_rw [(hasLaw_lepageSample α hε _).map_eq]
  exact map_sample_seq_lepageMeasure α hε

/-- The isotropic complex Gaussians `ProbabilityTheory.lepageGauss` are mutually independent under
`ProbabilityTheory.lepageMeasure α ε`. -/
theorem iIndepFun_lepageGauss (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    iIndepFun lepageGauss (lepageMeasure α ε) := by
  let _ : IsProbabilityMeasure (lepageMeasure α ε) := isProbabilityMeasure_lepageMeasure α hε
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_lepageGauss]
  simp_rw [(hasLaw_lepageGauss α hε _).map_eq]
  exact map_gauss_seq_lepageMeasure α hε

/-- Under `ProbabilityTheory.lepageMeasure α ε`, the exponential sequence is independent of the
pair of log-Pareto and Gaussian sequences. -/
theorem indepFun_lepageExp_sample_gauss (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IndepFun (fun ω n ↦ lepageExp n ω)
      (fun ω ↦ (fun n ↦ lepageSample n ω, fun n ↦ lepageGauss n ω)) (lepageMeasure α ε) := by
  let _ : IsProbabilityMeasure (lepageMeasure α ε) := isProbabilityMeasure_lepageMeasure α hε
  change IndepFun Prod.fst Prod.snd (lepageMeasure α ε)
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable,
    map_fst_lepageMeasure α hε, map_snd_lepageMeasure α hε]
  change (lepageMeasure α ε).map id = _
  rw [Measure.map_id, lepageMeasure_def]

/-- Under `ProbabilityTheory.lepageMeasure α ε`, the log-Pareto sequence and the complex Gaussian
sequence are independent. -/
theorem indepFun_lepageSample_gauss (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IndepFun (fun ω n ↦ lepageSample n ω) (fun ω n ↦ lepageGauss n ω) (lepageMeasure α ε) := by
  let _ : IsProbabilityMeasure (lepageMeasure α ε) := isProbabilityMeasure_lepageMeasure α hε
  change IndepFun (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) (lepageMeasure α ε)
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_fst.comp measurable_snd).aemeasurable
    (measurable_snd.comp measurable_snd).aemeasurable]
  change (lepageMeasure α ε).map Prod.snd =
    ((lepageMeasure α ε).map (fun ω ↦ ω.2.1)).prod ((lepageMeasure α ε).map (fun ω ↦ ω.2.2))
  rw [map_sample_seq_lepageMeasure α hε, map_gauss_seq_lepageMeasure α hε]
  exact map_snd_lepageMeasure α hε

private lemma indepFun_pair_left_of_indepFun {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (h1 : IndepFun X (fun ω ↦ (Y ω, Z ω)) P) (h2 : IndepFun Y Z P) :
    IndepFun (fun ω ↦ (X ω, Y ω)) Z P := by
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have h12 : P.map (fun ω ↦ (X ω, (Y ω, Z ω))) = (P.map X).prod ((P.map Y).prod (P.map Z)) := by
    rw [h1.map_prod_eq_prod_map_map hX.aemeasurable (hY.prodMk hZ).aemeasurable,
      h2.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable]
  have hassoc : P.map (fun ω ↦ ((X ω, Y ω), Z ω)) = ((P.map X).prod (P.map Y)).prod (P.map Z) := by
    have hcomp : (fun ω ↦ ((X ω, Y ω), Z ω)) =
        MeasurableEquiv.prodAssoc.symm ∘ fun ω ↦ (X ω, (Y ω, Z ω)) := rfl
    rw [hcomp, ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (hX.prodMk (hY.prodMk hZ)), h12]
    exact (measurePreserving_prodAssoc (P.map X) (P.map Y) (P.map Z)).symm.map_eq
  have hXY : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) := by
    have hcomp : (fun ω ↦ (X ω, Y ω)) = Prod.fst ∘ fun ω ↦ ((X ω, Y ω), Z ω) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst ((hX.prodMk hY).prodMk hZ), hassoc,
      Measure.map_fst_prod, measure_univ, one_smul]
  rw [indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hY).aemeasurable hZ.aemeasurable,
    hassoc, hXY]

/-- Under `ProbabilityTheory.lepageMeasure α ε`, the pair of exponential and log-Pareto sequences
is independent of the complex Gaussian sequence. -/
theorem indepFun_lepageExp_sample_vs_gauss (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IndepFun (fun ω ↦ (fun n ↦ lepageExp n ω, fun n ↦ lepageSample n ω))
      (fun ω n ↦ lepageGauss n ω) (lepageMeasure α ε) := by
  let _ : IsProbabilityMeasure (lepageMeasure α ε) := isProbabilityMeasure_lepageMeasure α hε
  exact indepFun_pair_left_of_indepFun measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_snd.comp measurable_snd)
    (indepFun_lepageExp_sample_gauss α hε) (indepFun_lepageSample_gauss α hε)

end CanonicalSpace

/-! ### 2. General LePage Series Partial Sums and Measurable Limit Integral -/

section SeriesDef

/-- The $N$-term truncated LePage series partial sum for integrand `f : ℝ → ℂ` driven by
exponential increments `E`, frequency samples `ζ`, and complex Gaussians `g`. -/
def lepageSeriesPartialSum {Ω : Type*} (α ε : ℝ) (E ζ : ℕ → Ω → ℝ) (g : ℕ → Ω → ℂ)
    (f : ℝ → ℂ) (N : ℕ) (ω : Ω) : ℂ :=
  ((lepageConst α : ℝ) : ℂ) * ∑ m ∈ Finset.range N,
    ((((∑ i ∈ Finset.range (m + 1), E i ω) ^ (-1 / α) : ℝ) : ℂ) *
      (((logParetoPDF ε (ζ m ω)) ^ (-1 / α) : ℝ) : ℂ) * f (ζ m ω) * g m ω)

theorem lepageSeriesPartialSum_def {Ω : Type*} (α ε : ℝ) (E ζ : ℕ → Ω → ℝ) (g : ℕ → Ω → ℂ)
    (f : ℝ → ℂ) (N : ℕ) (ω : Ω) :
    lepageSeriesPartialSum α ε E ζ g f N ω =
      ((lepageConst α : ℝ) : ℂ) * ∑ m ∈ Finset.range N,
        ((((∑ i ∈ Finset.range (m + 1), E i ω) ^ (-1 / α) : ℝ) : ℂ) *
          (((logParetoPDF ε (ζ m ω)) ^ (-1 / α) : ℝ) : ℂ) * f (ζ m ω) * g m ω) := by
  rfl

@[simp, grind =]
theorem lepageSeriesPartialSum_zero_range {Ω : Type*} (α ε : ℝ) (E ζ : ℕ → Ω → ℝ) (g : ℕ → Ω → ℂ)
    (f : ℝ → ℂ) (ω : Ω) : lepageSeriesPartialSum α ε E ζ g f 0 ω = 0 := by
  simp [lepageSeriesPartialSum_def]

@[simp, grind =]
theorem lepageSeriesPartialSum_zero {Ω : Type*} (α ε : ℝ) (E ζ : ℕ → Ω → ℝ) (g : ℕ → Ω → ℂ)
    (N : ℕ) (ω : Ω) : lepageSeriesPartialSum α ε E ζ g 0 N ω = 0 := by
  simp [lepageSeriesPartialSum_def]

/-- Scalar homogeneity of `ProbabilityTheory.lepageSeriesPartialSum` in the integrand. -/
theorem lepageSeriesPartialSum_const_mul {Ω : Type*} (α ε : ℝ) (E ζ : ℕ → Ω → ℝ) (g : ℕ → Ω → ℂ)
    (c : ℂ) (f : ℝ → ℂ) (N : ℕ) (ω : Ω) :
    lepageSeriesPartialSum α ε E ζ g (fun ξ ↦ c * f ξ) N ω =
      c * lepageSeriesPartialSum α ε E ζ g f N ω := by
  simp only [lepageSeriesPartialSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Additivity of `ProbabilityTheory.lepageSeriesPartialSum` in the integrand. -/
theorem lepageSeriesPartialSum_add {Ω : Type*} (α ε : ℝ) (E ζ : ℕ → Ω → ℝ) (g : ℕ → Ω → ℂ)
    (f₁ f₂ : ℝ → ℂ) (N : ℕ) (ω : Ω) :
    lepageSeriesPartialSum α ε E ζ g (fun ξ ↦ f₁ ξ + f₂ ξ) N ω =
      lepageSeriesPartialSum α ε E ζ g f₁ N ω + lepageSeriesPartialSum α ε E ζ g f₂ N ω := by
  simp only [lepageSeriesPartialSum_def, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Measurability of `ProbabilityTheory.lepageSeriesPartialSum` when `E`, `ζ`, `g`, and `f` are
measurable. -/
theorem measurable_lepageSeriesPartialSum {Ω : Type*} [MeasurableSpace Ω] (α ε : ℝ)
    {E ζ : ℕ → Ω → ℝ} {g : ℕ → Ω → ℂ} {f : ℝ → ℂ}
    (hE : ∀ n, Measurable (E n)) (hζ : ∀ n, Measurable (ζ n)) (hg : ∀ n, Measurable (g n))
    (hf : Measurable f) (N : ℕ) :
    Measurable (lepageSeriesPartialSum α ε E ζ g f N) := by
  unfold lepageSeriesPartialSum
  refine measurable_const.mul (Finset.measurable_sum _ fun m _ ↦ ?_)
  have h1 : Measurable fun ω ↦ (((∑ i ∈ Finset.range (m + 1), E i ω) ^ (-1 / α) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      ((Finset.measurable_sum _ fun i _ ↦ hE i).pow_const _)
  have h2 : Measurable fun ω ↦ (((logParetoPDF ε (ζ m ω)) ^ (-1 / α) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      (((measurable_logParetoPDF ε).comp (hζ m)).pow_const _)
  exact ((h1.mul h2).mul (hf.comp (hζ m))).mul (hg m)

private noncomputable def measurableVersion (f : ℝ → ℂ) : ℝ → ℂ := by
  classical
  exact if h : AEStronglyMeasurable f volume then h.mk f else 0

private lemma measurable_measurableVersion (f : ℝ → ℂ) : Measurable (measurableVersion f) := by
  classical
  unfold measurableVersion
  split_ifs with h
  · exact h.stronglyMeasurable_mk.measurable
  · exact measurable_const

private lemma measurableVersion_ae_eq {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) :
    measurableVersion f =ᵐ[volume] f := by
  classical
  simp only [measurableVersion, dite_eq_left hf]
  exact hf.ae_eq_mk.symm

/-- Measurable limit of the LePage series for `f : ℝ → ℂ`, defined via coordinatewise `EReal.liminf`
applied to a Borel-measurable version of `f` so that it is unconditionally measurable whenever
`E`, `ζ`, and `g` are measurable and coincides with the limit whenever the partial sums converge. -/
def lepageSeriesIntegral {Ω : Type*} (α ε : ℝ) (E ζ : ℕ → Ω → ℝ) (g : ℕ → Ω → ℂ)
    (f : ℝ → ℂ) (ω : Ω) : ℂ :=
  ⟨(liminf (fun N ↦ ((lepageSeriesPartialSum α ε E ζ g (measurableVersion f) N ω).re : EReal))
      atTop).toReal,
   (liminf (fun N ↦ ((lepageSeriesPartialSum α ε E ζ g (measurableVersion f) N ω).im : EReal))
      atTop).toReal⟩

/-- Unconditional measurability of `ProbabilityTheory.lepageSeriesIntegral` whenever the driving
sequences `E`, `ζ`, and `g` are measurable. -/
theorem measurable_lepageSeriesIntegral {Ω : Type*} [MeasurableSpace Ω] (α ε : ℝ)
    {E ζ : ℕ → Ω → ℝ} {g : ℕ → Ω → ℂ}
    (hE : ∀ n, Measurable (E n)) (hζ : ∀ n, Measurable (ζ n)) (hg : ∀ n, Measurable (g n))
    (f : ℝ → ℂ) :
    Measurable (lepageSeriesIntegral α ε E ζ g f) := by
  have hS : ∀ N, Measurable (lepageSeriesPartialSum α ε E ζ g (measurableVersion f) N) :=
    fun N ↦ measurable_lepageSeriesPartialSum α ε hE hζ hg (measurable_measurableVersion f) N
  have hre : Measurable fun ω ↦ (lepageSeriesIntegral α ε E ζ g f ω).re :=
    (Measurable.liminf fun N ↦
      (Complex.continuous_re.measurable.comp (hS N)).coe_real_ereal).ereal_toReal
  have him : Measurable fun ω ↦ (lepageSeriesIntegral α ε E ζ g f ω).im :=
    (Measurable.liminf fun N ↦
      (Complex.continuous_im.measurable.comp (hS N)).coe_real_ereal).ereal_toReal
  have hmk : lepageSeriesIntegral α ε E ζ g f =
      fun ω ↦ ((lepageSeriesIntegral α ε E ζ g f ω).re : ℂ) +
        ((lepageSeriesIntegral α ε E ζ g f ω).im : ℂ) * Complex.I :=
    funext fun ω ↦ (Complex.re_add_im _).symm
  rw [hmk]
  exact (Complex.continuous_ofReal.measurable.comp hre).add
    ((Complex.continuous_ofReal.measurable.comp him).mul measurable_const)

private lemma lepageSeriesIntegral_eq_of_tendsto_measurableVersion {Ω : Type*} (α ε : ℝ)
    (E ζ : ℕ → Ω → ℝ) (g : ℕ → Ω → ℂ) (f : ℝ → ℂ) {ω : Ω} {L : ℂ}
    (hL : Tendsto (fun N ↦ lepageSeriesPartialSum α ε E ζ g (measurableVersion f) N ω)
      atTop (𝓝 L)) :
    lepageSeriesIntegral α ε E ζ g f ω = L := by
  have hre : Tendsto (fun N ↦ ((lepageSeriesPartialSum α ε E ζ g (measurableVersion f) N ω).re :
      EReal)) atTop (𝓝 (L.re : EReal)) :=
    (continuous_coe_real_ereal.tendsto L.re).comp ((Complex.continuous_re.tendsto L).comp hL)
  have him : Tendsto (fun N ↦ ((lepageSeriesPartialSum α ε E ζ g (measurableVersion f) N ω).im :
      EReal)) atTop (𝓝 (L.im : EReal)) :=
    (continuous_coe_real_ereal.tendsto L.im).comp ((Complex.continuous_im.tendsto L).comp hL)
  apply Complex.ext
  · change (liminf (fun N ↦ ((lepageSeriesPartialSum α ε E ζ g (measurableVersion f) N ω).re :
      EReal)) atTop).toReal = L.re
    rw [hre.liminf_eq, EReal.toReal_coe]
  · change (liminf (fun N ↦ ((lepageSeriesPartialSum α ε E ζ g (measurableVersion f) N ω).im :
      EReal)) atTop).toReal = L.im
    rw [him.liminf_eq, EReal.toReal_coe]

private lemma ae_measurableVersion_comp_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℝ} {ζ : ℕ → Ω → ℝ} (hζ_meas : ∀ n, Measurable (ζ n))
    (hζ_law : ∀ n, HasLaw (ζ n) (logParetoMeasure ε) P)
    {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) :
    ∀ᵐ ω ∂P, ∀ m : ℕ, measurableVersion f (ζ m ω) = f (ζ m ω) := by
  refine ae_all_iff.mpr fun m ↦ ?_
  have hmp : MeasurePreserving (ζ m) P (logParetoMeasure ε) := ⟨hζ_meas m, (hζ_law m).map_eq⟩
  have hae_lp : measurableVersion f =ᵐ[logParetoMeasure ε] f := by
    rw [logParetoMeasure_def]
    exact withDensity_absolutelyContinuous volume _ (measurableVersion_ae_eq hf)
  exact hmp.quasiMeasurePreserving.ae_eq_comp hae_lp

end SeriesDef

/-! ### 3. Almost-Sure Convergence, Characteristic Functional, and Existence -/

section MainTheorems

private lemma logPareto_weight_norm_rpow_eq {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (f : ℝ → ℂ) :
    ∀ᵐ ξ ∂volume,
      logParetoPDF ε ξ * ‖(((logParetoPDF ε ξ) ^ (-1 / α) : ℝ) : ℂ) * f ξ‖ ^ α = ‖f ξ‖ ^ α := by
  have hne0 : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hne0] with ξ hξ
  have hpos : 0 < logParetoPDF ε ξ := logParetoPDF_pos hε hξ
  have hrpow_pos : 0 < (logParetoPDF ε ξ) ^ (-1 / α) := Real.rpow_pos_of_pos hpos _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpow_pos,
    Real.mul_rpow hrpow_pos.le (norm_nonneg (f ξ)), ← Real.rpow_mul hpos.le,
    show (-1 / α) * α = (-1 : ℝ) by field_simp [hα.ne'], Real.rpow_neg_one, ← mul_assoc,
    mul_inv_cancel₀ hpos.ne', one_mul]

private lemma integrable_logPareto_weight_rpow {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {f : ℝ → ℂ} (hf : IsLAlphaIntegrand α f) :
    Integrable (fun ξ : ℝ ↦
      ‖(((logParetoPDF ε ξ) ^ (-1 / α) : ℝ) : ℂ) * measurableVersion f ξ‖ ^ α)
      (logParetoMeasure ε) ∧
    ∫ ξ : ℝ, ‖(((logParetoPDF ε ξ) ^ (-1 / α) : ℝ) : ℂ) * measurableVersion f ξ‖ ^ α
      ∂(logParetoMeasure ε) = ∫ ξ : ℝ, ‖f ξ‖ ^ α := by
  have hae : (fun ξ : ℝ ↦ logParetoPDF ε ξ *
        ‖(((logParetoPDF ε ξ) ^ (-1 / α) : ℝ) : ℂ) * measurableVersion f ξ‖ ^ α) =ᵐ[volume]
      fun ξ : ℝ ↦ ‖f ξ‖ ^ α := by
    filter_upwards [logPareto_weight_norm_rpow_eq hα hε (measurableVersion f),
      measurableVersion_ae_eq hf.aestronglyMeasurable] with ξ h1 h2
    rw [h1, h2]
  have hint_vol : Integrable (fun ξ : ℝ ↦ logParetoPDF ε ξ *
      ‖(((logParetoPDF ε ξ) ^ (-1 / α) : ℝ) : ℂ) * measurableVersion f ξ‖ ^ α) volume :=
    hf.integrable.congr hae.symm
  have hint_lp : Integrable (fun ξ : ℝ ↦
      ‖(((logParetoPDF ε ξ) ^ (-1 / α) : ℝ) : ℂ) * measurableVersion f ξ‖ ^ α)
      (logParetoMeasure ε) := by
    rw [logParetoMeasure_def, integrable_withDensity_iff_integrable_smul₀'
      (measurable_logParetoPDF ε).ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact hint_vol.congr (Eventually.of_forall fun ξ ↦ by
      simp [ENNReal.toReal_ofReal (logParetoPDF_nonneg hε.le ξ), smul_eq_mul])
  exact ⟨hint_lp, by rw [integral_logParetoMeasure_eq hε.le, integral_congr_ae hae]⟩

/-- **Almost-sure convergence of the Gaussian-modulated LePage series**: for $\alpha \in (0, 2)$,
$\varepsilon > 0$, i.i.d.\ $\mathrm{Exp}(1)$ increments `E`, identically distributed log-Pareto
samples `ζ`, i.i.d.\ normalized isotropic complex Gaussians `g` independent of `(E, ζ)`, and any
$L^\alpha(\mathbb{R})$ integrand `f`, the partial sums `ProbabilityTheory.lepageSeriesPartialSum`
converge almost surely to `ProbabilityTheory.lepageSeriesIntegral`. -/
theorem ae_tendsto_lepageSeries {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α ε : ℝ} (hα : α ∈ Ioo 0 2) (hε : 0 < ε)
    {E ζ : ℕ → Ω → ℝ} {g : ℕ → Ω → ℂ}
    (hE_meas : ∀ n, Measurable (E n)) (hζ_meas : ∀ n, Measurable (ζ n))
    (hg_meas : ∀ n, Measurable (g n))
    (hE_ind : iIndepFun E P) (hE_law : ∀ n, HasLaw (E n) (expMeasure 1) P)
    (hζ_law : ∀ n, HasLaw (ζ n) (logParetoMeasure ε) P)
    (hg_ind : iIndepFun g P)
    (hg_law : ∀ n, HasLaw (g n) (complexGaussianMeasure (isotropicGaussianScale α)) P)
    (hEζ_g_ind : IndepFun (fun ω ↦ (fun n ↦ E n ω, fun n ↦ ζ n ω)) (fun ω n ↦ g n ω) P)
    {f : ℝ → ℂ} (hf : IsLAlphaIntegrand α f) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ lepageSeriesPartialSum α ε E ζ g f N ω) atTop
      (𝓝 (lepageSeriesIntegral α ε E ζ g f ω)) := by
  let f' : ℝ → ℂ := measurableVersion f
  let Γ : ℕ → Ω → ℝ := fun m ω ↦ ∑ i ∈ Finset.range m, E i ω
  let ψ_Y : ℝ → ℂ := fun ξ ↦ (((logParetoPDF ε ξ) ^ (-1 / α) : ℝ) : ℂ) * f' ξ
  let Y : ℕ → Ω → ℂ := fun m ω ↦ ψ_Y (ζ m ω)
  have hψ_Y_meas : Measurable ψ_Y :=
    (Complex.continuous_ofReal.measurable.comp ((measurable_logParetoPDF ε).pow_const _)).mul
      (measurable_measurableVersion f)
  have hΓ_meas : ∀ n, Measurable (Γ n) := fun n ↦ Finset.measurable_sum _ fun i _ ↦ hE_meas i
  have hY_meas : ∀ n, Measurable (Y n) := fun n ↦ hψ_Y_meas.comp (hζ_meas n)
  obtain ⟨C₁, _, _, _, hC_pos, hC_ae⟩ := exists_ae_bounds_exp_partial_sum hE_ind hE_law
  have hΓ_ae : ∀ᵐ ω ∂P, ∃ c > 0, ∀ m : ℕ, 1 ≤ m → c * (m : ℝ) ≤ Γ m ω :=
    hC_ae.mono fun ω hω ↦ ⟨C₁ ω, (hC_pos ω).1, fun m hm ↦ (hω m hm).1⟩
  have hY_id : ∀ n, IdentDistrib (Y n) (Y 0) P P := fun n ↦
    ⟨(hY_meas n).aemeasurable, (hY_meas 0).aemeasurable, by
      change P.map (ψ_Y ∘ ζ n) = P.map (ψ_Y ∘ ζ 0)
      rw [← Measure.map_map hψ_Y_meas (hζ_meas n), ← Measure.map_map hψ_Y_meas (hζ_meas 0),
        (hζ_law n).map_eq, (hζ_law 0).map_eq]⟩
  have hY_mom : Integrable (fun ω ↦ ‖Y 0 ω‖ ^ α) P :=
    (hζ_law 0).integrable_fun_comp (integrable_logPareto_weight_rpow hα.1 hε hf).1
  have hg_re : ∀ n, HasLaw (fun ω ↦ (g n ω).re)
      (gaussianReal 0 ((isotropicGaussianScale α) ^ 2)) P := fun n ↦
    (hasLaw_re_complexGaussianMeasure (isotropicGaussianScale α)).comp (hg_law n)
  have hg_im : ∀ n, HasLaw (fun ω ↦ (g n ω).im)
      (gaussianReal 0 ((isotropicGaussianScale α) ^ 2)) P := fun n ↦
    (hasLaw_im_complexGaussianMeasure (isotropicGaussianScale α)).comp (hg_law n)
  have hΦ_meas : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦
      (fun m ↦ ∑ i ∈ Finset.range m, p.1 i, fun m ↦ ψ_Y (p.2 m))) :=
    (measurable_pi_iff.mpr fun m ↦
      Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun m ↦
        hψ_Y_meas.comp ((measurable_pi_apply m).comp measurable_snd))
  have hpair_ind : IndepFun (fun ω ↦ (fun n ↦ Γ n ω, fun n ↦ Y n ω)) (fun ω n ↦ g n ω) P :=
    hEζ_g_ind.comp hΦ_meas measurable_id
  have hconv := ae_tendsto_lepage_gaussian_series hα hΓ_meas hY_meas hg_meas hΓ_ae hY_id hY_mom
    hg_ind hg_re hg_im hpair_ind
  have hae_eq := ae_measurableVersion_comp_eq hζ_meas hζ_law hf.aestronglyMeasurable
  filter_upwards [hconv, hae_eq] with ω ⟨L, hL⟩ heq
  have hL_scaled : Tendsto (fun N ↦ lepageSeriesPartialSum α ε E ζ g f' N ω) atTop
      (𝓝 (((lepageConst α : ℝ) : ℂ) * L)) :=
    (hL.const_mul ((lepageConst α : ℝ) : ℂ)).congr fun N ↦ by
      simp only [lepageSeriesPartialSum_def, Γ, Y, ψ_Y, mul_assoc]
  rw [lepageSeriesIntegral_eq_of_tendsto_measurableVersion α ε E ζ g f hL_scaled]
  refine hL_scaled.congr fun N ↦ ?_
  simp only [lepageSeriesPartialSum_def]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [f']; rw [heq m]

private lemma prod_infinitePi_map_zip {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure α) (μ₂ : Measure β) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    ((Measure.infinitePi (fun _ : ℕ ↦ μ₁)).prod (Measure.infinitePi (fun _ : ℕ ↦ μ₂))).map
      (fun p n ↦ (p.1 n, p.2 n)) = Measure.infinitePi (fun _ : ℕ ↦ μ₁.prod μ₂) := by
  let zip : (ℕ → α) × (ℕ → β) → ℕ → α × β := fun p n ↦ (p.1 n, p.2 n)
  have hzip_meas : Measurable zip :=
    measurable_pi_iff.mpr fun n ↦
      ((measurable_pi_apply n).comp measurable_fst).prodMk
        ((measurable_pi_apply n).comp measurable_snd)
  let _ : IsProbabilityMeasure (((Measure.infinitePi (fun _ : ℕ ↦ μ₁)).prod
      (Measure.infinitePi (fun _ : ℕ ↦ μ₂))).map zip) :=
    (Measure.isProbabilityMeasure_map_iff hzip_meas.aemeasurable).mpr inferInstance
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  have hpi_meas : MeasurableSet ((s : Set ℕ).pi t) :=
    MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
  rw [Measure.map_apply hzip_meas hpi_meas, Measure.prod_apply (hzip_meas hpi_meas)]
  have hinner : ∀ x : ℕ → α, Measure.infinitePi (fun _ : ℕ ↦ μ₂)
      (Prod.mk x ⁻¹' (zip ⁻¹' (s : Set ℕ).pi t)) =
      ∏ i ∈ s, μ₂ (Prod.mk (x i) ⁻¹' t i) := fun x ↦ by
    have hset : Prod.mk x ⁻¹' (zip ⁻¹' (s : Set ℕ).pi t) =
        (s : Set ℕ).pi (fun i ↦ Prod.mk (x i) ⁻¹' t i) := by ext y; simp [zip]
    rw [hset, Measure.infinitePi_pi _ fun i _ ↦ measurable_prodMk_left (ht i)]
  simp_rw [hinner]
  let φ : ℕ → α → ℝ≥0∞ := fun i a ↦ if i ∈ s then μ₂ (Prod.mk a ⁻¹' t i) else 1
  have hφ_meas : ∀ i, Measurable (φ i) := fun i ↦ by
    dsimp only [φ]
    split_ifs with hi
    · exact measurable_measure_prodMk_left (ht i)
    · exact measurable_const
  simp_rw [show ∀ x : ℕ → α, ∏ i ∈ s, μ₂ (Prod.mk (x i) ⁻¹' t i) = ∏ i ∈ s, φ i (x i) from
    fun x ↦ Finset.prod_congr rfl fun i hi ↦ by simp [φ, hi]]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun
    (μ := Measure.infinitePi (fun _ : ℕ ↦ μ₁)) s (fun i (x : ℕ → α) ↦ φ i (x i))
    (iIndepFun_infinitePi hφ_meas) (fun i ↦ (hφ_meas i).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← lintegral_map (hφ_meas i) (measurable_pi_apply i), Measure.infinitePi_map_eval]
  simp only [φ, hi, ↓reduceIte, Measure.prod_apply (ht i)]

private lemma complexGaussianMeasure_map_neg (σ : ℝ≥0) :
    (complexGaussianMeasure σ).map Neg.neg = complexGaussianMeasure σ := by
  let φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hφ : Measurable φ := by fun_prop
  have hcomp : Neg.neg ∘ φ = φ ∘ Prod.map Neg.neg Neg.neg := by
    funext ⟨x, y⟩; simp only [Function.comp_apply, Prod.map_apply, φ]; push_cast; ring
  rw [complexGaussianMeasure_def, Measure.map_map measurable_neg hφ, hcomp,
    ← Measure.map_map hφ (measurable_neg.prodMap measurable_neg),
    ← Measure.map_prod_map _ _ measurable_neg measurable_neg,
    show (gaussianReal 0 (σ ^ 2)).map Neg.neg = gaussianReal 0 (σ ^ 2) by
      simpa using gaussianReal_map_neg (μ := 0) (v := σ ^ 2)]

private lemma integrable_abs_mul_re_rpow_complexGaussian {α : ℝ} (hα : 0 < α) (z : ℂ) :
    Integrable (fun g : ℂ ↦ |(z * g).re| ^ α)
      (complexGaussianMeasure (isotropicGaussianScale α)) :=
  (hasLaw_mul_re_complexGaussianMeasure (isotropicGaussianScale α) z).integrable_fun_comp
    (integrable_abs_rpow_gaussianReal hα _)

private lemma lepageWeight_symm_and_moment {α ε : ℝ} (hα : α ∈ Ioo 0 2) (hε : 0 < ε)
    {f : ℝ → ℂ} (hf : IsLAlphaIntegrand α f) :
    let ψ : ℝ × ℂ → ℝ := fun p ↦
      lepageConst α * ((((logParetoPDF ε p.1) ^ (-1 / α) : ℝ) : ℂ) *
        measurableVersion f p.1 * p.2).re
    let ν_W : Measure ℝ :=
      ((logParetoMeasure ε).prod (complexGaussianMeasure (isotropicGaussianScale α))).map ψ
    ν_W.map Neg.neg = ν_W ∧
    Integrable (fun w : ℝ ↦ |w| ^ α) ν_W ∧
    ∫ w : ℝ, |w| ^ α ∂ν_W = (lepageConst α) ^ α * ∫ ξ : ℝ, ‖f ξ‖ ^ α := by
  let _ : IsProbabilityMeasure (logParetoMeasure ε) := isProbabilityMeasure_logParetoMeasure hε
  let μ_ζ := logParetoMeasure ε
  let μ_g := complexGaussianMeasure (isotropicGaussianScale α)
  let c : ℝ → ℂ := fun ξ ↦ (((logParetoPDF ε ξ) ^ (-1 / α) : ℝ) : ℂ) * measurableVersion f ξ
  let ψ : ℝ × ℂ → ℝ := fun p ↦ lepageConst α * (c p.1 * p.2).re
  let ν_W : Measure ℝ := (μ_ζ.prod μ_g).map ψ
  have hc_meas : Measurable c :=
    (Complex.continuous_ofReal.measurable.comp ((measurable_logParetoPDF ε).pow_const _)).mul
      (measurable_measurableVersion f)
  have hψ_meas : Measurable ψ :=
    measurable_const.mul (Complex.continuous_re.measurable.comp
      ((hc_meas.comp measurable_fst).mul measurable_snd))
  have hψ_abs_pow : Measurable fun p : ℝ × ℂ ↦ |ψ p| ^ α :=
    (continuous_abs.measurable.comp hψ_meas).pow_const α
  have hsym : ν_W.map Neg.neg = ν_W := by
    have hcomp : Neg.neg ∘ ψ = ψ ∘ Prod.map id Neg.neg := by
      funext ⟨ξ, z⟩
      simp only [Function.comp_apply, Prod.map_apply, id_eq, ψ, mul_neg, Complex.neg_re]
    dsimp only [ν_W]
    rw [Measure.map_map measurable_neg hψ_meas, hcomp,
      ← Measure.map_map hψ_meas (measurable_id.prodMap measurable_neg),
      ← Measure.map_prod_map _ _ measurable_id measurable_neg, Measure.map_id,
      complexGaussianMeasure_map_neg]
  have ha_pos : 0 < lepageConst α := lepageConst_pos hα
  have hpow_eq : ∀ p : ℝ × ℂ, |ψ p| ^ α = (lepageConst α) ^ α * |(c p.1 * p.2).re| ^ α :=
    fun p ↦ by
      dsimp only [ψ]; rw [abs_mul, abs_of_pos ha_pos, Real.mul_rpow ha_pos.le (abs_nonneg _)]
  have hinner_int : ∀ ξ : ℝ, ∫ z : ℂ, |ψ (ξ, z)| ^ α ∂μ_g = (lepageConst α) ^ α * ‖c ξ‖ ^ α :=
    fun ξ ↦ by
      simp_rw [hpow_eq]
      rw [integral_const_mul, integral_abs_mul_re_rpow_complexGaussian hα.1 (c ξ)]
  have hprod_int : Integrable (fun p : ℝ × ℂ ↦ |ψ p| ^ α) (μ_ζ.prod μ_g) := by
    refine ⟨hψ_abs_pow.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun p ↦ Real.rpow_nonneg (abs_nonneg _) _),
      lintegral_prod _ hψ_abs_pow.ennreal_ofReal.aemeasurable]
    have hinner : ∀ ξ : ℝ, ∫⁻ z, ENNReal.ofReal (|ψ (ξ, z)| ^ α) ∂μ_g =
        ENNReal.ofReal ((lepageConst α) ^ α * ‖c ξ‖ ^ α) := fun ξ ↦ by
      have hint_z : Integrable (fun z : ℂ ↦ |ψ (ξ, z)| ^ α) μ_g := by
        simpa only [hpow_eq] using
          (integrable_abs_mul_re_rpow_complexGaussian hα.1 (c ξ)).const_mul ((lepageConst α) ^ α)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_z
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _), hinner_int ξ]
    simp_rw [hinner]
    have hint_c := ((integrable_logPareto_weight_rpow hα.1 hε hf).1).const_mul ((lepageConst α) ^ α)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_c
      (Eventually.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg ha_pos.le _)
        (Real.rpow_nonneg (norm_nonneg _) _))]
    exact ENNReal.ofReal_lt_top
  have hmom : Integrable (fun w : ℝ ↦ |w| ^ α) ν_W :=
    (integrable_map_measure (continuous_abs.rpow_const fun _ ↦ Or.inr hα.1.le).aestronglyMeasurable
      hψ_meas.aemeasurable).mpr hprod_int
  have hmom_val : ∫ w : ℝ, |w| ^ α ∂ν_W = (lepageConst α) ^ α * ∫ ξ : ℝ, ‖f ξ‖ ^ α := by
    rw [integral_map hψ_meas.aemeasurable
      (continuous_abs.rpow_const fun _ ↦ Or.inr hα.1.le).aestronglyMeasurable,
      integral_prod _ hprod_int]
    simp_rw [hinner_int]
    rw [integral_const_mul, (integrable_logPareto_weight_rpow hα.1 hε hf).2]
  exact ⟨hsym, hmom, hmom_val⟩

private lemma lepageSeries_charFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α ε : ℝ} (hα : α ∈ Ioo 0 2) (hε : 0 < ε)
    {E ζ : ℕ → Ω → ℝ} {g : ℕ → Ω → ℂ}
    (hE_meas : ∀ n, Measurable (E n)) (hζ_meas : ∀ n, Measurable (ζ n))
    (hg_meas : ∀ n, Measurable (g n))
    (hE_ind : iIndepFun E P) (hE_law : ∀ n, HasLaw (E n) (expMeasure 1) P)
    (hζ_ind : iIndepFun ζ P) (hζ_law : ∀ n, HasLaw (ζ n) (logParetoMeasure ε) P)
    (hg_ind : iIndepFun g P)
    (hg_law : ∀ n, HasLaw (g n) (complexGaussianMeasure (isotropicGaussianScale α)) P)
    (hE_ζg_ind : IndepFun (fun ω n ↦ E n ω) (fun ω ↦ (fun n ↦ ζ n ω, fun n ↦ g n ω)) P)
    (hζ_g_ind : IndepFun (fun ω n ↦ ζ n ω) (fun ω n ↦ g n ω) P)
    {f : ℝ → ℂ} (hf : IsLAlphaIntegrand α f) :
    ∫ ω, Complex.exp (Complex.I * ((lepageSeriesIntegral α ε E ζ g f ω).re : ℂ)) ∂P =
      ((Real.exp (- ∫ ξ : ℝ, ‖f ξ‖ ^ α) : ℝ) : ℂ) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (logParetoMeasure ε) := isProbabilityMeasure_logParetoMeasure hε
  let f' : ℝ → ℂ := measurableVersion f
  let μ_ζ := logParetoMeasure ε
  let μ_g := complexGaussianMeasure (isotropicGaussianScale α)
  let c : ℝ → ℂ := fun ξ ↦ (((logParetoPDF ε ξ) ^ (-1 / α) : ℝ) : ℂ) * f' ξ
  let ψ : ℝ × ℂ → ℝ := fun p ↦ lepageConst α * (c p.1 * p.2).re
  let W : ℕ → Ω → ℝ := fun m ω ↦ ψ (ζ m ω, g m ω)
  let ν_W : Measure ℝ := (μ_ζ.prod μ_g).map ψ
  have hc_meas : Measurable c :=
    (Complex.continuous_ofReal.measurable.comp ((measurable_logParetoPDF ε).pow_const _)).mul
      (measurable_measurableVersion f)
  have hψ_meas : Measurable ψ :=
    measurable_const.mul (Complex.continuous_re.measurable.comp
      ((hc_meas.comp measurable_fst).mul measurable_snd))
  have hW_seq_meas : Measurable (fun ω n ↦ W n ω) :=
    measurable_pi_iff.mpr fun n ↦ hψ_meas.comp ((hζ_meas n).prodMk (hg_meas n))
  let _ : IsProbabilityMeasure ν_W :=
    (Measure.isProbabilityMeasure_map_iff hψ_meas.aemeasurable).mpr inferInstance
  have hE_seq_law : P.map (fun ω n ↦ E n ω) = Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1) := by
    rw [hE_ind.map_fun_eq_infinitePi_map hE_meas]; simp_rw [(hE_law _).map_eq]
  have hζ_seq_law : P.map (fun ω n ↦ ζ n ω) = Measure.infinitePi (fun _ : ℕ ↦ μ_ζ) := by
    rw [hζ_ind.map_fun_eq_infinitePi_map hζ_meas]; simp_rw [(hζ_law _).map_eq]; rfl
  have hg_seq_law : P.map (fun ω n ↦ g n ω) = Measure.infinitePi (fun _ : ℕ ↦ μ_g) := by
    rw [hg_ind.map_fun_eq_infinitePi_map hg_meas]; simp_rw [(hg_law _).map_eq]; rfl
  have hW_seq_law : P.map (fun ω n ↦ W n ω) = Measure.infinitePi (fun _ : ℕ ↦ ν_W) := by
    have hpair : P.map (fun ω ↦ (fun n ↦ ζ n ω, fun n ↦ g n ω)) =
        (Measure.infinitePi (fun _ : ℕ ↦ μ_ζ)).prod (Measure.infinitePi (fun _ : ℕ ↦ μ_g)) := by
      rw [hζ_g_ind.map_prod_eq_prod_map_map (measurable_pi_iff.mpr hζ_meas).aemeasurable
        (measurable_pi_iff.mpr hg_meas).aemeasurable, hζ_seq_law, hg_seq_law]
    have hcomp : (fun ω n ↦ W n ω) =
        (fun q : ℕ → ℝ × ℂ ↦ fun n ↦ ψ (q n)) ∘
          ((fun p : (ℕ → ℝ) × (ℕ → ℂ) ↦ fun n ↦ (p.1 n, p.2 n)) ∘
            fun ω ↦ (fun n ↦ ζ n ω, fun n ↦ g n ω)) := rfl
    have hzip_m : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℂ) ↦ fun n ↦ (p.1 n, p.2 n)) :=
      measurable_pi_iff.mpr fun n ↦
        ((measurable_pi_apply n).comp measurable_fst).prodMk
          ((measurable_pi_apply n).comp measurable_snd)
    have hmap_ψ_m : Measurable (fun q : ℕ → ℝ × ℂ ↦ fun n ↦ ψ (q n)) :=
      measurable_pi_iff.mpr fun n ↦ hψ_meas.comp (measurable_pi_apply n)
    rw [hcomp, ← Measure.map_map hmap_ψ_m
      (hzip_m.comp ((measurable_pi_iff.mpr hζ_meas).prodMk (measurable_pi_iff.mpr hg_meas))),
      ← Measure.map_map hzip_m
      ((measurable_pi_iff.mpr hζ_meas).prodMk (measurable_pi_iff.mpr hg_meas)),
      hpair, prod_infinitePi_map_zip μ_ζ μ_g,
      Measure.infinitePi_map_pi (fun _ : ℕ ↦ μ_ζ.prod μ_g) (fun _ ↦ hψ_meas)]
  have hEW_ind : IndepFun (fun ω n ↦ E n ω) (fun ω n ↦ W n ω) P :=
    hE_ζg_ind.comp measurable_id
      (measurable_pi_iff.mpr fun n ↦ hψ_meas.comp
        (((measurable_pi_apply n).comp measurable_fst).prodMk
          ((measurable_pi_apply n).comp measurable_snd)))
  have hEW_law : P.map (fun ω ↦ (fun n ↦ E n ω, fun n ↦ W n ω)) =
      (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).prod
        (Measure.infinitePi (fun _ : ℕ ↦ ν_W)) := by
    rw [hEW_ind.map_prod_eq_prod_map_map (measurable_pi_iff.mpr hE_meas).aemeasurable
      hW_seq_meas.aemeasurable, hE_seq_law, hW_seq_law]
  obtain ⟨hsym, hmom, hmom_val⟩ := lepageWeight_symm_and_moment hα hε hf
  have hEζ_g_ind : IndepFun (fun ω ↦ (fun n ↦ E n ω, fun n ↦ ζ n ω)) (fun ω n ↦ g n ω) P :=
    indepFun_pair_left_of_indepFun (measurable_pi_iff.mpr hE_meas)
      (measurable_pi_iff.mpr hζ_meas) (measurable_pi_iff.mpr hg_meas) hE_ζg_ind hζ_g_ind
  have hae_conv := ae_tendsto_lepageSeries hα hε hE_meas hζ_meas hg_meas hE_ind hE_law hζ_law
    hg_ind hg_law hEζ_g_ind hf
  have hae_eq := ae_measurableVersion_comp_eq hζ_meas hζ_law hf.aestronglyMeasurable
  have hdom : Tendsto (fun N : ℕ ↦
      ∫ ω, Complex.exp (Complex.I *
        ((lepageSeriesPartialSum α ε E ζ g f' N ω).re : ℂ)) ∂P)
      atTop (𝓝 (∫ ω, Complex.exp (Complex.I *
        ((lepageSeriesIntegral α ε E ζ g f ω).re : ℂ)) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (Complex.continuous_re.measurable.comp
          (measurable_lepageSeriesPartialSum α ε hE_meas hζ_meas hg_meas
            (measurable_measurableVersion f) N))))).aestronglyMeasurable)
      (integrable_const 1)
      (fun N ↦ Eventually.of_forall fun ω ↦ by
        rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I])
      (by
        filter_upwards [hae_conv, hae_eq] with ω hω heq
        have hω' : Tendsto (fun N ↦ lepageSeriesPartialSum α ε E ζ g f' N ω) atTop
            (𝓝 (lepageSeriesIntegral α ε E ζ g f ω)) :=
          hω.congr fun N ↦ by
            simp only [lepageSeriesPartialSum_def]
            congr 1; exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [f']; rw [← heq m]
        exact (Complex.continuous_exp.tendsto _).comp
          (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp
            ((Complex.continuous_re.tendsto _).comp hω'))))
  have hchar_eq : ∀ N : ℕ,
      ∫ ω, Complex.exp (Complex.I * ((lepageSeriesPartialSum α ε E ζ g f' N ω).re : ℂ)) ∂P =
        ∫ p : (ℕ → ℝ) × (ℕ → ℝ), Complex.exp (Complex.I * (∑ m ∈ Finset.range N,
          (∑ i ∈ Finset.range (m + 1), p.1 i) ^ (-1 / α) * p.2 m : ℝ))
        ∂((Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).prod
          (Measure.infinitePi (fun _ : ℕ ↦ ν_W))) := fun N ↦ by
    rw [← hEW_law, integral_map
      ((measurable_pi_iff.mpr hE_meas).prodMk hW_seq_meas).aemeasurable (by fun_prop)]
    congr 1 with ω
    congr 2
    rw [Complex.ofReal_inj]
    simp only [lepageSeriesPartialSum_def, Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [W, ψ, c]
    rw [mul_assoc (((∑ i ∈ Finset.range (m + 1), E i ω) ^ (-1 / α) : ℝ) : ℂ),
      mul_assoc (((∑ i ∈ Finset.range (m + 1), E i ω) ^ (-1 / α) : ℝ) : ℂ),
      Complex.re_ofReal_mul, mul_left_comm]
  have hlim := tendsto_lepage_partialSum_charFun hα hsym hmom
  have hexp_eq : -(∫ w, |w| ^ α ∂ν_W) *
      (α * ∫ x in Ioi (0 : ℝ), (1 - Real.cos x) * x ^ (-(α + 1))) = - ∫ ξ : ℝ, ‖f ξ‖ ^ α := by
    rw [hmom_val, ← lepageIntegralDenom_def]
    calc -((lepageConst α) ^ α * ∫ ξ : ℝ, ‖f ξ‖ ^ α) * lepageIntegralDenom α
        = -(((lepageConst α) ^ α * lepageIntegralDenom α) * ∫ ξ : ℝ, ‖f ξ‖ ^ α) := by ring
      _ = - ∫ ξ : ℝ, ‖f ξ‖ ^ α := by rw [lepageConst_rpow_mul_denom hα, one_mul]
  rw [hexp_eq] at hlim
  exact tendsto_nhds_unique hdom (hlim.congr fun N ↦ (hchar_eq N).symm)

/-- **LePage series realization of complex isotropic $\alpha$-stable integrals**: for
$\alpha \in (0, 2)$ and $\varepsilon > 0$, given mutually independent i.i.d.\ sequences `E`
($\mathrm{Exp}(1)$), `ζ` ($\nu_\varepsilon$), and `g` ($\gamma_{\sigma_\alpha}$) on a probability
space `(Ω, P)`, `ProbabilityTheory.lepageSeriesIntegral α ε E ζ g` satisfies
`ProbabilityTheory.IsComplexIsotropicStableIntegral P α`. -/
theorem isComplexIsotropicStableIntegral_lepageSeries {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α ε : ℝ} (hα : α ∈ Ioo 0 2) (hε : 0 < ε)
    {E ζ : ℕ → Ω → ℝ} {g : ℕ → Ω → ℂ}
    (hE_meas : ∀ n, Measurable (E n)) (hζ_meas : ∀ n, Measurable (ζ n))
    (hg_meas : ∀ n, Measurable (g n))
    (hE_ind : iIndepFun E P) (hE_law : ∀ n, HasLaw (E n) (expMeasure 1) P)
    (hζ_ind : iIndepFun ζ P) (hζ_law : ∀ n, HasLaw (ζ n) (logParetoMeasure ε) P)
    (hg_ind : iIndepFun g P)
    (hg_law : ∀ n, HasLaw (g n) (complexGaussianMeasure (isotropicGaussianScale α)) P)
    (hE_ζg_ind : IndepFun (fun ω n ↦ E n ω) (fun ω ↦ (fun n ↦ ζ n ω, fun n ↦ g n ω)) P)
    (hζ_g_ind : IndepFun (fun ω n ↦ ζ n ω) (fun ω n ↦ g n ω) P) :
    IsComplexIsotropicStableIntegral P α (lepageSeriesIntegral α ε E ζ g) := by
  have hEζ_g_ind : IndepFun (fun ω ↦ (fun n ↦ E n ω, fun n ↦ ζ n ω)) (fun ω n ↦ g n ω) P :=
    indepFun_pair_left_of_indepFun (measurable_pi_iff.mpr hE_meas)
      (measurable_pi_iff.mpr hζ_meas) (measurable_pi_iff.mpr hg_meas) hE_ζg_ind hζ_g_ind
  refine ⟨inferInstance, fun f hf ↦
    ⟨measurable_lepageSeriesIntegral α ε hE_meas hζ_meas hg_meas f,
      lepageSeries_charFun hα hε hE_meas hζ_meas hg_meas hE_ind hE_law hζ_ind hζ_law hg_ind hg_law
        hE_ζg_ind hζ_g_ind hf⟩,
    fun a b f₁ f₂ hf₁ hf₂ ↦ ?_⟩
  have hlin_int : IsLAlphaIntegrand α (fun ξ ↦ a * f₁ ξ + b * f₂ ξ) :=
    isLAlphaIntegrand_add hα.1 (isLAlphaIntegrand_const_mul hα.1 a hf₁)
      (isLAlphaIntegrand_const_mul hα.1 b hf₂)
  have h1 := ae_tendsto_lepageSeries hα hε hE_meas hζ_meas hg_meas hE_ind hE_law hζ_law hg_ind
    hg_law hEζ_g_ind hf₁
  have h2 := ae_tendsto_lepageSeries hα hε hE_meas hζ_meas hg_meas hE_ind hE_law hζ_law hg_ind
    hg_law hEζ_g_ind hf₂
  have h12 := ae_tendsto_lepageSeries hα hε hE_meas hζ_meas hg_meas hE_ind hE_law hζ_law hg_ind
    hg_law hEζ_g_ind hlin_int
  filter_upwards [h1, h2, h12] with ω hω1 hω2 hω12
  have hcomb : Tendsto (fun N ↦ lepageSeriesPartialSum α ε E ζ g (fun ξ ↦ a * f₁ ξ + b * f₂ ξ) N ω)
      atTop (𝓝 (a * lepageSeriesIntegral α ε E ζ g f₁ ω +
        b * lepageSeriesIntegral α ε E ζ g f₂ ω)) := by
    refine ((hω1.const_mul a).add (hω2.const_mul b)).congr fun N ↦ ?_
    rw [lepageSeriesPartialSum_add, lepageSeriesPartialSum_const_mul,
      lepageSeriesPartialSum_const_mul]
  exact tendsto_nhds_unique hω12 hcomb

/-- The canonical LePage series on `ProbabilityTheory.lepageMeasure α ε` realizes a complex
isotropic $\alpha$-stable stochastic integral for every $\alpha \in (0, 2)$ and
$\varepsilon > 0$. -/
theorem isComplexIsotropicStableIntegral_lepageMeasure {α ε : ℝ} (hα : α ∈ Ioo 0 2) (hε : 0 < ε) :
    IsComplexIsotropicStableIntegral (lepageMeasure α ε) α
      (lepageSeriesIntegral α ε lepageExp lepageSample lepageGauss) := by
  let _ : IsProbabilityMeasure (lepageMeasure α ε) := isProbabilityMeasure_lepageMeasure α hε
  exact isComplexIsotropicStableIntegral_lepageSeries hα hε measurable_lepageExp
    measurable_lepageSample measurable_lepageGauss (iIndepFun_lepageExp α hε)
    (hasLaw_lepageExp α hε) (iIndepFun_lepageSample α hε) (hasLaw_lepageSample α hε)
    (iIndepFun_lepageGauss α hε) (hasLaw_lepageGauss α hε)
    (indepFun_lepageExp_sample_gauss α hε) (indepFun_lepageSample_gauss α hε)

/-- **Existence of complex isotropic $\alpha$-stable stochastic integrals**: for every
$\alpha \in (0, 2)$, there exists a probability space supporting a complex rotationally invariant
$\alpha$-stable stochastic integral on $L^\alpha(\mathbb{R})$. -/
theorem exists_complexIsotropicStableIntegral {α : ℝ} (hα : α ∈ Ioo 0 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (I : (ℝ → ℂ) → Ω → ℂ),
      IsComplexIsotropicStableIntegral P α I :=
  ⟨(ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℂ), inferInstance, lepageMeasure α 1,
    lepageSeriesIntegral α 1 lepageExp lepageSample lepageGauss,
    isComplexIsotropicStableIntegral_lepageMeasure hα one_pos⟩

/-- **LePage series distributional equivalence**: for every $\alpha \in (0, 2)$, any complex
isotropic $\alpha$-stable stochastic integral `I₁` and any LePage series realization have
identical joint distributions on every family of $L^\alpha(\mathbb{R})$ integrands. -/
theorem lepageSeries_map_countable_eq {Ω₁ Ω₂ ι : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {α ε : ℝ} (hα : α ∈ Ioo 0 2) (hε : 0 < ε) {I₁ : (ℝ → ℂ) → Ω₁ → ℂ}
    (hI₁ : IsComplexIsotropicStableIntegral P₁ α I₁)
    {E ζ : ℕ → Ω₂ → ℝ} {g : ℕ → Ω₂ → ℂ}
    (hE_meas : ∀ n, Measurable (E n)) (hζ_meas : ∀ n, Measurable (ζ n))
    (hg_meas : ∀ n, Measurable (g n))
    (hE_ind : iIndepFun E P₂) (hE_law : ∀ n, HasLaw (E n) (expMeasure 1) P₂)
    (hζ_ind : iIndepFun ζ P₂) (hζ_law : ∀ n, HasLaw (ζ n) (logParetoMeasure ε) P₂)
    (hg_ind : iIndepFun g P₂)
    (hg_law : ∀ n, HasLaw (g n) (complexGaussianMeasure (isotropicGaussianScale α)) P₂)
    (hE_ζg_ind : IndepFun (fun ω n ↦ E n ω) (fun ω ↦ (fun n ↦ ζ n ω, fun n ↦ g n ω)) P₂)
    (hζ_g_ind : IndepFun (fun ω n ↦ ζ n ω) (fun ω n ↦ g n ω) P₂)
    {f : ι → ℝ → ℂ} (hf : ∀ i, IsLAlphaIntegrand α (f i)) :
    P₁.map (fun ω i ↦ I₁ (f i) ω) =
      P₂.map (fun ω i ↦ lepageSeriesIntegral α ε E ζ g (f i) ω) :=
  hI₁.map_countable_eq
    (isComplexIsotropicStableIntegral_lepageSeries hα hε hE_meas hζ_meas hg_meas hE_ind hE_law
      hζ_ind hζ_law hg_ind hg_law hE_ζg_ind hζ_g_ind)
    ⟨hα.1, hα.2.le⟩ hf

end MainTheorems

end ProbabilityTheory
