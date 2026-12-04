module

public import PaperLib.Statistics.Bayesian.CredibleConfidence
public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.MapComap
public import TauCeti.Probability.Distributions.InverseGamma.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Immersion Posteriors, Evaluation Quantile Credible Sets, and Normal--Inverse-Gamma Cell Conjugacy

Pushforward immersion posteriors on general measurable spaces and product spaces, real-valued
evaluation laws and generalized-inverse quantile credible sets bridged to `IsCredibleSet`, and
exact Gaussian--Inverse-Gamma cell conjugacy with empty-cell stability and marginal maximum
likelihood variance optimality.

## Main declarations

* Pushforwards & sieve support: `ProbabilityTheory.immersionPosterior`, `immersionPosterior_id`,
  `immersionPosterior_comp`, `isProbabilityMeasure_immersionPosterior`,
  `immersionPosterior_eq_self_of_ae_eq`, `immersionPosterior_compl_eq_zero_of_mapsTo`,
  `immersionPosterior_eq_one_of_mapsTo`, `immersionPosterior_pi_eq_one_of_mapsTo`,
  `ProbabilityTheory.map_pi_gaussianReal_linearComb`.
* Evaluation laws, quantiles & credible sets: `ProbabilityTheory.evalLaw`, `evalQuantile`,
  `evalLaw_immersionPosterior`, `evalQuantile_le_iff`, `lt_evalQuantile_iff`,
  `evalLaw_Iic_quantile_ge`, `le_evalQuantile_iff_of_continuous_strictMonoOn`,
  `one_sub_le_evalLaw_Icc_quantile`, `evalLaw_Icc_quantile_eq_of_continuous_cdf`,
  `evalQuantile_Iic_isCredibleSet`, `evalQuantile_Icc_isCredibleSet`.
* Normal--Inverse-Gamma cell conjugacy & MMLE: `ProbabilityTheory.normalCellConjMean`,
  `normalCellConjVar`, `normalCellRSS`, `normalCellMarginalConst`,
  `normalInvGammaCellMarginalConst`, `gaussianPDFReal_mul_prod_gaussianPDFReal`,
  `integral_gaussianPDFReal_mul_prod_gaussianPDFReal`, `gibbsPosterior_gaussianReal_sumSq_eq`,
  `inverseGammaPDFReal_mul_prod_normalCellMarginalConst`,
  `weightedPosterior_inverseGamma_gaussian`, `mmle_sigmaSq_unique_max`,
  `prod_normalCellMarginalConst_strictMax`.
* Witnesses: `ProbabilityTheory.exists_immersionPosterior_quantile_witness`,
  `ProbabilityTheory.exists_normalCellConjugacy_witness`.
-/

public section

namespace ProbabilityTheory

open Filter MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Immersion posterior pushforward and sieve-range support -/

section ImmersionPushforward

variable {Θ M : Type*} [MeasurableSpace Θ] [MeasurableSpace M]

/-- The immersion posterior pushforward $\iota_\# \Pi_{\mathrm{post}}$ of a posterior measure
$\Pi_{\mathrm{post}}$ on $\Theta$ along an immersion map $\iota \colon \Theta \to M$. -/
noncomputable def immersionPosterior (ι : Θ → M) (πpost : Measure Θ) : Measure M :=
  πpost.map ι

/-- Unfolding equation for `ProbabilityTheory.immersionPosterior`. -/
theorem immersionPosterior_def (ι : Θ → M) (πpost : Measure Θ) :
    immersionPosterior ι πpost = πpost.map ι := by rfl

/-- Evaluation of `ProbabilityTheory.immersionPosterior` on a measurable set $A \subseteq M$ when
$\iota$ is $\Pi_{\mathrm{post}}$-almost-everywhere measurable. -/
@[simp, grind =]
theorem immersionPosterior_apply {ι : Θ → M} {πpost : Measure Θ}
    (hι : AEMeasurable ι πpost) {A : Set M} (hA : MeasurableSet A) :
    immersionPosterior ι πpost A = πpost (ι ⁻¹' A) := by
  rw [immersionPosterior_def, Measure.map_apply_of_aemeasurable hι hA]

/-- Real-valued evaluation of `ProbabilityTheory.immersionPosterior` on a measurable set
$A \subseteq M$. -/
theorem immersionPosterior_real_apply {ι : Θ → M} {πpost : Measure Θ}
    (hι : AEMeasurable ι πpost) {A : Set M} (hA : MeasurableSet A) :
    (immersionPosterior ι πpost).real A = πpost.real (ι ⁻¹' A) := by
  rw [Measure.real, immersionPosterior_apply hι hA]; rfl

/-- Pushing forward along the identity map leaves a posterior measure unchanged. -/
@[simp, grind =]
theorem immersionPosterior_id (πpost : Measure Θ) : immersionPosterior id πpost = πpost := by
  rw [immersionPosterior_def, Measure.map_id]

/-- Functoriality of `ProbabilityTheory.immersionPosterior` under composition of maps. -/
theorem immersionPosterior_comp {M₂ : Type*} [MeasurableSpace M₂]
    {f : Θ → M} {g : M → M₂} {πpost : Measure Θ}
    (hg : AEMeasurable g (immersionPosterior f πpost)) (hf : AEMeasurable f πpost) :
    immersionPosterior (g ∘ f) πpost = immersionPosterior g (immersionPosterior f πpost) := by
  rw [immersionPosterior_def, immersionPosterior_def, immersionPosterior_def]
  exact (hg.map_map_of_aemeasurable hf).symm

/-- Pushing forward a probability posterior along an almost-everywhere measurable immersion yields
a probability measure. -/
theorem isProbabilityMeasure_immersionPosterior {ι : Θ → M} {πpost : Measure Θ}
    [IsProbabilityMeasure πpost] (hι : AEMeasurable ι πpost) :
    IsProbabilityMeasure (immersionPosterior ι πpost) := by
  rw [immersionPosterior_def]
  exact (Measure.isProbabilityMeasure_map_iff hι).mpr inferInstance

/-- Pushing forward a finite posterior along an almost-everywhere measurable immersion yields a
finite measure. -/
theorem isFiniteMeasure_immersionPosterior {ι : Θ → M} {πpost : Measure Θ}
    [IsFiniteMeasure πpost] (_hι : AEMeasurable ι πpost) :
    IsFiniteMeasure (immersionPosterior ι πpost) := by
  rw [immersionPosterior_def]
  exact Measure.isFiniteMeasure_map πpost ι

/-- Almost-everywhere equal immersions induce identical pushforward posteriors. -/
theorem immersionPosterior_congr {ι₁ ι₂ : Θ → M} {πpost : Measure Θ}
    (h : ι₁ =ᵐ[πpost] ι₂) : immersionPosterior ι₁ πpost = immersionPosterior ι₂ πpost := by
  rw [immersionPosterior_def, immersionPosterior_def, Measure.map_congr h]

/-- If $\iota = \mathrm{id}$ almost everywhere under $\Pi_{\mathrm{post}}$, the immersion posterior
equals $\Pi_{\mathrm{post}}$. -/
theorem immersionPosterior_eq_self_of_ae_eq {ι : Θ → Θ} {πpost : Measure Θ}
    (hι : ι =ᵐ[πpost] id) : immersionPosterior ι πpost = πpost := by
  rw [immersionPosterior_congr hι, immersionPosterior_id]

/-- Sieve-range null complement theorem: if $\Pi_{\mathrm{post}}(S^c) = 0$ and $\iota$ maps $S$
into a measurable set $T \subseteq M$, then $(\iota_\# \Pi_{\mathrm{post}})(T^c) = 0$. -/
theorem immersionPosterior_compl_eq_zero_of_mapsTo {ι : Θ → M} {πpost : Measure Θ}
    (hι : AEMeasurable ι πpost) {S : Set Θ} {T : Set M} (hT : MeasurableSet T)
    (hS : πpost Sᶜ = 0) (hmap : Set.MapsTo ι S T) :
    (immersionPosterior ι πpost) Tᶜ = 0 := by
  rw [immersionPosterior_apply hι hT.compl]
  exact measure_mono_null (t := Sᶜ) (fun _ hθ hmem ↦ hθ (hmap hmem)) hS

/-- Sieve-range support theorem: if $\Pi_{\mathrm{post}}$ is a probability measure supported on $S$
($\Pi_{\mathrm{post}}(S^c) = 0$) and $\iota$ maps $S$ into measurable $T \subseteq M$, then
$\iota_\# \Pi_{\mathrm{post}}$ assigns mass $0$ to $T^c$ and real mass $1$ to $T$. -/
theorem immersionPosterior_eq_one_of_mapsTo {ι : Θ → M} {πpost : Measure Θ}
    [IsProbabilityMeasure πpost] (hι : AEMeasurable ι πpost) {S : Set Θ} {T : Set M}
    (hT : MeasurableSet T) (hS : πpost Sᶜ = 0) (hmap : Set.MapsTo ι S T) :
    (immersionPosterior ι πpost) Tᶜ = 0 ∧ (immersionPosterior ι πpost).real T = 1 := by
  have hcomp : (immersionPosterior ι πpost) Tᶜ = 0 :=
    immersionPosterior_compl_eq_zero_of_mapsTo hι hT hS hmap
  have hprob : IsProbabilityMeasure (immersionPosterior ι πpost) :=
    isProbabilityMeasure_immersionPosterior hι
  have hreal_comp : (immersionPosterior ι πpost).real Tᶜ = 0 := by
    rw [Measure.real, hcomp, ENNReal.toReal_zero]
  refine ⟨hcomp, ?_⟩
  linarith [probReal_add_probReal_compl (μ := immersionPosterior ι πpost) hT, hreal_comp]

/-- Real-mass version of the sieve-range support theorem: if $\Pi_{\mathrm{post}, \mathbb{R}}(S) =
1$ for measurable $S$ and $\iota(S) \subseteq T$ for measurable $T$, then $\iota_\#
\Pi_{\mathrm{post}}$ assigns mass $0$ to $T^c$ and real mass $1$ to $T$. -/
theorem immersionPosterior_eq_one_of_mapsTo_of_real_eq_one {ι : Θ → M} {πpost : Measure Θ}
    [IsProbabilityMeasure πpost] (hι : AEMeasurable ι πpost) {S : Set Θ} {T : Set M}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hπ : πpost.real S = 1)
    (hmap : Set.MapsTo ι S T) :
    (immersionPosterior ι πpost) Tᶜ = 0 ∧ (immersionPosterior ι πpost).real T = 1 := by
  have hreal_comp : πpost.real Sᶜ = 0 := by
    linarith [probReal_add_probReal_compl (μ := πpost) hS, hπ]
  have hcomp : πpost Sᶜ = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top πpost Sᶜ)).mp hreal_comp
  exact immersionPosterior_eq_one_of_mapsTo hι hT hcomp hmap

end ImmersionPushforward

section ProductImmersion

/-- Pushing forward a finite product probability measure $\bigotimes_j \pi_j$ along an
almost-everywhere measurable immersion $\iota$ produces a probability measure. -/
theorem isProbabilityMeasure_immersionPosterior_pi {κ M : Type*} [Fintype κ]
    {Θ : κ → Type*} [∀ j, MeasurableSpace (Θ j)] [MeasurableSpace M]
    {π : ∀ j, Measure (Θ j)} [∀ j, IsProbabilityMeasure (π j)]
    {ι : (∀ j, Θ j) → M} (hι : AEMeasurable ι (Measure.pi π)) :
    IsProbabilityMeasure (immersionPosterior ι (Measure.pi π)) :=
  isProbabilityMeasure_immersionPosterior hι

/-- Product-space sieve support theorem: if each factor $\pi_j$ satisfies $\pi_j(S_j^c) = 0$ and
$\iota$ maps the product cylinder $\prod_j S_j$ into measurable $T \subseteq M$, then the product
immersion posterior assigns mass $0$ to $T^c$ and real mass $1$ to $T$. -/
theorem immersionPosterior_pi_eq_one_of_mapsTo {κ M : Type*} [Fintype κ]
    {Θ : κ → Type*} [∀ j, MeasurableSpace (Θ j)] [MeasurableSpace M]
    {π : ∀ j, Measure (Θ j)} [∀ j, IsProbabilityMeasure (π j)]
    {ι : (∀ j, Θ j) → M} (hι : AEMeasurable ι (Measure.pi π))
    {S : ∀ j, Set (Θ j)} (hS : ∀ j, π j (S j)ᶜ = 0)
    {T : Set M} (hT : MeasurableSet T) (hmap : Set.MapsTo ι (Set.pi Set.univ S) T) :
    (immersionPosterior ι (Measure.pi π)) Tᶜ = 0 ∧
      (immersionPosterior ι (Measure.pi π)).real T = 1 := by
  have hpi_null : (Measure.pi π) (Set.pi Set.univ S)ᶜ = 0 := by
    choose U hSU hU_meas hU_null using fun j ↦ exists_measurable_superset_of_null (hS j)
    have hsub : (Set.pi Set.univ S)ᶜ ⊆ ⋃ j : κ, Function.eval j ⁻¹' U j := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
      obtain ⟨j, hj⟩ := hx
      exact Set.mem_iUnion.mpr ⟨j, hSU j hj⟩
    refine measure_mono_null hsub (measure_iUnion_null fun j ↦ ?_)
    rw [(measurePreserving_eval π j).measure_preimage (hU_meas j).nullMeasurableSet, hU_null j]
  exact immersionPosterior_eq_one_of_mapsTo hι hT hpi_null hmap

/-- Pushing forward a product probability measure $\bigotimes_j \pi_j$ along the $j$-th
coordinate projection recovers $\pi_j$. -/
theorem immersionPosterior_pi_eval {κ : Type*} [Fintype κ] {Θ : κ → Type*}
    [∀ j, MeasurableSpace (Θ j)] (π : ∀ j, Measure (Θ j)) [∀ j, IsProbabilityMeasure (π j)]
    (j : κ) : immersionPosterior (Function.eval j) (Measure.pi π) = π j := by
  rw [immersionPosterior_def]
  exact (measurePreserving_eval π j).map_eq

/-- A linear combination $\sum_{j \in \kappa} w_j c_j$ of independent Gaussian coordinates
$c_j \sim \mathrm{N}(m_j, v_j)$ has law $\mathrm{N}(\sum_j w_j m_j, \sum_j w_j^2 v_j)$. -/
theorem map_pi_gaussianReal_linearComb {κ : Type*} [Fintype κ]
    (m : κ → ℝ) (v : κ → ℝ≥0) (w : κ → ℝ) :
    (Measure.pi fun j ↦ gaussianReal (m j) (v j)).map (fun c ↦ ∑ j, w j * c j) =
      gaussianReal (∑ j, w j * m j) (∑ j, ⟨w j ^ 2, sq_nonneg _⟩ * v j) := by
  have hmeas_sum : Measurable (fun p : κ → ℝ ↦ ∑ j, p j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
  have hmeas_mul : Measurable (fun c : κ → ℝ ↦ fun j ↦ w j * c j) :=
    measurable_pi_iff.mpr fun j ↦ measurable_const.mul (measurable_pi_apply j)
  have hmeas_comb : Measurable (fun c : κ → ℝ ↦ ∑ j, w j * c j) := hmeas_sum.comp hmeas_mul
  have : IsProbabilityMeasure
      ((Measure.pi fun j ↦ gaussianReal (m j) (v j)).map (fun c ↦ ∑ j, w j * c j)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_comb.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun ?_
  have hmap_eq : (Measure.pi fun j ↦ gaussianReal (m j) (v j)).map (fun c ↦ ∑ j, w j * c j) =
      (Measure.pi fun j ↦ (gaussianReal (m j) (v j)).map (w j * ·)).map (fun p ↦ ∑ j, p j) := by
    rw [← Measure.pi_map_pi fun j ↦ (measurable_const_mul (w j)).aemeasurable,
      Measure.map_map hmeas_sum hmeas_mul]; rfl
  ext t
  rw [hmap_eq, charFun_map_sum_pi_eq_prod]
  simp only [Finset.prod_apply, gaussianReal_map_const_mul, charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  simp only [NNReal.coe_sum, Complex.ofReal_sum, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_div]
  refine congrArg₂ (· - ·)
    (Finset.sum_congr rfl fun x _ ↦ by ring)
    (Finset.sum_congr rfl fun x _ ↦ by
      have hcast : ((⟨w x ^ 2, sq_nonneg (w x)⟩ * v x : ℝ≥0) : ℝ) = w x ^ 2 * (v x : ℝ) := rfl
      rw [hcast]; push_cast; ring)

end ProductImmersion

/-! ### Evaluation laws, quantiles, and credible sets -/

section EvaluationQuantiles

variable {𝒟 M : Type*} [MeasurableSpace 𝒟] [MeasurableSpace M]

/-- The real-valued evaluation law $\mathrm{eval}_\# \mu$ induced by pushing a measure $\mu$ on
$M$ forward along an evaluation functional $\mathrm{eval} \colon M \to \mathbb{R}$. -/
noncomputable def evalLaw (eval : M → ℝ) (μ : Measure M) : Measure ℝ := μ.map eval

/-- Unfolding equation for `ProbabilityTheory.evalLaw`. -/
theorem evalLaw_def (eval : M → ℝ) (μ : Measure M) : evalLaw eval μ = μ.map eval := by rfl

/-- Evaluation of `ProbabilityTheory.evalLaw` on a measurable set $s \subseteq \mathbb{R}$. -/
@[simp, grind =]
theorem evalLaw_apply {eval : M → ℝ} {μ : Measure M} (heval : AEMeasurable eval μ)
    {s : Set ℝ} (hs : MeasurableSet s) : evalLaw eval μ s = μ (eval ⁻¹' s) := by
  rw [evalLaw_def, Measure.map_apply_of_aemeasurable heval hs]

/-- Real-valued evaluation of `ProbabilityTheory.evalLaw` on a measurable set
$s \subseteq \mathbb{R}$. -/
theorem evalLaw_real_apply {eval : M → ℝ} {μ : Measure M} (heval : AEMeasurable eval μ)
    {s : Set ℝ} (hs : MeasurableSet s) : (evalLaw eval μ).real s = μ.real (eval ⁻¹' s) := by
  rw [Measure.real, evalLaw_apply heval hs]; rfl

/-- Pushing forward a probability measure along an almost-everywhere measurable evaluation
functional produces a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_evalLaw {eval : M → ℝ} {μ : Measure M}
    [IsProbabilityMeasure μ] (heval : AEMeasurable eval μ) :
    IsProbabilityMeasure (evalLaw eval μ) := by
  rw [evalLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff heval).mpr inferInstance

/-- Evaluation law of an immersion posterior reduces to pushing the parameter posterior directly
along $\mathrm{eval} \circ \iota$. -/
theorem evalLaw_immersionPosterior {Θ : Type*} [MeasurableSpace Θ]
    {eval : M → ℝ} {ι : Θ → M} {πpost : Measure Θ}
    (heval : AEMeasurable eval (immersionPosterior ι πpost)) (hι : AEMeasurable ι πpost) :
    evalLaw eval (immersionPosterior ι πpost) = evalLaw (eval ∘ ι) πpost := by
  rw [evalLaw_def, evalLaw_def, immersionPosterior_def]
  exact heval.map_map_of_aemeasurable hι

/-- For a product Gaussian posterior pushed forward along $\iota$, any evaluation functional
satisfying $\mathrm{eval}(\iota(c)) = \sum_j w_j c_j$ has exact Gaussian evaluation law. -/
theorem evalLaw_immersionPosterior_pi_gaussianReal {κ : Type*} [Fintype κ]
    {eval : M → ℝ} {ι : (κ → ℝ) → M} (m : κ → ℝ) (v : κ → ℝ≥0) (w : κ → ℝ)
    (heval : AEMeasurable eval (immersionPosterior ι (Measure.pi fun j ↦ gaussianReal (m j) (v j))))
    (hι : AEMeasurable ι (Measure.pi fun j ↦ gaussianReal (m j) (v j)))
    (hlaw : ∀ c, eval (ι c) = ∑ j, w j * c j) :
    evalLaw eval (immersionPosterior ι (Measure.pi fun j ↦ gaussianReal (m j) (v j))) =
      gaussianReal (∑ j, w j * m j) (∑ j, ⟨w j ^ 2, sq_nonneg _⟩ * v j) := by
  rw [evalLaw_immersionPosterior heval hι, evalLaw_def]
  have hfn : eval ∘ ι = fun c ↦ ∑ j, w j * c j := funext hlaw
  rw [hfn, map_pi_gaussianReal_linearComb]

/-- The $q$-quantile of the real evaluation law $\mathrm{eval}_\# \mu$. -/
noncomputable def evalQuantile (eval : M → ℝ) (μ : Measure M) (q : ℝ) : ℝ :=
  (evalLaw eval μ).quantile q

/-- Unfolding equation for `ProbabilityTheory.evalQuantile`. -/
theorem evalQuantile_def (eval : M → ℝ) (μ : Measure M) (q : ℝ) :
    evalQuantile eval μ q = (evalLaw eval μ).quantile q := by rfl

/-- Characterization of `ProbabilityTheory.evalQuantile` directly via `Measure.map`. -/
theorem evalQuantile_eq_quantile_map (eval : M → ℝ) (μ : Measure M) (q : ℝ) :
    evalQuantile eval μ q = (μ.map eval).quantile q := by rfl

/-- Evaluation quantile of an immersion posterior equals the quantile along $\mathrm{eval} \circ
\iota$. -/
@[simp, grind =]
theorem evalQuantile_immersionPosterior {Θ : Type*} [MeasurableSpace Θ]
    {eval : M → ℝ} {ι : Θ → M} {πpost : Measure Θ}
    (heval : AEMeasurable eval (immersionPosterior ι πpost)) (hι : AEMeasurable ι πpost)
    (q : ℝ) :
    evalQuantile eval (immersionPosterior ι πpost) q = evalQuantile (eval ∘ ι) πpost q := by
  rw [evalQuantile_def, evalQuantile_def, evalLaw_immersionPosterior heval hι]

/-- Galois characterization of `ProbabilityTheory.evalQuantile`: for $0 < q < 1$, the $q$-quantile
lies at or below $z$ iff $(\mathrm{eval}_\# \mu)_{\mathbb{R}}((-\infty, z]) \ge q$. -/
@[simp, grind =]
theorem evalQuantile_le_iff {eval : M → ℝ} {μ : Measure M} [IsProbabilityMeasure μ]
    (heval : AEMeasurable eval μ) {q z : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    evalQuantile eval μ q ≤ z ↔ q ≤ (evalLaw eval μ).real (Set.Iic z) := by
  have _ : IsProbabilityMeasure (evalLaw eval μ) := isProbabilityMeasure_evalLaw heval
  rw [evalQuantile_def, Measure.quantile_le_iff _ hq0 hq1, cdf_eq_real]

/-- Strict Galois characterization: for $0 < q < 1$, $z$ lies strictly below the $q$-quantile iff
$(\mathrm{eval}_\# \mu)_{\mathbb{R}}((-\infty, z]) < q$. -/
@[simp, grind =]
theorem lt_evalQuantile_iff {eval : M → ℝ} {μ : Measure M} [IsProbabilityMeasure μ]
    (heval : AEMeasurable eval μ) {q z : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    z < evalQuantile eval μ q ↔ (evalLaw eval μ).real (Set.Iic z) < q := by
  have _ : IsProbabilityMeasure (evalLaw eval μ) := isProbabilityMeasure_evalLaw heval
  rw [evalQuantile_def, Measure.lt_quantile_iff _ hq0 hq1, cdf_eq_real]

/-- For every level $q < 1$, the closed left ray up to `evalQuantile eval μ q` has evaluation mass
at least $q$. -/
theorem evalLaw_Iic_quantile_ge {eval : M → ℝ} {μ : Measure M} [IsProbabilityMeasure μ]
    (heval : AEMeasurable eval μ) {q : ℝ} (hq1 : q < 1) :
    q ≤ (evalLaw eval μ).real (Set.Iic (evalQuantile eval μ q)) := by
  have _ : IsProbabilityMeasure (evalLaw eval μ) := isProbabilityMeasure_evalLaw heval
  rw [← cdf_eq_real, evalQuantile_def]
  exact Measure.le_cdf_quantile _ hq1

/-- When the evaluation CDF is continuous and strictly increasing on $(0, 1)$, $z$ lies at or
below the $q$-quantile iff $(\mathrm{eval}_\# \mu)_{\mathbb{R}}((-\infty, z]) \le q$. -/
theorem le_evalQuantile_iff_of_continuous_strictMonoOn {eval : M → ℝ} {μ : Measure M}
    [IsProbabilityMeasure μ] (heval : AEMeasurable eval μ)
    (hcont : Continuous (cdf (evalLaw eval μ)))
    (hmono : StrictMonoOn (cdf (evalLaw eval μ)) (cdf (evalLaw eval μ) ⁻¹' Set.Ioo 0 1))
    {q z : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    z ≤ evalQuantile eval μ q ↔ (evalLaw eval μ).real (Set.Iic z) ≤ q := by
  have _ : IsProbabilityMeasure (evalLaw eval μ) := isProbabilityMeasure_evalLaw heval
  have hnot := (Measure.quantile_lt_iff (evalLaw eval μ) hcont hmono hq0 hq1 (x := z)).not
  rw [not_lt, not_lt, cdf_eq_real] at hnot
  simpa [evalQuantile_def] using hnot

/-- Under a continuous evaluation CDF, the closed left ray up to the $q$-quantile has exact mass
$q$ for every $q \in (0, 1)$. -/
theorem evalLaw_Iic_quantile_eq_of_continuous_cdf {eval : M → ℝ} {μ : Measure M}
    [IsProbabilityMeasure μ] (heval : AEMeasurable eval μ)
    (hcont : Continuous (cdf (evalLaw eval μ))) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (evalLaw eval μ).real (Set.Iic (evalQuantile eval μ q)) = q := by
  have _ : IsProbabilityMeasure (evalLaw eval μ) := isProbabilityMeasure_evalLaw heval
  rw [← cdf_eq_real, evalQuantile_def]
  exact Measure.cdf_quantile _ hcont hq0 hq1

/-- For an atomless evaluation law, the closed left ray up to the $q$-quantile has exact mass $q$
for every $q \in (0, 1)$. -/
theorem evalLaw_Iic_quantile_eq_of_noAtoms {eval : M → ℝ} {μ : Measure M}
    [IsProbabilityMeasure μ] (heval : AEMeasurable eval μ)
    [NullSingletonClass (evalLaw eval μ)] {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (evalLaw eval μ).real (Set.Iic (evalQuantile eval μ q)) = q := by
  have _ : IsProbabilityMeasure (evalLaw eval μ) := isProbabilityMeasure_evalLaw heval
  exact evalLaw_Iic_quantile_eq_of_continuous_cdf heval (Measure.continuous_cdf_of_noAtoms _) hq0
    hq1

/-- Lower-tail complement bound: for $q > 0$, the closed right ray `[evalQuantile eval μ q, ∞)`
has evaluation mass at least $1 - q$. -/
theorem one_sub_le_evalLaw_Ici_quantile {eval : M → ℝ} {μ : Measure M} [IsProbabilityMeasure μ]
    (heval : AEMeasurable eval μ) {q : ℝ} (hq0 : 0 < q) :
    1 - q ≤ (evalLaw eval μ).real (Set.Ici (evalQuantile eval μ q)) := by
  have _ : IsProbabilityMeasure (evalLaw eval μ) := isProbabilityMeasure_evalLaw heval
  have hleft : (evalLaw eval μ).real (Set.Iio (evalQuantile eval μ q)) ≤ q :=
    Measure.measureReal_Iio_quantile_le _ hq0
  have hcomp : (Set.Iio (evalQuantile eval μ q))ᶜ = Set.Ici (evalQuantile eval μ q) := by
    ext x; simp
  have hsum := probReal_add_probReal_compl (μ := evalLaw eval μ)
    (s := Set.Iio (evalQuantile eval μ q)) measurableSet_Iio
  rw [hcomp] at hsum
  linarith

/-- General two-sided quantile credible interval lower bound (valid even with atoms): for
$0 < \gamma < 1$, the equal-tailed quantile interval `[q_{γ/2}, q_{1 - γ/2}]` carries evaluation
mass at least $1 - \gamma$. -/
theorem one_sub_le_evalLaw_Icc_quantile {eval : M → ℝ} {μ : Measure M} [IsProbabilityMeasure μ]
    (heval : AEMeasurable eval μ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    1 - γ ≤ (evalLaw eval μ).real
      (Set.Icc (evalQuantile eval μ (γ / 2)) (evalQuantile eval μ (1 - γ / 2))) := by
  have _ : IsProbabilityMeasure (evalLaw eval μ) := isProbabilityMeasure_evalLaw heval
  have hγ2_pos : 0 < γ / 2 := half_pos hγ0
  have h1γ2_lt : 1 - γ / 2 < 1 := by linarith
  have hle_lvl : γ / 2 ≤ 1 - γ / 2 := by linarith
  have hab : evalQuantile eval μ (γ / 2) ≤ evalQuantile eval μ (1 - γ / 2) :=
    Measure.monotoneOn_quantile _ ⟨hγ2_pos, by linarith⟩ ⟨by linarith, h1γ2_lt⟩ hle_lvl
  have hsub : Set.Iio (evalQuantile eval μ (γ / 2)) ⊆ Set.Iic (evalQuantile eval μ (1 - γ / 2)) :=
    Set.Iio_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr hab)
  have hdiff : Set.Iic (evalQuantile eval μ (1 - γ / 2)) \
      Set.Iio (evalQuantile eval μ (γ / 2)) =
      Set.Icc (evalQuantile eval μ (γ / 2)) (evalQuantile eval μ (1 - γ / 2)) := by
    ext x; simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, not_lt, Set.mem_Icc]
    exact and_comm
  rw [← hdiff, measureReal_sdiff hsub measurableSet_Iio]
  have hhi := evalLaw_Iic_quantile_ge heval h1γ2_lt
  have hlo : (evalLaw eval μ).real (Set.Iio (evalQuantile eval μ (γ / 2))) ≤ γ / 2 :=
    Measure.measureReal_Iio_quantile_le _ hγ2_pos
  linarith

/-- Under a continuous evaluation CDF, the equal-tailed quantile interval `[q_{γ/2}, q_{1 - γ/2}]`
has exact evaluation mass $1 - \gamma$ for every $\gamma \in (0, 1)$. -/
theorem evalLaw_Icc_quantile_eq_of_continuous_cdf {eval : M → ℝ} {μ : Measure M}
    [IsProbabilityMeasure μ] (heval : AEMeasurable eval μ)
    (hcont : Continuous (cdf (evalLaw eval μ))) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (evalLaw eval μ).real
      (Set.Icc (evalQuantile eval μ (γ / 2)) (evalQuantile eval μ (1 - γ / 2))) = 1 - γ := by
  have _ : IsProbabilityMeasure (evalLaw eval μ) := isProbabilityMeasure_evalLaw heval
  have hγ2_pos : 0 < γ / 2 := half_pos hγ0
  have hγ2_lt : γ / 2 < 1 := by linarith
  have h1γ2_pos : 0 < 1 - γ / 2 := by linarith
  have h1γ2_lt : 1 - γ / 2 < 1 := by linarith
  have hle_lvl : γ / 2 ≤ 1 - γ / 2 := by linarith
  have hab : evalQuantile eval μ (γ / 2) ≤ evalQuantile eval μ (1 - γ / 2) :=
    Measure.monotoneOn_quantile _ ⟨hγ2_pos, hγ2_lt⟩ ⟨h1γ2_pos, h1γ2_lt⟩ hle_lvl
  have hsub : Set.Iio (evalQuantile eval μ (γ / 2)) ⊆ Set.Iic (evalQuantile eval μ (1 - γ / 2)) :=
    Set.Iio_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr hab)
  have hdiff : Set.Iic (evalQuantile eval μ (1 - γ / 2)) \
      Set.Iio (evalQuantile eval μ (γ / 2)) =
      Set.Icc (evalQuantile eval μ (γ / 2)) (evalQuantile eval μ (1 - γ / 2)) := by
    ext x; simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, not_lt, Set.mem_Icc]
    exact and_comm
  have hatom : evalLaw eval μ {evalQuantile eval μ (γ / 2)} = 0 :=
    (Measure.continuousAt_cdf_iff _ _).mp hcont.continuousAt
  have hIio : (evalLaw eval μ).real (Set.Iio (evalQuantile eval μ (γ / 2))) =
      (evalLaw eval μ).real (Set.Iic (evalQuantile eval μ (γ / 2))) :=
    measureReal_congr (Iio_ae_eq_Iic' hatom)
  rw [← hdiff, measureReal_sdiff hsub measurableSet_Iio, hIio,
    evalLaw_Iic_quantile_eq_of_continuous_cdf heval hcont h1γ2_pos h1γ2_lt,
    evalLaw_Iic_quantile_eq_of_continuous_cdf heval hcont hγ2_pos hγ2_lt]
  ring

/-- For an atomless evaluation law, the equal-tailed quantile interval `[q_{γ/2}, q_{1 - γ/2}]`
has exact evaluation mass $1 - \gamma$ for every $\gamma \in (0, 1)$. -/
theorem evalLaw_Icc_quantile_eq_of_noAtoms {eval : M → ℝ} {μ : Measure M}
    [IsProbabilityMeasure μ] (heval : AEMeasurable eval μ)
    [NullSingletonClass (evalLaw eval μ)] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (evalLaw eval μ).real
      (Set.Icc (evalQuantile eval μ (γ / 2)) (evalQuantile eval μ (1 - γ / 2))) = 1 - γ := by
  have _ : IsProbabilityMeasure (evalLaw eval μ) := isProbabilityMeasure_evalLaw heval
  exact evalLaw_Icc_quantile_eq_of_continuous_cdf heval (Measure.continuous_cdf_of_noAtoms _) hγ0
    hγ1

/-- One-sided lower quantile intervals `Set.Iic (evalQuantile eval (post d) (1 - γ))` form a
$(1 - \gamma)$-credible set under the mapped evaluation posterior kernel `post.map eval`. -/
theorem evalQuantile_Iic_isCredibleSet (P₀ : Measure 𝒟) (post : Kernel 𝒟 M)
    [IsMarkovKernel post] {eval : M → ℝ} (heval : Measurable eval) {γ : ℝ}
    (hγ0 : 0 < γ) (_hγ1 : γ < 1) :
    IsCredibleSet P₀ (post.map eval) (1 - γ)
      (fun d ↦ Set.Iic (evalQuantile eval (post d) (1 - γ))) := by
  refine ⟨fun _ ↦ measurableSet_Iic, ae_of_all P₀ fun d ↦ ?_⟩
  rw [Kernel.map_apply _ heval d]
  exact evalLaw_Iic_quantile_ge heval.aemeasurable (by linarith)

/-- Preimages `eval ⁻¹' Set.Iic (evalQuantile eval (post d) (1 - γ))` form a
$(1 - \gamma)$-credible set in $M$ under the Markov posterior kernel `post`. -/
theorem preimage_evalQuantile_Iic_isCredibleSet (P₀ : Measure 𝒟) (post : Kernel 𝒟 M)
    [IsMarkovKernel post] {eval : M → ℝ} (heval : Measurable eval) {γ : ℝ}
    (hγ0 : 0 < γ) (_hγ1 : γ < 1) :
    IsCredibleSet P₀ post (1 - γ)
      (fun d ↦ eval ⁻¹' Set.Iic (evalQuantile eval (post d) (1 - γ))) := by
  refine ⟨fun _ ↦ heval measurableSet_Iic, ae_of_all P₀ fun d ↦ ?_⟩
  rw [← evalLaw_real_apply heval.aemeasurable measurableSet_Iic]
  exact evalLaw_Iic_quantile_ge heval.aemeasurable (by linarith)

/-- Equal-tailed quantile intervals `[q_{γ/2}(d), q_{1 - γ/2}(d)]` form a $(1 - \gamma)$-credible
set under `post.map eval` for every $\gamma \in (0, 1)$. -/
theorem evalQuantile_Icc_isCredibleSet (P₀ : Measure 𝒟) (post : Kernel 𝒟 M)
    [IsMarkovKernel post] {eval : M → ℝ} (heval : Measurable eval) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    IsCredibleSet P₀ (post.map eval) (1 - γ)
      (fun d ↦ Set.Icc (evalQuantile eval (post d) (γ / 2))
        (evalQuantile eval (post d) (1 - γ / 2))) := by
  refine ⟨fun _ ↦ measurableSet_Icc, ae_of_all P₀ fun d ↦ ?_⟩
  rw [Kernel.map_apply _ heval d]
  exact one_sub_le_evalLaw_Icc_quantile heval.aemeasurable hγ0 hγ1

/-- Preimages of equal-tailed quantile intervals form a $(1 - \gamma)$-credible set in $M$ under
the Markov posterior kernel `post`. -/
theorem preimage_evalQuantile_Icc_isCredibleSet (P₀ : Measure 𝒟) (post : Kernel 𝒟 M)
    [IsMarkovKernel post] {eval : M → ℝ} (heval : Measurable eval) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    IsCredibleSet P₀ post (1 - γ)
      (fun d ↦ eval ⁻¹' Set.Icc (evalQuantile eval (post d) (γ / 2))
        (evalQuantile eval (post d) (1 - γ / 2))) := by
  refine ⟨fun _ ↦ heval measurableSet_Icc, ae_of_all P₀ fun d ↦ ?_⟩
  rw [← evalLaw_real_apply heval.aemeasurable measurableSet_Icc]
  exact one_sub_le_evalLaw_Icc_quantile heval.aemeasurable hγ0 hγ1

end EvaluationQuantiles

/-! ### Normal--Inverse-Gamma cell conjugacy and marginal maximum likelihood -/

section NormalInvGammaCell

/-- Posterior conjugate mean for a Gaussian cell with sample size `n`, observation sum `ysum`,
prior mean `ζ`, and prior variance scale `lamSq`. Defined without dividing by `n` so empty cells
(`n = 0`) are handled identically. -/
noncomputable def normalCellConjMean (n : ℕ) (ysum ζ lamSq : ℝ) : ℝ :=
  (ysum + ζ * lamSq⁻¹) / ((n : ℝ) + lamSq⁻¹)

/-- Unfolding equation for `ProbabilityTheory.normalCellConjMean`. -/
theorem normalCellConjMean_def (n : ℕ) (ysum ζ lamSq : ℝ) :
    normalCellConjMean n ysum ζ lamSq = (ysum + ζ * lamSq⁻¹) / ((n : ℝ) + lamSq⁻¹) := by rfl

/-- Scale-multiplied form of `ProbabilityTheory.normalCellConjMean` for nonzero `lamSq`. -/
theorem normalCellConjMean_eq_mul_div (n : ℕ) (ysum ζ : ℝ) {lamSq : ℝ} (hlam : lamSq ≠ 0) :
    normalCellConjMean n ysum ζ lamSq = (lamSq * ysum + ζ) / (lamSq * n + 1) := by
  rw [normalCellConjMean_def, ← mul_div_mul_left _ _ hlam, mul_add, mul_add,
    mul_left_comm lamSq ζ lamSq⁻¹, mul_inv_cancel₀ hlam, mul_one]

/-- Sample-mean representation of `ProbabilityTheory.normalCellConjMean` when `n ≠ 0`. -/
theorem normalCellConjMean_eq_of_ne_zero {n : ℕ} (hn : n ≠ 0) (ysum ζ lamSq : ℝ) :
    normalCellConjMean n ysum ζ lamSq =
      ((n : ℝ) * (ysum / n) + ζ * lamSq⁻¹) / ((n : ℝ) + lamSq⁻¹) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [normalCellConjMean_def, mul_div_cancel₀ _ hn']

/-- Empty-cell specialization: when `n = 0`, `ysum = 0`, and `lamSq ≠ 0`, the conjugate mean
reduces to the prior mean `ζ`. -/
theorem normalCellConjMean_zero_of_ne_zero (ζ : ℝ) {lamSq : ℝ} (hlam : lamSq ≠ 0) :
    normalCellConjMean 0 0 ζ lamSq = ζ := by
  rw [normalCellConjMean_eq_mul_div 0 0 ζ hlam]
  simp

/-- Posterior conjugate variance for a Gaussian cell with observation variance `σSq`, cell count
`n`, and prior variance scale `lamSq`. -/
noncomputable def normalCellConjVar (σSq : ℝ) (n : ℕ) (lamSq : ℝ) : ℝ :=
  σSq / ((n : ℝ) + lamSq⁻¹)

/-- Unfolding equation for `ProbabilityTheory.normalCellConjVar`. -/
theorem normalCellConjVar_def (σSq : ℝ) (n : ℕ) (lamSq : ℝ) :
    normalCellConjVar σSq n lamSq = σSq / ((n : ℝ) + lamSq⁻¹) := by rfl

/-- Positivity of `ProbabilityTheory.normalCellConjVar` for positive `σSq` and `lamSq`. -/
theorem normalCellConjVar_pos {σSq : ℝ} (n : ℕ) {lamSq : ℝ} (hσ : 0 < σSq) (hlam : 0 < lamSq) :
    0 < normalCellConjVar σSq n lamSq := by rw [normalCellConjVar_def]; positivity

/-- Nonnegativity of `ProbabilityTheory.normalCellConjVar` for nonnegative `σSq` and `lamSq`. -/
theorem normalCellConjVar_nonneg {σSq : ℝ} (n : ℕ) {lamSq : ℝ} (hσ : 0 ≤ σSq) (hlam : 0 ≤ lamSq) :
    0 ≤ normalCellConjVar σSq n lamSq := by rw [normalCellConjVar_def]; positivity

/-- Scale-multiplied form of `ProbabilityTheory.normalCellConjVar` for nonzero `lamSq`. -/
theorem normalCellConjVar_eq_mul_div (σSq : ℝ) (n : ℕ) {lamSq : ℝ} (hlam : lamSq ≠ 0) :
    normalCellConjVar σSq n lamSq = σSq * lamSq / (1 + lamSq * n) := by
  rw [normalCellConjVar_def]; field_simp [hlam]; ring

/-- Empty-cell variance equals the prior variance `σSq * lamSq` when `lamSq ≠ 0`. -/
theorem normalCellConjVar_zero_of_ne_zero (σSq : ℝ) {lamSq : ℝ} (hlam : lamSq ≠ 0) :
    normalCellConjVar σSq 0 lamSq = σSq * lamSq := by
  rw [normalCellConjVar_eq_mul_div σSq 0 hlam]; simp

/-- Cell residual sum of squares after integrating out the cell mean $\theta_j \sim
\mathrm{N}(\zeta, \sigma^2 \lambda^2)$ on a finite index set `I`. -/
noncomputable def normalCellRSS {α : Type*} (I : Finset α) (y : α → ℝ) (ζ lamSq : ℝ) : ℝ :=
  (∑ i ∈ I, (y i - ζ) ^ 2) - (∑ i ∈ I, (y i - ζ)) ^ 2 / ((I.card : ℝ) + lamSq⁻¹)

/-- Unfolding equation for `ProbabilityTheory.normalCellRSS`. -/
theorem normalCellRSS_def {α : Type*} (I : Finset α) (y : α → ℝ) (ζ lamSq : ℝ) :
    normalCellRSS I y ζ lamSq =
      (∑ i ∈ I, (y i - ζ) ^ 2) - (∑ i ∈ I, (y i - ζ)) ^ 2 / ((I.card : ℝ) + lamSq⁻¹) := by rfl

/-- On an empty cell, `ProbabilityTheory.normalCellRSS` equals zero. -/
@[simp, grind =]
theorem normalCellRSS_empty {α : Type*} (y : α → ℝ) (ζ lamSq : ℝ) :
    normalCellRSS (∅ : Finset α) y ζ lamSq = 0 := by
  simp [normalCellRSS_def]

/-- Nonnegativity of `ProbabilityTheory.normalCellRSS` whenever `lamSq > 0`. -/
theorem normalCellRSS_nonneg {α : Type*} (I : Finset α) (y : α → ℝ) (ζ : ℝ)
    {lamSq : ℝ} (hlam : 0 < lamSq) : 0 ≤ normalCellRSS I y ζ lamSq := by
  rw [normalCellRSS_def]
  have hden : (0 : ℝ) < (I.card : ℝ) + lamSq⁻¹ := by positivity
  rw [sub_nonneg, div_le_iff₀ hden]
  have hcs : (∑ i ∈ I, (y i - ζ)) ^ 2 ≤ (I.card : ℝ) * ∑ i ∈ I, (y i - ζ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsum_nn : 0 ≤ ∑ i ∈ I, (y i - ζ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [inv_pos.mpr hlam]

/-- For `lamSq > 0`, `normalCellRSS I y ζ lamSq = 0` iff every observation in `I` equals `ζ`. -/
theorem normalCellRSS_eq_zero_iff {α : Type*} (I : Finset α) (y : α → ℝ) (ζ : ℝ)
    {lamSq : ℝ} (hlam : 0 < lamSq) :
    normalCellRSS I y ζ lamSq = 0 ↔ ∀ i ∈ I, y i = ζ := by
  constructor
  · intro hzero
    rw [normalCellRSS_def, sub_eq_zero] at hzero
    have hden : (0 : ℝ) < (I.card : ℝ) + lamSq⁻¹ := by positivity
    have hmul : (∑ i ∈ I, (y i - ζ) ^ 2) * ((I.card : ℝ) + lamSq⁻¹) =
        (∑ i ∈ I, (y i - ζ)) ^ 2 := (eq_div_iff hden.ne').mp hzero
    have hcs : (∑ i ∈ I, (y i - ζ)) ^ 2 ≤ (I.card : ℝ) * ∑ i ∈ I, (y i - ζ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hsum_nn : 0 ≤ ∑ i ∈ I, (y i - ζ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hinv_le : lamSq⁻¹ * ∑ i ∈ I, (y i - ζ) ^ 2 ≤ 0 := by nlinarith
    have hsum_zero : ∑ i ∈ I, (y i - ζ) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hinv_le (inv_pos.mpr hlam)) hsum_nn
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsum_zero
    intro i hi
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hsum_zero i hi))
  · intro hconst
    rw [normalCellRSS_def]
    have hs1 : ∑ i ∈ I, (y i - ζ) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hconst i hi, sub_self, sq, mul_zero]
    have hs2 : ∑ i ∈ I, (y i - ζ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hconst i hi, sub_self]
    rw [hs1, hs2, sq, zero_mul, zero_div, sub_zero]

/-- For `lamSq > 0`, `normalCellRSS I y ζ lamSq > 0` iff some observation in `I` differs from
`ζ`. -/
theorem normalCellRSS_pos_iff {α : Type*} (I : Finset α) (y : α → ℝ) (ζ : ℝ)
    {lamSq : ℝ} (hlam : 0 < lamSq) :
    0 < normalCellRSS I y ζ lamSq ↔ ∃ i ∈ I, y i ≠ ζ := by
  rw [lt_iff_le_and_ne]
  have hnn := normalCellRSS_nonneg I y ζ hlam
  constructor
  · rintro ⟨_, hne⟩
    by_contra hall
    push Not at hall
    exact hne ((normalCellRSS_eq_zero_iff I y ζ hlam).mpr hall).symm
  · rintro ⟨i, hi, hne⟩
    refine ⟨hnn, fun hzero ↦ hne ((normalCellRSS_eq_zero_iff I y ζ hlam).mp hzero.symm i hi)⟩

/-- Marginal likelihood constant for a single Gaussian cell after integrating out $\theta_j$. -/
noncomputable def normalCellMarginalConst {α : Type*}
    (I : Finset α) (y : α → ℝ) (ζ lamSq σSq : ℝ) : ℝ :=
  (2 * Real.pi * σSq) ^ (-(I.card : ℝ) / 2) *
    (1 + lamSq * (I.card : ℝ)) ^ (-(1 : ℝ) / 2) *
    Real.exp (-normalCellRSS I y ζ lamSq / (2 * σSq))

/-- Unfolding equation for `ProbabilityTheory.normalCellMarginalConst`. -/
theorem normalCellMarginalConst_def {α : Type*}
    (I : Finset α) (y : α → ℝ) (ζ lamSq σSq : ℝ) :
    normalCellMarginalConst I y ζ lamSq σSq =
      (2 * Real.pi * σSq) ^ (-(I.card : ℝ) / 2) *
        (1 + lamSq * (I.card : ℝ)) ^ (-(1 : ℝ) / 2) *
        Real.exp (-normalCellRSS I y ζ lamSq / (2 * σSq)) := by
  rfl

/-- On an empty cell, `ProbabilityTheory.normalCellMarginalConst` equals `1`. -/
@[simp, grind =]
theorem normalCellMarginalConst_empty {α : Type*} (y : α → ℝ) (ζ lamSq σSq : ℝ) :
    normalCellMarginalConst (∅ : Finset α) y ζ lamSq σSq = 1 := by
  simp [normalCellMarginalConst_def]

/-- Positivity of `ProbabilityTheory.normalCellMarginalConst` for positive `σSq` and `lamSq`. -/
theorem normalCellMarginalConst_pos {α : Type*} (I : Finset α) (y : α → ℝ) (ζ : ℝ)
    {lamSq σSq : ℝ} (hσ : 0 < σSq) (hlam : 0 < lamSq) :
    0 < normalCellMarginalConst I y ζ lamSq σSq := by
  rw [normalCellMarginalConst_def]
  have h1 : 0 < 2 * Real.pi * σSq := by positivity
  have h2 : 0 < 1 + lamSq * (I.card : ℝ) := by positivity
  positivity

/-- Nonnegativity of `ProbabilityTheory.normalCellMarginalConst` for nonnegative `σSq` and
`lamSq`. -/
theorem normalCellMarginalConst_nonneg {α : Type*} (I : Finset α) (y : α → ℝ) (ζ : ℝ)
    {lamSq σSq : ℝ} (hσ : 0 ≤ σSq) (hlam : 0 ≤ lamSq) :
    0 ≤ normalCellMarginalConst I y ζ lamSq σSq := by
  rw [normalCellMarginalConst_def]
  have h1 : 0 ≤ 2 * Real.pi * σSq := by positivity
  have h2 : 0 ≤ 1 + lamSq * (I.card : ℝ) := by positivity
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg h1 _) (Real.rpow_nonneg h2 _))
    (Real.exp_pos _).le

private lemma gaussian_cell_exponent_identity {α : Type*} (I : Finset α) (y : α → ℝ)
    (ζ θ σSq lamSq : ℝ) (hσ : 0 < σSq) (hlam : 0 < lamSq) :
    -(θ - ζ) ^ 2 / (2 * (σSq * lamSq)) + ∑ i ∈ I, -(y i - θ) ^ 2 / (2 * σSq) =
      -normalCellRSS I y ζ lamSq / (2 * σSq) +
        -(θ - normalCellConjMean I.card (∑ i ∈ I, y i) ζ lamSq) ^ 2 /
          (2 * normalCellConjVar σSq I.card lamSq) := by
  set n : ℕ := I.card
  set a : ℝ := (n : ℝ) + lamSq⁻¹
  have ha : 0 < a := by positivity
  set Sd : ℝ := ∑ i ∈ I, (y i - ζ)
  set Sd2 : ℝ := ∑ i ∈ I, (y i - ζ) ^ 2
  have hSd_eq : Sd = (∑ i ∈ I, y i) - (n : ℝ) * ζ := by
    simp [Sd, Finset.sum_sub_distrib, n, nsmul_eq_mul]
  have hμ_diff : normalCellConjMean n (∑ i ∈ I, y i) ζ lamSq - ζ = Sd / a := by
    rw [normalCellConjMean_def, hSd_eq]
    change ((∑ i ∈ I, y i) + ζ * lamSq⁻¹) / a - ζ = ((∑ i ∈ I, y i) - (n : ℝ) * ζ) / a
    have ha_ne : a ≠ 0 := ha.ne'
    dsimp [a] at ha_ne ⊢
    field_simp [ha_ne]
    ring
  have hsum_y_θ : ∑ i ∈ I, (y i - θ) ^ 2 =
      Sd2 - 2 * (θ - ζ) * Sd + (n : ℝ) * (θ - ζ) ^ 2 := by
    have hpt : ∀ i ∈ I, (y i - θ) ^ 2 =
        (y i - ζ) ^ 2 - 2 * (θ - ζ) * (y i - ζ) + (θ - ζ) ^ 2 := fun i _ ↦ by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm (n : ℝ)]
  have htheta_diff : θ - normalCellConjMean n (∑ i ∈ I, y i) ζ lamSq = (θ - ζ) - Sd / a := by
    linarith [hμ_diff]
  rw [← Finset.sum_div, Finset.sum_neg_distrib, hsum_y_θ, normalCellRSS_def,
    normalCellConjVar_def, htheta_diff]
  change -(θ - ζ) ^ 2 / (2 * (σSq * lamSq)) +
      -(Sd2 - 2 * (θ - ζ) * Sd + (n : ℝ) * (θ - ζ) ^ 2) / (2 * σSq) =
    -(Sd2 - Sd ^ 2 / a) / (2 * σSq) + -((θ - ζ) - Sd / a) ^ 2 / (2 * (σSq / a))
  have ha_ne : a ≠ 0 := ha.ne'
  have hσ_ne : σSq ≠ 0 := hσ.ne'
  have hlam_ne : lamSq ≠ 0 := hlam.ne'
  have h_num : lamSq⁻¹ * (θ - ζ) ^ 2 + (Sd2 - 2 * (θ - ζ) * Sd + (n : ℝ) * (θ - ζ) ^ 2) =
      (Sd2 - Sd ^ 2 / a) + a * ((θ - ζ) - Sd / a) ^ 2 := by
    have ha' : (n : ℝ) + 1 / lamSq ≠ 0 := by simpa only [a, inv_eq_one_div] using ha_ne
    dsimp only [a]
    simp only [inv_eq_one_div]
    field_simp [ha', hlam_ne]
    ring
  calc -(θ - ζ) ^ 2 / (2 * (σSq * lamSq)) +
        -(Sd2 - 2 * (θ - ζ) * Sd + (n : ℝ) * (θ - ζ) ^ 2) / (2 * σSq)
      = -(lamSq⁻¹ * (θ - ζ) ^ 2 + (Sd2 - 2 * (θ - ζ) * Sd + (n : ℝ) * (θ - ζ) ^ 2)) /
          (2 * σSq) := by field_simp [hσ_ne, hlam_ne]; ring
    _ = -((Sd2 - Sd ^ 2 / a) + a * ((θ - ζ) - Sd / a) ^ 2) / (2 * σSq) := by rw [h_num]
    _ = -(Sd2 - Sd ^ 2 / a) / (2 * σSq) + -((θ - ζ) - Sd / a) ^ 2 / (2 * (σSq / a)) := by
          field_simp [ha_ne, hσ_ne]; ring

private lemma gaussian_cell_prefactor_identity {α : Type*} (I : Finset α)
    {σSq lamSq : ℝ} (hσ : 0 < σSq) (hlam : 0 < lamSq) :
    (√(2 * Real.pi * (σSq * lamSq)))⁻¹ *
        ∏ _i ∈ I, (√(2 * Real.pi * σSq))⁻¹ =
      (2 * Real.pi * σSq) ^ (-(I.card : ℝ) / 2) *
        (1 + lamSq * (I.card : ℝ)) ^ (-(1 : ℝ) / 2) *
        (√(2 * Real.pi * normalCellConjVar σSq I.card lamSq))⁻¹ := by
  have h2πσ : 0 < 2 * Real.pi * σSq := by positivity
  have h2πσlam : 0 < 2 * Real.pi * (σSq * lamSq) := by positivity
  have h1lam : 0 < 1 + lamSq * (I.card : ℝ) := by positivity
  have hprod : ∏ _i ∈ I, (√(2 * Real.pi * σSq))⁻¹ =
      (2 * Real.pi * σSq) ^ (-(I.card : ℝ) / 2) := by
    rw [Finset.prod_const, inv_pow, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast _ I.card,
      ← Real.rpow_mul h2πσ.le, ← Real.rpow_neg h2πσ.le]
    congr 1; ring
  have hvar : normalCellConjVar σSq I.card lamSq =
      σSq * lamSq / (1 + lamSq * (I.card : ℝ)) :=
    normalCellConjVar_eq_mul_div σSq I.card hlam.ne'
  have hsqrt_var : (√(2 * Real.pi * normalCellConjVar σSq I.card lamSq))⁻¹ =
      (1 + lamSq * (I.card : ℝ)) ^ ((1 : ℝ) / 2) *
        (√(2 * Real.pi * (σSq * lamSq)))⁻¹ := by
    rw [hvar, mul_div_assoc', Real.sqrt_div h2πσlam.le, inv_div, div_eq_mul_inv,
      Real.sqrt_eq_rpow]
  have h1pow : (1 + lamSq * (I.card : ℝ)) ^ (-(1 : ℝ) / 2) *
      (1 + lamSq * (I.card : ℝ)) ^ ((1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add h1lam]; norm_num
  rw [hprod, hsqrt_var]
  calc (√(2 * Real.pi * (σSq * lamSq)))⁻¹ * (2 * Real.pi * σSq) ^ (-(I.card : ℝ) / 2)
      = (2 * Real.pi * σSq) ^ (-(I.card : ℝ) / 2) * 1 *
          (√(2 * Real.pi * (σSq * lamSq)))⁻¹ := by ring
    _ = _ := by nth_rw 1 [← h1pow]; ring

/-- **Exact Gaussian cell pointwise density factorization**: valid for all finite sets `I`
including empty cells (`I = ∅`). -/
theorem gaussianPDFReal_mul_prod_gaussianPDFReal {α : Type*} (I : Finset α) (y : α → ℝ)
    (ζ θ : ℝ) {σSq lamSq : ℝ} (hσ : 0 < σSq) (hlam : 0 < lamSq) :
    gaussianPDFReal ζ (σSq * lamSq).toNNReal θ *
        ∏ i ∈ I, gaussianPDFReal θ σSq.toNNReal (y i) =
      normalCellMarginalConst I y ζ lamSq σSq *
        gaussianPDFReal (normalCellConjMean I.card (∑ i ∈ I, y i) ζ lamSq)
          (normalCellConjVar σSq I.card lamSq).toNNReal θ := by
  have hvar0 : ((σSq * lamSq).toNNReal : ℝ) = σSq * lamSq :=
    Real.coe_toNNReal _ (mul_pos hσ hlam).le
  have hvar1 : (σSq.toNNReal : ℝ) = σSq := Real.coe_toNNReal _ hσ.le
  have hvar_post : ((normalCellConjVar σSq I.card lamSq).toNNReal : ℝ) =
      normalCellConjVar σSq I.card lamSq :=
    Real.coe_toNNReal _ (normalCellConjVar_pos I.card hσ hlam).le
  simp only [gaussianPDFReal_def, hvar0, hvar1, hvar_post]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  have hexp := congrArg Real.exp (gaussian_cell_exponent_identity I y ζ θ σSq lamSq hσ hlam)
  rw [Real.exp_add, Real.exp_add] at hexp
  have hpre := gaussian_cell_prefactor_identity I hσ hlam
  rw [normalCellMarginalConst_def]
  calc (√(2 * Real.pi * (σSq * lamSq)))⁻¹ * Real.exp (-(θ - ζ) ^ 2 / (2 * (σSq * lamSq))) *
        ((∏ _i ∈ I, (√(2 * Real.pi * σSq))⁻¹) *
          Real.exp (∑ i ∈ I, -(y i - θ) ^ 2 / (2 * σSq)))
      = ((√(2 * Real.pi * (σSq * lamSq)))⁻¹ * ∏ _i ∈ I, (√(2 * Real.pi * σSq))⁻¹) *
          (Real.exp (-(θ - ζ) ^ 2 / (2 * (σSq * lamSq))) *
            Real.exp (∑ i ∈ I, -(y i - θ) ^ 2 / (2 * σSq))) := by ring
    _ = ((2 * Real.pi * σSq) ^ (-(I.card : ℝ) / 2) *
          (1 + lamSq * (I.card : ℝ)) ^ (-(1 : ℝ) / 2) *
          (√(2 * Real.pi * normalCellConjVar σSq I.card lamSq))⁻¹) *
          (Real.exp (-normalCellRSS I y ζ lamSq / (2 * σSq)) *
            Real.exp (-(θ - normalCellConjMean I.card (∑ i ∈ I, y i) ζ lamSq) ^ 2 /
              (2 * normalCellConjVar σSq I.card lamSq))) := by rw [hpre, hexp]
    _ = _ := by ring

/-- Exact Bochner marginal integral over the Gaussian cell mean $\theta \in \mathbb{R}$. -/
theorem integral_gaussianPDFReal_mul_prod_gaussianPDFReal {α : Type*} (I : Finset α)
    (y : α → ℝ) (ζ : ℝ) {σSq lamSq : ℝ} (hσ : 0 < σSq) (hlam : 0 < lamSq) :
    ∫ θ : ℝ, gaussianPDFReal ζ (σSq * lamSq).toNNReal θ *
        ∏ i ∈ I, gaussianPDFReal θ σSq.toNNReal (y i) =
      normalCellMarginalConst I y ζ lamSq σSq := by
  simp_rw [gaussianPDFReal_mul_prod_gaussianPDFReal I y ζ _ hσ hlam]
  have hv : (normalCellConjVar σSq I.card lamSq).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact not_le_of_gt (normalCellConjVar_pos I.card hσ hlam)
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hv, mul_one]

/-- Exact Gibbs partition function for the Gaussian cell quadratic potential under prior
`gaussianReal ζ (σSq * lamSq).toNNReal`. -/
theorem gibbsPartition_gaussianReal_sumSq_eq {α : Type*} (I : Finset α) (y : α → ℝ) (ζ : ℝ)
    {σSq lamSq : ℝ} (hσ : 0 < σSq) (hlam : 0 < lamSq) :
    gibbsPartition (gaussianReal ζ (σSq * lamSq).toNNReal)
        (fun θ ↦ (1 / (2 * σSq)) * ∑ i ∈ I, (y i - θ) ^ 2) =
      (1 + lamSq * (I.card : ℝ)) ^ (-(1 : ℝ) / 2) *
        Real.exp (-normalCellRSS I y ζ lamSq / (2 * σSq)) := by
  have hv0 : (σSq * lamSq).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le_of_gt (mul_pos hσ hlam)
  have h2πσ : 0 < 2 * Real.pi * σSq := by positivity
  set c₀ : ℝ := (2 * Real.pi * σSq) ^ (-(I.card : ℝ) / 2)
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos h2πσ _
  have hprod_eq : ∀ θ, ∏ i ∈ I, gaussianPDFReal θ σSq.toNNReal (y i) =
      c₀ * Real.exp (-((1 / (2 * σSq)) * ∑ i ∈ I, (y i - θ) ^ 2)) := fun θ ↦ by
    have hvar1 : (σSq.toNNReal : ℝ) = σSq := Real.coe_toNNReal _ hσ.le
    simp only [gaussianPDFReal_def, hvar1]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_const, inv_pow, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast _ I.card, ← Real.rpow_mul h2πσ.le,
      ← Real.rpow_neg h2πσ.le, ← Finset.sum_div, Finset.sum_neg_distrib]
    congr 1
    · congr 1; ring
    · congr 1; ring
  have hpt : ∀ θ, gaussianPDFReal ζ (σSq * lamSq).toNNReal θ *
        Real.exp (-((1 / (2 * σSq)) * ∑ i ∈ I, (y i - θ) ^ 2)) =
      ((1 + lamSq * (I.card : ℝ)) ^ (-(1 : ℝ) / 2) *
        Real.exp (-normalCellRSS I y ζ lamSq / (2 * σSq))) *
        gaussianPDFReal (normalCellConjMean I.card (∑ i ∈ I, y i) ζ lamSq)
          (normalCellConjVar σSq I.card lamSq).toNNReal θ := fun θ ↦ by
    have hfac := gaussianPDFReal_mul_prod_gaussianPDFReal I y ζ θ hσ hlam
    rw [hprod_eq θ, normalCellMarginalConst_def] at hfac
    have hmul : c₀ * (gaussianPDFReal ζ (σSq * lamSq).toNNReal θ *
        Real.exp (-((1 / (2 * σSq)) * ∑ i ∈ I, (y i - θ) ^ 2))) =
      c₀ * (((1 + lamSq * (I.card : ℝ)) ^ (-(1 : ℝ) / 2) *
        Real.exp (-normalCellRSS I y ζ lamSq / (2 * σSq))) *
        gaussianPDFReal (normalCellConjMean I.card (∑ i ∈ I, y i) ζ lamSq)
          (normalCellConjVar σSq I.card lamSq).toNNReal θ) := by
      calc c₀ * _ = gaussianPDFReal ζ (σSq * lamSq).toNNReal θ *
            (c₀ * Real.exp (-((1 / (2 * σSq)) * ∑ i ∈ I, (y i - θ) ^ 2))) := by ring
        _ = _ := hfac.trans (by ring)
    exact mul_left_cancel₀ hc₀_pos.ne' hmul
  have hv1 : (normalCellConjVar σSq I.card lamSq).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact not_le_of_gt (normalCellConjVar_pos I.card hσ hlam)
  rw [gibbsPartition_eq_integral, integral_gaussianReal_eq_integral_smul hv0]
  simp_rw [smul_eq_mul, hpt]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hv1, mul_one]

/-- **Exact Gibbs posterior Gaussian cell conjugacy**: updating the Gaussian prior
`gaussianReal ζ (σSq * lamSq).toNNReal` by the quadratic cell potential
`θ ↦ (1 / (2 * σSq)) * ∑ i ∈ I, (y i - θ) ^ 2` yields the conjugate Gaussian measure, even when
`I = ∅`. -/
theorem gibbsPosterior_gaussianReal_sumSq_eq {α : Type*} (I : Finset α) (y : α → ℝ) (ζ : ℝ)
    {σSq lamSq : ℝ} (hσ : 0 < σSq) (hlam : 0 < lamSq) :
    gibbsPosterior (gaussianReal ζ (σSq * lamSq).toNNReal)
        (fun θ ↦ (1 / (2 * σSq)) * ∑ i ∈ I, (y i - θ) ^ 2) =
      gaussianReal (normalCellConjMean I.card (∑ i ∈ I, y i) ζ lamSq)
        (normalCellConjVar σSq I.card lamSq).toNNReal := by
  set π₀ : Measure ℝ := gaussianReal ζ (σSq * lamSq).toNNReal
  set Φ : ℝ → ℝ := fun θ ↦ (1 / (2 * σSq)) * ∑ i ∈ I, (y i - θ) ^ 2
  set μ₁ : ℝ := normalCellConjMean I.card (∑ i ∈ I, y i) ζ lamSq
  set v₁ : ℝ≥0 := (normalCellConjVar σSq I.card lamSq).toNNReal
  have hv0 : (σSq * lamSq).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le_of_gt (mul_pos hσ hlam)
  have hv1 : v₁ ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact not_le_of_gt (normalCellConjVar_pos I.card hσ hlam)
  set Z : ℝ := (1 + lamSq * (I.card : ℝ)) ^ (-(1 : ℝ) / 2) *
    Real.exp (-normalCellRSS I y ζ lamSq / (2 * σSq))
  have h1lam : 0 < 1 + lamSq * (I.card : ℝ) := by positivity
  have hZ_pos : 0 < Z := by positivity
  have hZ_eq : gibbsPartition π₀ Φ = Z := gibbsPartition_gaussianReal_sumSq_eq I y ζ hσ hlam
  have h2πσ : 0 < 2 * Real.pi * σSq := by positivity
  set c₀ : ℝ := (2 * Real.pi * σSq) ^ (-(I.card : ℝ) / 2)
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos h2πσ _
  have hprod_eq : ∀ θ, ∏ i ∈ I, gaussianPDFReal θ σSq.toNNReal (y i) =
      c₀ * Real.exp (-Φ θ) := fun θ ↦ by
    have hvar1 : (σSq.toNNReal : ℝ) = σSq := Real.coe_toNNReal _ hσ.le
    simp only [Φ, gaussianPDFReal_def, hvar1]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_const, inv_pow, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast _ I.card, ← Real.rpow_mul h2πσ.le,
      ← Real.rpow_neg h2πσ.le, ← Finset.sum_div, Finset.sum_neg_distrib]
    congr 1
    · congr 1; ring
    · congr 1; ring
  have hdens_eq : ∀ θ, gaussianPDFReal ζ (σSq * lamSq).toNNReal θ * gibbsDensity π₀ Φ θ =
      gaussianPDFReal μ₁ v₁ θ := fun θ ↦ by
    rw [gibbsDensity_apply, hZ_eq]
    have hfac := gaussianPDFReal_mul_prod_gaussianPDFReal I y ζ θ hσ hlam
    rw [hprod_eq θ, normalCellMarginalConst_def] at hfac
    have hmul : c₀ * (gaussianPDFReal ζ (σSq * lamSq).toNNReal θ * Real.exp (-Φ θ)) =
        c₀ * (Z * gaussianPDFReal μ₁ v₁ θ) := by
      calc c₀ * _ = gaussianPDFReal ζ (σSq * lamSq).toNNReal θ * (c₀ * Real.exp (-Φ θ)) := by ring
        _ = _ := hfac.trans (by ring)
    have h1 := mul_left_cancel₀ hc₀_pos.ne' hmul
    calc gaussianPDFReal ζ (σSq * lamSq).toNNReal θ * (Z⁻¹ * Real.exp (-Φ θ))
        = Z⁻¹ * (gaussianPDFReal ζ (σSq * lamSq).toNNReal θ * Real.exp (-Φ θ)) := by ring
      _ = Z⁻¹ * (Z * gaussianPDFReal μ₁ v₁ θ) := by rw [h1]
      _ = gaussianPDFReal μ₁ v₁ θ := inv_mul_cancel_left₀ hZ_pos.ne' _
  have hΦ_meas : Measurable Φ := by
    dsimp only [Φ]; fun_prop
  have hπ₀ : π₀ = volume.withDensity (gaussianPDF ζ (σSq * lamSq).toNNReal) :=
    gaussianReal_of_var_ne_zero ζ hv0
  ext s hs
  rw [gibbsPosterior_apply π₀ Φ hs]
  nth_rw 1 [hπ₀]
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF _ _)
      (measurable_gibbsDensity π₀ hΦ_meas).ennreal_ofReal hs,
    gaussianReal_apply μ₁ hv1 s]
  refine setLIntegral_congr_fun hs fun θ _ ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [gaussianPDF_def, gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    hdens_eq θ]

/-- The $\sigma^2$-independent normalizing ratio relating the prior-times-marginal-likelihood
product to the conjugate Inverse-Gamma posterior density across all cells `j : J`. -/
noncomputable def normalInvGammaCellMarginalConst {α J : Type*} [Fintype J]
    (I : J → Finset α) (y : α → ℝ) (ζ lamSq : J → ℝ) (b₁ b₂ : ℝ) : ℝ :=
  let n : ℕ := ∑ j : J, (I j).card
  let RSS : ℝ := ∑ j : J, normalCellRSS (I j) y (ζ j) (lamSq j)
  (2 * Real.pi) ^ (-(n : ℝ) / 2) *
    (∏ j : J, (1 + lamSq j * ((I j).card : ℝ)) ^ (-(1 : ℝ) / 2)) *
    (b₂ ^ b₁ / Real.Gamma b₁) /
    ((b₂ + RSS / 2) ^ (b₁ + (n : ℝ) / 2) / Real.Gamma (b₁ + (n : ℝ) / 2))

/-- Unfolding equation for `ProbabilityTheory.normalInvGammaCellMarginalConst`. -/
theorem normalInvGammaCellMarginalConst_def {α J : Type*} [Fintype J]
    (I : J → Finset α) (y : α → ℝ) (ζ lamSq : J → ℝ) (b₁ b₂ : ℝ) :
    normalInvGammaCellMarginalConst I y ζ lamSq b₁ b₂ =
      let n : ℕ := ∑ j : J, (I j).card
      let RSS : ℝ := ∑ j : J, normalCellRSS (I j) y (ζ j) (lamSq j)
      (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        (∏ j : J, (1 + lamSq j * ((I j).card : ℝ)) ^ (-(1 : ℝ) / 2)) *
        (b₂ ^ b₁ / Real.Gamma b₁) /
        ((b₂ + RSS / 2) ^ (b₁ + (n : ℝ) / 2) / Real.Gamma (b₁ + (n : ℝ) / 2)) := by rfl

/-- Positivity of `ProbabilityTheory.normalInvGammaCellMarginalConst` for positive `b₁`, `b₂`,
and `lamSq j`. -/
theorem normalInvGammaCellMarginalConst_pos {α J : Type*} [Fintype J]
    (I : J → Finset α) (y : α → ℝ) (ζ lamSq : J → ℝ) {b₁ b₂ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hlam : ∀ j, 0 < lamSq j) :
    0 < normalInvGammaCellMarginalConst I y ζ lamSq b₁ b₂ := by
  rw [normalInvGammaCellMarginalConst_def]
  set n : ℕ := ∑ j : J, (I j).card
  set RSS : ℝ := ∑ j : J, normalCellRSS (I j) y (ζ j) (lamSq j)
  have hRSS : 0 ≤ RSS := Finset.sum_nonneg fun j _ ↦ normalCellRSS_nonneg (I j) y (ζ j) (hlam j)
  have h1 : 0 < Real.Gamma b₁ := Real.Gamma_pos_of_pos hb₁
  have h2 : 0 < Real.Gamma (b₁ + (n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 < b₂ + RSS / 2 := by positivity
  have h4 : 0 < ∏ j : J, (1 + lamSq j * ((I j).card : ℝ)) ^ (-(1 : ℝ) / 2) :=
    Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (by have := hlam j; positivity) _
  positivity

private lemma prod_normalCellMarginalConst_eq_of_pos {α J : Type*} [Fintype J]
    (I : J → Finset α) (y : α → ℝ) (ζ lamSq : J → ℝ) {σSq : ℝ} (hσ : 0 < σSq) :
    ∏ j : J, normalCellMarginalConst (I j) y (ζ j) (lamSq j) σSq =
      (2 * Real.pi) ^ (-((∑ j : J, (I j).card : ℕ) : ℝ) / 2) *
        (∏ j : J, (1 + lamSq j * ((I j).card : ℝ)) ^ (-(1 : ℝ) / 2)) *
        (σSq ^ (-((∑ j : J, (I j).card : ℕ) : ℝ) / 2) *
          Real.exp (-(∑ j : J, normalCellRSS (I j) y (ζ j) (lamSq j)) / (2 * σSq))) := by
  have hpt : ∀ j : J, normalCellMarginalConst (I j) y (ζ j) (lamSq j) σSq =
      ((2 * Real.pi) ^ (-((I j).card : ℝ) / 2) *
        (1 + lamSq j * ((I j).card : ℝ)) ^ (-(1 : ℝ) / 2)) *
        (σSq ^ (-((I j).card : ℝ) / 2) *
          Real.exp (-normalCellRSS (I j) y (ζ j) (lamSq j) / (2 * σSq))) := fun j ↦ by
    rw [normalCellMarginalConst_def, Real.mul_rpow (by positivity) hσ.le]; ring
  simp_rw [hpt, Finset.prod_mul_distrib]
  have h2π : ∏ j : J, (2 * Real.pi) ^ (-((I j).card : ℝ) / 2) =
      (2 * Real.pi) ^ (-((∑ j : J, (I j).card : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_sum_of_pos (by positivity)]
    congr 1; simp [← Finset.sum_div, ← Finset.sum_neg_distrib]
  have hσpow : ∏ j : J, σSq ^ (-((I j).card : ℝ) / 2) =
      σSq ^ (-((∑ j : J, (I j).card : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_sum_of_pos hσ]
    congr 1; simp [← Finset.sum_div, ← Finset.sum_neg_distrib]
  have hexp : ∏ j : J, Real.exp (-normalCellRSS (I j) y (ζ j) (lamSq j) / (2 * σSq)) =
      Real.exp (-(∑ j : J, normalCellRSS (I j) y (ζ j) (lamSq j)) / (2 * σSq)) := by
    rw [← Real.exp_sum]; congr 1
    simp [← Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [h2π, hσpow, hexp]

/-- **Pointwise Inverse-Gamma--Gaussian cell marginal density factorization**: for all
$\sigma^2 \in \mathbb{R}$ (with both sides vanishing for $\sigma^2 \le 0$), the prior
Inverse-Gamma density times the product of Gaussian cell marginal likelihoods factors into a
$\sigma^2$-independent constant times the conjugate Inverse-Gamma posterior density. -/
theorem inverseGammaPDFReal_mul_prod_normalCellMarginalConst {α J : Type*} [Fintype J]
    (I : J → Finset α) (y : α → ℝ) (ζ lamSq : J → ℝ) {b₁ b₂ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hlam : ∀ j, 0 < lamSq j) (σSq : ℝ) :
    inverseGammaPDFReal b₁ b₂ σSq *
        ∏ j : J, normalCellMarginalConst (I j) y (ζ j) (lamSq j) σSq =
      normalInvGammaCellMarginalConst I y ζ lamSq b₁ b₂ *
        inverseGammaPDFReal (b₁ + ((∑ j : J, (I j).card : ℕ) : ℝ) / 2)
          (b₂ + (∑ j : J, normalCellRSS (I j) y (ζ j) (lamSq j)) / 2) σSq := by
  rcases le_or_gt σSq 0 with hσ | hσ
  · rw [inverseGammaPDFReal_of_nonpos hσ, inverseGammaPDFReal_of_nonpos hσ, zero_mul, mul_zero]
  set n : ℕ := ∑ j : J, (I j).card
  set RSS : ℝ := ∑ j : J, normalCellRSS (I j) y (ζ j) (lamSq j)
  have hRSS : 0 ≤ RSS := Finset.sum_nonneg fun j _ ↦ normalCellRSS_nonneg (I j) y (ζ j) (hlam j)
  have hb₁' : 0 < b₁ + (n : ℝ) / 2 := by positivity
  have hb₂' : 0 < b₂ + RSS / 2 := by positivity
  rw [inverseGammaPDFReal_of_pos hb₁ hb₂ hσ, inverseGammaPDFReal_of_pos hb₁' hb₂' hσ,
    prod_normalCellMarginalConst_eq_of_pos I y ζ lamSq hσ,
    normalInvGammaCellMarginalConst_def]
  have hpow : σSq ^ (-b₁ - 1) * σSq ^ (-(n : ℝ) / 2) = σSq ^ (-(b₁ + (n : ℝ) / 2) - 1) := by
    rw [← Real.rpow_add hσ]; congr 1; ring
  have hexp : Real.exp (-b₂ / σSq) * Real.exp (-RSS / (2 * σSq)) =
      Real.exp (-(b₂ + RSS / 2) / σSq) := by
    rw [← Real.exp_add]; congr 1; field_simp [hσ.ne']; ring
  have hden_ne : (b₂ + RSS / 2) ^ (b₁ + (n : ℝ) / 2) / Real.Gamma (b₁ + (n : ℝ) / 2) ≠ 0 := by
    have hG := (Real.Gamma_pos_of_pos hb₁').ne'
    have hp := (Real.rpow_pos_of_pos hb₂' (b₁ + (n : ℝ) / 2)).ne'
    exact div_ne_zero hp hG
  calc (b₂ ^ b₁ / Real.Gamma b₁ * σSq ^ (-b₁ - 1) * Real.exp (-b₂ / σSq)) *
        ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
          (∏ j : J, (1 + lamSq j * ((I j).card : ℝ)) ^ (-(1 : ℝ) / 2)) *
          (σSq ^ (-(n : ℝ) / 2) * Real.exp (-RSS / (2 * σSq))))
      = ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
          (∏ j : J, (1 + lamSq j * ((I j).card : ℝ)) ^ (-(1 : ℝ) / 2)) *
          (b₂ ^ b₁ / Real.Gamma b₁)) *
          ((σSq ^ (-b₁ - 1) * σSq ^ (-(n : ℝ) / 2)) *
            (Real.exp (-b₂ / σSq) * Real.exp (-RSS / (2 * σSq)))) := by ring
    _ = ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
          (∏ j : J, (1 + lamSq j * ((I j).card : ℝ)) ^ (-(1 : ℝ) / 2)) *
          (b₂ ^ b₁ / Real.Gamma b₁)) *
          (σSq ^ (-(b₁ + (n : ℝ) / 2) - 1) * Real.exp (-(b₂ + RSS / 2) / σSq)) := by
          rw [hpow, hexp]
    _ = _ := by
          have hcancel (X D P E : ℝ) (hD : D ≠ 0) :
              X * (P * E) = (X / D) * (D * P * E) := by
            rw [mul_assoc D, ← mul_assoc (X / D), div_mul_cancel₀ X hD]
          exact hcancel _ _ _ _ (by simpa [n, RSS] using hden_ne)

private lemma lintegral_inverseGammaPDF_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ σSq : ℝ, inverseGammaPDF a r σSq = 1 := by
  have : IsProbabilityMeasure (inverseGammaMeasure a r) :=
    isProbabilityMeasure_inverseGammaMeasure ha hr
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← inverseGammaMeasure_eq_withDensity a r, measure_univ]

private lemma measurable_prod_normalCellMarginalConst {α J : Type*} [Fintype J]
    (I : J → Finset α) (y : α → ℝ) (ζ lamSq : J → ℝ) :
    Measurable fun σSq : ℝ ↦ ∏ j : J, normalCellMarginalConst (I j) y (ζ j) (lamSq j) σSq := by
  refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
  change Measurable fun σSq : ℝ ↦ normalCellMarginalConst (I j) y (ζ j) (lamSq j) σSq
  simp_rw [normalCellMarginalConst_def]
  fun_prop

/-- Exact marginal likelihood integral of the cell-product marginal likelihood against the
Inverse-Gamma prior `inverseGammaMeasure b₁ b₂`. -/
theorem integral_inverseGammaMeasure_prod_normalCellMarginalConst {α J : Type*} [Fintype J]
    (I : J → Finset α) (y : α → ℝ) (ζ lamSq : J → ℝ) {b₁ b₂ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hlam : ∀ j, 0 < lamSq j) :
    ∫ σSq : ℝ, (∏ j : J, normalCellMarginalConst (I j) y (ζ j) (lamSq j) σSq)
        ∂inverseGammaMeasure b₁ b₂ =
      normalInvGammaCellMarginalConst I y ζ lamSq b₁ b₂ := by
  set L : ℝ → ℝ := fun σSq ↦ ∏ j : J, normalCellMarginalConst (I j) y (ζ j) (lamSq j) σSq
  set C : ℝ := normalInvGammaCellMarginalConst I y ζ lamSq b₁ b₂
  set b₁' : ℝ := b₁ + ((∑ j : J, (I j).card : ℕ) : ℝ) / 2
  set b₂' : ℝ := b₂ + (∑ j : J, normalCellRSS (I j) y (ζ j) (lamSq j)) / 2
  have hRSS : 0 ≤ ∑ j : J, normalCellRSS (I j) y (ζ j) (lamSq j) :=
    Finset.sum_nonneg fun j _ ↦ normalCellRSS_nonneg (I j) y (ζ j) (hlam j)
  have hb₁' : 0 < b₁' := by positivity
  have hb₂' : 0 < b₂' := by positivity
  have hC : 0 < C := normalInvGammaCellMarginalConst_pos I y ζ lamSq hb₁ hb₂ hlam
  have hL_meas : Measurable L := measurable_prod_normalCellMarginalConst I y ζ lamSq
  have hL_nn : 0 ≤ᵐ[inverseGammaMeasure b₁ b₂] L := by
    filter_upwards [ae_pos_inverseGammaMeasure b₁ b₂] with σSq hσ
    exact Finset.prod_nonneg fun j _ ↦
      normalCellMarginalConst_nonneg (I j) y (ζ j) hσ.le (hlam j).le
  have hlint : ∫⁻ σSq, ENNReal.ofReal (L σSq) ∂inverseGammaMeasure b₁ b₂ = ENNReal.ofReal C := by
    rw [inverseGammaMeasure_eq_withDensity b₁ b₂,
      lintegral_withDensity_eq_lintegral_mul₀ (measurable_inverseGammaPDF b₁ b₂).aemeasurable
        hL_meas.ennreal_ofReal.aemeasurable]
    have hpt : ∀ σSq : ℝ, inverseGammaPDF b₁ b₂ σSq * ENNReal.ofReal (L σSq) =
        ENNReal.ofReal C * inverseGammaPDF b₁' b₂' σSq := fun σSq ↦ by
      rcases le_or_gt σSq 0 with hσ | hσ
      · simp [inverseGammaPDF_of_nonpos hσ]
      · have hLσ : 0 ≤ L σSq := Finset.prod_nonneg fun j _ ↦
          normalCellMarginalConst_nonneg (I j) y (ζ j) hσ.le (hlam j).le
        rw [inverseGammaPDF_eq_ofReal, inverseGammaPDF_eq_ofReal,
          ← ENNReal.ofReal_mul (inverseGammaPDFReal_nonneg b₁ b₂ σSq),
          inverseGammaPDFReal_mul_prod_normalCellMarginalConst I y ζ lamSq hb₁ hb₂ hlam σSq,
          ENNReal.ofReal_mul hC.le]
    simp_rw [Pi.mul_apply, hpt]
    rw [lintegral_const_mul _ (measurable_inverseGammaPDF b₁' b₂'),
      lintegral_inverseGammaPDF_eq_one hb₁' hb₂', mul_one]
  have hint : Integrable L (inverseGammaMeasure b₁ b₂) := by
    refine ⟨hL_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_norm L).mpr ?_⟩
    have h_eq : (fun σSq ↦ ENNReal.ofReal ‖L σSq‖) =ᵐ[inverseGammaMeasure b₁ b₂]
        fun σSq ↦ ENNReal.ofReal (L σSq) := by
      filter_upwards [hL_nn] with σSq hσ
      rw [Real.norm_of_nonneg hσ]
    rw [lintegral_congr_ae h_eq, hlint]
    exact ENNReal.ofReal_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae hL_nn hL_meas.aestronglyMeasurable, hlint,
    ENNReal.toReal_ofReal hC.le]

/-- **Measure-level Inverse-Gamma--Gaussian variance posterior**: conditioning the prior
`inverseGammaMeasure b₁ b₂` on the cell-product marginal likelihood yields the conjugate
`inverseGammaMeasure (b₁ + n / 2) (b₂ + RSS / 2)`. -/
theorem weightedPosterior_inverseGamma_gaussian {α J : Type*} [Fintype J]
    (I : J → Finset α) (y : α → ℝ) (ζ lamSq : J → ℝ) {b₁ b₂ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hlam : ∀ j, 0 < lamSq j) :
    weightedGibbsPosterior (inverseGammaMeasure b₁ b₂)
        (fun σSq ↦ ∏ j : J, normalCellMarginalConst (I j) y (ζ j) (lamSq j) σSq)
        (fun _ ↦ 0) =
      inverseGammaMeasure (b₁ + ((∑ j : J, (I j).card : ℕ) : ℝ) / 2)
        (b₂ + (∑ j : J, normalCellRSS (I j) y (ζ j) (lamSq j)) / 2) := by
  set L : ℝ → ℝ := fun σSq ↦ ∏ j : J, normalCellMarginalConst (I j) y (ζ j) (lamSq j) σSq
  set C : ℝ := normalInvGammaCellMarginalConst I y ζ lamSq b₁ b₂
  set b₁' : ℝ := b₁ + ((∑ j : J, (I j).card : ℕ) : ℝ) / 2
  set b₂' : ℝ := b₂ + (∑ j : J, normalCellRSS (I j) y (ζ j) (lamSq j)) / 2
  have hC : 0 < C := normalInvGammaCellMarginalConst_pos I y ζ lamSq hb₁ hb₂ hlam
  have hL_meas : Measurable L := measurable_prod_normalCellMarginalConst I y ζ lamSq
  have hpart : weightedGibbsPartition (inverseGammaMeasure b₁ b₂) L (fun _ ↦ 0) = C := by
    rw [weightedGibbsPartition_def]
    simp_rw [weightedGibbsLikelihood_apply, neg_zero, Real.exp_zero, mul_one]
    exact integral_inverseGammaMeasure_prod_normalCellMarginalConst I y ζ lamSq hb₁ hb₂ hlam
  have hdens : weightedGibbsDensity (inverseGammaMeasure b₁ b₂) L (fun _ ↦ 0) =
      fun σSq ↦ C⁻¹ * L σSq := by
    ext σSq
    rw [weightedGibbsDensity_apply, hpart, weightedGibbsLikelihood_apply, neg_zero,
      Real.exp_zero, mul_one]
  ext s hs
  rw [weightedGibbsPosterior_apply _ _ _ hs, hdens,
    inverseGammaMeasure_eq_withDensity b₁ b₂,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_inverseGammaPDF b₁ b₂)
      (hL_meas.const_mul C⁻¹).ennreal_ofReal hs,
    inverseGammaMeasure_eq_withDensity b₁' b₂', withDensity_apply _ hs]
  refine setLIntegral_congr_fun hs fun σSq _ ↦ ?_
  rcases le_or_gt σSq 0 with hσ | hσ
  · simp [inverseGammaPDF_of_nonpos hσ]
  · dsimp only [Pi.mul_apply]
    rw [inverseGammaPDF_eq_ofReal, inverseGammaPDF_eq_ofReal,
      ← ENNReal.ofReal_mul (inverseGammaPDFReal_nonneg b₁ b₂ σSq),
      show inverseGammaPDFReal b₁ b₂ σSq * (C⁻¹ * L σSq) =
        C⁻¹ * (inverseGammaPDFReal b₁ b₂ σSq * L σSq) by ring,
      inverseGammaPDFReal_mul_prod_normalCellMarginalConst I y ζ lamSq hb₁ hb₂ hlam σSq,
      inv_mul_cancel_left₀ hC.ne']

/-- **Pointwise MMLE optimality**: for $n > 0$ and $\mathrm{RSS} > 0$, the profile likelihood
$\sigma^2 \mapsto (\sigma^2)^{-n/2} \exp(-\mathrm{RSS}/(2 \sigma^2))$ attains its strict unique
global maximum on $(0, \infty)$ at $\hat{\sigma}^2 = \mathrm{RSS} / n$. -/
theorem mmle_sigmaSq_unique_max {n RSS : ℝ} (hn : 0 < n) (hRSS : 0 < RSS) :
    (∀ σSq ∈ Set.Ioi (0 : ℝ),
      σSq ^ (-n / 2) * Real.exp (-RSS / (2 * σSq)) ≤
        (RSS / n) ^ (-n / 2) * Real.exp (-RSS / (2 * (RSS / n)))) ∧
    (∀ σSq ∈ Set.Ioi (0 : ℝ), σSq ≠ RSS / n →
      σSq ^ (-n / 2) * Real.exp (-RSS / (2 * σSq)) <
        (RSS / n) ^ (-n / 2) * Real.exp (-RSS / (2 * (RSS / n)))) := by
  set opt : ℝ := RSS / n
  have hopt : 0 < opt := div_pos hRSS hn
  have hratio : ∀ σSq : ℝ, 0 < σSq →
      σSq ^ (-n / 2) * Real.exp (-RSS / (2 * σSq)) =
        (opt ^ (-n / 2) * Real.exp (-RSS / (2 * opt))) *
          Real.exp ((n / 2) * (Real.log (opt / σSq) + 1 - opt / σSq)) := fun σSq hσ ↦ by
    set u : ℝ := opt / σSq
    have hu : 0 < u := div_pos hopt hσ
    have hpow : σSq ^ (-n / 2) = opt ^ (-n / 2) * Real.exp ((n / 2) * Real.log u) := by
      rw [mul_comm (n / 2), Real.exp_mul, Real.exp_log hu, Real.div_rpow hopt.le hσ.le]
      have h1 : opt ^ (-n / 2) * (opt ^ (n / 2) / σSq ^ (n / 2)) = σSq ^ (-n / 2) := by
        rw [show (-n / 2 : ℝ) = -(n / 2) by ring, Real.rpow_neg hσ.le, Real.rpow_neg hopt.le]
        field_simp [(Real.rpow_pos_of_pos hopt _).ne', (Real.rpow_pos_of_pos hσ _).ne']
      exact h1.symm
    have hexp : Real.exp (-RSS / (2 * σSq)) =
        Real.exp (-RSS / (2 * opt)) * Real.exp ((n / 2) * (1 - u)) := by
      rw [← Real.exp_add]
      congr 1
      have hRSS_eq : RSS = n * opt := by dsimp only [opt]; rw [mul_div_cancel₀ _ hn.ne']
      rw [hRSS_eq]
      dsimp [u]
      field_simp [hσ.ne', hopt.ne', hn.ne']
      ring
    rw [hpow, hexp, mul_mul_mul_comm, ← Real.exp_add]
    congr 2; ring
  have hopt_val_pos : 0 < opt ^ (-n / 2) * Real.exp (-RSS / (2 * opt)) := by positivity
  refine ⟨fun σSq hσ ↦ ?_, fun σSq hσ hne ↦ ?_⟩
  · rw [hratio σSq hσ]
    have hu : 0 < opt / σSq := div_pos hopt hσ
    have hlog : Real.log (opt / σSq) + 1 - opt / σSq ≤ 0 := by
      linarith [Real.log_le_sub_one_of_pos hu]
    exact mul_le_of_le_one_right hopt_val_pos.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog))
  · rw [hratio σSq hσ]
    have hu : 0 < opt / σSq := div_pos hopt hσ
    have hu_ne : opt / σSq ≠ 1 := by
      intro h1; exact hne ((div_eq_one_iff_eq hσ.ne').mp h1).symm
    have hlog_ne : Real.log (opt / σSq) ≠ 0 := by
      intro h0
      rcases Real.log_eq_zero.mp h0 with h | h | h
      · linarith
      · exact absurd h hu_ne
      · linarith
    have hlog_lt : Real.log (opt / σSq) + 1 - opt / σSq < 0 := by
      have h1 := Real.add_one_lt_exp hlog_ne
      rw [Real.exp_log hu] at h1
      linarith
    exact mul_lt_of_lt_one_right hopt_val_pos
      (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (by positivity) hlog_lt))

/-- **Unique global MMLE optimality for the cell-product marginal likelihood**: when total count
$n = \sum_j |I_j| > 0$ and total $\mathrm{RSS} > 0$, the full product marginal likelihood
attains its strict unique global maximum on $(0, \infty)$ at $\hat{\sigma}^2 = \mathrm{RSS} / n$. -/
theorem prod_normalCellMarginalConst_strictMax {α J : Type*} [Fintype J]
    (I : J → Finset α) (y : α → ℝ) (ζ lamSq : J → ℝ) (hlam : ∀ j, 0 < lamSq j)
    (hn : 0 < ∑ j : J, (I j).card)
    (hRSS : 0 < ∑ j : J, normalCellRSS (I j) y (ζ j) (lamSq j)) :
    let n : ℝ := ((∑ j : J, (I j).card : ℕ) : ℝ)
    let RSS : ℝ := ∑ j : J, normalCellRSS (I j) y (ζ j) (lamSq j)
    (∀ σSq ∈ Set.Ioi (0 : ℝ),
      ∏ j : J, normalCellMarginalConst (I j) y (ζ j) (lamSq j) σSq ≤
        ∏ j : J, normalCellMarginalConst (I j) y (ζ j) (lamSq j) (RSS / n)) ∧
    (∀ σSq ∈ Set.Ioi (0 : ℝ), σSq ≠ RSS / n →
      ∏ j : J, normalCellMarginalConst (I j) y (ζ j) (lamSq j) σSq <
        ∏ j : J, normalCellMarginalConst (I j) y (ζ j) (lamSq j) (RSS / n)) := by
  intro n RSS
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hopt_pos : 0 < RSS / n := div_pos hRSS hn_pos
  set A : ℝ := (2 * Real.pi) ^ (-n / 2) *
    ∏ j : J, (1 + lamSq j * ((I j).card : ℝ)) ^ (-(1 : ℝ) / 2)
  have hA_pos : 0 < A := by
    have hprod : 0 < ∏ j : J, (1 + lamSq j * ((I j).card : ℝ)) ^ (-(1 : ℝ) / 2) :=
      Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (by have := hlam j; positivity) _
    positivity
  obtain ⟨hle, hlt⟩ := mmle_sigmaSq_unique_max hn_pos hRSS
  refine ⟨fun σSq hσ ↦ ?_, fun σSq hσ hne ↦ ?_⟩
  · rw [prod_normalCellMarginalConst_eq_of_pos I y ζ lamSq hσ,
      prod_normalCellMarginalConst_eq_of_pos I y ζ lamSq hopt_pos]
    exact mul_le_mul_of_nonneg_left (hle σSq hσ) hA_pos.le
  · rw [prod_normalCellMarginalConst_eq_of_pos I y ζ lamSq hσ,
      prod_normalCellMarginalConst_eq_of_pos I y ζ lamSq hopt_pos]
    exact mul_lt_mul_of_pos_left (hlt σSq hσ hne) hA_pos

end NormalInvGammaCell

/-! ### Concrete nontrivial non-vacuity witnesses -/

section NontrivialWitnesses

/-- Concrete nontrivial immersion posterior and quantile witness on `Fin 2 → ℝ` embedded into
`EuclideanSpace ℝ (Fin 2)`: independent standard Gaussian coordinates push forward under
$c \mapsto (c_0, c_0 + c_1)$ to a probability law whose second-coordinate evaluation has exact
law $\mathrm{N}(0, 2)$, median $0$, strict equal-tailed quantile gap, exact $1/2$ credible mass,
and `IsCredibleSet` certification. -/
theorem exists_immersionPosterior_quantile_witness :
    let πpost : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    let ι : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
      fun c ↦ WithLp.toLp 2 ![c 0, c 0 + c 1]
    let eval : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1
    let post : Kernel Unit (EuclideanSpace ℝ (Fin 2)) :=
      Kernel.const Unit (immersionPosterior ι πpost)
    IsProbabilityMeasure (immersionPosterior ι πpost) ∧
      evalLaw eval (immersionPosterior ι πpost) = gaussianReal 0 2 ∧
      evalQuantile eval (immersionPosterior ι πpost) (1 / 2) = 0 ∧
      evalQuantile eval (immersionPosterior ι πpost) (1 / 4) <
        evalQuantile eval (immersionPosterior ι πpost) (3 / 4) ∧
      (evalLaw eval (immersionPosterior ι πpost)).real
          (Set.Icc (evalQuantile eval (immersionPosterior ι πpost) (1 / 4))
            (evalQuantile eval (immersionPosterior ι πpost) (3 / 4))) = 1 / 2 ∧
      IsCredibleSet (Measure.dirac ()) (post.map eval) (1 / 2)
        (fun _ ↦ Set.Iic (evalQuantile eval (immersionPosterior ι πpost) (1 / 2))) := by
  intro πpost ι eval post
  have hι_meas : Measurable ι :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦ by
      fin_cases i <;> fun_prop)
  have heval_meas : Measurable eval := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
  have hprob : IsProbabilityMeasure (immersionPosterior ι πpost) :=
    isProbabilityMeasure_immersionPosterior hι_meas.aemeasurable
  have hlaw_fn : ∀ c : Fin 2 → ℝ, eval (ι c) = ∑ j : Fin 2, (1 : ℝ) * c j := fun c ↦ by
    simp [eval, ι, Fin.sum_univ_two]
  have hlaw : evalLaw eval (immersionPosterior ι πpost) = gaussianReal 0 2 := by
    have h := evalLaw_immersionPosterior_pi_gaussianReal (ι := ι) (fun _ ↦ 0) (fun _ ↦ 1)
      (fun _ ↦ 1) heval_meas.aemeasurable hι_meas.aemeasurable hlaw_fn
    have hmean : (∑ _ : Fin 2, (1 : ℝ) * 0) = 0 := by simp
    have hvar : (∑ _ : Fin 2, ⟨(1 : ℝ) ^ 2, sq_nonneg _⟩ * (1 : ℝ≥0)) = 2 :=
      NNReal.coe_injective (by
        rw [Fin.sum_univ_two, NNReal.coe_add, NNReal.coe_two]
        change (1 : ℝ) ^ 2 * 1 + (1 : ℝ) ^ 2 * 1 = 2
        norm_num)
    rw [hmean, hvar] at h
    exact h
  have hv2 : (2 : ℝ≥0) ≠ 0 := by norm_num
  have hnoatom : NullSingletonClass (evalLaw eval (immersionPosterior ι πpost)) := by
    rw [hlaw]; exact nullSingletonClass_gaussianReal hv2
  have hcont : Continuous (cdf (evalLaw eval (immersionPosterior ι πpost))) := by
    have _ : IsProbabilityMeasure (evalLaw eval (immersionPosterior ι πpost)) :=
      isProbabilityMeasure_evalLaw heval_meas.aemeasurable
    have _ := hnoatom
    exact Measure.continuous_cdf_of_noAtoms _
  have hneg_inv : (gaussianReal 0 2).map (fun x ↦ -x) = gaussianReal 0 2 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 2)
  have hcdf_zero : cdf (evalLaw eval (immersionPosterior ι πpost)) 0 = 1 / 2 := by
    rw [hlaw, cdf_eq_real]
    have h1 : (gaussianReal 0 2).real (Set.Iic 0) = (gaussianReal 0 2).real (Set.Ici 0) := by
      rw [Measure.real, Measure.real]
      nth_rw 1 [← hneg_inv, Measure.map_apply measurable_neg measurableSet_Iic]
      congr 2; ext x; simp
    have h0_null : (gaussianReal 0 2) {0} = 0 :=
      @measure_singleton _ _ _ (nullSingletonClass_gaussianReal (μ := 0) hv2) 0
    have hIci_eq : (gaussianReal 0 2).real (Set.Ici 0) = (gaussianReal 0 2).real (Set.Ioi 0) := by
      have hmr := measureReal_sdiff (Set.Ioi_subset_Ici_self (a := (0 : ℝ))) measurableSet_Ioi
        (μ := gaussianReal 0 2)
      rw [show Set.Ici (0 : ℝ) \ Set.Ioi 0 = {0} by ext x; simp [le_antisymm_iff],
        Measure.real, h0_null, ENNReal.toReal_zero] at hmr
      linarith
    have hsum := probReal_add_probReal_compl (μ := gaussianReal 0 2) (s := Set.Iic (0 : ℝ))
      measurableSet_Iic
    rw [show (Set.Iic (0 : ℝ))ᶜ = Set.Ioi 0 by ext x; simp] at hsum
    linarith
  have hmono_cdf : StrictMonoOn (cdf (evalLaw eval (immersionPosterior ι πpost)))
      (cdf (evalLaw eval (immersionPosterior ι πpost)) ⁻¹' Set.Ioo 0 1) := by
    rw [hlaw]
    intro x _ y _ hxy
    have hpos : 0 < (gaussianReal 0 2) (Set.Ioc x y) := by
      have hpos_int : 0 < ∫ t in Set.Ioc x y, gaussianPDFReal 0 2 t := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae
          (ae_of_all _ fun t ↦ gaussianPDFReal_nonneg 0 2 t)
          (integrable_gaussianPDFReal 0 2).integrableOn,
          show Function.support (gaussianPDFReal 0 2) = Set.univ by
            ext t; simp [(gaussianPDFReal_pos 0 2 t hv2).ne'],
          Set.univ_inter, Real.volume_Ioc]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)
      have h_eq := gaussianReal_apply_eq_integral 0 hv2 (Set.Ioc x y)
      rw [gaussianReal_apply 0 hv2 (Set.Ioc x y)] at h_eq ⊢
      exact h_eq.symm ▸ ENNReal.ofReal_pos.mpr hpos_int
    exact (Measure.measure_Ioc_pos_iff_cdf_lt _).mp hpos
  have hmed : evalQuantile eval (immersionPosterior ι πpost) (1 / 2) = 0 := by
    rw [evalQuantile_def]; exact Measure.quantile_eq_of_cdf_eq _ hmono_cdf hcdf_zero (by norm_num)
  have hgap : evalQuantile eval (immersionPosterior ι πpost) (1 / 4) <
      evalQuantile eval (immersionPosterior ι πpost) (3 / 4) :=
    Measure.strictMonoOn_quantile _ hcont ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  have hmass : (evalLaw eval (immersionPosterior ι πpost)).real
      (Set.Icc (evalQuantile eval (immersionPosterior ι πpost) (1 / 4))
        (evalQuantile eval (immersionPosterior ι πpost) (3 / 4))) = 1 / 2 := by
    have h := evalLaw_Icc_quantile_eq_of_continuous_cdf heval_meas.aemeasurable hcont
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num,
      show 1 - (1 / 4 : ℝ) = 3 / 4 by norm_num,
      show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num] at h
    exact h
  have hcred : IsCredibleSet (Measure.dirac ()) (post.map eval) (1 / 2)
      (fun _ ↦ Set.Iic (evalQuantile eval (immersionPosterior ι πpost) (1 / 2))) := by
    have h := evalQuantile_Iic_isCredibleSet (Measure.dirac ()) post heval_meas
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] at h
    exact h
  exact ⟨hprob, hlaw, hmed, hgap, hmass, hcred⟩

/-- Concrete nontrivial two-cell Normal--Inverse-Gamma conjugacy witness with one nonempty cell
($y_0 = 1, y_1 = 3$) and one empty cell ($I_1 = \emptyset$): verifies positive cell residual sum
of squares, exact Gibbs posterior Gaussian conjugacy on both cells, exact Inverse-Gamma variance
posterior updating, and strict MMLE variance optimality at $\hat{\sigma}^2 = 7/3$. -/
theorem exists_normalCellConjugacy_witness :
    let I : Fin 2 → Finset (Fin 2) := fun j ↦ if j = 0 then Finset.univ else ∅
    let y : Fin 2 → ℝ := ![1, 3]
    let ζ : Fin 2 → ℝ := ![0, 5]
    let lamSq : Fin 2 → ℝ := ![1, 2]
    normalCellRSS (I 0) y (ζ 0) (lamSq 0) = 14 / 3 ∧
      normalCellRSS (I 1) y (ζ 1) (lamSq 1) = 0 ∧
      gibbsPosterior (gaussianReal (ζ 0) (1 * lamSq 0).toNNReal)
          (fun θ ↦ (1 / (2 * 1)) * ∑ i ∈ I 0, (y i - θ) ^ 2) =
        gaussianReal (4 / 3) (1 / 3 : ℝ).toNNReal ∧
      gibbsPosterior (gaussianReal (ζ 1) (1 * lamSq 1).toNNReal)
          (fun θ ↦ (1 / (2 * 1)) * ∑ i ∈ I 1, (y i - θ) ^ 2) =
        gaussianReal 5 2 ∧
      weightedGibbsPosterior (inverseGammaMeasure 2 1)
          (fun σSq ↦ ∏ j : Fin 2, normalCellMarginalConst (I j) y (ζ j) (lamSq j) σSq)
          (fun _ ↦ 0) =
        inverseGammaMeasure 3 (10 / 3) ∧
      ∏ j : Fin 2, normalCellMarginalConst (I j) y (ζ j) (lamSq j) 1 <
        ∏ j : Fin 2, normalCellMarginalConst (I j) y (ζ j) (lamSq j) (7 / 3) := by
  intro I y ζ lamSq
  have hI0 : I 0 = Finset.univ := rfl
  have hI1 : I 1 = ∅ := rfl
  have hrss0 : normalCellRSS (I 0) y (ζ 0) (lamSq 0) = 14 / 3 := by
    rw [normalCellRSS_def, hI0, Fin.sum_univ_two, Fin.sum_univ_two, Finset.card_univ,
      Fintype.card_fin]
    norm_num [y, ζ, lamSq]
  have hrss1 : normalCellRSS (I 1) y (ζ 1) (lamSq 1) = 0 := by
    rw [hI1, normalCellRSS_empty]
  have hlam : ∀ j : Fin 2, 0 < lamSq j := fun j ↦ by
    fin_cases j <;> norm_num [lamSq]
  have hconj0 : gibbsPosterior (gaussianReal (ζ 0) (1 * lamSq 0).toNNReal)
      (fun θ ↦ (1 / (2 * 1)) * ∑ i ∈ I 0, (y i - θ) ^ 2) =
      gaussianReal (4 / 3) (1 / 3 : ℝ).toNNReal := by
    rw [gibbsPosterior_gaussianReal_sumSq_eq (I 0) y (ζ 0) zero_lt_one (hlam 0)]
    congr 1
    · rw [normalCellConjMean_def, hI0, Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin]
      norm_num [y, ζ, lamSq]
    · rw [normalCellConjVar_def, hI0, Finset.card_univ, Fintype.card_fin]
      norm_num [lamSq]
  have hconj1 : gibbsPosterior (gaussianReal (ζ 1) (1 * lamSq 1).toNNReal)
      (fun θ ↦ (1 / (2 * 1)) * ∑ i ∈ I 1, (y i - θ) ^ 2) =
      gaussianReal 5 2 := by
    rw [gibbsPosterior_gaussianReal_sumSq_eq (I 1) y (ζ 1) zero_lt_one (hlam 1)]
    rw [hI1, Finset.sum_empty, Finset.card_empty,
      normalCellConjMean_zero_of_ne_zero (ζ 1) (hlam 1).ne',
      normalCellConjVar_zero_of_ne_zero 1 (hlam 1).ne']
    norm_num [ζ, lamSq]
  have hn_eq : ∑ j : Fin 2, (I j).card = 2 := by
    simp [Fin.sum_univ_two, hI0, hI1]
  have hRSS_eq : ∑ j : Fin 2, normalCellRSS (I j) y (ζ j) (lamSq j) = 14 / 3 := by
    rw [Fin.sum_univ_two, hrss0, hrss1, add_zero]
  have hpost : weightedGibbsPosterior (inverseGammaMeasure 2 1)
      (fun σSq ↦ ∏ j : Fin 2, normalCellMarginalConst (I j) y (ζ j) (lamSq j) σSq)
      (fun _ ↦ 0) = inverseGammaMeasure 3 (10 / 3) := by
    rw [weightedPosterior_inverseGamma_gaussian I y ζ lamSq
      (by norm_num : (0 : ℝ) < 2) zero_lt_one hlam, hn_eq, hRSS_eq]
    norm_num
  have hmmle : ∏ j : Fin 2, normalCellMarginalConst (I j) y (ζ j) (lamSq j) 1 <
      ∏ j : Fin 2, normalCellMarginalConst (I j) y (ζ j) (lamSq j) (7 / 3) := by
    have hn_pos : 0 < ∑ j : Fin 2, (I j).card := by rw [hn_eq]; norm_num
    have hRSS_pos : 0 < ∑ j : Fin 2, normalCellRSS (I j) y (ζ j) (lamSq j) := by
      rw [hRSS_eq]; norm_num
    have hmax := (prod_normalCellMarginalConst_strictMax I y ζ lamSq hlam hn_pos hRSS_pos).2
      1 (by norm_num) (by rw [hn_eq, hRSS_eq]; norm_num)
    simpa [hn_eq, hRSS_eq, show (14 / 3 : ℝ) / 2 = 7 / 3 by norm_num] using hmax
  exact ⟨hrss0, hrss1, hconj0, hconj1, hpost, hmmle⟩

end NontrivialWitnesses

end ProbabilityTheory
