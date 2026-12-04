module

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
public import TauCeti.Probability.Kernel.PMF

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# General-Space Rate-Distortion Theory via Markov Kernels

Rate-distortion function $\mathfrak{RD}(D; \mu, d)$ on arbitrary measurable spaces $\alpha$ and
reproduction spaces $\beta$ via Markov kernels $\kappa : \alpha \leadsto \beta$, together with
product-kernel tensorization, data-processing contraction, rate-distortion dimension, and a
binary symmetric source Hamming distortion benchmark on `Bool`.

## Main declarations (`InformationTheory.*`)

- `rdFeasibleKernels`, `rdFeasibleKernels_def`, `mem_rdFeasibleKernels_iff`,
  `rdFeasibleKernels_mono`: distortion-constrained Markov kernels
  $\{\kappa : \alpha \leadsto \beta \mid \mathbb{E}_{\mu \otimes_m \kappa}[d] \le D\}$.
- `channelRateDistortion`, `channelRateDistortion_def`, `channelRateDistortion_antitone`,
  `channelRateDistortion_le_of_mem_rdFeasibleKernels`, `le_channelRateDistortion`,
  `channelRateDistortion_eq_top_iff`, `channelRateDistortion_eq_zero_of_const_le`,
  `channelRateDistortion_le_of_le`: extended-real rate-distortion infimum
  $\mathfrak{RD}(D; \mu, d) \in [0, \infty]$ and monotonicity/zero-rate bounds.
- `channelMutualInfo_comap_eq`, `channelRateDistortion_comp_sub_le`,
  `channelRateDistortion_comp_le`: data-processing equality for input-factoring kernels and
  distortion transfer for `channelRateDistortion`.
- `piMarkovKernel`, `piMarkovKernel_apply`, `isMarkovKernel_piMarkovKernel`,
  `channelMutualInfo_piMarkovKernel_le`, `channelRateDistortion_pi_sum_le`: finite product
  Markov kernel construction and coordinatewise subadditivity of mutual information and
  `channelRateDistortion` under additive distortions.
- `rateDistortionDim`, `rateDistortionDim_def`, `rateDistortionDim_le_of_eventually`:
  Kawabata–Dembo rate-distortion dimension $\limsup_{\varepsilon \to 0^+}
  \mathfrak{RD}(\varepsilon; \mu, d) / \log(1/\varepsilon)$.
- `exists_bool_channelRateDistortion_strict_separation`: binary symmetric source Hamming
  distortion benchmark on `Bool`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Feasible Markov kernels and general-space rate-distortion -/

section GeneralRateDistortion

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The set of Markov kernels $\kappa : \alpha \leadsto \beta$ whose expected distortion under
$\mu \otimes_m \kappa$ is integrable and at most $D$. -/
@[expose] def rdFeasibleKernels (μ : Measure α) (d : α → β → ℝ) (D : ℝ) : Set (Kernel α β) :=
  {κ : Kernel α β | IsMarkovKernel κ ∧ Integrable (fun p : α × β ↦ d p.1 p.2) (μ ⊗ₘ κ) ∧
    ∫ p : α × β, d p.1 p.2 ∂(μ ⊗ₘ κ) ≤ D}

/-- Definitional unfolding of `rdFeasibleKernels`. -/
theorem rdFeasibleKernels_def (μ : Measure α) (d : α → β → ℝ) (D : ℝ) :
    rdFeasibleKernels μ d D =
      {κ : Kernel α β | IsMarkovKernel κ ∧ Integrable (fun p : α × β ↦ d p.1 p.2) (μ ⊗ₘ κ) ∧
        ∫ p : α × β, d p.1 p.2 ∂(μ ⊗ₘ κ) ≤ D} :=
  rfl

/-- Membership characterization for `rdFeasibleKernels`. -/
@[simp]
theorem mem_rdFeasibleKernels_iff {μ : Measure α} {d : α → β → ℝ} {D : ℝ} {κ : Kernel α β} :
    κ ∈ rdFeasibleKernels μ d D ↔
      IsMarkovKernel κ ∧ Integrable (fun p : α × β ↦ d p.1 p.2) (μ ⊗ₘ κ) ∧
        ∫ p : α × β, d p.1 p.2 ∂(μ ⊗ₘ κ) ≤ D :=
  Iff.rfl

/-- Enlarging the distortion threshold enlarges `rdFeasibleKernels`. -/
theorem rdFeasibleKernels_mono (μ : Measure α) (d : α → β → ℝ) {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) :
    rdFeasibleKernels μ d D₁ ⊆ rdFeasibleKernels μ d D₂ :=
  fun _ ⟨hκ, hint, hle⟩ ↦ ⟨hκ, hint, hle.trans hD⟩

/-- The general-space **rate-distortion function** $\mathfrak{RD}(D; \mu, d) \in [0, \infty]$
of a source measure $\mu$ on $\alpha$ with distortion $d : \alpha \times \beta \to \mathbb{R}$,
defined as the infimum of $I(\mu, \kappa)$ over all Markov kernels in `rdFeasibleKernels`. -/
@[expose] def channelRateDistortion (μ : Measure α) (d : α → β → ℝ) (D : ℝ) : ℝ≥0∞ :=
  ⨅ κ ∈ rdFeasibleKernels μ d D, channelMutualInfo μ κ

/-- Definitional unfolding of `channelRateDistortion`. -/
theorem channelRateDistortion_def (μ : Measure α) (d : α → β → ℝ) (D : ℝ) :
    channelRateDistortion μ d D =
      ⨅ κ ∈ rdFeasibleKernels μ d D, channelMutualInfo μ κ :=
  rfl

/-- `channelRateDistortion μ d` is antitone in the distortion threshold `D`. -/
theorem channelRateDistortion_antitone (μ : Measure α) (d : α → β → ℝ) :
    Antitone (channelRateDistortion μ d) :=
  fun _ _ hD ↦ biInf_mono (rdFeasibleKernels_mono μ d hD)

/-- Any feasible Markov kernel upper-bounds `channelRateDistortion`. -/
theorem channelRateDistortion_le_of_mem_rdFeasibleKernels {μ : Measure α} {d : α → β → ℝ}
    {D : ℝ} {κ : Kernel α β} (hκ : κ ∈ rdFeasibleKernels μ d D) :
    channelRateDistortion μ d D ≤ channelMutualInfo μ κ :=
  iInf₂_le κ hκ

/-- Lower-bound introduction rule for `channelRateDistortion`. -/
theorem le_channelRateDistortion {μ : Measure α} {d : α → β → ℝ} {D : ℝ} {r : ℝ≥0∞}
    (hr : ∀ κ ∈ rdFeasibleKernels μ d D, r ≤ channelMutualInfo μ κ) :
    r ≤ channelRateDistortion μ d D :=
  le_iInf₂ hr

/-- `channelRateDistortion μ d D = ⊤` if and only if every feasible kernel has infinite
mutual information (in particular, when `rdFeasibleKernels μ d D = ∅`). -/
theorem channelRateDistortion_eq_top_iff (μ : Measure α) (d : α → β → ℝ) (D : ℝ) :
    channelRateDistortion μ d D = ⊤ ↔
      ∀ κ ∈ rdFeasibleKernels μ d D, channelMutualInfo μ κ = ⊤ := by
  simp only [channelRateDistortion_def, iInf_eq_top]

/-- If a deterministic constant reconstruction $b_0 \in \beta$ already achieves expected
distortion $\le D$, then `channelRateDistortion μ d D = 0`. -/
theorem channelRateDistortion_eq_zero_of_const_le [MeasurableSingletonClass β]
    {μ : Measure α} [IsProbabilityMeasure μ] {d : α → β → ℝ} {D : ℝ}
    (h : ∃ b₀ : β, Integrable (fun x ↦ d x b₀) μ ∧ ∫ x, d x b₀ ∂μ ≤ D) :
    channelRateDistortion μ d D = 0 := by
  rcases h with ⟨b₀, hint, hle⟩
  let κ₀ : Kernel α β := Kernel.const α (Measure.dirac b₀)
  have hcomp : μ ⊗ₘ κ₀ = μ.prod (Measure.dirac b₀) := Measure.compProd_const
  have hae : (fun p : α × β ↦ d p.1 p.2) =ᵐ[μ.prod (Measure.dirac b₀)]
      fun p : α × β ↦ d p.1 b₀ := by
    have hprod : ∀ᵐ p : α × β ∂(μ.prod (Measure.dirac b₀)), p.2 = b₀ := by
      have h0 : (μ.prod (Measure.dirac b₀)) {p : α × β | p.2 ≠ b₀} = 0 := by
        rw [show {p : α × β | p.2 ≠ b₀} = Set.univ ×ˢ ({b₀}ᶜ : Set β) by ext p; simp,
          Measure.prod_prod]
        simp
      exact ae_iff.2 h0
    filter_upwards [hprod] with p hp
    simp [hp]
  have hint_const : Integrable (fun p : α × β ↦ d p.1 b₀) (μ.prod (Measure.dirac b₀)) :=
    hint.comp_fst (Measure.dirac b₀)
  have hint_prod : Integrable (fun p : α × β ↦ d p.1 p.2) (μ ⊗ₘ κ₀) := by
    rw [hcomp]
    exact hint_const.congr hae.symm
  have hint_val : ∫ p : α × β, d p.1 p.2 ∂(μ ⊗ₘ κ₀) = ∫ x, d x b₀ ∂μ := by
    rw [hcomp, integral_congr_ae hae, integral_prod _ hint_const]
    simp
  have hmem : κ₀ ∈ rdFeasibleKernels μ d D :=
    ⟨inferInstance, hint_prod, hint_val ▸ hle⟩
  refine le_antisymm ?_ bot_le
  calc channelRateDistortion μ d D
      ≤ channelMutualInfo μ κ₀ := channelRateDistortion_le_of_mem_rdFeasibleKernels hmem
    _ = 0 := channelMutualInfo_const μ (Measure.dirac b₀)

/-- Pointwise smaller distortions yield smaller rate-distortion functions when integrability is
preserved. -/
theorem channelRateDistortion_le_of_le (μ : Measure α) {d₁ d₂ : α → β → ℝ} {D : ℝ}
    (hd : ∀ x y, d₁ x y ≤ d₂ x y)
    (hint : ∀ κ : Kernel α β, IsMarkovKernel κ →
      Integrable (fun p : α × β ↦ d₂ p.1 p.2) (μ ⊗ₘ κ) →
      Integrable (fun p : α × β ↦ d₁ p.1 p.2) (μ ⊗ₘ κ)) :
    channelRateDistortion μ d₁ D ≤ channelRateDistortion μ d₂ D := by
  refine le_channelRateDistortion fun κ ⟨hκ, hi₂, hle⟩ ↦ ?_
  have hi₁ := hint κ hκ hi₂
  refine channelRateDistortion_le_of_mem_rdFeasibleKernels ⟨hκ, hi₁, ?_⟩
  exact (integral_mono hi₁ hi₂ fun p ↦ hd p.1 p.2).trans hle

end GeneralRateDistortion

/-! ### Data processing and distortion transfer -/

section DataProcessing

variable {α β γ δ : Type*}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]

private lemma compProd_comap_map_prodMap {μ : Measure α} [IsFiniteMeasure μ]
    (κ : Kernel γ δ) [IsMarkovKernel κ] {f : α → γ} (hf : Measurable f) :
    (μ ⊗ₘ (κ.comap f hf)).map (Prod.map f id) = (μ.map f) ⊗ₘ κ := by
  have : IsFiniteMeasure ((μ ⊗ₘ (κ.comap f hf)).map (Prod.map f id)) := inferInstance
  have : IsFiniteMeasure ((μ.map f) ⊗ₘ κ) := inferInstance
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply (hf.prodMap measurable_id) (hs.prod ht),
    show Prod.map f id ⁻¹' (s ×ˢ t) = (f ⁻¹' s) ×ˢ t by ext ⟨a, y⟩; simp,
    Measure.compProd_apply_prod (hf hs) ht,
    Measure.compProd_apply_prod hs ht,
    ← lintegral_indicator (hf hs),
    ← lintegral_indicator hs,
    lintegral_map ((κ.measurable_coe ht).indicator hs) hf]
  rfl

private lemma compProd_map_eq_map_prodMap {μ : Measure α} [IsFiniteMeasure μ]
    (κ : Kernel α δ) [IsMarkovKernel κ] {g : δ → β} (hg : Measurable g) :
    μ ⊗ₘ (κ.map g) = (μ ⊗ₘ κ).map (Prod.map id g) := by
  have : IsFiniteMeasure ((μ ⊗ₘ κ).map (Prod.map id g)) := inferInstance
  have : IsFiniteMeasure (μ ⊗ₘ (κ.map g)) := inferInstance
  symm
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply (measurable_id.prodMap hg) (hs.prod ht),
    show Prod.map id g ⁻¹' (s ×ˢ t) = s ×ˢ (g ⁻¹' t) by ext ⟨a, y⟩; simp,
    Measure.compProd_apply_prod hs (hg ht),
    Measure.compProd_apply_prod hs ht]
  refine setLIntegral_congr_fun hs fun a _ ↦ ?_
  rw [Kernel.map_apply' _ hg a ht]

/-- Pulling back a Markov kernel along a measurable factor $f : \alpha \to \gamma$ preserves
channel mutual information: $I(\mu, \kappa \circ f) = I(f_\# \mu, \kappa)$. -/
theorem channelMutualInfo_comap_eq
    [MeasurableSpace.CountableOrCountablyGenerated α δ]
    [MeasurableSpace.CountableOrCountablyGenerated γ δ]
    {μ : Measure α} [IsProbabilityMeasure μ] (κ : Kernel γ δ) [IsMarkovKernel κ]
    {f : α → γ} (hf : Measurable f) :
    channelMutualInfo μ (κ.comap f hf) = channelMutualInfo (μ.map f) κ := by
  let κ₁ : Kernel α δ := κ.comap f hf
  have hκ₁ : IsMarkovKernel κ₁ := inferInstance
  have hcomp₁ : (μ ⊗ₘ κ₁).map (Prod.map f id) = (μ.map f) ⊗ₘ κ :=
    compProd_comap_map_prodMap κ hf
  have hsnd : κ₁ ∘ₘ μ = κ ∘ₘ (μ.map f) := by
    calc κ₁ ∘ₘ μ = (μ ⊗ₘ κ₁).snd := (Measure.snd_compProd μ κ₁).symm
      _ = ((μ ⊗ₘ κ₁).map (Prod.map f id)).snd := by
          rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd (hf.prodMap measurable_id)]
          rfl
      _ = ((μ.map f) ⊗ₘ κ).snd := by rw [hcomp₁]
      _ = κ ∘ₘ (μ.map f) := Measure.snd_compProd (μ.map f) κ
  have hm : Measurable fun z : γ ↦ klDiv (κ z) (κ₁ ∘ₘ μ) := by
    simpa only [Kernel.const_apply] using
      Kernel.measurable_klDiv κ (Kernel.const γ (κ₁ ∘ₘ μ))
  rw [channelMutualInfo_eq_lintegral_klDiv, channelMutualInfo_eq_lintegral_klDiv, ← hsnd]
  change ∫⁻ x, klDiv (κ (f x)) (κ₁ ∘ₘ μ) ∂μ = ∫⁻ x, klDiv (κ x) (κ₁ ∘ₘ μ) ∂(μ.map f)
  exact (lintegral_map hm hf).symm

/-- **Distortion-transfer data processing**: if `f : α → γ` and `g : δ → β` are measurable,
`e : α → ℝ` is `μ`-integrable with `∫ e ∂μ ≤ η`, `|d a (g y) - d' (f a) y| ≤ e a`, and `d`
is measurable, then `channelRateDistortion μ d D ≤ channelRateDistortion (μ.map f) d' (D - η)`. -/
theorem channelRateDistortion_comp_sub_le
    [MeasurableSpace.CountableOrCountablyGenerated α δ]
    [MeasurableSpace.CountableOrCountablyGenerated γ δ]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {d : α → β → ℝ} (hd_meas : Measurable (Function.uncurry d))
    {d' : γ → δ → ℝ} {f : α → γ} (hf : Measurable f) {g : δ → β} (hg : Measurable g)
    {e : α → ℝ} (he : Integrable e μ) {η D : ℝ} (hη : ∫ a, e a ∂μ ≤ η)
    (hdiff : ∀ a y, |d a (g y) - d' (f a) y| ≤ e a) :
    channelRateDistortion μ d D ≤ channelRateDistortion (μ.map f) d' (D - η) := by
  refine le_channelRateDistortion fun κ ⟨hκ, hi', hle'⟩ ↦ ?_
  let κ₁ : Kernel α δ := κ.comap f hf
  let κ₂ : Kernel α β := κ₁.map g
  have hκ₁ : IsMarkovKernel κ₁ := inferInstance
  have hκ₂ : IsMarkovKernel κ₂ := Kernel.IsMarkovKernel.map κ₁ hg
  have hcomp₁ : (μ ⊗ₘ κ₁).map (Prod.map f id) = (μ.map f) ⊗ₘ κ :=
    compProd_comap_map_prodMap κ hf
  have hcomp₂ : μ ⊗ₘ κ₂ = (μ ⊗ₘ κ₁).map (Prod.map id g) :=
    compProd_map_eq_map_prodMap κ₁ hg
  have hi_pull : Integrable (fun p : α × δ ↦ d' (f p.1) p.2) (μ ⊗ₘ κ₁) := by
    rw [← hcomp₁] at hi'
    exact hi'.comp_aemeasurable (hf.prodMap measurable_id).aemeasurable
  have hi'_map : Integrable (fun q : γ × δ ↦ d' q.1 q.2) ((μ ⊗ₘ κ₁).map (Prod.map f id)) :=
    hcomp₁ ▸ hi'
  have hint_pull : ∫ p : α × δ, d' (f p.1) p.2 ∂(μ ⊗ₘ κ₁) =
      ∫ q : γ × δ, d' q.1 q.2 ∂((μ.map f) ⊗ₘ κ) := by
    rw [← hcomp₁, integral_map (hf.prodMap measurable_id).aemeasurable hi'_map.aestronglyMeasurable]
    rfl
  have hfst_map : (μ ⊗ₘ κ₁).map Prod.fst = μ := by
    rw [← Measure.fst, Measure.fst_compProd]
  have he_map : Integrable e ((μ ⊗ₘ κ₁).map Prod.fst) := by rwa [hfst_map]
  have he_prod : Integrable (fun p : α × δ ↦ e p.1) (μ ⊗ₘ κ₁) :=
    he_map.comp_aemeasurable measurable_fst.aemeasurable
  have hint_e_prod : ∫ p : α × δ, e p.1 ∂(μ ⊗ₘ κ₁) = ∫ a, e a ∂μ := by
    calc ∫ p : α × δ, e p.1 ∂(μ ⊗ₘ κ₁)
        = ∫ a, e a ∂((μ ⊗ₘ κ₁).map Prod.fst) :=
            (integral_map measurable_fst.aemeasurable he_map.aestronglyMeasurable).symm
      _ = ∫ a, e a ∂μ := by rw [hfst_map]
  have hbound : Integrable (fun p : α × δ ↦ |d' (f p.1) p.2| + e p.1) (μ ⊗ₘ κ₁) :=
    hi_pull.abs.add he_prod
  have haesm_dg : AEStronglyMeasurable (fun p : α × δ ↦ d p.1 (g p.2)) (μ ⊗ₘ κ₁) :=
    (hd_meas.comp (measurable_fst.prodMk (hg.comp measurable_snd))).aestronglyMeasurable
  have hi_dg : Integrable (fun p : α × δ ↦ d p.1 (g p.2)) (μ ⊗ₘ κ₁) := by
    refine hbound.mono haesm_dg (Eventually.of_forall fun p ↦ ?_)
    have h0 : 0 ≤ e p.1 := (abs_nonneg _).trans (hdiff p.1 p.2)
    have hle1 : |d p.1 (g p.2)| ≤ |d' (f p.1) p.2| + e p.1 := by
      have := abs_add_le (d p.1 (g p.2) - d' (f p.1) p.2) (d' (f p.1) p.2)
      have heq : (d p.1 (g p.2) - d' (f p.1) p.2) + d' (f p.1) p.2 = d p.1 (g p.2) := by ring
      rw [heq] at this
      linarith [hdiff p.1 p.2]
    have hnn : 0 ≤ |d' (f p.1) p.2| + e p.1 := add_nonneg (abs_nonneg _) h0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hle1
  have haesm_d : AEStronglyMeasurable (fun q : α × β ↦ d q.1 q.2)
      ((μ ⊗ₘ κ₁).map (Prod.map id g)) :=
    hd_meas.aestronglyMeasurable
  have hi_d₂ : Integrable (fun q : α × β ↦ d q.1 q.2) (μ ⊗ₘ κ₂) := by
    rw [hcomp₂]
    exact (integrable_map_measure haesm_d (measurable_id.prodMap hg).aemeasurable).2 hi_dg
  have hint_d₂ : ∫ q : α × β, d q.1 q.2 ∂(μ ⊗ₘ κ₂) ≤ D := by
    rw [hcomp₂, integral_map (measurable_id.prodMap hg).aemeasurable haesm_d]
    have hpt : ∀ p : α × δ, d p.1 (g p.2) ≤ d' (f p.1) p.2 + e p.1 := fun p ↦ by
      linarith [(abs_sub_le_iff.1 (hdiff p.1 p.2)).1]
    calc ∫ p : α × δ, d p.1 (g p.2) ∂(μ ⊗ₘ κ₁)
        ≤ ∫ p : α × δ, (d' (f p.1) p.2 + e p.1) ∂(μ ⊗ₘ κ₁) :=
          integral_mono hi_dg (hi_pull.add he_prod) hpt
      _ = ∫ p : α × δ, d' (f p.1) p.2 ∂(μ ⊗ₘ κ₁) + ∫ p : α × δ, e p.1 ∂(μ ⊗ₘ κ₁) :=
          integral_add hi_pull he_prod
      _ ≤ (D - η) + η := add_le_add (hint_pull ▸ hle') (hint_e_prod ▸ hη)
      _ = D := sub_add_cancel D η
  have hmem : κ₂ ∈ rdFeasibleKernels μ d D := ⟨hκ₂, hi_d₂, hint_d₂⟩
  calc channelRateDistortion μ d D
      ≤ channelMutualInfo μ κ₂ := channelRateDistortion_le_of_mem_rdFeasibleKernels hmem
    _ = mutualInfo ((μ ⊗ₘ κ₁).map (Prod.map id g)) := by rw [channelMutualInfo_def, hcomp₂]
    _ ≤ mutualInfo (μ ⊗ₘ κ₁) := mutualInfo_map_prodMap_le (μ ⊗ₘ κ₁) measurable_id hg
    _ = channelMutualInfo μ κ₁ := (channelMutualInfo_def μ κ₁).symm
    _ = channelMutualInfo (μ.map f) κ := channelMutualInfo_comap_eq κ hf

/-- Exact distortion pullback data processing for `channelRateDistortion`. -/
theorem channelRateDistortion_comp_le
    [MeasurableSpace.CountableOrCountablyGenerated α δ]
    [MeasurableSpace.CountableOrCountablyGenerated γ δ]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {d : α → β → ℝ} (hd_meas : Measurable (Function.uncurry d))
    {d' : γ → δ → ℝ} {f : α → γ} (hf : Measurable f) {g : δ → β} (hg : Measurable g)
    (heq : ∀ a y, d a (g y) = d' (f a) y) (D : ℝ) :
    channelRateDistortion μ d D ≤ channelRateDistortion (μ.map f) d' D := by
  have he0 : Integrable (fun _ : α ↦ (0 : ℝ)) μ := integrable_const (0 : ℝ)
  have h := channelRateDistortion_comp_sub_le (d' := d') hd_meas hf hg he0 (η := 0) (D := D)
    (by simp) fun a y ↦ by simp [heq a y]
  simpa using h

end DataProcessing

/-! ### Product Markov kernels and coordinatewise tensorization -/

section ProductTensorization

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma lintegral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left h1, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Finite product of a family of Markov kernels `κ : ∀ i, Kernel α (β i)` on a shared base
space `α`: at each `a : α`, `piMarkovKernel κ a` is the product measure `Measure.pi (κ · a)`. -/
@[expose] def piMarkovKernel {ι : Type*} [Fintype ι] {α : Type*} {β : ι → Type*}
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel α (β i)) [∀ i, IsMarkovKernel (κ i)] : Kernel α (Π i, β i) where
  toFun a := Measure.pi (fun i ↦ κ i a)
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    let C : Set (Set (Π i, β i)) :=
      {s | ∃ t : ∀ i, Set (β i), (∀ i, MeasurableSet (t i)) ∧ s = Set.univ.pi t}
    have hgen : (MeasurableSpace.pi : MeasurableSpace (Π i, β i)) =
        MeasurableSpace.generateFrom C := by
      refine le_antisymm ?_ ?_
      · rw [MeasurableSpace.pi_eq_generateFrom_projections]
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨i, t, ht, rfl⟩
        refine MeasurableSpace.measurableSet_generateFrom ?_
        refine ⟨fun j ↦ if hji : j = i then hji ▸ t else Set.univ, fun j ↦ ?_, ?_⟩
        · by_cases hji : j = i
          · subst hji; simpa using ht
          · simp [hji]
        · ext x
          simp only [Set.mem_preimage, Set.mem_univ_pi]
          constructor
          · intro hxi j
            by_cases hji : j = i
            · subst hji; simpa using hxi
            · simp [hji]
          · intro h
            simpa using h i
      · refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨t, ht, rfl⟩
        exact MeasurableSet.univ_pi ht
    have hpi : IsPiSystem C := by
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ _
      exact ⟨fun i ↦ t₁ i ∩ t₂ i, fun i ↦ (ht₁ i).inter (ht₂ i), Set.pi_inter_distrib.symm⟩
    induction s, hs using MeasurableSpace.induction_on_inter hgen hpi with
    | empty => simp
    | basic s hsC =>
      rcases hsC with ⟨t, ht, rfl⟩
      simp_rw [Measure.pi_pi]
      exact Finset.measurable_prod _ fun i _ ↦ (κ i).measurable_coe (ht i)
    | compl s hs hm =>
      have hsub : (fun a ↦ Measure.pi (fun i ↦ κ i a) sᶜ) =
          fun a ↦ 1 - Measure.pi (fun i ↦ κ i a) s := by
        ext a
        rw [measure_compl hs (measure_ne_top _ _), measure_univ]
      rw [hsub]
      exact measurable_const.sub hm
    | iUnion f hdisj hf hm =>
      have heq : (fun a ↦ Measure.pi (fun i ↦ κ i a) (⋃ n, f n)) =
          fun a ↦ ∑' n, Measure.pi (fun i ↦ κ i a) (f n) := by
        ext a; exact measure_iUnion hdisj hf
      rw [heq]
      exact Measurable.tsum hm

/-- Evaluation of `piMarkovKernel` at `a : α`. -/
@[simp]
theorem piMarkovKernel_apply {ι : Type*} [Fintype ι] {α : Type*} {β : ι → Type*}
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel α (β i)) [∀ i, IsMarkovKernel (κ i)] (a : α) :
    piMarkovKernel κ a = Measure.pi (fun i ↦ κ i a) := rfl

/-- `piMarkovKernel κ` is a Markov kernel. -/
instance isMarkovKernel_piMarkovKernel {ι : Type*} [Fintype ι] {α : Type*} {β : ι → Type*}
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel α (β i)) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (piMarkovKernel κ) where
  isProbabilityMeasure a := by rw [piMarkovKernel_apply]; infer_instance

private lemma compProd_piMarkovKernel_map_eval {ι : Type*} [Fintype ι]
    {α β : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : Measure (Π i, α i)) [IsProbabilityMeasure μ]
    (κ : ∀ i, Kernel (α i) (β i)) [∀ i, IsMarkovKernel (κ i)] (i : ι) :
    (μ ⊗ₘ piMarkovKernel (fun j ↦ (κ j).comap (Function.eval j) (measurable_pi_apply j))).map
      (fun p ↦ (p.1 i, p.2 i)) = (μ.map (Function.eval i)) ⊗ₘ (κ i) := by
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  have hmeas_ev : Measurable (fun p : (Π j, α j) × (Π j, β j) ↦ (p.1 i, p.2 i)) :=
    (measurable_pi_apply i).comp measurable_fst |>.prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  rw [Measure.map_apply hmeas_ev (hs.prod ht),
    show (fun p : (Π j, α j) × (Π j, β j) ↦ (p.1 i, p.2 i)) ⁻¹' (s ×ˢ t) =
      (Function.eval i ⁻¹' s) ×ˢ (Function.eval i ⁻¹' t) by ext ⟨x, y⟩; simp,
    Measure.compProd_apply_prod (measurable_pi_apply i hs) (measurable_pi_apply i ht),
    Measure.compProd_apply_prod hs ht,
    ← lintegral_indicator (measurable_pi_apply i hs),
    ← lintegral_indicator hs,
    lintegral_map ((κ i).measurable_coe ht |>.indicator hs) (measurable_pi_apply i)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x i ∈ s
  · have hmem : x ∈ Function.eval i ⁻¹' s := hx
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hx, piMarkovKernel_apply]
    have hev := (measurePreserving_eval (fun j ↦
      ((κ j).comap (Function.eval j) (measurable_pi_apply j)) x) i).measure_preimage
        ht.nullMeasurableSet
    simpa [Kernel.comap_apply] using hev
  · have hnmem : x ∉ Function.eval i ⁻¹' s := hx
    rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hx]

/-- **Coordinatewise mutual-information subadditivity** for product Markov kernels on finite
product spaces: applying `κ i` independently to each coordinate `x i` of `x ~ μ` satisfies
$I(\mu, \kappa_\Pi) \le \sum_i I(\mu_i, \kappa_i)$. -/
theorem channelMutualInfo_piMarkovKernel_le {ι : Type*} [Fintype ι]
    {α β : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    [∀ i, MeasurableSpace.CountableOrCountablyGenerated (α i) (β i)]
    [MeasurableSpace.CountableOrCountablyGenerated (Π i, α i) (Π i, β i)]
    (μ : Measure (Π i, α i)) [IsProbabilityMeasure μ]
    (κ : ∀ i, Kernel (α i) (β i)) [∀ i, IsMarkovKernel (κ i)] :
    channelMutualInfo μ
      (piMarkovKernel (fun i ↦ (κ i).comap (Function.eval i) (measurable_pi_apply i))) ≤
      ∑ i : ι, channelMutualInfo (μ.map (Function.eval i)) (κ i) := by
  let κPi := piMarkovKernel (fun i ↦ (κ i).comap (Function.eval i) (measurable_pi_apply i))
  let ν : ∀ i, Measure (β i) := fun i ↦ (κ i) ∘ₘ (μ.map (Function.eval i))
  have hν : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ inferInstance
  have hpi_prob : IsProbabilityMeasure (Measure.pi ν) := inferInstance
  calc channelMutualInfo μ κPi
      = mutualInfo (μ ⊗ₘ κPi) := channelMutualInfo_def μ κPi
    _ ≤ klDiv (μ ⊗ₘ κPi) ((μ ⊗ₘ κPi).fst.prod (Measure.pi ν)) :=
        mutualInfo_le_klDiv_fst_prod (μ ⊗ₘ κPi) (Measure.pi ν)
    _ = klDiv (μ ⊗ₘ κPi) (μ ⊗ₘ Kernel.const (Π i, α i) (Measure.pi ν)) := by
        rw [Measure.fst_compProd, Measure.compProd_const]
    _ = ∫⁻ x, klDiv (κPi x) (Measure.pi ν) ∂μ := TauCeti.klDiv_compProd_right
    _ = ∫⁻ x, ∑ i : ι, klDiv (κ i (x i)) (ν i) ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        have hkl := klDiv_pi_eq_multiInfo_add_sum (Measure.pi fun i ↦ κ i (x i)) ν
        rw [multiInfo_pi, zero_add] at hkl
        have heval : ∀ i, (Measure.pi fun j ↦ κ j (x j)).map (Function.eval i) = κ i (x i) :=
          fun i ↦ (measurePreserving_eval (fun j ↦ κ j (x j)) i).map_eq
        simpa [κPi, heval] using hkl
    _ = ∑ i : ι, ∫⁻ x, klDiv (κ i (x i)) (ν i) ∂μ := by
        refine lintegral_finset_sum_fun Finset.univ fun i _ ↦ ?_
        have hm : Measurable fun z : α i ↦ klDiv (κ i z) (ν i) := by
          simpa only [Kernel.const_apply] using
            Kernel.measurable_klDiv (κ i) (Kernel.const (α i) (ν i))
        exact hm.comp (measurable_pi_apply i)
    _ = ∑ i : ι, ∫⁻ xᵢ, klDiv (κ i xᵢ) (ν i) ∂(μ.map (Function.eval i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hm : Measurable fun z : α i ↦ klDiv (κ i z) (ν i) := by
          simpa only [Kernel.const_apply] using
            Kernel.measurable_klDiv (κ i) (Kernel.const (α i) (ν i))
        exact (lintegral_map hm (measurable_pi_apply i)).symm
    _ = ∑ i : ι, channelMutualInfo (μ.map (Function.eval i)) (κ i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (channelMutualInfo_eq_lintegral_klDiv (μ.map (Function.eval i)) (κ i)).symm

/-- **Tensorization (subadditivity) of `channelRateDistortion`** across finite products under
additive single-letter distortion `∑ i, d i (x i) (y i)`. -/
theorem channelRateDistortion_pi_sum_le {ι : Type*} [Fintype ι]
    {α β : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    [∀ i, MeasurableSpace.CountableOrCountablyGenerated (α i) (β i)]
    [MeasurableSpace.CountableOrCountablyGenerated (Π i, α i) (Π i, β i)]
    (μ : Measure (Π i, α i)) [IsProbabilityMeasure μ]
    (d : ∀ i, α i → β i → ℝ) (D : ι → ℝ) :
    channelRateDistortion μ (fun (x : Π i, α i) (y : Π i, β i) ↦ ∑ i : ι, d i (x i) (y i))
        (∑ i : ι, D i) ≤
      ∑ i : ι, channelRateDistortion (μ.map (Function.eval i)) (d i) (D i) := by
  by_cases htop : ∃ i, channelRateDistortion (μ.map (Function.eval i)) (d i) (D i) = ⊤
  · rcases htop with ⟨i₀, hi₀⟩
    have hsum_top : (∑ i : ι, channelRateDistortion (μ.map (Function.eval i)) (d i) (D i)) = ⊤ :=
      ENNReal.sum_eq_top.2 ⟨i₀, Finset.mem_univ i₀, hi₀⟩
    simp [hsum_top]
  push Not at htop
  have hbound : ∀ ε : ℝ≥0∞, 0 < ε →
      channelRateDistortion μ (fun (x : Π i, α i) (y : Π i, β i) ↦ ∑ i : ι, d i (x i) (y i))
          (∑ i : ι, D i) ≤
        (∑ i : ι, channelRateDistortion (μ.map (Function.eval i)) (d i) (D i)) +
          (Fintype.card ι : ℝ≥0∞) * ε := fun ε hε ↦ by
    have hpick : ∀ i : ι, ∃ κ ∈ rdFeasibleKernels (μ.map (Function.eval i)) (d i) (D i),
        channelMutualInfo (μ.map (Function.eval i)) κ ≤
          channelRateDistortion (μ.map (Function.eval i)) (d i) (D i) + ε := fun i ↦ by
      have hlt : channelRateDistortion (μ.map (Function.eval i)) (d i) (D i) <
          channelRateDistortion (μ.map (Function.eval i)) (d i) (D i) + ε :=
        ENNReal.lt_add_right (htop i) hε.ne'
      by_contra hnone
      push Not at hnone
      exact absurd (le_channelRateDistortion fun κ hκ ↦ (hnone κ hκ).le) hlt.not_ge
    choose κ hκ hκle using hpick
    have hmarkov : ∀ i, IsMarkovKernel (κ i) := fun i ↦ (hκ i).1
    let κPi := piMarkovKernel (fun i ↦ (κ i).comap (Function.eval i) (measurable_pi_apply i))
    have hcoord_int : ∀ i, Integrable (fun p : (Π j, α j) × (Π j, β j) ↦ d i (p.1 i) (p.2 i))
        (μ ⊗ₘ κPi) := fun i ↦ by
      have hm := (hκ i).2.1
      rw [← compProd_piMarkovKernel_map_eval μ κ i] at hm
      exact hm.comp_aemeasurable (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)).aemeasurable
    have hint_sum : Integrable
        (fun p : (Π j, α j) × (Π j, β j) ↦ ∑ i : ι, d i (p.1 i) (p.2 i)) (μ ⊗ₘ κPi) :=
      integrable_finset_sum_fun Finset.univ fun i _ ↦ hcoord_int i
    have hdist_le : ∫ p : (Π j, α j) × (Π j, β j), (∑ i : ι, d i (p.1 i) (p.2 i)) ∂(μ ⊗ₘ κPi) ≤
        ∑ i : ι, D i := by
      rw [integral_finset_sum_fun Finset.univ fun i _ ↦ hcoord_int i]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hev : Measurable (fun p : (Π j, α j) × (Π j, β j) ↦ (p.1 i, p.2 i)) :=
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)
      have hm := (hκ i).2.1
      have hm_map : Integrable (fun q : α i × β i ↦ d i q.1 q.2)
          ((μ ⊗ₘ κPi).map (fun p ↦ (p.1 i, p.2 i))) := by
        rw [compProd_piMarkovKernel_map_eval μ κ i]
        exact hm
      have hpush : ∫ p : (Π j, α j) × (Π j, β j), d i (p.1 i) (p.2 i) ∂(μ ⊗ₘ κPi) =
          ∫ q : α i × β i, d i q.1 q.2 ∂((μ.map (Function.eval i)) ⊗ₘ (κ i)) := by
        rw [← compProd_piMarkovKernel_map_eval μ κ i,
          integral_map hev.aemeasurable hm_map.aestronglyMeasurable]
      rw [hpush]
      exact (hκ i).2.2
    have hmem : κPi ∈ rdFeasibleKernels μ (fun x y ↦ ∑ i : ι, d i (x i) (y i)) (∑ i : ι, D i) :=
      ⟨inferInstance, hint_sum, hdist_le⟩
    calc channelRateDistortion μ (fun x y ↦ ∑ i : ι, d i (x i) (y i)) (∑ i : ι, D i)
        ≤ channelMutualInfo μ κPi := channelRateDistortion_le_of_mem_rdFeasibleKernels hmem
      _ ≤ ∑ i : ι, channelMutualInfo (μ.map (Function.eval i)) (κ i) :=
          channelMutualInfo_piMarkovKernel_le μ κ
      _ ≤ ∑ i : ι, (channelRateDistortion (μ.map (Function.eval i)) (d i) (D i) + ε) :=
          Finset.sum_le_sum fun i _ ↦ hκle i
      _ = (∑ i : ι, channelRateDistortion (μ.map (Function.eval i)) (d i) (D i)) +
            (Fintype.card ι : ℝ≥0∞) * ε := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hcard : Fintype.card ι = 0
  · have hzero := hbound 1 zero_lt_one
    simpa [hcard] using hzero
  have hfin : (∑ i : ι, channelRateDistortion (μ.map (Function.eval i)) (d i) (D i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ ↦ htop i
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hcard_pos : (0 : ℝ≥0∞) < (Fintype.card ι : ℝ≥0∞) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hcard)
  have hcard_ne_top : (Fintype.card ι : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  let ε : ℝ≥0∞ := (δ : ℝ≥0∞) / (Fintype.card ι : ℝ≥0∞)
  have hε_pos : 0 < ε := ENNReal.div_pos (ENNReal.coe_pos.2 hδ).ne' hcard_ne_top
  have hmul : (Fintype.card ι : ℝ≥0∞) * ε = δ :=
    ENNReal.mul_div_cancel hcard_pos.ne' hcard_ne_top
  exact (hbound ε hε_pos).trans_eq (by rw [hmul])

end ProductTensorization

/-! ### Rate-distortion dimension -/

section RateDistortionDim

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The **rate-distortion dimension** (Kawabata–Dembo 1994) of a source measure $\mu$ on $\alpha$
with respect to distortion $d : \alpha \times \beta \to \mathbb{R}$, defined as
$\dim_{\mathrm{R}}(\mu) \coloneqq \limsup_{\varepsilon \to 0^+}
\mathfrak{RD}(\varepsilon; \mu, d) / \log(1/\varepsilon) \in [0, \infty]$. -/
@[expose] def rateDistortionDim (μ : Measure α) (d : α → β → ℝ) : ℝ≥0∞ :=
  Filter.limsup
    (fun ε : ℝ ↦ channelRateDistortion μ d ε / ENNReal.ofReal (Real.log (1 / ε)))
    (nhdsWithin 0 (Set.Ioi 0))

/-- Definitional unfolding of `rateDistortionDim`. -/
theorem rateDistortionDim_def (μ : Measure α) (d : α → β → ℝ) :
    rateDistortionDim μ d =
      Filter.limsup
        (fun ε : ℝ ↦ channelRateDistortion μ d ε / ENNReal.ofReal (Real.log (1 / ε)))
        (nhdsWithin 0 (Set.Ioi 0)) :=
  rfl

/-- An eventual upper bound on `channelRateDistortion μ d ε / ENNReal.ofReal (Real.log (1 / ε))`
near `0⁺` bounds `rateDistortionDim μ d`. -/
theorem rateDistortionDim_le_of_eventually {μ : Measure α} {d : α → β → ℝ} {c : ℝ≥0∞}
    (h : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      channelRateDistortion μ d ε / ENNReal.ofReal (Real.log (1 / ε)) ≤ c) :
    rateDistortionDim μ d ≤ c :=
  Filter.limsup_le_of_le (by isBoundedDefault) h

end RateDistortionDim

/-! ### Binary symmetric source Hamming distortion benchmark -/

section BoolBenchmark

/-- Binary symmetric source Hamming distortion benchmark on `Bool`:
`0 < channelRateDistortion uniformBoolMeasure d (1 / 4)` and
`channelRateDistortion uniformBoolMeasure d (1 / 4) < channelRateDistortion uniformBoolMeasure d 0`
with `channelRateDistortion uniformBoolMeasure d 0 ≠ ⊤`. -/
theorem exists_bool_channelRateDistortion_strict_separation :
    let d : Bool → Bool → ℝ := fun x y ↦ if x = y then 0 else 1
    0 < channelRateDistortion uniformBoolMeasure d (1 / 4) ∧
      channelRateDistortion uniformBoolMeasure d (1 / 4) <
        channelRateDistortion uniformBoolMeasure d 0 ∧
      channelRateDistortion uniformBoolMeasure d 0 ≠ ⊤ := by
  intro d
  have hzero_eq : channelRateDistortion uniformBoolMeasure d 0 = ENNReal.ofReal (Real.log 2) := by
    refine le_antisymm ?_ ?_
    · let idK : Kernel Bool Bool := Kernel.id
      have hint_eq : ∫ p : Bool × Bool, d p.1 p.2 ∂(uniformBoolMeasure ⊗ₘ idK) = 0 := by
        have hcomp : uniformBoolMeasure ⊗ₘ idK = diagonalBoolMeasure := by
          refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
          rw [← Set.singleton_prod_singleton,
            Measure.compProd_apply_prod (measurableSet_singleton a) (measurableSet_singleton b),
            Set.singleton_prod_singleton, diagonalBoolMeasure_singleton, lintegral_singleton]
          by_cases hab : a = b
          · subst hab
            simp [idK, Kernel.id_apply, uniformBoolMeasure_singleton]
          · simp [idK, Kernel.id_apply, hab]
        rw [hcomp, integral_fintype Integrable.of_finite]
        refine Finset.sum_eq_zero fun ⟨a, b⟩ _ ↦ ?_
        by_cases hab : a = b <;> simp [d, hab, Measure.real, diagonalBoolMeasure_singleton]
      have hmem : idK ∈ rdFeasibleKernels uniformBoolMeasure d 0 :=
        ⟨inferInstance, Integrable.of_finite, hint_eq.le⟩
      calc channelRateDistortion uniformBoolMeasure d 0
          ≤ channelMutualInfo uniformBoolMeasure idK :=
            channelRateDistortion_le_of_mem_rdFeasibleKernels hmem
        _ = ENNReal.ofReal (Real.log 2) := channelMutualInfo_uniformBoolMeasure_id
    · refine le_channelRateDistortion fun κ ⟨hκ, _, hle⟩ ↦ ?_
      have hcomp_eq : uniformBoolMeasure ⊗ₘ κ = diagonalBoolMeasure := by
        have hpt : ∀ a b : Bool, a ≠ b → κ a {b} = 0 := fun a b hab ↦ by
          by_contra hne
          have hpos : 0 < (uniformBoolMeasure ⊗ₘ κ) {(a, b)} := by
            rw [← Set.singleton_prod_singleton,
              Measure.compProd_apply_prod (measurableSet_singleton a) (measurableSet_singleton b),
              lintegral_singleton, uniformBoolMeasure_singleton]
            exact ENNReal.mul_pos hne (ENNReal.inv_ne_zero.2 (by norm_num))
          have hmem_pos : 0 < (uniformBoolMeasure ⊗ₘ κ).real {(a, b)} :=
            ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
          have hsum : (uniformBoolMeasure ⊗ₘ κ).real {(a, b)} * d a b ≤
              ∫ p : Bool × Bool, d p.1 p.2 ∂(uniformBoolMeasure ⊗ₘ κ) := by
            rw [integral_fintype Integrable.of_finite]
            refine Finset.single_le_sum (f := fun p : Bool × Bool ↦
              (uniformBoolMeasure ⊗ₘ κ).real {p} * d p.1 p.2)
              (fun p _ ↦ ?_) (Finset.mem_univ (a, b))
            refine mul_nonneg measureReal_nonneg ?_
            by_cases h : p.1 = p.2 <;> simp [d, h]
          have hd1 : d a b = 1 := by simp [d, hab]
          rw [hd1, mul_one] at hsum
          linarith
        refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
        rw [← Set.singleton_prod_singleton,
          Measure.compProd_apply_prod (measurableSet_singleton a) (measurableSet_singleton b),
          Set.singleton_prod_singleton, lintegral_singleton, diagonalBoolMeasure_singleton]
        by_cases hab : a = b
        · subst hab
          have huniv : κ a {a} + κ a {(!a)} = 1 := by
            have hdisj : Disjoint ({a} : Set Bool) {(!a)} := by
              rw [Set.disjoint_singleton]; cases a <;> simp
            rw [← measure_union hdisj (measurableSet_singleton _),
              show ({a} ∪ {!a} : Set Bool) = Set.univ by ext x; cases a <;> cases x <;> simp,
              measure_univ]
          have hzero' := hpt a (!a) (by cases a <;> simp)
          rw [hzero', add_zero] at huniv
          simp [huniv, uniformBoolMeasure_singleton]
        · simp [hab, hpt a b hab]
      rw [channelMutualInfo_def, hcomp_eq, mutualInfo_diagonalBoolMeasure]
  let bscPMF : Bool → PMF Bool := fun x ↦
    PMF.ofFintype
      (fun y ↦ if y = x then (3 / 4 : ℝ≥0∞) else (4⁻¹ : ℝ≥0∞)) (by
      have h34 : (3 / 4 : ℝ≥0∞) + 4⁻¹ = 1 := by
        rw [← ENNReal.toReal_eq_toReal_iff'
          (ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top (by norm_num) (by norm_num), by simp⟩)
          (by simp), ENNReal.toReal_add (ENNReal.div_ne_top (by norm_num) (by norm_num)) (by simp)]
        norm_num
      cases x
      · rw [Fintype.sum_bool]
        simp only [↓reduceIte]
        rw [add_comm]
        exact h34
      · rw [Fintype.sum_bool]
        simp only [↓reduceIte]
        exact h34)
  let κbsc : Kernel Bool Bool := Kernel.ofPMF bscPMF
  have hdist_bsc : ∫ p : Bool × Bool, d p.1 p.2 ∂(uniformBoolMeasure ⊗ₘ κbsc) ≤ 1 / 4 := by
    rw [integral_fintype Integrable.of_finite]
    have hpt : ∀ x y : Bool,
        (uniformBoolMeasure ⊗ₘ κbsc).real {(x, y)} * d x y =
          if x = y then 0 else 1 / 8 := fun x y ↦ by
      rw [Measure.real, ← Set.singleton_prod_singleton,
        Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton y),
        lintegral_singleton, uniformBoolMeasure_singleton, Kernel.ofPMF_apply_singleton]
      cases x <;> cases y <;>
        simp [d, bscPMF, ENNReal.toReal_mul, ENNReal.toReal_div] <;> norm_num
    simp_rw [Fintype.sum_prod_type, smul_eq_mul, hpt, Fintype.sum_bool]
    norm_num
  have hmem_bsc : κbsc ∈ rdFeasibleKernels uniformBoolMeasure d (1 / 4) :=
    ⟨inferInstance, Integrable.of_finite, hdist_bsc⟩
  have hlt_bsc : channelMutualInfo uniformBoolMeasure κbsc < ENNReal.ofReal (Real.log 2) := by
    have hout : κbsc ∘ₘ uniformBoolMeasure = uniformBoolMeasure := by
      have h34 : (3 / 4 : ℝ≥0∞) + 4⁻¹ = 1 := by
        rw [← ENNReal.toReal_eq_toReal_iff'
          (ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top (by norm_num) (by norm_num), by simp⟩)
          (by simp), ENNReal.toReal_add (ENNReal.div_ne_top (by norm_num) (by norm_num)) (by simp)]
        norm_num
      refine Measure.ext_of_singleton fun y ↦ ?_
      rw [Measure.bind_apply (measurableSet_singleton y) (Kernel.measurable κbsc).aemeasurable,
        lintegral_fintype, Fintype.sum_bool]
      simp only [κbsc, bscPMF, Kernel.ofPMF_apply_singleton, PMF.ofFintype_apply,
        uniformBoolMeasure_singleton]
      cases y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← add_mul, add_comm (4⁻¹ : ℝ≥0∞), h34, one_mul]
      · simp only [Bool.true_eq_false, ↓reduceIte]
        rw [← add_mul, h34, one_mul]
    have hne : ∀ y : Bool, uniformBoolMeasure {y} ≠ 0 := fun y ↦ by
      rw [uniformBoolMeasure_singleton]; simp
    have hterm : ∀ x : Bool, klDiv (κbsc x) uniformBoolMeasure * uniformBoolMeasure {x} =
        (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal ((3 / 4 : ℝ) * Real.log (3 / 2) +
          (1 / 4 : ℝ) * Real.log (1 / 2)) := fun x ↦ by
      rw [uniformBoolMeasure_singleton, mul_comm _ (2⁻¹ : ℝ≥0∞)]
      congr 1
      rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hne, Fintype.sum_bool]
      have hx_real : ∀ y : Bool, (κbsc x).real {y} = if y = x then 3 / 4 else 1 / 4 := fun y ↦ by
        simp [κbsc, bscPMF, Measure.real, Kernel.ofPMF_apply_singleton]
        split_ifs <;> norm_num
      have hu_real : ∀ y : Bool, uniformBoolMeasure.real {y} = 1 / 2 := fun y ↦ by
        simp [Measure.real, uniformBoolMeasure_singleton]
      cases x
      · simp only [hx_real, hu_real, ↓reduceIte, probReal_univ, add_sub_cancel_right]
        congr 1
        norm_num
        ring
      · simp only [hx_real, hu_real, ↓reduceIte, probReal_univ, add_sub_cancel_right]
        congr 1
        norm_num
    rw [channelMutualInfo_eq_lintegral_klDiv, hout, lintegral_fintype, Fintype.sum_bool,
      hterm true, hterm false, ← two_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    have hval_lt :
        (3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2) < Real.log 2 := by
      have hlog32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
        Real.log_div (by norm_num) (by norm_num)
      have hlog12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
        rw [one_div, Real.log_inv]
      have hlog3_lt : Real.log 3 < 2 * Real.log 2 := by
        have h := Real.log_lt_log (by norm_num) (show (3 : ℝ) < (2 : ℝ) ^ 2 by norm_num)
        rwa [Real.log_pow, Nat.cast_ofNat] at h
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      rw [hlog32, hlog12]
      linarith
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.log_pos one_lt_two)).2 hval_lt
  have hpos_rd : 0 < channelRateDistortion uniformBoolMeasure d (1 / 4) := by
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by norm_num : (0 : ℝ) < 1 / 8)) ?_
    refine le_channelRateDistortion fun κ ⟨hκ, _, hle⟩ ↦ ?_
    let ν : Measure Bool := κ ∘ₘ uniformBoolMeasure
    have hν : IsProbabilityMeasure ν := inferInstance
    have hν_true : ν.real {true} =
        ((κ true).real {true} + (κ false).real {true}) / 2 := by
      have hmeas : ν {true} = κ true {true} * (2⁻¹ : ℝ≥0∞) + κ false {true} * (2⁻¹ : ℝ≥0∞) := by
        rw [show ν = κ ∘ₘ uniformBoolMeasure from rfl,
          Measure.bind_apply (measurableSet_singleton true) (Kernel.measurable κ).aemeasurable,
          lintegral_fintype, Fintype.sum_bool]
        simp_rw [uniformBoolMeasure_singleton]
      rw [Measure.real, hmeas,
        ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (by simp))
          (ENNReal.mul_ne_top (measure_ne_top _ _) (by simp)),
        ENNReal.toReal_mul, ENNReal.toReal_mul]
      simp [Measure.real]
      ring
    have hfalse_comp : (κ true).real {false} = 1 - (κ true).real {true} := by
      have hdisj : Disjoint ({false} : Set Bool) {true} := by simp
      have huniv : (κ true).real ({false} ∪ {true}) = (κ true).real Set.univ := by
        congr 1; ext b; cases b <;> simp
      rw [measureReal_union hdisj (measurableSet_singleton true), probReal_univ] at huniv
      linarith
    have hdist_eval : ∫ p : Bool × Bool, d p.1 p.2 ∂(uniformBoolMeasure ⊗ₘ κ) =
        ((κ true).real {false} + (κ false).real {true}) / 2 := by
      rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool, smul_eq_mul]
      have hcell : ∀ a b : Bool, (uniformBoolMeasure ⊗ₘ κ).real {(a, b)} =
          (κ a).real {b} / 2 := fun a b ↦ by
        rw [Measure.real, ← Set.singleton_prod_singleton,
          Measure.compProd_apply_prod (measurableSet_singleton a) (measurableSet_singleton b),
          lintegral_singleton, uniformBoolMeasure_singleton, ENNReal.toReal_mul]
        simp [Measure.real]
        ring
      simp_rw [hcell, d]
      norm_num
      ring
    have hgap : (1 / 2 : ℝ) ≤ (κ true).real {true} - (κ false).real {true} := by
      linarith
    have hsq : (1 / 4 : ℝ) ≤
        2 * ((κ true).real {true} - ν.real {true}) ^ 2 +
        2 * ((κ false).real {true} - ν.real {true}) ^ 2 := by
      have h1 : (κ true).real {true} - ν.real {true} =
          ((κ true).real {true} - (κ false).real {true}) / 2 := by rw [hν_true]; ring
      have h2 : (κ false).real {true} - ν.real {true} =
          -((κ true).real {true} - (κ false).real {true}) / 2 := by rw [hν_true]; ring
      rw [h1, h2]
      nlinarith
    have hp1 := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := κ true) (ν := ν)
      (measurableSet_singleton true)
    have hp2 := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := κ false) (ν := ν)
      (measurableSet_singleton true)
    have hhalf_enn : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    calc ENNReal.ofReal (1 / 8)
        = (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal (1 / 4) := by
            rw [hhalf_enn, ← ENNReal.ofReal_mul (by norm_num)]
            norm_num
      _ ≤ (2⁻¹ : ℝ≥0∞) *
            (ENNReal.ofReal (2 * ((κ true).real {true} - ν.real {true}) ^ 2) +
              ENNReal.ofReal (2 * ((κ false).real {true} - ν.real {true}) ^ 2)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            gcongr
      _ ≤ (2⁻¹ : ℝ≥0∞) * (klDiv (κ true) ν + klDiv (κ false) ν) := by
            gcongr
      _ = channelMutualInfo uniformBoolMeasure κ := by
            rw [channelMutualInfo_eq_lintegral_klDiv, lintegral_fintype, Fintype.sum_bool]
            simp_rw [uniformBoolMeasure_singleton]
            ring
  refine ⟨hpos_rd, ?_, ?_⟩
  · calc channelRateDistortion uniformBoolMeasure d (1 / 4)
        ≤ channelMutualInfo uniformBoolMeasure κbsc :=
          channelRateDistortion_le_of_mem_rdFeasibleKernels hmem_bsc
      _ < ENNReal.ofReal (Real.log 2) := hlt_bsc
      _ = channelRateDistortion uniformBoolMeasure d 0 := hzero_eq.symm
  · rw [hzero_eq]; exact ENNReal.ofReal_ne_top

end BoolBenchmark

end InformationTheory
