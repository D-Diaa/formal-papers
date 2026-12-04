/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.MeanFieldFlow.Basic
public import PaperLib.Probability.Concentration.TorusLogSobolev.HolleyStroock

import TauCeti.Probability.Density

/-!
# Proximal-Gibbs Measures, Time-Averaged Mean-Field Flows, and Stationary Witness

This module defines proximal-Gibbs reference measures, relative-entropy Lyapunov functionals,
weak and positive-time regular time-averaged mean-field Fokker–Planck flows, and the stationary
non-uniform two-player cosine witness:

1. **Proximal-Gibbs reference measures**: `proximalGibbs`, `isProbabilityMeasure_proximalGibbs`,
   `IsTorusLogSobolev.proximalGibbs`, and `klDiv_proximalGibbs_eq_freeEnergy`.
2. **Mean-field Lyapunov functionals**: `proximalPotential`, `proximalRefMeasure`,
   `componentEntropy`, `rEntropy`, `hatREntropy`, and `sLyapunov`.
3. **Weak and positive-time regular flows**: `cumAvgRate`, `IsWeakTimeAveragedFlow` (Duhamel
   formula, $\partial_t V_t^i$), and `IsRegularTimeAveragedFlow` (parabolic PDE, $L \log L$ and
   lower bounds, Duhamel density identity, finite `sLyapunov`).
4. **Stationary Gibbs witness**: `twoPlayerCosInteraction`, `nuStar`,
   `nuStar_ne_euclideanTorusHaar`, `isRegularTimeAveragedFlow_twoPlayerCosInteraction_nuStar`, and
   `sLyapunov_twoPlayerCosInteraction_nuStar`.

## Main declarations

* `PaperLib.ProbabilityTheory.proximalGibbs`, `PaperLib.ProbabilityTheory.proximalGibbs_def`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_proximalGibbs`,
  `PaperLib.ProbabilityTheory.IsTorusLogSobolev.proximalGibbs`,
  `PaperLib.ProbabilityTheory.klDiv_proximalGibbs_ne_top_iff`,
  `PaperLib.ProbabilityTheory.klDiv_proximalGibbs_eq_freeEnergy`.
* `PaperLib.ProbabilityTheory.proximalPotential`, `PaperLib.ProbabilityTheory.proximalRefMeasure`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_proximalRefMeasure`,
  `PaperLib.ProbabilityTheory.componentEntropy`, `PaperLib.ProbabilityTheory.componentEntropyReal`,
  `PaperLib.ProbabilityTheory.rEntropy`, `PaperLib.ProbabilityTheory.hatREntropy`,
  `PaperLib.ProbabilityTheory.sLyapunov`, `PaperLib.ProbabilityTheory.sLyapunovReal`.
* `PaperLib.ProbabilityTheory.cumAvgRate`, `PaperLib.ProbabilityTheory.IsWeakTimeAveragedFlow`,
  `PaperLib.ProbabilityTheory.isWeakTimeAveragedFlow_iff`,
  `PaperLib.ProbabilityTheory.IsWeakTimeAveragedFlow.duhamel_integral`,
  `PaperLib.ProbabilityTheory.IsWeakTimeAveragedFlow.hasDerivAt_proximalPotential`.
* `PaperLib.ProbabilityTheory.IsRegularTimeAveragedFlow`,
  `PaperLib.ProbabilityTheory.isRegularTimeAveragedFlow_iff`,
  `PaperLib.ProbabilityTheory.IsRegularTimeAveragedFlow.hasTorusWeakGrad_sqrt`,
  `PaperLib.ProbabilityTheory.IsRegularTimeAveragedFlow.sLyapunov_ne_top`.
* `PaperLib.ProbabilityTheory.twoPlayerCosInteraction`,
  `PaperLib.ProbabilityTheory.isPairwiseZeroSum_twoPlayerCosInteraction`,
  `PaperLib.ProbabilityTheory.interactionM2_twoPlayerCosInteraction_eq_zero`,
  `PaperLib.ProbabilityTheory.nuStar`, `PaperLib.ProbabilityTheory.nuStarDensity`,
  `PaperLib.ProbabilityTheory.nuStar_ne_euclideanTorusHaar`,
  `PaperLib.ProbabilityTheory.isRegularTimeAveragedFlow_twoPlayerCosInteraction_nuStar`,
  `PaperLib.ProbabilityTheory.sLyapunov_twoPlayerCosInteraction_nuStar`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Proximal-Gibbs measures and relative-entropy Lyapunov functionals -/

section ProximalGibbs

variable {d : ℕ}

/-- The **proximal-Gibbs measure** $\rho_{\tau, V}(dx) = Z_{\tau, V}^{-1} e^{-V(x)/\tau}\,dx$ on
`Dynamics.EuclideanTorus d`. -/
@[expose] def proximalGibbs (τ : ℝ) (V : Dynamics.EuclideanTorus d → ℝ) :
    Measure (Dynamics.EuclideanTorus d) :=
  (euclideanTorusHaar d).tilted (fun z ↦ -V z / τ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.proximalGibbs`. -/
lemma proximalGibbs_def (τ : ℝ) (V : Dynamics.EuclideanTorus d → ℝ) :
    proximalGibbs τ V = (euclideanTorusHaar d).tilted (fun z ↦ -V z / τ) := rfl

/-- Shifting `V` by a constant preserves `PaperLib.ProbabilityTheory.proximalGibbs`. -/
@[simp]
theorem proximalGibbs_add_const (τ : ℝ) (V : Dynamics.EuclideanTorus d → ℝ) (c : ℝ) :
    proximalGibbs τ (fun z ↦ V z + c) = proximalGibbs τ V := by
  rw [proximalGibbs_def, proximalGibbs_def, show (fun z ↦ -(V z + c) / τ) =
    fun z ↦ (-V z / τ) + (-c / τ) by ext z; ring, Measure.tilted_add_const]

/-- Subtracting a constant from `V` preserves `PaperLib.ProbabilityTheory.proximalGibbs`. -/
@[simp]
theorem proximalGibbs_sub_const (τ : ℝ) (V : Dynamics.EuclideanTorus d → ℝ) (c : ℝ) :
    proximalGibbs τ (fun z ↦ V z - c) = proximalGibbs τ V := by
  simpa only [sub_eq_add_neg] using proximalGibbs_add_const τ V (-c)

/-- Integrability of the Boltzmann factor $z \mapsto \exp(-V(z)/\tau)$ for bounded Borel `V`. -/
theorem integrable_exp_neg_div_of_mem_Icc {τ : ℝ} {V : Dynamics.EuclideanTorus d → ℝ} {a b : ℝ}
    (hVm : AEStronglyMeasurable V (euclideanTorusHaar d))
    (hV : ∀ᵐ z ∂euclideanTorusHaar d, V z ∈ Icc a b) :
    Integrable (fun z ↦ Real.exp (-V z / τ)) (euclideanTorusHaar d) := by
  refine Integrable.of_bound
    (Real.continuous_exp.comp_aestronglyMeasurable
      (((hVm.neg).mul_const τ⁻¹).congr (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)))
    (Real.exp (max |a| |b| * |τ⁻¹|)) ?_
  filter_upwards [hV] with z hz
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have hVz : |V z| ≤ max |a| |b| := abs_le.mpr
    ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a).trans hz.1),
      hz.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
  calc -V z / τ ≤ |-V z / τ| := le_abs_self _
    _ = |V z| * |τ⁻¹| := by rw [div_eq_mul_inv, abs_mul, abs_neg]
    _ ≤ max |a| |b| * |τ⁻¹| := mul_le_mul_of_nonneg_right hVz (abs_nonneg _)

/-- `PaperLib.ProbabilityTheory.proximalGibbs τ V` is a probability measure for bounded
Borel `V`. -/
theorem isProbabilityMeasure_proximalGibbs (τ : ℝ) {V : Dynamics.EuclideanTorus d → ℝ} {a b : ℝ}
    (hVm : AEStronglyMeasurable V (euclideanTorusHaar d))
    (hV : ∀ᵐ z ∂euclideanTorusHaar d, V z ∈ Icc a b) :
    IsProbabilityMeasure (proximalGibbs τ V) :=
  isProbabilityMeasure_tilted (integrable_exp_neg_div_of_mem_Icc hVm hV)

/-- `PaperLib.ProbabilityTheory.proximalGibbs τ V` is a probability measure for every
continuous `V`. -/
theorem isProbabilityMeasure_proximalGibbs_of_continuous (τ : ℝ)
    {V : Dynamics.EuclideanTorus d → ℝ} (hV : Continuous V) :
    IsProbabilityMeasure (proximalGibbs τ V) := by
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hV.continuousOn
  obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hV.continuousOn
  exact isProbabilityMeasure_proximalGibbs τ hV.aestronglyMeasurable
    (.of_forall fun z ↦ ⟨ha (mem_univ z), hb (mem_univ z)⟩)

/-- Holley–Stroock transfer for `proximalGibbs`. -/
theorem IsTorusLogSobolev.proximalGibbs {κ : ℝ}
    (hLSI : IsTorusLogSobolev (euclideanTorusHaar d) κ) (hκ : 0 ≤ κ) {τ : ℝ} (hτ : 0 < τ)
    {V : Dynamics.EuclideanTorus d → ℝ} {a b : ℝ}
    (hVm : AEStronglyMeasurable V (euclideanTorusHaar d))
    (hV : ∀ᵐ z ∂euclideanTorusHaar d, V z ∈ Icc a b) :
    IsTorusLogSobolev (proximalGibbs τ V) (Real.exp ((b - a) / τ) * κ) := by
  have hmem : ∀ᵐ z ∂euclideanTorusHaar d, (-V z / τ) ∈ Icc (-b / τ) (-a / τ) :=
    hV.mono fun z hz ↦ ⟨div_le_div_of_nonneg_right (neg_le_neg hz.2) hτ.le,
      div_le_div_of_nonneg_right (neg_le_neg hz.1) hτ.le⟩
  have hVm' : AEStronglyMeasurable (fun z ↦ -V z / τ) (euclideanTorusHaar d) :=
    ((hVm.neg).mul_const τ⁻¹).congr (.of_forall fun z ↦ by simp [div_eq_mul_inv])
  simpa only [proximalGibbs_def, show (-a / τ) - (-b / τ) = (b - a) / τ by ring] using
    hLSI.tilted hκ hVm' hmem

/-- Finiteness equivalence for relative entropy against `proximalGibbs τ V`. -/
theorem klDiv_proximalGibbs_ne_top_iff {μ : Measure (Dynamics.EuclideanTorus d)}
    [IsProbabilityMeasure μ] {τ : ℝ} {V : Dynamics.EuclideanTorus d → ℝ} {a b : ℝ}
    (hVm : AEStronglyMeasurable V (euclideanTorusHaar d))
    (hV : ∀ᵐ z ∂euclideanTorusHaar d, V z ∈ Icc a b) :
    InformationTheory.klDiv μ (proximalGibbs τ V) ≠ ⊤ ↔
      InformationTheory.klDiv μ (euclideanTorusHaar d) ≠ ⊤ := by
  have hexp := integrable_exp_neg_div_of_mem_Icc (τ := τ) hVm hV
  have hVbdd : ∀ᵐ z ∂euclideanTorusHaar d, ‖-V z / τ‖ ≤ max |a| |b| * |τ⁻¹| :=
    hV.mono fun z hz ↦ by
      have hVz : |V z| ≤ max |a| |b| := abs_le.mpr
        ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a).trans hz.1),
          hz.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
      rw [Real.norm_eq_abs, div_eq_mul_inv, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_right hVz (abs_nonneg _)
  have h_int_V : ∀ (_h : μ ≪ euclideanTorusHaar d), Integrable (fun z ↦ -V z / τ) μ := fun hμm ↦
    Integrable.of_bound (((hVm.neg).mul_const τ⁻¹).mono_ac hμm |>.congr
      (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)) _ (hμm.ae_le hVbdd)
  rw [InformationTheory.klDiv_ne_top_iff, InformationTheory.klDiv_ne_top_iff]
  constructor
  · rintro ⟨hμρ, hint⟩
    have hμm : μ ≪ euclideanTorusHaar d := hμρ.trans (MeasureTheory.tilted_absolutelyContinuous _ _)
    refine ⟨hμm, ?_⟩
    have heq : MeasureTheory.llr μ (euclideanTorusHaar d) =ᵐ[μ] fun z ↦
        MeasureTheory.llr μ (proximalGibbs τ V) z + (-V z / τ) -
          Real.log (∫ y, Real.exp (-V y / τ) ∂euclideanTorusHaar d) := by
      filter_upwards [MeasureTheory.llr_tilted_right hμm hexp] with z hz
      change MeasureTheory.llr μ (proximalGibbs τ V) z = _ at hz; linarith
    rw [integrable_congr heq]; exact (hint.add (h_int_V hμm)).sub (integrable_const _)
  · rintro ⟨hμm, hint⟩
    exact ⟨hμm.trans (MeasureTheory.absolutelyContinuous_tilted hexp),
      MeasureTheory.integrable_llr_tilted_right hμm (h_int_V hμm) hint hexp⟩

/-- **Entropy-regularized free-energy identity**: for any probability measure `μ` with finite
relative entropy against Haar measure, any `0 < τ`, and any bounded Borel `V`,
$$\int V\,d\mu + \tau \mathcal{H}(\mu) + \tau \log Z_{\tau, V}
  = \tau \mathcal{H}(\mu \mid \rho_{\tau, V}).$$ -/
theorem klDiv_proximalGibbs_eq_freeEnergy {μ : Measure (Dynamics.EuclideanTorus d)}
    [IsProbabilityMeasure μ] {τ : ℝ} (hτ : 0 < τ) {V : Dynamics.EuclideanTorus d → ℝ} {a b : ℝ}
    (hVm : AEStronglyMeasurable V (euclideanTorusHaar d))
    (hV : ∀ᵐ z ∂euclideanTorusHaar d, V z ∈ Icc a b)
    (hμ : InformationTheory.klDiv μ (euclideanTorusHaar d) ≠ ⊤) :
    ∫ z, V z ∂μ + τ * (InformationTheory.klDiv μ (euclideanTorusHaar d)).toReal +
        τ * Real.log (∫ z, Real.exp (-V z / τ) ∂euclideanTorusHaar d) =
      τ * (InformationTheory.klDiv μ (proximalGibbs τ V)).toReal := by
  have hprob : IsProbabilityMeasure (proximalGibbs τ V) :=
    isProbabilityMeasure_proximalGibbs τ hVm hV
  have hμρ : InformationTheory.klDiv μ (proximalGibbs τ V) ≠ ⊤ :=
    (klDiv_proximalGibbs_ne_top_iff hVm hV).mpr hμ
  obtain ⟨hμm, hm_int⟩ := InformationTheory.klDiv_ne_top_iff.mp hμ
  obtain ⟨hμρ_ac, hρ_int⟩ := InformationTheory.klDiv_ne_top_iff.mp hμρ
  have hexp := integrable_exp_neg_div_of_mem_Icc (τ := τ) hVm hV
  have hVμ : Integrable V μ := Integrable.of_bound (hVm.mono_ac hμm) (max |a| |b|)
    (hμm.ae_le (hV.mono fun z hz ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr
        ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a).trans hz.1),
          hz.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩))
  have h_llr := MeasureTheory.integral_llr_tilted_right hμm (hVμ.neg.div_const τ) hexp hm_int
  simp only [Pi.neg_apply] at h_llr
  have htoR1 : (InformationTheory.klDiv μ (euclideanTorusHaar d)).toReal =
      ∫ z, MeasureTheory.llr μ (euclideanTorusHaar d) z ∂μ := by
    rw [InformationTheory.toReal_klDiv hμm hm_int]; simp
  have htoR2 : (InformationTheory.klDiv μ (proximalGibbs τ V)).toReal =
      ∫ z, MeasureTheory.llr μ (proximalGibbs τ V) z ∂μ := by
    rw [InformationTheory.toReal_klDiv hμρ_ac hρ_int]; simp
  rw [htoR1, htoR2, proximalGibbs_def, h_llr]; simp_rw [neg_div, integral_neg, integral_div]
  field_simp [hτ.ne']; ring

end ProximalGibbs

section MeanFieldLyapunov

variable {K : ℕ} {dims : Fin K → ℕ}

/-- Player `i`'s mean-field proximal potential at time `t`, $V_t^i = U_i \star \hat{\nu}_t^{-i}$. -/
@[expose] def proximalPotential (I : PairwiseInteraction K dims)
    (νHat : ∀ i : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims i))) (t : ℝ) (i : Fin K) :
    Dynamics.EuclideanTorus (dims i) → ℝ := multiInteraction I (fun j ↦ νHat j t) i

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.proximalPotential`. -/
lemma proximalPotential_def (I : PairwiseInteraction K dims)
    (νHat : ∀ i : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims i))) (t : ℝ) (i : Fin K) :
    proximalPotential I νHat t i = multiInteraction I (fun j ↦ νHat j t) i := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.proximalPotential`. -/
@[simp, grind =]
lemma proximalPotential_apply (I : PairwiseInteraction K dims)
    (νHat : ∀ i : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims i))) (t : ℝ) (i : Fin K)
    (x : Dynamics.EuclideanTorus (dims i)) :
    proximalPotential I νHat t i x = multiInteraction I (fun j ↦ νHat j t) i x := rfl

/-- Player `i`'s proximal-Gibbs reference measure $\rho_t^i = \rho_{\tau_t, V_t^i}$ at time `t`. -/
@[expose] def proximalRefMeasure (I : PairwiseInteraction K dims) (τ : ℝ → ℝ)
    (νHat : ∀ i : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims i))) (t : ℝ) (i : Fin K) :
    Measure (Dynamics.EuclideanTorus (dims i)) :=
  proximalGibbs (τ t) (proximalPotential I νHat t i)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.proximalRefMeasure`. -/
lemma proximalRefMeasure_def (I : PairwiseInteraction K dims) (τ : ℝ → ℝ)
    (νHat : ∀ i : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims i))) (t : ℝ) (i : Fin K) :
    proximalRefMeasure I τ νHat t i = proximalGibbs (τ t) (proximalPotential I νHat t i) := rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.proximalRefMeasure`. -/
@[simp, grind =]
lemma proximalRefMeasure_apply (I : PairwiseInteraction K dims) (τ : ℝ → ℝ)
    (νHat : ∀ i : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims i))) (t : ℝ) (i : Fin K) :
    proximalRefMeasure I τ νHat t i = proximalGibbs (τ t) (proximalPotential I νHat t i) := rfl

/-- `proximalRefMeasure I τ νHat t i` is a probability measure when all `νHat j t` are finite. -/
theorem isProbabilityMeasure_proximalRefMeasure (I : PairwiseInteraction K dims) (τ : ℝ → ℝ)
    {νHat : ∀ i : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims i))} {t : ℝ}
    (hνHat : ∀ j, IsFiniteMeasure (νHat j t)) (i : Fin K) :
    IsProbabilityMeasure (proximalRefMeasure I τ νHat t i) :=
  isProbabilityMeasure_proximalGibbs_of_continuous (τ t)
    (isTorusContDiff_multiInteraction I hνHat i).continuous

/-- Total component relative entropy $\sum_{i=1}^K \mathcal{H}(\nu^i \mid \rho^i) \in [0, \infty]$.
-/
@[expose] def componentEntropy
    (ν ρ : ∀ i : Fin K, Measure (Dynamics.EuclideanTorus (dims i))) : ℝ≥0∞ :=
  ∑ i : Fin K, InformationTheory.klDiv (ν i) (ρ i)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.componentEntropy`. -/
lemma componentEntropy_def (ν ρ : ∀ i : Fin K, Measure (Dynamics.EuclideanTorus (dims i))) :
    componentEntropy ν ρ = ∑ i : Fin K, InformationTheory.klDiv (ν i) (ρ i) := rfl

/-- Real-valued component relative entropy (valid when `componentEntropy ν ρ ≠ ⊤`). -/
@[expose] def componentEntropyReal
    (ν ρ : ∀ i : Fin K, Measure (Dynamics.EuclideanTorus (dims i))) : ℝ :=
  (componentEntropy ν ρ).toReal

/-- When `componentEntropy ν ρ ≠ ⊤`, `componentEntropyReal ν ρ` is the sum of real KL terms. -/
theorem componentEntropyReal_eq_sum
    {ν ρ : ∀ i : Fin K, Measure (Dynamics.EuclideanTorus (dims i))}
    (hfin : componentEntropy ν ρ ≠ ⊤) :
    componentEntropyReal ν ρ = ∑ i : Fin K, (InformationTheory.klDiv (ν i) (ρ i)).toReal := by
  rw [componentEntropyReal, componentEntropy_def, ENNReal.toReal_sum]
  rw [componentEntropy_def] at hfin
  exact fun i _ ↦ ne_top_of_le_ne_top hfin <| Finset.single_le_sum
    (f := fun k ↦ InformationTheory.klDiv (ν k) (ρ k)) (fun _ _ ↦ bot_le) (Finset.mem_univ i)

/-- Relative-entropy functional $r_t = \sum_{i=1}^K \mathcal{H}(\nu_t^i \mid \rho_t^i)$ in
`ℝ≥0∞`. -/
@[expose] def rEntropy (I : PairwiseInteraction K dims) (τ : ℝ → ℝ)
    (ν νHat : ∀ i : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims i))) (t : ℝ) : ℝ≥0∞ :=
  componentEntropy (fun i ↦ ν i t) (proximalRefMeasure I τ νHat t)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.rEntropy`. -/
lemma rEntropy_def (I : PairwiseInteraction K dims) (τ : ℝ → ℝ)
    (ν νHat : ∀ i : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims i))) (t : ℝ) :
    rEntropy I τ ν νHat t =
      ∑ i : Fin K, InformationTheory.klDiv (ν i t) (proximalRefMeasure I τ νHat t i) := rfl

/-- Averaged relative-entropy functional $\hat{r}_t = \sum_{i=1}^K
\mathcal{H}(\hat{\nu}_t^i \mid \rho_t^i)$ in `ℝ≥0∞`. -/
@[expose] def hatREntropy (I : PairwiseInteraction K dims) (τ : ℝ → ℝ)
    (νHat : ∀ i : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims i))) (t : ℝ) : ℝ≥0∞ :=
  componentEntropy (fun i ↦ νHat i t) (proximalRefMeasure I τ νHat t)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.hatREntropy`. -/
lemma hatREntropy_def (I : PairwiseInteraction K dims) (τ : ℝ → ℝ)
    (νHat : ∀ i : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims i))) (t : ℝ) :
    hatREntropy I τ νHat t =
      ∑ i : Fin K, InformationTheory.klDiv (νHat i t) (proximalRefMeasure I τ νHat t i) := rfl

/-- Total relative-entropy Lyapunov functional $s_t = r_t + \hat{r}_t \in [0, \infty]$. -/
@[expose] def sLyapunov (I : PairwiseInteraction K dims) (τ : ℝ → ℝ)
    (ν νHat : ∀ i : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims i))) (t : ℝ) : ℝ≥0∞ :=
  rEntropy I τ ν νHat t + hatREntropy I τ νHat t

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sLyapunov`. -/
lemma sLyapunov_def (I : PairwiseInteraction K dims) (τ : ℝ → ℝ)
    (ν νHat : ∀ i : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims i))) (t : ℝ) :
    sLyapunov I τ ν νHat t = rEntropy I τ ν νHat t + hatREntropy I τ νHat t := rfl

/-- Real-valued total Lyapunov functional `(sLyapunov I τ ν νHat t).toReal`. -/
@[expose] def sLyapunovReal (I : PairwiseInteraction K dims) (τ : ℝ → ℝ)
    (ν νHat : ∀ i : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims i))) (t : ℝ) : ℝ :=
  (sLyapunov I τ ν νHat t).toReal

/-- When `sLyapunov` is finite, `sLyapunovReal` decomposes as the sum of real KL divergences. -/
theorem sLyapunovReal_eq_add (I : PairwiseInteraction K dims) (τ : ℝ → ℝ)
    (ν νHat : ∀ i : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims i))) {t : ℝ}
    (hfin : sLyapunov I τ ν νHat t ≠ ⊤) :
    sLyapunovReal I τ ν νHat t =
      componentEntropyReal (fun i ↦ ν i t) (proximalRefMeasure I τ νHat t) +
        componentEntropyReal (fun i ↦ νHat i t) (proximalRefMeasure I τ νHat t) := by
  have hr : rEntropy I τ ν νHat t ≠ ⊤ := fun h ↦ hfin (by simp [sLyapunov_def, h])
  have hh : hatREntropy I τ νHat t ≠ ⊤ := fun h ↦ hfin (by simp [sLyapunov_def, h])
  rw [sLyapunovReal, sLyapunov_def, ENNReal.toReal_add hr hh]; rfl

end MeanFieldLyapunov

/-! ### 2. Weak and positive-time regular time-averaged flows -/

section WeakAndRegularFlows

variable {K : ℕ} {dims : Fin K → ℕ}

/-- Cumulative averaging exponent $A(t) = \int_0^t \alpha_r\,dr$. -/
@[expose] def cumAvgRate (α : ℝ → ℝ) (t : ℝ) : ℝ := ∫ r in (0 : ℝ)..t, α r

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.cumAvgRate`. -/
lemma cumAvgRate_def (α : ℝ → ℝ) (t : ℝ) : cumAvgRate α t = ∫ r in (0 : ℝ)..t, α r := rfl

/-- At `t = 0`, `cumAvgRate α 0 = 0`. -/
@[simp]
lemma cumAvgRate_zero (α : ℝ → ℝ) : cumAvgRate α 0 = 0 := by simp [cumAvgRate_def]

/-- Differentiability of `cumAvgRate α` on `(0, ∞)` when `α` is continuous on `[0, ∞)`. -/
lemma hasDerivAt_cumAvgRate {α : ℝ → ℝ} (hα : ContinuousOn α (Ici 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cumAvgRate α) (α t) t := by
  have hint : IntervalIntegrable α volume 0 t :=
    (hα.mono fun _ (hx : _ ∈ Icc 0 t) ↦ hx.1).intervalIntegrable_of_Icc ht.le
  exact intervalIntegral.integral_hasDerivAt_right hint
    ((hα.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hα.continuousAt (Ici_mem_nhds ht))

/-- Continuity of `cumAvgRate α` on `[0, ∞)` when `α` is continuous on `[0, ∞)`. -/
lemma continuousOn_cumAvgRate {α : ℝ → ℝ} (hα : ContinuousOn α (Ici 0)) :
    ContinuousOn (cumAvgRate α) (Ici 0) := by
  intro t ht
  have ht1 : (0 : ℝ) ≤ t + 1 := by linarith [mem_Ici.mp ht]
  have hint : IntegrableOn α (uIcc 0 (t + 1)) volume := by
    rw [uIcc_of_le ht1]
    exact (hα.mono fun _ (hx : _ ∈ Icc 0 (t + 1)) ↦ hx.1).integrableOn_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval hint t
    (by rw [uIcc_of_le ht1]; exact ⟨ht, by linarith⟩)
  rw [uIcc_of_le ht1] at hprim
  have heq : 𝓝[Icc 0 (t + 1)] t = 𝓝[Ici 0] t := by
    rw [show Icc (0 : ℝ) (t + 1) = Iic (t + 1) ∩ Ici 0 from
      Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩]
    exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one t)))
  rwa [ContinuousWithinAt, heq] at hprim

/-- **Weak time-averaged multi-player mean-field Fokker–Planck flow** (`\label{def:mff-weak-flow}`).
-/
structure IsWeakTimeAveragedFlow (I : PairwiseInteraction K dims) (τ α : ℝ → ℝ)
    (ν νHat : ∀ i : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims i))) : Prop where
  τ_pos : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 < τ t
  τ_cont : ContinuousOn τ (Ici 0)
  α_nonneg : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ α t
  α_cont : ContinuousOn α (Ici 0)
  prob_ν : ∀ (i : Fin K) ⦃t : ℝ⦄, 0 ≤ t → IsProbabilityMeasure (ν i t)
  prob_νHat : ∀ (i : Fin K) ⦃t : ℝ⦄, 0 ≤ t → IsProbabilityMeasure (νHat i t)
  narrow_cont_ν : ∀ (i : Fin K) (φ : Dynamics.EuclideanTorus (dims i) → ℝ),
    Continuous φ → ContinuousOn (fun t ↦ ∫ z, φ z ∂ν i t) (Ici 0)
  narrow_cont_νHat : ∀ (i : Fin K) (φ : Dynamics.EuclideanTorus (dims i) → ℝ),
    Continuous φ → ContinuousOn (fun t ↦ ∫ z, φ z ∂νHat i t) (Ici 0)
  weak_fokkerPlanck : ∀ (i : Fin K) ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
    ∀ φ : Dynamics.EuclideanTorus (dims i) → ℝ, IsTorusContDiff ∞ φ →
      ∫ z, φ z ∂ν i t - ∫ z, φ z ∂ν i s = ∫ r in s..t, ∫ z, (τ r * euclideanTorusLaplacian φ z -
        inner ℝ (torusGrad (proximalPotential I νHat r i) z) (torusGrad φ z)) ∂ν i r
  weak_averaging : ∀ (i : Fin K) ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
    ∀ φ : Dynamics.EuclideanTorus (dims i) → ℝ, Continuous φ →
      ∫ z, φ z ∂νHat i t - ∫ z, φ z ∂νHat i s =
        ∫ r in s..t, α r * (∫ z, φ z ∂ν i r - ∫ z, φ z ∂νHat i r)

/-- Characterization of `PaperLib.ProbabilityTheory.IsWeakTimeAveragedFlow`. -/
lemma isWeakTimeAveragedFlow_iff (I : PairwiseInteraction K dims) (τ α : ℝ → ℝ)
    (ν νHat : ∀ i : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims i))) :
    IsWeakTimeAveragedFlow I τ α ν νHat ↔
      (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 < τ t) ∧ ContinuousOn τ (Ici 0) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ α t) ∧ ContinuousOn α (Ici 0) ∧
      (∀ (i : Fin K) ⦃t : ℝ⦄, 0 ≤ t → IsProbabilityMeasure (ν i t)) ∧
      (∀ (i : Fin K) ⦃t : ℝ⦄, 0 ≤ t → IsProbabilityMeasure (νHat i t)) ∧
      (∀ (i : Fin K) (φ : Dynamics.EuclideanTorus (dims i) → ℝ),
        Continuous φ → ContinuousOn (fun t ↦ ∫ z, φ z ∂ν i t) (Ici 0)) ∧
      (∀ (i : Fin K) (φ : Dynamics.EuclideanTorus (dims i) → ℝ),
        Continuous φ → ContinuousOn (fun t ↦ ∫ z, φ z ∂νHat i t) (Ici 0)) ∧
      (∀ (i : Fin K) ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
        ∀ φ : Dynamics.EuclideanTorus (dims i) → ℝ, IsTorusContDiff ∞ φ →
          ∫ z, φ z ∂ν i t - ∫ z, φ z ∂ν i s = ∫ r in s..t, ∫ z, (τ r * euclideanTorusLaplacian φ z -
            inner ℝ (torusGrad (proximalPotential I νHat r i) z) (torusGrad φ z)) ∂ν i r) ∧
      (∀ (i : Fin K) ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
        ∀ φ : Dynamics.EuclideanTorus (dims i) → ℝ, Continuous φ →
          ∫ z, φ z ∂νHat i t - ∫ z, φ z ∂νHat i s =
            ∫ r in s..t, α r * (∫ z, φ z ∂ν i r - ∫ z, φ z ∂νHat i r)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

namespace IsWeakTimeAveragedFlow

variable {I : PairwiseInteraction K dims} {τ α : ℝ → ℝ}
  {ν νHat : ∀ i : Fin K, ℝ → Measure (Dynamics.EuclideanTorus (dims i))}

/-- Narrow continuity of `t ↦ (ν i t).toProbabilityMeasure` on `Set.Ici (0 : ℝ)`. -/
theorem continuous_toProbabilityMeasure_nu (h : IsWeakTimeAveragedFlow I τ α ν νHat) (i : Fin K) :
    Continuous (fun t : Ici (0 : ℝ) ↦ @Measure.toProbabilityMeasure _ _ (ν i t.1)
      (h.prob_ν i t.2)) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral]
  exact fun φ ↦ continuousOn_iff_continuous_domRestrict.mp (h.narrow_cont_ν i φ φ.continuous)

/-- Narrow continuity of `t ↦ (νHat i t).toProbabilityMeasure` on `Set.Ici (0 : ℝ)`. -/
theorem continuous_toProbabilityMeasure_nuHat (h : IsWeakTimeAveragedFlow I τ α ν νHat)
    (i : Fin K) :
    Continuous (fun t : Ici (0 : ℝ) ↦ @Measure.toProbabilityMeasure _ _ (νHat i t.1)
      (h.prob_νHat i t.2)) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral]
  exact fun φ ↦ continuousOn_iff_continuous_domRestrict.mp (h.narrow_cont_νHat i φ φ.continuous)

/-- Total mass preservation for `ν` along a weak flow. -/
theorem integral_one_nu (h : IsWeakTimeAveragedFlow I τ α ν νHat) (i : Fin K) {t : ℝ}
    (ht : 0 ≤ t) : ∫ _z, (1 : ℝ) ∂ν i t = 1 :=
  let _ := h.prob_ν i ht; by simp

/-- Total mass preservation for `νHat` along a weak flow. -/
theorem integral_one_nuHat (h : IsWeakTimeAveragedFlow I τ α ν νHat) (i : Fin K) {t : ℝ}
    (ht : 0 ≤ t) : ∫ _z, (1 : ℝ) ∂νHat i t = 1 :=
  let _ := h.prob_νHat i ht; by simp

/-- Continuous differentiability of $t \mapsto \int \varphi\,d\hat{\nu}_t^i$ on $(0, \infty)$. -/
theorem hasDerivAt_integral_nuHat (h : IsWeakTimeAveragedFlow I τ α ν νHat) (i : Fin K)
    {φ : Dynamics.EuclideanTorus (dims i) → ℝ} (hφ : Continuous φ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r ↦ ∫ z, φ z ∂νHat i r)
      (α t * (∫ z, φ z ∂ν i t - ∫ z, φ z ∂νHat i t)) t := by
  let g : ℝ → ℝ := fun r ↦ α r * (∫ z, φ z ∂ν i r - ∫ z, φ z ∂νHat i r)
  have hg_cont : ContinuousOn g (Ici 0) :=
    h.α_cont.mul ((h.narrow_cont_ν i φ hφ).sub (h.narrow_cont_νHat i φ hφ))
  have hg_int : IntervalIntegrable g volume 0 t :=
    (hg_cont.mono fun _ (hx : _ ∈ Icc 0 t) ↦ hx.1).intervalIntegrable_of_Icc ht.le
  have hderiv := intervalIntegral.integral_hasDerivAt_right hg_int
    ((hg_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hg_cont.continuousAt (Ici_mem_nhds ht))
  have hcongr : (fun r ↦ ∫ z, φ z ∂νHat i r) =ᶠ[𝓝 t]
      fun r ↦ ∫ z, φ z ∂νHat i 0 + ∫ s in (0 : ℝ)..r, g s := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    linarith [h.weak_averaging i le_rfl hr.le φ hφ]
  exact (hderiv.const_add _).congr_of_eventuallyEq hcongr

/-- **Duhamel formula** along a weak flow: for $0 \le s \le t$ and continuous $\varphi$,
$$\int \varphi\,d\hat{\nu}_t^i = e^{-(A(t) - A(s))} \int \varphi\,d\hat{\nu}_s^i
  + \int_s^t \alpha_r e^{-(A(t) - A(r))} \int \varphi\,d\nu_r^i\,dr.$$ -/
theorem duhamel_integral (h : IsWeakTimeAveragedFlow I τ α ν νHat) (i : Fin K)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {φ : Dynamics.EuclideanTorus (dims i) → ℝ} (hφ : Continuous φ) :
    ∫ z, φ z ∂νHat i t =
      Real.exp (-(cumAvgRate α t - cumAvgRate α s)) * ∫ z, φ z ∂νHat i s +
        ∫ r in s..t, α r * Real.exp (-(cumAvgRate α t - cumAvgRate α r)) *
          ∫ z, φ z ∂ν i r := by
  let F : ℝ → ℝ := fun r ↦ Real.exp (cumAvgRate α r) * ∫ z, φ z ∂νHat i r
  let F' : ℝ → ℝ := fun r ↦ Real.exp (cumAvgRate α r) * α r * ∫ z, φ z ∂ν i r
  have hexp_cont : ContinuousOn (fun r ↦ Real.exp (cumAvgRate α r)) (Ici 0) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_cumAvgRate h.α_cont)
  have hF_cont : ContinuousOn F (Icc s t) :=
    (hexp_cont.mul (h.narrow_cont_νHat i φ hφ)).mono fun _ (hx : _ ∈ Icc s t) ↦ hs.trans hx.1
  have hF'_cont : ContinuousOn F' (Icc s t) :=
    ((hexp_cont.mul h.α_cont).mul (h.narrow_cont_ν i φ hφ)).mono fun _ (hx : _ ∈ Icc s t) ↦
      hs.trans hx.1
  have hF_deriv : ∀ r ∈ Ioo s t, HasDerivAt F (F' r) r := fun r hr ↦ by
    have hr0 : 0 < r := lt_of_le_of_lt hs hr.1
    refine (((hasDerivAt_cumAvgRate h.α_cont hr0).exp).mul
      (h.hasDerivAt_integral_nuHat i hφ hr0)).congr_deriv ?_
    dsimp [F']; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hF_cont hF_deriv
    (hF'_cont.intervalIntegrable_of_Icc hst)
  have hmul := congrArg (fun u ↦ Real.exp (-cumAvgRate α t) * u) hftc
  have h_lhs : Real.exp (-cumAvgRate α t) * ∫ r in s..t, F' r =
      ∫ r in s..t, α r * Real.exp (-(cumAvgRate α t - cumAvgRate α r)) *
        ∫ z, φ z ∂ν i r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    dsimp [F']
    rw [← mul_assoc, mul_comm (Real.exp (-cumAvgRate α t)) _, mul_assoc (α r),
      mul_comm _ (Real.exp _), ← mul_assoc _ (Real.exp _), ← Real.exp_add,
      show -cumAvgRate α t + cumAvgRate α r = -(cumAvgRate α t - cumAvgRate α r) by ring]
    ring
  have h_rhs : Real.exp (-cumAvgRate α t) * (F t - F s) =
      ∫ z, φ z ∂νHat i t -
        Real.exp (-(cumAvgRate α t - cumAvgRate α s)) * ∫ z, φ z ∂νHat i s := by
    dsimp [F]
    rw [mul_sub, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
      ← mul_assoc, ← Real.exp_add, show -cumAvgRate α t + cumAvgRate α s =
        -(cumAvgRate α t - cumAvgRate α s) by ring]
  rw [h_lhs, h_rhs] at hmul; linarith

/-- Time derivative of pairwise convolution $(W_{ij} \star \hat{\nu}_t^j)(x)$ for `t > 0`. -/
theorem hasDerivAt_interactionStar (h : IsWeakTimeAveragedFlow I τ α ν νHat) {i j : Fin K}
    (hij : i ≠ j) {t : ℝ} (ht : 0 < t) (x : Dynamics.EuclideanTorus (dims i)) :
    HasDerivAt (fun r ↦ interactionStar (I.pot i j) (νHat j r) x)
      (α t * signedInteractionStar (I.pot i j) (ν j t) (νHat j t) x) t := by
  simpa [interactionStar_apply, signedInteractionStar_apply] using
    h.hasDerivAt_integral_nuHat j (continuous_pot_right I hij x) ht

/-- Time derivative of `proximalPotential I νHat t i x` for `t > 0`:
$\partial_t V_t^i(x) = \alpha_t \sum_{j \ne i} (W_{ij} \star (\nu_t^j - \hat{\nu}_t^j))(x)$. -/
theorem hasDerivAt_proximalPotential (h : IsWeakTimeAveragedFlow I τ α ν νHat) (i : Fin K)
    {t : ℝ} (ht : 0 < t) (x : Dynamics.EuclideanTorus (dims i)) :
    HasDerivAt (fun r ↦ proximalPotential I νHat r i x)
      (α t * ∑ j ∈ Finset.univ.erase i,
        signedInteractionStar (I.pot i j) (ν j t) (νHat j t) x) t := by
  have hsum : HasDerivAt (fun r ↦ ∑ j ∈ Finset.univ.erase i,
      interactionStar (I.pot i j) (νHat j r) x)
      (∑ j ∈ Finset.univ.erase i,
        α t * signedInteractionStar (I.pot i j) (ν j t) (νHat j t) x) t :=
    HasDerivAt.fun_sum fun j hj ↦
      h.hasDerivAt_interactionStar (Finset.ne_of_mem_erase hj).symm ht x
  simpa only [proximalPotential_apply, multiInteraction_apply, Finset.mul_sum] using hsum

end IsWeakTimeAveragedFlow

/-- **Positive-time parabolic $H^1$ and Boltzmann-entropy regular flow**
(`\label{def:mff-regular-flow}`). -/
structure IsRegularTimeAveragedFlow (I : PairwiseInteraction K dims) (τ α : ℝ → ℝ)
    (p pHat pDot : ∀ i : Fin K, ℝ → Dynamics.EuclideanTorus (dims i) → ℝ) : Prop where
  toWeak : IsWeakTimeAveragedFlow I τ α
    (fun i t ↦ (euclideanTorusHaar (dims i)).withDensity (ENNReal.ofReal ∘ p i t))
    (fun i t ↦ (euclideanTorusHaar (dims i)).withDensity (ENNReal.ofReal ∘ pHat i t))
  τ_contDiff : ContDiffOn ℝ 1 τ (Ici 0)
  p_pos : ∀ (i : Fin K) ⦃t : ℝ⦄, 0 < t → ∀ z, 0 < p i t z
  p_contDiff : ∀ (i : Fin K) ⦃t : ℝ⦄, 0 < t → IsTorusContDiff 2 (p i t)
  p_cont : ∀ (i : Fin K), ContinuousOn
    (fun q : ℝ × Dynamics.EuclideanTorus (dims i) ↦ p i q.1 q.2) (Ioi 0 ×ˢ Set.univ)
  pDot_cont : ∀ (i : Fin K), ContinuousOn
    (fun q : ℝ × Dynamics.EuclideanTorus (dims i) ↦ pDot i q.1 q.2) (Ioi 0 ×ˢ Set.univ)
  p_hasDerivAt : ∀ (i : Fin K) ⦃t : ℝ⦄, 0 < t →
    ∀ z, HasDerivAt (fun s ↦ p i s z) (pDot i t z) t
  pde : ∀ (i : Fin K) ⦃t : ℝ⦄, 0 < t → ∀ z, pDot i t z = torusDiv (fun w ↦ p i t w •
    torusGrad (proximalPotential I (fun j s ↦
      (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ pHat j s)) t i) w) z +
      τ t * euclideanTorusLaplacian (p i t) z
  pHat_nonneg : ∀ (i : Fin K) ⦃t : ℝ⦄, 0 < t → ∀ z, 0 ≤ pHat i t z
  pHat_integrable : ∀ (i : Fin K) ⦃t : ℝ⦄, 0 < t →
    Integrable (pHat i t) (euclideanTorusHaar (dims i))
  pHat_mul_log_integrable : ∀ (i : Fin K) ⦃t : ℝ⦄, 0 < t →
    Integrable (fun z ↦ pHat i t z * Real.log (pHat i t z)) (euclideanTorusHaar (dims i))
  pHat_lower_bound : ∀ (i : Fin K) ⦃t₀ T : ℝ⦄, 0 < t₀ → t₀ ≤ T →
    ∃ c₀ > 0, ∀ t ∈ Icc t₀ T, ∀ z, c₀ ≤ pHat i t z
  duhamel_density : ∀ (i : Fin K) ⦃t₀ t : ℝ⦄, 0 < t₀ → t₀ ≤ t →
    ∀ᵐ z ∂euclideanTorusHaar (dims i), pHat i t z =
      Real.exp (-(cumAvgRate α t - cumAvgRate α t₀)) * pHat i t₀ z +
        ∫ r in t₀..t, α r * Real.exp (-(cumAvgRate α t - cumAvgRate α r)) * p i r z

/-- Characterization of `PaperLib.ProbabilityTheory.IsRegularTimeAveragedFlow`. -/
lemma isRegularTimeAveragedFlow_iff (I : PairwiseInteraction K dims) (τ α : ℝ → ℝ)
    (p pHat pDot : ∀ i : Fin K, ℝ → Dynamics.EuclideanTorus (dims i) → ℝ) :
    IsRegularTimeAveragedFlow I τ α p pHat pDot ↔
      IsWeakTimeAveragedFlow I τ α
        (fun i t ↦ (euclideanTorusHaar (dims i)).withDensity (ENNReal.ofReal ∘ p i t))
        (fun i t ↦ (euclideanTorusHaar (dims i)).withDensity (ENNReal.ofReal ∘ pHat i t)) ∧
      ContDiffOn ℝ 1 τ (Ici 0) ∧
      (∀ (i : Fin K) ⦃t : ℝ⦄, 0 < t → ∀ z, 0 < p i t z) ∧
      (∀ (i : Fin K) ⦃t : ℝ⦄, 0 < t → IsTorusContDiff 2 (p i t)) ∧
      (∀ (i : Fin K), ContinuousOn (fun q : ℝ × Dynamics.EuclideanTorus (dims i) ↦ p i q.1 q.2)
        (Ioi 0 ×ˢ Set.univ)) ∧
      (∀ (i : Fin K), ContinuousOn (fun q : ℝ × Dynamics.EuclideanTorus (dims i) ↦ pDot i q.1 q.2)
        (Ioi 0 ×ˢ Set.univ)) ∧
      (∀ (i : Fin K) ⦃t : ℝ⦄, 0 < t → ∀ z, HasDerivAt (fun s ↦ p i s z) (pDot i t z) t) ∧
      (∀ (i : Fin K) ⦃t : ℝ⦄, 0 < t → ∀ z, pDot i t z = torusDiv (fun w ↦ p i t w •
        torusGrad (proximalPotential I (fun j s ↦
          (euclideanTorusHaar (dims j)).withDensity (ENNReal.ofReal ∘ pHat j s)) t i) w) z +
          τ t * euclideanTorusLaplacian (p i t) z) ∧
      (∀ (i : Fin K) ⦃t : ℝ⦄, 0 < t → ∀ z, 0 ≤ pHat i t z) ∧
      (∀ (i : Fin K) ⦃t : ℝ⦄, 0 < t → Integrable (pHat i t) (euclideanTorusHaar (dims i))) ∧
      (∀ (i : Fin K) ⦃t : ℝ⦄, 0 < t →
        Integrable (fun z ↦ pHat i t z * Real.log (pHat i t z)) (euclideanTorusHaar (dims i))) ∧
      (∀ (i : Fin K) ⦃t₀ T : ℝ⦄, 0 < t₀ → t₀ ≤ T →
        ∃ c₀ > 0, ∀ t ∈ Icc t₀ T, ∀ z, c₀ ≤ pHat i t z) ∧
      (∀ (i : Fin K) ⦃t₀ t : ℝ⦄, 0 < t₀ → t₀ ≤ t →
        ∀ᵐ z ∂euclideanTorusHaar (dims i), pHat i t z =
          Real.exp (-(cumAvgRate α t - cumAvgRate α t₀)) * pHat i t₀ z +
            ∫ r in t₀..t, α r * Real.exp (-(cumAvgRate α t - cumAvgRate α r)) * p i r z) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ ↦
     ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩⟩

namespace IsRegularTimeAveragedFlow

variable {I : PairwiseInteraction K dims} {τ α : ℝ → ℝ}
  {p pHat pDot : ∀ i : Fin K, ℝ → Dynamics.EuclideanTorus (dims i) → ℝ}

/-- Weak-gradient regularity of $\sqrt{p_t^i}$ along a positive-time regular flow (`0 < t`). -/
theorem hasTorusWeakGrad_sqrt (h : IsRegularTimeAveragedFlow I τ α p pHat pDot) (i : Fin K)
    {t : ℝ} (ht : 0 < t) :
    HasTorusWeakGrad (fun z ↦ Real.sqrt (p i t z))
      (torusGrad (fun z ↦ Real.sqrt (p i t z))) :=
  HasTorusWeakGrad.of_isTorusContDiff
    (((h.p_contDiff i ht).of_le (by norm_num)).sqrt (h.p_pos i ht))

private lemma klDiv_withDensity_ne_top {d : ℕ} {g : Dynamics.EuclideanTorus d → ℝ}
    (hg0 : ∀ z, 0 ≤ g z) (hg_int : Integrable g (euclideanTorusHaar d))
    (hglog_int : Integrable (fun z ↦ g z * Real.log (g z)) (euclideanTorusHaar d))
    (hprob : IsProbabilityMeasure ((euclideanTorusHaar d).withDensity (ENNReal.ofReal ∘ g))) :
    InformationTheory.klDiv ((euclideanTorusHaar d).withDensity (ENNReal.ofReal ∘ g))
      (euclideanTorusHaar d) ≠ ⊤ := by
  have hprob' : IsProbabilityMeasure
      ((euclideanTorusHaar d).withDensity fun x ↦ ENNReal.ofReal (g x)) := hprob
  have hmass : ∫ z, g z ∂euclideanTorusHaar d = 1 := by
    have hm := TauCeti.Probability.measureReal_withDensity_ofReal (μ := euclideanTorusHaar d)
      (ρ := g) (s := Set.univ) (.of_forall hg0) MeasurableSet.univ hg_int.aemeasurable.restrict
    rw [@probReal_univ _ _ _ hprob', setIntegral_univ] at hm
    exact hm.symm
  rw [show ((euclideanTorusHaar d).withDensity (ENNReal.ofReal ∘ g)) =
    (euclideanTorusHaar d).withDensity fun z ↦ ENNReal.ofReal (g z) from rfl,
    Measure.klDiv_withDensity_eq_ofReal_entropy (.of_forall hg0) hg_int hglog_int hmass]
  exact ENNReal.ofReal_ne_top

/-- Finiteness of `klDiv (ν i t) Haar` for `0 < t` along a regular flow. -/
theorem klDiv_nu_ne_top (h : IsRegularTimeAveragedFlow I τ α p pHat pDot) (i : Fin K)
    {t : ℝ} (ht : 0 < t) : InformationTheory.klDiv
      ((euclideanTorusHaar (dims i)).withDensity (ENNReal.ofReal ∘ p i t))
      (euclideanTorusHaar (dims i)) ≠ ⊤ :=
  klDiv_withDensity_ne_top (fun z ↦ (h.p_pos i ht z).le)
    ((h.p_contDiff i ht).integrable_euclideanTorusHaar)
    ((Real.continuous_mul_log.comp (h.p_contDiff i ht).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (h.toWeak.prob_ν i ht.le)

/-- Finiteness of `klDiv (νHat i t) Haar` for `0 < t` along a regular flow. -/
theorem klDiv_nuHat_ne_top (h : IsRegularTimeAveragedFlow I τ α p pHat pDot) (i : Fin K)
    {t : ℝ} (ht : 0 < t) : InformationTheory.klDiv
      ((euclideanTorusHaar (dims i)).withDensity (ENNReal.ofReal ∘ pHat i t))
      (euclideanTorusHaar (dims i)) ≠ ⊤ :=
  klDiv_withDensity_ne_top (h.pHat_nonneg i ht) (h.pHat_integrable i ht)
    (h.pHat_mul_log_integrable i ht) (h.toWeak.prob_νHat i ht.le)

/-- Finiteness of `sLyapunov` for `0 < t` along a regular flow. -/
theorem sLyapunov_ne_top (h : IsRegularTimeAveragedFlow I τ α p pHat pDot) {t : ℝ} (ht : 0 < t) :
    sLyapunov I τ (fun i s ↦ (euclideanTorusHaar (dims i)).withDensity (ENNReal.ofReal ∘ p i s))
      (fun i s ↦ (euclideanTorusHaar (dims i)).withDensity (ENNReal.ofReal ∘ pHat i s)) t ≠ ⊤ := by
  let ν := fun i s ↦ (euclideanTorusHaar (dims i)).withDensity (ENNReal.ofReal ∘ p i s)
  let νHat := fun i s ↦ (euclideanTorusHaar (dims i)).withDensity (ENNReal.ofReal ∘ pHat i s)
  have hprob_νHat : ∀ j, IsProbabilityMeasure (νHat j t) := fun j ↦ h.toWeak.prob_νHat j ht.le
  have hpot_cont : ∀ i : Fin K, Continuous (proximalPotential I νHat t i) := fun i ↦
    (isTorusContDiff_multiInteraction I (fun _ ↦ inferInstance) i).continuous
  have hbdd : ∀ (i : Fin K) (μ : Measure (Dynamics.EuclideanTorus (dims i)))
      [IsProbabilityMeasure μ], InformationTheory.klDiv μ (euclideanTorusHaar (dims i)) ≠ ⊤ →
      InformationTheory.klDiv μ (proximalRefMeasure I τ νHat t i) ≠ ⊤ := fun i μ _ hne ↦ by
    obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (hpot_cont i).continuousOn
    obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (hpot_cont i).continuousOn
    exact (klDiv_proximalGibbs_ne_top_iff (hpot_cont i).aestronglyMeasurable
      (.of_forall fun z ↦ ⟨ha (mem_univ z), hb (mem_univ z)⟩)).mpr hne
  rw [sLyapunov_def, rEntropy_def, hatREntropy_def]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun i _ ↦ @hbdd i (ν i t)
    (h.toWeak.prob_ν i ht.le) (h.klDiv_nu_ne_top i ht), ENNReal.sum_ne_top.mpr fun i _ ↦
      @hbdd i (νHat i t) (h.toWeak.prob_νHat i ht.le) (h.klDiv_nuHat_ne_top i ht)⟩

end IsRegularTimeAveragedFlow

end WeakAndRegularFlows

/-! ### 3. Concrete witness: two-player cosine game and stationary Gibbs equilibrium -/

section StationaryGibbsWitness

/-- Two-player 1D cosine zero-sum game interaction with $W_{01}(x_1, x_2) = \cos(2\pi x_1) -
\cos(2\pi x_2) = -W_{10}(x_2, x_1)$. -/
@[expose] def twoPlayerCosInteraction : PairwiseInteraction 2 (fun _ : Fin 2 ↦ 1) where
  pot i j x y := if i = j then 0 else cosMode 0 x - cosMode 0 y
  contDiff_pot i j hij := by
    simp only [hij, ↓reduceIte]
    have hcd : ContDiff ℝ ∞ (cosMode 0 ∘ Dynamics.euclideanTorusMk 1) := isTorusContDiff_cosMode 0
    exact ((hcd.of_le (by simp)).comp contDiff_fst).sub ((hcd.of_le (by simp)).comp contDiff_snd)

/-- Evaluation of `twoPlayerCosInteraction.pot 0 1`. -/
@[simp]
lemma twoPlayerCosInteraction_pot_zero_one (x y : Dynamics.EuclideanTorus 1) :
    twoPlayerCosInteraction.pot 0 1 x y = cosMode 0 x - cosMode 0 y := by
  simp [twoPlayerCosInteraction]

/-- Evaluation of `twoPlayerCosInteraction.pot 1 0`. -/
@[simp]
lemma twoPlayerCosInteraction_pot_one_zero (x y : Dynamics.EuclideanTorus 1) :
    twoPlayerCosInteraction.pot 1 0 x y = cosMode 0 x - cosMode 0 y := by
  simp [twoPlayerCosInteraction]

/-- `twoPlayerCosInteraction` satisfies `IsPairwiseZeroSum`. -/
theorem isPairwiseZeroSum_twoPlayerCosInteraction :
    IsPairwiseZeroSum twoPlayerCosInteraction := fun i j hij x y ↦ by
  simp [twoPlayerCosInteraction, hij, hij.symm]

/-- All cross-Hessians of `twoPlayerCosInteraction` vanish. -/
theorem crossHessian_twoPlayerCosInteraction_eq_zero (i j : Fin 2)
    (z₁ z₂ : Dynamics.EuclideanTorus 1) :
    crossHessian twoPlayerCosInteraction i j z₁ z₂ = 0 := by
  obtain ⟨y, rfl⟩ := Dynamics.surjective_euclideanTorusMk 1 z₂
  rw [crossHessian_mk]
  by_cases hij : i = j
  · subst hij
    rw [show (fun u ↦ torusGrad (fun w ↦ twoPlayerCosInteraction.pot i i w
        (Dynamics.euclideanTorusMk 1 u)) z₁) = fun _ ↦ 0 from by
      ext1 u; simp [twoPlayerCosInteraction]]
    simp
  · have heq : (fun u ↦ torusGrad (fun w ↦ twoPlayerCosInteraction.pot i j w
        (Dynamics.euclideanTorusMk 1 u)) z₁) = fun _ ↦ torusGrad (cosMode 0) z₁ := by
      ext1 u
      rw [show (fun w ↦ twoPlayerCosInteraction.pot i j w (Dynamics.euclideanTorusMk 1 u)) =
        fun w ↦ cosMode 0 w - cosMode 0 (Dynamics.euclideanTorusMk 1 u) from by
          ext w; simp [twoPlayerCosInteraction, hij]]
      simpa using torusGrad_sub ((isTorusContDiff_cosMode 0).of_le (by simp))
        (isTorusContDiff_const 1 (cosMode 0 (Dynamics.euclideanTorusMk 1 u))) z₁
    rw [heq]; simp

/-- All cross-Hessian Lipschitz constants of `twoPlayerCosInteraction` vanish, so $M_2 = 0$. -/
theorem interactionM2_twoPlayerCosInteraction_eq_zero :
    interactionM2 twoPlayerCosInteraction = 0 := by
  have hc : ∀ i j : Fin 2, interactionCrossLipConst twoPlayerCosInteraction i j = 0 := by
    intro i j; rw [interactionCrossLipConst_def]; split_ifs
    · rfl
    · simp [crossHessian_twoPlayerCosInteraction_eq_zero]
  simp [interactionM2_def, hc]

/-- The non-uniform stationary Gibbs measure $\nu_*^\tau \propto \exp(-\cos(2\pi x)/\tau)\,dx$ on
`Dynamics.EuclideanTorus 1`. -/
@[expose] def nuStar (τ : ℝ) : Measure (Dynamics.EuclideanTorus 1) :=
  (euclideanTorusHaar 1).tilted (fun z ↦ -cosMode 0 z / τ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.nuStar`. -/
lemma nuStar_def (τ : ℝ) :
    nuStar τ = (euclideanTorusHaar 1).tilted (fun z ↦ -cosMode 0 z / τ) := rfl

/-- Density of `nuStar τ` with respect to `euclideanTorusHaar 1`. -/
@[expose] def nuStarDensity (τ : ℝ) (z : Dynamics.EuclideanTorus 1) : ℝ :=
  Real.exp (-cosMode 0 z / τ) / ∫ y, Real.exp (-cosMode 0 y / τ) ∂euclideanTorusHaar 1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.nuStarDensity`. -/
lemma nuStarDensity_def (τ : ℝ) (z : Dynamics.EuclideanTorus 1) : nuStarDensity τ z =
    Real.exp (-cosMode 0 z / τ) / ∫ y, Real.exp (-cosMode 0 y / τ) ∂euclideanTorusHaar 1 := rfl

/-- Strict positivity of `PaperLib.ProbabilityTheory.nuStarDensity`. -/
lemma nuStarDensity_pos (τ : ℝ) (z : Dynamics.EuclideanTorus 1) : 0 < nuStarDensity τ z :=
  div_pos (Real.exp_pos _) (integral_exp_pos (integrable_exp_neg_div_of_mem_Icc (τ := τ)
    (isTorusContDiff_cosMode 0).continuous.aestronglyMeasurable (.of_forall fun w ↦ by
      obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk 1 w
      rw [cosMode_mk]; exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)))

/-- `PaperLib.ProbabilityTheory.nuStar τ` is a probability measure. -/
theorem isProbabilityMeasure_nuStar (τ : ℝ) : IsProbabilityMeasure (nuStar τ) :=
  isProbabilityMeasure_proximalGibbs_of_continuous τ (isTorusContDiff_cosMode 0).continuous

/-- For `0 < τ`, `nuStar τ` is genuinely non-uniform: `nuStar τ ≠ euclideanTorusHaar 1`. -/
theorem nuStar_ne_euclideanTorusHaar {τ : ℝ} (hτ : 0 < τ) :
    nuStar τ ≠ euclideanTorusHaar 1 := by
  intro heq
  have hrn : Measure.rnDeriv (nuStar τ) (euclideanTorusHaar 1) =ᵐ[euclideanTorusHaar 1]
      fun z ↦ ENNReal.ofReal (nuStarDensity τ z) := by
    rw [nuStar_def]
    exact MeasureTheory.rnDeriv_tilted_left_self
      ((isTorusContDiff_cosMode 0).continuous.neg.mul_const τ⁻¹ |>.aemeasurable.congr
        (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm))
  have hrn1 : Measure.rnDeriv (nuStar τ) (euclideanTorusHaar 1) =ᵐ[euclideanTorusHaar 1] 1 := by
    rw [heq]; exact Measure.rnDeriv_self _
  have hdens : ∀ᵐ z ∂euclideanTorusHaar 1, nuStarDensity τ z = 1 := by
    filter_upwards [hrn, hrn1] with z hz hz1
    have h1 : ENNReal.ofReal (nuStarDensity τ z) = ENNReal.ofReal 1 := by simp [← hz, hz1]
    exact (ENNReal.ofReal_eq_ofReal_iff (nuStarDensity_pos τ z).le zero_le_one).mp h1
  let Q : Set (EuclideanSpace ℝ (Fin 1)) := {x | ∀ i, x.ofLp i ∈ Ioc (0 : ℝ) 1}
  have hQ_ae : ∀ᵐ x ∂(volume.restrict Q),
      nuStarDensity τ (Dynamics.euclideanTorusMk 1 x) = 1 := by
    rw [show Q = {x | ∀ i : Fin 1, x.ofLp i ∈
      Ioc (((0 : Fin 1 → ℤ) i : ℝ)) (((0 : Fin 1 → ℤ) i : ℝ) + 1)} by simp [Q]]
    exact (measurePreserving_euclideanTorusMk_Ioc 1 0).quasiMeasurePreserving.ae hdens
  have h_exists_on : ∀ {a b : ℝ}, 0 ≤ a → a < b → b < 1 →
      ∃ x : EuclideanSpace ℝ (Fin 1),
        nuStarDensity τ (Dynamics.euclideanTorusMk 1 x) = 1 ∧ x.ofLp 0 ∈ Ioo a b := by
    intro a b ha hab hb
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ Ioo a b}
    have hU_open : IsOpen U := isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)
    have hU_ne : U.Nonempty := ⟨WithLp.toLp 2 (fun _ ↦ (a + b) / 2), by
      change (a + b) / 2 ∈ Ioo a b; exact ⟨by linarith, by linarith⟩⟩
    have hU_sub : U ⊆ Q := fun x hx i ↦ by
      have hi : i = 0 := Subsingleton.elim i 0; subst hi
      exact ⟨ha.trans_lt hx.1, hx.2.le.trans hb.le⟩
    have hne : NeZero (volume.restrict U) := ⟨by
      simp [Measure.restrict_eq_zero, (hU_open.measure_pos volume hU_ne).ne']⟩
    exact (Filter.Eventually.and (ae_mono (Measure.restrict_mono hU_sub le_rfl) hQ_ae)
      (ae_restrict_mem hU_open.measurableSet)).exists
  obtain ⟨x₁, hx₁_eq, hx₁_in⟩ := h_exists_on le_rfl (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  obtain ⟨x₂, hx₂_eq, hx₂_in⟩ := h_exists_on (by norm_num)
    (by norm_num : (1 / 4 : ℝ) < 3 / 4) (by norm_num)
  have hZ_ne : (∫ y, Real.exp (-cosMode 0 y / τ) ∂euclideanTorusHaar 1) ≠ 0 :=
    (integral_exp_pos (integrable_exp_neg_div_of_mem_Icc (τ := τ)
      (isTorusContDiff_cosMode 0).continuous.aestronglyMeasurable (.of_forall fun w ↦ by
        obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk 1 w
        rw [cosMode_mk]; exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩))).ne'
  have hd := Real.exp_eq_exp.mp (mul_right_cancel₀ (inv_ne_zero hZ_ne) (by
    simpa only [nuStarDensity, cosMode_mk, div_eq_mul_inv] using hx₁_eq.trans hx₂_eq.symm))
  have hcos_eq : Real.cos (2 * π * x₁.ofLp 0) = Real.cos (2 * π * x₂.ofLp 0) :=
    neg_inj.mp (mul_right_cancel₀ (inv_ne_zero hτ.ne') hd)
  have hpos : 0 < Real.cos (2 * π * x₁.ofLp 0) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [hx₁_in.1, Real.pi_pos], by nlinarith [hx₁_in.2, Real.pi_pos]⟩
  have hneg : Real.cos (2 * π * x₂.ofLp 0) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
    (by nlinarith [hx₂_in.1, Real.pi_pos]) (by nlinarith [hx₂_in.2, Real.pi_pos])
  linarith

private lemma proximalPotential_twoPlayerCosInteraction_nuStar (τ₀ : ℝ) (t : ℝ) (i : Fin 2) :
    proximalPotential twoPlayerCosInteraction (fun _ _ ↦ nuStar τ₀) t i =
      fun x ↦ cosMode 0 x - ∫ y, cosMode 0 y ∂nuStar τ₀ := by
  ext x; have hprob : IsProbabilityMeasure (nuStar τ₀) := isProbabilityMeasure_nuStar τ₀
  have h_er : Finset.univ.erase i = {1 - i} := by fin_cases i <;> decide
  have hne : i ≠ 1 - i := by fin_cases i <;> decide
  rw [proximalPotential_apply, multiInteraction_apply, h_er, Finset.sum_singleton,
    interactionStar_apply, show (fun y ↦ twoPlayerCosInteraction.pot i (1 - i) x y) =
      fun y ↦ cosMode 0 x - cosMode 0 y from by ext y; simp [twoPlayerCosInteraction, hne],
    integral_sub (integrable_const _)
      ((isTorusContDiff_cosMode 0).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)), integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma nuStarDensity_drift_add_diff_eq_zero {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (C : ℝ) (w : Dynamics.EuclideanTorus 1) :
    nuStarDensity τ₀ w • torusGrad (fun x ↦ cosMode 0 x - C) w +
      τ₀ • torusGrad (nuStarDensity τ₀) w = 0 := by
  have hcos1 : IsTorusContDiff 1 (cosMode 0) := (isTorusContDiff_cosMode 0).of_le (by simp)
  have hV_grad : torusGrad (fun x ↦ cosMode 0 x - C) w = torusGrad (cosMode 0) w := by
    simpa using torusGrad_sub hcos1 (isTorusContDiff_const 1 C) w
  let Z : ℝ := ∫ y, Real.exp (-cosMode 0 y / τ₀) ∂euclideanTorusHaar 1
  have harg : IsTorusContDiff 1 (fun z ↦ -cosMode 0 z / τ₀) := by
    simpa [div_eq_mul_inv] using (hcos1.neg).mul (isTorusContDiff_const 1 τ₀⁻¹)
  have hp_grad : torusGrad (nuStarDensity τ₀) w =
      (-(τ₀⁻¹ * nuStarDensity τ₀ w)) • torusGrad (cosMode 0) w := by
    rw [show nuStarDensity τ₀ = Z⁻¹ • fun z ↦ Real.exp (-cosMode 0 z / τ₀) from by
        ext z; simp [nuStarDensity, Z, div_eq_inv_mul],
      torusGrad_smul, torusGrad_exp harg,
      show (fun z ↦ -cosMode 0 z / τ₀) = (-τ₀⁻¹) • cosMode 0 by ext z; simp [div_eq_mul_inv]; ring,
      torusGrad_smul, smul_smul, smul_smul]
    congr 1; dsimp [nuStarDensity, Z]; ring
  rw [hV_grad, hp_grad, smul_smul, ← add_smul]
  convert zero_smul ℝ (torusGrad (cosMode 0) w); field_simp [hτ₀.ne']; ring

private lemma torusDiv_add {d : ℕ} {X Y : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d)}
    (hX : IsTorusContDiff 1 X) (hY : IsTorusContDiff 1 Y) (z : Dynamics.EuclideanTorus d) :
    torusDiv (fun w ↦ X w + Y w) z = torusDiv X z + torusDiv Y z := by
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z
  rw [torusDiv_mk, torusDiv_mk, torusDiv_mk]
  change ∑ i, (fderiv ℝ ((X ∘ Dynamics.euclideanTorusMk d) +
    (Y ∘ Dynamics.euclideanTorusMk d)) x (EuclideanSpace.single i 1)).ofLp i = _
  rw [((hX.differentiable one_ne_zero x).hasFDerivAt.add
    (hY.differentiable one_ne_zero x).hasFDerivAt).fderiv]; simp [Finset.sum_add_distrib]

private lemma torusDiv_const_smul {d : ℕ} (c : ℝ)
    {X : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d)}
    (hX : IsTorusContDiff 1 X) (z : Dynamics.EuclideanTorus d) :
    torusDiv (fun w ↦ c • X w) z = c * torusDiv X z := by
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z; rw [torusDiv_mk, torusDiv_mk]
  change ∑ i, (fderiv ℝ (c • (X ∘ Dynamics.euclideanTorusMk d)) x
    (EuclideanSpace.single i 1)).ofLp i = _
  rw [((hX.differentiable one_ne_zero x).hasFDerivAt.const_smul c).fderiv]; simp [Finset.mul_sum]

/-- The non-uniform Gibbs pair `(nuStar τ₀, nuStar τ₀)` yields a stationary positive-time regular
flow for `twoPlayerCosInteraction` at any constant temperature `τ₀ > 0` and rate `α₀ ≥ 0`. -/
theorem isRegularTimeAveragedFlow_twoPlayerCosInteraction_nuStar {τ₀ α₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hα₀ : 0 ≤ α₀) :
    IsRegularTimeAveragedFlow twoPlayerCosInteraction (fun _ ↦ τ₀) (fun _ ↦ α₀)
      (fun _ _ ↦ nuStarDensity τ₀) (fun _ _ ↦ nuStarDensity τ₀) (fun _ _ _ ↦ (0 : ℝ)) := by
  have hprob : IsProbabilityMeasure (nuStar τ₀) := isProbabilityMeasure_nuStar τ₀
  have hcos_cd : IsTorusContDiff ∞ (cosMode 0) := isTorusContDiff_cosMode 0
  let Z : ℝ := ∫ y, Real.exp (-cosMode 0 y / τ₀) ∂euclideanTorusHaar 1
  have hp_cd : IsTorusContDiff 2 (nuStarDensity τ₀) := by
    rw [show nuStarDensity τ₀ = fun z ↦ Z⁻¹ * Real.exp (-τ₀⁻¹ * cosMode 0 z) from by
      ext z; simp [nuStarDensity, Z, div_eq_inv_mul]]
    exact (((hcos_cd.of_le (by simp)).const_smul (-τ₀⁻¹)).exp).const_smul Z⁻¹
  let V : Dynamics.EuclideanTorus 1 → ℝ := fun x ↦ cosMode 0 x - ∫ y, cosMode 0 y ∂nuStar τ₀
  have hV_cd : IsTorusContDiff 2 V := (hcos_cd.of_le (by simp)).sub (isTorusContDiff_const 2 _)
  have hC : ∀ i t, proximalPotential twoPlayerCosInteraction
      (fun j s ↦ (euclideanTorusHaar 1).withDensity (ENNReal.ofReal ∘ nuStarDensity τ₀)) t i =
      V := fun i t ↦ proximalPotential_twoPlayerCosInteraction_nuStar τ₀ t i
  have hint_haar : ∀ {f : Dynamics.EuclideanTorus 1 → ℝ},
      Continuous f → Integrable f (euclideanTorusHaar 1) :=
    fun hf ↦ hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨⟨fun _ _ ↦ hτ₀, continuousOn_const, fun _ _ ↦ hα₀, continuousOn_const,
    fun _ _ _ ↦ hprob, fun _ _ _ ↦ hprob, fun _ _ _ ↦ continuousOn_const,
    fun _ _ _ ↦ continuousOn_const, fun i s t _ _ φ hφ ↦ ?_, fun _ _ _ _ _ _ _ ↦ by simp⟩,
    contDiffOn_const, fun _ _ _ ↦ nuStarDensity_pos τ₀, fun _ _ _ ↦ hp_cd,
    fun _ ↦ (hp_cd.continuous.comp
      (continuous_snd : Continuous (Prod.snd : ℝ × Dynamics.EuclideanTorus 1 → _))).continuousOn,
    fun _ ↦ continuousOn_const, fun _ t _ z ↦ hasDerivAt_const t (nuStarDensity τ₀ z),
    fun i t _ z ↦ ?_, fun _ _ _ z ↦ (nuStarDensity_pos τ₀ z).le,
    fun _ _ _ ↦ hp_cd.integrable_euclideanTorusHaar,
    fun _ _ _ ↦ hint_haar (Real.continuous_mul_log.comp hp_cd.continuous),
    fun _ _ _ _ _ ↦ ?_, fun _ t₀ t _ _ ↦ .of_forall fun z ↦ ?_⟩
  · rw [sub_self]
    have h0 : ∀ r, ∫ z, (τ₀ * euclideanTorusLaplacian φ z - inner ℝ (torusGrad (proximalPotential
        twoPlayerCosInteraction (fun _ _ ↦ (euclideanTorusHaar 1).withDensity
          (ENNReal.ofReal ∘ nuStarDensity τ₀)) r i) z) (torusGrad φ z))
        ∂((euclideanTorusHaar 1).withDensity (ENNReal.ofReal ∘ nuStarDensity τ₀)) = 0 := by
      intro r
      rw [hC i r, show (euclideanTorusHaar 1).withDensity (ENNReal.ofReal ∘ nuStarDensity τ₀) =
          (euclideanTorusHaar 1).withDensity fun x ↦ ENNReal.ofReal (nuStarDensity τ₀ x) from rfl,
        TauCeti.Probability.integral_withDensity_ofReal hp_cd.continuous.aemeasurable
          (.of_forall fun z ↦ (nuStarDensity_pos τ₀ z).le)]
      have hint1 : Integrable (fun z ↦ nuStarDensity τ₀ z * (τ₀ * euclideanTorusLaplacian φ z))
          (euclideanTorusHaar 1) := hint_haar (hp_cd.continuous.mul
        ((continuous_const : Continuous fun _ ↦ τ₀).mul (continuous_euclideanTorusLaplacian
          (hφ.of_le (by simp)))))
      have hint2 : Integrable (fun z ↦ nuStarDensity τ₀ z * inner ℝ (torusGrad V z)
          (torusGrad φ z)) (euclideanTorusHaar 1) := hint_haar (hp_cd.continuous.mul
        ((continuous_torusGrad (hV_cd.of_le (by simp))).inner
          (continuous_torusGrad (hφ.of_le (by simp)))))
      have hint1' : Integrable (fun z ↦ -(τ₀ * inner ℝ (torusGrad (nuStarDensity τ₀) z)
          (torusGrad φ z))) (euclideanTorusHaar 1) := hint_haar
        (((continuous_const : Continuous fun _ ↦ τ₀).mul ((continuous_torusGrad
          (hp_cd.of_le (by simp))).inner (continuous_torusGrad (hφ.of_le (by simp))))).neg)
      simp_rw [smul_eq_mul, mul_sub]
      rw [integral_sub hint1 hint2,
        show (fun z ↦ nuStarDensity τ₀ z * (τ₀ * euclideanTorusLaplacian φ z)) =
          fun z ↦ τ₀ * (nuStarDensity τ₀ z * euclideanTorusLaplacian φ z) from by ext z; ring,
        integral_const_mul, integral_mul_euclideanTorusLaplacian_eq_neg_integral_inner_torusGrad
          (hp_cd.of_le (by simp)) (hφ.of_le (by simp)), mul_neg, ← integral_const_mul,
        ← integral_neg, ← integral_sub hint1' hint2]
      refine integral_eq_zero_of_ae (.of_forall fun z ↦ ?_)
      dsimp only [Pi.zero_apply]
      have hzero : nuStarDensity τ₀ z • torusGrad V z + τ₀ • torusGrad (nuStarDensity τ₀) z = 0 :=
        nuStarDensity_drift_add_diff_eq_zero hτ₀ (∫ y, cosMode 0 y ∂nuStar τ₀) z
      rw [← real_inner_smul_left, ← real_inner_smul_left, ← neg_add',
        ← inner_add_left, add_comm, hzero, inner_zero_left, neg_zero]
    simp_rw [h0]; simp
  · rw [hC i t, euclideanTorusLaplacian_eq_torusDiv_torusGrad hp_cd,
      ← torusDiv_const_smul τ₀ (isTorusContDiff_torusGrad hp_cd (m := 1) (by norm_num)),
      ← torusDiv_add ((hp_cd.of_le (by simp)).smul (isTorusContDiff_torusGrad hV_cd (m := 1)
        (by norm_num))) ((isTorusContDiff_torusGrad hp_cd (m := 1) (by norm_num)).const_smul τ₀),
      show (fun w ↦ nuStarDensity τ₀ w • torusGrad V w + τ₀ • torusGrad (nuStarDensity τ₀) w) =
        fun _ ↦ 0 from funext (nuStarDensity_drift_add_diff_eq_zero hτ₀ _)]
    obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk 1 z
    have hf0 : ((fun _ : Dynamics.EuclideanTorus 1 ↦ (0 : EuclideanSpace ℝ (Fin 1))) ∘
        Dynamics.euclideanTorusMk 1) = fun _ ↦ 0 := rfl
    rw [torusDiv_mk, hf0, fderiv_const_apply]; simp
  · obtain ⟨z₀, _, hz₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      hp_cd.continuous.continuousOn
    exact ⟨nuStarDensity τ₀ z₀, nuStarDensity_pos τ₀ z₀, fun _ _ z ↦ hz₀ (mem_univ z)⟩
  · have hc : ∀ r, cumAvgRate (fun _ ↦ α₀) r = α₀ * r := fun r ↦ by simp [cumAvgRate_def, mul_comm]
    have hd : ∀ r ∈ uIcc t₀ t, HasDerivAt (fun s ↦ Real.exp (-(α₀ * t - α₀ * s)))
        (α₀ * Real.exp (-(α₀ * t - α₀ * r))) r := fun r _ ↦
      ((((hasDerivAt_id r).const_mul α₀).const_sub (α₀ * t)).neg.exp).congr_deriv (by simp; ring)
    have hint : IntervalIntegrable (fun r ↦ α₀ * Real.exp (-(α₀ * t - α₀ * r))) volume t₀ t :=
      (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.sub (continuous_const.mul continuous_id)).neg))).intervalIntegrable
        t₀ t
    have hftc : ∫ r in t₀..t, α₀ * Real.exp (-(α₀ * t - α₀ * r)) =
        1 - Real.exp (-(α₀ * t - α₀ * t₀)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; simp
    simp_rw [hc, intervalIntegral.integral_mul_const, hftc]; ring

/-- Along the stationary Gibbs pair `(nuStar τ₀, nuStar τ₀)`, `sLyapunov = 0` for all `t`. -/
theorem sLyapunov_twoPlayerCosInteraction_nuStar (τ₀ : ℝ) (t : ℝ) :
    sLyapunov twoPlayerCosInteraction (fun _ ↦ τ₀) (fun _ _ ↦ nuStar τ₀)
      (fun _ _ ↦ nuStar τ₀) t = 0 := by
  have hprob : IsProbabilityMeasure (nuStar τ₀) := isProbabilityMeasure_nuStar τ₀
  have href : ∀ i : Fin 2, proximalRefMeasure twoPlayerCosInteraction (fun _ ↦ τ₀)
      (fun _ _ ↦ nuStar τ₀) t i = nuStar τ₀ := fun i ↦ by
    rw [proximalRefMeasure_apply, proximalPotential_twoPlayerCosInteraction_nuStar,
      proximalGibbs_sub_const]; rfl
  rw [sLyapunov_def, rEntropy_def, hatREntropy_def]; simp_rw [href]; simp

end StationaryGibbsWitness

end PaperLib.ProbabilityTheory
