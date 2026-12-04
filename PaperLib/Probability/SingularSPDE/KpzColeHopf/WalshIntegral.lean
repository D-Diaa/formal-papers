module

public import PaperLib.Probability.SingularSPDE.TorusWhiteNoise
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Integration

/-!
# Periodic Walsh Stochastic Integral and Canonical White-Noise Filtration

Construction (under standard Lean axioms) and uniqueness of the periodic Itô–Walsh stochastic
integral on
$(0, T] \times \mathbb{T}^1$ driven by space-time white noise $W$, together with the null-completed
white-noise filtration and predictability criteria for adapted space-time integrands.

## Main declarations

* `completeSubMeasurableSpace`, `measurable_of_ae_eq_complete`, `whiteNoiseFiltration`,
  `whiteNoiseFiltration_causal_past`, `whiteNoiseFiltration_indep_future`.
* `indepFun_of_indep_indicator`, `integral_mul_whiteNoise_eq_zero_of_future`,
  `integral_mul_whiteNoise_mul_whiteNoise_of_future`.
* `walshIsometryOf`, `walshIntegralOf`, `isTorusWalshIntegralFor_walshIntegralOf`,
  `exists_isTorusWalshIntegralFor`.
* `walsh_ae_eq`, `walsh_congr_integrand`,
  `walsh_aestronglyMeasurable_of_support_le`.
-/

public section

open Filter MeasureTheory Set Topology UnitAddTorus
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory.KpzColeHopf

section CompleteFiltration

variable {Ω : Type*}

/-- Null-completion of a sub-$\sigma$-algebra $m_0 \le m_\Omega$ inside $m_\Omega$ relative to a
measure $\mu$. -/
@[instance_reducible]
def completeSubMeasurableSpace (m₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (_hm₀ : m₀ ≤ mΩ) : MeasurableSpace Ω where
  MeasurableSet' s := MeasurableSet[mΩ] s ∧ ∃ t : Set Ω, MeasurableSet[m₀] t ∧ s =ᵐ[μ] t
  measurableSet_empty := ⟨MeasurableSet.empty, ∅, @MeasurableSet.empty _ m₀, EventuallyEqSet.rfl⟩
  measurableSet_compl s hs := by
    rcases hs with ⟨hsΩ, t, ht0, hst⟩
    exact ⟨hsΩ.compl, tᶜ, ht0.compl, hst.compl⟩
  measurableSet_iUnion f hf := by
    choose g hg0 hgf using fun n ↦ (hf n).2
    refine ⟨MeasurableSet.iUnion fun n ↦ (hf n).1, ⋃ n, g n, MeasurableSet.iUnion hg0, ?_⟩
    filter_upwards [ae_all_iff.mpr hgf] with om hom
    exact ⟨fun h ↦ let ⟨n, hn⟩ := mem_iUnion.mp h; mem_iUnion.mpr ⟨n, (hom n).mp hn⟩,
      fun h ↦ let ⟨n, hn⟩ := mem_iUnion.mp h; mem_iUnion.mpr ⟨n, (hom n).mpr hn⟩⟩

lemma le_completeSubMeasurableSpace (m₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (hm₀ : m₀ ≤ mΩ) : m₀ ≤ completeSubMeasurableSpace m₀ μ hm₀ :=
  fun s hs ↦ ⟨hm₀ s hs, s, hs, EventuallyEqSet.rfl⟩

lemma completeSubMeasurableSpace_le (m₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (hm₀ : m₀ ≤ mΩ) : completeSubMeasurableSpace m₀ μ hm₀ ≤ mΩ :=
  fun _ hs ↦ hs.1

lemma completeSubMeasurableSpace_mono {m₁ m₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ) (h₁₂ : m₁ ≤ m₂) :
    completeSubMeasurableSpace m₁ μ h₁ ≤ completeSubMeasurableSpace m₂ μ h₂ :=
  fun _ ⟨hsΩ, t, ht1, hst⟩ ↦ ⟨hsΩ, t, h₁₂ t ht1, hst⟩

/-- An ambient-measurable function equal $\mu$-a.e. to an $m_0$-measurable function is measurable
for the null-completed sub-$\sigma$-algebra. -/
theorem measurable_of_ae_eq_complete {α : Type*} [MeasurableSpace α]
    {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} (hm₀ : m₀ ≤ mΩ)
    {f g : Ω → α} (hf : Measurable[mΩ] f) (hg : Measurable[m₀] g) (hfg : f =ᵐ[μ] g) :
    Measurable[completeSubMeasurableSpace m₀ μ hm₀] f :=
  fun s hs ↦ ⟨hf hs, g ⁻¹' s, hg hs, hfg.preimage s⟩

/-- An ambient-measurable function equal $\mu$-a.e. to a function measurable for the null-completed
sub-$\sigma$-algebra is itself measurable for that sub-$\sigma$-algebra. -/
theorem measurable_of_ae_eq_complete' {α : Type*} [MeasurableSpace α]
    {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} (hm₀ : m₀ ≤ mΩ)
    {f g : Ω → α} (hf : Measurable[mΩ] f)
    (hg : Measurable[completeSubMeasurableSpace m₀ μ hm₀] g) (hfg : f =ᵐ[μ] g) :
    Measurable[completeSubMeasurableSpace m₀ μ hm₀] f := by
  intro s hs
  rcases hg hs with ⟨_, t, ht0, hgt⟩
  exact ⟨hf hs, t, ht0, (hfg.preimage s).trans hgt⟩

variable [mΩ : MeasurableSpace Ω]

/-- Canonical $m_\Omega$-measurable representative of $W(\varphi)$. -/
noncomputable def whiteNoiseMk {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) (φ : ℝ × UnitAddTorus (Fin 1) → ℝ) : Ω → ℝ :=
  (hW.memLp_two φ).aemeasurable.mk (W φ)

lemma measurable_whiteNoiseMk {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) (φ : ℝ × UnitAddTorus (Fin 1) → ℝ) :
    Measurable (whiteNoiseMk hW φ) :=
  (hW.memLp_two φ).aemeasurable.measurable_mk

lemma whiteNoise_ae_eq_mk {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) (φ : ℝ × UnitAddTorus (Fin 1) → ℝ) :
    W φ =ᵐ[μ] whiteNoiseMk hW φ :=
  (hW.memLp_two φ).aemeasurable.ae_eq_mk

private abbrev PastTestSpace (t : ℝ) : Type :=
  {φ : ℝ × UnitAddTorus (Fin 1) → ℝ //
    MemLp φ 2 (torusSpaceTimeMeasure 1) ∧ ∀ z : ℝ × UnitAddTorus (Fin 1), t < z.1 → φ z = 0}

@[instance_reducible]
private noncomputable def rawPastSigma {μ : Measure Ω} {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) (t : ℝ) : MeasurableSpace Ω :=
  ⨆ φ : PastTestSpace t, MeasurableSpace.comap (whiteNoiseMk hW φ.1) inferInstance

private lemma rawPastSigma_le {μ : Measure Ω} {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) (t : ℝ) : rawPastSigma hW t ≤ mΩ :=
  iSup_le fun φ ↦ (measurable_whiteNoiseMk hW φ.1).comap_le

private lemma rawPastSigma_mono {μ : Measure Ω} {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) {s t : ℝ} (hst : s ≤ t) :
    rawPastSigma hW s ≤ rawPastSigma hW t :=
  iSup_le fun φ ↦ le_iSup_of_le ⟨φ.1, φ.2.1, fun z hz ↦ φ.2.2 z (lt_of_le_of_lt hst hz)⟩ le_rfl

/-- Canonical null-completed filtration generated by the space-time white noise $W$. -/
noncomputable def whiteNoiseFiltration (μ : Measure Ω) (W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ)
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) : Filtration ℝ mΩ where
  seq t := completeSubMeasurableSpace (rawPastSigma hW t) μ (rawPastSigma_le hW t)
  mono' _ _ hst := completeSubMeasurableSpace_mono _ _ (rawPastSigma_mono hW hst)
  le' _ := completeSubMeasurableSpace_le _ _ _

/-- Null-completion stability of `whiteNoiseFiltration` at every time $t$. -/
theorem whiteNoiseFiltration_measurable_of_ae_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure Ω} {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) (t : ℝ) {f g : Ω → α}
    (hf : Measurable[mΩ] f) (hg : Measurable[whiteNoiseFiltration μ W hW t] g)
    (hfg : f =ᵐ[μ] g) : Measurable[whiteNoiseFiltration μ W hW t] f :=
  measurable_of_ae_eq_complete' (rawPastSigma_le hW t) hf hg hfg

/-- Past white-noise pairings supported on $\{s \le t\}$ are almost surely measurable for
`whiteNoiseFiltration`. -/
theorem whiteNoiseFiltration_causal_past {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) (t : ℝ) (_ht : 0 ≤ t)
    (ψ : ℝ × UnitAddTorus (Fin 1) → ℝ) (hψ : MemLp ψ 2 (torusSpaceTimeMeasure 1))
    (hsupp : ∀ z : ℝ × UnitAddTorus (Fin 1), t < z.1 → ψ z = 0) :
    ∃ Y : Ω → ℝ, Measurable[whiteNoiseFiltration μ W hW t] Y ∧ W ψ =ᵐ[μ] Y := by
  refine ⟨whiteNoiseMk hW ψ, ?_, whiteNoise_ae_eq_mk hW ψ⟩
  have hraw : Measurable[rawPastSigma hW t] (whiteNoiseMk hW ψ) :=
    (Measurable.of_comap_le (le_iSup_of_le (⟨ψ, hψ, hsupp⟩ : PastTestSpace t) le_rfl))
  exact hraw.mono (le_completeSubMeasurableSpace _ _ (rawPastSigma_le hW t)) le_rfl

private lemma indepFun_congr_right {μ : Measure Ω} {f g₁ g₂ : Ω → ℝ}
    (h : IndepFun f g₁ μ) (hgg : g₁ =ᵐ[μ] g₂) : IndepFun f g₂ μ := by
  have hind := indepFun_iff_measure_inter_preimage_eq_mul.mp h
  refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s u hs hu ↦ ?_
  have hu_ae : (g₁ ⁻¹' u : Set Ω) =ᵐ[μ] (g₂ ⁻¹' u : Set Ω) := hgg.preimage u
  have hinter : (f ⁻¹' s ∩ g₁ ⁻¹' u : Set Ω) =ᵐ[μ] (f ⁻¹' s ∩ g₂ ⁻¹' u : Set Ω) :=
    EventuallyEqSet.rfl.inter hu_ae
  rw [← measure_congr hinter, ← measure_congr hu_ae]
  exact hind s u hs hu

/-- Future white-noise pairings supported on $\{s > t\}$ are independent of every event in
`whiteNoiseFiltration`. -/
theorem whiteNoiseFiltration_indep_future {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) (t : ℝ) (_ht : 0 ≤ t)
    (ψ : ℝ × UnitAddTorus (Fin 1) → ℝ) (hψ : MemLp ψ 2 (torusSpaceTimeMeasure 1))
    (hsupp : ∀ z : ℝ × UnitAddTorus (Fin 1), z.1 ≤ t → ψ z = 0)
    (A : Set Ω) (hA : MeasurableSet[whiteNoiseFiltration μ W hW t] A) :
    IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ := by
  rcases hA with ⟨_, B, hB_raw, hAB⟩
  let X : Unit → Ω → ℝ := fun _ ↦ W ψ
  let Y : PastTestSpace t → Ω → ℝ := fun φ ↦ whiteNoiseMk hW φ.1
  have hXY_gp : IsGaussianProcess (Sum.elim X Y) μ := by
    have hcomp := hW.isGaussianProcess.comp_right
      (Sum.elim (fun _ : Unit ↦ ψ) (fun φ : PastTestSpace t ↦ φ.1))
    refine hcomp.congr fun i ↦ ?_
    cases i with
    | inl u => exact EventuallyEq.rfl
    | inr φ => exact whiteNoise_ae_eq_mk hW φ.1
  have hcov0 : ∀ (u : Unit) (φ : PastTestSpace t), cov[X u, Y φ; μ] = 0 := fun _ φ ↦ by
    have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
    have hmk_lp : MemLp (whiteNoiseMk hW φ.1) 2 μ :=
      (hW.memLp_two φ.1).ae_eq (whiteNoise_ae_eq_mk hW φ.1)
    have hmean_mk : ∫ om, whiteNoiseMk hW φ.1 om ∂μ = 0 :=
      (integral_congr_ae (whiteNoise_ae_eq_mk hW φ.1).symm).trans (hW.integral_eq_zero φ.1 φ.2.1)
    have hmul_mk : ∫ om, W ψ om * whiteNoiseMk hW φ.1 om ∂μ =
        ∫ z, ψ z * φ.1 z ∂torusSpaceTimeMeasure 1 := by
      have hae : (fun om ↦ W ψ om * whiteNoiseMk hW φ.1 om) =ᵐ[μ] fun om ↦ W ψ om * W φ.1 om := by
        filter_upwards [(whiteNoise_ae_eq_mk hW φ.1).symm] with om hom; rw [hom]
      exact (integral_congr_ae hae).trans (hW.integral_mul_eq ψ φ.1 hψ φ.2.1)
    have hzero : (fun z : ℝ × UnitAddTorus (Fin 1) ↦ ψ z * φ.1 z) = 0 := by
      ext z
      by_cases hz : z.1 ≤ t
      · simp [hsupp z hz]
      · simp [φ.2.2 z (not_le.mp hz)]
    dsimp only [X, Y]
    rw [covariance_eq_sub (hW.memLp_two ψ) hmk_lp, hmean_mk, mul_zero, sub_zero]
    simpa [Pi.mul_apply, hzero] using hmul_mk
  have hind_proc : IndepFun (fun (om : Ω) (_ : Unit) ↦ W ψ om) (fun (om : Ω) φ ↦ Y φ om) μ :=
    hXY_gp.indepFun_of_covariance_eq_zero (fun _ ↦ (hW.memLp_two ψ).aemeasurable)
      (fun φ ↦ (measurable_whiteNoiseMk hW φ.1).aemeasurable) hcov0
  have hind_W : IndepFun (W ψ) (fun (om : Ω) φ ↦ Y φ om) μ := by
    simpa [Function.comp_def] using hind_proc.comp (measurable_pi_apply ()) measurable_id
  have hcomap : MeasurableSpace.comap (fun om (φ : PastTestSpace t) ↦ Y φ om) MeasurableSpace.pi =
      rawPastSigma hW t := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    exact iSup_congr fun φ ↦ MeasurableSpace.comap_comp
  have hind_B : IndepFun (W ψ) (B.indicator fun _ ↦ (1 : ℝ)) μ := by
    have hB_meas : Measurable[rawPastSigma hW t] (B.indicator fun _ ↦ (1 : ℝ)) :=
      measurable_const.indicator hB_raw
    exact indep_of_indep_of_le_right hind_W (hcomap ▸ hB_meas.comap_le)
  have hind_ae : (B.indicator fun _ ↦ (1 : ℝ)) =ᵐ[μ] (A.indicator fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hAB] with om hom
    by_cases h : om ∈ A
    · have h' : om ∈ B := hom.mp h; simp [h, h']
    · have h' : om ∉ B := fun hb ↦ h (hom.mpr hb); simp [h, h']
  exact indepFun_congr_right hind_B hind_ae

end CompleteFiltration

section IndependenceHelpers

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Independence against all $m$-measurable indicator functions implies independence against every
$m$-measurable real random variable. -/
theorem indepFun_of_indep_indicator {μ : Measure Ω} {m : MeasurableSpace Ω}
    {Z Y : Ω → ℝ}
    (hind : ∀ A : Set Ω, MeasurableSet[m] A → IndepFun Z (A.indicator fun _ ↦ (1 : ℝ)) μ)
    (hY : Measurable[m] Y) : IndepFun Z Y μ := by
  refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s u hs hu ↦ ?_
  let A : Set Ω := Y ⁻¹' u
  have hA : MeasurableSet[m] A := hY hu
  have hpre : (A.indicator fun _ ↦ (1 : ℝ)) ⁻¹' ({1} : Set ℝ) = A := by
    ext om; by_cases h : om ∈ A <;> simp [h]
  simpa only [hpre] using
    indepFun_iff_measure_inter_preimage_eq_mul.mp (hind A hA) s {1} hs (measurableSet_singleton 1)

/-- Almost-sure linearity for differences of white noise tests. -/
lemma whiteNoise_map_sub {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) {φ₁ φ₂ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (h₁ : MemLp φ₁ 2 (torusSpaceTimeMeasure 1))
    (h₂ : MemLp φ₂ 2 (torusSpaceTimeMeasure 1)) :
    W (φ₁ - φ₂) =ᵐ[μ] W φ₁ - W φ₂ := by
  have heq : φ₁ - φ₂ = φ₁ + (-1 : ℝ) • φ₂ := by ext z; simp [sub_eq_add_neg]
  rw [heq]
  filter_upwards [hW.map_add φ₁ ((-1 : ℝ) • φ₂) h₁ (h₂.const_smul (-1)),
    hW.map_smul (-1) φ₂ h₂] with om hadd hsmul
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  ring

/-- Zero expectation of the product of an $\mathcal{F}_t$-measurable $L^2$ random variable with a
future white-noise test. -/
theorem integral_mul_whiteNoise_eq_zero_of_future {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    (hind_fut : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × UnitAddTorus (Fin 1) → ℝ,
      MemLp ψ 2 (torusSpaceTimeMeasure 1) → (∀ z, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A → IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ)
    {t : ℝ} (ht : 0 ≤ t) {ψ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hψ : MemLp ψ 2 (torusSpaceTimeMeasure 1))
    (hsupp : ∀ z : ℝ × UnitAddTorus (Fin 1), z.1 ≤ t → ψ z = 0)
    {Y : Ω → ℝ} (hYm : Measurable[ℱ t] Y) (hY2 : MemLp Y 2 μ) :
    ∫ om, Y om * W ψ om ∂μ = 0 := by
  have hind : IndepFun Y (W ψ) μ :=
    (indepFun_of_indep_indicator (hind_fut t ht ψ hψ hsupp) hYm).symm
  rw [hind.integral_fun_mul_eq_mul_integral hY2.aestronglyMeasurable
    (hW.memLp_two ψ).aestronglyMeasurable, hW.integral_eq_zero ψ hψ, mul_zero]

private lemma integral_mul_whiteNoise_sq_of_future {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    (hind_fut : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × UnitAddTorus (Fin 1) → ℝ,
      MemLp ψ 2 (torusSpaceTimeMeasure 1) → (∀ z, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A → IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ)
    {t : ℝ} (ht : 0 ≤ t) {ψ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hψ : MemLp ψ 2 (torusSpaceTimeMeasure 1))
    (hsupp : ∀ z : ℝ × UnitAddTorus (Fin 1), z.1 ≤ t → ψ z = 0)
    {Y : Ω → ℝ} (hYm : Measurable[ℱ t] Y) (hYb : MemLp Y ⊤ μ) :
    ∫ om, Y om * (W ψ om) ^ 2 ∂μ =
      (∫ om, Y om ∂μ) * ∫ z, (ψ z) ^ 2 ∂torusSpaceTimeMeasure 1 := by
  have hind1 : IndepFun Y (W ψ) μ :=
    (indepFun_of_indep_indicator (hind_fut t ht ψ hψ hsupp) hYm).symm
  have hind2 : IndepFun Y (fun om ↦ (W ψ om) ^ 2) μ := by
    simpa [Function.comp_def] using hind1.comp measurable_id (measurable_id.pow_const 2)
  have hsq_asm : AEStronglyMeasurable (fun om ↦ (W ψ om) ^ 2) μ :=
    ((hW.memLp_two ψ).aestronglyMeasurable.pow 2)
  rw [hind2.integral_fun_mul_eq_mul_integral hYb.aestronglyMeasurable hsq_asm]
  congr 1
  simpa only [sq] using hW.integral_mul_eq ψ ψ hψ hψ

/-- Factorization $\mathbb{E}[Y\,W(\psi_1) W(\psi_2)] = \mathbb{E}[Y]\,\langle \psi_1,
\psi_2\rangle$ for bounded $\mathcal{F}_t$-measurable $Y$ and future tests $\psi_1, \psi_2$
supported on $\{s > t\}$, proved via polarization using only single-test independence. -/
theorem integral_mul_whiteNoise_mul_whiteNoise_of_future {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    (hind_fut : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × UnitAddTorus (Fin 1) → ℝ,
      MemLp ψ 2 (torusSpaceTimeMeasure 1) → (∀ z, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A → IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ)
    {t : ℝ} (ht : 0 ≤ t) {ψ₁ ψ₂ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (h₁ : MemLp ψ₁ 2 (torusSpaceTimeMeasure 1))
    (h₂ : MemLp ψ₂ 2 (torusSpaceTimeMeasure 1))
    (hsupp₁ : ∀ z : ℝ × UnitAddTorus (Fin 1), z.1 ≤ t → ψ₁ z = 0)
    (hsupp₂ : ∀ z : ℝ × UnitAddTorus (Fin 1), z.1 ≤ t → ψ₂ z = 0)
    {Y : Ω → ℝ} (hYm : Measurable[ℱ t] Y) (hYb : MemLp Y ⊤ μ) :
    ∫ om, Y om * (W ψ₁ om * W ψ₂ om) ∂μ =
      (∫ om, Y om ∂μ) * ∫ z, ψ₁ z * ψ₂ z ∂torusSpaceTimeMeasure 1 := by
  let ψp := ψ₁ + ψ₂
  let ψm := ψ₁ - ψ₂
  have hψp : MemLp ψp 2 (torusSpaceTimeMeasure 1) := h₁.add h₂
  have hψm : MemLp ψm 2 (torusSpaceTimeMeasure 1) := h₁.sub h₂
  have hsp : ∀ z : ℝ × UnitAddTorus (Fin 1), z.1 ≤ t → ψp z = 0 := fun z hz ↦ by
    simp [ψp, hsupp₁ z hz, hsupp₂ z hz]
  have hsm : ∀ z : ℝ × UnitAddTorus (Fin 1), z.1 ≤ t → ψm z = 0 := fun z hz ↦ by
    simp [ψm, hsupp₁ z hz, hsupp₂ z hz]
  have hae : (fun om ↦ Y om * (W ψ₁ om * W ψ₂ om)) =ᵐ[μ]
      fun om ↦ (1 / 4 : ℝ) * (Y om * (W ψp om) ^ 2 - Y om * (W ψm om) ^ 2) := by
    filter_upwards [hW.map_add ψ₁ ψ₂ h₁ h₂, whiteNoise_map_sub hW h₁ h₂] with om hadd hsub
    dsimp only [ψp, ψm]
    rw [hadd, hsub, Pi.add_apply, Pi.sub_apply]; ring
  have hint_p : Integrable (fun om ↦ Y om * (W ψp om) ^ 2) μ := by
    have hsq : MemLp (fun om ↦ (W ψp om) ^ 2) 1 μ := by
      simpa only [sq] using (hW.memLp_two ψp).fun_mul (hW.memLp_two ψp)
    exact memLp_one_iff_integrable.mp (hYb.fun_mul hsq)
  have hint_m : Integrable (fun om ↦ Y om * (W ψm om) ^ 2) μ := by
    have hsq : MemLp (fun om ↦ (W ψm om) ^ 2) 1 μ := by
      simpa only [sq] using (hW.memLp_two ψm).fun_mul (hW.memLp_two ψm)
    exact memLp_one_iff_integrable.mp (hYb.fun_mul hsq)
  rw [integral_congr_ae hae, integral_const_mul, integral_sub hint_p hint_m,
    integral_mul_whiteNoise_sq_of_future hW hind_fut ht hψp hsp hYm hYb,
    integral_mul_whiteNoise_sq_of_future hW hind_fut ht hψm hsm hYm hYb,
    ← mul_sub, ← integral_sub hψp.integrable_sq hψm.integrable_sq, ← mul_assoc,
    mul_comm (1 / 4 : ℝ), mul_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [ψp, ψm, Pi.add_apply, Pi.sub_apply]; ring

end IndependenceHelpers

section WalshConstruction

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Indicator-weighted rectangle kernel $\mathbf{1}_{(a, b]}(s)\,\varphi(y)$ on
$\mathbb{R} \times \mathbb{T}^1$. -/
@[expose] noncomputable def rectKernel (a b : ℝ) (φ : UnitAddTorus (Fin 1) → ℝ)
    (z : ℝ × UnitAddTorus (Fin 1)) : ℝ :=
  if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0

@[simp] lemma rectKernel_apply (a b : ℝ) (φ : UnitAddTorus (Fin 1) → ℝ)
    (z : ℝ × UnitAddTorus (Fin 1)) :
    rectKernel a b φ z = if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0 := rfl

lemma memLp_two_prod_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    {f : α → ℝ} {g : β → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun p : α × β ↦ f p.1 * g p.2) 2 (μ.prod ν) := by
  have hasm : AEStronglyMeasurable (fun p : α × β ↦ f p.1 * g p.2) (μ.prod ν) :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  refine (memLp_two_iff_integrable_sq hasm).mpr ?_
  exact (hf.integrable_sq.mul_prod hg.integrable_sq).congr (.of_forall fun _ ↦ (mul_pow _ _ 2).symm)

lemma memLp_rectKernel (a b : ℝ) {φ : UnitAddTorus (Fin 1) → ℝ}
    (hφ : MemLp φ 2 (volume : Measure (UnitAddTorus (Fin 1)))) :
    MemLp (rectKernel a b φ) 2 (torusSpaceTimeMeasure 1) := by
  have hind : MemLp ((Ioc a b).indicator fun _ : ℝ ↦ (1 : ℝ)) 2 (volume : Measure ℝ) :=
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1
      (Or.inr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  have hprod : MemLp (fun z : ℝ × UnitAddTorus (Fin 1) ↦
      (Ioc a b).indicator (fun _ : ℝ ↦ (1 : ℝ)) z.1 * φ z.2) 2 (torusSpaceTimeMeasure 1) :=
    memLp_two_prod_mul hind hφ
  refine hprod.ae_eq (.of_forall fun z ↦ ?_)
  by_cases hz : a < z.1 ∧ z.1 ≤ b
  · simp [rectKernel, hz, Set.mem_Ioc]
  · simp [rectKernel, hz, Set.mem_Ioc]

lemma memLp_rectProd {μ : Measure Ω} (a b : ℝ) {φ : UnitAddTorus (Fin 1) → ℝ}
    (hφ : MemLp φ 2 (volume : Measure (UnitAddTorus (Fin 1))))
    {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    MemLp (fun p : (ℝ × UnitAddTorus (Fin 1)) × Ω ↦
      if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) 2
      ((torusSpaceTimeMeasure 1).prod μ) := by
  have hprod := memLp_two_prod_mul (memLp_rectKernel a b hφ) hY
  refine hprod.ae_eq (.of_forall fun p ↦ ?_)
  by_cases hp : a < p.1.1 ∧ p.1.1 ≤ b <;> simp [rectKernel, hp]

private structure WalshDetGen (T : ℝ) where
  ψ : ℝ × UnitAddTorus (Fin 1) → ℝ
  hψ : MemLp ψ 2 (torusSpaceTimeMeasure 1)
  hsupp : ∀ z : ℝ × UnitAddTorus (Fin 1), z.1 ∉ Ioc 0 T → ψ z = 0

private structure WalshRectGen (ℱ : Filtration ℝ mΩ) (μ : Measure Ω) (T : ℝ) where
  a : ℝ
  b : ℝ
  φ : UnitAddTorus (Fin 1) → ℝ
  Y : Ω → ℝ
  ha : 0 ≤ a
  hab : a ≤ b
  hbT : b ≤ T
  hφ : MemLp φ 2 (volume : Measure (UnitAddTorus (Fin 1)))
  hYm : Measurable[ℱ a] Y
  hYb : MemLp Y ⊤ μ

private abbrev WalshGen (ℱ : Filtration ℝ mΩ) (μ : Measure Ω) (T : ℝ) :=
  WalshDetGen T ⊕ WalshRectGen ℱ μ T

private noncomputable def walshGenFun {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}
    (g : WalshGen ℱ μ T) : (ℝ × UnitAddTorus (Fin 1)) × Ω → ℝ :=
  match g with
  | Sum.inl d => fun p ↦ d.ψ p.1
  | Sum.inr r => fun p ↦ if r.a < p.1.1 ∧ p.1.1 ≤ r.b then r.φ p.1.2 * r.Y p.2 else 0

private lemma walshGenFun_memLp {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℝ} (g : WalshGen ℱ μ T) :
    MemLp (walshGenFun g) 2 ((torusSpaceTimeMeasure 1).prod μ) := by
  cases g with
  | inl d => exact d.hψ.comp_fst μ
  | inr r => exact memLp_rectProd r.a r.b r.hφ (r.hYb.mono_exponent le_top)

private noncomputable def walshGenToSub {ℱ : Filtration ℝ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℝ} (g : WalshGen ℱ μ T) :
    torusWalshPredictableSubspace μ ℱ T := by
  refine ⟨(walshGenFun_memLp g).toLp (walshGenFun g), Submodule.le_topologicalClosure _
    (Submodule.subset_span ?_)⟩
  cases g with
  | inl d =>
    exact Or.inl ⟨d.ψ, d.hψ, walshGenFun_memLp (ℱ := ℱ) (Sum.inl d), d.hsupp, rfl⟩
  | inr r =>
    exact Or.inr ⟨r.a, r.b, r.φ, r.Y, walshGenFun_memLp (Sum.inr r),
      r.ha, r.hab, r.hbT, r.hφ, r.hYm, r.hYb, rfl⟩

private noncomputable def walshGenOutFun {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}
    (W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ) (g : WalshGen ℱ μ T) : Ω → ℝ :=
  match g with
  | Sum.inl d => W d.ψ
  | Sum.inr r => fun om ↦ r.Y om * W (rectKernel r.a r.b r.φ) om

private lemma walshGenOutFun_memLp {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) (g : WalshGen ℱ μ T) :
    MemLp (walshGenOutFun W g) 2 μ := by
  cases g with
  | inl d => exact hW.memLp_two d.ψ
  | inr r => exact r.hYb.fun_mul (hW.memLp_two (rectKernel r.a r.b r.φ))

private noncomputable def walshGenToL2 {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) (g : WalshGen ℱ μ T) : Lp ℝ 2 μ :=
  (walshGenOutFun_memLp hW g).toLp (walshGenOutFun W g)

private lemma inner_walshGen_det_rect {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    (hcausal : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × UnitAddTorus (Fin 1) → ℝ,
      MemLp ψ 2 (torusSpaceTimeMeasure 1) → (∀ z, t < z.1 → ψ z = 0) →
      ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y)
    (hind_fut : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × UnitAddTorus (Fin 1) → ℝ,
      MemLp ψ 2 (torusSpaceTimeMeasure 1) → (∀ z, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A → IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ)
    (d : WalshDetGen T) (r : WalshRectGen ℱ μ T) :
    ∫ om, W d.ψ om * (r.Y om * W (rectKernel r.a r.b r.φ) om) ∂μ =
      (∫ om, r.Y om ∂μ) * ∫ z, d.ψ z * rectKernel r.a r.b r.φ z ∂torusSpaceTimeMeasure 1 := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  let ψ₁ : ℝ × UnitAddTorus (Fin 1) → ℝ := fun z ↦ if z.1 ≤ r.a then d.ψ z else 0
  let ψ₂ : ℝ × UnitAddTorus (Fin 1) → ℝ := fun z ↦ if r.a < z.1 then d.ψ z else 0
  have hψ₁ : MemLp ψ₁ 2 (torusSpaceTimeMeasure 1) := by
    have hs : MeasurableSet {z : ℝ × UnitAddTorus (Fin 1) | z.1 ≤ r.a} :=
      measurableSet_le measurable_fst measurable_const
    refine (d.hψ.indicator hs.nullMeasurableSet).ae_eq (.of_forall fun z ↦ ?_)
    by_cases hz : z.1 ≤ r.a <;> simp [ψ₁, Set.indicator, hz]
  have hψ₂ : MemLp ψ₂ 2 (torusSpaceTimeMeasure 1) := by
    have hs : MeasurableSet {z : ℝ × UnitAddTorus (Fin 1) | r.a < z.1} :=
      measurableSet_lt measurable_const measurable_fst
    refine (d.hψ.indicator hs.nullMeasurableSet).ae_eq (.of_forall fun z ↦ ?_)
    by_cases hz : r.a < z.1 <;> simp [ψ₂, Set.indicator, hz]
  have hsplit : d.ψ = ψ₁ + ψ₂ := by
    ext z; by_cases hz : z.1 ≤ r.a
    · simp [ψ₁, ψ₂, hz, not_lt.mpr hz]
    · simp [ψ₁, ψ₂, hz, not_le.mp hz]
  have hrect_lp : MemLp (rectKernel r.a r.b r.φ) 2 (torusSpaceTimeMeasure 1) :=
    memLp_rectKernel r.a r.b r.hφ
  have hrect_supp : ∀ z : ℝ × UnitAddTorus (Fin 1), z.1 ≤ r.a → rectKernel r.a r.b r.φ z = 0 :=
    fun z hz ↦ by simp [rectKernel, not_lt.mpr hz]
  have hae : (fun om ↦ W d.ψ om * (r.Y om * W (rectKernel r.a r.b r.φ) om)) =ᵐ[μ]
      fun om ↦ (r.Y om * W ψ₁ om) * W (rectKernel r.a r.b r.φ) om +
        r.Y om * (W ψ₂ om * W (rectKernel r.a r.b r.φ) om) := by
    have hadd := hW.map_add ψ₁ ψ₂ hψ₁ hψ₂
    rw [← hsplit] at hadd
    filter_upwards [hadd] with om hom
    simp only [hom, Pi.add_apply]; ring
  have hint1 : Integrable (fun om ↦ (r.Y om * W ψ₁ om) * W (rectKernel r.a r.b r.φ) om) μ :=
    ((r.hYb.fun_mul (hW.memLp_two ψ₁) : MemLp _ 2 μ)).integrable_mul
      (hW.memLp_two (rectKernel r.a r.b r.φ))
  have hint2 : Integrable (fun om ↦ r.Y om * (W ψ₂ om * W (rectKernel r.a r.b r.φ) om)) μ := by
    have hprod : MemLp (fun om ↦ W ψ₂ om * W (rectKernel r.a r.b r.φ) om) 1 μ :=
      (hW.memLp_two ψ₂).fun_mul (hW.memLp_two (rectKernel r.a r.b r.φ))
    exact memLp_one_iff_integrable.mp (r.hYb.fun_mul hprod)
  obtain ⟨Z, hZm, hZae⟩ := hcausal r.a r.ha ψ₁ hψ₁ fun z hz ↦ by simp [ψ₁, not_le.mpr hz]
  have hzero1 : ∫ om, (r.Y om * W ψ₁ om) * W (rectKernel r.a r.b r.φ) om ∂μ = 0 := by
    have hcongr : (fun om ↦ (r.Y om * W ψ₁ om) * W (rectKernel r.a r.b r.φ) om) =ᵐ[μ]
        fun om ↦ (r.Y om * Z om) * W (rectKernel r.a r.b r.φ) om := by
      filter_upwards [hZae] with om hom; rw [hom]
    rw [integral_congr_ae hcongr]
    exact integral_mul_whiteNoise_eq_zero_of_future hW hind_fut r.ha hrect_lp hrect_supp
      (r.hYm.mul hZm) (r.hYb.fun_mul ((hW.memLp_two ψ₁).ae_eq hZae))
  rw [integral_congr_ae hae, integral_add hint1 hint2, hzero1, zero_add,
    integral_mul_whiteNoise_mul_whiteNoise_of_future hW hind_fut r.ha hψ₂ hrect_lp
      (fun z hz ↦ by simp [ψ₂, not_lt.mpr hz]) hrect_supp r.hYm r.hYb]
  congr 1
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  by_cases hz : r.a < z.1 ∧ z.1 ≤ r.b
  · simp [ψ₂, rectKernel, hz]
  · simp [rectKernel, hz]

private lemma inner_walshGen_rect_rect_le {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    (hcausal : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × UnitAddTorus (Fin 1) → ℝ,
      MemLp ψ 2 (torusSpaceTimeMeasure 1) → (∀ z, t < z.1 → ψ z = 0) →
      ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y)
    (hind_fut : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × UnitAddTorus (Fin 1) → ℝ,
      MemLp ψ 2 (torusSpaceTimeMeasure 1) → (∀ z, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A → IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ)
    (r₁ r₂ : WalshRectGen ℱ μ T) (hle : r₁.a ≤ r₂.a) :
    ∫ om, (r₁.Y om * W (rectKernel r₁.a r₁.b r₁.φ) om) *
        (r₂.Y om * W (rectKernel r₂.a r₂.b r₂.φ) om) ∂μ =
      (∫ om, r₁.Y om * r₂.Y om ∂μ) *
        ∫ z, rectKernel r₁.a r₁.b r₁.φ z * rectKernel r₂.a r₂.b r₂.φ z
          ∂torusSpaceTimeMeasure 1 := by
  let c : ℝ := min r₁.b r₂.a
  let ψ₁ : ℝ × UnitAddTorus (Fin 1) → ℝ := rectKernel r₁.a c r₁.φ
  let ψ₂ : ℝ × UnitAddTorus (Fin 1) → ℝ := rectKernel c r₁.b r₁.φ
  let ψ₃ : ℝ × UnitAddTorus (Fin 1) → ℝ := rectKernel r₂.a r₂.b r₂.φ
  have hψ₁ : MemLp ψ₁ 2 (torusSpaceTimeMeasure 1) := memLp_rectKernel r₁.a c r₁.hφ
  have hψ₂ : MemLp ψ₂ 2 (torusSpaceTimeMeasure 1) := memLp_rectKernel c r₁.b r₁.hφ
  have hψ₃ : MemLp ψ₃ 2 (torusSpaceTimeMeasure 1) := memLp_rectKernel r₂.a r₂.b r₂.hφ
  have hsplit : rectKernel r₁.a r₁.b r₁.φ = ψ₁ + ψ₂ := by
    ext z; dsimp only [rectKernel, ψ₁, ψ₂, Pi.add_apply]
    by_cases h0 : r₁.a < z.1 ∧ z.1 ≤ r₁.b
    · rw [ite_eq_left h0]
      by_cases hc : z.1 ≤ c
      · have h1 : r₁.a < z.1 ∧ z.1 ≤ c := ⟨h0.1, hc⟩
        have h2 : ¬ (c < z.1 ∧ z.1 ≤ r₁.b) := fun h ↦ not_lt.mpr hc h.1
        rw [ite_eq_left h1, ite_eq_right h2, add_zero]
      · have h1 : ¬ (r₁.a < z.1 ∧ z.1 ≤ c) := fun h ↦ hc h.2
        have h2 : c < z.1 ∧ z.1 ≤ r₁.b := ⟨not_le.mp hc, h0.2⟩
        rw [ite_eq_right h1, ite_eq_left h2, zero_add]
    · have h1 : ¬ (r₁.a < z.1 ∧ z.1 ≤ c) := fun h ↦ h0 ⟨h.1, h.2.trans (min_le_left _ _)⟩
      have h2 : ¬ (c < z.1 ∧ z.1 ≤ r₁.b) :=
        fun h ↦ h0 ⟨lt_of_le_of_lt (le_min r₁.hab hle) h.1, h.2⟩
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, add_zero]
  have hY12m : Measurable[ℱ r₂.a] (fun om ↦ r₁.Y om * r₂.Y om) :=
    (r₁.hYm.mono (ℱ.mono hle) le_rfl).mul r₂.hYm
  have hY12b : MemLp (fun om ↦ r₁.Y om * r₂.Y om) ⊤ μ := r₁.hYb.fun_mul r₂.hYb
  have hsupp₃ : ∀ z : ℝ × UnitAddTorus (Fin 1), z.1 ≤ r₂.a → ψ₃ z = 0 := fun z hz ↦ by
    simp [ψ₃, not_lt.mpr hz]
  have hae : (fun om ↦ (r₁.Y om * W (rectKernel r₁.a r₁.b r₁.φ) om) *
        (r₂.Y om * W ψ₃ om)) =ᵐ[μ]
      fun om ↦ ((r₁.Y om * r₂.Y om) * W ψ₁ om) * W ψ₃ om +
        (r₁.Y om * r₂.Y om) * (W ψ₂ om * W ψ₃ om) := by
    have hadd := hW.map_add ψ₁ ψ₂ hψ₁ hψ₂
    rw [← hsplit] at hadd
    filter_upwards [hadd] with om hom
    simp only [hom, Pi.add_apply]; ring
  have hint1 : Integrable (fun om ↦ ((r₁.Y om * r₂.Y om) * W ψ₁ om) * W ψ₃ om) μ :=
    ((hY12b.fun_mul (hW.memLp_two ψ₁) : MemLp _ 2 μ)).integrable_mul (hW.memLp_two ψ₃)
  have hint2 : Integrable (fun om ↦ (r₁.Y om * r₂.Y om) * (W ψ₂ om * W ψ₃ om)) μ :=
    memLp_one_iff_integrable.mp
      (hY12b.fun_mul ((hW.memLp_two ψ₂).fun_mul (hW.memLp_two ψ₃) : MemLp _ 1 μ))
  obtain ⟨Z, hZm, hZae⟩ := hcausal r₂.a r₂.ha ψ₁ hψ₁ fun z hz ↦ by
    have : ¬ z.1 ≤ c := not_le.mpr (lt_of_le_of_lt (min_le_right _ _) hz)
    simp [ψ₁, this]
  have hzero1 : ∫ om, ((r₁.Y om * r₂.Y om) * W ψ₁ om) * W ψ₃ om ∂μ = 0 := by
    have hcongr : (fun om ↦ ((r₁.Y om * r₂.Y om) * W ψ₁ om) * W ψ₃ om) =ᵐ[μ]
        fun om ↦ ((r₁.Y om * r₂.Y om) * Z om) * W ψ₃ om := by
      filter_upwards [hZae] with om hom; rw [hom]
    rw [integral_congr_ae hcongr]
    exact integral_mul_whiteNoise_eq_zero_of_future hW hind_fut r₂.ha hψ₃ hsupp₃
      (hY12m.mul hZm) (hY12b.fun_mul ((hW.memLp_two ψ₁).ae_eq hZae))
  have hsupp₂ : ∀ z : ℝ × UnitAddTorus (Fin 1), z.1 ≤ r₂.a → ψ₂ z = 0 := fun z hz ↦ by
    dsimp only [ψ₂, rectKernel, c]
    by_cases hbr : r₁.b ≤ r₂.a
    · have hnot : ¬ (min r₁.b r₂.a < z.1 ∧ z.1 ≤ r₁.b) := by
        rw [min_eq_left hbr]; intro h; linarith [h.1, h.2]
      exact ite_eq_right hnot
    · have hnot : ¬ (min r₁.b r₂.a < z.1 ∧ z.1 ≤ r₁.b) := by
        rw [min_eq_right (le_of_not_ge hbr)]; intro h; linarith [h.1, hz]
      exact ite_eq_right hnot
  rw [integral_congr_ae hae, integral_add hint1 hint2, hzero1, zero_add,
    integral_mul_whiteNoise_mul_whiteNoise_of_future hW hind_fut r₂.ha hψ₂ hψ₃ hsupp₂ hsupp₃
      hY12m hY12b]
  congr 1
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  by_cases hz : r₂.a < z.1 ∧ z.1 ≤ r₂.b
  · have hnot1 : ¬ (r₁.a < z.1 ∧ z.1 ≤ c) := fun h ↦
      not_lt.mpr (h.2.trans (min_le_right _ _)) hz.1
    have heq : rectKernel r₁.a r₁.b r₁.φ z = ψ₂ z := by
      rw [hsplit, Pi.add_apply]; simp [ψ₁, hnot1]
    rw [heq]
  · simp [ψ₃, hz]

private lemma inner_walshGen_eq {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℝ} {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    (hcausal : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × UnitAddTorus (Fin 1) → ℝ,
      MemLp ψ 2 (torusSpaceTimeMeasure 1) → (∀ z, t < z.1 → ψ z = 0) →
      ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y)
    (hind_fut : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × UnitAddTorus (Fin 1) → ℝ,
      MemLp ψ 2 (torusSpaceTimeMeasure 1) → (∀ z, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A → IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ)
    (g₁ g₂ : WalshGen ℱ μ T) :
    inner ℝ (walshGenToL2 hW g₁) (walshGenToL2 hW g₂) =
      inner ℝ (walshGenToSub g₁) (walshGenToSub g₂) := by
  have hlhs : inner ℝ (walshGenToL2 hW g₁) (walshGenToL2 hW g₂) =
      ∫ om, walshGenOutFun W g₁ om * walshGenOutFun W g₂ om ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(walshGenOutFun_memLp hW g₁).coeFn_toLp,
      (walshGenOutFun_memLp hW g₂).coeFn_toLp] with om h1 h2
    dsimp only [walshGenToL2]
    rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
  have hrhs : inner ℝ (walshGenToSub g₁) (walshGenToSub g₂) =
      ∫ p, walshGenFun g₁ p * walshGenFun g₂ p ∂((torusSpaceTimeMeasure 1).prod μ) := by
    change inner ℝ (walshGenToSub g₁).1 (walshGenToSub g₂).1 = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(walshGenFun_memLp g₁).coeFn_toLp,
      (walshGenFun_memLp g₂).coeFn_toLp] with p h1 h2
    dsimp only [walshGenToSub]
    rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
  rw [hlhs, hrhs]
  cases g₁ with
  | inl d₁ =>
    cases g₂ with
    | inl d₂ =>
      dsimp only [walshGenOutFun, walshGenFun]
      have hprod : (fun p : (ℝ × UnitAddTorus (Fin 1)) × Ω ↦ d₁.ψ p.1 * d₂.ψ p.1) =
          fun p ↦ (d₁.ψ p.1 * d₂.ψ p.1) * (1 : ℝ) := funext fun _ ↦ (mul_one _).symm
      rw [hW.integral_mul_eq d₁.ψ d₂.ψ d₁.hψ d₂.hψ, hprod,
        integral_prod_mul (f := fun z ↦ d₁.ψ z * d₂.ψ z) (g := fun _ : Ω ↦ (1 : ℝ))]
      simp
    | inr r₂ =>
      have hprod : (fun p : (ℝ × UnitAddTorus (Fin 1)) × Ω ↦
          walshGenFun (Sum.inl d₁ : WalshGen ℱ μ T) p * walshGenFun (Sum.inr r₂) p) =
          fun p ↦ (d₁.ψ p.1 * rectKernel r₂.a r₂.b r₂.φ p.1) * r₂.Y p.2 := by
        ext ⟨z, om⟩; dsimp only [walshGenFun, rectKernel]
        by_cases hz : r₂.a < z.1 ∧ z.1 ≤ r₂.b <;> simp [hz, mul_assoc]
      dsimp only [walshGenOutFun]
      rw [hprod, integral_prod_mul (f := fun z ↦ d₁.ψ z * rectKernel r₂.a r₂.b r₂.φ z)
        (g := r₂.Y), mul_comm]
      exact inner_walshGen_det_rect hW hcausal hind_fut d₁ r₂
  | inr r₁ =>
    cases g₂ with
    | inl d₂ =>
      have hprod : (fun p : (ℝ × UnitAddTorus (Fin 1)) × Ω ↦
          walshGenFun (Sum.inr r₁) p * walshGenFun (Sum.inl d₂ : WalshGen ℱ μ T) p) =
          fun p ↦ (d₂.ψ p.1 * rectKernel r₁.a r₁.b r₁.φ p.1) * r₁.Y p.2 := by
        ext ⟨z, om⟩; dsimp only [walshGenFun, rectKernel]
        by_cases hz : r₁.a < z.1 ∧ z.1 ≤ r₁.b <;> simp [hz]; ring
      dsimp only [walshGenOutFun]
      rw [hprod, integral_prod_mul (f := fun z ↦ d₂.ψ z * rectKernel r₁.a r₁.b r₁.φ z)
        (g := r₁.Y), mul_comm]
      have hcomm : (∫ om, (r₁.Y om * W (rectKernel r₁.a r₁.b r₁.φ) om) * W d₂.ψ om ∂μ) =
          ∫ om, W d₂.ψ om * (r₁.Y om * W (rectKernel r₁.a r₁.b r₁.φ) om) ∂μ :=
        integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
      rw [hcomm]
      exact inner_walshGen_det_rect hW hcausal hind_fut d₂ r₁
    | inr r₂ =>
      have hprod : (fun p : (ℝ × UnitAddTorus (Fin 1)) × Ω ↦
          walshGenFun (Sum.inr r₁) p * walshGenFun (Sum.inr r₂) p) =
          fun p ↦ (rectKernel r₁.a r₁.b r₁.φ p.1 * rectKernel r₂.a r₂.b r₂.φ p.1) *
            (r₁.Y p.2 * r₂.Y p.2) := by
        ext ⟨z, om⟩; dsimp only [walshGenFun, rectKernel]
        by_cases h1 : r₁.a < z.1 ∧ z.1 ≤ r₁.b <;> by_cases h2 : r₂.a < z.1 ∧ z.1 ≤ r₂.b <;>
          simp [h1, h2]; ring
      dsimp only [walshGenOutFun]
      rw [hprod, integral_prod_mul
        (f := fun z ↦ rectKernel r₁.a r₁.b r₁.φ z * rectKernel r₂.a r₂.b r₂.φ z)
        (g := fun om ↦ r₁.Y om * r₂.Y om), mul_comm]
      rcases le_total r₁.a r₂.a with hle | hle
      · exact inner_walshGen_rect_rect_le hW hcausal hind_fut r₁ r₂ hle
      · have h1 : (∫ om, (r₁.Y om * W (rectKernel r₁.a r₁.b r₁.φ) om) *
            (r₂.Y om * W (rectKernel r₂.a r₂.b r₂.φ) om) ∂μ) =
            ∫ om, (r₂.Y om * W (rectKernel r₂.a r₂.b r₂.φ) om) *
              (r₁.Y om * W (rectKernel r₁.a r₁.b r₁.φ) om) ∂μ :=
          integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
        have h2 : (∫ om, r₁.Y om * r₂.Y om ∂μ) = ∫ om, r₂.Y om * r₁.Y om ∂μ :=
          integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
        have h3 : (∫ z, rectKernel r₁.a r₁.b r₁.φ z * rectKernel r₂.a r₂.b r₂.φ z
            ∂torusSpaceTimeMeasure 1) =
            ∫ z, rectKernel r₂.a r₂.b r₂.φ z * rectKernel r₁.a r₁.b r₁.φ z
              ∂torusSpaceTimeMeasure 1 :=
          integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
        rw [h1, h2, h3]
        exact inner_walshGen_rect_rect_le hW hcausal hind_fut r₂ r₁ hle

private lemma denseRange_walshGenSpan {ℱ : Filtration ℝ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℝ} :
    DenseRange (Finsupp.linearCombination ℝ (walshGenToSub (ℱ := ℱ) (μ := μ) (T := T))) := by
  let S : Set (Lp ℝ 2 ((torusSpaceTimeMeasure 1).prod μ)) :=
    {u | (∃ (ψ : ℝ × UnitAddTorus (Fin 1) → ℝ) (_ : MemLp ψ 2 (torusSpaceTimeMeasure 1))
        (h_lp : MemLp (fun p : (ℝ × UnitAddTorus (Fin 1)) × Ω ↦ ψ p.1) 2
          ((torusSpaceTimeMeasure 1).prod μ)),
        (∀ z : ℝ × UnitAddTorus (Fin 1), z.1 ∉ Ioc 0 T → ψ z = 0) ∧ u = h_lp.toLp _) ∨
      ∃ (a b : ℝ) (φ : UnitAddTorus (Fin 1) → ℝ) (Y : Ω → ℝ)
        (h_lp : MemLp (fun p : (ℝ × UnitAddTorus (Fin 1)) × Ω ↦
            if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0)
          2 ((torusSpaceTimeMeasure 1).prod μ)),
        0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ MemLp φ 2 (volume : Measure (UnitAddTorus (Fin 1))) ∧
          Measurable[ℱ a] Y ∧ MemLp Y ⊤ μ ∧ u = h_lp.toLp _}
  let e := Finsupp.linearCombination ℝ (walshGenToSub (ℱ := ℱ) (μ := μ) (T := T))
  have himg : Subtype.val '' Set.range e = (Submodule.span ℝ S : Set _) := by
    have hcomp : Subtype.val '' Set.range e =
        (LinearMap.range ((torusWalshPredictableSubspace μ ℱ T).subtype.comp e) : Set _) := by
      ext x; simp [Set.mem_image, Set.mem_range]
    rw [hcomp]
    have hrange : LinearMap.range ((torusWalshPredictableSubspace μ ℱ T).subtype.comp e) =
        Submodule.span ℝ S := by
      rw [LinearMap.range_comp, Finsupp.range_linearCombination, Submodule.map_span]
      congr 1
      ext u
      constructor
      · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
        cases g with
        | inl d =>
          exact Or.inl ⟨d.ψ, d.hψ, walshGenFun_memLp (ℱ := ℱ) (Sum.inl d), d.hsupp, rfl⟩
        | inr r => exact Or.inr ⟨r.a, r.b, r.φ, r.Y, walshGenFun_memLp (Sum.inr r),
            r.ha, r.hab, r.hbT, r.hφ, r.hYm, r.hYb, rfl⟩
      · rintro (⟨ψ, hψ, h_lp, hsupp, rfl⟩ | ⟨a, b, φ, Y, h_lp, ha, hab, hbT, hφ, hYm, hYb, rfl⟩)
        · refine ⟨walshGenToSub (Sum.inl ⟨ψ, hψ, hsupp⟩), ⟨Sum.inl ⟨ψ, hψ, hsupp⟩, rfl⟩, ?_⟩
          rfl
        · refine ⟨walshGenToSub (Sum.inr ⟨a, b, φ, Y, ha, hab, hbT, hφ, hYm, hYb⟩),
            ⟨Sum.inr ⟨a, b, φ, Y, ha, hab, hbT, hφ, hYm, hYb⟩, rfl⟩, ?_⟩
          rfl
    exact congrArg SetLike.coe hrange
  intro x
  change x ∈ closure (Set.range e)
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  change x.1 ∈ closure (Subtype.val '' Set.range e)
  rw [himg]
  exact x.2

/-- Linear $L^2$-isometry from the predictable Walsh subspace into $L^2(\mu)$ associated to any
filtration $\mathcal{F}$ satisfying causality and independent future increments. -/
noncomputable def walshIsometryOf {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    (hcausal : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × UnitAddTorus (Fin 1) → ℝ,
      MemLp ψ 2 (torusSpaceTimeMeasure 1) → (∀ z, t < z.1 → ψ z = 0) →
      ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y)
    (hind_fut : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × UnitAddTorus (Fin 1) → ℝ,
      MemLp ψ 2 (torusSpaceTimeMeasure 1) → (∀ z, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A → IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ) :
    torusWalshPredictableSubspace μ ℱ T →ₗᵢ[ℝ] Lp ℝ 2 μ := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  let e := Finsupp.linearCombination ℝ (walshGenToSub (ℱ := ℱ) (μ := μ) (T := T))
  let f := Finsupp.linearCombination ℝ (walshGenToL2 (ℱ := ℱ) (T := T) hW)
  refine f.extendOfIsometry (e := e) denseRange_walshGenSpan fun c ↦ ?_
  have hsq : ‖f c‖ ^ 2 = ‖e c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [e, f, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦ ?_
    rw [inner_walshGen_eq hW hcausal hind_fut g₂ g₁]
  nlinarith [norm_nonneg (f c), norm_nonneg (e c)]

lemma walshIsometryOf_integral_eq_zero {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    (hcausal : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × UnitAddTorus (Fin 1) → ℝ,
      MemLp ψ 2 (torusSpaceTimeMeasure 1) → (∀ z, t < z.1 → ψ z = 0) →
      ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y)
    (hind_fut : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × UnitAddTorus (Fin 1) → ℝ,
      MemLp ψ 2 (torusSpaceTimeMeasure 1) → (∀ z, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A → IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ)
    (u : torusWalshPredictableSubspace μ ℱ T) :
    ∫ om, walshIsometryOf hW hcausal hind_fut u om ∂μ = 0 := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  let oneLp : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp fun _ ↦ (1 : ℝ)
  have hint_eq : ∀ v : Lp ℝ 2 μ, (∫ om, v om ∂μ) = inner ℝ oneLp v := fun v ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with om hom
    dsimp only [oneLp]; rw [RCLike.inner_apply, conj_trivial, hom, mul_one]
  rw [hint_eq]
  let Φ : torusWalshPredictableSubspace μ ℱ T → ℝ :=
    fun x ↦ inner ℝ oneLp (walshIsometryOf hW hcausal hind_fut x)
  have hΦ_cont : Continuous Φ :=
    continuous_const.inner (walshIsometryOf hW hcausal hind_fut).continuous
  let e := Finsupp.linearCombination ℝ (walshGenToSub (ℱ := ℱ) (μ := μ) (T := T))
  refine denseRange_walshGenSpan.induction_on u (isClosed_eq hΦ_cont continuous_const) fun c ↦ ?_
  change Φ (e c) = 0; dsimp only [Φ]
  have hval : walshIsometryOf hW hcausal hind_fut (e c) =
      Finsupp.linearCombination ℝ (walshGenToL2 (ℱ := ℱ) (T := T) hW) c := by
    unfold walshIsometryOf
    exact LinearMap.extendOfIsometry_eq _ _ _ c
  rw [hval, Finsupp.linearCombination_apply, Finsupp.sum, inner_sum]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  rw [real_inner_smul_right, ← hint_eq]
  have h0 : ∫ om, walshGenToL2 (ℱ := ℱ) (T := T) hW g om ∂μ = 0 := by
    dsimp only [walshGenToL2]
    rw [integral_congr_ae (walshGenOutFun_memLp hW g).coeFn_toLp]
    cases g with
    | inl d => exact hW.integral_eq_zero d.ψ d.hψ
    | inr r =>
      exact integral_mul_whiteNoise_eq_zero_of_future hW hind_fut r.ha
        (memLp_rectKernel r.a r.b r.hφ)
        (fun z hz ↦ by simp [rectKernel, not_lt.mpr hz]) r.hYm (r.hYb.mono_exponent le_top)
  rw [h0, mul_zero]

/-- Periodic Walsh stochastic integral operator induced by `walshIsometryOf`. -/
noncomputable def walshIntegralOf {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} (T : ℝ)
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    (hcausal : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × UnitAddTorus (Fin 1) → ℝ,
      MemLp ψ 2 (torusSpaceTimeMeasure 1) → (∀ z, t < z.1 → ψ z = 0) →
      ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y)
    (hind_fut : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × UnitAddTorus (Fin 1) → ℝ,
      MemLp ψ 2 (torusSpaceTimeMeasure 1) → (∀ z, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A → IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ)
    (H : ℝ × UnitAddTorus (Fin 1) → Ω → ℝ) : Ω → ℝ :=
  @dite _ (IsTorusPredictableWalshIntegrand μ ℱ T H) (Classical.propDecidable _)
    (fun h ↦ (walshIsometryOf (T := T) hW hcausal hind_fut
      ⟨h.choose.toLp (Function.uncurry H), h.choose_spec⟩ : Ω → ℝ))
    (fun _ ↦ 0)

private lemma toLp_eq_of_memLp_eq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (hfg : f =ᵐ[ν] g) :
    hf.toLp f = hg.toLp g := by
  rw [Lp.ext_iff]
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp, hfg] with x h1 h2 h3
  exact (h1.trans h3).trans h2.symm

lemma norm_sq_toLp_eq_integral_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 ν) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx, sq]

private lemma walshIntegralOf_toLp_eq {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    (hcausal : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × UnitAddTorus (Fin 1) → ℝ,
      MemLp ψ 2 (torusSpaceTimeMeasure 1) → (∀ z, t < z.1 → ψ z = 0) →
      ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y)
    (hind_fut : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × UnitAddTorus (Fin 1) → ℝ,
      MemLp ψ 2 (torusSpaceTimeMeasure 1) → (∀ z, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A → IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ)
    {H : ℝ × UnitAddTorus (Fin 1) → Ω → ℝ} (hH : IsTorusPredictableWalshIntegrand μ ℱ T H)
    {u : torusWalshPredictableSubspace μ ℱ T}
    (hu : hH.choose.toLp (Function.uncurry H) = u.1) :
    walshIntegralOf T hW hcausal hind_fut H =
      (walshIsometryOf (T := T) hW hcausal hind_fut u : Ω → ℝ) := by
  rw [walshIntegralOf, dite_eq_left hH]
  have hsub : (⟨hH.choose.toLp (Function.uncurry H), hH.choose_spec⟩ :
      torusWalshPredictableSubspace μ ℱ T) = u := Subtype.ext hu
  rw [hsub]

/-- `walshIntegralOf` satisfies every axiom of `IsTorusWalshIntegralFor`. -/
theorem isTorusWalshIntegralFor_walshIntegralOf {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    (hcausal : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × UnitAddTorus (Fin 1) → ℝ,
      MemLp ψ 2 (torusSpaceTimeMeasure 1) → (∀ z, t < z.1 → ψ z = 0) →
      ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y)
    (hind_fut : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × UnitAddTorus (Fin 1) → ℝ,
      MemLp ψ 2 (torusSpaceTimeMeasure 1) → (∀ z, z.1 ≤ t → ψ z = 0) →
      ∀ A : Set Ω, MeasurableSet[ℱ t] A → IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ) :
    IsTorusWalshIntegralFor μ ℱ T W (walshIntegralOf T hW hcausal hind_fut) := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  let I := walshIsometryOf (ℱ := ℱ) (T := T) hW hcausal hind_fut
  have hgen : ∀ g : WalshGen ℱ μ T, I (walshGenToSub g) = walshGenToL2 hW g := fun g ↦ by
    dsimp only [I, walshIsometryOf]
    have h1 := LinearMap.extendOfIsometry_eq
      (f := Finsupp.linearCombination ℝ (walshGenToL2 (ℱ := ℱ) (T := T) hW))
      (e := Finsupp.linearCombination ℝ (walshGenToSub (ℱ := ℱ) (μ := μ) (T := T)))
      denseRange_walshGenSpan
      (fun c ↦ by
        have hsq : ‖Finsupp.linearCombination ℝ (walshGenToL2 (ℱ := ℱ) (T := T) hW) c‖ ^ 2 =
            ‖Finsupp.linearCombination ℝ (walshGenToSub (ℱ := ℱ) (μ := μ) (T := T)) c‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
            real_inner_smul_left, real_inner_smul_right]
          refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦ ?_
          rw [inner_walshGen_eq hW hcausal hind_fut g₂ g₁]
        nlinarith [norm_nonneg (Finsupp.linearCombination ℝ (walshGenToL2 (ℱ := ℱ) (T := T) hW) c),
          norm_nonneg (Finsupp.linearCombination ℝ (walshGenToSub (ℱ := ℱ) (μ := μ) (T := T)) c)])
      (Finsupp.single g 1)
    simpa only [Finsupp.linearCombination_single, one_smul] using h1
  refine ⟨hW, hcausal, hind_fut, ?_, ?_, ?_, ?_, ?_⟩
  · intro ψ hψ hsupp
    let d : WalshDetGen T := ⟨ψ, hψ, hsupp⟩
    let u := walshGenToSub (ℱ := ℱ) (μ := μ) (T := T) (Sum.inl d)
    have hH : IsTorusPredictableWalshIntegrand μ ℱ T (fun z _ ↦ ψ z) :=
      ⟨walshGenFun_memLp (Sum.inl d : WalshGen ℱ μ T), u.2⟩
    have hu : hH.choose.toLp (Function.uncurry fun z _ ↦ ψ z) = u.1 :=
      toLp_eq_of_memLp_eq _ (walshGenFun_memLp (Sum.inl d : WalshGen ℱ μ T)) EventuallyEq.rfl
    rw [walshIntegralOf_toLp_eq hW hcausal hind_fut hH hu, hgen (Sum.inl d)]
    exact (walshGenOutFun_memLp hW (Sum.inl d : WalshGen ℱ μ T)).coeFn_toLp
  · intro a b ha hab hbT φ hφ Y hYm hYb
    let r : WalshRectGen ℱ μ T := ⟨a, b, φ, Y, ha, hab, hbT, hφ, hYm, hYb⟩
    let u := walshGenToSub (ℱ := ℱ) (μ := μ) (T := T) (Sum.inr r)
    have hH : IsTorusPredictableWalshIntegrand μ ℱ T
        (fun z om ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y om else 0) :=
      ⟨walshGenFun_memLp (Sum.inr r), u.2⟩
    have hu : hH.choose.toLp (Function.uncurry
        fun z om ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y om else 0) = u.1 :=
      toLp_eq_of_memLp_eq _ (walshGenFun_memLp (Sum.inr r : WalshGen ℱ μ T)) EventuallyEq.rfl
    rw [walshIntegralOf_toLp_eq hW hcausal hind_fut hH hu, hgen (Sum.inr r)]
    exact (walshGenOutFun_memLp hW (Sum.inr r)).coeFn_toLp
  · intro H₁ H₂ h₁ h₂
    have hsum_lp : MemLp (Function.uncurry (H₁ + H₂)) 2 ((torusSpaceTimeMeasure 1).prod μ) :=
      h₁.choose.add h₂.choose
    have hsum_eq : hsum_lp.toLp (Function.uncurry (H₁ + H₂)) =
        h₁.choose.toLp (Function.uncurry H₁) + h₂.choose.toLp (Function.uncurry H₂) := by
      rw [Lp.ext_iff]
      filter_upwards [hsum_lp.coeFn_toLp,
        Lp.coeFn_add (h₁.choose.toLp (Function.uncurry H₁)) (h₂.choose.toLp (Function.uncurry H₂)),
        h₁.choose.coeFn_toLp, h₂.choose.coeFn_toLp] with p hp hadd h1 h2
      rw [hp, hadd, Pi.add_apply, h1, h2]; rfl
    have h12 : IsTorusPredictableWalshIntegrand μ ℱ T (H₁ + H₂) :=
      ⟨hsum_lp, hsum_eq ▸ (torusWalshPredictableSubspace μ ℱ T).add_mem h₁.choose_spec
        h₂.choose_spec⟩
    let u₁ : torusWalshPredictableSubspace μ ℱ T := ⟨_, h₁.choose_spec⟩
    let u₂ : torusWalshPredictableSubspace μ ℱ T := ⟨_, h₂.choose_spec⟩
    have hu12 : h12.choose.toLp (Function.uncurry (H₁ + H₂)) = (u₁ + u₂).1 :=
      (toLp_eq_of_memLp_eq _ hsum_lp EventuallyEq.rfl).trans hsum_eq
    rw [walshIntegralOf_toLp_eq hW hcausal hind_fut h12 hu12,
      walshIntegralOf_toLp_eq hW hcausal hind_fut h₁ (u := u₁) rfl,
      walshIntegralOf_toLp_eq hW hcausal hind_fut h₂ (u := u₂) rfl, map_add]
    exact Lp.coeFn_add (I u₁) (I u₂)
  · intro c H hH
    have hsm_lp : MemLp (Function.uncurry (c • H)) 2 ((torusSpaceTimeMeasure 1).prod μ) :=
      hH.choose.const_smul c
    have hsm_eq : hsm_lp.toLp (Function.uncurry (c • H)) =
        c • hH.choose.toLp (Function.uncurry H) := by
      rw [Lp.ext_iff]
      filter_upwards [hsm_lp.coeFn_toLp, Lp.coeFn_smul c (hH.choose.toLp (Function.uncurry H)),
        hH.choose.coeFn_toLp] with p hp hsm h1
      rw [hp, hsm, Pi.smul_apply, h1]; rfl
    have hcH : IsTorusPredictableWalshIntegrand μ ℱ T (c • H) :=
      ⟨hsm_lp, hsm_eq ▸ (torusWalshPredictableSubspace μ ℱ T).smul_mem c hH.choose_spec⟩
    let u : torusWalshPredictableSubspace μ ℱ T := ⟨_, hH.choose_spec⟩
    have hcu : hcH.choose.toLp (Function.uncurry (c • H)) = (c • u).1 :=
      (toLp_eq_of_memLp_eq _ hsm_lp EventuallyEq.rfl).trans hsm_eq
    rw [walshIntegralOf_toLp_eq hW hcausal hind_fut hcH hcu,
      walshIntegralOf_toLp_eq hW hcausal hind_fut hH (u := u) rfl, map_smul]
    exact Lp.coeFn_smul c (I u)
  · intro H hH
    let u : torusWalshPredictableSubspace μ ℱ T := ⟨_, hH.choose_spec⟩
    rw [walshIntegralOf_toLp_eq hW hcausal hind_fut hH (u := u) rfl]
    refine ⟨Lp.memLp (I u), walshIsometryOf_integral_eq_zero hW hcausal hind_fut u, ?_⟩
    have hlhs : ∫ om, (I u om) ^ 2 ∂μ = ‖I u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (.of_forall fun om ↦ by simp [sq])
    rw [hlhs, I.norm_map]
    change ‖hH.choose.toLp (Function.uncurry H)‖ ^ 2 = _
    rw [norm_sq_toLp_eq_integral_sq hH.choose]; rfl

/-- Existence of a periodic Walsh stochastic integral on `whiteNoiseFiltration` for every space-time
white noise $W$ on $\mathbb{R} \times \mathbb{T}^1$. -/
theorem exists_isTorusWalshIntegralFor {μ : Measure Ω} (T : ℝ)
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) :
    ∃ J : (ℝ × UnitAddTorus (Fin 1) → Ω → ℝ) → Ω → ℝ,
      IsTorusWalshIntegralFor μ (whiteNoiseFiltration μ W hW) T W J :=
  ⟨walshIntegralOf T hW (whiteNoiseFiltration_causal_past hW)
      (whiteNoiseFiltration_indep_future hW),
    isTorusWalshIntegralFor_walshIntegralOf hW
      (whiteNoiseFiltration_causal_past hW) (whiteNoiseFiltration_indep_future hW)⟩

end WalshConstruction

section WalshProperties

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

lemma isTorusPredictableWalshIntegrand_add {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {H₁ H₂ : ℝ × UnitAddTorus (Fin 1) → Ω → ℝ}
    (h₁ : IsTorusPredictableWalshIntegrand μ ℱ T H₁)
    (h₂ : IsTorusPredictableWalshIntegrand μ ℱ T H₂) :
    IsTorusPredictableWalshIntegrand μ ℱ T (H₁ + H₂) := by
  have hsum_lp : MemLp (Function.uncurry (H₁ + H₂)) 2 ((torusSpaceTimeMeasure 1).prod μ) :=
    h₁.choose.add h₂.choose
  have hsum_eq : hsum_lp.toLp (Function.uncurry (H₁ + H₂)) =
      h₁.choose.toLp (Function.uncurry H₁) + h₂.choose.toLp (Function.uncurry H₂) := by
    rw [Lp.ext_iff]
    filter_upwards [hsum_lp.coeFn_toLp,
      Lp.coeFn_add (h₁.choose.toLp (Function.uncurry H₁)) (h₂.choose.toLp (Function.uncurry H₂)),
      h₁.choose.coeFn_toLp, h₂.choose.coeFn_toLp] with p hp hadd h1 h2
    rw [hp, hadd, Pi.add_apply, h1, h2]; rfl
  exact ⟨hsum_lp, hsum_eq ▸ (torusWalshPredictableSubspace μ ℱ T).add_mem
    h₁.choose_spec h₂.choose_spec⟩

lemma isTorusPredictableWalshIntegrand_smul {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    (c : ℝ) {H : ℝ × UnitAddTorus (Fin 1) → Ω → ℝ}
    (hH : IsTorusPredictableWalshIntegrand μ ℱ T H) :
    IsTorusPredictableWalshIntegrand μ ℱ T (c • H) := by
  have hsm_lp : MemLp (Function.uncurry (c • H)) 2 ((torusSpaceTimeMeasure 1).prod μ) :=
    hH.choose.const_smul c
  have hsm_eq : hsm_lp.toLp (Function.uncurry (c • H)) =
      c • hH.choose.toLp (Function.uncurry H) := by
    rw [Lp.ext_iff]
    filter_upwards [hsm_lp.coeFn_toLp, Lp.coeFn_smul c (hH.choose.toLp (Function.uncurry H)),
      hH.choose.coeFn_toLp] with p hp hsm h1
    rw [hp, hsm, Pi.smul_apply, h1]; rfl
  exact ⟨hsm_lp, hsm_eq ▸ (torusWalshPredictableSubspace μ ℱ T).smul_mem c hH.choose_spec⟩

lemma isTorusPredictableWalshIntegrand_sub {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {H₁ H₂ : ℝ × UnitAddTorus (Fin 1) → Ω → ℝ}
    (h₁ : IsTorusPredictableWalshIntegrand μ ℱ T H₁)
    (h₂ : IsTorusPredictableWalshIntegrand μ ℱ T H₂) :
    IsTorusPredictableWalshIntegrand μ ℱ T (H₁ - H₂) := by
  have heq : H₁ - H₂ = H₁ + (-1 : ℝ) • H₂ := by ext z om; simp [sub_eq_add_neg]
  rw [heq]
  exact isTorusPredictableWalshIntegrand_add h₁ (isTorusPredictableWalshIntegrand_smul (-1) h₂)

/-- Almost-sure linearity for differences under any `IsTorusWalshIntegralFor`. -/
theorem walsh_map_sub {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    {J : (ℝ × UnitAddTorus (Fin 1) → Ω → ℝ) → Ω → ℝ}
    (hJ : IsTorusWalshIntegralFor μ ℱ T W J)
    {H₁ H₂ : ℝ × UnitAddTorus (Fin 1) → Ω → ℝ}
    (h₁ : IsTorusPredictableWalshIntegrand μ ℱ T H₁)
    (h₂ : IsTorusPredictableWalshIntegrand μ ℱ T H₂) :
    J (H₁ - H₂) =ᵐ[μ] J H₁ - J H₂ := by
  have heq : H₁ - H₂ = H₁ + (-1 : ℝ) • H₂ := by ext z om; simp [sub_eq_add_neg]
  rw [heq]
  filter_upwards [hJ.map_add H₁ ((-1 : ℝ) • H₂) h₁
      (isTorusPredictableWalshIntegrand_smul (-1) h₂),
    hJ.map_smul (-1) H₂ h₂] with om hadd hsm
  rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; ring

/-- Almost-everywhere congruence of a Walsh integral in its integrand. -/
theorem walsh_congr_integrand {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    {J : (ℝ × UnitAddTorus (Fin 1) → Ω → ℝ) → Ω → ℝ}
    (hJ : IsTorusWalshIntegralFor μ ℱ T W J)
    {H₁ H₂ : ℝ × UnitAddTorus (Fin 1) → Ω → ℝ}
    (h₁ : IsTorusPredictableWalshIntegrand μ ℱ T H₁)
    (h₂ : IsTorusPredictableWalshIntegrand μ ℱ T H₂)
    (hae : Function.uncurry H₁ =ᵐ[(torusSpaceTimeMeasure 1).prod μ] Function.uncurry H₂) :
    J H₁ =ᵐ[μ] J H₂ := by
  have h12 := isTorusPredictableWalshIntegrand_sub h₁ h₂
  have hisom := hJ.isometry (H₁ - H₂) h12
  have h0 : ∫ p, ((H₁ - H₂) p.1 p.2) ^ 2 ∂((torusSpaceTimeMeasure 1).prod μ) = 0 := by
    have hz : (fun p : (ℝ × UnitAddTorus (Fin 1)) × Ω ↦ ((H₁ - H₂) p.1 p.2) ^ 2) =ᵐ[
        (torusSpaceTimeMeasure 1).prod μ] 0 := by
      filter_upwards [hae] with p hp
      have hp' : H₁ p.1 p.2 = H₂ p.1 p.2 := hp
      simp [hp']
    rw [integral_congr_ae hz]; simp
  rw [h0] at hisom
  have hzero_ae : (fun om ↦ (J (H₁ - H₂) om) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hisom.1.integrable_sq).mp hisom.2.2
  filter_upwards [hzero_ae, walsh_map_sub hJ h₁ h₂] with om hsq hsub
  have hd : J (H₁ - H₂) om = 0 := sq_eq_zero_iff.mp hsq
  have hsub' : J (H₁ - H₂) om = J H₁ om - J H₂ om := hsub
  linarith

private lemma isTorusPredictableWalshIntegrand_curry {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} (u : torusWalshPredictableSubspace μ ℱ T) :
    IsTorusPredictableWalshIntegrand μ ℱ T (Function.curry (u.1 : _ → ℝ)) := by
  refine ⟨Lp.memLp u.1, ?_⟩
  have hto : (Lp.memLp u.1).toLp (Function.uncurry (Function.curry (u.1 : _ → ℝ))) = u.1 :=
    (toLp_eq_of_memLp_eq _ (Lp.memLp u.1) EventuallyEq.rfl).trans (Lp.toLp_coeFn u.1 _)
  rw [hto]; exact u.2

private noncomputable def isTorusWalshIntegralForToLinearIsometry {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    {J : (ℝ × UnitAddTorus (Fin 1) → Ω → ℝ) → Ω → ℝ}
    (hJ : IsTorusWalshIntegralFor μ ℱ T W J) :
    torusWalshPredictableSubspace μ ℱ T →ₗᵢ[ℝ] Lp ℝ 2 μ := by
  have hpred : ∀ u : torusWalshPredictableSubspace μ ℱ T,
      IsTorusPredictableWalshIntegrand μ ℱ T (Function.curry (u.1 : _ → ℝ)) := fun u ↦ by
    refine ⟨Lp.memLp u.1, ?_⟩
    have hto : (Lp.memLp u.1).toLp (Function.uncurry (Function.curry (u.1 : _ → ℝ))) = u.1 :=
      (toLp_eq_of_memLp_eq _ (Lp.memLp u.1) EventuallyEq.rfl).trans (Lp.toLp_coeFn u.1 _)
    rw [hto]; exact u.2
  refine
    { toFun := fun u ↦ (hJ.isometry _ (hpred u)).1.toLp (J (Function.curry (u.1 : _ → ℝ)))
      map_add' := fun u v ↦ by
        have hadd_ae : Function.uncurry (Function.curry ((u + v).1 : _ → ℝ)) =ᵐ[
            (torusSpaceTimeMeasure 1).prod μ]
            Function.uncurry (Function.curry (u.1 : _ → ℝ) + Function.curry (v.1 : _ → ℝ)) := by
          filter_upwards [Lp.coeFn_add u.1 v.1] with p hp
          rcases p with ⟨z, om⟩
          simpa only [Submodule.coe_add, Pi.add_apply, Function.uncurry_apply_pair,
            Function.curry_apply] using hp
        have h1 := walsh_congr_integrand hJ (hpred (u + v))
          (isTorusPredictableWalshIntegrand_add (hpred u) (hpred v)) hadd_ae
        have h2 := hJ.map_add _ _ (hpred u) (hpred v)
        rw [Lp.ext_iff]
        filter_upwards [(hJ.isometry _ (hpred (u + v))).1.coeFn_toLp,
          Lp.coeFn_add ((hJ.isometry _ (hpred u)).1.toLp _) ((hJ.isometry _ (hpred v)).1.toLp _),
          (hJ.isometry _ (hpred u)).1.coeFn_toLp, (hJ.isometry _ (hpred v)).1.coeFn_toLp,
          h1, h2] with om h0 hadd hu hv hc hm
        rw [h0, hadd, Pi.add_apply, hu, hv, hc, hm, Pi.add_apply]
      map_smul' := fun c u ↦ by
        have hsm_ae : Function.uncurry (Function.curry ((c • u).1 : _ → ℝ)) =ᵐ[
            (torusSpaceTimeMeasure 1).prod μ]
            Function.uncurry (c • Function.curry (u.1 : _ → ℝ)) := by
          filter_upwards [Lp.coeFn_smul c u.1] with p hp
          rcases p with ⟨z, om⟩
          simpa only [SetLike.val_smul, Pi.smul_apply, Function.uncurry_apply_pair,
            Function.curry_apply] using hp
        have h1 := walsh_congr_integrand hJ (hpred (c • u))
          (isTorusPredictableWalshIntegrand_smul c (hpred u)) hsm_ae
        have h2 := hJ.map_smul c _ (hpred u)
        rw [Lp.ext_iff]
        filter_upwards [(hJ.isometry _ (hpred (c • u))).1.coeFn_toLp,
          Lp.coeFn_smul c ((hJ.isometry _ (hpred u)).1.toLp _),
          (hJ.isometry _ (hpred u)).1.coeFn_toLp, h1, h2] with om h0 hsm hu hc hm
        simp only [RingHom.id_apply]
        rw [h0, hsm, Pi.smul_apply, hu, hc, hm, Pi.smul_apply]
      norm_map' := fun u ↦ by
        have hsq : ‖(hJ.isometry _ (hpred u)).1.toLp (J (Function.curry (u.1 : _ → ℝ)))‖ ^ 2 =
            ‖u‖ ^ 2 := by
          rw [norm_sq_toLp_eq_integral_sq, (hJ.isometry _ (hpred u)).2.2]
          change _ = ‖u.1‖ ^ 2
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          exact integral_congr_ae (.of_forall fun p ↦ by simp [sq])
        change ‖(hJ.isometry _ (hpred u)).1.toLp (J (Function.curry (u.1 : _ → ℝ)))‖ = ‖u‖
        nlinarith [norm_nonneg ((hJ.isometry _ (hpred u)).1.toLp _), norm_nonneg u] }

/-- **Uniqueness of the periodic Walsh integral**: any two operators satisfying
`IsTorusWalshIntegralFor` on the same `(μ, ℱ, T, W)` agree almost surely on every predictable
integrand. -/
theorem walsh_ae_eq {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    {J₁ J₂ : (ℝ × UnitAddTorus (Fin 1) → Ω → ℝ) → Ω → ℝ}
    (hJ₁ : IsTorusWalshIntegralFor μ ℱ T W J₁)
    (hJ₂ : IsTorusWalshIntegralFor μ ℱ T W J₂)
    {H : ℝ × UnitAddTorus (Fin 1) → Ω → ℝ} (hH : IsTorusPredictableWalshIntegrand μ ℱ T H) :
    J₁ H =ᵐ[μ] J₂ H := by
  have : IsProbabilityMeasure μ := hJ₁.whiteNoise.isProbabilityMeasure
  let I₁ := isTorusWalshIntegralForToLinearIsometry hJ₁
  let I₂ := isTorusWalshIntegralForToLinearIsometry hJ₂
  have heq_gen : ∀ g : WalshGen ℱ μ T, I₁ (walshGenToSub g) = I₂ (walshGenToSub g) := fun g ↦ by
    have hpred_sub := isTorusPredictableWalshIntegrand_curry (walshGenToSub g)
    have hpred_g : IsTorusPredictableWalshIntegrand μ ℱ T (Function.curry (walshGenFun g)) :=
      ⟨walshGenFun_memLp g, (walshGenToSub g).2⟩
    have hcurry_ae : Function.uncurry (Function.curry ((walshGenToSub g).1 : _ → ℝ)) =ᵐ[
        (torusSpaceTimeMeasure 1).prod μ] Function.uncurry (Function.curry (walshGenFun g)) :=
      (walshGenFun_memLp g).coeFn_toLp
    have h1 := walsh_congr_integrand hJ₁ hpred_sub hpred_g hcurry_ae
    have h2 := walsh_congr_integrand hJ₂ hpred_sub hpred_g hcurry_ae
    have h12 : J₁ (Function.curry (walshGenFun g)) =ᵐ[μ] J₂ (Function.curry (walshGenFun g)) := by
      cases g with
      | inl d => exact (hJ₁.det_eq d.ψ d.hψ d.hsupp).trans (hJ₂.det_eq d.ψ d.hψ d.hsupp).symm
      | inr r =>
        exact (hJ₁.rect_eq r.a r.b r.ha r.hab r.hbT r.φ r.hφ r.Y r.hYm r.hYb).trans
          (hJ₂.rect_eq r.a r.b r.ha r.hab r.hbT r.φ r.hφ r.Y r.hYm r.hYb).symm
    rw [Lp.ext_iff]
    filter_upwards [(hJ₁.isometry _ hpred_sub).1.coeFn_toLp,
      (hJ₂.isometry _ hpred_sub).1.coeFn_toLp, h1, h2, h12] with om ho1 ho2 hc1 hc2 hg
    exact (ho1.trans hc1).trans (hg.trans (hc2.symm.trans ho2.symm))
  have hI_eq : ∀ u : torusWalshPredictableSubspace μ ℱ T, I₁ u = I₂ u := fun u ↦
    denseRange_walshGenSpan.induction_on u (isClosed_eq I₁.continuous I₂.continuous) fun c ↦ by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, heq_gen]
  let u : torusWalshPredictableSubspace μ ℱ T :=
    ⟨hH.choose.toLp (Function.uncurry H), hH.choose_spec⟩
  have hpred_u := isTorusPredictableWalshIntegrand_curry u
  have hu_eq : I₁ u = I₂ u := hI_eq u
  have hcu_ae : Function.uncurry (Function.curry (u.1 : _ → ℝ)) =ᵐ[
      (torusSpaceTimeMeasure 1).prod μ] Function.uncurry H := hH.choose.coeFn_toLp
  have hc1 := walsh_congr_integrand hJ₁ hpred_u hH hcu_ae
  have hc2 := walsh_congr_integrand hJ₂ hpred_u hH hcu_ae
  have hlp_ae : (I₁ u : Ω → ℝ) =ᵐ[μ] (I₂ u : Ω → ℝ) := by rw [hu_eq]
  filter_upwards [(hJ₁.isometry _ hpred_u).1.coeFn_toLp,
    (hJ₂.isometry _ hpred_u).1.coeFn_toLp, hc1, hc2, hlp_ae] with om ho1 ho2 h1 h2 heq
  exact h1.symm.trans (ho1.symm.trans (heq.trans (ho2.trans h2)))

private noncomputable def truncPastCLM {μ : Measure Ω} (t : ℝ) :
    Lp ℝ 2 ((torusSpaceTimeMeasure 1).prod μ) →L[ℝ] Lp ℝ 2 ((torusSpaceTimeMeasure 1).prod μ) := by
  let S : Set ((ℝ × UnitAddTorus (Fin 1)) × Ω) := {p | p.1.1 ≤ t}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_fst.comp measurable_fst) measurable_const
  let f : Lp ℝ 2 ((torusSpaceTimeMeasure 1).prod μ) →ₗ[ℝ]
      Lp ℝ 2 ((torusSpaceTimeMeasure 1).prod μ) :=
    { toFun := fun u ↦ ((Lp.memLp u).indicator hS.nullMeasurableSet).toLp (S.indicator u)
      map_add' := fun u v ↦ by
        rw [Lp.ext_iff]
        filter_upwards [((Lp.memLp (u + v)).indicator hS.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp u).indicator hS.nullMeasurableSet).toLp (S.indicator u))
            (((Lp.memLp v).indicator hS.nullMeasurableSet).toLp (S.indicator v)),
          ((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp v).indicator hS.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_add u v] with p h0 hadd hu hv huv
        rw [h0, hadd, Pi.add_apply, hu, hv]
        by_cases hp : p ∈ S
        · simpa only [Set.indicator, hp, ↓reduceIte, Pi.add_apply] using huv
        · simp [Set.indicator, hp]
      map_smul' := fun c u ↦ by
        rw [Lp.ext_iff]
        filter_upwards [((Lp.memLp (c • u)).indicator hS.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp u).indicator hS.nullMeasurableSet).toLp (S.indicator u)),
          ((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_smul c u] with p h0 hsm hu hcu
        simp only [RingHom.id_apply]
        rw [h0, hsm, Pi.smul_apply, hu]
        by_cases hp : p ∈ S
        · simpa only [Set.indicator, hp, ↓reduceIte, Pi.smul_apply] using hcu
        · simp [Set.indicator, hp] }
  refine f.mkContinuous 1 fun u ↦ ?_
  rw [one_mul]
  have hsq : ‖f u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    change ‖((Lp.memLp u).indicator hS.nullMeasurableSet).toLp (S.indicator u)‖ ^ 2 ≤ ‖u‖ ^ 2
    rw [norm_sq_toLp_eq_integral_sq, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
      ((Lp.memLp u).integrable_sq.congr (.of_forall fun p ↦ by simp [sq])) (.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ S
    · simp [Set.indicator, hp, sq]
    · simp [Set.indicator, hp, sq_nonneg]
  nlinarith [norm_nonneg (f u), norm_nonneg u]

private lemma truncPastCLM_coeFn {μ : Measure Ω} (t : ℝ)
    (u : Lp ℝ 2 ((torusSpaceTimeMeasure 1).prod μ)) :
    (truncPastCLM (μ := μ) t u : (ℝ × UnitAddTorus (Fin 1)) × Ω → ℝ) =ᵐ[
      (torusSpaceTimeMeasure 1).prod μ]
      ({p : (ℝ × UnitAddTorus (Fin 1)) × Ω | p.1.1 ≤ t}).indicator u :=
  ((Lp.memLp u).indicator (measurableSet_le (measurable_fst.comp measurable_fst)
    measurable_const).nullMeasurableSet).coeFn_toLp

/-- If a predictable Walsh integrand on $(0, T]$ vanishes for $s > t$, its Walsh integral is
$\mathcal{F}_t$-a.e. strongly measurable. -/
theorem walsh_aestronglyMeasurable_of_support_le {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    {J : (ℝ × UnitAddTorus (Fin 1) → Ω → ℝ) → Ω → ℝ}
    (hJ : IsTorusWalshIntegralFor μ ℱ T W J)
    {H : ℝ × UnitAddTorus (Fin 1) → Ω → ℝ} (hH : IsTorusPredictableWalshIntegrand μ ℱ T H)
    (hsupp : ∀ z : ℝ × UnitAddTorus (Fin 1), t < z.1 → ∀ om : Ω, H z om = 0) :
    AEStronglyMeasurable[ℱ t] (J H) μ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let I := isTorusWalshIntegralForToLinearIsometry hJ
  have hsub_t : torusWalshPredictableSubspace μ ℱ t ≤ torusWalshPredictableSubspace μ ℱ T := by
    refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
    rintro u (⟨ψ, hψ, h_lp, hs, rfl⟩ | ⟨a, b, φ, Y, h_lp, ha, hab, hbt, hφ, hYm, hYb, rfl⟩)
    · exact Or.inl ⟨ψ, hψ, h_lp, fun z hz ↦ hs z fun hm ↦ hz ⟨hm.1, hm.2.trans htT⟩, rfl⟩
    · exact Or.inr ⟨a, b, φ, Y, h_lp, ha, hab, hbt.trans htT, hφ, hYm, hYb, rfl⟩
  let M : Set (Lp ℝ 2 μ) := {v : Lp ℝ 2 μ | AEStronglyMeasurable[ℱ t] v μ}
  have hM_closed : IsClosed M := isClosed_aestronglyMeasurable (ℱ.le t)
  have hM_sub : ∀ u : torusWalshPredictableSubspace μ ℱ t,
      I ⟨u.1, hsub_t u.2⟩ ∈ M := by
    let e_t := Finsupp.linearCombination ℝ (walshGenToSub (ℱ := ℱ) (μ := μ) (T := t))
    have hcont : Continuous fun u : torusWalshPredictableSubspace μ ℱ t ↦
        I ⟨u.1, hsub_t u.2⟩ :=
      I.continuous.comp (continuous_subtype_val.subtype_mk _)
    intro u
    refine denseRange_walshGenSpan.induction_on u (hM_closed.preimage hcont) fun c ↦ ?_
    change I ⟨(e_t c).1, hsub_t (e_t c).2⟩ ∈ M
    have hval : I ⟨(e_t c).1, hsub_t (e_t c).2⟩ =
        c.sum fun g r ↦ r • I ⟨(walshGenToSub g).1, hsub_t (walshGenToSub g).2⟩ := by
      have h1 : (⟨(e_t c).1, hsub_t (e_t c).2⟩ : torusWalshPredictableSubspace μ ℱ T) =
          c.sum fun g r ↦ r • (⟨(walshGenToSub g).1, hsub_t (walshGenToSub g).2⟩ :
            torusWalshPredictableSubspace μ ℱ T) := by
        apply Subtype.ext
        simp [e_t, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [h1, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun g _ ↦ map_smul I _ _
    rw [hval]
    change (c.sum fun g r ↦ r • I ⟨(walshGenToSub g).1, hsub_t (walshGenToSub g).2⟩) ∈
      lpMeas ℝ ℝ (ℱ t) 2 μ
    refine Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _ ?_
    rw [mem_lpMeas_iff_aestronglyMeasurable]
    let u_g : torusWalshPredictableSubspace μ ℱ T :=
      ⟨(walshGenToSub g).1, hsub_t (walshGenToSub g).2⟩
    have hpred_ug := isTorusPredictableWalshIntegrand_curry u_g
    have hpred_g : IsTorusPredictableWalshIntegrand μ ℱ T (Function.curry (walshGenFun g)) :=
      ⟨walshGenFun_memLp g, u_g.2⟩
    have hc_ae := walsh_congr_integrand hJ hpred_ug hpred_g (walshGenFun_memLp g).coeFn_toLp
    have hI_ae : (I u_g : Ω → ℝ) =ᵐ[μ] J (Function.curry (walshGenFun g)) :=
      ((hJ.isometry _ hpred_ug).1.coeFn_toLp).trans hc_ae
    cases g with
    | inl d =>
      obtain ⟨Y, hYm, hYae⟩ := hJ.causal_past t ht0 d.ψ d.hψ fun z hz ↦
        d.hsupp z fun hm ↦ not_lt.mpr hm.2 hz
      have hae_Y : (I u_g : Ω → ℝ) =ᵐ[μ] Y :=
        hI_ae.trans ((hJ.det_eq d.ψ d.hψ fun z hz ↦ d.hsupp z fun hm ↦
          hz ⟨hm.1, hm.2.trans htT⟩).trans hYae)
      exact hYm.stronglyMeasurable.aestronglyMeasurable.congr hae_Y.symm
    | inr r =>
      obtain ⟨Z, hZm, hZae⟩ := hJ.causal_past t ht0 (rectKernel r.a r.b r.φ)
        (memLp_rectKernel r.a r.b r.hφ) fun z hz ↦ by
          simp [rectKernel, not_le.mpr (lt_of_le_of_lt r.hbT hz)]
      have hae_YZ : (I u_g : Ω → ℝ) =ᵐ[μ] fun om ↦ r.Y om * Z om := by
        refine hI_ae.trans ((hJ.rect_eq r.a r.b r.ha r.hab (r.hbT.trans htT) r.φ r.hφ r.Y r.hYm
          r.hYb).trans ?_)
        filter_upwards [hZae] with om hom
        change r.Y om * W (rectKernel r.a r.b r.φ) om = r.Y om * Z om
        rw [hom]
      have hYZ_m : Measurable[ℱ t] (fun om ↦ r.Y om * Z om) :=
        (r.hYm.mono (ℱ.mono (r.hab.trans r.hbT)) le_rfl).mul hZm
      exact hYZ_m.stronglyMeasurable.aestronglyMeasurable.congr hae_YZ.symm
  have htrunc_mem : ∀ u : torusWalshPredictableSubspace μ ℱ T,
      truncPastCLM (μ := μ) t u.1 ∈ torusWalshPredictableSubspace μ ℱ t := by
    let e_T := Finsupp.linearCombination ℝ (walshGenToSub (ℱ := ℱ) (μ := μ) (T := T))
    have hclosed_t : IsClosed (torusWalshPredictableSubspace μ ℱ t :
        Set (Lp ℝ 2 ((torusSpaceTimeMeasure 1).prod μ))) :=
      Submodule.isClosed_topologicalClosure _
    intro u
    refine denseRange_walshGenSpan.induction_on u
      (hclosed_t.preimage ((truncPastCLM (μ := μ) t).continuous.comp continuous_subtype_val))
      fun c ↦ ?_
    change truncPastCLM (μ := μ) t (e_T c).1 ∈ torusWalshPredictableSubspace μ ℱ t
    simp only [e_T, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
      SetLike.val_smul, map_sum, map_smul]
    refine Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _ ?_
    cases g with
    | inl d =>
      let ψ' : ℝ × UnitAddTorus (Fin 1) → ℝ := fun z ↦ if z.1 ≤ t then d.ψ z else 0
      have hs : MeasurableSet {z : ℝ × UnitAddTorus (Fin 1) | z.1 ≤ t} :=
        measurableSet_le measurable_fst measurable_const
      have hψ' : MemLp ψ' 2 (torusSpaceTimeMeasure 1) :=
        (d.hψ.indicator hs.nullMeasurableSet).ae_eq (.of_forall fun z ↦ by
          by_cases hz : z.1 ≤ t <;> simp [ψ', Set.indicator, hz])
      have hlp' : MemLp (fun p : (ℝ × UnitAddTorus (Fin 1)) × Ω ↦ ψ' p.1) 2
          ((torusSpaceTimeMeasure 1).prod μ) := hψ'.comp_fst μ
      have heq : truncPastCLM (μ := μ) t
          (walshGenToSub (Sum.inl d : WalshGen ℱ μ T)).1 = hlp'.toLp _ := by
        rw [Lp.ext_iff]
        filter_upwards [truncPastCLM_coeFn t
            (walshGenToSub (Sum.inl d : WalshGen ℱ μ T)).1, hlp'.coeFn_toLp,
          (walshGenFun_memLp (Sum.inl d : WalshGen ℱ μ T)).coeFn_toLp] with p h1 h2 h3
        rw [h1, h2]
        dsimp only [walshGenToSub]
        by_cases hp : p.1.1 ≤ t
        · rw [Set.indicator_of_mem hp, h3]; simp [ψ', hp, walshGenFun]
        · simp [Set.indicator, ψ', hp]
      rw [heq]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl ⟨ψ', hψ', hlp',
        fun z hz ↦ by
          by_cases hzt : z.1 ≤ t
          · simp [ψ', hzt, d.hsupp z fun hm ↦ hz ⟨hm.1, hzt⟩]
          · simp [ψ', hzt], rfl⟩))
    | inr r =>
      by_cases hta : t ≤ r.a
      · have heq : truncPastCLM (μ := μ) t
            (walshGenToSub (Sum.inr r : WalshGen ℱ μ T)).1 = 0 := by
          rw [Lp.ext_iff]
          filter_upwards [truncPastCLM_coeFn t
              (walshGenToSub (Sum.inr r : WalshGen ℱ μ T)).1,
            Lp.coeFn_zero ℝ 2 ((torusSpaceTimeMeasure 1).prod μ),
            (walshGenFun_memLp (Sum.inr r : WalshGen ℱ μ T)).coeFn_toLp] with p h1 h2 h3
          rw [h1, h2]
          dsimp only [walshGenToSub]
          by_cases hp : p.1.1 ≤ t
          · have hnot : ¬ (r.a < p.1.1 ∧ p.1.1 ≤ r.b) := fun h ↦ not_lt.mpr (hp.trans hta) h.1
            rw [Set.indicator_of_mem hp, h3]; simp [walshGenFun, hnot]
          · simp [Set.indicator, hp]
        rw [heq]; exact (torusWalshPredictableSubspace μ ℱ t).zero_mem
      · have hat : r.a ≤ t := (not_le.mp hta).le
        let b' := min r.b t
        have hlp' := memLp_rectProd r.a b' r.hφ (r.hYb.mono_exponent le_top)
        have heq : truncPastCLM (μ := μ) t
            (walshGenToSub (Sum.inr r : WalshGen ℱ μ T)).1 = hlp'.toLp _ := by
          rw [Lp.ext_iff]
          filter_upwards [truncPastCLM_coeFn t
              (walshGenToSub (Sum.inr r : WalshGen ℱ μ T)).1, hlp'.coeFn_toLp,
            (walshGenFun_memLp (Sum.inr r : WalshGen ℱ μ T)).coeFn_toLp] with p h1 h2 h3
          rw [h1, h2]
          dsimp only [walshGenToSub]
          by_cases hp : p.1.1 ≤ t
          · rw [Set.indicator_of_mem hp, h3]
            by_cases h1' : r.a < p.1.1 ∧ p.1.1 ≤ r.b
            · simp [walshGenFun, b', h1', hp]
            · have h2' : ¬ (r.a < p.1.1 ∧ p.1.1 ≤ b') :=
                fun h ↦ h1' ⟨h.1, h.2.trans (min_le_left _ _)⟩
              simp [walshGenFun, h1', h2']
          · have h2' : ¬ (r.a < p.1.1 ∧ p.1.1 ≤ b') :=
              fun h ↦ hp (h.2.trans (min_le_right _ _))
            simp [Set.indicator, hp, h2']
        rw [heq]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr ⟨r.a, b', r.φ, r.Y,
          hlp', r.ha, le_min r.hab hat, min_le_right _ _, r.hφ, r.hYm, r.hYb, rfl⟩))
  let u : torusWalshPredictableSubspace μ ℱ T :=
    ⟨hH.choose.toLp (Function.uncurry H), hH.choose_spec⟩
  have htrunc_eq : truncPastCLM (μ := μ) t u.1 = u.1 := by
    rw [Lp.ext_iff]
    filter_upwards [truncPastCLM_coeFn t u.1, hH.choose.coeFn_toLp] with p h1 h2
    rw [h1]
    by_cases hp : p.1.1 ≤ t
    · simp [Set.indicator, hp]
    · rw [Set.indicator_of_notMem hp, h2]
      exact (hsupp p.1 (not_le.mp hp) p.2).symm
  have hu_t : u.1 ∈ torusWalshPredictableSubspace μ ℱ t := htrunc_eq ▸ htrunc_mem u
  have hM_u : I u ∈ M := hM_sub ⟨u.1, hu_t⟩
  have hcu_ae : Function.uncurry (Function.curry (u.1 : _ → ℝ)) =ᵐ[
      (torusSpaceTimeMeasure 1).prod μ] Function.uncurry H := hH.choose.coeFn_toLp
  have hpred_u := isTorusPredictableWalshIntegrand_curry u
  have hc := walsh_congr_integrand hJ hpred_u hH hcu_ae
  have hI_ae : (I u : Ω → ℝ) =ᵐ[μ] J H := ((hJ.isometry _ hpred_u).1.coeFn_toLp).trans hc
  exact hM_u.congr hI_ae

end WalshProperties


end ProbabilityTheory.KpzColeHopf
