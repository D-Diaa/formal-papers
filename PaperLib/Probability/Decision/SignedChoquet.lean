module

public import PaperLib.MeasureTheory.Capacity.ChoquetIntegral
public import PaperLib.MeasureTheory.Measure.AtomlessTransport
public import PaperLib.Probability.Decision.SpectralRiskMeasure

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Quantile.Map

/-!
# Signed Choquet Integrals, Comonotonic Additivity, and Inter-Expected Shortfall Range

This module develops the signed Choquet integral of a real random variable with respect to a
possibly non-monotone distortion `h : ℝ → ℝ`, its algebraic calculus and bridge to
`MeasureTheory.choquetIntegral`, the Fubini quantile representation equating signed Choquet
integrals with signed spectral risk measures, comonotonicity and comonotonic additivity on general
probability spaces (plus atomless realization of comonotonic pairs), subadditivity of spectral
risk measures for arbitrary nondecreasing signed spectra via layer-cake decomposition and
dominating truncation, and the Inter-Expected Shortfall Range ($\mathrm{IER}_\alpha$) dispersion
functional with its $L^2$ norm identity and sharpness witnesses.

## Main declarations

* `ProbabilityTheory.signedChoquetIntegral`, `ProbabilityTheory.signedChoquetIntegral_eq_map`,
  `ProbabilityTheory.signedChoquetIntegral_eq_of_map_eq`,
  `ProbabilityTheory.signedChoquetIntegral_add_const`,
  `ProbabilityTheory.signedChoquetIntegral_const_mul_of_nonneg`,
  `ProbabilityTheory.signedChoquetIntegral_eq_choquetIntegral`: signed Choquet integral, calculus,
  and capacity bridge.
* `ProbabilityTheory.signedChoquetIntegral_eq_spectralRiskMeasure`: Fubini quantile representation.
* `ProbabilityTheory.AreComonotonic`, `ProbabilityTheory.quantile_map_add_of_areComonotonic`,
  `ProbabilityTheory.spectralRiskMeasure_map_add_of_areComonotonic`,
  `ProbabilityTheory.exists_areComonotonic_map_eq_of_isAtomless`: comonotonicity and additivity.
* `ProbabilityTheory.setIntegral_le_one_sub_mul_rvExpectedShortfall`,
  `ProbabilityTheory.spectralRiskMeasure_add_le_of_monotoneOn`: subadditivity for nondecreasing
  signed spectra.
* `ProbabilityTheory.ierWeight`, `ProbabilityTheory.interExpectedShortfallRange`,
  `ProbabilityTheory.rvInterExpectedShortfallRange`,
  `ProbabilityTheory.interExpectedShortfallRange_eq_spectralRiskMeasure`,
  `ProbabilityTheory.monotoneOn_ierWeight`, `ProbabilityTheory.integral_ierWeight_sq`,
  `ProbabilityTheory.rvInterExpectedShortfallRange_add_le`: Inter-Expected Shortfall Range and
  its risk properties, plus sharpness witnesses.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Signed Choquet integrals and basic calculus -/

section SignedChoquet

/-- The **signed Choquet integral** of `X : Ω → ℝ` under measure `P` with respect to a possibly
non-monotone distortion function `h : ℝ → ℝ`. -/
noncomputable def signedChoquetIntegral {Ω : Type*} [MeasurableSpace Ω]
    (h : ℝ → ℝ) (P : Measure Ω) (X : Ω → ℝ) : ℝ :=
  (∫ x in Set.Iic (0 : ℝ), (h (P.real {ω | x ≤ X ω}) - h 1)) +
    ∫ x in Set.Ioi (0 : ℝ), h (P.real {ω | x ≤ X ω})

/-- Definitional equality for `ProbabilityTheory.signedChoquetIntegral`. -/
lemma signedChoquetIntegral_def {Ω : Type*} [MeasurableSpace Ω] (h : ℝ → ℝ) (P : Measure Ω) :
    signedChoquetIntegral h P = fun X ↦
      (∫ x in Set.Iic (0 : ℝ), (h (P.real {ω | x ≤ X ω}) - h 1)) +
        ∫ x in Set.Ioi (0 : ℝ), h (P.real {ω | x ≤ X ω}) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.signedChoquetIntegral`. -/
@[simp, grind =] lemma signedChoquetIntegral_apply {Ω : Type*} [MeasurableSpace Ω]
    (h : ℝ → ℝ) (P : Measure Ω) (X : Ω → ℝ) :
    signedChoquetIntegral h P X =
      (∫ x in Set.Iic (0 : ℝ), (h (P.real {ω | x ≤ X ω}) - h 1)) +
        ∫ x in Set.Ioi (0 : ℝ), h (P.real {ω | x ≤ X ω}) := by rfl

/-- Invariance of `signedChoquetIntegral` under `P`-almost-everywhere equality. -/
theorem signedChoquetIntegral_congr_ae {Ω : Type*} [MeasurableSpace Ω]
    {h : ℝ → ℝ} {P : Measure Ω} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    signedChoquetIntegral h P X = signedChoquetIntegral h P Y := by
  have hprob (x : ℝ) : P.real {ω | x ≤ X ω} = P.real {ω | x ≤ Y ω} :=
    measureReal_congr (Filter.eventuallyEqSet_iff.mpr (hXY.mono fun ω hω ↦ by simp [hω]))
  simp only [signedChoquetIntegral_apply, hprob]

/-- Reduction of `signedChoquetIntegral h P X` to the pushforward distribution `P.map X`. -/
theorem signedChoquetIntegral_eq_map {Ω : Type*} [MeasurableSpace Ω]
    (h : ℝ → ℝ) {P : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X P) :
    signedChoquetIntegral h P X = signedChoquetIntegral h (P.map X) id := by
  have hprob (x : ℝ) : P.real {ω | x ≤ X ω} = (P.map X).real {z : ℝ | x ≤ id z} := by
    change P.real (X ⁻¹' Set.Ici x) = (P.map X).real (Set.Ici x)
    exact (map_measureReal_apply_of_aemeasurable hX measurableSet_Ici).symm
  simp only [signedChoquetIntegral_apply, hprob]

/-- Law-invariance of `signedChoquetIntegral`: random variables with equal pushforward laws share
the same signed Choquet integral. -/
theorem signedChoquetIntegral_eq_of_map_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (h : ℝ → ℝ)
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ}
    (hX : AEMeasurable X P₁) (hY : AEMeasurable Y P₂) (hmap : P₁.map X = P₂.map Y) :
    signedChoquetIntegral h P₁ X = signedChoquetIntegral h P₂ Y := by
  rw [signedChoquetIntegral_eq_map h hX, signedChoquetIntegral_eq_map h hY, hmap]

/-- On a probability space, `signedChoquetIntegral h P 0 = 0` whenever `h 0 = 0`. -/
theorem signedChoquetIntegral_zero {Ω : Type*} [MeasurableSpace Ω]
    {h : ℝ → ℝ} (h0 : h 0 = 0) (P : Measure Ω) [IsProbabilityMeasure P] :
    signedChoquetIntegral h P 0 = 0 := by
  have h1 : ∫ x in Set.Iic (0 : ℝ), (h (P.real {ω | x ≤ (0 : Ω → ℝ) ω}) - h 1) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x (hx : x ≤ 0) ↦ by
      rw [show {ω : Ω | x ≤ (0 : Ω → ℝ) ω} = Set.univ from by ext; simp [hx], probReal_univ,
        sub_self]
  have h2 : ∫ x in Set.Ioi (0 : ℝ), h (P.real {ω | x ≤ (0 : Ω → ℝ) ω}) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x (hx : 0 < x) ↦ by
      rw [show {ω : Ω | x ≤ (0 : Ω → ℝ) ω} = ∅ from by ext; simp [hx.not_ge],
        measureReal_empty, h0]
  rw [signedChoquetIntegral_apply, h1, h2, add_zero]

/-- Cash-translation shift of `signedChoquetIntegral`: adding a constant `c` adds `c * h 1`
whenever the positive and negative survival integrals are integrable. -/
theorem signedChoquetIntegral_add_const {Ω : Type*} [MeasurableSpace Ω]
    {h : ℝ → ℝ} {P : Measure Ω} {X : Ω → ℝ}
    (hIic : IntegrableOn (fun x ↦ h (P.real {ω | x ≤ X ω}) - h 1) (Set.Iic 0))
    (hIoi : IntegrableOn (fun x ↦ h (P.real {ω | x ≤ X ω})) (Set.Ioi 0)) (c : ℝ) :
    signedChoquetIntegral h P (fun ω ↦ X ω + c) = signedChoquetIntegral h P X + c * h 1 := by
  let f : ℝ → ℝ := fun u ↦ h (P.real {ω | u ≤ X ω})
  let G : ℝ → ℝ → ℝ := fun a u ↦
    (Set.Iic a).indicator (fun u ↦ f u - h 1) u + (Set.Ioi a).indicator f u
  have hpre (x : ℝ) : {ω | x ≤ X ω + c} = {ω | x - c ≤ X ω} := by ext; simp
  have hshift (s s' : Set ℝ) (hs : MeasurableSet s) (hs' : MeasurableSet s')
      (hiff : ∀ x, x - c ∈ s' ↔ x ∈ s) (g : ℝ → ℝ) :
      (∫ x in s, g (x - c)) = ∫ u in s', g u := by
    rw [← integral_indicator hs, ← integral_indicator hs',
      ← integral_sub_right_eq_self (s'.indicator g) c]
    congr 1; ext x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hiff x).mpr hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hiff x).mp hx)]
  have hshift_ic : (∫ x in Set.Iic (0 : ℝ), (h (P.real {ω | x ≤ X ω + c}) - h 1)) =
      ∫ u in Set.Iic (-c), (f u - h 1) := by
    simp_rw [hpre]; exact hshift _ _ measurableSet_Iic measurableSet_Iic
      (fun x ↦ by simp only [Set.mem_Iic]; exact ⟨fun hx ↦ by linarith, fun hx ↦ by linarith⟩)
      (fun u ↦ f u - h 1)
  have hshift_oi : (∫ x in Set.Ioi (0 : ℝ), h (P.real {ω | x ≤ X ω + c})) =
      ∫ u in Set.Ioi (-c), f u := by
    simp_rw [hpre]; exact hshift _ _ measurableSet_Ioi measurableSet_Ioi
      (fun x ↦ by simp only [Set.mem_Ioi]; exact ⟨fun hx ↦ by linarith, fun hx ↦ by linarith⟩) f
  have hG_eq (a u : ℝ) : G a u = f u - (Set.Iic a).indicator (fun _ ↦ h 1) u := by
    by_cases hu : u ≤ a <;> simp [G, hu, not_lt.mpr]
  have hdiff_eq : (fun u ↦ G (-c) u - G 0 u) = if 0 ≤ c then
      (Set.Ioc (-c) 0).indicator (fun _ ↦ h 1) else
      (Set.Ioc 0 (-c)).indicator (fun _ ↦ -h 1) := by
    ext u; rw [hG_eq, hG_eq]
    by_cases hc : 0 ≤ c
    · simp only [hc, ↓reduceIte]
      by_cases h1 : u ≤ -c
      · have h2 : u ≤ 0 := by linarith
        simp [h1, h2]
      · by_cases h2 : u ≤ 0
        · have hmem : u ∈ Set.Ioc (-c) 0 := ⟨not_le.mp h1, h2⟩
          simp [h1, h2, hmem]
        · simp [h1, h2]
    · simp only [hc, ↓reduceIte]
      by_cases h2 : u ≤ 0
      · have h1 : u ≤ -c := by linarith
        simp [h1, h2]
      · by_cases h1 : u ≤ -c
        · have hmem : u ∈ Set.Ioc 0 (-c) := ⟨not_le.mp h2, h1⟩
          simp [h1, h2, hmem]
        · simp [h1, h2]
  have hG0_int : Integrable (G 0) volume :=
    (hIic.integrable_indicator measurableSet_Iic).add (hIoi.integrable_indicator measurableSet_Ioi)
  have hdiff_int : Integrable (fun u ↦ G (-c) u - G 0 u) volume := by
    rw [hdiff_eq]; split_ifs <;>
      exact (integrableOn_const (hs := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ioc
  have hGc_int : Integrable (G (-c)) volume :=
    (hG0_int.add hdiff_int).congr (ae_of_all _ fun u ↦ by dsimp; ring)
  have hG0_val : ∫ u, G 0 u = signedChoquetIntegral h P X := by
    rw [integral_add (hIic.integrable_indicator measurableSet_Iic)
        (hIoi.integrable_indicator measurableSet_Ioi),
      integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
      signedChoquetIntegral_apply]
  have hdiff_val : ∫ u, (G (-c) u - G 0 u) = c * h 1 := by
    rw [hdiff_eq]; split_ifs <;>
      · rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul,
          Real.volume_real_Ioc_of_le (by linarith)]; ring
  have hGc_split :
      ∫ u, G (-c) u = (∫ u in Set.Iic (-c), (f u - h 1)) + ∫ u in Set.Ioi (-c), f u := by
    rw [← integral_add_compl measurableSet_Iic hGc_int, Set.compl_Iic]
    exact congrArg₂ (· + ·)
      (setIntegral_congr_fun measurableSet_Iic fun u hu ↦ by
        simp [G, Set.mem_Iic.mp hu, (Set.mem_Iic.mp hu).not_gt])
      (setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
        simp [G, Set.mem_Ioi.mp hu, (Set.mem_Ioi.mp hu).not_ge])
  rw [signedChoquetIntegral_apply, hshift_ic, hshift_oi, ← hGc_split]
  have hsum := (integral_add hG0_int hdiff_int).symm
  rw [show (fun u ↦ G 0 u + (G (-c) u - G 0 u)) = G (-c) from funext fun u ↦ by ring] at hsum
  rw [← hsum, hG0_val, hdiff_val]

/-- On a probability space, the signed Choquet integral of a constant `c` equals `c * h 1`
whenever `h 0 = 0`. -/
theorem signedChoquetIntegral_const {Ω : Type*} [MeasurableSpace Ω]
    {h : ℝ → ℝ} (h0 : h 0 = 0) (P : Measure Ω) [IsProbabilityMeasure P] (c : ℝ) :
    signedChoquetIntegral h P (fun _ ↦ c) = c * h 1 := by
  have hIic : IntegrableOn (fun x ↦ h (P.real {ω | x ≤ (0 : Ω → ℝ) ω}) - h 1) (Set.Iic 0) :=
    (integrableOn_zero (μ := volume)).congr_fun (fun x (hx : x ≤ 0) ↦ by
      rw [show {ω : Ω | x ≤ (0 : Ω → ℝ) ω} = Set.univ from by ext; simp [hx], probReal_univ,
        sub_self]) measurableSet_Iic
  have hIoi : IntegrableOn (fun x ↦ h (P.real {ω | x ≤ (0 : Ω → ℝ) ω})) (Set.Ioi 0) :=
    (integrableOn_zero (μ := volume)).congr_fun (fun x (hx : 0 < x) ↦ by
      rw [show {ω : Ω | x ≤ (0 : Ω → ℝ) ω} = ∅ from by ext; simp [hx.not_ge],
        measureReal_empty, h0]) measurableSet_Ioi
  simpa only [Pi.zero_apply, zero_add, signedChoquetIntegral_zero h0 P] using
    signedChoquetIntegral_add_const hIic hIoi c

/-- Positive homogeneity of `signedChoquetIntegral` for strictly positive scalars `0 < c`. -/
theorem signedChoquetIntegral_const_mul_of_pos {Ω : Type*} [MeasurableSpace Ω]
    (h : ℝ → ℝ) (P : Measure Ω) (X : Ω → ℝ) {c : ℝ} (hc : 0 < c) :
    signedChoquetIntegral h P (fun ω ↦ c * X ω) = c * signedChoquetIntegral h P X := by
  have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc
  have hpre (x : ℝ) : {ω | x ≤ c * X ω} = {ω | c⁻¹ * x ≤ X ω} := by
    ext ω; simp [← div_eq_inv_mul, div_le_iff₀' hc]
  have hscale (s : Set ℝ) (hs : MeasurableSet s) (hsm : ∀ x, c⁻¹ * x ∈ s ↔ x ∈ s) (g : ℝ → ℝ) :
      (∫ x in s, g (c⁻¹ * x)) = c * ∫ y in s, g y := by
    rw [← integral_indicator hs, ← integral_indicator hs]
    have hm := Measure.integral_comp_mul_left (s.indicator g) c⁻¹
    simp only [inv_inv, abs_of_pos hc, smul_eq_mul] at hm
    rw [← hm]; congr 1; ext x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hsm x).mpr hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hsm x).mp hx)]
  rw [signedChoquetIntegral_apply, signedChoquetIntegral_apply]; simp_rw [hpre]
  rw [hscale _ measurableSet_Iic (fun x ↦ by
        simp only [Set.mem_Iic]; exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩)
      (fun u ↦ h (P.real {ω | u ≤ X ω}) - h 1),
    hscale _ measurableSet_Ioi (fun x ↦ by
        simp only [Set.mem_Ioi]; exact ⟨fun _ ↦ by nlinarith, fun hx ↦ mul_pos hc_inv hx⟩)
      (fun u ↦ h (P.real {ω | u ≤ X ω}))]
  ring

/-- Positive homogeneity of `signedChoquetIntegral` for nonnegative scalars `0 ≤ c` when
`P` is a probability measure and `h 0 = 0`. -/
theorem signedChoquetIntegral_const_mul_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {h : ℝ → ℝ} (h0 : h 0 = 0) (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    signedChoquetIntegral h P (fun ω ↦ c * X ω) = c * signedChoquetIntegral h P X := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hz : (fun ω ↦ (0 : ℝ) * X ω) = 0 := by ext; simp
    rw [hz, signedChoquetIntegral_zero h0 P, zero_mul]
  · exact signedChoquetIntegral_const_mul_of_pos h P X hc_pos

/-- A nondecreasing distortion vanishing at `0` composed with `P.real` induces a monotone
capacity `MeasureTheory.IsMonotoneCapacity`. -/
theorem isMonotoneCapacity_comp_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {h : ℝ → ℝ} (h0 : h 0 = 0) (hmono : MonotoneOn h (Set.Icc (0 : ℝ) 1))
    (P : Measure Ω) [IsProbabilityMeasure P] :
    MeasureTheory.IsMonotoneCapacity (fun A ↦ h (P.real A)) :=
  ⟨by simp [h0], fun _ _ _ _ hAB ↦
    hmono ⟨measureReal_nonneg, measureReal_le_one⟩ ⟨measureReal_nonneg, measureReal_le_one⟩
      (measureReal_mono hAB)⟩

/-- On a probability space, `signedChoquetIntegral h P X` coincides with
`MeasureTheory.choquetIntegral (fun A ↦ h (P.real A)) X`. -/
theorem signedChoquetIntegral_eq_choquetIntegral {Ω : Type*} [MeasurableSpace Ω]
    (h : ℝ → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) :
    signedChoquetIntegral h P X = MeasureTheory.choquetIntegral (fun A ↦ h (P.real A)) X := by
  rw [signedChoquetIntegral_def, MeasureTheory.choquetIntegral_def, probReal_univ, add_comm]

end SignedChoquet

/-! ### Quantile Choquet representation via Fubini -/

section QuantileRepresentation

private lemma exists_Ioo_ae_eq_of_upward_Ioo {U : Set ℝ} (hU_sub : U ⊆ Set.Ioo (0 : ℝ) 1)
    (hU_up : ∀ ⦃u v : ℝ⦄, u ∈ U → v ∈ Set.Ioo (0 : ℝ) 1 → u ≤ v → v ∈ U) :
    ∃ a ∈ Set.Icc (0 : ℝ) 1, U =ᵐ[volume] Set.Ioo a 1 := by
  rcases Set.eq_empty_or_nonempty U with rfl | hUne
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  · set a : ℝ := sInf U
    have hBdd : BddBelow U := ⟨0, fun u hu ↦ (hU_sub hu).1.le⟩
    have ha0 : 0 ≤ a := le_csInf hUne fun u hu ↦ (hU_sub hu).1.le
    have ha1 : a ≤ 1 := (csInf_le hBdd hUne.some_mem).trans (hU_sub hUne.some_mem).2.le
    have hsub1 : Set.Ioo a 1 ⊆ U := fun v hv ↦ by
      obtain ⟨u, hu, huv⟩ := exists_lt_of_csInf_lt hUne hv.1
      exact hU_up hu ⟨ha0.trans_lt hv.1, hv.2⟩ huv.le
    have hsub2 : U ⊆ Set.Ico a 1 := fun u hu ↦ ⟨csInf_le hBdd hu, (hU_sub hu).2⟩
    have hsing : Set.Ico a 1 \ Set.Ioo a 1 ⊆ {a} := fun x hx ↦
      Set.mem_singleton_iff.mpr (le_antisymm (not_lt.mp fun hlt ↦ hx.2 ⟨hlt, hx.1.2⟩) hx.1.1)
    have h1 : volume (Set.Ioo a 1 \ U) = 0 := by rw [Set.sdiff_eq_empty.mpr hsub1, measure_empty]
    have h2 : volume (U \ Set.Ioo a 1) = 0 :=
      measure_mono_null (Set.sdiff_subset_sdiff_left hsub2)
        (measure_mono_null hsing Real.volume_singleton)
    exact ⟨a, ⟨ha0, ha1⟩, Filter.eventuallyEqSet_iff.mpr (by
      filter_upwards [compl_mem_ae_iff.mpr h1, compl_mem_ae_iff.mpr h2] with u hu1 hu2
      exact ⟨fun hu ↦ by by_contra hno; exact hu2 ⟨hu, hno⟩,
        fun hu ↦ by by_contra hno; exact hu1 ⟨hu, hno⟩⟩)⟩

private lemma ae_eq_Ioo_one_sub_of_upward_Ioo {U : Set ℝ} (hU_sub : U ⊆ Set.Ioo (0 : ℝ) 1)
    (hU_up : ∀ ⦃u v : ℝ⦄, u ∈ U → v ∈ Set.Ioo (0 : ℝ) 1 → u ≤ v → v ∈ U) :
    U =ᵐ[volume] Set.Ioo (1 - (volume.restrict (Set.Ioo (0 : ℝ) 1)).real U) 1 := by
  obtain ⟨a, ha, hae⟩ := exists_Ioo_ae_eq_of_upward_Ioo hU_sub hU_up
  have hvol : (volume.restrict (Set.Ioo (0 : ℝ) 1)).real U = 1 - a := by
    rw [measureReal_congr (ae_restrict_of_ae hae), Measure.real,
      Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo ha.1 le_rfl), ← Measure.real,
      Real.volume_real_Ioo_of_le ha.2]
  simpa only [hvol, sub_sub_cancel] using hae

/-- **Quantile Choquet representation**: if `h p = ∫ u in Ioo (1 - p) 1, γ u` on `[0, 1]` for an
integrable spectrum `γ` on `(0, 1)` and `γ * (P.map X).quantile` is integrable on `(0, 1)`, then
`signedChoquetIntegral h P X = spectralRiskMeasure γ (P.map X)`. -/
theorem signedChoquetIntegral_eq_spectralRiskMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h γ : ℝ → ℝ} {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hγ : IntegrableOn γ (Set.Ioo (0 : ℝ) 1))
    (hγq : IntegrableOn (fun u ↦ γ u * (P.map X).quantile u) (Set.Ioo (0 : ℝ) 1))
    (hh : ∀ p ∈ Set.Icc (0 : ℝ) 1, h p = ∫ u in Set.Ioo (1 - p) 1, γ u) :
    signedChoquetIntegral h P X = spectralRiskMeasure γ (P.map X) := by
  let μ : Measure ℝ := P.map X
  have _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  let q : ℝ → ℝ := μ.quantile
  have hq : Measurable q := Measure.measurable_quantile μ
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hU_ae (x : ℝ) : {u ∈ Set.Ioo (0 : ℝ) 1 | x ≤ q u} =ᵐ[volume]
      Set.Ioo (1 - P.real {ω | x ≤ X ω}) 1 := by
    have hmass : ν.real {u ∈ Set.Ioo (0 : ℝ) 1 | x ≤ q u} = P.real {ω | x ≤ X ω} := by
      change (volume.restrict (Set.Ioo (0 : ℝ) 1)).real (Set.Ioo 0 1 ∩ q ⁻¹' Set.Ici x) = _
      rw [Measure.real, Measure.restrict_apply (measurableSet_Ioo.inter (hq measurableSet_Ici)),
        Set.inter_right_comm, Set.inter_self, Set.inter_comm,
        ← Measure.restrict_apply' measurableSet_Ioo, ← Measure.map_apply hq measurableSet_Ici,
        Measure.map_quantile_volume_Ioo μ, ← Measure.real]
      change (P.map X).real (Set.Ici x) = P.real (X ⁻¹' Set.Ici x)
      exact map_measureReal_apply_of_aemeasurable hX measurableSet_Ici
    rw [← hmass]
    exact ae_eq_Ioo_one_sub_of_upward_Ioo (fun _ hu ↦ hu.1)
      fun u v hu hv hle ↦ ⟨hv, hu.2.trans (Measure.monotoneOn_quantile μ hu.1 hv hle)⟩
  let Fp : ℝ → ℝ → ℝ := fun x u ↦ (Set.Iic (q u)).indicator (fun _ ↦ γ u) x
  let Fm : ℝ → ℝ → ℝ := fun x u ↦ (Set.Ioi (q u)).indicator (fun _ ↦ -γ u) x
  have hpos_x (x : ℝ) : h (P.real {ω | x ≤ X ω}) = ∫ u in Set.Ioo (0 : ℝ) 1, Fp x u := by
    have hUm : MeasurableSet (Set.Ioo (0 : ℝ) 1 ∩ q ⁻¹' Set.Ici x) :=
      measurableSet_Ioo.inter (hq measurableSet_Ici)
    rw [hh _ ⟨measureReal_nonneg, measureReal_le_one⟩, setIntegral_congr_set (hU_ae x).symm]
    change ∫ u in (Set.Ioo (0 : ℝ) 1 ∩ q ⁻¹' Set.Ici x), γ u = _
    rw [← Set.inter_eq_right.mpr Set.inter_subset_left, ← setIntegral_indicator hUm]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      by_cases hxu : x ≤ q u <;> simp [Fp, hu, hxu]
  have hneg_x (x : ℝ) : h (P.real {ω | x ≤ X ω}) - h 1 = ∫ u in Set.Ioo (0 : ℝ) 1, Fm x u := by
    have hh1 : h 1 = ∫ u in Set.Ioo (0 : ℝ) 1, γ u := by
      simpa only [sub_self] using hh 1 ⟨zero_le_one, le_rfl⟩
    have hintp : IntegrableOn (Fp x) (Set.Ioo (0 : ℝ) 1) :=
      (hγ.indicator (hq (measurableSet_Ici (a := x)))).congr_fun (fun u _ ↦ by
        by_cases hxu : x ≤ q u <;> simp [Fp, hxu]) measurableSet_Ioo
    have hsub : (fun u ↦ Fp x u - γ u) = Fm x := funext fun u ↦ by
      dsimp [Fp, Fm]; by_cases hxu : x ≤ q u
      · rw [Set.indicator_of_mem hxu, Set.indicator_of_notMem hxu.not_gt]; ring
      · rw [Set.indicator_of_notMem hxu, Set.indicator_of_mem (not_le.mp hxu)]; ring
    rw [hpos_x x, hh1, ← integral_sub hintp hγ, hsub]
  let γ' : ℝ → ℝ := hγ.aestronglyMeasurable.mk γ
  have hγ'_meas : Measurable γ' := hγ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hγ_ae : γ =ᵐ[ν] γ' := hγ.aestronglyMeasurable.ae_eq_mk
  have hFp_int : Integrable (Function.uncurry Fp)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod ν) := by
    have hSp : MeasurableSet {p : ℝ × ℝ | p.1 ≤ q p.2} :=
      measurableSet_le measurable_fst (hq.comp measurable_snd)
    have hmeas : AEStronglyMeasurable (Function.uncurry Fp)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod ν) := by
      refine ((hγ'_meas.comp measurable_snd).indicator hSp).aestronglyMeasurable.congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hγ_ae] with p hp
      by_cases hle : p.1 ≤ q p.2 <;> simp [Fp, Function.uncurry, hle, hp]
    refine (integrable_prod_iff' hmeas).mpr ⟨ae_of_all ν fun u ↦
      (integrable_indicator_iff (measurableSet_Iic (a := q u))).mpr
        (integrableOn_const (C := γ u) (hs := by
          rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic,
            Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)), ?_⟩
    have hnorm (u : ℝ) : (∫ x in Set.Ioi (0 : ℝ), ‖Fp x u‖) = max (q u) 0 * |γ u| := by
      have heq : (fun x ↦ ‖Fp x u‖) = (Set.Iic (q u)).indicator (fun _ ↦ |γ u|) := by
        ext x; by_cases hx : x ≤ q u <;> simp [Fp, hx]
      rw [heq, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
        smul_eq_mul, Real.volume_real_Ioc, sub_zero]
    simp_rw [Function.uncurry_apply_pair, hnorm]
    exact hγq.norm.mono' ((hq.max measurable_const).aestronglyMeasurable.mul
      hγ.aestronglyMeasurable.norm) (ae_of_all ν fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) (abs_nonneg _)),
          Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (abs_nonneg _))
  have hFm_int : Integrable (Function.uncurry Fm)
      ((volume.restrict (Set.Iic (0 : ℝ))).prod ν) := by
    have hSm : MeasurableSet {p : ℝ × ℝ | q p.2 < p.1} :=
      measurableSet_lt (hq.comp measurable_snd) measurable_fst
    have hmeas : AEStronglyMeasurable (Function.uncurry Fm)
        ((volume.restrict (Set.Iic (0 : ℝ))).prod ν) := by
      refine ((hγ'_meas.comp measurable_snd).neg.indicator hSm).aestronglyMeasurable.congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hγ_ae] with p hp
      by_cases hlt : q p.2 < p.1 <;> simp [Fm, Function.uncurry, hlt, hp]
    refine (integrable_prod_iff' hmeas).mpr ⟨ae_of_all ν fun u ↦
      (integrable_indicator_iff (measurableSet_Ioi (a := q u))).mpr
        (integrableOn_const (C := -γ u) (hs := by
          rw [Measure.restrict_apply measurableSet_Ioi, Set.Ioi_inter_Iic, Real.volume_Ioc]
          exact ENNReal.ofReal_ne_top)), ?_⟩
    have hnorm (u : ℝ) : (∫ x in Set.Iic (0 : ℝ), ‖Fm x u‖) = max (-q u) 0 * |γ u| := by
      have heq : (fun x ↦ ‖Fm x u‖) = (Set.Ioi (q u)).indicator (fun _ ↦ |γ u|) := by
        ext x; by_cases hx : q u < x <;> simp [Fm, hx]
      rw [heq, setIntegral_indicator measurableSet_Ioi, Set.inter_comm, Set.Ioi_inter_Iic,
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, zero_sub]
    simp_rw [Function.uncurry_apply_pair, hnorm]
    exact hγq.norm.mono' ((hq.neg.max measurable_const).aestronglyMeasurable.mul
      hγ.aestronglyMeasurable.norm) (ae_of_all ν fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) (abs_nonneg _)),
          Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) (abs_nonneg _))
  have hswap_p : (∫ x in Set.Ioi (0 : ℝ), h (P.real {ω | x ≤ X ω})) =
      ∫ u in Set.Ioo (0 : ℝ) 1, γ u * max (q u) 0 := by
    simp_rw [hpos_x]; rw [integral_integral_swap hFp_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    change ∫ x in Set.Ioi (0 : ℝ), (Set.Iic (q u)).indicator (fun _ ↦ γ u) x = _
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
      smul_eq_mul, Real.volume_real_Ioc, sub_zero, mul_comm]
  have hswap_m : (∫ x in Set.Iic (0 : ℝ), (h (P.real {ω | x ≤ X ω}) - h 1)) =
      ∫ u in Set.Ioo (0 : ℝ) 1, γ u * min (q u) 0 := by
    simp_rw [hneg_x]; rw [integral_integral_swap hFm_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    change ∫ x in Set.Iic (0 : ℝ), (Set.Ioi (q u)).indicator (fun _ ↦ -γ u) x = _
    rw [setIntegral_indicator measurableSet_Ioi, Set.inter_comm, Set.Ioi_inter_Iic,
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, zero_sub]
    rcases le_total (q u) 0 with hq0 | hq0
    · simp [hq0, neg_nonneg.mpr hq0]; ring
    · simp [hq0, neg_nonpos.mpr hq0]
  have hint_max : IntegrableOn (fun u ↦ γ u * max (q u) 0) (Set.Ioo (0 : ℝ) 1) :=
    hγq.norm.mono' (hγ.aestronglyMeasurable.mul (hq.max measurable_const).aestronglyMeasurable)
      (ae_of_all ν fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨(neg_nonpos.mpr (abs_nonneg _)).trans
          (le_max_right _ _), max_le (le_abs_self _) (abs_nonneg _)⟩) (abs_nonneg _))
  have hint_min : IntegrableOn (fun u ↦ γ u * min (q u) 0) (Set.Ioo (0 : ℝ) 1) :=
    (hγq.sub hint_max).congr_fun (fun u _ ↦ by
      have hmm := min_add_max (q u) 0
      change γ u * q u - γ u * max (q u) 0 = γ u * min (q u) 0
      linear_combination -γ u * hmm) measurableSet_Ioo
  rw [signedChoquetIntegral_apply, hswap_m, hswap_p, ← integral_add hint_min hint_max,
    spectralRiskMeasure_apply]
  exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
    rw [← mul_add, min_add_max, add_zero]

end QuantileRepresentation

/-! ### Comonotonicity and comonotonic additivity -/

section Comonotonicity

/-- Two real random variables `X, Y : Ω → ℝ` are **comonotonic** under `P` if
`0 ≤ (X ω₁ - X ω₂) * (Y ω₁ - Y ω₂)` for `(P.prod P)`-almost every `(ω₁, ω₂)`. -/
def AreComonotonic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) : Prop :=
  ∀ᵐ p ∂(P.prod P), 0 ≤ (X p.1 - X p.2) * (Y p.1 - Y p.2)

/-- Definitional equality for `ProbabilityTheory.AreComonotonic`. -/
lemma areComonotonic_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) :
    AreComonotonic P X Y = ∀ᵐ p ∂(P.prod P), 0 ≤ (X p.1 - X p.2) * (Y p.1 - Y p.2) := by rfl

/-- Equivalence characterization of `ProbabilityTheory.AreComonotonic`. -/
@[simp, grind =] lemma areComonotonic_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} :
    AreComonotonic P X Y ↔ ∀ᵐ p ∂(P.prod P), 0 ≤ (X p.1 - X p.2) * (Y p.1 - Y p.2) := Iff.rfl

/-- Comonotonicity is symmetric in `X` and `Y`. -/
theorem AreComonotonic.symm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
    (h : AreComonotonic P X Y) : AreComonotonic P Y X :=
  h.mono fun _ hp ↦ by simpa only [mul_comm] using hp

/-- Comonotonicity is invariant under `P`-almost-everywhere equality. -/
theorem AreComonotonic.congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X X' Y Y' : Ω → ℝ} (h : AreComonotonic P X Y) (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') :
    AreComonotonic P X' Y' := by
  filter_upwards [h, Measure.quasiMeasurePreserving_fst.ae hX,
    Measure.quasiMeasurePreserving_snd.ae hX, Measure.quasiMeasurePreserving_fst.ae hY,
    Measure.quasiMeasurePreserving_snd.ae hY] with p hp hx1 hx2 hy1 hy2
  rwa [← hx1, ← hx2, ← hy1, ← hy2]

/-- Every random variable is comonotonic with itself. -/
theorem areComonotonic_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    AreComonotonic P X X := Eventually.of_forall fun p ↦ mul_self_nonneg (X p.1 - X p.2)

/-- Pointwise comonotonicity everywhere implies `AreComonotonic P X Y`. -/
theorem areComonotonic_of_forall {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {X Y : Ω → ℝ}
    (h : ∀ ω₁ ω₂, 0 ≤ (X ω₁ - X ω₂) * (Y ω₁ - Y ω₂)) : AreComonotonic P X Y :=
  Eventually.of_forall fun p ↦ h p.1 p.2

/-- Pointwise comonotonicity on a measurable event of probability `1` implies `AreComonotonic`. -/
theorem areComonotonic_of_forall_mem {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {S : Set Ω}
    (hS_meas : MeasurableSet S) (hS : P S = 1)
    (h : ∀ ω₁ ∈ S, ∀ ω₂ ∈ S, 0 ≤ (X ω₁ - X ω₂) * (Y ω₁ - Y ω₂)) :
    AreComonotonic P X Y := by
  have hS_ae : ∀ᵐ ω ∂P, ω ∈ S := by
    rw [ae_iff, show {a | a ∉ S} = Sᶜ from rfl,
      measure_compl hS_meas (measure_ne_top P S), hS, measure_univ, tsub_self]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hS_ae,
    Measure.quasiMeasurePreserving_snd.ae hS_ae] with p hp1 hp2
  exact h p.1 hp1 p.2 hp2

/-- Two monotone functions of a common random variable `Z` (on a set `s` carrying `P`-almost every
value) are comonotonic. -/
theorem areComonotonic_of_monotoneOn_comp {Ω α : Type*} [MeasurableSpace Ω] [LinearOrder α]
    {P : Measure Ω} {Z : Ω → α} {f g : α → ℝ} {s : Set α}
    (hf : MonotoneOn f s) (hg : MonotoneOn g s) (hZ : ∀ᵐ ω ∂P, Z ω ∈ s) :
    AreComonotonic P (f ∘ Z) (g ∘ Z) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hZ,
    Measure.quasiMeasurePreserving_snd.ae hZ] with p hp1 hp2
  rcases le_total (Z p.1) (Z p.2) with hle | hle
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf hp1 hp2 hle))
      (sub_nonpos.mpr (hg hp1 hp2 hle))
  · exact mul_nonneg (sub_nonneg.mpr (hf hp2 hp1 hle)) (sub_nonneg.mpr (hg hp2 hp1 hle))

private lemma measure_sdiff_eq_zero_of_areComonotonic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hcom : AreComonotonic P X Y) (a b : ℝ) :
    P ((X ⁻¹' Set.Iic a) \ (Y ⁻¹' Set.Iic b)) = 0 ∨
      P ((Y ⁻¹' Set.Iic b) \ (X ⁻¹' Set.Iic a)) = 0 := by
  have hnull : (P.prod P)
      (((X ⁻¹' Set.Iic a) \ (Y ⁻¹' Set.Iic b)) ×ˢ ((Y ⁻¹' Set.Iic b) \ (X ⁻¹' Set.Iic a))) = 0 := by
    refine measure_mono_null (fun p ⟨hp1, hp2⟩ ↦ ?_) (ae_iff.mp hcom)
    change ¬ (0 ≤ (X p.1 - X p.2) * (Y p.1 - Y p.2))
    rw [not_le]
    exact mul_neg_of_neg_of_pos (sub_lt_zero.mpr (lt_of_le_of_lt hp1.1 (not_le.mp hp2.2)))
      (sub_pos.mpr (lt_of_le_of_lt hp2.1 (not_le.mp hp1.2)))
  rw [Measure.prod_prod] at hnull; exact mul_eq_zero.mp hnull

/-- **Pointwise quantile additivity for comonotonic pairs**: on any probability space, if `X` and
`Y` are `AEMeasurable` and comonotonic, then for every `u ∈ (0, 1)`,
`(P.map (X + Y)).quantile u = (P.map X).quantile u + (P.map Y).quantile u`. -/
theorem quantile_map_add_of_areComonotonic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hcom : AreComonotonic P X Y)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (P.map (X + Y)).quantile u = (P.map X).quantile u + (P.map Y).quantile u := by
  have hXY : AEMeasurable (X + Y) P := hX.add hY
  have _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have _ : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hY).mpr ‹_›
  have _ : IsProbabilityMeasure (P.map (X + Y)) :=
    (Measure.isProbabilityMeasure_map_iff hXY).mpr ‹_›
  set qx := (P.map X).quantile u; set qy := (P.map Y).quantile u
  refine le_antisymm ?_ ?_
  · rw [Measure.quantile_le_iff _ hu.1 hu.2, Measure.cdf_map P (X + Y) hXY (qx + qy)]
    let A : Set Ω := X ⁻¹' Set.Iic qx; let B : Set Ω := Y ⁻¹' Set.Iic qy
    have hAx : u ≤ P.real A := by
      have h := Measure.le_cdf_quantile (P.map X) hu.2; rwa [Measure.cdf_map P X hX qx] at h
    have hBy : u ≤ P.real B := by
      have h := Measure.le_cdf_quantile (P.map Y) hu.2; rwa [Measure.cdf_map P Y hY qy] at h
    have hAB_le : u ≤ P.real (A ∩ B) := by
      rcases measure_sdiff_eq_zero_of_areComonotonic hcom qx qy with h0 | h0
      · exact hAx.trans (ENNReal.toReal_mono (measure_ne_top P _) ((measure_mono
          fun ω h ↦ by by_cases hB : ω ∈ B <;> simp [h]).trans
          ((measure_union_le (A ∩ B) (A \ B)).trans (by rw [h0, add_zero]))))
      · exact hBy.trans (ENNReal.toReal_mono (measure_ne_top P _) ((measure_mono
          fun ω h ↦ by
            by_cases hA : ω ∈ A
            · exact Or.inl ⟨hA, h⟩
            · exact Or.inr ⟨h, hA⟩).trans
          ((measure_union_le (A ∩ B) (B \ A)).trans (by rw [h0, add_zero]))))
    exact hAB_le.trans (ENNReal.toReal_mono (measure_ne_top P _)
      (measure_mono fun _ hω ↦ add_le_add hω.1 hω.2))
  · refine le_of_forall_sub_le fun ε hε ↦ ?_
    set a := qx - ε / 2; set b := qy - ε / 2
    let A : Set Ω := X ⁻¹' Set.Iic a; let B : Set Ω := Y ⁻¹' Set.Iic b
    have hAx : P.real A < u := by
      have h := (Measure.lt_quantile_iff (P.map X) hu.1 hu.2).mp (sub_lt_self qx (half_pos hε))
      rwa [Measure.cdf_map P X hX a] at h
    have hBy : P.real B < u := by
      have h := (Measure.lt_quantile_iff (P.map Y) hu.1 hu.2).mp (sub_lt_self qy (half_pos hε))
      rwa [Measure.cdf_map P Y hY b] at h
    have hAB_lt : P.real (A ∪ B) < u := by
      rcases measure_sdiff_eq_zero_of_areComonotonic hcom a b with h0 | h0
      · exact (ENNReal.toReal_mono (measure_ne_top P _) ((measure_mono
          fun _ h ↦ by rcases h with h | h <;> simp_all).trans
          ((measure_union_le (A \ B) B).trans (by rw [h0, zero_add])))).trans_lt hBy
      · exact (ENNReal.toReal_mono (measure_ne_top P _) ((measure_mono
          fun _ h ↦ by rcases h with h | h <;> simp_all).trans
          ((measure_union_le A (B \ A)).trans (by rw [h0, add_zero])))).trans_lt hAx
    have hsub : P.real ((X + Y) ⁻¹' Set.Iic (a + b)) ≤ P.real (A ∪ B) := by
      refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω hω ↦ ?_)
      change X ω + Y ω ≤ a + b at hω; by_contra hnot
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_Iic, not_or, not_le, A, B] at hnot
      linarith
    have hlt : qx + qy - ε < (P.map (X + Y)).quantile u := by
      rw [show qx + qy - ε = a + b from by simp only [a, b]; ring,
        Measure.lt_quantile_iff _ hu.1 hu.2, Measure.cdf_map P (X + Y) hXY (a + b)]
      exact hsub.trans_lt hAB_lt
    exact hlt.le

/-- **Comonotonic additivity** for signed spectral risk measures: for any weighting function `γ`
and any comonotonic `AEMeasurable` pair `X, Y`,
`spectralRiskMeasure γ (P.map (X + Y))` equals the sum of the marginal spectral risk measures. -/
theorem spectralRiskMeasure_map_add_of_areComonotonic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ → ℝ} {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hcom : AreComonotonic P X Y)
    (hγX : IntegrableOn (fun u ↦ γ u * (P.map X).quantile u) (Set.Ioo (0 : ℝ) 1))
    (hγY : IntegrableOn (fun u ↦ γ u * (P.map Y).quantile u) (Set.Ioo (0 : ℝ) 1)) :
    spectralRiskMeasure γ (P.map (X + Y)) =
      spectralRiskMeasure γ (P.map X) + spectralRiskMeasure γ (P.map Y) := by
  have hcongr (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
      γ u * (P.map (X + Y)).quantile u =
        γ u * (P.map X).quantile u + γ u * (P.map Y).quantile u := by
    rw [quantile_map_add_of_areComonotonic hX hY hcom hu, mul_add]
  rw [spectralRiskMeasure_apply, spectralRiskMeasure_apply, spectralRiskMeasure_apply,
    setIntegral_congr_fun measurableSet_Ioo hcongr, integral_add hγX hγY]

/-- **Atomless realization of comonotonic pairs**: on an atomless probability space `(Ω, P)`, any
two Borel probability laws `μ, ν` on `ℝ` can be realized as the marginal laws of a measurable
comonotonic pair `(X, Y)`. -/
theorem exists_areComonotonic_map_eq_of_isAtomless {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [IsAtomless P]
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ X Y : Ω → ℝ, Measurable X ∧ Measurable Y ∧ P.map X = μ ∧ P.map Y = ν ∧
      AreComonotonic P X Y := by
  obtain ⟨U, hUm, hUmem, hUmap⟩ := IsAtomless.exists_uniform_Ioo P
  refine ⟨μ.quantile ∘ U, ν.quantile ∘ U, (Measure.measurable_quantile μ).comp hUm,
    (Measure.measurable_quantile ν).comp hUm, ?_, ?_,
    areComonotonic_of_monotoneOn_comp (Measure.monotoneOn_quantile μ)
      (Measure.monotoneOn_quantile ν) (ae_of_all P hUmem)⟩
  · rw [← Measure.map_map (Measure.measurable_quantile μ) hUm, hUmap,
      Measure.map_quantile_volume_Ioo]
  · rw [← Measure.map_map (Measure.measurable_quantile ν) hUm, hUmap,
      Measure.map_quantile_volume_Ioo]

end Comonotonicity

/-! ### Subadditivity for nondecreasing signed spectra -/

section Subadditivity

/-- **Neyman–Pearson / Rockafellar–Uryasev level-set Expected Shortfall bound**: for any
`Z ∈ L¹(P)`, `α ∈ (0, 1)`, and subset `A` with `P.real A = 1 - α`,
`∫ ω in A, Z ω ∂P ≤ (1 - α) * rvExpectedShortfall P α Z`. -/
theorem setIntegral_le_one_sub_mul_rvExpectedShortfall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Integrable Z P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {A : Set Ω} (hAP : P.real A = 1 - α) :
    ∫ ω in A, Z ω ∂P ≤ (1 - α) * rvExpectedShortfall P α Z := by
  have _ : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr ‹_›
  have hZid : Integrable id (P.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).mpr hZ
  set t := valueAtRisk (P.map Z) α
  have hcall : Integrable (fun x : ℝ ↦ max (x - t) 0) (P.map Z) := by
    simpa only [callPayoff_def] using integrable_callPayoff_of_integrable_id hZid t
  have hmax_int : Integrable (fun ω ↦ max (Z ω - t) 0) P :=
    (integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
      hZ.aemeasurable).mp hcall
  have hle1 : ∫ ω in A, Z ω ∂P ≤ t * P.real A + ∫ ω in A, max (Z ω - t) 0 ∂P := by
    have hint := integral_mono hZ.integrableOn
      ((integrableOn_const (C := t) (hs := measure_ne_top P A)).add hmax_int.integrableOn)
      fun ω ↦ by dsimp; linarith [le_max_left (Z ω - t) 0]
    simp only [Pi.add_apply] at hint
    rwa [integral_add (integrableOn_const (C := t) (hs := measure_ne_top P A))
        hmax_int.integrableOn,
      setIntegral_const, smul_eq_mul, mul_comm (P.real A) t] at hint
  have hle2 : ∫ ω in A, max (Z ω - t) 0 ∂P ≤ ∫ ω, max (Z ω - t) 0 ∂P :=
    setIntegral_le_integral hmax_int (ae_of_all P fun _ ↦ le_max_right _ _)
  have hru : t + (1 - α)⁻¹ * ∫ ω, max (Z ω - t) 0 ∂P = rvExpectedShortfall P α Z := by
    rw [rvExpectedShortfall_apply, ← rockafellarUryasevObj_valueAtRisk hZid hα,
      rockafellarUryasevObj_apply,
      integral_map hZ.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  rw [← hru, mul_add, mul_inv_cancel_left₀ (sub_pos.mpr hα.2).ne', mul_comm (1 - α) t]
  rw [hAP] at hle1; linarith

private lemma setIntegral_quantile_Ioo_add_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∫ u in Set.Ioo α 1, (P.map (X + Y)).quantile u) ≤
      (∫ u in Set.Ioo α 1, (P.map X).quantile u) +
        ∫ u in Set.Ioo α 1, (P.map Y).quantile u := by
  rcases hα.1.eq_or_lt with rfl | hα0
  · have hq (Z : Ω → ℝ) (hZ : Integrable Z P) :
        (∫ u in Set.Ioo (0 : ℝ) 1, (P.map Z).quantile u) = ∫ ω, Z ω ∂P := by
      have _ : IsProbabilityMeasure (P.map Z) :=
        (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr ‹_›
      rw [Measure.setIntegral_quantile_eq_integral (P.map Z),
        show (∫ x, x ∂(P.map Z)) = ∫ x, id x ∂(P.map Z) from rfl,
        integral_map hZ.aemeasurable aestronglyMeasurable_id]; rfl
    rw [hq (X + Y) (hX.add hY), hq X hX, hq Y hY]
    simpa only [Pi.add_apply] using le_of_eq (integral_add hX hY)
  · rcases hα.2.eq_or_lt with rfl | hα1
    · simp
    · have h1α : 0 < 1 - α := sub_pos.mpr hα1
      have hsub := mul_le_mul_of_nonneg_left (rvExpectedShortfall_add_le ⟨hα0, hα1⟩ hX hY) h1α.le
      have hrew (Z : Ω → ℝ) :
          (1 - α) * rvExpectedShortfall P α Z = ∫ u in Set.Ioo α 1, (P.map Z).quantile u := by
        rw [rvExpectedShortfall_apply, expectedShortfall_apply, mul_inv_cancel_left₀ h1α.ne']
      rwa [mul_add, hrew (X + Y), hrew X, hrew Y] at hsub

private lemma integrableOn_quantile_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Integrable Z P) :
    IntegrableOn (P.map Z).quantile (Set.Ioo (0 : ℝ) 1) := by
  have _ : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr ‹_›
  exact (Measure.integrableOn_quantile_iff (P.map Z)).mpr
    ((integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).mpr hZ)

private lemma integrableOn_mul_quantile_of_bdd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ → ℝ}
    (hγ_mono : MonotoneOn γ (Set.Ioo (0 : ℝ) 1)) {K : ℝ}
    (hγ_bdd : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ‖γ u‖ ≤ K) {Z : Ω → ℝ} (hZ : Integrable Z P) :
    IntegrableOn (fun u ↦ γ u * (P.map Z).quantile u) (Set.Ioo (0 : ℝ) 1) := by
  have hγ_am : AEMeasurable γ (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    aemeasurable_restrict_of_monotoneOn (μ := volume) measurableSet_Ioo hγ_mono
  refine ((integrableOn_quantile_of_integrable hZ).norm.const_mul (max K 0)).mono'
    (hγ_am.aestronglyMeasurable.mul (Measure.measurable_quantile (P.map Z)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hγ_bdd u hu).trans (le_max_left K 0)) (norm_nonneg _)

private lemma spectralRiskMeasure_add_le_of_bdd_nonneg_monotone {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ → ℝ}
    (hγ_mono : MonotoneOn γ (Set.Ioo (0 : ℝ) 1)) {K : ℝ}
    (hγ_bdd : ∀ u ∈ Set.Ioo (0 : ℝ) 1, γ u ∈ Set.Icc 0 K)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    spectralRiskMeasure γ (P.map (X + Y)) ≤
      spectralRiskMeasure γ (P.map X) + spectralRiskMeasure γ (P.map Y) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let νK : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) K)
  have _ : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have _ : IsFiniteMeasure νK := ⟨by simp [νK, Real.volume_Ioo]⟩
  have hγ_am : AEMeasurable γ ν :=
    aemeasurable_restrict_of_monotoneOn (μ := volume) measurableSet_Ioo hγ_mono
  let G : (ℝ → ℝ) → ℝ → ℝ → ℝ := fun q t u ↦ (Set.Iic (γ u)).indicator (fun _ ↦ q u) t
  have hprod_int (Z : Ω → ℝ) (hZ : Integrable Z P) :
      Integrable (Function.uncurry (G (P.map Z).quantile)) (νK.prod ν) := by
    have hq_meas : Measurable (P.map Z).quantile := Measure.measurable_quantile (P.map Z)
    have hS : MeasurableSet {p : ℝ × ℝ | p.1 ≤ hγ_am.mk γ p.2} :=
      measurableSet_le measurable_fst (hγ_am.measurable_mk.comp measurable_snd)
    have hmeas : AEStronglyMeasurable (Function.uncurry (G (P.map Z).quantile)) (νK.prod ν) := by
      refine ((hq_meas.comp measurable_snd).indicator hS).aestronglyMeasurable.congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hγ_am.ae_eq_mk] with p hp
      dsimp only [Function.uncurry, Function.comp_apply, G]
      by_cases hle : p.1 ≤ γ p.2
      · have hle' : p.1 ≤ hγ_am.mk γ p.2 := hp ▸ hle
        rw [Set.indicator_of_mem hle', Set.indicator_of_mem hle]; rfl
      · have hle' : ¬ p.1 ≤ hγ_am.mk γ p.2 := hp ▸ hle
        rw [Set.indicator_of_notMem hle', Set.indicator_of_notMem hle]
    refine ((integrableOn_quantile_of_integrable hZ).norm.comp_snd νK).mono' hmeas
      (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry, G]; exact norm_indicator_le_norm_self _ _
  have hlayer (Z : Ω → ℝ) (hZ : Integrable Z P) :
      spectralRiskMeasure γ (P.map Z) =
        ∫ t in Set.Ioo (0 : ℝ) K, ∫ u in Set.Ioo (0 : ℝ) 1, G (P.map Z).quantile t u := by
    have hswap : (∫ t in Set.Ioo (0 : ℝ) K,
        ∫ u in Set.Ioo (0 : ℝ) 1, G (P.map Z).quantile t u) =
        ∫ u in Set.Ioo (0 : ℝ) 1, ∫ t in Set.Ioo (0 : ℝ) K, G (P.map Z).quantile t u :=
      integral_integral_swap (hprod_int Z hZ)
    rw [hswap, spectralRiskMeasure_apply]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have ha := hγ_bdd u hu
    symm
    change ∫ t in Set.Ioo (0 : ℝ) K, (Set.Iic (γ u)).indicator (fun _ ↦ (P.map Z).quantile u) t = _
    rw [← integral_Ioc_eq_integral_Ioo, setIntegral_indicator measurableSet_Iic,
      Set.Ioc_inter_Iic, min_eq_right ha.2, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le ha.1, sub_zero]
  have houter (Z : Ω → ℝ) (hZ : Integrable Z P) :
      Integrable (fun t : ℝ ↦ ∫ u in Set.Ioo (0 : ℝ) 1, G (P.map Z).quantile t u) νK :=
    (hprod_int Z hZ).integral_prod_left
  rw [hlayer (X + Y) (hX.add hY), hlayer X hX, hlayer Y hY,
    ← integral_add (houter X hX) (houter Y hY)]
  refine integral_mono (houter (X + Y) (hX.add hY)) ((houter X hX).add (houter Y hY)) fun t ↦ ?_
  obtain ⟨a, ha, hae⟩ := exists_Ioo_ae_eq_of_upward_Ioo
    (U := {u ∈ Set.Ioo (0 : ℝ) 1 | t ≤ γ u}) (fun _ hu ↦ hu.1)
    fun u v hu hv hle ↦ ⟨hv, hu.2.trans (hγ_mono hu.1 hv hle)⟩
  have hslice (Z : Ω → ℝ) :
      (∫ u in Set.Ioo (0 : ℝ) 1, G (P.map Z).quantile t u) =
        ∫ u in Set.Ioo a 1, (P.map Z).quantile u := by
    have hae_ind : (fun u ↦ G (P.map Z).quantile t u) =ᵐ[ν]
        (Set.Ioo a 1).indicator (P.map Z).quantile := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        Filter.eventuallyEqSet_iff.mp (ae_restrict_of_ae hae)] with u hu hiff
      have hmem : t ≤ γ u ↔ u ∈ Set.Ioo a 1 := by simpa [hu] using hiff
      by_cases htu : t ≤ γ u
      · simp [G, htu, hmem.mp htu]
      · simp [G, htu, mt hmem.mpr htu]
    rw [integral_congr_ae hae_ind, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo ha.1 le_rfl)]
  dsimp only; rw [hslice (X + Y), hslice X, hslice Y]
  exact setIntegral_quantile_Ioo_add_le hX hY ha

/-- **Subadditivity of signed spectral risk measures for nondecreasing spectra**: for any
`γ : ℝ → ℝ` that is nondecreasing on `(0, 1)` (possibly taking negative values), if
`X, Y ∈ L¹(P)` and `γ * quantile` is integrable on `(0, 1)` for `X, Y, X + Y`, then
`spectralRiskMeasure γ (P.map (X + Y)) ≤
  spectralRiskMeasure γ (P.map X) + spectralRiskMeasure γ (P.map Y)`. -/
theorem spectralRiskMeasure_add_le_of_monotoneOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ → ℝ}
    (hγ_mono : MonotoneOn γ (Set.Ioo (0 : ℝ) 1))
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hγX : IntegrableOn (fun u ↦ γ u * (P.map X).quantile u) (Set.Ioo (0 : ℝ) 1))
    (hγY : IntegrableOn (fun u ↦ γ u * (P.map Y).quantile u) (Set.Ioo (0 : ℝ) 1))
    (hγXY : IntegrableOn (fun u ↦ γ u * (P.map (X + Y)).quantile u) (Set.Ioo (0 : ℝ) 1)) :
    spectralRiskMeasure γ (P.map (X + Y)) ≤
      spectralRiskMeasure γ (P.map X) + spectralRiskMeasure γ (P.map Y) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let γn : ℕ → ℝ → ℝ := fun n u ↦ max (-(n : ℝ)) (min (n : ℝ) (γ u))
  let γnPos : ℕ → ℝ → ℝ := fun n u ↦ γn n u + (n : ℝ)
  have hγn_mono (n : ℕ) : MonotoneOn (γn n) (Set.Ioo (0 : ℝ) 1) := fun u hu v hv huv ↦
    max_le_max_left _ (min_le_min_left _ (hγ_mono hu hv huv))
  have hγn_bdd (n : ℕ) (u : ℝ) : |γn n u| ≤ (n : ℝ) :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hγn_abs_le (n : ℕ) (u : ℝ) : |γn n u| ≤ |γ u| := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · refine le_max_iff.mpr ?_
      by_cases h : -(n : ℝ) ≤ γ u
      · exact Or.inr (le_min (by linarith [abs_nonneg (γ u)]) (neg_abs_le _))
      · exact Or.inl (by linarith [neg_abs_le (γ u)])
    · exact max_le (by linarith [abs_nonneg (γ u)]) ((min_le_right _ _).trans (le_abs_self _))
  have hshift (n : ℕ) (Z : Ω → ℝ) (hZ : Integrable Z P) :
      spectralRiskMeasure (γnPos n) (P.map Z) =
        spectralRiskMeasure (γn n) (P.map Z) + (n : ℝ) * ∫ ω, Z ω ∂P := by
    have h1 := integrableOn_mul_quantile_of_bdd (hγn_mono n) (fun u _ ↦ by
      rw [Real.norm_eq_abs]; exact hγn_bdd n u) hZ
    have h2 : IntegrableOn (fun u ↦ (n : ℝ) * (P.map Z).quantile u) (Set.Ioo (0 : ℝ) 1) :=
      (integrableOn_quantile_of_integrable hZ).const_mul (n : ℝ)
    have _ : IsProbabilityMeasure (P.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr ‹_›
    rw [spectralRiskMeasure_apply, spectralRiskMeasure_apply]
    simp_rw [γnPos, add_mul]
    rw [integral_add h1 h2, integral_const_mul, Measure.setIntegral_quantile_eq_integral (P.map Z),
      show (∫ x, x ∂(P.map Z)) = ∫ x, id x ∂(P.map Z) from rfl,
      integral_map hZ.aemeasurable aestronglyMeasurable_id]; rfl
  have hsub_n (n : ℕ) :
      spectralRiskMeasure (γn n) (P.map (X + Y)) ≤
        spectralRiskMeasure (γn n) (P.map X) + spectralRiskMeasure (γn n) (P.map Y) := by
    have hpos := spectralRiskMeasure_add_le_of_bdd_nonneg_monotone (γ := γnPos n)
      (fun u hu v hv huv ↦ by dsimp only [γnPos]; gcongr; exact hγn_mono n hu hv huv)
      (K := 2 * (n : ℝ)) (fun u _ ↦ ⟨by linarith [le_max_left (-(n : ℝ)) (min (n : ℝ) (γ u))],
        by linarith [max_le (by linarith : -(n : ℝ) ≤ n) (min_le_left (n : ℝ) (γ u))]⟩) hX hY
    rw [hshift n (X + Y) (hX.add hY), hshift n X hX, hshift n Y hY] at hpos
    have hadd : ∫ ω, (X + Y) ω ∂P = (∫ ω, X ω ∂P) + ∫ ω, Y ω ∂P := by
      simpa only [Pi.add_apply] using integral_add hX hY
    rw [hadd] at hpos; linarith
  have htend (Z : Ω → ℝ)
      (hγZ : IntegrableOn (fun u ↦ γ u * (P.map Z).quantile u) (Set.Ioo (0 : ℝ) 1)) :
      Tendsto (fun n : ℕ ↦ spectralRiskMeasure (γn n) (P.map Z)) atTop
        (𝓝 (spectralRiskMeasure γ (P.map Z))) := by
    simp_rw [spectralRiskMeasure_apply]
    refine tendsto_integral_of_dominated_convergence (F := fun n u ↦ γn n u * (P.map Z).quantile u)
      (fun u ↦ ‖γ u * (P.map Z).quantile u‖)
      (fun n ↦ (aemeasurable_restrict_of_monotoneOn (μ := volume) measurableSet_Ioo
        (hγn_mono n)).aestronglyMeasurable.mul
        (Measure.measurable_quantile (P.map Z)).aestronglyMeasurable)
      hγZ.norm (fun n ↦ ae_of_all ν fun u ↦ by
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hγn_abs_le n u) (abs_nonneg _))
      (ae_of_all ν fun u ↦ tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |γ u|)
        fun n hn ↦ by
          have hb := abs_le.mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
          simp [γn, min_eq_right hb.2, max_eq_right hb.1])
  exact le_of_tendsto_of_tendsto (htend (X + Y) hγXY)
    ((htend X hγX).add (htend Y hγY)) (Eventually.of_forall hsub_n)

end Subadditivity

/-! ### Inter-Expected Shortfall Range and sharpness witnesses -/

section InterExpectedShortfallRange

/-- Signed weighting spectrum `ierWeight α` of the Inter-Expected Shortfall Range at level `α`:
`(1 - α)⁻¹ * (Set.indicator (Set.Ioc α 1) 1 u - Set.indicator (Set.Ioc 0 (1 - α)) 1 u)`. -/
noncomputable def ierWeight (α u : ℝ) : ℝ :=
  (1 - α)⁻¹ * (Set.indicator (Set.Ioc α 1) 1 u - Set.indicator (Set.Ioc 0 (1 - α)) 1 u)

/-- Definitional equality for `ProbabilityTheory.ierWeight`. -/
lemma ierWeight_def (α : ℝ) : ierWeight α = fun u ↦
    (1 - α)⁻¹ * (Set.indicator (Set.Ioc α 1) 1 u - Set.indicator (Set.Ioc 0 (1 - α)) 1 u) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.ierWeight`. -/
@[simp, grind =] lemma ierWeight_apply (α u : ℝ) : ierWeight α u =
    (1 - α)⁻¹ * (Set.indicator (Set.Ioc α 1) 1 u - Set.indicator (Set.Ioc 0 (1 - α)) 1 u) := by rfl

/-- The **Inter-Expected Shortfall Range** `IER_α(μ)` of a Borel measure `μ` on `ℝ`:
`(1 - α)⁻¹ * ((∫ u in Set.Ioo α 1, μ.quantile u) - ∫ u in Set.Ioo 0 (1 - α), μ.quantile u)`. -/
noncomputable def interExpectedShortfallRange (μ : Measure ℝ) (α : ℝ) : ℝ :=
  (1 - α)⁻¹ *
    ((∫ u in Set.Ioo α 1, μ.quantile u) - ∫ u in Set.Ioo (0 : ℝ) (1 - α), μ.quantile u)

/-- Definitional equality for `ProbabilityTheory.interExpectedShortfallRange`. -/
lemma interExpectedShortfallRange_def (μ : Measure ℝ) : interExpectedShortfallRange μ = fun α ↦
    (1 - α)⁻¹ *
      ((∫ u in Set.Ioo α 1, μ.quantile u) - ∫ u in Set.Ioo (0 : ℝ) (1 - α), μ.quantile u) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.interExpectedShortfallRange`. -/
@[simp, grind =] lemma interExpectedShortfallRange_apply (μ : Measure ℝ) (α : ℝ) :
    interExpectedShortfallRange μ α = (1 - α)⁻¹ *
      ((∫ u in Set.Ioo α 1, μ.quantile u) - ∫ u in Set.Ioo (0 : ℝ) (1 - α), μ.quantile u) := by rfl

/-- Random-variable form of the Inter-Expected Shortfall Range. -/
noncomputable def rvInterExpectedShortfallRange {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) : ℝ :=
  interExpectedShortfallRange (P.map X) α

/-- Definitional equality for `ProbabilityTheory.rvInterExpectedShortfallRange`. -/
lemma rvInterExpectedShortfallRange_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) :
    rvInterExpectedShortfallRange P α = fun X ↦ interExpectedShortfallRange (P.map X) α := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.rvInterExpectedShortfallRange`. -/
@[simp, grind =] lemma rvInterExpectedShortfallRange_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    rvInterExpectedShortfallRange P α X = interExpectedShortfallRange (P.map X) α := by rfl

private lemma setIntegral_Ioo_0_1_indicator_Ioc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (f : ℝ → ℝ) :
    ∫ u in Set.Ioo (0 : ℝ) 1, (Set.Ioc a b).indicator f u = ∫ u in Set.Ioo a b, f u := by
  rw [← integral_Ioc_eq_integral_Ioo, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc ha hb), integral_Ioc_eq_integral_Ioo]

private lemma norm_ierWeight_le {α : ℝ} (hα : α < 1) (u : ℝ) :
    ‖ierWeight α u‖ ≤ (1 - α)⁻¹ := by
  have h1α : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hα).le
  rw [Real.norm_eq_abs, ierWeight_apply, abs_mul, abs_of_nonneg h1α]
  refine mul_le_of_le_one_right h1α ?_
  by_cases h1 : u ∈ Set.Ioc α 1 <;> by_cases h2 : u ∈ Set.Ioc (0 : ℝ) (1 - α) <;> simp [h1, h2]

/-- Representation of `interExpectedShortfallRange μ α` as `spectralRiskMeasure (ierWeight α) μ`
for `α ∈ [0, 1)` whenever `μ.quantile` is integrable on `(0, 1)`. -/
theorem interExpectedShortfallRange_eq_spectralRiskMeasure {μ : Measure ℝ} {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hq : IntegrableOn μ.quantile (Set.Ioo (0 : ℝ) 1)) :
    interExpectedShortfallRange μ α = spectralRiskMeasure (ierWeight α) μ := by
  have heq (u : ℝ) : ierWeight α u * μ.quantile u = (1 - α)⁻¹ *
      ((Set.Ioc α 1).indicator μ.quantile u -
        (Set.Ioc (0 : ℝ) (1 - α)).indicator μ.quantile u) := by
    by_cases hA : u ∈ Set.Ioc α 1 <;> by_cases hB : u ∈ Set.Ioc (0 : ℝ) (1 - α) <;>
      simp [ierWeight_apply, hA, hB]
  rw [spectralRiskMeasure_apply, interExpectedShortfallRange_apply]
  simp_rw [heq]
  rw [integral_const_mul, integral_sub (hq.indicator measurableSet_Ioc)
      (hq.indicator measurableSet_Ioc),
    setIntegral_Ioo_0_1_indicator_Ioc hα.1 le_rfl μ.quantile,
    setIntegral_Ioo_0_1_indicator_Ioc le_rfl (by linarith [hα.1]) μ.quantile]

/-- Monotonicity of `ierWeight α` on `(0, 1)` for every `α ≤ 1`. -/
theorem monotoneOn_ierWeight {α : ℝ} (hα : α ≤ 1) :
    MonotoneOn (ierWeight α) (Set.Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ ?_) (inv_nonneg.mpr (sub_nonneg.mpr hα))
  · by_cases h : u ∈ Set.Ioc α 1
    · have hv' : v ∈ Set.Ioc α 1 := ⟨h.1.trans_le huv, hv.2.le⟩; simp [h, hv']
    · by_cases hv' : v ∈ Set.Ioc α 1 <;> simp [h, hv']
  · by_cases hv' : v ∈ Set.Ioc (0 : ℝ) (1 - α)
    · have hu' : u ∈ Set.Ioc (0 : ℝ) (1 - α) := ⟨hu.1, huv.trans hv'.2⟩; simp [hu', hv']
    · by_cases hu' : u ∈ Set.Ioc (0 : ℝ) (1 - α) <;> simp [hu', hv']

/-- For `α ∈ [0, 1]`, the signed weight `ierWeight α` has zero integral on `(0, 1)`. -/
theorem setIntegral_ierWeight_Ioo {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∫ u in Set.Ioo (0 : ℝ) 1, ierWeight α u = 0 := by
  have hint : IntegrableOn (1 : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) :=
    integrableOn_const (C := (1 : ℝ)) (hs := by simp)
  simp_rw [ierWeight_apply]
  rw [integral_const_mul, integral_sub (hint.indicator measurableSet_Ioc)
      (hint.indicator measurableSet_Ioc),
    setIntegral_Ioo_0_1_indicator_Ioc hα.1 le_rfl (1 : ℝ → ℝ),
    setIntegral_Ioo_0_1_indicator_Ioc le_rfl (by linarith [hα.1]) (1 : ℝ → ℝ)]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioo_of_le hα.2, Real.volume_real_Ioo_of_le (sub_nonneg.mpr hα.2)]
  ring

/-- Squared $L^2((0, 1))$ norm of `ierWeight α` for `α ∈ [1 / 2, 1)`:
`∫ u in Set.Ioo (0 : ℝ) 1, ierWeight α u ^ 2 = 2 / (1 - α)`. -/
theorem integral_ierWeight_sq {α : ℝ} (hα : α ∈ Set.Ico (1 / 2 : ℝ) 1) :
    ∫ u in Set.Ioo (0 : ℝ) 1, ierWeight α u ^ 2 = 2 / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hdisj : Disjoint (Set.Ioc α 1) (Set.Ioc (0 : ℝ) (1 - α)) :=
    Set.disjoint_left.mpr fun u h1 h2 ↦ by linarith [h1.1, h2.2, hα.1]
  have heq : EqOn (fun u ↦ ierWeight α u ^ 2)
      (fun u ↦ (Set.Ioc α 1).indicator (fun _ ↦ (1 - α)⁻¹ ^ 2) u +
        (Set.Ioc (0 : ℝ) (1 - α)).indicator (fun _ ↦ (1 - α)⁻¹ ^ 2) u) (Set.Ioo (0 : ℝ) 1) := by
    intro u _
    by_cases h1 : u ∈ Set.Ioc α 1
    · simp [ierWeight_apply, h1, Set.disjoint_left.mp hdisj h1]
    · by_cases h2 : u ∈ Set.Ioc (0 : ℝ) (1 - α) <;> simp [ierWeight_apply, h1, h2]
  have hint : IntegrableOn (fun _ : ℝ ↦ (1 - α)⁻¹ ^ 2) (Set.Ioo (0 : ℝ) 1) :=
    integrableOn_const (hs := by simp)
  rw [setIntegral_congr_fun measurableSet_Ioo heq,
    integral_add (hint.indicator measurableSet_Ioc) (hint.indicator measurableSet_Ioc),
    setIntegral_Ioo_0_1_indicator_Ioc (by linarith [hα.1]) le_rfl (fun _ ↦ (1 - α)⁻¹ ^ 2),
    setIntegral_Ioo_0_1_indicator_Ioc le_rfl (by linarith [hα.1]) (fun _ ↦ (1 - α)⁻¹ ^ 2),
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    Real.volume_real_Ioo_of_le hα.2.le, Real.volume_real_Ioo_of_le h1α.le, sub_zero]
  field_simp [h1α.ne']; ring

private lemma integrableOn_ierWeight_mul_quantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {Z : Ω → ℝ} (hZ : Integrable Z P) :
    IntegrableOn (fun u ↦ ierWeight α u * (P.map Z).quantile u) (Set.Ioo (0 : ℝ) 1) :=
  integrableOn_mul_quantile_of_bdd (monotoneOn_ierWeight hα.2.le)
    (fun u _ ↦ norm_ierWeight_le hα.2 u) hZ

/-- Location invariance of `rvInterExpectedShortfallRange`: shifting `X` by a constant `c` leaves
`rvInterExpectedShortfallRange P α X` unchanged. -/
theorem rvInterExpectedShortfallRange_add_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {X : Ω → ℝ} (hX : Integrable X P) (c : ℝ) :
    rvInterExpectedShortfallRange P α (fun ω ↦ X ω + c) = rvInterExpectedShortfallRange P α X := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hXc : Integrable (fun ω ↦ X ω + c) P := hX.add (integrable_const c)
  have hmap : P.map (fun ω ↦ X ω + c) = (P.map X).map (· + c) :=
    (AEMeasurable.map_map_of_aemeasurable
      (continuous_id.add continuous_const).measurable.aemeasurable hX.aemeasurable).symm
  rw [rvInterExpectedShortfallRange_apply, rvInterExpectedShortfallRange_apply,
    interExpectedShortfallRange_eq_spectralRiskMeasure hα (integrableOn_quantile_of_integrable hXc),
    interExpectedShortfallRange_eq_spectralRiskMeasure hα (integrableOn_quantile_of_integrable hX),
    hmap, spectralRiskMeasure_apply, spectralRiskMeasure_apply]
  have hq (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
      ierWeight α u * ((P.map X).map (· + c)).quantile u =
        ierWeight α u * (P.map X).quantile u + c * ierWeight α u := by
    rw [Measure.quantile_map_of_monotone (fun _ _ h ↦ add_le_add_left h c)
      (continuous_id.add continuous_const) hu.1 hu.2]; ring
  have hint_w : IntegrableOn (ierWeight α) (Set.Ioo (0 : ℝ) 1) :=
    (integrableOn_const (C := (1 - α)⁻¹) (hs := by simp)).mono'
      (aemeasurable_restrict_of_monotoneOn (μ := volume) measurableSet_Ioo
        (monotoneOn_ierWeight hα.2.le)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u _ ↦ norm_ierWeight_le hα.2 u)
  rw [setIntegral_congr_fun measurableSet_Ioo hq,
    integral_add (integrableOn_ierWeight_mul_quantile hα hX) (hint_w.const_mul c),
    integral_const_mul, setIntegral_ierWeight_Ioo ⟨hα.1, hα.2.le⟩, mul_zero, add_zero]

/-- Positive homogeneity of `rvInterExpectedShortfallRange` for nonnegative scalars `0 ≤ c`. -/
theorem rvInterExpectedShortfallRange_const_mul_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (α : ℝ) {X : Ω → ℝ} (hX : AEMeasurable X P)
    {c : ℝ} (hc : 0 ≤ c) :
    rvInterExpectedShortfallRange P α (fun ω ↦ c * X ω) =
      c * rvInterExpectedShortfallRange P α X := by
  have _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hmap : P.map (fun ω ↦ c * X ω) = (P.map X).map (c * ·) :=
    (AEMeasurable.map_map_of_aemeasurable (continuous_const_mul c).measurable.aemeasurable
      hX).symm
  have hq_ae : ∀ᵐ u ∂volume,
      ((P.map X).map (c * ·)).quantile u = c * (P.map X).quantile u := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with u hu
    rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · rcases le_or_gt u 0 with hu0 | hu0
      · rw [Measure.quantile_of_nonpos _ hu0, Measure.quantile_of_nonpos _ hu0, mul_zero]
      · exact Measure.quantile_map_const_mul hc hu0 hu1
    · exact False.elim (hu (Set.mem_singleton 1))
    · rw [Measure.quantile_of_one_lt _ hu1, Measure.quantile_of_one_lt _ hu1, mul_zero]
  rw [rvInterExpectedShortfallRange_apply, rvInterExpectedShortfallRange_apply, hmap,
    interExpectedShortfallRange_apply, interExpectedShortfallRange_apply,
    integral_congr_ae (ae_restrict_of_ae hq_ae), integral_congr_ae (ae_restrict_of_ae hq_ae),
    integral_const_mul, integral_const_mul]; ring

/-- Subadditivity of `rvInterExpectedShortfallRange` on `L¹(P)` for `α ∈ [0, 1)`. -/
theorem rvInterExpectedShortfallRange_add_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    rvInterExpectedShortfallRange P α (X + Y) ≤
      rvInterExpectedShortfallRange P α X + rvInterExpectedShortfallRange P α Y := by
  rw [rvInterExpectedShortfallRange_apply, rvInterExpectedShortfallRange_apply,
    rvInterExpectedShortfallRange_apply,
    interExpectedShortfallRange_eq_spectralRiskMeasure hα
      (integrableOn_quantile_of_integrable (hX.add hY)),
    interExpectedShortfallRange_eq_spectralRiskMeasure hα (integrableOn_quantile_of_integrable hX),
    interExpectedShortfallRange_eq_spectralRiskMeasure hα (integrableOn_quantile_of_integrable hY)]
  exact spectralRiskMeasure_add_le_of_monotoneOn (monotoneOn_ierWeight hα.2.le) hX hY
    (integrableOn_ierWeight_mul_quantile hα hX) (integrableOn_ierWeight_mul_quantile hα hY)
    (integrableOn_ierWeight_mul_quantile hα (hX.add hY))

/-- Comonotonic additivity of `rvInterExpectedShortfallRange` on `L¹(P)` for `α ∈ [0, 1)`. -/
theorem rvInterExpectedShortfallRange_add_of_areComonotonic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) (hcom : AreComonotonic P X Y) :
    rvInterExpectedShortfallRange P α (X + Y) =
      rvInterExpectedShortfallRange P α X + rvInterExpectedShortfallRange P α Y := by
  rw [rvInterExpectedShortfallRange_apply, rvInterExpectedShortfallRange_apply,
    rvInterExpectedShortfallRange_apply,
    interExpectedShortfallRange_eq_spectralRiskMeasure hα
      (integrableOn_quantile_of_integrable (hX.add hY)),
    interExpectedShortfallRange_eq_spectralRiskMeasure hα (integrableOn_quantile_of_integrable hX),
    interExpectedShortfallRange_eq_spectralRiskMeasure hα (integrableOn_quantile_of_integrable hY)]
  exact spectralRiskMeasure_map_add_of_areComonotonic hX.aemeasurable hY.aemeasurable hcom
    (integrableOn_ierWeight_mul_quantile hα hX) (integrableOn_ierWeight_mul_quantile hα hY)

end InterExpectedShortfallRange

/-! ### Positive and negative sharpness witnesses -/

section Witnesses

private lemma volume_Ioo_restrict_Ioo_real {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).real (Set.Ioo a b) = b - a := by
  rw [Measure.real, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo ha hb), Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Positive witness: at `α = 3 / 4`, `ierWeight (3 / 4)` is genuinely signed (negative at `1 / 8`,
positive at `7 / 8`), monotone on `(0, 1)`, mean-zero on `(0, 1)`, and has squared $L^2((0, 1))$
integral equal to `8`. -/
theorem exists_signed_monotoneOn_ierWeight_witness :
    ∃ γ : ℝ → ℝ, MonotoneOn γ (Set.Ioo (0 : ℝ) 1) ∧
      (∫ u in Set.Ioo (0 : ℝ) 1, γ u) = 0 ∧ (∫ u in Set.Ioo (0 : ℝ) 1, γ u ^ 2) = 8 ∧
      γ (1 / 8) < 0 ∧ 0 < γ (7 / 8) := by
  refine ⟨ierWeight (3 / 4), monotoneOn_ierWeight (by norm_num),
    setIntegral_ierWeight_Ioo ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · rw [integral_ierWeight_sq (α := 3 / 4) ⟨by norm_num, by norm_num⟩]; norm_num
  · simp [ierWeight_apply]; norm_num
  · simp [ierWeight_apply]; norm_num

/-- Negative comonotonicity witness: on `(0, 1)` with Lebesgue measure, `1_{(1/2, 1)}` and
`1_{(0, 1/2]}` are not comonotonic. -/
theorem exists_not_areComonotonic_volume_Ioo :
    let P : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    ∃ X Y : ℝ → ℝ, Measurable X ∧ Measurable Y ∧ ¬ AreComonotonic P X Y := by
  intro P
  let X : ℝ → ℝ := fun u ↦ if 1 / 2 < u then 1 else 0
  let Y : ℝ → ℝ := fun u ↦ if u ≤ 1 / 2 then 1 else 0
  refine ⟨X, Y, Measurable.ite measurableSet_Ioi measurable_const measurable_const,
    Measurable.ite measurableSet_Iic measurable_const measurable_const, fun hcom ↦ ?_⟩
  let A : Set ℝ := Set.Ioo (0 : ℝ) (1 / 2); let B : Set ℝ := Set.Ioo (1 / 2 : ℝ) 1
  have hprod_pos : 0 < (P.prod P) (A ×ˢ B) := by
    have hvol (s : Set ℝ) (hs : P.real s = 1 / 2) : P s = ENNReal.ofReal (1 / 2) := by
      rw [← hs, Measure.real, ENNReal.ofReal_toReal (measure_ne_top P s)]
    rw [Measure.prod_prod,
      hvol A ((volume_Ioo_restrict_Ioo_real (a := 0) (b := 1 / 2)
        le_rfl (by norm_num) (by norm_num)).trans (by norm_num)),
      hvol B ((volume_Ioo_restrict_Ioo_real (a := 1 / 2) (b := 1)
        (by norm_num) (by norm_num) le_rfl).trans (by norm_num))]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hnull : (P.prod P) (A ×ˢ B) = 0 := by
    refine measure_mono_null (fun p ⟨hpA, hpB⟩ ↦ ?_) (ae_iff.mp hcom)
    change ¬ (0 ≤ (X p.1 - X p.2) * (Y p.1 - Y p.2))
    have hx1 : X p.1 = 0 := ite_eq_right_iff.mpr fun h ↦ by linarith [hpA.2]
    have hx2 : X p.2 = 1 := ite_eq_left_iff.mpr fun h ↦ (h hpB.1).elim
    have hy1 : Y p.1 = 1 := ite_eq_left_iff.mpr fun h ↦ by linarith [hpA.2]
    have hy2 : Y p.2 = 0 := ite_eq_right_iff.mpr fun h ↦ by linarith [hpB.1]
    rw [hx1, hx2, hy1, hy2]; norm_num
  exact hprod_pos.ne' hnull

/-- Negative sharpness witness for monotonicity: on `(0, 1)` with Lebesgue measure, the
non-monotone normalized nonnegative spectrum `γ u = if u ≤ 1 / 2 then 2 else 0` fails
subadditivity on `X = 1_{(1/2, 1)}` and `Y = 1_{(0, 1/2]}`. -/
theorem exists_not_subadditive_spectralRiskMeasure_of_not_monotone :
    let P : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    ∃ γ X Y : ℝ → ℝ, (∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ γ u) ∧
      (∫ u in Set.Ioo (0 : ℝ) 1, γ u) = 1 ∧ Integrable X P ∧ Integrable Y P ∧
      spectralRiskMeasure γ (P.map X) + spectralRiskMeasure γ (P.map Y) <
        spectralRiskMeasure γ (P.map (X + Y)) := by
  intro P
  let γ : ℝ → ℝ := fun u ↦ if u ≤ 1 / 2 then 2 else 0
  let X : ℝ → ℝ := fun u ↦ if 1 / 2 < u then 1 else 0
  let Y : ℝ → ℝ := fun u ↦ if u ≤ 1 / 2 then 1 else 0
  have hXm : Measurable X := Measurable.ite measurableSet_Ioi measurable_const measurable_const
  have hYm : Measurable Y := Measurable.ite measurableSet_Iic measurable_const measurable_const
  have _ : IsProbabilityMeasure P := ⟨by simp [P]⟩
  have hγ_int : ∫ u in Set.Ioo (0 : ℝ) 1, γ u = 1 := by
    have heq : EqOn γ ((Set.Iic (1 / 2 : ℝ)).indicator (fun _ ↦ 2)) (Set.Ioo (0 : ℝ) 1) :=
      fun u _ ↦ by dsimp [γ]; rw [Set.indicator_apply]; split_ifs <;> first | rfl | contradiction
    have _ : IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
      integrableOn_const (hs := by simp)
    rw [setIntegral_congr_fun measurableSet_Ioo heq, ← integral_Ioc_eq_integral_Ioo,
      setIntegral_indicator measurableSet_Iic,
      Set.Ioc_inter_Iic, min_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1),
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]; norm_num
  have hq_zero (Z : ℝ → ℝ) (hZm : Measurable Z) (hZnn : ∀ v, 0 ≤ Z v)
      (hZhalf : (1 / 2 : ℝ) ≤ P.real (Z ⁻¹' Set.Iic 0)) :
      ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ), (P.map Z).quantile u = 0 := fun u hu ↦ by
    have _ : IsProbabilityMeasure (P.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).mpr ‹_›
    have hlt1 : u < 1 := hu.2.trans (by norm_num)
    refine le_antisymm ((Measure.quantile_le_iff _ hu.1 hlt1).mpr ?_)
      (le_of_not_gt fun hlt ↦ ?_)
    · rw [Measure.cdf_map P Z hZm.aemeasurable 0]; exact hu.2.le.trans hZhalf
    · have hcdf := Measure.le_cdf_quantile (P.map Z) hlt1
      have hemp : Z ⁻¹' Set.Iic ((P.map Z).quantile u) = ∅ := by
        ext v; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        exact hlt.trans_le (hZnn v)
      rw [Measure.cdf_map P Z hZm.aemeasurable, hemp, measureReal_empty] at hcdf
      exact hu.1.not_ge hcdf
  have hsrm_zero (Z : ℝ → ℝ) (hZm : Measurable Z) (hZnn : ∀ v, 0 ≤ Z v)
      (hZhalf : (1 / 2 : ℝ) ≤ P.real (Z ⁻¹' Set.Iic 0)) :
      spectralRiskMeasure γ (P.map Z) = 0 := by
    rw [spectralRiskMeasure_apply]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (1 / 2 : ℝ)))] with u hu hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hq_zero Z hZm hZnn hZhalf u ⟨hu.1, hlt⟩, mul_zero]; rfl
    · dsimp [γ]; rw [ite_eq_right_iff.mpr (fun hle ↦ (hgt.not_ge hle).elim), zero_mul]
  have hXhalf : (1 / 2 : ℝ) ≤ P.real (X ⁻¹' Set.Iic 0) :=
    ((volume_Ioo_restrict_Ioo_real (a := 0) (b := 1 / 2)
      le_rfl (by norm_num) (by norm_num)).trans (by norm_num)).symm.trans_le
      (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun v hv ↦ by
        simp only [Set.mem_preimage, Set.mem_Iic, X]
        rw [ite_eq_right_iff.mpr fun h ↦ by linarith [hv.2]]))
  have hYhalf : (1 / 2 : ℝ) ≤ P.real (Y ⁻¹' Set.Iic 0) :=
    ((volume_Ioo_restrict_Ioo_real (a := 1 / 2) (b := 1)
      (by norm_num) (by norm_num) le_rfl).trans (by norm_num)).symm.trans_le
      (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun v hv ↦ by
        simp only [Set.mem_preimage, Set.mem_Iic, Y]
        rw [ite_eq_right_iff.mpr fun h ↦ by linarith [hv.1]]))
  have hXY_map : P.map (X + Y) = Measure.dirac 1 := by
    rw [show X + Y = fun _ ↦ 1 from funext fun u ↦ by dsimp [X, Y]; split_ifs <;> linarith,
      Measure.map_const, measure_univ, one_smul]
  have hsrm_XY : spectralRiskMeasure γ (P.map (X + Y)) = 1 := by
    rw [hXY_map, spectralRiskMeasure_apply, setIntegral_congr_fun measurableSet_Ioo
      (fun u hu ↦ by rw [Measure.quantile_dirac 1 hu.1 hu.2.le, mul_one]), hγ_int]
  refine ⟨γ, X, Y, fun u _ ↦ by dsimp [γ]; split_ifs <;> norm_num, hγ_int,
    .of_bound hXm.aestronglyMeasurable 1 (ae_of_all P fun u ↦ by dsimp [X]; split_ifs <;> norm_num),
    .of_bound hYm.aestronglyMeasurable 1 (ae_of_all P fun u ↦ by dsimp [Y]; split_ifs <;> norm_num),
    ?_⟩
  rw [hsrm_zero X hXm (fun v ↦ by dsimp [X]; split_ifs <;> norm_num) hXhalf,
    hsrm_zero Y hYm (fun v ↦ by dsimp [Y]; split_ifs <;> norm_num) hYhalf, hsrm_XY]
  norm_num

end Witnesses

end ProbabilityTheory
