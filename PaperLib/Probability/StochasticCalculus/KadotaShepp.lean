module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.StochasticCalculus.Girsanov
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

import PaperLib.Probability.FunctionalLimit.PathConvergence
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import PaperLib.Probability.StochasticIntegration.Elementary
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Probability.Process.AccumulatedEnergy

/-!
# The Kadota–Shepp Theorem on Path-Space Absolute Continuity of Itô Processes

This module formalizes canonical continuous path-space laws on `C(Set.Icc (0 : ℝ≥0) T, ℝ)` and the
theorem of Kadota and Shepp on absolute continuity of Itô processes with respect to Wiener measure
over a finite horizon `T : ℝ≥0`:

1. **Canonical continuous path map and path law** (`ProbabilityTheory.continuousPathMap`,
   `ProbabilityTheory.continuousPathLaw`,
   `ProbabilityTheory.continuousPathLaw_eq_of_isBrownianReal`,
   `ProbabilityTheory.continuousMapIccOneToUnitInterval`,
   `ProbabilityTheory.map_continuousPathLaw_one_eq_stdWienerMeasure`): pushes almost surely
   continuous processes on `[0, T]` forward to Borel probability measures on
   `C(Set.Icc (0 : ℝ≥0) T, ℝ)` and proves uniqueness of the Wiener path law and compatibility with
   `stdWienerMeasure` on `C(unitInterval, ℝ)`.
2. **Progressive-to-predictable modification**
   (`ProbabilityTheory.exists_locallyBrownianIntegrable_of_isProgressive`): constructs for any
   `ℱ`-progressive process `ξ` with almost surely square-integrable paths on `(0, T]` a locally
   Brownian-integrable predictable process agreeing `(dt × dP)`-almost everywhere with `ξ` on
   `(0, T]` and preserving cumulative time integrals on `[0, T]`.
3. **Girsanov stochastic integral transformation and Kadota–Shepp theorem**
   (`TauCeti.Probability.IsFilteredPreBrownianReal.localItoIntegral_girsanovDrift`,
   `TauCeti.Probability.IsFilteredPreBrownianReal.stochasticExp_neg_girsanovDrift_ae_eq_inv`,
   `ProbabilityTheory.kadota_shepp_absolutelyContinuous`): proves the semimartingale drift formula
   for local Itô integrals and reciprocal Doléans–Dade density identity under Girsanov measure
   changes, and deduces by localization that `X_t = W_t + ∫_0^t ξ_s ds` satisfies
   `continuousPathLaw P T X ≪ continuousPathLaw P T W` when `∫_0^T ξ_s^2 ds < ∞` a.s.
4. **Non-vacuity and sharpness** (`ProbabilityTheory.exists_kadota_shepp_wiener_witness`,
   `ProbabilityTheory.exists_singular_drift_not_absolutelyContinuous`): exhibits a concrete
   Wiener-space realization with distinct path laws and proves sharpness of `∫_0^T ξ_s^2 ds < ∞`
   via the deterministic `L¹(0, T) \ L²(0, T)` drift `ξ_s = (1 / 4) s^{-3/4}`.

All results are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.continuousPathMap`, `ProbabilityTheory.continuousPathLaw`
* `ProbabilityTheory.continuousPathLaw_eq_of_isBrownianReal`
* `ProbabilityTheory.continuousMapIccOneToUnitInterval`
* `ProbabilityTheory.map_continuousPathLaw_one_eq_stdWienerMeasure`
* `ProbabilityTheory.exists_locallyBrownianIntegrable_of_isProgressive`
* `TauCeti.Probability.IsFilteredPreBrownianReal.localItoIntegral_girsanovDrift`
* `TauCeti.Probability.IsFilteredPreBrownianReal.stochasticExp_neg_girsanovDrift_ae_eq_inv`
* `ProbabilityTheory.kadota_shepp_absolutelyContinuous`
* `ProbabilityTheory.exists_kadota_shepp_wiener_witness`
* `ProbabilityTheory.exists_singular_drift_not_absolutelyContinuous`
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Section 1: Canonical continuous path map, path law, and Wiener uniqueness -/

namespace ProbabilityTheory

section ContinuousPathMap

variable {Ω : Type*}

/-- Canonical continuous-path realization of a process `X : ℝ≥0 → Ω → ℝ` on `Set.Icc (0 : ℝ≥0) T`,
defaulting to the zero path when `t ↦ X t ω` fails to be continuous on `Set.Icc (0 : ℝ≥0) T`. -/
noncomputable def continuousPathMap (T : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    C(Set.Icc (0 : ℝ≥0) T, ℝ) :=
  ContinuousMap.mkD (fun t : Set.Icc (0 : ℝ≥0) T ↦ X t.1 ω) 0

/-- Definitional unfolding lemma for `ProbabilityTheory.continuousPathMap`. -/
theorem continuousPathMap_def (T : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) :
    continuousPathMap T X =
      fun ω ↦ ContinuousMap.mkD (fun t : Set.Icc (0 : ℝ≥0) T ↦ X t.1 ω) 0 := by rfl

@[simp, grind =]
theorem continuousPathMap_apply_of_continuousOn {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) (t : Set.Icc (0 : ℝ≥0) T) :
    continuousPathMap T X ω t = X t.1 ω := by
  have hsub : Continuous (fun u : Set.Icc (0 : ℝ≥0) T ↦ X u.1 ω) :=
    hc.comp_continuous continuous_subtype_val fun u ↦ u.2
  simp [continuousPathMap, ContinuousMap.mkD_of_continuous hsub]

end ContinuousPathMap

section ContinuousPathLaw

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Canonical path-space law on `C(Set.Icc (0 : ℝ≥0) T, ℝ)` induced by pushing `P` forward along
`continuousPathMap T X`. -/
noncomputable def continuousPathLaw (P : Measure Ω) (T : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) :
    Measure C(Set.Icc (0 : ℝ≥0) T, ℝ) :=
  P.map (continuousPathMap T X)

/-- Definitional unfolding lemma for `ProbabilityTheory.continuousPathLaw`. -/
theorem continuousPathLaw_def (P : Measure Ω) (T : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) :
    continuousPathLaw P T X = P.map (continuousPathMap T X) := by rfl

/-- Almost-everywhere Borel measurability of `continuousPathMap T X` whenever `X t` is
`P`-almost everywhere measurable for each `t ∈ Set.Icc 0 T` and `X` has `P`-almost surely
continuous paths on `Set.Icc 0 T`. -/
theorem aemeasurable_continuousPathMap {P : Measure Ω} {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t ∈ Set.Icc 0 T, AEMeasurable (X t) P)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) :
    AEMeasurable (continuousPathMap T X) P := by
  rw [ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ]
  intro t _
  refine (hm t.1 t.2).congr ?_
  filter_upwards [hc] with ω hω
  exact (continuousPathMap_apply_of_continuousOn hω t).symm

/-- Pathwise `P`-almost-sure equality on `Set.Icc 0 T` implies equality of `continuousPathLaw`. -/
theorem continuousPathLaw_congr {P : Measure Ω} {T : ℝ≥0} {X Y : ℝ≥0 → Ω → ℝ}
    (hXY : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, X t ω = Y t ω) :
    continuousPathLaw P T X = continuousPathLaw P T Y := by
  refine Measure.map_congr ?_
  filter_upwards [hXY] with ω hω
  have hfun : (fun t : Set.Icc (0 : ℝ≥0) T ↦ X t.1 ω) = fun t ↦ Y t.1 ω := by
    ext t; exact hω t.1 t.2
  simp [continuousPathMap, hfun]

/-- `continuousPathLaw P T X` is a probability measure whenever `P` is a probability measure and
`continuousPathMap T X` is `P`-almost everywhere measurable. -/
theorem isProbabilityMeasure_continuousPathLaw {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t ∈ Set.Icc 0 T, AEMeasurable (X t) P)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) :
    IsProbabilityMeasure (continuousPathLaw P T X) :=
  ⟨by
    rw [continuousPathLaw_def,
      Measure.map_apply_of_aemeasurable (aemeasurable_continuousPathMap hm hc) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Pushforward composition rule for `continuousPathLaw`. -/
theorem map_continuousPathLaw {β : Type*} [MeasurableSpace β] {P : Measure Ω} {T : ℝ≥0}
    {X : ℝ≥0 → Ω → ℝ} (hm : ∀ t ∈ Set.Icc 0 T, AEMeasurable (X t) P)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T))
    {Φ : C(Set.Icc (0 : ℝ≥0) T, ℝ) → β} (hΦ : Measurable Φ) :
    (continuousPathLaw P T X).map Φ = P.map (Φ ∘ continuousPathMap T X) :=
  AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (aemeasurable_continuousPathMap hm hc)

private lemma map_evalFinset_continuousPathLaw_isBrownianReal {P₀ : Measure Ω}
    {B₀ : ℝ≥0 → Ω → ℝ} (hB₀ : IsBrownianReal B₀ P₀) (T : ℝ≥0)
    (J : Finset (Set.Icc (0 : ℝ≥0) T)) :
    let I : Finset ℝ≥0 := J.map ⟨Subtype.val, Subtype.val_injective⟩
    (continuousPathLaw P₀ T B₀).map (ContinuousMap.evalFinset J) =
      (BrownianReal.projectiveFamily I).map
        (fun (y : I → ℝ) (j : J) ↦ y ⟨j.1.1, Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩⟩) := by
  intro I
  let ψ : (I → ℝ) → (J → ℝ) := fun y j ↦ y ⟨j.1.1, Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩⟩
  have hψ : Measurable ψ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hae₀ : AEMeasurable (continuousPathMap T B₀) P₀ :=
    aemeasurable_continuousPathMap
      (fun t _ ↦ (hB₀.toIsPreBrownianReal.hasLaw_eval t).aemeasurable)
      (hB₀.cont.mono fun _ h ↦ h.continuousOn)
  rw [continuousPathLaw_def, AEMeasurable.map_map_of_aemeasurable
    (ContinuousMap.measurable_evalFinset J).aemeasurable hae₀]
  have hcongr : (ContinuousMap.evalFinset J ∘ continuousPathMap T B₀) =ᵐ[P₀]
      (ψ ∘ fun ω ↦ I.restrict (fun x ↦ B₀ x ω)) := by
    filter_upwards [hB₀.cont] with ω hω
    ext j; simp [ContinuousMap.evalFinset_apply, ψ, Finset.restrict_def,
      continuousPathMap_apply_of_continuousOn hω.continuousOn]
  rw [Measure.map_congr hcongr,
    ← AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable (hB₀.hasLaw I).aemeasurable,
    (hB₀.hasLaw I).map_eq]

/-- **Uniqueness of Wiener path law on `C(Set.Icc (0 : ℝ≥0) T, ℝ)`**: any two continuous real
Brownian motions on (possibly distinct) probability spaces induce the exact same Borel path law on
`C(Set.Icc (0 : ℝ≥0) T, ℝ)` for every horizon `T : ℝ≥0`. -/
theorem continuousPathLaw_eq_of_isBrownianReal {P₁ : Measure Ω} {P₂ : Measure Ω'}
    {B₁ : ℝ≥0 → Ω → ℝ} {B₂ : ℝ≥0 → Ω' → ℝ}
    (hB₁ : IsBrownianReal B₁ P₁) (hB₂ : IsBrownianReal B₂ P₂) (T : ℝ≥0) :
    continuousPathLaw P₁ T B₁ = continuousPathLaw P₂ T B₂ := by
  have : IsProbabilityMeasure P₁ := (hB₁.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have : IsProbabilityMeasure (continuousPathLaw P₁ T B₁) :=
    isProbabilityMeasure_continuousPathLaw
      (fun t _ ↦ (hB₁.toIsPreBrownianReal.hasLaw_eval t).aemeasurable)
      (hB₁.cont.mono fun _ h ↦ h.continuousOn)
  rw [Measure.eq_iff_forall_finset_map_evalFinset_eq]
  exact fun J ↦ (map_evalFinset_continuousPathLaw_isBrownianReal hB₁ T J).trans
    (map_evalFinset_continuousPathLaw_isBrownianReal hB₂ T J).symm

/-- Canonical restriction map `C(Set.Icc (0 : ℝ≥0) 1, ℝ) → C(unitInterval, ℝ)` identifying the
nonnegative real unit interval `Set.Icc (0 : ℝ≥0) 1` with `unitInterval = Set.Icc (0 : ℝ) 1`. -/
def continuousMapIccOneToUnitInterval (γ : C(Set.Icc (0 : ℝ≥0) 1, ℝ)) : C(unitInterval, ℝ) :=
  γ.comp ⟨fun t : unitInterval ↦
    ⟨⟨t.1, t.2.1⟩, ⟨bot_le, NNReal.coe_le_coe.mp (show (t.1 : ℝ) ≤ (1 : ℝ≥0) from t.2.2)⟩⟩,
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _⟩

/-- Definitional unfolding lemma for `ProbabilityTheory.continuousMapIccOneToUnitInterval`. -/
theorem continuousMapIccOneToUnitInterval_def (γ : C(Set.Icc (0 : ℝ≥0) 1, ℝ)) :
    continuousMapIccOneToUnitInterval γ =
      γ.comp ⟨fun t : unitInterval ↦
        ⟨⟨t.1, t.2.1⟩, ⟨bot_le, NNReal.coe_le_coe.mp (show (t.1 : ℝ) ≤ (1 : ℝ≥0) from t.2.2)⟩⟩,
        Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _⟩ := by rfl

@[simp, grind =]
theorem continuousMapIccOneToUnitInterval_apply (γ : C(Set.Icc (0 : ℝ≥0) 1, ℝ))
    (t : unitInterval) :
    continuousMapIccOneToUnitInterval γ t =
      γ ⟨⟨t.1, t.2.1⟩, ⟨bot_le, NNReal.coe_le_coe.mp (show (t.1 : ℝ) ≤ (1 : ℝ≥0) from t.2.2)⟩⟩ :=
  by rfl

/-- Pushing `continuousPathLaw P 1 B` forward along `continuousMapIccOneToUnitInterval` recovers
the canonical standard Wiener measure `stdWienerMeasure` on `C(unitInterval, ℝ)`. -/
theorem map_continuousPathLaw_one_eq_stdWienerMeasure {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) :
    (continuousPathLaw P 1 B).map continuousMapIccOneToUnitInterval =
      (stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
  have hmeas : Measurable continuousMapIccOneToUnitInterval :=
    ContinuousMap.measurable_iff_eval.mpr fun _ ↦ ContinuousMap.measurable_eval _
  rw [continuousPathLaw_eq_of_isBrownianReal hB isBrownianReal_gluedWienerProcess 1,
    map_continuousPathLaw
      (fun t _ ↦ (measurable_gluedWienerProcess t).aemeasurable)
      (.of_forall fun ω ↦ (continuous_gluedWienerProcess ω).continuousOn) hmeas]
  have heq : (continuousMapIccOneToUnitInterval ∘ continuousPathMap 1 gluedWienerProcess) =
      unitIntervalRestrict gluedWienerProcess continuous_gluedWienerProcess := by
    ext ω t
    rw [Function.comp_apply, continuousMapIccOneToUnitInterval_apply,
      continuousPathMap_apply_of_continuousOn (continuous_gluedWienerProcess ω).continuousOn,
      unitIntervalRestrict_apply]
  rw [heq]
  exact (hasLaw_unitIntervalRestrict_stdWienerMeasure isPreBrownianReal_gluedWienerProcess
    continuous_gluedWienerProcess).map_eq

end ContinuousPathLaw

end ProbabilityTheory

/-! ### Section 2: Progressive-to-predictable `(dt × dP)`-a.e. modification -/

section PredictableModificationHelpers

/-- Measurable Cauchy-limit selector in a metric space with zero default: returns
`limUnder atTop u` when `u` is Cauchy, and `0` otherwise. -/
private noncomputable def cauchyLim {E : Type*} [MetricSpace E] [Zero E] (u : ℕ → E) : E := by
  classical exact if CauchySeq u then limUnder atTop u else 0

private lemma cauchyLim_of_tendsto {E : Type*} [MetricSpace E] [Zero E]
    {u : ℕ → E} {y : E} (h : Tendsto u atTop (𝓝 y)) :
    cauchyLim u = y := by
  classical
  rw [cauchyLim, ite_eq_left_iff.mpr fun hc ↦ absurd h.cauchySeq hc]
  exact h.limUnder_eq

private lemma measurable_cauchyLim {α E : Type*} [MeasurableSpace α] [MetricSpace E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [Zero E]
    {f : ℕ → α → E} (hf : ∀ k, Measurable (f k)) :
    Measurable (fun x ↦ cauchyLim (fun k ↦ f k x)) := by
  have hC_eq : {x : α | CauchySeq (fun k ↦ f k x)} =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ (i : ℕ) (_ : N ≤ i) (j : ℕ) (_ : N ≤ j),
        {x : α | dist (f i x) (f j x) < ((m : ℝ) + 1)⁻¹} := by
    ext x
    simp only [Set.mem_ofPred_eq, Metric.cauchySeq_iff, mem_iInter, mem_iUnion]
    refine ⟨fun h m ↦ h (((m : ℝ) + 1)⁻¹) (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_gt ε⁻¹
    have hlt : ((m : ℝ) + 1)⁻¹ < ε := by rw [inv_lt_comm₀ (by positivity) hε]; linarith
    obtain ⟨N, hN⟩ := h m
    exact ⟨N, fun i hi j hj ↦ (hN i hi j hj).trans hlt⟩
  have hC_meas : MeasurableSet {x : α | CauchySeq (fun k ↦ f k x)} := by
    rw [hC_eq]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_lt ((hf i).dist (hf j)) measurable_const
  classical
  let g : ℕ → α → E := fun k x ↦ if CauchySeq (fun n ↦ f n x) then f k x else 0
  have hg_meas (k : ℕ) : Measurable (g k) := Measurable.ite hC_meas (hf k) measurable_const
  refine measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
  by_cases hc : CauchySeq (fun n ↦ f n x)
  · obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
    simp only [g, cauchyLim, hc, ↓reduceIte, hy.limUnder_eq]; exact hy
  · simp [g, cauchyLim, hc]

/-- Clamped finite-horizon truncation of `ξ` to `[-m, m]` on `Set.Ioc 0 T`. -/
private noncomputable def clampIoc {Ω : Type*} (T : ℝ≥0) (m : ℕ) (ξ : ℝ≥0 → Ω → ℝ)
    (s : ℝ≥0) (ω : Ω) : ℝ :=
  if s ∈ Set.Ioc 0 T then max (-(m : ℝ)) (min (m : ℝ) (ξ s ω)) else 0

private lemma abs_clampIoc_le {Ω : Type*} (T : ℝ≥0) (m : ℕ) (ξ : ℝ≥0 → Ω → ℝ)
    (s : ℝ≥0) (ω : Ω) : |clampIoc T m ξ s ω| ≤ (m : ℝ) := by
  dsimp only [clampIoc]
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  split_ifs
  · exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · simp

private lemma isProgressive_clampIoc {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {ξ : ℝ≥0 → Ω → ℝ} (hξ : IsProgressive ℱ ξ) (T : ℝ≥0) (m : ℕ) :
    IsProgressive ℱ (clampIoc T m ξ) := by
  intro t
  let _ : MeasurableSpace Ω := ℱ t
  have hmem : MeasurableSet {p : Set.Iic t × Ω | p.1.1 ∈ Set.Ioc 0 T} :=
    (measurable_subtype_coe.comp measurable_fst) measurableSet_Ioc
  exact Measurable.ite hmem (measurable_const.sup (measurable_const.inf (hξ t))) measurable_const

/-- Steklov left-average of `clampIoc T m ξ` over `(t - (k + 1)⁻¹, t]`. -/
private noncomputable def steklovClamp {Ω : Type*} (T : ℝ≥0) (m k : ℕ) (ξ : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ((k : ℝ) + 1) * ∫ s in Set.Ioc (t - ((k : ℝ≥0) + 1)⁻¹) t, clampIoc T m ξ s ω ∂nnvolume

private lemma isStronglyPredictable_steklovClamp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {ξ : ℝ≥0 → Ω → ℝ} (hξ : IsProgressive ℱ ξ) (T : ℝ≥0) (m k : ℕ) :
    IsStronglyPredictable ℱ (steklovClamp T m k ξ) := by
  have hprog := isProgressive_clampIoc hξ T m
  have hadp : StronglyAdapted ℱ (steklovClamp T m k ξ) := by
    intro t
    let _ : MeasurableSpace Ω := ℱ t
    let S : Set ℝ≥0 := Set.Ioc (t - ((k : ℝ≥0) + 1)⁻¹) t
    let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ clampIoc T m ξ (min s t) ω
    have hg : Measurable[(_ : MeasurableSpace ℝ≥0).prod (ℱ t)] (Function.uncurry G) :=
      (hprog t).comp (((measurable_fst.min measurable_const).subtype_mk
        (h := fun p : ℝ≥0 × Ω ↦ min_le_right p.1 t)).prodMk measurable_snd)
    have hsm := hg.stronglyMeasurable.integral_prod_left (μ := nnvolume.restrict S)
    have heq : steklovClamp T m k ξ t =
        fun ω ↦ ((k : ℝ) + 1) * ∫ s in S, G s ω ∂nnvolume := by
      ext ω; dsimp only [steklovClamp, G]; congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [min_eq_left hs.2]
    rw [heq]; exact hsm.const_mul _
  refine hadp.isStronglyPredictable_of_continuous fun ω ↦ ?_
  have hf_meas : Measurable (fun s : ℝ≥0 ↦ clampIoc T m ξ s ω) := by
    have h1 : Measurable (fun s : Set.Iic T ↦ clampIoc T m ξ s.1 ω) := by
      let _ : MeasurableSpace Ω := ℱ T
      exact (hprog T).comp (measurable_id.prodMk measurable_const)
    have heq : (fun s : ℝ≥0 ↦ clampIoc T m ξ s ω) =
        fun s : ℝ≥0 ↦ if s ≤ T then clampIoc T m ξ (min s T) ω else 0 := by
      ext s; by_cases hs : s ≤ T
      · simp [hs]
      · simp [hs, clampIoc, show s ∉ Set.Ioc 0 T from fun h ↦ hs h.2]
    rw [heq]
    exact Measurable.ite measurableSet_Iic
      (h1.comp ((measurable_id.min measurable_const).subtype_mk (h := fun s ↦ min_le_right s T)))
      measurable_const
  have hint (S : ℝ≥0) : IntegrableOn (fun s ↦ clampIoc T m ξ s ω) (Set.Ioc 0 S) nnvolume := by
    have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 S)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    exact Integrable.of_bound hf_meas.aestronglyMeasurable (m : ℝ)
      (.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using abs_clampIoc_le T m ξ s ω)
  have hF_cont := continuous_integral_Ioc_of_forall_integrable hint
  have hrew (t : ℝ≥0) : steklovClamp T m k ξ t ω =
      ((k : ℝ) + 1) * ((∫ s in Set.Ioc 0 t, clampIoc T m ξ s ω ∂nnvolume) -
        ∫ s in Set.Ioc 0 (t - ((k : ℝ≥0) + 1)⁻¹), clampIoc T m ξ s ω ∂nnvolume) := by
    dsimp only [steklovClamp]; congr 1
    have hle : t - ((k : ℝ≥0) + 1)⁻¹ ≤ t := tsub_le_self
    have huni : Set.Ioc 0 (t - ((k : ℝ≥0) + 1)⁻¹) ∪ Set.Ioc (t - ((k : ℝ≥0) + 1)⁻¹) t =
        Set.Ioc 0 t := Set.Ioc_union_Ioc_eq_Ioc bot_le hle
    have hdisj : Disjoint (Set.Ioc 0 (t - ((k : ℝ≥0) + 1)⁻¹))
        (Set.Ioc (t - ((k : ℝ≥0) + 1)⁻¹) t) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
    rw [← huni, setIntegral_union hdisj measurableSet_Ioc (hint _)
      ((hint t).mono_set (Set.Ioc_subset_Ioc_left bot_le))]; ring
  simp_rw [hrew]
  exact continuous_const.mul (hF_cont.sub (hF_cont.comp (continuous_id.sub continuous_const)))

/-- Measure-free canonical predictable modification of `ξ` on `Set.Ioc 0 T`: iterated Cauchy limit
of Steklov averages of clamped truncations `clampIoc T m ξ`. -/
private noncomputable def predictableMod {Ω : Type*} (T : ℝ≥0) (ξ : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t ∈ Set.Ioc 0 T then cauchyLim (fun m ↦ cauchyLim (fun k ↦ steklovClamp T m k ξ t ω)) else 0

private lemma isStronglyPredictable_predictableMod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {ξ : ℝ≥0 → Ω → ℝ} (hξ : IsProgressive ℱ ξ) (T : ℝ≥0) :
    IsStronglyPredictable ℱ (predictableMod T ξ) := by
  change StronglyMeasurable[ℱ.predictable] (Function.uncurry (predictableMod T ξ))
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  refine Measurable.stronglyMeasurable (Measurable.ite
    (ℱ.measurable_fst_predictable measurableSet_Ioc) ?_ measurable_const)
  exact measurable_cauchyLim fun m ↦ measurable_cauchyLim fun k ↦
    (isStronglyPredictable_steklovClamp hξ T m k).measurable

private lemma predictableMod_ae_eq_of_measurable {Ω : Type*} {T : ℝ≥0} {ξ : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hmeas : Measurable (fun s : Set.Iic T ↦ ξ s.1 ω)) :
    ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 T)), predictableMod T ξ s ω = ξ s ω := by
  have hm_clamp (m : ℕ) : Measurable (fun s : ℝ≥0 ↦ clampIoc T m ξ s ω) := by
    have heq : (fun s : ℝ≥0 ↦ clampIoc T m ξ s ω) =
        fun s : ℝ≥0 ↦ if s ∈ Set.Ioc 0 T then
          max (-(m : ℝ)) (min (m : ℝ) (ξ (min s T) ω)) else 0 := by
      ext s; by_cases hs : s ∈ Set.Ioc 0 T
      · simp [clampIoc, hs, min_eq_left hs.2]
      · simp [clampIoc, hs]
    rw [heq]; refine Measurable.ite measurableSet_Ioc ?_ measurable_const
    exact measurable_const.sup (measurable_const.inf
      (hmeas.comp ((measurable_id.min measurable_const).subtype_mk
        (h := fun s ↦ min_le_right s T))))
  have hae_m (m : ℕ) : ∀ᵐ s ∂nnvolume,
      s ∈ Set.Ioc 0 T → cauchyLim (fun k ↦ steklovClamp T m k ξ s ω) = clampIoc T m ξ s ω := by
    let g : ℝ → ℝ := fun r ↦ if 0 ≤ r then clampIoc T m ξ r.toNNReal ω else 0
    have hg_meas : Measurable g :=
      Measurable.ite measurableSet_Ici
        ((hm_clamp m).comp continuous_real_toNNReal.measurable) measurable_const
    have hg_int : Integrable g volume := by
      have hsupp : g = (Set.Icc 0 (T : ℝ)).indicator g := by
        ext r
        by_cases hr : r ∈ Set.Icc (0 : ℝ) (T : ℝ)
        · simp [hr]
        · rw [Set.indicator_of_notMem hr]
          by_cases h0 : 0 ≤ r
          · have hgt : (T : ℝ) < r := lt_of_not_ge fun hle ↦ hr ⟨h0, hle⟩
            have hnot : r.toNNReal ∉ Set.Ioc 0 T := fun h ↦
              hgt.not_ge ((Real.coe_toNNReal r h0).symm.trans_le (NNReal.coe_le_coe.mpr h.2))
            dsimp only [g, clampIoc]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h,
              ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
          · dsimp only [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
      rw [hsupp, integrable_indicator_iff measurableSet_Icc]
      refine Integrable.of_bound hg_meas.aestronglyMeasurable.restrict (m : ℝ)
        (.of_forall fun r ↦ ?_)
      dsimp only [g]; split_ifs
      · simpa only [Real.norm_eq_abs] using abs_clampIoc_le T m ξ r.toNNReal ω
      · simp
    have hae_real := (hg_int.intervalIntegrable (a := 0) (b := (T : ℝ))).ae_hasDerivAt_integral
    have hnull : volume (((↑) : ℝ≥0 → ℝ) '' {s : ℝ≥0 | ¬ (s ∈ Set.Ioc 0 T →
        HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, g u) (g (s : ℝ)) (s : ℝ))}) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hae_real)
      rintro _ ⟨s, hs, rfl⟩ hderiv
      apply hs; intro hsT
      have huIcc : Set.uIcc (0 : ℝ) (T : ℝ) = Set.Icc (0 : ℝ) (T : ℝ) :=
        Set.uIcc_of_le T.coe_nonneg
      exact hderiv (huIcc ▸ ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hsT.2⟩) 0
        (huIcc ▸ ⟨le_rfl, T.coe_nonneg⟩)
    have hae_nn : ∀ᵐ s ∂nnvolume, s ∈ Set.Ioc 0 T →
        HasDerivAt (fun x ↦ ∫ u in (0 : ℝ)..x, g u) (g (s : ℝ)) (s : ℝ) := by
      rw [ae_iff, nnvolume_apply]; exact hnull
    filter_upwards [hae_nn] with s hs hsT
    have hs_pos : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr hsT.1
    have hseq : Tendsto (fun k : ℕ ↦ -(((k : ℝ) + 1)⁻¹)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa only [one_div, neg_zero] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg,
          .of_forall fun k ↦ Set.mem_compl_singleton_iff.mpr (neg_ne_zero.mpr (by positivity))⟩
    have hslope := (hs hsT).tendsto_slope_zero.comp hseq
    obtain ⟨K, hK⟩ := exists_nat_gt ((s : ℝ)⁻¹)
    have hlim : Tendsto (fun k ↦ steklovClamp T m k ξ s ω) atTop (𝓝 (clampIoc T m ξ s ω)) := by
      have hg_s : g (s : ℝ) = clampIoc T m ξ s ω := by simp [g, s.coe_nonneg]
      rw [← hg_s]
      refine hslope.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
      dsimp only [Function.comp_apply, smul_eq_mul, steklovClamp]
      have hk_le : (((k : ℝ≥0) + 1)⁻¹ : ℝ≥0) ≤ s := by
        rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast,
          NNReal.coe_one, inv_le_comm₀ (by positivity) hs_pos]
        exact hK.le.trans (by linarith [show (K : ℝ) ≤ k by exact_mod_cast hk])
      have hcoe_sub : ((s - ((k : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) = (s : ℝ) - ((k : ℝ) + 1)⁻¹ := by
        rw [NNReal.coe_sub hk_le, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast,
          NNReal.coe_one]
      let a : ℝ≥0 := s - ((k : ℝ≥0) + 1)⁻¹
      have hF_sub : (∫ u in (0 : ℝ)..((s : ℝ) + -(((k : ℝ) + 1)⁻¹)), g u) -
          (∫ u in (0 : ℝ)..(s : ℝ), g u) = - ∫ u in (a : ℝ)..(s : ℝ), g u := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hg_int.intervalIntegrable (a := 0) (b := (a : ℝ)))
          (hg_int.intervalIntegrable (a := (a : ℝ)) (b := (s : ℝ)))
        have ha_eq : (s : ℝ) + -(((k : ℝ) + 1)⁻¹) = (a : ℝ) := by
          dsimp only [a]; rw [hcoe_sub]; ring
        rw [ha_eq]; linarith
      rw [hF_sub, inv_neg, inv_inv, neg_mul_neg]; congr 1
      rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr tsub_le_self)]
      have hIoc_inter : Set.Ioc (a : ℝ) (s : ℝ) ∩ Set.Ici 0 = Set.Ioc (a : ℝ) (s : ℝ) :=
        Set.inter_eq_left.mpr fun _ hu ↦ a.coe_nonneg.trans hu.1.le
      have hvol_eq : ∫ u in Set.Ioc (a : ℝ) (s : ℝ), g u ∂volume =
          ∫ u in Set.Ioc (a : ℝ) (s : ℝ), g u ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
        rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc, hIoc_inter]
      rw [hvol_eq, setIntegral_map measurableSet_Ioc hg_meas.aestronglyMeasurable
        NNReal.continuous_coe.measurable.aemeasurable]
      have hpre : (((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (a : ℝ) (s : ℝ)) = Set.Ioc a s := by ext x; simp
      rw [hpre]; exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by simp [g, x.coe_nonneg]
    exact cauchyLim_of_tendsto hlim
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [ae_all_iff.mpr hae_m] with s hs hsT
  dsimp only [predictableMod]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hsT h]
  have hlim_m : Tendsto (fun m ↦ cauchyLim (fun k ↦ steklovClamp T m k ξ s ω))
      atTop (𝓝 (ξ s ω)) := by
    obtain ⟨M, hM⟩ := exists_nat_ge |ξ s ω|
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩)
    dsimp only; rw [hs m hsT]; dsimp only [clampIoc]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsT h]
    have hle := abs_le.mp (hM.trans (Nat.cast_le.mpr hm))
    rw [min_eq_right hle.2, max_eq_right hle.1]
  exact cauchyLim_of_tendsto hlim_m

end PredictableModificationHelpers

namespace ProbabilityTheory

/-- **Progressive-to-predictable `(dt × dP)`-a.e. modification**: for any `ℱ`-progressive process
`ξ` whose paths are `P`-almost surely square-integrable on `Set.Ioc 0 T`, there exists a locally
Brownian-integrable predictable process `ξ_pred` vanishing after `T` agreeing `(dt × dP)`-almost
everywhere on `Set.Ioc 0 T` with `ξ` and having identical cumulative time integrals on
`Set.Icc 0 T`. -/
theorem exists_locallyBrownianIntegrable_of_isProgressive {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {ξ : ℝ≥0 → Ω → ℝ}
    (hξ_prog : IsProgressive ℱ ξ)
    (hξ_sq : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (ξ s ω) ^ 2) (Set.Ioc 0 T) nnvolume) :
    ∃ ξ_pred : ℝ≥0 → Ω → ℝ,
      LocallyBrownianIntegrable ℱ P ξ_pred ∧
      (∀ s > T, ∀ ω, ξ_pred s ω = 0) ∧
      ∀ᵐ ω ∂P, (∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 T)), ξ_pred s ω = ξ s ω) ∧
        ∀ t ∈ Set.Icc 0 T,
          ∫ s in Set.Ioc 0 t, ξ_pred s ω ∂nnvolume = ∫ s in Set.Ioc 0 t, ξ s ω ∂nnvolume := by
  let ξ_pred : ℝ≥0 → Ω → ℝ := predictableMod T ξ
  have hpred : IsStronglyPredictable ℱ ξ_pred := isStronglyPredictable_predictableMod hξ_prog T
  have hzero (s : ℝ≥0) (hs : s > T) (ω : Ω) : ξ_pred s ω = 0 := by
    have hnot : s ∉ Set.Ioc 0 T := fun h ↦ hs.not_ge h.2
    simp [ξ_pred, predictableMod, hnot]
  have hae_path (ω : Ω) : ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 T)), ξ_pred s ω = ξ s ω := by
    refine predictableMod_ae_eq_of_measurable ?_
    let _ : MeasurableSpace Ω := ℱ T
    exact (hξ_prog T).comp (measurable_id.prodMk measurable_const)
  have hloc : LocallyBrownianIntegrable ℱ P ξ_pred := by
    refine ⟨hpred, ?_⟩
    filter_upwards [hξ_sq] with ω hsq S
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have hm_ω : Measurable (fun s : ℝ≥0 ↦ ξ_pred s ω) :=
      ((hpred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const))
    have hint_T : IntegrableOn (fun s ↦ (ξ_pred s ω) ^ 2) (Set.Ioc 0 T) nnvolume :=
      hsq.congr_fun_ae ((hae_path ω).mono fun s hs ↦ by dsimp only; rw [hs])
    refine (memLp_two_iff_integrable_sq hm_ω.aestronglyMeasurable).mpr ?_
    have hsub : IntegrableOn (fun s ↦ (ξ_pred s ω) ^ 2) (Set.Ioc 0 (min S T)) nnvolume :=
      hint_T.mono_set (Set.Ioc_subset_Ioc_right (min_le_right S T))
    have heq : (Set.Ioc 0 S).indicator (fun s ↦ (ξ_pred s ω) ^ 2) =
        (Set.Ioc 0 (min S T)).indicator (fun s ↦ (ξ_pred s ω) ^ 2) := by
      ext s
      by_cases hs : s ∈ Set.Ioc 0 (min S T)
      · rw [Set.indicator_of_mem hs,
          Set.indicator_of_mem (show s ∈ Set.Ioc 0 S from ⟨hs.1, hs.2.trans (min_le_left S T)⟩)]
      · rw [Set.indicator_of_notMem hs]
        by_cases hsS : s ∈ Set.Ioc 0 S
        · have hgt : T < s := lt_of_not_ge fun hle ↦ hs ⟨hsS.1, le_min hsS.2 hle⟩
          rw [Set.indicator_of_mem hsS, hzero s hgt ω, sq, zero_mul]
        · rw [Set.indicator_of_notMem hsS]
    change IntegrableOn (fun s ↦ (ξ_pred s ω) ^ 2) (Set.Ioc 0 S) nnvolume
    rw [← integrable_indicator_iff measurableSet_Ioc, heq,
      integrable_indicator_iff measurableSet_Ioc]
    exact hsub
  refine ⟨ξ_pred, hloc, hzero, ?_⟩
  filter_upwards [hξ_sq] with ω _
  refine ⟨hae_path ω, fun t ht ↦ ?_⟩
  exact integral_congr_ae
    (ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl) (hae_path ω))

end ProbabilityTheory

/-! ### Section 3: Girsanov integral transformation and the Kadota–Shepp theorem -/

section GirsanovIntegralHelpers

private lemma Ioc_zero_inter_Ioc_eq {M α β : ℝ≥0} (_ : α ≤ β) :
    Set.Ioc 0 M ∩ Set.Ioc α β = Set.Ioc (min α M) (min β M) := by
  ext s
  simp only [Set.mem_inter_iff, Set.mem_Ioc]
  refine ⟨fun ⟨⟨_, hsM⟩, ⟨hαs, hsβ⟩⟩ ↦ ⟨(min_le_left α M).trans_lt hαs, le_min hsβ hsM⟩,
    fun ⟨hmin, hsmin⟩ ↦ ?_⟩
  have hsβ : s ≤ β := hsmin.trans (min_le_left β M)
  have hsM : s ≤ M := hsmin.trans (min_le_right β M)
  have hαM : α < M := by
    by_contra hle
    have h1 : min α M = M := min_eq_right (le_of_not_gt hle)
    exact (h1 ▸ hmin).not_ge hsM
  exact ⟨⟨bot_le.trans_lt hmin, hsM⟩, ⟨(min_eq_left hαM.le) ▸ hmin, hsβ⟩⟩

private lemma simpleGains_integral_Ioc_min_eq {Ω : Type*} {τ : ℕ → ℝ≥0} {n : ℕ}
    (hτ : MonotoneOn τ (Set.Iic n)) (a : ℕ → Ω → ℝ) (H : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω)
    (hint : IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 (min t T)) nnvolume) :
    simpleGains τ n a (fun u ω' ↦ ∫ s in Set.Ioc 0 (min u T), H s ω' ∂nnvolume) t ω =
      ∫ s in Set.Ioc 0 (min t T), simpleHolding τ n a s ω * H s ω ∂nnvolume := by
  induction n with
  | zero => simp [simpleGains_def, simpleHolding_def]
  | succ n ih =>
    have hτ_n : MonotoneOn τ (Set.Iic n) := hτ.mono (Set.Iic_subset_Iic.mpr (Nat.le_succ n))
    have hstep : τ n ≤ τ (n + 1) :=
      hτ (Set.mem_Iic.mpr (Nat.le_succ n)) (Set.mem_Iic.mpr le_rfl) (Nat.le_succ n)
    have hsum_hold (s : ℝ≥0) : simpleHolding τ (n + 1) a s ω * H s ω =
        simpleHolding τ n a s ω * H s ω +
          (Set.Ioc (τ n) (τ (n + 1))).indicator (fun _ ↦ a n ω) s * H s ω := by
      simp [simpleHolding_def, Finset.sum_range_succ, add_mul]
    have hint_hold (m : ℕ) : IntegrableOn (fun s ↦ simpleHolding τ m a s ω * H s ω)
        (Set.Ioc 0 (min t T)) nnvolume := by
      have hm_sh : Measurable (fun s ↦ simpleHolding τ m a s ω) := by
        simp only [simpleHolding_def]
        exact Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator measurableSet_Ioc
      exact (hint.norm.const_mul (∑ j ∈ Finset.range m, |a j ω|)).mono'
        (hm_sh.aestronglyMeasurable.mul hint.aestronglyMeasurable)
        (.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, simpleHolding_def]
          refine mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum (g := fun j ↦ |a j ω|) fun j _ ↦ ?_)) (abs_nonneg _)
          by_cases hs : s ∈ Set.Ioc (τ j) (τ (j + 1))
          · simp [hs]
          · simp [hs])
    have hint_ind : IntegrableOn
        (fun s ↦ (Set.Ioc (τ n) (τ (n + 1))).indicator (fun _ ↦ a n ω) s * H s ω)
        (Set.Ioc 0 (min t T)) nnvolume := by
      have hsub := (hint_hold (n + 1)).sub (hint_hold n)
      refine hsub.congr_fun (fun s _ ↦ ?_) measurableSet_Ioc
      simp [hsum_hold]
    have hsg_succ : simpleGains τ (n + 1) a
        (fun u ω' ↦ ∫ s in Set.Ioc 0 (min u T), H s ω' ∂nnvolume) t ω =
        simpleGains τ n a (fun u ω' ↦ ∫ s in Set.Ioc 0 (min u T), H s ω' ∂nnvolume) t ω +
          a n ω * ((∫ s in Set.Ioc 0 (min (min (τ (n + 1)) t) T), H s ω ∂nnvolume) -
            ∫ s in Set.Ioc 0 (min (min (τ n) t) T), H s ω ∂nnvolume) := by
      simp [simpleGains_def, Finset.sum_range_succ]
    rw [hsg_succ, ih hτ_n,
      setIntegral_congr_fun measurableSet_Ioc (fun s _ ↦ hsum_hold s),
      integral_add (hint_hold n) hint_ind]
    congr 1
    let M : ℝ≥0 := min t T
    have hmin_eq (u : ℝ≥0) : min (min u t) T = min u M := min_assoc u t T
    rw [hmin_eq, hmin_eq]
    have hu_le : min (τ n) M ≤ min (τ (n + 1)) M := min_le_min_right M hstep
    have huni : Set.Ioc 0 (min (τ n) M) ∪ Set.Ioc (min (τ n) M) (min (τ (n + 1)) M) =
        Set.Ioc 0 (min (τ (n + 1)) M) := Set.Ioc_union_Ioc_eq_Ioc bot_le hu_le
    have hdisj : Disjoint (Set.Ioc 0 (min (τ n) M)) (Set.Ioc (min (τ n) M) (min (τ (n + 1)) M)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
    have hint1 : IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 (min (τ n) M)) nnvolume :=
      hint.mono_set (Set.Ioc_subset_Ioc_right (min_le_right _ _))
    have hint2 :
        IntegrableOn (fun s ↦ H s ω) (Set.Ioc (min (τ n) M) (min (τ (n + 1)) M)) nnvolume :=
      hint.mono_set ((Set.Ioc_subset_Ioc_left bot_le).trans
        (Set.Ioc_subset_Ioc_right (min_le_right _ _)))
    have hdiff : (∫ s in Set.Ioc 0 (min (τ (n + 1)) M), H s ω ∂nnvolume) -
        (∫ s in Set.Ioc 0 (min (τ n) M), H s ω ∂nnvolume) =
          ∫ s in Set.Ioc (min (τ n) M) (min (τ (n + 1)) M), H s ω ∂nnvolume := by
      rw [← huni, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]; ring
    rw [hdiff, ← integral_const_mul, ← Ioc_zero_inter_Ioc_eq hstep,
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    by_cases hs : s ∈ Set.Ioc (τ n) (τ (n + 1)) <;> simp [hs]

/-- Passes the Girsanov drift identity `I^Q(S_m) = I^P(S_m) - ∫ S_m H` along an `L²(dt × (P + Q))`
approximating sequence `S_m → F`. -/
private lemma itoIntegral_girsanovDrift_of_approx {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {W WQ H F : ℝ≥0 → Ω → ℝ} {S : ℕ → ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} (hPQ : P ≪ Q)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun u ↦ W u ω))
    (hWQ : IsFilteredPreBrownianReal ℱ WQ Q) (hcQ : ∀ᵐ ω ∂Q, Continuous (fun u ↦ WQ u ω))
    (hH : LocallyBrownianIntegrable ℱ P H)
    (hF_P : BrownianIntegrable ℱ P F) (hF_Q : BrownianIntegrable ℱ Q F)
    (hS_P : ∀ m, BrownianIntegrable ℱ P (S m)) (hS_Q : ∀ m, BrownianIntegrable ℱ Q (S m))
    (herr : ∀ u : ℝ≥0, Tendsto (fun m ↦ eLpNorm
      (Function.uncurry (S m) - Function.uncurry F) 2 ((timeMeasure u).prod (P + Q))) atTop (𝓝 0))
    (hstep : ∀ m, hWQ.itoIntegral (S m) t =ᵐ[P]
      fun ω ↦ hW.itoIntegral (S m) t ω - ∫ s in Set.Ioc 0 (min t T), S m s ω * H s ω ∂nnvolume) :
    hWQ.itoIntegral F t =ᵐ[P]
      fun ω ↦ hW.itoIntegral F t ω - ∫ s in Set.Ioc 0 (min t T), F s ω * H s ω ∂nnvolume := by
  have herr_P (u : ℝ≥0) : Tendsto (fun m ↦ eLpNorm
      (Function.uncurry (S m) - Function.uncurry F) 2 ((timeMeasure u).prod P)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herr u) (fun _ ↦ bot_le)
      fun m ↦ eLpNorm_mono_measure _ (Measure.prod_mono le_rfl (Measure.le_add_right le_rfl))
  have herr_Q (u : ℝ≥0) : Tendsto (fun m ↦ eLpNorm
      (Function.uncurry (S m) - Function.uncurry F) 2 ((timeMeasure u).prod Q)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herr u) (fun _ ↦ bot_le)
      fun m ↦ eLpNorm_mono_measure _ (Measure.prod_mono le_rfl (Measure.le_add_left le_rfl))
  have hconv_W : TendstoInMeasure P (fun m ↦ hW.itoIntegral (S m) t) atTop
      (hW.itoIntegral F t) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2)
      ((herr_P t).congr' (.of_forall fun m ↦ ?_))
    exact (hW.eLpNorm_itoIntegral_eq hc ((hS_P m).sub hF_P) t).symm.trans
      (eLpNorm_congr_ae ((hW.itoIntegral_sub_indist hc (hS_P m) hF_P).ae_eq_eval t))
  have hconv_WQ : TendstoInMeasure Q (fun m ↦ hWQ.itoIntegral (S m) t) atTop
      (hWQ.itoIntegral F t) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2)
      ((herr_Q t).congr' (.of_forall fun m ↦ ?_))
    exact (hWQ.eLpNorm_itoIntegral_eq hcQ ((hS_Q m).sub hF_Q) t).symm.trans
      (eLpNorm_congr_ae ((hWQ.itoIntegral_sub_indist hcQ (hS_Q m) hF_Q).ae_eq_eval t))
  have hconv_qv : TendstoInMeasure P (fun m ω ↦ itoQuadVar (S m - F) (min t T) ω) atTop
      (fun _ ↦ 0) := by
    have hunc (m : ℕ) : Function.uncurry (S m - F) - Function.uncurry (0 : ℝ≥0 → Ω → ℝ) =
        Function.uncurry (S m) - Function.uncurry F := by ext ⟨s, ω⟩; simp
    simpa only [itoQuadVar_zero, Pi.zero_apply] using
      tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm (P := P) (H := 0)
        (fun m ↦ ((hS_P m).sub hF_P).memLp_timeMeasure (min t T)) (memLp_const 0)
        (by simp_rw [hunc]; exact herr_P (min t T))
  obtain ⟨ns₁, hns₁, hae₁⟩ := hconv_W.exists_seq_tendsto_ae
  obtain ⟨ns₂, hns₂, hae₂_Q⟩ := (hconv_WQ.comp hns₁.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ns₃, hns₃, hae₃⟩ :=
    ((hconv_qv.comp hns₁.tendsto_atTop).comp hns₂.tendsto_atTop).exists_seq_tendsto_ae
  let φ : ℕ → ℕ := ns₁ ∘ ns₂ ∘ ns₃
  have hae_cs : ∀ᵐ ω ∂P, ∀ i,
      (∫ s in Set.Ioc 0 (min t T), |(S (φ i) s ω - F s ω) * H s ω| ∂nnvolume) ^ 2 ≤
        itoQuadVar (S (φ i) - F) (min t T) ω * itoQuadVar H (min t T) ω :=
    ae_all_iff.mpr fun i ↦ (ae_sq_integral_abs_mul_le_itoQuadVar
      ((hS_P (φ i)).sub hF_P).locallyBrownianIntegrable hH).mono fun ω hω ↦ by
        have h0 := hω (by positivity : (0 : ℝ≥0) ≤ min t T)
        simpa only [Pi.sub_apply, itoQuadVar_zero_time, sub_zero] using h0
  filter_upwards [hae₁, hPQ hae₂_Q, hae₃, ae_all_iff.mpr (fun i ↦ hstep (φ i)), hae_cs,
    hF_P.locallyBrownianIntegrable.ae_integrableOn_mul hH,
    ae_all_iff.mpr fun i ↦ (hS_P (φ i)).locallyBrownianIntegrable.ae_integrableOn_mul hH]
    with ω h1 h2 h3 hst hcs hFH_int hSH_int
  have h1' := h1.comp (hns₂.comp hns₃).tendsto_atTop
  have h2' := h2.comp hns₃.tendsto_atTop
  have h3' : Tendsto (fun i ↦ itoQuadVar (S (φ i) - F) (min t T) ω) atTop (𝓝 0) := h3
  have hd_lim : Tendsto (fun i ↦ ∫ s in Set.Ioc 0 (min t T), S (φ i) s ω * H s ω ∂nnvolume)
      atTop (𝓝 (∫ s in Set.Ioc 0 (min t T), F s ω * H s ω ∂nnvolume)) := by
    rw [← sub_zero (∫ s in Set.Ioc 0 (min t T), F s ω * H s ω ∂nnvolume)]
    have hsub_lim : Tendsto (fun i ↦ (∫ s in Set.Ioc 0 (min t T), S (φ i) s ω * H s ω ∂nnvolume) -
        ∫ s in Set.Ioc 0 (min t T), F s ω * H s ω ∂nnvolume) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun i ↦ ?_) (a := fun i ↦
        Real.sqrt (itoQuadVar (S (φ i) - F) (min t T) ω * itoQuadVar H (min t T) ω)) ?_
      · rw [← integral_sub (hSH_int i (min t T)) (hFH_int (min t T)), Real.norm_eq_abs]
        have habs :
            |∫ s in Set.Ioc 0 (min t T), (S (φ i) s ω * H s ω - F s ω * H s ω) ∂nnvolume| ≤
              ∫ s in Set.Ioc 0 (min t T), |(S (φ i) s ω - F s ω) * H s ω| ∂nnvolume := by
          simpa only [sub_mul] using
            abs_integral_le_integral_abs (f := fun s ↦ (S (φ i) s ω - F s ω) * H s ω)
        exact habs.trans (Real.le_sqrt_of_sq_le (hcs i))
      · have hprod : Tendsto
            (fun i ↦ itoQuadVar (S (φ i) - F) (min t T) ω * itoQuadVar H (min t T) ω)
            atTop (𝓝 0) := by
          simpa using h3'.mul_const (itoQuadVar H (min t T) ω)
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp hprod
    simpa using hsub_lim.add_const (∫ s in Set.Ioc 0 (min t T), F s ω * H s ω ∂nnvolume)
  exact tendsto_nhds_unique h2' ((h1'.sub hd_lim).congr' (.of_forall fun i ↦ (hst i).symm))

end GirsanovIntegralHelpers

namespace TauCeti.Probability.IsFilteredPreBrownianReal

/-- **Girsanov stochastic integral transformation**: if `Z_{· ∧ T} = hW.stochasticExp H (min · T)`
is an `(ℱ, P)`-martingale, so that `W^H = girsanovDrift W H T` is a continuous `(ℱ, Q)`-Brownian
motion under `Q = girsanovMeasure P (hW.stochasticExp H) T`, then for every
`K ∈ LocallyBrownianIntegrable ℱ P`, `K` also belongs to `LocallyBrownianIntegrable ℱ Q` and its
`Q`-local Itô integral against `W^H` satisfies
`(K • W^H)_t = (K • W)_t - ∫_0^{t ∧ T} K_s H_s ds` `P`-almost surely (uniformly in `t`). -/
theorem localItoIntegral_girsanovDrift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W H K : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {T : ℝ≥0}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H)
    (hZ_mart : Martingale (fun t ↦ hW.stochasticExp H (min t T)) ℱ P)
    (hK : LocallyBrownianIntegrable ℱ P K) :
    let Q := girsanovMeasure P (hW.stochasticExp H) T
    let hWQ := (hW.isFilteredPreBrownianReal_girsanovDrift hc hH hZ_mart).2.2.2
    LocallyBrownianIntegrable ℱ Q K ∧ (hWQ.localItoIntegral K ≡ᵐ[P]
      fun t ω ↦ hW.localItoIntegral K t ω -
        ∫ s in Set.Ioc 0 (min t T), K s ω * H s ω ∂nnvolume) := by
  intro Q hWQ
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hQ_prob, hQP, hPQ, _⟩ := hW.isFilteredPreBrownianReal_girsanovDrift hc hH hZ_mart
  have hc_WH : ∀ᵐ ω ∂Q, Continuous (fun t ↦ girsanovDrift W H T t ω) :=
    hQP (ae_continuous_girsanovDrift hc hH T)
  have hK_Q : LocallyBrownianIntegrable ℱ Q K := ⟨hK.isStronglyPredictable, hQP hK.ae_memLp⟩
  refine ⟨hK_Q, ?_⟩
  have hstep_bdd : ∀ {F : ℝ≥0 → Ω → ℝ} (hF_pred : IsStronglyPredictable ℱ F) {C : ℝ}
      (_ : 0 ≤ C) (_ : ∀ s ω, |F s ω| ≤ C) (t : ℝ≥0), hWQ.itoIntegral F t =ᵐ[P]
        fun ω ↦ hW.itoIntegral F t ω -
          ∫ s in Set.Ioc 0 (min t T), F s ω * H s ω ∂nnvolume := by
    intro F hF_pred C hC0 hFb t
    have hF_P : BrownianIntegrable ℱ P F := ⟨hF_pred, fun _ ↦
      MemLp.of_bound (hF_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable C
        (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hFb p.1 p.2)⟩
    have hF_Q : BrownianIntegrable ℱ Q F := ⟨hF_pred, fun _ ↦
      MemLp.of_bound (hF_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable C
        (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hFb p.1 p.2)⟩
    obtain ⟨n, τ, a, -, hτ_mono, ha_sm, ha_bdd, herr⟩ :=
      exists_seq_simpleHolding_bdd_tendsto_eLpNorm (P := P + Q) hF_pred hC0 hFb
    let S : ℕ → ℝ≥0 → Ω → ℝ := fun m ↦ simpleHolding (τ m) (n m) (a m)
    have hS_P (m : ℕ) : BrownianIntegrable ℱ P (S m) :=
      brownianIntegrable_simpleHolding (P := P) (ha_sm m) fun j hj ↦
        MemLp.of_bound ((ha_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable C
          (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ha_bdd m j hj ω)
    have hS_Q (m : ℕ) : BrownianIntegrable ℱ Q (S m) :=
      brownianIntegrable_simpleHolding (P := Q) (ha_sm m) fun j hj ↦
        MemLp.of_bound ((ha_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable C
          (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ha_bdd m j hj ω)
    refine itoIntegral_girsanovDrift_of_approx hPQ hW hc hWQ hc_WH hH hF_P hF_Q hS_P hS_Q herr
      fun m ↦ ?_
    have heP := (hW.itoIntegral_simpleHolding_indist hc (hτ_mono m) (ha_sm m) fun j hj ↦
      MemLp.of_bound ((ha_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable C
        (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ha_bdd m j hj ω)).ae_eq_eval t
    have heQ := hPQ ((hWQ.itoIntegral_simpleHolding_indist hc_WH (hτ_mono m) (ha_sm m) fun j hj ↦
      MemLp.of_bound ((ha_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable C
        (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ha_bdd m j hj ω)).ae_eq_eval t)
    filter_upwards [heP, heQ, hH.ae_integrableOn] with ω hPω hQω hH_int
    rw [hQω, hPω]
    have hgd : girsanovDrift W H T =
        W - fun u ω' ↦ ∫ s in Set.Ioc 0 (min u T), H s ω' ∂nnvolume := by
      ext u ω'; simp [girsanovDrift_apply]
    rw [hgd, simpleGains_sub_price,
      simpleGains_integral_Ioc_min_eq (hτ_mono m) (a m) H T t ω (hH_int (min t T))]
  have hstep_qv : ∀ {G : ℝ≥0 → Ω → ℝ} (hG : LocallyBrownianIntegrable ℱ P G) {M : ℝ}
      (hGM : ∀ u : ℝ≥0, ∀ᵐ ω ∂P, itoQuadVar G u ω ≤ M) (t : ℝ≥0), hWQ.localItoIntegral G t =ᵐ[P]
        fun ω ↦ hW.localItoIntegral G t ω -
          ∫ s in Set.Ioc 0 (min t T), G s ω * H s ω ∂nnvolume := by
    intro G hG M hGM t
    have hG_μ : LocallyBrownianIntegrable ℱ (P + Q) G :=
      ⟨hG.isStronglyPredictable, ae_add_measure_iff.mpr ⟨hG.ae_memLp, hQP hG.ae_memLp⟩⟩
    obtain ⟨hG_bi_μ, hGc_pred, hGc_bi_μ, hGc_abs, hGc_conv⟩ :=
      brownianIntegrable_and_clamp_tendsto_of_itoQuadVar_le hG_μ
        (fun u ↦ ae_add_measure_iff.mpr ⟨hGM u, hQP (hGM u)⟩)
    let Gc : ℕ → ℝ≥0 → Ω → ℝ := fun k u ω ↦ max (-(k : ℝ)) (min (k : ℝ) (G u ω))
    have hG_P : BrownianIntegrable ℱ P G := ⟨hG.isStronglyPredictable, fun u ↦
      (hG_bi_μ.memLp u).mono_measure (Measure.prod_mono le_rfl (Measure.le_add_right le_rfl))⟩
    have hG_Q : BrownianIntegrable ℱ Q G := ⟨hG.isStronglyPredictable, fun u ↦
      (hG_bi_μ.memLp u).mono_measure (Measure.prod_mono le_rfl (Measure.le_add_left le_rfl))⟩
    have hGc_P (k : ℕ) : BrownianIntegrable ℱ P (Gc k) := ⟨hGc_pred k, fun u ↦ ((hGc_bi_μ k).memLp
      u).mono_measure (Measure.prod_mono le_rfl (Measure.le_add_right le_rfl))⟩
    have hGc_Q (k : ℕ) : BrownianIntegrable ℱ Q (Gc k) := ⟨hGc_pred k, fun u ↦ ((hGc_bi_μ k).memLp
      u).mono_measure (Measure.prod_mono le_rfl (Measure.le_add_left le_rfl))⟩
    have hito := itoIntegral_girsanovDrift_of_approx hPQ hW hc hWQ hc_WH hH hG_P hG_Q hGc_P hGc_Q
      hGc_conv fun k ↦ hstep_bdd (hGc_pred k) (Nat.cast_nonneg k) (fun s ω ↦ (hGc_abs k s ω).1) t
    filter_upwards [hito, (hW.localItoIntegral_eq_itoIntegral_indist hc hG_P).ae_eq_eval t,
      hPQ ((hWQ.localItoIntegral_eq_itoIntegral_indist hc_WH hG_Q).ae_eq_eval t)]
      with ω hω hlocP hlocQ
    rw [hlocQ, hlocP]; exact hω
  have hc_rhs : ∀ᵐ ω ∂P, Continuous (fun t ↦ hW.localItoIntegral K t ω -
      ∫ s in Set.Ioc 0 (min t T), K s ω * H s ω ∂nnvolume) := by
    filter_upwards [hW.ae_continuous_localItoIntegral hc hK,
      ae_continuous_itoCovariation hK hH] with ω hI hC
    have hcov_eq (t : ℝ≥0) : ∫ s in Set.Ioc 0 (min t T), K s ω * H s ω ∂nnvolume =
        itoCovariation K H (min t T) ω := by simp [itoCovariation_apply]
    simp_rw [hcov_eq]; exact hI.sub (hC.comp (continuous_id.min continuous_const))
  rw [indist_iff_forall_ae_eq (hPQ (hWQ.ae_continuous_localItoIntegral hc_WH hK_Q)) hc_rhs]
  intro t
  obtain ⟨σ, hσ_loc, _, _, hσ_qv⟩ := exists_isLocalizingSequence_itoQuadVar_le hK
  let Km : ℕ → ℝ≥0 → Ω → ℝ := fun m s ω ↦ if (s : WithTop ℝ≥0) ≤ σ m ω then K s ω else 0
  have hae_m (m : ℕ) := hstep_qv (hK.ite_le (hσ_loc.isStoppingTime m))
    (fun u ↦ (hσ_qv m).mono fun ω hω ↦ hω u) t
  have hstop_P (m : ℕ) :=
    (hW.localItoIntegral_ite_le_indist hc hK (hσ_loc.isStoppingTime m)).ae_eq_eval t
  have hstop_Q (m : ℕ) := hPQ
    ((hWQ.localItoIntegral_ite_le_indist hc_WH hK_Q (hσ_loc.isStoppingTime m)).ae_eq_eval t)
  filter_upwards [hσ_loc.tendsto_top, ae_all_iff.mpr hae_m,
    ae_all_iff.mpr hstop_P, ae_all_iff.mpr hstop_Q] with ω htop hm hsp hsq
  obtain ⟨m, hm_gt⟩ := (htop.eventually (isOpen_Ioi.mem_nhds (WithTop.coe_lt_top t))).exists
  have hle : (t : WithTop ℝ≥0) ≤ σ m ω := hm_gt.le
  have hQ_eq : hWQ.localItoIntegral (Km m) t ω = hWQ.localItoIntegral K t ω := by
    rw [hsq m, stoppedProcess_eq_of_le hle]
  have hP_eq : hW.localItoIntegral (Km m) t ω = hW.localItoIntegral K t ω := by
    rw [hsp m, stoppedProcess_eq_of_le hle]
  have hint_eq : ∫ s in Set.Ioc 0 (min t T), Km m s ω * H s ω ∂nnvolume =
      ∫ s in Set.Ioc 0 (min t T), K s ω * H s ω ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      have hs_le : (s : WithTop ℝ≥0) ≤ σ m ω :=
        (WithTop.coe_le_coe.mpr (hs.2.trans (min_le_left t T))).trans hle
      dsimp only [Km]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_le h]
  have hres := hm m; rw [hQ_eq, hP_eq, hint_eq] at hres; exact hres

/-- **Reciprocal Girsanov density identity**: when
`Z_{· ∧ T} = hW.stochasticExp H (min · T)` is an `(ℱ, P)`-martingale, the reciprocal terminal
density `(hW.stochasticExp H T)⁻¹` equals `hWQ.stochasticExp (-H) T` `P`-almost surely under the
tilted Brownian motion `W^H = girsanovDrift W H T`. -/
theorem stochasticExp_neg_girsanovDrift_ae_eq_inv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {T : ℝ≥0}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H)
    (hZ_mart : Martingale (fun t ↦ hW.stochasticExp H (min t T)) ℱ P) :
    let hWQ := (hW.isFilteredPreBrownianReal_girsanovDrift hc hH hZ_mart).2.2.2
    hWQ.stochasticExp (-H) T =ᵐ[P] fun ω ↦ (hW.stochasticExp H T ω)⁻¹ := by
  intro hWQ
  have htr := (hW.localItoIntegral_girsanovDrift hc hH hZ_mart hH.neg).2.ae_eq_eval T
  have hneg := (hW.localItoIntegral_neg_indist hc hH).ae_eq_eval T
  filter_upwards [htr, hneg, hH.ae_integrableOn_sq] with ω htrω hnegω _
  rw [hWQ.stochasticExp_apply, hW.stochasticExp_apply, ← Real.exp_neg]; congr 1
  rw [htrω, hnegω, Pi.neg_apply, Pi.neg_apply, min_self]
  have hsq1 : ∫ s in Set.Ioc 0 T, (-H) s ω * H s ω ∂nnvolume = -itoQuadVar H T ω := by
    rw [itoQuadVar_apply, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by simp [sq]
  have hsq2 : itoQuadVar (-H) T ω = itoQuadVar H T ω := by simp [itoQuadVar_apply]
  rw [hsq1, hsq2]; ring

end TauCeti.Probability.IsFilteredPreBrownianReal

namespace ProbabilityTheory

/-- **Kadota–Shepp Theorem**: let `W` be a continuous `(ℱ, P)`-Brownian motion and `ξ` an
`ℱ`-progressive process satisfying `∫_0^T ξ_s^2 ds < ∞` `P`-almost surely. Every process `X`
satisfying `X_t = W_t + ∫_0^t ξ_s ds` for all `t ∈ [0, T]` `P`-almost surely has continuous path
law on `C(Set.Icc (0 : ℝ≥0) T, ℝ)` absolutely continuous with respect to that of `W`. -/
theorem kadota_shepp_absolutelyContinuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W ξ X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hξ_prog : IsProgressive ℱ ξ)
    (hξ_sq : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (ξ s ω) ^ 2) (Set.Ioc 0 T) nnvolume)
    (hX_eq : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, X t ω = W t ω + ∫ s in Set.Ioc 0 t, ξ s ω ∂nnvolume) :
    continuousPathLaw P T X ≪ continuousPathLaw P T W := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨ξ_pred, hξ_loc, _, hξ_ae⟩ :=
    exists_locallyBrownianIntegrable_of_isProgressive hξ_prog hξ_sq
  let H : ℝ≥0 → Ω → ℝ := -ξ_pred
  have hH : LocallyBrownianIntegrable ℱ P H := hξ_loc.neg
  have hX_congr : continuousPathLaw P T X = continuousPathLaw P T (girsanovDrift W H T) := by
    refine continuousPathLaw_congr ?_
    filter_upwards [hX_eq, hξ_ae] with ω hXω hξω t ht
    rw [hXω t ht, ← hξω.2 t ht, girsanovDrift_apply, min_eq_left ht.2]
    have hneg_int : ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume =
        - ∫ s in Set.Ioc 0 t, ξ_pred s ω ∂nnvolume := by
      dsimp only [H, Pi.neg_apply]
      exact integral_neg _
    rw [hneg_int, sub_neg_eq_add]
  rw [hX_congr]
  obtain ⟨τ, hτ_loc, _, _, hτ_qv⟩ := exists_isLocalizingSequence_itoQuadVar_le hH
  let Hn : ℕ → ℝ≥0 → Ω → ℝ := fun n s ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then H s ω else 0
  have hHn_loc (n : ℕ) : LocallyBrownianIntegrable ℱ P (Hn n) :=
    hH.ite_le (hτ_loc.isStoppingTime n)
  have hW_bm : IsBrownianReal W P := ⟨hW.toIsPreBrownianReal, hc⟩
  have hae_Y : AEMeasurable (continuousPathMap T (girsanovDrift W H T)) P :=
    aemeasurable_continuousPathMap
      (fun t _ ↦ (((stronglyAdapted_girsanovDrift
        (fun u ↦ (hW.adapted u).stronglyMeasurable) hH.isStronglyPredictable T) t).mono
        (ℱ.le t)).measurable.aemeasurable)
      ((ae_continuous_girsanovDrift hc hH T).mono fun _ h ↦ h.continuousOn)
  refine Measure.AbsolutelyContinuous.mk fun A hA hWA ↦ ?_
  rw [continuousPathLaw_def, Measure.map_apply_of_aemeasurable hae_Y hA]
  have hPn_zero (n : ℕ) : P (continuousPathMap T (girsanovDrift W (Hn n) T) ⁻¹' A) = 0 := by
    have hmart_full := hW.martingale_stochasticExp_of_itoQuadVar_le hc (hHn_loc n)
      fun t ↦ (hτ_qv n).mono fun ω hω ↦ hω t
    have hmart_min := (hW.martingale_stochasticExp_min_iff_integral_eq_one hc (hHn_loc n) T).mpr
      (hmart_full.2.1 T)
    obtain ⟨_, hQP, hPQ, _⟩ := hW.isFilteredPreBrownianReal_girsanovDrift hc (hHn_loc n) hmart_min
    have hWn_bm : IsBrownianReal (girsanovDrift W (Hn n) T)
        (girsanovMeasure P (hW.stochasticExp (Hn n)) T) :=
      hW.isBrownianReal_girsanovDrift hc (hHn_loc n) hmart_min
    have hae_Wn_P : AEMeasurable (continuousPathMap T (girsanovDrift W (Hn n) T)) P :=
      aemeasurable_continuousPathMap
        (fun t _ ↦ (((stronglyAdapted_girsanovDrift
          (fun u ↦ (hW.adapted u).stronglyMeasurable) (hHn_loc n).isStronglyPredictable T) t).mono
          (ℱ.le t)).measurable.aemeasurable)
        ((ae_continuous_girsanovDrift hc (hHn_loc n) T).mono fun _ h ↦ h.continuousOn)
    have hQn_A : girsanovMeasure P (hW.stochasticExp (Hn n)) T
        (continuousPathMap T (girsanovDrift W (Hn n) T) ⁻¹' A) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable (hae_Wn_P.mono_ac hQP) hA, ← continuousPathLaw_def,
        continuousPathLaw_eq_of_isBrownianReal hWn_bm hW_bm T]
      exact hWA
    exact hPQ hQn_A
  have hcover : ∀ᵐ ω ∂P, ω ∈ continuousPathMap T (girsanovDrift W H T) ⁻¹' A →
      ω ∈ ⋃ n : ℕ, continuousPathMap T (girsanovDrift W (Hn n) T) ⁻¹' A := by
    filter_upwards [hτ_loc.tendsto_top] with ω htop hmem
    obtain ⟨n, hn⟩ := (htop.eventually (isOpen_Ioi.mem_nhds (WithTop.coe_lt_top T))).exists
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    have hfun : (fun u : Set.Icc (0 : ℝ≥0) T ↦ girsanovDrift W (Hn n) T u.1 ω) =
        fun u ↦ girsanovDrift W H T u.1 ω := by
      ext u
      simp only [girsanovDrift_apply]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hs_le : (s : WithTop ℝ≥0) ≤ τ n ω :=
        (WithTop.coe_le_coe.mpr (hs.2.trans (min_le_right u.1 T))).trans hn.le
      dsimp only [Hn]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_le h]
    have hmap_eq : continuousPathMap T (girsanovDrift W (Hn n) T) ω =
        continuousPathMap T (girsanovDrift W H T) ω := by
      dsimp only [continuousPathMap]
      rw [hfun]
    simpa [hmap_eq] using hmem
  exact le_antisymm ((measure_mono_ae hcover).trans
    ((measure_iUnion_le _).trans (by simp [hPn_zero]))) bot_le

/-! ### Section 4: Non-vacuity and sharpness of the `L²(0, T)` energy condition -/

private lemma restrict_Ioc_coe_nnvolume (t : ℝ≥0) :
    (nnvolume.map ((↑) : ℝ≥0 → ℝ)).restrict (Set.Ioc (0 : ℝ) (t : ℝ)) =
      volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)) := by
  have hIoc_inter : Set.Ioc (0 : ℝ) (t : ℝ) ∩ Set.Ici 0 = Set.Ioc (0 : ℝ) (t : ℝ) :=
    Set.inter_eq_left.mpr fun _ hx ↦ hx.1.le
  rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc, hIoc_inter]

private lemma integrableOn_nnvolume_Ioc_coe_iff {f : ℝ → ℝ} {t : ℝ≥0} :
    IntegrableOn (fun s : ℝ≥0 ↦ f (s : ℝ)) (Set.Ioc 0 t) nnvolume ↔
      IntegrableOn f (Set.Ioo (0 : ℝ) (t : ℝ)) volume := by
  have hpre : (((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ)) = Set.Ioc 0 t := by ext x; simp
  have h1 := NNReal.isClosedEmbedding_coe.measurableEmbedding.integrableOn_map_iff
    (f := f) (μ := nnvolume) (s := Set.Ioc (0 : ℝ) (t : ℝ))
  rw [hpre] at h1
  refine h1.symm.trans ?_
  change Integrable f ((nnvolume.map ((↑) : ℝ≥0 → ℝ)).restrict (Set.Ioc 0 (t : ℝ))) ↔ _
  rw [restrict_Ioc_coe_nnvolume]
  exact (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).symm

private lemma integral_sq_isPreBrownianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (u : ℝ≥0) :
    Integrable (fun ω ↦ (W u ω) ^ 2) P ∧ ∫ ω, (W u ω) ^ 2 ∂P = (u : ℝ) := by
  have hlaw := hW.hasLaw_eval u
  refine ⟨(hlaw.memLp (memLp_id_gaussianReal 2)).integrable_sq, ?_⟩
  have hmap : ∫ ω, (W u ω) ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂Measure.map (W u) P :=
    (integral_map hlaw.aemeasurable (aestronglyMeasurable_id.pow 2)).symm
  rw [hmap, hlaw.map_eq]
  have hvar := variance_eq_integral (X := (id : ℝ → ℝ)) (μ := gaussianReal 0 u) aemeasurable_id
  simp only [variance_id_gaussianReal, id_eq, integral_id_gaussianReal, sub_zero] at hvar
  exact hvar.symm

private lemma singularDrift_integral_Ioc (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, (1 / 4 : ℝ) * (s : ℝ) ^ (-3 / 4 : ℝ) ∂nnvolume =
      (t : ℝ) ^ (1 / 4 : ℝ) := by
  let g : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * x ^ (-3 / 4 : ℝ)
  have hg_meas : Measurable g := measurable_const.mul (measurable_id.pow_const (-3 / 4 : ℝ))
  have hpre : (((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ)) = Set.Ioc 0 t := by ext x; simp
  have hmap : ∫ s in Set.Ioc 0 t, g (s : ℝ) ∂nnvolume =
      ∫ x in Set.Ioc (0 : ℝ) (t : ℝ), g x ∂volume := by
    rw [← hpre, ← setIntegral_map measurableSet_Ioc hg_meas.aestronglyMeasurable
      NNReal.continuous_coe.measurable.aemeasurable]
    change ∫ x, g x ∂((nnvolume.map ((↑) : ℝ≥0 → ℝ)).restrict (Set.Ioc 0 (t : ℝ))) = _
    rw [restrict_Ioc_coe_nnvolume]
  change ∫ s in Set.Ioc 0 t, g (s : ℝ) ∂nnvolume = (t : ℝ) ^ (1 / 4 : ℝ)
  rw [hmap, ← intervalIntegral.integral_of_le t.coe_nonneg]
  dsimp only [g]
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
  have hexp : (-3 / 4 : ℝ) + 1 = 1 / 4 := by norm_num
  rw [hexp, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)]
  ring

/-- **Canonical nontrivial Wiener-space witness for the Kadota–Shepp theorem**: on the glued
Wiener space `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` with natural filtration `ℱ`,
Brownian motion `W = gluedWienerProcess`, constant drift `ξ = 1`, and `X_t = W_t + t` on `[0, 1]`,
all hypotheses of `kadota_shepp_absolutelyContinuous` hold jointly with
`continuousPathLaw P 1 X ≪ continuousPathLaw P 1 W` and
`continuousPathLaw P 1 X ≠ continuousPathLaw P 1 W`. -/
theorem exists_kadota_shepp_wiener_witness :
    ∃ (mΩ : MeasurableSpace (ℕ → C(unitInterval, ℝ)))
      (P : Measure (ℕ → C(unitInterval, ℝ))) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ≥0 mΩ) (W ξ X : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ),
      Nontrivial (ℕ → C(unitInterval, ℝ)) ∧ IsFilteredPreBrownianReal ℱ W P ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧ IsProgressive ℱ ξ ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (ξ s ω) ^ 2) (Set.Ioc 0 1) nnvolume) ∧
      (∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ≥0) 1,
        X t ω = W t ω + ∫ s in Set.Ioc 0 t, ξ s ω ∂nnvolume) ∧
      continuousPathLaw P 1 X ≪ continuousPathLaw P 1 W ∧
      continuousPathLaw P 1 X ≠ continuousPathLaw P 1 W := by
  let Ω := ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := stdWienerInfinitePi
  let W : ℝ≥0 → Ω → ℝ := gluedWienerProcess
  have hmeas : ∀ t, StronglyMeasurable (W t) := fun t ↦
    (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural W hmeas
  have hW : IsFilteredPreBrownianReal ℱ W P :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) :=
    .of_forall fun ω ↦ continuous_gluedWienerProcess ω
  let ξ : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ W t ω + (t : ℝ)
  have hξ_prog : IsProgressive ℱ ξ := fun t ↦ by
    let _ : MeasurableSpace Ω := ℱ t; exact measurable_const
  have hξ_sq : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (ξ s ω) ^ 2) (Set.Ioc 0 1) nnvolume :=
    .of_forall fun _ ↦ IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
      (measurable_const.pow_const 2).aestronglyMeasurable 1 (.of_forall fun _ ↦ by simp [ξ])
  have hX_eq : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ≥0) 1,
      X t ω = W t ω + ∫ s in Set.Ioc 0 t, ξ s ω ∂nnvolume :=
    .of_forall fun ω t _ ↦ by simp [X, ξ, Measure.real_def, nnvolume_Ioc]
  have hac := kadota_shepp_absolutelyContinuous hW hc hξ_prog hξ_sq hX_eq
  have hne : continuousPathLaw P 1 X ≠ continuousPathLaw P 1 W := by
    intro heq
    let t1 : Set.Icc (0 : ℝ≥0) 1 := ⟨1, ⟨bot_le, le_rfl⟩⟩
    have hae_W : AEMeasurable (continuousPathMap 1 W) P :=
      aemeasurable_continuousPathMap (fun t _ ↦ (measurable_gluedWienerProcess t).aemeasurable)
        (.of_forall fun ω ↦ (continuous_gluedWienerProcess ω).continuousOn)
    have hae_X : AEMeasurable (continuousPathMap 1 X) P :=
      aemeasurable_continuousPathMap
        (fun t _ ↦ ((measurable_gluedWienerProcess t).add_const (t : ℝ)).aemeasurable)
        (.of_forall fun ω ↦
          ((continuous_gluedWienerProcess ω).add NNReal.continuous_coe).continuousOn)
    have hint_W1 : Integrable (W 1) P :=
      ((hW.hasLaw_eval 1).memLp (memLp_id_gaussianReal 1)).integrable le_rfl
    have hW_int : ∫ γ, γ t1 ∂continuousPathLaw P 1 W = ∫ ω, W 1 ω ∂P := by
      rw [continuousPathLaw_def,
        integral_map hae_W (ContinuousMap.measurable_eval t1).aestronglyMeasurable]
      exact integral_congr_ae (.of_forall fun ω ↦
        continuousPathMap_apply_of_continuousOn (continuous_gluedWienerProcess ω).continuousOn t1)
    have hX_int : ∫ γ, γ t1 ∂continuousPathLaw P 1 X = (∫ ω, W 1 ω ∂P) + 1 := by
      rw [continuousPathLaw_def,
        integral_map hae_X (ContinuousMap.measurable_eval t1).aestronglyMeasurable]
      have hcongr : ∫ ω, continuousPathMap 1 X ω t1 ∂P = ∫ ω, (W 1 ω + 1) ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ by
          have h := continuousPathMap_apply_of_continuousOn (X := X)
            ((continuous_gluedWienerProcess ω).add NNReal.continuous_coe).continuousOn t1
          simpa [X, t1, NNReal.coe_one] using h)
      rw [hcongr, integral_add hint_W1 (integrable_const 1), integral_const]
      simp [Measure.real_def]
    rw [heq, hW_int] at hX_int; linarith
  exact ⟨inferInstance, P, inferInstance, ℱ, W, ξ, X, inferInstance, hW, hc, hξ_prog, hξ_sq,
    hX_eq, hac, hne⟩

/-- **Sharpness of the `L²(0, T)` energy condition in the Kadota–Shepp theorem**: for any `T > 0`
and continuous Brownian motion `W` on `(Ω, P)`, the deterministic `L¹(0, T) \ L²(0, T)` drift
`ξ_s = (1 / 4) s^{-3/4}` is progressive for every filtration on `Ω`, obeys `∫_0^T |ξ_s| ds < ∞`
and `∫_0^T ξ_s^2 ds = ∞`, and gives `X_t = W_t + t^{1/4} = W_t + ∫_0^t ξ_s ds` with
`¬ (continuousPathLaw P T X ≪ continuousPathLaw P T W)`. -/
theorem exists_singular_drift_not_absolutelyContinuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hT : 0 < T) (hW : IsBrownianReal W P) :
    ∃ ξ X : ℝ≥0 → Ω → ℝ, (∀ ℱ : Filtration ℝ≥0 mΩ, IsProgressive ℱ ξ) ∧
      (∀ ω, IntegrableOn (fun s ↦ ξ s ω) (Set.Ioc 0 T) nnvolume) ∧
      (∀ ω, ¬ IntegrableOn (fun s ↦ (ξ s ω) ^ 2) (Set.Ioc 0 T) nnvolume) ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
      (∀ ω, ∀ t ∈ Set.Icc 0 T, X t ω = W t ω + ∫ s in Set.Ioc 0 t, ξ s ω ∂nnvolume) ∧
      ¬ (continuousPathLaw P T X ≪ continuousPathLaw P T W) := by
  have : IsProbabilityMeasure P := (hW.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  let g : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * x ^ (-3 / 4 : ℝ)
  let ξ : ℝ≥0 → Ω → ℝ := fun s _ ↦ g (s : ℝ)
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ W t ω + (t : ℝ) ^ (1 / 4 : ℝ)
  have hg_meas : Measurable g := measurable_const.mul (measurable_id.pow_const (-3 / 4 : ℝ))
  have hξ_prog (ℱ : Filtration ℝ≥0 mΩ) : IsProgressive ℱ ξ := fun t ↦ by
    let _ : MeasurableSpace Ω := ℱ t
    exact hg_meas.comp
      (NNReal.continuous_coe.measurable.comp (measurable_subtype_coe.comp measurable_fst))
  have hξ_L1 (ω : Ω) : IntegrableOn (fun s ↦ ξ s ω) (Set.Ioc 0 T) nnvolume :=
    integrableOn_nnvolume_Ioc_coe_iff.mpr
      (((intervalIntegral.integrableOn_Ioo_rpow_iff hT_pos).mpr (by norm_num)).const_mul _)
  have hξ_not_L2 (ω : Ω) : ¬ IntegrableOn (fun s ↦ (ξ s ω) ^ 2) (Set.Ioc 0 T) nnvolume := by
    intro hsq
    have h1 : IntegrableOn (fun x ↦ 16 * (g x) ^ 2) (Set.Ioo (0 : ℝ) (T : ℝ)) volume :=
      ((integrableOn_nnvolume_Ioc_coe_iff (f := fun x ↦ (g x) ^ 2)).mp hsq).const_mul 16
    have h2 : IntegrableOn (fun x : ℝ ↦ x ^ (-3 / 2 : ℝ)) (Set.Ioo (0 : ℝ) (T : ℝ)) volume :=
      h1.congr_fun (fun x hx ↦ by
        have hpow : (x ^ (-3 / 4 : ℝ)) ^ (2 : ℕ) = x ^ (-3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]; norm_num
        dsimp only [g]; linear_combination hpow) measurableSet_Ioo
    linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff hT_pos).mp h2]
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) :=
    hW.cont.mono fun _ hω ↦ hω.add (NNReal.continuous_coe.rpow_const fun _ ↦ Or.inr (by norm_num))
  have hX_eq (ω : Ω) (t : ℝ≥0) (_ : t ∈ Set.Icc 0 T) :
      X t ω = W t ω + ∫ s in Set.Ioc 0 t, ξ s ω ∂nnvolume := by
    dsimp only [X, ξ, g]; rw [singularDrift_integral_Ioc]
  refine ⟨ξ, X, hξ_prog, hξ_L1, hξ_not_L2, hX_cont, hX_eq, ?_⟩
  let tn (n : ℕ) : Set.Icc (0 : ℝ≥0) T :=
    ⟨(((2 : ℝ≥0) ^ n)⁻¹) ^ 4 * T, ⟨bot_le, mul_le_of_le_one_left bot_le
      (pow_le_one₀ bot_le (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))))⟩⟩
  let cn (n : ℕ) : ℝ := (T : ℝ) ^ (-1 / 4 : ℝ) * (2 : ℝ) ^ n
  let Zn (n : ℕ) (γ : C(Set.Icc (0 : ℝ≥0) T, ℝ)) : ℝ := cn n * γ (tn n)
  let En (n : ℕ) : Set C(Set.Icc (0 : ℝ≥0) T, ℝ) := {γ | (1 / 2 : ℝ) ≤ |Zn n γ|}
  let A : Set C(Set.Icc (0 : ℝ≥0) T, ℝ) := limsup En atTop
  have hEn_meas (n : ℕ) : MeasurableSet (En n) := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (measurable_const.mul (ContinuousMap.measurable_eval (tn n))))
  have hA_meas : MeasurableSet A := MeasurableSet.measurableSet_limsup hEn_meas
  have hae_W : AEMeasurable (continuousPathMap T W) P :=
    aemeasurable_continuousPathMap (fun u _ ↦ (hW.toIsPreBrownianReal.hasLaw_eval u).aemeasurable)
      (hW.cont.mono fun _ h ↦ h.continuousOn)
  have hae_X : AEMeasurable (continuousPathMap T X) P :=
    aemeasurable_continuousPathMap
      (fun u _ ↦ ((hW.toIsPreBrownianReal.hasLaw_eval u).aemeasurable.add_const _))
      (hX_cont.mono fun _ h ↦ h.continuousOn)
  let C : ℝ := ((T : ℝ) ^ (-1 / 4 : ℝ)) ^ 2 * (T : ℝ)
  have hC_nonneg : 0 ≤ C := mul_nonneg (sq_nonneg _) T.coe_nonneg
  have hEn_bound (n : ℕ) :
      continuousPathLaw P T W (En n) ≤ ENNReal.ofReal ((4 * C) * (1 / 4 : ℝ) ^ n) := by
    let fn : Ω → ℝ := fun ω ↦ (cn n * W (tn n).1 ω) ^ 2
    let Sn : Set Ω := {ω | (1 / 4 : ℝ) ≤ fn ω}
    have hsub : continuousPathLaw P T W (En n) ≤ P Sn := by
      rw [continuousPathLaw_def, Measure.map_apply_of_aemeasurable hae_W (hEn_meas n)]
      refine measure_mono_ae (hW.cont.mono fun ω hω hmem ↦ ?_)
      have hev := continuousPathMap_apply_of_continuousOn hω.continuousOn (tn n)
      have habs : (1 / 2 : ℝ) ≤ |cn n * W (tn n).1 ω| := by
        simpa only [En, Zn, Set.mem_preimage, Set.mem_ofPred_eq, hev] using hmem
      change (1 / 4 : ℝ) ≤ (cn n * W (tn n).1 ω) ^ 2
      nlinarith [sq_abs (cn n * W (tn n).1 ω)]
    obtain ⟨hW_int, hW_sq⟩ := integral_sq_isPreBrownianReal hW.toIsPreBrownianReal (tn n).1
    have hfn_eq : fn = fun ω ↦ (cn n) ^ 2 * (W (tn n).1 ω) ^ 2 := by ext ω; ring
    have hfn_int : Integrable fn P := hfn_eq ▸ hW_int.const_mul _
    have hfn_mean : ∫ ω, fn ω ∂P = C * (1 / 4 : ℝ) ^ n := by
      rw [hfn_eq, integral_const_mul, hW_sq]
      have htn_coe : ((tn n).1 : ℝ) = (((2 : ℝ) ^ n)⁻¹) ^ 4 * (T : ℝ) := by
        dsimp only [tn]; push_cast; rfl
      rw [htn_coe]; dsimp only [cn, C]
      have hgeom : ((2 : ℝ) ^ n) ^ 2 * (((2 : ℝ) ^ n)⁻¹) ^ 4 = (1 / 4 : ℝ) ^ n := by
        rw [inv_pow, ← pow_mul', ← pow_mul', pow_mul, pow_mul, ← inv_pow, ← mul_pow]; norm_num
      linear_combination (((T : ℝ) ^ (-1 / 4 : ℝ)) ^ 2 * (T : ℝ)) * hgeom
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun ω ↦ sq_nonneg (cn n * W (tn n).1 ω)) hfn_int (1 / 4 : ℝ)
    rw [hfn_mean] at hmarkov
    have hP_Sn : P Sn = ENNReal.ofReal (P.real Sn) := by
      rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P Sn)]
    exact hsub.trans (hP_Sn ▸ ENNReal.ofReal_le_ofReal (by linarith))
  have hsum : Summable (fun n : ℕ ↦ (4 * C) * (1 / 4 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (4 * C)
  have htsum_lt : ∑' n, continuousPathLaw P T W (En n) < ⊤ :=
    (tsum_le_tsum hEn_bound).trans_lt (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum]
      exact ENNReal.ofReal_lt_top)
  have hWA : continuousPathLaw P T W A = 0 := measure_limsup_atTop_eq_zero htsum_lt.ne
  have hW_notA : ∀ᵐ ω ∂P, continuousPathMap T W ω ∉ A := by
    have hset : {ω | ¬ continuousPathMap T W ω ∉ A} = continuousPathMap T W ⁻¹' A := by
      ext ω; simp
    rw [ae_iff, hset, ← Measure.map_apply_of_aemeasurable hae_W hA_meas, ← continuousPathLaw_def]
    exact hWA
  have htn_quarter (n : ℕ) : cn n * ((tn n).1 : ℝ) ^ (1 / 4 : ℝ) = 1 := by
    let b : ℝ := ((2 : ℝ) ^ n)⁻¹
    have hb_pos : 0 < b := by positivity
    have htn_coe : ((tn n).1 : ℝ) = b ^ (4 : ℕ) * (T : ℝ) := by dsimp only [tn, b]; push_cast; rfl
    have hrpow : (b ^ (4 : ℕ) * (T : ℝ)) ^ (1 / 4 : ℝ) = b * (T : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by positivity) T.coe_nonneg, ← Real.rpow_natCast,
        ← Real.rpow_mul hb_pos.le]; norm_num
    have hT_mul : (T : ℝ) ^ (-1 / 4 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hT_pos]; norm_num
    have hb_mul : (2 : ℝ) ^ n * b = 1 := mul_inv_cancel₀ (by positivity)
    rw [htn_coe, hrpow]; dsimp only [cn]
    linear_combination ((T : ℝ) ^ (-1 / 4 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ)) * hb_mul + hT_mul
  have hX_memA : ∀ᵐ ω ∂P, continuousPathMap T X ω ∈ A := by
    filter_upwards [hW.cont, hX_cont, hW_notA] with ω hWc hXc hnotA
    rw [mem_limsup_iff_frequently_mem, Filter.not_frequently] at hnotA
    refine mem_limsup_iff_frequently_mem.mpr
      (Filter.Eventually.frequently (hnotA.mono fun n hn ↦ ?_))
    have hlt : |Zn n (continuousPathMap T W ω)| < 1 / 2 := lt_of_not_ge hn
    have hZX : Zn n (continuousPathMap T X ω) = Zn n (continuousPathMap T W ω) + 1 := by
      dsimp only [Zn, X]
      rw [continuousPathMap_apply_of_continuousOn hXc.continuousOn (tn n),
        continuousPathMap_apply_of_continuousOn hWc.continuousOn (tn n), mul_add, htn_quarter n]
    change (1 / 2 : ℝ) ≤ |Zn n (continuousPathMap T X ω)|
    rw [hZX]; exact le_trans (by linarith [(abs_lt.mp hlt).1]) (le_abs_self _)
  intro hac
  have hX_notA : ∀ᵐ ω ∂P, continuousPathMap T X ω ∉ A := by
    have hset : {ω | ¬ continuousPathMap T X ω ∉ A} = continuousPathMap T X ⁻¹' A := by
      ext ω; simp
    rw [ae_iff, hset, ← Measure.map_apply_of_aemeasurable hae_X hA_meas, ← continuousPathLaw_def]
    exact hac hWA
  have hfalse : ∀ᵐ _ : Ω ∂P, False := by
    filter_upwards [hX_memA, hX_notA] with _ h1 h2 using h2 h1
  exact absurd (ae_iff.mp hfalse) (by simp)

end ProbabilityTheory
