module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.HighDimensional.MinimaxRisk
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Le Cam, Fano, and Assouad KL/Hellinger Minimax Lower Bounds

This module develops unified subset-restricted minimax risk (`minimaxRiskENNReal` and
`minimaxRisk`) and information-theoretic minimax lower bounds:

1. **Minimax risk and semimetric loss separation**: `minimaxRiskENNReal`, `minimaxRisk`,
   estimator upper bounds, the bridge to `ProbabilityTheory.minimaxRisk`, and
   `isLossSeparated_of_isSemimetric`.
2. **Le Cam, Fano, and Assouad minimax lower bounds**:
   - `leCam_kl_minimaxLowerBound`: two-point KL lower bound via Pinsker's inequality.
   - `fano_kl_minimaxLowerBound`: multi-point KL lower bound via the variational Fano inequality.
   - `assouad_tvHamming_minimaxLowerBound`, `assouad_klHamming_minimaxLowerBound`, and
     `assouad_hellingerHamming_minimaxLowerBound`: hypercube Hamming lower bounds under total
     variation, Kullback–Leibler divergence, and squared Hellinger distance.
   - `fanoAssouad_klHamming_minimaxLowerBound` and
     `fanoAssouad_klHamming_minimaxLowerBound_real`: unified extended-real and finite real forms.
3. **Sharpness witnesses**: `exists_minimaxRisk_pos_and_zero_witness` exhibits a concrete
   non-degenerate two-point Gaussian location model with strictly positive minimax risk under unit
   noise variance and zero minimax risk under noiseless observations.

All results are verified under standard Lean axioms.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal BigOperators

namespace Statistics.SnellQuantileLassoMinimax

section MinimaxLowerBounds

/-- Extended-real minimax risk over measurable estimators `θHat : Z → Θ` on a model `Θ₀`. -/
def minimaxRiskENNReal {Θ Z : Type*} [MeasurableSpace Z] (Θ₀ : Set Θ) (P : Θ → Measure Z)
    (L : Θ → Θ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (θHat : Z → Θ) (_ : ∀ θ ∈ Θ₀, Measurable fun z ↦ L θ (θHat z)),
    ⨆ θ ∈ Θ₀, ∫⁻ z, L θ (θHat z) ∂P θ

/-- Definitional unfolding of `minimaxRiskENNReal`. -/
theorem minimaxRiskENNReal_def {Θ Z : Type*} [MeasurableSpace Z] (Θ₀ : Set Θ)
    (P : Θ → Measure Z) (L : Θ → Θ → ℝ≥0∞) : minimaxRiskENNReal Θ₀ P L =
      ⨅ (θHat : Z → Θ) (_ : ∀ θ ∈ Θ₀, Measurable fun z ↦ L θ (θHat z)),
        ⨆ θ ∈ Θ₀, ∫⁻ z, L θ (θHat z) ∂P θ := by rfl

/-- Real-valued minimax risk obtained from `minimaxRiskENNReal`. -/
def minimaxRisk {Θ Z : Type*} [MeasurableSpace Z] (Θ₀ : Set Θ) (P : Θ → Measure Z)
    (L : Θ → Θ → ℝ≥0∞) : ℝ := (minimaxRiskENNReal Θ₀ P L).toReal

/-- Definitional unfolding of `minimaxRisk`. -/
theorem minimaxRisk_def {Θ Z : Type*} [MeasurableSpace Z] (Θ₀ : Set Θ) (P : Θ → Measure Z)
    (L : Θ → Θ → ℝ≥0∞) : minimaxRisk Θ₀ P L = (minimaxRiskENNReal Θ₀ P L).toReal := by rfl

/-- Lower-bound characterization for `minimaxRiskENNReal`. -/
theorem le_minimaxRiskENNReal_iff {Θ Z : Type*} [MeasurableSpace Z] {Θ₀ : Set Θ}
    {P : Θ → Measure Z} {L : Θ → Θ → ℝ≥0∞} {B : ℝ≥0∞} :
    B ≤ minimaxRiskENNReal Θ₀ P L ↔ ∀ (θHat : Z → Θ),
      (∀ θ ∈ Θ₀, Measurable fun z ↦ L θ (θHat z)) → B ≤ ⨆ θ ∈ Θ₀, ∫⁻ z, L θ (θHat z) ∂P θ := by
  simp only [minimaxRiskENNReal_def, le_iInf_iff]

/-- Any admissible estimator upper-bounds `minimaxRiskENNReal` by its worst-case risk. -/
theorem minimaxRiskENNReal_le_of_estimator {Θ Z : Type*} [MeasurableSpace Z] {Θ₀ : Set Θ}
    {P : Θ → Measure Z} {L : Θ → Θ → ℝ≥0∞} (θHat : Z → Θ)
    (hmeas : ∀ θ ∈ Θ₀, Measurable fun z ↦ L θ (θHat z)) :
    minimaxRiskENNReal Θ₀ P L ≤ ⨆ θ ∈ Θ₀, ∫⁻ z, L θ (θHat z) ∂P θ :=
  iInf₂_le θHat hmeas

/-- Any admissible estimator whose worst-case risk is at most `ENNReal.ofReal M` yields
`minimaxRisk Θ₀ P L ≤ M`. -/
theorem minimaxRisk_le_of_estimator {Θ Z : Type*} [MeasurableSpace Z] {Θ₀ : Set Θ}
    {P : Θ → Measure Z} {L : Θ → Θ → ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M) (θHat : Z → Θ)
    (hmeas : ∀ θ ∈ Θ₀, Measurable fun z ↦ L θ (θHat z))
    (hbound : ∀ θ ∈ Θ₀, ∫⁻ z, L θ (θHat z) ∂P θ ≤ ENNReal.ofReal M) :
    minimaxRisk Θ₀ P L ≤ M :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((minimaxRiskENNReal_le_of_estimator θHat hmeas).trans
    (iSup₂_le hbound))).trans_eq (ENNReal.toReal_ofReal hM)

/-- Deterministic-estimator upper bound for `ProbabilityTheory.minimaxRisk`. -/
theorem probabilityTheory_minimaxRisk_le_of_estimator {Θ Z : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Z] (L : Θ → Θ → ℝ≥0∞) (P : Kernel Θ Z)
    (θHat : Z → Θ) (hθHat : Measurable θHat) (hL : ∀ θ, Measurable (L θ)) :
    ProbabilityTheory.minimaxRisk L P ≤ ⨆ θ, ∫⁻ z, L θ (θHat z) ∂P θ := by
  refine (ProbabilityTheory.minimaxRisk_le_iSup_estimatorRisk L P
    (Kernel.deterministic θHat hθHat)).trans (iSup_mono fun θ ↦ ?_)
  rw [ProbabilityTheory.estimatorRisk_def, Kernel.deterministic_comp_eq_map,
    Kernel.map_apply _ hθHat, lintegral_map (hL θ) hθHat]

private lemma lintegral_finset_sum_meas {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Loss separation from a `2 * s`-separated pair under a symmetric triangle-inequality distance
and monotone loss profile. -/
lemma isLossSeparated_of_isSemimetric {Θ : Type*} {d : Θ → Θ → ℝ} {Φ : ℝ → ℝ}
    {L : Θ → Θ → ℝ≥0∞} (hd_symm : ∀ a b, d a b = d b a)
    (hd_tri : ∀ a b c, d a c ≤ d a b + d b c) (hΦ : MonotoneOn Φ (Set.Ici 0)) {s : ℝ}
    (hs : 0 ≤ s) (hL : ∀ θ₁ θ₂, ENNReal.ofReal (Φ (d θ₁ θ₂)) ≤ L θ₁ θ₂) {θ₀ θ₁ : Θ}
    (hsep : 2 * s ≤ d θ₀ θ₁) : ∀ θ, ENNReal.ofReal (Φ s) ≤ max (L θ₀ θ) (L θ₁ θ) := by
  intro θ
  have htri : 2 * s ≤ d θ₀ θ + d θ₁ θ :=
    hsep.trans <| (hd_tri θ₀ θ θ₁).trans_eq (by rw [hd_symm θ θ₁])
  rcases le_total s (d θ₀ θ) with h0 | _
  · exact le_max_of_le_left <|
      (ENNReal.ofReal_le_ofReal (hΦ hs (hs.trans h0) h0)).trans (hL θ₀ θ)
  · have h1 : s ≤ d θ₁ θ := by linarith
    exact le_max_of_le_right <|
      (ENNReal.ofReal_le_ofReal (hΦ hs (hs.trans h1) h1)).trans (hL θ₁ θ)

private lemma markov_sublevel_le {Z : Type*} [MeasurableSpace Z] (P : Measure Z) {s : Set Z}
    (hs : MeasurableSet s) {g : Z → ℝ≥0∞} {r : ℝ} (hle : ∀ z ∈ s, ENNReal.ofReal r ≤ g z) :
    ENNReal.ofReal r * P s ≤ ∫⁻ z, g z ∂P :=
  calc ENNReal.ofReal r * P s = ∫⁻ _ in s, ENNReal.ofReal r ∂P := by rw [setLIntegral_const]
    _ ≤ ∫⁻ z in s, g z ∂P := setLIntegral_mono' hs hle
    _ ≤ ∫⁻ z, g z ∂P := setLIntegral_le_lintegral _ _

/-- Le Cam two-point KL minimax lower bound for `minimaxRiskENNReal`. -/
theorem leCam_kl_minimaxLowerBound {Θ Z : Type*} [MeasurableSpace Z] {Θ₀ : Set Θ}
    {P : Θ → Measure Z} {L : Θ → Θ → ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r) {θ₀ θ₁ : Θ} (h0 : θ₀ ∈ Θ₀)
    (h1 : θ₁ ∈ Θ₀) [IsProbabilityMeasure (P θ₀)] [IsProbabilityMeasure (P θ₁)]
    (hsep : ∀ θ, ENNReal.ofReal r ≤ max (L θ₀ θ) (L θ₁ θ)) :
    ENNReal.ofReal (r / 2) * ((1 : ℝ≥0∞) - (klDiv (P θ₀) (P θ₁) / 2) ^ (1 / 2 : ℝ)) ≤
      minimaxRiskENNReal Θ₀ P L := by
  refine le_minimaxRiskENNReal_iff.mpr fun θHat hmeas ↦ ?_
  let A : Set Z := {z | L θ₀ (θHat z) < ENNReal.ofReal r}
  have hAm : MeasurableSet A := (hmeas θ₀ h0) measurableSet_Iio
  have hP0 : ENNReal.ofReal r * P θ₀ Aᶜ ≤ ⨆ θ ∈ Θ₀, ∫⁻ z, L θ (θHat z) ∂P θ :=
    (markov_sublevel_le (P θ₀) hAm.compl fun _ hz ↦ not_lt.mp hz).trans
      (le_iSup₂ (f := fun θ _ ↦ ∫⁻ z, L θ (θHat z) ∂P θ) θ₀ h0)
  have hP1 : ENNReal.ofReal r * P θ₁ A ≤ ⨆ θ ∈ Θ₀, ∫⁻ z, L θ (θHat z) ∂P θ :=
    (markov_sublevel_le (P θ₁) hAm fun z hz ↦
      (le_max_iff.mp (hsep (θHat z))).resolve_left (not_le.mpr hz)).trans
      (le_iSup₂ (f := fun θ _ ↦ ∫⁻ z, L θ (θHat z) ∂P θ) θ₁ h1)
  by_cases hkl : klDiv (P θ₀) (P θ₁) = ⊤
  · rw [hkl, ProbabilityTheory.one_sub_div_two_rpow_half_top, mul_zero]; exact bot_le
  · have hto := ENNReal.toReal_mono hkl (TauCeti.two_mul_sq_measureReal_sub_le_klDiv hAm)
    rw [ENNReal.toReal_ofReal (by positivity)] at hto
    have htv : |(P θ₀).real A - (P θ₁).real A| ≤ Real.sqrt ((klDiv (P θ₀) (P θ₁)).toReal / 2) :=
      abs_le.mpr (abs_le_of_sq_le_sq'
        ((by linarith : ((P θ₀).real A - (P θ₁).real A) ^ 2 ≤ _).trans_eq
          (Real.sq_sqrt (by positivity)).symm) (Real.sqrt_nonneg _))
    have havg : 1 - Real.sqrt ((klDiv (P θ₀) (P θ₁)).toReal / 2) ≤
        (P θ₀).real Aᶜ + (P θ₁).real A := by
      rw [measureReal_compl hAm, probReal_univ]; linarith [(abs_le.mp htv).2]
    have hsum : ENNReal.ofReal (r * max (1 - Real.sqrt ((klDiv (P θ₀) (P θ₁)).toReal / 2)) 0) ≤
        2 * ⨆ θ ∈ Θ₀, ∫⁻ z, L θ (θHat z) ∂P θ := by
      have h2 := add_le_add hP0 hP1
      rw [← mul_add, ← ENNReal.ofReal_toReal (measure_ne_top (P θ₀) Aᶜ),
        ← ENNReal.ofReal_toReal (measure_ne_top (P θ₁) A), ← measureReal_def, ← measureReal_def,
        ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg, ← ENNReal.ofReal_mul hr] at h2
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h2.trans_eq (two_mul _).symm)
      rcases max_cases (1 - Real.sqrt ((klDiv (P θ₀) (P θ₁)).toReal / 2)) 0 with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; exact mul_le_mul_of_nonneg_left havg hr
      · rw [hm, mul_zero]; positivity
    rw [ProbabilityTheory.one_sub_div_two_rpow_half_eq_ofReal hkl,
      ← ENNReal.ofReal_mul (by positivity),
      show r / 2 * max (1 - Real.sqrt ((klDiv (P θ₀) (P θ₁)).toReal / 2)) 0 =
        (r * max (1 - Real.sqrt ((klDiv (P θ₀) (P θ₁)).toReal / 2)) 0) / 2 by ring,
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    exact ENNReal.div_le_of_le_mul <| hsum.trans_eq (mul_comm _ _)

/-- Fano KL minimax lower bound for `minimaxRiskENNReal`. -/
theorem fano_kl_minimaxLowerBound {Θ Z : Type*} [MeasurableSpace Z] {Θ₀ : Set Θ}
    {P : Θ → Measure Z} {L : Θ → Θ → ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r) {S : Finset Θ}
    (hS_sub : (S : Set Θ) ⊆ Θ₀) (hS : 2 ≤ S.card)
    (hsep : ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, θ₁ ≠ θ₂ → ∀ θ, ENNReal.ofReal r ≤ max (L θ₁ θ) (L θ₂ θ))
    (Q : Measure Z) [IsProbabilityMeasure Q] (hP : ∀ θ ∈ S, IsProbabilityMeasure (P θ))
    (hkl : ∀ θ ∈ S, klDiv (P θ) Q ≠ ⊤) :
    ENNReal.ofReal (r * max (1 - ((∑ θ ∈ S, (klDiv (P θ) Q).toReal) / S.card + Real.log 2) /
      Real.log S.card) 0) ≤ minimaxRiskENNReal Θ₀ P L := by
  refine le_minimaxRiskENNReal_iff.mpr fun θHat hmeas ↦ ?_
  let A : Θ → Set Z := fun θ ↦ {z | L θ (θHat z) < ENNReal.ofReal r}
  have hAm : ∀ θ ∈ S, MeasurableSet (A θ) := fun θ hθ ↦ (hmeas θ (hS_sub hθ)) measurableSet_Iio
  have hdisj : (S : Set Θ).PairwiseDisjoint A := fun θ₁ h₁ θ₂ h₂ hne ↦
    Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ not_le.mpr (max_lt hz₁ hz₂) (hsep θ₁ h₁ θ₂ h₂ hne _)
  have hfano := InformationTheory.one_sub_avg_klDiv_add_log_two_div_log_le hS hdisj hAm hP Q hkl
  have hcompl_eq : 1 - (∑ θ ∈ S, (P θ).real (A θ)) / S.card =
      (∑ θ ∈ S, (P θ).real (A θ)ᶜ) / S.card := by
    have hS_pos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_c : ∑ θ ∈ S, (P θ).real (A θ)ᶜ = (S.card : ℝ) - ∑ θ ∈ S, (P θ).real (A θ) := by
      have : ∀ θ ∈ S, (P θ).real (A θ)ᶜ = 1 - (P θ).real (A θ) := fun θ hθ ↦ by
        have := hP θ hθ; rw [measureReal_compl (hAm θ hθ), probReal_univ]
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    rw [hsum_c]; field_simp [hS_pos]
  rw [hcompl_eq] at hfano
  have hsum_enn : ENNReal.ofReal (r * ∑ θ ∈ S, (P θ).real (A θ)ᶜ) ≤
      (S.card : ℝ≥0∞) * ⨆ θ' ∈ Θ₀, ∫⁻ z, L θ' (θHat z) ∂P θ' := by
    rw [ENNReal.ofReal_mul hr, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg,
      Finset.mul_sum]
    calc ∑ θ ∈ S, ENNReal.ofReal r * ENNReal.ofReal ((P θ).real (A θ)ᶜ)
        = ∑ θ ∈ S, ENNReal.ofReal r * P θ (A θ)ᶜ := Finset.sum_congr rfl fun θ hθ ↦ by
            have := hP θ hθ; rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ∑ _θ ∈ S, ⨆ θ' ∈ Θ₀, ∫⁻ z, L θ' (θHat z) ∂P θ' := Finset.sum_le_sum fun θ hθ ↦
            (markov_sublevel_le (P θ) (hAm θ hθ).compl fun _ hz ↦ not_lt.mp hz).trans
              (le_iSup₂ (f := fun θ' _ ↦ ∫⁻ z, L θ' (θHat z) ∂P θ') θ (hS_sub hθ))
      _ = (S.card : ℝ≥0∞) * ⨆ θ' ∈ Θ₀, ∫⁻ z, L θ' (θHat z) ∂P θ' := by simp
  have hdiv : ENNReal.ofReal (r * ((∑ θ ∈ S, (P θ).real (A θ)ᶜ) / S.card)) ≤
      ⨆ θ' ∈ Θ₀, ∫⁻ z, L θ' (θHat z) ∂P θ' := by
    rw [show r * ((∑ θ ∈ S, (P θ).real (A θ)ᶜ) / S.card) =
        (r * ∑ θ ∈ S, (P θ).real (A θ)ᶜ) / S.card by ring,
      ENNReal.ofReal_div_of_pos (by exact_mod_cast (by omega : 0 < S.card)),
      show ENNReal.ofReal (S.card : ℝ) = (S.card : ℝ≥0∞) by simp]
    exact ENNReal.div_le_of_le_mul <| hsum_enn.trans_eq (mul_comm _ _)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hdiv
  rcases max_cases (1 - ((∑ θ ∈ S, (klDiv (P θ) Q).toReal) / S.card + Real.log 2) /
      Real.log S.card) 0 with ⟨hmx, _⟩ | ⟨hmx, _⟩
  · rw [hmx]; exact mul_le_mul_of_nonneg_left hfano hr
  · rw [hmx, mul_zero]
    exact mul_nonneg hr
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (by positivity))

private lemma hypercube_flip_sum_bij {M : Type*} [AddCommMonoid M] {m : ℕ} (j : Fin m)
    (φ : (Fin m → Bool) → M) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin m → Bool ↦ u j = true), φ u =
      ∑ u ∈ Finset.univ.filter (fun u : Fin m → Bool ↦ u j = false), φ (hypercubeFlip u j) :=
  Finset.sum_bij (fun u _ ↦ hypercubeFlip u j)
    (fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [hypercubeFlip_self, hu]; rfl)
    (fun _ _ _ _ h ↦ (hypercubeFlip_involutive j).injective h)
    (fun v hv ↦ ⟨hypercubeFlip v j, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [hypercubeFlip_self, hv]; rfl, hypercubeFlip_hypercubeFlip v j⟩)
    (fun _ _ ↦ by rw [hypercubeFlip_hypercubeFlip])

/-- Assouad hypercube TV minimax lower bound for `minimaxRiskENNReal`. -/
theorem assouad_tvHamming_minimaxLowerBound {Θ Z : Type*} [MeasurableSpace Z] {Θ₀ : Set Θ}
    {P : Θ → Measure Z} {L : Θ → Θ → ℝ≥0∞} {m : ℕ} {θ : (Fin m → Bool) → Θ}
    (hmem : ∀ u, θ u ∈ Θ₀) (hP : ∀ u, IsProbabilityMeasure (P (θ u)))
    (ℓCoord : Fin m → Bool → Θ → ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r)
    (hdecomp : ∀ u θ', ∑ j : Fin m, ℓCoord j (u j) θ' ≤ L (θ u) θ')
    (hsep : ∀ j θ', ENNReal.ofReal r ≤ max (ℓCoord j false θ') (ℓCoord j true θ'))
    (hmeas : ∀ (θHat : Z → Θ), (∀ t ∈ Θ₀, Measurable fun z ↦ L t (θHat z)) →
      ∀ j : Fin m, Measurable fun z ↦ ℓCoord j false (θHat z)) {τ : ℝ}
    (htv : ∀ (j : Fin m) (u : Fin m → Bool), u j = false → ∀ (s : Set Z),
      MeasurableSet s → |(P (θ u)).real s - (P (θ (hypercubeFlip u j))).real s| ≤ τ) :
    ENNReal.ofReal ((m : ℝ) * r / 2 * max (1 - τ) 0) ≤ minimaxRiskENNReal Θ₀ P L := by
  refine le_minimaxRiskENNReal_iff.mpr fun θHat hθmeas ↦ ?_
  by_cases hm0 : m = 0; · subst hm0; simp
  let R : ℝ≥0∞ := ⨆ t ∈ Θ₀, ∫⁻ z, L t (θHat z) ∂P t
  let A : Fin m → Set Z := fun j ↦ {z | ℓCoord j false (θHat z) < ENNReal.ofReal r}
  have hAm : ∀ j, MeasurableSet (A j) := fun j ↦ (hmeas θHat hθmeas j) measurableSet_Iio
  let g : Fin m → Bool → Z → ℝ≥0∞ := fun j b z ↦
    if b then (A j).indicator (fun _ ↦ ENNReal.ofReal r) z
    else (A j)ᶜ.indicator (fun _ ↦ ENNReal.ofReal r) z
  have hg_meas : ∀ j b, Measurable (g j b) := fun j b ↦ by
    cases b <;> dsimp only [g] <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact measurable_const.indicator (hAm j).compl
    · exact measurable_const.indicator (hAm j)
  have hg_le : ∀ (j : Fin m) (u : Fin m → Bool) z, g j (u j) z ≤ ℓCoord j (u j) (θHat z) := by
    intro j u z; cases hu : u j <;> dsimp only [g] <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · by_cases hz : z ∈ A j
      · simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz)]
      · simp only [Set.indicator_of_mem (Set.mem_compl hz)]; exact not_lt.mp hz
    · by_cases hz : z ∈ A j
      · simp only [Set.indicator_of_mem hz]
        exact (le_max_iff.mp (hsep j (θHat z))).resolve_left (not_le.mpr hz)
      · simp [Set.indicator_of_notMem hz]
  have hg_int : ∀ (j : Fin m) (u : Fin m → Bool), ∫⁻ z, g j (u j) z ∂P (θ u) =
      ENNReal.ofReal (r * (if u j then (P (θ u)).real (A j) else (P (θ u)).real (A j)ᶜ)) := by
    intro j u; have := hP u
    cases hu : u j <;> dsimp only [g] <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.ofReal_mul hr]
    · rw [lintegral_indicator (hAm j).compl, setLIntegral_const,
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · rw [lintegral_indicator (hAm j), setLIntegral_const,
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  let F0 : Fin m → Finset (Fin m → Bool) := fun j ↦ Finset.univ.filter fun u ↦ u j = false
  let F1 : Fin m → Finset (Fin m → Bool) := fun j ↦ Finset.univ.filter fun u ↦ u j = true
  have hpair : ∀ j : Fin m, ENNReal.ofReal (r * (2 ^ m / 2 : ℝ) * max (1 - τ) 0) ≤
      ∑ u : Fin m → Bool, ∫⁻ z, g j (u j) z ∂P (θ u) := fun j ↦ by
    have hF1_eq : F1 j = Finset.univ.filter fun u : Fin m → Bool ↦ ¬ (u j = false) := by
      ext u; simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and]; cases u j <;> simp
    have hsplit : ∑ u : Fin m → Bool, ∫⁻ z, g j (u j) z ∂P (θ u) = ∑ u ∈ F0 j,
        (∫⁻ z, g j (u j) z ∂P (θ u) +
          ∫⁻ z, g j (hypercubeFlip u j j) z ∂P (θ (hypercubeFlip u j))) := by
      have hu_part := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin m → Bool ↦
        u j = false) (fun u ↦ ∫⁻ z, g j (u j) z ∂P (θ u))).symm
      rw [show Finset.univ.filter (fun u : Fin m → Bool ↦ ¬u j = false) = F1 j from
        hF1_eq.symm] at hu_part
      have hF1 : ∑ u ∈ F1 j, ∫⁻ z, g j (u j) z ∂P (θ u) = ∑ u ∈ F0 j,
          ∫⁻ z, g j (hypercubeFlip u j j) z ∂P (θ (hypercubeFlip u j)) := by
        dsimp only [F0, F1]; exact hypercube_flip_sum_bij j fun u ↦ ∫⁻ z, g j (u j) z ∂P (θ u)
      rw [hu_part, hF1, Finset.sum_add_distrib]
    have hcard_F0 : ((F0 j).card : ℝ) = 2 ^ m / 2 := by
      have h2 : (F0 j).card + (F1 j).card = 2 ^ m := by
        rw [hF1_eq, Finset.card_filter_add_card_filter_not]; simp
      have hce : (F1 j).card = (F0 j).card := by
        dsimp only [F0, F1]; simpa using hypercube_flip_sum_bij j fun _ ↦ (1 : ℕ)
      have : (2 : ℝ) * (F0 j).card = 2 ^ m := by exact_mod_cast (by omega : 2 * (F0 j).card = 2 ^ m)
      linarith
    have hterm : ∀ u ∈ F0 j, ENNReal.ofReal (r * max (1 - τ) 0) ≤ ∫⁻ z, g j (u j) z ∂P (θ u) +
        ∫⁻ z, g j (hypercubeFlip u j j) z ∂P (θ (hypercubeFlip u j)) := fun u hu ↦ by
      have hu0 : u j = false := (Finset.mem_filter.mp hu).2
      have hflip : hypercubeFlip u j j = true := by rw [hypercubeFlip_self, hu0]; rfl
      rw [hg_int j u, hg_int j (hypercubeFlip u j), hu0, hflip]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have := hP u; have := hP (hypercubeFlip u j); have hsub := htv j u hu0 (A j) (hAm j)
      have hge : max (1 - τ) 0 ≤
          (P (θ u)).real (A j)ᶜ + (P (θ (hypercubeFlip u j))).real (A j) := by
        rcases max_cases (1 - τ) 0 with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm, measureReal_compl (hAm j), probReal_univ]; linarith [(abs_le.mp hsub).2]
        · rw [hm]; positivity
      rw [← ENNReal.ofReal_add (mul_nonneg hr measureReal_nonneg)
        (mul_nonneg hr measureReal_nonneg), ← mul_add]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hge hr)
    rw [hsplit]
    calc ENNReal.ofReal (r * (2 ^ m / 2 : ℝ) * max (1 - τ) 0)
        = ∑ _u ∈ F0 j, ENNReal.ofReal (r * max (1 - τ) 0) := by
          rw [show r * (2 ^ m / 2 : ℝ) * max (1 - τ) 0 = (2 ^ m / 2 : ℝ) * (r * max (1 - τ) 0) by
            ring, ← hcard_F0, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]; simp
      _ ≤ _ := Finset.sum_le_sum hterm
  have htot : ENNReal.ofReal ((m : ℝ) * r * (2 ^ m / 2 : ℝ) * max (1 - τ) 0) ≤
      (2 ^ m : ℝ≥0∞) * R := calc
    ENNReal.ofReal ((m : ℝ) * r * (2 ^ m / 2 : ℝ) * max (1 - τ) 0)
        = ∑ _j : Fin m, ENNReal.ofReal (r * (2 ^ m / 2 : ℝ) * max (1 - τ) 0) := by
          rw [show (m : ℝ) * r * (2 ^ m / 2 : ℝ) * max (1 - τ) 0 =
            (m : ℝ) * (r * (2 ^ m / 2 : ℝ) * max (1 - τ) 0) by ring,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]; simp
      _ ≤ ∑ j : Fin m, ∑ u : Fin m → Bool, ∫⁻ z, g j (u j) z ∂P (θ u) :=
          Finset.sum_le_sum fun j _ ↦ hpair j
      _ = ∑ u : Fin m → Bool, ∫⁻ z, ∑ j : Fin m, g j (u j) z ∂P (θ u) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ ↦
            (lintegral_finset_sum_meas (P (θ u)) Finset.univ fun j _ ↦ hg_meas j (u j)).symm
      _ ≤ ∑ u : Fin m → Bool, ∫⁻ z, L (θ u) (θHat z) ∂P (θ u) := Finset.sum_le_sum fun u _ ↦
          lintegral_mono fun z ↦
            (Finset.sum_le_sum fun j _ ↦ hg_le j u z).trans (hdecomp u (θHat z))
      _ ≤ ∑ _u : Fin m → Bool, R := Finset.sum_le_sum fun u _ ↦
          le_iSup₂ (f := fun t _ ↦ ∫⁻ z, L t (θHat z) ∂P t) (θ u) (hmem u)
      _ = (2 ^ m : ℝ≥0∞) * R := by simp
  rw [show (m : ℝ) * r / 2 * max (1 - τ) 0 =
      ((m : ℝ) * r * (2 ^ m / 2 : ℝ) * max (1 - τ) 0) / (2 ^ m : ℝ) by
    have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h2], ENNReal.ofReal_div_of_pos (by positivity),
    show ENNReal.ofReal ((2 ^ m : ℝ)) = (2 ^ m : ℝ≥0∞) by norm_cast]
  exact ENNReal.div_le_of_le_mul <| htot.trans_eq (mul_comm _ _)

/-- Assouad hypercube KL minimax lower bound via Pinsker's inequality. -/
theorem assouad_klHamming_minimaxLowerBound {Θ Z : Type*} [MeasurableSpace Z] {Θ₀ : Set Θ}
    {P : Θ → Measure Z} {L : Θ → Θ → ℝ≥0∞} {m : ℕ} {θ : (Fin m → Bool) → Θ}
    (hmem : ∀ u, θ u ∈ Θ₀) (hP : ∀ u, IsProbabilityMeasure (P (θ u)))
    (ℓCoord : Fin m → Bool → Θ → ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r)
    (hdecomp : ∀ u θ', ∑ j : Fin m, ℓCoord j (u j) θ' ≤ L (θ u) θ')
    (hsep : ∀ j θ', ENNReal.ofReal r ≤ max (ℓCoord j false θ') (ℓCoord j true θ'))
    (hmeas : ∀ (θHat : Z → Θ), (∀ t ∈ Θ₀, Measurable fun z ↦ L t (θHat z)) →
      ∀ j : Fin m, Measurable fun z ↦ ℓCoord j false (θHat z)) {b : ℝ} (hb : 0 ≤ b)
    (hkl : ∀ (j : Fin m) (u : Fin m → Bool), u j = false →
      klDiv (P (θ u)) (P (θ (hypercubeFlip u j))) ≤ ENNReal.ofReal b) :
    ENNReal.ofReal ((m : ℝ) * r / 2 * max (1 - Real.sqrt (b / 2)) 0) ≤
      minimaxRiskENNReal Θ₀ P L := by
  refine assouad_tvHamming_minimaxLowerBound hmem hP ℓCoord hr hdecomp hsep hmeas ?_
  intro j u hu s hs; have := hP u; have := hP (hypercubeFlip u j)
  have hto := (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((TauCeti.two_mul_sq_measureReal_sub_le_klDiv hs).trans (hkl j u hu))).trans_eq
    (ENNReal.toReal_ofReal hb)
  rw [ENNReal.toReal_ofReal (by positivity)] at hto
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [Real.sq_sqrt (by positivity : 0 ≤ b / 2)])
    (Real.sqrt_nonneg _))

private lemma abs_measureReal_sub_le_half_tvDist {Z : Type*} [MeasurableSpace Z]
    {μ ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set Z} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ tvDist μ ν / 2 := by
  have heq : etvDist μ ν ≤ 2 * (etvDist μ ν / 2) := by
    rw [ENNReal.mul_div_cancel' (by simp) (by simp)]
  have hbound := (MeasureTheory.etvDist_le_two_mul_iff (by simp)).mp heq
  have hdiv_ne : etvDist μ ν / 2 ≠ ⊤ := ENNReal.div_ne_top (etvDist_ne_top μ ν) two_ne_zero
  have hstep : ∀ t : Set Z, MeasurableSet t → μ.real t - ν.real t ≤ tvDist μ ν / 2 := fun t ht ↦ by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν t, hdiv_ne⟩)
      (hbound t ht)
    rw [ENNReal.toReal_add (measure_ne_top ν t) hdiv_ne, ENNReal.toReal_div,
      ENNReal.toReal_ofNat] at h1
    change μ.real t ≤ ν.real t + tvDist μ ν / 2 at h1
    linarith
  have h1 := hstep s hs
  have h2 := hstep sᶜ hs.compl
  rw [measureReal_compl hs, measureReal_compl hs, probReal_univ, probReal_univ] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Assouad hypercube Hamming–Hellinger minimax lower bound via Le Cam's Hellinger–TV
inequality. -/
theorem assouad_hellingerHamming_minimaxLowerBound {Θ Z : Type*} [MeasurableSpace Z] {Θ₀ : Set Θ}
    {P : Θ → Measure Z} {L : Θ → Θ → ℝ≥0∞} {m : ℕ} {θ : (Fin m → Bool) → Θ}
    (hmem : ∀ u, θ u ∈ Θ₀) (hP : ∀ u, IsProbabilityMeasure (P (θ u)))
    (ℓCoord : Fin m → Bool → Θ → ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r)
    (hdecomp : ∀ u θ', ∑ j : Fin m, ℓCoord j (u j) θ' ≤ L (θ u) θ')
    (hsep : ∀ j θ', ENNReal.ofReal r ≤ max (ℓCoord j false θ') (ℓCoord j true θ'))
    (hmeas : ∀ (θHat : Z → Θ), (∀ t ∈ Θ₀, Measurable fun z ↦ L t (θHat z)) →
      ∀ j : Fin m, Measurable fun z ↦ ℓCoord j false (θHat z)) {b : ℝ} (hb : 0 ≤ b)
    (hhell : ∀ (j : Fin m) (u : Fin m → Bool), u j = false →
      hellingerSq (P (θ u)) (P (θ (hypercubeFlip u j))) ≤ b) :
    ENNReal.ofReal ((m : ℝ) * r / 2 * max (1 - Real.sqrt b) 0) ≤
      minimaxRiskENNReal Θ₀ P L := by
  refine assouad_tvHamming_minimaxLowerBound hmem hP ℓCoord hr hdecomp hsep hmeas ?_
  intro j u hu s hs
  have := hP u; have := hP (hypercubeFlip u j)
  have hsq : tvDist (P (θ u)) (P (θ (hypercubeFlip u j))) ^ 2 ≤ 4 * b := by
    have h1 := InformationTheory.tvDist_sq_le_hellingerSq_mul_four_sub
      (P (θ u)) (P (θ (hypercubeFlip u j)))
    have h2 : 0 ≤ hellingerSq (P (θ u)) (P (θ (hypercubeFlip u j))) ^ 2 := sq_nonneg _
    have h3 := hhell j u hu
    nlinarith
  have htv : tvDist (P (θ u)) (P (θ (hypercubeFlip u j))) ≤ 2 * Real.sqrt b := by
    have hsq' : tvDist (P (θ u)) (P (θ (hypercubeFlip u j))) ^ 2 ≤ (2 * Real.sqrt b) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hb]; linarith
    exact (abs_le_of_sq_le_sq' hsq' (by positivity)).2
  exact (abs_measureReal_sub_le_half_tvDist hs).trans (by linarith)

/-- Unified Le Cam / Fano / Assouad minimax lower bound in `ℝ≥0∞`. -/
theorem fanoAssouad_klHamming_minimaxLowerBound {Θ Z : Type*} [MeasurableSpace Z] {Θ₀ : Set Θ}
    {P : Θ → Measure Z} {L : Θ → Θ → ℝ≥0∞} :
    (∀ {r : ℝ} {θ₀ θ₁ : Θ}, 0 ≤ r → θ₀ ∈ Θ₀ → θ₁ ∈ Θ₀ → IsProbabilityMeasure (P θ₀) →
      IsProbabilityMeasure (P θ₁) → (∀ θ, ENNReal.ofReal r ≤ max (L θ₀ θ) (L θ₁ θ)) →
      ENNReal.ofReal (r / 2) * ((1 : ℝ≥0∞) - (klDiv (P θ₀) (P θ₁) / 2) ^ (1 / 2 : ℝ)) ≤
        minimaxRiskENNReal Θ₀ P L) ∧
    (∀ {r β : ℝ} {S : Finset Θ} {Q : Measure Z}, 0 ≤ r → 0 ≤ β → (S : Set Θ) ⊆ Θ₀ →
      2 ≤ S.card →
      (∀ θ₁ ∈ S, ∀ θ₂ ∈ S, θ₁ ≠ θ₂ → ∀ θ, ENNReal.ofReal r ≤ max (L θ₁ θ) (L θ₂ θ)) →
      IsProbabilityMeasure Q → (∀ θ ∈ S, IsProbabilityMeasure (P θ)) →
      (∀ θ ∈ S, klDiv (P θ) Q ≤ ENNReal.ofReal β) →
      ENNReal.ofReal (r * max (1 - (β + Real.log 2) / Real.log S.card) 0) ≤
        minimaxRiskENNReal Θ₀ P L) ∧
    (∀ {m : ℕ} {θ : (Fin m → Bool) → Θ} {ℓCoord : Fin m → Bool → Θ → ℝ≥0∞} {r b : ℝ},
      0 ≤ r → 0 ≤ b → (∀ u, θ u ∈ Θ₀) → (∀ u, IsProbabilityMeasure (P (θ u))) →
      (∀ u θ', ∑ j : Fin m, ℓCoord j (u j) θ' ≤ L (θ u) θ') →
      (∀ j θ', ENNReal.ofReal r ≤ max (ℓCoord j false θ') (ℓCoord j true θ')) →
      (∀ (θHat : Z → Θ), (∀ t ∈ Θ₀, Measurable fun z ↦ L t (θHat z)) →
        ∀ j : Fin m, Measurable fun z ↦ ℓCoord j false (θHat z)) →
      (∀ j u, u j = false → klDiv (P (θ u)) (P (θ (hypercubeFlip u j))) ≤ ENNReal.ofReal b) →
      ENNReal.ofReal ((m : ℝ) * r / 2 * max (1 - Real.sqrt (b / 2)) 0) ≤
        minimaxRiskENNReal Θ₀ P L) := by
  refine ⟨fun hr h0 h1 _ _ hsep ↦ leCam_kl_minimaxLowerBound hr h0 h1 hsep, ?_,
    fun hr hb hmem hP hdec hsep hm hkl ↦
      assouad_klHamming_minimaxLowerBound hmem hP _ hr hdec hsep hm hb hkl⟩
  intro r β S Q hr hβ hS_sub hS hsep _ hP hkl
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (fano_kl_minimaxLowerBound hr hS_sub hS hsep Q hP
    fun θ hθ ↦ ((hkl θ hθ).trans_lt ENNReal.ofReal_lt_top).ne)
  have havg : (∑ θ ∈ S, (klDiv (P θ) Q).toReal) / S.card ≤ β := by
    have hsum : ∑ θ ∈ S, (klDiv (P θ) Q).toReal ≤ S.card * β :=
      (Finset.sum_le_sum fun θ hθ ↦ (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkl θ hθ)).trans_eq
        (ENNReal.toReal_ofReal hβ)).trans_eq (by simp)
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < S.card))]; linarith
  have hlog : 0 < Real.log S.card := Real.log_pos (by exact_mod_cast (by omega : 1 < S.card))
  gcongr

/-- Real-valued form of `fanoAssouad_klHamming_minimaxLowerBound` when the minimax risk is
finite. -/
theorem fanoAssouad_klHamming_minimaxLowerBound_real {Θ Z : Type*} [MeasurableSpace Z]
    {Θ₀ : Set Θ} {P : Θ → Measure Z} {L : Θ → Θ → ℝ≥0∞}
    (hfin : minimaxRiskENNReal Θ₀ P L ≠ ⊤) :
    (∀ {r b : ℝ} {θ₀ θ₁ : Θ}, 0 ≤ r → 0 ≤ b → θ₀ ∈ Θ₀ → θ₁ ∈ Θ₀ →
      IsProbabilityMeasure (P θ₀) → IsProbabilityMeasure (P θ₁) →
      (∀ θ, ENNReal.ofReal r ≤ max (L θ₀ θ) (L θ₁ θ)) →
      klDiv (P θ₀) (P θ₁) ≤ ENNReal.ofReal b →
      r / 2 * max (1 - Real.sqrt (b / 2)) 0 ≤ minimaxRisk Θ₀ P L) ∧
    (∀ {r β : ℝ} {S : Finset Θ} {Q : Measure Z}, 0 ≤ r → 0 ≤ β → (S : Set Θ) ⊆ Θ₀ →
      2 ≤ S.card →
      (∀ θ₁ ∈ S, ∀ θ₂ ∈ S, θ₁ ≠ θ₂ → ∀ θ, ENNReal.ofReal r ≤ max (L θ₁ θ) (L θ₂ θ)) →
      IsProbabilityMeasure Q → (∀ θ ∈ S, IsProbabilityMeasure (P θ)) →
      (∀ θ ∈ S, klDiv (P θ) Q ≤ ENNReal.ofReal β) →
      r * max (1 - (β + Real.log 2) / Real.log S.card) 0 ≤ minimaxRisk Θ₀ P L) ∧
    (∀ {m : ℕ} {θ : (Fin m → Bool) → Θ} {ℓCoord : Fin m → Bool → Θ → ℝ≥0∞} {r b : ℝ},
      0 ≤ r → 0 ≤ b → (∀ u, θ u ∈ Θ₀) → (∀ u, IsProbabilityMeasure (P (θ u))) →
      (∀ u θ', ∑ j : Fin m, ℓCoord j (u j) θ' ≤ L (θ u) θ') →
      (∀ j θ', ENNReal.ofReal r ≤ max (ℓCoord j false θ') (ℓCoord j true θ')) →
      (∀ (θHat : Z → Θ), (∀ t ∈ Θ₀, Measurable fun z ↦ L t (θHat z)) →
        ∀ j : Fin m, Measurable fun z ↦ ℓCoord j false (θHat z)) →
      (∀ j u, u j = false → klDiv (P (θ u)) (P (θ (hypercubeFlip u j))) ≤ ENNReal.ofReal b) →
      (m : ℝ) * r / 2 * max (1 - Real.sqrt (b / 2)) 0 ≤ minimaxRisk Θ₀ P L) := by
  obtain ⟨hLC, hF, hA⟩ := fanoAssouad_klHamming_minimaxLowerBound (Θ₀ := Θ₀) (P := P) (L := L)
  have lift : ∀ {x : ℝ}, 0 ≤ x → ENNReal.ofReal x ≤ minimaxRiskENNReal Θ₀ P L →
      x ≤ minimaxRisk Θ₀ P L := fun hx hle ↦ by
    rw [minimaxRisk_def, ← ENNReal.toReal_ofReal hx]
    exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).mpr hle
  refine ⟨fun hr hb h0 h1 _ _ hsep hkl ↦ lift (by positivity) ?_,
    fun hr hβ hSs hS hsep _ hP hkl ↦ lift (by positivity) (hF hr hβ hSs hS hsep ‹_› hP hkl),
    fun hr hb hmem hP hdec hsep hm hkl ↦ lift (by positivity) (hA hr hb hmem hP hdec hsep hm hkl)⟩
  have hkl_ne : klDiv (P _) (P _) ≠ ⊤ := (hkl.trans_lt ENNReal.ofReal_lt_top).ne
  have hto := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl).trans_eq (ENNReal.toReal_ofReal hb)
  have hle := hLC hr h0 h1 ‹_› ‹_› hsep
  rw [ProbabilityTheory.one_sub_div_two_rpow_half_eq_ofReal hkl_ne,
    ← ENNReal.ofReal_mul (by positivity)] at hle
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (max_le_max_right 0 (sub_le_sub_left (Real.sqrt_le_sqrt (by linarith)) 1))
    (by positivity))).trans hle

/-- Concrete non-degenerate positive and zero sharpness witnesses for `minimaxRisk` on the
two-point real model `{0, 1}` under metric loss `L θ₁ θ₂ = ENNReal.ofReal (dist θ₁ θ₂)`:
unit-variance Gaussian observations satisfy `0 < minimaxRisk`, while noiseless (`v = 0`)
observations satisfy `minimaxRisk = 0`. -/
theorem exists_minimaxRisk_pos_and_zero_witness :
    ∃ (Θ₀ : Set ℝ) (L : ℝ → ℝ → ℝ≥0∞) (P₁ P₀ : ℝ → Measure ℝ),
      (0 : ℝ) ∈ Θ₀ ∧ (1 : ℝ) ∈ Θ₀ ∧ L 0 1 = 1 ∧
      (∀ θ ∈ Θ₀, IsProbabilityMeasure (P₁ θ) ∧ IsProbabilityMeasure (P₀ θ)) ∧
      0 < minimaxRisk Θ₀ P₁ L ∧ minimaxRisk Θ₀ P₀ L = 0 := by
  let Θ₀ : Set ℝ := {0, 1}
  let L : ℝ → ℝ → ℝ≥0∞ := fun θ₁ θ₂ ↦ ENNReal.ofReal (dist θ₁ θ₂)
  let P₁ : ℝ → Measure ℝ := fun θ ↦ gaussianReal θ 1
  let P₀ : ℝ → Measure ℝ := fun θ ↦ gaussianReal θ 0
  refine ⟨Θ₀, L, P₁, P₀, by simp [Θ₀], by simp [Θ₀], by simp [L],
    fun _ _ ↦ ⟨inferInstance, inferInstance⟩, ?_, ?_⟩
  · have hfin : minimaxRiskENNReal Θ₀ P₁ L ≠ ⊤ := by
      have hle : minimaxRiskENNReal Θ₀ P₁ L ≤ 1 := by
        refine (minimaxRiskENNReal_le_of_estimator (fun _ : ℝ ↦ (0 : ℝ))
          fun _ _ ↦ measurable_const).trans (iSup₂_le fun θ hθ ↦ ?_)
        rcases hθ with rfl | rfl
        · simp [L]
        · simp [L, P₁]
      exact (hle.trans_lt ENNReal.one_lt_top).ne
    have hsep : ∀ θ : ℝ, ENNReal.ofReal (1 / 2 : ℝ) ≤ max (L 0 θ) (L 1 θ) :=
      isLossSeparated_of_isSemimetric dist_comm dist_triangle (fun _ _ _ _ h ↦ h) (by norm_num)
        (fun _ _ ↦ le_rfl) (by norm_num [Real.dist_eq])
    have hkl : klDiv (P₁ 0) (P₁ 1) ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
      dsimp only [P₁]
      rw [InformationTheory.klDiv_gaussianReal_same_var 0 1 one_ne_zero]
      norm_num
    obtain ⟨hLC, -, -⟩ := fanoAssouad_klHamming_minimaxLowerBound_real hfin
    have hlb := hLC (r := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (θ₀ := (0 : ℝ)) (θ₁ := (1 : ℝ))
      (by norm_num) (by norm_num) (by simp [Θ₀]) (by simp [Θ₀])
      inferInstance inferInstance hsep hkl
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) / 2 * max (1 - Real.sqrt ((1 / 2 : ℝ) / 2)) 0 := by
      have hsq : Real.sqrt ((1 / 2 : ℝ) / 2) = 1 / 2 := by
        rw [show ((1 / 2 : ℝ) / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq]; norm_num
    exact hpos.trans_le hlb
  · refine le_antisymm ?_ ENNReal.toReal_nonneg
    refine minimaxRisk_le_of_estimator le_rfl (fun z : ℝ ↦ z)
      (fun θ _ ↦ ENNReal.measurable_ofReal.comp (continuous_const.dist continuous_id).measurable)
      fun θ _ ↦ ?_
    simp [L, P₀]

end MinimaxLowerBounds

end Statistics.SnellQuantileLassoMinimax
