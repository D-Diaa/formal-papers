module

public import PaperLib.Probability.Independence.StoppingRenewal

import Mathlib.Probability.Independence.Integration

/-!
# BSC(p) Noise, Uniform Seed Measures, and Stopping-Time Renewal

This module develops the product probability spaces and strong Markov renewal tools underlying
binary symmetric channel ($\mathrm{BSC}(p)$) feedback coding and adaptive noisy interval search:

1. **$\mathrm{BSC}(p)$ noise and unit seed product measures**: `InformationTheory.bscNoiseMeasure`
   on `ℕ → Bool` and `InformationTheory.unitSeedMeasure` on `ℕ → unitInterval`, with probability
   normalization, coordinate mutual independence (`ProbabilityTheory.iIndepFun`), marginal laws,
   singleton probabilities, and uniform interval CDF evaluation.
2. **Countable stopping-time shift independence on `Measure.infinitePi`**: identification of
   `ProbabilityTheory.strictPrefixFiltration` with `MeasureTheory.Filtration.piFinset` on
   `Finset.range k`, and strong Markov renewal for any `ℕ∞`-valued stopping time `τ` adapted to a
   sub-filtration of `ProbabilityTheory.strictPrefixFiltration` with `∀ᵐ z, τ z < ⊤`, proving
   event factorization `μ (E ∩ postShift ⁻¹' F) = μ E * μ F`, shift invariance, independence, and
   `lintegral` / Bochner `integral` / `Integrable` factorization.

## Main declarations

* `InformationTheory.bscNoiseMeasure`, `InformationTheory.bscNoiseMeasure_def`,
  `InformationTheory.iIndepFun_bscNoiseMeasure`, `InformationTheory.bscNoiseMeasure_map_eval`,
  `InformationTheory.isIIDSample_eval_bscNoiseMeasure`,
  `InformationTheory.bernoulliMeasure_bool_real_singleton_true`,
  `InformationTheory.bernoulliMeasure_bool_real_singleton_false`,
  `InformationTheory.bscNoiseMeasure_eval_real_singleton_true`,
  `InformationTheory.bscNoiseMeasure_eval_real_singleton_false`.
* `InformationTheory.unitSeedMeasure`, `InformationTheory.unitSeedMeasure_def`,
  `InformationTheory.iIndepFun_unitSeedMeasure`, `InformationTheory.unitSeedMeasure_map_eval`,
  `InformationTheory.isIIDSample_eval_unitSeedMeasure`,
  `InformationTheory.unitInterval_volume_real_lt`,
  `InformationTheory.unitSeedMeasure_eval_real_lt`.
* `InformationTheory.strictPrefixFiltration_eval_eq_piFinset_range`,
  `InformationTheory.infinitePi_measure_inter_postShift_eq_mul_of_le`,
  `InformationTheory.infinitePi_measure_inter_postShift_eq_mul`,
  `InformationTheory.infinitePi_map_postShift`,
  `InformationTheory.infinitePi_indep_postShift`,
  `InformationTheory.infinitePi_indepFun_postShift`,
  `InformationTheory.infinitePi_lintegral_mul_postShift`,
  `InformationTheory.infinitePi_integral_mul_postShift`,
  `InformationTheory.infinitePi_integrable_mul_postShift`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

namespace InformationTheory

/-! ### BSC(p) Noise and Unit Seed Product Measures -/

section NoiseAndSeedMeasures

/-- Countable i.i.d. noise product measure on `ℕ → Bool` with crossover probability `p`. -/
noncomputable def bscNoiseMeasure (p : unitInterval) : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure true false p)

/-- Definitional unfolding of `InformationTheory.bscNoiseMeasure`. -/
lemma bscNoiseMeasure_def (p : unitInterval) :
    bscNoiseMeasure p =
      Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure true false p) :=
  rfl

/-- `bscNoiseMeasure p` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureBscNoiseMeasure (p : unitInterval) :
    IsProbabilityMeasure (bscNoiseMeasure p) := by
  rw [bscNoiseMeasure_def]
  infer_instance

/-- Coordinate projections on `ℕ → Bool` are mutually independent under `bscNoiseMeasure p`. -/
theorem iIndepFun_bscNoiseMeasure (p : unitInterval) :
    iIndepFun (fun (k : ℕ) (z : ℕ → Bool) ↦ z k) (bscNoiseMeasure p) := by
  rw [bscNoiseMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) fun _ ↦ measurable_id

/-- Each coordinate projection under `bscNoiseMeasure p` has law `bernoulliMeasure true false p`. -/
@[simp]
theorem bscNoiseMeasure_map_eval (p : unitInterval) (k : ℕ) :
    (bscNoiseMeasure p).map (fun z : ℕ → Bool ↦ z k) =
      ProbabilityTheory.bernoulliMeasure true false p := by
  rw [bscNoiseMeasure_def]
  exact Measure.infinitePi_map_eval
    (fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure true false p) k

/-- Coordinate projections under `bscNoiseMeasure p` form an `IsIIDSample` sequence. -/
theorem isIIDSample_eval_bscNoiseMeasure (p : unitInterval) :
    IsIIDSample (fun (k : ℕ) (z : ℕ → Bool) ↦ z k)
      (ProbabilityTheory.bernoulliMeasure true false p) (bscNoiseMeasure p) := by
  rw [bscNoiseMeasure_def]
  exact isIIDSample_eval_infinitePi (ProbabilityTheory.bernoulliMeasure true false p)

/-- Real singleton mass `p` at `true` for `bernoulliMeasure true false p`. -/
theorem bernoulliMeasure_bool_real_singleton_true (p : unitInterval) :
    (ProbabilityTheory.bernoulliMeasure true false p).real {true} = (p : ℝ) :=
  ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem p
    (measurableSet_singleton true) (Set.mem_singleton true) (by simp)

/-- Real singleton mass `1 - p` at `false` for `bernoulliMeasure true false p`. -/
theorem bernoulliMeasure_bool_real_singleton_false (p : unitInterval) :
    (ProbabilityTheory.bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) :=
  ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem p
    (measurableSet_singleton false) (by simp) (Set.mem_singleton false)

/-- At every coordinate `k`, `bscNoiseMeasure p` assigns real mass `p` to `{z | z k = true}`. -/
@[simp]
theorem bscNoiseMeasure_eval_real_singleton_true (p : unitInterval) (k : ℕ) :
    (bscNoiseMeasure p).real {z : ℕ → Bool | z k = true} = (p : ℝ) := by
  have hpre : {z : ℕ → Bool | z k = true} = (fun z : ℕ → Bool ↦ z k) ⁻¹' {true} := by
    ext z; simp
  rw [hpre, measureReal_def,
    ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton true),
    bscNoiseMeasure_map_eval, ← measureReal_def, bernoulliMeasure_bool_real_singleton_true]

/-- At every coordinate `k`, `bscNoiseMeasure p` assigns real mass `1 - p` to
`{z | z k = false}`. -/
@[simp]
theorem bscNoiseMeasure_eval_real_singleton_false (p : unitInterval) (k : ℕ) :
    (bscNoiseMeasure p).real {z : ℕ → Bool | z k = false} = 1 - (p : ℝ) := by
  have hpre : {z : ℕ → Bool | z k = false} = (fun z : ℕ → Bool ↦ z k) ⁻¹' {false} := by
    ext z; simp
  rw [hpre, measureReal_def,
    ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton false),
    bscNoiseMeasure_map_eval, ← measureReal_def, bernoulliMeasure_bool_real_singleton_false]

/-- Countable i.i.d. uniform random-seed product measure on `ℕ → unitInterval`. -/
noncomputable def unitSeedMeasure : Measure (ℕ → unitInterval) :=
  Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval))

/-- Definitional unfolding of `InformationTheory.unitSeedMeasure`. -/
lemma unitSeedMeasure_def :
    unitSeedMeasure = Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval)) :=
  rfl

/-- `unitSeedMeasure` is a probability measure on `ℕ → unitInterval`. -/
instance instIsProbabilityMeasureUnitSeedMeasure : IsProbabilityMeasure unitSeedMeasure := by
  rw [unitSeedMeasure_def]
  infer_instance

/-- Coordinate projections on `ℕ → unitInterval` are mutually independent under
`unitSeedMeasure`. -/
theorem iIndepFun_unitSeedMeasure :
    iIndepFun (fun (k : ℕ) (u : ℕ → unitInterval) ↦ u k) unitSeedMeasure := by
  rw [unitSeedMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ (u : unitInterval) ↦ u) fun _ ↦ measurable_id

/-- Each coordinate projection under `unitSeedMeasure` has pushforward `(volume : Measure I)`. -/
@[simp]
theorem unitSeedMeasure_map_eval (k : ℕ) :
    unitSeedMeasure.map (fun u : ℕ → unitInterval ↦ u k) = (volume : Measure unitInterval) := by
  rw [unitSeedMeasure_def]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ (volume : Measure unitInterval)) k

/-- Coordinate projections under `unitSeedMeasure` form an `IsIIDSample` sequence. -/
theorem isIIDSample_eval_unitSeedMeasure :
    IsIIDSample (fun (k : ℕ) (u : ℕ → unitInterval) ↦ u k)
      (volume : Measure unitInterval) unitSeedMeasure := by
  rw [unitSeedMeasure_def]
  exact isIIDSample_eval_infinitePi (volume : Measure unitInterval)

/-- For any threshold `r ∈ [0, 1]`, the real Lebesgue measure on `unitInterval` of
`{u : unitInterval | (u : ℝ) < r}` equals `r`. -/
theorem unitInterval_volume_real_lt {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    (volume : Measure unitInterval).real {u : unitInterval | (u : ℝ) < r} = r := by
  let x : unitInterval := ⟨r, hr₀, hr₁⟩
  have hset : {u : unitInterval | (u : ℝ) < r} = Set.Iio x := by
    ext u; rfl
  rw [hset, measureReal_def, unitInterval.volume_Iio x, ENNReal.toReal_ofReal hr₀]

/-- At every coordinate `k`, `unitSeedMeasure` assigns real mass `r` to `{u | (u k : ℝ) < r}`
for `r ∈ [0, 1]`. -/
theorem unitSeedMeasure_eval_real_lt (k : ℕ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    unitSeedMeasure.real {u : ℕ → unitInterval | (u k : ℝ) < r} = r := by
  have hpre :
      {u : ℕ → unitInterval | (u k : ℝ) < r} =
        (fun u : ℕ → unitInterval ↦ u k) ⁻¹' {v : unitInterval | (v : ℝ) < r} := by
    ext u; rfl
  have hmeas : MeasurableSet {v : unitInterval | (v : ℝ) < r} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  rw [hpre, measureReal_def, ← Measure.map_apply (measurable_pi_apply k) hmeas,
    unitSeedMeasure_map_eval, ← measureReal_def, unitInterval_volume_real_lt hr₀ hr₁]

end NoiseAndSeedMeasures

/-! ### Stopping-Time Shift Independence on `Measure.infinitePi` -/

section InfinitePiStoppingShift

variable {α : Type*} [MeasurableSpace α]

/-- At step `k`, `strictPrefixFiltration` of coordinate projections on `ℕ → α` agrees with
`MeasureTheory.Filtration.piFinset (Finset.range k)`. -/
theorem strictPrefixFiltration_eval_eq_piFinset_range (k : ℕ) :
    ProbabilityTheory.strictPrefixFiltration (fun n (z : ℕ → α) ↦ z n) measurable_pi_apply k =
      MeasureTheory.Filtration.piFinset (Finset.range k) := by
  rw [ProbabilityTheory.strictPrefixFiltration_eq_comap_prefix]
  refine le_antisymm ?_ ?_
  · have hcomp : (fun z : ℕ → α ↦ fun i : Fin k ↦ z i) =
        (fun (f : Finset.range k → α) (i : Fin k) ↦ f ⟨i.1, Finset.mem_range.2 i.2⟩) ∘
          (Finset.range k).restrict := by
      ext z i; rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _).comap_le
  · have hcomp : ((Finset.range k).restrict : (ℕ → α) → (Finset.range k → α)) =
        (fun (f : Fin k → α) (j : Finset.range k) ↦ f ⟨j.1, Finset.mem_range.1 j.2⟩) ∘
          (fun z : ℕ → α ↦ fun i : Fin k ↦ z i) := by
      ext z j; rfl
    change MeasurableSpace.comap (Finset.range k).restrict MeasurableSpace.pi ≤ _
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _).comap_le

private lemma measurableSet_stoppingTime_lt_top {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) :
    MeasurableSet[hτ.measurableSpace] {z | τ z < ⊤} := by
  have heq : {z | τ z < ⊤} = ⋃ k : ℕ, {z | τ z = (k : ℕ∞)} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, lt_top_iff_ne_top]
    exact WithTop.ne_top_iff_exists.trans (exists_congr fun k ↦ eq_comm)
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦ hτ.measurableSet_eq_of_countable' k

private lemma measurable_postShift_of_isStoppingTime {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {w : ℕ → Ω → α} (hw : ∀ k, Measurable (w k)) {ℱ : Filtration ℕ mΩ}
    {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) :
    Measurable (fun z k ↦ w ((τ z).toNat + k) z) := by
  refine Measurable.of_eval fun k s hs ↦ ?_
  have htop : MeasurableSet {z | τ z = ⊤} := hτ.measurableSet_eq_top
  have heq : (fun z ↦ w ((τ z).toNat + k) z) ⁻¹' s =
      ({z | τ z = ⊤} ∩ w k ⁻¹' s) ∪
        ⋃ n : ℕ, ({z | τ z = (n : ℕ∞)} ∩ w (n + k) ⁻¹' s) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iUnion]
    cases hval : τ z with
    | top => simp
    | coe n =>
      simp only [ENat.toNat_natCast, ENat.natCast_ne_top, false_and, false_or]
      refine ⟨fun h ↦ ⟨n, rfl, h⟩, fun ⟨m, heq', h⟩ ↦ ?_⟩
      obtain rfl : n = m := ENat.natCast_inj.mp heq'
      exact h
  rw [heq]
  refine (htop.inter (hw k hs)).union (MeasurableSet.iUnion fun n ↦ ?_)
  exact (ℱ.le n _ (hτ.measurableSet_eq_of_countable n)).inter (hw (n + k) hs)

section ProductLaw

variable {ν : Measure α} [IsProbabilityMeasure ν]
  {ℱ : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → α))}

/-- Strong Markov renewal at an a.e.-finite `ℕ∞`-valued stopping time `τ` adapted to any
sub-filtration `ℱ ≤ strictPrefixFiltration` on `Measure.infinitePi (fun _ : ℕ ↦ ν)`. -/
theorem infinitePi_measure_inter_postShift_eq_mul_of_le
    (hℱ : ℱ ≤ ProbabilityTheory.strictPrefixFiltration
      (fun k (z : ℕ → α) ↦ z k) measurable_pi_apply)
    {τ : (ℕ → α) → ℕ∞} (hτ : IsStoppingTime ℱ τ)
    (hτ_lt : ∀ᵐ z ∂(Measure.infinitePi (fun _ : ℕ ↦ ν)), τ z < ⊤)
    {E : Set (ℕ → α)} (hE : MeasurableSet[hτ.measurableSpace] E)
    {F : Set (ℕ → α)} (hF : MeasurableSet F) :
    (Measure.infinitePi (fun _ : ℕ ↦ ν))
        (E ∩ {z | (fun k ↦ z ((τ z).toNat + k)) ∈ F}) =
      (Measure.infinitePi (fun _ : ℕ ↦ ν)) E *
        (Measure.infinitePi (fun _ : ℕ ↦ ν)) F := by
  let μ : Measure (ℕ → α) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hiid : IsIIDSample (fun k (z : ℕ → α) ↦ z k) ν μ := isIIDSample_eval_infinitePi ν
  let E' : Set (ℕ → α) := E ∩ {z | τ z < ⊤}
  have hE' : MeasurableSet[hτ.measurableSpace] E' := hE.inter (measurableSet_stoppingTime_lt_top hτ)
  have hE'_fin : E' ⊆ {z | τ z ≠ ⊤} := fun z hz ↦ lt_top_iff_ne_top.mp hz.2
  have hE_ae : (E' : Set (ℕ → α)) =ᵐ[μ] E := by
    filter_upwards [hτ_lt] with z hz
    simp only [E', Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hz⟩⟩
  have hE'_inter_ae :
      ((E' ∩ {z | (fun k ↦ z ((τ z).toNat + k)) ∈ F}) : Set (ℕ → α)) =ᵐ[μ]
        (E ∩ {z | (fun k ↦ z ((τ z).toNat + k)) ∈ F}) :=
    hE_ae.inter .rfl
  have hmain :=
    hiid.measure_inter_postStoppedTraj_eq_mul_of_subset_ne_top hℱ hτ hE' hE'_fin hF
  change μ (E' ∩ {z | (fun k ↦ z ((τ z).toNat + k)) ∈ F}) = μ E' * μ F at hmain
  rw [← measure_congr hE'_inter_ae, hmain, measure_congr hE_ae]

/-- Strong Markov renewal at an a.e.-finite `ℕ∞`-valued stopping time `τ` wrt
`strictPrefixFiltration` on `Measure.infinitePi (fun _ : ℕ ↦ ν)`. -/
theorem infinitePi_measure_inter_postShift_eq_mul
    {τ : (ℕ → α) → ℕ∞}
    (hτ : IsStoppingTime
      (ProbabilityTheory.strictPrefixFiltration
        (fun k (z : ℕ → α) ↦ z k) measurable_pi_apply) τ)
    (hτ_lt : ∀ᵐ z ∂(Measure.infinitePi (fun _ : ℕ ↦ ν)), τ z < ⊤)
    {E : Set (ℕ → α)} (hE : MeasurableSet[hτ.measurableSpace] E)
    {F : Set (ℕ → α)} (hF : MeasurableSet F) :
    (Measure.infinitePi (fun _ : ℕ ↦ ν))
        (E ∩ {z | (fun k ↦ z ((τ z).toNat + k)) ∈ F}) =
      (Measure.infinitePi (fun _ : ℕ ↦ ν)) E *
        (Measure.infinitePi (fun _ : ℕ ↦ ν)) F :=
  infinitePi_measure_inter_postShift_eq_mul_of_le le_rfl hτ hτ_lt hE hF

/-- Under `Measure.infinitePi (fun _ : ℕ ↦ ν)`, the post-stopping-time shifted trajectory has
pushforward law `Measure.infinitePi (fun _ : ℕ ↦ ν)`. -/
theorem infinitePi_map_postShift
    (hℱ : ℱ ≤ ProbabilityTheory.strictPrefixFiltration
      (fun k (z : ℕ → α) ↦ z k) measurable_pi_apply)
    {τ : (ℕ → α) → ℕ∞} (hτ : IsStoppingTime ℱ τ)
    (hτ_lt : ∀ᵐ z ∂(Measure.infinitePi (fun _ : ℕ ↦ ν)), τ z < ⊤) :
    (Measure.infinitePi (fun _ : ℕ ↦ ν)).map (fun z k ↦ z ((τ z).toNat + k)) =
      Measure.infinitePi (fun _ : ℕ ↦ ν) := by
  ext F hF
  rw [Measure.map_apply (measurable_postShift_of_isStoppingTime measurable_pi_apply hτ) hF]
  have hpre : (fun (z : ℕ → α) (k : ℕ) ↦ z ((τ z).toNat + k)) ⁻¹' F =
      Set.univ ∩ {z | (fun k ↦ z ((τ z).toNat + k)) ∈ F} :=
    (Set.univ_inter _).symm
  rw [hpre, infinitePi_measure_inter_postShift_eq_mul_of_le hℱ hτ hτ_lt MeasurableSet.univ hF,
    measure_univ, one_mul]

/-- Independence of `hτ.measurableSpace` and the σ-algebra generated by the post-stopping-time
shifted trajectory under `Measure.infinitePi (fun _ : ℕ ↦ ν)`. -/
theorem infinitePi_indep_postShift
    (hℱ : ℱ ≤ ProbabilityTheory.strictPrefixFiltration
      (fun k (z : ℕ → α) ↦ z k) measurable_pi_apply)
    {τ : (ℕ → α) → ℕ∞} (hτ : IsStoppingTime ℱ τ)
    (hτ_lt : ∀ᵐ z ∂(Measure.infinitePi (fun _ : ℕ ↦ ν)), τ z < ⊤) :
    ProbabilityTheory.Indep hτ.measurableSpace
      (MeasurableSpace.comap (fun (z : ℕ → α) (k : ℕ) ↦ z ((τ z).toNat + k)) MeasurableSpace.pi)
      (Measure.infinitePi (fun _ : ℕ ↦ ν)) := by
  let postShift : (ℕ → α) → ℕ → α := fun z k ↦ z ((τ z).toNat + k)
  change ProbabilityTheory.Indep hτ.measurableSpace
    (MeasurableSpace.comap postShift MeasurableSpace.pi) (Measure.infinitePi (fun _ : ℕ ↦ ν))
  rw [ProbabilityTheory.Indep_iff]
  rintro E _ hE ⟨F, hF, rfl⟩
  have hpre : postShift ⁻¹' F = {z | postShift z ∈ F} := rfl
  rw [hpre, infinitePi_measure_inter_postShift_eq_mul_of_le hℱ hτ hτ_lt hE hF,
    ← hpre, ← Measure.map_apply (measurable_postShift_of_isStoppingTime measurable_pi_apply hτ) hF,
    infinitePi_map_postShift hℱ hτ hτ_lt]

/-- Any `hτ.measurableSpace`-measurable observable is independent of the post-stopping-time
shifted trajectory under `Measure.infinitePi (fun _ : ℕ ↦ ν)`. -/
theorem infinitePi_indepFun_postShift {β : Type*} [MeasurableSpace β]
    (hℱ : ℱ ≤ ProbabilityTheory.strictPrefixFiltration
      (fun k (z : ℕ → α) ↦ z k) measurable_pi_apply)
    {τ : (ℕ → α) → ℕ∞} (hτ : IsStoppingTime ℱ τ)
    (hτ_lt : ∀ᵐ z ∂(Measure.infinitePi (fun _ : ℕ ↦ ν)), τ z < ⊤)
    {X : (ℕ → α) → β} (hX : Measurable[hτ.measurableSpace] X) :
    IndepFun X (fun z k ↦ z ((τ z).toNat + k)) (Measure.infinitePi (fun _ : ℕ ↦ ν)) := by
  let postShift : (ℕ → α) → ℕ → α := fun z k ↦ z ((τ z).toNat + k)
  change IndepFun X postShift (Measure.infinitePi (fun _ : ℕ ↦ ν))
  rw [IndepFun_iff]
  intro s t hs ht
  rcases hs with ⟨S, hS, rfl⟩
  rcases ht with ⟨T, hT, rfl⟩
  exact (ProbabilityTheory.Indep_iff _ _ _).mp
    (infinitePi_indep_postShift hℱ hτ hτ_lt) (X ⁻¹' S) (postShift ⁻¹' T) (hX hS) ⟨T, hT, rfl⟩

/-- Lebesgue (`ℝ≥0∞`) integral factorization for a `hτ.measurableSpace`-measurable factor and a
measurable post-stopping-time factor under `Measure.infinitePi (fun _ : ℕ ↦ ν)`. -/
theorem infinitePi_lintegral_mul_postShift
    (hℱ : ℱ ≤ ProbabilityTheory.strictPrefixFiltration
      (fun k (z : ℕ → α) ↦ z k) measurable_pi_apply)
    {τ : (ℕ → α) → ℕ∞} (hτ : IsStoppingTime ℱ τ)
    (hτ_lt : ∀ᵐ z ∂(Measure.infinitePi (fun _ : ℕ ↦ ν)), τ z < ⊤)
    {f : (ℕ → α) → ℝ≥0∞} (hf : Measurable[hτ.measurableSpace] f)
    {g : (ℕ → α) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, f z * g (fun k ↦ z ((τ z).toNat + k)) ∂(Measure.infinitePi (fun _ : ℕ ↦ ν)) =
      (∫⁻ z, f z ∂(Measure.infinitePi (fun _ : ℕ ↦ ν))) *
        ∫⁻ z, g z ∂(Measure.infinitePi (fun _ : ℕ ↦ ν)) := by
  let postShift : (ℕ → α) → ℕ → α := fun z k ↦ z ((τ z).toNat + k)
  have hm_shift : Measurable postShift :=
    measurable_postShift_of_isStoppingTime measurable_pi_apply hτ
  have h1 :
      ∫⁻ z, f z * g (postShift z) ∂(Measure.infinitePi (fun _ : ℕ ↦ ν)) =
        (∫⁻ z, f z ∂(Measure.infinitePi (fun _ : ℕ ↦ ν))) *
          ∫⁻ z, g (postShift z) ∂(Measure.infinitePi (fun _ : ℕ ↦ ν)) :=
    ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      hτ.measurableSpace_le hm_shift.comap_le
      (infinitePi_indep_postShift hℱ hτ hτ_lt) hf (hg.comp (comap_measurable _))
  rw [h1, ← lintegral_map hg hm_shift, infinitePi_map_postShift hℱ hτ hτ_lt]

/-- Bochner (`ℝ`) integral factorization for a `hτ.measurableSpace`-measurable factor and a
measurable post-stopping-time factor under `Measure.infinitePi (fun _ : ℕ ↦ ν)`. -/
theorem infinitePi_integral_mul_postShift
    (hℱ : ℱ ≤ ProbabilityTheory.strictPrefixFiltration
      (fun k (z : ℕ → α) ↦ z k) measurable_pi_apply)
    {τ : (ℕ → α) → ℕ∞} (hτ : IsStoppingTime ℱ τ)
    (hτ_lt : ∀ᵐ z ∂(Measure.infinitePi (fun _ : ℕ ↦ ν)), τ z < ⊤)
    {f : (ℕ → α) → ℝ} (hf : Measurable[hτ.measurableSpace] f)
    {g : (ℕ → α) → ℝ} (hg : Measurable g) :
    ∫ z, f z * g (fun k ↦ z ((τ z).toNat + k)) ∂(Measure.infinitePi (fun _ : ℕ ↦ ν)) =
      (∫ z, f z ∂(Measure.infinitePi (fun _ : ℕ ↦ ν))) *
        ∫ z, g z ∂(Measure.infinitePi (fun _ : ℕ ↦ ν)) := by
  let postShift : (ℕ → α) → ℕ → α := fun z k ↦ z ((τ z).toNat + k)
  have hm_shift : Measurable postShift :=
    measurable_postShift_of_isStoppingTime measurable_pi_apply hτ
  have hind : IndepFun f (fun z ↦ g (postShift z)) (Measure.infinitePi (fun _ : ℕ ↦ ν)) :=
    (infinitePi_indepFun_postShift hℱ hτ hτ_lt hf).comp measurable_id hg
  have hf_ae : AEStronglyMeasurable f (Measure.infinitePi (fun _ : ℕ ↦ ν)) :=
    (hf.mono hτ.measurableSpace_le le_rfl).aestronglyMeasurable
  have hg_ae : AEStronglyMeasurable (fun z ↦ g (postShift z))
      (Measure.infinitePi (fun _ : ℕ ↦ ν)) :=
    (hg.comp hm_shift).aestronglyMeasurable
  rw [hind.integral_fun_mul_eq_mul_integral hf_ae hg_ae,
    ← integral_map hm_shift.aemeasurable hg.aestronglyMeasurable,
    infinitePi_map_postShift hℱ hτ hτ_lt]

/-- Integrability of the product `f z * g (postShift z)` when `f` and `g` are integrable and `f`
is `hτ.measurableSpace`-measurable. -/
theorem infinitePi_integrable_mul_postShift
    (hℱ : ℱ ≤ ProbabilityTheory.strictPrefixFiltration
      (fun k (z : ℕ → α) ↦ z k) measurable_pi_apply)
    {τ : (ℕ → α) → ℕ∞} (hτ : IsStoppingTime ℱ τ)
    (hτ_lt : ∀ᵐ z ∂(Measure.infinitePi (fun _ : ℕ ↦ ν)), τ z < ⊤)
    {f : (ℕ → α) → ℝ} (hf : Measurable[hτ.measurableSpace] f)
    {g : (ℕ → α) → ℝ} (hg : Measurable g)
    (hf_int : Integrable f (Measure.infinitePi (fun _ : ℕ ↦ ν)))
    (hg_int : Integrable g (Measure.infinitePi (fun _ : ℕ ↦ ν))) :
    Integrable (fun z ↦ f z * g (fun k ↦ z ((τ z).toNat + k)))
      (Measure.infinitePi (fun _ : ℕ ↦ ν)) := by
  let postShift : (ℕ → α) → ℕ → α := fun z k ↦ z ((τ z).toNat + k)
  have hm_shift : Measurable postShift :=
    measurable_postShift_of_isStoppingTime measurable_pi_apply hτ
  have hind : IndepFun f (fun z ↦ g (postShift z)) (Measure.infinitePi (fun _ : ℕ ↦ ν)) :=
    (infinitePi_indepFun_postShift hℱ hτ hτ_lt hf).comp measurable_id hg
  have hg_shift_int : Integrable (fun z ↦ g (postShift z))
      (Measure.infinitePi (fun _ : ℕ ↦ ν)) := by
    refine (integrable_map_measure hg.aestronglyMeasurable hm_shift.aemeasurable).mp ?_
    rwa [infinitePi_map_postShift hℱ hτ hτ_lt]
  exact hind.integrable_mul hf_int hg_shift_int

end ProductLaw

end InfinitePiStoppingShift

end InformationTheory
