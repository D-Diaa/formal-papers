module

public import PaperLib.Probability.BrownianMotion.Bridge
public import PaperLib.Probability.FunctionalLimit.Donsker

import PaperLib.Probability.BrownianMotion.ParabolicSurvival.GrowthTubes
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Endpoint-Pinned Brownian Bridge Positivity and Terminal-Value Disintegration

This module proves the exact Rayleigh positivity formula `1 - exp (-2 a b / T)` (and its
variance-scaled counterpart `1 - exp (-2 a b / (σ² T))`) for an endpoint-pinned Brownian bridge
staying strictly positive over `[0, T]`, together with Fubini terminal-value disintegration for
Brownian motion with linear drift `a + s t + σ W_t` staying strictly positive on `[0, T]`:

1. **Exact endpoint-pinned bridge survival**
   (`IsBrownianReal.measureReal_forall_pinnedBrownianBridge_pos`,
   `IsBrownianReal.measureReal_forall_scaledPinnedBridge_pos`): for `IsBrownianReal W P`, `T > 0`,
   and `a, b > 0`, `P.real {ω | ∀ t ∈ Icc 0 T, 0 < pinnedBrownianBridge T a b W t ω} =
   1 - exp (-2 a b / T)` via Doob's projective duality (`projectiveBrownian`) and
   `IsBrownianReal.measureReal_exists_linearDrift_le_eq`, with `0` on `a ≤ 0` or `b ≤ 0`.
2. **Fubini terminal-value disintegration**
   (`IsBrownianReal.setLIntegral_forall_drift_pos_eq`,
   `IsBrownianReal.setIntegral_forall_drift_pos_eq`,
   `IsBrownianReal.setLIntegral_forall_drift_pos_eq_volume`,
   `IsBrownianReal.setIntegral_forall_drift_pos_eq_volume`): via the orthogonal chord decomposition
   `a + s t + σ W_t = (1 - t/T) a + (t/T) Y + σ B^{br}_t` with `Y = a + s T + σ W_T` independent of
   the bridge, integrating a functional of `Y` over `{∀ t ∈ [0, T], 0 < a + s t + σ W_t}` reduces
   to integrating against `(1 - exp (-2 a y / (σ² T)))` and `gaussianReal (a + s T) (σ² T)` on
   `(0, ∞)` (and equivalently against the explicit Gaussian Lebesgue density).
3. **Domain-authentic Wiener-space witness** (`exists_gluedWiener_bridge_hitting_witness`):
   instantiates both results on `(stdWienerInfinitePi, gluedWienerProcess)`.

All results are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.IsBrownianReal.measureReal_forall_pinnedBrownianBridge_pos`,
  `ProbabilityTheory.IsBrownianReal.measure_forall_pinnedBrownianBridge_pos`,
  `ProbabilityTheory.measure_pinnedBridge_pos_eq_zero_of_right_nonpos`,
  `ProbabilityTheory.measureReal_pinnedBridge_pos_eq_zero_of_right_nonpos`,
  `ProbabilityTheory.IsPreBrownianReal.measure_pinnedBridge_pos_eq_zero_of_left_nonpos`,
  `ProbabilityTheory.IsPreBrownianReal.measureReal_pinnedBridge_pos_eq_zero_of_left_nonpos`,
  `ProbabilityTheory.IsBrownianReal.measureReal_forall_scaledPinnedBridge_pos`,
  `ProbabilityTheory.IsBrownianReal.measure_forall_scaledPinnedBridge_pos`.
* `ProbabilityTheory.IsBrownianReal.setLIntegral_forall_drift_pos_eq`,
  `ProbabilityTheory.IsBrownianReal.setLIntegral_forall_add_mul_pos_eq`,
  `ProbabilityTheory.IsBrownianReal.setLIntegral_forall_drift_pos_eq_volume`,
  `ProbabilityTheory.IsBrownianReal.integrableOn_forall_drift_pos`,
  `ProbabilityTheory.IsBrownianReal.setIntegral_forall_drift_pos_eq`,
  `ProbabilityTheory.IsBrownianReal.setIntegral_forall_add_mul_pos_eq`,
  `ProbabilityTheory.IsBrownianReal.setIntegral_forall_drift_pos_eq_volume`,
  `ProbabilityTheory.exists_gluedWiener_bridge_hitting_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Dyadic grid characterization of strict positivity on `[0, T]` -/

private def dyadicGrid (T : ℝ≥0) (m k : ℕ) : ℝ≥0 :=
  NNReal.mk ((k : ℝ) / (2 : ℝ) ^ m * (T : ℝ)) (by positivity)

private lemma dyadicGrid_mem_Icc (T : ℝ≥0) {m k : ℕ} (hk : k ∈ Finset.range (2 ^ m + 1)) :
    dyadicGrid T m k ∈ Set.Icc 0 T := by
  refine ⟨zero_le, ?_⟩
  rw [← NNReal.coe_le_coe]
  have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hdiv : (k : ℝ) / (2 : ℝ) ^ m ≤ 1 := (div_le_one (by positivity)).mpr hk_le
  change (k : ℝ) / (2 : ℝ) ^ m * (T : ℝ) ≤ (T : ℝ)
  nlinarith [T.coe_nonneg]

private lemma dyadicGrid_zero_one (T : ℝ≥0) : dyadicGrid T 0 1 = T := by
  ext; simp [dyadicGrid]

private lemma forall_Icc_pos_iff_dyadic {T : ℝ≥0} {γ : ℝ≥0 → ℝ} (hcont : Continuous γ) :
    (∀ t ∈ Set.Icc 0 T, 0 < γ t) ↔
      ∃ n : ℕ, ∀ m : ℕ, ∀ k ∈ Finset.range (2 ^ m + 1),
        ((n : ℝ) + 1)⁻¹ ≤ γ (dyadicGrid T m k) := by
  constructor
  · intro hpos
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le⟩
      hcont.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hpos t₀ ht₀)
    exact ⟨n, fun m k hk ↦ by simpa [one_div] using hn.le.trans (hmin (dyadicGrid_mem_Icc T hk))⟩
  · rintro ⟨n, hn⟩ t ht
    have hinv_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with rfl | hT
    · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      have h00 : dyadicGrid 0 0 0 = 0 := by ext; simp [dyadicGrid]
      exact hinv_pos.trans_le (h00 ▸ hn 0 0 (by simp))
    · have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
      let km : ℕ → ℕ := fun m ↦ ⌊(t : ℝ) / (T : ℝ) * (2 : ℝ) ^ m⌋₊
      have hkm_mem (m : ℕ) : km m ∈ Finset.range (2 ^ m + 1) := by
        rw [Finset.mem_range, Nat.lt_succ_iff]
        have hle_one : (t : ℝ) / (T : ℝ) ≤ 1 :=
          (div_le_one hT_pos).mpr (NNReal.coe_le_coe.mpr ht.2)
        refine Nat.floor_le_of_le ?_
        calc
          (t : ℝ) / (T : ℝ) * (2 : ℝ) ^ m ≤ 1 * (2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hle_one (by positivity)
          _ = ((2 ^ m : ℕ) : ℝ) := by norm_cast; ring
      have htend_dist : Tendsto (fun m : ℕ ↦ dist (dyadicGrid T m (km m)) t) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_)
          (by simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
            (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)).const_mul (T : ℝ))
        rw [NNReal.dist_eq]
        simp only [dyadicGrid, NNReal.coe_mk]
        have hfl_le : (km m : ℝ) ≤ (t : ℝ) / (T : ℝ) * (2 : ℝ) ^ m :=
          Nat.floor_le (by positivity)
        have hlt_fl : (t : ℝ) / (T : ℝ) * (2 : ℝ) ^ m < (km m : ℝ) + 1 := Nat.lt_floor_add_one _
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hlo : (km m : ℝ) / (2 : ℝ) ^ m * (T : ℝ) ≤ (t : ℝ) := by
          have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hpow_pos).mpr hfl_le) hT_pos.le
          rwa [div_mul_cancel₀ _ hT_pos.ne'] at h2
        have hhi : (t : ℝ) - (km m : ℝ) / (2 : ℝ) ^ m * (T : ℝ) ≤ (T : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
          have h2 := mul_le_mul_of_nonneg_right ((le_div_iff₀ hpow_pos).mpr hlt_fl.le) hT_pos.le
          rw [div_mul_cancel₀ _ hT_pos.ne'] at h2
          have h3 : ((km m : ℝ) + 1) / (2 : ℝ) ^ m * (T : ℝ) =
              (km m : ℝ) / (2 : ℝ) ^ m * (T : ℝ) + (T : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
            rw [add_div, add_mul, one_div, mul_comm ((2 : ℝ) ^ m)⁻¹]
          linarith
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)]
        exact hhi
      exact hinv_pos.trans_le (ge_of_tendsto'
        ((hcont.tendsto t).comp (tendsto_iff_dist_tendsto_zero.mpr htend_dist))
        fun m ↦ hn m (km m) (hkm_mem m))

/-! ### Exact survival formula for endpoint-pinned Brownian bridges -/

section PinnedBridgeSurvival

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private lemma aemeasurable_brownianBridge_eval (hW : IsPreBrownianReal W P) (T t : ℝ≥0) :
    AEMeasurable (brownianBridge T W t) P :=
  (memLp_brownianBridge hW T t ENNReal.one_ne_top).aestronglyMeasurable.aemeasurable

private lemma nullMeasurableSet_forall_pinnedBrownianBridge_pos (hW : IsBrownianReal W P)
    {T : ℝ≥0} (hT : 0 < T) (a b : ℝ) :
    NullMeasurableSet {ω | ∀ t ∈ Set.Icc 0 T, 0 < pinnedBrownianBridge T a b W t ω} P := by
  let D : Set Ω := ⋃ n : ℕ, ⋂ m : ℕ, ⋂ k ∈ Finset.range (2 ^ m + 1),
    {ω | ((n : ℝ) + 1)⁻¹ ≤ pinnedBrownianBridge T a b W (dyadicGrid T m k) ω}
  have hD_null : NullMeasurableSet D P := by
    refine NullMeasurableSet.iUnion fun n ↦ NullMeasurableSet.iInter fun m ↦
      NullMeasurableSet.iInter fun k ↦ NullMeasurableSet.iInter fun _ ↦ ?_
    have hae : AEMeasurable (fun ω ↦ pinnedBrownianBridge T a b W (dyadicGrid T m k) ω) P := by
      simp_rw [pinnedBrownianBridge_of_pos hT]
      exact (aemeasurable_brownianBridge_eval hW.toIsPreBrownianReal T _).const_add _
    exact hae.nullMeasurableSet_preimage measurableSet_Ici
  have heq : D =ᵐ[P] {ω | ∀ t ∈ Set.Icc 0 T, 0 < pinnedBrownianBridge T a b W t ω} := by
    filter_upwards [ae_continuous_pinnedBrownianBridge hW T a b] with ω hcont
    simpa [D] using (forall_Icc_pos_iff_dyadic (T := T) hcont).symm
  exact hD_null.congr heq

private lemma pinnedBridge_forall_pos_iff_not_exists_projectiveBrownian_le
    {T : ℝ≥0} (hT : 0 < T) (a : ℝ) {b : ℝ} (hb : 0 < b) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    (∀ t ∈ Set.Icc 0 T, 0 < pinnedBrownianBridge T a b W t ω) ↔
      ¬ ∃ u : ℝ≥0, projectiveBrownian T W u ω + b / (T : ℝ) * (u : ℝ) ≤ -a := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  let τ : ℝ≥0 → ℝ≥0 := fun u ↦ ⟨(T : ℝ) * (u : ℝ) / ((T : ℝ) + (u : ℝ)), by positivity⟩
  have hτ_lt (u : ℝ≥0) : τ u < T := by
    rw [← NNReal.coe_lt_coe]
    change (T : ℝ) * (u : ℝ) / ((T : ℝ) + (u : ℝ)) < (T : ℝ)
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [u.coe_nonneg]
  have hid (u : ℝ≥0) :
      (1 + (u : ℝ) / (T : ℝ)) * pinnedBrownianBridge T a b W (τ u) ω =
        a + b / (T : ℝ) * (u : ℝ) + projectiveBrownian T W u ω := by
    rw [pinnedBrownianBridge_of_le hT (hτ_lt u).le, projectiveBrownian_of_pos hT]
    change (1 + (u : ℝ) / (T : ℝ)) *
        ((1 - ((T : ℝ) * (u : ℝ) / ((T : ℝ) + (u : ℝ))) / (T : ℝ)) * a +
          (((T : ℝ) * (u : ℝ) / ((T : ℝ) + (u : ℝ))) / (T : ℝ)) * b +
          brownianBridge T W (τ u) ω) =
      a + b / (T : ℝ) * (u : ℝ) + (1 + (u : ℝ) / (T : ℝ)) * brownianBridge T W (τ u) ω
    have hTu_ne : (T : ℝ) + (u : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg hT_pos u.coe_nonneg).ne'
    field_simp [hT_ne, hTu_ne]
    ring
  constructor
  · rintro hpos ⟨u, hu⟩
    have h1 : 0 < (1 + (u : ℝ) / (T : ℝ)) * pinnedBrownianBridge T a b W (τ u) ω :=
      mul_pos (by positivity) (hpos (τ u) ⟨zero_le, (hτ_lt u).le⟩)
    rw [hid u] at h1
    linarith
  · intro hno t ht
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · have hsub_pos : 0 < (T : ℝ) - (t : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)
      let u : ℝ≥0 := ⟨(T : ℝ) * (t : ℝ) / ((T : ℝ) - (t : ℝ)),
        div_nonneg (mul_nonneg T.coe_nonneg t.coe_nonneg) hsub_pos.le⟩
      have hτu : τ u = t := by
        ext
        change (T : ℝ) * ((T : ℝ) * (t : ℝ) / ((T : ℝ) - (t : ℝ))) /
          ((T : ℝ) + (T : ℝ) * (t : ℝ) / ((T : ℝ) - (t : ℝ))) = (t : ℝ)
        have hsum_eq : (T : ℝ) + (T : ℝ) * (t : ℝ) / ((T : ℝ) - (t : ℝ)) =
            (T : ℝ) ^ 2 / ((T : ℝ) - (t : ℝ)) := by
          field_simp [hsub_pos.ne']; ring
        rw [hsum_eq]
        field_simp [hT_ne, hsub_pos.ne']
      have hu_gt : -a < projectiveBrownian T W u ω + b / (T : ℝ) * (u : ℝ) :=
        lt_of_not_ge fun hle ↦ hno ⟨u, hle⟩
      have hprod_pos : 0 < (1 + (u : ℝ) / (T : ℝ)) * pinnedBrownianBridge T a b W t ω := by
        rw [← hτu, hid u]
        linarith
      exact (mul_pos_iff_of_pos_left (by positivity : 0 < 1 + (u : ℝ) / (T : ℝ))).mp hprod_pos
    · simpa [pinnedBrownianBridge_self] using hb

/-- **Exact positivity probability of an endpoint-pinned Brownian bridge**: for any
`IsBrownianReal W P`, horizon `T > 0`, and strictly positive endpoints `a > 0`, `b > 0`,
`P.real {ω | ∀ t ∈ Set.Icc 0 T, 0 < pinnedBrownianBridge T a b W t ω} = 1 - exp (-2 a b / T)`. -/
theorem IsBrownianReal.measureReal_forall_pinnedBrownianBridge_pos (hW : IsBrownianReal W P)
    {T : ℝ≥0} (hT : 0 < T) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    P.real {ω | ∀ t ∈ Set.Icc 0 T, 0 < pinnedBrownianBridge T a b W t ω} =
      1 - Real.exp (-2 * a * b / (T : ℝ)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let S : Set Ω := {ω | ∀ t ∈ Set.Icc 0 T, 0 < pinnedBrownianBridge T a b W t ω}
  let E : Set Ω := {ω | ∃ u : ℝ≥0, projectiveBrownian T W u ω + b / (T : ℝ) * (u : ℝ) ≤ -a}
  have hSE : S = Eᶜ := by
    ext ω
    exact pinnedBridge_forall_pos_iff_not_exists_projectiveBrownian_le hT a hb W ω
  have hE_null : NullMeasurableSet E P := by
    rw [show E = Sᶜ by rw [hSE, compl_compl]]
    exact (nullMeasurableSet_forall_pinnedBrownianBridge_pos hW hT a b).compl
  change P.real S = 1 - Real.exp (-2 * a * b / (T : ℝ))
  rw [hSE, probReal_compl_eq_one_sub₀ hE_null,
    (isBrownianReal_projectiveBrownian hW hT).measureReal_exists_linearDrift_le_eq
      (div_pos hb (NNReal.coe_pos.mpr hT)) ha]
  congr 2
  ring

/-- Extended-real measure form of `IsBrownianReal.measureReal_forall_pinnedBrownianBridge_pos`. -/
theorem IsBrownianReal.measure_forall_pinnedBrownianBridge_pos (hW : IsBrownianReal W P)
    {T : ℝ≥0} (hT : 0 < T) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    P {ω | ∀ t ∈ Set.Icc 0 T, 0 < pinnedBrownianBridge T a b W t ω} =
      ENNReal.ofReal (1 - Real.exp (-2 * a * b / (T : ℝ))) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [← hW.measureReal_forall_pinnedBrownianBridge_pos hT ha hb, Measure.real_def,
    ENNReal.ofReal_toReal (measure_ne_top P _)]

/-- **Terminal-endpoint boundary sharpness (`b ≤ 0`)**: when `b ≤ 0`, the event
`{ω | ∀ t ∈ Set.Icc 0 T, 0 < pinnedBrownianBridge T a b W t ω}` is empty, hence has measure `0`. -/
theorem measure_pinnedBridge_pos_eq_zero_of_right_nonpos (P : Measure Ω)
    (T : ℝ≥0) (a : ℝ) {b : ℝ} (hb : b ≤ 0) (W : ℝ≥0 → Ω → ℝ) :
    P {ω | ∀ t ∈ Set.Icc 0 T, 0 < pinnedBrownianBridge T a b W t ω} = 0 := by
  have hempty : {ω | ∀ t ∈ Set.Icc 0 T, 0 < pinnedBrownianBridge T a b W t ω} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun ω hpos ↦
      lt_irrefl _ ((pinnedBrownianBridge_self T a b W ω ▸ hpos T ⟨zero_le, le_rfl⟩).trans_le hb)
  rw [hempty, measure_empty]

/-- Real-valued probability version of `measure_pinnedBridge_pos_eq_zero_of_right_nonpos`. -/
theorem measureReal_pinnedBridge_pos_eq_zero_of_right_nonpos (P : Measure Ω)
    (T : ℝ≥0) (a : ℝ) {b : ℝ} (hb : b ≤ 0) (W : ℝ≥0 → Ω → ℝ) :
    P.real {ω | ∀ t ∈ Set.Icc 0 T, 0 < pinnedBrownianBridge T a b W t ω} = 0 := by
  rw [Measure.real_def, measure_pinnedBridge_pos_eq_zero_of_right_nonpos P T a hb,
    ENNReal.toReal_zero]

/-- **Initial-endpoint boundary sharpness (`a ≤ 0`)**: for `0 < T` and `a ≤ 0`, any pre-Brownian
motion `W` satisfies `P {ω | ∀ t ∈ Set.Icc 0 T, 0 < pinnedBrownianBridge T a b W t ω} = 0`. -/
theorem IsPreBrownianReal.measure_pinnedBridge_pos_eq_zero_of_left_nonpos
    (hW : IsPreBrownianReal W P) {T : ℝ≥0} (hT : 0 < T) {a : ℝ} (ha : a ≤ 0) (b : ℝ) :
    P {ω | ∀ t ∈ Set.Icc 0 T, 0 < pinnedBrownianBridge T a b W t ω} = 0 := by
  refine measure_mono_null (t := {ω | ¬ pinnedBrownianBridge T a b W 0 ω = a})
    (fun ω hpos h0 ↦ ?_) (ae_iff.mp (ae_pinnedBrownianBridge_zero hW hT a b))
  have hlt := hpos 0 ⟨le_rfl, zero_le⟩
  rw [h0] at hlt
  exact lt_irrefl _ (hlt.trans_le ha)

/-- Real-valued probability version of
`IsPreBrownianReal.measure_pinnedBridge_pos_eq_zero_of_left_nonpos`. -/
theorem IsPreBrownianReal.measureReal_pinnedBridge_pos_eq_zero_of_left_nonpos
    (hW : IsPreBrownianReal W P) {T : ℝ≥0} (hT : 0 < T) {a : ℝ} (ha : a ≤ 0) (b : ℝ) :
    P.real {ω | ∀ t ∈ Set.Icc 0 T, 0 < pinnedBrownianBridge T a b W t ω} = 0 := by
  rw [Measure.real_def, hW.measure_pinnedBridge_pos_eq_zero_of_left_nonpos hT ha b,
    ENNReal.toReal_zero]

/-- **Variance-scaled endpoint-pinned Brownian bridge survival formula**: for `IsBrownianReal W P`,
`T > 0`, diffusivity `σ > 0`, and endpoints `a > 0`, `b > 0`,
`P.real {ω | ∀ t ∈ Icc 0 T, 0 < (1 - t/T) a + (t/T) b + σ * brownianBridge T W t ω} =
1 - exp (-2 a b / (σ² T))`. -/
theorem IsBrownianReal.measureReal_forall_scaledPinnedBridge_pos (hW : IsBrownianReal W P)
    {T : ℝ≥0} (hT : 0 < T) {σ a b : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b) :
    P.real {ω | ∀ t ∈ Set.Icc 0 T,
      0 < (1 - (t : ℝ) / (T : ℝ)) * a + ((t : ℝ) / (T : ℝ)) * b +
        σ * brownianBridge T W t ω} =
      1 - Real.exp (-2 * a * b / (σ ^ 2 * (T : ℝ))) := by
  have hset : {ω | ∀ t ∈ Set.Icc 0 T,
      0 < (1 - (t : ℝ) / (T : ℝ)) * a + ((t : ℝ) / (T : ℝ)) * b +
        σ * brownianBridge T W t ω} =
      {ω | ∀ t ∈ Set.Icc 0 T, 0 < pinnedBrownianBridge T (a / σ) (b / σ) W t ω} := by
    ext ω
    refine forall₂_congr fun t ht ↦ ?_
    rw [pinnedBrownianBridge_of_le hT ht.2]
    have hmul : (1 - (t : ℝ) / (T : ℝ)) * a + ((t : ℝ) / (T : ℝ)) * b +
        σ * brownianBridge T W t ω =
        σ * ((1 - (t : ℝ) / (T : ℝ)) * (a / σ) + ((t : ℝ) / (T : ℝ)) * (b / σ) +
          brownianBridge T W t ω) := by
      field_simp [hσ.ne']
    rw [hmul, mul_pos_iff_of_pos_left hσ]
  rw [hset, hW.measureReal_forall_pinnedBrownianBridge_pos hT (div_pos ha hσ) (div_pos hb hσ)]
  congr 2
  field_simp [hσ.ne']

/-- Extended-real measure form of `IsBrownianReal.measureReal_forall_scaledPinnedBridge_pos`. -/
theorem IsBrownianReal.measure_forall_scaledPinnedBridge_pos (hW : IsBrownianReal W P)
    {T : ℝ≥0} (hT : 0 < T) {σ a b : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b) :
    P {ω | ∀ t ∈ Set.Icc 0 T,
      0 < (1 - (t : ℝ) / (T : ℝ)) * a + ((t : ℝ) / (T : ℝ)) * b +
        σ * brownianBridge T W t ω} =
      ENNReal.ofReal (1 - Real.exp (-2 * a * b / (σ ^ 2 * (T : ℝ)))) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [← hW.measureReal_forall_scaledPinnedBridge_pos hT hσ ha hb, Measure.real_def,
    ENNReal.ofReal_toReal (measure_ne_top P _)]

end PinnedBridgeSurvival

/-! ### Fubini terminal-value disintegration for drifted Brownian motion staying positive -/

section TerminalDisintegration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private lemma hasLaw_terminal_drift (hW : IsPreBrownianReal W P) (T : ℝ≥0)
    {σ : ℝ} (hσ : 0 < σ) (a s : ℝ) :
    HasLaw (fun ω ↦ a + s * (T : ℝ) + σ * W T ω)
      (gaussianReal (a + s * (T : ℝ)) (NNReal.mk (σ ^ 2 * (T : ℝ)) (by positivity))) P := by
  have h1 := gaussianReal_const_mul (hW.hasLaw_eval T) σ
  have h2 := gaussianReal_const_add h1 (a + s * (T : ℝ))
  have hvar : NNReal.mk (σ ^ 2) (sq_nonneg σ) * T =
      NNReal.mk (σ ^ 2 * (T : ℝ)) (by positivity) := by
    ext; simp [NNReal.coe_mul]
  have hmean : σ * (0 : ℝ) + (a + s * (T : ℝ)) = a + s * (T : ℝ) := by ring
  change HasLaw _ (gaussianReal _ (NNReal.mk (σ ^ 2) (sq_nonneg σ) * T)) P at h2
  rwa [hvar, hmean] at h2

private lemma gaussianPDFReal_drift_eq (T : ℝ≥0) {σ : ℝ} (hσ : 0 < σ) (a s y : ℝ) :
    gaussianPDFReal (a + s * (T : ℝ)) (NNReal.mk (σ ^ 2 * (T : ℝ)) (by positivity)) y =
      (σ * Real.sqrt (2 * Real.pi * (T : ℝ)))⁻¹ *
        Real.exp (-(y - (a + s * (T : ℝ))) ^ 2 / (2 * σ ^ 2 * (T : ℝ))) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_mk]
  have hsqrt : Real.sqrt (2 * Real.pi * (σ ^ 2 * (T : ℝ))) =
      σ * Real.sqrt (2 * Real.pi * (T : ℝ)) := by
    rw [show 2 * Real.pi * (σ ^ 2 * (T : ℝ)) = σ ^ 2 * (2 * Real.pi * (T : ℝ)) by ring,
      Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have hexp : -(y - (a + s * (T : ℝ))) ^ 2 / (2 * (σ ^ 2 * (T : ℝ))) =
      -(y - (a + s * (T : ℝ))) ^ 2 / (2 * σ ^ 2 * (T : ℝ)) := by ring_nf
  rw [hsqrt, hexp]

/-- **Terminal-value Fubini disintegration (`lintegral` against `gaussianReal`)**: for any
`IsBrownianReal W P`, `T > 0`, `σ > 0`, initial height `a > 0`, drift `s : ℝ`, and measurable
`f : ℝ → ℝ≥0∞`, integrating `f (a + s T + σ W_T)` over the event that `a + s t + σ W_t > 0` for
all `t ∈ [0, T]` equals integrating `f y * ENNReal.ofReal (1 - exp (-2 a y / (σ² T)))` over
`y ∈ (0, ∞)` against `gaussianReal (a + s T) (σ² T)`. -/
theorem IsBrownianReal.setLIntegral_forall_drift_pos_eq (hW : IsBrownianReal W P)
    {T : ℝ≥0} (hT : 0 < T) {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a) (s : ℝ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in {ω | ∀ t ∈ Set.Icc 0 T, 0 < a + s * (t : ℝ) + σ * W t ω},
        f (a + s * (T : ℝ) + σ * W T ω) ∂P =
      ∫⁻ y in Set.Ioi 0,
        f y * ENNReal.ofReal (1 - Real.exp (-2 * a * y / (σ ^ 2 * (T : ℝ))))
          ∂(gaussianReal (a + s * (T : ℝ)) (NNReal.mk (σ ^ 2 * (T : ℝ)) (by positivity))) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hT_ne : (T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
  let B_dyad : Ω → (ℕ × ℕ → ℝ) := fun ω p ↦ brownianBridge T W (dyadicGrid T p.1 p.2) ω
  let Y : Ω → ℝ := fun ω ↦ a + s * (T : ℝ) + σ * W T ω
  let Z : Ω → (ℕ × ℕ → ℝ) × ℝ := fun ω ↦ (B_dyad ω, Y ω)
  have hB_ae : AEMeasurable B_dyad P :=
    aemeasurable_pi_iff.mpr fun p ↦ aemeasurable_brownianBridge_eval hW.toIsPreBrownianReal T _
  have hY_law := hasLaw_terminal_drift hW.toIsPreBrownianReal T hσ a s
  have hY_ae : AEMeasurable Y P := hY_law.aemeasurable
  have hZ_ae : AEMeasurable Z P := hB_ae.prodMk hY_ae
  have hindep : IndepFun B_dyad Y P :=
    (indepFun_brownianBridge_eval hW.toIsPreBrownianReal hT).comp
      (φ := fun (γ : ℝ≥0 → ℝ) (p : ℕ × ℕ) ↦ γ (dyadicGrid T p.1 p.2))
      (ψ := fun w : ℝ ↦ a + s * (T : ℝ) + σ * w)
      (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply _) (by fun_prop)
  have hmap_prod : P.map Z = (P.map B_dyad).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hB_ae hY_ae).mp hindep
  have : IsProbabilityMeasure (P.map B_dyad) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hB_ae .univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map Y) := hY_law.map_eq ▸ inferInstance
  let E : Set ((ℕ × ℕ → ℝ) × ℝ) :=
    ⋃ n : ℕ, ⋂ m : ℕ, ⋂ k ∈ Finset.range (2 ^ m + 1),
      {q : (ℕ × ℕ → ℝ) × ℝ | ((n : ℝ) + 1)⁻¹ ≤
        (1 - (dyadicGrid T m k : ℝ) / (T : ℝ)) * a +
          ((dyadicGrid T m k : ℝ) / (T : ℝ)) * q.2 + σ * q.1 (m, k)}
  have hE_meas : MeasurableSet E := by
    refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iInter fun m ↦
      MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le measurable_const ?_
    exact (measurable_const.add (measurable_snd.const_mul _)).add
      ((by fun_prop : Measurable fun q : (ℕ × ℕ → ℝ) × ℝ ↦ q.1 (m, k)).const_mul σ)
  have hcont_interp (y : ℝ) {ω : Ω} (hcont : Continuous fun t ↦ brownianBridge T W t ω) :
      Continuous fun t : ℝ≥0 ↦
        (1 - (t : ℝ) / (T : ℝ)) * a + ((t : ℝ) / (T : ℝ)) * y +
          σ * brownianBridge T W t ω := by
    have hlin : Continuous fun t : ℝ≥0 ↦ (t : ℝ) / (T : ℝ) :=
      NNReal.continuous_coe.div_const (T : ℝ)
    exact (((continuous_const.sub hlin).mul continuous_const).add
      (hlin.mul continuous_const)).add (continuous_const.mul hcont)
  have hchord (ω : Ω) {t : ℝ≥0} (ht : t ≤ T) :
      a + s * (t : ℝ) + σ * W t ω =
        (1 - (t : ℝ) / (T : ℝ)) * a + ((t : ℝ) / (T : ℝ)) * Y ω +
          σ * brownianBridge T W t ω := by
    dsimp only [Y]; rw [brownianBridge_of_le hT ht]; field_simp [hT_ne]; ring
  let S : Set Ω := {ω | ∀ t ∈ Set.Icc 0 T, 0 < a + s * (t : ℝ) + σ * W t ω}
  have hS_ae : S =ᵐ[P] Z ⁻¹' E := by
    filter_upwards [ae_continuous_brownianBridge hW T] with ω hcont
    refine (forall₂_congr fun t ht ↦ by rw [hchord ω ht.2]).trans ?_
    simpa [Z, B_dyad, E] using forall_Icc_pos_iff_dyadic (T := T) (hcont_interp (Y ω) hcont)
  let F : (ℕ × ℕ → ℝ) × ℝ → ℝ≥0∞ := E.indicator fun q ↦ f q.2
  have hF_meas : Measurable F := (hf.comp measurable_snd).indicator hE_meas
  have hlhs : ∫⁻ ω in S, f (Y ω) ∂P = ∫⁻ q, F q ∂((P.map B_dyad).prod (P.map Y)) := by
    rw [Measure.restrict_congr_set hS_ae,
      ← lintegral_indicator₀ (hZ_ae.nullMeasurableSet_preimage hE_meas)]
    have hind_comp : (Z ⁻¹' E).indicator (fun ω ↦ f (Y ω)) = fun ω ↦ F (Z ω) := by
      ext ω; by_cases hω : Z ω ∈ E <;> simp [F, Z, hω]
    rw [hind_comp, ← lintegral_map' hF_meas.aemeasurable hZ_ae, hmap_prod]
  rw [hlhs, lintegral_prod_symm _ hF_meas.aemeasurable]
  have hslice (y : ℝ) :
      (∫⁻ δ, F (δ, y) ∂(P.map B_dyad)) =
        (Set.Ioi (0 : ℝ)).indicator
          (fun z ↦ f z * ENNReal.ofReal (1 - Real.exp (-2 * a * z / (σ ^ 2 * (T : ℝ))))) y := by
    let Ey : Set (ℕ × ℕ → ℝ) := {δ | (δ, y) ∈ E}
    have hEy_meas : MeasurableSet Ey := hE_meas.preimage (measurable_id.prodMk measurable_const)
    have hF_slice : (fun δ ↦ F (δ, y)) = Ey.indicator fun _ ↦ f y := by
      ext δ; by_cases hδ : (δ, y) ∈ E <;> simp [F, Ey, hδ]
    rw [hF_slice, lintegral_indicator hEy_meas, setLIntegral_const,
      Measure.map_apply_of_aemeasurable hB_ae hEy_meas]
    by_cases hy : 0 < y
    · rw [Set.indicator_of_mem hy]
      have hEy_ae : B_dyad ⁻¹' Ey =ᵐ[P]
          {ω | ∀ t ∈ Set.Icc 0 T,
            0 < (1 - (t : ℝ) / (T : ℝ)) * a + ((t : ℝ) / (T : ℝ)) * y +
              σ * brownianBridge T W t ω} := by
        filter_upwards [ae_continuous_brownianBridge hW T] with ω hcont
        simpa [Ey, B_dyad, E] using
          (forall_Icc_pos_iff_dyadic (T := T) (hcont_interp y hcont)).symm
      rw [measure_congr hEy_ae, hW.measure_forall_scaledPinnedBridge_pos hT hσ ha hy]
    · rw [Set.indicator_of_notMem hy]
      have hy_le : y ≤ 0 := le_of_not_gt hy
      have hempty : B_dyad ⁻¹' Ey = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun ω hmem ↦ ?_
        simp only [Set.mem_preimage, Ey, E, Set.mem_iUnion, Set.mem_iInter] at hmem
        obtain ⟨n, hn⟩ := hmem
        have h01 := hn 0 1 (by simp)
        simp only [Set.mem_ofPred, B_dyad, dyadicGrid_zero_one, div_self hT_ne,
          brownianBridge_self] at h01
        linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
      rw [hempty, measure_empty, mul_zero]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ioi, hY_law.map_eq]

/-- Driftless (`s = 0`) specialization of `IsBrownianReal.setLIntegral_forall_drift_pos_eq`. -/
theorem IsBrownianReal.setLIntegral_forall_add_mul_pos_eq (hW : IsBrownianReal W P)
    {T : ℝ≥0} (hT : 0 < T) {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in {ω | ∀ t ∈ Set.Icc 0 T, 0 < a + σ * W t ω},
        f (a + σ * W T ω) ∂P =
      ∫⁻ y in Set.Ioi 0,
        f y * ENNReal.ofReal (1 - Real.exp (-2 * a * y / (σ ^ 2 * (T : ℝ))))
          ∂(gaussianReal a (NNReal.mk (σ ^ 2 * (T : ℝ)) (by positivity))) := by
  simpa using hW.setLIntegral_forall_drift_pos_eq hT hσ ha 0 hf

/-- **Terminal-value Fubini disintegration (`lintegral` with explicit Lebesgue density)**:
expresses `IsBrownianReal.setLIntegral_forall_drift_pos_eq` directly against Lebesgue measure on
`(0, ∞)` using the Gaussian density `(σ √(2 π T))⁻¹ exp (-(y - (a + s T))² / (2 σ² T))`. -/
theorem IsBrownianReal.setLIntegral_forall_drift_pos_eq_volume (hW : IsBrownianReal W P)
    {T : ℝ≥0} (hT : 0 < T) {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a) (s : ℝ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in {ω | ∀ t ∈ Set.Icc 0 T, 0 < a + s * (t : ℝ) + σ * W t ω},
        f (a + s * (T : ℝ) + σ * W T ω) ∂P =
      ∫⁻ y in Set.Ioi 0,
        f y * ENNReal.ofReal (1 - Real.exp (-2 * a * y / (σ ^ 2 * (T : ℝ)))) *
          ENNReal.ofReal ((σ * Real.sqrt (2 * Real.pi * (T : ℝ)))⁻¹ *
            Real.exp (-(y - (a + s * (T : ℝ))) ^ 2 / (2 * σ ^ 2 * (T : ℝ)))) := by
  rw [hW.setLIntegral_forall_drift_pos_eq hT hσ ha s hf]
  let v : ℝ≥0 := NNReal.mk (σ ^ 2 * (T : ℝ)) (by positivity)
  have hv : v ≠ 0 := by
    intro hv0
    have hpos : (0 : ℝ) < (v : ℝ) := mul_pos (sq_pos_of_pos hσ) (NNReal.coe_pos.mpr hT)
    rw [hv0, NNReal.coe_zero] at hpos
    exact lt_irrefl 0 hpos
  have hker_meas : Measurable (fun y : ℝ ↦
      f y * ENNReal.ofReal (1 - Real.exp (-2 * a * y / (σ ^ 2 * (T : ℝ))))) :=
    hf.mul (ENNReal.measurable_ofReal.comp (by fun_prop))
  rw [gaussianReal_of_var_ne_zero _ hv,
    setLIntegral_withDensity_eq_setLIntegral_mul volume (measurable_gaussianPDF _ _) hker_meas
      measurableSet_Ioi]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  simp only [Pi.mul_apply]
  rw [congr_fun (gaussianPDF_def _ _) y, gaussianPDFReal_drift_eq T hσ a s y, mul_comm]

private lemma nullMeasurableSet_forall_drift_pos (hW : IsBrownianReal W P)
    (T : ℝ≥0) (σ a s : ℝ) :
    NullMeasurableSet {ω | ∀ t ∈ Set.Icc 0 T, 0 < a + s * (t : ℝ) + σ * W t ω} P := by
  let D : Set Ω := ⋃ n : ℕ, ⋂ m : ℕ, ⋂ k ∈ Finset.range (2 ^ m + 1),
    {ω | ((n : ℝ) + 1)⁻¹ ≤
      a + s * (dyadicGrid T m k : ℝ) + σ * W (dyadicGrid T m k) ω}
  have hD_null : NullMeasurableSet D P := by
    refine NullMeasurableSet.iUnion fun n ↦ NullMeasurableSet.iInter fun m ↦
      NullMeasurableSet.iInter fun k ↦ NullMeasurableSet.iInter fun _ ↦ ?_
    exact (((hW.aemeasurable _).const_mul σ).const_add _).nullMeasurableSet_preimage
      measurableSet_Ici
  have heq : D =ᵐ[P] {ω | ∀ t ∈ Set.Icc 0 T, 0 < a + s * (t : ℝ) + σ * W t ω} := by
    filter_upwards [hW.cont] with ω hcont
    have hcont_d : Continuous (fun t : ℝ≥0 ↦ a + s * (t : ℝ) + σ * W t ω) :=
      (continuous_const.add (continuous_const.mul NNReal.continuous_coe)).add
        (continuous_const.mul hcont)
    simpa [D] using (forall_Icc_pos_iff_dyadic (T := T) hcont_d).symm
  exact hD_null.congr heq

private lemma exists_measurable_ae_eq_forall_drift_pos (hW : IsBrownianReal W P)
    (T : ℝ≥0) {σ : ℝ} (hσ : 0 < σ) (a s : ℝ) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioi 0)
      (gaussianReal (a + s * (T : ℝ)) (NNReal.mk (σ ^ 2 * (T : ℝ)) (by positivity)))) :
    ∃ g₁ : ℝ → ℝ, Measurable g₁ ∧
      IntegrableOn g₁ (Set.Ioi 0)
        (gaussianReal (a + s * (T : ℝ)) (NNReal.mk (σ ^ 2 * (T : ℝ)) (by positivity))) ∧
      g =ᵐ[(gaussianReal (a + s * (T : ℝ))
        (NNReal.mk (σ ^ 2 * (T : ℝ)) (by positivity))).restrict (Set.Ioi 0)] g₁ ∧
      (fun ω ↦ g (a + s * (T : ℝ) + σ * W T ω)) =ᵐ[P.restrict
        {ω | ∀ t ∈ Set.Icc 0 T, 0 < a + s * (t : ℝ) + σ * W t ω}]
        fun ω ↦ g₁ (a + s * (T : ℝ) + σ * W T ω) := by
  let γ : Measure ℝ :=
    gaussianReal (a + s * (T : ℝ)) (NNReal.mk (σ ^ 2 * (T : ℝ)) (by positivity))
  let Y : Ω → ℝ := fun ω ↦ a + s * (T : ℝ) + σ * W T ω
  let S : Set Ω := {ω | ∀ t ∈ Set.Icc 0 T, 0 < a + s * (t : ℝ) + σ * W t ω}
  have hS_null : NullMeasurableSet S P := nullMeasurableSet_forall_drift_pos hW T σ a s
  have hY_law := hasLaw_terminal_drift hW.toIsPreBrownianReal T hσ a s
  let g₀ : ℝ → ℝ := (Set.Ioi 0).indicator g
  have hg₀_int : Integrable g₀ γ := (integrable_indicator_iff measurableSet_Ioi).mpr hg
  let g₁ : ℝ → ℝ := hg₀_int.aestronglyMeasurable.mk g₀
  have hg₀_ae : g₀ =ᵐ[γ] g₁ := hg₀_int.aestronglyMeasurable.ae_eq_mk
  have hg₀_ae_map : g₀ =ᵐ[P.map Y] g₁ := hY_law.map_eq.symm ▸ hg₀_ae
  refine ⟨g₁, hg₀_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
    (hg₀_int.congr hg₀_ae).integrableOn, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae hg₀_ae, ae_restrict_mem measurableSet_Ioi] with y heq hy
    rw [← heq]; exact (Set.indicator_of_mem hy g).symm
  · filter_upwards [ae_restrict_of_ae (ae_of_ae_map hY_law.aemeasurable hg₀_ae_map),
      ae_restrict_mem₀ hS_null] with ω heq hω
    rw [← heq]; exact (Set.indicator_of_mem (hω T ⟨zero_le, le_rfl⟩) g).symm

/-- **Integrability transfer under terminal-value disintegration**: if `g : ℝ → ℝ` is
`IntegrableOn` `(0, ∞)` under `gaussianReal (a + s T) (σ² T)`, then `ω ↦ g (a + s T + σ W_T ω)`
is `IntegrableOn` `{ω | ∀ t ∈ Icc 0 T, 0 < a + s t + σ W_t ω}` under `P`. -/
theorem IsBrownianReal.integrableOn_forall_drift_pos (hW : IsBrownianReal W P)
    {T : ℝ≥0} (hT : 0 < T) {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a) (s : ℝ)
    {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioi 0)
      (gaussianReal (a + s * (T : ℝ)) (NNReal.mk (σ ^ 2 * (T : ℝ)) (by positivity)))) :
    IntegrableOn (fun ω ↦ g (a + s * (T : ℝ) + σ * W T ω))
      {ω | ∀ t ∈ Set.Icc 0 T, 0 < a + s * (t : ℝ) + σ * W t ω} P := by
  obtain ⟨g₁, hg₁_meas, hg₁_int, _, hgY_ae⟩ :=
    exists_measurable_ae_eq_forall_drift_pos hW T hσ a s hg
  have hY_ae := (hasLaw_terminal_drift hW.toIsPreBrownianReal T hσ a s).aemeasurable
  refine (Integrable.congr ?_ hgY_ae.symm)
  refine ⟨(hg₁_meas.comp_aemeasurable
    (hY_ae.mono_measure Measure.restrict_le_self)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  change (∫⁻ ω in {ω | ∀ t ∈ Set.Icc 0 T, 0 < a + s * (t : ℝ) + σ * W t ω},
    ‖g₁ (a + s * (T : ℝ) + σ * W T ω)‖ₑ ∂P) < ⊤
  rw [hW.setLIntegral_forall_drift_pos_eq hT hσ ha s hg₁_meas.eNorm]
  refine (setLIntegral_mono' measurableSet_Ioi fun y _ ↦ ?_).trans_lt hg₁_int.hasFiniteIntegral
  have hle1 : ENNReal.ofReal (1 - Real.exp (-2 * a * y / (σ ^ 2 * (T : ℝ)))) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-2 * a * y / (σ ^ 2 * (T : ℝ)))])
  simpa using mul_le_mul_right hle1 ‖g₁ y‖ₑ

/-- **Terminal-value Fubini disintegration (Bochner `∫` against `gaussianReal`)**: for any
`IsBrownianReal W P`, `T > 0`, `σ > 0`, `a > 0`, `s : ℝ`, and `g : ℝ → ℝ` integrable on `(0, ∞)`
under `gaussianReal (a + s T) (σ² T)`,
`∫ ω in {∀ t ∈ Icc 0 T, 0 < a + s t + σ W_t ω}, g (a + s T + σ W_T ω) ∂P =
∫ y in Ioi 0, g y * (1 - exp (-2 a y / (σ² T))) ∂gaussianReal (a + s T) (σ² T)`. -/
theorem IsBrownianReal.setIntegral_forall_drift_pos_eq (hW : IsBrownianReal W P)
    {T : ℝ≥0} (hT : 0 < T) {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a) (s : ℝ)
    {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioi 0)
      (gaussianReal (a + s * (T : ℝ)) (NNReal.mk (σ ^ 2 * (T : ℝ)) (by positivity)))) :
    ∫ ω in {ω | ∀ t ∈ Set.Icc 0 T, 0 < a + s * (t : ℝ) + σ * W t ω},
        g (a + s * (T : ℝ) + σ * W T ω) ∂P =
      ∫ y in Set.Ioi 0,
        g y * (1 - Real.exp (-2 * a * y / (σ ^ 2 * (T : ℝ))))
          ∂(gaussianReal (a + s * (T : ℝ)) (NNReal.mk (σ ^ 2 * (T : ℝ)) (by positivity))) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  obtain ⟨g₁, hg₁_meas, hg₁_int_on, hg_ae_Ioi, hgY_ae_S⟩ :=
    exists_measurable_ae_eq_forall_drift_pos hW T hσ a s hg
  let ker : ℝ → ℝ := fun y ↦ 1 - Real.exp (-2 * a * y / (σ ^ 2 * (T : ℝ)))
  have hker_meas : Measurable ker := by fun_prop
  have hker_bounds {y : ℝ} (hy : y ∈ Set.Ioi (0 : ℝ)) : 0 ≤ ker y ∧ ker y ≤ 1 := by
    have hexp_lt : Real.exp (-2 * a * y / (σ ^ 2 * (T : ℝ))) < 1 :=
      Real.exp_lt_one_iff.mpr
        (div_neg_of_neg_of_pos (by nlinarith [Set.mem_Ioi.mp hy]) (by positivity))
    exact ⟨by linarith, by linarith [Real.exp_pos (-2 * a * y / (σ ^ 2 * (T : ℝ)))]⟩
  have hg₁_ker_int : IntegrableOn (fun y ↦ g₁ y * ker y) (Set.Ioi 0)
      (gaussianReal (a + s * (T : ℝ)) (NNReal.mk (σ ^ 2 * (T : ℝ)) (by positivity))) := by
    refine Integrable.mono hg₁_int_on (hg₁_meas.mul hker_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    obtain ⟨h0, h1⟩ := hker_bounds hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  have hg₁Y_int : IntegrableOn (fun ω ↦ g₁ (a + s * (T : ℝ) + σ * W T ω))
      {ω | ∀ t ∈ Set.Icc 0 T, 0 < a + s * (t : ℝ) + σ * W t ω} P :=
    hW.integrableOn_forall_drift_pos hT hσ ha s hg₁_int_on
  have hker_ae :
      (fun y ↦ g y * (1 - Real.exp (-2 * a * y / (σ ^ 2 * (T : ℝ))))) =ᵐ[(gaussianReal
        (a + s * (T : ℝ)) (NNReal.mk (σ ^ 2 * (T : ℝ)) (by positivity))).restrict (Set.Ioi 0)]
      fun y ↦ g₁ y * ker y :=
    hg_ae_Ioi.mono fun y hy ↦ by dsimp only [ker]; rw [hy]
  rw [integral_congr_ae hgY_ae_S, integral_congr_ae hker_ae,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg₁Y_int,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg₁_ker_int]
  have hpos_eq :
      (∫⁻ ω in {ω | ∀ t ∈ Set.Icc 0 T, 0 < a + s * (t : ℝ) + σ * W t ω},
          ENNReal.ofReal (g₁ (a + s * (T : ℝ) + σ * W T ω)) ∂P) =
        ∫⁻ y in Set.Ioi 0, ENNReal.ofReal (g₁ y * ker y)
          ∂(gaussianReal (a + s * (T : ℝ)) (NNReal.mk (σ ^ 2 * (T : ℝ)) (by positivity))) := by
    rw [show (fun ω ↦ ENNReal.ofReal (g₁ (a + s * (T : ℝ) + σ * W T ω))) =
        fun ω ↦ (fun z ↦ ENNReal.ofReal (g₁ z)) (a + s * (T : ℝ) + σ * W T ω) from rfl,
      hW.setLIntegral_forall_drift_pos_eq hT hσ ha s hg₁_meas.ennreal_ofReal]
    exact setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦
      (ENNReal.ofReal_mul' (hker_bounds hy).1).symm
  have hneg_eq :
      (∫⁻ ω in {ω | ∀ t ∈ Set.Icc 0 T, 0 < a + s * (t : ℝ) + σ * W t ω},
          ENNReal.ofReal (-g₁ (a + s * (T : ℝ) + σ * W T ω)) ∂P) =
        ∫⁻ y in Set.Ioi 0, ENNReal.ofReal (-(g₁ y * ker y))
          ∂(gaussianReal (a + s * (T : ℝ)) (NNReal.mk (σ ^ 2 * (T : ℝ)) (by positivity))) := by
    rw [hW.setLIntegral_forall_drift_pos_eq hT hσ ha s
      (f := fun z ↦ ENNReal.ofReal (-g₁ z)) hg₁_meas.neg.ennreal_ofReal]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [← neg_mul]
    exact (ENNReal.ofReal_mul' (hker_bounds hy).1).symm
  rw [hpos_eq, hneg_eq]

/-- Driftless (`s = 0`) specialization of `IsBrownianReal.setIntegral_forall_drift_pos_eq`. -/
theorem IsBrownianReal.setIntegral_forall_add_mul_pos_eq (hW : IsBrownianReal W P)
    {T : ℝ≥0} (hT : 0 < T) {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a)
    {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioi 0)
      (gaussianReal a (NNReal.mk (σ ^ 2 * (T : ℝ)) (by positivity)))) :
    ∫ ω in {ω | ∀ t ∈ Set.Icc 0 T, 0 < a + σ * W t ω},
        g (a + σ * W T ω) ∂P =
      ∫ y in Set.Ioi 0,
        g y * (1 - Real.exp (-2 * a * y / (σ ^ 2 * (T : ℝ))))
          ∂(gaussianReal a (NNReal.mk (σ ^ 2 * (T : ℝ)) (by positivity))) := by
  simpa using hW.setIntegral_forall_drift_pos_eq hT hσ ha 0 (by simpa using hg)

/-- **Terminal-value Fubini disintegration (Bochner `∫` with explicit Lebesgue density)**:
expresses `IsBrownianReal.setIntegral_forall_drift_pos_eq` directly against Lebesgue measure on
`(0, ∞)` using `(σ √(2 π T))⁻¹ exp (-(y - (a + s T))² / (2 σ² T))`. -/
theorem IsBrownianReal.setIntegral_forall_drift_pos_eq_volume (hW : IsBrownianReal W P)
    {T : ℝ≥0} (hT : 0 < T) {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a) (s : ℝ)
    {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioi 0)
      (gaussianReal (a + s * (T : ℝ)) (NNReal.mk (σ ^ 2 * (T : ℝ)) (by positivity)))) :
    ∫ ω in {ω | ∀ t ∈ Set.Icc 0 T, 0 < a + s * (t : ℝ) + σ * W t ω},
        g (a + s * (T : ℝ) + σ * W T ω) ∂P =
      ∫ y in Set.Ioi 0,
        g y * (1 - Real.exp (-2 * a * y / (σ ^ 2 * (T : ℝ)))) *
          ((σ * Real.sqrt (2 * Real.pi * (T : ℝ)))⁻¹ *
            Real.exp (-(y - (a + s * (T : ℝ))) ^ 2 / (2 * σ ^ 2 * (T : ℝ)))) := by
  rw [hW.setIntegral_forall_drift_pos_eq hT hσ ha s hg]
  let v : ℝ≥0 := NNReal.mk (σ ^ 2 * (T : ℝ)) (by positivity)
  have hv : v ≠ 0 := by
    intro hv0
    have hpos : (0 : ℝ) < (v : ℝ) := mul_pos (sq_pos_of_pos hσ) (NNReal.coe_pos.mpr hT)
    rw [hv0, NNReal.coe_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [← integral_indicator measurableSet_Ioi, integral_gaussianReal_eq_integral_smul hv,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Set.Ioi (0 : ℝ)
  · simp only [Set.indicator_of_mem hy, smul_eq_mul]
    rw [gaussianPDFReal_drift_eq T hσ a s y]
    ring
  · simp [Set.indicator_of_notMem hy]

end TerminalDisintegration

/-! ### Domain-authentic Wiener-space witness -/

section Witness

/-- **Domain-authentic Wiener-space witness for pinned-bridge positivity and disintegration**:
on `(stdWienerInfinitePi, gluedWienerProcess)` at unit horizon `T = 1` and unit endpoints
`a = b = 1`, the pinned Brownian bridge stays strictly positive on `[0, 1]` with exact probability
`1 - exp (-2)`, and the unit-diffusivity survival probability of `1 + W_t > 0` on `[0, 1]` equals
`∫ y in Ioi 0, (1 - exp (-2 y)) * ((√(2 π))⁻¹ * exp (-(y - 1)² / 2))`. -/
theorem exists_gluedWiener_bridge_hitting_witness :
    stdWienerInfinitePi.real
        {ω | ∀ t ∈ Set.Icc (0 : ℝ≥0) 1, 0 < pinnedBrownianBridge 1 1 1 gluedWienerProcess t ω} =
      1 - Real.exp (-2) ∧
    stdWienerInfinitePi.real
        {ω | ∀ t ∈ Set.Icc (0 : ℝ≥0) 1, 0 < 1 + gluedWienerProcess t ω} =
      ∫ y in Set.Ioi 0,
        (1 - Real.exp (-2 * y)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y - 1) ^ 2 / 2)) := by
  have hB : IsBrownianReal gluedWienerProcess stdWienerInfinitePi :=
    isBrownianReal_gluedWienerProcess
  constructor
  · simpa using
      hB.measureReal_forall_pinnedBrownianBridge_pos (T := 1) zero_lt_one one_pos one_pos
  · have hint := hB.setIntegral_forall_drift_pos_eq_volume (T := 1) zero_lt_one
      (σ := 1) (a := 1) one_pos one_pos 0 (g := fun _ ↦ 1)
      (integrableOn_const (measure_ne_top _ _))
    simpa [Measure.real_def] using hint

end Witness

end ProbabilityTheory
