module

public import PaperLib.Probability.ConvexOrder.CallOption
public import PaperLib.Probability.Copula.Measure
public import TauCeti.MeasureTheory.Function.DecreasingRearrangement

/-!
# Decreasing Rearrangements on `[0, 1]`, Yanagihara's Inequality, Majorization, and Rigidity

This module develops the real-valued decreasing rearrangement on `[0, 1]` built on `TauCeti`'s
`MeasureTheory.Measure.decreasingRearrangement` against `ProbabilityTheory.unitUniformMeasure`,
together with four results connecting rearrangements, Lipschitz regularity, and
`ProbabilityTheory.ConvexOrder`:

1. **Real-valued decreasing rearrangement (`ProbabilityTheory.unitDecreasingRearrangement`)**:
   decreasing rearrangement of `max h 0` via `ENNReal.ofReal` (mapping `∞` to `0`), with
   monotonicity, measurability, range preservation, generalized-inverse superlevel equivalences,
   left-limit behavior at `1`, identification on antitone functions, equimeasurability
   (`unitUniformMeasure.map (unitDecreasingRearrangement h) = unitUniformMeasure.map h`), and
   integral preservation for nonnegative a.e.-bounded functions.
2. **Yanagihara's theorem**: decreasing rearrangement preserves the `K`-Lipschitz property on
   `[0, 1]` (`ProbabilityTheory.lipschitzOnWith_unitDecreasingRearrangement`), in particular
   `1`-Lipschitz and continuous regularity on `[0, 1]`.
3. **Continuous Hardy–Littlewood–Pólya majorization and single-crossing criterion**:
   characterization of `ConvexOrder (unitUniformMeasure.map f) (unitUniformMeasure.map g)` via
   equal means and prefix-integral domination of `unitDecreasingRearrangement`, plus the
   single-crossing criterion for antitone functions on `[0, 1]`.
4. **Uniform-law rigidity for `1`-Lipschitz maps**: any `1`-Lipschitz map `h : [0, 1] → [0, 1]`
   preserving `unitUniformMeasure` satisfies `h u = u` on `[0, 1]` or `h u = 1 - u` on `[0, 1]`,
   accompanied by explicit evaluations, non-vacuity, and `2`-Lipschitz tent-map sharpness witnesses.

## Main declarations

* `ProbabilityTheory.unitDecreasingRearrangement`: real-valued decreasing rearrangement on `[0, 1]`.
* `ProbabilityTheory.antitone_unitDecreasingRearrangement`,
  `ProbabilityTheory.measurable_unitDecreasingRearrangement`,
  `ProbabilityTheory.lt_unitDecreasingRearrangement_iff`,
  `ProbabilityTheory.unitDecreasingRearrangement_le_iff`,
  `ProbabilityTheory.ae_eq_unitDecreasingRearrangement_of_antitoneOn`,
  `ProbabilityTheory.map_unitDecreasingRearrangement_eq`,
  `ProbabilityTheory.integral_unitDecreasingRearrangement`: order, superlevel, equimeasurability,
  and integral properties of `unitDecreasingRearrangement`.
* `ProbabilityTheory.lipschitzOnWith_unitDecreasingRearrangement`,
  `ProbabilityTheory.lipschitzOnWith_one_unitDecreasingRearrangement`,
  `ProbabilityTheory.continuousOn_unitDecreasingRearrangement`: Yanagihara's Lipschitz preservation.
* `ProbabilityTheory.convexOrder_iff_forall_integral_unitDecreasingRearrangement_le`,
  `ProbabilityTheory.convexOrder_of_forall_integral_unitDecreasingRearrangement_le`,
  `ProbabilityTheory.integral_le_of_single_crossing`,
  `ProbabilityTheory.convexOrder_of_single_crossing`: Hardy–Littlewood–Pólya majorization and
  single-crossing criterion for `ProbabilityTheory.ConvexOrder`.
* `ProbabilityTheory.eq_id_or_one_sub_of_lipschitzOnWith_one_map_unitUniformMeasure`: uniform-law
  rigidity for `1`-Lipschitz self-maps of `[0, 1]`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Real-valued decreasing rearrangement on `[0, 1]` -/

section UnitDecreasingRearrangement

private def unitRearrENNReal (h : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  if t < 1 then unitUniformMeasure.decreasingRearrangement (fun u ↦ ENNReal.ofReal (h u)) t
  else ⨅ s ∈ Set.Iio (1 : ℝ),
    unitUniformMeasure.decreasingRearrangement (fun u ↦ ENNReal.ofReal (h u)) s

private lemma unitRearrENNReal_of_lt_one (h : ℝ → ℝ) {t : ℝ} (ht : t < 1) :
    unitRearrENNReal h t =
      unitUniformMeasure.decreasingRearrangement (fun u ↦ ENNReal.ofReal (h u)) t := by
  simp [unitRearrENNReal, ht]

private lemma unitRearrENNReal_of_one_le (h : ℝ → ℝ) {t : ℝ} (ht : 1 ≤ t) :
    unitRearrENNReal h t = ⨅ s ∈ Set.Iio (1 : ℝ),
      unitUniformMeasure.decreasingRearrangement (fun u ↦ ENNReal.ofReal (h u)) s := by
  simp [unitRearrENNReal, not_lt.mpr ht]

private lemma antitone_unitRearrENNReal (h : ℝ → ℝ) : Antitone (unitRearrENNReal h) := by
  intro s t hst
  by_cases hs : s < 1
  · rw [unitRearrENNReal_of_lt_one h hs]
    by_cases ht : t < 1
    · rw [unitRearrENNReal_of_lt_one h ht]
      exact unitUniformMeasure.antitone_decreasingRearrangement _ hst
    · rw [unitRearrENNReal_of_one_le h (not_lt.mp ht)]; exact iInf₂_le s hs
  · rw [unitRearrENNReal_of_one_le h (not_lt.mp hs),
      unitRearrENNReal_of_one_le h ((not_lt.mp hs).trans hst)]

private lemma unitRearrENNReal_le_of_ae_le {h : ℝ → ℝ} {M : ℝ}
    (hM : ∀ᵐ u ∂unitUniformMeasure, h u ≤ M) (t : ℝ) :
    unitRearrENNReal h t ≤ ENNReal.ofReal M := by
  have hess : essSup (fun u ↦ ENNReal.ofReal (h u)) unitUniformMeasure ≤ ENNReal.ofReal M :=
    essSup_le_of_ae_le _ (hM.mono fun _ hu ↦ ENNReal.ofReal_le_ofReal hu)
  by_cases ht : t < 1
  · rw [unitRearrENNReal_of_lt_one h ht]
    exact (unitUniformMeasure.decreasingRearrangement_le_essSup _ t).trans hess
  · rw [unitRearrENNReal_of_one_le h (not_lt.mp ht)]
    exact (iInf₂_le (0 : ℝ) zero_lt_one).trans
      ((unitUniformMeasure.decreasingRearrangement_le_essSup _ 0).trans hess)

private lemma unitRearrENNReal_ne_top {h : ℝ → ℝ} {M : ℝ}
    (hM : ∀ᵐ u ∂unitUniformMeasure, h u ≤ M) (t : ℝ) : unitRearrENNReal h t ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (unitRearrENNReal_le_of_ae_le hM t)

private lemma ofReal_lt_ofReal_iff_of_nonneg {c x : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal c < ENNReal.ofReal x ↔ c < x := by
  refine ⟨fun h ↦ ?_, fun h ↦ (ENNReal.ofReal_lt_ofReal_iff (hc.trans_lt h)).mpr h⟩
  have hx : 0 < x := by
    by_contra hx; push Not at hx; rw [ENNReal.ofReal_of_nonpos hx] at h; exact not_lt_zero h
  exact (ENNReal.ofReal_lt_ofReal_iff hx).mp h

private lemma tendsto_unitRearrENNReal_nhdsLT_one (h : ℝ → ℝ) :
    Tendsto (unitRearrENNReal h) (𝓝[<] (1 : ℝ)) (𝓝 (unitRearrENNReal h 1)) := by
  rw [unitRearrENNReal_of_one_le h le_rfl]
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · refine eventually_nhdsWithin_of_forall fun s (hs : s < 1) ↦ ?_
    rw [unitRearrENNReal_of_lt_one h hs]; exact hc.trans_le (iInf₂_le s hs)
  · simp only [iInf_lt_iff] at hc
    obtain ⟨s₀, hs₀, hs₀c⟩ := hc
    refine Filter.mem_of_superset (Ioo_mem_nhdsLT hs₀) fun s hs ↦ ?_
    change unitRearrENNReal h s < c
    rw [unitRearrENNReal_of_lt_one h hs.2]
    exact (unitUniformMeasure.antitone_decreasingRearrangement _ hs.1.le).trans_lt hs₀c

/-- The real-valued **decreasing rearrangement** on `[0, 1]` of the nonnegative part
`u ↦ max (h u) 0` of `h : ℝ → ℝ`, built on `MeasureTheory.Measure.decreasingRearrangement` with
respect to `unitUniformMeasure`.

Negative values of `h` are truncated to `0` via `ENNReal.ofReal`, and any `∞` value is mapped to
`0` by `ENNReal.toReal` (so equimeasurability and order properties require `h` to be nonnegative
and a.e. bounded above under `unitUniformMeasure`). For `t < 1`, it equals
`(unitUniformMeasure.decreasingRearrangement (fun u ↦ ENNReal.ofReal (h u)) t).toReal`; for
`1 ≤ t`, it is extended continuously from the left by the infimum over `s < 1`. -/
def unitDecreasingRearrangement (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (if t < 1 then unitUniformMeasure.decreasingRearrangement (fun u ↦ ENNReal.ofReal (h u)) t
  else ⨅ s ∈ Set.Iio (1 : ℝ),
    unitUniformMeasure.decreasingRearrangement (fun u ↦ ENNReal.ofReal (h u)) s).toReal

/-- Definitional unfolding of `ProbabilityTheory.unitDecreasingRearrangement`. -/
lemma unitDecreasingRearrangement_def (h : ℝ → ℝ) (t : ℝ) :
    unitDecreasingRearrangement h t =
      (if t < 1 then unitUniformMeasure.decreasingRearrangement (fun u ↦ ENNReal.ofReal (h u)) t
      else ⨅ s ∈ Set.Iio (1 : ℝ),
        unitUniformMeasure.decreasingRearrangement (fun u ↦ ENNReal.ofReal (h u)) s).toReal := by
  rfl

private lemma unitDecreasingRearrangement_eq_toReal (h : ℝ → ℝ) (t : ℝ) :
    unitDecreasingRearrangement h t = (unitRearrENNReal h t).toReal := rfl

/-- Evaluation of `unitDecreasingRearrangement h t` for `t < 1`. -/
lemma unitDecreasingRearrangement_of_lt_one (h : ℝ → ℝ) {t : ℝ} (ht : t < 1) :
    unitDecreasingRearrangement h t =
      (unitUniformMeasure.decreasingRearrangement (fun u ↦ ENNReal.ofReal (h u)) t).toReal := by
  simp [unitDecreasingRearrangement_def, ht]

/-- Evaluation of `unitDecreasingRearrangement h t` for `1 ≤ t`. -/
lemma unitDecreasingRearrangement_of_one_le (h : ℝ → ℝ) {t : ℝ} (ht : 1 ≤ t) :
    unitDecreasingRearrangement h t =
      (⨅ s ∈ Set.Iio (1 : ℝ),
        unitUniformMeasure.decreasingRearrangement (fun u ↦ ENNReal.ofReal (h u)) s).toReal := by
  simp [unitDecreasingRearrangement_def, not_lt.mpr ht]

/-- `unitDecreasingRearrangement h t` is always nonnegative. -/
@[simp]
lemma unitDecreasingRearrangement_nonneg (h : ℝ → ℝ) (t : ℝ) :
    0 ≤ unitDecreasingRearrangement h t := ENNReal.toReal_nonneg

/-- If `h ≤ M` almost everywhere under `unitUniformMeasure` with `0 ≤ M`, then
`unitDecreasingRearrangement h t ≤ M` for all `t : ℝ`. -/
theorem unitDecreasingRearrangement_le_of_ae_le {h : ℝ → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ᵐ u ∂unitUniformMeasure, h u ≤ M) (t : ℝ) :
    unitDecreasingRearrangement h t ≤ M := by
  rw [unitDecreasingRearrangement_eq_toReal, ← ENNReal.toReal_ofReal hM0]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (unitRearrENNReal_le_of_ae_le hM t)

/-- If `h` maps `[0, 1]` into `[0, 1]`, then `unitDecreasingRearrangement h t ∈ [0, 1]` for all
`t : ℝ`. -/
theorem unitDecreasingRearrangement_mem_Icc {h : ℝ → ℝ}
    (hmaps : Set.MapsTo h (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)) (t : ℝ) :
    unitDecreasingRearrangement h t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨unitDecreasingRearrangement_nonneg h t,
    unitDecreasingRearrangement_le_of_ae_le zero_le_one
      (ae_mem_Icc_unitUniformMeasure.mono fun _ hu ↦ (hmaps hu).2) t⟩

/-- `unitDecreasingRearrangement h` is always Borel measurable. -/
@[fun_prop]
theorem measurable_unitDecreasingRearrangement (h : ℝ → ℝ) :
    Measurable (unitDecreasingRearrangement h) :=
  (Measurable.ite measurableSet_Iio
    (unitUniformMeasure.measurable_decreasingRearrangement _) measurable_const).ennreal_toReal

/-- If `h` is almost everywhere bounded above under `unitUniformMeasure`, then
`unitDecreasingRearrangement h` is antitone on `ℝ`. -/
theorem antitone_unitDecreasingRearrangement {h : ℝ → ℝ} {M : ℝ}
    (hM : ∀ᵐ u ∂unitUniformMeasure, h u ≤ M) :
    Antitone (unitDecreasingRearrangement h) := fun s _ hst ↦
  ENNReal.toReal_mono (unitRearrENNReal_ne_top hM s) (antitone_unitRearrENNReal h hst)

/-- Generalized-inverse equivalence on `t < 1`: for `h` almost everywhere bounded above under
`unitUniformMeasure` and `0 ≤ c`, `c < unitDecreasingRearrangement h t` iff
`ENNReal.ofReal t < unitUniformMeasure {u | c < h u}`. -/
theorem lt_unitDecreasingRearrangement_iff {h : ℝ → ℝ} {M c t : ℝ}
    (hM : ∀ᵐ u ∂unitUniformMeasure, h u ≤ M) (hc : 0 ≤ c) (ht : t < 1) :
    c < unitDecreasingRearrangement h t ↔ ENNReal.ofReal t < unitUniformMeasure {u | c < h u} := by
  rw [unitDecreasingRearrangement_eq_toReal,
    ← ENNReal.ofReal_lt_iff_lt_toReal hc (unitRearrENNReal_ne_top hM t),
    unitRearrENNReal_of_lt_one h ht, unitUniformMeasure.lt_decreasingRearrangement_iff]
  have hset : {u | ENNReal.ofReal c < ENNReal.ofReal (h u)} = {u | c < h u} := by
    ext u; exact ofReal_lt_ofReal_iff_of_nonneg hc
  rw [hset]

/-- Generalized-inverse upper-bound equivalence on `t < 1`: for `h` almost everywhere bounded above
under `unitUniformMeasure` and `0 ≤ c`, `unitDecreasingRearrangement h t ≤ c` iff
`unitUniformMeasure {u | c < h u} ≤ ENNReal.ofReal t`. -/
theorem unitDecreasingRearrangement_le_iff {h : ℝ → ℝ} {M c t : ℝ}
    (hM : ∀ᵐ u ∂unitUniformMeasure, h u ≤ M) (hc : 0 ≤ c) (ht : t < 1) :
    unitDecreasingRearrangement h t ≤ c ↔ unitUniformMeasure {u | c < h u} ≤ ENNReal.ofReal t := by
  simpa only [not_lt] using (lt_unitDecreasingRearrangement_iff hM hc ht).not

/-- Left-continuity at `1`: for `h` almost everywhere bounded above under `unitUniformMeasure`,
`unitDecreasingRearrangement h t → unitDecreasingRearrangement h 1` as `t → 1⁻`. -/
theorem tendsto_unitDecreasingRearrangement_nhdsLT_one {h : ℝ → ℝ} {M : ℝ}
    (hM : ∀ᵐ u ∂unitUniformMeasure, h u ≤ M) :
    Tendsto (unitDecreasingRearrangement h) (𝓝[<] (1 : ℝ))
      (𝓝 (unitDecreasingRearrangement h 1)) :=
  (ENNReal.continuousAt_toReal (unitRearrENNReal_ne_top hM 1)).tendsto.comp
    (tendsto_unitRearrENNReal_nhdsLT_one h)

/-- Almost-everywhere equal functions under `unitUniformMeasure` have the same
`unitDecreasingRearrangement`. -/
theorem unitDecreasingRearrangement_congr_ae {f g : ℝ → ℝ}
    (hfg : f =ᵐ[unitUniformMeasure] g) :
    unitDecreasingRearrangement f = unitDecreasingRearrangement g := by
  have heq : unitUniformMeasure.decreasingRearrangement (fun u ↦ ENNReal.ofReal (f u)) =
      unitUniformMeasure.decreasingRearrangement (fun u ↦ ENNReal.ofReal (g u)) :=
    unitUniformMeasure.decreasingRearrangement_congr_ae (hfg.mono fun _ hu ↦ by dsimp only; rw [hu])
  ext t; simp only [unitDecreasingRearrangement_def, heq]

/-- The decreasing rearrangement of a nonnegative constant `c` on `[0, 1]` is identically `c`. -/
@[simp]
theorem unitDecreasingRearrangement_const {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    unitDecreasingRearrangement (fun _ ↦ c) t = c := by
  have hlt : ∀ s : ℝ, s < 1 →
      unitUniformMeasure.decreasingRearrangement (fun _ ↦ ENNReal.ofReal c) s =
        ENNReal.ofReal c := fun s hs ↦
    le_antisymm (unitUniformMeasure.decreasingRearrangement_le_iff.mpr (by simp))
      (le_of_forall_lt fun b hb ↦ by
        rw [unitUniformMeasure.lt_decreasingRearrangement_iff,
          show {y : ℝ | b < ENNReal.ofReal c} = Set.univ from Set.eq_univ_of_forall fun _ ↦ hb,
          measure_univ]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hs |>.trans_eq ENNReal.ofReal_one)
  by_cases ht : t < 1
  · rw [unitDecreasingRearrangement_of_lt_one _ ht, hlt t ht, ENNReal.toReal_ofReal hc]
  · rw [unitDecreasingRearrangement_of_one_le _ (not_lt.mp ht)]
    have hinf : (⨅ s ∈ Set.Iio (1 : ℝ),
        unitUniformMeasure.decreasingRearrangement (fun _ ↦ ENNReal.ofReal c) s) =
        ENNReal.ofReal c :=
      le_antisymm ((iInf₂_le (0 : ℝ) zero_lt_one).trans_eq (hlt 0 zero_lt_one))
        (le_iInf₂ fun s hs ↦ (hlt s hs).ge)
    rw [hinf, ENNReal.toReal_ofReal hc]

private lemma antitone_comp_projIcc {h : ℝ → ℝ} (hanti : AntitoneOn h (Set.Icc (0 : ℝ) 1)) :
    Antitone (fun u : ℝ ↦ h (Set.projIcc (0 : ℝ) 1 zero_le_one u)) :=
  fun _ _ hab ↦ hanti (Set.projIcc (0 : ℝ) 1 zero_le_one _).2
    (Set.projIcc (0 : ℝ) 1 zero_le_one _).2 (Set.monotone_projIcc zero_le_one hab)

private lemma aemeasurable_of_antitoneOn {h : ℝ → ℝ} (hanti : AntitoneOn h (Set.Icc (0 : ℝ) 1)) :
    AEMeasurable h unitUniformMeasure :=
  (antitone_comp_projIcc hanti).measurable.aemeasurable.congr
    (ae_mem_Icc_unitUniformMeasure.mono fun _ hu ↦ by
      dsimp only; rw [Set.projIcc_of_mem zero_le_one hu])

/-- For a nonnegative antitone function `h` on `[0, 1]`, `unitDecreasingRearrangement h t = h t`
at every `t ∈ [0, 1)` where `h` is right-continuous. -/
theorem unitDecreasingRearrangement_eq_self_of_antitoneOn_continuousWithinAt {h : ℝ → ℝ}
    (hanti : AntitoneOn h (Set.Icc (0 : ℝ) 1))
    (hnonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h u)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hcont : ContinuousWithinAt h (Set.Ici t) t) :
    unitDecreasingRearrangement h t = h t := by
  have hM : ∀ᵐ u ∂unitUniformMeasure, h u ≤ h 0 :=
    ae_mem_Icc_unitUniformMeasure.mono fun _ hu ↦ hanti ⟨le_rfl, zero_le_one⟩ hu hu.1
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  refine le_antisymm ?_ (le_of_forall_lt fun c hc ↦ ?_)
  · rw [unitDecreasingRearrangement_le_iff hM (hnonneg t ht_mem) ht.2, unitUniformMeasure_def,
      Measure.restrict_apply' measurableSet_Icc]
    have hsub : {u | h t < h u} ∩ Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) t := fun _ ⟨hgt, hu⟩ ↦
      ⟨hu.1, le_of_not_gt fun htu ↦ hgt.not_ge (hanti ht_mem hu htu.le)⟩
    exact (measure_mono hsub).trans (by rw [Real.volume_Icc, sub_zero])
  · rcases lt_or_ge c 0 with hc0 | hc0
    · exact hc0.trans_le (unitDecreasingRearrangement_nonneg h t)
    · rw [lt_unitDecreasingRearrangement_iff hM hc0 ht.2]
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hcont (isOpen_Ioi.mem_nhds hc))
      let r : ℝ := min ((t + 1) / 2) (t + δ / 2)
      have htr : t < r := lt_min (by linarith [ht.2]) (by linarith)
      have hr1 : r ≤ 1 := (min_le_left _ _).trans (by linarith [ht.2])
      have hcr : c < h r := hball ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr htr)]
        linarith [min_le_right ((t + 1) / 2) (t + δ / 2)], htr.le⟩
      have hsub : Set.Icc (0 : ℝ) r ⊆ {u | c < h u} ∩ Set.Icc (0 : ℝ) 1 := fun _ hu ↦
        ⟨hcr.trans_le (hanti ⟨hu.1, hu.2.trans hr1⟩ ⟨ht.1.trans htr.le, hr1⟩ hu.2),
          ⟨hu.1, hu.2.trans hr1⟩⟩
      calc ENNReal.ofReal t
          < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff (ht.1.trans_lt htr)).mpr htr
        _ = volume (Set.Icc (0 : ℝ) r) := by rw [Real.volume_Icc, sub_zero]
        _ ≤ unitUniformMeasure {u | c < h u} := by
            rw [unitUniformMeasure_def, Measure.restrict_apply' measurableSet_Icc]
            exact measure_mono hsub

/-- If `h` is nonnegative, antitone, and continuous on `[0, 1]`, then
`unitDecreasingRearrangement h t = h t` for all `t ∈ [0, 1]`. -/
theorem unitDecreasingRearrangement_eq_self_of_antitoneOn_continuousOn {h : ℝ → ℝ}
    (hanti : AntitoneOn h (Set.Icc (0 : ℝ) 1))
    (hnonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h u)
    (hcont : ContinuousOn h (Set.Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    unitDecreasingRearrangement h t = h t := by
  have hright : ∀ s ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt h (Set.Ici s) s := fun s hs ↦
    (hcont s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ico_mem_nhdsGE hs.2) fun _ hu ↦ ⟨hs.1.trans hu.1, hu.2.le⟩)
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · have hM : ∀ᵐ u ∂unitUniformMeasure, h u ≤ h 0 :=
      ae_mem_Icc_unitUniformMeasure.mono fun _ hu ↦ hanti ⟨le_rfl, zero_le_one⟩ hu hu.1
    have htend₂ : Tendsto h (𝓝[<] (1 : ℝ)) (𝓝 (h 1)) :=
      (hcont 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)
    have heq : unitDecreasingRearrangement h =ᶠ[𝓝[<] (1 : ℝ)] h :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun s hs ↦
        unitDecreasingRearrangement_eq_self_of_antitoneOn_continuousWithinAt
          hanti hnonneg ⟨hs.1.le, hs.2⟩ (hright s ⟨hs.1.le, hs.2⟩)
    exact tendsto_nhds_unique
      ((tendsto_unitDecreasingRearrangement_nhdsLT_one hM).congr' heq) htend₂
  · exact unitDecreasingRearrangement_eq_self_of_antitoneOn_continuousWithinAt
      hanti hnonneg ⟨ht.1, ht1⟩ (hright t ⟨ht.1, ht1⟩)

/-- Every nonnegative antitone function on `[0, 1]` agrees almost everywhere under
`unitUniformMeasure` with its `unitDecreasingRearrangement`. -/
theorem ae_eq_unitDecreasingRearrangement_of_antitoneOn {h : ℝ → ℝ}
    (hanti : AntitoneOn h (Set.Icc (0 : ℝ) 1))
    (hnonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h u) :
    unitDecreasingRearrangement h =ᵐ[unitUniformMeasure] h := by
  let hClamp : ℝ → ℝ := fun u ↦ h (Set.projIcc (0 : ℝ) 1 zero_le_one u)
  have hnull : unitUniformMeasure {t : ℝ | ¬ ContinuousAt hClamp t} = 0 := by
    rw [unitUniformMeasure_def, Measure.restrict_apply' measurableSet_Icc]
    exact measure_mono_null Set.inter_subset_left
      ((antitone_comp_projIcc hanti).countable_not_continuousAt.measure_zero volume)
  filter_upwards [ae_mem_Ioo_unitUniformMeasure, ae_iff.mpr (by simpa using hnull)] with t ht hct
  have hct' : ContinuousAt h t :=
    hct.congr (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun u hu ↦ by
      change hClamp u = h u; dsimp only [hClamp]
      rw [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hu)])
  exact unitDecreasingRearrangement_eq_self_of_antitoneOn_continuousWithinAt
    hanti hnonneg ⟨ht.1.le, ht.2⟩ hct'.continuousWithinAt

/-- **Equimeasurability on `[0, 1]`**: for any nonnegative a.e.-bounded measurable function `h` on
`unitUniformMeasure`, the pushforward law of `unitDecreasingRearrangement h` equals the pushforward
law of `h`. -/
theorem map_unitDecreasingRearrangement_eq {h : ℝ → ℝ} {M : ℝ}
    (hf : AEMeasurable h unitUniformMeasure)
    (h0 : ∀ᵐ u ∂unitUniformMeasure, 0 ≤ h u)
    (hM : ∀ᵐ u ∂unitUniformMeasure, h u ≤ M) :
    unitUniformMeasure.map (unitDecreasingRearrangement h) = unitUniformMeasure.map h := by
  refine Measure.ext_of_Iic _ _ fun c ↦ ?_
  have hcompl : ∀ μ : Measure ℝ, [IsProbabilityMeasure μ] → μ (Set.Iic c) = 1 - μ (Set.Ioi c) :=
    fun μ _ ↦ by
      rw [← Set.compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top μ _), measure_univ]
  rw [hcompl, hcompl]; congr 1
  rw [Measure.map_apply (measurable_unitDecreasingRearrangement h) measurableSet_Ioi,
    Measure.map_apply_of_aemeasurable hf measurableSet_Ioi]
  rcases lt_or_ge c 0 with hc | hc
  · have hae : h ⁻¹' Set.Ioi c =ᵐ[unitUniformMeasure] Set.univ :=
      ae_eq_univ.mpr (h0.mono fun _ hu ↦ hc.trans_le hu)
    rw [show unitDecreasingRearrangement h ⁻¹' Set.Ioi c = Set.univ from
        Set.eq_univ_of_forall fun t ↦ hc.trans_le (unitDecreasingRearrangement_nonneg h t),
      measure_congr hae]
  · have hset_c : {u | ENNReal.ofReal c < ENNReal.ofReal (h u)} = {u | c < h u} := by
      ext u; exact ofReal_lt_ofReal_iff_of_nonneg hc
    have hpre : unitUniformMeasure (unitDecreasingRearrangement h ⁻¹' Set.Ioi c) =
        volume.restrict (Set.Ioi (0 : ℝ))
          {t | ENNReal.ofReal c <
            unitUniformMeasure.decreasingRearrangement (fun u ↦ ENNReal.ofReal (h u)) t} := by
      nth_rw 1 [unitUniformMeasure_eq_Ioo]
      rw [Measure.restrict_apply' measurableSet_Ioo, Measure.restrict_apply' measurableSet_Ioi]
      congr 1; ext t
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioo, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hct, ht0, ht1⟩ ↦ ?_, fun ⟨hct, ht0⟩ ↦ ?_⟩
      · rw [lt_unitDecreasingRearrangement_iff hM hc ht1] at hct
        exact ⟨unitUniformMeasure.lt_decreasingRearrangement_iff.mpr (hset_c.symm ▸ hct), ht0⟩
      · rw [unitUniformMeasure.lt_decreasingRearrangement_iff, hset_c] at hct
        have hlt1 : t < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp
          (hct.trans_le (((measure_mono (Set.subset_univ _)).trans_eq measure_univ).trans_eq
            ENNReal.ofReal_one.symm))
        exact ⟨(lt_unitDecreasingRearrangement_iff hM hc hlt1).mpr hct, ht0, hlt1⟩
    rw [hpre, unitUniformMeasure.volume_restrict_setOf_lt_decreasingRearrangement, hset_c]; rfl

/-- **Integral preservation**: for any nonnegative a.e.-bounded measurable function `h` on
`unitUniformMeasure`, `∫ t in 0..1, unitDecreasingRearrangement h t = ∫ u in 0..1, h u`. -/
theorem integral_unitDecreasingRearrangement {h : ℝ → ℝ} {M : ℝ}
    (hf : AEMeasurable h unitUniformMeasure)
    (h0 : ∀ᵐ u ∂unitUniformMeasure, 0 ≤ h u)
    (hM : ∀ᵐ u ∂unitUniformMeasure, h u ≤ M) :
    (∫ t in (0 : ℝ)..1, unitDecreasingRearrangement h t) = ∫ u in (0 : ℝ)..1, h u := by
  rw [← integral_unitUniformMeasure, ← integral_unitUniformMeasure,
    ← integral_map (measurable_unitDecreasingRearrangement h).aemeasurable
      (f := fun y : ℝ ↦ y) continuous_id.aestronglyMeasurable,
    ← integral_map hf (f := fun y : ℝ ↦ y) continuous_id.aestronglyMeasurable,
    map_unitDecreasingRearrangement_eq hf h0 hM]

end UnitDecreasingRearrangement

/-! ### 2. Yanagihara's theorem (Lipschitz preservation on `[0, 1]`) -/

section Yanagihara

private lemma abs_sub_lt_of_mem_Ioo_min_max {x y u : ℝ} (hu : u ∈ Set.Ioo (min x y) (max x y)) :
    |x - u| < |x - y| ∧ |u - y| < |x - y| := by
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, max_eq_right hxy] at hu
    rw [abs_of_neg (sub_neg.mpr hu.1), abs_of_neg (sub_neg.mpr hu.2),
      abs_of_neg (sub_neg.mpr (hu.1.trans hu.2))]
    exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · rw [min_eq_right hyx, max_eq_left hyx] at hu
    rw [abs_of_pos (sub_pos.mpr hu.2), abs_of_pos (sub_pos.mpr hu.1),
      abs_of_pos (sub_pos.mpr (hu.1.trans hu.2))]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

private lemma unitDecreasingRearrangement_sub_le_of_lt_one {h : ℝ → ℝ} {K : ℝ≥0}
    (hlip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1))
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t) (ht1 : t < 1) :
    unitDecreasingRearrangement h s - unitDecreasingRearrangement h t ≤ (K : ℝ) * (t - s) := by
  have hcont : ContinuousOn h (Set.Icc (0 : ℝ) 1) := hlip.continuousOn
  obtain ⟨M, hM_mem⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hM : ∀ᵐ u ∂unitUniformMeasure, h u ≤ M :=
    ae_mem_Icc_unitUniformMeasure.mono fun u hu ↦ hM_mem ⟨u, hu, rfl⟩
  set a := unitDecreasingRearrangement h s
  set b := unitDecreasingRearrangement h t
  rcases eq_or_lt_of_le (antitone_unitDecreasingRearrangement hM hst.le) with hab | _
  · change b = a at hab; rw [hab, sub_self]; positivity
  have hgap : ∀ c₁ c₂ : ℝ, b < c₁ → c₁ < c₂ → c₂ < a → c₂ - c₁ ≤ (K : ℝ) * (t - s) := by
    intro c₁ c₂ hbc₁ hc₁₂ hc₂a
    have hc₁0 : 0 ≤ c₁ := (unitDecreasingRearrangement_nonneg h t).trans hbc₁.le
    let A : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ h ⁻¹' Set.Ici c₂
    let B : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ h ⁻¹' Set.Iic c₁
    have hs_lt : ENNReal.ofReal s < unitUniformMeasure {u | c₂ < h u} :=
      (lt_unitDecreasingRearrangement_iff hM (hc₁0.trans hc₁₂.le) (hst.trans ht1)).mp hc₂a
    have ht_ge : unitUniformMeasure {u | c₁ < h u} ≤ ENNReal.ofReal t :=
      (unitDecreasingRearrangement_le_iff hM hc₁0 ht1).mp hbc₁.le
    have hA_ne : A.Nonempty := by
      by_contra hA_empty; rw [Set.not_nonempty_iff_eq_empty] at hA_empty
      have hnull : unitUniformMeasure {u | c₂ < h u} = 0 := by
        rw [unitUniformMeasure_def, Measure.restrict_apply' measurableSet_Icc]
        have hsub : {u | c₂ < h u} ∩ Set.Icc (0 : ℝ) 1 ⊆ A := fun _ ⟨hgt, hu⟩ ↦ ⟨hu, hgt.le⟩
        rw [hA_empty, Set.subset_empty_iff] at hsub; rw [hsub, measure_empty]
      rw [hnull] at hs_lt; exact not_lt_zero hs_lt
    have hB_ne : B.Nonempty := by
      by_contra hB_empty; rw [Set.not_nonempty_iff_eq_empty] at hB_empty
      have hsub : Set.Icc (0 : ℝ) 1 ⊆ {u | c₁ < h u} := fun u hu ↦ by
        by_contra hle; simp only [Set.mem_ofPred_eq, not_lt] at hle
        exact Set.eq_empty_iff_forall_notMem.mp hB_empty u ⟨hu, hle⟩
      have h1le : (1 : ℝ≥0∞) ≤ unitUniformMeasure {u | c₁ < h u} := by
        rw [← measure_univ (μ := unitUniformMeasure), unitUniformMeasure_def,
          Measure.restrict_apply' measurableSet_Icc, Set.univ_inter,
          Measure.restrict_apply' measurableSet_Icc]
        exact measure_mono fun u hu ↦ ⟨hsub hu, hu⟩
      exact (h1le.trans ht_ge).not_gt
        ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ht1 |>.trans_eq ENNReal.ofReal_one)
    have hAB_compact : IsCompact (A ×ˢ B) :=
      (isCompact_Icc.of_isClosed_subset
        (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) Set.inter_subset_left).prod
      (isCompact_Icc.of_isClosed_subset
        (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) Set.inter_subset_left)
    obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ := hAB_compact.exists_isMinOn
      (hA_ne.prod hB_ne) ((continuous_fst.sub continuous_snd).abs).continuousOn
    dsimp only at hx₀ hy₀
    have hlo0 : 0 ≤ min x₀ y₀ := le_min hx₀.1.1 hy₀.1.1
    have hhi1 : max x₀ y₀ ≤ 1 := max_le hx₀.1.2 hy₀.1.2
    have hsub_mid : ∀ u ∈ Set.Ioo (min x₀ y₀) (max x₀ y₀), c₁ < h u ∧ h u < c₂ := fun u hu ↦ by
      have hu_Icc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hlo0.trans hu.1.le, hu.2.le.trans hhi1⟩
      obtain ⟨hxu, huy⟩ := abs_sub_lt_of_mem_Ioo_min_max hu
      refine ⟨by
          by_contra hle; push Not at hle
          have : |x₀ - y₀| ≤ |x₀ - u| := hmin (a := (x₀, u)) ⟨hx₀, hu_Icc, hle⟩
          linarith,
        by
          by_contra hge; push Not at hge
          have : |x₀ - y₀| ≤ |u - y₀| := hmin (a := (u, y₀)) ⟨⟨hu_Icc, hge⟩, hy₀⟩
          linarith⟩
    have hvol_Ioo : unitUniformMeasure (Set.Ioo (min x₀ y₀) (max x₀ y₀)) =
        ENNReal.ofReal |x₀ - y₀| := by
      have hinter : Set.Ioo (min x₀ y₀) (max x₀ y₀) ∩ Set.Icc (0 : ℝ) 1 =
          Set.Ioo (min x₀ y₀) (max x₀ y₀) :=
        Set.inter_eq_left.mpr fun _ hu ↦ ⟨hlo0.trans hu.1.le, hu.2.le.trans hhi1⟩
      rw [unitUniformMeasure_def, Measure.restrict_apply measurableSet_Ioo, hinter, Real.volume_Ioo]
      congr 1; rcases le_total x₀ y₀ with hxy | hyx
      · rw [max_eq_right hxy, min_eq_left hxy, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
      · rw [max_eq_left hyx, min_eq_right hyx, abs_of_nonneg (sub_nonneg.mpr hyx)]
    have hmeas_le : ENNReal.ofReal s + ENNReal.ofReal |x₀ - y₀| ≤ ENNReal.ofReal t := by
      calc ENNReal.ofReal s + ENNReal.ofReal |x₀ - y₀|
          ≤ unitUniformMeasure {u | c₂ < h u} +
              unitUniformMeasure (Set.Ioo (min x₀ y₀) (max x₀ y₀)) := by
            rw [hvol_Ioo]; exact add_le_add hs_lt.le le_rfl
        _ = unitUniformMeasure ({u | c₂ < h u} ∪ Set.Ioo (min x₀ y₀) (max x₀ y₀)) :=
            (measure_union (Set.disjoint_left.mpr fun u hu2 huI ↦
              (hsub_mid u huI).2.not_gt hu2) measurableSet_Ioo).symm
        _ ≤ unitUniformMeasure {u | c₁ < h u} :=
            measure_mono fun u hu ↦ hu.elim hc₁₂.trans fun huI ↦ (hsub_mid u huI).1
        _ ≤ ENNReal.ofReal t := ht_ge
    have hdist_le : |x₀ - y₀| ≤ t - s := by
      rw [← ENNReal.ofReal_add hs0 (abs_nonneg _)] at hmeas_le
      linarith [(ENNReal.ofReal_le_ofReal_iff (hs0.trans hst.le)).mp hmeas_le]
    have hlip_xy : |h x₀ - h y₀| ≤ (K : ℝ) * |x₀ - y₀| := by
      simpa only [Real.dist_eq] using hlip.dist_le_mul x₀ hx₀.1 y₀ hy₀.1
    exact ((sub_le_sub hx₀.2 hy₀.2).trans (le_abs_self _)).trans
      (hlip_xy.trans (mul_le_mul_of_nonneg_left hdist_le (NNReal.coe_nonneg K)))
  by_contra hnot; push Not at hnot
  let ε : ℝ := ((a - b) - (K : ℝ) * (t - s)) / 3
  have hKts : 0 ≤ (K : ℝ) * (t - s) := mul_nonneg (NNReal.coe_nonneg K) (sub_nonneg.mpr hst.le)
  have hbound := hgap (b + ε) (a - ε) (by dsimp only [ε]; linarith)
    (by dsimp only [ε]; linarith) (by dsimp only [ε]; linarith)
  dsimp only [ε] at hbound; linarith

/-- **Yanagihara's theorem on `[0, 1]`**: if `h : ℝ → ℝ` is `K`-Lipschitz on `[0, 1]`, then
`unitDecreasingRearrangement h` is also `K`-Lipschitz on `[0, 1]`. -/
theorem lipschitzOnWith_unitDecreasingRearrangement {h : ℝ → ℝ} {K : ℝ≥0}
    (hlip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) :
    LipschitzOnWith K (unitDecreasingRearrangement h) (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨M, hM_mem⟩ := (isCompact_Icc.image_of_continuousOn hlip.continuousOn).bddAbove
  have hM : ∀ᵐ u ∂unitUniformMeasure, h u ≤ M :=
    ae_mem_Icc_unitUniformMeasure.mono fun u hu ↦ hM_mem ⟨u, hu, rfl⟩
  have hanti := antitone_unitDecreasingRearrangement hM
  have hstep : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ t →
      unitDecreasingRearrangement h s - unitDecreasingRearrangement h t ≤ (K : ℝ) * (t - s) := by
    intro s hs t ht hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · simp
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · exact le_of_tendsto_of_tendsto
        (tendsto_const_nhds.sub (tendsto_unitDecreasingRearrangement_nhdsLT_one hM))
        (tendsto_const_nhds.mul (((continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds).sub
          tendsto_const_nhds))
        (Filter.mem_of_superset (Ioo_mem_nhdsLT hlt) fun _ hr ↦
          unitDecreasingRearrangement_sub_le_of_lt_one hlip hs.1 hr.1 hr.2)
    · exact unitDecreasingRearrangement_sub_le_of_lt_one hlip hs.1 hlt ht1
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr (hanti hst)), abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    exact hstep s hs t ht hst
  · rw [abs_of_nonpos (sub_nonpos.mpr (hanti hts)), neg_sub, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hstep t ht s hs hts

/-- **Yanagihara's theorem for `1`-Lipschitz maps**: if `h` is `1`-Lipschitz on `[0, 1]`, then
`unitDecreasingRearrangement h` is `1`-Lipschitz on `[0, 1]`. -/
theorem lipschitzOnWith_one_unitDecreasingRearrangement {h : ℝ → ℝ}
    (hlip : LipschitzOnWith 1 h (Set.Icc (0 : ℝ) 1)) :
    LipschitzOnWith 1 (unitDecreasingRearrangement h) (Set.Icc (0 : ℝ) 1) :=
  lipschitzOnWith_unitDecreasingRearrangement hlip

/-- Any `1`-Lipschitz map `h` on `[0, 1]` has a continuous decreasing rearrangement on `[0, 1]`. -/
theorem continuousOn_unitDecreasingRearrangement {h : ℝ → ℝ}
    (hlip : LipschitzOnWith 1 h (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (unitDecreasingRearrangement h) (Set.Icc (0 : ℝ) 1) :=
  (lipschitzOnWith_one_unitDecreasingRearrangement hlip).continuousOn

end Yanagihara

/-! ### 3. Continuous Hardy–Littlewood–Pólya majorization and single-crossing criterion -/

section Majorization

private lemma integrable_of_ae_bounds {f : ℝ → ℝ} {M : ℝ}
    (hf : AEMeasurable f unitUniformMeasure)
    (h0 : ∀ᵐ u ∂unitUniformMeasure, 0 ≤ f u)
    (hM : ∀ᵐ u ∂unitUniformMeasure, f u ≤ M) :
    Integrable f unitUniformMeasure :=
  Integrable.of_bound hf.aestronglyMeasurable (max M 0) <| by
    filter_upwards [h0, hM] with _ hu0 huM
    rw [Real.norm_eq_abs, abs_of_nonneg hu0]; exact huM.trans (le_max_left M 0)

private lemma integrable_id_map_of_ae_bounds {f : ℝ → ℝ} {M : ℝ}
    (hf : AEMeasurable f unitUniformMeasure)
    (h0 : ∀ᵐ u ∂unitUniformMeasure, 0 ≤ f u)
    (hM : ∀ᵐ u ∂unitUniformMeasure, f u ≤ M) :
    Integrable id (unitUniformMeasure.map f) :=
  (integrable_map_measure continuous_id.aestronglyMeasurable hf).mpr
    (integrable_of_ae_bounds hf h0 hM)

private lemma ofReal_integral_unitDecreasingRearrangement {h : ℝ → ℝ} {M : ℝ}
    (hM : ∀ᵐ u ∂unitUniformMeasure, h u ≤ M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (∫ s in (0 : ℝ)..t, unitDecreasingRearrangement h s) =
      ∫⁻ s in Set.Ioc (0 : ℝ) t,
        unitUniformMeasure.decreasingRearrangement (fun u ↦ ENNReal.ofReal (h u)) s := by
  rw [intervalIntegral.integral_of_le ht.1]
  have hint : IntegrableOn (unitDecreasingRearrangement h) (Set.Ioc (0 : ℝ) t) volume :=
    Integrable.of_bound (measurable_unitDecreasingRearrangement h).aestronglyMeasurable (max M 0)
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (unitDecreasingRearrangement_nonneg h s)]
        exact unitDecreasingRearrangement_le_of_ae_le (le_max_right M 0)
          (hM.mono fun _ hu ↦ hu.trans (le_max_left M 0)) s)
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun s ↦ unitDecreasingRearrangement_nonneg h s),
    setLIntegral_congr Ioo_ae_eq_Ioc.symm, setLIntegral_congr Ioo_ae_eq_Ioc.symm]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [unitDecreasingRearrangement_eq_toReal,
    ENNReal.ofReal_toReal (unitRearrENNReal_ne_top hM s),
    unitRearrENNReal_of_lt_one h (hs.2.trans_le ht.2)]

private lemma ofReal_callPriceMeasure_map {f : ℝ → ℝ} {M c : ℝ}
    (hf : AEMeasurable f unitUniformMeasure)
    (h0 : ∀ᵐ u ∂unitUniformMeasure, 0 ≤ f u)
    (hM : ∀ᵐ u ∂unitUniformMeasure, f u ≤ M) (hc : 0 ≤ c) :
    ENNReal.ofReal (callPriceMeasure (unitUniformMeasure.map f) c) =
      ∫⁻ u, (ENNReal.ofReal (f u) - ENNReal.ofReal c) ∂unitUniformMeasure := by
  have hcall_int : Integrable (fun u ↦ callPayoff c (f u)) unitUniformMeasure :=
    (integrable_map_measure (lipschitzWith_one_callPayoff_right c).continuous.aestronglyMeasurable
      hf).mp (integrable_callPayoff_of_integrable_id (integrable_id_map_of_ae_bounds hf h0 hM) c)
  rw [callPriceMeasure_apply,
    integral_map hf (lipschitzWith_one_callPayoff_right c).continuous.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal hcall_int
      (ae_of_all _ fun u ↦ callPayoff_nonneg c (f u))]
  refine lintegral_congr_ae (h0.mono fun _ _ ↦ ?_)
  dsimp only
  rw [callPayoff_apply, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le,
    ENNReal.ofReal_sub _ hc]

private lemma lintegral_sub_add_mul_eq_lintegral_decreasingRearrangement {f : ℝ → ℝ}
    (hf : AEMeasurable f unitUniformMeasure) {c : ℝ} (hc : 0 < c) :
    let F : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (f u)
    let C : ℝ≥0∞ := ENNReal.ofReal c
    let t : ℝ := (unitUniformMeasure {u | c < f u}).toReal
    ∫⁻ u, (F u - C) ∂unitUniformMeasure + ENNReal.ofReal t * C =
      ∫⁻ s in Set.Ioc (0 : ℝ) t, unitUniformMeasure.decreasingRearrangement F s := by
  intro F C t
  have hF : AEMeasurable F unitUniformMeasure := ENNReal.measurable_ofReal.comp_aemeasurable hf
  have ht_ofReal : ENNReal.ofReal t = unitUniformMeasure {u | c < f u} :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((measure_mono (Set.subset_univ _)).trans_eq measure_univ))
  have hset_F : {u | C < F u} = {u | c < f u} := by
    ext u; exact ofReal_lt_ofReal_iff_of_nonneg hc.le
  have htail : ∫⁻ s in Set.Ioi t, (unitUniformMeasure.decreasingRearrangement F s - C) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) fun s (hs : t < s) ↦
      tsub_eq_zero_of_le (unitUniformMeasure.decreasingRearrangement_le_iff.mpr
        (by rw [hset_F, ← ht_ofReal]; exact ENNReal.ofReal_le_ofReal hs.le)), lintegral_zero]
  have hhead : ∫⁻ s in Set.Ioc (0 : ℝ) t, unitUniformMeasure.decreasingRearrangement F s =
      (∫⁻ s in Set.Ioc (0 : ℝ) t, (unitUniformMeasure.decreasingRearrangement F s - C)) +
        ENNReal.ofReal t * C := by
    have hadd : ∫⁻ s in Set.Ioo (0 : ℝ) t, unitUniformMeasure.decreasingRearrangement F s =
        ∫⁻ s in Set.Ioo (0 : ℝ) t, (unitUniformMeasure.decreasingRearrangement F s - C + C) :=
      setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ (tsub_add_cancel_of_le
        ((unitUniformMeasure.lt_decreasingRearrangement_iff.mpr (by
          rw [hset_F, ← ht_ofReal]
          exact (ENNReal.ofReal_lt_ofReal_iff (hs.1.trans hs.2)).mpr hs.2)).le)).symm
    rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm, hadd, lintegral_add_right _ measurable_const,
      setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm, setLIntegral_congr Ioo_ae_eq_Ioc]
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  rw [hhead, ← unitUniformMeasure.lintegral_decreasingRearrangement (hF.sub_const C),
    ← Set.Ioc_union_Ioi_eq_Ioi ht0, lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
  simp only [unitUniformMeasure.decreasingRearrangement_sub_const, htail, add_zero]

/-- **Continuous Hardy–Littlewood–Pólya majorization theorem on `[0, 1]`**: for measurable
nonnegative a.e.-bounded functions `f, g : ℝ → ℝ` under `unitUniformMeasure`, the pushforward
laws satisfy `ConvexOrder (unitUniformMeasure.map f) (unitUniformMeasure.map g)` if and only if
`f` and `g` have the same integral on `[0, 1]` and the prefix integrals of
`unitDecreasingRearrangement f` are dominated by those of `unitDecreasingRearrangement g` on
`[0, 1]`. -/
theorem convexOrder_iff_forall_integral_unitDecreasingRearrangement_le {f g : ℝ → ℝ} {Mf Mg : ℝ}
    (hf : AEMeasurable f unitUniformMeasure) (hg : AEMeasurable g unitUniformMeasure)
    (hf0 : ∀ᵐ u ∂unitUniformMeasure, 0 ≤ f u) (hg0 : ∀ᵐ u ∂unitUniformMeasure, 0 ≤ g u)
    (hfM : ∀ᵐ u ∂unitUniformMeasure, f u ≤ Mf) (hgM : ∀ᵐ u ∂unitUniformMeasure, g u ≤ Mg) :
    ConvexOrder (unitUniformMeasure.map f) (unitUniformMeasure.map g) ↔
      ((∫ u in (0 : ℝ)..1, f u) = ∫ u in (0 : ℝ)..1, g u) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (∫ s in (0 : ℝ)..t, unitDecreasingRearrangement f s) ≤
            ∫ s in (0 : ℝ)..t, unitDecreasingRearrangement g s := by
  have hf_id := integrable_id_map_of_ae_bounds hf hf0 hfM
  have hg_id := integrable_id_map_of_ae_bounds hg hg0 hgM
  have hf_int := integrable_of_ae_bounds hf hf0 hfM
  have hg_int := integrable_of_ae_bounds hg hg0 hgM
  have hmean_iff : (∫ y, y ∂(unitUniformMeasure.map f) = ∫ y, y ∂(unitUniformMeasure.map g)) ↔
      (∫ u in (0 : ℝ)..1, f u) = ∫ u in (0 : ℝ)..1, g u := by
    rw [integral_map hf (f := fun y : ℝ ↦ y) continuous_id.aestronglyMeasurable,
      integral_map hg (f := fun y : ℝ ↦ y) continuous_id.aestronglyMeasurable,
      integral_unitUniformMeasure, integral_unitUniformMeasure]
  rw [convexOrder_iff_isCallConvexOrder, isCallConvexOrder_iff]
  constructor
  · rintro ⟨_, _, hmean, hcall⟩
    refine ⟨hmean_iff.mp hmean, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | _
    · simp
    set F : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (f u)
    set G : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (g u)
    have hF : AEMeasurable F unitUniformMeasure := ENNReal.measurable_ofReal.comp_aemeasurable hf
    have hG : AEMeasurable G unitUniformMeasure := ENNReal.measurable_ofReal.comp_aemeasurable hg
    set C : ℝ≥0∞ := unitUniformMeasure.decreasingRearrangement G t
    set c : ℝ := C.toReal
    have hCc : ENNReal.ofReal c = C := ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((unitUniformMeasure.decreasingRearrangement_le_essSup G t).trans
          (essSup_le_of_ae_le _ (hgM.mono fun _ hu ↦ ENNReal.ofReal_le_ofReal hu))))
    have hle_enn : ∫⁻ s in Set.Ioc (0 : ℝ) t, unitUniformMeasure.decreasingRearrangement F s ≤
        ∫⁻ s in Set.Ioc (0 : ℝ) t, unitUniformMeasure.decreasingRearrangement G s := by
      calc ∫⁻ s in Set.Ioc (0 : ℝ) t, unitUniformMeasure.decreasingRearrangement F s
          ≤ ∫⁻ u, (F u - C) ∂unitUniformMeasure + ENNReal.ofReal t * C :=
            unitUniformMeasure.lintegral_decreasingRearrangement_le_lintegral_sub hF t C
        _ = ENNReal.ofReal (callPriceMeasure (unitUniformMeasure.map f) c) +
              ENNReal.ofReal t * C := by
            rw [← hCc, ofReal_callPriceMeasure_map hf hf0 hfM ENNReal.toReal_nonneg]
        _ ≤ ENNReal.ofReal (callPriceMeasure (unitUniformMeasure.map g) c) +
              ENNReal.ofReal t * C :=
            add_le_add (ENNReal.ofReal_le_ofReal (hcall c)) le_rfl
        _ = ∫⁻ u, (G u - C) ∂unitUniformMeasure + ENNReal.ofReal t * C := by
            rw [← hCc, ofReal_callPriceMeasure_map hg hg0 hgM ENNReal.toReal_nonneg]
        _ = ∫⁻ s in Set.Ioc (0 : ℝ) t, unitUniformMeasure.decreasingRearrangement G s :=
            (unitUniformMeasure.lintegral_decreasingRearrangement_eq_lintegral_sub hG t).symm
    rw [← ofReal_integral_unitDecreasingRearrangement hfM ht,
      ← ofReal_integral_unitDecreasingRearrangement hgM ht] at hle_enn
    exact (ENNReal.ofReal_le_ofReal_iff (intervalIntegral.integral_nonneg ht.1 fun s _ ↦
      unitDecreasingRearrangement_nonneg g s)).mp hle_enn
  · rintro ⟨hmean, hmaj⟩
    refine ⟨hf_id, hg_id, hmean_iff.mpr hmean, fun c ↦ ?_⟩
    rcases le_or_gt c 0 with hc | hc
    · rw [callPriceMeasure_apply, callPriceMeasure_apply,
        integral_map hf (lipschitzWith_one_callPayoff_right c).continuous.aestronglyMeasurable,
        integral_map hg (lipschitzWith_one_callPayoff_right c).continuous.aestronglyMeasurable,
        integral_congr_ae (hf0.mono fun _ hu ↦ callPayoff_of_ge (hc.trans hu)),
        integral_congr_ae (hg0.mono fun _ hu ↦ callPayoff_of_ge (hc.trans hu)),
        integral_sub hf_int (integrable_const c), integral_sub hg_int (integrable_const c)]
      simp_rw [integral_unitUniformMeasure, hmean]; exact le_rfl
    · set F : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (f u)
      set G : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (g u)
      set C : ℝ≥0∞ := ENNReal.ofReal c
      set t : ℝ := (unitUniformMeasure {u | c < f u}).toReal
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ENNReal.toReal_nonneg, by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top
          ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)⟩
      have hle_sum : ∫⁻ u, (F u - C) ∂unitUniformMeasure + ENNReal.ofReal t * C ≤
          ∫⁻ u, (G u - C) ∂unitUniformMeasure + ENNReal.ofReal t * C :=
        calc ∫⁻ u, (F u - C) ∂unitUniformMeasure + ENNReal.ofReal t * C
            = ∫⁻ s in Set.Ioc (0 : ℝ) t, unitUniformMeasure.decreasingRearrangement F s :=
              lintegral_sub_add_mul_eq_lintegral_decreasingRearrangement hf hc
          _ = ENNReal.ofReal (∫ s in (0 : ℝ)..t, unitDecreasingRearrangement f s) :=
              (ofReal_integral_unitDecreasingRearrangement hfM ht_mem).symm
          _ ≤ ENNReal.ofReal (∫ s in (0 : ℝ)..t, unitDecreasingRearrangement g s) :=
              ENNReal.ofReal_le_ofReal (hmaj t ht_mem)
          _ = ∫⁻ s in Set.Ioc (0 : ℝ) t, unitUniformMeasure.decreasingRearrangement G s :=
              ofReal_integral_unitDecreasingRearrangement hgM ht_mem
          _ ≤ ∫⁻ u, (G u - C) ∂unitUniformMeasure + ENNReal.ofReal t * C :=
              unitUniformMeasure.lintegral_decreasingRearrangement_le_lintegral_sub
                (ENNReal.measurable_ofReal.comp_aemeasurable hg) t C
      have hle_sub := (ENNReal.add_le_add_iff_right
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).mp hle_sum
      rw [← ofReal_callPriceMeasure_map hf hf0 hfM hc.le,
        ← ofReal_callPriceMeasure_map hg hg0 hgM hc.le] at hle_sub
      exact (ENNReal.ofReal_le_ofReal_iff (callPriceMeasure_nonneg _ c)).mp hle_sub

/-- **Hardy–Littlewood–Pólya majorization (sufficient condition on `[0, 1]`-valued maps)**: if
measurable `f, g : ℝ → ℝ` map `[0, 1]` into `[0, 1]`, have equal integrals on `[0, 1]`, and satisfy
`∫ s in 0..t, unitDecreasingRearrangement f s ≤ ∫ s in 0..t, unitDecreasingRearrangement g s` for
all `t ∈ [0, 1]`, then `ConvexOrder (unitUniformMeasure.map f) (unitUniformMeasure.map g)`. -/
theorem convexOrder_of_forall_integral_unitDecreasingRearrangement_le {f g : ℝ → ℝ}
    (hf : AEMeasurable f unitUniformMeasure) (hg : AEMeasurable g unitUniformMeasure)
    (hf_maps : Set.MapsTo f (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))
    (hg_maps : Set.MapsTo g (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))
    (hmean : (∫ u in (0 : ℝ)..1, f u) = ∫ u in (0 : ℝ)..1, g u)
    (hmaj : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∫ s in (0 : ℝ)..t, unitDecreasingRearrangement f s) ≤
        ∫ s in (0 : ℝ)..t, unitDecreasingRearrangement g s) :
    ConvexOrder (unitUniformMeasure.map f) (unitUniformMeasure.map g) :=
  (convexOrder_iff_forall_integral_unitDecreasingRearrangement_le hf hg
    (ae_mem_Icc_unitUniformMeasure.mono fun _ hu ↦ (hf_maps hu).1)
    (ae_mem_Icc_unitUniformMeasure.mono fun _ hu ↦ (hg_maps hu).1)
    (ae_mem_Icc_unitUniformMeasure.mono fun _ hu ↦ (hf_maps hu).2)
    (ae_mem_Icc_unitUniformMeasure.mono fun _ hu ↦ (hg_maps hu).2)).mpr ⟨hmean, hmaj⟩

/-- **Single-crossing integral majorization**: if `f` and `g` are interval-integrable on `[0, 1]`
with equal integrals, and `f ≤ g` on `[0, t₀]` while `g ≤ f` on `[t₀, 1]`, then
`∫ s in 0..t, f s ≤ ∫ s in 0..t, g s` for every `t ∈ [0, 1]`. -/
theorem integral_le_of_single_crossing {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (hmean : (∫ u in (0 : ℝ)..1, f u) = ∫ u in (0 : ℝ)..1, g u) {t₀ : ℝ}
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) t₀, f t ≤ g t)
    (hge : ∀ t ∈ Set.Icc t₀ 1, g t ≤ f t)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..t, f s) ≤ ∫ s in (0 : ℝ)..t, g s := by
  have hf_sub : IntervalIntegrable f volume 0 t :=
    hf.mono_set (Set.uIcc_subset_uIcc_left (by simp [ht]))
  have hg_sub : IntervalIntegrable g volume 0 t :=
    hg.mono_set (Set.uIcc_subset_uIcc_left (by simp [ht]))
  rcases le_total t t₀ with htt₀ | ht₀t
  · exact intervalIntegral.integral_mono_on ht.1 hf_sub hg_sub fun s hs ↦
      hle s ⟨hs.1, hs.2.trans htt₀⟩
  · have hf_tail : IntervalIntegrable f volume t 1 :=
      hf.mono_set (Set.uIcc_subset_uIcc_right (by simp [ht]))
    have hg_tail : IntervalIntegrable g volume t 1 :=
      hg.mono_set (Set.uIcc_subset_uIcc_right (by simp [ht]))
    have htail := intervalIntegral.integral_mono_on ht.2 hg_tail hf_tail fun s hs ↦
      hge s ⟨ht₀t.trans hs.1, hs.2⟩
    linarith [intervalIntegral.integral_add_adjacent_intervals hf_sub hf_tail,
      intervalIntegral.integral_add_adjacent_intervals hg_sub hg_tail]

/-- **Single-crossing criterion for `ProbabilityTheory.ConvexOrder`**: if `f, g : ℝ → ℝ` are
antitone on `[0, 1]`, map `[0, 1]` into `[0, 1]`, have equal integrals on `[0, 1]`, and cross at
most once from `f ≤ g` on `[0, t₀]` to `g ≤ f` on `[t₀, 1]`, then
`ConvexOrder (unitUniformMeasure.map f) (unitUniformMeasure.map g)`. -/
theorem convexOrder_of_single_crossing {f g : ℝ → ℝ}
    (hf_anti : AntitoneOn f (Set.Icc (0 : ℝ) 1)) (hg_anti : AntitoneOn g (Set.Icc (0 : ℝ) 1))
    (hf_maps : Set.MapsTo f (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))
    (hg_maps : Set.MapsTo g (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))
    (hmean : (∫ u in (0 : ℝ)..1, f u) = ∫ u in (0 : ℝ)..1, g u) {t₀ : ℝ}
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) t₀, f t ≤ g t)
    (hge : ∀ t ∈ Set.Icc t₀ 1, g t ≤ f t) :
    ConvexOrder (unitUniformMeasure.map f) (unitUniformMeasure.map g) := by
  have hf_meas := aemeasurable_of_antitoneOn hf_anti
  have hg_meas := aemeasurable_of_antitoneOn hg_anti
  have mk_int : ∀ {p : ℝ → ℝ}, AEMeasurable p unitUniformMeasure →
      Set.MapsTo p (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) → IntervalIntegrable p volume 0 1 :=
    fun hp hpm ↦ by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      have h := integrable_of_ae_bounds hp
        (ae_mem_Icc_unitUniformMeasure.mono fun _ hu ↦ (hpm hu).1)
        (ae_mem_Icc_unitUniformMeasure.mono fun _ hu ↦ (hpm hu).2)
      rwa [unitUniformMeasure_def] at h
  refine convexOrder_of_forall_integral_unitDecreasingRearrangement_le
    hf_meas hg_meas hf_maps hg_maps hmean fun t ht ↦ ?_
  have hsub_ae : ∀ {p q : ℝ → ℝ}, p =ᵐ[unitUniformMeasure] q →
      (∫ s in (0 : ℝ)..t, p s) = ∫ s in (0 : ℝ)..t, q s := fun hpq ↦ by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    rw [unitUniformMeasure_def, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hpq
    filter_upwards [hpq] with _ hs hst; exact hs ⟨hst.1.le, hst.2.trans ht.2⟩
  rw [hsub_ae (ae_eq_unitDecreasingRearrangement_of_antitoneOn hf_anti fun _ hu ↦ (hf_maps hu).1),
    hsub_ae (ae_eq_unitDecreasingRearrangement_of_antitoneOn hg_anti fun _ hu ↦ (hg_maps hu).1)]
  exact integral_le_of_single_crossing (mk_int hf_meas hf_maps) (mk_int hg_meas hg_maps)
    hmean hle hge ht

end Majorization

/-! ### 4. Uniform-law rigidity for `1`-Lipschitz maps on `[0, 1]` -/

section UniformRigidity

/-- **Uniform-law rigidity for `1`-Lipschitz maps**: if `h : ℝ → ℝ` is `1`-Lipschitz on `[0, 1]`,
maps `[0, 1]` into `[0, 1]`, and preserves `unitUniformMeasure`, then either `h u = u` for all
`u ∈ [0, 1]` or `h u = 1 - u` for all `u ∈ [0, 1]`. -/
theorem eq_id_or_one_sub_of_lipschitzOnWith_one_map_unitUniformMeasure {h : ℝ → ℝ}
    (hlip : LipschitzOnWith 1 h (Set.Icc (0 : ℝ) 1))
    (hmaps : Set.MapsTo h (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))
    (hmap : unitUniformMeasure.map h = unitUniformMeasure) :
    (∀ u ∈ Set.Icc (0 : ℝ) 1, h u = u) ∨ (∀ u ∈ Set.Icc (0 : ℝ) 1, h u = 1 - u) := by
  have hcont := hlip.continuousOn
  have haemeas : AEMeasurable h unitUniformMeasure := by
    rw [unitUniformMeasure_def]; exact hcont.aemeasurable measurableSet_Icc
  let S : Set ℝ := h '' Set.Icc (0 : ℝ) 1
  have hS_closed : IsClosed S := (isCompact_Icc.image_of_continuousOn hcont).isClosed
  have hS_meas : unitUniformMeasure S = 1 := by
    rw [← hmap, Measure.map_apply_of_aemeasurable haemeas hS_closed.measurableSet]
    refine le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) ?_
    rw [← measure_univ (μ := unitUniformMeasure), unitUniformMeasure_def,
      Measure.restrict_apply' measurableSet_Icc, Set.univ_inter,
      Measure.restrict_apply' measurableSet_Icc]
    exact measure_mono fun u hu ↦ ⟨⟨u, hu, rfl⟩, hu⟩
  have hS_eq : S = Set.Icc (0 : ℝ) 1 := by
    refine Set.Subset.antisymm hmaps.image_subset fun y hy ↦ ?_
    by_contra hyS
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_closed.isOpen_compl y hyS
    let a := max (0 : ℝ) (y - ε)
    let b := min (1 : ℝ) (y + ε)
    have hab : a < b := by
      dsimp only [a, b]; rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨by linarith, by linarith [hy.1]⟩, ⟨by linarith [hy.2], by linarith⟩⟩
    have hpos : 0 < unitUniformMeasure (Set.Ioo a b) := by
      have hinter : Set.Ioo a b ∩ Set.Icc (0 : ℝ) 1 = Set.Ioo a b :=
        Set.inter_eq_left.mpr fun _ hz ↦
          ⟨(le_max_left 0 _).trans hz.1.le, hz.2.le.trans (min_le_left 1 _)⟩
      rw [unitUniformMeasure_def, Measure.restrict_apply measurableSet_Ioo, hinter, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    have hsub_compl : Set.Ioo a b ⊆ Sᶜ := fun z hz ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right (0 : ℝ) (y - ε)).trans_lt hz.1],
        by linarith [hz.2.trans_le (min_le_right (1 : ℝ) (y + ε))]⟩
    have hzero : unitUniformMeasure (Set.Ioo a b) = 0 :=
      le_antisymm ((measure_mono hsub_compl).trans_eq (by
        rw [measure_compl hS_closed.measurableSet (measure_ne_top _ _), measure_univ, hS_meas,
          tsub_self])) bot_le
    rw [hzero] at hpos; exact lt_irrefl _ hpos
  obtain ⟨u₀, hu₀, hhu₀⟩ : (0 : ℝ) ∈ S := hS_eq.symm ▸ ⟨le_rfl, zero_le_one⟩
  obtain ⟨u₁, hu₁, hhu₁⟩ : (1 : ℝ) ∈ S := hS_eq.symm ▸ ⟨zero_le_one, le_rfl⟩
  have hdist1 : 1 ≤ |u₁ - u₀| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, hhu₁, hhu₀, sub_zero, abs_one] using
      hlip.dist_le_mul u₁ hu₁ u₀ hu₀
  have hlip_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |h x - h y| ≤ |x - y| :=
    fun x hx y hy ↦ by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hlip.dist_le_mul x hx y hy
  have hends : (u₀ = 0 ∧ u₁ = 1) ∨ (u₀ = 1 ∧ u₁ = 0) := by
    rcases le_total u₀ u₁ with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist1
      exact Or.inl ⟨by linarith [hu₀.1, hu₁.2], by linarith [hu₀.1, hu₁.2]⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdist1
      exact Or.inr ⟨by linarith [hu₀.2, hu₁.1], by linarith [hu₀.2, hu₁.1]⟩
  rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine Or.inl fun u hu ↦ ?_
    have h1 := hlip_le u hu 0 ⟨le_rfl, zero_le_one⟩
    have h2 := hlip_le 1 ⟨zero_le_one, le_rfl⟩ u hu
    rw [hhu₀, sub_zero, sub_zero, abs_of_nonneg (hmaps hu).1, abs_of_nonneg hu.1] at h1
    rw [hhu₁, abs_of_nonneg (sub_nonneg.mpr (hmaps hu).2),
      abs_of_nonneg (sub_nonneg.mpr hu.2)] at h2
    linarith
  · refine Or.inr fun u hu ↦ ?_
    have h1 := hlip_le 0 ⟨le_rfl, zero_le_one⟩ u hu
    have h2 := hlip_le u hu 1 ⟨zero_le_one, le_rfl⟩
    rw [hhu₁, zero_sub, abs_of_nonneg (sub_nonneg.mpr (hmaps hu).2), abs_neg,
      abs_of_nonneg hu.1] at h1
    rw [hhu₀, sub_zero, abs_of_nonneg (hmaps hu).1, abs_of_nonpos (sub_nonpos.mpr hu.2),
      neg_sub] at h2
    linarith

end UniformRigidity

/-! ### 5. Explicit evaluations, non-vacuity, and sharpness witnesses -/

section Witnesses

/-- The decreasing rearrangement of the identity map on `[0, 1]` is `t ↦ 1 - t` on `[0, 1]`. -/
theorem unitDecreasingRearrangement_id {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    unitDecreasingRearrangement id t = 1 - t := by
  have hM : ∀ᵐ u ∂unitUniformMeasure, (id : ℝ → ℝ) u ≤ 1 :=
    ae_mem_Icc_unitUniformMeasure.mono fun _ hu ↦ hu.2
  have hvol_gt : ∀ c : ℝ, 0 ≤ c →
      unitUniformMeasure {u : ℝ | c < id u} = ENNReal.ofReal (1 - c) := fun c hc ↦ by
    rw [unitUniformMeasure_def, Measure.restrict_apply' measurableSet_Icc]
    have hset : {u : ℝ | c < id u} ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc c 1 := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, id_eq, Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun ⟨hgt, _, hu1⟩ ↦ ⟨hgt, hu1⟩, fun ⟨hgt, hu1⟩ ↦ ⟨hgt, hc.trans hgt.le, hu1⟩⟩
    rw [hset, Real.volume_Ioc]
  have hlt_one : ∀ s ∈ Set.Ico (0 : ℝ) 1, unitDecreasingRearrangement id s = 1 - s := fun s hs ↦
    le_antisymm
      ((unitDecreasingRearrangement_le_iff hM (sub_nonneg.mpr hs.2.le) hs.2).mpr
        (by rw [hvol_gt (1 - s) (sub_nonneg.mpr hs.2.le), sub_sub_cancel]))
      (le_of_forall_lt fun c hc ↦ (lt_or_ge c 0).elim
        (fun hc0 ↦ hc0.trans_le (unitDecreasingRearrangement_nonneg id s))
        (fun hc0 ↦ (lt_unitDecreasingRearrangement_iff hM hc0 hs.2).mpr <| by
          rw [hvol_gt c hc0]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hs.1])).mpr (by linarith)))
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · exact tendsto_nhds_unique
      ((tendsto_unitDecreasingRearrangement_nhdsLT_one hM).congr'
        (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun s hs ↦ hlt_one s ⟨hs.1.le, hs.2⟩))
      (((continuous_const.sub continuous_id).tendsto 1).mono_left nhdsWithin_le_nhds)
  · exact hlt_one t ⟨ht.1, ht1⟩

/-- Strict non-vacuity witness for `ProbabilityTheory.convexOrder_of_single_crossing`: the
pushforward of the constant map `1 / 2` strictly precedes the pushforward of `u ↦ 1 - u` in
`ProbabilityTheory.ConvexOrder`. -/
theorem exists_ne_convexOrder_of_single_crossing :
    ∃ f g : ℝ → ℝ,
      unitUniformMeasure.map f ≠ unitUniformMeasure.map g ∧
        ConvexOrder (unitUniformMeasure.map f) (unitUniformMeasure.map g) := by
  let f : ℝ → ℝ := fun _ ↦ 1 / 2
  let g : ℝ → ℝ := fun u ↦ 1 - u
  refine ⟨f, g, fun heq ↦ ?_, ?_⟩
  · have hval := congrArg (fun m : Measure ℝ ↦ m ({(1 : ℝ) / 2})) heq
    dsimp only [f, g] at hval
    rw [Measure.map_apply measurable_const (measurableSet_singleton _),
      Measure.map_apply (f := fun u : ℝ ↦ 1 - u) (by fun_prop) (measurableSet_singleton _),
      show (fun _ : ℝ ↦ (1 : ℝ) / 2) ⁻¹' {(1 : ℝ) / 2} = Set.univ from
        Set.eq_univ_of_forall fun _ ↦ rfl,
      show (fun u : ℝ ↦ 1 - u) ⁻¹' {(1 : ℝ) / 2} = {(1 : ℝ) / 2} from by
        ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff]; constructor <;> intro h <;>
          linarith,
      measure_univ, measure_singleton] at hval
    exact one_ne_zero hval
  · refine convexOrder_of_single_crossing (t₀ := 1 / 2)
      (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ hab ↦ sub_le_sub_left hab 1)
      (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      ?_ (fun _ ht ↦ by dsimp only [f, g]; linarith [ht.2])
      (fun _ ht ↦ by dsimp only [f, g]; linarith [ht.1])
    simp only [f, g]
    have hsymm : (∫ u in (0 : ℝ)..1, (1 - u)) = ∫ u in (0 : ℝ)..1, u := by
      simpa using intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u) (1 : ℝ)
        (a := (0 : ℝ)) (b := 1)
    have hsub := intervalIntegral.integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun u : ℝ ↦ u)
      (intervalIntegrable_const (μ := volume)) (continuous_id.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const] at hsub ⊢
    simp only [sub_zero, smul_eq_mul, one_mul] at hsub ⊢
    linarith

/-- Sharpness witness for `eq_id_or_one_sub_of_lipschitzOnWith_one_map_unitUniformMeasure`: the
`2`-Lipschitz tent map `u ↦ if u ≤ 1 / 2 then 2 * u else 2 * (1 - u)` maps `[0, 1]` into `[0, 1]`
and preserves `unitUniformMeasure`, yet is neither `u ↦ u` nor `u ↦ 1 - u` on `[0, 1]` (and fails
to be `1`-Lipschitz). -/
theorem exists_lipschitzOnWith_two_map_unitUniformMeasure_ne :
    ∃ h : ℝ → ℝ,
      LipschitzOnWith 2 h (Set.Icc (0 : ℝ) 1) ∧
      ¬ LipschitzOnWith 1 h (Set.Icc (0 : ℝ) 1) ∧
      Set.MapsTo h (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) ∧
      unitUniformMeasure.map h = unitUniformMeasure ∧
      ¬ (∀ u ∈ Set.Icc (0 : ℝ) 1, h u = u) ∧
      ¬ (∀ u ∈ Set.Icc (0 : ℝ) 1, h u = 1 - u) := by
  let h : ℝ → ℝ := fun u ↦ if u ≤ 1 / 2 then 2 * u else 2 * (1 - u)
  have hformula : ∀ u : ℝ, h u = 1 - |2 * u - 1| := fun u ↦ by
    dsimp only [h]; split_ifs
    · rw [abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  have hlip2 : LipschitzOnWith 2 h (Set.Icc (0 : ℝ) 1) :=
    LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
      rw [Real.dist_eq, Real.dist_eq, hformula x, hformula y,
        show (1 - |2 * x - 1|) - (1 - |2 * y - 1|) = |2 * y - 1| - |2 * x - 1| by ring]
      calc |(|2 * y - 1| - |2 * x - 1|)|
          ≤ |(2 * y - 1) - (2 * x - 1)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = ((2 : ℝ≥0) : ℝ) * |x - y| := by
            rw [show (2 * y - 1) - (2 * x - 1) = -(2 * (x - y)) by ring, abs_neg, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hnot1 : ¬ LipschitzOnWith 1 h (Set.Icc (0 : ℝ) 1) := fun hlip1 ↦ by
    have h1 := hlip1.dist_le_mul (1 / 2) ⟨by norm_num, by norm_num⟩ 0 ⟨le_rfl, zero_le_one⟩
    simp only [h, Real.dist_eq, NNReal.coe_one, one_mul] at h1; norm_num at h1
  have hmaps : Set.MapsTo h (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := fun _ hu ↦ by
    dsimp only [h]; split_ifs <;> exact ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
  have hmeas : Measurable h := by
    rw [show h = fun u ↦ 1 - |2 * u - 1| from funext hformula]
    exact (continuous_const.sub
      (((continuous_const.mul continuous_id).sub continuous_const).abs)).measurable
  have hmap : unitUniformMeasure.map h = unitUniformMeasure := by
    refine Measure.ext_of_Iic _ _ fun a ↦ ?_
    rw [Measure.map_apply hmeas measurableSet_Iic, unitUniformMeasure_def,
      Measure.restrict_apply' measurableSet_Icc, Measure.restrict_apply' measurableSet_Icc]
    rcases lt_or_ge a 0 with ha0 | ha0
    · have h1 : h ⁻¹' Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = ∅ :=
        Set.eq_empty_of_forall_notMem fun u ⟨hua, hu⟩ ↦ by
          have : h u ≤ a := hua; linarith [(hmaps hu).1]
      have h2 : Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = ∅ :=
        Set.eq_empty_of_forall_notMem fun u ⟨hua, hu⟩ ↦ by
          have : u ≤ a := hua; linarith [hu.1]
      rw [h1, h2]
    · rcases le_or_gt 1 a with ha1 | ha1
      · have h1 : h ⁻¹' Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 :=
          Set.inter_eq_right.mpr fun _ hu ↦ (hmaps hu).2.trans ha1
        have h2 : Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 :=
          Set.inter_eq_right.mpr fun _ hu ↦ hu.2.trans ha1
        rw [h1, h2]
      · have h1 : h ⁻¹' Set.Iic a ∩ Set.Icc (0 : ℝ) 1 =
            Set.Icc (0 : ℝ) (a / 2) ∪ Set.Icc (1 - a / 2) 1 := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc,
            Set.mem_union, h]
          split_ifs
          · exact ⟨fun ⟨_, hu0, _⟩ ↦ Or.inl ⟨hu0, by linarith⟩, fun h' ↦ h'.elim
              (fun ⟨hu0, _⟩ ↦ ⟨by linarith, hu0, by linarith⟩) fun _ ↦ by linarith⟩
          · exact ⟨fun ⟨_, _, hu1⟩ ↦ Or.inr ⟨by linarith, hu1⟩, fun h' ↦ h'.elim
              (fun _ ↦ by linarith) fun ⟨_, hu1⟩ ↦ ⟨by linarith, by linarith, hu1⟩⟩
        have h2 : Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) a := by
          ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
          exact ⟨fun ⟨hua, hu0, _⟩ ↦ ⟨hu0, hua⟩, fun ⟨hu0, hua⟩ ↦ ⟨hua, hu0, hua.trans ha1.le⟩⟩
        have hdisj : Disjoint (Set.Icc (0 : ℝ) (a / 2)) (Set.Icc (1 - a / 2) 1) :=
          Set.disjoint_left.mpr fun _ h1u h2u ↦ by linarith [h1u.2, h2u.1]
        rw [h1, h2, measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
          Real.volume_Icc, sub_zero, sub_zero, ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring
  exact ⟨h, hlip2, hnot1, hmaps, hmap,
    fun hid ↦ by
      have hval := hid (1 / 2) ⟨by norm_num, by norm_num⟩
      simp only [h] at hval; norm_num at hval,
    fun hrev ↦ by
      have hval := hrev 0 ⟨le_rfl, zero_le_one⟩
      simp only [h] at hval; norm_num at hval⟩

end Witnesses

end ProbabilityTheory
