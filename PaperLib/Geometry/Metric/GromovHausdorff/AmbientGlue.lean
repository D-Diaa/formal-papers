module

public import PaperLib.Geometry.Metric.GromovHausdorff.SpatialProkhorov
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Compact Ambient Isometric Glue for `rGHPf` Convergence

Given a sequence of compact nonempty metric Borel spaces `(Kn n, μn n, fn n, ρn n)` converging in
rooted Gromov–Hausdorff–Prokhorov–function distance (`GromovHausdorff.rghpfDist`) to a compact
nonempty metric Borel space `(K, μ, f, ρ)`, this module constructs a single compact metric Borel
space `Z` into which all `Kn n` and `K` embed isometrically, carrying a continuous map `F : Z → Y`
extending all `fn n` and `f`, such that roots converge, the embedded spaces satisfy two-sided
Hausdorff proximity, and pushforward measures converge weakly on `C(Z, ℝ)`.

All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.Analysis.tendsto_integral_of_tendsto_levyProkhorovEDist`: weak convergence on
  `C(Z, ℝ)` of finite Borel measures on a compact metric space from Lévy–Prokhorov convergence.
- `PaperLib.Analysis.exists_compact_ambientGlue_of_rghpf`: existence of the common compact ambient
  metric Borel space, isometric embeddings, continuous function extension, root convergence,
  two-sided Hausdorff proximity, and weak measure convergence from `rghpfDist → 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace PaperLib.Analysis

/-! ### Weak Convergence from Lévy–Prokhorov Convergence on Compact Spaces -/

private lemma integral_le_of_levyProkhorovEDist_lt_compact {Z : Type*}
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {ν₁ ν₂ : Measure Z} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h : BoundedContinuousFunction Z ℝ) (h_nn : ∀ z, 0 ≤ h z) {η ε r : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (hεr : ε < r) (huc : ∀ z₁ z₂ : Z, dist z₁ z₂ < r → |h z₁ - h z₂| ≤ η)
    (hlp : levyProkhorovEDist ν₁ ν₂ < ENNReal.ofReal ε) :
    ∫ z, h z ∂ν₁ ≤ (∫ z, h z ∂ν₂) + η * ν₂.real Set.univ + ε * ‖h‖ := by
  let hηf : BoundedContinuousFunction Z ℝ := h + BoundedContinuousFunction.const Z η
  have hhη_nn : ∀ z, 0 ≤ hηf z := fun z ↦ add_nonneg (h_nn z) hη.le
  have hnorm_le : ‖h‖ ≤ ‖hηf‖ := by
    rw [BoundedContinuousFunction.norm_le (norm_nonneg hηf)]
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (h_nn z)]
    have hle : h z ≤ hηf z := by
      change h z ≤ h z + η
      linarith
    exact hle.trans ((le_abs_self (hηf z)).trans
      (by simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm hηf z))
  have hbase := BoundedContinuousFunction.integral_le_of_levyProkhorovEDist_lt ν₁ ν₂ hε hlp h
    (Filter.Eventually.of_forall h_nn)
  have hsub : ∀ t : ℝ, thickening ε {a : Z | t ≤ h a} ⊆ {z : Z | t ≤ hηf z} := by
    intro t z hz
    rw [mem_thickening_iff] at hz
    obtain ⟨a, ha, hza⟩ := hz
    have hdiff : |h z - h a| ≤ η := huc z a (hza.trans hεr)
    have hha : h a - h z ≤ η := by
      have := neg_le_of_abs_le hdiff
      linarith
    change t ≤ h z + η
    linarith [show t ≤ h a from ha]
  have hint_th : IntegrableOn (fun t : ℝ ↦ ν₂.real (thickening ε {a : Z | t ≤ h a}))
      (Ioc 0 ‖h‖) := by
    refine Measure.integrableOn_of_bounded (M := ν₂.real Set.univ) measure_Ioc_lt_top.ne ?_ ?_
    · exact (Measurable.ennreal_toReal (Antitone.measurable fun _ _ hst ↦
        measure_mono (thickening_subset_of_subset ε fun _ ha ↦ hst.trans ha))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (subset_univ _)
  have hint_hη : IntegrableOn (fun t : ℝ ↦ ν₂.real {z : Z | t ≤ hηf z}) (Ioc 0 ‖hηf‖) := by
    refine Measure.integrableOn_of_bounded (M := ν₂.real Set.univ) measure_Ioc_lt_top.ne ?_ ?_
    · exact (Measurable.ennreal_toReal (Antitone.measurable fun _ _ hst ↦
        measure_mono fun _ ha ↦ hst.trans ha)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (subset_univ _)
  have hmono1 : (∫ t in Ioc 0 ‖h‖, ν₂.real (thickening ε {a : Z | t ≤ h a})) ≤
      ∫ t in Ioc 0 ‖h‖, ν₂.real {z : Z | t ≤ hηf z} :=
    setIntegral_mono hint_th (hint_hη.mono_set (Ioc_subset_Ioc_right hnorm_le)) fun t ↦
      measureReal_mono (hsub t)
  have hmono2 : (∫ t in Ioc 0 ‖h‖, ν₂.real {z : Z | t ≤ hηf z}) ≤
      ∫ t in Ioc 0 ‖hηf‖, ν₂.real {z : Z | t ≤ hηf z} :=
    setIntegral_mono_set hint_hη (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Filter.Eventually.of_forall (Ioc_subset_Ioc_right hnorm_le))
  have hcake : (∫ t in Ioc 0 ‖hηf‖, ν₂.real {z : Z | t ≤ hηf z}) = ∫ z, hηf z ∂ν₂ :=
    (BoundedContinuousFunction.integral_eq_integral_meas_le hηf ν₂
      (Filter.Eventually.of_forall hhη_nn)).symm
  have hadd : ∫ z, hηf z ∂ν₂ = (∫ z, h z ∂ν₂) + η * ν₂.real Set.univ := by
    have h1 : Integrable (fun z ↦ h z) ν₂ := h.integrable ν₂
    have h2 : Integrable (fun _ : Z ↦ η) ν₂ := integrable_const η
    calc ∫ z, hηf z ∂ν₂
        = ∫ z, (h z + η) ∂ν₂ := rfl
      _ = (∫ z, h z ∂ν₂) + ∫ _ : Z, η ∂ν₂ := integral_add h1 h2
      _ = (∫ z, h z ∂ν₂) + η * ν₂.real Set.univ := by
        rw [integral_const, smul_eq_mul, mul_comm]
  linarith

private lemma measureReal_univ_le_add_of_levyProkhorovEDist_lt {Z : Type*}
    [MetricSpace Z] [MeasurableSpace Z]
    {ν₁ ν₂ : Measure Z} [IsFiniteMeasure ν₂]
    {ε : ℝ} (hε : 0 < ε) (hlp : levyProkhorovEDist ν₁ ν₂ < ENNReal.ofReal ε) :
    ν₁.real Set.univ ≤ ν₂.real Set.univ + ε := by
  have h1 := left_measure_le_of_levyProkhorovEDist_lt hlp MeasurableSet.univ
  have h1' : ν₁ Set.univ ≤ ν₂ Set.univ + ENNReal.ofReal ε :=
    h1.trans (add_le_add (measure_mono (subset_univ _)) le_rfl)
  have hto := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν₂ _, ENNReal.ofReal_ne_top⟩) h1'
  rwa [ENNReal.toReal_add (measure_ne_top ν₂ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε.le] at hto

/-- On a compact metric Borel space, convergence of finite Borel measures in `levyProkhorovEDist`
implies weak convergence of integrals against every continuous function `g : C(Z, ℝ)`. -/
theorem tendsto_integral_of_tendsto_levyProkhorovEDist {Z : Type*}
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (νn : ℕ → Measure Z) [∀ n, IsFiniteMeasure (νn n)]
    (ν : Measure Z) [IsFiniteMeasure ν]
    (hlp : Tendsto (fun n ↦ levyProkhorovEDist (νn n) ν) atTop (𝓝 0))
    (g : C(Z, ℝ)) :
    Tendsto (fun n ↦ ∫ z, g z ∂(νn n)) atTop (𝓝 (∫ z, g z ∂ν)) := by
  let gb : BoundedContinuousFunction Z ℝ := BoundedContinuousFunction.mkOfCompact g
  let C : ℝ := ‖gb‖
  let h : BoundedContinuousFunction Z ℝ := gb + BoundedContinuousFunction.const Z C
  have h_nn : ∀ z, 0 ≤ h z := fun z ↦ by
    change 0 ≤ g z + C
    have hle : |g z| ≤ C := by
      simpa [Real.norm_eq_abs, gb, C] using BoundedContinuousFunction.norm_coe_le_norm gb z
    linarith [neg_abs_le (g z)]
  have hmass : Tendsto (fun n ↦ (νn n).real Set.univ) atTop (𝓝 (ν.real Set.univ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hlp.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε))))
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := measureReal_univ_le_add_of_levyProkhorovEDist_lt (half_pos hε) (hN n hn)
    have h2 := measureReal_univ_le_add_of_levyProkhorovEDist_lt (ν₁ := ν) (ν₂ := νn n)
      (half_pos hε) (by rw [levyProkhorovEDist_comm]; exact hN n hn)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hh_lim : Tendsto (fun n ↦ ∫ z, h z ∂(νn n)) atTop (𝓝 (∫ z, h z ∂ν)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set M := ν.real Set.univ + 1
    have hM_pos : 0 < M := by positivity
    set η := ε / (3 * M)
    have hη : 0 < η := div_pos hε (by positivity)
    have huc_h : UniformContinuous h := CompactSpace.uniformContinuous_of_continuous h.continuous
    obtain ⟨r, hr, huc⟩ := Metric.uniformContinuous_iff.mp huc_h η hη
    set δ := min (r / 2) (min 1 (ε / (3 * (‖h‖ + 1))))
    have hδ : 0 < δ := lt_min (half_pos hr) (lt_min zero_lt_one (div_pos hε (by positivity)))
    have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hδh : δ * ‖h‖ ≤ ε / 3 := by
      have h1 : δ ≤ ε / (3 * (‖h‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : δ * ‖h‖ ≤ (ε / (3 * (‖h‖ + 1))) * (‖h‖ + 1) :=
        mul_le_mul h1 (by linarith) (norm_nonneg h) (by positivity)
      have h3 : (ε / (3 * (‖h‖ + 1))) * (‖h‖ + 1) = ε / 3 := by
        field_simp [show (‖h‖ + 1 : ℝ) ≠ 0 by positivity]
      linarith
    have hηM : η * M = ε / 3 := by
      dsimp only [η]
      field_simp [ne_of_gt hM_pos]
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hlp.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ)))
    refine ⟨N, fun n hn ↦ ?_⟩
    have huc' : ∀ z₁ z₂ : Z, dist z₁ z₂ < r → |h z₁ - h z₂| ≤ η := fun z₁ z₂ hlt ↦ by
      simpa [Real.dist_eq] using (huc hlt).le
    have hle1 := integral_le_of_levyProkhorovEDist_lt_compact h h_nn hη hδ hδr huc' (hN n hn)
    have hle2 := integral_le_of_levyProkhorovEDist_lt_compact (ν₁ := ν) (ν₂ := νn n)
      h h_nn hη hδ hδr huc' (by rw [levyProkhorovEDist_comm]; exact hN n hn)
    have hmass_n : (νn n).real Set.univ ≤ M :=
      (measureReal_univ_le_add_of_levyProkhorovEDist_lt hδ (hN n hn)).trans (by linarith)
    have hη_n : η * (νn n).real Set.univ ≤ ε / 3 :=
      (mul_le_mul_of_nonneg_left hmass_n hη.le).trans_eq hηM
    have hη_0 : η * ν.real Set.univ ≤ ε / 3 :=
      (mul_le_mul_of_nonneg_left (by linarith : ν.real Set.univ ≤ M) hη.le).trans_eq hηM
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hrewrite : ∀ (ρ : Measure Z) [IsFiniteMeasure ρ],
      ∫ z, g z ∂ρ = (∫ z, h z ∂ρ) - C * ρ.real Set.univ := fun ρ _ ↦ by
    have hadd : ∫ z, h z ∂ρ = (∫ z, g z ∂ρ) + C * ρ.real Set.univ := by
      calc ∫ z, h z ∂ρ
          = ∫ z, (g z + C) ∂ρ := rfl
        _ = (∫ z, g z ∂ρ) + ∫ _ : Z, C ∂ρ :=
            integral_add (gb.integrable ρ) (integrable_const C)
        _ = (∫ z, g z ∂ρ) + C * ρ.real Set.univ := by
            rw [integral_const, smul_eq_mul, mul_comm]
    linarith
  simp_rw [hrewrite]
  exact hh_lim.sub (hmass.const_mul C)

/-! ### Glued Ambient Metric Construction -/

section GlueMetric

universe u₁ u₂

private inductive GlueCarrier (Kn : ℕ → Type u₁) (K : Type u₂) : Type (max u₁ u₂)
  | inl (y : K) : GlueCarrier Kn K
  | inr (n : ℕ) (x : Kn n) : GlueCarrier Kn K

private def glueOffset (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private lemma glueOffset_pos (n : ℕ) : 0 < glueOffset n := by
  unfold glueOffset; positivity

private def glueCross {Kn : ℕ → Type u₁} {K : Type u₂}
    (ψn : ∀ n : ℕ, Kn n → GromovHausdorff.UniversalAmbientSpace)
    (φn : ℕ → K → GromovHausdorff.UniversalAmbientSpace)
    (n : ℕ) (x : Kn n) (y : K) : ℝ :=
  dist (ψn n x) (φn n y) + glueOffset n

private lemma glueCross_pos {Kn : ℕ → Type u₁} {K : Type u₂}
    (ψn : ∀ n : ℕ, Kn n → GromovHausdorff.UniversalAmbientSpace)
    (φn : ℕ → K → GromovHausdorff.UniversalAmbientSpace) (n : ℕ) (x : Kn n) (y : K) :
    0 < glueCross ψn φn n x y :=
  add_pos_of_nonneg_of_pos dist_nonneg (glueOffset_pos n)

private def glueInfCross {Kn : ℕ → Type u₁} {K : Type u₂}
    (ψn : ∀ n : ℕ, Kn n → GromovHausdorff.UniversalAmbientSpace)
    (φn : ℕ → K → GromovHausdorff.UniversalAmbientSpace)
    (n m : ℕ) (x₁ : Kn n) (x₂ : Kn m) : ℝ :=
  ⨅ y : K, (glueCross ψn φn n x₁ y + glueCross ψn φn m x₂ y)

private lemma glueInfCross_bddBelow {Kn : ℕ → Type u₁} {K : Type u₂}
    (ψn : ∀ n : ℕ, Kn n → GromovHausdorff.UniversalAmbientSpace)
    (φn : ℕ → K → GromovHausdorff.UniversalAmbientSpace) (n m : ℕ) (x₁ : Kn n) (x₂ : Kn m) :
    BddBelow (range fun y : K ↦ glueCross ψn φn n x₁ y + glueCross ψn φn m x₂ y) :=
  ⟨0, by
    rintro _ ⟨y, rfl⟩
    exact add_nonneg (glueCross_pos ψn φn n x₁ y).le (glueCross_pos ψn φn m x₂ y).le⟩

private def glueDist {Kn : ℕ → Type u₁} [∀ n, MetricSpace (Kn n)]
    {K : Type u₂} [MetricSpace K]
    (ψn : ∀ n : ℕ, Kn n → GromovHausdorff.UniversalAmbientSpace)
    (φn : ℕ → K → GromovHausdorff.UniversalAmbientSpace) :
    GlueCarrier Kn K → GlueCarrier Kn K → ℝ
  | GlueCarrier.inl y₁, GlueCarrier.inl y₂ => dist y₁ y₂
  | GlueCarrier.inl y, GlueCarrier.inr n x => glueCross ψn φn n x y
  | GlueCarrier.inr n x, GlueCarrier.inl y => glueCross ψn φn n x y
  | GlueCarrier.inr n x₁, GlueCarrier.inr m x₂ =>
      if h : n = m then dist (h ▸ x₁) x₂ else glueInfCross ψn φn n m x₁ x₂

private lemma glueDist_self {Kn : ℕ → Type u₁} [∀ n, MetricSpace (Kn n)]
    {K : Type u₂} [MetricSpace K]
    (ψn : ∀ n : ℕ, Kn n → GromovHausdorff.UniversalAmbientSpace)
    (φn : ℕ → K → GromovHausdorff.UniversalAmbientSpace) (z : GlueCarrier Kn K) :
    glueDist ψn φn z z = 0 := by
  cases z with
  | inl y => exact dist_self y
  | inr n x => simp [glueDist]

private lemma glueDist_comm {Kn : ℕ → Type u₁} [∀ n, MetricSpace (Kn n)]
    {K : Type u₂} [MetricSpace K]
    (ψn : ∀ n : ℕ, Kn n → GromovHausdorff.UniversalAmbientSpace)
    (φn : ℕ → K → GromovHausdorff.UniversalAmbientSpace) (z₁ z₂ : GlueCarrier Kn K) :
    glueDist ψn φn z₁ z₂ = glueDist ψn φn z₂ z₁ := by
  cases z₁ with
  | inl y₁ =>
    cases z₂ with
    | inl y₂ => exact dist_comm y₁ y₂
    | inr _ _ => rfl
  | inr n x₁ =>
    cases z₂ with
    | inl _ => rfl
    | inr m x₂ =>
      by_cases h : n = m
      · subst h; simp [glueDist, dist_comm]
      · have h' : m ≠ n := Ne.symm h
        simp only [glueDist, h, h', ↓reduceDIte, glueInfCross]
        exact iInf_congr fun y ↦ add_comm _ _

private lemma glueDist_eq_zero_imp {Kn : ℕ → Type u₁} [∀ n, MetricSpace (Kn n)]
    {K : Type u₂} [MetricSpace K] [Nonempty K]
    (ψn : ∀ n : ℕ, Kn n → GromovHausdorff.UniversalAmbientSpace)
    (φn : ℕ → K → GromovHausdorff.UniversalAmbientSpace) {z₁ z₂ : GlueCarrier Kn K}
    (h0 : glueDist ψn φn z₁ z₂ = 0) : z₁ = z₂ := by
  cases z₁ with
  | inl y₁ =>
    cases z₂ with
    | inl y₂ => exact congrArg GlueCarrier.inl (dist_eq_zero.mp h0)
    | inr n x => exact absurd h0 (glueCross_pos ψn φn n x y₁).ne'
  | inr n x₁ =>
    cases z₂ with
    | inl y₂ => exact absurd h0 (glueCross_pos ψn φn n x₁ y₂).ne'
    | inr m x₂ =>
      by_cases h : n = m
      · subst h
        simp only [glueDist, ↓reduceDIte] at h0
        exact congrArg (GlueCarrier.inr n) (dist_eq_zero.mp h0)
      · simp only [glueDist, h, ↓reduceDIte, glueInfCross] at h0
        have hpos : glueOffset n + glueOffset m ≤
            ⨅ y : K, (glueCross ψn φn n x₁ y + glueCross ψn φn m x₂ y) :=
          le_ciInf fun y ↦ add_le_add (le_add_of_nonneg_left dist_nonneg)
            (le_add_of_nonneg_left dist_nonneg)
        linarith [glueOffset_pos n, glueOffset_pos m]

private lemma glueCross_tri1 {Kn : ℕ → Type u₁} {K : Type u₂} [MetricSpace K]
    (ψn : ∀ n : ℕ, Kn n → GromovHausdorff.UniversalAmbientSpace)
    {φn : ℕ → K → GromovHausdorff.UniversalAmbientSpace} (hφ : ∀ n, Isometry (φn n))
    (n : ℕ) (x : Kn n) (y₁ y₂ : K) :
    dist y₁ y₂ ≤ glueCross ψn φn n x y₁ + glueCross ψn φn n x y₂ := by
  have h1 : dist y₁ y₂ = dist (φn n y₁) (φn n y₂) := ((hφ n).dist_eq y₁ y₂).symm
  have h2 := dist_triangle_left (φn n y₁) (φn n y₂) (ψn n x)
  dsimp only [glueCross]
  linarith [glueOffset_pos n]

private lemma glueCross_tri2 {Kn : ℕ → Type u₁} {K : Type u₂} [MetricSpace K]
    (ψn : ∀ n : ℕ, Kn n → GromovHausdorff.UniversalAmbientSpace)
    {φn : ℕ → K → GromovHausdorff.UniversalAmbientSpace} (hφ : ∀ n, Isometry (φn n))
    (n : ℕ) (x : Kn n) (y₁ y₂ : K) :
    glueCross ψn φn n x y₂ ≤ glueCross ψn φn n x y₁ + dist y₁ y₂ := by
  have h1 : dist (φn n y₁) (φn n y₂) = dist y₁ y₂ := (hφ n).dist_eq y₁ y₂
  have h2 := dist_triangle (ψn n x) (φn n y₁) (φn n y₂)
  dsimp only [glueCross]
  linarith

private lemma glueCross_tri3 {Kn : ℕ → Type u₁} [∀ n, MetricSpace (Kn n)] {K : Type u₂}
    {ψn : ∀ n : ℕ, Kn n → GromovHausdorff.UniversalAmbientSpace}
    (φn : ℕ → K → GromovHausdorff.UniversalAmbientSpace) (hψ : ∀ n, Isometry (ψn n))
    (n : ℕ) (x₁ x₂ : Kn n) (y : K) :
    glueCross ψn φn n x₂ y ≤ dist x₁ x₂ + glueCross ψn φn n x₁ y := by
  have h1 : dist (ψn n x₂) (ψn n x₁) = dist x₁ x₂ := by
    rw [dist_comm, (hψ n).dist_eq x₁ x₂]
  have h2 := dist_triangle (ψn n x₂) (ψn n x₁) (φn n y)
  dsimp only [glueCross]
  linarith

private lemma glueDist_inr_le_infCross {Kn : ℕ → Type u₁} [∀ n, MetricSpace (Kn n)]
    {K : Type u₂} [MetricSpace K] [Nonempty K]
    {ψn : ∀ n : ℕ, Kn n → GromovHausdorff.UniversalAmbientSpace}
    (φn : ℕ → K → GromovHausdorff.UniversalAmbientSpace) (hψ : ∀ n, Isometry (ψn n))
    (n m : ℕ) (x₁ : Kn n) (x₂ : Kn m) :
    glueDist ψn φn (GlueCarrier.inr n x₁) (GlueCarrier.inr m x₂) ≤
      glueInfCross ψn φn n m x₁ x₂ := by
  by_cases h : n = m
  · subst h
    simp only [glueDist, ↓reduceDIte, glueInfCross]
    refine le_ciInf fun y ↦ ?_
    have h1 : dist x₁ x₂ = dist (ψn n x₁) (ψn n x₂) := ((hψ n).dist_eq x₁ x₂).symm
    have h2 := dist_triangle_right (ψn n x₁) (ψn n x₂) (φn n y)
    dsimp only [glueCross]
    linarith [glueOffset_pos n]
  · simp [glueDist, h]

private lemma glueDist_triangle {Kn : ℕ → Type u₁} [∀ n, MetricSpace (Kn n)]
    {K : Type u₂} [MetricSpace K] [Nonempty K]
    {ψn : ∀ n : ℕ, Kn n → GromovHausdorff.UniversalAmbientSpace}
    {φn : ℕ → K → GromovHausdorff.UniversalAmbientSpace}
    (hψ : ∀ n, Isometry (ψn n)) (hφ : ∀ n, Isometry (φn n))
    (z₁ z₂ z₃ : GlueCarrier Kn K) :
    glueDist ψn φn z₁ z₃ ≤ glueDist ψn φn z₁ z₂ + glueDist ψn φn z₂ z₃ := by
  cases z₁ with
  | inl y₁ =>
    cases z₂ with
    | inl y₂ =>
      cases z₃ with
      | inl y₃ => exact dist_triangle y₁ y₂ y₃
      | inr n x =>
        have htri := glueCross_tri2 ψn hφ n x y₂ y₁
        rw [dist_comm y₂ y₁] at htri
        simpa [glueDist, add_comm] using htri
    | inr n x =>
      cases z₃ with
      | inl y₃ => exact glueCross_tri1 ψn hφ n x y₁ y₃
      | inr m x₂ =>
        by_cases h : n = m
        · subst h
          simpa [glueDist, add_comm] using glueCross_tri3 φn hψ n x x₂ y₁
        · simp only [glueDist, h, ↓reduceDIte, glueInfCross]
          have hle : glueCross ψn φn m x₂ y₁ - glueCross ψn φn n x y₁ ≤
              ⨅ z : K, (glueCross ψn φn n x z + glueCross ψn φn m x₂ z) :=
            le_ciInf fun z ↦ by
              have ht2 := glueCross_tri2 ψn hφ m x₂ z y₁
              have ht1 := glueCross_tri1 ψn hφ n x z y₁
              linarith
          linarith
  | inr n x₁ =>
    cases z₂ with
    | inl y₂ =>
      cases z₃ with
      | inl y₃ => exact glueCross_tri2 ψn hφ n x₁ y₂ y₃
      | inr m x₃ =>
        exact (glueDist_inr_le_infCross φn hψ n m x₁ x₃).trans
          (ciInf_le (glueInfCross_bddBelow ψn φn n m x₁ x₃) y₂)
    | inr k x₂ =>
      cases z₃ with
      | inl y₃ =>
        by_cases h : n = k
        · subst h
          have htri := glueCross_tri3 φn hψ n x₂ x₁ y₃
          rw [dist_comm x₂ x₁] at htri
          simpa [glueDist] using htri
        · simp only [glueDist, h, ↓reduceDIte, glueInfCross]
          have hle : glueCross ψn φn n x₁ y₃ - glueCross ψn φn k x₂ y₃ ≤
              ⨅ z : K, (glueCross ψn φn n x₁ z + glueCross ψn φn k x₂ z) :=
            le_ciInf fun z ↦ by
              have ht2 := glueCross_tri2 ψn hφ n x₁ z y₃
              have ht1 := glueCross_tri1 ψn hφ k x₂ z y₃
              linarith
          linarith
      | inr m x₃ =>
        by_cases hnk : n = k
        · subst hnk
          by_cases hnm : n = m
          · subst hnm; simp only [glueDist, ↓reduceDIte]; exact dist_triangle x₁ x₂ x₃
          · simp only [glueDist, hnm, ↓reduceDIte]
            have hle : glueInfCross ψn φn n m x₁ x₃ - dist x₁ x₂ ≤
                glueInfCross ψn φn n m x₂ x₃ :=
              le_ciInf fun y ↦ by
                have hci : glueInfCross ψn φn n m x₁ x₃ ≤
                    glueCross ψn φn n x₁ y + glueCross ψn φn m x₃ y :=
                  ciInf_le (glueInfCross_bddBelow ψn φn n m x₁ x₃) y
                have ht3 := glueCross_tri3 φn hψ n x₂ x₁ y
                rw [dist_comm x₂ x₁] at ht3
                linarith
            linarith
        · by_cases hkm : k = m
          · subst hkm
            simp only [glueDist, hnk, ↓reduceDIte]
            have hle : glueInfCross ψn φn n k x₁ x₃ - dist x₂ x₃ ≤
                glueInfCross ψn φn n k x₁ x₂ :=
              le_ciInf fun y ↦ by
                have hci : glueInfCross ψn φn n k x₁ x₃ ≤
                    glueCross ψn φn n x₁ y + glueCross ψn φn k x₃ y :=
                  ciInf_le (glueInfCross_bddBelow ψn φn n k x₁ x₃) y
                have ht3 := glueCross_tri3 φn hψ k x₂ x₃ y
                linarith
            linarith
          · refine (glueDist_inr_le_infCross φn hψ n m x₁ x₃).trans ?_
            simp only [glueDist, hnk, hkm, ↓reduceDIte]
            have hle1 : glueInfCross ψn φn n m x₁ x₃ - glueInfCross ψn φn k m x₂ x₃ ≤
                glueInfCross ψn φn n k x₁ x₂ :=
              le_ciInf fun y₁ ↦ by
                have hle2 : glueInfCross ψn φn n m x₁ x₃ -
                    (glueCross ψn φn n x₁ y₁ + glueCross ψn φn k x₂ y₁) ≤
                    glueInfCross ψn φn k m x₂ x₃ :=
                  le_ciInf fun y₂ ↦ by
                    have hci : glueInfCross ψn φn n m x₁ x₃ ≤
                        glueCross ψn φn n x₁ y₁ + glueCross ψn φn m x₃ y₁ :=
                      ciInf_le (glueInfCross_bddBelow ψn φn n m x₁ x₃) y₁
                    have ht2 := glueCross_tri2 ψn hφ m x₃ y₂ y₁
                    have ht1 := glueCross_tri1 ψn hφ k x₂ y₂ y₁
                    linarith
                linarith
            linarith

@[instance_reducible]
private def glueMetricSpace {Kn : ℕ → Type u₁} [∀ n, MetricSpace (Kn n)]
    {K : Type u₂} [MetricSpace K] [Nonempty K]
    {ψn : ∀ n : ℕ, Kn n → GromovHausdorff.UniversalAmbientSpace}
    {φn : ℕ → K → GromovHausdorff.UniversalAmbientSpace}
    (hψ : ∀ n, Isometry (ψn n)) (hφ : ∀ n, Isometry (φn n)) :
    MetricSpace (GlueCarrier Kn K) :=
  { dist := glueDist ψn φn
    dist_self := glueDist_self ψn φn
    dist_comm := glueDist_comm ψn φn
    dist_triangle := glueDist_triangle hψ hφ
    eq_of_dist_eq_zero := glueDist_eq_zero_imp ψn φn }

end GlueMetric

section AmbientGlueConstruction

universe u₁ u₂ u₃

private lemma glue_levyProkhorovEDist_le
    {Kn : ℕ → Type u₁} [∀ n, MetricSpace (Kn n)] [∀ n, CompactSpace (Kn n)]
    [∀ n, MeasurableSpace (Kn n)] [∀ n, BorelSpace (Kn n)]
    {K : Type u₂} [MetricSpace K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace K] [BorelSpace K]
    {ψn : ∀ n : ℕ, Kn n → GromovHausdorff.UniversalAmbientSpace}
    {φn : ℕ → K → GromovHausdorff.UniversalAmbientSpace}
    (hψ : ∀ n, Isometry (ψn n)) (hφ : ∀ n, Isometry (φn n))
    (μn : ∀ n, Measure (Kn n)) [∀ n, IsFiniteMeasure (μn n)]
    (μ : Measure K) [IsFiniteMeasure μ]
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hlp : levyProkhorovDist ((μn n).map (ψn n)) (μ.map (φn n)) < δ) :
    let _ : MetricSpace (GlueCarrier Kn K) := glueMetricSpace hψ hφ
    let _ : MeasurableSpace (GlueCarrier Kn K) := borel (GlueCarrier Kn K)
    levyProkhorovEDist ((μn n).map (GlueCarrier.inr n)) (μ.map GlueCarrier.inl) ≤
      ENNReal.ofReal (δ + glueOffset n) := by
  let _ : MetricSpace (GlueCarrier Kn K) := glueMetricSpace hψ hφ
  let _ : MeasurableSpace (GlueCarrier Kn K) := borel (GlueCarrier Kn K)
  have _ : BorelSpace (GlueCarrier Kn K) := ⟨rfl⟩
  let ιn : Kn n → GlueCarrier Kn K := GlueCarrier.inr n
  let ι : K → GlueCarrier Kn K := GlueCarrier.inl
  have hιn : Isometry ιn := Isometry.of_dist_eq fun x₁ x₂ ↦ by
    change glueDist ψn φn (GlueCarrier.inr n x₁) (GlueCarrier.inr n x₂) = dist x₁ x₂
    simp [glueDist]
  have hι : Isometry ι := Isometry.of_dist_eq fun _ _ ↦ rfl
  have hlpE : levyProkhorovEDist ((μn n).map (ψn n)) (μ.map (φn n)) < ENNReal.ofReal δ := by
    have _ : IsFiniteMeasure ((μn n).map (ψn n)) := Measure.isFiniteMeasure_map (μn n) (ψn n)
    have _ : IsFiniteMeasure (μ.map (φn n)) := Measure.isFiniteMeasure_map μ (φn n)
    have hfin := (levyProkhorovEDist_lt_top ((μn n).map (ψn n)) (μ.map (φn n))).ne
    rwa [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff hδ]
  refine levyProkhorovEDist_le_of_forall _ _ _ fun ε B hε hε_top hBm ↦ ?_
  have hε_real : δ + glueOffset n < ε.toReal := by
    have h1 := ENNReal.toReal_strict_mono hε_top.ne hε
    rwa [ENNReal.toReal_ofReal (add_nonneg hδ.le (glueOffset_pos n).le)] at h1
  set ε₁ : ℝ := ε.toReal - glueOffset n
  have hε₁_gt : δ < ε₁ := by dsimp only [ε₁]; linarith
  have hε₁_pos : 0 < ε₁ := hδ.trans hε₁_gt
  have hlp₁ : levyProkhorovEDist ((μn n).map (ψn n)) (μ.map (φn n)) < ENNReal.ofReal ε₁ :=
    hlpE.trans ((ENNReal.ofReal_lt_ofReal_iff hε₁_pos).mpr hε₁_gt)
  have hε₁_le_ε : ENNReal.ofReal ε₁ ≤ ε := by
    rw [← ENNReal.ofReal_toReal hε_top.ne]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [ε₁]; linarith [glueOffset_pos n])
  have hme_ψ : MeasurableEmbedding (ψn n) := (hψ n).isClosedEmbedding.measurableEmbedding
  have hme_φ : MeasurableEmbedding (φn n) := (hφ n).isClosedEmbedding.measurableEmbedding
  refine ⟨?_, ?_⟩
  · let S : Set (Kn n) := ιn ⁻¹' B
    have hSm : MeasurableSet S := hBm.preimage hιn.continuous.measurable
    have hAWm : MeasurableSet (ψn n '' S) := hme_ψ.measurableSet_image.mpr hSm
    have hleft := left_measure_le_of_levyProkhorovEDist_lt hlp₁ hAWm
    rw [Measure.map_apply (hψ n).continuous.measurable hAWm,
      preimage_image_eq S (hψ n).injective,
      Measure.map_apply (hφ n).continuous.measurable isOpen_thickening.measurableSet,
      ENNReal.toReal_ofReal hε₁_pos.le] at hleft
    have hsub : φn n ⁻¹' thickening ε₁ (ψn n '' S) ⊆ ι ⁻¹' thickening ε.toReal B := by
      intro y hy
      rw [mem_preimage, mem_thickening_iff] at hy ⊢
      obtain ⟨_, ⟨x, hxS, rfl⟩, hdist⟩ := hy
      refine ⟨ιn x, hxS, ?_⟩
      change glueCross ψn φn n x y < ε.toReal
      dsimp only [glueCross]
      rw [dist_comm] at hdist
      dsimp only [ε₁] at hdist
      linarith
    rw [Measure.map_apply hιn.continuous.measurable hBm,
      Measure.map_apply hι.continuous.measurable isOpen_thickening.measurableSet]
    exact hleft.trans (add_le_add (measure_mono hsub) hε₁_le_ε)
  · let T : Set K := ι ⁻¹' B
    have hTm : MeasurableSet T := hBm.preimage hι.continuous.measurable
    have hBWm : MeasurableSet (φn n '' T) := hme_φ.measurableSet_image.mpr hTm
    have hright := right_measure_le_of_levyProkhorovEDist_lt hlp₁ hBWm
    rw [Measure.map_apply (hφ n).continuous.measurable hBWm,
      preimage_image_eq T (hφ n).injective,
      Measure.map_apply (hψ n).continuous.measurable isOpen_thickening.measurableSet,
      ENNReal.toReal_ofReal hε₁_pos.le] at hright
    have hsub : ψn n ⁻¹' thickening ε₁ (φn n '' T) ⊆ ιn ⁻¹' thickening ε.toReal B := by
      intro x hx
      rw [mem_preimage, mem_thickening_iff] at hx ⊢
      obtain ⟨_, ⟨y, hyT, rfl⟩, hdist⟩ := hx
      refine ⟨ι y, hyT, ?_⟩
      change glueCross ψn φn n x y < ε.toReal
      dsimp only [glueCross]
      dsimp only [ε₁] at hdist
      linarith
    rw [Measure.map_apply hι.continuous.measurable hBm,
      Measure.map_apply hιn.continuous.measurable isOpen_thickening.measurableSet]
    exact hright.trans (add_le_add (measure_mono hsub) hε₁_le_ε)

private lemma glue_compactSpace
    {Kn : ℕ → Type u₁} [∀ n, MetricSpace (Kn n)] [∀ n, CompactSpace (Kn n)]
    {K : Type u₂} [MetricSpace K] [CompactSpace K] [Nonempty K]
    {ψn : ∀ n : ℕ, Kn n → GromovHausdorff.UniversalAmbientSpace}
    {φn : ℕ → K → GromovHausdorff.UniversalAmbientSpace}
    (hψ : ∀ n, Isometry (ψn n)) (hφ : ∀ n, Isometry (φn n))
    {δ : ℕ → ℝ} (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hnear : ∀ n (x : Kn n), ∃ y : K, dist (ψn n x) (φn n y) < δ n) :
    let _ : MetricSpace (GlueCarrier Kn K) := glueMetricSpace hψ hφ
    CompactSpace (GlueCarrier Kn K) := by
  let _ : MetricSpace (GlueCarrier Kn K) := glueMetricSpace hψ hφ
  let ιn : ∀ n, Kn n → GlueCarrier Kn K := GlueCarrier.inr
  let ι : K → GlueCarrier Kn K := GlueCarrier.inl
  have hιn : ∀ n, Isometry (ιn n) := fun n ↦
    Isometry.of_dist_eq fun x₁ x₂ ↦ by
      change glueDist ψn φn (GlueCarrier.inr n x₁) (GlueCarrier.inr n x₂) = dist x₁ x₂
      simp [glueDist]
  have hι : Isometry ι := Isometry.of_dist_eq fun _ _ ↦ rfl
  refine ⟨IsSeqCompact.isCompact fun z _ ↦ ?_⟩
  by_cases hL : ∃ᶠ k in atTop, ∃ y : K, z k = GlueCarrier.inl y
  · obtain ⟨φ, hφ_mono, hφ_inl⟩ := extraction_of_frequently_atTop hL
    choose y hy using hφ_inl
    obtain ⟨y₀, _, ψ, hψ_mono, hψ_lim⟩ := isCompact_univ.isSeqCompact (fun k ↦ mem_univ (y k))
    refine ⟨ι y₀, mem_univ _, φ ∘ ψ, hφ_mono.comp hψ_mono, ?_⟩
    have heq : z ∘ (φ ∘ ψ) = ι ∘ (y ∘ ψ) := funext fun k ↦ hy (ψ k)
    rw [heq]
    exact (hι.continuous.tendsto y₀).comp hψ_lim
  · rw [not_frequently] at hL
    by_cases hM : ∃ m : ℕ, ∃ᶠ k in atTop, ∃ x : Kn m, z k = GlueCarrier.inr m x
    · obtain ⟨m, hm⟩ := hM
      obtain ⟨φ, hφ_mono, hφ_m⟩ := extraction_of_frequently_atTop hm
      choose x hx using hφ_m
      obtain ⟨x₀, _, ψ, hψ_mono, hψ_lim⟩ := isCompact_univ.isSeqCompact (fun k ↦ mem_univ (x k))
      refine ⟨ιn m x₀, mem_univ _, φ ∘ ψ, hφ_mono.comp hψ_mono, ?_⟩
      have heq : z ∘ (φ ∘ ψ) = ιn m ∘ (x ∘ ψ) := funext fun k ↦ hx (ψ k)
      rw [heq]
      exact ((hιn m).continuous.tendsto x₀).comp hψ_lim
    · push Not at hM
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hL
      have hinr : ∀ k, K₀ ≤ k → ∃ p : Σ n : ℕ, Kn n, z k = GlueCarrier.inr p.1 p.2 := fun k hk ↦ by
        cases hzk : z k with
        | inl y => exact ((hK₀ k hk) ⟨y, hzk⟩).elim
        | inr n x => exact ⟨⟨n, x⟩, rfl⟩
      let idx : ℕ → ℕ := fun k ↦ if hk : K₀ ≤ k then (hinr k hk).choose.1 else 0
      have hidx_tendsto : Tendsto idx atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro M
        have hfin : ∀ᶠ k in atTop,
            ∀ m ∈ Finset.range M, ¬ ∃ x : Kn m, z k = GlueCarrier.inr m x := by
          rw [eventually_all_finset]
          intro m _
          exact (hM m).mono fun k hk ⟨x, hx⟩ ↦ hk x hx
        obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hfin
        refine ⟨max K₀ K₁, fun k hk ↦ ?_⟩
        have hk0 : K₀ ≤ k := le_of_max_le_left hk
        have hk1 : K₁ ≤ k := le_of_max_le_right hk
        dsimp only [idx]
        simp only [hk0, ↓reduceDIte]
        by_contra hlt
        push Not at hlt
        exact hK₁ k hk1 (hinr k hk0).choose.1 (Finset.mem_range.mpr hlt)
          ⟨(hinr k hk0).choose.2, (hinr k hk0).choose_spec⟩
      let shadow : ℕ → K := fun k ↦
        if hk : K₀ ≤ k then (hnear (hinr k hk).choose.1 (hinr k hk).choose.2).choose
        else Classical.arbitrary K
      obtain ⟨y₀, _, ψ, hψ_mono, hψ_lim⟩ :=
        isCompact_univ.isSeqCompact (fun k ↦ mem_univ (shadow k))
      refine ⟨ι y₀, mem_univ _, ψ, hψ_mono, ?_⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hδ_off : Tendsto (fun n ↦ δ n + glueOffset n) atTop (𝓝 0) := by
        simpa [glueOffset] using hδ_lim.add tendsto_one_div_add_atTop_nhds_zero_nat
      have hcomp : Tendsto (fun k ↦ δ (idx (ψ k)) + glueOffset (idx (ψ k))) atTop (𝓝 0) :=
        hδ_off.comp (hidx_tendsto.comp hψ_mono.tendsto_atTop)
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hcomp (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hψ_lim (ε / 2) (half_pos hε)
      refine ⟨max K₀ (max N₁ N₂), fun k hk ↦ ?_⟩
      have hk0 : K₀ ≤ ψ k := (le_of_max_le_left hk).trans (hψ_mono.id_le k)
      have hk1 : N₁ ≤ k := le_of_max_le_left (le_of_max_le_right hk)
      have hk2 : N₂ ≤ k := le_of_max_le_right (le_of_max_le_right hk)
      have hz_eq : z (ψ k) = GlueCarrier.inr (hinr (ψ k) hk0).choose.1 (hinr (ψ k) hk0).choose.2 :=
        (hinr (ψ k) hk0).choose_spec
      have hsh_eq : shadow (ψ k) =
          (hnear (hinr (ψ k) hk0).choose.1 (hinr (ψ k) hk0).choose.2).choose := by
        simp only [shadow, hk0, ↓reduceDIte]
      have hd1 : dist (z (ψ k)) (ι (shadow (ψ k))) < δ (idx (ψ k)) + glueOffset (idx (ψ k)) := by
        rw [hz_eq, hsh_eq]
        dsimp only [idx]
        simp only [hk0, ↓reduceDIte]
        change glueCross ψn φn (hinr (ψ k) hk0).choose.1 (hinr (ψ k) hk0).choose.2
          (hnear (hinr (ψ k) hk0).choose.1 (hinr (ψ k) hk0).choose.2).choose < _
        dsimp only [glueCross]
        linarith [(hnear (hinr (ψ k) hk0).choose.1 (hinr (ψ k) hk0).choose.2).choose_spec]
      have hd1' : δ (idx (ψ k)) + glueOffset (idx (ψ k)) < ε / 2 := by
        have := hN₁ k hk1
        rw [Real.dist_eq, sub_zero] at this
        exact (le_abs_self _).trans_lt this
      have hd2 : dist (ι (shadow (ψ k))) (ι y₀) < ε / 2 := by
        rw [hι.dist_eq]; exact hN₂ k hk2
      exact (dist_triangle (z (ψ k)) (ι (shadow (ψ k))) (ι y₀)).trans_lt (by linarith)

/-- Existence of a common compact ambient metric Borel space realizing `rghpfDist` convergence:
if `(Kn n, μn n, fn n, ρn n)` converges in `GromovHausdorff.rghpfDist` to `(K, μ, f, ρ)`, then
there exist a compact metric Borel space `Z` in `Type (max u₁ u₂)`, isometric embeddings
`ιn n : Kn n → Z` and `ι : K → Z`, and a continuous map `F : Z → Y` extending all `fn n` and `f`,
such that roots converge (`ιn n (ρn n) → ι ρ`), the embedded spaces satisfy two-sided Hausdorff
proximity, and pushforward measures converge weakly on `C(Z, ℝ)`. -/
theorem exists_compact_ambientGlue_of_rghpf
    {Kn : ℕ → Type u₁} [∀ n, MetricSpace (Kn n)] [∀ n, CompactSpace (Kn n)]
    [∀ n, Nonempty (Kn n)] [∀ n, MeasurableSpace (Kn n)] [∀ n, BorelSpace (Kn n)]
    {K : Type u₂} [MetricSpace K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace K] [BorelSpace K]
    {Y : Type u₃} [MetricSpace Y]
    (μn : ∀ n, Measure (Kn n)) [∀ n, IsFiniteMeasure (μn n)]
    (μ : Measure K) [IsFiniteMeasure μ]
    {fn : ∀ n, Kn n → Y} (hfn : ∀ n, Continuous (fn n))
    {f : K → Y} (hf : Continuous f)
    (ρn : ∀ n, Kn n) (ρ : K)
    (hconv : Tendsto (fun n ↦ GromovHausdorff.rghpfDist (μn n) (fn n) (ρn n) μ f ρ)
      atTop (𝓝 0)) :
    ∃ (Z : Type (max u₁ u₂)) (_ : MetricSpace Z) (_ : CompactSpace Z)
      (_ : MeasurableSpace Z) (_ : BorelSpace Z)
      (ιn : ∀ n, Kn n → Z) (ι : K → Z) (F : Z → Y),
      (∀ n, Isometry (ιn n)) ∧
      Isometry ι ∧
      Continuous F ∧
      (∀ n x, F (ιn n x) = fn n x) ∧
      (∀ y, F (ι y) = f y) ∧
      Tendsto (fun n ↦ ιn n (ρn n)) atTop (𝓝 (ι ρ)) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ x : Kn n, ∃ y : K, dist (ιn n x) (ι y) < ε) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ y : K, ∃ x : Kn n, dist (ιn n x) (ι y) < ε) ∧
      (∀ g : C(Z, ℝ), Tendsto (fun n ↦ ∫ x, g (ιn n x) ∂(μn n)) atTop (𝓝 (∫ y, g (ι y) ∂μ))) := by
  let δ : ℕ → ℝ := fun n ↦
    GromovHausdorff.rghpfDist (μn n) (fn n) (ρn n) μ f ρ + glueOffset n
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦
    add_pos_of_nonneg_of_pos (GromovHausdorff.rghpfDist_nonneg _ _ _ _ _ _) (glueOffset_pos n)
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, glueOffset] using hconv.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hex : ∀ n, ∃ (ψ : Kn n → GromovHausdorff.UniversalAmbientSpace)
      (φ : K → GromovHausdorff.UniversalAmbientSpace),
      Isometry ψ ∧ Isometry φ ∧
        hausdorffDist (range ψ) (range φ) + levyProkhorovDist ((μn n).map ψ) (μ.map φ) +
          GromovHausdorff.ambientFuncDist ψ φ (fn n) f + dist (ψ (ρn n)) (φ ρ) < δ n := by
    intro n
    obtain ⟨ψ₀, hψ₀⟩ := GromovHausdorff.exists_isometry_universalAmbientSpace (Kn n)
    obtain ⟨φ₀, hφ₀⟩ := GromovHausdorff.exists_isometry_universalAmbientSpace K
    have hlt : GromovHausdorff.rghpfDist (μn n) (fn n) (ρn n) μ f ρ < δ n := by
      dsimp only [δ]; linarith [glueOffset_pos n]
    rw [GromovHausdorff.rghpfDist_def] at hlt
    have hne : {r : ℝ | ∃ (ψ₁ : Kn n → GromovHausdorff.UniversalAmbientSpace)
        (ψ₂ : K → GromovHausdorff.UniversalAmbientSpace), Isometry ψ₁ ∧ Isometry ψ₂ ∧
          hausdorffDist (range ψ₁) (range ψ₂) + levyProkhorovDist ((μn n).map ψ₁) (μ.map ψ₂) +
            GromovHausdorff.ambientFuncDist ψ₁ ψ₂ (fn n) f + dist (ψ₁ (ρn n)) (ψ₂ ρ) =
              r}.Nonempty :=
      ⟨_, ψ₀, φ₀, hψ₀, hφ₀, rfl⟩
    obtain ⟨r, ⟨ψ, φ, hψ, hφ, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨ψ, φ, hψ, hφ, hr⟩
  choose ψn φn hψ hφ hsum_lt using hex
  have hlp_lt : ∀ n, levyProkhorovDist ((μn n).map (ψn n)) (μ.map (φn n)) < δ n := fun n ↦ by
    have := hsum_lt n
    have h1 : 0 ≤ hausdorffDist (range (ψn n)) (range (φn n)) := hausdorffDist_nonneg
    have h2 : 0 ≤ GromovHausdorff.ambientFuncDist (ψn n) (φn n) (fn n) f :=
      GromovHausdorff.ambientFuncDist_nonneg _ _ _ _
    have h3 : 0 ≤ dist (ψn n (ρn n)) (φn n ρ) := dist_nonneg
    linarith
  have hamb_lt : ∀ n, GromovHausdorff.ambientFuncDist (ψn n) (φn n) (fn n) f < δ n := fun n ↦ by
    have := hsum_lt n
    have h1 : 0 ≤ hausdorffDist (range (ψn n)) (range (φn n)) := hausdorffDist_nonneg
    have h2 : 0 ≤ levyProkhorovDist ((μn n).map (ψn n)) (μ.map (φn n)) := ENNReal.toReal_nonneg
    have h3 : 0 ≤ dist (ψn n (ρn n)) (φn n ρ) := dist_nonneg
    linarith
  have hroot_lt : ∀ n, dist (ψn n (ρn n)) (φn n ρ) < δ n := fun n ↦ by
    have := hsum_lt n
    have h1 : 0 ≤ hausdorffDist (range (ψn n)) (range (φn n)) := hausdorffDist_nonneg
    have h2 : 0 ≤ levyProkhorovDist ((μn n).map (ψn n)) (μ.map (φn n)) := ENNReal.toReal_nonneg
    have h3 : 0 ≤ GromovHausdorff.ambientFuncDist (ψn n) (φn n) (fn n) f :=
      GromovHausdorff.ambientFuncDist_nonneg _ _ _ _
    linarith
  have happrox : ∀ n, ∃ r < δ n,
      GromovHausdorff.IsAmbientFuncApprox (ψn n) (φn n) (fn n) f r := fun n ↦ by
    obtain ⟨r₀, hr₀⟩ := GromovHausdorff.exists_isAmbientFuncApprox_of_compact
      (hψ n).continuous (hφ n).continuous (hfn n) hf
    have hlt := hamb_lt n
    rw [GromovHausdorff.ambientFuncDist_def] at hlt
    have hne : {r : ℝ | GromovHausdorff.IsAmbientFuncApprox (ψn n) (φn n) (fn n) f r}.Nonempty :=
      ⟨r₀, hr₀⟩
    obtain ⟨r, hr_mem, hr_lt⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨r, hr_lt, hr_mem⟩
  choose rn hrn_lt hrn_app using happrox
  let _ : MetricSpace (GlueCarrier Kn K) := glueMetricSpace hψ hφ
  have _ : CompactSpace (GlueCarrier Kn K) :=
    glue_compactSpace hψ hφ hδ_lim fun n x ↦ by
      obtain ⟨y, hw, _⟩ := (GromovHausdorff.isAmbientFuncApprox_iff.mp (hrn_app n)).2.1 x
      exact ⟨y, hw.trans_lt (hrn_lt n)⟩
  let _ : MeasurableSpace (GlueCarrier Kn K) := borel (GlueCarrier Kn K)
  have _ : BorelSpace (GlueCarrier Kn K) := ⟨rfl⟩
  let ιn : ∀ n, Kn n → GlueCarrier Kn K := GlueCarrier.inr
  let ι : K → GlueCarrier Kn K := GlueCarrier.inl
  let F : GlueCarrier Kn K → Y := fun z ↦ match z with
    | GlueCarrier.inl y => f y
    | GlueCarrier.inr n x => fn n x
  have hιn : ∀ n, Isometry (ιn n) := fun n ↦
    Isometry.of_dist_eq fun x₁ x₂ ↦ by
      change glueDist ψn φn (GlueCarrier.inr n x₁) (GlueCarrier.inr n x₂) = dist x₁ x₂
      simp [glueDist]
  have hι : Isometry ι := Isometry.of_dist_eq fun _ _ ↦ rfl
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro z
    rw [Metric.continuousAt_iff]
    intro ε hε
    cases z with
    | inr n x =>
      obtain ⟨r, hr, hcont_x⟩ := Metric.continuousAt_iff.mp ((hfn n).continuousAt (x := x)) ε hε
      refine ⟨min r (glueOffset n), lt_min hr (glueOffset_pos n), fun z' hz' ↦ ?_⟩
      cases z' with
      | inl y =>
        have hge : glueOffset n ≤ dist (GlueCarrier.inl y : GlueCarrier Kn K)
            (GlueCarrier.inr n x) := le_add_of_nonneg_left dist_nonneg
        linarith [lt_of_lt_of_le hz' (min_le_right r (glueOffset n))]
      | inr m x' =>
        by_cases hmn : m = n
        · subst hmn
          have hlt : dist x' x < r := by
            have h1 : dist (GlueCarrier.inr m x' : GlueCarrier Kn K) (GlueCarrier.inr m x) < r :=
              hz'.trans_le (min_le_left r (glueOffset m))
            change glueDist ψn φn (GlueCarrier.inr m x') (GlueCarrier.inr m x) < r at h1
            simpa [glueDist] using h1
          exact hcont_x hlt
        · have hge : glueOffset m + glueOffset n ≤
              dist (GlueCarrier.inr m x' : GlueCarrier Kn K) (GlueCarrier.inr n x) := by
            change glueOffset m + glueOffset n ≤
              glueDist ψn φn (GlueCarrier.inr m x') (GlueCarrier.inr n x)
            simp only [glueDist, hmn, ↓reduceDIte, glueInfCross]
            exact le_ciInf fun y ↦ add_le_add (le_add_of_nonneg_left dist_nonneg)
              (le_add_of_nonneg_left dist_nonneg)
          linarith [lt_of_lt_of_le hz' (min_le_right r (glueOffset n)), glueOffset_pos m]
    | inl y₀ =>
      obtain ⟨r, hr, hcont_y⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := y₀)) (ε / 2)
        (half_pos hε)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hδ_lim (min (r / 2) (ε / 2))
        (lt_min (half_pos hr) (half_pos hε))
      refine ⟨min (r / 2) (glueOffset N), lt_min (half_pos hr) (glueOffset_pos N), fun z' hz' ↦ ?_⟩
      cases z' with
      | inl y =>
        have hlt : dist y y₀ < r := (hz'.trans_le (min_le_left _ _)).trans (half_lt_self hr)
        exact (hcont_y hlt).trans (half_lt_self hε)
      | inr n x =>
        have hc_lt : glueOffset n < glueOffset N := by
          have hle : glueOffset n ≤ dist (GlueCarrier.inr n x : GlueCarrier Kn K)
              (GlueCarrier.inl y₀) := le_add_of_nonneg_left dist_nonneg
          exact hle.trans_lt (hz'.trans_le (min_le_right _ _))
        have hNn : N ≤ n := by
          by_contra hlt
          push Not at hlt
          have hge : glueOffset N ≤ glueOffset n := by
            unfold glueOffset
            exact one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right hlt.le 1)
          linarith
        have hδn : δ n < min (r / 2) (ε / 2) := by
          have := hN n hNn
          rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos n)] at this
          exact this
        obtain ⟨y, hw, hy_f⟩ := (GromovHausdorff.isAmbientFuncApprox_iff.mp (hrn_app n)).2.1 x
        have hxy0 : dist (ψn n x) (φn n y₀) < r / 2 := by
          have h1 : dist (ψn n x) (φn n y₀) + glueOffset n < r / 2 :=
            hz'.trans_le (min_le_left _ _)
          linarith [glueOffset_pos n]
        have hyy0 : dist y y₀ < r := by
          rw [← (hφ n).dist_eq y y₀]
          calc dist (φn n y) (φn n y₀)
              ≤ dist (φn n y) (ψn n x) + dist (ψn n x) (φn n y₀) := dist_triangle _ _ _
            _ = dist (ψn n x) (φn n y) + dist (ψn n x) (φn n y₀) := by rw [dist_comm]
            _ < r / 2 + r / 2 := add_lt_add
                ((hw.trans_lt (hrn_lt n)).trans (hδn.trans_le (min_le_left _ _))) hxy0
            _ = r := add_halves r
        have hfy : dist (f y) (f y₀) < ε / 2 := hcont_y hyy0
        have hfx : dist (fn n x) (f y) < ε / 2 :=
          (hy_f.trans_lt (hrn_lt n)).trans (hδn.trans_le (min_le_right _ _))
        exact (dist_triangle (fn n x) (f y) (f y₀)).trans_lt (by linarith)
  have hδ_off_lim : Tendsto (fun n ↦ δ n + glueOffset n) atTop (𝓝 0) := by
    simpa [glueOffset] using hδ_lim.add tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨GlueCarrier Kn K, inferInstance, inferInstance, inferInstance, inferInstance,
    ιn, ι, F, hιn, hι, hF_cont, fun _ _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hδ_off_lim ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : δ n + glueOffset n < ε := by
      have := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (add_pos (hδ_pos n) (glueOffset_pos n))] at this
      exact this
    change glueCross ψn φn n (ρn n) ρ < ε
    dsimp only [glueCross]
    linarith [hroot_lt n]
  · intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hδ_off_lim ε hε
    refine eventually_atTop.mpr ⟨N, fun n hn x ↦ ?_⟩
    have hlt : δ n + glueOffset n < ε := by
      have := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (add_pos (hδ_pos n) (glueOffset_pos n))] at this
      exact this
    obtain ⟨y, hw, _⟩ := (GromovHausdorff.isAmbientFuncApprox_iff.mp (hrn_app n)).2.1 x
    refine ⟨y, ?_⟩
    change glueCross ψn φn n x y < ε
    dsimp only [glueCross]
    linarith [hw.trans_lt (hrn_lt n)]
  · intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hδ_off_lim ε hε
    refine eventually_atTop.mpr ⟨N, fun n hn y ↦ ?_⟩
    have hlt : δ n + glueOffset n < ε := by
      have := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (add_pos (hδ_pos n) (glueOffset_pos n))] at this
      exact this
    obtain ⟨x, hw, _⟩ := (GromovHausdorff.isAmbientFuncApprox_iff.mp (hrn_app n)).2.2 y
    refine ⟨x, ?_⟩
    change glueCross ψn φn n x y < ε
    dsimp only [glueCross]
    rw [dist_comm] at hw
    linarith [hw.trans_lt (hrn_lt n)]
  · intro g
    have _ : ∀ n, IsFiniteMeasure ((μn n).map (ιn n)) := fun n ↦
      Measure.isFiniteMeasure_map (μn n) (ιn n)
    have _ : IsFiniteMeasure (μ.map ι) := Measure.isFiniteMeasure_map μ ι
    have hofReal_lim : Tendsto (fun n ↦ ENNReal.ofReal (δ n + glueOffset n)) atTop (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hδ_off_lim
    have hlp_Z : Tendsto (fun n ↦ levyProkhorovEDist ((μn n).map (ιn n)) (μ.map ι))
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal_lim
        (fun _ ↦ bot_le) (fun n ↦ glue_levyProkhorovEDist_le hψ hφ μn μ n (hδ_pos n) (hlp_lt n))
    have hweak_Z := tendsto_integral_of_tendsto_levyProkhorovEDist
      (fun n ↦ (μn n).map (ιn n)) (μ.map ι) hlp_Z g
    have hrew_n : ∀ n, ∫ z, g z ∂((μn n).map (ιn n)) = ∫ x, g (ιn n x) ∂(μn n) := fun n ↦
      integral_map (hιn n).continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable
    have hrew_0 : ∫ z, g z ∂(μ.map ι) = ∫ y, g (ι y) ∂μ :=
      integral_map hι.continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable
    simpa only [hrew_n, hrew_0] using hweak_Z

end AmbientGlueConstruction

end PaperLib.Analysis

end
