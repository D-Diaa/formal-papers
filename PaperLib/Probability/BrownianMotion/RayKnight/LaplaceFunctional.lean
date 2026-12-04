module

public import PaperLib.Probability.BrownianMotion.RayKnight.LocalTime

import PaperLib.Probability.BrownianMotion.RayKnight.SturmLiouvilleRiccati
import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Laplace-Functional Equivalence and the First Ray–Knight Path Law

This module proves the continuous-time First Ray–Knight Theorem for `a > 0`
(`ProbabilityTheory.first_ray_knight_of_pos`) from standard Lean axioms by matching the Laplace
functionals of `stoppedLocalTimePath a ha.le B L` and `planarSquaredNormPath a W₁ W₂` on
`C(Icc (0 : ℝ) a, ℝ)` across all compactly supported `C¹` nonnegative potentials `ψ` supported in
`(0, a)`:

1. **Feynman–Kac stopped-local-time Laplace functional**: solving `h'' = 2 ψ h` (`h(a) = 1`,
   `h'(a) = 0`) via `exists_sturmLiouville_riccati` and applying Itô's formula to
   `(h(a + B_t) / h(0)) * exp(-∫_0^t ψ(a + B_s) ds)` stopped at `T₀ = inf {t ≥ 0 : a + B_t = 0}`
   together with the Revuz–Yor occupation-times identity yields
   `E[exp(-∫_0^a ψ(y) L_{T₀}(y) dy)] = 1 / h(0)`.
2. **Cameron–Martin squared-radial Laplace functional**: applying Itô's formula to
   `exp(β(t) W_i(t)^2 - ∫_0^t (ψ(s) W_i(s)^2 + β(s)) ds)` stopped at `a` along the Riccati solution
   `β = h' / (2 h)` (`β' + 2 β^2 = ψ`, `β(a) = 0`, `exp(-∫_0^a β) = √(h(0))`) yields
   `E[exp(-∫_0^a ψ(y) W_i(y)^2 dy)] = 1 / √(h(0))`, and coordinate independence squares this to
   `1 / h(0)`.
3. **One-sided `C¹` mollifier approximation and compact moment determinacy**: approximating finite
   nonnegative integer combinations of point evaluations on `(0, a]` by left-sided `C¹` mollifiers
   supported in `(0, a)` and using boundary vanishing at `x = 0` equates all mixed exponential
   moments `E[exp(-∑_{i ∈ I} n_i f(i))]`, hence all finite-dimensional marginals via
   `TauCeti.Measure.ext_of_forall_integral_monomial_eq_of_support`, and thus the path laws on
   `C(Icc (0 : ℝ) a, ℝ)` via `MeasureTheory.Measure.eq_iff_forall_finset_map_evalFinset_eq`.

## Main declarations

* `ProbabilityTheory.first_ray_knight_of_pos`: continuous-time First Ray–Knight Theorem on
  `C(Icc (0 : ℝ) a, ℝ)` for `0 < a`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Continuous Path Potential Functional on `C(Icc 0 a, ℝ)` -/

section PathPotential

private def clampIcc (a : ℝ) (ha : 0 ≤ a) (y : ℝ) : Icc (0 : ℝ) a :=
  ⟨min (max y 0) a, ⟨le_min (le_max_right _ _) ha, min_le_right _ _⟩⟩

private lemma clampIcc_of_mem {a : ℝ} (ha : 0 ≤ a) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) a) :
    clampIcc a ha y = ⟨y, hy⟩ := by
  ext; dsimp [clampIcc]; rw [max_eq_left hy.1, min_eq_left hy.2]

private lemma continuous_clampIcc {a : ℝ} (ha : 0 ≤ a) : Continuous (clampIcc a ha) :=
  Continuous.subtype_mk ((continuous_id.max continuous_const).min continuous_const) _

private def pathPotential (a : ℝ) (ha : 0 ≤ a) (ψ : ℝ → ℝ) (f : C(Icc (0 : ℝ) a, ℝ)) : ℝ :=
  ∫ y in (0 : ℝ)..a, ψ y * f (clampIcc a ha y)

private lemma continuous_pathPotential {a : ℝ} (ha : 0 ≤ a) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Continuous (pathPotential a ha ψ) := by
  obtain ⟨yₘ, _, hyₘ⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr ha) hψ.abs.continuousOn
  let M : ℝ := |ψ yₘ|
  have hM_nn : 0 ≤ M := abs_nonneg _
  rw [Metric.continuous_iff]
  intro f ε hε
  let δ : ℝ := ε / ((M + 1) * (a + 1))
  refine ⟨δ, div_pos hε (by positivity), fun g hgf ↦ ?_⟩
  rw [Real.dist_eq]
  dsimp [pathPotential]
  have hsub : (∫ y in (0 : ℝ)..a, ψ y * g (clampIcc a ha y)) -
      (∫ y in (0 : ℝ)..a, ψ y * f (clampIcc a ha y)) =
      ∫ y in (0 : ℝ)..a, ψ y * (g (clampIcc a ha y) - f (clampIcc a ha y)) := by
    have hg_ii : IntervalIntegrable (fun y ↦ ψ y * g (clampIcc a ha y)) volume 0 a :=
      (Continuous.mul hψ (g.continuous.comp (continuous_clampIcc ha))).intervalIntegrable
        (μ := volume) 0 a
    have hf_ii : IntervalIntegrable (fun y ↦ ψ y * f (clampIcc a ha y)) volume 0 a :=
      (Continuous.mul hψ (f.continuous.comp (continuous_clampIcc ha))).intervalIntegrable
        (μ := volume) 0 a
    rw [← intervalIntegral.integral_sub hg_ii hf_ii]
    exact intervalIntegral.integral_congr fun y _ ↦ (mul_sub _ _ _).symm
  rw [hsub]
  have hnorm_lt : ‖g - f‖ < δ := by rwa [dist_eq_norm] at hgf
  have hbound : ∀ y ∈ uIoc (0 : ℝ) a,
      ‖ψ y * (g (clampIcc a ha y) - f (clampIcc a ha y))‖ ≤ M * δ := by
    intro y hy
    rw [uIoc_of_le ha] at hy
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hψ_le : |ψ y| ≤ M := hyₘ ⟨hy.1.le, hy.2⟩
    have hfg_le : |g (clampIcc a ha y) - f (clampIcc a ha y)| ≤ ‖g - f‖ := by
      simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm (g - f) (clampIcc a ha y)
    exact mul_le_mul hψ_le (hfg_le.trans hnorm_lt.le) (abs_nonneg _) hM_nn
  calc |∫ y in (0 : ℝ)..a, ψ y * (g (clampIcc a ha y) - f (clampIcc a ha y))|
      ≤ (M * δ) * |a - 0| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = (M * δ) * a := by rw [sub_zero, abs_of_nonneg ha]
    _ < ((M + 1) * δ) * (a + 1) := by
        have hδ_pos : 0 < δ := div_pos hε (by positivity)
        have h1 : M * δ < (M + 1) * δ := by nlinarith
        nlinarith
    _ = ε := by
        dsimp [δ]
        field_simp [show (M + 1) * (a + 1) ≠ 0 by positivity]

private lemma integrableOn_Ioc_nnvolume_of_continuous {g : ℝ≥0 → ℝ} (hg : Continuous g)
    (s : ℝ≥0) : IntegrableOn g (Ioc 0 s) nnvolume := by
  have hfin : nnvolume (Ioc 0 s) ≠ ⊤ := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top
  obtain ⟨uₘ, _, huₘ⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ s)) hg.abs.continuousOn
  exact Integrable.mono' (integrableOn_const (hs := hfin) (C := |g uₘ|))
    hg.measurable.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
      rw [Real.norm_eq_abs]; exact huₘ ⟨zero_le, hu.2⟩)

private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral {g : ℝ≥0 → ℝ} (t : ℝ≥0) :
    (∫ s in Ioc 0 t, g s ∂nnvolume) = ∫ r in (0 : ℝ)..(t : ℝ), g r.toNNReal := by
  have hmap := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := nnvolume.restrict (Ioc 0 t)) (g := fun x : ℝ ↦ g x.toNNReal)
  have hpush : (nnvolume.restrict (Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) t) := by
    have hpre : (((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) t) = Ioc 0 t := by
      ext s; simp only [mem_preimage, mem_Ioc, NNReal.coe_pos, NNReal.coe_le_coe]
    have hsub : Ioc (0 : ℝ) t ⊆ Ici 0 := fun _ hx ↦ hx.1.le
    rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
      map_coe_nnvolume, Measure.restrict_restrict_of_subset hsub]
  rw [hpush, ← intervalIntegral.integral_of_le t.coe_nonneg] at hmap
  have hcongr : (∫ s in Ioc 0 t, g s ∂nnvolume) =
      ∫ s in Ioc 0 t, g (s : ℝ).toNNReal ∂nnvolume :=
    integral_congr_ae (.of_forall fun s ↦ by dsimp only; rw [Real.toNNReal_coe])
  exact hcongr.trans hmap.symm

private lemma measurableSet_nonneg_Icc {a : ℝ} :
    MeasurableSet {f : C(Icc (0 : ℝ) a, ℝ) | ∀ x : Icc (0 : ℝ) a, 0 ≤ f x} := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) a)
  have heq_set : {f : C(Icc (0 : ℝ) a, ℝ) | ∀ x : Icc (0 : ℝ) a, 0 ≤ f x} =
      ⋂ d ∈ D, {f : C(Icc (0 : ℝ) a, ℝ) | 0 ≤ f d} := by
    ext f; simp only [mem_ofPred_eq, mem_iInter]; constructor
    · exact fun hf d _ ↦ hf d
    · intro hf x
      have hcl : IsClosed {y : Icc (0 : ℝ) a | 0 ≤ f y} :=
        isClosed_le continuous_const f.continuous
      exact hcl.closure_subset_iff.mpr hf (hD_dense x)
  rw [heq_set]
  exact MeasurableSet.biInter hD_cnt fun d _ ↦
    measurableSet_le measurable_const (ContinuousMap.measurable_eval d)

end PathPotential

/-! ### 2. Feynman–Kac Laplace Functional of `stoppedLocalTimePath` -/

section SideA

private lemma isBrownianLocalTime_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : ℝ≥0 → Ω → ℝ} {L : Ω → ℝ → StieltjesFunction ℝ≥0}
    (hL : IsBrownianLocalTime P X₁ L) (heq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X₁ t ω = X₂ t ω) :
    IsBrownianLocalTime P X₂ L := by
  refine ⟨hL.prob, ?_, hL.zero, hL.jointlyContinuous, hL.measurable_eval, ?_⟩
  · rw [hasOccupationDensity_iff]
    filter_upwards [hasOccupationDensity_iff.mp hL.occ, heq] with ω hocc hω g hg t
    simpa only [fun s ↦ (hω s).symm] using hocc g hg t
  · filter_upwards [hL.support, heq] with ω hsupp hω x u v huv havoid
    exact hsupp x u v huv fun s hs hx ↦ havoid s hs ((hω s).symm.trans hx)

private lemma stoppedLocalTimePath_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℝ} (ha : 0 ≤ a) {B₁ B₂ : ℝ≥0 → Ω → ℝ} {L : Ω → ℝ → StieltjesFunction ℝ≥0}
    (hB₁ : IsBrownianReal B₁ P) (hB₂ : IsBrownianReal B₂ P)
    (hL₁ : IsBrownianLocalTime P (fun t ω ↦ a + B₁ t ω) L)
    (hL₂ : IsBrownianLocalTime P (fun t ω ↦ a + B₂ t ω) L)
    (hBB : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, B₁ t ω = B₂ t ω) :
    stoppedLocalTimePath a ha B₁ L =ᵐ[P] stoppedLocalTimePath a ha B₂ L := by
  filter_upwards [hL₁.stoppedLocalTimePath_apply_ae ha hB₁,
    hL₂.stoppedLocalTimePath_apply_ae ha hB₂, hBB] with ω hp₁ hp₂ hω
  ext x
  have hhit : brownianZeroHittingTime a B₁ ω = brownianZeroHittingTime a B₂ ω := by
    classical
    simp only [brownianZeroHittingTime_def, hittingAfter_def, hω]
  rw [hp₁ x, hp₂ x, hhit]

private lemma stoppedProcess_levelPassageTime_le {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω} {a : ℝ}
    (hcont : Continuous (X · ω)) (h0 : X 0 ω ≤ a) (t : ℝ≥0) :
    MeasureTheory.stoppedProcess X (levelPassageTime X a) t ω ≤ a := by
  cases htop : levelPassageTime X a ω with
  | top =>
    have hle : (t : WithTop ℝ≥0) ≤ levelPassageTime X a ω := htop ▸ le_top
    rw [stoppedProcess_eq_of_le hle]
    by_contra hgt
    have hhit : levelPassageTime X a ω ≤ t := by
      rw [levelPassageTime_def]
      exact hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ t) (not_le.mp hgt).le
    rw [htop] at hhit
    exact WithTop.coe_lt_top t |>.not_ge hhit
  | coe u =>
    have hfin : levelPassageTime X a ω < ⊤ := htop ▸ WithTop.coe_lt_top u
    have hspec := (levelPassageTime_spec_of_lt_top hcont h0 hfin).2
    by_cases hle : (t : WithTop ℝ≥0) ≤ levelPassageTime X a ω
    · rw [stoppedProcess_eq_of_le hle]; exact hspec t hle
    · rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]
      have huntop : (levelPassageTime X a ω).untopA = u := by rw [htop]; rfl
      rw [huntop]
      exact hspec u (htop ▸ le_rfl)

private lemma ae_stoppedLocalTimePath_nonneg_and_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℝ} (ha : 0 ≤ a) {B : ℝ≥0 → Ω → ℝ} {L : Ω → ℝ → StieltjesFunction ℝ≥0}
    (hB : IsBrownianReal B P)
    (hL : IsBrownianLocalTime P (fun t ω ↦ a + B t ω) L) :
    (∀ᵐ f ∂(P.map (stoppedLocalTimePath a ha B L)), ∀ x : Icc (0 : ℝ) a, 0 ≤ f x) ∧
    (∀ᵐ f ∂(P.map (stoppedLocalTimePath a ha B L)), f ⟨0, ⟨le_rfl, ha⟩⟩ = 0) := by
  have := hL.prob
  obtain ⟨B', hB'_bm, hB'_cont, hB'_zero, _, hBB'⟩ := hB.exists_clean_modification
  have hL' : IsBrownianLocalTime P (fun t ω ↦ a + B' t ω) L :=
    isBrownianLocalTime_congr_ae hL (hBB'.mono fun _ hω t ↦ by rw [hω t])
  rw [Measure.map_congr (stoppedLocalTimePath_congr_ae ha hB hB'_bm hL hL' hBB')]
  have hae_nn_P : ∀ᵐ ω ∂P, ∀ x : Icc (0 : ℝ) a,
      0 ≤ stoppedLocalTimePath a ha B' L ω x := by
    filter_upwards [hL'.stoppedLocalTimePath_apply_ae ha hB'_bm, hL'.nonneg_ae] with ω hpath hnn x
    rw [hpath x]; exact hnn x.1 _
  have hae_zero_P : ∀ᵐ ω ∂P,
      stoppedLocalTimePath a ha B' L ω ⟨0, ⟨le_rfl, ha⟩⟩ = 0 := by
    filter_upwards [hB'_bm.ae_brownianZeroHittingTime_lt_top ha,
      hL'.stoppedLocalTimePath_apply_ae ha hB'_bm,
      hL'.zero, hL'.support, hL'.jointlyContinuous]
      with ω hfin hpath hL0 hsupp hjc
    rw [hpath ⟨0, ⟨le_rfl, ha⟩⟩]
    let T₀ : WithTop ℝ≥0 := levelPassageTime (fun t ω' ↦ -B' t ω') a ω
    have hhit_eq : brownianZeroHittingTime a B' ω = T₀ :=
      brownianZeroHittingTime_eq_levelPassageTime_neg ha (hB'_cont ω) (hB'_zero ω)
    rw [hhit_eq] at hfin ⊢
    let τ : ℝ≥0 := T₀.untopD 0
    have hspec := (levelPassageTime_spec_of_lt_top (X := fun t ω' ↦ -B' t ω')
      (hB'_cont ω).neg (by simp [hB'_zero ω, ha]) hfin).2
    have hτ_le : (τ : WithTop ℝ≥0) ≤ T₀ := by
      cases hT : T₀ with
      | top => exact absurd hfin (by rw [hT]; exact lt_irrefl ⊤)
      | coe u =>
        have hτu : τ = u := by dsimp [τ]; rw [hT]; rfl
        rw [hτu]
    have hy_zero (k : ℕ) : L ω (-(1 / ((k : ℝ) + 1))) τ = 0 := by
      rw [hsupp (-(1 / ((k : ℝ) + 1))) 0 τ zero_le fun s hs ↦ ?_, hL0 _]
      have hs_le : -B' s ω ≤ a := hspec s ((WithTop.coe_le_coe.mpr hs.2).trans hτ_le)
      have hk_pos : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have hy_lim : Tendsto (fun k : ℕ ↦ -(1 / ((k : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
      have h0 := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using h0.neg
    have hcont_x : Continuous (fun y : ℝ ↦ L ω y τ) :=
      hjc.comp (continuous_id.prodMk continuous_const)
    exact tendsto_nhds_unique ((hcont_x.tendsto 0).comp hy_lim)
      (tendsto_const_nhds.congr fun k ↦ (hy_zero k).symm)
  have hms_zero : MeasurableSet {f : C(Icc (0 : ℝ) a, ℝ) | f ⟨0, ⟨le_rfl, ha⟩⟩ = 0} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const
  exact ⟨(ae_map_iff (hL'.aemeasurable_stoppedLocalTimePath ha hB'_bm)
      measurableSet_nonneg_Icc).mpr hae_nn_P,
    (ae_map_iff (hL'.aemeasurable_stoppedLocalTimePath ha hB'_bm) hms_zero).mpr hae_zero_P⟩

private lemma integral_exp_neg_pathPotential_stoppedLocalTimePath
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℝ} (ha : 0 < a) {ψ h : ℝ → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hψ_nn : ∀ y, 0 ≤ ψ y)
    (hψ_supp : ∀ y, y ∉ Ioo 0 a → ψ y = 0)
    (hh_cd2 : ContDiff ℝ 2 h) (hh_ode : ∀ y, deriv (deriv h) y = 2 * ψ y * h y)
    (hh_a : h a = 1) (hh_ge_one : ∀ y, 1 ≤ h y) (hh_le_zero : ∀ y, 0 ≤ y → h y ≤ h 0)
    {B : ℝ≥0 → Ω → ℝ} {L : Ω → ℝ → StieltjesFunction ℝ≥0}
    (hB : IsBrownianReal B P)
    (hL : IsBrownianLocalTime P (fun t ω ↦ a + B t ω) L) :
    ∫ f, Real.exp (-pathPotential a ha.le ψ f) ∂(P.map (stoppedLocalTimePath a ha.le B L)) =
      1 / h 0 := by
  have := hL.prob
  obtain ⟨B', hB'_bm, hB'_cont, hB'_zero, hB'_meas, hBB'⟩ := hB.exists_clean_modification
  have hL' : IsBrownianLocalTime P (fun t ω ↦ a + B' t ω) L :=
    isBrownianLocalTime_congr_ae hL (hBB'.mono fun _ hω t ↦ by rw [hω t])
  rw [Measure.map_congr (stoppedLocalTimePath_congr_ae ha.le hB hB'_bm hL hL' hBB')]
  have hcont_exp : Continuous (fun f : C(Icc (0 : ℝ) a, ℝ) ↦
      Real.exp (-pathPotential a ha.le ψ f)) :=
    Real.continuous_exp.comp (continuous_pathPotential ha.le hψ_cd.continuous).neg
  rw [integral_map (hL'.aemeasurable_stoppedLocalTimePath ha.le hB'_bm)
    hcont_exp.measurable.aestronglyMeasurable]
  let Bneg : ℝ≥0 → Ω → ℝ := fun t ω ↦ -B' t ω
  have hBneg_cont (ω : Ω) : Continuous (Bneg · ω) := (hB'_cont ω).neg
  have hBneg_zero (ω : Ω) : Bneg 0 ω = 0 := by simp [Bneg, hB'_zero ω]
  let hsm : ∀ t, StronglyMeasurable (Bneg t) := fun t ↦ (hB'_meas t).neg.stronglyMeasurable
  let ℱ := Filtration.natural Bneg hsm
  have hWf : IsFilteredPreBrownianReal ℱ Bneg P :=
    hB'_bm.toIsPreBrownianReal.neg.isFilteredPreBrownianReal_natural hsm
  have hWp : IsStronglyPredictable ℱ Bneg :=
    (Filtration.stronglyAdapted_natural hsm).isStronglyPredictable_of_continuous hBneg_cont
  let T₀ : Ω → WithTop ℝ≥0 := levelPassageTime Bneg a
  have hT₀_stop : IsStoppingTime ℱ T₀ :=
    isStoppingTime_levelPassageTime
      (fun t ↦ (Filtration.stronglyAdapted_natural hsm t).measurable) hBneg_cont a
  have hT₀_eq_hit (ω : Ω) : brownianZeroHittingTime a B' ω = T₀ ω :=
    brownianZeroHittingTime_eq_levelPassageTime_neg ha.le (hB'_cont ω) (hB'_zero ω)
  have hT₀_fin : ∀ᵐ ω ∂P, T₀ ω < ⊤ := by
    filter_upwards [hB'_bm.ae_brownianZeroHittingTime_lt_top ha.le] with ω hfin
    rwa [hT₀_eq_hit ω] at hfin
  have hh0_pos : 0 < h 0 := lt_of_lt_of_le zero_lt_one (hh_ge_one 0)
  let u : ℝ → ℝ := fun y ↦ h y / h 0
  have hu_cd2 : ContDiff ℝ 2 u := hh_cd2.div contDiff_const (fun _ ↦ hh0_pos.ne')
  have hdu : deriv u = fun y ↦ deriv h y / h 0 := by
    ext y
    exact (((hh_cd2.differentiable two_ne_zero y).hasDerivAt).div_const (h 0)).deriv
  have hd2u : deriv (deriv u) = fun y ↦ 2 * ψ y * u y := by
    rw [hdu]; ext y
    have hdh_cd1 : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv.mp hh_cd2).2.2
    have hdh_diff : DifferentiableAt ℝ (deriv h) y := hdh_cd1.differentiable one_ne_zero y
    rw [(hdh_diff.hasDerivAt.div_const (h 0)).deriv, hh_ode y]
    dsimp [u]; ring
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ a - Bneg t ω
  have hX_eq_add (t : ℝ≥0) (ω : Ω) : X t ω = a + B' t ω := by dsimp [X, Bneg]; ring
  have hX_ito : IsItoProcess ℱ Bneg P X 0 (fun _ _ ↦ -1) := by
    have hc_a : IsItoProcess ℱ Bneg P (fun _ _ ↦ a) 0 0 :=
      IsItoProcess.const hWf (.of_forall hBneg_cont) stronglyMeasurable_const
    have hB_ito : IsItoProcess ℱ Bneg P Bneg 0 1 :=
      IsItoProcess.of_brownian hWf (.of_forall hBneg_cont) hWp
    convert hc_a.sub_process hB_ito using 1 <;> (ext; simp)
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ u (X t ω)
  have hY_ito : IsItoProcess ℱ Bneg P Y
      (fun t ω ↦ ψ (X t ω) * Y t ω) (fun t ω ↦ -deriv u (X t ω)) := by
    have hcomp := hX_ito.comp_contDiff hu_cd2
    convert hcomp using 1
    · ext t ω; simp only [Pi.zero_apply]; rw [hd2u]; dsimp [Y]; ring
    · ext t ω; ring
  let A : ℝ≥0 → Ω → ℝ := fun t ω ↦ -(∫ s in Ioc 0 t, ψ (X s ω) ∂nnvolume)
  have hA_ito : IsItoProcess ℱ Bneg P A (fun t ω ↦ -ψ (X t ω)) 0 := by
    have hf_adap : StronglyAdapted ℱ (fun s ω ↦ ψ (X s ω)) := fun s ↦
      hψ_cd.continuous.comp_stronglyMeasurable (hX_ito.stronglyAdapted_X s)
    have hf_cont (ω : Ω) : Continuous (fun s ↦ ψ (X s ω)) :=
      hψ_cd.continuous.comp (continuous_const.sub (hBneg_cont ω))
    have ht := (IsItoProcess.timeIntegral_of_continuous hWf (.of_forall hBneg_cont)
      hf_adap hf_cont).const_mul (-1)
    convert ht using 1 <;> (ext t ω; simp [A])
  let E : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (A t ω)
  have hE_ito : IsItoProcess ℱ Bneg P E (fun t ω ↦ -ψ (X t ω) * E t ω) 0 := by
    have hcomp := hA_ito.comp_contDiff Real.contDiff_exp
    have hd2 : deriv (deriv Real.exp) = Real.exp := by rw [Real.deriv_exp, Real.deriv_exp]
    convert hcomp using 1
    · ext t ω; simp only [Pi.zero_apply]; rw [hd2, Real.deriv_exp]; dsimp [E]; ring
    · ext t ω; simp
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ Y t ω * E t ω
  have hZ_ito : IsItoProcess ℱ Bneg P Z 0 (fun t ω ↦ -deriv u (X t ω) * E t ω) := by
    have hmul := hY_ito.mul_process hE_ito
    convert hmul using 1
    · ext t ω; simp only [Pi.zero_apply]; ring
    · ext t ω; simp only [Pi.zero_apply]; ring
  let M : ℝ≥0 → Ω → ℝ := MeasureTheory.stoppedProcess Z T₀
  have hM_ito : IsItoProcess ℱ Bneg P M 0
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ T₀ ω then -deriv u (X t ω) * E t ω else 0) := by
    have hst := hZ_ito.stoppedProcess hT₀_stop
    convert hst using 1
    ext t ω; simp only [Pi.zero_apply, ite_self]
  have hM_bdd (t : ℝ≥0) (ω : Ω) : |M t ω| ≤ 1 := by
    have hZ_at_le : ∀ s : ℝ≥0, 0 ≤ X s ω → |Z s ω| ≤ 1 := fun s hXs ↦ by
      have hu_nn : 0 ≤ u (X s ω) := div_nonneg (zero_le_one.trans (hh_ge_one _)) hh0_pos.le
      have hu_le1 : u (X s ω) ≤ 1 := (div_le_one hh0_pos).mpr (hh_le_zero _ hXs)
      have hE_nn : 0 ≤ E s ω := (Real.exp_pos _).le
      have hE_le1 : E s ω ≤ 1 := by
        dsimp [E, A]
        exact Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (integral_nonneg fun _ ↦ hψ_nn _))
      rw [abs_of_nonneg (mul_nonneg hu_nn hE_nn)]
      nlinarith
    have hBneg0_le : Bneg 0 ω ≤ a := by rw [hBneg_zero ω]; exact ha.le
    have hstop_X : 0 ≤ a - MeasureTheory.stoppedProcess Bneg T₀ t ω := by
      have hle := stoppedProcess_levelPassageTime_le (a := a) (hBneg_cont ω) hBneg0_le t
      dsimp [T₀]
      linarith
    by_cases hle : (t : WithTop ℝ≥0) ≤ T₀ ω
    · rw [show M t ω = MeasureTheory.stoppedProcess Z T₀ t ω from rfl,
        stoppedProcess_eq_of_le hle]
      rw [stoppedProcess_eq_of_le hle] at hstop_X
      exact hZ_at_le t hstop_X
    · have hge := (lt_of_not_ge hle).le
      rw [show M t ω = MeasureTheory.stoppedProcess Z T₀ t ω from rfl,
        stoppedProcess_eq_of_ge hge]
      rw [stoppedProcess_eq_of_ge hge] at hstop_X
      exact hZ_at_le (T₀ ω).untopA hstop_X
  have hM0 (ω : Ω) : M 0 ω = 1 / h 0 := by
    have hle0 : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ T₀ ω := WithTop.coe_zero (α := ℝ≥0) ▸ bot_le
    rw [show M 0 ω = MeasureTheory.stoppedProcess Z T₀ 0 ω from rfl,
      stoppedProcess_eq_of_le hle0]
    dsimp [Z, Y, E, A, X, u]
    rw [hBneg_zero ω, sub_zero, hh_a, Ioc_self, Measure.restrict_empty, integral_zero_measure,
      neg_zero, Real.exp_zero, mul_one]
  have hMn_eq (n : ℕ) : ∫ ω, M (n : ℝ≥0) ω ∂P = 1 / h 0 := by
    rw [(hM_ito.integral_eq_integral_zero_of_bdd hM_bdd (n : ℝ≥0)).2]
    simp_rw [hM0]
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  let Z_inf (ω : Ω) : ℝ :=
    Real.exp (-(∫ s in Ioc 0 ((T₀ ω).untopD 0), ψ (a + B' s ω) ∂nnvolume))
  have hMn_lim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ M (n : ℝ≥0) ω) atTop (𝓝 (Z_inf ω)) := by
    filter_upwards [hT₀_fin] with ω hfin
    cases htop : T₀ ω with
    | top => exact absurd hfin (by rw [htop]; exact lt_irrefl ⊤)
    | coe τ =>
      obtain ⟨N, hN⟩ := exists_nat_gt τ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hgt : T₀ ω < ((n : ℝ≥0) : WithTop ℝ≥0) := by
        rw [htop, WithTop.coe_lt_coe]; exact hN.trans_le (Nat.cast_le.mpr hn)
      rw [show M (n : ℝ≥0) ω = MeasureTheory.stoppedProcess Z T₀ (n : ℝ≥0) ω from rfl,
        stoppedProcess_eq_of_ge hgt.le]
      dsimp [Z_inf]
      have huntopA : (T₀ ω).untopA = τ := by rw [htop]; rfl
      have huntopD : (T₀ ω).untopD 0 = τ := by rw [htop]; rfl
      rw [huntopA, huntopD]
      have hBneg0_le : Bneg 0 ω ≤ a := by rw [hBneg_zero ω]; exact ha.le
      have hhit_spec := (levelPassageTime_spec_of_lt_top (hBneg_cont ω) hBneg0_le hfin).1
      rw [show (levelPassageTime Bneg a ω).untopD 0 = τ from huntopD] at hhit_spec
      have hY_τ : Y τ ω = 1 := by
        dsimp [Y, X, u]; rw [hhit_spec, sub_self, div_self hh0_pos.ne']
      dsimp [Z, E, A]
      rw [hY_τ, one_mul]
      simp_rw [hX_eq_add]
  have hZ_inf_eq : ∫ ω, Z_inf ω ∂P = 1 / h 0 := by
    have hM_aem (n : ℕ) : AEStronglyMeasurable (M (n : ℝ≥0)) P :=
      ((hM_ito.stronglyAdapted_X (n : ℝ≥0)).mono (ℱ.le _)).aestronglyMeasurable
    have hlim := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hM_aem
      (integrable_const 1) (fun n ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact hM_bdd (n : ℝ≥0) ω) hMn_lim
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ (hMn_eq n).symm)
  have hocc_ae : (fun ω ↦ Real.exp (-pathPotential a ha.le ψ
      (stoppedLocalTimePath a ha.le B' L ω))) =ᵐ[P] Z_inf := by
    let g_occ : ℝ≥0 × Ω × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (ψ p.2.2)
    have hg_occ : Measurable g_occ :=
      (ENNReal.continuous_ofReal.comp hψ_cd.continuous).measurable.comp
        (measurable_snd.comp measurable_snd)
    filter_upwards [hL'.occ.lintegral_Icc_randomTime_eq hg_occ (fun ω ↦ (T₀ ω).untopD 0),
      hL'.stoppedLocalTimePath_apply_ae ha.le hB'_bm,
      hL'.zero, hL'.nonneg_ae]
      with ω hocc hpath hL0 hL_nn
    dsimp [Z_inf]
    congr 1; congr 1
    let τ : ℝ≥0 := (T₀ ω).untopD 0
    have hτ_eq : (brownianZeroHittingTime a B' ω).untopD 0 = τ := by rw [hT₀_eq_hit ω]
    have hid_ioc :
        nnRealIdStieltjes.measure.restrict (Icc 0 τ) = nnvolume.restrict (Ioc 0 τ) := by
      have hzero : nnRealIdStieltjes.measure ({0} : Set ℝ≥0) = 0 := by
        have hbot : IsBot (0 : ℝ≥0) := isBot_bot
        rw [StieltjesFunction.measure_singleton, leftLim_eq_of_isBot hbot, sub_self,
          ENNReal.ofReal_zero]
      have hdiff : Icc (0 : ℝ≥0) τ \ Ioc 0 τ ⊆ {0} := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1.1 with rfl | hpos
        · rfl
        · exact absurd ⟨hpos, hs.1.2⟩ hs.2
      have h1 : nnRealIdStieltjes.measure.restrict (Icc 0 τ) =
          nnRealIdStieltjes.measure.restrict (Ioc 0 τ) :=
        Measure.restrict_congr_set (ae_eq_set.mpr
          ⟨measure_mono_null hdiff hzero,
            by rw [sdiff_eq_empty.mpr Ioc_subset_Icc_self, measure_empty]⟩)
      rw [h1, nnRealIdStieltjes_measure_eq_comap, nnvolume_def]
    have hlhs : ∫⁻ s in Icc 0 τ, g_occ (s, ω, a + B' s ω) ∂nnRealIdStieltjes.measure =
        ENNReal.ofReal (∫ s in Ioc 0 τ, ψ (a + B' s ω) ∂nnvolume) := by
      rw [hid_ioc]
      have hint_s : IntegrableOn (fun s : ℝ≥0 ↦ ψ (a + B' s ω)) (Ioc 0 τ) nnvolume :=
        integrableOn_Ioc_nnvolume_of_continuous
          (hψ_cd.continuous.comp (continuous_const.add (hB'_cont ω))) τ
      exact (ofReal_integral_eq_lintegral_ofReal hint_s (.of_forall fun _ ↦ hψ_nn _)).symm
    have hrhs : (∫⁻ y : ℝ, (∫⁻ s in Icc 0 τ, g_occ (s, ω, y) ∂(L ω y).measure) ∂volume) =
        ENNReal.ofReal (pathPotential a ha.le ψ (stoppedLocalTimePath a ha.le B' L ω)) := by
      have hinner (y : ℝ) :
          (∫⁻ s in Icc 0 τ, g_occ (s, ω, y) ∂(L ω y).measure) =
          (Icc (0 : ℝ) a).indicator
            (fun z ↦ ENNReal.ofReal (ψ z *
              stoppedLocalTimePath a ha.le B' L ω (clampIcc a ha.le z))) y := by
        dsimp [g_occ]
        have hbot : IsBot (0 : ℝ≥0) := isBot_bot
        rw [lintegral_const, Measure.restrict_apply_univ, StieltjesFunction.measure_Icc,
          leftLim_eq_of_isBot hbot, hL0 y, sub_zero, ← ENNReal.ofReal_mul (hψ_nn y)]
        by_cases hy : y ∈ Icc (0 : ℝ) a
        · rw [indicator_of_mem hy, clampIcc_of_mem ha.le hy, hpath ⟨y, hy⟩, hτ_eq]
        · rw [indicator_of_notMem hy]
          have hnot_ioo : y ∉ Ioo (0 : ℝ) a := fun h ↦ hy ⟨h.1.le, h.2.le⟩
          rw [hψ_supp y hnot_ioo, zero_mul, ENNReal.ofReal_zero]
      rw [lintegral_congr hinner, lintegral_indicator measurableSet_Icc]
      let f_pot (z : ℝ) : ℝ :=
        ψ z * stoppedLocalTimePath a ha.le B' L ω (clampIcc a ha.le z)
      have hf_cont : Continuous f_pot :=
        hψ_cd.continuous.mul ((stoppedLocalTimePath a ha.le B' L ω).continuous.comp
          (continuous_clampIcc ha.le))
      have hf_int : Integrable f_pot (volume.restrict (Icc 0 a)) :=
        hf_cont.continuousOn.integrableOn_compact isCompact_Icc
      have hf_nn : ∀ᵐ z ∂(volume.restrict (Icc 0 a)), 0 ≤ f_pot z :=
        ae_restrict_of_forall_mem measurableSet_Icc fun z hz ↦ by
          dsimp [f_pot]
          rw [clampIcc_of_mem ha.le hz, hpath ⟨z, hz⟩, hτ_eq]
          exact mul_nonneg (hψ_nn z) (hL_nn z τ)
      rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn,
        ← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le ha.le]
      rfl
    have heq_enn : ENNReal.ofReal (pathPotential a ha.le ψ (stoppedLocalTimePath a ha.le B' L ω)) =
        ENNReal.ofReal (∫ s in Ioc 0 τ, ψ (a + B' s ω) ∂nnvolume) :=
      hrhs.symm.trans (hocc.symm.trans hlhs)
    have h1_nn : 0 ≤ pathPotential a ha.le ψ (stoppedLocalTimePath a ha.le B' L ω) := by
      dsimp [pathPotential]
      refine intervalIntegral.integral_nonneg ha.le fun y hy ↦ ?_
      rw [clampIcc_of_mem ha.le hy, hpath ⟨y, hy⟩, hτ_eq]
      exact mul_nonneg (hψ_nn y) (hL_nn y τ)
    have h2_nn : 0 ≤ ∫ s in Ioc 0 τ, ψ (a + B' s ω) ∂nnvolume :=
      integral_nonneg fun _ ↦ hψ_nn _
    have hto := congrArg ENNReal.toReal heq_enn
    rwa [ENNReal.toReal_ofReal h1_nn, ENNReal.toReal_ofReal h2_nn] at hto
  rw [integral_congr_ae hocc_ae, hZ_inf_eq]

end SideA

/-! ### 3. Cameron–Martin Laplace Functional of `planarSquaredNormPath` -/

section SideB

private def riemannExpFunctional (a : ℝ) (ψ : ℝ → ℝ) (k : ℕ) (f : ℝ≥0 → ℝ) : ℝ :=
  Real.exp (-(∑ j ∈ Finset.range (k + 1),
    (a / ((k : ℝ) + 1)) * (ψ ((j : ℝ) * a / ((k : ℝ) + 1)) *
      (f (((j : ℝ) * a / ((k : ℝ) + 1)).toNNReal)) ^ 2)))

private lemma measurable_riemannExpFunctional {a : ℝ} {ψ : ℝ → ℝ} (k : ℕ) :
    Measurable (riemannExpFunctional a ψ k) := by
  have hsum_m : ∀ m : ℕ, Measurable (fun f : ℝ≥0 → ℝ ↦
      ∑ j ∈ Finset.range m,
        (a / ((k : ℝ) + 1)) * (ψ ((j : ℝ) * a / ((k : ℝ) + 1)) *
          (f (((j : ℝ) * a / ((k : ℝ) + 1)).toNNReal)) ^ 2)) := by
    intro m
    induction m with
    | zero => simp
    | succ m hm =>
      have heq : (fun f : ℝ≥0 → ℝ ↦ ∑ j ∈ Finset.range (m + 1),
          (a / ((k : ℝ) + 1)) * (ψ ((j : ℝ) * a / ((k : ℝ) + 1)) *
            (f (((j : ℝ) * a / ((k : ℝ) + 1)).toNNReal)) ^ 2)) =
          fun f ↦ (∑ j ∈ Finset.range m,
            (a / ((k : ℝ) + 1)) * (ψ ((j : ℝ) * a / ((k : ℝ) + 1)) *
              (f (((j : ℝ) * a / ((k : ℝ) + 1)).toNNReal)) ^ 2)) +
            (a / ((k : ℝ) + 1)) * (ψ ((m : ℝ) * a / ((k : ℝ) + 1)) *
              (f (((m : ℝ) * a / ((k : ℝ) + 1)).toNNReal)) ^ 2) :=
        funext fun _ ↦ Finset.sum_range_succ _ _
      rw [heq]
      exact hm.add (measurable_const.mul (measurable_const.mul
        ((measurable_pi_apply _).pow_const 2)))
  exact Real.continuous_exp.measurable.comp (hsum_m (k + 1)).neg

private lemma aestronglyMeasurable_riemannExpFunctional {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {W : ℝ≥0 → Ω' → ℝ} (hW : IsBrownianReal W P') {a : ℝ} {ψ : ℝ → ℝ}
    (k : ℕ) :
    AEStronglyMeasurable (fun ω' ↦ riemannExpFunctional a ψ k (W · ω')) P' := by
  have hsum_m : ∀ m : ℕ, AEStronglyMeasurable (fun ω' : Ω' ↦
      ∑ j ∈ Finset.range m,
        (a / ((k : ℝ) + 1)) * (ψ ((j : ℝ) * a / ((k : ℝ) + 1)) *
          (W (((j : ℝ) * a / ((k : ℝ) + 1)).toNNReal) ω') ^ 2)) P' := by
    intro m
    induction m with
    | zero => simp [aestronglyMeasurable_const]
    | succ m hm =>
      have heq : (fun ω' : Ω' ↦ ∑ j ∈ Finset.range (m + 1),
          (a / ((k : ℝ) + 1)) * (ψ ((j : ℝ) * a / ((k : ℝ) + 1)) *
            (W (((j : ℝ) * a / ((k : ℝ) + 1)).toNNReal) ω') ^ 2)) =
          fun ω' ↦ (∑ j ∈ Finset.range m,
            (a / ((k : ℝ) + 1)) * (ψ ((j : ℝ) * a / ((k : ℝ) + 1)) *
              (W (((j : ℝ) * a / ((k : ℝ) + 1)).toNNReal) ω') ^ 2)) +
            (a / ((k : ℝ) + 1)) * (ψ ((m : ℝ) * a / ((k : ℝ) + 1)) *
              (W (((m : ℝ) * a / ((k : ℝ) + 1)).toNNReal) ω') ^ 2) :=
        funext fun _ ↦ Finset.sum_range_succ _ _
      rw [heq]
      exact hm.add
        (((((hW.aemeasurable _).pow_const 2).const_mul _).const_mul _).aestronglyMeasurable)
  exact Real.continuous_exp.comp_aestronglyMeasurable (hsum_m (k + 1)).neg

private lemma riemannExpFunctional_bounds {a : ℝ} (ha : 0 ≤ a) {ψ : ℝ → ℝ}
    (hψ_nn : ∀ y, 0 ≤ ψ y) (k : ℕ) (f : ℝ≥0 → ℝ) :
    0 ≤ riemannExpFunctional a ψ k f ∧ riemannExpFunctional a ψ k f ≤ 1 := by
  unfold riemannExpFunctional
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (div_nonneg ha (by positivity)) (mul_nonneg (hψ_nn _) (sq_nonneg _))

private lemma tendsto_riemannSum_intervalIntegral {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : Continuous g) :
    Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
      (a / ((k : ℝ) + 1)) * g ((j : ℝ) * a / ((k : ℝ) + 1))) atTop
      (𝓝 (∫ r in (0 : ℝ)..a, g r)) := by
  have huc : UniformContinuousOn g (Icc 0 a) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * a)) (div_pos hε (by positivity))
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (a / δ)
  filter_upwards [eventually_ge_atTop K₀] with k hk
  let N : ℕ := k + 1
  have hN_pos : 0 < (N : ℝ) := by dsimp [N]; positivity
  have haN_lt : a / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : a < (K₀ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hK₀
    have h2 : (K₀ : ℝ) < (N : ℝ) := by
      dsimp [N]; push_cast; linarith [(Nat.cast_le (α := ℝ)).mpr hk]
    nlinarith
  let pts (j : ℕ) : ℝ := (j : ℝ) * a / (N : ℝ)
  have h_decomp : (∫ r in (0 : ℝ)..(pts N), g r) =
      ∑ j ∈ Finset.range N, ∫ r in (pts j)..(pts (j + 1)), g r := by
    have h_ind : ∀ m : ℕ, (∫ r in (0 : ℝ)..(pts m), g r) =
        ∑ j ∈ Finset.range m, ∫ r in (pts j)..(pts (j + 1)), g r := by
      intro m
      induction m with
      | zero => simp [pts]
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hg.intervalIntegrable (μ := volume) 0 (pts m))
          (hg.intervalIntegrable (μ := volume) (pts m) (pts (m + 1)))).symm
    exact h_ind N
  have hpts_N : pts N = a := by dsimp [pts]; field_simp [hN_pos.ne']
  rw [hpts_N] at h_decomp
  have hcast_N : ((k : ℝ) + 1) = (N : ℝ) := by dsimp [N]; push_cast; ring
  simp_rw [hcast_N]
  rw [Real.dist_eq, h_decomp, ← Finset.sum_sub_distrib]
  have hterm_le : ∀ j ∈ Finset.range N,
      |(a / (N : ℝ)) * g (pts j) - ∫ r in (pts j)..(pts (j + 1)), g r| ≤
        (ε / (2 * a)) * (a / (N : ℝ)) := by
    intro j hj
    have hj_lt : j < N := Finset.mem_range.mp hj
    have hstep : pts (j + 1) - pts j = a / (N : ℝ) := by
      dsimp [pts]; push_cast; ring
    have hconst_int : (a / (N : ℝ)) * g (pts j) =
        ∫ _ in (pts j)..(pts (j + 1)), g (pts j) := by
      rw [intervalIntegral.integral_const, hstep, smul_eq_mul]
    rw [hconst_int, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hg.intervalIntegrable (μ := volume) _ _)]
    have hpts_le : pts j ≤ pts (j + 1) := by linarith [div_pos ha hN_pos]
    have hpt_diff : ∀ r ∈ uIoc (pts j) (pts (j + 1)), ‖g (pts j) - g r‖ ≤ ε / (2 * a) := by
      intro r hr
      rw [uIoc_of_le hpts_le] at hr
      have hj_mem : pts j ∈ Icc 0 a := by
        dsimp [pts]
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ hN_pos]
        have : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj_lt.le
        nlinarith
      have hr_mem : r ∈ Icc 0 a := by
        refine ⟨hj_mem.1.trans hr.1.le, hr.2.trans ?_⟩
        dsimp [pts]
        rw [div_le_iff₀ hN_pos]
        have : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj_lt
        nlinarith
      have hdist_lt : dist (pts j) r < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hr.1)]
        linarith [hr.2, hstep, haN_lt]
      exact (hδ (pts j) hj_mem r hr_mem hdist_lt).le
    calc |∫ r in (pts j)..(pts (j + 1)), (g (pts j) - g r)|
        ≤ (ε / (2 * a)) * |pts (j + 1) - pts j| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_of_norm_le_const hpt_diff
      _ = (ε / (2 * a)) * (a / (N : ℝ)) := by
          rw [hstep, abs_of_pos (div_pos ha hN_pos)]
  calc |∑ j ∈ Finset.range N,
          ((a / (N : ℝ)) * g (pts j) - ∫ r in (pts j)..(pts (j + 1)), g r)|
      ≤ ∑ j ∈ Finset.range N,
          |(a / (N : ℝ)) * g (pts j) - ∫ r in (pts j)..(pts (j + 1)), g r| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range N, (ε / (2 * a)) * (a / (N : ℝ)) := Finset.sum_le_sum hterm_le
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [ha.ne', hN_pos.ne']
    _ < ε := half_lt_self hε

private lemma integral_exp_neg_brownian_sq_eq
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {a : ℝ} (ha : 0 < a) {ψ h β : ℝ → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hψ_nn : ∀ y, 0 ≤ ψ y)
    (hh_ge_one : ∀ y, 1 ≤ h y)
    (hβ_cd2 : ContDiff ℝ 2 β)
    (hβ_ric : ∀ y, deriv β y + 2 * (β y) ^ 2 = ψ y)
    (hβ_np : ∀ y, β y ≤ 0) (hβ_a : β a = 0)
    (hβ_int : ∀ y, ∫ s in (0 : ℝ)..y, β s = (1 / 2) * (Real.log (h y) - Real.log (h 0)))
    (hβ_exp_a : Real.exp (-∫ s in (0 : ℝ)..a, β s) = Real.sqrt (h 0))
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsBrownianReal W P') :
    Tendsto (fun k : ℕ ↦ ∫ ω', riemannExpFunctional a ψ k (W · ω') ∂P')
      atTop (𝓝 (1 / Real.sqrt (h 0))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨W', hW'_bm, hW'_cont, hW'_zero, hW'_meas, hWW'⟩ := hW.exists_clean_modification
  let hsm : ∀ t, StronglyMeasurable (W' t) := fun t ↦ (hW'_meas t).stronglyMeasurable
  let ℱ := Filtration.natural W' hsm
  have hWf : IsFilteredPreBrownianReal ℱ W' P' :=
    hW'_bm.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hsm
  have hWp : IsStronglyPredictable ℱ W' :=
    (Filtration.stronglyAdapted_natural hsm).isStronglyPredictable_of_continuous hW'_cont
  have hW_ito : IsItoProcess ℱ W' P' W' 0 1 :=
    IsItoProcess.of_brownian hWf (.of_forall hW'_cont) hWp
  have hWsq : IsItoProcess ℱ W' P' (fun t ω ↦ (W' t ω) ^ 2)
      (fun _ _ ↦ 1) (fun t ω ↦ 2 * W' t ω) := by
    convert hW_ito.sq using 1 <;> (ext t ω; dsimp; ring)
  have hβ_ito : IsItoProcess ℱ W' P' (fun t _ ↦ β (t : ℝ)) (fun t _ ↦ deriv β (t : ℝ)) 0 :=
    IsItoProcess.deterministic_of_contDiff hWf (.of_forall hW'_cont) (hβ_cd2.of_le one_le_two)
  have hprod := hβ_ito.mul_process hWsq
  let f_int : ℝ≥0 → Ω' → ℝ := fun s ω ↦ ψ (s : ℝ) * (W' s ω) ^ 2 + β (s : ℝ)
  have hf_adap : StronglyAdapted ℱ f_int := fun s ↦
    ((stronglyMeasurable_const.mul ((hW_ito.stronglyAdapted_X s).pow 2)).add
      stronglyMeasurable_const)
  have hf_cont (ω : Ω') : Continuous (fun s ↦ f_int s ω) :=
    ((hψ_cd.continuous.comp NNReal.continuous_coe).mul ((hW'_cont ω).pow 2)).add
      (hβ_cd2.continuous.comp NNReal.continuous_coe)
  have hA1 := IsItoProcess.timeIntegral_of_continuous hWf (.of_forall hW'_cont) hf_adap hf_cont
  let U : ℝ≥0 → Ω' → ℝ := fun t ω ↦
    β (t : ℝ) * (W' t ω) ^ 2 - ∫ s in Ioc 0 t, f_int s ω ∂nnvolume
  have hU_ito : IsItoProcess ℱ W' P' U
      (fun t ω ↦ -2 * (β (t : ℝ)) ^ 2 * (W' t ω) ^ 2)
      (fun t ω ↦ 2 * β (t : ℝ) * W' t ω) := by
    convert hprod.sub_process hA1 using 1
    · ext t ω
      have hric := hβ_ric (t : ℝ)
      simp only [Pi.zero_apply]
      dsimp [f_int]
      rw [← hric]
      ring
    · ext t ω; simp only [Pi.zero_apply]; ring
  let N_proc : ℝ≥0 → Ω' → ℝ := fun t ω ↦ Real.exp (U t ω)
  have hN_ito : IsItoProcess ℱ W' P' N_proc 0
      (fun t ω ↦ N_proc t ω * (2 * β (t : ℝ) * W' t ω)) := by
    have hcomp := hU_ito.comp_contDiff Real.contDiff_exp
    have hd2 : deriv (deriv Real.exp) = Real.exp := by rw [Real.deriv_exp, Real.deriv_exp]
    convert hcomp using 1
    · ext t ω; rw [hd2, Real.deriv_exp]; dsimp [N_proc]; ring
    · ext t ω; rw [Real.deriv_exp]
  let a_nn : ℝ≥0 := a.toNNReal
  have ha_coe : (a_nn : ℝ) = a := Real.coe_toNNReal a ha.le
  let τ_a : Ω' → WithTop ℝ≥0 := fun _ ↦ (a_nn : WithTop ℝ≥0)
  let N_stop : ℝ≥0 → Ω' → ℝ := MeasureTheory.stoppedProcess N_proc τ_a
  have hN_stop_ito : IsItoProcess ℱ W' P' N_stop 0
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ_a ω then
        N_proc t ω * (2 * β (t : ℝ) * W' t ω) else 0) := by
    convert hN_ito.stoppedProcess (isStoppingTime_const ℱ a_nn) using 1
    ext t ω; simp only [Pi.zero_apply, ite_self]
  have hh0_pos : 0 < h 0 := lt_of_lt_of_le zero_lt_one (hh_ge_one 0)
  have hN_bdd_at (s : ℝ≥0) (ω : Ω') : |N_proc s ω| ≤ Real.sqrt (h 0) := by
    dsimp [N_proc]
    rw [abs_of_pos (Real.exp_pos _)]
    have h1 : β (s : ℝ) * (W' s ω) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hβ_np _) (sq_nonneg _)
    have hi1 : IntegrableOn (fun u : ℝ≥0 ↦ ψ (u : ℝ) * (W' u ω) ^ 2) (Ioc 0 s) nnvolume :=
      integrableOn_Ioc_nnvolume_of_continuous
        ((hψ_cd.continuous.comp NNReal.continuous_coe).mul ((hW'_cont ω).pow 2)) s
    have hi2 : IntegrableOn (fun u : ℝ≥0 ↦ β (u : ℝ)) (Ioc 0 s) nnvolume :=
      integrableOn_Ioc_nnvolume_of_continuous (hβ_cd2.continuous.comp NNReal.continuous_coe) s
    have hsplit : ∫ u in Ioc 0 s, f_int u ω ∂nnvolume =
        (∫ u in Ioc 0 s, ψ (u : ℝ) * (W' u ω) ^ 2 ∂nnvolume) +
        (∫ u in Ioc 0 s, β (u : ℝ) ∂nnvolume) := integral_add hi1 hi2
    have hψ_int_nn : 0 ≤ ∫ u in Ioc 0 s, ψ (u : ℝ) * (W' u ω) ^ 2 ∂nnvolume :=
      integral_nonneg fun u ↦ mul_nonneg (hψ_nn _) (sq_nonneg _)
    have hβ_s : ∫ u in Ioc 0 s, β (u : ℝ) ∂nnvolume =
        (1 / 2) * (Real.log (h (s : ℝ)) - Real.log (h 0)) := by
      rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral (g := fun u : ℝ≥0 ↦ β (u : ℝ)) s]
      have hcongr : ∀ r ∈ uIcc (0 : ℝ) (s : ℝ), β (r.toNNReal : ℝ) = β r := by
        intro r hr; rw [uIcc_of_le s.coe_nonneg] at hr; rw [Real.coe_toNNReal r hr.1]
      rw [intervalIntegral.integral_congr hcongr, hβ_int (s : ℝ)]
    have hlog_hs_nn : 0 ≤ Real.log (h (s : ℝ)) := Real.log_nonneg (hh_ge_one _)
    have hU_le : U s ω ≤ (1 / 2) * Real.log (h 0) := by
      dsimp [U]; linarith
    calc Real.exp (U s ω)
        ≤ Real.exp ((1 / 2) * Real.log (h 0)) := Real.exp_le_exp.mpr hU_le
      _ = Real.sqrt (h 0) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hh0_pos]; congr 1; ring
  have hN_stop_bdd (t : ℝ≥0) (ω : Ω') : |N_stop t ω| ≤ Real.sqrt (h 0) := by
    by_cases hle : (t : WithTop ℝ≥0) ≤ τ_a ω
    · rw [show N_stop t ω = MeasureTheory.stoppedProcess N_proc τ_a t ω from rfl,
        stoppedProcess_eq_of_le hle]
      exact hN_bdd_at t ω
    · rw [show N_stop t ω = MeasureTheory.stoppedProcess N_proc τ_a t ω from rfl,
        stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]
      exact hN_bdd_at _ ω
  have hN0 (ω : Ω') : N_stop 0 ω = 1 := by
    have hle0 : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ_a ω := WithTop.coe_le_coe.mpr zero_le
    rw [show N_stop 0 ω = MeasureTheory.stoppedProcess N_proc τ_a 0 ω from rfl,
      stoppedProcess_eq_of_le hle0]
    dsimp [N_proc, U]
    rw [hW'_zero ω, zero_pow two_ne_zero, mul_zero, Ioc_self, Measure.restrict_empty,
      integral_zero_measure, sub_zero, Real.exp_zero]
  have hNa_eq : ∫ ω', N_proc a_nn ω' ∂P' = 1 := by
    have h1 := (hN_stop_ito.integral_eq_integral_zero_of_bdd hN_stop_bdd a_nn).2
    have heq_a : N_stop a_nn = N_proc a_nn := funext fun ω ↦ by
      have hle_a : (a_nn : WithTop ℝ≥0) ≤ τ_a ω := le_rfl
      rw [show N_stop a_nn ω = MeasureTheory.stoppedProcess N_proc τ_a a_nn ω from rfl,
        stoppedProcess_eq_of_le hle_a]
    rw [heq_a] at h1
    rw [h1]
    simp_rw [hN0]
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hNa_factor (ω : Ω') : N_proc a_nn ω =
      Real.sqrt (h 0) * Real.exp (-(∫ r in (0 : ℝ)..a, ψ r * (W' r.toNNReal ω) ^ 2)) := by
    have hi1 : IntegrableOn (fun u : ℝ≥0 ↦ ψ (u : ℝ) * (W' u ω) ^ 2) (Ioc 0 a_nn) nnvolume :=
      integrableOn_Ioc_nnvolume_of_continuous
        ((hψ_cd.continuous.comp NNReal.continuous_coe).mul ((hW'_cont ω).pow 2)) a_nn
    have hi2 : IntegrableOn (fun u : ℝ≥0 ↦ β (u : ℝ)) (Ioc 0 a_nn) nnvolume :=
      integrableOn_Ioc_nnvolume_of_continuous (hβ_cd2.continuous.comp NNReal.continuous_coe) a_nn
    have hsplit : ∫ u in Ioc 0 a_nn, f_int u ω ∂nnvolume =
        (∫ u in Ioc 0 a_nn, ψ (u : ℝ) * (W' u ω) ^ 2 ∂nnvolume) +
        (∫ u in Ioc 0 a_nn, β (u : ℝ) ∂nnvolume) := integral_add hi1 hi2
    have hψ_conv : ∫ u in Ioc 0 a_nn, ψ (u : ℝ) * (W' u ω) ^ 2 ∂nnvolume =
        ∫ r in (0 : ℝ)..a, ψ r * (W' r.toNNReal ω) ^ 2 := by
      rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral
        (g := fun u : ℝ≥0 ↦ ψ (u : ℝ) * (W' u ω) ^ 2) a_nn, ha_coe]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le ha.le] at hr
      rw [Real.coe_toNNReal r hr.1]
    have hβ_conv : ∫ u in Ioc 0 a_nn, β (u : ℝ) ∂nnvolume = ∫ r in (0 : ℝ)..a, β r := by
      rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral (g := fun u : ℝ≥0 ↦ β (u : ℝ)) a_nn, ha_coe]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le ha.le] at hr
      rw [Real.coe_toNNReal r hr.1]
    dsimp [N_proc, U]
    rw [ha_coe, hβ_a, zero_mul, zero_sub, hsplit, hψ_conv, hβ_conv, neg_add_rev,
      Real.exp_add, hβ_exp_a, mul_comm]
  have hInt_W' : ∫ ω', Real.exp (-(∫ r in (0 : ℝ)..a, ψ r * (W' r.toNNReal ω') ^ 2)) ∂P' =
      1 / Real.sqrt (h 0) := by
    have hsqrt_pos : 0 < Real.sqrt (h 0) := Real.sqrt_pos.mpr hh0_pos
    have hmul_eq : Real.sqrt (h 0) *
        (∫ ω', Real.exp (-(∫ r in (0 : ℝ)..a, ψ r * (W' r.toNNReal ω') ^ 2)) ∂P') = 1 := by
      rw [← integral_const_mul]
      simpa only [← hNa_factor] using hNa_eq
    exact eq_div_of_mul_eq hsqrt_pos.ne' (by linarith)
  have hΦ_aem (k : ℕ) :
      AEStronglyMeasurable (fun ω' ↦ riemannExpFunctional a ψ k (W · ω')) P' :=
    aestronglyMeasurable_riemannExpFunctional hW k
  have hΦ_bdd (k : ℕ) : ∀ᵐ ω' ∂P', ‖riemannExpFunctional a ψ k (W · ω')‖ ≤ (1 : ℝ) :=
    .of_forall fun ω' ↦ by
      obtain ⟨h0, h1⟩ := riemannExpFunctional_bounds ha.le hψ_nn k (W · ω')
      rwa [Real.norm_of_nonneg h0]
  have hΦ_pt : ∀ᵐ ω' ∂P', Tendsto (fun k ↦ riemannExpFunctional a ψ k (W · ω')) atTop
      (𝓝 (Real.exp (-(∫ r in (0 : ℝ)..a, ψ r * (W' r.toNNReal ω') ^ 2)))) := by
    filter_upwards [hWW'] with ω' hω'
    have hcongr_k (k : ℕ) : riemannExpFunctional a ψ k (W · ω') =
        riemannExpFunctional a ψ k (W' · ω') := by
      unfold riemannExpFunctional; simp_rw [hω']
    simp_rw [hcongr_k]
    unfold riemannExpFunctional
    have hg_cont : Continuous (fun r : ℝ ↦ ψ r * (W' r.toNNReal ω') ^ 2) :=
      hψ_cd.continuous.mul (((hW'_cont ω').comp continuous_real_toNNReal).pow 2)
    exact (Real.continuous_exp.tendsto _).comp
      (tendsto_riemannSum_intervalIntegral ha hg_cont).neg
  rw [← hInt_W']
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hΦ_aem
    (integrable_const 1) hΦ_bdd hΦ_pt

private lemma ae_planarSquaredNormPath_nonneg_and_zero
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {a : ℝ} (ha : 0 ≤ a) {W₁ W₂ : ℝ≥0 → Ω' → ℝ}
    (hW₁ : IsBrownianReal W₁ P') (hW₂ : IsBrownianReal W₂ P') :
    (∀ᵐ f ∂(P'.map (planarSquaredNormPath a W₁ W₂)), ∀ x : Icc (0 : ℝ) a, 0 ≤ f x) ∧
    (∀ᵐ f ∂(P'.map (planarSquaredNormPath a W₁ W₂)), f ⟨0, ⟨le_rfl, ha⟩⟩ = 0) := by
  have := (hW₁.hasLaw_eval 0).isProbabilityMeasure
  have hae_nn_P' : ∀ᵐ ω' ∂P', ∀ x : Icc (0 : ℝ) a,
      0 ≤ planarSquaredNormPath a W₁ W₂ ω' x := by
    filter_upwards [planarSquaredNormPath_apply_ae (a := a) hW₁ hW₂] with ω' hpath x
    rw [hpath x]; positivity
  have hae_zero_P' : ∀ᵐ ω' ∂P',
      planarSquaredNormPath a W₁ W₂ ω' ⟨0, ⟨le_rfl, ha⟩⟩ = 0 := by
    filter_upwards [planarSquaredNormPath_apply_ae (a := a) hW₁ hW₂,
      hW₁.eval_zero_ae_eq_zero, hW₂.eval_zero_ae_eq_zero] with ω' hpath h0₁ h0₂
    rw [hpath ⟨0, ⟨le_rfl, ha⟩⟩]
    simp [h0₁, h0₂]
  have hms_zero : MeasurableSet {f : C(Icc (0 : ℝ) a, ℝ) | f ⟨0, ⟨le_rfl, ha⟩⟩ = 0} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const
  exact ⟨(ae_map_iff (aemeasurable_planarSquaredNormPath hW₁ hW₂)
      measurableSet_nonneg_Icc).mpr hae_nn_P',
    (ae_map_iff (aemeasurable_planarSquaredNormPath hW₁ hW₂) hms_zero).mpr hae_zero_P'⟩

private lemma integral_exp_neg_pathPotential_planarSquaredNormPath
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {a : ℝ} (ha : 0 < a) {ψ h β : ℝ → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hψ_nn : ∀ y, 0 ≤ ψ y)
    (hh_ge_one : ∀ y, 1 ≤ h y)
    (hβ_cd2 : ContDiff ℝ 2 β)
    (hβ_ric : ∀ y, deriv β y + 2 * (β y) ^ 2 = ψ y)
    (hβ_np : ∀ y, β y ≤ 0) (hβ_a : β a = 0)
    (hβ_int : ∀ y, ∫ s in (0 : ℝ)..y, β s = (1 / 2) * (Real.log (h y) - Real.log (h 0)))
    (hβ_exp_a : Real.exp (-∫ s in (0 : ℝ)..a, β s) = Real.sqrt (h 0))
    {W₁ W₂ : ℝ≥0 → Ω' → ℝ}
    (hW₁ : IsBrownianReal W₁ P') (hW₂ : IsBrownianReal W₂ P')
    (hInd : IndepFun (fun ω t ↦ W₁ t ω) (fun ω t ↦ W₂ t ω) P') :
    ∫ f, Real.exp (-pathPotential a ha.le ψ f) ∂(P'.map (planarSquaredNormPath a W₁ W₂)) =
      1 / h 0 := by
  have := (hW₁.hasLaw_eval 0).isProbabilityMeasure
  have hcont_exp : Continuous (fun f : C(Icc (0 : ℝ) a, ℝ) ↦
      Real.exp (-pathPotential a ha.le ψ f)) :=
    Real.continuous_exp.comp (continuous_pathPotential ha.le hψ_cd.continuous).neg
  rw [integral_map (aemeasurable_planarSquaredNormPath hW₁ hW₂)
    hcont_exp.measurable.aestronglyMeasurable]
  have hlim₁ := integral_exp_neg_brownian_sq_eq ha hψ_cd hψ_nn hh_ge_one
    hβ_cd2 hβ_ric hβ_np hβ_a hβ_int hβ_exp_a hW₁
  have hlim₂ := integral_exp_neg_brownian_sq_eq ha hψ_cd hψ_nn hh_ge_one
    hβ_cd2 hβ_ric hβ_np hβ_a hβ_int hβ_exp_a hW₂
  have hae₁ (k : ℕ) :
      AEStronglyMeasurable (fun ω' ↦ riemannExpFunctional a ψ k (W₁ · ω')) P' :=
    aestronglyMeasurable_riemannExpFunctional hW₁ k
  have hae₂ (k : ℕ) :
      AEStronglyMeasurable (fun ω' ↦ riemannExpFunctional a ψ k (W₂ · ω')) P' :=
    aestronglyMeasurable_riemannExpFunctional hW₂ k
  have hprod_eq (k : ℕ) :
      ∫ ω', riemannExpFunctional a ψ k (W₁ · ω') *
          riemannExpFunctional a ψ k (W₂ · ω') ∂P' =
        (∫ ω', riemannExpFunctional a ψ k (W₁ · ω') ∂P') *
          (∫ ω', riemannExpFunctional a ψ k (W₂ · ω') ∂P') :=
    IndepFun.integral_fun_mul_eq_mul_integral
      (hInd.comp (measurable_riemannExpFunctional k) (measurable_riemannExpFunctional k))
      (hae₁ k) (hae₂ k)
  have hlhs_lim : Tendsto (fun k : ℕ ↦ ∫ ω',
      riemannExpFunctional a ψ k (W₁ · ω') * riemannExpFunctional a ψ k (W₂ · ω') ∂P') atTop
      (𝓝 (∫ ω', Real.exp (-pathPotential a ha.le ψ (planarSquaredNormPath a W₁ W₂ ω')) ∂P')) := by
    have hbdd_prod (k : ℕ) : ∀ᵐ ω' ∂P',
        ‖riemannExpFunctional a ψ k (W₁ · ω') * riemannExpFunctional a ψ k (W₂ · ω')‖ ≤
          (1 : ℝ) := .of_forall fun ω' ↦ by
      obtain ⟨h10, h11⟩ := riemannExpFunctional_bounds ha.le hψ_nn k (W₁ · ω')
      obtain ⟨h20, h21⟩ := riemannExpFunctional_bounds ha.le hψ_nn k (W₂ · ω')
      rw [Real.norm_of_nonneg (mul_nonneg h10 h20)]
      nlinarith
    have hpt_prod : ∀ᵐ ω' ∂P', Tendsto
        (fun k ↦ riemannExpFunctional a ψ k (W₁ · ω') * riemannExpFunctional a ψ k (W₂ · ω'))
        atTop (𝓝 (Real.exp (-pathPotential a ha.le ψ (planarSquaredNormPath a W₁ W₂ ω')))) := by
      filter_upwards [hW₁.cont, hW₂.cont, planarSquaredNormPath_apply_ae (a := a) hW₁ hW₂]
        with ω' hc₁ hc₂ hpath
      have hcomb (k : ℕ) :
          riemannExpFunctional a ψ k (W₁ · ω') * riemannExpFunctional a ψ k (W₂ · ω') =
          Real.exp (-(∑ j ∈ Finset.range (k + 1),
            (a / ((k : ℝ) + 1)) * (ψ ((j : ℝ) * a / ((k : ℝ) + 1)) *
              ((W₁ (((j : ℝ) * a / ((k : ℝ) + 1)).toNNReal) ω') ^ 2 +
                (W₂ (((j : ℝ) * a / ((k : ℝ) + 1)).toNNReal) ω') ^ 2)))) := by
        unfold riemannExpFunctional
        rw [← Real.exp_add, ← neg_add, ← Finset.sum_add_distrib]
        congr 2
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hcomb]
      let g_sum (r : ℝ) : ℝ := ψ r * ((W₁ r.toNNReal ω') ^ 2 + (W₂ r.toNNReal ω') ^ 2)
      have hg_cont : Continuous g_sum :=
        hψ_cd.continuous.mul
          ((((hc₁.comp continuous_real_toNNReal).pow 2).add
            ((hc₂.comp continuous_real_toNNReal).pow 2)))
      have hint_eq : ∫ r in (0 : ℝ)..a, g_sum r =
          pathPotential a ha.le ψ (planarSquaredNormPath a W₁ W₂ ω') := by
        dsimp [pathPotential, g_sum]
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le ha.le] at hr
        rw [clampIcc_of_mem ha.le hr, hpath ⟨r, hr⟩]
      rw [← hint_eq]
      exact (Real.continuous_exp.tendsto _).comp
        (tendsto_riemannSum_intervalIntegral ha hg_cont).neg
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (hae₁ k).mul (hae₂ k)) (integrable_const 1) hbdd_prod hpt_prod
  have hrhs_lim : Tendsto (fun k : ℕ ↦
      (∫ ω', riemannExpFunctional a ψ k (W₁ · ω') ∂P') *
        (∫ ω', riemannExpFunctional a ψ k (W₂ · ω') ∂P')) atTop (𝓝 (1 / h 0)) := by
    have hh0_pos : 0 < h 0 := lt_of_lt_of_le zero_lt_one (hh_ge_one 0)
    have hsq : (1 / Real.sqrt (h 0)) * (1 / Real.sqrt (h 0)) = 1 / h 0 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hh0_pos.le]
    rw [← hsq]
    exact hlim₁.mul hlim₂
  exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun k ↦ (hprod_eq k).symm)

end SideB

/-! ### 4. One-Sided `C¹` Mollifier Approximation and Measure Equality on `C(Icc 0 a, ℝ)` -/

section MollifierAndUniqueness

private def mollifierUnit (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 0 else 30 * u ^ 2 * (1 - u) ^ 2

private def mollifierUnitDeriv (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 0 else 60 * u * (1 - u) * (1 - 2 * u)

private lemma mollifierUnit_nonneg (u : ℝ) : 0 ≤ mollifierUnit u := by
  dsimp [mollifierUnit]; split_ifs <;> positivity

private lemma mollifierUnit_eq_zero_of_notMem {u : ℝ} (hu : u ∉ Ioo (0 : ℝ) 1) :
    mollifierUnit u = 0 := by
  dsimp [mollifierUnit]
  by_cases h0 : u ≤ 0
  · rw [ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_left (by by_contra hlt; exact hu ⟨not_le.mp h0, not_le.mp hlt⟩)]

private lemma contDiff_one_mollifierUnit : ContDiff ℝ 1 mollifierUnit := by
  have hd_cont : Continuous mollifierUnitDeriv := by
    unfold mollifierUnitDeriv
    refine Continuous.if_le continuous_const ?_ continuous_id continuous_const fun u hu ↦ ?_
    · refine Continuous.if_le continuous_const (by continuity) continuous_const continuous_id
        fun v hv ↦ by subst hv; ring
    · subst hu; simp
  have h30_lim : Tendsto (fun t : ℝ ↦ 30 * |t|) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ 30 * |t|) (𝓝 0) (𝓝 (30 * |0|)) :=
      (continuous_abs.tendsto 0).const_mul 30
    rw [abs_zero, mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hderiv (u : ℝ) : HasDerivAt mollifierUnit (mollifierUnitDeriv u) u := by
    rcases lt_trichotomy u 0 with hlt0 | rfl | hgt0
    · have heq : mollifierUnit =ᶠ[𝓝 u] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds hlt0] with x hx using ite_eq_left hx.le
      rw [show mollifierUnitDeriv u = 0 from ite_eq_left hlt0.le]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq heq
    · rw [show mollifierUnitDeriv 0 = 0 from ite_eq_left le_rfl, hasDerivAt_iff_tendsto_slope_zero]
      refine squeeze_zero_norm (fun t ↦ ?_) h30_lim
      rw [Real.norm_eq_abs]
      by_cases ht0 : t = 0
      · subst ht0; simp [mollifierUnit]
      · have hm_le : |mollifierUnit t| ≤ 30 * t ^ 2 := by
          dsimp [mollifierUnit]
          split_ifs with h1 h2
          · rw [abs_zero]; positivity
          · rw [abs_zero]; positivity
          · rw [abs_of_nonneg (by positivity)]
            have h1u : (1 - t) ^ 2 ≤ 1 := by nlinarith [not_le.mp h1, not_le.mp h2]
            nlinarith
        calc |t⁻¹ • (mollifierUnit (0 + t) - mollifierUnit 0)|
            = |mollifierUnit t| / |t| := by
              rw [zero_add, show mollifierUnit 0 = 0 from ite_eq_left le_rfl, sub_zero,
                smul_eq_mul, abs_mul, abs_inv, div_eq_inv_mul]
          _ ≤ (30 * t ^ 2) / |t| := div_le_div_of_nonneg_right hm_le (abs_nonneg t)
          _ = 30 * |t| := by rw [← sq_abs t]; field_simp [abs_ne_zero.mpr ht0]
    · rcases lt_trichotomy u 1 with hlt1 | rfl | hgt1
      · have heq : mollifierUnit =ᶠ[𝓝 u] fun x ↦ 30 * x ^ 2 * (1 - x) ^ 2 := by
          filter_upwards [Ioo_mem_nhds hgt0 hlt1] with x hx
          dsimp [mollifierUnit]
          rw [ite_eq_right (not_le.mpr hx.1), ite_eq_right (not_le.mpr hx.2)]
        have hdu : mollifierUnitDeriv u = 60 * u * (1 - u) * (1 - 2 * u) := by
          dsimp [mollifierUnitDeriv]
          rw [ite_eq_right (not_le.mpr hgt0), ite_eq_right (not_le.mpr hlt1)]
        rw [hdu]
        have hp : (fun x : ℝ ↦ 30 * x ^ 2 * (1 - x) ^ 2) =
            fun x ↦ 30 * x ^ 2 - 60 * x ^ 3 + 30 * x ^ 4 := funext fun _ ↦ by ring
        have hpoly : HasDerivAt (fun x : ℝ ↦ 30 * x ^ 2 * (1 - x) ^ 2)
            (60 * u * (1 - u) * (1 - 2 * u)) u := by
          rw [hp]
          exact ((((hasDerivAt_pow 2 u).const_mul 30).sub
            ((hasDerivAt_pow 3 u).const_mul 60)).add
            ((hasDerivAt_pow 4 u).const_mul 30)).congr_deriv (by ring)
        exact hpoly.congr_of_eventuallyEq heq
      · rw [show mollifierUnitDeriv 1 = 0 by dsimp [mollifierUnitDeriv]; simp,
          hasDerivAt_iff_tendsto_slope_zero]
        refine squeeze_zero_norm (fun t ↦ ?_) h30_lim
        rw [Real.norm_eq_abs]
        by_cases ht0 : t = 0
        · subst ht0; simp [mollifierUnit]
        · have hm_le : |mollifierUnit (1 + t)| ≤ 30 * t ^ 2 := by
            dsimp [mollifierUnit]
            split_ifs with h1 h2
            · rw [abs_zero]; positivity
            · rw [abs_zero]; positivity
            · rw [abs_of_nonneg (by positivity), show (1 - (1 + t)) ^ 2 = t ^ 2 by ring]
              have hu2 : (1 + t) ^ 2 ≤ 1 := by nlinarith [not_le.mp h1, not_le.mp h2]
              nlinarith
          calc |t⁻¹ • (mollifierUnit (1 + t) - mollifierUnit 1)|
              = |mollifierUnit (1 + t)| / |t| := by
                rw [show mollifierUnit 1 = 0 by dsimp [mollifierUnit]; simp, sub_zero,
                  smul_eq_mul, abs_mul, abs_inv, div_eq_inv_mul]
            _ ≤ (30 * t ^ 2) / |t| := div_le_div_of_nonneg_right hm_le (abs_nonneg t)
            _ = 30 * |t| := by rw [← sq_abs t]; field_simp [abs_ne_zero.mpr ht0]
      · have heq : mollifierUnit =ᶠ[𝓝 u] fun _ ↦ 0 := by
          filter_upwards [Ioi_mem_nhds hgt1] with x hx
          dsimp [mollifierUnit]
          rw [ite_eq_right (not_le.mpr (zero_lt_one.trans hx)), ite_eq_left hx.le]
        have hd1 : mollifierUnitDeriv u = 0 := by
          dsimp [mollifierUnitDeriv]
          rw [ite_eq_right (not_le.mpr (zero_lt_one.trans hgt1)), ite_eq_left hgt1.le]
        rw [hd1]
        exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq heq
  exact contDiff_one_iff_deriv.mpr
    ⟨fun u ↦ (hderiv u).differentiableAt, (funext fun u ↦ (hderiv u).deriv) ▸ hd_cont⟩

private lemma intervalIntegral_mollifierUnit : ∫ u in (0 : ℝ)..1, mollifierUnit u = 1 := by
  have hcongr : ∀ u ∈ uIcc (0 : ℝ) 1,
      mollifierUnit u = 30 * u ^ 2 - 60 * u ^ 3 + 30 * u ^ 4 := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    dsimp [mollifierUnit]
    rcases eq_or_lt_of_le hu.1 with rfl | hpos
    · simp
    · rcases eq_or_lt_of_le hu.2 with rfl | hlt1
      · simp; ring
      · rw [ite_eq_right (not_le.mpr hpos), ite_eq_right (not_le.mpr hlt1)]; ring
  rw [intervalIntegral.integral_congr hcongr]
  let P_prim (u : ℝ) : ℝ := 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5
  have hP_deriv (u : ℝ) :
      HasDerivAt P_prim (30 * u ^ 2 - 60 * u ^ 3 + 30 * u ^ 4) u := by
    dsimp [P_prim]
    have hd := (((hasDerivAt_pow 3 u).const_mul 10).sub
      ((hasDerivAt_pow 4 u).const_mul 15)).add ((hasDerivAt_pow 5 u).const_mul 6)
    exact hd.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hP_deriv u)
    ((by continuity : Continuous fun u : ℝ ↦ 30 * u ^ 2 - 60 * u ^ 3 + 30 * u ^ 4)
      |>.intervalIntegrable (μ := volume) 0 1)]
  dsimp [P_prim]; norm_num

private def leftMollifier (δ x₀ y : ℝ) : ℝ :=
  (1 / δ) * mollifierUnit ((x₀ - y) / δ)

private lemma leftMollifier_props {a δ x₀ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ x₀) (hx₀_le : x₀ ≤ a) :
    ContDiff ℝ 1 (leftMollifier δ x₀) ∧
    (∀ y, 0 ≤ leftMollifier δ x₀ y) ∧
    (∀ y, y ∉ Ioo 0 a → leftMollifier δ x₀ y = 0) := by
  refine ⟨contDiff_const.mul (contDiff_one_mollifierUnit.comp
      ((contDiff_const.sub contDiff_id).div_const δ)),
    fun y ↦ mul_nonneg (by positivity) (mollifierUnit_nonneg _), fun y hy ↦ ?_⟩
  dsimp [leftMollifier]
  rw [mollifierUnit_eq_zero_of_notMem, mul_zero]
  intro hmem
  rw [mem_Ioo, lt_div_iff₀ hδ, div_lt_iff₀ hδ] at hmem
  exact hy ⟨by linarith, by linarith⟩

private lemma tendsto_pathPotential_leftMollifier {a : ℝ} (ha : 0 < a)
    {x₀ : Icc (0 : ℝ) a} (hx₀ : 0 < x₀.1) (f : C(Icc (0 : ℝ) a, ℝ)) :
    Tendsto (fun m : ℕ ↦ pathPotential a ha.le (leftMollifier (x₀.1 / ((m : ℝ) + 2)) x₀.1) f)
      atTop (𝓝 (f x₀)) := by
  let g (y : ℝ) : ℝ := f (clampIcc a ha.le y)
  have hg_cont : Continuous g := f.continuous.comp (continuous_clampIcc ha.le)
  have h_ident (m : ℕ) :
      pathPotential a ha.le (leftMollifier (x₀.1 / ((m : ℝ) + 2)) x₀.1) f =
        ∫ u in (0 : ℝ)..1, mollifierUnit u * g (x₀.1 - (x₀.1 / ((m : ℝ) + 2)) * u) := by
    let δ : ℝ := x₀.1 / ((m : ℝ) + 2)
    have hδ : 0 < δ := div_pos hx₀ (by positivity)
    have hδ_le : δ ≤ x₀.1 := div_le_self hx₀.le (by linarith)
    have h_int_cont : Continuous (fun y ↦ leftMollifier δ x₀.1 y * g y) :=
      (leftMollifier_props hδ hδ_le x₀.2.2).1.continuous.mul hg_cont
    dsimp [pathPotential]
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (h_int_cont.intervalIntegrable (μ := volume) 0 (x₀.1 - δ))
      (h_int_cont.intervalIntegrable (μ := volume) (x₀.1 - δ) a)).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (h_int_cont.intervalIntegrable (μ := volume) (x₀.1 - δ) x₀.1)
      (h_int_cont.intervalIntegrable (μ := volume) x₀.1 a)).symm
    have h0_left : ∫ y in (0 : ℝ)..(x₀.1 - δ), leftMollifier δ x₀.1 y * g y = 0 := by
      have hcongr : ∀ y ∈ uIcc (0 : ℝ) (x₀.1 - δ), leftMollifier δ x₀.1 y * g y = 0 := by
        intro y hy
        rw [uIcc_of_le (sub_nonneg.mpr hδ_le)] at hy
        dsimp [leftMollifier]
        rw [mollifierUnit_eq_zero_of_notMem, mul_zero, zero_mul]
        intro hm; rw [mem_Ioo, div_lt_iff₀ hδ] at hm; linarith [hy.2, hm.2]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    have h0_right : ∫ y in x₀.1..a, leftMollifier δ x₀.1 y * g y = 0 := by
      have hcongr : ∀ y ∈ uIcc x₀.1 a, leftMollifier δ x₀.1 y * g y = 0 := by
        intro y hy
        rw [uIcc_of_le x₀.2.2] at hy
        dsimp [leftMollifier]
        rw [mollifierUnit_eq_zero_of_notMem, mul_zero, zero_mul]
        intro hm; rw [mem_Ioo, lt_div_iff₀ hδ] at hm; linarith [hy.1, hm.1]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    change ∫ y in (0 : ℝ)..a, leftMollifier δ x₀.1 y * g y =
      ∫ u in (0 : ℝ)..1, mollifierUnit u * g (x₀.1 - δ * u)
    rw [hsplit1, hsplit2, h0_left, h0_right, zero_add, add_zero]
    let H (y : ℝ) : ℝ := mollifierUnit ((x₀.1 - y) / δ) * g y
    have hcomp := intervalIntegral.integral_comp_add_mul (f := H)
      (a := 0) (b := 1) (c := -δ) (neg_ne_zero.mpr hδ.ne') x₀.1
    have hcomp_lhs : (∫ u in (0 : ℝ)..1, H (x₀.1 + -δ * u)) =
        ∫ u in (0 : ℝ)..1, mollifierUnit u * g (x₀.1 - δ * u) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp [H]
      have harg : (x₀.1 - (x₀.1 + -δ * u)) / δ = u := by field_simp [hδ.ne']; ring
      have harg2 : x₀.1 + -δ * u = x₀.1 - δ * u := by ring
      rw [harg, harg2]
    rw [hcomp_lhs] at hcomp
    simp only [mul_zero, add_zero, mul_one, smul_eq_mul] at hcomp
    have hsym : ∫ y in x₀.1..(x₀.1 + -δ), H y = -(∫ y in (x₀.1 - δ)..x₀.1, H y) := by
      rw [show x₀.1 + -δ = x₀.1 - δ by ring, intervalIntegral.integral_symm]
    rw [hcomp, hsym]
    have hpull : (-δ)⁻¹ * -(∫ y in (x₀.1 - δ)..x₀.1, H y) =
        ∫ y in (x₀.1 - δ)..x₀.1, (1 / δ) * H y := by
      rw [intervalIntegral.integral_const_mul]
      field_simp [hδ.ne']
    rw [hpull]
    exact intervalIntegral.integral_congr fun y _ ↦ by dsimp [leftMollifier, H]; ring
  simp_rw [h_ident]
  have hunif : TendstoUniformlyOn
      (fun (m : ℕ) (u : ℝ) ↦ mollifierUnit u * g (x₀.1 - (x₀.1 / ((m : ℝ) + 2)) * u))
      (fun u ↦ mollifierUnit u * g x₀.1) atTop (uIcc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hg_uc : UniformContinuousOn g (Icc 0 a) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hg_uc
    obtain ⟨η, hη_pos, hη⟩ := hg_uc (ε / 31) (div_pos hε (by norm_num))
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (x₀.1 / η)
    filter_upwards [eventually_ge_atTop M₀] with m hm
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (mollifierUnit_nonneg u)]
    have hmoll_le : mollifierUnit u ≤ 30 := by
      dsimp [mollifierUnit]
      split_ifs with h1 h2
      · norm_num
      · norm_num
      · have hu1 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
        have hu2 : (1 - u) ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
        nlinarith [sq_nonneg u, sq_nonneg (1 - u)]
    have hδ_lt : x₀.1 / ((m : ℝ) + 2) < η := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : x₀.1 < (M₀ : ℝ) * η := (div_lt_iff₀ hη_pos).mp hM₀
      have h2 : (M₀ : ℝ) < (m : ℝ) + 2 := by linarith [(Nat.cast_le (α := ℝ)).mpr hm]
      nlinarith
    have hpt_mem : x₀.1 - (x₀.1 / ((m : ℝ) + 2)) * u ∈ Icc 0 a := by
      have hle_x : (x₀.1 / ((m : ℝ) + 2)) * u ≤ x₀.1 := by
        have h1 : x₀.1 / ((m : ℝ) + 2) ≤ x₀.1 := div_le_self hx₀.le (by linarith)
        nlinarith [hu.1, hu.2]
      have hnn_sub : 0 ≤ (x₀.1 / ((m : ℝ) + 2)) * u := mul_nonneg (by positivity) hu.1
      exact ⟨by linarith, by linarith [x₀.2.2]⟩
    have hdist_lt : dist x₀.1 (x₀.1 - (x₀.1 / ((m : ℝ) + 2)) * u) < η := by
      rw [Real.dist_eq, show x₀.1 - (x₀.1 - (x₀.1 / ((m : ℝ) + 2)) * u) =
          (x₀.1 / ((m : ℝ) + 2)) * u by ring, abs_of_nonneg (mul_nonneg (by positivity) hu.1)]
      exact (mul_le_of_le_one_right (by positivity) hu.2).trans_lt hδ_lt
    have hg_lt : |g x₀.1 - g (x₀.1 - (x₀.1 / ((m : ℝ) + 2)) * u)| < ε / 31 := by
      simpa [Real.dist_eq] using hη x₀.1 x₀.2 _ hpt_mem hdist_lt
    calc mollifierUnit u * |g x₀.1 - g (x₀.1 - (x₀.1 / ((m : ℝ) + 2)) * u)|
        ≤ 30 * (ε / 31) := mul_le_mul hmoll_le hg_lt.le (abs_nonneg _) (by positivity)
      _ < ε := by linarith
  have hcont_m (m : ℕ) : ContinuousOn
      (fun u : ℝ ↦ mollifierUnit u * g (x₀.1 - (x₀.1 / ((m : ℝ) + 2)) * u)) (uIcc 0 1) :=
    (Continuous.mul contDiff_one_mollifierUnit.continuous
      (hg_cont.comp (continuous_const.sub (continuous_const.mul continuous_id)))).continuousOn
  have hlim := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn (μ := volume)
    (.of_forall hcont_m) hunif
  have htarget : ∫ u in (0 : ℝ)..1, mollifierUnit u * g x₀.1 = f x₀ := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral_mollifierUnit, one_mul]
    dsimp [g]; rw [clampIcc_of_mem ha.le x₀.2]
  rwa [htarget] at hlim

/-- **Continuous-time First Ray–Knight Theorem for `0 < a`**: for standard 1D Brownian motion `B`
with displaced local time `L` of `a + B_t` stopped at `T = inf {t ≥ 0 : a + B_t = 0}` and
independent standard 1D Brownian motions `W₁, W₂`, the continuous paths
`stoppedLocalTimePath a ha.le B L` and `planarSquaredNormPath a W₁ W₂` have identical distribution
on `C(Icc (0 : ℝ) a, ℝ)`. -/
theorem first_ray_knight_of_pos.{u, v}
    {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {a : ℝ} (ha : 0 < a)
    {B : ℝ≥0 → Ω → ℝ} {L : Ω → ℝ → StieltjesFunction ℝ≥0}
    {W₁ W₂ : ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B P)
    (hL : IsBrownianLocalTime P (fun t ω ↦ a + B t ω) L)
    (hW₁ : IsBrownianReal W₁ P')
    (hW₂ : IsBrownianReal W₂ P')
    (hInd : IndepFun (fun ω t ↦ W₁ t ω) (fun ω t ↦ W₂ t ω) P') :
    P.map (stoppedLocalTimePath a ha.le B L) =
      P'.map (planarSquaredNormPath a W₁ W₂) := by
  classical
  have := hL.prob
  have := (hW₁.hasLaw_eval 0).isProbabilityMeasure
  let μ_L : Measure C(Icc (0 : ℝ) a, ℝ) := P.map (stoppedLocalTimePath a ha.le B L)
  let μ_Q : Measure C(Icc (0 : ℝ) a, ℝ) := P'.map (planarSquaredNormPath a W₁ W₂)
  have : IsProbabilityMeasure μ_L :=
    (Measure.isProbabilityMeasure_map_iff
      (hL.aemeasurable_stoppedLocalTimePath ha.le hB)).mpr inferInstance
  have : IsProbabilityMeasure μ_Q :=
    (Measure.isProbabilityMeasure_map_iff
      (aemeasurable_planarSquaredNormPath hW₁ hW₂)).mpr inferInstance
  obtain ⟨hae_L_nn, hae_L_0⟩ := ae_stoppedLocalTimePath_nonneg_and_zero ha.le hB hL
  obtain ⟨hae_Q_nn, hae_Q_0⟩ := ae_planarSquaredNormPath_nonneg_and_zero ha.le hW₁ hW₂
  have h_laplace : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → (∀ y, 0 ≤ ψ y) →
      (∀ y, y ∉ Ioo 0 a → ψ y = 0) →
      ∫ f, Real.exp (-pathPotential a ha.le ψ f) ∂μ_L =
        ∫ f, Real.exp (-pathPotential a ha.le ψ f) ∂μ_Q := by
    intro ψ hψ_cd hψ_nn hψ_supp
    obtain ⟨h, β, hh_cd2, hβ_cd2, hh_ode, hh_a, _, hh_ge_one, hh_le_zero,
      hβ_ric, hβ_np, hβ_a, hβ_int, hβ_exp_a⟩ :=
      exists_sturmLiouville_riccati ha hψ_cd hψ_nn hψ_supp
    rw [integral_exp_neg_pathPotential_stoppedLocalTimePath ha hψ_cd hψ_nn hψ_supp
        hh_cd2 hh_ode hh_a hh_ge_one hh_le_zero hB hL,
      integral_exp_neg_pathPotential_planarSquaredNormPath ha hψ_cd hψ_nn hh_ge_one
        hβ_cd2 hβ_ric hβ_np hβ_a hβ_int hβ_exp_a hW₁ hW₂ hInd]
  rw [MeasureTheory.Measure.eq_iff_forall_finset_map_evalFinset_eq]
  intro I
  have h_exp_sum : ∀ n : I → ℕ,
      ∫ f, Real.exp (-∑ i : I, (n i : ℝ) * f i.1) ∂μ_L =
        ∫ f, Real.exp (-∑ i : I, (n i : ℝ) * f i.1) ∂μ_Q := by
    intro n
    let ψ_m (m : ℕ) (y : ℝ) : ℝ :=
      ∑ i : I, if (0 : ℝ) < i.1.1 then
        (n i : ℝ) * leftMollifier (i.1.1 / ((m : ℝ) + 2)) i.1.1 y else 0
    have hterm_cd (m : ℕ) : ∀ s : Finset I, ContDiff ℝ 1 (fun y ↦ ∑ i ∈ s,
        if (0 : ℝ) < i.1.1 then
          (n i : ℝ) * leftMollifier (i.1.1 / ((m : ℝ) + 2)) i.1.1 y else 0) := by
      intro s
      refine Finset.induction_on s (by simpa using contDiff_const) fun i s hi ih ↦ ?_
      have heq : (fun y ↦ ∑ j ∈ insert i s,
          if (0 : ℝ) < j.1.1 then
            (n j : ℝ) * leftMollifier (j.1.1 / ((m : ℝ) + 2)) j.1.1 y else 0) =
          fun y ↦ (if (0 : ℝ) < i.1.1 then
            (n i : ℝ) * leftMollifier (i.1.1 / ((m : ℝ) + 2)) i.1.1 y else 0) +
            ∑ j ∈ s, if (0 : ℝ) < j.1.1 then
              (n j : ℝ) * leftMollifier (j.1.1 / ((m : ℝ) + 2)) j.1.1 y else 0 :=
        funext fun _ ↦ Finset.sum_insert hi
      rw [heq]
      refine ContDiff.add ?_ ih
      by_cases hpos : (0 : ℝ) < i.1.1
      · simp only [hpos, ↓reduceIte]
        exact contDiff_const.mul (leftMollifier_props (div_pos hpos (by positivity))
          (div_le_self hpos.le (by linarith)) i.1.2.2).1
      · simp only [hpos, ↓reduceIte]; exact contDiff_const
    have hψ_props (m : ℕ) :
        ContDiff ℝ 1 (ψ_m m) ∧ (∀ y, 0 ≤ ψ_m m y) ∧ (∀ y, y ∉ Ioo 0 a → ψ_m m y = 0) := by
      refine ⟨hterm_cd m Finset.univ, fun y ↦ Finset.sum_nonneg fun i _ ↦ ?_,
        fun y hy ↦ Finset.sum_eq_zero fun i _ ↦ ?_⟩
      · by_cases hpos : (0 : ℝ) < i.1.1
        · rw [ite_eq_left hpos]
          exact mul_nonneg (Nat.cast_nonneg _)
            ((leftMollifier_props (div_pos hpos (by positivity))
              (div_le_self hpos.le (by linarith)) i.1.2.2).2.1 y)
        · rw [ite_eq_right hpos]
      · by_cases hpos : (0 : ℝ) < i.1.1
        · rw [ite_eq_left hpos, (leftMollifier_props (div_pos hpos (by positivity))
            (div_le_self hpos.le (by linarith)) i.1.2.2).2.2 y hy, mul_zero]
        · rw [ite_eq_right hpos]
    have h_pot_lin (m : ℕ) (f : C(Icc (0 : ℝ) a, ℝ)) :
        pathPotential a ha.le (ψ_m m) f =
          ∑ i : I, if (0 : ℝ) < i.1.1 then
            (n i : ℝ) * pathPotential a ha.le
              (leftMollifier (i.1.1 / ((m : ℝ) + 2)) i.1.1) f else 0 := by
      have h_fin : ∀ s : Finset I,
          (∫ y in (0 : ℝ)..a, (∑ i ∈ s, if (0 : ℝ) < i.1.1 then
              (n i : ℝ) * leftMollifier (i.1.1 / ((m : ℝ) + 2)) i.1.1 y else 0) *
              f (clampIcc a ha.le y)) =
          ∑ i ∈ s, if (0 : ℝ) < i.1.1 then
            (n i : ℝ) * pathPotential a ha.le
              (leftMollifier (i.1.1 / ((m : ℝ) + 2)) i.1.1) f else 0 := by
        intro s
        refine Finset.induction_on s (by simp) fun i s hi ih ↦ ?_
        have h_cont_i : Continuous (fun y ↦ (if (0 : ℝ) < i.1.1 then
            (n i : ℝ) * leftMollifier (i.1.1 / ((m : ℝ) + 2)) i.1.1 y else 0) *
            f (clampIcc a ha.le y)) := by
          refine Continuous.mul ?_ (f.continuous.comp (continuous_clampIcc ha.le))
          by_cases hpos : (0 : ℝ) < i.1.1
          · simp only [hpos, ↓reduceIte]
            exact continuous_const.mul (leftMollifier_props (div_pos hpos (by positivity))
              (div_le_self hpos.le (by linarith)) i.1.2.2).1.continuous
          · simp only [hpos, ↓reduceIte]; exact continuous_const
        have h_cont_s : Continuous (fun y ↦ (∑ j ∈ s, if (0 : ℝ) < j.1.1 then
            (n j : ℝ) * leftMollifier (j.1.1 / ((m : ℝ) + 2)) j.1.1 y else 0) *
            f (clampIcc a ha.le y)) :=
          (hterm_cd m s).continuous.mul (f.continuous.comp (continuous_clampIcc ha.le))
        have hcongr : (∫ y in (0 : ℝ)..a, (∑ j ∈ insert i s, if (0 : ℝ) < j.1.1 then
            (n j : ℝ) * leftMollifier (j.1.1 / ((m : ℝ) + 2)) j.1.1 y else 0) *
            f (clampIcc a ha.le y)) =
            ∫ y in (0 : ℝ)..a, (((if (0 : ℝ) < i.1.1 then
              (n i : ℝ) * leftMollifier (i.1.1 / ((m : ℝ) + 2)) i.1.1 y else 0) *
              f (clampIcc a ha.le y)) +
            ((∑ j ∈ s, if (0 : ℝ) < j.1.1 then
              (n j : ℝ) * leftMollifier (j.1.1 / ((m : ℝ) + 2)) j.1.1 y else 0) *
              f (clampIcc a ha.le y))) :=
          intervalIntegral.integral_congr fun y _ ↦ by rw [Finset.sum_insert hi, add_mul]
        rw [hcongr, intervalIntegral.integral_add (h_cont_i.intervalIntegrable (μ := volume) 0 a)
          (h_cont_s.intervalIntegrable (μ := volume) 0 a), ih, Finset.sum_insert hi]
        congr 1
        by_cases hpos : (0 : ℝ) < i.1.1
        · simp only [hpos, ↓reduceIte, pathPotential]
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun y _ ↦ by ring
        · simp [hpos]
      exact h_fin Finset.univ
    have h_dct : ∀ (μ : Measure C(Icc (0 : ℝ) a, ℝ)) [IsProbabilityMeasure μ],
        (∀ᵐ f ∂μ, ∀ x : Icc (0 : ℝ) a, 0 ≤ f x) →
        (∀ᵐ f ∂μ, f ⟨0, ⟨le_rfl, ha.le⟩⟩ = 0) →
        Tendsto (fun m : ℕ ↦ ∫ f, Real.exp (-pathPotential a ha.le (ψ_m m) f) ∂μ) atTop
          (𝓝 (∫ f, Real.exp (-∑ i : I, (n i : ℝ) * f i.1) ∂μ)) := by
      intro μ _ hae_nn hae_0
      have hae_m (m : ℕ) :
          AEStronglyMeasurable (fun f ↦ Real.exp (-pathPotential a ha.le (ψ_m m) f)) μ :=
        (Real.continuous_exp.comp
          (continuous_pathPotential ha.le (hψ_props m).1.continuous).neg)
          |>.measurable.aestronglyMeasurable
      have hbdd_m (m : ℕ) :
          ∀ᵐ f ∂μ, ‖Real.exp (-pathPotential a ha.le (ψ_m m) f)‖ ≤ (1 : ℝ) := by
        filter_upwards [hae_nn] with f hf
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)
        exact intervalIntegral.integral_nonneg ha.le fun y _ ↦
          mul_nonneg ((hψ_props m).2.1 y) (hf _)
      have hpt_m : ∀ᵐ f ∂μ, Tendsto (fun m : ℕ ↦ Real.exp (-pathPotential a ha.le (ψ_m m) f))
          atTop (𝓝 (Real.exp (-∑ i : I, (n i : ℝ) * f i.1))) := by
        filter_upwards [hae_0] with f hf0
        simp_rw [h_pot_lin]
        refine (Real.continuous_exp.tendsto _).comp (Tendsto.neg ?_)
        have h_sum_s : ∀ s : Finset I, Tendsto (fun m : ℕ ↦ ∑ i ∈ s, if (0 : ℝ) < i.1.1 then
            (n i : ℝ) * pathPotential a ha.le
              (leftMollifier (i.1.1 / ((m : ℝ) + 2)) i.1.1) f else 0) atTop
            (𝓝 (∑ i ∈ s, (n i : ℝ) * f i.1)) := by
          intro s
          refine Finset.induction_on s (by simp) fun i s hi ih ↦ ?_
          simp_rw [Finset.sum_insert hi]
          refine Tendsto.add ?_ ih
          by_cases hpos : (0 : ℝ) < i.1.1
          · simp only [hpos, ↓reduceIte]
            exact (tendsto_pathPotential_leftMollifier ha hpos f).const_mul (n i : ℝ)
          · simp only [hpos, ↓reduceIte]
            have hi0 : i.1 = ⟨0, ⟨le_rfl, ha.le⟩⟩ :=
              Subtype.ext (le_antisymm (not_lt.mp hpos) i.1.2.1)
            rw [hi0, hf0, mul_zero]
            exact tendsto_const_nhds
        exact h_sum_s Finset.univ
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hae_m
        (integrable_const 1) hbdd_m hpt_m
    exact tendsto_nhds_unique (h_dct μ_L hae_L_nn hae_L_0)
      ((h_dct μ_Q hae_Q_nn hae_Q_0).congr fun m ↦
        (h_laplace (ψ_m m) (hψ_props m).1 (hψ_props m).2.1 (hψ_props m).2.2).symm)
  let ν_L : Measure (I → ℝ) := μ_L.map (ContinuousMap.evalFinset I)
  let ν_Q : Measure (I → ℝ) := μ_Q.map (ContinuousMap.evalFinset I)
  have hmeval : Measurable (ContinuousMap.evalFinset I : C(Icc (0 : ℝ) a, ℝ) → (I → ℝ)) :=
    (ContinuousMap.continuous_evalFinset I).measurable
  have : IsProbabilityMeasure ν_L :=
    (Measure.isProbabilityMeasure_map_iff hmeval.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ν_Q :=
    (Measure.isProbabilityMeasure_map_iff hmeval.aemeasurable).mpr inferInstance
  let g_exp : (I → ℝ) → (I → ℝ) := fun x i ↦ Real.exp (-x i)
  let g_inv : (I → ℝ) → (I → ℝ) := fun y i ↦ -Real.log (y i)
  have hg_exp : Measurable g_exp :=
    Measurable.of_eval fun i ↦ Real.continuous_exp.measurable.comp (measurable_pi_apply i).neg
  have hg_inv : Measurable g_inv :=
    Measurable.of_eval fun i ↦ (Real.measurable_log.comp (measurable_pi_apply i)).neg
  have hleft_inv : g_inv ∘ g_exp = id := by
    ext x i; simp [g_inv, g_exp, Real.log_exp]
  let K : Set (I → ℝ) := univ.pi fun _ ↦ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsupp_K : ∀ (μ : Measure C(Icc (0 : ℝ) a, ℝ)),
      (∀ᵐ f ∂μ, ∀ x : Icc (0 : ℝ) a, 0 ≤ f x) →
      ((μ.map (ContinuousMap.evalFinset I)).map g_exp) Kᶜ = 0 := by
    intro μ hae_nn
    rw [Measure.map_map hg_exp hmeval,
      Measure.map_apply (hg_exp.comp hmeval) hK.measurableSet.compl]
    have hnull : μ {f : C(Icc (0 : ℝ) a, ℝ) | ¬ ∀ x : Icc (0 : ℝ) a, 0 ≤ f x} = 0 :=
      ae_iff.mp hae_nn
    have hsub_compl : (g_exp ∘ ContinuousMap.evalFinset I) ⁻¹' Kᶜ ⊆
        {f : C(Icc (0 : ℝ) a, ℝ) | ¬ ∀ x : Icc (0 : ℝ) a, 0 ≤ f x} := fun f hf hnn ↦ hf fun i _ ↦ by
      simp only [Function.comp_apply, g_exp, ContinuousMap.evalFinset_apply]
      exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hnn i.1))⟩
    exact measure_mono_null hsub_compl hnull
  have hmap_eq : ν_L.map g_exp = ν_Q.map g_exp := by
    refine TauCeti.Measure.ext_of_forall_integral_monomial_eq_of_support hK
      (hsupp_K μ_L hae_L_nn) (hsupp_K μ_Q hae_Q_nn) fun n ↦ ?_
    have hmom_eq (μ : Measure C(Icc (0 : ℝ) a, ℝ)) :
        ∫ y, (∏ i : I, (y i) ^ (n i)) ∂((μ.map (ContinuousMap.evalFinset I)).map g_exp) =
          ∫ f, Real.exp (-∑ i : I, (n i : ℝ) * f i.1) ∂μ := by
      have hm_mon : Continuous (fun y : I → ℝ ↦ ∏ i : I, (y i) ^ (n i)) := by fun_prop
      rw [Measure.map_map hg_exp hmeval,
        integral_map (hg_exp.comp hmeval).aemeasurable hm_mon.measurable.aestronglyMeasurable]
      refine integral_congr_ae (.of_forall fun f ↦ ?_)
      simp only [Function.comp_apply, g_exp, ContinuousMap.evalFinset_apply]
      have hprod_exp : (∏ i : I, Real.exp (-f i.1) ^ (n i)) =
          Real.exp (∑ i : I, (n i : ℝ) * (-f i.1)) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Real.exp_nat_mul]
      rw [hprod_exp]
      congr 1
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmom_eq μ_L, hmom_eq μ_Q, h_exp_sum n]
  calc ν_L = ν_L.map (g_inv ∘ g_exp) := by rw [hleft_inv, Measure.map_id]
    _ = (ν_L.map g_exp).map g_inv := (Measure.map_map hg_inv hg_exp).symm
    _ = (ν_Q.map g_exp).map g_inv := by rw [hmap_eq]
    _ = ν_Q.map (g_inv ∘ g_exp) := Measure.map_map hg_inv hg_exp
    _ = ν_Q := by rw [hleft_inv, Measure.map_id]

end MollifierAndUniqueness

end ProbabilityTheory

end
end
