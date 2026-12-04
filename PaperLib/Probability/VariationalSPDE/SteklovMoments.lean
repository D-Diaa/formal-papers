module

public import PaperLib.Probability.VariationalSPDE.SteklovDrift
public import PaperLib.Probability.VariationalSPDE.SteklovInner

import Mathlib.Probability.Independence.Integration

/-!
# Steklov Moment, Fubini, and Elementary Integral Bounds

This module provides the foundational moment, Fubini, and elementary-integral infrastructure for
Steklov quadratic-variation and drift-square limits:

* `ProbabilityTheory.aestronglyMeasurable_setIntegral_Icc_of_continuousOn`: measurability of
  parameter-dependent Bochner integrals `ω ↦ ∫ r in [0, L], f r ω` for continuous-path
  measurable processes.
* `ProbabilityTheory.steklov_rectangle_integral_le`: deterministic Tonelli bound
  `h⁻¹ ∫_0^L (∫_r^{r + h} g s ds) dr ≤ ∫_0^{L + h} g s ds` for nonnegative integrable `g`.
* `ProbabilityTheory.integral_sq_steklov_brownian_prod_sub_le`: `L²` variance bound for
  coordinate Brownian Steklov quadratic-variation fluctuations.
* `ProbabilityTheory.integral_steklov_norm_sq_wiener_le`: `L¹(P)` upper bound for the Steklov
  quadratic variation of any cylindrical Hilbert–Schmidt Wiener integral.
* `ProbabilityTheory.isCylindricalHSWienerIntegral_cylindricalElemIntegral`: every elementary
  step integral satisfies `IsCylindricalHSWienerIntegral`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Finset
open scoped NNReal ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Section 1: Measurability of continuous-path Steklov integrals and Tonelli bound -/

section SteklovHelpers

/-- A parameter-dependent Bochner integral `ω ↦ ∫ r in [0, L], f r ω` is `AEStronglyMeasurable`
when each slice `f r` (`r ∈ [0, L]`) is strongly measurable and `r ↦ f r ω` is continuous on
`[0, L]` for `P`-almost every `ω`. -/
theorem aestronglyMeasurable_setIntegral_Icc_of_continuousOn
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L : ℝ} (hL : 0 < L) {f : ℝ → Ω → E}
    (hf_sm : ∀ r ∈ Set.Icc (0 : ℝ) L, StronglyMeasurable (f r))
    (hf_cont : ∀ᵐ ω ∂P, ContinuousOn (fun r ↦ f r ω) (Set.Icc 0 L)) :
    AEStronglyMeasurable (fun ω ↦ ∫ r in Set.Icc (0 : ℝ) L, f r ω) P := by
  let Δ (K : ℕ) : ℝ := L / ((K : ℝ) + 1)
  let RK (K : ℕ) (ω : Ω) : E :=
    Δ K • ∑ j ∈ Finset.range (K + 1), f ((j : ℝ) * Δ K) ω
  have hRK_sm (K : ℕ) : AEStronglyMeasurable (RK K) P := by
    refine (StronglyMeasurable.const_smul ?_ (Δ K)).aestronglyMeasurable
    refine Finset.stronglyMeasurable_fun_sum (Finset.range (K + 1)) fun j hj ↦ ?_
    have hj_le : (j : ℝ) ≤ (K : ℝ) + 1 := by
      have : j ≤ K + 1 := (Finset.mem_range.mp hj).le
      exact_mod_cast this
    have hmul_le : (j : ℝ) * Δ K ≤ L :=
      (mul_le_mul_of_nonneg_right hj_le (div_nonneg hL.le (by positivity))).trans_eq
        (mul_div_cancel₀ L (by positivity))
    exact hf_sm _ ⟨mul_nonneg (Nat.cast_nonneg j) (div_nonneg hL.le (by positivity)), hmul_le⟩
  have hIoo_ae : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) L)), r ∈ Set.Ioo (0 : ℝ) L := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
    have hsub : {r : ℝ | ¬r ∈ Set.Ioo (0 : ℝ) L} ∩ Set.Icc (0 : ℝ) L ⊆ ({0, L} : Set ℝ) := by
      rintro r ⟨hnot, h0, hL'⟩
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hnot
      rcases hnot with hle | hge
      · exact Or.inl (le_antisymm hle h0)
      · exact Or.inr (le_antisymm hL' hge)
    exact measure_mono_null hsub (((Set.finite_singleton L).insert 0).measure_zero volume)
  refine aestronglyMeasurable_of_tendsto_ae atTop hRK_sm ?_
  filter_upwards [hf_cont] with ω hω
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hω
  have hC_nn : 0 ≤ max C 0 := le_max_right _ _
  refine tendsto_leftRiemannSum_Icc_of_ae_continuous hL hC_nn
    (fun r hr ↦ (hC r hr).trans (le_max_left _ _)) ?_
  filter_upwards [hIoo_ae] with r hr
  exact (hω r ⟨hr.1.le, hr.2.le⟩).continuousAt (Icc_mem_nhds hr.1 hr.2)

/-- Deterministic Tonelli upper bound for moving-window averages on `[0, L]`:
`h⁻¹ ∫_0^L (∫_r^{r + h} g s ds) dr ≤ ∫_0^{L + h} g s ds`. -/
theorem steklov_rectangle_integral_le {L h : ℝ} (_hL : 0 ≤ L) (hh : 0 < h) {g : ℝ → ℝ}
    (hg_nn : ∀ s ∈ Set.Icc (0 : ℝ) (L + h), 0 ≤ g s)
    (hg_int : IntegrableOn g (Set.Icc (0 : ℝ) (L + h))) :
    IntegrableOn (fun r : ℝ ↦ ∫ s in Set.Icc r (r + h), g s) (Set.Icc 0 L) ∧
      h⁻¹ * ∫ r in Set.Icc (0 : ℝ) L, (∫ s in Set.Icc r (r + h), g s) ≤
        ∫ s in Set.Icc (0 : ℝ) (L + h), g s := by
  let g₀ : ℝ → ℝ := (Set.Icc (0 : ℝ) (L + h)).indicator g
  have hg₀_int : Integrable g₀ volume := (integrable_indicator_iff measurableSet_Icc).mpr hg_int
  have hg₀_nn (s : ℝ) : 0 ≤ g₀ s := by
    by_cases hs : s ∈ Set.Icc (0 : ℝ) (L + h)
    · simpa only [g₀, Set.indicator_of_mem hs] using hg_nn s hs
    · simp [g₀, Set.indicator_of_notMem hs]
  let μL : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) L)
  let μh : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) h)
  have hμL_fin : IsFiniteMeasure μL := ⟨by simp [μL, Real.volume_Icc]⟩
  have hμh_fin : IsFiniteMeasure μh := ⟨by simp [μh, Real.volume_Icc]⟩
  have hle_prod : μL.prod μh ≤ (volume : Measure ℝ).prod volume :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hG_sm : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ g₀ (z.1 + z.2)) (μL.prod μh) :=
    (hg₀_int.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_add (volume : Measure ℝ) volume)).mono_measure hle_prod
  have hG_int : Integrable (fun z : ℝ × ℝ ↦ g₀ (z.1 + z.2)) (μL.prod μh) := by
    rw [integrable_prod_iff' hG_sm]
    refine ⟨Eventually.of_forall fun u ↦
        ((measurePreserving_add_right (volume : Measure ℝ) u).integrable_comp_of_integrable
          hg₀_int).integrableOn, ?_⟩
    refine (integrable_const (∫ s : ℝ, g₀ s)).mono'
      (hG_sm.norm.prod_swap.integral_prod_right') (Eventually.of_forall fun u ↦ ?_)
    have hnn : 0 ≤ ∫ r, ‖g₀ (r + u)‖ ∂μL := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    have hrew : (fun r : ℝ ↦ ‖g₀ (r + u)‖) = fun r : ℝ ↦ g₀ (r + u) := by
      ext r; exact Real.norm_of_nonneg (hg₀_nn _)
    rw [hrew]
    have hmp := measurePreserving_add_right (volume : Measure ℝ) u
    refine (setIntegral_le_integral (hmp.integrable_comp_of_integrable hg₀_int)
      (Eventually.of_forall fun _ ↦ hg₀_nn _)).trans_eq ?_
    exact MeasurePreserving.integral_comp' (f := MeasurableEquiv.addRight u) hmp g₀
  have hinner_eq : (fun r : ℝ ↦ ∫ s in Set.Icc r (r + h), g s) =ᵐ[μL]
      fun r : ℝ ↦ ∫ u, g₀ (r + u) ∂μh := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : r ≤ r + h)]
    have hshift := intervalIntegral.integral_comp_add_left g r (a := 0) (b := h)
    rw [add_zero] at hshift
    rw [← hshift, intervalIntegral.integral_of_le hh.le, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
    have hru : r + u ∈ Set.Icc (0 : ℝ) (L + h) :=
      ⟨by linarith [hr.1, hu.1], by linarith [hr.2, hu.2]⟩
    simp only [g₀, Set.indicator_of_mem hru]
  refine ⟨hG_int.integral_prod_left.congr hinner_eq.symm, ?_⟩
  have hswap : ∫ r, (∫ s in Set.Icc r (r + h), g s) ∂μL =
      ∫ u, (∫ r, g₀ (r + u) ∂μL) ∂μh := by
    rw [integral_congr_ae hinner_eq, integral_integral_swap hG_int]
  have hbound : ∫ u, (∫ r, g₀ (r + u) ∂μL) ∂μh ≤ h * ∫ s in Set.Icc (0 : ℝ) (L + h), g s := by
    have hle_u (u : ℝ) : ∫ r, g₀ (r + u) ∂μL ≤ ∫ s in Set.Icc (0 : ℝ) (L + h), g s := by
      have hmp := measurePreserving_add_right (volume : Measure ℝ) u
      refine (setIntegral_le_integral (hmp.integrable_comp_of_integrable hg₀_int)
        (Eventually.of_forall fun _ ↦ hg₀_nn _)).trans_eq ?_
      exact (MeasurePreserving.integral_comp' (f := MeasurableEquiv.addRight u) hmp g₀).trans
        (integral_indicator measurableSet_Icc)
    have hmono := integral_mono hG_int.integral_prod_right
      (integrable_const (∫ s in Set.Icc (0 : ℝ) (L + h), g s)) hle_u
    simpa only [integral_const, μh, Measure.real_def, Measure.restrict_apply_univ,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hh.le, smul_eq_mul] using hmono
  calc h⁻¹ * ∫ r in Set.Icc (0 : ℝ) L, (∫ s in Set.Icc r (r + h), g s)
      = h⁻¹ * ∫ u, (∫ r, g₀ (r + u) ∂μL) ∂μh := by rw [hswap]
    _ ≤ h⁻¹ * (h * ∫ s in Set.Icc (0 : ℝ) (L + h), g s) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hh.le)
    _ = ∫ s in Set.Icc (0 : ℝ) (L + h), g s := by field_simp [hh.ne']

/-- `L¹`–`L²` Cauchy–Schwarz bound on a probability space: `∫ |Z| ≤ √(∫ Z²)`. -/
theorem integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ_sm : AEStronglyMeasurable Z P)
    (hZ_sq : Integrable (fun ω ↦ Z ω ^ 2) P) :
    ∫ ω, |Z ω| ∂P ≤ Real.sqrt (∫ ω, Z ω ^ 2 ∂P) := by
  have hZ_lp : MemLp Z 2 P := (memLp_two_iff_integrable_sq hZ_sm).mpr hZ_sq
  have hZ_abs : Integrable (fun ω ↦ |Z ω|) P := (hZ_lp.integrable one_le_two).abs
  set m : ℝ := ∫ ω, |Z ω| ∂P
  have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ abs_nonneg _
  have hsub : Integrable (fun ω ↦ Z ω ^ 2 - 2 * m * |Z ω|) P :=
    hZ_sq.sub (hZ_abs.const_mul (2 * m))
  have h0 : 0 ≤ ∫ ω, (|Z ω| - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand : ∫ ω, (|Z ω| - m) ^ 2 ∂P = (∫ ω, Z ω ^ 2 ∂P) - m ^ 2 := by
    have heq : (fun ω ↦ (|Z ω| - m) ^ 2) = fun ω ↦ Z ω ^ 2 - 2 * m * |Z ω| + m ^ 2 := by
      ext ω; rw [sub_sq, sq_abs]; ring
    rw [heq, integral_add hsub (integrable_const (m ^ 2)),
      integral_sub hZ_sq (hZ_abs.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    dsimp only [m]; ring
  have hmsq : m ^ 2 ≤ ∫ ω, Z ω ^ 2 ∂P := by linarith
  exact (Real.le_sqrt hm_nn (integral_nonneg fun _ ↦ sq_nonneg _)).mpr hmsq

/-- Pointwise norm bound by the path supremum on `[0, T]`. -/
theorem norm_le_sSup_Iic {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    [NormedAddCommGroup E] {X : ℝ≥0 → Ω → E} {p : ℝ≥0∞}
    (hX : HasContinuousSupMoment ℱ P T p X) (ω : Ω) {s : ℝ≥0} (hs : s ≤ T) :
    ‖X s ω‖ ≤ sSup ((fun u : ℝ≥0 ↦ ‖X u ω‖) '' Set.Iic T) := by
  have hc : IsCompact (Set.Iic T) := by rw [← Set.Icc_bot]; exact isCompact_Icc
  have hbdd : BddAbove ((fun u : ℝ≥0 ↦ ‖X u ω‖) '' Set.Iic T) :=
    (hc.image_of_continuousOn
      (continuous_norm.comp_continuousOn (hX.continuousOn_path ω))).bddAbove
  exact le_csSup hbdd (Set.mem_image_of_mem _ hs)

/-- Integrability of `ω ↦ ∫ s in [a, b], f s.toNNReal ω` for any subinterval `[a, b] ⊆ [0, T]`. -/
theorem integrable_setIntegral_Icc_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {a b : ℝ}
    (hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) T) {f : ℝ≥0 → Ω → ℝ}
    (hf_prog : IsStronglyProgressiveOn ℱ T f)
    (hf_nn : ∀ s ≤ T, ∀ ω, 0 ≤ f s ω)
    (hf_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ f s.toNNReal ω) (Set.Icc 0 T))
    (hf_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, f s.toNNReal ω) P) :
    Integrable (fun ω ↦ ∫ s in Set.Icc a b, f s.toNNReal ω) P := by
  refine hf_int.mono' ?_ ?_
  · have hprod_T : StronglyMeasurable (Function.uncurry fun ω s ↦
        (Set.Icc (0 : ℝ) T).indicator (fun s ↦ f s.toNNReal ω) s) :=
      hf_prog.stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap
    have hset : MeasurableSet {q : Ω × ℝ | q.2 ∈ Set.Icc a b} :=
      measurableSet_Icc.preimage measurable_snd
    have heq : (Function.uncurry fun ω s ↦ (Set.Icc a b).indicator (fun s ↦
        (Set.Icc (0 : ℝ) T).indicator (fun s ↦ f s.toNNReal ω) s) s) =
        Set.indicator {q : Ω × ℝ | q.2 ∈ Set.Icc a b}
          (Function.uncurry fun ω s ↦ (Set.Icc (0 : ℝ) T).indicator
            (fun s ↦ f s.toNNReal ω) s) := by
      ext ⟨ω, s⟩; by_cases hs : s ∈ Set.Icc a b <;> simp [Set.indicator]
    have hprod_ab : StronglyMeasurable (Function.uncurry fun ω s ↦
        (Set.Icc a b).indicator (fun s ↦
          (Set.Icc (0 : ℝ) T).indicator (fun s ↦ f s.toNNReal ω) s) s) :=
      heq ▸ hprod_T.indicator hset
    refine (hprod_ab.integral_prod_right (ν := volume)).aestronglyMeasurable.congr
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Set.Icc a b
    · simp [Set.indicator_of_mem hs, Set.indicator_of_mem (hsub hs)]
    · simp [Set.indicator_of_notMem hs]
  · filter_upwards [hf_ae] with ω hω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun s hs ↦
      hf_nn s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hsub hs).2) ω)]
    exact setIntegral_mono_set hω
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
        hf_nn s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)
      (Eventually.of_forall hsub)

end SteklovHelpers

/-! ### Section 2: CHECK 3A — Steklov quadratic-variation convergence in `L¹` -/

section SteklovWienerQuadVar

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace.SeparableSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
  {e : HilbertBasis κ ℝ U} {T : ℝ≥0}

/-- Fourth moment of a standard real Gaussian random variable. -/
def gaussianFourthMoment : ℝ := ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1)

theorem gaussianFourthMoment_nonneg : 0 ≤ gaussianFourthMoment :=
  integral_nonneg fun x ↦ by positivity

/-- Fourth-moment integrability and exact scaling identity for increments of a coordinate
Brownian motion. -/
private lemma integrable_and_integral_pow_four_brownian_sub
    (hβ : IsNormalCylindricalBrownian ℱ β P) (k : κ) {s t : ℝ≥0} (hst : s ≤ t) :
    Integrable (fun ω ↦ (β k t ω - β k s ω) ^ 4) P ∧
      ∫ ω, (β k t ω - β k s ω) ^ 4 ∂P = ((t - s : ℝ≥0) : ℝ) ^ 2 * gaussianFourthMoment := by
  have hLaw : HasLaw (β k t - β k s) (gaussianReal 0 (t - s)) P :=
    (hβ.isCylindricalPreBrownian.isPreBrownianReal k).hasLaw_sub_of_le hst
  have hmem4 : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 (t - s)) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := t - s) 4).integrable_norm_pow (by norm_num)
    refine h.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [id_eq, Real.norm_eq_abs, show |x| ^ 4 = x ^ 4 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
  have hint_P : Integrable (fun ω ↦ (β k t ω - β k s ω) ^ 4) P := by
    have hmap := (integrable_map_measure (continuous_pow 4).aestronglyMeasurable
      hLaw.aemeasurable).mp (hLaw.map_eq.symm ▸ hmem4)
    exact hmap
  refine ⟨hint_P, ?_⟩
  have hchange : ∫ ω, (β k t ω - β k s ω) ^ 4 ∂P =
      ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 (t - s)) := by
    rw [← hLaw.map_eq, integral_map hLaw.aemeasurable (continuous_pow 4).aestronglyMeasurable]
    rfl
  rw [hchange]
  let c : ℝ := Real.sqrt ((t - s : ℝ≥0) : ℝ)
  have hmap_c : (gaussianReal 0 1).map (c * ·) = gaussianReal 0 (t - s) := by
    rw [gaussianReal_map_const_mul c, mul_zero, mul_one]
    congr 1; ext; exact Real.sq_sqrt (t - s).coe_nonneg
  rw [← hmap_c, integral_map (measurable_const_mul c).aemeasurable
    (continuous_pow 4).aestronglyMeasurable]
  have hpow4 : c ^ 4 = ((t - s : ℝ≥0) : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (t - s).coe_nonneg]
  simp_rw [mul_pow, hpow4]
  rw [integral_const_mul, gaussianFourthMoment]

/-- Exact covariance of simultaneous Brownian increments:
`E[(β_k(t) - β_k(s)) * (β_l(t) - β_l(s))] = δ_{kl} (t - s)`. -/
private lemma integral_mul_brownian_sub [DecidableEq κ]
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    (k l : κ) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (β k t ω - β k s ω) * (β l t ω - β l s ω) ∂P =
      if k = l then ((t - s : ℝ≥0) : ℝ) else 0 := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    have hLaw : HasLaw (β k t - β k s) (gaussianReal 0 (t - s)) P :=
      (hβ.isCylindricalPreBrownian.isPreBrownianReal k).hasLaw_sub_of_le hst
    have hvar : Var[fun x : ℝ ↦ x; gaussianReal 0 (t - s)] = ((t - s : ℝ≥0) : ℝ) :=
      variance_fun_id_gaussianReal
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
    simp only [sub_zero] at hvar
    have hsq_eq : ∫ ω, (β k t ω - β k s ω) * (β k t ω - β k s ω) ∂P =
        ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 (t - s)) := by
      rw [← hLaw.map_eq, integral_map hLaw.aemeasurable (continuous_pow 2).aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp only [Pi.sub_apply, sq])
    exact hsq_eq.trans hvar
  · simp only [hkl, ↓reduceIte]
    have hΔk_sm : AEStronglyMeasurable (β k t - β k s) P :=
      (((hβ.isCylindricalPreBrownian.stronglyAdapted k t).mono (ℱ.le _)).sub
        ((hβ.isCylindricalPreBrownian.stronglyAdapted k s).mono (ℱ.le _))).aestronglyMeasurable
    have hΔl_sm : AEStronglyMeasurable (β l t - β l s) P :=
      (((hβ.isCylindricalPreBrownian.stronglyAdapted l t).mono (ℱ.le _)).sub
        ((hβ.isCylindricalPreBrownian.stronglyAdapted l s).mono (ℱ.le _))).aestronglyMeasurable
    have hi := IndepFun.integral_fun_mul_eq_mul_integral
      (hβ.isCylindricalPreBrownian.indepFun_sub_of_ne hkl hst) hΔk_sm hΔl_sm
    simp only [Pi.sub_apply] at hi
    have hk0 : ∫ ω, (β k t ω - β k s ω) ∂P = 0 := by
      simpa only [Pi.sub_apply] using
        ((hβ.isCylindricalPreBrownian.isPreBrownianReal k).hasLaw_sub_of_le
          hst).integral_eq.trans integral_id_gaussianReal
    rw [hi, hk0, zero_mul]

/-- Joint strong measurability of `(r, ω) ↦ β k r.toNNReal ω` on `ℝ × Ω`. -/
private lemma stronglyMeasurable_brownian_toNNReal (hβ : IsNormalCylindricalBrownian ℱ β P)
    (k : κ) : StronglyMeasurable (fun p : ℝ × Ω ↦ β k p.1.toNNReal p.2) :=
  stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (fun ω ↦ (hβ.continuous_path k ω).comp continuous_real_toNNReal)
    (fun r ↦ (hβ.isCylindricalPreBrownian.stronglyAdapted k r.toNNReal).mono (ℱ.le _))

/-- `L²` variance bound for the Steklov quadratic-variation fluctuation of coordinate Brownian
motions `β_k, β_l` on `[a, b - h]`:
`E[(h⁻¹ ∫_a^{b - h} (Δ_h β_k(r) Δ_h β_l(r) - δ_{kl} h) dr)²] ≤ 2 (2 M₄ + 2) h (b - a)`. -/
theorem integral_sq_steklov_brownian_prod_sub_le [DecidableEq κ]
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    (k l : κ) {a b h : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 < h) :
    let c_kl : ℝ := if k = l then h else 0
    Integrable (fun ω ↦ (h⁻¹ * ∫ r in Set.Icc a (b - h),
        ((β k (r + h).toNNReal ω - β k r.toNNReal ω) *
          (β l (r + h).toNNReal ω - β l r.toNNReal ω) - c_kl)) ^ 2) P ∧
      ∫ ω, (h⁻¹ * ∫ r in Set.Icc a (b - h),
          ((β k (r + h).toNNReal ω - β k r.toNNReal ω) *
            (β l (r + h).toNNReal ω - β l r.toNNReal ω) - c_kl)) ^ 2 ∂P ≤
        2 * (2 * gaussianFourthMoment + 2) * h * (b - a) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro c_kl
  have hM₄_nn : 0 ≤ gaussianFourthMoment := gaussianFourthMoment_nonneg
  by_cases hlen : b - h < a
  · have hemp : Set.Icc a (b - h) = ∅ := Set.Icc_eq_empty (not_le.mpr hlen)
    simp only [hemp, setIntegral_empty, mul_zero, zero_pow two_ne_zero]
    refine ⟨integrable_zero _ _ _, ?_⟩
    rw [integral_zero]
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    positivity
  · push Not at hlen
    let I : Set ℝ := Set.Icc a (b - h)
    let μI : Measure ℝ := volume.restrict I
    have hμI_fin : IsFiniteMeasure μI := ⟨by simp [μI, I, Real.volume_Icc]⟩
    let Δ (j : κ) (r : ℝ) (ω : Ω) : ℝ := β j (r + h).toNNReal ω - β j r.toNNReal ω
    let X (r : ℝ) (ω : Ω) : ℝ := Δ k r ω * Δ l r ω - c_kl
    let M : ℝ := (2 * gaussianFourthMoment + 2) * h ^ 2
    have hM_nn : 0 ≤ M := by positivity
    have hsm_Δ (j : κ) (s : ℝ) : StronglyMeasurable (Δ j s) :=
      ((hβ.isCylindricalPreBrownian.stronglyAdapted j (s + h).toNNReal).mono (ℱ.le _)).sub
        ((hβ.isCylindricalPreBrownian.stronglyAdapted j s.toNNReal).mono (ℱ.le _))
    have hsm_X (s : ℝ) : StronglyMeasurable (X s) :=
      ((hsm_Δ k s).mul (hsm_Δ l s)).sub stronglyMeasurable_const
    have hc_le : c_kl ^ 2 ≤ h ^ 2 := by
      by_cases hkl : k = l <;> simp [c_kl, hkl, sq_nonneg]
    have hsub_eq {r : ℝ} (hr : 0 ≤ r) :
        (((r + h).toNNReal - r.toNNReal : ℝ≥0) : ℝ) = h := by
      have hle : r.toNNReal ≤ (r + h).toNNReal := Real.toNNReal_le_toNNReal (by linarith)
      rw [NNReal.coe_sub hle, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hr]
      ring
    have hX_sq_dom (r : ℝ) (ω : Ω) :
        X r ω ^ 2 ≤ Δ k r ω ^ 4 + Δ l r ω ^ 4 + 2 * h ^ 2 := by
      have h1 : (Δ k r ω * Δ l r ω - c_kl) ^ 2 ≤
          2 * (Δ k r ω * Δ l r ω) ^ 2 + 2 * c_kl ^ 2 := by
        nlinarith [sq_nonneg (Δ k r ω * Δ l r ω + c_kl)]
      have h2 : 2 * (Δ k r ω * Δ l r ω) ^ 2 ≤ Δ k r ω ^ 4 + Δ l r ω ^ 4 := by
        nlinarith [sq_nonneg (Δ k r ω ^ 2 - Δ l r ω ^ 2)]
      nlinarith
    have hX_sq_int {r : ℝ} (hr : 0 ≤ r) :
        Integrable (fun ω ↦ X r ω ^ 2) P ∧ ∫ ω, X r ω ^ 2 ∂P ≤ M := by
      have hle : r.toNNReal ≤ (r + h).toNNReal := Real.toNNReal_le_toNNReal (by linarith)
      have hk4 := integrable_and_integral_pow_four_brownian_sub hβ k hle
      have hl4 := integrable_and_integral_pow_four_brownian_sub hβ l hle
      have h4 : Integrable (fun ω ↦ Δ k r ω ^ 4 + Δ l r ω ^ 4) P := hk4.1.add hl4.1
      have hdom_int : Integrable (fun ω ↦ Δ k r ω ^ 4 + Δ l r ω ^ 4 + 2 * h ^ 2) P :=
        h4.add (integrable_const _)
      have hsq_int : Integrable (fun ω ↦ X r ω ^ 2) P :=
        hdom_int.mono' ((hsm_X r).pow 2).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hX_sq_dom r ω)
      refine ⟨hsq_int, (integral_mono hsq_int hdom_int (hX_sq_dom r)).trans_eq ?_⟩
      rw [integral_add h4 (integrable_const _)]
      dsimp only [Δ]
      rw [integral_add hk4.1 hl4.1, hk4.2, hl4.2, hsub_eq hr, integral_const,
        probReal_univ, smul_eq_mul, one_mul]
      dsimp only [M]; ring
    have hX_mean {r : ℝ} (hr : 0 ≤ r) : ∫ ω, X r ω ∂P = 0 := by
      have hle : r.toNNReal ≤ (r + h).toNNReal := Real.toNNReal_le_toNNReal (by linarith)
      have hmul_int : Integrable (fun ω ↦ Δ k r ω * Δ l r ω) P := by
        have hdom := ((hX_sq_int hr).1.add (integrable_const (1 + |c_kl|))).const_mul 1
        refine hdom.mono' ((hsm_Δ k r).mul (hsm_Δ l r)).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs]
        have htri : |Δ k r ω * Δ l r ω| ≤ |X r ω| + |c_kl| := by
          simpa only [X, sub_add_cancel] using abs_add_le (X r ω) c_kl
        have h1 : |X r ω| ≤ X r ω ^ 2 + 1 := by
          nlinarith [sq_nonneg (|X r ω| - 1), sq_abs (X r ω)]
        dsimp only [Pi.add_apply]; linarith
      rw [integral_sub hmul_int (integrable_const c_kl), integral_const, probReal_univ,
        smul_eq_mul, one_mul, integral_mul_brownian_sub hβ k l hle, hsub_eq hr]
      dsimp only [c_kl]; ring
    have hX_prod_le {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') :
        Integrable (fun ω ↦ X r ω * X r' ω) P ∧ ∫ ω, |X r ω * X r' ω| ∂P ≤ M := by
      have hr2 := hX_sq_int hr
      have hr'2 := hX_sq_int hr'
      have hdom : Integrable (fun ω ↦ (X r ω ^ 2 + X r' ω ^ 2) / 2) P :=
        (hr2.1.add hr'2.1).div_const 2
      have hpt (ω : Ω) : |X r ω * X r' ω| ≤ (X r ω ^ 2 + X r' ω ^ 2) / 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|X r ω| - |X r' ω|), sq_abs (X r ω), sq_abs (X r' ω)]
      have hint_p : Integrable (fun ω ↦ X r ω * X r' ω) P :=
        hdom.mono' ((hsm_X r).mul (hsm_X r')).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact hpt ω)
      refine ⟨hint_p, (integral_mono hint_p.abs hdom hpt).trans ?_⟩
      rw [integral_div, integral_add hr2.1 hr'2.1]
      linarith [hr2.2, hr'2.2]
    have hX_orth {r r' : ℝ} (hr : 0 ≤ r) (hsep : r + h ≤ r') :
        ∫ ω, X r ω * X r' ω ∂P = 0 := by
      have hr' : 0 ≤ r' := by linarith
      have hle_t : (r + h).toNNReal ≤ r'.toNNReal := Real.toNNReal_le_toNNReal hsep
      have hle_r' : r'.toNNReal ≤ (r' + h).toNNReal := Real.toNNReal_le_toNNReal (by linarith)
      have hX_r_meas : StronglyMeasurable[ℱ r'.toNNReal] (X r) := by
        have h1 (j : κ) : StronglyMeasurable[ℱ r'.toNNReal] (Δ j r) :=
          ((hβ.isCylindricalPreBrownian.stronglyAdapted j (r + h).toNNReal).mono
            (ℱ.mono hle_t)).sub
            ((hβ.isCylindricalPreBrownian.stronglyAdapted j r.toNNReal).mono
              (ℱ.mono ((Real.toNNReal_le_toNNReal (by linarith)).trans hle_t)))
        exact ((h1 k).mul (h1 l)).sub stronglyMeasurable_const
      have hcomap : MeasurableSpace.comap (X r') inferInstance ≤
          MeasurableSpace.comap
            (fun ω (j : κ) ↦ β j (r' + h).toNNReal ω - β j r'.toNNReal ω) inferInstance := by
        have heq : X r' = (fun x : κ → ℝ ↦ x k * x l - c_kl) ∘
            fun ω (j : κ) ↦ β j (r' + h).toNNReal ω - β j r'.toNNReal ω := rfl
        rw [heq, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono
          (((measurable_pi_apply k).mul (measurable_pi_apply l)).sub measurable_const).comap_le
      have hind : IndepFun (X r') (X r) P :=
        (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right
          (indep_of_indep_of_le_left (hβ.isCylindricalPreBrownian.indep_pi_sub hle_r') hcomap)
          hX_r_meas.measurable.comap_le)
      have hfact := IndepFun.integral_fun_mul_eq_mul_integral hind
        (hsm_X r').aestronglyMeasurable (hsm_X r).aestronglyMeasurable
      have hcomm : ∫ ω, X r ω * X r' ω ∂P = ∫ ω, X r' ω * X r ω ∂P := by
        simp_rw [mul_comm]
      rw [hcomm, hfact, hX_mean hr', zero_mul]
    let G : (ℝ × ℝ) × Ω → ℝ := fun z ↦ X z.1.1 z.2 * X z.1.2 z.2
    have hG_sm : StronglyMeasurable G := by
      have hX_joint : StronglyMeasurable (fun q : ℝ × Ω ↦ X q.1 q.2) := by
        have hΔ_joint (j : κ) : StronglyMeasurable (fun q : ℝ × Ω ↦ Δ j q.1 q.2) :=
          ((stronglyMeasurable_brownian_toNNReal hβ j).comp_measurable
            ((measurable_fst.add measurable_const).prodMk measurable_snd)).sub
            (stronglyMeasurable_brownian_toNNReal hβ j)
        exact ((hΔ_joint k).mul (hΔ_joint l)).sub stronglyMeasurable_const
      exact (hX_joint.comp_measurable (measurable_fst.fst.prodMk measurable_snd)).mul
        (hX_joint.comp_measurable (measurable_fst.snd.prodMk measurable_snd))
    have hG_int : Integrable G ((μI.prod μI).prod P) := by
      refine ⟨hG_sm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm,
        lintegral_prod _ hG_sm.norm.measurable.ennreal_ofReal.aemeasurable]
      have hle_inner : ∀ᵐ p ∂(μI.prod μI),
          ∫⁻ ω, ENNReal.ofReal ‖G (p, ω)‖ ∂P ≤ ENNReal.ofReal M := by
        have hae_I : ∀ᵐ p : ℝ × ℝ ∂(μI.prod μI), p.1 ∈ I ∧ p.2 ∈ I := by
          have h1 : ∀ᵐ p : ℝ × ℝ ∂(μI.prod μI), p.1 ∈ I :=
            QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
              (ae_restrict_mem measurableSet_Icc)
          have h2 : ∀ᵐ p : ℝ × ℝ ∂(μI.prod μI), p.2 ∈ I :=
            QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
              (ae_restrict_mem measurableSet_Icc)
          exact h1.and h2
        filter_upwards [hae_I] with p ⟨hp1, hp2⟩
        have hpr := hX_prod_le (ha.trans hp1.1) (ha.trans hp2.1)
        simp_rw [show ∀ ω, ‖G (p, ω)‖ = |X p.1 ω * X p.2 ω| from fun _ ↦ Real.norm_eq_abs _]
        rw [← ofReal_integral_eq_lintegral_ofReal hpr.1.abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hpr.2
      calc ∫⁻ p, (∫⁻ ω, ENNReal.ofReal ‖G (p, ω)‖ ∂P) ∂(μI.prod μI)
          ≤ ∫⁻ _, ENNReal.ofReal M ∂(μI.prod μI) := lintegral_mono_ae hle_inner
        _ = ENNReal.ofReal M * (μI.prod μI) Set.univ := by rw [lintegral_const]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    have hsq_eq (ω : Ω) :
        (∫ r in I, X r ω) ^ 2 = ∫ p, G (p, ω) ∂(μI.prod μI) := by
      rw [sq, ← integral_prod_mul (f := fun r ↦ X r ω) (g := fun r' ↦ X r' ω)]
    have hsq_int : Integrable (fun ω ↦ (∫ r in I, X r ω) ^ 2) P := by
      simpa only [hsq_eq] using hG_int.integral_prod_right
    refine ⟨(hsq_int.const_mul (h⁻¹ ^ 2)).congr (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [mul_pow]), ?_⟩
    have hpow_pull : ∫ ω, (h⁻¹ * ∫ r in I, X r ω) ^ 2 ∂P =
        h⁻¹ ^ 2 * ∫ ω, (∫ r in I, X r ω) ^ 2 ∂P := by
      simp_rw [mul_pow]; rw [integral_const_mul]
    rw [hpow_pull]
    have hswap : ∫ ω, (∫ r in I, X r ω) ^ 2 ∂P =
        ∫ p, (∫ ω, G (p, ω) ∂P) ∂(μI.prod μI) := by
      simp_rw [hsq_eq]
      exact (integral_integral_swap hG_int).symm
    rw [hswap]
    let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 - p.2| < h}
    have hD_meas : MeasurableSet D :=
      measurableSet_lt (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
        measurable_const
    have hdiag_le : ∫ p, (∫ ω, G (p, ω) ∂P) ∂(μI.prod μI) ≤
        ∫ p, D.indicator (fun _ ↦ M) p ∂(μI.prod μI) := by
      refine integral_mono_ae hG_int.integral_prod_left
        ((integrable_const M).indicator hD_meas) ?_
      have hae_I : ∀ᵐ p : ℝ × ℝ ∂(μI.prod μI), p.1 ∈ I ∧ p.2 ∈ I :=
        (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_restrict_mem measurableSet_Icc)).and
          (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
            (ae_restrict_mem measurableSet_Icc))
      filter_upwards [hae_I] with p ⟨hp1, hp2⟩
      by_cases hD : p ∈ D
      · rw [Set.indicator_of_mem hD]
        have hpr := hX_prod_le (ha.trans hp1.1) (ha.trans hp2.1)
        exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans hpr.2)
      · rw [Set.indicator_of_notMem hD]
        simp only [D, Set.mem_ofPred_eq, not_lt] at hD
        rcases le_abs.mp hD with h1 | h2
        · have hcomm : ∫ ω, X p.1 ω * X p.2 ω ∂P = ∫ ω, X p.2 ω * X p.1 ω ∂P := by
            simp_rw [mul_comm]
          dsimp only [G]
          rw [hcomm, hX_orth (ha.trans hp2.1) (by linarith)]
        · dsimp only [G]
          rw [hX_orth (ha.trans hp1.1) (by linarith)]
    have hD_vol : (μI.prod μI) D ≤ ENNReal.ofReal (2 * h * (b - a)) := by
      rw [Measure.prod_apply hD_meas]
      have hslice (r : ℝ) : μI (Prod.mk r ⁻¹' D) ≤ ENNReal.ofReal (2 * h) := by
        have hsub : Prod.mk r ⁻¹' D ⊆ Set.Ioo (r - h) (r + h) := fun r' hr' ↦ by
          simp only [Set.mem_preimage, D, Set.mem_ofPred_eq] at hr'
          rcases abs_lt.mp hr' with ⟨h1, h2⟩
          exact ⟨by linarith, by linarith⟩
        calc μI (Prod.mk r ⁻¹' D)
            ≤ volume (Prod.mk r ⁻¹' D) := Measure.restrict_le_self _
          _ ≤ volume (Set.Ioo (r - h) (r + h)) := measure_mono hsub
          _ = ENNReal.ofReal (2 * h) := by rw [Real.volume_Ioo]; ring_nf
      calc ∫⁻ r, μI (Prod.mk r ⁻¹' D) ∂μI
          ≤ ∫⁻ _, ENNReal.ofReal (2 * h) ∂μI := lintegral_mono hslice
        _ = ENNReal.ofReal (2 * h) * μI Set.univ := by rw [lintegral_const]
        _ = ENNReal.ofReal (2 * h) * ENNReal.ofReal (b - h - a) := by
            simp only [μI, I, Measure.restrict_apply_univ, Real.volume_Icc]
        _ ≤ ENNReal.ofReal (2 * h) * ENNReal.ofReal (b - a) := by
            gcongr; linarith
        _ = ENNReal.ofReal (2 * h * (b - a)) := (ENNReal.ofReal_mul (by positivity)).symm
    have hD_real : (μI.prod μI).real D ≤ 2 * h * (b - a) := by
      rw [Measure.real_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hD_vol).trans_eq
        (ENNReal.toReal_ofReal (by nlinarith [sub_nonneg.mpr hab]))
    have hind_eval : ∫ p, D.indicator (fun _ ↦ M) p ∂(μI.prod μI) =
        (μI.prod μI).real D * M := by
      rw [integral_indicator_const M hD_meas, smul_eq_mul]
    have hfin : ∫ p, (∫ ω, G (p, ω) ∂P) ∂(μI.prod μI) ≤ (2 * h * (b - a)) * M :=
      hdiag_le.trans (hind_eval.trans_le (mul_le_mul_of_nonneg_right hD_real hM_nn))
    calc h⁻¹ ^ 2 * ∫ p, (∫ ω, G (p, ω) ∂P) ∂(μI.prod μI)
        ≤ h⁻¹ ^ 2 * ((2 * h * (b - a)) * M) := mul_le_mul_of_nonneg_left hfin (sq_nonneg _)
      _ = 2 * (2 * gaussianFourthMoment + 2) * h * (b - a) := by
          dsimp only [M]; field_simp [hh.ne']

/-- Exact Fubini identity for the expectation of an integral of squared Wiener increments over
`[a, b] ⊆ [0, T - h]`. -/
theorem integral_setIntegral_norm_sq_wiener_sub_eq
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    {a b h : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) (hh : 0 < h) (hbh : b + h ≤ (T : ℝ)) :
    Integrable (fun ω ↦ ∫ r in Set.Icc a b,
        ‖I (r + h).toNNReal ω - I r.toNNReal ω‖ ^ 2) P ∧
      (∫ ω, (∫ r in Set.Icc a b, ‖I (r + h).toNNReal ω - I r.toNNReal ω‖ ^ 2) ∂P =
        ∫ r in Set.Icc a b, ∫ ω,
          (∫ s in Set.Icc r (r + h), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) ∧
      IntegrableOn (fun r : ℝ ↦ ∫ ω,
        (∫ s in Set.Icc r (r + h), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P)
        (Set.Icc a b) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let μI : Measure ℝ := volume.restrict (Set.Icc a b)
  have hμI_fin : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Icc]⟩
  let I_cl (r : ℝ) (ω : Ω) : H := I (min r.toNNReal T) ω
  have hIcl_sm : StronglyMeasurable (fun q : ℝ × Ω ↦ I_cl q.1 q.2) := by
    have hcont (ω : Ω) : Continuous (fun r : ℝ ↦ I_cl r ω) :=
      (hI.hasContinuousSupMoment.continuousOn_path ω).comp_continuous
        (continuous_real_toNNReal.min continuous_const) fun _ ↦ min_le_right _ _
    have hmeas (r : ℝ) : StronglyMeasurable (fun ω ↦ I_cl r ω) :=
      (hI.hasContinuousSupMoment.stronglyAdapted (min_le_right r.toNNReal T)).mono (ℱ.le _)
    exact stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hcont hmeas
  let G (q : ℝ × Ω) : ℝ := ‖I_cl (q.1 + h) q.2 - I_cl q.1 q.2‖ ^ 2
  have hG_sm : StronglyMeasurable G :=
    ((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable
      ((hIcl_sm.comp_measurable ((measurable_fst.add measurable_const).prodMk measurable_snd)).sub
        hIcl_sm)
  let S_I (ω : Ω) : ℝ := sSup ((fun s : ℝ≥0 ↦ ‖I s ω‖) '' Set.Iic T)
  have hSI_sq : Integrable (fun ω ↦ 4 * S_I ω ^ 2) P :=
    hI.hasContinuousSupMoment.memLp_sSup_norm.integrable_sq.const_mul 4
  have hG_int : Integrable G (μI.prod P) := by
    have hdom : Integrable (fun q : ℝ × Ω ↦ (1 : ℝ) * (4 * S_I q.2 ^ 2)) (μI.prod P) :=
      (integrable_const (1 : ℝ)).mul_prod hSI_sq
    refine hdom.mono' hG_sm.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), one_mul]
    have h1 := norm_le_sSup_Iic hI.hasContinuousSupMoment q.2 (min_le_right (q.1 + h).toNNReal T)
    have h2 := norm_le_sSup_Iic hI.hasContinuousSupMoment q.2 (min_le_right q.1.toNNReal T)
    have htri : ‖I_cl (q.1 + h) q.2 - I_cl q.1 q.2‖ ≤ 2 * S_I q.2 :=
      (norm_sub_le _ _).trans (by dsimp only [I_cl, S_I]; linarith)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith
  have hcongr_ω (ω : Ω) :
      ∫ r in Set.Icc a b, ‖I (r + h).toNNReal ω - I r.toNNReal ω‖ ^ 2 =
        ∫ r, G (r, ω) ∂μI := by
    refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
    have h1 : (r + h).toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2])
    have h2 : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2])
    simp only [G, I_cl, min_eq_left h1, min_eq_left h2]
  have hcongr_r {r : ℝ} (hr : r ∈ Set.Icc a b) :
      ∫ ω, G (r, ω) ∂P =
        ∫ ω, (∫ s in Set.Icc r (r + h), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
    have hr0 : 0 ≤ r := ha.trans hr.1
    have h1 : (r + h).toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2])
    have h2 : r.toNNReal ≤ (r + h).toNNReal := Real.toNNReal_le_toNNReal (by linarith)
    have hG_r (ω : Ω) : G (r, ω) = ‖I (r + h).toNNReal ω - I r.toNNReal ω‖ ^ 2 := by
      simp only [G, I_cl, min_eq_left h1, min_eq_left (h2.trans h1)]
    simp_rw [hG_r]
    rw [hI.integral_norm_sub_sq_eq hβ h2 h1]
    simp only [Real.coe_toNNReal _ hr0, Real.coe_toNNReal _ (by linarith : 0 ≤ r + h)]
  refine ⟨hG_int.integral_prod_right.congr (Eventually.of_forall fun ω ↦ (hcongr_ω ω).symm),
    ?_, ?_⟩
  · simp_rw [hcongr_ω]
    rw [← integral_integral_swap hG_int]
    exact setIntegral_congr_fun measurableSet_Icc fun _ hr ↦ hcongr_r hr
  · exact hG_int.integral_prod_left.congr
      ((ae_restrict_mem measurableSet_Icc).mono fun _ hr ↦ hcongr_r hr)

/-- `L¹(P)` upper bound for the Steklov quadratic variation of any cylindrical Hilbert–Schmidt
Wiener integral:
`E[h⁻¹ ∫_0^{t - h} ‖I(r + h) - I(r)‖² dr] ≤ E[∫_0^t ‖Φ_s‖_{HS}² ds]`. -/
theorem integral_steklov_norm_sq_wiener_le
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    {t : ℝ≥0} (htT : t ≤ T) {h : ℝ} (hh : 0 < h) (hht : h < (t : ℝ)) :
    Integrable (fun ω ↦ h⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h),
        ‖I (r + h).toNNReal ω - I r.toNNReal ω‖ ^ 2) P ∧
      ∫ ω, (h⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h),
          ‖I (r + h).toNNReal ω - I r.toNNReal ω‖ ^ 2) ∂P ≤
        ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hL_nn : 0 ≤ (t : ℝ) - h := sub_nonneg.mpr hht.le
  have hbh : ((t : ℝ) - h) + h ≤ (T : ℝ) := by linarith [NNReal.coe_le_coe.mpr htT]
  have hfub := integral_setIntegral_norm_sq_wiener_sub_eq hβ hI le_rfl hL_nn hh hbh
  refine ⟨hfub.1.const_mul h⁻¹, ?_⟩
  rw [integral_const_mul, hfub.2.1]
  have hhs_prog := hs_norm_sq_isStronglyProgressiveOn e hI.isStronglyProgressiveOn
    (fun s hs ω ↦ hI.isHilbertSchmidt hs ω)
  let ψ : ℝ × Ω → ℝ := fun q ↦
    (Set.Icc (0 : ℝ) T).indicator (fun s : ℝ ↦ (Φ s.toNNReal q.2).hilbertSchmidtNorm ^ 2) q.1
  have hψ_meas : Measurable ψ := hhs_prog.stronglyMeasurable_indicator_Icc.measurable
  let φ : ℝ × Ω → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (ψ q)
  have hφ_meas : Measurable φ := hψ_meas.ennreal_ofReal
  let μL : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) ((t : ℝ) - h))
  let μt : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) t)
  have hsub_t : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr htT)
  have hRHS_int : Integrable (fun ω ↦
      ∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
    integrable_setIntegral_Icc_le htT hhs_prog (fun _ _ _ ↦ sq_nonneg _)
      hI.ae_integrableOn_hilbertSchmidtNorm_sq hI.integrable_integral_hilbertSchmidtNorm_sq
  have hRHS_nn : 0 ≤ ∫ ω,
      (∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P :=
    integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  have htonelli : ∫⁻ r, (∫⁻ ω, (∫⁻ s in Set.Icc r (r + h), φ (s, ω)) ∂P) ∂μL ≤
      ENNReal.ofReal h * ∫⁻ ω, (∫⁻ s, φ (s, ω) ∂μt) ∂P := by
    have hK_meas : Measurable (fun z : (ℝ × Ω) × ℝ ↦
        if z.1.1 ≤ z.2 ∧ z.2 ≤ z.1.1 + h then φ (z.2, z.1.2) else 0) :=
      Measurable.ite
        ((measurableSet_le measurable_fst.fst measurable_snd).inter
          (measurableSet_le measurable_snd (measurable_fst.fst.add measurable_const)))
        (hφ_meas.comp (measurable_snd.prodMk measurable_fst.snd)) measurable_const
    have hinner_eq (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) ((t : ℝ) - h)) (ω : Ω) :
        ∫⁻ s in Set.Icc r (r + h), φ (s, ω) =
          ∫⁻ s, (if r ≤ s ∧ s ≤ r + h then φ (s, ω) else 0) ∂μt := by
      have hsub : Set.Icc r (r + h) ⊆ Set.Icc (0 : ℝ) t :=
        Set.Icc_subset_Icc hr.1 (by linarith [hr.2])
      rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ Set.Icc r (r + h)
      · have hst : s ∈ Set.Icc (0 : ℝ) t := hsub hs
        simp [Set.indicator_of_mem hst, hs.1, hs.2]
      · simp only [Set.indicator_of_notMem hs, Set.mem_Icc] at hs ⊢
        by_cases hst : s ∈ Set.Icc (0 : ℝ) t
        · simp [Set.indicator_of_mem hst, hs]
        · simp [Set.indicator_of_notMem hst]
    have h1 : ∫⁻ r, (∫⁻ ω, (∫⁻ s in Set.Icc r (r + h), φ (s, ω)) ∂P) ∂μL =
        ∫⁻ ω, (∫⁻ r, (∫⁻ s, (if r ≤ s ∧ s ≤ r + h then φ (s, ω) else 0) ∂μt) ∂μL) ∂P := by
      have heq_r : ∀ᵐ r ∂μL,
          ∫⁻ ω, (∫⁻ s in Set.Icc r (r + h), φ (s, ω)) ∂P =
            ∫⁻ ω, (∫⁻ s, (if r ≤ s ∧ s ≤ r + h then φ (s, ω) else 0) ∂μt) ∂P := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        exact lintegral_congr fun ω ↦ hinner_eq r hr ω
      rw [lintegral_congr_ae heq_r]
      have hmeas_ro : Measurable (fun p : ℝ × Ω ↦
          ∫⁻ s, (if p.1 ≤ s ∧ s ≤ p.1 + h then φ (s, p.2) else 0) ∂μt) :=
        hK_meas.lintegral_prod_right'
      exact lintegral_lintegral_swap hmeas_ro.aemeasurable
    rw [h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω ↦ ?_
    have hmeas_rs : Measurable (fun p : ℝ × ℝ ↦
        if p.1 ≤ p.2 ∧ p.2 ≤ p.1 + h then φ (p.2, ω) else 0) :=
      Measurable.ite
        ((measurableSet_le measurable_fst measurable_snd).inter
          (measurableSet_le measurable_snd (measurable_fst.add measurable_const)))
        (hφ_meas.comp (measurable_snd.prodMk measurable_const)) measurable_const
    rw [lintegral_lintegral_swap hmeas_rs.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun s ↦ ?_
    have heq_s : (fun r : ℝ ↦ if r ≤ s ∧ s ≤ r + h then φ (s, ω) else 0) =
        (Set.Icc (s - h) s).indicator (fun _ ↦ φ (s, ω)) := by
      ext r
      by_cases hr : r ∈ Set.Icc (s - h) s
      · have hcond : r ≤ s ∧ s ≤ r + h := ⟨hr.2, by linarith [hr.1]⟩
        simp [hcond, hr]
      · have hcond : ¬(r ≤ s ∧ s ≤ r + h) := fun ⟨h1, h2⟩ ↦ hr ⟨by linarith, h1⟩
        simp [Set.indicator_of_notMem hr, hcond]
    rw [heq_s, lintegral_indicator_const measurableSet_Icc, mul_comm (ENNReal.ofReal h)]
    gcongr
    calc μL (Set.Icc (s - h) s)
        ≤ volume (Set.Icc (s - h) s) := Measure.restrict_le_self _
      _ = ENNReal.ofReal h := by rw [Real.volume_Icc]; ring_nf
  have hof_LHS : ENNReal.ofReal (∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h),
      ∫ ω, (∫ s in Set.Icc r (r + h), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) =
      ∫⁻ r, (∫⁻ ω, (∫⁻ s in Set.Icc r (r + h), φ (s, ω)) ∂P) ∂μL := by
    rw [ofReal_integral_eq_lintegral_ofReal hfub.2.2
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hsub_r : Set.Icc r (r + h) ⊆ Set.Icc (0 : ℝ) T :=
      Set.Icc_subset_Icc hr.1 (by linarith [hr.2])
    have hint_r_P : Integrable (fun ω ↦
        ∫ s in Set.Icc r (r + h), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
      integrable_setIntegral_Icc_sub hsub_r hhs_prog (fun _ _ _ ↦ sq_nonneg _)
        hI.ae_integrableOn_hilbertSchmidtNorm_sq hI.integrable_integral_hilbertSchmidtNorm_sq
    rw [ofReal_integral_eq_lintegral_ofReal hint_r_P
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    refine lintegral_congr_ae ?_
    filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
    rw [ofReal_integral_eq_lintegral_ofReal (hω.mono_set hsub_r)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    simp only [φ, ψ, Set.indicator_of_mem (hsub_r hs)]
  have hof_RHS : ENNReal.ofReal (∫ ω,
      (∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) =
      ∫⁻ ω, (∫⁻ s, φ (s, ω) ∂μt) ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal hRHS_int
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    refine lintegral_congr_ae ?_
    filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
    rw [ofReal_integral_eq_lintegral_ofReal (hω.mono_set hsub_t)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    simp only [φ, ψ, Set.indicator_of_mem (hsub_t hs)]
  have hreal_le : ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h),
      ∫ ω, (∫ s in Set.Icc r (r + h), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P ≤
      h * ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hh.le hRHS_nn),
      ENNReal.ofReal_mul hh.le, hof_LHS, hof_RHS]
    exact htonelli
  calc h⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h),
        ∫ ω, (∫ s in Set.Icc r (r + h), (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P
      ≤ h⁻¹ * (h * ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
          (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) :=
        mul_le_mul_of_nonneg_left hreal_le (inv_nonneg.mpr hh.le)
    _ = ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
        field_simp [hh.ne']

omit [TopologicalSpace.SeparableSpace H] in
/-- Every elementary step cylindrical integral `E u ω = cylindricalElemIntegral ...` is itself a
cylindrical Hilbert–Schmidt Wiener integral of its step integrand `hsStepApprox`. -/
theorem isCylindricalHSWienerIntegral_cylindricalElemIntegral
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {n : ℕ} {F : Finset κ} {τ : ℕ → ℝ≥0} {Ψ : ℕ → Ω → (U →L[ℝ] H)}
    (hτ : MonotoneOn τ (Set.Iic n))
    (hΨm : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Ψ i ω (e k)))
    (hΨ₂ : ∀ i < n, ∀ k ∈ F, MemLp (fun ω ↦ Ψ i ω (e k)) 2 P) :
    IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ hsStepApprox e F τ Ψ n (s : ℝ) ω)
      (fun u ω ↦ cylindricalElemIntegral e β (fun i ↦ min (τ i) u) Ψ F n ω) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let S : ℝ≥0 → Ω → (U →L[ℝ] H) := fun s ω ↦ hsStepApprox e F τ Ψ n (s : ℝ) ω
  let E : ℝ≥0 → Ω → H :=
    fun u ω ↦ cylindricalElemIntegral e β (fun i ↦ min (τ i) u) Ψ F n ω
  have hS_prog : IsStronglyProgressiveOn ℱ T S := hsStepApprox_isStronglyProgressiveOn e T hΨm
  have hS_hs (t : ℝ≥0) (_ : t ≤ T) (ω : Ω) : (S t ω).IsHilbertSchmidt :=
    isHilbertSchmidt_hsStepApprox e F τ Ψ n (t : ℝ) ω
  have hS_int_base :=
    integrable_hsStepApprox_norm_sq (ℱ := ℱ) (P := P) e (T := T) le_rfl hτ hΨm hΨ₂
  have hS_ae_eq (t : ℝ≥0) (ω : Ω) :
      ∫ s in Set.Icc (0 : ℝ) t, (S s.toNNReal ω).hilbertSchmidtNorm ^ 2 =
        ∫ s in Set.Icc (0 : ℝ) t, (hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2 :=
    setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
      simp only [S, Real.coe_toNNReal s hs.1]
  have hS_int_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ (S s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Set.Icc 0 T) :=
    Eventually.of_forall fun ω ↦
      (hS_int_base.1 ω).congr_fun (fun s hs ↦ by simp only [S, Real.coe_toNNReal s hs.1])
        measurableSet_Icc
  have hS_int : Integrable (fun ω ↦
      ∫ s in Set.Icc (0 : ℝ) T, (S s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
    hS_int_base.2.congr (Eventually.of_forall fun ω ↦ (hS_ae_eq T ω).symm)
  have hE_mart := martingale_cylindricalElemIntegral_min hβ e hτ hΨm hΨ₂
  have hE_cont (ω : Ω) : Continuous (fun u : ℝ≥0 ↦ E u ω) := by
    refine continuous_finsetSum (Finset.range n) fun i _ ↦
      continuous_finsetSum F fun k _ ↦ ?_
    exact (((hβ.continuous_path k ω).comp (continuous_const.min continuous_id)).sub
      ((hβ.continuous_path k ω).comp (continuous_const.min continuous_id))).smul continuous_const
  have hE_sup : HasContinuousSupMoment ℱ P T 2 E :=
    ⟨fun t _ ↦ hE_mart.stronglyAdapted t, fun ω ↦ (hE_cont ω).continuousOn,
      (memLp_and_integral_sq_sSup_norm_Iic_le hE_mart (Eventually.of_forall hE_cont) T
        (memLp_cylindricalElemIntegral_min hβ.isCylindricalPreBrownian e hτ hΨm hΨ₂ T)).1⟩
  have hE_zero (ω : Ω) : E 0 ω = 0 := by
    simp [E, cylindricalElemIntegral_apply]
  have hE_mean (t : ℝ≥0) (_ : t ≤ T) : ∫ ω, E t ω ∂P = 0 := by
    have h0 := hE_mart.setIntegral_eq (bot_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
    have hbot : ∀ ω, cylindricalElemIntegral e β (fun i ↦ min (τ i) ⊥) Ψ F n ω = 0 := fun ω ↦ by
      simpa only [show (⊥ : ℝ≥0) = 0 from rfl] using hE_zero ω
    simpa only [setIntegral_univ, hbot, integral_zero] using h0.symm
  have hE_iso (t : ℝ≥0) (_ : t ≤ T) :
      ∫ ω, ‖E t ω‖ ^ 2 ∂P =
        ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, (S s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
    have h0 := integral_norm_sq_cylindricalElemIntegral_sub_eq hβ.isCylindricalPreBrownian e
      (n₂ := 0) (F₂ := ∅) (Ψ₂ := fun _ _ ↦ 0)
      hτ (monotoneOn_const (c := (0 : ℝ≥0))) hΨm hΨ₂
      (fun _ _ _ _ ↦ stronglyMeasurable_zero) (fun _ _ _ _ ↦ MemLp.zero) t
    have hzero (ω : Ω) :
        cylindricalElemIntegral e β (fun _ : ℕ ↦ min (0 : ℝ≥0) t)
          (fun _ _ ↦ (0 : U →L[ℝ] H)) (∅ : Finset κ) 0 ω = 0 := by
      simp [cylindricalElemIntegral_apply]
    have hstep0 (s : ℝ) (ω : Ω) :
        hsStepApprox e (∅ : Finset κ) (fun _ : ℕ ↦ (0 : ℝ≥0))
          (fun _ _ ↦ (0 : U →L[ℝ] H)) 0 s ω = 0 := by
      simp [hsStepApprox_def]
    simp_rw [hzero, hstep0, sub_zero] at h0
    exact h0.trans (integral_congr_ae (Eventually.of_forall fun ω ↦ (hS_ae_eq t ω).symm))
  have hE_tendsto : ∀ t ≤ T, ∀ (n' : ℕ → ℕ) (F' : ℕ → Finset κ) (τ' : ℕ → ℕ → ℝ≥0)
      (Ψ' : ℕ → ℕ → Ω → (U →L[ℝ] H)),
      (∀ m, MonotoneOn (τ' m) (Set.Iic (n' m))) →
      (∀ m, ∀ i < n' m, ∀ k ∈ F' m, StronglyMeasurable[ℱ (τ' m i)] (fun ω ↦ Ψ' m i ω (e k))) →
      (∀ m, ∀ i < n' m, ∀ k ∈ F' m, MemLp (fun ω ↦ Ψ' m i ω (e k)) 2 P) →
      Tendsto (fun m ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
        (S s.toNNReal ω -
          hsStepApprox e (F' m) (τ' m) (Ψ' m) (n' m) s ω).hilbertSchmidtNorm ^ 2) ∂P)
        atTop (𝓝 0) →
      Tendsto (fun m ↦ ∫ ω,
        ‖cylindricalElemIntegral e β (fun i ↦ min (τ' m i) t) (Ψ' m) (F' m) (n' m) ω -
          E t ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
    intro t _ n' F' τ' Ψ' hτ' hΨ'm hΨ'₂ hlim
    refine hlim.congr fun m ↦ ?_
    rw [integral_norm_sq_cylindricalElemIntegral_sub_eq hβ.isCylindricalPreBrownian e
      (hτ' m) hτ (hΨ'm m) (hΨ'₂ m) hΨm hΨ₂ t]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_)
    have hneg : hsStepApprox e (F' m) (τ' m) (Ψ' m) (n' m) s ω -
        hsStepApprox e F τ Ψ n s ω =
        (-1 : ℝ) • (S s.toNNReal ω - hsStepApprox e (F' m) (τ' m) (Ψ' m) (n' m) s ω) := by
      simp [S, Real.coe_toNNReal s hs.1]
    rw [hneg, ContinuousLinearMap.hilbertSchmidtNorm_smul]
    simp
  exact ⟨hS_prog, hS_hs, hS_int_ae, hS_int, hE_sup, hE_zero, hE_mean, hE_iso, hE_tendsto⟩

omit [CompleteSpace U] [TopologicalSpace.SeparableSpace U]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- Exact formula for an increment `E(r + h) - E(r)` of an elementary cylindrical integral when
`[r, r + h]` lies inside a single grid cell `[τ i, τ (i + 1)]`. -/
theorem cylindricalElemIntegral_sub_on_cell
    {n : ℕ} {F : Finset κ} {τ : ℕ → ℝ≥0} {Ψ : ℕ → Ω → (U →L[ℝ] H)}
    (hτ : MonotoneOn τ (Set.Iic n)) {i : ℕ} (hi : i < n)
    {s u : ℝ≥0} (h1 : τ i ≤ s) (h2 : s ≤ u) (h3 : u ≤ τ (i + 1)) (ω : Ω) :
    cylindricalElemIntegral e β (fun j ↦ min (τ j) u) Ψ F n ω -
        cylindricalElemIntegral e β (fun j ↦ min (τ j) s) Ψ F n ω =
      ∑ k ∈ F, (β k u ω - β k s ω) • Ψ i ω (e k) := by
  simp only [cylindricalElemIntegral_apply, ← Finset.sum_sub_distrib, ← sub_smul]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [min_eq_left (h1.trans h2), min_eq_left h1, min_eq_right h3,
      min_eq_right (h2.trans h3)]
    congr 1; ring
  · intro j hj hji
    have hj' := Finset.mem_range.mp hj
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · have hle1 : τ (j + 1) ≤ τ i :=
        hτ (Set.mem_Iic.mpr (Nat.succ_le_of_lt hj')) (Set.mem_Iic.mpr hi.le)
          (Nat.succ_le_of_lt hlt)
      have hle0 : τ j ≤ τ (j + 1) :=
        hτ (Set.mem_Iic.mpr hj'.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hj')) (Nat.le_succ j)
      rw [min_eq_left (hle1.trans (h1.trans h2)),
        min_eq_left (hle0.trans (hle1.trans (h1.trans h2))),
        min_eq_left (hle1.trans h1), min_eq_left (hle0.trans (hle1.trans h1))]
      simp
    · have hge0 : τ (i + 1) ≤ τ j :=
        hτ (Set.mem_Iic.mpr (Nat.succ_le_of_lt hi)) (Set.mem_Iic.mpr hj'.le)
          (Nat.succ_le_of_lt hgt)
      have hge1 : τ j ≤ τ (j + 1) :=
        hτ (Set.mem_Iic.mpr hj'.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hj')) (Nat.le_succ j)
      rw [min_eq_right (h3.trans (hge0.trans hge1)), min_eq_right (h3.trans hge0),
        min_eq_right ((h2.trans h3).trans (hge0.trans hge1)),
        min_eq_right ((h2.trans h3).trans hge0)]
      simp
  · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot

end SteklovWienerQuadVar

end ProbabilityTheory
