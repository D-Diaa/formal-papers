module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.RenormBounds
public import PaperLib.Probability.SingularSPDE.KpzColeHopf.FeynmanKac
public import PaperLib.Probability.SingularSPDE.KpzColeHopf.SheChaos
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Markov Moment and Spatial Increment Bounds for Torus Brownian Motion

This module establishes the general Brownian-path moment and spatial-shift increment bounds for
time-integrated torus functions along `torusBM`:

* `integral_pow_torusBM_integral_le`: inductive Markov moment bound
  $\mathbb{E}[(\int_0^b F(a + u, x + \sqrt{2}B_u)\,\mathrm{d}u)^m]
  \le \sqrt{m!}\,(4(\sqrt{T} + 1) L)^m\,b^{m/2}$.
* `integral_torusBM_shift_sub_sq_le`: two-point spatial-shift $L^2$ increment bound
  $\mathbb{E}[(\int_0^t (f(u, \mathrm{torusBM}\,x\,u) -
  f(u, \mathrm{torusBM}\,(x + h)\,u))\,\mathrm{d}u)^2]
  \le 128 L^2 (\sqrt{T} + 1) T^{3/4} |r|^{1/2}$.
-/

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory.KpzColeHopf

section MarkovMoments

private lemma torusHeatKernel1D_le_rpow {T t : ℝ} (ht : 0 < t) (htT : t ≤ T)
    (x : UnitAddTorus (Fin 1)) :
    torusHeatKernel1D t x ≤ (Real.sqrt T + 1) * t ^ (-(1 / 2 : ℝ)) := by
  have hbase := torusHeatKernel1D_le ht x
  have hsqrt_t : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
    rw [Real.rpow_neg ht.le, Real.sqrt_eq_rpow]
  have hpi : (1 : ℝ) ≤ 2 * Real.sqrt Real.pi := by
    have h1 : (1 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.two_le_pi]
    linarith
  have hterm1 : (1 : ℝ) ≤ Real.sqrt T * t ^ (-(1 / 2 : ℝ)) := by
    rw [hsqrt_t]
    have hst : Real.sqrt t ≤ Real.sqrt T := Real.sqrt_le_sqrt htT
    calc (1 : ℝ) = Real.sqrt t * (Real.sqrt t)⁻¹ :=
          (mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne').symm
      _ ≤ Real.sqrt T * (Real.sqrt t)⁻¹ :=
          mul_le_mul_of_nonneg_right hst (inv_nonneg.mpr (Real.sqrt_nonneg t))
  have hterm2 : (2 * Real.sqrt (Real.pi * t))⁻¹ ≤ t ^ (-(1 / 2 : ℝ)) := by
    rw [hsqrt_t, Real.sqrt_mul Real.pi_pos.le t, ← mul_assoc]
    have hpos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    rw [inv_le_inv₀ (by positivity) hpos]
    nlinarith
  linarith

private lemma torusHeatFlow1D_le_of_nonneg {T t : ℝ} (ht : 0 < t) (htT : t ≤ T)
    {g : UnitAddTorus (Fin 1) → ℝ} (hg : Continuous g) (hg_nn : ∀ z, 0 ≤ g z)
    (x : UnitAddTorus (Fin 1)) :
    torusHeatFlow1D g t x ≤ (Real.sqrt T + 1) * t ^ (-(1 / 2 : ℝ)) * ∫ z, g z := by
  rw [torusHeatFlow1D_of_pos g ht x]
  have hg_int : Integrable g volume :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlhs_int : Integrable (fun y ↦ torusHeatKernel1D t (x - y) * g y) volume :=
    ((continuous_torusHeatKernel1D ht).comp (continuous_const.sub continuous_id) |>.mul hg)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul]
  exact integral_mono hlhs_int (hg_int.const_mul _) fun y ↦
    mul_le_mul_of_nonneg_right (torusHeatKernel1D_le_rpow ht htT (x - y)) (hg_nn y)

private lemma abs_torusHeatFlow1D_shift_sub_le {t : ℝ} (ht : 0 < t)
    {g : UnitAddTorus (Fin 1) → ℝ} (hg : Continuous g) (r : ℝ)
    (x : UnitAddTorus (Fin 1)) :
    |torusHeatFlow1D (fun z ↦ g z - g (z + torusQuotient 1 fun _ ↦ r)) t x| ≤
      4 * |r| ^ (1 / 2 : ℝ) * t ^ (-(3 / 4 : ℝ)) * ∫ z, |g z| := by
  let h : UnitAddTorus (Fin 1) := torusQuotient 1 fun _ ↦ r
  have hg_int : Integrable g volume :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk_c : Continuous (torusHeatKernel1D t) := continuous_torusHeatKernel1D ht
  have hi1 : Integrable (fun z ↦ torusHeatKernel1D t (x - z) * g z) volume :=
    ((hk_c.comp (continuous_const.sub continuous_id)).mul hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun z ↦ torusHeatKernel1D t (x - z) * g (z + h)) volume :=
    ((hk_c.comp (continuous_const.sub continuous_id)).mul
      (hg.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hshift : ∫ z, torusHeatKernel1D t (x - z) * g (z + h) =
      ∫ z, torusHeatKernel1D t ((x - z) - torusQuotient 1 fun _ ↦ -r) * g z := by
    have htr := integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus (Fin 1))))
      (fun z : UnitAddTorus (Fin 1) ↦ torusHeatKernel1D t (x - (z - h)) * g z) h
    have heq1 :
        (fun z : UnitAddTorus (Fin 1) ↦ torusHeatKernel1D t (x - ((z + h) - h)) * g (z + h)) =
        fun z ↦ torusHeatKernel1D t (x - z) * g (z + h) := funext fun z ↦ by
      rw [add_sub_cancel_right]
    rw [heq1] at htr
    rw [htr]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    have harg : x - (z - h) = (x - z) - torusQuotient 1 fun _ ↦ -r := by
      have hneg : -(torusQuotient 1 fun _ ↦ -r) = h := by
        dsimp only [h]; ext i; simp only [torusQuotient_apply, Pi.neg_apply]
        rw [← QuotientAddGroup.mk_neg, neg_neg]
      rw [sub_eq_add_neg (x - z), hneg]; abel
    dsimp only; rw [harg]
  have hrewrite : torusHeatFlow1D (fun z ↦ g z - g (z + h)) t x =
      ∫ z, (torusHeatKernel1D t (x - z) -
        torusHeatKernel1D t ((x - z) - torusQuotient 1 fun _ ↦ -r)) * g z := by
    rw [torusHeatFlow1D_of_pos _ ht x]
    simp_rw [mul_sub]
    rw [integral_sub hi1 hi2, hshift, ← integral_sub hi1]
    · simp_rw [← sub_mul]
    · exact ((hk_c.comp ((continuous_const.sub continuous_id).sub continuous_const)).mul hg)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hrewrite, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  have hdom_int : Integrable (fun z ↦ 4 * |r| ^ (1 / 2 : ℝ) * t ^ (-(3 / 4 : ℝ)) * |g z|) volume :=
    hg_int.abs.const_mul _
  have hlhs_int : Integrable (fun z ↦ ‖(torusHeatKernel1D t (x - z) -
      torusHeatKernel1D t ((x - z) - torusQuotient 1 fun _ ↦ -r)) * g z‖) volume :=
    (((hk_c.comp (continuous_const.sub continuous_id)).sub
      (hk_c.comp ((continuous_const.sub continuous_id).sub continuous_const))).mul hg).norm
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine integral_mono hlhs_int hdom_int fun z ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  have hk_bd := torusHeatKernel1D_sub_le ht (x - z) (-r)
  rw [abs_neg] at hk_bd
  exact mul_le_mul_of_nonneg_right hk_bd (abs_nonneg _)

private lemma integral_pow_div_factorial_right {g : ℝ → ℝ} (hg : Continuous g) (m : ℕ) (b : ℝ) :
    ∫ u in (0 : ℝ)..b, g u * ((∫ v in u..b, g v) ^ m / (m.factorial : ℝ)) =
      (∫ v in (0 : ℝ)..b, g v) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  let G : ℝ → ℝ := fun u ↦ ∫ v in u..b, g v
  have hG_deriv : ∀ u : ℝ, HasDerivAt G (-g u) u := fun u ↦ by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 u)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    have hG_eq : G = fun u ↦ (∫ v in (0 : ℝ)..b, g v) - ∫ v in (0 : ℝ)..u, g v := funext fun u ↦ by
      dsimp only [G]
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg.intervalIntegrable 0 u) (hg.intervalIntegrable u b)
      linarith
    rw [hG_eq]
    exact ((hasDerivAt_const u (∫ v in (0 : ℝ)..b, g v)).sub h1).congr_deriv (zero_sub _)
  let F : ℝ → ℝ := fun u ↦ -(G u ^ (m + 1) / ((m + 1).factorial : ℝ))
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (g u * (G u ^ m / (m.factorial : ℝ))) u := fun u ↦ by
    have hpow := (hG_deriv u).pow (m + 1)
    have hdiv := hpow.div_const (((m + 1).factorial : ℕ) : ℝ)
    have hneg := hdiv.neg
    refine hneg.congr_deriv ?_
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfne : (m.factorial : ℝ) ≠ 0 := by positivity
    rw [hfac, Nat.add_sub_cancel]; field_simp [hne, hfne]
  have hcont_int : Continuous fun u ↦ g u * (G u ^ m / (m.factorial : ℝ)) := by
    have hG_c : Continuous G := continuous_iff_continuousAt.mpr fun u ↦ (hG_deriv u).continuousAt
    exact hg.mul ((hG_c.pow m).div_const _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hF_deriv u) (hcont_int.intervalIntegrable 0 b)
  rw [hftc]
  dsimp only [F, G]
  rw [intervalIntegral.integral_same, zero_pow (Nat.succ_ne_zero m), zero_div, neg_zero, zero_sub,
    neg_neg]

private lemma measurable_indicator_of_continuousOn {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {s : Set X} (hs : IsClosed s)
    {f : X → ℝ} (hf : ContinuousOn f s) : Measurable (s.indicator f) := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  obtain ⟨V, hV, hVs⟩ := continuousOn_iff'.1 hf U hU
  by_cases h0 : (0 : ℝ) ∈ U
  · have heq : s.indicator f ⁻¹' U = (V ∩ s) ∪ sᶜ := by
      ext x; by_cases hx : x ∈ s
      · simp only [mem_preimage, indicator_of_mem hx, mem_union, mem_inter_iff, mem_compl_iff,
          hx, and_true, not_true_eq_false, or_false]
        constructor
        · intro hfx; have hm : x ∈ f ⁻¹' U ∩ s := ⟨hfx, hx⟩; rw [hVs] at hm; exact hm.1
        · intro hVx; have hm : x ∈ V ∩ s := ⟨hVx, hx⟩; rw [← hVs] at hm; exact hm.1
      · simp [mem_preimage, hx, h0]
    rw [heq]
    exact (hV.measurableSet.inter hs.measurableSet).union hs.measurableSet.compl
  · have heq : s.indicator f ⁻¹' U = V ∩ s := by
      ext x; by_cases hx : x ∈ s
      · simp only [mem_preimage, indicator_of_mem hx, mem_inter_iff, hx, and_true]
        constructor
        · intro hfx; have hm : x ∈ f ⁻¹' U ∩ s := ⟨hfx, hx⟩; rw [hVs] at hm; exact hm.1
        · intro hVx; have hm : x ∈ V ∩ s := ⟨hVx, hx⟩; rw [← hVs] at hm; exact hm.1
      · simp [mem_preimage, hx, h0]
    rw [heq]
    exact hV.measurableSet.inter hs.measurableSet

private lemma continuousOn_setIntegral_Ioc_left {b M : ℝ} (hM : 0 ≤ M)
    {G : ℝ × C(ℝ≥0, ℝ) → ℝ} (hG_c : Continuous G)
    (hG_bd : ∀ v ∈ Ioc (0 : ℝ) b, ∀ γ : C(ℝ≥0, ℝ), ‖G (v, γ)‖ ≤ M) :
    ContinuousOn (fun p : ℝ × C(ℝ≥0, ℝ) ↦ ∫ v in Ioc p.1 b, G (v, p.2))
      (Icc (0 : ℝ) b ×ˢ univ) := by
  have heq : EqOn (fun p : ℝ × C(ℝ≥0, ℝ) ↦ ∫ v in Ioc p.1 b, G (v, p.2))
      (fun p : ℝ × C(ℝ≥0, ℝ) ↦
        ∫ v in Ioc (0 : ℝ) b, (Ioc p.1 b).indicator (fun v ↦ G (v, p.2)) v)
      (Icc (0 : ℝ) b ×ˢ univ) := fun p hp ↦ by
    dsimp only
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_left hp.1.1)]
  refine ContinuousOn.congr ?_ heq
  intro p _
  refine continuousWithinAt_of_dominated (bound := fun _ ↦ M) ?_ ?_
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
  · refine Eventually.of_forall fun q ↦ ?_
    have hc : Continuous fun v : ℝ ↦ G (v, q.2) :=
      hG_c.comp (continuous_id.prodMk continuous_const)
    exact (hc.measurable.indicator measurableSet_Ioc).aestronglyMeasurable
  · refine Eventually.of_forall fun q ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    by_cases hvp : v ∈ Ioc q.1 b
    · rw [indicator_of_mem (s := Ioc q.1 b) hvp]
      exact hG_bd v hv q.2
    · rw [indicator_of_notMem (s := Ioc q.1 b) hvp, norm_zero]; exact hM
  · have hne_ae : ∀ᵐ v ∂(volume.restrict (Ioc (0 : ℝ) b)), v ≠ p.1 := by
      rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_ae] with v hv hvne
    have hcont_val : Continuous fun q : ℝ × C(ℝ≥0, ℝ) ↦ G (v, q.2) :=
      hG_c.comp (continuous_const.prodMk continuous_snd)
    rcases lt_or_gt_of_ne hvne with hlt | hgt
    · have hev : ∀ᶠ q in 𝓝[Icc (0 : ℝ) b ×ˢ univ] p,
          (Ioc q.1 b).indicator (fun w ↦ G (w, q.2)) v = 0 := by
        have ho : IsOpen {q : ℝ × C(ℝ≥0, ℝ) | v < q.1} :=
          isOpen_lt continuous_const continuous_fst
        refine Filter.mem_of_superset (nhdsWithin_le_nhds (ho.mem_nhds hlt)) fun q hq ↦ ?_
        have hnot : v ∉ Ioc q.1 b := fun hm ↦ not_lt.mpr hm.1.le hq
        exact indicator_of_notMem hnot (fun w ↦ G (w, q.2))
      have hnot_p : v ∉ Ioc p.1 b := fun hm ↦ not_lt.mpr hm.1.le hlt
      have h0 : (Ioc p.1 b).indicator (fun w ↦ G (w, p.2)) v = 0 :=
        indicator_of_notMem hnot_p (fun w ↦ G (w, p.2))
      rw [ContinuousWithinAt, h0]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · have hev : ∀ᶠ q in 𝓝[Icc (0 : ℝ) b ×ˢ univ] p,
          (Ioc q.1 b).indicator (fun w ↦ G (w, q.2)) v = G (v, q.2) := by
        have ho : IsOpen {q : ℝ × C(ℝ≥0, ℝ) | q.1 < v} :=
          isOpen_lt continuous_fst continuous_const
        refine Filter.mem_of_superset (nhdsWithin_le_nhds (ho.mem_nhds hgt)) fun q hq ↦ ?_
        have hmem_q : v ∈ Ioc q.1 b := ⟨hq, hv.2⟩
        exact indicator_of_mem hmem_q (fun w ↦ G (w, q.2))
      have hmem_p : v ∈ Ioc p.1 b := ⟨hgt, hv.2⟩
      have h1v : (Ioc p.1 b).indicator (fun w ↦ G (w, p.2)) v = G (v, p.2) :=
        indicator_of_mem hmem_p (fun w ↦ G (w, p.2))
      exact hcont_val.continuousWithinAt.congr_of_eventuallyEq hev h1v

/-- **Inductive Markov moment bound for additive functionals of `torusBM`**: if
$F : \mathbb{R} \times \mathbb{T}^1 \to \mathbb{R}_{\ge 0}$ is continuous with spatial $L^1$ norm
$\int_{\mathbb{T}^1} F(u, z)\,\mathrm{d}z \le L$ for all $u \in [a, a + b]$, then for every
$m \in \mathbb{N}$ and $b \in [0, T]$,
$$\mathbb{E}\!\left[\left(\int_0^b F(a + u, x + \sqrt{2}\,B_u)\,\mathrm{d}u\right)^m\right]
  \le \sqrt{m!}\,\big(4(\sqrt{T} + 1) L\big)^m\,b^{m/2}.$$ -/
public theorem integral_pow_torusBM_integral_le {T L : ℝ} (hL : 0 ≤ L)
    {F : ℝ × UnitAddTorus (Fin 1) → ℝ} (hF_c : Continuous F) (hF_nn : ∀ z, 0 ≤ F z)
    (hF_L1 : ∀ u : ℝ, ∫ z : UnitAddTorus (Fin 1), F (u, z) ≤ L) :
    ∀ (m : ℕ) (a b : ℝ), 0 ≤ b → b ≤ T → ∀ x : UnitAddTorus (Fin 1),
      ∫ om, (∫ u in Ioc (0 : ℝ) b, F (a + u, torusBM x u om)) ^ m ∂stdWienerInfinitePi ≤
        Real.sqrt (m.factorial : ℝ) * (4 * (Real.sqrt T + 1) * L) ^ m *
          b ^ ((m : ℝ) / 2) := by
  -- Prove the normalized version dividing by `m!` by induction on `m`
  have hnorm : ∀ (m : ℕ) (a b : ℝ), 0 ≤ b → b ≤ T → ∀ x : UnitAddTorus (Fin 1),
      ∫ om, (∫ u in Ioc (0 : ℝ) b, F (a + u, torusBM x u om)) ^ m / (m.factorial : ℝ)
          ∂stdWienerInfinitePi ≤
        (4 * (Real.sqrt T + 1) * L) ^ m / Real.sqrt (m.factorial : ℝ) *
          b ^ ((m : ℝ) / 2) := by
    intro m
    induction m with
    | zero =>
      intro a b hb _ x
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Real.sqrt_one, one_mul,
        Nat.cast_zero, zero_div, Real.rpow_zero, integral_const, probReal_univ, one_smul, le_rfl]
    | succ m ih =>
      intro a b hb hbT x
      rcases hb.eq_or_lt with rfl | hb_pos
      · simp only [Ioc_self, Measure.restrict_empty, integral_zero_measure,
          zero_pow (Nat.succ_ne_zero m), zero_div, integral_zero]
        positivity
      -- Bound `F` on the compact set `[a, a + b] × 𝕋¹`
      have hcomp : IsCompact (Icc a (a + b) ×ˢ (univ : Set (UnitAddTorus (Fin 1)))) :=
        isCompact_Icc.prod isCompact_univ
      obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hF_c.continuousOn
      let M : ℝ := max 0 M₀
      have hM_nn : 0 ≤ M := le_max_left _ _
      have hF_le : ∀ u ∈ Icc (0 : ℝ) b, ∀ y : UnitAddTorus (Fin 1), F (a + u, y) ≤ M :=
        fun u hu y ↦ by
          have h1 := hM₀ (a + u, y) ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, mem_univ y⟩
          rw [Real.norm_of_nonneg (hF_nn _)] at h1
          exact h1.trans (le_max_right _ _)
      -- Rewrite the `(m + 1)`-th power via `integral_pow_div_factorial_right` and Fubini
      have hstep_pt : ∀ om,
          (∫ u in Ioc (0 : ℝ) b, F (a + u, torusBM x u om)) ^ (m + 1) / ((m + 1).factorial : ℝ) =
          ∫ u in Ioc (0 : ℝ) b,
            F (a + u, torusBM x u om) *
              ((∫ v in Ioc u b, F (a + v, torusBM x v om)) ^ m / (m.factorial : ℝ)) := fun om ↦ by
        let g : ℝ → ℝ := fun u ↦ F (a + u, torusBM x u om)
        have hg_c : Continuous g := hF_c.comp
          ((continuous_const.add continuous_id).prodMk (continuous_torusBM x om))
        rw [← intervalIntegral.integral_of_le hb, ← integral_pow_div_factorial_right hg_c m b,
          intervalIntegral.integral_of_le hb]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        rw [intervalIntegral.integral_of_le hu.2]
      simp_rw [hstep_pt]
      let K : ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun u om ↦
        F (a + u, torusBM x u om) *
          ((∫ v in Ioc u b, F (a + v, torusBM x v om)) ^ m / (m.factorial : ℝ))
      have hK_bd : ∀ u ∈ Ioc (0 : ℝ) b, ∀ om, ‖K u om‖ ≤ M * ((M * b) ^ m / (m.factorial : ℝ)) :=
        fun u hu om ↦ by
          have hI_nn : 0 ≤ ∫ v in Ioc u b, F (a + v, torusBM x v om) :=
            setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hF_nn _
          have hI_le : ∫ v in Ioc u b, F (a + v, torusBM x v om) ≤ M * b := by
            have hc : Continuous fun v ↦ F (a + v, torusBM x v om) :=
              hF_c.comp ((continuous_const.add continuous_id).prodMk (continuous_torusBM x om))
            calc ∫ v in Ioc u b, F (a + v, torusBM x v om)
                ≤ ∫ _ in Ioc u b, M := setIntegral_mono_on hc.integrableOn_Ioc
                  (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                  fun v hv ↦ hF_le v ⟨hu.1.le.trans hv.1.le, hv.2⟩ _
              _ = (b - u) * M := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
                    ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2)]
              _ ≤ b * M := mul_le_mul_of_nonneg_right (by linarith [hu.1]) hM_nn
              _ = M * b := mul_comm _ _
          have hK_nn : 0 ≤ K u om := mul_nonneg (hF_nn _)
            (div_nonneg (pow_nonneg hI_nn m) (Nat.cast_nonneg _))
          rw [Real.norm_of_nonneg hK_nn]
          exact mul_le_mul (hF_le u ⟨hu.1.le, hu.2⟩ _)
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ hI_nn hI_le m) (Nat.cast_nonneg _))
            (div_nonneg (pow_nonneg hI_nn m) (Nat.cast_nonneg _)) hM_nn
      -- Joint measurability of `K` via continuity on `ℝ × C(ℝ≥0, ℝ)`
      let Kpath : ℝ × C(ℝ≥0, ℝ) → ℝ := fun p ↦
        F (a + p.1, x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * p.2 p.1.toNNReal) *
          ((∫ v in Ioc p.1 b,
            F (a + v, x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * p.2 v.toNNReal)) ^ m /
            (m.factorial : ℝ))
      have hK_eq_path : ∀ om u, K u om = Kpath (u, gluedWienerPath om) := fun om u ↦ by
        dsimp only [K, Kpath]
        simp_rw [torusBM_apply, gluedWienerPath_apply]
      have hKpath_c : ContinuousOn Kpath (Icc (0 : ℝ) b ×ˢ univ) := by
        have h1 : Continuous fun p : ℝ × C(ℝ≥0, ℝ) ↦
            F (a + p.1, x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * p.2 p.1.toNNReal) :=
          hF_c.comp ((continuous_const.add continuous_fst).prodMk
            (continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
              (continuous_pi fun _ ↦ continuous_const.mul
                (continuous_eval.comp (continuous_snd.prodMk
                  (continuous_real_toNNReal.comp continuous_fst)))))))
        have h2 : ContinuousOn (fun p : ℝ × C(ℝ≥0, ℝ) ↦
            ∫ v in Ioc p.1 b,
              F (a + v, x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * p.2 v.toNNReal))
            (Icc (0 : ℝ) b ×ˢ univ) :=
          continuousOn_setIntegral_Ioc_left hM_nn h1 fun v hv γ ↦ by
            rw [Real.norm_of_nonneg (hF_nn _)]
            exact hF_le v ⟨hv.1.le, hv.2⟩ _
        exact h1.continuousOn.mul ((h2.pow m).div_const _)
      have hK_prod_int : Integrable (fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦ K p.2 p.1)
          (stdWienerInfinitePi.prod ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) b))) := by
        have hmap : Measurable fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦
            (p.2, gluedWienerPath p.1) :=
          measurable_snd.prodMk (measurable_gluedWienerPath.comp measurable_fst)
        have hmeas_ind : Measurable ((Icc (0 : ℝ) b ×ˢ univ).indicator Kpath) :=
          measurable_indicator_of_continuousOn (isClosed_Icc.prod isClosed_univ) hKpath_c
        have hae_eq : (fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦ K p.2 p.1) =ᵐ[
            stdWienerInfinitePi.prod ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) b))]
            fun p ↦ (Icc (0 : ℝ) b ×ˢ univ).indicator Kpath (p.2, gluedWienerPath p.1) := by
          have hae_u : ∀ᵐ p ∂(stdWienerInfinitePi.prod
              ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) b))), p.2 ∈ Ioc (0 : ℝ) b :=
            Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd) |>.mpr
              (.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioc)
          filter_upwards [hae_u] with p hp
          rw [indicator_of_mem (s := Icc (0 : ℝ) b ×ˢ univ) ⟨⟨hp.1.le, hp.2⟩, mem_univ _⟩,
            hK_eq_path]
        refine Integrable.of_bound
          ((hmeas_ind.comp hmap).aestronglyMeasurable.congr hae_eq.symm)
          (M * ((M * b) ^ m / (m.factorial : ℝ))) ?_
        have hae_u : ∀ᵐ p ∂(stdWienerInfinitePi.prod
            ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) b))), p.2 ∈ Ioc (0 : ℝ) b :=
          Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd) |>.mpr
            (.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioc)
        filter_upwards [hae_u] with p hp
        exact hK_bd p.2 hp p.1
      rw [integral_integral_swap hK_prod_int]
      -- Bound the inner `om` expectation for each `u ∈ Ioo 0 b` by path-space Markov + IH
      have hinner_bd : ∀ u ∈ Ioo (0 : ℝ) b,
          ∫ om, K u om ∂stdWienerInfinitePi ≤
            ((Real.sqrt T + 1) * L * u ^ (-(1 / 2 : ℝ))) *
              ((4 * (Real.sqrt T + 1) * L) ^ m / Real.sqrt (m.factorial : ℝ) *
                (b - u) ^ ((m : ℝ) / 2)) := fun u hu ↦ by
        have hu_nn : 0 ≤ u := hu.1.le
        have hbu_nn : 0 ≤ b - u := sub_nonneg.mpr hu.2.le
        let H : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ := fun p ↦
          let y : UnitAddTorus (Fin 1) :=
            x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * p.1 u.toNNReal
          F (a + u, y) *
            ((∫ w in Ioc (0 : ℝ) (b - u),
              F (a + u + w, y + torusQuotient 1 fun _ ↦ Real.sqrt 2 * p.2 w.toNNReal)) ^ m /
              (m.factorial : ℝ))
        have hH_c : Continuous H := by
          have hy_c : Continuous fun p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦
              x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * p.1 u.toNNReal :=
            continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
              (continuous_pi fun _ ↦ continuous_const.mul
                ((continuous_eval_const u.toNNReal).comp continuous_fst)))
          have h1 : Continuous fun p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦
              F (a + u, x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * p.1 u.toNNReal) :=
            hF_c.comp (continuous_const.prodMk hy_c)
          have h2 : Continuous fun p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦
              ∫ w in Ioc (0 : ℝ) (b - u),
                F (a + u + w,
                  (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * p.1 u.toNNReal) +
                    torusQuotient 1 fun _ ↦ Real.sqrt 2 * p.2 w.toNNReal) :=
            continuous_of_dominated (bound := fun _ ↦ M)
              (fun p ↦ (hF_c.comp ((continuous_const.add continuous_id).prodMk
                (continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
                  (continuous_pi fun _ ↦ continuous_const.mul
                    (p.2.continuous.comp continuous_real_toNNReal)))))).aestronglyMeasurable)
              (fun _ ↦ by
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
                rw [Real.norm_of_nonneg (hF_nn _)]
                have haeq : a + u + w = a + (u + w) := by ring
                rw [haeq]
                exact hF_le (u + w) ⟨by linarith [hw.1], by linarith [hw.2]⟩ _)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              (.of_forall fun w ↦ hF_c.comp (continuous_const.prodMk
                (hy_c.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
                  (continuous_pi fun _ ↦ continuous_const.mul
                    ((continuous_eval_const w.toNNReal).comp continuous_snd))))))
          exact h1.mul ((h2.pow m).div_const _)
        have hK_eq_H : ∀ om, K u om =
            H (truncPath u.toNNReal (gluedWienerPath om),
              shiftPath u.toNNReal (gluedWienerPath om)) := fun om ↦ by
          dsimp only [K, H]
          have hy_eq : x + torusQuotient 1 (fun _ ↦
              Real.sqrt 2 * truncPath u.toNNReal (gluedWienerPath om) u.toNNReal) =
              torusBM x u om := by
            rw [truncPath_apply, min_self, gluedWienerPath_apply, torusBM_apply]
          rw [hy_eq]
          congr 2
          have htr := integral_add_right_eq_self (μ := (volume : Measure ℝ))
            (fun v : ℝ ↦ (Ioc u b).indicator (fun v ↦ F (a + v, torusBM x v om)) v) u
          rw [← integral_indicator measurableSet_Ioc, ← htr]
          have hrew :
              (fun w : ℝ ↦ (Ioc u b).indicator (fun v ↦ F (a + v, torusBM x v om)) (w + u)) =
              (Ioc (0 : ℝ) (b - u)).indicator (fun w ↦ F (a + (w + u), torusBM x (w + u) om)) := by
            funext w
            by_cases hw : w ∈ Ioc (0 : ℝ) (b - u)
            · have hw' : w + u ∈ Ioc u b := ⟨by linarith [hw.1], by linarith [hw.2]⟩
              rw [indicator_of_mem hw, indicator_of_mem hw']
            · have hw' : w + u ∉ Ioc u b := fun h ↦ hw ⟨by linarith [h.1], by linarith [h.2]⟩
              rw [indicator_of_notMem hw, indicator_of_notMem hw']
          rw [hrew, integral_indicator measurableSet_Ioc]
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ ?_
          have haeq : a + (w + u) = a + u + w := by ring
          have hbm : torusBM x (w + u) om =
              torusBM x u om + torusQuotient 1 fun _ ↦
                Real.sqrt 2 * shiftPath u.toNNReal (gluedWienerPath om) w.toNNReal := by
            rw [torusBM_apply, torusBM_apply, shiftPath_apply, gluedWienerPath_apply,
              gluedWienerPath_apply, add_assoc, ← torusQuotient_add]
            congr 1; ext i; simp only [torusQuotient_apply, Pi.add_apply]
            have hwu : (w + u).toNNReal = u.toNNReal + w.toNNReal := by
              rw [add_comm, Real.toNNReal_add hu_nn hw.1.le]
            rw [hwu]; congr 1; ring
          rw [haeq, hbm]
        have hH_bd : ∀ p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)),
            ‖H (truncPath u.toNNReal (gluedWienerPath p.1), gluedWienerPath p.2)‖ ≤
              M * ((M * b) ^ m / (m.factorial : ℝ)) := fun p ↦ by
          dsimp only [H]
          have hI_nn : 0 ≤ ∫ w in Ioc (0 : ℝ) (b - u),
              F (a + u + w,
                (x + torusQuotient 1 fun _ ↦
                  Real.sqrt 2 * truncPath u.toNNReal (gluedWienerPath p.1) u.toNNReal) +
                  torusQuotient 1 fun _ ↦ Real.sqrt 2 * gluedWienerPath p.2 w.toNNReal) :=
            setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hF_nn _
          have hI_le : ∫ w in Ioc (0 : ℝ) (b - u),
              F (a + u + w,
                (x + torusQuotient 1 fun _ ↦
                  Real.sqrt 2 * truncPath u.toNNReal (gluedWienerPath p.1) u.toNNReal) +
                  torusQuotient 1 fun _ ↦ Real.sqrt 2 * gluedWienerPath p.2 w.toNNReal) ≤
              M * b := by
            have hc : Continuous fun w ↦
                F (a + u + w,
                  (x + torusQuotient 1 fun _ ↦
                    Real.sqrt 2 * truncPath u.toNNReal (gluedWienerPath p.1) u.toNNReal) +
                    torusQuotient 1 fun _ ↦ Real.sqrt 2 * gluedWienerPath p.2 w.toNNReal) :=
              hF_c.comp ((continuous_const.add continuous_id).prodMk
                (continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
                  (continuous_pi fun _ ↦ continuous_const.mul
                    ((gluedWienerPath p.2).continuous.comp continuous_real_toNNReal)))))
            calc _ ≤ ∫ _ in Ioc (0 : ℝ) (b - u), M := setIntegral_mono_on hc.integrableOn_Ioc
                  (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                  fun w hw ↦ by
                    have haeq : a + u + w = a + (u + w) := by ring
                    rw [haeq]; exact hF_le (u + w) ⟨by linarith [hw.1], by linarith [hw.2]⟩ _
              _ = (b - u) * M := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
                    sub_zero, ENNReal.toReal_ofReal hbu_nn]
              _ ≤ b * M := mul_le_mul_of_nonneg_right (by linarith [hu.1]) hM_nn
              _ = M * b := mul_comm _ _
          rw [Real.norm_of_nonneg (mul_nonneg (hF_nn _)
            (div_nonneg (pow_nonneg hI_nn m) (Nat.cast_nonneg _)))]
          exact mul_le_mul (hF_le u ⟨hu_nn, hu.2.le⟩ _)
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ hI_nn hI_le m) (Nat.cast_nonneg _))
            (div_nonneg (pow_nonneg hI_nn m) (Nat.cast_nonneg _)) hM_nn
        have hH_int : Integrable
            (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
              H (truncPath u.toNNReal (gluedWienerPath p.1), gluedWienerPath p.2))
            (stdWienerInfinitePi.prod stdWienerInfinitePi) :=
          Integrable.of_bound
            (hH_c.measurable.comp (((measurable_truncPath u.toNNReal).comp
              (measurable_gluedWienerPath.comp measurable_fst)).prodMk
              (measurable_gluedWienerPath.comp measurable_snd))).aestronglyMeasurable
            (M * ((M * b) ^ m / (m.factorial : ℝ))) (.of_forall hH_bd)
        simp_rw [hK_eq_H]
        rw [integral_truncPath_shiftPath u.toNNReal hH_c.measurable hH_int]
        let Cih : ℝ := (4 * (Real.sqrt T + 1) * L) ^ m / Real.sqrt (m.factorial : ℝ) *
          (b - u) ^ ((m : ℝ) / 2)
        have hCih_nn : 0 ≤ Cih := by dsimp only [Cih]; positivity
        have hstep1 : ∀ om₁,
            ∫ om₂, H (truncPath u.toNNReal (gluedWienerPath om₁), gluedWienerPath om₂)
                ∂stdWienerInfinitePi ≤
              F (a + u, torusBM x u om₁) * Cih := fun om₁ ↦ by
          dsimp only [H]
          have hy_eq : x + torusQuotient 1 (fun _ ↦
              Real.sqrt 2 * truncPath u.toNNReal (gluedWienerPath om₁) u.toNNReal) =
              torusBM x u om₁ := by
            rw [truncPath_apply, min_self, gluedWienerPath_apply, torusBM_apply]
          rw [hy_eq, integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (hF_nn _)
          have hbm_eq : ∀ om₂ w,
              torusBM x u om₁ + torusQuotient 1 (fun _ ↦
                Real.sqrt 2 * gluedWienerPath om₂ w.toNNReal) =
              torusBM (torusBM x u om₁) w om₂ := fun om₂ w ↦ by
            rw [torusBM_apply (torusBM x u om₁), gluedWienerPath_apply]
          simp_rw [hbm_eq]
          exact ih (a + u) (b - u) hbu_nn (by linarith) (torusBM x u om₁)
        have hFu_c : Continuous fun z : UnitAddTorus (Fin 1) ↦ F (a + u, z) :=
          hF_c.comp (continuous_const.prodMk continuous_id)
        have hF_om1_int : Integrable (fun om₁ ↦ F (a + u, torusBM x u om₁)) stdWienerInfinitePi :=
          Integrable.of_bound
            (hFu_c.measurable.comp (measurable_torusBM x u)).aestronglyMeasurable
            M (.of_forall fun om₁ ↦ by
              rw [Real.norm_of_nonneg (hF_nn _)]; exact hF_le u ⟨hu_nn, hu.2.le⟩ _)
        refine (integral_mono hH_int.integral_prod_left (hF_om1_int.mul_const Cih) hstep1).trans ?_
        rw [integral_mul_const, integral_torusBM_eq_torusHeatFlow1D hu_nn hFu_c x]
        refine mul_le_mul_of_nonneg_right ?_ hCih_nn
        refine (torusHeatFlow1D_le_of_nonneg hu.1 (hu.2.le.trans hbT)
          hFu_c (fun z ↦ hF_nn _) x).trans ?_
        calc (Real.sqrt T + 1) * u ^ (-(1 / 2 : ℝ)) * ∫ z, F (a + u, z)
            ≤ (Real.sqrt T + 1) * u ^ (-(1 / 2 : ℝ)) * L :=
              mul_le_mul_of_nonneg_left (hF_L1 (a + u)) (by positivity)
          _ = (Real.sqrt T + 1) * L * u ^ (-(1 / 2 : ℝ)) := by ring
      -- Integrate the upper bound over `u ∈ Ioo 0 b` via `integral_rpow_neg_half_mul_pow_le`
      have hIoc_eq_Ioo : ∫ u in Ioc (0 : ℝ) b, ∫ om, K u om ∂stdWienerInfinitePi =
          ∫ u in Ioo (0 : ℝ) b, ∫ om, K u om ∂stdWienerInfinitePi :=
        integral_Ioc_eq_integral_Ioo
      rw [hIoc_eq_Ioo]
      let α : ℝ := (Real.sqrt T + 1) * L *
        ((4 * (Real.sqrt T + 1) * L) ^ m / Real.sqrt (m.factorial : ℝ))
      have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
      have hbeta_eq : ∫ u in Ioo (0 : ℝ) b, u ^ (-(1 / 2 : ℝ)) * (b - u) ^ ((m : ℝ) / 2) =
          ∫ v in Ioo (0 : ℝ) b, (b - v) ^ (-(1 / 2 : ℝ)) * v ^ ((m : ℝ) / 2) := by
        have hsub : (fun v : ℝ ↦ b - v) ⁻¹' Ioo (0 : ℝ) b = Ioo (0 : ℝ) b := by
          ext v; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
            constructor <;> linarith
        have htr := integral_sub_left_eq_self
          (fun u : ℝ ↦ (Ioo (0 : ℝ) b).indicator
            (fun u ↦ u ^ (-(1 / 2 : ℝ)) * (b - u) ^ ((m : ℝ) / 2)) u) volume b
        rw [← integral_indicator measurableSet_Ioo, ← htr]
        simp_rw [← indicator_comp_right, hsub, integral_indicator measurableSet_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ by
          dsimp only [Function.comp_apply]; rw [sub_sub_cancel]
      have hbeta_int : IntegrableOn
          (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ)) * (b - u) ^ ((m : ℝ) / 2)) (Ioo (0 : ℝ) b) := by
        have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) b) :=
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))).1
            |>.mono_set Ioo_subset_Ioc_self
        refine (h1.mul_const (b ^ ((m : ℝ) / 2))).mono'
          (((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _))
            |>.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _)
          (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _))]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sub_nonneg.mpr hu.2.le) (by linarith [hu.1]) (by positivity))
          (Real.rpow_nonneg hu.1.le _)
      have hlhs_int : IntegrableOn (fun u ↦ ∫ om, K u om ∂stdWienerInfinitePi) (Ioo (0 : ℝ) b) :=
        IntegrableOn.mono_set hK_prod_int.integral_prod_right Ioo_subset_Ioc_self
      have hmono := setIntegral_mono_on hlhs_int (hbeta_int.const_mul α) measurableSet_Ioo
        fun u hu ↦ (hinner_bd u hu).trans_eq (by dsimp only [α]; ring)
      refine hmono.trans ?_
      rw [integral_const_mul, hbeta_eq]
      have hbeta_bd := integral_rpow_neg_half_mul_pow_le m hb
      have hsq_le : (4 / Real.sqrt ((m : ℝ) + 2)) ≤ 4 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        exact Real.sqrt_le_sqrt (by push_cast; linarith)
      have hfac_eq : Real.sqrt ((m + 1).factorial : ℝ) =
          Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt (m.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
      calc α * ∫ v in Ioo (0 : ℝ) b, (b - v) ^ (-(1 / 2 : ℝ)) * v ^ ((m : ℝ) / 2)
          ≤ α * (4 / Real.sqrt ((m : ℝ) + 2) * b ^ (((m : ℝ) + 1) / 2)) :=
            mul_le_mul_of_nonneg_left hbeta_bd hα_nn
        _ ≤ α * (4 / Real.sqrt ((m + 1 : ℕ) : ℝ) * b ^ (((m : ℝ) + 1) / 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hsq_le (Real.rpow_nonneg hb _)) hα_nn
        _ = (4 * (Real.sqrt T + 1) * L) ^ (m + 1) / Real.sqrt ((m + 1).factorial : ℝ) *
              b ^ (((m + 1 : ℕ) : ℝ) / 2) := by
            rw [hfac_eq]; push_cast [α]; ring
  intro m a b hb hbT x
  have h1 := hnorm m a b hb hbT x
  rw [integral_div] at h1
  have hfpos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h2 := mul_le_mul_of_nonneg_right h1 hfpos.le
  rw [div_mul_cancel₀ _ hfpos.ne'] at h2
  refine h2.trans_eq ?_
  have hsq : (m.factorial : ℝ) / Real.sqrt (m.factorial : ℝ) = Real.sqrt (m.factorial : ℝ) := by
    rw [div_eq_iff (Real.sqrt_pos.mpr hfpos).ne', Real.mul_self_sqrt hfpos.le]
  calc (4 * (Real.sqrt T + 1) * L) ^ m / Real.sqrt (m.factorial : ℝ) *
        b ^ ((m : ℝ) / 2) * (m.factorial : ℝ)
      = ((m.factorial : ℝ) / Real.sqrt (m.factorial : ℝ)) *
        (4 * (Real.sqrt T + 1) * L) ^ m * b ^ ((m : ℝ) / 2) := by ring
    _ = Real.sqrt (m.factorial : ℝ) * (4 * (Real.sqrt T + 1) * L) ^ m * b ^ ((m : ℝ) / 2) := by
        rw [hsq]

/-- **2-point spatial increment $L^2$ bound for additive functionals of `torusBM`**: for any
continuous $f : \mathbb{R} \times \mathbb{T}^1 \to \mathbb{R}$ with spatial $L^1$ norm
$\int_{\mathbb{T}^1} |f(u, z)|\,\mathrm{d}z \le L$, any $t \in [0, T]$, and any $r \in \mathbb{R}$
with $h = \mathrm{torusQuotient}\,1\,(\mathrm{const}\,r)$,
$$\mathbb{E}\!\left[\left(\int_0^t \big(f(u, \mathrm{torusBM}\,0\,u)
  - f(u, \mathrm{torusBM}\,0\,u + h)\big)\,\mathrm{d}u\right)^2\right]
  \le 128\,L^2\,(\sqrt{T} + 1)\,T^{3/4}\,|r|^{1/2}.$$ -/
public theorem integral_torusBM_shift_sub_sq_le {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {f : ℝ × UnitAddTorus (Fin 1) → ℝ} (hf_c : Continuous f)
    (hf_L1 : ∀ u : ℝ, ∫ z : UnitAddTorus (Fin 1), |f (u, z)| ≤ L)
    {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (r : ℝ) :
    let h : UnitAddTorus (Fin 1) := torusQuotient 1 fun _ ↦ r
    ∫ om, (∫ u in Ioc (0 : ℝ) t,
        (f (u, torusBM 0 u om) - f (u, torusBM 0 u om + h))) ^ 2 ∂stdWienerInfinitePi ≤
      128 * L ^ 2 * (Real.sqrt T + 1) * T ^ (3 / 4 : ℝ) * |r| ^ (1 / 2 : ℝ) := by
  intro h
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [Ioc_self, Measure.restrict_empty, integral_zero_measure, zero_pow two_ne_zero,
      integral_zero]
    positivity
  let g : ℝ × UnitAddTorus (Fin 1) → ℝ := fun p ↦ f p - f (p.1, p.2 + h)
  have hg_c : Continuous g :=
    hf_c.sub (hf_c.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))
  have hcomp : IsCompact (Icc (0 : ℝ) t ×ˢ (univ : Set (UnitAddTorus (Fin 1)))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hg_c.continuousOn
  let M : ℝ := max 0 M₀
  have hM_nn : 0 ≤ M := le_max_left _ _
  have hg_le : ∀ u ∈ Icc (0 : ℝ) t, ∀ y : UnitAddTorus (Fin 1), |g (u, y)| ≤ M := fun u hu y ↦
    (Real.norm_eq_abs _ ▸ hM₀ (u, y) ⟨hu, mem_univ y⟩).trans (le_max_right _ _)
  have hsq_pt : ∀ om, (∫ u in Ioc (0 : ℝ) t, g (u, torusBM 0 u om)) ^ 2 =
      2 * ∫ u in Ioc (0 : ℝ) t, g (u, torusBM 0 u om) *
        ∫ v in Ioc u t, g (v, torusBM 0 v om) := fun om ↦ by
    have hgc : Continuous fun u ↦ g (u, torusBM 0 u om) :=
      hg_c.comp (continuous_id.prodMk (continuous_torusBM 0 om))
    have h1 := integral_pow_div_factorial_right hgc 1 t
    simp only [Nat.factorial_one, Nat.cast_one, div_one, pow_one] at h1
    rw [intervalIntegral.integral_of_le ht] at h1
    have h2 : ∫ u in Ioc (0 : ℝ) t, g (u, torusBM 0 u om) * ∫ v in u..t, g (v, torusBM 0 v om) =
        ∫ u in Ioc (0 : ℝ) t, g (u, torusBM 0 u om) * ∫ v in Ioc u t, g (v, torusBM 0 v om) :=
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        rw [intervalIntegral.integral_of_le hu.2]
    rw [h2] at h1
    rw [← intervalIntegral.integral_of_le ht]; linarith
  change ∫ om, (∫ u in Ioc (0 : ℝ) t, g (u, torusBM 0 u om)) ^ 2 ∂stdWienerInfinitePi ≤ _
  simp_rw [hsq_pt]
  rw [integral_const_mul]
  let K : ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun u om ↦
    g (u, torusBM 0 u om) * ∫ v in Ioc u t, g (v, torusBM 0 v om)
  have hK_bd : ∀ u ∈ Ioc (0 : ℝ) t, ∀ om, ‖K u om‖ ≤ M * (M * t) := fun u hu om ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have hc : Continuous fun v ↦ g (v, torusBM 0 v om) :=
      hg_c.comp (continuous_id.prodMk (continuous_torusBM 0 om))
    have hI : |∫ v in Ioc u t, g (v, torusBM 0 v om)| ≤ M * t := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ v in Ioc u t, ‖g (v, torusBM 0 v om)‖
          ≤ ∫ _ in Ioc u t, M := setIntegral_mono_on hc.norm.integrableOn_Ioc
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
            fun v hv ↦ Real.norm_eq_abs _ ▸ hg_le v ⟨hu.1.le.trans hv.1.le, hv.2⟩ _
        _ = (t - u) * M := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2)]
        _ ≤ t * M := mul_le_mul_of_nonneg_right (by linarith [hu.1]) hM_nn
        _ = M * t := mul_comm _ _
    exact mul_le_mul (hg_le u ⟨hu.1.le, hu.2⟩ _) hI (abs_nonneg _) hM_nn
  have hK_prod_int : Integrable (fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦ K p.2 p.1)
      (stdWienerInfinitePi.prod ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) t))) := by
    let Kpath : ℝ × C(ℝ≥0, ℝ) → ℝ := fun p ↦
      g (p.1, torusQuotient 1 fun _ ↦ Real.sqrt 2 * p.2 p.1.toNNReal) *
        ∫ v in Ioc p.1 t, g (v, torusQuotient 1 fun _ ↦ Real.sqrt 2 * p.2 v.toNNReal)
    have hK_eq_path : ∀ om u, K u om = Kpath (u, gluedWienerPath om) := fun om u ↦ by
      dsimp only [K, Kpath]; simp_rw [torusBM_apply, zero_add, gluedWienerPath_apply]
    have hKpath_c : ContinuousOn Kpath (Icc (0 : ℝ) t ×ˢ univ) := by
      have h1 : Continuous fun p : ℝ × C(ℝ≥0, ℝ) ↦
          g (p.1, torusQuotient 1 fun _ ↦ Real.sqrt 2 * p.2 p.1.toNNReal) :=
        hg_c.comp (continuous_fst.prodMk ((isOpenQuotientMap_torusQuotient 1).continuous.comp
          (continuous_pi fun _ ↦ continuous_const.mul
            (continuous_eval.comp (continuous_snd.prodMk
              (continuous_real_toNNReal.comp continuous_fst))))))
      have h2 : ContinuousOn (fun p : ℝ × C(ℝ≥0, ℝ) ↦
          ∫ v in Ioc p.1 t, g (v, torusQuotient 1 fun _ ↦ Real.sqrt 2 * p.2 v.toNNReal))
          (Icc (0 : ℝ) t ×ˢ univ) :=
        continuousOn_setIntegral_Ioc_left hM_nn h1 fun v hv _ ↦ by
          rw [Real.norm_eq_abs]; exact hg_le v ⟨hv.1.le, hv.2⟩ _
      exact h1.continuousOn.mul h2
    have hmap : Measurable fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦ (p.2, gluedWienerPath p.1) :=
      measurable_snd.prodMk (measurable_gluedWienerPath.comp measurable_fst)
    have hmeas_ind : Measurable ((Icc (0 : ℝ) t ×ˢ univ).indicator Kpath) :=
      measurable_indicator_of_continuousOn (isClosed_Icc.prod isClosed_univ) hKpath_c
    have hae_u : ∀ᵐ p ∂(stdWienerInfinitePi.prod
        ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) t))), p.2 ∈ Ioc (0 : ℝ) t :=
      Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd) |>.mpr
        (.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioc)
    have hae_eq : (fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦ K p.2 p.1) =ᵐ[
        stdWienerInfinitePi.prod ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) t))]
        fun p ↦ (Icc (0 : ℝ) t ×ˢ univ).indicator Kpath (p.2, gluedWienerPath p.1) := by
      filter_upwards [hae_u] with p hp
      rw [indicator_of_mem (s := Icc (0 : ℝ) t ×ˢ univ) ⟨⟨hp.1.le, hp.2⟩, mem_univ _⟩, hK_eq_path]
    refine Integrable.of_bound ((hmeas_ind.comp hmap).aestronglyMeasurable.congr hae_eq.symm)
      (M * (M * t)) ?_
    filter_upwards [hae_u] with p hp; exact hK_bd p.2 hp p.1
  rw [integral_integral_swap hK_prod_int, integral_Ioc_eq_integral_Ioo]
  -- Bound the inner `om` integral for each `u ∈ Ioo 0 t` via Markov splitting at `u`
  have hinner_bd : ∀ u ∈ Ioo (0 : ℝ) t,
      ∫ om, K u om ∂stdWienerInfinitePi ≤
        (32 * L ^ 2 * (Real.sqrt T + 1) * T ^ (1 / 4 : ℝ) * |r| ^ (1 / 2 : ℝ)) *
          u ^ (-(1 / 2 : ℝ)) := fun u hu ↦ by
    have hu_nn : 0 ≤ u := hu.1.le
    have htu_nn : 0 ≤ t - u := sub_nonneg.mpr hu.2.le
    let H : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ := fun p ↦
      let y : UnitAddTorus (Fin 1) := torusQuotient 1 fun _ ↦ Real.sqrt 2 * p.1 u.toNNReal
      g (u, y) * ∫ w in Ioc (0 : ℝ) (t - u),
        g (u + w, y + torusQuotient 1 fun _ ↦ Real.sqrt 2 * p.2 w.toNNReal)
    have hH_c : Continuous H := by
      have hy_c : Continuous fun p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦
          torusQuotient 1 fun _ ↦ Real.sqrt 2 * p.1 u.toNNReal :=
        (isOpenQuotientMap_torusQuotient 1).continuous.comp
          (continuous_pi fun _ ↦ continuous_const.mul
            ((continuous_eval_const u.toNNReal).comp continuous_fst))
      have h1 : Continuous fun p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦
          g (u, torusQuotient 1 fun _ ↦ Real.sqrt 2 * p.1 u.toNNReal) :=
        hg_c.comp (continuous_const.prodMk hy_c)
      have h2 : Continuous fun p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦
          ∫ w in Ioc (0 : ℝ) (t - u),
            g (u + w, (torusQuotient 1 fun _ ↦ Real.sqrt 2 * p.1 u.toNNReal) +
              torusQuotient 1 fun _ ↦ Real.sqrt 2 * p.2 w.toNNReal) :=
        continuous_of_dominated (bound := fun _ ↦ M)
          (fun p ↦ (hg_c.comp ((continuous_const.add continuous_id).prodMk
            (continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
              (continuous_pi fun _ ↦ continuous_const.mul
                (p.2.continuous.comp continuous_real_toNNReal)))))).aestronglyMeasurable)
          (fun _ ↦ by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
            rw [Real.norm_eq_abs]; exact hg_le (u + w) ⟨by linarith [hw.1], by linarith [hw.2]⟩ _)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (.of_forall fun w ↦ hg_c.comp (continuous_const.prodMk
            (hy_c.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
              (continuous_pi fun _ ↦ continuous_const.mul
                ((continuous_eval_const w.toNNReal).comp continuous_snd))))))
      exact h1.mul h2
    have hK_eq_H : ∀ om, K u om =
        H (truncPath u.toNNReal (gluedWienerPath om),
          shiftPath u.toNNReal (gluedWienerPath om)) := fun om ↦ by
      dsimp only [K, H]
      have hy_eq : (torusQuotient 1 fun _ ↦
          Real.sqrt 2 * truncPath u.toNNReal (gluedWienerPath om) u.toNNReal) =
          torusBM 0 u om := by
        rw [truncPath_apply, min_self, gluedWienerPath_apply, torusBM_apply, zero_add]
      rw [hy_eq]
      congr 1
      have htr := integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun v : ℝ ↦ (Ioc u t).indicator (fun v ↦ g (v, torusBM 0 v om)) v) u
      rw [← integral_indicator measurableSet_Ioc, ← htr]
      have hrew : (fun w : ℝ ↦ (Ioc u t).indicator (fun v ↦ g (v, torusBM 0 v om)) (w + u)) =
          (Ioc (0 : ℝ) (t - u)).indicator (fun w ↦ g (w + u, torusBM 0 (w + u) om)) := by
        funext w
        by_cases hw : w ∈ Ioc (0 : ℝ) (t - u)
        · have hw' : w + u ∈ Ioc u t := ⟨by linarith [hw.1], by linarith [hw.2]⟩
          rw [indicator_of_mem hw, indicator_of_mem hw']
        · have hw' : w + u ∉ Ioc u t := fun h ↦ hw ⟨by linarith [h.1], by linarith [h.2]⟩
          rw [indicator_of_notMem hw, indicator_of_notMem hw']
      rw [hrew, integral_indicator measurableSet_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ ?_
      have hbm : torusBM 0 (w + u) om =
          torusBM 0 u om + torusQuotient 1 fun _ ↦
            Real.sqrt 2 * shiftPath u.toNNReal (gluedWienerPath om) w.toNNReal := by
        rw [torusBM_apply, torusBM_apply, zero_add, zero_add, shiftPath_apply,
          gluedWienerPath_apply, gluedWienerPath_apply, ← torusQuotient_add]
        ext i; simp only [torusQuotient_apply, Pi.add_apply]
        have hwu : (w + u).toNNReal = u.toNNReal + w.toNNReal := by
          rw [add_comm, Real.toNNReal_add hu_nn hw.1.le]
        rw [hwu]; congr 1; ring
      rw [hbm, add_comm w u]
    have hH_int : Integrable
        (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
          H (truncPath u.toNNReal (gluedWienerPath p.1), gluedWienerPath p.2))
        (stdWienerInfinitePi.prod stdWienerInfinitePi) := by
      refine Integrable.of_bound
        (hH_c.measurable.comp (((measurable_truncPath u.toNNReal).comp
          (measurable_gluedWienerPath.comp measurable_fst)).prodMk
          (measurable_gluedWienerPath.comp measurable_snd))).aestronglyMeasurable
        (M * (M * t)) (.of_forall fun p ↦ ?_)
      dsimp only [H]
      rw [Real.norm_eq_abs, abs_mul]
      have hc : Continuous fun w ↦
          g (u + w, (torusQuotient 1 fun _ ↦
            Real.sqrt 2 * truncPath u.toNNReal (gluedWienerPath p.1) u.toNNReal) +
            torusQuotient 1 fun _ ↦ Real.sqrt 2 * gluedWienerPath p.2 w.toNNReal) :=
        hg_c.comp ((continuous_const.add continuous_id).prodMk
          (continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
            (continuous_pi fun _ ↦ continuous_const.mul
              ((gluedWienerPath p.2).continuous.comp continuous_real_toNNReal)))))
      have hI : |∫ w in Ioc (0 : ℝ) (t - u),
          g (u + w, (torusQuotient 1 fun _ ↦
            Real.sqrt 2 * truncPath u.toNNReal (gluedWienerPath p.1) u.toNNReal) +
            torusQuotient 1 fun _ ↦ Real.sqrt 2 * gluedWienerPath p.2 w.toNNReal)| ≤ M * t := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        calc _ ≤ ∫ _ in Ioc (0 : ℝ) (t - u), M := setIntegral_mono_on hc.norm.integrableOn_Ioc
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
              fun w hw ↦
                Real.norm_eq_abs _ ▸ hg_le (u + w) ⟨by linarith [hw.1], by linarith [hw.2]⟩ _
          _ = (t - u) * M := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
                ENNReal.toReal_ofReal htu_nn]
          _ ≤ t * M := mul_le_mul_of_nonneg_right (by linarith [hu.1]) hM_nn
          _ = M * t := mul_comm _ _
      exact mul_le_mul (hg_le u ⟨hu_nn, hu.2.le⟩ _) hI (abs_nonneg _) hM_nn
    simp_rw [hK_eq_H]
    rw [integral_truncPath_shiftPath u.toNNReal hH_c.measurable hH_int]
    -- Bound the inner `om₂` integral uniformly in `y = torusBM 0 u om₁`
    have hinner_om2 : ∀ y : UnitAddTorus (Fin 1),
        |∫ om₂, (∫ w in Ioc (0 : ℝ) (t - u), g (u + w, torusBM y w om₂)) ∂stdWienerInfinitePi| ≤
          16 * L * T ^ (1 / 4 : ℝ) * |r| ^ (1 / 2 : ℝ) := fun y ↦ by
      have hprod_w : Integrable (fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦
            g (u + p.2, torusBM y p.2 p.1))
          (stdWienerInfinitePi.prod ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) (t - u)))) := by
        have hm : Measurable fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦
            g (u + p.2, torusBM y p.2 p.1) := by
          have hc : Continuous fun q : C(ℝ≥0, ℝ) × ℝ ↦
              g (u + q.2, y + torusQuotient 1 fun _ ↦ Real.sqrt 2 * q.1 q.2.toNNReal) :=
            hg_c.comp ((continuous_const.add continuous_snd).prodMk
              (continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
                (continuous_pi fun _ ↦ continuous_const.mul
                  (continuous_eval.comp (continuous_fst.prodMk
                    (continuous_real_toNNReal.comp continuous_snd)))))))
          have heq : (fun p : (ℕ → C(unitInterval, ℝ)) × ℝ ↦ g (u + p.2, torusBM y p.2 p.1)) =
              fun p ↦ g (u + p.2, y + torusQuotient 1 fun _ ↦
                Real.sqrt 2 * gluedWienerPath p.1 p.2.toNNReal) := funext fun p ↦ by
            rw [torusBM_apply, gluedWienerPath_apply]
          rw [heq]
          exact hc.measurable.comp ((measurable_gluedWienerPath.comp measurable_fst).prodMk
            measurable_snd)
        refine Integrable.of_bound hm.aestronglyMeasurable M ?_
        have hae_w : ∀ᵐ p ∂(stdWienerInfinitePi.prod
            ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) (t - u)))), p.2 ∈ Ioc (0 : ℝ) (t - u) :=
          Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd) |>.mpr
            (.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioc)
        filter_upwards [hae_w] with p hp
        rw [Real.norm_eq_abs]; exact hg_le (u + p.2) ⟨by linarith [hp.1], by linarith [hp.2]⟩ _
      rw [integral_integral_swap hprod_w, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hrpow_int : IntegrableOn (fun w : ℝ ↦ w ^ (-(3 / 4 : ℝ))) (Ioc (0 : ℝ) (t - u)) :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(3 / 4 : ℝ))).1
      have hdom_bd : ∀ w ∈ Ioc (0 : ℝ) (t - u),
          ‖∫ om₂, g (u + w, torusBM y w om₂) ∂stdWienerInfinitePi‖ ≤
            (4 * L * |r| ^ (1 / 2 : ℝ)) * w ^ (-(3 / 4 : ℝ)) := fun w hw ↦ by
        have hguw_c : Continuous fun z : UnitAddTorus (Fin 1) ↦ g (u + w, z) :=
          hg_c.comp (continuous_const.prodMk continuous_id)
        have hfuw_c : Continuous fun z : UnitAddTorus (Fin 1) ↦ f (u + w, z) :=
          hf_c.comp (continuous_const.prodMk continuous_id)
        rw [Real.norm_eq_abs, integral_torusBM_eq_torusHeatFlow1D hw.1.le hguw_c y]
        refine (abs_torusHeatFlow1D_shift_sub_le hw.1 hfuw_c r y).trans ?_
        have hw_pos : 0 < w := hw.1
        calc 4 * |r| ^ (1 / 2 : ℝ) * w ^ (-(3 / 4 : ℝ)) * ∫ z, |f (u + w, z)|
            ≤ 4 * |r| ^ (1 / 2 : ℝ) * w ^ (-(3 / 4 : ℝ)) * L :=
              mul_le_mul_of_nonneg_left (hf_L1 (u + w)) (by positivity)
          _ = (4 * L * |r| ^ (1 / 2 : ℝ)) * w ^ (-(3 / 4 : ℝ)) := by ring
      refine (setIntegral_mono_on hprod_w.integral_prod_right.norm
        (hrpow_int.const_mul _) measurableSet_Ioc hdom_bd).trans ?_
      rw [integral_const_mul, ← intervalIntegral.integral_of_le htu_nn,
        integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(3 / 4 : ℝ)))]
      have h0 : (0 : ℝ) ^ (-(3 / 4 : ℝ) + 1) = 0 := Real.zero_rpow (by norm_num)
      have hexp : -(3 / 4 : ℝ) + 1 = 1 / 4 := by norm_num
      rw [h0, sub_zero, hexp]
      have htu_pow : (t - u) ^ (1 / 4 : ℝ) ≤ T ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow htu_nn (by linarith [hu.1]) (by norm_num)
      calc (4 * L * |r| ^ (1 / 2 : ℝ)) * ((t - u) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ))
          = 16 * L * (t - u) ^ (1 / 4 : ℝ) * |r| ^ (1 / 2 : ℝ) := by ring
        _ ≤ 16 * L * T ^ (1 / 4 : ℝ) * |r| ^ (1 / 2 : ℝ) := by
            gcongr
    have hpt_om1 : ∀ om₁,
        ∫ om₂, H (truncPath u.toNNReal (gluedWienerPath om₁), gluedWienerPath om₂)
            ∂stdWienerInfinitePi ≤
          |g (u, torusBM 0 u om₁)| * (16 * L * T ^ (1 / 4 : ℝ) * |r| ^ (1 / 2 : ℝ)) := fun om₁ ↦ by
      dsimp only [H]
      have hy_eq : (torusQuotient 1 fun _ ↦
          Real.sqrt 2 * truncPath u.toNNReal (gluedWienerPath om₁) u.toNNReal) =
          torusBM 0 u om₁ := by
        rw [truncPath_apply, min_self, gluedWienerPath_apply, torusBM_apply, zero_add]
      rw [hy_eq, integral_const_mul]
      have hbm_eq : ∀ om₂ w,
          torusBM 0 u om₁ + torusQuotient 1 (fun _ ↦
            Real.sqrt 2 * gluedWienerPath om₂ w.toNNReal) =
          torusBM (torusBM 0 u om₁) w om₂ := fun om₂ w ↦ by
        rw [torusBM_apply (torusBM 0 u om₁), gluedWienerPath_apply]
      simp_rw [hbm_eq]
      calc g (u, torusBM 0 u om₁) *
            ∫ om₂, (∫ w in Ioc (0 : ℝ) (t - u), g (u + w, torusBM (torusBM 0 u om₁) w om₂))
              ∂stdWienerInfinitePi
          ≤ |g (u, torusBM 0 u om₁) *
              ∫ om₂, (∫ w in Ioc (0 : ℝ) (t - u), g (u + w, torusBM (torusBM 0 u om₁) w om₂))
                ∂stdWienerInfinitePi| := le_abs_self _
        _ = |g (u, torusBM 0 u om₁)| *
              |∫ om₂, (∫ w in Ioc (0 : ℝ) (t - u), g (u + w, torusBM (torusBM 0 u om₁) w om₂))
                ∂stdWienerInfinitePi| := abs_mul _ _
        _ ≤ |g (u, torusBM 0 u om₁)| * (16 * L * T ^ (1 / 4 : ℝ) * |r| ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hinner_om2 (torusBM 0 u om₁)) (abs_nonneg _)
    have hgu_abs_c : Continuous fun z : UnitAddTorus (Fin 1) ↦ |g (u, z)| :=
      (hg_c.comp (continuous_const.prodMk continuous_id)).abs
    have hg_abs_int : Integrable (fun om₁ ↦ |g (u, torusBM 0 u om₁)|) stdWienerInfinitePi :=
      Integrable.of_bound
        (hgu_abs_c.measurable.comp (measurable_torusBM 0 u)).aestronglyMeasurable
        M (.of_forall fun om₁ ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hg_le u ⟨hu_nn, hu.2.le⟩ _)
    refine (integral_mono hH_int.integral_prod_left (hg_abs_int.mul_const _) hpt_om1).trans ?_
    rw [integral_mul_const, integral_torusBM_eq_torusHeatFlow1D hu_nn hgu_abs_c 0]
    have hg_L1 : ∫ z : UnitAddTorus (Fin 1), |g (u, z)| ≤ 2 * L := by
      have hf_i1 : Integrable (fun z ↦ |f (u, z)|) volume :=
        (hf_c.comp (continuous_const.prodMk continuous_id)).abs.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hf_i2 : Integrable (fun z ↦ |f (u, z + h)|) volume :=
        (hf_c.comp (continuous_const.prodMk (continuous_id.add continuous_const))).abs
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc ∫ z, |g (u, z)| ≤ ∫ z, (|f (u, z)| + |f (u, z + h)|) :=
            integral_mono (hgu_abs_c.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
              (hf_i1.add hf_i2) fun z ↦ abs_sub _ _
        _ = (∫ z, |f (u, z)|) + ∫ z, |f (u, z + h)| := integral_add hf_i1 hf_i2
        _ = (∫ z, |f (u, z)|) + ∫ z, |f (u, z)| := by
            rw [integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus (Fin 1))))
              (fun z ↦ |f (u, z)|) h]
        _ ≤ 2 * L := by linarith [hf_L1 u]
    have hP_bd : torusHeatFlow1D (fun z ↦ |g (u, z)|) u 0 ≤
        2 * L * (Real.sqrt T + 1) * u ^ (-(1 / 2 : ℝ)) := by
      refine (torusHeatFlow1D_le_of_nonneg hu.1 (hu.2.le.trans htT)
        hgu_abs_c (fun _ ↦ abs_nonneg _) 0).trans ?_
      calc (Real.sqrt T + 1) * u ^ (-(1 / 2 : ℝ)) * ∫ z, |g (u, z)|
          ≤ (Real.sqrt T + 1) * u ^ (-(1 / 2 : ℝ)) * (2 * L) :=
            mul_le_mul_of_nonneg_left hg_L1 (by positivity)
        _ = 2 * L * (Real.sqrt T + 1) * u ^ (-(1 / 2 : ℝ)) := by ring
    calc torusHeatFlow1D (fun z ↦ |g (u, z)|) u 0 *
          (16 * L * T ^ (1 / 4 : ℝ) * |r| ^ (1 / 2 : ℝ))
        ≤ (2 * L * (Real.sqrt T + 1) * u ^ (-(1 / 2 : ℝ))) *
            (16 * L * T ^ (1 / 4 : ℝ) * |r| ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hP_bd (by positivity)
      _ = (32 * L ^ 2 * (Real.sqrt T + 1) * T ^ (1 / 4 : ℝ) * |r| ^ (1 / 2 : ℝ)) *
            u ^ (-(1 / 2 : ℝ)) := by ring
  have hu_int : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) t) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))).1
      |>.mono_set Ioo_subset_Ioc_self
  have hmono := setIntegral_mono_on
    (IntegrableOn.mono_set hK_prod_int.integral_prod_right Ioo_subset_Ioc_self)
    (hu_int.const_mul _) measurableSet_Ioo hinner_bd
  rw [integral_const_mul] at hmono
  have hu_eval : ∫ u in Ioo (0 : ℝ) t, u ^ (-(1 / 2 : ℝ)) = 2 * t ^ (1 / 2 : ℝ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
      integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)))]
    have h0 : (0 : ℝ) ^ (-(1 / 2 : ℝ) + 1) = 0 := Real.zero_rpow (by norm_num)
    have hexp : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [h0, sub_zero, hexp]; ring
  have ht_half : t ^ (1 / 2 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow ht htT (by norm_num)
  have hT_pow : T ^ (1 / 4 : ℝ) * T ^ (1 / 2 : ℝ) = T ^ (3 / 4 : ℝ) := by
    rcases hT.eq_or_lt with rfl | hT_pos
    · simp [Real.zero_rpow]
    · rw [← Real.rpow_add hT_pos]; norm_num
  calc 2 * ∫ u in Ioo (0 : ℝ) t, ∫ om, K u om ∂stdWienerInfinitePi
      ≤ 2 * ((32 * L ^ 2 * (Real.sqrt T + 1) * T ^ (1 / 4 : ℝ) * |r| ^ (1 / 2 : ℝ)) *
          ∫ u in Ioo (0 : ℝ) t, u ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 2)
    _ = 128 * L ^ 2 * (Real.sqrt T + 1) * (T ^ (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ)) *
          |r| ^ (1 / 2 : ℝ) := by rw [hu_eval]; ring
    _ ≤ 128 * L ^ 2 * (Real.sqrt T + 1) * (T ^ (1 / 4 : ℝ) * T ^ (1 / 2 : ℝ)) *
          |r| ^ (1 / 2 : ℝ) := by gcongr
    _ = 128 * L ^ 2 * (Real.sqrt T + 1) * T ^ (3 / 4 : ℝ) * |r| ^ (1 / 2 : ℝ) := by rw [hT_pow]

end MarkovMoments

end ProbabilityTheory.KpzColeHopf
