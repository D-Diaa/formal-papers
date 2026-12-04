module

public import PaperLib.Probability.StochasticProcess.FractionalVolterraKernel

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Fractional Volterra Drift Inversion and Linear-Drift Identities

This module develops the deterministic Abel–Volterra drift inversion theorem, the closed-form
linear-drift Volterra identity, and `L²` exponent sharpness for the Norros–Valkeila–Virtamo (1999)
fractional Brownian Volterra kernel `fbmVolterraKernel` on `(0, T)` for Hurst exponents
`H ∈ (0, 1)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `ProbabilityTheory.integral_fbmVolterraKernel_mul_eq`: deterministic Abel–Volterra drift
  inversion recovering `∫ s in Set.Ioo 0 t, ξ s` as `∫ s in Set.Ioo 0 t, fbmVolterraKernel H t s *
  β' s` with `L²` density `β' s = (2 * H / fbmConstCH H) * s ^ (H - 1 / 2) * g s`.
* `ProbabilityTheory.integral_fbmVolterraKernel_linearDrift`: exact `L²` norm and Volterra
  evaluation `∫ s in Set.Ioo 0 t, fbmVolterraKernel H t s * β'_lin s = a * t` for linear drift.
* `ProbabilityTheory.integrableOn_rpow_sub_half_sq_iff`,
  `ProbabilityTheory.not_integrableOn_rpow_sub_half_sq_of_one_le`: characterization and `H ≥ 1`
  failure of `L²` integrability of `s ↦ s ^ (1 / 2 - H)` on `(0, T)`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma mul_pos_image_Ioo_zero_one_drift {t : ℝ} (ht : 0 < t) :
    (fun x : ℝ ↦ t * x) '' Ioo 0 1 = Ioo 0 t := by
  ext s
  simp only [mem_image, mem_Ioo]
  exact ⟨fun ⟨x, ⟨hx0, hx1⟩, h⟩ ↦ ⟨h ▸ mul_pos ht hx0, by nlinarith⟩,
    fun ⟨hs0, hst⟩ ↦ ⟨s / t, ⟨div_pos hs0 ht, (div_lt_one ht).mpr hst⟩, mul_div_cancel₀ s ht.ne'⟩⟩

private lemma integral_Ioo_zero_mul_pos_drift {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) :
    (∫ s in Ioo 0 t, f s) = t * ∫ x in Ioo 0 1, f (t * x) := by
  have hinj : InjOn (fun x : ℝ ↦ t * x) (Ioo 0 1) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ ht.ne' h
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun y : ℝ ↦ t * y) t (Ioo 0 1) x :=
    fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul t).hasDerivWithinAt
  rw [← mul_pos_image_Ioo_zero_one_drift ht,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  simp_rw [smul_eq_mul, abs_of_pos ht, integral_const_mul]

private lemma integrableOn_Ioo_rpow_mul_sub_rpow_drift {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ s ^ (a - 1) * (t - s) ^ (b - 1)) (Ioo 0 t) := by
  have hint : IntegrableOn
      (fun s : ℝ ↦ |s - 0| ^ (a - 1) * |s - t| ^ (b - 1)) (Ioo 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
      (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
        (α := a - 1) (β := b - 1) (by linarith) (by linarith))
  refine hint.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [sub_zero, abs_of_pos hs.1, abs_sub_comm, abs_of_pos (sub_pos.mpr hs.2)]

private lemma integral_Ioo_rpow_mul_sub_rpow_drift {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) :
    (∫ s in Ioo 0 t, s ^ (a - 1) * (t - s) ^ (b - 1)) = t ^ (a + b - 1) * beta a b := by
  rw [integral_Ioo_zero_mul_pos_drift ht]
  have hcongr : EqOn
      (fun x : ℝ ↦ (t * x) ^ (a - 1) * (t - t * x) ^ (b - 1))
      (fun x : ℝ ↦ t ^ (a + b - 2) * (x ^ (a - 1) * (1 - x) ^ (b - 1))) (Ioo 0 1) := by
    intro x hx
    dsimp only
    have hsub : t - t * x = t * (1 - x) := by ring
    rw [hsub, Real.mul_rpow ht.le hx.1.le, Real.mul_rpow ht.le (sub_pos.mpr hx.2).le]
    have hpow : t ^ (a - 1) * t ^ (b - 1) = t ^ (a + b - 2) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    calc
      t ^ (a - 1) * x ^ (a - 1) * (t ^ (b - 1) * (1 - x) ^ (b - 1))
          = (t ^ (a - 1) * t ^ (b - 1)) * (x ^ (a - 1) * (1 - x) ^ (b - 1)) := by ring
      _ = t ^ (a + b - 2) * (x ^ (a - 1) * (1 - x) ^ (b - 1)) := by rw [hpow]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow ha hb, ← mul_assoc]
  congr 1
  nth_rw 1 [← Real.rpow_one t]
  rw [← Real.rpow_add ht]
  congr 1
  ring

private lemma integrableOn_Ioo_sub_rpow_pos {α u : ℝ} (hα : -1 < α) (hu : 0 < u) :
    IntegrableOn (fun s : ℝ ↦ (u - s) ^ α) (Ioo 0 u) := by
  refine (integrableOn_Ioo_rpow_mul_sub_rpow_drift (a := 1) (b := α + 1) zero_lt_one
    (by linarith) hu).congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [sub_self, Real.rpow_zero, one_mul, add_sub_cancel_right]

private lemma integral_Ioo_sub_rpow_pos {α u : ℝ} (hα : -1 < α) (hu : 0 < u) :
    (∫ s in Ioo 0 u, (u - s) ^ α) = u ^ (α + 1) / (α + 1) := by
  have hcongr : EqOn (fun s : ℝ ↦ (u - s) ^ α)
      (fun s : ℝ ↦ s ^ ((1 : ℝ) - 1) * (u - s) ^ ((α + 1) - 1)) (Ioo 0 u) := by
    intro s _
    dsimp only
    rw [sub_self, Real.rpow_zero, one_mul, add_sub_cancel_right]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    integral_Ioo_rpow_mul_sub_rpow_drift zero_lt_one (by linarith) hu, beta_one_left (by linarith)]
  have hexp : 1 + (α + 1) - 1 = α + 1 := by ring
  rw [hexp]
  ring

private lemma integrableOn_Ioo_rpow_pos {α u : ℝ} (hα : -1 < α) (hu : 0 < u) :
    IntegrableOn (fun s : ℝ ↦ s ^ α) (Ioo 0 u) := by
  refine (integrableOn_Ioo_rpow_mul_sub_rpow_drift (a := α + 1) (b := 1) (by linarith)
    zero_lt_one hu).congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [sub_self, Real.rpow_zero, mul_one, add_sub_cancel_right]

private lemma integral_Ioo_rpow_pos {α u : ℝ} (hα : -1 < α) (hu : 0 < u) :
    (∫ s in Ioo 0 u, s ^ α) = u ^ (α + 1) / (α + 1) := by
  have hcongr : EqOn (fun s : ℝ ↦ s ^ α)
      (fun s : ℝ ↦ s ^ ((α + 1) - 1) * (u - s) ^ ((1 : ℝ) - 1)) (Ioo 0 u) := by
    intro s _
    dsimp only
    rw [sub_self, Real.rpow_zero, mul_one, add_sub_cancel_right]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    integral_Ioo_rpow_mul_sub_rpow_drift (by linarith) zero_lt_one hu, beta_one_right (by linarith)]
  have hexp : (α + 1) + 1 - 1 = α + 1 := by ring
  rw [hexp]
  ring

private lemma mul_integral_Ioo_rpow_sub_one {α r t : ℝ} (hr0 : 0 < r) (hrt : r < t) :
    α * (∫ u in Ioo r t, u ^ (α - 1)) = t ^ α - r ^ α := by
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ α) (Icc r t) :=
    ContinuousOn.rpow_const continuousOn_id (fun u hu ↦ Or.inl (by simp; linarith [hu.1]))
  have hderiv : ∀ u ∈ Ioo r t, HasDerivAt (fun x : ℝ ↦ x ^ α) (α * u ^ (α - 1)) u :=
    fun u hu ↦ by simpa using (hasDerivAt_id u).rpow_const (Or.inl (lt_trans hr0 hu.1).ne')
  have hd_cont : ContinuousOn (fun u : ℝ ↦ α * u ^ (α - 1)) (Icc r t) :=
    continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id (fun u hu ↦ Or.inl (by simp; linarith [hu.1])))
  have hii : IntervalIntegrable (fun u : ℝ ↦ α * u ^ (α - 1)) volume r t :=
    hd_cont.intervalIntegrable_of_Icc hrt.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrt.le hcont hderiv hii
  rw [intervalIntegral.integral_of_le hrt.le, integral_Ioc_eq_integral_Ioo,
    integral_const_mul] at hftc
  exact hftc

private lemma triangle_fubini_Ioo {a b : ℝ} {K : ℝ → ℝ → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))))
    (B : ℝ → ℝ → ℝ)
    (hB_le : ∀ u ∈ Ioo a b, ∀ s ∈ Ioo a u, |K u s| ≤ B u s)
    (hB_int : ∀ u ∈ Ioo a b, IntegrableOn (B u) (Ioo a u))
    (hB_outer : IntegrableOn (fun u ↦ ∫ s in Ioo a u, B u s) (Ioo a b)) :
    IntegrableOn (fun s ↦ ∫ u in Ioo s b, K u s) (Ioo a b) ∧
      (∫ u in Ioo a b, ∫ s in Ioo a u, K u s) = ∫ s in Ioo a b, ∫ u in Ioo s b, K u s := by
  set μ : Measure ℝ := volume.restrict (Ioo a b)
  let S : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let G : ℝ → ℝ → ℝ := fun u s ↦ if s < u then K u s else 0
  have hG_eq : Function.uncurry G = S.indicator (Function.uncurry K) := by
    ext ⟨u, s⟩
    simp [G, S, Set.indicator]
  have hG_meas : AEStronglyMeasurable (Function.uncurry G) (μ.prod μ) := by
    rw [hG_eq]
    exact hK_meas.indicator hS
  have h_res_u : ∀ u ∈ Ioo a b, μ.restrict (Iio u) = volume.restrict (Ioo a u) := by
    intro u hu
    rw [Measure.restrict_restrict measurableSet_Iio]
    congr 1
    ext s
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    exact ⟨fun ⟨hsu, has, _⟩ ↦ ⟨has, hsu⟩, fun ⟨has, hsu⟩ ↦ ⟨hsu, has, lt_trans hsu hu.2⟩⟩
  have h_res_s : ∀ s ∈ Ioo a b, μ.restrict (Ioi s) = volume.restrict (Ioo s b) := by
    intro s hs
    rw [Measure.restrict_restrict measurableSet_Ioi]
    congr 1
    ext u
    simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    exact ⟨fun ⟨hsu, _, hub⟩ ↦ ⟨hsu, hub⟩, fun ⟨hsu, hub⟩ ↦ ⟨hsu, lt_trans hs.1 hsu, hub⟩⟩
  have h_slice_u : ∀ u ∈ Ioo a b, (∫ s, G u s ∂μ) = ∫ s in Ioo a u, K u s := by
    intro u hu
    have heq : G u = (Iio u).indicator (K u) := by ext s; simp [G, Set.indicator]
    rw [heq, integral_indicator measurableSet_Iio, h_res_u u hu]
  have h_slice_s : ∀ s ∈ Ioo a b, (∫ u, G u s ∂μ) = ∫ u in Ioo s b, K u s := by
    intro s hs
    have heq : (fun u ↦ G u s) = (Ioi s).indicator (fun u ↦ K u s) := by
      ext u; simp [G, Set.indicator]
    rw [heq, integral_indicator measurableSet_Ioi, h_res_s s hs]
  have hG_int : Integrable (Function.uncurry G) (μ.prod μ) := by
    rw [integrable_prod_iff hG_meas]
    have h_ae_u : ∀ᵐ u ∂μ, Integrable (fun s ↦ G u s) μ ∧
        (∫ s, ‖G u s‖ ∂μ) ≤ ∫ s in Ioo a u, B u s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hG_meas.prodMk_left] with u hu hu_meas
      have hB_ind : Integrable ((Iio u).indicator (B u)) μ := by
        rw [integrable_indicator_iff measurableSet_Iio]
        change Integrable (B u) (μ.restrict (Iio u))
        rw [h_res_u u hu]
        exact hB_int u hu
      have hG_le_B : ∀ᵐ s ∂μ, ‖G u s‖ ≤ (Iio u).indicator (B u) s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        dsimp only [G]
        split_ifs with hsu
        · rw [indicator_of_mem hsu, Real.norm_eq_abs]
          exact hB_le u hu s ⟨hs.1, hsu⟩
        · simp [indicator_of_notMem (show s ∉ Iio u from hsu)]
      have hu_int : Integrable (fun s ↦ G u s) μ := hB_ind.mono' hu_meas hG_le_B
      refine ⟨hu_int, ?_⟩
      have h_norm_eq : (∫ s, (Iio u).indicator (B u) s ∂μ) = ∫ s in Ioo a u, B u s := by
        rw [integral_indicator measurableSet_Iio, h_res_u u hu]
      rw [← h_norm_eq]
      exact integral_mono_ae hu_int.norm hB_ind hG_le_B
    refine ⟨h_ae_u.mono fun _ h ↦ h.1, ?_⟩
    refine hB_outer.mono' hG_meas.norm.integral_prod_right' ?_
    filter_upwards [h_ae_u] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hu.2
  have h_int_swap : Integrable (fun s ↦ ∫ u, G u s ∂μ) μ :=
    hG_int.integral_norm_prod_right.mono' hG_int.swap.aestronglyMeasurable.integral_prod_right'
      (Filter.Eventually.of_forall fun _ ↦ norm_integral_le_integral_norm _)
  refine ⟨IntegrableOn.congr_fun h_int_swap h_slice_s measurableSet_Ioo, ?_⟩
  have hswap := integral_integral_swap hG_int
  have hlhs : (∫ u, ∫ s, G u s ∂μ ∂μ) = ∫ u in Ioo a b, ∫ s in Ioo a u, K u s :=
    setIntegral_congr_fun measurableSet_Ioo h_slice_u
  have hrhs : (∫ s, ∫ u, G u s ∂μ ∂μ) = ∫ s in Ioo a b, ∫ u in Ioo s b, K u s :=
    setIntegral_congr_fun measurableSet_Ioo h_slice_s
  rw [← hlhs, ← hrhs, hswap]

private lemma tendsto_setIntegral_Ioo_div {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 t)) :
    Tendsto (fun n : ℕ ↦ ∫ x in Ioo (t / (n + 2 : ℝ)) t, f x) atTop
      (𝓝 (∫ x in Ioo 0 t, f x)) := by
  have hε_tendsto : Tendsto (fun n : ℕ ↦ t / (n + 2 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have heq : ∀ n : ℕ, (∫ x in Ioo (t / (n + 2 : ℝ)) t, f x) =
      ∫ x in Ioo 0 t, (Ioo (t / (n + 2 : ℝ)) t).indicator f x := by
    intro n
    rw [setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right (Ioo_subset_Ioo_left (by positivity))]
  simp_rw [heq]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
    (fun n ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioo) hf.norm
    (fun n ↦ Filter.Eventually.of_forall fun x ↦ norm_indicator_le_norm_self f x) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hε_tendsto.eventually (gt_mem_nhds hx.1)] with n hn
  exact (indicator_of_mem (Set.mem_Ioo.mpr ⟨hn, hx.2⟩) f).symm

private lemma abelVolterra_eta_identity {H t K : ℝ} (hH0 : 0 < H) (ht : 0 < t)
    {ξ : ℝ → ℝ} (hξ : IntegrableOn ξ (Ioo 0 t))
    (hξ_pow : IntegrableOn (fun r : ℝ ↦ r ^ (1 / 2 - H) * ξ r) (Ioo 0 t))
    (hη_le : ∀ u ∈ Ioc 0 t, |∫ r in Ioo 0 u, r ^ (1 / 2 - H) * ξ r| ≤ K * u ^ (H + 1 / 2)) :
    IntegrableOn (fun u : ℝ ↦ u ^ (H - 3 / 2) * ∫ r in Ioo 0 u, r ^ (1 / 2 - H) * ξ r)
        (Ioo 0 t) ∧
      t ^ (H - 1 / 2) * (∫ r in Ioo 0 t, r ^ (1 / 2 - H) * ξ r) -
          (H - 1 / 2) *
            (∫ u in Ioo 0 t, u ^ (H - 3 / 2) * ∫ r in Ioo 0 u, r ^ (1 / 2 - H) * ξ r) =
        ∫ r in Ioo 0 t, ξ r := by
  let η : ℝ → ℝ := fun u ↦ ∫ r in Ioo 0 u, r ^ (1 / 2 - H) * ξ r
  have hη_cont : ContinuousOn η (Icc 0 t) :=
    (intervalIntegral.continuousOn_primitive
      ((_root_.integrableOn_Icc_iff_integrableOn_Ioo).mpr hξ_pow)).congr
      (fun _ _ ↦ integral_Ioc_eq_integral_Ioo.symm)
  have huη_cont : ContinuousOn (fun u : ℝ ↦ u ^ (H - 3 / 2) * η u) (Ioo 0 t) :=
    (ContinuousOn.rpow_const continuousOn_id
      (fun u hu ↦ Or.inl (by simp only [id_eq, ne_eq]; exact hu.1.ne'))).mul
      (hη_cont.mono Ioo_subset_Icc_self)
  have hint_uη : IntegrableOn (fun u : ℝ ↦ u ^ (H - 3 / 2) * η u) (Ioo 0 t) := by
    refine ((integrableOn_Ioo_rpow_pos (α := 2 * H - 1) (by linarith) ht).const_mul K).mono'
      (huη_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]
    calc
      u ^ (H - 3 / 2) * |η u| ≤ u ^ (H - 3 / 2) * (K * u ^ (H + 1 / 2)) :=
        mul_le_mul_of_nonneg_left (hη_le u ⟨hu.1, hu.2.le⟩) (Real.rpow_pos_of_pos hu.1 _).le
      _ = K * (u ^ (H - 3 / 2) * u ^ (H + 1 / 2)) := by ring
      _ = K * u ^ (2 * H - 1) := by rw [← Real.rpow_add hu.1]; congr 2; ring
  refine ⟨hint_uη, ?_⟩
  have hcutoff : ∀ ε ∈ Ioo (0 : ℝ) t,
      t ^ (H - 1 / 2) * η t - (H - 1 / 2) * (∫ u in Ioo ε t, u ^ (H - 3 / 2) * η u) =
        ε ^ (H - 1 / 2) * η ε + ∫ r in Ioo ε t, ξ r := by
    intro ε hε
    have hη_split : ∀ u ∈ Icc ε t, η u = η ε + ∫ r in Ioo ε u, r ^ (1 / 2 - H) * ξ r := by
      intro u hu
      dsimp only [η]
      have hunion : Ioo (0 : ℝ) u = Ioo 0 ε ∪ Ico ε u := (Ioo_union_Ico_eq_Ioo hε.1 hu.1).symm
      have hdisj : Disjoint (Ioo (0 : ℝ) ε) (Ico ε u) :=
        disjoint_left.mpr fun x hx1 hx2 ↦ not_le.mpr hx1.2 hx2.1
      rw [hunion, setIntegral_union hdisj measurableSet_Ico
        (hξ_pow.mono_set (Ioo_subset_Ioo_right hε.2.le))
        (hξ_pow.mono_set ((Ico_subset_Ioo_left hε.1).trans (Ioo_subset_Ioo_right hu.2))),
        integral_Ico_eq_integral_Ioo]
    have hcont_pow : ContinuousOn (fun u : ℝ ↦ u ^ (H - 3 / 2)) (Icc ε t) :=
      ContinuousOn.rpow_const continuousOn_id (fun u hu ↦ Or.inl (by simp; linarith [hu.1, hε.1]))
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_pow
    have hC_pos : 0 ≤ C := (norm_nonneg _).trans (hC ε ⟨le_rfl, hε.2.le⟩)
    let Kε : ℝ → ℝ → ℝ := fun u r ↦ u ^ (H - 3 / 2) * (r ^ (1 / 2 - H) * ξ r)
    have hξ_ε : IntegrableOn (fun r : ℝ ↦ r ^ (1 / 2 - H) * ξ r) (Ioo ε t) :=
      hξ_pow.mono_set (Ioo_subset_Ioo_left hε.1.le)
    have hKε_meas : AEStronglyMeasurable (Function.uncurry Kε)
        ((volume.restrict (Ioo ε t)).prod (volume.restrict (Ioo ε t))) :=
      (((hcont_pow.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).comp_fst).mul
        (hξ_ε.aestronglyMeasurable.comp_snd)
    have hB_outer : IntegrableOn
        (fun u : ℝ ↦ ∫ r in Ioo ε u, C * |r ^ (1 / 2 - H) * ξ r|) (Ioo ε t) := by
      have hconst : IntegrableOn
          (fun _ : ℝ ↦ C * ∫ r in Ioo ε t, |r ^ (1 / 2 - H) * ξ r|) (Ioo ε t) := by
        rw [IntegrableOn]; exact integrable_const _
      have hmeas_int : AEStronglyMeasurable
          (fun u : ℝ ↦ ∫ r in Ioo ε u, C * |r ^ (1 / 2 - H) * ξ r|)
          (volume.restrict (Ioo ε t)) :=
        (((intervalIntegral.continuousOn_primitive (a := ε) (b := t)
          ((_root_.integrableOn_Icc_iff_integrableOn_Ioo).mpr
            (hξ_ε.norm.const_mul C))).congr fun _ _ ↦ integral_Ioc_eq_integral_Ioo.symm).mono
          Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
      refine hconst.mono' hmeas_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hpos_int : 0 ≤ ∫ r in Ioo ε u, C * |r ^ (1 / 2 - H) * ξ r| :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hpos_int, integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hξ_ε.norm (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (ae_of_all _ fun _ h ↦ Ioo_subset_Ioo_right hu.2.le h)) hC_pos
    have hfub := triangle_fubini_Ioo hKε_meas
      (fun _ r ↦ C * |r ^ (1 / 2 - H) * ξ r|)
      (fun u hu r _ ↦ by
        dsimp only [Kε]; rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hC u ⟨hu.1.le, hu.2.le⟩) (abs_nonneg _))
      (fun u hu ↦ (hξ_ε.mono_set (Ioo_subset_Ioo_right hu.2.le)).norm.const_mul C) hB_outer
    have hu_congr : EqOn (fun u : ℝ ↦ u ^ (H - 3 / 2) * η u)
        (fun u : ℝ ↦ η ε * u ^ (H - 3 / 2) + ∫ r in Ioo ε u, Kε u r) (Ioo ε t) := by
      intro u hu; dsimp only [Kε]
      rw [hη_split u ⟨hu.1.le, hu.2.le⟩, mul_add, integral_const_mul]; ring
    have hint_part1 : IntegrableOn (fun u : ℝ ↦ η ε * u ^ (H - 3 / 2)) (Ioo ε t) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hε.2.le).mp
        (hcont_pow.intervalIntegrable_of_Icc hε.2.le)).const_mul (η ε)
    have hint_part2 : IntegrableOn (fun u : ℝ ↦ ∫ r in Ioo ε u, Kε u r) (Ioo ε t) := by
      have htot := (hint_uη.mono_set (Ioo_subset_Ioo_left hε.1.le)).congr_fun hu_congr
        measurableSet_Ioo
      refine IntegrableOn.congr_fun (htot.sub hint_part1) (fun u _ ↦ ?_) measurableSet_Ioo
      dsimp only [Pi.sub_apply]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hu_congr, integral_add hint_part1 hint_part2,
      integral_const_mul, hfub.2]
    have hpow_u : (H - 1 / 2) * (∫ u in Ioo ε t, u ^ (H - 3 / 2)) =
        t ^ (H - 1 / 2) - ε ^ (H - 1 / 2) := by
      have hexp : (H - 1 / 2) - 1 = H - 3 / 2 := by ring
      rw [← hexp]; exact mul_integral_Ioo_rpow_sub_one hε.1 hε.2
    have hr_congr : EqOn (fun r : ℝ ↦ (H - 1 / 2) * ∫ u in Ioo r t, Kε u r)
        (fun r : ℝ ↦ t ^ (H - 1 / 2) * (r ^ (1 / 2 - H) * ξ r) - ξ r) (Ioo ε t) := by
      intro r hr; dsimp only [Kε]
      have hcomm : (∫ u in Ioo r t, u ^ (H - 3 / 2) * (r ^ (1 / 2 - H) * ξ r)) =
          (r ^ (1 / 2 - H) * ξ r) * ∫ u in Ioo r t, u ^ (H - 3 / 2) := by
        simp_rw [mul_comm (_ ^ (H - 3 / 2))]; exact integral_const_mul _ _
      rw [hcomm]
      have hr0 : 0 < r := lt_trans hε.1 hr.1
      have hpow_r : (H - 1 / 2) * (∫ u in Ioo r t, u ^ (H - 3 / 2)) =
          t ^ (H - 1 / 2) - r ^ (H - 1 / 2) := by
        have hexp : (H - 1 / 2) - 1 = H - 3 / 2 := by ring
        rw [← hexp]; exact mul_integral_Ioo_rpow_sub_one hr0 hr.2
      have hr_cancel : r ^ (1 / 2 - H) * r ^ (H - 1 / 2) = 1 := by
        have hadd : (1 / 2 - H) + (H - 1 / 2) = 0 := by ring
        rw [← Real.rpow_add hr0, hadd, Real.rpow_zero]
      calc
        (H - 1 / 2) * ((r ^ (1 / 2 - H) * ξ r) * ∫ u in Ioo r t, u ^ (H - 3 / 2))
            = (r ^ (1 / 2 - H) * ξ r) * (t ^ (H - 1 / 2) - r ^ (H - 1 / 2)) := by
          rw [← hpow_r]; ring
        _ = t ^ (H - 1 / 2) * (r ^ (1 / 2 - H) * ξ r) -
              (r ^ (1 / 2 - H) * r ^ (H - 1 / 2)) * ξ r := by ring
        _ = t ^ (H - 1 / 2) * (r ^ (1 / 2 - H) * ξ r) - ξ r := by rw [hr_cancel, one_mul]
    have hmul_int : (H - 1 / 2) * (∫ r in Ioo ε t, ∫ u in Ioo r t, Kε u r) =
        t ^ (H - 1 / 2) * (η t - η ε) - ∫ r in Ioo ε t, ξ r := by
      rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioo hr_congr,
        integral_sub (hξ_ε.const_mul _) (hξ.mono_set (Ioo_subset_Ioo_left hε.1.le)),
        integral_const_mul]
      have hdiff_η : (∫ r in Ioo ε t, r ^ (1 / 2 - H) * ξ r) = η t - η ε := by
        linarith [hη_split t ⟨hε.2.le, le_rfl⟩]
      rw [hdiff_η]
    calc
      t ^ (H - 1 / 2) * η t -
          (H - 1 / 2) * (η ε * (∫ u in Ioo ε t, u ^ (H - 3 / 2)) +
            ∫ s in Ioo ε t, ∫ u in Ioo s t, Kε u s)
          = t ^ (H - 1 / 2) * η t - η ε * ((H - 1 / 2) * ∫ u in Ioo ε t, u ^ (H - 3 / 2)) -
            (H - 1 / 2) * ∫ s in Ioo ε t, ∫ u in Ioo s t, Kε u s := by ring
      _ = t ^ (H - 1 / 2) * η t - η ε * (t ^ (H - 1 / 2) - ε ^ (H - 1 / 2)) -
            (t ^ (H - 1 / 2) * (η t - η ε) - ∫ r in Ioo ε t, ξ r) := by
        rw [hpow_u, hmul_int]
      _ = ε ^ (H - 1 / 2) * η ε + ∫ r in Ioo ε t, ξ r := by ring
  let εSeq : ℕ → ℝ := fun n ↦ t / (n + 2 : ℝ)
  have hε_mem : ∀ n : ℕ, εSeq n ∈ Ioo 0 t := fun n ↦
    ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hε_lim : Tendsto εSeq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hεη_lim : Tendsto (fun n : ℕ ↦ εSeq n ^ (H - 1 / 2) * η (εSeq n)) atTop (𝓝 0) := by
    have hpow_lim : Tendsto (fun n : ℕ ↦ K * εSeq n ^ (2 * H)) atTop (𝓝 0) := by
      have hcont0 : ContinuousAt (fun x : ℝ ↦ x ^ (2 * H)) 0 :=
        Real.continuousAt_rpow_const 0 (2 * H) (Or.inr (by positivity))
      simpa [Real.zero_rpow (by positivity : (2 * H) ≠ 0)] using
        (hcont0.tendsto.comp hε_lim).const_mul K
    refine squeeze_zero_norm (fun n ↦ ?_) hpow_lim
    have hεn := hε_mem n
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hεn.1 _)]
    calc
      εSeq n ^ (H - 1 / 2) * |η (εSeq n)|
          ≤ εSeq n ^ (H - 1 / 2) * (K * εSeq n ^ (H + 1 / 2)) :=
        mul_le_mul_of_nonneg_left (hη_le (εSeq n) ⟨hεn.1, hεn.2.le⟩)
          (Real.rpow_pos_of_pos hεn.1 _).le
      _ = K * (εSeq n ^ (H - 1 / 2) * εSeq n ^ (H + 1 / 2)) := by ring
      _ = K * εSeq n ^ (2 * H) := by rw [← Real.rpow_add hεn.1]; congr 2; ring
  have hlhs_lim : Tendsto
      (fun n : ℕ ↦ t ^ (H - 1 / 2) * η t -
        (H - 1 / 2) * ∫ u in Ioo (εSeq n) t, u ^ (H - 3 / 2) * η u) atTop
      (𝓝 (t ^ (H - 1 / 2) * η t - (H - 1 / 2) * ∫ u in Ioo 0 t, u ^ (H - 3 / 2) * η u)) :=
    tendsto_const_nhds.sub ((tendsto_setIntegral_Ioo_div ht hint_uη).const_mul _)
  have hrhs_lim : Tendsto (fun n : ℕ ↦ εSeq n ^ (H - 1 / 2) * η (εSeq n) +
      ∫ r in Ioo (εSeq n) t, ξ r) atTop (𝓝 (∫ r in Ioo 0 t, ξ r)) := by
    simpa using hεη_lim.add (tendsto_setIntegral_Ioo_div ht hξ)
  exact tendsto_nhds_unique hlhs_lim
    (hrhs_lim.congr fun n ↦ (hcutoff (εSeq n) (hε_mem n)).symm)

/-- **Deterministic Abel–Volterra Drift Inversion**: if `ξ` and `s ↦ s ^ (1/2 - H) * ξ s` are
integrable on `(0, T)`, `g` is bounded and a.e. strongly measurable on `(0, T)`, and
`∫ s in (0, t), s ^ (1/2 - H) * ξ s = 2 H ∫ s in (0, t), (t - s) ^ (H - 1/2) * g s` for every
`t ∈ [0, T]`, then `β'(s) = (2 H / c_H) s ^ (H - 1/2) g(s)` is square-integrable on `(0, T)` and
`∫ s in (0, t), fbmVolterraKernel H t s * β' s = ∫ s in (0, t), ξ s` for all `t ∈ [0, T]`. -/
theorem integral_fbmVolterraKernel_mul_eq {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 ≤ T)
    {ξ g : ℝ → ℝ} (hξ : IntegrableOn ξ (Ioo 0 T))
    (hξ_pow : IntegrableOn (fun s : ℝ ↦ s ^ (1 / 2 - H) * ξ s) (Ioo 0 T))
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
    (hg_bdd : ∃ M : ℝ, ∀ s ∈ Ioo 0 T, |g s| ≤ M)
    (h_abel : ∀ t ∈ Icc 0 T,
      (∫ s in Ioo 0 t, s ^ (1 / 2 - H) * ξ s) =
        2 * H * ∫ s in Ioo 0 t, (t - s) ^ (H - 1 / 2) * g s) :
    let β' : ℝ → ℝ := fun s ↦ (2 * H / fbmConstCH H) * s ^ (H - 1 / 2) * g s
    IntegrableOn (fun s ↦ (β' s) ^ 2) (Ioo 0 T) ∧
      (∀ t ∈ Icc 0 T, IntegrableOn (fun s ↦ fbmVolterraKernel H t s * β' s) (Ioo 0 t)) ∧
      (∀ t ∈ Icc 0 T, (∫ s in Ioo 0 t, fbmVolterraKernel H t s * β' s) =
        ∫ s in Ioo 0 t, ξ s) := by
  intro β'
  obtain ⟨M₀, hM₀⟩ := hg_bdd
  set M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hM : ∀ s ∈ Ioo 0 T, |g s| ≤ M := fun s hs ↦ (hM₀ s hs).trans (le_max_left _ _)
  have hcH_pos : 0 < fbmConstCH H := fbmConstCH_pos hH0 hH1
  have hβ'_sq : IntegrableOn (fun s ↦ (β' s) ^ 2) (Ioo 0 T) := by
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · simp
    have hβ_meas : AEStronglyMeasurable (fun s ↦ (β' s) ^ 2) (volume.restrict (Ioo 0 T)) :=
      (((by fun_prop : Measurable fun s : ℝ ↦ (2 * H / fbmConstCH H) * s ^ (H - 1 / 2))
        ).aestronglyMeasurable.mul hg_meas).pow 2
    refine ((integrableOn_Ioo_rpow_pos (α := 2 * H - 1) (by linarith) hT_pos).const_mul
      ((2 * H / fbmConstCH H) ^ 2 * M ^ 2)).mono' hβ_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    dsimp only [β']
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, mul_pow]
    have hpow_sq : (s ^ (H - 1 / 2)) ^ 2 = s ^ (2 * H - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.1.le]; congr 1; push_cast; ring
    have hg_sq : (g s) ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hM_nonneg]; exact hM s hs)
    rw [hpow_sq]
    calc
      (2 * H / fbmConstCH H) ^ 2 * s ^ (2 * H - 1) * (g s) ^ 2
          ≤ (2 * H / fbmConstCH H) ^ 2 * s ^ (2 * H - 1) * M ^ 2 :=
        mul_le_mul_of_nonneg_left hg_sq (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hs.1.le _))
      _ = (2 * H / fbmConstCH H) ^ 2 * M ^ 2 * s ^ (2 * H - 1) := by ring
  have hmain : ∀ t ∈ Icc 0 T,
      IntegrableOn (fun s ↦ fbmVolterraKernel H t s * β' s) (Ioo 0 t) ∧
        (∫ s in Ioo 0 t, fbmVolterraKernel H t s * β' s) = ∫ s in Ioo 0 t, ξ s := by
    intro t ht_mem
    rcases eq_or_lt_of_le ht_mem.1 with rfl | ht_pos
    · simp
    have ht_le : t ≤ T := ht_mem.2
    have hg_meas_t : AEStronglyMeasurable g (volume.restrict (Ioo 0 t)) :=
      hg_meas.mono_set (Ioo_subset_Ioo_right ht_le)
    have hη_bound : ∀ u ∈ Ioc 0 t,
        |∫ r in Ioo 0 u, r ^ (1 / 2 - H) * ξ r| ≤
          (2 * H * M / (H + 1 / 2)) * u ^ (H + 1 / 2) := by
      intro u hu
      rw [h_abel u ⟨hu.1.le, le_trans hu.2 ht_le⟩, abs_mul, abs_of_pos (by positivity)]
      have hint_sub : IntegrableOn (fun s : ℝ ↦ M * (u - s) ^ (H - 1 / 2)) (Ioo 0 u) :=
        (integrableOn_Ioo_sub_rpow_pos (by linarith) hu.1).const_mul M
      have hint_g_u : IntegrableOn (fun s : ℝ ↦ (u - s) ^ (H - 1 / 2) * g s) (Ioo 0 u) := by
        have hm : AEStronglyMeasurable (fun s : ℝ ↦ (u - s) ^ (H - 1 / 2) * g s)
            (volume.restrict (Ioo 0 u)) :=
          ((by fun_prop : Measurable fun s : ℝ ↦ (u - s) ^ (H - 1 / 2)).aestronglyMeasurable).mul
            (hg_meas_t.mono_set (Ioo_subset_Ioo_right hu.2))
        refine hint_sub.mono' hm ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _),
          mul_comm]
        exact mul_le_mul_of_nonneg_right (hM s ⟨hs.1, lt_of_lt_of_le hs.2 (le_trans hu.2 ht_le)⟩)
          (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le
      have hnorm_le : |∫ s in Ioo 0 u, (u - s) ^ (H - 1 / 2) * g s| ≤
          ∫ s in Ioo 0 u, M * (u - s) ^ (H - 1 / 2) := by
        refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
          (integral_mono_ae hint_g_u.norm hint_sub ?_)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _),
          mul_comm]
        exact mul_le_mul_of_nonneg_right (hM s ⟨hs.1, lt_of_lt_of_le hs.2 (le_trans hu.2 ht_le)⟩)
          (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le
      calc
        2 * H * |∫ s in Ioo 0 u, (u - s) ^ (H - 1 / 2) * g s|
            ≤ 2 * H * ∫ s in Ioo 0 u, M * (u - s) ^ (H - 1 / 2) :=
          mul_le_mul_of_nonneg_left hnorm_le (by positivity)
        _ = (2 * H * M / (H + 1 / 2)) * u ^ (H + 1 / 2) := by
          rw [integral_const_mul, integral_Ioo_sub_rpow_pos (by linarith) hu.1]
          have hexp : (H - 1 / 2) + 1 = H + 1 / 2 := by ring
          rw [hexp]; ring
    have heta := abelVolterra_eta_identity hH0 ht_pos
      (hξ.mono_set (Ioo_subset_Ioo_right ht_le))
      (hξ_pow.mono_set (Ioo_subset_Ioo_right ht_le)) hη_bound
    let K : ℝ → ℝ → ℝ := fun u s ↦ u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2) * (2 * H * g s)
    have hK_meas : AEStronglyMeasurable (Function.uncurry K)
        ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) :=
      ((by fun_prop : Measurable fun p : ℝ × ℝ ↦
        p.1 ^ (H - 3 / 2) * (p.1 - p.2) ^ (H - 1 / 2)).aestronglyMeasurable).mul
        ((hg_meas_t.const_mul (2 * H)).comp_snd)
    have hB_outer : IntegrableOn
        (fun u : ℝ ↦ ∫ s in Ioo 0 u, 2 * H * M * u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2))
        (Ioo 0 t) := by
      refine IntegrableOn.congr_fun
        ((integrableOn_Ioo_rpow_pos (α := 2 * H - 1) (by linarith) ht_pos).const_mul
          (2 * H * M / (H + 1 / 2))) (fun u hu ↦ ?_) measurableSet_Ioo
      have hpull : (∫ s in Ioo 0 u, 2 * H * M * u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2)) =
          (2 * H * M * u ^ (H - 3 / 2)) * ∫ s in Ioo 0 u, (u - s) ^ (H - 1 / 2) :=
        integral_const_mul _ _
      rw [hpull, integral_Ioo_sub_rpow_pos (by linarith) hu.1]
      have hexp : (H - 1 / 2) + 1 = H + 1 / 2 := by ring
      have hu_add : u ^ (H - 3 / 2) * u ^ (H + 1 / 2) = u ^ (2 * H - 1) := by
        rw [← Real.rpow_add hu.1]; congr 1; ring
      rw [hexp]
      calc
        (2 * H * M / (H + 1 / 2)) * u ^ (2 * H - 1)
            = (2 * H * M / (H + 1 / 2)) * (u ^ (H - 3 / 2) * u ^ (H + 1 / 2)) := by
          rw [hu_add]
        _ = 2 * H * M * u ^ (H - 3 / 2) * (u ^ (H + 1 / 2) / (H + 1 / 2)) := by ring
    have hfub := triangle_fubini_Ioo hK_meas
      (fun u s ↦ 2 * H * M * u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2))
      (fun u hu s hs ↦ by
        dsimp only [K]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu.1 _),
          abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos (by positivity)]
        calc
          u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2) * (2 * H * |g s|)
              ≤ u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2) * (2 * H * M) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hM s ⟨hs.1, lt_of_lt_of_le hs.2 (le_trans hu.2.le ht_le)⟩)
                (by positivity))
              (mul_nonneg (Real.rpow_pos_of_pos hu.1 _).le
                (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le)
          _ = 2 * H * M * u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2) := by ring)
      (fun u hu ↦ (integrableOn_Ioo_sub_rpow_pos (by linarith) hu.1).const_mul _) hB_outer
    let term₁ : ℝ → ℝ := fun s ↦ t ^ (H - 1 / 2) * (t - s) ^ (H - 1 / 2) * (2 * H * g s)
    let term₂ : ℝ → ℝ := fun s ↦ (H - 1 / 2) * ∫ u in Ioo s t, K u s
    have hterm₁_int : IntegrableOn term₁ (Ioo 0 t) := by
      have hm : AEStronglyMeasurable term₁ (volume.restrict (Ioo 0 t)) :=
        ((by fun_prop : Measurable fun s : ℝ ↦
          t ^ (H - 1 / 2) * (t - s) ^ (H - 1 / 2)).aestronglyMeasurable).mul
          (hg_meas_t.const_mul (2 * H))
      refine ((integrableOn_Ioo_sub_rpow_pos (α := H - 1 / 2) (by linarith) ht_pos).const_mul
        (t ^ (H - 1 / 2) * (2 * H * M))).mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      dsimp only [term₁]
      have ht_pow_pos : 0 < t ^ (H - 1 / 2) := Real.rpow_pos_of_pos ht_pos _
      have hts_pow_pos : 0 < (t - s) ^ (H - 1 / 2) := Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ht_pow_pos, abs_of_pos hts_pow_pos,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * H)]
      calc
        t ^ (H - 1 / 2) * (t - s) ^ (H - 1 / 2) * (2 * H * |g s|)
            ≤ t ^ (H - 1 / 2) * (t - s) ^ (H - 1 / 2) * (2 * H * M) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hM s ⟨hs.1, lt_of_lt_of_le hs.2 ht_le⟩) (by positivity))
            (mul_nonneg ht_pow_pos.le hts_pow_pos.le)
        _ = t ^ (H - 1 / 2) * (2 * H * M) * (t - s) ^ (H - 1 / 2) := by ring
    have hterm₂_int : IntegrableOn term₂ (Ioo 0 t) := hfub.1.const_mul (H - 1 / 2)
    have hvolt_eq : EqOn (fun s ↦ fbmVolterraKernel H t s * β' s)
        (fun s ↦ term₁ s - term₂ s) (Ioo 0 t) := by
      intro s hs; dsimp only [term₁, term₂, β', K]
      rw [fbmVolterraKernel_apply_of_mem_Ioo hs]
      have hs_inv : s ^ (1 / 2 - H) * s ^ (H - 1 / 2) = 1 := by
        have hadd : (1 / 2 - H) + (H - 1 / 2) = 0 := by ring
        rw [← Real.rpow_add hs.1, hadd, Real.rpow_zero]
      have hts_div : (t / s) ^ (H - 1 / 2) * s ^ (H - 1 / 2) = t ^ (H - 1 / 2) := by
        rw [Real.div_rpow ht_pos.le hs.1.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hs.1 _).ne']
      have hcH_cancel : fbmConstCH H * (2 * H / fbmConstCH H) = 2 * H :=
        mul_div_cancel₀ _ hcH_pos.ne'
      have hint_pull : (∫ u in Ioo s t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2) * (2 * H * g s)) =
          (2 * H * g s) * ∫ u in Ioo s t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2) := by
        simp_rw [mul_comm (_ * _) (2 * H * g s)]; exact integral_const_mul _ _
      rw [hint_pull]
      calc
        fbmConstCH H * ((t / s) ^ (H - 1 / 2) * (t - s) ^ (H - 1 / 2) -
            (H - 1 / 2) * s ^ (1 / 2 - H) *
              ∫ u in Ioo s t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2)) *
            (2 * H / fbmConstCH H * s ^ (H - 1 / 2) * g s)
            = (fbmConstCH H * (2 * H / fbmConstCH H)) *
              (((t / s) ^ (H - 1 / 2) * s ^ (H - 1 / 2)) * (t - s) ^ (H - 1 / 2) * g s -
                (H - 1 / 2) * (s ^ (1 / 2 - H) * s ^ (H - 1 / 2)) * g s *
                  ∫ u in Ioo s t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2)) := by ring
        _ = t ^ (H - 1 / 2) * (t - s) ^ (H - 1 / 2) * (2 * H * g s) -
              (H - 1 / 2) * ((2 * H * g s) *
                ∫ u in Ioo s t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2)) := by
          rw [hcH_cancel, hts_div, hs_inv]; ring
    refine ⟨(hterm₁_int.sub hterm₂_int).congr_fun hvolt_eq.symm measurableSet_Ioo, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioo hvolt_eq, integral_sub hterm₁_int hterm₂_int]
    have h_int1 : (∫ s in Ioo 0 t, term₁ s) =
        t ^ (H - 1 / 2) * ∫ r in Ioo 0 t, r ^ (1 / 2 - H) * ξ r := by
      rw [h_abel t ht_mem]
      have heq1 : EqOn term₁
          (fun s ↦ (t ^ (H - 1 / 2) * (2 * H)) * ((t - s) ^ (H - 1 / 2) * g s)) (Ioo 0 t) :=
        fun s _ ↦ by dsimp [term₁]; ring
      rw [setIntegral_congr_fun measurableSet_Ioo heq1, integral_const_mul]; ring
    have h_int2 : (∫ s in Ioo 0 t, term₂ s) =
        (H - 1 / 2) * ∫ u in Ioo 0 t, u ^ (H - 3 / 2) *
          ∫ r in Ioo 0 u, r ^ (1 / 2 - H) * ξ r := by
      dsimp only [term₂]
      rw [integral_const_mul, ← hfub.2]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ ?_)
      rw [h_abel u ⟨hu.1.le, le_trans hu.2.le ht_le⟩]
      have heq2 : EqOn (K u)
          (fun s ↦ (u ^ (H - 3 / 2) * (2 * H)) * ((u - s) ^ (H - 1 / 2) * g s)) (Ioo 0 u) :=
        fun s _ ↦ by dsimp [K]; ring
      rw [setIntegral_congr_fun measurableSet_Ioo heq2, integral_const_mul]; ring
    rw [h_int1, h_int2, heta.2]
  exact ⟨hβ'_sq, fun t ht ↦ (hmain t ht).1, fun t ht ↦ (hmain t ht).2⟩

/-- **Linear-Drift Volterra Identity**: for `H ∈ (0, 1)` and `a : ℝ`, the power-law function
`β'_lin(s) = (c_H / (2 H)) * a * s ^ (1 / 2 - H)` has exact `L²` norm
`∫ s in (0, T), (β'_lin s)² = c_2² a² T ^ (2 - 2H)` on `(0, T)` (`T ≥ 0`) and satisfies
`∫ s in (0, t), fbmVolterraKernel H t s * β'_lin s = a * t` for all `t ≥ 0`. -/
theorem integral_fbmVolterraKernel_linearDrift {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (a : ℝ) :
    let β'_lin : ℝ → ℝ := fun s ↦ (fbmConstCH H / (2 * H)) * a * s ^ (1 / 2 - H)
    (∀ T : ℝ, 0 ≤ T → IntegrableOn (fun s ↦ (β'_lin s) ^ 2) (Ioo 0 T) ∧
      (∫ s in Ioo 0 T, (β'_lin s) ^ 2) = (fbmConstC2 H) ^ 2 * a ^ 2 * T ^ (2 - 2 * H)) ∧
    (∀ t : ℝ, 0 ≤ t → IntegrableOn (fun s ↦ fbmVolterraKernel H t s * β'_lin s) (Ioo 0 t) ∧
      (∫ s in Ioo 0 t, fbmVolterraKernel H t s * β'_lin s) = a * t) := by
  intro β'_lin
  refine ⟨fun T hT ↦ ?_, fun t ht ↦ ?_⟩
  · rcases eq_or_lt_of_le hT with rfl | hT_pos
    · simp [Real.zero_rpow (by linarith : (2 - 2 * H) ≠ 0)]
    have hcongr : EqOn (fun s ↦ (β'_lin s) ^ 2)
        (fun s ↦ ((fbmConstCH H / (2 * H)) ^ 2 * a ^ 2) * s ^ (1 - 2 * H)) (Ioo 0 T) := by
      intro s hs; dsimp only [β'_lin]
      have hsq : (s ^ (1 / 2 - H)) ^ 2 = s ^ (1 - 2 * H) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs.1.le]; congr 1; push_cast; ring
      rw [mul_pow, mul_pow, hsq]
    have hint : IntegrableOn (fun s ↦ (β'_lin s) ^ 2) (Ioo 0 T) :=
      IntegrableOn.congr_fun
        ((integrableOn_Ioo_rpow_pos (α := 1 - 2 * H) (by linarith) hT_pos).const_mul _)
        hcongr.symm measurableSet_Ioo
    refine ⟨hint, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      integral_Ioo_rpow_pos (by linarith) hT_pos]
    have hexp : (1 - 2 * H) + 1 = 2 - 2 * H := by ring
    rw [hexp, div_pow, ← four_mul_sq_fbmConstC2 hH0 hH1]
    have hH_ne : H ≠ 0 := hH0.ne'
    have h2H_ne : 2 - 2 * H ≠ 0 := by linarith
    field_simp
    ring
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    let K : ℝ → ℝ → ℝ := fun u s ↦ u ^ (H - 3 / 2) * (s ^ (1 - 2 * H) * (u - s) ^ (H - 1 / 2))
    have hK_meas : AEStronglyMeasurable (Function.uncurry K)
        ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) :=
      (by fun_prop : Measurable (Function.uncurry K)).aestronglyMeasurable
    have hK_inner_int : ∀ u ∈ Ioo 0 t, IntegrableOn (K u) (Ioo 0 u) := by
      intro u hu
      have hexp1 : (2 - 2 * H) - 1 = 1 - 2 * H := by ring
      have hexp2 : (H + 1 / 2) - 1 = H - 1 / 2 := by ring
      refine IntegrableOn.congr_fun
        ((integrableOn_Ioo_rpow_mul_sub_rpow_drift (a := 2 - 2 * H) (b := H + 1 / 2)
          (by linarith) (by linarith) hu.1).const_mul (u ^ (H - 3 / 2)))
        (fun s _ ↦ ?_) measurableSet_Ioo
      dsimp only [K]; rw [hexp1, hexp2]
    have hK_inner_val : ∀ u ∈ Ioo 0 t,
        (∫ s in Ioo 0 u, K u s) = beta (2 - 2 * H) (H + 1 / 2) := by
      intro u hu
      have hexp1 : (2 - 2 * H) - 1 = 1 - 2 * H := by ring
      have hexp2 : (H + 1 / 2) - 1 = H - 1 / 2 := by ring
      have hcongr_u : EqOn (K u)
          (fun s ↦ u ^ (H - 3 / 2) *
            (s ^ ((2 - 2 * H) - 1) * (u - s) ^ ((H + 1 / 2) - 1))) (Ioo 0 u) := by
        intro s _; dsimp only [K]; rw [hexp1, hexp2]
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr_u, integral_const_mul,
        integral_Ioo_rpow_mul_sub_rpow_drift (by linarith) (by linarith) hu.1, ← mul_assoc]
      have hu_cancel : u ^ (H - 3 / 2) * u ^ ((2 - 2 * H) + (H + 1 / 2) - 1) = 1 := by
        have hadd : (H - 3 / 2) + ((2 - 2 * H) + (H + 1 / 2) - 1) = 0 := by ring
        rw [← Real.rpow_add hu.1, hadd, Real.rpow_zero]
      rw [hu_cancel, one_mul]
    have hB_outer : IntegrableOn (fun u ↦ ∫ s in Ioo 0 u, K u s) (Ioo 0 t) := by
      have hconst : IntegrableOn (fun _ : ℝ ↦ beta (2 - 2 * H) (H + 1 / 2)) (Ioo 0 t) := by
        rw [IntegrableOn]; exact integrable_const _
      exact hconst.congr_fun (fun u hu ↦ (hK_inner_val u hu).symm) measurableSet_Ioo
    have hfub := triangle_fubini_Ioo hK_meas K
      (fun u hu s hs ↦ by
        dsimp only [K]
        exact le_of_eq (abs_of_pos (mul_pos (Real.rpow_pos_of_pos hu.1 _)
          (mul_pos (Real.rpow_pos_of_pos hs.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _)))))
      hK_inner_int hB_outer
    set pref : ℝ := (fbmConstCH H) ^ 2 / (2 * H) * a
    let term₁ : ℝ → ℝ := fun s ↦ pref * t ^ (H - 1 / 2) *
      (s ^ ((2 - 2 * H) - 1) * (t - s) ^ ((H + 1 / 2) - 1))
    let term₂ : ℝ → ℝ := fun s ↦ pref * (H - 1 / 2) * ∫ u in Ioo s t, K u s
    have hterm₁_int : IntegrableOn term₁ (Ioo 0 t) :=
      (integrableOn_Ioo_rpow_mul_sub_rpow_drift (by linarith) (by linarith) ht_pos).const_mul _
    have hterm₂_int : IntegrableOn term₂ (Ioo 0 t) := hfub.1.const_mul _
    have hvolt_eq : EqOn (fun s ↦ fbmVolterraKernel H t s * β'_lin s)
        (fun s ↦ term₁ s - term₂ s) (Ioo 0 t) := by
      intro s hs; dsimp only [term₁, term₂, β'_lin, K, pref]
      rw [fbmVolterraKernel_apply_of_mem_Ioo hs]
      have hs_mul : s ^ (1 / 2 - H) * s ^ (1 / 2 - H) = s ^ (1 - 2 * H) := by
        rw [← Real.rpow_add hs.1]; congr 1; ring
      have hts_mul : (t / s) ^ (H - 1 / 2) * s ^ (1 / 2 - H) =
          t ^ (H - 1 / 2) * s ^ (1 - 2 * H) := by
        rw [Real.div_rpow ht_pos.le hs.1.le, div_eq_mul_inv, ← Real.rpow_neg hs.1.le, mul_assoc]
        congr 1; rw [← Real.rpow_add hs.1]; congr 1; ring
      have hexp1 : (2 - 2 * H) - 1 = 1 - 2 * H := by ring
      have hexp2 : (H + 1 / 2) - 1 = H - 1 / 2 := by ring
      rw [hexp1, hexp2]
      have hint_pull : (∫ u in Ioo s t, u ^ (H - 3 / 2) *
            (s ^ (1 - 2 * H) * (u - s) ^ (H - 1 / 2))) =
          s ^ (1 - 2 * H) * ∫ u in Ioo s t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2) := by
        have heq_s : EqOn (fun u : ℝ ↦ u ^ (H - 3 / 2) * (s ^ (1 - 2 * H) * (u - s) ^ (H - 1 / 2)))
            (fun u : ℝ ↦ s ^ (1 - 2 * H) * (u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2)))
            (Ioo s t) := fun _ _ ↦ by ring
        rw [setIntegral_congr_fun measurableSet_Ioo heq_s, integral_const_mul]
      rw [hint_pull]
      linear_combination (fbmConstCH H) ^ 2 / (2 * H) * a * (t - s) ^ (H - 1 / 2) * hts_mul -
        (fbmConstCH H) ^ 2 / (2 * H) * a * (H - 1 / 2) *
          (∫ u in Ioo s t, u ^ (H - 3 / 2) * (u - s) ^ (H - 1 / 2)) * hs_mul
    refine ⟨(hterm₁_int.sub hterm₂_int).congr_fun hvolt_eq.symm measurableSet_Ioo, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioo hvolt_eq, integral_sub hterm₁_int hterm₂_int]
    have h_int1 : (∫ s in Ioo 0 t, term₁ s) = pref * t * beta (2 - 2 * H) (H + 1 / 2) := by
      dsimp only [term₁]
      rw [integral_const_mul,
        integral_Ioo_rpow_mul_sub_rpow_drift (by linarith) (by linarith) ht_pos]
      have ht_pow : t ^ (H - 1 / 2) * t ^ ((2 - 2 * H) + (H + 1 / 2) - 1) = t := by
        rw [← Real.rpow_add ht_pos]
        have hexp : (H - 1 / 2) + ((2 - 2 * H) + (H + 1 / 2) - 1) = 1 := by ring
        rw [hexp, Real.rpow_one]
      calc
        pref * t ^ (H - 1 / 2) * (t ^ ((2 - 2 * H) + (H + 1 / 2) - 1) *
            beta (2 - 2 * H) (H + 1 / 2))
            = pref * (t ^ (H - 1 / 2) * t ^ ((2 - 2 * H) + (H + 1 / 2) - 1)) *
              beta (2 - 2 * H) (H + 1 / 2) := by ring
        _ = pref * t * beta (2 - 2 * H) (H + 1 / 2) := by rw [ht_pow]
    have h_int2 : (∫ s in Ioo 0 t, term₂ s) =
        pref * (H - 1 / 2) * t * beta (2 - 2 * H) (H + 1 / 2) := by
      dsimp only [term₂]
      rw [integral_const_mul, ← hfub.2, setIntegral_congr_fun measurableSet_Ioo hK_inner_val,
        setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal ht_pos.le, smul_eq_mul]
      ring
    rw [h_int1, h_int2]
    have hgamma_cancel : (fbmConstCH H) ^ 2 / (2 * H) * (3 / 2 - H) *
        beta (2 - 2 * H) (H + 1 / 2) = 1 := by
      rw [sq_fbmConstCH hH0 hH1, ProbabilityTheory.beta]
      have hsum : (2 - 2 * H) + (H + 1 / 2) = (3 / 2 - H) + 1 := by ring
      have h32_ne : 3 / 2 - H ≠ 0 := by linarith
      rw [hsum, Real.Gamma_add_one h32_ne]
      have hH_ne : H ≠ 0 := hH0.ne'
      have hG1 : Real.Gamma (3 / 2 - H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hG2 : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hG3 : Real.Gamma (2 - 2 * H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      calc
        2 * H * Real.Gamma (3 / 2 - H) / (Real.Gamma (H + 1 / 2) * Real.Gamma (2 - 2 * H)) /
            (2 * H) * (3 / 2 - H) *
            (Real.Gamma (2 - 2 * H) * Real.Gamma (H + 1 / 2) /
              ((3 / 2 - H) * Real.Gamma (3 / 2 - H)))
            = ((2 * H) / (2 * H)) *
              ((Real.Gamma (H + 1 / 2) * Real.Gamma (2 - 2 * H)) /
                (Real.Gamma (H + 1 / 2) * Real.Gamma (2 - 2 * H))) *
              (((3 / 2 - H) * Real.Gamma (3 / 2 - H)) /
                ((3 / 2 - H) * Real.Gamma (3 / 2 - H))) := by ring
        _ = 1 := by
          rw [div_self (mul_ne_zero two_ne_zero hH_ne), div_self (mul_ne_zero hG2 hG3),
            div_self (mul_ne_zero h32_ne hG1), mul_one, mul_one]
    dsimp only [pref]
    linear_combination a * t * hgamma_cancel

/-- Sharpness characterization of `L²` integrability of the linear-drift kernel `s ^ (1 / 2 - H)`
on `(0, T)` (`T > 0`): `(s ^ (1 / 2 - H)) ^ 2` is integrable on `Set.Ioo 0 T` if and only if
`H < 1`. -/
theorem integrableOn_rpow_sub_half_sq_iff {H T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun s : ℝ ↦ (s ^ (1 / 2 - H)) ^ 2) (Ioo 0 T) ↔ H < 1 := by
  have hinj : InjOn (fun x : ℝ ↦ T * x) (Ioo 0 1) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ hT.ne' h
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun y : ℝ ↦ T * y) T (Ioo 0 1) x :=
    fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul T).hasDerivWithinAt
  rw [← mul_pos_image_Ioo_zero_one_drift hT,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  have hcongr : EqOn (fun x : ℝ ↦ |T| • ((T * x) ^ (1 / 2 - H)) ^ 2)
      (fun x : ℝ ↦ T ^ (2 - 2 * H) * (x ^ ((2 - 2 * H) - 1) * (1 - x) ^ ((1 : ℝ) - 1)))
      (Ioo 0 1) := by
    intro x hx; dsimp only
    simp only [smul_eq_mul, abs_of_pos hT, sub_self, Real.rpow_zero, mul_one]
    rw [Real.mul_rpow hT.le hx.1.le, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hT.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]
    have hT_pow : T * T ^ ((1 / 2 - H) * (2 : ℕ)) = T ^ (2 - 2 * H) := by
      nth_rw 1 [← Real.rpow_one T]; rw [← Real.rpow_add hT]; congr 1; push_cast; ring
    have hx_pow : x ^ ((1 / 2 - H) * (2 : ℕ)) = x ^ ((2 - 2 * H) - 1) := by
      congr 1; push_cast; ring
    rw [hx_pow, ← mul_assoc, hT_pow]
  have hT_ne : T ^ (2 - 2 * H) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
  rw [integrableOn_congr_fun hcongr measurableSet_Ioo]
  constructor
  · intro hint
    have hβ : IntegrableOn
        (fun x : ℝ ↦ x ^ ((2 - 2 * H) - 1) * (1 - x) ^ ((1 : ℝ) - 1)) (Ioo 0 1) :=
      IntegrableOn.congr_fun (hint.const_mul (T ^ (2 - 2 * H))⁻¹)
        (fun _ _ ↦ inv_mul_cancel_left₀ hT_ne _) measurableSet_Ioo
    linarith [(TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mp hβ).1]
  · intro hH1
    exact (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
      ⟨by linarith, zero_lt_one⟩).const_mul _

/-- Boundary failure at `H ≥ 1`: for `1 ≤ H` and `0 < T`, `s ↦ (s ^ (1 / 2 - H)) ^ 2` is not
integrable on `Set.Ioo 0 T`. -/
theorem not_integrableOn_rpow_sub_half_sq_of_one_le {H T : ℝ} (hH1 : 1 ≤ H) (hT : 0 < T) :
    ¬ IntegrableOn (fun s : ℝ ↦ (s ^ (1 / 2 - H)) ^ 2) (Ioo 0 T) := by
  rw [integrableOn_rpow_sub_half_sq_iff hT]
  linarith

end ProbabilityTheory
