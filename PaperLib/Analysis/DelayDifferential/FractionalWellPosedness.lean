module

public import PaperLib.Analysis.DelayDifferential.FractionalVolterra

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Well-Posedness of Caputo Fractional Delay Differential Equations

Develops the Banach-space well-posedness theory for Caputo fractional delay differential equations
of order $\alpha \in (0, 1]$ with finite delay horizon $r \ge 0$,
$$({}^C D_{0^+}^\alpha x)(t) = F(t, x), \qquad t > 0,
\qquad x(t) = \varphi(t), \quad t \in [-r, 0],$$
under standard Lean axioms from `PaperLib.Analysis.DelayDifferential.FractionalVolterra` and
`PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall`.

## Main declarations

* `FractionalDelayDifferential.eqOn_of_isFracDelaySolOn`: finite-horizon uniqueness.
* `FractionalDelayDifferential.exists_local_isFracDelaySolOn`: local existence via contraction.
* `FractionalDelayDifferential.exists_maximal_isFracDelaySol`: maximal interval & blow-up.
* `FractionalDelayDifferential.eqOn_of_isGlobalFracDelaySol`: global uniqueness.
* `FractionalDelayDifferential.existsUnique_isGlobalFracDelaySol`: global existence & uniqueness.
-/

public section

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace FractionalDelayDifferential

/-! ### 1. Uniqueness via Weakly Singular Fractional Grönwall -/

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma integrableOn_rpow_sub_one_Ioo {α q : ℝ} (hα : 0 < α) :
    IntegrableOn (fun v : ℝ ↦ v ^ (α - 1)) (Ioo 0 q) volume :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1.mono_set Ioo_subset_Ioc_self

private lemma integral_sub_rpow_mul_eq {α q : ℝ} (hq : 0 ≤ q) (u : ℝ → ℝ) :
    (∫ s in Ioo 0 q, (q - s) ^ (α - 1) * u s) =
      ∫ v in Ioo 0 q, v ^ (α - 1) * u (q - v) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hq, ← intervalIntegral.integral_of_le hq]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun v : ℝ ↦ v ^ (α - 1) * u (q - v)) q (a := 0) (b := q)
  rw [sub_self, sub_zero] at hcomp; simpa only [sub_sub_cancel] using hcomp

private lemma integrableOn_rpow_mul_sub_Ioo {α q T : ℝ} {u : ℝ → ℝ}
    (hα : 0 < α) (hq0 : 0 ≤ q) (hqT : q ≤ T)
    (hu_nn : ∀ s ∈ Icc 0 T, 0 ≤ u s) (hu_mono : MonotoneOn u (Icc 0 T)) :
    IntegrableOn (fun v : ℝ ↦ v ^ (α - 1) * u (q - v)) (Ioo 0 q) volume := by
  let uext : ℝ → ℝ := fun t ↦ u (max 0 (min t T))
  have huext_mono : Monotone uext := fun a b hab ↦
    hu_mono ⟨le_max_left _ _, max_le (hq0.trans hqT) (min_le_right _ _)⟩
      ⟨le_max_left _ _, max_le (hq0.trans hqT) (min_le_right _ _)⟩
      (max_le_max le_rfl (min_le_min hab le_rfl))
  have hmeas_u : AEStronglyMeasurable (fun v : ℝ ↦ u (q - v)) (volume.restrict (Ioo 0 q)) := by
    refine (huext_mono.measurable.comp (measurable_id.const_sub q)).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    change u (max 0 (min (q - v) T)) = u (q - v)
    rw [min_eq_left ((sub_le_self q hv.1.le).trans hqT), max_eq_right (sub_nonneg.mpr hv.2.le)]
  have hmeas : AEStronglyMeasurable (fun v : ℝ ↦ v ^ (α - 1) * u (q - v))
      (volume.restrict (Ioo 0 q)) :=
    ((measurable_id.pow_const (α - 1)).aestronglyMeasurable).mul hmeas_u
  refine ((integrableOn_rpow_sub_one_Ioo hα).const_mul (u q)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  have hqv : q - v ∈ Icc 0 T := ⟨sub_nonneg.mpr hv.2.le, (sub_le_self q hv.1.le).trans hqT⟩
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv.1.le _) (hu_nn _ hqv)), mul_comm]
  exact mul_le_mul_of_nonneg_right (hu_mono hqv ⟨hq0, hqT⟩ (sub_le_self q hv.1.le))
    (Real.rpow_nonneg hv.1.le _)

private lemma integral_sub_rpow_mul_mono {α τ r T : ℝ} {u : ℝ → ℝ}
    (hα : 0 < α) (hτ0 : 0 ≤ τ) (hτr : τ ≤ r) (hrT : r ≤ T)
    (hu_nn : ∀ s ∈ Icc 0 T, 0 ≤ u s) (hu_mono : MonotoneOn u (Icc 0 T)) :
    (∫ s in Ioo 0 τ, (τ - s) ^ (α - 1) * u s) ≤
      ∫ s in Ioo 0 r, (r - s) ^ (α - 1) * u s := by
  rw [integral_sub_rpow_mul_eq hτ0 u, integral_sub_rpow_mul_eq (hτ0.trans hτr) u]
  have hint_τ := integrableOn_rpow_mul_sub_Ioo hα hτ0 (hτr.trans hrT) hu_nn hu_mono
  have hint_r := integrableOn_rpow_mul_sub_Ioo hα (hτ0.trans hτr) hrT hu_nn hu_mono
  have h1 : (∫ v in Ioo 0 τ, v ^ (α - 1) * u (τ - v)) ≤
      ∫ v in Ioo 0 τ, v ^ (α - 1) * u (r - v) :=
    setIntegral_mono_on hint_τ (hint_r.mono_set (Ioo_subset_Ioo_right hτr)) measurableSet_Ioo
      fun v hv ↦ mul_le_mul_of_nonneg_left
        (hu_mono ⟨sub_nonneg.mpr hv.2.le, (sub_le_self τ hv.1.le).trans (hτr.trans hrT)⟩
          ⟨sub_nonneg.mpr (hv.2.le.trans hτr), (sub_le_self r hv.1.le).trans hrT⟩
          (sub_le_sub_right hτr v)) (Real.rpow_nonneg hv.1.le _)
  have h2 : (∫ v in Ioo 0 τ, v ^ (α - 1) * u (r - v)) ≤
      ∫ v in Ioo 0 r, v ^ (α - 1) * u (r - v) := by
    refine setIntegral_mono_set hint_r ?_ (Eventually.of_forall (Ioo_subset_Ioo_right hτr))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact mul_nonneg (Real.rpow_nonneg hv.1.le _)
      (hu_nn (r - v) ⟨sub_nonneg.mpr hv.2.le, (sub_le_self r hv.1.le).trans hrT⟩)
  exact h1.trans h2

private lemma norm_riemannLiouvilleIntegral_le_of_le_add_mul
    {α τ r T C₀ L : ℝ} {g : ℝ → E} {u : ℝ → ℝ}
    (hα : 0 < α) (hτ0 : 0 ≤ τ) (hτr : τ ≤ r) (hrT : r ≤ T) (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L)
    (hu_nn : ∀ s ∈ Icc 0 T, 0 ≤ u s) (hu_mono : MonotoneOn u (Icc 0 T))
    (hg_bound : ∀ s ∈ Icc 0 T, ‖g s‖ ≤ C₀ + L * u s) :
    ‖MeasureTheory.riemannLiouvilleIntegral α 0 g τ‖ ≤
      C₀ * r ^ α / Real.Gamma (α + 1) +
        (L / Real.Gamma α) * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * u s := by
  have hr0 : 0 ≤ r := hτ0.trans hτr
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hu_int : IntegrableOn (fun s ↦ (τ - s) ^ (α - 1) * u s) (Ioo 0 τ) volume := by
    have h1 := (((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ0).mpr
      (integrableOn_rpow_mul_sub_Ioo hα hτ0 (hτr.trans hrT) hu_nn hu_mono)).comp_sub_left τ).symm
    rw [sub_self, sub_zero] at h1
    exact (h1.congr fun s _ ↦ by rw [sub_sub_cancel]).1.mono_set Ioo_subset_Ioc_self
  have hc_int : IntegrableOn (fun s ↦ (C₀ / Real.Gamma α) * (τ - s) ^ (α - 1))
      (Ioo 0 τ) volume := by
    have h1 := ((intervalIntegral.intervalIntegrable_rpow' (by linarith) :
      IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 τ).comp_sub_left τ).symm
    rw [sub_self, sub_zero] at h1
    exact (h1.1.mono_set Ioo_subset_Ioc_self).const_mul (C₀ / Real.Gamma α)
  have hnorm_le : ‖MeasureTheory.riemannLiouvilleIntegral α 0 g τ‖ ≤
      ∫ s in Ioo 0 τ, (C₀ / Real.Gamma α) * (τ - s) ^ (α - 1) +
        (L / Real.Gamma α) * ((τ - s) ^ (α - 1) * u s) := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    refine norm_integral_le_of_norm_le (hc_int.add (hu_int.const_mul (L / Real.Gamma α))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hτs : 0 < τ - s := sub_pos.mpr hs.2
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hτs _),
      abs_of_pos hG]
    calc (τ - s) ^ (α - 1) / Real.Gamma α * ‖g s‖
        ≤ (τ - s) ^ (α - 1) / Real.Gamma α * (C₀ + L * u s) :=
          mul_le_mul_of_nonneg_left (hg_bound s ⟨hs.1.le, (hs.2.le.trans hτr).trans hrT⟩)
            (by positivity)
      _ = (C₀ / Real.Gamma α) * (τ - s) ^ (α - 1) +
            (L / Real.Gamma α) * ((τ - s) ^ (α - 1) * u s) := by ring
  have hsplit := integral_add hc_int (hu_int.const_mul (L / Real.Gamma α))
  have hconst_eval : (∫ s in Ioo 0 τ, (C₀ / Real.Gamma α) * (τ - s) ^ (α - 1)) =
      C₀ * τ ^ α / Real.Gamma (α + 1) := by
    have hrl := MeasureTheory.riemannLiouvilleIntegral_const (E := ℝ) hα hτ0 C₀
    rw [MeasureTheory.riemannLiouvilleIntegral_def, sub_zero] at hrl
    simp_rw [smul_eq_mul] at hrl
    rw [setIntegral_congr_fun measurableSet_Ioo (fun s _ ↦ show
      (C₀ / Real.Gamma α) * (τ - s) ^ (α - 1) = ((τ - s) ^ (α - 1) / Real.Gamma α) * C₀
      by ring), hrl]; ring
  have hconst_le : C₀ * τ ^ α / Real.Gamma (α + 1) ≤ C₀ * r ^ α / Real.Gamma (α + 1) := by
    have := Real.Gamma_pos_of_pos (by linarith : 0 < α + 1); gcongr
  have hu_le : (∫ s in Ioo 0 τ, (L / Real.Gamma α) * ((τ - s) ^ (α - 1) * u s)) ≤
      (L / Real.Gamma α) * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * u s := by
    rw [integral_const_mul, intervalIntegral.integral_of_le hr0, integral_Ioc_eq_integral_Ioo]
    exact mul_le_mul_of_nonneg_left
      (integral_sub_rpow_mul_mono hα hτ0 hτr hrT hu_nn hu_mono) (by positivity)
  linarith

/-- **Uniqueness of finite-horizon Caputo fractional delay solutions**: for $0 < \alpha \le 1$,
$r \ge 0$, $T \ge 0$, and a locally Lipschitz causal field $F$ with delay horizon $r$, any two
solutions on $[-r, T]$ with initial history $\varphi$ on $[-r, 0]$ coincide on $[-r, T]$. -/
theorem eqOn_of_isFracDelaySolOn [CompleteSpace E]
    {α r T : ℝ} {F : ℝ → (ℝ → E) → E} {φ x y : ℝ → E}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hF : IsLocallyLipschitzCausalField r F)
    (hx : IsFracDelaySolOn α r F φ T x) (hy : IsFracDelaySolOn α r F φ T y) :
    EqOn x y (Icc (-r) T) := by
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hx.continuousOn
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hy.continuousOn
  let R : ℝ := max (max R₁ R₂) 0
  have hxR : ∀ s ∈ Icc (-r) T, ‖x s‖ ≤ R := fun s hs ↦
    (hR₁ s hs).trans ((le_max_left R₁ R₂).trans (le_max_left (max R₁ R₂) 0))
  have hyR : ∀ s ∈ Icc (-r) T, ‖y s‖ ≤ R := fun s hs ↦
    (hR₂ s hs).trans ((le_max_right R₁ R₂).trans (le_max_left (max R₁ R₂) 0))
  obtain ⟨L, hL, hlip⟩ := hF.lipschitzOn hT (le_max_right (max R₁ R₂) 0)
  let u : ℝ → ℝ := fun t ↦ sSup ((fun s ↦ ‖x s - y s‖) '' Icc 0 t)
  have hu_nn : ∀ t ∈ Icc 0 T, 0 ≤ u t := fun _ _ ↦
    Real.sSup_nonneg <| forall_mem_image.2 fun _ _ ↦ norm_nonneg _
  have hu_bdd : ∀ t ∈ Icc 0 T, BddAbove ((fun s ↦ ‖x s - y s‖) '' Icc 0 t) := fun t ht ↦
    isCompact_Icc.bddAbove_image ((hx.continuousOn.sub hy.continuousOn).mono
      (Icc_subset_Icc (neg_nonpos.mpr hr) ht.2)).norm
  have hu_mono : MonotoneOn u (Icc 0 T) := fun t₁ ht₁ t₂ ht₂ h12 ↦
    csSup_le_csSup (hu_bdd t₂ ht₂) ((nonempty_Icc.mpr ht₁.1).image _)
      (image_mono (Icc_subset_Icc_right h12))
  have hle_u : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc (-r) t, ‖x s - y s‖ ≤ u t := fun t ht s hs ↦ by
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [hx.eqOn_init ⟨hs.1, hs0⟩, hy.eqOn_init ⟨hs.1, hs0⟩, sub_self, norm_zero]
      exact hu_nn t ht
    · exact le_csSup (hu_bdd t ht) ⟨s, ⟨hs0.le, hs.2⟩, rfl⟩
  have hF_diff : ∀ s ∈ Icc 0 T, ‖F s x - F s y‖ ≤ L * u s := fun s hs ↦
    hlip s hs x y hx.continuousOn hy.continuousOn hxR hyR (u s) (hu_nn s hs) (hle_u s hs)
  have hx_int := hx.eq_add_riemannLiouvilleIntegral hF.isContinuousCausalField hα0 hα1 hr hT
  have hy_int := hy.eq_add_riemannLiouvilleIntegral hF.isContinuousCausalField hα0 hα1 hr hT
  have hstep : ∀ q ∈ Ioc 0 T,
      u q ≤ 0 + (L / Real.Gamma α) * ∫ s in (0 : ℝ)..q, (q - s) ^ (α - 1) * u s := by
    intro q hq; rw [zero_add]
    refine csSup_le ((nonempty_Icc.mpr hq.1.le).image _) ?_
    rintro _ ⟨τ, hτ, rfl⟩
    have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans hq.2⟩
    have hdiff_eq : x τ - y τ =
        MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ F s x - F s y) τ := by
      rw [hx_int τ hτT, hy_int τ hτT, add_sub_add_left_eq_sub]
      exact (MeasureTheory.riemannLiouvilleIntegral_sub
        (ContinuousOn.riemannLiouvilleIntegrable hα0
          ((hF.isContinuousCausalField.continuousOn hT hx.continuousOn).mono
            (Icc_subset_Icc_right hτT.2)))
        (ContinuousOn.riemannLiouvilleIntegrable hα0
          ((hF.isContinuousCausalField.continuousOn hT hy.continuousOn).mono
            (Icc_subset_Icc_right hτT.2)))).symm
    dsimp only; rw [hdiff_eq]
    simpa only [zero_mul, zero_div, zero_add] using
      norm_riemannLiouvilleIntegral_le_of_le_add_mul hα0 hτ.1 hτ.2 hq.2 le_rfl hL
        hu_nn hu_mono fun s hs ↦ by simpa only [zero_add] using hF_diff s hs
  have hu0 : u 0 ≤ 0 := by
    simp [u, show x 0 - y 0 = 0 by rw [hx.apply_zero hr, hy.apply_zero hr, sub_self]]
  have hgron : ∀ t ∈ Icc 0 T, u t = 0 := fun t ht ↦ by
    have hle := MeasureTheory.fractional_gronwall_Icc_of_intervalIntegrable hα0
      (fun _ _ ↦ le_rfl) (fun s hs ↦ hu_nn s (Ioc_subset_Icc_self hs))
      IntervalIntegrable.zero (hu_mono.mono (by rw [uIcc_of_le hT])).intervalIntegrable
      (fun _ _ ↦ div_nonneg hL (Real.Gamma_pos_of_pos hα0).le)
      monotoneOn_const hu0 hstep ht (fun _ _ ↦ by simp)
    simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at hle
    exact le_antisymm hle (hu_nn t ht)
  intro t ht
  rcases le_or_gt t 0 with ht0 | ht0
  · exact (hx.eqOn_init ⟨ht.1, ht0⟩).trans (hy.eqOn_init ⟨ht.1, ht0⟩).symm
  · have htT : t ∈ Icc 0 T := ⟨ht0.le, ht.2⟩
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      ((hle_u t htT t ⟨ht.1, le_rfl⟩).trans_eq (hgron t htT)) (norm_nonneg _)))

end Uniqueness

/-! ### 2. Local Existence, Maximal Interval, and Global Well-Posedness -/

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma exists_continuous_extension_Icc
    {a b R : ℝ} (hab : a ≤ b) {x : ℝ → E} (hx : ContinuousOn x (Icc a b))
    (hxR : ∀ s ∈ Icc a b, ‖x s‖ ≤ R) :
    ∃ xext : ℝ → E, Continuous xext ∧ EqOn x xext (Icc a b) ∧ ∀ s : ℝ, ‖xext s‖ ≤ R :=
  ⟨fun s ↦ x (projIcc a b hab s),
    (continuousOn_iff_continuous_domRestrict.mp hx).comp continuous_projIcc,
    fun s hs ↦ by simp [projIcc_of_mem hab hs], fun s ↦ hxR _ (projIcc a b hab s).2⟩

private lemma Ioo_mem_nhdsLT_of_lt {a b : ℝ} (hab : a < b) : Ioo a b ∈ 𝓝[<] b :=
  mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, mem_Ioi.mpr hab, fun _ h ↦ h⟩

omit [CompleteSpace E] in
private lemma continuousOn_riemannLiouvilleIntegral_tail
    {α T : ℝ} {g : ℝ → E} (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 ≤ T)
    (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in Ioo 0 T, ((t - s) ^ (α - 1) / Real.Gamma α) • g s)
      (Icc T (T + 1)) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp [continuousOn_const]
  · obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    let K₀ : ℝ := max K 0
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
    have hbound_int : Integrable (fun s : ℝ ↦ (K₀ / Real.Gamma α) * (T - s) ^ (α - 1))
        (volume.restrict (Ioo 0 T)) := by
      have h1 := ((intervalIntegral.intervalIntegrable_rpow' (by linarith) :
        IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 T).comp_sub_left T).symm
      rw [sub_self, sub_zero] at h1
      exact (h1.1.mono_set Ioo_subset_Ioc_self).const_mul (K₀ / Real.Gamma α)
    refine continuousOn_of_dominated (μ := volume.restrict (Ioo 0 T)) ?_ ?_ hbound_int ?_
    · intro t _
      exact (((measurable_const.sub measurable_id).pow_const (α - 1)).div_const
        (Real.Gamma α)).aestronglyMeasurable.smul
        ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    · intro t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hTs : 0 < T - s := sub_pos.mpr hs.2
      have hts : 0 < t - s := by linarith [ht.1, hs.2]
      have hrpow : (t - s) ^ (α - 1) ≤ (T - s) ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos hTs (by linarith [ht.1]) (sub_nonpos.mpr hα1)
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hts _),
        abs_of_pos hG]
      calc (t - s) ^ (α - 1) / Real.Gamma α * ‖g s‖
          ≤ (T - s) ^ (α - 1) / Real.Gamma α * K₀ :=
            mul_le_mul (div_le_div_of_nonneg_right hrpow hG.le)
              ((hK s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _))
              (norm_nonneg _) (by positivity)
        _ = K₀ / Real.Gamma α * (T - s) ^ (α - 1) := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hcont_sub : Continuous fun t : ℝ ↦ t - s := continuous_id.sub continuous_const
      exact ((hcont_sub.continuousOn.rpow_const fun t ht ↦
        Or.inl (by dsimp; linarith [ht.1, hs.2])).div_const (Real.Gamma α)).smul
        continuousOn_const

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma lipschitzOn_continuous_extension_Icc
    {r T δ R L : ℝ} {F : ℝ → (ℝ → E) → E} (hF : IsLocallyLipschitzCausalField r F)
    (hr : 0 ≤ r) (hT : 0 ≤ T) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hlip : ∀ t ∈ Icc 0 (T + 1), ∀ x y : ℝ → E,
      ContinuousOn x (Icc (-r) (T + 1)) → ContinuousOn y (Icc (-r) (T + 1)) →
      (∀ s ∈ Icc (-r) (T + 1), ‖x s‖ ≤ R) → (∀ s ∈ Icc (-r) (T + 1), ‖y s‖ ≤ R) →
      ∀ d ≥ 0, (∀ s ∈ Icc (-r) t, ‖x s - y s‖ ≤ d) → ‖F t x - F t y‖ ≤ L * d)
    {x₁ x₂ : ℝ → E} (hx₁ : ContinuousOn x₁ (Icc (-r) (T + δ)))
    (hx₂ : ContinuousOn x₂ (Icc (-r) (T + δ)))
    (hx₁R : ∀ s ∈ Icc (-r) (T + δ), ‖x₁ s‖ ≤ R) (hx₂R : ∀ s ∈ Icc (-r) (T + δ), ‖x₂ s‖ ≤ R)
    {d : ℝ} (hd : 0 ≤ d) (h12 : ∀ s ∈ Icc (-r) (T + δ), ‖x₁ s - x₂ s‖ ≤ d)
    {t : ℝ} (ht : t ∈ Icc 0 (T + δ)) :
    ‖F t x₁ - F t x₂‖ ≤ L * d := by
  have hrTδ : -r ≤ T + δ := by linarith
  obtain ⟨x₁ext, hx₁ext_cont, hx₁_eq, hx₁extR⟩ := exists_continuous_extension_Icc hrTδ hx₁ hx₁R
  obtain ⟨x₂ext, hx₂ext_cont, hx₂_eq, hx₂extR⟩ := exists_continuous_extension_Icc hrTδ hx₂ hx₂R
  rw [hF.isContinuousCausalField.isCausalField.congr ht.1
      (hx₁_eq.mono (Icc_subset_Icc_right ht.2)),
    hF.isContinuousCausalField.isCausalField.congr ht.1
      (hx₂_eq.mono (Icc_subset_Icc_right ht.2))]
  refine hlip t ⟨ht.1, by linarith [ht.2]⟩ x₁ext x₂ext
    hx₁ext_cont.continuousOn hx₂ext_cont.continuousOn
    (fun s _ ↦ hx₁extR s) (fun s _ ↦ hx₂extR s) d hd fun s hs ↦ ?_
  have hsδ : s ∈ Icc (-r) (T + δ) := ⟨hs.1, hs.2.trans ht.2⟩
  rw [← hx₁_eq hsδ, ← hx₂_eq hsδ]; exact h12 s hsδ

omit [CompleteSpace E] in
private lemma norm_rl_le_of_bound_rpow
    {α T t δ C : ℝ} {g : ℝ → E} (hα0 : 0 < α) (hTt : T ≤ t) (htδ : t ≤ T + δ)
    (hC : 0 ≤ C) (hg : ∀ s ∈ Ioo T t, ‖g s‖ ≤ C) :
    ‖MeasureTheory.riemannLiouvilleIntegral α T g t‖ ≤ C * δ ^ α / Real.Gamma (α + 1) := by
  have hbd := MeasureTheory.norm_riemannLiouvilleIntegral_le hα0 hTt hg
  have hpow : (t - T) ^ α ≤ δ ^ α := Real.rpow_le_rpow (sub_nonneg.mpr hTt) (by linarith) hα0.le
  exact hbd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC)
    (Real.Gamma_pos_of_pos (by linarith)).le)

private lemma exists_extension_isFracDelaySolOn
    {α r T : ℝ} {F : ℝ → (ℝ → E) → E} {φ y : ℝ → E}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hF : IsLocallyLipschitzCausalField r F) (hy : IsFracDelaySolOn α r F φ T y) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ z : ℝ → E,
      IsFracDelaySolOn α r F φ (T + δ) z ∧ EqOn z y (Icc (-r) T) := by
  let H₀ : ℝ → E := fun t ↦
    φ 0 + ∫ s in Ioo 0 T, ((t - s) ^ (α - 1) / Real.Gamma α) • F s y
  have hH₀_cont : ContinuousOn H₀ (Icc T (T + 1)) := continuousOn_const.add
    (continuousOn_riemannLiouvilleIntegral_tail hα0 hα1 hT
      (hF.isContinuousCausalField.continuousOn hT hy.continuousOn))
  have hH₀_T : H₀ T = y T :=
    (hy.eq_add_riemannLiouvilleIntegral hF.isContinuousCausalField hα0 hα1 hr hT T
      ⟨hT, le_rfl⟩).symm
  have hrT : -r ≤ T := by linarith
  obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy.continuousOn
  obtain ⟨MH, hMH⟩ := isCompact_Icc.exists_bound_of_continuousOn hH₀_cont
  let R : ℝ := max (max My MH) 0 + 1
  have hR_pos : 0 < R := by positivity
  have hyR : ∀ s ∈ Icc (-r) T, ‖y s‖ ≤ R := fun s hs ↦ by
    dsimp only [R]
    linarith [(hMy s hs).trans ((le_max_left My MH).trans (le_max_left (max My MH) 0))]
  have hHR : ∀ t ∈ Icc T (T + 1), ‖H₀ t‖ + 1 ≤ R := fun t ht ↦ by
    dsimp only [R]
    linarith [(hMH t ht).trans ((le_max_right My MH).trans (le_max_left (max My MH) 0))]
  obtain ⟨L, hL, hlip⟩ := hF.lipschitzOn (by linarith : 0 ≤ T + 1) hR_pos.le
  obtain ⟨yext, hyext_cont, _, hyextR⟩ := exists_continuous_extension_Icc hrT hy.continuousOn hyR
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF.isContinuousCausalField.continuousOn (by linarith : 0 ≤ T + 1) hyext_cont.continuousOn)
  let M : ℝ := max M₁ 0 + L * (2 * R) + 1
  have hM_pos : 0 < M := by positivity
  have hF_bound : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ x : ℝ → E,
      ContinuousOn x (Icc (-r) (T + δ)) → (∀ s ∈ Icc (-r) (T + δ), ‖x s‖ ≤ R) →
      ∀ t ∈ Icc 0 (T + δ), ‖F t x‖ ≤ M := fun δ hδ0 hδ1 x hx_cont hxR t ht ↦ by
    have hdiff := lipschitzOn_continuous_extension_Icc hF hr hT hδ0 hδ1 hlip
      hx_cont hyext_cont.continuousOn hxR (fun s _ ↦ hyextR s) (d := 2 * R) (by positivity)
      (fun s hs ↦ (norm_sub_le _ _).trans (by linarith [hxR s hs, hyextR s])) ht
    dsimp only [M]
    linarith [norm_le_insert' (F t x) (F t yext),
      (hM₁ t ⟨ht.1, by linarith [ht.2]⟩).trans (le_max_left M₁ 0)]
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  let c : ℝ := min 1 (min (Real.Gamma (α + 1) / M) (Real.Gamma (α + 1) / (2 * (L + 1))))
  have hc_pos : 0 < c :=
    lt_min one_pos (lt_min (div_pos hG1 hM_pos) (div_pos hG1 (by positivity)))
  let δ : ℝ := c ^ α⁻¹
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hc_pos _
  have hδ_le_one : δ ≤ 1 := Real.rpow_le_one hc_pos.le (min_le_left _ _) (by positivity)
  have hδ_rpow : δ ^ α = c := Real.rpow_inv_rpow hc_pos.le hα0.ne'
  have hMδ : M * δ ^ α / Real.Gamma (α + 1) ≤ 1 := by
    rw [hδ_rpow, div_le_one hG1]
    exact (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
      hM_pos.le).trans_eq (mul_div_cancel₀ _ hM_pos.ne')
  have hLδ : L * δ ^ α / Real.Gamma (α + 1) ≤ 1 / 2 := by
    rw [hδ_rpow, div_le_div_iff₀ hG1 two_pos]
    have hmul : 2 * (L + 1) * c ≤ Real.Gamma (α + 1) :=
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
        (by positivity : 0 ≤ 2 * (L + 1))).trans_eq (mul_div_cancel₀ _ (by positivity))
    nlinarith [hc_pos.le]
  let I := Icc T (T + δ)
  let tT : I := ⟨T, le_rfl, by linarith⟩
  let U := {u : C(I, E) // u tT = y T}
  let _ : CompleteSpace U :=
    (isClosed_eq (continuous_eval_const tT) continuous_const).completeSpace_coe
  let u₀ : U := ⟨⟨fun t ↦ H₀ t.1,
    (hH₀_cont.mono (Icc_subset_Icc_right (by linarith))).comp_continuous
      continuous_subtype_val fun t ↦ t.2⟩, hH₀_T⟩
  let B : Set U := Metric.closedBall u₀ 1
  let _ : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  let _ : Nonempty B := ⟨⟨u₀, Metric.mem_closedBall_self zero_le_one⟩⟩
  let glue : U → ℝ → E := fun u s ↦
    if s ≤ T then y s else u.1 (projIcc T (T + δ) (by linarith) s)
  have hglue_cont : ∀ u : U, ContinuousOn (glue u) (Icc (-r) (T + δ)) := fun u ↦ by
    have h2 : ContinuousOn (glue u) (Icc T (T + δ)) := by
      refine (u.1.continuous.comp
        (continuous_projIcc (a := T) (b := T + δ) (h := by linarith))).continuousOn.congr
        fun s hs ↦ ?_
      rcases eq_or_lt_of_le hs.1 with rfl | hTs
      · simp only [Function.comp_apply, glue, le_rfl, ↓reduceIte, projIcc_left]; exact u.2.symm
      · simp [glue, not_le.mpr hTs]
    rw [← Icc_union_Icc_eq_Icc hrT (by linarith)]
    exact (hy.continuousOn.congr fun s hs ↦ by simp [glue, hs.2]).union_of_isClosed h2
      isClosed_Icc isClosed_Icc
  have hglue_R : ∀ u ∈ B, ∀ s ∈ Icc (-r) (T + δ), ‖glue u s‖ ≤ R := fun u hu s hs ↦ by
    rcases le_or_gt s T with hsT | hsT
    · simp only [glue, hsT, ↓reduceIte]; exact hyR s ⟨hs.1, hsT⟩
    · simp only [glue, not_le.mpr hsT, ↓reduceIte]
      let ts : I := ⟨s, hsT.le, hs.2⟩
      rw [projIcc_of_mem (by linarith) ⟨hsT.le, hs.2⟩]
      have hu' : ‖u.1 - u₀.1‖ ≤ 1 := by
        rw [← dist_eq_norm, ← Subtype.dist_eq]; exact Metric.mem_closedBall.mp hu
      have hdist : ‖u.1 ts - H₀ s‖ ≤ 1 := ((u.1 - u₀.1).norm_coe_le_norm ts).trans hu'
      linarith [norm_le_insert' (u.1 ts) (H₀ s), hHR s ⟨hsT.le, by linarith [hs.2]⟩]
  let Top : U → U := fun u ↦
    ⟨⟨fun t ↦ H₀ t.1 + MeasureTheory.riemannLiouvilleIntegral α T (fun s ↦ F s (glue u)) t.1, by
        have hF_cont := (hF.isContinuousCausalField.continuousOn (by linarith)
          (hglue_cont u)).mono (Icc_subset_Icc_left hT)
        exact ((hH₀_cont.mono (Icc_subset_Icc_right (by linarith))).add
          (MeasureTheory.continuousOn_riemannLiouvilleIntegral hα0 (by linarith)
            hF_cont)).comp_continuous continuous_subtype_val fun t ↦ t.2⟩,
      by simp [tT, hH₀_T, MeasureTheory.riemannLiouvilleIntegral_same]⟩
  have hTop_maps : MapsTo Top B B := fun u hu ↦ by
    rw [Metric.mem_closedBall, Subtype.dist_eq, ContinuousMap.dist_le zero_le_one]
    intro t
    change dist (H₀ t.1 + MeasureTheory.riemannLiouvilleIntegral α T (fun s ↦ F s (glue u)) t.1)
      (H₀ t.1) ≤ 1
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (norm_rl_le_of_bound_rpow hα0 t.2.1 t.2.2 hM_pos.le fun s hs ↦
      hF_bound δ hδ_pos.le hδ_le_one (glue u) (hglue_cont u) (hglue_R u hu) s
        ⟨hT.trans hs.1.le, hs.2.le.trans t.2.2⟩).trans hMδ
  let Tball : B → B := fun v ↦ ⟨Top v.1, hTop_maps v.2⟩
  have hTball_contr : ContractingWith (1 / 2 : ℝ≥0) Tball := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
    rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num, Subtype.dist_eq, Subtype.dist_eq,
      ContinuousMap.dist_le (by positivity)]
    intro t
    have hdist_nn : 0 ≤ dist v₁.1 v₂.1 := dist_nonneg
    have hglue_diff : ∀ s ∈ Icc (-r) (T + δ),
        ‖glue v₁.1 s - glue v₂.1 s‖ ≤ dist v₁.1 v₂.1 := fun s _ ↦ by
      rcases le_or_gt s T with hsT | hsT
      · simp [glue, hsT, dist_nonneg]
      · simp only [glue, not_le.mpr hsT, ↓reduceIte]
        change ‖(v₁.1.1 - v₂.1.1) _‖ ≤ dist v₁.1 v₂.1
        exact (v₁.1.1 - v₂.1.1).norm_coe_le_norm _ |>.trans
          (by rw [← dist_eq_norm, ← Subtype.dist_eq])
    have hi1 := ContinuousOn.riemannLiouvilleIntegrable hα0
      ((hF.isContinuousCausalField.continuousOn (by linarith) (hglue_cont v₁.1)).mono
        (Icc_subset_Icc hT t.2.2))
    have hi2 := ContinuousOn.riemannLiouvilleIntegrable hα0
      ((hF.isContinuousCausalField.continuousOn (by linarith) (hglue_cont v₂.1)).mono
        (Icc_subset_Icc hT t.2.2))
    change dist
        (H₀ t.1 + MeasureTheory.riemannLiouvilleIntegral α T (fun s ↦ F s (glue v₁.1)) t.1)
        (H₀ t.1 + MeasureTheory.riemannLiouvilleIntegral α T (fun s ↦ F s (glue v₂.1)) t.1) ≤
      1 / 2 * dist v₁.1 v₂.1
    rw [dist_add_left, dist_eq_norm, ← MeasureTheory.riemannLiouvilleIntegral_sub hi1 hi2]
    have hbd := norm_rl_le_of_bound_rpow hα0 t.2.1 t.2.2 (mul_nonneg hL hdist_nn)
      (g := fun s ↦ F s (glue v₁.1) - F s (glue v₂.1)) fun s hs ↦
        lipschitzOn_continuous_extension_Icc hF hr hT hδ_pos.le hδ_le_one hlip
          (hglue_cont v₁.1) (hglue_cont v₂.1) (hglue_R v₁.1 v₁.2) (hglue_R v₂.1 v₂.2)
          hdist_nn hglue_diff ⟨hT.trans hs.1.le, hs.2.le.trans t.2.2⟩
    calc ‖MeasureTheory.riemannLiouvilleIntegral α T
            (fun s ↦ F s (glue v₁.1) - F s (glue v₂.1)) t.1‖
        ≤ L * dist v₁.1 v₂.1 * δ ^ α / Real.Gamma (α + 1) := hbd
      _ = (L * δ ^ α / Real.Gamma (α + 1)) * dist v₁.1 v₂.1 := by ring
      _ ≤ (1 / 2) * dist v₁.1 v₂.1 := mul_le_mul_of_nonneg_right hLδ hdist_nn
  let ufix : B := hTball_contr.fixedPoint Tball
  have hufix : Tball ufix = ufix := hTball_contr.fixedPoint_isFixedPt
  let z : ℝ → E := glue ufix.1
  have hz_eq_y : EqOn z y (Icc (-r) T) := fun s hs ↦ by simp [z, glue, hs.2]
  have hz_cont : ContinuousOn z (Icc (-r) (T + δ)) := hglue_cont ufix.1
  have hz_init : ∀ t ∈ Icc (-r) 0, z t = φ t := fun t ht ↦ by
    rw [hz_eq_y ⟨ht.1, ht.2.trans hT⟩, hy.eqOn_init ht]
  have hz_int : ∀ t ∈ Icc 0 (T + δ),
      z t = φ 0 + MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ F s z) t := fun t ht ↦ by
    rcases le_or_gt t T with htT | htT
    · rw [hz_eq_y ⟨(neg_nonpos.mpr hr).trans ht.1, htT⟩,
        hy.eq_add_riemannLiouvilleIntegral hF.isContinuousCausalField hα0 hα1 hr hT t ⟨ht.1, htT⟩]
      congr 1
      exact MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦
        hF.isContinuousCausalField.isCausalField.congr hs.1.le
          (hz_eq_y.symm.mono (Icc_subset_Icc_right (hs.2.le.trans htT)))
    · have htI : t ∈ I := ⟨htT.le, ht.2⟩
      have hz_t : z t = ufix.1.1 ⟨t, htI⟩ := by
        simp [z, glue, not_le.mpr htT, projIcc_of_mem (by linarith) htI]
      have hfix_t : ufix.1.1 ⟨t, htI⟩ = (Top ufix.1).1 ⟨t, htI⟩ :=
        congrArg (fun v : B ↦ v.1.1 ⟨t, htI⟩) hufix.symm
      rw [hz_t, hfix_t]
      change H₀ t + MeasureTheory.riemannLiouvilleIntegral α T (fun s ↦ F s z) t =
        φ 0 + MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ F s z) t
      have hcongr_T : (∫ s in Ioo 0 T, ((t - s) ^ (α - 1) / Real.Gamma α) • F s y) =
          ∫ s in Ioo 0 T, ((t - s) ^ (α - 1) / Real.Gamma α) • F s z :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [hF.isContinuousCausalField.isCausalField.congr hs.1.le
            (hz_eq_y.symm.mono (Icc_subset_Icc_right hs.2.le))]
      dsimp only [H₀]; rw [hcongr_T, add_assoc]; congr 1
      have hII_0t : IntervalIntegrable
          (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • F s z) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
          (ContinuousOn.riemannLiouvilleIntegrable hα0
            ((hF.isContinuousCausalField.continuousOn (by linarith) hz_cont).mono
              (Icc_subset_Icc_right ht.2)))
      rw [MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
        ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT,
        ← intervalIntegral.integral_of_le htT.le, ← intervalIntegral.integral_of_le ht.1,
        intervalIntegral.integral_add_adjacent_intervals
          (hII_0t.mono_set (by
            rw [uIcc_of_le hT, uIcc_of_le ht.1]; exact Icc_subset_Icc_right htT.le))
          (hII_0t.mono_set (by
            rw [uIcc_of_le htT.le, uIcc_of_le ht.1]; exact Icc_subset_Icc_left hT))]
  exact ⟨δ, hδ_pos, z,
    (isFracDelaySolOn_iff_eq_add_riemannLiouvilleIntegral hF.isContinuousCausalField hα0 hα1 hr
      (by linarith)).mpr ⟨hz_cont, hz_init, hz_int⟩, hz_eq_y⟩

/-- **Local existence of Caputo fractional delay solutions**: for $0 < \alpha \le 1$, $r \ge 0$,
a locally Lipschitz causal field $F$ with delay horizon $r$, and a continuous initial history
$\varphi$ on $[-r, 0]$, there exists $h > 0$ and a solution on $[-r, h]$. -/
theorem exists_local_isFracDelaySolOn
    {α r : ℝ} {F : ℝ → (ℝ → E) → E} {φ : ℝ → E}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hr : 0 ≤ r)
    (hF : IsLocallyLipschitzCausalField r F) (hφ : ContinuousOn φ (Icc (-r) 0)) :
    ∃ h : ℝ, 0 < h ∧ ∃ x : ℝ → E, IsFracDelaySolOn α r F φ h x := by
  let y₀ : ℝ → E := fun s ↦ φ (projIcc (-r) 0 (neg_nonpos.mpr hr) s)
  have hy₀ : IsFracDelaySolOn α r F φ 0 y₀ :=
    (isFracDelaySolOn_iff α r F φ 0 y₀).mpr
      ⟨((continuousOn_iff_continuous_domRestrict.mp hφ).comp continuous_projIcc).continuousOn,
        fun t ht ↦ by simp [y₀, projIcc_of_mem (neg_nonpos.mpr hr) ht],
        fun _ ht ↦ False.elim (not_lt.mpr ht.2.le ht.1)⟩
  obtain ⟨δ, hδ, z, hz, _⟩ := exists_extension_isFracDelaySolOn hα0 hα1 hr le_rfl hF hy₀
  exact ⟨δ, hδ, z, by simpa only [zero_add] using hz⟩

omit [CompleteSpace E] in
private lemma tendsto_riemannLiouvilleIntegral_left
    {α T K : ℝ} {g : ℝ → E} (hα0 : 0 < α) (hT : 0 < T)
    (hg_cont : ContinuousOn g (Ioo 0 T)) (hg_bound : ∀ s ∈ Ioo 0 T, ‖g s‖ ≤ K) :
    Tendsto (MeasureTheory.riemannLiouvilleIntegral α 0 g) (𝓝[<] T)
      (𝓝 (MeasureTheory.riemannLiouvilleIntegral α 0 g T)) := by
  have hK : 0 ≤ K :=
    (norm_nonneg (g (T / 2))).trans (hg_bound (T / 2) ⟨by linarith, by linarith⟩)
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let Fseq : ℝ → ℝ → E := fun t u ↦
    (Ioo 0 t).indicator (fun u ↦ (u ^ (α - 1) / Real.Gamma α) • g (t - u)) u
  have h_eq : ∀ t ∈ Ioc 0 T,
      MeasureTheory.riemannLiouvilleIntegral α 0 g t = ∫ u, Fseq t u ∂μ := fun t ht ↦ by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u ↦ (u ^ (α - 1) / Real.Gamma α) • g (t - u)) t (a := 0) (b := t)
    rw [sub_self, sub_zero] at hcomp; simp only [sub_sub_cancel] at hcomp
    rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.1.le, hcomp,
      intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
      ← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2),
      ← integral_indicator measurableSet_Ioo]
  have hdom_int : Integrable (fun u : ℝ ↦ (K / Real.Gamma α) * u ^ (α - 1)) μ :=
    (integrableOn_rpow_sub_one_Ioo hα0).const_mul (K / Real.Gamma α)
  have h_tendsto_seq :
      Tendsto (fun t ↦ ∫ u, Fseq t u ∂μ) (𝓝[<] T) (𝓝 (∫ u, Fseq T u ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ (K / Real.Gamma α) * u ^ (α - 1)) ?_ ?_ hdom_int ?_
    · filter_upwards [Ioo_mem_nhdsLT_of_lt hT] with t ht
      have hcont_u :
          ContinuousOn (fun u ↦ (u ^ (α - 1) / Real.Gamma α) • g (t - u)) (Ioo 0 t) :=
        ((ContinuousOn.rpow_const continuousOn_id
          fun u (hu : u ∈ Ioo 0 t) ↦ Or.inl hu.1.ne').div_const _).smul
          (hg_cont.comp
            (continuous_const.sub continuous_id : Continuous fun u : ℝ ↦ t - u).continuousOn
            fun u hu ↦ ⟨sub_pos.mpr hu.2, by linarith [hu.1, ht.2]⟩)
      have haesm : AEStronglyMeasurable
          (fun u ↦ (u ^ (α - 1) / Real.Gamma α) • g (t - u)) (μ.restrict (Ioo 0 t)) := by
        rw [Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le)]
        exact hcont_u.aestronglyMeasurable measurableSet_Ioo
      exact (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr haesm
    · filter_upwards [Ioo_mem_nhdsLT_of_lt hT] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      by_cases hut : u ∈ Ioo 0 t
      · simp only [Fseq, indicator_of_mem hut, norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos (Real.rpow_pos_of_pos hu.1 _), abs_of_pos hG]
        calc u ^ (α - 1) / Real.Gamma α * ‖g (t - u)‖
            ≤ u ^ (α - 1) / Real.Gamma α * K :=
              mul_le_mul_of_nonneg_left
                (hg_bound _ ⟨sub_pos.mpr hut.2, by linarith [hut.1, ht.2]⟩)
                (div_nonneg (Real.rpow_nonneg hu.1.le _) hG.le)
          _ = K / Real.Gamma α * u ^ (α - 1) := by ring
      · simp only [Fseq, indicator_of_notMem hut, norm_zero]
        exact mul_nonneg (div_nonneg hK hG.le) (Real.rpow_nonneg hu.1.le _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hTu : T - u ∈ Ioo 0 T := ⟨sub_pos.mpr hu.2, sub_lt_self T hu.1⟩
      have htend : Tendsto (fun t ↦ (u ^ (α - 1) / Real.Gamma α) • g (t - u)) (𝓝[<] T)
          (𝓝 ((u ^ (α - 1) / Real.Gamma α) • g (T - u))) :=
        (continuousAt_const.smul
          (ContinuousAt.comp (f := fun t : ℝ ↦ t - u) (x := T)
            ((hg_cont (T - u) hTu).continuousAt (isOpen_Ioo.mem_nhds hTu))
            (continuousAt_id.sub_const u))).tendsto.mono_left nhdsWithin_le_nhds
      have hev : (fun t ↦ Fseq t u) =ᶠ[𝓝[<] T]
          fun t ↦ (u ^ (α - 1) / Real.Gamma α) • g (t - u) := by
        filter_upwards [Ioo_mem_nhdsLT_of_lt hu.2] with t ht
        simp [Fseq, show u ∈ Ioo 0 t from ⟨hu.1, ht.1⟩]
      simpa only [Fseq, indicator_of_mem hu] using htend.congr' hev.symm
  rw [h_eq T ⟨hT, le_rfl⟩]
  refine h_tendsto_seq.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT_of_lt hT] with t ht
  exact (h_eq t (Ioo_subset_Ioc_self ht)).symm

/-- **Maximal interval of existence and blow-up alternative**: for $0 < \alpha \le 1$, $r \ge 0$,
a locally Lipschitz causal field $F$ with delay horizon $r$, and a continuous initial history
$\varphi$ on $[-r, 0]$, there exist a maximal existence time $T_{\max} \in (0, \infty]$ and a
trajectory $x$ realizing the unique solution on every $[-r, T]$ with $0 \le T < T_{\max}$; if
$T_{\max} < \infty$, then $x$ is unbounded on $[0, T_{\max})$. -/
theorem exists_maximal_isFracDelaySol
    {α r : ℝ} {F : ℝ → (ℝ → E) → E} {φ : ℝ → E}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hr : 0 ≤ r)
    (hF : IsLocallyLipschitzCausalField r F) (hφ : ContinuousOn φ (Icc (-r) 0)) :
    ∃ (Tmax : WithTop ℝ) (x : ℝ → E), (0 : WithTop ℝ) < Tmax ∧
      (∀ t ∈ Icc (-r) 0, x t = φ t) ∧
      (∀ T : ℝ, 0 ≤ T → (T : WithTop ℝ) < Tmax → IsFracDelaySolOn α r F φ T x) ∧
      (∀ (T : ℝ) (y : ℝ → E), 0 ≤ T → IsFracDelaySolOn α r F φ T y →
        (T : WithTop ℝ) < Tmax ∧ EqOn y x (Icc (-r) T)) ∧
      (Tmax ≠ ⊤ → ∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ (t : WithTop ℝ) < Tmax ∧ M < ‖x t‖) := by
  classical
  let S : Set (WithTop ℝ) :=
    {τ : WithTop ℝ | ∃ (T : ℝ) (y : ℝ → E), 0 ≤ T ∧ IsFracDelaySolOn α r F φ T y ∧
      τ = (T : WithTop ℝ)}
  let Tmax : WithTop ℝ := sSup S
  obtain ⟨h₀, hh₀_pos, y₀, hy₀⟩ := exists_local_isFracDelaySolOn hα0 hα1 hr hF hφ
  have hS_ne : S.Nonempty := ⟨(h₀ : WithTop ℝ), h₀, y₀, hh₀_pos.le, hy₀, rfl⟩
  have hTmax_pos : (0 : WithTop ℝ) < Tmax :=
    (WithTop.coe_lt_coe.mpr hh₀_pos).trans_le
      (le_csSup (OrderTop.bddAbove S) ⟨h₀, y₀, hh₀_pos.le, hy₀, rfl⟩)
  let x : ℝ → E := fun t ↦
    if t ≤ 0 then φ t
    else if h : ∃ (T : ℝ) (y : ℝ → E), 0 ≤ T ∧ t ≤ T ∧ IsFracDelaySolOn α r F φ T y then
      (Classical.choose (Classical.choose_spec h)) t
    else 0
  have hx_init : ∀ t ∈ Icc (-r) 0, x t = φ t := fun t ht ↦ by simp [x, ht.2]
  have h_agree : ∀ (T : ℝ) (y : ℝ → E), 0 ≤ T → IsFracDelaySolOn α r F φ T y →
      EqOn y x (Icc (-r) T) := fun T y hT hy t ht ↦ by
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [hy.eqOn_init ⟨ht.1, ht0⟩, hx_init t ⟨ht.1, ht0⟩]
    · have hex : ∃ (T' : ℝ) (y' : ℝ → E),
          0 ≤ T' ∧ t ≤ T' ∧ IsFracDelaySolOn α r F φ T' y' := ⟨T, y, hT, ht.2, hy⟩
      have hx_eq : x t = (Classical.choose (Classical.choose_spec hex)) t := by
        simp only [x, not_le.mpr ht0, ↓reduceIte, hex, ↓reduceDIte]
      let T' := Classical.choose hex
      have hspec := Classical.choose_spec hex
      let y' := Classical.choose hspec
      obtain ⟨hT', htT', hy'⟩ := Classical.choose_spec hspec
      rw [hx_eq]
      exact eqOn_of_isFracDelaySolOn hα0 hα1 hr (le_min hT hT') hF
        (hy.mono (min_le_left T T')) (hy'.mono (min_le_right T T')) ⟨ht.1, le_min ht.2 htT'⟩
  have h_prop3 : ∀ (T : ℝ) (y : ℝ → E), 0 ≤ T → IsFracDelaySolOn α r F φ T y →
      (T : WithTop ℝ) < Tmax ∧ EqOn y x (Icc (-r) T) := fun T y hT hy ↦ by
    obtain ⟨δ, hδ, z, hz, _⟩ := exists_extension_isFracDelaySolOn hα0 hα1 hr hT hF hy
    exact ⟨(WithTop.coe_lt_coe.mpr (by linarith)).trans_le
      (le_csSup (OrderTop.bddAbove S) ⟨T + δ, z, by linarith, hz, rfl⟩), h_agree T y hT hy⟩
  have h_prop2 : ∀ T : ℝ, 0 ≤ T → (T : WithTop ℝ) < Tmax → IsFracDelaySolOn α r F φ T x := by
    intro T hT hT_lt
    obtain ⟨_, ⟨T', y, _, hy, rfl⟩, hTT'⟩ :=
      (lt_csSup_iff (OrderTop.bddAbove S) hS_ne).mp hT_lt
    have hyT : IsFracDelaySolOn α r F φ T y := hy.mono (WithTop.coe_lt_coe.mp hTT').le
    exact hyT.congr hr hT hF.isContinuousCausalField.isCausalField (h_agree T y hT hyT)
  refine ⟨Tmax, x, hTmax_pos, hx_init, h_prop2, h_prop3, fun h_ne_top M ↦ ?_⟩
  by_contra! h_bdd
  obtain ⟨T, hT_eq⟩ := WithTop.ne_top_iff_exists.mp h_ne_top
  have hT_pos : 0 < T := WithTop.coe_lt_coe.mp (hT_eq ▸ hTmax_pos)
  have hx_sol_sub : ∀ b ∈ Ico 0 T, IsFracDelaySolOn α r F φ b x := fun b hb ↦
    h_prop2 b hb.1 (hT_eq ▸ WithTop.coe_lt_coe.mpr hb.2)
  have hx_cont_Ico : ContinuousOn x (Ico (-r) T) := fun t ht ↦ by
    let b : ℝ := max 0 ((t + T) / 2)
    have htb : t < b := (by linarith [ht.2] : t < (t + T) / 2).trans_le (le_max_right _ _)
    have hmem : Icc (-r) b ∈ 𝓝[Ico (-r) T] t := mem_nhdsWithin.mpr
      ⟨Iio b, isOpen_Iio, mem_Iio.mpr htb, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2.1, hs1.le⟩⟩
    exact ((hx_sol_sub b ⟨le_max_left _ _, max_lt hT_pos (by linarith [ht.2])⟩).continuousOn t
      ⟨ht.1, htb.le⟩).mono_of_mem_nhdsWithin hmem
  have hFx_cont_Ioo : ContinuousOn (fun s ↦ F s x) (Ioo 0 T) := fun t ht ↦ by
    have hcont_b := hF.isContinuousCausalField.continuousOn (by linarith [ht.1, ht.2])
      (hx_sol_sub ((t + T) / 2) ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩).continuousOn
    exact ((hcont_b t ⟨ht.1.le, by linarith [ht.2]⟩).continuousAt
      (Icc_mem_nhds ht.1 (by linarith [ht.2]))).continuousWithinAt
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  let R : ℝ := max (max Mφ M) 0
  have hxR_Ico : ∀ s ∈ Ico (-r) T, ‖x s‖ ≤ R := fun s hs ↦ by
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [hx_init s ⟨hs.1, hs0⟩]
      exact (hMφ s ⟨hs.1, hs0⟩).trans ((le_max_left Mφ M).trans (le_max_left (max Mφ M) 0))
    · exact (h_bdd s hs0.le (hT_eq ▸ WithTop.coe_lt_coe.mpr hs.2)).trans
        ((le_max_right Mφ M).trans (le_max_left (max Mφ M) 0))
  obtain ⟨L, hL, hlip⟩ := hF.lipschitzOn hT_pos.le (le_max_right (max Mφ M) 0)
  obtain ⟨φ₀, hφ₀_cont, _, hφ₀R⟩ := exists_continuous_extension_Icc (neg_nonpos.mpr hr) hφ
    fun s hs ↦ (hMφ s hs).trans ((le_max_left Mφ M).trans (le_max_left (max Mφ M) 0))
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF.isContinuousCausalField.continuousOn hT_pos.le hφ₀_cont.continuousOn)
  let KF : ℝ := max M₁ 0 + L * (2 * R)
  have hFx_bound : ∀ s ∈ Ioo 0 T, ‖F s x‖ ≤ KF := fun s hs ↦ by
    obtain ⟨xs, hxs_cont, hxs_eq, hxsR⟩ := exists_continuous_extension_Icc
      (by linarith [hs.1] : -r ≤ s) (hx_sol_sub s ⟨hs.1.le, hs.2⟩).continuousOn
      fun τ hτ ↦ hxR_Ico τ ⟨hτ.1, hτ.2.trans_lt hs.2⟩
    have heq_s : F s x = F s xs := hF.isContinuousCausalField.isCausalField.congr hs.1.le hxs_eq
    have hdiff : ‖F s xs - F s φ₀‖ ≤ L * (2 * R) :=
      hlip s (Ioo_subset_Icc_self hs) xs φ₀ hxs_cont.continuousOn hφ₀_cont.continuousOn
        (fun τ _ ↦ hxsR τ) (fun τ _ ↦ hφ₀R τ) (2 * R) (by positivity) fun τ _ ↦
          (norm_sub_le _ _).trans (by linarith [hxsR τ, hφ₀R τ])
    have hnorm := norm_le_insert' (F s xs) (F s φ₀)
    have h1 := (hM₁ s (Ioo_subset_Icc_self hs)).trans (le_max_left M₁ 0)
    rw [heq_s]; dsimp only [KF]; linarith
  let g : ℝ → E := fun s ↦ F s x
  let y : ℝ → E :=
    fun t ↦ if t < T then x t else φ 0 + MeasureTheory.riemannLiouvilleIntegral α 0 g T
  have hy_tendsto_LT : Tendsto y (𝓝[<] T) (𝓝 (y T)) := by
    have hadd : Tendsto (fun t ↦ φ 0 + MeasureTheory.riemannLiouvilleIntegral α 0 g t) (𝓝[<] T)
        (𝓝 (y T)) := by
      simpa only [y, lt_irrefl, ↓reduceIte] using tendsto_const_nhds.add
        (tendsto_riemannLiouvilleIntegral_left hα0 hT_pos hFx_cont_Ioo hFx_bound)
    refine hadd.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT_of_lt hT_pos] with t ht
    have hxt := (hx_sol_sub t ⟨ht.1.le, ht.2⟩).eq_add_riemannLiouvilleIntegral
      hF.isContinuousCausalField hα0 hα1 hr ht.1.le t ⟨ht.1.le, le_rfl⟩
    simp only [y, ht.2, ↓reduceIte, g, hxt]
  have hy_cont : ContinuousOn y (Icc (-r) T) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | htT
    · rw [← Ico_union_right (by linarith : -r ≤ t)]
      exact ContinuousWithinAt.union
        (hy_tendsto_LT.mono_left (nhdsWithin_mono t Ico_subset_Iio_self))
        continuousWithinAt_singleton
    · have hmem : Ico (-r) T ∈ 𝓝[Icc (-r) T] t := mem_nhdsWithin.mpr
        ⟨Iio T, isOpen_Iio, mem_Iio.mpr htT, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2.1, hs1⟩⟩
      exact ((hx_cont_Ico.congr fun s hs ↦ by simp [y, hs.2]) t
        ⟨ht.1, htT⟩).mono_of_mem_nhdsWithin hmem
  have hy_init : ∀ t ∈ Icc (-r) 0, y t = φ t := fun t ht ↦ by
    simp [y, ht.2.trans_lt hT_pos, hx_init t ht]
  have hy_int : ∀ t ∈ Icc 0 T,
      y t = φ 0 + MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ F s y) t := fun t ht ↦ by
    have hcongr : MeasureTheory.riemannLiouvilleIntegral α 0 g t =
        MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ F s y) t :=
      MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦
        hF.isContinuousCausalField.isCausalField.congr hs.1.le fun τ hτ ↦ by
          simp [y, hτ.2.trans_lt (hs.2.trans_le ht.2)]
    rw [← hcongr]
    rcases eq_or_lt_of_le ht.2 with rfl | htT
    · simp [y]
    · simp only [y, htT, ↓reduceIte]
      exact (hx_sol_sub t ⟨ht.1, htT⟩).eq_add_riemannLiouvilleIntegral
        hF.isContinuousCausalField hα0 hα1 hr ht.1 t ⟨ht.1, le_rfl⟩
  have hy_sol : IsFracDelaySolOn α r F φ T y :=
    (isFracDelaySolOn_iff_eq_add_riemannLiouvilleIntegral hF.isContinuousCausalField hα0 hα1 hr
      hT_pos.le).mpr ⟨hy_cont, hy_init, hy_int⟩
  have hlt_Tmax := (h_prop3 T y hT_pos.le hy_sol).1
  rw [hT_eq] at hlt_Tmax; exact lt_irrefl Tmax hlt_Tmax

/-- **Global uniqueness of Caputo fractional delay solutions**: for $0 < \alpha \le 1$, $r \ge 0$,
and a locally Lipschitz causal field $F$ with delay horizon $r$, any two global solutions on
$[-r, \infty)$ sharing the initial history $\varphi$ on $[-r, 0]$ coincide on $[-r, \infty)$. -/
theorem eqOn_of_isGlobalFracDelaySol
    {α r : ℝ} {F : ℝ → (ℝ → E) → E} {φ x y : ℝ → E}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hr : 0 ≤ r)
    (hF : IsLocallyLipschitzCausalField r F)
    (hx : IsGlobalFracDelaySol α r F φ x) (hy : IsGlobalFracDelaySol α r F φ y) :
    EqOn x y (Ici (-r)) := fun t ht ↦
  eqOn_of_isFracDelaySolOn hα0 hα1 hr (le_max_right t 0) hF
    (hx.isFracDelaySolOn (max t 0)) (hy.isFracDelaySolOn (max t 0)) ⟨ht, le_max_left t 0⟩

/-- **Global existence and uniqueness for globally Lipschitz Caputo fractional delay equations**:
for $0 < \alpha \le 1$, $r \ge 0$, a globally Lipschitz causal field $F$ with delay horizon $r$,
and a continuous initial history $\varphi$ on $[-r, 0]$, there exists a unique global solution on
$[-r, \infty)$. -/
theorem existsUnique_isGlobalFracDelaySol
    {α r : ℝ} {F : ℝ → (ℝ → E) → E} {φ : ℝ → E}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hr : 0 ≤ r)
    (hF : IsGloballyLipschitzCausalField r F) (hφ : ContinuousOn φ (Icc (-r) 0)) :
    ∃ x : ℝ → E, IsGlobalFracDelaySol α r F φ x ∧
      ∀ y : ℝ → E, IsGlobalFracDelaySol α r F φ y → EqOn y x (Ici (-r)) := by
  obtain ⟨Tmax, x, hTmax_pos, hx_init, hx_sol, _, hx_blowup⟩ :=
    exists_maximal_isFracDelaySol hα0 hα1 hr hF.isLocallyLipschitzCausalField hφ
  have hTmax_top : Tmax = ⊤ := by
    by_contra h_ne_top
    obtain ⟨T, hT_eq⟩ := WithTop.ne_top_iff_exists.mp h_ne_top
    have hT_pos : 0 < T := WithTop.coe_lt_coe.mp (hT_eq ▸ hTmax_pos)
    obtain ⟨L, hL, hlip⟩ := hF.lipschitz
    obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hF.isContinuousCausalField.continuousOn hT_pos.le continuous_zero.continuousOn)
    have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
    let C₀ : ℝ := max Mφ 0 + max M₀ 0 * T ^ α / Real.Gamma (α + 1)
    have hC₀ : 0 ≤ C₀ := by positivity
    let M : ℝ := C₀ * Real.mittagLeffler α 1 (L * T ^ α)
    have hbound : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < Tmax → ‖x t‖ ≤ M := fun t ht0 ht_max ↦ by
      have ht_lt : t < T := WithTop.coe_lt_coe.mp (hT_eq ▸ ht_max)
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · rw [hx_init 0 ⟨neg_nonpos.mpr hr, le_rfl⟩]
        have h1 : ‖φ 0‖ ≤ C₀ := by
          have := (hMφ 0 ⟨neg_nonpos.mpr hr, le_rfl⟩).trans (le_max_left Mφ 0)
          dsimp only [C₀]; linarith [show 0 ≤ max M₀ 0 * T ^ α / Real.Gamma (α + 1) by positivity]
        have hml_ge : 1 ≤ Real.mittagLeffler α 1 (L * T ^ α) := by
          simpa only [Real.mittagLeffler_zero, Real.Gamma_one, inv_one] using
            MeasureTheory.mittagLeffler_mono_of_nonneg hα0 one_pos le_rfl (by positivity)
        calc ‖φ 0‖ ≤ C₀ := h1
          _ = C₀ * 1 := (mul_one C₀).symm
          _ ≤ M := mul_le_mul_of_nonneg_left hml_ge hC₀
      · have hx_t := hx_sol t ht0 ht_max
        let u : ℝ → ℝ := fun q ↦ sSup ((fun s ↦ ‖x s‖) '' Icc (-r) q)
        have hu_nn : ∀ q ∈ Icc 0 t, 0 ≤ u q := fun _ _ ↦
          Real.sSup_nonneg <| forall_mem_image.2 fun _ _ ↦ norm_nonneg _
        have hu_bdd : ∀ q ∈ Icc 0 t, BddAbove ((fun s ↦ ‖x s‖) '' Icc (-r) q) := fun q hq ↦
          isCompact_Icc.bddAbove_image
            (hx_t.continuousOn.mono (Icc_subset_Icc_right hq.2)).norm
        have hu_mono : MonotoneOn u (Icc 0 t) := fun q₁ hq₁ q₂ hq₂ h12 ↦
          csSup_le_csSup (hu_bdd q₂ hq₂)
            (Set.Nonempty.image _ ⟨0, neg_nonpos.mpr hr, hq₁.1⟩)
            (image_mono (Icc_subset_Icc_right h12))
        have hle_u : ∀ q ∈ Icc 0 t, ∀ s ∈ Icc (-r) q, ‖x s‖ ≤ u q := fun q hq s hs ↦
          le_csSup (hu_bdd q hq) ⟨s, hs, rfl⟩
        have hFx_bound : ∀ s ∈ Icc 0 t, ‖F s x‖ ≤ max M₀ 0 + L * u s := fun s hs ↦ by
          have hdiff : ‖F s x - F s 0‖ ≤ L * u s :=
            hlip s hs.1 x 0 (u s) (hu_nn s hs) fun τ hτ ↦
              by simpa only [Pi.zero_apply, sub_zero] using hle_u s hs τ hτ
          have hnorm := norm_le_insert' (F s x) (F s 0)
          have h0 := (hM₀ s ⟨hs.1, hs.2.trans ht_lt.le⟩).trans (le_max_left M₀ 0)
          linarith
        have hx_int := hx_t.eq_add_riemannLiouvilleIntegral
          hF.isContinuousCausalField hα0 hα1 hr ht0
        have hstep : ∀ q ∈ Ioc 0 t, u q ≤ C₀ * q ^ ((1 : ℝ) - 1) +
              (L / Real.Gamma α) * ∫ s in (0 : ℝ)..q, (q - s) ^ (α - 1) * u s := fun q hq ↦ by
          rw [sub_self, Real.rpow_zero, mul_one]
          refine csSup_le (Set.Nonempty.image _ ⟨0, neg_nonpos.mpr hr, hq.1.le⟩) ?_
          rintro _ ⟨τ, hτ, rfl⟩
          have hint_nn : 0 ≤ (L / Real.Gamma α) *
              ∫ s in (0 : ℝ)..q, (q - s) ^ (α - 1) * u s := by
            rw [intervalIntegral.integral_of_le hq.1.le, integral_Ioc_eq_integral_Ioo]
            exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
              mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
                (hu_nn s ⟨hs.1.le, hs.2.le.trans hq.2⟩))
          rcases le_or_gt τ 0 with hτ0 | hτ0
          · dsimp only; rw [hx_init τ ⟨hτ.1, hτ0⟩]
            have := (hMφ τ ⟨hτ.1, hτ0⟩).trans (le_max_left Mφ 0)
            dsimp only [C₀]
            linarith [show 0 ≤ max M₀ 0 * T ^ α / Real.Gamma (α + 1) by positivity]
          · dsimp only; rw [hx_int τ ⟨hτ0.le, hτ.2.trans hq.2⟩]
            have hbd := norm_riemannLiouvilleIntegral_le_of_le_add_mul hα0 hτ0.le hτ.2 hq.2
              (le_max_right M₀ 0) hL hu_nn hu_mono hFx_bound
            have hnorm_x := norm_add_le (φ 0)
              (MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ F s x) τ)
            have hφ0 := (hMφ 0 ⟨neg_nonpos.mpr hr, le_rfl⟩).trans (le_max_left Mφ 0)
            have hqT := Real.rpow_le_rpow hq.1.le (hq.2.trans ht_lt.le) hα0.le
            have : max M₀ 0 * q ^ α / Real.Gamma (α + 1) ≤
                max M₀ 0 * T ^ α / Real.Gamma (α + 1) := by gcongr
            dsimp only [C₀]; linarith
        have hgron := MeasureTheory.fractional_gronwall_rpow_mittagLeffler hα0 one_pos hC₀
          (fun s hs ↦ hu_nn s (Ioc_subset_Icc_self hs))
          (hu_mono.mono (by rw [uIcc_of_le ht0])).intervalIntegrable
          (fun _ _ ↦ div_nonneg hL (Real.Gamma_pos_of_pos hα0).le)
          monotoneOn_const hstep ⟨ht_pos, le_rfl⟩ (w := L / Real.Gamma α) le_rfl
        have hml_mono : Real.mittagLeffler α 1 (L * t ^ α) ≤
            Real.mittagLeffler α 1 (L * T ^ α) :=
          MeasureTheory.mittagLeffler_mono_of_nonneg hα0 one_pos (by positivity)
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0 ht_lt.le hα0.le) hL)
        calc ‖x t‖ ≤ u t := hle_u t ⟨ht0, le_rfl⟩ t ⟨by linarith, le_rfl⟩
          _ ≤ C₀ * Real.Gamma 1 * t ^ ((1 : ℝ) - 1) *
                Real.mittagLeffler α 1 (L / Real.Gamma α * Real.Gamma α * t ^ α) := hgron
          _ = C₀ * Real.mittagLeffler α 1 (L * t ^ α) := by
                simp [div_mul_cancel₀ _ (Real.Gamma_pos_of_pos hα0).ne']
          _ ≤ M := mul_le_mul_of_nonneg_left hml_mono hC₀
    obtain ⟨t, ht0, ht_max, ht_gt⟩ := hx_blowup h_ne_top M
    exact not_lt.mpr (hbound t ht0 ht_max) ht_gt
  have hx_glob : IsGlobalFracDelaySol α r F φ x :=
    (isGlobalFracDelaySol_iff α r F φ x).mpr ⟨fun t ht ↦ by
      let T : ℝ := max t 0 + 1
      have ht_lt : t < T := by linarith [le_max_left t 0]
      exact ((hx_sol T (by positivity) (hTmax_top ▸ WithTop.coe_lt_top T)).continuousOn t
        ⟨ht, ht_lt.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
          ⟨Iio T, isOpen_Iio, mem_Iio.mpr ht_lt, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩),
      hx_init, fun t ht ↦ (hx_sol (t + 1) (by linarith)
        (hTmax_top ▸ WithTop.coe_lt_top (t + 1))).hasCaputoDerivAt ⟨ht, by linarith⟩⟩
  exact ⟨x, hx_glob, fun y hy ↦ eqOn_of_isGlobalFracDelaySol hα0 hα1 hr
    hF.isLocallyLipschitzCausalField hy hx_glob⟩

end Existence

end FractionalDelayDifferential
