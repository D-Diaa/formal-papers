module

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Fractional Integration by Parts and Order-2 Caputo–Volterra Identities

Develops right-sided continuity and semigroup laws, Fubini adjointness, order-$2$
Caputo–Volterra identities, differentiability and interval integrability of right-sided
fractional derivatives, and fractional integration by parts on $[a, b]$ for Caputo derivatives of
orders $0 < \sigma < 1$ and $1 < \beta < 2$ over real Banach spaces $E$.
-/

public section

open Filter Set
open scoped ContDiff Interval Pointwise Topology

namespace MeasureTheory

section Helpers

private lemma intervalIntegrable_sub_rpow {γ a b : ℝ} (hγ : -1 < γ) :
    IntervalIntegrable (fun x : ℝ ↦ (b - x) ^ γ) volume a b := by
  simpa [sub_self] using
    ((intervalIntegral.intervalIntegrable_rpow' hγ (a := 0) (b := b - a)).comp_sub_left b).symm

private lemma eqOn_Ioo_iteratedDeriv_within {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) {a b : ℝ} (f : ℝ → E) :
    EqOn (iteratedDeriv n f) (iteratedDerivWithin n f (Icc a b)) (Ioo a b) := fun t ht ↦ by
  have hs : (univ : Set ℝ) =ᶠ[𝓝 t] Icc a b := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact ⟨fun _ ↦ Ioo_subset_Icc_self hu, fun _ ↦ trivial⟩
  rw [← iteratedDerivWithin_univ]
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_congr_set hs n]

private lemma caputoDerivOrder_eq_rl_within {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {ν a b x : ℝ} {f : ℝ → E} (hx : x ≤ b) :
    caputoDerivOrder n ν a f x =
      riemannLiouvilleIntegral ((n : ℝ) - ν) a (iteratedDerivWithin n f (Icc a b)) x := by
  rw [caputoDerivOrder_def]
  exact riemannLiouvilleIntegral_congr fun _ ht ↦
    eqOn_Ioo_iteratedDeriv_within n f ⟨ht.1, ht.2.trans_le hx⟩

private lemma hasDerivAt_derivWithin_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} (hn : n ≠ 0) {a b x : ℝ} {f : ℝ → E} (hab : a < b)
    (hf : ContDiffOn ℝ n f (Icc a b)) (hx : x ∈ Ioo (min a b) (max a b)) :
    HasDerivAt f (derivWithin f (Icc a b) x) x := by
  rw [min_eq_left hab.le, max_eq_right hab.le] at hx
  have hd := ((hf.differentiableOn hn x (Ioo_subset_Icc_self hx)).differentiableAt
    (Icc_mem_nhds hx.1 hx.2)).hasDerivAt
  rwa [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)] at hd

end Helpers

section Adjointness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For $\alpha > 0$, $a \le b$, and $f \in C([a, b]; E)$, $I_{b^-}^\alpha f$ is continuous on
$[a, b]$. -/
private lemma continuousOn_riemannLiouvilleIntegralRight {α a b : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (riemannLiouvilleIntegralRight α b f) (Icc a b) := by
  have hr : ContinuousOn (fun s : ℝ ↦ a + b - s) (Icc a b) :=
    continuousOn_const.sub continuousOn_id
  have hm : MapsTo (fun s : ℝ ↦ a + b - s) (Icc a b) (Icc a b) :=
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  exact ((continuousOn_riemannLiouvilleIntegral hα hab (hf.comp hr hm)).comp hr hm).congr
    fun x _ ↦ riemannLiouvilleIntegralRight_eq_left_comp_sub α a b f x

/-- **Right-sided Riemann–Liouville semigroup theorem** on $[a, b]$. -/
theorem riemannLiouvilleIntegralRight_riemannLiouvilleIntegralRight [CompleteSpace E]
    {α β a b x : ℝ} {f : ℝ → E} (hα : 0 < α) (hβ : 0 < β)
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    riemannLiouvilleIntegralRight α b (riemannLiouvilleIntegralRight β b f) x =
      riemannLiouvilleIntegralRight (α + β) b f x := by
  have hg : ContinuousOn (fun s ↦ f (a + b - s)) (Icc a b) := hf.comp
    (continuousOn_const.sub continuousOn_id) fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [riemannLiouvilleIntegralRight_eq_left_comp_sub α a b _ x,
    show (fun s ↦ riemannLiouvilleIntegralRight β b f (a + b - s)) =
        riemannLiouvilleIntegral β a (fun s ↦ f (a + b - s)) from funext fun s ↦ by
      rw [riemannLiouvilleIntegralRight_eq_left_comp_sub β a b f, sub_sub_cancel],
    riemannLiouvilleIntegral_riemannLiouvilleIntegral hα hβ hg ⟨by linarith [hx.2],
      by linarith [hx.1]⟩, riemannLiouvilleIntegralRight_eq_left_comp_sub (α + β) a b f x]

/-- **Fubini adjointness of Riemann–Liouville fractional integrals** on $[a, b]$. -/
theorem integral_smul_riemannLiouvilleIntegral_eq [CompleteSpace E]
    {α a b : ℝ} {φ : ℝ → ℝ} {ψ : ℝ → E} (hα : 0 < α) (hab : a ≤ b)
    (hφ : ContinuousOn φ (Icc a b)) (hψ : ContinuousOn ψ (Icc a b)) :
    ∫ x in a..b, φ x • riemannLiouvilleIntegral α a ψ x =
      ∫ x in a..b, riemannLiouvilleIntegralRight α b φ x • ψ x := by
  rcases eq_or_lt_of_le hab with rfl | _
  · simp
  · obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
    obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ
    have hMφ0 : 0 ≤ Mφ := (norm_nonneg (φ a)).trans (hMφ a ⟨le_rfl, hab⟩)
    have hMψ0 : 0 ≤ Mψ := (norm_nonneg (ψ a)).trans (hMψ a ⟨le_rfl, hab⟩)
    let μ : Measure ℝ := volume.restrict (Ioo a b)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    let K : ℝ × ℝ → E :=
      S.indicator fun p ↦ (φ p.1 * ((p.1 - p.2) ^ (α - 1) / Real.Gamma α)) • ψ p.2
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
      have hφm : AEStronglyMeasurable φ μ :=
        (hφ.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
      have hψm : AEStronglyMeasurable ψ μ :=
        (hψ.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
      exact (((hφm.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst (ν := μ))).mul
        (((measurable_fst.sub measurable_snd).pow_const _).div_const
          _).aestronglyMeasurable).smul
        (hψm.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd (μ := μ)))).indicator
        (isOpen_lt continuous_snd continuous_fst).measurableSet
    have hK_slice : ∀ x ∈ Ioo a b, ∀ t ∈ Ioo a b, K (x, t) = (Ioo a x).indicator
        (fun t ↦ φ x • (((x - t) ^ (α - 1) / Real.Gamma α) • ψ t)) t := fun x _ t ht ↦ by
      by_cases htx : t < x
      · simp [K, S, htx, indicator_of_mem (show t ∈ Ioo a x from ⟨ht.1, htx⟩), smul_smul]
      · simp [K, S, htx]
    have hslice_int : ∀ x ∈ Ioo a b, Integrable (fun t ↦ K (x, t)) μ := fun x hx ↦
      (((integrable_indicator_iff measurableSet_Ioo).mpr (by
        rw [IntegrableOn, Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hx.2.le)]
        exact (riemannLiouvilleIntegrable_iff.mp (ContinuousOn.riemannLiouvilleIntegrable hα
          (hψ.mono (Icc_subset_Icc_right hx.2.le)))).smul (φ x))).congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact (hK_slice x hx t ht).symm))
    have hK_int : IntegrableOn K (Ioo a b ×ˢ Ioo a b) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff hK_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; exact hslice_int x hx
      let C : ℝ := Mφ * Mψ * (b - a) ^ α / (α * Real.Gamma α)
      refine (integrableOn_const (C := C) measure_Ioo_lt_top.ne).mono'
        hK_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hsub : Ioo a x ⊆ Ioo a b := Ioo_subset_Ioo_right hx.2.le
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ t, ‖K (x, t)‖ ∂μ
          ≤ ∫ t, (Ioo a x).indicator
              (fun t ↦ (Mφ * Mψ / Real.Gamma α) * (x - t) ^ (α - 1)) t ∂μ :=
            integral_mono_ae (hslice_int x hx).norm ((integrable_indicator_iff
              measurableSet_Ioo).mpr (by
                rw [IntegrableOn, Measure.restrict_restrict_of_subset hsub]
                exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mp
                  (intervalIntegrable_sub_rpow (by linarith))).const_mul _)) (by
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              rw [hK_slice x hx t ht, norm_indicator_eq_indicator_norm]
              by_cases htx : t ∈ Ioo a x
              · simp only [indicator_of_mem htx, norm_smul, Real.norm_eq_abs, abs_div,
                  abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr htx.2) _), abs_of_pos hG]
                have h1 := hMφ x (Ioo_subset_Icc_self hx)
                have h2 := hMψ t (Ioo_subset_Icc_self ht); rw [Real.norm_eq_abs] at h1
                have hk : 0 ≤ (x - t) ^ (α - 1) / Real.Gamma α :=
                  div_nonneg (Real.rpow_nonneg (sub_pos.mpr htx.2).le _) hG.le
                calc |φ x| * ((x - t) ^ (α - 1) / Real.Gamma α * ‖ψ t‖)
                    ≤ Mφ * ((x - t) ^ (α - 1) / Real.Gamma α * Mψ) := by gcongr
                  _ = Mφ * Mψ / Real.Gamma α * (x - t) ^ (α - 1) := by ring
              · simp [indicator_of_notMem htx])
        _ = Mφ * Mψ * (x - a) ^ α / (α * Real.Gamma α) := by
            rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
              integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le hx.1.le,
              intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (α - 1)) x, sub_self,
              integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne',
              sub_zero]; ring
        _ ≤ C := by
            dsimp only [C]; have hxa : 0 ≤ x - a := (sub_pos.mpr hx.1).le; gcongr; linarith [hx.2]
    have hlhs : ∫ x in a..b, φ x • riemannLiouvilleIntegral α a ψ x =
        ∫ x in Ioo a b, ∫ t in Ioo a b, K (x, t) := by
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ hK_slice x hx t ht,
        integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset
          (Ioo_subset_Ioo_right hx.2.le), integral_smul, riemannLiouvilleIntegral_def]
    have hrhs : ∫ t in Ioo a b, ∫ x in Ioo a b, K (x, t) =
        ∫ t in a..b, riemannLiouvilleIntegralRight α b φ t • ψ t := by
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [setIntegral_congr_fun (g := (Ioo t b).indicator
          (fun x ↦ (((x - t) ^ (α - 1) / Real.Gamma α) • φ x) • ψ t)) measurableSet_Ioo
          fun x hx ↦ by
            by_cases htx : t < x
            · simp [K, S, htx, indicator_of_mem (show x ∈ Ioo t b from ⟨htx, hx.2⟩),
                smul_eq_mul, mul_comm]
            · simp [K, S, htx],
        integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset
          (Ioo_subset_Ioo_left ht.1.le), integral_smul_const, riemannLiouvilleIntegralRight_def]
    rw [hlhs, ← setIntegral_prod K hK_int, ← setIntegral_prod_swap,
      setIntegral_prod (fun p : ℝ × ℝ ↦ K p.swap) hK_int.swap]; exact hrhs

end Adjointness

section CaputoVolterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Order-$2$ Caputo–Volterra identity on $[a, b]$**. -/
theorem riemannLiouvilleIntegral_sub_one_caputoDerivOrder_two {β a b x : ℝ} {f : ℝ → E}
    (hβ1 : 1 < β) (hβ2 : β < 2) (hab : a ≤ b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hx : x ∈ Icc a b) :
    riemannLiouvilleIntegral (β - 1) a (caputoDerivOrder 2 β a f) x =
      derivWithin f (Icc a b) x - derivWithin f (Icc a b) a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [le_antisymm hx.2 hx.1]
  · rcases eq_or_lt_of_le hx.1 with rfl | hax
    · simp
    · rw [riemannLiouvilleIntegral_congr (g := riemannLiouvilleIntegral (2 - β) a
            (iteratedDerivWithin 2 f (Icc a b))) fun _ ht ↦ by
          rw [caputoDerivOrder_eq_rl_within (ht.2.le.trans hx.2), Nat.cast_two],
        riemannLiouvilleIntegral_riemannLiouvilleIntegral (sub_pos.mpr hβ1) (sub_pos.mpr hβ2)
          (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hlt)) hx,
        show β - 1 + (2 - β) = 1 by ring, riemannLiouvilleIntegral_one,
        show (∫ t in Ioo a x, iteratedDerivWithin 2 f (Icc a b) t) =
            ∫ t in Ioo a x, deriv (derivWithin f (Icc a b)) t from
          setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
            rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
              derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2))],
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax.le,
        intervalIntegral.integral_deriv_of_contDiffOn_Icc ((hf.derivWithin (uniqueDiffOn_Icc hlt)
          (by norm_num)).mono (Icc_subset_Icc_right hx.2)) hax.le]

/-- **Global order-$2$ Caputo–Volterra identity** for $f \in C^2(\mathbb{R}; E)$. -/
theorem riemannLiouvilleIntegral_sub_one_caputoDerivOrder_two_of_contDiff {β a x : ℝ} {f : ℝ → E}
    (hβ1 : 1 < β) (hβ2 : β < 2) (hax : a ≤ x) (hf : ContDiff ℝ 2 f) :
    riemannLiouvilleIntegral (β - 1) a (caputoDerivOrder 2 β a f) x = deriv f x - deriv f a := by
  rcases eq_or_lt_of_le hax with rfl | hlt
  · simp
  · rw [riemannLiouvilleIntegral_sub_one_caputoDerivOrder_two
        hβ1 hβ2 hax hf.contDiffOn ⟨hax, le_rfl⟩]
    have hd := hf.differentiable (by norm_num)
    rw [(hd x).hasDerivAt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hlt) x ⟨hax, le_rfl⟩),
      (hd a).hasDerivAt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hlt) a ⟨le_rfl, hax⟩)]

/-- **Order-$2$ right-sided Caputo–Volterra identity on $[a, b]$**. -/
theorem riemannLiouvilleIntegralRight_caputoDerivRightOrder_two {β a b x : ℝ} {f : ℝ → E}
    (hβ1 : 1 < β) (hβ2 : β < 2) (hab : a ≤ b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hx : x ∈ Icc a b) :
    riemannLiouvilleIntegralRight (β - 1) b (caputoDerivRightOrder 2 β b f) x =
      derivWithin f (Icc a b) b - derivWithin f (Icc a b) x := by
  rcases eq_or_lt_of_le hx.2 with rfl | _
  · simp
  · let g : ℝ → E := fun s ↦ f (a + b - s)
    have hg : ContDiffOn ℝ 2 g (Icc a b) := hf.comp (contDiff_const.sub contDiff_id).contDiffOn
      fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hvadd : (a + b) +ᵥ -(Icc a b) = Icc a b := by
      ext y; simp only [Set.mem_vadd_set, Set.mem_neg, Set.mem_Icc, vadd_eq_add]
      exact ⟨fun ⟨_, ⟨ht1, ht2⟩, hty⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨hy1, hy2⟩ ↦ ⟨y - (a + b), ⟨by linarith, by linarith⟩, by ring⟩⟩
    have hder : ∀ y, derivWithin g (Icc a b) y = -derivWithin f (Icc a b) (a + b - y) :=
      fun y ↦ by
        simpa only [iteratedDerivWithin_one, hvadd, pow_one, neg_smul, one_smul] using
          congrFun (iteratedDerivWithin_comp_const_sub (n := 1) (f := f) (s := Icc a b) (a + b)) y
    rw [riemannLiouvilleIntegralRight_eq_left_comp_sub (β - 1) a b _ x,
      show (fun s ↦ caputoDerivRightOrder 2 β b f (a + b - s)) = caputoDerivOrder 2 β a g from
        funext fun s ↦ by
          rw [caputoDerivRightOrder_eq_left_comp_sub 2 β a b f (a + b - s), sub_sub_cancel],
      riemannLiouvilleIntegral_sub_one_caputoDerivOrder_two hβ1 hβ2 hab hg
        ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      hder (a + b - x), hder a, sub_sub_cancel, add_sub_cancel_left]; abel

/-- **Global order-$2$ right-sided Caputo–Volterra identity** for $f \in C^2(\mathbb{R}; E)$. -/
theorem riemannLiouvilleIntegralRight_caputoDerivRightOrder_two_of_contDiff {β b x : ℝ}
    {f : ℝ → E} (hβ1 : 1 < β) (hβ2 : β < 2) (hxb : x ≤ b) (hf : ContDiff ℝ 2 f) :
    riemannLiouvilleIntegralRight (β - 1) b (caputoDerivRightOrder 2 β b f) x =
      deriv f b - deriv f x := by
  rcases eq_or_lt_of_le hxb with rfl | hlt
  · simp
  · rw [riemannLiouvilleIntegralRight_caputoDerivRightOrder_two hβ1 hβ2 hxb hf.contDiffOn
      ⟨le_rfl, hxb⟩]
    have hd := hf.differentiable (by norm_num)
    rw [(hd b).hasDerivAt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hlt) b ⟨hxb, le_rfl⟩),
      (hd x).hasDerivAt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hlt) x ⟨le_rfl, hxb⟩)]

end CaputoVolterra

section DiffAndIntegrability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- For $\sigma < 1$, $a < b$, $f \in C^1([a, b]; E)$, and $x \in (a, b)$,
$I_{a^+}^{1 - \sigma} f$ is differentiable at $x$. -/
theorem differentiableAt_riemannLiouvilleIntegral_one_sub {σ a b x : ℝ} {f : ℝ → E}
    (hσ : σ < 1) (hab : a < b) (hf : ContDiffOn ℝ 1 f (Icc a b)) (hx : x ∈ Ioo a b) :
    DifferentiableAt ℝ (riemannLiouvilleIntegral (1 - σ) a f) x := by
  let g : ℝ → E := derivWithin f (Icc a b)
  have hgc : ContinuousOn g (Icc a b) := hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hev : riemannLiouvilleIntegral (1 - σ) a f =ᶠ[𝓝 x] fun y ↦
      (∫ t in Ioo a y, riemannLiouvilleIntegral (1 - σ) a g t) +
        ((y - a) ^ (1 - σ) / Real.Gamma (2 - σ)) • f a := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [riemannLiouvilleIntegral_congr (g := (fun _ ↦ f a) + riemannLiouvilleIntegral 1 a g)
        fun t ht ↦ by
          dsimp only [Pi.add_apply]
          rw [riemannLiouvilleIntegral_one, setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
              derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 (hu.2.trans_le (ht.2.le.trans hy.2.le))),
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
            intervalIntegral.integral_deriv_of_contDiffOn_Icc
              (hf.mono (Icc_subset_Icc_right (ht.2.le.trans hy.2.le))) ht.1.le, add_sub_cancel],
      riemannLiouvilleIntegral_add (ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hσ)
        (continuousOn_const (c := f a))) (ContinuousOn.riemannLiouvilleIntegrable
        (sub_pos.mpr hσ) ((continuousOn_riemannLiouvilleIntegral one_pos hab.le hgc).mono
          (Icc_subset_Icc_right hy.2.le))),
      riemannLiouvilleIntegral_const (sub_pos.mpr hσ) hy.1.le (f a),
      show 1 - σ + 1 = 2 - σ by ring,
      riemannLiouvilleIntegral_riemannLiouvilleIntegral (sub_pos.mpr hσ) one_pos hgc
        (Ioo_subset_Icc_self hy), add_comm (1 - σ) 1,
      ← riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos (sub_pos.mpr hσ) hgc
        (Ioo_subset_Icc_self hy), riemannLiouvilleIntegral_one, add_comm]
  have hIg := continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hσ) hab.le hgc
  have hint : IntervalIntegrable (riemannLiouvilleIntegral (1 - σ) a g) volume a x :=
    (hIg.mono (by rw [uIcc_of_le hx.1.le]; exact Icc_subset_Icc_right hx.2.le)).intervalIntegrable
  refine (((intervalIntegral.integral_hasDerivAt_right hint
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hIg.mono Ioo_subset_Icc_self) x hx)
    (hIg.continuousAt (Icc_mem_nhds hx.1 hx.2))).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [intervalIntegral.integral_of_le hy.1.le,
        integral_Ioc_eq_integral_Ioo])).differentiableAt.add
    (((((hasDerivAt_id' x).sub_const a).rpow_const (p := 1 - σ)
      (Or.inl (sub_pos.mpr hx.1).ne')).div_const _).smul_const
      (f a)).differentiableAt).congr_of_eventuallyEq hev

/-- $\frac{\mathrm{d}}{\mathrm{d}x}(I_{b^-}^{1 - \sigma} f)(x) = -(D_{b^-}^{1, \sigma} f)(x)$ on
$(a, b)$ for $f \in C^1([a, b]; E)$. -/
private lemma hasDerivAt_riemannLiouvilleIntegralRight_one_sub {σ a b x : ℝ} {f : ℝ → E}
    (hσ : σ < 1) (hab : a < b) (hf : ContDiffOn ℝ 1 f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (riemannLiouvilleIntegralRight (1 - σ) b f)
      (-riemannLiouvilleDerivRightOrder 1 σ b f x) x := by
  have hg : ContDiffOn ℝ 1 (fun s ↦ f (a + b - s)) (Icc a b) := hf.comp
    (contDiff_const.sub contDiff_id).contDiffOn
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hd : DifferentiableAt ℝ (riemannLiouvilleIntegralRight (1 - σ) b f) x := by
    rw [show riemannLiouvilleIntegralRight (1 - σ) b f =
        fun y ↦ riemannLiouvilleIntegral (1 - σ) a (fun s ↦ f (a + b - s)) (a + b - y) from
        funext (riemannLiouvilleIntegralRight_eq_left_comp_sub (1 - σ) a b f)]
    exact (differentiableAt_riemannLiouvilleIntegral_one_sub hσ hab hg
      ⟨by linarith [hx.2], by linarith [hx.1]⟩).comp x
      ((differentiableAt_const (a + b)).sub differentiableAt_id)
  refine hd.hasDerivAt.congr_deriv ?_
  rw [riemannLiouvilleDerivRightOrder_def, Nat.cast_one, iteratedDeriv_one, pow_one, neg_smul,
    one_smul, neg_neg]

/-- For $0 < \sigma < 1$, $a \le b$, and $f \in C^1([a, b]; E)$, $D_{b^-}^{1, \sigma} f$ is
interval integrable on $[a, b]$. -/
theorem intervalIntegrable_riemannLiouvilleDerivRightOrder_one {σ a b : ℝ} {f : ℝ → E}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hab : a ≤ b) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    IntervalIntegrable (riemannLiouvilleDerivRightOrder 1 σ b f) volume a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact IntervalIntegrable.refl
  · have hcont : ContinuousOn (fun x ↦
        -riemannLiouvilleIntegralRight (1 - σ) b (derivWithin f (Icc a b)) x) (Icc a b) :=
      (continuousOn_riemannLiouvilleIntegralRight (sub_pos.mpr hσ1) hlt.le
        (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl)).neg
    have h0 := intervalIntegrable_sub_rpow (a := a) (b := b) (by linarith : -1 < -σ)
    have hpow : IntervalIntegrable (fun x ↦ ((b - x) ^ (-σ) / Real.Gamma (1 - σ)) • f b) volume
        a b := ⟨(h0.div_const _).1.smul_const (f b), (h0.div_const _).2.smul_const (f b)⟩
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp
      ((hcont.intervalIntegrable_of_Icc hlt.le).add hpow)).congr_fun (fun x hx ↦ ?_)
      measurableSet_Ioo)
    dsimp only
    rw [riemannLiouvilleDerivRightOrder_eq_caputoDerivRightOrder_add_sum_within (n := 1) le_rfl
      (by norm_num; linarith) (by norm_num; linarith) hx hf, Finset.sum_range_one,
      Nat.cast_zero, zero_sub, zero_add, pow_zero, one_mul, iteratedDerivWithin_zero,
      caputoDerivRightOrder_def, Nat.cast_one, pow_one, neg_smul, one_smul,
      riemannLiouvilleIntegralRight_congr (g := iteratedDeriv 1 f) fun t ht ↦ by
        rw [iteratedDeriv_one]
        exact derivWithin_of_mem_nhds (Icc_mem_nhds (hx.1.trans ht.1) ht.2)]

/-- For $1 < \beta < 2$, $a \le b$, and $f \in C^2([a, b]; E)$ with $f(b) = 0$,
$D_{b^-}^{2, \beta} f$ is interval integrable on $[a, b]$. -/
theorem intervalIntegrable_riemannLiouvilleDerivRightOrder_two {β a b : ℝ} {f : ℝ → E}
    (hβ1 : 1 < β) (hβ2 : β < 2) (hab : a ≤ b) (hf : ContDiffOn ℝ 2 f (Icc a b)) (hfb : f b = 0) :
    IntervalIntegrable (riemannLiouvilleDerivRightOrder 2 β b f) volume a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact IntervalIntegrable.refl
  · have hcont : ContinuousOn
        (riemannLiouvilleIntegralRight (2 - β) b (iteratedDerivWithin 2 f (Icc a b))) (Icc a b) :=
      continuousOn_riemannLiouvilleIntegralRight (sub_pos.mpr hβ2) hlt.le
        (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hlt))
    have h0 := intervalIntegrable_sub_rpow (a := a) (b := b) (by linarith : -1 < 1 - β)
    have hpow : IntervalIntegrable (fun x ↦ (-(b - x) ^ (1 - β) / Real.Gamma (2 - β)) •
        derivWithin f (Icc a b) b) volume a b :=
      ⟨(h0.neg.div_const _).1.smul_const _, (h0.neg.div_const _).2.smul_const _⟩
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp
      ((hcont.intervalIntegrable_of_Icc hlt.le).add hpow)).congr_fun (fun x hx ↦ ?_)
      measurableSet_Ioo)
    dsimp only
    rw [riemannLiouvilleDerivRightOrder_eq_caputoDerivRightOrder_add_sum_within (n := 2)
      (by omega) (by norm_num; linarith) (by norm_num; linarith) hx hf,
      Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_zero, Nat.cast_one,
      iteratedDerivWithin_zero, iteratedDerivWithin_one, hfb, smul_zero, zero_add, pow_one,
      neg_one_mul, caputoDerivRightOrder_def, Nat.cast_two, show (-1 : ℝ) ^ 2 = 1 by norm_num,
      one_smul, show (1 : ℝ) + 1 - β = 2 - β by ring,
      riemannLiouvilleIntegralRight_congr (g := iteratedDeriv 2 f) fun _ ht ↦
        (eqOn_Ioo_iteratedDeriv_within 2 f ⟨hx.1.trans ht.1, ht.2⟩).symm]

end DiffAndIntegrability

section FractionalIBP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Fractional integration by parts for Caputo derivatives of order $0 < \sigma < 1$**. -/
theorem integral_smul_caputoDerivOrder_one {σ a b : ℝ} {φ : ℝ → ℝ} {ψ : ℝ → E}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hab : a < b)
    (hφ : ContDiffOn ℝ 1 φ (Icc a b)) (hψ : ContDiffOn ℝ 1 ψ (Icc a b)) :
    ∫ x in a..b, φ x • caputoDerivOrder 1 σ a ψ x =
      -(riemannLiouvilleIntegralRight (1 - σ) b φ a • ψ a) +
        ∫ x in a..b, riemannLiouvilleDerivRightOrder 1 σ b φ x • ψ x := by
  let ψ₁ : ℝ → E := derivWithin ψ (Icc a b)
  have hψ₁ : ContinuousOn ψ₁ (Icc a b) :=
    hψ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  rw [intervalIntegral.integral_congr (g := fun x ↦ φ x • riemannLiouvilleIntegral (1 - σ) a ψ₁ x)
      fun x hx ↦ by
        rw [uIcc_of_le hab.le] at hx; rw [caputoDerivOrder_eq_rl_within hx.2, Nat.cast_one]
        congr 1; exact riemannLiouvilleIntegral_congr fun _ _ ↦ by rw [iteratedDerivWithin_one],
    integral_smul_riemannLiouvilleIntegral_eq (sub_pos.mpr hσ1) hab.le hφ.continuousOn hψ₁]
  have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (by rw [uIcc_of_le hab.le]
        exact continuousOn_riemannLiouvilleIntegralRight (sub_pos.mpr hσ1) hab.le hφ.continuousOn)
    (by rw [uIcc_of_le hab.le]; exact hψ.continuousOn)
    (fun x hx ↦ by
      rw [min_eq_left hab.le, max_eq_right hab.le] at hx
      exact hasDerivAt_riemannLiouvilleIntegralRight_one_sub hσ1 hab hφ hx)
    (fun x hx ↦ hasDerivAt_derivWithin_Icc one_ne_zero hab hψ hx)
    (intervalIntegrable_riemannLiouvilleDerivRightOrder_one hσ0 hσ1 hab.le hφ).neg
    (hψ₁.intervalIntegrable_of_Icc hab.le)
  rw [hibp, riemannLiouvilleIntegralRight_same, zero_smul, zero_sub]
  simp only [Pi.neg_apply, neg_smul, intervalIntegral.integral_neg, sub_neg_eq_add]

/-- Real-valued multiplication specialization of
`MeasureTheory.integral_smul_caputoDerivOrder_one`. -/
theorem integral_mul_caputoDerivOrder_one {σ a b : ℝ} {φ ψ : ℝ → ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hab : a < b)
    (hφ : ContDiffOn ℝ 1 φ (Icc a b)) (hψ : ContDiffOn ℝ 1 ψ (Icc a b)) :
    ∫ x in a..b, φ x * caputoDerivOrder 1 σ a ψ x =
      -(riemannLiouvilleIntegralRight (1 - σ) b φ a * ψ a) +
        ∫ x in a..b, riemannLiouvilleDerivRightOrder 1 σ b φ x * ψ x :=
  integral_smul_caputoDerivOrder_one hσ0 hσ1 hab hφ hψ

/-- **Order-$2$ fractional integration by parts on $[a, b]$** (domain-local boundary form using
`caputoDerivRightOrder 1 (β - 1) b φ a`). -/
theorem integral_smul_caputoDerivOrder_two_within {β a b : ℝ} {φ : ℝ → ℝ} {ψ : ℝ → E}
    (hβ1 : 1 < β) (hβ2 : β < 2) (hab : a < b)
    (hφ : ContDiffOn ℝ 2 φ (Icc a b)) (hφb : φ b = 0) (hψ : ContDiffOn ℝ 2 ψ (Icc a b)) :
    ∫ x in a..b, φ x • caputoDerivOrder 2 β a ψ x =
      -(riemannLiouvilleIntegralRight (2 - β) b φ a • derivWithin ψ (Icc a b) a) -
        caputoDerivRightOrder 1 (β - 1) b φ a • ψ a +
        ∫ x in a..b, riemannLiouvilleDerivRightOrder 2 β b φ x • ψ x := by
  let ψ₁ : ℝ → E := derivWithin ψ (Icc a b)
  let φ₁ : ℝ → ℝ := derivWithin φ (Icc a b)
  have hψ₁ : ContDiffOn ℝ 1 ψ₁ (Icc a b) := hψ.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have hφ₁ : ContDiffOn ℝ 1 φ₁ (Icc a b) := hφ.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  rw [intervalIntegral.integral_congr (g := fun x ↦ φ x • caputoDerivOrder 1 (β - 1) a ψ₁ x)
      fun x hx ↦ by
        rw [uIcc_of_le hab.le] at hx; congr 1
        rw [caputoDerivOrder_def, caputoDerivOrder_def, Nat.cast_two, Nat.cast_one,
          show (1 : ℝ) - (β - 1) = 2 - β by ring]
        refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
        have ht_oo : t ∈ Ioo a b := ⟨ht.1, ht.2.trans_le hx.2⟩
        rw [eqOn_Ioo_iteratedDeriv_within 2 ψ ht_oo, show (2 : ℕ) = 1 + 1 from rfl,
          iteratedDerivWithin_succ, iteratedDerivWithin_one,
          derivWithin_of_mem_nhds (Icc_mem_nhds ht_oo.1 ht_oo.2), iteratedDeriv_one],
    integral_smul_caputoDerivOrder_one (sub_pos.mpr hβ1) (by linarith) hab
      (hφ.of_le (by norm_num)) hψ₁, show (1 : ℝ) - (β - 1) = 2 - β by ring]
  let G : ℝ → ℝ := fun x ↦ -riemannLiouvilleIntegralRight (2 - β) b φ₁ x
  have hmid : ∫ x in a..b, riemannLiouvilleDerivRightOrder 1 (β - 1) b φ x • ψ₁ x =
      ∫ x in a..b, G x • ψ₁ x := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [riemannLiouvilleDerivRightOrder_eq_caputoDerivRightOrder_add_sum_within (n := 1) le_rfl
        (by norm_num; linarith) (by norm_num; linarith) hx (hφ.of_le (by norm_num)),
      Finset.sum_range_one, iteratedDerivWithin_zero, hφb, smul_zero, add_zero,
      caputoDerivRightOrder_def, Nat.cast_one, pow_one, neg_smul, one_smul,
      show (1 : ℝ) - (β - 1) = 2 - β by ring,
      riemannLiouvilleIntegralRight_congr (g := φ₁) fun t ht ↦ by
        rw [iteratedDeriv_one]
        exact (derivWithin_of_mem_nhds (Icc_mem_nhds (hx.1.trans ht.1) ht.2)).symm]
  have hG_deriv : ∀ x ∈ Ioo (min a b) (max a b),
      HasDerivAt G (-riemannLiouvilleDerivRightOrder 2 β b φ x) x := fun x hx ↦ by
    rw [min_eq_left hab.le, max_eq_right hab.le] at hx
    refine (show HasDerivAt G (- -riemannLiouvilleDerivRightOrder 1 (β - 1) b φ₁ x) x by
      simpa only [G, show (1 : ℝ) - (β - 1) = 2 - β by ring] using
        (hasDerivAt_riemannLiouvilleIntegralRight_one_sub (by linarith : β - 1 < 1)
          hab hφ₁ hx).fun_neg).congr_deriv ?_
    have heq_cap : riemannLiouvilleIntegralRight (2 - β) b (iteratedDeriv 1 φ₁) x =
        riemannLiouvilleIntegralRight (2 - β) b (iteratedDeriv 2 φ) x :=
      riemannLiouvilleIntegralRight_congr fun t ht ↦ by
        have ht_oo : t ∈ Ioo a b := ⟨hx.1.trans ht.1, ht.2⟩
        rw [iteratedDeriv_one, eqOn_Ioo_iteratedDeriv_within 2 φ ht_oo,
          show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
          derivWithin_of_mem_nhds (Icc_mem_nhds ht_oo.1 ht_oo.2)]
    rw [neg_neg, riemannLiouvilleDerivRightOrder_eq_caputoDerivRightOrder_add_sum_within (n := 1)
      le_rfl (by norm_num; linarith) (by norm_num; linarith) hx hφ₁,
      riemannLiouvilleDerivRightOrder_eq_caputoDerivRightOrder_add_sum_within (n := 2) (by omega)
      (by norm_num; linarith) (by norm_num; linarith) hx hφ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Nat.cast_two, iteratedDerivWithin_zero, iteratedDerivWithin_one, hφb,
      zero_add, pow_zero, pow_one, one_mul, neg_one_mul, zero_sub, smul_eq_mul,
      caputoDerivRightOrder_def, show (-1 : ℝ) ^ 2 = 1 by norm_num]
    rw [show (1 : ℝ) - (β - 1) = 2 - β by ring, show (1 : ℝ) + 1 - β = 2 - β by ring,
      show -(β - 1) = 1 - β by ring, heq_cap]; dsimp only [φ₁]; ring
  have hibp2 := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (by rw [uIcc_of_le hab.le]
        exact (continuousOn_riemannLiouvilleIntegralRight (sub_pos.mpr hβ2) hab.le
          hφ₁.continuousOn).neg)
    (by rw [uIcc_of_le hab.le]; exact hψ.continuousOn) hG_deriv
    (fun x hx ↦ hasDerivAt_derivWithin_Icc (by norm_num) hab hψ hx)
    (intervalIntegrable_riemannLiouvilleDerivRightOrder_two hβ1 hβ2 hab.le hφ hφb).neg
    (hψ₁.continuousOn.intervalIntegrable_of_Icc hab.le)
  have hGa : G a = caputoDerivRightOrder 1 (β - 1) b φ a := by
    rw [caputoDerivRightOrder_def, Nat.cast_one, pow_one, neg_smul, one_smul,
      show (1 : ℝ) - (β - 1) = 2 - β by ring,
      riemannLiouvilleIntegralRight_congr (g := φ₁) fun t ht ↦ by
        rw [iteratedDeriv_one]; exact (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm]
  rw [hmid, hibp2, show G b = 0 by simp [G], zero_smul, zero_sub, hGa]
  simp only [neg_smul, intervalIntegral.integral_neg, sub_neg_eq_add]; abel

/-- **Fractional integration by parts for Caputo derivatives of order $1 < \beta < 2$**. -/
theorem integral_smul_caputoDerivOrder_two {β a b : ℝ} {φ : ℝ → ℝ} {ψ : ℝ → E}
    (hβ1 : 1 < β) (hβ2 : β < 2) (hab : a < b) (hφ : ContDiffOn ℝ 2 φ (Icc a b))
    (hφa : ContDiffAt ℝ 1 φ a) (hφb : φ b = 0) (hψ : ContDiffOn ℝ 2 ψ (Icc a b)) :
    ∫ x in a..b, φ x • caputoDerivOrder 2 β a ψ x =
      -(riemannLiouvilleIntegralRight (2 - β) b φ a • derivWithin ψ (Icc a b) a) -
        riemannLiouvilleDerivRightOrder 1 (β - 1) b φ a • ψ a +
        ∫ x in a..b, riemannLiouvilleDerivRightOrder 2 β b φ x • ψ x := by
  obtain ⟨u, hu_open, ha_u, hu⟩ := hφa.contDiffOn' le_rfl (by norm_num)
  rw [insert_eq_of_mem (mem_univ a), univ_inter] at hu
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp (hu_open.mem_nhds ha_u)
  have hfc : ContDiffOn ℝ 1 φ (Icc (a - δ / 2) b) := fun y hy ↦ by
    rcases le_or_gt y a with _ | hay
    · have hym : y ∈ u := hδ_ball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith⟩)
      exact ((hu y hym).contDiffAt (hu_open.mem_nhds hym)).contDiffWithinAt
    · exact ((hφ.of_le (by norm_num)) y ⟨hay.le, hy.2⟩).congr_set (by
        filter_upwards [Ioi_mem_nhds hay] with _ hz
        exact ⟨fun h ↦ ⟨by linarith [h.1], h.2⟩, fun h ↦ ⟨(mem_Ioi.mp hz).le, h.2⟩⟩)
  rw [riemannLiouvilleDerivRightOrder_eq_caputoDerivRightOrder_add_sum_within (a := a - δ / 2)
    (b := b) (n := 1) le_rfl (by norm_num; linarith) (by norm_num; linarith)
    ⟨by linarith, hab⟩ hfc, Finset.sum_range_one, iteratedDerivWithin_zero, hφb, smul_zero,
    add_zero]
  exact integral_smul_caputoDerivOrder_two_within hβ1 hβ2 hab hφ hφb hψ

/-- **Global $C^2$ fractional integration by parts of order $1 < \beta < 2$**. -/
theorem integral_smul_caputoDerivOrder_two_of_contDiff {β a b : ℝ} {φ : ℝ → ℝ} {ψ : ℝ → E}
    (hβ1 : 1 < β) (hβ2 : β < 2) (hab : a < b)
    (hφ : ContDiff ℝ 2 φ) (hφb : φ b = 0) (hψ : ContDiff ℝ 2 ψ) :
    ∫ x in a..b, φ x • caputoDerivOrder 2 β a ψ x =
      -(riemannLiouvilleIntegralRight (2 - β) b φ a • deriv ψ a) -
        riemannLiouvilleDerivRightOrder 1 (β - 1) b φ a • ψ a +
        ∫ x in a..b, riemannLiouvilleDerivRightOrder 2 β b φ x • ψ x := by
  rw [← ((hψ.differentiable (by norm_num) a).hasDerivAt.hasDerivWithinAt).derivWithin
    ((uniqueDiffOn_Icc hab) a ⟨le_rfl, hab.le⟩)]
  exact integral_smul_caputoDerivOrder_two hβ1 hβ2 hab hφ.contDiffOn
    (hφ.contDiffAt.of_le (by norm_num)) hφb hψ.contDiffOn

/-- Real-valued multiplication specialization of
`MeasureTheory.integral_smul_caputoDerivOrder_two`. -/
theorem integral_mul_caputoDerivOrder_two {β a b : ℝ} {φ ψ : ℝ → ℝ}
    (hβ1 : 1 < β) (hβ2 : β < 2) (hab : a < b) (hφ : ContDiffOn ℝ 2 φ (Icc a b))
    (hφa : ContDiffAt ℝ 1 φ a) (hφb : φ b = 0) (hψ : ContDiffOn ℝ 2 ψ (Icc a b)) :
    ∫ x in a..b, φ x * caputoDerivOrder 2 β a ψ x =
      -(riemannLiouvilleIntegralRight (2 - β) b φ a * derivWithin ψ (Icc a b) a) -
        riemannLiouvilleDerivRightOrder 1 (β - 1) b φ a * ψ a +
        ∫ x in a..b, riemannLiouvilleDerivRightOrder 2 β b φ x * ψ x :=
  integral_smul_caputoDerivOrder_two hβ1 hβ2 hab hφ hφa hφb hψ

end FractionalIBP

section Witnesses

/-- Concrete non-vacuity witness for order-$1$ fractional IBP on $[0, 1]$ with $\sigma = 1/2$,
$\varphi \equiv 1$, and $\psi = \mathrm{id}$. -/
theorem integral_mul_caputoDerivOrder_one_witness :
    (∫ x in (0 : ℝ)..1, (1 : ℝ) * caputoDerivOrder 1 (1 / 2) 0 id x) =
      4 / (3 * Real.Gamma (1 / 2)) ∧
    riemannLiouvilleIntegralRight (1 - 1 / 2) 1 (fun _ : ℝ ↦ (1 : ℝ)) 0 =
      2 / Real.Gamma (1 / 2) ∧
    (∫ x in (0 : ℝ)..1, riemannLiouvilleDerivRightOrder 1 (1 / 2) 1 (fun _ : ℝ ↦ (1 : ℝ)) x *
        id x) = 4 / (3 * Real.Gamma (1 / 2)) ∧
    (∫ x in (0 : ℝ)..1, (1 : ℝ) * caputoDerivOrder 1 (1 / 2) 0 id x) ≠ 0 := by
  have hG : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hlhs : (∫ x in (0 : ℝ)..1, (1 : ℝ) * caputoDerivOrder 1 (1 / 2) 0 id x) =
      4 / (3 * Real.Gamma (1 / 2)) := by
    rw [intervalIntegral.integral_congr (g := fun x ↦ (Real.Gamma (3 / 2))⁻¹ * x ^ (1 / 2 : ℝ))
        fun x hx ↦ by
          rw [uIcc_of_le zero_le_one] at hx
          rw [one_mul, caputoDerivOrder_one_id (by norm_num) hx.1]
          norm_num [div_eq_inv_mul, mul_comm],
      intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < 1 / 2)), Real.zero_rpow (by norm_num),
      Real.one_rpow, sub_zero, show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num)]; field_simp [hG]; norm_num
  have hbd : riemannLiouvilleIntegralRight (1 - 1 / 2) 1 (fun _ : ℝ ↦ (1 : ℝ)) 0 =
      2 / Real.Gamma (1 / 2) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      riemannLiouvilleIntegralRight_eq_left_comp_sub (1 / 2) 0 1 (fun _ : ℝ ↦ (1 : ℝ)) 0,
      riemannLiouvilleIntegral_const (by norm_num) (by norm_num), smul_eq_mul, mul_one,
      show (0 : ℝ) + 1 - 0 - 0 = 1 by norm_num, Real.one_rpow, one_div,
      show (1 / 2 : ℝ) + 1 = 1 / 2 + 1 by rfl, Real.Gamma_add_one (by norm_num)]; field_simp
  have hrhs : (∫ x in (0 : ℝ)..1, riemannLiouvilleDerivRightOrder 1 (1 / 2) 1
      (fun _ : ℝ ↦ (1 : ℝ)) x * id x) = 4 / (3 * Real.Gamma (1 / 2)) := by
    have hibp := integral_mul_caputoDerivOrder_one (σ := 1 / 2) (a := 0) (b := 1)
      (φ := fun _ ↦ 1) (ψ := id) (by norm_num) (by norm_num) zero_lt_one
      contDiffOn_const contDiff_id.contDiffOn
    simp only [id_eq, mul_zero, neg_zero, zero_add] at hibp; exact hibp.symm.trans hlhs
  exact ⟨hlhs, hbd, hrhs, by rw [hlhs]; positivity⟩

end Witnesses

end MeasureTheory
