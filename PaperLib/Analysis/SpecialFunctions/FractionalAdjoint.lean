module

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fractional Integration by Parts and Caputo–Riemann–Liouville Adjoint Identities

Establishes right-sided Riemann–Liouville Euler Beta power rules, continuity on compact intervals,
fractional integration by parts (adjoint duality between left- and right-sided Riemann–Liouville
fractional integrals on compact intervals), and second-order Caputo–Riemann–Liouville integration
by parts on real intervals:

- right-sided Euler Beta power evaluation
  $(I_{b^-}^\alpha (t \mapsto (b - t)^\beta))(x) =
  \frac{\Gamma(\beta + 1)}{\Gamma(\alpha + \beta + 1)} (b - x)^{\alpha + \beta}$, constant rule,
  and continuity on $[a, b]$;
- Fubini fractional integration by parts
  $\int_a^b (I_{a^+}^\alpha f)(t)\,g(t)\,\mathrm{d}t =
  \int_a^b f(t)\,(I_{b^-}^\alpha g)(t)\,\mathrm{d}t$ under general joint Fubini integrability as
  well as $L^\infty$ and continuity hypotheses;
- second-order Caputo–Riemann–Liouville integration by parts on $[a, b]$ for $u$ of class $C^2$
  near $[a, b]$ with $u(a) = u'(a) = 0$ against a terminal Riemann–Liouville profile $w$ whose
  fractional integral $I_{b^-}^{2 - \alpha} w$ agrees on $(a, b)$ with a $C^2$ function $\phi$,
  together with a concrete power-function witness on $[0, 1]$.

## Main declarations

- `MeasureTheory.riemannLiouvilleIntegralRight_sub_rpow`,
  `MeasureTheory.riemannLiouvilleIntegralRight_const`,
  `MeasureTheory.continuousOn_riemannLiouvilleIntegralRight`: right-sided Euler Beta power rule,
  constant evaluation, and continuity on $[a, b]$.
- `MeasureTheory.integral_riemannLiouvilleIntegral_mul_eq_of_integrableOn`,
  `MeasureTheory.riemannLiouville_fubini_integrableOn_of_memLp_left`,
  `MeasureTheory.riemannLiouville_fubini_integrableOn_of_memLp_right`,
 - `MeasureTheory.integral_riemannLiouvilleIntegral_mul_of_memLp_left`,
  `MeasureTheory.integral_riemannLiouvilleIntegral_mul_of_memLp_right`,
  `MeasureTheory.intervalIntegral_riemannLiouvilleIntegral_mul_of_continuousOn`: fractional
  integration by parts between left- and right-sided Riemann–Liouville integrals.
- `MeasureTheory.integral_caputoDerivOrder_two_mul_eq`,
  `MeasureTheory.fractionalIBP_rpow_witness`: second-order Caputo–Riemann–Liouville integration
  by parts on $[a, b]$ and explicit power-profile witness on $[0, 1]$.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace MeasureTheory

/-! ### Right-Sided Power Rules and Continuity -/

section RightPowerAndContinuity

/-- Euler Beta power rule for the right-sided Riemann–Liouville fractional integral:
for $\alpha > 0$, $\beta > -1$, and $x < b$,
$(I_{b^-}^\alpha (t \mapsto (b - t)^\beta))(x) =
\frac{\Gamma(\beta + 1)}{\Gamma(\alpha + \beta + 1)} (b - x)^{\alpha + \beta}$. -/
theorem riemannLiouvilleIntegralRight_sub_rpow {α β b x : ℝ}
    (hα : 0 < α) (hβ : -1 < β) (hxb : x < b) :
    riemannLiouvilleIntegralRight α b (fun t ↦ (b - t) ^ β) x =
      Real.Gamma (β + 1) / Real.Gamma (α + β + 1) * (b - x) ^ (α + β) := by
  rw [riemannLiouvilleIntegralRight_eq_left_comp_sub α 0 b (fun t ↦ (b - t) ^ β) x]
  simp only [zero_add]
  have hfn : (fun s ↦ (b - (b - s)) ^ β) = fun s ↦ (s - 0) ^ β := by
    ext s; simp
  rw [hfn, riemannLiouvilleIntegral_sub_rpow hα hβ (sub_pos.mpr hxb), sub_zero]

/-- On a real Banach space $E$, for $\alpha > 0$, $x \le b$, and $c \in E$,
$(I_{b^-}^\alpha (t \mapsto c))(x) = \frac{(b - x)^\alpha}{\Gamma(\alpha + 1)} c$. -/
theorem riemannLiouvilleIntegralRight_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {α b x : ℝ} (hα : 0 < α) (hxb : x ≤ b) (c : E) :
    riemannLiouvilleIntegralRight α b (fun _ ↦ c) x = ((b - x) ^ α / Real.Gamma (α + 1)) • c := by
  rw [riemannLiouvilleIntegralRight_eq_left_comp_sub α 0 b (fun _ ↦ c) x,
    riemannLiouvilleIntegral_const hα (by linarith) c]
  simp

/-- For $\alpha > 0$, $a \le b$, and $f : \mathbb{R} \to E$ continuous on $[a, b]$, the right-sided
fractional integral $x \mapsto (I_{b^-}^\alpha f)(x)$ is continuous on $[a, b]$. -/
theorem continuousOn_riemannLiouvilleIntegralRight {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α a b : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (riemannLiouvilleIntegralRight α b f) (Icc a b) := by
  have hmaps : MapsTo (fun x ↦ a + b - x) (Icc a b) (Icc a b) := fun x hx ↦
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hf_refl : ContinuousOn (fun s ↦ f (a + b - s)) (Icc a b) :=
    hf.comp (continuousOn_const.sub continuousOn_id) hmaps
  have hleft : ContinuousOn
      (fun x ↦ riemannLiouvilleIntegral α a (fun s ↦ f (a + b - s)) (a + b - x)) (Icc a b) :=
    (continuousOn_riemannLiouvilleIntegral hα hab hf_refl).comp
      (continuousOn_const.sub continuousOn_id) hmaps
  exact hleft.congr fun x _ ↦ riemannLiouvilleIntegralRight_eq_left_comp_sub α a b f x

end RightPowerAndContinuity

/-! ### Fractional Integration by Parts (Adjoint Duality on `(a, b)`) -/

section FractionalAdjoint

private def triSet (a b : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p ∈ Ioo a b ×ˢ Ioo a b ∧ p.2 < p.1}

private lemma measurableSet_triSet (a b : ℝ) : MeasurableSet (triSet a b) :=
  (measurableSet_Ioo.prod measurableSet_Ioo).inter (measurableSet_lt measurable_snd measurable_fst)

private noncomputable def rlFubiniKernel (α : ℝ) (f g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ((p.1 - p.2) ^ (α - 1) / Real.Gamma α) * f p.2 * g p.1

/-- **Fractional integration by parts under joint Fubini integrability**: for $\alpha > 0$ and
$a < b$, if the product kernel $((t - s)^{\alpha - 1}/\Gamma(\alpha)) f(s) g(t)$ is integrable on
$\{(t, s) \in (a, b)^2 \mid s < t\}$, then
$\int_{(a, b)} (I_{a^+}^\alpha f)(t)\,g(t)\,\mathrm{d}t =
\int_{(a, b)} f(s)\,(I_{b^-}^\alpha g)(s)\,\mathrm{d}s$. -/
theorem integral_riemannLiouvilleIntegral_mul_eq_of_integrableOn {α a b : ℝ} {f g : ℝ → ℝ}
    (hint : IntegrableOn
      (fun p : ℝ × ℝ ↦ ((p.1 - p.2) ^ (α - 1) / Real.Gamma α) * f p.2 * g p.1)
      {p : ℝ × ℝ | p ∈ Ioo a b ×ˢ Ioo a b ∧ p.2 < p.1}) :
    ∫ t in Ioo a b, riemannLiouvilleIntegral α a f t * g t =
      ∫ s in Ioo a b, f s * riemannLiouvilleIntegralRight α b g s := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let T : Set (ℝ × ℝ) := triSet a b
  let K : ℝ × ℝ → ℝ := T.indicator (rlFubiniKernel α f g)
  have hK_vol : Integrable K volume := hint.integrable_indicator (measurableSet_triSet a b)
  have hK_prod : Integrable K (μ.prod μ) := by
    rw [Measure.prod_restrict]
    exact hK_vol.integrableOn
  have hswap := integral_integral_swap (f := fun t s ↦ K (t, s)) hK_prod
  have hlhs : (∫ t, ∫ s, K (t, s) ∂μ ∂μ) =
      ∫ t in Ioo a b, riemannLiouvilleIntegral α a f t * g t := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hslice : (fun s ↦ K (t, s)) =
        (Ioo a t).indicator (fun s ↦ rlFubiniKernel α f g (t, s)) := by
      ext s
      by_cases hs : s ∈ Ioo a t
      · have hp : (t, s) ∈ T := ⟨⟨ht, ⟨hs.1, hs.2.trans ht.2⟩⟩, hs.2⟩
        simp [K, indicator_of_mem hp, indicator_of_mem hs]
      · have hp : (t, s) ∉ T := fun h ↦ hs ⟨h.1.2.1, h.2⟩
        simp [K, indicator_of_notMem hp, indicator_of_notMem hs]
    rw [hslice, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo le_rfl ht.2.le),
      riemannLiouvilleIntegral_def, ← integral_mul_const (g t)]
    refine setIntegral_congr_fun (measurableSet_Ioo : MeasurableSet (Ioo a t)) fun s _ ↦ ?_
    simp [rlFubiniKernel, smul_eq_mul]
  have hrhs : (∫ s, ∫ t, K (t, s) ∂μ ∂μ) =
      ∫ s in Ioo a b, f s * riemannLiouvilleIntegralRight α b g s := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hslice : (fun t ↦ K (t, s)) =
        (Ioo s b).indicator (fun t ↦ rlFubiniKernel α f g (t, s)) := by
      ext t
      by_cases ht : t ∈ Ioo s b
      · have hp : (t, s) ∈ T := ⟨⟨⟨hs.1.trans ht.1, ht.2⟩, hs⟩, ht.1⟩
        simp [K, indicator_of_mem hp, indicator_of_mem ht]
      · have hp : (t, s) ∉ T := fun h ↦ ht ⟨h.2, h.1.1.2⟩
        simp [K, indicator_of_notMem hp, indicator_of_notMem ht]
    rw [hslice, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo hs.1.le le_rfl),
      riemannLiouvilleIntegralRight_def, ← integral_const_mul (f s)]
    refine setIntegral_congr_fun (measurableSet_Ioo : MeasurableSet (Ioo s b)) fun t _ ↦ ?_
    simp [rlFubiniKernel, smul_eq_mul]
    ring
  rw [← hlhs, ← hrhs, hswap]

private lemma integrableOn_sub_rpow_Ioo_fibp {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    IntegrableOn (fun t : ℝ ↦ (x - t) ^ (α - 1)) (Ioo a x) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (x - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ (α - 1)) volume a x := by
    simpa [sub_self] using (h0.comp_sub_left x).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp h1

private lemma integral_sub_rpow_Ioo_fibp {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    (∫ t in Ioo a x, (x - t) ^ (α - 1)) = (x - a) ^ α / α := by
  rcases eq_or_lt_of_le hax with rfl | hlt
  · simp [Real.zero_rpow hα.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (α - 1)) x, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel,
      Real.zero_rpow hα.ne', sub_zero]

/-- Joint Fubini integrability on $\{(t, s) \in (a, b)^2 \mid s < t\}$ when $f \in L^\infty(a, b)$
and $g \in L^1(a, b)$ for $\alpha > 0$. -/
theorem riemannLiouville_fubini_integrableOn_of_memLp_left {α a b : ℝ} {f g : ℝ → ℝ}
    (hα : 0 < α)
    (hf : MemLp f ⊤ (volume.restrict (Ioo a b)))
    (hg : IntegrableOn g (Ioo a b)) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ ((p.1 - p.2) ^ (α - 1) / Real.Gamma α) * f p.2 * g p.1)
      {p : ℝ × ℝ | p ∈ Ioo a b ×ˢ Ioo a b ∧ p.2 < p.1} := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let T : Set (ℝ × ℝ) := triSet a b
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  set M : ℝ := (eLpNormEssSup f μ).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hf_top : eLpNormEssSup f μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top]
    · exact hf.eLpNorm_ne_top
    · exact hf.aestronglyMeasurable
  have hf_ae : ∀ᵐ s ∂μ, ‖f s‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with s hs
    exact ENNReal.toReal_mono hf_top hs
  let dom : ℝ × ℝ → ℝ := fun p ↦
    T.indicator (fun p ↦ (M / Real.Gamma α) * ((p.1 - p.2) ^ (α - 1) * ‖g p.1‖)) p
  have hdom_meas : AEStronglyMeasurable dom (μ.prod μ) := by
    refine AEStronglyMeasurable.indicator ?_ (measurableSet_triSet a b)
    have hsub : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
    have hrpow : Measurable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (α - 1)) :=
      hsub.pow_const (α - 1)
    have hconst : Measurable (fun _ : ℝ × ℝ ↦ M / Real.Gamma α) := measurable_const
    have hg_fst : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ‖g p.1‖) (μ.prod μ) :=
      hg.aestronglyMeasurable.norm.comp_fst
    exact ((hconst.mul hrpow).aestronglyMeasurable.mul hg_fst).congr
      (Eventually.of_forall fun p ↦ by dsimp only [Pi.mul_apply]; ring)
  have hdom_slice : ∀ᵐ t ∂μ, Integrable (fun s ↦ dom (t, s)) μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hslice : (fun s ↦ dom (t, s)) =
        (Ioo a t).indicator (fun s ↦ (M / Real.Gamma α) * ((t - s) ^ (α - 1) * ‖g t‖)) := by
      ext s
      by_cases hs : s ∈ Ioo a t
      · simp [dom, indicator_of_mem (show (t, s) ∈ T from ⟨⟨ht, ⟨hs.1, hs.2.trans ht.2⟩⟩, hs.2⟩),
          indicator_of_mem hs]
      · simp [dom, indicator_of_notMem (show (t, s) ∉ T from fun h ↦ hs ⟨h.1.2.1, h.2⟩),
          indicator_of_notMem hs]
    rw [hslice, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo le_rfl ht.2.le)]
    exact ((integrableOn_sub_rpow_Ioo_fibp hα ht.1.le).mul_const ‖g t‖).const_mul (M / Real.Gamma α)
  have hdom_norm_int : Integrable (fun t ↦ ∫ s, ‖dom (t, s)‖ ∂μ) μ := by
    have hbound_int : Integrable
        (fun t ↦ (M / Real.Gamma α) * ((b - a) ^ α / α) * ‖g t‖) μ :=
      hg.norm.const_mul _
    refine hbound_int.mono' ?_ ?_
    · exact (((measurable_const (a := M / Real.Gamma α)).mul
          ((measurable_id.sub_const a).pow_const α |>.div_const α)).aestronglyMeasurable.mul
          hg.aestronglyMeasurable.norm).congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hslice : (fun s ↦ ‖dom (t, s)‖) =
            (Ioo a t).indicator (fun s ↦ (M / Real.Gamma α) * ((t - s) ^ (α - 1) * ‖g t‖)) := by
          ext s
          by_cases hs : s ∈ Ioo a t
          · have hnn : 0 ≤ dom (t, s) := by
              simp only [dom, indicator_of_mem (show (t, s) ∈ T from
                ⟨⟨ht, ⟨hs.1, hs.2.trans ht.2⟩⟩, hs.2⟩)]
              exact mul_nonneg (div_nonneg hM_nn hG.le)
                (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (norm_nonneg _))
            rw [Real.norm_eq_abs, abs_of_nonneg hnn]
            simp [dom,
              indicator_of_mem (show (t, s) ∈ T from ⟨⟨ht, ⟨hs.1, hs.2.trans ht.2⟩⟩, hs.2⟩),
              indicator_of_mem hs]
          · simp [dom, indicator_of_notMem (show (t, s) ∉ T from fun h ↦ hs ⟨h.1.2.1, h.2⟩),
              indicator_of_notMem hs]
        rw [hslice, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo le_rfl ht.2.le),
          integral_const_mul, integral_mul_const, integral_sub_rpow_Ioo_fibp hα ht.1.le]
        dsimp only [Pi.mul_apply, id_eq]
        ring)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hslice : (fun s ↦ ‖dom (t, s)‖) =
          (Ioo a t).indicator (fun s ↦ (M / Real.Gamma α) * ((t - s) ^ (α - 1) * ‖g t‖)) := by
        ext s
        by_cases hs : s ∈ Ioo a t
        · have hnn : 0 ≤ dom (t, s) := by
            simp only [dom, indicator_of_mem (show (t, s) ∈ T from
              ⟨⟨ht, ⟨hs.1, hs.2.trans ht.2⟩⟩, hs.2⟩)]
            exact mul_nonneg (div_nonneg hM_nn hG.le)
              (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (norm_nonneg _))
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          simp [dom, indicator_of_mem (show (t, s) ∈ T from ⟨⟨ht, ⟨hs.1, hs.2.trans ht.2⟩⟩, hs.2⟩),
            indicator_of_mem hs]
        · simp [dom, indicator_of_notMem (show (t, s) ∉ T from fun h ↦ hs ⟨h.1.2.1, h.2⟩),
            indicator_of_notMem hs]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        hslice, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo le_rfl ht.2.le),
        integral_const_mul, integral_mul_const, integral_sub_rpow_Ioo_fibp hα ht.1.le]
      have hta : 0 ≤ t - a := sub_nonneg.mpr ht.1.le
      have hpow_le : (t - a) ^ α / α ≤ (b - a) ^ α / α := by
        gcongr
        exact ht.2.le
      calc (M / Real.Gamma α) * (((t - a) ^ α / α) * ‖g t‖)
          ≤ (M / Real.Gamma α) * (((b - a) ^ α / α) * ‖g t‖) := by gcongr
        _ = (M / Real.Gamma α) * ((b - a) ^ α / α) * ‖g t‖ := by ring
  have hdom_prod : Integrable dom (μ.prod μ) :=
    (integrable_prod_iff hdom_meas).mpr ⟨hdom_slice, hdom_norm_int⟩
  have hK_meas : AEStronglyMeasurable (T.indicator (rlFubiniKernel α f g)) (μ.prod μ) := by
    refine AEStronglyMeasurable.indicator ?_ (measurableSet_triSet a b)
    have hsub : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
    have hrpow : Measurable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (α - 1) / Real.Gamma α) :=
      (hsub.pow_const (α - 1)).div_const _
    exact (hrpow.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd).mul
      hg.aestronglyMeasurable.comp_fst
  have hK_prod : Integrable (T.indicator (rlFubiniKernel α f g)) (μ.prod μ) := by
    refine hdom_prod.mono' hK_meas ?_
    have hf_snd : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), ‖f p.2‖ ≤ M :=
      Measure.quasiMeasurePreserving_snd.ae hf_ae
    filter_upwards [hf_snd] with p hp
    by_cases hpT : p ∈ T
    · have hts : 0 < p.1 - p.2 := sub_pos.mpr hpT.2
      simp only [dom, indicator_of_mem hpT, rlFubiniKernel, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hts _), abs_of_pos hG]
      rw [Real.norm_eq_abs] at hp
      calc (p.1 - p.2) ^ (α - 1) / Real.Gamma α * |f p.2| * |g p.1|
          ≤ (p.1 - p.2) ^ (α - 1) / Real.Gamma α * M * |g p.1| := by gcongr
        _ = (M / Real.Gamma α) * ((p.1 - p.2) ^ (α - 1) * |g p.1|) := by ring
    · simp [dom, indicator_of_notMem hpT]
  have hvol_T : (volume : Measure (ℝ × ℝ)).restrict T = (μ.prod μ).restrict T := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict,
      Measure.restrict_restrict_of_subset (fun p (hp : p ∈ T) ↦ hp.1)]
  have hK_on : IntegrableOn (T.indicator (rlFubiniKernel α f g)) T volume := by
    rw [IntegrableOn, hvol_T]
    exact hK_prod.integrableOn
  exact hK_on.congr_fun (fun p hp ↦ indicator_of_mem hp _) (measurableSet_triSet a b)

/-- Joint Fubini integrability on $\{(t, s) \in (a, b)^2 \mid s < t\}$ when $f \in L^1(a, b)$
and $g \in L^\infty(a, b)$ for $\alpha > 0$. -/
theorem riemannLiouville_fubini_integrableOn_of_memLp_right {α a b : ℝ} {f g : ℝ → ℝ}
    (hα : 0 < α)
    (hf : IntegrableOn f (Ioo a b))
    (hg : MemLp g ⊤ (volume.restrict (Ioo a b))) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ ((p.1 - p.2) ^ (α - 1) / Real.Gamma α) * f p.2 * g p.1)
      {p : ℝ × ℝ | p ∈ Ioo a b ×ˢ Ioo a b ∧ p.2 < p.1} := by
  let swap : ℝ × ℝ → ℝ × ℝ := fun p ↦ (a + b - p.2, a + b - p.1)
  have hsub_mp : MeasurePreserving (fun x : ℝ ↦ a + b - x) volume volume :=
    Measure.measurePreserving_sub_left volume (a + b)
  have hmp : MeasurePreserving swap volume volume :=
    (hsub_mp.prod hsub_mp).comp Measure.measurePreserving_swap
  have hmaps : MapsTo swap (triSet a b) (triSet a b) := by
    rintro ⟨t, s⟩ ⟨⟨ht, hs⟩, hst⟩
    exact ⟨⟨⟨by linarith [hs.2], by linarith [hs.1]⟩,
      ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩, by linarith⟩
  have hinv : Function.Involutive swap := fun ⟨t, s⟩ ↦ by simp [swap]
  have hpre : swap ⁻¹' triSet a b = triSet a b := by
    ext p
    constructor
    · intro hp; rw [← hinv p]; exact hmaps hp
    · exact fun hp ↦ hmaps hp
  let f' : ℝ → ℝ := fun s ↦ g (a + b - s)
  let g' : ℝ → ℝ := fun t ↦ f (a + b - t)
  have hrefl_mp : MeasurePreserving (fun x ↦ a + b - x)
      (volume.restrict (Ioo a b)) (volume.restrict (Ioo a b)) := by
    have hpre1 : (fun x ↦ a + b - x) ⁻¹' Ioo a b = Ioo a b := by
      ext x; constructor <;> intro hx <;> exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hmp1 := hsub_mp.restrict_preimage (s := Ioo a b) measurableSet_Ioo
    rwa [hpre1] at hmp1
  have hf'_mem : MemLp f' ⊤ (volume.restrict (Ioo a b)) := hg.comp_measurePreserving hrefl_mp
  have hg'_int : IntegrableOn g' (Ioo a b) :=
    (hrefl_mp.integrable_comp_emb (Homeomorph.subLeft (a + b)).measurableEmbedding).mpr hf
  have hleft : IntegrableOn (rlFubiniKernel α f' g') (triSet a b) volume :=
    riemannLiouville_fubini_integrableOn_of_memLp_left hα hf'_mem hg'_int
  rw [← hpre] at hleft
  have hleft' : IntegrableOn (rlFubiniKernel α f g ∘ swap) (swap ⁻¹' triSet a b) volume := by
    refine hleft.congr_fun (fun p _ ↦ ?_) ((measurableSet_triSet a b).preimage hmp.measurable)
    simp only [Function.comp_def, swap, rlFubiniKernel, f', g']
    rw [show a + b - p.2 - (a + b - p.1) = p.1 - p.2 by ring]
    ring
  exact (hmp.integrableOn_comp_preimage (Homeomorph.prodComm ℝ ℝ |>.trans
    ((Homeomorph.subLeft (a + b)).prodCongr (Homeomorph.subLeft (a + b)))).measurableEmbedding
    (s := triSet a b)).mp hleft'

/-- **Fractional integration by parts on $[a, b]$ ($f \in L^\infty$, $g \in L^1$)**:
for $\alpha > 0$ and $a < b$,
$\int_a^b (I_{a^+}^\alpha f)(t)\,g(t)\,\mathrm{d}t =
\int_a^b f(t)\,(I_{b^-}^\alpha g)(t)\,\mathrm{d}t$. -/
theorem integral_riemannLiouvilleIntegral_mul_of_memLp_left {α a b : ℝ} {f g : ℝ → ℝ}
    (hα : 0 < α) (hab : a < b)
    (hf : MemLp f ⊤ (volume.restrict (Ioo a b)))
    (hg : IntegrableOn g (Ioo a b)) :
    ∫ t in a..b, riemannLiouvilleIntegral α a f t * g t =
      ∫ t in a..b, f t * riemannLiouvilleIntegralRight α b g t := by
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_riemannLiouvilleIntegral_mul_eq_of_integrableOn
    (riemannLiouville_fubini_integrableOn_of_memLp_left hα hf hg)

/-- **Fractional integration by parts on $[a, b]$ ($f \in L^1$, $g \in L^\infty$)**:
for $\alpha > 0$ and $a < b$,
$\int_a^b (I_{a^+}^\alpha f)(t)\,g(t)\,\mathrm{d}t =
\int_a^b f(t)\,(I_{b^-}^\alpha g)(t)\,\mathrm{d}t$. -/
theorem integral_riemannLiouvilleIntegral_mul_of_memLp_right {α a b : ℝ} {f g : ℝ → ℝ}
    (hα : 0 < α) (hab : a < b)
    (hf : IntegrableOn f (Ioo a b))
    (hg : MemLp g ⊤ (volume.restrict (Ioo a b))) :
    ∫ t in a..b, riemannLiouvilleIntegral α a f t * g t =
      ∫ t in a..b, f t * riemannLiouvilleIntegralRight α b g t := by
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_riemannLiouvilleIntegral_mul_eq_of_integrableOn
    (riemannLiouville_fubini_integrableOn_of_memLp_right hα hf hg)

/-- **Fractional integration by parts on $[a, b]$ for continuous functions**:
for $\alpha > 0$, $a < b$, and $f, g : \mathbb{R} \to \mathbb{R}$ continuous on $[a, b]$,
$\int_a^b (I_{a^+}^\alpha f)(t)\,g(t)\,\mathrm{d}t =
\int_a^b f(t)\,(I_{b^-}^\alpha g)(t)\,\mathrm{d}t$. -/
theorem intervalIntegral_riemannLiouvilleIntegral_mul_of_continuousOn {α a b : ℝ} {f g : ℝ → ℝ}
    (hα : 0 < α) (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    ∫ t in a..b, riemannLiouvilleIntegral α a f t * g t =
      ∫ t in a..b, f t * riemannLiouvilleIntegralRight α b g t := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hf_mem : MemLp f ⊤ (volume.restrict (Ioo a b)) := by
    refine memLp_top_of_bound ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hM t (Ioo_subset_Icc_self ht)
  have hg_int : IntegrableOn g (Ioo a b) :=
    (hg.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  exact integral_riemannLiouvilleIntegral_mul_of_memLp_left hα hab hf_mem hg_int

end FractionalAdjoint

/-! ### Second-Order Caputo–Riemann–Liouville Integration by Parts and Power Witness -/

section CaputoSecondOrderIBP

private lemma contDiffAt_deriv_of_two {u : ℝ → ℝ} {t : ℝ} (hu : ContDiffAt ℝ 2 u t) :
    ContDiffAt ℝ 1 (deriv u) t :=
  (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

private lemma contDiffAt_iteratedDeriv_two {u : ℝ → ℝ} {t : ℝ} (hu : ContDiffAt ℝ 2 u t) :
    ContDiffAt ℝ 0 (iteratedDeriv 2 u) t := by
  have heq : iteratedDeriv 2 u = deriv (deriv u) := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [heq]
  exact ((contDiffAt_deriv_of_two hu).fderiv_right (m := 0) le_rfl).clm_apply contDiffAt_const

/-- **Second-order Caputo–Riemann–Liouville integration by parts on $[a, b]$**:
for $\alpha < 2$, $a < b$, $u$ of class $C^2$ at every point of $[a, b]$ with
$u(a) = u'(a) = 0$, $w \in L^1(a, b)$, and $\phi$ of class $C^2$ at every point of $[a, b]$
agreeing with $I_{b^-}^{2 - \alpha} w$ on $(a, b)$,
$$\int_a^b ({}^C D_{a^+}^{2, \alpha} u)(t)\,w(t)\,\mathrm{d}t =
u'(b)\,\phi(b) - u(b)\,\phi'(b) + \int_a^b u(t)\,\phi''(t)\,\mathrm{d}t.$$ -/
theorem integral_caputoDerivOrder_two_mul_eq {α a b : ℝ} {u w φ : ℝ → ℝ}
    (hα2 : α < 2) (hab : a < b)
    (hu : ∀ t ∈ Icc a b, ContDiffAt ℝ 2 u t) (hu0 : u a = 0) (hu'0 : deriv u a = 0)
    (hw_int : IntegrableOn w (Ioo a b))
    (hφ : ∀ t ∈ Icc a b, ContDiffAt ℝ 2 φ t)
    (hφ_eq : EqOn (riemannLiouvilleIntegralRight (2 - α) b w) φ (Ioo a b)) :
    ∫ t in a..b, caputoDerivOrder 2 α a u t * w t =
      deriv u b * φ b - u b * deriv φ b + ∫ t in a..b, u t * iteratedDeriv 2 φ t := by
  have hu2_cont : ContinuousOn (iteratedDeriv 2 u) (Icc a b) := fun t ht ↦
    (contDiffAt_iteratedDeriv_two (hu t ht)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu2_cont
  have hu2_mem : MemLp (iteratedDeriv 2 u) ⊤ (volume.restrict (Ioo a b)) := by
    refine memLp_top_of_bound ((hu2_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hM t (Ioo_subset_Icc_self ht)
  have hstep1 : ∫ t in a..b, caputoDerivOrder 2 α a u t * w t =
      ∫ t in a..b, iteratedDeriv 2 u t * riemannLiouvilleIntegralRight (2 - α) b w t := by
    simp_rw [caputoDerivOrder_def]
    have h2 : ((2 : ℕ) : ℝ) - α = 2 - α := by norm_num
    rw [h2]
    exact integral_riemannLiouvilleIntegral_mul_of_memLp_left (by linarith) hab hu2_mem hw_int
  have hstep2 : ∫ t in a..b, iteratedDeriv 2 u t * riemannLiouvilleIntegralRight (2 - α) b w t =
      ∫ t in a..b, iteratedDeriv 2 u t * φ t := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [hφ_eq ht]
  have hu_cd : ContDiffOn ℝ 2 u (Icc a b) := fun t ht ↦ (hu t ht).contDiffWithinAt
  have hφ_cd : ContDiffOn ℝ 2 φ (Icc a b) := fun t ht ↦ (hφ t ht).contDiffWithinAt
  have hφ2_cont : ContinuousOn (iteratedDeriv 2 φ) (Icc a b) := fun t ht ↦
    (contDiffAt_iteratedDeriv_two (hφ t ht)).continuousAt.continuousWithinAt
  have hu_deriv : ∀ t ∈ uIcc a b, HasDerivAt u (deriv u t) t := by
    rw [uIcc_of_le hab.le]
    exact fun t ht ↦ ((hu t ht).differentiableAt (by norm_num)).hasDerivAt
  have hu'_deriv : ∀ t ∈ uIcc a b, HasDerivAt (deriv u) (iteratedDeriv 2 u t) t := by
    rw [uIcc_of_le hab.le]
    intro t ht
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((contDiffAt_deriv_of_two (hu t ht)).differentiableAt (by norm_num)).hasDerivAt
  have hφ_deriv : ∀ t ∈ uIcc a b, HasDerivAt φ (deriv φ t) t := by
    rw [uIcc_of_le hab.le]
    exact fun t ht ↦ ((hφ t ht).differentiableAt (by norm_num)).hasDerivAt
  have hφ'_deriv : ∀ t ∈ uIcc a b, HasDerivAt (deriv φ) (iteratedDeriv 2 φ t) t := by
    rw [uIcc_of_le hab.le]
    intro t ht
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((contDiffAt_deriv_of_two (hφ t ht)).differentiableAt (by norm_num)).hasDerivAt
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu'_deriv hφ_deriv
    (hu2_cont.intervalIntegrable_of_Icc hab.le)
    ((hφ_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)).congr
      (fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with hlt_eq | hlt
        · exact (((hφ t ht).differentiableAt
            (by norm_num)).hasDerivAt.hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc hab t ht)).symm
        · rcases eq_or_lt_of_le ht.2 with hrt_eq | hrt
          · exact (((hφ t ht).differentiableAt
              (by norm_num)).hasDerivAt.hasDerivWithinAt.derivWithin
              (uniqueDiffOn_Icc hab t ht)).symm
          · exact (derivWithin_of_mem_nhds (Icc_mem_nhds hlt hrt)).symm)
      |>.intervalIntegrable_of_Icc hab.le)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hφ'_deriv
    ((hu_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)).congr
      (fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with hlt_eq | hlt
        · exact (((hu t ht).differentiableAt
            (by norm_num)).hasDerivAt.hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc hab t ht)).symm
        · rcases eq_or_lt_of_le ht.2 with hrt_eq | hrt
          · exact (((hu t ht).differentiableAt
              (by norm_num)).hasDerivAt.hasDerivWithinAt.derivWithin
              (uniqueDiffOn_Icc hab t ht)).symm
          · exact (derivWithin_of_mem_nhds (Icc_mem_nhds hlt hrt)).symm)
      |>.intervalIntegrable_of_Icc hab.le)
    (hφ2_cont.intervalIntegrable_of_Icc hab.le)
  rw [hu'0] at hibp1
  rw [hu0] at hibp2
  linarith [hstep1, hstep2, hibp1, hibp2]

/-- Non-vacuity witness on $[0, 1]$: for $\alpha = 3/2$, $u(t) = t^2$, and the singular terminal
profile $w(t) = (1 - t)^{-1/2} / \Gamma(1/2)$ (which satisfies $(I_{1^-}^{1/2} w)(t) = 1$ on
$(0, 1)$), the second-order Caputo–Riemann–Liouville pairing evaluates to $2$. -/
theorem fractionalIBP_rpow_witness :
    ∫ t in (0 : ℝ)..1,
      caputoDerivOrder 2 (3 / 2) 0 (fun s : ℝ ↦ s ^ 2) t *
        ((1 - t) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2)) = 2 := by
  let w : ℝ → ℝ := fun t ↦ (1 - t) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2)
  have hG : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hw_int : IntegrableOn w (Ioo 0 1) := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
      simpa [sub_zero, sub_self] using (h0.comp_sub_left 1).symm
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h1).div_const _
  have hφ_eq :
      EqOn (riemannLiouvilleIntegralRight (2 - (3 / 2 : ℝ)) 1 w) (fun _ ↦ 1) (Ioo 0 1) := by
    intro t ht
    rw [show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num, riemannLiouvilleIntegralRight_def]
    have hpull : (∫ s in Ioo t 1, ((s - t) ^ ((1 : ℝ) / 2 - 1) / Real.Gamma (1 / 2)) * w s) =
        (Real.Gamma (1 / 2))⁻¹ *
          riemannLiouvilleIntegralRight (1 / 2) 1 (fun s ↦ (1 - s) ^ (-(1 / 2 : ℝ))) t := by
      rw [riemannLiouvilleIntegralRight_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      dsimp only [w]
      rw [smul_eq_mul]
      ring
    change (∫ s in Ioo t 1, ((s - t) ^ ((1 : ℝ) / 2 - 1) / Real.Gamma (1 / 2)) * w s) = 1
    rw [hpull, riemannLiouvilleIntegralRight_sub_rpow (by norm_num) (by norm_num) ht.2,
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) + -(1 / 2 : ℝ) + 1 = 1 by norm_num,
      show (1 / 2 : ℝ) + -(1 / 2 : ℝ) = 0 by norm_num,
      Real.Gamma_one, div_one, Real.rpow_zero, mul_one, inv_mul_cancel₀ hG.ne']
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ 2) t := fun t _ ↦
    (contDiff_id.pow 2).contDiffAt
  have hu'0 : deriv (fun s : ℝ ↦ s ^ 2) 0 = 0 := by
    simp
  have hu'1 : deriv (fun s : ℝ ↦ s ^ 2) 1 = 2 := by
    simp
  rw [integral_caputoDerivOrder_two_mul_eq (by norm_num) zero_lt_one
    hu (by norm_num) hu'0 hw_int (fun _ _ ↦ contDiff_const.contDiffAt) hφ_eq, hu'1]
  simp [iteratedDeriv_const]

end CaputoSecondOrderIBP

end MeasureTheory
