module

public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianDifferentialPrivacy.Gaussian
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.InformationTheory.Renyi.Gaussian
import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import TauCeti.MeasureTheory.Function.Monotone

/-!
# Hellinger Representations, Karamata Majorization, and GDP-to-RDP Conversion

This module bridges hypothesis-testing tradeoff functions (`PaperLib.InformationTheory.tradeoff`,
`PaperLib.InformationTheory.IsTradeoffFunction`, `PaperLib.InformationTheory.IsGDP`) with Hellinger
integrals and Rényi divergences (`InformationTheory.hellingerIntegral`,
`InformationTheory.renyiDiv`, `PaperLib.InformationTheory.IsRenyiDP`):

1. **Absolute continuity and Hellinger integral representation**: characterizes $P \ll Q$ for
   probability measures $P, Q$ by strict positivity $T(P, Q)(\alpha) > 0$ on $[0, 1)$, proves
   almost-everywhere positivity of $|T(P, Q)'|$, and establishes the exact quantile-derivative
   representation $H_\lambda(P \Vert Q) = \int_0^1 |T(P, Q)'(x)|^{1 - \lambda}\,dx$ for
   $\lambda > 1$.
2. **Karamata majorization bound**: proves that any tradeoff function $f$ majorized by
   $T(P, Q)$ on $[0, 1]$ and strictly positive on $[0, 1)$ forces $P \ll Q$, $|f'(x)| > 0$ a.e.
   on $(0, 1)$, $H_\lambda(P \Vert Q) \le \int_0^1 |f'(x)|^{1 - \lambda}\,dx$, and
   $D_\lambda(P \Vert Q) \le (\lambda - 1)^{-1} \log \int_0^1 |f'(x)|^{1 - \lambda}\,dx$.
3. **Conversion from $\mu$-GDP to Rényi differential privacy**: evaluates the Gaussian integral
   $\int_0^1 |G_\mu'(x)|^{1 - \lambda}\,dx = \exp(\tfrac{1}{2}\lambda(\lambda - 1)\mu^2)$,
   yielding $D_\lambda(P \Vert Q) \le \frac{1}{2}\mu^2 \lambda$ (and $D_{\mathrm{KL}}(P \Vert Q)
   \le \frac{1}{2}\mu^2$), so every $\mu$-GDP mechanism ($\mu \ge 0$) is
   $(\lambda, \frac{1}{2}\mu^2\lambda)$-RDP for every $\lambda > 1$ and $(1, \frac{1}{2}\mu^2)$-RDP.
4. **Sharpness and boundary witnesses**: verifies exact attainment of the $\frac{1}{2}\mu^2\lambda$
   RDP budget by the scalar Gaussian mechanism on `Fin 2 → Bool` and shows on `Bool` that strict
   positivity of $T(P, Q)(0)$ alone does not imply $P \ll Q$.

## Main declarations

- `PaperLib.InformationTheory.absolutelyContinuous_iff_forall_tradeoff_pos`: $P \ll Q \iff \forall
  \alpha \in [0, 1),\, 0 < T(P, Q)(\alpha)$.
- `PaperLib.InformationTheory.IsTradeoffFunction.sInf_zero_eq_one_iff`,
  `PaperLib.InformationTheory.IsTradeoffFunction.ae_pos_abs_deriv`,
  `PaperLib.InformationTheory.IsTradeoffFunction.setIntegral_neg_rightDeriv_Ioo`: derivative
  positivity and fundamental theorem of calculus for tradeoff functions.
- `PaperLib.InformationTheory.hellingerIntegral_eq_lintegral_deriv_tradeoff`,
  `PaperLib.InformationTheory.renyiDiv_ofReal_eq_lintegral_deriv_tradeoff`: exact derivative-power
  representations of $H_\lambda(P \Vert Q)$ and $D_\lambda(P \Vert Q)$ for $\lambda > 1$.
- `PaperLib.InformationTheory.hellingerIntegral_le_lintegral_deriv_of_le_tradeoff`,
  `PaperLib.InformationTheory.renyiDiv_ofReal_le_of_le_tradeoff`: Karamata majorization upper
  bounds.
- `PaperLib.InformationTheory.lintegral_deriv_gaussianTradeoff_rpow`,
  `PaperLib.InformationTheory.renyiDiv_ofReal_le_of_gaussianTradeoff_le`,
  `PaperLib.InformationTheory.IsGDP.isRenyiDP`, `PaperLib.InformationTheory.IsGDP.isRenyiDP_one`:
  conversion from $\mu$-GDP to Rényi differential privacy.
- `PaperLib.InformationTheory.isRenyiDP_bool_gaussianScalar`,
  `PaperLib.InformationTheory.exists_bool_tradeoff_zero_pos_not_ac`: sharpness and boundary
  witnesses.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

open InformationTheory

namespace PaperLib.InformationTheory

/-! ### Derivative calculus and FTC API for tradeoff functions -/

section TradeoffDerivatives

/-- A canonical tradeoff function satisfies $\inf \{x \in [0, 1] : f(x) = 0\} = 1$ if and only
if $f(x) > 0$ for all $x \in [0, 1)$. -/
theorem IsTradeoffFunction.sInf_zero_eq_one_iff {f : ℝ → ℝ} (hf : IsTradeoffFunction f) :
    sInf {x ∈ Icc (0 : ℝ) 1 | f x = 0} = 1 ↔ ∀ x ∈ Ico (0 : ℝ) 1, 0 < f x := by
  let S : Set ℝ := {x ∈ Icc (0 : ℝ) 1 | f x = 0}
  have h1S : (1 : ℝ) ∈ S := ⟨right_mem_Icc.mpr zero_le_one, hf.apply_one⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.1⟩
  refine ⟨fun hsInf x hx ↦ ?_, fun hpos ↦ ?_⟩
  · have hfx_nonneg : 0 ≤ f x := hf.nonneg (Ico_subset_Icc_self hx)
    refine lt_of_le_of_ne hfx_nonneg fun h0 ↦ ?_
    have hle : sInf S ≤ x := csInf_le hS_bdd ⟨Ico_subset_Icc_self hx, h0.symm⟩
    linarith [hx.2]
  · refine le_antisymm (csInf_le hS_bdd h1S) (le_csInf ⟨1, h1S⟩ fun x hx ↦ ?_)
    rcases eq_or_lt_of_le hx.1.2 with rfl | hx1
    · exact le_rfl
    · exact absurd hx.2 (hpos x ⟨hx.1.1, hx1⟩).ne'

/-- Every canonical tradeoff function has nonpositive derivative on $(0, 1)$ (including the zero
junk value at any nondifferentiable point). -/
lemma IsTradeoffFunction.deriv_nonpos {f : ℝ → ℝ} (hf : IsTradeoffFunction f)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : deriv f x ≤ 0 := by
  by_cases hdiff : DifferentiableAt ℝ f x
  · have hlim : Tendsto (slope f x) (𝓝[>] x) (𝓝 (deriv f x)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).mono_left
        (nhdsWithin_mono _ (fun y hy ↦ (mem_Ioi.mp hy).ne')))
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
    have hyIcc : y ∈ Icc (0 : ℝ) 1 := ⟨(hx.1.trans hy.1).le, hy.2.le⟩
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf.antitoneOn hxIcc hyIcc hy.1.le))
      (sub_pos.mpr hy.1).le
  · rw [deriv_zero_of_not_differentiableAt hdiff]

/-- For every canonical tradeoff function and every $x \in (0, 1)$, $|f'(x)| = -f'(x)$. -/
lemma IsTradeoffFunction.abs_deriv_eq_neg_deriv {f : ℝ → ℝ} (hf : IsTradeoffFunction f)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : |deriv f x| = -deriv f x :=
  abs_of_nonpos (hf.deriv_nonpos hx)

/-- Every canonical tradeoff function is differentiable Lebesgue-almost everywhere on $(0, 1)$. -/
lemma IsTradeoffFunction.ae_differentiableAt {f : ℝ → ℝ} (hf : IsTradeoffFunction f) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), DifferentiableAt ℝ f x := by
  have hmono : MonotoneOn (fun x ↦ -f x) (Ioo (0 : ℝ) 1) :=
    (hf.antitoneOn.mono Ioo_subset_Icc_self).neg
  filter_upwards [hmono.ae_differentiableWithinAt measurableSet_Ioo,
    ae_restrict_mem measurableSet_Ioo] with x hx hmem
  have hneg : DifferentiableAt ℝ (fun t ↦ -f t) x :=
    hx.differentiableAt (isOpen_Ioo.mem_nhds hmem)
  simpa using hneg.neg

/-- For a canonical tradeoff function, the right derivative at $x \in (0, 1)$ is nonpositive. -/
lemma IsTradeoffFunction.rightDeriv_nonpos {f : ℝ → ℝ} (hf : IsTradeoffFunction f)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : derivWithin f (Ioi x) x ≤ 0 := by
  have hx_int : x ∈ interior (Icc (0 : ℝ) 1) := by simpa [interior_Icc] using hx
  have hlim : Tendsto (slope f x) (𝓝[>] x) (𝓝 (derivWithin f (Ioi x) x)) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hf.convexOn.hasDerivWithinAt_rightDeriv_of_mem_interior hx_int)
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf.antitoneOn (Ioo_subset_Icc_self hx)
    ⟨(hx.1.trans hy.1).le, hy.2.le⟩ hy.1.le)) (sub_pos.mpr hy.1).le

/-- On $(0, 1)$, the negated right derivative $x \mapsto -f'_+(x)$ of a canonical tradeoff function
is antitone, nonnegative, and agrees with $-f'(x)$ and $|f'(x)|$ Lebesgue-almost everywhere. -/
lemma IsTradeoffFunction.ae_eq_neg_rightDeriv {f : ℝ → ℝ} (hf : IsTradeoffFunction f) :
    (fun x ↦ -derivWithin f (Ioi x) x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ -deriv f x := by
  filter_upwards [hf.ae_differentiableAt] with x hx
  have hd : derivWithin f (Ioi x) x = deriv f x :=
    hx.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)
  rw [hd]

/-- Fundamental theorem of calculus for the negated right derivative of a canonical tradeoff
function: for every $a \in [0, 1]$, $x \mapsto -f'_+(x)$ is integrable on $(a, 1)$ with integral
$f(a)$. -/
theorem IsTradeoffFunction.integrableOn_and_setIntegral_neg_rightDeriv_Ioo {f : ℝ → ℝ}
    (hf : IsTradeoffFunction f) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun x ↦ -derivWithin f (Ioi x) x) (Ioo a 1) ∧
      ∫ x in Ioo a 1, (-derivWithin f (Ioi x) x) = f a := by
  let g : ℝ → ℝ := fun x ↦ -derivWithin f (Ioi x) x
  have hg_nonneg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ g x := fun x hx ↦
    neg_nonneg.mpr (hf.rightDeriv_nonpos hx)
  rcases eq_or_lt_of_le ha.2 with rfl | ha1
  · refine ⟨by simp, ?_⟩
    simp [hf.apply_one]
  · have hsub_ftc : ∀ c b : ℝ, a < c → c ≤ b → b < 1 →
        IntegrableOn g (Ioo c b) ∧ ∫ x in Ioo c b, g x = f c - f b := by
      intro c b hac hcb hb1
      have hc0 : 0 < c := ha.1.trans_lt hac
      have hcb_sub : Icc c b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hc0.le hb1.le
      have hcont : ContinuousOn (fun x ↦ -f x) (Icc c b) :=
        hf.continuousOn.neg.mono hcb_sub
      have hderiv : ∀ x ∈ Ioo c b, HasDerivWithinAt (fun t ↦ -f t) (g x) (Ioi x) x := by
        intro x hx
        have hx01 : x ∈ interior (Icc (0 : ℝ) 1) := by
          simpa [interior_Icc] using ⟨hc0.trans hx.1, hx.2.trans hb1⟩
        exact (hf.convexOn.hasDerivWithinAt_rightDeriv_of_mem_interior hx01).fun_neg
      have hint_Ioc : IntegrableOn g (Ioc c b) :=
        intervalIntegral.integrableOn_deriv_right_of_nonneg hcont hderiv fun x hx ↦
          hg_nonneg x ⟨hc0.trans hx.1, hx.2.trans hb1⟩
      have hint_Ioo : IntegrableOn g (Ioo c b) :=
        (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mpr hint_Ioc
      have hint_iv : IntervalIntegrable g volume c b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hcb).mpr hint_Ioc
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hcb hcont hderiv hint_iv
      rw [intervalIntegral.integral_of_le hcb, ← restrict_Ioo_eq_restrict_Ioc] at hftc
      refine ⟨hint_Ioo, ?_⟩
      linarith
    let aSeq : ℕ → ℝ := fun n ↦ a + (1 - a) / (n + 3 : ℝ)
    let bSeq : ℕ → ℝ := fun n ↦ 1 - (1 - a) / (n + 3 : ℝ)
    have h1a : 0 < 1 - a := sub_pos.mpr ha1
    have haSeq_gt : ∀ n : ℕ, a < aSeq n := fun n ↦ by
      dsimp only [aSeq]
      linarith [div_pos h1a (by positivity : (0 : ℝ) < (n + 3 : ℝ))]
    have hbSeq_lt : ∀ n : ℕ, bSeq n < 1 := fun n ↦ by
      dsimp only [bSeq]
      linarith [div_pos h1a (by positivity : (0 : ℝ) < (n + 3 : ℝ))]
    have hab_le : ∀ n : ℕ, aSeq n ≤ bSeq n := fun n ↦ by
      dsimp only [aSeq, bSeq]
      have hle : (1 - a) / (n + 3 : ℝ) ≤ (1 - a) / 2 := by
        gcongr
        linarith
      linarith
    have hIoo_mono : Monotone (fun n : ℕ ↦ Ioo (aSeq n) (bSeq n)) := by
      intro m n hmn x hx
      have hdiv : (1 - a) / (n + 3 : ℝ) ≤ (1 - a) / (m + 3 : ℝ) := by
        gcongr
      dsimp only [aSeq, bSeq] at hx ⊢
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hIoo_union : (⋃ n : ℕ, Ioo (aSeq n) (bSeq n)) = Ioo a 1 := by
      ext x
      simp only [mem_iUnion, mem_Ioo]
      refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨(haSeq_gt n).trans h1, h2.trans (hbSeq_lt n)⟩, fun ⟨hx1, hx2⟩ ↦ ?_⟩
      let δ := min (x - a) (1 - x)
      have hδ : 0 < δ := lt_min (sub_pos.mpr hx1) (sub_pos.mpr hx2)
      obtain ⟨N, hN⟩ := exists_nat_gt ((1 - a) / δ)
      have hN0 : 0 < (N : ℝ) := (div_pos h1a hδ).trans hN
      have h_lt_δ : (1 - a) / (N + 3 : ℝ) < δ := by
        have h1 : (1 - a) / (N + 3 : ℝ) < (1 - a) / (N : ℝ) := by
          gcongr
          linarith
        have h2 : (1 - a) / (N : ℝ) < δ :=
          (div_lt_iff₀ hN0).mpr (((div_lt_iff₀ hδ).mp hN).trans_eq (mul_comm _ _))
        exact h1.trans h2
      refine ⟨N, ?_, ?_⟩
      · have hlt : (1 - a) / (N + 3 : ℝ) < x - a := h_lt_δ.trans_le (min_le_left _ _)
        dsimp only [aSeq]
        linarith
      · have hlt : (1 - a) / (N + 3 : ℝ) < 1 - x := h_lt_δ.trans_le (min_le_right _ _)
        dsimp only [bSeq]
        linarith
    have hg_meas : Measurable g := (measurable_derivWithin_Ioi f).neg
    have hlint_n : ∀ n : ℕ,
        ∫⁻ x in Ioo (aSeq n) (bSeq n), ENNReal.ofReal (g x) =
          ENNReal.ofReal (f (aSeq n) - f (bSeq n)) := by
      intro n
      obtain ⟨hint_n, heq_n⟩ := hsub_ftc (aSeq n) (bSeq n) (haSeq_gt n) (hab_le n) (hbSeq_lt n)
      have hnn : ∀ᵐ x ∂volume.restrict (Ioo (aSeq n) (bSeq n)), 0 ≤ g x := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact hg_nonneg x ⟨ha.1.trans_lt ((haSeq_gt n).trans hx.1), hx.2.trans (hbSeq_lt n)⟩
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n hnn, heq_n]
    have htend_a : Tendsto (fun n : ℕ ↦ f (aSeq n)) atTop (𝓝 (f a)) := by
      have ha_lim : Tendsto aSeq atTop (𝓝 a) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 - a) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [aSeq] using tendsto_const_nhds.add h0
      refine (hf.continuousOn a ha).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_lim
          (Eventually.of_forall fun n ↦ ⟨ha.1.trans (haSeq_gt n).le,
            (hab_le n).trans_lt (hbSeq_lt n) |>.le⟩))
    have htend_b : Tendsto (fun n : ℕ ↦ f (bSeq n)) atTop (𝓝 (f 1)) := by
      have hb_lim : Tendsto bSeq atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 - a) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [bSeq] using tendsto_const_nhds.sub h0
      refine (hf.continuousOn 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb_lim
          (Eventually.of_forall fun n ↦
            ⟨ha.1.trans ((haSeq_gt n).trans_le (hab_le n)).le, (hbSeq_lt n).le⟩))
    have htend_diff : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (f (aSeq n) - f (bSeq n)))
        atTop (𝓝 (ENNReal.ofReal (f a))) := by
      have hsub := htend_a.sub htend_b
      rw [hf.apply_one, sub_zero] at hsub
      exact (ENNReal.continuous_ofReal.tendsto _).comp hsub
    have hlint_union : Tendsto (fun n : ℕ ↦ ∫⁻ x in Ioo (aSeq n) (bSeq n), ENNReal.ofReal (g x))
        atTop (𝓝 (∫⁻ x in Ioo a 1, ENNReal.ofReal (g x))) := by
      have hsup : ∫⁻ x in Ioo a 1, ENNReal.ofReal (g x) =
          ⨆ n : ℕ, ∫⁻ x in Ioo (aSeq n) (bSeq n), ENNReal.ofReal (g x) := by
        rw [← hIoo_union]
        exact setLIntegral_iUnion_of_directed (fun x ↦ ENNReal.ofReal (g x)) hIoo_mono.directed_le
      rw [hsup]
      exact tendsto_atTop_iSup fun _ _ hmn ↦ lintegral_mono_set (hIoo_mono hmn)
    have hlint_eq : ∫⁻ x in Ioo a 1, ENNReal.ofReal (g x) = ENNReal.ofReal (f a) :=
      tendsto_nhds_unique (hlint_union.congr fun n ↦ hlint_n n) htend_diff
    have hnn_a : ∀ᵐ x ∂volume.restrict (Ioo a 1), 0 ≤ g x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hg_nonneg x ⟨ha.1.trans_lt hx.1, hx.2⟩
    have hint_a : IntegrableOn g (Ioo a 1) := by
      refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hae : (fun x ↦ ‖g x‖ₑ) =ᵐ[volume.restrict (Ioo a 1)] fun x ↦ ENNReal.ofReal (g x) :=
        hnn_a.mono fun x hx ↦ by
          dsimp only
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
      rw [lintegral_congr_ae hae, hlint_eq]
      exact ENNReal.ofReal_lt_top
    refine ⟨hint_a, ?_⟩
    have hof := ofReal_integral_eq_lintegral_ofReal hint_a hnn_a
    rw [hlint_eq] at hof
    have h_int_nn : 0 ≤ ∫ x in Ioo a 1, g x := integral_nonneg_of_ae hnn_a
    exact (ENNReal.ofReal_eq_ofReal_iff h_int_nn (hf.nonneg ha)).mp hof

/-- Integrability of $x \mapsto -f'_+(x)$ on $(a, 1)$ for $a \in [0, 1]$ and any canonical
tradeoff function $f$. -/
lemma IsTradeoffFunction.integrableOn_neg_rightDeriv {f : ℝ → ℝ} (hf : IsTradeoffFunction f)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun x ↦ -derivWithin f (Ioi x) x) (Ioo a 1) :=
  (hf.integrableOn_and_setIntegral_neg_rightDeriv_Ioo ha).1

/-- Exact FTC recovery $f(a) = \int_a^1 (-f'_+(x))\,dx$ for $a \in [0, 1]$ and any canonical
tradeoff function $f$. -/
theorem IsTradeoffFunction.setIntegral_neg_rightDeriv_Ioo {f : ℝ → ℝ} (hf : IsTradeoffFunction f)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ∫ x in Ioo a 1, (-derivWithin f (Ioi x) x) = f a :=
  (hf.integrableOn_and_setIntegral_neg_rightDeriv_Ioo ha).2

/-- For a canonical tradeoff function strictly positive on $[0, 1)$, the negated right
derivative $-f'_+(x)$ is strictly positive for every $x \in (0, 1)$. -/
lemma IsTradeoffFunction.neg_rightDeriv_pos {f : ℝ → ℝ} (hf : IsTradeoffFunction f)
    (hpos : ∀ α ∈ Ico (0 : ℝ) 1, 0 < f α) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < -derivWithin f (Ioi x) x := by
  refine lt_of_le_of_ne (neg_nonneg.mpr (hf.rightDeriv_nonpos hx)) fun h0 ↦ ?_
  have hdx0 : derivWithin f (Ioi x) x = 0 := by linarith
  have hmono : MonotoneOn (fun t ↦ derivWithin f (Ioi t) t) (interior (Icc (0 : ℝ) 1)) :=
    hf.convexOn.monotoneOn_rightDeriv
  have hzero_Ico : ∀ t ∈ Ico x 1, -derivWithin f (Ioi t) t = 0 := by
    intro t ht
    have hx_int : x ∈ interior (Icc (0 : ℝ) 1) := by simpa [interior_Icc] using hx
    have ht_int : t ∈ interior (Icc (0 : ℝ) 1) := by
      simpa [interior_Icc] using ⟨hx.1.trans_le ht.1, ht.2⟩
    have hle : 0 ≤ derivWithin f (Ioi t) t := hdx0 ▸ hmono hx_int ht_int ht.1
    have hge : derivWithin f (Ioi t) t ≤ 0 := hf.rightDeriv_nonpos ⟨hx.1.trans_le ht.1, ht.2⟩
    linarith
  have hint_zero : ∫ t in Ioo x 1, (-derivWithin f (Ioi t) t) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hzero_Ico t ⟨ht.1.le, ht.2⟩
  rw [hf.setIntegral_neg_rightDeriv_Ioo (Ioo_subset_Icc_self hx)] at hint_zero
  exact (hpos x ⟨hx.1.le, hx.2⟩).ne' hint_zero

/-- For a canonical tradeoff function strictly positive on $[0, 1)$, $|f'(x)| > 0$ holds
Lebesgue-almost everywhere on $(0, 1)$. -/
theorem IsTradeoffFunction.ae_pos_abs_deriv {f : ℝ → ℝ} (hf : IsTradeoffFunction f)
    (hpos : ∀ α ∈ Ico (0 : ℝ) 1, 0 < f α) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), 0 < |deriv f x| := by
  filter_upwards [hf.ae_eq_neg_rightDeriv, ae_restrict_mem measurableSet_Ioo] with x hx hxmem
  rw [hf.abs_deriv_eq_neg_deriv hxmem, ← hx]
  exact hf.neg_rightDeriv_pos hpos hxmem

end TradeoffDerivatives

/-! ### Absolute continuity characterization and Hellinger representation -/

section HellingerRepresentation

/-- **Characterization of absolute continuity via tradeoff positivity**: for probability measures
$P, Q$, $P \ll Q$ if and only if $T(P, Q)(\alpha) > 0$ for every $\alpha \in [0, 1)$. -/
theorem absolutelyContinuous_iff_forall_tradeoff_pos {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    P ≪ Q ↔ ∀ α ∈ Ico (0 : ℝ) 1, 0 < tradeoff P Q α := by
  refine ⟨fun hPQ α hα ↦ ?_, fun hpos ↦ ?_⟩
  · refine lt_of_le_of_ne (tradeoff_nonneg P Q α) fun h0 ↦ ?_
    obtain ⟨φ, hmp, hφP, hφT⟩ :=
      exists_isMostPowerfulTest_and_tradeoff_eq P Q (Ico_subset_Icc_self hα)
    have hφ : IsRandomizedTest φ := (isMostPowerfulTest_iff.mp hmp).1
    have hQ_eq : testPower φ Q = 1 := by linarith [h0, hφT]
    have h_int_zero : ∫ y, (1 - φ y) ∂Q = 0 := by
      rw [integral_sub (integrable_const 1) (hφ.integrable Q), integral_const, probReal_univ,
        smul_eq_mul, mul_one, ← testPower_def, hQ_eq, sub_self]
    have hae_Q : (fun y ↦ 1 - φ y) =ᵐ[Q] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun y ↦ sub_nonneg.mpr (hφ.le_one y))
        ((integrable_const 1).sub (hφ.integrable Q))).mp h_int_zero
    have hae_P : φ =ᵐ[P] 1 := by
      filter_upwards [hPQ hae_Q] with y hy
      dsimp only [Pi.zero_apply] at hy
      exact (sub_eq_zero.mp hy).symm
    have hP1 : testPower φ P = 1 := by
      rw [testPower_def, integral_congr_ae hae_P]
      simp
    linarith [hα.2, hφP, hP1]
  · refine Measure.AbsolutelyContinuous.mk fun s _ hQs ↦ ?_
    by_contra hPs
    let E : Set Y := toMeasurable Q s
    have hEm : MeasurableSet E := measurableSet_toMeasurable Q s
    have hQE : Q E = 0 := (measure_toMeasurable s).trans hQs
    have hPE_ne : P E ≠ 0 := fun h0 ↦ hPs (measure_mono_null (subset_toMeasurable Q s) h0)
    have hPE_pos : 0 < P.real E :=
      lt_of_le_of_ne measureReal_nonneg
        (Ne.symm ((measureReal_ne_zero_iff (measure_ne_top P E)).mpr hPE_ne))
    have hPE_le : P.real E ≤ 1 := measureReal_le_one
    let α₀ : ℝ := 1 - P.real E
    have hα₀ : α₀ ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr hPE_le, sub_lt_self 1 hPE_pos⟩
    let φ : Y → ℝ := Eᶜ.indicator 1
    have hφ : IsRandomizedTest φ := isRandomizedTest_indicator_one hEm.compl
    have hφP : testPower φ P ≤ α₀ := by
      rw [testPower_indicator_one hEm.compl, probReal_compl_eq_one_sub hEm]
    have hφQ : testPower φ Q = 1 := by
      rw [testPower_indicator_one hEm.compl, probReal_compl_eq_one_sub hEm, measureReal_def,
        hQE, ENNReal.toReal_zero, sub_zero]
    have htr : tradeoff P Q α₀ ≤ 0 := by
      linarith [tradeoff_le_one_sub_testPower P Q hφ hφP, hφQ]
    exact (hpos α₀ hα₀).not_ge htr

/-- Under $P \ll Q$, the tradeoff curve $T(P, Q)$ satisfies $|T(P, Q)'(x)| > 0$ for
Lebesgue-almost every $x \in (0, 1)$. -/
theorem tradeoff_ae_pos_abs_deriv_of_ac {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), 0 < |deriv (tradeoff P Q) x| :=
  (isTradeoffFunction_tradeoff P Q).ae_pos_abs_deriv
    ((absolutelyContinuous_iff_forall_tradeoff_pos P Q).mp hPQ)

private lemma ae_rnDeriv_add_pos_and_lt_top {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    ∀ᵐ y ∂P, 0 < P.rnDeriv (P + Q) y ∧ P.rnDeriv (P + Q) y < ∞ ∧
      0 < Q.rnDeriv (P + Q) y ∧ Q.rnDeriv (P + Q) y < ∞ ∧
      P.rnDeriv Q y = P.rnDeriv (P + Q) y / Q.rnDeriv (P + Q) y := by
  have hPμ : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQμ : Q ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right' P
  filter_upwards [Measure.rnDeriv_pos hPμ, hPμ.ae_le (P.rnDeriv_lt_top (P + Q)),
    hPQ (Measure.rnDeriv_pos hQμ), hPμ.ae_le (Q.rnDeriv_lt_top (P + Q)),
    hPQ (Measure.rnDeriv_eq_div_rnDeriv_add P Q)] with y h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma deriv_tradeoff_eq_neg_quantile {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hdiff : DifferentiableAt ℝ (tradeoff P Q) x) :
    deriv (tradeoff P Q) x = -npQuantileThreshold P Q x := by
  let k := npQuantileThreshold P Q x
  let γ := npQuantileWeight P Q x
  let φx := npTest P Q k γ
  have hγ : γ ∈ Icc (0 : ℝ) 1 := npQuantileWeight_mem_Icc P Q hx
  have hPx : testPower φx P = x := testPower_npTest_npQuantile_eq P Q hx
  have hTx : tradeoff P Q x = 1 - testPower φx Q := tradeoff_npTest_npQuantile_eq P Q hx
  have hslope : ∀ y ∈ Ioo (0 : ℝ) 1, -k * (y - x) ≤ tradeoff P Q y - tradeoff P Q x := by
    intro y hy
    let φy := npTest P Q (npQuantileThreshold P Q y) (npQuantileWeight P Q y)
    have hφy : IsRandomizedTest φy :=
      isRandomizedTest_npTest P Q _ (npQuantileWeight_mem_Icc P Q hy)
    have hPy : testPower φy P = y := testPower_npTest_npQuantile_eq P Q hy
    have hTy : tradeoff P Q y = 1 - testPower φy Q := tradeoff_npTest_npQuantile_eq P Q hy
    have hex := npTest_excess_power_le P Q k hγ hφy
    change k * (testPower φx P - testPower φy P) ≤ testPower φx Q - testPower φy Q at hex
    rw [hPx, hPy] at hex
    linarith [hTx, hTy]
  have hlim_gt : Tendsto (slope (tradeoff P Q) x) (𝓝[>] x) (𝓝 (deriv (tradeoff P Q) x)) :=
    ((hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).mono_left
      (nhdsWithin_mono _ (fun y hy ↦ (mem_Ioi.mp hy).ne')))
  have hlim_lt : Tendsto (slope (tradeoff P Q) x) (𝓝[<] x) (𝓝 (deriv (tradeoff P Q) x)) :=
    ((hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).mono_left
      (nhdsWithin_mono _ (fun y hy ↦ (mem_Iio.mp hy).ne)))
  have hge : -k ≤ deriv (tradeoff P Q) x := by
    refine ge_of_tendsto hlim_gt ?_
    filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hy.1)]
    exact hslope y ⟨hx.1.trans hy.1, hy.2⟩
  have hle : deriv (tradeoff P Q) x ≤ -k := by
    refine le_of_tendsto hlim_lt ?_
    filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
    rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr hy.2)]
    exact hslope y ⟨hy.1, hy.2.trans hx.2⟩
  exact le_antisymm hle hge

/-- **Exact Hellinger integral representation of a tradeoff function ($P \ll Q$, $\lambda > 1$)**:
for probability measures $P, Q$ with $P \ll Q$ and order $\lambda > 1$,
$$H_\lambda(P \Vert Q) = \int_0^1 \bigl|T(P, Q)'(x)\bigr|^{1 - \lambda}\, dx \in [1, \infty].$$ -/
theorem hellingerIntegral_eq_lintegral_deriv_tradeoff {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {lam : ℝ} (hlam : 1 < lam) (hPQ : P ≪ Q) :
    hellingerIntegral lam P Q =
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv (tradeoff P Q) x| ^ (1 - lam) := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hP_rn : ∫⁻ y, P.rnDeriv Q y ^ lam ∂Q = ∫⁻ y, P.rnDeriv Q y ^ (lam - 1) ∂P := by
    have hae : (fun y ↦ P.rnDeriv Q y ^ lam) =ᵐ[Q]
        fun y ↦ P.rnDeriv Q y * P.rnDeriv Q y ^ (lam - 1) := by
      filter_upwards [P.rnDeriv_lt_top Q] with y hyt
      rcases eq_or_ne (P.rnDeriv Q y) 0 with hy0 | hy0
      · simp [hy0, ENNReal.zero_rpow_of_pos hlam0]
      · nth_rw 1 [show lam = 1 + (lam - 1) by ring]
        rw [ENNReal.rpow_add _ _ hy0 hyt.ne, ENNReal.rpow_one]
    rw [lintegral_congr_ae hae]
    change ∫⁻ a, (P.rnDeriv Q * fun x ↦ P.rnDeriv Q x ^ (lam - 1)) a ∂Q = _
    rw [← lintegral_withDensity_eq_lintegral_mul₀ (Measure.measurable_rnDeriv P Q).aemeasurable
        ((Measure.measurable_rnDeriv P Q).pow_const (lam - 1)).aemeasurable,
      Measure.withDensity_rnDeriv_eq P Q hPQ]
  let L := npLikelihoodRatio P Q
  have hL_meas : Measurable L := measurable_npLikelihoodRatio P Q
  have hP_map : ∫⁻ y, P.rnDeriv Q y ^ (lam - 1) ∂P =
      ∫⁻ t, ENNReal.ofReal t ^ (1 - lam) ∂(P.map L) := by
    have hae : (fun y ↦ P.rnDeriv Q y ^ (lam - 1)) =ᵐ[P]
        fun y ↦ ENNReal.ofReal (L y) ^ (1 - lam) := by
      filter_upwards [ae_rnDeriv_add_pos_and_lt_top P Q hPQ] with y ⟨hP0, hPt, hQ0, hQt, hdiv⟩
      have hp0 : 0 < (P.rnDeriv (P + Q) y).toReal := ENNReal.toReal_pos hP0.ne' hPt.ne
      have hL_eq : L y = (Q.rnDeriv (P + Q) y).toReal / (P.rnDeriv (P + Q) y).toReal := by
        simp [L, npLikelihoodRatio_apply, hp0]
      have hof : ENNReal.ofReal (L y) = Q.rnDeriv (P + Q) y / P.rnDeriv (P + Q) y := by
        rw [hL_eq, ENNReal.ofReal_div_of_pos hp0, ENNReal.ofReal_toReal hQt.ne,
          ENNReal.ofReal_toReal hPt.ne]
      have hinv : (P.rnDeriv Q y)⁻¹ = Q.rnDeriv (P + Q) y / P.rnDeriv (P + Q) y := by
        rw [hdiv, ENNReal.inv_div (Or.inl hQt.ne) (Or.inr hP0.ne')]
      rw [hof, ← hinv, ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_sub]
    rw [lintegral_congr_ae hae,
      ← lintegral_map (f := fun t ↦ ENNReal.ofReal t ^ (1 - lam)) (by fun_prop) hL_meas]
  let ν : Measure ℝ := P.map L
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hL_meas.aemeasurable).mpr inferInstance
  have hquant : ∫⁻ t, ENNReal.ofReal t ^ (1 - lam) ∂ν =
      ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (ν.quantile u) ^ (1 - lam) := by
    conv_lhs => rw [← Measure.map_quantile_volume_Ioo ν]
    rw [lintegral_map (f := fun t ↦ ENNReal.ofReal t ^ (1 - lam)) (by fun_prop)
      (Measure.measurable_quantile ν)]
  have hflip : ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (ν.quantile u) ^ (1 - lam) =
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (ν.quantile (1 - x)) ^ (1 - lam) := by
    have hmp : MeasurePreserving (fun x : ℝ ↦ 1 - x) (volume.restrict (Ioo (0 : ℝ) 1))
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have hpre : (fun x : ℝ ↦ 1 - x) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
        ext x; simp only [mem_preimage, mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      have hsub := ((volume : Measure ℝ).measurePreserving_sub_left 1).restrict_preimage
        (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
      rwa [hpre] at hsub
    rw [← hmp.lintegral_comp (f := fun u ↦ ENNReal.ofReal (ν.quantile u) ^ (1 - lam))
      (by fun_prop)]
  have hderiv_eq :
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (ν.quantile (1 - x)) ^ (1 - lam) =
        ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv (tradeoff P Q) x| ^ (1 - lam) := by
    refine lintegral_congr_ae ?_
    filter_upwards [(isTradeoffFunction_tradeoff P Q).ae_differentiableAt,
      ae_restrict_mem measurableSet_Ioo] with x hdiff hx
    have hq_def : ν.quantile (1 - x) = npQuantileThreshold P Q x :=
      (npQuantileThreshold_def P Q x).symm
    have hd : deriv (tradeoff P Q) x = -ν.quantile (1 - x) := by
      rw [hq_def]
      exact deriv_tradeoff_eq_neg_quantile P Q hx hdiff
    have hq_nn : 0 ≤ ν.quantile (1 - x) := by
      rw [hq_def]
      exact npQuantileThreshold_nonneg P Q hx
    rw [hd, abs_neg, abs_of_nonneg hq_nn]
  rw [hellingerIntegral_of_one_lt_of_ac hlam hPQ, hP_rn, hP_map]
  exact hquant.trans (hflip.trans hderiv_eq)

/-- **Exact Hellinger integral representation under strict positivity on $[0, 1)$**: if
$T(P, Q)(\alpha) > 0$ for all $\alpha \in [0, 1)$, then
$H_\lambda(P \Vert Q) = \int_0^1 |T(P, Q)'(x)|^{1 - \lambda}\, dx$. -/
theorem hellingerIntegral_eq_lintegral_deriv_tradeoff_of_pos {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {lam : ℝ} (hlam : 1 < lam) (hpos : ∀ α ∈ Ico (0 : ℝ) 1, 0 < tradeoff P Q α) :
    hellingerIntegral lam P Q =
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv (tradeoff P Q) x| ^ (1 - lam) :=
  hellingerIntegral_eq_lintegral_deriv_tradeoff P Q hlam
    ((absolutelyContinuous_iff_forall_tradeoff_pos P Q).mpr hpos)

/-- **Exact Rényi divergence representation ($P \ll Q$, $\lambda > 1$)**: for probability measures
$P, Q$ with $P \ll Q$ and order $\lambda > 1$,
$D_\lambda(P \Vert Q) = \bigl((\lambda - 1)^{-1} \log \int_0^1 |T(P, Q)'(x)|^{1 - \lambda}\,
dx\bigr)^+$. -/
theorem renyiDiv_ofReal_eq_lintegral_deriv_tradeoff {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {lam : ℝ} (hlam : 1 < lam) (hPQ : P ≪ Q) :
    renyiDiv (ENNReal.ofReal lam) P Q =
      (((lam - 1)⁻¹ : ℝ) * ENNReal.log
        (∫⁻ x in Ioo (0 : ℝ) 1,
          ENNReal.ofReal |deriv (tradeoff P Q) x| ^ (1 - lam))).toENNReal := by
  rw [renyiDiv_ofReal (zero_lt_one.trans hlam) hlam.ne',
    hellingerIntegral_eq_lintegral_deriv_tradeoff P Q hlam hPQ]

end HellingerRepresentation

/-! ### Karamata majorization and $f$-DP to Rényi divergence bound -/

section KaramataMajorization

private lemma integral_Ioo_mul_nonneg_of_monotoneOn {M : ℝ} {w h : ℝ → ℝ}
    (hw_mono : MonotoneOn w (Ioo (0 : ℝ) 1))
    (hw_bdd : ∀ x ∈ Ioo (0 : ℝ) 1, w x ∈ Icc (0 : ℝ) M)
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1))
    (hh_tail : ∀ a ∈ Icc (0 : ℝ) 1, 0 ≤ ∫ x in Ioo a 1, h x) :
    0 ≤ ∫ x in Ioo (0 : ℝ) 1, w x * h x := by
  let w' : ℝ → ℝ := fun x ↦ if x ∈ Ioo (0 : ℝ) 1 then w x else 0
  have hw'_mono : MonotoneOn w' (Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    simp only [w', ite_eq_left hx, ite_eq_left hy]
    exact hw_mono hx hy hxy
  have hw'_const : ∀ x : ℝ, x < 0 ∨ 1 < x → w' x = 0 := fun x hx ↦ by
    have hn : x ∉ Ioo (0 : ℝ) 1 := fun h ↦ hx.elim (fun h0 ↦ h0.not_ge h.1.le)
      (fun h1 ↦ h1.not_ge h.2.le)
    exact ite_eq_right hn
  have hw'_meas : Measurable w' :=
    hw'_mono.measurable_of_eq_const hw'_const
  let μX : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let μT : Measure ℝ := volume.restrict (Ioc (0 : ℝ) M)
  have _ : IsFiniteMeasure μX := ⟨by simp [μX]⟩
  have _ : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  let K : ℝ → ℝ → ℝ := fun x t ↦ if t ≤ w' x then h x else 0
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μX.prod μT) := by
    let S : Set (ℝ × ℝ) := {p | p.2 ≤ w' p.1}
    have hS : MeasurableSet S := measurableSet_le measurable_snd (hw'_meas.comp measurable_fst)
    have hK_eq : Function.uncurry K = S.indicator (fun p ↦ h p.1) := by
      ext ⟨x, t⟩
      simp [K, S, Set.indicator]
    rw [hK_eq]
    exact (hh_int.aestronglyMeasurable.comp_fst (ν := μT)).indicator hS
  have hK_int : Integrable (Function.uncurry K) (μX.prod μT) := by
    refine ((hh_int.comp_fst μT).norm).mono hK_meas ?_
    filter_upwards with ⟨x, t⟩
    dsimp only [Function.uncurry, K]
    split_ifs <;> simp
  have hswap := integral_integral_swap hK_int
  have hlhs : (∫ x, ∫ t, K x t ∂μT ∂μX) = ∫ x in Ioo (0 : ℝ) 1, w x * h x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hw_mem : w x ∈ Icc (0 : ℝ) M := hw_bdd x hx
    have hw'_eq : w' x = w x := ite_eq_left hx
    have hK_x : (fun t ↦ K x t) = (Iic (w x)).indicator (fun _ ↦ h x) := by
      ext t
      dsimp only [K]
      rw [hw'_eq]
      by_cases htw : t ≤ w x
      · simp [htw]
      · simp [htw]
    rw [integral_congr_ae (ae_of_all μT fun t ↦ congrFun hK_x t),
      setIntegral_indicator measurableSet_Iic]
    have hinter : Ioc (0 : ℝ) M ∩ Iic (w x) = Ioc (0 : ℝ) (w x) := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      exact ⟨fun ⟨⟨ht0, _⟩, htw⟩ ↦ ⟨ht0, htw⟩, fun ⟨ht0, htw⟩ ↦ ⟨⟨ht0, htw.trans hw_mem.2⟩, htw⟩⟩
    rw [hinter, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hw_mem.1), sub_zero]
  have hrhs_nonneg : ∀ t ∈ Ioc (0 : ℝ) M, 0 ≤ ∫ x, K x t ∂μX := by
    intro t ht
    let S : Set ℝ := {x ∈ Ioo (0 : ℝ) 1 | t ≤ w x}
    have hK_t : (fun x ↦ K x t) =ᵐ[μX] S.indicator h := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hw'_eq : w' x = w x := ite_eq_left hx
      by_cases htw : t ≤ w x
      · have hxS : x ∈ S := ⟨hx, htw⟩
        simp [K, hw'_eq, htw, Set.indicator_of_mem hxS]
      · have hxS : x ∉ S := fun hmem ↦ htw hmem.2
        simp [K, hw'_eq, htw, Set.indicator_of_notMem hxS]
    have hS_meas : MeasurableSet S := by
      have hS_eq : S = Ioo (0 : ℝ) 1 ∩ {x | t ≤ w' x} := by
        ext x
        simp only [S, mem_inter_iff, mem_Ioo, mem_ofPred_eq]
        exact ⟨fun ⟨hx, htw⟩ ↦ ⟨hx, by simpa [w', hx] using htw⟩,
          fun ⟨hx, htw⟩ ↦ ⟨hx, by simpa [w', hx] using htw⟩⟩
      rw [hS_eq]
      exact measurableSet_Ioo.inter (measurableSet_le measurable_const hw'_meas)
    rw [integral_congr_ae hK_t, setIntegral_indicator hS_meas]
    have hinter_S : Ioo (0 : ℝ) 1 ∩ S = S := inter_eq_right.mpr fun _ hx ↦ hx.1
    rw [hinter_S]
    by_cases hS_ne : S.Nonempty
    · let a : ℝ := sInf S
      have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.1.le⟩
      have ha_mem : a ∈ Icc (0 : ℝ) 1 := by
        refine ⟨le_csInf hS_ne fun _ hx ↦ hx.1.1.le, ?_⟩
        obtain ⟨y, hy⟩ := hS_ne
        exact (csInf_le hS_bdd hy).trans hy.1.2.le
      have h_sub_Ioo : Ioo a 1 ⊆ S := fun x hx ↦ by
        obtain ⟨y, hyS, hyx⟩ := exists_lt_of_csInf_lt hS_ne hx.1
        have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨hyS.1.1.trans hyx, hx.2⟩
        exact ⟨hx01, hyS.2.trans (hw_mono hyS.1 hx01 hyx.le)⟩
      have h_S_sub : S ⊆ Ico a 1 := fun x hx ↦ ⟨csInf_le hS_bdd hx, hx.1.2⟩
      have h_ae_set : S =ᵐ[volume] Ioo a 1 := by
        refine Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton a)) fun x hx ↦ ?_
        exact ⟨fun hxS ↦ ⟨lt_of_le_of_ne (h_S_sub hxS).1 (Ne.symm hx), (h_S_sub hxS).2⟩,
          fun hxI ↦ h_sub_Ioo hxI⟩
      rw [setIntegral_congr_set h_ae_set]
      exact hh_tail a ha_mem
    · rw [not_nonempty_iff_eq_empty.mp hS_ne, setIntegral_empty]
  have h_outer : 0 ≤ ∫ t, (∫ x, K x t ∂μX) ∂μT :=
    integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc hrhs_nonneg)
  rw [← hswap, hlhs] at h_outer
  exact h_outer

private lemma sub_rpow_add_ge_mul_of_one_lt {lam eps u v : ℝ} (hlam : 1 < lam) (heps : 0 < eps)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((lam - 1) * (u + eps) ^ (-lam)) * (u - v) ≤
      (v + eps) ^ (1 - lam) - (u + eps) ^ (1 - lam) := by
  let φ : ℝ → ℝ := fun t ↦ (t + eps) ^ (1 - lam)
  let φ' : ℝ → ℝ := fun t ↦ (1 - lam) * (t + eps) ^ (-lam)
  have hderiv : ∀ t ∈ Ioi (-eps), HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hpos : 0 < t + eps := by linarith [mem_Ioi.mp ht]
    have h1 : HasDerivAt (fun s : ℝ ↦ s + eps) 1 t := by
      simpa using (hasDerivAt_id t).add_const eps
    have h2 := h1.rpow_const (Or.inl hpos.ne') (p := 1 - lam)
    convert h2 using 1
    simp only [φ', mul_comm (1 - lam)]
    ring_nf
  have hderiv_mono : MonotoneOn φ' (Ici (0 : ℝ)) := fun x hx y hy hxy ↦ by
    dsimp only [φ']
    have h1lam : 1 - lam ≤ 0 := by linarith
    have hx_pos : 0 < x + eps := by linarith [mem_Ici.mp hx]
    have hy_pos : 0 < y + eps := by linarith [mem_Ici.mp hy]
    have hrpow : (y + eps) ^ (-lam) ≤ (x + eps) ^ (-lam) := by
      rw [Real.rpow_neg hy_pos.le, Real.rpow_neg hx_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos _)
        (Real.rpow_le_rpow hx_pos.le (by linarith) (zero_le_one.trans hlam.le))
    have hmul : (lam - 1) * (y + eps) ^ (-lam) ≤ (lam - 1) * (x + eps) ^ (-lam) :=
      mul_le_mul_of_nonneg_left hrpow (sub_nonneg.mpr hlam.le)
    linarith
  have h_neg : φ' u = -((lam - 1) * (u + eps) ^ (-lam)) := by
    dsimp only [φ']; ring
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have hmvt : ∃ c ∈ Ioo u v, φ' c = (φ v - φ u) / (v - u) :=
      exists_hasDerivAt_eq_slope φ φ' huv
        (fun t ht ↦ (hderiv t (mem_Ioi.mpr (by
          linarith [(mem_Icc.mp ht).1, hu, heps]))).continuousAt.continuousWithinAt)
        (fun t ht ↦ hderiv t (mem_Ioi.mpr (by linarith [(mem_Ioo.mp ht).1, hu, heps])))
    obtain ⟨c, hc, hc_eq⟩ := hmvt
    have hle_slope : φ' u ≤ (φ v - φ u) / (v - u) := by
      rw [← hc_eq]
      exact hderiv_mono hu (hu.trans hc.1.le) hc.1.le
    have hmul := (le_div_iff₀ (sub_pos.mpr huv)).mp hle_slope
    have h_eq : φ' u * (v - u) = ((lam - 1) * (u + eps) ^ (-lam)) * (u - v) := by
      rw [h_neg]; ring
    linarith
  · simp
  · have hmvt : ∃ c ∈ Ioo v u, φ' c = (φ u - φ v) / (u - v) :=
      exists_hasDerivAt_eq_slope φ φ' hvu
        (fun t ht ↦ (hderiv t (mem_Ioi.mpr (by
          linarith [(mem_Icc.mp ht).1, hv, heps]))).continuousAt.continuousWithinAt)
        (fun t ht ↦ hderiv t (mem_Ioi.mpr (by linarith [(mem_Ioo.mp ht).1, hv, heps])))
    obtain ⟨c, hc, hc_eq⟩ := hmvt
    have hslope_le : (φ u - φ v) / (u - v) ≤ φ' u := by
      rw [← hc_eq]
      exact hderiv_mono (hv.trans hc.1.le) hu hc.2.le
    have hmul := (div_le_iff₀ (sub_pos.mpr hvu)).mp hslope_le
    have h_eq : φ' u * (u - v) = -(((lam - 1) * (u + eps) ^ (-lam)) * (u - v)) := by
      rw [h_neg]; ring
    linarith

private lemma lintegral_ofReal_add_rpow_le {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IsTradeoffFunction f₁) (hf₂ : IsTradeoffFunction f₂)
    (hle : ∀ α ∈ Icc (0 : ℝ) 1, f₂ α ≤ f₁ α) {lam : ℝ} (hlam : 1 < lam) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv f₁ x| ^ (1 - lam) ≤
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv f₂ x| ^ (1 - lam) := by
  let g₁ : ℝ → ℝ := fun x ↦ -derivWithin f₁ (Ioi x) x
  let g₂ : ℝ → ℝ := fun x ↦ -derivWithin f₂ (Ioi x) x
  have hg₁_nn : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ g₁ x := fun x hx ↦
    neg_nonneg.mpr (hf₁.rightDeriv_nonpos hx)
  have hg₂_nn : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ g₂ x := fun x hx ↦
    neg_nonneg.mpr (hf₂.rightDeriv_nonpos hx)
  have hg₁_anti : AntitoneOn g₁ (Ioo (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
    have hx_int : x ∈ interior (Icc (0 : ℝ) 1) := by simpa [interior_Icc] using hx
    have hy_int : y ∈ interior (Icc (0 : ℝ) 1) := by simpa [interior_Icc] using hy
    exact neg_le_neg (hf₁.convexOn.monotoneOn_rightDeriv hx_int hy_int hxy)
  have hg₁_meas : Measurable g₁ := (measurable_derivWithin_Ioi f₁).neg
  have hg₂_meas : Measurable g₂ := (measurable_derivWithin_Ioi f₂).neg
  have hg₁_int : IntegrableOn g₁ (Ioo (0 : ℝ) 1) :=
    hf₁.integrableOn_neg_rightDeriv (left_mem_Icc.mpr zero_le_one)
  have hg₂_int : IntegrableOn g₂ (Ioo (0 : ℝ) 1) :=
    hf₂.integrableOn_neg_rightDeriv (left_mem_Icc.mpr zero_le_one)
  have h_eps_le : ∀ {eps : ℝ}, 0 < eps →
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (g₁ x + eps) ^ (1 - lam) ≤
        ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (g₂ x + eps) ^ (1 - lam) := by
    intro eps heps
    let w : ℝ → ℝ := fun x ↦ (lam - 1) * (g₁ x + eps) ^ (-lam)
    let M : ℝ := (lam - 1) * eps ^ (-lam)
    have hw_mono : MonotoneOn w (Ioo (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
      dsimp only [w]
      have hx_pos : 0 < g₁ x + eps := by linarith [hg₁_nn x hx]
      have hy_pos : 0 < g₁ y + eps := by linarith [hg₁_nn y hy]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hlam.le)
      rw [Real.rpow_neg hy_pos.le, Real.rpow_neg hx_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hy_pos _)
        (Real.rpow_le_rpow hy_pos.le (by linarith [hg₁_anti hx hy hxy])
          (zero_le_one.trans hlam.le))
    have hw_bdd : ∀ x ∈ Ioo (0 : ℝ) 1, w x ∈ Icc (0 : ℝ) M := fun x hx ↦ by
      have hx_pos : 0 < g₁ x + eps := by linarith [hg₁_nn x hx]
      refine ⟨mul_nonneg (sub_nonneg.mpr hlam.le) (Real.rpow_nonneg hx_pos.le _), ?_⟩
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hlam.le)
      rw [Real.rpow_neg hx_pos.le, Real.rpow_neg heps.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos heps _)
        (Real.rpow_le_rpow heps.le (by linarith [hg₁_nn x hx]) (zero_le_one.trans hlam.le))
    have hh_tail : ∀ a ∈ Icc (0 : ℝ) 1, 0 ≤ ∫ x in Ioo a 1, (g₁ x - g₂ x) := fun a ha ↦ by
      have hint1 := hf₁.integrableOn_neg_rightDeriv ha
      have hint2 := hf₂.integrableOn_neg_rightDeriv ha
      rw [integral_sub hint1 hint2,
        hf₁.setIntegral_neg_rightDeriv_Ioo ha, hf₂.setIntegral_neg_rightDeriv_Ioo ha]
      exact sub_nonneg.mpr (hle a ha)
    have h_mul_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, w x * (g₁ x - g₂ x) :=
      integral_Ioo_mul_nonneg_of_monotoneOn hw_mono hw_bdd (hg₁_int.sub hg₂_int) hh_tail
    have h_bdd_rpow : ∀ (g : ℝ → ℝ), Measurable g → (∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ g x) →
        IntegrableOn (fun x ↦ (g x + eps) ^ (1 - lam)) (Ioo (0 : ℝ) 1) := fun g hgm hgnn ↦ by
      have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
      refine Integrable.of_bound
        ((hgm.add_const eps).pow_const (1 - lam)).aestronglyMeasurable (eps ^ (1 - lam)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx_pos : 0 < g x + eps := by linarith [hgnn x hx]
      have hr_pos : 0 ≤ (g x + eps) ^ (1 - lam) := Real.rpow_nonneg hx_pos.le _
      rw [Real.norm_of_nonneg hr_pos,
        show 1 - lam = -(lam - 1) by ring, Real.rpow_neg hx_pos.le, Real.rpow_neg heps.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos heps _)
        (Real.rpow_le_rpow heps.le (by linarith [hgnn x hx]) (sub_nonneg.mpr hlam.le))
    have hint_rpow₁ := h_bdd_rpow g₁ hg₁_meas hg₁_nn
    have hint_rpow₂ := h_bdd_rpow g₂ hg₂_meas hg₂_nn
    have hint_mul : IntegrableOn (fun x ↦ w x * (g₁ x - g₂ x)) (Ioo (0 : ℝ) 1) := by
      refine (hg₁_int.sub hg₂_int).bdd_mul (c := M) ?_ ?_
      · exact (measurable_const.mul
          ((hg₁_meas.add_const eps).pow_const (-lam))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [Real.norm_of_nonneg (hw_bdd x hx).1]
        exact (hw_bdd x hx).2
    have h_diff_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1,
        ((g₂ x + eps) ^ (1 - lam) - (g₁ x + eps) ^ (1 - lam)) := by
      refine h_mul_nn.trans (integral_mono_ae hint_mul (hint_rpow₂.sub hint_rpow₁) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact sub_rpow_add_ge_mul_of_one_lt hlam heps (hg₁_nn x hx) (hg₂_nn x hx)
    have h_real_le : ∫ x in Ioo (0 : ℝ) 1, (g₁ x + eps) ^ (1 - lam) ≤
        ∫ x in Ioo (0 : ℝ) 1, (g₂ x + eps) ^ (1 - lam) := by
      rw [integral_sub hint_rpow₂ hint_rpow₁] at h_diff_nn
      linarith
    have h_of_eq : ∀ (g : ℝ → ℝ) (hgnn : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ g x)
        (hint : IntegrableOn (fun x ↦ (g x + eps) ^ (1 - lam)) (Ioo (0 : ℝ) 1)),
        ENNReal.ofReal (∫ x in Ioo (0 : ℝ) 1, (g x + eps) ^ (1 - lam)) =
          ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (g x + eps) ^ (1 - lam) := by
      intro g hgnn hint
      rw [ofReal_integral_eq_lintegral_ofReal hint]
      · refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hx_pos : 0 < g x + eps := by linarith [hgnn x hx]
        rw [ENNReal.ofReal_rpow_of_pos hx_pos]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact Real.rpow_nonneg (by linarith [hgnn x hx]) _
    rw [← h_of_eq g₁ hg₁_nn hint_rpow₁, ← h_of_eq g₂ hg₂_nn hint_rpow₂]
    exact ENNReal.ofReal_le_ofReal h_real_le
  let epsSeq : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  have heps_pos : ∀ n : ℕ, 0 < epsSeq n := fun n ↦ by dsimp [epsSeq]; positivity
  have htend_of_nonneg : ∀ (g : ℝ → ℝ), Measurable g → (∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ g x) →
      Tendsto (fun n : ℕ ↦ ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (g x + epsSeq n) ^ (1 - lam))
        atTop (𝓝 (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (g x) ^ (1 - lam))) := by
    intro g hgm _
    refine lintegral_tendsto_of_tendsto_of_monotone ?_ ?_ ?_
    · exact fun n ↦ ((hgm.add_const (epsSeq n)).ennreal_ofReal.pow_const (1 - lam)).aemeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun x _ m n hmn ↦ ?_
      have h_le : ENNReal.ofReal (g x + epsSeq n) ≤ ENNReal.ofReal (g x + epsSeq m) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hmn' : epsSeq n ≤ epsSeq m := by
          dsimp only [epsSeq]
          gcongr
        linarith
      dsimp only
      rw [show 1 - lam = -(lam - 1) by ring, ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow h_le (sub_nonneg.mpr hlam.le))
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun x _ ↦ ?_
      have h0 : Tendsto epsSeq atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h_in : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (g x + epsSeq n)) atTop
          (𝓝 (ENNReal.ofReal (g x))) :=
        (ENNReal.continuous_ofReal.tendsto (g x)).comp (by simpa using tendsto_const_nhds.add h0)
      exact (ENNReal.continuous_rpow_const.tendsto _).comp h_in
  have hg_lint : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (g₁ x) ^ (1 - lam) ≤
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (g₂ x) ^ (1 - lam) :=
    le_of_tendsto_of_tendsto (htend_of_nonneg g₁ hg₁_meas hg₁_nn)
      (htend_of_nonneg g₂ hg₂_meas hg₂_nn)
      (Eventually.of_forall fun n ↦ h_eps_le (heps_pos n))
  have hae₁ : (fun x ↦ ENNReal.ofReal (g₁ x) ^ (1 - lam)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ENNReal.ofReal |deriv f₁ x| ^ (1 - lam) := by
    filter_upwards [hf₁.ae_eq_neg_rightDeriv, ae_restrict_mem measurableSet_Ioo] with x hx hxmem
    rw [hf₁.abs_deriv_eq_neg_deriv hxmem]
    dsimp only [g₁]
    rw [hx]
  have hae₂ : (fun x ↦ ENNReal.ofReal (g₂ x) ^ (1 - lam)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ENNReal.ofReal |deriv f₂ x| ^ (1 - lam) := by
    filter_upwards [hf₂.ae_eq_neg_rightDeriv, ae_restrict_mem measurableSet_Ioo] with x hx hxmem
    rw [hf₂.abs_deriv_eq_neg_deriv hxmem]
    dsimp only [g₂]
    rw [hx]
  rwa [← lintegral_congr_ae hae₁, ← lintegral_congr_ae hae₂]

/-- **Karamata majorization Hellinger bound**: if $f$ is a canonical tradeoff function majorized
by $T(P, Q)$ on $[0, 1]$ and strictly positive on $[0, 1)$, then $P \ll Q$, $|f'(x)| > 0$
Lebesgue-almost everywhere on $(0, 1)$, and
$H_\lambda(P \Vert Q) \le \int_0^1 |f'(x)|^{1 - \lambda}\, dx$ for every $\lambda > 1$. -/
theorem hellingerIntegral_le_lintegral_deriv_of_le_tradeoff {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : ℝ → ℝ} (hf : IsTradeoffFunction f)
    (hle : ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeoff P Q α)
    (hpos : ∀ α ∈ Ico (0 : ℝ) 1, 0 < f α) {lam : ℝ} (hlam : 1 < lam) :
    P ≪ Q ∧ (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), 0 < |deriv f x|) ∧
      hellingerIntegral lam P Q ≤
        ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv f x| ^ (1 - lam) := by
  have hPQ : P ≪ Q := (absolutelyContinuous_iff_forall_tradeoff_pos P Q).mpr fun α hα ↦
    (hpos α hα).trans_le (hle α (Ico_subset_Icc_self hα))
  refine ⟨hPQ, hf.ae_pos_abs_deriv hpos, ?_⟩
  rw [hellingerIntegral_eq_lintegral_deriv_tradeoff P Q hlam hPQ]
  exact lintegral_ofReal_add_rpow_le (isTradeoffFunction_tradeoff P Q) hf hle hlam

/-- **Karamata majorization Rényi divergence bound**: under the hypotheses of
`hellingerIntegral_le_lintegral_deriv_of_le_tradeoff`,
$$D_\lambda(P \Vert Q) \le \frac{1}{\lambda - 1}\log \int_0^1 |f'(x)|^{1 - \lambda}\, dx.$$ -/
theorem renyiDiv_ofReal_le_of_le_tradeoff {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : ℝ → ℝ} (hf : IsTradeoffFunction f)
    (hle : ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeoff P Q α)
    (hpos : ∀ α ∈ Ico (0 : ℝ) 1, 0 < f α) {lam : ℝ} (hlam : 1 < lam) :
    renyiDiv (ENNReal.ofReal lam) P Q ≤
      (((lam - 1)⁻¹ : ℝ) * ENNReal.log
        (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv f x| ^ (1 - lam))).toENNReal := by
  have hH := (hellingerIntegral_le_lintegral_deriv_of_le_tradeoff P Q hf hle hpos hlam).2.2
  rw [renyiDiv_ofReal (zero_lt_one.trans hlam) hlam.ne']
  refine EReal.toENNReal_le_toENNReal ?_
  exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hH)
    (EReal.coe_nonneg.mpr (inv_nonneg.mpr (sub_nonneg.mpr hlam.le)))

/-- Variant of `renyiDiv_ofReal_le_of_le_tradeoff` using the zero-infimum condition
`sInf {x ∈ Icc (0 : ℝ) 1 | f x = 0} = 1`. -/
theorem renyiDiv_ofReal_le_of_sInf_zero {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : ℝ → ℝ} (hf : IsTradeoffFunction f)
    (hle : ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeoff P Q α)
    (hsInf : sInf {x ∈ Icc (0 : ℝ) 1 | f x = 0} = 1) {lam : ℝ} (hlam : 1 < lam) :
    P ≪ Q ∧ (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), 0 < |deriv f x|) ∧
      renyiDiv (ENNReal.ofReal lam) P Q ≤
        (((lam - 1)⁻¹ : ℝ) * ENNReal.log
          (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv f x| ^ (1 - lam))).toENNReal := by
  have hpos : ∀ α ∈ Ico (0 : ℝ) 1, 0 < f α := (hf.sInf_zero_eq_one_iff).mp hsInf
  have hKM := hellingerIntegral_le_lintegral_deriv_of_le_tradeoff P Q hf hle hpos hlam
  exact ⟨hKM.1, hKM.2.1, renyiDiv_ofReal_le_of_le_tradeoff P Q hf hle hpos hlam⟩

end KaramataMajorization

/-! ### Conversion from $\mu$-GDP to Rényi differential privacy -/

section GaussianConversion

/-- Exact evaluation of the Gaussian tradeoff derivative integral: for every $\mu \ge 0$ and
$\lambda > 1$,
$$\int_0^1 |G_\mu'(x)|^{1 - \lambda}\, dx =
  \exp\!\left(\frac{\lambda(\lambda - 1)}{2}\mu^2\right).$$ -/
theorem lintegral_deriv_gaussianTradeoff_rpow {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 1 < lam) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv (gaussianTradeoff μ) x| ^ (1 - lam) =
      ENNReal.ofReal (Real.exp (lam * (lam - 1) * μ ^ 2 / 2)) := by
  have h_eq : ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (gaussianTradeoff μ) x = deriv (tradeoff (gaussianReal 0 1) (gaussianReal μ 1)) x := by
    intro x hx
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [tradeoff_gaussianReal_zero_one μ (Ioo_subset_Icc_self hy), abs_of_nonneg hμ]
  have h_lint :
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv (gaussianTradeoff μ) x| ^ (1 - lam) =
        ∫⁻ x in Ioo (0 : ℝ) 1,
          ENNReal.ofReal |deriv (tradeoff (gaussianReal 0 1) (gaussianReal μ 1)) x| ^ (1 - lam) :=
    setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [h_eq x hx]
  have hac : gaussianReal 0 1 ≪ gaussianReal μ 1 :=
    (gaussianReal_absolutelyContinuous 0 one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' μ one_ne_zero)
  rw [h_lint, ← hellingerIntegral_eq_lintegral_deriv_tradeoff _ _ hlam hac,
    hellingerIntegral_gaussianReal_of_pos 0 μ one_ne_zero one_ne_zero (zero_lt_one.trans hlam)
      (by norm_num)]
  congr 1
  have hsum : (1 - lam) * ((1 : ℝ≥0) : ℝ) + lam * ((1 : ℝ≥0) : ℝ) = 1 := by simp
  rw [hsum]
  simp only [NNReal.coe_one, Real.one_rpow, mul_one, Real.sqrt_one, div_one, zero_sub, neg_sq]
  ring_nf

/-- Pairwise Hellinger bound from $\mu$-GDP majorization: for $\mu \ge 0$ and $\lambda > 1$,
if $T(P, Q)(\alpha) \ge G_\mu(\alpha)$ on $[0, 1]$, then
$H_\lambda(P \Vert Q) \le \exp(\tfrac{1}{2}\lambda(\lambda - 1)\mu^2)$. -/
theorem hellingerIntegral_le_of_gaussianTradeoff_le {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 1 < lam)
    (hGDP : ∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeoff μ α ≤ tradeoff P Q α) :
    hellingerIntegral lam P Q ≤ ENNReal.ofReal (Real.exp (lam * (lam - 1) * μ ^ 2 / 2)) := by
  have hKM := hellingerIntegral_le_lintegral_deriv_of_le_tradeoff P Q
    (isTradeoffFunction_gaussianTradeoff hμ) hGDP
    (fun α hα ↦ gaussianTradeoff_pos_of_lt_one μ hα.2) hlam
  exact hKM.2.2.trans_eq (lintegral_deriv_gaussianTradeoff_rpow hμ hlam)

/-- **Pairwise $\mu$-GDP to Rényi divergence conversion ($\lambda > 1$)**: for probability
measures $P, Q$, $\mu \ge 0$, and $\lambda > 1$, if $T(P, Q)(\alpha) \ge G_\mu(\alpha)$ for all
$\alpha \in [0, 1]$, then $D_\lambda(P \Vert Q) \le \frac{1}{2}\mu^2 \lambda$. -/
theorem renyiDiv_ofReal_le_of_gaussianTradeoff_le {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 1 < lam)
    (hGDP : ∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeoff μ α ≤ tradeoff P Q α) :
    renyiDiv (ENNReal.ofReal lam) P Q ≤ ENNReal.ofReal (1 / 2 * μ ^ 2 * lam) := by
  have hKM := renyiDiv_ofReal_le_of_le_tradeoff P Q
    (isTradeoffFunction_gaussianTradeoff hμ) hGDP
    (fun α hα ↦ gaussianTradeoff_pos_of_lt_one μ hα.2) hlam
  rw [lintegral_deriv_gaussianTradeoff_rpow hμ hlam,
    ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_mul,
    EReal.real_coe_toENNReal] at hKM
  refine hKM.trans_eq (congrArg ENNReal.ofReal ?_)
  field_simp [sub_ne_zero.mpr hlam.ne']

/-- **Mechanism-level $\mu$-GDP to RDP conversion ($\lambda > 1$)**: every $\mu$-GDP probability
mechanism ($\mu \ge 0$) is $(\lambda, \frac{1}{2}\mu^2 \lambda)$-Rényi differentially private for
every order $\lambda > 1$. -/
theorem IsGDP.isRenyiDP {Z : Type*} {n : ℕ} {Y : Type*} [MeasurableSpace Y] {μ : ℝ}
    (hμ : 0 ≤ μ) {M : (Fin n → Z) → Measure Y} [∀ S, IsProbabilityMeasure (M S)]
    (hM : IsGDP μ M) {lam : ℝ} (hlam : 1 < lam) :
    IsRenyiDP (ENNReal.ofReal lam) (1 / 2 * μ ^ 2 * lam) M :=
  isRenyiDP_iff.mpr fun _ _ hAdj ↦
    renyiDiv_ofReal_le_of_gaussianTradeoff_le _ _ hμ hlam fun α hα ↦ (isGDP_iff.mp hM) hAdj α hα

/-- **Pairwise $\mu$-GDP to KL divergence conversion ($\lambda = 1$)**: if
$T(P, Q)(\alpha) \ge G_\mu(\alpha)$ on $[0, 1]$ with $\mu \ge 0$, then
$D_{\mathrm{KL}}(P \Vert Q) \le \frac{1}{2}\mu^2$. -/
theorem klDiv_le_of_gaussianTradeoff_le {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hGDP : ∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeoff μ α ≤ tradeoff P Q α) :
    klDiv P Q ≤ ENNReal.ofReal (1 / 2 * μ ^ 2) := by
  have h_le : ∀ n : ℕ, klDiv P Q ≤ ENNReal.ofReal (1 / 2 * μ ^ 2 * (1 + ((n : ℝ) + 1)⁻¹)) := by
    intro n
    let β : ℝ := 1 + ((n : ℝ) + 1)⁻¹
    have hβ : 1 < β := lt_add_of_pos_right 1 (by positivity)
    have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal β := by
      simpa using ENNReal.ofReal_le_ofReal hβ.le
    calc
      klDiv P Q = renyiDiv 1 P Q := (renyiDiv_one P Q).symm
      _ ≤ renyiDiv (ENNReal.ofReal β) P Q := renyiDiv_mono h1le
      _ ≤ ENNReal.ofReal (1 / 2 * μ ^ 2 * β) :=
        renyiDiv_ofReal_le_of_gaussianTradeoff_le P Q hμ hβ hGDP
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / 2 * μ ^ 2 * (1 + ((n : ℝ) + 1)⁻¹)))
      atTop (𝓝 (ENNReal.ofReal (1 / 2 * μ ^ 2))) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ ↦ 1 / 2 * μ ^ 2 * (1 + ((n : ℝ) + 1)⁻¹)) atTop
        (𝓝 (1 / 2 * μ ^ 2)) := by
      convert (tendsto_const_nhds.mul (tendsto_const_nhds.add h0) :
        Tendsto (fun n : ℕ ↦ (1 / 2 * μ ^ 2) * (1 + ((n : ℝ) + 1)⁻¹)) atTop
          (𝓝 ((1 / 2 * μ ^ 2) * (1 + 0)))) using 2
      ring
    exact (ENNReal.continuous_ofReal.tendsto (1 / 2 * μ ^ 2)).comp h1
  exact ge_of_tendsto hlim (Eventually.of_forall h_le)

/-- **Mechanism-level $\mu$-GDP to KL-RDP conversion ($\lambda = 1$)**: every $\mu$-GDP probability
mechanism ($\mu \ge 0$) satisfies $(1, \frac{1}{2}\mu^2)$-Rényi differential privacy. -/
theorem IsGDP.isRenyiDP_one {Z : Type*} {n : ℕ} {Y : Type*} [MeasurableSpace Y] {μ : ℝ}
    (hμ : 0 ≤ μ) {M : (Fin n → Z) → Measure Y} [∀ S, IsProbabilityMeasure (M S)]
    (hM : IsGDP μ M) :
    IsRenyiDP 1 (1 / 2 * μ ^ 2) M :=
  isRenyiDP_iff.mpr fun _ _ hAdj ↦ by
    rw [renyiDiv_one]
    exact klDiv_le_of_gaussianTradeoff_le _ _ hμ fun α hα ↦ (isGDP_iff.mp hM) hAdj α hα

end GaussianConversion

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Sharpness witness for GDP-to-RDP conversion**: for any nonzero noise scale $\sigma > 0$
and order $\lambda > 1$, the scalar Gaussian mechanism on `Fin 2 → Bool` satisfies
$(\lambda, \frac{1}{2}(\sigma^{-1})^2 \lambda)$-RDP via `IsGDP.isRenyiDP`, and attains exact
equality $D_\lambda(M(S) \Vert M(S')) = \frac{1}{2}(\sigma^{-1})^2 \lambda$ on adjacent Boolean
datasets. -/
theorem isRenyiDP_bool_gaussianScalar {σ lam : ℝ} (hσ : 0 < σ) (hlam : 1 < lam) :
    let q : (Fin 2 → Bool) → ℝ := fun S ↦ if S 0 then 1 else 0
    let M : (Fin 2 → Bool) → Measure ℝ := fun S ↦ gaussianReal (q S) (Real.toNNReal (σ ^ 2))
    IsRenyiDP (ENNReal.ofReal lam) (1 / 2 * (1 / σ) ^ 2 * lam) M ∧
      let S : Fin 2 → Bool := fun _ ↦ false
      let S' : Fin 2 → Bool := Function.update S 0 true
      renyiDiv (ENNReal.ofReal lam) (M S) (M S') = ENNReal.ofReal (1 / 2 * (1 / σ) ^ 2 * lam) := by
  intro q M
  have hGDP := isGDP_bool_gaussianScalar hσ
  have hM_eq : (fun S ↦ gaussianReal (q S) ⟨σ ^ 2, sq_nonneg σ⟩) = M := by
    funext S
    congr 1
    exact (Subtype.ext (Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ))).symm
  refine ⟨?_, ?_⟩
  · rw [← hM_eq]
    exact hGDP.isRenyiDP (div_nonneg zero_le_one hσ.le) hlam
  · intro S S'
    have hv : Real.toNNReal (σ ^ 2) ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
    rw [renyiDiv_gaussianReal_same_var (q S) (q S') hv (zero_lt_one.trans hlam)]
    congr 1
    have hq0 : q S = 0 := by simp [q, S]
    have hq1 : q S' = 1 := by simp [q, S']
    rw [hq0, hq1, Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)]
    field_simp [hσ.ne']
    ring

/-- **Boundary sharpness witness for absolute continuity**: the probability measures
$P = \frac{1}{2}\delta_{\mathrm{false}} + \frac{1}{2}\delta_{\mathrm{true}}$ and
$Q = \delta_{\mathrm{false}}$ on `Bool` satisfy $Q \ll P$ and $T(P, Q)(0) = 1 > 0$, yet
$T(P, Q)(1 / 2) = 0$, $P \not\ll Q$, and $H_2(P \Vert Q) = \infty$, showing that testing
positivity at $\alpha = 0$ alone is insufficient in
`absolutelyContinuous_iff_forall_tradeoff_pos`. -/
theorem exists_bool_tradeoff_zero_pos_not_ac :
    let P : Measure Bool :=
      ENNReal.ofReal (1 / 2) • Measure.dirac false + ENNReal.ofReal (1 / 2) • Measure.dirac true
    let Q : Measure Bool := Measure.dirac false
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      0 < tradeoff P Q 0 ∧ tradeoff P Q (1 / 2) = 0 ∧ ¬ P ≪ Q ∧
      hellingerIntegral 2 P Q = ∞ := by
  intro P Q
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hQ : IsProbabilityMeasure Q := inferInstance
  have hQP : Q ≪ P := Measure.AbsolutelyContinuous.mk fun s _ hPs ↦ by
    simp only [P, _root_.add_apply, _root_.smul_apply, smul_eq_mul, add_eq_zero,
      mul_eq_zero, ENNReal.ofReal_eq_zero] at hPs
    exact hPs.1.resolve_left (by norm_num)
  have hT0 : 0 < tradeoff P Q 0 := by
    rw [tradeoff_zero_eq_one_of_absolutelyContinuous hQP]
    exact zero_lt_one
  have hT_half : tradeoff P Q (1 / 2) = 0 := by
    refine le_antisymm ?_ (tradeoff_nonneg P Q (1 / 2))
    let φ : Bool → ℝ := ({false} : Set Bool).indicator 1
    have hφ : IsRandomizedTest φ := isRandomizedTest_indicator_one (MeasurableSet.singleton false)
    have hφP : testPower φ P ≤ 1 / 2 := by
      rw [testPower_indicator_one (MeasurableSet.singleton false)]
      simp only [P, measureReal_def, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (MeasurableSet.singleton false), mem_singleton_iff,
        indicator_of_mem, Bool.true_eq_false, indicator_of_notMem, not_false_eq_true,
        Pi.one_apply, mul_one, mul_zero, add_zero,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      rfl
    have hφQ : testPower φ Q = 1 := by
      dsimp only [φ]
      rw [testPower_indicator_one (MeasurableSet.singleton false)]
      simp [Q]
    linarith [tradeoff_le_one_sub_testPower P Q hφ hφP, hφQ]
  have hnot : ¬ P ≪ Q := fun hPQ ↦ by
    have hpos := (absolutelyContinuous_iff_forall_tradeoff_pos P Q).mp hPQ (1 / 2)
      ⟨by norm_num, by norm_num⟩
    linarith [hT_half, hpos]
  exact ⟨hP, hQ, hT0, hT_half, hnot,
    hellingerIntegral_of_one_lt_of_not_ac one_lt_two hnot⟩

end Witnesses

end PaperLib.InformationTheory
