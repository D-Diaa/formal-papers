module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PaperLib.Probability.JumpDirichletHeatKernel.DomainGeometry
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Half-Space Fractional Laplacian Identities for Power Functions

Establishes the exact 1D and $\mathbb{R}^d$ half-space fractional-Laplacian identities for
$t \mapsto t_+^p$ ($p \in (0, \alpha)$, $\alpha \in (0, 2)$):

1. `oneDimFractionalIntegrand` and `oneDimFractionalConst`: integrability on $(0, \infty)$,
   exact vanishing `oneDimFractionalConst α (α / 2) = 0` via the elementary antiderivative
   $u \mapsto -\frac{2}{\alpha} u^{-\alpha}(1 + u)^{\alpha/2}$ and substitution
   $u = v / (1 + v)$, and strict positivity `0 < oneDimFractionalConst α p` for
   $p \in (\alpha / 2, \alpha)$.
2. Orthogonal slice reduction in $\mathbb{R}^d$ ($d \ge 1$) via Householder reflection and
   `WithLp.volume_preserving_toLp`, yielding `halfSpace_fractional_eval` with explicit positive
   slice constant `sliceConst d α`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. One-Dimensional Fractional Integral for $t_+^p$ -/

section OneDimFractional

/-- The one-dimensional symmetric second-difference fractional integrand for $t \mapsto t_+^p$
evaluated at $t = 1$: $((1 + u)^p + (1 - u)_+^p - 2) u^{-1 - \alpha}$. -/
noncomputable def oneDimFractionalIntegrand (α p u : ℝ) : ℝ :=
  ((1 + u) ^ p + (max (1 - u) 0) ^ p - 2) * u ^ (-1 - α)

lemma oneDimFractionalIntegrand_def (α p u : ℝ) :
    oneDimFractionalIntegrand α p u =
      ((1 + u) ^ p + (max (1 - u) 0) ^ p - 2) * u ^ (-1 - α) := rfl

/-- The one-dimensional fractional constant
$I_1(\alpha, p) = \int_0^\infty ((1 + u)^p + (1 - u)_+^p - 2) u^{-1 - \alpha}\,du$. -/
noncomputable def oneDimFractionalConst (α p : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), oneDimFractionalIntegrand α p u

lemma oneDimFractionalConst_def (α p : ℝ) :
    oneDimFractionalConst α p = ∫ u in Ioi (0 : ℝ), oneDimFractionalIntegrand α p u := rfl

private lemma symm_rpow_second_diff_bound {p : ℝ} (_hp₀ : 0 < p) :
    ∃ M ≥ (0 : ℝ), ∀ u ∈ Ioc (0 : ℝ) (1 / 2 : ℝ),
      |(1 + u) ^ p + (1 - u) ^ p - 2| ≤ M * u ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ (1 + t) ^ p + (1 - t) ^ p - 2
  let g' : ℝ → ℝ := fun t ↦ p * ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1))
  let g'' : ℝ → ℝ := fun t ↦ p * (p - 1) * ((1 + t) ^ (p - 2) + (1 - t) ^ (p - 2))
  have hg'_deriv : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt g (g' t) t := fun t ht ↦ by
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ p) (p * (1 + t) ^ (p - 1)) t := by
      simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).rpow_const (p := p) (Or.inl h1.ne')
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ p) (-(p * (1 - t) ^ (p - 1))) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have h := hsub.rpow_const (p := p) (Or.inl h2.ne')
      convert h using 1; ring
    have htot := (hd1.add hd2).sub_const 2
    convert htot using 1; dsimp only [g']; ring
  have hg''_deriv : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt g' (g'' t) t := fun t ht ↦ by
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (p - 1))
        ((p - 1) * (1 + t) ^ (p - 2)) t := by
      have h := ((hasDerivAt_id t).const_add (1 : ℝ)).rpow_const (p := p - 1) (Or.inl h1.ne')
      simpa [show p - 1 - 1 = p - 2 by ring] using h
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (p - 1))
        (-((p - 1) * (1 - t) ^ (p - 2))) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have h := hsub.rpow_const (p := p - 1) (Or.inl h2.ne')
      convert h using 1; rw [show p - 1 - 1 = p - 2 by ring]; ring
    have htot := (hd1.sub hd2).const_mul p
    convert htot using 1; dsimp only [g'']; ring
  set B : ℝ := max ((1 / 2 : ℝ) ^ (p - 2)) ((2 : ℝ) ^ (p - 2))
  have hB_nn : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
  have hpow_le : ∀ x ∈ Icc (1 / 2 : ℝ) 2, x ^ (p - 2) ≤ B := fun x hx ↦ by
    rcases le_or_gt 0 (p - 2) with hge | hlt
    · exact (Real.rpow_le_rpow (by linarith [hx.1]) hx.2 hge).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1 hlt.le).trans (le_max_left _ _)
  set M : ℝ := |p * (p - 1)| * (2 * B)
  refine ⟨M, by positivity, fun u hu ↦ ?_⟩
  have hg''_bd : ∀ t ∈ Icc (0 : ℝ) u, ‖g'' t‖ ≤ M := fun t ht ↦ by
    have ht12 : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨ht.1, ht.2.trans hu.2⟩
    have h1 : (1 + t) ^ (p - 2) ≤ B :=
      hpow_le (1 + t) ⟨by linarith [ht12.1], by linarith [ht12.2]⟩
    have h2 : (1 - t) ^ (p - 2) ≤ B :=
      hpow_le (1 - t) ⟨by linarith [ht12.2], by linarith [ht12.1]⟩
    have hnn1 : 0 ≤ (1 + t) ^ (p - 2) := Real.rpow_nonneg (by linarith [ht12.1]) _
    have hnn2 : 0 ≤ (1 - t) ^ (p - 2) := Real.rpow_nonneg (by linarith [ht12.2]) _
    rw [Real.norm_eq_abs]
    dsimp only [g'', M]
    rw [abs_mul, abs_of_nonneg (add_nonneg hnn1 hnn2)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hg'_bd : ∀ t ∈ Icc (0 : ℝ) u, ‖g' t‖ ≤ M * u := fun t ht ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g') (f' := g'')
      (s := Icc (0 : ℝ) u)
      (fun x hx ↦ (hg''_deriv x ⟨hx.1, hx.2.trans hu.2⟩).hasDerivWithinAt)
      hg''_bd (convex_Icc 0 u) ⟨le_rfl, hu.1.le⟩ ht
    have hg'0 : g' 0 = 0 := by dsimp only [g']; simp
    rw [hg'0, sub_zero, sub_zero, Real.norm_of_nonneg ht.1] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
    (s := Icc (0 : ℝ) u)
    (fun x hx ↦ (hg'_deriv x ⟨hx.1, hx.2.trans hu.2⟩).hasDerivWithinAt)
    hg'_bd (convex_Icc 0 u) ⟨le_rfl, hu.1.le⟩ ⟨hu.1.le, le_rfl⟩
  have hg0 : g 0 = 0 := by
    dsimp only [g]; rw [add_zero, sub_zero, Real.one_rpow]; ring
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_of_nonneg hu.1.le] at hmvt2
  simpa only [sq, mul_assoc] using hmvt2

/-- Integrability of `oneDimFractionalIntegrand α p` on $(0, \infty)$ for
$0 < \alpha < 2$ and $0 < p < \alpha$. -/
theorem oneDimFractionalIntegrand_integrableOn {α p : ℝ} (_hα₀ : 0 < α) (hα₂ : α < 2)
    (hp₀ : 0 < p) (hpα : p < α) :
    IntegrableOn (oneDimFractionalIntegrand α p) (Ioi (0 : ℝ)) volume := by
  have hmeas : Measurable (oneDimFractionalIntegrand α p) := by
    unfold oneDimFractionalIntegrand
    have h1 : Measurable (fun u : ℝ ↦ (1 + u) ^ p) :=
      (measurable_const.add measurable_id).pow_const p
    have h2 : Measurable (fun u : ℝ ↦ (max (1 - u) 0) ^ p) :=
      ((measurable_const.sub measurable_id).max measurable_const).pow_const p
    have h3 : Measurable (fun u : ℝ ↦ u ^ (-1 - α)) := measurable_id.pow_const (-1 - α)
    exact ((h1.add h2).sub measurable_const).mul h3
  have hint1 : IntegrableOn (oneDimFractionalIntegrand α p) (Ioc (0 : ℝ) (1 / 2)) volume := by
    obtain ⟨M, hM, hbd⟩ := symm_rpow_second_diff_bound hp₀
    have hdom : IntegrableOn (fun u : ℝ ↦ M * u ^ (1 - α)) (Ioc (0 : ℝ) (1 / 2)) volume := by
      have hi : IntervalIntegrable (fun u : ℝ ↦ u ^ (1 - α)) volume 0 (1 / 2) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hi).const_mul M
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs]
    dsimp only [oneDimFractionalIntegrand]
    rw [max_eq_left (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u), abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hu.1.le _)]
    calc |(1 + u) ^ p + (1 - u) ^ p - 2| * u ^ (-1 - α)
        ≤ (M * u ^ 2) * u ^ (-1 - α) :=
          mul_le_mul_of_nonneg_right (hbd u hu) (Real.rpow_nonneg hu.1.le _)
      _ = M * (u ^ (2 : ℝ) * u ^ (-1 - α)) := by rw [Real.rpow_two]; ring
      _ = M * u ^ (1 - α) := by
          rw [← Real.rpow_add hu.1, show (2 : ℝ) + (-1 - α) = 1 - α by ring]
  have hint2 : IntegrableOn (oneDimFractionalIntegrand α p) (Ioc (1 / 2 : ℝ) 1) volume := by
    have hcont : ContinuousOn (oneDimFractionalIntegrand α p) (Icc (1 / 2 : ℝ) 1) := by
      unfold oneDimFractionalIntegrand
      refine ((((continuous_const.add continuous_id).continuousOn.rpow_const fun u hu ↦
          Or.inl (by dsimp; linarith [hu.1])).add
        (((continuous_const.sub continuous_id).max continuous_const).continuousOn.rpow_const
          fun _ _ ↦ Or.inr hp₀.le)).sub continuousOn_const).mul
        (continuousOn_id.rpow_const fun u hu ↦ Or.inl (by dsimp; linarith [hu.1]))
    exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hint3 : IntegrableOn (oneDimFractionalIntegrand α p) (Ioi (1 : ℝ)) volume := by
    have hdom : IntegrableOn (fun u : ℝ ↦ ((2 : ℝ) ^ p + 2) * u ^ (p - 1 - α))
        (Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_eq_abs]
    dsimp only [oneDimFractionalIntegrand]
    rw [max_eq_right (by linarith [hu.out] : 1 - u ≤ 0), Real.zero_rpow hp₀.ne', add_zero,
      abs_mul, abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
    have h1u : (1 + u) ^ p ≤ (2 : ℝ) ^ p * u ^ p := by
      rw [← Real.mul_rpow (by norm_num) hu_pos.le]
      exact Real.rpow_le_rpow (by linarith) (by linarith [hu.out]) hp₀.le
    have habs : |(1 + u) ^ p - 2| ≤ ((2 : ℝ) ^ p + 2) * u ^ p := by
      have hup1 : 1 ≤ u ^ p := Real.one_le_rpow hu.out.le hp₀.le
      have hnn : 0 ≤ (1 + u) ^ p := Real.rpow_nonneg (by linarith) p
      rw [abs_le]; constructor <;> nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p]
    calc |(1 + u) ^ p - 2| * u ^ (-1 - α)
        ≤ (((2 : ℝ) ^ p + 2) * u ^ p) * u ^ (-1 - α) :=
          mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg hu_pos.le _)
      _ = ((2 : ℝ) ^ p + 2) * (u ^ p * u ^ (-1 - α)) := by ring
      _ = ((2 : ℝ) ^ p + 2) * u ^ (p - 1 - α) := by
          rw [← Real.rpow_add hu_pos, show p + (-1 - α) = p - 1 - α by ring]
  have hunion : Ioi (0 : ℝ) = (Ioc (0 : ℝ) (1 / 2) ∪ Ioc (1 / 2) 1) ∪ Ioi 1 := by
    ext u; simp only [mem_Ioi, mem_Ioc, mem_union]
    constructor
    · intro h
      by_cases h1 : u ≤ 1 / 2
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · by_cases h2 : u ≤ 1
        · exact Or.inl (Or.inr ⟨lt_of_not_ge h1, h2⟩)
        · exact Or.inr (lt_of_not_ge h2)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | h) <;> linarith
  rw [hunion]
  exact (hint1.union hint2).union hint3

/-- Substitution $u = v / (1 + v)$ transforming $\int_\varepsilon^1 (1 - u)^p u^{-1 - \alpha}\,du$
into $\int_{\varepsilon / (1 - \varepsilon)}^\infty
(1 + v)^{\alpha - 1 - p} v^{-1 - \alpha}\,dv$. -/
private lemma integral_Ioo_one_sub_rpow_eq_Ioi {α p ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∫ u in Ioo ε 1, (1 - u) ^ p * u ^ (-1 - α) =
      ∫ v in Ioi (ε / (1 - ε)), (1 + v) ^ (α - 1 - p) * v ^ (-1 - α) := by
  let f : ℝ → ℝ := fun v ↦ v / (1 + v)
  let s : Set ℝ := Ioi (ε / (1 - ε))
  have hs_pos : ∀ v ∈ s, 0 < v := fun v hv ↦ lt_trans (div_pos hε₀ (sub_pos.mpr hε₁)) hv
  have hf_img : f '' s = Ioo ε 1 := by
    ext u
    simp only [mem_image, mem_Ioi, mem_Ioo, s, f]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv_pos : 0 < v := lt_trans (div_pos hε₀ (sub_pos.mpr hε₁)) hv
      have h1v : 0 < 1 + v := by linarith
      refine ⟨?_, (div_lt_one h1v).mpr (by linarith)⟩
      rw [lt_div_iff₀ h1v]
      have h1 : ε < v * (1 - ε) := (div_lt_iff₀ (sub_pos.mpr hε₁)).mp hv
      linarith
    · rintro ⟨huε, hu1⟩
      have h1u : 0 < 1 - u := sub_pos.mpr hu1
      refine ⟨u / (1 - u), ?_, ?_⟩
      · rw [div_lt_div_iff₀ (sub_pos.mpr hε₁) h1u]; nlinarith
      · field_simp [h1u.ne']; ring
  have hf_deriv : ∀ v ∈ s, HasDerivWithinAt f ((1 + v) ^ (-2 : ℤ)) s v := fun v hv ↦ by
    have h1v : 1 + v ≠ 0 := (by linarith [hs_pos v hv] : 0 < 1 + v).ne'
    have hd : HasDerivAt f ((1 * (1 + v) - v * 1) / (1 + v) ^ 2) v :=
      (hasDerivAt_id v).div ((hasDerivAt_id v).const_add 1) h1v
    have heq : (1 * (1 + v) - v * 1) / (1 + v) ^ 2 = (1 + v) ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_ofNat]; field_simp [h1v]; ring
    rw [heq] at hd
    exact hd.hasDerivWithinAt
  have hf_inj : InjOn f s := fun v₁ hv₁ v₂ hv₂ heq ↦ by
    dsimp only [f] at heq
    have h1 : 0 < 1 + v₁ := by linarith [hs_pos v₁ hv₁]
    have h2 : 0 < 1 + v₂ := by linarith [hs_pos v₂ hv₂]
    have hmul : v₁ * (1 + v₂) = v₂ * (1 + v₁) := by
      rwa [div_eq_div_iff h1.ne' h2.ne'] at heq
    linarith
  rw [← hf_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf_deriv hf_inj]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  have hv_pos : 0 < v := hs_pos v hv
  have h1v : 0 < 1 + v := by linarith
  have h1sub : 1 - f v = (1 + v)⁻¹ := by dsimp only [f]; field_simp [h1v.ne']; ring
  rw [smul_eq_mul, abs_of_nonneg (zpow_nonneg h1v.le (-2 : ℤ)), h1sub]
  dsimp only [f]
  rw [Real.inv_rpow h1v.le, Real.div_rpow hv_pos.le h1v.le,
    div_eq_mul_inv (v ^ (-1 - α)), ← Real.rpow_neg h1v.le, ← Real.rpow_neg h1v.le,
    ← Real.rpow_intCast (1 + v) (-2 : ℤ)]
  push_cast
  have hcomb : (1 + v) ^ (-2 : ℝ) * ((1 + v) ^ (-p) * (v ^ (-1 - α) * (1 + v) ^ (-(-1 - α)))) =
      ((1 + v) ^ (-2 : ℝ) * (1 + v) ^ (-p) * (1 + v) ^ (-(-1 - α))) * v ^ (-1 - α) := by ring
  rw [hcomb, ← Real.rpow_add h1v, ← Real.rpow_add h1v,
    show (-2 : ℝ) + -p + -(-1 - α) = α - 1 - p by ring]

/-- Convergence of the truncated 1D integral $\int_\varepsilon^\infty \to I_1(\alpha, p)$ as
$\varepsilon \downarrow 0$. -/
private lemma tendsto_integral_Ioi_oneDimFractional {α p : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hp₀ : 0 < p) (hpα : p < α) :
    Tendsto (fun ε : ℝ ↦ ∫ u in Ioi ε, oneDimFractionalIntegrand α p u)
      (nhdsWithin 0 (Ioi 0)) (nhds (oneDimFractionalConst α p)) := by
  have hint := oneDimFractionalIntegrand_integrableOn hα₀ hα₂ hp₀ hpα
  have hrew : ∀ ε > (0 : ℝ), ∫ u in Ioi ε, oneDimFractionalIntegrand α p u =
      ∫ u in Ioi (0 : ℝ), (Ioi ε).indicator (oneDimFractionalIntegrand α p) u :=
    fun ε hε ↦ by
      rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hε.le]
  refine (tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ ‖oneDimFractionalIntegrand α p u‖)
    (eventually_of_mem self_mem_nhdsWithin fun ε _ ↦
      hint.1.indicator measurableSet_Ioi)
    (eventually_of_mem self_mem_nhdsWithin fun ε _ ↦ ae_of_all _ fun u ↦ by
      by_cases hu : u ∈ Ioi ε
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu, norm_zero]; exact norm_nonneg _)
    hint.norm
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu ↦ ?_))).congr'
    (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ (hrew ε hε).symm)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hu.out] with ε hε
  exact (Set.indicator_of_mem hε.2 _).symm

/-- Exact antiderivative evaluation for $p = \alpha / 2$:
$\int_\varepsilon^\infty ((1 + u)^{\alpha/2} + (1 + u)^{\alpha/2 - 1}) u^{-1 - \alpha}\,du
= \frac{2}{\alpha} \varepsilon^{-\alpha} (1 + \varepsilon)^{\alpha/2}$. -/
private lemma integral_Ioi_half_sum_eq {α ε : ℝ} (hα₀ : 0 < α) (hε₀ : 0 < ε) :
    ∫ u in Ioi ε, ((1 + u) ^ (α / 2) + (1 + u) ^ (α / 2 - 1)) * u ^ (-1 - α) =
      (2 / α) * ε ^ (-α) * (1 + ε) ^ (α / 2) := by
  let F : ℝ → ℝ := fun u ↦ -(2 / α) * u ^ (-α) * (1 + u) ^ (α / 2)
  let f : ℝ → ℝ := fun u ↦ ((1 + u) ^ (α / 2) + (1 + u) ^ (α / 2 - 1)) * u ^ (-1 - α)
  have hderiv : ∀ u ∈ Ici ε, HasDerivAt F (f u) u := fun u hu ↦ by
    have hu_pos : 0 < u := lt_of_lt_of_le hε₀ hu
    have h1u : 0 < 1 + u := by linarith
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (-α)) ((-α) * u ^ (-α - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (α / 2))
        ((α / 2) * (1 + u) ^ (α / 2 - 1)) u := by
      simpa using ((hasDerivAt_id u).const_add (1 : ℝ)).rpow_const (p := α / 2) (Or.inl h1u.ne')
    have hmul := (hd1.const_mul (-(2 / α))).mul hd2
    convert hmul using 1
    dsimp only [f]
    have hpow1 : (1 + u) ^ (α / 2) = (1 + u) ^ (α / 2 - 1) * (1 + u) := by
      rw [← Real.rpow_add_one h1u.ne', show α / 2 - 1 + 1 = α / 2 by ring]
    have hpow2 : u ^ (-α) = u ^ (-1 - α) * u := by
      rw [← Real.rpow_add_one hu_pos.ne', show -1 - α + 1 = -α by ring]
    rw [show -α - 1 = -1 - α by ring, hpow1, hpow2]
    field_simp [hα₀.ne']; ring
  have hint : IntegrableOn f (Ioi ε) volume := by
    have hcont : ContinuousOn f (Ioi ε) := by
      dsimp only [f]
      refine ((((continuous_const.add continuous_id).continuousOn.rpow_const fun u hu ↦
          Or.inl (by dsimp; linarith [hε₀.trans hu.out])).add
        ((continuous_const.add continuous_id).continuousOn.rpow_const fun u hu ↦
          Or.inl (by dsimp; linarith [hε₀.trans hu.out]))).mul
        (continuousOn_id.rpow_const fun u hu ↦ Or.inl (hε₀.trans hu.out).ne'))
    have hC : IntegrableOn (fun u : ℝ ↦ (2 * (1 + ε⁻¹) ^ (α / 2)) * u ^ (-1 - α / 2))
        (Ioi ε) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hε₀).const_mul _
    refine hC.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hε₀.trans hu.out
    have h1u : 0 < 1 + u := by linarith
    have hnn1 : 0 ≤ (1 + u) ^ (α / 2) := Real.rpow_nonneg h1u.le _
    have hnn2 : 0 ≤ (1 + u) ^ (α / 2 - 1) := Real.rpow_nonneg h1u.le _
    rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg hnn1 hnn2) (Real.rpow_nonneg hu_pos.le _))]
    have hle2 : (1 + u) ^ (α / 2 - 1) ≤ (1 + u) ^ (α / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h1u_le : 1 + u ≤ (1 + ε⁻¹) * u := by
      have h1 : 1 ≤ ε⁻¹ * u := by
        rw [inv_mul_eq_div, one_le_div hε₀]; exact hu.out.le
      linarith
    have hpow_le : (1 + u) ^ (α / 2) ≤ (1 + ε⁻¹) ^ (α / 2) * u ^ (α / 2) := by
      rw [← Real.mul_rpow (by positivity) hu_pos.le]
      exact Real.rpow_le_rpow h1u.le h1u_le (by positivity)
    calc ((1 + u) ^ (α / 2) + (1 + u) ^ (α / 2 - 1)) * u ^ (-1 - α)
        ≤ (2 * ((1 + ε⁻¹) ^ (α / 2) * u ^ (α / 2))) * u ^ (-1 - α) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hu_pos.le _)
      _ = (2 * (1 + ε⁻¹) ^ (α / 2)) * (u ^ (α / 2) * u ^ (-1 - α)) := by ring
      _ = (2 * (1 + ε⁻¹) ^ (α / 2)) * u ^ (-1 - α / 2) := by
          rw [← Real.rpow_add hu_pos, show α / 2 + (-1 - α) = -1 - α / 2 by ring]
  have hlim : Tendsto F atTop (nhds 0) := by
    have hbound : Tendsto (fun u : ℝ ↦ (2 / α) * (2 : ℝ) ^ (α / 2) * u ^ (-(α / 2)))
        atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop (half_pos hα₀)).const_mul
        ((2 / α) * (2 : ℝ) ^ (α / 2))
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu_pos : 0 < u := zero_lt_one.trans_le hu
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_pos (div_pos two_pos hα₀), abs_of_pos (Real.rpow_pos_of_pos hu_pos _),
      abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 1 + u) _)]
    have h1u : (1 + u) ^ (α / 2) ≤ (2 : ℝ) ^ (α / 2) * u ^ (α / 2) := by
      rw [← Real.mul_rpow (by norm_num) hu_pos.le]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
    calc (2 / α) * u ^ (-α) * (1 + u) ^ (α / 2)
        ≤ (2 / α) * u ^ (-α) * ((2 : ℝ) ^ (α / 2) * u ^ (α / 2)) :=
          mul_le_mul_of_nonneg_left h1u (by positivity)
      _ = (2 / α) * (2 : ℝ) ^ (α / 2) * (u ^ (-α) * u ^ (α / 2)) := by ring
      _ = (2 / α) * (2 : ℝ) ^ (α / 2) * u ^ (-(α / 2)) := by
          rw [← Real.rpow_add hu_pos, show -α + α / 2 = -(α / 2) by ring]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  rw [zero_sub] at hftc
  simpa only [F, neg_mul, neg_neg] using hftc

/-- Decomposition of the truncated 1D integral for any $p \in (0, \alpha)$ and
$\varepsilon \in (0, 1)$. -/
private lemma integral_Ioi_oneDimFractional_decomp {α p ε : ℝ} (hα₀ : 0 < α)
    (hp₀ : 0 < p) (hpα : p < α) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∫ u in Ioi ε, oneDimFractionalIntegrand α p u =
      (∫ u in Ioi ε, ((1 + u) ^ p + (1 + u) ^ (α - 1 - p)) * u ^ (-1 - α)) -
        (∫ v in Ioc ε (ε / (1 - ε)), (1 + v) ^ (α - 1 - p) * v ^ (-1 - α)) -
        (2 / α) * ε ^ (-α) := by
  have hint_plus : IntegrableOn (fun u : ℝ ↦ (1 + u) ^ p * u ^ (-1 - α)) (Ioi ε) volume := by
    have hcont : ContinuousOn (fun u : ℝ ↦ (1 + u) ^ p * u ^ (-1 - α)) (Ioi ε) :=
      ((continuous_const.add continuous_id).continuousOn.rpow_const fun u hu ↦
        Or.inl (by dsimp; linarith [hε₀.trans hu.out])).mul
        (continuousOn_id.rpow_const fun u hu ↦ Or.inl (hε₀.trans hu.out).ne')
    refine ((integrableOn_Ioi_rpow_of_lt (a := p - 1 - α) (by linarith) hε₀).const_mul
      ((1 + ε⁻¹) ^ p)).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hε₀.trans hu.out
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg hu_pos.le _))]
    have h1u : 1 + u ≤ (1 + ε⁻¹) * u := by
      have : 1 ≤ ε⁻¹ * u := by rw [inv_mul_eq_div, one_le_div hε₀]; exact hu.out.le
      linarith
    calc (1 + u) ^ p * u ^ (-1 - α)
        ≤ ((1 + ε⁻¹) ^ p * u ^ p) * u ^ (-1 - α) :=
          mul_le_mul_of_nonneg_right
            (by rw [← Real.mul_rpow (by positivity) hu_pos.le]
                exact Real.rpow_le_rpow (by linarith) h1u hp₀.le)
            (Real.rpow_nonneg hu_pos.le _)
      _ = (1 + ε⁻¹) ^ p * (u ^ p * u ^ (-1 - α)) := by ring
      _ = (1 + ε⁻¹) ^ p * u ^ (p - 1 - α) := by
          rw [← Real.rpow_add hu_pos, show p + (-1 - α) = p - 1 - α by ring]
  have hint_dual : IntegrableOn (fun u : ℝ ↦ (1 + u) ^ (α - 1 - p) * u ^ (-1 - α))
      (Ioi ε) volume := by
    have hcont : ContinuousOn (fun u : ℝ ↦ (1 + u) ^ (α - 1 - p) * u ^ (-1 - α)) (Ioi ε) :=
      ((continuous_const.add continuous_id).continuousOn.rpow_const fun u hu ↦
        Or.inl (by dsimp; linarith [hε₀.trans hu.out])).mul
        (continuousOn_id.rpow_const fun u hu ↦ Or.inl (hε₀.trans hu.out).ne')
    have hexp_lt : max (α - 1 - p) 0 - 1 - α < -1 := by
      rcases le_or_gt (α - 1 - p) 0 with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h.le]] <;>
        linarith
    refine ((integrableOn_Ioi_rpow_of_lt hexp_lt hε₀).const_mul
      ((1 + ε⁻¹) ^ max (α - 1 - p) 0)).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hε₀.trans hu.out
    have h1u_ge : 1 ≤ 1 + u := by linarith
    have h1u : 1 + u ≤ (1 + ε⁻¹) * u := by
      have : 1 ≤ ε⁻¹ * u := by rw [inv_mul_eq_div, one_le_div hε₀]; exact hu.out.le
      linarith
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg hu_pos.le _))]
    have h1 : (1 + u) ^ (α - 1 - p) ≤ (1 + u) ^ max (α - 1 - p) 0 :=
      Real.rpow_le_rpow_of_exponent_le h1u_ge (le_max_left _ _)
    have h2 : (1 + u) ^ max (α - 1 - p) 0 ≤
        (1 + ε⁻¹) ^ max (α - 1 - p) 0 * u ^ max (α - 1 - p) 0 := by
      rw [← Real.mul_rpow (by positivity) hu_pos.le]
      exact Real.rpow_le_rpow (by linarith) h1u (le_max_right _ _)
    calc (1 + u) ^ (α - 1 - p) * u ^ (-1 - α)
        ≤ ((1 + ε⁻¹) ^ max (α - 1 - p) 0 * u ^ max (α - 1 - p) 0) * u ^ (-1 - α) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg hu_pos.le _)
      _ = (1 + ε⁻¹) ^ max (α - 1 - p) 0 * (u ^ max (α - 1 - p) 0 * u ^ (-1 - α)) := by ring
      _ = (1 + ε⁻¹) ^ max (α - 1 - p) 0 * u ^ (max (α - 1 - p) 0 - 1 - α) := by
          rw [← Real.rpow_add hu_pos,
            show max (α - 1 - p) 0 + (-1 - α) = max (α - 1 - p) 0 - 1 - α by ring]
  have hint_max : IntegrableOn (fun u : ℝ ↦ (max (1 - u) 0) ^ p * u ^ (-1 - α))
      (Ioi ε) volume := by
    have hcont : ContinuousOn (fun u : ℝ ↦ (max (1 - u) 0) ^ p * u ^ (-1 - α)) (Icc ε 1) :=
      (((continuous_const.sub continuous_id).max continuous_const).continuousOn.rpow_const
        fun _ _ ↦ Or.inr hp₀.le).mul
        (continuousOn_id.rpow_const fun u hu ↦ Or.inl (by dsimp; linarith [hu.1]))
    have h1 : IntegrableOn (fun u : ℝ ↦ (max (1 - u) 0) ^ p * u ^ (-1 - α))
        (Ioc ε 1) volume :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun u : ℝ ↦ (max (1 - u) 0) ^ p * u ^ (-1 - α))
        (Ioi 1) volume := by
      refine (integrableOn_zero (s := Ioi (1 : ℝ)) (μ := volume)).congr_fun (fun u hu ↦ ?_)
        measurableSet_Ioi
      rw [max_eq_right (by linarith [hu.out] : 1 - u ≤ 0), Real.zero_rpow hp₀.ne', zero_mul]
    rw [← Ioc_union_Ioi_eq_Ioi hε₁.le]
    exact h1.union h2
  have hint_two : IntegrableOn (fun u : ℝ ↦ (2 : ℝ) * u ^ (-1 - α)) (Ioi ε) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hε₀).const_mul 2
  have hsplit_eq : ∀ u : ℝ, oneDimFractionalIntegrand α p u =
      (1 + u) ^ p * u ^ (-1 - α) + (max (1 - u) 0) ^ p * u ^ (-1 - α) -
        2 * u ^ (-1 - α) := fun u ↦ by
    dsimp only [oneDimFractionalIntegrand]; ring
  have hsum_int : IntegrableOn
      (fun u : ℝ ↦ (1 + u) ^ p * u ^ (-1 - α) + (max (1 - u) 0) ^ p * u ^ (-1 - α))
      (Ioi ε) volume := hint_plus.add hint_max
  have h1 : ∫ u in Ioi ε, oneDimFractionalIntegrand α p u =
      (∫ u in Ioi ε, (1 + u) ^ p * u ^ (-1 - α)) +
        (∫ u in Ioi ε, (max (1 - u) 0) ^ p * u ^ (-1 - α)) -
        ∫ u in Ioi ε, 2 * u ^ (-1 - α) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ hsplit_eq u,
      integral_sub hsum_int hint_two, integral_add hint_plus hint_max]
  have h2 : ∫ u in Ioi ε, (max (1 - u) 0) ^ p * u ^ (-1 - α) =
      ∫ u in Ioo ε 1, (1 - u) ^ p * u ^ (-1 - α) := by
    rw [← Ioc_union_Ioi_eq_Ioi hε₁.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_max.mono_set (Ioc_subset_Ioi_self)) (hint_max.mono_set (Ioi_subset_Ioi hε₁.le))]
    have hzero : ∫ u in Ioi (1 : ℝ), (max (1 - u) 0) ^ p * u ^ (-1 - α) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      rw [max_eq_right (by linarith [hu.out] : 1 - u ≤ 0), Real.zero_rpow hp₀.ne', zero_mul]
    rw [hzero, add_zero, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [max_eq_left (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)]
  have h3 : ∫ u in Ioi ε, (2 : ℝ) * u ^ (-1 - α) = (2 / α) * ε ^ (-α) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hε₀]
    rw [show -1 - α + 1 = -α by ring]; field_simp [hα₀.ne']
  have hε_lt : ε < ε / (1 - ε) := by
    rw [lt_div_iff₀ (sub_pos.mpr hε₁)]; nlinarith
  have h4 : ∫ v in Ioi (ε / (1 - ε)), (1 + v) ^ (α - 1 - p) * v ^ (-1 - α) =
      (∫ v in Ioi ε, (1 + v) ^ (α - 1 - p) * v ^ (-1 - α)) -
        ∫ v in Ioc ε (ε / (1 - ε)), (1 + v) ^ (α - 1 - p) * v ^ (-1 - α) := by
    have hun := setIntegral_union (μ := volume) Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_dual.mono_set Ioc_subset_Ioi_self) (hint_dual.mono_set (Ioi_subset_Ioi hε_lt.le))
    rw [Ioc_union_Ioi_eq_Ioi hε_lt.le] at hun
    linarith
  have h5 : (∫ u in Ioi ε, (1 + u) ^ p * u ^ (-1 - α)) +
      (∫ u in Ioi ε, (1 + u) ^ (α - 1 - p) * u ^ (-1 - α)) =
      ∫ u in Ioi ε, ((1 + u) ^ p + (1 + u) ^ (α - 1 - p)) * u ^ (-1 - α) := by
    rw [← integral_add hint_plus hint_dual]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
  rw [h1, h2, h3, integral_Ioo_one_sub_rpow_eq_Ioi hε₀ hε₁, h4]
  linarith

/-- **Exact vanishing of the half-exponent 1D fractional constant**:
$I_1(\alpha, \alpha / 2) = 0$ for every $\alpha \in (0, 2)$. -/
theorem oneDimFractionalConst_half_eq_zero {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    oneDimFractionalConst α (α / 2) = 0 := by
  have hlim := tendsto_integral_Ioi_oneDimFractional hα₀ hα₂ (half_pos hα₀) (by linarith)
  -- Show the truncated integral tends to `0` as `ε → 0⁺` via an `O(ε^(2 - α))` bound.
  have hlim0 : Tendsto (fun ε : ℝ ↦ ∫ u in Ioi ε, oneDimFractionalIntegrand α (α / 2) u)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    -- Elementary Taylor bound on `(1 + t)^q - 1` for `t ∈ [0, 1/2]`.
    have h_rpow_lin : ∀ (q : ℝ), ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) (1 / 2 : ℝ),
        |(1 + t) ^ q - 1| ≤ C * t := fun q ↦ by
      set B := max ((1 : ℝ) ^ (q - 1)) ((3 / 2 : ℝ) ^ (q - 1))
      refine ⟨|q| * B, by positivity, fun t ht ↦ ?_⟩
      have hd : ∀ x ∈ Icc (0 : ℝ) t,
          HasDerivWithinAt (fun s : ℝ ↦ (1 + s) ^ q) (q * (1 + x) ^ (q - 1)) (Icc 0 t) x :=
        fun x hx ↦ by
          have := (((hasDerivAt_id x).const_add 1).rpow_const
            (Or.inl (by linarith [hx.1] : (1 + x) ≠ 0)) (p := q))
          simpa using this.hasDerivWithinAt
      have hbd : ∀ x ∈ Icc (0 : ℝ) t, ‖q * (1 + x) ^ (q - 1)‖ ≤ |q| * B :=
        fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.1]) _)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rcases le_or_gt 0 (q - 1) with hge | hlt
        · exact (Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hx.2, ht.2]) hge).trans
            (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [hx.1]) hlt.le).trans
            (le_max_left _ _)
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
        (convex_Icc 0 t) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
      simpa [Real.norm_eq_abs, Real.norm_of_nonneg ht.1] using hmvt
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := h_rpow_lin (α / 2 - 1)
    obtain ⟨C₂, hC₂_nn, hC₂⟩ := h_rpow_lin (1 + α)
    have h_quad : ∀ ε ∈ Ioo (0 : ℝ) (1 / 4 : ℝ),
        |(2 / α) * ε ^ (-α) * ((1 + ε) ^ (α / 2) - 1) - ε ^ (1 - α)| ≤
          C₁ * ε ^ (2 - α) := fun ε hε ↦ by
      let h : ℝ → ℝ := fun t ↦ (1 + t) ^ (α / 2) - 1 - (α / 2) * t
      have hd : ∀ x ∈ Icc (0 : ℝ) ε,
          HasDerivWithinAt h ((α / 2) * ((1 + x) ^ (α / 2 - 1) - 1)) (Icc 0 ε) x :=
        fun x hx ↦ by
          have h1 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (α / 2))
              ((α / 2) * (1 + x) ^ (α / 2 - 1)) x := by
            simpa using ((hasDerivAt_id x).const_add (1 : ℝ)).rpow_const
              (Or.inl (by linarith [hx.1] : (1 + x) ≠ 0)) (p := α / 2)
          have h2 : HasDerivAt (fun s : ℝ ↦ (α / 2) * s) (α / 2) x := by
            simpa using (hasDerivAt_id x).const_mul (α / 2)
          have htot := (h1.sub_const 1).sub h2
          convert htot.hasDerivWithinAt using 1; ring
      have hbd : ∀ x ∈ Icc (0 : ℝ) ε,
          ‖(α / 2) * ((1 + x) ^ (α / 2 - 1) - 1)‖ ≤ (α / 2) * C₁ * ε := fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hα₀), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((hC₁ x ⟨hx.1, hx.2.trans (by linarith [hε.2])⟩).trans
            (mul_le_mul_of_nonneg_left hx.2 hC₁_nn)) (half_pos hα₀).le
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
        (convex_Icc 0 ε) ⟨le_rfl, hε.1.le⟩ ⟨hε.1.le, le_rfl⟩
      have hh0 : h 0 = 0 := by dsimp only [h]; simp
      rw [hh0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_of_nonneg hε.1.le] at hmvt
      have hrew : (2 / α) * ε ^ (-α) * ((1 + ε) ^ (α / 2) - 1) - ε ^ (1 - α) =
          (2 / α) * ε ^ (-α) * h ε := by
        dsimp only [h]
        have h1 : ε ^ (1 - α) = ε ^ (-α) * ε := by
          rw [← Real.rpow_add_one hε.1.ne', show -α + 1 = 1 - α by ring]
        rw [h1]; field_simp [hα₀.ne']
      rw [hrew, abs_mul,
        abs_of_pos (mul_pos (div_pos two_pos hα₀) (Real.rpow_pos_of_pos hε.1 _))]
      calc (2 / α) * ε ^ (-α) * |h ε|
          ≤ (2 / α) * ε ^ (-α) * ((α / 2) * C₁ * ε * ε) :=
            mul_le_mul_of_nonneg_left hmvt
              (mul_nonneg (div_nonneg two_pos.le hα₀.le) (Real.rpow_nonneg hε.1.le _))
        _ = C₁ * (ε ^ (-α) * ε ^ (2 : ℝ)) := by
            rw [Real.rpow_two]; field_simp [hα₀.ne']
        _ = C₁ * ε ^ (2 - α) := by
            rw [← Real.rpow_add hε.1, show -α + 2 = 2 - α by ring]
    have h_gap : ∀ ε ∈ Ioo (0 : ℝ) (1 / 4 : ℝ),
        |(∫ v in Ioc ε (ε / (1 - ε)), (1 + v) ^ (α / 2 - 1) * v ^ (-1 - α)) -
          ε ^ (1 - α)| ≤ (2 + 2 * C₁ + 2 * C₂) * ε ^ (2 - α) := fun ε hε ↦ by
      have h1ε : 0 < 1 - ε := by linarith [hε.2]
      have hε_lt : ε < ε / (1 - ε) := by rw [lt_div_iff₀ h1ε]; nlinarith [hε.1, hε.2]
      have hcont : ContinuousOn (fun v : ℝ ↦ (1 + v) ^ (α / 2 - 1) * v ^ (-1 - α))
          (Icc ε (ε / (1 - ε))) :=
        ((continuous_const.add continuous_id).continuousOn.rpow_const fun v hv ↦
          Or.inl (by dsimp; linarith [hε.1, hv.1])).mul
          (continuousOn_id.rpow_const fun v hv ↦ Or.inl (by dsimp; linarith [hε.1, hv.1]))
      have hint_g : IntegrableOn (fun v : ℝ ↦ (1 + v) ^ (α / 2 - 1) * v ^ (-1 - α))
          (Ioc ε (ε / (1 - ε))) volume :=
        hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hvol : volume.real (Ioc ε (ε / (1 - ε))) = ε ^ 2 / (1 - ε) := by
        rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hε_lt.le)]
        field_simp [h1ε.ne']; ring
      have hup : ∫ v in Ioc ε (ε / (1 - ε)), (1 + v) ^ (α / 2 - 1) * v ^ (-1 - α) ≤
          ε ^ (1 - α) + 2 * ε ^ (2 - α) := by
        have h1 := setIntegral_mono_on hint_g (integrableOn_const (by simp)) measurableSet_Ioc
          (fun v hv ↦ show (1 + v) ^ (α / 2 - 1) * v ^ (-1 - α) ≤ ε ^ (-1 - α) by
            have h1v : (1 + v) ^ (α / 2 - 1) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hε.1, hv.1]) (by linarith)
            have hv_le : v ^ (-1 - α) ≤ ε ^ (-1 - α) :=
              Real.rpow_le_rpow_of_nonpos hε.1 hv.1.le (by linarith)
            exact (mul_le_of_le_one_left (Real.rpow_nonneg (hε.1.trans hv.1).le _) h1v).trans
              hv_le)
        rw [setIntegral_const, smul_eq_mul, hvol] at h1
        have h2 : ε ^ 2 / (1 - ε) * ε ^ (-1 - α) = ε ^ (1 - α) / (1 - ε) := by
          rw [div_mul_eq_mul_div, ← Real.rpow_two, ← Real.rpow_add hε.1,
            show (2 : ℝ) + (-1 - α) = 1 - α by ring]
        rw [h2] at h1
        have h3 : ε ^ (1 - α) / (1 - ε) - ε ^ (1 - α) ≤ 2 * ε ^ (2 - α) := by
          have heq : ε ^ (1 - α) / (1 - ε) - ε ^ (1 - α) = ε ^ (2 - α) / (1 - ε) := by
            have hpow : ε ^ (1 - α) * ε = ε ^ (2 - α) := by
              rw [← Real.rpow_add_one hε.1.ne', show 1 - α + 1 = 2 - α by ring]
            field_simp [h1ε.ne']; linarith
          rw [heq, div_le_iff₀ h1ε]
          nlinarith [Real.rpow_pos_of_pos hε.1 (2 - α), hε.2]
        linarith
      have hlo : ε ^ (1 - α) - (2 * C₁ + 2 * C₂) * ε ^ (2 - α) ≤
          ∫ v in Ioc ε (ε / (1 - ε)), (1 + v) ^ (α / 2 - 1) * v ^ (-1 - α) := by
        set c_lo : ℝ := (1 + 2 * ε) ^ (α / 2 - 1) * (ε / (1 - ε)) ^ (-1 - α)
        have hc_lo_nn : 0 ≤ c_lo := mul_nonneg (Real.rpow_nonneg (by linarith [hε.1]) _)
          (Real.rpow_nonneg (div_pos hε.1 h1ε).le _)
        have h1 := setIntegral_mono_on (integrableOn_const (by simp)) hint_g measurableSet_Ioc
          (fun v hv ↦ show c_lo ≤ (1 + v) ^ (α / 2 - 1) * v ^ (-1 - α) by
            have hv_le2 : v ≤ 2 * ε := by
              have : ε / (1 - ε) ≤ 2 * ε := by
                rw [div_le_iff₀ h1ε]; nlinarith [hε.1, hε.2]
              exact hv.2.trans this
            have h1v : (1 + 2 * ε) ^ (α / 2 - 1) ≤ (1 + v) ^ (α / 2 - 1) :=
              Real.rpow_le_rpow_of_nonpos (by linarith [hε.1, hv.1]) (by linarith) (by linarith)
            have hv_ge : (ε / (1 - ε)) ^ (-1 - α) ≤ v ^ (-1 - α) :=
              Real.rpow_le_rpow_of_nonpos (hε.1.trans hv.1) hv.2 (by linarith)
            exact mul_le_mul h1v hv_ge (Real.rpow_nonneg (div_pos hε.1 h1ε).le _)
              (Real.rpow_nonneg (by linarith [hε.1, hv.1]) _))
        rw [setIntegral_const, smul_eq_mul, hvol] at h1
        have hvol_ge : ε ^ 2 ≤ ε ^ 2 / (1 - ε) := by
          rw [le_div_iff₀ h1ε]; nlinarith [sq_nonneg ε, hε.1]
        have hprod_eq : ε ^ 2 * c_lo =
            ε ^ (1 - α) * ((1 + 2 * ε) ^ (α / 2 - 1) * (1 - ε) ^ (1 + α)) := by
          dsimp only [c_lo]
          rw [Real.div_rpow hε.1.le h1ε.le, div_eq_mul_inv (ε ^ (-1 - α)),
            ← Real.rpow_neg h1ε.le, show -(-1 - α) = 1 + α by ring,
            ← Real.rpow_two]
          have hadd : ε ^ (2 : ℝ) * ε ^ (-1 - α) = ε ^ (1 - α) := by
            rw [← Real.rpow_add hε.1, show (2 : ℝ) + (-1 - α) = 1 - α by ring]
          calc ε ^ (2 : ℝ) *
                ((1 + 2 * ε) ^ (α / 2 - 1) * (ε ^ (-1 - α) * (1 - ε) ^ (1 + α)))
              = (ε ^ (2 : ℝ) * ε ^ (-1 - α)) *
                  ((1 + 2 * ε) ^ (α / 2 - 1) * (1 - ε) ^ (1 + α)) := by ring
            _ = _ := by rw [hadd]
        have hf1 : 1 - 2 * C₁ * ε ≤ (1 + 2 * ε) ^ (α / 2 - 1) := by
          have := hC₁ (2 * ε) ⟨by linarith [hε.1], by linarith [hε.2]⟩
          rw [abs_le] at this; linarith
        have hf2 : 1 - 2 * C₂ * ε ≤ (1 - ε) ^ (1 + α) := by
          have hge_inv : ((1 + 2 * ε) ^ (1 + α))⁻¹ ≤ (1 - ε) ^ (1 + α) := by
            rw [← Real.inv_rpow (by linarith [hε.1])]
            refine Real.rpow_le_rpow (inv_nonneg.mpr (by linarith [hε.1])) ?_ (by positivity)
            rw [← one_div, div_le_iff₀ (by linarith [hε.1])]
            nlinarith [hε.1, hε.2]
          have hC2_bd := hC₂ (2 * ε) ⟨by linarith [hε.1], by linarith [hε.2]⟩
          rw [abs_le] at hC2_bd
          have hdirect : 1 - 2 * C₂ * ε ≤ ((1 + 2 * ε) ^ (1 + α))⁻¹ := by
            have hle : (1 + 2 * ε) ^ (1 + α) ≤ 1 + 2 * C₂ * ε := by linarith
            have hp : 0 < (1 + 2 * ε) ^ (1 + α) := Real.rpow_pos_of_pos (by linarith [hε.1]) _
            rw [← one_div, le_div_iff₀ hp]
            nlinarith [sq_nonneg (2 * C₂ * ε)]
          exact hdirect.trans hge_inv
        have hprod_ge : 1 - (2 * C₁ + 2 * C₂) * ε ≤
            (1 + 2 * ε) ^ (α / 2 - 1) * (1 - ε) ^ (1 + α) := by
          have ha : (1 + 2 * ε) ^ (α / 2 - 1) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hε.1]) (by linarith)
          have hb : (1 - ε) ^ (1 + α) ≤ 1 :=
            Real.rpow_le_one h1ε.le (by linarith [hε.1]) (by positivity)
          have ha0 : 0 ≤ (1 + 2 * ε) ^ (α / 2 - 1) := Real.rpow_nonneg (by linarith [hε.1]) _
          have hb0 : 0 ≤ (1 - ε) ^ (1 + α) := Real.rpow_nonneg h1ε.le _
          have : 1 - (1 + 2 * ε) ^ (α / 2 - 1) * (1 - ε) ^ (1 + α) ≤
              (1 - (1 + 2 * ε) ^ (α / 2 - 1)) + (1 - (1 - ε) ^ (1 + α)) := by nlinarith
          linarith
        have hstep1 : ε ^ (1 - α) * (1 - (2 * C₁ + 2 * C₂) * ε) ≤
            ε ^ (1 - α) * ((1 + 2 * ε) ^ (α / 2 - 1) * (1 - ε) ^ (1 + α)) :=
          mul_le_mul_of_nonneg_left hprod_ge (Real.rpow_nonneg hε.1.le _)
        have hstep2 : ε ^ (1 - α) * (1 - (2 * C₁ + 2 * C₂) * ε) =
            ε ^ (1 - α) - (2 * C₁ + 2 * C₂) * ε ^ (2 - α) := by
          have hpow : ε ^ (1 - α) * ε = ε ^ (2 - α) := by
            rw [← Real.rpow_add_one hε.1.ne', show 1 - α + 1 = 2 - α by ring]
          rw [← hpow]; ring
        have hstep3 : ε ^ 2 * c_lo ≤ ε ^ 2 / (1 - ε) * c_lo :=
          mul_le_mul_of_nonneg_right hvol_ge hc_lo_nn
        linarith
      rw [abs_le]
      have hnn : 0 ≤ ε ^ (2 - α) := Real.rpow_nonneg hε.1.le _
      exact ⟨by nlinarith, by nlinarith⟩
    have hpow_lim : Tendsto (fun ε : ℝ ↦ (2 + 3 * C₁ + 2 * C₂) * ε ^ (2 - α))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hcont_p : Continuous (fun ε : ℝ ↦ ε ^ (2 - α)) :=
        continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
      have h0 : Tendsto (fun ε : ℝ ↦ ε ^ (2 - α)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        simpa [Real.zero_rpow (by linarith : (2 - α) ≠ 0)] using
          (hcont_p.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0.const_mul (2 + 3 * C₁ + 2 * C₂)
    refine squeeze_zero_norm' ?_ hpow_lim
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
    rw [Real.norm_eq_abs,
      integral_Ioi_oneDimFractional_decomp hα₀ (half_pos hα₀) (by linarith) hε.1
        (hε.2.trans (by norm_num))]
    rw [show α - 1 - α / 2 = α / 2 - 1 by ring, integral_Ioi_half_sum_eq hα₀ hε.1]
    have hrew : (2 / α) * ε ^ (-α) * (1 + ε) ^ (α / 2) -
        (∫ v in Ioc ε (ε / (1 - ε)), (1 + v) ^ (α / 2 - 1) * v ^ (-1 - α)) -
        (2 / α) * ε ^ (-α) =
        ((2 / α) * ε ^ (-α) * ((1 + ε) ^ (α / 2) - 1) - ε ^ (1 - α)) -
        ((∫ v in Ioc ε (ε / (1 - ε)), (1 + v) ^ (α / 2 - 1) * v ^ (-1 - α)) -
          ε ^ (1 - α)) := by
      ring
    rw [hrew]
    set Gε := ∫ v in Ioc ε (ε / (1 - ε)), (1 + v) ^ (α / 2 - 1) * v ^ (-1 - α)
    set Qε := (2 / α) * ε ^ (-α) * ((1 + ε) ^ (α / 2) - 1) - ε ^ (1 - α)
    calc |Qε - (Gε - ε ^ (1 - α))|
        ≤ |Qε| + |Gε - ε ^ (1 - α)| := abs_sub _ _
      _ ≤ C₁ * ε ^ (2 - α) + (2 + 2 * C₁ + 2 * C₂) * ε ^ (2 - α) :=
          add_le_add (h_quad ε hε) (h_gap ε hε)
      _ = (2 + 3 * C₁ + 2 * C₂) * ε ^ (2 - α) := by ring
  exact tendsto_nhds_unique hlim hlim0

/-- **Strict positivity of the super-half-exponent 1D fractional constant**:
$0 < I_1(\alpha, p)$ for every $\alpha \in (0, 2)$ and $p \in (\alpha / 2, \alpha)$. -/
theorem oneDimFractionalConst_pos_of_half_lt {α p : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hp_lo : α / 2 < p) (hp_hi : p < α) :
    0 < oneDimFractionalConst α p := by
  have hp₀ : 0 < p := (half_pos hα₀).trans hp_lo
  let D : ℝ → ℝ := fun u ↦
    ((1 + u) ^ p + (1 + u) ^ (α - 1 - p) - ((1 + u) ^ (α / 2) + (1 + u) ^ (α / 2 - 1))) *
      u ^ (-1 - α)
  have hD_fac : ∀ u > (0 : ℝ), D u =
      (1 + u) ^ (α - 1 - p) * ((1 + u) ^ (1 + p - α / 2) - 1) *
        ((1 + u) ^ (p - α / 2) - 1) * u ^ (-1 - α) := fun u hu ↦ by
    have h1u : 0 < 1 + u := by linarith
    dsimp only [D]
    congr 1
    have h1 : (1 + u) ^ (α - 1 - p) * (1 + u) ^ (1 + p - α / 2) * (1 + u) ^ (p - α / 2) =
        (1 + u) ^ p := by
      rw [← Real.rpow_add h1u, ← Real.rpow_add h1u,
        show α - 1 - p + (1 + p - α / 2) + (p - α / 2) = p by ring]
    have h2 : (1 + u) ^ (α - 1 - p) * (1 + u) ^ (1 + p - α / 2) = (1 + u) ^ (α / 2) := by
      rw [← Real.rpow_add h1u, show α - 1 - p + (1 + p - α / 2) = α / 2 by ring]
    have h3 : (1 + u) ^ (α - 1 - p) * (1 + u) ^ (p - α / 2) = (1 + u) ^ (α / 2 - 1) := by
      rw [← Real.rpow_add h1u, show α - 1 - p + (p - α / 2) = α / 2 - 1 by ring]
    linarith [show (1 + u) ^ (α - 1 - p) * ((1 + u) ^ (1 + p - α / 2) - 1) *
        ((1 + u) ^ (p - α / 2) - 1) =
        (1 + u) ^ (α - 1 - p) * (1 + u) ^ (1 + p - α / 2) * (1 + u) ^ (p - α / 2) -
        (1 + u) ^ (α - 1 - p) * (1 + u) ^ (1 + p - α / 2) -
        (1 + u) ^ (α - 1 - p) * (1 + u) ^ (p - α / 2) +
        (1 + u) ^ (α - 1 - p) by ring]
  have hD_pos : ∀ u > (0 : ℝ), 0 < D u := fun u hu ↦ by
    rw [hD_fac u hu]
    have h1u : 1 < 1 + u := by linarith
    have hf1 : 0 < (1 + u) ^ (1 + p - α / 2) - 1 :=
      sub_pos.mpr (Real.one_lt_rpow h1u (by linarith))
    have hf2 : 0 < (1 + u) ^ (p - α / 2) - 1 :=
      sub_pos.mpr (Real.one_lt_rpow h1u (by linarith))
    exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) _) hf1) hf2)
      (Real.rpow_pos_of_pos hu _)
  -- Positive lower bound on `[1, 2]`:
  have hD_cont : ContinuousOn D (Icc (1 : ℝ) 2) := by
    dsimp only [D]
    refine ((((continuous_const.add continuous_id).continuousOn.rpow_const fun u hu ↦
        Or.inl (by dsimp; linarith [hu.1])).add
      ((continuous_const.add continuous_id).continuousOn.rpow_const fun u hu ↦
        Or.inl (by dsimp; linarith [hu.1]))).sub
      (((continuous_const.add continuous_id).continuousOn.rpow_const fun u hu ↦
        Or.inl (by dsimp; linarith [hu.1])).add
      ((continuous_const.add continuous_id).continuousOn.rpow_const fun u hu ↦
        Or.inl (by dsimp; linarith [hu.1])))).mul
      (continuousOn_id.rpow_const fun u hu ↦ Or.inl (by dsimp; linarith [hu.1]))
  obtain ⟨u₀, hu₀, hu₀_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) hD_cont
  have hc_pos : 0 < D u₀ := hD_pos u₀ (zero_lt_one.trans_le hu₀.1)
  have hlim_diff : Tendsto (fun ε : ℝ ↦
      (∫ u in Ioi ε, oneDimFractionalIntegrand α p u) -
        ∫ u in Ioi ε, oneDimFractionalIntegrand α (α / 2) u)
      (nhdsWithin 0 (Ioi 0)) (nhds (oneDimFractionalConst α p)) := by
    simpa [oneDimFractionalConst_half_eq_zero hα₀ hα₂] using
      (tendsto_integral_Ioi_oneDimFractional hα₀ hα₂ hp₀ hp_hi).sub
        (tendsto_integral_Ioi_oneDimFractional hα₀ hα₂ (half_pos hα₀) (by linarith))
  have hge : D u₀ ≤ oneDimFractionalConst α p := by
    refine ge_of_tendsto hlim_diff ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    rw [integral_Ioi_oneDimFractional_decomp hα₀ hp₀ hp_hi hε.1 (hε.2.trans (by norm_num)),
      integral_Ioi_oneDimFractional_decomp hα₀ (half_pos hα₀) (by linarith) hε.1
        (hε.2.trans (by norm_num))]
    have h1ε : 0 < 1 - ε := by linarith [hε.2]
    have hε_lt : ε < ε / (1 - ε) := by rw [lt_div_iff₀ h1ε]; nlinarith [hε.1, hε.2]
    have hgap_le : ∫ v in Ioc ε (ε / (1 - ε)), (1 + v) ^ (α - 1 - p) * v ^ (-1 - α) ≤
        ∫ v in Ioc ε (ε / (1 - ε)), (1 + v) ^ (α - 1 - α / 2) * v ^ (-1 - α) := by
      have hcont_fn : ∀ q : ℝ, IntegrableOn (fun v : ℝ ↦ (1 + v) ^ q * v ^ (-1 - α))
          (Ioc ε (ε / (1 - ε))) volume := fun q ↦
        (((continuous_const.add continuous_id).continuousOn.rpow_const fun v hv ↦
            Or.inl (by dsimp; linarith [hε.1, hv.1])).mul
          (continuousOn_id.rpow_const fun v hv ↦ Or.inl (by dsimp; linarith [hε.1, hv.1]))
        ).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      refine setIntegral_mono_on (hcont_fn _) (hcont_fn _) measurableSet_Ioc fun v hv ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hε.1.trans hv.1).le _)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [hε.1, hv.1]) (by linarith)
    have hint_term : ∀ q : ℝ, 0 < q → q < α →
        IntegrableOn (fun u : ℝ ↦ ((1 + u) ^ q + (1 + u) ^ (α - 1 - q)) * u ^ (-1 - α))
          (Ioi ε) volume := fun q hq₀ hqα ↦ by
      have hcont : ContinuousOn
          (fun u : ℝ ↦ ((1 + u) ^ q + (1 + u) ^ (α - 1 - q)) * u ^ (-1 - α)) (Ioi ε) :=
        (((continuous_const.add continuous_id).continuousOn.rpow_const fun u hu ↦
            Or.inl (by dsimp; linarith [hε.1.trans hu.out])).add
          ((continuous_const.add continuous_id).continuousOn.rpow_const fun u hu ↦
            Or.inl (by dsimp; linarith [hε.1.trans hu.out]))).mul
          (continuousOn_id.rpow_const fun u hu ↦ Or.inl (hε.1.trans hu.out).ne')
      set r : ℝ := max q (max (α - 1 - q) 0)
      have hr_nn : 0 ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
      have hr_lt : r - 1 - α < -1 := by
        dsimp only [r]
        rcases le_or_gt (α - 1 - q) 0 with h1 | h1
        · rw [max_eq_right h1, max_eq_left hq₀.le]; linarith
        · rw [max_eq_left h1.le]
          rcases le_or_gt q (α - 1 - q) with h2 | h2 <;>
            [rw [max_eq_right h2]; rw [max_eq_left h2.le]] <;> linarith
      refine ((integrableOn_Ioi_rpow_of_lt hr_lt hε.1).const_mul (2 * (1 + ε⁻¹) ^ r)).mono'
        (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hε.1.trans hu.out
      have h1u : 1 + u ≤ (1 + ε⁻¹) * u := by
        have : 1 ≤ ε⁻¹ * u := by rw [inv_mul_eq_div, one_le_div hε.1]; exact hu.out.le
        linarith
      rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg hu_pos.le _))]
      have hle1 : (1 + u) ^ q ≤ (1 + u) ^ r :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
      have hle2 : (1 + u) ^ (α - 1 - q) ≤ (1 + u) ^ r :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
      have hle3 : (1 + u) ^ r ≤ (1 + ε⁻¹) ^ r * u ^ r := by
        rw [← Real.mul_rpow (add_nonneg zero_le_one (inv_nonneg.mpr hε.1.le)) hu_pos.le]
        exact Real.rpow_le_rpow (by linarith) h1u hr_nn
      calc ((1 + u) ^ q + (1 + u) ^ (α - 1 - q)) * u ^ (-1 - α)
          ≤ (2 * ((1 + ε⁻¹) ^ r * u ^ r)) * u ^ (-1 - α) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hu_pos.le _)
        _ = (2 * (1 + ε⁻¹) ^ r) * (u ^ r * u ^ (-1 - α)) := by ring
        _ = (2 * (1 + ε⁻¹) ^ r) * u ^ (r - 1 - α) := by
            rw [← Real.rpow_add hu_pos, show r + (-1 - α) = r - 1 - α by ring]
    have hD_int : IntegrableOn D (Ioi ε) volume := by
      have hsub :=
        (hint_term p hp₀ hp_hi).sub (hint_term (α / 2) (half_pos hα₀) (by linarith))
      refine hsub.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      dsimp only [D, Pi.sub_apply]
      rw [show α - 1 - α / 2 = α / 2 - 1 by ring]; ring
    have hD_eq : (∫ u in Ioi ε, ((1 + u) ^ p + (1 + u) ^ (α - 1 - p)) * u ^ (-1 - α)) -
        (∫ u in Ioi ε, ((1 + u) ^ (α / 2) + (1 + u) ^ (α - 1 - α / 2)) * u ^ (-1 - α)) =
        ∫ u in Ioi ε, D u := by
      rw [← integral_sub (hint_term p hp₀ hp_hi)
        (hint_term (α / 2) (half_pos hα₀) (by linarith))]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      dsimp only [D]; rw [show α - 1 - α / 2 = α / 2 - 1 by ring]; ring
    have hIoc_sub : Ioc (1 : ℝ) 2 ⊆ Ioi ε := fun u hu ↦ hε.2.trans (by linarith [hu.1])
    have hD_ge : D u₀ ≤ ∫ u in Ioi ε, D u := by
      have h1 : D u₀ ≤ ∫ u in Ioc (1 : ℝ) 2, D u := by
        have hm := setIntegral_mono_on
          (integrableOn_const (μ := volume) (hs := measure_Ioc_lt_top.ne))
          (hD_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
          (fun u hu ↦ hu₀_min ⟨hu.1.le, hu.2⟩)
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.toReal_ofReal zero_le_one, one_mul] at hm
        exact hm
      have h2 : ∫ u in Ioc (1 : ℝ) 2, D u ≤ ∫ u in Ioi ε, D u :=
        setIntegral_mono_set hD_int
          ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu ↦
            (hD_pos u (hε.1.trans hu.out)).le))
          hIoc_sub.eventuallySubset
      exact h1.trans h2
    linarith
  exact hc_pos.trans_le hge

end OneDimFractional

/-! ### 2. Orthogonal Slice Reduction in $\mathbb{R}^d$ ($d \ge 1$) -/

section OrthogonalSlice

/-- Householder reflection linear isometry on `EuclideanSpace ℝ (Fin d)` mapping a unit vector
`e₀` to a unit vector `n`. -/
private noncomputable def householderIsometry {d : ℕ} (e₀ n : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  if h : n = e₀ then LinearIsometryEquiv.refl ℝ _
  else
    let u : EuclideanSpace ℝ (Fin d) := n - e₀
    have hu : ‖u‖ ≠ 0 := by
      rw [norm_ne_zero_iff]; exact sub_ne_zero.mpr h
    have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 hu
    let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearMap.id - ((2 / ‖u‖ ^ 2) • (innerSL ℝ u).toLinearMap).smulRight u
    have hf_apply : ∀ v, f v = v - ((2 / ‖u‖ ^ 2) * ⟪u, v⟫_ℝ) • u := fun v ↦ by
      simp [f, LinearMap.smulRight_apply]
    have hnorm : ∀ v, ‖f v‖ = ‖v‖ := fun v ↦ by
      have hsq : ‖f v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [hf_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
          mul_pow, sq_abs, real_inner_comm v u]
        field_simp [hu2]; ring
      nlinarith [norm_nonneg (f v), norm_nonneg v]
    have hinv : ∀ v, f (f v) = v := fun v ↦ by
      rw [hf_apply, hf_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hc :
          (2 / ‖u‖ ^ 2) * (⟪u, v⟫_ℝ - (2 / ‖u‖ ^ 2) * ⟪u, v⟫_ℝ * ‖u‖ ^ 2) =
          -((2 / ‖u‖ ^ 2) * ⟪u, v⟫_ℝ) := by field_simp [hu2]; ring
      rw [hc, neg_smul, sub_neg_eq_add, sub_add_cancel]
    { toLinearEquiv :=
        { toFun := f
          map_add' := f.map_add
          map_smul' := f.map_smul
          invFun := f
          left_inv := hinv
          right_inv := hinv }
      norm_map' := hnorm }

private lemma householderIsometry_apply_self {d : ℕ} (e₀ n : EuclideanSpace ℝ (Fin d))
    (he₀ : ‖e₀‖ = 1) (hn : ‖n‖ = 1) :
    householderIsometry e₀ n e₀ = n := by
  unfold householderIsometry
  split_ifs with h
  · exact h.symm
  · set u : EuclideanSpace ℝ (Fin d) := n - e₀
    have hu : ‖u‖ ≠ 0 := by rw [norm_ne_zero_iff]; exact sub_ne_zero.mpr h
    have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 hu
    have hinner : 2 * ⟪u, e₀⟫_ℝ = -(‖u‖ ^ 2) := by
      have hsq : ‖u‖ ^ 2 = ‖n‖ ^ 2 - 2 * ⟪n, e₀⟫_ℝ + ‖e₀‖ ^ 2 :=
        norm_sub_sq_real n e₀
      rw [hn, he₀, one_pow] at hsq
      have h1 : ⟪u, e₀⟫_ℝ = ⟪n, e₀⟫_ℝ - 1 := by
        dsimp only [u]; rw [inner_sub_left, real_inner_self_eq_norm_sq, he₀, one_pow]
      linarith
    have hc : 2 / ‖u‖ ^ 2 * ⟪u, e₀⟫_ℝ = -1 := by
      field_simp [hu2]; linarith
    change e₀ - ((2 / ‖u‖ ^ 2) * ⟪u, e₀⟫_ℝ) • u = n
    rw [hc, neg_one_smul, sub_neg_eq_add]
    dsimp only [u]; abel

/-- Canonical linear isometry `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ]
EuclideanSpace ℝ (Fin (m + 1))` inserting a scalar at coordinate `0` via `Fin.cons`. -/
private noncomputable def splitFirstIsometry (m : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  { toLinearEquiv :=
      { toFun := fun p ↦ WithLp.toLp 2 (@Fin.cons m (fun _ ↦ ℝ) p.ofLp.1 p.ofLp.2.ofLp)
        map_add' := fun p q ↦ by
          ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
        map_smul' := fun c p ↦ by
          ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
        invFun := fun x ↦ WithLp.toLp 2 (x.ofLp 0, WithLp.toLp 2 (Fin.tail x.ofLp))
        left_inv := fun p ↦ by
          apply WithLp.ofLp_injective 2
          ext <;> simp
        right_inv := fun x ↦ by
          ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Fin.tail] }
    norm_map' := fun p ↦ by
      change ‖WithLp.toLp 2 (@Fin.cons m (fun _ ↦ ℝ) p.ofLp.1 p.ofLp.2.ofLp)‖ = ‖p‖
      have hsq :
          ‖WithLp.toLp 2 (@Fin.cons m (fun _ ↦ ℝ) p.ofLp.1 p.ofLp.2.ofLp)‖ ^ 2 =
          ‖p‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs]
        rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 (@Fin.cons m (fun _ ↦ ℝ) p.ofLp.1 p.ofLp.2.ofLp)),
        norm_nonneg p] }

/-- Horizontal-slice integral constant
$C_{\mathrm{slice}}(d, \alpha) = 2 \int_{\mathbb{R}^{d-1}} (\|w\|^2 + 1)^{-(d + \alpha)/2}\,dw$
relating the $\mathbb{R}^d$ half-space fractional Laplacian to the 1D constant $I_1(\alpha, p)$. -/
noncomputable def sliceConst (d : ℕ) (α : ℝ) : ℝ :=
  2 * ∫ w : EuclideanSpace ℝ (Fin (d - 1)), (‖w‖ ^ 2 + 1) ^ (-(d + α) / 2)

@[simp]
lemma sliceConst_def (d : ℕ) (α : ℝ) :
    sliceConst d α =
      2 * ∫ w : EuclideanSpace ℝ (Fin (d - 1)), (‖w‖ ^ 2 + 1) ^ (-(d + α) / 2) := rfl

/-- Integrability and positivity of the horizontal-slice profile
$w \mapsto (\|w\|^2 + 1)^{-(d + \alpha)/2}$ on $\mathbb{R}^{d-1}$. -/
theorem integrable_sliceKernel {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα₀ : 0 < α) :
    Integrable (fun w : EuclideanSpace ℝ (Fin (d - 1)) ↦
      (‖w‖ ^ 2 + 1) ^ (-(d + α) / 2)) volume := by
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin (d - 1)) ↦
      (‖w‖ ^ 2 + 1) ^ (-(d + α) / 2)) :=
    ((continuous_norm.pow 2).add continuous_const).rpow_const fun w ↦
      Or.inl (by positivity : ‖w‖ ^ 2 + 1 ≠ 0)
  have hint_in : IntegrableOn (fun w : EuclideanSpace ℝ (Fin (d - 1)) ↦
      (‖w‖ ^ 2 + 1) ^ (-(d + α) / 2)) (Metric.closedBall 0 1) volume :=
    hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)
  have hint_out : IntegrableOn (fun w : EuclideanSpace ℝ (Fin (d - 1)) ↦
      (‖w‖ ^ 2 + 1) ^ (-(d + α) / 2)) (Metric.closedBall 0 1)ᶜ volume := by
    by_cases hd2 : 2 ≤ d
    · have _ : Nontrivial (EuclideanSpace ℝ (Fin (d - 1))) :=
        nontrivial_euclideanSpace_of_one_le (by omega)
      have hpow : IntegrableOn
          (fun w : EuclideanSpace ℝ (Fin (d - 1)) ↦ ‖w‖ ^ (-(d : ℝ) - α))
          (Metric.closedBall 0 1)ᶜ volume := by
        have hlt :
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1))) : ℝ) < (d : ℝ) + α := by
          rw [finrank_euclideanSpace_fin]
          have hcast : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.sub_le d 1)
          linarith
        exact (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
          (E := EuclideanSpace ℝ (Fin (d - 1))) (R := 1) zero_lt_one).mpr (by linarith)
      refine hpow.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet.compl] with w hw
      have hw1 : 1 < ‖w‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hw
      have hw0 : 0 < ‖w‖ := zero_lt_one.trans hw1
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hsq_le : ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 + 1 := by linarith
      calc (‖w‖ ^ 2 + 1) ^ (-(d + α) / 2)
          ≤ (‖w‖ ^ 2) ^ (-(d + α) / 2) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hw0) hsq_le (by linarith)
        _ = ‖w‖ ^ (-(d : ℝ) - α) := by
            rw [← Real.rpow_two, ← Real.rpow_mul hw0.le]
            congr 1; ring
    · have hd1 : d - 1 = 0 := by omega
      have hempty : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)ᶜ = ∅ := by
        ext w
        simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, mem_empty_iff_false,
          iff_false, not_not]
        have hw0 : ‖w‖ = 0 := by
          rw [norm_eq_zero]; ext i; exact absurd i.isLt (by omega)
        rw [hw0]; exact zero_le_one
      rw [hempty]; exact integrableOn_empty
  have hun : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 ∪
      (Metric.closedBall 0 1)ᶜ = Set.univ := union_compl_self _
  rw [← integrableOn_univ, ← hun]
  exact hint_in.union hint_out

/-- Positivity of `sliceConst d α` for every $d \ge 1$ and $\alpha > 0$. -/
theorem sliceConst_pos {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα₀ : 0 < α) :
    0 < sliceConst d α := by
  unfold sliceConst
  refine mul_pos two_pos ?_
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hexp_np : -((d : ℝ) + α) / 2 ≤ 0 := by linarith
  have hint := integrable_sliceKernel hd hα₀
  set B : Set (EuclideanSpace ℝ (Fin (d - 1))) := Metric.ball 0 1
  have h1 : (2 : ℝ) ^ (-((d : ℝ) + α) / 2) * volume.real B ≤
      ∫ w in B, (‖w‖ ^ 2 + 1) ^ (-((d : ℝ) + α) / 2) := by
    have hconst : IntegrableOn
        (fun _ : EuclideanSpace ℝ (Fin (d - 1)) ↦ (2 : ℝ) ^ (-((d : ℝ) + α) / 2))
        B volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have hm := setIntegral_mono_on hconst hint.integrableOn
      Metric.isOpen_ball.measurableSet fun w hw ↦
        show (2 : ℝ) ^ (-((d : ℝ) + α) / 2) ≤ (‖w‖ ^ 2 + 1) ^ (-((d : ℝ) + α) / 2) by
          have hw1 : ‖w‖ < 1 := by simpa [B, Metric.mem_ball, dist_zero_right] using hw
          have hpos : (0 : ℝ) < ‖w‖ ^ 2 + 1 := by positivity
          exact Real.rpow_le_rpow_of_nonpos hpos (by nlinarith [norm_nonneg w]) hexp_np
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hm; exact hm
  have h2 : ∫ w in B, (‖w‖ ^ 2 + 1) ^ (-((d : ℝ) + α) / 2) ≤
      ∫ w : EuclideanSpace ℝ (Fin (d - 1)), (‖w‖ ^ 2 + 1) ^ (-((d : ℝ) + α) / 2) :=
    setIntegral_le_integral hint (ae_of_all _ fun w ↦ Real.rpow_nonneg (by positivity) _)
  have hvol : 0 < volume.real B :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  exact (mul_pos (Real.rpow_pos_of_pos two_pos _) hvol).trans_le (h1.trans h2)

/-- **Orthogonal slice reduction in $\mathbb{R}^d$**: for any unit vector $n \in \mathbb{R}^d$
($d \ge 1$), $\alpha > 0$, and even measurable function $g : \mathbb{R} \to \mathbb{R}$ with
$u \mapsto g(u) u^{-1 - \alpha}$ integrable on $(0, \infty)$, the function
$h \mapsto g(\langle h, n\rangle) \|h\|^{-d - \alpha}$ is integrable on $\mathbb{R}^d$ with
$$\int_{\mathbb{R}^d} g(\langle h, n\rangle)\,\|h\|^{-d - \alpha}\,dh =
  C_{\mathrm{slice}}(d, \alpha) \int_0^\infty g(u)\,u^{-1 - \alpha}\,du.$$ -/
theorem integral_slice_rpow_eq {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα₀ : 0 < α)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_even : ∀ u, g (-u) = g u)
    (hg_int : IntegrableOn (fun u : ℝ ↦ g u * u ^ (-1 - α)) (Ioi 0) volume) :
    Integrable
        (fun h : EuclideanSpace ℝ (Fin d) ↦
          g ⟪h, n⟫_ℝ * ‖h‖ ^ (-(d : ℝ) - α)) volume ∧
      ∫ h : EuclideanSpace ℝ (Fin d), g ⟪h, n⟫_ℝ * ‖h‖ ^ (-(d : ℝ) - α) =
        sliceConst d α * ∫ u in Ioi (0 : ℝ), g u * u ^ (-1 - α) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let H := householderIsometry e₀ n
  let S := splitFirstIsometry m
  let Φ : ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun p ↦ H (S (WithLp.toLp 2 p))
  have hΦ_mp : MeasurePreserving Φ (volume.prod volume) volume :=
    (H.measurePreserving.comp S.measurePreserving).comp
      (WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin m)))
  have hΦ_me : MeasurableEmbedding Φ :=
    (H.toHomeomorph.measurableEmbedding.comp S.toHomeomorph.measurableEmbedding).comp
      (MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin m))).measurableEmbedding
  have hΦ_norm : ∀ p : ℝ × EuclideanSpace ℝ (Fin m),
      ‖Φ p‖ ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 := fun p ↦ by
    dsimp only [Φ]
    rw [H.norm_map, S.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  have hΦ_inner : ∀ p : ℝ × EuclideanSpace ℝ (Fin m), ⟪Φ p, n⟫_ℝ = p.1 :=
    fun p ↦ by
    dsimp only [Φ]
    rw [← householderIsometry_apply_self e₀ n he₀ hn, H.inner_map_map]
    dsimp only [S, e₀, splitFirstIsometry]
    rw [EuclideanSpace.inner_single_right]
    simp
  -- Integrability of `u ↦ g u * |u|^(-1 - α)` on `ℝ` from evenness.
  have hg_real_int : Integrable (fun u : ℝ ↦ g u * |u| ^ (-1 - α)) volume := by
    have hneg : IntegrableOn (fun u : ℝ ↦ g u * |u| ^ (-1 - α)) (Iio 0) volume := by
      have h1 : IntegrableOn (fun u : ℝ ↦ g (-u) * |-u| ^ (-1 - α)) (Ioi 0) volume := by
        refine hg_int.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
        rw [hg_even, abs_neg, abs_of_pos hu.out]
      have hmp : MeasurePreserving (fun u : ℝ ↦ -u) volume volume :=
        Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : (fun u : ℝ ↦ -u) ⁻¹' (Iio (0 : ℝ)) = Ioi (0 : ℝ) := by ext u; simp
      have h2 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
        (s := Iio (0 : ℝ)) (f := fun u : ℝ ↦ g u * |u| ^ (-1 - α))).mp
        (by rw [hpre]; exact h1)
      exact h2
    have hpos : IntegrableOn (fun u : ℝ ↦ g u * |u| ^ (-1 - α)) (Ioi 0) volume :=
      hg_int.congr_fun (fun u hu ↦ by rw [abs_of_pos hu.out]) measurableSet_Ioi
    have h0 : IntegrableOn (fun u : ℝ ↦ g u * |u| ^ (-1 - α)) ({0} : Set ℝ) volume := by
      simp [IntegrableOn, Measure.restrict_eq_zero.mpr Real.volume_singleton]
    rw [← integrableOn_univ]
    have hun : (Set.univ : Set ℝ) = Iio 0 ∪ ({0} ∪ Ioi 0) := by
      ext u; simp only [mem_univ, mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, true_iff]
      rcases lt_trichotomy u 0 with h | rfl | h
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)
    rw [hun]
    exact hneg.union (h0.union hpos)
  have hg_real_eval : ∫ u : ℝ, g u * |u| ^ (-1 - α) =
      2 * ∫ u in Ioi (0 : ℝ), g u * u ^ (-1 - α) := by
    have h1 : (∫ u in Iic (0 : ℝ), g u * |u| ^ (-1 - α)) +
        (∫ u in Ioi (0 : ℝ), g u * |u| ^ (-1 - α)) =
        ∫ u : ℝ, g u * |u| ^ (-1 - α) := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hg_real_int.integrableOn hg_real_int.integrableOn, Iic_union_Ioi, setIntegral_univ]
    have hpos : ∫ u in Ioi (0 : ℝ), g u * |u| ^ (-1 - α) =
        ∫ u in Ioi (0 : ℝ), g u * u ^ (-1 - α) :=
      setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [abs_of_pos hu.out]
    have hneg : ∫ u in Iic (0 : ℝ), g u * |u| ^ (-1 - α) =
        ∫ u in Ioi (0 : ℝ), g u * u ^ (-1 - α) := by
      rw [integral_Iic_eq_integral_Iio]
      have hmp : MeasurePreserving (fun u : ℝ ↦ -u) volume volume :=
        Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : (fun u : ℝ ↦ -u) ⁻¹' (Iio (0 : ℝ)) = Ioi (0 : ℝ) := by ext u; simp
      have hsw := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun u : ℝ ↦ g u * |u| ^ (-1 - α)) (Iio 0)
      rw [hpre] at hsw
      rw [← hsw]
      exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
        rw [hg_even, abs_neg, abs_of_pos hu.out]
    linarith
  -- Inner slice scaling `w ↦ |u| • w` for every `u ≠ 0`.
  have hK_int := integrable_sliceKernel (d := m + 1) (Nat.succ_pos m) hα₀
  set K₀ : ℝ :=
    ∫ w : EuclideanSpace ℝ (Fin m), (‖w‖ ^ 2 + 1) ^ (-((m + 1 : ℕ) + α) / 2)
  have hK₀_nn : 0 ≤ K₀ := integral_nonneg fun w ↦ Real.rpow_nonneg (by positivity) _
  have hslice_eval : ∀ u : ℝ, u ≠ 0 →
      Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦
        (u ^ 2 + ‖w‖ ^ 2) ^ (-((m + 1 : ℕ) + α) / 2)) volume ∧
      ∫ w : EuclideanSpace ℝ (Fin m), (u ^ 2 + ‖w‖ ^ 2) ^ (-((m + 1 : ℕ) + α) / 2) =
        |u| ^ (-1 - α) * K₀ := fun u hu ↦ by
    have hu_pos : 0 < |u| := abs_pos.mpr hu
    let F : EuclideanSpace ℝ (Fin m) → ℝ :=
      fun w ↦ (u ^ 2 + ‖w‖ ^ 2) ^ (-((m + 1 : ℕ) + α) / 2)
    have hscale : ∀ w : EuclideanSpace ℝ (Fin m),
        F (|u| • w) = |u| ^ (-((m + 1 : ℕ) : ℝ) - α) *
          (‖w‖ ^ 2 + 1) ^ (-((m + 1 : ℕ) + α) / 2) := fun w ↦ by
      dsimp only [F]
      rw [norm_smul, Real.norm_of_nonneg hu_pos.le, mul_pow, ← sq_abs u,
        show |u| ^ 2 + |u| ^ 2 * ‖w‖ ^ 2 = |u| ^ 2 * (‖w‖ ^ 2 + 1) by ring,
        Real.mul_rpow (sq_nonneg |u|) (by positivity), ← Real.rpow_two,
        ← Real.rpow_mul hu_pos.le]
      congr 2; ring
    have hcomp_int : Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ F (|u| • w)) volume := by
      simp_rw [hscale]
      exact hK_int.const_mul _
    have hF_int : Integrable F volume :=
      (integrable_comp_smul_iff (μ := volume) (f := F) hu_pos.ne').mp hcomp_int
    have hF_eval : ∫ w : EuclideanSpace ℝ (Fin m), F w = |u| ^ (-1 - α) * K₀ := by
      have hch := Measure.integral_comp_smul_of_nonneg
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin m)))) F |u| (hR := hu_pos.le)
      rw [finrank_euclideanSpace_fin] at hch
      have hch' : ∫ w : EuclideanSpace ℝ (Fin m), F w =
          |u| ^ m * ∫ w : EuclideanSpace ℝ (Fin m), F (|u| • w) := by
        have hpos : |u| ^ m ≠ 0 := pow_ne_zero m hu_pos.ne'
        have : (|u| ^ m)⁻¹ * ∫ w, F w = ∫ w, F (|u| • w) := by
          simpa [smul_eq_mul, inv_pow] using hch.symm
        calc ∫ w, F w = |u| ^ m * ((|u| ^ m)⁻¹ * ∫ w, F w) := by field_simp [hpos]
          _ = |u| ^ m * ∫ w, F (|u| • w) := by rw [this]
      rw [hch']
      simp_rw [hscale]
      rw [integral_const_mul, ← mul_assoc, ← Real.rpow_natCast |u| m, ← Real.rpow_add hu_pos]
      congr 2
      push_cast; ring
    exact ⟨hF_int, hF_eval⟩
  -- Pull back along `Φ` and apply Fubini (`integrable_prod_iff`, `integral_prod`).
  let G : ℝ × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun p ↦ g p.1 * (p.1 ^ 2 + ‖p.2‖ ^ 2) ^ (-((m + 1 : ℕ) + α) / 2)
  have hm_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcomp_eq : ∀ p : ℝ × EuclideanSpace ℝ (Fin m),
      g ⟪Φ p, n⟫_ℝ * ‖Φ p‖ ^ (-((m + 1 : ℕ) : ℝ) - α) = G p := fun p ↦ by
    rw [hΦ_inner p]
    dsimp only [G]
    by_cases h0 : ‖Φ p‖ = 0
    · have hp1 : p.1 = 0 := by nlinarith [hΦ_norm p, sq_nonneg p.1, sq_nonneg ‖p.2‖]
      have hp2 : ‖p.2‖ = 0 := by nlinarith [hΦ_norm p, sq_nonneg p.1, sq_nonneg ‖p.2‖]
      rw [h0, hp1, hp2, zero_pow two_ne_zero, add_zero,
        Real.zero_rpow (by linarith : -((m + 1 : ℕ) : ℝ) - α ≠ 0),
        Real.zero_rpow (by linarith : -(((m + 1 : ℕ) : ℝ) + α) / 2 ≠ 0)]
    · have hpos : 0 < ‖Φ p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      rw [← hΦ_norm p, ← Real.rpow_two, ← Real.rpow_mul hpos.le]
      congr 2; ring
  have hG_meas : Measurable G :=
    (hg_meas.comp measurable_fst).mul
      (((measurable_fst.pow_const 2).add
        ((continuous_norm.measurable.comp measurable_snd).pow_const 2)).pow_const _)
  have hG_int : Integrable G (volume.prod volume) := by
    refine (integrable_prod_iff hG_meas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · have hae : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hae] with u hu
      exact (hslice_eval u hu).1.const_mul (g u)
    · have hnorm_ae :
          (fun u : ℝ ↦ ∫ w : EuclideanSpace ℝ (Fin m), ‖G (u, w)‖) =ᵐ[volume]
          fun u : ℝ ↦ K₀ * |g u * |u| ^ (-1 - α)| := by
        have hae : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by rw [ae_iff]; simp
        filter_upwards [hae] with u hu
        dsimp only [G]
        have h1 : ∀ w : EuclideanSpace ℝ (Fin m),
            ‖g u * (u ^ 2 + ‖w‖ ^ 2) ^ (-((m + 1 : ℕ) + α) / 2)‖ =
              |g u| * (u ^ 2 + ‖w‖ ^ 2) ^ (-((m + 1 : ℕ) + α) / 2) := fun w ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        simp_rw [h1]
        rw [integral_const_mul, (hslice_eval u hu).2, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _)]
        ring
      exact (hg_real_int.abs.const_mul K₀).congr hnorm_ae.symm
  have hmain_int : Integrable (fun h : EuclideanSpace ℝ (Fin (m + 1)) ↦
      g ⟪h, n⟫_ℝ * ‖h‖ ^ (-((m + 1 : ℕ) : ℝ) - α)) volume := by
    rw [← hΦ_mp.integrable_comp_emb hΦ_me]
    exact hG_int.congr (ae_of_all _ fun p ↦ (hcomp_eq p).symm)
  refine ⟨hmain_int, ?_⟩
  rw [← hΦ_mp.integral_comp hΦ_me
    (fun h ↦ g ⟪h, n⟫_ℝ * ‖h‖ ^ (-((m + 1 : ℕ) : ℝ) - α))]
  have hcongr : ∫ p : ℝ × EuclideanSpace ℝ (Fin m),
      g ⟪Φ p, n⟫_ℝ * ‖Φ p‖ ^ (-((m + 1 : ℕ) : ℝ) - α) ∂(volume.prod volume) =
      ∫ p : ℝ × EuclideanSpace ℝ (Fin m), G p ∂(volume.prod volume) :=
    integral_congr_ae (ae_of_all _ hcomp_eq)
  rw [hcongr, integral_prod G hG_int]
  have hinner_ae : (fun u : ℝ ↦ ∫ w : EuclideanSpace ℝ (Fin m), G (u, w)) =ᵐ[volume]
      fun u : ℝ ↦ K₀ * (g u * |u| ^ (-1 - α)) := by
    have hae : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hae] with u hu
    dsimp only [G]
    rw [integral_const_mul, (hslice_eval u hu).2]; ring
  rw [integral_congr_ae hinner_ae, integral_const_mul, hg_real_eval]
  have hslice_eq : sliceConst (m + 1) α = 2 * K₀ := rfl
  rw [hslice_eq]
  ring

/-- **Exact half-space fractional Laplacian of $x \mapsto \max(\langle x, n\rangle, 0)^p$**:
for $d \ge 1$, $\alpha \in (0, 2)$, $p \in (0, \alpha)$, unit normal $n \in \mathbb{R}^d$, and
height $t > 0$,
$$\int_{\mathbb{R}^d}
  \bigl((t + \langle h, n\rangle)_+^p + (t - \langle h, n\rangle)_+^p - 2 t^p\bigr)
    \|h\|^{-d - \alpha}\,dh =
  C_{\mathrm{slice}}(d, \alpha)\,I_1(\alpha, p)\,t^{p - \alpha}.$$ -/
theorem halfSpace_fractional_eval {d : ℕ} (hd : 1 ≤ d) {α p t : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hp₀ : 0 < p) (hpα : p < α) (ht : 0 < t)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) :
    Integrable (fun h : EuclideanSpace ℝ (Fin d) ↦
        ((max (t + ⟪h, n⟫_ℝ) 0) ^ p + (max (t - ⟪h, n⟫_ℝ) 0) ^ p - 2 * t ^ p) *
          ‖h‖ ^ (-(d : ℝ) - α)) volume ∧
      ∫ h : EuclideanSpace ℝ (Fin d),
        ((max (t + ⟪h, n⟫_ℝ) 0) ^ p + (max (t - ⟪h, n⟫_ℝ) 0) ^ p - 2 * t ^ p) *
          ‖h‖ ^ (-(d : ℝ) - α) =
        sliceConst d α * oneDimFractionalConst α p * t ^ (p - α) := by
  let g : ℝ → ℝ := fun u ↦ (max (t + u) 0) ^ p + (max (t - u) 0) ^ p - 2 * t ^ p
  have hg_meas : Measurable g :=
    (((measurable_const.add measurable_id).max measurable_const).pow_const p).add
      (((measurable_const.sub measurable_id).max measurable_const).pow_const p) |>.sub
      measurable_const
  have hg_even : ∀ u, g (-u) = g u := fun u ↦ by
    dsimp only [g]; rw [sub_neg_eq_add, ← sub_eq_add_neg, add_comm ((max (t - u) 0) ^ p)]
  -- Scaling `u = t * s` on `Ioi 0`:
  have hscale_eq : ∀ s > (0 : ℝ),
      g (t * s) * (t * s) ^ (-1 - α) =
        t ^ (p - 1 - α) * oneDimFractionalIntegrand α p s := fun s hs ↦ by
    dsimp only [g, oneDimFractionalIntegrand]
    have h1 : max (t + t * s) 0 = t * (1 + s) := by
      rw [show t + t * s = t * (1 + s) by ring, max_eq_left (by positivity)]
    have h2 : max (t - t * s) 0 = t * max (1 - s) 0 := by
      rw [show t - t * s = t * (1 - s) by ring, mul_max_of_nonneg _ _ ht.le, mul_zero]
    rw [h1, h2, Real.mul_rpow ht.le (by linarith), Real.mul_rpow ht.le (le_max_right _ _),
      Real.mul_rpow ht.le hs.le]
    have hpow : t ^ p * t ^ (-1 - α) = t ^ (p - 1 - α) := by
      rw [← Real.rpow_add ht, show p + (-1 - α) = p - 1 - α by ring]
    calc (t ^ p * (1 + s) ^ p + t ^ p * max (1 - s) 0 ^ p - 2 * t ^ p) *
          (t ^ (-1 - α) * s ^ (-1 - α))
        = (t ^ p * t ^ (-1 - α)) *
            (((1 + s) ^ p + max (1 - s) 0 ^ p - 2) * s ^ (-1 - α)) := by ring
      _ = t ^ (p - 1 - α) *
            (((1 + s) ^ p + max (1 - s) 0 ^ p - 2) * s ^ (-1 - α)) := by rw [hpow]
  have h1d_int := oneDimFractionalIntegrand_integrableOn hα₀ hα₂ hp₀ hpα
  have himg : (fun s : ℝ ↦ t * s) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨s, hs, hsu⟩ ↦ hsu ▸ mul_pos ht hs,
      fun hu ↦ ⟨u / t, div_pos hu ht, mul_div_cancel₀ u ht.ne'⟩⟩
  have hderiv_mul : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ t * x) t (Ioi 0) s :=
    fun s _ ↦ by simpa using ((hasDerivAt_id s).const_mul t).hasDerivWithinAt
  have hinj_mul : InjOn (fun s : ℝ ↦ t * s) (Ioi 0) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ ht.ne' h
  have hg_int : IntegrableOn (fun u : ℝ ↦ g u * u ^ (-1 - α)) (Ioi 0) volume := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hderiv_mul hinj_mul]
    have h1 : IntegrableOn
        (fun s : ℝ ↦ |t| • (t ^ (p - 1 - α) * oneDimFractionalIntegrand α p s))
        (Ioi 0) volume := by
      change Integrable _ _
      have hmul := h1d_int.const_mul (|t| * t ^ (p - 1 - α))
      refine hmul.congr (ae_of_all _ fun s ↦ ?_)
      simp only [smul_eq_mul]; ring
    exact h1.congr_fun (fun s hs ↦ by rw [hscale_eq s hs.out]) measurableSet_Ioi
  have hg_eval : ∫ u in Ioi (0 : ℝ), g u * u ^ (-1 - α) =
      oneDimFractionalConst α p * t ^ (p - α) := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv_mul hinj_mul]
    have hcongr := setIntegral_congr_fun (μ := volume) measurableSet_Ioi fun s hs ↦
      show |t| • (g (t * s) * (t * s) ^ (-1 - α)) =
          (t * t ^ (p - 1 - α)) * oneDimFractionalIntegrand α p s by
        rw [smul_eq_mul, abs_of_pos ht, hscale_eq s hs.out, mul_assoc]
    rw [hcongr, integral_const_mul]
    have hpow : t * t ^ (p - 1 - α) = t ^ (p - α) := by
      rw [mul_comm, ← Real.rpow_add_one ht.ne', show p - 1 - α + 1 = p - α by ring]
    rw [hpow, mul_comm]; rfl
  obtain ⟨hint, heval⟩ := integral_slice_rpow_eq hd hα₀ hn hg_meas hg_even hg_int
  refine ⟨hint, ?_⟩
  rw [heval, hg_eval, mul_assoc]

/-- Corollary at $p = \alpha / 2$: the half-space fractional Laplacian of
$x \mapsto \max(\langle x, n\rangle, 0)^{\alpha/2}$ vanishes identically on
$\{x : \langle x, n\rangle > 0\}$. -/
theorem halfSpace_fractional_half_eq_zero {d : ℕ} (hd : 1 ≤ d) {α t : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (ht : 0 < t)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) :
    ∫ h : EuclideanSpace ℝ (Fin d),
      ((max (t + ⟪h, n⟫_ℝ) 0) ^ (α / 2) + (max (t - ⟪h, n⟫_ℝ) 0) ^ (α / 2) -
        2 * t ^ (α / 2)) * ‖h‖ ^ (-(d : ℝ) - α) = 0 := by
  rw [(halfSpace_fractional_eval hd hα₀ hα₂ (half_pos hα₀) (by linarith) ht hn).2,
    oneDimFractionalConst_half_eq_zero hα₀ hα₂, mul_zero, zero_mul]

/-- Corollary for $p \in (\alpha / 2, \alpha)$: the half-space fractional Laplacian of
$x \mapsto \max(\langle x, n\rangle, 0)^p$ equals $c_{\mathrm{pos}} t^{p - \alpha}$ with
strictly positive constant
$c_{\mathrm{pos}} = C_{\mathrm{slice}}(d, \alpha) I_1(\alpha, p) > 0$. -/
theorem halfSpace_fractional_pos_const {d : ℕ} (hd : 1 ≤ d) {α p : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hp_lo : α / 2 < p) (hp_hi : p < α) :
    0 < sliceConst d α * oneDimFractionalConst α p :=
  mul_pos (sliceConst_pos hd hα₀)
    (oneDimFractionalConst_pos_of_half_lt hα₀ hα₂ hp_lo hp_hi)

end OrthogonalSlice

end ProbabilityTheory
