module

public import PaperLib.Analysis.InnerFunctionRegularity.Basic

import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.DiskSubharmonic
import TauCeti.MeasureTheory.Integral.MaximalFunction

/-!
# Hardy–Littlewood Radial Maximal Theorem on the Unit Disc

Proves the Hardy–Littlewood radial maximal inequality for analytic Hardy spaces $H^p(\mathbb{D})$
($0 < p < \infty$) under standard Lean axioms. For any function $f \in H^p(\mathbb{D})$, the
radial maximal function
$$N(f)(\theta) = \sup_{0 \le r < 1} \|f(r e^{i\theta})\|$$
belongs to $L^p((0, 2\pi])$:
$$\int_0^{2\pi} N(f)(\theta)^p \, d\theta < \infty.$$

The proof combines subharmonic Poisson majorization of $\|f\|^{p / 2}$ on subdiscs of radius
$R < 1$, a dyadic-annulus pointwise bound of the Poisson integral by the one-dimensional
Hardy–Littlewood maximal function `TauCeti.maximalFunction`, the strong-type $(2, 2)$ maximal
inequality (`TauCeti.lintegral_rpow_maximalFunction_le`), and monotone convergence as
$R \uparrow 1$.

## Main definitions

- `PaperLib.Analysis.InnerFunctionRegularity.diskRadialMaximal`: the radial maximal function
  $\sup_{r \in [0, 1)} \|f(r e^{i\theta})\|$ valued in `ℝ≥0∞`.

## Main results

- `PaperLib.Analysis.InnerFunctionRegularity.measurable_diskRadialMaximal`: measurability of
  `diskRadialMaximal f` for functions holomorphic on `Metric.ball (0 : ℂ) 1`.
- `PaperLib.Analysis.InnerFunctionRegularity.lintegral_diskRadialMaximal_rpow_lt_top`: finiteness
  of $\int_0^{2\pi} (\mathrm{diskRadialMaximal}\ f\ \theta)^p \, d\theta$ for every
  $f \in H^p(\mathbb{D})$.

## References

- G. H. Hardy and J. E. Littlewood, *A maximal theorem with function-theoretic applications*,
  Acta Math. 54 (1930), 81–116. DOI: `10.1007/BF02547518`.
- J. B. Garnett, *Bounded Analytic Functions*, rev. 1st ed., Graduate Texts in Mathematics 236,
  Springer, 2007, Chapter II, §3. DOI: `10.1007/0-387-49763-3`.
-/

public section

namespace PaperLib.Analysis.InnerFunctionRegularity

open Complex Filter Function MeasureTheory Metric Real Set Topology
open scoped ENNReal

/-- The radial maximal function $N(f)(\theta) = \sup_{r \in [0, 1)} \|f(r e^{i\theta})\|$
on the open unit disc, valued in `ℝ≥0∞`. -/
noncomputable def diskRadialMaximal (f : ℂ → ℂ) (θ : ℝ) : ℝ≥0∞ :=
  ⨆ r ∈ Set.Ico (0 : ℝ) 1,
    ENNReal.ofReal ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖

/-- Definitional unfolding of `diskRadialMaximal`. -/
theorem diskRadialMaximal_def (f : ℂ → ℂ) (θ : ℝ) :
    diskRadialMaximal f θ =
      ⨆ r ∈ Set.Ico (0 : ℝ) 1,
        ENNReal.ofReal ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
  rw [diskRadialMaximal]

private lemma norm_ray_mul {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma ray_mem_unitBall {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_ray_mul hr0]
  exact hr1

private lemma iSup_Ico_eq_iSup_rat {f : ℂ → ℂ} {R : ℝ} (hR1 : R ≤ 1)
    (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1)) (θ : ℝ) :
    (⨆ r ∈ Set.Ico (0 : ℝ) R,
      ENNReal.ofReal ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) =
      ⨆ q : {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) < R},
        ENNReal.ofReal ‖f (((q.1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
  let φ : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal ‖f ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
  have hcont : ContinuousOn φ (Set.Ico 0 R) := by
    refine ENNReal.continuous_ofReal.comp_continuousOn ?_
    refine continuous_norm.comp_continuousOn ?_
    refine hf.comp ((Complex.continuous_ofReal.mul continuous_const).continuousOn) ?_
    intro t ht
    exact ray_mem_unitBall ht.1 (ht.2.trans_le hR1) θ
  refine le_antisymm ?_ (iSup_le fun q ↦ le_biSup φ q.2)
  refine iSup₂_le fun r hr ↦ le_of_forall_lt fun c hc ↦ ?_
  have hnhds : φ ⁻¹' Set.Ioi c ∈ nhdsWithin r (Set.Ico 0 R) :=
    (hcont r hr).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hc)
  rw [Metric.mem_nhdsWithin_iff] at hnhds
  obtain ⟨δ, hδ, hsub⟩ := hnhds
  obtain ⟨q, hrq, hqb⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right r hδ) hr.2)
  have hq_mem : (q : ℝ) ∈ Set.Ico (0 : ℝ) R :=
    ⟨hr.1.trans hrq.le, hqb.trans_le (min_le_right _ _)⟩
  have hq_ball : (q : ℝ) ∈ Metric.ball r δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hrq)]
    linarith [min_le_left (r + δ) R]
  exact lt_of_lt_of_le (hsub ⟨hq_ball, hq_mem⟩)
    (le_iSup (fun x : {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) < R} ↦ φ (x.1 : ℝ)) ⟨q, hq_mem⟩)

/-- For any function holomorphic on `Metric.ball (0 : ℂ) 1`, its radial maximal function
`diskRadialMaximal f` is Borel measurable on `ℝ`. -/
theorem measurable_diskRadialMaximal {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) :
    Measurable (diskRadialMaximal f) := by
  have hfun : diskRadialMaximal f = fun θ : ℝ ↦
      ⨆ q : {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) < 1},
        ENNReal.ofReal ‖f (((q.1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
    ext θ
    exact iSup_Ico_eq_iSup_rat le_rfl hf.continuousOn θ
  rw [hfun]
  refine Measurable.iSup fun q ↦ ?_
  have hcont : Continuous (fun θ : ℝ ↦
      ENNReal.ofReal ‖f (((q.1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) := by
    refine ENNReal.continuous_ofReal.comp (continuous_norm.comp ?_)
    exact hf.continuousOn.comp_continuous
      (continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)))
      fun θ ↦ ray_mem_unitBall q.2.1 q.2.2 θ
  exact hcont.measurable

/-! ### 1. Subharmonic Poisson Majorization on Subdiscs -/

section PoissonMajorization

private lemma norm_exp_sub_real_ne_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (t : ℝ) :
    Complex.exp ((t : ℂ) * Complex.I) - (ρ : ℂ) ≠ 0 := by
  intro h
  have h2 := congr_arg norm (sub_eq_zero.mp h)
  rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hρ0] at h2
  linarith

private lemma one_sub_real_mul_exp_ne_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (t : ℝ) :
    1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have h2 := congr_arg norm (sub_eq_zero.mp h).symm
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0, Complex.norm_exp_ofReal_mul_I,
    mul_one, norm_one] at h2
  linarith

private lemma integral_poissonKernel_unit {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      (1 - ρ ^ 2) / ‖Complex.exp ((t : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2 = 2 * Real.pi := by
  have hharm : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ ↦ (1 : ℝ)) (Metric.closedBall 0 1) :=
    fun _ _ ↦ InnerProductSpace.harmonicAt_const 1
  have hw : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ0]
    exact hρ1
  have havg := hharm.circleAverage_poissonKernel_smul hw
  rw [Real.circleAverage, smul_eq_mul] at havg
  have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (poissonKernel 0 (ρ : ℂ) • fun _ : ℂ ↦ (1 : ℝ)) (circleMap 0 1 θ) =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        (1 - ρ ^ 2) / ‖Complex.exp ((t : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [poissonKernel_def, circleMap]
  rw [hcongr] at havg
  exact (inv_mul_eq_iff_eq_mul₀ Real.two_pi_pos.ne').mp havg |>.trans (mul_one _)

private lemma continuous_realPoissonKernel {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Continuous (fun t : ℝ ↦
      (1 - ρ ^ 2) / ‖Complex.exp ((t : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2) := by
  refine continuous_const.div ?_ fun t ↦ pow_ne_zero 2
    (norm_ne_zero_iff.mpr (norm_exp_sub_real_ne_zero hρ0 hρ1 t))
  exact ((Complex.continuous_exp.comp
    (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).norm.pow 2

private lemma exp_mobius_angle_eq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ψ : ℝ) :
    Complex.exp
      (((∫ t in (0 : ℝ)..ψ,
        (1 - ρ ^ 2) / ‖Complex.exp ((t : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2 : ℝ) : ℂ) * Complex.I) =
      (Complex.exp ((ψ : ℂ) * Complex.I) - (ρ : ℂ)) /
        (1 - (ρ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) := by
  let k : ℝ → ℝ := fun t ↦ (1 - ρ ^ 2) / ‖Complex.exp ((t : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2
  let θ : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, k t
  have hk_cont : Continuous k := continuous_realPoissonKernel hρ0 hρ1
  let G : ℝ → ℂ := fun s ↦
    Complex.exp (-((θ s : ℂ) * Complex.I)) *
      ((Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)) /
        (1 - (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I)))
  have hG_deriv : ∀ s : ℝ, HasDerivAt G 0 s := by
    intro s
    have hθ : HasDerivAt θ (k s) s :=
      intervalIntegral.integral_hasDerivAt_right (hk_cont.intervalIntegrable 0 s)
        (hk_cont.stronglyMeasurableAtFilter _ _) hk_cont.continuousAt
    have hexp1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-((θ t : ℂ) * Complex.I)))
        (Complex.exp (-((θ s : ℂ) * Complex.I)) * (-((k s : ℂ) * Complex.I))) s :=
      ((hθ.ofReal_comp.mul_const Complex.I).neg).cexp
    have hexps : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
        (Complex.exp ((s : ℂ) * Complex.I) * Complex.I) s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I).cexp
    have hnum : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I) - (ρ : ℂ))
        (Complex.exp ((s : ℂ) * Complex.I) * Complex.I) s := hexps.sub_const _
    have hden : HasDerivAt (fun t : ℝ ↦ 1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
        (-((ρ : ℂ) * (Complex.exp ((s : ℂ) * Complex.I) * Complex.I))) s := by
      simpa using (hexps.const_mul (ρ : ℂ)).const_sub 1
    have hden_ne : 1 - (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I) ≠ 0 :=
      one_sub_real_mul_exp_ne_zero hρ0 hρ1 s
    have hnum_ne : Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ) ≠ 0 :=
      norm_exp_sub_real_ne_zero hρ0 hρ1 s
    have hprod := hexp1.mul (hnum.div hden hden_ne)
    convert hprod using 1
    simp only [Pi.div_apply]
    have hnorm_sq : ((‖Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        (Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)) *
          (Complex.exp (-(s : ℂ) * Complex.I) - (ρ : ℂ)) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      congr 1
      rw [map_sub, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_neg, neg_mul]
    have hnorm_sq' : ((‖Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp ((s : ℂ) * Complex.I) =
        (Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)) *
          (1 - (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) := by
      rw [hnorm_sq, mul_assoc]
      congr 1
      rw [sub_mul, ← Complex.exp_add]
      have : -(s : ℂ) * Complex.I + (s : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero]
    have hne_sq : ((‖Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)‖ : ℂ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hnum_ne))
    have h1 : (k s : ℂ) * ((Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)) /
        (1 - (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) =
        (1 - (ρ : ℂ) ^ 2) * Complex.exp ((s : ℂ) * Complex.I) /
          (1 - (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) ^ 2 := by
      have hk_mul : (k s : ℂ) * ((Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)) *
          (1 - (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) =
          (1 - (ρ : ℂ) ^ 2) * Complex.exp ((s : ℂ) * Complex.I) := by
        rw [← hnorm_sq', ← mul_assoc]
        congr 1
        simp only [k, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_pow]
        exact div_mul_cancel₀ _ hne_sq
      rw [eq_div_iff (pow_ne_zero 2 hden_ne)]
      calc
        (k s : ℂ) * ((Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)) /
            (1 - (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) *
            (1 - (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) ^ 2
            = (k s : ℂ) * ((Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)) *
                (1 - (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) := by
              field_simp [hden_ne]
        _ = (1 - (ρ : ℂ) ^ 2) * Complex.exp ((s : ℂ) * Complex.I) := hk_mul
    have hrearr :
        Complex.exp (-((θ s : ℂ) * Complex.I)) * -((k s : ℂ) * Complex.I) *
          ((Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)) /
            (1 - (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) =
        -(Complex.exp (-((θ s : ℂ) * Complex.I)) * Complex.I *
          ((k s : ℂ) * ((Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)) /
            (1 - (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I))))) := by ring
    rw [hrearr, h1]
    field_simp [hden_ne]
    ring
  have hG_const : G ψ = G 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hG_deriv s).differentiableAt)
      (fun s ↦ (hG_deriv s).deriv) ψ 0
  have hG0 : G 0 = 1 := by
    have h1ρ : (1 : ℂ) - (ρ : ℂ) ≠ 0 := by
      intro h
      have h' : (1 : ℝ) - ρ = 0 := by exact_mod_cast h
      linarith
    simp [G, θ, h1ρ]
  rw [hG0] at hG_const
  calc
    Complex.exp ((θ ψ : ℂ) * Complex.I)
        = Complex.exp ((θ ψ : ℂ) * Complex.I) * G ψ := by rw [hG_const, mul_one]
    _ = (Complex.exp ((θ ψ : ℂ) * Complex.I) * Complex.exp (-((θ ψ : ℂ) * Complex.I))) *
          ((Complex.exp ((ψ : ℂ) * Complex.I) - (ρ : ℂ)) /
            (1 - (ρ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))) := by
          simp only [G, mul_assoc]
    _ = (Complex.exp ((ψ : ℂ) * Complex.I) - (ρ : ℂ)) /
          (1 - (ρ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

private lemma mobius_ball_maps_into_unit_ball {ρ r₂ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) :
    ∃ R₁ > (1 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) R₁,
      1 + (ρ : ℂ) * z ≠ 0 ∧
      ‖(r₂ : ℂ) * ((z + (ρ : ℂ)) / (1 + (ρ : ℂ) * z))‖ < 1 := by
  let φ : ℂ → ℂ := fun z ↦ (r₂ : ℂ) * ((z + (ρ : ℂ)) / (1 + (ρ : ℂ) * z))
  have hden_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 1 + (ρ : ℂ) * z ≠ 0 := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz
    have hnorm := norm_sub_norm_le (1 : ℂ) (-((ρ : ℂ) * z))
    rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ0] at hnorm
    exact norm_pos_iff.mp (by nlinarith)
  have hnorm_lt : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖φ z‖ < 1 := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz
    have hden := hden_ne z hz
    have hid : ‖1 + (ρ : ℂ) * z‖ ^ 2 - ‖z + (ρ : ℂ)‖ ^ 2 = (1 - ρ ^ 2) * (1 - ‖z‖ ^ 2) := by
      have h := Complex.norm_one_sub_star_mul_sq_sub_norm_sub_sq (-(ρ : ℂ)) z
      simpa [Complex.norm_real, Real.norm_of_nonneg hρ0, sub_neg_eq_add, neg_mul] using h
    have hle1 : ‖(z + (ρ : ℂ)) / (1 + (ρ : ℂ) * z)‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.mpr hden)]
      have hsq : ‖z + (ρ : ℂ)‖ ^ 2 ≤ ‖1 + (ρ : ℂ) * z‖ ^ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ 1 - ρ ^ 2 by nlinarith)
          (show 0 ≤ 1 - ‖z‖ ^ 2 by nlinarith [norm_nonneg z])]
      nlinarith [norm_nonneg (z + (ρ : ℂ)), norm_nonneg (1 + (ρ : ℂ) * z)]
    rw [show φ z = (r₂ : ℂ) * ((z + (ρ : ℂ)) / (1 + (ρ : ℂ) * z)) from rfl,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₂0.le]
    nlinarith
  let U : Set ℂ := {z | 1 + (ρ : ℂ) * z ≠ 0 ∧ ‖φ z‖ < 1}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z : ℂ | 1 + (ρ : ℂ) * z ≠ 0} :=
      isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id))
    have hcont : ContinuousOn φ {z : ℂ | 1 + (ρ : ℂ) * z ≠ 0} :=
      continuousOn_const.mul ((continuousOn_id.add continuousOn_const).div
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun _ hz ↦ hz)
    simpa [U, Set.inter_def] using hcont.norm.isOpen_inter_preimage h1 isOpen_Iio
  obtain ⟨ε, hε, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hU_open
    fun z hz ↦ ⟨hden_ne z hz, hnorm_lt z hz⟩
  refine ⟨1 + ε, by linarith, fun z hz ↦ hsub ?_⟩
  rw [thickening_closedBall hε zero_le_one, add_comm]
  exact hz

private lemma rpow_norm_le_poisson_integral {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    {q r₁ r₂ : ℝ} (hq : 0 < q) (hr₁ : 0 ≤ r₁) (h12 : r₁ < r₂) (hr₂ : r₂ < 1) (α : ℝ) :
    ‖f ((r₁ : ℂ) * Complex.exp ((α : ℂ) * Complex.I))‖ ^ q ≤
      (2 * Real.pi)⁻¹ * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        ((1 - (r₁ / r₂) ^ 2) / ‖Complex.exp ((ψ : ℂ) * Complex.I) - ((r₁ / r₂ : ℝ) : ℂ)‖ ^ 2) *
          ‖f ((r₂ : ℂ) * Complex.exp (((α + ψ : ℝ) : ℂ) * Complex.I))‖ ^ q := by
  have hr₂0 : 0 < r₂ := lt_of_le_of_lt hr₁ h12
  let ρ : ℝ := r₁ / r₂
  have hρ0 : 0 ≤ ρ := div_nonneg hr₁ hr₂0.le
  have hρ1 : ρ < 1 := (div_lt_one hr₂0).mpr h12
  obtain ⟨R₁, hR₁, hR₁_prop⟩ := mobius_ball_maps_into_unit_ball hρ0 hρ1 hr₂0 hr₂
  let u : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  let M : ℂ → ℂ := fun z ↦ u * ((r₂ : ℂ) * ((z + (ρ : ℂ)) / (1 + (ρ : ℂ) * z)))
  let g : ℂ → ℂ := fun z ↦ f (M z)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R₁) := by
    have hM_diff : DifferentiableOn ℂ M (Metric.ball (0 : ℂ) R₁) :=
      (differentiableOn_const u).mul ((differentiableOn_const (r₂ : ℂ)).mul
        ((differentiableOn_id.add (differentiableOn_const _)).div
          ((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id))
          fun z hz ↦ (hR₁_prop z hz).1))
    refine hf.comp hM_diff fun z hz ↦ ?_
    rw [mem_ball_zero_iff]
    dsimp only [M]
    rw [norm_mul, hu_norm, one_mul]
    exact (hR₁_prop z hz).2
  have hg0 : g 0 = f ((r₁ : ℂ) * u) := by
    simp only [g, M, zero_add, mul_zero, add_zero, div_one, ρ]
    congr 1
    have hr₂c : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂0.ne'
    rw [Complex.ofReal_div]
    field_simp [hr₂c]
  have hmean := rpow_norm_le_circleAverage hg_diff zero_lt_one hR₁ hq
  rw [hg0, ← intervalIntegral.integral_of_le Real.two_pi_pos.le] at hmean
  let k : ℝ → ℝ := fun t ↦ (1 - ρ ^ 2) / ‖Complex.exp ((t : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2
  let θ : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, k t
  have hk_cont : Continuous k := continuous_realPoissonKernel hρ0 hρ1
  let H : ℝ → ℝ := fun t ↦ ‖g (Complex.exp ((t : ℂ) * Complex.I))‖ ^ q
  have hH_cont : Continuous H := by
    have hcirc : Continuous (fun t : ℝ ↦ g (Complex.exp ((t : ℂ) * Complex.I))) :=
      hg_diff.continuousOn.comp_continuous
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)) fun t ↦ by
          rw [mem_ball_zero_iff, Complex.norm_exp_ofReal_mul_I]
          exact hR₁
    exact (continuous_norm.comp hcirc).rpow_const fun _ ↦ Or.inr hq.le
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (f := θ) (f' := k) (g := H) (a := 0) (b := 2 * Real.pi)
    (fun s _ ↦ intervalIntegral.integral_hasDerivAt_right (hk_cont.intervalIntegrable 0 s)
      (hk_cont.stronglyMeasurableAtFilter _ _) hk_cont.continuousAt)
    hk_cont.continuousOn hH_cont
  rw [show θ 0 = 0 from intervalIntegral.integral_same,
    show θ (2 * Real.pi) = 2 * Real.pi from integral_poissonKernel_unit hρ0 hρ1] at hsub
  have hcomp : ∀ ψ : ℝ, H (θ ψ) =
      ‖f ((r₂ : ℂ) * Complex.exp (((α + ψ : ℝ) : ℂ) * Complex.I))‖ ^ q := by
    intro ψ
    simp only [H, g, M, u, θ]
    rw [exp_mobius_angle_eq hρ0 hρ1 ψ]
    have hden_ne : 1 - (ρ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) ≠ 0 :=
      one_sub_real_mul_exp_ne_zero hρ0 hρ1 ψ
    have h1ρ : (1 : ℂ) - (ρ : ℂ) ^ 2 ≠ 0 := by
      have : 1 - ρ ^ 2 ≠ 0 := by nlinarith
      exact_mod_cast this
    let w : ℂ := Complex.exp ((ψ : ℂ) * Complex.I)
    have hnum_eq : (w - (ρ : ℂ)) / (1 - (ρ : ℂ) * w) + (ρ : ℂ) =
        ((1 - (ρ : ℂ) ^ 2) * w) / (1 - (ρ : ℂ) * w) := by
      rw [div_add' _ _ _ hden_ne]; congr 1; ring
    have hden_eq : 1 + (ρ : ℂ) * ((w - (ρ : ℂ)) / (1 - (ρ : ℂ) * w)) =
        (1 - (ρ : ℂ) ^ 2) / (1 - (ρ : ℂ) * w) := by
      rw [mul_div_assoc', one_add_div hden_ne]; congr 1; ring
    have halg : ((w - (ρ : ℂ)) / (1 - (ρ : ℂ) * w) + (ρ : ℂ)) /
        (1 + (ρ : ℂ) * ((w - (ρ : ℂ)) / (1 - (ρ : ℂ) * w))) = w := by
      rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hden_ne, mul_div_cancel_left₀ _ h1ρ]
    change ‖f (Complex.exp ((α : ℂ) * Complex.I) *
      ((r₂ : ℂ) * (((w - (ρ : ℂ)) / (1 - (ρ : ℂ) * w) + (ρ : ℂ)) /
        (1 + (ρ : ℂ) * ((w - (ρ : ℂ)) / (1 - (ρ : ℂ) * w))))))‖ ^ q = _
    rw [halg]
    dsimp only [w]
    congr 3
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  refine hmean.trans_eq ?_
  congr 1
  calc
    ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖g (0 + ((1 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ q
        = ∫ t in (0 : ℝ)..(2 * Real.pi), H t := by
          simp only [H, zero_add, Complex.ofReal_one, one_mul]
    _ = ∫ ψ in (0 : ℝ)..(2 * Real.pi), k ψ * H (θ ψ) := by
          rw [← hsub]
          refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
          simp only [Function.comp_apply, mul_comm]
    _ = ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          k ψ * ‖f ((r₂ : ℂ) * Complex.exp (((α + ψ : ℝ) : ℂ) * Complex.I))‖ ^ q :=
          intervalIntegral.integral_congr fun ψ _ ↦ by rw [hcomp ψ]

end PoissonMajorization

/-! ### 2. Pointwise Poisson Kernel Control by the Hardy–Littlewood Maximal Function -/

section PoissonMaximal

private lemma norm_exp_sub_real_sq (ρ ψ : ℝ) :
    ‖Complex.exp ((ψ : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2 =
      (1 - ρ) ^ 2 + 4 * ρ * (Real.sin (ψ / 2)) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  have hcos : Real.cos ψ = 1 - 2 * (Real.sin (ψ / 2)) ^ 2 := by
    have h := Real.cos_two_mul' (ψ / 2)
    rw [show 2 * (ψ / 2) = ψ by ring] at h
    have hsq := Real.sin_sq_add_cos_sq (ψ / 2)
    linarith
  have hsc := Real.sin_sq_add_cos_sq ψ
  linear_combination hsc - 2 * ρ * hcos

private lemma poissonKernel_le_of_gt_half {ρ ψ : ℝ} (hρ_lo : 1 / 2 < ρ) (hρ_hi : ρ < 1)
    (hψ : |ψ| ≤ Real.pi) :
    (1 - ρ ^ 2) / ‖Complex.exp ((ψ : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2 ≤
      10 * (1 - ρ) / ((1 - ρ) ^ 2 + ψ ^ 2) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_hi
  have hsin_lb : |ψ| / Real.pi ≤ |Real.sin (ψ / 2)| := by
    have h1 : 0 ≤ |ψ / 2| := abs_nonneg _
    have h2 : |ψ / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_two]
      exact div_le_div_of_nonneg_right hψ two_pos.le
    have hmul := Real.mul_le_sin h1 h2
    have habs_sin : Real.sin |ψ / 2| = |Real.sin (ψ / 2)| := by
      rcases le_total 0 (ψ / 2) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
          (by linarith [abs_of_nonneg h]))]
      · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos]
        have hneg : 0 ≤ -(ψ / 2) := by linarith
        have hle : -(ψ / 2) ≤ Real.pi := by linarith [abs_of_nonpos h]
        have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hneg hle
        rw [Real.sin_neg] at hsin
        linarith
    rw [habs_sin, abs_div, abs_two] at hmul
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have : 2 / Real.pi * (|ψ| / 2) = |ψ| / Real.pi := by field_simp [hpi]
    linarith
  have hpi_sq : Real.pi ^ 2 ≤ 10 := by
    have hpi := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have hsin_sq : ψ ^ 2 / 10 ≤ (Real.sin (ψ / 2)) ^ 2 := by
    have hsq1 : (|ψ| / Real.pi) ^ 2 ≤ |Real.sin (ψ / 2)| ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (abs_nonneg _) Real.pi_pos.le) hsin_lb 2
    rw [div_pow, sq_abs, sq_abs] at hsq1
    have hsq2 : ψ ^ 2 / 10 ≤ ψ ^ 2 / Real.pi ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg ψ) (sq_pos_of_pos Real.pi_pos) hpi_sq
    exact hsq2.trans hsq1
  have hden_lb : ((1 - ρ) ^ 2 + ψ ^ 2) / 5 ≤
      ‖Complex.exp ((ψ : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2 := by
    rw [norm_exp_sub_real_sq]
    nlinarith [sq_nonneg (Real.sin (ψ / 2))]
  have hden_pos : 0 < ((1 - ρ) ^ 2 + ψ ^ 2) / 5 := by positivity
  have hnum_le : 1 - ρ ^ 2 ≤ 2 * (1 - ρ) := by nlinarith
  calc (1 - ρ ^ 2) / ‖Complex.exp ((ψ : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2
      ≤ (2 * (1 - ρ)) / (((1 - ρ) ^ 2 + ψ ^ 2) / 5) :=
        div_le_div₀ (by positivity) hnum_le hden_pos hden_lb
    _ = 10 * (1 - ρ) / ((1 - ρ) ^ 2 + ψ ^ 2) := by
        have hpos : (1 - ρ) ^ 2 + ψ ^ 2 ≠ 0 := by positivity
        field_simp [hpos]
        ring

private lemma setLIntegral_translate_le_maximalFunction {G : ℝ → ℝ≥0∞} {g : ℝ → ℝ}
    {α r : ℝ} (hr : 0 < r) (hG : ∀ t ∈ Metric.ball α r, ENNReal.ofReal (g t) ≤ G t) :
    ∫⁻ ψ in Metric.ball (0 : ℝ) r, ENNReal.ofReal (g (α + ψ)) ≤
      ENNReal.ofReal (2 * r) * TauCeti.maximalFunction volume G α := by
  have hvol : volume (Metric.ball α r) = ENNReal.ofReal (2 * r) := by
    rw [Real.volume_ball]
  have hshift : ∫⁻ ψ in Metric.ball (0 : ℝ) r, ENNReal.ofReal (g (α + ψ)) =
      ∫⁻ t in Metric.ball α r, ENNReal.ofReal (g t) := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
      ← lintegral_add_left_eq_self (fun t ↦ (Metric.ball α r).indicator
        (fun x ↦ ENNReal.ofReal (g x)) t) α]
    refine lintegral_congr fun ψ ↦ ?_
    by_cases hψ : ψ ∈ Metric.ball (0 : ℝ) r
    · have hmem : α + ψ ∈ Metric.ball α r := by
        simpa [Metric.mem_ball, Real.dist_eq] using hψ
      rw [Set.indicator_of_mem hψ, Set.indicator_of_mem hmem]
    · have hnot : α + ψ ∉ Metric.ball α r := by
        simpa [Metric.mem_ball, Real.dist_eq] using hψ
      rw [Set.indicator_of_notMem hψ, Set.indicator_of_notMem hnot]
  rw [hshift]
  calc ∫⁻ t in Metric.ball α r, ENNReal.ofReal (g t)
      ≤ ∫⁻ t in Metric.ball α r, G t :=
        setLIntegral_mono' measurableSet_ball hG
    _ ≤ volume (Metric.ball α r) * TauCeti.maximalFunction volume G α := by
        have h := TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction (μ := volume)
          (f := G) (x := α) hr (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top)
        simpa only [eNorm_eq_self] using h
    _ = ENNReal.ofReal (2 * r) * TauCeti.maximalFunction volume G α := by rw [hvol]

private lemma poisson_integral_le_maximalFunction {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_per : Function.Periodic g (2 * Real.pi))
    {ρ α : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hα : α ∈ Set.Ioc (0 : ℝ) (2 * Real.pi)) :
    ENNReal.ofReal ((2 * Real.pi)⁻¹ * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        ((1 - ρ ^ 2) / ‖Complex.exp ((ψ : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2) * g (α + ψ)) ≤
      32 * TauCeti.maximalFunction volume
        (Set.indicator (Set.Icc (-2 * Real.pi) (4 * Real.pi))
          (fun t ↦ ENNReal.ofReal (g t))) α := by
  let k : ℝ → ℝ := fun ψ ↦ (1 - ρ ^ 2) / ‖Complex.exp ((ψ : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2
  let G : ℝ → ℝ≥0∞ := Set.indicator (Set.Icc (-2 * Real.pi) (4 * Real.pi))
    (fun t ↦ ENNReal.ofReal (g t))
  have hk_per : Function.Periodic k (2 * Real.pi) := fun ψ ↦ by
    simp only [k, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]
  have hprod_per : Function.Periodic (fun ψ ↦ k ψ * g (α + ψ)) (2 * Real.pi) := fun ψ ↦ by
    dsimp only
    have h1 : α + (ψ + 2 * Real.pi) = (α + ψ) + 2 * Real.pi := by ring
    rw [hk_per ψ, h1, hg_per (α + ψ)]
  have hk_cont : Continuous k := continuous_realPoissonKernel hρ0 hρ1
  have hprod_cont : Continuous (fun ψ ↦ k ψ * g (α + ψ)) :=
    hk_cont.mul (hg_cont.comp (continuous_const.add continuous_id))
  have hk_nonneg : ∀ ψ, 0 ≤ k ψ := fun ψ ↦
    div_nonneg (by nlinarith) (sq_nonneg _)
  have hshift_int : ∫ ψ in (0 : ℝ)..(2 * Real.pi), k ψ * g (α + ψ) =
      ∫ ψ in (-Real.pi)..Real.pi, k ψ * g (α + ψ) := by
    have h := hprod_per.intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h
    exact h.symm
  have hIoc_eq : ENNReal.ofReal (∫ ψ in (-Real.pi)..Real.pi, k ψ * g (α + ψ)) =
      ∫⁻ ψ in Set.Icc (-Real.pi) Real.pi, ENNReal.ofReal (k ψ * g (α + ψ)) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hprod_cont.integrableOn_Icc
        (ae_restrict_of_forall_mem measurableSet_Icc fun ψ _ ↦
          mul_nonneg (hk_nonneg ψ) (hg_nonneg _))]
  have hball_sub : ∀ {r : ℝ}, r ≤ 2 * Real.pi →
      Metric.ball α r ⊆ Set.Icc (-2 * Real.pi) (4 * Real.pi) := fun hr t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    exact ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hG_on : ∀ {r : ℝ}, r ≤ 2 * Real.pi →
      ∀ t ∈ Metric.ball α r, ENNReal.ofReal (g t) ≤ G t := fun hr t ht ↦ by
    rw [show G t = ENNReal.ofReal (g t) from Set.indicator_of_mem (hball_sub hr ht) _]
  rw [show ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        ((1 - ρ ^ 2) / ‖Complex.exp ((ψ : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2) * g (α + ψ) =
        ∫ ψ in (-Real.pi)..Real.pi, k ψ * g (α + ψ) from hshift_int,
    ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le), hIoc_eq]
  rcases le_or_gt ρ (1 / 2) with hρ_le | hρ_gt
  · -- Case `ρ ≤ 1 / 2`: `k ψ ≤ 4` uniformly.
    have hk_le4 : ∀ ψ, k ψ ≤ 4 := fun ψ ↦ by
      have hden : (1 / 2 : ℝ) ≤ ‖Complex.exp ((ψ : ℂ) * Complex.I) - (ρ : ℂ)‖ := by
        have h := norm_sub_norm_le (Complex.exp ((ψ : ℂ) * Complex.I)) (ρ : ℂ)
        rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hρ0] at h
        linarith
      have hden2 : (1 / 4 : ℝ) ≤ ‖Complex.exp ((ψ : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2 := by
        nlinarith
      calc k ψ = (1 - ρ ^ 2) / ‖Complex.exp ((ψ : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2 := rfl
        _ ≤ 1 / (1 / 4) := div_le_div₀ zero_le_one (by nlinarith) (by norm_num) hden2
        _ = 4 := by norm_num
    have hsub_ball : Set.Icc (-Real.pi) Real.pi ⊆ Metric.ball (0 : ℝ) (2 * Real.pi) := fun ψ hψ ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hψ.1, Real.pi_pos], by linarith [hψ.2, Real.pi_pos]⟩
    calc ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ ψ in Set.Icc (-Real.pi) Real.pi, ENNReal.ofReal (k ψ * g (α + ψ))
        ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ ψ in Metric.ball (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal 4 * ENNReal.ofReal (g (α + ψ)) := by
          refine mul_le_mul_right ?_ _
          refine (setLIntegral_mono' measurableSet_Icc fun ψ _ ↦ ?_).trans
            (lintegral_mono_set hsub_ball)
          rw [ENNReal.ofReal_mul (hk_nonneg ψ)]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hk_le4 ψ)) _
      _ = ENNReal.ofReal (2 * Real.pi)⁻¹ * (ENNReal.ofReal 4 *
            ∫⁻ ψ in Metric.ball (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (g (α + ψ))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ * (ENNReal.ofReal 4 *
            (ENNReal.ofReal (2 * (2 * Real.pi)) * TauCeti.maximalFunction volume G α)) := by
          gcongr
          exact setLIntegral_translate_le_maximalFunction Real.two_pi_pos (hG_on le_rfl)
      _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ * 4 * (2 * (2 * Real.pi))) *
            TauCeti.maximalFunction volume G α := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ 32 * TauCeti.maximalFunction volume G α := by
          have hval : (2 * Real.pi)⁻¹ * 4 * (2 * (2 * Real.pi)) = 8 := by
            field_simp [Real.two_pi_pos.ne']
            ring
          rw [hval, show (32 : ℝ≥0∞) = ENNReal.ofReal 32 by norm_num]
          gcongr
          norm_num
  · -- Case `1 / 2 < ρ < 1`: dyadic annulus decomposition around `0` at scale `h = 1 - ρ`.
    let h : ℝ := 1 - ρ
    have hh0 : 0 < h := sub_pos.mpr hρ1
    have hh_half : h < 1 / 2 := by dsimp [h]; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.pi / h)
    have hpow_gt : Real.pi < (2 : ℝ) ^ N * h := by
      have h1 : Real.pi / h < (2 : ℝ) ^ N := hN.trans (by exact_mod_cast Nat.lt_two_pow_self)
      exact (div_lt_iff₀ hh0).mp h1
    let S0 : Set ℝ := Set.Icc (-Real.pi) Real.pi ∩ Metric.ball (0 : ℝ) h
    let S : ℕ → Set ℝ := fun j ↦
      {ψ ∈ Set.Icc (-Real.pi) Real.pi | (2 : ℝ) ^ j * h ≤ |ψ| ∧ |ψ| < (2 : ℝ) ^ (j + 1) * h}
    have hcover : Set.Icc (-Real.pi) Real.pi ⊆ S0 ∪ ⋃ j ∈ Finset.range N, S j := by
      intro ψ hψ
      by_cases hlt : |ψ| < h
      · exact Or.inl ⟨hψ, by simpa [Metric.mem_ball, dist_zero_right] using hlt⟩
      · right
        push Not at hlt
        have hψ_le : |ψ| ≤ Real.pi := abs_le.mpr hψ
        have hψ_lt : |ψ| < (2 : ℝ) ^ N * h := hψ_le.trans_lt hpow_gt
        have hex : ∃ m : ℕ, |ψ| < (2 : ℝ) ^ m * h := ⟨N, hψ_lt⟩
        let m := Nat.find hex
        have hm_lt : |ψ| < (2 : ℝ) ^ m * h := Nat.find_spec hex
        have hm_le : m ≤ N := Nat.find_min' hex hψ_lt
        have hm_pos : 0 < m := by
          by_contra hm0
          have hm0' : m = 0 := Nat.eq_zero_of_not_pos hm0
          rw [hm0', pow_zero, one_mul] at hm_lt
          linarith
        refine Set.mem_iUnion₂.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), hψ, ?_, ?_⟩
        · have hnot : ¬ |ψ| < (2 : ℝ) ^ (m - 1) * h := Nat.find_min hex (by omega)
          exact le_of_not_gt hnot
        · rwa [show m - 1 + 1 = m by omega]
    have h0_bound : ∫⁻ ψ in S0, ENNReal.ofReal (k ψ * g (α + ψ)) ≤
        ENNReal.ofReal 20 * TauCeti.maximalFunction volume G α := by
      have hk_S0 : ∀ ψ ∈ S0, k ψ ≤ 10 / h := fun ψ hψ ↦ by
        have h1 := poissonKernel_le_of_gt_half hρ_gt hρ1 (abs_le.mpr hψ.1)
        refine h1.trans ?_
        have hden : h ^ 2 ≤ h ^ 2 + ψ ^ 2 := by linarith [sq_nonneg ψ]
        calc 10 * h / (h ^ 2 + ψ ^ 2) ≤ 10 * h / h ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hh0) hden
          _ = 10 / h := by field_simp [hh0.ne']
      calc ∫⁻ ψ in S0, ENNReal.ofReal (k ψ * g (α + ψ))
          ≤ ∫⁻ ψ in S0, ENNReal.ofReal (10 / h) * ENNReal.ofReal (g (α + ψ)) := by
            refine setLIntegral_mono' (measurableSet_Icc.inter measurableSet_ball) fun ψ hψ ↦ ?_
            rw [ENNReal.ofReal_mul (hk_nonneg ψ)]
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hk_S0 ψ hψ)) _
        _ ≤ ∫⁻ ψ in Metric.ball (0 : ℝ) h,
              ENNReal.ofReal (10 / h) * ENNReal.ofReal (g (α + ψ)) :=
            lintegral_mono_set Set.inter_subset_right
        _ = ENNReal.ofReal (10 / h) *
              ∫⁻ ψ in Metric.ball (0 : ℝ) h, ENNReal.ofReal (g (α + ψ)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (10 / h) *
              (ENNReal.ofReal (2 * h) * TauCeti.maximalFunction volume G α) := by
            gcongr
            exact setLIntegral_translate_le_maximalFunction hh0
              (hG_on (by linarith [Real.pi_gt_three]))
        _ = ENNReal.ofReal 20 * TauCeti.maximalFunction volume G α := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            have : (10 / h) * (2 * h) = 20 := by field_simp [hh0.ne']; ring
            rw [this]
    have hj_bound : ∀ j : ℕ, ∫⁻ ψ in S j, ENNReal.ofReal (k ψ * g (α + ψ)) ≤
        ENNReal.ofReal (40 * (2 : ℝ)⁻¹ ^ j) * TauCeti.maximalFunction volume G α := by
      intro j
      by_cases hne : (S j).Nonempty
      · obtain ⟨ψ₀, hψ₀⟩ := hne
        have hj_le_pi : (2 : ℝ) ^ j * h ≤ Real.pi := hψ₀.2.1.trans (abs_le.mpr hψ₀.1)
        have hr_le : (2 : ℝ) ^ (j + 1) * h ≤ 2 * Real.pi := by
          rw [pow_succ']; linarith
        have hr_pos : 0 < (2 : ℝ) ^ (j + 1) * h := by positivity
        have hS_sub : S j ⊆ Metric.ball (0 : ℝ) ((2 : ℝ) ^ (j + 1) * h) := fun ψ hψ ↦ by
          simpa [Metric.mem_ball, dist_zero_right] using hψ.2.2
        have hS_meas : MeasurableSet (S j) := by
          change MeasurableSet (Set.Icc (-Real.pi) Real.pi ∩
            ({ψ : ℝ | (2 : ℝ) ^ j * h ≤ |ψ|} ∩ {ψ : ℝ | |ψ| < (2 : ℝ) ^ (j + 1) * h}))
          exact measurableSet_Icc.inter
            ((measurableSet_le measurable_const continuous_abs.measurable).inter
              (measurableSet_lt continuous_abs.measurable measurable_const))
        have hk_Sj : ∀ ψ ∈ S j, k ψ ≤ 10 / ((2 : ℝ) ^ (2 * j) * h) := fun ψ hψ ↦ by
          have h1 := poissonKernel_le_of_gt_half hρ_gt hρ1 (abs_le.mpr hψ.1)
          refine h1.trans ?_
          have hsq_lb : ((2 : ℝ) ^ j * h) ^ 2 ≤ ψ ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hψ.2.1 2
            rwa [sq_abs] at this
          have hden_lb : ((2 : ℝ) ^ j * h) ^ 2 ≤ h ^ 2 + ψ ^ 2 := by linarith [sq_nonneg h]
          calc 10 * h / (h ^ 2 + ψ ^ 2)
              ≤ 10 * h / ((2 : ℝ) ^ j * h) ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb
            _ = 10 / ((2 : ℝ) ^ (2 * j) * h) := by
                rw [mul_pow, ← pow_mul, mul_comm j 2]
                field_simp [hh0.ne']
        calc ∫⁻ ψ in S j, ENNReal.ofReal (k ψ * g (α + ψ))
            ≤ ∫⁻ ψ in S j,
                ENNReal.ofReal (10 / ((2 : ℝ) ^ (2 * j) * h)) * ENNReal.ofReal (g (α + ψ)) := by
              refine setLIntegral_mono' hS_meas fun ψ hψ ↦ ?_
              rw [ENNReal.ofReal_mul (hk_nonneg ψ)]
              exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hk_Sj ψ hψ)) _
          _ ≤ ∫⁻ ψ in Metric.ball (0 : ℝ) ((2 : ℝ) ^ (j + 1) * h),
                ENNReal.ofReal (10 / ((2 : ℝ) ^ (2 * j) * h)) * ENNReal.ofReal (g (α + ψ)) :=
              lintegral_mono_set hS_sub
          _ = ENNReal.ofReal (10 / ((2 : ℝ) ^ (2 * j) * h)) *
                ∫⁻ ψ in Metric.ball (0 : ℝ) ((2 : ℝ) ^ (j + 1) * h),
                  ENNReal.ofReal (g (α + ψ)) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (10 / ((2 : ℝ) ^ (2 * j) * h)) *
                (ENNReal.ofReal (2 * ((2 : ℝ) ^ (j + 1) * h)) *
                  TauCeti.maximalFunction volume G α) := by
              gcongr
              exact setLIntegral_translate_le_maximalFunction hr_pos (hG_on hr_le)
          _ = ENNReal.ofReal (40 * (2 : ℝ)⁻¹ ^ j) * TauCeti.maximalFunction volume G α := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              have hval : (10 / ((2 : ℝ) ^ (2 * j) * h)) * (2 * ((2 : ℝ) ^ (j + 1) * h)) =
                  40 * (2 : ℝ)⁻¹ ^ j := by
                rw [inv_pow, pow_succ, two_mul, pow_add]
                field_simp [hh0.ne']
                ring
              rw [hval]
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        simp
    have hgeom : ∑ j ∈ Finset.range N, (2 : ℝ)⁻¹ ^ j ≤ 2 := by
      rw [geom_sum_eq (show (2 : ℝ)⁻¹ ≠ 1 by norm_num) N,
        show ((2 : ℝ)⁻¹ ^ N - 1) / ((2 : ℝ)⁻¹ - 1) = 2 * (1 - (2 : ℝ)⁻¹ ^ N) by ring]
      have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ N := by positivity
      linarith
    have hbiUnion_le : ∀ F : Finset ℕ,
        ∫⁻ ψ in ⋃ j ∈ F, S j, ENNReal.ofReal (k ψ * g (α + ψ)) ≤
          ∑ j ∈ F, ∫⁻ ψ in S j, ENNReal.ofReal (k ψ * g (α + ψ)) := by
      intro F
      induction F using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
    have hsum_bound : ∫⁻ ψ in Set.Icc (-Real.pi) Real.pi, ENNReal.ofReal (k ψ * g (α + ψ)) ≤
        ENNReal.ofReal 100 * TauCeti.maximalFunction volume G α := by
      calc ∫⁻ ψ in Set.Icc (-Real.pi) Real.pi, ENNReal.ofReal (k ψ * g (α + ψ))
          ≤ ∫⁻ ψ in S0 ∪ ⋃ j ∈ Finset.range N, S j, ENNReal.ofReal (k ψ * g (α + ψ)) :=
            lintegral_mono_set hcover
        _ ≤ (∫⁻ ψ in S0, ENNReal.ofReal (k ψ * g (α + ψ))) +
              ∫⁻ ψ in ⋃ j ∈ Finset.range N, S j, ENNReal.ofReal (k ψ * g (α + ψ)) :=
            lintegral_union_le _ _ _
        _ ≤ (∫⁻ ψ in S0, ENNReal.ofReal (k ψ * g (α + ψ))) +
              ∑ j ∈ Finset.range N, ∫⁻ ψ in S j, ENNReal.ofReal (k ψ * g (α + ψ)) := by
            gcongr
            exact hbiUnion_le _
        _ ≤ ENNReal.ofReal 20 * TauCeti.maximalFunction volume G α +
              ∑ j ∈ Finset.range N,
                ENNReal.ofReal (40 * (2 : ℝ)⁻¹ ^ j) * TauCeti.maximalFunction volume G α := by
            gcongr with j _
            exact hj_bound j
        _ = (ENNReal.ofReal 20 + ∑ j ∈ Finset.range N, ENNReal.ofReal (40 * (2 : ℝ)⁻¹ ^ j)) *
              TauCeti.maximalFunction volume G α := by
            rw [← Finset.sum_mul, add_mul]
        _ ≤ ENNReal.ofReal 100 * TauCeti.maximalFunction volume G α := by
            gcongr
            rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by positivity),
              ← ENNReal.ofReal_add (by norm_num) (Finset.sum_nonneg fun j _ ↦ by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Finset.mul_sum]
            linarith
    calc ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ ψ in Set.Icc (-Real.pi) Real.pi, ENNReal.ofReal (k ψ * g (α + ψ))
        ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
            (ENNReal.ofReal 100 * TauCeti.maximalFunction volume G α) := by
          gcongr
      _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ * 100) * TauCeti.maximalFunction volume G α := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ 32 * TauCeti.maximalFunction volume G α := by
          rw [show (32 : ℝ≥0∞) = ENNReal.ofReal 32 by norm_num]
          gcongr
          have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
          rw [inv_mul_le_iff₀ Real.two_pi_pos]
          linarith

end PoissonMaximal

/-! ### 3. Hardy–Littlewood Radial Maximal Theorem in `H^p(𝔻)` -/

/-- **Hardy–Littlewood Radial Maximal Theorem**: for every $0 < p < \infty$ and every function
$f \in H^p(\mathbb{D})$, the radial maximal function `diskRadialMaximal f` satisfies
$$\int_0^{2\pi} (\mathrm{diskRadialMaximal}\ f\ \theta)^p \, d\theta < \infty.$$ -/
theorem lintegral_diskRadialMaximal_rpow_lt_top {f : ℂ → ℂ} {p : ℝ}
    (hf : Complex.MemDiskHardySpace f p) :
    ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), diskRadialMaximal f θ ^ p < ⊤ := by
  rcases hf with ⟨hf_diff, hp, M, hM0, hM⟩
  let q : ℝ := p / 2
  have hq : 0 < q := half_pos hp
  -- First prove a uniform bound for the truncated radial maximal function up to radius `R < 1`.
  have htrunc : ∀ {R : ℝ}, 0 < R → R < 1 →
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        (⨆ r ∈ Set.Ico (0 : ℝ) R,
          ENNReal.ofReal ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) ^ p ≤
        ENNReal.ofReal (32 ^ 2) * TauCeti.maximalFunctionConst (Module.finrank ℝ ℝ) 2 *
          ENNReal.ofReal (6 * Real.pi * M ^ p) := by
    intro R hR0 hR1
    let g : ℝ → ℝ := fun θ ↦ ‖f ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ q
    have hg_cont : Continuous g := by
      have hc : Continuous (fun θ : ℝ ↦ f ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        hf_diff.continuousOn.comp_continuous
          (continuous_const.mul (Complex.continuous_exp.comp
            (Complex.continuous_ofReal.mul continuous_const)))
          fun θ ↦ ray_mem_unitBall hR0.le hR1 θ
      exact (continuous_norm.comp hc).rpow_const fun _ ↦ Or.inr hq.le
    have hg_nonneg : ∀ θ, 0 ≤ g θ := fun θ ↦ Real.rpow_nonneg (norm_nonneg _) q
    have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
      simp only [g, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]
    let G : ℝ → ℝ≥0∞ := Set.indicator (Set.Icc (-2 * Real.pi) (4 * Real.pi))
      (fun t ↦ ENNReal.ofReal (g t))
    have hG_meas : Measurable G :=
      (ENNReal.continuous_ofReal.comp hg_cont).measurable.indicator measurableSet_Icc
    -- Pointwise bound on `Ioc 0 (2 * π)` by `(32 * M G θ) ^ 2`.
    have hpt : ∀ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
        (⨆ r ∈ Set.Ico (0 : ℝ) R,
          ENNReal.ofReal ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) ^ p ≤
          ENNReal.ofReal (32 ^ 2) * TauCeti.maximalFunction volume G θ ^ (2 : ℝ) := by
      intro θ hθ
      have hsup_q : (⨆ r ∈ Set.Ico (0 : ℝ) R,
          ENNReal.ofReal ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) ^ q ≤
          32 * TauCeti.maximalFunction volume G θ := by
        have h1 : (⨆ r ∈ Set.Ico (0 : ℝ) R,
            ENNReal.ofReal ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) ≤
            (32 * TauCeti.maximalFunction volume G θ) ^ q⁻¹ := by
          refine iSup₂_le fun r hr ↦ ?_
          have hpois := rpow_norm_le_poisson_integral hf_diff hq hr.1 hr.2 hR1 θ
          have hmax := poisson_integral_le_maximalFunction hg_cont hg_nonneg hg_per
            (div_nonneg hr.1 hR0.le) ((div_lt_one hR0).mpr hr.2) hθ
          have hqle : ENNReal.ofReal ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ q ≤
              32 * TauCeti.maximalFunction volume G θ := by
            rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
            exact (ENNReal.ofReal_le_ofReal hpois).trans hmax
          have hinv := ENNReal.rpow_le_rpow hqle (inv_nonneg.mpr hq.le)
          rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one] at hinv
        have h2 := ENNReal.rpow_le_rpow h1 hq.le
        rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one] at h2
      have hsq := ENNReal.rpow_le_rpow hsup_q (show (0 : ℝ) ≤ 2 by norm_num)
      rw [← ENNReal.rpow_mul, show q * 2 = p by dsimp [q]; ring] at hsq
      refine hsq.trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        show (32 : ℝ≥0∞) = ENNReal.ofReal 32 by norm_num,
        ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), Real.rpow_two]
    -- Compute `∫⁻ G ^ 2 = 3 * ∫_{Ioc 0 (2π)} ‖f(R e^{iθ})‖ ^ p ≤ 6π M^p`.
    have hG_sq : ∫⁻ t, G t ^ (2 : ℝ) ≤ ENNReal.ofReal (6 * Real.pi * M ^ p) := by
      have hsq_eq : (fun t ↦ G t ^ (2 : ℝ)) =
          Set.indicator (Set.Icc (-2 * Real.pi) (4 * Real.pi))
            (fun t ↦ ENNReal.ofReal (‖f ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ p)) := by
        ext t
        by_cases ht : t ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi)
        · simp only [G, Set.indicator_of_mem ht]
          rw [ENNReal.ofReal_rpow_of_nonneg (hg_nonneg t) (show (0 : ℝ) ≤ 2 by norm_num)]
          congr 1
          dsimp [g]
          rw [← Real.rpow_mul (norm_nonneg _), show q * 2 = p by dsimp [q]; ring]
        · simp only [G, Set.indicator_of_notMem ht]
          exact ENNReal.zero_rpow_of_pos two_pos
      rw [hsq_eq, lintegral_indicator measurableSet_Icc]
      let h_p : ℝ → ℝ := fun t ↦ ‖f ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ p
      have h_p_cont : Continuous h_p := by
        have hc : Continuous (fun θ : ℝ ↦ f ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
          hf_diff.continuousOn.comp_continuous
            (continuous_const.mul (Complex.continuous_exp.comp
              (Complex.continuous_ofReal.mul continuous_const)))
            fun θ ↦ ray_mem_unitBall hR0.le hR1 θ
        exact (continuous_norm.comp hc).rpow_const fun _ ↦ Or.inr hp.le
      have h_p_per : Function.Periodic h_p (2 * Real.pi) := fun t ↦ by
        simp only [h_p, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
          Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]
      have hint_eq : ∫⁻ t in Set.Icc (-2 * Real.pi) (4 * Real.pi), ENNReal.ofReal (h_p t) =
          ENNReal.ofReal (3 * ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), h_p t) := by
        rw [← ofReal_integral_eq_lintegral_ofReal h_p_cont.integrableOn_Icc
          (ae_restrict_of_forall_mem measurableSet_Icc fun _ _ ↦
            Real.rpow_nonneg (norm_nonneg _) p)]
        congr 1
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
        have hsplit1 : ∫ t in (-2 * Real.pi)..(4 * Real.pi), h_p t =
            (∫ t in (-2 * Real.pi)..0, h_p t) + ∫ t in (0 : ℝ)..(4 * Real.pi), h_p t :=
          (intervalIntegral.integral_add_adjacent_intervals
            (h_p_cont.intervalIntegrable (-2 * Real.pi) 0)
            (h_p_cont.intervalIntegrable 0 (4 * Real.pi))).symm
        have hsplit2 : ∫ t in (0 : ℝ)..(4 * Real.pi), h_p t =
            (∫ t in (0 : ℝ)..(2 * Real.pi), h_p t) +
              ∫ t in (2 * Real.pi)..(4 * Real.pi), h_p t :=
          (intervalIntegral.integral_add_adjacent_intervals
            (h_p_cont.intervalIntegrable 0 (2 * Real.pi))
            (h_p_cont.intervalIntegrable (2 * Real.pi) (4 * Real.pi))).symm
        have hneg : ∫ t in (-2 * Real.pi)..0, h_p t = ∫ t in (0 : ℝ)..(2 * Real.pi), h_p t := by
          have := h_p_per.intervalIntegral_add_eq (-2 * Real.pi) 0
          simpa using this
        have hpos : ∫ t in (2 * Real.pi)..(4 * Real.pi), h_p t =
            ∫ t in (0 : ℝ)..(2 * Real.pi), h_p t := by
          have := h_p_per.intervalIntegral_add_eq (2 * Real.pi) 0
          rw [show 2 * Real.pi + 2 * Real.pi = 4 * Real.pi by ring, zero_add] at this
          exact this
        linarith
      rw [hint_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hMR := hM R ⟨hR0.le, hR1⟩
      rw [Complex.diskIntegralMeanLp_def] at hMR
      have hmean_nonneg : 0 ≤ (2 * Real.pi)⁻¹ * ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), h_p t :=
        mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
          (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      have hpow_le := Real.rpow_le_rpow (Real.rpow_nonneg hmean_nonneg _) hMR hp.le
      rw [← Real.rpow_mul hmean_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one] at hpow_le
      have hint_le : ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), h_p t ≤ (2 * Real.pi) * M ^ p := by
        rwa [inv_mul_le_iff₀ Real.two_pi_pos] at hpow_le
      linarith
    -- Combine pointwise bound with strong-type `(2, 2)` maximal inequality.
    calc ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          (⨆ r ∈ Set.Ico (0 : ℝ) R,
            ENNReal.ofReal ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) ^ p
        ≤ ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (32 ^ 2) * TauCeti.maximalFunction volume G θ ^ (2 : ℝ) :=
          setLIntegral_mono' measurableSet_Ioc hpt
      _ ≤ ∫⁻ θ, ENNReal.ofReal (32 ^ 2) * TauCeti.maximalFunction volume G θ ^ (2 : ℝ) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (32 ^ 2) * ∫⁻ θ, TauCeti.maximalFunction volume G θ ^ (2 : ℝ) :=
          lintegral_const_mul _ ((TauCeti.measurable_maximalFunction volume G).pow_const _)
      _ ≤ ENNReal.ofReal (32 ^ 2) *
            (TauCeti.maximalFunctionConst (Module.finrank ℝ ℝ) 2 * ∫⁻ t, G t ^ (2 : ℝ)) := by
          gcongr
          have hmax2 := TauCeti.lintegral_rpow_maximalFunction_le volume (f := G)
            (by simpa only [eNorm_eq_self] using hG_meas.aemeasurable) one_lt_two
          simpa only [eNorm_eq_self] using hmax2
      _ ≤ ENNReal.ofReal (32 ^ 2) *
            (TauCeti.maximalFunctionConst (Module.finrank ℝ ℝ) 2 *
              ENNReal.ofReal (6 * Real.pi * M ^ p)) := by
          gcongr
      _ = ENNReal.ofReal (32 ^ 2) * TauCeti.maximalFunctionConst (Module.finrank ℝ ℝ) 2 *
            ENNReal.ofReal (6 * Real.pi * M ^ p) := by
          ring
  -- Exhaust `[0, 1)` by `R n = 1 - 1 / (n + 2)` and pass to the limit by monotone convergence.
  let R : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hR_pos : ∀ n : ℕ, 0 < R n := fun n ↦ by
    dsimp [R]
    have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  have hR_lt1 : ∀ n : ℕ, R n < 1 := fun n ↦ by
    dsimp [R]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have hR_mono : Monotone R := fun m n hmn ↦ by
    dsimp [R]
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
    linarith
  let F : ℕ → ℝ → ℝ≥0∞ := fun n θ ↦
    (⨆ r ∈ Set.Ico (0 : ℝ) (R n),
      ENNReal.ofReal ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) ^ p
  have hF_meas : ∀ n, Measurable (F n) := fun n ↦ by
    have hfun : (fun θ : ℝ ↦ ⨆ r ∈ Set.Ico (0 : ℝ) (R n),
        ENNReal.ofReal ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) =
        fun θ : ℝ ↦ ⨆ q : {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) < R n},
          ENNReal.ofReal ‖f (((q.1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
      ext θ
      exact iSup_Ico_eq_iSup_rat (hR_lt1 n).le hf_diff.continuousOn θ
    refine Measurable.pow_const ?_ p
    rw [hfun]
    refine Measurable.iSup fun q ↦ ?_
    have hc : Continuous (fun θ : ℝ ↦
        ENNReal.ofReal ‖f (((q.1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) :=
      ENNReal.continuous_ofReal.comp (continuous_norm.comp
        (hf_diff.continuousOn.comp_continuous
          (continuous_const.mul (Complex.continuous_exp.comp
            (Complex.continuous_ofReal.mul continuous_const)))
          fun θ ↦ ray_mem_unitBall q.2.1 (q.2.2.trans (hR_lt1 n)) θ))
    exact hc.measurable
  have hF_mono : Monotone F := fun m n hmn θ ↦ by
    refine ENNReal.rpow_le_rpow ?_ hp.le
    refine iSup₂_le fun r hr ↦ ?_
    exact le_biSup (fun t : ℝ ↦ ENNReal.ofReal ‖f ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
      ⟨hr.1, hr.2.trans_le (hR_mono hmn)⟩
  have hsup_eq : (fun θ ↦ diskRadialMaximal f θ ^ p) = fun θ ↦ ⨆ n : ℕ, F n θ := by
    ext θ
    refine le_antisymm ?_ ?_
    · have h1 : diskRadialMaximal f θ ≤ (⨆ n : ℕ, F n θ) ^ p⁻¹ := by
        rw [diskRadialMaximal_def]
        refine iSup₂_le fun r hr ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - r))
        have hr_lt : r < R n := by
          dsimp [R]
          have h1r : 0 < 1 - r := sub_pos.mpr hr.2
          have h2 : 1 / ((n : ℝ) + 2) < 1 - r := by
            rw [div_lt_iff₀ (by positivity)]
            have h3 := (div_lt_iff₀ h1r).mp hn
            nlinarith
          linarith
        have hle : ENNReal.ofReal ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p ≤
            ⨆ k : ℕ, F k θ := by
          refine le_trans ?_ (le_iSup (fun k ↦ F k θ) n)
          exact ENNReal.rpow_le_rpow
            (le_biSup (fun t : ℝ ↦ ENNReal.ofReal ‖f ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
              ⟨hr.1, hr_lt⟩) hp.le
        have hinv := ENNReal.rpow_le_rpow hle (inv_nonneg.mpr hp.le)
        rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one] at hinv
      have h2 := ENNReal.rpow_le_rpow h1 hp.le
      rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one] at h2
    · refine iSup_le fun n ↦ ENNReal.rpow_le_rpow ?_ hp.le
      refine iSup₂_le fun r hr ↦ ?_
      exact le_biSup (fun t : ℝ ↦ ENNReal.ofReal ‖f ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
        ⟨hr.1, hr.2.trans (hR_lt1 n)⟩
  rw [hsup_eq, lintegral_iSup hF_meas hF_mono]
  refine (iSup_le fun n ↦ htrunc (hR_pos n) (hR_lt1 n)).trans_lt ?_
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_) ENNReal.ofReal_lt_top
  exact (TauCeti.maximalFunctionConst_ne_top _ _).lt_top

end PaperLib.Analysis.InnerFunctionRegularity
