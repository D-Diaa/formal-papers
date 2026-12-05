module

public import PaperLib.Analysis.Asymptotics.GevreyBorel.SokalDisk
public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelSummation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Regularized Bromwich Inversion and Laplace Reconstruction on Sokal Disks

Regularized Bromwich inversion (`bromwichBorel`) for holomorphic functions on `sokalDisk R` with
order-$0$ Gevrey-$1$ remainder bounds: contour invariance, $C^\infty$ regularity on $(0, \infty)$,
Gevrey-$1$ derivative bounds on $[0, \infty)$, Borel Taylor convergence on $[0, K^{-1})$, and exact
Borel--Laplace reconstruction on `sokalDisk R`.

## Main declarations

- `Asymptotics.bromwichBorel`, `Asymptotics.bromwichBorel_def`: regularized Bromwich integral.
- `Asymptotics.bromwichBorel_zero`, `Asymptotics.bromwichBorel_eq_of_gt`,
  `Asymptotics.contDiffOn_bromwichBorel`, `Asymptotics.norm_iteratedDeriv_bromwichBorel_le`,
  `Asymptotics.bromwichBorel_hasSum_on_Ico`: properties on $[0, \infty)$ and $[0, K^{-1})$.
- `Asymptotics.borelLaplaceSumℂ_bromwichBorel_eq`: exact Laplace reconstruction on `sokalDisk R`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace Asymptotics

/-- The regularized Bromwich inversion integral of order $1$ along $\mathrm{Re}\,\zeta = a$:
$c_0 + \frac{1}{2\pi} \int_{-\infty}^{\infty} e^{x(a + i y)} \bigl(f((a + i y)^{-1}) - c_0\bigr)\,
\frac{dy}{a + i y}$. -/
noncomputable def bromwichBorel (f : ℂ → ℂ) (c : ℕ → ℂ) (a x : ℝ) : ℂ :=
  c 0 + ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ y : ℝ, Complex.exp ((x : ℂ) * ((a : ℂ) + (y : ℂ) * Complex.I)) *
      (f ((a : ℂ) + (y : ℂ) * Complex.I)⁻¹ - c 0) / ((a : ℂ) + (y : ℂ) * Complex.I)

/-- Definitional unfolding of `bromwichBorel`. -/
theorem bromwichBorel_def :
    bromwichBorel = fun (f : ℂ → ℂ) (c : ℕ → ℂ) (a x : ℝ) ↦ c 0 + ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ y : ℝ, Complex.exp ((x : ℂ) * ((a : ℂ) + (y : ℂ) * Complex.I)) *
        (f ((a : ℂ) + (y : ℂ) * Complex.I)⁻¹ - c 0) / ((a : ℂ) + (y : ℂ) * Complex.I) := by
  rfl

private noncomputable abbrev vpt (a y : ℝ) : ℂ := (a : ℂ) + (y : ℂ) * Complex.I

private noncomputable abbrev tpi : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹

private abbrev BHyp (R C K : ℝ) (f : ℂ → ℂ) (c : ℕ → ℂ) : Prop :=
  0 < R ∧ 0 ≤ C ∧ 0 < K ∧ DifferentiableOn ℂ f (sokalDisk R) ∧ HasSokalRemainderBound R C K 0 f c

section Bromwich
variable {R C K : ℝ} {f : ℂ → ℂ} {c : ℕ → ℂ}

private def taylorRem (f : ℂ → ℂ) (c : ℕ → ℂ) (q : ℕ) (z : ℂ) : ℂ :=
  f z - ∑ k ∈ range q, c k * z ^ k

private noncomputable def bromwichJ (f : ℂ → ℂ) (c : ℕ → ℂ) (q j : ℕ) (a x : ℝ) : ℂ :=
  ∫ y : ℝ, Complex.exp ((x : ℂ) * vpt a y) * (vpt a y) ^ j * taylorRem f c q (vpt a y)⁻¹ /
    vpt a y

private noncomputable def bromwichQ (f : ℂ → ℂ) (c : ℕ → ℂ) (q : ℕ) (a x : ℝ) : ℂ :=
  (∑ k ∈ range q, (c k / (k.factorial : ℂ)) * (x : ℂ) ^ k) + tpi * bromwichJ f c q 0 a x

private lemma bromwichBorel_eq_bromwichQ_one (f : ℂ → ℂ) (c : ℕ → ℂ) (a x : ℝ) :
    bromwichBorel f c a x = bromwichQ f c 1 a x := by
  unfold bromwichBorel bromwichQ bromwichJ taylorRem; simp [tpi, vpt]

private lemma vpt_sq_norm (a y : ℝ) : ‖vpt a y‖ ^ 2 = a ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]

private lemma re_le_norm (ζ : ℂ) : ζ.re ≤ ‖ζ‖ := (le_abs_self _).trans (Complex.abs_re_le_norm ζ)

private lemma vpt_ne_zero {a : ℝ} (ha : 0 < a) (y : ℝ) : vpt a y ≠ 0 := fun h0 ↦ by
  have := congrArg Complex.re h0; simp at this; linarith

private lemma exp_vpt_re (x a y : ℝ) : ((x : ℂ) * vpt a y).re = x * a := by
  rw [Complex.re_ofReal_mul]; simp

private lemma inv_mem_sokalDisk_of_re_gt (hR : 0 < R) {ζ : ℂ} (hζ : R⁻¹ < ζ.re) :
    ζ ≠ 0 ∧ ζ⁻¹ ∈ sokalDisk R := by
  have hpos : 0 < ζ.re := (inv_pos.mpr hR).trans hζ
  have hne : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  exact ⟨hne, mem_sokalDisk_iff.mpr ⟨inv_ne_zero hne, by simpa [inv_inv] using hζ⟩⟩

private lemma differentiableAt_taylorRem_inv (hR : 0 < R)
    (hf_holo : DifferentiableOn ℂ f (sokalDisk R)) (q : ℕ) {ζ : ℂ} (hζ : R⁻¹ < ζ.re) :
    DifferentiableAt ℂ (fun w ↦ taylorRem f c q w⁻¹) ζ :=
  let ⟨hne, hmem⟩ := inv_mem_sokalDisk_of_re_gt hR hζ
  ((hf_holo.differentiableAt ((isOpen_sokalDisk R).mem_nhds hmem)).sub (DifferentiableAt.fun_sum
    fun k _ ↦ (differentiableAt_const _).mul (differentiableAt_pow k))).comp ζ
    (differentiableAt_inv hne)

private lemma exp_taylorRem_diffOn (hR : 0 < R) (hf_holo : DifferentiableOn ℂ f (sokalDisk R))
    (x : ℝ) : DifferentiableOn ℂ (fun ζ ↦ Complex.exp ((x : ℂ) * ζ) * taylorRem f c 1 ζ⁻¹ / ζ)
      {ζ : ℂ | R⁻¹ < ζ.re} := fun ζ (hζ : R⁻¹ < ζ.re) ↦
  (((differentiableAt_id.const_mul (x : ℂ)).cexp.mul
    (differentiableAt_taylorRem_inv hR hf_holo 1 hζ)).div differentiableAt_id
      (inv_mem_sokalDisk_of_re_gt hR hζ).1).differentiableWithinAt

private lemma norm_taylorRem_inv_le (h : BHyp R C K f c) (q : ℕ) {ζ : ℂ} (hζ : R⁻¹ < ζ.re) :
    ‖taylorRem f c q ζ⁻¹‖ ≤ C * K ^ q * (q.factorial : ℝ) / ‖ζ‖ ^ q := by
  have hb := hasSokalRemainderBound_iff.mp h.2.2.2.2 q (Nat.zero_le q) ζ⁻¹
    (inv_mem_sokalDisk_of_re_gt h.1 hζ).2
  rw [norm_inv, inv_pow] at hb; exact hb.trans_eq (by rw [div_eq_mul_inv]; ring)

private lemma integrable_inv_add_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : ℝ ↦ (a ^ 2 + y ^ 2)⁻¹) volume :=
  ((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha.ne')).const_mul (a⁻¹ ^ 2)).congr
    (Eventually.of_forall fun y ↦ by dsimp; field_simp [ha.ne'])

private lemma integral_inv_add_sq {a : ℝ} (ha : 0 < a) :
    (∫ y : ℝ, (a ^ 2 + y ^ 2)⁻¹) = Real.pi / a := by
  rw [show (fun y : ℝ ↦ (a ^ 2 + y ^ 2)⁻¹) = fun y ↦ a⁻¹ ^ 2 * ((1 + (a⁻¹ * y) ^ 2)⁻¹) by
      ext y; field_simp [ha.ne'], integral_const_mul,
    Measure.integral_comp_mul_left (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) a⁻¹,
    integral_univ_inv_one_add_sq, inv_inv, abs_of_pos ha, smul_eq_mul]; field_simp [ha.ne']

private lemma integrable_vertical_bound {E : Type*} [NormedAddCommGroup E] {a M : ℝ} (ha : 0 < a)
    {g : ℝ → E} (hg : Continuous g) (hbd : ∀ y : ℝ, ‖g y‖ ≤ M * (a ^ 2 + y ^ 2)⁻¹) :
    Integrable g volume :=
  ((integrable_inv_add_sq ha).const_mul M).mono' hg.aestronglyMeasurable (Eventually.of_forall hbd)

private lemma vertical_integral_eq_of_gt {g : ℂ → ℂ} {σ a₁ a₂ M : ℝ} (ha₁ : σ < a₁)
    (ha₁₂ : a₁ ≤ a₂) (hM : 0 ≤ M) (hg_diff : DifferentiableOn ℂ g {ζ : ℂ | σ < ζ.re})
    (hg_bd : ∀ ζ : ℂ, a₁ ≤ ζ.re → ζ.re ≤ a₂ → 0 < ‖ζ‖ → ‖g ζ‖ ≤ M / ‖ζ‖ ^ 2)
    (ha₁_pos : 0 < a₁) : (∫ y : ℝ, g (vpt a₁ y)) = ∫ y : ℝ, g (vpt a₂ y) := by
  rcases ha₁₂.eq_or_lt with rfl | hlt; · rfl
  have hint (a : ℝ) (h1 : a₁ ≤ a) (h2 : a ≤ a₂) : Integrable (fun y ↦ g (vpt a y)) volume :=
    integrable_vertical_bound (ha₁_pos.trans_le h1)
      (hg_diff.continuousOn.comp_continuous (by fun_prop) fun y ↦ by simp; linarith) fun y ↦
        (hg_bd _ (by simp [h1]) (by simp [h2]) ((ha₁_pos.trans_le h1).trans_le
          (by simpa using re_le_norm (vpt a y)))).trans_eq (by rw [vpt_sq_norm, div_eq_mul_inv])
  have hrect (Y : ℝ) : ((∫ u in a₁..a₂, g (vpt u (-Y))) - (∫ u in a₁..a₂, g (vpt u Y)) +
      Complex.I • ∫ y in (-Y)..Y, g (vpt a₂ y)) - Complex.I • ∫ y in (-Y)..Y, g (vpt a₁ y) = 0 := by
    simpa [vpt] using Complex.integral_boundary_rect_eq_zero_of_differentiableOn g (vpt a₁ (-Y))
      (vpt a₂ Y) (hg_diff.mono fun ζ hζ ↦ ha₁.trans_le
        ((uIcc_of_le ha₁₂ ▸ (by simpa using hζ.1 : ζ.re ∈ uIcc a₁ a₂)).1))
  have hhoriz (s : ℝ) (hs : s = 1 ∨ s = -1) :
      Tendsto (fun Y : ℝ ↦ ∫ u in a₁..a₂, g (vpt u (s * Y))) atTop (𝓝 0) := by
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    refine squeeze_zero_norm' (a := fun Y : ℝ ↦ M * (a₂ - a₁) / Y ^ 2) ?_
      (by simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M / Y ^ 2) ?_).trans_eq
      (by rw [abs_of_pos (sub_pos.mpr hlt)]; ring)
    rw [uIoc_of_le ha₁₂]; intro u hu
    have him : Y ≤ ‖vpt u (s * Y)‖ := by
      simpa [abs_mul, hs_abs, abs_of_pos hY] using Complex.abs_im_le_norm (vpt u (s * Y))
    exact (hg_bd _ (by simp [hu.1.le]) (by simp [hu.2]) (hY.trans_le him)).trans
      (div_le_div_of_nonneg_left hM (sq_pos_of_pos hY) (pow_le_pow_left₀ hY.le him 2))
  have ht (a : ℝ) (h1 : a₁ ≤ a) (h2 : a ≤ a₂) :=
    intervalIntegral_tendsto_integral (hint a h1 h2) tendsto_neg_atTop_atBot tendsto_id
  have htop := hhoriz 1 (Or.inl rfl); have hbot := hhoriz (-1) (Or.inr rfl)
  simp only [one_mul, neg_one_mul] at htop hbot
  have hzero := tendsto_nhds_unique (((hbot.sub htop).add ((ht a₂ ha₁₂ le_rfl).const_smul
    Complex.I)).sub ((ht a₁ le_rfl ha₁₂).const_smul Complex.I)) (tendsto_const_nhds.congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun Y _ ↦ (hrect Y).symm))
  simp only [sub_zero, zero_add, smul_eq_mul, ← mul_sub, mul_eq_zero, Complex.I_ne_zero,
    false_or, sub_eq_zero] at hzero; exact hzero.symm

private lemma vertical_integral_eq_zero {g : ℂ → ℂ} {σ a M : ℝ} (ha : σ < a) (ha_pos : 0 < a)
    (hM : 0 ≤ M) (hg_diff : DifferentiableOn ℂ g {ζ : ℂ | σ < ζ.re})
    (hg_bd : ∀ ζ : ℂ, a ≤ ζ.re → 0 < ‖ζ‖ → ‖g ζ‖ ≤ M / ‖ζ‖ ^ 2) : (∫ y : ℝ, g (vpt a y)) = 0 := by
  refine norm_le_zero_iff.mp (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  let b : ℝ := max a ((M + 1) * Real.pi / ε); have hb : a ≤ b := le_max_left _ _
  have hb_pos : 0 < b := ha_pos.trans_le hb
  have hle (y : ℝ) : ‖g (vpt b y)‖ ≤ M * (b ^ 2 + y ^ 2)⁻¹ :=
    (hg_bd _ (by simp [hb]) (hb_pos.trans_le (by simpa using re_le_norm (vpt b y)))).trans_eq
      (by rw [vpt_sq_norm, div_eq_mul_inv])
  have hint := (integrable_vertical_bound hb_pos (hg_diff.continuousOn.comp_continuous
    (by fun_prop) fun y ↦ by simp; linarith) hle).norm
  have h1 : ‖∫ y : ℝ, g (vpt b y)‖ ≤ M * Real.pi / b :=
    ((norm_integral_le_integral_norm _).trans (integral_mono hint ((integrable_inv_add_sq
      hb_pos).const_mul M) hle)).trans_eq (by rw [integral_const_mul, integral_inv_add_sq hb_pos,
      mul_div_assoc])
  rw [vertical_integral_eq_of_gt ha hb hM hg_diff (fun ζ h1 _ hn ↦ hg_bd ζ h1 hn) ha_pos, zero_add]
  exact h1.trans_lt ((div_lt_div_of_pos_right (by linarith [Real.pi_pos] :
      M * Real.pi < (M + 1) * Real.pi) hb_pos).trans_le ((div_le_div_of_nonneg_left (by positivity)
    (by positivity) (le_max_right _ _)).trans_eq
    (by field_simp [show (M + 1 : ℝ) ≠ 0 by positivity, Real.pi_ne_zero, hε.ne'])))

private lemma bromwich_zero_integral_eq_zero (h : BHyp R C K f c) {a : ℝ} (ha : R⁻¹ < a) {q : ℕ}
    (hq : 1 ≤ q) : (∫ y : ℝ, taylorRem f c q (vpt a y)⁻¹ / vpt a y) = 0 := by
  have ⟨hR, hC, hK, hf_holo, _⟩ := h; have ha_pos : 0 < a := (inv_pos.mpr hR).trans ha
  refine vertical_integral_eq_zero (g := fun ζ ↦ taylorRem f c q ζ⁻¹ / ζ) ha ha_pos
    (by positivity : 0 ≤ C * K ^ q * (q.factorial : ℝ) / a ^ (q - 1))
    (fun ζ (hζ : R⁻¹ < ζ.re) ↦ ((differentiableAt_taylorRem_inv hR hf_holo q hζ).div
      differentiableAt_id (inv_mem_sokalDisk_of_re_gt hR hζ).1).differentiableWithinAt)
    fun ζ h1 _ ↦ by
      have hnorm_ge : a ≤ ‖ζ‖ := h1.trans (re_le_norm ζ); rw [norm_div]
      refine (div_le_div_of_nonneg_right (norm_taylorRem_inv_le h q (ha.trans_le h1))
        (norm_nonneg _)).trans ?_
      rw [div_div, show ‖ζ‖ ^ q * ‖ζ‖ = ‖ζ‖ ^ (q - 1) * ‖ζ‖ ^ 2 by
        rw [← pow_succ, ← pow_add, show q - 1 + 2 = q + 1 by omega], ← div_div]; gcongr

private lemma vertical_inv_pow_integral_eq_zero {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    (∫ y : ℝ, ((vpt a y) ^ (k + 1))⁻¹) = 0 := by
  refine vertical_integral_eq_zero (σ := 0) (g := fun ζ : ℂ ↦ (ζ ^ (k + 1))⁻¹) ha ha
    (by positivity : 0 ≤ (1 : ℝ) / a ^ (k - 1))
    (fun ζ (hζ : 0 < ζ.re) ↦ ((differentiableAt_pow (k + 1)).inv
      (pow_ne_zero _ fun h0 ↦ by simp [h0] at hζ)).differentiableWithinAt) fun ζ h1 _ ↦ by
      have hnorm_ge : a ≤ ‖ζ‖ := h1.trans (re_le_norm ζ)
      rw [norm_inv, norm_pow, show k + 1 = (k - 1) + 2 by omega, pow_add, mul_inv, ← one_div,
        ← div_eq_mul_inv]; gcongr

private lemma monomial_bromwich_one {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    tpi * (∫ y : ℝ, Complex.exp ((x : ℂ) * vpt a y) / (vpt a y) ^ 2) = (x : ℂ) := by
  let g : ℂ → ℂ := fun z ↦ Complex.exp (-(x : ℂ) * z); let F : ℂ → ℂ := dslope g (a : ℂ)
  have hF_diff : Differentiable ℂ F := differentiableOn_univ.mp <| (Complex.differentiableOn_dslope
    (isOpen_univ.mem_nhds trivial)).mpr ((differentiable_id.const_mul _).cexp.differentiableOn)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (a : ℂ) (a / 2)).image
    hF_diff.continuous).isBounded.exists_norm_le
  have hF_hardy : Complex.IsInHalfPlaneHardy F := by
    refine Complex.isInHalfPlaneHardy_of_norm_le_div hF_diff.continuous.continuousOn
      hF_diff.differentiableOn ⟨max (max M 0 * (1 + 2 * a)) (2 * (2 / a + 3)), fun s hs ↦ ?_⟩
    rw [Complex.mem_closedRightHalfPlane_iff] at hs
    by_cases hball : s ∈ Metric.closedBall (a : ℂ) (a / 2)
    · have hs_norm : ‖s‖ ≤ 2 * a := by
        rw [Metric.mem_closedBall, Complex.dist_eq] at hball
        exact (by ring_nf : ‖s‖ = ‖(s - (a : ℂ)) + (a : ℂ)‖).trans_le ((norm_add_le _ _).trans
          (by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]; linarith))
      exact (((hM (F s) ⟨s, hball, rfl⟩).trans (le_max_left M 0)).trans ((le_div_iff₀
        (by positivity)).mpr (mul_le_mul_of_nonneg_left (by linarith) (le_max_right M 0)))).trans
          (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    · rw [Metric.mem_closedBall, Complex.dist_eq, not_le] at hball
      have hsne : s ≠ (a : ℂ) := fun h0 ↦ by subst h0; simp at hball; linarith
      have hgb (z : ℂ) (hz : 0 ≤ z.re) : ‖g z‖ ≤ 1 := by
        simp only [g, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      have hFn : ‖F s‖ ≤ 2 / ‖s - (a : ℂ)‖ := by
        rw [show F s = (g s - g (a : ℂ)) / (s - (a : ℂ)) by
          dsimp [F]; rw [dslope_of_ne g hsne, slope_def_field], norm_div]
        exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
          (by linarith [hgb s hs, hgb (a : ℂ) (by simp [ha.le])])) (norm_nonneg _)
      have htri : ‖s‖ ≤ ‖s - (a : ℂ)‖ + a := by
        simpa [Complex.norm_real, Real.norm_of_nonneg ha.le] using norm_add_le (s - (a : ℂ)) (a : ℂ)
      have h2a : 1 ≤ (2 / a) * ‖s - (a : ℂ)‖ := (by field_simp [ha.ne'] :
        (1 : ℝ) = (2 / a) * (a / 2)).trans_le (mul_le_mul_of_nonneg_left hball.le (by positivity))
      exact (hFn.trans ((div_le_div_iff₀ ((half_pos ha).trans hball) (by positivity)).mpr
        (by linear_combination 2 * (by nlinarith : 1 + ‖s‖ ≤ (2 / a + 3) * ‖s - (a : ℂ)‖)))).trans
          (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  have hcauchy := Complex.integral_inv_sub_smul_imagAxisMeasure hF_hardy (s₀ := (a : ℂ))
    (by simp [Complex.mem_openRightHalfPlane_iff, ha])
  have hFa : F (a : ℂ) = -(x : ℂ) * Complex.exp (-(x : ℂ) * (a : ℂ)) := by
    dsimp [F]; rw [dslope_same]; exact (by simpa [g, mul_comm] using
      ((hasDerivAt_id (a : ℂ)).const_mul (-(x : ℂ))).cexp : HasDerivAt g _ _).deriv
  rw [Complex.integral_imagAxisMeasure_eq, ← integral_neg_eq_self (fun ω : ℝ ↦
    ((a : ℂ) - Complex.I * (ω : ℂ))⁻¹ • F (Complex.I * (ω : ℂ))) volume, hFa] at hcauchy
  have hcongr : (fun ω : ℝ ↦ ((a : ℂ) - Complex.I * ((-ω : ℝ) : ℂ))⁻¹ •
      F (Complex.I * ((-ω : ℝ) : ℂ))) = fun y : ℝ ↦ -Complex.exp (-(x : ℂ) * (a : ℂ)) *
        ((Complex.exp ((x : ℂ) * vpt a y) - 1) / (vpt a y) ^ 2) := by
    ext y; have hne : Complex.I * ((-y : ℝ) : ℂ) ≠ (a : ℂ) := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith
    dsimp only [F, smul_eq_mul]; rw [dslope_of_ne g hne, slope_def_field]; simp only [g]
    rw [Complex.ofReal_neg, show Complex.exp (-(x : ℂ) * (Complex.I * -(y : ℂ))) =
        Complex.exp (-(x : ℂ) * (a : ℂ)) * Complex.exp ((x : ℂ) * vpt a y) by
        rw [← Complex.exp_add]; congr 1; ring,
      show (a : ℂ) - Complex.I * -(y : ℂ) = vpt a y by ring,
      show Complex.I * -(y : ℂ) - (a : ℂ) = -(vpt a y) by ring]; field_simp [vpt_ne_zero ha y]
  rw [hcongr, integral_const_mul, Complex.real_smul, Complex.ofReal_inv] at hcauchy
  have hcauchy' : tpi * (∫ y : ℝ, (Complex.exp ((x : ℂ) * vpt a y) - 1) / (vpt a y) ^ 2) = x :=
    mul_left_cancel₀ (neg_ne_zero.mpr (Complex.exp_ne_zero _)) (by linear_combination hcauchy)
  have hint1 : Integrable (fun y ↦ Complex.exp ((x : ℂ) * vpt a y) / (vpt a y) ^ 2) volume :=
    integrable_vertical_bound (M := Real.exp (x * a)) ha (Continuous.div (by fun_prop) (by fun_prop)
      fun y ↦ pow_ne_zero 2 (vpt_ne_zero ha y)) fun y ↦ by
        rw [norm_div, Complex.norm_exp, exp_vpt_re]; simp [vpt_sq_norm, div_eq_mul_inv]
  have hint2 : Integrable (fun y : ℝ ↦ ((vpt a y) ^ 2)⁻¹) volume :=
    integrable_vertical_bound (M := 1) ha (Continuous.inv₀ (by fun_prop) fun y ↦
      pow_ne_zero 2 (vpt_ne_zero ha y)) fun y ↦ by rw [norm_inv, norm_pow, vpt_sq_norm, one_mul]
  rwa [show (fun y : ℝ ↦ (Complex.exp ((x : ℂ) * vpt a y) - 1) / (vpt a y) ^ 2) = fun y : ℝ ↦
      Complex.exp ((x : ℂ) * vpt a y) / (vpt a y) ^ 2 - ((vpt a y) ^ 2)⁻¹ from funext fun y ↦ by
      rw [sub_div, one_div], integral_sub hint1 hint2, vertical_inv_pow_integral_eq_zero ha le_rfl,
    sub_zero] at hcauchy'

private lemma hasDerivAt_vertical_exp_integral {H : ℝ → ℂ} {a B₀ B₁ : ℝ} (ha : 0 < a)
    (hH_cont : Continuous H) (hH₀ : ∀ y : ℝ, ‖H y‖ ≤ B₀ * (a ^ 2 + y ^ 2)⁻¹)
    (hH₁ : ∀ y : ℝ, ‖vpt a y * H y‖ ≤ B₁ * (a ^ 2 + y ^ 2)⁻¹) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ y : ℝ, Complex.exp ((u : ℂ) * vpt a y) * H y)
      (∫ y : ℝ, Complex.exp ((x : ℂ) * vpt a y) * (vpt a y * H y)) x := by
  let F : ℝ → ℝ → ℂ := fun v y ↦ Complex.exp ((v : ℂ) * vpt a y) * H y
  let F' : ℝ → ℝ → ℂ := fun v y ↦ Complex.exp ((v : ℂ) * vpt a y) * (vpt a y * H y)
  have hF_int (v : ℝ) : Integrable (F v) volume := integrable_vertical_bound
    (M := Real.exp (v * a) * B₀) ha (by dsimp [F]; fun_prop : Continuous (F v)) fun y ↦ by
      dsimp [F]; rw [norm_mul, Complex.norm_exp, exp_vpt_re, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hH₀ y) (by positivity)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball x 1)
    (Metric.ball_mem_nhds x zero_lt_one) (Eventually.of_forall fun v ↦
      (hF_int v).aestronglyMeasurable) (hF_int x) (by dsimp [F']; fun_prop : Continuous (F' x)
      ).aestronglyMeasurable (Eventually.of_forall fun y v hv ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hv; have hva : v * a ≤ (|x| + 1) * a :=
        mul_le_mul_of_nonneg_right (by linarith [abs_sub_lt_iff.mp hv, le_abs_self x]) ha.le
      dsimp [F']; rw [norm_mul, Complex.norm_exp, exp_vpt_re]
      exact (mul_le_mul (Real.exp_le_exp.mpr hva) (hH₁ y) (norm_nonneg _)
        (by positivity)).trans_eq (by ring))
    ((integrable_inv_add_sq ha).const_mul (Real.exp ((|x| + 1) * a) * B₁))
    (Eventually.of_forall fun y v _ ↦ (((Complex.ofRealCLM.hasDerivAt.mul_const
      (vpt a y)).cexp.mul_const (H y)).congr_deriv (by dsimp [F']; simp; ring)))).2

private lemma monomial_bromwich_integral {k : ℕ} (hk : 1 ≤ k) {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    tpi * (∫ y : ℝ, Complex.exp ((x : ℂ) * vpt a y) / (vpt a y) ^ (k + 1)) =
      (x : ℂ) ^ k / (k.factorial : ℂ) := by
  induction k, hk using Nat.le_induction generalizing x with
  | base => simpa using monomial_bromwich_one ha hx
  | succ k hk ih =>
      let M : ℝ → ℂ := fun u ↦ tpi *
        ∫ y : ℝ, Complex.exp ((u : ℂ) * vpt a y) * ((vpt a y) ^ (k + 2))⁻¹
      have hderiv (u : ℝ) : HasDerivAt M
          (tpi * ∫ y : ℝ, Complex.exp ((u : ℂ) * vpt a y) / (vpt a y) ^ (k + 1)) u := by
        have hb (m : ℕ) (y : ℝ) : ‖((vpt a y) ^ (m + 2))⁻¹‖ ≤ a⁻¹ ^ m * (a ^ 2 + y ^ 2)⁻¹ := by
          have hn : a ≤ ‖vpt a y‖ := by simpa using re_le_norm (vpt a y)
          rw [norm_inv, norm_pow, pow_add _ m 2, vpt_sq_norm, mul_inv, ← inv_pow]; gcongr
        refine ((hasDerivAt_vertical_exp_integral (H := fun y ↦ ((vpt a y) ^ (k + 2))⁻¹)
          (B₀ := a⁻¹ ^ k) (B₁ := a⁻¹ ^ (k - 1)) ha (Continuous.inv₀ (by fun_prop) fun y ↦
            pow_ne_zero _ (vpt_ne_zero ha y)) (hb k) (fun y ↦ by
              rw [show vpt a y * ((vpt a y) ^ (k + 2))⁻¹ = ((vpt a y) ^ (k - 1 + 2))⁻¹ by
                rw [show k - 1 + 2 = k + 1 by omega, pow_succ _ (k + 1)]
                field_simp [vpt_ne_zero ha y]]; exact hb (k - 1) y) u).const_mul tpi
          ).congr_deriv (congrArg _ (integral_congr_ae (Eventually.of_forall fun y ↦ by
            dsimp only; rw [pow_succ _ (k + 1)]; field_simp [vpt_ne_zero ha y])))
      let P : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)
      have hP_deriv (u : ℝ) : HasDerivAt P ((u : ℂ) ^ k / (k.factorial : ℂ)) u := by
        refine ((Complex.ofRealCLM.hasDerivAt.pow (k + 1)).div_const _).congr_deriv ?_
        have h1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : (k : ℝ) + 1 ≠ 0)
        have h2 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        simp only [Nat.add_sub_cancel, Complex.ofRealCLM_apply]
        rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; field_simp [h1, h2]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x)
        (f := fun u ↦ M u - P u) (f' := fun _ ↦ (0 : ℂ)) (fun u hu ↦ by
          rw [uIcc_of_le hx] at hu
          exact ((hderiv u).sub (hP_deriv u)).congr_deriv (by rw [ih hu.1, sub_self]))
        intervalIntegrable_const
      simp only [intervalIntegral.integral_zero, show M 0 = P 0 by simp [M, P,
        vertical_inv_pow_integral_eq_zero ha (by omega : 1 ≤ k + 1)], sub_self, sub_zero] at hftc
      simpa [M, P, div_eq_mul_inv] using sub_eq_zero.mp hftc.symm

private lemma bromwich_rem_kernel_bound (h : BHyp R C K f c) {q j : ℕ} (hqj : j + 1 ≤ q) {a : ℝ}
    (ha : R⁻¹ < a) (y : ℝ) : ‖(vpt a y) ^ j * taylorRem f c q (vpt a y)⁻¹ / vpt a y‖ ≤
      (C * K ^ q * (q.factorial : ℝ) / a ^ (q - j - 1)) * (a ^ 2 + y ^ 2)⁻¹ := by
  have ⟨hR, hC, hK, _, _⟩ := h; have ha_pos : 0 < a := (inv_pos.mpr hR).trans ha
  let ζ : ℂ := vpt a y; have hζ_pos : 0 < ‖ζ‖ := ha_pos.trans_le (by simpa [ζ] using re_le_norm ζ)
  have hpow : ‖ζ‖ ^ q * ‖ζ‖ = ‖ζ‖ ^ j * ‖ζ‖ ^ (q - j - 1) * ‖ζ‖ ^ 2 := by
    rw [← pow_succ, ← pow_add, ← pow_add]; congr 1; omega
  rw [norm_div, norm_mul, norm_pow]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (norm_taylorRem_inv_le h q (by simp [ha])) (by positivity)) (norm_nonneg _)).trans ?_
  have hvy : ‖vpt a y‖ = ‖ζ‖ := rfl
  rw [hvy, mul_div_assoc, div_div, hpow, ← mul_div_assoc,
    show ‖ζ‖ ^ j * (C * K ^ q * (q.factorial : ℝ)) / (‖ζ‖ ^ j * ‖ζ‖ ^ (q - j - 1) * ‖ζ‖ ^ 2) =
      (C * K ^ q * (q.factorial : ℝ) / ‖ζ‖ ^ (q - j - 1)) * (‖ζ‖ ^ 2)⁻¹ by
      field_simp [pow_ne_zero j hζ_pos.ne']]
  dsimp [ζ]; rw [← vpt_sq_norm]; gcongr; simpa [ζ] using re_le_norm ζ

private lemma continuous_bromwich_rem_kernel (hR : 0 < R)
    (hf_holo : DifferentiableOn ℂ f (sokalDisk R)) (q j : ℕ) {a : ℝ} (ha : R⁻¹ < a) :
    Continuous fun y : ℝ ↦ (vpt a y) ^ j * taylorRem f c q (vpt a y)⁻¹ / vpt a y := by
  have ha_pos : 0 < a := (inv_pos.mpr hR).trans ha
  have hf_cont : Continuous fun y : ℝ ↦ f (vpt a y)⁻¹ :=
    hf_holo.continuousOn.comp_continuous (Continuous.inv₀ (by fun_prop) (vpt_ne_zero ha_pos))
      fun y ↦ (inv_mem_sokalDisk_of_re_gt hR (by simp [ha])).2
  exact Continuous.div ((by fun_prop : Continuous _).mul (hf_cont.sub (continuous_finsetSum _
    fun k _ ↦ continuous_const.mul ((Continuous.inv₀ (by fun_prop) (vpt_ne_zero ha_pos)).pow k))))
    (by fun_prop) (vpt_ne_zero ha_pos)

private lemma integrable_bromwich_rem (h : BHyp R C K f c) {q j : ℕ} (hqj : j + 1 ≤ q) {a : ℝ}
    (ha : R⁻¹ < a) (x : ℝ) : Integrable (fun y : ℝ ↦
      Complex.exp ((x : ℂ) * vpt a y) * (vpt a y) ^ j * taylorRem f c q (vpt a y)⁻¹ / vpt a y)
      volume := by
  have ⟨hR, hC, hK, hf_holo, _⟩ := h; have ha_pos : 0 < a := (inv_pos.mpr hR).trans ha
  have hcont : Continuous fun y : ℝ ↦ Complex.exp ((x : ℂ) * vpt a y) *
      ((vpt a y) ^ j * taylorRem f c q (vpt a y)⁻¹ / vpt a y) :=
    (by fun_prop : Continuous _).mul (continuous_bromwich_rem_kernel hR hf_holo q j ha)
  exact (integrable_vertical_bound
    (M := Real.exp (x * a) * (C * K ^ q * (q.factorial : ℝ) / a ^ (q - j - 1))) ha_pos hcont
    fun y ↦ by rw [norm_mul, Complex.norm_exp, exp_vpt_re, mul_assoc]; exact
      mul_le_mul_of_nonneg_left (bromwich_rem_kernel_bound h hqj ha y) (by positivity)).congr
    (Eventually.of_forall fun y ↦ by dsimp; ring)

private lemma bromwichBorel_eq_bromwichQ (h : BHyp R C K f c) {q : ℕ} (hq : 1 ≤ q) {a x : ℝ}
    (ha : R⁻¹ < a) (hx : 0 ≤ x) : bromwichBorel f c a x = bromwichQ f c q a x := by
  have ⟨hR, _, _, _, _⟩ := h; have ha_pos : 0 < a := (inv_pos.mpr hR).trans ha
  induction q, hq using Nat.le_induction with
  | base => exact bromwichBorel_eq_bromwichQ_one f c a x
  | succ q hq ih =>
      rw [ih]; unfold bromwichQ bromwichJ; simp only [pow_zero, mul_one]
      have hi_q := integrable_bromwich_rem h (q := q) (j := 0) (by omega) ha x
      have hi_q1 := integrable_bromwich_rem h (q := q + 1) (j := 0) (by omega) ha x
      simp only [pow_zero, mul_one] at hi_q hi_q1
      have hcongr : (fun y : ℝ ↦ Complex.exp ((x : ℂ) * vpt a y) *
            taylorRem f c q (vpt a y)⁻¹ / vpt a y) = fun y : ℝ ↦ Complex.exp ((x : ℂ) * vpt a y) *
            taylorRem f c (q + 1) (vpt a y)⁻¹ / vpt a y +
              c q * (Complex.exp ((x : ℂ) * vpt a y) / (vpt a y) ^ (q + 1)) := by
        ext y; let ζ : ℂ := vpt a y
        have hs : taylorRem f c q ζ⁻¹ = taylorRem f c (q + 1) ζ⁻¹ + c q * (ζ⁻¹) ^ q := by
          unfold taylorRem; rw [sum_range_succ]; ring
        change Complex.exp ((x : ℂ) * ζ) * taylorRem f c q ζ⁻¹ / ζ = Complex.exp ((x : ℂ) * ζ) *
          taylorRem f c (q + 1) ζ⁻¹ / ζ + c q * (Complex.exp ((x : ℂ) * ζ) / ζ ^ (q + 1))
        rw [hs, inv_pow, pow_succ ζ q]; field_simp [vpt_ne_zero ha_pos y]
      have hi_mon : Integrable (fun y : ℝ ↦ c q *
          (Complex.exp ((x : ℂ) * vpt a y) / (vpt a y) ^ (q + 1))) volume :=
        (hi_q.sub hi_q1).congr (Eventually.of_forall fun y ↦ by
          have hy := congrFun hcongr y; simp only [Pi.sub_apply]; linear_combination hy)
      rw [hcongr, integral_add hi_q1 hi_mon, integral_const_mul, sum_range_succ]
      linear_combination c q * monomial_bromwich_integral hq ha_pos hx

private lemma factorial_mul_exp_le {q : ℕ} (hq : 1 ≤ q) :
    (q.factorial : ℝ) * Real.exp q ≤ Real.exp 1 * (q : ℝ) ^ (q + 1) := by
  induction q, hq using Nat.le_induction with
  | base => simp
  | succ q hq ih =>
      have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
      have h1 : (q : ℝ) / ((q : ℝ) + 1) ≤ Real.exp (-1 / ((q : ℝ) + 1)) := by
        simpa [show -1 / ((q : ℝ) + 1) + 1 = (q : ℝ) / ((q : ℝ) + 1) by
          field_simp [hq1.ne']; ring] using Real.add_one_le_exp (-1 / ((q : ℝ) + 1))
      have h2 : ((q : ℝ) / ((q : ℝ) + 1)) ^ (q + 1) ≤ (Real.exp 1)⁻¹ :=
        (pow_le_pow_left₀ (by positivity) h1 _).trans_eq <| (Real.exp_nat_mul _ _).symm.trans
          (by rw [← Real.exp_neg]; congr 1; push_cast; field_simp [hq1.ne'])
      have h3 : Real.exp 1 * (q : ℝ) ^ (q + 1) ≤ ((q : ℝ) + 1) ^ (q + 1) := by
        rw [div_pow, div_le_iff₀ (pow_pos hq1 _)] at h2
        exact (mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le).trans_eq
          (by rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero 1), one_mul])
      rw [Nat.factorial_succ, Nat.cast_mul, show Real.exp ((q + 1 : ℕ) : ℝ) =
        Real.exp q * Real.exp 1 by push_cast; exact Real.exp_add q 1]; push_cast
      calc ((q : ℝ) + 1) * (q.factorial : ℝ) * (Real.exp q * Real.exp 1)
          = Real.exp 1 * ((q : ℝ) + 1) * ((q.factorial : ℝ) * Real.exp q) := by ring
        _ ≤ Real.exp 1 * ((q : ℝ) + 1) * (Real.exp 1 * (q : ℝ) ^ (q + 1)) := by gcongr
        _ ≤ Real.exp 1 * ((q : ℝ) + 1) * ((q : ℝ) + 1) ^ (q + 1) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = Real.exp 1 * ((q : ℝ) + 1) ^ (q + 1 + 1) := by rw [pow_succ' _ (q + 1)]; ring

private lemma norm_bromwichJ_le (h : BHyp R C K f c) {q j : ℕ} (hqj : j + 1 ≤ q) {a : ℝ}
    (ha : R⁻¹ < a) (x : ℝ) : ‖bromwichJ f c q j a x‖ ≤ Real.exp (x * a) *
      (C * K ^ q * (q.factorial : ℝ) * Real.pi / a ^ (q - j)) := by
  have ⟨hR, hC, hK, _, _⟩ := h; have ha_pos : 0 < a := (inv_pos.mpr hR).trans ha
  refine ((norm_integral_le_integral_norm _).trans <| integral_mono
    (integrable_bromwich_rem h hqj ha x).norm
    ((integrable_inv_add_sq ha_pos).const_mul _ |>.const_mul _) fun y ↦ by
      rw [mul_assoc, mul_div_assoc, norm_mul, Complex.norm_exp, exp_vpt_re]
      exact mul_le_mul_of_nonneg_left (bromwich_rem_kernel_bound h hqj ha y)
        (by positivity)).trans_eq ?_
  rw [integral_const_mul, integral_const_mul, integral_inv_add_sq ha_pos, ← show a ^ (q - j - 1) *
    a = a ^ (q - j) by rw [← pow_succ, show q - j - 1 + 1 = q - j by omega]]
  field_simp [ha_pos.ne']

private lemma hasDerivAt_bromwichJ (h : BHyp R C K f c) {q j : ℕ} (hqj : j + 2 ≤ q) {a : ℝ}
    (ha : R⁻¹ < a) (x : ℝ) : HasDerivAt (bromwichJ f c q j a) (bromwichJ f c q (j + 1) a x) x := by
  have ⟨hR, _, _, hf_holo, _⟩ := h
  let H : ℝ → ℂ := fun y ↦ (vpt a y) ^ j * taylorRem f c q (vpt a y)⁻¹ / vpt a y
  have h1 (y : ℝ) :
      vpt a y * H y = (vpt a y) ^ (j + 1) * taylorRem f c q (vpt a y)⁻¹ / vpt a y := by
    dsimp [H]; rw [pow_succ']; ring
  have hd := hasDerivAt_vertical_exp_integral (H := H) ((inv_pos.mpr hR).trans ha)
    (continuous_bromwich_rem_kernel hR hf_holo q j ha) (fun y ↦ bromwich_rem_kernel_bound h
      (by omega) ha y) (fun y ↦ by rw [h1 y]; exact bromwich_rem_kernel_bound h (by omega) ha y) x
  rw [show (fun u : ℝ ↦ ∫ y : ℝ, Complex.exp ((u : ℂ) * vpt a y) * H y) = bromwichJ f c q j a by
    ext u; unfold bromwichJ
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp [H]; ring)] at hd
  exact hd.congr_deriv (by unfold bromwichJ; exact integral_congr_ae (Eventually.of_forall
    fun y ↦ by dsimp only; rw [h1 y]; ring))

private lemma continuous_bromwichJ (h : BHyp R C K f c) {q j : ℕ} (hqj : j + 1 ≤ q) {a : ℝ}
    (ha : R⁻¹ < a) : Continuous (bromwichJ f c q j a) := by
  have ⟨hR, hC, hK, _, _⟩ := h; rw [continuous_iff_continuousAt]; intro x₀
  have ha_pos : 0 < a := (inv_pos.mpr hR).trans ha
  let B : ℝ := Real.exp ((|x₀| + 1) * a) * (C * K ^ q * (q.factorial : ℝ) / a ^ (q - j - 1))
  have hcont_sub : Continuous fun u : Metric.ball x₀ 1 ↦ bromwichJ f c q j a u.1 :=
    continuous_of_dominated (fun u ↦ (integrable_bromwich_rem h hqj ha u.1).aestronglyMeasurable)
      (fun u ↦ Eventually.of_forall fun y ↦ by
        have hu := u.2; rw [Metric.mem_ball, Real.dist_eq] at hu
        have hua : u.1 * a ≤ (|x₀| + 1) * a := mul_le_mul_of_nonneg_right
          (by linarith [abs_sub_lt_iff.mp hu, le_abs_self x₀]) ha_pos.le
        rw [mul_assoc, mul_div_assoc, norm_mul, Complex.norm_exp, exp_vpt_re]
        exact (mul_le_mul (Real.exp_le_exp.mpr hua) (bromwich_rem_kernel_bound h hqj ha y)
          (norm_nonneg _) (by positivity)).trans_eq (by dsimp [B]; ring))
      ((integrable_inv_add_sq ha_pos).const_mul B) (Eventually.of_forall fun y ↦ by fun_prop)
  exact Metric.isOpen_ball.continuousOn_iff.mp
    (continuousOn_iff_continuous_domRestrict.mpr hcont_sub) (Metric.mem_ball_self zero_lt_one)

private lemma contDiff_iteratedDeriv_bromwichJ (h : BHyp R C K f c) (n : ℕ) {q j : ℕ}
    (hqj : j + n + 1 ≤ q) {a : ℝ} (ha : R⁻¹ < a) : ContDiff ℝ (n : ℕ∞) (bromwichJ f c q j a) ∧
      ∀ x : ℝ, iteratedDeriv n (bromwichJ f c q j a) x = bromwichJ f c q (j + n) a x := by
  induction n generalizing j with
  | zero => exact ⟨contDiff_zero.mpr (continuous_bromwichJ h (by omega) ha), fun x ↦ by simp⟩
  | succ n ih =>
      have hd := hasDerivAt_bromwichJ h (q := q) (j := j) (by omega) ha
      have hderiv_eq : deriv (bromwichJ f c q j a) = bromwichJ f c q (j + 1) a :=
        funext fun x ↦ (hd x).deriv
      obtain ⟨hcd, hiter⟩ := ih (j := j + 1) (by omega)
      exact ⟨contDiff_succ_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt, fun h ↦ by simp at h,
        hderiv_eq ▸ hcd⟩, fun x ↦ by
          rw [iteratedDeriv_succ', hderiv_eq, hiter x, show j + 1 + n = j + (n + 1) by omega]⟩

private lemma iteratedDeriv_ofReal_pow (k m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun u : ℝ ↦ (u : ℂ) ^ k) x = (k.descFactorial m : ℂ) * (x : ℂ) ^ (k - m) := by
  induction m generalizing k x with | zero => simp | succ m ih =>
      rw [iteratedDeriv_succ']; have hderiv : deriv (fun u : ℝ ↦ (u : ℂ) ^ k) =
          fun u : ℝ ↦ (k : ℂ) * (u : ℂ) ^ (k - 1) := by
        ext u; cases k with | zero => simp | succ k =>
          have hd := (Complex.ofRealCLM.hasDerivAt (x := u)).pow (k + 1)
          rw [Pi.pow_def] at hd; simpa using hd.deriv
      rw [hderiv, iteratedDeriv_const_mul (f := fun u : ℝ ↦ (u : ℂ) ^ (k - 1)) _
        (Complex.ofRealCLM.contDiff.pow (k - 1)).contDiffAt, ih]
      cases k with | zero => simp | succ k =>
        simp only [Nat.sub_zero, Nat.succ_descFactorial_succ, Nat.succ_sub_succ_eq_sub]
        push_cast; ring

private lemma iteratedDeriv_bromwichBorel_eq (h : BHyp R C K f c) {a x₀ : ℝ} (ha : R⁻¹ < a)
    (hx₀ : 0 < x₀) (m : ℕ) : iteratedDeriv m (bromwichBorel f c a) x₀ =
      c m + c (m + 1) * (x₀ : ℂ) + tpi * bromwichJ f c (m + 2) m a x₀ := by
  have hev : bromwichBorel f c a =ᶠ[𝓝 x₀] bromwichQ f c (m + 2) a := Eventually.mono
    (Ioi_mem_nhds hx₀) fun _ (hx : 0 < _) ↦ bromwichBorel_eq_bromwichQ h (by omega) ha hx.le
  rw [hev.iteratedDeriv_eq m]
  obtain ⟨hcd_J, hiter_J⟩ :=
    contDiff_iteratedDeriv_bromwichJ h m (q := m + 2) (j := 0) (by omega) ha
  have hcd_term k (_ : k ∈ range (m + 2)) :
      ContDiffAt ℝ (m : ℕ∞) (fun x : ℝ ↦ (c k / (k.factorial : ℂ)) * (x : ℂ) ^ k) x₀ :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.pow k)).contDiffAt
  have hterm (k : ℕ) : iteratedDeriv m (fun x : ℝ ↦ (c k / (k.factorial : ℂ)) * (x : ℂ) ^ k) x₀ =
      (c k / (k.factorial : ℂ)) * ((k.descFactorial m : ℂ) * (x₀ : ℂ) ^ (k - m)) := by
    rw [iteratedDeriv_const_mul (f := fun x : ℝ ↦ (x : ℂ) ^ k) _
      (Complex.ofRealCLM.contDiff.pow k).contDiffAt, iteratedDeriv_ofReal_pow]
  have hzero : ∑ k ∈ range m,
      iteratedDeriv m (fun x : ℝ ↦ (c k / (k.factorial : ℂ)) * (x : ℂ) ^ k) x₀ = 0 :=
    sum_eq_zero fun k hk ↦ by
      rw [hterm k, Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hk)]; simp
  have hdesc1 : (m + 1).descFactorial m = (m + 1).factorial := by
    have h := Nat.descFactorial_self (m + 1)
    rwa [Nat.descFactorial_succ, show m + 1 - m = 1 by omega, one_mul] at h
  unfold bromwichQ
  rw [iteratedDeriv_fun_add (ContDiffAt.sum hcd_term) (contDiff_const.mul hcd_J).contDiffAt,
    iteratedDeriv_fun_sum hcd_term, iteratedDeriv_const_mul _ hcd_J.contDiffAt, hiter_J x₀,
    Nat.zero_add, sum_range_succ, sum_range_succ, hzero, zero_add, hterm m, hterm (m + 1),
    Nat.descFactorial_self, Nat.sub_self, pow_zero, hdesc1, show m + 1 - m = 1 by omega, pow_one]
  field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero]

private lemma bromwichBorel_eq_of_nonpos (h : BHyp R C K f c) {a x : ℝ} (ha : R⁻¹ < a)
    (hx : x ≤ 0) : bromwichBorel f c a x = c 0 := by
  have ⟨hR, hC, hK, hf_holo, _⟩ := h; have ha_pos : 0 < a := (inv_pos.mpr hR).trans ha
  rw [bromwichBorel_eq_bromwichQ_one]; unfold bromwichQ bromwichJ
  simp only [sum_range_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
  rw [vertical_integral_eq_zero (g := fun ζ ↦ Complex.exp ((x : ℂ) * ζ) * taylorRem f c 1 ζ⁻¹ / ζ)
    ha ha_pos (by positivity : 0 ≤ C * K) (exp_taylorRem_diffOn hR hf_holo x) fun ζ h1 _ ↦ by
      have hexp : ‖Complex.exp ((x : ℂ) * ζ)‖ ≤ 1 := by
        rw [Complex.norm_exp, Complex.re_ofReal_mul]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hx (ha_pos.trans_le h1).le)
      rw [norm_div, norm_mul]; exact (div_le_div_of_nonneg_right (mul_le_mul hexp
        (by simpa using norm_taylorRem_inv_le h 1 (ha.trans_le h1)) (norm_nonneg _) zero_le_one)
        (norm_nonneg _)).trans_eq (by ring), mul_zero, add_zero]

private lemma iteratedDeriv_eq_zero_of_eqOn_Iic {g : ℝ → ℂ} {c₀ : ℂ}
    (hg : ∀ x ≤ (0 : ℝ), g x = c₀) : ∀ m : ℕ, 1 ≤ m → ∀ x ≤ (0 : ℝ), iteratedDeriv m g x = 0 := by
  classical
  have hd (h : ℝ → ℂ) (v : ℂ) (hh : ∀ x ≤ (0 : ℝ), h x = v) (x : ℝ) (hx : x ≤ 0) : deriv h x = 0 :=
    if hdiff : DifferentiableAt ℝ h x then
      (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic 0 x hx)).symm.trans
        (((hasDerivWithinAt_const x (Iic 0) v).congr (fun y hy ↦ hh y hy)
          (hh x hx)).derivWithin (uniqueDiffOn_Iic 0 x hx))
    else deriv_zero_of_not_differentiableAt hdiff
  intro m hm; induction m, hm using Nat.le_induction with
  | base => exact fun x hx ↦ (iteratedDeriv_one (f := g)).symm ▸ hd g c₀ hg x hx
  | succ m _ ih => exact fun x hx ↦ (iteratedDeriv_succ (f := g)).symm ▸ hd _ 0 ih x hx

/-- At $x = 0$, the regularized Bromwich integral evaluates to $c_0$. -/
theorem bromwichBorel_zero {R C K : ℝ} {f : ℂ → ℂ} {c : ℕ → ℂ} (hR : 0 < R) (hC : 0 ≤ C)
    (hK : 0 < K) (hf_holo : DifferentiableOn ℂ f (sokalDisk R))
    (hf_rem : HasSokalRemainderBound R C K 0 f c) {a : ℝ} (ha : R⁻¹ < a) :
    bromwichBorel f c a 0 = c 0 :=
  bromwichBorel_eq_of_nonpos ⟨hR, hC, hK, hf_holo, hf_rem⟩ ha le_rfl

/-- Contour-shift invariance of `bromwichBorel f c a x` for $a > R^{-1}$. -/
theorem bromwichBorel_eq_of_gt {R C K : ℝ} {f : ℂ → ℂ} {c : ℕ → ℂ} (hR : 0 < R) (hC : 0 ≤ C)
    (hK : 0 < K) (hf_holo : DifferentiableOn ℂ f (sokalDisk R))
    (hf_rem : HasSokalRemainderBound R C K 0 f c) {a₁ a₂ : ℝ} (ha₁ : R⁻¹ < a₁) (ha₂ : R⁻¹ < a₂)
    (x : ℝ) : bromwichBorel f c a₁ x = bromwichBorel f c a₂ x := by
  have h : BHyp R C K f c := ⟨hR, hC, hK, hf_holo, hf_rem⟩
  suffices hle : ∀ {b₁ b₂ : ℝ}, R⁻¹ < b₁ → b₁ ≤ b₂ →
      bromwichBorel f c b₁ x = bromwichBorel f c b₂ x by
    rcases le_total a₁ a₂ with hle' | hle'; exacts [hle ha₁ hle', (hle ha₂ hle').symm]
  intro b₁ b₂ hb₁ hb₁₂; simp_rw [bromwichBorel_eq_bromwichQ_one]; unfold bromwichQ bromwichJ
  simp only [pow_zero, mul_one]; congr 2
  refine vertical_integral_eq_of_gt (g := fun ζ ↦ Complex.exp ((x : ℂ) * ζ) *
      taylorRem f c 1 ζ⁻¹ / ζ) hb₁ hb₁₂ (by positivity : 0 ≤ Real.exp (|x| * b₂) * (C * K))
    (exp_taylorRem_diffOn hR hf_holo x) (fun ζ h1 h2 _ ↦ ?_) ((inv_pos.mpr hR).trans hb₁)
  have hexp : ‖Complex.exp ((x : ℂ) * ζ)‖ ≤ Real.exp (|x| * b₂) := by
    rw [Complex.norm_exp, Complex.re_ofReal_mul]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans
      (by rw [abs_mul, abs_of_pos (((inv_pos.mpr hR).trans hb₁).trans_le h1)]; gcongr))
  rw [norm_div, norm_mul]; exact (div_le_div_of_nonneg_right (mul_le_mul hexp
    (by simpa using norm_taylorRem_inv_le h 1 (hb₁.trans_le h1)) (norm_nonneg _)
    (by positivity)) (norm_nonneg _)).trans_eq (by ring)

/-- Smoothness of $x \mapsto \mathrm{bromwichBorel}\, f\, c\, a\, x$ of every finite order $n$ on
$(0, \infty)$. -/
theorem contDiffOn_bromwichBorel {R C K : ℝ} {f : ℂ → ℂ} {c : ℕ → ℂ} (hR : 0 < R) (hC : 0 ≤ C)
    (hK : 0 < K) (hf_holo : DifferentiableOn ℂ f (sokalDisk R))
    (hf_rem : HasSokalRemainderBound R C K 0 f c) {a : ℝ} (ha : R⁻¹ < a) (n : ℕ) :
    ContDiffOn ℝ (n : ℕ∞) (bromwichBorel f c a) (Ioi 0) :=
  ((ContDiff.sum fun k _ ↦ contDiff_const.mul (Complex.ofRealCLM.contDiff.pow k)).add
    (contDiff_const.mul (contDiff_iteratedDeriv_bromwichJ ⟨hR, hC, hK, hf_holo, hf_rem⟩ n
      (q := n + 2) (j := 0) (by omega) ha).1)).contDiffOn.congr fun _ (hx : 0 < _) ↦
      bromwichBorel_eq_bromwichQ ⟨hR, hC, hK, hf_holo, hf_rem⟩ (by omega) ha hx.le

/-- Gevrey-$1$ derivative bound on $[0, \infty)$ for `bromwichBorel f c a`. -/
theorem norm_iteratedDeriv_bromwichBorel_le {R C K : ℝ} {f : ℂ → ℂ} {c : ℕ → ℂ} (hR : 0 < R)
    (hC : 0 ≤ C) (hK : 0 < K) (hf_holo : DifferentiableOn ℂ f (sokalDisk R))
    (hf_rem : HasSokalRemainderBound R C K 0 f c) {a x : ℝ} (ha : R⁻¹ < a) (hx : 0 ≤ x)
    (m : ℕ) : ‖iteratedDeriv m (bromwichBorel f c a) x‖ ≤ C * (1 + K / a + K ^ 2 / (2 * a ^ 2)) *
      ((m + 1 : ℝ) * (m + 2 : ℝ)) * K ^ m * (m.factorial : ℝ) * Real.exp (a * x) := by
  have h : BHyp R C K f c := ⟨hR, hC, hK, hf_holo, hf_rem⟩
  have ha_pos : 0 < a := (inv_pos.mpr hR).trans ha
  have hm12 : (1 : ℝ) ≤ (m + 1 : ℝ) * (m + 2 : ℝ) := by nlinarith
  have hc_le := fun k ↦ coeff_bound_of_hasSokalRemainderBound hR hC hK hf_rem (Nat.zero_le k)
  rcases hx.eq_or_lt with rfl | hx_pos
  · cases m with
    | zero =>
        simp only [iteratedDeriv_zero, Nat.cast_zero, zero_add, mul_zero, Real.exp_zero, pow_zero,
          Nat.factorial_zero, Nat.cast_one, mul_one, bromwichBorel_zero hR hC hK hf_holo hf_rem ha]
        exact (by simpa using hc_le 0 : ‖c 0‖ ≤ C).trans (mul_assoc C _ _ ▸ le_mul_of_one_le_right
          hC (by nlinarith [show 0 ≤ K / a + K ^ 2 / (2 * a ^ 2) by positivity]))
    | succ m' =>
        rw [iteratedDeriv_eq_zero_of_eqOn_Iic (fun u hu ↦ bromwichBorel_eq_of_nonpos h ha hu)
          (m' + 1) (Nat.le_add_left 1 m') 0 le_rfl, norm_zero]; positivity
  · rw [iteratedDeriv_bromwichBorel_eq h ha hx_pos m]
    have hJ := norm_bromwichJ_le h (q := m + 2) (j := m) (by omega) ha x
    have hexp1 : (1 : ℝ) ≤ Real.exp (a * x) := Real.one_le_exp (by positivity)
    have hx_exp : x ≤ Real.exp (a * x) / a :=
      (le_div_iff₀ ha_pos).mpr (by linarith [Real.add_one_le_exp (a * x)])
    let P : ℝ := ((m + 1 : ℝ) * (m + 2 : ℝ)) * K ^ m * (m.factorial : ℝ) * Real.exp (a * x)
    have ht1 : ‖c m‖ ≤ C * P := (hc_le m).trans (by
      dsimp [P]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (((le_mul_of_one_le_left
        (by positivity) hm12).trans (le_mul_of_one_le_right (by positivity) hexp1)).trans_eq
          (by ring)) hC)
    have ht2 : ‖c (m + 1) * (x : ℂ)‖ ≤ C * (K / a) * P := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
      have hm1 : ((m + 1 : ℝ) * 1) * K ^ m * (m.factorial : ℝ) * Real.exp (a * x) ≤ P := by
        dsimp [P]; gcongr; linarith
      exact ((mul_le_mul (hc_le (m + 1)) hx_exp hx_pos.le (by positivity)).trans_eq (by
        rw [pow_succ K m, Nat.factorial_succ, Nat.cast_mul]; push_cast; field_simp [ha_pos.ne'] :
          (C * K ^ (m + 1) * ((m + 1).factorial : ℝ)) * (Real.exp (a * x) / a) = (C * (K / a)) *
            (((m + 1 : ℝ) * 1) * K ^ m * (m.factorial : ℝ) * Real.exp (a * x)))).trans
        (mul_le_mul_of_nonneg_left hm1 (by positivity))
    have ht3 : ‖tpi * bromwichJ f c (m + 2) m a x‖ ≤ C * (K ^ 2 / (2 * a ^ 2)) * P := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [show m + 2 - m = 2 by omega, mul_comm x a] at hJ
      exact (mul_le_mul_of_nonneg_left hJ (by positivity)).trans_eq (by
        dsimp [P]; rw [pow_add K m 2, Nat.factorial_succ (m + 1), Nat.factorial_succ m,
          Nat.cast_mul, Nat.cast_mul]; push_cast; field_simp [Real.pi_ne_zero, ha_pos.ne']; ring)
    exact ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans
      (by dsimp [P] at ht1 ht2 ht3; linear_combination ht1 + ht2 + ht3)

/-- For $0 \le x < K^{-1}$, the formal Borel series $\sum_{k=0}^\infty \frac{x^k}{k!} c_k$
converges to `bromwichBorel f c a₀ x`. -/
theorem bromwichBorel_hasSum_on_Ico {R C K : ℝ} {f : ℂ → ℂ} {c : ℕ → ℂ} (hR : 0 < R) (hC : 0 ≤ C)
    (hK : 0 < K) (hf_holo : DifferentiableOn ℂ f (sokalDisk R))
    (hf_rem : HasSokalRemainderBound R C K 0 f c) {a₀ x : ℝ} (ha₀ : R⁻¹ < a₀) (hx0 : 0 ≤ x)
    (hxK : x < K⁻¹) :
    HasSum (fun k : ℕ ↦ ((x : ℂ) ^ k / (k.factorial : ℂ)) * c k) (bromwichBorel f c a₀ x) := by
  have h : BHyp R C K f c := ⟨hR, hC, hK, hf_holo, hf_rem⟩
  have hKx_lt : K * x < 1 := (mul_lt_mul_of_pos_left hxK hK).trans_eq (mul_inv_cancel₀ hK.ne')
  rcases hx0.eq_or_lt with rfl | hx_pos
  · rw [bromwichBorel_zero hR hC hK hf_holo hf_rem ha₀]
    convert hasSum_ite_eq (0 : ℕ) (c 0) using 1; ext k; cases k <;> simp
  · rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 2 (x * R⁻¹))
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (show Tendsto (fun q : ℕ ↦
          (C * Real.exp 1 / 2) * ((q : ℝ) * (K * x) ^ q)) atTop (𝓝 0) by
        simpa using (tendsto_self_mul_const_pow_of_lt_one (by positivity) hKx_lt).const_mul _) ε hε
      refine ⟨max (max N₀ N₁) 2, fun q hq ↦ ?_⟩; let a : ℝ := (q : ℝ) / x
      have ha_gt : R⁻¹ < a := by
        rw [lt_div_iff₀ hx_pos, mul_comm]
        have hqN₀ : (N₀ : ℝ) ≤ q := by exact_mod_cast (by omega : N₀ ≤ q)
        exact (le_max_right 2 (x * R⁻¹)).trans_lt (hN₀.trans_le hqN₀)
      rw [Complex.dist_eq, bromwichBorel_eq_of_gt hR hC hK hf_holo hf_rem ha₀ ha_gt x,
        bromwichBorel_eq_bromwichQ h (by omega : 1 ≤ q) ha_gt hx_pos.le]
      unfold bromwichQ
      rw [show (∑ k ∈ range q, ((x : ℂ) ^ k / (k.factorial : ℂ)) * c k) -
          ((∑ k ∈ range q, c k / (k.factorial : ℂ) * (x : ℂ) ^ k) + tpi * bromwichJ f c q 0 a x)
          = -(tpi * bromwichJ f c q 0 a x) by
          simp_rw [div_mul_eq_mul_div, mul_comm (_ ^ _) (c _)]; ring,
        norm_neg, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hJ := norm_bromwichJ_le h (q := q) (j := 0) (by omega) ha_gt x
      rw [Nat.sub_zero, show x * a = q by dsimp [a]; field_simp [hx_pos.ne']] at hJ
      have hq2 : 2 ≤ q := le_of_max_le_right hq; have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
      have hstirling := factorial_mul_exp_le (q := q) (by omega)
      have hbd : (2 * Real.pi)⁻¹ * ‖bromwichJ f c q 0 a x‖ ≤
          (C * Real.exp 1 / 2) * ((q : ℝ) * (K * x) ^ q) := calc
        (2 * Real.pi)⁻¹ * ‖bromwichJ f c q 0 a x‖ ≤ (2 * Real.pi)⁻¹ *
            (Real.exp q * (C * K ^ q * (q.factorial : ℝ) * Real.pi / a ^ q)) := by gcongr
          _ = (C / 2) * ((q.factorial : ℝ) * Real.exp q) * K ^ q / ((q : ℝ) / x) ^ q := by
              dsimp [a]; field_simp [Real.pi_ne_zero]
          _ ≤ (C / 2) * (Real.exp 1 * (q : ℝ) ^ (q + 1)) * K ^ q / ((q : ℝ) / x) ^ q := by gcongr
          _ = _ := by rw [div_pow, pow_succ (q : ℝ) q, mul_pow]; field_simp [hq_pos.ne', hx_pos.ne']
      have hlt := hN₁ q (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt; exact hbd.trans_lt hlt
    · have hc := fun k ↦ coeff_bound_of_hasSokalRemainderBound hR hC hK hf_rem (Nat.zero_le k)
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one (by positivity) hKx_lt).mul_left C)
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg hx_pos.le]
      exact (mul_le_mul_of_nonneg_left (hc k) (by positivity)).trans_eq
        (by rw [mul_pow]; field_simp [show (k.factorial : ℝ) ≠ 0 by positivity])

/-- Exact Borel--Laplace reconstruction on `sokalDisk R`: any function $B : \mathbb{C} \to
\mathbb{C}$ agreeing with $x \mapsto \mathrm{bromwichBorel}\, f\, c\, a\, x$ on $[0, \infty)$
satisfies `borelLaplaceSumℂ B z = f z` for all $z \in \mathrm{sokalDisk}\, R$. -/
theorem borelLaplaceSumℂ_bromwichBorel_eq {R C K : ℝ} {f : ℂ → ℂ} {c : ℕ → ℂ} (hR : 0 < R)
    (hC : 0 ≤ C) (hK : 0 < K) (hf_holo : DifferentiableOn ℂ f (sokalDisk R))
    (hf_rem : HasSokalRemainderBound R C K 0 f c) {a : ℝ} (ha : R⁻¹ < a) {B : ℂ → ℂ}
    (hB : ∀ ξ ≥ (0 : ℝ), B (ξ : ℂ) = bromwichBorel f c a ξ) {z : ℂ} (hz : z ∈ sokalDisk R) :
    borelLaplaceSumℂ B z = f z := by
  have h : BHyp R C K f c := ⟨hR, hC, hK, hf_holo, hf_rem⟩
  have ⟨hz0, _⟩ := mem_sokalDisk_iff.mp hz; let ζ₀ : ℂ := z⁻¹; let a' : ℝ := (R⁻¹ + ζ₀.re) / 2
  have ⟨ha', ha'_lt⟩ : R⁻¹ < a' ∧ a' < ζ₀.re := by dsimp [a', ζ₀]; constructor <;> linarith
  have ha'_pos : 0 < a' := (inv_pos.mpr hR).trans ha'
  let B₂ : ℂ → ℂ := fun w ↦ B w - c 0
  have hB₂_eq (ξ : ℝ) (hξ : 0 ≤ ξ) : B₂ (ξ : ℂ) = tpi * bromwichJ f c 1 0 a' ξ := by
    dsimp [B₂]; rw [hB ξ hξ, bromwichBorel_eq_of_gt hR hC hK hf_holo hf_rem ha ha' ξ,
      bromwichBorel_eq_bromwichQ_one]; unfold bromwichQ; rw [sum_range_one]; simp
  rw [show B = (fun _ ↦ c 0) + B₂ by ext w; simp [B₂],
    borelLaplaceSumℂ_add continuous_const.aestronglyMeasurable (fun ξ hξ ↦ le_mul_of_one_le_right
      (norm_nonneg (c 0)) (Real.one_le_exp (mul_nonneg ha'_pos.le hξ.le)))
      (((continuous_const.mul (continuous_bromwichJ h (by norm_num) ha')).aestronglyMeasurable
        ).restrict.congr ((ae_restrict_mem measurableSet_Ioi).mono
          fun ξ (hξ : 0 < ξ) ↦ (hB₂_eq ξ hξ.le).symm)) (M₂ := C * K / (2 * a'))
      (fun ξ (hξ : 0 < ξ) ↦ by
        rw [hB₂_eq ξ hξ.le, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        have hJ := norm_bromwichJ_le h (q := 1) (j := 0) (by norm_num) ha' ξ
        rw [Nat.sub_zero, mul_comm ξ a'] at hJ
        exact (mul_le_mul_of_nonneg_left (by simpa using hJ) (by positivity)).trans_eq
          (by field_simp [Real.pi_ne_zero])) ⟨hz0, ha'_lt⟩,
    borelLaplaceSumℂ_const (c 0) ⟨hz0, ha'_pos.trans ha'_lt⟩]
  suffices hB₂_sum : borelLaplaceSumℂ B₂ z = f z - c 0 by linear_combination hB₂_sum
  let H : ℝ → ℂ := fun y ↦ taylorRem f c 1 (vpt a' y)⁻¹ / vpt a' y
  let Φ : ℝ → ℝ → ℂ := fun ξ y ↦ Complex.exp (-(ξ : ℂ) * (ζ₀ - vpt a' y)) * H y
  have hstep1 : z⁻¹ * (∫ ξ in Ioi (0 : ℝ), Complex.exp (-((ξ : ℂ) / z)) * B₂ (ξ : ℂ)) =
      tpi * (ζ₀ * ∫ ξ in Ioi (0 : ℝ), ∫ y : ℝ, Φ ξ y) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun ξ : ℝ ↦ tpi * ∫ y : ℝ, Φ ξ y)
      fun ξ (hξ : 0 < ξ) ↦ by
        rw [hB₂_eq ξ hξ.le]; unfold bromwichJ; simp only [pow_zero, mul_one]
        rw [← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc, ← integral_const_mul]
        exact congrArg _ (integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp [Φ, H, ζ₀]; rw [div_eq_mul_inv, mul_div_assoc, ← mul_assoc, ← Complex.exp_add]
          congr 2; ring)), integral_const_mul]; dsimp [ζ₀]; ring
  have hΦ_prod : Integrable (Function.uncurry Φ) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hH := continuous_bromwich_rem_kernel (c := c) hR hf_holo 1 0 ha'
    simp only [pow_zero, one_mul] at hH
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sub_pos.mpr ha'_lt)) 0).integrable.mul_prod
      ((integrable_inv_add_sq ha'_pos).const_mul (C * K))).mono'
      ((Continuous.cexp (by fun_prop)).mul (hH.comp continuous_snd)).aestronglyMeasurable
      (Eventually.of_forall fun ⟨ξ, y⟩ ↦ ?_)
    dsimp [Function.uncurry, Φ]; rw [norm_mul, Complex.norm_exp,
      show (-(ξ : ℂ) * (ζ₀ - vpt a' y)).re = -(ζ₀.re - a') * ξ by
        rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul]; simp; ring]
    exact mul_le_mul_of_nonneg_left
      (by simpa [H] using bromwich_rem_kernel_bound h (q := 1) (j := 0) (by norm_num) ha' y)
      (by positivity)
  have hinner (y : ℝ) : (∫ ξ in Ioi (0 : ℝ), Φ ξ y) = (ζ₀ - vpt a' y)⁻¹ * H y := by
    let w : ℂ := -(ζ₀ - vpt a' y)
    rw [show (fun ξ : ℝ ↦ Φ ξ y) = fun ξ : ℝ ↦ Complex.exp (w * (ξ : ℂ)) * H y from
      funext fun ξ ↦ by dsimp [Φ, w]; ring_nf, integral_mul_const,
      integral_exp_mul_complex_Ioi (by simp [w]; linarith) 0, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]; dsimp [w]; rw [neg_div_neg_eq, one_div]
  rw [borelLaplaceSumℂ_apply, hstep1, integral_integral_swap hΦ_prod]
  simp_rw [hinner, ← integral_const_mul ζ₀]
  let J₂ : ℝ → ℂ := fun y ↦ (ζ₀ - vpt a' y)⁻¹ * taylorRem f c 1 (vpt a' y)⁻¹
  have hpf : (fun y : ℝ ↦ ζ₀ * ((ζ₀ - vpt a' y)⁻¹ * H y)) = fun y ↦ H y + J₂ y := funext fun y ↦ by
    have hsub : ζ₀ - vpt a' y ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith
    dsimp [J₂, H]; field_simp [vpt_ne_zero ha'_pos y, hsub]; ring
  let G : ℂ → ℂ := fun s ↦ taylorRem f c 1 ((a' : ℂ) + s)⁻¹
  have hG_diff : DifferentiableOn ℂ G {s : ℂ | R⁻¹ - a' < s.re} := fun s (hs : R⁻¹ - a' < s.re) ↦
    ((differentiableAt_taylorRem_inv hR hf_holo 1 (by simp; linarith)).comp s
      (differentiableAt_id.const_add (a' : ℂ))).differentiableWithinAt
  have hG_hardy : Complex.IsInHalfPlaneHardy G := by
    refine Complex.isInHalfPlaneHardy_of_norm_le_div (hG_diff.continuousOn.mono fun s hs ↦ by
        rw [Complex.mem_closedRightHalfPlane_iff] at hs; simp; linarith)
      (hG_diff.mono fun s hs ↦ by rw [Complex.mem_openRightHalfPlane_iff] at hs; simp; linarith)
      ⟨C * K * (a'⁻¹ + 2), fun s hs ↦ ?_⟩
    rw [Complex.mem_closedRightHalfPlane_iff] at hs; let w : ℂ := (a' : ℂ) + s
    have ha_le : a' ≤ ‖w‖ := (by simp [w, hs] : a' ≤ w.re).trans (re_le_norm w)
    have hs_le : ‖s‖ ≤ ‖w‖ + a' := by
      simpa [w, Complex.norm_real, Real.norm_of_nonneg ha'_pos.le] using norm_sub_le w a'
    have h1_le : 1 ≤ a'⁻¹ * ‖w‖ :=
      (inv_mul_cancel₀ ha'_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left ha_le (by positivity))
    have hrem : ‖G s‖ ≤ C * K / ‖w‖ :=
      (norm_taylorRem_inv_le h 1 (ζ := w) (by simp [w]; linarith)).trans_eq (by simp)
    exact hrem.trans ((div_le_div_iff₀ (ha'_pos.trans_le ha_le) (by positivity)).mpr
      (by linear_combination C * K * (by nlinarith : 1 + ‖s‖ ≤ (a'⁻¹ + 2) * ‖w‖)))
  let s₀ : ℂ := ζ₀ - (a' : ℂ)
  have hs₀ : s₀ ∈ Complex.openRightHalfPlane := by
    rw [Complex.mem_openRightHalfPlane_iff]; simp [s₀, ha'_lt]
  have hJ₁_int : Integrable H volume := by
    simpa [H] using integrable_bromwich_rem h (q := 1) (j := 0) (by norm_num) ha' 0
  have hJ₂_eq : J₂ = fun y : ℝ ↦ (s₀ - Complex.I * (y : ℂ))⁻¹ • G (Complex.I * (y : ℂ)) :=
    funext fun y ↦ by dsimp [J₂, G, s₀, smul_eq_mul]; ring_nf
  have hJ₂_int : Integrable J₂ volume := hJ₂_eq ▸ Complex.integrable_imagAxisMeasure_iff.mp
    (Complex.integrable_inv_sub_smul_imagAxisMeasure hG_hardy hs₀)
  have hcauchy := Complex.integral_inv_sub_smul_imagAxisMeasure hG_hardy hs₀
  rw [Complex.integral_imagAxisMeasure_eq, Complex.real_smul, Complex.ofReal_inv,
    ← hJ₂_eq] at hcauchy
  rw [hpf, integral_add hJ₁_int hJ₂_int, mul_add,
    bromwich_zero_integral_eq_zero h ha' (by norm_num), mul_zero, zero_add, hcauchy]
  dsimp [G, s₀, ζ₀]; unfold taylorRem; rw [add_sub_cancel, inv_inv, sum_range_one]; simp

end Bromwich

end Asymptotics
