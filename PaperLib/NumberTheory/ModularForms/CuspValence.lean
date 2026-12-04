module

public import PaperLib.NumberTheory.ModularForms.Gamma0Cusps

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import TauCeti.NumberTheory.ModularForms.Basic
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.Order.AtCusp
import TauCeti.NumberTheory.ModularForms.Order.OfVanishing

/-!
# Cusp Orders and Rankin's Cusp Valence Criterion on $\Gamma_0(N)$

Width-scaled and invariant cusp orders and Rankin's cusp valence vanishing criterion for
holomorphic meromorphic modular functions of weight $0$ on
$\Gamma_0(N) \le \mathrm{SL}_2(\mathbb{Z})$:
1. Width-scaled integer cusp orders (`ModularForm.cuspOrderGamma0`) and level-independent
   rational cusp orders (`ModularForm.invariantCuspOrder`), with ultrametricity, additivity under
   multiplication, sign negation under inversion, and matrix-representative invariance.
2. Rankin's Cusp Valence Criterion (`ModularForm.eq_zero_of_cuspOrderGamma0_sum_pos`), proved
   via the level-$1$ norm product over $\Gamma_0(N) \backslash \mathrm{SL}_2(\mathbb{Z})$ and
   the level-$1$ Sturm bound.

## Main declarations

- `ModularForm.cuspOrderGamma0`, `ModularForm.invariantCuspOrder`,
  `ModularForm.cuspOrderGamma0_eq_width_mul_invariantCuspOrder`,
  `ModularForm.cuspOrderGamma0_one_self_eq_laurentQExpansion`,
  `ModularForm.doubleCosetEquivGamma0`, `ModularForm.normProdGamma0`,
  `ModularForm.orderTop_laurentQExpansion_normProdGamma0`,
  `ModularForm.eq_zero_of_cuspOrderGamma0_sum_pos`.
-/

@[expose] public noncomputable section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup Set Topology UpperHalfPlane
open TauCeti.UpperHalfPlane

open scoped CongruenceSubgroup Manifold MatrixGroups ModularForm OnePoint Pointwise Real

namespace ModularForm

/-! ### 1. Analytic and Meromorphic Cusp-Function Helpers -/

private def sl2zOfDetOne (a b c d : ℤ) (h : a * d - b * c = 1) : SL(2, ℤ) :=
  ⟨Matrix.of ![![a, b], ![c, d]], by simpa [Matrix.det_fin_two] using h⟩

private theorem mdiff_smul_sl2z (γ : SL(2, ℤ)) : MDiff (fun τ : ℍ ↦ γ • τ) :=
  UpperHalfPlane.mdifferentiable_smul (det_pos_of_mem_slGL ⟨γ, rfl⟩)

private theorem vadd_int_eq_T_zpow (k : ℤ) (τ : ℍ) : ((k : ℝ) +ᵥ τ) = (ModularGroup.T ^ k) • τ := by
  rw [← TauCeti.Matrix.GeneralLinearGroup.upperRightHom_smul (k : ℝ) τ,
    ← TauCeti.ModularGroup.mapGL_T_zpow_eq_upperRightHom (S := ℝ) k]
  rfl

private theorem upperHalfPlane_im_gt_mem {Y : ℝ} :
    ((Y + 1 : ℝ) * Complex.I) ∈ {z : ℂ | Y < z.im} := by
  simp only [Set.mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
  linarith

private theorem exists_im_threshold_qParam_lt {h r : ℝ} (hh : 0 < h) (hr : 0 < r) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ z : ℂ, Y < z.im → ‖Function.Periodic.qParam h z‖ < r := by
  let r₁ := min r 1
  have hr₁ : 0 < r₁ := lt_min hr zero_lt_one
  refine ⟨max 1 (-h / (2 * Real.pi) * Real.log (r₁ / 2)),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz ↦ ?_⟩
  rw [Function.Periodic.norm_qParam]
  have hlog := lt_of_le_of_lt (le_max_right (1 : ℝ) _) hz
  have harg : -2 * Real.pi * z.im / h < Real.log (r₁ / 2) := by
    rw [div_lt_iff₀ hh]
    have hcalc : 2 * Real.pi * (-h / (2 * Real.pi) * Real.log (r₁ / 2)) =
        -h * Real.log (r₁ / 2) := by field_simp
    have := mul_lt_mul_of_pos_left hlog (by positivity : (0 : ℝ) < 2 * Real.pi)
    linarith
  exact lt_of_lt_of_le ((Real.exp_lt_exp.mpr harg).trans_eq (Real.exp_log (half_pos hr₁)) |>.trans
    (half_lt_self hr₁)) (min_le_left r 1)

private theorem cuspFunction_nat_mul_eventuallyEq {h : ℝ} {f : ℍ → ℂ} (hh : 0 < h)
    (hfper : Periodic (f ∘ ofComplex) h) {m : ℕ} (hm : 0 < m) :
    UpperHalfPlane.cuspFunction ((m : ℝ) * h) f =ᶠ[𝓝[≠] 0]
      fun q ↦ UpperHalfPlane.cuspFunction h f (q ^ m) := by
  have hmh : 0 < (m : ℝ) * h := by positivity
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq hqn
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hq
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hmh (mem_ball_zero_iff.mp hqn) hq
  let τ : ℍ := ⟨Function.Periodic.invQParam ((m : ℝ) * h) q, him⟩
  rw [cuspFunction_of_ne_zero hq, ofComplex_apply_of_im_pos him,
    ← eq_cuspFunction τ hh.ne' hfper, ← TauCeti.Periodic.qParam_nat_mul_pow hm.ne' (τ : ℂ),
    Function.Periodic.qParam_right_inv hmh.ne' hq]

private theorem meromorphicAt_cuspFunction_nat_mul {h : ℝ} {f : ℍ → ℂ} (hh : 0 < h)
    (hfper : Periodic (f ∘ ofComplex) h) (hf : MeromorphicAt (UpperHalfPlane.cuspFunction h f) 0)
    {m : ℕ} (hm : 0 < m) : MeromorphicAt (UpperHalfPlane.cuspFunction ((m : ℝ) * h) f) 0 := by
  have hm' : MeromorphicAt (fun q : ℂ ↦ UpperHalfPlane.cuspFunction h f (q ^ m)) 0 := by
    refine ⟨hf.choose * m, ?_⟩
    rw [(funext fun q ↦ by simp [mul_comm, pow_mul] :
      (fun q : ℂ ↦ (q - 0) ^ (hf.choose * m) • UpperHalfPlane.cuspFunction h f (q ^ m)) =
        fun q : ℂ ↦ (q ^ m - 0) ^ hf.choose • UpperHalfPlane.cuspFunction h f (q ^ m))]
    exact AnalyticAt.comp (g := fun w : ℂ ↦ (w - 0) ^ hf.choose • UpperHalfPlane.cuspFunction h f w)
      (f := fun q : ℂ ↦ q ^ m) (by simpa [zero_pow hm.ne'] using hf.choose_spec)
      (analyticAt_id.pow m)
  exact hm'.congr (cuspFunction_nat_mul_eventuallyEq hh hfper hm).symm

private theorem meromorphicOrderAt_cuspFunction_nat_mul {h : ℝ} {f : ℍ → ℂ} (hh : 0 < h)
    (hfper : Periodic (f ∘ ofComplex) h) (hf : MeromorphicAt (UpperHalfPlane.cuspFunction h f) 0)
    {m : ℕ} (hm : 0 < m) : meromorphicOrderAt (UpperHalfPlane.cuspFunction ((m : ℝ) * h) f) 0 =
      (m : ℕ) * meromorphicOrderAt (UpperHalfPlane.cuspFunction h f) 0 := by
  rw [meromorphicOrderAt_congr (cuspFunction_nat_mul_eventuallyEq hh hfper hm)]
  have ht : Tendsto (fun q : ℂ ↦ q ^ m) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_pow m).continuousWithinAt.tendsto.trans
      (by simp [zero_pow hm.ne']), eventually_nhdsWithin_of_forall fun q hq ↦ pow_ne_zero m hq⟩
  cases ho : meromorphicOrderAt (UpperHalfPlane.cuspFunction h f) 0 using WithTop.recTopCoe with
  | top =>
    rw [WithTop.mul_top (Nat.cast_ne_zero.mpr hm.ne'), meromorphicOrderAt_eq_top_iff]
    rw [meromorphicOrderAt_eq_top_iff] at ho
    filter_upwards [ht.eventually ho] with q hq
    exact hq
  | coe n =>
    obtain ⟨g, hgan, hgne, hgeq⟩ := (meromorphicOrderAt_eq_int_iff hf).mp ho
    rw [← WithTop.coe_natCast, ← WithTop.coe_mul,
      meromorphicOrderAt_eq_int_iff ((meromorphicAt_cuspFunction_nat_mul hh hfper hf hm).congr
        (cuspFunction_nat_mul_eventuallyEq hh hfper hm))]
    refine ⟨fun q ↦ g (q ^ m), AnalyticAt.comp (g := g) (f := fun q : ℂ ↦ q ^ m)
      (by simpa [zero_pow hm.ne'] using hgan) (analyticAt_id.pow m),
      by simp [zero_pow hm.ne', hgne], ?_⟩
    filter_upwards [ht.eventually hgeq] with q hq
    simpa only [sub_zero, smul_eq_mul, ← zpow_natCast, ← _root_.zpow_mul] using hq

private theorem periodic_of_mdiff_of_meromorphicAt_cuspFunction {n : ℕ} (hn : 0 < n)
    {f : ℍ → ℂ} (hf : MDiff f) (hmer : MeromorphicAt (UpperHalfPlane.cuspFunction (n : ℝ) f) 0) :
    Periodic (f ∘ ofComplex) (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨k, hk_an⟩ := hmer
  obtain ⟨r, hr_pos, hr_an⟩ := hk_an.exists_ball_analyticOnNhd
  have hr_cusp : AnalyticOnNhd ℂ (UpperHalfPlane.cuspFunction (n : ℝ) f)
      (Metric.ball (0 : ℂ) r \ {0}) := fun w hw ↦ by
    have hcongr : (fun q : ℂ ↦ (q ^ k)⁻¹ * ((q - 0) ^ k • UpperHalfPlane.cuspFunction (n : ℝ) f q))
        =ᶠ[𝓝 w] UpperHalfPlane.cuspFunction (n : ℝ) f := by
      filter_upwards [isOpen_ne.mem_nhds hw.2] with q hq
      simp [inv_mul_cancel_left₀ (pow_ne_zero k hq)]
    exact (((analyticAt_id.pow k).inv (pow_ne_zero k hw.2)).mul (hr_an w hw.1)).congr hcongr
  obtain ⟨Y, hY_pos, hY_bound⟩ := exists_im_threshold_qParam_lt hn_pos hr_pos
  have h_an_uhp : AnalyticOnNhd ℂ (f ∘ ofComplex) upperHalfPlaneSet :=
    fun z hz ↦ analyticAt_comp_ofComplex hf hz
  let U : Set ℂ := {z : ℂ | Y < z.im ∧ -(n : ℝ) / 2 < z.re ∧ z.re < (n : ℝ) / 2}
  have hz₀_mem : ((Y + 1 : ℝ) * Complex.I) ∈ U := by
    refine ⟨upperHalfPlane_im_gt_mem, ?_, ?_⟩ <;>
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self]
      linarith
  have hU_nhds : U ∈ 𝓝 ((Y + 1 : ℝ) * Complex.I) :=
    IsOpen.mem_nhds ((isOpen_lt continuous_const Complex.continuous_im).inter
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const))) hz₀_mem
  have h_eq_Ω := (h_an_uhp.mono fun z hz ↦ lt_trans hY_pos hz).eqOn_of_preconnected_of_frequently_eq
    (fun z hz ↦ (hr_cusp _ ⟨mem_ball_zero_iff.mpr (hY_bound z hz),
      Function.Periodic.qParam_ne_zero z⟩).comp
      (Function.Periodic.differentiable_qParam.analyticAt z))
    (convex_halfSpace_im_gt Y).isPreconnected hz₀_mem.1
    (Filter.Eventually.frequently (nhdsWithin_le_nhds
      (Filter.eventually_of_mem hU_nhds fun z hz ↦ by
      dsimp only [Function.comp_apply]
      rw [cuspFunction_of_ne_zero (Function.Periodic.qParam_ne_zero z)]
      congr 1
      have him_eq : (2 * (Real.pi : ℂ) * Complex.I * z / (n : ℂ)).im =
          2 * Real.pi * z.re / (n : ℝ) := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.div_ofReal_im]
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
        ring
      have him_arg : -(Real.pi) < (2 * (Real.pi : ℂ) * Complex.I * z / (n : ℂ)).im ∧
          (2 * (Real.pi : ℂ) * Complex.I * z / (n : ℂ)).im ≤ Real.pi := by
        rw [him_eq, lt_div_iff₀ hn_pos, div_le_iff₀ hn_pos]
        exact ⟨by nlinarith [hz.2.1, Real.pi_pos], by nlinarith [hz.2.2, Real.pi_pos]⟩
      have hlog_eq : Complex.log (Function.Periodic.qParam (n : ℝ) z) =
          2 * (Real.pi : ℂ) * Complex.I * z / (n : ℂ) := by
        simpa [Function.Periodic.qParam] using Complex.log_exp him_arg.1 him_arg.2
      simp only [Function.Periodic.invQParam, hlog_eq]
      congr 2
      field_simp [Complex.ofReal_ne_zero.mpr hn_pos.ne',
        Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
      exact (mul_div_cancel_right₀ z (Nat.cast_ne_zero.mpr hn.ne')).symm)))
  have h_an_shift : AnalyticOnNhd ℂ (fun w : ℂ ↦ (f ∘ ofComplex) (w + (n : ℝ))) upperHalfPlaneSet :=
    fun z hz ↦ AnalyticAt.comp (g := f ∘ ofComplex) (f := fun w : ℂ ↦ w + (n : ℝ))
      (h_an_uhp (z + (n : ℝ)) (by simpa using hz)) (analyticAt_id.add analyticAt_const)
  have h_eq_uhp := h_an_shift.eqOn_of_preconnected_of_frequently_eq
    h_an_uhp (convex_halfSpace_im_gt 0).isPreconnected
    (lt_trans hY_pos hz₀_mem.1 : ((Y + 1 : ℝ) * Complex.I) ∈ {w : ℂ | 0 < w.im})
    (Filter.Eventually.frequently (nhdsWithin_le_nhds (Filter.eventually_of_mem
      (IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_im) hz₀_mem.1)
      fun z hz ↦ by
        have hzY : Y < z.im := hz
        have hzYn : Y < (z + (n : ℝ)).im := by simpa using hzY
        rw [h_eq_Ω hzYn, h_eq_Ω hzY]
        dsimp only [Function.comp_apply]
        have hqper : Function.Periodic.qParam (n : ℝ) (z + (n : ℝ)) =
            Function.Periodic.qParam (n : ℝ) z := by
          have hn_ne : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
          simp only [Function.Periodic.qParam, mul_add, add_div]
          rw [mul_div_cancel_right₀ _ hn_ne, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        exact congrArg (UpperHalfPlane.cuspFunction (n : ℝ) f) hqper)))
  intro z
  by_cases hzim : 0 < z.im
  · exact h_eq_uhp hzim
  · have hzim' : (z + (n : ℝ)).im ≤ 0 := by simpa using le_of_not_gt hzim
    dsimp only [Function.comp_apply]
    rw [ofComplex_apply_of_im_nonpos (le_of_not_gt hzim), ofComplex_apply_of_im_nonpos hzim']

private theorem meromorphicAt_cuspFunction_of_nat_mul {h : ℝ} {f : ℍ → ℂ} (hh : 0 < h)
    (hfper : Periodic (f ∘ ofComplex) h) (hfhol : MDiff f) {d : ℕ} (hd : 0 < d)
    (hmer : MeromorphicAt (UpperHalfPlane.cuspFunction ((d : ℝ) * h) f) 0) :
    MeromorphicAt (UpperHalfPlane.cuspFunction h f) 0 := by
  obtain ⟨k, hk_an⟩ := hmer.congr (cuspFunction_nat_mul_eventuallyEq hh hfper hd)
  obtain ⟨r, hr_pos, hr_an⟩ := hk_an.exists_ball_analyticOnNhd
  let r₁ := min r 1
  have hr₁_pos : 0 < r₁ := lt_min hr_pos zero_lt_one
  let ρ := (r₁ / 2) ^ d
  have hρ_pos : 0 < ρ := pow_pos (half_pos hr₁_pos) d
  have hρ_le_one : ρ ≤ 1 := pow_le_one₀ (half_pos hr₁_pos).le
    (le_trans (half_le_self hr₁_pos.le) (min_le_right r 1))
  let ψ : ℂ → ℂ := fun q ↦ (q - 0) ^ k • UpperHalfPlane.cuspFunction h f (q ^ d)
  have hcomp_bdd : BddAbove ((fun z : ℂ ↦ ‖ψ z‖) '' Metric.closedBall (0 : ℂ) (r₁ / 2)) :=
    ((isCompact_closedBall (0 : ℂ) (r₁ / 2)).image_of_continuousOn
      (continuous_norm.comp_continuousOn fun q hq ↦ (hr_an q (mem_ball_zero_iff.mpr
        (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hq) (lt_of_lt_of_le (half_lt_self hr₁_pos)
          (min_le_left r 1))))).continuousAt.continuousWithinAt)).bddAbove
  let B := sSup ((fun z : ℂ ↦ ‖ψ z‖) '' Metric.closedBall (0 : ℂ) (r₁ / 2)) + 1
  have hwk_bound : ∀ w ∈ Metric.ball (0 : ℂ) ρ \ {0},
      ‖w ^ k * UpperHalfPlane.cuspFunction h f w‖ ≤ B := by
    rintro w hw
    let q : ℂ := Complex.exp (Complex.log w / (d : ℂ))
    have hqd : q ^ d = w := by
      simp only [q, ← Complex.exp_nat_mul]
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne'), Complex.exp_log hw.2]
    have hq_norm : ‖q‖ ≤ r₁ / 2 := by
      have hnorm_pow : ‖q‖ ^ d = ‖w‖ := by rw [← norm_pow, hqd]
      have hw_lt : ‖w‖ < ρ := mem_ball_zero_iff.mp hw.1
      by_contra! hgt
      linarith [pow_lt_pow_left₀ hgt (half_pos hr₁_pos).le hd.ne']
    have hq_le_one : ‖q‖ ≤ 1 :=
      le_trans hq_norm (le_trans (half_le_self hr₁_pos.le) (min_le_right r 1))
    have hle := le_csSup hcomp_bdd ⟨q, mem_closedBall_zero_iff.mpr hq_norm, rfl⟩
    have h_le_ψ : ‖w ^ k * UpperHalfPlane.cuspFunction h f w‖ ≤ ‖ψ q‖ := by
      dsimp [ψ]
      rw [sub_zero, ← hqd, ← pow_mul, norm_mul, norm_mul, norm_pow, norm_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (norm_nonneg q) hq_le_one (Nat.le_mul_of_pos_left k hd))
        (norm_nonneg _)
    linarith
  let g_ext := update (fun w : ℂ ↦ w ^ (k + 1) * UpperHalfPlane.cuspFunction h f w) 0
    (limUnder (𝓝[≠] 0) (fun w : ℂ ↦ w ^ (k + 1) * UpperHalfPlane.cuspFunction h f w))
  have han0 : AnalyticAt ℂ g_ext 0 :=
    (Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds 0 hρ_pos)
      (fun w hw ↦ by
        have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hh
          (lt_of_lt_of_le (mem_ball_zero_iff.mp hw.1) hρ_le_one) hw.2
        have hdiff_cusp : DifferentiableAt ℂ (UpperHalfPlane.cuspFunction h f) w := by
          simpa [UpperHalfPlane.cuspFunction, Function.Periodic.qParam_right_inv hh.ne' hw.2] using
            hfper.differentiableAt_cuspFunction hh.ne'
              (UpperHalfPlane.mdifferentiableAt_iff.mp (hfhol ⟨_, him⟩))
        exact ((differentiableAt_id.pow (k + 1)).mul hdiff_cusp).differentiableWithinAt)
      ⟨ρ * B, by
        rintro _ ⟨w, hw, rfl⟩
        dsimp only [Function.comp_apply]
        rw [pow_succ', mul_assoc, norm_mul]
        exact mul_le_mul (mem_ball_zero_iff.mp hw.1).le (hwk_bound w hw)
          (norm_nonneg _) hρ_pos.le⟩).analyticAt (Metric.ball_mem_nhds 0 hρ_pos)
  have htend0 : Tendsto (fun w : ℂ ↦ w ^ (k + 1) * UpperHalfPlane.cuspFunction h f w)
      (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
        simpa using ((continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds).mul_const B))
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hρ_pos), self_mem_nhdsWithin]
      with w hw1 hw2
    rw [pow_succ', mul_assoc, norm_mul]
    exact mul_le_mul_of_nonneg_left (hwk_bound w ⟨hw1, hw2⟩) (norm_nonneg w)
  have hg0 : g_ext 0 = 0 := tendsto_nhds_unique
    ((han0.continuousAt.tendsto).mono_left nhdsWithin_le_nhds |>.congr'
      (by filter_upwards [self_mem_nhdsWithin] with w hw
          simp [g_ext, update_of_ne (Set.mem_compl_singleton_iff.mp hw)])) htend0
  refine ⟨k + 1, han0.congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE ?_ (by simp [hg0]))⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  simp [g_ext, update_of_ne (Set.mem_compl_singleton_iff.mp hw)]

private theorem mdifferentiable_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℍ → ℂ}
    (hf : ∀ i ∈ s, MDiff (f i)) : MDiff (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.prod_empty]; exact mdifferentiable_const
  | cons a s _ ih =>
    rw [Finset.prod_cons]
    exact MDifferentiable.mul (hf a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem finset_prod_ne_zero_of_mdiff {ι : Type*} (s : Finset ι) {f : ι → ℍ → ℂ}
    (hf : ∀ i ∈ s, MDiff (f i)) (hne : ∀ i ∈ s, f i ≠ 0) : (∏ i ∈ s, f i) ≠ 0 := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h UpperHalfPlane.I)
  | cons a s _ ih =>
    rw [Finset.prod_cons]
    intro hmul
    have hS_an : AnalyticOnNhd ℂ ((∏ i ∈ s, f i) ∘ ofComplex) upperHalfPlaneSet :=
      fun z hz ↦ analyticAt_comp_ofComplex
        (mdifferentiable_finset_prod s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)) hz
    obtain ⟨τ₀, hτ₀⟩ := not_forall.mp (mt funext (hne a (Finset.mem_cons_self a s)))
    have hne_nhds : ∀ᶠ z in 𝓝 (τ₀ : ℂ), (f a ∘ ofComplex) z ≠ 0 :=
      ((analyticAt_comp_ofComplex (hf a (Finset.mem_cons_self a s))
        τ₀.im_pos).continuousAt.ne_iff_eventually_ne continuousAt_const).mp
          (by simpa [Function.comp_apply, ofComplex_apply] using hτ₀)
    have hS_ev : ∀ᶠ z in 𝓝 (τ₀ : ℂ), ((∏ i ∈ s, f i) ∘ ofComplex) z = 0 := by
      filter_upwards [hne_nhds, isOpen_upperHalfPlaneSet.mem_nhds τ₀.im_pos] with z hz hzim
      have h0 := congrFun hmul ⟨z, hzim⟩
      simp only [Pi.mul_apply, Pi.zero_apply] at h0
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos hzim] at hz ⊢
      exact (mul_eq_zero.mp h0).resolve_left hz
    exact ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
      (fun i hi ↦ hne i (Finset.mem_cons_of_mem hi)) (funext fun τ ↦ by
        simpa [ofComplex_apply] using hS_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
          (convex_halfSpace_im_gt 0).isPreconnected τ₀.im_pos
          (hS_ev.filter_mono nhdsWithin_le_nhds).frequently τ.im_pos)

private theorem cuspFunction_vadd_eventuallyEq {h : ℝ} (hh : 0 < h) {g : ℍ → ℂ}
    (hgper : Periodic (g ∘ ofComplex) h) (k : ℤ) :
    UpperHalfPlane.cuspFunction h (fun τ : ℍ ↦ g ((k : ℝ) +ᵥ τ)) =ᶠ[𝓝[≠] 0]
      fun q : ℂ ↦ UpperHalfPlane.cuspFunction h g
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (h : ℂ)) * q) := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq hqn
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hq
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hh (mem_ball_zero_iff.mp hqn) hq
  let τ : ℍ := ⟨Function.Periodic.invQParam h q, him⟩
  have hq_shift : Function.Periodic.qParam h (((k : ℝ) +ᵥ τ : ℍ) : ℂ) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (h : ℂ)) * q := by
    have h1 : (((k : ℝ) +ᵥ τ : ℍ) : ℂ) = (τ : ℂ) - (-(k : ℂ)) := by
      rw [UpperHalfPlane.coe_vadd]
      push_cast
      ring
    rw [h1, TauCeti.Periodic.qParam_sub, Function.Periodic.qParam_right_inv hh.ne' hq, mul_comm]
    congr 1
    ring_nf
  rw [cuspFunction_of_ne_zero hq, ofComplex_apply_of_im_pos him,
    ← eq_cuspFunction ((k : ℝ) +ᵥ τ) hh.ne' hgper, hq_shift]

private theorem meromorphicAt_cuspFunction_vadd {h : ℝ} (hh : 0 < h) {g : ℍ → ℂ}
    (hgper : Periodic (g ∘ ofComplex) h) (hgmer : MeromorphicAt (UpperHalfPlane.cuspFunction h g) 0)
    (k : ℤ) : MeromorphicAt (UpperHalfPlane.cuspFunction h (fun τ : ℍ ↦ g ((k : ℝ) +ᵥ τ))) 0 := by
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (h : ℂ))
  obtain ⟨m, hm⟩ := hgmer
  have hm' : MeromorphicAt (fun q : ℂ ↦ UpperHalfPlane.cuspFunction h g (ζ * q)) 0 := by
    refine ⟨m, ?_⟩
    rw [(funext fun q ↦ by
      simp only [sub_zero, smul_eq_mul, mul_pow]
      rw [← mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero m (Complex.exp_ne_zero _))] :
      (fun q : ℂ ↦ (q - 0) ^ m • UpperHalfPlane.cuspFunction h g (ζ * q)) =
        fun q : ℂ ↦ (ζ ^ m)⁻¹ * ((ζ * q - 0) ^ m • UpperHalfPlane.cuspFunction h g (ζ * q)))]
    exact analyticAt_const.mul
      (AnalyticAt.comp (g := fun w : ℂ ↦ (w - 0) ^ m • UpperHalfPlane.cuspFunction h g w)
        (f := fun q : ℂ ↦ ζ * q) (by simpa using hm) (analyticAt_const.mul analyticAt_id))
  exact hm'.congr (cuspFunction_vadd_eventuallyEq hh hgper k).symm

private theorem orderTop_laurentQExpansion_comp_vadd {h : ℝ} (hh : 0 < h) {g : ℍ → ℂ}
    (hgper : Periodic (g ∘ ofComplex) h) (hgmer : MeromorphicAt (UpperHalfPlane.cuspFunction h g) 0)
    (k : ℤ) : (laurentQExpansion h (fun τ : ℍ ↦ g ((k : ℝ) +ᵥ τ))).orderTop =
      (laurentQExpansion h g).orderTop := by
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (h : ℂ))
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  have hcongr := cuspFunction_vadd_eventuallyEq hh hgper k
  have hmer_shift := meromorphicAt_cuspFunction_vadd hh hgper hgmer k
  rw [orderTop_laurentQExpansion hmer_shift, orderTop_laurentQExpansion hgmer,
    meromorphicOrderAt_congr hcongr]
  have ht : Tendsto (fun q : ℂ ↦ ζ * q) (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_const.mul continuous_id).continuousWithinAt.tendsto.trans (by simp),
        eventually_nhdsWithin_of_forall fun q hq ↦ mul_ne_zero hζ_ne hq⟩
  cases ho : meromorphicOrderAt (UpperHalfPlane.cuspFunction h g) 0 using WithTop.recTopCoe with
  | top =>
    rw [meromorphicOrderAt_eq_top_iff] at ho ⊢
    filter_upwards [ht.eventually ho] with q hq
    exact hq
  | coe n =>
    obtain ⟨ψ, hψan, hψne, hψeq⟩ := (meromorphicOrderAt_eq_int_iff hgmer).mp ho
    rw [meromorphicOrderAt_eq_int_iff (hmer_shift.congr hcongr)]
    refine ⟨fun q : ℂ ↦ ζ ^ n * ψ (ζ * q),
      analyticAt_const.mul (AnalyticAt.comp (g := ψ) (f := fun q : ℂ ↦ ζ * q)
        (by simpa using hψan) (analyticAt_const.mul analyticAt_id)),
      mul_ne_zero (zpow_ne_zero n hζ_ne) (by simpa using hψne), ?_⟩
    filter_upwards [ht.eventually hψeq] with q hq
    simp only [sub_zero, smul_eq_mul, mul_zpow] at hq ⊢
    linear_combination hq

/-! ### 2. Width-Scaled and Invariant Cusp Orders -/

/-- Width-scaled integer cusp order `Ord_{Γ₀(N)}(F, a/c)` at `a / c` in width
`gamma0CuspWidth N a c` (returning `0` when `Int.gcd a c ≠ 1` or the expansion vanishes). -/
def cuspOrderGamma0 (N : ℕ) (F : ℍ → ℂ) (a c : ℤ) : ℤ :=
  if hac : Int.gcd a c = 1 then
    ((laurentQExpansion (gamma0CuspWidth N a c : ℝ)
      (fun τ : ℍ ↦ F (sl2zOfCusp a c hac • τ))).orderTop).untop₀
  else 0

/-- Unfolding characterization of `ModularForm.cuspOrderGamma0` for coprime `(a, c)`. -/
theorem cuspOrderGamma0_def (N : ℕ) (F : ℍ → ℂ) {a c : ℤ} (hac : Int.gcd a c = 1) :
    cuspOrderGamma0 N F a c = ((laurentQExpansion (gamma0CuspWidth N a c : ℝ)
        (fun τ : ℍ ↦ F (sl2zOfCusp a c hac • τ))).orderTop).untop₀ := by
  simp [cuspOrderGamma0, hac]

/-- Level-independent rational cusp order `ord(F, a/c)` obtained by dividing the width-`m`
Laurent `q`-expansion order of `τ ↦ F (sl2zOfCusp a c hac • τ)` by `m`. -/
def invariantCuspOrder (F : ℍ → ℂ) (a c : ℤ) : ℚ := by
  classical
  exact if hac : Int.gcd a c = 1 then
    if hex : ∃ m : ℕ, 0 < m ∧
        Periodic ((fun τ : ℍ ↦ F (sl2zOfCusp a c hac • τ)) ∘ ofComplex) (m : ℝ) ∧
        MeromorphicAt (UpperHalfPlane.cuspFunction (m : ℝ)
          (fun τ : ℍ ↦ F (sl2zOfCusp a c hac • τ))) 0 then
      let m := Classical.choose hex
      (((laurentQExpansion (m : ℝ)
        (fun τ : ℍ ↦ F (sl2zOfCusp a c hac • τ))).orderTop).untop₀ : ℚ) / (m : ℚ)
    else 0
  else 0

private theorem orderTop_laurentQExpansion_nat_mul {f : ℍ → ℂ} {b : ℕ} (hb : 0 < b)
    (hper : Periodic (f ∘ ofComplex) (b : ℝ))
    (hmer : MeromorphicAt (UpperHalfPlane.cuspFunction (b : ℝ) f) 0) {a : ℕ} (ha : 0 < a) :
    (laurentQExpansion ((a * b : ℕ) : ℝ) f).orderTop =
      (a : ℕ) * (laurentQExpansion (b : ℝ) f).orderTop := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rw [orderTop_laurentQExpansion
      (by rw [Nat.cast_mul]; exact meromorphicAt_cuspFunction_nat_mul hb_pos hper hmer ha),
    orderTop_laurentQExpansion hmer, Nat.cast_mul]
  exact meromorphicOrderAt_cuspFunction_nat_mul hb_pos hper hmer ha

/-- For any positive integer period `m` at which the cusp function is meromorphic at `0`,
`invariantCuspOrder F a c` equals the width-`m` order divided by `m`. -/
theorem invariantCuspOrder_eq_div_of_periodic {F : ℍ → ℂ} {a c : ℤ} (hac : Int.gcd a c = 1)
    {m : ℕ} (hm : 0 < m)
    (hper : Periodic ((fun τ : ℍ ↦ F (sl2zOfCusp a c hac • τ)) ∘ ofComplex) (m : ℝ))
    (hmer : MeromorphicAt
      (UpperHalfPlane.cuspFunction (m : ℝ) (fun τ : ℍ ↦ F (sl2zOfCusp a c hac • τ))) 0) :
    invariantCuspOrder F a c = (((laurentQExpansion (m : ℝ)
        (fun τ : ℍ ↦ F (sl2zOfCusp a c hac • τ))).orderTop).untop₀ : ℚ) / (m : ℚ) := by
  classical
  have hex : ∃ m : ℕ, 0 < m ∧
      Periodic ((fun τ : ℍ ↦ F (sl2zOfCusp a c hac • τ)) ∘ ofComplex) (m : ℝ) ∧
      MeromorphicAt (UpperHalfPlane.cuspFunction (m : ℝ)
        (fun τ : ℍ ↦ F (sl2zOfCusp a c hac • τ))) 0 := ⟨m, hm, hper, hmer⟩
  simp only [invariantCuspOrder, hac, hex, ↓reduceDIte]
  set m₀ := Classical.choose hex
  obtain ⟨hm₀, hper₀, hmer₀⟩ := Classical.choose_spec hex
  let f : ℍ → ℂ := fun τ : ℍ ↦ F (sl2zOfCusp a c hac • τ)
  have hu_eq : (m : ℤ) * ((laurentQExpansion (m₀ : ℝ) f).orderTop).untop₀ =
      (m₀ : ℤ) * ((laurentQExpansion (m : ℝ) f).orderTop).untop₀ := by
    have h1 := orderTop_laurentQExpansion_nat_mul hm₀ hper₀ hmer₀ hm
    have h2 := orderTop_laurentQExpansion_nat_mul hm hper hmer hm₀
    rw [mul_comm (Classical.choose hex) m] at h2
    have h12 := h1.symm.trans h2
    cases ho₀ : (laurentQExpansion (m₀ : ℝ) f).orderTop using WithTop.recTopCoe with
    | top =>
      cases ho : (laurentQExpansion (m : ℝ) f).orderTop using WithTop.recTopCoe with
      | top => simp
      | coe b =>
        rw [ho₀, ho, WithTop.mul_top (Nat.cast_ne_zero.mpr hm.ne'), ← WithTop.coe_natCast,
          ← WithTop.coe_mul] at h12
        exact absurd h12 WithTop.top_ne_coe
    | coe a =>
      cases ho : (laurentQExpansion (m : ℝ) f).orderTop using WithTop.recTopCoe with
      | top =>
        rw [ho₀, ho, WithTop.mul_top (Nat.cast_ne_zero.mpr hm₀.ne'), ← WithTop.coe_natCast,
          ← WithTop.coe_mul] at h12
        exact absurd h12 WithTop.coe_ne_top
      | coe b =>
        rw [ho₀, ho, ← WithTop.coe_natCast, ← WithTop.coe_natCast, ← WithTop.coe_mul,
          ← WithTop.coe_mul, WithTop.coe_inj] at h12
        simpa [m₀] using h12
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hm₀.ne') (Nat.cast_ne_zero.mpr hm.ne')]
  exact_mod_cast (by linarith : ((laurentQExpansion (m₀ : ℝ) f).orderTop).untop₀ * (m : ℤ) =
    ((laurentQExpansion (m : ℝ) f).orderTop).untop₀ * (m₀ : ℤ))

private theorem periodic_and_meromorphicAt_cuspFunction_width {N : ℕ} [NeZero N] {F : ℍ → ℂ}
    (hholo : MDiff F) (hmod : IsModularFunctionOnGamma0 N F) {a c : ℤ} (hac : Int.gcd a c = 1) :
    Periodic ((fun τ : ℍ ↦ F (sl2zOfCusp a c hac • τ)) ∘ ofComplex) (gamma0CuspWidth N a c : ℝ) ∧
      MeromorphicAt (UpperHalfPlane.cuspFunction (gamma0CuspWidth N a c : ℝ)
        (fun τ : ℍ ↦ F (sl2zOfCusp a c hac • τ))) 0 := by
  let γ := sl2zOfCusp a c hac
  let h := gamma0CuspWidth N a c
  have hh_pos := gamma0CuspWidth_pos N a c
  have hper : Periodic ((fun τ : ℍ ↦ F (γ • τ)) ∘ ofComplex) (h : ℝ) :=
    UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
      rw [← Int.cast_natCast, vadd_int_eq_T_zpow, ← mul_smul,
        (by group : γ * ModularGroup.T ^ (h : ℤ) = (γ * ModularGroup.T ^ (h : ℤ) * γ⁻¹) * γ),
        mul_smul]
      exact hmod.1 _ (sl2zOfCusp_mul_T_pow_width_mul_inv_mem_gamma0 N a c hac) (γ • τ)
  refine ⟨hper, ?_⟩
  obtain ⟨n, hn, hmer_n⟩ := hmod.2 γ
  have hf_mdiff := hholo.comp (mdiff_smul_sl2z γ)
  have hmer_nh : MeromorphicAt
      (UpperHalfPlane.cuspFunction ((n * h : ℕ) : ℝ) (fun τ : ℍ ↦ F (γ • τ))) 0 := by
    rw [Nat.cast_mul, mul_comm]
    exact meromorphicAt_cuspFunction_nat_mul (Nat.cast_pos.mpr hn)
      (periodic_of_mdiff_of_meromorphicAt_cuspFunction hn hf_mdiff hmer_n) hmer_n hh_pos
  rw [Nat.cast_mul] at hmer_nh
  exact meromorphicAt_cuspFunction_of_nat_mul (Nat.cast_pos.mpr hh_pos) hper hf_mdiff hn hmer_nh

private theorem cuspFunction_width_meromorphic {N : ℕ} [NeZero N] {F : ℍ → ℂ}
    (hholo : MDiff F) (hmod : IsModularFunctionOnGamma0 N F) {a c : ℤ} (hac : Int.gcd a c = 1) :
    MeromorphicAt (UpperHalfPlane.cuspFunction (gamma0CuspWidth N a c : ℝ)
      (fun τ : ℍ ↦ F (sl2zOfCusp a c hac • τ))) 0 :=
  (periodic_and_meromorphicAt_cuspFunction_width hholo hmod hac).2

/-- Scaling relation `Ord_{Γ₀(N)}(F, a/c) = h_{Γ₀(N)}(a/c) · ord(F, a/c)`. -/
theorem cuspOrderGamma0_eq_width_mul_invariantCuspOrder {N : ℕ} [NeZero N] {F : ℍ → ℂ}
    (hholo : MDiff F) (hmod : IsModularFunctionOnGamma0 N F) {a c : ℤ} (hac : Int.gcd a c = 1) :
    (cuspOrderGamma0 N F a c : ℚ) = (gamma0CuspWidth N a c : ℚ) * invariantCuspOrder F a c := by
  obtain ⟨hper, hmer⟩ := periodic_and_meromorphicAt_cuspFunction_width hholo hmod hac
  rw [invariantCuspOrder_eq_div_of_periodic hac (gamma0CuspWidth_pos N a c) hper hmer,
    cuspOrderGamma0_def N F hac]
  field_simp [(Nat.cast_ne_zero.mpr (gamma0CuspWidth_pos N a c).ne' :
    (gamma0CuspWidth N a c : ℚ) ≠ 0)]

/-- Independence of matrix representative: any `γ ∈ SL(2, ℤ)` with first column `(a, c)`
yields the same cusp order `cuspOrderGamma0 N F a c`. -/
theorem cuspOrderGamma0_eq_of_col_eq {N : ℕ} [NeZero N] {F : ℍ → ℂ} (hholo : MDiff F)
    (hmod : IsModularFunctionOnGamma0 N F) {a c : ℤ} (hac : Int.gcd a c = 1) {γ : SL(2, ℤ)}
    (h0 : γ 0 0 = a) (h1 : γ 1 0 = c) :
    ((laurentQExpansion (gamma0CuspWidth N a c : ℝ) (fun τ : ℍ ↦ F (γ • τ))).orderTop).untop₀ =
      cuspOrderGamma0 N F a c := by
  obtain ⟨k, rfl⟩ := exists_eq_sl2zOfCusp_mul_T_zpow hac h0 h1
  obtain ⟨hper, hmer⟩ := periodic_and_meromorphicAt_cuspFunction_width hholo hmod hac
  rw [(funext fun τ ↦ by rw [mul_smul, vadd_int_eq_T_zpow] :
      (fun τ : ℍ ↦ F ((sl2zOfCusp a c hac * ModularGroup.T ^ k) • τ)) =
        fun τ : ℍ ↦ F (sl2zOfCusp a c hac • ((k : ℝ) +ᵥ τ))),
    orderTop_laurentQExpansion_comp_vadd (Nat.cast_pos.mpr (gamma0CuspWidth_pos N a c))
      hper hmer k, cuspOrderGamma0_def N F hac]

/-- At `(1, N)` (`Γ₀(N)`-equivalent to `∞`), `cuspOrderGamma0 N F 1 N` equals the order of the
standard width-`1` Laurent `q`-expansion of `F` at `i∞`. -/
theorem cuspOrderGamma0_one_self_eq_laurentQExpansion {N : ℕ} [NeZero N] {F : ℍ → ℂ}
    (hholo : MDiff F) (hmod : IsModularFunctionOnGamma0 N F) :
    cuspOrderGamma0 N F 1 (N : ℤ) = ((laurentQExpansion 1 F).orderTop).untop₀ := by
  let g := sl2zOfDetOne 1 0 (N : ℤ) 1 (by ring)
  have hg_mem : g ∈ CongruenceSubgroup.Gamma0 N := by
    rw [CongruenceSubgroup.Gamma0_mem]
    simp [g, sl2zOfDetOne]
  rw [← cuspOrderGamma0_eq_of_col_eq (γ := g) hholo hmod (Int.gcd_one_left _)
      (by simp [g, sl2zOfDetOne]) (by simp [g, sl2zOfDetOne]),
    gamma0CuspWidth_one_self]
  have hfg : (fun τ : ℍ ↦ F (g • τ)) = F := funext fun τ ↦ hmod.1 g hg_mem τ
  rw [hfg]
  simp

/-- Every constant function has `cuspOrderGamma0` equal to `0`. -/
@[simp]
theorem cuspOrderGamma0_const (N : ℕ) (c₀ : ℂ) (a c : ℤ) :
    cuspOrderGamma0 N (fun _ ↦ c₀) a c = 0 := by
  by_cases hac : Int.gcd a c = 1 <;> by_cases hc₀ : c₀ = 0 <;> simp [cuspOrderGamma0, hac, hc₀]

/-- Ultrametric inequality for `cuspOrderGamma0` under addition. -/
theorem cuspOrderGamma0_add_ge_min {N : ℕ} [NeZero N] {F G : ℍ → ℂ}
    (hF_holo : MDiff F) (hG_holo : MDiff G)
    (hF : IsModularFunctionOnGamma0 N F) (hG : IsModularFunctionOnGamma0 N G)
    {a c : ℤ} (hac : Int.gcd a c = 1) (hFG_ne : (laurentQExpansion (gamma0CuspWidth N a c : ℝ)
      (fun τ : ℍ ↦ (F + G) (sl2zOfCusp a c hac • τ))).orderTop ≠ ⊤) :
    min (cuspOrderGamma0 N F a c) (cuspOrderGamma0 N G a c) ≤ cuspOrderGamma0 N (F + G) a c := by
  let h := gamma0CuspWidth N a c
  rw [cuspOrderGamma0_def N F hac, cuspOrderGamma0_def N G hac, cuspOrderGamma0_def N (F + G) hac]
  set x := laurentQExpansion (h : ℝ) (fun τ : ℍ ↦ F (sl2zOfCusp a c hac • τ))
  set y := laurentQExpansion (h : ℝ) (fun τ : ℍ ↦ G (sl2zOfCusp a c hac • τ))
  have hsum_eq : laurentQExpansion (gamma0CuspWidth N a c : ℝ)
      (fun τ : ℍ ↦ (F + G) (sl2zOfCusp a c hac • τ)) = x + y :=
    laurentQExpansion_add (cuspFunction_width_meromorphic hF_holo hF hac)
      (cuspFunction_width_meromorphic hG_holo hG hac)
  rw [hsum_eq]
  by_cases hx : x.orderTop = ⊤
  · rw [HahnSeries.orderTop_eq_top.mp hx, HahnSeries.orderTop_zero, WithTop.untop₀_top, zero_add]
    exact min_le_right 0 _
  by_cases hy : y.orderTop = ⊤
  · rw [HahnSeries.orderTop_eq_top.mp hy, HahnSeries.orderTop_zero, WithTop.untop₀_top, add_zero]
    exact min_le_left _ 0
  rw [hsum_eq] at hFG_ne
  rw [← WithTop.coe_le_coe, WithTop.coe_min, WithTop.coe_untop₀_of_ne_top hx,
    WithTop.coe_untop₀_of_ne_top hy, WithTop.coe_untop₀_of_ne_top hFG_ne]
  exact HahnSeries.min_orderTop_le_orderTop_add

/-- Ultrametric inequality for `cuspOrderGamma0` under subtraction. -/
theorem cuspOrderGamma0_sub_ge_min {N : ℕ} [NeZero N] {F G : ℍ → ℂ}
    (hF_holo : MDiff F) (hG_holo : MDiff G)
    (hF : IsModularFunctionOnGamma0 N F) (hG : IsModularFunctionOnGamma0 N G)
    {a c : ℤ} (hac : Int.gcd a c = 1) (hFG_ne : (laurentQExpansion (gamma0CuspWidth N a c : ℝ)
      (fun τ : ℍ ↦ (F - G) (sl2zOfCusp a c hac • τ))).orderTop ≠ ⊤) :
    min (cuspOrderGamma0 N F a c) (cuspOrderGamma0 N G a c) ≤ cuspOrderGamma0 N (F - G) a c := by
  have hneg : cuspOrderGamma0 N (-G) a c = cuspOrderGamma0 N G a c := by
    rw [cuspOrderGamma0_def N (-G) hac, cuspOrderGamma0_def N G hac]
    change ((laurentQExpansion _ (-(fun τ : ℍ ↦ G (sl2zOfCusp a c hac • τ)))).orderTop).untop₀ = _
    rw [laurentQExpansion_neg (cuspFunction_width_meromorphic hG_holo hG hac),
      HahnSeries.orderTop_neg]
  rw [sub_eq_add_neg, ← hneg]
  exact cuspOrderGamma0_add_ge_min hF_holo hG_holo.neg hF hG.neg hac
    (by simpa [sub_eq_add_neg] using hFG_ne)

/-- Additivity of `cuspOrderGamma0` under multiplication. -/
theorem cuspOrderGamma0_mul {N : ℕ} [NeZero N] {F G : ℍ → ℂ}
    (hF_holo : MDiff F) (hG_holo : MDiff G)
    (hF : IsModularFunctionOnGamma0 N F) (hG : IsModularFunctionOnGamma0 N G)
    {a c : ℤ} (hac : Int.gcd a c = 1) (hF_ne : (laurentQExpansion (gamma0CuspWidth N a c : ℝ)
      (fun τ : ℍ ↦ F (sl2zOfCusp a c hac • τ))).orderTop ≠ ⊤)
    (hG_ne : (laurentQExpansion (gamma0CuspWidth N a c : ℝ)
      (fun τ : ℍ ↦ G (sl2zOfCusp a c hac • τ))).orderTop ≠ ⊤) :
    cuspOrderGamma0 N (F * G) a c = cuspOrderGamma0 N F a c + cuspOrderGamma0 N G a c := by
  rw [cuspOrderGamma0_def N (F * G) hac, cuspOrderGamma0_def N F hac, cuspOrderGamma0_def N G hac]
  change ((laurentQExpansion _ ((fun τ ↦ F _) * (fun τ ↦ G _))).orderTop).untop₀ = _
  rw [laurentQExpansion_mul (cuspFunction_width_meromorphic hF_holo hF hac)
      (cuspFunction_width_meromorphic hG_holo hG hac), HahnSeries.orderTop_mul]
  exact WithTop.untop₀_add hF_ne hG_ne

/-- Negation of `cuspOrderGamma0` under pointwise inversion. -/
theorem cuspOrderGamma0_inv {N : ℕ} [NeZero N] {F : ℍ → ℂ}
    (hF_holo : MDiff F) (hF : IsModularFunctionOnGamma0 N F) {a c : ℤ} (hac : Int.gcd a c = 1) :
    cuspOrderGamma0 N F⁻¹ a c = -cuspOrderGamma0 N F a c := by
  rw [cuspOrderGamma0_def N F⁻¹ hac, cuspOrderGamma0_def N F hac]
  have hinv_eq : laurentQExpansion (gamma0CuspWidth N a c : ℝ)
        (fun τ : ℍ ↦ F⁻¹ (sl2zOfCusp a c hac • τ)) =
      (laurentQExpansion (gamma0CuspWidth N a c : ℝ)
        (fun τ : ℍ ↦ F (sl2zOfCusp a c hac • τ)))⁻¹ :=
    laurentQExpansion_inv (cuspFunction_width_meromorphic hF_holo hF hac)
  rw [hinv_eq]
  set x := laurentQExpansion (gamma0CuspWidth N a c : ℝ) (fun τ : ℍ ↦ F (sl2zOfCusp a c hac • τ))
  by_cases hx : x = 0
  · simp [hx]
  · have h1 : (x * x⁻¹).orderTop = (1 : HahnSeries ℤ ℂ).orderTop := by rw [mul_inv_cancel₀ hx]
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_one] at h1
    cases hxo : x.orderTop using WithTop.recTopCoe with
    | top => exact absurd (HahnSeries.orderTop_eq_top.mp hxo) hx
    | coe n =>
      cases hxio : x⁻¹.orderTop using WithTop.recTopCoe with
      | top => rw [hxo, hxio, WithTop.add_top] at h1; exact absurd h1 WithTop.top_ne_zero
      | coe m =>
        rw [hxo, hxio, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_inj] at h1
        simp [eq_neg_of_add_eq_zero_right h1]

/-! ### 3. Rankin's Cusp Valence Criterion -/

/-- Double-coset decomposition of `Γ₀(N) \ SL(2, ℤ)` indexed by cusp representatives
`s ∈ gamma0Cusps N` and shifts `0 ≤ j < gamma0CuspWidth N s.1 s.2`. -/
def doubleCosetEquivGamma0 (N : ℕ) [NeZero N] :
    (Σ s : gamma0Cusps N, Fin (gamma0CuspWidth N s.1.1 s.1.2)) ≃
      Quotient (MulAction.orbitRel (CongruenceSubgroup.Gamma0 N) SL(2, ℤ)) := by
  refine Equiv.ofBijective (fun ⟨s, j⟩ ↦
    ⟦sl2zOfCusp s.1.1 s.1.2 (gcd_eq_one_of_mem_gamma0Cusps s.2) * ModularGroup.T ^ (j : ℤ)⟧)
    ⟨?_, ?_⟩
  · rintro ⟨⟨s₁, hs₁⟩, j₁⟩ ⟨⟨s₂, hs₂⟩, j₂⟩ heq
    rw [Quotient.eq] at heq
    obtain ⟨⟨g, hg⟩, hgab⟩ := heq
    simp only [Subgroup.smul_def, smul_eq_mul] at hgab
    have h1 := gcd_eq_one_of_mem_gamma0Cusps hs₁
    have h2 := gcd_eq_one_of_mem_gamma0Cusps hs₂
    have hrel : g * sl2zOfCusp s₂.1 s₂.2 h2 =
        sl2zOfCusp s₁.1 s₁.2 h1 * ModularGroup.T ^ ((j₁ : ℤ) - (j₂ : ℤ)) := by
      calc g * sl2zOfCusp s₂.1 s₂.2 h2
          = (g * (sl2zOfCusp s₂.1 s₂.2 h2 * ModularGroup.T ^ (j₂ : ℤ))) *
              (ModularGroup.T ^ (j₂ : ℤ))⁻¹ := by group
        _ = (sl2zOfCusp s₁.1 s₁.2 h1 * ModularGroup.T ^ (j₁ : ℤ)) *
              (ModularGroup.T ^ (j₂ : ℤ))⁻¹ := by rw [hgab]
        _ = sl2zOfCusp s₁.1 s₁.2 h1 * ModularGroup.T ^ ((j₁ : ℤ) - (j₂ : ℤ)) := by
          rw [mul_assoc, ← _root_.zpow_sub]
    have hs_eq : s₂ = s₁ := eq_of_mem_gamma0Cusps_doubleCoset hs₂ hs₁ h2 h1 hg hrel
    subst hs_eq
    have hconj : sl2zOfCusp s₂.1 s₂.2 h2 * ModularGroup.T ^ ((j₁ : ℤ) - (j₂ : ℤ)) *
        (sl2zOfCusp s₂.1 s₂.2 h2)⁻¹ ∈ CongruenceSubgroup.Gamma0 N := by
      have : sl2zOfCusp s₂.1 s₂.2 h2 * ModularGroup.T ^ ((j₁ : ℤ) - (j₂ : ℤ)) *
          (sl2zOfCusp s₂.1 s₂.2 h2)⁻¹ = g := by rw [← hrel]; group
      rwa [this]
    obtain ⟨q, hq⟩ := (sl2zOfCusp_mul_T_zpow_mul_inv_mem_gamma0_iff N s₂.1 s₂.2 h2 _).mp hconj
    have hj_eq : j₁ = j₂ := by
      ext
      have hj1_lt : (j₁ : ℤ) < gamma0CuspWidth N s₂.1 s₂.2 := Int.ofNat_lt.mpr j₁.isLt
      have hj2_lt : (j₂ : ℤ) < gamma0CuspWidth N s₂.1 s₂.2 := Int.ofNat_lt.mpr j₂.isLt
      have hq0 : q = 0 := by nlinarith
      subst hq0
      omega
    subst hj_eq
    rfl
  · intro x
    obtain ⟨s, _, g, k, hs_mem, hg, hgk⟩ := exists_mem_gamma0Cusps_doubleCoset (N := N) x.out
    let h := gamma0CuspWidth N s.1 s.2
    have hh_pos := gamma0CuspWidth_pos N s.1 s.2
    let q : ℤ := k / (h : ℤ)
    have hr_nonneg := Int.emod_nonneg k (Nat.cast_ne_zero.mpr hh_pos.ne')
    have hj_lt : (k % (h : ℤ)).toNat < h := by
      rw [← Int.ofNat_lt, Int.toNat_of_nonneg hr_nonneg]
      exact Int.emod_lt_of_pos k (Nat.cast_pos.mpr hh_pos)
    let j : Fin h := ⟨(k % (h : ℤ)).toNat, hj_lt⟩
    have hj_coe : (j : ℤ) = k % (h : ℤ) := Int.toNat_of_nonneg hr_nonneg
    let hac := gcd_eq_one_of_mem_gamma0Cusps hs_mem
    let γ₀ := sl2zOfCusp s.1 s.2 hac
    refine ⟨⟨⟨s, hs_mem⟩, j⟩, ?_⟩
    rw [← Quotient.out_eq x, Quotient.eq]
    refine ⟨⟨(γ₀ * ModularGroup.T ^ ((h : ℤ) * q) * γ₀⁻¹)⁻¹ * g,
      (CongruenceSubgroup.Gamma0 N).mul_mem (inv_mem ((sl2zOfCusp_mul_T_zpow_mul_inv_mem_gamma0_iff
        N s.1 s.2 hac ((h : ℤ) * q)).mpr ⟨q, rfl⟩)) hg⟩, ?_⟩
    simp only [Subgroup.smul_def, smul_eq_mul]
    have hk_decomp : k = (h : ℤ) * q + (j : ℤ) := by
      have hdiv := Int.mul_ediv_add_emod k (h : ℤ)
      linarith [hdiv, hj_coe]
    have h1 : γ₀ * ModularGroup.T ^ k =
        (γ₀ * ModularGroup.T ^ ((h : ℤ) * q) * γ₀⁻¹) * (γ₀ * ModularGroup.T ^ (j : ℤ)) := by
      rw [hk_decomp, _root_.zpow_add]
      group
    change (γ₀ * ModularGroup.T ^ ((h : ℤ) * q) * γ₀⁻¹)⁻¹ * g * x.out =
      γ₀ * ModularGroup.T ^ (j : ℤ)
    rw [mul_assoc, hgk, h1, inv_mul_cancel_left]

/-- The level-`1` norm product `𝒩_N(F)(τ) = ∏_{Γ₀(N) γ ∈ Γ₀(N) \ SL(2, ℤ)} F(γ • τ)`. -/
def normProdGamma0 (N : ℕ) [NeZero N] (F : ℍ → ℂ) (τ : ℍ) : ℂ :=
  let _ := Fintype.ofEquiv _ (doubleCosetEquivGamma0 N)
  ∏ x : Quotient (MulAction.orbitRel (CongruenceSubgroup.Gamma0 N) SL(2, ℤ)), F (x.out • τ)

/-- `normProdGamma0 N F` is invariant under the weight-`0` action of `SL(2, ℤ)`. -/
theorem normProdGamma0_smul_SL2Z (N : ℕ) [NeZero N] {F : ℍ → ℂ}
    (hF : ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ τ : ℍ, F (γ • τ) = F τ)
    (α : SL(2, ℤ)) (τ : ℍ) : normProdGamma0 N F (α • τ) = normProdGamma0 N F τ := by
  let r := MulAction.orbitRel (CongruenceSubgroup.Gamma0 N) SL(2, ℤ)
  let Q := Quotient r
  let _ : Fintype Q := Fintype.ofEquiv _ (doubleCosetEquivGamma0 N)
  have hwell : ∀ (γ₁ γ₂ : SL(2, ℤ)) (u : ℍ), r γ₁ γ₂ → F (γ₁ • u) = F (γ₂ • u) := by
    rintro _ γ₂ u ⟨⟨g, hg⟩, rfl⟩
    dsimp only
    rw [Subgroup.smul_def, smul_eq_mul, mul_smul]
    exact hF g hg (γ₂ • u)
  let e : Q ≃ Q :=
    { toFun := Quotient.lift (fun γ ↦ ⟦γ * α⁻¹⟧) fun _ _ ⟨⟨g, hg⟩, h⟩ ↦ Quotient.sound ⟨⟨g, hg⟩, by
          simp only [Subgroup.smul_def, smul_eq_mul] at h ⊢; rw [← mul_assoc, h]⟩
      invFun := Quotient.lift (fun γ ↦ ⟦γ * α⟧) fun _ _ ⟨⟨g, hg⟩, h⟩ ↦
        Quotient.sound ⟨⟨g, hg⟩, by
          simp only [Subgroup.smul_def, smul_eq_mul] at h ⊢; rw [← mul_assoc, h]⟩
      left_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ by simp [mul_assoc]
      right_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ by simp [mul_assoc] }
  simp only [normProdGamma0]
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  have hout : r (e x).out (x.out * α⁻¹) := Quotient.exact (by
    rw [Quotient.out_eq]
    have hx : (⟦x.out⟧ : Q) = x := Quotient.out_eq x
    conv_lhs => rw [← hx]
    rfl)
  rw [hwell _ _ (α • τ) hout, ← mul_smul, inv_mul_cancel_right]

/-- `normProdGamma0 N F` is holomorphic on `ℍ` whenever `F` is holomorphic on `ℍ`. -/
theorem mdifferentiable_normProdGamma0 (N : ℕ) [NeZero N] {F : ℍ → ℂ} (hholo : MDiff F) :
    MDiff (normProdGamma0 N F) := by
  let Q := Quotient (MulAction.orbitRel (CongruenceSubgroup.Gamma0 N) SL(2, ℤ))
  let _ : Fintype Q := Fintype.ofEquiv _ (doubleCosetEquivGamma0 N)
  have h : normProdGamma0 N F = ∏ x : Q, fun τ : ℍ ↦ F (x.out • τ) :=
    funext fun τ ↦ by
      dsimp only [normProdGamma0]
      exact (Finset.prod_apply τ (Finset.univ : Finset Q) (fun x ↦ fun τ ↦ F (x.out • τ))).symm
  rw [h]
  exact mdifferentiable_finset_prod Finset.univ fun x _ ↦ hholo.comp (mdiff_smul_sl2z x.out)

private def cuspBlockProd (N : ℕ) (F : ℍ → ℂ) (a c : ℤ) (hac : Int.gcd a c = 1) (τ : ℍ) : ℂ :=
  ∏ j : Fin (gamma0CuspWidth N a c), F ((sl2zOfCusp a c hac * ModularGroup.T ^ (j : ℤ)) • τ)

private theorem normProdGamma0_eq_prod_cuspBlockProd (N : ℕ) [NeZero N] {F : ℍ → ℂ}
    (hF : ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ τ : ℍ, F (γ • τ) = F τ) :
    normProdGamma0 N F = ∏ s ∈ (gamma0Cusps N).attach,
        cuspBlockProd N F s.1.1 s.1.2 (gcd_eq_one_of_mem_gamma0Cusps s.2) := by
  let r := MulAction.orbitRel (CongruenceSubgroup.Gamma0 N) SL(2, ℤ)
  let _ := Fintype.ofEquiv _ (doubleCosetEquivGamma0 N)
  have hwell : ∀ γ₁ γ₂ : SL(2, ℤ), r γ₁ γ₂ → ∀ τ : ℍ, F (γ₁ • τ) = F (γ₂ • τ) := by
    rintro _ γ₂ ⟨⟨g, hg⟩, rfl⟩ τ
    dsimp only
    rw [Subgroup.smul_def, smul_eq_mul, mul_smul]
    exact hF g hg (γ₂ • τ)
  ext τ
  simp only [normProdGamma0, cuspBlockProd, Finset.prod_apply]
  rw [← Equiv.prod_comp (doubleCosetEquivGamma0 N), Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun s _ ↦ Finset.prod_congr rfl fun j _ ↦ hwell _ _ ?_ τ
  exact Quotient.exact (by rw [Quotient.out_eq]; rfl)

private theorem cuspBlockProd_meromorphic_and_orderTop (N : ℕ) [NeZero N] {F : ℍ → ℂ}
    (hholo : MDiff F) (hmod : IsModularFunctionOnGamma0 N F) {a c : ℤ} (hac : Int.gcd a c = 1) :
    MeromorphicAt (UpperHalfPlane.cuspFunction 1 (cuspBlockProd N F a c hac)) 0 ∧
      (laurentQExpansion 1 (cuspBlockProd N F a c hac)).orderTop =
        (laurentQExpansion (gamma0CuspWidth N a c : ℝ)
          (fun τ : ℍ ↦ F (sl2zOfCusp a c hac • τ))).orderTop := by
  let γ := sl2zOfCusp a c hac
  let h := gamma0CuspWidth N a c
  have hh_pos := gamma0CuspWidth_pos N a c
  have hh_real : (0 : ℝ) < h := Nat.cast_pos.mpr hh_pos
  let f : ℍ → ℂ := fun τ ↦ F (γ • τ)
  obtain ⟨hf_per, hf_mer⟩ := periodic_and_meromorphicAt_cuspFunction_width hholo hmod hac
  have hf_mdiff := hholo.comp (mdiff_smul_sl2z γ)
  let P : ℍ → ℂ := fun τ ↦ ∏ j : Fin h, f ((j : ℝ) +ᵥ τ)
  have hP_eq : cuspBlockProd N F a c hac = P := by
    ext τ
    simp only [cuspBlockProd, P, f, γ]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mul_smul, ← vadd_int_eq_T_zpow]
    simp only [Int.cast_natCast]
  rw [hP_eq]
  have hP_per : Periodic (P ∘ ofComplex) (1 : ℝ) := by
    refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
    let g : ℕ → ℂ := fun k ↦ f ((k : ℝ) +ᵥ τ)
    have gh : g h = g 0 := by
      have h1 := hf_per (τ : ℂ)
      simp only [Function.comp_apply, ofComplex_apply] at h1
      have harg : ofComplex ((τ : ℂ) + (h : ℝ)) = (h : ℝ) +ᵥ τ := by
        rw [ofComplex_apply_of_im_pos (by simp [τ.im_pos])]
        ext
        simp [UpperHalfPlane.coe_vadd, add_comm]
      rw [harg] at h1
      simpa [g, f, γ] using h1
    have hshift : ∀ j : Fin h, f ((j : ℝ) +ᵥ ((1 : ℝ) +ᵥ τ)) = g (j.val + 1) := fun j ↦ by
      simp only [g]
      congr 1
      ext
      simp only [UpperHalfPlane.coe_vadd]
      push_cast
      ring
    simp only [P]
    simp_rw [hshift]
    have hprod_eq : ∀ n : ℕ, h = n →
        ∏ j : Fin n, g (j.val + 1) = ∏ j : Fin n, g j.val := by
      intro n hn_eq
      cases n with
      | zero => omega
      | succ m =>
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
        simp only [Fin.val_castSucc, Fin.val_last, ← hn_eq, gh, Fin.val_zero, Fin.val_succ,
          mul_comm]
    exact hprod_eq h rfl
  have hP_mdiff : MDiff P := by
    rw [(funext fun τ ↦ by simp [P, Finset.prod_apply] :
      P = ∏ j : Fin h, fun τ : ℍ ↦ f ((j : ℝ) +ᵥ τ))]
    refine mdifferentiable_finset_prod Finset.univ fun j _ ↦ hf_mdiff.comp ?_
    change MDiff (fun τ : ℍ ↦ (j : ℝ) +ᵥ τ)
    rw [(funext fun τ ↦ (TauCeti.Matrix.GeneralLinearGroup.upperRightHom_smul (j : ℝ) τ).symm :
      (fun τ : ℍ ↦ (j : ℝ) +ᵥ τ) =
        fun τ : ℍ ↦ (Matrix.GeneralLinearGroup.upperRightHom (j : ℝ)) • τ)]
    exact UpperHalfPlane.mdifferentiable_smul (by simp)
  have hcongr_prod : UpperHalfPlane.cuspFunction (h : ℝ) P =ᶠ[𝓝[≠] 0] fun q : ℂ ↦ ∏ j : Fin h,
        UpperHalfPlane.cuspFunction (h : ℝ) (fun τ : ℍ ↦ f ((j : ℝ) +ᵥ τ)) q := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    simp only [P, cuspFunction_of_ne_zero (Set.mem_compl_singleton_iff.mp hq)]
  have hterm_mer : ∀ j : Fin h,
      MeromorphicAt (UpperHalfPlane.cuspFunction (h : ℝ) (fun τ : ℍ ↦ f ((j : ℝ) +ᵥ τ))) 0 :=
    fun j ↦ meromorphicAt_cuspFunction_vadd hh_real hf_per hf_mer (j : ℤ)
  have hP_mer_h := (MeromorphicAt.fun_prod fun j _ ↦ hterm_mer j).congr hcongr_prod.symm
  have hP_mer_1 : MeromorphicAt (UpperHalfPlane.cuspFunction 1 P) 0 := by
    have h1 := meromorphicAt_cuspFunction_of_nat_mul zero_lt_one hP_per hP_mdiff hh_pos
    rw [mul_one] at h1
    exact h1 hP_mer_h
  refine ⟨hP_mer_1, ?_⟩
  have hord_h : (laurentQExpansion (h : ℝ) P).orderTop =
      (h : ℕ) * (laurentQExpansion (h : ℝ) f).orderTop := by
    rw [orderTop_laurentQExpansion hP_mer_h, meromorphicOrderAt_congr hcongr_prod,
      meromorphicOrderAt_fun_prod (fun j _ ↦ hterm_mer j)]
    have hsum_eq : ∑ j : Fin h, meromorphicOrderAt (UpperHalfPlane.cuspFunction (h : ℝ)
          (fun τ : ℍ ↦ f ((j : ℝ) +ᵥ τ))) 0 =
        ∑ _j : Fin h, (laurentQExpansion (h : ℝ) f).orderTop := Finset.sum_congr rfl fun j _ ↦ by
      rw [← orderTop_laurentQExpansion (hterm_mer j)]
      simpa [f, γ] using orderTop_laurentQExpansion_comp_vadd hh_real hf_per hf_mer (j : ℤ)
    rw [hsum_eq]
    cases hord_f : (laurentQExpansion (h : ℝ) f).orderTop using WithTop.recTopCoe with
    | top =>
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hh_pos.ne'
      dsimp only [h]
      rw [hm]
      simp only [Nat.cast_succ, succ_nsmul, WithTop.add_top]
      exact (WithTop.mul_top (by norm_cast)).symm
    | coe nf =>
      rw [← WithTop.coe_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← WithTop.coe_natCast, WithTop.coe_mul]
  have hord_h' : (laurentQExpansion (h : ℝ) P).orderTop =
      (h : ℕ) * (laurentQExpansion 1 P).orderTop := by
    rw [orderTop_laurentQExpansion hP_mer_h, orderTop_laurentQExpansion hP_mer_1]
    have h1 := meromorphicOrderAt_cuspFunction_nat_mul zero_lt_one hP_per hP_mer_1 hh_pos
    rw [mul_one] at h1
    exact h1
  cases ha : (laurentQExpansion 1 P).orderTop using WithTop.recTopCoe with
  | top =>
    cases hb : (laurentQExpansion (h : ℝ) f).orderTop using WithTop.recTopCoe with
    | top => rfl
    | coe nb =>
      rw [ha, WithTop.mul_top (Nat.cast_ne_zero.mpr hh_pos.ne')] at hord_h'
      rw [hb, ← WithTop.coe_natCast, ← WithTop.coe_mul] at hord_h
      exact absurd (hord_h'.symm.trans hord_h) WithTop.top_ne_coe
  | coe na =>
    cases hb : (laurentQExpansion (h : ℝ) f).orderTop using WithTop.recTopCoe with
    | top =>
      rw [ha, ← WithTop.coe_natCast, ← WithTop.coe_mul] at hord_h'
      rw [hb, WithTop.mul_top (Nat.cast_ne_zero.mpr hh_pos.ne')] at hord_h
      exact absurd (hord_h'.symm.trans hord_h) WithTop.coe_ne_top
    | coe nb =>
      rw [ha, ← WithTop.coe_natCast, ← WithTop.coe_mul] at hord_h'
      rw [hb, ← WithTop.coe_natCast, ← WithTop.coe_mul] at hord_h
      exact congrArg _ (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hh_pos.ne')
        (WithTop.coe_inj.mp (hord_h'.symm.trans hord_h)))

private theorem cuspFunction_finset_prod_eventuallyEq {ι : Type*} (s : Finset ι) (g : ι → ℍ → ℂ) :
    UpperHalfPlane.cuspFunction 1 (∏ i ∈ s, g i) =ᶠ[𝓝[≠] 0]
      fun q : ℂ ↦ ∏ i ∈ s, UpperHalfPlane.cuspFunction 1 (g i) q := by
  filter_upwards [self_mem_nhdsWithin] with q hq
  simp only [cuspFunction_of_ne_zero (Set.mem_compl_singleton_iff.mp hq), Finset.prod_apply]

private theorem meromorphicAt_cuspFunction_normProdGamma0 (N : ℕ) [NeZero N] {F : ℍ → ℂ}
    (hholo : MDiff F) (hmod : IsModularFunctionOnGamma0 N F) :
    MeromorphicAt (UpperHalfPlane.cuspFunction 1 (normProdGamma0 N F)) 0 := by
  rw [normProdGamma0_eq_prod_cuspBlockProd N hmod.1]
  exact (MeromorphicAt.fun_prod fun s _ ↦ (cuspBlockProd_meromorphic_and_orderTop N hholo hmod
      (gcd_eq_one_of_mem_gamma0Cusps s.2)).1).congr (cuspFunction_finset_prod_eventuallyEq _ _).symm

/-- Order at `i∞` of `normProdGamma0 N F`: equals `∑_{s ∈ gamma0Cusps N} Ord_{Γ₀(N)}(F, s)`. -/
theorem orderTop_laurentQExpansion_normProdGamma0 (N : ℕ) [NeZero N] {F : ℍ → ℂ}
    (hholo : MDiff F) (hmod : IsModularFunctionOnGamma0 N F) :
    (laurentQExpansion 1 (normProdGamma0 N F)).orderTop = ∑ s ∈ (gamma0Cusps N).attach,
        (laurentQExpansion (gamma0CuspWidth N s.1.1 s.1.2 : ℝ)
          (fun τ : ℍ ↦ F (sl2zOfCusp s.1.1 s.1.2
            (gcd_eq_one_of_mem_gamma0Cusps s.2) • τ))).orderTop := by
  rw [orderTop_laurentQExpansion
      (meromorphicAt_cuspFunction_normProdGamma0 N hholo hmod),
    normProdGamma0_eq_prod_cuspBlockProd N hmod.1,
    meromorphicOrderAt_congr (cuspFunction_finset_prod_eventuallyEq _ _),
    meromorphicOrderAt_fun_prod fun s _ ↦ (cuspBlockProd_meromorphic_and_orderTop N hholo hmod
        (gcd_eq_one_of_mem_gamma0Cusps s.2)).1]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hb := cuspBlockProd_meromorphic_and_orderTop N hholo hmod (gcd_eq_one_of_mem_gamma0Cusps s.2)
  rw [← orderTop_laurentQExpansion hb.1]
  exact hb.2

/-- **Rankin's Cusp Valence Criterion** (Rankin 1977, Theorem 4.1.4): if `F : ℍ → ℂ` is a
holomorphic modular function on `Γ₀(N)` (`N ≥ 1`) with `∑_{s ∈ gamma0Cusps N} Ord(F, s) > 0`,
then `F = 0`. -/
theorem eq_zero_of_cuspOrderGamma0_sum_pos {N : ℕ} [NeZero N] {F : ℍ → ℂ}
    (hholo : MDiff F) (hmod : IsModularFunctionOnGamma0 N F) (D : ℤ × ℤ → ℤ)
    (hcusps : ∀ s ∈ gamma0Cusps N, s ≠ (1, (N : ℤ)) → D s ≤ cuspOrderGamma0 N F s.1 s.2)
    (hinf : -(∑ s ∈ (gamma0Cusps N).erase (1, (N : ℤ)), D s) < cuspOrderGamma0 N F 1 (N : ℤ)) :
    F = 0 := by
  classical
  have hsum_pos : 0 < ∑ s ∈ gamma0Cusps N, cuspOrderGamma0 N F s.1 s.2 := by
    rw [← Finset.add_sum_erase (gamma0Cusps N) _ (one_self_mem_gamma0Cusps N)]
    have := Finset.sum_le_sum fun s hs ↦
      hcusps s (Finset.mem_of_mem_erase hs) (Finset.ne_of_mem_erase hs)
    linarith
  by_cases hex_top : ∃ s ∈ (gamma0Cusps N).attach,
      (laurentQExpansion (gamma0CuspWidth N s.1.1 s.1.2 : ℝ)
        (fun τ : ℍ ↦ F (sl2zOfCusp s.1.1 s.1.2
          (gcd_eq_one_of_mem_gamma0Cusps s.2) • τ))).orderTop = ⊤
  · obtain ⟨s, _, htop⟩ := hex_top
    have hac := gcd_eq_one_of_mem_gamma0Cusps s.2
    let γ := sl2zOfCusp s.1.1 s.1.2 hac
    let h := gamma0CuspWidth N s.1.1 s.1.2
    have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr (gamma0CuspWidth_pos N s.1.1 s.1.2)
    obtain ⟨hf_per, hf_mer⟩ := periodic_and_meromorphicAt_cuspFunction_width hholo hmod hac
    rw [orderTop_laurentQExpansion hf_mer, meromorphicOrderAt_eq_top_iff] at htop
    obtain ⟨U, hU_nhds, hU_imp⟩ :=
      Filter.eventually_iff_exists_mem.mp (eventually_nhdsWithin_iff.mp htop)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
    obtain ⟨Y, hY_pos, hY_bound⟩ := exists_im_threshold_qParam_lt hh_pos hr_pos
    let f_γ : ℍ → ℂ := fun τ ↦ F (γ • τ)
    have h_an_uhp : AnalyticOnNhd ℂ (f_γ ∘ ofComplex) upperHalfPlaneSet :=
      fun z hz ↦ analyticAt_comp_ofComplex (hholo.comp (mdiff_smul_sl2z γ)) hz
    have hΩ_nhds : {z : ℂ | Y < z.im} ∈ 𝓝 ((Y + 1 : ℝ) * Complex.I) :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (upperHalfPlane_im_gt_mem (Y := Y))
    have hfγ_zero : f_γ = 0 := funext fun τ ↦ by
      have h1 := h_an_uhp.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_halfSpace_im_gt 0).isPreconnected
        (lt_trans hY_pos (upperHalfPlane_im_gt_mem (Y := Y)) :
          ((Y + 1 : ℝ) * Complex.I) ∈ {w : ℂ | 0 < w.im})
        (Filter.Eventually.frequently (nhdsWithin_le_nhds (Filter.eventually_of_mem hΩ_nhds
          fun z hz ↦ by
            have hzim : 0 < z.im := lt_trans hY_pos hz
            rw [Function.comp_apply, ofComplex_apply_of_im_pos hzim]
            have hcusp0 := hU_imp (Function.Periodic.qParam (h : ℝ) (⟨z, hzim⟩ : ℍ))
              (hr_sub (mem_ball_zero_iff.mpr (hY_bound z hz)))
              (Set.mem_compl_singleton_iff.mpr (Function.Periodic.qParam_ne_zero _))
            rwa [eq_cuspFunction (⟨z, hzim⟩ : ℍ) hh_pos.ne' hf_per] at hcusp0))) τ.im_pos
      simpa [ofComplex_apply] using h1
    exact funext fun τ ↦ by
      have h0 : f_γ (γ⁻¹ • τ) = 0 := congrFun hfγ_zero (γ⁻¹ • τ)
      dsimp only [f_γ] at h0
      rw [← mul_smul, mul_inv_cancel, one_smul] at h0
      exact h0
  push Not at hex_top
  let 𝒩 := normProdGamma0 N F
  have h𝒩_ordTop : (laurentQExpansion 1 𝒩).orderTop =
      ((∑ s ∈ gamma0Cusps N, cuspOrderGamma0 N F s.1 s.2 : ℤ) : WithTop ℤ) := by
    rw [orderTop_laurentQExpansion_normProdGamma0 N hholo hmod]
    have hsum_attach : (∑ s ∈ (gamma0Cusps N).attach,
          (laurentQExpansion (gamma0CuspWidth N s.1.1 s.1.2 : ℝ)
            (fun τ : ℍ ↦ F (sl2zOfCusp s.1.1 s.1.2
              (gcd_eq_one_of_mem_gamma0Cusps s.2) • τ))).orderTop) =
        ∑ s ∈ (gamma0Cusps N).attach, ((cuspOrderGamma0 N F s.1.1 s.1.2 : ℤ) : WithTop ℤ) :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [cuspOrderGamma0_def N F (gcd_eq_one_of_mem_gamma0Cusps s.2),
          WithTop.coe_untop₀_of_ne_top (hex_top s hs)]
    rw [hsum_attach, ← WithTop.coe_sum,
      Finset.sum_attach (gamma0Cusps N) fun s ↦ cuspOrderGamma0 N F s.1 s.2]
  have h𝒩_ord_pos : (0 : WithTop ℤ) < (laurentQExpansion 1 𝒩).orderTop := by
    rw [h𝒩_ordTop]
    exact WithTop.coe_lt_coe.mpr hsum_pos
  have h𝒩_SL : ∀ g ∈ 𝒮ℒ, (𝒩 ∣[(0 : ℤ)] g) = 𝒩 := by
    rintro _ ⟨α, rfl⟩
    ext τ
    change (𝒩 ∣[(0 : ℤ)] α) τ = 𝒩 τ
    rw [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one]
    exact normProdGamma0_smul_SL2Z N hmod.1 α τ
  have h𝒩_per : Periodic (𝒩 ∘ ofComplex) (1 : ℝ) :=
    UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
      have h1 : ((1 : ℝ) +ᵥ τ) = ModularGroup.T • τ := by simpa using vadd_int_eq_T_zpow 1 τ
      rw [h1]
      exact normProdGamma0_smul_SL2Z N hmod.1 ModularGroup.T τ
  have h𝒩_mer := meromorphicAt_cuspFunction_normProdGamma0 N hholo hmod
  have h𝒩_cusp_an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 𝒩) 0 := by
    have han := h𝒩_mer.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp (by
      rw [← orderTop_laurentQExpansion h𝒩_mer]; exact h𝒩_ord_pos.le)
    exact han.congr
      (cuspFunction_eventuallyEq_nhds_of_continuousAt h𝒩_mer.eq_nhdsNE_toMeromorphicNFAt
        han.continuousAt).symm
  have h𝒩_bdd : IsBoundedAtImInfty 𝒩 := by
    have ht := h𝒩_cusp_an.continuousAt.tendsto.comp (qParam_tendsto_atImInfty zero_lt_one)
    exact (ht.congr fun τ ↦
      eq_cuspFunction τ one_ne_zero h𝒩_per).norm.isBoundedUnder_le.isBigO_one ℝ
  let f_norm : ModularForm 𝒮ℒ 0 :=
    { toFun := 𝒩, slash_action_eq' := h𝒩_SL, holo' := mdifferentiable_normProdGamma0 N hholo
      bdd_at_cusps' := fun {c} hc ↦ by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        have hslash : (𝒩 ∣[(0 : ℤ)] γ) = 𝒩 := h𝒩_SL _ ⟨γ, rfl⟩
        rw [hslash]
        exact h𝒩_bdd }
  have hf_norm_qord : (0 : ℕ∞) < (qExpansion 1 f_norm).order := by
    have hq_eq : (laurentQExpansion 1 𝒩) = (qExpansion 1 f_norm : LaurentSeries ℂ) :=
      laurentQExpansion_of_analyticAt h𝒩_cusp_an
    have hord_cast : ((qExpansion 1 f_norm).order.map (↑· : ℕ → ℤ)) =
        (laurentQExpansion 1 𝒩).orderTop := by rw [hq_eq, PowerSeries.orderTop_coe]
    cases hqo : (qExpansion 1 f_norm).order with
    | top => simp
    | coe m =>
      rw [hqo, ENat.map_natCast] at hord_cast
      rw [← hord_cast] at h𝒩_ord_pos
      exact Nat.cast_pos.mpr (Int.ofNat_lt.mp (WithTop.coe_lt_coe.mp (by simpa using h𝒩_ord_pos)))
  have h𝒩_zero : 𝒩 = 0 := congrArg DFunLike.coe
    (ModularForm.sturm_bound_levelOne_nat (k := 0) (by simpa using hf_norm_qord))
  let Q := Quotient (MulAction.orbitRel (CongruenceSubgroup.Gamma0 N) SL(2, ℤ))
  let _ : Fintype Q := Fintype.ofEquiv _ (doubleCosetEquivGamma0 N)
  by_contra hF_ne
  exact finset_prod_ne_zero_of_mdiff (Finset.univ : Finset Q)
    (f := fun x : Q ↦ fun τ : ℍ ↦ F (x.out • τ)) (fun x _ ↦ hholo.comp (mdiff_smul_sl2z x.out))
    (fun x _ hx ↦ hF_ne (funext fun τ ↦ by simpa [smul_smul] using congrFun hx (x.out⁻¹ • τ)))
    (funext fun τ ↦ by simpa [𝒩, normProdGamma0, Finset.prod_apply] using congrFun h𝒩_zero τ)

end ModularForm

end
