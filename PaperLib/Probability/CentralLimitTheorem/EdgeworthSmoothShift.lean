module

public import PaperLib.Probability.CentralLimitTheorem.BivariateCramer
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth Plateau Cutoffs and Oscillatory Nonlinear-Shift Bounds for Studentized Sums

Smooth plateau cutoffs (`ProbabilityTheory.smoothPlateau`), truncated quadratic and cubically
dominating cutoffs (`ProbabilityTheory.quadSmoothCutoff`, `ProbabilityTheory.cubicDomSmoothCutoff`),
explicit `fourierWeight` bounds, and low/high-frequency bounds for `studentizedSmoothShift`.

## Main declarations

* `ProbabilityTheory.smoothPlateau`, `ProbabilityTheory.contDiff_smoothPlateau`,
  `ProbabilityTheory.smoothPlateau_of_abs_le_two`,
  `ProbabilityTheory.smoothPlateau_of_three_le_abs`, `ProbabilityTheory.smoothPlateau_mem_Icc`.
* `ProbabilityTheory.quadSmoothCutoff`, `ProbabilityTheory.contDiff_quadSmoothCutoff`,
  `ProbabilityTheory.abs_quadSmoothCutoff_sub_sq_le`,
  `ProbabilityTheory.cubicDomSmoothCutoff`, `ProbabilityTheory.contDiff_cubicDomSmoothCutoff`,
  `ProbabilityTheory.sq_cubicDomSmoothCutoff_le`.
* `ProbabilityTheory.exists_fourierWeight_bound_quadSmoothCutoff`,
  `ProbabilityTheory.exists_fourierWeight_bound_cubicDomSmoothCutoff`.
* `ProbabilityTheory.studentizedSmoothShift`, `ProbabilityTheory.measurable_studentizedSmoothShift`,
  `ProbabilityTheory.le_studentizedSmoothShift_of_abs_le`,
  `ProbabilityTheory.studentizedSmoothShift_le_of_abs_le`.
* `ProbabilityTheory.integral_Ioc_lowFreq_studentizedSmoothShift_sub_le`,
  `ProbabilityTheory.exists_highFreq_studentizedSmoothShift_bound`.
-/

@[expose] public section
open Filter MeasureTheory Real Set
open Complex (I)
open scoped ContDiff ENNReal FourierTransform NNReal Topology
namespace ProbabilityTheory

/-! ### 1. Smooth Plateau and Truncated Moment Cutoffs -/

/-- Smooth symmetric plateau equal to `1` on `[-2, 2]` and supported in `[-3, 3]`. -/
noncomputable def smoothPlateau (u : ℝ) : ℝ :=
  Real.smoothTransition (3 + u) * Real.smoothTransition (3 - u)

/-- Definitional unfolding of `ProbabilityTheory.smoothPlateau`. -/
theorem smoothPlateau_def : smoothPlateau = fun u : ℝ ↦
    Real.smoothTransition (3 + u) * Real.smoothTransition (3 - u) := rfl

/-- Evaluation of `ProbabilityTheory.smoothPlateau`. -/
@[simp, grind =] theorem smoothPlateau_apply (u : ℝ) :
    smoothPlateau u = Real.smoothTransition (3 + u) * Real.smoothTransition (3 - u) := rfl

/-- `ProbabilityTheory.smoothPlateau` is smooth of arbitrary order. -/
theorem contDiff_smoothPlateau {k : ℕ∞} : ContDiff ℝ k smoothPlateau :=
  (smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

/-- `smoothPlateau u = 1` whenever `|u| ≤ 2`. -/
theorem smoothPlateau_of_abs_le_two {u : ℝ} (hu : |u| ≤ 2) : smoothPlateau u = 1 := by
  have ⟨_, _⟩ := abs_le.mp hu; simp [smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 + u),
    smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 - u)]

/-- `smoothPlateau u = 0` whenever `3 ≤ |u|`. -/
theorem smoothPlateau_of_three_le_abs {u : ℝ} (hu : 3 ≤ |u|) : smoothPlateau u = 0 := by
  rcases le_abs.mp hu with h | h
  · simp [smoothTransition.zero_of_nonpos (by linarith : 3 - u ≤ 0)]
  · simp [smoothTransition.zero_of_nonpos (by linarith : 3 + u ≤ 0)]

/-- `smoothPlateau u ∈ [0, 1]` for every `u : ℝ`. -/
theorem smoothPlateau_mem_Icc (u : ℝ) : smoothPlateau u ∈ Set.Icc 0 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _), by
    simpa using mul_le_mul (smoothTransition.le_one _) (smoothTransition.le_one _)
      (smoothTransition.nonneg _) zero_le_one⟩

/-- Smoothly truncated quadratic cutoff `v ^ 2 * smoothPlateau (v / M)`. -/
noncomputable def quadSmoothCutoff (M v : ℝ) : ℝ := v ^ 2 * smoothPlateau (v / M)

/-- Definitional unfolding of `ProbabilityTheory.quadSmoothCutoff`. -/
theorem quadSmoothCutoff_def (M : ℝ) :
    quadSmoothCutoff M = fun v : ℝ ↦ v ^ 2 * smoothPlateau (v / M) := rfl

/-- Evaluation of `ProbabilityTheory.quadSmoothCutoff`. -/
@[simp, grind =] theorem quadSmoothCutoff_apply (M v : ℝ) :
    quadSmoothCutoff M v = v ^ 2 * smoothPlateau (v / M) := rfl

/-- `quadSmoothCutoff M` is smooth of arbitrary order whenever `M ≠ 0`. -/
theorem contDiff_quadSmoothCutoff {M : ℝ} (hM : M ≠ 0) {k : ℕ∞} :
    ContDiff ℝ k (quadSmoothCutoff M) :=
  (contDiff_id.pow 2).mul (contDiff_smoothPlateau.comp (contDiff_id.div contDiff_const fun _ ↦ hM))

/-- For `0 < M` and `|v| ≤ 2 * M`, `quadSmoothCutoff M v = v ^ 2`. -/
theorem quadSmoothCutoff_of_abs_le {M v : ℝ} (hM : 0 < M) (hv : |v| ≤ 2 * M) :
    quadSmoothCutoff M v = v ^ 2 := by
  rw [quadSmoothCutoff_apply, smoothPlateau_of_abs_le_two
    (by rwa [abs_div, abs_of_pos hM, div_le_iff₀ hM]), mul_one]

/-- For `0 < M` and `3 * M ≤ |v|`, `quadSmoothCutoff M v = 0`. -/
theorem quadSmoothCutoff_of_three_mul_le_abs {M v : ℝ} (hM : 0 < M) (hv : 3 * M ≤ |v|) :
    quadSmoothCutoff M v = 0 := by
  rw [quadSmoothCutoff_apply, smoothPlateau_of_three_le_abs
    (by rwa [abs_div, abs_of_pos hM, le_div_iff₀ hM]), mul_zero]

/-- `quadSmoothCutoff M v` is always non-negative. -/
theorem quadSmoothCutoff_nonneg (M v : ℝ) : 0 ≤ quadSmoothCutoff M v :=
  mul_nonneg (sq_nonneg v) (smoothPlateau_mem_Icc (v / M)).1

/-- `quadSmoothCutoff M v ≤ v ^ 2` for all `M, v : ℝ`. -/
theorem quadSmoothCutoff_le_sq (M v : ℝ) : quadSmoothCutoff M v ≤ v ^ 2 := by
  simpa using mul_le_mul_of_nonneg_left (smoothPlateau_mem_Icc (v / M)).2 (sq_nonneg v)

/-- Truncation error bound `|quadSmoothCutoff M v - v ^ 2| ≤ v ^ 4 / (4 * M ^ 2)` for `0 < M`. -/
theorem abs_quadSmoothCutoff_sub_sq_le {M v : ℝ} (hM : 0 < M) :
    |quadSmoothCutoff M v - v ^ 2| ≤ v ^ 4 / (4 * M ^ 2) := by
  rcases le_or_gt |v| (2 * M) with h | h
  · rw [quadSmoothCutoff_of_abs_le hM h, sub_self, abs_zero]; positivity
  · have hsq := sq_abs v ▸ (sq_le_sq₀ (by positivity) (abs_nonneg v)).mpr h.le
    rw [abs_of_nonpos (sub_nonpos.mpr (quadSmoothCutoff_le_sq M v)), neg_sub,
      le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg v, quadSmoothCutoff_nonneg M v]

/-- Smoothly truncated cubically dominating cutoff `(√(v ^ 2 + 1)) ^ 3 * smoothPlateau (v / M)`. -/
noncomputable def cubicDomSmoothCutoff (M v : ℝ) : ℝ :=
  (Real.sqrt (v ^ 2 + 1)) ^ 3 * smoothPlateau (v / M)

/-- Definitional unfolding of `ProbabilityTheory.cubicDomSmoothCutoff`. -/
theorem cubicDomSmoothCutoff_def (M : ℝ) : cubicDomSmoothCutoff M = fun v : ℝ ↦
    (Real.sqrt (v ^ 2 + 1)) ^ 3 * smoothPlateau (v / M) := rfl

/-- Evaluation of `ProbabilityTheory.cubicDomSmoothCutoff`. -/
@[simp, grind =] theorem cubicDomSmoothCutoff_apply (M v : ℝ) :
    cubicDomSmoothCutoff M v = (Real.sqrt (v ^ 2 + 1)) ^ 3 * smoothPlateau (v / M) := rfl

/-- `cubicDomSmoothCutoff M` is smooth of arbitrary order whenever `M ≠ 0`. -/
theorem contDiff_cubicDomSmoothCutoff {M : ℝ} (hM : M ≠ 0) {k : ℕ∞} :
    ContDiff ℝ k (cubicDomSmoothCutoff M) :=
  ((ContDiff.sqrt ((contDiff_id.pow 2).add contDiff_const) fun _ ↦ by positivity).pow 3).mul
    (contDiff_smoothPlateau.comp (contDiff_id.div contDiff_const fun _ ↦ hM))

/-- On `|v| ≤ M` (`0 < M`), `cubicDomSmoothCutoff M v` dominates `|v| ^ 3`. -/
theorem abs_pow_three_le_cubicDomSmoothCutoff {M v : ℝ} (hM : 0 < M) (hv : |v| ≤ M) :
    |v| ^ 3 ≤ cubicDomSmoothCutoff M v := by
  rw [cubicDomSmoothCutoff_apply, smoothPlateau_of_abs_le_two
    (by rw [abs_div, abs_of_pos hM, div_le_iff₀ hM]; linarith), mul_one]
  exact pow_le_pow_left₀ (abs_nonneg v) (sqrt_sq_eq_abs v ▸ sqrt_le_sqrt (by linarith)) 3

/-- For `0 < M` and `3 * M ≤ |v|`, `cubicDomSmoothCutoff M v = 0`. -/
theorem cubicDomSmoothCutoff_of_three_mul_le_abs {M v : ℝ} (hM : 0 < M) (hv : 3 * M ≤ |v|) :
    cubicDomSmoothCutoff M v = 0 := by
  rw [cubicDomSmoothCutoff_apply, smoothPlateau_of_three_le_abs
    (by rwa [abs_div, abs_of_pos hM, le_div_iff₀ hM]), mul_zero]

/-- `cubicDomSmoothCutoff M v` is always non-negative. -/
theorem cubicDomSmoothCutoff_nonneg (M v : ℝ) : 0 ≤ cubicDomSmoothCutoff M v :=
  mul_nonneg (pow_nonneg (sqrt_nonneg _) 3) (smoothPlateau_mem_Icc (v / M)).1

/-- Global quartic upper bound `cubicDomSmoothCutoff M v ≤ 2 * (v ^ 4 + 1)`. -/
theorem cubicDomSmoothCutoff_le (M v : ℝ) : cubicDomSmoothCutoff M v ≤ 2 * (v ^ 4 + 1) := by
  refine (mul_le_of_le_one_right (by positivity) (smoothPlateau_mem_Icc (v / M)).2).trans
    (le_of_sq_le_sq ?_ (by positivity))
  rw [← pow_mul, mul_comm, pow_mul, sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (2 * v ^ 4 - v ^ 2 / 4), sq_nonneg (v ^ 2 - 1 / 2), sq_nonneg v]

/-- Weighted bound `cubicDomSmoothCutoff M v ^ 2 ≤ 20 * M ^ 2 * (v ^ 4 + 1)` (`1 ≤ M`). -/
theorem sq_cubicDomSmoothCutoff_le {M : ℝ} (hM : 1 ≤ M) (v : ℝ) :
    cubicDomSmoothCutoff M v ^ 2 ≤ 20 * M ^ 2 * (v ^ 4 + 1) := by
  rcases le_or_gt (3 * M) |v| with hge | hlt
  · rw [cubicDomSmoothCutoff_of_three_mul_le_abs (zero_lt_one.trans_le hM) hge,
      zero_pow two_ne_zero]; positivity
  · have h1 := sq_abs v ▸ (sq_le_sq₀ (abs_nonneg v) (by positivity)).mpr hlt.le
    have hsq1 : cubicDomSmoothCutoff M v ^ 2 ≤ (v ^ 2 + 1) ^ 3 :=
      (pow_le_pow_left₀ (cubicDomSmoothCutoff_nonneg M v) (mul_le_of_le_one_right (by positivity)
        (smoothPlateau_mem_Icc (v / M)).2) 2).trans_eq
        (by rw [← pow_mul, mul_comm, pow_mul, sq_sqrt (by positivity)])
    have hM2 := one_le_pow₀ hM (n := 2); nlinarith [sq_nonneg (v ^ 2 - 1), sq_nonneg v]

/-! ### 2. Fourier Inversion and $L^1$ Spectral Weight Bounds -/

private lemma norm_cexp_I (a : ℝ) : ‖Complex.exp (I * (a : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_I_mul (a b : ℝ) : ‖Complex.exp (I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [mul_assoc, ← Complex.ofReal_mul, norm_cexp_I]

private lemma hasDerivAt_deriv_cd2 {g : ℝ → ℝ} (hg : ContDiff ℝ (2 : ℕ) g) (x : ℝ) :
    HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((by rw [← iteratedDeriv_one]; exact hg.differentiable_iteratedDeriv' 1 :
    Differentiable ℝ (deriv g)) x).hasDerivAt

private lemma exists_fourierWeight_cutoff_bound (q : ℝ → ℝ) (hq : ContDiff ℝ (2 : ℕ) q) {k : ℕ}
    (hk : 1 ≤ k) {a₀ a₁ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hb : ∀ M ≥ 1, ∀ v ∈ Icc (-(3 * M)) (3 * M), |q v| ≤ a₀ * M ^ (k + 1) ∧
      |deriv q v| ≤ a₁ * M ^ k ∧ |iteratedDeriv 2 q v| ≤ a₂ * M ^ (2 * k)) :
    ∃ K > 0, ∀ M c : ℝ, 1 ≤ M →
      let g : ℝ → ℂ := fun v ↦
        Complex.exp (I * (c : ℂ) * ((q v * smoothPlateau (v / M) : ℝ) : ℂ)) - 1
      ContDiff ℝ (2 : ℕ) g ∧ HasCompactSupport g ∧ Integrable (fourierWeight g) ∧
        (∀ v : ℝ, g v = ∫ u : ℝ, fourierWeight g u * Complex.exp (I * (u : ℂ) * (v : ℂ))) ∧
        ∫ u : ℝ, ‖fourierWeight g u‖ ≤ K * (1 + |c| ^ 2) * M ^ (2 * k + 1) := by
  have hsp2 : ContDiff ℝ (2 : ℕ) smoothPlateau := contDiff_smoothPlateau
  have hL (j : ℕ) (hj : j ≤ 2) : ∃ L > 0, ∀ u, |iteratedDeriv j smoothPlateau u| ≤ L := by
    have h0 : EqOn smoothPlateau 0 (Icc (-3 : ℝ) 3)ᶜ := fun _ hu ↦ smoothPlateau_of_three_le_abs
      (le_abs.mpr <| (not_and_or.mp hu).elim (fun h ↦ Or.inr (by linarith))
        fun h ↦ Or.inl (by linarith))
    obtain ⟨m, _, hm⟩ := (isCompact_Icc : IsCompact (Icc (-3 : ℝ) 3)).exists_isMaxOn
      ⟨0, by norm_num⟩ (hsp2.continuous_iteratedDeriv j (by exact_mod_cast hj)).abs.continuousOn
    refine ⟨|iteratedDeriv j smoothPlateau m| + 1, by positivity, fun u ↦ ?_⟩
    by_cases hu : u ∈ Icc (-3 : ℝ) 3
    · exact (hm hu).trans (by linarith)
    · have hid := h0.iteratedDeriv_of_isOpen isClosed_Icc.isOpen_compl j
      rw [show iteratedDeriv j smoothPlateau u = 0 by simpa using hid hu, abs_zero]; positivity
  obtain ⟨L₁, hL₁0, hL₁⟩ := hL 1 (by norm_num); obtain ⟨L₂, hL₂0, hL₂⟩ := hL 2 le_rfl
  simp only [iteratedDeriv_one] at hL₁
  let b₁ := a₁ + a₀ * L₁; let b₂ := a₂ + 2 * a₁ * L₁ + a₀ * L₂
  refine ⟨6 * Real.pi * a₀ + 3 / (2 * Real.pi) * (b₁ ^ 2 + b₂) + 1, by positivity, fun M c hM ↦ ?_⟩
  have hMp : 0 < M := zero_lt_one.trans_le hM
  let f (v : ℝ) := q v * smoothPlateau (v / M)
  let g (v : ℝ) : ℂ := Complex.exp (I * (c : ℂ) * (f v : ℂ)) - 1
  have hf_cd : ContDiff ℝ (2 : ℕ) f := hq.mul (hsp2.comp (contDiff_id.div_const M))
  have hg_cd : ContDiff ℝ (2 : ℕ) g := ((Complex.contDiff_exp.comp
    (contDiff_const.mul Complex.ofRealCLM.contDiff)).sub contDiff_const).comp hf_cd
  have hg_supp (v : ℝ) (hv : 3 * M ≤ |v|) : g v = 0 := by
    dsimp only [g, f]
    rw [smoothPlateau_of_three_le_abs (u := v / M)
      (by rwa [abs_div, abs_of_pos hMp, le_div_iff₀ hMp])]
    simp
  have hg_csupp : HasCompactSupport g := HasCompactSupport.intro
    (isCompact_Icc (a := -(3 * M)) (b := 3 * M)) fun v hv ↦ hg_supp v (le_abs.mpr <|
      (not_and_or.mp hv).elim (fun h ↦ Or.inr (by linarith)) fun h ↦ Or.inl (by linarith))
  have hfourier := eq_integral_fourierWeight_cexp hg_cd hg_csupp
  have hd_p (x : ℝ) : HasDerivAt (fun y ↦ smoothPlateau (y / M))
      (deriv smoothPlateau (x / M) * M⁻¹) x := by
    simpa [Function.comp_def, div_eq_mul_inv] using ((hsp2.differentiable (by norm_num)
      (x / M)).hasDerivAt).comp x ((hasDerivAt_id x).div_const M)
  have hd1_f : deriv f = fun x ↦
      deriv q x * smoothPlateau (x / M) + q x * (deriv smoothPlateau (x / M) * M⁻¹) :=
    funext fun x ↦ (((hq.differentiable (by norm_num) x).hasDerivAt).fun_mul (hd_p x)).deriv
  have hd2_f (v : ℝ) : iteratedDeriv 2 f v = iteratedDeriv 2 q v * smoothPlateau (v / M) +
      2 * deriv q v * (deriv smoothPlateau (v / M) * M⁻¹) +
      q v * (iteratedDeriv 2 smoothPlateau (v / M) * M⁻¹ ^ 2) := by
    have hdd : HasDerivAt (fun y ↦ deriv smoothPlateau (y / M))
        (iteratedDeriv 2 smoothPlateau (v / M) * M⁻¹) v := by
      simpa [Function.comp_def, div_eq_mul_inv] using
        (hasDerivAt_deriv_cd2 hsp2 (v / M)).comp v ((hasDerivAt_id v).div_const M)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_f, (((hasDerivAt_deriv_cd2 hq v).fun_mul
      (hd_p v)).fun_add (((hq.differentiable (by norm_num) v).hasDerivAt).fun_mul
      (hdd.mul_const M⁻¹))).deriv]; ring
  have hd_exp (x : ℝ) : HasDerivAt (fun y ↦ Complex.exp (I * (c : ℂ) * (f y : ℂ)))
      (Complex.exp (I * (c : ℂ) * (f x : ℂ)) * (I * (c : ℂ) * ((deriv f x : ℝ) : ℂ))) x :=
    (((hf_cd.differentiable (by norm_num) x).hasDerivAt.ofReal_comp).const_mul
      (I * (c : ℂ))).cexp.congr_deriv (by ring)
  have hinv : M⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr hM)
  have hMk : M ^ k ≤ M ^ (2 * k) := pow_le_pow_right₀ hM (by omega)
  have hb_f (v : ℝ) (hv : v ∈ Icc (-(3 * M)) (3 * M)) : |f v| ≤ a₀ * M ^ (k + 1) ∧
      |deriv f v| ≤ b₁ * M ^ k ∧ |iteratedDeriv 2 f v| ≤ b₂ * M ^ (2 * k) := by
    have ⟨hp0, hp1⟩ := smoothPlateau_mem_Icc (v / M); obtain ⟨hq0, hq1, hq2⟩ := hb M hM v hv
    have hqm : |q v| * M⁻¹ ≤ a₀ * M ^ k := (mul_le_mul_of_nonneg_right hq0 (by positivity)).trans_eq
      (by rw [pow_succ]; field_simp [hMp.ne'])
    have hl1 := hL₁ (v / M); have hl2 := hL₂ (v / M); refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul, abs_of_nonneg hp0]; exact (mul_le_of_le_one_right (abs_nonneg _) hp1).trans hq0
    · rw [hd1_f]; refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, abs_of_nonneg hp0, abs_inv, abs_of_pos hMp]
      have t0 := (mul_le_of_le_one_right (abs_nonneg (deriv q v)) hp1).trans hq1
      have t1 : |q v| * (|deriv smoothPlateau (v / M)| * M⁻¹) ≤ a₀ * L₁ * M ^ k := by
        rw [mul_comm |deriv smoothPlateau (v / M)|, ← mul_assoc]
        exact (mul_le_mul hqm hl1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      dsimp only [b₁]; linarith
    · rw [hd2_f]; refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
      simp only [abs_mul, abs_of_nonneg hp0, abs_pow, abs_inv, abs_of_pos hMp,
        abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have t0 := (mul_le_of_le_one_right (abs_nonneg (iteratedDeriv 2 q v)) hp1).trans hq2
      have hl1m : |deriv smoothPlateau (v / M)| * M⁻¹ ≤ L₁ :=
        (mul_le_mul_of_nonneg_right hl1 (inv_nonneg.mpr hMp.le)).trans
          (mul_le_of_le_one_right hL₁0.le hinv)
      have t1 : 2 * |deriv q v| * (|deriv smoothPlateau (v / M)| * M⁻¹) ≤
          2 * a₁ * L₁ * M ^ (2 * k) := by
        have h := mul_le_mul_of_nonneg_left (mul_le_mul (hq1.trans
          (mul_le_mul_of_nonneg_left hMk ha₁)) hl1m (by positivity) (by positivity)) zero_le_two
        linarith
      have hqm2 : |q v| * M⁻¹ ^ 2 ≤ a₀ * M ^ (2 * k) := by
        rw [sq, ← mul_assoc]
        exact ((mul_le_mul hqm hinv (by positivity) (by positivity)).trans_eq (mul_one _)).trans
          (mul_le_mul_of_nonneg_left hMk ha₀)
      have t2 : |q v| * (|iteratedDeriv 2 smoothPlateau (v / M)| * M⁻¹ ^ 2) ≤
          a₀ * L₂ * M ^ (2 * k) := by
        rw [mul_comm |iteratedDeriv 2 smoothPlateau (v / M)|, ← mul_assoc]
        exact (mul_le_mul hqm2 hl2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      dsimp only [b₂]; linarith
  have hfw := integral_norm_fourierWeight_le_of_support_Icc hg_cd (by positivity : 0 < 3 * M)
    (M₀ := |c| * (a₀ * M ^ (k + 1))) (M₂ := |c| ^ 2 * (b₁ * M ^ k) ^ 2 + |c| * (b₂ * M ^ (2 * k)))
    (by positivity) (by positivity) hg_supp (fun v hv ↦ by
      rw [show g v = Complex.exp (I * ((c * f v : ℝ) : ℂ)) - 1 by
        dsimp only [g]; congr 2; push_cast; ring]
      exact (norm_exp_I_mul_ofReal_sub_one_le (x := c * f v)).trans (by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hb_f v hv).1 (abs_nonneg c)))
    (fun v hv ↦ by
      have hd1_g : deriv g = fun x ↦ Complex.exp (I * (c : ℂ) * (f x : ℂ)) *
          (I * (c : ℂ) * ((deriv f x : ℝ) : ℂ)) := funext fun x ↦ ((hd_exp x).sub_const 1).deriv
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_g, ((hd_exp v).fun_mul
        (((hasDerivAt_deriv_cd2 hf_cd v).ofReal_comp).const_mul (I * (c : ℂ)))).deriv]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> simp only [norm_mul, norm_cexp_I_mul,
        Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
      · have := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ b₁ * M ^ k)).mpr (hb_f v hv).2.1
        nlinarith [sq_nonneg c]
      · exact mul_le_mul_of_nonneg_left (hb_f v hv).2.2 (abs_nonneg c))
  refine ⟨hg_cd, hg_csupp, hfourier.1, hfourier.2.2, hfw.trans ?_⟩
  have hc1 : |c| ≤ 1 + |c| ^ 2 := by nlinarith [sq_nonneg (|c| - 1)]
  have hMk2 : M ^ (k + 2) ≤ M ^ (2 * k + 1) := pow_le_pow_right₀ hM (by omega)
  have ht1 : 2 * Real.pi * (3 * M) * (|c| * (a₀ * M ^ (k + 1))) ≤
      6 * Real.pi * a₀ * (1 + |c| ^ 2) * M ^ (2 * k + 1) :=
    (by rw [pow_succ _ (k + 1)]; ring : _ = 6 * Real.pi * a₀ * |c| * M ^ (k + 2)).trans_le
      (by gcongr)
  have hbt : |c| ^ 2 * b₁ ^ 2 + |c| * b₂ ≤ (b₁ ^ 2 + b₂) * (1 + |c| ^ 2) := by
    nlinarith [sq_nonneg b₁, show 0 ≤ b₂ by dsimp only [b₂]; positivity, hc1]
  have ht2 : 3 * M / (2 * Real.pi) * (|c| ^ 2 * (b₁ * M ^ k) ^ 2 + |c| * (b₂ * M ^ (2 * k))) ≤
      3 / (2 * Real.pi) * (b₁ ^ 2 + b₂) * (1 + |c| ^ 2) * M ^ (2 * k + 1) :=
    (by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_succ _ (2 * k)]; ring :
      _ = (3 / (2 * Real.pi) * M ^ (2 * k + 1)) * (|c| ^ 2 * b₁ ^ 2 + |c| * b₂)).trans_le
      ((mul_le_mul_of_nonneg_left hbt (by positivity)).trans_eq (by ring))
  nlinarith [show 0 ≤ (1 + |c| ^ 2) * M ^ (2 * k + 1) by positivity]

/-- Existence of a uniform polynomial Fourier weight $L^1$ bound
`K₀ * (1 + |α| ^ 2) * M ^ 3` for `v ↦ exp (i α quadSmoothCutoff M v) - 1` (`M ≥ 1`). -/
theorem exists_fourierWeight_bound_quadSmoothCutoff :
    ∃ K₀ > 0, ∀ (M α : ℝ), 1 ≤ M →
      let g₀ : ℝ → ℂ := fun v ↦
        Complex.exp (Complex.I * (α : ℂ) * (quadSmoothCutoff M v : ℂ)) - 1
      ContDiff ℝ (2 : ℕ) g₀ ∧ HasCompactSupport g₀ ∧ Integrable (fourierWeight g₀) ∧
        (∀ v : ℝ, g₀ v =
          ∫ u : ℝ, fourierWeight g₀ u * Complex.exp (Complex.I * (u : ℂ) * (v : ℂ))) ∧
        ∫ u : ℝ, ‖fourierWeight g₀ u‖ ≤ K₀ * (1 + |α| ^ 2) * M ^ 3 := by
  have hd1 : deriv (fun v : ℝ ↦ v ^ 2) = fun v : ℝ ↦ 2 * v := funext fun _ ↦ by simp
  have hd2 (v : ℝ) : iteratedDeriv 2 (fun v : ℝ ↦ v ^ 2) v = 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]; simp
  exact exists_fourierWeight_cutoff_bound (fun v : ℝ ↦ v ^ 2) (contDiff_id.pow 2) (k := 1) le_rfl
    (a₀ := 9) (a₁ := 6) (a₂ := 2) (by norm_num) (by norm_num) (by norm_num) fun M hM v hv ↦ by
      have hsq := sq_abs v ▸ (sq_le_sq₀ (abs_nonneg v) (by positivity)).mpr (abs_le.mpr hv)
      have hM2 := one_le_pow₀ hM (n := 2)
      exact ⟨by rw [abs_pow, sq_abs, show (9 : ℝ) * M ^ 2 = (3 * M) ^ 2 by ring]; exact hsq,
        by rw [hd1, abs_mul, abs_of_pos two_pos, pow_one]; linarith [abs_le.mpr hv],
        by rw [hd2, abs_of_pos two_pos]; simp only [mul_one]; linarith⟩

/-- Existence of a uniform polynomial Fourier weight $L^1$ bound
`K₁ * (1 + |β| ^ 2) * M ^ 7` for `v ↦ exp (i β cubicDomSmoothCutoff M v) - 1` (`M ≥ 1`). -/
theorem exists_fourierWeight_bound_cubicDomSmoothCutoff :
    ∃ K₁ > 0, ∀ (M β : ℝ), 1 ≤ M →
      let g₁ : ℝ → ℂ := fun v ↦
        Complex.exp (Complex.I * (β : ℂ) * (cubicDomSmoothCutoff M v : ℂ)) - 1
      ContDiff ℝ (2 : ℕ) g₁ ∧ HasCompactSupport g₁ ∧ Integrable (fourierWeight g₁) ∧
        (∀ v : ℝ, g₁ v =
          ∫ u : ℝ, fourierWeight g₁ u * Complex.exp (Complex.I * (u : ℂ) * (v : ℂ))) ∧
        ∫ u : ℝ, ‖fourierWeight g₁ u‖ ≤ K₁ * (1 + |β| ^ 2) * M ^ 7 := by
  have hsqrt (v : ℝ) : HasDerivAt (fun x : ℝ ↦ sqrt (x ^ 2 + 1)) (v / sqrt (v ^ 2 + 1)) v :=
    (((hasDerivAt_pow 2 v).add_const 1).sqrt (by positivity)).congr_deriv (by
      have := (sqrt_pos.mpr (by positivity : 0 < v ^ 2 + 1)).ne'; field_simp; ring)
  have hd1 : deriv (fun v : ℝ ↦ (sqrt (v ^ 2 + 1)) ^ 3) = fun v : ℝ ↦ 3 * v * sqrt (v ^ 2 + 1) :=
    funext fun v ↦ (((hsqrt v).pow 3).congr_deriv (by
      have := (sqrt_pos.mpr (by positivity : 0 < v ^ 2 + 1)).ne'
      have hsq := sq_sqrt (by positivity : 0 ≤ v ^ 2 + 1); field_simp; ring)).deriv
  have hd2 (v : ℝ) : iteratedDeriv 2 (fun v : ℝ ↦ (sqrt (v ^ 2 + 1)) ^ 3) v =
      3 * sqrt (v ^ 2 + 1) + 3 * v * (v / sqrt (v ^ 2 + 1)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact ((((hasDerivAt_id v).const_mul 3).fun_mul (hsqrt v)).congr_deriv (by dsimp; ring)).deriv
  exact exists_fourierWeight_cutoff_bound (fun v : ℝ ↦ (sqrt (v ^ 2 + 1)) ^ 3)
    ((ContDiff.sqrt ((contDiff_id.pow 2).add contDiff_const) fun _ ↦ by positivity).pow 3)
    (k := 3) (by decide) (a₀ := 64) (a₁ := 36) (a₂ := 39) (by norm_num) (by norm_num)
    (by norm_num) fun M hM v hv ↦ by
      have hva := abs_le.mpr hv
      have hs_lo : 1 ≤ sqrt (v ^ 2 + 1) := le_sqrt_of_sq_le (by linarith [sq_nonneg v])
      have hs_hi : sqrt (v ^ 2 + 1) ≤ 4 * M := sqrt_le_iff.mpr ⟨by positivity, by
        have := sq_abs v ▸ (sq_le_sq₀ (abs_nonneg v) (by positivity)).mpr hva
        nlinarith [sq_nonneg (M - 1)]⟩
      have hMp {i j : ℕ} (hij : i ≤ j) : M ^ i ≤ M ^ j := pow_le_pow_right₀ hM hij
      refine ⟨?_, ?_, ?_⟩
      · rw [abs_of_nonneg (pow_nonneg (sqrt_nonneg _) 3)]
        exact ((pow_le_pow_left₀ (sqrt_nonneg _) hs_hi 3).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_left (hMp (by decide : 3 ≤ 4)) (by norm_num))
      · rw [hd1, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg
          (sqrt_nonneg _)]
        have := mul_le_mul hva hs_hi (sqrt_nonneg _) (by positivity)
        nlinarith [hMp (by decide : 2 ≤ 3)]
      · rw [hd2]; refine (abs_add_le _ _).trans ?_; simp only [abs_mul, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg (sqrt_nonneg _)]
        have := mul_le_mul hva (div_le_self (abs_nonneg v) hs_lo) (by positivity) (by positivity)
        nlinarith [sq_nonneg (M - 1), hMp (by decide : 2 ≤ 6), hMp (by decide : 1 ≤ 6)]

/-! ### 3. Smoothly Shifted Studentized Sum and Pointwise Bracketing -/

private noncomputable def shiftLin {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (S : Finset ℕ)
    (u : Ω) : ℝ := (sqrt (n : ℝ))⁻¹ * ∑ i ∈ S,
  (-sqrt (1 + x ^ 2 / (n : ℝ)) * Y i u + (-x / (2 * sqrt (n : ℝ))) * (Y i u ^ 2 - 1))

private noncomputable def shiftQuad {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (S : Finset ℕ)
    (u : Ω) : ℝ := (sqrt (n : ℝ))⁻¹ * ∑ i ∈ S, (Y i u ^ 2 - 1)

/-- Smoothly shifted Studentized partial sum with split-block quadratic and cubic-dominating
smooth cutoffs at radius `M = √n / 4`. -/
noncomputable def studentizedSmoothShift {Ω : Type*} (Y : ℕ → Ω → ℝ)
    (n : ℕ) (x β : ℝ) (u : Ω) : ℝ :=
  let m := n / 2; let M := Real.sqrt (n : ℝ) / 4
  let a := -Real.sqrt (1 + x ^ 2 / (n : ℝ)); let b := -x / (2 * Real.sqrt (n : ℝ))
  let L₁ := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range m, (a * Y i u + b * (Y i u ^ 2 - 1))
  let L₂ := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.Ico m n, (a * Y i u + b * (Y i u ^ 2 - 1))
  let V₁ := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range m, (Y i u ^ 2 - 1)
  let V₂ := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.Ico m n, (Y i u ^ 2 - 1)
  L₁ + L₂ + (x / (8 * (n : ℝ))) * quadSmoothCutoff M (V₁ + V₂) +
    β * (cubicDomSmoothCutoff M V₁ + cubicDomSmoothCutoff M V₂)

/-- Definitional unfolding of `ProbabilityTheory.studentizedSmoothShift`. -/
theorem studentizedSmoothShift_def {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (x β : ℝ) :
    studentizedSmoothShift Y n x β = fun u : Ω ↦
      let m := n / 2; let M := Real.sqrt (n : ℝ) / 4
      let a := -Real.sqrt (1 + x ^ 2 / (n : ℝ)); let b := -x / (2 * Real.sqrt (n : ℝ))
      let L₁ := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range m, (a * Y i u + b * (Y i u ^ 2 - 1))
      let L₂ := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.Ico m n, (a * Y i u + b * (Y i u ^ 2 - 1))
      let V₁ := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range m, (Y i u ^ 2 - 1)
      let V₂ := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.Ico m n, (Y i u ^ 2 - 1)
      L₁ + L₂ + (x / (8 * (n : ℝ))) * quadSmoothCutoff M (V₁ + V₂) +
        β * (cubicDomSmoothCutoff M V₁ + cubicDomSmoothCutoff M V₂) := rfl

/-- Evaluation of `ProbabilityTheory.studentizedSmoothShift`. -/
@[simp, grind =] theorem studentizedSmoothShift_apply {Ω : Type*} (Y : ℕ → Ω → ℝ)
    (n : ℕ) (x β : ℝ) (u : Ω) : studentizedSmoothShift Y n x β u =
      let m := n / 2; let M := Real.sqrt (n : ℝ) / 4
      let a := -Real.sqrt (1 + x ^ 2 / (n : ℝ)); let b := -x / (2 * Real.sqrt (n : ℝ))
      let L₁ := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range m, (a * Y i u + b * (Y i u ^ 2 - 1))
      let L₂ := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.Ico m n, (a * Y i u + b * (Y i u ^ 2 - 1))
      let V₁ := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range m, (Y i u ^ 2 - 1)
      let V₂ := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.Ico m n, (Y i u ^ 2 - 1)
      L₁ + L₂ + (x / (8 * (n : ℝ))) * quadSmoothCutoff M (V₁ + V₂) +
        β * (cubicDomSmoothCutoff M V₁ + cubicDomSmoothCutoff M V₂) := rfl

/-- Measurability of `ProbabilityTheory.studentizedSmoothShift` when each `Y i` is measurable. -/
theorem measurable_studentizedSmoothShift {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℕ → Ω → ℝ} (hY : ∀ i : ℕ, Measurable (Y i)) (n : ℕ) (x β : ℝ) :
    Measurable (studentizedSmoothShift Y n x β) := by
  have hsp : Continuous smoothPlateau := (contDiff_smoothPlateau (k := 0)).continuous
  unfold studentizedSmoothShift quadSmoothCutoff cubicDomSmoothCutoff; fun_prop

/-- Almost-everywhere measurability of `ProbabilityTheory.studentizedSmoothShift`. -/
theorem aemeasurable_studentizedSmoothShift {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} (hY : ∀ i : ℕ, AEMeasurable (Y i) P) (n : ℕ) (x β : ℝ) :
    AEMeasurable (studentizedSmoothShift Y n x β) P := by
  refine (measurable_studentizedSmoothShift (fun i ↦ (hY i).measurable_mk)
    n x β).aemeasurable.congr ?_
  filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr
    fun i _ ↦ ((hY i).ae_eq_mk).symm] with u hu
  have hs {S : Finset ℕ} (hS : ∀ i ∈ S, i < n) (g : ℝ → ℝ) :
      ∑ i ∈ S, g ((hY i).mk (Y i) u) = ∑ i ∈ S, g (Y i u) :=
    Finset.sum_congr rfl fun i hi ↦ congrArg g (hu i (Finset.mem_range.mpr (hS i hi)))
  let g₁ (z : ℝ) := -sqrt (1 + x ^ 2 / (n : ℝ)) * z + (-x / (2 * sqrt (n : ℝ))) * (z ^ 2 - 1)
  let g₂ (z : ℝ) := z ^ 2 - 1; simp only [studentizedSmoothShift_apply]
  rw [hs (fun _ h ↦ (Finset.mem_range.mp h).trans_le (Nat.div_le_self n 2)) g₁,
    hs (fun _ h ↦ (Finset.mem_Ico.mp h).2) g₁,
    hs (fun _ h ↦ (Finset.mem_range.mp h).trans_le (Nat.div_le_self n 2)) g₂,
    hs (fun _ h ↦ (Finset.mem_Ico.mp h).2) g₂]

private lemma shiftQuad_split {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (u : Ω) :
    shiftQuad Y n (Finset.range (n / 2)) u + shiftQuad Y n (Finset.Ico (n / 2) n) u =
      shiftQuad Y n (Finset.range n) u := by
  dsimp [shiftQuad]; rw [← mul_add, Finset.sum_range_add_sum_Ico _ (Nat.div_le_self n 2)]

private lemma shiftLin_split {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (u : Ω) :
    shiftLin Y n x (Finset.range (n / 2)) u + shiftLin Y n x (Finset.Ico (n / 2) n) u =
      (sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (-sqrt (1 + x ^ 2 / (n : ℝ)) * Y i u -
        (x / (2 * sqrt (n : ℝ))) * (Y i u ^ 2 - 1)) := by
  dsimp [shiftLin]; rw [← mul_add, Finset.sum_range_add_sum_Ico _ (Nat.div_le_self n 2)]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma studentizedSmoothShift_good_cubic_diff {Ω : Type*} (Y : ℕ → Ω → ℝ) {n : ℕ}
    (hn : 16 ≤ n) (x β : ℝ) {u : Ω}
    (hV1 : |shiftQuad Y n (Finset.range (n / 2)) u| ≤ sqrt (n : ℝ) / 4)
    (hV2 : |shiftQuad Y n (Finset.Ico (n / 2) n) u| ≤ sqrt (n : ℝ) / 4) :
    let V₁ := shiftQuad Y n (Finset.range (n / 2)) u
    let V₂ := shiftQuad Y n (Finset.Ico (n / 2) n) u
    let d := (cubicDomSmoothCutoff (sqrt (n : ℝ) / 4) V₁ - |V₁| ^ 3) +
      (cubicDomSmoothCutoff (sqrt (n : ℝ) / 4) V₂ - |V₂| ^ 3)
    studentizedSmoothShift Y n x β u - ((sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n,
        (-sqrt (1 + x ^ 2 / (n : ℝ)) * Y i u - (x / (2 * sqrt (n : ℝ))) * (Y i u ^ 2 - 1)) +
        (x / (8 * (n : ℝ))) * shiftQuad Y n (Finset.range n) u ^ 2 +
        β * (|V₁| ^ 3 + |V₂| ^ 3)) = β * d ∧ 0 ≤ d := by
  have hM : 0 < sqrt (n : ℝ) / 4 := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); positivity
  refine ⟨?_, add_nonneg (sub_nonneg.mpr (abs_pow_three_le_cubicDomSmoothCutoff hM hV1))
    (sub_nonneg.mpr (abs_pow_three_le_cubicDomSmoothCutoff hM hV2))⟩
  change shiftLin Y n x _ u + shiftLin Y n x _ u + (x / (8 * (n : ℝ))) * quadSmoothCutoff _
    (shiftQuad Y n _ u + shiftQuad Y n _ u) + β * (cubicDomSmoothCutoff _ (shiftQuad Y n _ u) +
    cubicDomSmoothCutoff _ (shiftQuad Y n _ u)) - _ = _
  rw [shiftLin_split, quadSmoothCutoff_of_abs_le hM ((abs_add_le _ _).trans (by linarith)),
    shiftQuad_split]; ring

/-- Upper-shift bracketing on `|V₁| ≤ M ∧ |V₂| ≤ M` (`M = √n / 4`, `16 ≤ n`, `0 ≤ β`). -/
theorem le_studentizedSmoothShift_of_abs_le {Ω : Type*} (Y : ℕ → Ω → ℝ) {n : ℕ} (hn : 16 ≤ n)
    (x : ℝ) {β : ℝ} (hβ : 0 ≤ β) {u : Ω}
    (hV1 : |(Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range (n / 2), (Y i u ^ 2 - 1)| ≤
      Real.sqrt (n : ℝ) / 4)
    (hV2 : |(Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.Ico (n / 2) n, (Y i u ^ 2 - 1)| ≤
      Real.sqrt (n : ℝ) / 4) :
    let L_full := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n,
      (-Real.sqrt (1 + x ^ 2 / (n : ℝ)) * Y i u - (x / (2 * Real.sqrt (n : ℝ))) * (Y i u ^ 2 - 1))
    let V_full := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (Y i u ^ 2 - 1)
    let V₁ := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range (n / 2), (Y i u ^ 2 - 1)
    let V₂ := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.Ico (n / 2) n, (Y i u ^ 2 - 1)
    L_full + (x / (8 * (n : ℝ))) * V_full ^ 2 + β * (|V₁| ^ 3 + |V₂| ^ 3) ≤
      studentizedSmoothShift Y n x β u := by
  obtain ⟨hd, hnn⟩ := studentizedSmoothShift_good_cubic_diff Y hn x β hV1 hV2
  dsimp only [shiftQuad] at hd hnn ⊢; nlinarith [mul_nonneg hβ hnn]

/-- Lower-shift bracketing on `|V₁| ≤ M ∧ |V₂| ≤ M` (`M = √n / 4`, `16 ≤ n`, `β ≤ 0`). -/
theorem studentizedSmoothShift_le_of_abs_le {Ω : Type*} (Y : ℕ → Ω → ℝ) {n : ℕ} (hn : 16 ≤ n)
    (x : ℝ) {β : ℝ} (hβ : β ≤ 0) {u : Ω}
    (hV1 : |(Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range (n / 2), (Y i u ^ 2 - 1)| ≤
      Real.sqrt (n : ℝ) / 4)
    (hV2 : |(Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.Ico (n / 2) n, (Y i u ^ 2 - 1)| ≤
      Real.sqrt (n : ℝ) / 4) :
    let L_full := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n,
      (-Real.sqrt (1 + x ^ 2 / (n : ℝ)) * Y i u - (x / (2 * Real.sqrt (n : ℝ))) * (Y i u ^ 2 - 1))
    let V_full := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (Y i u ^ 2 - 1)
    let V₁ := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range (n / 2), (Y i u ^ 2 - 1)
    let V₂ := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.Ico (n / 2) n, (Y i u ^ 2 - 1)
    studentizedSmoothShift Y n x β u ≤
      L_full + (x / (8 * (n : ℝ))) * V_full ^ 2 + β * (|V₁| ^ 3 + |V₂| ^ 3) := by
  obtain ⟨hd, hnn⟩ := studentizedSmoothShift_good_cubic_diff Y hn x β hV1 hV2
  dsimp only [shiftQuad] at hd hnn ⊢; nlinarith [mul_nonneg (neg_nonneg.mpr hβ) hnn]

/-! ### 4. Low-Frequency and High-Frequency Characteristic Bounds -/

private lemma rpow_neg_three_halves_eq {y : ℝ} (hy : 0 ≤ y) :
    y ^ (-(3 / 2 : ℝ)) = (y * sqrt y)⁻¹ := by
  rcases eq_or_lt_of_le hy with rfl | hp
  · simp [zero_rpow (by norm_num : (-(3 / 2 : ℝ)) ≠ 0)]
  · rw [rpow_neg hy, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hp, rpow_one, sqrt_eq_rpow]

private lemma one_le_log_of_sixteen_le {n : ℕ} (hn : 16 ≤ n) : 1 ≤ log (n : ℝ) :=
  (show (1 : ℝ) ≤ log 16 by
    have := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; push_cast; linarith).trans
    (log_le_log (by norm_num) (by exact_mod_cast hn))

private lemma sqrt_le_self_nat {n : ℕ} (hn : 1 ≤ n) : sqrt (n : ℝ) ≤ (n : ℝ) :=
  sqrt_le_iff.mpr ⟨by positivity, by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]⟩

private lemma norm_cexp_I_mul_sub_one_sub_I_mul_le (t r : ℝ) :
    ‖Complex.exp (I * (t : ℂ) * (r : ℂ)) - 1 - I * (t : ℂ) * (r : ℂ)‖ ≤ (t ^ 2 / 2) * r ^ 2 := by
  have ht := norm_exp_I_mul_sub_sum_range_le 1 (t * r)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at ht
  rw [show Complex.exp (I * (t : ℂ) * (r : ℂ)) - 1 - I * (t : ℂ) * (r : ℂ) =
    Complex.exp (I * ((t * r : ℝ) : ℂ)) - (1 + I * ((t * r : ℝ) : ℂ)) by
    push_cast; simp [sub_sub, mul_assoc]]
  exact ht.trans_eq (by rw [abs_mul, mul_pow, sq_abs t, sq_abs]; ring)

private lemma integrableOn_Ioc_nonneg_mono {u v : ℝ → ℝ} {a b : ℝ}
    (huc : ContinuousOn u (Ioc a b)) (hu0 : ∀ t ∈ Ioc a b, 0 ≤ u t) (hv : IntegrableOn v (Ioc a b))
    (hle : ∀ t, a < t → t ≤ b → u t ≤ v t) :
    IntegrableOn u (Ioc a b) ∧ ∫ t in Ioc a b, u t ≤ ∫ t in Ioc a b, v t :=
  have hint : IntegrableOn u (Ioc a b) := hv.mono' (huc.aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦
      (Real.norm_of_nonneg (hu0 t ht)).trans_le (hle t ht.1 ht.2)))
  ⟨hint, setIntegral_mono_on hint hv measurableSet_Ioc fun t ht ↦ hle t ht.1 ht.2⟩

private lemma integrable_lower_powers_of_pow_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEMeasurable f P)
    (hf4 : Integrable (fun u ↦ f u ^ 4) P) :
    Integrable f P ∧ Integrable (fun u ↦ f u ^ 2) P ∧ Integrable (fun u ↦ f u ^ 3) P := by
  have hdom := hf4.add (integrable_const 1)
  refine ⟨hdom.mono' hf.aestronglyMeasurable ?_, hdom.mono' (hf.pow_const 2).aestronglyMeasurable
    ?_, hdom.mono' (hf.pow_const 3).aestronglyMeasurable ?_⟩ <;> refine ae_of_all _ fun u ↦ ?_ <;>
    simp only [Real.norm_eq_abs, Pi.add_apply, abs_pow]
  · nlinarith [abs_nonneg (f u), sq_abs (f u), sq_nonneg (f u ^ 2 - 1), sq_nonneg (|f u| - 1)]
  · rw [sq_abs]; nlinarith [sq_nonneg (f u ^ 2 - 1)]
  · nlinarith [abs_nonneg (f u), sq_abs (f u), sq_nonneg (f u ^ 2 - 1), sq_nonneg (|f u| - 1),
      show |f u| ^ 3 = |f u| ^ 2 * |f u| by ring]

private lemma aemeasurable_shiftLin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℝ}
    (hY : ∀ i, AEMeasurable (Y i) P) (n : ℕ) (x : ℝ) (S : Finset ℕ) :
    AEMeasurable (shiftLin Y n x S) P := (Finset.aemeasurable_fun_sum S fun i _ ↦
  ((hY i).const_mul _).add (((hY i).pow_const 2).sub_const 1 |>.const_mul _)).const_mul _

private lemma aemeasurable_shiftQuad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℝ}
    (hY : ∀ i, AEMeasurable (Y i) P) (n : ℕ) (S : Finset ℕ) : AEMeasurable (shiftQuad Y n S) P :=
  (Finset.aemeasurable_fun_sum S fun i _ ↦ ((hY i).pow_const 2).sub_const 1).const_mul _

private lemma aesm_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ} {g : ℝ → ℂ}
    (hf : AEMeasurable f P) (hg : Continuous g) : AEStronglyMeasurable (fun u ↦ g (f u)) P :=
  (hg.measurable.comp_aemeasurable hf).aestronglyMeasurable

private lemma aesm_comp₂ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f₁ f₂ : Ω → ℝ}
    {h : ℝ → ℝ → ℂ} (hf₁ : AEMeasurable f₁ P) (hf₂ : AEMeasurable f₂ P)
    (hh : Continuous fun p : ℝ × ℝ ↦ h p.1 p.2) :
    AEStronglyMeasurable (fun u ↦ h (f₁ u) (f₂ u)) P :=
  (hh.measurable.comp_aemeasurable (hf₁.prodMk hf₂)).aestronglyMeasurable

private lemma aesm_cexp_I_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : AEMeasurable f P) (t : ℝ) :
    AEStronglyMeasurable (fun u ↦ Complex.exp (I * (t : ℂ) * (f u : ℂ))) P := by
  simpa only [mul_assoc, Complex.ofReal_mul] using aesm_comp (hf.const_mul t)
    (by fun_prop : Continuous fun z : ℝ ↦ Complex.exp (I * (z : ℂ)))

private lemma integrable_cexp_I_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEMeasurable f P) (t : ℝ) :
    Integrable (fun u ↦ Complex.exp (I * (t : ℂ) * (f u : ℂ))) P :=
  (integrable_const 1).mono' (aesm_cexp_I_mul hf t) (ae_of_all _ fun _ ↦ (norm_cexp_I_mul t _).le)

private lemma integral_Ioc_lin_const_gauss_le {a₁ a₂ a₃ c T : ℝ} (hT : 0 ≤ T) (ha₃ : 0 ≤ a₃)
    (hc : 0 < c) : IntegrableOn (fun t : ℝ ↦ a₁ * t + a₂ + a₃ * exp (-c * t ^ 2)) (Ioc 0 T) ∧
      ∫ t in Ioc 0 T, (a₁ * t + a₂ + a₃ * exp (-c * t ^ 2)) ≤
        a₁ * (T ^ 2 / 2) + a₂ * T + a₃ * (sqrt (Real.pi / c) / 2) := by
  have hi1 : IntegrableOn (fun t : ℝ ↦ a₁ * t) (Ioc 0 T) :=
    (continuous_const.mul continuous_id).integrableOn_Ioc
  have hi2 : IntegrableOn (fun _ : ℝ ↦ a₂) (Ioc 0 T) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hi12 : IntegrableOn (fun t : ℝ ↦ a₁ * t + a₂) (Ioc 0 T) := hi1.add hi2
  have hi3 : IntegrableOn (fun t : ℝ ↦ a₃ * exp (-c * t ^ 2)) (Ioc 0 T) :=
    (continuous_const.mul (continuous_exp.comp
      (continuous_const.mul (continuous_pow 2)))).integrableOn_Ioc
  refine ⟨hi12.add hi3, ?_⟩; rw [integral_add hi12 hi3, integral_add hi1 hi2]
  have hb1 : ∫ t in Ioc 0 T, a₁ * t = a₁ * (T ^ 2 / 2) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hT, integral_id, zero_pow two_ne_zero,
      sub_zero]
  have hb2 : ∫ _ in Ioc 0 T, a₂ = a₂ * T := by
    rw [setIntegral_const, Measure.real, volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT,
      smul_eq_mul, mul_comm]
  have hb3 : ∫ t in Ioc 0 T, a₃ * exp (-c * t ^ 2) ≤ a₃ * (sqrt (Real.pi / c) / 2) := by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set
      (integrable_exp_neg_mul_sq hc).integrableOn (ae_of_all _ fun _ ↦ exp_nonneg _)
      (Eventually.of_forall Ioc_subset_Ioi_self)).trans_eq (integral_gaussian_Ioi c)) ha₃
  linarith

private lemma integral_cexp_shiftBlock_eq_bivPow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hYi : iIndepFun Y P)
    (hid : ∀ i : ℕ, IdentDistrib (Y i) (Y 0) P P) (hYa : ∀ i : ℕ, AEMeasurable (Y i) P)
    (n : ℕ) (x t v : ℝ) (S : Finset ℕ) :
    ∫ u, Complex.exp (I * ((t * shiftLin Y n x S u + v * shiftQuad Y n S u : ℝ) : ℂ)) ∂P =
      bivCharFun P (Y 0) (fun u ↦ Y 0 u ^ 2 - 1) (t * (sqrt (n : ℝ))⁻¹ * (-sqrt (1 + x ^ 2 / n)))
        ((t * (-x / (2 * sqrt (n : ℝ))) + v) * (sqrt (n : ℝ))⁻¹) ^ S.card := by
  let s₁ := t * (sqrt (n : ℝ))⁻¹ * (-sqrt (1 + x ^ 2 / (n : ℝ)))
  let s₂ := (t * (-x / (2 * sqrt (n : ℝ))) + v) * (sqrt (n : ℝ))⁻¹
  let f : ℝ → ℂ := fun y ↦ Complex.exp (I * ((s₁ : ℂ) * (y : ℂ) + (s₂ : ℂ) * ((y ^ 2 - 1 : ℝ) : ℂ)))
  have hfm : Measurable f := by fun_prop
  have hp : (fun u ↦ Complex.exp (I * ((t * shiftLin Y n x S u + v * shiftQuad Y n S u : ℝ) : ℂ)))
      = fun u ↦ ∏ i : S, f (Y i.1 u) := funext fun u ↦ by
    rw [Finset.prod_coe_sort S fun i ↦ f (Y i u)]; dsimp only [f, shiftLin, shiftQuad]
    rw [← Complex.exp_sum]; congr 1; push_cast; simp only [mul_add, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [s₁, s₂]; push_cast; ring
  rw [hp, (hYi.precomp Subtype.val_injective).integral_fun_prod_comp (fun i : S ↦ hYa i.1)
    (fun _ ↦ hfm.aestronglyMeasurable)]
  simp_rw [show ∀ i : S, ∫ u, f (Y i.1 u) ∂P = bivCharFun P (Y 0) (fun u ↦ Y 0 u ^ 2 - 1) s₁ s₂
    from fun i ↦ ((hid i.1).comp hfm).integral_eq, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe]; rfl

private lemma integral_mul_shiftBlock_eq_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hYi : iIndepFun Y P) (hYa : ∀ i, AEMeasurable (Y i) P)
    {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂) {f₁ f₂ : ℝ → ℝ → ℂ}
    (hf₁ : Measurable (Function.uncurry f₁)) (hf₂ : Measurable (Function.uncurry f₂))
    (n : ℕ) (x : ℝ) :
    ∫ u, f₁ (shiftLin Y n x S₁ u) (shiftQuad Y n S₁ u) *
        f₂ (shiftLin Y n x S₂ u) (shiftQuad Y n S₂ u) ∂P =
      (∫ u, f₁ (shiftLin Y n x S₁ u) (shiftQuad Y n S₁ u) ∂P) *
        (∫ u, f₂ (shiftLin Y n x S₂ u) (shiftQuad Y n S₂ u) ∂P) := by
  let a := -sqrt (1 + x ^ 2 / (n : ℝ)); let b := -x / (2 * sqrt (n : ℝ))
  let Ψ (S : Finset ℕ) (f : ℝ → ℝ → ℂ) (g : S → ℝ) : ℂ := f ((sqrt (n : ℝ))⁻¹ *
    ∑ i : S, (a * g i + b * (g i ^ 2 - 1))) ((sqrt (n : ℝ))⁻¹ * ∑ i : S, (g i ^ 2 - 1))
  have hΨm (S : Finset ℕ) {f : ℝ → ℝ → ℂ} (hf : Measurable (Function.uncurry f)) :
      Measurable (Ψ S f) := hf.comp (Measurable.prodMk (by fun_prop) (by fun_prop))
  have hΨeq (S : Finset ℕ) (f : ℝ → ℝ → ℂ) (u : Ω) :
      (Ψ S f ∘ fun u (i : S) ↦ Y i.1 u) u = f (shiftLin Y n x S u) (shiftQuad Y n S u) := by
    dsimp only [Function.comp_apply, Ψ, shiftLin, shiftQuad, a, b]
    rw [Finset.sum_coe_sort S fun i ↦ a * Y i u + b * (Y i u ^ 2 - 1),
      Finset.sum_coe_sort S fun i ↦ Y i u ^ 2 - 1]
  simp_rw [← hΨeq]
  exact ((hYi.indepFun_finset₀ _ _ hdisj hYa).comp (hΨm S₁ hf₁) (hΨm S₂ hf₂)
    ).integral_fun_mul_eq_mul_integral
      ((hΨm S₁ hf₁).comp_aemeasurable (AEMeasurable.of_eval fun i ↦ hYa i.1)).aestronglyMeasurable
      ((hΨm S₂ hf₂).comp_aemeasurable (AEMeasurable.of_eval fun j ↦ hYa j.1)).aestronglyMeasurable

private lemma exists_sq_centered_fourth_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hYi : iIndepFun Y P)
    (hid : ∀ i : ℕ, IdentDistrib (Y i) (Y 0) P P) (hY8 : MemLp (Y 0) 8 P)
    (hm2 : ∫ u, Y 0 u ^ 2 ∂P = 1) : ∃ C₄ > 0, ∀ (n : ℕ) (S : Finset ℕ), 1 ≤ n → S.card ≤ n →
      Integrable (fun u ↦ shiftQuad Y n S u ^ 4) P ∧ ∫ u, shiftQuad Y n S u ^ 4 ∂P ≤ C₄ := by
  have hYa (i : ℕ) : AEMeasurable (Y i) P := (hid i).aestronglyMeasurable_fst.aemeasurable
  let Z (i : ℕ) (u : Ω) : ℝ := Y i u ^ 2 - 1; have hZa i := ((hYa i).pow_const 2).sub_const 1
  have hY8i : Integrable (fun u ↦ Y 0 u ^ 8) P := ((hY8.norm_rpow (by norm_num)
    (by norm_num)).integrable le_rfl).congr (ae_of_all _ fun u ↦ by simp only [ENNReal.toReal_ofNat,
      Real.norm_eq_abs, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, rpow_natCast,
      show (8 : ℕ) = 2 * 4 from rfl, pow_mul, sq_abs])
  have hZ04 : Integrable (fun u ↦ Z 0 u ^ 4) P := ((hY8i.add (integrable_const 1)).const_mul
    16).mono' ((hZa 0).pow_const 4).aestronglyMeasurable (ae_of_all _ fun u ↦ by
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]; dsimp [Z]
    nlinarith [sq_nonneg (Y 0 u ^ 4), sq_nonneg (Y 0 u ^ 2 - 1), sq_nonneg (Y 0 u)])
  have hZ4 (i : ℕ) : Integrable (fun u ↦ Z i u ^ 4) P := ((hid i).symm.comp
    (by fun_prop : Measurable fun y : ℝ ↦ (y ^ 2 - 1) ^ 4)).integrable_snd hZ04
  have hZl (i : ℕ) := integrable_lower_powers_of_pow_four (hZa i) (hZ4 i)
  have hZm (i : ℕ) : ∫ u, Z i u ∂P = 0 := by
    rw [show Z i = (fun y : ℝ ↦ y ^ 2 - 1) ∘ Y i from rfl,
      ((hid i).comp (by fun_prop : Measurable fun y : ℝ ↦ y ^ 2 - 1)).integral_eq]
    dsimp; rw [integral_sub (hY8.mono_exponent (by norm_num)).integrable_sq (integrable_const 1),
      hm2, integral_const, probReal_univ]; simp
  let μ₄ := ∫ u, Z 0 u ^ 4 ∂P; let μ₂ := ∫ u, Z 0 u ^ 2 ∂P
  have hZp (k i : ℕ) : ∫ u, Z i u ^ k ∂P = ∫ u, Z 0 u ^ k ∂P :=
    ((hid i).comp (by fun_prop : Measurable fun y : ℝ ↦ (y ^ 2 - 1) ^ k)).integral_eq
  have hind : ∀ S : Finset ℕ, Integrable (fun u ↦ (∑ i ∈ S, Z i u) ^ 4) P ∧
      ∫ u, (∑ i ∈ S, Z i u) ∂P = 0 ∧ ∫ u, (∑ i ∈ S, Z i u) ^ 2 ∂P = (S.card : ℝ) * μ₂ ∧
      ∫ u, (∑ i ∈ S, Z i u) ^ 4 ∂P ≤ (S.card : ℝ) * μ₄ + 3 * (S.card : ℝ) ^ 2 * μ₂ ^ 2 := by
    intro S; induction S using Finset.induction with
    | empty => simp
    | insert a S' ha ih =>
      obtain ⟨hW4i, hWm, hW2, hW4⟩ := ih; let W : Ω → ℝ := fun u ↦ ∑ i ∈ S', Z i u
      have hWl := integrable_lower_powers_of_pow_four (Finset.aemeasurable_fun_sum S' fun i _ ↦
        hZa i) hW4i
      have hindep : IndepFun (Z a) W P := ((hYi.indepFun_finset₀ {a} S'
        (Finset.disjoint_singleton_left.mpr ha) hYa).comp (by fun_prop : Measurable fun g :
          ({a} : Finset ℕ) → ℝ ↦ g ⟨a, Finset.mem_singleton_self a⟩ ^ 2 - 1) (by fun_prop :
            Measurable fun g : S' → ℝ ↦ ∑ i : S', (g i ^ 2 - 1))).congr
        (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun u ↦ Finset.sum_coe_sort S' (fun i ↦ Z i u))
      have hcr (p q : ℕ) (hp : Integrable (fun u ↦ Z a u ^ p) P)
          (hq : Integrable (fun u ↦ W u ^ q) P) : Integrable (fun u ↦ Z a u ^ p * W u ^ q) P ∧
            ∫ u, Z a u ^ p * W u ^ q ∂P = (∫ u, Z a u ^ p ∂P) * (∫ u, W u ^ q ∂P) :=
        let h := hindep.comp (measurable_id.pow_const p) (measurable_id.pow_const q)
        ⟨h.integrable_mul hp hq,
          h.integral_fun_mul_eq_mul_integral hp.aestronglyMeasurable hq.aestronglyMeasurable⟩
      have hc11 := hcr 1 1 (by simp only [pow_one]; exact (hZl a).1)
        (by simp only [pow_one]; exact hWl.1)
      have hc31 := hcr 3 1 (hZl a).2.2 (by simp only [pow_one]; exact hWl.1)
      have hc22 := hcr 2 2 (hZl a).2.1 hWl.2.1
      have hc13 := hcr 1 3 (by simp only [pow_one]; exact (hZl a).1) hWl.2.2
      simp only [pow_one] at hc11 hc31 hc13
      have hsi (u : Ω) : ∑ i ∈ insert a S', Z i u = Z a u + W u := Finset.sum_insert ha
      let p1 u := Z a u ^ 4 + 4 * (Z a u ^ 3 * W u); let p2 u := p1 u + 6 * (Z a u ^ 2 * W u ^ 2)
      let p3 u := p2 u + 4 * (Z a u * W u ^ 3)
      have h4e (u : Ω) : (∑ i ∈ insert a S', Z i u) ^ 4 = p3 u + W u ^ 4 := by
        dsimp [p3, p2, p1]; rw [hsi]; ring
      have hi31 : Integrable p1 P := (hZ4 a).add (hc31.1.const_mul 4)
      have hi22 : Integrable p2 P := hi31.add (hc22.1.const_mul 6)
      have hi13 : Integrable p3 P := hi22.add (hc13.1.const_mul 4)
      have h2i : Integrable (fun u ↦ Z a u ^ 2 + W u ^ 2) P := (hZl a).2.1.add hWl.2.1
      refine ⟨(hi13.add hW4i).congr (ae_of_all _ fun u ↦ (h4e u).symm), ?_, ?_, ?_⟩
      · simp_rw [hsi]; rw [integral_add (hZl a).1 hWl.1, hZm, hWm, add_zero]
      · simp_rw [hsi, show ∀ u, (Z a u + W u) ^ 2 = (Z a u ^ 2 + W u ^ 2) + 2 * (Z a u * W u)
          from fun _ ↦ by ring]
        rw [integral_add h2i (hc11.1.const_mul 2), integral_add (hZl a).2.1 hWl.2.1,
          integral_const_mul, hc11.2, hZm, zero_mul, hZp 2 a, hW2,
          Finset.card_insert_of_notMem ha]; push_cast; ring
      · simp_rw [h4e]; rw [integral_add hi13 hW4i, integral_add hi22 (hc13.1.const_mul 4),
          integral_add hi31 (hc22.1.const_mul 6), integral_add (hZ4 a) (hc31.1.const_mul 4),
          integral_const_mul, integral_const_mul, integral_const_mul, hZp 4 a, hc31.2, hc22.2,
          hc13.2, hZm, hWm, hZp 2 a, hW2, mul_zero, zero_mul, Finset.card_insert_of_notMem ha]
        push_cast; nlinarith [sq_nonneg μ₂, (Nat.cast_nonneg (α := ℝ) S'.card)]
  have hμ₄_nn : 0 ≤ μ₄ := integral_nonneg fun _ ↦ by positivity
  refine ⟨μ₄ + 3 * μ₂ ^ 2 + 1, by positivity, fun n S hn hSn ↦ ?_⟩
  obtain ⟨hm4, _, _, hl4⟩ := hind S; have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hSc2 : (S.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
    (sq_le_sq₀ (Nat.cast_nonneg _) hnp.le).mpr (Nat.cast_le.mpr hSn)
  rw [show (fun u ↦ shiftQuad Y n S u ^ 4) = fun u ↦ ((n : ℝ) ^ 2)⁻¹ * (∑ i ∈ S, Z i u) ^ 4 from
    funext fun u ↦ by dsimp [shiftQuad, Z]; rw [mul_pow, inv_pow, show sqrt n ^ 4 =
      (sqrt n ^ 2) ^ 2 by ring, sq_sqrt hnp.le], integral_const_mul]
  refine ⟨hm4.const_mul _, (mul_le_mul_of_nonneg_left hl4 (by positivity)).trans ?_⟩
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hSc_le_n2 : (S.card : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [Nat.cast_le (α := ℝ).mpr hSn]
  nlinarith [sq_nonneg μ₂]

private lemma norm_integral_cexp_block_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hYi : iIndepFun Y P) (hid : ∀ i, IdentDistrib
      (Y i) (Y 0) P P) (hYa : ∀ i, AEMeasurable (Y i) P) {c₀ ρ : ℝ} (hc₀ : 0 < c₀) (hρ0 : 0 ≤ ρ)
    (hmax : ∀ s₁ s₂ : ℝ, ‖bivCharFun P (Y 0) (fun u ↦ Y 0 u ^ 2 - 1) s₁ s₂‖ ≤
      max (exp (-c₀ * s₁ ^ 2)) ρ) {n : ℕ} (hn : 0 < n) {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂)
    (hcard : S₁.card + S₂.card = n) (x t u₀ u₁ u₂ : ℝ) :
    ‖∫ u, Complex.exp (I * ((t * (shiftLin Y n x S₁ u + shiftLin Y n x S₂ u) +
      u₀ * (shiftQuad Y n S₁ u + shiftQuad Y n S₂ u) + u₁ * shiftQuad Y n S₁ u +
      u₂ * shiftQuad Y n S₂ u : ℝ) : ℂ)) ∂P‖ ≤ exp (-c₀ * t ^ 2) + ρ ^ n := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  let s₁ := t * (sqrt n)⁻¹ * (-sqrt (1 + x ^ 2 / n))
  let F (v l q : ℝ) : ℂ := Complex.exp (I * ((t * l + v * q : ℝ) : ℂ))
  have hf_m (v : ℝ) : Measurable (Function.uncurry (F v)) := (by fun_prop :
    Continuous fun p : ℝ × ℝ ↦ Complex.exp (I * ((t * p.1 + v * p.2 : ℝ) : ℂ))).measurable
  rw [show (fun u : Ω ↦ Complex.exp (I * ((t * (shiftLin Y n x S₁ u + shiftLin Y n x S₂ u) +
      u₀ * (shiftQuad Y n S₁ u + shiftQuad Y n S₂ u) + u₁ * shiftQuad Y n S₁ u +
      u₂ * shiftQuad Y n S₂ u : ℝ) : ℂ))) = fun u ↦ F (u₀ + u₁) (shiftLin Y n x S₁ u)
      (shiftQuad Y n S₁ u) * F (u₀ + u₂) (shiftLin Y n x S₂ u) (shiftQuad Y n S₂ u) from funext
      fun u ↦ by dsimp [F]; rw [← Complex.exp_add]; congr 1; push_cast; ring,
    integral_mul_shiftBlock_eq_mul hYi hYa hdisj (hf_m _) (hf_m _) n x]
  dsimp only [F]; rw [integral_cexp_shiftBlock_eq_bivPow hYi hid hYa n x t,
    integral_cexp_shiftBlock_eq_bivPow hYi hid hYa n x t, norm_mul, norm_pow, norm_pow]
  have hs1_eq : s₁ ^ 2 = (t ^ 2 / n) * (1 + x ^ 2 / n) := by
    dsimp [s₁]; rw [mul_pow, mul_pow, inv_pow, neg_sq, sq_sqrt hnp.le, sq_sqrt (by positivity)]
    ring
  have hs1 : t ^ 2 / n ≤ s₁ ^ 2 := hs1_eq ▸ le_mul_of_one_le_right (by positivity)
    (by linarith [div_nonneg (sq_nonneg x) hnp.le])
  let M_t := max (exp (-c₀ * t ^ 2 / n)) ρ
  have hle_Mt (s₂ : ℝ) : ‖bivCharFun P (Y 0) (fun u ↦ Y 0 u ^ 2 - 1) s₁ s₂‖ ≤ M_t :=
    (hmax s₁ s₂).trans (max_le_max_right ρ (exp_le_exp.mpr (by
      rw [show -c₀ * t ^ 2 / n = -c₀ * (t ^ 2 / n) by ring]; nlinarith)))
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hle_Mt _) S₁.card) (pow_le_pow_left₀
    (norm_nonneg _) (hle_Mt _) S₂.card) (pow_nonneg (norm_nonneg _) _) (pow_nonneg (hρ0.trans
    (le_max_right _ _)) _)).trans ?_; rw [← pow_add, hcard]; dsimp only [M_t]
  rcases le_total ρ (exp (-c₀ * t ^ 2 / n)) with hle | hge
  · rw [max_eq_left hle, ← exp_nat_mul, show (n : ℝ) * (-c₀ * t ^ 2 / n) = -c₀ * t ^ 2 by
      field_simp [hnp.ne']]; linarith [pow_nonneg hρ0 n]
  · rw [max_eq_right hge]; linarith [exp_pos (-c₀ * t ^ 2)]

private lemma norm_integral_cexp_block_mul_cutoff_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hYi : iIndepFun Y P)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hYa : ∀ i, AEMeasurable (Y i) P) {δ c₀ C₄ : ℝ}
    (hc₀ : 0 < c₀) (hC₄ : 0 < C₄) (hdecay : ∀ s₁ s₂ : ℝ, s₁ ^ 2 + s₂ ^ 2 < δ ^ 2 →
      ‖bivCharFun P (Y 0) (fun u ↦ Y 0 u ^ 2 - 1) s₁ s₂‖ ≤ exp (-c₀ * (s₁ ^ 2 + s₂ ^ 2)))
    {n : ℕ} (hnp : 0 < (n : ℝ)) {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂)
    (hS₂_c : n ≤ 3 * S₂.card) (hV₁_4 : Integrable (fun u ↦ shiftQuad Y n S₁ u ^ 4) P ∧
      ∫ u, shiftQuad Y n S₁ u ^ 4 ∂P ≤ C₄) {x t : ℝ} (hM_ne : sqrt (n : ℝ) / 4 ≠ 0)
    (ht_lt : (t ^ 2 / (n : ℝ)) * (1 + 5 * x ^ 2 / (4 * (n : ℝ))) < δ ^ 2) :
    ‖∫ u, (Complex.exp (I * (t : ℂ) * (shiftLin Y n x S₁ u : ℂ)) *
        (cubicDomSmoothCutoff (sqrt (n : ℝ) / 4) (shiftQuad Y n S₁ u) : ℂ)) *
        Complex.exp (I * (t : ℂ) * (shiftLin Y n x S₂ u : ℂ)) ∂P‖ ≤
      2 * (C₄ + 1) * exp (-(c₀ / 3) * t ^ 2) := by
  have hc_cont := (contDiff_cubicDomSmoothCutoff hM_ne (k := 0)).continuous
  let f₁ (l q : ℝ) : ℂ := Complex.exp (I * ↑t * ↑l) * ↑(cubicDomSmoothCutoff (sqrt n / 4) q)
  let f₂ (l _ : ℝ) : ℂ := Complex.exp (I * ↑t * ↑l)
  have hf₁ : Measurable (Function.uncurry f₁) := (by fun_prop : Continuous fun p : ℝ × ℝ ↦
    Complex.exp (I * ↑t * ↑p.1) * ↑(cubicDomSmoothCutoff (sqrt n / 4) p.2)).measurable
  have hf₂ : Measurable (Function.uncurry f₂) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Complex.exp (I * ↑t * ↑p.1)).measurable
  rw [integral_mul_shiftBlock_eq_mul (f₁ := f₁) (f₂ := f₂) hYi hYa hdisj hf₁ hf₂ n x, norm_mul]
  have hn1 : ‖∫ u, f₁ (shiftLin Y n x S₁ u) (shiftQuad Y n S₁ u) ∂P‖ ≤ 2 * (C₄ + 1) := by
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦
      norm_nonneg _) ((hV₁_4.1.add (integrable_const 1)).const_mul 2) (ae_of_all _ fun u ↦ by
        dsimp only [f₁]
        rw [norm_mul, norm_cexp_I_mul, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (cubicDomSmoothCutoff_nonneg _ _)]
        exact cubicDomSmoothCutoff_le _ _)).trans
      ?_)
    change ∫ u, 2 * (shiftQuad Y n S₁ u ^ 4 + 1) ∂P ≤ 2 * (C₄ + 1)
    rw [integral_const_mul, integral_add hV₁_4.1 (integrable_const 1), integral_const,
      probReal_univ, one_smul]; linarith [hV₁_4.2]
  have hn2 : ‖∫ u, f₂ (shiftLin Y n x S₂ u) (shiftQuad Y n S₂ u) ∂P‖ ≤ exp (-(c₀ / 3) * t ^ 2) := by
    rw [show (fun u ↦ f₂ (shiftLin Y n x S₂ u) (shiftQuad Y n S₂ u)) = fun u ↦ Complex.exp (I *
        ((t * shiftLin Y n x S₂ u + 0 * shiftQuad Y n S₂ u : ℝ) : ℂ)) from funext fun u ↦ by
        dsimp [f₂]; congr 1; push_cast; ring,
      integral_cexp_shiftBlock_eq_bivPow hYi hid hYa n x t 0 S₂, norm_pow, add_zero]
    let s₁ := t * (sqrt n)⁻¹ * (-sqrt (1 + x ^ 2 / n))
    let s₂ := t * (-x / (2 * sqrt n)) * (sqrt n)⁻¹
    have hs_eq : s₁ ^ 2 + s₂ ^ 2 = (t ^ 2 / n) * (1 + 5 * x ^ 2 / (4 * n)) := by
      dsimp [s₁, s₂]; rw [mul_pow, mul_pow, mul_pow, mul_pow, inv_pow, div_pow, neg_sq, neg_sq,
        mul_pow, sq_sqrt hnp.le, sq_sqrt (by positivity)]; ring
    have hs_lo : t ^ 2 / n ≤ s₁ ^ 2 + s₂ ^ 2 := hs_eq ▸ le_mul_of_one_le_right (by positivity)
      (by linarith [show (0 : ℝ) ≤ 5 * x ^ 2 / (4 * n) by positivity])
    have hbiv : ‖bivCharFun P (Y 0) (fun u ↦ Y 0 u ^ 2 - 1) s₁ s₂‖ ≤ exp (-c₀ * (t ^ 2 / n)) :=
      (hdecay _ _ (hs_eq.symm ▸ ht_lt)).trans
        (exp_le_exp.mpr (by rw [neg_mul, neg_mul, neg_le_neg_iff]; gcongr))
    refine (pow_le_pow_left₀ (norm_nonneg _) hbiv S₂.card).trans ?_; rw [← exp_nat_mul]
    have hthird : (1 / 3 : ℝ) ≤ S₂.card / n := by
      rw [div_le_div_iff₀ (by norm_num) hnp]; norm_cast; linarith
    have hmul : (c₀ * t ^ 2) * (1 / 3 : ℝ) ≤ (c₀ * t ^ 2) * (S₂.card / n) :=
      mul_le_mul_of_nonneg_left hthird (by positivity)
    have hcard_eq : (S₂.card : ℝ) * (-c₀ * (t ^ 2 / n)) = -(c₀ * t ^ 2 * (S₂.card / n)) := by ring
    exact exp_le_exp.mpr (by linarith [hmul, hcard_eq])
  exact mul_le_mul hn1 hn2 (norm_nonneg _) (by positivity)

private lemma exists_lowFreq_log_bound {δ R C₁ : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hC₁ : 0 < C₁) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → log (n : ℝ) ≤ sqrt (n : ℝ) ∧
      (1 + 2 * R ^ 2) * (C₁ * sqrt (log (n : ℝ))) ^ 2 / (n : ℝ) < δ ^ 2 := by
  let ε := min (δ ^ 2 / ((1 + 2 * R ^ 2) * C₁ ^ 2 + 1)) 1
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound (by positivity : 0 < ε))
  refine ⟨max 16 (Nat.ceil (max X₀ 16) + 1), le_max_left _ _, fun n hn ↦ ?_⟩
  have hnp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlp : 0 < log n :=
    zero_lt_one.trans_le (one_le_log_of_sixteen_le ((le_max_left 16 _).trans hn))
  have hlb : log n ≤ ε * sqrt n := by
    have hb := hX₀ n ((le_max_left X₀ 16).trans ((Nat.le_ceil _).trans
      (by exact_mod_cast (by omega : Nat.ceil (max X₀ 16) ≤ n))))
    rwa [Real.norm_of_nonneg hlp.le, Real.norm_of_nonneg (rpow_nonneg hnp.le _),
      ← sqrt_eq_rpow] at hb
  refine ⟨hlb.trans (mul_le_of_le_one_left (sqrt_nonneg _) (min_le_right _ _)), ?_⟩
  have h1 : ((1 + 2 * R ^ 2) * C₁ ^ 2 + 1) * log n ≤ δ ^ 2 * n := (mul_le_mul_of_nonneg_left
    ((hlb.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sqrt_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_self_nat (by omega : 1 ≤ n)) (by positivity)))
    (by positivity)).trans_eq (by field_simp [(by positivity : (1 + 2 * R ^ 2) * C₁ ^ 2 + 1 ≠ 0)])
  rw [div_lt_iff₀ hnp, show (1 + 2 * R ^ 2) * (C₁ * sqrt (log n)) ^ 2 =
    ((1 + 2 * R ^ 2) * C₁ ^ 2) * log n by rw [mul_pow, sq_sqrt hlp.le]; ring]; linarith

private lemma continuous_integral_cexp_quad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L V : Ω → ℝ} (hLa : AEMeasurable L P)
    (hVa : AEMeasurable V P) (hV2 : Integrable (fun u ↦ V u ^ 2) P) (c : ℝ) :
    Continuous (fun t : ℝ ↦ ∫ u, Complex.exp (I * (t : ℂ) * (L u : ℂ)) *
      (1 + I * (t : ℂ) * (c : ℂ) * ((V u : ℝ) : ℂ) ^ 2) ∂P) := by
  have hV2m : AEStronglyMeasurable (fun u ↦ ((V u : ℝ) : ℂ) ^ 2) P :=
    (by fun_prop : Measurable fun z : ℝ ↦ (z : ℂ) ^ 2).comp_aemeasurable hVa |>.aestronglyMeasurable
  have hc1 := continuous_of_dominated (bound := fun _ : Ω ↦ (1 : ℝ)) (aesm_cexp_I_mul hLa)
    (fun _ ↦ ae_of_all _ fun _ ↦ (norm_cexp_I_mul _ _).le) (integrable_const 1)
    (ae_of_all _ fun _ ↦ by fun_prop)
  have hc2 := continuous_of_dominated (bound := fun u ↦ V u ^ 2)
    (fun t ↦ (aesm_cexp_I_mul hLa t).mul hV2m) (fun _ ↦ ae_of_all _ fun _ ↦ by
      simp [norm_cexp_I_mul, sq_abs]) hV2 (ae_of_all _ fun _ ↦ by fun_prop)
  refine (hc1.add ((((continuous_const (y := I)).mul Complex.continuous_ofReal).mul
    (continuous_const (y := (c : ℂ)))).mul hc2)).congr fun t ↦ ?_
  have hi2 : Integrable (fun u ↦ (I * (t : ℂ) * (c : ℂ)) *
      (Complex.exp (I * (t : ℂ) * (L u : ℂ)) * ((V u : ℝ) : ℂ) ^ 2)) P := (hV2.const_mul
    (|t| * |c|)).mono' (aestronglyMeasurable_const.mul ((aesm_cexp_I_mul hLa t).mul hV2m))
    (ae_of_all _ fun _ ↦ by simp only [norm_mul, norm_pow, norm_cexp_I_mul, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, one_mul, sq_abs]; exact le_of_eq (by ring))
  symm; rw [show (fun u : Ω ↦ Complex.exp (I * ↑t * ↑(L u)) * (1 + I * ↑t * (c : ℂ) *
      ((V u : ℝ) : ℂ) ^ 2)) = fun u ↦ Complex.exp (I * ↑t * ↑(L u)) + (I * ↑t * (c : ℂ)) *
      (Complex.exp (I * ↑t * ↑(L u)) * ((V u : ℝ) : ℂ) ^ 2) from funext fun _ ↦ by ring]
  simpa only [Pi.add_apply, Pi.mul_apply, integral_const_mul] using
    integral_add (integrable_cexp_I_mul hLa t) hi2

private lemma lowFreq_remainder_sq_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hYa : ∀ i, AEMeasurable (Y i) P) {n : ℕ}
    (hn16 : 16 ≤ n) {x R β K_β C₄ : ℝ} (hR : 0 < R) (hK_β : 0 < K_β) (hx : x ∈ Icc 0 R)
    (hβb : |β| ≤ K_β * ((n : ℝ) * sqrt (n : ℝ))⁻¹) (hm4 : ∀ S : Finset ℕ, S.card ≤ n →
      Integrable (fun u ↦ shiftQuad Y n S u ^ 4) P ∧ ∫ u, shiftQuad Y n S u ^ 4 ∂P ≤ C₄) :
    let M := sqrt (n : ℝ) / 4
    let R_n : Ω → ℝ := fun u ↦ (x / (8 * (n : ℝ))) *
        quadSmoothCutoff M (shiftQuad Y n (Finset.range n) u) +
      β * (cubicDomSmoothCutoff M (shiftQuad Y n (Finset.range (n / 2)) u) +
        cubicDomSmoothCutoff M (shiftQuad Y n (Finset.Ico (n / 2) n) u))
    AEMeasurable R_n P ∧ Integrable (fun u ↦ R_n u ^ 2) P ∧
      ∫ u, R_n u ^ 2 ∂P ≤ 2 * ((R / 8) ^ 2 * C₄ + 5 * K_β ^ 2 * (C₄ + 1)) / (n : ℝ) ^ 2 := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hM1 : 1 ≤ sqrt n / 4 := by
    linarith [le_sqrt_of_sq_le (by exact_mod_cast hn16 : (4 : ℝ) ^ 2 ≤ n)]
  have hMne : (sqrt n / 4) ≠ 0 := by positivity
  let M := sqrt n / 4; let V₀ := shiftQuad Y n (Finset.range n)
  let V₁ := shiftQuad Y n (Finset.range (n / 2)); let V₂ := shiftQuad Y n (Finset.Ico (n / 2) n)
  have hV₀ := hm4 (Finset.range n) (by rw [Finset.card_range])
  have hV₁ := hm4 (Finset.range (n / 2)) (Finset.card_range _ ▸ Nat.div_le_self n 2)
  have hV₂ := hm4 (Finset.Ico (n / 2) n) (Nat.card_Ico _ _ ▸ Nat.sub_le n (n / 2))
  let R_n : Ω → ℝ := fun u ↦ (x / (8 * (n : ℝ))) * quadSmoothCutoff M (V₀ u) +
    β * (cubicDomSmoothCutoff M (V₁ u) + cubicDomSmoothCutoff M (V₂ u))
  have hc_cont := (contDiff_cubicDomSmoothCutoff hMne (k := 0)).continuous
  have hq_cont := (contDiff_quadSmoothCutoff hMne (k := 0)).continuous
  have hRa : AEMeasurable R_n P :=
    ((hq_cont.measurable.comp_aemeasurable (aemeasurable_shiftQuad hYa n _)).const_mul _).add
      (((hc_cont.measurable.comp_aemeasurable (aemeasurable_shiftQuad hYa n _)).add
        (hc_cont.measurable.comp_aemeasurable (aemeasurable_shiftQuad hYa n _))).const_mul _)
  let A_d := 2 * (R / 8) ^ 2 / (n : ℝ) ^ 2; let B_d := 5 * K_β ^ 2 / (n : ℝ) ^ 2
  let dom : Ω → ℝ := fun u ↦ A_d * V₀ u ^ 4 + B_d * (V₁ u ^ 4 + V₂ u ^ 4 + 2)
  have hRn_pt (u : Ω) : R_n u ^ 2 ≤ dom u := by
    let c_x := x / (8 * (n : ℝ)); let q0 := quadSmoothCutoff M (V₀ u)
    let c1 := cubicDomSmoothCutoff M (V₁ u); let c2 := cubicDomSmoothCutoff M (V₂ u)
    have hx2 : c_x ^ 2 ≤ (R / 8) ^ 2 * ((n : ℝ) ^ 2)⁻¹ := by
      dsimp [c_x]; rw [show (x / (8 * (n : ℝ))) ^ 2 = (x ^ 2 / 64) * ((n : ℝ) ^ 2)⁻¹ by ring]
      gcongr; nlinarith [(sq_le_sq₀ hx.1 hR.le).mpr hx.2]
    have hq4 : q0 ^ 2 ≤ V₀ u ^ 4 := by
      have := quadSmoothCutoff_le_sq M (V₀ u); have := quadSmoothCutoff_nonneg M (V₀ u)
      nlinarith [sq_nonneg (V₀ u)]
    have hβ2 : β ^ 2 ≤ K_β ^ 2 * ((n : ℝ) ^ 3)⁻¹ := (sq_abs β ▸ (sq_le_sq₀ (abs_nonneg β)
      (by positivity)).mpr hβb).trans_eq (by rw [mul_pow, inv_pow, mul_pow, sq_sqrt hnp.le]; ring)
    have halg : R_n u ^ 2 ≤ 2 * (c_x ^ 2 * q0 ^ 2) + 4 * β ^ 2 * (c1 ^ 2 + c2 ^ 2) := by
      change (c_x * q0 + β * (c1 + c2)) ^ 2 ≤ _
      nlinarith [sq_nonneg (c_x * q0 - β * (c1 + c2)), sq_nonneg (c1 - c2)]
    have hq_t : 2 * (c_x ^ 2 * q0 ^ 2) ≤ A_d * V₀ u ^ 4 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul hx2 hq4 (sq_nonneg _) (by positivity))
        zero_le_two).trans_eq (by dsimp [A_d]; ring)
    have hc_t : 4 * β ^ 2 * (c1 ^ 2 + c2 ^ 2) ≤ B_d * (V₁ u ^ 4 + V₂ u ^ 4 + 2) := (mul_le_mul
      (mul_le_mul_of_nonneg_left hβ2 (by norm_num : (0 : ℝ) ≤ 4)) (add_le_add
        (sq_cubicDomSmoothCutoff_le hM1 (V₁ u)) (sq_cubicDomSmoothCutoff_le hM1 (V₂ u)))
      (by positivity) (by positivity)).trans_eq (by
        dsimp [B_d, M]; rw [div_pow, sq_sqrt hnp.le]; field_simp [hnp.ne']; ring)
    dsimp only [dom]; linarith [halg, hq_t, hc_t]
  have hiA : Integrable (fun u ↦ A_d * V₀ u ^ 4) P := hV₀.1.const_mul A_d
  have hi1 : Integrable (fun u ↦ V₁ u ^ 4) P := hV₁.1
  have hi2 : Integrable (fun u ↦ V₂ u ^ 4) P := hV₂.1
  have hi12 : Integrable (fun u ↦ V₁ u ^ 4 + V₂ u ^ 4) P := hi1.add hi2
  have hiB : Integrable (fun u ↦ B_d * (V₁ u ^ 4 + V₂ u ^ 4 + 2)) P :=
    (hi12.add (integrable_const 2)).const_mul B_d
  have hR2i : Integrable (fun u ↦ R_n u ^ 2) P := (hiA.add hiB).mono'
    (hRa.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hRn_pt u)
  refine ⟨hRa, hR2i, (integral_mono hR2i (hiA.add hiB) hRn_pt).trans ?_⟩
  change ∫ u, A_d * V₀ u ^ 4 + B_d * (V₁ u ^ 4 + V₂ u ^ 4 + 2) ∂P ≤ _
  rw [integral_add hiA hiB, integral_const_mul, integral_const_mul, integral_add hi12
    (integrable_const 2), integral_add hi1 hi2, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have ht1 := mul_le_mul_of_nonneg_left hV₀.2 (by dsimp [A_d]; positivity : 0 ≤ A_d)
  have ht2 := mul_le_mul_of_nonneg_left (show (∫ u, V₁ u ^ 4 ∂P) + (∫ u, V₂ u ^ 4 ∂P) + 2 ≤
      2 * (C₄ + 1) by linarith [hV₁.2, hV₂.2]) (by dsimp [B_d]; positivity : 0 ≤ B_d)
  dsimp only [A_d, B_d, V₀, V₁, V₂] at ht1 ht2 ⊢; exact (add_le_add ht1 ht2).trans_eq (by ring)

/-- Low-frequency characteristic-function remainder bound for `studentizedSmoothShift`:
for every `R > 0`, `K_β > 0`, and `C₁ > 0`, there exist `N₀ ≥ 16` and `B > 0` such that for all
`n ≥ N₀`, `x ∈ [0, R]`, and `|β| ≤ K_β * n ^ (-3/2)`, the characteristic function of
`studentizedSmoothShift Y n x β` matches the quadratic-expanded linear characteristic integral
up to `O(n ^ (-3/2))` after integrating against `dt / t` over `(0, C₁ √(log n)]`. -/
theorem integral_Ioc_lowFreq_studentizedSmoothShift_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_indep : iIndepFun Y P) (hident : ∀ i : ℕ, IdentDistrib (Y i) (Y 0) P P)
    (hY8 : MemLp (Y 0) 8 P) (hmean : ∫ u, Y 0 u ∂P = 0) (hmean2 : ∫ u, Y 0 u ^ 2 ∂P = 1)
    (hcramer : HasBivariateCramerCondition P (Y 0) (fun u ↦ Y 0 u ^ 2 - 1))
    {R K_β C₁ : ℝ} (hR : 0 < R) (hK_β : 0 < K_β) (hC₁ : 0 < C₁) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∃ B > 0, ∀ n : ℕ, N₀ ≤ n → ∀ x ∈ Set.Icc 0 R, ∀ β : ℝ,
      |β| ≤ K_β * (n : ℝ) ^ (-(3 / 2 : ℝ)) →
      let L_full := fun u : Ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n,
        (-Real.sqrt (1 + x ^ 2 / (n : ℝ)) * Y i u -
          (x / (2 * Real.sqrt (n : ℝ))) * (Y i u ^ 2 - 1))
      let V_full := fun u : Ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (Y i u ^ 2 - 1)
      IntegrableOn (fun t : ℝ ↦
          ‖charFun (P.map (studentizedSmoothShift Y n x β)) t -
            ∫ u, Complex.exp (Complex.I * (t : ℂ) * (L_full u : ℂ)) *
              (1 + Complex.I * (t : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ) *
                ((V_full u : ℝ) : ℂ) ^ 2) ∂P‖ / t)
        (Set.Ioc 0 (C₁ * Real.sqrt (Real.log (n : ℝ)))) ∧
      ∫ t in Set.Ioc 0 (C₁ * Real.sqrt (Real.log (n : ℝ))),
        ‖charFun (P.map (studentizedSmoothShift Y n x β)) t -
          ∫ u, Complex.exp (Complex.I * (t : ℂ) * (L_full u : ℂ)) *
            (1 + Complex.I * (t : ℂ) * ((x / (8 * (n : ℝ)) : ℝ) : ℂ) *
              ((V_full u : ℝ) : ℂ) ^ 2) ∂P‖ / t ≤
        B * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hYa (i : ℕ) : AEMeasurable (Y i) P := (hident i).aestronglyMeasurable_fst.aemeasurable
  obtain ⟨δ, hδ, c₀, hc₀, _, _, _, hdecay⟩ :=
    bivariate_cramer_charFun_decay (hY8.mono_exponent (by norm_num)) hmean hmean2 hcramer
  obtain ⟨C₄, hC₄, hm4⟩ := exists_sq_centered_fourth_moment_bound hY_indep hident hY8 hmean2
  obtain ⟨N₀, hN₀, hlog⟩ := exists_lowFreq_log_bound hδ hR hC₁
  let C_R := 2 * ((R / 8) ^ 2 * C₄ + 5 * K_β ^ 2 * (C₄ + 1)); let C_cut := 2 * (C₄ + 1)
  let B := C_R * C₁ ^ 2 / 4 + R * C₄ * C₁ / 2 + 2 * K_β * C_cut * (√(Real.pi / (c₀ / 3)) / 2) + 1
  refine ⟨N₀, hN₀, B, by dsimp only [B, C_R, C_cut]; positivity, fun n hn x hx β hβ ↦ ?_⟩
  dsimp only; have hn16 := hN₀.trans hn; have hn_pos : (0 : ℝ) < n := by positivity
  have hMp : 0 < sqrt (n : ℝ) / 4 := by positivity
  let m := n / 2; let M := sqrt (n : ℝ) / 4; let c_q := x / (8 * (n : ℝ))
  let S₀ := Finset.range n; let S₁ := Finset.range m; let S₂ := Finset.Ico m n
  let V₀ := shiftQuad Y n S₀; let V₁ := shiftQuad Y n S₁; let V₂ := shiftQuad Y n S₂
  let L_full : Ω → ℝ := fun u ↦ (sqrt (n : ℝ))⁻¹ * ∑ i ∈ S₀,
    (-sqrt (1 + x ^ 2 / (n : ℝ)) * Y i u - (x / (2 * sqrt (n : ℝ))) * (Y i u ^ 2 - 1))
  have hβ_b : |β| ≤ K_β * ((n : ℝ) * sqrt n)⁻¹ := rpow_neg_three_halves_eq hn_pos.le ▸ hβ
  obtain ⟨hlog_le, hlog_lt⟩ := hlog n hn
  have hV₀_4 := hm4 n S₀ (by omega) (by rw [Finset.card_range])
  have hV₁_4 := hm4 n S₁ (by omega) (Finset.card_range _ ▸ Nat.div_le_self n 2)
  have hV₂_4 := hm4 n S₂ (by omega) (Nat.card_Ico _ _ ▸ Nat.sub_le n m)
  have hV₀_2 := (integrable_lower_powers_of_pow_four (aemeasurable_shiftQuad hYa n S₀) hV₀_4.1).2.1
  have hLa : AEMeasurable L_full P := (Finset.aemeasurable_fun_sum _ fun i _ ↦
    ((hYa i).const_mul _).sub (((hYa i).pow_const 2).sub_const 1 |>.const_mul _)).const_mul _
  let R_n : Ω → ℝ := fun u ↦ c_q * quadSmoothCutoff M (V₀ u) +
    β * (cubicDomSmoothCutoff M (V₁ u) + cubicDomSmoothCutoff M (V₂ u))
  obtain ⟨hRa, hR2i, hR2b⟩ :=
    lowFreq_remainder_sq_bound hYa hn16 hR hK_β hx hβ_b fun S hS ↦ hm4 n S (by omega) hS
  have hsh (u : Ω) : studentizedSmoothShift Y n x β u = L_full u + R_n u := by
    change shiftLin Y n x _ u + shiftLin Y n x _ u + c_q * quadSmoothCutoff M (V₁ u + V₂ u) +
      β * (cubicDomSmoothCutoff M (V₁ u) + cubicDomSmoothCutoff M (V₂ u)) = _
    dsimp only [R_n, V₀, V₁, V₂, S₀, S₁, S₂]; rw [shiftLin_split, shiftQuad_split]; ring
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    not_le_of_gt (Finset.mem_range.mp h1) (Finset.mem_Ico.mp h2).1
  have hc_c := (contDiff_cubicDomSmoothCutoff hMp.ne' (k := 0)).continuous
  have hq_c := (contDiff_quadSmoothCutoff hMp.ne' (k := 0)).continuous
  have hc_nn : 0 ≤ c_q := div_nonneg hx.1 (by positivity)
  let a₁ := (C_R / 2) / (n : ℝ) ^ 2; let a₂ := (R * C₄ / 2) / (n : ℝ) ^ 2
  let a₃ := 2 * K_β * C_cut * ((n : ℝ) * sqrt (n : ℝ))⁻¹
  have hpt (t : ℝ) (htp : 0 < t) (ht_le : t ≤ C₁ * sqrt (log (n : ℝ))) :
      ‖charFun (P.map (studentizedSmoothShift Y n x β)) t -
        ∫ u, Complex.exp (I * (t : ℂ) * (L_full u : ℂ)) * (1 + I * (t : ℂ) * (c_q : ℂ) *
          ((V₀ u : ℝ) : ℂ) ^ 2) ∂P‖ / t ≤ a₁ * t + a₂ + a₃ * exp (-(c₀ / 3) * t ^ 2) := by
    rw [charFun_apply_real, integral_map (aemeasurable_studentizedSmoothShift hYa n x β)
      (by fun_prop : Measurable fun y : ℝ ↦ Complex.exp (↑t * ↑y * I)).aestronglyMeasurable]
    let E_L (u : Ω) : ℂ := Complex.exp (I * ↑t * ↑(L_full u))
    let f1 (u : Ω) : ℂ := E_L u * (Complex.exp (I * ↑t * ↑(R_n u)) - 1 - I * ↑t * ↑(R_n u))
    let f2 (u : Ω) : ℂ := E_L u * (I * ↑t * ↑c_q * ↑(quadSmoothCutoff M (V₀ u) - V₀ u ^ 2))
    let g_blk (A B : Finset ℕ) (u : Ω) : ℂ := I * ↑t * ↑β * ((Complex.exp
      (I * ↑t * ↑(shiftLin Y n x A u)) * ↑(cubicDomSmoothCutoff M (shiftQuad Y n A u))) *
      Complex.exp (I * ↑t * ↑(shiftLin Y n x B u)))
    have hf1_b (u : Ω) : ‖f1 u‖ ≤ (t ^ 2 / 2) * R_n u ^ 2 := by
      dsimp only [f1]; rw [norm_mul, norm_cexp_I_mul, one_mul]
      exact norm_cexp_I_mul_sub_one_sub_I_mul_le t (R_n u)
    have hf2_b (u : Ω) : ‖f2 u‖ ≤ (t * c_q / (4 * M ^ 2)) * V₀ u ^ 4 := by
      simp only [f2, E_L, norm_mul, norm_cexp_I_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, one_mul, abs_of_pos htp]
      rw [abs_of_nonneg (show 0 ≤ c_q from hc_nn)]
      exact (mul_le_mul_of_nonneg_left (abs_quadSmoothCutoff_sub_sq_le hMp)
        (mul_nonneg htp.le hc_nn)).trans_eq (by ring)
    have hf1_int : Integrable f1 P := (hR2i.const_mul (t ^ 2 / 2)).mono' (aesm_comp₂
      (h := fun l r ↦ Complex.exp (I * ↑t * ↑l) * (Complex.exp (I * ↑t * ↑r) - 1 - I * ↑t * ↑r))
      hLa hRa (by fun_prop)) (ae_of_all _ hf1_b)
    have hf2_int : Integrable f2 P := (hV₀_4.1.const_mul _).mono' (aesm_comp₂
      (h := fun l q ↦ Complex.exp (I * ↑t * ↑l) * (I * ↑t * ↑c_q * ↑(quadSmoothCutoff M q - q ^ 2)))
      hLa (aemeasurable_shiftQuad hYa n S₀) (by fun_prop)) (ae_of_all _ hf2_b)
    have hg_int (A B : Finset ℕ) (hV : Integrable (fun u ↦ shiftQuad Y n A u ^ 4) P) :
        Integrable (g_blk A B) P := (((hV.add (integrable_const 1)).const_mul 2).const_mul
      (t * |β|)).mono' (((aesm_comp₂ (h := fun l q : ℝ ↦
          Complex.exp (I * ↑t * ↑l) * ↑(cubicDomSmoothCutoff M q))
        (aemeasurable_shiftLin hYa n x A) (aemeasurable_shiftQuad hYa n A)
        (by fun_prop)).mul
        (aesm_cexp_I_mul (aemeasurable_shiftLin hYa n x B) t)).const_mul _) (ae_of_all _ fun u ↦ by
      simp only [g_blk, norm_mul, norm_cexp_I_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, one_mul, mul_one, Pi.add_apply, abs_of_pos htp,
        abs_of_nonneg (cubicDomSmoothCutoff_nonneg M _)]
      exact (mul_le_mul_of_nonneg_left (cubicDomSmoothCutoff_le M _) (by positivity)).trans_eq
        (by ring))
    have hsplit : (fun u ↦ Complex.exp ((t : ℂ) * ↑(studentizedSmoothShift Y n x β u) * I) -
        E_L u * (1 + I * ↑t * ↑c_q * (↑(V₀ u) : ℂ) ^ 2)) =
        fun u ↦ ((f1 u + f2 u) + g_blk S₁ S₂ u) + g_blk S₂ S₁ u := funext fun u ↦ by
      have hEL : E_L u = Complex.exp (I * ↑t * ↑(shiftLin Y n x S₁ u)) *
          Complex.exp (I * ↑t * ↑(shiftLin Y n x S₂ u)) := by
        have h1 := congrArg (fun r : ℝ ↦ (r : ℂ)) (shiftLin_split Y n x u)
        dsimp only [E_L, L_full, S₀, S₁, S₂]; rw [← Complex.exp_add]; congr 1
        rw [Complex.ofReal_add] at h1; rw [← h1]; ring
      rw [show Complex.exp ((t : ℂ) * ↑(studentizedSmoothShift Y n x β u) * I) =
          E_L u * Complex.exp (I * ↑t * ↑(R_n u)) by
        rw [hsh]; dsimp only [E_L]; rw [← Complex.exp_add]; congr 1; push_cast; ring]
      dsimp only [f1, f2, g_blk, R_n, V₀, V₁, V₂]; rw [hEL]; push_cast; ring
    have hE_int : Integrable (fun u ↦
        Complex.exp ((t : ℂ) * ↑(studentizedSmoothShift Y n x β u) * I)) P :=
      (integrable_cexp_I_mul (aemeasurable_studentizedSmoothShift hYa n x β) t).congr
        (ae_of_all _ fun _ ↦ congrArg Complex.exp (by ring))
    have hLq_int : Integrable (fun u ↦ E_L u * (1 + I * ↑t * ↑c_q * (↑(V₀ u) : ℂ) ^ 2)) P :=
      ((integrable_const 1).add (hV₀_2.const_mul (t * c_q))).mono' (aesm_comp₂
        (h := fun l q : ℝ ↦ Complex.exp (I * ↑t * ↑l) * (1 + I * ↑t * ↑c_q * (↑q : ℂ) ^ 2))
        hLa (aemeasurable_shiftQuad hYa n S₀) (by fun_prop))
        (ae_of_all _ fun u ↦ by
          rw [norm_mul, norm_cexp_I_mul, one_mul]; refine (norm_add_le _ _).trans ?_
          simp only [Pi.add_apply, norm_one, add_le_add_iff_left, norm_mul, norm_pow,
            Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, sq_abs, abs_of_pos htp,
            abs_of_nonneg (show 0 ≤ c_q from hc_nn)]; rfl)
    have hf12 : Integrable (fun u ↦ f1 u + f2 u) P := hf1_int.add hf2_int
    have hg1 := hg_int S₁ S₂ hV₁_4.1; have hg2 := hg_int S₂ S₁ hV₂_4.1
    have hf12g : Integrable (fun u ↦ (f1 u + f2 u) + g_blk S₁ S₂ u) P := hf12.add hg1
    rw [← integral_sub hE_int hLq_int, hsplit, integral_add hf12g hg2, integral_add hf12 hg1,
      integral_add hf1_int hf2_int]
    have hb_f1 : ‖∫ u, f1 u ∂P‖ ≤ t * (a₁ * t) := ((norm_integral_le_integral_norm _).trans
      (integral_mono hf1_int.norm (hR2i.const_mul (t ^ 2 / 2)) hf1_b)).trans (by
        rw [integral_const_mul]
        exact (mul_le_mul_of_nonneg_left hR2b (by positivity)).trans_eq (by dsimp [a₁]; ring))
    have hb_f2 : ‖∫ u, f2 u ∂P‖ ≤ t * a₂ := by
      refine (norm_integral_le_integral_norm _).trans ((integral_mono hf2_int.norm
        (hV₀_4.1.const_mul (t * c_q / (4 * M ^ 2))) hf2_b).trans ?_)
      have hc : t * c_q / (4 * M ^ 2) ≤ t * (R / (2 * (n : ℝ) ^ 2)) := by
        rw [show 4 * M ^ 2 = (n : ℝ) / 4 by dsimp [M]; rw [div_pow, sq_sqrt hn_pos.le]; ring,
          show t * c_q / ((n : ℝ) / 4) = t * (x / (2 * (n : ℝ) ^ 2)) by
            dsimp [c_q]; field_simp [hn_pos.ne']; ring]; gcongr; exact hx.2
      rw [integral_const_mul]; exact (mul_le_mul hc hV₀_4.2 (integral_nonneg fun _ ↦ by positivity)
        (by positivity)).trans_eq (by dsimp [a₂]; ring)
    have ht_lt : (t ^ 2 / (n : ℝ)) * (1 + 5 * x ^ 2 / (4 * (n : ℝ))) < δ ^ 2 := by
      have hfac : 1 + 5 * x ^ 2 / (4 * (n : ℝ)) ≤ 1 + 2 * R ^ 2 := by
        have hx2 := (sq_le_sq₀ hx.1 hR.le).mpr hx.2; rw [add_le_add_iff_left, div_le_iff₀
          (by positivity)]; nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n),
            sq_nonneg R]
      exact ((mul_le_mul (div_le_div_of_nonneg_right ((sq_le_sq₀ htp.le (by positivity)).mpr
        ht_le) hn_pos.le) hfac (by positivity) (by positivity)).trans_eq (by ring)).trans_lt hlog_lt
    have hb_blk {A B : Finset ℕ} (hd : Disjoint A B) (hB : n ≤ 3 * B.card)
        (hV : Integrable (fun u ↦ shiftQuad Y n A u ^ 4) P ∧ ∫ u, shiftQuad Y n A u ^ 4 ∂P ≤ C₄) :
        ‖∫ u, g_blk A B u ∂P‖ ≤ t * ((a₃ / 2) * exp (-(c₀ / 3) * t ^ 2)) := by
      simp only [g_blk, integral_const_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, one_mul, abs_of_pos htp]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hβ_b htp.le)
        (norm_integral_cexp_block_mul_cutoff_le hY_indep hident hYa hc₀ hC₄
          (fun s₁ s₂ hs ↦ (hdecay s₁ s₂).1 hs) hn_pos hd hB hV hMp.ne' ht_lt)
        (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [a₃, C_cut]; ring)
    rw [div_le_iff₀ htp, mul_comm]
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hb_f1 hb_f2))
      (hb_blk hdisj (by rw [Nat.card_Ico]; dsimp [m]; omega) hV₁_4)))
      (hb_blk hdisj.symm (by rw [Finset.card_range]; dsimp [m]; omega) hV₂_4))).trans_eq (by ring)
  let T_n := C₁ * sqrt (log (n : ℝ))
  have ⟨hdom, hdom_le⟩ := integral_Ioc_lin_const_gauss_le (a₁ := a₁) (a₂ := a₂)
    (by positivity : 0 ≤ T_n) (by dsimp [a₃, C_cut]; positivity : 0 ≤ a₃)
    (by positivity : 0 < c₀ / 3)
  have ⟨hint, hle⟩ := integrableOn_Ioc_nonneg_mono
    ((continuous_charFun.sub (continuous_integral_cexp_quad hLa
      (aemeasurable_shiftQuad hYa n _) hV₀_2 c_q)).norm.continuousOn.div
      continuous_id.continuousOn fun _ ht ↦ ht.1.ne')
    (fun _ ht ↦ div_nonneg (norm_nonneg _) ht.1.le) hdom hpt
  refine ⟨hint, (hle.trans hdom_le).trans ?_⟩; rw [rpow_neg_three_halves_eq hn_pos.le]
  have hTn_sq : T_n ^ 2 ≤ C₁ ^ 2 * sqrt (n : ℝ) := by
    dsimp [T_n]; rw [mul_pow, sq_sqrt (log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))]; gcongr
  have hTn_le : T_n ≤ C₁ * sqrt (n : ℝ) := mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (hlog_le.trans (sqrt_le_self_nat (by omega : 1 ≤ n)))) hC₁.le
  have hs : sqrt (n : ℝ) / (n : ℝ) ^ 2 = ((n : ℝ) * sqrt (n : ℝ))⁻¹ := by
    have hsp := (sqrt_pos.mpr hn_pos).ne'
    field_simp [hn_pos.ne', hsp]; linarith [sq_sqrt hn_pos.le]
  have hb1 : a₁ * (T_n ^ 2 / 2) ≤ (C_R * C₁ ^ 2 / 4) * ((n : ℝ) * sqrt n)⁻¹ :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hTn_sq zero_le_two)
      (by dsimp [a₁, C_R]; positivity : 0 ≤ a₁)).trans_eq (by dsimp [a₁]; rw [← hs]; ring)
  have hb2 : a₂ * T_n ≤ (R * C₄ * C₁ / 2) * ((n : ℝ) * sqrt n)⁻¹ :=
    (mul_le_mul_of_nonneg_left hTn_le (by dsimp [a₂]; positivity : 0 ≤ a₂)).trans_eq
      (by dsimp [a₂]; rw [← hs]; ring)
  have hb3 : a₃ * (sqrt (Real.pi / (c₀ / 3)) / 2) =
      (2 * K_β * C_cut * (sqrt (Real.pi / (c₀ / 3)) / 2)) * ((n : ℝ) * sqrt n)⁻¹ := by
    dsimp [a₃]; ring
  dsimp only [B]; linarith [show (0 : ℝ) ≤ 1 * ((n : ℝ) * sqrt (n : ℝ))⁻¹ by positivity]

private lemma norm_integral_mul_one_add_fourier_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {w g : ℝ → ℂ} (hw : Integrable w)
    (hrep : ∀ v : ℝ, g v = ∫ u : ℝ, w u * Complex.exp (I * ↑u * ↑v)) {Ψ : Ω → ℂ}
    (hΨm : AEStronglyMeasurable Ψ P) (hΨ1 : ∀ x, ‖Ψ x‖ ≤ 1) {V : Ω → ℝ} (hV : AEMeasurable V P)
    {B : ℝ} (hΨb : ∀ u : ℝ, ‖∫ x, Ψ x * Complex.exp (I * ↑u * ↑(V x)) ∂P‖ ≤ B) :
    ‖∫ x, Ψ x * (1 + g (V x)) ∂P‖ ≤ (1 + ∫ u : ℝ, ‖w u‖) * B := by
  have hg_c : Continuous g := funext hrep ▸ continuous_of_dominated (bound := fun u ↦ ‖w u‖)
    (fun _ ↦ hw.aestronglyMeasurable.mul (by fun_prop)) (fun _ ↦ ae_of_all _ fun _ ↦ by
      simp [norm_cexp_I_mul]) hw.norm (ae_of_all _ fun _ ↦ by fun_prop)
  have hΨg : Integrable (fun x ↦ Ψ x * g (V x)) P := (integrable_const (∫ u, ‖w u‖)).mono'
    (hΨm.mul (aesm_comp hV hg_c)) (ae_of_all _ fun x ↦ (norm_mul _ _).trans_le <| by
      rw [hrep (V x)]; exact (mul_le_of_le_one_left (norm_nonneg _) (hΨ1 x)).trans
        ((norm_integral_le_integral_norm _).trans_eq <| by simp [norm_cexp_I_mul]))
  have hp : Integrable (Function.uncurry fun x u ↦ w u * (Ψ x * Complex.exp (I * ↑u * ↑(V x))))
      (P.prod volume) := (hw.norm.comp_snd P).mono' (hw.aestronglyMeasurable.comp_snd.mul
    (hΨm.comp_fst.mul (aesm_comp₂ (h := fun a b ↦ Complex.exp (I * ↑a * ↑b))
      measurable_snd.aemeasurable hV.comp_fst (by fun_prop)))) (ae_of_all _ fun p ↦ by
    rw [Function.uncurry_apply_pair, norm_mul, norm_mul, norm_cexp_I_mul, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (hΨ1 p.1))
  have hswap : ∫ x, Ψ x * g (V x) ∂P = ∫ u, w u * ∫ x, Ψ x * Complex.exp (I * ↑u * ↑(V x)) ∂P :=
    (integral_congr_ae (ae_of_all _ fun x ↦ by
      rw [hrep (V x), ← integral_const_mul]; simp_rw [mul_left_comm (w _)])).trans
      ((integral_integral_swap hp).trans <| by simp_rw [integral_const_mul])
  simp_rw [mul_add, mul_one]
  rw [integral_add ((integrable_const 1).mono' hΨm (ae_of_all _ hΨ1)) hΨg, hswap]
  refine (norm_add_le _ _).trans ((add_le_add (by simpa using hΨb 0)
    ((norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦
      norm_nonneg _) (hw.norm.mul_const B) (ae_of_all _ fun u ↦ (norm_mul _ _).trans_le <|
      mul_le_mul_of_nonneg_left (hΨb u) (norm_nonneg _))).trans_eq (integral_mul_const _ _)))
    ).trans_eq (by ring))

private lemma exists_highFreq_poly_decay_bound {K₀ K₁ R K_β c₀ ρ : ℝ} (hK₀ : 0 < K₀)
    (hK₁ : 0 < K₁) (hR : 0 < R) (hK_β : 0 < K_β) (hc₀ : 0 < c₀) (hρ_lt : ρ < 1) (hρ0 : 0 ≤ ρ) :
    ∃ C₁ ≥ 1, ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∃ B > 0, ∀ n : ℕ, N₀ ≤ n → ∀ t : ℝ,
      C₁ * sqrt (log (n : ℝ)) < t → t ≤ (n : ℝ) * sqrt (n : ℝ) →
      ∀ α_t β_t : ℝ, |α_t| ≤ R * (n : ℝ) → |β_t| ≤ K_β →
      (1 + K₀ * (1 + |α_t| ^ 2) * (sqrt (n : ℝ) / 4) ^ 3) *
        (1 + K₁ * (1 + |β_t| ^ 2) * (sqrt (n : ℝ) / 4) ^ 7) ^ 2 * (exp (-c₀ * t ^ 2) + ρ ^ n) ≤
        B * ((n : ℝ) * sqrt (n : ℝ))⁻¹ * ((n : ℝ) * sqrt (n : ℝ))⁻¹ := by
  let C₁ := sqrt (16 / c₀) + 1; have hC₁ : 1 ≤ C₁ := by linarith [sqrt_nonneg (16 / c₀)]
  have h16 : c₀ * (sqrt (16 / c₀)) ^ 2 = 16 := by
    rw [sq_sqrt (by positivity), mul_div_cancel₀ _ hc₀.ne']
  have hC₁s : 16 ≤ c₀ * C₁ ^ 2 := by
    have hnn := mul_nonneg hc₀.le (sqrt_nonneg (16 / c₀))
    dsimp [C₁]; nlinarith [h16, hnn]
  obtain ⟨N_ρ, hN_ρ⟩ : ∃ N_ρ : ℕ, ∀ n : ℕ, N_ρ ≤ n → ((n : ℝ) ^ 15) * ρ ^ n ≤ 1 := by
    rcases eq_or_lt_of_le hρ0 with rfl | hρp
    · exact ⟨1, fun n hn ↦ by rw [zero_pow (by omega : n ≠ 0), mul_zero]; exact zero_le_one⟩
    · obtain ⟨X, hX⟩ := eventually_atTop.mp
        ((isLittleO_pow_exp_pos_mul_atTop 15 (neg_pos.mpr (log_neg hρp hρ_lt))).bound one_pos)
      refine ⟨max 1 (Nat.ceil X + 1), fun n hn ↦ ?_⟩
      have hb := hX n ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil X ≤ n)))
      rw [Real.norm_of_nonneg (by positivity), one_mul, Real.norm_of_nonneg (exp_nonneg _)] at hb
      rwa [show ρ ^ n = (exp (-log ρ * n))⁻¹ by rw [← exp_neg,
        show -(-log ρ * n) = n * log ρ by ring, exp_nat_mul, exp_log hρp],
        ← div_eq_mul_inv, div_le_one (exp_pos _)]
  let C_p := (1 + K₀ * (1 + R ^ 2)) * (1 + K₁ * (1 + K_β ^ 2)) ^ 2
  refine ⟨C₁, hC₁, max 16 N_ρ, le_max_left _ _, 2 * C_p + 1, by dsimp [C_p]; positivity,
    fun n hn t ht _ α_t β_t hα hβ ↦ ?_⟩
  have hn16 := (le_max_left 16 N_ρ).trans hn; have hnp : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hsq := sq_sqrt hnp.le; have hl1 := one_le_log_of_sixteen_le hn16
  have htp : 0 < t := lt_of_lt_of_le (mul_pos (by positivity) (sqrt_pos.mpr (by linarith))) ht.le
  let m := sqrt n / 4
  have hM (k : ℕ) : m ^ (2 * k + 1) ≤ (n : ℝ) ^ (k + 1) := by
    have := sqrt_le_self_nat (by omega : 1 ≤ n); rw [div_pow]
    exact (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans
      (by rw [pow_succ, pow_mul, hsq, pow_succ]; gcongr)
  have h2n := one_le_pow₀ hn1 (n := 2); have h4n := one_le_pow₀ hn1 (n := 4)
  have ha2 := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hR.le hnp.le)).mpr hα
  have hb2 := (sq_le_sq₀ (abs_nonneg _) hK_β.le).mpr hβ
  have hW0 : K₀ * (1 + |α_t| ^ 2) * m ^ 3 ≤ K₀ * (1 + R ^ 2) * (n : ℝ) ^ 4 := (mul_le_mul
    (mul_le_mul_of_nonneg_left (by nlinarith : 1 + |α_t| ^ 2 ≤ (1 + R ^ 2) * (n : ℝ) ^ 2) hK₀.le)
    (hM 1) (by positivity) (by positivity)).trans_eq (by ring)
  have hW1 : K₁ * (1 + |β_t| ^ 2) * m ^ 7 ≤ K₁ * (1 + K_β ^ 2) * (n : ℝ) ^ 4 := (mul_le_mul
    (mul_le_mul_of_nonneg_left (by linarith : 1 + |β_t| ^ 2 ≤ 1 + K_β ^ 2) hK₁.le) (hM 3)
    (by positivity) (by positivity)).trans_eq (by ring)
  have hpoly : (1 + K₀ * (1 + |α_t| ^ 2) * m ^ 3) * (1 + K₁ * (1 + |β_t| ^ 2) * m ^ 7) ^ 2 ≤
      C_p * (n : ℝ) ^ 12 := (mul_le_mul (by nlinarith : _ ≤ (1 + K₀ * (1 + R ^ 2)) * (n : ℝ) ^ 4)
    ((sq_le_sq₀ (by positivity) (by positivity)).mpr
      (by nlinarith : _ ≤ (1 + K₁ * (1 + K_β ^ 2)) * (n : ℝ) ^ 4))
    (sq_nonneg _) (by positivity)).trans_eq (by dsimp [C_p]; ring)
  have h1 : C₁ ^ 2 * log n ≤ t ^ 2 := by
    have ht' := (sq_le_sq₀ (by positivity) htp.le).mpr ht.le
    rwa [mul_pow, sq_sqrt (by linarith)] at ht'
  have hmul : 16 * log n ≤ c₀ * t ^ 2 :=
    (mul_le_mul_of_nonneg_right hC₁s (by linarith : 0 ≤ log n)).trans
      (by nlinarith [hc₀.le, h1])
  have hexp : exp (-c₀ * t ^ 2) ≤ ((n : ℝ) ^ 15)⁻¹ :=
    (exp_le_exp.mpr (by linarith : -c₀ * t ^ 2 ≤ -16 * log n)).trans (by
      rw [show (-16 * log n : ℝ) = log (((n : ℝ) ^ 16)⁻¹) by rw [log_inv, log_pow]; ring,
        exp_log (inv_pos.mpr (pow_pos hnp 16)), inv_le_inv₀ (pow_pos hnp 16) (pow_pos hnp 15)]
      exact pow_le_pow_right₀ hn1 (by omega))
  have hρ : ρ ^ n ≤ ((n : ℝ) ^ 15)⁻¹ := inv_eq_one_div ((n : ℝ) ^ 15) ▸ (le_div_iff₀
    (pow_pos hnp 15)).mpr (mul_comm (ρ ^ n) _ ▸ hN_ρ n ((le_max_right 16 N_ρ).trans hn))
  have h2 : ((n : ℝ) ^ 3)⁻¹ = ((n : ℝ) * sqrt n)⁻¹ * ((n : ℝ) * sqrt n)⁻¹ := by
    have hs := (sqrt_pos.mpr hnp).ne'; field_simp [hnp.ne', hs]; linarith [hsq]
  have hm : _ ≤ (2 * C_p) * ((n : ℝ) ^ 3)⁻¹ := (mul_le_mul hpoly (add_le_add hexp hρ)
    (by positivity) (by positivity)).trans_eq (by field_simp [hnp.ne']; ring)
  dsimp only [m] at hm
  rw [mul_assoc (2 * C_p + 1), ← h2]; linarith [show (0 : ℝ) ≤ ((n : ℝ) ^ 3)⁻¹ by positivity]

/-- High-frequency characteristic-function decay bound for `studentizedSmoothShift`. -/
theorem exists_highFreq_studentizedSmoothShift_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_indep : iIndepFun Y P) (hident : ∀ i : ℕ, IdentDistrib (Y i) (Y 0) P P)
    (hY8 : MemLp (Y 0) 8 P) (hmean : ∫ u, Y 0 u ∂P = 0) (hmean2 : ∫ u, Y 0 u ^ 2 ∂P = 1)
    (hcramer : HasBivariateCramerCondition P (Y 0) (fun u ↦ Y 0 u ^ 2 - 1))
    {R K_β : ℝ} (hR : 0 < R) (hK_β : 0 < K_β) :
    ∃ C₁ > 0, ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∃ B > 0, ∀ n : ℕ, N₀ ≤ n → ∀ x ∈ Set.Icc 0 R, ∀ β : ℝ,
      |β| ≤ K_β * (n : ℝ) ^ (-(3 / 2 : ℝ)) →
      IntegrableOn (fun t : ℝ ↦ ‖charFun (P.map (studentizedSmoothShift Y n x β)) t‖ / t)
        (Set.Ioc (C₁ * Real.sqrt (Real.log (n : ℝ))) ((n : ℝ) ^ (3 / 2 : ℝ))) ∧
      ∫ t in Set.Ioc (C₁ * Real.sqrt (Real.log (n : ℝ))) ((n : ℝ) ^ (3 / 2 : ℝ)),
        ‖charFun (P.map (studentizedSmoothShift Y n x β)) t‖ / t ≤
        B * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hYa (i : ℕ) : AEMeasurable (Y i) P := (hident i).aestronglyMeasurable_fst.aemeasurable
  obtain ⟨c₀, hc₀, ρ, hρ_lt, hρ0, hmax⟩ :=
    bivariate_cramer_charFun_max_bound (hY8.mono_exponent (by norm_num)) hmean hmean2 hcramer
  obtain ⟨K₀, hK₀, hfw0⟩ := exists_fourierWeight_bound_quadSmoothCutoff
  obtain ⟨K₁, hK₁, hfw1⟩ := exists_fourierWeight_bound_cubicDomSmoothCutoff
  obtain ⟨C₁, hC₁, N₀, hN₀, B, hB, hpoly⟩ :=
    exists_highFreq_poly_decay_bound hK₀ hK₁ hR hK_β hc₀ hρ_lt hρ0
  refine ⟨C₁, zero_lt_one.trans_le hC₁, N₀, hN₀, B, hB, fun n hn x hx β hβ ↦ ?_⟩
  have hn16 := hN₀.trans hn; have hnp : (0 : ℝ) < n := by positivity
  have hs := (sqrt_pos.mpr hnp).ne'; have hl1 := one_le_log_of_sixteen_le hn16
  let m := n / 2; let M := sqrt n / 4; let S₁ := Finset.range m; let S₂ := Finset.Ico m n
  let L₁ := shiftLin Y n x S₁; let L₂ := shiftLin Y n x S₂
  let V₁ := shiftQuad Y n S₁; let V₂ := shiftQuad Y n S₂
  have hM1 : 1 ≤ M := by
    dsimp only [M]; linarith [le_sqrt_of_sq_le (by norm_num; exact_mod_cast hn16 : (4 : ℝ) ^ 2 ≤ n)]
  have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * sqrt n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hnp, rpow_one, sqrt_eq_rpow]
  have hβb : |β| ≤ K_β * ((n : ℝ) * sqrt n)⁻¹ := rpow_neg_three_halves_eq hnp.le ▸ hβ
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    not_le_of_gt (Finset.mem_range.mp h1) (Finset.mem_Ico.mp h2).1
  have hcard : S₁.card + S₂.card = n := by rw [Finset.card_range, Nat.card_Ico]; dsimp [m]; omega
  have hLm := (aemeasurable_shiftLin hYa n x S₁).add (aemeasurable_shiftLin hYa n x S₂)
  have hV₁m := aemeasurable_shiftQuad hYa n S₁; have hV₂m := aemeasurable_shiftQuad hYa n S₂
  have hc_c := (contDiff_cubicDomSmoothCutoff (by positivity : M ≠ 0) (k := 0)).continuous
  let C_hi := B * ((n : ℝ) * sqrt n)⁻¹ * ((n : ℝ) * sqrt n)⁻¹
  have hpt (t : ℝ) (ht_lo : C₁ * sqrt (log n) < t) (ht_hi : t ≤ (n : ℝ) ^ (3 / 2 : ℝ)) :
      ‖charFun (P.map (studentizedSmoothShift Y n x β)) t‖ / t ≤ C_hi := by
    rw [hrpow] at ht_hi
    have ht1 : 1 ≤ t := by nlinarith [hC₁, le_sqrt_of_sq_le (by linarith : 1 ^ 2 ≤ log n)]
    have htp : 0 < t := zero_lt_one.trans_le ht1
    let α_t := t * (x / (8 * (n : ℝ))); let β_t := t * β
    obtain ⟨_, _, hw0_i, hg0_r, hw0_b⟩ := hfw0 M α_t hM1
    obtain ⟨_, _, hw1_i, hg1_r, hw1_b⟩ := hfw1 M β_t hM1
    let g₀ : ℝ → ℂ := fun v ↦ Complex.exp (I * ↑α_t * ↑(quadSmoothCutoff M v)) - 1
    let g₁ : ℝ → ℂ := fun v ↦ Complex.exp (I * ↑β_t * ↑(cubicDomSmoothCutoff M v)) - 1
    let Φ (u₀ u₁ u₂ : ℝ) (u : Ω) : ℂ :=
      Complex.exp (I * ↑(t * (L₁ u + L₂ u) + u₀ * (V₁ u + V₂ u) + u₁ * V₁ u + u₂ * V₂ u))
    have hΦm (u₀ u₁ u₂ : ℝ) : AEStronglyMeasurable (Φ u₀ u₁ u₂) P := aesm_comp
      ((((hLm.const_mul t).add ((hV₁m.add hV₂m).const_mul u₀)).add (hV₁m.const_mul u₁)).add
        (hV₂m.const_mul u₂)) (by fun_prop : Continuous fun z : ℝ ↦ Complex.exp (I * ↑z))
    have hg1_c : Continuous g₁ := by fun_prop
    have h1g1_1 (v : ℝ) : ‖1 + g₁ v‖ ≤ 1 := by dsimp [g₁]; rw [add_sub_cancel, norm_cexp_I_mul]
    have h1g1_m {V : Ω → ℝ} (hV : AEMeasurable V P) :
        AEStronglyMeasurable (fun u ↦ 1 + g₁ (V u)) P :=
      aestronglyMeasurable_const.add (aesm_comp hV hg1_c)
    have hstep0 (u₀ u₁ : ℝ) : ‖∫ u, Φ u₀ u₁ 0 u * (1 + g₁ (V₂ u)) ∂P‖ ≤
        (1 + ∫ u₂, ‖fourierWeight g₁ u₂‖) * (exp (-c₀ * t ^ 2) + ρ ^ n) :=
      norm_integral_mul_one_add_fourier_le (w := fourierWeight g₁) (g := g₁) hw1_i hg1_r
        (hΦm u₀ u₁ 0) (fun _ ↦ (norm_cexp_I _).le) hV₂m fun u₂ ↦
        (norm_integral_cexp_block_mul_le hY_indep hident hYa hc₀ hρ0 hmax (by omega) hdisj hcard
          x t u₀ u₁ u₂).trans_eq' (congrArg norm <| integral_congr_ae <| ae_of_all _ fun u ↦ by
            dsimp only [Φ, L₁, L₂, V₁, V₂]; rw [← Complex.exp_add]; congr 1; push_cast; ring)
    have hstep1 (u₀ : ℝ) : ‖∫ u, Φ u₀ 0 0 u * (1 + g₁ (V₁ u)) * (1 + g₁ (V₂ u)) ∂P‖ ≤
        (1 + ∫ u₁, ‖fourierWeight g₁ u₁‖) ^ 2 * (exp (-c₀ * t ^ 2) + ρ ^ n) := by
      simp_rw [mul_right_comm (Φ u₀ 0 0 _) (1 + g₁ (V₁ _))]
      exact (norm_integral_mul_one_add_fourier_le (w := fourierWeight g₁) (g := g₁) hw1_i hg1_r
        ((hΦm u₀ 0 0).mul (h1g1_m hV₂m)) (fun u ↦ (norm_mul _ _).trans_le ((mul_le_of_le_one_right
          (norm_nonneg _) (h1g1_1 (V₂ u))).trans (norm_cexp_I _).le)) hV₁m fun u₁ ↦
        (hstep0 u₀ u₁).trans_eq' (congrArg norm <| integral_congr_ae <| ae_of_all _ fun u ↦ by
          simp only [Pi.mul_apply]; rw [mul_right_comm (Φ u₀ 0 0 u)]; congr 1
          dsimp only [Φ]; rw [← Complex.exp_add]; congr 1; push_cast; ring)).trans_eq (by ring)
    rw [charFun_apply_real, integral_map (aemeasurable_studentizedSmoothShift hYa n x β)
      (by fun_prop : Measurable fun y : ℝ ↦ Complex.exp (↑t * ↑y * I)).aestronglyMeasurable]
    have hcf_eq (u : Ω) : Complex.exp ((t : ℂ) * (studentizedSmoothShift Y n x β u : ℂ) * I) =
        Φ 0 0 0 u * (1 + g₁ (V₁ u)) * (1 + g₁ (V₂ u)) * (1 + g₀ (V₁ u + V₂ u)) := by
      dsimp only [studentizedSmoothShift, Φ, g₀, g₁, α_t, β_t, L₁, L₂, V₁, V₂, S₁, S₂, shiftLin,
        shiftQuad]; rw [add_sub_cancel, add_sub_cancel, add_sub_cancel, ← Complex.exp_add,
        ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have hnorm_cf : ‖∫ u, Complex.exp ((t : ℂ) * (studentizedSmoothShift Y n x β u : ℂ) * I) ∂P‖ ≤
        (1 + ∫ u₀, ‖fourierWeight g₀ u₀‖) * (1 + ∫ u₁, ‖fourierWeight g₁ u₁‖) ^ 2 *
          (exp (-c₀ * t ^ 2) + ρ ^ n) := by
      rw [integral_congr_ae (ae_of_all _ hcf_eq)]
      exact (norm_integral_mul_one_add_fourier_le (w := fourierWeight g₀) (g := g₀) hw0_i hg0_r
        (((hΦm 0 0 0).mul (h1g1_m hV₁m)).mul (h1g1_m hV₂m)) (fun u ↦ by
          simp only [Pi.mul_apply]; rw [norm_mul, norm_mul]
          exact (mul_le_of_le_one_right (by positivity)
            (h1g1_1 (V₂ u))).trans ((mul_le_of_le_one_right (norm_nonneg _)
              (h1g1_1 (V₁ u))).trans (norm_cexp_I _).le)) (hV₁m.add hV₂m) fun u₀ ↦
        (hstep1 u₀).trans_eq' (congrArg norm <| integral_congr_ae <| ae_of_all _ fun u ↦ by
          simp only [Pi.mul_apply, Pi.add_apply]; rw [mul_right_comm _ (1 + g₁ (V₂ u)),
            mul_right_comm (Φ 0 0 0 u) (1 + g₁ (V₁ u))]; congr 2; dsimp only [Φ]
          rw [← Complex.exp_add]; congr 1; push_cast; ring)).trans_eq (by ring)
    have hα_le : |α_t| ≤ R * n := by
      have ht2 := ht_hi.trans (mul_le_mul_of_nonneg_left (sqrt_le_self_nat (by omega)) hnp.le)
      rw [abs_of_nonneg (mul_nonneg htp.le (div_nonneg hx.1 (by positivity)))]
      have h1 := mul_le_mul ht2 (div_le_div_of_nonneg_right hx.2 (by positivity : (0 : ℝ) ≤
        8 * (n : ℝ))) (div_nonneg hx.1 (by positivity)) (by positivity)
      rw [show (n : ℝ) * n * (R / (8 * (n : ℝ))) = R * n / 8 by field_simp [hnp.ne']] at h1
      linarith [mul_nonneg hR.le hnp.le]
    have hβt_le : |β_t| ≤ K_β := by rw [abs_mul, abs_of_pos htp]; exact
      (mul_le_mul ht_hi hβb (abs_nonneg β) (by positivity)).trans_eq (by field_simp [hnp.ne', hs])
    refine (div_le_self (norm_nonneg _) ht1).trans (hnorm_cf.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul (add_le_add le_rfl hw0_b) (pow_le_pow_left₀ (add_nonneg zero_le_one
        (integral_nonneg fun _ ↦ norm_nonneg _)) (add_le_add le_rfl hw1_b) 2) (sq_nonneg _)
        (by positivity)) (by positivity)).trans (hpoly n hn t ht_lo ht_hi α_t β_t hα_le hβt_le)))
  have hC1p : 0 < C₁ * sqrt (log n) :=
    mul_pos (zero_lt_one.trans_le hC₁) (sqrt_pos.mpr (zero_lt_one.trans_le hl1))
  have ⟨hint_hi, hle_hi⟩ := integrableOn_Ioc_nonneg_mono (continuous_charFun.norm.continuousOn.div
    continuous_id.continuousOn fun _ ht ↦ (hC1p.trans ht.1).ne') (fun _ ht ↦
      div_nonneg (norm_nonneg _) (hC1p.trans ht.1).le) (integrableOn_const (C := C_hi)
        (hs := measure_Ioc_lt_top.ne)) hpt
  refine ⟨hint_hi, hle_hi.trans ?_⟩
  rw [setIntegral_const, Measure.real, volume_Ioc, smul_eq_mul, rpow_neg_three_halves_eq hnp.le,
    hrpow]
  rcases le_or_gt ((n : ℝ) * sqrt n) (C₁ * sqrt (log n)) with hle | hlt
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hle), ENNReal.toReal_zero, zero_mul]; positivity
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le)]
    exact (mul_le_mul_of_nonneg_right (sub_le_self ((n : ℝ) * sqrt n) hC1p.le)
      (by dsimp [C_hi]; positivity : 0 ≤ C_hi)).trans_eq (by dsimp [C_hi]; field_simp [hnp.ne', hs])

end ProbabilityTheory
