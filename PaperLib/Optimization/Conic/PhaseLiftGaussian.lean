module

public import PaperLib.Optimization.Conic.ConvexEnvelope
public import PaperLib.Optimization.FirstOrder.PhaseRetrievalGeometry
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Gaussian `PhaseLift` Restricted Isometry and Exact Phase Retrieval

Non-asymptotic `ℓ¹` restricted isometry (`HasPhaseLiftRIP`) for complex Gaussian `PhaseLift`
measurements and exact semidefinite recovery of all rank-one signals `x_s x_s*` at optimal linear
sample complexity `m ≥ C * n`.

## Main declarations

* `Optimization.exists_phaseDist_pos_same_modulus_of_lt`: for `m < n`, any `m` measurement vectors
  in `ℂⁿ` admit a signal `x' ≠_phase x_s` with identical measurement moduli `|⟪x', v_k⟫|`.
* `Optimization.gaussian_hasPhaseLiftRIP`: `m ≥ C * n * r` independent standard complex Gaussian
  vectors satisfy `HasPhaseLiftRIP v r d D` with probability at least `1 - exp (-c * m)`.
* `Optimization.candes_li_phaseLift_recovery`: `m ≥ C * n` independent standard complex Gaussian
  vectors guarantee exact `PhaseLift` trace-minimization recovery simultaneously for all signals
  `x_s ∈ ℂⁿ` with probability at least `1 - exp (-c * m)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexOrder InnerProductSpace Matrix ENNReal NNReal

namespace Optimization

open Matrix TauCeti TauCeti.Probability

/-! ### 1. Underdetermined Complex Phase Retrieval Counterexample -/

/-- When `m < n`, any `m` measurement vectors in `ℂⁿ` leave a nontrivial orthogonal direction, so
every signal `x_s` admits another signal `x'` at strictly positive `phaseDist` producing identical
measurement moduli. -/
theorem exists_phaseDist_pos_same_modulus_of_lt {m n : ℕ} (hmn : m < n)
    (v : Fin m → EuclideanSpace ℂ (Fin n)) (x_s : EuclideanSpace ℂ (Fin n)) :
    ∃ x' : EuclideanSpace ℂ (Fin n),
      0 < phaseDist x' x_s ∧ ∀ k : Fin m, ‖⟪x', v k⟫_ℂ‖ = ‖⟪x_s, v k⟫_ℂ‖ := by
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := Submodule.span ℂ (Set.range v)
  have hsub : Set.range v ⊆ (Finset.univ.image v : Set (EuclideanSpace ℂ (Fin n))) := by
    rintro _ ⟨k, rfl⟩; simp
  have hS_le : Module.finrank ℂ S ≤ m :=
    (Submodule.finrank_mono (Submodule.span_mono hsub)).trans ((finrank_span_le_card _).trans
      (by simpa using (Finset.card_image_le (f := v) (s := Finset.univ)).trans_eq (by simp)))
  have hS_orth : Sᗮ ≠ ⊥ := by
    rw [ne_eq, Submodule.orthogonal_eq_bot_iff]; intro htop
    have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) ≤ m := by
      rw [← finrank_top ℂ (EuclideanSpace ℂ (Fin n)), ← htop]; exact hS_le
    rw [finrank_euclideanSpace_fin] at hfin; omega
  obtain ⟨u, huS, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_orth
  let x' : EuclideanSpace ℂ (Fin n) := x_s + (((2 * ‖x_s‖ + 1) / ‖u‖ : ℝ) : ℂ) • u
  refine ⟨x', ?_, fun k ↦ ?_⟩
  · have hnorm_smul : ‖(((2 * ‖x_s‖ + 1) / ‖u‖ : ℝ) : ℂ) • u‖ = 2 * ‖x_s‖ + 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_pos_iff.mpr hu0).ne']
    have hsub : x' - x_s = (((2 * ‖x_s‖ + 1) / ‖u‖ : ℝ) : ℂ) • u := by simp [x']
    have hx'_ge : ‖x_s‖ + 1 ≤ ‖x'‖ := by linarith [norm_sub_le x' x_s, hsub ▸ hnorm_smul]
    have hcs : ‖⟪x', x_s⟫_ℂ‖ ≤ ‖x'‖ * ‖x_s‖ := norm_inner_le_norm x' x_s
    have hsq : 1 ≤ ‖x'‖ ^ 2 + ‖x_s‖ ^ 2 - 2 * ‖⟪x', x_s⟫_ℂ‖ := by
      nlinarith [sq_nonneg (‖x'‖ - ‖x_s‖ - 1)]
    rw [phaseDist_eq_sqrt]; exact (Real.sqrt_pos.mpr zero_lt_one).trans_le (Real.sqrt_le_sqrt hsq)
  · have huv : ⟪u, v k⟫_ℂ = 0 := inner_eq_zero_symm.mp
      ((Submodule.mem_orthogonal S u).mp huS (v k) (Submodule.subset_span ⟨k, rfl⟩))
    change ‖⟪x_s + (((2 * ‖x_s‖ + 1) / ‖u‖ : ℝ) : ℂ) • u, v k⟫_ℂ‖ = ‖⟪x_s, v k⟫_ℂ‖
    rw [inner_add_left, inner_smul_left, huv, mul_zero, add_zero]

/-! ### 2. Measure-Preserving Pairing and Exponential-Difference Concentration -/

private lemma exp_neg_le_one_sub_add_half_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hf (t : ℝ) : HasDerivAt f (-1 + t + Real.exp (-t)) t := by
    convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
      ((hasDerivAt_pow 2 t).div_const 2)).sub (hasDerivAt_id t).neg.exp using 1
    · ext u; simp [f]
    · simp
  have h0 : f 0 ≤ f x := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hf t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hf t).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ by rw [(hf t).deriv]; linarith [Real.add_one_le_exp (-t)]) (by simp) hx hx
  simp only [f, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, neg_zero, Real.exp_zero, sub_self] at h0; linarith

private lemma one_sub_inv_le_exp_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) :=
  ((inv_le_iff_one_le_mul₀ (by linarith)).mpr
    (by nlinarith : (1 : ℝ) ≤ (1 + 2 * x) * (1 - x))).trans
    (by linarith [Real.add_one_le_exp (2 * x)])

private lemma sq_le_twenty_mul_abs_add_quartic (y : ℝ) : y ^ 2 ≤ 20 * |y| + y ^ 4 / 2700 := by
  have hnn : 0 ≤ |y| * (|y| - 30) ^ 2 * (|y| + 60) / 2700 := by positivity
  have habs4 : |y| ^ 4 = y ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  nlinarith [sq_abs y, habs4]

private lemma quartic_div_le_exp_add (y : ℝ) :
    y ^ 4 / 384 ≤ Real.exp ((1 / 2 : ℝ) * y) + Real.exp ((-1 / 2 : ℝ) * y) := by
  have hterm := (Finset.single_le_sum (fun _ _ ↦ by positivity)
    (Finset.mem_range.mpr (by decide : 4 < 5))).trans
    (Real.sum_le_exp_of_nonneg (show 0 ≤ |y| / 2 by positivity) 5)
  have habs4 : |y| ^ 4 = y ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  have h4 : y ^ 4 / 384 ≤ Real.exp (|y| / 2) := by
    rwa [show y ^ 4 / 384 = (|y| / 2) ^ 4 / (Nat.factorial 4 : ℝ) by
      rw [div_pow, habs4]; norm_num [Nat.factorial]; ring]
  have hle : y ^ 4 / 384 ≤ Real.exp ((1 / 2 : ℝ) * y) ∨
      y ^ 4 / 384 ≤ Real.exp ((-1 / 2 : ℝ) * y) := by
    rcases le_total 0 y with hy | hy
    · left; rw [abs_of_nonneg hy] at h4; rwa [show (1 / 2 : ℝ) * y = y / 2 by ring]
    · right; rw [abs_of_nonpos hy] at h4; rwa [show (-1 / 2 : ℝ) * y = -y / 2 by ring]
  rcases hle with h | h <;>
    linarith [Real.exp_pos ((1 / 2 : ℝ) * y), Real.exp_pos ((-1 / 2 : ℝ) * y)]

private lemma mgf_comp_measurePreserving {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {φ : Ω → Ω'} (hφ : MeasurePreserving φ μ ν)
    {f : Ω' → ℝ} (hf : Measurable f) (t : ℝ) : mgf (fun ω ↦ f (φ ω)) μ t = mgf f ν t := by
  change mgf (f ∘ φ) μ t = _; rw [← mgf_map hφ.aemeasurable (by fun_prop), hφ.map_eq]

private lemma integrable_comp_measurePreserving {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {φ : Ω → Ω'}
    (hφ : MeasurePreserving φ μ ν) {f : Ω' → ℝ} (hf : Measurable f) (hint : Integrable f ν) :
    Integrable (fun ω ↦ f (φ ω)) μ :=
  (integrable_map_measure hf.aestronglyMeasurable hφ.aemeasurable).1 (hφ.map_eq.symm ▸ hint)

private def expDiffMeasure : Measure (ℝ × ℝ) := (expMeasure 1).prod (expMeasure 1)

private lemma isProbabilityMeasure_expDiffMeasure : IsProbabilityMeasure expDiffMeasure := by
  have h1 := isProbabilityMeasure_expMeasure one_pos
  change IsProbabilityMeasure ((expMeasure 1).prod (expMeasure 1)); infer_instance

private lemma integrable_exp_mul_expDiff {t : ℝ} (ht : |t| < 1) :
    Integrable (fun z : ℝ × ℝ ↦ Real.exp (t * (z.1 - z.2))) expDiffMeasure ∧
      mgf (fun z : ℝ × ℝ ↦ z.1 - z.2) expDiffMeasure t = (1 - t ^ 2)⁻¹ := by
  have h1 := isProbabilityMeasure_expMeasure one_pos; have h0 := isProbabilityMeasure_expDiffMeasure
  have ht1 : t < 1 := (abs_lt.mp ht).2; have ht2 : -t < 1 := by linarith [(abs_lt.mp ht).1]
  have hf : MeasurePreserving Prod.fst expDiffMeasure (expMeasure 1) := measurePreserving_fst
  have hs : MeasurePreserving Prod.snd expDiffMeasure (expMeasure 1) := measurePreserving_snd
  have hfst := integrable_comp_measurePreserving hf (by fun_prop)
    ((integrable_exp_mul_expMeasure_iff one_pos).mpr ht1)
  have hsnd : Integrable (fun z : ℝ × ℝ ↦ Real.exp (t * (-z.2))) expDiffMeasure := by
    simpa [mul_neg, neg_mul] using integrable_comp_measurePreserving hs (by fun_prop)
      ((integrable_exp_mul_expMeasure_iff one_pos).mpr ht2)
  have hind : IndepFun Prod.fst (-Prod.snd) expDiffMeasure :=
    (indepFun_prod₀ aemeasurable_id aemeasurable_id).neg_right
  have hmgf1 : mgf Prod.fst expDiffMeasure t = 1 / (1 - t) :=
    (mgf_comp_measurePreserving hf measurable_id t).trans (mgf_id_expMeasure one_pos ht1)
  have hmgf2 : mgf (-Prod.snd) expDiffMeasure t = 1 / (1 + t) := by
    rw [show mgf (-Prod.snd) expDiffMeasure t = mgf id (expMeasure 1) (-t) by
        simpa [mgf, mul_neg, neg_mul] using mgf_comp_measurePreserving hs measurable_id.neg t,
      mgf_id_expMeasure one_pos ht2, sub_neg_eq_add]
  refine ⟨by simpa [sub_eq_add_neg] using hind.integrable_exp_mul_add hfst hsnd, ?_⟩
  rw [show (fun z : ℝ × ℝ ↦ z.1 - z.2) = Prod.fst + (-Prod.snd) from
      funext fun _ ↦ sub_eq_add_neg _ _,
    hind.mgf_add (by fun_prop) (by fun_prop), hmgf1, hmgf2, one_div, one_div, ← mul_inv,
    show (1 - t) * (1 + t) = 1 - t ^ 2 by ring]

private lemma integral_and_variance_expDiff :
    Integrable (fun z : ℝ × ℝ ↦ z.1 - z.2) expDiffMeasure ∧
      MemLp (fun z : ℝ × ℝ ↦ z.1 - z.2) 2 expDiffMeasure ∧
      ∫ z : ℝ × ℝ, (z.1 - z.2) ∂expDiffMeasure = 0 ∧
      Var[fun z : ℝ × ℝ ↦ z.1 - z.2; expDiffMeasure] = 2 := by
  have h1 := isProbabilityMeasure_expMeasure one_pos; have h0 := isProbabilityMeasure_expDiffMeasure
  have hf : MeasurePreserving Prod.fst expDiffMeasure (expMeasure 1) := measurePreserving_fst
  have hs : MeasurePreserving Prod.snd expDiffMeasure (expMeasure 1) := measurePreserving_snd
  have hmem1 : MemLp Prod.fst 2 expDiffMeasure := (memLp_id_expMeasure one_pos).comp_fst _
  have hmem2 : MemLp Prod.snd 2 expDiffMeasure := (memLp_id_expMeasure one_pos).comp_snd _
  have hI_mp {φ : ℝ × ℝ → ℝ} (hφ : MeasurePreserving φ expDiffMeasure (expMeasure 1)) :
      ∫ z : ℝ × ℝ, φ z ∂expDiffMeasure = 1 := by
    change ∫ z, id (φ z) ∂expDiffMeasure = 1
    rw [← integral_map hφ.aemeasurable measurable_id.aestronglyMeasurable, hφ.map_eq]
    exact (integral_id_expMeasure one_pos).trans inv_one
  have hV_mp {φ : ℝ × ℝ → ℝ} (hφ : MeasurePreserving φ expDiffMeasure (expMeasure 1)) :
      Var[φ; expDiffMeasure] = 1 := by
    rw [show φ = fun ω ↦ id (φ ω) from rfl, hφ.variance_fun_comp aemeasurable_id]
    exact (variance_id_expMeasure one_pos).trans (by norm_num)
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (-Prod.snd) expDiffMeasure :=
    (indepFun_prod₀ aemeasurable_id aemeasurable_id).neg_right
  refine ⟨(hmem1.sub hmem2).integrable one_le_two, hmem1.sub hmem2, ?_, ?_⟩
  · rw [integral_sub (hmem1.integrable one_le_two) (hmem2.integrable one_le_two),
      hI_mp hf, hI_mp hs, sub_self]
  · rw [show (fun z : ℝ × ℝ ↦ z.1 - z.2) = Prod.fst + (-Prod.snd) from
        funext fun _ ↦ sub_eq_add_neg _ _,
      hind.variance_add hmem1 hmem2.neg, variance_neg, hV_mp hf, hV_mp hs]; norm_num

private lemma expDiffPi_mgf_and_abs_bounds {r : ℕ} {lam : Fin r → ℝ}
    (hlam : ∑ i : Fin r, lam i ^ 2 = 1) :
    let μPi : Measure (Fin r → ℝ × ℝ) := Measure.pi fun _ ↦ expDiffMeasure
    let Y : (Fin r → ℝ × ℝ) → ℝ := fun ω ↦ ∑ i : Fin r, lam i * ((ω i).1 - (ω i).2)
    Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * |Y ω|)) μPi ∧
      mgf (fun ω ↦ |Y ω|) μPi (1 / 2) ≤ 6 ∧
      Integrable (fun ω ↦ Real.exp ((-1 / 40 : ℝ) * |Y ω|)) μPi ∧
      mgf (fun ω ↦ |Y ω|) μPi (-1 / 40) ≤ Real.exp (-1 / 1600) := by
  intro μPi Y
  have h0 := isProbabilityMeasure_expDiffMeasure
  have hPi : IsProbabilityMeasure μPi := inferInstance
  have hmp_ev (i : Fin r) := measurePreserving_eval (fun _ : Fin r ↦ expDiffMeasure) i
  have hind : iIndepFun (fun i (ω : Fin r → ℝ × ℝ) ↦ lam i * ((ω i).1 - (ω i).2)) μPi :=
    iIndepFun_pi (X := fun i (z : ℝ × ℝ) ↦ lam i * (z.1 - z.2)) fun i ↦ by fun_prop
  have hlam_le (i : Fin r) : |lam i| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp <|
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (lam j)) (Finset.mem_univ i)).trans_eq hlam
  have hYeq : Y = ∑ i : Fin r, fun ω ↦ lam i * ((ω i).1 - (ω i).2) := by ext ω; simp [Y]
  have hmgf_Y {t : ℝ} (ht : |t| ≤ 1 / 2) :
      Integrable (fun ω ↦ Real.exp (t * Y ω)) μPi ∧ mgf Y μPi t ≤ Real.exp (2 * t ^ 2) := by
    have hti (i : Fin r) : |t * lam i| ≤ 1 / 2 := (abs_mul t (lam i)).symm ▸
      (mul_le_mul ht (hlam_le i) (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
    refine ⟨?_, ?_⟩
    · rw [hYeq]
      refine hind.integrable_exp_mul_sum (t := t) (fun _ ↦ by fun_prop) fun i _ ↦ ?_
      simpa only [mul_assoc] using integrable_comp_measurePreserving (hmp_ev i)
        (f := fun z : ℝ × ℝ ↦ Real.exp ((t * lam i) * (z.1 - z.2))) (by fun_prop)
        (integrable_exp_mul_expDiff (lt_of_le_of_lt (hti i) (by norm_num))).1
    rw [hYeq, hind.mgf_sum (fun i ↦ by fun_prop) Finset.univ]
    calc ∏ i : Fin r, mgf (fun ω ↦ lam i * ((ω i).1 - (ω i).2)) μPi t
        = ∏ i : Fin r, mgf (fun z : ℝ × ℝ ↦ z.1 - z.2) expDiffMeasure (t * lam i) :=
          Finset.prod_congr rfl fun i _ ↦ by
            rw [← mgf_comp_measurePreserving (hmp_ev i) (f := fun z : ℝ × ℝ ↦ z.1 - z.2)
              (by fun_prop) (t * lam i), mgf, mgf]; congr 1; ext ω; ring_nf
      _ ≤ ∏ i : Fin r, Real.exp (2 * (t * lam i) ^ 2) := Finset.prod_le_prod₀
          (fun _ _ ↦ mgf_nonneg) fun i _ ↦ by
            rw [(integrable_exp_mul_expDiff (lt_of_le_of_lt (hti i) (by norm_num))).2]
            exact one_sub_inv_le_exp_two_mul (sq_nonneg _)
              (by nlinarith [sq_abs (t * lam i), hti i, abs_nonneg (t * lam i)])
      _ = Real.exp (2 * t ^ 2) := by
          rw [← Real.exp_sum]; congr 1
          rw [show ∑ i : Fin r, 2 * (t * lam i) ^ 2 = (2 * t ^ 2) * ∑ i : Fin r, lam i ^ 2 by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hlam, mul_one]
  obtain ⟨hint_pos, hmgf_pos⟩ := hmgf_Y (t := 1 / 2) (by norm_num)
  obtain ⟨hint_neg, hmgf_neg⟩ := hmgf_Y (t := -1 / 2) (by norm_num)
  have hY_meas : Measurable Y := Finset.measurable_sum _ fun i _ ↦ by fun_prop
  have hexp_abs_le (ω : Fin r → ℝ × ℝ) : Real.exp ((1 / 2 : ℝ) * |Y ω|) ≤
      Real.exp ((1 / 2 : ℝ) * Y ω) + Real.exp ((-1 / 2 : ℝ) * Y ω) := by
    rcases le_total 0 (Y ω) with h | h
    · rw [abs_of_nonneg h]; linarith [Real.exp_pos ((-1 / 2 : ℝ) * Y ω)]
    · rw [abs_of_nonpos h, show (1 / 2 : ℝ) * -Y ω = (-1 / 2 : ℝ) * Y ω by ring]
      linarith [Real.exp_pos ((1 / 2 : ℝ) * Y ω)]
  have hint_add : Integrable (fun ω ↦
      Real.exp ((1 / 2 : ℝ) * Y ω) + Real.exp ((-1 / 2 : ℝ) * Y ω)) μPi := hint_pos.add hint_neg
  have hexp_abs_int : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * |Y ω|)) μPi :=
    Integrable.mono' hint_add (by fun_prop) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hexp_abs_le ω)
  have hexp3 {t : ℝ} (ht : |t| = 1 / 2) : Real.exp (2 * t ^ 2) ≤ 3 :=
    (Real.exp_le_exp.mpr (by rw [← sq_abs, ht]; norm_num)).trans Real.exp_one_lt_three.le
  have hmgf_pos3 : mgf Y μPi (1 / 2) ≤ 3 := hmgf_pos.trans (hexp3 (by norm_num))
  have hmgf_neg3 : mgf Y μPi (-1 / 2) ≤ 3 := hmgf_neg.trans (hexp3 (by norm_num))
  have hmgf_abs_pos : mgf (fun ω ↦ |Y ω|) μPi (1 / 2) ≤ 6 := by
    have hle : mgf (fun ω ↦ |Y ω|) μPi (1 / 2) ≤ mgf Y μPi (1 / 2) + mgf Y μPi (-1 / 2) := by
      rw [mgf, mgf, mgf, ← integral_add hint_pos hint_neg]
      exact integral_mono hexp_abs_int hint_add hexp_abs_le
    linarith
  obtain ⟨hint_d, hmem_d, hI_d, hV_d⟩ := integral_and_variance_expDiff
  have hterm_int (i : Fin r) :=
    (integrable_comp_measurePreserving (hmp_ev i) (by fun_prop) hint_d).const_mul (lam i)
  have hI_Y : ∫ ω, Y ω ∂μPi = 0 := by
    rw [show Y = fun ω ↦ ∑ i ∈ Finset.univ, lam i * ((ω i).1 - (ω i).2) from rfl,
      integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have heq := integral_map (hmp_ev i).aemeasurable
      (Measurable.aestronglyMeasurable (f := fun z : ℝ × ℝ ↦ z.1 - z.2) (by fun_prop))
    rw [(hmp_ev i).map_eq, hI_d] at heq; rw [integral_const_mul, ← heq, mul_zero]
  have hmem_i (i : Fin r) : MemLp (fun ω : Fin r → ℝ × ℝ ↦ lam i * ((ω i).1 - (ω i).2)) 2 μPi :=
    (hmem_d.comp_measurePreserving (hmp_ev i)).const_mul (lam i)
  have hsq_Y : Integrable (fun ω ↦ Y ω ^ 2) μPi ∧ ∫ ω, Y ω ^ 2 ∂μPi = 2 := by
    refine ⟨(memLp_finsetSum Finset.univ fun i _ ↦ hmem_i i).integrable_sq, ?_⟩
    rw [← variance_of_integral_eq_zero hY_meas.aemeasurable hI_Y, hYeq,
      IndepFun.variance_sum (fun i _ ↦ hmem_i i) (fun i _ j _ hij ↦ hind.indepFun hij)]
    calc ∑ i : Fin r, Var[fun ω : Fin r → ℝ × ℝ ↦ lam i * ((ω i).1 - (ω i).2); μPi]
        = ∑ i : Fin r, lam i ^ 2 * 2 := Finset.sum_congr rfl fun i _ ↦ by
            rw [variance_const_mul, (hmp_ev i).variance_fun_comp
              (f := fun z : ℝ × ℝ ↦ z.1 - z.2) (by fun_prop), hV_d]
      _ = 2 := by rw [← Finset.sum_mul, hlam, one_mul]
  have h4_pt (ω) : Y ω ^ 4 ≤ 384 *
      (Real.exp ((1 / 2 : ℝ) * Y ω) + Real.exp ((-1 / 2 : ℝ) * Y ω)) := by
    linarith [quartic_div_le_exp_add (Y ω)]
  have h4_int : Integrable (fun ω ↦ Y ω ^ 4) μPi := Integrable.mono' (hint_add.const_mul 384)
    (by fun_prop) (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact h4_pt ω)
  have h4_le : ∫ ω, Y ω ^ 4 ∂μPi ≤ 2304 := by
    have hm := integral_mono h4_int (hint_add.const_mul 384) h4_pt
    rw [integral_const_mul, integral_add hint_pos hint_neg] at hm
    change ∫ ω, Y ω ^ 4 ∂μPi ≤ 384 * (mgf Y μPi (1 / 2) + mgf Y μPi (-1 / 2)) at hm; linarith
  have h_abs_int : Integrable (fun ω ↦ |Y ω|) μPi :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i).abs
  have h20_4_int : Integrable (fun ω ↦ 20 * |Y ω| + Y ω ^ 4 / 2700) μPi :=
    (h_abs_int.const_mul 20).add (h4_int.div_const 2700)
  have h_abs_ge : 1 / 20 ≤ ∫ ω, |Y ω| ∂μPi := by
    have hle := integral_mono hsq_Y.1 h20_4_int fun ω ↦ sq_le_twenty_mul_abs_add_quartic (Y ω)
    rw [hsq_Y.2, integral_add (h_abs_int.const_mul 20) (h4_int.div_const 2700),
      integral_const_mul, integral_div] at hle; linarith
  have h_neg_int : Integrable (fun ω ↦ Real.exp ((-1 / 40 : ℝ) * |Y ω|)) μPi :=
    Integrable.of_mem_Icc 0 1 (by fun_prop) (ae_of_all _ fun ω ↦
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (Y ω)])⟩)
  have h_neg_mgf : mgf (fun ω ↦ |Y ω|) μPi (-1 / 40) ≤ Real.exp (-1 / 1600) := by
    have h1_int : Integrable (fun ω ↦ 1 - (1 / 40 : ℝ) * |Y ω|) μPi :=
      (integrable_const 1).sub (h_abs_int.const_mul _)
    have hquad_int : Integrable (fun ω ↦
        (1 - (1 / 40 : ℝ) * |Y ω|) + ((1 / 40 : ℝ) ^ 2 * Y ω ^ 2) / 2) μPi :=
      h1_int.add ((hsq_Y.1.const_mul _).div_const 2)
    have hle := integral_mono h_neg_int hquad_int fun ω ↦ by
      simpa [mul_pow, sq_abs, neg_div] using
        exp_neg_le_one_sub_add_half_sq (show 0 ≤ (1 / 40 : ℝ) * |Y ω| by positivity)
    rw [integral_add h1_int ((hsq_Y.1.const_mul _).div_const 2),
      integral_sub (integrable_const 1) (h_abs_int.const_mul _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul, integral_div, integral_const_mul, hsq_Y.2] at hle
    have hbound : mgf (fun ω ↦ |Y ω|) μPi (-1 / 40) ≤ 1 - 1 / 1600 := by
      change ∫ ω, Real.exp ((-1 / 40 : ℝ) * |Y ω|) ∂μPi ≤ _; linarith
    exact hbound.trans (by linarith [Real.add_one_le_exp (-1 / 1600 : ℝ)])
  exact ⟨hexp_abs_int, hmgf_abs_pos, h_neg_int, h_neg_mgf⟩

private lemma pairSum_tail_bounds {k r : ℕ} {lam : Fin r → ℝ}
    (hlam : ∑ i : Fin r, lam i ^ 2 = 1) :
    let μPi : Measure (Fin r → ℝ × ℝ) := Measure.pi fun _ ↦ expDiffMeasure
    let Ωk := Measure.pi fun _ : Fin k ↦ μPi
    let Y : (Fin r → ℝ × ℝ) → ℝ := fun ω ↦ ∑ i : Fin r, lam i * ((ω i).1 - (ω i).2)
    let S : (Fin k → Fin r → ℝ × ℝ) → ℝ := fun x ↦ ∑ j : Fin k, |Y (x j)|
    Ωk.real {x | S x ≤ (k : ℝ) / 80} ≤ Real.exp (-(k : ℝ) / 3200) ∧
      Ωk.real {x | 8 * (k : ℝ) ≤ S x} ≤ Real.exp (-(k : ℝ)) := by
  intro μPi Ωk Y S
  have h0 := isProbabilityMeasure_expDiffMeasure
  have hPi : IsProbabilityMeasure μPi := inferInstance
  have hΩ : IsProbabilityMeasure Ωk := inferInstance
  obtain ⟨hint_pos, hmgf_pos, hint_neg, hmgf_neg⟩ := expDiffPi_mgf_and_abs_bounds hlam
  have hYabs_meas : Measurable (fun ω ↦ |Y ω|) :=
    continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ ↦ by fun_prop)
  have hind : iIndepFun (fun (j : Fin k) (x : Fin k → Fin r → ℝ × ℝ) ↦ |Y (x j)|) Ωk :=
    iIndepFun_pi (X := fun _ (ω : Fin r → ℝ × ℝ) ↦ |Y ω|) fun _ ↦ hYabs_meas.aemeasurable
  have hS_eq : S = ∑ j : Fin k, fun (x : Fin k → Fin r → ℝ × ℝ) ↦ |Y (x j)| := by ext x; simp [S]
  have hmgf_prod {t B : ℝ} (hB : mgf (fun ω ↦ |Y ω|) μPi t ≤ B) : mgf S Ωk t ≤ B ^ k := by
    rw [hS_eq, hind.mgf_sum (fun j ↦ hYabs_meas.comp (measurable_pi_apply j)) Finset.univ]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun j _ ↦ ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    exact (mgf_comp_measurePreserving (measurePreserving_eval (fun _ : Fin k ↦ μPi) j)
      (f := fun ω ↦ |Y ω|) hYabs_meas t).trans_le hB
  have hint_S {t : ℝ} (hint : Integrable (fun ω ↦ Real.exp (t * |Y ω|)) μPi) :
      Integrable (fun x ↦ Real.exp (t * S x)) Ωk := by
    rw [hS_eq]; exact hind.integrable_exp_mul_sum
      (fun j ↦ hYabs_meas.comp (measurable_pi_apply j)) (s := Finset.univ) fun j _ ↦
        integrable_comp_measurePreserving (measurePreserving_eval (fun _ : Fin k ↦ μPi) j)
          (f := fun ω ↦ Real.exp (t * |Y ω|)) (hYabs_meas.const_mul t).exp hint
  refine ⟨?_, ?_⟩
  · have hch := measure_le_le_exp_mul_mgf (μ := Ωk) (X := S) ((k : ℝ) / 80)
      (t := -1 / 40) (by norm_num) (hint_S hint_neg)
    have hmgf_S : mgf S Ωk (-1 / 40) ≤ Real.exp (-(k : ℝ) / 1600) :=
      (hmgf_prod hmgf_neg).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
    exact hch.trans ((mul_le_mul_of_nonneg_left hmgf_S (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring))
  · have hch := measure_ge_le_exp_mul_mgf (μ := Ωk) (X := S) (8 * (k : ℝ))
      (t := 1 / 2) (by norm_num) (hint_S hint_pos)
    have h6_le : (6 : ℝ) ≤ Real.exp 3 := by
      have h8 : (2 : ℝ) ^ (3 : ℕ) < (Real.exp 1) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h8; norm_num at h8; linarith
    have hmgf_S : mgf S Ωk (1 / 2) ≤ Real.exp (3 * (k : ℝ)) :=
      (hmgf_prod (hmgf_pos.trans h6_le)).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
    exact hch.trans ((mul_le_mul_of_nonneg_left hmgf_S (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring))

/-! ### 3. Gaussian Coordinate Pairing and Single-Matrix `phaseLiftSymmOp` Concentration -/

private lemma iIndepFun_norm_sq_properComplexGaussian (r : ℕ) :
    (properComplexGaussianMeasure (0 : Fin r → ℂ) 1).map (fun (w : Fin r → ℂ) (i : Fin r) ↦
        ‖w i‖ ^ 2) =
      Measure.pi fun _ : Fin r ↦ expMeasure 1 := by
  let ν₁ : Measure (Fin r → ℂ) := properComplexGaussianMeasure (0 : Fin r → ℂ) 1
  let S := complexGaussianRealCovariance (1 : Matrix (Fin r) (Fin r) ℂ)
  have hS : S.PosSemidef := (posSemidef_complexGaussianRealCovariance_iff _).mpr .one
  let γ : Measure (EuclideanSpace ℝ (Fin r ⊕ Fin r)) := multivariateGaussian 0 S
  let L : EuclideanSpace ℝ (Fin r ⊕ Fin r) →ₗ[ℝ] (Fin r → Bool → ℝ) :=
    { toFun := fun x i b ↦ if b then x (Sum.inl i) else x (Sum.inr i)
      map_add' := fun _ _ ↦ by ext i b; cases b <;> simp
      map_smul' := fun _ _ ↦ by ext i b; cases b <;> simp }
  let Lclm := L.toContinuousLinearMap
  have hind_bool : iIndepFun (fun i x b ↦ Lclm x i b) γ := by
    refine ((IsGaussian.hasGaussianLaw_id (μ := γ)).map_fun Lclm).iIndepFun_of_covariance_eval
      fun i j hij k l ↦ ?_
    have hent (a b : Fin r ⊕ Fin r) : cov[fun x : EuclideanSpace ℝ (Fin r ⊕ Fin r) ↦ x a,
        fun x ↦ x b; γ] = S a b := covariance_eval_multivariateGaussian hS a b
    have h1ij : (1 : Matrix (Fin r) (Fin r) ℂ) i j = 0 := Matrix.one_apply_ne hij
    cases k <;> cases l <;> first
      | simpa [Lclm, L, S, h1ij] using hent (Sum.inr i) (Sum.inr j)
      | simpa [Lclm, L, S, h1ij] using hent (Sum.inr i) (Sum.inl j)
      | simpa [Lclm, L, S, h1ij] using hent (Sum.inl i) (Sum.inr j)
      | simpa [Lclm, L, S, h1ij] using hent (Sum.inl i) (Sum.inl j)
  have hind_sq : iIndepFun (fun i (x : EuclideanSpace ℝ (Fin r ⊕ Fin r)) ↦
      x (Sum.inl i) ^ 2 + x (Sum.inr i) ^ 2) γ := by
    simpa [Function.comp_def, Lclm, L] using hind_bool.comp
      (fun _ (f : Bool → ℝ) ↦ f true ^ 2 + f false ^ 2) fun _ ↦ by fun_prop
  have hmap_γ : ν₁.map (complexToRealEuclidean (Fin r)) = γ := by simp [ν₁, γ, S]
  have hsq_coord (i : Fin r) (w : Fin r → ℂ) : (complexToRealEuclidean (Fin r) w (Sum.inl i)) ^ 2 +
      (complexToRealEuclidean (Fin r) w (Sum.inr i)) ^ 2 = ‖w i‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]; simp
  rw [show (fun w : Fin r → ℂ ↦ fun i : Fin r ↦ ‖w i‖ ^ 2) =
        (fun x : EuclideanSpace ℝ (Fin r ⊕ Fin r) ↦ fun i : Fin r ↦
          x (Sum.inl i) ^ 2 + x (Sum.inr i) ^ 2) ∘ complexToRealEuclidean (Fin r) from
        funext fun w ↦ funext fun i ↦ (hsq_coord i w).symm,
    ← Measure.map_map (by fun_prop) (by fun_prop), hmap_γ,
    hind_sq.map_fun_eq_pi_map (fun _ ↦ by fun_prop)]
  refine congrArg Measure.pi (funext fun i ↦ ?_)
  have hback : γ.map (fun x : EuclideanSpace ℝ (Fin r ⊕ Fin r) ↦
      x (Sum.inl i) ^ 2 + x (Sum.inr i) ^ 2) = ν₁.map (fun w : Fin r → ℂ ↦ ‖w i‖ ^ 2) := by
    rw [← hmap_γ, Measure.map_map (by fun_prop) (by fun_prop)]; congr 1; ext w; exact hsq_coord i w
  rw [hback]; simpa using map_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin r → ℂ) .one i

private lemma measurePreserving_pairMap {m n : ℕ} :
    let μ : Measure (Fin n → ℂ) := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
    MeasurePreserving (fun (v : Fin m → Fin n → ℂ) (j : Fin (m / 2)) ↦
        (v ⟨2 * j.1, by omega⟩, v ⟨2 * j.1 + 1, by omega⟩))
      (Measure.pi fun _ : Fin m ↦ μ) (Measure.pi fun _ : Fin (m / 2) ↦ μ.prod μ) := by
  intro μ; let k := m / 2; let p : Fin m → Prop := fun i ↦ i.1 < 2 * k
  let e : Fin k ⊕ Fin k ≃ {i : Fin m // p i} :=
    { toFun := Sum.elim (fun j ↦ ⟨⟨2 * j.1, by omega⟩, by dsimp [p]; omega⟩)
        (fun j ↦ ⟨⟨2 * j.1 + 1, by omega⟩, by dsimp [p]; omega⟩)
      invFun := fun i ↦
        if i.1.1 % 2 = 0 then Sum.inl ⟨i.1.1 / 2, by have := i.2; dsimp [p] at this; omega⟩
        else Sum.inr ⟨i.1.1 / 2, by have := i.2; dsimp [p] at this; omega⟩
      left_inv := fun x ↦ by rcases x with j | j <;> simp [Nat.mul_add_div]
      right_inv := fun i ↦ by
        rcases Nat.mod_two_eq_zero_or_one i.1.1 with h0 | h1 <;>
          [simp [h0, Subtype.ext_iff, Fin.ext_iff]; simp [h1, Subtype.ext_iff, Fin.ext_iff]] <;>
          omega }
  have h4 := (measurePreserving_arrowProdEquivProdArrow (Fin n → ℂ) (Fin n → ℂ) (Fin k)
    (fun _ ↦ μ) (fun _ ↦ μ)).symm.comp <|
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k ↦ μ)).comp <|
    (measurePreserving_piCongrLeft (fun _ : {i : Fin m // p i} ↦ μ) e).symm.comp <|
    measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m ↦ μ) p)
  have hfun : (fun (v : Fin m → Fin n → ℂ) (j : Fin (m / 2)) ↦
      (v ⟨2 * j.1, by omega⟩, v ⟨2 * j.1 + 1, by omega⟩)) =
      ⇑(MeasurableEquiv.arrowProdEquivProdArrow (Fin n → ℂ) (Fin n → ℂ) (Fin k)).symm ∘
        ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : Fin k ⊕ Fin k ↦ Fin n → ℂ) ∘
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : {i : Fin m // p i} ↦ Fin n → ℂ) e).symm ∘
        Prod.fst ∘ ⇑(MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ Fin n → ℂ) p) := by
    ext v j <;> rfl
  rw [hfun]; exact h4

private def frameMatrix {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℂ)
    (lam : EuclideanSpace ℝ (Fin r)) : Matrix (Fin n) (Fin n) ℂ :=
  U * Matrix.diagonal (fun k ↦ (lam k : ℂ)) * Uᴴ

private lemma isHermitian_frameMatrix {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℂ)
    (lam : EuclideanSpace ℝ (Fin r)) : (frameMatrix U lam).IsHermitian := by
  have hD : (Matrix.diagonal fun k : Fin r ↦ (lam k : ℂ))ᴴ =
      Matrix.diagonal fun k ↦ (lam k : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]
  simp [frameMatrix, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.mul_assoc, hD]

private lemma phaseLiftOp_eq_re_dotProduct {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n))
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian) (k : Fin m) :
    phaseLiftOp v X k = (star (v k).ofLp ⬝ᵥ (X *ᵥ (v k).ofLp)).re := by
  rw [phaseLiftOp_apply, ← HermFrobenius.toMatrix_ofIsHermitian X hX, hermTraceInner_def,
    ← HermFrobenius.inner_eq_re_trace_mul, HermFrobenius.inner_outerSelf_eq,
    HermFrobenius.toMatrix_ofIsHermitian]

private lemma phaseLiftOp_frameMatrix_apply {m n r : ℕ} (v : Fin m → Fin n → ℂ)
    (U : Matrix (Fin n) (Fin r) ℂ) (lam : EuclideanSpace ℝ (Fin r)) (l : Fin m) :
    phaseLiftOp (fun j ↦ WithLp.toLp 2 (v j)) (frameMatrix U lam) l =
      ∑ i : Fin r, lam i * ‖(Uᴴ *ᵥ v l) i‖ ^ 2 := by
  rw [phaseLiftOp_eq_re_dotProduct _ (isHermitian_frameMatrix U lam)]
  let w : Fin r → ℂ := Uᴴ *ᵥ v l
  have hvec : Matrix.vecMul (star (v l)) U = star w := by
    ext i; simp only [w, Matrix.vecMul, Matrix.mulVec, Matrix.conjTranspose_apply, dotProduct,
      Pi.star_apply, star_sum, star_mul, star_star]
  have hdot : star (v l) ⬝ᵥ (frameMatrix U lam *ᵥ v l) =
      ∑ i : Fin r, ((lam i * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
    calc star (v l) ⬝ᵥ (frameMatrix U lam *ᵥ v l)
        = (star (v l) ᵥ* U) ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i : ℂ)) *ᵥ w) := by
          rw [frameMatrix, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec]
      _ = star w ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i : ℂ)) *ᵥ w) := by rw [hvec]
      _ = ∑ i : Fin r, ((lam i * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
            ← Complex.ofReal_mul, mul_comm]
  rw [hdot, Complex.re_sum]; exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _

private def sop {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n))
    (X : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin (m / 2), |phaseLiftSymmOp v X j|

private lemma single_unitFrame_tail_bounds {n m r : ℕ} (hm4 : 4 ≤ m)
    {U : Matrix (Fin n) (Fin r) ℂ} (hU : Uᴴ * U = 1)
    {lam : EuclideanSpace ℝ (Fin r)} (hlam : ‖lam‖ = 1) :
    let μ : Measure (Fin n → ℂ) := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
    let ℙm : Measure (Fin m → Fin n → ℂ) := Measure.pi fun _ ↦ μ
    let X : Matrix (Fin n) (Fin n) ℂ := frameMatrix U lam
    ℙm.real {v | sop (fun l ↦ WithLp.toLp 2 (v l)) X ≤ 1 / 240} ≤ Real.exp (-(m : ℝ) / 9600) ∧
      ℙm.real {v | 4 ≤ sop (fun l ↦ WithLp.toLp 2 (v l)) X} ≤ Real.exp (-(m : ℝ) / 9600) := by
  intro μ ℙm X
  have hprobμ := isProbabilityMeasure_properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  have hprobP : IsProbabilityMeasure ℙm := inferInstance
  have hprob_exp := isProbabilityMeasure_expMeasure one_pos
  have hprob0 := isProbabilityMeasure_expDiffMeasure
  have hprobPi : IsProbabilityMeasure (Measure.pi fun _ : Fin r ↦ expDiffMeasure) := inferInstance
  have hlam_sq : ∑ i : Fin r, lam i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hlam, one_pow]
  have hmp_U : MeasurePreserving (fun z : Fin n → ℂ ↦ Uᴴ *ᵥ z) μ
      (properComplexGaussianMeasure (0 : Fin r → ℂ) 1) := ⟨by fun_prop, by
    simpa [Matrix.mulVec_zero, add_zero, Matrix.mul_one, Matrix.conjTranspose_conjTranspose, hU]
      using map_affine_properComplexGaussianMeasure (0 : Fin n → ℂ) .one Uᴴ 0⟩
  have hmp_sq : MeasurePreserving (fun z : Fin n → ℂ ↦ fun i : Fin r ↦ ‖(Uᴴ *ᵥ z) i‖ ^ 2) μ
      (Measure.pi fun _ : Fin r ↦ expMeasure 1) := ⟨by fun_prop, by
    rw [show (fun z : Fin n → ℂ ↦ fun i : Fin r ↦ ‖(Uᴴ *ᵥ z) i‖ ^ 2) =
        (fun w : Fin r → ℂ ↦ fun i : Fin r ↦ ‖w i‖ ^ 2) ∘ (fun z ↦ Uᴴ *ᵥ z) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), hmp_U.map_eq,
      iIndepFun_norm_sq_properComplexGaussian]⟩
  let Φ := fun (v : Fin m → Fin n → ℂ) (j : Fin (m / 2)) (i : Fin r) ↦
    (‖(Uᴴ *ᵥ v ⟨2 * j.1, by omega⟩) i‖ ^ 2, ‖(Uᴴ *ᵥ v ⟨2 * j.1 + 1, by omega⟩) i‖ ^ 2)
  have hmp_full : MeasurePreserving Φ ℙm
      (Measure.pi fun _ : Fin (m / 2) ↦ Measure.pi fun _ : Fin r ↦ expDiffMeasure) :=
    (measurePreserving_pi _ _ fun _ ↦ (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin r)
      (fun _ ↦ expMeasure 1) (fun _ ↦ expMeasure 1)).symm.comp (hmp_sq.prod hmp_sq)).comp
      measurePreserving_pairMap
  let Y : (Fin r → ℝ × ℝ) → ℝ := fun ω ↦ ∑ i : Fin r, lam i * ((ω i).1 - (ω i).2)
  let S : (Fin (m / 2) → Fin r → ℝ × ℝ) → ℝ := fun x ↦ ∑ j : Fin (m / 2), |Y (x j)|
  have hsum_eq (v : Fin m → Fin n → ℂ) :
      ∑ j : Fin (m / 2), |phaseLiftSymmOp (fun l ↦ WithLp.toLp 2 (v l)) X j| = S (Φ v) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [phaseLiftSymmOp_apply, phaseLiftOp_frameMatrix_apply, phaseLiftOp_frameMatrix_apply]
      congr 1; simp [Y, Φ, mul_sub, Finset.sum_sub_distrib]
  have hm_le_3k : (m : ℝ) ≤ 3 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 3 * (m / 2))
  have h2k_le_m : 2 * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * (m / 2) ≤ m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨htlow, htup⟩ := pairSum_tail_bounds (k := m / 2) hlam_sq
  have hS_meas : Measurable S := Finset.measurable_sum _ fun _ _ ↦
    continuous_abs.measurable.comp (Finset.measurable_sum _ fun _ _ ↦ by fun_prop)
  refine ⟨?_, ?_⟩
  · have hsub : {v : Fin m → Fin n → ℂ | sop (fun l ↦ WithLp.toLp 2 (v l)) X ≤ 1 / 240} ⊆
        Φ ⁻¹' {x | S x ≤ ((m / 2 : ℕ) : ℝ) / 80} := fun v hv ↦ by
      rw [Set.mem_preimage, Set.mem_ofPred_eq, ← hsum_eq v]
      have hv' : ∑ j : Fin (m / 2), |phaseLiftSymmOp (fun l ↦ WithLp.toLp 2 (v l)) X j| ≤
          (m : ℝ) / 240 := by simpa [sop, one_div, inv_mul_le_iff₀ hm_pos, div_eq_mul_inv] using hv
      linarith
    exact (measureReal_mono hsub).trans <| (hmp_full.measureReal_preimage
      (measurableSet_le hS_meas measurable_const).nullMeasurableSet).trans_le <|
      htlow.trans (Real.exp_le_exp.mpr (by linarith))
  · have hsub : {v : Fin m → Fin n → ℂ | 4 ≤ sop (fun l ↦ WithLp.toLp 2 (v l)) X} ⊆
        Φ ⁻¹' {x | 8 * ((m / 2 : ℕ) : ℝ) ≤ S x} := fun v hv ↦ by
      rw [Set.mem_preimage, Set.mem_ofPred_eq, ← hsum_eq v]
      have hv' : 4 * (m : ℝ) ≤ ∑ j : Fin (m / 2),
          |phaseLiftSymmOp (fun l ↦ WithLp.toLp 2 (v l)) X j| := by
        simpa [sop, one_div, le_inv_mul_iff₀ hm_pos, mul_comm] using hv
      linarith
    exact (measureReal_mono hsub).trans <| (hmp_full.measureReal_preimage
      (measurableSet_le measurable_const hS_meas).nullMeasurableSet).trans_le <|
      htup.trans (Real.exp_le_exp.mpr (by linarith))

/-! ### 4. Covering Nets and Uniform `HasPhaseLiftRIP` Extension -/

private lemma norm_ofIsHermitian_eq_matrixFrobNorm {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.IsHermitian) : ‖HermFrobenius.ofIsHermitian X hX‖ = Matrix.matrixFrobNorm X := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)).mp ?_
  rw [HermFrobenius.norm_sq_eq_sum_normSq, Matrix.matrixFrobNorm_sq]
  simp [HermFrobenius.toMatrix_ofIsHermitian, Complex.normSq_eq_norm_sq]

private lemma rank_frameMatrix_le {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℂ)
    (lam : EuclideanSpace ℝ (Fin r)) : (frameMatrix U lam).rank ≤ r :=
  ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans
    ((Matrix.rank_le_card_height _).trans (by simp))

private lemma norm_ofIsHermitian_frameMatrix {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℂ}
    (hU : Uᴴ * U = 1) (lam : EuclideanSpace ℝ (Fin r)) :
    ‖HermFrobenius.ofIsHermitian (frameMatrix U lam) (isHermitian_frameMatrix U lam)‖ = ‖lam‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [HermFrobenius.norm_sq_eq_re_trace_sq, HermFrobenius.toMatrix_ofIsHermitian,
    EuclideanSpace.real_norm_sq_eq]
  let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun k ↦ (lam k : ℂ)
  have hmul : frameMatrix U lam * frameMatrix U lam = U * (D * D) * Uᴴ := by
    calc U * D * Uᴴ * (U * D * Uᴴ) = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hmul, show (U * (D * D) * Uᴴ).trace = (D * D).trace by
      rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul],
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [pow_two]

private lemma exists_unit_scale_of_isHermitian {n r : ℕ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.IsHermitian) (hrk : X.rank ≤ r) (htpos : 0 < ‖HermFrobenius.ofIsHermitian X hX‖) :
    let t := ‖HermFrobenius.ofIsHermitian X hX‖
    let Xn := t⁻¹ • X
    ∃ hXnH : Xn.IsHermitian, Xn.rank ≤ r ∧ ‖HermFrobenius.ofIsHermitian Xn hXnH‖ = 1 ∧
      X = t • Xn := by
  intro t Xn
  have hXnH : Xn.IsHermitian := by
    rw [Matrix.IsHermitian]; simp [Xn, Matrix.conjTranspose_smul, hX.eq]
  have hXn_rk : Xn.rank ≤ r := by
    have hrange : LinearMap.range Xn.toEuclideanLin ≤ LinearMap.range X.toEuclideanLin := by
      rintro _ ⟨y, rfl⟩; refine ⟨t⁻¹ • y, ?_⟩
      ext i; simp only [Xn, Matrix.toLpLin_apply, Matrix.smul_mulVec, LinearMap.map_smul_of_tower,
        PiLp.smul_apply, Pi.smul_apply, Complex.real_smul, Complex.ofReal_inv]
    rw [Xn.rank_eq_finrank_range_toEuclideanLin]
    exact (Submodule.finrank_mono hrange).trans (X.rank_eq_finrank_range_toEuclideanLin.symm ▸ hrk)
  have hXn_norm : ‖HermFrobenius.ofIsHermitian Xn hXnH‖ = 1 := by
    have heq : HermFrobenius.ofIsHermitian Xn hXnH = t⁻¹ • HermFrobenius.ofIsHermitian X hX := by
      ext i j; simp [Xn]
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le), inv_mul_cancel₀ htpos.ne']
  exact ⟨hXnH, hXn_rk, hXn_norm, by dsimp [Xn]; rw [smul_smul, mul_inv_cancel₀ htpos.ne', one_smul]⟩

private lemma exists_unitFrame_repr_of_isHermitian {n r : ℕ} (hrn : r ≤ n)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian) (hrk : X.rank ≤ r) :
    ∃ (U : Matrix (Fin n) (Fin r) ℂ) (lam : EuclideanSpace ℝ (Fin r)),
      Uᴴ * U = 1 ∧ X = frameMatrix U lam ∧ ‖lam‖ = ‖HermFrobenius.ofIsHermitian X hX‖ := by
  classical
  let Snz : Finset (Fin n) := Finset.univ.filter fun i ↦ hX.eigenvalues i ≠ 0
  have hSnz_card : Snz.card = X.rank := by
    rw [hX.rank_eq_card_non_zero_eigs]; simpa [Snz] using (Fintype.card_coe Snz).symm
  have hcompl_card : r - Snz.card ≤ (Snzᶜ).card := by
    have hc := Snz.card_compl; simp only [Fintype.card_fin] at hc; omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcompl_card
  have hdisj : Disjoint Snz T :=
    Finset.disjoint_left.mpr fun x hx hxT ↦ (Finset.mem_compl.mp (hT_sub hxT)) hx
  have hcard_union : (Snz ∪ T).card = r := by
    rw [Finset.card_union_of_disjoint hdisj, hT_card]; omega
  let e : Fin r ≃ ↥(Snz ∪ T) := ((Snz ∪ T).equivFin.trans (finCongr hcard_union)).symm
  let U : Matrix (Fin n) (Fin r) ℂ := Matrix.of fun i k ↦ (hX.eigenvectorBasis (e k).1).ofLp i
  let lam : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun k ↦ hX.eigenvalues (e k).1
  have hU : Uᴴ * U = 1 := by
    ext j k
    have hmul : (Uᴴ * U) j k = ∑ i : Fin n, star (U i j) * U i k := by simp [Matrix.mul_apply]
    have hinner : ∑ i : Fin n, star (U i j) * U i k =
        ⟪hX.eigenvectorBasis (e j).1, hX.eigenvectorBasis (e k).1⟫_ℂ := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
        simp [U, RCLike.inner_apply]; ring
    rw [hmul, hinner, orthonormal_iff_ite.mp hX.eigenvectorBasis.orthonormal]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : (e j).1 ≠ (e k).1 := fun h ↦ hjk (e.injective (Subtype.ext h)); simp [hjk, hne]
  have hXeq : X = frameMatrix U lam := by
    ext i j; rw [hX.apply_eq_sum_eigenvalues]
    have hzero_out : ∀ p ∈ (Snz ∪ T)ᶜ, (hX.eigenvalues p : ℂ) *
        (hX.eigenvectorBasis p).ofLp i * star ((hX.eigenvectorBasis p).ofLp j) = 0 := by
      intro p hp
      have heig0 : hX.eigenvalues p = 0 := by
        by_contra hne
        exact (Finset.mem_compl.mp hp)
          (Finset.mem_union_left T (Finset.mem_filter.mpr ⟨by simp, hne⟩))
      simp [heig0]
    trans ∑ p : Fin n, (hX.eigenvalues p : ℂ) * (hX.eigenvectorBasis p).ofLp i *
        star ((hX.eigenvectorBasis p).ofLp j)
    · exact Finset.sum_congr rfl fun p _ ↦ by
        rw [hX.eigenvectorUnitary_apply, hX.eigenvectorUnitary_apply]; rfl
    · rw [← Finset.sum_add_sum_compl (Snz ∪ T), Finset.sum_eq_zero hzero_out, add_zero,
        ← Finset.sum_coe_sort (Snz ∪ T), ← e.sum_comp, frameMatrix, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [U, lam, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply,
        Matrix.of_apply]; ring
  refine ⟨U, lam, hU, hXeq, ?_⟩
  rw [← norm_ofIsHermitian_frameMatrix hU lam, norm_ofIsHermitian_eq_matrixFrobNorm,
    norm_ofIsHermitian_eq_matrixFrobNorm, hXeq]

section CoveringAndExtension

open scoped Matrix.Norms.L2Operator

private lemma exists_covering_nets {n r : ℕ} (hn : 1 ≤ n) :
    ∃ (NU : Finset (Matrix (Fin n) (Fin r) ℂ)) (Nlam : Finset (EuclideanSpace ℝ (Fin r))),
      (∀ U₀ ∈ NU, U₀ᴴ * U₀ = 1) ∧
      (∀ U : Matrix (Fin n) (Fin r) ℂ, Uᴴ * U = 1 → ∃ U₀ ∈ NU, ‖U - U₀‖ ≤ 1 / 32768) ∧
      (∀ lam₀ ∈ Nlam, ‖lam₀‖ = 1) ∧
      (∀ lam : EuclideanSpace ℝ (Fin r), ‖lam‖ = 1 → ∃ lam₀ ∈ Nlam, ‖lam - lam₀‖ ≤ 1 / 8192) ∧
      (NU.card : ℝ) * (Nlam.card : ℝ) ≤ (65537 : ℝ) ^ (5 * n * r) := by
  classical
  let E := EuclideanSpace ℂ (Fin r) →L[ℝ] EuclideanSpace ℂ (Fin n)
  let Φ : Matrix (Fin n) (Fin r) ℂ → E := fun U ↦
    (U.toEuclideanLin.toContinuousLinearMap).restrictScalars ℝ
  have hΦ_sub (U U₀ : Matrix (Fin n) (Fin r) ℂ) : Φ (U - U₀) = Φ U - Φ U₀ := by
    ext x; simp [Φ, map_sub]
  have hΦ_norm (U : Matrix (Fin n) (Fin r) ℂ) : ‖Φ U‖ = ‖U‖ := by
    rw [ContinuousLinearMap.norm_restrictScalars, Matrix.l2_opNorm_def]; rfl
  let AU : Set (Matrix (Fin n) (Fin r) ℂ) := {U | Uᴴ * U = 1}
  have hAU_ball : Φ '' AU ⊆ Metric.closedBall (0 : E) 1 := by
    rintro _ ⟨U, hU, rfl⟩; rw [mem_closedBall_zero_iff, hΦ_norm]
    have hnorm2 : ‖U‖ * ‖U‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hU]; exact Matrix.l2_opNorm_one_le
    exact le_of_sq_le_sq (by simpa [sq] using hnorm2) zero_le_one
  obtain ⟨NE, hNE_sub, hNE_cov, hNE_card⟩ := exists_finset_isCover_of_subset_closedBall
    (E := E) (r := 1) (ε := (1 / 32768 : ℝ≥0)) (by norm_num) hAU_ball
  obtain ⟨Nlam, hNlam_sub, hNlam_cov, hNlam_card⟩ := exists_finset_isCover_sphere
    (E := EuclideanSpace ℝ (Fin r)) (η := (1 / 8192 : ℝ≥0)) (by norm_num)
  let pick (T : {T : E // T ∈ NE}) : Matrix (Fin n) (Fin r) ℂ :=
    Classical.choose (show ∃ U ∈ AU, Φ U = T.1 from hNE_sub T.2)
  let NU : Finset (Matrix (Fin n) (Fin r) ℂ) := NE.attach.image pick
  have hdimE : Module.finrank ℝ E = 4 * n * r := by
    have h1 := LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
      (E := EuclideanSpace ℂ (Fin r)) (F' := EuclideanSpace ℂ (Fin n))).symm
    have hfin (k : ℕ) : Module.finrank ℝ (EuclideanSpace ℂ (Fin k)) = 2 * k := by
      rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    rw [h1, Module.finrank_linearMap, hfin r, hfin n]; ring
  refine ⟨NU, Nlam, ?_, ?_, fun lam₀ hlam₀ ↦ by simpa [Metric.mem_sphere] using hNlam_sub hlam₀,
      ?_, ?_⟩
  · intro U₀ hU₀; obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hU₀
    exact (Classical.choose_spec (show ∃ U ∈ AU, Φ U = T.1 from hNE_sub T.2)).1
  · intro U hU
    have hmem := (Metric.isCover_iff_subset_iUnion_closedBall.mp hNE_cov) ⟨U, hU, rfl⟩
    rw [Set.mem_iUnion₂] at hmem; obtain ⟨T, hT, hdist⟩ := hmem
    have hspec := Classical.choose_spec (show ∃ U ∈ AU, Φ U = T from hNE_sub hT)
    refine ⟨pick ⟨T, hT⟩, Finset.mem_image_of_mem pick (Finset.mem_attach NE ⟨T, hT⟩), ?_⟩
    rw [← hΦ_norm, hΦ_sub, hspec.2]; simpa [dist_eq_norm] using hdist
  · intro lam hlam
    have hmem := (Metric.isCover_iff_subset_iUnion_closedBall.mp hNlam_cov)
      (by simpa [Metric.mem_sphere])
    rw [Set.mem_iUnion₂] at hmem; obtain ⟨lam₀, hlam₀, hdist⟩ := hmem
    exact ⟨lam₀, hlam₀, by simpa [dist_eq_norm] using hdist⟩
  · have hNU_num : (NU.card : ℝ) ≤ (65537 : ℝ) ^ (4 * n * r) := by
      have hcard_le : (NU.card : ℝ) ≤ (NE.card : ℝ) := by
        exact_mod_cast (Finset.card_image_le (f := pick) (s := NE.attach)).trans_eq
          Finset.card_attach
      refine hcard_le.trans (hNE_card.trans_eq ?_); rw [hdimE]; norm_num
    have hNlam_num : (Nlam.card : ℝ) ≤ (65537 : ℝ) ^ (n * r) := by
      have h1 : (Nlam.card : ℝ) ≤ (16385 : ℝ) ^ r := by
        refine hNlam_card.trans_eq ?_; rw [finrank_euclideanSpace_fin]; norm_num
      exact h1.trans (calc (16385 : ℝ) ^ r ≤ (65537 : ℝ) ^ r := by gcongr; norm_num
        _ ≤ (65537 : ℝ) ^ (n * r) := pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left r hn))
    calc (NU.card : ℝ) * (Nlam.card : ℝ)
        ≤ (65537 : ℝ) ^ (4 * n * r) * (65537 : ℝ) ^ (n * r) :=
          mul_le_mul hNU_num hNlam_num (Nat.cast_nonneg _) (by positivity)
      _ = (65537 : ℝ) ^ (5 * n * r) := by rw [← pow_add]; ring_nf

private lemma l2_opNorm_le_one_of_conjTranspose_mul_self {n r : ℕ}
    {W : Matrix (Fin n) (Fin r) ℂ} (hW : Wᴴ * W = 1) : ‖W‖ ≤ 1 := by
  have h2 : ‖W‖ * ‖W‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hW]; exact Matrix.l2_opNorm_one_le
  exact le_of_sq_le_sq (by simpa [sq] using h2) zero_le_one

private lemma matrixFrobNorm_diagonal_eq_one {r : ℕ} {lam₀ : EuclideanSpace ℝ (Fin r)}
    (hlam₀ : ‖lam₀‖ = 1) :
    Matrix.matrixFrobNorm (Matrix.diagonal fun k : Fin r ↦ (lam₀ k : ℂ)) = 1 := by
  refine (sq_eq_sq₀ (Matrix.matrixFrobNorm_nonneg _) zero_le_one).mp ?_
  rw [Matrix.matrixFrobNorm_sq, one_pow,
    ← show ∑ k : Fin r, lam₀ k ^ 2 = 1 by rw [← EuclideanSpace.real_norm_sq_eq, hlam₀, one_pow]]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k (fun _ _ hjk ↦ by simp [Ne.symm hjk]) (by simp)]; simp [pow_two]

private lemma frameMatrix_polarization {n r : ℕ} (U U₀ : Matrix (Fin n) (Fin r) ℂ)
    (lam₀ : EuclideanSpace ℝ (Fin r)) :
    let Wp : Matrix (Fin n) (Fin r) ℂ := (32768 : ℂ) • (U - U₀) + (2⁻¹ : ℂ) • (U + U₀)
    let Wm : Matrix (Fin n) (Fin r) ℂ := (32768 : ℂ) • (U - U₀) - (2⁻¹ : ℂ) • (U + U₀)
    frameMatrix U lam₀ - frameMatrix U₀ lam₀ =
      ((65536 : ℝ)⁻¹) • (frameMatrix Wp lam₀ - frameMatrix Wm lam₀) := by
  intro Wp Wm; let D₀ : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun k ↦ (lam₀ k : ℂ)
  have hWpH : Wpᴴ = (32768 : ℂ) • (Uᴴ - U₀ᴴ) + (2⁻¹ : ℂ) • (Uᴴ + U₀ᴴ) := by
    simp [Wp, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul]
  have hWmH : Wmᴴ = (32768 : ℂ) • (Uᴴ - U₀ᴴ) - (2⁻¹ : ℂ) • (Uᴴ + U₀ᴴ) := by
    simp [Wm, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul]
  have hdiff : frameMatrix Wp lam₀ - frameMatrix Wm lam₀ =
      (65536 : ℂ) • (frameMatrix U lam₀ - frameMatrix U₀ lam₀) := by
    change Wp * D₀ * Wpᴴ - Wm * D₀ * Wmᴴ = (65536 : ℂ) • (U * D₀ * Uᴴ - U₀ * D₀ * U₀ᴴ)
    rw [hWpH, hWmH]
    simp only [Wp, Wm, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul]; norm_num; module
  rw [hdiff, ← smul_assoc, Complex.real_smul]; norm_num

private lemma bddAbove_sop_hr {m n r : ℕ} (vLp : Fin m → EuclideanSpace ℂ (Fin n)) :
    BddAbove (sop vLp ''
      {X | ∃ hX : X.IsHermitian, X.rank ≤ r ∧ ‖HermFrobenius.ofIsHermitian X hX‖ ≤ 1}) := by
  refine ⟨(1 / (m : ℝ)) * ∑ j : Fin (m / 2),
    (‖vLp ⟨2 * j.1, by omega⟩‖ ^ 2 + ‖vLp ⟨2 * j.1 + 1, by omega⟩‖ ^ 2), ?_⟩
  rintro _ ⟨X, ⟨hX, _, hnorm⟩, rfl⟩
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  rw [phaseLiftSymmOp_apply, phaseLiftOp_apply, phaseLiftOp_apply,
    ← HermFrobenius.toMatrix_ofIsHermitian X hX, hermTraceInner_def, hermTraceInner_def,
    ← HermFrobenius.inner_eq_re_trace_mul, ← HermFrobenius.inner_eq_re_trace_mul]
  have hnorm_v (w : EuclideanSpace ℂ (Fin n)) : ‖HermFrobenius.outerSelf w‖ = ‖w‖ ^ 2 :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      rw [HermFrobenius.norm_sq_eq_re_trace_sq, ← hermTraceInner_def, hermTraceInner_outerSelf,
        inner_self_eq_norm_sq_to_K]; norm_num
  have h1 := abs_real_inner_le_norm (HermFrobenius.ofIsHermitian X hX)
    (HermFrobenius.outerSelf (vLp ⟨2 * j.1, by omega⟩))
  have h2 := abs_real_inner_le_norm (HermFrobenius.ofIsHermitian X hX)
    (HermFrobenius.outerSelf (vLp ⟨2 * j.1 + 1, by omega⟩))
  rw [hnorm_v] at h1 h2
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
  nlinarith [sq_nonneg ‖vLp ⟨2 * j.1, by omega⟩‖, sq_nonneg ‖vLp ⟨2 * j.1 + 1, by omega⟩‖]

private lemma hasPhaseLiftRIP_of_net_bounds {m n r : ℕ} (hrn : r ≤ n)
    {NU : Finset (Matrix (Fin n) (Fin r) ℂ)} {Nlam : Finset (EuclideanSpace ℝ (Fin r))}
    (hNU_orth : ∀ U₀ ∈ NU, U₀ᴴ * U₀ = 1)
    (hNU_cov : ∀ U : Matrix (Fin n) (Fin r) ℂ, Uᴴ * U = 1 → ∃ U₀ ∈ NU, ‖U - U₀‖ ≤ 1 / 32768)
    (hNlam_norm : ∀ lam₀ ∈ Nlam, ‖lam₀‖ = 1)
    (hNlam_cov :
      ∀ lam : EuclideanSpace ℝ (Fin r), ‖lam‖ = 1 → ∃ lam₀ ∈ Nlam, ‖lam - lam₀‖ ≤ 1 / 8192)
    {v : Fin m → Fin n → ℂ}
    (hv_low : ∀ U₀ ∈ NU, ∀ lam₀ ∈ Nlam,
      1 / 240 < sop (fun l ↦ WithLp.toLp 2 (v l)) (frameMatrix U₀ lam₀))
    (hv_up : ∀ U₀ ∈ NU, ∀ lam₀ ∈ Nlam,
      sop (fun l ↦ WithLp.toLp 2 (v l)) (frameMatrix U₀ lam₀) < 4) :
    HasPhaseLiftRIP (fun l ↦ WithLp.toLp 2 (v l)) r (1 / 400) 5 := by
  let vLp : Fin m → EuclideanSpace ℂ (Fin n) := fun l ↦ WithLp.toLp 2 (v l)
  let Sop := sop vLp
  have hSop_nonneg (X : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ Sop X := by
    dsimp [Sop, sop]; positivity
  have hSop_add (X Y : Matrix (Fin n) (Fin n) ℂ) : Sop (X + Y) ≤ Sop X + Sop Y := by
    simp only [Sop, sop, phaseLiftSymmOp_add, Pi.add_apply]
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _) (by positivity)
  have hSop_smul (a : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : Sop (a • X) = |a| * Sop X := by
    simp only [Sop, sop, phaseLiftSymmOp_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
      ← Finset.mul_sum]; ring
  have hSop_sub (X Y : Matrix (Fin n) (Fin n) ℂ) : Sop (X - Y) ≤ Sop X + Sop Y := by
    rw [sub_eq_add_neg, show -Y = (-1 : ℝ) • Y by simp]
    exact (hSop_add X _).trans_eq (by rw [hSop_smul, abs_neg, abs_one, one_mul])
  let Hr : Set (Matrix (Fin n) (Fin n) ℂ) :=
    {X | ∃ hX : X.IsHermitian, X.rank ≤ r ∧ ‖HermFrobenius.ofIsHermitian X hX‖ ≤ 1}
  have hHr_bdd : BddAbove (Sop '' Hr) := bddAbove_sop_hr vLp
  let M : ℝ := sSup (Sop '' Hr)
  have hM_nonneg : 0 ≤ M :=
    (hSop_nonneg 0).trans (le_csSup hHr_bdd ⟨0, ⟨Matrix.isHermitian_zero, by simp, by simp⟩, rfl⟩)
  have hSop_scale {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian)
      (htpos : 0 < ‖HermFrobenius.ofIsHermitian X hX‖) :
      Sop X = ‖HermFrobenius.ofIsHermitian X hX‖ *
        Sop (‖HermFrobenius.ofIsHermitian X hX‖⁻¹ • X) := by
    nth_rw 1 [show X = ‖HermFrobenius.ofIsHermitian X hX‖ •
        (‖HermFrobenius.ofIsHermitian X hX‖⁻¹ • X) by
      rw [smul_smul, mul_inv_cancel₀ htpos.ne', one_smul]]
    rw [hSop_smul, abs_of_pos htpos]
  have hSop_le_mul_M {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian) (hrk : X.rank ≤ r) :
      Sop X ≤ M * ‖HermFrobenius.ofIsHermitian X hX‖ := by
    let t := ‖HermFrobenius.ofIsHermitian X hX‖
    rcases eq_or_lt_of_le (norm_nonneg (HermFrobenius.ofIsHermitian X hX)) with ht0 | htpos
    · have hX0 : X = 0 := by simpa using congrArg HermFrobenius.toMatrix (norm_eq_zero.mp ht0.symm)
      rw [← ht0]; simp [Sop, sop, hX0]
    · obtain ⟨hXnH, hXn_rk, hXn_norm, _⟩ := exists_unit_scale_of_isHermitian hX hrk htpos
      have hle : Sop (t⁻¹ • X) ≤ M := le_csSup hHr_bdd ⟨t⁻¹ • X, ⟨hXnH, hXn_rk, hXn_norm.le⟩, rfl⟩
      rw [hSop_scale hX htpos]
      exact (mul_le_mul_of_nonneg_left hle htpos.le).trans_eq (mul_comm _ _)
  have hunit_close {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian) (hrk : X.rank ≤ r)
      (hnorm : ‖HermFrobenius.ofIsHermitian X hX‖ = 1) :
      ∃ U₀ ∈ NU, ∃ lam₀ ∈ Nlam, Sop (X - frameMatrix U₀ lam₀) ≤ M / 4096 := by
    obtain ⟨U, lam, hU, rfl, hlam_norm⟩ := exists_unitFrame_repr_of_isHermitian hrn hX hrk
    obtain ⟨U₀, hU₀, hUd⟩ := hNU_cov U hU
    obtain ⟨lam₀, hlam₀, hlamd⟩ := hNlam_cov lam (hlam_norm.trans hnorm)
    have hZ₁_le : Sop (frameMatrix U (lam - lam₀)) ≤ M / 8192 := by
      have h1 := hSop_le_mul_M (isHermitian_frameMatrix U (lam - lam₀))
        (rank_frameMatrix_le U (lam - lam₀))
      rw [norm_ofIsHermitian_frameMatrix hU (lam - lam₀)] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hlamd hM_nonneg).trans_eq (by ring))
    let Wp : Matrix (Fin n) (Fin r) ℂ := (32768 : ℂ) • (U - U₀) + (2⁻¹ : ℂ) • (U + U₀)
    let Wm : Matrix (Fin n) (Fin r) ℂ := (32768 : ℂ) • (U - U₀) - (2⁻¹ : ℂ) • (U + U₀)
    have hW_norm (s : ℝ) (hs : |s| = 2⁻¹) : ‖(32768 : ℂ) • (U - U₀) + (s : ℂ) • (U + U₀)‖ ≤ 2 :=
      calc ‖(32768 : ℂ) • (U - U₀) + (s : ℂ) • (U + U₀)‖
          ≤ ‖(32768 : ℂ) • (U - U₀)‖ + ‖(s : ℂ) • (U + U₀)‖ := norm_add_le _ _
        _ = 32768 * ‖U - U₀‖ + 2⁻¹ * ‖U + U₀‖ := by
            rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, hs]; norm_num
        _ ≤ 32768 * (1 / 32768) + 2⁻¹ * (‖U‖ + ‖U₀‖) := by gcongr; exact norm_add_le U U₀
        _ ≤ 2 := by linarith [l2_opNorm_le_one_of_conjTranspose_mul_self hU,
            l2_opNorm_le_one_of_conjTranspose_mul_self (hNU_orth U₀ hU₀)]
    have hSop_frame (W : Matrix (Fin n) (Fin r) ℂ) (hW : ‖W‖ ≤ 2) :
        Sop (frameMatrix W lam₀) ≤ 4 * M := by
      have hfrob : Matrix.matrixFrobNorm (frameMatrix W lam₀) ≤ 4 :=
        calc Matrix.matrixFrobNorm (W * Matrix.diagonal (fun k ↦ (lam₀ k : ℂ)) * Wᴴ)
            ≤ Matrix.matrixFrobNorm (W * Matrix.diagonal (fun k ↦ (lam₀ k : ℂ))) * ‖Wᴴ‖ :=
              Matrix.matrixFrobNorm_mul_le_mul_l2_opNorm _ _
          _ ≤ (‖W‖ * Matrix.matrixFrobNorm (Matrix.diagonal fun k : Fin r ↦ (lam₀ k : ℂ))) *
                ‖W‖ := by
              rw [Matrix.l2_opNorm_conjTranspose]
              exact mul_le_mul_of_nonneg_right
                (Matrix.matrixFrobNorm_mul_le_l2_opNorm_mul _ _) (norm_nonneg W)
          _ ≤ (2 * 1) * 2 := by rw [matrixFrobNorm_diagonal_eq_one (hNlam_norm lam₀ hlam₀)]; gcongr
          _ = 4 := by norm_num
      have h1 := hSop_le_mul_M (isHermitian_frameMatrix W lam₀) (rank_frameMatrix_le W lam₀)
      rw [norm_ofIsHermitian_eq_matrixFrobNorm] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hfrob hM_nonneg).trans_eq (mul_comm _ _))
    have hZ₂_le : Sop (frameMatrix U lam₀ - frameMatrix U₀ lam₀) ≤ M / 8192 := by
      rw [frameMatrix_polarization U U₀ lam₀, hSop_smul, abs_of_nonneg (by positivity)]
      have hWp : ‖Wp‖ ≤ 2 := by simpa [Wp] using hW_norm (2⁻¹) (by norm_num)
      have hWm : ‖Wm‖ ≤ 2 := by convert hW_norm (-2⁻¹) (by norm_num) using 2; simp [Wm]; abel
      have hsub := (hSop_sub (frameMatrix Wp lam₀) (frameMatrix Wm lam₀)).trans
        (add_le_add (hSop_frame Wp hWp) (hSop_frame Wm hWm))
      dsimp only [Wp, Wm] at hsub; linarith
    have hsplit : frameMatrix U lam - frameMatrix U₀ lam₀ =
        frameMatrix U (lam - lam₀) + (frameMatrix U lam₀ - frameMatrix U₀ lam₀) := by
      ext i j; simp [frameMatrix, Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_sub_distrib,
        mul_sub, sub_mul]
    refine ⟨U₀, hU₀, lam₀, hlam₀, ?_⟩; rw [hsplit]; exact (hSop_add _ _).trans (by linarith)
  have hM_le_5 : M ≤ 5 := by
    have hM_le_4 : M ≤ 4 + M / 4096 := by
      refine csSup_le ⟨Sop 0, 0, ⟨Matrix.isHermitian_zero, by simp, by simp⟩, rfl⟩ ?_
      rintro _ ⟨X, ⟨hX, hrk, hnorm⟩, rfl⟩; let t := ‖HermFrobenius.ofIsHermitian X hX‖
      rcases eq_or_lt_of_le (norm_nonneg (HermFrobenius.ofIsHermitian X hX)) with ht0 | htpos
      · have hX0 : X = 0 := by
          simpa using congrArg HermFrobenius.toMatrix (norm_eq_zero.mp ht0.symm)
        simp only [Sop, sop, hX0, phaseLiftSymmOp_zero, Pi.zero_apply, abs_zero,
          Finset.sum_const_zero, mul_zero]; linarith
      · obtain ⟨hXnH, hXn_rk, hXn_norm, _⟩ := exists_unit_scale_of_isHermitian hX hrk htpos
        obtain ⟨U₀, hU₀, lam₀, hlam₀, hclose⟩ := hunit_close hXnH hXn_rk hXn_norm
        have hXn_le : Sop (t⁻¹ • X) ≤ 4 + M / 4096 := by
          have htri := hSop_add (frameMatrix U₀ lam₀) (t⁻¹ • X - frameMatrix U₀ lam₀)
          rw [add_sub_cancel] at htri; linarith [hv_up U₀ hU₀ lam₀ hlam₀]
        rw [hSop_scale hX htpos]
        exact (mul_le_mul hnorm hXn_le (hSop_nonneg _) zero_le_one).trans_eq (one_mul _)
    linarith
  rw [hasPhaseLiftRIP_iff]; intro X hX hrk; let t := ‖HermFrobenius.ofIsHermitian X hX‖
  rcases eq_or_lt_of_le (norm_nonneg (HermFrobenius.ofIsHermitian X hX)) with ht0 | htpos
  · have hX0 : X = 0 := by simpa using congrArg HermFrobenius.toMatrix (norm_eq_zero.mp ht0.symm)
    rw [← ht0]; simp [hX0]
  · obtain ⟨hXnH, hXn_rk, hXn_norm, _⟩ := exists_unit_scale_of_isHermitian hX hrk htpos
    obtain ⟨U₀, hU₀, lam₀, hlam₀, hclose⟩ := hunit_close hXnH hXn_rk hXn_norm
    have hlow_Xn : (1 / 400 : ℝ) ≤ Sop (t⁻¹ • X) := by
      have htri := hSop_sub (t⁻¹ • X) (t⁻¹ • X - frameMatrix U₀ lam₀)
      rw [sub_sub_cancel] at htri; linarith [hv_low U₀ hU₀ lam₀ hlam₀]
    have hup_Xn : Sop (t⁻¹ • X) ≤ 5 :=
      (hSop_le_mul_M hXnH hXn_rk).trans (by rw [hXn_norm, mul_one]; exact hM_le_5)
    change (1 / 400 : ℝ) * t ≤ Sop X ∧ Sop X ≤ 5 * t
    rw [hSop_scale hX htpos]; exact ⟨by nlinarith, by nlinarith⟩

end CoveringAndExtension

/-! ### 5. Gaussian `PhaseLift` RIP and Candès–Li Exact Recovery -/

/-- **Gaussian `ℓ¹`/Frobenius restricted isometry property for `PhaseLift`**: there exist universal
constants `c, C, d, D > 0` such that whenever `1 ≤ r ≤ n` and `m ≥ C * n * r`, i.i.d. standard
complex Gaussian vectors satisfy `HasPhaseLiftRIP v r d D` with probability at least
`1 - Real.exp (-c * m)`. -/
theorem gaussian_hasPhaseLiftRIP :
    ∃ c > 0, ∃ C > 0, ∃ d > 0, ∃ D > 0,
      ∀ {n m r : ℕ}, 1 ≤ r → r ≤ n → C * (n : ℝ) * (r : ℝ) ≤ (m : ℝ) →
        1 - Real.exp (-c * (m : ℝ)) ≤
          (Measure.pi fun _ : Fin m ↦
            TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
            {v | HasPhaseLiftRIP (fun k ↦ WithLp.toLp 2 (v k)) r d D} := by
  refine ⟨1 / 19200, by norm_num, 1651200, by norm_num, 1 / 400, by norm_num, 5, by norm_num, ?_⟩
  intro n m r hr hrn hm_cond
  have hn1 : 1 ≤ n := hr.trans hrn
  have hnr1 : (1 : ℝ) ≤ (n : ℝ) * (r : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ n * r)
  have hm_ge : (1651200 : ℝ) ≤ (m : ℝ) := by nlinarith
  have hm4 : 4 ≤ m := by exact_mod_cast (show (4 : ℝ) ≤ (m : ℝ) by linarith)
  let μ : Measure (Fin n → ℂ) := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  let ℙm : Measure (Fin m → Fin n → ℂ) := Measure.pi fun _ ↦ μ
  have hprobμ := isProbabilityMeasure_properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  have hprobP : IsProbabilityMeasure ℙm := inferInstance
  obtain ⟨NU, Nlam, hNU_orth, hNU_cov, hNlam_norm, hNlam_cov, hcard⟩ :=
    exists_covering_nets (n := n) (r := r) hn1
  let badLow (U₀ : Matrix (Fin n) (Fin r) ℂ) (lam₀ : EuclideanSpace ℝ (Fin r)) :
      Set (Fin m → Fin n → ℂ) :=
    {v | sop (fun l ↦ WithLp.toLp 2 (v l)) (frameMatrix U₀ lam₀) ≤ 1 / 240}
  let badUp (U₀ : Matrix (Fin n) (Fin r) ℂ) (lam₀ : EuclideanSpace ℝ (Fin r)) :
      Set (Fin m → Fin n → ℂ) :=
    {v | 4 ≤ sop (fun l ↦ WithLp.toLp 2 (v l)) (frameMatrix U₀ lam₀)}
  let bad : Set (Fin m → Fin n → ℂ) := ⋃ U₀ ∈ NU, ⋃ lam₀ ∈ Nlam, (badLow U₀ lam₀ ∪ badUp U₀ lam₀)
  let good : Set (Fin m → Fin n → ℂ) :=
    {v | HasPhaseLiftRIP (fun k ↦ WithLp.toLp 2 (v k)) r (1 / 400) 5}
  have hsub_compl : goodᶜ ⊆ bad := by
    intro v hv; by_contra hnb; apply hv
    refine hasPhaseLiftRIP_of_net_bounds hrn hNU_orth hNU_cov hNlam_norm hNlam_cov
      (fun U₀ hU₀ lam₀ hlam₀ ↦ by_contra fun hle ↦
        hnb (Set.mem_biUnion hU₀ (Set.mem_biUnion hlam₀ (Or.inl (not_lt.mp hle)))))
      (fun U₀ hU₀ lam₀ hlam₀ ↦ by_contra fun hge ↦
        hnb (Set.mem_biUnion hU₀ (Set.mem_biUnion hlam₀ (Or.inr (not_lt.mp hge)))))
  have hbad_le : ℙm.real bad ≤ Real.exp (-(1 / 19200 : ℝ) * (m : ℝ)) := by
    have hsum_le :
        ℙm.real bad ≤ (NU.card : ℝ) * (Nlam.card : ℝ) * (2 * Real.exp (-(m : ℝ) / 9600)) :=
      calc ℙm.real bad
          ≤ ∑ U₀ ∈ NU, ℙm.real (⋃ lam₀ ∈ Nlam, (badLow U₀ lam₀ ∪ badUp U₀ lam₀)) :=
            measureReal_biUnion_finset_le NU _
        _ ≤ ∑ U₀ ∈ NU, ∑ lam₀ ∈ Nlam, ℙm.real (badLow U₀ lam₀ ∪ badUp U₀ lam₀) :=
            Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le Nlam _
        _ ≤ ∑ _ ∈ NU, ∑ _ ∈ Nlam, (2 * Real.exp (-(m : ℝ) / 9600)) :=
            Finset.sum_le_sum fun U₀ hU₀ ↦ Finset.sum_le_sum fun lam₀ hlam₀ ↦ by
              have ht := single_unitFrame_tail_bounds hm4 (hNU_orth U₀ hU₀) (hNlam_norm lam₀ hlam₀)
              exact (measureReal_union_le (badLow U₀ lam₀) (badUp U₀ lam₀)).trans
                (by linarith [ht.1, ht.2])
        _ = (NU.card : ℝ) * (Nlam.card : ℝ) * (2 * Real.exp (-(m : ℝ) / 9600)) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hexp17 : (65537 : ℝ) ≤ Real.exp 17 := by
      have hpow : (2 : ℝ) ^ 17 < (Real.exp 1) ^ 17 :=
        pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul, mul_one] at hpow; norm_num at hpow; linarith
    have hexp_card : (NU.card : ℝ) * (Nlam.card : ℝ) * 2 ≤ Real.exp (86 * (n : ℝ) * (r : ℝ)) := by
      have h1 : (NU.card : ℝ) * (Nlam.card : ℝ) ≤ Real.exp (85 * (n : ℝ) * (r : ℝ)) :=
        calc (NU.card : ℝ) * (Nlam.card : ℝ) ≤ (65537 : ℝ) ^ (5 * n * r) := hcard
          _ ≤ (Real.exp 17) ^ (5 * n * r) := pow_le_pow_left₀ (by positivity) hexp17 _
          _ = Real.exp (85 * (n : ℝ) * (r : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      calc (NU.card : ℝ) * (Nlam.card : ℝ) * 2
          ≤ Real.exp (85 * (n : ℝ) * (r : ℝ)) * Real.exp 1 :=
            mul_le_mul h1 Real.exp_one_gt_two.le (by positivity) (by positivity)
        _ = Real.exp (85 * (n : ℝ) * (r : ℝ) + 1) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (86 * (n : ℝ) * (r : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    calc ℙm.real bad
        ≤ (NU.card : ℝ) * (Nlam.card : ℝ) * 2 * Real.exp (-(m : ℝ) / 9600) := by linarith
      _ ≤ Real.exp (86 * (n : ℝ) * (r : ℝ)) * Real.exp (-(m : ℝ) / 9600) := by gcongr
      _ = Real.exp (86 * (n : ℝ) * (r : ℝ) - (m : ℝ) / 9600) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(1 / 19200 : ℝ) * (m : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have huniv : (1 : ℝ) ≤ ℙm.real good + ℙm.real goodᶜ := by
    simpa [Set.union_compl_self, probReal_univ] using measureReal_union_le (μ := ℙm) good goodᶜ
  have hcompl_le : ℙm.real goodᶜ ≤ ℙm.real bad :=
    measureReal_mono hsub_compl (measure_ne_top ℙm bad)
  linarith

/-- **Candès–Li `PhaseLift` exact recovery from `O(n)` complex Gaussian measurements**: for all
`n ≥ 1` and `m ≥ C * n`, i.i.d. standard complex Gaussian measurement vectors guarantee exact
trace-minimization recovery simultaneously for all signals `x_s : EuclideanSpace ℂ (Fin n)` with
probability at least `1 - Real.exp (-c * m)`. -/
theorem candes_li_phaseLift_recovery :
    ∃ c > 0, ∃ C > 0,
      ∀ {n m : ℕ}, 1 ≤ n → C * (n : ℝ) ≤ (m : ℝ) →
        1 - Real.exp (-c * (m : ℝ)) ≤
          (Measure.pi fun _ : Fin m ↦
            TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
            {v | ∀ (x_s : EuclideanSpace ℂ (Fin n)) {X : Matrix (Fin n) (Fin n) ℂ},
              X.PosSemidef →
              (∀ k : Fin m, phaseLiftOp (fun j ↦ WithLp.toLp 2 (v j)) X k =
                ‖⟪x_s, WithLp.toLp 2 (v k)⟫_ℂ‖ ^ 2) →
              (X.trace).re ≤ ((HermFrobenius.outerSelf x_s).toMatrix.trace).re →
              X = (HermFrobenius.outerSelf x_s).toMatrix} := by
  obtain ⟨c, hc, C₀, hC₀, d, hd, D, hD, hrip⟩ := gaussian_hasPhaseLiftRIP
  let r₀ : ℕ := Nat.floor (4 * D ^ 2 / d ^ 2) + 3
  have hr₀1 : 1 ≤ r₀ := by omega
  have hr₀_gt : 4 * D ^ 2 / d ^ 2 + 2 < (r₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (4 * D ^ 2 / d ^ 2)
    have hr₀R : (r₀ : ℝ) = ((Nat.floor (4 * D ^ 2 / d ^ 2) : ℕ) : ℝ) + 3 := by simp [r₀]
    linarith
  let C : ℝ := C₀ * (r₀ : ℝ) ^ 2
  refine ⟨c, hc, C, by positivity, fun {n m} hn hm ↦ ?_⟩
  by_cases hrn : r₀ ≤ n
  · have hr₀_ge1 : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀1
    have hm_rip : C₀ * (n : ℝ) * (r₀ : ℝ) ≤ (m : ℝ) :=
      (calc C₀ * (n : ℝ) * (r₀ : ℝ) = C₀ * (r₀ : ℝ) * (n : ℝ) := by ring
        _ ≤ C₀ * ((r₀ : ℝ) * (r₀ : ℝ)) * (n : ℝ) := by
            gcongr; exact le_mul_of_one_le_right (by positivity) hr₀_ge1
        _ = C * (n : ℝ) := by simp [C, sq]).trans hm
    exact (hrip hr₀1 hrn hm_rip).trans (measureReal_mono fun v hv x_s X hX hmeas htr ↦
      eq_outerSelf_of_hasPhaseLiftRIP hd hD hr₀_gt hv x_s hX hmeas htr)
  · have hnr : n ≤ r₀ := by omega
    let ι : Fin n → Fin r₀ := Fin.castLE hnr
    let μn : Measure (Fin n → ℂ) := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
    let μr : Measure (Fin r₀ → ℂ) := properComplexGaussianMeasure (0 : Fin r₀ → ℂ) 1
    let ℙn : Measure (Fin m → Fin n → ℂ) := Measure.pi fun _ ↦ μn
    let ℙr : Measure (Fin m → Fin r₀ → ℂ) := Measure.pi fun _ ↦ μr
    have hprob_μn := isProbabilityMeasure_properComplexGaussianMeasure (0 : Fin n → ℂ) 1
    have hprob_μr := isProbabilityMeasure_properComplexGaussianMeasure (0 : Fin r₀ → ℂ) 1
    have hprob_Pn : IsProbabilityMeasure ℙn := inferInstance
    have hprob_Pr : IsProbabilityMeasure ℙr := inferInstance
    have hmp_coord : MeasurePreserving (fun z : Fin r₀ → ℂ ↦ z ∘ ι) μr μn := by
      refine ⟨Measurable.of_eval fun i ↦ measurable_pi_apply (ι i), ?_⟩
      have hsub : (1 : Matrix (Fin r₀) (Fin r₀) ℂ).submatrix ι ι = 1 := by
        ext i j; simp [ι, Matrix.one_apply, Fin.castLE_inj]
      simpa [μr, μn, hsub] using map_comp_properComplexGaussianMeasure (0 : Fin r₀ → ℂ) .one ι
    let proj : (Fin m → Fin r₀ → ℂ) → (Fin m → Fin n → ℂ) := fun w k ↦ (w k) ∘ ι
    have hmp_proj : MeasurePreserving proj ℙr ℙn := measurePreserving_pi _ _ fun _ ↦ hmp_coord
    have hm_rip : C₀ * (r₀ : ℝ) * (r₀ : ℝ) ≤ (m : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact ((show C₀ * (r₀ : ℝ) * (r₀ : ℝ) = C * 1 by simp [C, sq]; ring).trans_le
        (by gcongr)).trans hm
    let J : Matrix (Fin r₀) (Fin n) ℂ := Matrix.of fun p i ↦ if p = ι i then 1 else 0
    have hJJ : Jᴴ * J = 1 := by
      ext i j; rw [Matrix.mul_apply]; by_cases hij : i = j
      · subst hij; rw [Matrix.one_apply_eq,
          Finset.sum_eq_single (ι i) (fun _ _ hp ↦ by simp [J, hp]) (by simp)]; simp [J]
      · rw [Matrix.one_apply_ne hij]; refine Finset.sum_eq_zero fun p _ ↦ ?_
        by_cases hp : p = ι i
        · subst hp; simp [J, show ι i ≠ ι j from fun h ↦ hij (Fin.castLE_injective hnr h)]
        · simp [J, hp]
    have hJmul (w : Fin r₀ → ℂ) : Jᴴ *ᵥ w = w ∘ ι := by
      ext i; simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, J, Matrix.of_apply,
        Function.comp_apply]
      rw [Finset.sum_eq_single (ι i) (fun _ _ hp ↦ by simp [hp]) (by simp)]; simp
    let goodN : Set (Fin m → Fin n → ℂ) :=
      {v | ∀ (x_s : EuclideanSpace ℂ (Fin n)) {X : Matrix (Fin n) (Fin n) ℂ}, X.PosSemidef →
        (∀ k : Fin m, phaseLiftOp (fun j ↦ WithLp.toLp 2 (v j)) X k =
          ‖⟪x_s, WithLp.toLp 2 (v k)⟫_ℂ‖ ^ 2) →
        (X.trace).re ≤ ((HermFrobenius.outerSelf x_s).toMatrix.trace).re →
        X = (HermFrobenius.outerSelf x_s).toMatrix}
    have hsub : {w : Fin m → Fin r₀ → ℂ |
        HasPhaseLiftRIP (fun k ↦ WithLp.toLp 2 (w k)) r₀ d D} ⊆ proj ⁻¹' goodN := by
      intro w hw; rw [Set.mem_preimage, Set.mem_ofPred_eq]; intro x_s X hX hmeas htr
      let X' : Matrix (Fin r₀) (Fin r₀) ℂ := J * X * Jᴴ
      let x_s' : EuclideanSpace ℂ (Fin r₀) := WithLp.toLp 2 (J *ᵥ x_s.ofLp)
      have hX' : X'.PosSemidef := hX.mul_mul_conjTranspose_same J
      have houter' : (HermFrobenius.outerSelf x_s').toMatrix =
          J * (HermFrobenius.outerSelf x_s).toMatrix * Jᴴ := by
        ext p q; simp only [HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply, Pi.star_apply,
          x_s', Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
          star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
      have htr' : (X'.trace).re ≤ ((HermFrobenius.outerSelf x_s').toMatrix.trace).re := by
        rw [show X'.trace = X.trace by dsimp [X']; rw [Matrix.trace_mul_cycle, hJJ, Matrix.one_mul],
          show (HermFrobenius.outerSelf x_s').toMatrix.trace =
              (HermFrobenius.outerSelf x_s).toMatrix.trace by
            rw [houter', Matrix.trace_mul_cycle, hJJ, Matrix.one_mul]]
        exact htr
      have hmeas' : ∀ k : Fin m,
          phaseLiftOp (fun j ↦ WithLp.toLp 2 (w j)) X' k = ‖⟪x_s', WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2 := by
        intro k
        have hinner : ⟪x_s', WithLp.toLp 2 (w k)⟫_ℂ = ⟪x_s, WithLp.toLp 2 (proj w k)⟫_ℂ := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, x_s', proj, Function.comp_apply,
            Matrix.mulVec, dotProduct, J, Matrix.of_apply, map_sum, map_mul, Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single (ι i) (fun _ _ hp ↦ by simp [hp]) (by simp)]; simp
        have hop : phaseLiftOp (fun j ↦ WithLp.toLp 2 (w j)) X' k =
            phaseLiftOp (fun j ↦ WithLp.toLp 2 (proj w j)) X k := by
          rw [phaseLiftOp_eq_re_dotProduct _ hX'.isHermitian,
            phaseLiftOp_eq_re_dotProduct _ hX.isHermitian]
          congr 1; dsimp [X', WithLp.toLp]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec]
          rw [show star (w k) ᵥ* J = star (Jᴴ *ᵥ w k) by
            simpa [Matrix.conjTranspose_conjTranspose] using (Matrix.star_mulVec Jᴴ (w k)).symm,
            hJmul (w k)]
        rw [hop, hmeas k, hinner]
      have hrec := eq_outerSelf_of_hasPhaseLiftRIP hd hD hr₀_gt hw x_s' hX' hmeas' htr'
      rw [houter'] at hrec
      have hmul := congrArg (fun M ↦ Jᴴ * M * J) hrec; dsimp [X'] at hmul
      calc X = Jᴴ * (J * X * Jᴴ) * J := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ J, hJJ,
              Matrix.one_mul, Matrix.mul_one]
        _ = Jᴴ * (J * (HermFrobenius.outerSelf x_s).toMatrix * Jᴴ) * J := hmul
        _ = (HermFrobenius.outerSelf x_s).toMatrix := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ J, hJJ,
              Matrix.one_mul, Matrix.mul_one]
    have hmap_le : ℙr.real (proj ⁻¹' goodN) ≤ ℙn.real goodN := by
      rw [Measure.real, Measure.real, ← hmp_proj.map_eq]
      exact ENNReal.toReal_mono (measure_ne_top _ _)
        (Measure.le_map_apply hmp_proj.measurable.aemeasurable goodN)
    exact (hrip hr₀1 le_rfl hm_rip).trans ((measureReal_mono hsub).trans hmap_le)

end Optimization
