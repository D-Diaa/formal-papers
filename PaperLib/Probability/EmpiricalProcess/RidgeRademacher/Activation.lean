module

public import PaperLib.Probability.EmpiricalProcess.RidgeRademacher.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Ridge-Activation Derivative Bounds for Sigmoid and Hyperbolic Tangent

Specializations of `PaperLib.Probability.EmpiricalProcess.RidgeRademacher.Basic` to higher-order
derivatives of `Real.sigmoid` and `Real.tanh`: uniform $O(N_p^{-1/2})$ empirical and population
Rademacher complexity bounds (`thm:rr-activation-sigmoid-tanh`), non-vacuity positive witnesses on
`Fin 2`, and a weight-bound sharpness witness on `Fin 1` (`prop:rr-activation-witnesses`).

## Main declarations

All public declarations live in `namespace PaperLib.ProbabilityTheory`:

- `exists_absEmpiricalRademacherComplexity_boundedRidgeDerivDict_sigmoid_le`,
  `exists_absEmpiricalRademacherComplexity_boundedRidgeDerivDict_tanh_le`:
  uniform $O(N_p^{-1/2})$ empirical bounds over multi-indices $|\beta| \le m$.
- `exists_absPopulationRademacherComplexity_boundedRidgeDerivDict_sigmoid_le`,
  `exists_absPopulationRademacherComplexity_boundedRidgeDerivDict_tanh_le`:
  uniform $O(N_p^{-1/2})$ population bounds for probability measures supported on $\{\|z\|_2 \le
  R_\Omega\}$.
- `exists_absEmpiricalRademacherComplexity_boundedRidgeDerivDict_sigmoid_pos`,
  `exists_absEmpiricalRademacherComplexity_boundedRidgeDerivDict_tanh_pos`,
  `exists_unbounded_boundedRidgeDerivDict_sigmoid`:
  non-vacuity and weight-bound sharpness witnesses.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace Pointwise ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Logistic Sigmoid and Hyperbolic Tangent Derivative Dictionaries -/

section SigmoidAndTanh

private lemma sigmoid_le_exp (x : ℝ) : Real.sigmoid x ≤ Real.exp x := by
  rw [Real.sigmoid_def]
  exact (inv_anti₀ (Real.exp_pos (-x)) (le_add_of_nonneg_left zero_le_one)).trans_eq
    (by rw [Real.exp_neg, inv_inv])

private lemma sigmoid_mul_one_sub_le_exp_neg_abs (x : ℝ) :
    Real.sigmoid x * (1 - Real.sigmoid x) ≤ Real.exp (-|x|) := by
  rw [← Real.sigmoid_neg]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact (mul_le_mul (Real.sigmoid_le_one x) (sigmoid_le_exp (-x))
      (Real.sigmoid_nonneg (-x)) zero_le_one).trans_eq (one_mul _)
  · rw [abs_of_nonpos hx, neg_neg]
    exact (mul_le_mul (sigmoid_le_exp x) (Real.sigmoid_le_one (-x))
      (Real.sigmoid_nonneg (-x)) (Real.exp_pos x).le).trans_eq (mul_one _)

private lemma exists_exp_neg_abs_bound_iteratedDeriv_succ_sigmoid (k : ℕ) :
    ∃ M ≥ 0, ∀ x : ℝ, |iteratedDeriv (k + 1) Real.sigmoid x| ≤ M * Real.exp (-|x|) := by
  obtain ⟨p, hp⟩ := Real.exists_iteratedDeriv_sigmoid_eq_eval k
  let q := Polynomial.derivative p
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (q.differentiable.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
  refine ⟨max M 0, le_max_right M 0, fun x ↦ ?_⟩
  have hq : iteratedDeriv (k + 1) Real.sigmoid x =
      q.eval (Real.sigmoid x) * (Real.sigmoid x * (1 - Real.sigmoid x)) := by
    rw [iteratedDeriv_succ, funext hp]
    exact ((p.hasDerivAt (Real.sigmoid x)).comp x (Real.hasDerivAt_sigmoid x)).deriv
  rw [hq, abs_mul]
  have hqM : |q.eval (Real.sigmoid x)| ≤ M := by
    simpa [Real.norm_eq_abs] using
      hM (Real.sigmoid x) ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩
  have h1 : |q.eval (Real.sigmoid x)| ≤ max M 0 := hqM.trans (le_max_left M 0)
  have h2 : |Real.sigmoid x * (1 - Real.sigmoid x)| ≤ Real.exp (-|x|) := by
    rw [abs_of_nonneg (mul_nonneg (Real.sigmoid_nonneg x) (sub_nonneg.mpr (Real.sigmoid_le_one x)))]
    exact sigmoid_mul_one_sub_le_exp_neg_abs x
  exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right M 0)

private lemma exists_expTail_params_iteratedDeriv_sigmoid (r : ℕ) :
    ∃ (L C₀ C₁ cNeg cPos : ℝ), 0 ≤ L ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      (∀ a b, |iteratedDeriv r Real.sigmoid a - iteratedDeriv r Real.sigmoid b| ≤ L * |a - b|) ∧
      (∀ t ≥ 0, |iteratedDeriv r Real.sigmoid t - cPos| ≤ C₀ * Real.exp (-1 * t)) ∧
      (∀ t ≥ 0, |iteratedDeriv r Real.sigmoid (-t) - cNeg| ≤ C₀ * Real.exp (-1 * t)) ∧
      (∀ t ≥ 0, ∀ a b, t ≤ a → t ≤ b →
        |iteratedDeriv r Real.sigmoid a - iteratedDeriv r Real.sigmoid b| ≤
          C₁ * Real.exp (-1 * t) * |a - b|) ∧
      (∀ t ≥ 0, ∀ a b, a ≤ -t → b ≤ -t →
        |iteratedDeriv r Real.sigmoid a - iteratedDeriv r Real.sigmoid b| ≤
          C₁ * Real.exp (-1 * t) * |a - b|) := by
  obtain ⟨M, hM, hMb⟩ := exists_exp_neg_abs_bound_iteratedDeriv_succ_sigmoid r
  have hdiff : Differentiable ℝ (iteratedDeriv r Real.sigmoid) :=
    contDiff_sigmoid.differentiable_iteratedDeriv r (by simp)
  have hderiv_eq : deriv (iteratedDeriv r Real.sigmoid) = iteratedDeriv (r + 1) Real.sigmoid :=
    iteratedDeriv_succ.symm
  have hglob : ∀ a b, |iteratedDeriv r Real.sigmoid a - iteratedDeriv r Real.sigmoid b| ≤
      M * |a - b| := fun a b ↦ by
    simpa [Real.norm_eq_abs, abs_sub_comm] using
      convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hdiff x) (fun x _ ↦ by
        rw [Real.norm_eq_abs, hderiv_eq]
        exact (hMb x).trans (mul_le_of_le_one_right hM
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x)))))
        (mem_univ b) (mem_univ a)
  have hpos_lip : ∀ t ≥ 0, ∀ a b, t ≤ a → t ≤ b →
      |iteratedDeriv r Real.sigmoid a - iteratedDeriv r Real.sigmoid b| ≤
        M * Real.exp (-1 * t) * |a - b| := fun t ht a b ha hb ↦ by
    simpa [Real.norm_eq_abs, abs_sub_comm] using
      (convex_Ici t).norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hdiff x)
        (fun x (hx : t ≤ x) ↦ by
          rw [Real.norm_eq_abs, hderiv_eq]
          refine (hMb x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM)
          rw [abs_of_nonneg (ht.trans hx)]; linarith)
        hb ha
  have hneg_lip : ∀ t ≥ 0, ∀ a b, a ≤ -t → b ≤ -t →
      |iteratedDeriv r Real.sigmoid a - iteratedDeriv r Real.sigmoid b| ≤
        M * Real.exp (-1 * t) * |a - b| := fun t ht a b ha hb ↦ by
    simpa [Real.norm_eq_abs, abs_sub_comm] using
      (convex_Iic (-t)).norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hdiff x)
        (fun x (hx : x ≤ -t) ↦ by
          rw [Real.norm_eq_abs, hderiv_eq]
          refine (hMb x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM)
          rw [abs_of_nonpos (hx.trans (neg_nonpos.mpr ht))]; linarith)
        hb ha
  rcases r with _ | k
  · refine ⟨M, 1, M, 0, 1, hM, zero_le_one, hM, hglob, ?_, ?_, hpos_lip, hneg_lip⟩
    · intro t _; rw [iteratedDeriv_zero, abs_of_nonpos (sub_nonpos.mpr (Real.sigmoid_le_one t)),
        neg_sub, ← Real.sigmoid_neg]; simpa using sigmoid_le_exp (-t)
    · intro t _; rw [iteratedDeriv_zero, sub_zero, abs_of_nonneg (Real.sigmoid_nonneg (-t))]
      simpa using sigmoid_le_exp (-t)
  · obtain ⟨Mk, hMk, hMkb⟩ := exists_exp_neg_abs_bound_iteratedDeriv_succ_sigmoid k
    exact ⟨M, Mk, M, 0, 0, hM, hMk, hM, hglob,
      (fun t ht ↦ by simpa [abs_of_nonneg ht] using hMkb t),
      (fun t ht ↦ by simpa [abs_of_nonneg ht] using hMkb (-t)), hpos_lip, hneg_lip⟩

private lemma tanh_eq_two_mul_sigmoid_sub_one (x : ℝ) :
    Real.tanh x = 2 * Real.sigmoid (2 * x) - 1 := by
  rw [Real.tanh_eq, Real.sigmoid_def]
  have h1 : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp x = (Real.exp (-x))⁻¹ := by rw [Real.exp_neg, inv_inv]
  rw [h1, h2]; field_simp; ring

private lemma iteratedDeriv_succ_tanh (k : ℕ) (x : ℝ) :
    iteratedDeriv (k + 1) Real.tanh x =
      2 * (2 : ℝ) ^ (k + 1) * iteratedDeriv (k + 1) Real.sigmoid (2 * x) := by
  have heq : Real.tanh = fun y : ℝ ↦ 2 * Real.sigmoid (2 * y) - 1 :=
    funext tanh_eq_two_mul_sigmoid_sub_one
  have hs_sig : ContDiff ℝ (k + 1) Real.sigmoid := contDiff_sigmoid.of_le le_top
  have hs : ContDiff ℝ (k + 1) (fun y : ℝ ↦ 2 * Real.sigmoid (2 * y)) :=
    contDiff_const.mul (hs_sig.comp (contDiff_const.mul contDiff_id))
  rw [heq, iteratedDeriv_fun_sub hs.contDiffAt contDiffAt_const]
  simp only [iteratedDeriv_const, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    sub_zero, iteratedDeriv_const_mul_field]
  rw [iteratedDeriv_comp_const_mul hs_sig 2, mul_assoc]

private lemma exists_abs_iteratedDeriv_tanh_le (r : ℕ) :
    ∃ M, ∀ t : ℝ, |iteratedDeriv r Real.tanh t| ≤ M := by
  rcases r with _ | k
  · exact ⟨1, fun x ↦ by
      rw [iteratedDeriv_zero]
      exact abs_le.mpr ⟨(Real.neg_one_lt_tanh x).le, (Real.tanh_lt_one x).le⟩⟩
  · obtain ⟨M, hM⟩ := Real.exists_abs_iteratedDeriv_sigmoid_le (k + 1)
    refine ⟨2 * (2 : ℝ) ^ (k + 1) * max M 0, fun x ↦ ?_⟩
    rw [iteratedDeriv_succ_tanh, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((hM (2 * x)).trans (le_max_left M 0)) (by positivity)

private lemma exists_expTail_params_iteratedDeriv_tanh (r : ℕ) :
    ∃ (L C₀ C₁ cNeg cPos : ℝ), 0 ≤ L ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      (∀ a b, |iteratedDeriv r Real.tanh a - iteratedDeriv r Real.tanh b| ≤ L * |a - b|) ∧
      (∀ t ≥ 0, |iteratedDeriv r Real.tanh t - cPos| ≤ C₀ * Real.exp (-1 * t)) ∧
      (∀ t ≥ 0, |iteratedDeriv r Real.tanh (-t) - cNeg| ≤ C₀ * Real.exp (-1 * t)) ∧
      (∀ t ≥ 0, ∀ a b, t ≤ a → t ≤ b →
        |iteratedDeriv r Real.tanh a - iteratedDeriv r Real.tanh b| ≤
          C₁ * Real.exp (-1 * t) * |a - b|) ∧
      (∀ t ≥ 0, ∀ a b, a ≤ -t → b ≤ -t →
        |iteratedDeriv r Real.tanh a - iteratedDeriv r Real.tanh b| ≤
          C₁ * Real.exp (-1 * t) * |a - b|) := by
  obtain ⟨L, C₀, C₁, cNeg, cPos, hL, hC₀, hC₁, hglob, htp, htn, hlp, hln⟩ :=
    exists_expTail_params_iteratedDeriv_sigmoid r
  let s : ℝ := 2 * (2 : ℝ) ^ r; have hs : 0 ≤ s := by positivity
  let sh : ℝ := if r = 0 then -1 else 0
  have hf : ∀ x : ℝ, iteratedDeriv r Real.tanh x = s * iteratedDeriv r Real.sigmoid (2 * x) + sh :=
    fun x ↦ by rcases r with _ | k <;> simp [s, sh, tanh_eq_two_mul_sigmoid_sub_one,
      sub_eq_add_neg, iteratedDeriv_succ_tanh]
  refine ⟨2 * s * L, s * C₀, 2 * s * C₁, s * cNeg + sh, s * cPos + sh,
    by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b; rw [hf a, hf b, add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hs]
    refine (mul_le_mul_of_nonneg_left (hglob (2 * a) (2 * b)) hs).trans_eq ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg zero_le_two]; ring
  · intro t ht; rw [hf t, add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hs]
    calc s * |iteratedDeriv r Real.sigmoid (2 * t) - cPos|
        ≤ s * (C₀ * Real.exp (-1 * (2 * t))) :=
          mul_le_mul_of_nonneg_left (htp (2 * t) (by linarith)) hs
      _ = s * C₀ * Real.exp (-1 * (2 * t)) := (mul_assoc _ _ _).symm
      _ ≤ s * C₀ * Real.exp (-1 * t) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  · intro t ht; rw [hf (-t), add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hs,
      show 2 * -t = -(2 * t) by ring]
    calc s * |iteratedDeriv r Real.sigmoid (-(2 * t)) - cNeg|
        ≤ s * (C₀ * Real.exp (-1 * (2 * t))) :=
          mul_le_mul_of_nonneg_left (htn (2 * t) (by linarith)) hs
      _ = s * C₀ * Real.exp (-1 * (2 * t)) := (mul_assoc _ _ _).symm
      _ ≤ s * C₀ * Real.exp (-1 * t) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  · intro t ht a b ha hb
    rw [hf a, hf b, add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hs]
    have h2 : |2 * a - 2 * b| = 2 * |a - b| := by rw [← mul_sub, abs_mul, abs_of_nonneg zero_le_two]
    have hexp : Real.exp (-1 * (2 * t)) ≤ Real.exp (-1 * t) := Real.exp_le_exp.mpr (by linarith)
    calc s * |iteratedDeriv r Real.sigmoid (2 * a) - iteratedDeriv r Real.sigmoid (2 * b)|
        ≤ s * (C₁ * Real.exp (-1 * (2 * t)) * |2 * a - 2 * b|) :=
          mul_le_mul_of_nonneg_left (hlp (2 * t) (by linarith) (2 * a) (2 * b)
            (by linarith) (by linarith)) hs
      _ = 2 * s * C₁ * Real.exp (-1 * (2 * t)) * |a - b| := by rw [h2]; ring
      _ ≤ 2 * s * C₁ * Real.exp (-1 * t) * |a - b| := by gcongr
  · intro t ht a b ha hb
    rw [hf a, hf b, add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hs]
    have h2 : |2 * a - 2 * b| = 2 * |a - b| := by rw [← mul_sub, abs_mul, abs_of_nonneg zero_le_two]
    have hexp : Real.exp (-1 * (2 * t)) ≤ Real.exp (-1 * t) := Real.exp_le_exp.mpr (by linarith)
    calc s * |iteratedDeriv r Real.sigmoid (2 * a) - iteratedDeriv r Real.sigmoid (2 * b)|
        ≤ s * (C₁ * Real.exp (-1 * (2 * t)) * |2 * a - 2 * b|) :=
          mul_le_mul_of_nonneg_left (hln (2 * t) (by linarith) (2 * a) (2 * b)
            (by linarith) (by linarith)) hs
      _ = 2 * s * C₁ * Real.exp (-1 * (2 * t)) * |a - b| := by rw [h2]; ring
      _ ≤ 2 * s * C₁ * Real.exp (-1 * t) * |a - b| := by gcongr

private lemma abs_prod_ofLp_pow_le {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} {Bw : ℝ}
    (hw : ‖w‖ ≤ Bw) (β : Fin d → ℕ) :
    |∏ j : Fin d, (w.ofLp j) ^ (β j)| ≤ Bw ^ (∑ j : Fin d, β j) := by
  rw [Finset.abs_prod]
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin d)), |(w.ofLp j) ^ (β j)| ≤ Bw ^ (β j) := fun j _ ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j : |w.ofLp j| ≤ ‖w‖).trans hw)
      (β j)
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hle).trans_eq
    (by rw [← Finset.prod_pow_eq_pow_sum])

private lemma exists_absEmpirical_derivDict_le_of_expTail (σ : ℝ → ℝ)
    (hσ : ∀ r : ℕ, ∃ (L C₀ C₁ cNeg cPos : ℝ), 0 ≤ L ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      (∀ a b, |iteratedDeriv r σ a - iteratedDeriv r σ b| ≤ L * |a - b|) ∧
      (∀ t ≥ 0, |iteratedDeriv r σ t - cPos| ≤ C₀ * Real.exp (-1 * t)) ∧
      (∀ t ≥ 0, |iteratedDeriv r σ (-t) - cNeg| ≤ C₀ * Real.exp (-1 * t)) ∧
      (∀ t ≥ 0, ∀ a b, t ≤ a → t ≤ b →
        |iteratedDeriv r σ a - iteratedDeriv r σ b| ≤ C₁ * Real.exp (-1 * t) * |a - b|) ∧
      (∀ t ≥ 0, ∀ a b, a ≤ -t → b ≤ -t →
        |iteratedDeriv r σ a - iteratedDeriv r σ b| ≤ C₁ * Real.exp (-1 * t) * |a - b|))
    (hbdd_σ : ∀ r : ℕ, ∃ M, ∀ t : ℝ, |iteratedDeriv r σ t| ≤ M)
    (d m : ℕ) {Bw RΩ : ℝ} (hBw : 0 ≤ Bw) (hRΩ : 0 ≤ RΩ) :
    ∃ C ≥ 0, ∀ (β : Fin d → ℕ), (∑ j : Fin d, β j ≤ m) →
      ∀ {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → EuclideanSpace ℝ (Fin d)),
        (∀ i, ‖x i‖ ≤ RΩ) →
        absEmpiricalRademacherComplexity (boundedRidgeDerivDict d σ Bw β) x ≤
          C / √(Fintype.card κ) := by
  let Cr (r : ℕ) : ℝ :=
    let L := (hσ r).choose
    let C₀ := (hσ r).choose_spec.choose
    let C₁ := (hσ r).choose_spec.choose_spec.choose
    let cNeg := (hσ r).choose_spec.choose_spec.choose_spec.choose
    let cPos := (hσ r).choose_spec.choose_spec.choose_spec.choose_spec.choose
    ridgeExpTailConst L C₀ C₁ 1 (|cNeg|) (|cPos|) (|iteratedDeriv r σ 0|) Bw RΩ
  have hCr0 : ∀ r : ℕ, 0 ≤ Cr r := fun r ↦ by
    obtain ⟨hL, hC₀, hC₁, _⟩ := (hσ r).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    exact ridgeExpTailConst_nonneg hL hC₀ hC₁ zero_lt_one (abs_nonneg _) (abs_nonneg _)
      (abs_nonneg _)
  let C : ℝ := (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one fun r ↦ Bw ^ r * Cr r
  refine ⟨C, (mul_nonneg (pow_nonneg hBw 0) (hCr0 0)).trans (Finset.le_sup'
    (fun r ↦ Bw ^ r * Cr r) (Finset.mem_range.mpr (Nat.zero_lt_succ m))),
    fun β hβ {κ} _ _ x hx ↦ ?_⟩
  let r : ℕ := ∑ j : Fin d, β j
  obtain ⟨M, hM⟩ := hbdd_σ r
  have hscale : absEmpiricalRademacherComplexity (boundedRidgeDerivDict d σ Bw β) x ≤
      Bw ^ r * absEmpiricalRademacherComplexity (boundedRidgeClass d (iteratedDeriv r σ) Bw) x := by
    rw [boundedRidgeDerivDict_def]
    exact absEmpiricalRademacherComplexity_scale_boundedRidgeClass_le (pow_nonneg hBw r)
      (fun w hw ↦ abs_prod_ofLp_pow_le hw β) x
      ⟨M, fun _ hf _ ↦ by obtain ⟨_, _, _, rfl⟩ := mem_boundedRidgeClass.mp hf; exact hM _⟩
  obtain ⟨hL, hC₀, hC₁, hlip, htp, htn, hlp, hln⟩ :=
    (hσ r).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hbase := absEmpiricalRademacherComplexity_boundedRidgeClass_le_of_expTail hL hC₀ hC₁
    zero_lt_one hBw hRΩ hlip htp htn hlp hln x hx
  have hC_ge : Bw ^ r * Cr r ≤ C :=
    Finset.le_sup' (fun s ↦ Bw ^ s * Cr s) (Finset.mem_range.mpr (Nat.lt_succ_of_le hβ))
  exact hscale.trans ((mul_le_mul_of_nonneg_left hbase (pow_nonneg hBw r)).trans (by
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hC_ge (Real.sqrt_nonneg _)))

/-- **Logistic sigmoid derivative dictionary empirical Rademacher bound**
(`thm:rr-ridge-rademacher` (iii)). -/
theorem exists_absEmpiricalRademacherComplexity_boundedRidgeDerivDict_sigmoid_le
    (d m : ℕ) {Bw RΩ : ℝ} (hBw : 0 ≤ Bw) (hRΩ : 0 ≤ RΩ) :
    ∃ C ≥ 0, ∀ (β : Fin d → ℕ), (∑ j : Fin d, β j ≤ m) →
      ∀ {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → EuclideanSpace ℝ (Fin d)),
        (∀ i, ‖x i‖ ≤ RΩ) →
        absEmpiricalRademacherComplexity (boundedRidgeDerivDict d Real.sigmoid Bw β) x ≤
          C / √(Fintype.card κ) :=
  exists_absEmpirical_derivDict_le_of_expTail Real.sigmoid
    exists_expTail_params_iteratedDeriv_sigmoid Real.exists_abs_iteratedDeriv_sigmoid_le d m hBw hRΩ

/-- **Hyperbolic tangent derivative dictionary empirical Rademacher bound**
(`thm:rr-ridge-rademacher` (iii)). -/
theorem exists_absEmpiricalRademacherComplexity_boundedRidgeDerivDict_tanh_le
    (d m : ℕ) {Bw RΩ : ℝ} (hBw : 0 ≤ Bw) (hRΩ : 0 ≤ RΩ) :
    ∃ C ≥ 0, ∀ (β : Fin d → ℕ), (∑ j : Fin d, β j ≤ m) →
      ∀ {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → EuclideanSpace ℝ (Fin d)),
        (∀ i, ‖x i‖ ≤ RΩ) →
        absEmpiricalRademacherComplexity (boundedRidgeDerivDict d Real.tanh Bw β) x ≤
          C / √(Fintype.card κ) :=
  exists_absEmpirical_derivDict_le_of_expTail Real.tanh exists_expTail_params_iteratedDeriv_tanh
    exists_abs_iteratedDeriv_tanh_le d m hBw hRΩ

private lemma absPopulationRademacherComplexity_boundedRidgeDerivDict_le {d : ℕ}
    {σ : ℝ → ℝ} {Bw RΩ C : ℝ} (hBw : 0 ≤ Bw) (hcont : ContDiff ℝ ⊤ σ)
    (hbdd_σ : ∀ r : ℕ, ∃ M, ∀ t : ℝ, |iteratedDeriv r σ t| ≤ M) (β : Fin d → ℕ)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hsupp : ∀ᵐ z ∂P, ‖z‖ ≤ RΩ) {κ : Type*} [Fintype κ]
    (hemp : ∀ x : κ → EuclideanSpace ℝ (Fin d), (∀ i, ‖x i‖ ≤ RΩ) →
      absEmpiricalRademacherComplexity (boundedRidgeDerivDict d σ Bw β) x ≤
        C / √(Fintype.card κ)) :
    absPopulationRademacherComplexity κ P (boundedRidgeDerivDict d σ Bw β) ≤
      C / √(Fintype.card κ) := by
  let r : ℕ := ∑ j : Fin d, β j
  let ℱ := boundedRidgeDerivDict d σ Bw β
  have hcont_r : Continuous (iteratedDeriv r σ) := hcont.continuous_iteratedDeriv r (by simp)
  have hsep := hasCountablePointwiseDense_boundedRidgeDerivDict d Bw β hcont_r
  have hmeas : ∀ f ∈ ℱ, Measurable f := fun f hf ↦ by
    obtain ⟨_, _, _, rfl⟩ := mem_boundedRidgeDerivDict.mp hf
    exact measurable_const.mul (hcont_r.measurable.comp
      ((continuous_const.inner continuous_id).add continuous_const).measurable)
  obtain ⟨M, hM⟩ := hbdd_σ r
  have hbdd : ∀ f ∈ ℱ, ∀ z : EuclideanSpace ℝ (Fin d), |f z| ≤ Bw ^ r * max M 0 := fun f hf z ↦ by
    obtain ⟨_, _, hw, rfl⟩ := mem_boundedRidgeDerivDict.mp hf
    rw [abs_mul]
    exact mul_le_mul (abs_prod_ofLp_pow_le hw β) ((hM _).trans (le_max_left M 0))
      (abs_nonneg _) (pow_nonneg hBw r)
  rw [hasCountablePointwiseDense_def] at hsep; obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  rw [absPopulationRademacherComplexity_eq_of_pointwiseDense P κ hsub hbdd hlim,
    absPopulationRademacherComplexity_def]
  have hint := integrable_absEmpiricalRademacherComplexity_of_bdd (κ := κ) P hcnt
    (fun f hf ↦ hmeas f (hsub hf)) (by positivity) fun f hf z ↦ hbdd f (hsub hf) z
  have hpi : ∀ᵐ x : κ → EuclideanSpace ℝ (Fin d) ∂Measure.pi (fun _ : κ ↦ P),
      ∀ i : κ, ‖x i‖ ≤ RΩ :=
    ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : κ ↦ P) i).map_eq.symm ▸ hsupp)
  refine (integral_mono_ae hint (integrable_const (C / √(Fintype.card κ)))
    (hpi.mono fun x hx ↦ ?_)).trans_eq (by simp)
  rw [← absEmpiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x]; exact hemp x hx

/-- **Logistic sigmoid derivative dictionary population Rademacher bound**. -/
theorem exists_absPopulationRademacherComplexity_boundedRidgeDerivDict_sigmoid_le
    (d m : ℕ) {Bw RΩ : ℝ} (hBw : 0 ≤ Bw) (hRΩ : 0 ≤ RΩ) :
    ∃ C ≥ 0, ∀ (β : Fin d → ℕ), (∑ j : Fin d, β j ≤ m) →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P],
        (∀ᵐ z ∂P, ‖z‖ ≤ RΩ) → ∀ {κ : Type*} [Fintype κ] [Nonempty κ],
        absPopulationRademacherComplexity κ P (boundedRidgeDerivDict d Real.sigmoid Bw β) ≤
          C / √(Fintype.card κ) := by
  obtain ⟨C, hC, hEmp⟩ :=
    exists_absEmpiricalRademacherComplexity_boundedRidgeDerivDict_sigmoid_le d m hBw hRΩ
  exact ⟨C, hC, fun β hβ {P} _ hsupp {κ} _ _ ↦
    absPopulationRademacherComplexity_boundedRidgeDerivDict_le hBw contDiff_sigmoid
      Real.exists_abs_iteratedDeriv_sigmoid_le β hsupp (fun x hx ↦ hEmp β hβ x hx)⟩

/-- **Hyperbolic tangent derivative dictionary population Rademacher bound**. -/
theorem exists_absPopulationRademacherComplexity_boundedRidgeDerivDict_tanh_le
    (d m : ℕ) {Bw RΩ : ℝ} (hBw : 0 ≤ Bw) (hRΩ : 0 ≤ RΩ) :
    ∃ C ≥ 0, ∀ (β : Fin d → ℕ), (∑ j : Fin d, β j ≤ m) →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P],
        (∀ᵐ z ∂P, ‖z‖ ≤ RΩ) → ∀ {κ : Type*} [Fintype κ] [Nonempty κ],
        absPopulationRademacherComplexity κ P (boundedRidgeDerivDict d Real.tanh Bw β) ≤
          C / √(Fintype.card κ) := by
  obtain ⟨C, hC, hEmp⟩ :=
    exists_absEmpiricalRademacherComplexity_boundedRidgeDerivDict_tanh_le d m hBw hRΩ
  have hct : ContDiff ℝ ⊤ Real.tanh :=
    (funext tanh_eq_two_mul_sigmoid_sub_one :
      Real.tanh = fun y : ℝ ↦ 2 * Real.sigmoid (2 * y) - 1) ▸
      ((contDiff_const.mul (contDiff_sigmoid.comp (contDiff_const.mul contDiff_id))).sub
        contDiff_const)
  exact ⟨C, hC, fun β hβ {P} _ hsupp {κ} _ _ ↦
    absPopulationRademacherComplexity_boundedRidgeDerivDict_le hBw hct
      exists_abs_iteratedDeriv_tanh_le β hsupp (fun x hx ↦ hEmp β hβ x hx)⟩

end SigmoidAndTanh

/-! ### 2. Non-Vacuity and Weight-Bound Sharpness Witnesses -/

section Witnesses

private abbrev radSum' {κ : Type*} [Fintype κ] (ε : κ → ℤˣ) (v : κ → ℝ) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * v i

private lemma univ_pi_units_congr_act {κ : Type*} [Fintype κ] (d₁ d₂ : DecidableEq κ) :
    @Finset.univ (κ → ℤˣ) (@Pi.instFintype κ (fun _ ↦ ℤˣ) d₁ _ _) =
      @Finset.univ (κ → ℤˣ) (@Pi.instFintype κ (fun _ ↦ ℤˣ) d₂ _ _) := by ext; simp

private lemma bddAbove_radSum' {α κ : Type*} [Fintype κ] {ℱ : Set (α → ℝ)} {x : κ → α}
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ C) (ε : κ → ℤˣ) :
    BddAbove ((fun f ↦ radSum' ε (f ∘ x)) '' ℱ) ∧
      BddAbove ((fun f ↦ |radSum' ε (f ∘ x)|) '' ℱ) := by
  obtain ⟨C, hC⟩ := hbdd
  have hle (f) (hf : f ∈ ℱ) : |radSum' ε (f ∘ x)| ≤ max C 0 := by
    rcases isEmpty_or_nonempty κ with hκ | hκ; · simp [radSum', Fintype.card_eq_zero]
    have hp : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
    rw [radSum', abs_mul, abs_of_pos (inv_pos.mpr hp)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_congr rfl fun i _ ↦ by
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]).trans_le
        (Finset.sum_le_sum fun i _ ↦ (hC f hf i).trans (le_max_left C 0))))
      (inv_nonneg.mpr hp.le)).trans_eq (by simp [hp.ne'])
  exact ⟨⟨max C 0, fun _ ⟨f, hf, h⟩ ↦ h ▸ (le_abs_self _).trans (hle f hf)⟩,
    ⟨max C 0, fun _ ⟨f, hf, h⟩ ↦ h ▸ hle f hf⟩⟩

private lemma absEmpRad_finTwo_pos_of_mem {α : Type*} {ℱ : Set (α → ℝ)} (x : Fin 2 → α)
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : Fin 2, |f (x i)| ≤ C) {f : α → ℝ} (hf : f ∈ ℱ)
    (ε₀ : Fin 2 → ℤˣ) (hpos : 0 < |radSum' ε₀ (f ∘ x)|) :
    0 < absEmpiricalRademacherComplexity ℱ x := by
  classical
  rw [absEmpiricalRademacherComplexity_def,
    univ_pi_units_congr_act (Classical.decEq (Fin 2)) (instDecidableEqFin 2),
    Fintype.expect_eq_sum_div_card]
  have hs_nn : ∀ ε : Fin 2 → ℤˣ, 0 ≤ sSup ((fun g ↦ |radSum' ε (g ∘ x)|) '' ℱ) :=
    fun ε ↦ Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _
  refine div_pos (lt_of_lt_of_le (hpos.trans_le (le_csSup (bddAbove_radSum' hbdd ε₀).2
    (mem_image_of_mem _ hf))) (Finset.single_le_sum (fun ε _ ↦ hs_nn ε)
      (Finset.mem_univ ε₀))) (by positivity)

/-- Non-vacuity positive witness for `Real.sigmoid` ridge derivatives on `d = 1`, `κ = Fin 2`. -/
theorem exists_absEmpiricalRademacherComplexity_boundedRidgeDerivDict_sigmoid_pos :
    ∃ (C : ℝ) (x : Fin 2 → EuclideanSpace ℝ (Fin 1)), 0 ≤ C ∧ (∀ i, ‖x i‖ ≤ 1) ∧
      0 < absEmpiricalRademacherComplexity
        (boundedRidgeDerivDict 1 Real.sigmoid 1 (fun _ ↦ 0)) x ∧
      absEmpiricalRademacherComplexity
        (boundedRidgeDerivDict 1 Real.sigmoid 1 (fun _ ↦ 0)) x ≤ C / √(Fintype.card (Fin 2)) ∧
      0 < absEmpiricalRademacherComplexity
        (boundedRidgeDerivDict 1 Real.sigmoid 1 (fun _ ↦ 1)) x ∧
      absEmpiricalRademacherComplexity
        (boundedRidgeDerivDict 1 Real.sigmoid 1 (fun _ ↦ 1)) x ≤ C / √(Fintype.card (Fin 2)) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_absEmpiricalRademacherComplexity_boundedRidgeDerivDict_sigmoid_le 1 1 zero_le_one
      zero_le_one
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i = 0 then 0 else e₀
  have hx : ∀ i : Fin 2, ‖x i‖ ≤ 1 := fun i ↦ by fin_cases i <;> simp [x, e₀, PiLp.norm_single]
  let ε₁ : Fin 2 → ℤˣ := fun _ ↦ 1
  have hpos0 : 0 < absEmpiricalRademacherComplexity
      (boundedRidgeDerivDict 1 Real.sigmoid 1 (fun _ ↦ 0)) x := by
    refine absEmpRad_finTwo_pos_of_mem x ⟨1, fun _ hf i ↦ by
      obtain ⟨w, b, _, rfl⟩ := mem_boundedRidgeDerivDict.mp hf
      simp only [Fin.prod_univ_one, pow_zero, Fin.sum_univ_one, iteratedDeriv_zero, one_mul]
      exact abs_le.mpr ⟨by linarith [Real.sigmoid_nonneg (⟪w, x i⟫_ℝ + b)],
        Real.sigmoid_le_one _⟩⟩ (mem_boundedRidgeDerivDict.mpr ⟨0, 0, by simp, rfl⟩) ε₁ ?_
    simp [radSum', ε₁, Real.sigmoid_zero]
  have hpos1 : 0 < absEmpiricalRademacherComplexity
      (boundedRidgeDerivDict 1 Real.sigmoid 1 (fun _ ↦ 1)) x := by
    obtain ⟨M, hM⟩ := Real.exists_abs_iteratedDeriv_sigmoid_le 1
    refine absEmpRad_finTwo_pos_of_mem x ⟨1 * max M 0, fun _ hf _ ↦ by
      obtain ⟨w, b, hw, rfl⟩ := mem_boundedRidgeDerivDict.mp hf
      rw [abs_mul]; exact mul_le_mul (by simpa using abs_prod_ofLp_pow_le hw (fun _ ↦ 1))
        ((hM _).trans (le_max_left M 0)) (abs_nonneg _) zero_le_one⟩
      (mem_boundedRidgeDerivDict.mpr ⟨e₀, 0, by simp [e₀, PiLp.norm_single], rfl⟩) ε₁ ?_
    have he₀0 : e₀.ofLp 0 = 1 := by simp [e₀]
    have hi0 : ⟪e₀, x 0⟫_ℝ = 0 := by simp [x]
    have hi1 : ⟪e₀, x 1⟫_ℝ = 1 := by simp [x, e₀]
    have hd : ∀ t, 0 < iteratedDeriv 1 Real.sigmoid t := fun t ↦ by
      rw [iteratedDeriv_one, Real.deriv_sigmoid]
      exact mul_pos (Real.sigmoid_pos t) (sub_pos.mpr (Real.sigmoid_lt_one t))
    simp only [radSum', Function.comp_apply, ε₁, Fintype.card_fin, Nat.cast_ofNat,
      Fin.sum_univ_two, Units.val_one, Int.cast_one, one_mul, Fin.prod_univ_one, pow_one,
      Fin.sum_univ_one, add_zero, hi0, hi1, he₀0]
    have hpos_val :
        0 < (2 : ℝ)⁻¹ * (iteratedDeriv 1 Real.sigmoid 0 + iteratedDeriv 1 Real.sigmoid 1) :=
      mul_pos (by norm_num) (add_pos (hd 0) (hd 1))
    rwa [abs_of_pos hpos_val]
  exact ⟨C, x, hC0, hx, hpos0, hC (fun _ ↦ 0) (by simp) x hx, hpos1, hC (fun _ ↦ 1) (by simp) x hx⟩

/-- Non-vacuity positive witness for `Real.tanh` ridge class on `d = 1`, `κ = Fin 2`. -/
theorem exists_absEmpiricalRademacherComplexity_boundedRidgeDerivDict_tanh_pos :
    ∃ (C : ℝ) (x : Fin 2 → EuclideanSpace ℝ (Fin 1)), 0 ≤ C ∧ (∀ i, ‖x i‖ ≤ 1) ∧
      0 < absEmpiricalRademacherComplexity
        (boundedRidgeDerivDict 1 Real.tanh 1 (fun _ ↦ 0)) x ∧
      absEmpiricalRademacherComplexity
        (boundedRidgeDerivDict 1 Real.tanh 1 (fun _ ↦ 0)) x ≤ C / √(Fintype.card (Fin 2)) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_absEmpiricalRademacherComplexity_boundedRidgeDerivDict_tanh_le 1 0 zero_le_one
      zero_le_one
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
  have hx : ∀ i : Fin 2, ‖x i‖ ≤ 1 := fun _ ↦ by simp [x, e₀, PiLp.norm_single]
  let ε₁ : Fin 2 → ℤˣ := fun _ ↦ 1
  have hpos : 0 < absEmpiricalRademacherComplexity
      (boundedRidgeDerivDict 1 Real.tanh 1 (fun _ ↦ 0)) x := by
    refine absEmpRad_finTwo_pos_of_mem x ⟨1, fun _ hf _ ↦ by
      obtain ⟨w, b, _, rfl⟩ := mem_boundedRidgeDerivDict.mp hf
      simp only [Fin.prod_univ_one, pow_zero, Fin.sum_univ_one, iteratedDeriv_zero, one_mul]
      exact abs_le.mpr ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩⟩
      (mem_boundedRidgeDerivDict.mpr ⟨e₀, 0, by simp [e₀, PiLp.norm_single], rfl⟩) ε₁ ?_
    have hi : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
    have ht1 : 0 < Real.tanh 1 := by
      rw [tanh_eq_two_mul_sigmoid_sub_one, mul_one]
      have hs2 : (2 : ℝ)⁻¹ < Real.sigmoid 2 := by
        rw [← Real.sigmoid_zero]; exact Real.sigmoid_strictMono zero_lt_two
      linarith
    simp only [radSum', Function.comp_apply, x, ε₁, Fintype.card_fin, Nat.cast_ofNat,
      Fin.sum_univ_two, Units.val_one, Int.cast_one, one_mul, Fin.prod_univ_one, pow_zero,
      Fin.sum_univ_one, iteratedDeriv_zero, add_zero, hi]
    have hpos_val : 0 < (2 : ℝ)⁻¹ * (Real.tanh 1 + Real.tanh 1) :=
      mul_pos (by norm_num) (add_pos ht1 ht1)
    rwa [abs_of_pos hpos_val]
  exact ⟨C, x, hC0, hx, hpos, hC (fun _ ↦ 0) (by simp) x hx⟩

/-- **Weight-bound sharpness witness**: on `d = 1`, `κ = Fin 1`, and $x_0 = 0$, without a weight
bound $\|w\|_2 \le B_w$ the first-derivative sigmoid ridge class has arbitrarily large empirical
Rademacher complexity as $B_w \to \infty$ (and unbounded correlation set for every sign). -/
theorem exists_unbounded_boundedRidgeDerivDict_sigmoid :
    let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let 𝒰 : Set (EuclideanSpace ℝ (Fin 1) → ℝ) :=
      {f | ∃ (w : EuclideanSpace ℝ (Fin 1)) (b : ℝ),
        f = fun z ↦ (w.ofLp 0) * deriv Real.sigmoid (⟪w, z⟫_ℝ + b)}
    (∀ M : ℝ, ∃ Bw ≥ 0,
      M < empiricalRademacherComplexity (boundedRidgeDerivDict 1 Real.sigmoid Bw (fun _ ↦ 1)) x ∧
      M < absEmpiricalRademacherComplexity
        (boundedRidgeDerivDict 1 Real.sigmoid Bw (fun _ ↦ 1)) x) ∧
    (∀ ε : Fin 1 → ℤˣ,
      ¬ BddAbove ((fun f ↦
        |((Fintype.card (Fin 1) : ℝ)⁻¹ * ∑ i : Fin 1, ((ε i : ℤ) : ℝ) * f (x i))|) '' 𝒰)) := by
  classical
  intro x 𝒰
  constructor
  · intro M
    let Bw : ℝ := max (4 * M + 4) 0; have hBw : 0 ≤ Bw := le_max_right _ _
    have hBw_gt : 4 * M < Bw := by linarith [le_max_left (4 * M + 4) 0]
    let wpos : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 Bw
    let wneg : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-Bw)
    let fp : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦
      (∏ j : Fin 1, (wpos.ofLp j) ^ (1 : ℕ)) *
        iteratedDeriv (∑ j : Fin 1, (1 : ℕ)) Real.sigmoid (⟪wpos, z⟫_ℝ + 0)
    let fn : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦
      (∏ j : Fin 1, (wneg.ofLp j) ^ (1 : ℕ)) *
        iteratedDeriv (∑ j : Fin 1, (1 : ℕ)) Real.sigmoid (⟪wneg, z⟫_ℝ + 0)
    have hfp : fp ∈ boundedRidgeDerivDict 1 Real.sigmoid Bw (fun _ ↦ 1) :=
      mem_boundedRidgeDerivDict.mpr ⟨wpos, 0, by simp [wpos, PiLp.norm_single, abs_of_nonneg hBw],
        funext fun z ↦ by simp [fp]⟩
    have hfn : fn ∈ boundedRidgeDerivDict 1 Real.sigmoid Bw (fun _ ↦ 1) :=
      mem_boundedRidgeDerivDict.mpr ⟨wneg, 0, by simp [wneg, PiLp.norm_single, abs_of_nonneg hBw],
        funext fun z ↦ by simp [fn]⟩
    have hfp0 : fp 0 = Bw / 4 := by
      simp [fp, wpos, iteratedDeriv_one, Real.deriv_sigmoid, Real.sigmoid_zero]; ring
    have hfn0 : fn 0 = -Bw / 4 := by
      simp [fn, wneg, iteratedDeriv_one, Real.deriv_sigmoid, Real.sigmoid_zero]; ring
    obtain ⟨K, hK⟩ := Real.exists_abs_iteratedDeriv_sigmoid_le 1
    have hbdd : ∃ C, ∀ f ∈ boundedRidgeDerivDict 1 Real.sigmoid Bw (fun _ ↦ 1),
        ∀ i : Fin 1, |f (x i)| ≤ C := ⟨Bw * max K 0, fun _ hf _ ↦ by
      obtain ⟨w, b, hw, rfl⟩ := mem_boundedRidgeDerivDict.mp hf
      rw [abs_mul]; exact mul_le_mul (by simpa using abs_prod_ofLp_pow_le hw (fun _ ↦ 1))
        ((hK _).trans (le_max_left K 0)) (abs_nonneg _) hBw⟩
    have h1 : Bw / 4 ≤ empiricalRademacherComplexity
        (boundedRidgeDerivDict 1 Real.sigmoid Bw (fun _ ↦ 1)) x := by
      rw [empiricalRademacherComplexity_def,
        univ_pi_units_congr_act (Classical.decEq (Fin 1)) (instDecidableEqFin 1)]
      refine Finset.le_expect Finset.univ_nonempty fun ε _ ↦ ?_
      rcases Int.units_eq_one_or (ε 0) with h | h
      · have hv : radSum' ε (fp ∘ x) = Bw / 4 := by simp [radSum', x, h, hfp0]
        exact hv ▸ le_csSup (bddAbove_radSum' hbdd ε).1 (mem_image_of_mem _ hfp)
      · have hv : radSum' ε (fn ∘ x) = Bw / 4 := by simp [radSum', x, h, hfn0]; ring
        exact hv ▸ le_csSup (bddAbove_radSum' hbdd ε).1 (mem_image_of_mem _ hfn)
    exact ⟨Bw, hBw, by linarith,
      by linarith [empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity hbdd]⟩
  · intro ε ⟨C, hC⟩
    let M : ℝ := 4 * (max C 0 + 1)
    let w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 M
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (w.ofLp 0) * deriv Real.sigmoid (⟪w, z⟫_ℝ + 0)
    have hle : |((Fintype.card (Fin 1) : ℝ)⁻¹ * ∑ i : Fin 1, ((ε i : ℤ) : ℝ) * f (x i))| ≤ C :=
      hC ⟨f, ⟨w, 0, rfl⟩, rfl⟩
    have hf0 : f 0 = M / 4 := by simp [f, w, Real.deriv_sigmoid, Real.sigmoid_zero]; ring
    have hval : |((Fintype.card (Fin 1) : ℝ)⁻¹ * ∑ i : Fin 1, ((ε i : ℤ) : ℝ) * f (x i))| =
        M / 4 := by
      simp only [Fintype.card_fin, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one, x, hf0]
      rcases Int.units_eq_one_or (ε 0) with h | h <;>
        simp [h, abs_of_nonneg (by positivity : 0 ≤ M / 4)]
    rw [hval] at hle; linarith [le_max_left C 0]

end Witnesses

end PaperLib.ProbabilityTheory
