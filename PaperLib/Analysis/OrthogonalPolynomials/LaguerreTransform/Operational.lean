module

public import PaperLib.Analysis.OrthogonalPolynomials.LaguerreTransform.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Polynomial

/-!
# Laguerre Finite Transform: Operational Calculus Rules and Witnesses

Develops the operational calculus rules for the finite Laguerre transform of order `ν : ℝ` on
`(0, ∞)` (multiplication by `x⁻¹` and `x`, differentiation of order `1` and `2`, Sturm–Liouville
eigenvalue and iterated Sturm–Liouville rules, and `PowerSeries` operator identities), together with
concrete non-vacuity and sharpness witnesses.

## Main declarations

* Operational coefficient rules: `Polynomial.laguerreTransformCoeff_div_id`,
  `Polynomial.laguerreTransformCoeff_id_smul`, `Polynomial.laguerreTransformCoeff_deriv`,
  `Polynomial.laguerreTransformCoeff_zero_deriv`,
  `Polynomial.laguerreTransformCoeff_zero_second_deriv`,
  `Polynomial.laguerreTransformCoeff_id_smul_deriv`,
  `Polynomial.laguerreTransformCoeff_sturmLiouville`,
  `Polynomial.laguerreTransformCoeff_id_smul_second_deriv`,
  `Polynomial.laguerreTransformCoeff_sturmLiouville_sq`.
* `PowerSeries` operational formulas: `Polynomial.laguerreTransform_zero_deriv`,
  `Polynomial.laguerreTransform_zero_second_deriv`,
  `Polynomial.laguerreTransform_sturmLiouville_coeff`,
  `Polynomial.laguerreTransform_sturmLiouville`.
* Non-vacuity and sharpness witnesses: `Polynomial.laguerreTransform_witness_exp_neg`,
  `Polynomial.laguerreTransform_unnormalized_inv_counterexample`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped Nat

namespace Polynomial

section Helpers

private lemma rpow_sub_one_mul_self {x : ℝ} (hx : 0 < x) (ν : ℝ) :
    x ^ (ν - 1) * x = x ^ ν := by
  calc x ^ (ν - 1) * x = x ^ (ν - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ (ν - 1 + 1) := (Real.rpow_add hx (ν - 1) 1).symm
    _ = x ^ ν := by rw [sub_add_cancel]

private lemma rpow_add_one_eq_mul {x : ℝ} (hx : 0 < x) (ν : ℝ) :
    x ^ (ν + 1) = x * x ^ ν := by
  rw [Real.rpow_add hx, Real.rpow_one, mul_comm]

end Helpers

/-! ### Section 1: Operational Calculus Rules (`Theorem 1` & Order-Zero Identities) -/

section OperationalRules

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Rule (`tnu2`)**: `T^ν[f(x)/x]_n = ∑ k ∈ range (n + 1), c_k^{ν - 1}`,
provided `f` admits a Laguerre transform of order `ν - 1`. -/
theorem laguerreTransformCoeff_div_id {ν : ℝ} {f : ℝ → 𝕜}
    (hf : HasLaguerreTransform (ν - 1) f) (n : ℕ) :
    laguerreTransformCoeff ν (fun x : ℝ ↦ x⁻¹ • f x) n =
      ∑ k ∈ range (n + 1), laguerreTransformCoeff (ν - 1) f k := by
  have hsum : ∑ k ∈ range (n + 1), laguerreTransformCoeff (ν - 1) f k =
      ∑ k ∈ range (n + 1),
        ∫ x in Set.Ioi (0 : ℝ),
          (laguerreWeight (ν - 1) x * (genLaguerre ℝ (ν - 1) k).eval x) • f x := by
    simp only [laguerreTransformCoeff_def]
  rw [hsum, ← integral_finsetSum _ fun k _ ↦ hf k, laguerreTransformCoeff_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [← Finset.sum_smul, ← mul_sum, ← eval_finsetSum, ← genLaguerre_eq_sum_sub_one ℝ ν n,
    smul_smul, laguerreWeight_def, laguerreWeight_def, ← rpow_sub_one_mul_self hx ν]
  congr 1
  field_simp [hx.ne']

/-- **Rule (`tnu3`)**:
`T^ν[x • f]_n = (2n + ν + 1) c_n^ν - (n + 1) c_{n + 1}^ν -`
`(if n = 0 then 0 else (n + ν) c_{n - 1}^ν)`, provided `HasLaguerreTransform ν f`. -/
theorem laguerreTransformCoeff_id_smul (ν : ℝ) {f : ℝ → 𝕜}
    (hf : HasLaguerreTransform ν f) (n : ℕ) :
    laguerreTransformCoeff ν (fun x : ℝ ↦ x • f x) n =
      (2 * (n : ℝ) + ν + 1) • laguerreTransformCoeff ν f n -
        ((n : ℝ) + 1) • laguerreTransformCoeff ν f (n + 1) -
        if n = 0 then 0 else ((n : ℝ) + ν) • laguerreTransformCoeff ν f (n - 1) := by
  let a : ℝ := 2 * (n : ℝ) + ν + 1
  let b : ℝ := (n : ℝ) + 1
  let c : ℝ := (n : ℝ) + ν
  have hint_n : IntegrableOn
      (fun x : ℝ ↦ a • ((laguerreWeight ν x * (genLaguerre ℝ ν n).eval x) • f x))
      (Set.Ioi 0) := (hf n).smul a
  have hint_succ : IntegrableOn
      (fun x : ℝ ↦ b • ((laguerreWeight ν x * (genLaguerre ℝ ν (n + 1)).eval x) • f x))
      (Set.Ioi 0) := (hf (n + 1)).smul b
  have hint_pred : IntegrableOn
      (fun x : ℝ ↦
        if n = 0 then (0 : 𝕜)
        else c • ((laguerreWeight ν x * (genLaguerre ℝ ν (n - 1)).eval x) • f x))
      (Set.Ioi 0) := by
    by_cases hn : n = 0
    · simp [hn]
    · simp only [ite_eq_right hn]
      exact (hf (n - 1)).smul c
  have hid : ∀ x : ℝ,
      (laguerreWeight ν x * (genLaguerre ℝ ν n).eval x) • (x • f x) =
        a • ((laguerreWeight ν x * (genLaguerre ℝ ν n).eval x) • f x) -
          b • ((laguerreWeight ν x * (genLaguerre ℝ ν (n + 1)).eval x) • f x) -
          (if n = 0 then (0 : 𝕜)
           else c • ((laguerreWeight ν x * (genLaguerre ℝ ν (n - 1)).eval x) • f x)) := by
    intro x
    have hpoly := congrArg (eval x) (X_mul_genLaguerre ℝ ν n)
    simp only [eval_mul, eval_X, eval_sub, eval_C] at hpoly
    by_cases hn : n = 0
    · rw [hn] at hpoly ⊢
      simp only [↓reduceIte, eval_zero, sub_zero, Nat.cast_zero, mul_zero, zero_add] at hpoly ⊢
      dsimp only [a, b]
      rw [hn, Nat.cast_zero, mul_zero, zero_add, smul_smul,
        show laguerreWeight ν x * (genLaguerre ℝ ν 0).eval x * x =
          laguerreWeight ν x * (x * (genLaguerre ℝ ν 0).eval x) by ring, hpoly, mul_sub, sub_smul]
      simp only [smul_smul]; congr 1 <;> congr 1 <;> ring
    · simp only [ite_eq_right hn, eval_mul, eval_C] at hpoly ⊢
      dsimp only [a, b, c]
      rw [smul_smul, show laguerreWeight ν x * (genLaguerre ℝ ν n).eval x * x =
          laguerreWeight ν x * (x * (genLaguerre ℝ ν n).eval x) by ring, hpoly, mul_sub, mul_sub,
          sub_smul, sub_smul]
      simp only [smul_smul]
      congr 1
      · congr 1 <;> congr 1 <;> ring
      · congr 1; ring
  have hsub1 : IntegrableOn (fun x : ℝ ↦
      a • ((laguerreWeight ν x * (genLaguerre ℝ ν n).eval x) • f x) -
        b • ((laguerreWeight ν x * (genLaguerre ℝ ν (n + 1)).eval x) • f x)) (Set.Ioi 0) :=
    hint_n.sub hint_succ
  rw [laguerreTransformCoeff_def, show ∫ x in Set.Ioi (0 : ℝ),
      (laguerreWeight ν x * (genLaguerre ℝ ν n).eval x) • (x • f x) =
      ∫ x in Set.Ioi (0 : ℝ),
        (a • ((laguerreWeight ν x * (genLaguerre ℝ ν n).eval x) • f x) -
          b • ((laguerreWeight ν x * (genLaguerre ℝ ν (n + 1)).eval x) • f x) -
          (if n = 0 then (0 : 𝕜)
           else c • ((laguerreWeight ν x * (genLaguerre ℝ ν (n - 1)).eval x) • f x))) from
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ hid x,
    integral_sub hsub1 hint_pred, integral_sub hint_n hint_succ, integral_smul, integral_smul]
  congr 1
  by_cases hn : n = 0
  · simp [hn]
  · simp only [ite_eq_right hn, integral_smul, laguerreTransformCoeff_def]; rfl

private lemma deriv_genLaguerre_mul_laguerreWeight_integrableOn {ν : ℝ} {f : ℝ → 𝕜}
    (hf : HasLaguerreTransform ν f) (hf_sub : HasLaguerreTransform (ν - 1) f) (P : ℝ[X]) :
    IntegrableOn (fun x : ℝ ↦
      ((laguerreWeight ν x * (P.derivative.eval x - P.eval x) +
        ν * laguerreWeight (ν - 1) x * P.eval x) • f x)) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun x : ℝ ↦ (laguerreWeight ν x * (P.derivative - P).eval x) • f x)
      (Set.Ioi 0) := by
    simpa only [eval_sub] using hf.integrableOn_poly_mul (P.derivative - P)
  have h2 : IntegrableOn (fun x : ℝ ↦ ν • ((laguerreWeight (ν - 1) x * P.eval x) • f x))
      (Set.Ioi 0) :=
    (hf_sub.integrableOn_poly_mul P).smul ν
  refine (h1.add h2).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  change (laguerreWeight ν x * (P.derivative - P).eval x) • f x +
      ν • ((laguerreWeight (ν - 1) x * P.eval x) • f x) = _
  rw [eval_sub, smul_smul, ← add_smul, mul_assoc]

private lemma integral_laguerreWeight_poly_mul_deriv_of_pos {ν : ℝ} (hν : 0 < ν) {f : ℝ → 𝕜}
    (hf_cont : ContinuousWithinAt f (Set.Ici 0) 0)
    (hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (deriv f x) x)
    (hf : HasLaguerreTransform ν f)
    (hf_sub : HasLaguerreTransform (ν - 1) f)
    (hf' : HasLaguerreTransform ν (deriv f))
    (P : ℝ[X]) :
    ∫ x in Set.Ioi (0 : ℝ), (laguerreWeight ν x * P.eval x) • deriv f x =
      ∫ x in Set.Ioi (0 : ℝ),
        (laguerreWeight ν x * (P.eval x - P.derivative.eval x) -
          ν * laguerreWeight (ν - 1) x * P.eval x) • f x := by
  let g : ℝ → 𝕜 := fun x ↦ (laguerreWeight ν x * P.eval x) • f x
  have hg_cont : ContinuousWithinAt g (Set.Ici 0) 0 := by
    have hrpow : Continuous fun x : ℝ ↦ x ^ ν := continuous_id.rpow_const fun _ ↦ Or.inr hν.le
    have hw : Continuous fun x : ℝ ↦ laguerreWeight ν x * P.eval x := by
      simp_rw [laguerreWeight_def]
      exact (hrpow.mul (Real.continuous_exp.comp continuous_neg)).mul P.continuous
    exact ContinuousWithinAt.smul hw.continuousWithinAt hf_cont
  have hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g
        ((laguerreWeight ν x * P.eval x) • deriv f x +
          (laguerreWeight ν x * (P.derivative.eval x - P.eval x) +
            ν * laguerreWeight (ν - 1) x * P.eval x) • f x) x := by
    intro x (hx : 0 < x)
    have hwp : HasDerivAt (fun t : ℝ ↦ laguerreWeight ν t * P.eval t)
        (laguerreWeight ν x * (P.derivative.eval x - P.eval x) +
          ν * laguerreWeight (ν - 1) x * P.eval x) x := by
      refine ((hasDerivAt_laguerreWeight ν hx).mul (P.hasDerivAt x)).congr_deriv ?_
      have hxpow : x ^ ν / x = x ^ (ν - 1) := by
        rw [div_eq_iff hx.ne', rpow_sub_one_mul_self hx ν]
      rw [laguerreWeight_def, laguerreWeight_def, ← hxpow]
      field_simp [hx.ne']
      ring
    exact (HasDerivAt.smul hwp (hf_deriv x hx)).congr_deriv (by rw [add_comm])
  have hg_int : IntegrableOn g (Set.Ioi 0) := hf.integrableOn_poly_mul P
  have hg'_int : IntegrableOn (fun x : ℝ ↦
      (laguerreWeight ν x * P.eval x) • deriv f x +
        (laguerreWeight ν x * (P.derivative.eval x - P.eval x) +
          ν * laguerreWeight (ν - 1) x * P.eval x) • f x) (Set.Ioi 0) :=
    (hf'.integrableOn_poly_mul P).add
      (deriv_genLaguerre_mul_laguerreWeight_integrableOn hf hf_sub P)
  have htend : Filter.Tendsto g Filter.atTop (nhds 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hg_deriv hg'_int hg_int
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv hg'_int htend
  have hg0 : g 0 = 0 := by simp [g, laguerreWeight_def, Real.zero_rpow hν.ne']
  rw [hg0, sub_zero, integral_add (hf'.integrableOn_poly_mul P)
    (deriv_genLaguerre_mul_laguerreWeight_integrableOn hf hf_sub P)] at hftc
  rw [eq_neg_of_add_eq_zero_left hftc, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [← neg_smul]
  congr 1
  ring

private lemma integral_laguerreWeight_zero_poly_mul_deriv {f : ℝ → 𝕜}
    (hf_cont : ContinuousWithinAt f (Set.Ici 0) 0)
    (hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (deriv f x) x)
    (hf : HasLaguerreTransform 0 f)
    (hf' : HasLaguerreTransform 0 (deriv f))
    (P : ℝ[X]) :
    ∫ x in Set.Ioi (0 : ℝ), (laguerreWeight 0 x * P.eval x) • deriv f x =
      -(P.eval 0 • f 0) +
        ∫ x in Set.Ioi (0 : ℝ),
          (laguerreWeight 0 x * (P.eval x - P.derivative.eval x)) • f x := by
  let g : ℝ → 𝕜 := fun x ↦ (Real.exp (-x) * P.eval x) • f x
  have hg_cont : ContinuousWithinAt g (Set.Ici 0) 0 := by
    have hw : Continuous fun x : ℝ ↦ Real.exp (-x) * P.eval x :=
      (Real.continuous_exp.comp continuous_neg).mul P.continuous
    exact ContinuousWithinAt.smul hw.continuousWithinAt hf_cont
  have hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g
        ((laguerreWeight 0 x * P.eval x) • deriv f x +
          (laguerreWeight 0 x * (P.derivative.eval x - P.eval x)) • f x) x := by
    intro x (hx : 0 < x)
    have hwp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t) * P.eval t)
        (laguerreWeight 0 x * (P.derivative.eval x - P.eval x)) x := by
      have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      refine (he.mul (P.hasDerivAt x)).congr_deriv ?_
      rw [laguerreWeight_def, Real.rpow_zero, one_mul]
      ring
    refine (HasDerivAt.smul hwp (hf_deriv x hx)).congr_deriv ?_
    rw [laguerreWeight_def, Real.rpow_zero, one_mul, add_comm]
  have hg_int : IntegrableOn g (Set.Ioi 0) :=
    (hf.integrableOn_poly_mul P).congr_fun
      (fun x _ ↦ by simp [g, laguerreWeight_def, Real.rpow_zero]) measurableSet_Ioi
  have h2_int : IntegrableOn (fun x : ℝ ↦
      (laguerreWeight 0 x * (P.derivative.eval x - P.eval x)) • f x) (Set.Ioi 0) := by
    simpa only [eval_sub] using hf.integrableOn_poly_mul (P.derivative - P)
  have hg'_int : IntegrableOn (fun x : ℝ ↦
      (laguerreWeight 0 x * P.eval x) • deriv f x +
        (laguerreWeight 0 x * (P.derivative.eval x - P.eval x)) • f x) (Set.Ioi 0) :=
    (hf'.integrableOn_poly_mul P).add h2_int
  have htend : Filter.Tendsto g Filter.atTop (nhds 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hg_deriv hg'_int hg_int
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv hg'_int htend
  have hg0 : g 0 = P.eval 0 • f 0 := by simp [g]
  rw [hg0, zero_sub, integral_add (hf'.integrableOn_poly_mul P) h2_int] at hftc
  rw [eq_sub_of_add_eq hftc, sub_eq_add_neg, ← integral_neg]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [← neg_smul]
  congr 1
  ring

/-- **Rule (`tnu1`) for `0 < ν`**:
`T^ν[f']_n = ∑_{k=0}^n c_k^ν - ν ∑_{k=0}^n c_k^{ν - 1}`. -/
theorem laguerreTransformCoeff_deriv {ν : ℝ} (hν : 0 < ν) {f : ℝ → 𝕜}
    (hf_cont : ContinuousWithinAt f (Set.Ici 0) 0)
    (hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (deriv f x) x)
    (hf : HasLaguerreTransform ν f)
    (hf_sub : HasLaguerreTransform (ν - 1) f)
    (hf' : HasLaguerreTransform ν (deriv f)) (n : ℕ) :
    laguerreTransformCoeff ν (deriv f) n =
      ∑ k ∈ range (n + 1), laguerreTransformCoeff ν f k -
        ν • ∑ k ∈ range (n + 1), laguerreTransformCoeff (ν - 1) f k := by
  rw [laguerreTransformCoeff_def,
    integral_laguerreWeight_poly_mul_deriv_of_pos hν hf_cont hf_deriv hf hf_sub hf'
      (genLaguerre ℝ ν n)]
  have hsum1 : ∑ k ∈ range (n + 1), laguerreTransformCoeff ν f k =
      ∫ x in Set.Ioi (0 : ℝ),
        (laguerreWeight ν x * ∑ k ∈ range (n + 1), (genLaguerre ℝ ν k).eval x) • f x := by
    simp only [laguerreTransformCoeff_def]
    rw [← integral_finsetSum _ fun k _ ↦ hf k]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [← Finset.sum_smul, ← mul_sum]
  have hint_k : ∀ k ∈ range (n + 1), IntegrableOn (fun x : ℝ ↦
      ν • ((laguerreWeight (ν - 1) x * (genLaguerre ℝ (ν - 1) k).eval x) • f x))
      (Set.Ioi 0) :=
    fun k _ ↦ (hf_sub k).smul ν
  have hsum2 : ν • ∑ k ∈ range (n + 1), laguerreTransformCoeff (ν - 1) f k =
      ∫ x in Set.Ioi (0 : ℝ),
        (ν * laguerreWeight (ν - 1) x * (genLaguerre ℝ ν n).eval x) • f x := by
    rw [Finset.smul_sum]
    simp only [laguerreTransformCoeff_def]
    rw [sum_congr rfl fun k _ ↦ (integral_smul ν
        (fun x : ℝ ↦ (laguerreWeight (ν - 1) x * (genLaguerre ℝ (ν - 1) k).eval x) • f x)).symm,
      ← integral_finsetSum _ hint_k]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp_rw [← Finset.smul_sum, ← Finset.sum_smul, ← mul_sum, ← eval_finsetSum,
      ← genLaguerre_eq_sum_sub_one ℝ ν n, smul_smul]
    congr 1
    ring
  have hint1 : IntegrableOn (fun x : ℝ ↦
      (laguerreWeight ν x * ∑ k ∈ range (n + 1), (genLaguerre ℝ ν k).eval x) • f x)
      (Set.Ioi 0) := by
    simpa only [← eval_finsetSum] using
      hf.integrableOn_poly_mul (∑ k ∈ range (n + 1), genLaguerre ℝ ν k)
  have hint2 : IntegrableOn (fun x : ℝ ↦
      (ν * laguerreWeight (ν - 1) x * (genLaguerre ℝ ν n).eval x) • f x) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun ((hf_sub.integrableOn_poly_mul (genLaguerre ℝ ν n)).smul ν)
      (fun x _ ↦ ?_) measurableSet_Ioi
    change ν • ((laguerreWeight (ν - 1) x * (genLaguerre ℝ ν n).eval x) • f x) = _
    rw [smul_smul, mul_assoc]
  rw [hsum1, hsum2, ← integral_sub hint1 hint2]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  have hpoly := congrArg (eval x) (derivative_sub_genLaguerre ℝ ν n)
  simp only [eval_sub, eval_neg, eval_finsetSum] at hpoly
  rw [← sub_smul]
  congr 1
  linear_combination -(laguerreWeight ν x * hpoly)

/-- **Rule (`tlLad`) for `ν = 0`**:
`T^0[f']_n = ∑_{k=0}^n c_k^0 - f(0)`. -/
theorem laguerreTransformCoeff_zero_deriv {f : ℝ → 𝕜}
    (hf_cont : ContinuousWithinAt f (Set.Ici 0) 0)
    (hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (deriv f x) x)
    (hf : HasLaguerreTransform 0 f)
    (hf' : HasLaguerreTransform 0 (deriv f)) (n : ℕ) :
    laguerreTransformCoeff 0 (deriv f) n =
      ∑ k ∈ range (n + 1), laguerreTransformCoeff 0 f k - f 0 := by
  rw [laguerreTransformCoeff_def,
    integral_laguerreWeight_zero_poly_mul_deriv hf_cont hf_deriv hf hf' (genLaguerre ℝ 0 n)]
  have hsum : ∑ k ∈ range (n + 1), laguerreTransformCoeff 0 f k =
      ∫ x in Set.Ioi (0 : ℝ),
        (laguerreWeight 0 x * ∑ k ∈ range (n + 1), (genLaguerre ℝ 0 k).eval x) • f x := by
    simp only [laguerreTransformCoeff_def]
    rw [← integral_finsetSum _ fun k _ ↦ hf k]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [← Finset.sum_smul, ← mul_sum]
  rw [hsum, eval_zero_genLaguerre_zero, one_smul, add_comm, ← sub_eq_add_neg]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  have hpoly := congrArg (eval x) (derivative_sub_genLaguerre ℝ 0 n)
  simp only [eval_sub, eval_neg, eval_finsetSum] at hpoly
  congr 1
  linear_combination -(laguerreWeight 0 x * hpoly)

/-- **Rule (`tlLad2`) for `ν = 0`**:
`T^0[f'']_n = ∑_{k=0}^n (k + 1) • c_{n - k}^0 - ((n : ℝ) + 1) • f 0 - deriv f 0`. -/
theorem laguerreTransformCoeff_zero_second_deriv {f : ℝ → 𝕜}
    (hf_cont : ContinuousWithinAt f (Set.Ici 0) 0)
    (hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (deriv f x) x)
    (hf'_cont : ContinuousWithinAt (deriv f) (Set.Ici 0) 0)
    (hf'_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (deriv f) (deriv (deriv f) x) x)
    (hf : HasLaguerreTransform 0 f)
    (hf' : HasLaguerreTransform 0 (deriv f))
    (hf'' : HasLaguerreTransform 0 (deriv (deriv f))) (n : ℕ) :
    laguerreTransformCoeff 0 (deriv (deriv f)) n =
      ∑ k ∈ range (n + 1), ((k : ℝ) + 1) • laguerreTransformCoeff 0 f (n - k) -
        ((n : ℝ) + 1) • f 0 - deriv f 0 := by
  rw [laguerreTransformCoeff_zero_deriv hf'_cont hf'_deriv hf' hf'' n]
  have hstep : ∀ k ∈ range (n + 1),
      laguerreTransformCoeff 0 (deriv f) k =
        ∑ j ∈ range (k + 1), laguerreTransformCoeff 0 f j - f 0 :=
    fun k _ ↦ laguerreTransformCoeff_zero_deriv hf_cont hf_deriv hf hf' k
  rw [sum_congr rfl hstep, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have hpow :
      PowerSeries.coeff n (PowerSeries.sigmaSeries 𝕜 ^ 2 * laguerreTransform 0 f) =
        ∑ k ∈ range (n + 1), (((k : ℕ) : 𝕜) + 1) * laguerreTransformCoeff 0 f (n - k) := by
    rw [PowerSeries.coeff_sigmaSeries_sq_mul]
    refine sum_congr rfl fun k _ ↦ by simp [coeff_laguerreTransform]
  have hpow2 :
      PowerSeries.coeff n (PowerSeries.sigmaSeries 𝕜 ^ 2 * laguerreTransform 0 f) =
        ∑ k ∈ range (n + 1), ∑ j ∈ range (k + 1), laguerreTransformCoeff 0 f j := by
    rw [pow_two, mul_assoc, PowerSeries.coeff_sigmaSeries_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_sigmaSeries_mul]
    refine sum_congr rfl fun j _ ↦ by simp [coeff_laguerreTransform]
  have hconv :
      ∑ k ∈ range (n + 1), ∑ j ∈ range (k + 1), laguerreTransformCoeff 0 f j =
        ∑ k ∈ range (n + 1), ((k : ℝ) + 1) • laguerreTransformCoeff 0 f (n - k) := by
    rw [← hpow2, hpow]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Algebra.smul_def, map_add, map_natCast, map_one]
  rw [hconv]
  simp only [Nat.cast_add, Nat.cast_one]
  have hsm : (((n : 𝕜) + 1) * f 0) = ((n : ℝ) + 1) • f 0 := by
    simp [Algebra.smul_def]
  rw [hsm]

/-- **Rule (`tnu4`)**:
`T^ν[x • f']_n = n • c_n^ν - (n + 1) • c_{n + 1}^ν`,
valid for all `-1 < ν` assuming `HasLaguerreTransform ν f` and `HasLaguerreTransform (ν + 1) f'`. -/
theorem laguerreTransformCoeff_id_smul_deriv {ν : ℝ} (hν : -1 < ν) {f : ℝ → 𝕜}
    (hf_cont : ContinuousWithinAt f (Set.Ici 0) 0)
    (hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (deriv f x) x)
    (hf : HasLaguerreTransform ν f)
    (hf' : HasLaguerreTransform (ν + 1) (deriv f)) (n : ℕ) :
    laguerreTransformCoeff ν (fun x : ℝ ↦ x • deriv f x) n =
      (n : ℝ) • laguerreTransformCoeff ν f n -
        ((n : ℝ) + 1) • laguerreTransformCoeff ν f (n + 1) := by
  have hnu1 : 0 < ν + 1 := by linarith
  have h_id_eq : laguerreTransformCoeff ν (fun x : ℝ ↦ x • deriv f x) n =
      laguerreTransformCoeff (ν + 1) (deriv f) n -
        (if n = 0 then 0 else laguerreTransformCoeff (ν + 1) (deriv f) (n - 1)) := by
    have hsplit : ∫ x in Set.Ioi (0 : ℝ),
        (laguerreWeight ν x * (genLaguerre ℝ ν n).eval x) • (x • deriv f x) =
        ∫ x in Set.Ioi (0 : ℝ),
          ((laguerreWeight (ν + 1) x * (genLaguerre ℝ (ν + 1) n).eval x) • deriv f x -
            if n = 0 then (0 : 𝕜)
            else (laguerreWeight (ν + 1) x * (genLaguerre ℝ (ν + 1) (n - 1)).eval x) •
              deriv f x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [smul_smul, laguerreWeight_def, laguerreWeight_def, Real.rpow_add hx, Real.rpow_one]
      cases n with
      | zero =>
        simp only [↓reduceIte, sub_zero, genLaguerre_zero, eval_one, mul_one]
        congr 1; ring
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← sub_smul]
        have hpas := congrArg (eval x) (genLaguerre_succ_eq_sub ℝ ν m)
        simp only [eval_sub] at hpas
        congr 1
        linear_combination x ^ ν * Real.exp (-x) * x * hpas
    rw [laguerreTransformCoeff_def, hsplit, integral_sub (hf' n)]
    · by_cases hn : n = 0
      · simp [hn, laguerreTransformCoeff_def]
      · simp [hn, laguerreTransformCoeff_def]
    · by_cases hn : n = 0
      · simp [hn]
      · simp only [ite_eq_right hn]
        exact hf' (n - 1)
  have hf_add1 : HasLaguerreTransform (ν + 1) f := hf.add_one
  have hf_add1_sub : HasLaguerreTransform ((ν + 1) - 1) f := by
    simpa only [add_sub_cancel_right] using hf
  have h1 := laguerreTransformCoeff_deriv hnu1 hf_cont hf_deriv hf_add1 hf_add1_sub hf' n
  rw [add_sub_cancel_right] at h1
  have hc_shift : laguerreTransformCoeff (ν + 1) f n -
      (ν + 1) • laguerreTransformCoeff ν f n =
      (n : ℝ) • laguerreTransformCoeff ν f n -
        ((n : ℝ) + 1) • laguerreTransformCoeff ν f (n + 1) := by
    have heq : laguerreTransformCoeff (ν + 1) f n =
        ∫ x in Set.Ioi (0 : ℝ),
          (((n : ℝ) + ν + 1) • ((laguerreWeight ν x * (genLaguerre ℝ ν n).eval x) • f x) -
            ((n : ℝ) + 1) •
              ((laguerreWeight ν x * (genLaguerre ℝ ν (n + 1)).eval x) • f x)) := by
      rw [laguerreTransformCoeff_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      have hx_eq := congrArg (eval x) (X_mul_genLaguerre_succ_param ℝ ν n)
      simp only [eval_mul, eval_X, eval_sub, eval_C] at hx_eq
      rw [laguerreWeight_def, Real.rpow_add hx, Real.rpow_one, smul_smul, smul_smul, ← sub_smul]
      congr 1
      calc x ^ ν * x * Real.exp (-x) * (genLaguerre ℝ (ν + 1) n).eval x
          = (x ^ ν * Real.exp (-x)) * (x * (genLaguerre ℝ (ν + 1) n).eval x) := by ring
        _ = (x ^ ν * Real.exp (-x)) *
              (((n : ℝ) + ν + 1) * (genLaguerre ℝ ν n).eval x -
                ((n : ℝ) + 1) * (genLaguerre ℝ ν (n + 1)).eval x) := by rw [hx_eq]
        _ = ((n : ℝ) + ν + 1) * (x ^ ν * Real.exp (-x) * (genLaguerre ℝ ν n).eval x) -
              ((n : ℝ) + 1) * (x ^ ν * Real.exp (-x) * (genLaguerre ℝ ν (n + 1)).eval x) := by ring
    have hint1 : IntegrableOn (fun x : ℝ ↦
        ((n : ℝ) + ν + 1) • ((laguerreWeight ν x * (genLaguerre ℝ ν n).eval x) • f x))
        (Set.Ioi 0) :=
      (hf n).smul ((n : ℝ) + ν + 1)
    have hint2 : IntegrableOn (fun x : ℝ ↦
        ((n : ℝ) + 1) • ((laguerreWeight ν x * (genLaguerre ℝ ν (n + 1)).eval x) • f x))
        (Set.Ioi 0) :=
      (hf (n + 1)).smul ((n : ℝ) + 1)
    rw [heq, integral_sub hint1 hint2, integral_smul, integral_smul]
    change ((n : ℝ) + ν + 1) • laguerreTransformCoeff ν f n -
        ((n : ℝ) + 1) • laguerreTransformCoeff ν f (n + 1) -
        (ν + 1) • laguerreTransformCoeff ν f n = _
    rw [sub_right_comm, ← sub_smul]
    congr 1
    congr 1
    ring
  rw [h_id_eq, h1]
  cases n with
  | zero =>
    simp only [↓reduceIte, sub_zero, Nat.cast_zero, zero_add, range_one, sum_singleton,
      zero_smul] at hc_shift ⊢
    linear_combination hc_shift
  | succ m =>
    have h2 := laguerreTransformCoeff_deriv hnu1 hf_cont hf_deriv hf_add1 hf_add1_sub hf' m
    rw [add_sub_cancel_right] at h2
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [h2, sum_range_succ (fun k ↦ laguerreTransformCoeff (ν + 1) f k) (m + 1),
      sum_range_succ (fun k ↦ laguerreTransformCoeff ν f k) (m + 1), smul_add, ← hc_shift]
    abel

/-- **Sturm–Liouville eigenvalue rule (`LaguerreTL` / `tlLa`)**:
`T^ν[ℒ^ν[f]]_n = -n • T^ν[f]_n`,
for `-1 < ν`, `f` continuous at `0⁺`, `x^(ν+1) f'(x) → 0` as `x → 0⁺`, `C^2` on `(0, ∞)`,
with `HasLaguerreTransform ν f`, `HasLaguerreTransform (ν + 1) (deriv f)`, and
`HasLaguerreTransform ν (laguerreSturmLiouvilleOp ν f)`. -/
theorem laguerreTransformCoeff_sturmLiouville {ν : ℝ} (hν : -1 < ν) {f : ℝ → 𝕜}
    (hf_cont : ContinuousWithinAt f (Set.Ici 0) 0)
    (hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (deriv f x) x)
    (hf'_lim : Filter.Tendsto (fun x : ℝ ↦ x ^ (ν + 1) • deriv f x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0))
    (hf'_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (deriv f) (deriv (deriv f) x) x)
    (hf : HasLaguerreTransform ν f)
    (hf' : HasLaguerreTransform (ν + 1) (deriv f))
    (hf_op : HasLaguerreTransform ν (laguerreSturmLiouvilleOp ν f)) (n : ℕ) :
    laguerreTransformCoeff ν (laguerreSturmLiouvilleOp ν f) n =
      (-(n : ℝ)) • laguerreTransformCoeff ν f n := by
  let P := genLaguerre ℝ ν n
  let g1 : ℝ → 𝕜 := fun x ↦
    if x = 0 then 0 else (laguerreWeight (ν + 1) x * P.eval x) • deriv f x
  have hg1_cont : ContinuousWithinAt g1 (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, show g1 0 = 0 from ite_eq_left rfl]
    have htend0 : Filter.Tendsto g1 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hprod : Filter.Tendsto
          (fun x : ℝ ↦ (Real.exp (-x) * P.eval x) • (x ^ (ν + 1) • deriv f x))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.exp (-0) * P.eval 0) • (0 : 𝕜))) :=
        (((Real.continuous_exp.comp continuous_neg).mul P.continuous).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).smul hf'_lim
      rw [smul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      simp only [g1, ite_eq_right hx.ne', laguerreWeight_def, smul_smul]
      congr 1
      ring
    have hic : nhdsWithin (0 : ℝ) (Set.Ici 0) = pure (0 : ℝ) ⊔ nhdsWithin 0 (Set.Ioi 0) := by
      rw [← Set.insert_Ioi, nhdsWithin_insert]
    rw [Filter.Tendsto, hic, Filter.map_sup, Filter.map_pure, show g1 0 = 0 from ite_eq_left rfl,
      sup_le_iff]
    exact ⟨pure_le_nhds 0, htend0⟩
  have hg1_eq : ∀ {x : ℝ}, 0 < x →
      g1 x = (laguerreWeight (ν + 1) x * P.eval x) • deriv f x :=
    fun hx ↦ ite_eq_right hx.ne'
  have hg1_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g1
        ((laguerreWeight ν x * P.eval x) • laguerreSturmLiouvilleOp ν f x +
          (laguerreWeight (ν + 1) x * P.derivative.eval x) • deriv f x) x := by
    intro x (hx : 0 < x)
    have hprod := (P.hasDerivAt x).smul
      (laguerreWeight_mul_laguerreSturmLiouvilleOp_eq_deriv ν hx (hf'_deriv x hx))
    have hev : g1 =ᶠ[nhds x] fun t : ℝ ↦ P.eval t • (laguerreWeight (ν + 1) t • deriv f t) := by
      filter_upwards [eventually_gt_nhds hx] with t ht
      rw [hg1_eq ht, smul_smul, mul_comm]
    refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [smul_smul, smul_smul, mul_comm (P.eval x), mul_comm (P.derivative.eval x), add_comm]
  have hg1_int : IntegrableOn g1 (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hf'.integrableOn_poly_mul P)
      (fun x (hx : 0 < x) ↦ (hg1_eq hx).symm) measurableSet_Ioi
  have hterm1_int : IntegrableOn
      (fun x : ℝ ↦ (laguerreWeight ν x * P.eval x) • laguerreSturmLiouvilleOp ν f x) (Set.Ioi 0) :=
    hf_op n
  have hterm2_int : IntegrableOn
      (fun x : ℝ ↦ (laguerreWeight (ν + 1) x * P.derivative.eval x) • deriv f x) (Set.Ioi 0) :=
    hf'.integrableOn_poly_mul P.derivative
  have hg1'_int : IntegrableOn (fun x : ℝ ↦
      (laguerreWeight ν x * P.eval x) • laguerreSturmLiouvilleOp ν f x +
        (laguerreWeight (ν + 1) x * P.derivative.eval x) • deriv f x) (Set.Ioi 0) :=
    hterm1_int.add hterm2_int
  have hftc1 := integral_Ioi_of_hasDerivAt_of_tendsto hg1_cont hg1_deriv hg1'_int
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hg1_deriv hg1'_int hg1_int)
  rw [show g1 0 = 0 from ite_eq_left rfl, sub_zero, integral_add hterm1_int hterm2_int] at hftc1
  have hfirst := eq_neg_of_add_eq_zero_left hftc1
  let g2 : ℝ → 𝕜 := fun x ↦ (laguerreWeight (ν + 1) x * P.derivative.eval x) • f x
  have hnu1_pos : 0 < ν + 1 := by linarith
  have hg2_cont : ContinuousWithinAt g2 (Set.Ici 0) 0 := by
    have hrpow : Continuous fun x : ℝ ↦ x ^ (ν + 1) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hnu1_pos.le
    have hw : Continuous fun x : ℝ ↦ laguerreWeight (ν + 1) x * P.derivative.eval x := by
      simp_rw [laguerreWeight_def]
      exact (hrpow.mul (Real.continuous_exp.comp continuous_neg)).mul P.derivative.continuous
    exact ContinuousWithinAt.smul hw.continuousWithinAt hf_cont
  have hg2_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g2
        ((laguerreWeight (ν + 1) x * P.derivative.eval x) • deriv f x -
          (laguerreWeight ν x * ((n : ℝ) * P.eval x)) • f x) x := by
    intro x (hx : 0 < x)
    have hw_exp : HasDerivAt (laguerreWeight (ν + 1))
        ((ν + 1 - x) * laguerreWeight ν x) x := by
      refine (hasDerivAt_laguerreWeight (ν + 1) hx).congr_deriv ?_
      rw [laguerreWeight_def, laguerreWeight_def, rpow_add_one_eq_mul hx ν]
      field_simp [hx.ne']
    have hode := congrArg (eval x) (genLaguerre_ode ℝ ν n)
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_zero] at hode
    have hw : HasDerivAt (fun t : ℝ ↦ laguerreWeight (ν + 1) t * P.derivative.eval t)
        (-(laguerreWeight ν x * ((n : ℝ) * P.eval x))) x := by
      refine (hw_exp.mul (P.derivative.hasDerivAt x)).congr_deriv ?_
      simp only [laguerreWeight_def]; rw [rpow_add_one_eq_mul hx ν]
      linear_combination (x ^ ν * Real.exp (-x)) * hode
    refine (HasDerivAt.smul hw (hf_deriv x hx)).congr_deriv ?_
    rw [neg_smul, add_comm]; abel
  have h2b_int : IntegrableOn
      (fun x : ℝ ↦ (laguerreWeight ν x * ((n : ℝ) * P.eval x)) • f x) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((hf n).smul (n : ℝ)) (fun x _ ↦ by
      change (n : ℝ) • ((laguerreWeight ν x * P.eval x) • f x) = _
      rw [smul_smul]; congr 1; ring) measurableSet_Ioi
  have hg2'_int : IntegrableOn (fun x : ℝ ↦
      (laguerreWeight (ν + 1) x * P.derivative.eval x) • deriv f x -
        (laguerreWeight ν x * ((n : ℝ) * P.eval x)) • f x) (Set.Ioi 0) :=
    hterm2_int.sub h2b_int
  have hftc2 := integral_Ioi_of_hasDerivAt_of_tendsto hg2_cont hg2_deriv hg2'_int
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hg2_deriv hg2'_int
      (hf.add_one.integrableOn_poly_mul P.derivative))
  have hg2_0 : g2 0 = 0 := by simp [g2, laguerreWeight_def, Real.zero_rpow hnu1_pos.ne']
  rw [hg2_0, sub_zero, integral_sub hterm2_int h2b_int, sub_eq_zero] at hftc2
  have hpull : ∫ x in Set.Ioi (0 : ℝ), (laguerreWeight ν x * ((n : ℝ) * P.eval x)) • f x =
      (n : ℝ) • laguerreTransformCoeff ν f n := by
    rw [laguerreTransformCoeff_def, ← integral_smul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [smul_smul]; congr 1; ring
  rw [laguerreTransformCoeff_def, hfirst, hftc2, hpull, neg_smul]

private lemma hasLaguerreTransform_sturmLiouvilleOp {ν : ℝ} {f : ℝ → 𝕜}
    (hf' : HasLaguerreTransform ν (deriv f))
    (hf'_add : HasLaguerreTransform (ν + 1) (deriv f))
    (hf'' : HasLaguerreTransform ν (fun x : ℝ ↦ x • deriv (deriv f) x)) :
    HasLaguerreTransform ν (laguerreSturmLiouvilleOp ν f) := by
  intro m
  refine IntegrableOn.congr_fun
    (((hf'' m).add ((hf' m).smul (ν + 1))).sub (hf'_add.id_smul m)) (fun x _ ↦ ?_)
    measurableSet_Ioi
  change (laguerreWeight ν x * (genLaguerre ℝ ν m).eval x) • (x • deriv (deriv f) x) +
      (ν + 1) • ((laguerreWeight ν x * (genLaguerre ℝ ν m).eval x) • deriv f x) -
      (laguerreWeight ν x * (genLaguerre ℝ ν m).eval x) • (x • deriv f x) = _
  rw [laguerreSturmLiouvilleOp_def, smul_add]
  simp only [smul_smul]
  rw [add_sub_assoc, ← sub_smul]
  congr 1; congr 1; ring

/-- **Rule (`tnu5`)**:
`T^ν[x • f'']_n = -(ν + 1) • T^ν[f']_n - (n + 1) • c_{n + 1}^ν`,
valid for `0 < ν` (expressing `T^ν[f']_n` via `tnu1`). -/
theorem laguerreTransformCoeff_id_smul_second_deriv {ν : ℝ} (hν : 0 < ν) {f : ℝ → 𝕜}
    (hf_cont : ContinuousWithinAt f (Set.Ici 0) 0)
    (hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (deriv f x) x)
    (hf'_lim : Filter.Tendsto (fun x : ℝ ↦ x ^ (ν + 1) • deriv f x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0))
    (hf'_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (deriv f) (deriv (deriv f) x) x)
    (hf : HasLaguerreTransform ν f)
    (hf_sub : HasLaguerreTransform (ν - 1) f)
    (hf' : HasLaguerreTransform ν (deriv f))
    (hf'_add : HasLaguerreTransform (ν + 1) (deriv f))
    (hf'' : HasLaguerreTransform ν (fun x : ℝ ↦ x • deriv (deriv f) x)) (n : ℕ) :
    laguerreTransformCoeff ν (fun x : ℝ ↦ x • deriv (deriv f) x) n =
      (-(ν + 1)) • (∑ k ∈ range (n + 1), laguerreTransformCoeff ν f k -
          ν • ∑ k ∈ range (n + 1), laguerreTransformCoeff (ν - 1) f k) -
        ((n : ℝ) + 1) • laguerreTransformCoeff ν f (n + 1) := by
  have hν_gt : -1 < ν := by linarith
  have h1 := laguerreTransformCoeff_deriv hν hf_cont hf_deriv hf hf_sub hf' n
  have h4 := laguerreTransformCoeff_id_smul_deriv hν_gt hf_cont hf_deriv hf hf'_add n
  have h_op := hasLaguerreTransform_sturmLiouvilleOp hf' hf'_add hf''
  have hsl := laguerreTransformCoeff_sturmLiouville hν_gt hf_cont hf_deriv hf'_lim hf'_deriv hf
    hf'_add h_op n
  have hsplit : laguerreTransformCoeff ν (fun x : ℝ ↦ x • deriv (deriv f) x) n =
      laguerreTransformCoeff ν (laguerreSturmLiouvilleOp ν f) n -
        (ν + 1) • laguerreTransformCoeff ν (deriv f) n +
        laguerreTransformCoeff ν (fun x : ℝ ↦ x • deriv f x) n := by
    have hsmul_int : IntegrableOn (fun x : ℝ ↦
        (ν + 1) • ((laguerreWeight ν x * (genLaguerre ℝ ν n).eval x) • deriv f x))
        (Set.Ioi 0) := (hf' n).smul (ν + 1)
    have hsub_int : IntegrableOn (fun x : ℝ ↦
        (laguerreWeight ν x * (genLaguerre ℝ ν n).eval x) • laguerreSturmLiouvilleOp ν f x -
          (ν + 1) • ((laguerreWeight ν x * (genLaguerre ℝ ν n).eval x) • deriv f x))
        (Set.Ioi 0) := (h_op n).sub hsmul_int
    have hsmul_eq : (ν + 1) • laguerreTransformCoeff ν (deriv f) n =
        ∫ x in Set.Ioi (0 : ℝ),
          (ν + 1) • ((laguerreWeight ν x * (genLaguerre ℝ ν n).eval x) • deriv f x) :=
      (integral_smul (ν + 1) _).symm
    rw [laguerreTransformCoeff_def, show ∫ x in Set.Ioi (0 : ℝ),
        (laguerreWeight ν x * (genLaguerre ℝ ν n).eval x) • (x • deriv (deriv f) x) =
        ∫ x in Set.Ioi (0 : ℝ),
          ((laguerreWeight ν x * (genLaguerre ℝ ν n).eval x) • laguerreSturmLiouvilleOp ν f x -
            (ν + 1) • ((laguerreWeight ν x * (genLaguerre ℝ ν n).eval x) • deriv f x)) +
            (laguerreWeight ν x * (genLaguerre ℝ ν n).eval x) • (x • deriv f x) from
        setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
          rw [laguerreSturmLiouvilleOp_def, smul_add]
          simp only [smul_smul]
          rw [show (laguerreWeight ν x * (genLaguerre ℝ ν n).eval x * (ν + 1 - x)) • deriv f x =
              ((ν + 1) * (laguerreWeight ν x * (genLaguerre ℝ ν n).eval x)) • deriv f x -
                (laguerreWeight ν x * (genLaguerre ℝ ν n).eval x * x) • deriv f x by
              rw [← sub_smul]; congr 1; ring]
          abel,
      integral_add hsub_int (hf'_add.id_smul n), integral_sub (h_op n) hsmul_int, hsmul_eq,
      laguerreTransformCoeff_def, laguerreTransformCoeff_def]
  rw [hsplit, hsl, h1, h4, neg_smul, neg_smul]
  abel

/-- **Iterated Sturm–Liouville eigenvalue rule (`tlLa2`)**:
`T^ν[ℒ^ν[ℒ^ν[f]]]_n = (n : ℝ) ^ 2 • T^ν[f]_n` for `-1 < ν`. -/
theorem laguerreTransformCoeff_sturmLiouville_sq {ν : ℝ} (hν : -1 < ν) {f : ℝ → 𝕜}
    (hf_cont : ContinuousWithinAt f (Set.Ici 0) 0)
    (hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (deriv f x) x)
    (hf'_lim : Filter.Tendsto (fun x : ℝ ↦ x ^ (ν + 1) • deriv f x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0))
    (hf'_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (deriv f) (deriv (deriv f) x) x)
    (hop_cont : ContinuousWithinAt (laguerreSturmLiouvilleOp ν f) (Set.Ici 0) 0)
    (hop_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (laguerreSturmLiouvilleOp ν f) (deriv (laguerreSturmLiouvilleOp ν f) x) x)
    (hop'_lim : Filter.Tendsto (fun x : ℝ ↦ x ^ (ν + 1) • deriv (laguerreSturmLiouvilleOp ν f) x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hop'_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (deriv (laguerreSturmLiouvilleOp ν f))
        (deriv (deriv (laguerreSturmLiouvilleOp ν f)) x) x)
    (hf : HasLaguerreTransform ν f)
    (hf' : HasLaguerreTransform (ν + 1) (deriv f))
    (hf_op : HasLaguerreTransform ν (laguerreSturmLiouvilleOp ν f))
    (hf_op' : HasLaguerreTransform (ν + 1) (deriv (laguerreSturmLiouvilleOp ν f)))
    (hf_op2 : HasLaguerreTransform ν (laguerreSturmLiouvilleOp ν (laguerreSturmLiouvilleOp ν f)))
    (n : ℕ) :
    laguerreTransformCoeff ν (laguerreSturmLiouvilleOp ν (laguerreSturmLiouvilleOp ν f)) n =
      ((n : ℝ) ^ 2) • laguerreTransformCoeff ν f n := by
  rw [laguerreTransformCoeff_sturmLiouville hν hop_cont hop_deriv hop'_lim hop'_deriv
    hf_op hf_op' hf_op2 n,
    laguerreTransformCoeff_sturmLiouville hν hf_cont hf_deriv hf'_lim hf'_deriv hf hf' hf_op n,
    smul_smul]
  congr 1
  ring

end OperationalRules

/-! ### Section 2: `PowerSeries` Operational Calculus Formulations -/

section PowerSeriesOperational

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Order-`0` derivative rule in `PowerSeries 𝕜`:
`laguerreTransform 0 (deriv f) = sigmaSeries 𝕜 * (laguerreTransform 0 f - PowerSeries.C (f 0))`. -/
theorem laguerreTransform_zero_deriv {f : ℝ → 𝕜}
    (hf_cont : ContinuousWithinAt f (Set.Ici 0) 0)
    (hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (deriv f x) x)
    (hf : HasLaguerreTransform 0 f)
    (hf' : HasLaguerreTransform 0 (deriv f)) :
    laguerreTransform 0 (deriv f) =
      PowerSeries.sigmaSeries 𝕜 * (laguerreTransform 0 f - PowerSeries.C (f 0)) := by
  ext n
  rw [coeff_laguerreTransform, laguerreTransformCoeff_zero_deriv hf_cont hf_deriv hf hf' n,
    PowerSeries.coeff_sigmaSeries_mul]
  have hsub : ∑ k ∈ range (n + 1),
      PowerSeries.coeff k (laguerreTransform 0 f - PowerSeries.C (f 0)) =
      ∑ k ∈ range (n + 1), (laguerreTransformCoeff 0 f k - if k = 0 then f 0 else 0) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [map_sub, coeff_laguerreTransform, PowerSeries.coeff_C]
  rw [hsub, sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_range.mpr (Nat.succ_pos n))]

/-- Order-`0` second-derivative rule in `PowerSeries 𝕜`:
`laguerreTransform 0 (deriv (deriv f)) =
  sigmaSeries 𝕜 ^ 2 * (laguerreTransform 0 f - C (f 0)) - C (deriv f 0) * sigmaSeries 𝕜`. -/
theorem laguerreTransform_zero_second_deriv {f : ℝ → 𝕜}
    (hf_cont : ContinuousWithinAt f (Set.Ici 0) 0)
    (hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (deriv f x) x)
    (hf'_cont : ContinuousWithinAt (deriv f) (Set.Ici 0) 0)
    (hf'_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (deriv f) (deriv (deriv f) x) x)
    (hf : HasLaguerreTransform 0 f)
    (hf' : HasLaguerreTransform 0 (deriv f))
    (hf'' : HasLaguerreTransform 0 (deriv (deriv f))) :
    laguerreTransform 0 (deriv (deriv f)) =
      PowerSeries.sigmaSeries 𝕜 ^ 2 * (laguerreTransform 0 f - PowerSeries.C (f 0)) -
        PowerSeries.C (deriv f 0) * PowerSeries.sigmaSeries 𝕜 := by
  rw [laguerreTransform_zero_deriv hf'_cont hf'_deriv hf' hf'',
    laguerreTransform_zero_deriv hf_cont hf_deriv hf hf']
  ring

/-- Coefficient-level Sturm–Liouville eigenvalue rule on `laguerreTransform`:
`coeff n (laguerreTransform ν (laguerreSturmLiouvilleOp ν f)) =`
`(-n) • coeff n (laguerreTransform ν f)`. -/
theorem laguerreTransform_sturmLiouville_coeff {ν : ℝ} (hν : -1 < ν) {f : ℝ → 𝕜}
    (hf_cont : ContinuousWithinAt f (Set.Ici 0) 0)
    (hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (deriv f x) x)
    (hf'_lim : Filter.Tendsto (fun x : ℝ ↦ x ^ (ν + 1) • deriv f x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0))
    (hf'_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (deriv f) (deriv (deriv f) x) x)
    (hf : HasLaguerreTransform ν f)
    (hf' : HasLaguerreTransform (ν + 1) (deriv f))
    (hf_op : HasLaguerreTransform ν (laguerreSturmLiouvilleOp ν f)) (n : ℕ) :
    PowerSeries.coeff n (laguerreTransform ν (laguerreSturmLiouvilleOp ν f)) =
      (-(n : ℝ)) • PowerSeries.coeff n (laguerreTransform ν f) := by
  rw [coeff_laguerreTransform, coeff_laguerreTransform]
  exact laguerreTransformCoeff_sturmLiouville hν hf_cont hf_deriv hf'_lim hf'_deriv hf hf' hf_op n

/-- Sturm–Liouville differential operator rule in `PowerSeries 𝕜`:
`laguerreTransform ν (laguerreSturmLiouvilleOp ν f) =
  -(PowerSeries.X * PowerSeries.derivative (laguerreTransform ν f))`. -/
theorem laguerreTransform_sturmLiouville {ν : ℝ} (hν : -1 < ν) {f : ℝ → 𝕜}
    (hf_cont : ContinuousWithinAt f (Set.Ici 0) 0)
    (hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (deriv f x) x)
    (hf'_lim : Filter.Tendsto (fun x : ℝ ↦ x ^ (ν + 1) • deriv f x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0))
    (hf'_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (deriv f) (deriv (deriv f) x) x)
    (hf : HasLaguerreTransform ν f)
    (hf' : HasLaguerreTransform (ν + 1) (deriv f))
    (hf_op : HasLaguerreTransform ν (laguerreSturmLiouvilleOp ν f)) :
    laguerreTransform ν (laguerreSturmLiouvilleOp ν f) =
      -(PowerSeries.X * PowerSeries.derivative (laguerreTransform ν f)) := by
  ext n
  rw [laguerreTransform_sturmLiouville_coeff hν hf_cont hf_deriv hf'_lim hf'_deriv hf hf' hf_op n,
    map_neg]
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_X_mul]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Algebra.smul_def,
      RCLike.algebraMap_eq_ofReal]
    push_cast
    ring

end PowerSeriesOperational

/-! ### Section 3: Non-Vacuity Witnesses and Sharpness Counterexample -/

section Witnesses

/-- Concrete non-vacuity witness on a genuine non-polynomial exponential function `f(x) = exp (-x)`
for `ν = 1 > 0`: `T^1[exp (-x)]_0 = 1 / 4` and `T^1[ℒ^1[f]]_0 = 0`. -/
theorem laguerreTransform_witness_exp_neg :
    HasLaguerreTransform (1 : ℝ) (fun x : ℝ ↦ Real.exp (-x)) ∧
      laguerreTransformCoeff (1 : ℝ) (fun x : ℝ ↦ Real.exp (-x)) 0 = (1 / 4 : ℝ) ∧
      laguerreTransformCoeff (1 : ℝ)
        (laguerreSturmLiouvilleOp (1 : ℝ) (fun x : ℝ ↦ Real.exp (-x))) 0 = 0 := by
  have hL : HasLaguerreTransform (1 : ℝ) (fun x : ℝ ↦ Real.exp (-x)) := by
    have h := hasLaguerreTransform_exp_mul (by norm_num : (-1 : ℝ) < 1) (a := -1) (by norm_num)
    intro n
    exact (h n).congr_fun (fun x _ ↦ by dsimp only; rw [neg_one_mul]) measurableSet_Ioi
  refine ⟨hL, ?_, ?_⟩
  · have hc := laguerreTransformCoeff_exp_mul (by norm_num : (-1 : ℝ) < 1) (a := -1) (by norm_num) 0
    have hce : (fun x : ℝ ↦ Real.exp ((-1 : ℝ) * x)) = fun x : ℝ ↦ Real.exp (-x) :=
      _root_.funext fun x ↦ by rw [neg_one_mul]
    rw [hce, show (1 : ℝ) + (0 : ℕ) + 1 = (2 : ℝ) by norm_num, Nat.factorial_zero, Nat.cast_one,
      div_one, pow_zero, mul_one, show Real.Gamma (2 : ℝ) = 1 by simp, one_mul,
      show (1 : ℝ) - (-1 : ℝ) = (2 : ℝ) by norm_num, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast] at hc
    linarith
  · have hdf : ∀ x : ℝ, deriv (fun t : ℝ ↦ Real.exp (-t)) x = -Real.exp (-x) := fun x ↦ by
      simpa using (hasDerivAt_neg x).exp.deriv
    have hdf_fun : (deriv fun t : ℝ ↦ Real.exp (-t)) = fun t : ℝ ↦ -Real.exp (-t) :=
      _root_.funext hdf
    have hddf : ∀ x : ℝ, deriv (deriv (fun t : ℝ ↦ Real.exp (-t))) x = Real.exp (-x) := fun x ↦ by
      rw [hdf_fun]
      simpa using (hasDerivAt_neg x).exp.neg.deriv
    have hf_cont : ContinuousWithinAt (fun t : ℝ ↦ Real.exp (-t)) (Set.Ici 0) 0 :=
      (Real.continuous_exp.comp continuous_neg).continuousWithinAt
    have hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ ↦ Real.exp (-t))
        (deriv (fun t : ℝ ↦ Real.exp (-t)) x) x := fun x _ ↦ by
      rw [hdf]; simpa using (hasDerivAt_neg x).exp
    have hf'_lim : Filter.Tendsto
        (fun x : ℝ ↦ x ^ ((1 : ℝ) + 1) • deriv (fun t : ℝ ↦ Real.exp (-t)) x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : Continuous fun x : ℝ ↦ x ^ (2 : ℕ) * (-Real.exp (-x)) :=
        (continuous_pow 2).mul (Real.continuous_exp.comp continuous_neg).neg
      have ht := (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, Real.exp_zero,
        mul_neg, mul_one] at ht
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _
      rw [hdf, smul_eq_mul, show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    have hf'_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (deriv (fun t : ℝ ↦ Real.exp (-t)))
        (deriv (deriv (fun t : ℝ ↦ Real.exp (-t))) x) x := fun x _ ↦ by
      have hfn : (fun t : ℝ ↦ -Real.exp (-t)) = -(fun t : ℝ ↦ Real.exp (-t)) := rfl
      rw [hddf, hdf_fun, hfn]
      exact ((hasDerivAt_neg x).exp.neg).congr_deriv (by ring)
    have hf' : HasLaguerreTransform ((1 : ℝ) + 1) (deriv (fun t : ℝ ↦ Real.exp (-t))) := by
      intro n
      refine IntegrableOn.congr_fun ((hL.add_one n).neg) (fun x _ ↦ ?_) measurableSet_Ioi
      dsimp only [Pi.neg_apply]; rw [hdf, smul_neg]
    have hf_op : HasLaguerreTransform (1 : ℝ)
        (laguerreSturmLiouvilleOp (1 : ℝ) (fun t : ℝ ↦ Real.exp (-t))) := by
      intro n
      have hpoly : IntegrableOn (fun x : ℝ ↦
          (laguerreWeight (1 : ℝ) x * (genLaguerre ℝ 1 n).eval x) •
            ((2 : ℝ) • (x • Real.exp (-x)) - (2 : ℝ) • Real.exp (-x))) (Set.Ioi 0) :=
        IntegrableOn.congr_fun
          (((hL.add_one.id_smul n).smul (2 : ℝ)).sub ((hL n).smul (2 : ℝ)))
          (fun x _ ↦ by dsimp only [Pi.sub_apply, Pi.smul_apply]; simp only [smul_eq_mul]; ring)
          measurableSet_Ioi
      refine hpoly.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      rw [laguerreSturmLiouvilleOp_def, hdf, hddf]
      simp only [smul_eq_mul]; ring
    simpa using laguerreTransformCoeff_sturmLiouville (by norm_num : (-1 : ℝ) < 1)
      hf_cont hf_deriv hf'_lim hf'_deriv hL hf' hf_op 0

/-- Sharpness counterexample for the unnormalized inverse Laguerre transform: for order `ν = 2`
and `f(x) = 1 = L_0^{(2)}(x)`, `c_0^2 = ∫₀^∞ x² e^{-x} dx = 2 ≠ 1`, so omitting the
normalization factor `n! / Γ(ν + n + 1)` yields `∑_{n=0}^∞ c_n^2 L_n^{(2)}(0) = 2 ≠ 1`, whereas
`laguerreInvTransform 2` equals `1`. -/
theorem laguerreTransform_unnormalized_inv_counterexample :
    laguerreTransformCoeff (2 : ℝ) (fun _ : ℝ ↦ (1 : ℝ)) 0 = 2 ∧
      (∑' n : ℕ, laguerreTransformCoeff (2 : ℝ) (fun _ : ℝ ↦ (1 : ℝ)) n *
        (genLaguerre ℝ 2 n).eval 0) = 2 ∧
      laguerreInvTransform (2 : ℝ) (laguerreTransformCoeff (2 : ℝ) (fun _ : ℝ ↦ (1 : ℝ))) 0 =
        1 := by
  have hcoeff : ∀ n : ℕ, laguerreTransformCoeff (2 : ℝ) (fun _ : ℝ ↦ (1 : ℝ)) n =
      if n = 0 then (2 : ℝ) else 0 := by
    intro n
    have h0 := laguerreTransformCoeff_genLaguerre (𝕜 := ℝ) (ν := 2) (by norm_num) 0 n
    simp only [genLaguerre_zero, eval_one, RCLike.ofReal_real_eq_id, id_eq] at h0
    rw [h0]
    by_cases hn : n = 0
    · subst hn
      have hG3 : Real.Gamma (2 + 1 : ℝ) = 2 := by
        simp [show (2 + 1 : ℝ) = ((2 + 1 : ℕ) : ℝ) by norm_num, Nat.factorial_two]
      simp [hG3]
    · simp [eq_comm, hn]
  refine ⟨by simpa using hcoeff 0, ?_, ?_⟩
  · rw [tsum_eq_single 0]
    · simp [hcoeff 0]
    · intro n hn
      simp [hcoeff n, hn]
  · have hinv := laguerreInvTransform_sum_genLaguerre (𝕜 := ℝ) (ν := 2) (by norm_num)
      1 (fun _ ↦ (1 : ℝ)) 0
    simpa using hinv

end Witnesses

end Polynomial

end
