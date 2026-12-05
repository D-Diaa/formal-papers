/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.IsospectralReduction.Basic
public import PaperLib.Optimization.RobustControl.HInftyCertificate
public import TauCeti.Analysis.Matrix.L2OpNorm
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# MIMO Rational Transfer Matrices, Hardy Spaces, and Small-Gain Feedback Closure

Complex evaluation of real rational functions and transfer matrices (`PaperLib.RatFunc.evalℂ`,
`PaperLib.Matrix.evalℂ`), the real-rational Hardy and Lebesgue spaces $\mathcal{RH}_\infty$,
$\mathcal{RL}_\infty$, and $\mathcal{RL}_2$ (`PaperLib.RatFunc.IsRHInfty`,
`PaperLib.RatFunc.IsRLInfty`, `PaperLib.RatFunc.IsRL2`), subalgebra closure, boundedness on the
closed right half-plane and imaginary axis, the frequency-domain $\mathcal{H}_\infty$ spectral norm
(`PaperLib.Matrix.hInftyNormℂ`), and small-gain feedback inversion closure in $\mathcal{RH}_\infty$
and $\mathcal{RL}_\infty$.

## Main declarations

* `PaperLib.RatFunc.evalℂ`, `PaperLib.RatFunc.evalℂ_def`, `PaperLib.RatFunc.evalℂ_zero`,
  `PaperLib.RatFunc.evalℂ_one`, `PaperLib.RatFunc.evalℂ_C`, `PaperLib.RatFunc.evalℂ_X`,
  `PaperLib.RatFunc.evalℂ_algebraMap`, `PaperLib.RatFunc.evalℂ_neg`,
  `PaperLib.RatFunc.evalℂ_add`, `PaperLib.RatFunc.evalℂ_sub`, `PaperLib.RatFunc.evalℂ_mul`,
  `PaperLib.RatFunc.evalℂ_div`, `PaperLib.RatFunc.evalℂ_div_poly`,
  `PaperLib.RatFunc.continuousOn_evalℂ`, `PaperLib.RatFunc.evalℂ_star`.
* `PaperLib.RatFunc.IsRLInfty`, `PaperLib.RatFunc.IsRL2`, `PaperLib.RatFunc.IsRHInfty`,
  `PaperLib.RatFunc.isRHInftySubalgebra`, `PaperLib.RatFunc.isRLInftySubalgebra`,
  `PaperLib.RatFunc.IsRHInfty.isRLInfty`,
  `PaperLib.RatFunc.IsRHInfty.isRL2_of_isStrictlyProper`,
  `PaperLib.RatFunc.IsRLInfty.mul_isRL2`, `PaperLib.RatFunc.IsRL2.mul_isRLInfty`,
  `PaperLib.RatFunc.IsRLInfty.exists_norm_evalℂ_imag_le`,
  `PaperLib.RatFunc.IsRHInfty.exists_norm_evalℂ_le`,
  `PaperLib.RatFunc.IsRHInfty.inv_of_evalℂ_ne_zero`,
  `PaperLib.RatFunc.IsRLInfty.inv_of_evalℂ_ne_zero`.
* `PaperLib.Matrix.evalℂ`, `PaperLib.Matrix.evalℂ_apply`, `PaperLib.Matrix.evalℂ_one`,
  `PaperLib.Matrix.evalℂ_zero`, `PaperLib.Matrix.evalℂ_add`, `PaperLib.Matrix.evalℂ_sub`,
  `PaperLib.Matrix.evalℂ_neg`, `PaperLib.Matrix.evalℂ_smul`, `PaperLib.Matrix.evalℂ_mul`,
  `PaperLib.Matrix.evalℂ_det`, `PaperLib.Matrix.evalℂ_inv`.
* `PaperLib.Matrix.hInftyNormℂ`, `PaperLib.Matrix.hInftyNormℂ_nonneg`,
  `PaperLib.Matrix.norm_evalℂ_imag_le_hInftyNormℂ`, `PaperLib.Matrix.hInftyNormℂ_le_iff`,
  `PaperLib.Matrix.isUnit_one_add_of_l2_opNorm_le`,
  `PaperLib.Matrix.isRHInfty_inv_one_add_of_norm_le`,
  `PaperLib.Matrix.isRLInfty_inv_one_add_of_norm_le`.
* Separation results: `PaperLib.RatFunc.isRHInfty_X_add_one_inv`,
  `PaperLib.RatFunc.isRL2_X_add_one_inv`, `PaperLib.RatFunc.isRLInfty_X_sub_one_inv`,
  `PaperLib.RatFunc.not_isRHInfty_X_sub_one_inv`, `PaperLib.RatFunc.isRHInfty_X_div_X_add_one`,
  `PaperLib.RatFunc.not_isRL2_X_div_X_add_one`,
  `PaperLib.RatFunc.isStrictlyProper_one_div_X_sq_add_one`,
  `PaperLib.RatFunc.not_isRLInfty_one_div_X_sq_add_one`.
-/

public section

noncomputable section

open Filter Bornology
open scoped Topology

namespace PaperLib.RatFunc

section ComplexEval

/-- Complex evaluation of a real rational function `f : _root_.RatFunc ℝ` at `z : ℂ`, obtained by
evaluating its reduced numerator and denominator in `ℂ[X]` and dividing (`0` at poles). -/
def evalℂ (f : _root_.RatFunc ℝ) (z : ℂ) : ℂ :=
  (f.num.map Complex.ofRealHom).eval z / (f.denom.map Complex.ofRealHom).eval z

theorem evalℂ_def (f : _root_.RatFunc ℝ) (z : ℂ) :
    evalℂ f z = (f.num.map Complex.ofRealHom).eval z / (f.denom.map Complex.ofRealHom).eval z := by
  rfl

private theorem evalℂ_eq_eval (f : _root_.RatFunc ℝ) (z : ℂ) :
    evalℂ f z = _root_.RatFunc.eval Complex.ofRealHom z f := by
  rw [evalℂ_def, _root_.RatFunc.eval, Polynomial.eval_map, Polynomial.eval_map]

@[simp, grind =] theorem evalℂ_zero (z : ℂ) : evalℂ (0 : _root_.RatFunc ℝ) z = 0 := by
  simp [evalℂ_def]

@[simp, grind =] theorem evalℂ_one (z : ℂ) : evalℂ (1 : _root_.RatFunc ℝ) z = 1 := by
  simp [evalℂ_def]

@[simp, grind =] theorem evalℂ_C (r : ℝ) (z : ℂ) : evalℂ (_root_.RatFunc.C r) z = (r : ℂ) := by
  simp [evalℂ_def]

@[simp, grind =] theorem evalℂ_X (z : ℂ) : evalℂ (_root_.RatFunc.X : _root_.RatFunc ℝ) z = z := by
  simp [evalℂ_def]

@[simp, grind =] theorem evalℂ_algebraMap (p : Polynomial ℝ) (z : ℂ) :
    evalℂ (algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) p) z =
      (p.map Complex.ofRealHom).eval z := by
  simp [evalℂ_def]

private theorem denom_smul_eq_of_ne_zero {r : ℝ} (hr : r ≠ 0) (f : _root_.RatFunc ℝ) :
    (r • f).denom = f.denom := by
  apply Polynomial.eq_of_monic_of_associated (_root_.RatFunc.monic_denom _)
    (_root_.RatFunc.monic_denom _)
  refine associated_of_dvd_dvd ?_ ?_
  · have hd := _root_.RatFunc.denom_mul_dvd (_root_.RatFunc.C r) f
    rwa [← _root_.RatFunc.smul_eq_C_mul, _root_.RatFunc.denom_C, one_mul] at hd
  · have hd := _root_.RatFunc.denom_mul_dvd (_root_.RatFunc.C r⁻¹) (r • f)
    rwa [← _root_.RatFunc.smul_eq_C_mul, smul_smul, inv_mul_cancel₀ hr, one_smul,
      _root_.RatFunc.denom_C, one_mul] at hd

private theorem denom_neg_eq (f : _root_.RatFunc ℝ) : (-f).denom = f.denom :=
  neg_one_smul ℝ f ▸ denom_smul_eq_of_ne_zero (by norm_num) f

private theorem num_neg_eq (f : _root_.RatFunc ℝ) : (-f).num = -f.num := by
  have h := _root_.RatFunc.num_denom_neg f; rw [denom_neg_eq f] at h
  exact mul_right_cancel₀ (_root_.RatFunc.denom_ne_zero f) h

@[simp, grind =] theorem evalℂ_neg (f : _root_.RatFunc ℝ) (z : ℂ) :
    evalℂ (-f) z = -(evalℂ f z) := by
  simp [evalℂ_def, num_neg_eq, denom_neg_eq, neg_div]

/-- Conjugation symmetry of complex evaluation: `evalℂ f (star z) = star (evalℂ f z)`. -/
theorem evalℂ_star (f : _root_.RatFunc ℝ) (z : ℂ) : evalℂ f (star z) = star (evalℂ f z) := by
  have hpoly : ∀ p : Polynomial ℝ,
      (p.map Complex.ofRealHom).eval (star z) = star ((p.map Complex.ofRealHom).eval z) :=
    fun p ↦ by
      rw [Polynomial.eval_map, Polynomial.eval_map, Complex.star_def, Polynomial.hom_eval₂]
      congr 1; ext r; simp
  rw [evalℂ_def, hpoly f.num, hpoly f.denom, evalℂ_def, ← star_div₀]

/-- If `evalℂ f z ≠ 0`, then its denominator does not vanish at `z`. -/
theorem evalℂ_denom_ne_zero {f : _root_.RatFunc ℝ} {z : ℂ} (h : evalℂ f z ≠ 0) :
    (f.denom.map Complex.ofRealHom).eval z ≠ 0 := fun hz ↦ h (by rw [evalℂ_def, hz, div_zero])

private theorem eval_poly_ne_zero_of_dvd {p q : Polynomial ℝ} (hdvd : p ∣ q) {z : ℂ}
    (hq : (q.map Complex.ofRealHom).eval z ≠ 0) : (p.map Complex.ofRealHom).eval z ≠ 0 := by
  intro hp; apply hq; rcases hdvd with ⟨r, rfl⟩; simp [Polynomial.map_mul, hp]

/-- The denominator of `-f` does not vanish at `z` whenever the denominator of `f` does not. -/
theorem denom_neg_evalℂ_ne_zero {f : _root_.RatFunc ℝ} {z : ℂ}
    (hf : (f.denom.map Complex.ofRealHom).eval z ≠ 0) :
    ((-f).denom.map Complex.ofRealHom).eval z ≠ 0 := by rwa [denom_neg_eq]

/-- The denominator of `f + g` does not vanish at `z` if neither denominator vanishes at `z`. -/
theorem denom_add_evalℂ_ne_zero {f g : _root_.RatFunc ℝ} {z : ℂ}
    (hf : (f.denom.map Complex.ofRealHom).eval z ≠ 0)
    (hg : (g.denom.map Complex.ofRealHom).eval z ≠ 0) :
    ((f + g).denom.map Complex.ofRealHom).eval z ≠ 0 :=
  eval_poly_ne_zero_of_dvd (_root_.RatFunc.denom_add_dvd f g)
    (by simp [Polynomial.map_mul, hf, hg])

/-- The denominator of `f - g` does not vanish at `z` if neither denominator vanishes at `z`. -/
theorem denom_sub_evalℂ_ne_zero {f g : _root_.RatFunc ℝ} {z : ℂ}
    (hf : (f.denom.map Complex.ofRealHom).eval z ≠ 0)
    (hg : (g.denom.map Complex.ofRealHom).eval z ≠ 0) :
    ((f - g).denom.map Complex.ofRealHom).eval z ≠ 0 :=
  sub_eq_add_neg f g ▸ denom_add_evalℂ_ne_zero hf (denom_neg_evalℂ_ne_zero hg)

/-- The denominator of `f * g` does not vanish at `z` if neither denominator vanishes at `z`. -/
theorem denom_mul_evalℂ_ne_zero {f g : _root_.RatFunc ℝ} {z : ℂ}
    (hf : (f.denom.map Complex.ofRealHom).eval z ≠ 0)
    (hg : (g.denom.map Complex.ofRealHom).eval z ≠ 0) :
    ((f * g).denom.map Complex.ofRealHom).eval z ≠ 0 :=
  eval_poly_ne_zero_of_dvd (_root_.RatFunc.denom_mul_dvd f g)
    (by simp [Polynomial.map_mul, hf, hg])

private theorem denom_smul_evalℂ_ne_zero (r : ℝ) {f : _root_.RatFunc ℝ} {z : ℂ}
    (hf : (f.denom.map Complex.ofRealHom).eval z ≠ 0) :
    ((r • f).denom.map Complex.ofRealHom).eval z ≠ 0 := by
  rw [_root_.RatFunc.smul_eq_C_mul]; exact denom_mul_evalℂ_ne_zero (by simp) hf

/-- The denominator of a finite sum does not vanish at `z` if no summand denominator vanishes. -/
theorem denom_sum_evalℂ_ne_zero {α : Type*} (s : Finset α) (f : α → _root_.RatFunc ℝ) {z : ℂ}
    (hf : ∀ a ∈ s, ((f a).denom.map Complex.ofRealHom).eval z ≠ 0) :
    ((∑ a ∈ s, f a).denom.map Complex.ofRealHom).eval z ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact denom_add_evalℂ_ne_zero (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- The denominator of a finite product does not vanish at `z` if no factor denominator
vanishes. -/
theorem denom_prod_evalℂ_ne_zero {α : Type*} (s : Finset α) (f : α → _root_.RatFunc ℝ) {z : ℂ}
    (hf : ∀ a ∈ s, ((f a).denom.map Complex.ofRealHom).eval z ≠ 0) :
    ((∏ a ∈ s, f a).denom.map Complex.ofRealHom).eval z ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]; exact denom_mul_evalℂ_ne_zero (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- If `evalℂ f z ≠ 0`, then `(f⁻¹).denom` does not vanish at `z`. -/
theorem denom_inv_evalℂ_ne_zero {f : _root_.RatFunc ℝ} {z : ℂ} (hf0 : evalℂ f z ≠ 0) :
    ((f⁻¹).denom.map Complex.ofRealHom).eval z ≠ 0 :=
  eval_poly_ne_zero_of_dvd (_root_.RatFunc.denom_inv_dvd f)
    fun h ↦ hf0 (by rw [evalℂ_def, h, zero_div])

/-- Addition homomorphism for `evalℂ` away from poles. -/
theorem evalℂ_add {f g : _root_.RatFunc ℝ} {z : ℂ}
    (hf : (f.denom.map Complex.ofRealHom).eval z ≠ 0)
    (hg : (g.denom.map Complex.ofRealHom).eval z ≠ 0) :
    evalℂ (f + g) z = evalℂ f z + evalℂ g z := by
  rw [evalℂ_eq_eval, evalℂ_eq_eval, evalℂ_eq_eval]
  exact _root_.RatFunc.eval_add (f := Complex.ofRealHom) (a := z)
    (by simpa [Polynomial.eval_map] using hf) (by simpa [Polynomial.eval_map] using hg)

/-- Subtraction homomorphism for `evalℂ` away from poles. -/
theorem evalℂ_sub {f g : _root_.RatFunc ℝ} {z : ℂ}
    (hf : (f.denom.map Complex.ofRealHom).eval z ≠ 0)
    (hg : (g.denom.map Complex.ofRealHom).eval z ≠ 0) :
    evalℂ (f - g) z = evalℂ f z - evalℂ g z := by
  rw [sub_eq_add_neg, evalℂ_add hf (denom_neg_evalℂ_ne_zero hg), evalℂ_neg, sub_eq_add_neg]

/-- Multiplication homomorphism for `evalℂ` away from poles. -/
theorem evalℂ_mul {f g : _root_.RatFunc ℝ} {z : ℂ}
    (hf : (f.denom.map Complex.ofRealHom).eval z ≠ 0)
    (hg : (g.denom.map Complex.ofRealHom).eval z ≠ 0) :
    evalℂ (f * g) z = evalℂ f z * evalℂ g z := by
  rw [evalℂ_eq_eval, evalℂ_eq_eval, evalℂ_eq_eval]
  exact _root_.RatFunc.eval_mul (f := Complex.ofRealHom) (a := z)
    (by simpa [Polynomial.eval_map] using hf) (by simpa [Polynomial.eval_map] using hg)

@[simp, grind =] theorem evalℂ_smul (r : ℝ) (f : _root_.RatFunc ℝ) (z : ℂ) :
    evalℂ (r • f) z = (r : ℂ) * evalℂ f z := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  · by_cases hf : (f.denom.map Complex.ofRealHom).eval z = 0
    · rw [evalℂ_def, denom_smul_eq_of_ne_zero hr0 f, hf, div_zero, evalℂ_def, hf, div_zero,
        mul_zero]
    · rw [_root_.RatFunc.smul_eq_C_mul, evalℂ_mul (by simp) hf, evalℂ_C]

/-- Inversion formula for `evalℂ` away from zeros and poles. -/
theorem evalℂ_inv {f : _root_.RatFunc ℝ} {z : ℂ} (hf0 : evalℂ f z ≠ 0) :
    evalℂ (f⁻¹) z = (evalℂ f z)⁻¹ := by
  have hmul : evalℂ (f * f⁻¹) z = 1 := by
    rw [mul_inv_cancel₀ fun h ↦ by simp [h] at hf0, evalℂ_one]
  rw [evalℂ_mul (evalℂ_denom_ne_zero hf0) (denom_inv_evalℂ_ne_zero hf0)] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

/-- Division homomorphism for `evalℂ` away from poles and denominator zeros. -/
theorem evalℂ_div {f g : _root_.RatFunc ℝ} {z : ℂ}
    (hf : (f.denom.map Complex.ofRealHom).eval z ≠ 0) (hg0 : evalℂ g z ≠ 0) :
    evalℂ (f / g) z = evalℂ f z / evalℂ g z := by
  rw [div_eq_mul_inv, evalℂ_mul hf (denom_inv_evalℂ_ne_zero hg0), evalℂ_inv hg0, div_eq_mul_inv]

/-- Finite-sum homomorphism for `evalℂ` away from poles. -/
theorem evalℂ_sum {α : Type*} (s : Finset α) (f : α → _root_.RatFunc ℝ) {z : ℂ}
    (hf : ∀ a ∈ s, ((f a).denom.map Complex.ofRealHom).eval z ≠ 0) :
    evalℂ (∑ a ∈ s, f a) z = ∑ a ∈ s, evalℂ (f a) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, evalℂ_add (hf a (Finset.mem_insert_self a s))
      (denom_sum_evalℂ_ne_zero s f fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-- Finite-product homomorphism for `evalℂ` away from poles. -/
theorem evalℂ_prod {α : Type*} (s : Finset α) (f : α → _root_.RatFunc ℝ) {z : ℂ}
    (hf : ∀ a ∈ s, ((f a).denom.map Complex.ofRealHom).eval z ≠ 0) :
    evalℂ (∏ a ∈ s, f a) z = ∏ a ∈ s, evalℂ (f a) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, evalℂ_mul (hf a (Finset.mem_insert_self a s))
      (denom_prod_evalℂ_ne_zero s f fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-- Evaluation of a polynomial fraction `algebraMap p / algebraMap q` away from zeros of `q`. -/
theorem evalℂ_div_poly {p q : Polynomial ℝ} (hq : q ≠ 0) {z : ℂ}
    (hz : (q.map Complex.ofRealHom).eval z ≠ 0) :
    evalℂ (algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) p /
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) q) z =
      (p.map Complex.ofRealHom).eval z / (q.map Complex.ofRealHom).eval z := by
  set f : _root_.RatFunc ℝ := algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) p /
    algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) q
  have hfden : (f.denom.map Complex.ofRealHom).eval z ≠ 0 :=
    eval_poly_ne_zero_of_dvd (_root_.RatFunc.denom_div_dvd p q) hz
  have hrel : f.num * q = p * f.denom := (_root_.RatFunc.num_mul_eq_mul_denom_iff hq).mpr rfl
  have hev := congrArg (fun r : Polynomial ℝ ↦ (r.map Complex.ofRealHom).eval z) hrel
  simp only [Polynomial.map_mul, Polynomial.eval_mul] at hev
  rw [evalℂ_def, div_eq_div_iff hfden hz]; exact hev

/-- Continuity of `evalℂ f` at any point where its reduced denominator does not vanish. -/
theorem continuousAt_evalℂ {f : _root_.RatFunc ℝ} {z : ℂ}
    (hz : (f.denom.map Complex.ofRealHom).eval z ≠ 0) : ContinuousAt (evalℂ f) z :=
  ((f.num.map Complex.ofRealHom).continuousAt).div ((f.denom.map Complex.ofRealHom).continuousAt) hz

/-- Continuity of `evalℂ f` on the complement of the denominator roots in `ℂ`. -/
theorem continuousOn_evalℂ (f : _root_.RatFunc ℝ) :
    ContinuousOn (evalℂ f) {z : ℂ | (f.denom.map Complex.ofRealHom).eval z ≠ 0} :=
  fun _ hz ↦ (continuousAt_evalℂ hz).continuousWithinAt

end ComplexEval

section HardySpaces

/-- A real rational function `f : _root_.RatFunc ℝ` belongs to $\mathcal{RL}_\infty$ if it is
proper and its denominator has no roots on the imaginary axis `i ℝ`. -/
def IsRLInfty (f : _root_.RatFunc ℝ) : Prop :=
  IsProper f ∧
    ∀ ω : ℝ, (f.denom.map Complex.ofRealHom).eval (ω * Complex.I) ≠ 0

theorem isRLInfty_def (f : _root_.RatFunc ℝ) : IsRLInfty f =
    (IsProper f ∧
      ∀ ω : ℝ, (f.denom.map Complex.ofRealHom).eval (ω * Complex.I) ≠ 0) := by rfl

@[grind =] theorem isRLInfty_iff (f : _root_.RatFunc ℝ) : IsRLInfty f ↔
    IsProper f ∧
      ∀ ω : ℝ, (f.denom.map Complex.ofRealHom).eval (ω * Complex.I) ≠ 0 := Iff.rfl

/-- A real rational function `f : _root_.RatFunc ℝ` belongs to $\mathcal{RL}_2$ if it is strictly
proper and its denominator has no roots on the imaginary axis `i ℝ`. -/
def IsRL2 (f : _root_.RatFunc ℝ) : Prop :=
  IsStrictlyProper f ∧
    ∀ ω : ℝ, (f.denom.map Complex.ofRealHom).eval (ω * Complex.I) ≠ 0

theorem isRL2_def (f : _root_.RatFunc ℝ) : IsRL2 f =
    (IsStrictlyProper f ∧
      ∀ ω : ℝ, (f.denom.map Complex.ofRealHom).eval (ω * Complex.I) ≠ 0) := by rfl

@[grind =] theorem isRL2_iff (f : _root_.RatFunc ℝ) : IsRL2 f ↔
    IsStrictlyProper f ∧
      ∀ ω : ℝ, (f.denom.map Complex.ofRealHom).eval (ω * Complex.I) ≠ 0 :=
  Iff.rfl

/-- A real rational function `f : _root_.RatFunc ℝ` belongs to $\mathcal{RH}_\infty$ if it is
proper and its denominator has no roots in the closed right half-plane `{z : ℂ | 0 ≤ z.re}`. -/
def IsRHInfty (f : _root_.RatFunc ℝ) : Prop :=
  IsProper f ∧
    ∀ z : ℂ, 0 ≤ z.re → (f.denom.map Complex.ofRealHom).eval z ≠ 0

theorem isRHInfty_def (f : _root_.RatFunc ℝ) : IsRHInfty f =
    (IsProper f ∧
      ∀ z : ℂ, 0 ≤ z.re → (f.denom.map Complex.ofRealHom).eval z ≠ 0) := by rfl

@[grind =] theorem isRHInfty_iff (f : _root_.RatFunc ℝ) : IsRHInfty f ↔
    IsProper f ∧
      ∀ z : ℂ, 0 ≤ z.re → (f.denom.map Complex.ofRealHom).eval z ≠ 0 := Iff.rfl

theorem IsRLInfty.isProper {f : _root_.RatFunc ℝ} (hf : IsRLInfty f) :
    IsProper f := hf.1

theorem IsRLInfty.denom_evalℂ_ne_zero {f : _root_.RatFunc ℝ} (hf : IsRLInfty f) (ω : ℝ) :
    (f.denom.map Complex.ofRealHom).eval (ω * Complex.I) ≠ 0 := hf.2 ω

theorem IsRL2.isStrictlyProper {f : _root_.RatFunc ℝ} (hf : IsRL2 f) :
    IsStrictlyProper f := hf.1

theorem IsRL2.isProper {f : _root_.RatFunc ℝ} (hf : IsRL2 f) :
    IsProper f := hf.1.isProper

theorem IsRL2.denom_evalℂ_ne_zero {f : _root_.RatFunc ℝ} (hf : IsRL2 f) (ω : ℝ) :
    (f.denom.map Complex.ofRealHom).eval (ω * Complex.I) ≠ 0 := hf.2 ω

theorem IsRL2.isRLInfty {f : _root_.RatFunc ℝ} (hf : IsRL2 f) : IsRLInfty f := ⟨hf.1.isProper, hf.2⟩

theorem IsRHInfty.isProper {f : _root_.RatFunc ℝ} (hf : IsRHInfty f) :
    IsProper f := hf.1

theorem IsRHInfty.denom_evalℂ_ne_zero {f : _root_.RatFunc ℝ} (hf : IsRHInfty f) {z : ℂ}
    (hz : 0 ≤ z.re) : (f.denom.map Complex.ofRealHom).eval z ≠ 0 := hf.2 z hz

/-- Every element of $\mathcal{RH}_\infty$ belongs to $\mathcal{RL}_\infty$. -/
theorem IsRHInfty.isRLInfty {f : _root_.RatFunc ℝ} (hf : IsRHInfty f) : IsRLInfty f :=
  ⟨hf.1, fun ω ↦ hf.2 (ω * Complex.I) (by simp)⟩

/-- A strictly proper element of $\mathcal{RH}_\infty$ belongs to $\mathcal{RL}_2$. -/
theorem IsRHInfty.isRL2_of_isStrictlyProper {f : _root_.RatFunc ℝ} (hf : IsRHInfty f)
    (hsp : IsStrictlyProper f) : IsRL2 f :=
  ⟨hsp, fun ω ↦ hf.2 (ω * Complex.I) (by simp)⟩

/-- Equivalence between `IsRL2 f` and `IsRLInfty f ∧ evalAtInfty f = 0`. -/
theorem isRL2_iff_isRLInfty_and_evalAtInfty_eq_zero (f : _root_.RatFunc ℝ) :
    IsRL2 f ↔ IsRLInfty f ∧ evalAtInfty f = 0 := by
  rw [isRL2_iff, isRLInfty_iff, isStrictlyProper_iff_isProper_and_evalAtInfty_eq_zero]
  tauto

theorem isRHInfty_zero : IsRHInfty (0 : _root_.RatFunc ℝ) :=
  ⟨isProper_zero, fun _ _ ↦ by simp⟩

theorem isRHInfty_one : IsRHInfty (1 : _root_.RatFunc ℝ) :=
  ⟨isProper_one, fun _ _ ↦ by simp⟩

theorem isRHInfty_C (c : ℝ) : IsRHInfty (_root_.RatFunc.C c) :=
  ⟨isProper_C c, fun _ _ ↦ by simp⟩

theorem IsRHInfty.add {f g : _root_.RatFunc ℝ} (hf : IsRHInfty f) (hg : IsRHInfty g) :
    IsRHInfty (f + g) := ⟨hf.1.add hg.1, fun _ hz ↦ denom_add_evalℂ_ne_zero (hf.2 _ hz) (hg.2 _ hz)⟩

theorem IsRHInfty.neg {f : _root_.RatFunc ℝ} (hf : IsRHInfty f) : IsRHInfty (-f) :=
  ⟨hf.1.neg, fun _ hz ↦ denom_neg_evalℂ_ne_zero (hf.2 _ hz)⟩

theorem IsRHInfty.sub {f g : _root_.RatFunc ℝ} (hf : IsRHInfty f) (hg : IsRHInfty g) :
    IsRHInfty (f - g) := ⟨hf.1.sub hg.1, fun _ hz ↦ denom_sub_evalℂ_ne_zero (hf.2 _ hz) (hg.2 _ hz)⟩

theorem IsRHInfty.mul {f g : _root_.RatFunc ℝ} (hf : IsRHInfty f) (hg : IsRHInfty g) :
    IsRHInfty (f * g) := ⟨hf.1.mul hg.1, fun _ hz ↦ denom_mul_evalℂ_ne_zero (hf.2 _ hz) (hg.2 _ hz)⟩

theorem IsRHInfty.smul (c : ℝ) {f : _root_.RatFunc ℝ} (hf : IsRHInfty f) : IsRHInfty (c • f) :=
  ⟨hf.1.smul c, fun _ hz ↦ denom_smul_evalℂ_ne_zero c (hf.2 _ hz)⟩

/-- The real subalgebra $\mathcal{RH}_\infty \subseteq \mathbb{R}(X)$. -/
def isRHInftySubalgebra : Subalgebra ℝ (_root_.RatFunc ℝ) where
  carrier := {f : _root_.RatFunc ℝ | IsRHInfty f}; mul_mem' hf hg := hf.mul hg
  one_mem' := isRHInfty_one; add_mem' hf hg := hf.add hg; zero_mem' := isRHInfty_zero
  algebraMap_mem' c := _root_.RatFunc.algebraMap_eq_C (K := ℝ) ▸ isRHInfty_C c

@[simp, grind =] theorem mem_isRHInftySubalgebra_iff (f : _root_.RatFunc ℝ) :
    f ∈ isRHInftySubalgebra ↔ IsRHInfty f := Iff.rfl

theorem isRHInfty_sum {α : Type*} (s : Finset α) (f : α → _root_.RatFunc ℝ)
    (hf : ∀ a ∈ s, IsRHInfty (f a)) : IsRHInfty (∑ a ∈ s, f a) := isRHInftySubalgebra.sum_mem hf

theorem isRLInfty_zero : IsRLInfty (0 : _root_.RatFunc ℝ) :=
  ⟨isProper_zero, fun _ ↦ by simp⟩

theorem isRLInfty_one : IsRLInfty (1 : _root_.RatFunc ℝ) :=
  ⟨isProper_one, fun _ ↦ by simp⟩

theorem isRLInfty_C (c : ℝ) : IsRLInfty (_root_.RatFunc.C c) :=
  ⟨isProper_C c, fun _ ↦ by simp⟩

theorem IsRLInfty.add {f g : _root_.RatFunc ℝ} (hf : IsRLInfty f) (hg : IsRLInfty g) :
    IsRLInfty (f + g) := ⟨hf.1.add hg.1, fun _ ↦ denom_add_evalℂ_ne_zero (hf.2 _) (hg.2 _)⟩

theorem IsRLInfty.neg {f : _root_.RatFunc ℝ} (hf : IsRLInfty f) : IsRLInfty (-f) :=
  ⟨hf.1.neg, fun _ ↦ denom_neg_evalℂ_ne_zero (hf.2 _)⟩

theorem IsRLInfty.sub {f g : _root_.RatFunc ℝ} (hf : IsRLInfty f) (hg : IsRLInfty g) :
    IsRLInfty (f - g) := ⟨hf.1.sub hg.1, fun _ ↦ denom_sub_evalℂ_ne_zero (hf.2 _) (hg.2 _)⟩

theorem IsRLInfty.mul {f g : _root_.RatFunc ℝ} (hf : IsRLInfty f) (hg : IsRLInfty g) :
    IsRLInfty (f * g) := ⟨hf.1.mul hg.1, fun _ ↦ denom_mul_evalℂ_ne_zero (hf.2 _) (hg.2 _)⟩

theorem IsRLInfty.smul (c : ℝ) {f : _root_.RatFunc ℝ} (hf : IsRLInfty f) : IsRLInfty (c • f) :=
  ⟨hf.1.smul c, fun _ ↦ denom_smul_evalℂ_ne_zero c (hf.2 _)⟩

/-- The real subalgebra $\mathcal{RL}_\infty \subseteq \mathbb{R}(X)$. -/
def isRLInftySubalgebra : Subalgebra ℝ (_root_.RatFunc ℝ) where
  carrier := {f : _root_.RatFunc ℝ | IsRLInfty f}; mul_mem' hf hg := hf.mul hg
  one_mem' := isRLInfty_one; add_mem' hf hg := hf.add hg; zero_mem' := isRLInfty_zero
  algebraMap_mem' c := _root_.RatFunc.algebraMap_eq_C (K := ℝ) ▸ isRLInfty_C c

@[simp, grind =] theorem mem_isRLInftySubalgebra_iff (f : _root_.RatFunc ℝ) :
    f ∈ isRLInftySubalgebra ↔ IsRLInfty f := Iff.rfl

theorem isRLInfty_sum {α : Type*} (s : Finset α) (f : α → _root_.RatFunc ℝ)
    (hf : ∀ a ∈ s, IsRLInfty (f a)) : IsRLInfty (∑ a ∈ s, f a) := isRLInftySubalgebra.sum_mem hf

theorem isRL2_zero : IsRL2 (0 : _root_.RatFunc ℝ) :=
  ⟨isStrictlyProper_zero, fun _ ↦ by simp⟩

theorem IsRL2.add {f g : _root_.RatFunc ℝ} (hf : IsRL2 f) (hg : IsRL2 g) : IsRL2 (f + g) :=
  ⟨hf.1.add hg.1, fun _ ↦ denom_add_evalℂ_ne_zero (hf.2 _) (hg.2 _)⟩

theorem IsRL2.neg {f : _root_.RatFunc ℝ} (hf : IsRL2 f) : IsRL2 (-f) := by
  have hsp := (isStrictlyProper_iff_isProper_and_evalAtInfty_eq_zero f).mp hf.1
  exact ⟨(isStrictlyProper_iff_isProper_and_evalAtInfty_eq_zero _).mpr
    ⟨hsp.1.neg, by simp [hsp.2]⟩, fun _ ↦ denom_neg_evalℂ_ne_zero (hf.2 _)⟩

theorem IsRL2.sub {f g : _root_.RatFunc ℝ} (hf : IsRL2 f) (hg : IsRL2 g) : IsRL2 (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem IsRL2.smul (c : ℝ) {f : _root_.RatFunc ℝ} (hf : IsRL2 f) : IsRL2 (c • f) := by
  have hsp := (isStrictlyProper_iff_isProper_and_evalAtInfty_eq_zero f).mp hf.1
  exact ⟨(isStrictlyProper_iff_isProper_and_evalAtInfty_eq_zero _).mpr
    ⟨hsp.1.smul c, by simp [hsp.2]⟩, fun _ ↦ denom_smul_evalℂ_ne_zero c (hf.2 _)⟩

theorem isRL2_sum {α : Type*} (s : Finset α) (f : α → _root_.RatFunc ℝ)
    (hf : ∀ a ∈ s, IsRL2 (f a)) : IsRL2 (∑ a ∈ s, f a) :=
  ⟨isStrictlyProper_sum s f fun a ha ↦ (hf a ha).1,
    fun ω ↦ denom_sum_evalℂ_ne_zero s f fun a ha ↦ (hf a ha).2 ω⟩

/-- Product of an $\mathcal{RL}_\infty$ function and an $\mathcal{RL}_2$ function lies in
$\mathcal{RL}_2$. -/
theorem IsRLInfty.mul_isRL2 {f g : _root_.RatFunc ℝ} (hf : IsRLInfty f) (hg : IsRL2 g) :
    IsRL2 (f * g) :=
  ⟨hf.1.mul_strictlyProper hg.1, fun _ ↦ denom_mul_evalℂ_ne_zero (hf.2 _) (hg.2 _)⟩

/-- Product of an $\mathcal{RL}_2$ function and an $\mathcal{RL}_\infty$ function lies in
$\mathcal{RL}_2$. -/
theorem IsRL2.mul_isRLInfty {f g : _root_.RatFunc ℝ} (hf : IsRL2 f) (hg : IsRLInfty g) :
    IsRL2 (f * g) := ⟨hf.1.mul_proper hg.1, fun _ ↦ denom_mul_evalℂ_ne_zero (hf.2 _) (hg.2 _)⟩

theorem IsRL2.mul {f g : _root_.RatFunc ℝ} (hf : IsRL2 f) (hg : IsRL2 g) : IsRL2 (f * g) :=
  hf.isRLInfty.mul_isRL2 hg

/-- Every proper real rational function `f` converges along `cobounded ℂ` to `evalAtInfty f`. -/
theorem IsProper.tendsto_evalℂ_cobounded {f : _root_.RatFunc ℝ} (hf : IsProper f) :
    Tendsto (evalℂ f) (cobounded ℂ) (𝓝 (evalAtInfty (K := ℝ) f : ℂ)) := by
  let g : _root_.RatFunc ℝ := f - _root_.RatFunc.C (evalAtInfty f)
  have hg_lim : Tendsto (evalℂ g) (cobounded ℂ) (𝓝 0) := by
    by_cases hg0 : g = 0
    · rw [hg0, show evalℂ (0 : _root_.RatFunc ℝ) = fun _ : ℂ ↦ (0 : ℂ) from funext evalℂ_zero]
      exact tendsto_const_nhds
    · have hlt := (isStrictlyProper_def g).mp hf.sub_C_evalAtInfty |>.resolve_left hg0
      have hnat : g.num.natDegree < g.denom.natDegree := by
        rw [_root_.RatFunc.intDegree] at hlt; omega
      have hgdeg : (g.num.map Complex.ofRealHom).degree <
          (g.denom.map Complex.ofRealHom).degree := by
        rw [Polynomial.degree_eq_natDegree ((Polynomial.map_ne_zero_iff
              Complex.ofRealHom.injective).mpr (_root_.RatFunc.num_ne_zero hg0)),
          Polynomial.degree_eq_natDegree ((Polynomial.map_ne_zero_iff
              Complex.ofRealHom.injective).mpr (_root_.RatFunc.denom_ne_zero g)),
          Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective,
          Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective]
        exact_mod_cast hnat
      rw [show evalℂ g = fun z ↦ (g.num.map Complex.ofRealHom).eval z /
          (g.denom.map Complex.ofRealHom).eval z from funext fun z ↦ evalℂ_def g z]
      exact (Polynomial.isLittleO_cobounded_of_degree_lt hgdeg).tendsto_div_nhds_zero
  have hq0 : f.denom.map Complex.ofRealHom ≠ 0 :=
    (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr (_root_.RatFunc.denom_ne_zero f)
  have hden_ev : ∀ᶠ z : ℂ in cobounded ℂ, (f.denom.map Complex.ofRealHom).eval z ≠ 0 :=
    isBounded_compl_iff.mp <| by
      simpa [Set.compl_ofPred] using ((f.denom.map Complex.ofRealHom).roots.toFinset.finite_toSet
        |>.subset fun z hz ↦ by
          simpa [Polynomial.mem_roots hq0, Polynomial.IsRoot.def] using hz).isBounded
  have heq_ev : evalℂ f =ᶠ[cobounded ℂ]
      fun z ↦ evalℂ g z + (evalAtInfty (K := ℝ) f : ℂ) :=
    hden_ev.mono fun z hz ↦ by
      have hC : ((_root_.RatFunc.C (evalAtInfty f)).denom.map Complex.ofRealHom).eval z ≠ 0 :=
        by simp
      have hsub := evalℂ_sub hz hC; simp only [evalℂ_C] at hsub
      change evalℂ g z = evalℂ f z - (evalAtInfty (K := ℝ) f : ℂ) at hsub
      linear_combination -hsub
  have hsum :=
    hg_lim.add (tendsto_const_nhds (x := (evalAtInfty (K := ℝ) f : ℂ)))
  rw [zero_add] at hsum; exact hsum.congr' heq_ev.symm

private theorem IsProper.exists_norm_evalℂ_le_cobounded {f : _root_.RatFunc ℝ}
    (hf : IsProper f) :
    ∃ R > 0, ∃ C ≥ 0, ∀ z : ℂ, R ≤ ‖z‖ → ‖evalℂ f z‖ ≤ C := by
  have hev :=
    (IsProper.tendsto_evalℂ_cobounded hf).norm.eventually (Iic_mem_nhds (lt_add_one _))
  obtain ⟨R₀, hR₀⟩ := (isBounded_compl_iff.mpr hev).subset_closedBall 0
  refine ⟨max R₀ 0 + 1, by positivity, ‖(evalAtInfty (K := ℝ) f : ℂ)‖ + 1,
    by positivity, fun z hz ↦ ?_⟩
  by_contra hnot
  have hmem : z ∈ Metric.closedBall (0 : ℂ) R₀ := hR₀ hnot
  rw [Metric.mem_closedBall, dist_zero_right] at hmem; linarith [le_max_left R₀ 0]

/-- Every `f : _root_.RatFunc ℝ` in $\mathcal{RL}_\infty$ is uniformly bounded on the imaginary
axis. -/
theorem IsRLInfty.exists_norm_evalℂ_imag_le {f : _root_.RatFunc ℝ} (hf : IsRLInfty f) :
    ∃ C ≥ 0, ∀ ω : ℝ, ‖evalℂ f (ω * Complex.I)‖ ≤ C := by
  obtain ⟨R, _, C₁, hC₁, hbig⟩ := IsProper.exists_norm_evalℂ_le_cobounded hf.isProper
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc.image (((continuousOn_evalℂ f).comp_continuous
    (Complex.continuous_ofReal.mul continuous_const) fun ω ↦ hf.2 ω).norm)).bddAbove
  refine ⟨max C₁ (max C₂ 0), le_trans hC₁ (le_max_left _ _), fun ω ↦ ?_⟩
  by_cases hω : |ω| ≤ R
  · exact (hC₂ ⟨ω, abs_le.mp hω, rfl⟩).trans ((le_max_left C₂ 0).trans (le_max_right C₁ _))
  · have hle : R ≤ ‖(ω : ℂ) * Complex.I‖ := by
      simpa [norm_mul, Complex.norm_real, Complex.norm_I, mul_one] using le_of_not_ge hω
    exact (hbig (ω * Complex.I) hle).trans (le_max_left C₁ _)

/-- Every `f : _root_.RatFunc ℝ` in $\mathcal{RH}_\infty$ is uniformly bounded on the closed right
half-plane `{z : ℂ | 0 ≤ z.re}`. -/
theorem IsRHInfty.exists_norm_evalℂ_le {f : _root_.RatFunc ℝ} (hf : IsRHInfty f) :
    ∃ C ≥ 0, ∀ z : ℂ, 0 ≤ z.re → ‖evalℂ f z‖ ≤ C := by
  obtain ⟨R, _, C₁, hC₁, hbig⟩ := IsProper.exists_norm_evalℂ_le_cobounded hf.isProper
  let S : Set ℂ := Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.re}
  obtain ⟨C₂, hC₂⟩ := (((isCompact_closedBall (0 : ℂ) R).inter_right
    (isClosed_le continuous_const Complex.continuous_re)).image_of_continuousOn
    (((continuousOn_evalℂ f).mono fun z (hz : z ∈ S) ↦ hf.2 z hz.2).norm)).bddAbove
  refine ⟨max C₁ (max C₂ 0), le_trans hC₁ (le_max_left _ _), fun z hz ↦ ?_⟩
  by_cases hball : ‖z‖ ≤ R
  · have hmem : z ∈ S := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hball, hz⟩
    exact (hC₂ ⟨z, hmem, rfl⟩).trans ((le_max_left C₂ 0).trans (le_max_right C₁ _))
  · exact (hbig z (le_of_not_ge hball)).trans (le_max_left C₁ _)

private theorem IsProper.inv_of_evalAtInfty_ne_zero {f : _root_.RatFunc ℝ}
    (hf : IsProper f) (hinf : evalAtInfty f ≠ 0) :
    IsProper (f⁻¹) := by
  have hnotsp : ¬ IsStrictlyProper f := fun hsp ↦
    hinf ((isStrictlyProper_iff_isProper_and_evalAtInfty_eq_zero f).mp hsp).2
  have hint0 : f.intDegree = 0 := by
    have hle : f.intDegree ≤ 0 := (isProper_def f).mp hf
    have hnotlt : ¬ f.intDegree < 0 := fun hlt ↦
      hnotsp ((isStrictlyProper_def f).mpr (Or.inr hlt))
    omega
  rw [isProper_def, _root_.RatFunc.intDegree_inv, hint0, neg_zero]

/-- If `f ∈ ℝℋ_∞`, `evalAtInfty f ≠ 0`, and `evalℂ f z ≠ 0` on `{z : ℂ | 0 ≤ z.re}`, then
`f⁻¹ ∈ ℝℋ_∞`. -/
theorem IsRHInfty.inv_of_evalℂ_ne_zero {f : _root_.RatFunc ℝ} (hf : IsRHInfty f)
    (hinf : evalAtInfty f ≠ 0)
    (hne : ∀ z : ℂ, 0 ≤ z.re → evalℂ f z ≠ 0) : IsRHInfty (f⁻¹) :=
  ⟨IsProper.inv_of_evalAtInfty_ne_zero hf.isProper hinf,
    fun z hz ↦ denom_inv_evalℂ_ne_zero (hne z hz)⟩

/-- If `f ∈ ℝℒ_∞`, `evalAtInfty f ≠ 0`, and `evalℂ f (ω * I) ≠ 0` for all `ω : ℝ`, then
`f⁻¹ ∈ ℝℒ_∞`. -/
theorem IsRLInfty.inv_of_evalℂ_ne_zero {f : _root_.RatFunc ℝ} (hf : IsRLInfty f)
    (hinf : evalAtInfty f ≠ 0)
    (hne : ∀ ω : ℝ, evalℂ f (ω * Complex.I) ≠ 0) : IsRLInfty (f⁻¹) :=
  ⟨IsProper.inv_of_evalAtInfty_ne_zero hf.isProper hinf,
    fun ω ↦ denom_inv_evalℂ_ne_zero (hne ω)⟩

end HardySpaces

end PaperLib.RatFunc

namespace PaperLib.Matrix

section MatrixEval

/-- Entrywise complex evaluation of a real rational transfer matrix
`M : _root_.Matrix m n (_root_.RatFunc ℝ)` at `z : ℂ`. -/
def evalℂ {m n : Type*} (M : _root_.Matrix m n (_root_.RatFunc ℝ)) (z : ℂ) :
    _root_.Matrix m n ℂ :=
  M.map (fun f ↦ RatFunc.evalℂ f z)

theorem evalℂ_def {m n : Type*} (M : _root_.Matrix m n (_root_.RatFunc ℝ)) (z : ℂ) :
    evalℂ M z = M.map (fun f ↦ RatFunc.evalℂ f z) := by rfl

@[simp, grind =] theorem evalℂ_apply {m n : Type*} (M : _root_.Matrix m n (_root_.RatFunc ℝ))
    (z : ℂ) (i : m) (j : n) : evalℂ M z i j = RatFunc.evalℂ (M i j) z := by rfl

@[simp, grind =] theorem evalℂ_zero {m n : Type*} (z : ℂ) :
    evalℂ (0 : _root_.Matrix m n (_root_.RatFunc ℝ)) z = 0 := by ext i j; simp

@[simp, grind =] theorem evalℂ_one {n : Type*} [DecidableEq n] (z : ℂ) :
    evalℂ (1 : _root_.Matrix n n (_root_.RatFunc ℝ)) z = 1 := by
  ext i j; by_cases h : i = j <;> simp [_root_.Matrix.one_apply, h]

@[simp, grind =] theorem evalℂ_neg {m n : Type*} (M : _root_.Matrix m n (_root_.RatFunc ℝ))
    (z : ℂ) : evalℂ (-M) z = -(evalℂ M z) := by ext i j; simp

@[simp, grind =] theorem evalℂ_smul {m n : Type*} (r : ℝ)
    (M : _root_.Matrix m n (_root_.RatFunc ℝ)) (z : ℂ) :
    evalℂ (r • M) z = r • evalℂ M z := by ext i j; simp [Complex.real_smul]

theorem evalℂ_add {m n : Type*} {A B : _root_.Matrix m n (_root_.RatFunc ℝ)} {z : ℂ}
    (hA : ∀ i j, ((A i j).denom.map Complex.ofRealHom).eval z ≠ 0)
    (hB : ∀ i j, ((B i j).denom.map Complex.ofRealHom).eval z ≠ 0) :
    evalℂ (A + B) z = evalℂ A z + evalℂ B z := by
  ext i j; simp [RatFunc.evalℂ_add (hA i j) (hB i j)]

theorem evalℂ_sub {m n : Type*} {A B : _root_.Matrix m n (_root_.RatFunc ℝ)} {z : ℂ}
    (hA : ∀ i j, ((A i j).denom.map Complex.ofRealHom).eval z ≠ 0)
    (hB : ∀ i j, ((B i j).denom.map Complex.ofRealHom).eval z ≠ 0) :
    evalℂ (A - B) z = evalℂ A z - evalℂ B z := by
  ext i j; simp [RatFunc.evalℂ_sub (hA i j) (hB i j)]

theorem evalℂ_mul {m k n : Type*} [Fintype k] {A : _root_.Matrix m k (_root_.RatFunc ℝ)}
    {B : _root_.Matrix k n (_root_.RatFunc ℝ)} {z : ℂ}
    (hA : ∀ i l, ((A i l).denom.map Complex.ofRealHom).eval z ≠ 0)
    (hB : ∀ l j, ((B l j).denom.map Complex.ofRealHom).eval z ≠ 0) :
    evalℂ (A * B) z = evalℂ A z * evalℂ B z := by
  ext i j; simp only [evalℂ_apply, _root_.Matrix.mul_apply]
  rw [RatFunc.evalℂ_sum Finset.univ _ fun l _ ↦
    RatFunc.denom_mul_evalℂ_ne_zero (hA i l) (hB l j)]
  exact Finset.sum_congr rfl fun l _ ↦ RatFunc.evalℂ_mul (hA i l) (hB l j)

private def regularAtSubring (z : ℂ) : Subring (_root_.RatFunc ℝ) where
  carrier := {f : _root_.RatFunc ℝ | (f.denom.map Complex.ofRealHom).eval z ≠ 0}
  mul_mem' hf hg := RatFunc.denom_mul_evalℂ_ne_zero hf hg; one_mem' := by simp
  add_mem' hf hg := RatFunc.denom_add_evalℂ_ne_zero hf hg; zero_mem' := by simp
  neg_mem' hf := RatFunc.denom_neg_evalℂ_ne_zero hf

private def evalAtRingHom (z : ℂ) : regularAtSubring z →+* ℂ where
  toFun f := RatFunc.evalℂ (f : _root_.RatFunc ℝ) z; map_one' := RatFunc.evalℂ_one z
  map_mul' f g := RatFunc.evalℂ_mul f.2 g.2; map_zero' := RatFunc.evalℂ_zero z
  map_add' f g := RatFunc.evalℂ_add f.2 g.2

theorem evalℂ_det {n : Type*} [Fintype n] [DecidableEq n]
    {M : _root_.Matrix n n (_root_.RatFunc ℝ)} {z : ℂ}
    (hM : ∀ i j, ((M i j).denom.map Complex.ofRealHom).eval z ≠ 0) :
    RatFunc.evalℂ M.det z = (evalℂ M z).det := by
  let M' : _root_.Matrix n n (regularAtSubring z) := _root_.Matrix.of fun i j ↦ ⟨M i j, hM i j⟩
  have hsub : M = (regularAtSubring z).subtype.mapMatrix M' := by ext i j; rfl
  have hev : evalℂ M z = (evalAtRingHom z).mapMatrix M' := by ext i j; rfl
  have h1 : M.det = (regularAtSubring z).subtype M'.det := by
    conv_lhs => rw [hsub, ← RingHom.map_det]
  have h2 : (evalℂ M z).det = evalAtRingHom z M'.det := by
    conv_lhs => rw [hev, ← RingHom.map_det]
  rw [h1, h2]; rfl

private theorem adjugate_denom_evalℂ_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : _root_.Matrix n n (_root_.RatFunc ℝ)} {z : ℂ}
    (hM : ∀ i j, ((M i j).denom.map Complex.ofRealHom).eval z ≠ 0) (i j : n) :
    ((M.adjugate i j).denom.map Complex.ofRealHom).eval z ≠ 0 := by
  let M' : _root_.Matrix n n (regularAtSubring z) := _root_.Matrix.of fun a b ↦ ⟨M a b, hM a b⟩
  have hsub : M = (regularAtSubring z).subtype.mapMatrix M' := by ext a b; rfl
  have hadj : M.adjugate = (regularAtSubring z).subtype.mapMatrix M'.adjugate := by
    conv_lhs => rw [hsub, ← RingHom.map_adjugate]
  rw [hadj]; exact (M'.adjugate i j).2

/-- Entrywise denominator preservation and inversion compatibility for `M⁻¹` at `z : ℂ` when
`evalℂ M z` is a unit. -/
theorem evalℂ_inv {n : Type*} [Fintype n] [DecidableEq n]
    {M : _root_.Matrix n n (_root_.RatFunc ℝ)} {z : ℂ}
    (hM : ∀ i j, ((M i j).denom.map Complex.ofRealHom).eval z ≠ 0)
    (hu : IsUnit (evalℂ M z)) :
    (∀ i j, (((M⁻¹) i j).denom.map Complex.ofRealHom).eval z ≠ 0) ∧
      evalℂ (M⁻¹) z = (evalℂ M z)⁻¹ := by
  have hdet_ne : RatFunc.evalℂ M.det z ≠ 0 := by
    rw [evalℂ_det hM]; exact ((_root_.Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  have hdet_ne0 : M.det ≠ 0 := fun h ↦ by simp [h] at hdet_ne
  have hinv_eq : M⁻¹ = M.det⁻¹ • M.adjugate := by rw [_root_.Matrix.inv_def, Ring.inverse_eq_inv']
  have hinv_den : ∀ i j, (((M⁻¹) i j).denom.map Complex.ofRealHom).eval z ≠ 0 := fun i j ↦ by
    rw [hinv_eq, _root_.Matrix.smul_apply, smul_eq_mul]
    exact RatFunc.denom_mul_evalℂ_ne_zero (RatFunc.denom_inv_evalℂ_ne_zero hdet_ne)
      (adjugate_denom_evalℂ_ne_zero hM i j)
  refine ⟨hinv_den, ?_⟩
  have hmul : M⁻¹ * M = 1 := _root_.Matrix.nonsing_inv_mul M
    ((_root_.Matrix.isUnit_iff_isUnit_det M).mp
      ((_root_.Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet_ne0)))
  have hev_mul := congrArg (fun N ↦ evalℂ N z) hmul
  rw [evalℂ_mul hinv_den hM, evalℂ_one] at hev_mul
  calc evalℂ (M⁻¹) z = evalℂ (M⁻¹) z * 1 := (_root_.Matrix.mul_one _).symm
    _ = evalℂ (M⁻¹) z * (evalℂ M z * (evalℂ M z)⁻¹) := by
        rw [_root_.Matrix.mul_nonsing_inv (evalℂ M z)
          ((_root_.Matrix.isUnit_iff_isUnit_det _).mp hu)]
    _ = (evalℂ (M⁻¹) z * evalℂ M z) * (evalℂ M z)⁻¹ := (_root_.Matrix.mul_assoc _ _ _).symm
    _ = (evalℂ M z)⁻¹ := by rw [hev_mul, _root_.Matrix.one_mul]

end MatrixEval

section HInftyNormℂ

open scoped _root_.Matrix _root_.Matrix.Norms.L2Operator

/-- Entrywise bound to Euclidean `ℓ²` operator norm bound for finite complex matrices. -/
theorem l2_opNorm_le_of_entry_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : _root_.Matrix m n ℂ} {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i j, ‖A i j‖ ≤ C) :
    ‖A‖ ≤ Real.sqrt (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * C := by
  rw [_root_.Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  change ‖(EuclideanSpace.equiv m ℂ).symm (A *ᵥ x.ofLp)‖ ≤ _; rw [PiLp.norm_eq_of_L2]
  have hrow : ∀ i : m, ‖(A *ᵥ x.ofLp) i‖ ≤ (Fintype.card n : ℝ) * C * ‖x‖ := fun i ↦ by
    rw [_root_.Matrix.mulVec, dotProduct]
    calc ‖∑ j : n, A i j * x.ofLp j‖ ≤ ∑ j : n, ‖A i j * x.ofLp j‖ := norm_sum_le _ _
      _ = ∑ j : n, ‖A i j‖ * ‖x.ofLp j‖ := by simp
      _ ≤ ∑ _j : n, C * ‖x‖ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul (hA i j) (PiLp.norm_apply_le x j) (norm_nonneg _) hC
      _ = (Fintype.card n : ℝ) * C * ‖x‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc Real.sqrt (∑ i : m, ‖((EuclideanSpace.equiv m ℂ).symm (A *ᵥ x.ofLp)).ofLp i‖ ^ 2)
      ≤ Real.sqrt (∑ _i : m, ((Fintype.card n : ℝ) * C * ‖x‖) ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
        have hi : ‖((EuclideanSpace.equiv m ℂ).symm (A *ᵥ x.ofLp)).ofLp i‖ ≤
            (Fintype.card n : ℝ) * C * ‖x‖ := hrow i
        have hnn : 0 ≤ ‖((EuclideanSpace.equiv m ℂ).symm (A *ᵥ x.ofLp)).ofLp i‖ := norm_nonneg _
        exact sq_le_sq' (by linarith) hi
    _ = Real.sqrt ((Fintype.card m : ℝ) * ((Fintype.card n : ℝ) * C * ‖x‖) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = Real.sqrt (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * C * ‖x‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]; ring

/-- Frequency-domain $\mathcal{H}_\infty$ (or $\mathcal{L}_\infty$) spectral norm of a rational
transfer matrix `M : _root_.Matrix m n (_root_.RatFunc ℝ)`. -/
def hInftyNormℂ {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : _root_.Matrix m n (_root_.RatFunc ℝ)) : ℝ :=
  RobustControl.hInftyNorm (fun ω : ℝ ↦ evalℂ M (ω * Complex.I))

theorem hInftyNormℂ_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : _root_.Matrix m n (_root_.RatFunc ℝ)) :
    hInftyNormℂ M = RobustControl.hInftyNorm (fun ω : ℝ ↦ evalℂ M (ω * Complex.I)) := by rfl

theorem hInftyNormℂ_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : _root_.Matrix m n (_root_.RatFunc ℝ)) : 0 ≤ hInftyNormℂ M :=
  RobustControl.hInftyNorm_nonneg _

private theorem l2_opNorm_le_of_entry_family {m n ι : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {F : ι → _root_.Matrix m n ℂ} {P : ι → Prop}
    (hbd : ∀ i j, ∃ C ≥ 0, ∀ t, P t → ‖(F t) i j‖ ≤ C) :
    ∃ C ≥ 0, ∀ t, P t → ‖F t‖ ≤ C := by
  choose C_entry hC_nonneg hC_bd using hbd
  let C : ℝ := ∑ i : m, ∑ j : n, C_entry i j
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC_nonneg i j
  refine ⟨Real.sqrt (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * C, by positivity, fun t ht ↦ ?_⟩
  exact l2_opNorm_le_of_entry_le hC fun i j ↦ (hC_bd i j t ht).trans
    ((Finset.single_le_sum (fun j' _ ↦ hC_nonneg i j') (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hC_nonneg i' j')
        (Finset.mem_univ i)))

/-- Boundedness of `ω ↦ ‖evalℂ M (ω * I)‖₂` when every entry of `M` belongs to
$\mathcal{RL}_\infty$. -/
theorem bddAbove_norm_evalℂ_imag_of_isRLInfty {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M : _root_.Matrix m n (_root_.RatFunc ℝ)}
    (hM : ∀ i j, RatFunc.IsRLInfty (M i j)) :
    BddAbove (Set.range fun ω : ℝ ↦ ‖evalℂ M (ω * Complex.I)‖) := by
  obtain ⟨C, _, hbd⟩ := l2_opNorm_le_of_entry_family
    (F := fun ω : ℝ ↦ evalℂ M (ω * Complex.I)) (P := fun _ ↦ True)
    fun i j ↦ let ⟨c, hc, h⟩ := (hM i j).exists_norm_evalℂ_imag_le; ⟨c, hc, fun ω _ ↦ h ω⟩
  exact ⟨C, by rintro _ ⟨ω, rfl⟩; exact hbd ω trivial⟩

/-- Pointwise imaginary-axis spectral norm bound `‖evalℂ M (ω * I)‖₂ ≤ hInftyNormℂ M`. -/
theorem norm_evalℂ_imag_le_hInftyNormℂ {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M : _root_.Matrix m n (_root_.RatFunc ℝ)} (hM : ∀ i j, RatFunc.IsRLInfty (M i j)) (ω : ℝ) :
    ‖evalℂ M (ω * Complex.I)‖ ≤ hInftyNormℂ M :=
  RobustControl.norm_le_hInftyNorm (bddAbove_norm_evalℂ_imag_of_isRLInfty hM) ω

/-- Characterization of `hInftyNormℂ M ≤ γ` for `γ ≥ 0` on $\mathcal{RL}_\infty$ matrices. -/
theorem hInftyNormℂ_le_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M : _root_.Matrix m n (_root_.RatFunc ℝ)} (hM : ∀ i j, RatFunc.IsRLInfty (M i j)) {γ : ℝ}
    (hγ : 0 ≤ γ) :
    hInftyNormℂ M ≤ γ ↔ ∀ ω : ℝ, ‖evalℂ M (ω * Complex.I)‖ ≤ γ :=
  RobustControl.hInftyNorm_le_iff (bddAbove_norm_evalℂ_imag_of_isRLInfty hM) hγ

/-- Uniform boundedness of `‖evalℂ M z‖₂` on `{z : ℂ | 0 ≤ z.re}` for matrices with entries in
$\mathcal{RH}_\infty$. -/
theorem exists_l2_opNorm_evalℂ_le_of_isRHInfty {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M : _root_.Matrix m n (_root_.RatFunc ℝ)}
    (hM : ∀ i j, RatFunc.IsRHInfty (M i j)) :
    ∃ C ≥ 0, ∀ z : ℂ, 0 ≤ z.re → ‖evalℂ M z‖ ≤ C :=
  l2_opNorm_le_of_entry_family (F := evalℂ M) (P := fun z : ℂ ↦ 0 ≤ z.re)
    fun i j ↦ (hM i j).exists_norm_evalℂ_le

end HInftyNormℂ

section SmallGain

open scoped _root_.Matrix.Norms.L2Operator

/-- Neumann-series invertibility and norm bound for `1 + A` on `_root_.Matrix n n ℂ` under the
Euclidean operator norm when `‖A‖ ≤ α < 1`. -/
theorem isUnit_one_add_of_l2_opNorm_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : _root_.Matrix n n ℂ} {α : ℝ} (hα : α < 1) (hA : ‖A‖ ≤ α) :
    IsUnit (1 + A) ∧ ‖(1 + A)⁻¹‖ ≤ (1 - α)⁻¹ := by
  let T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
    _root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A
  have hT_norm : ‖T‖ = ‖A‖ := _root_.Matrix.l2_opNorm_toEuclideanCLM A
  have hT_lt : ‖-T‖ < 1 := by simpa [norm_neg, hT_norm] using lt_of_le_of_lt hA hα
  let u := Units.oneSub (-T) hT_lt
  have hu_eq : (u : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) = 1 + T := by
    simp [u, Units.val_oneSub, sub_neg_eq_add]
  let B : _root_.Matrix n n ℂ := (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm ↑(u⁻¹)
  have hB_eq : _root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B = ↑(u⁻¹) :=
    (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).apply_symm_apply ↑(u⁻¹)
  have hBA : B * (1 + A) = 1 := (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).injective <| by
    rw [map_mul, map_add, map_one]
    change _root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B * (1 + T) = 1
    rw [hB_eq, ← hu_eq]; exact Units.inv_mul u
  have hAB : (1 + A) * B = 1 := (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).injective <| by
    rw [map_mul, map_add, map_one]
    change (1 + T) * _root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B = 1
    rw [hB_eq, ← hu_eq]; exact Units.mul_inv u
  have hunit : IsUnit (1 + A) := ⟨⟨1 + A, B, hAB, hBA⟩, rfl⟩
  have hinv_eq : (1 + A)⁻¹ = B := by
    have hmul :=
      _root_.Matrix.nonsing_inv_mul (1 + A) ((_root_.Matrix.isUnit_iff_isUnit_det _).mp hunit)
    calc (1 + A)⁻¹ = (1 + A)⁻¹ * ((1 + A) * B) := by rw [hAB, _root_.Matrix.mul_one]
      _ = B := by rw [← _root_.Matrix.mul_assoc, hmul, _root_.Matrix.one_mul]
  have huinv_norm : ‖(u⁻¹ : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)ˣ).val‖ ≤ (1 - α)⁻¹ := by
    change ‖∑' k : ℕ, (-T) ^ k‖ ≤ (1 - α)⁻¹
    have hgeom := tsum_geometric_le_of_norm_lt_one (-T) hT_lt
    have h1 : ‖(1 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    have hmono : (1 - ‖-T‖)⁻¹ ≤ (1 - α)⁻¹ :=
      inv_anti₀ (sub_pos.mpr hα) (by linarith [norm_neg T, hT_norm, hA])
    linarith
  refine ⟨hunit, ?_⟩
  rw [hinv_eq, ← _root_.Matrix.l2_opNorm_toEuclideanCLM B, hB_eq]
  exact huinv_norm

private theorem l2_opNorm_evalAtInfty_le_of_tendsto {n : Type*} [Fintype n] [DecidableEq n]
    {M : _root_.Matrix n n (_root_.RatFunc ℝ)} (hprop : ∀ i j, RatFunc.IsProper (M i j)) {α : ℝ}
    {γ : ℝ → ℂ} (hγ : Tendsto γ atTop (cobounded ℂ))
    (hbound : ∀ᶠ t : ℝ in atTop, ‖evalℂ M (γ t)‖ ≤ α) :
    ‖(_root_.Matrix.of fun i j ↦ RatFunc.evalAtInfty (M i j)).map Complex.ofRealHom‖ ≤ α := by
  let M₀ : _root_.Matrix n n ℂ :=
    (_root_.Matrix.of fun i j ↦ RatFunc.evalAtInfty (M i j)).map Complex.ofRealHom
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlim : ∀ i j : n,
      Tendsto (fun t : ℝ ↦ ‖(evalℂ M (γ t) - M₀) i j‖) atTop (𝓝 0) := fun i j ↦ by
    have he := ((RatFunc.IsProper.tendsto_evalℂ_cobounded (hprop i j)).comp hγ).sub_const
      (RatFunc.evalAtInfty (K := ℝ) (M i j) : ℂ)
    simpa [M₀, sub_self] using he.norm
  let δ : ℝ := ε / (Real.sqrt (Fintype.card n : ℝ) * (Fintype.card n : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hev : ∀ᶠ t : ℝ in atTop, ∀ i j : n, ‖(evalℂ M (γ t) - M₀) i j‖ ≤ δ :=
    ((Filter.eventually_all_finset Finset.univ).mpr fun i _ ↦
      (Filter.eventually_all_finset Finset.univ).mpr fun j _ ↦
        (hlim i j).eventually (Iic_mem_nhds hδ)).mono fun t ht i j ↦
      ht i (Finset.mem_univ i) j (Finset.mem_univ j)
  obtain ⟨t, ht_bd, ht_ent⟩ := (hbound.and hev).exists
  have hdiff : ‖evalℂ M (γ t) - M₀‖ ≤ ε := (l2_opNorm_le_of_entry_le hδ.le ht_ent).trans <| by
    rw [show Real.sqrt (Fintype.card n : ℝ) * (Fintype.card n : ℝ) * δ =
        ε * (Real.sqrt (Fintype.card n : ℝ) * (Fintype.card n : ℝ) /
          (Real.sqrt (Fintype.card n : ℝ) * (Fintype.card n : ℝ) + 1)) by dsimp [δ]; ring]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).mpr (by linarith))
  calc ‖M₀‖ = ‖evalℂ M (γ t) - (evalℂ M (γ t) - M₀)‖ := by simp
    _ ≤ ‖evalℂ M (γ t)‖ + ‖evalℂ M (γ t) - M₀‖ := norm_sub_le _ _
    _ ≤ α + ε := add_le_add ht_bd hdiff

private theorem isProper_inv_one_add_of_l2_opNorm_evalAtInfty_lt_one {n : Type*} [Fintype n]
    [DecidableEq n] {M : _root_.Matrix n n (_root_.RatFunc ℝ)}
    (hprop : ∀ i j, RatFunc.IsProper (M i j))
    (hlt :
      ‖(_root_.Matrix.of fun i j ↦ RatFunc.evalAtInfty (M i j)).map Complex.ofRealHom‖ < 1) :
    ∀ i j, RatFunc.IsProper (((1 + M)⁻¹) i j) := by
  let M₀ : _root_.Matrix n n ℝ := _root_.Matrix.of fun i j ↦ RatFunc.evalAtInfty (M i j)
  have hdetℂ : (1 + M₀.map Complex.ofRealHom).det ≠ 0 :=
    ((_root_.Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_add_of_l2_opNorm_le hlt le_rfl).1).ne_zero
  have hdetℝ : (1 + M₀).det ≠ 0 := fun h0 ↦ hdetℂ <| by
    have hmap : 1 + M₀.map Complex.ofRealHom = Complex.ofRealHom.mapMatrix (1 + M₀) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hmap, ← RingHom.map_det, h0, map_zero]
  let S := (RatFunc.properSubalgebra ℝ).toSubring
  let P : _root_.Matrix n n S := _root_.Matrix.of fun i j ↦ ⟨(1 + M) i j, by
    rw [Subalgebra.mem_toSubring, RatFunc.mem_properSubalgebra_iff]
    by_cases h : i = j
    · subst h; simpa using RatFunc.isProper_one.add (hprop i i)
    · simpa [_root_.Matrix.one_apply_ne h] using hprop i j⟩
  have hP_sub : 1 + M = S.subtype.mapMatrix P := by ext i j; rfl
  let evInfHom : S →+* ℝ :=
    { toFun := fun f ↦ RatFunc.evalAtInfty (f : _root_.RatFunc ℝ)
      map_one' := RatFunc.evalAtInfty_one
      map_mul' := fun f g ↦ RatFunc.evalAtInfty_mul
        ((RatFunc.mem_properSubalgebra_iff _).mp (Subalgebra.mem_toSubring.mp f.2))
        ((RatFunc.mem_properSubalgebra_iff _).mp (Subalgebra.mem_toSubring.mp g.2))
      map_zero' := RatFunc.evalAtInfty_zero
      map_add' := fun f g ↦ RatFunc.evalAtInfty_add _ _ }
  have hP_ev : evInfHom.mapMatrix P = 1 + M₀ := by
    ext i j; by_cases h : i = j <;> simp [P, evInfHom, M₀, _root_.Matrix.one_apply, h]
  have h1 : (1 + M).det = S.subtype P.det := by conv_lhs => rw [hP_sub, ← RingHom.map_det]
  have hdet_prop : RatFunc.IsProper (1 + M).det := by
    rw [h1]
    exact (RatFunc.mem_properSubalgebra_iff _).mp (Subalgebra.mem_toSubring.mp P.det.2)
  have hdet_ev : RatFunc.evalAtInfty (1 + M).det = (1 + M₀).det := by
    rw [h1]; change evInfHom P.det = (1 + M₀).det; rw [RingHom.map_det, hP_ev]
  have hdet_inv_prop : RatFunc.IsProper ((1 + M).det⁻¹) :=
    RatFunc.IsProper.inv_of_evalAtInfty_ne_zero hdet_prop (hdet_ev ▸ hdetℝ)
  have hadj_prop : ∀ i j, RatFunc.IsProper ((1 + M).adjugate i j) := fun i j ↦ by
    have hadj : (1 + M).adjugate = S.subtype.mapMatrix P.adjugate := by
      conv_lhs => rw [hP_sub, ← RingHom.map_adjugate]
    rw [hadj]
    exact (RatFunc.mem_properSubalgebra_iff _).mp
      (Subalgebra.mem_toSubring.mp (P.adjugate i j).2)
  have hinv_eq : (1 + M)⁻¹ = (1 + M).det⁻¹ • (1 + M).adjugate := by
    rw [_root_.Matrix.inv_def, Ring.inverse_eq_inv']
  intro i j; rw [hinv_eq, _root_.Matrix.smul_apply, smul_eq_mul]
  exact hdet_inv_prop.mul (hadj_prop i j)

private theorem smallGain_inv_core {n : Type*} [Fintype n] [DecidableEq n]
    {M : _root_.Matrix n n (_root_.RatFunc ℝ)} {P : ℂ → Prop} {α : ℝ}
    (hprop : ∀ i j, RatFunc.IsProper (M i j))
    (hden : ∀ z, P z → ∀ i j, ((M i j).denom.map Complex.ofRealHom).eval z ≠ 0) (hα : α < 1)
    (hnorm : ∀ z, P z → ‖evalℂ M z‖ ≤ α) {γ : ℝ → ℂ} (hγ : Tendsto γ atTop (cobounded ℂ))
    (hγP : ∀ᶠ t in atTop, P (γ t)) :
    (∀ i j, RatFunc.IsProper (((1 + M)⁻¹) i j)) ∧
      (∀ z, P z → IsUnit (1 + evalℂ M z) ∧
        (∀ i j, ((((1 + M)⁻¹) i j).denom.map Complex.ofRealHom).eval z ≠ 0) ∧
        ‖evalℂ ((1 + M)⁻¹) z‖ ≤ (1 - α)⁻¹) := by
  have hM₀ :
      ‖(_root_.Matrix.of fun i j ↦ RatFunc.evalAtInfty (M i j)).map Complex.ofRealHom‖ ≤ α :=
    l2_opNorm_evalAtInfty_le_of_tendsto hprop hγ (hγP.mono fun _ ht ↦ hnorm _ ht)
  refine ⟨isProper_inv_one_add_of_l2_opNorm_evalAtInfty_lt_one hprop (lt_of_le_of_lt hM₀ hα),
    fun z hz ↦ ?_⟩
  have hden1 : ∀ i j,
      (((1 : _root_.Matrix n n (_root_.RatFunc ℝ)) i j).denom.map Complex.ofRealHom).eval z ≠ 0 :=
    fun i j ↦ by by_cases h : i = j <;> simp [_root_.Matrix.one_apply, h]
  have hden_1M : ∀ i j, (((1 + M) i j).denom.map Complex.ofRealHom).eval z ≠ 0 := fun i j ↦ by
    simpa only [_root_.Matrix.add_apply] using
      RatFunc.denom_add_evalℂ_ne_zero (hden1 i j) (hden z hz i j)
  have hev_1M : evalℂ (1 + M) z = 1 + evalℂ M z := by
    rw [evalℂ_add hden1 (hden z hz), evalℂ_one]
  obtain ⟨hunit, hnorm_inv⟩ := isUnit_one_add_of_l2_opNorm_le hα (hnorm z hz)
  obtain ⟨hden_inv, hev_inv⟩ := evalℂ_inv hden_1M (hev_1M ▸ hunit)
  refine ⟨hunit, hden_inv, ?_⟩; rwa [hev_inv, hev_1M]

/-- **Small-gain closure in $\mathcal{RH}_\infty$**: if every entry of
`M : _root_.Matrix n n (_root_.RatFunc ℝ)` lies in $\mathcal{RH}_\infty$ and `‖evalℂ M z‖₂ ≤ α < 1`
on `{z : ℂ | 0 ≤ z.re}`, then `(1 + M)⁻¹` has all entries in $\mathcal{RH}_\infty$,
`1 + evalℂ M z` is invertible with `‖evalℂ ((1 + M)⁻¹) z‖₂ ≤ (1 - α)⁻¹` on `{z : ℂ | 0 ≤ z.re}`,
and `hInftyNormℂ ((1 + M)⁻¹) ≤ (1 - α)⁻¹`. -/
theorem isRHInfty_inv_one_add_of_norm_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : _root_.Matrix n n (_root_.RatFunc ℝ)} (hM : ∀ i j, RatFunc.IsRHInfty (M i j)) {α : ℝ}
    (hα : α < 1) (hnorm : ∀ z : ℂ, 0 ≤ z.re → ‖evalℂ M z‖ ≤ α) :
    (∀ i j, RatFunc.IsRHInfty (((1 + M)⁻¹) i j)) ∧
      (∀ z : ℂ, 0 ≤ z.re → IsUnit (1 + evalℂ M z) ∧ ‖evalℂ ((1 + M)⁻¹) z‖ ≤ (1 - α)⁻¹) ∧
      hInftyNormℂ ((1 + M)⁻¹) ≤ (1 - α)⁻¹ := by
  have hγ : Tendsto (fun t : ℝ ↦ (t : ℂ)) atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_id.congr' <|
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by simp [abs_of_nonneg ht]
  obtain ⟨hprop, hpt⟩ := smallGain_inv_core (P := fun z : ℂ ↦ 0 ≤ z.re)
    (fun i j ↦ (hM i j).isProper) (fun z hz i j ↦ (hM i j).2 z hz) hα hnorm hγ
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by simpa using ht)
  have hRH : ∀ i j, RatFunc.IsRHInfty (((1 + M)⁻¹) i j) := fun i j ↦
    ⟨hprop i j, fun z hz ↦ (hpt z hz).2.1 i j⟩
  exact ⟨hRH, fun z hz ↦ ⟨(hpt z hz).1, (hpt z hz).2.2⟩,
    (hInftyNormℂ_le_iff (fun i j ↦ (hRH i j).isRLInfty) (inv_pos.mpr (sub_pos.mpr hα)).le).mpr
      fun ω ↦ (hpt (ω * Complex.I) (by simp)).2.2⟩

/-- **Small-gain closure in $\mathcal{RL}_\infty$**: if every entry of
`M : _root_.Matrix n n (_root_.RatFunc ℝ)` lies in $\mathcal{RL}_\infty$ and
`‖evalℂ M (ω * I)‖₂ ≤ α < 1` for all `ω : ℝ`, then `(1 + M)⁻¹` has all entries in
$\mathcal{RL}_\infty$, `1 + evalℂ M (ω * I)` is invertible with
`‖evalℂ ((1 + M)⁻¹) (ω * I)‖₂ ≤ (1 - α)⁻¹`, and `hInftyNormℂ ((1 + M)⁻¹) ≤ (1 - α)⁻¹`. -/
theorem isRLInfty_inv_one_add_of_norm_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : _root_.Matrix n n (_root_.RatFunc ℝ)} (hM : ∀ i j, RatFunc.IsRLInfty (M i j)) {α : ℝ}
    (hα : α < 1) (hnorm : ∀ ω : ℝ, ‖evalℂ M (ω * Complex.I)‖ ≤ α) :
    (∀ i j, RatFunc.IsRLInfty (((1 + M)⁻¹) i j)) ∧
      (∀ ω : ℝ, IsUnit (1 + evalℂ M (ω * Complex.I)) ∧
        ‖evalℂ ((1 + M)⁻¹) (ω * Complex.I)‖ ≤ (1 - α)⁻¹) ∧
      hInftyNormℂ ((1 + M)⁻¹) ≤ (1 - α)⁻¹ := by
  have hγ : Tendsto (fun ω : ℝ ↦ (ω : ℂ) * Complex.I) atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_id.congr' <|
      (eventually_ge_atTop (0 : ℝ)).mono fun ω hω ↦ by simp [abs_of_nonneg hω]
  obtain ⟨hprop, hpt⟩ := smallGain_inv_core (P := fun z : ℂ ↦ ∃ ω : ℝ, z = ω * Complex.I)
    (fun i j ↦ (hM i j).isProper) (fun z ⟨ω, hω⟩ i j ↦ hω ▸ (hM i j).2 ω) hα
    (fun z ⟨ω, hω⟩ ↦ hω ▸ hnorm ω) hγ (Filter.Eventually.of_forall fun ω ↦ ⟨ω, rfl⟩)
  have hRL : ∀ i j, RatFunc.IsRLInfty (((1 + M)⁻¹) i j) := fun i j ↦
    ⟨hprop i j, fun ω ↦ (hpt (ω * Complex.I) ⟨ω, rfl⟩).2.1 i j⟩
  exact ⟨hRL, fun ω ↦ ⟨(hpt (ω * Complex.I) ⟨ω, rfl⟩).1, (hpt (ω * Complex.I) ⟨ω, rfl⟩).2.2⟩,
    (hInftyNormℂ_le_iff hRL (inv_pos.mpr (sub_pos.mpr hα)).le).mpr
      fun ω ↦ (hpt (ω * Complex.I) ⟨ω, rfl⟩).2.2⟩

/-- Norm-formulation small-gain closure in $\mathcal{RL}_\infty$ when `hInftyNormℂ M < 1`. -/
theorem isRLInfty_inv_one_add_of_hInftyNormℂ_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {M : _root_.Matrix n n (_root_.RatFunc ℝ)} (hM : ∀ i j, RatFunc.IsRLInfty (M i j))
    (hlt : hInftyNormℂ M < 1) :
    (∀ i j, RatFunc.IsRLInfty (((1 + M)⁻¹) i j)) ∧
      hInftyNormℂ ((1 + M)⁻¹) ≤ (1 - hInftyNormℂ M)⁻¹ :=
  let h := isRLInfty_inv_one_add_of_norm_le hM hlt (fun ω ↦ norm_evalℂ_imag_le_hInftyNormℂ hM ω)
  ⟨h.1, h.2.2⟩

end SmallGain

end PaperLib.Matrix

namespace PaperLib.RatFunc

section Witnesses

private theorem poly_X_add_one_ne_zero : (Polynomial.X + 1 : Polynomial ℝ) ≠ 0 := fun h ↦ by
  have := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) h; norm_num at this

private theorem poly_X_sub_one_ne_zero : (Polynomial.X - 1 : Polynomial ℝ) ≠ 0 := fun h ↦ by
  have := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) h; norm_num at this

private theorem poly_X_sq_add_one_ne_zero : (Polynomial.X ^ 2 + 1 : Polynomial ℝ) ≠ 0 := fun h ↦ by
  have := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) h; norm_num at this

private theorem eval_X_add_one_ne_zero_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) :
    ((Polynomial.X + 1 : Polynomial ℝ).map Complex.ofRealHom).eval z ≠ 0 := by
  intro h0; simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at h0
  linarith [show z.re + 1 = 0 by simpa using congrArg Complex.re h0]

private theorem intDegree_div_poly {p q : Polynomial ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    (algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) p /
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) q).intDegree =
        (p.natDegree : ℤ) - q.natDegree := by
  rw [_root_.RatFunc.intDegree_div (_root_.RatFunc.algebraMap_ne_zero hp)
      (_root_.RatFunc.algebraMap_ne_zero hq),
    _root_.RatFunc.intDegree_polynomial, _root_.RatFunc.intDegree_polynomial]

private theorem intDegree_X_add_one_inv :
    ((_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹).intDegree = -1 := by
  have heq : (_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹ =
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) 1 /
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) (Polynomial.X + 1) := by simp [one_div]
  rw [heq, intDegree_div_poly one_ne_zero poly_X_add_one_ne_zero, Polynomial.natDegree_one,
    ← Polynomial.C_1, Polynomial.natDegree_X_add_C]; norm_num

private theorem intDegree_X_div_X_add_one :
    (_root_.RatFunc.X / (_root_.RatFunc.X + 1) : _root_.RatFunc ℝ).intDegree = 0 := by
  have heq : (_root_.RatFunc.X / (_root_.RatFunc.X + 1) : _root_.RatFunc ℝ) =
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) Polynomial.X /
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) (Polynomial.X + 1) := by simp
  rw [heq, intDegree_div_poly Polynomial.X_ne_zero poly_X_add_one_ne_zero, Polynomial.natDegree_X,
    ← Polynomial.C_1, Polynomial.natDegree_X_add_C]; norm_num

private theorem denom_div_poly_eval_ne_zero {p q : Polynomial ℝ} {z : ℂ}
    (hz : (q.map Complex.ofRealHom).eval z ≠ 0) :
    (((algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) p /
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) q).denom).map Complex.ofRealHom).eval z ≠ 0 :=
  fun hroot ↦ hz <| by
    rcases _root_.RatFunc.denom_div_dvd p q with ⟨r, hr⟩
    rw [hr, Polynomial.map_mul, Polynomial.eval_mul, hroot, zero_mul]

/-- Positive witness: `(_root_.RatFunc.X + 1)⁻¹` belongs to $\mathcal{RH}_\infty$. -/
theorem isRHInfty_X_add_one_inv : IsRHInfty ((_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹) := by
  have heq : (_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹ =
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) 1 /
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) (Polynomial.X + 1) := by simp [one_div]
  exact ⟨by rw [isProper_def, intDegree_X_add_one_inv]; omega, fun z hz ↦
    heq ▸ denom_div_poly_eval_ne_zero (eval_X_add_one_ne_zero_of_re_nonneg hz)⟩

/-- Positive witness: `(_root_.RatFunc.X + 1)⁻¹` belongs to $\mathcal{RL}_2$. -/
theorem isRL2_X_add_one_inv : IsRL2 ((_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹) :=
  isRHInfty_X_add_one_inv.isRL2_of_isStrictlyProper
    ((isStrictlyProper_def _).mpr (Or.inr (by rw [intDegree_X_add_one_inv]; omega)))

/-- Separating witness: `(_root_.RatFunc.X - 1)⁻¹` belongs to $\mathcal{RL}_\infty$. -/
theorem isRLInfty_X_sub_one_inv : IsRLInfty ((_root_.RatFunc.X - 1 : _root_.RatFunc ℝ)⁻¹) := by
  have heq : (_root_.RatFunc.X - 1 : _root_.RatFunc ℝ)⁻¹ =
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) 1 /
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) (Polynomial.X - 1) := by simp [one_div]
  have hint : ((_root_.RatFunc.X - 1 : _root_.RatFunc ℝ)⁻¹).intDegree = -1 := by
    rw [heq, intDegree_div_poly one_ne_zero poly_X_sub_one_ne_zero, Polynomial.natDegree_one,
      ← Polynomial.C_1, Polynomial.natDegree_X_sub_C]; norm_num
  refine ⟨by rw [isProper_def, hint]; omega,
    fun ω ↦ heq ▸ denom_div_poly_eval_ne_zero ?_⟩
  intro hz0; simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at hz0
  have hre : ((ω : ℂ) * Complex.I - 1).re = 0 := by simpa using congrArg Complex.re hz0
  simp at hre

/-- Separating witness: `(_root_.RatFunc.X - 1)⁻¹` does not belong to $\mathcal{RH}_\infty$. -/
theorem not_isRHInfty_X_sub_one_inv :
    ¬ IsRHInfty ((_root_.RatFunc.X - 1 : _root_.RatFunc ℝ)⁻¹) := fun h ↦ by
  have heq : (_root_.RatFunc.X - 1 : _root_.RatFunc ℝ)⁻¹ =
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) 1 /
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) (Polynomial.X - 1) := by simp [one_div]
  have hev := congrArg (fun p : Polynomial ℝ ↦ (p.map Complex.ofRealHom).eval 1)
    ((_root_.RatFunc.num_mul_eq_mul_denom_iff poly_X_sub_one_ne_zero).mpr heq)
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self,
    mul_zero, one_mul] at hev
  exact h.2 1 zero_le_one hev.symm

/-- Separating witness: `_root_.RatFunc.X / (_root_.RatFunc.X + 1)` belongs to
$\mathcal{RH}_\infty$. -/
theorem isRHInfty_X_div_X_add_one :
    IsRHInfty (_root_.RatFunc.X / (_root_.RatFunc.X + 1) : _root_.RatFunc ℝ) := by
  have heq : (_root_.RatFunc.X / (_root_.RatFunc.X + 1) : _root_.RatFunc ℝ) =
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) Polynomial.X /
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) (Polynomial.X + 1) := by simp
  exact ⟨by rw [isProper_def, intDegree_X_div_X_add_one], fun z hz ↦
    heq ▸ denom_div_poly_eval_ne_zero (eval_X_add_one_ne_zero_of_re_nonneg hz)⟩

/-- Separating witness: `_root_.RatFunc.X / (_root_.RatFunc.X + 1)` does not belong to
$\mathcal{RL}_2$. -/
theorem not_isRL2_X_div_X_add_one :
    ¬ IsRL2 (_root_.RatFunc.X / (_root_.RatFunc.X + 1) : _root_.RatFunc ℝ) := fun h ↦ by
  have hne : (_root_.RatFunc.X / (_root_.RatFunc.X + 1) : _root_.RatFunc ℝ) ≠ 0 := by
    rw [show (_root_.RatFunc.X / (_root_.RatFunc.X + 1) : _root_.RatFunc ℝ) =
        algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) Polynomial.X /
        algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) (Polynomial.X + 1) by simp]
    exact div_ne_zero (_root_.RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero)
      (_root_.RatFunc.algebraMap_ne_zero poly_X_add_one_ne_zero)
  have hlt := (isStrictlyProper_def _).mp h.1 |>.resolve_left hne
  have hint := intDegree_X_div_X_add_one; omega

/-- Strictly proper witness: `1 / (_root_.RatFunc.X ^ 2 + 1)` is strictly proper. -/
theorem isStrictlyProper_one_div_X_sq_add_one :
    IsStrictlyProper ((1 : _root_.RatFunc ℝ) / (_root_.RatFunc.X ^ 2 + 1)) := by
  rw [isStrictlyProper_def]
  refine Or.inr ?_
  rw [show ((1 : _root_.RatFunc ℝ) / (_root_.RatFunc.X ^ 2 + 1)) =
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) 1 /
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) (Polynomial.X ^ 2 + 1) by simp,
    intDegree_div_poly one_ne_zero poly_X_sq_add_one_ne_zero, Polynomial.natDegree_one,
    ← Polynomial.C_1, Polynomial.natDegree_X_pow_add_C]; norm_num

/-- Separating witness: `1 / (_root_.RatFunc.X ^ 2 + 1)` does not belong to
$\mathcal{RL}_\infty$. -/
theorem not_isRLInfty_one_div_X_sq_add_one :
    ¬ IsRLInfty ((1 : _root_.RatFunc ℝ) / (_root_.RatFunc.X ^ 2 + 1)) := fun h ↦ by
  have heq : ((1 : _root_.RatFunc ℝ) / (_root_.RatFunc.X ^ 2 + 1)) =
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) 1 /
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) (Polynomial.X ^ 2 + 1) := by simp
  have hev := congrArg (fun p : Polynomial ℝ ↦ (p.map Complex.ofRealHom).eval (1 * Complex.I))
    ((_root_.RatFunc.num_mul_eq_mul_denom_iff poly_X_sq_add_one_ne_zero).mpr heq)
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, one_mul, Complex.I_sq] at hev
  norm_num at hev; exact h.2 1 (by simpa using hev.symm)

end Witnesses

end PaperLib.RatFunc

namespace PaperLib.Matrix

section Witnesses

open scoped _root_.Matrix _root_.Matrix.Norms.L2Operator

private theorem norm_X_add_one_inv_evalℂ_le_one {z : ℂ} (hz : 0 ≤ z.re) :
    ‖RatFunc.evalℂ ((_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹) z‖ ≤ 1 := by
  have heq : (_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹ =
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) 1 /
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) (Polynomial.X + 1) := by simp [one_div]
  have hnz : ((Polynomial.X + 1 : Polynomial ℝ).map Complex.ofRealHom).eval z ≠ 0 := by
    intro h0; simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at h0
    linarith [show z.re + 1 = 0 by simpa using congrArg Complex.re h0]
  have hq0 : (Polynomial.X + 1 : Polynomial ℝ) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) h0; norm_num at this
  rw [heq, RatFunc.evalℂ_div_poly hq0 hnz]
  simp only [Polynomial.map_one, Polynomial.eval_one, Polynomial.map_add, Polynomial.map_X,
    Polynomial.eval_add, Polynomial.eval_X, norm_div, norm_one]
  have hre : 1 ≤ (z + 1).re := by simp [hz]
  simpa [one_div] using inv_le_one_of_one_le₀ (hre.trans (Complex.re_le_norm (z + 1)))

private theorem X_add_one_inv_evalℂ_zero :
    RatFunc.evalℂ ((_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹) 0 = 1 := by
  have heq : (_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹ =
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) 1 /
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) (Polynomial.X + 1) := by simp [one_div]
  rw [heq, RatFunc.evalℂ_div_poly (fun h ↦ by
    have := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) h; norm_num at this) (by simp)]
  simp

/-- Concrete coupled `2 × 2` small-gain witness over `_root_.RatFunc ℝ`:
`M = (1 / 4) • (X + 1)⁻¹ • U` with `U = [[1, 1], [-1, 1]]` has entries in $\mathcal{RH}_\infty$,
satisfies `‖evalℂ M z‖₂ ≤ 1 / 2` throughout `{z : ℂ | 0 ≤ z.re}`, yields `(1 + M)⁻¹` in
$\mathcal{RH}_\infty$ with `hInftyNormℂ ((1 + M)⁻¹) ≤ 2`, and exhibits genuine off-diagonal
coupling `((1 + M)⁻¹) 0 1 ≠ 0`. -/
private theorem exists_fin2_smallGain_isRHInfty_witness :
    ∃ M : _root_.Matrix (Fin 2) (Fin 2) (_root_.RatFunc ℝ),
      (∀ i j, RatFunc.IsRHInfty (M i j)) ∧ (∀ z : ℂ, 0 ≤ z.re → ‖evalℂ M z‖ ≤ (1 / 2 : ℝ)) ∧
      (∀ i j, RatFunc.IsRHInfty (((1 + M)⁻¹) i j)) ∧
      hInftyNormℂ ((1 + M)⁻¹) ≤ 2 ∧ ((1 + M)⁻¹) 0 1 ≠ 0 := by
  let g : _root_.RatFunc ℝ := (_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹
  let U : _root_.Matrix (Fin 2) (Fin 2) ℝ :=
    _root_.Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then -1 else 1
  let A : _root_.Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • U
  let M : _root_.Matrix (Fin 2) (Fin 2) (_root_.RatFunc ℝ) :=
    _root_.Matrix.of fun i j ↦ (A i j) • g
  have hM_RH : ∀ i j, RatFunc.IsRHInfty (M i j) :=
    fun i j ↦ RatFunc.isRHInfty_X_add_one_inv.smul (A i j)
  have hU_norm : ‖U.map Complex.ofRealHom‖ ≤ 2 := by
    have hprod : (U.map Complex.ofRealHom)ᴴ * U.map Complex.ofRealHom = (2 : ℂ) • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, _root_.Matrix.mul_apply, _root_.Matrix.conjTranspose_apply, Fin.sum_univ_two]
      norm_num
    have hsq : ‖U.map Complex.ofRealHom‖ * ‖U.map Complex.ofRealHom‖ ≤ 2 := by
      have h1 : ‖(1 : _root_.Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 := _root_.Matrix.l2_opNorm_one_le
      calc ‖U.map Complex.ofRealHom‖ * ‖U.map Complex.ofRealHom‖
          = ‖(2 : ℂ)‖ * ‖(1 : _root_.Matrix (Fin 2) (Fin 2) ℂ)‖ := by
            rw [← _root_.Matrix.l2_opNorm_conjTranspose_mul_self, hprod, norm_smul]
        _ ≤ 2 * 1 := by gcongr; norm_num
        _ = 2 := mul_one 2
    nlinarith [norm_nonneg (U.map Complex.ofRealHom)]
  have hM_norm : ∀ z : ℂ, 0 ≤ z.re → ‖evalℂ M z‖ ≤ (1 / 2 : ℝ) := fun z hz ↦ by
    have hdecomp : evalℂ M z = (RatFunc.evalℂ g z * (1 / 4 : ℂ)) • U.map Complex.ofRealHom := by
      ext i j; simp only [evalℂ_apply, M, A, U, _root_.Matrix.of_apply, _root_.Matrix.smul_apply,
        smul_eq_mul, _root_.Matrix.map_apply]; split_ifs <;> simp <;> ring
    rw [hdecomp, norm_smul, norm_mul, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, show ‖(1 / 4 : ℝ)‖ = 1 / 4 by norm_num]
    calc ‖RatFunc.evalℂ g z‖ * (1 / 4) * ‖U.map Complex.ofRealHom‖ ≤ 1 * (1 / 4) * 2 := by
          gcongr; exact norm_X_add_one_inv_evalℂ_le_one hz
      _ = 1 / 2 := by norm_num
  obtain ⟨hinv_RH, hpt0, hinv_Hinf⟩ :=
    isRHInfty_inv_one_add_of_norm_le hM_RH (by norm_num : (1 / 2 : ℝ) < 1) hM_norm
  have h01_ne : ((1 + M)⁻¹) 0 1 ≠ 0 := by
    intro h01
    have hev0 : evalℂ ((1 + M)⁻¹) 0 0 1 = 0 := by rw [evalℂ_apply, h01, RatFunc.evalℂ_zero]
    have hden1 : ∀ i j,
        (((1 : _root_.Matrix (Fin 2) (Fin 2) (_root_.RatFunc ℝ)) i j).denom.map
          Complex.ofRealHom).eval 0 ≠ 0 :=
      fun i j ↦ by by_cases h : i = j <;> simp [_root_.Matrix.one_apply, h]
    have hden_1M : ∀ i j, (((1 + M) i j).denom.map Complex.ofRealHom).eval 0 ≠ 0 := fun i j ↦ by
      simpa only [_root_.Matrix.add_apply] using
        RatFunc.denom_add_evalℂ_ne_zero (hden1 i j) ((hM_RH i j).2 0 le_rfl)
    have hev_1M : evalℂ (1 + M) 0 = 1 + evalℂ M 0 := by
      rw [evalℂ_add hden1 fun i j ↦ (hM_RH i j).2 0 le_rfl, evalℂ_one]
    have hev_inv : evalℂ ((1 + M)⁻¹) 0 = (1 + evalℂ M 0)⁻¹ := by
      rw [(evalℂ_inv hden_1M (hev_1M ▸ (hpt0 0 le_rfl).1)).2, hev_1M]
    rw [hev_inv] at hev0
    have hmul := _root_.Matrix.mul_nonsing_inv (1 + evalℂ M 0)
      ((_root_.Matrix.isUnit_iff_isUnit_det _).mp (hpt0 0 le_rfl).1)
    have hg0 : RatFunc.evalℂ g 0 = 1 := X_add_one_inv_evalℂ_zero
    have hN01 : (1 + evalℂ M 0) 0 1 = 1 / 4 := by simp [M, A, U, hg0]
    have hN10 : (1 + evalℂ M 0) 1 0 = -1 / 4 := by simp [M, A, U, hg0]; norm_num
    have hN11 : (1 + evalℂ M 0) 1 1 = 5 / 4 := by simp [M, A, U, hg0]; norm_num
    have h11 := congrArg (fun N : _root_.Matrix (Fin 2) (Fin 2) ℂ ↦ N 1 1) hmul
    simp only [_root_.Matrix.mul_apply, Fin.sum_univ_two, hN10, hN11, hev0, mul_zero, zero_add,
      _root_.Matrix.one_apply_eq] at h11
    have h01' := congrArg (fun N : _root_.Matrix (Fin 2) (Fin 2) ℂ ↦ N 0 1) hmul
    simp only [_root_.Matrix.mul_apply, Fin.sum_univ_two, hN01, hev0, mul_zero, zero_add,
      _root_.Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01'
    have hinv11 : (1 + evalℂ M 0)⁻¹ 1 1 = 4 / 5 := by linear_combination (4 / 5) * h11
    rw [hinv11] at h01'; norm_num at h01'
  exact ⟨M, hM_RH, hM_norm, hinv_RH, hinv_Hinf.trans (by norm_num), h01_ne⟩

/-- Sharpness witness showing the strict small-gain hypothesis `α < 1` cannot be relaxed to
`α ≤ 1`: `M = -((X + 1)⁻¹) • 1` has entries in $\mathcal{RH}_\infty$ and `‖evalℂ M z‖₂ ≤ 1` on
`{z : ℂ | 0 ≤ z.re}`, yet `1 + evalℂ M 0 = 0` is not a unit and `(1 + M)⁻¹` fails
$\mathcal{RL}_\infty$ and $\mathcal{RH}_\infty$. -/
private theorem exists_fin2_unitNorm_not_isRHInfty_inv_witness :
    ∃ M : _root_.Matrix (Fin 2) (Fin 2) (_root_.RatFunc ℝ),
      (∀ i j, RatFunc.IsRHInfty (M i j)) ∧ (∀ z : ℂ, 0 ≤ z.re → ‖evalℂ M z‖ ≤ 1) ∧
      ¬ IsUnit (1 + evalℂ M 0) ∧
      ¬ RatFunc.IsRLInfty (((1 + M)⁻¹) 0 0) ∧ ¬ RatFunc.IsRHInfty (((1 + M)⁻¹) 0 0) := by
  let g : _root_.RatFunc ℝ := (_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹
  let M : _root_.Matrix (Fin 2) (Fin 2) (_root_.RatFunc ℝ) :=
    (-g) • (1 : _root_.Matrix (Fin 2) (Fin 2) (_root_.RatFunc ℝ))
  have hM_RH : ∀ i j, RatFunc.IsRHInfty (M i j) := fun i j ↦ by
    by_cases h : i = j
    · subst h; simpa [M] using RatFunc.isRHInfty_X_add_one_inv.neg
    · simpa [M, _root_.Matrix.one_apply_ne h] using RatFunc.isRHInfty_zero
  have hM_norm : ∀ z : ℂ, 0 ≤ z.re → ‖evalℂ M z‖ ≤ 1 := fun z hz ↦ by
    have hdecomp : evalℂ M z = (-RatFunc.evalℂ g z) • (1 : _root_.Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; by_cases h : i = j <;> simp [M, h]
    rw [hdecomp, norm_smul, norm_neg]
    calc ‖RatFunc.evalℂ g z‖ * ‖(1 : _root_.Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 * 1 := by
          gcongr
          · exact norm_X_add_one_inv_evalℂ_le_one hz
          · exact _root_.Matrix.l2_opNorm_one_le
      _ = 1 := mul_one 1
  have hzero : 1 + evalℂ M 0 = 0 := by
    ext i j; by_cases h : i = j
    · subst h; simp only [_root_.Matrix.add_apply, _root_.Matrix.one_apply_eq, evalℂ_apply, M,
        _root_.Matrix.smul_apply, smul_eq_mul, mul_one, RatFunc.evalℂ_neg,
        _root_.Matrix.zero_apply]
      dsimp [g]; rw [X_add_one_inv_evalℂ_zero]; norm_num
    · simp [M, _root_.Matrix.one_apply_ne h]
  have hnotRL : ¬ RatFunc.IsRLInfty (((1 + M)⁻¹) 0 0) := by
    let h := _root_.RatFunc.X / (_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)
    let hinv := (_root_.RatFunc.X + 1 : _root_.RatFunc ℝ) / _root_.RatFunc.X
    have hX1 : (_root_.RatFunc.X + 1 : _root_.RatFunc ℝ) ≠ 0 := by
      rw [show (_root_.RatFunc.X + 1 : _root_.RatFunc ℝ) =
        algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) (Polynomial.X + 1) by simp]
      exact _root_.RatFunc.algebraMap_ne_zero (fun h0 ↦ by
        have := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) h0; norm_num at this)
    have hh : 1 - g = h := by dsimp [g, h]; field_simp [hX1]; ring
    have hmul : hinv * h = 1 := by
      dsimp [h, hinv]
      rw [mul_comm, div_mul_div_cancel₀ hX1, div_self _root_.RatFunc.X_ne_zero]
    have h1M : 1 + M = h • (1 : _root_.Matrix (Fin 2) (Fin 2) (_root_.RatFunc ℝ)) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [M, ← sub_eq_add_neg, hh]
      · simp [M, _root_.Matrix.one_apply_ne hij]
    have hinv_right :
        (1 + M) * (hinv • (1 : _root_.Matrix (Fin 2) (Fin 2) (_root_.RatFunc ℝ))) = 1 := by
      rw [h1M, _root_.Matrix.smul_mul, _root_.Matrix.mul_smul, _root_.Matrix.one_mul, smul_smul,
        mul_comm, hmul, one_smul]
    have hinv_left :
        (hinv • (1 : _root_.Matrix (Fin 2) (Fin 2) (_root_.RatFunc ℝ))) * (1 + M) = 1 := by
      rw [h1M, _root_.Matrix.smul_mul, _root_.Matrix.mul_smul, _root_.Matrix.one_mul, smul_smul,
        hmul, one_smul]
    have hunit1M : IsUnit (1 + M) := ⟨⟨1 + M, hinv • 1, hinv_right, hinv_left⟩, rfl⟩
    have hinv_eq : (1 + M)⁻¹ = hinv • (1 : _root_.Matrix (Fin 2) (Fin 2) (_root_.RatFunc ℝ)) := by
      have hm := _root_.Matrix.nonsing_inv_mul (1 + M)
        ((_root_.Matrix.isUnit_iff_isUnit_det _).mp hunit1M)
      calc (1 + M)⁻¹ = (1 + M)⁻¹ * ((1 + M) * (hinv • 1)) := by
            rw [hinv_right, _root_.Matrix.mul_one]
        _ = hinv • 1 := by rw [← _root_.Matrix.mul_assoc, hm, _root_.Matrix.one_mul]
    have h00 : ((1 + M)⁻¹) 0 0 =
        algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) (Polynomial.X + 1) /
        algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) Polynomial.X := by rw [hinv_eq]; simp [hinv]
    intro hRL
    have hev := congrArg (fun p : Polynomial ℝ ↦
      (p.map Complex.ofRealHom).eval ((0 : ℝ) * Complex.I))
      ((_root_.RatFunc.num_mul_eq_mul_denom_iff Polynomial.X_ne_zero).mpr h00)
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Complex.ofReal_zero, zero_mul, mul_zero, zero_add, one_mul] at hev
    exact hRL.2 0 (by simpa using hev.symm)
  exact ⟨M, hM_RH, hM_norm, hzero ▸ not_isUnit_zero, hnotRL, fun hRH ↦ hnotRL hRH.isRLInfty⟩

end Witnesses

end PaperLib.Matrix
