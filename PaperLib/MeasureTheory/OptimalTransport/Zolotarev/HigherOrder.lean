module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Higher-Order One-Dimensional Zolotarev Ideal Probability Metrics

This module develops the $k$-th order one-dimensional Zolotarev ideal probability metrics
`MeasureTheory.zolotarevEDist` ($Z_k$) and `MeasureTheory.zolotarevDist`, together with their
origin-pinned counterparts `MeasureTheory.zolotarevOriginEDist` ($\rho_k$) and
`MeasureTheory.zolotarevOriginDist`, on Borel measures over $\mathbb{R}$ under standard Lean
axioms.

## Main declarations

* `MeasureTheory.IsZolotarevTest`, `MeasureTheory.IsOriginZolotarevTest`,
  `MeasureTheory.normalizeZolotarevTest`,
  `MeasureTheory.IsZolotarevTest.abs_normalizeZolotarevTest_le`,
  `MeasureTheory.IsZolotarevTest.integrable`,
  `MeasureTheory.IsZolotarevTest.integral_normalizeZolotarevTest_sub_eq`: order-$k$ Zolotarev test
  functions ($C^k$ with $|h^{(k)}| \le 1$), closure laws, origin Taylor normalization, factorial
  growth bounds, moment integrability, and integral invariance under matching lower moments.
* `MeasureTheory.zolotarevEDist`, `MeasureTheory.zolotarevDist`,
  `MeasureTheory.zolotarevOriginEDist`, `MeasureTheory.zolotarevOriginDist`: extended and
  real-valued higher-order Zolotarev distances, pseudometric laws, translation invariance,
  degree-$k$ dilation homogeneity, moment-matching necessity and finiteness, equality
  $Z_k = \rho_k$ under matching moments of orders $1 \le j < k$, and $k$-th moment difference
  control.
* `MeasureTheory.zolotarevEDist_dirac_ne_eq_top`,
  `MeasureTheory.exists_ne_zolotarevDist_pos`: sharpness and non-vacuity witnesses via distinct
  Dirac masses ($k \ge 2$) and alternating binomial discrete laws with matching lower moments.
-/

public section

open Filter Set Polynomial
open scoped ENNReal NNReal Topology ContDiff

namespace MeasureTheory

/-! ### Order-$k$ Zolotarev test functions and origin Taylor normalization -/

section ZolotarevTest

/-- Order-$k$ Zolotarev test function: $h \in C^k(\mathbb{R})$ with $|h^{(k)}(x)| \le 1$ on
$\mathbb{R}$. -/
def IsZolotarevTest (k : ℕ) (h : ℝ → ℝ) : Prop :=
  ContDiff ℝ k h ∧ ∀ x : ℝ, |iteratedDeriv k h x| ≤ 1

lemma isZolotarevTest_def (k : ℕ) (h : ℝ → ℝ) :
    IsZolotarevTest k h = (ContDiff ℝ k h ∧ ∀ x : ℝ, |iteratedDeriv k h x| ≤ 1) := by rfl

@[simp, grind =] lemma isZolotarevTest_iff {k : ℕ} {h : ℝ → ℝ} :
    IsZolotarevTest k h ↔ ContDiff ℝ k h ∧ ∀ x : ℝ, |iteratedDeriv k h x| ≤ 1 := by rfl

/-- Origin-pinned order-$k$ Zolotarev test function ($h^{(i)}(0) = 0$ for all $0 \le i < k$). -/
def IsOriginZolotarevTest (k : ℕ) (h : ℝ → ℝ) : Prop :=
  IsZolotarevTest k h ∧ ∀ i < k, iteratedDeriv i h 0 = 0

lemma isOriginZolotarevTest_def (k : ℕ) (h : ℝ → ℝ) :
    IsOriginZolotarevTest k h = (IsZolotarevTest k h ∧ ∀ i < k, iteratedDeriv i h 0 = 0) := by rfl

@[simp, grind =] lemma isOriginZolotarevTest_iff {k : ℕ} {h : ℝ → ℝ} :
    IsOriginZolotarevTest k h ↔ IsZolotarevTest k h ∧ ∀ i < k, iteratedDeriv i h 0 = 0 := by rfl

private lemma iteratedDeriv_const_of_pos {k : ℕ} (hk : 1 ≤ k) (c x : ℝ) :
    iteratedDeriv k (fun _ : ℝ ↦ c) x = 0 := by
  rw [show (fun _ : ℝ ↦ c) = fun y : ℝ ↦ (C c : ℝ[X]).eval y by ext; simp, Polynomial.iteratedDeriv]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [Function.iterate_succ_apply]

/-- Constant functions bounded by $1$ satisfy `MeasureTheory.IsZolotarevTest` at every order. -/
theorem isZolotarevTest_const_of_abs_le (k : ℕ) {c : ℝ} (hc : |c| ≤ 1) :
    IsZolotarevTest k (fun _ : ℝ ↦ c) :=
  ⟨contDiff_const, fun x ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · simpa using hc
    · rw [iteratedDeriv_const_of_pos (by omega) c x]; simp⟩

/-- For $k \ge 1$, every constant function satisfies `MeasureTheory.IsZolotarevTest`. -/
theorem isZolotarevTest_const {k : ℕ} (hk : 1 ≤ k) (c : ℝ) : IsZolotarevTest k (fun _ : ℝ ↦ c) :=
  ⟨contDiff_const, fun x ↦ by rw [iteratedDeriv_const_of_pos hk c x]; simp⟩

/-- Negating a function preserves `MeasureTheory.IsZolotarevTest`. -/
theorem IsZolotarevTest.neg {k : ℕ} {h : ℝ → ℝ} (hh : IsZolotarevTest k h) :
    IsZolotarevTest k (fun x ↦ -h x) :=
  ⟨hh.1.neg, fun x ↦ by
    rw [show (fun y ↦ -h y) = -h from rfl, iteratedDeriv_neg, abs_neg]; exact hh.2 x⟩

/-- Negation invariance of `MeasureTheory.IsZolotarevTest`. -/
theorem isZolotarevTest_neg {k : ℕ} {h : ℝ → ℝ} :
    IsZolotarevTest k (fun x ↦ -h x) ↔ IsZolotarevTest k h :=
  ⟨fun hh ↦ by simpa only [neg_neg] using hh.neg, IsZolotarevTest.neg⟩

/-- Precomposing with $x \mapsto x + a$ preserves `MeasureTheory.IsZolotarevTest`. -/
theorem IsZolotarevTest.comp_add_const {k : ℕ} {h : ℝ → ℝ} (hh : IsZolotarevTest k h) (a : ℝ) :
    IsZolotarevTest k (fun x ↦ h (x + a)) :=
  ⟨hh.1.comp (contDiff_id.add contDiff_const), fun x ↦ by
    rw [iteratedDeriv_comp_add_const]; exact hh.2 (x + a)⟩

/-- Homogeneous degree-$k$ rescaling $x \mapsto |c|^k h(c^{-1} x)$ preserves `IsZolotarevTest k`. -/
theorem IsZolotarevTest.mul_pow_inv_mul {k : ℕ} {h : ℝ → ℝ} (hh : IsZolotarevTest k h) (c : ℝ) :
    IsZolotarevTest k (fun x ↦ |c| ^ k * h (c⁻¹ * x)) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rcases k with _ | k
    · simpa using isZolotarevTest_const_of_abs_le 0 (hh.2 0)
    · simpa using isZolotarevTest_const (Nat.succ_pos k) (0 : ℝ)
  · refine ⟨contDiff_const.mul (hh.1.comp (contDiff_const.mul contDiff_id)), fun x ↦ ?_⟩
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hh.1, abs_mul, abs_mul,
      abs_of_nonneg (pow_nonneg (abs_nonneg c) k), abs_pow, abs_inv, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (abs_ne_zero.mpr hc), one_pow, one_mul]; exact hh.2 (c⁻¹ * x)

private lemma contDiff_eval_poly (p : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ ↦ p.eval x) := by simpa using p.contDiff_aeval (𝕜 := ℝ) n

private lemma iteratedDeriv_eval_eq_zero_of_degree_lt {k : ℕ} {p : ℝ[X]} (hp : p.degree < k) :
    iteratedDeriv k (fun x : ℝ ↦ p.eval x) = 0 := by
  ext x; rw [Polynomial.iteratedDeriv_eq_factorial_mul_eval_hasseDeriv]
  have hzero : hasseDeriv k p = 0 := by
    ext n; rw [hasseDeriv_coeff, coeff_zero, coeff_eq_zero_of_degree_lt
      (hp.trans_le (by exact_mod_cast Nat.le_add_left k n)), mul_zero]
  simp [hzero]

/-- Adding a polynomial of degree strictly less than $k$ preserves `IsZolotarevTest k`. -/
theorem IsZolotarevTest.add_eval_of_degree_lt {k : ℕ} {h : ℝ → ℝ} (hh : IsZolotarevTest k h)
    {p : ℝ[X]} (hp : p.degree < k) : IsZolotarevTest k (fun x ↦ h x + p.eval x) := by
  have hp_cd := contDiff_eval_poly p k
  refine ⟨hh.1.add hp_cd, fun x ↦ ?_⟩
  rw [show (fun y ↦ h y + p.eval y) = h + (fun y ↦ p.eval y) from rfl,
    iteratedDeriv_add hh.1.contDiffAt hp_cd.contDiffAt,
    iteratedDeriv_eval_eq_zero_of_degree_lt hp, Pi.zero_apply, add_zero]; exact hh.2 x

/-- Subtracting a polynomial of degree strictly less than $k$ preserves `IsZolotarevTest k`. -/
theorem IsZolotarevTest.sub_eval_of_degree_lt {k : ℕ} {h : ℝ → ℝ} (hh : IsZolotarevTest k h)
    {p : ℝ[X]} (hp : p.degree < k) : IsZolotarevTest k (fun x ↦ h x - p.eval x) := by
  simpa only [eval_neg, ← sub_eq_add_neg] using hh.add_eval_of_degree_lt (p := -p) (by simpa)

/-- Subtracting the degree-$(k - 1)$ Taylor polynomial at $a$ preserves `IsZolotarevTest k`. -/
theorem IsZolotarevTest.sub_taylor {k : ℕ} {h : ℝ → ℝ} (hh : IsZolotarevTest k h) (a : ℝ) :
    IsZolotarevTest k (fun x ↦ h x -
      ∑ i ∈ Finset.range k, (iteratedDeriv i h a / (i.factorial : ℝ)) * (x - a) ^ i) := by
  let p : ℝ[X] := ∑ i ∈ Finset.range k, C (iteratedDeriv i h a / (i.factorial : ℝ)) * (X - C a) ^ i
  have hp : p.degree < k := by
    rcases k with _ | k
    · simp [p]
    · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr ?_)
      intro i hi; rw [Finset.mem_range] at hi
      have hdeg_pow : ((X - C a) ^ i).degree ≤ (i : WithBot ℕ) :=
        (degree_pow_le (X - C a) i).trans (by rw [degree_X_sub_C, nsmul_one])
      exact (degree_mul_le _ _).trans_lt ((add_le_add degree_C_le hdeg_pow).trans_lt
        (by rw [zero_add]; exact_mod_cast hi))
  have heval : ∀ x : ℝ, p.eval x =
      ∑ i ∈ Finset.range k, (iteratedDeriv i h a / (i.factorial : ℝ)) * (x - a) ^ i :=
    fun x ↦ by simp [p, eval_finsetSum]
  simpa only [heval] using hh.sub_eval_of_degree_lt hp

/-- The $k$-th iterated derivative of $x \mapsto x^k / k!$ is identically $1$. -/
theorem iteratedDeriv_pow_div_factorial (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ ↦ y ^ k / (k.factorial : ℝ)) x = 1 := by
  let p : ℝ[X] := C ((k.factorial : ℝ)⁻¹) * X ^ k
  rw [show (fun y : ℝ ↦ y ^ k / (k.factorial : ℝ)) = fun y ↦ p.eval y by
      ext; simp [p, div_eq_inv_mul], Polynomial.iteratedDeriv_eq_factorial_mul_eval_hasseDeriv]
  have hhd : hasseDeriv k p = C ((k.factorial : ℝ)⁻¹) := by
    ext n; rw [hasseDeriv_coeff, coeff_C]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [p]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]; simp only [p, coeff_C_mul, coeff_X_pow]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : n + k ≠ k), mul_zero, mul_zero]
  rw [hhd, eval_C, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]

/-- The normalized monomial $x \mapsto x^k / k!$ belongs to `IsZolotarevTest k`. -/
theorem isZolotarevTest_pow_div_factorial (k : ℕ) :
    IsZolotarevTest k (fun x : ℝ ↦ x ^ k / (k.factorial : ℝ)) :=
  ⟨(contDiff_id.pow k).div_const _, fun x ↦ by rw [iteratedDeriv_pow_div_factorial]; simp⟩

/-- Origin-normalized order-$k$ potential
$\tilde{h}_k(x) = h(x) - \sum_{i = 0}^{k - 1} \frac{h^{(i)}(0)}{i!} x^i$. -/
noncomputable def normalizeZolotarevTest (k : ℕ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  h x - ∑ i ∈ Finset.range k, (iteratedDeriv i h 0 / (i.factorial : ℝ)) * x ^ i

lemma normalizeZolotarevTest_def (k : ℕ) (h : ℝ → ℝ) : normalizeZolotarevTest k h =
    fun x ↦ h x - ∑ i ∈ Finset.range k, (iteratedDeriv i h 0 / (i.factorial : ℝ)) * x ^ i := by rfl

@[simp, grind =] lemma normalizeZolotarevTest_apply (k : ℕ) (h : ℝ → ℝ) (x : ℝ) :
    normalizeZolotarevTest k h x =
      h x - ∑ i ∈ Finset.range k, (iteratedDeriv i h 0 / (i.factorial : ℝ)) * x ^ i := by rfl

/-- Origin normalization preserves `MeasureTheory.IsZolotarevTest`. -/
theorem IsZolotarevTest.normalizeZolotarevTest {k : ℕ} {h : ℝ → ℝ} (hh : IsZolotarevTest k h) :
    IsZolotarevTest k (MeasureTheory.normalizeZolotarevTest k h) := by
  rw [normalizeZolotarevTest_def]; simpa only [sub_zero] using hh.sub_taylor 0

/-- For $h \in C^k(\mathbb{R})$, `normalizeZolotarevTest k h` has vanishing derivatives of order
$0 \le i < k$ at $0$. -/
theorem iteratedDeriv_normalizeZolotarevTest_zero {k i : ℕ} {h : ℝ → ℝ} (hi : i < k)
    (hh : ContDiff ℝ k h) : iteratedDeriv i (normalizeZolotarevTest k h) 0 = 0 := by
  let p : ℝ[X] := ∑ j ∈ Finset.range k, C (iteratedDeriv j h 0 / (j.factorial : ℝ)) * X ^ j
  have hp_cd := contDiff_eval_poly p i
  have hh_i : ContDiff ℝ i h := hh.of_le (by exact_mod_cast hi.le)
  rw [show normalizeZolotarevTest k h = h - fun x ↦ p.eval x by
      ext x; simp [normalizeZolotarevTest_apply, p, eval_finsetSum],
    iteratedDeriv_sub hh_i.contDiffAt hp_cd.contDiffAt, Polynomial.iteratedDeriv_eval_zero]
  have hcoeff : p.coeff i = iteratedDeriv i h 0 / (i.factorial : ℝ) := by
    rw [← lcoeff_apply (R := ℝ), map_sum]; simp [hi]
  rw [hcoeff, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr i.factorial_ne_zero), sub_self]

/-- Origin normalization produces an `IsOriginZolotarevTest` witness. -/
theorem IsZolotarevTest.isOrigin_normalizeZolotarevTest {k : ℕ} {h : ℝ → ℝ}
    (hh : IsZolotarevTest k h) :
    IsOriginZolotarevTest k (MeasureTheory.normalizeZolotarevTest k h) :=
  ⟨hh.normalizeZolotarevTest, fun _ hi ↦ iteratedDeriv_normalizeZolotarevTest_zero hi hh.1⟩

/-- Differentiating an origin-pinned order-$(k + 1)$ test function yields an origin-pinned
order-$k$ test function. -/
theorem IsOriginZolotarevTest.deriv {k : ℕ} {g : ℝ → ℝ} (hg : IsOriginZolotarevTest (k + 1) g) :
    IsOriginZolotarevTest k (_root_.deriv g) := by
  have h1 : ContDiff ℝ ((k : ℕ∞) + 1) g := by exact_mod_cast hg.1.1
  refine ⟨⟨(contDiff_succ_iff_deriv.mp h1).2.2, fun x ↦ ?_⟩, fun i hi ↦ ?_⟩
  · rw [← iteratedDeriv_succ']; exact hg.1.2 x
  · rw [← iteratedDeriv_succ']; exact hg.2 (i + 1) (Nat.add_lt_add_right hi 1)

/-- Every origin-pinned order-$k$ test function satisfies $|g(x)| \le |x|^k / k!$. -/
theorem IsOriginZolotarevTest.abs_le {k : ℕ} {g : ℝ → ℝ} (hg : IsOriginZolotarevTest k g)
    (x : ℝ) : |g x| ≤ |x| ^ k / (k.factorial : ℝ) := by
  induction k generalizing g x with
  | zero => simpa using hg.1.2 x
  | succ k ih =>
    have hg' := hg.deriv
    have hg0 : g 0 = 0 := by simpa using hg.2 0 (Nat.succ_pos k)
    have h1 : ContDiff ℝ ((k : ℕ∞) + 1) g := by exact_mod_cast hg.1.1
    have hdiff : Differentiable ℝ g := (contDiff_succ_iff_deriv.mp h1).1
    have hint : IntervalIntegrable (fun s : ℝ ↦ _root_.deriv g (s * x) * x) volume 0 1 :=
      ((hg'.1.1.continuous.comp (by fun_prop)).mul continuous_const).intervalIntegrable 0 1
    have hftc : ∫ s in (0 : ℝ)..1, _root_.deriv g (s * x) * x = g x := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (g ∘ fun t : ℝ ↦ t * x) (_root_.deriv g (s * x) * x) s := fun s _ ↦
        ((hdiff (s * x)).hasDerivAt.scomp s ((hasDerivAt_id s).mul_const x)).congr_deriv
          (by rw [smul_eq_mul]; ring)
      simpa only [Function.comp_apply, one_mul, zero_mul, hg0, sub_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    rw [← hftc, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans <|
      (intervalIntegral.integral_mono_on zero_le_one hint.norm
        ((by fun_prop : Continuous fun s : ℝ ↦
          s ^ k * (|x| ^ (k + 1) / (k.factorial : ℝ))).intervalIntegrable 0 1)
        fun s hs ↦ ?_).trans_eq ?_
    · rw [Real.norm_eq_abs, abs_mul]
      calc |_root_.deriv g (s * x)| * |x|
          ≤ (|s * x| ^ k / (k.factorial : ℝ)) * |x| :=
            mul_le_mul_of_nonneg_right (ih hg' (s * x)) (abs_nonneg x)
        _ = s ^ k * (|x| ^ (k + 1) / (k.factorial : ℝ)) := by
            rw [abs_mul, abs_of_nonneg hs.1, mul_pow]; ring
    · rw [intervalIntegral.integral_mul_const, integral_pow]
      simp only [one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [(Nat.cast_ne_zero.mpr k.factorial_ne_zero : (k.factorial : ℝ) ≠ 0),
        (by positivity : (k : ℝ) + 1 ≠ 0)]

/-- Origin Taylor bound $|\tilde{h}_k(x)| \le |x|^k / k!$ for all $x \in \mathbb{R}$. -/
theorem IsZolotarevTest.abs_normalizeZolotarevTest_le {k : ℕ} {h : ℝ → ℝ}
    (hh : IsZolotarevTest k h) (x : ℝ) :
    |MeasureTheory.normalizeZolotarevTest k h x| ≤ |x| ^ k / (k.factorial : ℝ) :=
  hh.isOrigin_normalizeZolotarevTest.abs_le x

/-- Under a finite Borel measure on $\mathbb{R}$, integrability of $x \mapsto |x|^k$ implies
integrability of $x \mapsto |x|^j$ for every $0 \le j \le k$. -/
theorem integrable_abs_pow_of_le {j k : ℕ} (hj : j ≤ k) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hk : Integrable (fun x : ℝ ↦ |x| ^ k) μ) : Integrable (fun x : ℝ ↦ |x| ^ j) μ := by
  refine ((integrable_const (1 : ℝ)).add hk).mono'
    (continuous_abs.pow j).aestronglyMeasurable (ae_of_all μ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg x) j), Pi.add_apply]
  rcases le_or_gt |x| 1 with hx | hx
  · have h1 : |x| ^ j ≤ 1 := (pow_le_pow_left₀ (abs_nonneg x) hx j).trans_eq (one_pow j)
    linarith [pow_nonneg (abs_nonneg x) k]
  · linarith [pow_le_pow_right₀ hx.le hj]

private lemma integrable_pow_of_abs_pow {j : ℕ} {μ : Measure ℝ}
    (h : Integrable (fun x : ℝ ↦ |x| ^ j) μ) : Integrable (fun x : ℝ ↦ x ^ j) μ :=
  h.mono' (continuous_pow j).aestronglyMeasurable
    (ae_of_all μ fun x ↦ by rw [Real.norm_eq_abs, abs_pow])

private lemma integrable_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {μ : Measure ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {μ : Measure ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Every `IsZolotarevTest k` function is integrable under a finite measure with finite absolute
moments of orders $1 \le j \le k$. -/
theorem IsZolotarevTest.integrable {k : ℕ} {h : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hh : IsZolotarevTest k h)
    (hμ : ∀ j : ℕ, 1 ≤ j → j ≤ k → Integrable (fun x : ℝ ↦ |x| ^ j) μ) : Integrable h μ := by
  have hdom : Integrable (fun x : ℝ ↦ |x| ^ k / (k.factorial : ℝ)) μ := by
    rcases k with _ | k
    · simp
    · exact (hμ (k + 1) (Nat.succ_pos k) le_rfl).div_const _
  have hnorm := hdom.mono' hh.normalizeZolotarevTest.1.continuous.aestronglyMeasurable
    (ae_of_all μ fun x ↦ by rw [Real.norm_eq_abs]; exact hh.abs_normalizeZolotarevTest_le x)
  have hpoly : Integrable
      (fun x : ℝ ↦ ∑ i ∈ Finset.range k, (iteratedDeriv i h 0 / (i.factorial : ℝ)) * x ^ i) μ :=
    integrable_finset_sum_fun _ fun i hi ↦ by
      rw [Finset.mem_range] at hi
      rcases eq_or_ne i 0 with rfl | hi0
      · simp
      · exact (integrable_pow_of_abs_pow (hμ i (by omega) hi.le)).const_mul _
  have heq : h = fun x ↦ MeasureTheory.normalizeZolotarevTest k h x +
      ∑ i ∈ Finset.range k, (iteratedDeriv i h 0 / (i.factorial : ℝ)) * x ^ i := by
    ext x; simp [normalizeZolotarevTest_apply]
  rw [heq]; exact hnorm.add hpoly

/-- Specialization of `IsZolotarevTest.integrable` requiring only integrability of $|x|^k$. -/
theorem IsZolotarevTest.integrable_of_abs_pow {k : ℕ} {h : ℝ → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hh : IsZolotarevTest k h)
    (hk : Integrable (fun x : ℝ ↦ |x| ^ k) μ) : Integrable h μ :=
  hh.integrable fun _ _ hjk ↦ integrable_abs_pow_of_le hjk hk

/-- Under finite absolute $k$-th moments and matching moments of orders $1 \le j < k$, replacing
an order-$k$ test function $h$ by `normalizeZolotarevTest k h` leaves
$\int h\,\mathrm{d}\mu - \int h\,\mathrm{d}\nu$ unchanged. -/
theorem IsZolotarevTest.integral_normalizeZolotarevTest_sub_eq {k : ℕ} {h : ℝ → ℝ}
    (hh : IsZolotarevTest k h) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ |x| ^ k) μ) (hν : Integrable (fun x : ℝ ↦ |x| ^ k) ν)
    (hmom : ∀ j : ℕ, 1 ≤ j → j < k → (∫ x, x ^ j ∂μ) = (∫ x, x ^ j ∂ν)) :
    (∫ x, MeasureTheory.normalizeZolotarevTest k h x ∂μ) -
        (∫ x, MeasureTheory.normalizeZolotarevTest k h x ∂ν) =
      (∫ x, h x ∂μ) - (∫ x, h x ∂ν) := by
  have hint_term : ∀ (η : Measure ℝ) [IsProbabilityMeasure η],
      Integrable (fun x : ℝ ↦ |x| ^ k) η → ∀ i ∈ Finset.range k,
      Integrable (fun x : ℝ ↦ (iteratedDeriv i h 0 / (i.factorial : ℝ)) * x ^ i) η :=
    fun η _ hη i hi ↦ (integrable_pow_of_abs_pow
      (integrable_abs_pow_of_le (Finset.mem_range.mp hi).le hη)).const_mul _
  have hsum_eq : (∫ x, (∑ i ∈ Finset.range k,
        (iteratedDeriv i h 0 / (i.factorial : ℝ)) * x ^ i) ∂μ) =
      ∫ x, (∑ i ∈ Finset.range k, (iteratedDeriv i h 0 / (i.factorial : ℝ)) * x ^ i) ∂ν := by
    rw [integral_finset_sum_fun _ (hint_term μ hμ), integral_finset_sum_fun _ (hint_term ν hν)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [integral_const_mul, integral_const_mul]
    rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · rw [hmom i (by omega) hi]
  simp only [normalizeZolotarevTest_apply]
  rw [integral_sub (hh.integrable_of_abs_pow hμ) (integrable_finset_sum_fun _ (hint_term μ hμ)),
    integral_sub (hh.integrable_of_abs_pow hν) (integrable_finset_sum_fun _ (hint_term ν hν)),
    hsum_eq]
  ring

end ZolotarevTest

/-! ### Higher-order Zolotarev distances ($Z_k$ and $\rho_k$) -/

section ZolotarevDistBasic

/-- Extended order-$k$ Zolotarev distance $Z_k(\mu, \nu) \in [0, \infty]$. -/
noncomputable def zolotarevEDist (k : ℕ) (μ ν : Measure ℝ) : ℝ≥0∞ :=
  ⨆ (h : ℝ → ℝ) (_ : IsZolotarevTest k h), ENNReal.ofReal |(∫ x, h x ∂μ) - (∫ x, h x ∂ν)|

lemma zolotarevEDist_def (k : ℕ) (μ ν : Measure ℝ) : zolotarevEDist k μ ν =
    ⨆ (h : ℝ → ℝ) (_ : IsZolotarevTest k h), ENNReal.ofReal |(∫ x, h x ∂μ) - (∫ x, h x ∂ν)| := by
  rfl

/-- Real-valued order-$k$ Zolotarev distance `(zolotarevEDist k μ ν).toReal`. -/
noncomputable def zolotarevDist (k : ℕ) (μ ν : Measure ℝ) : ℝ := (zolotarevEDist k μ ν).toReal

lemma zolotarevDist_def (k : ℕ) (μ ν : Measure ℝ) :
    zolotarevDist k μ ν = (zolotarevEDist k μ ν).toReal := by rfl

/-- Extended origin-pinned order-$k$ Zolotarev distance $\rho_k(\mu, \nu) \in [0, \infty]$. -/
noncomputable def zolotarevOriginEDist (k : ℕ) (μ ν : Measure ℝ) : ℝ≥0∞ :=
  ⨆ (h : ℝ → ℝ) (_ : IsZolotarevTest k h) (_ : ∀ i < k, iteratedDeriv i h 0 = 0),
    ENNReal.ofReal |(∫ x, h x ∂μ) - (∫ x, h x ∂ν)|

lemma zolotarevOriginEDist_def (k : ℕ) (μ ν : Measure ℝ) : zolotarevOriginEDist k μ ν =
    ⨆ (h : ℝ → ℝ) (_ : IsZolotarevTest k h) (_ : ∀ i < k, iteratedDeriv i h 0 = 0),
      ENNReal.ofReal |(∫ x, h x ∂μ) - (∫ x, h x ∂ν)| := by rfl

/-- Real-valued origin-pinned order-$k$ Zolotarev distance `(zolotarevOriginEDist k μ ν).toReal`. -/
noncomputable def zolotarevOriginDist (k : ℕ) (μ ν : Measure ℝ) : ℝ :=
  (zolotarevOriginEDist k μ ν).toReal

lemma zolotarevOriginDist_def (k : ℕ) (μ ν : Measure ℝ) :
    zolotarevOriginDist k μ ν = (zolotarevOriginEDist k μ ν).toReal := by rfl

/-- Signed-supremum representation of `MeasureTheory.zolotarevEDist`. -/
theorem zolotarevEDist_eq_iSup_sub (k : ℕ) (μ ν : Measure ℝ) : zolotarevEDist k μ ν =
    ⨆ (h : ℝ → ℝ) (_ : IsZolotarevTest k h), ENNReal.ofReal ((∫ x, h x ∂μ) - (∫ x, h x ∂ν)) := by
  refine le_antisymm (iSup₂_le fun h hh ↦ ?_)
    (iSup₂_mono fun h _ ↦ ENNReal.ofReal_le_ofReal (le_abs_self _))
  rcases le_total 0 ((∫ x, h x ∂μ) - (∫ x, h x ∂ν)) with hpos | hneg
  · rw [abs_of_nonneg hpos]
    exact le_iSup₂ (f := fun (g : ℝ → ℝ) (_ : IsZolotarevTest k g) ↦
      ENNReal.ofReal ((∫ x, g x ∂μ) - (∫ x, g x ∂ν))) h hh
  · rw [abs_of_nonpos hneg, show -((∫ x, h x ∂μ) - (∫ x, h x ∂ν)) =
      (∫ x, (-h x) ∂μ) - (∫ x, (-h x) ∂ν) by rw [integral_neg, integral_neg]; ring]
    exact le_iSup₂ (f := fun (g : ℝ → ℝ) (_ : IsZolotarevTest k g) ↦
      ENNReal.ofReal ((∫ x, g x ∂μ) - (∫ x, g x ∂ν))) (fun x ↦ -h x) hh.neg

/-- Signed-supremum representation of `MeasureTheory.zolotarevOriginEDist`. -/
theorem zolotarevOriginEDist_eq_iSup_sub (k : ℕ) (μ ν : Measure ℝ) : zolotarevOriginEDist k μ ν =
    ⨆ (h : ℝ → ℝ) (_ : IsZolotarevTest k h) (_ : ∀ i < k, iteratedDeriv i h 0 = 0),
      ENNReal.ofReal ((∫ x, h x ∂μ) - (∫ x, h x ∂ν)) := by
  refine le_antisymm (iSup₂_le fun h hh ↦ iSup_le fun h0 ↦ ?_)
    (iSup₂_mono fun h _ ↦ iSup_mono fun _ ↦ ENNReal.ofReal_le_ofReal (le_abs_self _))
  rcases le_total 0 ((∫ x, h x ∂μ) - (∫ x, h x ∂ν)) with hpos | hneg
  · rw [abs_of_nonneg hpos]; exact le_iSup₂_of_le h hh (le_iSup_of_le h0 le_rfl)
  · have h0_neg : ∀ i < k, iteratedDeriv i (fun x ↦ -h x) 0 = 0 := fun i hi ↦ by
      rw [show (fun x ↦ -h x) = -h from rfl, iteratedDeriv_neg, h0 i hi, neg_zero]
    rw [abs_of_nonpos hneg, show -((∫ x, h x ∂μ) - (∫ x, h x ∂ν)) =
      (∫ x, (-h x) ∂μ) - (∫ x, (-h x) ∂ν) by rw [integral_neg, integral_neg]; ring]
    exact le_iSup₂_of_le (fun x ↦ -h x) hh.neg (le_iSup_of_le h0_neg le_rfl)

/-- The origin-pinned Zolotarev distance $\rho_k$ never exceeds $Z_k$. -/
theorem zolotarevOriginEDist_le_zolotarevEDist (k : ℕ) (μ ν : Measure ℝ) :
    zolotarevOriginEDist k μ ν ≤ zolotarevEDist k μ ν :=
  iSup₂_le fun h hh ↦ iSup_le fun _ ↦ le_iSup₂ (f := fun (g : ℝ → ℝ) (_ : IsZolotarevTest k g) ↦
    ENNReal.ofReal |(∫ x, g x ∂μ) - (∫ x, g x ∂ν)|) h hh

/-- Nonnegativity of `MeasureTheory.zolotarevDist`. -/
theorem zolotarevDist_nonneg (k : ℕ) (μ ν : Measure ℝ) : 0 ≤ zolotarevDist k μ ν :=
  ENNReal.toReal_nonneg

/-- Nonnegativity of `MeasureTheory.zolotarevOriginDist`. -/
theorem zolotarevOriginDist_nonneg (k : ℕ) (μ ν : Measure ℝ) : 0 ≤ zolotarevOriginDist k μ ν :=
  ENNReal.toReal_nonneg

/-- Every `IsZolotarevTest k` function bounds `zolotarevEDist k μ ν` from below. -/
theorem le_zolotarevEDist_of_isZolotarevTest {k : ℕ} {h : ℝ → ℝ} (hh : IsZolotarevTest k h)
    {μ ν : Measure ℝ} : ENNReal.ofReal |(∫ x, h x ∂μ) - (∫ x, h x ∂ν)| ≤ zolotarevEDist k μ ν :=
  le_iSup₂ (f := fun (g : ℝ → ℝ) (_ : IsZolotarevTest k g) ↦
    ENNReal.ofReal |(∫ x, g x ∂μ) - (∫ x, g x ∂ν)|) h hh

/-- When `zolotarevEDist k μ ν ≠ ⊤`, every `IsZolotarevTest k` function satisfies
$|\int h\,\mathrm{d}\mu - \int h\,\mathrm{d}\nu| \le Z_k(\mu, \nu)$. -/
theorem abs_integral_sub_le_zolotarevDist {k : ℕ} {h : ℝ → ℝ} (hh : IsZolotarevTest k h)
    {μ ν : Measure ℝ} (hfin : zolotarevEDist k μ ν ≠ ⊤) :
    |(∫ x, h x ∂μ) - (∫ x, h x ∂ν)| ≤ zolotarevDist k μ ν := by
  rw [← ENNReal.toReal_ofReal (abs_nonneg _), zolotarevDist_def]
  exact ENNReal.toReal_mono hfin (le_zolotarevEDist_of_isZolotarevTest hh)

/-- Upper bound criterion for `MeasureTheory.zolotarevEDist` from uniform test-function bounds. -/
theorem zolotarevEDist_le_of_forall {k : ℕ} {μ ν : Measure ℝ} {B : ℝ}
    (hB : ∀ h : ℝ → ℝ, IsZolotarevTest k h → |(∫ x, h x ∂μ) - (∫ x, h x ∂ν)| ≤ B) :
    zolotarevEDist k μ ν ≤ ENNReal.ofReal B :=
  iSup₂_le fun h hh ↦ ENNReal.ofReal_le_ofReal (hB h hh)

/-- Upper bound criterion for `MeasureTheory.zolotarevDist` from uniform test-function bounds. -/
theorem zolotarevDist_le_of_forall {k : ℕ} {μ ν : Measure ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ h : ℝ → ℝ, IsZolotarevTest k h → |(∫ x, h x ∂μ) - (∫ x, h x ∂ν)| ≤ B) :
    zolotarevDist k μ ν ≤ B := by
  rw [zolotarevDist_def, ← ENNReal.toReal_ofReal hB0]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (zolotarevEDist_le_of_forall hB)

@[simp] theorem zolotarevEDist_self (k : ℕ) (μ : Measure ℝ) : zolotarevEDist k μ μ = 0 := by
  simp [zolotarevEDist_def]

@[simp] theorem zolotarevDist_self (k : ℕ) (μ : Measure ℝ) : zolotarevDist k μ μ = 0 := by
  rw [zolotarevDist_def, zolotarevEDist_self, ENNReal.toReal_zero]

/-- Symmetry of `MeasureTheory.zolotarevEDist`. -/
theorem zolotarevEDist_comm (k : ℕ) (μ ν : Measure ℝ) :
    zolotarevEDist k μ ν = zolotarevEDist k ν μ := by simp_rw [zolotarevEDist_def, abs_sub_comm]

/-- Symmetry of `MeasureTheory.zolotarevDist`. -/
theorem zolotarevDist_comm (k : ℕ) (μ ν : Measure ℝ) :
    zolotarevDist k μ ν = zolotarevDist k ν μ := by
  rw [zolotarevDist_def, zolotarevEDist_comm, ← zolotarevDist_def]

/-- Triangle inequality for `MeasureTheory.zolotarevEDist`. -/
theorem zolotarevEDist_triangle (k : ℕ) (μ ν ρ : Measure ℝ) :
    zolotarevEDist k μ ρ ≤ zolotarevEDist k μ ν + zolotarevEDist k ν ρ :=
  iSup₂_le fun h hh ↦
    (ENNReal.ofReal_le_ofReal (abs_sub_le (∫ x, h x ∂μ) (∫ x, h x ∂ν) (∫ x, h x ∂ρ))).trans
      (ENNReal.ofReal_add_le.trans (add_le_add (le_zolotarevEDist_of_isZolotarevTest hh)
        (le_zolotarevEDist_of_isZolotarevTest hh)))

/-- Triangle inequality for `MeasureTheory.zolotarevDist` under finite intermediate distances. -/
theorem zolotarevDist_triangle {k : ℕ} {μ ν ρ : Measure ℝ}
    (hμν : zolotarevEDist k μ ν ≠ ⊤) (hνρ : zolotarevEDist k ν ρ ≠ ⊤) :
    zolotarevDist k μ ρ ≤ zolotarevDist k μ ν + zolotarevDist k ν ρ := by
  rw [zolotarevDist_def, zolotarevDist_def, zolotarevDist_def, ← ENNReal.toReal_add hμν hνρ]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hμν, hνρ⟩) (zolotarevEDist_triangle k μ ν ρ)

/-- Translation invariance of `MeasureTheory.zolotarevEDist` under $x \mapsto x + a$. -/
theorem zolotarevEDist_map_add_const (k : ℕ) (μ ν : Measure ℝ) (a : ℝ) :
    zolotarevEDist k (μ.map (· + a)) (ν.map (· + a)) = zolotarevEDist k μ ν := by
  have hle : ∀ (α β : Measure ℝ) (b : ℝ),
      zolotarevEDist k (α.map (· + b)) (β.map (· + b)) ≤ zolotarevEDist k α β :=
    fun α β b ↦ iSup₂_le fun h hh ↦ by
      rw [integral_map (measurable_add_const b).aemeasurable hh.1.continuous.aestronglyMeasurable,
        integral_map (measurable_add_const b).aemeasurable hh.1.continuous.aestronglyMeasurable]
      exact le_zolotarevEDist_of_isZolotarevTest (hh.comp_add_const b)
  refine le_antisymm (hle μ ν a) ?_
  have hcancel : ∀ η : Measure ℝ, (η.map (· + a)).map (· + (-a)) = η := fun η ↦ by
    rw [Measure.map_map (measurable_add_const (-a)) (measurable_add_const a)]
    simp [Function.comp_def]
  simpa only [hcancel μ, hcancel ν] using hle (μ.map (· + a)) (ν.map (· + a)) (-a)

/-- Translation invariance of `MeasureTheory.zolotarevDist` under $x \mapsto x + a$. -/
theorem zolotarevDist_map_add_const (k : ℕ) (μ ν : Measure ℝ) (a : ℝ) :
    zolotarevDist k (μ.map (· + a)) (ν.map (· + a)) = zolotarevDist k μ ν := by
  rw [zolotarevDist_def, zolotarevEDist_map_add_const, ← zolotarevDist_def]

private lemma zolotarevEDist_map_const_mul_le_of_ne_zero (k : ℕ) (μ ν : Measure ℝ) {c : ℝ}
    (hc : c ≠ 0) : zolotarevEDist k (μ.map (c * ·)) (ν.map (c * ·)) ≤
      ENNReal.ofReal (|c| ^ k) * zolotarevEDist k μ ν := by
  refine iSup₂_le fun h hh ↦ ?_
  let v : ℝ → ℝ := fun x ↦ |c⁻¹| ^ k * h ((c⁻¹)⁻¹ * x)
  have hhv : ∀ x : ℝ, h (c * x) = |c| ^ k * v x := fun x ↦ by
    simp only [v, inv_inv, abs_inv, inv_pow]; field_simp [pow_ne_zero k (abs_ne_zero.mpr hc)]
  have hm : Measurable (c * · : ℝ → ℝ) := measurable_const_mul c
  rw [integral_map hm.aemeasurable hh.1.continuous.aestronglyMeasurable,
    integral_map hm.aemeasurable hh.1.continuous.aestronglyMeasurable]
  simp_rw [hhv, integral_const_mul, ← mul_sub, abs_mul,
    abs_of_nonneg (pow_nonneg (abs_nonneg c) k)]
  rw [ENNReal.ofReal_mul (pow_nonneg (abs_nonneg c) k)]
  gcongr; exact le_zolotarevEDist_of_isZolotarevTest (hh.mul_pow_inv_mul c⁻¹)

/-- Degree-$k$ scaling homogeneity of `zolotarevEDist` under $x \mapsto c x$ for $k \ge 1$. -/
theorem zolotarevEDist_map_const_mul (k : ℕ) (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (c : ℝ) (hk : 1 ≤ k) :
    zolotarevEDist k (μ.map (c * ·)) (ν.map (c * ·)) =
      ENNReal.ofReal (|c| ^ k) * zolotarevEDist k μ ν := by
  rcases eq_or_ne c 0 with rfl | hc
  · have hmap : ∀ (η : Measure ℝ) [IsProbabilityMeasure η],
        η.map ((0 : ℝ) * ·) = Measure.dirac (0 : ℝ) := fun η _ ↦ by
      simp [zero_mul, Measure.map_const]
    rw [hmap μ, hmap ν, zolotarevEDist_self, abs_zero, zero_pow (by omega), ENNReal.ofReal_zero,
      zero_mul]
  · refine le_antisymm (zolotarevEDist_map_const_mul_le_of_ne_zero k μ ν hc) ?_
    have hcancel : ∀ η : Measure ℝ, (η.map (c * ·)).map (c⁻¹ * ·) = η := fun η ↦ by
      rw [Measure.map_map (measurable_const_mul c⁻¹) (measurable_const_mul c),
        show ((c⁻¹ * ·) ∘ (c * ·) : ℝ → ℝ) = id by ext x; simp [← mul_assoc, inv_mul_cancel₀ hc],
        Measure.map_id]
    have hrev := zolotarevEDist_map_const_mul_le_of_ne_zero k
      (μ.map (c * ·)) (ν.map (c * ·)) (inv_ne_zero hc)
    rw [hcancel μ, hcancel ν] at hrev
    calc ENNReal.ofReal (|c| ^ k) * zolotarevEDist k μ ν
        ≤ ENNReal.ofReal (|c| ^ k) * (ENNReal.ofReal (|c⁻¹| ^ k) *
            zolotarevEDist k (μ.map (c * ·)) (ν.map (c * ·))) := by gcongr
      _ = zolotarevEDist k (μ.map (c * ·)) (ν.map (c * ·)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (abs_nonneg c) k), abs_inv,
            ← mul_pow, mul_inv_cancel₀ (abs_ne_zero.mpr hc), one_pow, ENNReal.ofReal_one, one_mul]

/-- Degree-$k$ scaling homogeneity of `zolotarevDist` under $x \mapsto c x$ for $k \ge 1$. -/
theorem zolotarevDist_map_const_mul (k : ℕ) (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (c : ℝ) (hk : 1 ≤ k) :
    zolotarevDist k (μ.map (c * ·)) (ν.map (c * ·)) = |c| ^ k * zolotarevDist k μ ν := by
  rw [zolotarevDist_def, zolotarevEDist_map_const_mul k μ ν c hk, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (abs_nonneg c) k), ← zolotarevDist_def]

/-- Distinct finite $j$-th moments for any $0 \le j < k$ force `zolotarevEDist k μ ν = ⊤`. -/
theorem zolotarevEDist_eq_top_of_moment_ne {k j : ℕ} (hjk : j < k) {μ ν : Measure ℝ}
    (hμ : Integrable (fun x : ℝ ↦ x ^ j) μ) (hν : Integrable (fun x : ℝ ↦ x ^ j) ν)
    (hne : (∫ x, x ^ j ∂μ) ≠ (∫ x, x ^ j ∂ν)) : zolotarevEDist k μ ν = ⊤ := by
  by_contra hfin
  let d : ℝ := (∫ x, x ^ j ∂μ) - (∫ x, x ^ j ∂ν)
  let t : ℝ := (zolotarevDist k μ ν + 1) / d
  have hp_deg : (C t * X ^ j : ℝ[X]).degree < k :=
    (degree_C_mul_X_pow_le j t).trans_lt (by exact_mod_cast hjk)
  have hu : IsZolotarevTest k (fun x : ℝ ↦ t * x ^ j) := by
    simpa using (isZolotarevTest_const (by omega : 1 ≤ k) (0 : ℝ)).add_eval_of_degree_lt hp_deg
  let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ t
  have hval : (∫ x, (t * x ^ j) ∂μ) - (∫ x, (t * x ^ j) ∂ν) = zolotarevDist k μ ν + 1 := by
    rw [show ∫ x, (t * x ^ j) ∂μ = t * ∫ x, x ^ j ∂μ from L.integral_comp_comm hμ,
      show ∫ x, (t * x ^ j) ∂ν = t * ∫ x, x ^ j ∂ν from L.integral_comp_comm hν, ← mul_sub]
    dsimp only [t, d]; field_simp [sub_ne_zero.mpr hne]
  have hle := abs_integral_sub_le_zolotarevDist hu hfin
  rw [hval] at hle; linarith [le_abs_self (zolotarevDist k μ ν + 1), zolotarevDist_nonneg k μ ν]

/-- Explicit moment upper bound on the origin-pinned Zolotarev distance $\rho_k$. -/
theorem zolotarevOriginEDist_le_ofReal_moment_add {k : ℕ} {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ |x| ^ k) μ) (hν : Integrable (fun x : ℝ ↦ |x| ^ k) ν) :
    zolotarevOriginEDist k μ ν ≤
      ENNReal.ofReal (((∫ x, |x| ^ k ∂μ) + (∫ x, |x| ^ k ∂ν)) / (k.factorial : ℝ)) := by
  refine iSup₂_le fun h hh ↦ iSup_le fun h0 ↦ ENNReal.ofReal_le_ofReal ?_
  have hg : IsOriginZolotarevTest k h := ⟨hh, h0⟩
  have hbound : ∀ (η : Measure ℝ) [IsFiniteMeasure η], Integrable (fun x : ℝ ↦ |x| ^ k) η →
      |∫ x, h x ∂η| ≤ (∫ x, |x| ^ k ∂η) / (k.factorial : ℝ) := fun η _ hη ↦ by
    rw [← Real.norm_eq_abs, ← integral_div]
    exact (norm_integral_le_integral_norm _).trans <|
      integral_mono (hh.integrable_of_abs_pow hη).norm (hη.div_const _) fun x ↦ by
        rw [Real.norm_eq_abs]; exact hg.abs_le x
  linarith [hbound μ hμ, hbound ν hν, abs_sub (∫ x, h x ∂μ) (∫ x, h x ∂ν),
    add_div (∫ x, |x| ^ k ∂μ) (∫ x, |x| ^ k ∂ν) (k.factorial : ℝ)]

/-- Finiteness of `zolotarevOriginEDist` under finite absolute $k$-th moments. -/
theorem zolotarevOriginEDist_ne_top {k : ℕ} {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ |x| ^ k) μ) (hν : Integrable (fun x : ℝ ↦ |x| ^ k) ν) :
    zolotarevOriginEDist k μ ν ≠ ⊤ :=
  ((zolotarevOriginEDist_le_ofReal_moment_add hμ hν).trans_lt ENNReal.ofReal_lt_top).ne

/-- Equality $Z_k(\mu, \nu) = \rho_k(\mu, \nu)$ under finite absolute $k$-th moments and matching
moments of orders $1 \le j < k$. -/
theorem zolotarevEDist_eq_zolotarevOriginEDist {k : ℕ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ |x| ^ k) μ) (hν : Integrable (fun x : ℝ ↦ |x| ^ k) ν)
    (hmom : ∀ j : ℕ, 1 ≤ j → j < k → (∫ x, x ^ j ∂μ) = (∫ x, x ^ j ∂ν)) :
    zolotarevEDist k μ ν = zolotarevOriginEDist k μ ν := by
  refine le_antisymm (iSup₂_le fun h hh ↦ ?_) (zolotarevOriginEDist_le_zolotarevEDist k μ ν)
  rw [← hh.integral_normalizeZolotarevTest_sub_eq hμ hν hmom]
  exact le_iSup₂_of_le (normalizeZolotarevTest k h) hh.normalizeZolotarevTest
    (le_iSup_of_le (fun _ hi ↦ iteratedDeriv_normalizeZolotarevTest_zero hi hh.1) le_rfl)

/-- Real-valued equality `zolotarevDist k μ ν = zolotarevOriginDist k μ ν` under matching lower
moments. -/
theorem zolotarevDist_eq_zolotarevOriginDist {k : ℕ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ |x| ^ k) μ) (hν : Integrable (fun x : ℝ ↦ |x| ^ k) ν)
    (hmom : ∀ j : ℕ, 1 ≤ j → j < k → (∫ x, x ^ j ∂μ) = (∫ x, x ^ j ∂ν)) :
    zolotarevDist k μ ν = zolotarevOriginDist k μ ν := by
  rw [zolotarevDist_def, zolotarevEDist_eq_zolotarevOriginEDist hμ hν hmom,
    ← zolotarevOriginDist_def]

/-- Explicit moment upper bound on `zolotarevEDist` under matching lower moments. -/
theorem zolotarevEDist_le_ofReal_moment_add {k : ℕ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ |x| ^ k) μ) (hν : Integrable (fun x : ℝ ↦ |x| ^ k) ν)
    (hmom : ∀ j : ℕ, 1 ≤ j → j < k → (∫ x, x ^ j ∂μ) = (∫ x, x ^ j ∂ν)) :
    zolotarevEDist k μ ν ≤
      ENNReal.ofReal (((∫ x, |x| ^ k ∂μ) + (∫ x, |x| ^ k ∂ν)) / (k.factorial : ℝ)) := by
  rw [zolotarevEDist_eq_zolotarevOriginEDist hμ hν hmom]
  exact zolotarevOriginEDist_le_ofReal_moment_add hμ hν

/-- Finiteness of `zolotarevEDist` under finite absolute $k$-th moments and matching lower
moments. -/
theorem zolotarevEDist_ne_top_of_moments_eq {k : ℕ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ |x| ^ k) μ) (hν : Integrable (fun x : ℝ ↦ |x| ^ k) ν)
    (hmom : ∀ j : ℕ, 1 ≤ j → j < k → (∫ x, x ^ j ∂μ) = (∫ x, x ^ j ∂ν)) :
    zolotarevEDist k μ ν ≠ ⊤ :=
  ((zolotarevEDist_le_ofReal_moment_add hμ hν hmom).trans_lt ENNReal.ofReal_lt_top).ne

/-- Moment difference bound $|\int x^k\,\mathrm{d}\mu - \int x^k\,\mathrm{d}\nu| \le k!\,
Z_k(\mu, \nu)$ whenever `zolotarevEDist k μ ν ≠ ⊤`. -/
theorem abs_moment_sub_le_factorial_mul_zolotarevDist {k : ℕ} {μ ν : Measure ℝ}
    (hfin : zolotarevEDist k μ ν ≠ ⊤) :
    |(∫ x, x ^ k ∂μ) - (∫ x, x ^ k ∂ν)| ≤ (k.factorial : ℝ) * zolotarevDist k μ ν := by
  have hk_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
  have hle := abs_integral_sub_le_zolotarevDist (isZolotarevTest_pow_div_factorial k) hfin
  rw [integral_div, integral_div, ← sub_div, abs_div, abs_of_pos hk_pos, div_le_iff₀ hk_pos,
    mul_comm] at hle
  exact hle

end ZolotarevDistBasic

/-! ### Sharpness and non-degeneracy witnesses -/

section NonDegeneracyWitnesses

/-- Sharpness witness: for $k \ge 2$, distinct Dirac measures have infinite `zolotarevEDist k`. -/
theorem zolotarevEDist_dirac_ne_eq_top {k : ℕ} (hk : 2 ≤ k) {x y : ℝ} (hxy : x ≠ y) :
    zolotarevEDist k (Measure.dirac x) (Measure.dirac y) = ⊤ :=
  zolotarevEDist_eq_top_of_moment_ne (j := 1) (by omega)
    (integrable_dirac (by simp)) (integrable_dirac (by simp)) (by simpa using hxy)

private noncomputable def diffPolyLM : Module.End ℝ ℝ[X] :=
  LinearMap.id - (aeval (X + 1 : ℝ[X])).toLinearMap

private lemma diffPolyLM_apply (p : ℝ[X]) : diffPolyLM p = p - p.comp (X + 1) := by
  simp [diffPolyLM, comp_eq_aeval]

private lemma diffPolyLM_X_pow_succ (n : ℕ) : diffPolyLM (X ^ (n + 1)) =
      -∑ j ∈ Finset.range (n + 1), (((n + 1).choose j : ℕ) : ℝ) • X ^ j := by
  rw [diffPolyLM_apply, pow_comp, X_comp, add_pow X 1 (n + 1), Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, mul_one, one_pow, Algebra.smul_def, algebraMap_eq,
    show ∀ j : ℕ, (X ^ j * (((n + 1).choose j : ℕ) : ℝ[X])) =
      C (((n + 1).choose j : ℕ) : ℝ) * X ^ j from fun j ↦ by simp [mul_comm]]; ring

private lemma diffPolyLM_pow_X_pow_eq_zero {m j : ℕ} (hjm : j < m) :
    (diffPolyLM ^ m) (X ^ j) = 0 := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp]
    rcases j with _ | j
    · simp [diffPolyLM_apply]
    · rw [diffPolyLM_X_pow_succ, map_neg, map_sum]
      refine neg_eq_zero.mpr (Finset.sum_eq_zero fun i hi ↦ ?_)
      rw [map_smul, ih (by linarith [Finset.mem_range.mp hi]), smul_zero]

private lemma diffPolyLM_pow_X_pow_self (m : ℕ) :
    (diffPolyLM ^ m) (X ^ m) = C ((-1 : ℝ) ^ m * (m.factorial : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, diffPolyLM_X_pow_succ, map_neg, map_sum, Finset.sum_range_succ]
    have hzero : ∑ i ∈ Finset.range m, (diffPolyLM ^ m) ((((m + 1).choose i : ℕ) : ℝ) • X ^ i) =
        0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [map_smul, diffPolyLM_pow_X_pow_eq_zero (Finset.mem_range.mp hi), smul_zero]
    rw [hzero, zero_add, map_smul, ih, Nat.choose_succ_self_right, Algebra.smul_def,
      algebraMap_eq, ← map_mul, ← map_neg]; congr 1; simp [Nat.factorial_succ, pow_succ]; ring

private lemma eval_diffPolyLM_pow (m : ℕ) (p : ℝ[X]) (x : ℝ) : ((diffPolyLM ^ m) p).eval x =
      ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) * p.eval (x + (i : ℝ)) := by
  induction m generalizing p x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, diffPolyLM_apply, eval_sub, eval_comp, eval_add, eval_X,
      eval_one, ih p x, ih p (x + 1)]
    have h1 := Finset.sum_range_succ'
      (fun i ↦ (-1 : ℝ) ^ i * (m.choose i : ℝ) * p.eval (x + (i : ℝ))) m
    have h2 := Finset.sum_range_succ
      (fun i ↦ (-1 : ℝ) ^ i * (m.choose i : ℝ) * p.eval (x + 1 + (i : ℝ))) m
    have h3 : ∑ i ∈ Finset.range (m + 2),
        (-1 : ℝ) ^ i * ((m + 1).choose i : ℝ) * p.eval (x + (i : ℝ)) =
        (∑ i ∈ Finset.range m,
          (-1 : ℝ) ^ (i + 1) * ((m + 1).choose (i + 1) : ℝ) * p.eval (x + ((i + 1 : ℕ) : ℝ))) +
        (-1 : ℝ) ^ (m + 1) * p.eval (x + ((m + 1 : ℕ) : ℝ)) + p.eval x := by
      rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ _ m]
      simp [Nat.choose_zero_right, Nat.choose_self]
    have hmid : (∑ i ∈ Finset.range m,
          (-1 : ℝ) ^ (i + 1) * (m.choose (i + 1) : ℝ) * p.eval (x + ((i + 1 : ℕ) : ℝ))) -
        (∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * (m.choose i : ℝ) * p.eval (x + 1 + (i : ℝ))) =
        ∑ i ∈ Finset.range m, (-1 : ℝ) ^ (i + 1) * ((m + 1).choose (i + 1) : ℝ) *
          p.eval (x + ((i + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.choose_succ_succ m i,
        show x + ((i + 1 : ℕ) : ℝ) = x + 1 + (i : ℝ) by push_cast; ring]
      push_cast [pow_succ]; ring
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_zero, Nat.cast_one, pow_zero,
      one_mul, mul_one, add_zero] at h1 h2
    have hlast : p.eval (x + ((m + 1 : ℕ) : ℝ)) = p.eval (x + 1 + (m : ℝ)) := by
      congr 1; push_cast; ring
    have hneg : (-1 : ℝ) ^ (m + 1) * p.eval (x + 1 + (m : ℝ)) =
        -((-1 : ℝ) ^ m * p.eval (x + 1 + (m : ℝ))) := by rw [pow_succ]; ring
    rw [h1, h2, h3, hlast, hneg]; linarith [hmid]

private lemma alt_choose_pow_sum_eq_zero {k j : ℕ} (hjk : j < k) :
    ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * (k.choose i : ℝ) * (i : ℝ) ^ j = 0 := by
  have h := eval_diffPolyLM_pow k (X ^ j) 0
  rw [diffPolyLM_pow_X_pow_eq_zero hjk, eval_zero] at h; simpa using h.symm

private lemma alt_choose_pow_sum_self (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * (k.choose i : ℝ) * (i : ℝ) ^ k =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) := by
  have h := eval_diffPolyLM_pow k (X ^ k) 0
  rw [diffPolyLM_pow_X_pow_self, eval_C] at h; simpa using h.symm

private lemma integrable_sum_smul_dirac (s : Finset ℕ) (w : ℕ → ℝ) (f : ℝ → ℝ) :
    Integrable f (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (i : ℝ)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Integrable.add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top) ih

private lemma integral_sum_smul_dirac (s : Finset ℕ) {w : ℕ → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (f : ℝ → ℝ) : ∫ x, f x ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (i : ℝ)) =
      ∑ i ∈ s, w i * f (i : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        (integrable_sum_smul_dirac s w f),
      integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (hw a (Finset.mem_insert_self a s)), smul_eq_mul,
      ih fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)]

private lemma sum_smul_dirac_univ (s : Finset ℕ) {w : ℕ → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (i : ℝ)) Set.univ =
      ENNReal.ofReal (∑ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, ih fun i hi ↦ hw i (Finset.mem_insert_of_mem hi),
      ENNReal.ofReal_add (hw a (Finset.mem_insert_self a s))
        (Finset.sum_nonneg fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))]

/-- Positive non-vacuity witness: for every $k \ge 1$, there exist distinct Borel probability
measures $\mu, \nu$ on $\mathbb{R}$ with matching moments of all orders $1 \le j < k$, finite
extended distance `zolotarevEDist k μ ν ≠ ⊤`, and strictly positive `zolotarevDist k μ ν`. -/
theorem exists_ne_zolotarevDist_pos (k : ℕ) (hk : 1 ≤ k) :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
      (∀ j : ℕ, 1 ≤ j → j < k → (∫ x, x ^ j ∂μ) = (∫ x, x ^ j ∂ν)) ∧
      zolotarevEDist k μ ν ≠ ⊤ ∧ 0 < zolotarevDist k μ ν := by
  let S₀ : Finset ℕ := (Finset.range (k + 1)).filter Even
  let S₁ : Finset ℕ := (Finset.range (k + 1)).filter (fun i ↦ ¬Even i)
  let w : ℕ → ℝ := fun i ↦ (k.choose i : ℝ) / (2 : ℝ) ^ (k - 1)
  have hw_nonneg : ∀ i : ℕ, 0 ≤ w i := fun i ↦ by positivity
  let μ : Measure ℝ := ∑ i ∈ S₀, ENNReal.ofReal (w i) • Measure.dirac (i : ℝ)
  let ν : Measure ℝ := ∑ i ∈ S₁, ENNReal.ofReal (w i) • Measure.dirac (i : ℝ)
  have halt_split : ∀ g : ℕ → ℝ, (∑ i ∈ S₀, w i * g i) - (∑ i ∈ S₁, w i * g i) =
      ((2 : ℝ) ^ (k - 1))⁻¹ *
        ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * (k.choose i : ℝ) * g i := fun g ↦ by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) Even
      (fun i ↦ (-1 : ℝ) ^ i * (k.choose i : ℝ) * g i)
    have heven : ∑ i ∈ S₀, (-1 : ℝ) ^ i * (k.choose i : ℝ) * g i =
        ∑ i ∈ S₀, (k.choose i : ℝ) * g i :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2.neg_one_pow, one_mul]
    have hodd : ∑ i ∈ S₁, (-1 : ℝ) ^ i * (k.choose i : ℝ) * g i =
        -∑ i ∈ S₁, (k.choose i : ℝ) * g i := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hi).2).neg_one_pow]; ring
    rw [← hpart, heven, hodd]; simp only [w, div_eq_inv_mul, mul_assoc, ← Finset.mul_sum]; ring
  have hsum_tot : (∑ i ∈ S₀, w i) + (∑ i ∈ S₁, w i) = 2 := by
    rw [Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) Even w]
    simp only [w, div_eq_inv_mul, ← Finset.mul_sum, ← Nat.cast_sum, Nat.sum_range_choose]
    rcases k with _ | m
    · omega
    · have hpow : (((2 ^ (m + 1) : ℕ) : ℝ)) = (2 : ℝ) ^ m * 2 := by push_cast [pow_succ]; rfl
      rw [Nat.add_sub_cancel, hpow]; field_simp
  have hsum_sub : (∑ i ∈ S₀, w i) - (∑ i ∈ S₁, w i) = 0 := by
    have h0 := halt_split (fun i ↦ (i : ℝ) ^ 0)
    rw [alt_choose_pow_sum_eq_zero (j := 0) (by omega : 0 < k), mul_zero] at h0
    simpa only [pow_zero, mul_one] using h0
  have hS₀_one : ∑ i ∈ S₀, w i = 1 := by linarith
  have hS₁_one : ∑ i ∈ S₁, w i = 1 := by linarith
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [sum_smul_dirac_univ S₀ (fun i _ ↦ hw_nonneg i), hS₀_one, ENNReal.ofReal_one]⟩
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [sum_smul_dirac_univ S₁ (fun i _ ↦ hw_nonneg i), hS₁_one, ENNReal.ofReal_one]⟩
  have hmom : ∀ j : ℕ, 1 ≤ j → j < k → (∫ x, x ^ j ∂μ) = (∫ x, x ^ j ∂ν) := fun j _ hjk ↦ by
    rw [integral_sum_smul_dirac S₀ (fun i _ ↦ hw_nonneg i),
      integral_sum_smul_dirac S₁ (fun i _ ↦ hw_nonneg i), ← sub_eq_zero,
      halt_split (fun i ↦ (i : ℝ) ^ j), alt_choose_pow_sum_eq_zero hjk, mul_zero]
  have hfin : zolotarevEDist k μ ν ≠ ⊤ :=
    zolotarevEDist_ne_top_of_moments_eq (integrable_sum_smul_dirac S₀ w _)
      (integrable_sum_smul_dirac S₁ w _) hmom
  have hmom_k : |(∫ x, x ^ k ∂μ) - (∫ x, x ^ k ∂ν)| = (k.factorial : ℝ) / (2 : ℝ) ^ (k - 1) := by
    rw [integral_sum_smul_dirac S₀ (fun i _ ↦ hw_nonneg i),
      integral_sum_smul_dirac S₁ (fun i _ ↦ hw_nonneg i),
      halt_split (fun i ↦ (i : ℝ) ^ k), alt_choose_pow_sum_self k, abs_mul, abs_mul,
      abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k - 1)), abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_of_pos (Nat.cast_pos.mpr k.factorial_pos), div_eq_inv_mul]
  have hpos : 0 < zolotarevDist k μ ν := by
    have hle := abs_moment_sub_le_factorial_mul_zolotarevDist hfin; rw [hmom_k] at hle
    have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
    have hdiv_pos : 0 < (k.factorial : ℝ) / (2 : ℝ) ^ (k - 1) := by positivity
    nlinarith [lt_of_lt_of_le hdiv_pos hle]
  have hne : μ ≠ ν := fun heq ↦ lt_irrefl (0 : ℝ) (by rwa [heq, zolotarevDist_self] at hpos)
  exact ⟨μ, ν, hμ_prob, hν_prob, hne, hmom, hfin, hpos⟩

end NonDegeneracyWitnesses

end MeasureTheory
