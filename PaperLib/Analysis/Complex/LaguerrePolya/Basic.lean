module

public import PaperLib.Analysis.Interlacing.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.Complex.RealIdentity

/-!
# Real-Entire Functions and the Laguerre–Pólya Classes

This module introduces real-entire functions (`PaperLib.Complex.IsRealEntire`), real polynomials
with nonpositive real roots (`PaperLib.Polynomial.IsNonposRoots`), and the Laguerre–Pólya classes
$\mathcal{LP}$ (`PaperLib.Complex.IsLaguerrePolya`), $\mathcal{LP}_{\mathrm{I}}^-$
(`PaperLib.Complex.IsLaguerrePolyaINeg`), and $\mathcal{LP}_{\mathrm{I}}$
(`PaperLib.Complex.IsLaguerrePolyaI`), defined via locally uniform convergence on $\mathbb{C}$ of
splitting (respectively nonpositive-rooted) real polynomials.

## Main declarations

- `PaperLib.Complex.IsRealEntire`, `isRealEntire_def`, `isRealEntire_iff`, accessors
  (`.differentiable`, `.analyticAt`, `.analyticOnNhd`, `.continuous`, `.im_ofReal_eq_zero`,
  `.re_ofReal_eq`, `.conj_apply`, `.iteratedDeriv_im_eq_zero`, `.iteratedDeriv_zero_re`),
  equivalences (`isRealEntire_iff_forall_conj`, `isRealEntire_iff_forall_iteratedDeriv_im_eq_zero`),
  and closure operations including `PaperLib.Polynomial.isRealEntire_aeval`,
  `IsRealEntire.deriv`, `IsRealEntire.iteratedDeriv`, `IsRealEntire.of_tendstoLocallyUniformlyOn`,
  `isRealEntire_exp_quad`, and `isRealEntire_sin`.
- `PaperLib.Polynomial.IsNonposRoots`, `isNonposRoots_def`, `isNonposRoots_iff`, bridge lemmas to
  `Polynomial.IsNonposRealRooted`, closure lemmas, complex root and sign characterizations
  (`splits_iff_aeval_im_eq_zero`, `isNonposRoots_of_splits_of_coeff_nonneg`,
  `isNonposRoots_of_splits_of_coeff_same_sign`, `IsNonposRoots.coeff_same_sign`), Hurwitz limit
  theorems (`splits_of_tendstoLocallyUniformlyOn`, `isNonposRoots_of_tendstoLocallyUniformlyOn`),
  and `PaperLib.Polynomial.Splits.laguerre_ineq`.
- `PaperLib.Complex.IsLaguerrePolya`, `IsLaguerrePolyaINeg`, `IsLaguerrePolyaI`,
  `isLaguerrePolyaI_iff_exists_poly`, compact uniform convergence characterizations
  (`tendstoLocallyUniformlyOn_univ_iff_forall_isCompact`), diagonal closure
  (`of_tendstoLocallyUniformlyOn`), algebraic and composition/translation closure
  (`IsLaguerrePolya.comp_add_real`, `IsLaguerrePolyaINeg.comp_add_nonneg`), class inclusions,
  Hurwitz root constraints (`IsLaguerrePolyaI.zeros_nonpos_or_nonneg`), Taylor-coefficient
  same-sign property (`IsLaguerrePolyaINeg.iteratedDeriv_zero_re_same_sign`), and Laguerre's
  inequality (`IsLaguerrePolya.laguerre_ineq`).
- Standard positive and negative witnesses (`isLaguerrePolyaINeg_exp_mul`,
  `isLaguerrePolyaI_exp_mul`, `isLaguerrePolya_exp_neg_sq_mul`, `isLaguerrePolya_sin`,
  `isLaguerrePolya_one_sub_mul_exp`, `not_isLaguerrePolya_sq_add_one`,
  `not_isLaguerrePolyaI_one_sub_mul_exp`, `not_isLaguerrePolya_exp_sq`).
-/

public section

open Filter Topology
open scoped Polynomial

/-! ### 1. Real-entire functions -/

namespace PaperLib.Complex

open _root_.Complex

section RealEntire

/-- A function `f : ℂ → ℂ` is **real-entire** if it is entire (`Differentiable ℂ f`) and takes
real values on the real axis (`∀ x : ℝ, (f x).im = 0`). -/
def IsRealEntire (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ x : ℝ, (f x).im = 0

lemma isRealEntire_def (f : ℂ → ℂ) :
    IsRealEntire f = (Differentiable ℂ f ∧ ∀ x : ℝ, (f x).im = 0) := by rfl

@[grind =]
lemma isRealEntire_iff (f : ℂ → ℂ) :
    IsRealEntire f ↔ Differentiable ℂ f ∧ ∀ x : ℝ, (f x).im = 0 := Iff.rfl

/-- A real-entire function is complex differentiable everywhere on `ℂ`. -/
lemma IsRealEntire.differentiable {f : ℂ → ℂ} (hf : IsRealEntire f) : Differentiable ℂ f := hf.1

/-- A real-entire function is analytic at every complex point. -/
lemma IsRealEntire.analyticAt {f : ℂ → ℂ} (hf : IsRealEntire f) (z : ℂ) : AnalyticAt ℂ f z :=
  hf.1.analyticAt z

/-- A real-entire function is analytic on every subset of `ℂ`. -/
lemma IsRealEntire.analyticOnNhd {s : Set ℂ} {f : ℂ → ℂ} (hf : IsRealEntire f) :
    AnalyticOnNhd ℂ f s := fun z _ ↦ hf.analyticAt z

/-- A real-entire function is continuous on `ℂ`. -/
lemma IsRealEntire.continuous {f : ℂ → ℂ} (hf : IsRealEntire f) : Continuous f := hf.1.continuous

/-- A real-entire function has zero imaginary part at every real point. -/
lemma IsRealEntire.im_ofReal_eq_zero {f : ℂ → ℂ} (hf : IsRealEntire f) (x : ℝ) :
    (f x).im = 0 := hf.2 x

/-- At every real point `x`, a real-entire function satisfies `f x = (f x).re`. -/
lemma IsRealEntire.re_ofReal_eq {f : ℂ → ℂ} (hf : IsRealEntire f) (x : ℝ) :
    f (x : ℂ) = ((f x).re : ℂ) :=
  Complex.ext rfl (by simp [hf.im_ofReal_eq_zero x])

/-- Schwarz reflection identity for real-entire functions: `f (star z) = star (f z)` for all
`z : ℂ`. -/
theorem IsRealEntire.conj_apply {f : ℂ → ℂ} (hf : IsRealEntire f) (z : ℂ) :
    f (star z) = star (f z) := by
  have hg : Differentiable ℂ (fun w ↦ star (f (star w))) := fun w ↦ by
    change DifferentiableAt ℂ (starRingEnd ℂ ∘ f ∘ starRingEnd ℂ) w
    exact differentiableAt_conj_conj_iff.mpr (hf.1 _)
  have hreal : ∀ t : ℝ, f t = star (f (star (t : ℂ))) := fun t ↦ by
    have hst : star (t : ℂ) = (t : ℂ) := by simp
    rw [hst]
    exact (Complex.conj_eq_iff_im.mpr (hf.im_ofReal_eq_zero t)).symm
  have heq := hf.1.eq_of_ofReal_eq hg hreal
  have hz : f (star z) = star (f (star (star z))) := congrFun heq (star z)
  simpa using hz

/-- A function `f : ℂ → ℂ` is real-entire if and only if it is entire and commutes with complex
conjugation everywhere on `ℂ`. -/
theorem isRealEntire_iff_forall_conj {f : ℂ → ℂ} :
    IsRealEntire f ↔ Differentiable ℂ f ∧ ∀ z : ℂ, f (star z) = star (f z) := by
  refine ⟨fun hf ↦ ⟨hf.differentiable, hf.conj_apply⟩, fun ⟨hf, hconj⟩ ↦ ⟨hf, fun x ↦ ?_⟩⟩
  have hx := hconj (x : ℂ)
  have hst : star (x : ℂ) = (x : ℂ) := by simp
  rw [hst] at hx
  exact Complex.conj_eq_iff_im.mp (by simpa using hx.symm)

/-- The zero function is real-entire. -/
lemma isRealEntire_zero : IsRealEntire (0 : ℂ → ℂ) :=
  ⟨differentiable_const 0, fun _ ↦ by simp⟩

/-- Every real constant function is real-entire. -/
lemma isRealEntire_const_ofReal (c : ℝ) : IsRealEntire (fun _ ↦ (c : ℂ)) :=
  ⟨differentiable_const _, fun _ ↦ by simp⟩

/-- The sum of two real-entire functions is real-entire. -/
lemma IsRealEntire.add {f g : ℂ → ℂ} (hf : IsRealEntire f) (hg : IsRealEntire g) :
    IsRealEntire (fun z ↦ f z + g z) :=
  ⟨hf.1.add hg.1, fun x ↦ by simp [hf.2 x, hg.2 x]⟩

/-- The difference of two real-entire functions is real-entire. -/
lemma IsRealEntire.sub {f g : ℂ → ℂ} (hf : IsRealEntire f) (hg : IsRealEntire g) :
    IsRealEntire (fun z ↦ f z - g z) :=
  ⟨hf.1.sub hg.1, fun x ↦ by simp [hf.2 x, hg.2 x]⟩

/-- The negation of a real-entire function is real-entire. -/
lemma IsRealEntire.neg {f : ℂ → ℂ} (hf : IsRealEntire f) :
    IsRealEntire (fun z ↦ -f z) :=
  ⟨hf.1.neg, fun x ↦ by simp [hf.2 x]⟩

/-- The product of two real-entire functions is real-entire. -/
lemma IsRealEntire.mul {f g : ℂ → ℂ} (hf : IsRealEntire f) (hg : IsRealEntire g) :
    IsRealEntire (fun z ↦ f z * g z) :=
  ⟨hf.1.mul hg.1, fun x ↦ by simp [hf.2 x, hg.2 x]⟩

/-- Scaling a real-entire function by a real constant yields a real-entire function. -/
lemma IsRealEntire.smul_real {f : ℂ → ℂ} (hf : IsRealEntire f) (c : ℝ) :
    IsRealEntire (fun z ↦ (c : ℂ) * f z) :=
  (isRealEntire_const_ofReal c).mul hf

/-- Precomposing a real-entire function with negation preserves real-entireness. -/
lemma IsRealEntire.comp_neg {f : ℂ → ℂ} (hf : IsRealEntire f) :
    IsRealEntire (fun z ↦ f (-z)) :=
  ⟨hf.1.comp differentiable_neg, fun x ↦ by
    simpa [← Complex.ofReal_neg] using hf.im_ofReal_eq_zero (-x)⟩

/-- Precomposing a real-entire function with real scaling `z ↦ (a : ℂ) * z` preserves
real-entireness. -/
lemma IsRealEntire.comp_ofReal_mul {f : ℂ → ℂ} (hf : IsRealEntire f) (a : ℝ) :
    IsRealEntire (fun z ↦ f ((a : ℂ) * z)) :=
  ⟨hf.1.comp (differentiable_id.const_mul (a : ℂ)), fun x ↦ by
    simpa [← Complex.ofReal_mul] using hf.im_ofReal_eq_zero (a * x)⟩

/-- Precomposing a real-entire function with real translation `z ↦ z + t` preserves
real-entireness. -/
lemma IsRealEntire.comp_add_ofReal {f : ℂ → ℂ} (hf : IsRealEntire f) (t : ℝ) :
    IsRealEntire (fun z ↦ f (z + (t : ℂ))) :=
  ⟨hf.1.comp (differentiable_id.add_const (t : ℂ)), fun x ↦ by
    simpa [← Complex.ofReal_add] using hf.im_ofReal_eq_zero (x + t)⟩

/-- The complex derivative of a real-entire function is real-entire. -/
theorem IsRealEntire.deriv {f : ℂ → ℂ} (hf : IsRealEntire f) : IsRealEntire (_root_.deriv f) := by
  refine ⟨hf.1.deriv, fun x ↦ ?_⟩
  have hd : HasDerivAt (fun t : ℝ ↦ f t) (_root_.deriv f x) x :=
    (hf.1 (x : ℂ)).hasDerivAt.comp_ofReal
  have him : HasDerivAt (fun t : ℝ ↦ (f t).im) (_root_.deriv f x).im x := by
    change HasDerivAt (Complex.imCLM ∘ fun t : ℝ ↦ f t) (Complex.imCLM (_root_.deriv f x)) x
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd
  have hzero : HasDerivAt (fun t : ℝ ↦ (f t).im) 0 x := by
    simpa [hf.im_ofReal_eq_zero] using hasDerivAt_const x (0 : ℝ)
  exact him.unique hzero

/-- Every iterated complex derivative of a real-entire function is real-entire. -/
theorem IsRealEntire.iteratedDeriv {f : ℂ → ℂ} (hf : IsRealEntire f) (k : ℕ) :
    IsRealEntire (_root_.iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- At every real point `x`, every iterated derivative of a real-entire function has zero
imaginary part. -/
lemma IsRealEntire.iteratedDeriv_im_eq_zero {f : ℂ → ℂ} (hf : IsRealEntire f) (k : ℕ) (x : ℝ) :
    (_root_.iteratedDeriv k f x).im = 0 :=
  (hf.iteratedDeriv k).im_ofReal_eq_zero x

/-- Every iterated derivative of a real-entire function at `0` equals its real part. -/
lemma IsRealEntire.iteratedDeriv_zero_re {f : ℂ → ℂ} (hf : IsRealEntire f) (k : ℕ) :
    _root_.iteratedDeriv k f 0 = ((_root_.iteratedDeriv k f 0).re : ℂ) := by
  have h := (hf.iteratedDeriv k).re_ofReal_eq 0
  simpa using h

/-- An entire function is real-entire if and only if all of its Taylor coefficients (equivalently
all iterated derivatives at `0`) are real. -/
theorem isRealEntire_iff_forall_iteratedDeriv_im_eq_zero {f : ℂ → ℂ} :
    IsRealEntire f ↔ Differentiable ℂ f ∧ ∀ k : ℕ, (iteratedDeriv k f 0).im = 0 := by
  refine ⟨fun hf ↦ ⟨hf.differentiable, fun k ↦ hf.iteratedDeriv_im_eq_zero k 0⟩,
    fun ⟨hf, him⟩ ↦ ⟨hf, fun x ↦ ?_⟩⟩
  have hsum := Complex.hasSum_taylorSeries_of_entire hf 0 (x : ℂ)
  have him_sum := Complex.imCLM.hasSum hsum
  have hzero : (fun n : ℕ ↦ Complex.imCLM
      ((n.factorial : ℂ)⁻¹ • ((x : ℂ) - 0) ^ n • iteratedDeriv n f 0)) = fun _ ↦ 0 := by
    ext n
    have hn : ((n.factorial : ℂ)⁻¹ * (x : ℂ) ^ n) =
        (((n.factorial : ℝ)⁻¹ * x ^ n : ℝ) : ℂ) := by push_cast; rfl
    have hid : iteratedDeriv n f 0 = ((iteratedDeriv n f 0).re : ℂ) :=
      Complex.ext rfl (by simp [him n])
    dsimp only [Complex.imCLM_apply]
    rw [sub_zero, smul_eq_mul, smul_eq_mul, ← mul_assoc, hn, hid,
      ← Complex.ofReal_mul, Complex.ofReal_im]
  rw [hzero] at him_sum
  exact (him_sum.unique hasSum_zero)

/-- A locally uniform limit on `ℂ` of real-entire functions is real-entire. -/
theorem IsRealEntire.of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} (hF : ∀ n, IsRealEntire (F n))
    (hconv : TendstoLocallyUniformlyOn F f l Set.univ) : IsRealEntire f := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [← differentiableOn_univ]
    exact hconv.differentiableOn
      (Eventually.of_forall fun n ↦ (hF n).differentiable.differentiableOn) isOpen_univ
  · have htend : Tendsto (fun n ↦ (F n (x : ℂ)).im) l (𝓝 (f (x : ℂ)).im) :=
      (Complex.continuous_im.tendsto _).comp (hconv.tendsto_at (Set.mem_univ _))
    have hconst : (fun n ↦ (F n (x : ℂ)).im) = fun _ ↦ 0 := funext fun n ↦ (hF n).2 x
    rw [hconst] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds

/-- The quadratic exponential `z ↦ exp (-a z ^ 2 + b z)` with real `a, b` is real-entire. -/
lemma isRealEntire_exp_quad (a b : ℝ) :
    IsRealEntire (fun z ↦ Complex.exp (-(a : ℂ) * z ^ 2 + (b : ℂ) * z)) := by
  refine ⟨Differentiable.cexp (by fun_prop), fun x ↦ ?_⟩
  have harg : -(a : ℂ) * (x : ℂ) ^ 2 + (b : ℂ) * (x : ℂ) = ((-a * x ^ 2 + b * x : ℝ) : ℂ) := by
    push_cast; ring
  change (Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + (b : ℂ) * (x : ℂ))).im = 0
  rw [harg, ← Complex.ofReal_exp, Complex.ofReal_im]

/-- Complex sine `Complex.sin` is real-entire. -/
lemma isRealEntire_sin : IsRealEntire Complex.sin :=
  ⟨Complex.differentiable_sin, fun x ↦ by rw [← Complex.ofReal_sin, Complex.ofReal_im]⟩

end RealEntire

end PaperLib.Complex

namespace PaperLib.Polynomial

open _root_.Polynomial

private lemma aeval_ofReal_eq (p : ℝ[X]) (x : ℝ) : aeval (x : ℂ) p = ((p.eval x : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

/-- Complex evaluation of any real polynomial `p : ℝ[X]` defines a real-entire function. -/
lemma isRealEntire_aeval (p : ℝ[X]) :
    PaperLib.Complex.IsRealEntire (fun z : ℂ ↦ aeval z p) := by
  refine ⟨p.differentiable_aeval, fun x ↦ ?_⟩
  change (aeval (x : ℂ) p).im = 0
  rw [aeval_ofReal_eq, Complex.ofReal_im]

end PaperLib.Polynomial

/-! ### 2. Nonpositive-rooted real polynomials and Hurwitz limits -/

namespace PaperLib.Polynomial

open _root_.Polynomial

section NonposRoots

/-- A real polynomial `p : ℝ[X]` has **nonpositive roots** (`IsNonposRoots p`) if `p` splits
over `ℝ` and every real root of `p` satisfies `r ≤ 0`. Unlike `Polynomial.IsNonposRealRooted`,
this allows `p = 0` and negative leading coefficients. -/
def IsNonposRoots (p : ℝ[X]) : Prop :=
  p.Splits ∧ ∀ r ∈ p.roots, r ≤ 0

lemma isNonposRoots_def (p : ℝ[X]) :
    IsNonposRoots p = (p.Splits ∧ ∀ r ∈ p.roots, r ≤ 0) := by rfl

@[grind =]
lemma isNonposRoots_iff (p : ℝ[X]) :
    IsNonposRoots p ↔ p.Splits ∧ ∀ r ∈ p.roots, r ≤ 0 := Iff.rfl

/-- A polynomial satisfying `IsNonposRoots` splits over `ℝ`. -/
lemma IsNonposRoots.splits {p : ℝ[X]} (hp : IsNonposRoots p) : p.Splits := hp.1

/-- Every root of a polynomial satisfying `IsNonposRoots` is nonpositive. -/
lemma IsNonposRoots.root_le_zero {p : ℝ[X]} (hp : IsNonposRoots p) {r : ℝ}
    (hr : r ∈ p.roots) : r ≤ 0 := hp.2 r hr

/-- Every `IsNonposRealRooted` polynomial satisfies `IsNonposRoots`. -/
lemma IsNonposRealRooted.isNonposRoots {p : ℝ[X]} (hp : p.IsNonposRealRooted) :
    IsNonposRoots p := ⟨hp.splits, fun _ hr ↦ hp.root_le_zero hr⟩

/-- `IsNonposRealRooted` is equivalent to `IsNonposRoots` together with positive leading
coefficient. -/
theorem isNonposRealRooted_iff_isNonposRoots_and_leadingCoeff_pos (p : ℝ[X]) :
    p.IsNonposRealRooted ↔ IsNonposRoots p ∧ 0 < p.leadingCoeff := by
  rw [isNonposRealRooted_iff, isPosLeadRealRooted_iff, isNonposRoots_iff]
  tauto

/-- The zero polynomial satisfies `IsNonposRoots`. -/
lemma isNonposRoots_zero : IsNonposRoots (0 : ℝ[X]) := ⟨Splits.zero, by simp⟩

/-- Every constant real polynomial satisfies `IsNonposRoots`. -/
lemma isNonposRoots_C (c : ℝ) : IsNonposRoots (C c) := ⟨Splits.C c, by simp⟩

/-- Negating a polynomial preserves `IsNonposRoots`. -/
lemma isNonposRoots_neg {p : ℝ[X]} (hp : IsNonposRoots p) : IsNonposRoots (-p) :=
  ⟨hp.splits.neg, by simpa using hp.2⟩

/-- Products of polynomials with nonpositive roots have nonpositive roots. -/
lemma IsNonposRoots.mul {p q : ℝ[X]} (hp : IsNonposRoots p) (hq : IsNonposRoots q) :
    IsNonposRoots (p * q) := by
  by_cases hp0 : p = 0
  · subst hp0; simpa using isNonposRoots_zero
  by_cases hq0 : q = 0
  · subst hq0; simpa using isNonposRoots_zero
  refine ⟨hp.splits.mul hq.splits, fun r hr ↦ ?_⟩
  rw [roots_mul (mul_ne_zero hp0 hq0), Multiset.mem_add] at hr
  exact hr.elim hp.root_le_zero hq.root_le_zero

/-- Powers of a polynomial with nonpositive roots have nonpositive roots. -/
lemma IsNonposRoots.pow {p : ℝ[X]} (hp : IsNonposRoots p) (n : ℕ) :
    IsNonposRoots (p ^ n) := by
  induction n with
  | zero => simpa using isNonposRoots_C 1
  | succ n ih => rw [pow_succ]; exact ih.mul hp

/-- The indeterminate `X` satisfies `IsNonposRoots`. -/
lemma isNonposRoots_X : IsNonposRoots (X : ℝ[X]) :=
  ⟨Splits.X, fun r hr ↦ by simp only [roots_X, Multiset.mem_singleton] at hr; linarith⟩

/-- For `0 ≤ c`, the linear polynomial `X + C c` satisfies `IsNonposRoots`. -/
lemma isNonposRoots_X_add_C {c : ℝ} (hc : 0 ≤ c) : IsNonposRoots (X + C c) := by
  refine ⟨Splits.X_add_C c, fun r hr ↦ ?_⟩
  rw [show X + C c = X - C (-c) by simp [sub_eq_add_neg], roots_X_sub_C,
    Multiset.mem_singleton] at hr
  linarith

/-- Rescaling the variable by `0 ≤ a` preserves `IsNonposRoots`. -/
theorem IsNonposRoots.comp_C_mul_X {p : ℝ[X]} (hp : IsNonposRoots p) {a : ℝ} (ha : 0 ≤ a) :
    IsNonposRoots (p.comp (C a * X)) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa using isNonposRoots_C (p.eval 0)
  by_cases hp0 : p = 0
  · subst hp0; simpa using isNonposRoots_zero
  have hdeg : (C a * X).natDegree ≤ 1 := by
    simp [natDegree_C_mul ha_pos.ne']
  have hcomp0 : p.comp (C a * X) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q : ℝ[X] ↦ q.comp (C a⁻¹ * X)) h0
    simp only [zero_comp, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ ha_pos.ne', C_1, one_mul, comp_X] at h1
    exact hp0 h1
  refine ⟨hp.splits.comp_of_natDegree_le_one hdeg, fun r hr ↦ ?_⟩
  have hev : p.eval (a * r) = 0 := by
    simpa [eval_comp] using (mem_roots hcomp0).mp hr
  have har : a * r ≤ 0 := hp.root_le_zero ((mem_roots hp0).mpr hev)
  exact nonpos_of_mul_nonpos_right har ha_pos

/-- Translating the variable by `0 ≤ t` (`X + C t`) preserves `IsNonposRoots`. -/
theorem IsNonposRoots.comp_X_add_C {p : ℝ[X]} (hp : IsNonposRoots p) {t : ℝ} (ht : 0 ≤ t) :
    IsNonposRoots (p.comp (X + C t)) := by
  by_cases hp0 : p = 0
  · subst hp0; simpa using isNonposRoots_zero
  have hdeg : (X + C t).natDegree ≤ 1 := (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
  have hcomp0 : p.comp (X + C t) ≠ 0 := fun h0 ↦ hp0 <| by
    have h1 := congrArg (fun q : ℝ[X] ↦ q.comp (X - C t)) h0
    simpa only [zero_comp, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X] using h1
  refine ⟨hp.splits.comp_of_natDegree_le_one hdeg, fun r hr ↦ ?_⟩
  have hev : p.eval (r + t) = 0 := by simpa [eval_comp] using (mem_roots hcomp0).mp hr
  linarith [hp.root_le_zero ((mem_roots hp0).mpr hev)]

/-- Any divisor of a nonzero `IsNonposRoots` polynomial is `IsNonposRoots`. -/
theorem IsNonposRoots.of_dvd {p q : ℝ[X]} (hq : IsNonposRoots q) (hq0 : q ≠ 0)
    (hdp : p ∣ q) : IsNonposRoots p := by
  have hp0 : p ≠ 0 := fun h0 ↦ hq0 (by rcases hdp with ⟨k, rfl⟩; simp [h0])
  refine ⟨hq.splits.of_dvd hq0 hdp, fun r hr ↦ hq.root_le_zero ((mem_roots hq0).mpr ?_)⟩
  rcases hdp with ⟨k, rfl⟩
  rw [IsRoot.def, eval_mul, (mem_roots hp0).mp hr, zero_mul]

/-- `p.comp (-X)` has nonpositive roots if and only if `p` splits over `ℝ` with all roots
nonnegative. -/
theorem isNonposRoots_comp_neg_iff (p : ℝ[X]) :
    IsNonposRoots (p.comp (-X)) ↔ p.Splits ∧ ∀ r ∈ p.roots, 0 ≤ r := by
  have hdeg : (-X : ℝ[X]).natDegree = 1 := by simp
  have hsp : (p.comp (-X)).Splits ↔ p.Splits :=
    (splits_iff_comp_splits_of_natDegree_eq_one hdeg).symm
  by_cases hp0 : p = 0
  · subst hp0; simp [isNonposRoots_zero]
  have hneg0 : p.comp (-X) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun q : ℝ[X] ↦ q.comp (-X)) h0
    simp only [zero_comp, comp_assoc, neg_comp, X_comp, neg_neg, comp_X] at h1
    exact hp0 h1
  rw [isNonposRoots_iff, hsp]
  refine and_congr_right fun _ ↦ ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
  · have hev : (p.comp (-X)).eval (-r) = 0 := by
      simpa [eval_comp] using (mem_roots hp0).mp hr
    linarith [h (-r) ((mem_roots hneg0).mpr hev)]
  · have hev : p.eval (-r) = 0 := by
      simpa [eval_comp] using (mem_roots hneg0).mp hr
    linarith [h (-r) ((mem_roots hp0).mpr hev)]

/-- A nonzero real polynomial splits over `ℝ` if and only if all of its complex roots are real. -/
theorem splits_iff_aeval_im_eq_zero {p : ℝ[X]} (hp0 : p ≠ 0) :
    p.Splits ↔ ∀ z : ℂ, aeval z p = 0 → z.im = 0 := by
  refine ⟨fun hp z hz ↦ ?_, fun h ↦ ?_⟩
  · rw [hp.eq_prod_roots, map_mul, aeval_C, map_multiset_prod, Multiset.map_map] at hz
    have hlead : ((algebraMap ℝ ℂ) p.leadingCoeff) ≠ 0 := by
      rw [Complex.coe_algebraMap]
      exact Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp0)
    have hprod := (mul_eq_zero.mp hz).resolve_left hlead
    obtain ⟨r, _, hrz⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod)
    simp only [Function.comp_apply, map_sub, aeval_X, aeval_C, sub_eq_zero] at hrz
    rw [hrz, Complex.coe_algebraMap, Complex.ofReal_im]
  · refine Splits.of_splits_algebraMap (A := ℂ) (IsAlgClosed.splits _) fun z hz ↦ ?_
    have him := h z ((mem_rootSet.mp hz).2)
    exact ⟨z.re, Complex.ext rfl (by simp [him])⟩

/-- A splitting real polynomial with nonnegative coefficients has only nonpositive roots. -/
lemma isNonposRoots_of_splits_of_coeff_nonneg {p : ℝ[X]} (hp : p.Splits)
    (hc : ∀ k, 0 ≤ p.coeff k) : IsNonposRoots p := by
  by_cases hp0 : p = 0
  · subst hp0; exact isNonposRoots_zero
  refine ⟨hp, fun r hr ↦ ?_⟩
  by_contra hpos
  push Not at hpos
  linarith [((mem_roots hp0).mp hr).eq_zero, eval_pos_of_coeff_nonneg hp0 hc hpos]

/-- A splitting real polynomial whose coefficients all have the same sign (all `≥ 0` or all `≤ 0`)
satisfies `IsNonposRoots`. -/
theorem isNonposRoots_of_splits_of_coeff_same_sign {p : ℝ[X]} (hp : p.Splits)
    (hc : (∀ k, 0 ≤ p.coeff k) ∨ (∀ k, p.coeff k ≤ 0)) : IsNonposRoots p := by
  rcases hc with hnonneg | hnonpos
  · exact isNonposRoots_of_splits_of_coeff_nonneg hp hnonneg
  · have hneg : IsNonposRoots (-p) :=
      isNonposRoots_of_splits_of_coeff_nonneg hp.neg fun k ↦ by simpa using hnonpos k
    simpa using isNonposRoots_neg hneg

/-- Every `IsNonposRoots` polynomial has coefficients all of the same sign (`∀ k, 0 ≤ p.coeff k`
or `∀ k, p.coeff k ≤ 0`). -/
theorem IsNonposRoots.coeff_same_sign {p : ℝ[X]} (hp : IsNonposRoots p) :
    (∀ k, 0 ≤ p.coeff k) ∨ (∀ k, p.coeff k ≤ 0) := by
  by_cases hp0 : p = 0
  · left; intro k; simp [hp0]
  have hprod : ∀ s : Multiset ℝ, (∀ r ∈ s, r ≤ 0) →
      ∀ k, 0 ≤ (s.map (X - C ·)).prod.coeff k := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty =>
      intro k
      rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
      split_ifs <;> norm_num
    | cons a t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      refine coeff_mul_nonneg (fun k ↦ ?_) (ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr))
      have ha : a ≤ 0 := hs a (Multiset.mem_cons_self a t)
      rw [coeff_sub, coeff_X, coeff_C]
      split_ifs <;> linarith
  have hfac := hp.splits.eq_prod_roots
  have hmonic := hprod p.roots fun r hr ↦ hp.root_le_zero hr
  rcases le_total 0 p.leadingCoeff with hlead | hlead
  · left; intro k
    rw [hfac, coeff_C_mul]
    exact mul_nonneg hlead (hmonic k)
  · right; intro k
    rw [hfac, coeff_C_mul]
    exact mul_nonpos_of_nonpos_of_nonneg hlead (hmonic k)

private lemma hurwitz_aeval_limit_roots {p : ℕ → ℝ[X]} {f : ℂ → ℂ} (hf0 : f ≠ 0)
    (hp : ∀ n, (p n).Splits)
    (hconv : TendstoLocallyUniformlyOn (fun n z ↦ aeval z (p n)) f atTop Set.univ) :
    (∀ z : ℂ, f z = 0 → z.im = 0) ∧
      ((∀ n, PaperLib.Polynomial.IsNonposRoots (p n)) → ∀ z : ℂ, f z = 0 → z.re ≤ 0) := by
  have hne : ¬ ∀ z ∈ (Set.univ : Set ℂ), f z = 0 :=
    fun h ↦ hf0 (_root_.funext fun z ↦ h z (Set.mem_univ z))
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℂ, f x₀ ≠ 0 := by
    by_contra h; push Not at h; exact hf0 (_root_.funext h)
  have hpn0 : ∀ᶠ n in atTop, p n ≠ 0 := by
    have ht := (hconv.tendsto_at (Set.mem_univ x₀)).eventually_ne hx₀
    exact ht.mono fun n hn h0 ↦ hn (by simp [h0])
  have hdiff : ∀ᶠ n in atTop, DifferentiableOn ℂ (fun z ↦ aeval z (p n)) Set.univ :=
    Eventually.of_forall fun n ↦ (p n).differentiable_aeval.differentiableOn
  have him : ∀ z : ℂ, f z = 0 → z.im = 0 := by
    intro z₀ hz₀
    by_contra him0
    have hε : 0 < |z₀.im| := abs_pos.mpr him0
    have hev := TauCeti.hurwitz_eventually_exists_eq_zero isOpen_univ isPreconnected_univ
      hdiff hconv (Set.mem_univ z₀) hz₀ hne hε
    obtain ⟨n, hn0, ⟨z, hz_mem, hzn⟩⟩ := (hpn0.and hev).exists
    have hzim : z.im = 0 := (splits_iff_aeval_im_eq_zero hn0).mp (hp n) z hzn
    have hdist : |z.im - z₀.im| < |z₀.im| := by
      have h1 : |z.im - z₀.im| = |(z - z₀).im| := by simp
      have h2 : |(z - z₀).im| ≤ ‖z - z₀‖ := Complex.abs_im_le_norm (z - z₀)
      have h3 : ‖z - z₀‖ < |z₀.im| := by simpa [Metric.mem_ball, dist_eq_norm] using hz_mem.2
      linarith
    rw [hzim, zero_sub, abs_neg] at hdist
    exact lt_irrefl _ hdist
  refine ⟨him, fun hnonpos z₀ hz₀ ↦ ?_⟩
  by_contra hpos
  push Not at hpos
  have hε : 0 < z₀.re / 2 := half_pos hpos
  have hev := TauCeti.hurwitz_eventually_exists_eq_zero isOpen_univ isPreconnected_univ
    hdiff hconv (Set.mem_univ z₀) hz₀ hne hε
  obtain ⟨n, hn0, ⟨z, hz_mem, hzn⟩⟩ := (hpn0.and hev).exists
  have hzim : z.im = 0 := (splits_iff_aeval_im_eq_zero hn0).mp (hp n) z hzn
  have hreal : (p n).eval z.re = 0 := Complex.ofReal_eq_zero.mp <| by
    have hz_eq : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [hzim])
    rw [← aeval_ofReal_eq, hz_eq, hzn]
  have hle : z.re ≤ 0 := (hnonpos n).root_le_zero ((mem_roots hn0).mpr hreal)
  have hre_dist : |z.re - z₀.re| < z₀.re / 2 := by
    have h1 : |z.re - z₀.re| = |(z - z₀).re| := by simp
    have h2 : |(z - z₀).re| ≤ ‖z - z₀‖ := Complex.abs_re_le_norm (z - z₀)
    have h3 : ‖z - z₀‖ < z₀.re / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz_mem.2
    linarith
  linarith [(abs_lt.mp hre_dist).1]

/-- **Hurwitz limit theorem for splitting polynomials**: if a sequence of splitting real
polynomials converges locally uniformly on `ℂ` to `P`, then `P` splits over `ℝ`. -/
theorem splits_of_tendstoLocallyUniformlyOn {p : ℕ → ℝ[X]} {P : ℝ[X]}
    (hp : ∀ n, (p n).Splits)
    (hconv : TendstoLocallyUniformlyOn (fun n (z : ℂ) ↦ aeval z (p n)) (fun z : ℂ ↦ aeval z P)
      atTop Set.univ) : P.Splits := by
  by_cases hP0 : P = 0
  · subst hP0; exact Splits.zero
  have hfun0 : (fun z : ℂ ↦ aeval z P) ≠ 0 := fun h0 ↦ hP0 <|
    Polynomial.funext fun x : ℝ ↦ by
      have hx := congrFun h0 (x : ℂ)
      rw [aeval_ofReal_eq] at hx
      simpa using Complex.ofReal_eq_zero.mp hx
  exact (splits_iff_aeval_im_eq_zero hP0).mpr (hurwitz_aeval_limit_roots hfun0 hp hconv).1

/-- **Hurwitz limit theorem for nonpositive-rooted polynomials**: if a sequence of `IsNonposRoots`
real polynomials converges locally uniformly on `ℂ` to `P`, then `P` satisfies `IsNonposRoots`. -/
theorem isNonposRoots_of_tendstoLocallyUniformlyOn {p : ℕ → ℝ[X]} {P : ℝ[X]}
    (hp : ∀ n, IsNonposRoots (p n))
    (hconv : TendstoLocallyUniformlyOn (fun n (z : ℂ) ↦ aeval z (p n)) (fun z : ℂ ↦ aeval z P)
      atTop Set.univ) : IsNonposRoots P := by
  have hsp : P.Splits := splits_of_tendstoLocallyUniformlyOn (fun n ↦ (hp n).splits) hconv
  by_cases hP0 : P = 0
  · subst hP0; exact isNonposRoots_zero
  have hfun0 : (fun z : ℂ ↦ aeval z P) ≠ 0 := fun h0 ↦ hP0 <|
    Polynomial.funext fun x : ℝ ↦ by
      have hx := congrFun h0 (x : ℂ)
      rw [aeval_ofReal_eq] at hx
      simpa using Complex.ofReal_eq_zero.mp hx
  refine ⟨hsp, fun r hr ↦ ?_⟩
  have hzr : aeval (r : ℂ) P = 0 := by
    rw [aeval_ofReal_eq, (mem_roots hP0).mp hr, Complex.ofReal_zero]
  have hle := (hurwitz_aeval_limit_roots hfun0 (fun n ↦ (hp n).splits) hconv).2 hp (r : ℂ) hzr
  simpa using hle

/-- **Laguerre's inequality for splitting polynomials**: for every splitting real polynomial `p`
and `x : ℝ`, `(p'(x))^2 - p(x) p''(x) ≥ 0`. -/
theorem Splits.laguerre_ineq {p : ℝ[X]} (hp : p.Splits) (x : ℝ) :
    0 ≤ (p.derivative.eval x) ^ 2 - p.eval x * p.derivative.derivative.eval x := by
  have hprod : ∀ s : Multiset ℝ,
      0 ≤ ((s.map (X - C ·)).prod.derivative.eval x) ^ 2 -
        (s.map (X - C ·)).prod.eval x *
          (s.map (X - C ·)).prod.derivative.derivative.eval x := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r t ih =>
      set g := (t.map (X - C ·)).prod
      set q := (X - C r) * g
      have hq_eq : q = ((r ::ₘ t).map (X - C ·)).prod := by
        rw [Multiset.map_cons, Multiset.prod_cons]
      have hd1 : q.derivative = g + (X - C r) * g.derivative := by
        simp [q, derivative_mul, derivative_sub]
      have hd2 : q.derivative.derivative =
          2 * g.derivative + (X - C r) * g.derivative.derivative := by
        rw [hd1, derivative_add, derivative_mul, derivative_sub, derivative_X, derivative_C,
          sub_zero, one_mul]
        ring
      have hid : (q.derivative.eval x) ^ 2 - q.eval x * q.derivative.derivative.eval x =
          (g.eval x) ^ 2 + (x - r) ^ 2 *
            ((g.derivative.eval x) ^ 2 - g.eval x * g.derivative.derivative.eval x) := by
        rw [hd2]
        simp only [q, hd1, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_ofNat]
        ring
      rw [← hq_eq, hid]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ih)
  rw [hp.eq_prod_roots]
  set m := (p.roots.map (X - C ·)).prod
  have hd1 : (C p.leadingCoeff * m).derivative = C p.leadingCoeff * m.derivative := by
    simp
  have hd2 : (C p.leadingCoeff * m).derivative.derivative =
      C p.leadingCoeff * m.derivative.derivative := by
    rw [hd1, derivative_C_mul]
  have hsq : ((C p.leadingCoeff * m).derivative.eval x) ^ 2 -
      (C p.leadingCoeff * m).eval x * (C p.leadingCoeff * m).derivative.derivative.eval x =
      p.leadingCoeff ^ 2 *
        ((m.derivative.eval x) ^ 2 - m.eval x * m.derivative.derivative.eval x) := by
    rw [hd2, hd1]
    simp only [eval_mul, eval_C]
    ring
  rw [hsq]
  exact mul_nonneg (sq_nonneg _) (hprod p.roots)

end NonposRoots

end PaperLib.Polynomial

/-! ### 3. The Laguerre–Pólya classes -/

namespace PaperLib.Complex

open _root_.Complex

section LaguerrePolyaDefs

/-- A function `f : ℂ → ℂ` belongs to the **Laguerre–Pólya class** $\mathcal{LP}$ if it is
real-entire and is the locally uniform limit on `ℂ` of a sequence of real polynomials splitting over
`ℝ`. -/
def IsLaguerrePolya (f : ℂ → ℂ) : Prop :=
  IsRealEntire f ∧ ∃ p : ℕ → ℝ[X], (∀ n, (p n).Splits) ∧
    TendstoLocallyUniformlyOn (fun n z ↦ Polynomial.aeval z (p n)) f atTop Set.univ

lemma isLaguerrePolya_def (f : ℂ → ℂ) :
    IsLaguerrePolya f = (IsRealEntire f ∧ ∃ p : ℕ → ℝ[X], (∀ n, (p n).Splits) ∧
      TendstoLocallyUniformlyOn (fun n z ↦ Polynomial.aeval z (p n)) f atTop Set.univ) := by rfl

@[grind =]
lemma isLaguerrePolya_iff (f : ℂ → ℂ) :
    IsLaguerrePolya f ↔ IsRealEntire f ∧ ∃ p : ℕ → ℝ[X], (∀ n, (p n).Splits) ∧
      TendstoLocallyUniformlyOn (fun n z ↦ Polynomial.aeval z (p n)) f atTop Set.univ := Iff.rfl

/-- A function `f : ℂ → ℂ` belongs to the **nonpositive-rooted Laguerre–Pólya class**
$\mathcal{LP}_{\mathrm{I}}^-$ if it is real-entire and is the locally uniform limit on `ℂ` of a
sequence of real polynomials satisfying `PaperLib.Polynomial.IsNonposRoots`. -/
def IsLaguerrePolyaINeg (f : ℂ → ℂ) : Prop :=
  IsRealEntire f ∧ ∃ p : ℕ → ℝ[X], (∀ n, PaperLib.Polynomial.IsNonposRoots (p n)) ∧
    TendstoLocallyUniformlyOn (fun n z ↦ Polynomial.aeval z (p n)) f atTop Set.univ

lemma isLaguerrePolyaINeg_def (f : ℂ → ℂ) :
    IsLaguerrePolyaINeg f = (IsRealEntire f ∧ ∃ p : ℕ → ℝ[X],
      (∀ n, PaperLib.Polynomial.IsNonposRoots (p n)) ∧
      TendstoLocallyUniformlyOn (fun n z ↦ Polynomial.aeval z (p n)) f atTop Set.univ) := by rfl

@[grind =]
lemma isLaguerrePolyaINeg_iff (f : ℂ → ℂ) :
    IsLaguerrePolyaINeg f ↔ IsRealEntire f ∧ ∃ p : ℕ → ℝ[X],
      (∀ n, PaperLib.Polynomial.IsNonposRoots (p n)) ∧
      TendstoLocallyUniformlyOn (fun n z ↦ Polynomial.aeval z (p n)) f atTop Set.univ := Iff.rfl

/-- A function `f : ℂ → ℂ` belongs to the **one-sided Laguerre–Pólya class**
$\mathcal{LP}_{\mathrm{I}}$ if either `f` or `z ↦ f (-z)` belongs to
$\mathcal{LP}_{\mathrm{I}}^-$. -/
def IsLaguerrePolyaI (f : ℂ → ℂ) : Prop :=
  IsLaguerrePolyaINeg f ∨ IsLaguerrePolyaINeg (fun z ↦ f (-z))

lemma isLaguerrePolyaI_def (f : ℂ → ℂ) :
    IsLaguerrePolyaI f = (IsLaguerrePolyaINeg f ∨ IsLaguerrePolyaINeg (fun z ↦ f (-z))) := by rfl

@[simp, grind =]
lemma isLaguerrePolyaI_iff (f : ℂ → ℂ) :
    IsLaguerrePolyaI f ↔ IsLaguerrePolyaINeg f ∨ IsLaguerrePolyaINeg (fun z ↦ f (-z)) := Iff.rfl

/-- Locally uniform convergence on `Set.univ` in `ℂ` is equivalent to uniform convergence on every
compact subset of `ℂ`. -/
lemma tendstoLocallyUniformlyOn_univ_iff_forall_isCompact {ι : Type*} {p : Filter ι}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} :
    TendstoLocallyUniformlyOn F f p Set.univ ↔
      ∀ K : Set ℂ, IsCompact K → TendstoUniformlyOn F f p K := by
  simp [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]

/-- Characterization of `IsLaguerrePolya` via uniform convergence on all compact subsets of
`ℂ`. -/
theorem isLaguerrePolya_iff_forall_isCompact (f : ℂ → ℂ) :
    IsLaguerrePolya f ↔ IsRealEntire f ∧ ∃ p : ℕ → ℝ[X], (∀ n, (p n).Splits) ∧
      ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn (fun n z ↦ Polynomial.aeval z (p n)) f atTop K := by
  simp [isLaguerrePolya_iff, tendstoLocallyUniformlyOn_univ_iff_forall_isCompact]

/-- Characterization of `IsLaguerrePolyaINeg` via uniform convergence on all compact subsets
of `ℂ`. -/
theorem isLaguerrePolyaINeg_iff_forall_isCompact (f : ℂ → ℂ) :
    IsLaguerrePolyaINeg f ↔ IsRealEntire f ∧ ∃ p : ℕ → ℝ[X],
      (∀ n, PaperLib.Polynomial.IsNonposRoots (p n)) ∧
      ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn (fun n z ↦ Polynomial.aeval z (p n)) f atTop K := by
  simp [isLaguerrePolyaINeg_iff, tendstoLocallyUniformlyOn_univ_iff_forall_isCompact]

/-- Every function in `PaperLib.Complex.IsLaguerrePolya` is real-entire. -/
lemma IsLaguerrePolya.isRealEntire {f : ℂ → ℂ} (hf : IsLaguerrePolya f) : IsRealEntire f := hf.1

/-- Every function in `PaperLib.Complex.IsLaguerrePolyaINeg` is real-entire. -/
lemma IsLaguerrePolyaINeg.isRealEntire {f : ℂ → ℂ} (hf : IsLaguerrePolyaINeg f) :
    IsRealEntire f := hf.1

/-- Every function in `IsLaguerrePolyaINeg` belongs to `IsLaguerrePolya`. -/
lemma IsLaguerrePolyaINeg.isLaguerrePolya {f : ℂ → ℂ} (hf : IsLaguerrePolyaINeg f) :
    IsLaguerrePolya f := by
  rcases hf with ⟨hre, p, hp, hconv⟩
  exact ⟨hre, p, fun n ↦ (hp n).splits, hconv⟩

/-- Every function in `IsLaguerrePolyaINeg` belongs to `IsLaguerrePolyaI`. -/
lemma IsLaguerrePolyaINeg.isLaguerrePolyaI {f : ℂ → ℂ} (hf : IsLaguerrePolyaINeg f) :
    IsLaguerrePolyaI f := Or.inl hf

/-- Negating the argument preserves `PaperLib.Complex.IsLaguerrePolya`. -/
theorem IsLaguerrePolya.comp_neg {f : ℂ → ℂ} (hf : IsLaguerrePolya f) :
    IsLaguerrePolya (fun z ↦ f (-z)) := by
  rcases hf with ⟨hre, p, hp, hconv⟩
  refine ⟨hre.comp_neg, fun n ↦ (p n).comp (-Polynomial.X), fun n ↦ (hp n).comp_neg_X, ?_⟩
  simpa [Function.comp_def, Polynomial.aeval_comp] using
    hconv.comp (fun z : ℂ ↦ -z) (Set.mapsTo_univ _ _) continuousOn_neg

/-- Every function in `IsLaguerrePolyaI` belongs to `IsLaguerrePolya`. -/
lemma IsLaguerrePolyaI.isLaguerrePolya {f : ℂ → ℂ} (hf : IsLaguerrePolyaI f) :
    IsLaguerrePolya f := by
  rcases hf with h | h
  · exact h.isLaguerrePolya
  · simpa using h.isLaguerrePolya.comp_neg

/-- Every function in `PaperLib.Complex.IsLaguerrePolyaI` is real-entire. -/
lemma IsLaguerrePolyaI.isRealEntire {f : ℂ → ℂ} (hf : IsLaguerrePolyaI f) : IsRealEntire f :=
  hf.isLaguerrePolya.isRealEntire

/-- Negating the argument preserves `PaperLib.Complex.IsLaguerrePolyaI`. -/
lemma IsLaguerrePolyaI.comp_neg {f : ℂ → ℂ} (hf : IsLaguerrePolyaI f) :
    IsLaguerrePolyaI (fun z ↦ f (-z)) := by
  rcases hf with h | h
  · exact Or.inr (by simpa using h)
  · exact Or.inl h

/-- Characterization of `IsLaguerrePolyaI` via locally uniform approximation by a single
sequence of splitting real polynomials each having all roots `≤ 0` or all roots `≥ 0`. -/
theorem isLaguerrePolyaI_iff_exists_poly (f : ℂ → ℂ) :
    IsLaguerrePolyaI f ↔
      IsRealEntire f ∧ ∃ p : ℕ → ℝ[X],
        (∀ n, (p n).Splits ∧ ((∀ r ∈ (p n).roots, r ≤ 0) ∨ (∀ r ∈ (p n).roots, 0 ≤ r))) ∧
        TendstoLocallyUniformlyOn (fun n z ↦ Polynomial.aeval z (p n)) f atTop Set.univ := by
  refine ⟨fun hf ↦ ?_, fun ⟨hre, p, hp, hconv⟩ ↦ ?_⟩
  · rcases hf with ⟨hre, p, hp, hconv⟩ | ⟨hre_neg, p, hp, hconv⟩
    · exact ⟨hre, p, fun n ↦ ⟨(hp n).splits, Or.inl fun r hr ↦ (hp n).root_le_zero hr⟩, hconv⟩
    · refine ⟨by simpa using hre_neg.comp_neg, fun n ↦ (p n).comp (-Polynomial.X),
        fun n ↦ ⟨(hp n).splits.comp_neg_X, Or.inr ?_⟩, ?_⟩
      · have hnp : PaperLib.Polynomial.IsNonposRoots
            (((p n).comp (-Polynomial.X)).comp (-Polynomial.X)) := by
          simpa [Polynomial.comp_assoc] using hp n
        exact ((PaperLib.Polynomial.isNonposRoots_comp_neg_iff _).mp hnp).2
      · simpa [Function.comp_def, Polynomial.aeval_comp] using
          hconv.comp (fun z : ℂ ↦ -z) (Set.mapsTo_univ _ Set.univ) continuousOn_neg
  · have hfreq : (∃ᶠ n in atTop, ∀ r ∈ (p n).roots, r ≤ 0) ∨
        (∃ᶠ n in atTop, ∀ r ∈ (p n).roots, 0 ≤ r) := by
      by_cases h1 : ∃ᶠ n in atTop, ∀ r ∈ (p n).roots, r ≤ 0
      · exact Or.inl h1
      · rw [not_frequently] at h1
        exact Or.inr ((h1.mono fun n hn ↦ (hp n).2.resolve_left hn).frequently)
    have hsub {φ : ℕ → ℕ} (hφ : StrictMono φ) :
        TendstoLocallyUniformlyOn (fun k z ↦ Polynomial.aeval z (p (φ k))) f atTop Set.univ := by
      rw [isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto] at hconv ⊢
      exact fun x hx ↦ (hconv x hx).comp (hφ.tendsto_atTop.prodMap tendsto_id)
    rcases hfreq with h1 | h2
    · obtain ⟨φ, hφ_mono, hφ⟩ := extraction_of_frequently_atTop h1
      exact Or.inl ⟨hre, fun k ↦ p (φ k), fun k ↦ ⟨(hp (φ k)).1, hφ k⟩, hsub hφ_mono⟩
    · obtain ⟨φ, hφ_mono, hφ⟩ := extraction_of_frequently_atTop h2
      refine Or.inr ⟨hre.comp_neg, fun k ↦ (p (φ k)).comp (-Polynomial.X), fun k ↦
        (PaperLib.Polynomial.isNonposRoots_comp_neg_iff _).mpr ⟨(hp (φ k)).1, hφ k⟩, ?_⟩
      simpa [Function.comp_def, Polynomial.aeval_comp] using
        (hsub hφ_mono).comp (fun z : ℂ ↦ -z) (Set.mapsTo_univ _ Set.univ) continuousOn_neg

end LaguerrePolyaDefs

section DiagonalAndClosure

private lemma exists_polySeq_of_tendstoLocallyUniformlyOn {P : ℝ[X] → Prop}
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ n, ∃ p : ℕ → ℝ[X], (∀ m, P (p m)) ∧
      TendstoLocallyUniformlyOn (fun m z ↦ Polynomial.aeval z (p m)) (F n) atTop Set.univ)
    (hconv : TendstoLocallyUniformlyOn F f atTop Set.univ) :
    ∃ q : ℕ → ℝ[X], (∀ k, P (q k)) ∧
      TendstoLocallyUniformlyOn (fun k z ↦ Polynomial.aeval z (q k)) f atTop Set.univ := by
  choose p hp_pred hp_conv using hF
  have hstep : ∀ k : ℕ, ∃ n m : ℕ,
      ∀ z ∈ Metric.closedBall (0 : ℂ) k,
        dist (f z) (Polynomial.aeval z (p n m)) < 1 / ((k : ℝ) + 1) := by
    intro k
    have hcK : IsCompact (Metric.closedBall (0 : ℂ) k) := isCompact_closedBall (0 : ℂ) k
    have hε : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) := by positivity
    have hF_unif := (tendstoLocallyUniformlyOn_univ_iff_forall_isCompact.mp hconv) _ hcK
    obtain ⟨n, hn⟩ := ((Metric.tendstoUniformlyOn_iff.mp hF_unif) _ hε).exists
    have hp_unif := (tendstoLocallyUniformlyOn_univ_iff_forall_isCompact.mp (hp_conv n)) _ hcK
    obtain ⟨m, hm⟩ := ((Metric.tendstoUniformlyOn_iff.mp hp_unif) _ hε).exists
    refine ⟨n, m, fun z hz ↦ ?_⟩
    calc
      dist (f z) (Polynomial.aeval z (p n m))
        ≤ dist (f z) (F n z) + dist (F n z) (Polynomial.aeval z (p n m)) := dist_triangle _ _ _
      _ < 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) := add_lt_add (hn z hz) (hm z hz)
      _ = 1 / ((k : ℝ) + 1) := by field_simp; ring
  choose n m hnm using hstep
  refine ⟨fun k ↦ p (n k) (m k), fun k ↦ hp_pred (n k) (m k), ?_⟩
  rw [tendstoLocallyUniformlyOn_univ_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hKR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge R
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt hε
  refine eventually_atTop.mpr ⟨max N₁ N₂, fun k hk z hz ↦ ?_⟩
  have hk1 : N₁ ≤ k := (le_max_left _ _).trans hk
  have hk2 : N₂ ≤ k := (le_max_right _ _).trans hk
  have hz_ball : z ∈ Metric.closedBall (0 : ℂ) k :=
    Metric.closedBall_subset_closedBall (hN₁.trans (Nat.cast_le.mpr hk1)) (hKR hz)
  calc
    dist (f z) (Polynomial.aeval z (p (n k) (m k)))
      < 1 / ((k : ℝ) + 1) := hnm k z hz_ball
    _ ≤ 1 / ((N₂ : ℝ) + 1) := by
      gcongr
    _ < ε := hN₂

/-- **Diagonal closure of $\mathcal{LP}$**: a locally uniform limit on `ℂ` of functions in
`PaperLib.Complex.IsLaguerrePolya` belongs to `PaperLib.Complex.IsLaguerrePolya`. -/
theorem IsLaguerrePolya.of_tendstoLocallyUniformlyOn {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ n, IsLaguerrePolya (F n))
    (hconv : TendstoLocallyUniformlyOn F f atTop Set.univ) : IsLaguerrePolya f :=
  ⟨IsRealEntire.of_tendstoLocallyUniformlyOn (fun n ↦ (hF n).isRealEntire) hconv,
    exists_polySeq_of_tendstoLocallyUniformlyOn (fun n ↦ (hF n).2) hconv⟩

/-- **Diagonal closure of $\mathcal{LP}_{\mathrm{I}}^-$**: a locally uniform limit on `ℂ` of
functions in `IsLaguerrePolyaINeg` belongs to `IsLaguerrePolyaINeg`. -/
theorem IsLaguerrePolyaINeg.of_tendstoLocallyUniformlyOn {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ n, IsLaguerrePolyaINeg (F n))
    (hconv : TendstoLocallyUniformlyOn F f atTop Set.univ) : IsLaguerrePolyaINeg f :=
  ⟨IsRealEntire.of_tendstoLocallyUniformlyOn (fun n ↦ (hF n).isRealEntire) hconv,
    exists_polySeq_of_tendstoLocallyUniformlyOn (fun n ↦ (hF n).2) hconv⟩

/-- **Diagonal closure of $\mathcal{LP}_{\mathrm{I}}$**: a locally uniform limit on `ℂ` of
functions in `PaperLib.Complex.IsLaguerrePolyaI` belongs to `PaperLib.Complex.IsLaguerrePolyaI`. -/
theorem IsLaguerrePolyaI.of_tendstoLocallyUniformlyOn {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ n, IsLaguerrePolyaI (F n))
    (hconv : TendstoLocallyUniformlyOn F f atTop Set.univ) : IsLaguerrePolyaI f := by
  have hfreq : (∃ᶠ n in atTop, IsLaguerrePolyaINeg (F n)) ∨
      (∃ᶠ n in atTop, IsLaguerrePolyaINeg (fun z ↦ F n (-z))) := by
    by_cases h1 : ∃ᶠ n in atTop, IsLaguerrePolyaINeg (F n)
    · exact Or.inl h1
    · right
      rw [not_frequently] at h1
      exact (h1.mono fun n hn ↦ (hF n).resolve_left hn).frequently
  rcases hfreq with h1 | h2
  · obtain ⟨φ, hφ_mono, hφ⟩ := extraction_of_frequently_atTop h1
    have hconv' : TendstoLocallyUniformlyOn (fun k ↦ F (φ k)) f atTop Set.univ := by
      rw [isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto] at hconv ⊢
      intro x hx
      exact (hconv x hx).comp (hφ_mono.tendsto_atTop.prodMap tendsto_id)
    exact Or.inl (IsLaguerrePolyaINeg.of_tendstoLocallyUniformlyOn hφ hconv')
  · obtain ⟨φ, hφ_mono, hφ⟩ := extraction_of_frequently_atTop h2
    have hconv_neg : TendstoLocallyUniformlyOn (fun k z ↦ F (φ k) (-z))
        (fun z ↦ f (-z)) atTop Set.univ := by
      have hsub : TendstoLocallyUniformlyOn (fun k ↦ F (φ k)) f atTop Set.univ := by
        rw [isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto] at hconv ⊢
        intro x hx
        exact (hconv x hx).comp (hφ_mono.tendsto_atTop.prodMap tendsto_id)
      simpa [Function.comp_def] using
        hsub.comp (fun z : ℂ ↦ -z) (Set.mapsTo_univ _ Set.univ) continuousOn_neg
    exact Or.inr (IsLaguerrePolyaINeg.of_tendstoLocallyUniformlyOn hφ hconv_neg)

private lemma tendstoLocallyUniformlyOn_const_seq {f : ℂ → ℂ} :
    TendstoLocallyUniformlyOn (fun _ : ℕ ↦ f) f atTop Set.univ :=
  fun _ hu _ _ ↦ ⟨Set.univ, self_mem_nhdsWithin, Eventually.of_forall fun _ _ _ ↦
    refl_mem_uniformity hu⟩

/-- The zero function belongs to `PaperLib.Complex.IsLaguerrePolyaINeg`. -/
lemma isLaguerrePolyaINeg_zero : IsLaguerrePolyaINeg (0 : ℂ → ℂ) :=
  ⟨isRealEntire_zero, fun _ ↦ 0, fun _ ↦ PaperLib.Polynomial.isNonposRoots_zero,
    (tendstoLocallyUniformlyOn_const_seq (f := (0 : ℂ → ℂ))).congr fun _ _ _ ↦ by simp⟩

/-- The zero function belongs to `PaperLib.Complex.IsLaguerrePolya`. -/
lemma isLaguerrePolya_zero : IsLaguerrePolya (0 : ℂ → ℂ) :=
  isLaguerrePolyaINeg_zero.isLaguerrePolya

/-- The zero function belongs to `PaperLib.Complex.IsLaguerrePolyaI`. -/
lemma isLaguerrePolyaI_zero : IsLaguerrePolyaI (0 : ℂ → ℂ) :=
  isLaguerrePolyaINeg_zero.isLaguerrePolyaI

/-- Every real constant function belongs to `PaperLib.Complex.IsLaguerrePolyaINeg`. -/
lemma isLaguerrePolyaINeg_const_ofReal (c : ℝ) : IsLaguerrePolyaINeg (fun _ ↦ (c : ℂ)) :=
  ⟨isRealEntire_const_ofReal c, fun _ ↦ Polynomial.C c,
    fun _ ↦ PaperLib.Polynomial.isNonposRoots_C c, by
    simpa [Polynomial.aeval_C] using tendstoLocallyUniformlyOn_const_seq (f := fun _ : ℂ ↦ (c : ℂ))⟩

/-- Every real constant function belongs to `PaperLib.Complex.IsLaguerrePolya`. -/
lemma isLaguerrePolya_const_ofReal (c : ℝ) : IsLaguerrePolya (fun _ ↦ (c : ℂ)) :=
  (isLaguerrePolyaINeg_const_ofReal c).isLaguerrePolya

/-- Every real constant function belongs to `PaperLib.Complex.IsLaguerrePolyaI`. -/
lemma isLaguerrePolyaI_const_ofReal (c : ℝ) : IsLaguerrePolyaI (fun _ ↦ (c : ℂ)) :=
  (isLaguerrePolyaINeg_const_ofReal c).isLaguerrePolyaI

/-- Scaling by a real constant preserves `PaperLib.Complex.IsLaguerrePolya`. -/
theorem IsLaguerrePolya.smul_real {f : ℂ → ℂ} (hf : IsLaguerrePolya f) (c : ℝ) :
    IsLaguerrePolya (fun z ↦ (c : ℂ) * f z) := by
  rcases hf with ⟨hre, p, hp, hconv⟩
  refine ⟨hre.smul_real c, fun n ↦ Polynomial.C c * p n, fun n ↦ (hp n).C_mul c, ?_⟩
  have hmul := (uniformContinuous_const_smul (c : ℂ)).comp_tendstoLocallyUniformlyOn hconv
  simpa [Function.comp_def, map_mul, Polynomial.aeval_C, smul_eq_mul] using hmul

/-- Scaling by a real constant preserves `PaperLib.Complex.IsLaguerrePolyaINeg`. -/
theorem IsLaguerrePolyaINeg.smul_real {f : ℂ → ℂ} (hf : IsLaguerrePolyaINeg f) (c : ℝ) :
    IsLaguerrePolyaINeg (fun z ↦ (c : ℂ) * f z) := by
  rcases hf with ⟨hre, p, hp, hconv⟩
  refine ⟨hre.smul_real c, fun n ↦ Polynomial.C c * p n,
    fun n ↦ (PaperLib.Polynomial.isNonposRoots_C c).mul (hp n), ?_⟩
  have hmul := (uniformContinuous_const_smul (c : ℂ)).comp_tendstoLocallyUniformlyOn hconv
  simpa [Function.comp_def, map_mul, Polynomial.aeval_C, smul_eq_mul] using hmul

/-- Scaling by a real constant preserves `PaperLib.Complex.IsLaguerrePolyaI`. -/
theorem IsLaguerrePolyaI.smul_real {f : ℂ → ℂ} (hf : IsLaguerrePolyaI f) (c : ℝ) :
    IsLaguerrePolyaI (fun z ↦ (c : ℂ) * f z) := by
  rcases hf with h | h
  · exact Or.inl (h.smul_real c)
  · exact Or.inr (h.smul_real c)

/-- Products of functions in `IsLaguerrePolya` belong to `IsLaguerrePolya`. -/
theorem IsLaguerrePolya.mul {f g : ℂ → ℂ} (hf : IsLaguerrePolya f) (hg : IsLaguerrePolya g) :
    IsLaguerrePolya (fun z ↦ f z * g z) := by
  rcases hf with ⟨hre_f, p, hp, hconv_f⟩
  rcases hg with ⟨hre_g, q, hq, hconv_g⟩
  refine ⟨hre_f.mul hre_g, fun n ↦ p n * q n, fun n ↦ (hp n).mul (hq n), ?_⟩
  simpa [map_mul] using
    hconv_f.fun_mul₀ hconv_g hre_f.continuous.continuousOn hre_g.continuous.continuousOn

/-- Products of functions in `PaperLib.Complex.IsLaguerrePolyaINeg` belong to
`PaperLib.Complex.IsLaguerrePolyaINeg`. -/
theorem IsLaguerrePolyaINeg.mul {f g : ℂ → ℂ} (hf : IsLaguerrePolyaINeg f)
    (hg : IsLaguerrePolyaINeg g) : IsLaguerrePolyaINeg (fun z ↦ f z * g z) := by
  rcases hf with ⟨hre_f, p, hp, hconv_f⟩
  rcases hg with ⟨hre_g, q, hq, hconv_g⟩
  refine ⟨hre_f.mul hre_g, fun n ↦ p n * q n, fun n ↦ (hp n).mul (hq n), ?_⟩
  simpa [map_mul] using
    hconv_f.fun_mul₀ hconv_g hre_f.continuous.continuousOn hre_g.continuous.continuousOn

/-- Real linear rescaling `z ↦ f ((a : ℂ) * z)` preserves `IsLaguerrePolya` for every
`a : ℝ`. -/
theorem IsLaguerrePolya.comp_real_mul {f : ℂ → ℂ} (hf : IsLaguerrePolya f) (a : ℝ) :
    IsLaguerrePolya (fun z ↦ f ((a : ℂ) * z)) := by
  rcases hf with ⟨hre, p, hp, hconv⟩
  have hdeg : (Polynomial.C a * Polynomial.X).natDegree ≤ 1 := by
    by_cases ha0 : a = 0
    · simp [ha0]
    · simp [Polynomial.natDegree_C_mul ha0]
  refine ⟨hre.comp_ofReal_mul a, fun n ↦ (p n).comp (Polynomial.C a * Polynomial.X),
    fun n ↦ (hp n).comp_of_natDegree_le_one hdeg, ?_⟩
  have hcomp := hconv.comp (fun z : ℂ ↦ (a : ℂ) * z) (Set.mapsTo_univ _ Set.univ)
    (continuous_const.mul continuous_id).continuousOn
  simpa [Function.comp_def, Polynomial.aeval_comp] using hcomp

/-- Nonnegative real rescaling `z ↦ f ((a : ℂ) * z)` preserves `IsLaguerrePolyaINeg`. -/
theorem IsLaguerrePolyaINeg.comp_real_mul {f : ℂ → ℂ} (hf : IsLaguerrePolyaINeg f) {a : ℝ}
    (ha : 0 ≤ a) : IsLaguerrePolyaINeg (fun z ↦ f ((a : ℂ) * z)) := by
  rcases hf with ⟨hre, p, hp, hconv⟩
  refine ⟨hre.comp_ofReal_mul a, fun n ↦ (p n).comp (Polynomial.C a * Polynomial.X),
    fun n ↦ (hp n).comp_C_mul_X ha, ?_⟩
  have hcomp := hconv.comp (fun z : ℂ ↦ (a : ℂ) * z) (Set.mapsTo_univ _ Set.univ)
    (continuous_const.mul continuous_id).continuousOn
  simpa [Function.comp_def, Polynomial.aeval_comp] using hcomp

/-- Real linear rescaling `z ↦ f ((a : ℂ) * z)` preserves `IsLaguerrePolyaI` for every
`a : ℝ`. -/
theorem IsLaguerrePolyaI.comp_real_mul {f : ℂ → ℂ} (hf : IsLaguerrePolyaI f) (a : ℝ) :
    IsLaguerrePolyaI (fun z ↦ f ((a : ℂ) * z)) := by
  rcases le_total 0 a with ha | ha
  · rcases hf with h | h
    · exact Or.inl (h.comp_real_mul ha)
    · exact Or.inr (by simpa [mul_neg] using h.comp_real_mul ha)
  · have hna : 0 ≤ -a := neg_nonneg.mpr ha
    rcases hf with h | h
    · exact Or.inr (by simpa [mul_neg, neg_mul] using h.comp_real_mul hna)
    · exact Or.inl (by simpa [neg_mul] using h.comp_real_mul hna)

/-- Real translation `z ↦ f (z + (t : ℂ))` preserves `PaperLib.Complex.IsLaguerrePolya` for every
`t : ℝ`. -/
theorem IsLaguerrePolya.comp_add_real {f : ℂ → ℂ} (hf : IsLaguerrePolya f) (t : ℝ) :
    IsLaguerrePolya (fun z ↦ f (z + (t : ℂ))) := by
  rcases hf with ⟨hre, p, hp, hconv⟩
  have hdeg : (Polynomial.X + Polynomial.C t).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
  refine ⟨hre.comp_add_ofReal t, fun n ↦ (p n).comp (Polynomial.X + Polynomial.C t),
    fun n ↦ (hp n).comp_of_natDegree_le_one hdeg, ?_⟩
  have hcomp := hconv.comp (fun z : ℂ ↦ z + (t : ℂ)) (Set.mapsTo_univ _ Set.univ)
    (continuous_id.add continuous_const).continuousOn
  simpa [Function.comp_def, Polynomial.aeval_comp] using hcomp

/-- Nonnegative real translation `z ↦ f (z + (t : ℂ))` preserves `IsLaguerrePolyaINeg`. -/
theorem IsLaguerrePolyaINeg.comp_add_nonneg {f : ℂ → ℂ} (hf : IsLaguerrePolyaINeg f) {t : ℝ}
    (ht : 0 ≤ t) : IsLaguerrePolyaINeg (fun z ↦ f (z + (t : ℂ))) := by
  rcases hf with ⟨hre, p, hp, hconv⟩
  refine ⟨hre.comp_add_ofReal t, fun n ↦ (p n).comp (Polynomial.X + Polynomial.C t),
    fun n ↦ (hp n).comp_X_add_C ht, ?_⟩
  have hcomp := hconv.comp (fun z : ℂ ↦ z + (t : ℂ)) (Set.mapsTo_univ _ Set.univ)
    (continuous_id.add continuous_const).continuousOn
  simpa [Function.comp_def, Polynomial.aeval_comp] using hcomp

end DiagonalAndClosure

section HurwitzAndTaylor

/-- **Hurwitz zero constraint for $\mathcal{LP}$**: every complex zero of a nonzero function in
`PaperLib.Complex.IsLaguerrePolya` is real (`z.im = 0`). -/
theorem IsLaguerrePolya.im_eq_zero_of_eq_zero {f : ℂ → ℂ} (hf : IsLaguerrePolya f) (hf0 : f ≠ 0)
    {z : ℂ} (hz : f z = 0) : z.im = 0 := by
  rcases hf with ⟨_, p, hp, hconv⟩
  exact (PaperLib.Polynomial.hurwitz_aeval_limit_roots hf0 hp hconv).1 z hz

/-- **Hurwitz zero constraint for $\mathcal{LP}_{\mathrm{I}}^-$**: every complex zero of a
nonzero function in `PaperLib.Complex.IsLaguerrePolyaINeg` has nonpositive real part. -/
theorem IsLaguerrePolyaINeg.re_le_zero_of_eq_zero {f : ℂ → ℂ} (hf : IsLaguerrePolyaINeg f)
    (hf0 : f ≠ 0) {z : ℂ} (hz : f z = 0) : z.re ≤ 0 := by
  rcases hf with ⟨_, p, hp, hconv⟩
  exact (PaperLib.Polynomial.hurwitz_aeval_limit_roots hf0 (fun n ↦ (hp n).splits) hconv).2 hp z hz

/-- **Hurwitz zero constraint for $\mathcal{LP}_{\mathrm{I}}^-$ on `ℝ`**: every real zero of a
nonzero function in `PaperLib.Complex.IsLaguerrePolyaINeg` is nonpositive. -/
lemma IsLaguerrePolyaINeg.le_zero_of_eq_zero {f : ℂ → ℂ} (hf : IsLaguerrePolyaINeg f)
    (hf0 : f ≠ 0) {x : ℝ} (hx : f x = 0) : x ≤ 0 := by
  simpa using hf.re_le_zero_of_eq_zero hf0 hx

/-- **Hurwitz zero dichotomy for $\mathcal{LP}_{\mathrm{I}}$**: every zero of a nonzero function in
`PaperLib.Complex.IsLaguerrePolyaI` is real, and either all zeros are `≤ 0` or all are `≥ 0`. -/
theorem IsLaguerrePolyaI.zeros_nonpos_or_nonneg {f : ℂ → ℂ} (hf : IsLaguerrePolyaI f)
    (hf0 : f ≠ 0) :
    (∀ z : ℂ, f z = 0 → z.im = 0 ∧ z.re ≤ 0) ∨
      (∀ z : ℂ, f z = 0 → z.im = 0 ∧ 0 ≤ z.re) := by
  rcases hf with h | h
  · exact Or.inl fun z hz ↦
      ⟨h.isLaguerrePolya.im_eq_zero_of_eq_zero hf0 hz, h.re_le_zero_of_eq_zero hf0 hz⟩
  · have hf0' : (fun w : ℂ ↦ f (-w)) ≠ 0 := fun h0 ↦ hf0 (_root_.funext fun w ↦ by
      simpa using congrFun h0 (-w))
    exact Or.inr fun z hz ↦ ⟨by
      simpa using h.isLaguerrePolya.im_eq_zero_of_eq_zero hf0' (z := -z) (by simpa using hz),
      by simpa using h.re_le_zero_of_eq_zero hf0' (z := -z) (by simpa using hz)⟩

/-- A real polynomial whose complex evaluation lies in `IsLaguerrePolya` splits over `ℝ`.
-/
theorem IsLaguerrePolya.splits_of_eq_aeval {f : ℂ → ℂ} (hf : IsLaguerrePolya f) {P : ℝ[X]}
    (hP : f = fun z ↦ Polynomial.aeval z P) : P.Splits := by
  rcases hf with ⟨_, p, hp, hconv⟩
  rw [hP] at hconv
  exact PaperLib.Polynomial.splits_of_tendstoLocallyUniformlyOn hp hconv

/-- A real polynomial whose complex evaluation lies in `IsLaguerrePolyaINeg` satisfies
`PaperLib.Polynomial.IsNonposRoots`. -/
theorem IsLaguerrePolyaINeg.isNonposRoots_of_eq_aeval {f : ℂ → ℂ} (hf : IsLaguerrePolyaINeg f)
    {P : ℝ[X]} (hP : f = fun z ↦ Polynomial.aeval z P) : PaperLib.Polynomial.IsNonposRoots P := by
  rcases hf with ⟨_, p, hp, hconv⟩
  rw [hP] at hconv
  exact PaperLib.Polynomial.isNonposRoots_of_tendstoLocallyUniformlyOn hp hconv

private lemma tendstoLocallyUniformlyOn_iteratedDeriv {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n)) (hconv : TendstoLocallyUniformlyOn F f atTop Set.univ)
    (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n ↦ iteratedDeriv k (F n)) (iteratedDeriv k f)
      atTop Set.univ := by
  induction k with
  | zero => simpa using hconv
  | succ k ih =>
    have hF_k : ∀ᶠ n in atTop, DifferentiableOn ℂ (iteratedDeriv k (F n)) Set.univ :=
      Eventually.of_forall fun n ↦ ((hF n).iteratedDeriv k).differentiableOn
    simpa [iteratedDeriv_succ, Function.comp_def] using ih.deriv hF_k isOpen_univ

private lemma iteratedDeriv_aeval_zero (q : ℝ[X]) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ ↦ Polynomial.aeval z q) 0 =
      (k.factorial : ℂ) * ((q.coeff k : ℝ) : ℂ) := by
  have heq : (fun z : ℂ ↦ Polynomial.aeval z q) =
      fun z : ℂ ↦ (q.map (algebraMap ℝ ℂ)).eval z := by
    ext z; rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [heq, Polynomial.iteratedDeriv_eval_zero, Polynomial.coeff_map, Complex.coe_algebraMap]

/-- **Taylor-coefficient sign property of $\mathcal{LP}_{\mathrm{I}}^-$**: for every
`f ∈ IsLaguerrePolyaINeg`, all real Taylor coefficients `(iteratedDeriv k f 0).re` have
the same sign (either all `≥ 0` or all `≤ 0`). -/
theorem IsLaguerrePolyaINeg.iteratedDeriv_zero_re_same_sign {f : ℂ → ℂ}
    (hf : IsLaguerrePolyaINeg f) :
    (∀ k, 0 ≤ (iteratedDeriv k f 0).re) ∨ (∀ k, (iteratedDeriv k f 0).re ≤ 0) := by
  rcases hf with ⟨_, p, hp, hconv⟩
  have hfreq : (∃ᶠ n in atTop, ∀ k, 0 ≤ (p n).coeff k) ∨
      (∃ᶠ n in atTop, ∀ k, (p n).coeff k ≤ 0) := by
    by_cases h1 : ∃ᶠ n in atTop, ∀ k, 0 ≤ (p n).coeff k
    · exact Or.inl h1
    · right
      rw [not_frequently] at h1
      exact (h1.mono fun n hn ↦ (hp n).coeff_same_sign.resolve_left hn).frequently
  have htend : ∀ k : ℕ,
      Tendsto (fun n ↦ (k.factorial : ℝ) * (p n).coeff k) atTop
        (𝓝 (iteratedDeriv k f 0).re) := by
    intro k
    have hdk := tendstoLocallyUniformlyOn_iteratedDeriv (fun n ↦ (p n).differentiable_aeval)
      hconv k
    have h0 := (Complex.continuous_re.tendsto _).comp (hdk.tendsto_at (Set.mem_univ (0 : ℂ)))
    refine h0.congr fun n ↦ ?_
    simp only [Function.comp_apply, iteratedDeriv_aeval_zero]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rcases hfreq with hpos | hneg
  · left; intro k
    exact isClosed_Ici.mem_of_frequently_of_tendsto
      (hpos.mono fun n hn ↦ mul_nonneg (Nat.cast_nonneg _) (hn k)) (htend k)
  · right; intro k
    exact isClosed_Iic.mem_of_frequently_of_tendsto
      (hneg.mono fun n hn ↦ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hn k)) (htend k)

/-- **Laguerre's inequality for $\mathcal{LP}$**: for every `f ∈ IsLaguerrePolya` and
every `x : ℝ`, `(deriv f x).re ^ 2 - (f x).re * (iteratedDeriv 2 f x).re ≥ 0`. -/
theorem IsLaguerrePolya.laguerre_ineq {f : ℂ → ℂ} (hf : IsLaguerrePolya f) (x : ℝ) :
    0 ≤ (deriv f x).re ^ 2 - (f x).re * (iteratedDeriv 2 f x).re := by
  rcases hf with ⟨_, p, hp, hconv⟩
  have hd1 := tendstoLocallyUniformlyOn_iteratedDeriv (fun n ↦ (p n).differentiable_aeval) hconv 1
  have hd2 := tendstoLocallyUniformlyOn_iteratedDeriv (fun n ↦ (p n).differentiable_aeval) hconv 2
  have h0 := (Complex.continuous_re.tendsto _).comp (hconv.tendsto_at (Set.mem_univ (x : ℂ)))
  have h1 := (Complex.continuous_re.tendsto _).comp (hd1.tendsto_at (Set.mem_univ (x : ℂ)))
  have h2 := (Complex.continuous_re.tendsto _).comp (hd2.tendsto_at (Set.mem_univ (x : ℂ)))
  have hcomb : Tendsto (fun n ↦ ((p n).derivative.eval x) ^ 2 -
      (p n).eval x * (p n).derivative.derivative.eval x) atTop
      (𝓝 ((deriv f x).re ^ 2 - (f x).re * (iteratedDeriv 2 f x).re)) := by
    have hlim := ((h1.pow 2).sub (h0.mul h2))
    rw [iteratedDeriv_one] at hlim
    refine hlim.congr fun n ↦ ?_
    have hev (q : ℝ[X]) : (Polynomial.aeval (x : ℂ) q).re = q.eval x := by
      rw [Polynomial.aeval_ofReal_eq, Complex.ofReal_re]
    have hd1_eq : (iteratedDeriv 1 (fun z : ℂ ↦ Polynomial.aeval z (p n)) x).re =
        (p n).derivative.eval x := by
      rw [iteratedDeriv_one, Polynomial.deriv_aeval, hev]
    have hd2_eq : (iteratedDeriv 2 (fun z : ℂ ↦ Polynomial.aeval z (p n)) x).re =
        (p n).derivative.derivative.eval x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun z : ℂ ↦ Polynomial.aeval z (p n)) =
          fun z : ℂ ↦ Polynomial.aeval z (p n).derivative from
            _root_.funext fun z ↦ (p n).deriv_aeval (x := z),
        Polynomial.deriv_aeval, hev]
    simp only [Function.comp_apply, hd1_eq, hd2_eq, hev]
  exact isClosed_Ici.mem_of_frequently_of_tendsto
    (Eventually.of_forall fun n ↦
      PaperLib.Polynomial.Splits.laguerre_ineq (hp n) x).frequently hcomb

end HurwitzAndTaylor

end PaperLib.Complex

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- Complex evaluation of a splitting real polynomial lies in `PaperLib.Complex.IsLaguerrePolya`. -/
lemma isLaguerrePolya_aeval {p : ℝ[X]} (hp : p.Splits) :
    PaperLib.Complex.IsLaguerrePolya (fun z : ℂ ↦ aeval z p) :=
  ⟨isRealEntire_aeval p, fun _ ↦ p, fun _ ↦ hp,
    PaperLib.Complex.tendstoLocallyUniformlyOn_const_seq⟩

/-- Complex evaluation of an `IsNonposRoots` real polynomial lies in
`PaperLib.Complex.IsLaguerrePolyaINeg`. -/
lemma isLaguerrePolyaINeg_aeval {p : ℝ[X]} (hp : IsNonposRoots p) :
    PaperLib.Complex.IsLaguerrePolyaINeg (fun z : ℂ ↦ aeval z p) :=
  ⟨isRealEntire_aeval p, fun _ ↦ p, fun _ ↦ hp,
    PaperLib.Complex.tendstoLocallyUniformlyOn_const_seq⟩

/-- Complex evaluation of a splitting real polynomial with all roots nonnegative lies in
`PaperLib.Complex.IsLaguerrePolyaI`. -/
theorem isLaguerrePolyaI_aeval_of_nonneg_roots {p : ℝ[X]} (hp : p.Splits)
    (hr : ∀ r ∈ p.roots, 0 ≤ r) :
    PaperLib.Complex.IsLaguerrePolyaI (fun z : ℂ ↦ aeval z p) := by
  right
  have hcomp := (isLaguerrePolyaINeg_aeval ((isNonposRoots_comp_neg_iff p).mpr ⟨hp, hr⟩))
  simpa [aeval_comp] using hcomp

end PaperLib.Polynomial

/-! ### 4. Standard benchmarks and witnesses -/

namespace PaperLib.Complex

open _root_.Complex

section Benchmarks

private lemma tendstoLocallyUniformlyOn_one_add_div_pow_exp :
    TendstoLocallyUniformlyOn
      (fun n : ℕ ↦ fun w : ℂ ↦ (1 + w / ((n : ℂ) + 1)) ^ (n + 1))
      Complex.exp atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_univ_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hKR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  set R₀ : ℝ := max R 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hK_R₀ : ∀ w ∈ K, ‖w‖ ≤ R₀ := fun w hw ↦
    (mem_closedBall_zero_iff.mp (hKR hw)).trans (le_max_left R 1)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge R₀
  obtain ⟨N₂, hN₂⟩ :=
    exists_nat_one_div_lt (div_pos hε (mul_pos (Real.exp_pos R₀) (sq_pos_of_pos hR₀_pos)))
  refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn w hw ↦ ?_⟩
  set m : ℕ := n + 1
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hm_ge_R₀ : R₀ ≤ m :=
    hN₁.trans (by exact_mod_cast le_trans (le_max_left _ _) (Nat.le_succ_of_le hn))
  have hw_le : ‖w / (m : ℂ)‖ ≤ R₀ / m := by
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hK_R₀ w hw) hm_pos.le
  have hw_le_one : ‖w / (m : ℂ)‖ ≤ 1 :=
    hw_le.trans ((div_le_one hm_pos).mpr hm_ge_R₀)
  set a : ℂ := Complex.exp (w / m)
  set b : ℂ := 1 + w / m
  have ha_pow : a ^ m = Complex.exp w := by
    dsimp [a]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hm_ne]
  have ha_norm : ‖a‖ ≤ Real.exp (R₀ / m) :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hw_le)
  have hb_norm : ‖b‖ ≤ Real.exp (R₀ / m) := by
    calc
      ‖b‖ ≤ ‖(1 : ℂ)‖ + ‖w / m‖ := norm_add_le _ _
      _ ≤ 1 + R₀ / m := by simpa using hw_le
      _ ≤ Real.exp (R₀ / m) := by linarith [Real.add_one_le_exp (R₀ / m)]
  have hexp_ge_one : 1 ≤ Real.exp (R₀ / m) := Real.one_le_exp (by positivity)
  have hsum_norm : ‖∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i)‖ ≤ m * Real.exp R₀ := by
    calc
      ‖∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i)‖
        ≤ ∑ i ∈ Finset.range m, ‖a‖ ^ i * ‖b‖ ^ (m - 1 - i) := by
          refine (norm_sum_le _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, norm_pow, norm_pow]
      _ ≤ ∑ i ∈ Finset.range m, Real.exp (R₀ / m) ^ i * Real.exp (R₀ / m) ^ (m - 1 - i) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha_norm i)
            (pow_le_pow_left₀ (norm_nonneg _) hb_norm _) (by positivity) (by positivity)
      _ = ∑ _i ∈ Finset.range m, Real.exp (R₀ / m) ^ (m - 1) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have him : i ≤ m - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hi)
          rw [← pow_add, show i + (m - 1 - i) = m - 1 by omega]
      _ ≤ ∑ _i ∈ Finset.range m, Real.exp (R₀ / m) ^ m := by
          refine Finset.sum_le_sum fun _ _ ↦ pow_le_pow_right₀ hexp_ge_one (Nat.pred_le m)
      _ = m * Real.exp R₀ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Real.exp_nat_mul,
            mul_div_cancel₀ _ hm_pos.ne']
  have hab_diff : ‖a - b‖ ≤ (R₀ / m) ^ 2 := by
    have h1 : a - b = Complex.exp (w / m) - 1 - w / m := by dsimp [a, b]; ring
    rw [h1]
    exact (Complex.norm_exp_sub_one_sub_id_le hw_le_one).trans
      (pow_le_pow_left₀ (norm_nonneg _) hw_le 2)
  have hm_gt : (N₂ : ℝ) + 1 ≤ m := by
    exact_mod_cast Nat.succ_le_succ ((le_max_right N₁ N₂).trans hn)
  have hlt : Real.exp R₀ * R₀ ^ 2 / m < ε := by
    have h1 : (1 : ℝ) / m ≤ 1 / ((N₂ : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hm_gt
    have h2 : (1 : ℝ) / m < ε / (Real.exp R₀ * R₀ ^ 2) := lt_of_le_of_lt h1 hN₂
    rw [div_eq_mul_inv, ← one_div, mul_comm]
    exact (lt_div_iff₀ (mul_pos (Real.exp_pos R₀) (sq_pos_of_pos hR₀_pos))).mp h2
  calc
    dist (Complex.exp w) ((1 + w / ((n : ℂ) + 1)) ^ (n + 1))
      = ‖a ^ m - b ^ m‖ := by rw [dist_eq_norm, ha_pow]; push_cast [m, b]; rfl
    _ = ‖(a - b) * ∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i)‖ := by
      rw [mul_comm, geom_sum₂_mul]
    _ = ‖a - b‖ * ‖∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i)‖ := norm_mul _ _
    _ ≤ (R₀ / m) ^ 2 * (m * Real.exp R₀) :=
      mul_le_mul hab_diff hsum_norm (norm_nonneg _) (by positivity)
    _ = Real.exp R₀ * R₀ ^ 2 / m := by
      rw [div_pow, sq, mul_comm (m : ℝ) _]
      field_simp [hm_pos.ne']
    _ < ε := hlt

private lemma splits_one_sub_sq_C_mul_X (c : ℝ) (hc : 0 ≤ c) :
    (1 - Polynomial.C c * Polynomial.X ^ 2 : ℝ[X]).Splits := by
  set s : ℝ := Real.sqrt c
  have hcs : Polynomial.C s ^ 2 = Polynomial.C c := by
    rw [← map_pow, Real.sq_sqrt hc]
  have hfac : (1 - Polynomial.C c * Polynomial.X ^ 2 : ℝ[X]) =
      (1 - Polynomial.C s * Polynomial.X) * (1 + Polynomial.C s * Polynomial.X) := by
    rw [← hcs]; ring
  have hmul : (Polynomial.C s * Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le s Polynomial.X).trans (by simp)
  have hd_sub : (1 - Polynomial.C s * Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simpa using hmul))
  have hd_add : (1 + Polynomial.C s * Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) hmul)
  rw [hfac]
  exact (Polynomial.Splits.of_natDegree_le_one hd_sub).mul
    (Polynomial.Splits.of_natDegree_le_one hd_add)

/-- For every `b ≥ 0`, `z ↦ Complex.exp ((b : ℂ) * z)` belongs to `IsLaguerrePolyaINeg`.
-/
theorem isLaguerrePolyaINeg_exp_mul {b : ℝ} (hb : 0 ≤ b) :
    IsLaguerrePolyaINeg (fun z ↦ Complex.exp ((b : ℂ) * z)) := by
  refine ⟨by simpa using isRealEntire_exp_quad 0 b,
    fun n ↦ (1 + Polynomial.C (b / ((n : ℝ) + 1)) * Polynomial.X) ^ (n + 1), ?_, ?_⟩
  · intro n
    refine PaperLib.Polynomial.IsNonposRoots.pow ?_ (n + 1)
    by_cases hb0 : b = 0
    · simpa [hb0] using PaperLib.Polynomial.isNonposRoots_C 1
    have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hcp : 0 < b / ((n : ℝ) + 1) := div_pos hbp (by positivity)
    have hfac : (1 + Polynomial.C (b / ((n : ℝ) + 1)) * Polynomial.X : ℝ[X]) =
        Polynomial.C (b / ((n : ℝ) + 1)) *
          (Polynomial.X + Polynomial.C (b / ((n : ℝ) + 1))⁻¹) := by
      rw [mul_add, ← Polynomial.C_mul, mul_inv_cancel₀ hcp.ne', Polynomial.C_1, add_comm]
    rw [hfac]
    exact (PaperLib.Polynomial.isNonposRoots_C _).mul
      (PaperLib.Polynomial.isNonposRoots_X_add_C (by positivity))
  · have hcomp := tendstoLocallyUniformlyOn_one_add_div_pow_exp.comp
      (fun z : ℂ ↦ (b : ℂ) * z) (Set.mapsTo_univ _ Set.univ)
      (continuous_const.mul continuous_id).continuousOn
    refine hcomp.congr fun n z _ ↦ ?_
    simp only [Function.comp_apply, map_pow, map_add, map_one, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X, Complex.coe_algebraMap, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one]
    ring

/-- For every `b : ℝ`, `z ↦ Complex.exp ((b : ℂ) * z)` belongs to `IsLaguerrePolyaI`. -/
theorem isLaguerrePolyaI_exp_mul (b : ℝ) :
    IsLaguerrePolyaI (fun z ↦ Complex.exp ((b : ℂ) * z)) := by
  rcases le_total 0 b with hb | hb
  · exact (isLaguerrePolyaINeg_exp_mul hb).isLaguerrePolyaI
  · right
    simpa [mul_neg, neg_mul] using isLaguerrePolyaINeg_exp_mul (neg_nonneg.mpr hb)

/-- For every `a ≥ 0` and `b : ℝ`, `z ↦ Complex.exp (-(a : ℂ) * z ^ 2 + (b : ℂ) * z)` belongs to
`PaperLib.Complex.IsLaguerrePolya`. -/
theorem isLaguerrePolya_exp_neg_sq_mul {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    IsLaguerrePolya (fun z ↦ Complex.exp (-(a : ℂ) * z ^ 2 + (b : ℂ) * z)) := by
  have hquad : IsLaguerrePolya (fun z ↦ Complex.exp (-(a : ℂ) * z ^ 2)) := by
    refine ⟨by simpa using isRealEntire_exp_quad a 0,
      fun n ↦ (1 - Polynomial.C (a / ((n : ℝ) + 1)) * Polynomial.X ^ 2) ^ (n + 1), ?_, ?_⟩
    · intro n
      exact (splits_one_sub_sq_C_mul_X _ (div_nonneg ha (by positivity))).pow (n + 1)
    · have hcomp := tendstoLocallyUniformlyOn_one_add_div_pow_exp.comp
        (fun z : ℂ ↦ -(a : ℂ) * z ^ 2) (Set.mapsTo_univ _ Set.univ)
        (continuous_const.mul (continuous_id.pow 2)).continuousOn
      refine hcomp.congr fun n z _ ↦ ?_
      simp only [Function.comp_apply, map_pow, map_sub, map_one, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X, Complex.coe_algebraMap, Complex.ofReal_div, Complex.ofReal_add,
        Complex.ofReal_natCast, Complex.ofReal_one]
      ring
  have hlin : IsLaguerrePolya (fun z ↦ Complex.exp ((b : ℂ) * z)) :=
    (isLaguerrePolyaI_exp_mul b).isLaguerrePolya
  simpa [← Complex.exp_add] using hquad.mul hlin

/-- Complex sine `Complex.sin` belongs to `PaperLib.Complex.IsLaguerrePolya`. -/
theorem isLaguerrePolya_sin : IsLaguerrePolya Complex.sin := by
  have hsin_pi : IsLaguerrePolya (fun z ↦ Complex.sin (Real.pi * z)) := by
    have hprod_conv : TendstoLocallyUniformlyOn
        (fun n z ↦ ∏ j ∈ Finset.range n, (1 + sineTerm z j))
        (fun z ↦ ∏' j : ℕ, (1 + sineTerm z j)) atTop Set.univ := by
      rw [tendstoLocallyUniformlyOn_univ_iff_forall_isCompact]
      intro K hK
      exact (multipliableUniformlyOn_euler_sin_prod_on_compact hK).hasProdUniformlyOn
        |>.tendstoUniformlyOn_finsetRange
    have hprod_cont : ContinuousOn (fun z : ℂ ↦ ∏' j : ℕ, (1 + sineTerm z j)) Set.univ :=
      hprod_conv.continuousOn
        (Frequently.of_forall fun n ↦ by fun_prop)
    have hmul_conv : TendstoLocallyUniformlyOn
        (fun n z ↦ (Real.pi : ℂ) * z * ∏ j ∈ Finset.range n, (1 + sineTerm z j))
        (fun z ↦ (Real.pi : ℂ) * z * ∏' j : ℕ, (1 + sineTerm z j)) atTop Set.univ :=
      TendstoLocallyUniformlyOn.fun_mul₀
        (tendstoLocallyUniformlyOn_const_seq (f := fun z : ℂ ↦ (Real.pi : ℂ) * z))
        hprod_conv (by fun_prop) hprod_cont
    have heq : (fun z : ℂ ↦ (Real.pi : ℂ) * z * ∏' j : ℕ, (1 + sineTerm z j)) =
        fun z ↦ Complex.sin (Real.pi * z) := by
      ext z
      by_cases hz : z = 0
      · simp [hz]
      · rw [euler_sineTerm_tprod hz,
          mul_div_cancel₀ _ (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hz)]
    rw [heq] at hmul_conv
    refine ⟨isRealEntire_sin.comp_ofReal_mul Real.pi,
      fun n ↦ Polynomial.C Real.pi * Polynomial.X *
        ∏ j ∈ Finset.range n, (1 - Polynomial.C (1 / ((j : ℝ) + 1) ^ 2) * Polynomial.X ^ 2),
      ?_, ?_⟩
    · intro n
      refine ((Polynomial.Splits.C Real.pi).mul Polynomial.Splits.X).mul
        (Polynomial.Splits.prod ?_)
      intro j _
      exact splits_one_sub_sq_C_mul_X _ (by positivity)
    · refine hmul_conv.congr fun n z _ ↦ ?_
      simp only [map_mul, map_prod, map_sub, map_one, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, Complex.coe_algebraMap, sineTerm]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast
      ring
  have hcomp := hsin_pi.comp_real_mul Real.pi⁻¹
  simpa [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ Real.pi_ne_zero] using hcomp

/-- Negative witness: `z ↦ z ^ 2 + 1` is not in `IsLaguerrePolya` (nonreal root `i`). -/
theorem not_isLaguerrePolya_sq_add_one : ¬ IsLaguerrePolya (fun z : ℂ ↦ z ^ 2 + 1) := by
  intro hf
  have hne : (fun z : ℂ ↦ z ^ 2 + 1) ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 0
    simp at h00
  have him := hf.im_eq_zero_of_eq_zero hne (z := Complex.I) (by simp)
  simp at him

/-- Positive witness: `z ↦ (1 - z) * exp z` belongs to `PaperLib.Complex.IsLaguerrePolya`. -/
theorem isLaguerrePolya_one_sub_mul_exp :
    IsLaguerrePolya (fun z : ℂ ↦ (1 - z) * Complex.exp z) := by
  have hlin : IsLaguerrePolya (fun z : ℂ ↦ 1 - z) := by
    simpa [sub_eq_add_neg, add_comm] using (PaperLib.Polynomial.isLaguerrePolyaINeg_aeval
      (PaperLib.Polynomial.isNonposRoots_X_add_C zero_le_one)).isLaguerrePolya.comp_neg
  simpa using hlin.mul (isLaguerrePolyaINeg_exp_mul (b := 1) zero_le_one).isLaguerrePolya

/-- Negative witness: `z ↦ (1 - z) * exp z` is not in `PaperLib.Complex.IsLaguerrePolyaI`. -/
theorem not_isLaguerrePolyaI_one_sub_mul_exp :
    ¬ IsLaguerrePolyaI (fun z : ℂ ↦ (1 - z) * Complex.exp z) := by
  intro hf
  rcases hf with hpos | hneg
  · have hne : (fun z : ℂ ↦ (1 - z) * Complex.exp z) ≠ 0 := fun h0 ↦ by
      have h00 := congrFun h0 0
      simp at h00
    have hle := hpos.le_zero_of_eq_zero hne (x := (1 : ℝ)) (by simp)
    linarith
  · set g : ℂ → ℂ := fun z ↦ (1 - -z) * Complex.exp (-z)
    have hd1 : deriv g = fun z ↦ -z * Complex.exp (-z) := by
      ext z
      have h1 : HasDerivAt (fun w : ℂ ↦ 1 - -w) 1 z := by
        simpa using (hasDerivAt_id z).neg.const_sub 1
      have h2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w)) (-Complex.exp (-z)) z := by
        simpa using (hasDerivAt_id z).fun_neg.cexp
      have hm := (h1.fun_mul h2).deriv
      simpa [g] using hm.trans (by ring)
    have hd2 : deriv (deriv g) = fun z ↦ (z - 1) * Complex.exp (-z) := by
      ext z
      rw [hd1]
      have h1 : HasDerivAt (fun w : ℂ ↦ -w) (-1) z := (hasDerivAt_id z).fun_neg
      have h2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w)) (-Complex.exp (-z)) z := by
        simpa using (hasDerivAt_id z).fun_neg.cexp
      have hm := (h1.fun_mul h2).deriv
      exact hm.trans (by ring)
    have h0_re : (iteratedDeriv 0 g 0).re = 1 := by simp [g]
    have h2_re : (iteratedDeriv 2 g 0).re = -1 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd2]
      simp
    rcases hneg.iteratedDeriv_zero_re_same_sign with hge | hle
    · linarith [hge 2]
    · linarith [hle 0]

/-- Negative witness: `z ↦ exp (z ^ 2)` is not in `IsLaguerrePolya` (violates Laguerre's
inequality at `0`). -/
theorem not_isLaguerrePolya_exp_sq : ¬ IsLaguerrePolya (fun z : ℂ ↦ Complex.exp (z ^ 2)) := by
  intro hf
  have hlag := hf.laguerre_ineq 0
  have hd1 : deriv (fun z : ℂ ↦ Complex.exp (z ^ 2)) =
      fun z ↦ 2 * z * Complex.exp (z ^ 2) := by
    ext z
    have h : HasDerivAt (fun w : ℂ ↦ Complex.exp (w ^ 2))
        (Complex.exp (z ^ 2) * (2 * z ^ (2 - 1))) z :=
      (hasDerivAt_pow 2 z).cexp
    simp [h.deriv, mul_comm]
  have hd2 : deriv (deriv (fun z : ℂ ↦ Complex.exp (z ^ 2))) =
      fun z ↦ (2 + 4 * z ^ 2) * Complex.exp (z ^ 2) := by
    ext z
    rw [hd1]
    have h1 : HasDerivAt (fun w : ℂ ↦ 2 * w) 2 z := by
      simpa using (hasDerivAt_id z).const_mul 2
    have h2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (w ^ 2)) (2 * z * Complex.exp (z ^ 2)) z := by
      have h := (hasDerivAt_pow 2 z).cexp
      simpa [mul_comm] using h
    have hm := (h1.fun_mul h2).deriv
    exact hm.trans (by ring)
  have hval0 : (Complex.exp ((0 : ℝ) ^ 2)).re = 1 := by simp
  have hval1 : (deriv (fun z : ℂ ↦ Complex.exp (z ^ 2)) (0 : ℝ)).re = 0 := by
    rw [hd1]; simp
  have hval2 : (iteratedDeriv 2 (fun z : ℂ ↦ Complex.exp (z ^ 2)) (0 : ℝ)).re = 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2]
    simp
  rw [hval0, hval1, hval2] at hlag
  linarith

end Benchmarks

end PaperLib.Complex
