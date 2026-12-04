module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Sumudu Transform: Core Definitions, Admissibility, and Polynomial Inversion

Defines the Sumudu transform on the positive half-line for normed-space-valued functions,
$$(\mathcal{S} g)(u) = \int_{(0, \infty)} \mathrm{e}^{-x} \bullet g(u x)\,\mathrm{d}x,$$
together with its integrability predicate `PaperLib.SumuduTransform.SumuduIntegrableAt`, basic
algebraic and congruence properties, Laplace transform duality bridges, unit-preserving dilation
scaling, exponential-order and Dirichlet admissibility criteria, elementary power and exponential
transforms, and explicit polynomial inversion.

## Main declarations

- `PaperLib.SumuduTransform.sumuduTransform`, `PaperLib.SumuduTransform.SumuduIntegrableAt`,
  `PaperLib.SumuduTransform.sumuduTransform_def`, `PaperLib.SumuduTransform.sumuduTransform_apply`,
  `PaperLib.SumuduTransform.sumuduIntegrableAt_def`,
  `PaperLib.SumuduTransform.sumuduIntegrableAt_iff`:
  core Sumudu transform integral, integrability predicate, and definitional unfolding lemmas.
- `PaperLib.SumuduTransform.sumuduIntegrableAt_zero`,
  `PaperLib.SumuduTransform.sumuduTransform_zero`,
  `PaperLib.SumuduTransform.sumuduTransform_zero'`,
  `PaperLib.SumuduTransform.sumuduIntegrableAt_const`,
  `PaperLib.SumuduTransform.sumuduTransform_const`,
  `PaperLib.SumuduTransform.SumuduIntegrableAt.add`,
  `PaperLib.SumuduTransform.SumuduIntegrableAt.sub`,
  `PaperLib.SumuduTransform.SumuduIntegrableAt.neg`,
  `PaperLib.SumuduTransform.SumuduIntegrableAt.smul`,
  `PaperLib.SumuduTransform.SumuduIntegrableAt.const_mul`,
  `PaperLib.SumuduTransform.sumuduTransform_add`,
  `PaperLib.SumuduTransform.sumuduTransform_sub`,
  `PaperLib.SumuduTransform.sumuduTransform_neg`,
  `PaperLib.SumuduTransform.sumuduTransform_smul`,
  `PaperLib.SumuduTransform.sumuduTransform_const_mul`,
  `PaperLib.SumuduTransform.sumuduIntegrableAt_congr_Ioi`,
  `PaperLib.SumuduTransform.sumuduTransform_congr_Ioi`,
  `PaperLib.SumuduTransform.sumuduIntegrableAt_congr_Ici`,
  `PaperLib.SumuduTransform.sumuduTransform_congr_Ici`: algebraic linearity and half-line
  congruence API.
- `PaperLib.SumuduTransform.sumuduIntegrableAt_iff_laplace`,
  `PaperLib.SumuduTransform.sumuduTransform_eq_inv_smul_laplace`,
  `PaperLib.SumuduTransform.laplace_eq_inv_smul_sumuduTransform`:
  duality bridge between the Sumudu transform and the one-sided Laplace transform.
- `PaperLib.SumuduTransform.sumuduTransform_comp_mul`,
  `PaperLib.SumuduTransform.sumuduIntegrableAt_comp_mul`:
  unit-preserving dilation scaling under positive multiplication.
- `PaperLib.SumuduTransform.sumuduIntegrableAt_of_expBound`,
  `PaperLib.SumuduTransform.norm_sumuduTransform_le_of_expBound`,
  `PaperLib.SumuduTransform.sumuduIntegrableAt_of_dirichlet`,
  `PaperLib.SumuduTransform.exists_norm_sumuduTransform_le_of_dirichlet`:
  exponential-order and Dirichlet admissibility criteria with quantitative bounds.
- `PaperLib.SumuduTransform.sumuduIntegrableAt_pow`,
  `PaperLib.SumuduTransform.sumuduTransform_pow`,
  `PaperLib.SumuduTransform.sumuduIntegrableAt_exp`,
  `PaperLib.SumuduTransform.sumuduTransform_exp`,
  `PaperLib.SumuduTransform.sumuduPolyInvPoly`,
  `PaperLib.SumuduTransform.sumuduPolyFwdPoly`,
  `PaperLib.SumuduTransform.sumuduPolyInvPoly_def`,
  `PaperLib.SumuduTransform.sumuduPolyFwdPoly_def`,
  `PaperLib.SumuduTransform.sumuduPolyInv`,
  `PaperLib.SumuduTransform.sumuduPolyInv_def`,
  `PaperLib.SumuduTransform.sumuduPolyInv_apply`,
  `PaperLib.SumuduTransform.sumuduPolyInvPoly_coeff`,
  `PaperLib.SumuduTransform.sumuduPolyFwdPoly_coeff`,
  `PaperLib.SumuduTransform.sumuduIntegrableAt_polynomial`,
  `PaperLib.SumuduTransform.sumuduTransform_polynomial`,
  `PaperLib.SumuduTransform.sumuduPolyFwdPoly_comp_sumuduPolyInvPoly`,
  `PaperLib.SumuduTransform.sumuduPolyInvPoly_comp_sumuduPolyFwdPoly`,
  `PaperLib.SumuduTransform.sumuduTransform_sumuduPolyInv`,
  `PaperLib.SumuduTransform.sumuduPolyInv_sumuduTransform_polynomial`:
  elementary power and exponential evaluations and polynomial forward/inverse operators.

## References

- G. K. Watugala, *Sumudu transform: a new integral transform to solve differential equations and
  control engineering problems*, Int. J. Math. Educ. Sci. Technol. 24(1) (1993), 35–43,
  DOI `10.1080/0020739930240105`.
- M. A. Asiru, *Further properties of the Sumudu transform and its applications*, Int. J. Math.
  Educ. Sci. Technol. 33(3) (2002), 441–449, DOI `10.1080/002073902760047940`.
- A. Kılıçman and H. E. Gadain, *On the applications of Laplace and Sumudu transforms*, J.
  Franklin Inst. 347(5) (2010), 848–862, DOI `10.1016/j.jfranklin.2010.03.008`.
- G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*,
  Springer (1974), DOI `10.1007/978-3-642-65690-3`.
- J. L. Schiff, *The Laplace Transform*, Springer (1999), DOI `10.1007/978-0-387-22757-3`.
-/

public section

namespace PaperLib.SumuduTransform

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Core Definitions -/

section CoreDefs

/-- The Sumudu transform of `g : ℝ → E` at scale parameter `u : ℝ`, defined by
$(\mathcal{S} g)(u) = \int_{(0, \infty)} \mathrm{e}^{-x} \bullet g(u x)\,\mathrm{d}x$. -/
noncomputable def sumuduTransform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (u : ℝ) : E :=
  ∫ x : ℝ in Set.Ioi 0, Real.exp (-x) • g (u * x)

/-- Integrability predicate for `PaperLib.SumuduTransform.sumuduTransform`, asserting that
$x \mapsto \mathrm{e}^{-x} \bullet g(u x)$ is integrable on $(0, \infty)$. -/
def SumuduIntegrableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (u : ℝ) : Prop :=
  IntegrableOn (fun x : ℝ ↦ Real.exp (-x) • g (u * x)) (Set.Ioi 0)

/-- Definitional unfolding of `PaperLib.SumuduTransform.sumuduTransform` as a function of `u`. -/
theorem sumuduTransform_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    sumuduTransform g = fun u : ℝ ↦ ∫ x : ℝ in Set.Ioi 0, Real.exp (-x) • g (u * x) := by
  funext u
  rw [sumuduTransform]

/-- Pointwise evaluation formula for `PaperLib.SumuduTransform.sumuduTransform`. -/
theorem sumuduTransform_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (u : ℝ) :
    sumuduTransform g u = ∫ x : ℝ in Set.Ioi 0, Real.exp (-x) • g (u * x) := by
  rw [sumuduTransform]

/-- Definitional unfolding of `PaperLib.SumuduTransform.SumuduIntegrableAt` as a predicate on
`u`. -/
theorem sumuduIntegrableAt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    SumuduIntegrableAt g =
      fun u : ℝ ↦ IntegrableOn (fun x : ℝ ↦ Real.exp (-x) • g (u * x)) (Set.Ioi 0) := by
  funext u
  rw [SumuduIntegrableAt]

/-- Integrability characterization for `PaperLib.SumuduTransform.SumuduIntegrableAt`. -/
theorem sumuduIntegrableAt_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (u : ℝ) :
    SumuduIntegrableAt g u ↔
      IntegrableOn (fun x : ℝ ↦ Real.exp (-x) • g (u * x)) (Set.Ioi 0) :=
  Iff.rfl

end CoreDefs

/-! ### 2. Basic Algebraic and Congruence API -/

section BasicAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The zero function is Sumudu-integrable at every scale parameter `u : ℝ`. -/
@[simp]
theorem sumuduIntegrableAt_zero (u : ℝ) : SumuduIntegrableAt (0 : ℝ → E) u := by
  simp [SumuduIntegrableAt]

/-- The Sumudu transform of the zero function vanishes identically. -/
@[simp, grind =]
theorem sumuduTransform_zero (u : ℝ) : sumuduTransform (0 : ℝ → E) u = 0 := by
  simp [sumuduTransform]

/-- The Sumudu transform of the pointwise zero function vanishes identically. -/
@[simp, grind =]
theorem sumuduTransform_zero' (u : ℝ) : sumuduTransform (fun _ : ℝ ↦ (0 : E)) u = 0 := by
  simp [sumuduTransform]

/-- Every constant function `fun _ : ℝ ↦ c` is Sumudu-integrable at every `u : ℝ`. -/
theorem sumuduIntegrableAt_const (c : E) (u : ℝ) : SumuduIntegrableAt (fun _ : ℝ ↦ c) u :=
  (integrableOn_exp_neg_Ioi 0).smul_const c

/-- On a Banach space `E`, the Sumudu transform preserves constant functions:
$\mathcal{S}(c)(u) = c$ for all $u \in \mathbb{R}$. -/
@[simp]
theorem sumuduTransform_const [CompleteSpace E] (c : E) (u : ℝ) :
    sumuduTransform (fun _ : ℝ ↦ c) u = c := by
  rw [sumuduTransform_apply, integral_smul_const, integral_exp_neg_Ioi_zero, one_smul]

/-- Sumudu-integrability is closed under pointwise addition. -/
theorem SumuduIntegrableAt.add {f g : ℝ → E} {u : ℝ}
    (hf : SumuduIntegrableAt f u) (hg : SumuduIntegrableAt g u) :
    SumuduIntegrableAt (fun x ↦ f x + g x) u :=
  (integrableOn_congr_fun (fun x _ ↦ smul_add (Real.exp (-x)) (f (u * x)) (g (u * x)))
    measurableSet_Ioi).2
    (Integrable.add ((sumuduIntegrableAt_iff f u).1 hf) ((sumuduIntegrableAt_iff g u).1 hg))

/-- Sumudu-integrability is closed under pointwise subtraction. -/
theorem SumuduIntegrableAt.sub {f g : ℝ → E} {u : ℝ}
    (hf : SumuduIntegrableAt f u) (hg : SumuduIntegrableAt g u) :
    SumuduIntegrableAt (fun x ↦ f x - g x) u :=
  (integrableOn_congr_fun (fun x _ ↦ smul_sub (Real.exp (-x)) (f (u * x)) (g (u * x)))
    measurableSet_Ioi).2
    (Integrable.sub ((sumuduIntegrableAt_iff f u).1 hf) ((sumuduIntegrableAt_iff g u).1 hg))

/-- Sumudu-integrability is closed under pointwise negation. -/
theorem SumuduIntegrableAt.neg {f : ℝ → E} {u : ℝ} (hf : SumuduIntegrableAt f u) :
    SumuduIntegrableAt (fun x ↦ -f x) u :=
  (integrableOn_congr_fun (fun x _ ↦ smul_neg (Real.exp (-x)) (f (u * x)))
    measurableSet_Ioi).2
    (Integrable.neg ((sumuduIntegrableAt_iff f u).1 hf))

/-- Sumudu-integrability is closed under scalar multiplication. -/
theorem SumuduIntegrableAt.smul {g : ℝ → E} {u : ℝ} (hg : SumuduIntegrableAt g u)
    {𝕜 : Type*} [NormedAddCommGroup 𝕜] [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) :
    SumuduIntegrableAt (fun x ↦ c • g x) u :=
  (Integrable.smul c ((sumuduIntegrableAt_iff g u).1 hg)).congr
    (.of_forall fun x ↦ (smul_comm (Real.exp (-x)) c (g (u * x))).symm)

/-- Sumudu-integrability of scalar-valued functions is closed under left multiplication by a
constant. -/
theorem SumuduIntegrableAt.const_mul {L : Type*} [RCLike L] {g : ℝ → L} {u : ℝ}
    (hg : SumuduIntegrableAt g u) (c : L) :
    SumuduIntegrableAt (fun x ↦ c * g x) u := by
  simpa only [smul_eq_mul] using hg.smul c

/-- Additivity of `PaperLib.SumuduTransform.sumuduTransform` for Sumudu-integrable functions. -/
theorem sumuduTransform_add {f g : ℝ → E} {u : ℝ}
    (hf : SumuduIntegrableAt f u) (hg : SumuduIntegrableAt g u) :
    sumuduTransform (fun x ↦ f x + g x) u = sumuduTransform f u + sumuduTransform g u := by
  rw [sumuduTransform_apply, sumuduTransform_apply, sumuduTransform_apply]
  simp_rw [smul_add]
  exact integral_add hf hg

/-- Subtractivity of `PaperLib.SumuduTransform.sumuduTransform` for Sumudu-integrable
functions. -/
theorem sumuduTransform_sub {f g : ℝ → E} {u : ℝ}
    (hf : SumuduIntegrableAt f u) (hg : SumuduIntegrableAt g u) :
    sumuduTransform (fun x ↦ f x - g x) u = sumuduTransform f u - sumuduTransform g u := by
  rw [sumuduTransform_apply, sumuduTransform_apply, sumuduTransform_apply]
  simp_rw [smul_sub]
  exact integral_sub hf hg

/-- Negation commutes with `PaperLib.SumuduTransform.sumuduTransform`. -/
theorem sumuduTransform_neg (g : ℝ → E) (u : ℝ) :
    sumuduTransform (fun x ↦ -g x) u = -sumuduTransform g u := by
  rw [sumuduTransform_apply, sumuduTransform_apply]
  simp_rw [smul_neg]
  exact integral_neg _

/-- Scalar multiplication commutes with `PaperLib.SumuduTransform.sumuduTransform`. -/
theorem sumuduTransform_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (c : 𝕜) (g : ℝ → E) (u : ℝ) :
    sumuduTransform (fun x ↦ c • g x) u = c • sumuduTransform g u := by
  rw [sumuduTransform_apply, sumuduTransform_apply]
  simp_rw [smul_comm _ c]
  exact integral_smul c _

/-- Left multiplication by a scalar commutes with `PaperLib.SumuduTransform.sumuduTransform`. -/
theorem sumuduTransform_const_mul {L : Type*} [RCLike L] (c : L) (g : ℝ → L) (u : ℝ) :
    sumuduTransform (fun x ↦ c * g x) u = c * sumuduTransform g u :=
  sumuduTransform_smul c g u

private theorem sumuduIntegrableAt_congr_mul {f g : ℝ → E} {u : ℝ}
    (h : ∀ x ∈ Set.Ioi (0 : ℝ), f (u * x) = g (u * x)) :
    SumuduIntegrableAt f u ↔ SumuduIntegrableAt g u :=
  integrableOn_congr_fun (fun x hx ↦ by rw [h x hx]) measurableSet_Ioi

private theorem sumuduTransform_congr_mul {f g : ℝ → E} {u : ℝ}
    (h : ∀ x ∈ Set.Ioi (0 : ℝ), f (u * x) = g (u * x)) :
    sumuduTransform f u = sumuduTransform g u :=
  setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [h x hx]

/-- For `0 < u`, `PaperLib.SumuduTransform.SumuduIntegrableAt` depends only on the values of `g` on
$(0, \infty)$. -/
theorem sumuduIntegrableAt_congr_Ioi {f g : ℝ → E} (h : Set.EqOn f g (Set.Ioi 0))
    {u : ℝ} (hu : 0 < u) :
    SumuduIntegrableAt f u ↔ SumuduIntegrableAt g u :=
  sumuduIntegrableAt_congr_mul fun _ hx ↦ h (mul_pos hu hx)

/-- For `0 < u`, `PaperLib.SumuduTransform.sumuduTransform` depends only on the values of `g` on
$(0, \infty)$. -/
theorem sumuduTransform_congr_Ioi {f g : ℝ → E} (h : Set.EqOn f g (Set.Ioi 0))
    {u : ℝ} (hu : 0 < u) :
    sumuduTransform f u = sumuduTransform g u :=
  sumuduTransform_congr_mul fun _ hx ↦ h (mul_pos hu hx)

/-- For `0 ≤ u`, `PaperLib.SumuduTransform.SumuduIntegrableAt` depends only on the values of `g` on
$[0, \infty)$. -/
theorem sumuduIntegrableAt_congr_Ici {f g : ℝ → E} (h : Set.EqOn f g (Set.Ici 0))
    {u : ℝ} (hu : 0 ≤ u) :
    SumuduIntegrableAt f u ↔ SumuduIntegrableAt g u :=
  sumuduIntegrableAt_congr_mul fun _ hx ↦ h (mul_nonneg hu hx.le)

/-- For `0 ≤ u`, `PaperLib.SumuduTransform.sumuduTransform` depends only on the values of `g` on
$[0, \infty)$. -/
theorem sumuduTransform_congr_Ici {f g : ℝ → E} (h : Set.EqOn f g (Set.Ici 0))
    {u : ℝ} (hu : 0 ≤ u) :
    sumuduTransform f u = sumuduTransform g u :=
  sumuduTransform_congr_mul fun _ hx ↦ h (mul_nonneg hu hx.le)

end BasicAlgebra

/-! ### 3. Laplace Transform Bridge and Unit-Preserving Scaling -/

section LaplaceBridgeAndScaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `0 < u`, `PaperLib.SumuduTransform.SumuduIntegrableAt g u` is equivalent to integrability
of the one-sided Laplace integrand $t \mapsto \mathrm{e}^{-u^{-1} t} \bullet g(t)$ on
$(0, \infty)$. -/
theorem sumuduIntegrableAt_iff_laplace (g : ℝ → E) {u : ℝ} (hu : 0 < u) :
    SumuduIntegrableAt g u ↔
      IntegrableOn (fun t : ℝ ↦ Real.exp (-(u⁻¹ * t)) • g t) (Set.Ioi 0) := by
  rw [sumuduIntegrableAt_iff]
  have h := integrableOn_Ioi_comp_mul_left_iff
    (fun t : ℝ ↦ Real.exp (-(u⁻¹ * t)) • g t) 0 hu
  rw [mul_zero] at h
  refine (integrableOn_congr_fun (fun x _ ↦ ?_) measurableSet_Ioi).trans h
  rw [inv_mul_cancel_left₀ hu.ne']

/-- **Sumudu–Laplace duality**: for `0 < u`,
$(\mathcal{S} g)(u) = u^{-1} \bullet \int_{(0, \infty)} \mathrm{e}^{-u^{-1} t} \bullet g(t)\,
\mathrm{d}t$. -/
theorem sumuduTransform_eq_inv_smul_laplace (g : ℝ → E) {u : ℝ} (hu : 0 < u) :
    sumuduTransform g u =
      u⁻¹ • ∫ t : ℝ in Set.Ioi 0, Real.exp (-(u⁻¹ * t)) • g t := by
  rw [sumuduTransform_apply]
  have h := integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ Real.exp (-(u⁻¹ * t)) • g t) 0 hu
  rw [mul_zero] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [inv_mul_cancel_left₀ hu.ne']

/-- **Laplace–Sumudu inversion bridge**: for `0 < s`,
$\int_{(0, \infty)} \mathrm{e}^{-s t} \bullet g(t)\,\mathrm{d}t =
s^{-1} \bullet (\mathcal{S} g)(s^{-1})$. -/
theorem laplace_eq_inv_smul_sumuduTransform (g : ℝ → E) {s : ℝ} (hs : 0 < s) :
    (∫ t : ℝ in Set.Ioi 0, Real.exp (-(s * t)) • g t) =
      s⁻¹ • sumuduTransform g s⁻¹ := by
  have hs' : 0 < s⁻¹ := inv_pos.mpr hs
  have h := sumuduTransform_eq_inv_smul_laplace g hs'
  rw [inv_inv] at h
  rw [h, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

/-- **Unit-preserving scaling property**: scaling the argument by `a : ℝ` scales the Sumudu
transform parameter by `a` without introducing a prefactor. -/
theorem sumuduTransform_comp_mul (g : ℝ → E) (a u : ℝ) :
    sumuduTransform (fun x : ℝ ↦ g (a * x)) u = sumuduTransform g (a * u) := by
  rw [sumuduTransform_apply, sumuduTransform_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [mul_assoc]

/-- Dilation invariance of `PaperLib.SumuduTransform.SumuduIntegrableAt` under positive
scaling. -/
theorem sumuduIntegrableAt_comp_mul (g : ℝ → E) {a : ℝ} (ha : 0 < a) (u : ℝ) :
    SumuduIntegrableAt (fun x : ℝ ↦ g (a * x)) u ↔ SumuduIntegrableAt g (a * u) := by
  by_cases hu : 0 < u
  · have hau : 0 < a * u := mul_pos ha hu
    rw [sumuduIntegrableAt_iff_laplace _ hu, sumuduIntegrableAt_iff_laplace _ hau]
    have h := integrableOn_Ioi_comp_mul_left_iff
      (fun y : ℝ ↦ Real.exp (-((a * u)⁻¹ * y)) • g y) 0 ha
    rw [mul_zero] at h
    refine (integrableOn_congr_fun (fun t _ ↦ ?_) measurableSet_Ioi).trans h
    congr 2
    field_simp [ha.ne']
  · simp_rw [SumuduIntegrableAt, mul_assoc]

end LaplaceBridgeAndScaling

/-! ### 4. Exponential-Order and Dirichlet Admissibility Criteria -/

section Admissibility

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma neg_inv_sub_lt_zero {a u : ℝ} (hu : 0 < u) (hau : a * u < 1) :
    -(u⁻¹ - a) < 0 := by
  have h1 : 0 < (1 - a * u) / u := div_pos (sub_pos.mpr hau) hu
  have h2 : u⁻¹ - a = (1 - a * u) / u := by field_simp [hu.ne']
  linarith

/-- **Exponential-order admissibility**: if `g` is strongly measurable on $(0, \infty)$ and
satisfies $\|g(x)\| \le M \mathrm{e}^{c x}$ for $x > 0$, then `g` is Sumudu-integrable at every
$u > 0$ with $c u < 1$. -/
theorem sumuduIntegrableAt_of_expBound {g : ℝ → E} {M c u : ℝ}
    (hmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hbound : ∀ x > 0, ‖g x‖ ≤ M * Real.exp (c * x))
    (hu : 0 < u) (hcu : c * u < 1) :
    SumuduIntegrableAt g u := by
  rw [sumuduIntegrableAt_iff_laplace g hu]
  have hdom : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-(u⁻¹ - c) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_inv_sub_lt_zero hu hcu) 0).const_mul M
  refine hdom.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).smul hmeas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    Real.exp (-(u⁻¹ * t)) * ‖g t‖
      ≤ Real.exp (-(u⁻¹ * t)) * (M * Real.exp (c * t)) :=
        mul_le_mul_of_nonneg_left (hbound t ht) (Real.exp_pos _).le
    _ = M * (Real.exp (-(u⁻¹ * t)) * Real.exp (c * t)) := by ring
    _ = M * Real.exp (-(u⁻¹ - c) * t) := by
        rw [← Real.exp_add]
        congr 2
        ring

/-- **Quantitative exponential-order norm bound**: under $\|g(x)\| \le M \mathrm{e}^{c x}$ on
$(0, \infty)$ with $M \ge 0$, $\|(\mathcal{S} g)(u)\| \le M / (1 - c u)$ for all $u > 0$ with
$c u < 1$. -/
theorem norm_sumuduTransform_le_of_expBound {g : ℝ → E} {M c u : ℝ} (hM : 0 ≤ M)
    (hmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hbound : ∀ x > 0, ‖g x‖ ≤ M * Real.exp (c * x))
    (hu : 0 < u) (hcu : c * u < 1) :
    ‖sumuduTransform g u‖ ≤ M / (1 - c * u) := by
  have hint : SumuduIntegrableAt g u := sumuduIntegrableAt_of_expBound hmeas hbound hu hcu
  have hrate : -(1 - c * u) < 0 := neg_neg_of_pos (sub_pos.mpr hcu)
  have hdom_int : IntegrableOn (fun x : ℝ ↦ M * Real.exp (-(1 - c * u) * x)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi hrate 0).const_mul M
  rw [sumuduTransform_apply]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmono : (∫ x : ℝ in Set.Ioi 0, ‖Real.exp (-x) • g (u * x)‖) ≤
      ∫ x : ℝ in Set.Ioi 0, ‖M * Real.exp (-(1 - c * u) * x)‖ := by
    refine integral_mono_ae hint.norm hdom_int.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (mul_nonneg hM (Real.exp_pos (-(1 - c * u) * x)).le)]
    calc
      Real.exp (-x) * ‖g (u * x)‖
        ≤ Real.exp (-x) * (M * Real.exp (c * (u * x))) :=
          mul_le_mul_of_nonneg_left (hbound (u * x) (mul_pos hu hx)) (Real.exp_pos _).le
      _ = M * (Real.exp (-x) * Real.exp (c * (u * x))) := by ring
      _ = M * Real.exp (-(1 - c * u) * x) := by
          rw [← Real.exp_add]
          congr 2
          ring
  have hdom_eq : (∫ x : ℝ in Set.Ioi 0, ‖M * Real.exp (-(1 - c * u) * x)‖) =
      ∫ x : ℝ in Set.Ioi 0, M * Real.exp (-(1 - c * u) * x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦
      Real.norm_of_nonneg (mul_nonneg hM (Real.exp_pos (-(1 - c * u) * x)).le)
  refine (hmono.trans_eq hdom_eq).trans_eq ?_
  rw [integral_const_mul, integral_exp_mul_Ioi hrate 0, mul_zero, Real.exp_zero]
  field_simp [hrate.ne, sub_ne_zero.mpr hcu.ne']

omit [NormedSpace ℝ E] in
private theorem dirichlet_aestronglyMeasurable_and_expBound {g : ℝ → E} (D : Finset ℝ)
    (hcont : ContinuousOn g (Set.Ioi 0 \ D))
    (hbdd : ∀ X ≥ 0, BddAbove ((fun x ↦ ‖g x‖) '' Set.Ioc 0 X))
    {b a₀ X₀ : ℝ} (hb : 0 < b) (ha₀ : 0 < a₀) (hX₀ : 0 ≤ X₀)
    (hdecay : ∀ x ≥ X₀, ‖g x‖ ≤ b * Real.exp (-(a₀ * x))) :
    AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)) ∧
      ∃ M ≥ 0, ∀ x > 0, ‖g x‖ ≤ M * Real.exp (-a₀ * x) := by
  have hS_meas : MeasurableSet (Set.Ioi (0 : ℝ) \ (D : Set ℝ)) :=
    measurableSet_Ioi.diff D.finite_toSet.measurableSet
  have hcont_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ) \ (D : Set ℝ))) :=
    hcont.aestronglyMeasurable hS_meas
  have hD_ae : ∀ᵐ x : ℝ ∂volume, x ∉ (D : Set ℝ) := by
    rw [ae_iff]
    simp only [not_not]
    change volume (D : Set ℝ) = 0
    exact D.finite_toSet.measure_zero volume
  have hae_set : (Set.Ioi (0 : ℝ) \ (D : Set ℝ) : Set ℝ) =ᵐ[volume] Set.Ioi (0 : ℝ) := by
    filter_upwards [hD_ae] with x hx
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩
  have hmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)) := by
    rwa [← Measure.restrict_congr_set hae_set]
  obtain ⟨K, hK⟩ := hbdd X₀ hX₀
  set B₀ : ℝ := max K 0
  have hB₀_nonneg : 0 ≤ B₀ := le_max_right K 0
  set M : ℝ := max (B₀ * Real.exp (a₀ * X₀)) b
  have hM_nonneg : 0 ≤ M := le_trans hb.le (le_max_right _ b)
  refine ⟨hmeas, M, hM_nonneg, fun x hx ↦ ?_⟩
  by_cases hxX₀ : x ≤ X₀
  · have hx_mem : ‖g x‖ ∈ (fun y ↦ ‖g y‖) '' Set.Ioc 0 X₀ := ⟨x, ⟨hx, hxX₀⟩, rfl⟩
    have hgx_le : ‖g x‖ ≤ B₀ := (hK hx_mem).trans (le_max_left K 0)
    have hexp_ge : 1 ≤ Real.exp (a₀ * X₀) * Real.exp (-a₀ * x) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith
    calc
      ‖g x‖ ≤ B₀ := hgx_le
      _ = B₀ * 1 := (mul_one B₀).symm
      _ ≤ B₀ * (Real.exp (a₀ * X₀) * Real.exp (-a₀ * x)) :=
          mul_le_mul_of_nonneg_left hexp_ge hB₀_nonneg
      _ = (B₀ * Real.exp (a₀ * X₀)) * Real.exp (-a₀ * x) := by ring
      _ ≤ M * Real.exp (-a₀ * x) :=
          mul_le_mul_of_nonneg_right (le_max_left _ b) (Real.exp_pos _).le
  · push Not at hxX₀
    calc
      ‖g x‖ ≤ b * Real.exp (-(a₀ * x)) := hdecay x hxX₀.le
      _ = b * Real.exp (-a₀ * x) := by rw [neg_mul]
      _ ≤ M * Real.exp (-a₀ * x) :=
          mul_le_mul_of_nonneg_right (le_max_right _ b) (Real.exp_pos _).le

/-- **Dirichlet admissibility criterion**: if `g` is continuous on $(0, \infty)$ outside a finite
discontinuity set `D`, bounded in norm on every bounded subinterval $(0, X]$, and decays
exponentially as $\|g(x)\| \le b \mathrm{e}^{-a_0 x}$ for $x \ge X_0$ with $b, a_0 > 0$, then `g`
is Sumudu-integrable at every $u \ge 0$. -/
theorem sumuduIntegrableAt_of_dirichlet {g : ℝ → E} (D : Finset ℝ)
    (hcont : ContinuousOn g (Set.Ioi 0 \ D))
    (hbdd : ∀ X ≥ 0, BddAbove ((fun x ↦ ‖g x‖) '' Set.Ioc 0 X))
    {b a₀ X₀ : ℝ} (hb : 0 < b) (ha₀ : 0 < a₀) (hX₀ : 0 ≤ X₀)
    (hdecay : ∀ x ≥ X₀, ‖g x‖ ≤ b * Real.exp (-(a₀ * x))) {u : ℝ} (hu : 0 ≤ u) :
    SumuduIntegrableAt g u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · exact (sumuduIntegrableAt_const (g 0) 0).congr_fun
      (fun _ _ ↦ by rw [zero_mul]) measurableSet_Ioi
  · obtain ⟨hmeas, M, _, hbound⟩ :=
      dirichlet_aestronglyMeasurable_and_expBound D hcont hbdd hb ha₀ hX₀ hdecay
    exact sumuduIntegrableAt_of_expBound hmeas hbound hu_pos (by nlinarith)

/-- **Decay norm bound for Dirichlet-admissible functions**: under the Dirichlet admissibility
hypotheses, there exists $M \ge 0$ such that
$\|(\mathcal{S} g)(u)\| \le \frac{M}{1 + a_0 u}$ for all $u \ge 0$. -/
theorem exists_norm_sumuduTransform_le_of_dirichlet {g : ℝ → E} (D : Finset ℝ)
    (hcont : ContinuousOn g (Set.Ioi 0 \ D))
    (hbdd : ∀ X ≥ 0, BddAbove ((fun x ↦ ‖g x‖) '' Set.Ioc 0 X))
    {b a₀ X₀ : ℝ} (hb : 0 < b) (ha₀ : 0 < a₀) (hX₀ : 0 ≤ X₀)
    (hdecay : ∀ x ≥ X₀, ‖g x‖ ≤ b * Real.exp (-(a₀ * x))) :
    ∃ M ≥ 0, ∀ u ≥ 0, ‖sumuduTransform g u‖ ≤ M / (1 + a₀ * u) := by
  obtain ⟨hmeas, M₀, hM₀_nonneg, hbound⟩ :=
    dirichlet_aestronglyMeasurable_and_expBound D hcont hbdd hb ha₀ hX₀ hdecay
  refine ⟨max M₀ ‖g 0‖, le_max_of_le_left hM₀_nonneg, fun u hu ↦ ?_⟩
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [sumuduTransform_apply, mul_zero, add_zero, div_one]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hzero_eq : (∫ x : ℝ in Set.Ioi 0, ‖Real.exp (-x) • g (0 * x)‖) = ‖g 0‖ := by
      simp_rw [zero_mul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
    exact hzero_eq.le.trans (le_max_right M₀ ‖g 0‖)
  · have hle := norm_sumuduTransform_le_of_expBound hM₀_nonneg hmeas hbound hu_pos (by nlinarith)
    have hdenom_eq : 1 - -a₀ * u = 1 + a₀ * u := by ring
    have hdenom_pos : 0 < 1 + a₀ * u := by positivity
    rw [hdenom_eq] at hle
    exact hle.trans (div_le_div_of_nonneg_right (le_max_left M₀ ‖g 0‖) hdenom_pos.le)

end Admissibility

/-! ### 5. Elementary Transforms and Polynomial Inversion -/

section ElementaryAndPolynomial

/-- Monomials $x \mapsto x^n$ are Sumudu-integrable at every $u \in \mathbb{R}$. -/
theorem sumuduIntegrableAt_pow (n : ℕ) (u : ℝ) :
    SumuduIntegrableAt (fun x : ℝ ↦ x ^ n) u := by
  rw [sumuduIntegrableAt_iff]
  have h : IntegrableOn (fun x : ℝ ↦ u ^ n * (x ^ n * Real.exp (-(1 * x)))) (Set.Ioi 0) :=
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n one_pos).const_mul (u ^ n)
  refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul, one_mul, mul_pow]
  ring

/-- The Sumudu transform of the monomial $x \mapsto x^n$ is $n! \, u^n$. -/
theorem sumuduTransform_pow (n : ℕ) (u : ℝ) :
    sumuduTransform (fun x : ℝ ↦ x ^ n) u = (n.factorial : ℝ) * u ^ n := by
  rw [sumuduTransform_apply]
  have heq : (∫ x : ℝ in Set.Ioi 0, Real.exp (-x) • (u * x) ^ n) =
      u ^ n * ∫ x : ℝ in Set.Ioi 0, x ^ n * Real.exp (-(1 * x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [smul_eq_mul, one_mul, mul_pow]
    ring
  rw [heq, TauCeti.integral_pow_mul_exp_neg_mul_Ioi n one_pos]
  simp [mul_comm]

/-- Exponential functions $x \mapsto \mathrm{e}^{\lambda x}$ are Sumudu-integrable for $u > 0$
with $\lambda u < 1$. -/
theorem sumuduIntegrableAt_exp {lam u : ℝ} (hu : 0 < u) (hlu : lam * u < 1) :
    SumuduIntegrableAt (fun x : ℝ ↦ Real.exp (lam * x)) u := by
  rw [sumuduIntegrableAt_iff_laplace _ hu]
  refine (integrableOn_exp_mul_Ioi (neg_inv_sub_lt_zero hu hlu) 0).congr_fun
    (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul, ← Real.exp_add]
  congr 1
  ring

/-- The Sumudu transform of $x \mapsto \mathrm{e}^{\lambda x}$ is $(1 - \lambda u)^{-1}$ for
$u > 0$ with $\lambda u < 1$. -/
theorem sumuduTransform_exp {lam u : ℝ} (hu : 0 < u) (hlu : lam * u < 1) :
    sumuduTransform (fun x : ℝ ↦ Real.exp (lam * x)) u = (1 - lam * u)⁻¹ := by
  rw [sumuduTransform_eq_inv_smul_laplace _ hu]
  have hrate : -(u⁻¹ - lam) < 0 := neg_inv_sub_lt_zero hu hlu
  have heq : (∫ t : ℝ in Set.Ioi 0, Real.exp (-(u⁻¹ * t)) • Real.exp (lam * t)) =
      ∫ t : ℝ in Set.Ioi 0, Real.exp (-(u⁻¹ - lam) * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [smul_eq_mul, ← Real.exp_add]
    congr 1
    ring
  rw [heq, integral_exp_mul_Ioi hrate 0, mul_zero, Real.exp_zero, smul_eq_mul]
  have hne : 1 - lam * u ≠ 0 := sub_ne_zero.mpr hlu.ne'
  have hrate_ne : -(u⁻¹ - lam) ≠ 0 := hrate.ne
  field_simp [hu.ne', hne, hrate_ne]

/-- Formal polynomial inverse of the Sumudu transform, dividing the $n$-th coefficient of `P`
by $n!$. -/
noncomputable def sumuduPolyInvPoly (P : Polynomial ℝ) : Polynomial ℝ :=
  P.sum fun n a ↦ Polynomial.monomial n (a / (n.factorial : ℝ))

/-- Formal polynomial forward image of the Sumudu transform, multiplying the $n$-th coefficient
of `Q` by $n!$. -/
noncomputable def sumuduPolyFwdPoly (Q : Polynomial ℝ) : Polynomial ℝ :=
  Q.sum fun n a ↦ Polynomial.monomial n ((n.factorial : ℝ) * a)

/-- Definitional unfolding of `PaperLib.SumuduTransform.sumuduPolyInvPoly`. -/
theorem sumuduPolyInvPoly_def (P : Polynomial ℝ) :
    sumuduPolyInvPoly P = P.sum fun n a ↦ Polynomial.monomial n (a / (n.factorial : ℝ)) := by
  rw [sumuduPolyInvPoly]

/-- Definitional unfolding of `PaperLib.SumuduTransform.sumuduPolyFwdPoly`. -/
theorem sumuduPolyFwdPoly_def (Q : Polynomial ℝ) :
    sumuduPolyFwdPoly Q = Q.sum fun n a ↦ Polynomial.monomial n ((n.factorial : ℝ) * a) := by
  rw [sumuduPolyFwdPoly]

/-- Pointwise inverse Sumudu transform of a polynomial `P : Polynomial ℝ`. -/
noncomputable def sumuduPolyInv (P : Polynomial ℝ) (x : ℝ) : ℝ :=
  (sumuduPolyInvPoly P).eval x

/-- Definitional unfolding of `PaperLib.SumuduTransform.sumuduPolyInv` as a function of `x`. -/
theorem sumuduPolyInv_def (P : Polynomial ℝ) :
    sumuduPolyInv P = fun x : ℝ ↦ (sumuduPolyInvPoly P).eval x := by
  funext x
  rw [sumuduPolyInv]

/-- Pointwise evaluation formula for `PaperLib.SumuduTransform.sumuduPolyInv`. -/
theorem sumuduPolyInv_apply (P : Polynomial ℝ) (x : ℝ) :
    sumuduPolyInv P x = (sumuduPolyInvPoly P).eval x := by
  rw [sumuduPolyInv]

/-- Coefficient formula for `PaperLib.SumuduTransform.sumuduPolyInvPoly`. -/
@[simp, grind =]
theorem sumuduPolyInvPoly_coeff (P : Polynomial ℝ) (n : ℕ) :
    (sumuduPolyInvPoly P).coeff n = P.coeff n / (n.factorial : ℝ) := by
  rw [sumuduPolyInvPoly, Polynomial.coeff_sum, Polynomial.sum]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · simp [not_ne_iff.mp h]

/-- Coefficient formula for `PaperLib.SumuduTransform.sumuduPolyFwdPoly`. -/
@[simp, grind =]
theorem sumuduPolyFwdPoly_coeff (Q : Polynomial ℝ) (n : ℕ) :
    (sumuduPolyFwdPoly Q).coeff n = (n.factorial : ℝ) * Q.coeff n := by
  rw [sumuduPolyFwdPoly, Polynomial.coeff_sum, Polynomial.sum]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · simp [not_ne_iff.mp h]

private theorem polynomial_sumudu_integrand_eq (Q : Polynomial ℝ) (u : ℝ) :
    (fun x : ℝ ↦ Real.exp (-x) • Q.eval (u * x)) =
      fun x : ℝ ↦ ∑ n ∈ Q.support, Real.exp (-x) • (Q.coeff n * (u * x) ^ n) := by
  ext x
  rw [Polynomial.eval_eq_sum, Polynomial.sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [smul_eq_mul]

/-- Every real polynomial is Sumudu-integrable at every scale parameter `u : ℝ`. -/
theorem sumuduIntegrableAt_polynomial (Q : Polynomial ℝ) (u : ℝ) :
    SumuduIntegrableAt (fun x : ℝ ↦ Q.eval x) u := by
  rw [sumuduIntegrableAt_iff, polynomial_sumudu_integrand_eq]
  refine MeasureTheory.integrable_finsetSum _ fun n _ ↦ ?_
  exact (sumuduIntegrableAt_pow n u).const_mul (Q.coeff n)

/-- The Sumudu transform of a real polynomial `Q` is the evaluation of `sumuduPolyFwdPoly Q`. -/
theorem sumuduTransform_polynomial (Q : Polynomial ℝ) (u : ℝ) :
    sumuduTransform (fun x : ℝ ↦ Q.eval x) u = (sumuduPolyFwdPoly Q).eval u := by
  rw [sumuduTransform_apply, sumuduPolyFwdPoly, Polynomial.eval_sum]
  simp_rw [Polynomial.eval_monomial, Polynomial.sum]
  rw [polynomial_sumudu_integrand_eq, integral_finsetSum]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hterm : (∫ x : ℝ in Set.Ioi 0, Real.exp (-x) • (Q.coeff n * (u * x) ^ n)) =
        Q.coeff n * sumuduTransform (fun x : ℝ ↦ x ^ n) u :=
      sumuduTransform_const_mul (Q.coeff n) (fun x : ℝ ↦ x ^ n) u
    rw [hterm, sumuduTransform_pow n u]
    ring
  · intro n _
    exact (sumuduIntegrableAt_pow n u).const_mul (Q.coeff n)

/-- Right inverse identity on polynomials: `sumuduPolyFwdPoly (sumuduPolyInvPoly P) = P`. -/
theorem sumuduPolyFwdPoly_comp_sumuduPolyInvPoly (P : Polynomial ℝ) :
    sumuduPolyFwdPoly (sumuduPolyInvPoly P) = P := by
  ext n
  rw [sumuduPolyFwdPoly_coeff, sumuduPolyInvPoly_coeff,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Left inverse identity on polynomials: `sumuduPolyInvPoly (sumuduPolyFwdPoly Q) = Q`. -/
theorem sumuduPolyInvPoly_comp_sumuduPolyFwdPoly (Q : Polynomial ℝ) :
    sumuduPolyInvPoly (sumuduPolyFwdPoly Q) = Q := by
  ext n
  rw [sumuduPolyInvPoly_coeff, sumuduPolyFwdPoly_coeff,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Right inverse property of `PaperLib.SumuduTransform.sumuduPolyInv` under
`PaperLib.SumuduTransform.sumuduTransform`:
$\mathcal{S}(\mathcal{S}_{\mathrm{poly}}^{-1} P)(u) = P(u)$. -/
theorem sumuduTransform_sumuduPolyInv (P : Polynomial ℝ) (u : ℝ) :
    sumuduTransform (sumuduPolyInv P) u = P.eval u := by
  rw [sumuduPolyInv_def, sumuduTransform_polynomial,
    sumuduPolyFwdPoly_comp_sumuduPolyInvPoly]

/-- Left inverse property of `PaperLib.SumuduTransform.sumuduPolyInv` on polynomial transforms:
$(\mathcal{S}_{\mathrm{poly}}^{-1}(\mathcal{S}_{\mathrm{poly}} Q))(x) = Q(x)$. -/
theorem sumuduPolyInv_sumuduTransform_polynomial (Q : Polynomial ℝ) (x : ℝ) :
    sumuduPolyInv (sumuduPolyFwdPoly Q) x = Q.eval x := by
  rw [sumuduPolyInv_apply, sumuduPolyInvPoly_comp_sumuduPolyFwdPoly]

end ElementaryAndPolynomial

end PaperLib.SumuduTransform
