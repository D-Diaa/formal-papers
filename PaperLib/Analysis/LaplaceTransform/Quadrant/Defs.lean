module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PaperLib.Analysis.LaplaceTransform.AbelianTheorem
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bivariate Quadrant Laplace Transforms, Fubini Reductions, and Lerch Uniqueness

This module defines the bivariate Laplace transform and boundary normal-derivative Laplace
transforms on the open first quadrant $(0, \infty) \times (0, \infty) \subset \mathbb{R}^2$, and
proves Fubini iterated-integral reductions, linearity, dilation scaling, positive-cone and moment
integrability, and Banach-valued almost-everywhere and continuous bivariate Laplace uniqueness.

## Main declarations

- `posQuadrant`: the open first quadrant $(0, \infty) \times (0, \infty) \subset \mathbb{R}^2$
- `quadrantLaplace`, `QuadrantLaplaceIntegrableAt`: the Banach-valued bivariate quadrant Laplace
  transform and its Bochner integrability predicate
- `quadrantBoundaryLaplaceFst`, `quadrantBoundaryLaplaceSnd`: one-dimensional Laplace transforms
  of the normal partial derivatives along $\{0\} \times (0, \infty)$ and $(0, \infty) \times \{0\}$
- `complexQuadrantLaplace`, `complexBoundaryLaplaceFst`, `complexBoundaryLaplaceSnd`:
  complex-frequency bivariate and boundary Laplace transforms
- `planarLinMap`: continuous linear endomorphism $(u, v) \mapsto (a_{11} u + a_{12} v,
  a_{21} u + a_{22} v)$ on $\mathbb{R} \times \mathbb{R}$
- `ae_eq_zero_of_laplace_eq_zero_nat`, `ae_eq_of_quadrantLaplace_eq_nat`,
  `ae_eq_of_quadrantLaplace_eq`, `eqOn_of_quadrantLaplace_eq_nat_of_continuousOn`,
  `eqOn_of_quadrantLaplace_eq_of_continuousOn`: one- and two-dimensional Banach-valued Laplace
  uniqueness theorems
-/

@[expose] public section

section QuadrantLaplaceDefs

open MeasureTheory Set Filter
open scoped Topology

/-- The open positive quadrant $(0, \infty) \times (0, \infty) \subset \mathbb{R}^2$. -/
def posQuadrant : Set (ℝ × ℝ) :=
  Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)

/-- Unfolding equality for `posQuadrant` as `Ioi 0 ×ˢ Ioi 0`. -/
lemma posQuadrant_def : posQuadrant = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
  rfl

/-- Membership characterization of `posQuadrant`: a pair $p \in \mathbb{R}^2$ lies in
$(0, \infty)^2$ if and only if $0 < p.1$ and $0 < p.2$. -/
@[simp, grind =]
lemma mem_posQuadrant_iff {p : ℝ × ℝ} : p ∈ posQuadrant ↔ 0 < p.1 ∧ 0 < p.2 :=
  Iff.rfl

/-- The open positive quadrant `posQuadrant` is open in $\mathbb{R} \times \mathbb{R}$. -/
lemma isOpen_posQuadrant : IsOpen posQuadrant :=
  isOpen_Ioi.prod isOpen_Ioi

/-- The open positive quadrant `posQuadrant` is Borel measurable in
$\mathbb{R} \times \mathbb{R}$. -/
lemma measurableSet_posQuadrant : MeasurableSet posQuadrant :=
  measurableSet_Ioi.prod measurableSet_Ioi

/-- For a real normed space $E$, a map $f : \mathbb{R} \times \mathbb{R} \to E$, and frequencies
$x, y \in \mathbb{R}$, `quadrantLaplace` evaluates the bivariate quadrant Laplace transform
$\mathcal{L}_Q(f)(x, y) =
\iint_{(0, \infty)^2} \mathrm{e}^{-(x u + y v)} \cdot f(u, v) \, \mathrm{d}u \, \mathrm{d}v$. -/
noncomputable def quadrantLaplace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (x y : ℝ) : E :=
  ∫ p in posQuadrant, Real.exp (-(x * p.1 + y * p.2)) • f p

/-- Unfolding equality for `quadrantLaplace`. -/
lemma quadrantLaplace_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) :
    quadrantLaplace f = fun x y ↦ ∫ p in posQuadrant, Real.exp (-(x * p.1 + y * p.2)) • f p :=
  rfl

/-- Pointwise evaluation of `quadrantLaplace` as a Bochner integral over `posQuadrant`. -/
@[simp, grind =]
lemma quadrantLaplace_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (x y : ℝ) :
    quadrantLaplace f x y = ∫ p in posQuadrant, Real.exp (-(x * p.1 + y * p.2)) • f p :=
  (rfl)

/-- The bivariate quadrant Laplace transform of the zero function is zero at every $(x, y)$. -/
lemma quadrantLaplace_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : ℝ) :
    quadrantLaplace (0 : ℝ × ℝ → E) x y = 0 := by
  simp [quadrantLaplace_apply]

/-- For a real normed space $E$, a map $f : \mathbb{R} \times \mathbb{R} \to E$, and frequencies
$x, y \in \mathbb{R}$, `QuadrantLaplaceIntegrableAt` asserts that
$(u, v) \mapsto \mathrm{e}^{-(x u + y v)} \cdot f(u, v)$ is Bochner integrable on
$(0, \infty) \times (0, \infty)$ with respect to Lebesgue measure. -/
def QuadrantLaplaceIntegrableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (x y : ℝ) : Prop :=
  IntegrableOn (fun p : ℝ × ℝ ↦ Real.exp (-(x * p.1 + y * p.2)) • f p) posQuadrant volume

/-- Definitional equivalence characterizing `QuadrantLaplaceIntegrableAt` via `IntegrableOn` over
`posQuadrant`. -/
@[simp, grind =]
lemma quadrantLaplaceIntegrableAt_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (x y : ℝ) :
    QuadrantLaplaceIntegrableAt f x y ↔
      IntegrableOn (fun p : ℝ × ℝ ↦ Real.exp (-(x * p.1 + y * p.2)) • f p) posQuadrant volume :=
  Iff.rfl

/-- For a real normed space $E$, a map $f : \mathbb{R} \times \mathbb{R} \to E$, and a frequency
$y \in \mathbb{R}$, `quadrantBoundaryLaplaceFst` evaluates the one-dimensional Laplace transform
$\int_0^\infty \mathrm{e}^{-y v} \cdot \partial_1 f(0, v) \, \mathrm{d}v$ of the first-coordinate
normal derivative along the vertical axis $\{0\} \times (0, \infty)$. -/
noncomputable def quadrantBoundaryLaplaceFst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (y : ℝ) : E :=
  ∫ v in Ioi (0 : ℝ), Real.exp (-(y * v)) • deriv (fun u ↦ f (u, v)) 0

/-- Unfolding equality for `quadrantBoundaryLaplaceFst`. -/
lemma quadrantBoundaryLaplaceFst_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) :
    quadrantBoundaryLaplaceFst f =
      fun y ↦ ∫ v in Ioi (0 : ℝ), Real.exp (-(y * v)) • deriv (fun u ↦ f (u, v)) 0 :=
  rfl

/-- Pointwise evaluation of `quadrantBoundaryLaplaceFst` as a Bochner integral on $(0, \infty)$. -/
@[simp, grind =]
lemma quadrantBoundaryLaplaceFst_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (y : ℝ) :
    quadrantBoundaryLaplaceFst f y =
      ∫ v in Ioi (0 : ℝ), Real.exp (-(y * v)) • deriv (fun u ↦ f (u, v)) 0 :=
  (rfl)

/-- The vertical boundary normal-derivative Laplace transform of the zero function is zero. -/
lemma quadrantBoundaryLaplaceFst_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ℝ) :
    quadrantBoundaryLaplaceFst (0 : ℝ × ℝ → E) y = 0 := by
  simp [quadrantBoundaryLaplaceFst_apply]

/-- For a real normed space $E$, a map $f : \mathbb{R} \times \mathbb{R} \to E$, and a frequency
$x \in \mathbb{R}$, `quadrantBoundaryLaplaceSnd` evaluates the one-dimensional Laplace transform
$\int_0^\infty \mathrm{e}^{-x u} \cdot \partial_2 f(u, 0) \, \mathrm{d}u$ of the second-coordinate
normal derivative along the horizontal axis $(0, \infty) \times \{0\}$. -/
noncomputable def quadrantBoundaryLaplaceSnd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (x : ℝ) : E :=
  ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) • deriv (fun v ↦ f (u, v)) 0

/-- Unfolding equality for `quadrantBoundaryLaplaceSnd`. -/
lemma quadrantBoundaryLaplaceSnd_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) :
    quadrantBoundaryLaplaceSnd f =
      fun x ↦ ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) • deriv (fun v ↦ f (u, v)) 0 :=
  rfl

/-- Pointwise evaluation of `quadrantBoundaryLaplaceSnd` as a Bochner integral on $(0, \infty)$. -/
@[simp, grind =]
lemma quadrantBoundaryLaplaceSnd_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (x : ℝ) :
    quadrantBoundaryLaplaceSnd f x =
      ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) • deriv (fun v ↦ f (u, v)) 0 :=
  (rfl)

/-- The horizontal boundary normal-derivative Laplace transform of the zero function is zero. -/
lemma quadrantBoundaryLaplaceSnd_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℝ) :
    quadrantBoundaryLaplaceSnd (0 : ℝ × ℝ → E) x = 0 := by
  simp [quadrantBoundaryLaplaceSnd_apply]

/-- Swapping coordinates turns the vertical boundary Laplace transform `quadrantBoundaryLaplaceFst`
into the horizontal boundary Laplace transform `quadrantBoundaryLaplaceSnd`. -/
lemma quadrantBoundaryLaplaceFst_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (x : ℝ) :
    quadrantBoundaryLaplaceFst (fun p ↦ f p.swap) x = quadrantBoundaryLaplaceSnd f x := by
  rw [quadrantBoundaryLaplaceFst_apply, quadrantBoundaryLaplaceSnd_apply]
  rfl

end QuadrantLaplaceDefs

section ComplexQuadrantLaplace

open MeasureTheory Set Filter
open scoped Topology

/-- For $f : \mathbb{R} \times \mathbb{R} \to \mathbb{C}$ and complex frequencies
$x, y \in \mathbb{C}$, `complexQuadrantLaplace` evaluates the bivariate quadrant Laplace transform
$\iint_{(0, \infty)^2} \mathrm{e}^{-(x u + y v)} f(u, v) \, \mathrm{d}u \, \mathrm{d}v$. -/
noncomputable def complexQuadrantLaplace (f : ℝ × ℝ → ℂ) (x y : ℂ) : ℂ :=
  ∫ p in posQuadrant, Complex.exp (-(x * p.1 + y * p.2)) * f p

/-- Unfolding equality for `complexQuadrantLaplace`. -/
lemma complexQuadrantLaplace_def (f : ℝ × ℝ → ℂ) :
    complexQuadrantLaplace f =
      fun x y ↦ ∫ p in posQuadrant, Complex.exp (-(x * p.1 + y * p.2)) * f p :=
  rfl

/-- Pointwise evaluation of `complexQuadrantLaplace` as a Bochner integral over `posQuadrant`. -/
@[simp, grind =]
lemma complexQuadrantLaplace_apply (f : ℝ × ℝ → ℂ) (x y : ℂ) :
    complexQuadrantLaplace f x y =
      ∫ p in posQuadrant, Complex.exp (-(x * p.1 + y * p.2)) * f p :=
  (rfl)

/-- The complex bivariate quadrant Laplace transform of the zero function is zero. -/
lemma complexQuadrantLaplace_zero (x y : ℂ) :
    complexQuadrantLaplace 0 x y = 0 := by
  simp [complexQuadrantLaplace_apply]

/-- For $f : \mathbb{R} \times \mathbb{R} \to \mathbb{C}$ and $y \in \mathbb{C}$,
`complexBoundaryLaplaceFst` evaluates the boundary normal-derivative Laplace transform
$\int_0^\infty \mathrm{e}^{-y v} \partial_1 f(0, v) \, \mathrm{d}v$. -/
noncomputable def complexBoundaryLaplaceFst (f : ℝ × ℝ → ℂ) (y : ℂ) : ℂ :=
  ∫ v in Ioi (0 : ℝ), Complex.exp (-(y * v)) * deriv (fun u ↦ f (u, v)) 0

/-- Unfolding equality for `complexBoundaryLaplaceFst`. -/
lemma complexBoundaryLaplaceFst_def (f : ℝ × ℝ → ℂ) :
    complexBoundaryLaplaceFst f =
      fun y ↦ ∫ v in Ioi (0 : ℝ), Complex.exp (-(y * v)) * deriv (fun u ↦ f (u, v)) 0 :=
  rfl

/-- Pointwise evaluation of `complexBoundaryLaplaceFst` as an integral over $(0, \infty)$. -/
@[simp, grind =]
lemma complexBoundaryLaplaceFst_apply (f : ℝ × ℝ → ℂ) (y : ℂ) :
    complexBoundaryLaplaceFst f y =
      ∫ v in Ioi (0 : ℝ), Complex.exp (-(y * v)) * deriv (fun u ↦ f (u, v)) 0 :=
  (rfl)

/-- The complex vertical boundary Laplace transform of the zero function is zero. -/
lemma complexBoundaryLaplaceFst_zero (y : ℂ) :
    complexBoundaryLaplaceFst 0 y = 0 := by
  simp [complexBoundaryLaplaceFst_apply]

/-- For $f : \mathbb{R} \times \mathbb{R} \to \mathbb{C}$ and $x \in \mathbb{C}$,
`complexBoundaryLaplaceSnd` evaluates the boundary normal-derivative Laplace transform
$\int_0^\infty \mathrm{e}^{-x u} \partial_2 f(u, 0) \, \mathrm{d}u$. -/
noncomputable def complexBoundaryLaplaceSnd (f : ℝ × ℝ → ℂ) (x : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), Complex.exp (-(x * u)) * deriv (fun v ↦ f (u, v)) 0

/-- Unfolding equality for `complexBoundaryLaplaceSnd`. -/
lemma complexBoundaryLaplaceSnd_def (f : ℝ × ℝ → ℂ) :
    complexBoundaryLaplaceSnd f =
      fun x ↦ ∫ u in Ioi (0 : ℝ), Complex.exp (-(x * u)) * deriv (fun v ↦ f (u, v)) 0 :=
  rfl

/-- Pointwise evaluation of `complexBoundaryLaplaceSnd` as an integral over $(0, \infty)$. -/
@[simp, grind =]
lemma complexBoundaryLaplaceSnd_apply (f : ℝ × ℝ → ℂ) (x : ℂ) :
    complexBoundaryLaplaceSnd f x =
      ∫ u in Ioi (0 : ℝ), Complex.exp (-(x * u)) * deriv (fun v ↦ f (u, v)) 0 :=
  (rfl)

/-- The complex horizontal boundary Laplace transform of the zero function is zero. -/
lemma complexBoundaryLaplaceSnd_zero (x : ℂ) :
    complexBoundaryLaplaceSnd 0 x = 0 := by
  simp [complexBoundaryLaplaceSnd_apply]

/-- For a real-valued function $f : \mathbb{R}^2 \to \mathbb{R}$ and real frequencies
$x, y \in \mathbb{R}$, `complexQuadrantLaplace` agrees with the complex coercion of
`quadrantLaplace`. -/
lemma complexQuadrantLaplace_ofReal (f : ℝ × ℝ → ℝ) (x y : ℝ) :
    complexQuadrantLaplace (fun p ↦ (f p : ℂ)) x y = Complex.ofReal (quadrantLaplace f x y) := by
  rw [complexQuadrantLaplace_apply, quadrantLaplace_apply, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_posQuadrant fun p _ ↦ ?_
  rw [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp]
  push_cast
  rfl

private lemma deriv_complex_ofReal_comp (g : ℝ → ℝ) (t : ℝ) :
    deriv (fun u : ℝ ↦ (g u : ℂ)) t = Complex.ofReal (deriv g t) := by
  by_cases hg : DifferentiableAt ℝ g t
  · exact hg.hasDerivAt.ofReal_comp.deriv
  · have hgC : ¬ DifferentiableAt ℝ (fun u : ℝ ↦ (g u : ℂ)) t := by
      intro hC
      have hre : HasDerivAt g (deriv (fun u ↦ (g u : ℂ)) t).re t := by
        rw [hasDerivAt_iff_tendsto_slope]
        have hs := hasDerivAt_iff_tendsto_slope.mp hC.hasDerivAt
        refine (Complex.continuous_re.tendsto _).comp hs |>.congr'
          (Eventually.of_forall fun u ↦ ?_)
        rw [Function.comp_apply, slope_def_module, slope_def_module, ← Complex.ofReal_sub,
          Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re, smul_eq_mul]
      exact hg hre.differentiableAt
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hgC,
      Complex.ofReal_zero]

/-- For a real-valued function $f : \mathbb{R}^2 \to \mathbb{R}$ and real frequency $y \in
\mathbb{R}$, `complexBoundaryLaplaceFst` agrees with the complex coercion of
`quadrantBoundaryLaplaceFst`. -/
lemma complexBoundaryLaplaceFst_ofReal (f : ℝ × ℝ → ℝ) (y : ℝ) :
    complexBoundaryLaplaceFst (fun p ↦ (f p : ℂ)) y =
      Complex.ofReal (quadrantBoundaryLaplaceFst f y) := by
  rw [complexBoundaryLaplaceFst_apply, quadrantBoundaryLaplaceFst_apply,
    ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  rw [deriv_complex_ofReal_comp (fun u ↦ f (u, v)) 0, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_exp]
  push_cast
  rfl

/-- For a real-valued function $f : \mathbb{R}^2 \to \mathbb{R}$ and real frequency $x \in
\mathbb{R}$, `complexBoundaryLaplaceSnd` agrees with the complex coercion of
`quadrantBoundaryLaplaceSnd`. -/
lemma complexBoundaryLaplaceSnd_ofReal (f : ℝ × ℝ → ℝ) (x : ℝ) :
    complexBoundaryLaplaceSnd (fun p ↦ (f p : ℂ)) x =
      Complex.ofReal (quadrantBoundaryLaplaceSnd f x) := by
  rw [complexBoundaryLaplaceSnd_apply, quadrantBoundaryLaplaceSnd_apply,
    ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [deriv_complex_ofReal_comp (fun v ↦ f (u, v)) 0, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_exp]
  push_cast
  rfl

/-- Every constant function $p \mapsto c$ into a real normed space $E$ is quadrant-Laplace
integrable at all positive frequencies $x > 0$ and $y > 0$. -/
lemma quadrantLaplaceIntegrableAt_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    QuadrantLaplaceIntegrableAt (fun _ ↦ c) x y := by
  rw [quadrantLaplaceIntegrableAt_iff, posQuadrant_def, IntegrableOn,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hprod : Integrable (fun p : ℝ × ℝ ↦
      Real.exp (-(x * p.1)) * Real.exp (-(y * p.2)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (integrableOn_exp_neg_mul_Ioi hx).integrable.mul_prod
      (integrableOn_exp_neg_mul_Ioi hy).integrable
  refine (hprod.smul_const c).congr (Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [← Real.exp_add, neg_add]

/-- Non-vacuity witness for `QuadrantLaplaceIntegrableAt`: there exists a nonzero function
$f : \mathbb{R}^2 \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$ satisfying
`QuadrantLaplaceIntegrableAt f x y`. -/
lemma exists_quadrantLaplaceIntegrableAt :
    ∃ (f : ℝ × ℝ → ℝ) (x y : ℝ), f ≠ 0 ∧ QuadrantLaplaceIntegrableAt f x y := by
  refine ⟨fun _ ↦ 1, 1, 1, ?_,
    quadrantLaplaceIntegrableAt_const 1 zero_lt_one zero_lt_one⟩
  intro h
  have h1 : (1 : ℝ) = 0 := congr_fun h (0, 0)
  norm_num at h1

/-- Non-tautology witness for `QuadrantLaplaceIntegrableAt`: there exist
$f : \mathbb{R}^2 \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$ failing
`QuadrantLaplaceIntegrableAt f x y`. -/
lemma exists_not_quadrantLaplaceIntegrableAt :
    ∃ (f : ℝ × ℝ → ℝ) (x y : ℝ), ¬ QuadrantLaplaceIntegrableAt f x y := by
  refine ⟨fun _ ↦ 1, 0, 0, ?_⟩
  rw [quadrantLaplaceIntegrableAt_iff]
  simp only [zero_mul, add_zero, neg_zero, Real.exp_zero, one_smul]
  have hvol : volume posQuadrant = ⊤ := by
    rw [posQuadrant_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioi,
      ENNReal.top_mul_top]
  rw [integrableOn_const_iff]
  simp [hvol]

end ComplexQuadrantLaplace

section PlanarLinearMap

/-- Continuous linear map $(u, v) \mapsto (a_{11} u + a_{12} v, a_{21} u + a_{22} v)$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def planarLinMap (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (a₁₁, a₂₁) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (a₁₂, a₂₂)

/-- Unfolding equality for `planarLinMap` in terms of coordinate projections. -/
lemma planarLinMap_def (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    planarLinMap a₁₁ a₁₂ a₂₁ a₂₂ =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (a₁₁, a₂₁) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (a₁₂, a₂₂) :=
  rfl

/-- Coordinate evaluation of `planarLinMap` on $p = (p.1, p.2) \in \mathbb{R} \times \mathbb{R}$. -/
@[simp, grind =]
lemma planarLinMap_apply (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (p : ℝ × ℝ) :
    planarLinMap a₁₁ a₁₂ a₂₁ a₂₂ p = (a₁₁ * p.1 + a₁₂ * p.2, a₂₁ * p.1 + a₂₂ * p.2) := by
  ext <;> simp [planarLinMap_def, mul_comm]

/-- The determinant of `planarLinMap` equals $a_{11} a_{22} - a_{12} a_{21}$. -/
lemma det_planarLinMap (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    (planarLinMap a₁₁ a₁₂ a₂₁ a₂₂).det = a₁₁ * a₂₂ - a₁₂ * a₂₁ := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun w ↦ (w 0, w 1)
      invFun := fun p ↦ ![p.1, p.2]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun w ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  let b := (Pi.basisFun ℝ (Fin 2)).map e
  change LinearMap.det (planarLinMap a₁₁ a₁₂ a₂₁ a₂₂).toLinearMap = _
  rw [← LinearMap.det_toMatrix b]
  have hM : LinearMap.toMatrix b b (planarLinMap a₁₁ a₁₂ a₂₁ a₂₂).toLinearMap =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => a₁₁
        | 0, 1 => a₁₂
        | 1, 0 => a₂₁
        | 1, 1 => a₂₂ := by
    have he : ∀ w, e w = (w 0, w 1) := fun _ ↦ rfl
    have he_symm : ∀ p, e.symm p = ![p.1, p.2] := fun _ ↦ rfl
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b, LinearMap.toMatrix_apply, he, he_symm]
  rw [hM, Matrix.det_fin_two]
  rfl

end PlanarLinearMap

section QuadrantLaplaceFubiniLinearity

open MeasureTheory Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrating any map $f : \mathbb{R} \times \mathbb{R} \to E$ into a real normed space $E$
against the quadrant Laplace kernel over $[0, \infty)^2$ coincides with `quadrantLaplace` at
$(x, y)$ over $(0, \infty)^2$. -/
theorem quadrantLaplace_eq_integral_Ici_prod (f : ℝ × ℝ → E) (x y : ℝ) :
    quadrantLaplace f x y =
      ∫ p in Ici (0 : ℝ) ×ˢ Ici (0 : ℝ), Real.exp (-(x * p.1 + y * p.2)) • f p := by
  rw [quadrantLaplace_apply, posQuadrant_def, Measure.volume_eq_prod,
    ← Measure.prod_restrict, ← Measure.prod_restrict]
  have hIoi : (volume.restrict (Ioi (0 : ℝ))) = volume.restrict (Ici (0 : ℝ)) := by
    exact Measure.restrict_congr_set Ioi_ae_eq_Ici
  rw [hIoi]

/-- Fubini reduction of `quadrantLaplace` for a map into a real normed space $E$, integrating
$v \in (0, \infty)$ inside and $u \in (0, \infty)$ outside. -/
theorem quadrantLaplace_eq_iterated_fst {f : ℝ × ℝ → E} {x y : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f x y) :
    quadrantLaplace f x y =
      ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) •
        ∫ v in Ioi (0 : ℝ), Real.exp (-(y * v)) • f (u, v) := by
  rw [quadrantLaplaceIntegrableAt_iff, posQuadrant_def, Measure.volume_eq_prod] at hf
  rw [quadrantLaplace_apply, posQuadrant_def, Measure.volume_eq_prod, setIntegral_prod _ hf]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  rw [smul_smul, ← Real.exp_add, neg_add]

/-- Coordinate swap symmetry of `QuadrantLaplaceIntegrableAt`. -/
lemma QuadrantLaplaceIntegrableAt.swap {f : ℝ × ℝ → E} {x y : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f y x) :
    QuadrantLaplaceIntegrableAt (fun p ↦ f p.swap) x y := by
  rw [quadrantLaplaceIntegrableAt_iff, posQuadrant_def, Measure.volume_eq_prod] at hf ⊢
  refine hf.swap.congr_fun (fun p _ ↦ ?_) (measurableSet_Ioi.prod measurableSet_Ioi)
  dsimp only [Function.comp_apply, Prod.swap]
  rw [add_comm]

/-- Swapping coordinates $(u, v) \mapsto (v, u)$ exchanges the frequencies $(x, y) \mapsto (y, x)$
in `quadrantLaplace`. -/
theorem quadrantLaplace_swap (f : ℝ × ℝ → E) (x y : ℝ) :
    quadrantLaplace (fun p ↦ f p.swap) x y = quadrantLaplace f y x := by
  rw [quadrantLaplace_apply, quadrantLaplace_apply, posQuadrant_def, Measure.volume_eq_prod,
    ← setIntegral_prod_swap (Ioi (0 : ℝ)) (Ioi (0 : ℝ))]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun p _ ↦ ?_
  dsimp only [Prod.swap]
  rw [add_comm]

/-- Fubini reduction of `quadrantLaplace` for a map into a real normed space $E$, integrating
$u \in (0, \infty)$ inside and $v \in (0, \infty)$ outside. -/
theorem quadrantLaplace_eq_iterated_snd {f : ℝ × ℝ → E} {x y : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f x y) :
    quadrantLaplace f x y =
      ∫ v in Ioi (0 : ℝ), Real.exp (-(y * v)) •
        ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) • f (u, v) := by
  rw [← quadrantLaplace_swap, quadrantLaplace_eq_iterated_fst hf.swap]
  rfl

/-- Functions that agree almost everywhere on `posQuadrant` have equal bivariate quadrant Laplace
transforms at every $(x, y)$. -/
lemma quadrantLaplace_congr_ae {f g : ℝ × ℝ → E}
    (hfg : f =ᵐ[volume.restrict posQuadrant] g) (x y : ℝ) :
    quadrantLaplace f x y = quadrantLaplace g x y := by
  rw [quadrantLaplace_apply, quadrantLaplace_apply]
  refine integral_congr_ae (hfg.mono fun p hp ↦ ?_)
  dsimp only
  rw [hp]

/-- Functions that agree pointwise on `posQuadrant` have equal bivariate quadrant Laplace
transforms at every $(x, y)$. -/
lemma quadrantLaplace_congr {f g : ℝ × ℝ → E} (hfg : EqOn f g posQuadrant) (x y : ℝ) :
    quadrantLaplace f x y = quadrantLaplace g x y :=
  quadrantLaplace_congr_ae
    ((ae_restrict_iff' measurableSet_posQuadrant).mpr (Eventually.of_forall hfg)) x y

/-- Closure of `QuadrantLaplaceIntegrableAt` under pointwise addition. -/
lemma QuadrantLaplaceIntegrableAt.add {f g : ℝ × ℝ → E} {x y : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f x y) (hg : QuadrantLaplaceIntegrableAt g x y) :
    QuadrantLaplaceIntegrableAt (f + g) x y := by
  rw [quadrantLaplaceIntegrableAt_iff] at hf hg ⊢
  refine (hf.add hg).congr_fun (fun p _ ↦ ?_) measurableSet_posQuadrant
  simp [smul_add]

/-- Closure of `QuadrantLaplaceIntegrableAt` under pointwise subtraction. -/
lemma QuadrantLaplaceIntegrableAt.sub {f g : ℝ × ℝ → E} {x y : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f x y) (hg : QuadrantLaplaceIntegrableAt g x y) :
    QuadrantLaplaceIntegrableAt (f - g) x y := by
  rw [quadrantLaplaceIntegrableAt_iff] at hf hg ⊢
  refine (hf.sub hg).congr_fun (fun p _ ↦ ?_) measurableSet_posQuadrant
  simp [smul_sub]

/-- Closure of `QuadrantLaplaceIntegrableAt` under pointwise negation. -/
lemma QuadrantLaplaceIntegrableAt.neg {f : ℝ × ℝ → E} {x y : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f x y) :
    QuadrantLaplaceIntegrableAt (-f) x y := by
  rw [quadrantLaplaceIntegrableAt_iff] at hf ⊢
  refine hf.neg.congr_fun (fun p _ ↦ ?_) measurableSet_posQuadrant
  simp

/-- Closure of `QuadrantLaplaceIntegrableAt` under real scalar multiplication. -/
lemma QuadrantLaplaceIntegrableAt.smul {f : ℝ × ℝ → E} {x y : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f x y) (c : ℝ) :
    QuadrantLaplaceIntegrableAt (c • f) x y := by
  rw [quadrantLaplaceIntegrableAt_iff] at hf ⊢
  refine (hf.smul c).congr (Eventually.of_forall fun p ↦ ?_)
  dsimp only [Pi.smul_apply]
  rw [smul_comm]

/-- Negation equivariance of `quadrantLaplace`: $\mathcal{L}_Q(-f)(x, y) = -\mathcal{L}_Q(f)(x, y)$
for every $f : \mathbb{R}^2 \to E$ and $(x, y) \in \mathbb{R}^2$. -/
lemma quadrantLaplace_neg (f : ℝ × ℝ → E) (x y : ℝ) :
    quadrantLaplace (-f) x y = -quadrantLaplace f x y := by
  rw [quadrantLaplace_apply, quadrantLaplace_apply, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_posQuadrant fun p _ ↦ ?_
  simp

/-- Real scalar homogeneity of `quadrantLaplace`: $\mathcal{L}_Q(c \cdot f)(x, y) =
c \cdot \mathcal{L}_Q(f)(x, y)$ for every $c \in \mathbb{R}$, $f : \mathbb{R}^2 \to E$, and
$(x, y) \in \mathbb{R}^2$. -/
lemma quadrantLaplace_smul (c : ℝ) (f : ℝ × ℝ → E) (x y : ℝ) :
    quadrantLaplace (c • f) x y = c • quadrantLaplace f x y := by
  rw [quadrantLaplace_apply, quadrantLaplace_apply, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_posQuadrant fun p _ ↦ ?_
  dsimp only [Pi.smul_apply]
  rw [smul_comm]

/-- For maps $f, g : \mathbb{R} \times \mathbb{R} \to E$ into a real normed space $E$ that are
quadrant-Laplace integrable at $(x, y)$, `quadrantLaplace` preserves addition:
$\mathcal{L}_Q(f + g)(x, y) = \mathcal{L}_Q(f)(x, y) + \mathcal{L}_Q(g)(x, y)$. -/
theorem quadrantLaplace_add {f g : ℝ × ℝ → E} {x y : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f x y) (hg : QuadrantLaplaceIntegrableAt g x y) :
    quadrantLaplace (f + g) x y = quadrantLaplace f x y + quadrantLaplace g x y := by
  rw [quadrantLaplace_apply, quadrantLaplace_apply, quadrantLaplace_apply,
    ← integral_add hf hg]
  refine setIntegral_congr_fun measurableSet_posQuadrant fun p _ ↦ ?_
  simp [smul_add]

/-- For maps $f, g : \mathbb{R} \times \mathbb{R} \to E$ into a real normed space $E$ that are
quadrant-Laplace integrable at $(x, y)$, `quadrantLaplace` preserves subtraction:
$\mathcal{L}_Q(f - g)(x, y) = \mathcal{L}_Q(f)(x, y) - \mathcal{L}_Q(g)(x, y)$. -/
theorem quadrantLaplace_sub {f g : ℝ × ℝ → E} {x y : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f x y) (hg : QuadrantLaplaceIntegrableAt g x y) :
    quadrantLaplace (f - g) x y = quadrantLaplace f x y - quadrantLaplace g x y := by
  rw [quadrantLaplace_apply, quadrantLaplace_apply, quadrantLaplace_apply,
    ← integral_sub hf hg]
  refine setIntegral_congr_fun measurableSet_posQuadrant fun p _ ↦ ?_
  simp [smul_sub]

end QuadrantLaplaceFubiniLinearity

section QuadrantLaplaceScalingAndCone

open MeasureTheory Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Dilation scaling of the bivariate quadrant Laplace transform on a real normed space $E$:
for $a, b > 0$, $\mathcal{L}_Q((u, v) \mapsto f(a u, b v))(x, y) =
(a b)^{-1} \cdot \mathcal{L}_Q(f)(x / a, y / b)$. -/
theorem quadrantLaplace_scale (f : ℝ × ℝ → E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    quadrantLaplace (fun p ↦ f (a * p.1, b * p.2)) x y =
      (a * b)⁻¹ • quadrantLaplace f (x / a) (y / b) := by
  let L := planarLinMap a 0 0 b
  have hL_p : ∀ p : ℝ × ℝ, L p = (a * p.1, b * p.2) := fun p ↦ by simp [L]
  have hL_inj : InjOn L posQuadrant := by
    intro p _ q _ hpq
    simp only [hL_p, Prod.mk.injEq] at hpq
    exact Prod.ext (mul_left_cancel₀ ha.ne' hpq.1) (mul_left_cancel₀ hb.ne' hpq.2)
  have hL_img : L '' posQuadrant = posQuadrant := by
    ext ⟨u, v⟩
    simp only [mem_image, mem_posQuadrant_iff, hL_p, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨u₀, v₀, ⟨hu₀, hv₀⟩, rfl, rfl⟩
      exact ⟨mul_pos ha hu₀, mul_pos hb hv₀⟩
    · rintro ⟨hu, hv⟩
      exact ⟨u / a, v / b, ⟨div_pos hu ha, div_pos hv hb⟩,
        mul_div_cancel₀ u ha.ne', mul_div_cancel₀ v hb.ne'⟩
  have hjac := integral_image_eq_integral_abs_det_fderiv_smul
    (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
    measurableSet_posQuadrant (fun p _ ↦ L.hasFDerivAt.hasFDerivWithinAt) hL_inj
    (fun q : ℝ × ℝ ↦ Real.exp (-((x / a) * q.1 + (y / b) * q.2)) • f q)
  rw [← Measure.volume_eq_prod, hL_img] at hjac
  have hdet : |L.det| = a * b := by
    rw [det_planarLinMap, mul_zero, sub_zero, abs_of_pos (mul_pos ha hb)]
  simp only [hdet, hL_p] at hjac
  have hrhs : (∫ p in posQuadrant, (a * b) •
        Real.exp (-((x / a) * (a * p.1) + (y / b) * (b * p.2))) • f (a * p.1, b * p.2)) =
      (a * b) • quadrantLaplace (fun p ↦ f (a * p.1, b * p.2)) x y := by
    rw [quadrantLaplace_apply, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_posQuadrant fun p _ ↦ ?_
    have ha_cancel : x / a * (a * p.1) = x * p.1 := by field_simp [ha.ne']
    have hb_cancel : y / b * (b * p.2) = y * p.2 := by field_simp [hb.ne']
    rw [ha_cancel, hb_cancel]
  rw [quadrantLaplace_apply f (x / a) (y / b), hjac, hrhs, smul_smul,
    inv_mul_cancel₀ (mul_pos ha hb).ne', one_smul]

/-- Positive-cone monotonicity of `QuadrantLaplaceIntegrableAt`: integrability at $(x_0, y_0)$
implies integrability at $(x, y)$ whenever $x_0 \le x$ and $y_0 \le y$. -/
theorem QuadrantLaplaceIntegrableAt.mono {f : ℝ × ℝ → E} {x₀ y₀ x y : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f x₀ y₀) (hx : x₀ ≤ x) (hy : y₀ ≤ y) :
    QuadrantLaplaceIntegrableAt f x y := by
  rw [quadrantLaplaceIntegrableAt_iff] at hf ⊢
  have h_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ Real.exp (-(x * p.1 + y * p.2)) • f p)
      (volume.restrict posQuadrant) := by
    have heq : (fun p : ℝ × ℝ ↦ Real.exp (-(x * p.1 + y * p.2)) • f p) =
        fun p : ℝ × ℝ ↦ Real.exp (-((x - x₀) * p.1 + (y - y₀) * p.2)) •
          (Real.exp (-(x₀ * p.1 + y₀ * p.2)) • f p) := by
      ext p
      rw [smul_smul, ← Real.exp_add]
      congr 2
      ring
    rw [heq]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).smul hf.aestronglyMeasurable
  refine hf.norm.mono' h_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_posQuadrant] with p hp
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  rcases mem_posQuadrant_iff.mp hp with ⟨hp1, hp2⟩
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)

private lemma pow_mul_exp_neg_le_factorial_div_pow {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t)
    (m : ℕ) :
    t ^ m * Real.exp (-(δ * t)) ≤ (m.factorial : ℝ) / δ ^ m := by
  have h1 := Real.pow_div_factorial_le_exp (δ * t) (mul_nonneg hδ.le ht) m
  have h2 : (δ ^ m * t ^ m) / (m.factorial : ℝ) * Real.exp (-(δ * t)) ≤ 1 := by
    rw [← mul_pow]
    calc (δ * t) ^ m / (m.factorial : ℝ) * Real.exp (-(δ * t))
        ≤ Real.exp (δ * t) * Real.exp (-(δ * t)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [le_div_iff₀ (pow_pos hδ m)]
  have hm_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h3 := mul_le_mul_of_nonneg_right h2 hm_pos.le
  calc t ^ m * Real.exp (-(δ * t)) * δ ^ m
      = (δ ^ m * t ^ m / (m.factorial : ℝ) * Real.exp (-(δ * t))) * (m.factorial : ℝ) := by
        field_simp [hm_pos.ne']
    _ ≤ 1 * (m.factorial : ℝ) := h3
    _ = (m.factorial : ℝ) := one_mul _

/-- On the strict positive cone $x > x_0, y > y_0$, quadrant-Laplace integrability of $f$ at
$(x_0, y_0)$ implies quadrant-Laplace integrability of every monomial moment
$(u, v) \mapsto (u^m v^n) \cdot f(u, v)$ at $(x, y)$. -/
theorem QuadrantLaplaceIntegrableAt.pow_mul_pow_smul {f : ℝ × ℝ → E} {x₀ y₀ x y : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f x₀ y₀) (hx : x₀ < x) (hy : y₀ < y) (m n : ℕ) :
    QuadrantLaplaceIntegrableAt (fun p ↦ (p.1 ^ m * p.2 ^ n) • f p) x y := by
  rw [quadrantLaplaceIntegrableAt_iff] at hf ⊢
  set δ₁ := x - x₀
  set δ₂ := y - y₀
  have hδ₁ : 0 < δ₁ := sub_pos.mpr hx
  have hδ₂ : 0 < δ₂ := sub_pos.mpr hy
  set C := ((m.factorial : ℝ) / δ₁ ^ m) * ((n.factorial : ℝ) / δ₂ ^ n)
  have hexp_split : ∀ p : ℝ × ℝ, Real.exp (-(x * p.1 + y * p.2)) =
      Real.exp (-(δ₁ * p.1 + δ₂ * p.2)) * Real.exp (-(x₀ * p.1 + y₀ * p.2)) := fun p ↦ by
    rw [← Real.exp_add]
    congr 1
    simp only [δ₁, δ₂]
    ring
  have h_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ Real.exp (-(x * p.1 + y * p.2)) • (p.1 ^ m * p.2 ^ n) • f p)
      (volume.restrict posQuadrant) := by
    have heq : (fun p : ℝ × ℝ ↦ Real.exp (-(x * p.1 + y * p.2)) • (p.1 ^ m * p.2 ^ n) • f p) =
        fun p : ℝ × ℝ ↦ (p.1 ^ m * p.2 ^ n * Real.exp (-(δ₁ * p.1 + δ₂ * p.2))) •
          (Real.exp (-(x₀ * p.1 + y₀ * p.2)) • f p) := by
      ext p
      rw [smul_smul, smul_smul, hexp_split p]
      congr 1
      ring
    rw [heq]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).smul hf.aestronglyMeasurable
  refine (hf.norm.const_mul C).mono' h_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_posQuadrant] with p hp
  rcases mem_posQuadrant_iff.mp hp with ⟨hp1, hp2⟩
  have hu := pow_mul_exp_neg_le_factorial_div_pow hδ₁ hp1.le m
  have hv := pow_mul_exp_neg_le_factorial_div_pow hδ₂ hp2.le n
  have hprod_le : (p.1 ^ m * p.2 ^ n) * Real.exp (-(δ₁ * p.1 + δ₂ * p.2)) ≤ C := by
    calc (p.1 ^ m * p.2 ^ n) * Real.exp (-(δ₁ * p.1 + δ₂ * p.2))
        = (p.1 ^ m * Real.exp (-(δ₁ * p.1))) * (p.2 ^ n * Real.exp (-(δ₂ * p.2))) := by
          rw [neg_add, Real.exp_add]; ring
      _ ≤ ((m.factorial : ℝ) / δ₁ ^ m) * ((n.factorial : ℝ) / δ₂ ^ n) :=
          mul_le_mul hu hv (by positivity) (by positivity)
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
    abs_of_pos (mul_pos (pow_pos hp1 m) (pow_pos hp2 n)), hexp_split p]
  calc Real.exp (-(δ₁ * p.1 + δ₂ * p.2)) * Real.exp (-(x₀ * p.1 + y₀ * p.2)) *
        ((p.1 ^ m * p.2 ^ n) * ‖f p‖)
      = ((p.1 ^ m * p.2 ^ n) * Real.exp (-(δ₁ * p.1 + δ₂ * p.2))) *
          (Real.exp (-(x₀ * p.1 + y₀ * p.2)) * ‖f p‖) := by ring
    _ ≤ C * (Real.exp (-(x₀ * p.1 + y₀ * p.2)) * ‖f p‖) :=
        mul_le_mul_of_nonneg_right hprod_le (by positivity)

/-- `QuadrantLaplaceIntegrableAt` is invariant under almost-everywhere equality on `posQuadrant`. -/
lemma QuadrantLaplaceIntegrableAt.congr_ae {f g : ℝ × ℝ → E} {x y : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f x y) (hfg : f =ᵐ[volume.restrict posQuadrant] g) :
    QuadrantLaplaceIntegrableAt g x y := by
  rw [quadrantLaplaceIntegrableAt_iff] at hf ⊢
  refine hf.congr (hfg.mono fun p hp ↦ ?_)
  dsimp only
  rw [hp]

end QuadrantLaplaceScalingAndCone

section UnivariateLaplaceUniqueness

open MeasureTheory Set Filter
open scoped Topology

private lemma ae_eq_zero_of_forall_setIntegral_Ioc_zero {w : ℝ → ℝ}
    (hw : IntegrableOn w (Ioi 0))
    (hIoc : ∀ b : ℝ, 0 < b → ∫ s in Ioc 0 b, w s = 0)
    (hIoi : ∫ s in Ioi 0, w s = 0) :
    w =ᵐ[volume.restrict (Ioi 0)] 0 := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hw_μ : Integrable w μ := hw
  have hIic : ∀ b : ℝ, ∫ s in Iic b, w s ∂μ = 0 := fun b ↦ by
    rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
    rcases le_or_gt b 0 with hb | hb
    · rw [Ioc_eq_empty (not_lt.mpr hb), Measure.restrict_empty, integral_zero_measure]
    · exact hIoc b hb
  have h_all : ∀ s : Set ℝ, MeasurableSet s → ∫ x in s, w x ∂μ = 0 := by
    intro s hs
    have hgen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom (range Iic) :=
      (BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Iic (α := ℝ))
    refine MeasurableSpace.induction_on_inter hgen isPiSystem_Iic
      (C := fun t _ ↦ ∫ x in t, w x ∂μ = 0) ?_ ?_ ?_ ?_ s hs
    · simp
    · rintro _ ⟨b, rfl⟩
      exact hIic b
    · intro t ht h_int_t
      have hsum := integral_add_compl ht hw_μ
      have huniv : ∫ x, w x ∂μ = 0 := hIoi
      rw [h_int_t, zero_add, huniv] at hsum
      exact hsum
    · intro g hg_disj hg_meas hg_zero
      rw [integral_iUnion hg_meas hg_disj hw_μ.integrableOn]
      simp [hg_zero]
  exact hw_μ.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ h_all s hs

private lemma ae_eq_zero_of_laplace_eq_zero_nat_real {h : ℝ → ℝ} {s₀ : ℝ}
    (hint : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * h t) (Ioi 0))
    (hlap : ∀ n : ℕ, ∫ t in Ioi 0, Real.exp (-((s₀ + n) * t)) * h t = 0) :
    h =ᵐ[volume.restrict (Ioi 0)] 0 := by
  let w : ℝ → ℝ := fun t ↦ Real.exp (-(s₀ * t)) * h t
  have hw_int : Integrable w (volume.restrict (Ioi (0 : ℝ))) := hint
  have hIoc : ∀ b : ℝ, 0 < b → ∫ t in Ioc 0 b, w t = 0 := fun b _ ↦ by
    let ψ : ℕ → ℝ → ℝ := fun k u ↦
      min 1 (max 0 (((k : ℝ) + 1) * (u - Real.exp (-b)) + 1))
    have hψ_cont : ∀ k, Continuous (ψ k) := fun k ↦ by fun_prop
    have hψ_zero : ∀ k, ∫ t in Ioi (0 : ℝ), ψ k (Real.exp (-t)) * w t = 0 := fun k ↦ by
      have heq : (fun t ↦ ψ k (Real.exp (-t)) * w t) =
          fun t ↦ Real.exp (-(s₀ * t)) * ψ k (Real.exp (-t)) * h t := by
        ext t; simp only [w]; ring
      simp_rw [heq]
      exact integral_exp_neg_mul_comp_exp_eq_zero_of_continuous (hψ_cont k) hint hlap
    have h_meas : ∀ k, AEStronglyMeasurable (fun t ↦ ψ k (Real.exp (-t)) * w t)
        (volume.restrict (Ioi 0)) := fun k ↦
      ((hψ_cont k).comp (by fun_prop)).aestronglyMeasurable.mul hw_int.aestronglyMeasurable
    have h_bound : ∀ k, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        ‖ψ k (Real.exp (-t)) * w t‖ ≤ ‖w t‖ := fun k ↦ by
      refine Eventually.of_forall fun t ↦ ?_
      have h0 : 0 ≤ ψ k (Real.exp (-t)) := le_min zero_le_one (le_max_left 0 _)
      have h1 : ψ k (Real.exp (-t)) ≤ 1 := min_le_left 1 _
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h0]
      exact mul_le_of_le_one_left (norm_nonneg _) h1
    have h_lim : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        Tendsto (fun k ↦ ψ k (Real.exp (-t)) * w t) atTop
          (𝓝 ((Iic b).indicator w t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rcases le_or_gt t b with htb | hbt
      · have hexp : 0 ≤ Real.exp (-t) - Real.exp (-b) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg htb))
        have hψ_one : ∀ k : ℕ, ψ k (Real.exp (-t)) = 1 := fun k ↦ by
          have hk : 1 ≤ ((k : ℝ) + 1) * (Real.exp (-t) - Real.exp (-b)) + 1 := by
            linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) hexp]
          simp only [ψ, max_eq_right (zero_le_one.trans hk), min_eq_left hk]
        simp only [hψ_one, one_mul, indicator_of_mem (mem_Iic.mpr htb), tendsto_const_nhds]
      · have hexp : Real.exp (-t) - Real.exp (-b) < 0 :=
          sub_neg.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hbt))
        have hψ_ev : ∀ᶠ k : ℕ in atTop, ψ k (Real.exp (-t)) * w t = 0 := by
          have h_atBot :
              Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * (Real.exp (-t) - Real.exp (-b)) + 1)
              atTop atBot :=
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const_of_neg
              hexp |>.atBot_add tendsto_const_nhds
          filter_upwards [h_atBot.eventually (eventually_le_atBot 0)] with k hk
          simp only [ψ, max_eq_left hk, min_eq_right zero_le_one, zero_mul]
        rw [indicator_of_notMem (by simp [not_le.mpr hbt])]
        exact tendsto_const_nhds.congr' (hψ_ev.mono fun _ hk ↦ hk.symm)
    have htend := tendsto_integral_of_dominated_convergence (fun t ↦ ‖w t‖)
      h_meas hw_int.norm h_bound h_lim
    simp only [hψ_zero] at htend
    have hind : (∫ t in Ioi (0 : ℝ), (Iic b).indicator w t) = ∫ t in Ioc 0 b, w t := by
      rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioi]
    rw [hind] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hIoi : ∫ t in Ioi 0, w t = 0 := by
    simpa [w] using hlap 0
  have hw_ae := ae_eq_zero_of_forall_setIntegral_Ioc_zero hint hIoc hIoi
  refine hw_ae.mono fun t ht ↦ ?_
  dsimp only [w, Pi.zero_apply] at ht ⊢
  exact (mul_eq_zero.mp ht).resolve_left (Real.exp_pos _).ne'

/-- One-dimensional almost-everywhere Lerch uniqueness for Banach-valued Laplace transforms on
$(0, \infty)$: if $t \mapsto \mathrm{e}^{-s_0 t} \cdot h(t)$ is Bochner integrable on $(0, \infty)$
and $\int_0^\infty \mathrm{e}^{-(s_0 + n) t} \cdot h(t)\,\mathrm{d}t = 0$ for all
$n \in \mathbb{N}$,
then $h = 0$ almost everywhere on $(0, \infty)$. -/
theorem ae_eq_zero_of_laplace_eq_zero_nat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {h : ℝ → E} {s₀ : ℝ}
    (hint : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) • h t) (Ioi 0))
    (hlap : ∀ n : ℕ, ∫ t in Ioi 0, Real.exp (-((s₀ + n) * t)) • h t = 0) :
    h =ᵐ[volume.restrict (Ioi 0)] 0 := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hh_meas : AEStronglyMeasurable h μ := by
    have heq : h = fun t ↦ Real.exp (s₀ * t) • (Real.exp (-(s₀ * t)) • h t) := by
      ext t
      rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    rw [heq]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).smul hint.aestronglyMeasurable
  rcases hh_meas.isSeparable_ae_range with ⟨u, hu_sep, hu_mem⟩
  refine ae_eq_zero_of_forall_dual_of_isSeparable ℝ hu_sep (fun c ↦ ?_) hu_mem
  have hc_int : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * c (h t)) (Ioi 0) := by
    refine (c.integrable_comp hint).congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [map_smul, smul_eq_mul]
  have hc_lap : ∀ n : ℕ, ∫ t in Ioi 0, Real.exp (-((s₀ + n) * t)) * c (h t) = 0 := fun n ↦ by
    have hn_int : IntegrableOn (fun t ↦ Real.exp (-((s₀ + n) * t)) • h t) (Ioi 0) := by
      have heq : (fun t ↦ Real.exp (-((s₀ + n) * t)) • h t) =
          fun t ↦ Real.exp (-(n * t)) • (Real.exp (-(s₀ * t)) • h t) := by
        ext t; rw [smul_smul, ← Real.exp_add]; congr 2; ring
      rw [heq]
      refine hint.norm.mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).smul hint.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp ht, Nat.cast_nonneg (α := ℝ) n]))
    have hcomm := c.integral_comp_comm hn_int
    have hcongr : (∫ t in Ioi 0, c (Real.exp (-((s₀ + n) * t)) • h t)) =
        ∫ t in Ioi 0, Real.exp (-((s₀ + n) * t)) * c (h t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    rw [← hcongr, hcomm, hlap n, map_zero]
  exact ae_eq_zero_of_laplace_eq_zero_nat_real hc_int hc_lap

end UnivariateLaplaceUniqueness

section QuadrantLaplaceUniqueness

open MeasureTheory Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma ae_eq_zero_of_quadrantLaplace_eq_zero_stronglyMeasurable
    {h : ℝ × ℝ → E} {x₀ y₀ : ℝ}
    (hsm : StronglyMeasurable h)
    (hint : QuadrantLaplaceIntegrableAt h x₀ y₀)
    (hlap : ∀ m n : ℕ, quadrantLaplace h (x₀ + m) (y₀ + n) = 0) :
    h =ᵐ[volume.restrict posQuadrant] 0 := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hprod_eq : volume.restrict posQuadrant = μ.prod μ := by
    rw [posQuadrant_def, Measure.volume_eq_prod, Measure.prod_restrict]
  let H : ℕ → ℝ → E := fun n u ↦ ∫ v in Ioi (0 : ℝ), Real.exp (-((y₀ + n) * v)) • h (u, v)
  have hH_ae_zero : ∀ n : ℕ, H n =ᵐ[μ] 0 := fun n ↦ by
    have hn_int : QuadrantLaplaceIntegrableAt h x₀ (y₀ + n) :=
      hint.mono le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hn_prod : Integrable (fun p : ℝ × ℝ ↦
        Real.exp (-(x₀ * p.1 + (y₀ + n) * p.2)) • h p) (μ.prod μ) := by
      rwa [← hprod_eq]
    have hslice_int : IntegrableOn (fun u ↦ Real.exp (-(x₀ * u)) • H n u) (Ioi 0) := by
      refine hn_prod.integral_prod_left.congr (Eventually.of_forall fun u ↦ ?_)
      dsimp only [H]
      rw [← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      rw [smul_smul, ← Real.exp_add, neg_add]
    have hslice_lap : ∀ m : ℕ, ∫ u in Ioi 0, Real.exp (-((x₀ + m) * u)) • H n u = 0 := fun m ↦ by
      have hmn : QuadrantLaplaceIntegrableAt h (x₀ + m) (y₀ + n) :=
        hint.mono (by linarith [Nat.cast_nonneg (α := ℝ) m])
          (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [← hlap m n, quadrantLaplace_eq_iterated_fst hmn]
    exact ae_eq_zero_of_laplace_eq_zero_nat hslice_int hslice_lap
  have h_base : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(x₀ * p.1 + y₀ * p.2)) • h p)
      (μ.prod μ) := by
    rwa [← hprod_eq]
  have hu_all : ∀ᵐ u ∂μ, (∀ n : ℕ, H n u = 0) ∧
      Integrable (fun v ↦ Real.exp (-(x₀ * u + y₀ * v)) • h (u, v)) μ :=
    (ae_all_iff.mpr hH_ae_zero).and h_base.prod_right_ae
  have hae_ae : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, h (u, v) = 0 := by
    refine hu_all.mono fun u ⟨hHu, huv_int⟩ ↦ ?_
    have hv_int : IntegrableOn (fun v ↦ Real.exp (-(y₀ * v)) • h (u, v)) (Ioi 0) := by
      have heq : (fun v ↦ Real.exp (-(y₀ * v)) • h (u, v)) =
          fun v ↦ Real.exp (x₀ * u) • (Real.exp (-(x₀ * u + y₀ * v)) • h (u, v)) := by
        ext v; rw [smul_smul, ← Real.exp_add]; congr 2; ring
      rw [heq]
      exact huv_int.smul (Real.exp (x₀ * u))
    exact ae_eq_zero_of_laplace_eq_zero_nat hv_int hHu
  have h_zero_meas : MeasurableSet {p : ℝ × ℝ | h p = 0} :=
    hsm.measurableSet_eq_fun stronglyMeasurable_zero
  have h_compl : (μ.prod μ) {p : ℝ × ℝ | h p ≠ 0} = 0 := by
    rw [← ae_iff]
    exact (Measure.ae_prod_iff_ae_ae h_zero_meas).mpr hae_ae
  rw [hprod_eq]
  exact ae_iff.mpr h_compl

/-- Bivariate quadrant Laplace uniqueness at integer shifts: if $f, g : \mathbb{R}^2 \to E$ are
quadrant-Laplace integrable at $(x_0, y_0)$ and $\mathcal{L}_Q(f)(x_0 + m, y_0 + n) =
\mathcal{L}_Q(g)(x_0 + m, y_0 + n)$ for all $m, n \in \mathbb{N}$, then $f = g$ almost everywhere
on $(0, \infty)^2$. -/
theorem ae_eq_of_quadrantLaplace_eq_nat {f g : ℝ × ℝ → E} {x₀ y₀ : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f x₀ y₀)
    (hg : QuadrantLaplaceIntegrableAt g x₀ y₀)
    (hlap : ∀ m n : ℕ, quadrantLaplace f (x₀ + m) (y₀ + n) =
      quadrantLaplace g (x₀ + m) (y₀ + n)) :
    f =ᵐ[volume.restrict posQuadrant] g := by
  let h := f - g
  have hh_int : QuadrantLaplaceIntegrableAt h x₀ y₀ := hf.sub hg
  have hh_meas : AEStronglyMeasurable h (volume.restrict posQuadrant) := by
    have heq : h = fun p : ℝ × ℝ ↦ Real.exp (x₀ * p.1 + y₀ * p.2) •
        (Real.exp (-(x₀ * p.1 + y₀ * p.2)) • h p) := by
      ext p; rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    rw [heq]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).smul hh_int.aestronglyMeasurable
  let h_mk := hh_meas.mk h
  have h_ae_mk : h =ᵐ[volume.restrict posQuadrant] h_mk := hh_meas.ae_eq_mk
  have hmk_int : QuadrantLaplaceIntegrableAt h_mk x₀ y₀ := hh_int.congr_ae h_ae_mk
  have hmk_lap : ∀ m n : ℕ, quadrantLaplace h_mk (x₀ + m) (y₀ + n) = 0 := fun m n ↦ by
    rw [← quadrantLaplace_congr_ae h_ae_mk]
    have hfm : QuadrantLaplaceIntegrableAt f (x₀ + m) (y₀ + n) :=
      hf.mono (by linarith [Nat.cast_nonneg (α := ℝ) m])
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hgm : QuadrantLaplaceIntegrableAt g (x₀ + m) (y₀ + n) :=
      hg.mono (by linarith [Nat.cast_nonneg (α := ℝ) m])
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [quadrantLaplace_sub hfm hgm, hlap m n, sub_self]
  have hmk_zero := ae_eq_zero_of_quadrantLaplace_eq_zero_stronglyMeasurable
    hh_meas.stronglyMeasurable_mk hmk_int hmk_lap
  rw [← sub_ae_eq_zero]
  exact h_ae_mk.trans hmk_zero

/-- Bivariate quadrant Laplace uniqueness on open positive frequency cones: if
$f, g : \mathbb{R}^2 \to E$ are quadrant-Laplace integrable at $(x_0, y_0)$ and
$\mathcal{L}_Q(f)(x, y) = \mathcal{L}_Q(g)(x, y)$ for all $x > x_0$ and $y > y_0$, then $f = g$
almost everywhere on $(0, \infty)^2$. -/
theorem ae_eq_of_quadrantLaplace_eq {f g : ℝ × ℝ → E} {x₀ y₀ : ℝ}
    (hf : QuadrantLaplaceIntegrableAt f x₀ y₀)
    (hg : QuadrantLaplaceIntegrableAt g x₀ y₀)
    (hlap : ∀ x > x₀, ∀ y > y₀, quadrantLaplace f x y = quadrantLaplace g x y) :
    f =ᵐ[volume.restrict posQuadrant] g := by
  refine ae_eq_of_quadrantLaplace_eq_nat (hf.mono (by linarith : x₀ ≤ x₀ + 1)
    (by linarith : y₀ ≤ y₀ + 1)) (hg.mono (by linarith : x₀ ≤ x₀ + 1)
    (by linarith : y₀ ≤ y₀ + 1)) fun m n ↦ ?_
  exact hlap (x₀ + 1 + m) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    (y₀ + 1 + n) (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Pointwise bivariate quadrant Laplace uniqueness at integer shifts for continuous functions on
$(0, \infty)^2$: if $f, g : \mathbb{R} \times \mathbb{R} \to E$ into a real Banach space $E$ are
continuous on $(0, \infty)^2$, quadrant-Laplace integrable at $(x_0, y_0)$, and satisfy
$\mathcal{L}_Q(f)(x_0 + m, y_0 + n) = \mathcal{L}_Q(g)(x_0 + m, y_0 + n)$ for all
$m, n \in \mathbb{N}$, then $f(u, v) = g(u, v)$ for all $(u, v) \in (0, \infty)^2$. -/
theorem eqOn_of_quadrantLaplace_eq_nat_of_continuousOn {f g : ℝ × ℝ → E} {x₀ y₀ : ℝ}
    (hf_cont : ContinuousOn f posQuadrant) (hg_cont : ContinuousOn g posQuadrant)
    (hf : QuadrantLaplaceIntegrableAt f x₀ y₀)
    (hg : QuadrantLaplaceIntegrableAt g x₀ y₀)
    (hlap : ∀ m n : ℕ, quadrantLaplace f (x₀ + m) (y₀ + n) =
      quadrantLaplace g (x₀ + m) (y₀ + n)) :
    EqOn f g posQuadrant :=
  Measure.eqOn_open_of_ae_eq (ae_eq_of_quadrantLaplace_eq_nat hf hg hlap)
    isOpen_posQuadrant hf_cont hg_cont

/-- Pointwise bivariate quadrant Laplace uniqueness on open positive frequency cones for
continuous functions on $(0, \infty)^2$: if $f, g : \mathbb{R} \times \mathbb{R} \to E$ into a
real Banach space $E$ are continuous on $(0, \infty)^2$, quadrant-Laplace integrable at
$(x_0, y_0)$, and satisfy $\mathcal{L}_Q(f)(x, y) = \mathcal{L}_Q(g)(x, y)$ for all $x > x_0$ and
$y > y_0$, then $f(u, v) = g(u, v)$ for all $(u, v) \in (0, \infty)^2$. -/
theorem eqOn_of_quadrantLaplace_eq_of_continuousOn {f g : ℝ × ℝ → E} {x₀ y₀ : ℝ}
    (hf_cont : ContinuousOn f posQuadrant) (hg_cont : ContinuousOn g posQuadrant)
    (hf : QuadrantLaplaceIntegrableAt f x₀ y₀)
    (hg : QuadrantLaplaceIntegrableAt g x₀ y₀)
    (hlap : ∀ x > x₀, ∀ y > y₀, quadrantLaplace f x y = quadrantLaplace g x y) :
    EqOn f g posQuadrant :=
  eqOn_of_quadrantLaplace_eq_nat_of_continuousOn hf_cont hg_cont
    (hf.mono (by linarith : x₀ ≤ x₀ + 1) (by linarith : y₀ ≤ y₀ + 1))
    (hg.mono (by linarith : x₀ ≤ x₀ + 1) (by linarith : y₀ ≤ y₀ + 1))
    fun m n ↦ hlap (x₀ + 1 + m) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (y₀ + 1 + n) (by linarith [Nat.cast_nonneg (α := ℝ) n])

end QuadrantLaplaceUniqueness
