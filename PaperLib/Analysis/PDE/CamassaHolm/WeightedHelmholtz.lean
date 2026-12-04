module

public import PaperLib.Analysis.PDE.CamassaHolm.HelmholtzKernel

/-!
# Linares–Ponce Difference Kernel and Truncated Exponential Helmholtz Bounds

This module develops two weighted integral estimates for the one-dimensional Camassa–Holm
Helmholtz operators `CamassaHolm.helmholtzInv` (`\Lambda^{-2}`) and
`CamassaHolm.helmholtzDerivInv` (`\partial_x \Lambda^{-2}`):

1. **Linares–Ponce difference kernel `S_{a,b}` (`CamassaHolm.linaresPonceKernel`)**:
   representation of `\partial_x \Lambda^{-2} f(b) - \partial_x \Lambda^{-2} f(a)` as
   `\int_{\mathbb{R}} S_{a,b}(y) f(y)\,dy`, explicit piecewise exponential formulas showing
   `S_{a,b}(y) > 0` strictly outside `[a, b]` and `S_{a,b}(y) < 0` on `[a, b]` whenever `a < b`,
   and unique-continuation rigidity on `(a, b)`.
2. **Henry's truncated exponential weight (`CamassaHolm.truncExpWeight`)**:
   `\phi_{\theta, N}(x) = \exp(\theta \max(0, \min(x, N)))`, monotonicity, Lipschitz ratio bound,
   almost-everywhere derivative bound `0 \le \phi_{\theta, N}'(x) \le \theta \phi_{\theta, N}(x)`
   off `\{0, N\}`, weighted kernel estimate `\phi_{\theta, N}(x) \int e^{-|x-y|} \phi_{\theta,
   N}(y)^{-1}\,dy \le (2 - \theta)/(1 - \theta)` for `0 < \theta < 1`, weighted `L^\infty`
   bounds, and accelerated right-half-line decay bounds.

## Main declarations

* `CamassaHolm.linaresPonceKernel`, `CamassaHolm.linaresPonceKernel_def`,
  `CamassaHolm.linaresPonceKernel_eq_sub_helmholtzDerivKernel`,
  `CamassaHolm.integrable_linaresPonceKernel`, `CamassaHolm.integrable_linaresPonceKernel_mul`,
  `CamassaHolm.linaresPonceKernel_pos_of_notMem_Icc`,
  `CamassaHolm.linaresPonceKernel_neg_of_mem_Icc`,
  `CamassaHolm.helmholtzDerivInv_sub_eq_integral_linaresPonceKernel`,
  `CamassaHolm.eq_zero_of_vanishes_on_Ioo_and_helmholtzDerivInv_eq`: Linares–Ponce kernel and
  unique-continuation rigidity.
* `CamassaHolm.truncExpWeight`, `CamassaHolm.truncExpWeight_def`,
  `CamassaHolm.monotone_truncExpWeight`, `CamassaHolm.one_le_truncExpWeight`,
  `CamassaHolm.truncExpWeight_le_max`, `CamassaHolm.truncExpWeight_le_exp`,
  `CamassaHolm.truncExpWeight_le_exp_mul`, `CamassaHolm.hasDerivAt_truncExpWeight_of_lt_zero`,
  `CamassaHolm.hasDerivAt_truncExpWeight_of_mem_Ioo`,
  `CamassaHolm.hasDerivAt_truncExpWeight_of_gt`, `CamassaHolm.deriv_truncExpWeight_le_of_ne`,
  `CamassaHolm.ae_deriv_truncExpWeight_le`: truncated exponential weight and piecewise derivative
  bounds.
* `CamassaHolm.truncExpWeight_mul_integral_exp_div_le`,
  `CamassaHolm.truncExpWeight_mul_abs_helmholtzInv_le`,
  `CamassaHolm.truncExpWeight_mul_abs_helmholtzDerivInv_le`,
  `CamassaHolm.abs_helmholtzInv_le_of_exp_neg_max_bound`,
  `CamassaHolm.abs_helmholtzDerivInv_le_of_exp_neg_max_bound`: Henry's weighted Helmholtz bounds
  and right-tail exponential decay bounds.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace CamassaHolm

/-! ### 1. Linares–Ponce difference kernel `S_{a,b}` -/

/-- The Linares–Ponce two-point difference kernel
`S_{a,b}(y) = (sgn(a - y) exp(-|a - y|) - sgn(b - y) exp(-|b - y|)) / 2`. -/
def linaresPonceKernel (a b y : ℝ) : ℝ :=
  (Real.sign (a - y) * Real.exp (-|a - y|) - Real.sign (b - y) * Real.exp (-|b - y|)) / 2

/-- Definitional expansion of `linaresPonceKernel`. -/
theorem linaresPonceKernel_def (a b y : ℝ) :
    linaresPonceKernel a b y =
      (Real.sign (a - y) * Real.exp (-|a - y|) - Real.sign (b - y) * Real.exp (-|b - y|)) /
        2 := by rfl

/-- Algebraic identity expressing `linaresPonceKernel a b y` as
`helmholtzDerivKernel (b - y) - helmholtzDerivKernel (a - y)`. -/
theorem linaresPonceKernel_eq_sub_helmholtzDerivKernel (a b y : ℝ) :
    linaresPonceKernel a b y = helmholtzDerivKernel (b - y) - helmholtzDerivKernel (a - y) := by
  rw [linaresPonceKernel_def, helmholtzDerivKernel_def, helmholtzDerivKernel_def]; ring

/-- Integrability of `linaresPonceKernel a b` on `ℝ`. -/
theorem integrable_linaresPonceKernel (a b : ℝ) : Integrable (linaresPonceKernel a b) volume := by
  rw [funext (linaresPonceKernel_eq_sub_helmholtzDerivKernel a b)]
  exact (integrable_helmholtzDerivKernel.comp_sub_left b).sub
    (integrable_helmholtzDerivKernel.comp_sub_left a)

/-- Integrability of `y ↦ linaresPonceKernel a b y * f y` for `f ∈ L¹(ℝ)`. -/
theorem integrable_linaresPonceKernel_mul {f : ℝ → ℝ} (hf : Integrable f volume) (a b : ℝ) :
    Integrable (fun y : ℝ ↦ linaresPonceKernel a b y * f y) volume :=
  ((integrable_helmholtzDerivKernel_mul hf b).sub
    (integrable_helmholtzDerivKernel_mul hf a)).congr (.of_forall fun y ↦ by
      dsimp only [Pi.sub_apply]; rw [linaresPonceKernel_eq_sub_helmholtzDerivKernel, sub_mul])

/-- Integrability of `y ↦ linaresPonceKernel a b y * f y` for bounded measurable `f`. -/
theorem integrable_linaresPonceKernel_mul_of_bdd {M : ℝ} {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ y, |f y| ≤ M) (a b : ℝ) :
    Integrable (fun y : ℝ ↦ linaresPonceKernel a b y * f y) volume :=
  ((integrable_helmholtzDerivKernel_mul_of_bdd hf_meas hf_bdd b).sub
    (integrable_helmholtzDerivKernel_mul_of_bdd hf_meas hf_bdd a)).congr (.of_forall fun y ↦ by
      dsimp only [Pi.sub_apply]; rw [linaresPonceKernel_eq_sub_helmholtzDerivKernel, sub_mul])

/-- Explicit formula for `linaresPonceKernel a b y` when `y < a < b`. -/
theorem linaresPonceKernel_of_lt {a b y : ℝ} (hab : a < b) (hy : y < a) :
    linaresPonceKernel a b y = (Real.exp (-a) - Real.exp (-b)) * Real.exp y / 2 := by
  have hay : 0 < a - y := sub_pos.mpr hy
  have hby : 0 < b - y := sub_pos.mpr (hy.trans hab)
  rw [linaresPonceKernel_def, Real.sign_of_pos hay, Real.sign_of_pos hby, abs_of_pos hay,
    abs_of_pos hby, one_mul, one_mul, show -(a - y) = -a + y by ring,
    show -(b - y) = -b + y by ring, Real.exp_add, Real.exp_add]; ring

/-- Explicit value of `linaresPonceKernel a b a` for `a < b`. -/
theorem linaresPonceKernel_left {a b : ℝ} (hab : a < b) :
    linaresPonceKernel a b a = -Real.exp (a - b) / 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [linaresPonceKernel_def, sub_self, Real.sign_zero, zero_mul, Real.sign_of_pos hba, one_mul,
    abs_of_pos hba, show -(b - a) = a - b by ring, zero_sub]

/-- Explicit value of `linaresPonceKernel a b b` for `a < b`. -/
theorem linaresPonceKernel_right {a b : ℝ} (hab : a < b) :
    linaresPonceKernel a b b = -Real.exp (a - b) / 2 := by
  have hab' : a - b < 0 := sub_neg.mpr hab
  rw [linaresPonceKernel_def, sub_self, Real.sign_zero, zero_mul, Real.sign_of_neg hab',
    abs_of_neg hab', neg_neg, sub_zero]; ring

/-- Explicit formula for `linaresPonceKernel a b y` on the open interval `(a, b)`. -/
theorem linaresPonceKernel_of_mem_Ioo {a b y : ℝ} (hy : y ∈ Ioo a b) :
    linaresPonceKernel a b y = -(Real.exp (a - y) + Real.exp (y - b)) / 2 := by
  have hay : a - y < 0 := sub_neg.mpr hy.1
  have hby : 0 < b - y := sub_pos.mpr hy.2
  rw [linaresPonceKernel_def, Real.sign_of_neg hay, Real.sign_of_pos hby, abs_of_neg hay,
    abs_of_pos hby, neg_neg, one_mul, show -(b - y) = y - b by ring]; ring

/-- Explicit formula for `linaresPonceKernel a b y` when `a < b < y`. -/
theorem linaresPonceKernel_of_gt {a b y : ℝ} (hab : a < b) (hy : b < y) :
    linaresPonceKernel a b y = (Real.exp b - Real.exp a) * Real.exp (-y) / 2 := by
  have hay : a - y < 0 := sub_neg.mpr (hab.trans hy)
  have hby : b - y < 0 := sub_neg.mpr hy
  rw [linaresPonceKernel_def, Real.sign_of_neg hay, Real.sign_of_neg hby, abs_of_neg hay,
    abs_of_neg hby, neg_neg, neg_neg, show a - y = a + -y by ring, show b - y = b + -y by ring,
    Real.exp_add, Real.exp_add]; ring

/-- Strict positivity of `linaresPonceKernel a b y` outside `[a, b]` whenever `a < b`. -/
theorem linaresPonceKernel_pos_of_notMem_Icc {a b y : ℝ} (hab : a < b) (hy : y ∉ Icc a b) :
    0 < linaresPonceKernel a b y := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hy
  rcases hy with hlt | hgt
  · rw [linaresPonceKernel_of_lt hab hlt]
    have hexp : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (neg_lt_neg hab)
    exact div_pos (mul_pos (sub_pos.mpr hexp) (Real.exp_pos y)) two_pos
  · rw [linaresPonceKernel_of_gt hab hgt]
    exact div_pos (mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr hab)) (Real.exp_pos (-y))) two_pos

/-- Strict negativity of `linaresPonceKernel a b y` on `[a, b]` when `a < b`. -/
theorem linaresPonceKernel_neg_of_mem_Icc {a b y : ℝ} (hab : a < b) (hy : y ∈ Icc a b) :
    linaresPonceKernel a b y < 0 := by
  rcases eq_or_lt_of_le hy.1 with rfl | hlt
  · rw [linaresPonceKernel_left hab]; linarith [Real.exp_pos (a - b)]
  · rcases eq_or_lt_of_le hy.2 with rfl | hgt
    · rw [linaresPonceKernel_right hab]; linarith [Real.exp_pos (a - y)]
    · rw [linaresPonceKernel_of_mem_Ioo ⟨hlt, hgt⟩]
      linarith [Real.exp_pos (a - y), Real.exp_pos (y - b)]

/-- Integral representation of increments of `helmholtzDerivInv f` via `linaresPonceKernel`. -/
theorem helmholtzDerivInv_sub_eq_integral_linaresPonceKernel {f : ℝ → ℝ}
    (hf : Integrable f volume) (a b : ℝ) :
    helmholtzDerivInv f b - helmholtzDerivInv f a =
      ∫ y : ℝ, linaresPonceKernel a b y * f y := by
  rw [helmholtzDerivInv_def, helmholtzDerivInv_def,
    ← integral_sub (integrable_helmholtzDerivKernel_mul hf b)
      (integrable_helmholtzDerivKernel_mul hf a)]
  exact integral_congr_ae (.of_forall fun y ↦ by
    dsimp only; rw [linaresPonceKernel_eq_sub_helmholtzDerivKernel, sub_mul])

/-- Integral increment representation of `helmholtzDerivInv f` via `linaresPonceKernel` for
bounded measurable `f`. -/
theorem helmholtzDerivInv_sub_eq_integral_linaresPonceKernel_of_bdd {M : ℝ} {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ y, |f y| ≤ M) (a b : ℝ) :
    helmholtzDerivInv f b - helmholtzDerivInv f a =
      ∫ y : ℝ, linaresPonceKernel a b y * f y := by
  rw [helmholtzDerivInv_def, helmholtzDerivInv_def,
    ← integral_sub (integrable_helmholtzDerivKernel_mul_of_bdd hf_meas hf_bdd b)
      (integrable_helmholtzDerivKernel_mul_of_bdd hf_meas hf_bdd a)]
  exact integral_congr_ae (.of_forall fun y ↦ by
    dsimp only; rw [linaresPonceKernel_eq_sub_helmholtzDerivKernel, sub_mul])

/-- Linares–Ponce unique-continuation rigidity: if a continuous nonnegative profile `f ∈ L¹(ℝ)`
vanishes on `(a, b)` with `a < b` and `helmholtzDerivInv f a = helmholtzDerivInv f b`, then `f`
vanishes identically on `ℝ`. -/
theorem eq_zero_of_vanishes_on_Ioo_and_helmholtzDerivInv_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : Continuous f) (hf : Integrable f volume) (hnn : ∀ y, 0 ≤ f y)
    (hvan : ∀ y ∈ Ioo a b, f y = 0) (heq : helmholtzDerivInv f a = helmholtzDerivInv f b) :
    ∀ y, f y = 0 := by
  have hvan_Icc : ∀ y ∈ Icc a b, f y = 0 := by
    have hcl : closure (Ioo a b) ⊆ {y : ℝ | f y = 0} :=
      (isClosed_eq hcont continuous_const).closure_subset_iff.mpr hvan
    rw [closure_Ioo hab.ne] at hcl
    exact fun y hy ↦ hcl hy
  have hprod_nonneg : ∀ y : ℝ, 0 ≤ linaresPonceKernel a b y * f y := fun y ↦ by
    by_cases hy : y ∈ Icc a b
    · rw [hvan_Icc y hy, mul_zero]
    · exact mul_nonneg (linaresPonceKernel_pos_of_notMem_Icc hab hy).le (hnn y)
  have hint_zero : ∫ y : ℝ, linaresPonceKernel a b y * f y = 0 := by
    rw [← helmholtzDerivInv_sub_eq_integral_linaresPonceKernel hf a b, heq, sub_self]
  have hae : (fun y : ℝ ↦ linaresPonceKernel a b y * f y) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hprod_nonneg (integrable_linaresPonceKernel_mul hf a b)).mp
      hint_zero
  intro y₀
  by_contra hy₀
  have hy₀_pos : 0 < f y₀ := lt_of_le_of_ne (hnn y₀) (Ne.symm hy₀)
  have hy₀_notMem : y₀ ∉ Icc a b := fun hmem ↦ hy₀ (hvan_Icc y₀ hmem)
  let U : Set ℝ := (Icc a b)ᶜ ∩ {y : ℝ | 0 < f y}
  have hU_open : IsOpen U := isClosed_Icc.isOpen_compl.inter (isOpen_lt continuous_const hcont)
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨y₀, hy₀_notMem, hy₀_pos⟩
  have hU_sub : U ⊆ {y : ℝ | linaresPonceKernel a b y * f y ≠ 0} := fun y hy ↦
    (mul_pos (linaresPonceKernel_pos_of_notMem_Icc hab hy.1) hy.2).ne'
  exact hU_pos.ne' (measure_mono_null hU_sub (ae_iff.mp hae))

/-! ### 2. Truncated exponential weight `\phi_{\theta, N}` and weighted Helmholtz bounds -/

/-- The truncated right-half-line exponential weight `φ_{θ,N}(x) = exp (θ * max 0 (min x N))`. -/
def truncExpWeight (θ N x : ℝ) : ℝ := Real.exp (θ * max 0 (min x N))

/-- Definitional expansion of `truncExpWeight`. -/
theorem truncExpWeight_def (θ N x : ℝ) :
    truncExpWeight θ N x = Real.exp (θ * max 0 (min x N)) := by rfl

@[simp] theorem truncExpWeight_zero_left (N x : ℝ) : truncExpWeight 0 N x = 1 := by
  simp [truncExpWeight_def]

@[simp] theorem truncExpWeight_zero_right (θ x : ℝ) : truncExpWeight θ 0 x = 1 := by
  simp [truncExpWeight_def]

/-- Strict positivity of `truncExpWeight θ N x` for all real parameters. -/
theorem truncExpWeight_pos (θ N x : ℝ) : 0 < truncExpWeight θ N x := by
  rw [truncExpWeight_def]; exact Real.exp_pos _

/-- Nonnegativity of `truncExpWeight θ N x` for all real parameters. -/
theorem truncExpWeight_nonneg (θ N x : ℝ) : 0 ≤ truncExpWeight θ N x :=
  (truncExpWeight_pos θ N x).le

/-- Continuity of `x ↦ truncExpWeight θ N x` on `ℝ`. -/
theorem continuous_truncExpWeight (θ N : ℝ) : Continuous (truncExpWeight θ N) := by
  rw [show truncExpWeight θ N = fun x ↦ Real.exp (θ * max 0 (min x N)) from
    funext (truncExpWeight_def θ N)]
  fun_prop

/-- Evaluation `truncExpWeight θ N x = 1` on `(-∞, 0]`. -/
theorem truncExpWeight_of_nonpos {θ N x : ℝ} (hx : x ≤ 0) : truncExpWeight θ N x = 1 := by
  rw [truncExpWeight_def, max_eq_left ((min_le_left x N).trans hx), mul_zero, Real.exp_zero]

/-- Evaluation `truncExpWeight θ N x = exp (θ * x)` on `(0, N)`. -/
theorem truncExpWeight_of_mem_Ioo {θ N x : ℝ} (hx : x ∈ Ioo 0 N) :
    truncExpWeight θ N x = Real.exp (θ * x) := by
  rw [truncExpWeight_def, min_eq_left hx.2.le, max_eq_right hx.1.le]

/-- Saturation `truncExpWeight θ N x = exp (θ * N)` on `[N, ∞)` when `0 ≤ N`. -/
theorem truncExpWeight_of_le {θ N x : ℝ} (hN : 0 ≤ N) (hx : N ≤ x) :
    truncExpWeight θ N x = Real.exp (θ * N) := by
  rw [truncExpWeight_def, min_eq_right hx, max_eq_right hN]

/-- Lower bound `1 ≤ truncExpWeight θ N x` for nonnegative exponent `0 ≤ θ`. -/
theorem one_le_truncExpWeight {θ : ℝ} (hθ : 0 ≤ θ) (N x : ℝ) : 1 ≤ truncExpWeight θ N x := by
  rw [truncExpWeight_def, Real.one_le_exp_iff]
  exact mul_nonneg hθ (le_max_left 0 _)

/-- Pointwise upper envelope `truncExpWeight θ N x ≤ max 1 (exp (θ * x))` for `0 ≤ θ`. -/
theorem truncExpWeight_le_max {θ : ℝ} (hθ : 0 ≤ θ) (N x : ℝ) :
    truncExpWeight θ N x ≤ max 1 (Real.exp (θ * x)) := by
  rcases le_total x 0 with hx | hx
  · rw [truncExpWeight_of_nonpos hx]; exact le_max_left _ _
  · refine (Real.exp_le_exp.mpr ?_).trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_left
      ((max_le_max_left 0 (min_le_left x N)).trans_eq (max_eq_right hx)) hθ

/-- Global upper bound `truncExpWeight θ N x ≤ exp (θ * N)` for `0 ≤ θ` and `0 ≤ N`. -/
theorem truncExpWeight_le_exp {θ : ℝ} (hθ : 0 ≤ θ) {N : ℝ} (hN : 0 ≤ N) (x : ℝ) :
    truncExpWeight θ N x ≤ Real.exp (θ * N) := by
  rw [truncExpWeight_def]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (max_le hN (min_le_right x N)) hθ)

/-- Monotone limit `truncExpWeight θ N x → exp (θ * x)` as `N → +∞` for `0 ≤ x`. -/
theorem tendsto_truncExpWeight_atTop (θ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun N : ℝ ↦ truncExpWeight θ N x) atTop (𝓝 (Real.exp (θ * x))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ici_mem_atTop x] with N (hN : x ≤ N)
  rw [truncExpWeight_def, min_eq_left hN, max_eq_right hx]

/-- Monotonicity of `x ↦ truncExpWeight θ N x` for `0 ≤ θ`. -/
theorem monotone_truncExpWeight {θ : ℝ} (hθ : 0 ≤ θ) (N : ℝ) : Monotone (truncExpWeight θ N) :=
  fun _ _ hxy ↦ by
    rw [truncExpWeight_def, truncExpWeight_def]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (max_le_max_left 0 (min_le_min_right N hxy)) hθ)

/-- Global submultiplicative Lipschitz bound
`truncExpWeight θ N x ≤ exp (θ * |x - y|) * truncExpWeight θ N y` for `0 ≤ θ`. -/
theorem truncExpWeight_le_exp_mul {θ : ℝ} (hθ : 0 ≤ θ) (N x y : ℝ) :
    truncExpWeight θ N x ≤ Real.exp (θ * |x - y|) * truncExpWeight θ N y := by
  rw [truncExpWeight_def, truncExpWeight_def, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (max_le (add_nonneg (abs_nonneg _) (le_max_left 0 _)) ?_) hθ
  rcases le_total N 0 with hN | hN
  · linarith [min_le_right x N, abs_nonneg (x - y), le_max_left 0 (min y N)]
  · rcases le_total y N with hyN | hNy
    · have hmin_y : y ≤ max 0 (min y N) := by rw [min_eq_left hyN]; exact le_max_right 0 y
      linarith [min_le_left x N, le_abs_self (x - y), hmin_y]
    · have hmin_y : N ≤ max 0 (min y N) := by rw [min_eq_right hNy]; exact le_max_right 0 N
      linarith [min_le_right x N, abs_nonneg (x - y), hmin_y]

/-- Derivative of `truncExpWeight θ N` on `(-∞, 0)` is `0`. -/
theorem hasDerivAt_truncExpWeight_of_lt_zero (θ N : ℝ) {x : ℝ} (hx : x < 0) :
    HasDerivAt (truncExpWeight θ N) 0 x := by
  refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with t (ht : t < 0)
  exact truncExpWeight_of_nonpos ht.le

/-- Derivative of `truncExpWeight θ N` on `(0, N)` equals `θ * truncExpWeight θ N x`. -/
theorem hasDerivAt_truncExpWeight_of_mem_Ioo (θ N : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 N) :
    HasDerivAt (truncExpWeight θ N) (θ * truncExpWeight θ N x) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (θ * t)) (θ * Real.exp (θ * x)) x :=
    (((hasDerivAt_id x).const_mul θ).exp).congr_deriv (by dsimp only [id]; ring)
  rw [← truncExpWeight_of_mem_Ioo hx] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  exact truncExpWeight_of_mem_Ioo ht

/-- Derivative of `truncExpWeight θ N` on `(N, ∞)` is `0`. -/
theorem hasDerivAt_truncExpWeight_of_gt (θ N : ℝ) {x : ℝ} (hx : N < x) :
    HasDerivAt (truncExpWeight θ N) 0 x := by
  rcases le_or_gt N 0 with hN | hN
  · refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    rw [truncExpWeight_def, max_eq_left ((min_le_right t N).trans hN), mul_zero, Real.exp_zero]
  · refine (hasDerivAt_const x (Real.exp (θ * N))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with t (ht : N < t)
    exact truncExpWeight_of_le hN.le ht.le

/-- Differentiability of `truncExpWeight θ N` away from `{0, N}`. -/
theorem differentiableAt_truncExpWeight_of_ne {θ N x : ℝ} (hx0 : x ≠ 0) (hxN : x ≠ N) :
    DifferentiableAt ℝ (truncExpWeight θ N) x := by
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · exact (hasDerivAt_truncExpWeight_of_lt_zero θ N hx_neg).differentiableAt
  · rcases lt_or_gt_of_ne hxN with hx_ltN | hx_gtN
    · exact (hasDerivAt_truncExpWeight_of_mem_Ioo θ N ⟨hx_pos, hx_ltN⟩).differentiableAt
    · exact (hasDerivAt_truncExpWeight_of_gt θ N hx_gtN).differentiableAt

/-- Nonnegativity of `deriv (truncExpWeight θ N) x` away from `{0, N}` for `0 ≤ θ`. -/
theorem deriv_truncExpWeight_nonneg_of_ne {θ : ℝ} (hθ : 0 ≤ θ) {N x : ℝ} (hx0 : x ≠ 0)
    (hxN : x ≠ N) : 0 ≤ deriv (truncExpWeight θ N) x := by
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · rw [(hasDerivAt_truncExpWeight_of_lt_zero θ N hx_neg).deriv]
  · rcases lt_or_gt_of_ne hxN with hx_ltN | hx_gtN
    · rw [(hasDerivAt_truncExpWeight_of_mem_Ioo θ N ⟨hx_pos, hx_ltN⟩).deriv]
      exact mul_nonneg hθ (truncExpWeight_nonneg θ N x)
    · rw [(hasDerivAt_truncExpWeight_of_gt θ N hx_gtN).deriv]

/-- Pointwise derivative bound `deriv (truncExpWeight θ N) x ≤ θ * truncExpWeight θ N x` away
from `{0, N}` for `0 ≤ θ`. -/
theorem deriv_truncExpWeight_le_of_ne {θ : ℝ} (hθ : 0 ≤ θ) {N x : ℝ} (hx0 : x ≠ 0) (hxN : x ≠ N) :
    deriv (truncExpWeight θ N) x ≤ θ * truncExpWeight θ N x := by
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · rw [(hasDerivAt_truncExpWeight_of_lt_zero θ N hx_neg).deriv]
    exact mul_nonneg hθ (truncExpWeight_nonneg θ N x)
  · rcases lt_or_gt_of_ne hxN with hx_ltN | hx_gtN
    · rw [(hasDerivAt_truncExpWeight_of_mem_Ioo θ N ⟨hx_pos, hx_ltN⟩).deriv]
    · rw [(hasDerivAt_truncExpWeight_of_gt θ N hx_gtN).deriv]
      exact mul_nonneg hθ (truncExpWeight_nonneg θ N x)

/-- Almost-everywhere differentiability and derivative bound
`0 ≤ deriv (truncExpWeight θ N) x ≤ θ * truncExpWeight θ N x` for `0 ≤ θ`. -/
theorem ae_deriv_truncExpWeight_le {θ : ℝ} (hθ : 0 ≤ θ) (N : ℝ) :
    ∀ᵐ x : ℝ ∂volume, DifferentiableAt ℝ (truncExpWeight θ N) x ∧
      0 ≤ deriv (truncExpWeight θ N) x ∧
      deriv (truncExpWeight θ N) x ≤ θ * truncExpWeight θ N x := by
  have hae0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  have haeN : ∀ᵐ x : ℝ ∂volume, x ≠ N := by rw [ae_iff]; simp
  filter_upwards [hae0, haeN] with x hx0 hxN
  exact ⟨differentiableAt_truncExpWeight_of_ne hx0 hxN,
    deriv_truncExpWeight_nonneg_of_ne hθ hx0 hxN, deriv_truncExpWeight_le_of_ne hθ hx0 hxN⟩

/-- Integrability of `y ↦ exp (-|x - y|) / truncExpWeight θ N y` for `0 ≤ θ < 1`. -/
theorem integrable_exp_neg_abs_div_truncExpWeight {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (N x : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (-|x - y|) / truncExpWeight θ N y) volume := by
  have hcont : Continuous (fun y : ℝ ↦ Real.exp (-|x - y|) / truncExpWeight θ N y) :=
    (Real.continuous_exp.comp (continuous_const.sub continuous_id).abs.neg).div
      (continuous_truncExpWeight θ N) fun y ↦ (truncExpWeight_pos θ N y).ne'
  have hdom : Integrable (fun y : ℝ ↦
      (truncExpWeight θ N x)⁻¹ * Real.exp (-((1 - θ) * |x - y|))) volume := by
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
    have hIic : IntegrableOn (fun u : ℝ ↦ Real.exp (-((1 - θ) * |u|))) (Iic 0) volume :=
      (_root_.integrableOn_exp_mul_Iic h1θ 0).congr_fun
        (fun u (hu : u ≤ 0) ↦ by dsimp only; rw [abs_of_nonpos hu]; congr 1; ring)
        measurableSet_Iic
    have hIoi : IntegrableOn (fun u : ℝ ↦ Real.exp (-((1 - θ) * |u|))) (Ioi 0) volume :=
      (_root_.integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h1θ) 0).congr_fun
        (fun u (hu : 0 < u) ↦ by dsimp only; rw [abs_of_pos hu]; congr 1; ring)
        measurableSet_Ioi
    have habs : Integrable (fun u : ℝ ↦ Real.exp (-((1 - θ) * |u|))) volume := by
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
      exact hIic.union hIoi
    exact (habs.comp_sub_left x).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun y ↦ ?_)
  have hw_pos := truncExpWeight_pos θ N x
  have hy_pos := truncExpWeight_pos θ N y
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hy_pos)]
  have hdiv : (truncExpWeight θ N y)⁻¹ ≤ (truncExpWeight θ N x)⁻¹ * Real.exp (θ * |x - y|) := by
    rw [inv_le_iff_one_le_mul₀' hy_pos]
    calc
      1 = (truncExpWeight θ N x)⁻¹ * truncExpWeight θ N x := (inv_mul_cancel₀ hw_pos.ne').symm
      _ ≤ (truncExpWeight θ N x)⁻¹ * (Real.exp (θ * |x - y|) * truncExpWeight θ N y) :=
          mul_le_mul_of_nonneg_left (truncExpWeight_le_exp_mul hθ₀ N x y)
            (inv_nonneg.mpr hw_pos.le)
      _ = truncExpWeight θ N y * ((truncExpWeight θ N x)⁻¹ * Real.exp (θ * |x - y|)) := by ring
  calc
    Real.exp (-|x - y|) / truncExpWeight θ N y
        ≤ Real.exp (-|x - y|) * ((truncExpWeight θ N x)⁻¹ * Real.exp (θ * |x - y|)) := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le
    _ = (truncExpWeight θ N x)⁻¹ * (Real.exp (-|x - y|) * Real.exp (θ * |x - y|)) := by ring
    _ = (truncExpWeight θ N x)⁻¹ * Real.exp (-((1 - θ) * |x - y|)) := by
        rw [← Real.exp_add]; congr 2; ring

/-- Henry's sharp weighted kernel integral bound: for `0 < θ < 1`,
`truncExpWeight θ N x * ∫ y, exp (-|x - y|) / truncExpWeight θ N y ≤ (2 - θ) / (1 - θ)`. -/
theorem truncExpWeight_mul_integral_exp_div_le {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (N x : ℝ) :
    truncExpWeight θ N x * (∫ y : ℝ, Real.exp (-|x - y|) / truncExpWeight θ N y) ≤
      (2 - θ) / (1 - θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have hint : Integrable (fun y : ℝ ↦
      truncExpWeight θ N x * (Real.exp (-|x - y|) / truncExpWeight θ N y)) volume :=
    (integrable_exp_neg_abs_div_truncExpWeight hθ₀.le hθ₁ N x).const_mul (truncExpWeight θ N x)
  rw [← integral_const_mul, ← intervalIntegral.integral_Iic_add_Ioi
    (hint.integrableOn (s := Iic x)) (hint.integrableOn (s := Ioi x))]
  have hleft : (∫ y in Iic x,
      truncExpWeight θ N x * (Real.exp (-|x - y|) / truncExpWeight θ N y)) ≤ 1 / (1 - θ) := by
    have hdom_left : IntegrableOn
        (fun y : ℝ ↦ Real.exp (-(1 - θ) * x) * Real.exp ((1 - θ) * y)) (Iic x) volume :=
      (_root_.integrableOn_exp_mul_Iic h1θ x).const_mul _
    refine (setIntegral_mono_on hint.integrableOn hdom_left measurableSet_Iic
      fun y (hy : y ≤ x) ↦ ?_).trans_eq ?_
    · have hratio : truncExpWeight θ N x / truncExpWeight θ N y ≤ Real.exp (θ * (x - y)) := by
        have hl := (div_le_iff₀ (truncExpWeight_pos θ N y)).mpr
          (truncExpWeight_le_exp_mul hθ₀.le N x y)
        rwa [abs_of_nonneg (sub_nonneg.mpr hy)] at hl
      calc
        truncExpWeight θ N x * (Real.exp (-|x - y|) / truncExpWeight θ N y)
            = Real.exp (-(x - y)) * (truncExpWeight θ N x / truncExpWeight θ N y) := by
            rw [abs_of_nonneg (sub_nonneg.mpr hy)]; ring
        _ ≤ Real.exp (-(x - y)) * Real.exp (θ * (x - y)) :=
            mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le
        _ = Real.exp (-(1 - θ) * x) * Real.exp ((1 - θ) * y) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    · rw [integral_const_mul, integral_exp_mul_Iic h1θ x]
      have hexp : Real.exp (-(1 - θ) * x) * Real.exp ((1 - θ) * x) = 1 := by
        rw [← Real.exp_add, show -(1 - θ) * x + (1 - θ) * x = 0 by ring, Real.exp_zero]
      rw [← mul_div_assoc, hexp]
  have hright : (∫ y in Ioi x,
      truncExpWeight θ N x * (Real.exp (-|x - y|) / truncExpWeight θ N y)) ≤ 1 := by
    have hdom_right : IntegrableOn (fun y : ℝ ↦ Real.exp x * Real.exp (-1 * y)) (Ioi x) volume :=
      (_root_.integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) x).const_mul _
    refine (setIntegral_mono_on hint.integrableOn hdom_right measurableSet_Ioi
      fun y (hy : x < y) ↦ ?_).trans_eq ?_
    · have hmono : truncExpWeight θ N x / truncExpWeight θ N y ≤ 1 :=
        (div_le_one (truncExpWeight_pos θ N y)).mpr (monotone_truncExpWeight hθ₀.le N hy.le)
      calc
        truncExpWeight θ N x * (Real.exp (-|x - y|) / truncExpWeight θ N y)
            = Real.exp (x - y) * (truncExpWeight θ N x / truncExpWeight θ N y) := by
            rw [abs_of_neg (sub_neg.mpr hy), neg_neg]; ring
        _ ≤ Real.exp (x - y) * 1 := mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
        _ = Real.exp x * Real.exp (-1 * y) := by rw [mul_one, ← Real.exp_add]; congr 1; ring
    · rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) x]
      have hexp : Real.exp x * Real.exp (-1 * x) = 1 := by
        rw [← Real.exp_add, show x + -1 * x = 0 by ring, Real.exp_zero]
      linarith [show Real.exp x * (-Real.exp (-1 * x) / -1) = Real.exp x * Real.exp (-1 * x) by
        ring]
  have hsum : 1 / (1 - θ) + 1 = (2 - θ) / (1 - θ) := by field_simp [h1θ.ne']; ring
  linarith

/-- Sharp pointwise weighted `L∞` bound for `helmholtzInv`: if `0 < θ < 1`, `f ∈ L¹(ℝ)`, and
`truncExpWeight θ N y * |f y| ≤ B` for all `y`, then
`truncExpWeight θ N x * |helmholtzInv f x| ≤ (2 - θ) / (2 * (1 - θ)) * B`. -/
theorem truncExpWeight_mul_abs_helmholtzInv_le {θ N B : ℝ} {f : ℝ → ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1) (hf : Integrable f volume) (hbd : ∀ y, truncExpWeight θ N y * |f y| ≤ B)
    (x : ℝ) : truncExpWeight θ N x * |helmholtzInv f x| ≤ (2 - θ) / (2 * (1 - θ)) * B := by
  have hB : 0 ≤ B := (mul_nonneg (truncExpWeight_nonneg θ N 0) (abs_nonneg (f 0))).trans (hbd 0)
  have hp : |helmholtzInv f x| ≤
      (B / 2) * ∫ y : ℝ, Real.exp (-|x - y|) / truncExpWeight θ N y := by
    rw [helmholtzInv_def, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono
      (integrable_helmholtzGreen_mul hf x).abs
      ((integrable_exp_neg_abs_div_truncExpWeight hθ₀.le hθ₁ N x).const_mul (B / 2)) fun y ↦ ?_)
    dsimp only
    rw [abs_mul, abs_of_nonneg (helmholtzGreen_nonneg _), helmholtzGreen_def]
    have hf_le : |f y| ≤ B / truncExpWeight θ N y :=
      (le_div_iff₀' (truncExpWeight_pos θ N y)).mpr (hbd y)
    calc
      Real.exp (-|x - y|) / 2 * |f y|
          ≤ Real.exp (-|x - y|) / 2 * (B / truncExpWeight θ N y) :=
          mul_le_mul_of_nonneg_left hf_le (by positivity)
      _ = B / 2 * (Real.exp (-|x - y|) / truncExpWeight θ N y) := by ring
  calc
    truncExpWeight θ N x * |helmholtzInv f x|
        ≤ (B / 2) *
            (truncExpWeight θ N x * ∫ y : ℝ, Real.exp (-|x - y|) / truncExpWeight θ N y) :=
        by linarith [mul_le_mul_of_nonneg_left hp (truncExpWeight_nonneg θ N x)]
    _ ≤ (B / 2) * ((2 - θ) / (1 - θ)) :=
        mul_le_mul_of_nonneg_left (truncExpWeight_mul_integral_exp_div_le hθ₀ hθ₁ N x)
          (div_nonneg hB zero_le_two)
    _ = (2 - θ) / (2 * (1 - θ)) * B := by field_simp [(sub_pos.mpr hθ₁).ne']

/-- Weakened weighted `L∞` bound `truncExpWeight θ N x * |helmholtzInv f x| ≤ B / (1 - θ)`. -/
theorem truncExpWeight_mul_abs_helmholtzInv_le_div {θ N B : ℝ} {f : ℝ → ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1) (hf : Integrable f volume) (hbd : ∀ y, truncExpWeight θ N y * |f y| ≤ B)
    (x : ℝ) : truncExpWeight θ N x * |helmholtzInv f x| ≤ B / (1 - θ) := by
  have hB : 0 ≤ B := (mul_nonneg (truncExpWeight_nonneg θ N 0) (abs_nonneg (f 0))).trans (hbd 0)
  have hcoef : (2 - θ) / (2 * (1 - θ)) ≤ 1 / (1 - θ) := by
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
    rw [div_le_div_iff₀ (by positivity) h1θ]; nlinarith
  refine (truncExpWeight_mul_abs_helmholtzInv_le hθ₀ hθ₁ hf hbd x).trans ?_
  calc
    (2 - θ) / (2 * (1 - θ)) * B ≤ 1 / (1 - θ) * B := mul_le_mul_of_nonneg_right hcoef hB
    _ = B / (1 - θ) := by ring

/-- Sharp pointwise weighted `L∞` bound for `helmholtzDerivInv`: if `0 < θ < 1`, `f ∈ L¹(ℝ)`, and
`truncExpWeight θ N y * |f y| ≤ B` for all `y`, then
`truncExpWeight θ N x * |helmholtzDerivInv f x| ≤ (2 - θ) / (2 * (1 - θ)) * B`. -/
theorem truncExpWeight_mul_abs_helmholtzDerivInv_le {θ N B : ℝ} {f : ℝ → ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1) (hf : Integrable f volume) (hbd : ∀ y, truncExpWeight θ N y * |f y| ≤ B)
    (x : ℝ) : truncExpWeight θ N x * |helmholtzDerivInv f x| ≤ (2 - θ) / (2 * (1 - θ)) * B := by
  have hbd_abs : ∀ y, truncExpWeight θ N y * |(|f y|)| ≤ B := fun y ↦ by
    rw [abs_abs]; exact hbd y
  exact (mul_le_mul_of_nonneg_left
    ((abs_helmholtzDerivInv_le_helmholtzInv_abs hf x).trans (le_abs_self _))
    (truncExpWeight_nonneg θ N x)).trans
    (truncExpWeight_mul_abs_helmholtzInv_le hθ₀ hθ₁ hf.abs hbd_abs x)

/-- Weakened weighted `L∞` bound `truncExpWeight θ N x * |helmholtzDerivInv f x| ≤ B / (1 - θ)`.
-/
theorem truncExpWeight_mul_abs_helmholtzDerivInv_le_div {θ N B : ℝ} {f : ℝ → ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1) (hf : Integrable f volume) (hbd : ∀ y, truncExpWeight θ N y * |f y| ≤ B)
    (x : ℝ) : truncExpWeight θ N x * |helmholtzDerivInv f x| ≤ B / (1 - θ) := by
  have hbd_abs : ∀ y, truncExpWeight θ N y * |(|f y|)| ≤ B := fun y ↦ by
    rw [abs_abs]; exact hbd y
  exact (mul_le_mul_of_nonneg_left
    ((abs_helmholtzDerivInv_le_helmholtzInv_abs hf x).trans (le_abs_self _))
    (truncExpWeight_nonneg θ N x)).trans
    (truncExpWeight_mul_abs_helmholtzInv_le_div hθ₀ hθ₁ hf.abs hbd_abs x)

/-- Accelerated right-half-line exponential decay bound for `helmholtzInv`: if `0 < μ < 1`,
`0 ≤ C`, `f ∈ L¹(ℝ)`, and `|f y| ≤ C * exp (-μ * max 0 y)` for all `y`, then for every `x ≥ 0`,
`|helmholtzInv f x| ≤ C * (1 / 2 + 1 / (2 * (1 - μ)) + 1 / (2 * (1 + μ))) * exp (-μ * x)`. -/
theorem abs_helmholtzInv_le_of_exp_neg_max_bound {μ C : ℝ} {f : ℝ → ℝ} (hμ₀ : 0 < μ)
    (hμ₁ : μ < 1) (hC : 0 ≤ C) (hf : Integrable f volume)
    (hbd : ∀ y, |f y| ≤ C * Real.exp (-μ * max 0 y)) {x : ℝ} (hx : 0 ≤ x) :
    |helmholtzInv f x| ≤
      C * (1 / 2 + 1 / (2 * (1 - μ)) + 1 / (2 * (1 + μ))) * Real.exp (-μ * x) := by
  refine (abs_helmholtzInv_le_helmholtzInv_abs hf x).trans ?_
  rw [helmholtzInv_eq_split hf.abs x]
  have hsplit_Iic : (∫ y in Iic x, Real.exp y * |f y|) =
      (∫ y in Iic (0 : ℝ), Real.exp y * |f y|) + ∫ y in (0 : ℝ)..x, Real.exp y * |f y| := by
    linarith [intervalIntegral.integral_Iic_sub_Iic
      (integrableOn_exp_mul_Iic hf.abs 0) (integrableOn_exp_mul_Iic hf.abs x)]
  rw [hsplit_Iic, mul_add, add_assoc]
  have h_part1 : Real.exp (-x) / 2 * (∫ y in Iic (0 : ℝ), Real.exp y * |f y|) ≤
      C * (1 / 2) * Real.exp (-μ * x) := by
    have hle_int : (∫ y in Iic (0 : ℝ), Real.exp y * |f y|) ≤ C := by
      refine (setIntegral_mono_on (integrableOn_exp_mul_Iic hf.abs 0)
        ((_root_.integrableOn_exp_mul_Iic one_pos 0).const_mul C) measurableSet_Iic
        fun y (hy : y ≤ 0) ↦ ?_).trans_eq ?_
      · have hy_bd := hbd y
        rw [max_eq_left hy, mul_zero, Real.exp_zero, mul_one] at hy_bd
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hy_bd (Real.exp_pos y).le
      · rw [integral_const_mul, integral_exp_mul_Iic one_pos 0, mul_zero, Real.exp_zero,
          div_one, mul_one]
    calc
      Real.exp (-x) / 2 * (∫ y in Iic (0 : ℝ), Real.exp y * |f y|)
          ≤ C * (1 / 2) * Real.exp (-x) := by
          linarith [mul_le_mul_of_nonneg_left hle_int (show 0 ≤ Real.exp (-x) / 2 by positivity)]
      _ ≤ C * (1 / 2) * Real.exp (-μ * x) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
  have h_part2 : Real.exp (-x) / 2 * (∫ y in (0 : ℝ)..x, Real.exp y * |f y|) ≤
      C * (1 / (2 * (1 - μ))) * Real.exp (-μ * x) := by
    have h1mu : 0 < 1 - μ := sub_pos.mpr hμ₁
    have hint_f : IntervalIntegrable (fun y : ℝ ↦ Real.exp y * |f y|) volume 0 x :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
        ((integrableOn_exp_mul_Iic hf.abs x).mono_set Ioc_subset_Iic_self)
    have hint_dom : IntervalIntegrable (fun y : ℝ ↦ C * Real.exp ((1 - μ) * y)) volume 0 x :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 x
    have hle_mid : (∫ y in (0 : ℝ)..x, Real.exp y * |f y|) ≤
        C * (Real.exp ((1 - μ) * x) / (1 - μ)) := by
      refine (intervalIntegral.integral_mono_on hx hint_f hint_dom fun y hy ↦ ?_).trans ?_
      · have hy_bd := hbd y; rw [max_eq_right hy.1] at hy_bd
        calc
          Real.exp y * |f y| ≤ Real.exp y * (C * Real.exp (-μ * y)) :=
              mul_le_mul_of_nonneg_left hy_bd (Real.exp_pos y).le
          _ = C * Real.exp ((1 - μ) * y) := by
              rw [show C * Real.exp ((1 - μ) * y) = C * (Real.exp y * Real.exp (-μ * y)) by
                rw [← Real.exp_add]; congr 2; ring]; ring
      · rw [intervalIntegral.integral_const_mul]
        have hd : ∀ t ∈ uIcc 0 x, HasDerivAt (fun u : ℝ ↦ Real.exp ((1 - μ) * u) / (1 - μ))
            (Real.exp ((1 - μ) * t)) t := fun t _ ↦
          ((((hasDerivAt_id t).const_mul (1 - μ)).exp).div_const (1 - μ)).congr_deriv
            (by dsimp only [id]; field_simp [h1mu.ne'])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).intervalIntegrable 0 x),
          mul_zero, Real.exp_zero]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg zero_le_one h1mu.le)) hC
    calc
      Real.exp (-x) / 2 * (∫ y in (0 : ℝ)..x, Real.exp y * |f y|)
          ≤ Real.exp (-x) / 2 * (C * (Real.exp ((1 - μ) * x) / (1 - μ))) :=
          mul_le_mul_of_nonneg_left hle_mid (by positivity)
      _ = C * (1 / (2 * (1 - μ))) * (Real.exp (-x) * Real.exp ((1 - μ) * x)) := by
          field_simp [h1mu.ne']
      _ = C * (1 / (2 * (1 - μ))) * Real.exp (-μ * x) := by
          rw [← Real.exp_add]; congr 2; ring
  have h_part3 : Real.exp x / 2 * (∫ y in Ioi x, Real.exp (-y) * |f y|) ≤
      C * (1 / (2 * (1 + μ))) * Real.exp (-μ * x) := by
    have h1pmu : 0 < 1 + μ := by linarith
    have hle_right : (∫ y in Ioi x, Real.exp (-y) * |f y|) ≤
        C * (Real.exp (-(1 + μ) * x) / (1 + μ)) := by
      refine (setIntegral_mono_on (integrableOn_exp_neg_mul_Ioi hf.abs x)
        ((_root_.integrableOn_exp_mul_Ioi (by linarith : -(1 + μ) < 0) x).const_mul C)
        measurableSet_Ioi fun y (hy : x < y) ↦ ?_).trans_eq ?_
      · have hy_bd := hbd y; rw [max_eq_right (hx.trans hy.le)] at hy_bd
        calc
          Real.exp (-y) * |f y| ≤ Real.exp (-y) * (C * Real.exp (-μ * y)) :=
              mul_le_mul_of_nonneg_left hy_bd (Real.exp_pos (-y)).le
          _ = C * Real.exp (-(1 + μ) * y) := by
              rw [show C * Real.exp (-(1 + μ) * y) = C * (Real.exp (-y) * Real.exp (-μ * y)) by
                rw [← Real.exp_add]; congr 2; ring]; ring
      · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(1 + μ) < 0) x]
        congr 1; field_simp [h1pmu.ne']
    calc
      Real.exp x / 2 * (∫ y in Ioi x, Real.exp (-y) * |f y|)
          ≤ Real.exp x / 2 * (C * (Real.exp (-(1 + μ) * x) / (1 + μ))) :=
          mul_le_mul_of_nonneg_left hle_right (by positivity)
      _ = C * (1 / (2 * (1 + μ))) * (Real.exp x * Real.exp (-(1 + μ) * x)) := by
          field_simp [h1pmu.ne']
      _ = C * (1 / (2 * (1 + μ))) * Real.exp (-μ * x) := by
          rw [← Real.exp_add]; congr 2; ring
  linarith

/-- Accelerated right-half-line exponential decay bound for `helmholtzDerivInv`: if `0 < μ < 1`,
`0 ≤ C`, `f ∈ L¹(ℝ)`, and `|f y| ≤ C * exp (-μ * max 0 y)` for all `y`, then for every `x ≥ 0`,
`|helmholtzDerivInv f x| ≤ C * (1 / 2 + 1 / (2 * (1 - μ)) + 1 / (2 * (1 + μ))) * exp (-μ * x)`.
-/
theorem abs_helmholtzDerivInv_le_of_exp_neg_max_bound {μ C : ℝ} {f : ℝ → ℝ} (hμ₀ : 0 < μ)
    (hμ₁ : μ < 1) (hC : 0 ≤ C) (hf : Integrable f volume)
    (hbd : ∀ y, |f y| ≤ C * Real.exp (-μ * max 0 y)) {x : ℝ} (hx : 0 ≤ x) :
    |helmholtzDerivInv f x| ≤
      C * (1 / 2 + 1 / (2 * (1 - μ)) + 1 / (2 * (1 + μ))) * Real.exp (-μ * x) := by
  have hbd_abs : ∀ y, |(|f y|)| ≤ C * Real.exp (-μ * max 0 y) := fun y ↦ by
    rw [abs_abs]; exact hbd y
  exact (abs_helmholtzDerivInv_le_helmholtzInv_abs hf x).trans ((le_abs_self _).trans
    (abs_helmholtzInv_le_of_exp_neg_max_bound hμ₀ hμ₁ hC hf.abs hbd_abs hx))

end CamassaHolm
