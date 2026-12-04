module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Half-Line Second-Order Linear ODEs and Schrödinger $L^2$ Radiation Selection

This module develops reusable constant-coefficient second-order ODE and half-line $L^2$
radiation-selection theory for transparent boundary conditions of the one-dimensional Schrödinger
equation under standard Lean axioms:

1. **Second-order exponential general solutions on open convex real intervals**:
   `ODE.exists_cexp_add_of_deriv_deriv_eq_sq_on` classifies all $C^2$ solutions of
   $y'' = \lambda^2 y$ ($\lambda \ne 0$) on any open convex set $U \subseteq \mathbb{R}$,
   specialized to half-lines in `ODE.exists_cexp_add_of_deriv_deriv_eq_sq_Ioi` and
   `ODE.exists_cexp_add_of_deriv_deriv_eq_sq_Iio`, together with linear independence of
   exponential modes on nonempty open sets (`ODE.cexp_add_cexp_neg_eq_zero_iff_on`).
2. **Schrödinger Laplace-domain dispersion root**:
   `PDE.schrodingerDispersionRoot` defines $\lambda(s, V) = (-i s + V)^{1/2}$, with definitional
   formula `PDE.schrodingerDispersionRoot_def`, algebraic square identity
   `PDE.schrodingerDispersionRoot_sq`, fourth-quadrant inequalities
   `PDE.re_schrodingerDispersionRoot_pos` and `PDE.im_schrodingerDispersionRoot_neg` for
   $\mathrm{Re}(s) > 0$, and unique right-half-plane root characterization
   `PDE.eq_schrodingerDispersionRoot_iff`.
3. **Half-line $L^2$ dichotomy and Dirichlet-to-Neumann radiation selection**:
   for $\mathrm{Re}(\lambda) > 0$, decaying vs. growing exponential $L^2$ membership on right and
   left half-lines (`PDE.memLp_cexp_neg_mul_Ioi`, `PDE.not_memLp_cexp_pos_mul_Ioi`,
   `PDE.memLp_cexp_pos_mul_Iio`, `PDE.not_memLp_cexp_neg_mul_Iio`), exact modal $L^2$ selection
   (`PDE.memLp_Ioi_cexp_add_iff`, `PDE.memLp_Iio_cexp_add_iff`), and exterior half-line
   exponential representation and boundary derivative laws
   (`PDE.eq_cexp_neg_mul_sub_of_memLp_Ioi`, `PDE.eq_cexp_pos_mul_sub_of_memLp_Iio`).
4. **Concrete witnesses and sharpness counterexamples**:
   explicit benchmark witness at $(s, V, a) = (1, 0, 0)$
   (`PDE.exists_halfLine_radiation_witness_one_zero`), non-$L^2$ growing-mode counterexample
   (`PDE.not_memLp_Ioi_growing_mode_witness`), and sharpness witnesses for $\lambda \ne 0$
   (`ODE.not_exists_cexp_add_of_deriv_deriv_eq_zero_witness`) and openness of $U$
   (`ODE.not_cexp_add_eq_zero_iff_singleton`).

## Main declarations

* `ODE.exists_cexp_add_of_deriv_deriv_eq_sq_on`,
  `ODE.exists_cexp_add_of_deriv_deriv_eq_sq_Ioi`,
  `ODE.exists_cexp_add_of_deriv_deriv_eq_sq_Iio`,
  `ODE.cexp_add_cexp_neg_eq_zero_iff_on`,
  `ODE.not_exists_cexp_add_of_deriv_deriv_eq_zero_witness`,
  `ODE.not_cexp_add_eq_zero_iff_singleton`.
* `PDE.schrodingerDispersionRoot`, `PDE.schrodingerDispersionRoot_def`,
  `PDE.schrodingerDispersionRoot_sq`, `PDE.re_schrodingerDispersionRoot_pos`,
  `PDE.im_schrodingerDispersionRoot_neg`, `PDE.eq_schrodingerDispersionRoot_iff`.
* `PDE.memLp_cexp_neg_mul_Ioi`, `PDE.not_memLp_cexp_pos_mul_Ioi`,
  `PDE.memLp_cexp_pos_mul_Iio`, `PDE.not_memLp_cexp_neg_mul_Iio`,
  `PDE.memLp_Ioi_cexp_add_iff`, `PDE.memLp_Iio_cexp_add_iff`,
  `PDE.eq_cexp_neg_mul_sub_of_memLp_Ioi`, `PDE.eq_cexp_pos_mul_sub_of_memLp_Iio`,
  `PDE.exists_halfLine_radiation_witness_one_zero`,
  `PDE.not_memLp_Ioi_growing_mode_witness`.
-/

public section

open Filter MeasureTheory Set Topology

namespace ODE

/-! ### 1. Second-Order Exponential General Solutions on Open Convex Real Sets -/

private lemma hasDerivAt_cexp_const_mul (r : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (r * (t : ℂ)))
      (r * Complex.exp (r * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ r * (t : ℂ)) r x := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      ((Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt).const_mul r
  simpa only [mul_comm (Complex.exp _)] using hlin.cexp

private lemma exists_eq_const_mul_cexp_of_hasDerivAt_on {U : Set ℝ} (hUo : IsOpen U)
    (hUc : Convex ℝ U) (r : ℂ) {f : ℝ → ℂ} (hf : ∀ x ∈ U, HasDerivAt f (r * f x) x) :
    ∃ c : ℂ, ∀ x ∈ U, f x = c * Complex.exp (r * (x : ℂ)) := by
  let g : ℝ → ℂ := fun x ↦ f x * Complex.exp (-r * (x : ℂ))
  have hg_hasDeriv : ∀ x ∈ U, HasDerivAt g 0 x := fun x hx ↦ by
    have hprod := (hf x hx).mul (hasDerivAt_cexp_const_mul (-r) x)
    have hzero : (r * f x) * Complex.exp (-r * (x : ℂ)) +
        f x * (-r * Complex.exp (-r * (x : ℂ))) = 0 := by ring
    rwa [hzero] at hprod
  have hg_diff : DifferentiableOn ℝ g U := fun x hx ↦
    (hg_hasDeriv x hx).differentiableAt.differentiableWithinAt
  have hg_deriv : U.EqOn (deriv g) 0 := fun x hx ↦ (hg_hasDeriv x hx).deriv
  obtain ⟨c, hc⟩ := hUo.exists_is_const_of_deriv_eq_zero hUc.isPreconnected hg_diff hg_deriv
  refine ⟨c, fun x hx ↦ ?_⟩
  calc
    f x = g x * Complex.exp (r * (x : ℂ)) := by
      simp only [g, mul_assoc, ← Complex.exp_add]
      have hsum : -r * (x : ℂ) + r * (x : ℂ) = 0 := by ring
      rw [hsum, Complex.exp_zero, mul_one]
    _ = c * Complex.exp (r * (x : ℂ)) := by rw [hc x hx]

/-- Any $C^2$ function $y : \mathbb{R} \to \mathbb{C}$ solving $y''(x) = \lambda^2 y(x)$ on an open
convex set $U \subseteq \mathbb{R}$ with $\lambda \ne 0$ is a complex linear combination of
$\exp(\lambda x)$ and $\exp(-\lambda x)$ on $U$. -/
theorem exists_cexp_add_of_deriv_deriv_eq_sq_on {U : Set ℝ} {lam : ℂ} {y : ℝ → ℂ}
    (hUo : IsOpen U) (hUc : Convex ℝ U) (hlam : lam ≠ 0) (hy : ContDiffOn ℝ 2 y U)
    (hode : ∀ x ∈ U, deriv (deriv y) x = lam ^ 2 * y x) :
    ∃ c₁ c₂ : ℂ, ∀ x ∈ U,
      y x = c₁ * Complex.exp (lam * (x : ℂ)) + c₂ * Complex.exp (-lam * (x : ℂ)) := by
  have hy_diff : ∀ x ∈ U, DifferentiableAt ℝ y x := fun x hx ↦
    (hy.differentiableOn (by decide) x hx).differentiableAt (hUo.mem_nhds hx)
  have hy'_c1 : ContDiffOn ℝ 1 (deriv y) U := hy.deriv_of_isOpen hUo (by norm_num)
  have hy'_diff : ∀ x ∈ U, DifferentiableAt ℝ (deriv y) x := fun x hx ↦
    (hy'_c1.differentiableOn one_ne_zero x hx).differentiableAt (hUo.mem_nhds hx)
  let z : ℝ → ℂ := fun x ↦ deriv y x - lam * y x
  have hz_deriv : ∀ x ∈ U, HasDerivAt z (-lam * z x) x := fun x hx ↦ by
    have h1 := (hy'_diff x hx).hasDerivAt.sub ((hy_diff x hx).hasDerivAt.const_mul lam)
    convert h1 using 1
    dsimp only [z]
    rw [hode x hx]
    ring
  obtain ⟨d₁, hd₁⟩ := exists_eq_const_mul_cexp_of_hasDerivAt_on hUo hUc (-lam) hz_deriv
  let c₂ : ℂ := -d₁ / (2 * lam)
  let u : ℝ → ℂ := fun x ↦ y x - c₂ * Complex.exp (-lam * (x : ℂ))
  have hu_deriv : ∀ x ∈ U, HasDerivAt u (lam * u x) x := fun x hx ↦ by
    have h1 := (hy_diff x hx).hasDerivAt.sub ((hasDerivAt_cexp_const_mul (-lam) x).const_mul c₂)
    convert h1 using 1
    have hzx : deriv y x = lam * y x + d₁ * Complex.exp (-lam * (x : ℂ)) := by
      have hsub : deriv y x - lam * y x = d₁ * Complex.exp (-lam * (x : ℂ)) := hd₁ x hx
      linear_combination hsub
    dsimp only [u, c₂]
    rw [hzx]
    have h2lam : (2 : ℂ) * lam ≠ 0 := mul_ne_zero (by norm_num) hlam
    field_simp [h2lam]
    ring
  obtain ⟨c₁, hc₁⟩ := exists_eq_const_mul_cexp_of_hasDerivAt_on hUo hUc lam hu_deriv
  refine ⟨c₁, c₂, fun x hx ↦ ?_⟩
  have hux : y x - c₂ * Complex.exp (-lam * (x : ℂ)) = c₁ * Complex.exp (lam * (x : ℂ)) :=
    hc₁ x hx
  linear_combination hux

/-- Right half-line specialization of `ODE.exists_cexp_add_of_deriv_deriv_eq_sq_on` on
`Set.Ioi a` $= (a, \infty)$. -/
theorem exists_cexp_add_of_deriv_deriv_eq_sq_Ioi {lam : ℂ} {y : ℝ → ℂ} {a : ℝ}
    (hlam : lam ≠ 0) (hy : ContDiffOn ℝ 2 y (Set.Ioi a))
    (hode : ∀ x ∈ Set.Ioi a, deriv (deriv y) x = lam ^ 2 * y x) :
    ∃ c₁ c₂ : ℂ, ∀ x ∈ Set.Ioi a,
      y x = c₁ * Complex.exp (lam * (x : ℂ)) + c₂ * Complex.exp (-lam * (x : ℂ)) :=
  exists_cexp_add_of_deriv_deriv_eq_sq_on isOpen_Ioi (convex_Ioi a) hlam hy hode

/-- Left half-line specialization of `ODE.exists_cexp_add_of_deriv_deriv_eq_sq_on` on
`Set.Iio b` $= (-\infty, b)$. -/
theorem exists_cexp_add_of_deriv_deriv_eq_sq_Iio {lam : ℂ} {y : ℝ → ℂ} {b : ℝ}
    (hlam : lam ≠ 0) (hy : ContDiffOn ℝ 2 y (Set.Iio b))
    (hode : ∀ x ∈ Set.Iio b, deriv (deriv y) x = lam ^ 2 * y x) :
    ∃ c₁ c₂ : ℂ, ∀ x ∈ Set.Iio b,
      y x = c₁ * Complex.exp (lam * (x : ℂ)) + c₂ * Complex.exp (-lam * (x : ℂ)) :=
  exists_cexp_add_of_deriv_deriv_eq_sq_on isOpen_Iio (convex_Iio b) hlam hy hode

/-- Linear independence of $\exp(\lambda x)$ and $\exp(-\lambda x)$ ($\lambda \ne 0$) on any
nonempty open subset $U \subseteq \mathbb{R}$. -/
theorem cexp_add_cexp_neg_eq_zero_iff_on {U : Set ℝ} {lam c₁ c₂ : ℂ}
    (hUo : IsOpen U) (hUne : U.Nonempty) (hlam : lam ≠ 0) :
    (∀ x ∈ U, c₁ * Complex.exp (lam * (x : ℂ)) + c₂ * Complex.exp (-lam * (x : ℂ)) = 0) ↔
      c₁ = 0 ∧ c₂ = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hUne
    let f : ℝ → ℂ := fun x ↦
      c₁ * Complex.exp (lam * (x : ℂ)) + c₂ * Complex.exp (-lam * (x : ℂ))
    have hf_ev : f =ᶠ[𝓝 x₀] 0 := eventually_of_mem (hUo.mem_nhds hx₀) h
    have hf_deriv0 : deriv f x₀ = 0 := by
      rw [hf_ev.deriv_eq]
      simp
    have hf_hasDeriv : HasDerivAt f
        (c₁ * (lam * Complex.exp (lam * (x₀ : ℂ))) +
          c₂ * (-lam * Complex.exp (-lam * (x₀ : ℂ)))) x₀ :=
      ((hasDerivAt_cexp_const_mul lam x₀).const_mul c₁).add
        ((hasDerivAt_cexp_const_mul (-lam) x₀).const_mul c₂)
    have hval : c₁ * Complex.exp (lam * (x₀ : ℂ)) + c₂ * Complex.exp (-lam * (x₀ : ℂ)) = 0 :=
      h x₀ hx₀
    have hder : c₁ * (lam * Complex.exp (lam * (x₀ : ℂ))) +
        c₂ * (-lam * Complex.exp (-lam * (x₀ : ℂ))) = 0 := by
      rw [← hf_hasDeriv.deriv, hf_deriv0]
    have hprod1 : (2 * lam) * (c₁ * Complex.exp (lam * (x₀ : ℂ))) = 0 := by
      linear_combination lam * hval + hder
    have h2lam : (2 : ℂ) * lam ≠ 0 := mul_ne_zero (by norm_num) hlam
    have hc₁ : c₁ = 0 := by
      rcases mul_eq_zero.mp hprod1 with h0 | h0
      · exact absurd h0 h2lam
      · exact (mul_eq_zero.mp h0).resolve_right (Complex.exp_ne_zero _)
    have hc₂ : c₂ = 0 := by
      rw [hc₁, zero_mul, zero_add] at hval
      exact (mul_eq_zero.mp hval).resolve_right (Complex.exp_ne_zero _)
    exact ⟨hc₁, hc₂⟩
  · rintro ⟨rfl, rfl⟩ x _
    simp

/-- Sharpness witness for `ODE.exists_cexp_add_of_deriv_deriv_eq_sq_on`: when $\lambda = 0$,
$y(x) = x$ solves $y'' = 0^2 y$ on $(0, \infty)$ without being a linear combination of
$\exp(0 \cdot x)$ and $\exp(-0 \cdot x)$. -/
theorem not_exists_cexp_add_of_deriv_deriv_eq_zero_witness :
    let y : ℝ → ℂ := fun x ↦ (x : ℂ)
    ContDiffOn ℝ 2 y (Set.Ioi (0 : ℝ)) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), deriv (deriv y) x = (0 : ℂ) ^ 2 * y x) ∧
      ¬ ∃ c₁ c₂ : ℂ, ∀ x ∈ Set.Ioi (0 : ℝ),
        y x = c₁ * Complex.exp ((0 : ℂ) * (x : ℂ)) + c₂ * Complex.exp (-(0 : ℂ) * (x : ℂ)) := by
  refine ⟨Complex.ofRealCLM.contDiff.contDiffOn, fun x _ ↦ ?_, ?_⟩
  · have hderiv : deriv (fun t : ℝ ↦ (t : ℂ)) = fun _ ↦ (1 : ℂ) := by
      ext t
      exact (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.deriv
    rw [hderiv, deriv_const]
    ring
  · rintro ⟨c₁, c₂, hc⟩
    have h1 := hc 1 (by norm_num)
    have h2 := hc 2 (by norm_num)
    simp only [zero_mul, neg_zero, Complex.exp_zero, mul_one] at h1 h2
    have h12 : (1 : ℂ) = (2 : ℂ) := h1.trans h2.symm
    norm_num at h12

/-- Sharpness witness for `ODE.cexp_add_cexp_neg_eq_zero_iff_on`: on the nonempty non-open
singleton $U = \{0\}$, $\exp(x) - \exp(-x)$ vanishes identically despite nonzero coefficients. -/
theorem not_cexp_add_eq_zero_iff_singleton :
    let U : Set ℝ := {0}
    U.Nonempty ∧ Convex ℝ U ∧
      (∀ x ∈ U, (1 : ℂ) * Complex.exp ((1 : ℂ) * (x : ℂ)) +
        (-1 : ℂ) * Complex.exp (-(1 : ℂ) * (x : ℂ)) = 0) ∧
      (1 : ℂ) ≠ 0 := by
  refine ⟨⟨0, rfl⟩, convex_singleton 0, fun x hx ↦ ?_, one_ne_zero⟩
  rcases hx with rfl
  simp

end ODE

/-! ### 2. Schrödinger Dispersion Root and Half-Line $L^2$ Radiation Selection -/

namespace PDE

/-- Principal-branch Schrödinger Laplace-domain dispersion root
$\lambda(s, V) = (-i s + V)^{1/2}$ for complex frequency $s \in \mathbb{C}$ and real potential
$V \in \mathbb{R}$. -/
noncomputable def schrodingerDispersionRoot (s : ℂ) (V : ℝ) : ℂ :=
  (-Complex.I * s + (V : ℂ)) ^ ((2 : ℂ)⁻¹)

/-- Definitional formula for `PDE.schrodingerDispersionRoot`. -/
theorem schrodingerDispersionRoot_def (s : ℂ) (V : ℝ) :
    schrodingerDispersionRoot s V = (-Complex.I * s + (V : ℂ)) ^ ((2 : ℂ)⁻¹) := by
  rfl

/-- Squaring `PDE.schrodingerDispersionRoot s V` recovers $-i s + V$. -/
@[simp, grind =]
theorem schrodingerDispersionRoot_sq (s : ℂ) (V : ℝ) :
    (schrodingerDispersionRoot s V) ^ 2 = -Complex.I * s + (V : ℂ) := by
  rw [schrodingerDispersionRoot_def]
  exact Complex.cpow_ofNat_inv_pow (-Complex.I * s + (V : ℂ)) 2

/-- In the open right half-plane $\mathrm{Re}(s) > 0$, `PDE.schrodingerDispersionRoot s V` has
strictly positive real part. -/
theorem re_schrodingerDispersionRoot_pos {s : ℂ} (hs : 0 < s.re) (V : ℝ) :
    0 < (schrodingerDispersionRoot s V).re := by
  let z : ℂ := -Complex.I * s + (V : ℂ)
  rw [schrodingerDispersionRoot_def]
  change 0 < (z ^ ((2 : ℂ)⁻¹)).re
  rw [Complex.cpow_inv_two_re, Real.sqrt_pos]
  have him : z.im = -s.re := by
    simp [z]
  have him_ne : z.im ≠ 0 := by
    rw [him]
    linarith
  have hsq : z.re ^ 2 < ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_pos_of_ne_zero him_ne]
  have habs : |z.re| < ‖z‖ := by
    rw [← sq_abs] at hsq
    exact (abs_lt_of_sq_lt_sq' hsq (norm_nonneg z)).2
  have hsum : 0 < ‖z‖ + z.re := by
    linarith [neg_le_abs z.re]
  positivity

/-- In the open right half-plane $\mathrm{Re}(s) > 0$, `PDE.schrodingerDispersionRoot s V` has
strictly negative imaginary part. -/
theorem im_schrodingerDispersionRoot_neg {s : ℂ} (hs : 0 < s.re) (V : ℝ) :
    (schrodingerDispersionRoot s V).im < 0 := by
  have hre : 0 < (schrodingerDispersionRoot s V).re := re_schrodingerDispersionRoot_pos hs V
  have him : ((schrodingerDispersionRoot s V) ^ 2).im = -s.re := by
    rw [schrodingerDispersionRoot_sq]
    simp
  rw [sq, Complex.mul_im] at him
  nlinarith

/-- Unique right-half-plane root characterization: for $\mathrm{Re}(s) > 0$ and $V \in \mathbb{R}$,
$\mu^2 = -i s + V$ with $\mathrm{Re}(\mu) > 0$ holds if and only if $\mu$ equals
`PDE.schrodingerDispersionRoot s V`. -/
theorem eq_schrodingerDispersionRoot_iff {s μ : ℂ} (hs : 0 < s.re) (V : ℝ) :
    μ ^ 2 = -Complex.I * s + (V : ℂ) ∧ 0 < μ.re ↔ μ = schrodingerDispersionRoot s V := by
  constructor
  · rintro ⟨hsq, hre⟩
    have hr_sq : (schrodingerDispersionRoot s V) ^ 2 = -Complex.I * s + (V : ℂ) :=
      schrodingerDispersionRoot_sq s V
    have hr_re : 0 < (schrodingerDispersionRoot s V).re :=
      re_schrodingerDispersionRoot_pos hs V
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans hr_sq.symm) with h | h
    · exact h
    · exfalso
      rw [h, Complex.neg_re] at hre
      linarith
  · rintro rfl
    exact ⟨schrodingerDispersionRoot_sq s V, re_schrodingerDispersionRoot_pos hs V⟩

private lemma cexp_mul_ofReal_aestronglyMeasurable (r : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp (r * (x : ℂ))) μ := by
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp (r * (x : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  exact hcont.aestronglyMeasurable

private lemma norm_sq_cexp_mul_ofReal (r : ℂ) (x : ℝ) :
    ‖Complex.exp (r * (x : ℂ))‖ ^ 2 = Real.exp ((2 * r.re) * x) := by
  rw [Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

private lemma memLp_two_cexp_iff_integrable (r : ℂ) (μ : Measure ℝ) :
    MemLp (fun x : ℝ ↦ Complex.exp (r * (x : ℂ))) 2 μ ↔
      Integrable (fun x : ℝ ↦ Real.exp ((2 * r.re) * x)) μ := by
  rw [memLp_two_iff_integrable_sq_norm (cexp_mul_ofReal_aestronglyMeasurable r μ)]
  simp only [norm_sq_cexp_mul_ofReal]

/-- For $\mathrm{Re}(\lambda) > 0$, $x \mapsto \exp(-\lambda x)$ belongs to $L^2((a, \infty))$. -/
theorem memLp_cexp_neg_mul_Ioi {lam : ℂ} (hlam : 0 < lam.re) (a : ℝ) :
    MeasureTheory.MemLp (fun x : ℝ ↦ Complex.exp (-lam * (x : ℂ))) 2
      (MeasureTheory.volume.restrict (Set.Ioi a)) := by
  rw [memLp_two_cexp_iff_integrable]
  change IntegrableOn (fun x : ℝ ↦ Real.exp ((2 * (-lam).re) * x)) (Set.Ioi a)
  rw [TauCeti.integrableOn_exp_mul_Ioi_iff, Complex.neg_re]
  linarith

/-- For $\mathrm{Re}(\lambda) > 0$, $x \mapsto \exp(\lambda x)$ does not belong to
$L^2((a, \infty))$. -/
theorem not_memLp_cexp_pos_mul_Ioi {lam : ℂ} (hlam : 0 < lam.re) (a : ℝ) :
    ¬ MeasureTheory.MemLp (fun x : ℝ ↦ Complex.exp (lam * (x : ℂ))) 2
      (MeasureTheory.volume.restrict (Set.Ioi a)) := by
  rw [memLp_two_cexp_iff_integrable]
  change ¬ IntegrableOn (fun x : ℝ ↦ Real.exp ((2 * lam.re) * x)) (Set.Ioi a)
  rw [TauCeti.integrableOn_exp_mul_Ioi_iff]
  linarith

/-- For $\mathrm{Re}(\lambda) > 0$, $x \mapsto \exp(\lambda x)$ belongs to $L^2((-\infty, b))$. -/
theorem memLp_cexp_pos_mul_Iio {lam : ℂ} (hlam : 0 < lam.re) (b : ℝ) :
    MeasureTheory.MemLp (fun x : ℝ ↦ Complex.exp (lam * (x : ℂ))) 2
      (MeasureTheory.volume.restrict (Set.Iio b)) := by
  rw [memLp_two_cexp_iff_integrable]
  change IntegrableOn (fun x : ℝ ↦ Real.exp ((2 * lam.re) * x)) (Set.Iio b)
  rw [← integrableOn_Iic_iff_integrableOn_Iio, TauCeti.integrableOn_exp_mul_Iic_iff]
  linarith

/-- For $\mathrm{Re}(\lambda) > 0$, $x \mapsto \exp(-\lambda x)$ does not belong to
$L^2((-\infty, b))$. -/
theorem not_memLp_cexp_neg_mul_Iio {lam : ℂ} (hlam : 0 < lam.re) (b : ℝ) :
    ¬ MeasureTheory.MemLp (fun x : ℝ ↦ Complex.exp (-lam * (x : ℂ))) 2
      (MeasureTheory.volume.restrict (Set.Iio b)) := by
  rw [memLp_two_cexp_iff_integrable]
  change ¬ IntegrableOn (fun x : ℝ ↦ Real.exp ((2 * (-lam).re) * x)) (Set.Iio b)
  rw [← integrableOn_Iic_iff_integrableOn_Iio, TauCeti.integrableOn_exp_mul_Iic_iff,
    Complex.neg_re]
  linarith

/-- Right half-line $L^2$ modal selection: for $\mathrm{Re}(\lambda) > 0$, a linear combination
$c_1 \exp(\lambda x) + c_2 \exp(-\lambda x)$ belongs to $L^2((a, \infty))$ if and only if
$c_1 = 0$. -/
theorem memLp_Ioi_cexp_add_iff {lam c₁ c₂ : ℂ} (hlam : 0 < lam.re) (a : ℝ) :
    MeasureTheory.MemLp
        (fun x : ℝ ↦ c₁ * Complex.exp (lam * (x : ℂ)) + c₂ * Complex.exp (-lam * (x : ℂ)))
        2 (MeasureTheory.volume.restrict (Set.Ioi a)) ↔
      c₁ = 0 := by
  let μ := MeasureTheory.volume.restrict (Set.Ioi a)
  let e_pos : ℝ → ℂ := fun x ↦ Complex.exp (lam * (x : ℂ))
  let e_neg : ℝ → ℂ := fun x ↦ Complex.exp (-lam * (x : ℂ))
  have he_neg : MemLp e_neg 2 μ := memLp_cexp_neg_mul_Ioi hlam a
  have hne_pos : ¬ MemLp e_pos 2 μ := not_memLp_cexp_pos_mul_Ioi hlam a
  constructor
  · intro hf
    by_contra hc₁
    have hsub : MemLp (fun x ↦ (c₁ * e_pos x + c₂ * e_neg x) - c₂ • e_neg x) 2 μ :=
      hf.sub (he_neg.const_smul c₂)
    have hmul : MemLp (fun x ↦ c₁⁻¹ • ((c₁ * e_pos x + c₂ * e_neg x) - c₂ • e_neg x)) 2 μ :=
      hsub.const_smul c₁⁻¹
    have heq : (fun x ↦ c₁⁻¹ • ((c₁ * e_pos x + c₂ * e_neg x) - c₂ • e_neg x)) = e_pos := by
      ext x
      simp only [smul_eq_mul]
      field_simp [hc₁]
      ring
    rw [heq] at hmul
    exact hne_pos hmul
  · rintro rfl
    have heq : (fun x : ℝ ↦
        (0 : ℂ) * Complex.exp (lam * (x : ℂ)) + c₂ * Complex.exp (-lam * (x : ℂ))) =
        fun x ↦ c₂ • e_neg x := by
      ext x
      simp [e_neg]
    rw [heq]
    exact he_neg.const_smul c₂

/-- Left half-line $L^2$ modal selection: for $\mathrm{Re}(\lambda) > 0$, a linear combination
$c_1 \exp(\lambda x) + c_2 \exp(-\lambda x)$ belongs to $L^2((-\infty, b))$ if and only if
$c_2 = 0$. -/
theorem memLp_Iio_cexp_add_iff {lam c₁ c₂ : ℂ} (hlam : 0 < lam.re) (b : ℝ) :
    MeasureTheory.MemLp
        (fun x : ℝ ↦ c₁ * Complex.exp (lam * (x : ℂ)) + c₂ * Complex.exp (-lam * (x : ℂ)))
        2 (MeasureTheory.volume.restrict (Set.Iio b)) ↔
      c₂ = 0 := by
  let μ := MeasureTheory.volume.restrict (Set.Iio b)
  let e_pos : ℝ → ℂ := fun x ↦ Complex.exp (lam * (x : ℂ))
  let e_neg : ℝ → ℂ := fun x ↦ Complex.exp (-lam * (x : ℂ))
  have he_pos : MemLp e_pos 2 μ := memLp_cexp_pos_mul_Iio hlam b
  have hne_neg : ¬ MemLp e_neg 2 μ := not_memLp_cexp_neg_mul_Iio hlam b
  constructor
  · intro hf
    by_contra hc₂
    have hsub : MemLp (fun x ↦ (c₁ * e_pos x + c₂ * e_neg x) - c₁ • e_pos x) 2 μ :=
      hf.sub (he_pos.const_smul c₁)
    have hmul : MemLp (fun x ↦ c₂⁻¹ • ((c₁ * e_pos x + c₂ * e_neg x) - c₁ • e_pos x)) 2 μ :=
      hsub.const_smul c₂⁻¹
    have heq : (fun x ↦ c₂⁻¹ • ((c₁ * e_pos x + c₂ * e_neg x) - c₁ • e_pos x)) = e_neg := by
      ext x
      simp only [smul_eq_mul]
      field_simp [hc₂]
      ring
    rw [heq] at hmul
    exact hne_neg hmul
  · rintro rfl
    have heq : (fun x : ℝ ↦
        c₁ * Complex.exp (lam * (x : ℂ)) + (0 : ℂ) * Complex.exp (-lam * (x : ℂ))) =
        fun x ↦ c₁ • e_pos x := by
      ext x
      simp [e_pos]
    rw [heq]
    exact he_pos.const_smul c₁

private lemma hasDerivAt_cexp_const_mul_sub (r : ℂ) (a : ℝ) (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (r * ((t - a : ℝ) : ℂ)) * c)
      ((r * Complex.exp (r * ((x - a : ℝ) : ℂ))) * c) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ r * ((t - a : ℝ) : ℂ)) r x := by
    have hsub : HasDerivAt (fun t : ℝ ↦ ((t - a : ℝ) : ℂ)) 1 x := by
      have hid := (Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt.sub_const (a : ℂ)
      simpa using hid
    simpa only [mul_one] using hsub.const_mul r
  simpa only [mul_comm (Complex.exp _)] using hlin.cexp.mul_const c

private lemma eqOn_Ici_of_eqOn_Ioi {y g : ℝ → ℂ} {a : ℝ}
    (hy_cont : ContinuousOn y (Set.Ici a)) (hg_cont : Continuous g)
    (h_ioi : Set.EqOn y g (Set.Ioi a)) : Set.EqOn y g (Set.Ici a) := by
  intro x hx
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with hax | hlt
  · rw [← hax]
    have hy_t : Tendsto y (𝓝[>] a) (𝓝 (y a)) :=
      (hy_cont a Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self
    have hg_t : Tendsto g (𝓝[>] a) (𝓝 (g a)) :=
      hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (hy_t.congr' (eventually_of_mem self_mem_nhdsWithin h_ioi)) hg_t
  · exact h_ioi hlt

private lemma eqOn_Iic_of_eqOn_Iio {y g : ℝ → ℂ} {b : ℝ}
    (hy_cont : ContinuousOn y (Set.Iic b)) (hg_cont : Continuous g)
    (h_iio : Set.EqOn y g (Set.Iio b)) : Set.EqOn y g (Set.Iic b) := by
  intro x hx
  rcases eq_or_lt_of_le (Set.mem_Iic.mp hx) with hxb | hlt
  · rw [hxb]
    have hy_t : Tendsto y (𝓝[<] b) (𝓝 (y b)) :=
      (hy_cont b Set.self_mem_Iic).mono Set.Iio_subset_Iic_self
    have hg_t : Tendsto g (𝓝[<] b) (𝓝 (g b)) :=
      hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (hy_t.congr' (eventually_of_mem self_mem_nhdsWithin h_iio)) hg_t
  · exact h_iio hlt

/-- Right exterior half-line $L^2$ radiation theorem: if $\mathrm{Re}(\lambda) > 0$, $y$ is
continuous on $[a, \infty)$, $C^2$ on $(a, \infty)$, solves $y'' = \lambda^2 y$ on $(a, \infty)$,
and belongs to $L^2((a, \infty))$, then $y(x) = \exp(-\lambda(x - a)) y(a)$ on $[a, \infty)$ and
$\partial_x^+ y(a) = -\lambda y(a)$. -/
theorem eq_cexp_neg_mul_sub_of_memLp_Ioi {lam : ℂ} {y : ℝ → ℂ} {a : ℝ}
    (hlam : 0 < lam.re) (hy_cont : ContinuousOn y (Set.Ici a))
    (hy_c2 : ContDiffOn ℝ 2 y (Set.Ioi a))
    (hode : ∀ x ∈ Set.Ioi a, deriv (deriv y) x = lam ^ 2 * y x)
    (hy_mem : MeasureTheory.MemLp y 2 (MeasureTheory.volume.restrict (Set.Ioi a))) :
    (∀ x ∈ Set.Ici a, y x = Complex.exp (-lam * ((x - a : ℝ) : ℂ)) * y a) ∧
      derivWithin y (Set.Ici a) a = -lam * y a := by
  have hlam_ne : lam ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hlam
    exact lt_irrefl 0 hlam
  obtain ⟨c₁, c₂, h_ioi⟩ := ODE.exists_cexp_add_of_deriv_deriv_eq_sq_Ioi hlam_ne hy_c2 hode
  have hae : y =ᵐ[MeasureTheory.volume.restrict (Set.Ioi a)]
      fun x : ℝ ↦ c₁ * Complex.exp (lam * (x : ℂ)) + c₂ * Complex.exp (-lam * (x : ℂ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact h_ioi x hx
  have hc₁ : c₁ = 0 := (memLp_Ioi_cexp_add_iff hlam a).mp (MemLp.ae_eq hae hy_mem)
  have h_ioi' : Set.EqOn y (fun x : ℝ ↦ c₂ * Complex.exp (-lam * (x : ℂ))) (Set.Ioi a) := by
    intro x hx
    rw [h_ioi x hx, hc₁, zero_mul, zero_add]
  have hg_cont : Continuous (fun x : ℝ ↦ c₂ * Complex.exp (-lam * (x : ℂ))) :=
    continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have h_ici : Set.EqOn y (fun x : ℝ ↦ c₂ * Complex.exp (-lam * (x : ℂ))) (Set.Ici a) :=
    eqOn_Ici_of_eqOn_Ioi hy_cont hg_cont h_ioi'
  have hya : y a = c₂ * Complex.exp (-lam * (a : ℂ)) := h_ici Set.self_mem_Ici
  have h_eq : ∀ x ∈ Set.Ici a, y x = Complex.exp (-lam * ((x - a : ℝ) : ℂ)) * y a := by
    intro x hx
    rw [h_ici hx, hya]
    calc
      c₂ * Complex.exp (-lam * (x : ℂ))
          = c₂ * (Complex.exp (-lam * ((x - a : ℝ) : ℂ)) * Complex.exp (-lam * (a : ℂ))) := by
            rw [← Complex.exp_add]
            congr 2
            push_cast
            ring
      _ = Complex.exp (-lam * ((x - a : ℝ) : ℂ)) * (c₂ * Complex.exp (-lam * (a : ℂ))) := by ring
  refine ⟨h_eq, ?_⟩
  let h : ℝ → ℂ := fun x ↦ Complex.exp (-lam * ((x - a : ℝ) : ℂ)) * y a
  have hh_deriv : HasDerivWithinAt h (-lam * y a) (Set.Ici a) a := by
    have hd := hasDerivAt_cexp_const_mul_sub (-lam) a (y a) a
    have hexp0 : (-lam * Complex.exp (-lam * ((a - a : ℝ) : ℂ))) * y a = -lam * y a := by
      simp
    rw [hexp0] at hd
    exact hd.hasDerivWithinAt
  have hy_deriv : HasDerivWithinAt y (-lam * y a) (Set.Ici a) a :=
    hh_deriv.congr (fun x hx ↦ h_eq x hx) (h_eq a Set.self_mem_Ici)
  exact hy_deriv.derivWithin (uniqueDiffOn_Ici a a Set.self_mem_Ici)

/-- Left exterior half-line $L^2$ radiation theorem: if $\mathrm{Re}(\lambda) > 0$, $y$ is
continuous on $(-\infty, b]$, $C^2$ on $(-\infty, b)$, solves $y'' = \lambda^2 y$ on
$(-\infty, b)$, and belongs to $L^2((-\infty, b))$, then $y(x) = \exp(\lambda(x - b)) y(b)$ on
$(-\infty, b]$ and $\partial_x^- y(b) = \lambda y(b)$. -/
theorem eq_cexp_pos_mul_sub_of_memLp_Iio {lam : ℂ} {y : ℝ → ℂ} {b : ℝ}
    (hlam : 0 < lam.re) (hy_cont : ContinuousOn y (Set.Iic b))
    (hy_c2 : ContDiffOn ℝ 2 y (Set.Iio b))
    (hode : ∀ x ∈ Set.Iio b, deriv (deriv y) x = lam ^ 2 * y x)
    (hy_mem : MeasureTheory.MemLp y 2 (MeasureTheory.volume.restrict (Set.Iio b))) :
    (∀ x ∈ Set.Iic b, y x = Complex.exp (lam * ((x - b : ℝ) : ℂ)) * y b) ∧
      derivWithin y (Set.Iic b) b = lam * y b := by
  have hlam_ne : lam ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hlam
    exact lt_irrefl 0 hlam
  obtain ⟨c₁, c₂, h_iio⟩ := ODE.exists_cexp_add_of_deriv_deriv_eq_sq_Iio hlam_ne hy_c2 hode
  have hae : y =ᵐ[MeasureTheory.volume.restrict (Set.Iio b)]
      fun x : ℝ ↦ c₁ * Complex.exp (lam * (x : ℂ)) + c₂ * Complex.exp (-lam * (x : ℂ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    exact h_iio x hx
  have hc₂ : c₂ = 0 := (memLp_Iio_cexp_add_iff hlam b).mp (MemLp.ae_eq hae hy_mem)
  have h_iio' : Set.EqOn y (fun x : ℝ ↦ c₁ * Complex.exp (lam * (x : ℂ))) (Set.Iio b) := by
    intro x hx
    rw [h_iio x hx, hc₂, zero_mul, add_zero]
  have hg_cont : Continuous (fun x : ℝ ↦ c₁ * Complex.exp (lam * (x : ℂ))) :=
    continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have h_iic : Set.EqOn y (fun x : ℝ ↦ c₁ * Complex.exp (lam * (x : ℂ))) (Set.Iic b) :=
    eqOn_Iic_of_eqOn_Iio hy_cont hg_cont h_iio'
  have hyb : y b = c₁ * Complex.exp (lam * (b : ℂ)) := h_iic Set.self_mem_Iic
  have h_eq : ∀ x ∈ Set.Iic b, y x = Complex.exp (lam * ((x - b : ℝ) : ℂ)) * y b := by
    intro x hx
    rw [h_iic hx, hyb]
    calc
      c₁ * Complex.exp (lam * (x : ℂ))
          = c₁ * (Complex.exp (lam * ((x - b : ℝ) : ℂ)) * Complex.exp (lam * (b : ℂ))) := by
            rw [← Complex.exp_add]
            congr 2
            push_cast
            ring
      _ = Complex.exp (lam * ((x - b : ℝ) : ℂ)) * (c₁ * Complex.exp (lam * (b : ℂ))) := by ring
  refine ⟨h_eq, ?_⟩
  let h : ℝ → ℂ := fun x ↦ Complex.exp (lam * ((x - b : ℝ) : ℂ)) * y b
  have hh_deriv : HasDerivWithinAt h (lam * y b) (Set.Iic b) b := by
    have hd := hasDerivAt_cexp_const_mul_sub lam b (y b) b
    have hexp0 : (lam * Complex.exp (lam * ((b - b : ℝ) : ℂ))) * y b = lam * y b := by
      simp
    rw [hexp0] at hd
    exact hd.hasDerivWithinAt
  have hy_deriv : HasDerivWithinAt y (lam * y b) (Set.Iic b) b :=
    hh_deriv.congr (fun x hx ↦ h_eq x hx) (h_eq b Set.self_mem_Iic)
  exact hy_deriv.derivWithin (uniqueDiffOn_Iic b b Set.self_mem_Iic)

/-- Concrete benchmark witness at $(s, V, a) = (1, 0, 0)$: for
$\lambda = {}$`PDE.schrodingerDispersionRoot 1 0`, $\lambda^2 = -i$, $\mathrm{Re}(\lambda) > 0$,
and $y(x) = \exp(-\lambda x)$ is a unit-boundary-value $L^2((0, \infty))$ radiation solution
satisfying $\partial_x^+ y(0) = -\lambda$. -/
theorem exists_halfLine_radiation_witness_one_zero :
    let lam : ℂ := schrodingerDispersionRoot (1 : ℂ) 0
    let y : ℝ → ℂ := fun x ↦ Complex.exp (-lam * (x : ℂ))
    0 < lam.re ∧ lam ^ 2 = -Complex.I ∧
      ContinuousOn y (Set.Ici (0 : ℝ)) ∧ ContDiffOn ℝ 2 y (Set.Ioi (0 : ℝ)) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), deriv (deriv y) x = lam ^ 2 * y x) ∧
      MeasureTheory.MemLp y 2 (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) ∧
      y 0 = 1 ∧ derivWithin y (Set.Ici (0 : ℝ)) 0 = -lam := by
  dsimp only
  set lam : ℂ := schrodingerDispersionRoot (1 : ℂ) 0
  let y : ℝ → ℂ := fun x ↦ Complex.exp (-lam * (x : ℂ))
  have hs1 : 0 < (1 : ℂ).re := by norm_num
  have hre : 0 < lam.re := re_schrodingerDispersionRoot_pos hs1 0
  have hsq : lam ^ 2 = -Complex.I := by
    simp [lam]
  have hy_cd : ContDiff ℝ 2 y :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hy_cont : ContinuousOn y (Set.Ici (0 : ℝ)) :=
    hy_cd.continuous.continuousOn
  have hy_c2 : ContDiffOn ℝ 2 y (Set.Ioi (0 : ℝ)) := hy_cd.contDiffOn
  have hode : ∀ x ∈ Set.Ioi (0 : ℝ), deriv (deriv y) x = lam ^ 2 * y x := fun x _ ↦ by
    have hd1 : deriv y = fun t : ℝ ↦ -lam * y t := by
      ext t
      simpa [y] using (ODE.hasDerivAt_cexp_const_mul (-lam) t).deriv
    rw [hd1, deriv_const_mul _ ((ODE.hasDerivAt_cexp_const_mul (-lam) x).differentiableAt),
      (ODE.hasDerivAt_cexp_const_mul (-lam) x).deriv]
    ring
  have hy_mem : MeasureTheory.MemLp y 2 (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) :=
    memLp_cexp_neg_mul_Ioi hre 0
  have hy0 : y 0 = 1 := by simp [y]
  obtain ⟨_, hdw⟩ := eq_cexp_neg_mul_sub_of_memLp_Ioi hre hy_cont hy_c2 hode hy_mem
  rw [hy0, mul_one] at hdw
  exact ⟨hre, hsq, hy_cont, hy_c2, hode, hy_mem, hy0, hdw⟩

/-- Sharpness witness for `PDE.memLp_Ioi_cexp_add_iff`: for $\lambda = 1$
($\mathrm{Re}(\lambda) = 1 > 0$) and $(c_1, c_2) = (1, 0)$, the growing mode $\exp(x)$ solves
$y'' = 1^2 y$ on $(0, \infty)$ with $y(0) = 1$, yet does not belong to $L^2((0, \infty))$. -/
theorem not_memLp_Ioi_growing_mode_witness :
    let lam : ℂ := 1
    let y : ℝ → ℂ := fun x ↦ (1 : ℂ) * Complex.exp (lam * (x : ℂ)) +
      (0 : ℂ) * Complex.exp (-lam * (x : ℂ))
    0 < lam.re ∧ (∀ x ∈ Set.Ioi (0 : ℝ), deriv (deriv y) x = lam ^ 2 * y x) ∧
      y 0 = 1 ∧
      ¬ MeasureTheory.MemLp y 2 (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
  dsimp only
  have hre : 0 < (1 : ℂ).re := by norm_num
  have hy_eq : (fun x : ℝ ↦ (1 : ℂ) * Complex.exp ((1 : ℂ) * (x : ℂ)) +
      (0 : ℂ) * Complex.exp (-(1 : ℂ) * (x : ℂ))) = fun x : ℝ ↦ Complex.exp (x : ℂ) := by
    ext x
    simp
  refine ⟨hre, fun x _ ↦ ?_, ?_, ?_⟩
  · have hd1 : deriv (fun t : ℝ ↦ Complex.exp (t : ℂ)) = fun t : ℝ ↦ Complex.exp (t : ℂ) := by
      ext t
      simpa using (ODE.hasDerivAt_cexp_const_mul 1 t).deriv
    rw [hy_eq, hd1]
    simpa using (ODE.hasDerivAt_cexp_const_mul 1 x).deriv
  · simp
  · exact (memLp_Ioi_cexp_add_iff hre 0).not.mpr one_ne_zero

end PDE
