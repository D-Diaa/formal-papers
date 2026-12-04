module

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.InformationTheory.Divergence.TsallisDivergence.DeformedLogExp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.AffineSpace.Slope

/-!
# Nonextensive Power-Law Derivative Operators

Defines the Nobre--Rego-Monteiro--Tsallis nonlinear power-law derivative operator
$\mathbb{D}^{(q)}_x f(x) = q^{-1} \frac{d}{dx}(f(x)^q)$, its complex-valued counterpart, and the
associated componentwise $q$-gradient on `EuclideanSpace ℝ (Fin d)`. Establishes the chain-rule
reduction $\mathbb{D}^{(q)}_x f(x) = f(x)^{q-1} f'(x)$, the eigenfunction relation
$\mathbb{D}^{(q)}_x e_q(x) = e_q(x)$ for the Tsallis $q$-exponential, and the classical Newton
derivative limits as $q \to 1$ for both $\mathbb{D}^{(q)}_x$ and Jackson's $q$-derivative.

## Main declarations

- `QCalculus.powerDeriv`: real nonlinear power-law derivative $\mathbb{D}^{(q)}_x f(x)$.
- `QCalculus.powerDeriv_eq_rpow_mul_deriv`: chain-rule identity
  $\mathbb{D}^{(q)}_x f(x) = f(x)^{q-1} f'(x)$ for positive differentiable $f$.
- `QCalculus.powerDeriv_tsallisExp`: eigenfunction equation $\mathbb{D}^{(q)}_x e_q(x) = e_q(x)$.
- `QCalculus.tendsto_powerDeriv_one`: convergence $\mathbb{D}^{(q)}_x f(x) \to f'(x)$ as $q \to 1$.
- `QCalculus.cpowerDeriv`: complex nonlinear power-law derivative on `Complex.slitPlane`.
- `QCalculus.cpowerDeriv_eq_cpow_mul_deriv`: complex chain-rule identity.
- `QCalculus.tendsto_cpowerDeriv_one`: convergence $\mathbb{D}^{(q)}_x f(x) \to f'(x)$ as $q \to 1$.
- `QCalculus.powerGradient`: componentwise $q$-gradient on `EuclideanSpace ℝ (Fin d)`.
- `QCalculus.powerGradient_one_eq_fderiv`: agreement with directional derivatives at $q = 1$.
- `QCalculus.tendsto_powerGradient_one`: convergence of the $q$-gradient components as $q \to 1$.
- `QCalculus.tendsto_qDeriv_one`: convergence of Jackson's $q$-derivative $D_q f(x) \to f'(x)$ as
  $q \to 1$.
-/

public section

namespace QCalculus

open Filter Topology

/-- The Nobre--Rego-Monteiro--Tsallis nonlinear power-law derivative operator
$\mathbb{D}^{(q)}_x f(x) = \frac{1}{q} \frac{d}{dx}(f(x)^q)$ for a real parameter $q$. -/
noncomputable def powerDeriv (q : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / q) * deriv (fun t ↦ (f t) ^ q) x

/-- Definitional unfolding of `QCalculus.powerDeriv`. -/
theorem powerDeriv_def (q : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    powerDeriv q f x = (1 / q) * deriv (fun t ↦ (f t) ^ q) x := by
  unfold powerDeriv
  rfl

/-- At $q = 0$, the power-law derivative vanishes identically (using `1 / 0 = 0`). -/
@[simp, grind =]
theorem powerDeriv_zero (f : ℝ → ℝ) (x : ℝ) : powerDeriv 0 f x = 0 := by
  simp [powerDeriv_def]

/-- At $q = 1$, the power-law derivative coincides with the classical derivative. -/
@[simp, grind =]
theorem powerDeriv_one (f : ℝ → ℝ) (x : ℝ) : powerDeriv 1 f x = deriv f x := by
  simp [powerDeriv_def]

/-- For $q \ne 0$ and a function $f : \mathbb{R} \to \mathbb{R}$ differentiable at $x$ with
$f(x) > 0$, the power-law derivative expands as $\mathbb{D}^{(q)}_x f(x) = f(x)^{q-1} f'(x)$. -/
theorem powerDeriv_eq_rpow_mul_deriv {q : ℝ} (hq : q ≠ 0) {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hfx : 0 < f x) :
    powerDeriv q f x = (f x) ^ (q - 1) * deriv f x := by
  have hrpow : HasDerivAt (fun t ↦ (f t) ^ q) (q * (f x) ^ (q - 1) * deriv f x) x := by
    simpa [Function.comp_def] using
      HasDerivAt.comp x (Real.hasDerivAt_rpow_const (Or.inl hfx.ne')) hf.hasDerivAt
  rw [powerDeriv_def, hrpow.deriv]
  field_simp [hq]

/-- As $q \to 1$, the nonlinear power-law derivative $\mathbb{D}^{(q)}_x f(x)$ converges to the
classical Newton derivative $f'(x)$ whenever $f$ is differentiable at $x$ with $f(x) > 0$. -/
theorem tendsto_powerDeriv_one {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) (hfx : 0 < f x) :
    Tendsto (fun q ↦ powerDeriv q f x) (𝓝 1) (𝓝 (deriv f x)) := by
  have hev : (fun q ↦ powerDeriv q f x) =ᶠ[𝓝 1] fun q ↦ (f x) ^ (q - 1) * deriv f x := by
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with q hq
    exact powerDeriv_eq_rpow_mul_deriv hq hf hfx
  rw [tendsto_congr' hev]
  have hcont : Continuous (fun q : ℝ ↦ (f x) ^ (q - 1) * deriv f x) :=
    (Continuous.rpow continuous_const (continuous_id.sub continuous_const)
      (fun _ ↦ Or.inl hfx.ne')).mul continuous_const
  simpa using hcont.continuousAt.tendsto (x := (1 : ℝ))

/-- The Tsallis $q$-exponential $e_q(x) = (1 + (q - 1) x)^{1/(q - 1)}$ is an eigenfunction of
$\mathbb{D}^{(q)}_x$ with eigenvalue $1$ on its open positivity domain $1 + (q - 1) x > 0$
whenever $q \ne 0$. -/
theorem powerDeriv_tsallisExp {q x : ℝ} (hq : q ≠ 0) (hx : 0 < 1 + (q - 1) * x) :
    powerDeriv q (PaperLib.InformationTheory.tsallisExp q) x =
      PaperLib.InformationTheory.tsallisExp q x := by
  by_cases hq1 : q = 1
  · subst hq1
    have hexp : PaperLib.InformationTheory.tsallisExp 1 = Real.exp := by
      ext t
      exact PaperLib.InformationTheory.tsallisExp_one t
    rw [powerDeriv_one, hexp, Real.deriv_exp]
  · have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
    have hopen : IsOpen {t : ℝ | 0 < 1 + (q - 1) * t} :=
      isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + (q - 1) * t) (q - 1) x := by
      simpa using ((hasDerivAt_id x).const_mul (q - 1)).const_add 1
    have hrpow : HasDerivAt (fun t : ℝ ↦ (1 + (q - 1) * t) ^ (1 / (q - 1)))
        ((1 / (q - 1)) * (1 + (q - 1) * x) ^ (1 / (q - 1) - 1) * (q - 1)) x := by
      simpa [Function.comp_def] using
        HasDerivAt.comp x (Real.hasDerivAt_rpow_const (Or.inl hx.ne')) hlin
    have hcongr : PaperLib.InformationTheory.tsallisExp q =ᶠ[𝓝 x]
        fun t : ℝ ↦ (1 + (q - 1) * t) ^ (1 / (q - 1)) := by
      filter_upwards [hopen.mem_nhds hx] with t ht
      rw [PaperLib.InformationTheory.tsallisExp_of_ne_one hq1, max_eq_right ht.le]
    have hderiv : HasDerivAt (PaperLib.InformationTheory.tsallisExp q)
        ((1 + (q - 1) * x) ^ (1 / (q - 1) - 1)) x := by
      refine (hrpow.congr_of_eventuallyEq hcongr).congr_deriv ?_
      field_simp [hq1']
    rw [powerDeriv_eq_rpow_mul_deriv hq hderiv.differentiableAt
      (PaperLib.InformationTheory.tsallisExp_pos_of_pos hx), hderiv.deriv,
      PaperLib.InformationTheory.tsallisExp_of_ne_one hq1, max_eq_right hx.le]
    rw [← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    congr 1
    field_simp [hq1']
    ring

/-- Complex-valued nonlinear power-law derivative operator
$\mathbb{D}^{(q)}_x f(x) = \frac{1}{q} \frac{d}{dx}(f(x)^q)$ using the principal complex power. -/
noncomputable def cpowerDeriv (q : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / (q : ℂ)) * deriv (fun t ↦ (f t) ^ (q : ℂ)) x

/-- Definitional unfolding of `QCalculus.cpowerDeriv`. -/
theorem cpowerDeriv_def (q : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    cpowerDeriv q f x = (1 / (q : ℂ)) * deriv (fun t ↦ (f t) ^ (q : ℂ)) x := by
  unfold cpowerDeriv
  rfl

/-- At $q = 0$, the complex power-law derivative vanishes identically (using `1 / 0 = 0`). -/
@[simp, grind =]
theorem cpowerDeriv_zero (f : ℝ → ℂ) (x : ℝ) : cpowerDeriv 0 f x = 0 := by
  simp [cpowerDeriv_def]

/-- At $q = 1$, the complex power-law derivative coincides with the classical derivative. -/
@[simp, grind =]
theorem cpowerDeriv_one (f : ℝ → ℂ) (x : ℝ) : cpowerDeriv 1 f x = deriv f x := by
  simp [cpowerDeriv_def]

/-- For $q \ne 0$ and a function $f : \mathbb{R} \to \mathbb{C}$ differentiable at $x$ with
$f(x) \in \mathrm{slitPlane}$, the complex power-law derivative satisfies
$\mathbb{D}^{(q)}_x f(x) = f(x)^{q-1} f'(x)$. -/
theorem cpowerDeriv_eq_cpow_mul_deriv {q : ℝ} (hq : q ≠ 0) {f : ℝ → ℂ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hfx : f x ∈ Complex.slitPlane) :
    cpowerDeriv q f x = (f x) ^ ((q : ℂ) - 1) * deriv f x := by
  have hcpow : HasDerivAt (fun t ↦ (f t) ^ (q : ℂ))
      ((q : ℂ) * (f x) ^ ((q : ℂ) - 1) * deriv f x) x := by
    simpa [Function.comp_def] using
      HasDerivAt.comp x (HasDerivAt.cpow_const (hasDerivAt_id (f x)) hfx) hf.hasDerivAt
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  rw [cpowerDeriv_def, hcpow.deriv]
  field_simp [hqC]

/-- As $q \to 1$, the complex nonlinear power-law derivative $\mathbb{D}^{(q)}_x f(x)$ converges
to $f'(x)$ whenever $f$ is differentiable at $x$ with $f(x) \in \mathrm{slitPlane}$. -/
theorem tendsto_cpowerDeriv_one {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hfx : f x ∈ Complex.slitPlane) :
    Tendsto (fun q ↦ cpowerDeriv q f x) (𝓝 1) (𝓝 (deriv f x)) := by
  have hev : (fun q ↦ cpowerDeriv q f x) =ᶠ[𝓝 1]
      fun q ↦ (f x) ^ ((q : ℂ) - 1) * deriv f x := by
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with q hq
    exact cpowerDeriv_eq_cpow_mul_deriv hq hf hfx
  rw [tendsto_congr' hev]
  have hcont : Continuous (fun q : ℝ ↦ (f x) ^ ((q : ℂ) - 1) * deriv f x) :=
    (Continuous.cpow continuous_const (Complex.continuous_ofReal.sub continuous_const)
      (fun _ ↦ hfx)).mul continuous_const
  simpa using hcont.continuousAt.tendsto (x := (1 : ℝ))

/-- The componentwise nonlinear $q$-gradient
$\vec{\nabla}^{(q)} f(x) = (\mathbb{D}^{(q)}_{x_1} f(x), \dots, \mathbb{D}^{(q)}_{x_d} f(x))$
on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def powerGradient (d : ℕ) (q : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  fun i ↦ powerDeriv q (fun t ↦ f (x + (t - x i) • EuclideanSpace.basisFun (Fin d) ℝ i)) (x i)

/-- Definitional unfolding of `QCalculus.powerGradient`. -/
theorem powerGradient_def (d : ℕ) (q : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    powerGradient d q f x i =
      powerDeriv q (fun t ↦ f (x + (t - x i) • EuclideanSpace.basisFun (Fin d) ℝ i)) (x i) := by
  unfold powerGradient
  rfl

private theorem hasDerivAt_coordLine {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (i : Fin d) :
    HasDerivAt
      (fun t ↦ f (x + (t - x i) • EuclideanSpace.basisFun (Fin d) ℝ i))
      (fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ i)) (x i) := by
  set e := EuclideanSpace.basisFun (Fin d) ℝ i
  set g : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + (t - x i) • e
  have hg0 : g (x i) = x := by simp [g]
  have hgd : HasDerivAt g e (x i) := by
    simpa [g] using (((hasDerivAt_id (x i)).sub_const (x i)).smul_const e).const_add x
  have hf' : DifferentiableAt ℝ f (g (x i)) := by rwa [hg0]
  have hcomp : HasDerivAt (f ∘ g) (fderiv ℝ f (g (x i)) e) (x i) :=
    hf'.hasFDerivAt.comp_hasDerivAt (x i) hgd
  rwa [hg0] at hcomp

/-- At $q = 1$, the nonlinear $q$-gradient coincides with the standard directional derivatives
along the canonical orthonormal basis of `EuclideanSpace ℝ (Fin d)`. -/
theorem powerGradient_one_eq_fderiv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (i : Fin d) :
    powerGradient d 1 f x i = fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  rw [powerGradient_def, powerDeriv_one]
  exact (hasDerivAt_coordLine hf i).deriv

/-- As $q \to 1$, each component of $\vec{\nabla}^{(q)} f(x)$ converges to the standard partial
derivative along the $i$-th canonical basis vector when $f$ is differentiable at $x$ with
$f(x) > 0$. -/
theorem tendsto_powerGradient_one {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hfx : 0 < f x) (i : Fin d) :
    Tendsto (fun q ↦ powerGradient d q f x i) (𝓝 1)
      (𝓝 (fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ i))) := by
  simp only [powerGradient_def]
  have hcomp := hasDerivAt_coordLine hf i
  have hlim := tendsto_powerDeriv_one hcomp.differentiableAt (by simpa using hfx)
  rwa [hcomp.deriv] at hlim

/-- Jackson's $q$-derivative $D_q f(x) = \frac{f(qx) - f(x)}{(q-1)x}$ converges to the classical
derivative $f'(x)$ as $q \to 1$ whenever $x \ne 0$ and $f$ is differentiable at $x$. -/
theorem tendsto_qDeriv_one {𝕜 : Type*} [NontriviallyNormedField 𝕜] {f : 𝕜 → 𝕜} {x : 𝕜}
    (hx : x ≠ 0) (hf : DifferentiableAt 𝕜 f x) :
    Tendsto (fun q ↦ qDeriv q f x) (𝓝[≠] 1) (𝓝 (deriv f x)) := by
  have hslope : Tendsto (fun z ↦ (f z - f x) / (z - x)) (𝓝[≠] x) (𝓝 (deriv f x)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt).congr fun z ↦ ?_
    rw [slope_def_field]
  have hmap : Tendsto (fun q : 𝕜 ↦ q * x) (𝓝[≠] 1) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun q : 𝕜 ↦ q * x) := continuous_id.mul continuous_const
      simpa using hc.continuousAt.tendsto (x := (1 : 𝕜)) |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      intro hqx
      exact hq (mul_right_cancel₀ hx (hqx.trans (one_mul x).symm))
  refine (hslope.comp hmap).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q _
  simp only [Function.comp_def]
  rw [qDeriv_of_ne_zero hx]
  have hnum : f (q * x) - f x = -(f x - f (q * x)) := by ring
  have hden : q * x - x = -((1 - q) * x) := by ring
  rw [hnum, hden, neg_div_neg_eq]

/-- Convenience restatement of `hasDerivAt_iff_tendsto_slope_zero`: the forward difference
quotient $D_h f(x) = \frac{f(x + h) - f(x)}{h}$ converges to $f'(x)$ as $h \to 0$ whenever $f$ is
differentiable at $x$. -/
theorem tendsto_forwardDiff_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] {f : 𝕜 → 𝕜} {x : 𝕜}
    (hf : DifferentiableAt 𝕜 f x) :
    Tendsto (fun h : 𝕜 ↦ (f (x + h) - f x) / h) (𝓝[≠] 0) (𝓝 (deriv f x)) := by
  have h0 := hasDerivAt_iff_tendsto_slope_zero.mp hf.hasDerivAt
  simpa [slope_def_field, smul_eq_mul, inv_mul_eq_div] using h0

end QCalculus
