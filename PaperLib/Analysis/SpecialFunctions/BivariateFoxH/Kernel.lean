module

public import PaperLib.Analysis.MellinTransform.Multivariate

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Bivariate Fox's $H$-Function: Parameter Bundles, Kernel, and Contours

Defines the parameter specification, Mellin--Barnes Gamma kernel, vertical contour integral, and
canonical bivariate Fox $H$-function
$$H_{p_1, q_1 : p_2, q_2 ; p_3, q_3}^{m_1, n_1 : m_2, n_2 ; m_3, n_3}
  \!\left[\begin{matrix} z_1 \\ z_2 \end{matrix} \,\middle|\,
  \begin{matrix} (a_j; \alpha_j, A_j)_{1, p_1} : (c_j, \gamma_j)_{1, p_2} ;
    (e_j, E_j)_{1, p_3} \\
  (b_j; \beta_j, B_j)_{1, q_1} : (d_j, \delta_j)_{1, q_2} ;
    (f_j, F_j)_{1, q_3} \end{matrix}\right]$$
built directly on `MeasureTheory.holomorphicMvMellinInv`:

1. **Parameter bundles and Mellin--Barnes Gamma kernel**:
   `FoxHParam`, `BivariateFoxHParam`, `BivariateFoxHParams`, together with the coupled factor
   `foxHShared`, univariate factors `foxHFirst` and `foxHSecond`, and full kernel
   `bivariateFoxHKernel`, equipped with `_def` and `_apply` unfolding lemmas.
2. **Linear-form decomposition and pole-separating abscissae**:
   `bivFormEval`, `bivFormEvalRe`, `bivFormEvalIm`, `foxHNumForms`, `foxHDenForms`,
   `bivariateFoxHKernel_eq_list_prod`, `IsSeparatingAbscissa`, `isSeparatingAbscissa_iff_numForms`,
   `convex_isSeparatingAbscissa`, and `isOpen_isSeparatingAbscissa`.
3. **Vertical contours, exponential decay contours, and kernel regularity**:
   `bivariateFoxHVertical`, `IsSeparatingDecayContour`, `bivariateFoxH`,
   `bivariateFoxHVertical_eq_integral`, `bivariateFoxHVertical_eq_integral_exp`,
   `differentiableOn_bivariateFoxHKernel`, and `continuousOn_bivariateFoxHKernel`.

## Main declarations

- `SpecialFunctions.FoxHParam`, `SpecialFunctions.BivariateFoxHParam`,
  `SpecialFunctions.BivariateFoxHParams`
- `SpecialFunctions.foxHShared`, `SpecialFunctions.foxHFirst`, `SpecialFunctions.foxHSecond`,
  `SpecialFunctions.bivariateFoxHKernel`
- `SpecialFunctions.bivFormEval`, `SpecialFunctions.bivFormEvalRe`,
  `SpecialFunctions.bivFormEvalIm`, `SpecialFunctions.foxHNumForms`,
  `SpecialFunctions.foxHDenForms`, `SpecialFunctions.bivariateFoxHKernel_eq_list_prod`
- `SpecialFunctions.IsSeparatingAbscissa`, `SpecialFunctions.isSeparatingAbscissa_iff_numForms`,
  `SpecialFunctions.convex_isSeparatingAbscissa`, `SpecialFunctions.isOpen_isSeparatingAbscissa`
- `SpecialFunctions.bivariateFoxHVertical`, `SpecialFunctions.IsSeparatingDecayContour`,
  `SpecialFunctions.bivariateFoxH`, `SpecialFunctions.bivariateFoxHVertical_eq_integral`,
  `SpecialFunctions.bivariateFoxHVertical_eq_integral_exp`,
  `SpecialFunctions.differentiableOn_bivariateFoxHKernel`,
  `SpecialFunctions.continuousOn_bivariateFoxHKernel`
-/

public section

namespace SpecialFunctions

open Filter Set Real Complex Metric MeasureTheory
open scoped Topology BigOperators

/-! ### 1. Parameter Bundles and Mellin--Barnes Gamma Kernel -/

section KernelDefs

/-- Univariate Fox $H$-function parameter pair `(val, coeff)` representing `(a, α)` or `(b, β)`
with `val : ℂ` and `coeff : ℝ`. -/
@[ext]
structure FoxHParam where
  /-- Complex parameter offset `a_j` or `b_j`. -/
  val : ℂ
  /-- Real scaling coefficient `α_j` or `β_j`. -/
  coeff : ℝ

/-- Bivariate coupled Fox $H$-function parameter triple `(val, coeff₁, coeff₂)` representing
`(a_j; α_j, A_j)` or `(b_j; β_j, B_j)` with `val : ℂ` and `coeff₁, coeff₂ : ℝ`. -/
@[ext]
structure BivariateFoxHParam where
  /-- Complex parameter offset `a_j` or `b_j`. -/
  val : ℂ
  /-- First-variable real scaling coefficient `α_j` or `β_j`. -/
  coeff₁ : ℝ
  /-- Second-variable real scaling coefficient `A_j` or `B_j`. -/
  coeff₂ : ℝ

/-- Full parameter specification for the bivariate Fox $H$-function
`H_{p₁, q₁ : p₂, q₂ ; p₃, q₃}^{m₁, n₁ : m₂, n₂ ; m₃, n₃}`. -/
@[ext]
structure BivariateFoxHParams where
  /-- Number of shared lower Gamma numerator factors. -/
  m₁ : ℕ
  /-- Number of shared upper Gamma numerator factors. -/
  n₁ : ℕ
  /-- Total number of shared upper parameters. -/
  p₁ : ℕ
  /-- Total number of shared lower parameters. -/
  q₁ : ℕ
  /-- Number of first-variable lower Gamma numerator factors. -/
  m₂ : ℕ
  /-- Number of first-variable upper Gamma numerator factors. -/
  n₂ : ℕ
  /-- Total number of first-variable upper parameters. -/
  p₂ : ℕ
  /-- Total number of first-variable lower parameters. -/
  q₂ : ℕ
  /-- Number of second-variable lower Gamma numerator factors. -/
  m₃ : ℕ
  /-- Number of second-variable upper Gamma numerator factors. -/
  n₃ : ℕ
  /-- Total number of second-variable upper parameters. -/
  p₃ : ℕ
  /-- Total number of second-variable lower parameters. -/
  q₃ : ℕ
  /-- Index bound `m₁ ≤ q₁`. -/
  hm₁ : m₁ ≤ q₁
  /-- Index bound `n₁ ≤ p₁`. -/
  hn₁ : n₁ ≤ p₁
  /-- Index bound `m₂ ≤ q₂`. -/
  hm₂ : m₂ ≤ q₂
  /-- Index bound `n₂ ≤ p₂`. -/
  hn₂ : n₂ ≤ p₂
  /-- Index bound `m₃ ≤ q₃`. -/
  hm₃ : m₃ ≤ q₃
  /-- Index bound `n₃ ≤ p₃`. -/
  hn₃ : n₃ ≤ p₃
  /-- Shared upper parameters `(a_j; α_j, A_j)` for `j < p₁`. -/
  upperShared : Fin p₁ → BivariateFoxHParam
  /-- Shared lower parameters `(b_j; β_j, B_j)` for `j < q₁`. -/
  lowerShared : Fin q₁ → BivariateFoxHParam
  /-- First-variable upper parameters `(c_j, γ_j)` for `j < p₂`. -/
  upperFirst : Fin p₂ → FoxHParam
  /-- First-variable lower parameters `(d_j, δ_j)` for `j < q₂`. -/
  lowerFirst : Fin q₂ → FoxHParam
  /-- Second-variable upper parameters `(e_j, E_j)` for `j < p₃`. -/
  upperSecond : Fin p₃ → FoxHParam
  /-- Second-variable lower parameters `(f_j, F_j)` for `j < q₃`. -/
  lowerSecond : Fin q₃ → FoxHParam

/-- Coupled shared Gamma quotient factor in the bivariate Fox $H$-function kernel. -/
noncomputable def foxHShared (P : BivariateFoxHParams) (s₁ s₂ : ℂ) : ℂ :=
  ((∏ j : Fin P.m₁,
      let p := P.lowerShared (Fin.castLE P.hm₁ j)
      Complex.Gamma (p.val - (p.coeff₁ : ℂ) * s₁ - (p.coeff₂ : ℂ) * s₂)) *
    (∏ j : Fin P.n₁,
      let p := P.upperShared (Fin.castLE P.hn₁ j)
      Complex.Gamma (1 - p.val + (p.coeff₁ : ℂ) * s₁ + (p.coeff₂ : ℂ) * s₂))) /
  ((∏ j : Fin (P.p₁ - P.n₁),
      let p := P.upperShared ⟨P.n₁ + j, by omega⟩
      Complex.Gamma (p.val - (p.coeff₁ : ℂ) * s₁ - (p.coeff₂ : ℂ) * s₂)) *
    (∏ j : Fin (P.q₁ - P.m₁),
      let p := P.lowerShared ⟨P.m₁ + j, by omega⟩
      Complex.Gamma (1 - p.val + (p.coeff₁ : ℂ) * s₁ + (p.coeff₂ : ℂ) * s₂)))

/-- Function-level unfolding equation for `foxHShared`. -/
theorem foxHShared_def (P : BivariateFoxHParams) :
    foxHShared P = fun s₁ s₂ ↦
      ((∏ j : Fin P.m₁,
          let p := P.lowerShared (Fin.castLE P.hm₁ j)
          Complex.Gamma (p.val - (p.coeff₁ : ℂ) * s₁ - (p.coeff₂ : ℂ) * s₂)) *
        (∏ j : Fin P.n₁,
          let p := P.upperShared (Fin.castLE P.hn₁ j)
          Complex.Gamma (1 - p.val + (p.coeff₁ : ℂ) * s₁ + (p.coeff₂ : ℂ) * s₂))) /
      ((∏ j : Fin (P.p₁ - P.n₁),
          let p := P.upperShared ⟨P.n₁ + j, by omega⟩
          Complex.Gamma (p.val - (p.coeff₁ : ℂ) * s₁ - (p.coeff₂ : ℂ) * s₂)) *
        (∏ j : Fin (P.q₁ - P.m₁),
          let p := P.lowerShared ⟨P.m₁ + j, by omega⟩
          Complex.Gamma (1 - p.val + (p.coeff₁ : ℂ) * s₁ + (p.coeff₂ : ℂ) * s₂))) := by
  rfl

/-- Pointwise evaluation of `foxHShared`. -/
@[grind =]
theorem foxHShared_apply (P : BivariateFoxHParams) (s₁ s₂ : ℂ) :
    foxHShared P s₁ s₂ =
      ((∏ j : Fin P.m₁,
          let p := P.lowerShared (Fin.castLE P.hm₁ j)
          Complex.Gamma (p.val - (p.coeff₁ : ℂ) * s₁ - (p.coeff₂ : ℂ) * s₂)) *
        (∏ j : Fin P.n₁,
          let p := P.upperShared (Fin.castLE P.hn₁ j)
          Complex.Gamma (1 - p.val + (p.coeff₁ : ℂ) * s₁ + (p.coeff₂ : ℂ) * s₂))) /
      ((∏ j : Fin (P.p₁ - P.n₁),
          let p := P.upperShared ⟨P.n₁ + j, by omega⟩
          Complex.Gamma (p.val - (p.coeff₁ : ℂ) * s₁ - (p.coeff₂ : ℂ) * s₂)) *
        (∏ j : Fin (P.q₁ - P.m₁),
          let p := P.lowerShared ⟨P.m₁ + j, by omega⟩
          Complex.Gamma (1 - p.val + (p.coeff₁ : ℂ) * s₁ + (p.coeff₂ : ℂ) * s₂))) := by
  rfl

/-- First-variable univariate Gamma quotient factor in the bivariate Fox $H$-function kernel. -/
noncomputable def foxHFirst (P : BivariateFoxHParams) (s₁ : ℂ) : ℂ :=
  ((∏ j : Fin P.m₂,
      let p := P.lowerFirst (Fin.castLE P.hm₂ j)
      Complex.Gamma (p.val - (p.coeff : ℂ) * s₁)) *
    (∏ j : Fin P.n₂,
      let p := P.upperFirst (Fin.castLE P.hn₂ j)
      Complex.Gamma (1 - p.val + (p.coeff : ℂ) * s₁))) /
  ((∏ j : Fin (P.p₂ - P.n₂),
      let p := P.upperFirst ⟨P.n₂ + j, by omega⟩
      Complex.Gamma (p.val - (p.coeff : ℂ) * s₁)) *
    (∏ j : Fin (P.q₂ - P.m₂),
      let p := P.lowerFirst ⟨P.m₂ + j, by omega⟩
      Complex.Gamma (1 - p.val + (p.coeff : ℂ) * s₁)))

/-- Function-level unfolding equation for `foxHFirst`. -/
theorem foxHFirst_def (P : BivariateFoxHParams) :
    foxHFirst P = fun s₁ ↦
      ((∏ j : Fin P.m₂,
          let p := P.lowerFirst (Fin.castLE P.hm₂ j)
          Complex.Gamma (p.val - (p.coeff : ℂ) * s₁)) *
        (∏ j : Fin P.n₂,
          let p := P.upperFirst (Fin.castLE P.hn₂ j)
          Complex.Gamma (1 - p.val + (p.coeff : ℂ) * s₁))) /
      ((∏ j : Fin (P.p₂ - P.n₂),
          let p := P.upperFirst ⟨P.n₂ + j, by omega⟩
          Complex.Gamma (p.val - (p.coeff : ℂ) * s₁)) *
        (∏ j : Fin (P.q₂ - P.m₂),
          let p := P.lowerFirst ⟨P.m₂ + j, by omega⟩
          Complex.Gamma (1 - p.val + (p.coeff : ℂ) * s₁))) := by
  rfl

/-- Pointwise evaluation of `foxHFirst`. -/
@[grind =]
theorem foxHFirst_apply (P : BivariateFoxHParams) (s₁ : ℂ) :
    foxHFirst P s₁ =
      ((∏ j : Fin P.m₂,
          let p := P.lowerFirst (Fin.castLE P.hm₂ j)
          Complex.Gamma (p.val - (p.coeff : ℂ) * s₁)) *
        (∏ j : Fin P.n₂,
          let p := P.upperFirst (Fin.castLE P.hn₂ j)
          Complex.Gamma (1 - p.val + (p.coeff : ℂ) * s₁))) /
      ((∏ j : Fin (P.p₂ - P.n₂),
          let p := P.upperFirst ⟨P.n₂ + j, by omega⟩
          Complex.Gamma (p.val - (p.coeff : ℂ) * s₁)) *
        (∏ j : Fin (P.q₂ - P.m₂),
          let p := P.lowerFirst ⟨P.m₂ + j, by omega⟩
          Complex.Gamma (1 - p.val + (p.coeff : ℂ) * s₁))) := by
  rfl

/-- Second-variable univariate Gamma quotient factor in the bivariate Fox $H$-function kernel. -/
noncomputable def foxHSecond (P : BivariateFoxHParams) (s₂ : ℂ) : ℂ :=
  ((∏ j : Fin P.m₃,
      let p := P.lowerSecond (Fin.castLE P.hm₃ j)
      Complex.Gamma (p.val - (p.coeff : ℂ) * s₂)) *
    (∏ j : Fin P.n₃,
      let p := P.upperSecond (Fin.castLE P.hn₃ j)
      Complex.Gamma (1 - p.val + (p.coeff : ℂ) * s₂))) /
  ((∏ j : Fin (P.p₃ - P.n₃),
      let p := P.upperSecond ⟨P.n₃ + j, by omega⟩
      Complex.Gamma (p.val - (p.coeff : ℂ) * s₂)) *
    (∏ j : Fin (P.q₃ - P.m₃),
      let p := P.lowerSecond ⟨P.m₃ + j, by omega⟩
      Complex.Gamma (1 - p.val + (p.coeff : ℂ) * s₂)))

/-- Function-level unfolding equation for `foxHSecond`. -/
theorem foxHSecond_def (P : BivariateFoxHParams) :
    foxHSecond P = fun s₂ ↦
      ((∏ j : Fin P.m₃,
          let p := P.lowerSecond (Fin.castLE P.hm₃ j)
          Complex.Gamma (p.val - (p.coeff : ℂ) * s₂)) *
        (∏ j : Fin P.n₃,
          let p := P.upperSecond (Fin.castLE P.hn₃ j)
          Complex.Gamma (1 - p.val + (p.coeff : ℂ) * s₂))) /
      ((∏ j : Fin (P.p₃ - P.n₃),
          let p := P.upperSecond ⟨P.n₃ + j, by omega⟩
          Complex.Gamma (p.val - (p.coeff : ℂ) * s₂)) *
        (∏ j : Fin (P.q₃ - P.m₃),
          let p := P.lowerSecond ⟨P.m₃ + j, by omega⟩
          Complex.Gamma (1 - p.val + (p.coeff : ℂ) * s₂))) := by
  rfl

/-- Pointwise evaluation of `foxHSecond`. -/
@[grind =]
theorem foxHSecond_apply (P : BivariateFoxHParams) (s₂ : ℂ) :
    foxHSecond P s₂ =
      ((∏ j : Fin P.m₃,
          let p := P.lowerSecond (Fin.castLE P.hm₃ j)
          Complex.Gamma (p.val - (p.coeff : ℂ) * s₂)) *
        (∏ j : Fin P.n₃,
          let p := P.upperSecond (Fin.castLE P.hn₃ j)
          Complex.Gamma (1 - p.val + (p.coeff : ℂ) * s₂))) /
      ((∏ j : Fin (P.p₃ - P.n₃),
          let p := P.upperSecond ⟨P.n₃ + j, by omega⟩
          Complex.Gamma (p.val - (p.coeff : ℂ) * s₂)) *
        (∏ j : Fin (P.q₃ - P.m₃),
          let p := P.lowerSecond ⟨P.m₃ + j, by omega⟩
          Complex.Gamma (1 - p.val + (p.coeff : ℂ) * s₂))) := by
  rfl

/-- Full Mellin--Barnes Gamma kernel `foxHShared P s₁ s₂ * foxHFirst P s₁ * foxHSecond P s₂` of
the bivariate Fox $H$-function. -/
noncomputable def bivariateFoxHKernel (P : BivariateFoxHParams) (s₁ s₂ : ℂ) : ℂ :=
  foxHShared P s₁ s₂ * foxHFirst P s₁ * foxHSecond P s₂

/-- Function-level unfolding equation for `bivariateFoxHKernel`. -/
theorem bivariateFoxHKernel_def (P : BivariateFoxHParams) :
    bivariateFoxHKernel P =
      fun s₁ s₂ ↦ foxHShared P s₁ s₂ * foxHFirst P s₁ * foxHSecond P s₂ := by
  rfl

/-- Pointwise evaluation of `bivariateFoxHKernel`. -/
@[grind =]
theorem bivariateFoxHKernel_apply (P : BivariateFoxHParams) (s₁ s₂ : ℂ) :
    bivariateFoxHKernel P s₁ s₂ = foxHShared P s₁ s₂ * foxHFirst P s₁ * foxHSecond P s₂ := by
  rfl

end KernelDefs

/-! ### 2. Linear-Form List Decomposition and Separating Contours -/

section ContourDefs

/-- Pole-separation predicate at vertical abscissa `σ : Fin 2 → ℝ`: every numerator Gamma factor
in `bivariateFoxHKernel P (σ 0 + I * τ₀) (σ 1 + I * τ₁)` has strictly positive real part,
separating the poles of `Γ(b_j - β_j s₁ - B_j s₂)`, `Γ(d_j - δ_j s₁)`, and `Γ(f_j - F_j s₂)` from
those of `Γ(1 - a_j + α_j s₁ + A_j s₂)`, `Γ(1 - c_j + γ_j s₁)`, and `Γ(1 - e_j + E_j s₂)`. -/
def IsSeparatingAbscissa (P : BivariateFoxHParams) (σ : Fin 2 → ℝ) : Prop :=
  (∀ j : Fin P.m₁,
    let p := P.lowerShared (Fin.castLE P.hm₁ j)
    0 < p.val.re - p.coeff₁ * σ 0 - p.coeff₂ * σ 1) ∧
  (∀ j : Fin P.n₁,
    let p := P.upperShared (Fin.castLE P.hn₁ j)
    0 < 1 - p.val.re + p.coeff₁ * σ 0 + p.coeff₂ * σ 1) ∧
  (∀ j : Fin P.m₂,
    let p := P.lowerFirst (Fin.castLE P.hm₂ j)
    0 < p.val.re - p.coeff * σ 0) ∧
  (∀ j : Fin P.n₂,
    let p := P.upperFirst (Fin.castLE P.hn₂ j)
    0 < 1 - p.val.re + p.coeff * σ 0) ∧
  (∀ j : Fin P.m₃,
    let p := P.lowerSecond (Fin.castLE P.hm₃ j)
    0 < p.val.re - p.coeff * σ 1) ∧
  (∀ j : Fin P.n₃,
    let p := P.upperSecond (Fin.castLE P.hn₃ j)
    0 < 1 - p.val.re + p.coeff * σ 1)

/-- Definitional unfolding of `IsSeparatingAbscissa`. -/
theorem isSeparatingAbscissa_def (P : BivariateFoxHParams) (σ : Fin 2 → ℝ) :
    IsSeparatingAbscissa P σ =
      ((∀ j : Fin P.m₁,
          let p := P.lowerShared (Fin.castLE P.hm₁ j)
          0 < p.val.re - p.coeff₁ * σ 0 - p.coeff₂ * σ 1) ∧
        (∀ j : Fin P.n₁,
          let p := P.upperShared (Fin.castLE P.hn₁ j)
          0 < 1 - p.val.re + p.coeff₁ * σ 0 + p.coeff₂ * σ 1) ∧
        (∀ j : Fin P.m₂,
          let p := P.lowerFirst (Fin.castLE P.hm₂ j)
          0 < p.val.re - p.coeff * σ 0) ∧
        (∀ j : Fin P.n₂,
          let p := P.upperFirst (Fin.castLE P.hn₂ j)
          0 < 1 - p.val.re + p.coeff * σ 0) ∧
        (∀ j : Fin P.m₃,
          let p := P.lowerSecond (Fin.castLE P.hm₃ j)
          0 < p.val.re - p.coeff * σ 1) ∧
        (∀ j : Fin P.n₃,
          let p := P.upperSecond (Fin.castLE P.hn₃ j)
          0 < 1 - p.val.re + p.coeff * σ 1)) := by
  rfl

/-- Vertical contour Mellin--Barnes integral for the bivariate Fox $H$-function along
`Re(s_i) = σ_i`, defined directly in terms of `MeasureTheory.holomorphicMvMellinInv`. -/
noncomputable def bivariateFoxHVertical (P : BivariateFoxHParams) (σ : Fin 2 → ℝ)
    (z : Fin 2 → ℂ) : ℂ :=
  MeasureTheory.holomorphicMvMellinInv (-σ) (fun u ↦ bivariateFoxHKernel P (-u 0) (-u 1)) z

/-- Function-level unfolding equation for `bivariateFoxHVertical`. -/
theorem bivariateFoxHVertical_def (P : BivariateFoxHParams) (σ : Fin 2 → ℝ) :
    bivariateFoxHVertical P σ =
      MeasureTheory.holomorphicMvMellinInv (-σ)
        (fun u ↦ bivariateFoxHKernel P (-u 0) (-u 1)) := by
  rfl

/-- Pointwise evaluation of `bivariateFoxHVertical`. -/
@[grind =]
theorem bivariateFoxHVertical_apply (P : BivariateFoxHParams) (σ : Fin 2 → ℝ)
    (z : Fin 2 → ℂ) :
    bivariateFoxHVertical P σ z =
      MeasureTheory.holomorphicMvMellinInv (-σ)
        (fun u ↦ bivariateFoxHKernel P (-u 0) (-u 1)) z := by
  rfl

/-- Separating exponential-decay contour predicate for `P : BivariateFoxHParams` at abscissa
`σ : Fin 2 → ℝ` and sector margins `θ : Fin 2 → ℝ`:
1. `σ` strictly separates all numerator Gamma poles (`IsSeparatingAbscissa P σ`);
2. `0 < θ i` for `i ∈ {0, 1}`;
3. `bivariateFoxHKernel P` decays uniformly exponentially across an open vertical strip
   `|a i - σ i| < δ` with rate `θ`:
   `‖bivariateFoxHKernel P (a 0 + I * τ 0) (a 1 + I * τ 1)‖ ≤ C * exp (-θ 0 * |τ 0| - θ 1 * |τ 1|)`.
-/
def IsSeparatingDecayContour (P : BivariateFoxHParams) (σ θ : Fin 2 → ℝ) : Prop :=
  IsSeparatingAbscissa P σ ∧
  (∀ i : Fin 2, 0 < θ i) ∧
  ∃ δ > 0, ∃ C : ℝ, ∀ a : Fin 2 → ℝ, (∀ i : Fin 2, |a i - σ i| < δ) →
    ∀ τ : Fin 2 → ℝ,
      ‖bivariateFoxHKernel P ((a 0 : ℂ) + Complex.I * (τ 0 : ℂ))
        ((a 1 : ℂ) + Complex.I * (τ 1 : ℂ))‖ ≤
        C * Real.exp (-θ 0 * |τ 0| - θ 1 * |τ 1|)

/-- Definitional unfolding of `IsSeparatingDecayContour`. -/
theorem isSeparatingDecayContour_def (P : BivariateFoxHParams) (σ θ : Fin 2 → ℝ) :
    IsSeparatingDecayContour P σ θ =
      (IsSeparatingAbscissa P σ ∧
        (∀ i : Fin 2, 0 < θ i) ∧
        ∃ δ > 0, ∃ C : ℝ, ∀ a : Fin 2 → ℝ, (∀ i : Fin 2, |a i - σ i| < δ) →
          ∀ τ : Fin 2 → ℝ,
            ‖bivariateFoxHKernel P ((a 0 : ℂ) + Complex.I * (τ 0 : ℂ))
              ((a 1 : ℂ) + Complex.I * (τ 1 : ℂ))‖ ≤
              C * Real.exp (-θ 0 * |τ 0| - θ 1 * |τ 1|)) := by
  rfl

/-- Canonical bivariate Fox $H$-function `H(z₁, z₂)`, defined via `Classical.epsilon` over
separating exponential-decay contours `σ` when at least one exists, and `0` otherwise. -/
noncomputable def bivariateFoxH (P : BivariateFoxHParams) (z : Fin 2 → ℂ) : ℂ :=
  let _ := Classical.propDecidable
  let σ := Classical.epsilon (fun σ ↦ ∃ θ, IsSeparatingDecayContour P σ θ)
  if ∃ θ, IsSeparatingDecayContour P σ θ then
    bivariateFoxHVertical P σ z
  else 0

/-- Pointwise unfolding equation for `bivariateFoxH`. -/
theorem bivariateFoxH_def (P : BivariateFoxHParams) (z : Fin 2 → ℂ) :
    bivariateFoxH P z =
      let _ := Classical.propDecidable
      let σ := Classical.epsilon (fun σ ↦ ∃ θ, IsSeparatingDecayContour P σ θ)
      if ∃ θ, IsSeparatingDecayContour P σ θ then
        bivariateFoxHVertical P σ z
      else 0 := by
  rfl

/-- Explicit vertical-line Mellin--Barnes integral representation of `bivariateFoxHVertical` for
nonzero coordinates `∀ i, z i ≠ 0`. -/
theorem bivariateFoxHVertical_eq_integral (P : BivariateFoxHParams) (σ : Fin 2 → ℝ)
    {z : Fin 2 → ℂ} (hz : ∀ i : Fin 2, z i ≠ 0) :
    bivariateFoxHVertical P σ z =
      (2 * Real.pi : ℂ)⁻¹ ^ 2 * ∫ τ : Fin 2 → ℝ,
        z 0 ^ ((σ 0 : ℂ) + Complex.I * (τ 0 : ℂ)) *
          z 1 ^ ((σ 1 : ℂ) + Complex.I * (τ 1 : ℂ)) *
          bivariateFoxHKernel P ((σ 0 : ℂ) + Complex.I * (τ 0 : ℂ))
            ((σ 1 : ℂ) + Complex.I * (τ 1 : ℂ)) := by
  rw [bivariateFoxHVertical_apply, MeasureTheory.holomorphicMvMellinInv_eq_cpow (-σ) _ hz,
    smul_eq_mul, inv_pow]
  congr 1
  rw [← integral_neg_eq_self (μ := (volume : Measure (Fin 2 → ℝ)))]
  refine integral_congr_ae (.of_forall fun τ ↦ ?_)
  dsimp only
  rw [Fin.prod_univ_two]
  have h0 : -(((-σ : Fin 2 → ℝ) 0 : ℂ) + ((-τ : Fin 2 → ℝ) 0 : ℂ) * Complex.I) =
      (σ 0 : ℂ) + Complex.I * (τ 0 : ℂ) := by simp; ring
  have h1 : -(((-σ : Fin 2 → ℝ) 1 : ℂ) + ((-τ : Fin 2 → ℝ) 1 : ℂ) * Complex.I) =
      (σ 1 : ℂ) + Complex.I * (τ 1 : ℂ) := by simp; ring
  rw [h0, h1, smul_eq_mul]

/-- Principal-branch logarithmic form of `bivariateFoxHVertical` without nonvanishing hypotheses on
`z`. -/
theorem bivariateFoxHVertical_eq_integral_exp (P : BivariateFoxHParams) (σ : Fin 2 → ℝ)
    (z : Fin 2 → ℂ) :
    bivariateFoxHVertical P σ z =
      (2 * Real.pi : ℂ)⁻¹ ^ 2 * ∫ τ : Fin 2 → ℝ,
        Complex.exp (((σ 0 : ℂ) + Complex.I * (τ 0 : ℂ)) * Complex.log (z 0)) *
          Complex.exp (((σ 1 : ℂ) + Complex.I * (τ 1 : ℂ)) * Complex.log (z 1)) *
          bivariateFoxHKernel P ((σ 0 : ℂ) + Complex.I * (τ 0 : ℂ))
            ((σ 1 : ℂ) + Complex.I * (τ 1 : ℂ)) := by
  rw [bivariateFoxHVertical_apply, MeasureTheory.holomorphicMvMellinInv_apply, smul_eq_mul, inv_pow]
  congr 1
  rw [← integral_neg_eq_self (μ := (volume : Measure (Fin 2 → ℝ)))]
  refine integral_congr_ae (.of_forall fun τ ↦ ?_)
  dsimp only
  rw [Fin.prod_univ_two]
  have h0 : -(((-σ : Fin 2 → ℝ) 0 : ℂ) + ((-τ : Fin 2 → ℝ) 0 : ℂ) * Complex.I) =
      (σ 0 : ℂ) + Complex.I * (τ 0 : ℂ) := by simp; ring
  have h1 : -(((-σ : Fin 2 → ℝ) 1 : ℂ) + ((-τ : Fin 2 → ℝ) 1 : ℂ) * Complex.I) =
      (σ 1 : ℂ) + Complex.I * (τ 1 : ℂ) := by simp; ring
  rw [h0, h1, smul_eq_mul]

/-- Complex affine linear form `L.val + L.coeff₁ * s₁ + L.coeff₂ * s₂` evaluated on `(s₁, s₂)`. -/
def bivFormEval (L : BivariateFoxHParam) (s₁ s₂ : ℂ) : ℂ :=
  L.val + (L.coeff₁ : ℂ) * s₁ + (L.coeff₂ : ℂ) * s₂

/-- Definitional unfolding of `bivFormEval`. -/
theorem bivFormEval_def (L : BivariateFoxHParam) :
    bivFormEval L = fun s₁ s₂ ↦ L.val + (L.coeff₁ : ℂ) * s₁ + (L.coeff₂ : ℂ) * s₂ := by
  rfl

/-- Pointwise evaluation of `bivFormEval`. -/
@[simp, grind =]
theorem bivFormEval_apply (L : BivariateFoxHParam) (s₁ s₂ : ℂ) :
    bivFormEval L s₁ s₂ = L.val + (L.coeff₁ : ℂ) * s₁ + (L.coeff₂ : ℂ) * s₂ := by
  rfl

/-- Real part affine form `L.val.re + L.coeff₁ * σ 0 + L.coeff₂ * σ 1` for vertical abscissae. -/
def bivFormEvalRe (L : BivariateFoxHParam) (σ : Fin 2 → ℝ) : ℝ :=
  L.val.re + L.coeff₁ * σ 0 + L.coeff₂ * σ 1

/-- Definitional unfolding of `bivFormEvalRe`. -/
theorem bivFormEvalRe_def (L : BivariateFoxHParam) :
    bivFormEvalRe L = fun σ ↦ L.val.re + L.coeff₁ * σ 0 + L.coeff₂ * σ 1 := by
  rfl

/-- Pointwise evaluation of `bivFormEvalRe`. -/
@[simp, grind =]
theorem bivFormEvalRe_apply (L : BivariateFoxHParam) (σ : Fin 2 → ℝ) :
    bivFormEvalRe L σ = L.val.re + L.coeff₁ * σ 0 + L.coeff₂ * σ 1 := by
  rfl

/-- Imaginary part affine form `L.val.im + L.coeff₁ * τ 0 + L.coeff₂ * τ 1` along vertical lines. -/
def bivFormEvalIm (L : BivariateFoxHParam) (τ : Fin 2 → ℝ) : ℝ :=
  L.val.im + L.coeff₁ * τ 0 + L.coeff₂ * τ 1

/-- Definitional unfolding of `bivFormEvalIm`. -/
theorem bivFormEvalIm_def (L : BivariateFoxHParam) :
    bivFormEvalIm L = fun τ ↦ L.val.im + L.coeff₁ * τ 0 + L.coeff₂ * τ 1 := by
  rfl

/-- Pointwise evaluation of `bivFormEvalIm`. -/
@[simp, grind =]
theorem bivFormEvalIm_apply (L : BivariateFoxHParam) (τ : Fin 2 → ℝ) :
    bivFormEvalIm L τ = L.val.im + L.coeff₁ * τ 0 + L.coeff₂ * τ 1 := by
  rfl

/-- Real part of `bivFormEval L (s 0) (s 1)`. -/
theorem bivFormEval_re (L : BivariateFoxHParam) (s : Fin 2 → ℂ) :
    (bivFormEval L (s 0) (s 1)).re = bivFormEvalRe L (fun i ↦ (s i).re) := by
  simp [bivFormEval_apply, bivFormEvalRe_apply]

/-- Splitting `bivFormEval` along `s_i = a_i + I * τ_i` into real and imaginary parts. -/
theorem bivFormEval_add_mul_I (L : BivariateFoxHParam) (a τ : Fin 2 → ℝ) :
    bivFormEval L ((a 0 : ℂ) + Complex.I * (τ 0 : ℂ)) ((a 1 : ℂ) + Complex.I * (τ 1 : ℂ)) =
      (bivFormEvalRe L a : ℂ) + Complex.I * (bivFormEvalIm L τ : ℂ) := by
  apply Complex.ext <;> simp [bivFormEval_apply, bivFormEvalRe_apply, bivFormEvalIm_apply]

/-- List of numerator Gamma affine forms appearing in `bivariateFoxHKernel P`. -/
def foxHNumForms (P : BivariateFoxHParams) : List BivariateFoxHParam :=
  (List.ofFn fun j : Fin P.m₁ ↦
    let p := P.lowerShared (Fin.castLE P.hm₁ j)
    ⟨p.val, -p.coeff₁, -p.coeff₂⟩) ++
  (List.ofFn fun j : Fin P.n₁ ↦
    let p := P.upperShared (Fin.castLE P.hn₁ j)
    ⟨1 - p.val, p.coeff₁, p.coeff₂⟩) ++
  (List.ofFn fun j : Fin P.m₂ ↦
    let p := P.lowerFirst (Fin.castLE P.hm₂ j)
    ⟨p.val, -p.coeff, 0⟩) ++
  (List.ofFn fun j : Fin P.n₂ ↦
    let p := P.upperFirst (Fin.castLE P.hn₂ j)
    ⟨1 - p.val, p.coeff, 0⟩) ++
  (List.ofFn fun j : Fin P.m₃ ↦
    let p := P.lowerSecond (Fin.castLE P.hm₃ j)
    ⟨p.val, 0, -p.coeff⟩) ++
  (List.ofFn fun j : Fin P.n₃ ↦
    let p := P.upperSecond (Fin.castLE P.hn₃ j)
    ⟨1 - p.val, 0, p.coeff⟩)

/-- Definitional unfolding of `foxHNumForms`. -/
theorem foxHNumForms_def (P : BivariateFoxHParams) :
    foxHNumForms P =
      (List.ofFn fun j : Fin P.m₁ ↦
        let p := P.lowerShared (Fin.castLE P.hm₁ j)
        ⟨p.val, -p.coeff₁, -p.coeff₂⟩) ++
      (List.ofFn fun j : Fin P.n₁ ↦
        let p := P.upperShared (Fin.castLE P.hn₁ j)
        ⟨1 - p.val, p.coeff₁, p.coeff₂⟩) ++
      (List.ofFn fun j : Fin P.m₂ ↦
        let p := P.lowerFirst (Fin.castLE P.hm₂ j)
        ⟨p.val, -p.coeff, 0⟩) ++
      (List.ofFn fun j : Fin P.n₂ ↦
        let p := P.upperFirst (Fin.castLE P.hn₂ j)
        ⟨1 - p.val, p.coeff, 0⟩) ++
      (List.ofFn fun j : Fin P.m₃ ↦
        let p := P.lowerSecond (Fin.castLE P.hm₃ j)
        ⟨p.val, 0, -p.coeff⟩) ++
      (List.ofFn fun j : Fin P.n₃ ↦
        let p := P.upperSecond (Fin.castLE P.hn₃ j)
        ⟨1 - p.val, 0, p.coeff⟩) := by
  rfl

/-- List of denominator Gamma affine forms appearing in `bivariateFoxHKernel P`. -/
def foxHDenForms (P : BivariateFoxHParams) : List BivariateFoxHParam :=
  (List.ofFn fun j : Fin (P.p₁ - P.n₁) ↦
    let p := P.upperShared ⟨P.n₁ + j, by omega⟩
    ⟨p.val, -p.coeff₁, -p.coeff₂⟩) ++
  (List.ofFn fun j : Fin (P.q₁ - P.m₁) ↦
    let p := P.lowerShared ⟨P.m₁ + j, by omega⟩
    ⟨1 - p.val, p.coeff₁, p.coeff₂⟩) ++
  (List.ofFn fun j : Fin (P.p₂ - P.n₂) ↦
    let p := P.upperFirst ⟨P.n₂ + j, by omega⟩
    ⟨p.val, -p.coeff, 0⟩) ++
  (List.ofFn fun j : Fin (P.q₂ - P.m₂) ↦
    let p := P.lowerFirst ⟨P.m₂ + j, by omega⟩
    ⟨1 - p.val, p.coeff, 0⟩) ++
  (List.ofFn fun j : Fin (P.p₃ - P.n₃) ↦
    let p := P.upperSecond ⟨P.n₃ + j, by omega⟩
    ⟨p.val, 0, -p.coeff⟩) ++
  (List.ofFn fun j : Fin (P.q₃ - P.m₃) ↦
    let p := P.lowerSecond ⟨P.m₃ + j, by omega⟩
    ⟨1 - p.val, 0, p.coeff⟩)

/-- Definitional unfolding of `foxHDenForms`. -/
theorem foxHDenForms_def (P : BivariateFoxHParams) :
    foxHDenForms P =
      (List.ofFn fun j : Fin (P.p₁ - P.n₁) ↦
        let p := P.upperShared ⟨P.n₁ + j, by omega⟩
        ⟨p.val, -p.coeff₁, -p.coeff₂⟩) ++
      (List.ofFn fun j : Fin (P.q₁ - P.m₁) ↦
        let p := P.lowerShared ⟨P.m₁ + j, by omega⟩
        ⟨1 - p.val, p.coeff₁, p.coeff₂⟩) ++
      (List.ofFn fun j : Fin (P.p₂ - P.n₂) ↦
        let p := P.upperFirst ⟨P.n₂ + j, by omega⟩
        ⟨p.val, -p.coeff, 0⟩) ++
      (List.ofFn fun j : Fin (P.q₂ - P.m₂) ↦
        let p := P.lowerFirst ⟨P.m₂ + j, by omega⟩
        ⟨1 - p.val, p.coeff, 0⟩) ++
      (List.ofFn fun j : Fin (P.p₃ - P.n₃) ↦
        let p := P.upperSecond ⟨P.n₃ + j, by omega⟩
        ⟨p.val, 0, -p.coeff⟩) ++
      (List.ofFn fun j : Fin (P.q₃ - P.m₃) ↦
        let p := P.lowerSecond ⟨P.m₃ + j, by omega⟩
        ⟨1 - p.val, 0, p.coeff⟩) := by
  rfl

/-- Factorization of `bivariateFoxHKernel P s₁ s₂` as a product over `foxHNumForms P` and
reciprocal product over `foxHDenForms P`. -/
theorem bivariateFoxHKernel_eq_list_prod (P : BivariateFoxHParams) (s₁ s₂ : ℂ) :
    bivariateFoxHKernel P s₁ s₂ =
      ((foxHNumForms P).map fun L ↦ Complex.Gamma (bivFormEval L s₁ s₂)).prod *
        ((foxHDenForms P).map fun L ↦ (Complex.Gamma (bivFormEval L s₁ s₂))⁻¹).prod := by
  simp only [bivariateFoxHKernel_apply, foxHShared_apply, foxHFirst_apply, foxHSecond_apply,
    foxHNumForms_def, foxHDenForms_def, List.map_append, List.prod_append, List.map_ofFn,
    List.prod_ofFn, bivFormEval_apply, div_eq_mul_inv, mul_inv, Function.comp_def,
    Complex.ofReal_zero, Complex.ofReal_neg, zero_mul, add_zero, zero_add, neg_mul,
    sub_eq_add_neg, add_assoc, Finset.prod_inv_distrib]
  ring

/-- Equivalence between `IsSeparatingAbscissa P σ` and strict positivity of `bivFormEvalRe L σ`
on every form `L ∈ foxHNumForms P`. -/
theorem isSeparatingAbscissa_iff_numForms (P : BivariateFoxHParams) (σ : Fin 2 → ℝ) :
    IsSeparatingAbscissa P σ ↔ ∀ L ∈ foxHNumForms P, 0 < bivFormEvalRe L σ := by
  simp only [isSeparatingAbscissa_def, foxHNumForms_def, List.mem_append, List.mem_ofFn,
    bivFormEvalRe_apply]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩ L hL
    rcases hL with (((((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · simpa [sub_eq_add_neg, neg_mul] using h1 j
    · simpa [Complex.sub_re, Complex.one_re, add_assoc] using h2 j
    · simpa [sub_eq_add_neg, neg_mul] using h3 j
    · simpa [Complex.sub_re, Complex.one_re, add_assoc] using h4 j
    · simpa [sub_eq_add_neg, neg_mul] using h5 j
    · simpa [Complex.sub_re, Complex.one_re, add_assoc] using h6 j
  · intro h
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · have h' := h _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨j, rfl⟩)))))
      simp only [neg_mul] at h'; linarith
    · have h' := h _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))))
      simp only [Complex.sub_re, Complex.one_re] at h'; linarith
    · have h' := h _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
      simp only [neg_mul, zero_mul, add_zero] at h'; linarith
    · have h' := h _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
      simp only [Complex.sub_re, Complex.one_re, zero_mul, add_zero] at h'; linarith
    · have h' := h _ (Or.inl (Or.inr ⟨j, rfl⟩))
      simp only [neg_mul, zero_mul, add_zero] at h'; linarith
    · have h' := h _ (Or.inr ⟨j, rfl⟩)
      simp only [Complex.sub_re, Complex.one_re, zero_mul, add_zero] at h'; linarith

/-- The set of pole-separating abscissae `σ : Fin 2 → ℝ` for `P` is convex. -/
theorem convex_isSeparatingAbscissa (P : BivariateFoxHParams) :
    Convex ℝ {σ : Fin 2 → ℝ | IsSeparatingAbscissa P σ} := by
  intro σ₁ h₁ σ₂ h₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isSeparatingAbscissa_iff_numForms] at h₁ h₂ ⊢
  intro L hL
  have h1 := h₁ L hL
  have h2 := h₂ L hL
  have hid : bivFormEvalRe L (a • σ₁ + b • σ₂) =
      a * bivFormEvalRe L σ₁ + b * bivFormEvalRe L σ₂ := by
    simp only [bivFormEvalRe_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc L.val.re + L.coeff₁ * (a * σ₁ 0 + b * σ₂ 0) + L.coeff₂ * (a * σ₁ 1 + b * σ₂ 1)
        = (a + b) * L.val.re + a * (L.coeff₁ * σ₁ 0 + L.coeff₂ * σ₁ 1) +
            b * (L.coeff₁ * σ₂ 0 + L.coeff₂ * σ₂ 1) := by rw [hab, one_mul]; ring
      _ = a * (L.val.re + L.coeff₁ * σ₁ 0 + L.coeff₂ * σ₁ 1) +
            b * (L.val.re + L.coeff₁ * σ₂ 0 + L.coeff₂ * σ₂ 1) := by ring
  rw [hid]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; rw [hab, zero_mul, zero_add, one_mul]; exact h2
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' h1) (mul_nonneg hb h2.le)

/-- The set of pole-separating abscissae `σ : Fin 2 → ℝ` for `P` is open in `Fin 2 → ℝ`. -/
theorem isOpen_isSeparatingAbscissa (P : BivariateFoxHParams) :
    IsOpen {σ : Fin 2 → ℝ | IsSeparatingAbscissa P σ} := by
  have heq : {σ : Fin 2 → ℝ | IsSeparatingAbscissa P σ} =
      ⋂ L ∈ foxHNumForms P, {σ : Fin 2 → ℝ | 0 < bivFormEvalRe L σ} := by
    ext σ
    simp only [Set.mem_ofPred_eq, isSeparatingAbscissa_iff_numForms, Set.mem_iInter]
  rw [heq]
  refine (List.finite_toSet (foxHNumForms P)).isOpen_biInter fun L _ ↦ ?_
  exact isOpen_lt continuous_const (by simp only [bivFormEvalRe_def]; fun_prop)

private lemma differentiableAt_bivFormEval (L : BivariateFoxHParam) (s : Fin 2 → ℂ) :
    DifferentiableAt ℂ (fun w : Fin 2 → ℂ ↦ bivFormEval L (w 0) (w 1)) s := by
  simp only [bivFormEval_def]
  fun_prop

private lemma differentiableOn_list_prod {α : Type*} (l : List α)
    (f : α → (Fin 2 → ℂ) → ℂ) (U : Set (Fin 2 → ℂ))
    (hf : ∀ x ∈ l, DifferentiableOn ℂ (f x) U) :
    DifferentiableOn ℂ (fun s ↦ (l.map fun x ↦ f x s).prod) U := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil]; exact differentiableOn_const (1 : ℂ)
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hf x (by simp)).mul (ih fun y hy ↦ hf y (by simp [hy]))

/-- Joint complex differentiability of `bivariateFoxHKernel P` on the pole-separating vertical
tube `{s : Fin 2 → ℂ | IsSeparatingAbscissa P (fun i ↦ (s i).re)}`. -/
theorem differentiableOn_bivariateFoxHKernel (P : BivariateFoxHParams) :
    DifferentiableOn ℂ (fun s : Fin 2 → ℂ ↦ bivariateFoxHKernel P (s 0) (s 1))
      {s : Fin 2 → ℂ | IsSeparatingAbscissa P (fun i ↦ (s i).re)} := by
  have heq : (fun s : Fin 2 → ℂ ↦ bivariateFoxHKernel P (s 0) (s 1)) =
      fun s ↦ ((foxHNumForms P).map fun L ↦ Complex.Gamma (bivFormEval L (s 0) (s 1))).prod *
        ((foxHDenForms P).map fun L ↦
          (Complex.Gamma (bivFormEval L (s 0) (s 1)))⁻¹).prod :=
    funext fun s ↦ bivariateFoxHKernel_eq_list_prod P (s 0) (s 1)
  rw [heq]
  refine DifferentiableOn.mul ?_ ?_
  · refine differentiableOn_list_prod (foxHNumForms P)
      (fun L s ↦ Complex.Gamma (bivFormEval L (s 0) (s 1))) _ fun L hL s hs ↦ ?_
    have hre : 0 < (bivFormEval L (s 0) (s 1)).re := by
      rw [bivFormEval_re]
      exact (isSeparatingAbscissa_iff_numForms P _).mp hs L hL
    have hg : DifferentiableAt ℂ Complex.Gamma (bivFormEval L (s 0) (s 1)) :=
      Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have := congrArg Complex.re hm
        simp only [Complex.neg_re, Complex.natCast_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (hg.comp s (differentiableAt_bivFormEval L s)).differentiableWithinAt
  · refine differentiableOn_list_prod (foxHDenForms P)
      (fun L s ↦ (Complex.Gamma (bivFormEval L (s 0) (s 1)))⁻¹) _ fun L _ s _ ↦ ?_
    exact (Complex.differentiable_one_div_Gamma.differentiableAt.comp s
      (differentiableAt_bivFormEval L s)).differentiableWithinAt

/-- Joint continuity of `bivariateFoxHKernel P` on the pole-separating vertical tube
`{s : Fin 2 → ℂ | IsSeparatingAbscissa P (fun i ↦ (s i).re)}`. -/
theorem continuousOn_bivariateFoxHKernel (P : BivariateFoxHParams) :
    ContinuousOn (fun s : Fin 2 → ℂ ↦ bivariateFoxHKernel P (s 0) (s 1))
      {s : Fin 2 → ℂ | IsSeparatingAbscissa P (fun i ↦ (s i).re)} :=
  (differentiableOn_bivariateFoxHKernel P).continuousOn

end ContourDefs

end SpecialFunctions

end
