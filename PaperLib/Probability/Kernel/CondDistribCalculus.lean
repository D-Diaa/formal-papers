module

public import PaperLib.Probability.Kernel.ParametricFDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Conditional-Distribution Parametric Differentiation and Composition Gradients

This module bridges `PaperLib.Probability.Kernel.ParametricFDeriv` and
`PaperLib.Probability.Kernel.ParametricExpectation` with Mathlib's regular conditional
distribution kernel `ProbabilityTheory.condDistrib`, providing canonical Layer 3 infrastructure
for differentiating parametric conditional expectations
$F(x, \beta) = \int f(x, y, \beta)\,\mathrm{d}(\mathrm{condDistrib}(Y, X, P)(x))(y)
= \mathbb{E}[f(X, Y, \beta) \mid X = x]$ and composite objectives
$\beta \mapsto \int g(F(X(\omega), \beta))\,\mathrm{d}P(\omega)$ with respect to $\beta$,
together with $L^p$ ($p \ge 1, 2, 4$) conditional Jensen contractions and concrete positive and
negative witnesses.

## Main declarations

- `ProbabilityTheory.parametricExpectation_condDistrib_ae_eq_condExp`,
  `ProbabilityTheory.integrable_condDistrib_of_integrable_comp`,
  `ProbabilityTheory.integral_norm_parametricExpectation_condDistrib_rpow_le`,
  `ProbabilityTheory.integral_norm_parametricExpectation_condDistrib_sq_le`,
  `ProbabilityTheory.integral_sq_condDistrib_le`: conditional-expectation representation,
  disintegration, and $L^p$ ($p \ge 1, 2, 4$) Jensen contraction for `condDistrib`.
- `ProbabilityTheory.ae_hasDominatedLipschitzFDeriv_condDistrib`,
  `ProbabilityTheory.ae_hasFDerivAt_parametricExpectation_condDistrib`,
  `ProbabilityTheory.ae_contDiff_one_parametricExpectation_condDistrib`,
  `ProbabilityTheory.fderiv_parametricExpectation_condDistrib_ae_eq_condExp`,
  `ProbabilityTheory.adjoint_fderiv_parametricExpectation_condDistrib_ae_eq_condExp`:
  fiberwise dominated Lipschitz Fréchet differentiation, $C^1$ smoothness, and conditional
  expectation identities for Fréchet derivatives and Hilbert-space adjoints.
- `ProbabilityTheory.ae_norm_fderiv_parametricExpectation_condDistrib_le`,
  `ProbabilityTheory.ae_norm_fderiv_parametricExpectation_condDistrib_sub_le`,
  `ProbabilityTheory.integral_norm_fderiv_parametricExpectation_condDistrib_sq_le`,
  `ProbabilityTheory.integral_sq_condDistrib_lip_le`: almost-sure operator-norm and derivative
  Lipschitz bounds together with $L^2$ and $L^4$ moment bounds.
- `ProbabilityTheory.hasFDerivAt_integral_comp`,
  `ProbabilityTheory.hasGradientAt_integral_comp`,
  `ProbabilityTheory.hasGradientAt_integral_comp_parametricExpectation_condDistrib`:
  Banach-space and Hilbert-space chain rules under expectation and composition gradients.
- `ProbabilityTheory.exists_nontrivial_condDistrib_fderiv_witness`,
  `ProbabilityTheory.not_ae_hasDominatedLipschitzFDeriv_condDistrib_sq`,
  `ProbabilityTheory.exists_not_ae_hasDominatedLipschitzFDeriv_condDistrib`:
  nontrivial positive and negative witnesses.
-/

@[expose] public section

section CondDistribCompProdHelper

open MeasureTheory

namespace ProbabilityTheory

variable {Ω 𝒳 𝒴 E F : Type*} {mΩ : MeasurableSpace Ω}
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
  [NormedAddCommGroup F] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {Y : Ω → 𝒴}

private lemma integrable_norm_rpow_compProd_of_comp (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {f : 𝒳 → 𝒴 → E → F} {β : E} {p : ℝ} (hp : 1 ≤ p)
    (hf_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β) (P.map fun ω ↦ (X ω, Y ω)))
    (hfp : Integrable (fun ω ↦ ‖f (X ω) (Y ω) β‖ ^ p) P) :
    Integrable (fun z : 𝒳 × 𝒴 ↦ ‖f z.1 z.2 β‖ ^ p) ((P.map X) ⊗ₘ condDistrib Y X P) := by
  rw [compProd_map_condDistrib hX hY]
  have hmeas_p :=
    (Real.continuous_rpow_const (zero_le_one.trans hp)).comp_aestronglyMeasurable hf_meas.norm
  exact (integrable_map_measure hmeas_p (hX.prodMk hY)).mpr hfp

end ProbabilityTheory

end CondDistribCompProdHelper

section CondDistribExpectationBridge

open MeasureTheory Filter

namespace ProbabilityTheory

variable {Ω 𝒳 𝒴 E F : Type*} {mΩ : MeasurableSpace Ω}
  [m𝒳 : MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Measure Ω} [IsFiniteMeasure P]
  {X : Ω → 𝒳} {Y : Ω → 𝒴}

/-- Almost-everywhere identification of the parametric conditional-distribution expectation
with $P[\omega' \mapsto f(X(\omega'), Y(\omega'), \beta) \mid \sigma(X)]$ on a finite measure
space into a complete normed space. -/
theorem parametricExpectation_condDistrib_ae_eq_condExp [CompleteSpace F]
    (hX : Measurable X) (hY : AEMeasurable Y P) {f : 𝒳 → 𝒴 → E → F} {β : E}
    (hf_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β) (P.map fun ω ↦ (X ω, Y ω)))
    (hf_int : Integrable (fun ω ↦ f (X ω) (Y ω) β) P) :
    (fun ω ↦ (condDistrib Y X P).parametricExpectation f (X ω) β) =ᵐ[P]
      P[fun ω ↦ f (X ω) (Y ω) β | m𝒳.comap X] :=
  (condExp_prod_ae_eq_integral_condDistrib₀ hX hY hf_meas hf_int).symm

/-- Fiberwise integrability and disintegration identity for `condDistrib`: if
$(x, y) \mapsto h(x, y)$ is almost everywhere strongly measurable under the joint law of $(X, Y)$
and $h(X, Y) \in L^1(P)$, then $y \mapsto h(x, y)$ is integrable under
$\mathrm{condDistrib}(Y, X, P)(x)$ for $P_X$-almost every $x$ and
$\int (\int h(x, y)\,\mathrm{d}(\mathrm{condDistrib}(Y, X, P)(x))(y))\,\mathrm{d}P_X(x) =
\int h(X(\omega), Y(\omega))\,\mathrm{d}P(\omega)$. -/
theorem integrable_condDistrib_of_integrable_comp (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {h : 𝒳 → 𝒴 → F}
    (hh_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ h z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hh_int : Integrable (fun ω ↦ h (X ω) (Y ω)) P) :
    (∀ᵐ x ∂(P.map X), Integrable (h x) (condDistrib Y X P x)) ∧
      ∫ x, (∫ y, h x y ∂(condDistrib Y X P x)) ∂(P.map X) = ∫ ω, h (X ω) (Y ω) ∂P := by
  have hXY := hX.prodMk hY
  have hh_map : Integrable (fun z : 𝒳 × 𝒴 ↦ h z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)) :=
    (integrable_map_measure hh_meas hXY).mpr hh_int
  have hh_cp : Integrable (fun z : 𝒳 × 𝒴 ↦ h z.1 z.2) ((P.map X) ⊗ₘ condDistrib Y X P) := by
    rwa [compProd_map_condDistrib hX hY]
  refine ⟨hh_map.condDistrib_ae_map hX hY, ?_⟩
  rw [← Measure.integral_compProd hh_cp, compProd_map_condDistrib hX hY, integral_map hXY hh_meas]

/-- Disintegration identity pulled back to $(\Omega, P)$:
$\int (\int h(X(\omega), y)\,\mathrm{d}(\mathrm{condDistrib}(Y, X, P)(X(\omega)))(y))\,
\mathrm{d}P(\omega) = \int h(X(\omega), Y(\omega))\,\mathrm{d}P(\omega)$. -/
theorem integral_condDistrib_comp_eq_integral (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {h : 𝒳 → 𝒴 → F}
    (hh_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ h z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hh_int : Integrable (fun ω ↦ h (X ω) (Y ω)) P) :
    ∫ ω, (∫ y, h (X ω) y ∂(condDistrib Y X P (X ω))) ∂P = ∫ ω, h (X ω) (Y ω) ∂P := by
  rw [← integral_map hX (hh_meas.integral_condDistrib_map hX hY)]
  exact (integrable_condDistrib_of_integrable_comp hX hY hh_meas hh_int).2

/-- For $p \ge 1$, if $(x, y) \mapsto f(x, y, \beta)$ is jointly almost everywhere strongly
measurable and $\lVert f(X, Y, \beta)\rVert^p \in L^1(P)$, then
$x \mapsto \lVert F(x, \beta)\rVert^p$ is integrable under $P_X$. -/
theorem integrable_norm_parametricExpectation_condDistrib_rpow_map
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {f : 𝒳 → 𝒴 → E → F} {β : E} {p : ℝ}
    (hp : 1 ≤ p)
    (hf_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β) (P.map fun ω ↦ (X ω, Y ω)))
    (hfp : Integrable (fun ω ↦ ‖f (X ω) (Y ω) β‖ ^ p) P) :
    Integrable (fun x ↦ ‖(condDistrib Y X P).parametricExpectation f x β‖ ^ p) (P.map X) := by
  have hf_cp : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β)
      ((P.map X) ⊗ₘ condDistrib Y X P) := by rwa [compProd_map_condDistrib hX hY]
  exact Kernel.integrable_norm_parametricExpectation_rpow (condDistrib Y X P) hp hf_cp
    (integrable_norm_rpow_compProd_of_comp hX hY hp hf_meas hfp)

/-- For $p \ge 1$, if $(x, y) \mapsto f(x, y, \beta)$ is jointly almost everywhere strongly
measurable and $\lVert f(X, Y, \beta)\rVert^p \in L^1(P)$, then
$\omega \mapsto \lVert F(X(\omega), \beta)\rVert^p$ is integrable under $P$. -/
theorem integrable_norm_parametricExpectation_condDistrib_rpow
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {f : 𝒳 → 𝒴 → E → F} {β : E} {p : ℝ}
    (hp : 1 ≤ p)
    (hf_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β) (P.map fun ω ↦ (X ω, Y ω)))
    (hfp : Integrable (fun ω ↦ ‖f (X ω) (Y ω) β‖ ^ p) P) :
    Integrable (fun ω ↦ ‖(condDistrib Y X P).parametricExpectation f (X ω) β‖ ^ p) P := by
  have hmap := integrable_norm_parametricExpectation_condDistrib_rpow_map hX hY hp hf_meas hfp
  exact (integrable_map_measure hmap.aestronglyMeasurable hX).mp hmap

/-- Conditional $L^p$ Jensen contraction ($p \ge 1$) over $P_X$:
$\int \lVert F(x, \beta)\rVert^p\,\mathrm{d}P_X(x) \le
\int \lVert f(X(\omega), Y(\omega), \beta)\rVert^p\,\mathrm{d}P(\omega)$. -/
theorem integral_norm_parametricExpectation_condDistrib_rpow_map_le
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {f : 𝒳 → 𝒴 → E → F} {β : E} {p : ℝ}
    (hp : 1 ≤ p)
    (hf_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β) (P.map fun ω ↦ (X ω, Y ω)))
    (hfp : Integrable (fun ω ↦ ‖f (X ω) (Y ω) β‖ ^ p) P) :
    ∫ x, ‖(condDistrib Y X P).parametricExpectation f x β‖ ^ p ∂(P.map X) ≤
      ∫ ω, ‖f (X ω) (Y ω) β‖ ^ p ∂P := by
  have hf_cp : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β)
      ((P.map X) ⊗ₘ condDistrib Y X P) := by rwa [compProd_map_condDistrib hX hY]
  have hle := Kernel.integral_norm_parametricExpectation_rpow_le (condDistrib Y X P) hp hf_cp
    (integrable_norm_rpow_compProd_of_comp hX hY hp hf_meas hfp)
  rw [compProd_map_condDistrib hX hY, integral_map (hX.prodMk hY)
    ((Real.continuous_rpow_const (zero_le_one.trans hp)).comp_aestronglyMeasurable
      hf_meas.norm)] at hle
  exact hle

/-- Conditional $L^p$ Jensen contraction ($p \ge 1$) over $(\Omega, P)$:
$\int \lVert F(X(\omega), \beta)\rVert^p\,\mathrm{d}P(\omega) \le
\int \lVert f(X(\omega), Y(\omega), \beta)\rVert^p\,\mathrm{d}P(\omega)$. -/
theorem integral_norm_parametricExpectation_condDistrib_rpow_le
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {f : 𝒳 → 𝒴 → E → F} {β : E} {p : ℝ}
    (hp : 1 ≤ p)
    (hf_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β) (P.map fun ω ↦ (X ω, Y ω)))
    (hfp : Integrable (fun ω ↦ ‖f (X ω) (Y ω) β‖ ^ p) P) :
    ∫ ω, ‖(condDistrib Y X P).parametricExpectation f (X ω) β‖ ^ p ∂P ≤
      ∫ ω, ‖f (X ω) (Y ω) β‖ ^ p ∂P := by
  have hmap := integrable_norm_parametricExpectation_condDistrib_rpow_map hX hY hp hf_meas hfp
  rw [← integral_map hX hmap.aestronglyMeasurable]
  exact integral_norm_parametricExpectation_condDistrib_rpow_map_le hX hY hp hf_meas hfp

/-- Conditional $L^2$ Jensen contraction for `Kernel.parametricExpectation (condDistrib Y X P)`:
$\int \lVert F(X(\omega), \beta)\rVert^2\,\mathrm{d}P(\omega) \le
\int \lVert f(X(\omega), Y(\omega), \beta)\rVert^2\,\mathrm{d}P(\omega)$. -/
theorem integral_norm_parametricExpectation_condDistrib_sq_le
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {f : 𝒳 → 𝒴 → E → F} {β : E}
    (hf_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β) (P.map fun ω ↦ (X ω, Y ω)))
    (hf2 : Integrable (fun ω ↦ ‖f (X ω) (Y ω) β‖ ^ 2) P) :
    ∫ ω, ‖(condDistrib Y X P).parametricExpectation f (X ω) β‖ ^ 2 ∂P ≤
      ∫ ω, ‖f (X ω) (Y ω) β‖ ^ 2 ∂P := by
  have h := integral_norm_parametricExpectation_condDistrib_rpow_le hX hY (p := ((2 : ℕ) : ℝ))
    (by norm_num) hf_meas (by simpa only [Real.rpow_natCast] using hf2)
  simpa only [Real.rpow_natCast] using h

/-- Conditional $L^4$ Jensen contraction for `Kernel.parametricExpectation (condDistrib Y X P)`:
$\int \lVert F(X(\omega), \beta)\rVert^4\,\mathrm{d}P(\omega) \le
\int \lVert f(X(\omega), Y(\omega), \beta)\rVert^4\,\mathrm{d}P(\omega)$. -/
theorem integral_norm_parametricExpectation_condDistrib_pow_four_le
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {f : 𝒳 → 𝒴 → E → F} {β : E}
    (hf_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β) (P.map fun ω ↦ (X ω, Y ω)))
    (hf4 : Integrable (fun ω ↦ ‖f (X ω) (Y ω) β‖ ^ 4) P) :
    ∫ ω, ‖(condDistrib Y X P).parametricExpectation f (X ω) β‖ ^ 4 ∂P ≤
      ∫ ω, ‖f (X ω) (Y ω) β‖ ^ 4 ∂P := by
  have h := integral_norm_parametricExpectation_condDistrib_rpow_le hX hY (p := ((4 : ℕ) : ℝ))
    (by norm_num) hf_meas (by simpa only [Real.rpow_natCast] using hf4)
  simpa only [Real.rpow_natCast] using h

private lemma integrable_pow_condDistrib_even (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {L : 𝒳 → 𝒴 → ℝ} {n : ℕ} (hn : n ≠ 0) (heven : Even n)
    (hL_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hLn : Integrable (fun ω ↦ L (X ω) (Y ω) ^ n) P) :
    Integrable (fun ω ↦ (∫ y, L (X ω) y ∂(condDistrib Y X P (X ω))) ^ n) P := by
  have habs : ∀ a : ℝ, ‖a‖ ^ n = a ^ n := fun a ↦ by rw [Real.norm_eq_abs, heven.pow_abs]
  have hp : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h := integrable_norm_parametricExpectation_condDistrib_rpow (E := ℝ) (f := fun x y _ ↦ L x y)
    (β := (0 : ℝ)) (p := (n : ℝ)) hX hY hp hL_meas
    (by simpa only [Real.rpow_natCast, habs] using hLn)
  simpa only [Kernel.parametricExpectation_apply, Real.rpow_natCast, habs] using h

/-- Scalar conditional $L^2$ Jensen contraction over $(\Omega, P)$:
$\int (\int L(X(\omega), y)\,\mathrm{d}(\mathrm{condDistrib}(Y, X, P)(X(\omega)))(y))^2\,
\mathrm{d}P(\omega) \le \int L(X(\omega), Y(\omega))^2\,\mathrm{d}P(\omega)$. -/
theorem integral_sq_condDistrib_le (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {L : 𝒳 → 𝒴 → ℝ}
    (hL_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hL2 : Integrable (fun ω ↦ L (X ω) (Y ω) ^ 2) P) :
    ∫ ω, (∫ y, L (X ω) y ∂(condDistrib Y X P (X ω))) ^ 2 ∂P ≤ ∫ ω, L (X ω) (Y ω) ^ 2 ∂P := by
  have h := integral_norm_parametricExpectation_condDistrib_sq_le (E := ℝ) (f := fun x y _ ↦ L x y)
    (β := (0 : ℝ)) hX hY hL_meas (by simpa only [Real.norm_eq_abs, sq_abs] using hL2)
  simpa only [Kernel.parametricExpectation_apply, Real.norm_eq_abs, sq_abs] using h

/-- Scalar conditional $L^4$ Jensen contraction over $(\Omega, P)$:
$\int (\int L(X(\omega), y)\,\mathrm{d}(\mathrm{condDistrib}(Y, X, P)(X(\omega)))(y))^4\,
\mathrm{d}P(\omega) \le \int L(X(\omega), Y(\omega))^4\,\mathrm{d}P(\omega)$. -/
theorem integral_pow_four_condDistrib_le (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {L : 𝒳 → 𝒴 → ℝ}
    (hL_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hL4 : Integrable (fun ω ↦ L (X ω) (Y ω) ^ 4) P) :
    ∫ ω, (∫ y, L (X ω) y ∂(condDistrib Y X P (X ω))) ^ 4 ∂P ≤ ∫ ω, L (X ω) (Y ω) ^ 4 ∂P := by
  have habs : ∀ a : ℝ, ‖a‖ ^ 4 = a ^ 4 := fun a ↦ by
    rw [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]
  have h := integral_norm_parametricExpectation_condDistrib_pow_four_le (E := ℝ)
    (f := fun x y _ ↦ L x y) (β := (0 : ℝ)) hX hY hL_meas (by simpa only [habs] using hL4)
  simpa only [Kernel.parametricExpectation_apply, habs] using h

end ProbabilityTheory

end CondDistribExpectationBridge

section CondDistribParametricFDeriv

open MeasureTheory Filter Set

namespace ProbabilityTheory

variable {Ω 𝒳 𝒴 E F : Type*} {mΩ : MeasurableSpace Ω}
  [m𝒳 : MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {Y : Ω → 𝒴}

private lemma ae_slice_regularity_condDistrib (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {f : 𝒳 → 𝒴 → E → F} {L₀ : 𝒳 → 𝒴 → ℝ} {β₀ : E}
    (hf_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β))
    (hf₀_int : Integrable (fun ω ↦ f (X ω) (Y ω) β₀) P)
    (hL₀_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hL₀_int : Integrable (fun ω ↦ L₀ (X ω) (Y ω)) P)
    (hdiff : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), Differentiable ℝ (f z.1 z.2))
    (hbound : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), ∀ β, ‖fderiv ℝ (f z.1 z.2) β‖ ≤ L₀ z.1 z.2) :
    ∀ᵐ x ∂(P.map X),
      (∀ β, Integrable (fun y ↦ f x y β) (condDistrib Y X P x)) ∧
        Integrable (L₀ x) (condDistrib Y X P x) ∧
        (∀ᵐ y ∂(condDistrib Y X P x), Differentiable ℝ (f x y)) ∧
        (∀ᵐ y ∂(condDistrib Y X P x), ∀ β, ‖fderiv ℝ (f x y) β‖ ≤ L₀ x y) := by
  have hf₀_slice := (integrable_condDistrib_of_integrable_comp (h := fun x y ↦ f x y β₀)
    hX hY (hf_meas β₀).aestronglyMeasurable hf₀_int).1
  have hL₀_slice := (integrable_condDistrib_of_integrable_comp hX hY hL₀_meas hL₀_int).1
  have hdiff_cp : ∀ᵐ z ∂((P.map X) ⊗ₘ condDistrib Y X P), Differentiable ℝ (f z.1 z.2) := by
    rwa [compProd_map_condDistrib hX hY]
  have hbound_cp : ∀ᵐ z ∂((P.map X) ⊗ₘ condDistrib Y X P),
      ∀ β, ‖fderiv ℝ (f z.1 z.2) β‖ ≤ L₀ z.1 z.2 := by rwa [compProd_map_condDistrib hX hY]
  filter_upwards [hf₀_slice, hL₀_slice, Measure.ae_ae_of_ae_compProd hdiff_cp,
    Measure.ae_ae_of_ae_compProd hbound_cp] with x hx_f₀ hx_L₀ hx_diff hx_bound
  refine ⟨fun β ↦ ?_, hx_L₀, hx_diff, hx_bound⟩
  refine (hx_f₀.norm.add (hx_L₀.mul_const ‖β - β₀‖)).mono'
    ((hf_meas β).comp_measurable measurable_prodMk_left).aestronglyMeasurable ?_
  filter_upwards [hx_diff, hx_bound] with y hy_diff hy_bound
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun b _ ↦ hy_diff b)
    (fun b _ ↦ hy_bound b) (mem_univ β₀) (mem_univ β)
  have htri : ‖f x y β‖ ≤ ‖f x y β - f x y β₀‖ + ‖f x y β₀‖ := by
    simpa only [sub_add_cancel] using norm_add_le (f x y β - f x y β₀) (f x y β₀)
  simp only [Pi.add_apply]
  linarith

/-- **Fiberwise dominated Lipschitz Fréchet regularity for `condDistrib`**: under joint strong
measurability of $f$ and $D_\beta f$, base-point integrability of $f(X, Y, \beta_0)$,
integrability of $L_0(X, Y)$ and $L_1(X, Y)$, and joint almost-everywhere differentiability with
derivative norm bound $L_0$ and Lipschitz modulus $L_1$, $f(x, \cdot, \cdot)$ satisfies
`ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\mathrm{condDistrib}(Y, X, P)(x)$ for
$P_X$-almost every $x$. -/
theorem ae_hasDominatedLipschitzFDeriv_condDistrib (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {f : 𝒳 → 𝒴 → E → F} {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {β₀ : E}
    (hf_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β))
    (hf'_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) β))
    (hf₀_int : Integrable (fun ω ↦ f (X ω) (Y ω) β₀) P)
    (hL₀_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hL₀_int : Integrable (fun ω ↦ L₀ (X ω) (Y ω)) P)
    (hL₁_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L₁ z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hL₁_int : Integrable (fun ω ↦ L₁ (X ω) (Y ω)) P)
    (hdiff : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), Differentiable ℝ (f z.1 z.2))
    (hbound : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), ∀ β, ‖fderiv ℝ (f z.1 z.2) β‖ ≤ L₀ z.1 z.2)
    (hlip : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)),
      ∀ β β', ‖fderiv ℝ (f z.1 z.2) β - fderiv ℝ (f z.1 z.2) β'‖ ≤ L₁ z.1 z.2 * ‖β - β'‖) :
    ∀ᵐ x ∂(P.map X), HasDominatedLipschitzFDeriv (condDistrib Y X P x) (f x) (L₀ x) (L₁ x) := by
  have hreg := ae_slice_regularity_condDistrib hX hY hf_meas hf₀_int hL₀_meas hL₀_int hdiff hbound
  have hL₁_slice := (integrable_condDistrib_of_integrable_comp hX hY hL₁_meas hL₁_int).1
  have hlip_cp : ∀ᵐ z ∂((P.map X) ⊗ₘ condDistrib Y X P),
      ∀ β β', ‖fderiv ℝ (f z.1 z.2) β - fderiv ℝ (f z.1 z.2) β'‖ ≤ L₁ z.1 z.2 * ‖β - β'‖ := by
    rwa [compProd_map_condDistrib hX hY]
  filter_upwards [hreg, hL₁_slice, Measure.ae_ae_of_ae_compProd hlip_cp] with
    x ⟨hx_f, hx_L₀, hx_diff, hx_bound⟩ hx_L₁ hx_lip
  exact ⟨hx_f, fun β ↦ ((hf'_meas β).comp_measurable measurable_prodMk_left).aestronglyMeasurable,
    hx_L₀, hx_L₁, hx_diff, hx_bound, hx_lip⟩

/-- **Almost-sure Leibniz Fréchet differentiation for `condDistrib`**: for $P$-almost every
$\omega$ and all $\beta \in E$, $b \mapsto F(X(\omega), b)$ has Fréchet derivative
$\int D_\beta f(X(\omega), y, \beta)\,\mathrm{d}(\mathrm{condDistrib}(Y, X, P)(X(\omega)))(y)$. -/
theorem ae_hasFDerivAt_parametricExpectation_condDistrib (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) {f : 𝒳 → 𝒴 → E → F} {L₀ : 𝒳 → 𝒴 → ℝ} {β₀ : E}
    (hf_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β))
    (hf'_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) β))
    (hf₀_int : Integrable (fun ω ↦ f (X ω) (Y ω) β₀) P)
    (hL₀_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hL₀_int : Integrable (fun ω ↦ L₀ (X ω) (Y ω)) P)
    (hdiff : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), Differentiable ℝ (f z.1 z.2))
    (hbound : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), ∀ β, ‖fderiv ℝ (f z.1 z.2) β‖ ≤ L₀ z.1 z.2) :
    ∀ᵐ ω ∂P, ∀ β : E,
      HasFDerivAt (fun b ↦ (condDistrib Y X P).parametricExpectation f (X ω) b)
        (∫ y, fderiv ℝ (f (X ω) y) β ∂(condDistrib Y X P (X ω))) β := by
  have hreg := ae_slice_regularity_condDistrib hX hY hf_meas hf₀_int hL₀_meas hL₀_int hdiff hbound
  have hmap : ∀ᵐ x ∂(P.map X), ∀ β : E,
      HasFDerivAt (fun b ↦ (condDistrib Y X P).parametricExpectation f x b)
        (∫ y, fderiv ℝ (f x y) β ∂(condDistrib Y X P x)) β := by
    filter_upwards [hreg] with x ⟨hx_f, hx_L₀, hx_diff, hx_bound⟩ β
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun b y ↦ f x y b) (s := univ)
      Filter.univ_mem
      (Eventually.of_forall fun b ↦
        ((hf_meas b).comp_measurable measurable_prodMk_left).aestronglyMeasurable)
      (hx_f β) ((hf'_meas β).comp_measurable measurable_prodMk_left).aestronglyMeasurable
      (hx_bound.mono fun _ hy b _ ↦ hy b) hx_L₀ (hx_diff.mono fun _ hy b _ ↦ (hy b).hasFDerivAt)
  exact ae_of_ae_map hX hmap

/-- **Almost-sure $C^1$ regularity for `condDistrib` parametric expectations**: under dominated
Lipschitz Fréchet regularity of $(f, L_0, L_1)$, $\beta \mapsto F(X(\omega), \beta)$ is
`ContDiff ℝ 1` for $P$-almost every $\omega$. -/
theorem ae_contDiff_one_parametricExpectation_condDistrib (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) {f : 𝒳 → 𝒴 → E → F} {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {β₀ : E}
    (hf_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β))
    (hf'_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) β))
    (hf₀_int : Integrable (fun ω ↦ f (X ω) (Y ω) β₀) P)
    (hL₀_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hL₀_int : Integrable (fun ω ↦ L₀ (X ω) (Y ω)) P)
    (hL₁_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L₁ z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hL₁_int : Integrable (fun ω ↦ L₁ (X ω) (Y ω)) P)
    (hdiff : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), Differentiable ℝ (f z.1 z.2))
    (hbound : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), ∀ β, ‖fderiv ℝ (f z.1 z.2) β‖ ≤ L₀ z.1 z.2)
    (hlip : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)),
      ∀ β β', ‖fderiv ℝ (f z.1 z.2) β - fderiv ℝ (f z.1 z.2) β'‖ ≤ L₁ z.1 z.2 * ‖β - β'‖) :
    ∀ᵐ ω ∂P, ContDiff ℝ 1 ((condDistrib Y X P).parametricExpectation f (X ω)) := by
  have hH := ae_hasDominatedLipschitzFDeriv_condDistrib hX hY hf_meas hf'_meas hf₀_int hL₀_meas
    hL₀_int hL₁_meas hL₁_int hdiff hbound hlip
  exact ae_of_ae_map hX (hH.mono fun _ hx ↦ contDiff_one_iff_fderiv.mpr
    ⟨Kernel.differentiable_parametricExpectation hx,
      Kernel.continuous_fderiv_parametricExpectation hx⟩)

/-- **Conditional-expectation identification of the Fréchet derivative**: into a complete normed
space $F$, for each $\beta \in E$,
$D_\beta F(X(\omega), \beta) = P[\omega' \mapsto D_\beta f(X(\omega'), Y(\omega'), \beta) \mid
\sigma(X)](\omega)$ for $P$-almost every $\omega$. -/
theorem fderiv_parametricExpectation_condDistrib_ae_eq_condExp [CompleteSpace F]
    (hX : Measurable X) (hY : AEMeasurable Y P) {f : 𝒳 → 𝒴 → E → F} {L₀ : 𝒳 → 𝒴 → ℝ} {β₀ : E}
    (hf_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β))
    (hf'_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) β))
    (hf₀_int : Integrable (fun ω ↦ f (X ω) (Y ω) β₀) P)
    (hL₀_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hL₀_int : Integrable (fun ω ↦ L₀ (X ω) (Y ω)) P)
    (hdiff : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), Differentiable ℝ (f z.1 z.2))
    (hbound : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), ∀ β, ‖fderiv ℝ (f z.1 z.2) β‖ ≤ L₀ z.1 z.2)
    (β : E) :
    (fun ω ↦ fderiv ℝ ((condDistrib Y X P).parametricExpectation f (X ω)) β) =ᵐ[P]
      P[fun ω ↦ fderiv ℝ (f (X ω) (Y ω)) β | m𝒳.comap X] := by
  have hae_d := ae_hasFDerivAt_parametricExpectation_condDistrib hX.aemeasurable hY hf_meas
    hf'_meas hf₀_int hL₀_meas hL₀_int hdiff hbound
  have hf'_int : Integrable (fun ω ↦ fderiv ℝ (f (X ω) (Y ω)) β) P :=
    hL₀_int.mono' ((hf'_meas β).aestronglyMeasurable.comp_aemeasurable (hX.aemeasurable.prodMk hY))
      ((ae_of_ae_map (hX.aemeasurable.prodMk hY) hbound).mono fun _ hω ↦ hω β)
  have hce := condExp_prod_ae_eq_integral_condDistrib₀ hX hY (hf'_meas β).aestronglyMeasurable
    hf'_int
  filter_upwards [hae_d, hce] with ω hω_d hω_ce
  rw [(hω_d β).fderiv, hω_ce]

/-- Almost-sure operator-norm bound: for $P$-almost every $\omega$ and all $\beta \in E$,
$\lVert D_\beta F(X(\omega), \beta)\rVert \le
\int L_0(X(\omega), y)\,\mathrm{d}(\mathrm{condDistrib}(Y, X, P)(X(\omega)))(y)$. -/
theorem ae_norm_fderiv_parametricExpectation_condDistrib_le (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) {f : 𝒳 → 𝒴 → E → F} {L₀ : 𝒳 → 𝒴 → ℝ} {β₀ : E}
    (hf_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β))
    (hf'_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) β))
    (hf₀_int : Integrable (fun ω ↦ f (X ω) (Y ω) β₀) P)
    (hL₀_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hL₀_int : Integrable (fun ω ↦ L₀ (X ω) (Y ω)) P)
    (hdiff : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), Differentiable ℝ (f z.1 z.2))
    (hbound : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), ∀ β, ‖fderiv ℝ (f z.1 z.2) β‖ ≤ L₀ z.1 z.2) :
    ∀ᵐ ω ∂P, ∀ β : E,
      ‖fderiv ℝ ((condDistrib Y X P).parametricExpectation f (X ω)) β‖ ≤
        ∫ y, L₀ (X ω) y ∂(condDistrib Y X P (X ω)) := by
  have hreg := ae_slice_regularity_condDistrib hX hY hf_meas hf₀_int hL₀_meas hL₀_int hdiff hbound
  have hae_d := ae_hasFDerivAt_parametricExpectation_condDistrib hX hY hf_meas hf'_meas hf₀_int
    hL₀_meas hL₀_int hdiff hbound
  filter_upwards [hae_d, ae_of_ae_map hX hreg] with ω hω_d ⟨_, hω_L₀, _, hω_bound⟩ β
  rw [(hω_d β).fderiv]
  have hf'_int : Integrable (fun y ↦ fderiv ℝ (f (X ω) y) β) (condDistrib Y X P (X ω)) :=
    hω_L₀.mono' ((hf'_meas β).comp_measurable measurable_prodMk_left).aestronglyMeasurable
      (hω_bound.mono fun _ hy ↦ hy β)
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_ae hf'_int.norm hω_L₀ (hω_bound.mono fun _ hy ↦ hy β))

/-- Almost-sure Lipschitz Fréchet-derivative bound with random conditional Lipschitz modulus
$L_F(x) = \int L_1(x, y)\,\mathrm{d}(\mathrm{condDistrib}(Y, X, P)(x))(y)$: for $P$-almost every
$\omega$ and all $\beta, \beta' \in E$,
$\lVert D_\beta F(X(\omega), \beta) - D_\beta F(X(\omega), \beta')\rVert \le
L_F(X(\omega))\,\lVert\beta - \beta'\rVert$. -/
theorem ae_norm_fderiv_parametricExpectation_condDistrib_sub_le (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) {f : 𝒳 → 𝒴 → E → F} {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {β₀ : E}
    (hf_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β))
    (hf'_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) β))
    (hf₀_int : Integrable (fun ω ↦ f (X ω) (Y ω) β₀) P)
    (hL₀_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hL₀_int : Integrable (fun ω ↦ L₀ (X ω) (Y ω)) P)
    (hL₁_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L₁ z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hL₁_int : Integrable (fun ω ↦ L₁ (X ω) (Y ω)) P)
    (hdiff : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), Differentiable ℝ (f z.1 z.2))
    (hbound : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), ∀ β, ‖fderiv ℝ (f z.1 z.2) β‖ ≤ L₀ z.1 z.2)
    (hlip : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)),
      ∀ β β', ‖fderiv ℝ (f z.1 z.2) β - fderiv ℝ (f z.1 z.2) β'‖ ≤ L₁ z.1 z.2 * ‖β - β'‖) :
    ∀ᵐ ω ∂P, ∀ β β' : E,
      ‖fderiv ℝ ((condDistrib Y X P).parametricExpectation f (X ω)) β -
          fderiv ℝ ((condDistrib Y X P).parametricExpectation f (X ω)) β'‖ ≤
        (∫ y, L₁ (X ω) y ∂(condDistrib Y X P (X ω))) * ‖β - β'‖ := by
  have hH := ae_hasDominatedLipschitzFDeriv_condDistrib hX hY hf_meas hf'_meas hf₀_int hL₀_meas
    hL₀_int hL₁_meas hL₁_int hdiff hbound hlip
  exact ae_of_ae_map hX (hH.mono fun _ hx β β' ↦ Kernel.norm_fderiv_parametricExpectation_sub_le
    hx β β')

private lemma aestronglyMeasurable_fderiv_parametricExpectation_condDistrib
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {f : 𝒳 → 𝒴 → E → F} {L₀ : 𝒳 → 𝒴 → ℝ} {β₀ : E}
    (hf_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β))
    (hf'_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) β))
    (hf₀_int : Integrable (fun ω ↦ f (X ω) (Y ω) β₀) P)
    (hL₀_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hL₀_int : Integrable (fun ω ↦ L₀ (X ω) (Y ω)) P)
    (hdiff : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), Differentiable ℝ (f z.1 z.2))
    (hbound : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), ∀ β, ‖fderiv ℝ (f z.1 z.2) β‖ ≤ L₀ z.1 z.2)
    (β : E) :
    AEStronglyMeasurable (fun ω ↦ fderiv ℝ ((condDistrib Y X P).parametricExpectation f (X ω)) β)
      P := by
  have hae_d := ae_hasFDerivAt_parametricExpectation_condDistrib hX hY hf_meas hf'_meas hf₀_int
    hL₀_meas hL₀_int hdiff hbound
  have hsm := Kernel.stronglyMeasurable_parametricExpectation (condDistrib Y X P)
    (f := fun x y b ↦ fderiv ℝ (f x y) b) (hf'_meas β)
  refine (hsm.aestronglyMeasurable.comp_aemeasurable hX).congr ?_
  filter_upwards [hae_d] with ω hω
  exact (hω β).fderiv.symm

private lemma integral_norm_fderiv_pow_even_le (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {f : 𝒳 → 𝒴 → E → F} {L₀ : 𝒳 → 𝒴 → ℝ} {β₀ : E} {n : ℕ} (hn : n ≠ 0) (heven : Even n)
    (hf_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β))
    (hf'_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) β))
    (hf₀_int : Integrable (fun ω ↦ f (X ω) (Y ω) β₀) P)
    (hL₀_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hL₀_n : Integrable (fun ω ↦ L₀ (X ω) (Y ω) ^ n) P)
    (hdiff : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), Differentiable ℝ (f z.1 z.2))
    (hbound : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), ∀ β, ‖fderiv ℝ (f z.1 z.2) β‖ ≤ L₀ z.1 z.2)
    (β : E) :
    ∫ ω, ‖fderiv ℝ ((condDistrib Y X P).parametricExpectation f (X ω)) β‖ ^ n ∂P ≤
      ∫ ω, (∫ y, L₀ (X ω) y ∂(condDistrib Y X P (X ω))) ^ n ∂P := by
  have habs : ∀ a : ℝ, ‖a‖ ^ n = a ^ n := fun a ↦ by rw [Real.norm_eq_abs, heven.pow_abs]
  have hL₀_int : Integrable (fun ω ↦ L₀ (X ω) (Y ω)) P :=
    integrable_of_aestronglyMeasurable_of_integrable_norm_pow hn
      (hL₀_meas.comp_aemeasurable (hX.prodMk hY)) (by simpa only [habs] using hL₀_n)
  have hdom := integrable_pow_condDistrib_even hX hY hn heven hL₀_meas hL₀_n
  have hmeas := (continuous_pow n).comp_aestronglyMeasurable
    (aestronglyMeasurable_fderiv_parametricExpectation_condDistrib hX hY hf_meas hf'_meas hf₀_int
      hL₀_meas hL₀_int hdiff hbound β).norm
  have hae_le := (ae_norm_fderiv_parametricExpectation_condDistrib_le hX hY hf_meas hf'_meas
    hf₀_int hL₀_meas hL₀_int hdiff hbound).mono fun _ hω ↦
      pow_le_pow_left₀ (norm_nonneg _) (hω β) n
  have hint_lhs := hdom.mono' hmeas
    (hae_le.mono fun _ h ↦ by rwa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) n)])
  exact integral_mono_ae hint_lhs hdom hae_le

/-- Second-moment bound for the Fréchet derivative of `condDistrib` parametric expectations:
$\int \lVert D_\beta F(X(\omega), \beta)\rVert^2\,\mathrm{d}P(\omega) \le
\int L_0(X(\omega), Y(\omega))^2\,\mathrm{d}P(\omega)$. -/
theorem integral_norm_fderiv_parametricExpectation_condDistrib_sq_le (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) {f : 𝒳 → 𝒴 → E → F} {L₀ : 𝒳 → 𝒴 → ℝ} {β₀ : E}
    (hf_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β))
    (hf'_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) β))
    (hf₀_int : Integrable (fun ω ↦ f (X ω) (Y ω) β₀) P)
    (hL₀_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hL₀_sq : Integrable (fun ω ↦ L₀ (X ω) (Y ω) ^ 2) P)
    (hdiff : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), Differentiable ℝ (f z.1 z.2))
    (hbound : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), ∀ β, ‖fderiv ℝ (f z.1 z.2) β‖ ≤ L₀ z.1 z.2)
    (β : E) :
    ∫ ω, ‖fderiv ℝ ((condDistrib Y X P).parametricExpectation f (X ω)) β‖ ^ 2 ∂P ≤
      ∫ ω, L₀ (X ω) (Y ω) ^ 2 ∂P :=
  (integral_norm_fderiv_pow_even_le hX hY two_ne_zero (by decide) hf_meas hf'_meas hf₀_int
    hL₀_meas hL₀_sq hdiff hbound β).trans (integral_sq_condDistrib_le hX hY hL₀_meas hL₀_sq)

/-- Fourth-moment bound for the Fréchet derivative of `condDistrib` parametric expectations:
$\int \lVert D_\beta F(X(\omega), \beta)\rVert^4\,\mathrm{d}P(\omega) \le
\int L_0(X(\omega), Y(\omega))^4\,\mathrm{d}P(\omega)$. -/
theorem integral_norm_fderiv_parametricExpectation_condDistrib_pow_four_le (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) {f : 𝒳 → 𝒴 → E → F} {L₀ : 𝒳 → 𝒴 → ℝ} {β₀ : E}
    (hf_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β))
    (hf'_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) β))
    (hf₀_int : Integrable (fun ω ↦ f (X ω) (Y ω) β₀) P)
    (hL₀_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hL₀_pow4 : Integrable (fun ω ↦ L₀ (X ω) (Y ω) ^ 4) P)
    (hdiff : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), Differentiable ℝ (f z.1 z.2))
    (hbound : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), ∀ β, ‖fderiv ℝ (f z.1 z.2) β‖ ≤ L₀ z.1 z.2)
    (β : E) :
    ∫ ω, ‖fderiv ℝ ((condDistrib Y X P).parametricExpectation f (X ω)) β‖ ^ 4 ∂P ≤
      ∫ ω, L₀ (X ω) (Y ω) ^ 4 ∂P :=
  (integral_norm_fderiv_pow_even_le hX hY (by decide) (by decide) hf_meas hf'_meas hf₀_int
    hL₀_meas hL₀_pow4 hdiff hbound β).trans
    (integral_pow_four_condDistrib_le hX hY hL₀_meas hL₀_pow4)

/-- Second-moment Lipschitz derivative contraction for `condDistrib` parametric expectations:
$\int \lVert D_\beta F(X(\omega), \beta) - D_\beta F(X(\omega), \beta')\rVert^2\,
\mathrm{d}P(\omega) \le (\int L_1(X(\omega), Y(\omega))^2\,\mathrm{d}P(\omega))\,
\lVert\beta - \beta'\rVert^2$. -/
theorem integral_sq_condDistrib_lip_le (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {f : 𝒳 → 𝒴 → E → F} {L₀ L₁ : 𝒳 → 𝒴 → ℝ} {β₀ : E}
    (hf_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β))
    (hf'_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) β))
    (hf₀_int : Integrable (fun ω ↦ f (X ω) (Y ω) β₀) P)
    (hL₀_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hL₀_int : Integrable (fun ω ↦ L₀ (X ω) (Y ω)) P)
    (hL₁_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L₁ z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hL₁_sq : Integrable (fun ω ↦ L₁ (X ω) (Y ω) ^ 2) P)
    (hdiff : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), Differentiable ℝ (f z.1 z.2))
    (hbound : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), ∀ β, ‖fderiv ℝ (f z.1 z.2) β‖ ≤ L₀ z.1 z.2)
    (hlip : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)),
      ∀ β β', ‖fderiv ℝ (f z.1 z.2) β - fderiv ℝ (f z.1 z.2) β'‖ ≤ L₁ z.1 z.2 * ‖β - β'‖)
    (β β' : E) :
    ∫ ω, ‖fderiv ℝ ((condDistrib Y X P).parametricExpectation f (X ω)) β -
        fderiv ℝ ((condDistrib Y X P).parametricExpectation f (X ω)) β'‖ ^ 2 ∂P ≤
      (∫ ω, L₁ (X ω) (Y ω) ^ 2 ∂P) * ‖β - β'‖ ^ 2 := by
  have hL₁_int := integrable_of_aestronglyMeasurable_of_integrable_sq
    (hL₁_meas.comp_aemeasurable (hX.prodMk hY)) hL₁_sq
  have hmeas_diff := (continuous_pow 2).comp_aestronglyMeasurable
    ((aestronglyMeasurable_fderiv_parametricExpectation_condDistrib hX hY hf_meas hf'_meas
      hf₀_int hL₀_meas hL₀_int hdiff hbound β).sub
    (aestronglyMeasurable_fderiv_parametricExpectation_condDistrib hX hY hf_meas hf'_meas
      hf₀_int hL₀_meas hL₀_int hdiff hbound β')).norm
  have hdom := (integrable_pow_condDistrib_even hX hY two_ne_zero (by decide) hL₁_meas
    hL₁_sq).mul_const (‖β - β'‖ ^ 2)
  have hae_le : ∀ᵐ ω ∂P,
      ‖fderiv ℝ ((condDistrib Y X P).parametricExpectation f (X ω)) β -
          fderiv ℝ ((condDistrib Y X P).parametricExpectation f (X ω)) β'‖ ^ 2 ≤
        (∫ y, L₁ (X ω) y ∂(condDistrib Y X P (X ω))) ^ 2 * ‖β - β'‖ ^ 2 := by
    filter_upwards [ae_norm_fderiv_parametricExpectation_condDistrib_sub_le hX hY hf_meas hf'_meas
      hf₀_int hL₀_meas hL₀_int hL₁_meas hL₁_int hdiff hbound hlip] with ω hω
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hω β β') 2
  have hint_lhs := hdom.mono' hmeas_diff
    (hae_le.mono fun _ h ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  calc
    ∫ ω, ‖fderiv ℝ ((condDistrib Y X P).parametricExpectation f (X ω)) β -
        fderiv ℝ ((condDistrib Y X P).parametricExpectation f (X ω)) β'‖ ^ 2 ∂P
      ≤ ∫ ω, (∫ y, L₁ (X ω) y ∂(condDistrib Y X P (X ω))) ^ 2 * ‖β - β'‖ ^ 2 ∂P :=
        integral_mono_ae hint_lhs hdom hae_le
    _ = (∫ ω, (∫ y, L₁ (X ω) y ∂(condDistrib Y X P (X ω))) ^ 2 ∂P) * ‖β - β'‖ ^ 2 :=
        integral_mul_const _ _
    _ ≤ (∫ ω, L₁ (X ω) (Y ω) ^ 2 ∂P) * ‖β - β'‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (integral_sq_condDistrib_le hX hY hL₁_meas hL₁_sq)
          (sq_nonneg _)

end ProbabilityTheory

end CondDistribParametricFDeriv

section CondDistribAdjointFDeriv

open MeasureTheory

namespace ProbabilityTheory

variable {Ω 𝒳 𝒴 E F : Type*} {mΩ : MeasurableSpace Ω}
  [m𝒳 : MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {Y : Ω → 𝒴}

/-- **Conditional-expectation identification of the adjoint Fréchet derivative**: between real
Hilbert spaces $E$ and $F$, for each $\beta \in E$,
$(D_\beta F(X(\omega), \beta))^\dagger =
P[\omega' \mapsto (D_\beta f(X(\omega'), Y(\omega'), \beta))^\dagger \mid \sigma(X)](\omega)$
for $P$-almost every $\omega$. -/
theorem adjoint_fderiv_parametricExpectation_condDistrib_ae_eq_condExp
    (hX : Measurable X) (hY : AEMeasurable Y P) {f : 𝒳 → 𝒴 → E → F} {L₀ : 𝒳 → 𝒴 → ℝ} {β₀ : E}
    (hf_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β))
    (hf'_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) β))
    (hf₀_int : Integrable (fun ω ↦ f (X ω) (Y ω) β₀) P)
    (hL₀_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hL₀_int : Integrable (fun ω ↦ L₀ (X ω) (Y ω)) P)
    (hdiff : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), Differentiable ℝ (f z.1 z.2))
    (hbound : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), ∀ β, ‖fderiv ℝ (f z.1 z.2) β‖ ≤ L₀ z.1 z.2)
    (β : E) :
    (fun ω ↦ (fderiv ℝ ((condDistrib Y X P).parametricExpectation f (X ω)) β).adjoint) =ᵐ[P]
      P[fun ω ↦ (fderiv ℝ (f (X ω) (Y ω)) β).adjoint | m𝒳.comap X] := by
  have hf'_ce := fderiv_parametricExpectation_condDistrib_ae_eq_condExp hX hY hf_meas hf'_meas
    hf₀_int hL₀_meas hL₀_int hdiff hbound β
  have hf'_int : Integrable (fun ω ↦ fderiv ℝ (f (X ω) (Y ω)) β) P :=
    hL₀_int.mono' ((hf'_meas β).aestronglyMeasurable.comp_aemeasurable (hX.aemeasurable.prodMk hY))
      ((ae_of_ae_map (hX.aemeasurable.prodMk hY) hbound).mono fun _ hω ↦ hω β)
  let adjCLM : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := F)).toContinuousLinearEquiv
      |>.toContinuousLinearMap
  have hadj_comm := adjCLM.comp_condExp_comm (m := m𝒳.comap X) hf'_int
  filter_upwards [hf'_ce, hadj_comm] with ω hω_ce hω_adj
  rw [hω_ce]
  exact hω_adj

/-- **Tower-law adjoint evaluation identity**: between real Hilbert spaces $E$ and $F$, for any
$P_X$-almost everywhere strongly measurable bounded field $u : \mathcal{X} \to F$,
$\int (D_\beta F(X(\omega), \beta))^\dagger(u(X(\omega)))\,\mathrm{d}P(\omega) =
\int (D_\beta f(X(\omega), Y(\omega), \beta))^\dagger(u(X(\omega)))\,\mathrm{d}P(\omega)$. -/
theorem integral_adjoint_fderiv_parametricExpectation_condDistrib_apply_eq
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {f : 𝒳 → 𝒴 → E → F} {L₀ : 𝒳 → 𝒴 → ℝ} {β₀ : E}
    (hf_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β))
    (hf'_meas : ∀ β, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) β))
    (hf₀_int : Integrable (fun ω ↦ f (X ω) (Y ω) β₀) P)
    (hL₀_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hL₀_int : Integrable (fun ω ↦ L₀ (X ω) (Y ω)) P)
    (hdiff : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), Differentiable ℝ (f z.1 z.2))
    (hbound : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), ∀ β, ‖fderiv ℝ (f z.1 z.2) β‖ ≤ L₀ z.1 z.2)
    {u : 𝒳 → F} {C : ℝ} (hu_meas : AEStronglyMeasurable u (P.map X))
    (hu_bound : ∀ x : 𝒳, ‖u x‖ ≤ C) (β : E) :
    ∫ ω, (fderiv ℝ ((condDistrib Y X P).parametricExpectation f (X ω)) β).adjoint (u (X ω)) ∂P =
      ∫ ω, (fderiv ℝ (f (X ω) (Y ω)) β).adjoint (u (X ω)) ∂P := by
  have hXY := hX.prodMk hY
  have hL₀_slice := (integrable_condDistrib_of_integrable_comp hX hY hL₀_meas hL₀_int).1
  have hbound_cp : ∀ᵐ z ∂((P.map X) ⊗ₘ condDistrib Y X P),
      ∀ b, ‖fderiv ℝ (f z.1 z.2) b‖ ≤ L₀ z.1 z.2 := by rwa [compProd_map_condDistrib hX hY]
  let adjCLM : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := F)).toContinuousLinearEquiv
      |>.toContinuousLinearMap
  have hae_d := ae_hasFDerivAt_parametricExpectation_condDistrib hX hY hf_meas hf'_meas hf₀_int
    hL₀_meas hL₀_int hdiff hbound
  have hae_eq :
      (fun ω ↦ (fderiv ℝ ((condDistrib Y X P).parametricExpectation f (X ω)) β).adjoint (u (X ω)))
        =ᵐ[P] fun ω ↦ ∫ y, (fderiv ℝ (f (X ω) y) β).adjoint (u (X ω))
          ∂(condDistrib Y X P (X ω)) := by
    filter_upwards [hae_d, ae_of_ae_map hX hL₀_slice,
      ae_of_ae_map hX (Measure.ae_ae_of_ae_compProd hbound_cp)] with ω hω_d hω_L₀ hω_bound
    have hf'_int : Integrable (fun y ↦ fderiv ℝ (f (X ω) y) β) (condDistrib Y X P (X ω)) :=
      hω_L₀.mono' ((hf'_meas β).comp_measurable measurable_prodMk_left).aestronglyMeasurable
        (hω_bound.mono fun _ hy ↦ hy β)
    have hadj_int : Integrable (fun y ↦ (fderiv ℝ (f (X ω) y) β).adjoint)
        (condDistrib Y X P (X ω)) := adjCLM.integrable_comp hf'_int
    rw [(hω_d β).fderiv]
    have hcomm1 := adjCLM.integral_comp_comm hf'_int
    change (adjCLM (∫ y, fderiv ℝ (f (X ω) y) β ∂(condDistrib Y X P (X ω)))) (u (X ω)) = _
    rw [← hcomm1]
    exact ((ContinuousLinearMap.apply ℝ E (u (X ω))).integral_comp_comm hadj_int).symm
  have hprod_meas : AEStronglyMeasurable
      (fun z : 𝒳 × 𝒴 ↦ (fderiv ℝ (f z.1 z.2) β).adjoint (u z.1))
      (P.map fun ω ↦ (X ω, Y ω)) := by
    have hadj_m : AEStronglyMeasurable
        (fun z : 𝒳 × 𝒴 ↦ (fderiv ℝ (f z.1 z.2) β).adjoint)
        (P.map fun ω ↦ (X ω, Y ω)) :=
      adjCLM.continuous.comp_aestronglyMeasurable (hf'_meas β).aestronglyMeasurable
    have hu_m : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ u z.1) (P.map fun ω ↦ (X ω, Y ω)) := by
      rw [← Measure.fst_map_prodMk₀ hX hY] at hu_meas
      exact hu_meas.comp_aemeasurable measurable_fst.aemeasurable
    exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hadj_m.prodMk hu_m)
  have hprod_int : Integrable (fun ω ↦ (fderiv ℝ (f (X ω) (Y ω)) β).adjoint (u (X ω))) P := by
    refine (hL₀_int.const_mul (max C 0)).mono' (hprod_meas.comp_aemeasurable hXY) ?_
    filter_upwards [ae_of_ae_map hXY hbound] with ω hω
    calc
      ‖(fderiv ℝ (f (X ω) (Y ω)) β).adjoint (u (X ω))‖
        ≤ ‖(fderiv ℝ (f (X ω) (Y ω)) β).adjoint‖ * ‖u (X ω)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (f (X ω) (Y ω)) β‖ * ‖u (X ω)‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ L₀ (X ω) (Y ω) * max C 0 := mul_le_mul (hω β)
          ((hu_bound (X ω)).trans (le_max_left C 0)) (norm_nonneg _) ((norm_nonneg _).trans (hω β))
      _ = max C 0 * L₀ (X ω) (Y ω) := mul_comm _ _
  rw [integral_congr_ae hae_eq]
  exact integral_condDistrib_comp_eq_integral (h := fun x y ↦ (fderiv ℝ (f x y) β).adjoint (u x))
    hX hY hprod_meas hprod_int

end ProbabilityTheory

end CondDistribAdjointFDeriv

section IntegralCompositionGradient

open MeasureTheory Filter Set
open scoped Gradient RealInnerProductSpace

namespace ProbabilityTheory

/-- **Banach-space chain rule under expectation**: on a finite measure space $(\Omega, P)$, if
$g : F \to G$ is $C^1$ with globally bounded Fréchet derivative $\lVert Dg(u)\rVert \le L_g$ and
$H : \Omega \to E \to F$ satisfies the dominated differentiability bounds, then
$b \mapsto \int g(H(\omega, b))\,\mathrm{d}P(\omega)$ has Fréchet derivative
$\int Dg(H(\omega, \beta)) \circ D_\beta H(\omega, \beta)\,\mathrm{d}P(\omega)$ at $\beta$. -/
theorem hasFDerivAt_integral_comp {Ω E F G : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {P : Measure Ω} [IsFiniteMeasure P]
    {g : F → G} {L_g : ℝ} (hg : ContDiff ℝ 1 g) (hg_bound : ∀ u : F, ‖fderiv ℝ g u‖ ≤ L_g)
    {H : Ω → E → F} {M : Ω → ℝ} {β₀ β : E}
    (hH_meas : ∀ b : E, AEStronglyMeasurable (fun ω ↦ H ω b) P)
    (hH₀_int : Integrable (fun ω ↦ H ω β₀) P)
    (hH'_meas : AEStronglyMeasurable (fun ω ↦ fderiv ℝ (H ω) β) P)
    (hM_int : Integrable M P)
    (hH_diff : ∀ᵐ ω ∂P, Differentiable ℝ (H ω))
    (hH_bound : ∀ᵐ ω ∂P, ∀ b : E, ‖fderiv ℝ (H ω) b‖ ≤ M ω) :
    HasFDerivAt (fun b ↦ ∫ ω, g (H ω b) ∂P)
      (∫ ω, (fderiv ℝ g (H ω β)).comp (fderiv ℝ (H ω) β) ∂P) β := by
  have hLg_nonneg : 0 ≤ L_g := (norm_nonneg _).trans (hg_bound 0)
  have hg_diff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hg_growth : ∀ u : F, ‖g u‖ ≤ ‖g 0‖ + L_g * ‖u‖ := fun u ↦ by
    have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun v _ ↦ hg_diff v)
      (fun v _ ↦ hg_bound v) (mem_univ 0) (mem_univ u)
    rw [sub_zero] at hmvt
    have htri : ‖g u‖ ≤ ‖g u - g 0‖ + ‖g 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (g u - g 0) (g 0)
    linarith
  have hHβ_int : Integrable (fun ω ↦ H ω β) P := by
    refine (hH₀_int.norm.add (hM_int.mul_const ‖β - β₀‖)).mono' (hH_meas β) ?_
    filter_upwards [hH_diff, hH_bound] with ω hω_d hω_b
    have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun b _ ↦ hω_d b)
      (fun b _ ↦ hω_b b) (mem_univ β₀) (mem_univ β)
    have htri : ‖H ω β‖ ≤ ‖H ω β - H ω β₀‖ + ‖H ω β₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (H ω β - H ω β₀) (H ω β₀)
    simp only [Pi.add_apply]
    linarith
  have hgH_int : Integrable (fun ω ↦ g (H ω β)) P :=
    ((integrable_const ‖g 0‖).add (hHβ_int.norm.const_mul L_g)).mono'
      (hg_diff.continuous.comp_aestronglyMeasurable (hH_meas β))
      (ae_of_all _ fun ω ↦ hg_growth (H ω β))
  have hcomp_meas : AEStronglyMeasurable
      (fun ω ↦ (fderiv ℝ g (H ω β)).comp (fderiv ℝ (H ω) β)) P :=
    isBoundedBilinearMap_comp.continuous.comp_aestronglyMeasurable
      (((hg.continuous_fderiv one_ne_zero).comp_aestronglyMeasurable (hH_meas β)).prodMk hH'_meas)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun b ω ↦ (fderiv ℝ g (H ω b)).comp (fderiv ℝ (H ω) b)) (s := univ) Filter.univ_mem
    (Eventually.of_forall fun b ↦ hg_diff.continuous.comp_aestronglyMeasurable (hH_meas b))
    hgH_int hcomp_meas ?_ (hM_int.const_mul L_g) ?_
  · filter_upwards [hH_bound] with ω hω b _
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hg_bound _) (hω b) (norm_nonneg _) hLg_nonneg)
  · filter_upwards [hH_diff] with ω hω b _
    exact (hg_diff (H ω b)).hasFDerivAt.comp b (hω b).hasFDerivAt

/-- **Hilbert-space chain rule for gradients**: if $H : E \to F$ is Fréchet differentiable at
$\beta$ and $g : F \to \mathbb{R}$ is Fréchet differentiable at $H(\beta)$, then $g \circ H$ has
gradient $(D_\beta H(\beta))^\dagger(\nabla g(H(\beta)))$ at $\beta$. -/
theorem hasGradientAt_comp {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {g : F → ℝ} {H : E → F} {β : E}
    (hg : DifferentiableAt ℝ g (H β)) (hH : DifferentiableAt ℝ H β) :
    HasGradientAt (fun b ↦ g (H b)) ((fderiv ℝ H β).adjoint (∇ g (H β))) β := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := hg.hasFDerivAt.comp β hH.hasFDerivAt
  have heq : InnerProductSpace.toDual ℝ E ((fderiv ℝ H β).adjoint (∇ g (H β))) =
      (fderiv ℝ g (H β)).comp (fderiv ℝ H β) := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.comp_apply, ← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  rwa [heq]

/-- Explicit Hilbert-space composition gradient identity:
$\nabla(g \circ H)(\beta) = (D_\beta H(\beta))^\dagger(\nabla g(H(\beta)))$. -/
theorem gradient_comp_eq_adjoint_fderiv_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {g : F → ℝ} {H : E → F} {β : E}
    (hg : DifferentiableAt ℝ g (H β)) (hH : DifferentiableAt ℝ H β) :
    ∇ (fun b ↦ g (H b)) β = (fderiv ℝ H β).adjoint (∇ g (H β)) :=
  (hasGradientAt_comp hg hH).gradient

/-- **Hilbert-space composition gradient under expectation**: on a finite measure space
$(\Omega, P)$, if $g : F \to \mathbb{R}$ is $C^1$ with globally bounded gradient
$\lVert\nabla g(u)\rVert \le L_g$ and $H : \Omega \to E \to F$ satisfies the dominated
differentiability bounds, then $b \mapsto \int g(H(\omega, b))\,\mathrm{d}P(\omega)$ has gradient
$\int (D_\beta H(\omega, \beta))^\dagger(\nabla g(H(\omega, \beta)))\,\mathrm{d}P(\omega)$ at
$\beta$. -/
theorem hasGradientAt_integral_comp {Ω E F : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {P : Measure Ω} [IsFiniteMeasure P]
    {g : F → ℝ} {L_g : ℝ} (hg : ContDiff ℝ 1 g) (hg_bound : ∀ u : F, ‖∇ g u‖ ≤ L_g)
    {H : Ω → E → F} {M : Ω → ℝ} {β₀ β : E}
    (hH_meas : ∀ b : E, AEStronglyMeasurable (fun ω ↦ H ω b) P)
    (hH₀_int : Integrable (fun ω ↦ H ω β₀) P)
    (hH'_meas : AEStronglyMeasurable (fun ω ↦ fderiv ℝ (H ω) β) P)
    (hM_int : Integrable M P)
    (hH_diff : ∀ᵐ ω ∂P, Differentiable ℝ (H ω))
    (hH_bound : ∀ᵐ ω ∂P, ∀ b : E, ‖fderiv ℝ (H ω) b‖ ≤ M ω) :
    HasGradientAt (fun b ↦ ∫ ω, g (H ω b) ∂P)
      (∫ ω, (fderiv ℝ (H ω) β).adjoint (∇ g (H ω β)) ∂P) β := by
  have hg_fderiv_bound : ∀ u : F, ‖fderiv ℝ g u‖ ≤ L_g := fun u ↦ by
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]; exact hg_bound u
  have hLg_nonneg : 0 ≤ L_g := (norm_nonneg _).trans (hg_bound 0)
  have hfderiv := hasFDerivAt_integral_comp hg hg_fderiv_bound hH_meas hH₀_int hH'_meas hM_int
    hH_diff hH_bound
  have hcomp_meas : AEStronglyMeasurable
      (fun ω ↦ (fderiv ℝ g (H ω β)).comp (fderiv ℝ (H ω) β)) P :=
    isBoundedBilinearMap_comp.continuous.comp_aestronglyMeasurable
      (((hg.continuous_fderiv one_ne_zero).comp_aestronglyMeasurable (hH_meas β)).prodMk hH'_meas)
  have hcomp_int : Integrable (fun ω ↦ (fderiv ℝ g (H ω β)).comp (fderiv ℝ (H ω) β)) P :=
    (hM_int.const_mul L_g).mono' hcomp_meas (hH_bound.mono fun _ hω ↦
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hg_fderiv_bound _) (hω β) (norm_nonneg _) hLg_nonneg))
  let dualInvCLM : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hgrad := hfderiv.hasGradientAt
  have hcomm := dualInvCLM.integral_comp_comm hcomp_int
  have hpt : ∀ ω, dualInvCLM ((fderiv ℝ g (H ω β)).comp (fderiv ℝ (H ω) β)) =
      (fderiv ℝ (H ω) β).adjoint (∇ g (H ω β)) := fun ω ↦ by
    apply (InnerProductSpace.toDual ℝ E).injective
    change InnerProductSpace.toDual ℝ E
      ((InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ g (H ω β)).comp (fderiv ℝ (H ω) β))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext v
    rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      ContinuousLinearMap.adjoint_inner_left, ← InnerProductSpace.toDual_apply_apply,
      toDual_gradient]
  have heq : (InnerProductSpace.toDual ℝ E).symm
      (∫ ω, (fderiv ℝ g (H ω β)).comp (fderiv ℝ (H ω) β) ∂P) =
      ∫ ω, (fderiv ℝ (H ω) β).adjoint (∇ g (H ω β)) ∂P := by
    change dualInvCLM (∫ ω, (fderiv ℝ g (H ω β)).comp (fderiv ℝ (H ω) β) ∂P) = _
    rw [← hcomm]
    exact integral_congr_ae (ae_of_all _ hpt)
  rwa [heq] at hgrad

end ProbabilityTheory

end IntegralCompositionGradient

section CondDistribCompositionGradient

open MeasureTheory Filter
open scoped Gradient

namespace ProbabilityTheory

variable {Ω 𝒳 𝒴 E F : Type*} {mΩ : MeasurableSpace Ω}
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {Y : Ω → 𝒴}

/-- **Conditional-Jacobian (stage) composition gradient for `condDistrib`**: between real Hilbert
spaces $E$ and $F$, $b \mapsto \int g(F(X(\omega), b))\,\mathrm{d}P(\omega)$ has gradient
$\int (D_\beta F(X(\omega), \beta))^\dagger(\nabla g(F(X(\omega), \beta)))\,\mathrm{d}P(\omega)$
at $\beta$. -/
theorem hasGradientAt_integral_comp_parametricExpectation_condDistrib_stage
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {g : F → ℝ} {L_g : ℝ} (hg : ContDiff ℝ 1 g) (hg_bound : ∀ u : F, ‖∇ g u‖ ≤ L_g)
    {f : 𝒳 → 𝒴 → E → F} {L₀ : 𝒳 → 𝒴 → ℝ} {β₀ β : E}
    (hf_meas : ∀ b, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 b))
    (hf'_meas : ∀ b, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) b))
    (hf₀_int : Integrable (fun ω ↦ f (X ω) (Y ω) β₀) P)
    (hL₀_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hL₀_int : Integrable (fun ω ↦ L₀ (X ω) (Y ω)) P)
    (hdiff : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), Differentiable ℝ (f z.1 z.2))
    (hbound : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), ∀ b, ‖fderiv ℝ (f z.1 z.2) b‖ ≤ L₀ z.1 z.2) :
    HasGradientAt (fun b ↦ ∫ ω, g ((condDistrib Y X P).parametricExpectation f (X ω) b) ∂P)
      (∫ ω, (fderiv ℝ ((condDistrib Y X P).parametricExpectation f (X ω)) β).adjoint
        (∇ g ((condDistrib Y X P).parametricExpectation f (X ω) β)) ∂P) β := by
  have hXY := hX.prodMk hY
  have hH_meas : ∀ b : E,
      AEStronglyMeasurable (fun ω ↦ (condDistrib Y X P).parametricExpectation f (X ω) b) P :=
    fun b ↦ (Kernel.stronglyMeasurable_parametricExpectation (condDistrib Y X P)
      (hf_meas b)).aestronglyMeasurable.comp_aemeasurable hX
  have hH₀_map := (integrable_map_measure (hf_meas β₀).aestronglyMeasurable hXY).mpr hf₀_int
  have hH₀_int := hH₀_map.integral_condDistrib hX hY
  have hH'_meas := aestronglyMeasurable_fderiv_parametricExpectation_condDistrib hX hY hf_meas
    hf'_meas hf₀_int hL₀_meas hL₀_int hdiff hbound β
  have hM_int := ((integrable_map_measure hL₀_meas hXY).mpr hL₀_int).integral_condDistrib hX hY
  have hae_d := ae_hasFDerivAt_parametricExpectation_condDistrib hX hY hf_meas hf'_meas hf₀_int
    hL₀_meas hL₀_int hdiff hbound
  exact hasGradientAt_integral_comp hg hg_bound hH_meas hH₀_int hH'_meas hM_int
    (hae_d.mono fun _ hω b ↦ (hω b).differentiableAt)
    (ae_norm_fderiv_parametricExpectation_condDistrib_le hX hY hf_meas hf'_meas hf₀_int hL₀_meas
      hL₀_int hdiff hbound)

/-- **Tower-law composition gradient for `condDistrib`**: between real Hilbert spaces $E$ and $F$,
$b \mapsto \int g(F(X(\omega), b))\,\mathrm{d}P(\omega)$ has gradient
$\int (D_\beta f(X(\omega), Y(\omega), \beta))^\dagger(\nabla g(F(X(\omega), \beta)))\,
\mathrm{d}P(\omega)$ at $\beta$. -/
theorem hasGradientAt_integral_comp_parametricExpectation_condDistrib
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {g : F → ℝ} {L_g : ℝ} (hg : ContDiff ℝ 1 g) (hg_bound : ∀ u : F, ‖∇ g u‖ ≤ L_g)
    {f : 𝒳 → 𝒴 → E → F} {L₀ : 𝒳 → 𝒴 → ℝ} {β₀ β : E}
    (hf_meas : ∀ b, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 b))
    (hf'_meas : ∀ b, StronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ fderiv ℝ (f z.1 z.2) b))
    (hf₀_int : Integrable (fun ω ↦ f (X ω) (Y ω) β₀) P)
    (hL₀_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L₀ z.1 z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hL₀_int : Integrable (fun ω ↦ L₀ (X ω) (Y ω)) P)
    (hdiff : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), Differentiable ℝ (f z.1 z.2))
    (hbound : ∀ᵐ z ∂(P.map fun ω ↦ (X ω, Y ω)), ∀ b, ‖fderiv ℝ (f z.1 z.2) b‖ ≤ L₀ z.1 z.2) :
    HasGradientAt (fun b ↦ ∫ ω, g ((condDistrib Y X P).parametricExpectation f (X ω) b) ∂P)
      (∫ ω, (fderiv ℝ (f (X ω) (Y ω)) β).adjoint
        (∇ g ((condDistrib Y X P).parametricExpectation f (X ω) β)) ∂P) β := by
  have hstage := hasGradientAt_integral_comp_parametricExpectation_condDistrib_stage hX hY hg
    hg_bound hf_meas hf'_meas hf₀_int hL₀_meas hL₀_int hdiff hbound (β := β)
  have hgrad_cont : Continuous (∇ g) :=
    (InnerProductSpace.toDual ℝ F).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)
  have hu_meas : AEStronglyMeasurable
      (fun x ↦ ∇ g ((condDistrib Y X P).parametricExpectation f x β)) (P.map X) :=
    hgrad_cont.comp_aestronglyMeasurable
      (Kernel.stronglyMeasurable_parametricExpectation (condDistrib Y X P)
        (hf_meas β)).aestronglyMeasurable
  have heq := integral_adjoint_fderiv_parametricExpectation_condDistrib_apply_eq hX hY hf_meas
    hf'_meas hf₀_int hL₀_meas hL₀_int hdiff hbound hu_meas
    (fun x ↦ hg_bound ((condDistrib Y X P).parametricExpectation f x β)) β
  rwa [heq] at hstage

end ProbabilityTheory

end CondDistribCompositionGradient

section CondDistribFDerivWitnesses

open MeasureTheory Set
open scoped Gradient

namespace ProbabilityTheory

/-- **Positive non-vacuity witness**: there exist a nontrivial real Hilbert space $E$, a
probability space $(\mathbb{R}, P)$, $X, Y : \mathbb{R} \to \mathbb{R}$, a $C^1$ outer loss $g$,
and $(f, L_0, L_1)$ satisfying fiberwise `ProbabilityTheory.HasDominatedLipschitzFDeriv` under
`condDistrib Y X P`, almost-sure $C^1$ smoothness of $\beta \mapsto F(X(\omega), \beta)$, and a
non-vanishing composite gradient at $\beta_0 = 0$. -/
theorem exists_nontrivial_condDistrib_fderiv_witness :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
      (_ : Nontrivial E) (P : Measure ℝ) (_ : IsProbabilityMeasure P)
      (X Y : ℝ → ℝ) (f : ℝ → ℝ → E → ℝ) (L₀ L₁ : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (β₀ : E),
      (∀ᵐ x ∂(P.map X), HasDominatedLipschitzFDeriv (condDistrib Y X P x) (f x) (L₀ x) (L₁ x)) ∧
      (∀ᵐ ω ∂P, ContDiff ℝ 1 ((condDistrib Y X P).parametricExpectation f (X ω))) ∧
      HasGradientAt (fun b ↦ ∫ ω, g ((condDistrib Y X P).parametricExpectation f (X ω) b) ∂P)
        (∫ ω, (fderiv ℝ (f (X ω) (Y ω)) β₀).adjoint
          (∇ g ((condDistrib Y X P).parametricExpectation f (X ω) β₀)) ∂P) β₀ ∧
      ∇ (fun b ↦ ∫ ω, g ((condDistrib Y X P).parametricExpectation f (X ω) b) ∂P) β₀ ≠ 0 := by
  let P : Measure ℝ := Measure.dirac 1
  let f : ℝ → ℝ → ℝ → ℝ := fun _ y β ↦ y * Real.sin β
  let L₀ : ℝ → ℝ → ℝ := fun _ y ↦ |y|
  let g : ℝ → ℝ := Real.sin
  have hderiv : ∀ y β : ℝ, HasDerivAt (fun b : ℝ ↦ y * Real.sin b) (y * Real.cos β) β :=
    fun y β ↦ (Real.hasDerivAt_sin β).const_mul y
  have hf_meas : ∀ β : ℝ, StronglyMeasurable (fun z : ℝ × ℝ ↦ f z.1 z.2 β) := fun β ↦
    (continuous_snd.mul continuous_const).stronglyMeasurable
  have hf'_meas : ∀ β : ℝ, StronglyMeasurable (fun z : ℝ × ℝ ↦ fderiv ℝ (f z.1 z.2) β) :=
    fun β ↦ by
      have hcont : Continuous (fun z : ℝ × ℝ ↦
          (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ))
            (z.2 * Real.cos β)) := by fun_prop
      have heq : (fun z : ℝ × ℝ ↦ fderiv ℝ (f z.1 z.2) β) = fun z : ℝ × ℝ ↦
          (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ))
            (z.2 * Real.cos β) := by
        ext z; rw [(hderiv z.2 β).hasFDerivAt.fderiv]; rfl
      rw [heq]; exact hcont.stronglyMeasurable
  have hf₀_int : Integrable (fun ω : ℝ ↦ f ω ω 0) P := integrable_dirac (by simp [f])
  have hL₀_meas : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ L₀ z.1 z.2)
      (P.map fun ω : ℝ ↦ (ω, ω)) := (continuous_abs.comp continuous_snd).aestronglyMeasurable
  have hL₀_int : Integrable (fun ω : ℝ ↦ L₀ ω ω) P := integrable_dirac (by simp [L₀])
  have hdiff : ∀ᵐ z ∂(P.map fun ω : ℝ ↦ (ω, ω)), Differentiable ℝ (f z.1 z.2) :=
    ae_of_all _ fun z β ↦ (hderiv z.2 β).differentiableAt
  have hbound : ∀ᵐ z ∂(P.map fun ω : ℝ ↦ (ω, ω)), ∀ β, ‖fderiv ℝ (f z.1 z.2) β‖ ≤ L₀ z.1 z.2 :=
    ae_of_all _ fun z β ↦ by
      rw [(hderiv z.2 β).hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton,
        Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg z.2) (Real.abs_cos_le_one β)
  have hlip : ∀ᵐ z ∂(P.map fun ω : ℝ ↦ (ω, ω)),
      ∀ β β', ‖fderiv ℝ (f z.1 z.2) β - fderiv ℝ (f z.1 z.2) β'‖ ≤ L₀ z.1 z.2 * ‖β - β'‖ :=
    ae_of_all _ fun z β β' ↦ by
      rw [(hderiv z.2 β).hasFDerivAt.fderiv, (hderiv z.2 β').hasFDerivAt.fderiv]
      have hsub : ContinuousLinearMap.toSpanSingleton ℝ (z.2 * Real.cos β) -
          ContinuousLinearMap.toSpanSingleton ℝ (z.2 * Real.cos β') =
          ContinuousLinearMap.toSpanSingleton ℝ (z.2 * Real.cos β - z.2 * Real.cos β') := by
        ext; simp only [sub_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_sub]
      have hcos_lip : |Real.cos β - Real.cos β'| ≤ ‖β - β'‖ := by
        have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
          (fun t _ ↦ Real.differentiableAt_cos)
          (fun t _ ↦ by
            rw [Real.deriv_cos, Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one t)
          (mem_univ β') (mem_univ β)
        simpa only [Real.norm_eq_abs, one_mul] using h
      rw [hsub, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left hcos_lip (abs_nonneg z.2)
  have hg_c1 : ContDiff ℝ 1 g := Real.contDiff_sin.of_le le_top
  have hg_bound : ∀ u : ℝ, ‖∇ g u‖ ≤ 1 := fun u ↦ by
    rw [gradient_eq_deriv', Real.deriv_sin, Real.norm_eq_abs]; exact Real.abs_cos_le_one u
  have hH := ae_hasDominatedLipschitzFDeriv_condDistrib (P := P) aemeasurable_id aemeasurable_id
    hf_meas hf'_meas hf₀_int hL₀_meas hL₀_int hL₀_meas hL₀_int hdiff hbound hlip
  have hc1 := ae_contDiff_one_parametricExpectation_condDistrib (P := P) aemeasurable_id
    aemeasurable_id hf_meas hf'_meas hf₀_int hL₀_meas hL₀_int hL₀_meas hL₀_int hdiff hbound hlip
  have hgrad := hasGradientAt_integral_comp_parametricExpectation_condDistrib (P := P)
    aemeasurable_id aemeasurable_id hg_c1 hg_bound hf_meas hf'_meas hf₀_int hL₀_meas hL₀_int
    hdiff hbound (β := (0 : ℝ))
  have hcd_one : condDistrib id id P 1 = Measure.dirac 1 := by
    have hself := condDistrib_self (μ := P) (Y := id) aemeasurable_id
    rw [Measure.map_id] at hself
    by_contra hne
    have h0 : P {x : ℝ | condDistrib id id P x ≠ Kernel.id x} = 0 := hself
    have hmono : P {1} ≤ P {x : ℝ | condDistrib id id P x ≠ Kernel.id x} :=
      measure_mono (singleton_subset_iff.mpr hne)
    rw [h0, Measure.dirac_apply' 1 (measurableSet_singleton 1), indicator_of_mem (mem_singleton 1)]
      at hmono
    exact one_ne_zero (le_antisymm hmono zero_le_one)
  have hobj_eq : (fun b : ℝ ↦ ∫ ω, g ((condDistrib id id P).parametricExpectation f (id ω) b) ∂P) =
      fun b : ℝ ↦ Real.sin (Real.sin b) := by
    ext b
    simp only [P, integral_dirac, id_eq, Kernel.parametricExpectation_apply, hcd_one, f, g, one_mul]
  have hgrad_ne :
      ∇ (fun b : ℝ ↦ ∫ ω, g ((condDistrib id id P).parametricExpectation f (id ω) b) ∂P) 0 ≠ 0 := by
    rw [hobj_eq, gradient_eq_deriv']
    have hd : HasDerivAt (fun b : ℝ ↦ Real.sin (Real.sin b))
        (Real.cos (Real.sin 0) * Real.cos 0) 0 :=
      (Real.hasDerivAt_sin (Real.sin 0)).comp 0 (Real.hasDerivAt_sin 0)
    rw [hd.deriv]
    simp only [Real.sin_zero, Real.cos_zero, mul_one, ne_eq, one_ne_zero, not_false_eq_true]
  exact ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, P, inferInstance,
    id, id, f, L₀, L₀, g, 0, hH, hc1, hgrad, hgrad_ne⟩

/-- **Sharpness / negative witness**: on any probability space $(\Omega, P)$, the quadratic
integrand $(x, y, \beta) \mapsto \beta^2$ fails fiberwise
`ProbabilityTheory.HasDominatedLipschitzFDeriv` under `condDistrib Y X P` for every choice of
majorants $L_0, L_1 : \mathcal{X} \to \mathcal{Y} \to \mathbb{R}$. -/
theorem not_ae_hasDominatedLipschitzFDeriv_condDistrib_sq {Ω 𝒳 𝒴 : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴) (L₀ L₁ : 𝒳 → 𝒴 → ℝ) :
    ¬ (∀ᵐ x ∂(P.map X),
      HasDominatedLipschitzFDeriv (condDistrib Y X P x) (fun _ (β : ℝ) ↦ β ^ 2) (L₀ x) (L₁ x)) := by
  intro hH
  obtain ⟨x, hx⟩ := hH.exists
  exact not_hasDominatedLipschitzFDeriv_sq (condDistrib Y X P x) (L₀ x) (L₁ x) hx

/-- Concrete existential negative witness on $\mathbb{R}$ showing that fiberwise
`ProbabilityTheory.HasDominatedLipschitzFDeriv` under `condDistrib` fails for unbounded-derivative
integrands. -/
theorem exists_not_ae_hasDominatedLipschitzFDeriv_condDistrib :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : Nontrivial E)
      (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X Y : ℝ → ℝ)
      (f : ℝ → ℝ → E → ℝ) (L₀ L₁ : ℝ → ℝ → ℝ),
      ¬ (∀ᵐ x ∂(P.map X),
        HasDominatedLipschitzFDeriv (condDistrib Y X P x) (f x) (L₀ x) (L₁ x)) :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, Measure.dirac 0, inferInstance, id, id,
    fun _ _ β ↦ β ^ 2, fun _ _ ↦ 1, fun _ _ ↦ 2,
    not_ae_hasDominatedLipschitzFDeriv_condDistrib_sq (P := Measure.dirac 0) id id
      (fun _ _ ↦ 1) (fun _ _ ↦ 2)⟩

end ProbabilityTheory

end CondDistribFDerivWitnesses
