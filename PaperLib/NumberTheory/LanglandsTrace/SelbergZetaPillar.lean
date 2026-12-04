module

public import PaperLib.NumberTheory.LanglandsTrace.SelbergScattering

import PaperLib.NumberTheory.LanglandsTrace.SelbergZetaProof
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Selberg Zeta Zero Counting, Iwaniec Scattering Elimination, and Low-Level Spectral Pillar

Under standard Lean axioms, predicates and all-height scattering-zero elimination for cofinite
one-cusp Fuchsian
groups on top of `SelbergScattering`, together with base cases under standard Lean axioms and
sharpness
counterexamples, the canonical Selberg–Hejhal–Iwaniec–Roelcke–Huxley theorem pillar, and
standard consequences.

## Main declarations

- Predicates: `AutomorphicForm.IsSelbergZetaFunction`,
  `AutomorphicForm.HoldsScatteringArgumentPrinciple`,
  `AutomorphicForm.HoldsIwaniecScatteringFormula`, `AutomorphicForm.HoldsHejhalSelbergZetaFormula`.
- Under standard Lean axioms, elimination:
  `AutomorphicForm.polygonalContourIntegral_logDeriv_eq_of_iwaniec`,
  `AutomorphicForm.polygonalContourIntegral_logDeriv_eq_of_iwaniec_of_realDivisor_zero`,
  `AutomorphicForm.spectralCount_eq_of_iwaniec_and_hejhal`,
  `AutomorphicForm.spectralCount_eq_of_iwaniec_and_hejhal_of_neg_one`,
  `AutomorphicForm.spectralCount_eq_of_quarter_lt`,
  `AutomorphicForm.one_sub_smallEigenvalueCount_ne_half_form_of_two_le`,
  `AutomorphicForm.genus_eq_zero_of_oneCuspGaussBonnetVolume_eq_pi_div_three`.
- Base cases (under standard Lean axioms), witnesses, and sharpness:
  `AutomorphicForm.holdsScatteringArgumentPrinciple_div_sub_one`,
  `AutomorphicForm.isSelbergZetaFunction_sub_one`,
  `AutomorphicForm.isCofiniteOneCuspGroup_and_between_SL2Z`,
  `AutomorphicForm.oneCuspGaussBonnetVolume_modular_eq_index_formula`,
  `AutomorphicForm.smallEigenvalueCount_ne_one_of_small_eigenvalue`,
  `AutomorphicForm.quarterMultiplicity_pos_of_quarter_eigenvalue`,
  `AutomorphicForm.not_isSelbergZetaFunction_zero`,
  `AutomorphicForm.not_holdsScatteringArgumentPrinciple_const_one`,
  `AutomorphicForm.not_holdsIwaniecScatteringFormula_const_one`,
  `AutomorphicForm.not_holdsHejhalSelbergZetaFormula_zero_zeta`,
  `AutomorphicForm.not_holdsHejhalSelbergZetaFormula_sq_remainder`,
  `AutomorphicForm.exists_isSelbergZetaFunction`,
  `AutomorphicForm.exists_not_isSelbergZetaFunction`,
  `AutomorphicForm.exists_holdsScatteringArgumentPrinciple`,
  `AutomorphicForm.exists_not_holdsScatteringArgumentPrinciple`.
- Pillar & corollaries: `AutomorphicForm.selberg_iwaniec_hejhal_congruence_oneCusp`,
  `AutomorphicForm.selberg_allHeight_spectralCount_congruence_oneCusp`,
  `AutomorphicForm.selberg_lowLevel_smallEigenvalue_absence`,
  `AutomorphicForm.selberg_lowLevel_spectralCount_of_neg_one`,
  `AutomorphicForm.selberg_modular_group_spectral_decomposition`.

## References

- A. Selberg, J. Indian Math. Soc. 20 (1956), 47–87; D. A. Hejhal, *The Selberg Trace Formula
  for $\mathrm{PSL}(2, \mathbb{R})$, Vol. 2*, LNM 1001, Springer, 1983; H. Iwaniec, *Spectral
  Methods of Automorphic Forms*, 2nd ed., GSM 53, AMS, 2002; W. Roelcke, Sitzungsber. Heidelb.
  Akad. Wiss. (1956), 159–267; M. N. Huxley, Banach Center Publ. 17 (1985), 217–306.
-/

@[expose] public section

namespace AutomorphicForm

open PaperLib.AutomorphicForm

/-! ### 1. standard Lean axioms Canonical Predicates for Selberg Zeta, Iwaniec Scattering, and
Hejhal Counts -/

section CanonicalPredicates
open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology

/-- Predicate that $Z : \mathbb{C} \to \mathbb{C}$ is a globally meromorphic Selberg zeta
function that is not locally identically zero and is analytic and nonvanishing on
$\{\mathrm{Re}(s) > 1\}$. -/
def IsSelbergZetaFunction (Z : ℂ → ℂ) : Prop :=
  Meromorphic Z ∧ (∀ s : ℂ, meromorphicOrderAt Z s ≠ ⊤) ∧
    (∀ s : ℂ, 1 < s.re → AnalyticAt ℂ Z s ∧ Z s ≠ 0)
/-- Defining formula for `AutomorphicForm.IsSelbergZetaFunction`. -/
lemma isSelbergZetaFunction_def (Z : ℂ → ℂ) : IsSelbergZetaFunction Z =
    (Meromorphic Z ∧ (∀ s : ℂ, meromorphicOrderAt Z s ≠ ⊤) ∧
      (∀ s : ℂ, 1 < s.re → AnalyticAt ℂ Z s ∧ Z s ≠ 0)) := rfl
/-- Characterization of `AutomorphicForm.IsSelbergZetaFunction`. -/
@[simp, grind =] theorem isSelbergZetaFunction_iff (Z : ℂ → ℂ) : IsSelbergZetaFunction Z ↔
    Meromorphic Z ∧ (∀ s : ℂ, meromorphicOrderAt Z s ≠ ⊤) ∧
      (∀ s : ℂ, 1 < s.re → AnalyticAt ℂ Z s ∧ Z s ≠ 0) := Iff.rfl
/-- A Selberg zeta function $Z$ is meromorphic on $\mathbb{C}$. -/
theorem IsSelbergZetaFunction.meromorphic {Z : ℂ → ℂ} (hZ : IsSelbergZetaFunction Z) :
    Meromorphic Z := hZ.1
/-- A Selberg zeta function $Z$ has finite meromorphic order at every point. -/
theorem IsSelbergZetaFunction.meromorphicOrderAt_ne_top {Z : ℂ → ℂ}
    (hZ : IsSelbergZetaFunction Z) (s : ℂ) : meromorphicOrderAt Z s ≠ ⊤ := hZ.2.1 s
/-- On $\{\mathrm{Re}(s) > 1\}$, a Selberg zeta function $Z$ is analytic and nonvanishing. -/
theorem IsSelbergZetaFunction.analyticAt_and_ne_zero_of_one_lt_re {Z : ℂ → ℂ}
    (hZ : IsSelbergZetaFunction Z) {s : ℂ} (hs : 1 < s.re) :
    AnalyticAt ℂ Z s ∧ Z s ≠ 0 := hZ.2.2 s hs

/-- Half-rectangle argument-principle identity for an Eisenstein scattering determinant $\varphi$
along $\partial P(A, T)$. -/
def HoldsScatteringArgumentPrinciple (φ : ℂ → ℂ) : Prop :=
  ∀ A T : ℝ, 1 < A → A < 3 / 2 → 0 < T → IsRegularNonvanishingOn φ (halfRectBoundary A T) →
    (1 / (4 * (Real.pi : ℂ) * I)) * polygonalContourIntegral (logDeriv φ) A T =
      (scatteringZeroCountInStrip φ A T : ℂ) - 1 / 2 + (realScatteringDivisor φ A : ℂ) / 2 +
        (1 / (4 * (Real.pi : ℂ))) * ∫ t : ℝ in (-T)..T, logDeriv φ ((1 / 2 : ℂ) + (t : ℂ) * I)
/-- Defining formula for `AutomorphicForm.HoldsScatteringArgumentPrinciple`. -/
lemma holdsScatteringArgumentPrinciple_def (φ : ℂ → ℂ) : HoldsScatteringArgumentPrinciple φ =
    (∀ A T : ℝ, 1 < A → A < 3 / 2 → 0 < T → IsRegularNonvanishingOn φ (halfRectBoundary A T) →
      (1 / (4 * (Real.pi : ℂ) * I)) * polygonalContourIntegral (logDeriv φ) A T =
        (scatteringZeroCountInStrip φ A T : ℂ) - 1 / 2 + (realScatteringDivisor φ A : ℂ) / 2 +
          (1 / (4 * (Real.pi : ℂ))) *
            ∫ t : ℝ in (-T)..T, logDeriv φ ((1 / 2 : ℂ) + (t : ℂ) * I)) := rfl
/-- Characterization of `AutomorphicForm.HoldsScatteringArgumentPrinciple`. -/
@[simp, grind =] theorem holdsScatteringArgumentPrinciple_iff (φ : ℂ → ℂ) :
    HoldsScatteringArgumentPrinciple φ ↔
      ∀ A T : ℝ, 1 < A → A < 3 / 2 → 0 < T → IsRegularNonvanishingOn φ (halfRectBoundary A T) →
        (1 / (4 * (Real.pi : ℂ) * I)) * polygonalContourIntegral (logDeriv φ) A T =
          (scatteringZeroCountInStrip φ A T : ℂ) - 1 / 2 + (realScatteringDivisor φ A : ℂ) / 2 +
            (1 / (4 * (Real.pi : ℂ))) *
              ∫ t : ℝ in (-T)..T, logDeriv φ ((1 / 2 : ℂ) + (t : ℂ) * I) := Iff.rfl

/-- Canonical predicate for Iwaniec's Eisenstein scattering determinant formula on
$\Gamma \le \mathrm{GL}_2(\mathbb{R})$: $\varphi$ is an Eisenstein scattering determinant with
absolutely convergent Gamma-weighted bottom-row Dirichlet series on $\{\mathrm{Re}(s) > 1\}$,
functional equation $\varphi(z)\varphi(1 - z) = 1$ away from zeros and poles, and
`HoldsScatteringArgumentPrinciple φ`. -/
def HoldsIwaniecScatteringFormula (Γ : Subgroup (GL (Fin 2) ℝ)) (φ : ℂ → ℂ) : Prop :=
  IsEisensteinScatteringDet φ ∧
    (∀ s : ℂ, 1 < s.re →
      Summable (fun c : {x : ℝ // 0 < x ∧ bottomRowCount Γ x ≠ 0} ↦
        ‖bottomRowDirichletTerm Γ s c‖) ∧
      φ s = (Real.sqrt Real.pi : ℂ) * (Complex.Gamma (s - 1 / 2) / Complex.Gamma s) *
        bottomRowDirichletSeries Γ s) ∧
    (∀ z : ℂ, meromorphicOrderAt φ z = 0 → meromorphicOrderAt φ (1 - z) = 0 →
      φ z * φ (1 - z) = 1) ∧ HoldsScatteringArgumentPrinciple φ
/-- Defining formula for `AutomorphicForm.HoldsIwaniecScatteringFormula`. -/
lemma holdsIwaniecScatteringFormula_def (Γ : Subgroup (GL (Fin 2) ℝ)) (φ : ℂ → ℂ) :
    HoldsIwaniecScatteringFormula Γ φ = (IsEisensteinScatteringDet φ ∧
      (∀ s : ℂ, 1 < s.re →
        Summable (fun c : {x : ℝ // 0 < x ∧ bottomRowCount Γ x ≠ 0} ↦
          ‖bottomRowDirichletTerm Γ s c‖) ∧
        φ s = (Real.sqrt Real.pi : ℂ) * (Complex.Gamma (s - 1 / 2) / Complex.Gamma s) *
          bottomRowDirichletSeries Γ s) ∧
      (∀ z : ℂ, meromorphicOrderAt φ z = 0 → meromorphicOrderAt φ (1 - z) = 0 →
        φ z * φ (1 - z) = 1) ∧ HoldsScatteringArgumentPrinciple φ) := rfl
/-- Characterization of `AutomorphicForm.HoldsIwaniecScatteringFormula`. -/
@[simp, grind =] theorem holdsIwaniecScatteringFormula_iff
    (Γ : Subgroup (GL (Fin 2) ℝ)) (φ : ℂ → ℂ) :
    HoldsIwaniecScatteringFormula Γ φ ↔ IsEisensteinScatteringDet φ ∧
      (∀ s : ℂ, 1 < s.re →
        Summable (fun c : {x : ℝ // 0 < x ∧ bottomRowCount Γ x ≠ 0} ↦
          ‖bottomRowDirichletTerm Γ s c‖) ∧
        φ s = (Real.sqrt Real.pi : ℂ) * (Complex.Gamma (s - 1 / 2) / Complex.Gamma s) *
          bottomRowDirichletSeries Γ s) ∧
      (∀ z : ℂ, meromorphicOrderAt φ z = 0 → meromorphicOrderAt φ (1 - z) = 0 →
        φ z * φ (1 - z) = 1) ∧ HoldsScatteringArgumentPrinciple φ := Iff.rfl
/-- Under `HoldsIwaniecScatteringFormula Γ φ`, $\varphi$ is an Eisenstein scattering determinant. -/
theorem HoldsIwaniecScatteringFormula.isEisensteinScatteringDet
    {Γ : Subgroup (GL (Fin 2) ℝ)} {φ : ℂ → ℂ} (h : HoldsIwaniecScatteringFormula Γ φ) :
    IsEisensteinScatteringDet φ := h.1
/-- Under `HoldsIwaniecScatteringFormula Γ φ`, the bottom-row Dirichlet series converges absolutely
and represents $\varphi(s)$ for $\mathrm{Re}(s) > 1$. -/
theorem HoldsIwaniecScatteringFormula.dirichlet_rep
    {Γ : Subgroup (GL (Fin 2) ℝ)} {φ : ℂ → ℂ} (h : HoldsIwaniecScatteringFormula Γ φ)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun c : {x : ℝ // 0 < x ∧ bottomRowCount Γ x ≠ 0} ↦
      ‖bottomRowDirichletTerm Γ s c‖) ∧
      φ s = (Real.sqrt Real.pi : ℂ) * (Complex.Gamma (s - 1 / 2) / Complex.Gamma s) *
        bottomRowDirichletSeries Γ s := h.2.1 s hs
/-- Under `HoldsIwaniecScatteringFormula Γ φ`, $\varphi(z)\varphi(1 - z) = 1$ away from zeros and
poles. -/
theorem HoldsIwaniecScatteringFormula.functional_eq
    {Γ : Subgroup (GL (Fin 2) ℝ)} {φ : ℂ → ℂ} (h : HoldsIwaniecScatteringFormula Γ φ)
    {z : ℂ} (hz1 : meromorphicOrderAt φ z = 0) (hz2 : meromorphicOrderAt φ (1 - z) = 0) :
    φ z * φ (1 - z) = 1 := h.2.2.1 z hz1 hz2
/-- Under `HoldsIwaniecScatteringFormula Γ φ`, $\varphi$ satisfies the half-rectangle argument
principle. -/
theorem HoldsIwaniecScatteringFormula.argumentPrinciple
    {Γ : Subgroup (GL (Fin 2) ℝ)} {φ : ℂ → ℂ} (h : HoldsIwaniecScatteringFormula Γ φ) :
    HoldsScatteringArgumentPrinciple φ := h.2.2.2

/-- Canonical predicate for Hejhal's Selberg zeta zero-counting decomposition and remainder bounds
for signature $(g; m_1, \dots, m_\ell)$, eigenvalue sequence $\lambda$, scattering determinant
$\varphi$, Selberg zeta function $Z$, and right-continuous remainder $R_1$. -/
def HoldsHejhalSelbergZetaFormula (g : ℕ) (ellipticOrders : List ℕ) (lam : ℕ → ℝ)
    (φ Z : ℂ → ℂ) (R₁ : ℝ → ℝ) : Prop :=
  IsSelbergZetaFunction Z ∧ meromorphicOrderAt Z 1 = (1 : ℤ) ∧
    (∀ s : ℂ, -1 / 2 < s.re → s.re < 0 → AnalyticAt ℂ Z s ∧ (φ (1 - s) ≠ 0 → Z s ≠ 0)) ∧
    (∀ T : ℝ, 0 < T → ContinuousWithinAt R₁ (Ioi T) T) ∧
    (∀ A T : ℝ, 1 < A → A < 3 / 2 → 0 < T → IsRegularNonvanishingOn Z (symmRectBoundary A T) →
      (R₁ T : ℂ) = (1 / (2 * (Real.pi : ℂ) * I)) * polygonalContourIntegral (logDeriv Z) A T) ∧
    (∀ A T : ℝ, 1 < A → A < 3 / 2 → 0 < T → IsRegularNonvanishingOn Z (symmRectBoundary A T) →
      IsRegularNonvanishingOn φ (halfRectBoundary A T) →
      (spectralCount lam T : ℂ) + (scatteringZeroCountInStrip φ A T : ℂ) =
        1 + ((1 - (φ (1 / 2)).re : ℝ) : ℂ) / 4 - (g : ℂ) - (smallEigenvalueCount lam : ℂ) -
          (quarterMultiplicity lam : ℂ) - (realScatteringDivisor φ A : ℂ) / 2 + (R₁ T : ℂ) +
          (1 / (4 * (Real.pi : ℂ) * I)) * polygonalContourIntegral (logDeriv φ) A T -
          (1 / (4 * (Real.pi : ℂ) * I)) *
            polygonalContourIntegral (selbergCFunction g ellipticOrders) A T) ∧
    (∀ T : ℝ, IntervalIntegrable R₁ volume 0 T) ∧
    R₁ =O[atTop] (fun T : ℝ ↦ T / Real.log T) ∧
    (fun T : ℝ ↦ ∫ t : ℝ in (0 : ℝ)..T, R₁ t) =O[atTop] (fun T : ℝ ↦ T / (Real.log T) ^ 2)
/-- Defining formula for `AutomorphicForm.HoldsHejhalSelbergZetaFormula`. -/
lemma holdsHejhalSelbergZetaFormula_def (g : ℕ) (ellipticOrders : List ℕ) (lam : ℕ → ℝ)
    (φ Z : ℂ → ℂ) (R₁ : ℝ → ℝ) :
    HoldsHejhalSelbergZetaFormula g ellipticOrders lam φ Z R₁ =
      (IsSelbergZetaFunction Z ∧ meromorphicOrderAt Z 1 = (1 : ℤ) ∧
        (∀ s : ℂ, -1 / 2 < s.re → s.re < 0 → AnalyticAt ℂ Z s ∧ (φ (1 - s) ≠ 0 → Z s ≠ 0)) ∧
        (∀ T : ℝ, 0 < T → ContinuousWithinAt R₁ (Ioi T) T) ∧
        (∀ A T : ℝ, 1 < A → A < 3 / 2 → 0 < T → IsRegularNonvanishingOn Z (symmRectBoundary A T) →
          (R₁ T : ℂ) =
            (1 / (2 * (Real.pi : ℂ) * I)) * polygonalContourIntegral (logDeriv Z) A T) ∧
        (∀ A T : ℝ, 1 < A → A < 3 / 2 → 0 < T → IsRegularNonvanishingOn Z (symmRectBoundary A T) →
          IsRegularNonvanishingOn φ (halfRectBoundary A T) →
          (spectralCount lam T : ℂ) + (scatteringZeroCountInStrip φ A T : ℂ) =
            1 + ((1 - (φ (1 / 2)).re : ℝ) : ℂ) / 4 - (g : ℂ) - (smallEigenvalueCount lam : ℂ) -
              (quarterMultiplicity lam : ℂ) - (realScatteringDivisor φ A : ℂ) / 2 + (R₁ T : ℂ) +
              (1 / (4 * (Real.pi : ℂ) * I)) * polygonalContourIntegral (logDeriv φ) A T -
              (1 / (4 * (Real.pi : ℂ) * I)) *
                polygonalContourIntegral (selbergCFunction g ellipticOrders) A T) ∧
        (∀ T : ℝ, IntervalIntegrable R₁ volume 0 T) ∧
        R₁ =O[atTop] (fun T : ℝ ↦ T / Real.log T) ∧
        (fun T : ℝ ↦ ∫ t : ℝ in (0 : ℝ)..T, R₁ t) =O[atTop]
          (fun T : ℝ ↦ T / (Real.log T) ^ 2)) := rfl
/-- Characterization of `AutomorphicForm.HoldsHejhalSelbergZetaFormula`. -/
@[simp, grind =] theorem holdsHejhalSelbergZetaFormula_iff
    (g : ℕ) (ellipticOrders : List ℕ) (lam : ℕ → ℝ) (φ Z : ℂ → ℂ) (R₁ : ℝ → ℝ) :
    HoldsHejhalSelbergZetaFormula g ellipticOrders lam φ Z R₁ ↔
      IsSelbergZetaFunction Z ∧ meromorphicOrderAt Z 1 = (1 : ℤ) ∧
        (∀ s : ℂ, -1 / 2 < s.re → s.re < 0 → AnalyticAt ℂ Z s ∧ (φ (1 - s) ≠ 0 → Z s ≠ 0)) ∧
        (∀ T : ℝ, 0 < T → ContinuousWithinAt R₁ (Ioi T) T) ∧
        (∀ A T : ℝ, 1 < A → A < 3 / 2 → 0 < T → IsRegularNonvanishingOn Z (symmRectBoundary A T) →
          (R₁ T : ℂ) =
            (1 / (2 * (Real.pi : ℂ) * I)) * polygonalContourIntegral (logDeriv Z) A T) ∧
        (∀ A T : ℝ, 1 < A → A < 3 / 2 → 0 < T → IsRegularNonvanishingOn Z (symmRectBoundary A T) →
          IsRegularNonvanishingOn φ (halfRectBoundary A T) →
          (spectralCount lam T : ℂ) + (scatteringZeroCountInStrip φ A T : ℂ) =
            1 + ((1 - (φ (1 / 2)).re : ℝ) : ℂ) / 4 - (g : ℂ) - (smallEigenvalueCount lam : ℂ) -
              (quarterMultiplicity lam : ℂ) - (realScatteringDivisor φ A : ℂ) / 2 + (R₁ T : ℂ) +
              (1 / (4 * (Real.pi : ℂ) * I)) * polygonalContourIntegral (logDeriv φ) A T -
              (1 / (4 * (Real.pi : ℂ) * I)) *
                polygonalContourIntegral (selbergCFunction g ellipticOrders) A T) ∧
        (∀ T : ℝ, IntervalIntegrable R₁ volume 0 T) ∧
        R₁ =O[atTop] (fun T : ℝ ↦ T / Real.log T) ∧
        (fun T : ℝ ↦ ∫ t : ℝ in (0 : ℝ)..T, R₁ t) =O[atTop]
          (fun T : ℝ ↦ T / (Real.log T) ^ 2) := Iff.rfl
/-- Under `HoldsHejhalSelbergZetaFormula`, $Z$ satisfies `IsSelbergZetaFunction Z`. -/
theorem HoldsHejhalSelbergZetaFormula.isSelbergZetaFunction
    {g ellipticOrders lam φ Z R₁} (h : HoldsHejhalSelbergZetaFormula g ellipticOrders lam φ Z R₁) :
    IsSelbergZetaFunction Z := h.1
/-- Under `HoldsHejhalSelbergZetaFormula`, $Z$ is analytic on $\{-1/2 < \mathrm{Re}(s) < 0\}$
and nonvanishing wherever $\varphi(1 - s) \ne 0$. -/
theorem HoldsHejhalSelbergZetaFormula.leftStrip_analyticAt_and_ne_zero
    {g ellipticOrders lam φ Z R₁} (h : HoldsHejhalSelbergZetaFormula g ellipticOrders lam φ Z R₁)
    {s : ℂ} (hs1 : -1 / 2 < s.re) (hs2 : s.re < 0) :
    AnalyticAt ℂ Z s ∧ (φ (1 - s) ≠ 0 → Z s ≠ 0) := h.2.2.1 s hs1 hs2
/-- Under `HoldsHejhalSelbergZetaFormula`, $R_1$ is right-continuous at every $T > 0$. -/
theorem HoldsHejhalSelbergZetaFormula.continuousWithinAt_remainder
    {g ellipticOrders lam φ Z R₁} (h : HoldsHejhalSelbergZetaFormula g ellipticOrders lam φ Z R₁)
    {T : ℝ} (hT : 0 < T) : ContinuousWithinAt R₁ (Ioi T) T := h.2.2.2.1 T hT
/-- Under `HoldsHejhalSelbergZetaFormula`, Hejhal's boundary-regular zero-count identity holds. -/
theorem HoldsHejhalSelbergZetaFormula.zeroCount_eq
    {g ellipticOrders lam φ Z R₁} (h : HoldsHejhalSelbergZetaFormula g ellipticOrders lam φ Z R₁)
    {A T : ℝ} (hA1 : 1 < A) (hA32 : A < 3 / 2) (hT : 0 < T)
    (hregZ : IsRegularNonvanishingOn Z (symmRectBoundary A T))
    (hregφ : IsRegularNonvanishingOn φ (halfRectBoundary A T)) :
    (spectralCount lam T : ℂ) + (scatteringZeroCountInStrip φ A T : ℂ) =
      1 + ((1 - (φ (1 / 2)).re : ℝ) : ℂ) / 4 - (g : ℂ) - (smallEigenvalueCount lam : ℂ) -
        (quarterMultiplicity lam : ℂ) - (realScatteringDivisor φ A : ℂ) / 2 + (R₁ T : ℂ) +
        (1 / (4 * (Real.pi : ℂ) * I)) * polygonalContourIntegral (logDeriv φ) A T -
        (1 / (4 * (Real.pi : ℂ) * I)) *
          polygonalContourIntegral (selbergCFunction g ellipticOrders) A T :=
  h.2.2.2.2.2.1 A T hA1 hA32 hT hregZ hregφ
/-- Under `HoldsHejhalSelbergZetaFormula`, $R_1(T) = O(T / \log T)$ as $T \to +\infty$. -/
theorem HoldsHejhalSelbergZetaFormula.remainder_isBigO
    {g ellipticOrders lam φ Z R₁} (h : HoldsHejhalSelbergZetaFormula g ellipticOrders lam φ Z R₁) :
    R₁ =O[atTop] (fun T : ℝ ↦ T / Real.log T) := h.2.2.2.2.2.2.2.1

end CanonicalPredicates

/-! ### 2. standard Lean axioms All-Height Scattering-Zero Elimination and Specializations -/

section ScatteringZeroElimination
open Complex Filter MeasureTheory Set
open scoped Topology

/-- Under `HoldsIwaniecScatteringFormula Γ φ` and nonvanishing of $\varphi$ on
$\{\mathrm{Re}(s) > 1\}$, the strip scattering zero count in `HoldsScatteringArgumentPrinciple`
collapses to the full upper-half-plane count `scatteringZeroCount φ T`. -/
theorem polygonalContourIntegral_logDeriv_eq_of_iwaniec
    {Γ : Subgroup (GL (Fin 2) ℝ)} {φ : ℂ → ℂ} (hIw : HoldsIwaniecScatteringFormula Γ φ)
    {A T : ℝ} (hA1 : 1 < A) (hA32 : A < 3 / 2) (hT : 0 < T)
    (hnz : ∀ s : ℂ, 1 < s.re → φ s ≠ 0)
    (hreg : IsRegularNonvanishingOn φ (halfRectBoundary A T)) :
    (1 / (4 * (Real.pi : ℂ) * I)) * polygonalContourIntegral (logDeriv φ) A T =
      (scatteringZeroCount φ T : ℂ) - 1 / 2 + (realScatteringDivisor φ A : ℂ) / 2 +
        (1 / (4 * (Real.pi : ℂ))) *
          ∫ t : ℝ in (-T)..T, logDeriv φ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  have hap := hIw.argumentPrinciple A T hA1 hA32 hT hreg
  have hQ := hIw.isEisensteinScatteringDet.scatteringZeroCountInStrip_eq
    (fun z hz1 hz2 ↦ hIw.functional_eq hz1 hz2) hnz hA1 T
  rwa [hQ] at hap

/-- When $\varphi$ additionally has no zeros or poles on $(1 / 2, A) \setminus \{1\}$, the real
scattering divisor drops out of `polygonalContourIntegral_logDeriv_eq_of_iwaniec`. -/
theorem polygonalContourIntegral_logDeriv_eq_of_iwaniec_of_realDivisor_zero
    {Γ : Subgroup (GL (Fin 2) ℝ)} {φ : ℂ → ℂ} (hIw : HoldsIwaniecScatteringFormula Γ φ)
    {A T : ℝ} (hA1 : 1 < A) (hA32 : A < 3 / 2) (hT : 0 < T)
    (hnz : ∀ s : ℂ, 1 < s.re → φ s ≠ 0)
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < A → x ≠ 1 → meromorphicOrderAt φ (x : ℂ) = 0)
    (hreg : IsRegularNonvanishingOn φ (halfRectBoundary A T)) :
    (1 / (4 * (Real.pi : ℂ) * I)) * polygonalContourIntegral (logDeriv φ) A T =
      (scatteringZeroCount φ T : ℂ) - 1 / 2 +
        (1 / (4 * (Real.pi : ℂ))) *
          ∫ t : ℝ in (-T)..T, logDeriv φ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  rw [polygonalContourIntegral_logDeriv_eq_of_iwaniec hIw hA1 hA32 hT hnz hreg,
    realScatteringDivisor_eq_zero φ hreal]
  simp

private lemma continuous_symm_intervalIntegral {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous fun u : ℝ ↦ ∫ t : ℝ in (-u)..u, f t := by
  have hprim : Continuous fun x : ℝ ↦ ∫ t : ℝ in (0 : ℝ)..x, f t :=
    intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable a b) 0
  rw [show (fun u : ℝ ↦ ∫ t : ℝ in (-u)..u, f t) =
      fun u : ℝ ↦ (∫ t : ℝ in (0 : ℝ)..u, f t) - (∫ t : ℝ in (0 : ℝ)..(-u), f t) by
    ext u
    have hadj := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable (-u) 0) (hf.intervalIntegrable 0 u)).symm
    rw [intervalIntegral.integral_symm 0 (-u)] at hadj; linear_combination hadj]
  exact hprim.sub (hprim.comp continuous_neg)

private lemma exists_boundaryRegular_ordinate_near {g : ℕ} {ellipticOrders : List ℕ}
    {lam : ℕ → ℝ} {φ Z : ℂ → ℂ} {R₁ : ℝ → ℝ} (hφ : IsEisensteinScatteringDet φ)
    (hHej : HoldsHejhalSelbergZetaFormula g ellipticOrders lam φ Z R₁)
    {A T : ℝ} (hA1 : 1 < A) (hA32 : A < 3 / 2) (hT : 0 < T)
    (hφA : ∀ y : ℝ, φ ((A : ℂ) + (y : ℂ) * I) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo T (T + ε),
      IsRegularNonvanishingOn Z (symmRectBoundary A t) ∧
      IsRegularNonvanishingOn φ (halfRectBoundary A t) := by
  have hZ := hHej.isSelbergZetaFunction
  let K : Set ℂ := Icc (1 - A) A ×ℂ Icc (-(T + 1)) (T + 1)
  have hZK : MeromorphicOn Z K := fun z _ ↦ hZ.meromorphic z
  have hPK : MeromorphicOn φ K := fun z _ ↦ hφ.meromorphic z
  let S : Set ℂ := {z : ℂ | (AnalyticAt ℂ Z z ∧ Z z ≠ 0) ∧ (AnalyticAt ℂ φ z ∧ φ z ≠ 0)}
  have hSK : S ∈ codiscreteWithin K := by
    filter_upwards [hZK.analyticAt_mem_codiscreteWithin,
      hZK.eventually_codiscreteWithin_apply_ne_zero (fun z _ ↦ hZ.meromorphicOrderAt_ne_top z),
      hPK.analyticAt_mem_codiscreteWithin,
      hPK.eventually_codiscreteWithin_apply_ne_zero (fun z _ ↦ hφ.meromorphicOrderAt_ne_top z)]
      with z h1 h2 h3 h4; exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hfin : (K \ S).Finite :=
    (isCompact_Icc.reProdIm isCompact_Icc).finite_sdiff_of_mem_codiscreteWithin hSK
  let badY : Finset ℝ := (hfin.image fun z : ℂ ↦ |z.im|).toFinset.filter (fun y : ℝ ↦ T < y)
  obtain ⟨ε, hε_pos, hε_le1, hε_sep⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ y ∈ badY, T + ε ≤ y := by
    by_cases hne : badY.Nonempty
    · let m := badY.min' hne
      have hm : T < m := (Finset.mem_filter.mp (badY.min'_mem hne)).2
      exact ⟨min 1 ((m - T) / 2), lt_min zero_lt_one (by linarith), min_le_left _ _,
        fun y hy ↦ by linarith [badY.min'_le y hy, min_le_right 1 ((m - T) / 2)]⟩
    · exact ⟨1, zero_lt_one, le_rfl, fun y hy ↦ False.elim (hne ⟨y, hy⟩)⟩
  refine ⟨ε, hε_pos, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith [ht.1]
  have hno_bad (z : ℂ) (hzre : z.re ∈ Icc (1 - A) A) (hzim : |z.im| = t) : z ∈ S := by
    by_contra hzS
    have hy_mem : t ∈ badY := by
      rw [← hzim]; exact Finset.mem_filter.mpr
        ⟨(hfin.image _).mem_toFinset.mpr ⟨z, ⟨⟨hzre, abs_le.mp (by linarith [ht.2, hε_le1])⟩, hzS⟩,
          rfl⟩, by rw [hzim]; exact ht.1⟩
    linarith [hε_sep t hy_mem, ht.2]
  refine ⟨(isRegularNonvanishingOn_iff _ _).mpr fun s hs ↦ ?_,
    (isRegularNonvanishingOn_iff _ _).mpr fun s hs ↦ ?_⟩
  · rcases mem_symmRectBoundary_iff.mp hs with ⟨hre, h1 | h2⟩ | ⟨hleft | hright, _⟩
    · exact (hno_bad s hre (by rw [h1, abs_neg, abs_of_pos ht_pos])).1
    · exact (hno_bad s hre (by rw [h2, abs_of_pos ht_pos])).1
    · have hstrip := hHej.leftStrip_analyticAt_and_ne_zero (s := s) (by linarith) (by linarith)
      refine ⟨hstrip.1, hstrip.2 ?_⟩
      rw [show 1 - s = (A : ℂ) + ((-s.im : ℝ) : ℂ) * I by apply Complex.ext <;> simp [hleft]]
      exact hφA (-s.im)
    · exact hZ.analyticAt_and_ne_zero_of_one_lt_re (by linarith)
  · rcases mem_halfRectBoundary_iff.mp hs with ⟨hre, h1 | h2⟩ | ⟨hhalf | hright, _⟩
    · exact (hno_bad s ⟨by linarith [hre.1], hre.2⟩ (by rw [h1, abs_neg, abs_of_pos ht_pos])).2
    · exact (hno_bad s ⟨by linarith [hre.1], hre.2⟩ (by rw [h2, abs_of_pos ht_pos])).2
    · rw [show s = (1 / 2 : ℂ) + (s.im : ℂ) * I by apply Complex.ext <;> simp [hhalf]]
      exact ⟨(hφ.criticalLine s.im).1, hφ.criticalLine_ne_zero s.im⟩
    · rw [show s = (A : ℂ) + (s.im : ℂ) * I by apply Complex.ext <;> simp [hright]]
      exact ⟨hφ.analyticAt_of_one_lt_re (by simp; linarith), hφA s.im⟩

/-- **standard Lean axioms All-Height Scattering-Zero Elimination**: combining Iwaniec's
scattering formula
and Hejhal's Selberg zeta zero-counting formula cancels `scatteringZeroCountInStrip φ A T`,
`realScatteringDivisor φ A`, and `polygonalContourIntegral (logDeriv φ) A T`, and extends from
boundary-regular ordinates to **every** height $T > 0$ by right-continuity. -/
theorem spectralCount_eq_of_iwaniec_and_hejhal
    {Γ : Subgroup (GL (Fin 2) ℝ)} {g : ℕ} {ellipticOrders : List ℕ} {lam : ℕ → ℝ}
    {φ Z : ℂ → ℂ} {R₁ : ℝ → ℝ} (hlam : IsLaplaceEigenvalueSeq lam)
    (hIw : HoldsIwaniecScatteringFormula Γ φ)
    (hHej : HoldsHejhalSelbergZetaFormula g ellipticOrders lam φ Z R₁)
    {A T : ℝ} (hA1 : 1 < A) (hA32 : A < 3 / 2) (hT : 0 < T)
    (hφA : ∀ y : ℝ, φ ((A : ℂ) + (y : ℂ) * I) ≠ 0) :
    (spectralCount lam T : ℂ) =
      1 / 2 + ((1 - (φ (1 / 2)).re : ℝ) : ℂ) / 4 - (g : ℂ) - (smallEigenvalueCount lam : ℂ) -
        (quarterMultiplicity lam : ℂ) + (R₁ T : ℂ) +
        (1 / (4 * (Real.pi : ℂ))) *
          (∫ t : ℝ in (-T)..T, logDeriv φ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
        (1 / (4 * (Real.pi : ℂ) * I)) *
          polygonalContourIntegral (selbergCFunction g ellipticOrders) A T := by
  have hφ := hIw.isEisensteinScatteringDet
  obtain ⟨ε, hε_pos, hreg_near⟩ := exists_boundaryRegular_ordinate_near hφ hHej hA1 hA32 hT hφA
  let rhs : ℝ → ℂ := fun u ↦
    1 / 2 + ((1 - (φ (1 / 2)).re : ℝ) : ℂ) / 4 - (g : ℂ) - (smallEigenvalueCount lam : ℂ) -
      (quarterMultiplicity lam : ℂ) + (R₁ u : ℂ) +
      (1 / (4 * (Real.pi : ℂ))) *
        (∫ t : ℝ in (-u)..u, logDeriv φ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
      (1 / (4 * (Real.pi : ℂ) * I)) *
        polygonalContourIntegral (selbergCFunction g ellipticOrders) A u
  have heq_on : ∀ u ∈ Ioo T (T + ε), (spectralCount lam u : ℂ) = rhs u := fun u hu ↦ by
    obtain ⟨hregZ, hregφ⟩ := hreg_near u hu
    have hsum := hHej.zeroCount_eq hA1 hA32 (by linarith [hu.1]) hregZ hregφ
    have hint := hIw.argumentPrinciple A u hA1 hA32 (by linarith [hu.1]) hregφ
    dsimp only [rhs]; linear_combination hsum + hint
  have hContCrit : Continuous fun y : ℝ ↦ logDeriv φ ((1 / 2 : ℂ) + (y : ℂ) * I) := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    have hAnLog : AnalyticAt ℂ (logDeriv φ) ((1 / 2 : ℂ) + (y : ℂ) * I) := by
      rw [show logDeriv φ = fun z ↦ deriv φ z / φ z from funext fun _ ↦ logDeriv_apply _ _]
      exact (hφ.criticalLine y).1.deriv.div (hφ.criticalLine y).1 (hφ.criticalLine_ne_zero y)
    exact ContinuousAt.comp (g := logDeriv φ)
      (f := fun x : ℝ ↦ (1 / 2 : ℂ) + (x : ℂ) * I) hAnLog.continuousAt (by fun_prop)
  have hTendstoRhs : Tendsto rhs (𝓝[>] T) (𝓝 (rhs T)) :=
    ((tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
      (hHej.continuousWithinAt_remainder hT))).add
      ((continuousAt_const.mul
        (continuous_symm_intervalIntegral hContCrit).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds)).sub
      ((continuousAt_const.mul
        (continuousAt_polygonalContourIntegral_selbergCFunction g ellipticOrders hA1 hA32
          hT)).tendsto.mono_left nhdsWithin_le_nhds)
  have : NeBot (𝓝[>] T) := nhdsGT_neBot T
  exact tendsto_nhds_unique (hlam.tendsto_spectralCount_nhdsGT hT)
    (hTendstoRhs.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (by linarith : T < T + ε)] with u hu
      exact (heq_on u hu).symm))

/-- Under standard Lean axioms, specialization of `spectralCount_eq_of_iwaniec_and_hejhal` when
$\varphi(1 / 2) = -1$. -/
theorem spectralCount_eq_of_iwaniec_and_hejhal_of_neg_one
    {Γ : Subgroup (GL (Fin 2) ℝ)} {g : ℕ} {ellipticOrders : List ℕ} {lam : ℕ → ℝ}
    {φ Z : ℂ → ℂ} {R₁ : ℝ → ℝ} (hlam : IsLaplaceEigenvalueSeq lam)
    (hIw : HoldsIwaniecScatteringFormula Γ φ)
    (hHej : HoldsHejhalSelbergZetaFormula g ellipticOrders lam φ Z R₁)
    (hneg : φ (1 / 2) = -1) {A T : ℝ} (hA1 : 1 < A) (hA32 : A < 3 / 2) (hT : 0 < T)
    (hφA : ∀ y : ℝ, φ ((A : ℂ) + (y : ℂ) * I) ≠ 0) :
    (spectralCount lam T : ℂ) =
      1 - (g : ℂ) - (smallEigenvalueCount lam : ℂ) - (quarterMultiplicity lam : ℂ) + (R₁ T : ℂ) +
        (1 / (4 * (Real.pi : ℂ))) *
          (∫ t : ℝ in (-T)..T, logDeriv φ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
        (1 / (4 * (Real.pi : ℂ) * I)) *
          polygonalContourIntegral (selbergCFunction g ellipticOrders) A T := by
  rw [spectralCount_eq_of_iwaniec_and_hejhal hlam hIw hHej hA1 hA32 hT hφA, hneg]
  simp only [neg_re, one_re]; push_cast; ring

/-- Under standard Lean axioms, specialization when $\varphi(1 / 2) = -1$ and $1 / 4 < \lambda_1$,
establishing both
the simplified $-g + \cdots$ form and the equivalent half-weight
$\frac{1}{2} - g - \frac{n(\lambda)}{2} - m_{1/4}(\lambda) + \cdots$ form. -/
theorem spectralCount_eq_of_quarter_lt
    {Γ : Subgroup (GL (Fin 2) ℝ)} {g : ℕ} {ellipticOrders : List ℕ} {lam : ℕ → ℝ}
    {φ Z : ℂ → ℂ} {R₁ : ℝ → ℝ} (hlam : IsLaplaceEigenvalueSeq lam)
    (hIw : HoldsIwaniecScatteringFormula Γ φ)
    (hHej : HoldsHejhalSelbergZetaFormula g ellipticOrders lam φ Z R₁)
    (hneg : φ (1 / 2) = -1) (h14 : 1 / 4 < lam 1)
    {A T : ℝ} (hA1 : 1 < A) (hA32 : A < 3 / 2) (hT : 0 < T)
    (hφA : ∀ y : ℝ, φ ((A : ℂ) + (y : ℂ) * I) ≠ 0) :
    ((spectralCount lam T : ℂ) = -(g : ℂ) + (R₁ T : ℂ) +
      (1 / (4 * (Real.pi : ℂ))) * (∫ t : ℝ in (-T)..T, logDeriv φ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
      (1 / (4 * (Real.pi : ℂ) * I)) *
        polygonalContourIntegral (selbergCFunction g ellipticOrders) A T) ∧
    ((spectralCount lam T : ℂ) = 1 / 2 - (g : ℂ) - (smallEigenvalueCount lam : ℂ) / 2 -
      (quarterMultiplicity lam : ℂ) + (R₁ T : ℂ) +
      (1 / (4 * (Real.pi : ℂ))) * (∫ t : ℝ in (-T)..T, logDeriv φ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
      (1 / (4 * (Real.pi : ℂ) * I)) *
        polygonalContourIntegral (selbergCFunction g ellipticOrders) A T) := by
  obtain ⟨hn1, hm0⟩ := hlam.smallEigenvalueCount_eq_one_and_quarter_eq_zero_iff.mpr h14
  have hbase :=
    spectralCount_eq_of_iwaniec_and_hejhal_of_neg_one hlam hIw hHej hneg hA1 hA32 hT hφA
  rw [hn1, hm0] at hbase ⊢; constructor <;> · rw [hbase]; push_cast; ring

/-- For $n \ge 2$, the exact small-eigenvalue contribution $1 - n$ strictly differs from the
half-weight expression $1 / 2 - n / 2$. -/
theorem one_sub_smallEigenvalueCount_ne_half_form_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℂ) - (n : ℂ) ≠ (1 / 2 : ℂ) - (n : ℂ) / 2 := fun heq ↦ by
  have hre := congrArg Complex.re heq
  simp only [sub_re, one_re, natCast_re, div_ofNat_re] at hre
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- Any hyperbolic one-cusp signature $(g; m_1, \dots, m_\ell)$ with Gauss–Bonnet hyperbolic area
equal to $\pi / 3$ necessarily has genus $g = 0$. -/
theorem genus_eq_zero_of_oneCuspGaussBonnetVolume_eq_pi_div_three
    {g : ℕ} {ellipticOrders : List ℕ} (hsig : IsOneCuspSignature g ellipticOrders)
    (hvol : oneCuspGaussBonnetVolume g ellipticOrders = Real.pi / 3) : g = 0 := by
  by_contra hg
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hg
  have hsum : 0 ≤ (ellipticOrders.map fun m : ℕ ↦ 1 - 1 / (m : ℝ)).sum :=
    List.sum_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨m, hm, rfl⟩
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsig.two_le_ellipticOrder hm
      have hdiv : 1 / (m : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
  rw [oneCuspGaussBonnetVolume_def] at hvol
  nlinarith [Real.pi_pos]

end ScatteringZeroElimination

/-! ### 3. Base Cases (under standard Lean axioms), Non-Vacuity Witnesses, and Hypothesis-Sharpness
Counterexamples -/

section BaseCasesAndSharpness
open Asymptotics Complex Filter MeasureTheory Set
open scoped MatrixGroups Topology

private lemma integral_sub_inv_horiz {a b y : ℝ} {p : ℂ} (hy : y ≠ p.im) :
    (∫ x : ℝ in a..b, ((x : ℂ) + (y : ℂ) * I - p)⁻¹) =
      Complex.log ((b : ℂ) + (y : ℂ) * I - p) - Complex.log ((a : ℂ) + (y : ℂ) * I - p) := by
  have hs : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I - p ∈ slitPlane :=
    fun x ↦ Or.inr (by simpa using sub_ne_zero.mpr hy)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ Complex.log ((x : ℂ) + (y : ℂ) * I - p)) (fun x _ ↦ ?_)
    (Continuous.intervalIntegrable (continuous_iff_continuousAt.mpr fun x ↦
      (by fun_prop : ContinuousAt (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * I - p) x).inv₀
        (slitPlane_ne_zero (hs x))) a b)
  exact ((hasDerivAt_log (hs x)).comp x
    (((ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)).sub_const p)).congr_deriv
      (mul_one _)

private lemma integral_sub_inv_vert_sign {x c d : ℝ} {p sgn : ℂ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hs : ∀ y : ℝ, sgn * ((x : ℂ) + (y : ℂ) * I - p) ∈ slitPlane) :
    I * (∫ y : ℝ in c..d, ((x : ℂ) + (y : ℂ) * I - p)⁻¹) =
      Complex.log (sgn * ((x : ℂ) + (d : ℂ) * I - p)) -
        Complex.log (sgn * ((x : ℂ) + (c : ℂ) * I - p)) := by
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr fun y _ ↦
    show I * ((x : ℂ) + (y : ℂ) * I - p)⁻¹ =
      (sgn * ((x : ℂ) + (y : ℂ) * I - p))⁻¹ * (sgn * I) by
      rcases hsgn with rfl | rfl
      · rw [one_mul, one_mul, mul_comm]
      · rw [neg_one_mul, neg_one_mul, inv_neg, neg_mul_neg, mul_comm]]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ ↦ Complex.log (sgn * ((x : ℂ) + (y : ℂ) * I - p))) (fun y _ ↦ ?_)
    (Continuous.intervalIntegrable ((continuous_iff_continuousAt.mpr fun y ↦
      (by fun_prop : ContinuousAt (fun y : ℝ ↦ sgn * ((x : ℂ) + (y : ℂ) * I - p)) y).inv₀
        (slitPlane_ne_zero (hs y))).mul continuous_const) c d)
  have hin : HasDerivAt (fun y : ℝ ↦ sgn * ((x : ℂ) + (y : ℂ) * I - p)) (sgn * I) y :=
    (((((ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)).sub_const p).const_mul
      sgn).congr_deriv (by simp)
  exact (hasDerivAt_log (hs y)).comp y hin

private lemma polygonalContourIntegral_sub_inv_of_re_lt {A T : ℝ} {p : ℂ}
    (hp_im : p.im = 0) (hp_re : p.re < A) (hT : 0 < T) :
    polygonalContourIntegral (fun z : ℂ ↦ (z - p)⁻¹) A T =
      Complex.log ((1 / 2 : ℂ) + (T : ℂ) * I - p) -
        Complex.log ((1 / 2 : ℂ) - (T : ℂ) * I - p) := by
  have hb : (∫ σ : ℝ in (1 / 2 : ℝ)..A, (((σ : ℂ) - (T : ℂ) * I) - p)⁻¹) =
      Complex.log ((A : ℂ) - (T : ℂ) * I - p) - Complex.log ((1 / 2 : ℂ) - (T : ℂ) * I - p) := by
    simpa [sub_eq_add_neg, neg_mul] using
      integral_sub_inv_horiz (a := 1 / 2) (b := A) (y := -T) (p := p) (by linarith)
  have ht : (∫ σ : ℝ in (1 / 2 : ℝ)..A, (((σ : ℂ) + (T : ℂ) * I) - p)⁻¹) =
      Complex.log ((A : ℂ) + (T : ℂ) * I - p) - Complex.log ((1 / 2 : ℂ) + (T : ℂ) * I - p) := by
    simpa using integral_sub_inv_horiz (a := 1 / 2) (b := A) (y := T) (p := p) (by linarith)
  have hr : I * (∫ t : ℝ in (-T)..T, (((A : ℂ) + (t : ℂ) * I) - p)⁻¹) =
      Complex.log ((A : ℂ) + (T : ℂ) * I - p) - Complex.log ((A : ℂ) - (T : ℂ) * I - p) := by
    simpa [sub_eq_add_neg, neg_mul] using
      integral_sub_inv_vert_sign (x := A) (c := -T) (d := T) (p := p) (sgn := 1)
        (Or.inl rfl) (fun _ ↦ Or.inl (by simp; linarith))
  rw [polygonalContourIntegral_def, hb, ht, hr]; ring

private lemma polygonalContourIntegral_sub_one_inv {A T : ℝ} (hA : 1 < A) (hT : 0 < T) :
    polygonalContourIntegral (fun z : ℂ ↦ (z - 1)⁻¹) A T =
      2 * (Real.pi : ℂ) * I + I * (∫ t : ℝ in (-T)..T, (((1 / 2 : ℂ) + (t : ℂ) * I) - 1)⁻¹) := by
  have hc := polygonalContourIntegral_sub_inv_of_re_lt (A := A) (T := T) (p := 1)
    (by simp) (by simpa using hA) hT
  have hl : I * (∫ t : ℝ in (-T)..T, (((1 / 2 : ℂ) + (t : ℂ) * I) - 1)⁻¹) =
      Complex.log (-((1 / 2 : ℂ) + (T : ℂ) * I - 1)) -
        Complex.log (-((1 / 2 : ℂ) - (T : ℂ) * I - 1)) := by
    simpa [sub_eq_add_neg, neg_mul] using
      integral_sub_inv_vert_sign (x := 1 / 2) (c := -T) (d := T) (p := 1) (sgn := -1)
        (Or.inr rfl) (fun _ ↦ Or.inl (by simp; norm_num))
  have hlog1 : Complex.log ((1 / 2 : ℂ) + (T : ℂ) * I - 1) -
      Complex.log (-((1 / 2 : ℂ) + (T : ℂ) * I - 1)) = (Real.pi : ℂ) * I := by
    rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos (by simp [hT])]
    push_cast; ring
  have hlog2 : Complex.log ((1 / 2 : ℂ) - (T : ℂ) * I - 1) -
      Complex.log (-((1 / 2 : ℂ) - (T : ℂ) * I - 1)) = -((Real.pi : ℂ) * I) := by
    rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg (by simp [hT])]
    push_cast; ring
  rw [hc, hl]; linear_combination hlog1 - hlog2

private lemma polygonalContourIntegral_inv {A T : ℝ} (hA : 0 < A) (hT : 0 < T) :
    polygonalContourIntegral (fun z : ℂ ↦ z⁻¹) A T =
      I * (∫ t : ℝ in (-T)..T, ((1 / 2 : ℂ) + (t : ℂ) * I)⁻¹) := by
  have hc := polygonalContourIntegral_sub_inv_of_re_lt (A := A) (T := T) (p := 0)
    (by simp) (by simpa using hA) hT
  have hl : I * (∫ t : ℝ in (-T)..T, ((1 / 2 : ℂ) + (t : ℂ) * I)⁻¹) =
      Complex.log ((1 / 2 : ℂ) + (T : ℂ) * I) - Complex.log ((1 / 2 : ℂ) - (T : ℂ) * I) := by
    simpa [sub_eq_add_neg, neg_mul] using
      integral_sub_inv_vert_sign (x := 1 / 2) (c := -T) (d := T) (p := 0) (sgn := 1)
        (Or.inl rfl) (fun _ ↦ Or.inl (by simp))
  simp only [sub_zero] at hc; exact hc.trans hl.symm

private lemma integral_logDeriv_div_sub_one_split {a b : ℝ} {γ : ℝ → ℂ}
    (hγ : Continuous γ) (h0 : ∀ u : ℝ, γ u ≠ 0) (h1 : ∀ u : ℝ, γ u ≠ 1) :
    (∫ u : ℝ in a..b, logDeriv (fun z : ℂ ↦ z / (z - 1)) (γ u)) =
      (∫ u : ℝ in a..b, (γ u)⁻¹) - (∫ u : ℝ in a..b, (γ u - 1)⁻¹) := by
  have hlog (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
      logDeriv (fun z : ℂ ↦ z / (z - 1)) s = s⁻¹ - (s - 1)⁻¹ := by
    have hd : HasDerivAt (fun z : ℂ ↦ z / (z - 1)) ((1 * (s - 1) - s * 1) / (s - 1) ^ 2) s :=
      (hasDerivAt_id s).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)
    rw [logDeriv_apply, hd.deriv]; field_simp
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ (γ u)⁻¹) volume a b :=
    Continuous.intervalIntegrable
      (continuous_iff_continuousAt.mpr fun u ↦ hγ.continuousAt.inv₀ (h0 u)) a b
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ (γ u - 1)⁻¹) volume a b :=
    Continuous.intervalIntegrable (continuous_iff_continuousAt.mpr fun u ↦
      (hγ.continuousAt.sub continuousAt_const).inv₀ (sub_ne_zero.mpr (h1 u))) a b
  rw [← intervalIntegral.integral_sub hint1 hint2]
  exact intervalIntegral.integral_congr fun u _ ↦ hlog (γ u) (h0 u) (h1 u)

/-- **Base Case (under standard Lean axioms) 1a**: the rational scattering model $\varphi_0(s) = s /
(s - 1)$
satisfies `HoldsScatteringArgumentPrinciple`. -/
theorem holdsScatteringArgumentPrinciple_div_sub_one :
    HoldsScatteringArgumentPrinciple (fun s : ℂ ↦ s / (s - 1)) := by
  rw [holdsScatteringArgumentPrinciple_iff]; intro A T hA1 _ hT _
  have hd0 : realScatteringDivisor (fun s : ℂ ↦ s / (s - 1)) A = 0 :=
    realScatteringDivisor_eq_zero _ fun x hx_gt _ hx1 ↦ by
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      have hx1' : (x : ℂ) ≠ 1 := by exact_mod_cast hx1
      exact (analyticAt_id.div (analyticAt_id.sub analyticAt_const)
        (sub_ne_zero.mpr hx1')).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
        (div_ne_zero hx0 (sub_ne_zero.mpr hx1'))
  have hbot := integral_logDeriv_div_sub_one_split (a := 1 / 2) (b := A)
    (γ := fun σ : ℝ ↦ (σ : ℂ) - (T : ℂ) * I) (by fun_prop)
    (fun _ h ↦ by have := congrArg Complex.im h; simp [hT.ne'] at this)
    (fun _ h ↦ by have := congrArg Complex.im h; simp [hT.ne'] at this)
  have htop := integral_logDeriv_div_sub_one_split (a := 1 / 2) (b := A)
    (γ := fun σ : ℝ ↦ (σ : ℂ) + (T : ℂ) * I) (by fun_prop)
    (fun _ h ↦ by have := congrArg Complex.im h; simp [hT.ne'] at this)
    (fun _ h ↦ by have := congrArg Complex.im h; simp [hT.ne'] at this)
  have hvertA := integral_logDeriv_div_sub_one_split (a := -T) (b := T)
    (γ := fun t : ℝ ↦ (A : ℂ) + (t : ℂ) * I) (by fun_prop)
    (fun _ h ↦ by have := congrArg Complex.re h; simp at this; linarith)
    (fun _ h ↦ by have := congrArg Complex.re h; simp at this; linarith)
  have hvertHalf := integral_logDeriv_div_sub_one_split (a := -T) (b := T)
    (γ := fun t : ℝ ↦ (1 / 2 : ℂ) + (t : ℂ) * I) (by fun_prop)
    (fun _ h ↦ by have := congrArg Complex.re h; simp at this)
    (fun _ h ↦ by have := congrArg Complex.re h; simp at this)
  have hpoly : polygonalContourIntegral (logDeriv (fun z : ℂ ↦ z / (z - 1))) A T =
      polygonalContourIntegral (fun z : ℂ ↦ z⁻¹) A T -
        polygonalContourIntegral (fun z : ℂ ↦ (z - 1)⁻¹) A T := by
    rw [polygonalContourIntegral_def, polygonalContourIntegral_def, polygonalContourIntegral_def,
      hbot, htop, hvertA]; ring
  rw [scatteringZeroCountInStrip_div_sub_one, hd0, hpoly,
    polygonalContourIntegral_inv (zero_lt_one.trans hA1) hT,
    polygonalContourIntegral_sub_one_inv hA1 hT, hvertHalf]; push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  field_simp; ring

/-- **Base Case (under standard Lean axioms) 1b**: the linear model $Z_0(s) = s - 1$ satisfies
`IsSelbergZetaFunction` with a simple zero at $s = 1$. -/
theorem isSelbergZetaFunction_sub_one :
    IsSelbergZetaFunction (fun s : ℂ ↦ s - 1) ∧
      meromorphicOrderAt (fun s : ℂ ↦ s - 1) 1 = (1 : ℤ) := by
  have hord1 : meromorphicOrderAt (fun s : ℂ ↦ s - 1) 1 = (1 : ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff (by fun_prop)]
    exact ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Filter.Eventually.of_forall fun _ ↦ by simp⟩
  refine ⟨⟨by fun_prop, fun s ↦ ?_, fun s hs ↦ ⟨analyticAt_id.sub analyticAt_const,
    sub_ne_zero.mpr fun h ↦ by subst h; simp at hs⟩⟩, hord1⟩
  by_cases hs1 : s = 1
  · subst hs1; simp [hord1]
  · have h0 : meromorphicOrderAt (fun z : ℂ ↦ z - 1) s = 0 :=
      (analyticAt_id.sub analyticAt_const).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
        (sub_ne_zero.mpr hs1)
    simp [h0]

/-- **Base Case (under standard Lean axioms) 2**: the modular group $\mathcal{S}\mathcal{L}$
satisfies both cofinite
one-cusp congruence hypotheses at level $N = 1$, with hyperbolic modular signature $(0; 2, 3)$ and
model Laplace spectrum $\lambda_k = k$ having $n(\lambda) = 1$ and $m_{1/4}(\lambda) = 0$. -/
theorem isCofiniteOneCuspGroup_and_between_SL2Z :
    IsCofiniteOneCuspGroup 𝒮ℒ ∧ IsBetweenGamma0AndNormalizer 1 𝒮ℒ ∧
      IsOneCuspSignature 0 [2, 3] ∧ IsLaplaceEigenvalueSeq (fun k : ℕ ↦ (k : ℝ)) ∧
      smallEigenvalueCount (fun k : ℕ ↦ (k : ℝ)) = 1 ∧
      quarterMultiplicity (fun k : ℕ ↦ (k : ℝ)) = 0 := by
  have hspec :=
    isLaplaceEigenvalueSeq_natCast.smallEigenvalueCount_eq_one_and_quarter_eq_zero_iff.mpr
      (by norm_num : (1 / 4 : ℝ) < ((1 : ℕ) : ℝ))
  exact ⟨isCofiniteOneCuspGroup_SL2Z, isBetweenGamma0AndNormalizer_one_SL2Z,
    isOneCuspSignature_modular, isLaplaceEigenvalueSeq_natCast, hspec.1, hspec.2⟩

/-- **Base Case (under standard Lean axioms) 2b**: for $\mathcal{S}\mathcal{L}$, the Gauss–Bonnet
area $\pi / 3$ of the
modular signature $(0; 2, 3)$ matches the projective index formula
$(\pi / 3) \cdot [\mathcal{S}\mathcal{L} : \mathcal{S}\mathcal{L} \cap \mathcal{S}\mathcal{L}] /
[\mathcal{S}\mathcal{L} : \mathcal{S}\mathcal{L} \cap \mathcal{S}\mathcal{L}]$. -/
theorem oneCuspGaussBonnetVolume_modular_eq_index_formula :
    oneCuspGaussBonnetVolume 0 [2, 3] =
      (Real.pi / 3) * (((𝒮ℒ ⊓ 𝒮ℒ).subgroupOf 𝒮ℒ).index : ℝ) /
        (((𝒮ℒ ⊓ 𝒮ℒ).subgroupOf 𝒮ℒ).index : ℝ) := by
  simp [oneCuspGaussBonnetVolume_modular, Subgroup.subgroupOf_self, Subgroup.index_top]

/-- **Sharpness (under standard Lean axioms) Counterexample 1**: the explicit Laplace eigenvalue
sequence
$\lambda_k = k / 8$ has $\lambda_1 = 1 / 8 < 1 / 4$ and $n(\lambda) = 2 \ne 1$, showing that
dropping $1 / 4 < \lambda_1$ violates $n(\lambda) = 1$ and the half-weight identity. -/
theorem smallEigenvalueCount_ne_one_of_small_eigenvalue :
    IsLaplaceEigenvalueSeq (fun k : ℕ ↦ (k : ℝ) / 8) ∧ (fun k : ℕ ↦ (k : ℝ) / 8) 1 = 1 / 8 ∧
      smallEigenvalueCount (fun k : ℕ ↦ (k : ℝ) / 8) = 2 ∧
      smallEigenvalueCount (fun k : ℕ ↦ (k : ℝ) / 8) ≠ 1 := by
  have hlam : IsLaplaceEigenvalueSeq (fun k : ℕ ↦ (k : ℝ) / 8) :=
    (isLaplaceEigenvalueSeq_iff _).mpr
      ⟨by norm_num, by norm_num, fun a b hab ↦ by dsimp; gcongr,
        Tendsto.atTop_div_const (by positivity) tendsto_natCast_atTop_atTop⟩
  have hcard : smallEigenvalueCount (fun k : ℕ ↦ (k : ℝ) / 8) = 2 := by
    rw [smallEigenvalueCount_def]
    have heq (k : ℕ) : ((k : ℝ) / 8 < 1 / 4) ↔ k ∈ Finset.range 2 := by
      rw [Finset.mem_range]
      exact ⟨fun hk ↦ by exact_mod_cast (by linarith : (k : ℝ) < 2), fun hk ↦ by
        have hk' : (k : ℝ) < 2 := by exact_mod_cast hk
        linarith⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight heq), Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_range]
  exact ⟨hlam, by norm_num, hcard, by omega⟩

/-- **Sharpness (under standard Lean axioms) Counterexample 2**: the explicit Laplace eigenvalue
sequence
$\lambda_k = k / 4$ has $\lambda_1 = 1 / 4$ and $m_{1/4}(\lambda) = 1 \ne 0$, showing that
weakening $1 / 4 < \lambda_1$ to $1 / 4 \le \lambda_1$ fails to force $m_{1/4}(\lambda) = 0$. -/
theorem quarterMultiplicity_pos_of_quarter_eigenvalue :
    IsLaplaceEigenvalueSeq (fun k : ℕ ↦ (k : ℝ) / 4) ∧ (fun k : ℕ ↦ (k : ℝ) / 4) 1 = 1 / 4 ∧
      quarterMultiplicity (fun k : ℕ ↦ (k : ℝ) / 4) = 1 ∧
      quarterMultiplicity (fun k : ℕ ↦ (k : ℝ) / 4) ≠ 0 := by
  have hlam : IsLaplaceEigenvalueSeq (fun k : ℕ ↦ (k : ℝ) / 4) :=
    (isLaplaceEigenvalueSeq_iff _).mpr
      ⟨by norm_num, by norm_num, fun a b hab ↦ by dsimp; gcongr,
        Tendsto.atTop_div_const (by positivity) tendsto_natCast_atTop_atTop⟩
  have hcard : quarterMultiplicity (fun k : ℕ ↦ (k : ℝ) / 4) = 1 := by
    rw [quarterMultiplicity_def]
    have heq (k : ℕ) : ((k : ℝ) / 4 = 1 / 4) ↔ k ∈ ({1} : Finset ℕ) := by
      rw [Finset.mem_singleton]
      exact ⟨fun hk ↦ by exact_mod_cast (by linarith : (k : ℝ) = 1), by rintro rfl; norm_num⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight heq), Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_singleton]
  exact ⟨hlam, by norm_num, hcard, by omega⟩

/-- **Sharpness (under standard Lean axioms) Counterexample 3a**: the identically zero function
  fails
`IsSelbergZetaFunction`. -/
theorem not_isSelbergZetaFunction_zero : ¬ IsSelbergZetaFunction (0 : ℂ → ℂ) := fun h ↦
  (h.analyticAt_and_ne_zero_of_one_lt_re (s := 2) (by norm_num)).2 rfl

/-- **Sharpness (under standard Lean axioms) Counterexample 3b**: the constant function $1$ fails
`HoldsScatteringArgumentPrinciple`. -/
theorem not_holdsScatteringArgumentPrinciple_const_one :
    ¬ HoldsScatteringArgumentPrinciple (Function.const ℂ (1 : ℂ)) := fun h ↦ by
  have h1 := h (5 / 4) 1 (by norm_num) (by norm_num) zero_lt_one
    ((isRegularNonvanishingOn_iff _ _).mpr fun _ _ ↦ ⟨analyticAt_const, one_ne_zero⟩)
  have h0_const (z : ℂ) : meromorphicOrderAt (Function.const ℂ (1 : ℂ)) z = 0 :=
    (analyticAt_const (v := (1 : ℂ))).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
      one_ne_zero
  have hQ0 : scatteringZeroCountInStrip (Function.const ℂ (1 : ℂ)) (5 / 4) 1 = 0 := by
    rw [scatteringZeroCountInStrip_def, finsum_eq_zero_of_forall_eq_zero]
    intro ρ; split_ifs <;> simp
  have hd0 : realScatteringDivisor (Function.const ℂ (1 : ℂ)) (5 / 4) = 0 :=
    realScatteringDivisor_eq_zero _ fun x _ _ _ ↦ h0_const (x : ℂ)
  have hld : logDeriv (Function.const ℂ (1 : ℂ)) = 0 := by ext z; simp [logDeriv_apply]
  rw [hQ0, hd0, hld, polygonalContourIntegral_zero_left] at h1; simp at h1

/-- **Sharpness (under standard Lean axioms) Counterexample 3c**: for every subgroup $\Gamma$, the
constant function
$1$ fails `HoldsIwaniecScatteringFormula Γ`. -/
theorem not_holdsIwaniecScatteringFormula_const_one (Γ : Subgroup (GL (Fin 2) ℝ)) :
    ¬ HoldsIwaniecScatteringFormula Γ (Function.const ℂ (1 : ℂ)) := fun h ↦
  not_isEisensteinScatteringDet_const_one h.isEisensteinScatteringDet

/-- **Sharpness (under standard Lean axioms) Counterexample 3d**: the identically zero zeta function
fails
`HoldsHejhalSelbergZetaFormula`. -/
theorem not_holdsHejhalSelbergZetaFormula_zero_zeta (g : ℕ) (ellipticOrders : List ℕ)
    (lam : ℕ → ℝ) (φ : ℂ → ℂ) (R₁ : ℝ → ℝ) :
    ¬ HoldsHejhalSelbergZetaFormula g ellipticOrders lam φ 0 R₁ := fun h ↦
  not_isSelbergZetaFunction_zero h.isSelbergZetaFunction

/-- **Sharpness (under standard Lean axioms) Counterexample 3e**: the quadratic remainder $R_1(T) =
T^2$ fails
`HoldsHejhalSelbergZetaFormula` because $T^2$ violates $O(T / \log T)$. -/
theorem not_holdsHejhalSelbergZetaFormula_sq_remainder (g : ℕ) (ellipticOrders : List ℕ)
    (lam : ℕ → ℝ) (φ Z : ℂ → ℂ) :
    ¬ HoldsHejhalSelbergZetaFormula g ellipticOrders lam φ Z (fun T : ℝ ↦ T ^ 2) := fun h ↦ by
  obtain ⟨c, hc⟩ := h.remainder_isBigO.bound
  obtain ⟨M, hM⟩ := eventually_atTop.mp hc
  let T := max 3 (max M (|c| + 1))
  have hT_ge3 : 3 ≤ T := le_max_left _ _
  have hT_gt_c : |c| + 1 ≤ T := le_trans (le_max_right _ _) (le_max_right _ _)
  have hlog1 : 1 < Real.log T := by
    simpa using Real.log_lt_log (Real.exp_pos 1)
      (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hT_ge3)
  have hineq := hM T (le_trans (le_max_left _ _) (le_max_right _ _))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg T),
    abs_of_pos (div_pos (by linarith) (by linarith))] at hineq
  have hdiv_lt : T / Real.log T < T := div_lt_self (by linarith) hlog1
  have hc_nonneg : 0 ≤ c := by
    by_contra hneg; nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hneg)
      (div_pos (by linarith : 0 < T) (by linarith : 0 < Real.log T)).le]
  nlinarith [le_abs_self c, mul_le_mul_of_nonneg_left hdiv_lt.le hc_nonneg]

/-- Nonzero positive witness for `AutomorphicForm.IsSelbergZetaFunction`. -/
theorem exists_isSelbergZetaFunction : ∃ Z : ℂ → ℂ, Z ≠ 0 ∧ IsSelbergZetaFunction Z :=
  ⟨fun s ↦ s - 1, fun h ↦ by have := congrFun h 0; norm_num at this,
    isSelbergZetaFunction_sub_one.1⟩
/-- Negative witness for `AutomorphicForm.IsSelbergZetaFunction`. -/
theorem exists_not_isSelbergZetaFunction : ∃ Z : ℂ → ℂ, ¬ IsSelbergZetaFunction Z :=
  ⟨0, not_isSelbergZetaFunction_zero⟩
/-- Nonzero positive witness for `AutomorphicForm.HoldsScatteringArgumentPrinciple`. -/
theorem exists_holdsScatteringArgumentPrinciple :
    ∃ φ : ℂ → ℂ, φ ≠ 0 ∧ HoldsScatteringArgumentPrinciple φ :=
  ⟨fun s ↦ s / (s - 1), fun h ↦ by have := congrFun h 2; norm_num at this,
    holdsScatteringArgumentPrinciple_div_sub_one⟩
/-- Nonzero negative witness for `AutomorphicForm.HoldsScatteringArgumentPrinciple`. -/
theorem exists_not_holdsScatteringArgumentPrinciple :
    ∃ φ : ℂ → ℂ, φ ≠ 0 ∧ ¬ HoldsScatteringArgumentPrinciple φ :=
  ⟨Function.const ℂ (1 : ℂ), fun h ↦ one_ne_zero (α := ℂ) (by simpa using congrFun h 0),
    not_holdsScatteringArgumentPrinciple_const_one⟩

end BaseCasesAndSharpness

/-! ### 4. Canonical Megatheorem Pillar (Selberg–Hejhal–Iwaniec–Roelcke–Huxley) -/

section Pillar
open scoped MatrixGroups

/-- **Selberg–Hejhal–Iwaniec–Roelcke–Huxley spectral and scattering pillar for cofinite one-cusp
congruence groups**: every cofinite one-cusp Fuchsian group $\Gamma \le \mathrm{GL}_2(\mathbb{R})$
lying between $\Gamma_0(N)$ ($N \ge 1$) and its normalizer admits a hyperbolic one-cusp signature
$(g; m_1, \dots, m_\ell)$ with Gauss–Bonnet covolume
$(\pi / 3) \cdot [\mathcal{S}\mathcal{L} : \Gamma \cap \mathcal{S}\mathcal{L}] /
[\Gamma : \Gamma \cap \mathcal{S}\mathcal{L}]$, an ordered discrete Laplace eigenvalue sequence
$\lambda$, an Eisenstein scattering determinant $\varphi$ satisfying Iwaniec's Dirichlet-series
representation, functional equation, and half-rectangle argument principle, and a Selberg zeta
function $Z$ with remainder $R_1$ satisfying Hejhal's zero-counting formula, remainder bounds, and
spectral zero binding at $1/2 + i\sqrt{\lambda_k - 1/4}$ and $1/2 + \sqrt{1/4 - \lambda_k}$,
together with absence of small and quarter eigenvalues ($1 / 4 < \lambda_1$) for $N \le 18$. -/
theorem selberg_iwaniec_hejhal_congruence_oneCusp
    (N : ℕ) (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ))
    (hΓ : IsCofiniteOneCuspGroup Γ) (hcong : IsBetweenGamma0AndNormalizer N Γ) :
    ∃ (g : ℕ) (ellipticOrders : List ℕ) (lam : ℕ → ℝ) (φ Z : ℂ → ℂ) (R₁ : ℝ → ℝ),
      IsOneCuspSignature g ellipticOrders ∧
        oneCuspGaussBonnetVolume g ellipticOrders =
          (Real.pi / 3) * (((Γ ⊓ 𝒮ℒ).subgroupOf 𝒮ℒ).index : ℝ) /
            (((Γ ⊓ 𝒮ℒ).subgroupOf Γ).index : ℝ) ∧
        IsLaplaceEigenvalueSeq lam ∧
        HoldsIwaniecScatteringFormula Γ φ ∧
        HoldsHejhalSelbergZetaFormula g ellipticOrders lam φ Z R₁ ∧
        (∀ k : ℕ, 1 / 4 < lam k →
          Z ((1 / 2 : ℂ) + (Real.sqrt (lam k - 1 / 4) : ℂ) * Complex.I) = 0) ∧
        (∀ k : ℕ, 0 ≤ lam k → lam k ≤ 1 / 4 →
          Z ((1 / 2 : ℂ) + (Real.sqrt (1 / 4 - lam k) : ℂ)) = 0) ∧
        (N ≤ 18 → 1 / 4 < lam 1) := by
  obtain ⟨g, ell, lam, φ, Z, R₁, hsig, hvol, hlam, hφ_det, hφ_dir, hφ_fe, hφ_ap, hZ_fn,
    hZ_ord1, hZ_neg, hR₁_rc, hR₁_ct, hR₁_cnt, hR₁_int, hO1, hO2, hz1, hz2, hlow⟩ :=
    selberg_iwaniec_hejhal_congruence_oneCusp_core N Γ hΓ hcong
  exact ⟨g, ell, lam, φ, Z, R₁, hsig, hvol, hlam, ⟨hφ_det, hφ_dir, hφ_fe, hφ_ap⟩,
    ⟨hZ_fn, hZ_ord1, hZ_neg, hR₁_rc, hR₁_ct, hR₁_cnt, hR₁_int, hO1, hO2⟩, hz1, hz2, hlow⟩

end Pillar

/-! ### 5. Standard Consequences -/

section Corollaries
open Complex
open scoped MatrixGroups

/-- Every cofinite one-cusp congruence group $\Gamma$ lying between $\Gamma_0(N)$ and its
normalizer admits spectral, scattering, and Selberg zeta data obeying the all-height
scattering-zero-eliminated spectral counting formula at every $T > 0$. -/
theorem selberg_allHeight_spectralCount_congruence_oneCusp
    (N : ℕ) (Γ : Subgroup (GL (Fin 2) ℝ))
    (hΓ : IsCofiniteOneCuspGroup Γ) (hcong : IsBetweenGamma0AndNormalizer N Γ) :
    ∃ (g : ℕ) (ellipticOrders : List ℕ) (lam : ℕ → ℝ) (φ Z : ℂ → ℂ) (R₁ : ℝ → ℝ),
      IsOneCuspSignature g ellipticOrders ∧ IsLaplaceEigenvalueSeq lam ∧
        HoldsIwaniecScatteringFormula Γ φ ∧
        HoldsHejhalSelbergZetaFormula g ellipticOrders lam φ Z R₁ ∧
        ∀ A T : ℝ, 1 < A → A < 3 / 2 → 0 < T →
          (∀ y : ℝ, φ ((A : ℂ) + (y : ℂ) * I) ≠ 0) →
          (spectralCount lam T : ℂ) =
            1 / 2 + ((1 - (φ (1 / 2)).re : ℝ) : ℂ) / 4 - (g : ℂ) -
              (smallEigenvalueCount lam : ℂ) - (quarterMultiplicity lam : ℂ) + (R₁ T : ℂ) +
              (1 / (4 * (Real.pi : ℂ))) *
                (∫ t : ℝ in (-T)..T, logDeriv φ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
              (1 / (4 * (Real.pi : ℂ) * I)) *
                polygonalContourIntegral (selbergCFunction g ellipticOrders) A T := by
  obtain ⟨g, ell, lam, φ, Z, R₁, hsig, _, hlam, hIw, hHej, _, _, _⟩ :=
    selberg_iwaniec_hejhal_congruence_oneCusp N Γ hΓ hcong
  exact ⟨g, ell, lam, φ, Z, R₁, hsig, hlam, hIw, hHej, fun A T hA1 hA32 hT hφA ↦
    spectralCount_eq_of_iwaniec_and_hejhal hlam hIw hHej hA1 hA32 hT hφA⟩

/-- At low levels $N \le 18$, every cofinite one-cusp congruence group $\Gamma$ lying between
$\Gamma_0(N)$ and its normalizer has $\lambda_1 > 1 / 4$, $n(\lambda) = 1$, and
$m_{1/4}(\lambda) = 0$. -/
theorem selberg_lowLevel_smallEigenvalue_absence
    (N : ℕ) (Γ : Subgroup (GL (Fin 2) ℝ))
    (hΓ : IsCofiniteOneCuspGroup Γ) (hcong : IsBetweenGamma0AndNormalizer N Γ) (hN : N ≤ 18) :
    ∃ (g : ℕ) (ellipticOrders : List ℕ) (lam : ℕ → ℝ) (φ Z : ℂ → ℂ) (R₁ : ℝ → ℝ),
      IsOneCuspSignature g ellipticOrders ∧ IsLaplaceEigenvalueSeq lam ∧
        HoldsIwaniecScatteringFormula Γ φ ∧
        HoldsHejhalSelbergZetaFormula g ellipticOrders lam φ Z R₁ ∧
        1 / 4 < lam 1 ∧ smallEigenvalueCount lam = 1 ∧ quarterMultiplicity lam = 0 := by
  obtain ⟨g, ell, lam, φ, Z, R₁, hsig, _, hlam, hIw, hHej, _, _, hlow⟩ :=
    selberg_iwaniec_hejhal_congruence_oneCusp N Γ hΓ hcong
  have h14 : 1 / 4 < lam 1 := hlow hN
  obtain ⟨hn1, hm0⟩ := hlam.smallEigenvalueCount_eq_one_and_quarter_eq_zero_iff.mpr h14
  exact ⟨g, ell, lam, φ, Z, R₁, hsig, hlam, hIw, hHej, h14, hn1, hm0⟩

/-- At low levels $N \le 18$, when $\varphi(1 / 2) = -1$, both the simplified $-g + \cdots$ and
half-weight $\frac{1}{2} - g - \frac{n(\lambda)}{2} - m_{1/4}(\lambda) + \cdots$ all-height
spectral counting identities hold for every $T > 0$. -/
theorem selberg_lowLevel_spectralCount_of_neg_one
    (N : ℕ) (Γ : Subgroup (GL (Fin 2) ℝ))
    (hΓ : IsCofiniteOneCuspGroup Γ) (hcong : IsBetweenGamma0AndNormalizer N Γ) (hN : N ≤ 18) :
    ∃ (g : ℕ) (ellipticOrders : List ℕ) (lam : ℕ → ℝ) (φ Z : ℂ → ℂ) (R₁ : ℝ → ℝ),
      IsOneCuspSignature g ellipticOrders ∧ IsLaplaceEigenvalueSeq lam ∧
        HoldsIwaniecScatteringFormula Γ φ ∧
        HoldsHejhalSelbergZetaFormula g ellipticOrders lam φ Z R₁ ∧
        smallEigenvalueCount lam = 1 ∧ quarterMultiplicity lam = 0 ∧
        (φ (1 / 2) = -1 →
          ∀ A T : ℝ, 1 < A → A < 3 / 2 → 0 < T →
            (∀ y : ℝ, φ ((A : ℂ) + (y : ℂ) * I) ≠ 0) →
            ((spectralCount lam T : ℂ) = -(g : ℂ) + (R₁ T : ℂ) +
              (1 / (4 * (Real.pi : ℂ))) *
                (∫ t : ℝ in (-T)..T, logDeriv φ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
              (1 / (4 * (Real.pi : ℂ) * I)) *
                polygonalContourIntegral (selbergCFunction g ellipticOrders) A T) ∧
            ((spectralCount lam T : ℂ) = 1 / 2 - (g : ℂ) - (smallEigenvalueCount lam : ℂ) / 2 -
              (quarterMultiplicity lam : ℂ) + (R₁ T : ℂ) +
              (1 / (4 * (Real.pi : ℂ))) *
                (∫ t : ℝ in (-T)..T, logDeriv φ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
              (1 / (4 * (Real.pi : ℂ) * I)) *
                polygonalContourIntegral (selbergCFunction g ellipticOrders) A T)) := by
  obtain ⟨g, ell, lam, φ, Z, R₁, hsig, hlam, hIw, hHej, h14, hn1, hm0⟩ :=
    selberg_lowLevel_smallEigenvalue_absence N Γ hΓ hcong hN
  exact ⟨g, ell, lam, φ, Z, R₁, hsig, hlam, hIw, hHej, hn1, hm0, fun hneg A T hA1 hA32 hT hφA ↦
    spectralCount_eq_of_quarter_lt hlam hIw hHej hneg h14 hA1 hA32 hT hφA⟩

/-- Concrete specialization of the Selberg–Hejhal–Iwaniec–Roelcke spectral decomposition to the
modular group $\mathcal{S}\mathcal{L}$ at level $N = 1$, forcing genus $g = 0$ and Gauss–Bonnet
covolume $\pi / 3$. -/
theorem selberg_modular_group_spectral_decomposition :
    ∃ (g : ℕ) (ellipticOrders : List ℕ) (lam : ℕ → ℝ) (φ Z : ℂ → ℂ) (R₁ : ℝ → ℝ),
      IsOneCuspSignature g ellipticOrders ∧ g = 0 ∧
        oneCuspGaussBonnetVolume g ellipticOrders = Real.pi / 3 ∧
        IsLaplaceEigenvalueSeq lam ∧ HoldsIwaniecScatteringFormula 𝒮ℒ φ ∧
        HoldsHejhalSelbergZetaFormula g ellipticOrders lam φ Z R₁ ∧
        (∀ k : ℕ, 1 / 4 < lam k →
          Z ((1 / 2 : ℂ) + (Real.sqrt (lam k - 1 / 4) : ℂ) * I) = 0) ∧
        (∀ k : ℕ, 0 ≤ lam k → lam k ≤ 1 / 4 →
          Z ((1 / 2 : ℂ) + (Real.sqrt (1 / 4 - lam k) : ℂ)) = 0) ∧
        1 / 4 < lam 1 ∧ smallEigenvalueCount lam = 1 ∧ quarterMultiplicity lam = 0 ∧
        (∀ A T : ℝ, 1 < A → A < 3 / 2 → 0 < T →
          (∀ y : ℝ, φ ((A : ℂ) + (y : ℂ) * I) ≠ 0) →
          (spectralCount lam T : ℂ) =
            1 / 2 + ((1 - (φ (1 / 2)).re : ℝ) : ℂ) / 4 - (g : ℂ) -
              (smallEigenvalueCount lam : ℂ) - (quarterMultiplicity lam : ℂ) + (R₁ T : ℂ) +
              (1 / (4 * (Real.pi : ℂ))) *
                (∫ t : ℝ in (-T)..T, logDeriv φ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
              (1 / (4 * (Real.pi : ℂ) * I)) *
                polygonalContourIntegral (selbergCFunction g ellipticOrders) A T) := by
  obtain ⟨g, ell, lam, φ, Z, R₁, hsig, hvol, hlam, hIw, hHej, hz1, hz2, hlow⟩ :=
    selberg_iwaniec_hejhal_congruence_oneCusp 1 𝒮ℒ isCofiniteOneCuspGroup_SL2Z
      isBetweenGamma0AndNormalizer_one_SL2Z
  have hvol_pi : oneCuspGaussBonnetVolume g ell = Real.pi / 3 := by
    simpa [inf_idem, Subgroup.subgroupOf_self, Subgroup.index_top] using hvol
  have hg0 : g = 0 := genus_eq_zero_of_oneCuspGaussBonnetVolume_eq_pi_div_three hsig hvol_pi
  have h14 : 1 / 4 < lam 1 := hlow (by decide)
  obtain ⟨hn1, hm0⟩ := hlam.smallEigenvalueCount_eq_one_and_quarter_eq_zero_iff.mpr h14
  exact ⟨g, ell, lam, φ, Z, R₁, hsig, hg0, hvol_pi, hlam, hIw, hHej, hz1, hz2, h14, hn1, hm0,
    fun A T hA1 hA32 hT hφA ↦
      spectralCount_eq_of_iwaniec_and_hejhal hlam hIw hHej hA1 hA32 hT hφA⟩

end Corollaries

end AutomorphicForm
