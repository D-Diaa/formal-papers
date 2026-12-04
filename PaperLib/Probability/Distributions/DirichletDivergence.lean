module

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.Probability.Distributions.DirichletEntropy

import TauCeti.Probability.Distributions.Dirichlet.Moments

/-!
# Kullback–Leibler and Jeffreys Diverences of Dirichlet and Beta Distributions

This module establishes the closed-form Kullback–Leibler and Jeffreys divergences between
Dirichlet distributions `TauCeti.Probability.dirichletMeasure a` and
`TauCeti.Probability.dirichletMeasure b` on a nonempty finite index set `ι` with positive shape
parameters `a, b : ι → ℝ`, together with their two-coordinate Beta specializations on
`ProbabilityTheory.betaMeasure` and an exact three-dimensional rational Jeffreys benchmark.

## Main definitions

* `ProbabilityTheory.dirichletKLDiv`: the closed-form Kullback–Leibler divergence
  `D_KL(Dir(a) ‖ Dir(b)) = log (B(b) / B(a)) + ∑ i, (a i - b i) * (ψ(a i) - ψ(∑ k, a k))`.
* `ProbabilityTheory.dirichletJeffreysDiv`: the closed-form symmetric Jeffreys divergence
  `D_J(Dir(a), Dir(b)) = ∑ i, (a i - b i) * ((ψ(a i) - ψ(∑ k, a k)) - (ψ(b i) - ψ(∑ k, b k)))`.
* `ProbabilityTheory.betaKLDiv`: the closed-form Kullback–Leibler divergence between two Beta
  distributions `Beta(α₁, β₁)` and `Beta(α₂, β₂)`.
* `ProbabilityTheory.betaJeffreysDiv`: the closed-form symmetric Jeffreys divergence between two
  Beta distributions `Beta(α₁, β₁)` and `Beta(α₂, β₂)`.

## Main results

* `ProbabilityTheory.dirichletJeffreysDiv_eq_add_dirichletKLDiv`: cancellation of multivariate Beta
  logarithms showing `dirichletJeffreysDiv a b = dirichletKLDiv a b + dirichletKLDiv b a`.
* `ProbabilityTheory.klDiv_dirichletMeasure`, `ProbabilityTheory.klDiv_dirichletMeasure_ne_top`,
  `ProbabilityTheory.toReal_klDiv_dirichletMeasure`: exact evaluation of
  `InformationTheory.klDiv (dirichletMeasure a) (dirichletMeasure b)`.
* `ProbabilityTheory.dirichletKLDiv_nonneg`,
  `ProbabilityTheory.dirichletMeasure_injective_of_pos`,
  `ProbabilityTheory.dirichletKLDiv_eq_zero_iff`,
  `ProbabilityTheory.dirichletKLDiv_of_subsingleton`: nonnegativity, parameter identifiability on
  nontrivial index sets, and boundary collapse on subsingleton index sets.
* `ProbabilityTheory.jeffreysDiv_dirichletMeasure`,
  `ProbabilityTheory.jeffreysDiv_dirichletMeasure_ne_top`,
  `ProbabilityTheory.toReal_jeffreysDiv_dirichletMeasure`,
  `ProbabilityTheory.dirichletJeffreysDiv_nonneg`,
  `ProbabilityTheory.dirichletJeffreysDiv_eq_zero_iff`: closed-form evaluation, finiteness,
  nonnegativity, and zero-characterization of `InformationTheory.jeffreysDiv` on Dirichlet laws.
* `ProbabilityTheory.klDiv_betaMeasure`, `ProbabilityTheory.toReal_klDiv_betaMeasure`,
  `ProbabilityTheory.jeffreysDiv_betaMeasure`, `ProbabilityTheory.toReal_jeffreysDiv_betaMeasure`,
  `ProbabilityTheory.betaKLDiv_nonneg`, `ProbabilityTheory.betaKLDiv_eq_zero_iff`,
  `ProbabilityTheory.betaJeffreysDiv_nonneg`, `ProbabilityTheory.betaJeffreysDiv_eq_zero_iff`:
  two-coordinate Beta measure specializations.
* `ProbabilityTheory.dirichletKLDiv_fin_three_benchmark`,
  `ProbabilityTheory.dirichletJeffreysDiv_fin_three_benchmark`: explicit `Fin 3` benchmark
  evaluating `dirichletJeffreysDiv ![1, 1, 1] ![2, 1, 1] = 2 / 3 > 0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Closed-form Dirichlet and Beta divergence formulas -/

section ClosedForm

variable {ι : Type*} [Fintype ι]

/-- Closed-form Kullback–Leibler divergence from `Dirichlet(a)` to `Dirichlet(b)`:
`log (B(b) / B(a)) + ∑ i, (a i - b i) * (digamma (a i) - digamma (∑ k, a k))`. -/
def dirichletKLDiv (a b : ι → ℝ) : ℝ :=
  Real.log (mvBeta b / mvBeta a) +
    ∑ i, (a i - b i) * (Real.digamma (a i) - Real.digamma (∑ k, a k))

/-- Definitional unfolding of `dirichletKLDiv`. -/
theorem dirichletKLDiv_def (a b : ι → ℝ) :
    dirichletKLDiv a b =
      Real.log (mvBeta b / mvBeta a) +
        ∑ i, (a i - b i) * (Real.digamma (a i) - Real.digamma (∑ k, a k)) := by
  unfold dirichletKLDiv; rfl

/-- The Dirichlet Kullback–Leibler divergence from a parameter vector to itself vanishes. -/
@[simp]
theorem dirichletKLDiv_self (a : ι → ℝ) : dirichletKLDiv a a = 0 := by
  rw [dirichletKLDiv_def]
  simp

/-- On a subsingleton index set (including the 1-simplex degenerate case `|ι| = 1`), the Dirichlet
Kullback–Leibler divergence vanishes for all positive parameter vectors. -/
theorem dirichletKLDiv_of_subsingleton [Subsingleton ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    dirichletKLDiv a b = 0 := by
  rw [dirichletKLDiv_def]
  rcases isEmpty_or_nonempty ι with hemp | ⟨⟨i₀⟩⟩
  · simp [mvBeta_def]
  · have huniv : (Finset.univ : Finset ι) = {i₀} := by
      ext i
      simp [Subsingleton.elim i i₀]
    have hBa : mvBeta a = 1 := by
      rw [mvBeta_def, huniv, Finset.prod_singleton, Finset.sum_singleton]
      exact div_self (Real.Gamma_pos_of_pos (ha i₀)).ne'
    have hBb : mvBeta b = 1 := by
      rw [mvBeta_def, huniv, Finset.prod_singleton, Finset.sum_singleton]
      exact div_self (Real.Gamma_pos_of_pos (hb i₀)).ne'
    rw [hBa, hBb, huniv, Finset.sum_singleton, Finset.sum_singleton]
    simp

/-- Closed-form symmetric Jeffreys divergence between `Dirichlet(a)` and `Dirichlet(b)`:
`∑ i, (a i - b i) * ((digamma (a i) - digamma (∑ k, a k)) - (digamma (b i) - digamma (∑ k, b k)))`.
-/
def dirichletJeffreysDiv (a b : ι → ℝ) : ℝ :=
  ∑ i, (a i - b i) *
    ((Real.digamma (a i) - Real.digamma (∑ k, a k)) -
      (Real.digamma (b i) - Real.digamma (∑ k, b k)))

/-- Definitional unfolding of `dirichletJeffreysDiv`. -/
theorem dirichletJeffreysDiv_def (a b : ι → ℝ) :
    dirichletJeffreysDiv a b =
      ∑ i, (a i - b i) *
        ((Real.digamma (a i) - Real.digamma (∑ k, a k)) -
          (Real.digamma (b i) - Real.digamma (∑ k, b k))) := by
  unfold dirichletJeffreysDiv; rfl

/-- Symmetry of `dirichletJeffreysDiv`. -/
theorem dirichletJeffreysDiv_comm (a b : ι → ℝ) :
    dirichletJeffreysDiv a b = dirichletJeffreysDiv b a := by
  rw [dirichletJeffreysDiv_def, dirichletJeffreysDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The Dirichlet Jeffreys divergence from a parameter vector to itself vanishes. -/
@[simp]
theorem dirichletJeffreysDiv_self (a : ι → ℝ) : dirichletJeffreysDiv a a = 0 := by
  rw [dirichletJeffreysDiv_def]
  simp

/-- For positive shape parameters on a nonempty finite index set, the multivariate Beta normalizing
constants cancel in the symmetrized sum `dirichletKLDiv a b + dirichletKLDiv b a`, yielding
`dirichletJeffreysDiv a b`. -/
theorem dirichletJeffreysDiv_eq_add_dirichletKLDiv [Nonempty ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    dirichletJeffreysDiv a b = dirichletKLDiv a b + dirichletKLDiv b a := by
  have hBa : mvBeta a ≠ 0 := mvBeta_ne_zero ha
  have hBb : mvBeta b ≠ 0 := mvBeta_ne_zero hb
  rw [dirichletJeffreysDiv_def, dirichletKLDiv_def, dirichletKLDiv_def,
    Real.log_div hBb hBa, Real.log_div hBa hBb]
  have hcancel :
      (Real.log (mvBeta b) - Real.log (mvBeta a) +
        ∑ i, (a i - b i) * (Real.digamma (a i) - Real.digamma (∑ k, a k))) +
      (Real.log (mvBeta a) - Real.log (mvBeta b) +
        ∑ i, (b i - a i) * (Real.digamma (b i) - Real.digamma (∑ k, b k))) =
      (∑ i, (a i - b i) * (Real.digamma (a i) - Real.digamma (∑ k, a k))) +
        ∑ i, (b i - a i) * (Real.digamma (b i) - Real.digamma (∑ k, b k)) := by
    ring
  rw [hcancel, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- On a subsingleton index set, `dirichletJeffreysDiv` vanishes identically. -/
theorem dirichletJeffreysDiv_of_subsingleton [Subsingleton ι] (a b : ι → ℝ) :
    dirichletJeffreysDiv a b = 0 := by
  rw [dirichletJeffreysDiv_def]
  rcases isEmpty_or_nonempty ι with hemp | ⟨⟨i₀⟩⟩
  · simp
  · have huniv : (Finset.univ : Finset ι) = {i₀} := by
      ext i
      simp [Subsingleton.elim i i₀]
    rw [huniv, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
    simp

/-- Closed-form Kullback–Leibler divergence from `Beta(α₁, β₁)` to `Beta(α₂, β₂)`. -/
def betaKLDiv (α₁ β₁ α₂ β₂ : ℝ) : ℝ :=
  Real.log (beta α₂ β₂ / beta α₁ β₁) +
    (α₁ - α₂) * (Real.digamma α₁ - Real.digamma (α₁ + β₁)) +
    (β₁ - β₂) * (Real.digamma β₁ - Real.digamma (α₁ + β₁))

/-- Definitional unfolding of `betaKLDiv`. -/
theorem betaKLDiv_def (α₁ β₁ α₂ β₂ : ℝ) :
    betaKLDiv α₁ β₁ α₂ β₂ =
      Real.log (beta α₂ β₂ / beta α₁ β₁) +
        (α₁ - α₂) * (Real.digamma α₁ - Real.digamma (α₁ + β₁)) +
        (β₁ - β₂) * (Real.digamma β₁ - Real.digamma (α₁ + β₁)) := by
  unfold betaKLDiv; rfl

/-- The Beta Kullback–Leibler divergence from `(α, β)` to itself vanishes. -/
@[simp]
theorem betaKLDiv_self (α β : ℝ) : betaKLDiv α β α β = 0 := by
  rw [betaKLDiv_def]
  simp

/-- Two-coordinate `dirichletKLDiv` specializes to `betaKLDiv`. -/
@[simp]
theorem dirichletKLDiv_fin_two (α₁ β₁ α₂ β₂ : ℝ) :
    dirichletKLDiv (![α₁, β₁] : Fin 2 → ℝ) (![α₂, β₂] : Fin 2 → ℝ) = betaKLDiv α₁ β₁ α₂ β₂ := by
  rw [dirichletKLDiv_def, betaKLDiv_def, mvBeta_fin_two, mvBeta_fin_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Closed-form symmetric Jeffreys divergence between `Beta(α₁, β₁)` and `Beta(α₂, β₂)`. -/
def betaJeffreysDiv (α₁ β₁ α₂ β₂ : ℝ) : ℝ :=
  (α₁ - α₂) *
      ((Real.digamma α₁ - Real.digamma (α₁ + β₁)) - (Real.digamma α₂ - Real.digamma (α₂ + β₂))) +
    (β₁ - β₂) *
      ((Real.digamma β₁ - Real.digamma (α₁ + β₁)) - (Real.digamma β₂ - Real.digamma (α₂ + β₂)))

/-- Definitional unfolding of `betaJeffreysDiv`. -/
theorem betaJeffreysDiv_def (α₁ β₁ α₂ β₂ : ℝ) :
    betaJeffreysDiv α₁ β₁ α₂ β₂ =
      (α₁ - α₂) *
          ((Real.digamma α₁ - Real.digamma (α₁ + β₁)) -
            (Real.digamma α₂ - Real.digamma (α₂ + β₂))) +
        (β₁ - β₂) *
          ((Real.digamma β₁ - Real.digamma (α₁ + β₁)) -
            (Real.digamma β₂ - Real.digamma (α₂ + β₂))) := by
  unfold betaJeffreysDiv; rfl

/-- Symmetry of `betaJeffreysDiv`. -/
theorem betaJeffreysDiv_comm (α₁ β₁ α₂ β₂ : ℝ) :
    betaJeffreysDiv α₁ β₁ α₂ β₂ = betaJeffreysDiv α₂ β₂ α₁ β₁ := by
  rw [betaJeffreysDiv_def, betaJeffreysDiv_def]
  ring

/-- The Beta Jeffreys divergence from `(α, β)` to itself vanishes. -/
@[simp]
theorem betaJeffreysDiv_self (α β : ℝ) : betaJeffreysDiv α β α β = 0 := by
  rw [betaJeffreysDiv_def]
  simp

/-- For positive Beta parameters, `betaJeffreysDiv` equals the symmetric sum of `betaKLDiv`. -/
theorem betaJeffreysDiv_eq_add_betaKLDiv {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    betaJeffreysDiv α₁ β₁ α₂ β₂ = betaKLDiv α₁ β₁ α₂ β₂ + betaKLDiv α₂ β₂ α₁ β₁ := by
  have hB₁ : beta α₁ β₁ ≠ 0 := (beta_pos hα₁ hβ₁).ne'
  have hB₂ : beta α₂ β₂ ≠ 0 := (beta_pos hα₂ hβ₂).ne'
  rw [betaJeffreysDiv_def, betaKLDiv_def, betaKLDiv_def,
    Real.log_div hB₂ hB₁, Real.log_div hB₁ hB₂]
  ring

/-- Two-coordinate `dirichletJeffreysDiv` specializes to `betaJeffreysDiv`. -/
@[simp]
theorem dirichletJeffreysDiv_fin_two (α₁ β₁ α₂ β₂ : ℝ) :
    dirichletJeffreysDiv (![α₁, β₁] : Fin 2 → ℝ) (![α₂, β₂] : Fin 2 → ℝ) =
      betaJeffreysDiv α₁ β₁ α₂ β₂ := by
  rw [dirichletJeffreysDiv_def, betaJeffreysDiv_def]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

end ClosedForm

/-! ### Measure-theoretic Kullback–Leibler and Jeffreys divergences of Dirichlet laws -/

section MeasureBridge

variable {ι : Type*} [Fintype ι]

private noncomputable def dirichletChartMeasure [DecidableEq ι] (a : ι → ℝ) (i₀ : ι) :
    Measure ({i // i ≠ i₀} → ℝ) :=
  (MeasureTheory.volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity
    (TauCeti.Probability.dirichletChartPDF a i₀)

private lemma isProbabilityMeasure_dirichletChartMeasure [DecidableEq ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (i₀ : ι) :
    IsProbabilityMeasure (dirichletChartMeasure a i₀) where
  measure_univ := by
    simp [dirichletChartMeasure, TauCeti.Probability.lintegral_dirichletChartPDF_eq_one ha i₀]

private lemma dirichletChartPDFReal_pos_of_mem [DecidableEq ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (i₀ : ι)
    {x : {i // i ≠ i₀} → ℝ} (hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀) :
    0 < TauCeti.Probability.dirichletChartPDFReal a i₀ x := by
  rw [TauCeti.Probability.dirichletChartPDFReal_of_mem a hx]
  have hreg := TauCeti.Probability.mem_dirichletChartRegion_iff.mp hx
  have hsum_pos : 0 < ∑ i, a i := Finset.sum_pos (fun i _ ↦ ha i) ⟨i₀, Finset.mem_univ i₀⟩
  refine mul_pos (mul_pos (div_pos (Real.Gamma_pos_of_pos hsum_pos)
    (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (ha i)))
    (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hreg.1 j) _))
    (Real.rpow_pos_of_pos (sub_pos.mpr hreg.2) _)

private lemma dirichletChartMeasure_eq_withDensity [DecidableEq ι] (a : ι → ℝ) {b : ι → ℝ}
    (hb : ∀ i, 0 < b i) (i₀ : ι) :
    dirichletChartMeasure a i₀ =
      (dirichletChartMeasure b i₀).withDensity
        (fun x ↦ ENNReal.ofReal
          (TauCeti.Probability.dirichletChartPDFReal a i₀ x /
            TauCeti.Probability.dirichletChartPDFReal b i₀ x)) := by
  rw [dirichletChartMeasure, dirichletChartMeasure]
  have hcomp :
      (fun x ↦ ENNReal.ofReal
        (TauCeti.Probability.dirichletChartPDFReal a i₀ x /
          TauCeti.Probability.dirichletChartPDFReal b i₀ x)) =
      ENNReal.ofReal ∘
        (TauCeti.Probability.dirichletChartPDFReal a i₀ /
          TauCeti.Probability.dirichletChartPDFReal b i₀) := rfl
  rw [hcomp, ← withDensity_mul _ (TauCeti.Probability.measurable_dirichletChartPDF b i₀)
      (ENNReal.measurable_ofReal.comp
        ((TauCeti.Probability.measurable_dirichletChartPDFReal a i₀).div
          (TauCeti.Probability.measurable_dirichletChartPDFReal b i₀)))]
  congr 1
  ext x
  by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀
  · have hfb : 0 < TauCeti.Probability.dirichletChartPDFReal b i₀ x :=
      dirichletChartPDFReal_pos_of_mem hb i₀ hx
    simp only [TauCeti.Probability.dirichletChartPDF_eq_ofReal,
      Pi.mul_apply, Function.comp_apply, Pi.div_apply]
    rw [← ENNReal.ofReal_mul hfb.le, mul_div_cancel₀ _ hfb.ne']
  · simp [TauCeti.Probability.dirichletChartPDF_of_notMem _ hx]

private lemma ae_mem_dirichletChartRegion [DecidableEq ι] (a : ι → ℝ) (i₀ : ι) :
    ∀ᵐ x ∂dirichletChartMeasure a i₀, x ∈ TauCeti.Probability.dirichletChartRegion i₀ := by
  rw [ae_iff]
  change (dirichletChartMeasure a i₀) (TauCeti.Probability.dirichletChartRegion i₀)ᶜ = 0
  rw [dirichletChartMeasure,
    withDensity_apply _ (TauCeti.Probability.measurableSet_dirichletChartRegion i₀).compl]
  exact setLIntegral_eq_zero (TauCeti.Probability.measurableSet_dirichletChartRegion i₀).compl
    fun x hx ↦ TauCeti.Probability.dirichletChartPDF_of_notMem a hx

private lemma log_dirichletChartPDFReal_div_of_mem [DecidableEq ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (i₀ : ι)
    {x : {i // i ≠ i₀} → ℝ} (hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀) :
    Real.log
        (TauCeti.Probability.dirichletChartPDFReal a i₀ x /
          TauCeti.Probability.dirichletChartPDFReal b i₀ x) =
      Real.log (mvBeta b / mvBeta a) +
        ∑ i, (a i - b i) * Real.log (TauCeti.Probability.dirichletChart i₀ x i) := by
  have hfa : 0 < TauCeti.Probability.dirichletChartPDFReal a i₀ x :=
    dirichletChartPDFReal_pos_of_mem ha i₀ hx
  have hfb : 0 < TauCeti.Probability.dirichletChartPDFReal b i₀ x :=
    dirichletChartPDFReal_pos_of_mem hb i₀ hx
  have hBa : 0 < mvBeta a := by
    rw [mvBeta_def]
    exact div_pos (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (ha i))
      (Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ ha i) ⟨i₀, Finset.mem_univ i₀⟩))
  have hBb : 0 < mvBeta b := by
    rw [mvBeta_def]
    exact div_pos (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hb i))
      (Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ hb i) ⟨i₀, Finset.mem_univ i₀⟩))
  have hlog_single : ∀ c : ι → ℝ, (∀ i, 0 < c i) →
      Real.log (TauCeti.Probability.dirichletChartPDFReal c i₀ x) =
        -Real.log (mvBeta c) +
          ∑ i, (c i - 1) * Real.log (TauCeti.Probability.dirichletChart i₀ x i) := by
    intro c hc
    have hBc : 0 < mvBeta c := by
      rw [mvBeta_def]
      exact div_pos (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hc i))
        (Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ hc i) ⟨i₀, Finset.mem_univ i₀⟩))
    have hpdf_eq : TauCeti.Probability.dirichletChartPDFReal c i₀ x =
        (mvBeta c)⁻¹ * ∏ i, TauCeti.Probability.dirichletChart i₀ x i ^ (c i - 1) := by
      rw [TauCeti.Probability.dirichletChartPDFReal_of_mem c hx, mvBeta_def, inv_div]
      have hsplit := Fintype.prod_eq_mul_prod_subtype_ne
        (fun i ↦ TauCeti.Probability.dirichletChart i₀ x i ^ (c i - 1)) i₀
      rw [hsplit]
      simp only [TauCeti.Probability.dirichletChart_apply_self,
        TauCeti.Probability.dirichletChart_apply_coe]
      ring
    have hprod_ne : (∏ i, TauCeti.Probability.dirichletChart i₀ x i ^ (c i - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦
        (Real.rpow_pos_of_pos (TauCeti.Probability.dirichletChart_pos hx i) _).ne'
    rw [hpdf_eq, Real.log_mul (inv_ne_zero hBc.ne') hprod_ne, Real.log_inv,
      Real.log_prod fun i _ ↦
        (Real.rpow_pos_of_pos (TauCeti.Probability.dirichletChart_pos hx i) _).ne']
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_rpow (TauCeti.Probability.dirichletChart_pos hx i), mul_comm]
  rw [Real.log_div hfa.ne' hfb.ne', hlog_single a ha, hlog_single b hb,
    Real.log_div hBb.ne' hBa.ne', add_sub_add_comm, ← Finset.sum_sub_distrib]
  have hsum_diff :
      (∑ i : ι, ((a i - 1) * Real.log (TauCeti.Probability.dirichletChart i₀ x i) -
        (b i - 1) * Real.log (TauCeti.Probability.dirichletChart i₀ x i))) =
      ∑ i : ι, (a i - b i) * Real.log (TauCeti.Probability.dirichletChart i₀ x i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum_diff]
  congr 1
  ring

private lemma integrable_weighted_log_sum_dirichletMeasure [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (w : ι → ℝ) (s : Finset ι) :
    Integrable (fun p : EuclideanSpace ℝ ι ↦ ∑ i ∈ s, w i * Real.log (p i))
      (TauCeti.Probability.dirichletMeasure a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact ((integrable_log_eval_dirichletMeasure ha i).const_mul (w i)).add ih

private lemma integral_weighted_log_sum_dirichletMeasure [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (w : ι → ℝ) :
    (∫ p : EuclideanSpace ℝ ι, ∑ i, w i * Real.log (p i)
        ∂TauCeti.Probability.dirichletMeasure a) =
      ∑ i, w i * (Real.digamma (a i) - Real.digamma (∑ k, a k)) := by
  classical
  suffices h : ∀ s : Finset ι,
      (∫ p : EuclideanSpace ℝ ι, ∑ i ∈ s, w i * Real.log (p i)
          ∂TauCeti.Probability.dirichletMeasure a) =
        ∑ i ∈ s, w i * (Real.digamma (a i) - Real.digamma (∑ k, a k)) from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 : Integrable (fun p : EuclideanSpace ℝ ι ↦ w i * Real.log (p i))
        (TauCeti.Probability.dirichletMeasure a) :=
      (integrable_log_eval_dirichletMeasure ha i).const_mul (w i)
    have h2 : Integrable (fun p : EuclideanSpace ℝ ι ↦ ∑ j ∈ s, w j * Real.log (p j))
        (TauCeti.Probability.dirichletMeasure a) :=
      integrable_weighted_log_sum_dirichletMeasure ha w s
    simp_rw [Finset.sum_insert hi]
    rw [integral_add h1 h2, integral_const_mul, integral_log_eval_dirichletMeasure ha i, ih]

private lemma klDiv_dirichletChartMeasure_and_nonneg [DecidableEq ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (i₀ : ι) :
    InformationTheory.klDiv (dirichletChartMeasure a i₀) (dirichletChartMeasure b i₀) =
        ENNReal.ofReal (dirichletKLDiv a b) ∧
      0 ≤ dirichletKLDiv a b := by
  have : Nonempty ι := ⟨i₀⟩
  have : IsProbabilityMeasure (dirichletChartMeasure a i₀) :=
    isProbabilityMeasure_dirichletChartMeasure ha i₀
  have : IsProbabilityMeasure (dirichletChartMeasure b i₀) :=
    isProbabilityMeasure_dirichletChartMeasure hb i₀
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  let r : ({i // i ≠ i₀} → ℝ) → ℝ := fun x ↦
    TauCeti.Probability.dirichletChartPDFReal a i₀ x /
      TauCeti.Probability.dirichletChartPDFReal b i₀ x
  have hr_meas : Measurable r :=
    (TauCeti.Probability.measurable_dirichletChartPDFReal a i₀).div
      (TauCeti.Probability.measurable_dirichletChartPDFReal b i₀)
  have hwd : dirichletChartMeasure a i₀ =
      (dirichletChartMeasure b i₀).withDensity (fun x ↦ ENNReal.ofReal (r x)) :=
    dirichletChartMeasure_eq_withDensity a hb i₀
  have hac : dirichletChartMeasure a i₀ ≪ dirichletChartMeasure b i₀ := by
    rw [hwd]
    exact withDensity_absolutelyContinuous _ _
  have hrn : (dirichletChartMeasure a i₀).rnDeriv (dirichletChartMeasure b i₀) =ᵐ[
      dirichletChartMeasure a i₀] fun x ↦ ENNReal.ofReal (r x) := by
    refine hac.ae_le ?_
    have hrn_b : ((dirichletChartMeasure b i₀).withDensity (fun x ↦ ENNReal.ofReal (r x))).rnDeriv
        (dirichletChartMeasure b i₀) =ᵐ[dirichletChartMeasure b i₀]
          fun x ↦ ENNReal.ofReal (r x) :=
      Measure.rnDeriv_withDensity (dirichletChartMeasure b i₀)
        (ENNReal.measurable_ofReal.comp hr_meas)
    rwa [← hwd] at hrn_b
  let g : EuclideanSpace ℝ ι → ℝ := fun p ↦
    Real.log (mvBeta b / mvBeta a) + ∑ i, (a i - b i) * Real.log (p i)
  have hg_meas : StronglyMeasurable g := by
    dsimp [g]
    fun_prop
  have hllr_ae : llr (dirichletChartMeasure a i₀) (dirichletChartMeasure b i₀) =ᵐ[
      dirichletChartMeasure a i₀] fun x ↦ g (TauCeti.Probability.dirichletChart i₀ x) := by
    filter_upwards [hrn, ae_mem_dirichletChartRegion a i₀] with x hxr hxreg
    have hr_nonneg : 0 ≤ r x := div_nonneg
      (TauCeti.Probability.dirichletChartPDFReal_nonneg ha i₀ x)
      (TauCeti.Probability.dirichletChartPDFReal_nonneg hb i₀ x)
    rw [llr_def]
    dsimp only
    rw [hxr, ENNReal.toReal_ofReal hr_nonneg]
    exact log_dirichletChartPDFReal_div_of_mem ha hb i₀ hxreg
  have hg_int_dir : Integrable g (TauCeti.Probability.dirichletMeasure a) :=
    (integrable_const _).add
      (integrable_weighted_log_sum_dirichletMeasure ha (fun i ↦ a i - b i) Finset.univ)
  have hg_int_chart : Integrable (fun x ↦ g (TauCeti.Probability.dirichletChart i₀ x))
      (dirichletChartMeasure a i₀) := by
    have hmap := hg_int_dir
    rw [TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha i₀] at hmap
    exact (integrable_map_measure hg_meas.aestronglyMeasurable
      TauCeti.Probability.measurable_dirichletChart.aemeasurable).mp hmap
  have hllr_int : Integrable (llr (dirichletChartMeasure a i₀) (dirichletChartMeasure b i₀))
      (dirichletChartMeasure a i₀) :=
    hg_int_chart.congr hllr_ae.symm
  have hllr_integral :
      (∫ x, llr (dirichletChartMeasure a i₀) (dirichletChartMeasure b i₀) x
        ∂dirichletChartMeasure a i₀) = dirichletKLDiv a b := by
    rw [integral_congr_ae hllr_ae]
    have hmap_int :
        (∫ x, g (TauCeti.Probability.dirichletChart i₀ x) ∂dirichletChartMeasure a i₀) =
        ∫ p, g p ∂TauCeti.Probability.dirichletMeasure a := by
      rw [TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha i₀]
      exact (integral_map TauCeti.Probability.measurable_dirichletChart.aemeasurable
        hg_meas.aestronglyMeasurable).symm
    rw [hmap_int]
    dsimp only [g]
    rw [integral_add (integrable_const _)
        (integrable_weighted_log_sum_dirichletMeasure ha (fun i ↦ a i - b i) Finset.univ),
      integral_const, probReal_univ, one_smul,
      integral_weighted_log_sum_dirichletMeasure ha (fun i ↦ a i - b i), dirichletKLDiv_def]
  have hnonneg : 0 ≤ dirichletKLDiv a b := by
    have h0 := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hac hllr_int
    rwa [hllr_integral, probReal_univ, probReal_univ, add_sub_cancel_right] at h0
  refine ⟨?_, hnonneg⟩
  rw [InformationTheory.klDiv_of_ac_of_integrable hac hllr_int, hllr_integral,
    probReal_univ, probReal_univ, add_sub_cancel_right]

private lemma klDiv_dirichletMeasure_eq_chart [DecidableEq ι] [Nonempty ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (i₀ : ι) :
    InformationTheory.klDiv (TauCeti.Probability.dirichletMeasure a)
        (TauCeti.Probability.dirichletMeasure b) =
      InformationTheory.klDiv (dirichletChartMeasure a i₀) (dirichletChartMeasure b i₀) := by
  have : IsProbabilityMeasure (dirichletChartMeasure a i₀) :=
    isProbabilityMeasure_dirichletChartMeasure ha i₀
  have : IsProbabilityMeasure (dirichletChartMeasure b i₀) :=
    isProbabilityMeasure_dirichletChartMeasure hb i₀
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure b) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure hb
  rw [TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha i₀,
    TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF hb i₀]
  change InformationTheory.klDiv
      ((dirichletChartMeasure a i₀).map (TauCeti.Probability.dirichletChart i₀))
      ((dirichletChartMeasure b i₀).map (TauCeti.Probability.dirichletChart i₀)) =
    InformationTheory.klDiv (dirichletChartMeasure a i₀) (dirichletChartMeasure b i₀)
  refine le_antisymm
    (InformationTheory.klDiv_map_le (μ := dirichletChartMeasure a i₀)
      (ν := dirichletChartMeasure b i₀) TauCeti.Probability.measurable_dirichletChart) ?_
  let proj : EuclideanSpace ℝ ι → ({i // i ≠ i₀} → ℝ) := fun p j ↦ p j
  have hproj_meas : Measurable proj := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) (j : ι)).continuous.measurable
  have hleft : proj ∘ TauCeti.Probability.dirichletChart i₀ = id := by
    ext x j
    exact TauCeti.Probability.dirichletChart_apply_coe i₀ x j
  have hmap_back_a :
      ((dirichletChartMeasure a i₀).map (TauCeti.Probability.dirichletChart i₀)).map proj =
        dirichletChartMeasure a i₀ := by
    rw [Measure.map_map hproj_meas TauCeti.Probability.measurable_dirichletChart, hleft,
      Measure.map_id]
  have hmap_back_b :
      ((dirichletChartMeasure b i₀).map (TauCeti.Probability.dirichletChart i₀)).map proj =
        dirichletChartMeasure b i₀ := by
    rw [Measure.map_map hproj_meas TauCeti.Probability.measurable_dirichletChart, hleft,
      Measure.map_id]
  let νa := (dirichletChartMeasure a i₀).map (TauCeti.Probability.dirichletChart i₀)
  let νb := (dirichletChartMeasure b i₀).map (TauCeti.Probability.dirichletChart i₀)
  calc InformationTheory.klDiv (dirichletChartMeasure a i₀) (dirichletChartMeasure b i₀)
      = InformationTheory.klDiv (νa.map proj) (νb.map proj) := by
        rw [hmap_back_a, hmap_back_b]
    _ ≤ InformationTheory.klDiv νa νb :=
        InformationTheory.klDiv_map_le (μ := νa) (ν := νb) hproj_meas

/-- **Closed-form Kullback–Leibler divergence of Dirichlet measures**: for positive shape
parameters `a, b : ι → ℝ` on a nonempty finite index set `ι`,
`klDiv (dirichletMeasure a) (dirichletMeasure b) = ENNReal.ofReal (dirichletKLDiv a b)`. -/
theorem klDiv_dirichletMeasure [Nonempty ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    InformationTheory.klDiv (TauCeti.Probability.dirichletMeasure a)
        (TauCeti.Probability.dirichletMeasure b) =
      ENNReal.ofReal (dirichletKLDiv a b) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [klDiv_dirichletMeasure_eq_chart ha hb i₀]
  exact (klDiv_dirichletChartMeasure_and_nonneg ha hb i₀).1

/-- Nonnegativity of `dirichletKLDiv` for positive shape parameters on a nonempty finite index
set. -/
theorem dirichletKLDiv_nonneg [Nonempty ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    0 ≤ dirichletKLDiv a b := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (klDiv_dirichletChartMeasure_and_nonneg ha hb i₀).2

/-- The Kullback–Leibler divergence between two nondegenerate Dirichlet laws is finite. -/
theorem klDiv_dirichletMeasure_ne_top [Nonempty ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    InformationTheory.klDiv (TauCeti.Probability.dirichletMeasure a)
        (TauCeti.Probability.dirichletMeasure b) ≠ ∞ := by
  rw [klDiv_dirichletMeasure ha hb]
  exact ENNReal.ofReal_ne_top

/-- Real-valued Kullback–Leibler divergence between two nondegenerate Dirichlet laws. -/
theorem toReal_klDiv_dirichletMeasure [Nonempty ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    (InformationTheory.klDiv (TauCeti.Probability.dirichletMeasure a)
        (TauCeti.Probability.dirichletMeasure b)).toReal =
      dirichletKLDiv a b := by
  rw [klDiv_dirichletMeasure ha hb, ENNReal.toReal_ofReal (dirichletKLDiv_nonneg ha hb)]

/-- **Parameter identifiability for Dirichlet measures**: on a nontrivial finite index set
(`|ι| ≥ 2`), two Dirichlet measures with strictly positive parameters agree iff their parameter
vectors agree. -/
theorem dirichletMeasure_injective_of_pos [Nontrivial ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (h : TauCeti.Probability.dirichletMeasure a = TauCeti.Probability.dirichletMeasure b) :
    a = b := by
  classical
  obtain ⟨i₀, j₀, hij⟩ := exists_pair_ne ι
  have hSa : 0 < ∑ k, a k := Finset.sum_pos (fun k _ ↦ ha k) ⟨i₀, Finset.mem_univ i₀⟩
  have hSb : 0 < ∑ k, b k := Finset.sum_pos (fun k _ ↦ hb k) ⟨i₀, Finset.mem_univ i₀⟩
  have hmean : ∀ i : ι, a i / ∑ k, a k = b i / ∑ k, b k := fun i ↦ by
    rw [← TauCeti.Probability.integral_eval_dirichletMeasure ha i, h,
      TauCeti.Probability.integral_eval_dirichletMeasure hb i]
  have hvar : Var[fun x : EuclideanSpace ℝ ι ↦ x i₀; TauCeti.Probability.dirichletMeasure a] =
      Var[fun x : EuclideanSpace ℝ ι ↦ x i₀; TauCeti.Probability.dirichletMeasure b] := by
    rw [h]
  rw [TauCeti.Probability.variance_eval_dirichletMeasure ha i₀,
    TauCeti.Probability.variance_eval_dirichletMeasure hb i₀] at hvar
  have hsub_a : 0 < (∑ k, a k) - a i₀ := by
    have hle : a i₀ + a j₀ ≤ ∑ k, a k := by
      have hpair : ∑ k ∈ ({i₀, j₀} : Finset ι), a k ≤ ∑ k, a k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ (ha k).le
      rwa [Finset.sum_pair hij] at hpair
    linarith [ha j₀]
  have hratio_sq :
      a i₀ * ((∑ k, a k) - a i₀) / (∑ k, a k) ^ 2 =
        b i₀ * ((∑ k, b k) - b i₀) / (∑ k, b k) ^ 2 := by
    have hm0 := hmean i₀
    calc a i₀ * ((∑ k, a k) - a i₀) / (∑ k, a k) ^ 2
        = (a i₀ / ∑ k, a k) * (1 - a i₀ / ∑ k, a k) := by field_simp [hSa.ne']
      _ = (b i₀ / ∑ k, b k) * (1 - b i₀ / ∑ k, b k) := by rw [hm0]
      _ = b i₀ * ((∑ k, b k) - b i₀) / (∑ k, b k) ^ 2 := by field_simp [hSb.ne']
  have hc_pos : 0 < a i₀ * ((∑ k, a k) - a i₀) / (∑ k, a k) ^ 2 :=
    div_pos (mul_pos (ha i₀) hsub_a) (sq_pos_of_pos hSa)
  have hvar_split :
      (a i₀ * ((∑ k, a k) - a i₀) / (∑ k, a k) ^ 2) / ((∑ k, a k) + 1) =
        (b i₀ * ((∑ k, b k) - b i₀) / (∑ k, b k) ^ 2) / ((∑ k, b k) + 1) := by
    rw [div_div, div_div]
    exact hvar
  rw [← hratio_sq] at hvar_split
  have hS_eq : ∑ k, a k = ∑ k, b k := by
    have hSa1 : (∑ k, a k) + 1 ≠ 0 := by linarith
    have hSb1 : (∑ k, b k) + 1 ≠ 0 := by linarith
    field_simp [hc_pos.ne', hSa1, hSb1] at hvar_split
    have hden : (∑ k, a k) + 1 = (∑ k, b k) + 1 :=
      mul_left_cancel₀ (ha i₀).ne' hvar_split.symm
    linarith
  ext i
  have hmi := hmean i
  rw [hS_eq] at hmi
  exact (div_left_inj₀ hSb.ne').mp hmi

/-- **Definiteness of Dirichlet Kullback–Leibler divergence**: on a nontrivial finite index set
(`|ι| ≥ 2`), `dirichletKLDiv a b = 0 ↔ a = b` for strictly positive parameter vectors. -/
theorem dirichletKLDiv_eq_zero_iff [Nontrivial ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    dirichletKLDiv a b = 0 ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact dirichletKLDiv_self a⟩
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure b) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure hb
  have hkl : InformationTheory.klDiv (TauCeti.Probability.dirichletMeasure a)
      (TauCeti.Probability.dirichletMeasure b) = 0 := by
    rw [klDiv_dirichletMeasure ha hb, h, ENNReal.ofReal_zero]
  exact dirichletMeasure_injective_of_pos ha hb (InformationTheory.klDiv_eq_zero_iff.mp hkl)

/-- **Closed-form Jeffreys divergence of Dirichlet measures**: for positive shape parameters
`a, b : ι → ℝ` on a nonempty finite index set `ι`,
`jeffreysDiv (dirichletMeasure a) (dirichletMeasure b) = ENNReal.ofReal (dirichletJeffreysDiv a b)`.
-/
theorem jeffreysDiv_dirichletMeasure [Nonempty ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    InformationTheory.jeffreysDiv (TauCeti.Probability.dirichletMeasure a)
        (TauCeti.Probability.dirichletMeasure b) =
      ENNReal.ofReal (dirichletJeffreysDiv a b) := by
  rw [InformationTheory.jeffreysDiv_def, klDiv_dirichletMeasure ha hb,
    klDiv_dirichletMeasure hb ha,
    ← ENNReal.ofReal_add (dirichletKLDiv_nonneg ha hb) (dirichletKLDiv_nonneg hb ha),
    dirichletJeffreysDiv_eq_add_dirichletKLDiv ha hb]

/-- The Jeffreys divergence between two nondegenerate Dirichlet laws is finite. -/
theorem jeffreysDiv_dirichletMeasure_ne_top [Nonempty ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    InformationTheory.jeffreysDiv (TauCeti.Probability.dirichletMeasure a)
        (TauCeti.Probability.dirichletMeasure b) ≠ ∞ := by
  rw [jeffreysDiv_dirichletMeasure ha hb]
  exact ENNReal.ofReal_ne_top

/-- Real-valued Jeffreys divergence between two nondegenerate Dirichlet laws. -/
theorem toReal_jeffreysDiv_dirichletMeasure [Nonempty ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    (InformationTheory.jeffreysDiv (TauCeti.Probability.dirichletMeasure a)
        (TauCeti.Probability.dirichletMeasure b)).toReal =
      dirichletJeffreysDiv a b := by
  rw [dirichletJeffreysDiv_eq_add_dirichletKLDiv ha hb,
    ← toReal_klDiv_dirichletMeasure ha hb, ← toReal_klDiv_dirichletMeasure hb ha,
    InformationTheory.jeffreysDiv_def,
    ENNReal.toReal_add (klDiv_dirichletMeasure_ne_top ha hb)
      (klDiv_dirichletMeasure_ne_top hb ha)]

/-- Nonnegativity of `dirichletJeffreysDiv` for positive shape parameters on a nonempty finite
index set. -/
theorem dirichletJeffreysDiv_nonneg [Nonempty ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    0 ≤ dirichletJeffreysDiv a b := by
  rw [dirichletJeffreysDiv_eq_add_dirichletKLDiv ha hb]
  exact add_nonneg (dirichletKLDiv_nonneg ha hb) (dirichletKLDiv_nonneg hb ha)

/-- **Definiteness of Dirichlet Jeffreys divergence**: on a nontrivial finite index set
(`|ι| ≥ 2`), `dirichletJeffreysDiv a b = 0 ↔ a = b` for strictly positive parameter vectors. -/
theorem dirichletJeffreysDiv_eq_zero_iff [Nontrivial ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    dirichletJeffreysDiv a b = 0 ↔ a = b := by
  rw [dirichletJeffreysDiv_eq_add_dirichletKLDiv ha hb,
    add_eq_zero_iff_of_nonneg (dirichletKLDiv_nonneg ha hb) (dirichletKLDiv_nonneg hb ha),
    dirichletKLDiv_eq_zero_iff ha hb, dirichletKLDiv_eq_zero_iff hb ha]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h.symm⟩⟩

end MeasureBridge

/-! ### Beta distribution specialization and three-dimensional benchmark -/

section BetaAndBenchmark

private noncomputable def betaChartEquiv : ({i : Fin 2 // i ≠ 1} → ℝ) ≃ᵐ ℝ where
  toFun x := x ⟨0, by decide⟩
  invFun t := fun _ ↦ t
  left_inv x := by
    ext ⟨i, hi⟩
    fin_cases i
    · rfl
    · exact absurd rfl hi
  right_inv _ := rfl
  measurable_toFun := measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.mpr fun _ ↦ measurable_id

private lemma measurePreserving_betaChartEquiv :
    MeasurePreserving betaChartEquiv
      (MeasureTheory.volume : Measure ({i : Fin 2 // i ≠ 1} → ℝ))
      (MeasureTheory.volume : Measure ℝ) := by
  let _ : Unique {i : Fin 2 // i ≠ 1} :=
    ⟨⟨⟨0, by decide⟩⟩, fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp at hi ⊢⟩
  have hpi : (MeasureTheory.volume : Measure ({i : Fin 2 // i ≠ 1} → ℝ)) =
      Measure.pi (fun _ : {i : Fin 2 // i ≠ 1} ↦ (MeasureTheory.volume : Measure ℝ)) := rfl
  rw [hpi]
  exact volume_preserving_piUnique (fun _ : {i : Fin 2 // i ≠ 1} ↦ ℝ)

private lemma dirichletChartPDF_fin_two_eq_betaPDF (α β : ℝ) (x : {i : Fin 2 // i ≠ 1} → ℝ) :
    TauCeti.Probability.dirichletChartPDF (![α, β] : Fin 2 → ℝ) 1 x =
      betaPDF α β (betaChartEquiv x) := by
  have huniv : (Finset.univ : Finset {i : Fin 2 // i ≠ 1}) = {⟨0, by decide⟩} := by
    ext ⟨i, hi⟩
    fin_cases i
    · simp
    · exact absurd rfl hi
  have hreg : (x ∈ TauCeti.Probability.dirichletChartRegion (1 : Fin 2)) ↔
      (0 < betaChartEquiv x ∧ betaChartEquiv x < 1) := by
    rw [TauCeti.Probability.mem_dirichletChartRegion_iff, huniv, Finset.sum_singleton]
    refine ⟨fun ⟨h0, h1⟩ ↦ ⟨h0 ⟨0, by decide⟩, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨fun ⟨i, hi⟩ ↦ ?_, h1⟩⟩
    fin_cases i
    · exact h0
    · exact absurd rfl hi
  by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion (1 : Fin 2)
  · rw [TauCeti.Probability.dirichletChartPDF_of_mem _ hx, betaPDF_of_pos_lt_one
      (hreg.mp hx).1 (hreg.mp hx).2, huniv, Finset.prod_singleton, Finset.sum_singleton,
      Fin.prod_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, betaChartEquiv, Equiv.coe_fn_mk,
      MeasurableEquiv.coe_mk, beta]
    congr 1
    field_simp
  · rw [TauCeti.Probability.dirichletChartPDF_of_notMem _ hx, betaPDF_eq,
      ite_eq_right (mt hreg.mpr hx), ENNReal.ofReal_zero]

private lemma map_dirichletChartMeasure_fin_two (α β : ℝ) :
    (dirichletChartMeasure (![α, β] : Fin 2 → ℝ) 1).map betaChartEquiv =
      betaMeasure α β := by
  ext s hs
  rw [Measure.map_apply betaChartEquiv.measurable hs, dirichletChartMeasure,
    withDensity_apply _ (betaChartEquiv.measurable hs), betaMeasure, withDensity_apply _ hs]
  simp_rw [dirichletChartPDF_fin_two_eq_betaPDF]
  exact (measurePreserving_betaChartEquiv.setLIntegral_comp_emb
    betaChartEquiv.measurableEmbedding (betaPDF α β) (betaChartEquiv ⁻¹' s)).trans
      (by rw [betaChartEquiv.image_preimage])

/-- **Closed-form Kullback–Leibler divergence of Beta measures**: for `α₁, β₁, α₂, β₂ > 0`,
`klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂) = ENNReal.ofReal (betaKLDiv α₁ β₁ α₂ β₂)`. -/
theorem klDiv_betaMeasure {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    InformationTheory.klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂) =
      ENNReal.ofReal (betaKLDiv α₁ β₁ α₂ β₂) := by
  have ha : ∀ i : Fin 2, 0 < (![α₁, β₁] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> assumption
  have hb : ∀ i : Fin 2, 0 < (![α₂, β₂] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> assumption
  have : IsProbabilityMeasure (dirichletChartMeasure (![α₁, β₁] : Fin 2 → ℝ) 1) :=
    isProbabilityMeasure_dirichletChartMeasure ha 1
  have : IsProbabilityMeasure (dirichletChartMeasure (![α₂, β₂] : Fin 2 → ℝ) 1) :=
    isProbabilityMeasure_dirichletChartMeasure hb 1
  have : IsProbabilityMeasure (betaMeasure α₁ β₁) := isProbabilityMeasureBeta hα₁ hβ₁
  have : IsProbabilityMeasure (betaMeasure α₂ β₂) := isProbabilityMeasureBeta hα₂ hβ₂
  have hchart :
      InformationTheory.klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂) =
        InformationTheory.klDiv
          (dirichletChartMeasure (![α₁, β₁] : Fin 2 → ℝ) 1)
          (dirichletChartMeasure (![α₂, β₂] : Fin 2 → ℝ) 1) := by
    rw [← map_dirichletChartMeasure_fin_two α₁ β₁, ← map_dirichletChartMeasure_fin_two α₂ β₂]
    refine le_antisymm
      (InformationTheory.klDiv_map_le
        (μ := dirichletChartMeasure (![α₁, β₁] : Fin 2 → ℝ) 1)
        (ν := dirichletChartMeasure (![α₂, β₂] : Fin 2 → ℝ) 1)
        betaChartEquiv.measurable) ?_
    calc InformationTheory.klDiv
            (dirichletChartMeasure (![α₁, β₁] : Fin 2 → ℝ) 1)
            (dirichletChartMeasure (![α₂, β₂] : Fin 2 → ℝ) 1)
        = InformationTheory.klDiv
            (((dirichletChartMeasure (![α₁, β₁] : Fin 2 → ℝ) 1).map betaChartEquiv).map
              betaChartEquiv.symm)
            (((dirichletChartMeasure (![α₂, β₂] : Fin 2 → ℝ) 1).map betaChartEquiv).map
              betaChartEquiv.symm) := by
          simp [Measure.map_map betaChartEquiv.symm.measurable betaChartEquiv.measurable]
      _ ≤ InformationTheory.klDiv
            ((dirichletChartMeasure (![α₁, β₁] : Fin 2 → ℝ) 1).map betaChartEquiv)
            ((dirichletChartMeasure (![α₂, β₂] : Fin 2 → ℝ) 1).map betaChartEquiv) :=
          InformationTheory.klDiv_map_le
            (μ := (dirichletChartMeasure (![α₁, β₁] : Fin 2 → ℝ) 1).map betaChartEquiv)
            (ν := (dirichletChartMeasure (![α₂, β₂] : Fin 2 → ℝ) 1).map betaChartEquiv)
            betaChartEquiv.symm.measurable
  rw [hchart, (klDiv_dirichletChartMeasure_and_nonneg ha hb 1).1, dirichletKLDiv_fin_two]

/-- The Kullback–Leibler divergence between two nondegenerate Beta laws is finite. -/
theorem klDiv_betaMeasure_ne_top {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    InformationTheory.klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂) ≠ ∞ := by
  rw [klDiv_betaMeasure hα₁ hβ₁ hα₂ hβ₂]
  exact ENNReal.ofReal_ne_top

/-- Real-valued Kullback–Leibler divergence between two nondegenerate Beta laws. -/
theorem toReal_klDiv_betaMeasure {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    (InformationTheory.klDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂)).toReal =
      betaKLDiv α₁ β₁ α₂ β₂ := by
  have ha : ∀ i : Fin 2, 0 < (![α₁, β₁] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> assumption
  have hb : ∀ i : Fin 2, 0 < (![α₂, β₂] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> assumption
  rw [← dirichletKLDiv_fin_two, ← toReal_klDiv_dirichletMeasure ha hb,
    klDiv_betaMeasure hα₁ hβ₁ hα₂ hβ₂, klDiv_dirichletMeasure ha hb, dirichletKLDiv_fin_two]

/-- Nonnegativity of `betaKLDiv` for positive parameters. -/
theorem betaKLDiv_nonneg {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    0 ≤ betaKLDiv α₁ β₁ α₂ β₂ := by
  have ha : ∀ i : Fin 2, 0 < (![α₁, β₁] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> assumption
  have hb : ∀ i : Fin 2, 0 < (![α₂, β₂] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> assumption
  rw [← dirichletKLDiv_fin_two]
  exact dirichletKLDiv_nonneg ha hb

/-- Definiteness of `betaKLDiv`: for positive parameters, `betaKLDiv α₁ β₁ α₂ β₂ = 0` iff
`α₁ = α₂ ∧ β₁ = β₂`. -/
theorem betaKLDiv_eq_zero_iff {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    betaKLDiv α₁ β₁ α₂ β₂ = 0 ↔ α₁ = α₂ ∧ β₁ = β₂ := by
  have ha : ∀ i : Fin 2, 0 < (![α₁, β₁] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> assumption
  have hb : ∀ i : Fin 2, 0 < (![α₂, β₂] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> assumption
  rw [← dirichletKLDiv_fin_two, dirichletKLDiv_eq_zero_iff ha hb]
  refine ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1⟩, fun ⟨hα, hβ⟩ ↦ ?_⟩
  ext i
  fin_cases i <;> assumption

/-- **Closed-form Jeffreys divergence of Beta measures**: for `α₁, β₁, α₂, β₂ > 0`,
`jeffreysDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂)` equals
`ENNReal.ofReal (betaJeffreysDiv α₁ β₁ α₂ β₂)`. -/
theorem jeffreysDiv_betaMeasure {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    InformationTheory.jeffreysDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂) =
      ENNReal.ofReal (betaJeffreysDiv α₁ β₁ α₂ β₂) := by
  rw [InformationTheory.jeffreysDiv_def, klDiv_betaMeasure hα₁ hβ₁ hα₂ hβ₂,
    klDiv_betaMeasure hα₂ hβ₂ hα₁ hβ₁,
    ← ENNReal.ofReal_add (betaKLDiv_nonneg hα₁ hβ₁ hα₂ hβ₂) (betaKLDiv_nonneg hα₂ hβ₂ hα₁ hβ₁),
    betaJeffreysDiv_eq_add_betaKLDiv hα₁ hβ₁ hα₂ hβ₂]

/-- The Jeffreys divergence between two nondegenerate Beta laws is finite. -/
theorem jeffreysDiv_betaMeasure_ne_top {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    InformationTheory.jeffreysDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂) ≠ ∞ := by
  rw [jeffreysDiv_betaMeasure hα₁ hβ₁ hα₂ hβ₂]
  exact ENNReal.ofReal_ne_top

/-- Real-valued Jeffreys divergence between two nondegenerate Beta laws. -/
theorem toReal_jeffreysDiv_betaMeasure {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    (InformationTheory.jeffreysDiv (betaMeasure α₁ β₁) (betaMeasure α₂ β₂)).toReal =
      betaJeffreysDiv α₁ β₁ α₂ β₂ := by
  rw [betaJeffreysDiv_eq_add_betaKLDiv hα₁ hβ₁ hα₂ hβ₂,
    ← toReal_klDiv_betaMeasure hα₁ hβ₁ hα₂ hβ₂, ← toReal_klDiv_betaMeasure hα₂ hβ₂ hα₁ hβ₁,
    InformationTheory.jeffreysDiv_def,
    ENNReal.toReal_add (klDiv_betaMeasure_ne_top hα₁ hβ₁ hα₂ hβ₂)
      (klDiv_betaMeasure_ne_top hα₂ hβ₂ hα₁ hβ₁)]

/-- Nonnegativity of `betaJeffreysDiv` for positive parameters. -/
theorem betaJeffreysDiv_nonneg {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    0 ≤ betaJeffreysDiv α₁ β₁ α₂ β₂ := by
  rw [betaJeffreysDiv_eq_add_betaKLDiv hα₁ hβ₁ hα₂ hβ₂]
  exact add_nonneg (betaKLDiv_nonneg hα₁ hβ₁ hα₂ hβ₂) (betaKLDiv_nonneg hα₂ hβ₂ hα₁ hβ₁)

/-- Definiteness of `betaJeffreysDiv`: for positive parameters, `betaJeffreysDiv α₁ β₁ α₂ β₂ = 0`
iff `α₁ = α₂ ∧ β₁ = β₂`. -/
theorem betaJeffreysDiv_eq_zero_iff {α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    betaJeffreysDiv α₁ β₁ α₂ β₂ = 0 ↔ α₁ = α₂ ∧ β₁ = β₂ := by
  rw [betaJeffreysDiv_eq_add_betaKLDiv hα₁ hβ₁ hα₂ hβ₂,
    add_eq_zero_iff_of_nonneg (betaKLDiv_nonneg hα₁ hβ₁ hα₂ hβ₂)
      (betaKLDiv_nonneg hα₂ hβ₂ hα₁ hβ₁),
    betaKLDiv_eq_zero_iff hα₁ hβ₁ hα₂ hβ₂, betaKLDiv_eq_zero_iff hα₂ hβ₂ hα₁ hβ₁]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun ⟨hα, hβ⟩ ↦ ⟨⟨hα, hβ⟩, ⟨hα.symm, hβ.symm⟩⟩⟩

private lemma digamma_two_eq : Real.digamma 2 = Real.digamma 1 + 1 := by
  have h1 : ∀ m : ℕ, (1 : ℝ) ≠ -(m : ℝ) := fun m ↦ by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h := Real.digamma_apply_add_one h1
  norm_num at h
  exact h

private lemma digamma_three_eq : Real.digamma 3 = Real.digamma 1 + 3 / 2 := by
  have h2 : ∀ m : ℕ, (2 : ℝ) ≠ -(m : ℝ) := fun m ↦ by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h := Real.digamma_apply_add_one h2
  norm_num [digamma_two_eq] at h
  linarith

private lemma digamma_four_eq : Real.digamma 4 = Real.digamma 1 + 11 / 6 := by
  have h3 : ∀ m : ℕ, (3 : ℝ) ≠ -(m : ℝ) := fun m ↦ by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h := Real.digamma_apply_add_one h3
  norm_num [digamma_three_eq] at h
  linarith

/-- **Three-dimensional Dirichlet KL benchmark**: between `Dirichlet(1, 1, 1)` and
`Dirichlet(2, 1, 1)`, `dirichletKLDiv ![1, 1, 1] ![2, 1, 1] = 3 / 2 - Real.log 3` and
`dirichletKLDiv ![2, 1, 1] ![1, 1, 1] = Real.log 3 - 5 / 6`. -/
theorem dirichletKLDiv_fin_three_benchmark :
    dirichletKLDiv (![1, 1, 1] : Fin 3 → ℝ) (![2, 1, 1] : Fin 3 → ℝ) = 3 / 2 - Real.log 3 ∧
      dirichletKLDiv (![2, 1, 1] : Fin 3 → ℝ) (![1, 1, 1] : Fin 3 → ℝ) = Real.log 3 - 5 / 6 := by
  have hBa : mvBeta (![1, 1, 1] : Fin 3 → ℝ) = 1 / 2 := by
    rw [mvBeta_def, Fin.prod_univ_three, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Real.Gamma_one]
    have hG3 : Real.Gamma (1 + 1 + 1) = 2 := by
      rw [show (1 + 1 + 1 : ℝ) = (2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
      norm_num
    rw [hG3]
    norm_num
  have hBb : mvBeta (![2, 1, 1] : Fin 3 → ℝ) = 1 / 6 := by
    rw [mvBeta_def, Fin.prod_univ_three, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Real.Gamma_one]
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    have hG4 : Real.Gamma (2 + 1 + 1) = 6 := by
      rw [show (2 + 1 + 1 : ℝ) = (3 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (3 : ℝ) = (2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG2]
      norm_num
    rw [hG2, hG4]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [dirichletKLDiv_def, hBa, hBb, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    have hsum3 : (1 + 1 + 1 : ℝ) = 3 := by norm_num
    have hdiv : ((1 / 6 : ℝ) / (1 / 2)) = 3⁻¹ := by norm_num
    rw [hsum3, hdiv, Real.log_inv, digamma_three_eq]
    ring
  · rw [dirichletKLDiv_def, hBa, hBb, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    have hsum4 : (2 + 1 + 1 : ℝ) = 4 := by norm_num
    have hdiv : ((1 / 2 : ℝ) / (1 / 6)) = 3 := by norm_num
    rw [hsum4, hdiv, digamma_two_eq, digamma_four_eq]
    ring

/-- **Three-dimensional Dirichlet Jeffreys benchmark**: all digamma and logarithmic terms
cancel between `Dirichlet(1, 1, 1)` and `Dirichlet(2, 1, 1)`, yielding the exact rational
Jeffreys divergence `2 / 3 > 0`. -/
theorem dirichletJeffreysDiv_fin_three_benchmark :
    dirichletJeffreysDiv (![1, 1, 1] : Fin 3 → ℝ) (![2, 1, 1] : Fin 3 → ℝ) = 2 / 3 ∧
      0 < dirichletJeffreysDiv (![1, 1, 1] : Fin 3 → ℝ) (![2, 1, 1] : Fin 3 → ℝ) := by
  have ha : ∀ i : Fin 3, 0 < (![1, 1, 1] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hb : ∀ i : Fin 3, 0 < (![2, 1, 1] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  obtain ⟨h1, h2⟩ := dirichletKLDiv_fin_three_benchmark
  have heq : dirichletJeffreysDiv (![1, 1, 1] : Fin 3 → ℝ) (![2, 1, 1] : Fin 3 → ℝ) = 2 / 3 := by
    rw [dirichletJeffreysDiv_eq_add_dirichletKLDiv ha hb, h1, h2]
    ring
  exact ⟨heq, by linarith⟩

end BetaAndBenchmark

end ProbabilityTheory
