module

public import PaperLib.Topology.LocallyCompactGroupLie.DirectIntegral
public import PaperLib.Topology.TopologicalGroup.HeisenbergPlancherel.GaussianKernel
public import Mathlib.Analysis.VonNeumannAlgebra.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.VonNeumannAlgebra.Adjoin

/-!
# Integrated Gaussian Twisted Operators on the Heisenberg Group

This module proves the exact twisted-convolution identity for frequency-localized Gaussian kernels
on `HeisenbergGroupN 1` and develops the corresponding integrated operators `gaussianTwistedOp`
for strongly continuous unitary representations, including membership in the generated von Neumann
algebra, adjoints, the exact sandwich multiplication identity, and five-factor commutativity.

## Main declarations

- `PaperLib.HeisenbergGroupN.integral_gaussianTwistedKernel_mul_left_translate`
- `PaperLib.HeisenbergGroupN.gaussianTwistedOp`,
  `PaperLib.HeisenbergGroupN.gaussianTwistedOp_apply`,
  `PaperLib.HeisenbergGroupN.gaussianTwistedOp_mem_adjoin`,
  `PaperLib.HeisenbergGroupN.star_gaussianTwistedOp`,
  `PaperLib.HeisenbergGroupN.gaussianTwistedOp_mul_rep_mul`,
  `PaperLib.HeisenbergGroupN.gaussianTwistedOp_mul_rep_mul_comm`
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace

namespace PaperLib.HeisenbergGroupN

open _root_.HeisenbergGroupN

local instance instSigmaFiniteVolumeHeisenbergOneOp :
    SigmaFinite (volume : Measure (HeisenbergGroupN 1)) := by
  have h := measurePreserving_measurableEquivRealTriple.symm
  rw [← h.map_eq]
  exact MeasurableEquiv.sigmaFinite_map measurableEquivRealTriple.symm

private theorem integral_gaussian_shift_phase {α lam A C : ℝ} (hα : α = |lam|) (hlam : lam ≠ 0) :
    ∫ t : ℝ, Complex.exp ((-(α * (t ^ 2 + (A - t) ^ 2) : ℝ) : ℂ) +
        ((2 * lam * C * t : ℝ) : ℂ) * Complex.I) =
      (((Real.pi / (2 * α) : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) *
        Complex.exp ((-(α * (A ^ 2 + C ^ 2) / 2 : ℝ) : ℂ) +
          ((lam * A * C : ℝ) : ℂ) * Complex.I) := by
  have hα_pos : 0 < α := by rw [hα]; exact abs_pos.mpr hlam
  have hlam_sq : lam ^ 2 = α ^ 2 := by rw [hα, sq_abs]
  have hshift : ∫ t : ℝ, Complex.exp ((-(α * (t ^ 2 + (A - t) ^ 2) : ℝ) : ℂ) +
      ((2 * lam * C * t : ℝ) : ℂ) * Complex.I) =
      ∫ u : ℝ, Complex.exp ((-(2 * α : ℝ) : ℂ) * (u : ℂ) ^ 2 +
        ((2 * lam * C : ℝ) : ℂ) * Complex.I * (u : ℂ) +
        ((-(α * A ^ 2 / 2 : ℝ) : ℂ) + ((lam * A * C : ℝ) : ℂ) * Complex.I)) := by
    rw [← integral_add_right_eq_self _ (A / 2)]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only; congr 1; push_cast; ring
  rw [hshift]
  have hb : ((-(2 * α : ℝ) : ℂ)).re < 0 := by simp; linarith
  rw [integral_cexp_quadratic hb (((2 * lam * C : ℝ) : ℂ) * Complex.I)
    ((-(α * A ^ 2 / 2 : ℝ) : ℂ) + ((lam * A * C : ℝ) : ℂ) * Complex.I)]
  have hbase : (Real.pi : ℂ) / -(-(2 * α : ℝ) : ℂ) = ((Real.pi / (2 * α) : ℝ) : ℂ) := by
    rw [neg_neg]; push_cast; rfl
  rw [hbase]
  congr 1; congr 1
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  have hlam_sq_c : (lam : ℂ) ^ 2 = (α : ℂ) ^ 2 := by exact_mod_cast hlam_sq
  have hnum : (((2 * lam * C : ℝ) : ℂ) * Complex.I) ^ 2 / (4 * (-(2 * α : ℝ) : ℂ)) =
      ((α * C ^ 2 / 2 : ℝ) : ℂ) := by
    have h1 : (((2 * lam * C : ℝ) : ℂ) * Complex.I) ^ 2 = -4 * (α : ℂ) ^ 2 * (C : ℂ) ^ 2 := by
      push_cast; linear_combination -4 * (C : ℂ) ^ 2 * hlam_sq_c +
        4 * (lam : ℂ) ^ 2 * (C : ℂ) ^ 2 * Complex.I_sq
    rw [h1]; push_cast; field_simp [hα_ne]
  rw [hnum]; push_cast; ring

/-- **Twisted convolution formula** for frequency-localized Gaussian kernels on
`HeisenbergGroupN 1`: convolving `gaussianTwistedKernel φ₁` with a left translate by `g₀` of
`gaussianTwistedKernel φ₂` yields the Gaussian twisted kernel of the frequency-multiplied damped
profile `λ ↦ φ₁(λ) φ₂(λ) e^{i λ g₀.τ} e^{-|λ|(g₀.x(0)² + g₀.y(0)²)}`. -/
theorem integral_gaussianTwistedKernel_mul_left_translate
    {φ₁ φ₂ : ℝ → ℂ} (h₁ : IsCompactAwayFromZero φ₁) (h₂ : IsCompactAwayFromZero φ₂)
    (g₀ u : HeisenbergGroupN 1) :
    ∫ η : HeisenbergGroupN 1,
        gaussianTwistedKernel φ₁ η * gaussianTwistedKernel φ₂ ((η * g₀)⁻¹ * u) =
      gaussianTwistedKernel
        (fun lam ↦ φ₁ lam * φ₂ lam * Complex.exp (((lam * g₀.τ : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-|lam| * (g₀.x 0 ^ 2 + g₀.y 0 ^ 2)) : ℝ) : ℂ)) u := by
  obtain ⟨h₁_cd, h₁_supp, h₁_zero⟩ := (isCompactAwayFromZero_iff φ₁).mp h₁
  obtain ⟨h₂_cd, h₂_supp, h₂_zero⟩ := (isCompactAwayFromZero_iff φ₂).mp h₂
  let x := u.x 0; let y := u.y 0; let τ := u.τ
  let x₀ := g₀.x 0; let y₀ := g₀.y 0; let τ₀ := g₀.τ
  have hcoord : ∀ x₁ y₁ τ₁ : ℝ,
      let η : HeisenbergGroupN 1 := ⟨EuclideanSpace.single 0 x₁, EuclideanSpace.single 0 y₁, τ₁⟩
      (((η * g₀)⁻¹ * u).x 0 = x - x₀ - x₁) ∧
      (((η * g₀)⁻¹ * u).y 0 = y - y₀ - y₁) ∧
      (((η * g₀)⁻¹ * u).τ = τ - τ₁ - τ₀ +
        2 * (-x₁ * (y + y₀) + y₁ * (x + x₀) + x * y₀ - x₀ * y)) := by
    intro x₁ y₁ τ₁
    have hinner : ∀ a b : EuclideanSpace ℝ (Fin 1), inner ℝ a b = a 0 * b 0 := fun a b ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
      simp [mul_comm]
    refine ⟨?_, ?_, ?_⟩
    · simp only [mul_x, inv_x, PiLp.add_apply, PiLp.neg_apply, PiLp.single_apply, ↓reduceIte,
        x, x₀]; ring
    · simp only [mul_y, inv_y, PiLp.add_apply, PiLp.neg_apply, PiLp.single_apply, ↓reduceIte,
        y, y₀]; ring
    · simp only [mul_τ, inv_τ, inv_x, inv_y, mul_x, mul_y, hinner, PiLp.add_apply, PiLp.neg_apply,
        PiLp.single_apply, ↓reduceIte, x, y, τ, x₀, y₀, τ₀]; ring
  rw [integral_heisenbergOne_eq_prod]
  let K₁ : ℝ → ℝ → ℝ → ℂ := fun x₁ y₁ τ₁ ↦
    gaussianTwistedKernel φ₁ ⟨EuclideanSpace.single 0 x₁, EuclideanSpace.single 0 y₁, τ₁⟩
  let g₂ : ℝ → ℝ → ℝ → ℂ := fun x₁ y₁ lam ↦
    φ₂ lam *
      ((((2 * |lam| / Real.pi) *
        Real.exp (-|lam| * ((x - x₀ - x₁) ^ 2 + (y - y₀ - y₁) ^ 2)) : ℝ) : ℂ)) *
      Complex.exp (-((lam * (τ - τ₀ + 2 * (x * y₀ - x₀ * y)) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((2 * lam * (x₁ * (y + y₀) - y₁ * (x + x₀)) : ℝ) : ℂ) * Complex.I)
  have hK₂_expand : ∀ x₁ y₁ τ₁ : ℝ,
      gaussianTwistedKernel φ₂
        ((⟨EuclideanSpace.single 0 x₁, EuclideanSpace.single 0 y₁, τ₁⟩ * g₀)⁻¹ * u) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ lam : ℝ, g₂ x₁ y₁ lam * Complex.exp (((lam * τ₁ : ℝ) : ℂ) * Complex.I) := by
    intro x₁ y₁ τ₁
    obtain ⟨hx', hy', hτ'⟩ := hcoord x₁ y₁ τ₁
    rw [gaussianTwistedKernel_def, hx', hy', hτ']
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
    dsimp [g₂]
    simp only [mul_assoc, ← Complex.exp_add]
    congr 2; congr 1; push_cast; ring
  have hjoint_int : Integrable (fun q : (ℝ × ℝ × ℝ) × ℝ ↦
      K₁ q.1.1 q.1.2.1 q.1.2.2 * (g₂ q.1.1 q.1.2.1 q.2 *
        Complex.exp (((q.2 * q.1.2.2 : ℝ) : ℂ) * Complex.I))) volume := by
    have hK₁_int : Integrable (fun p : ℝ × ℝ × ℝ ↦ K₁ p.1 p.2.1 p.2.2) volume := by
      have h := measurePreserving_measurableEquivRealTriple.symm.integrable_comp_of_integrable
        (integrable_gaussianTwistedKernel h₁)
      exact h.congr (Eventually.of_forall fun p ↦ by simp [K₁,
        measurableEquivRealTriple_symm_apply])
    have hφ₂_int : Integrable (fun lam : ℝ ↦ ‖φ₂ lam‖ * (2 * |lam| / Real.pi)) volume :=
      (h₂_cd.continuous.norm.mul (by fun_prop)).integrable_of_hasCompactSupport
        (h₂_supp.comp_left norm_zero).mul_right
    have hcont_K₁ : Continuous (fun p : ℝ × ℝ × ℝ ↦ K₁ p.1 p.2.1 p.2.2) := by
      refine (continuous_gaussianTwistedKernel h₁).comp ?_
      have hsingle : Continuous (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) := by
        have h : (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) =
            fun r : ℝ ↦ r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
          ext r i; fin_cases i; simp
        rw [h]; exact continuous_id.smul continuous_const
      exact homeomorphProd.symm.continuous.comp
        ((hsingle.comp continuous_fst).prodMk
          ((hsingle.comp (continuous_fst.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_snd)))
    have hcont_g₂ : Continuous (fun q : (ℝ × ℝ × ℝ) × ℝ ↦
        g₂ q.1.1 q.1.2.1 q.2 * Complex.exp (((q.2 * q.1.2.2 : ℝ) : ℂ) * Complex.I)) := by
      have hφ₂c : Continuous φ₂ := h₂_cd.continuous
      dsimp [g₂]; fun_prop
    refine (hK₁_int.norm.mul_prod hφ₂_int).mono'
      ((hcont_K₁.comp continuous_fst).mul hcont_g₂).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    dsimp [g₂]
    rw [norm_mul, norm_mul, norm_mul, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hexp : Real.exp (-|q.2| * ((x - x₀ - q.1.1) ^ 2 + (y - y₀ - q.1.2.1) ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [abs_nonneg q.2, sq_nonneg (x - x₀ - q.1.1), sq_nonneg (y - y₀ - q.1.2.1)]
    have h2pos : 0 ≤ 2 * |q.2| / Real.pi := by positivity
    calc ‖K₁ q.1.1 q.1.2.1 q.1.2.2‖ *
          (‖φ₂ q.2‖ * ((2 * |q.2| / Real.pi) *
            Real.exp (-|q.2| * ((x - x₀ - q.1.1) ^ 2 + (y - y₀ - q.1.2.1) ^ 2))))
        ≤ ‖K₁ q.1.1 q.1.2.1 q.1.2.2‖ * (‖φ₂ q.2‖ * ((2 * |q.2| / Real.pi) * 1)) := by gcongr
      _ = ‖K₁ q.1.1 q.1.2.1 q.1.2.2‖ * (‖φ₂ q.2‖ * (2 * |q.2| / Real.pi)) := by ring
  have hlhs_eq : (∫ p : ℝ × ℝ × ℝ,
      K₁ p.1 p.2.1 p.2.2 * gaussianTwistedKernel φ₂
        ((⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1, p.2.2⟩ * g₀)⁻¹ * u)) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ lam : ℝ, ∫ x₁ : ℝ, ∫ y₁ : ℝ,
          g₂ x₁ y₁ lam * ∫ τ₁ : ℝ, K₁ x₁ y₁ τ₁ *
            Complex.exp (((lam * τ₁ : ℝ) : ℂ) * Complex.I) := by
    have h1 : (∫ p : ℝ × ℝ × ℝ,
        K₁ p.1 p.2.1 p.2.2 * gaussianTwistedKernel φ₂
          ((⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1, p.2.2⟩ * g₀)⁻¹ * u)) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ p : ℝ × ℝ × ℝ, ∫ lam : ℝ,
            K₁ p.1 p.2.1 p.2.2 * (g₂ p.1 p.2.1 lam *
              Complex.exp (((lam * p.2.2 : ℝ) : ℂ) * Complex.I)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [hK₂_expand, ← mul_assoc, mul_comm (K₁ p.1 p.2.1 p.2.2), mul_assoc, ← integral_const_mul]
    rw [h1, integral_integral_swap hjoint_int]
    congr 1
    refine integral_congr_ae (hjoint_int.prod_left_ae.mono fun lam hlam_int ↦ ?_)
    dsimp only
    change Integrable (fun x : ℝ × ℝ × ℝ ↦
      K₁ x.1 x.2.1 x.2.2 * (g₂ x.1 x.2.1 lam *
        Complex.exp (((lam * x.2.2 : ℝ) : ℂ) * Complex.I))) (volume.prod volume) at hlam_int
    rw [Measure.volume_eq_prod, integral_prod _ hlam_int]
    refine integral_congr_ae (hlam_int.prod_right_ae.mono fun x₁ hx₁_int ↦ ?_)
    dsimp only
    change Integrable (fun y : ℝ × ℝ ↦
      K₁ x₁ y.1 y.2 * (g₂ x₁ y.1 lam *
        Complex.exp (((lam * y.2 : ℝ) : ℂ) * Complex.I))) (volume.prod volume) at hx₁_int
    rw [Measure.volume_eq_prod, integral_prod _ hx₁_int]
    refine integral_congr_ae (Eventually.of_forall fun y₁ ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun τ₁ ↦ by dsimp only; ring)
  rw [hlhs_eq, gaussianTwistedKernel_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
  dsimp only
  by_cases hlam : lam = 0
  · subst hlam
    have hφ₁0 : φ₁ 0 = 0 := by by_contra h0; exact h₁_zero (subset_tsupport _ h0)
    simp [hφ₁0, g₂, K₁]
  · simp_rw [K₁, integral_gaussianTwistedKernel_mul_cexp h₁]
    let α : ℝ := |lam|
    have hα_pos : 0 < α := abs_pos.mpr hlam
    have hinner_eval : ∀ x₁ y₁ : ℝ,
        g₂ x₁ y₁ lam *
          (φ₁ lam * ((((2 * |lam| / Real.pi) * Real.exp (-|lam| * (x₁ ^ 2 + y₁ ^ 2)) : ℝ) : ℂ))) =
        (φ₁ lam * φ₂ lam * ((((2 * α / Real.pi) ^ 2 : ℝ) : ℂ)) *
          Complex.exp (-((lam * (τ - τ₀ + 2 * (x * y₀ - x₀ * y)) : ℝ) : ℂ) * Complex.I)) *
        (Complex.exp ((-(α * (x₁ ^ 2 + (x - x₀ - x₁) ^ 2) : ℝ) : ℂ) +
            ((2 * lam * (y + y₀) * x₁ : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((-(α * (y₁ ^ 2 + (y - y₀ - y₁) ^ 2) : ℝ) : ℂ) +
            ((2 * lam * (-(x + x₀)) * y₁ : ℝ) : ℂ) * Complex.I)) := by
      intro x₁ y₁
      dsimp [g₂, α]
      have h1 : ((Real.exp (-|lam| * ((x - x₀ - x₁) ^ 2 + (y - y₀ - y₁) ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-|lam| * (x₁ ^ 2 + y₁ ^ 2)) : ℝ) : ℂ) *
          Complex.exp (((2 * lam * (x₁ * (y + y₀) - y₁ * (x + x₀)) : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((-( |lam| * (x₁ ^ 2 + (x - x₀ - x₁) ^ 2) : ℝ) : ℂ) +
            ((2 * lam * (y + y₀) * x₁ : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((-( |lam| * (y₁ ^ 2 + (y - y₀ - y₁) ^ 2) : ℝ) : ℂ) +
            ((2 * lam * (-(x + x₀)) * y₁ : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
          ← Complex.exp_add]
        congr 1; push_cast; ring
      calc φ₂ lam *
              ((((2 * |lam| / Real.pi) *
                Real.exp (-|lam| * ((x - x₀ - x₁) ^ 2 + (y - y₀ - y₁) ^ 2)) : ℝ) : ℂ)) *
              Complex.exp (-((lam * (τ - τ₀ + 2 * (x * y₀ - x₀ * y)) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((2 * lam * (x₁ * (y + y₀) - y₁ * (x + x₀)) : ℝ) : ℂ) * Complex.I) *
              (φ₁ lam * ((((2 * |lam| / Real.pi) * Real.exp (-|lam| * (x₁ ^ 2 + y₁ ^ 2)) : ℝ) : ℂ)))
          = (φ₁ lam * φ₂ lam * ((((2 * |lam| / Real.pi) ^ 2 : ℝ) : ℂ)) *
              Complex.exp (-((lam * (τ - τ₀ + 2 * (x * y₀ - x₀ * y)) : ℝ) : ℂ) * Complex.I)) *
            (((Real.exp (-|lam| * ((x - x₀ - x₁) ^ 2 + (y - y₀ - y₁) ^ 2)) : ℝ) : ℂ) *
              ((Real.exp (-|lam| * (x₁ ^ 2 + y₁ ^ 2)) : ℝ) : ℂ) *
              Complex.exp (((2 * lam * (x₁ * (y + y₀) - y₁ * (x + x₀)) : ℝ) : ℂ) * Complex.I)) := by
            push_cast; ring
        _ = _ := by rw [h1]
    simp_rw [hinner_eval]
    simp_rw [integral_const_mul]
    rw [integral_mul_const]
    rw [integral_gaussian_shift_phase (α := α) rfl hlam,
      integral_gaussian_shift_phase (α := α) rfl hlam]
    have hsqrt : (((Real.pi / (2 * α) : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) *
        (((Real.pi / (2 * α) : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) =
        ((Real.pi / (2 * α) : ℝ) : ℂ) := by
      have hne : ((Real.pi / (2 * α) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      rw [← Complex.cpow_add _ _ hne]; norm_num
    have hcoef : ((((2 * α / Real.pi) ^ 2 : ℝ) : ℂ)) * ((Real.pi / (2 * α) : ℝ) : ℂ) =
        ((2 * α / Real.pi : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hα_pos.ne', hpi]
    have hexp_comb :
        Complex.exp (-((lam * (τ - τ₀ + 2 * (x * y₀ - x₀ * y)) : ℝ) : ℂ) * Complex.I) *
          (Complex.exp ((-(α * ((x - x₀) ^ 2 + (y + y₀) ^ 2) / 2 : ℝ) : ℂ) +
              ((lam * (x - x₀) * (y + y₀) : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((-(α * ((y - y₀) ^ 2 + (-(x + x₀)) ^ 2) / 2 : ℝ) : ℂ) +
              ((lam * (y - y₀) * (-(x + x₀)) : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((lam * τ₀ : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-α * (x₀ ^ 2 + y₀ ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-α * (x ^ 2 + y ^ 2)) : ℝ) : ℂ) *
          Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_exp, Complex.ofReal_exp,
        ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    calc (φ₁ lam * φ₂ lam * ((((2 * α / Real.pi) ^ 2 : ℝ) : ℂ)) *
            Complex.exp (-((lam * (τ - τ₀ + 2 * (x * y₀ - x₀ * y)) : ℝ) : ℂ) * Complex.I)) *
          ((((Real.pi / (2 * α) : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) *
              Complex.exp ((-(α * ((x - x₀) ^ 2 + (y + y₀) ^ 2) / 2 : ℝ) : ℂ) +
                ((lam * (x - x₀) * (y + y₀) : ℝ) : ℂ) * Complex.I) *
            ((((Real.pi / (2 * α) : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) *
              Complex.exp ((-(α * ((y - y₀) ^ 2 + (-(x + x₀)) ^ 2) / 2 : ℝ) : ℂ) +
                ((lam * (y - y₀) * (-(x + x₀)) : ℝ) : ℂ) * Complex.I)))
        = (φ₁ lam * φ₂ lam) *
            (((((2 * α / Real.pi) ^ 2 : ℝ) : ℂ)) *
              ((((Real.pi / (2 * α) : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) *
                (((Real.pi / (2 * α) : ℝ) : ℂ) ^ ((1 : ℂ) / 2)))) *
            (Complex.exp (-((lam * (τ - τ₀ + 2 * (x * y₀ - x₀ * y)) : ℝ) : ℂ) * Complex.I) *
              (Complex.exp ((-(α * ((x - x₀) ^ 2 + (y + y₀) ^ 2) / 2 : ℝ) : ℂ) +
                  ((lam * (x - x₀) * (y + y₀) : ℝ) : ℂ) * Complex.I) *
                Complex.exp ((-(α * ((y - y₀) ^ 2 + (-(x + x₀)) ^ 2) / 2 : ℝ) : ℂ) +
                  ((lam * (y - y₀) * (-(x + x₀)) : ℝ) : ℂ) * Complex.I))) := by ring
      _ = (φ₁ lam * φ₂ lam) * ((2 * α / Real.pi : ℝ) : ℂ) *
            (Complex.exp (((lam * τ₀ : ℝ) : ℂ) * Complex.I) *
              ((Real.exp (-α * (x₀ ^ 2 + y₀ ^ 2)) : ℝ) : ℂ) *
              ((Real.exp (-α * (x ^ 2 + y ^ 2)) : ℝ) : ℂ) *
              Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)) := by
            rw [hsqrt, hcoef, hexp_comb]
      _ = φ₁ lam * φ₂ lam * Complex.exp (((lam * τ₀ : ℝ) : ℂ) * Complex.I) *
            ((Real.exp (-|lam| * (x₀ ^ 2 + y₀ ^ 2)) : ℝ) : ℂ) *
            ((((2 * |lam| / Real.pi) * Real.exp (-|lam| * (x ^ 2 + y ^ 2)) : ℝ) : ℂ)) *
            Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I) := by
            dsimp [α]; push_cast; ring

/-! ### 5. Integrated Gaussian Twisted Operators -/

section IntegratedOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma norm_rep_apply {π : ContRepresentation ℂ (HeisenbergGroupN 1) H}
    (hπ : π.IsUnitary) (η : HeisenbergGroupN 1) (v : H) : ‖π η v‖ = ‖v‖ := by
  rw [← hπ.coe_toLinearIsometryEquiv η]
  exact (hπ.toLinearIsometryEquiv η).norm_map v

private theorem integrable_kernel_smul_rep {π : ContRepresentation ℂ (HeisenbergGroupN 1) H}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    {k : HeisenbergGroupN 1 → ℂ} (hk : Integrable k (volume : Measure (HeisenbergGroupN 1)))
    (v : H) :
    Integrable (fun η : HeisenbergGroupN 1 ↦ k η • π η v)
      (volume : Measure (HeisenbergGroupN 1)) := by
  have hmeas : AEStronglyMeasurable (fun η : HeisenbergGroupN 1 ↦ k η • π η v) volume :=
    hk.aestronglyMeasurable.smul (hcont v).aestronglyMeasurable
  refine (hk.norm.mul_const ‖v‖).mono' hmeas (Eventually.of_forall fun η ↦ ?_)
  rw [norm_smul, norm_rep_apply hπ]

/-- The bounded integrated operator
$E_\varphi = \int_{\mathbf{H}_1} K_\varphi(\eta)\,\pi(\eta)\,d\eta$
on a complex inner product space $H$, defined to be $0$ when the representation or kernel does
not satisfy the integrability hypotheses. -/
noncomputable def gaussianTwistedOp (π : ContRepresentation ℂ (HeisenbergGroupN 1) H)
    (φ : ℝ → ℂ) : H →L[ℂ] H := by
  classical
  exact if h : π.IsUnitary ∧ π.IsStronglyContinuous ∧
      Integrable (gaussianTwistedKernel φ) (volume : Measure (HeisenbergGroupN 1)) then
    LinearMap.mkContinuous
      { toFun := fun v ↦ ∫ η : HeisenbergGroupN 1, gaussianTwistedKernel φ η • π η v
        map_add' := fun v w ↦ by
          simp_rw [map_add, smul_add]
          exact integral_add (integrable_kernel_smul_rep h.1 h.2.1 h.2.2 v)
            (integrable_kernel_smul_rep h.1 h.2.1 h.2.2 w)
        map_smul' := fun c v ↦ by
          simp_rw [map_smul, smul_comm (gaussianTwistedKernel φ _), RingHom.id_apply]
          exact integral_smul c _ }
      (∫ η : HeisenbergGroupN 1, ‖gaussianTwistedKernel φ η‖)
      (fun v ↦ by
        calc ‖∫ η : HeisenbergGroupN 1, gaussianTwistedKernel φ η • π η v‖
            ≤ ∫ η : HeisenbergGroupN 1, ‖gaussianTwistedKernel φ η • π η v‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ η : HeisenbergGroupN 1, ‖gaussianTwistedKernel φ η‖ * ‖v‖ := by
              refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
              dsimp only; rw [norm_smul, norm_rep_apply h.1]
          _ = (∫ η : HeisenbergGroupN 1, ‖gaussianTwistedKernel φ η‖) * ‖v‖ :=
              integral_mul_const _ _)
  else 0

/-- Pointwise Bochner-integral evaluation of `gaussianTwistedOp π φ` whenever
`gaussianTwistedKernel φ` is integrable on `HeisenbergGroupN 1`. -/
theorem gaussianTwistedOp_apply_of_integrable
    {π : ContRepresentation ℂ (HeisenbergGroupN 1) H}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    {φ : ℝ → ℂ} (hφ : Integrable (gaussianTwistedKernel φ) (volume : Measure (HeisenbergGroupN 1)))
    (v : H) :
    gaussianTwistedOp π φ v =
      ∫ η : HeisenbergGroupN 1, gaussianTwistedKernel φ η • π η v := by
  classical
  simp only [gaussianTwistedOp, hπ, hcont, hφ, and_self, ↓reduceDIte]
  rfl

/-- Pointwise evaluation formula for `PaperLib.HeisenbergGroupN.gaussianTwistedOp`. -/
theorem gaussianTwistedOp_apply
    {π : ContRepresentation ℂ (HeisenbergGroupN 1) H}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    {φ : ℝ → ℂ} (hφ : IsCompactAwayFromZero φ) (v : H) :
    gaussianTwistedOp π φ v =
      ∫ η : HeisenbergGroupN 1, gaussianTwistedKernel φ η • π η v :=
  gaussianTwistedOp_apply_of_integrable hπ hcont (integrable_gaussianTwistedKernel hφ) v

/-- Linearity of `gaussianTwistedOp π` under scalar multiplication of the profile. -/
theorem gaussianTwistedOp_smul
    {π : ContRepresentation ℂ (HeisenbergGroupN 1) H}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    (c : ℂ) {φ : ℝ → ℂ} (hφ : IsCompactAwayFromZero φ) :
    gaussianTwistedOp π (fun lam ↦ c * φ lam) = c • gaussianTwistedOp π φ := by
  ext v
  change gaussianTwistedOp π (fun lam ↦ c * φ lam) v = c • gaussianTwistedOp π φ v
  rw [gaussianTwistedOp_apply hπ hcont (hφ.smul c),
    gaussianTwistedOp_apply hπ hcont hφ, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  dsimp only; rw [gaussianTwistedKernel_smul, mul_smul]

/-- Additivity of `gaussianTwistedOp π` on profiles satisfying `IsCompactAwayFromZero`. -/
theorem gaussianTwistedOp_add
    {π : ContRepresentation ℂ (HeisenbergGroupN 1) H}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    {φ₁ φ₂ : ℝ → ℂ} (h₁ : IsCompactAwayFromZero φ₁) (h₂ : IsCompactAwayFromZero φ₂) :
    gaussianTwistedOp π (fun lam ↦ φ₁ lam + φ₂ lam) =
      gaussianTwistedOp π φ₁ + gaussianTwistedOp π φ₂ := by
  ext v
  change gaussianTwistedOp π (fun lam ↦ φ₁ lam + φ₂ lam) v =
    gaussianTwistedOp π φ₁ v + gaussianTwistedOp π φ₂ v
  rw [gaussianTwistedOp_apply hπ hcont (h₁.add h₂),
    gaussianTwistedOp_apply hπ hcont h₁, gaussianTwistedOp_apply hπ hcont h₂,
    ← integral_add (integrable_kernel_smul_rep hπ hcont (integrable_gaussianTwistedKernel h₁) v)
      (integrable_kernel_smul_rep hπ hcont (integrable_gaussianTwistedKernel h₂) v)]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  dsimp only; rw [gaussianTwistedKernel_add h₁ h₂, add_smul]

/-- Subtractivity of `gaussianTwistedOp π` on profiles satisfying `IsCompactAwayFromZero`. -/
theorem gaussianTwistedOp_sub
    {π : ContRepresentation ℂ (HeisenbergGroupN 1) H}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    {φ₁ φ₂ : ℝ → ℂ} (h₁ : IsCompactAwayFromZero φ₁) (h₂ : IsCompactAwayFromZero φ₂) :
    gaussianTwistedOp π (fun lam ↦ φ₁ lam - φ₂ lam) =
      gaussianTwistedOp π φ₁ - gaussianTwistedOp π φ₂ := by
  have h : (fun lam ↦ φ₁ lam - φ₂ lam) = fun lam ↦ φ₁ lam + (-1 : ℂ) * φ₂ lam := by
    ext lam; ring
  rw [h, gaussianTwistedOp_add hπ hcont h₁ (h₂.smul (-1)), gaussianTwistedOp_smul hπ hcont (-1) h₂]
  simp [sub_eq_add_neg]

/-- Every integrated Gaussian twisted operator belongs to the von Neumann algebra generated by
`π(HeisenbergGroupN 1)`. -/
theorem gaussianTwistedOp_mem_adjoin [CompleteSpace H]
    {π : ContRepresentation ℂ (HeisenbergGroupN 1) H}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    {φ : ℝ → ℂ} (hφ : IsCompactAwayFromZero φ) :
    gaussianTwistedOp π φ ∈
      VonNeumannAlgebra.adjoin (Set.range fun g : HeisenbergGroupN 1 ↦ (π g : H →L[ℂ] H)) := by
  let M := VonNeumannAlgebra.adjoin (Set.range fun g : HeisenbergGroupN 1 ↦ (π g : H →L[ℂ] H))
  change gaussianTwistedOp π φ ∈ M
  rw [← VonNeumannAlgebra.commutant_commutant M, VonNeumannAlgebra.mem_commutant_iff]
  intro S hS
  have hScomm : ∀ η : HeisenbergGroupN 1, S * (π η : H →L[ℂ] H) = (π η : H →L[ℂ] H) * S := by
    intro η
    exact (VonNeumannAlgebra.mem_commutant_iff.mp hS (π η)
      (VonNeumannAlgebra.subset_adjoin _ ⟨η, rfl⟩)).symm
  ext v
  change S (gaussianTwistedOp π φ v) = gaussianTwistedOp π φ (S v)
  rw [gaussianTwistedOp_apply hπ hcont hφ v, gaussianTwistedOp_apply hπ hcont hφ (S v)]
  rw [← S.integral_comp_comm
    (integrable_kernel_smul_rep hπ hcont (integrable_gaussianTwistedKernel hφ) v)]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  dsimp only; rw [map_smul]
  congr 1
  exact congrArg (fun T : H →L[ℂ] H ↦ T v) (hScomm η)

/-- Adjoint formula for `PaperLib.HeisenbergGroupN.gaussianTwistedOp`: taking the adjoint
conjugates the frequency profile. -/
theorem star_gaussianTwistedOp [CompleteSpace H]
    {π : ContRepresentation ℂ (HeisenbergGroupN 1) H}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    {φ : ℝ → ℂ} (hφ : IsCompactAwayFromZero φ) :
    star (gaussianTwistedOp π φ) = gaussianTwistedOp π (fun lam ↦ star (φ lam)) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  rw [gaussianTwistedOp_apply hπ hcont hφ.star_comp v, gaussianTwistedOp_apply hπ hcont hφ w]
  have hint_v :=
    integrable_kernel_smul_rep hπ hcont (integrable_gaussianTwistedKernel hφ.star_comp) v
  have hint_w := integrable_kernel_smul_rep hπ hcont (integrable_gaussianTwistedKernel hφ) w
  have hlhs : ⟪∫ η : HeisenbergGroupN 1,
      gaussianTwistedKernel (fun lam ↦ star (φ lam)) η • π η v, w⟫_ℂ =
      ∫ η : HeisenbergGroupN 1,
        star (gaussianTwistedKernel (fun lam ↦ star (φ lam)) η) * ⟪π η v, w⟫_ℂ := by
    have h := (innerSL ℂ w).integral_comp_comm hint_v
    have hconj := congrArg (starRingEnd ℂ) h
    rw [innerSL_apply_apply, inner_conj_symm] at hconj
    rw [← hconj, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
    dsimp only
    rw [innerSL_apply_apply, inner_conj_symm, inner_smul_left, RCLike.star_def]
  have hrhs : ⟪v, ∫ η : HeisenbergGroupN 1, gaussianTwistedKernel φ η • π η w⟫_ℂ =
      ∫ η : HeisenbergGroupN 1, gaussianTwistedKernel φ η * ⟪v, π η w⟫_ℂ := by
    change (innerSL ℂ v) (∫ η : HeisenbergGroupN 1, gaussianTwistedKernel φ η • π η w) = _
    rw [← (innerSL ℂ v).integral_comp_comm hint_w]
    refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
    dsimp only
    rw [innerSL_apply_apply, inner_smul_right]
  rw [hlhs, hrhs, ← integral_inv_eq_self (μ := (volume : Measure (HeisenbergGroupN 1)))]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  dsimp only
  rw [gaussianTwistedKernel_star_inv, star_star]
  congr 1
  have hadj := ContinuousLinearMap.adjoint_inner_left (π η) w v
  rw [hπ.adjoint_eq_inv η] at hadj
  exact hadj

/-- Exact sandwich multiplication identity:
$E_{\varphi_1}\,\pi(g_0)\,E_{\varphi_2} = E_{\psi}$ with
$\psi(\lambda) = \varphi_1(\lambda)\varphi_2(\lambda)e^{i\lambda\tau_0}
e^{-|\lambda|(x_0^2 + y_0^2)}$. -/
theorem gaussianTwistedOp_mul_rep_mul [CompleteSpace H]
    {π : ContRepresentation ℂ (HeisenbergGroupN 1) H}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    {φ₁ φ₂ : ℝ → ℂ} (h₁ : IsCompactAwayFromZero φ₁) (h₂ : IsCompactAwayFromZero φ₂)
    (g₀ : HeisenbergGroupN 1) :
    gaussianTwistedOp π φ₁ * (π g₀ : H →L[ℂ] H) * gaussianTwistedOp π φ₂ =
      gaussianTwistedOp π (fun lam ↦
        φ₁ lam * φ₂ lam * Complex.exp (((lam * g₀.τ : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-|lam| * (g₀.x 0 ^ 2 + g₀.y 0 ^ 2)) : ℝ) : ℂ)) := by
  have hψ : IsCompactAwayFromZero (fun lam ↦
      φ₁ lam * φ₂ lam * Complex.exp (((lam * g₀.τ : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-|lam| * (g₀.x 0 ^ 2 + g₀.y 0 ^ 2)) : ℝ) : ℂ)) :=
    ((h₁.mul h₂).mul_cexp_linear g₀.τ).mul_real_exp_abs (g₀.x 0 ^ 2 + g₀.y 0 ^ 2)
  ext v
  change gaussianTwistedOp π φ₁ (π g₀ (gaussianTwistedOp π φ₂ v)) = gaussianTwistedOp π _ v
  rw [gaussianTwistedOp_apply hπ hcont h₁, gaussianTwistedOp_apply hπ hcont h₂,
    gaussianTwistedOp_apply hπ hcont hψ]
  have hint₂ := integrable_kernel_smul_rep hπ hcont (integrable_gaussianTwistedKernel h₂) v
  have hstep1 : ∀ η₁ : HeisenbergGroupN 1,
      gaussianTwistedKernel φ₁ η₁ • π η₁ (π g₀ (∫ η₂ : HeisenbergGroupN 1,
        gaussianTwistedKernel φ₂ η₂ • π η₂ v)) =
      ∫ u : HeisenbergGroupN 1,
        (gaussianTwistedKernel φ₁ η₁ * gaussianTwistedKernel φ₂ ((η₁ * g₀)⁻¹ * u)) • π u v := by
    intro η₁
    have hmul : π η₁ (π g₀ (∫ η₂, gaussianTwistedKernel φ₂ η₂ • π η₂ v)) =
        π (η₁ * g₀) (∫ η₂, gaussianTwistedKernel φ₂ η₂ • π η₂ v) := by
      rw [map_mul]; rfl
    rw [hmul, ← (π (η₁ * g₀)).integral_comp_comm hint₂, ← integral_smul]
    rw [← integral_mul_left_eq_self _ (η₁ * g₀)⁻¹]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [map_smul, smul_smul, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      ← map_mul, mul_inv_cancel_left]
  simp_rw [hstep1]
  have hjoint : Integrable (fun p : HeisenbergGroupN 1 × HeisenbergGroupN 1 ↦
      (gaussianTwistedKernel φ₁ p.1 * gaussianTwistedKernel φ₂ ((p.1 * g₀)⁻¹ * p.2)) •
        π p.2 v) volume := by
    have hmeas : AEStronglyMeasurable (fun p : HeisenbergGroupN 1 × HeisenbergGroupN 1 ↦
        (gaussianTwistedKernel φ₁ p.1 * gaussianTwistedKernel φ₂ ((p.1 * g₀)⁻¹ * p.2)) •
          π p.2 v) volume := by
      have hc1 : Continuous (fun p : HeisenbergGroupN 1 × HeisenbergGroupN 1 ↦
          gaussianTwistedKernel φ₁ p.1 * gaussianTwistedKernel φ₂ ((p.1 * g₀)⁻¹ * p.2)) :=
        ((continuous_gaussianTwistedKernel h₁).comp continuous_fst).mul
          ((continuous_gaussianTwistedKernel h₂).comp
            (((continuous_fst.mul continuous_const).inv).mul continuous_snd))
      exact hc1.aestronglyMeasurable.smul ((hcont v).comp continuous_snd).aestronglyMeasurable
    have hnorm_int : Integrable (fun p : HeisenbergGroupN 1 × HeisenbergGroupN 1 ↦
        (‖gaussianTwistedKernel φ₁ p.1‖ * ‖gaussianTwistedKernel φ₂ ((p.1 * g₀)⁻¹ * p.2)‖) *
          ‖v‖) volume := by
      have hshear : MeasurePreserving
          (fun p : HeisenbergGroupN 1 × HeisenbergGroupN 1 ↦ (p.1, (p.1 * g₀)⁻¹ * p.2))
          volume volume := by
        rw [Measure.volume_eq_prod]
        exact MeasurePreserving.skew_product (g := fun η₁ η₂ : HeisenbergGroupN 1 ↦
            (η₁ * g₀)⁻¹ * η₂)
          (MeasurePreserving.id volume)
          (by fun_prop)
          (Eventually.of_forall fun η₁ ↦ map_mul_left_eq_self volume (η₁ * g₀)⁻¹)
      have hbase : Integrable (fun p : HeisenbergGroupN 1 × HeisenbergGroupN 1 ↦
          (‖gaussianTwistedKernel φ₁ p.1‖ * ‖gaussianTwistedKernel φ₂ p.2‖) * ‖v‖) volume :=
        ((integrable_gaussianTwistedKernel h₁).norm.mul_prod
          (integrable_gaussianTwistedKernel h₂).norm).mul_const ‖v‖
      exact hshear.integrable_comp_of_integrable hbase
    refine hnorm_int.mono' hmeas (Eventually.of_forall fun p ↦ ?_)
    rw [norm_smul, norm_mul, norm_rep_apply hπ]
  rw [integral_integral_swap hjoint]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [integral_smul_const, integral_gaussianTwistedKernel_mul_left_translate h₁ h₂ g₀ u]

/-- Five-factor commutativity: `E_{φ₁} π(g₁) E_{φ₂} π(g₂) E_{φ₃}` is symmetric in `g₁` and `g₂`. -/
theorem gaussianTwistedOp_mul_rep_mul_comm [CompleteSpace H]
    {π : ContRepresentation ℂ (HeisenbergGroupN 1) H}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    {φ₁ φ₂ φ₃ : ℝ → ℂ} (h₁ : IsCompactAwayFromZero φ₁)
    (h₂ : IsCompactAwayFromZero φ₂) (h₃ : IsCompactAwayFromZero φ₃)
    (g₁ g₂ : HeisenbergGroupN 1) :
    gaussianTwistedOp π φ₁ * (π g₁ : H →L[ℂ] H) * gaussianTwistedOp π φ₂ *
        (π g₂ : H →L[ℂ] H) * gaussianTwistedOp π φ₃ =
      gaussianTwistedOp π φ₁ * (π g₂ : H →L[ℂ] H) * gaussianTwistedOp π φ₂ *
        (π g₁ : H →L[ℂ] H) * gaussianTwistedOp π φ₃ := by
  have h12 : IsCompactAwayFromZero (fun lam ↦
      φ₁ lam * φ₂ lam * Complex.exp (((lam * g₁.τ : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-|lam| * (g₁.x 0 ^ 2 + g₁.y 0 ^ 2)) : ℝ) : ℂ)) :=
    ((h₁.mul h₂).mul_cexp_linear g₁.τ).mul_real_exp_abs (g₁.x 0 ^ 2 + g₁.y 0 ^ 2)
  have h21 : IsCompactAwayFromZero (fun lam ↦
      φ₁ lam * φ₂ lam * Complex.exp (((lam * g₂.τ : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-|lam| * (g₂.x 0 ^ 2 + g₂.y 0 ^ 2)) : ℝ) : ℂ)) :=
    ((h₁.mul h₂).mul_cexp_linear g₂.τ).mul_real_exp_abs (g₂.x 0 ^ 2 + g₂.y 0 ^ 2)
  rw [gaussianTwistedOp_mul_rep_mul hπ hcont h₁ h₂ g₁,
    gaussianTwistedOp_mul_rep_mul hπ hcont h12 h₃ g₂,
    gaussianTwistedOp_mul_rep_mul hπ hcont h₁ h₂ g₂,
    gaussianTwistedOp_mul_rep_mul hπ hcont h21 h₃ g₁]
  congr 1
  ext lam
  ring

end IntegratedOperator

end PaperLib.HeisenbergGroupN
