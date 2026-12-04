module

public import PaperLib.Analysis.Elasticity.BiotPoroelasticity
public import PaperLib.Analysis.Elasticity.WalpoleProjector

import PaperLib.Analysis.Elasticity.Poromechanics
import PaperLib.Analysis.PDE.PlanarViscoelasticStress
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability

/-!
# Nitsche Unilateral Contact Formulation, Traction Splitting, and von Mises Stress

Reusable mathematical infrastructure for frictionless Signorini unilateral contact in elasticity:
Alart–Curnier (1991) Nitsche complementarity equivalence and measure-space boundary lifting;
normal–tangential boundary traction splitting on `EuclideanSpace ℝ (Fin d)` and `Fin 2`;
De Giorgi–Gauss–Green Nitsche unilateral contact integration-by-parts identities (including
`symmGrad`, `Matrix.deformationMatrix`, dynamic momentum balance `ρ • a - divMatrix σ = f`, and
Hooke stress specialization); 3D-formula deviatoric and von Mises stress; and non-vacuity and
sharpness witnesses.

## Main declarations

- `Elasticity.IsSignoriniContact`, `Elasticity.isSignoriniContact_def`,
  `Elasticity.isSignoriniContact_iff`, `Elasticity.nitscheContactFun`,
  `Elasticity.nitscheContactFun_def`, `Elasticity.nitscheContactFun_nonpos`,
  `Elasticity.nitscheContactFun_of_le`, `Elasticity.nitscheContactFun_of_gt`,
  `Elasticity.abs_nitscheContactFun_sub_left_le`, `Elasticity.abs_nitscheContactFun_sub_right_le`,
  `Elasticity.isSignoriniContact_iff_nitsche`, `Elasticity.ae_isSignoriniContact_iff_nitsche`,
  `Elasticity.setIntegral_mul_eq_nitsche_of_ae`, `Elasticity.setIntegral_mul_eq_nitsche`.
- `Elasticity.normalStress`, `Elasticity.tangentialStressVec`,
  `Elasticity.inner_tangentialStressVec_self`,
  `Elasticity.inner_toEuclideanLin_eq_normal_add_tangential`, `Elasticity.unitTangent2D`,
  `Elasticity.inner_unitTangent2D_self`, `Elasticity.norm_unitTangent2D`,
  `Elasticity.inner_toEuclideanLin_eq_normal_add_tangential_fin2`.
- `Elasticity.gradMatrix_eq_deformationMatrix`,
  `Elasticity.frobenius_inner_symmGrad_eq_deformationMatrix`,
  `Elasticity.integrableOn_inner_toEuclideanLin_reducedBoundary`,
  `Elasticity.setIntegral_reducedBoundary_split`,
  `Elasticity.neg_integral_inner_divMatrix_eq_integral_inner_symmGrad_nitscheContact`,
  `Elasticity.neg_integral_inner_divMatrix_eq_deformationMatrix_nitscheContact`,
  `Elasticity.integral_momentumBalance_nitscheContact`, `Elasticity.contDiffOn_hookeStressField`,
  `Elasticity.neg_integral_inner_divMatrix_hookeStressField_nitscheContact`.
- `Elasticity.devStress3D`, `Elasticity.vonMisesStress`, `Elasticity.vonMisesStress_nonneg`,
  `Elasticity.vonMisesStress_sq`, `Elasticity.vonMisesStress_zero`,
  `Elasticity.vonMisesStress_smul`, `Elasticity.vonMisesStress_hydrostatic_fin3`.
- `Elasticity.signorini_activeContact_witness`, `Elasticity.signorini_gap_witness`,
  `Elasticity.nitscheContactFun_neg_gamma_counterexample`,
  `Elasticity.signorini_positiveTraction_violation`,
  `Elasticity.nitscheContact_ball_fin_two_witness`.
-/

@[expose] public section

noncomputable section

namespace Elasticity

open Matrix MeasureTheory PaperLib.Analysis.PDE Set TauCeti TauCeti.PDE
open PaperLib.Geometry.MeasureTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Alart–Curnier (1991) Nitsche Complementarity and Measure-Space Lifting -/

section AlartCurnier

/-- Signorini unilateral contact complementarity condition between normal displacement `a` and
normal stress `b`: non-penetration `a ≤ 0`, compressive reaction `b ≤ 0`, and `a * b = 0`. -/
def IsSignoriniContact (a b : ℝ) : Prop := a ≤ 0 ∧ b ≤ 0 ∧ a * b = 0

/-- Definitional unfolding of `Elasticity.IsSignoriniContact`. -/
theorem isSignoriniContact_def (a b : ℝ) :
    IsSignoriniContact a b = (a ≤ 0 ∧ b ≤ 0 ∧ a * b = 0) := rfl

@[simp, grind =]
theorem isSignoriniContact_iff {a b : ℝ} :
    IsSignoriniContact a b ↔ a ≤ 0 ∧ b ≤ 0 ∧ a * b = 0 := Iff.rfl

/-- Alart–Curnier (1991) Nitsche contact traction operator
`-(1 / γ) * max (a - γ * b) 0` for penalty parameter `γ`, normal displacement `a`,
and normal traction `b`. -/
def nitscheContactFun (γ a b : ℝ) : ℝ := -(1 / γ) * max (a - γ * b) 0

/-- Definitional unfolding of `Elasticity.nitscheContactFun`. -/
theorem nitscheContactFun_def (γ a b : ℝ) :
    nitscheContactFun γ a b = -(1 / γ) * max (a - γ * b) 0 := rfl

@[simp, grind =]
theorem nitscheContactFun_zero_gamma (a b : ℝ) : nitscheContactFun 0 a b = 0 := by
  rw [nitscheContactFun_def, div_zero, neg_zero, zero_mul]

@[simp, grind =]
theorem nitscheContactFun_zero_zero (γ : ℝ) : nitscheContactFun γ 0 0 = 0 := by
  rw [nitscheContactFun_def, mul_zero, sub_zero, max_self, mul_zero]

/-- Nonpositivity of `nitscheContactFun γ a b` whenever `0 ≤ γ`. -/
theorem nitscheContactFun_nonpos {γ : ℝ} (hγ : 0 ≤ γ) (a b : ℝ) :
    nitscheContactFun γ a b ≤ 0 := by
  rw [nitscheContactFun_def]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg zero_le_one hγ))
    (le_max_right _ _)

/-- Vanishing of `nitscheContactFun γ a b` in the inactive/gap branch `a ≤ γ * b`. -/
theorem nitscheContactFun_of_le {γ a b : ℝ} (h : a ≤ γ * b) : nitscheContactFun γ a b = 0 := by
  rw [nitscheContactFun_def, max_eq_right (sub_nonpos.mpr h), mul_zero]

/-- Explicit linear expression for `nitscheContactFun γ a b` in the active branch `γ * b < a`. -/
theorem nitscheContactFun_of_gt {γ a b : ℝ} (h : γ * b < a) :
    nitscheContactFun γ a b = -(1 / γ) * (a - γ * b) := by
  rw [nitscheContactFun_def, max_eq_left (sub_nonneg.mpr h.le)]

/-- Quotient form `b - a / γ` in the active branch `γ * b < a` when `γ ≠ 0`. -/
theorem nitscheContactFun_eq_sub_div_of_gt {γ a b : ℝ} (hγ : γ ≠ 0) (h : γ * b < a) :
    nitscheContactFun γ a b = b - a / γ := by
  rw [nitscheContactFun_of_gt h]; field_simp [hγ]; ring

/-- Characterization of the zero locus of `nitscheContactFun` for `γ ≠ 0`. -/
theorem nitscheContactFun_eq_zero_iff {γ a b : ℝ} (hγ : γ ≠ 0) :
    nitscheContactFun γ a b = 0 ↔ a ≤ γ * b := by
  rw [nitscheContactFun_def, mul_eq_zero, neg_eq_zero, one_div, inv_eq_zero, max_eq_right_iff,
    sub_nonpos, or_iff_right hγ]

/-- Global Lipschitz bound of `nitscheContactFun γ a b` in `a` for `0 ≤ γ`, with constant
`1 / γ`. -/
theorem abs_nitscheContactFun_sub_left_le {γ : ℝ} (hγ : 0 ≤ γ) (a₁ a₂ b : ℝ) :
    |nitscheContactFun γ a₁ b - nitscheContactFun γ a₂ b| ≤ (1 / γ) * |a₁ - a₂| := by
  rw [nitscheContactFun_def, nitscheContactFun_def, ← mul_sub, abs_mul, abs_neg,
    abs_of_nonneg (one_div_nonneg.mpr hγ)]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hγ)
  have h := abs_max_sub_max_le_abs (a₁ - γ * b) (a₂ - γ * b) 0
  rwa [show (a₁ - γ * b) - (a₂ - γ * b) = a₁ - a₂ by ring] at h

/-- Global `1`-Lipschitz bound of `nitscheContactFun γ a b` in `b` for every `γ : ℝ`. -/
theorem abs_nitscheContactFun_sub_right_le (γ a b₁ b₂ : ℝ) :
    |nitscheContactFun γ a b₁ - nitscheContactFun γ a b₂| ≤ |b₁ - b₂| := by
  by_cases hγ : γ = 0
  · subst hγ; simp [abs_nonneg]
  · rw [nitscheContactFun_def, nitscheContactFun_def, ← mul_sub, abs_mul, abs_neg, abs_one_div]
    have h := abs_max_sub_max_le_abs (a - γ * b₁) (a - γ * b₂) 0
    have hdiff : (a - γ * b₁) - (a - γ * b₂) = -(γ * (b₁ - b₂)) := by ring
    rw [hdiff, abs_neg, abs_mul] at h
    calc (1 / |γ|) * |max (a - γ * b₁) 0 - max (a - γ * b₂) 0|
        ≤ (1 / |γ|) * (|γ| * |b₁ - b₂|) :=
          mul_le_mul_of_nonneg_left h (div_nonneg zero_le_one (abs_nonneg γ))
      _ = |b₁ - b₂| := by rw [← mul_assoc, one_div_mul_cancel (abs_ne_zero.mpr hγ), one_mul]

/-- Joint Lipschitz estimate in `(a, b)` for `nitscheContactFun` when `0 ≤ γ`. -/
theorem abs_nitscheContactFun_sub_le {γ : ℝ} (hγ : 0 ≤ γ) (a₁ a₂ b₁ b₂ : ℝ) :
    |nitscheContactFun γ a₁ b₁ - nitscheContactFun γ a₂ b₂| ≤
      (1 / γ) * |a₁ - a₂| + |b₁ - b₂| := by
  calc |nitscheContactFun γ a₁ b₁ - nitscheContactFun γ a₂ b₂|
      = |(nitscheContactFun γ a₁ b₁ - nitscheContactFun γ a₂ b₁) +
          (nitscheContactFun γ a₂ b₁ - nitscheContactFun γ a₂ b₂)| := by ring_nf
    _ ≤ |nitscheContactFun γ a₁ b₁ - nitscheContactFun γ a₂ b₁| +
          |nitscheContactFun γ a₂ b₁ - nitscheContactFun γ a₂ b₂| := abs_add_le _ _
    _ ≤ (1 / γ) * |a₁ - a₂| + |b₁ - b₂| :=
        add_le_add (abs_nitscheContactFun_sub_left_le hγ a₁ a₂ b₁)
          (abs_nitscheContactFun_sub_right_le γ a₂ b₁ b₂)

/-- `LipschitzWith` formulation in `a` when `0 ≤ γ`. -/
theorem lipschitzWith_nitscheContactFun_left {γ : ℝ} (hγ : 0 ≤ γ) (b : ℝ) :
    LipschitzWith (Real.toNNReal (1 / γ)) (fun a ↦ nitscheContactFun γ a b) :=
  LipschitzWith.of_dist_le_mul fun a₁ a₂ ↦ by
    simpa only [Real.dist_eq, Real.coe_toNNReal _ (one_div_nonneg.mpr hγ)] using
      abs_nitscheContactFun_sub_left_le hγ a₁ a₂ b

/-- `LipschitzWith 1` formulation in `b` for every `γ : ℝ`. -/
theorem lipschitzWith_nitscheContactFun_right (γ a : ℝ) :
    LipschitzWith 1 (fun b ↦ nitscheContactFun γ a b) :=
  LipschitzWith.of_dist_le_mul fun b₁ b₂ ↦ by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      abs_nitscheContactFun_sub_right_le γ a b₁ b₂

/-- **Alart–Curnier (1991) Nitsche complementarity equivalence**: for any `γ > 0`,
`IsSignoriniContact a b` holds iff `b = nitscheContactFun γ a b`. -/
theorem isSignoriniContact_iff_nitsche {γ : ℝ} (hγ : 0 < γ) {a b : ℝ} :
    IsSignoriniContact a b ↔ b = nitscheContactFun γ a b := by
  constructor
  · rintro ⟨_, hb, hab⟩
    rcases mul_eq_zero.mp hab with rfl | rfl
    · have hgt : 0 ≤ 0 - γ * b := sub_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hγ.le hb)
      rw [nitscheContactFun_def, max_eq_left hgt]; field_simp [hγ.ne']; ring
    · rw [nitscheContactFun_of_le (by rwa [mul_zero])]
  · intro hb_eq
    have hb : b ≤ 0 := hb_eq ▸ nitscheContactFun_nonpos hγ.le a b
    by_cases hbranch : a ≤ γ * b
    · have hb0 : b = 0 := by rwa [nitscheContactFun_of_le hbranch] at hb_eq
      rw [hb0, mul_zero] at hbranch
      exact ⟨hbranch, hb, by rw [hb0, mul_zero]⟩
    · have hlin := hb_eq
      rw [nitscheContactFun_of_gt (lt_of_not_ge hbranch)] at hlin
      have ha0 : a = 0 := by
        have h := congrArg (γ * ·) hlin
        field_simp [hγ.ne'] at h
        linarith
      exact ⟨ha0.le, hb, by rw [ha0, zero_mul]⟩

section MeasureLifting

variable {α : Type*} [MeasurableSpace α]

/-- Measure-space almost-everywhere lifting of the Alart–Curnier equivalence for `γ > 0`. -/
theorem ae_isSignoriniContact_iff_nitsche (μ : Measure α) {γ : ℝ} (hγ : 0 < γ) (un σn : α → ℝ) :
    (∀ᵐ x ∂μ, IsSignoriniContact (un x) (σn x)) ↔
      (∀ᵐ x ∂μ, σn x = nitscheContactFun γ (un x) (σn x)) :=
  ⟨fun h ↦ h.mono fun _ hx ↦ (isSignoriniContact_iff_nitsche hγ).mp hx,
    fun h ↦ h.mono fun _ hx ↦ (isSignoriniContact_iff_nitsche hγ).mpr hx⟩

/-- Boundary integral pairing under almost-everywhere Signorini complementarity on `Γ`:
`∫ x in Γ, σn x * φn x ∂μ = -(1 / γ) * ∫ x in Γ, max (un x - γ * σn x) 0 * φn x ∂μ`. -/
theorem setIntegral_mul_eq_nitsche_of_ae (μ : Measure α) {Γ : Set α} {γ : ℝ} (hγ : 0 < γ)
    {un σn : α → ℝ} (φn : α → ℝ)
    (hcontact : ∀ᵐ x ∂(μ.restrict Γ), IsSignoriniContact (un x) (σn x)) :
    ∫ x in Γ, σn x * φn x ∂μ = -(1 / γ) * ∫ x in Γ, max (un x - γ * σn x) 0 * φn x ∂μ := by
  have hnit := (ae_isSignoriniContact_iff_nitsche (μ.restrict Γ) hγ un σn).mp hcontact
  have hpt : (fun x ↦ σn x * φn x) =ᵐ[μ.restrict Γ]
      fun x ↦ -(1 / γ) * (max (un x - γ * σn x) 0 * φn x) := by
    filter_upwards [hnit] with x hx
    conv_lhs => rw [hx, nitscheContactFun_def]
    rw [mul_assoc]
  rw [integral_congr_ae hpt, integral_const_mul]

/-- Pointwise-on-`Γ` boundary integral pairing under Signorini complementarity for measurable
`Γ`. -/
theorem setIntegral_mul_eq_nitsche (μ : Measure α) {Γ : Set α} (hΓ : MeasurableSet Γ) {γ : ℝ}
    (hγ : 0 < γ) {un σn : α → ℝ} (φn : α → ℝ)
    (hcontact : ∀ x ∈ Γ, IsSignoriniContact (un x) (σn x)) :
    ∫ x in Γ, σn x * φn x ∂μ = -(1 / γ) * ∫ x in Γ, max (un x - γ * σn x) 0 * φn x ∂μ :=
  setIntegral_mul_eq_nitsche_of_ae μ hγ φn (ae_restrict_of_forall_mem hΓ hcontact)

end MeasureLifting

end AlartCurnier

/-! ### 2. Normal–Tangential Boundary Traction Splitting -/

section TractionSplitting

variable {d : ℕ}

/-- Normal stress component `⟪σ n, n⟫` of a stress matrix `σ` with respect to direction `n`. -/
def normalStress (σ : Matrix (Fin d) (Fin d) ℝ) (n : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪σ.toEuclideanLin n, n⟫_ℝ

/-- Definitional unfolding of `Elasticity.normalStress`. -/
theorem normalStress_def (σ : Matrix (Fin d) (Fin d) ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    normalStress σ n = ⟪σ.toEuclideanLin n, n⟫_ℝ := rfl

@[simp, grind =]
theorem normalStress_zero_left (n : EuclideanSpace ℝ (Fin d)) : normalStress 0 n = 0 := by
  rw [normalStress_def, map_zero, LinearMap.zero_apply, inner_zero_left]

@[simp, grind =]
theorem normalStress_zero_right (σ : Matrix (Fin d) (Fin d) ℝ) : normalStress σ 0 = 0 := by
  rw [normalStress_def, map_zero, inner_zero_left]

@[simp, grind =]
theorem normalStress_one (n : EuclideanSpace ℝ (Fin d)) :
    normalStress (1 : Matrix (Fin d) (Fin d) ℝ) n = ‖n‖ ^ 2 := by
  rw [normalStress_def, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]

theorem normalStress_add_left (σ₁ σ₂ : Matrix (Fin d) (Fin d) ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    normalStress (σ₁ + σ₂) n = normalStress σ₁ n + normalStress σ₂ n := by
  rw [normalStress_def, map_add, LinearMap.add_apply, inner_add_left, normalStress_def,
    normalStress_def]

theorem normalStress_smul_left (c : ℝ) (σ : Matrix (Fin d) (Fin d) ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : normalStress (c • σ) n = c * normalStress σ n := by
  rw [normalStress_def, map_smul, LinearMap.smul_apply, real_inner_smul_left, normalStress_def]

theorem normalStress_smul_one_of_norm_eq_one (c : ℝ) {n : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n‖ = 1) : normalStress (c • (1 : Matrix (Fin d) (Fin d) ℝ)) n = c := by
  rw [normalStress_smul_left, normalStress_one, hn, one_pow, mul_one]

/-- Tangential traction vector `σ n - (normalStress σ n) n` of a stress matrix `σ` with respect to
direction `n`. -/
def tangentialStressVec (σ : Matrix (Fin d) (Fin d) ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  σ.toEuclideanLin n - normalStress σ n • n

/-- Definitional unfolding of `Elasticity.tangentialStressVec`. -/
theorem tangentialStressVec_def (σ : Matrix (Fin d) (Fin d) ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    tangentialStressVec σ n = σ.toEuclideanLin n - normalStress σ n • n := rfl

@[simp, grind =]
theorem tangentialStressVec_apply (σ : Matrix (Fin d) (Fin d) ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    tangentialStressVec σ n i = (σ.toEuclideanLin n) i - normalStress σ n * n i := rfl

@[simp, grind =]
theorem tangentialStressVec_zero_left (n : EuclideanSpace ℝ (Fin d)) :
    tangentialStressVec 0 n = 0 := by
  rw [tangentialStressVec_def, map_zero, LinearMap.zero_apply, normalStress_zero_left, zero_smul,
    sub_zero]

@[simp, grind =]
theorem tangentialStressVec_zero_right (σ : Matrix (Fin d) (Fin d) ℝ) :
    tangentialStressVec σ 0 = 0 := by
  rw [tangentialStressVec_def, map_zero, normalStress_zero_right, zero_smul, sub_zero]

theorem tangentialStressVec_add_left (σ₁ σ₂ : Matrix (Fin d) (Fin d) ℝ)
    (n : EuclideanSpace ℝ (Fin d)) :
    tangentialStressVec (σ₁ + σ₂) n = tangentialStressVec σ₁ n + tangentialStressVec σ₂ n := by
  rw [tangentialStressVec_def, map_add, LinearMap.add_apply, normalStress_add_left, add_smul,
    tangentialStressVec_def, tangentialStressVec_def]; abel

theorem tangentialStressVec_smul_left (c : ℝ) (σ : Matrix (Fin d) (Fin d) ℝ)
    (n : EuclideanSpace ℝ (Fin d)) :
    tangentialStressVec (c • σ) n = c • tangentialStressVec σ n := by
  rw [tangentialStressVec_def, tangentialStressVec_def, map_smul, LinearMap.smul_apply,
    normalStress_smul_left, smul_sub, smul_smul]

theorem tangentialStressVec_smul_one_of_norm_eq_one (c : ℝ) {n : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n‖ = 1) :
    tangentialStressVec (c • (1 : Matrix (Fin d) (Fin d) ℝ)) n = 0 := by
  rw [tangentialStressVec_def, map_smul, LinearMap.smul_apply, Matrix.toLpLin_one,
    LinearMap.id_apply, normalStress_smul_one_of_norm_eq_one c hn, sub_self]

/-- Orthogonality of `tangentialStressVec σ n` to any unit vector `n`. -/
theorem inner_tangentialStressVec_self (σ : Matrix (Fin d) (Fin d) ℝ)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) :
    ⟪tangentialStressVec σ n, n⟫_ℝ = 0 := by
  rw [tangentialStressVec_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hn, one_pow, mul_one, ← normalStress_def, sub_self]

/-- Exact normal–tangential vector decomposition of the boundary traction `σ n`. -/
theorem toEuclideanLin_eq_normal_add_tangential (σ : Matrix (Fin d) (Fin d) ℝ)
    (n : EuclideanSpace ℝ (Fin d)) :
    σ.toEuclideanLin n = normalStress σ n • n + tangentialStressVec σ n := by
  rw [tangentialStressVec_def, add_sub_cancel]

/-- Exact normal–tangential splitting of the virtual-work traction pairing `⟪σ n, φ⟫`. -/
theorem inner_toEuclideanLin_eq_normal_add_tangential (σ : Matrix (Fin d) (Fin d) ℝ)
    (n φ : EuclideanSpace ℝ (Fin d)) :
    ⟪σ.toEuclideanLin n, φ⟫_ℝ =
      normalStress σ n * ⟪φ, n⟫_ℝ + ⟪tangentialStressVec σ n, φ⟫_ℝ := by
  conv_lhs => rw [toEuclideanLin_eq_normal_add_tangential σ n]
  rw [inner_add_left, real_inner_smul_left, real_inner_comm n φ]

/-- Euclidean Pythagoras identity `‖σ n‖² = (σₙ)² + ‖σ_τ‖²` for unit `n`. -/
theorem norm_sq_toEuclideanLin_eq_of_norm_eq_one (σ : Matrix (Fin d) (Fin d) ℝ)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) :
    ‖σ.toEuclideanLin n‖ ^ 2 = normalStress σ n ^ 2 + ‖tangentialStressVec σ n‖ ^ 2 := by
  conv_lhs => rw [toEuclideanLin_eq_normal_add_tangential σ n]
  have horth : ⟪normalStress σ n • n, tangentialStressVec σ n⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_comm, inner_tangentialStressVec_self σ hn, mul_zero]
  rw [norm_add_sq_real, horth, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hn, one_pow,
    mul_one, mul_zero, add_zero]

section PlanarFinTwo

/-- Counter-clockwise unit tangent vector `(-n₁, n₀)` associated with a planar normal `n`. -/
def unitTangent2D (n : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-n 1, n 0]

/-- Definitional unfolding of `Elasticity.unitTangent2D`. -/
theorem unitTangent2D_def (n : EuclideanSpace ℝ (Fin 2)) :
    unitTangent2D n = WithLp.toLp 2 ![-n 1, n 0] := rfl

@[simp, grind =]
theorem unitTangent2D_apply_zero (n : EuclideanSpace ℝ (Fin 2)) : unitTangent2D n 0 = -n 1 := rfl

@[simp, grind =]
theorem unitTangent2D_apply_one (n : EuclideanSpace ℝ (Fin 2)) : unitTangent2D n 1 = n 0 := rfl

@[simp, grind =]
theorem unitTangent2D_zero : unitTangent2D 0 = 0 := by ext i; fin_cases i <;> simp

/-- Orthogonality of `unitTangent2D n` to `n`. -/
@[simp, grind =]
theorem inner_unitTangent2D_self (n : EuclideanSpace ℝ (Fin 2)) :
    ⟪unitTangent2D n, n⟫_ℝ = 0 :=
  EuclideanSpace.inner_rotQuarterFinTwoₗᵢ_self n

/-- `unitTangent2D` preserves Euclidean norm: `‖unitTangent2D n‖ = ‖n‖`. -/
@[simp, grind =]
theorem norm_unitTangent2D (n : EuclideanSpace ℝ (Fin 2)) :
    ‖unitTangent2D n‖ = ‖n‖ :=
  EuclideanSpace.rotQuarterFinTwoₗᵢ.norm_map n

/-- Planar tangential traction vector along `unitTangent2D n` for unit `n`. -/
theorem tangentialStressVec_fin2 (σ : Matrix (Fin 2) (Fin 2) ℝ)
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) :
    tangentialStressVec σ n = ⟪σ.toEuclideanLin n, unitTangent2D n⟫_ℝ • unitTangent2D n := by
  rw [tangentialStressVec_def, sub_eq_iff_eq_add]
  exact euclideanFinTwo_eq_inner_rotQuarter_add_inner_self hn (σ.toEuclideanLin n)

/-- Planar (`Fin 2`) normal–tangential traction pairing identity for unit `n`:
`⟪σ n, φ⟫ = normalStress σ n * ⟪φ, n⟫ + ⟪σ n, unitTangent2D n⟫ * ⟪φ, unitTangent2D n⟫`. -/
theorem inner_toEuclideanLin_eq_normal_add_tangential_fin2 (σ : Matrix (Fin 2) (Fin 2) ℝ)
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (φ : EuclideanSpace ℝ (Fin 2)) :
    ⟪σ.toEuclideanLin n, φ⟫_ℝ =
      normalStress σ n * ⟪φ, n⟫_ℝ +
        ⟪σ.toEuclideanLin n, unitTangent2D n⟫_ℝ * ⟪φ, unitTangent2D n⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_normal_add_tangential, tangentialStressVec_fin2 σ hn,
    real_inner_smul_left, real_inner_comm (unitTangent2D n) φ]

end PlanarFinTwo

end TractionSplitting

/-! ### 3. De Giorgi–Gauss–Green Nitsche Unilateral Contact Integration by Parts -/

section DeGiorgiNitsche

variable {d : ℕ}

private lemma nullMeasurableSet_of_lfp {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) : NullMeasurableSet s volume := by
  simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
    hs.nullMeasurableSet_restrict

private lemma integrableOn_inner_divMatrix_dom
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : ContDiffOn ℝ 1 σ U) (hφ : ContDiffOn ℝ 1 φ U) :
    IntegrableOn (fun x ↦ ⟪divMatrix σ x, φ x⟫_ℝ) Ω volume := by
  have hσij_cd : ∀ i j : Fin d, ContDiffOn ℝ 1 (fun y ↦ σ y i j) U := fun i j ↦ by
    let ev : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact ev.contDiff.contDiffOn.comp hσ (mapsTo_univ _ _)
  have hdivσ_cont : ContinuousOn (divMatrix σ) U := by
    refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn ?_
    refine continuousOn_pi.mpr fun i ↦ (ContDiffOn.sum fun j _ ↦
      ContDiffOn.partialDeriv (hσij_cd i j) hU (m := 0) (by norm_num) j).continuousOn
  exact ((hdivσ_cont.inner hφ.continuousOn).mono hsub).integrableOn_compact
    hΩ_bdd.isCompact_closure |>.mono_set subset_closure

/-- At every differentiability point `x`, `gradMatrix φ x` coincides with
`Matrix.deformationMatrix φ x`. -/
theorem gradMatrix_eq_deformationMatrix
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) :
    gradMatrix φ x = Matrix.deformationMatrix φ x := by
  ext i j
  rw [gradMatrix_apply, partialDeriv_proj j i hφ, partialDeriv_apply,
    ← Matrix.deformationMatrix_mulVec]
  change (Matrix.deformationMatrix φ x *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i =
    Matrix.deformationMatrix φ x i j
  simp [Matrix.mulVec, dotProduct]

/-- For a symmetric matrix `σ` and differentiable field `φ`,
`⟪σ, symmGrad φ x⟫ = ⟪σ, Matrix.deformationMatrix φ x⟫`. -/
theorem frobenius_inner_symmGrad_eq_deformationMatrix
    {σ : Matrix (Fin d) (Fin d) ℝ} (hσ : σ.IsSymm)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) :
    ⟪σ, symmGrad φ x⟫_ℝ = ⟪σ, Matrix.deformationMatrix φ x⟫_ℝ := by
  rw [symmGrad_def, gradMatrix_eq_deformationMatrix hφ, ← frobenius_inner_eq_infinitesimalStrain hσ]

private lemma continuousOn_sum_fin {α : Type*} [TopologicalSpace α] {s : Finset (Fin d)}
    {g : Fin d → α → ℝ} {U : Set α} (hg : ∀ i ∈ s, ContinuousOn (g i) U) :
    ContinuousOn (fun y ↦ ∑ i ∈ s, g i y) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Integrability of the boundary virtual-work pairing
`y ↦ ⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), φ y⟫` on `reducedBoundary volume ⊤ Ω`
against `μHE[d - 1]` for continuous `σ, φ` on `U ⊇ closure Ω`. -/
theorem integrableOn_inner_toEuclideanLin_reducedBoundary
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hsub : closure Ω ⊆ U)
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : ContinuousOn σ U) (hφ : ContinuousOn φ U) :
    IntegrableOn (fun y ↦ ⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), φ y⟫_ℝ)
      (reducedBoundary volume ⊤ Ω) μHE[d - 1] := by
  let R := reducedBoundary volume ⊤ Ω
  let ν := outerNormal volume ⊤ Ω
  let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (σ y)ᵀ.toEuclideanLin (φ y)
  have hR_sub_cl : R ⊆ closure Ω :=
    reducedBoundary_subset_frontier.trans frontier_subset_closure
  have hR_meas : MeasurableSet R := measurableSet_reducedBoundary_measurability
  have hR_fin : μHE[d - 1] R < ∞ := by
    have hlt := euclideanHausdorffMeasure_reducedBoundary_inter_lt_top (Ω := ⊤) Ω
      hΩ_bdd.isCompact_closure (subset_univ _)
    rw [finrank_euclideanSpace_fin] at hlt
    rwa [inter_eq_left.mpr hR_sub_cl] at hlt
  have hσij_cont : ∀ i j : Fin d, ContinuousOn (fun y ↦ σ y i j) U := fun i j ↦ by
    let ev : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact ev.continuous.comp_continuousOn hσ
  have hψ_coord : ∀ y j, ψ y j = ∑ i : Fin d, σ y i j * φ y i := fun y j ↦ by
    change ((σ y)ᵀ *ᵥ (φ y).ofLp) j = ∑ i : Fin d, σ y i j * φ y i
    simp [Matrix.mulVec, dotProduct]
  have hψ_cont : ContinuousOn ψ U := by
    refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn ?_
    refine continuousOn_pi.mpr fun j ↦ ?_
    have hsum : ContinuousOn (fun y ↦ ∑ i : Fin d, σ y i j * φ y i) U :=
      continuousOn_sum_fin fun i _ ↦
        (hσij_cont i j).mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hφ)
    exact hsum.congr fun y _ ↦ hψ_coord y j
  have hψ_eq : ∀ y, ⟪(σ y).toEuclideanLin (ν y), φ y⟫_ℝ = ⟪ψ y, ν y⟫_ℝ := fun y ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, ψ]
    change (φ y).ofLp ⬝ᵥ (σ y *ᵥ (ν y).ofLp) = (ν y).ofLp ⬝ᵥ ((σ y)ᵀ *ᵥ (φ y).ofLp)
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  obtain ⟨Cψ, hCψ⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn (hψ_cont.mono hsub)
  have hψ_mble : AEStronglyMeasurable ψ (μHE[d - 1].restrict R) :=
    (hψ_cont.mono (hR_sub_cl.trans hsub)).aestronglyMeasurable hR_meas
  have hν_mble : AEStronglyMeasurable ν (μHE[d - 1].restrict R) := by
    refine (measurable_outerNormalBorel (μ := volume) (Ω := ⊤)
      (s := Ω)).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem hR_meas] with y hy
    exact outerNormalBorel_of_mem hy
  have hf_mble : AEStronglyMeasurable (fun y ↦ ⟪ψ y, ν y⟫_ℝ) (μHE[d - 1].restrict R) :=
    continuous_inner.comp_aestronglyMeasurable (hψ_mble.prodMk hν_mble)
  have hf_bdd : ∀ᵐ y ∂((μHE[d - 1].restrict R).restrict univ), ‖⟪ψ y, ν y⟫_ℝ‖ ≤ max Cψ 0 := by
    rw [Measure.restrict_univ]
    filter_upwards [ae_restrict_mem hR_meas] with y hy
    calc ‖⟪ψ y, ν y⟫_ℝ‖ ≤ ‖ψ y‖ * ‖ν y‖ := abs_real_inner_le_norm _ _
      _ = ‖ψ y‖ := by rw [norm_outerNormal hy, mul_one]
      _ ≤ max Cψ 0 := (hCψ y (hR_sub_cl hy)).trans (le_max_left _ _)
  have hfun : (fun y ↦ ⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), φ y⟫_ℝ) =
      fun y ↦ ⟪ψ y, ν y⟫_ℝ := funext hψ_eq
  rw [hfun, IntegrableOn, ← integrableOn_univ]
  exact Measure.integrableOn_of_bounded
    (by rw [Measure.restrict_apply_univ]; exact hR_fin.ne) hf_mble hf_bdd

/-- Splitting a boundary integral on `reducedBoundary volume ⊤ Ω` across two disjoint boundary
pieces `Γ₁` and `Γ₂` covering `reducedBoundary volume ⊤ Ω` with measurable `Γ₂`. -/
theorem setIntegral_reducedBoundary_split
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcov : reducedBoundary volume ⊤ Ω ⊆ Γ₁ ∪ Γ₂) (hdisj : Disjoint Γ₁ Γ₂)
    (hΓ₂ : MeasurableSet Γ₂)
    (hf : IntegrableOn f (reducedBoundary volume ⊤ Ω) μHE[d - 1]) :
    ∫ y in reducedBoundary volume ⊤ Ω, f y ∂μHE[d - 1] =
      (∫ y in Γ₁ ∩ reducedBoundary volume ⊤ Ω, f y ∂μHE[d - 1]) +
        ∫ y in Γ₂ ∩ reducedBoundary volume ⊤ Ω, f y ∂μHE[d - 1] := by
  let R := reducedBoundary volume ⊤ Ω
  have hR_eq : R = (Γ₁ ∩ R) ∪ (Γ₂ ∩ R) := by
    ext y
    exact ⟨fun hy ↦ (hcov hy).elim (fun h1 ↦ Or.inl ⟨h1, hy⟩) (fun h2 ↦ Or.inr ⟨h2, hy⟩),
      fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ h2.2)⟩
  conv_lhs => rw [show reducedBoundary volume ⊤ Ω = R from rfl, hR_eq]
  exact setIntegral_union (hdisj.mono inter_subset_left inter_subset_left)
    (hΓ₂.inter measurableSet_reducedBoundary_measurability)
    (hf.mono_set inter_subset_right) (hf.mono_set inter_subset_right)

/-- **De Giorgi–Gauss–Green Nitsche unilateral contact integration by parts (`symmGrad` form)**:
for bounded `Ω` of locally finite perimeter, `C¹` symmetric `σ` and `φ` on an open neighborhood
`U` of `closure Ω`, disjoint `ΓD, ΓC` covering `∂* Ω` with measurable `ΓC`, `φ = 0` on
`ΓD ∩ ∂* Ω`, frictionless `tangentialStressVec (σ y) (ν y) = 0` and Signorini contact
`IsSignoriniContact ⟪u y, ν y⟫ (σₙ y)` on `ΓC ∩ ∂* Ω`, and `γ > 0`:
`-∫_Ω ⟪divMatrix σ, φ⟫ = ∫_Ω ⟪σ, symmGrad φ⟫ + (1 / γ) ∫_{ΓC ∩ ∂* Ω} max (uₙ - γ σₙ) 0 φₙ`. -/
theorem neg_integral_inner_divMatrix_eq_integral_inner_symmGrad_nitscheContact
    {Ω U ΓD ΓC : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasLocallyFinitePerimeterOn volume ⊤ Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : ContDiffOn ℝ 1 σ U) (hφ : ContDiffOn ℝ 1 φ U)
    (hσ_symm : ∀ y ∈ U, (σ y).IsSymm)
    (hΓC : MeasurableSet ΓC)
    (hcov : reducedBoundary volume ⊤ Ω ⊆ ΓD ∪ ΓC) (hdisj : Disjoint ΓD ΓC)
    (hφD : ∀ y ∈ ΓD ∩ reducedBoundary volume ⊤ Ω, φ y = 0)
    (hτC : ∀ y ∈ ΓC ∩ reducedBoundary volume ⊤ Ω,
      tangentialStressVec (σ y) (outerNormal volume ⊤ Ω y) = 0)
    (hC : ∀ y ∈ ΓC ∩ reducedBoundary volume ⊤ Ω,
      IsSignoriniContact (⟪u y, outerNormal volume ⊤ Ω y⟫_ℝ)
        (normalStress (σ y) (outerNormal volume ⊤ Ω y)))
    {γ : ℝ} (hγ : 0 < γ) :
    -(∫ x in Ω, ⟪divMatrix σ x, φ x⟫_ℝ) =
      (∫ x in Ω, ⟪σ x, symmGrad φ x⟫_ℝ) +
        (1 / γ) * ∫ y in ΓC ∩ reducedBoundary volume ⊤ Ω,
          max (⟪u y, outerNormal volume ⊤ Ω y⟫_ℝ -
            γ * normalStress (σ y) (outerNormal volume ⊤ Ω y)) 0 *
            ⟪φ y, outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1] := by
  have hIBP := neg_integral_inner_divMatrix_eq_integral_inner_symmGrad
    hΩ hΩ_bdd hU hsub hσ hφ hσ_symm
  have hint_bdy := integrableOn_inner_toEuclideanLin_reducedBoundary
    hΩ_bdd hsub hσ.continuousOn hφ.continuousOn
  have hsplit := setIntegral_reducedBoundary_split hcov hdisj hΓC hint_bdy
  have hD_zero :
      ∫ y in ΓD ∩ reducedBoundary volume ⊤ Ω,
        ⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), φ y⟫_ℝ ∂μHE[d - 1] = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by rw [hφD y hy, inner_zero_right]
  have hC_split :
      ∫ y in ΓC ∩ reducedBoundary volume ⊤ Ω,
        ⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), φ y⟫_ℝ ∂μHE[d - 1] =
      ∫ y in ΓC ∩ reducedBoundary volume ⊤ Ω,
        normalStress (σ y) (outerNormal volume ⊤ Ω y) *
          ⟪φ y, outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1] := by
    refine setIntegral_congr_fun
      (hΓC.inter measurableSet_reducedBoundary_measurability) fun y hy ↦ ?_
    rw [inner_toEuclideanLin_eq_normal_add_tangential, hτC y hy, inner_zero_left, add_zero]
  have hC_nit := setIntegral_mul_eq_nitsche μHE[d - 1]
    (hΓC.inter measurableSet_reducedBoundary_measurability)
    hγ (fun y ↦ ⟪φ y, outerNormal volume ⊤ Ω y⟫_ℝ) hC
  rw [hsplit, hD_zero, zero_add, hC_split, hC_nit] at hIBP
  linarith

/-- **De Giorgi–Gauss–Green Nitsche unilateral contact integration by parts** expressed in terms
of the full Jacobian `Matrix.deformationMatrix φ`. -/
theorem neg_integral_inner_divMatrix_eq_deformationMatrix_nitscheContact
    {Ω U ΓD ΓC : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasLocallyFinitePerimeterOn volume ⊤ Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : ContDiffOn ℝ 1 σ U) (hφ : ContDiffOn ℝ 1 φ U)
    (hσ_symm : ∀ y ∈ U, (σ y).IsSymm)
    (hΓC : MeasurableSet ΓC)
    (hcov : reducedBoundary volume ⊤ Ω ⊆ ΓD ∪ ΓC) (hdisj : Disjoint ΓD ΓC)
    (hφD : ∀ y ∈ ΓD ∩ reducedBoundary volume ⊤ Ω, φ y = 0)
    (hτC : ∀ y ∈ ΓC ∩ reducedBoundary volume ⊤ Ω,
      tangentialStressVec (σ y) (outerNormal volume ⊤ Ω y) = 0)
    (hC : ∀ y ∈ ΓC ∩ reducedBoundary volume ⊤ Ω,
      IsSignoriniContact (⟪u y, outerNormal volume ⊤ Ω y⟫_ℝ)
        (normalStress (σ y) (outerNormal volume ⊤ Ω y)))
    {γ : ℝ} (hγ : 0 < γ) :
    -(∫ x in Ω, ⟪divMatrix σ x, φ x⟫_ℝ) =
      (∫ x in Ω, ⟪σ x, Matrix.deformationMatrix φ x⟫_ℝ) +
        (1 / γ) * ∫ y in ΓC ∩ reducedBoundary volume ⊤ Ω,
          max (⟪u y, outerNormal volume ⊤ Ω y⟫_ℝ -
            γ * normalStress (σ y) (outerNormal volume ⊤ Ω y)) 0 *
            ⟪φ y, outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1] := by
  have h := neg_integral_inner_divMatrix_eq_integral_inner_symmGrad_nitscheContact
    hΩ hΩ_bdd hU hsub hσ hφ hσ_symm hΓC hcov hdisj hφD hτC hC hγ
  have hpair : ∫ x in Ω, ⟪σ x, symmGrad φ x⟫_ℝ =
      ∫ x in Ω, ⟪σ x, Matrix.deformationMatrix φ x⟫_ℝ := by
    refine setIntegral_congr_fun₀ (nullMeasurableSet_of_lfp hΩ) fun x hx ↦ ?_
    have hxU : x ∈ U := hsub (subset_closure hx)
    exact frobenius_inner_symmGrad_eq_deformationMatrix (hσ_symm x hxU)
      ((hφ.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero)
  rwa [hpair] at h

/-- **Dynamic momentum-balance Nitsche unilateral contact weak formulation**:
assuming `ρ • a x - divMatrix σ x = f x` on `Ω` alongside the Nitsche contact conditions:
`ρ ∫_Ω ⟪a, φ⟫ + ∫_Ω ⟪σ, symmGrad φ⟫ + (1 / γ) ∫_{ΓC ∩ ∂* Ω} max (uₙ - γ σₙ) 0 φₙ = ∫_Ω ⟪f, φ⟫`. -/
theorem integral_momentumBalance_nitscheContact
    {Ω U ΓD ΓC : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasLocallyFinitePerimeterOn volume ⊤ Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u φ a f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : ContDiffOn ℝ 1 σ U) (hφ : ContDiffOn ℝ 1 φ U)
    (hσ_symm : ∀ y ∈ U, (σ y).IsSymm)
    (hΓC : MeasurableSet ΓC)
    (hcov : reducedBoundary volume ⊤ Ω ⊆ ΓD ∪ ΓC) (hdisj : Disjoint ΓD ΓC)
    (hφD : ∀ y ∈ ΓD ∩ reducedBoundary volume ⊤ Ω, φ y = 0)
    (hτC : ∀ y ∈ ΓC ∩ reducedBoundary volume ⊤ Ω,
      tangentialStressVec (σ y) (outerNormal volume ⊤ Ω y) = 0)
    (hC : ∀ y ∈ ΓC ∩ reducedBoundary volume ⊤ Ω,
      IsSignoriniContact (⟪u y, outerNormal volume ⊤ Ω y⟫_ℝ)
        (normalStress (σ y) (outerNormal volume ⊤ Ω y)))
    {γ ρ : ℝ} (hγ : 0 < γ)
    (ha : IntegrableOn (fun x ↦ ⟪a x, φ x⟫_ℝ) Ω volume)
    (hmom : ∀ x ∈ Ω, ρ • a x - divMatrix σ x = f x) :
    ρ * (∫ x in Ω, ⟪a x, φ x⟫_ℝ) +
      (∫ x in Ω, ⟪σ x, symmGrad φ x⟫_ℝ) +
      (1 / γ) * ∫ y in ΓC ∩ reducedBoundary volume ⊤ Ω,
        max (⟪u y, outerNormal volume ⊤ Ω y⟫_ℝ -
          γ * normalStress (σ y) (outerNormal volume ⊤ Ω y)) 0 *
          ⟪φ y, outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1] =
      ∫ x in Ω, ⟪f x, φ x⟫_ℝ := by
  have hIBP := neg_integral_inner_divMatrix_eq_integral_inner_symmGrad_nitscheContact
    hΩ hΩ_bdd hU hsub hσ hφ hσ_symm hΓC hcov hdisj hφD hτC hC hγ
  have hdiv_int := integrableOn_inner_divMatrix_dom hΩ_bdd hU hsub hσ hφ
  have hf_eq : ∫ x in Ω, ⟪f x, φ x⟫_ℝ =
      ∫ x in Ω, (ρ * ⟪a x, φ x⟫_ℝ - ⟪divMatrix σ x, φ x⟫_ℝ) := by
    refine setIntegral_congr_fun₀ (nullMeasurableSet_of_lfp hΩ) fun x hx ↦ ?_
    rw [← hmom x hx, inner_sub_left, real_inner_smul_left]
  rw [hf_eq, integral_sub (ha.const_mul ρ) hdiv_int, integral_const_mul]
  linarith

/-- A `C²` displacement field `u` on an open set `U` produces a `C¹` Hooke stress field
`Elasticity.hookeStressField lam μs u` on `U`. -/
theorem contDiffOn_hookeStressField (lam μs : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) :
    ContDiffOn ℝ 1 (hookeStressField lam μs u) U := by
  have hentry : ContDiffOn ℝ 1 (fun y (i j : Fin d) ↦ symmGrad u y i j) U := by
    refine contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_
    have h1 : ContDiffOn ℝ 1 (partialDeriv j (fun z ↦ u z i)) U :=
      ContDiffOn.partialDeriv
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hu (mapsTo_univ _ _))
        hU (m := 1) (by norm_num) j
    have h2 : ContDiffOn ℝ 1 (partialDeriv i (fun z ↦ u z j)) U :=
      ContDiffOn.partialDeriv
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn.comp hu (mapsTo_univ _ _))
        hU (m := 1) (by norm_num) i
    have hEq : (fun y ↦ symmGrad u y i j) =
        fun y ↦ (1 / 2 : ℝ) * (partialDeriv j (fun z ↦ u z i) y +
          partialDeriv i (fun z ↦ u z j) y) := funext fun y ↦ symmGrad_apply u y i j
    rw [hEq]
    exact contDiffOn_const.mul (h1.add h2)
  let Mof : (Fin d → Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := hookeStress lam μs
        map_add' := hookeStress_add lam μs
        map_smul' := fun c ε ↦ hookeStress_smul lam μs c ε }
  change ContDiffOn ℝ 1 (fun y ↦ L (Mof (fun i j ↦ symmGrad u y i j))) U
  exact (L.comp Mof).contDiff.contDiffOn.comp hentry (mapsTo_univ _ _)

/-- Isotropic Hooke specialization of the Nitsche unilateral contact integration-by-parts
identity for a `C²` displacement field `u`. -/
theorem neg_integral_inner_divMatrix_hookeStressField_nitscheContact
    (lam μs : ℝ) {Ω U ΓD ΓC : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasLocallyFinitePerimeterOn volume ⊤ Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {u φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ 2 u U) (hφ : ContDiffOn ℝ 1 φ U)
    (hΓC : MeasurableSet ΓC)
    (hcov : reducedBoundary volume ⊤ Ω ⊆ ΓD ∪ ΓC) (hdisj : Disjoint ΓD ΓC)
    (hφD : ∀ y ∈ ΓD ∩ reducedBoundary volume ⊤ Ω, φ y = 0)
    (hτC : ∀ y ∈ ΓC ∩ reducedBoundary volume ⊤ Ω,
      tangentialStressVec (hookeStressField lam μs u y) (outerNormal volume ⊤ Ω y) = 0)
    (hC : ∀ y ∈ ΓC ∩ reducedBoundary volume ⊤ Ω,
      IsSignoriniContact (⟪u y, outerNormal volume ⊤ Ω y⟫_ℝ)
        (normalStress (hookeStressField lam μs u y) (outerNormal volume ⊤ Ω y)))
    {γ : ℝ} (hγ : 0 < γ) :
    -(∫ x in Ω, ⟪divMatrix (hookeStressField lam μs u) x, φ x⟫_ℝ) =
      (∫ x in Ω, ⟪hookeStressField lam μs u x, symmGrad φ x⟫_ℝ) +
        (1 / γ) * ∫ y in ΓC ∩ reducedBoundary volume ⊤ Ω,
          max (⟪u y, outerNormal volume ⊤ Ω y⟫_ℝ -
            γ * normalStress (hookeStressField lam μs u y) (outerNormal volume ⊤ Ω y)) 0 *
            ⟪φ y, outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1] :=
  neg_integral_inner_divMatrix_eq_integral_inner_symmGrad_nitscheContact
    hΩ hΩ_bdd hU hsub (contDiffOn_hookeStressField lam μs hU hu) hφ
    (fun y _ ↦ isSymm_hookeStressField lam μs u y) hΓC hcov hdisj hφD hτC hC hγ

end DeGiorgiNitsche

/-! ### 4. 3D-Formula Deviatoric and von Mises Equivalent Stress -/

section VonMisesStress

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Three-dimensional deviatoric stress formula `σ - (1 / 3) (tr σ) I` on `Matrix ι ι ℝ`. -/
def devStress3D (σ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  σ - (1 / 3 : ℝ) • σ.trace • (1 : Matrix ι ι ℝ)

/-- Definitional unfolding of `Elasticity.devStress3D`. -/
theorem devStress3D_def (σ : Matrix ι ι ℝ) :
    devStress3D σ = σ - (1 / 3 : ℝ) • σ.trace • (1 : Matrix ι ι ℝ) := rfl

@[simp, grind =]
theorem devStress3D_apply (σ : Matrix ι ι ℝ) (i j : ι) :
    devStress3D σ i j = σ i j - (1 / 3 : ℝ) * σ.trace * (1 : Matrix ι ι ℝ) i j := by
  simp only [devStress3D_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

@[simp, grind =]
theorem devStress3D_zero : devStress3D (0 : Matrix ι ι ℝ) = 0 := by ext i j; simp

theorem devStress3D_add (σ₁ σ₂ : Matrix ι ι ℝ) :
    devStress3D (σ₁ + σ₂) = devStress3D σ₁ + devStress3D σ₂ := by
  ext i j; simp only [devStress3D_apply, Matrix.add_apply, trace_add]; ring

theorem devStress3D_smul (c : ℝ) (σ : Matrix ι ι ℝ) :
    devStress3D (c • σ) = c • devStress3D σ := by
  ext i j; simp only [devStress3D_apply, Matrix.smul_apply, trace_smul, smul_eq_mul]; ring

theorem isSymm_devStress3D {σ : Matrix ι ι ℝ} (hσ : σ.IsSymm) : (devStress3D σ).IsSymm := by
  rw [IsSymm, devStress3D_def, transpose_sub, transpose_smul, transpose_smul, transpose_one,
    hσ.eq]

/-- On `3 × 3` matrices (or any index type of cardinality `3`), `devStress3D` coincides with
`Elasticity.deviatoric`. -/
theorem devStress3D_eq_deviatoric_of_card_eq_three (h3 : Fintype.card ι = 3)
    (σ : Matrix ι ι ℝ) : devStress3D σ = deviatoric σ := by
  rw [devStress3D_def, deviatoric_def, h3]; norm_num

@[simp, grind =]
theorem trace_devStress3D_fin3 (σ : Matrix (Fin 3) (Fin 3) ℝ) : (devStress3D σ).trace = 0 := by
  rw [devStress3D_eq_deviatoric_of_card_eq_three (Fintype.card_fin 3), trace_deviatoric]

theorem devStress3D_smul_one_fin3 (p : ℝ) :
    devStress3D (p • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
  rw [devStress3D_smul, devStress3D_eq_deviatoric_of_card_eq_three (Fintype.card_fin 3),
    deviatoric_one, smul_zero]

/-- Von Mises equivalent stress `√((3 / 2) * ⟪devStress3D σ, devStress3D σ⟫)` on `Matrix ι ι ℝ`. -/
def vonMisesStress (σ : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt ((3 / 2 : ℝ) * ⟪devStress3D σ, devStress3D σ⟫_ℝ)

/-- Definitional unfolding of `Elasticity.vonMisesStress`. -/
theorem vonMisesStress_def (σ : Matrix ι ι ℝ) :
    vonMisesStress σ = Real.sqrt ((3 / 2 : ℝ) * ⟪devStress3D σ, devStress3D σ⟫_ℝ) := rfl

/-- Nonnegativity of `vonMisesStress σ`. -/
theorem vonMisesStress_nonneg (σ : Matrix ι ι ℝ) : 0 ≤ vonMisesStress σ :=
  Real.sqrt_nonneg _

/-- Exact square of `vonMisesStress σ`: `(vonMisesStress σ) ^ 2 = (3 / 2) * ‖devStress3D σ‖ ^ 2`. -/
theorem vonMisesStress_sq (σ : Matrix ι ι ℝ) :
    vonMisesStress σ ^ 2 = (3 / 2 : ℝ) * ⟪devStress3D σ, devStress3D σ⟫_ℝ := by
  rw [vonMisesStress_def]
  exact Real.sq_sqrt (mul_nonneg (by positivity) real_inner_self_nonneg)

@[simp, grind =]
theorem vonMisesStress_zero : vonMisesStress (0 : Matrix ι ι ℝ) = 0 := by
  rw [vonMisesStress_def, devStress3D_zero, inner_zero_left, mul_zero, Real.sqrt_zero]

/-- Positive homogeneity of `vonMisesStress`: `vonMisesStress (c • σ) = |c| * vonMisesStress σ`. -/
theorem vonMisesStress_smul (c : ℝ) (σ : Matrix ι ι ℝ) :
    vonMisesStress (c • σ) = |c| * vonMisesStress σ := by
  rw [vonMisesStress_def, devStress3D_smul, frobenius_inner_smul_left, RCLike.conj_to_real,
    real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real]
  rw [show (3 / 2 : ℝ) * (c * (c * ⟪devStress3D σ, devStress3D σ⟫_ℝ)) =
      c ^ 2 * ((3 / 2 : ℝ) * ⟪devStress3D σ, devStress3D σ⟫_ℝ) by ring]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, vonMisesStress_def]

/-- Every hydrostatic `3 × 3` stress tensor `p • I` has zero von Mises stress. -/
theorem vonMisesStress_hydrostatic_fin3 (p : ℝ) :
    vonMisesStress (p • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
  rw [vonMisesStress_def, devStress3D_smul_one_fin3, inner_zero_left, mul_zero, Real.sqrt_zero]

/-- Uniaxial `3 × 3` stress `diag(s, 0, 0)` has von Mises stress `|s|`. -/
theorem vonMisesStress_uniaxial_fin3 (s : ℝ) :
    vonMisesStress (Matrix.diagonal ![s, 0, 0]) = |s| := by
  let σ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![s, 0, 0]
  have htr : σ.trace = s := by simp [σ, Matrix.trace, Fin.sum_univ_three]
  have hnorm : ⟪devStress3D σ, devStress3D σ⟫_ℝ = (2 / 3 : ℝ) * s ^ 2 := by
    rw [frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_three, devStress3D_apply, htr, σ]; norm_num; ring
  rw [vonMisesStress_def, hnorm, show (3 / 2 : ℝ) * ((2 / 3 : ℝ) * s ^ 2) = s ^ 2 by ring,
    Real.sqrt_sq_eq_abs]

/-- Pure-shear `3 × 3` stress `e₀ ⊗ e₁ + e₁ ⊗ e₀` has von Mises stress `√3`. -/
theorem vonMisesStress_pureShear_fin3 :
    let σ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
    vonMisesStress σ = Real.sqrt 3 := by
  intro σ
  have htr : σ.trace = 0 := by rw [Matrix.trace, Fin.sum_univ_three]; simp [σ]
  have hnorm : ⟪devStress3D σ, devStress3D σ⟫_ℝ = 2 := by
    rw [frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_three, devStress3D_apply, htr, σ]; norm_num
  rw [vonMisesStress_def, hnorm]; norm_num

end VonMisesStress

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Active-contact witness `(a, b) = (0, -2)`: satisfies Signorini complementarity and matches
`nitscheContactFun γ 0 (-2) = -2` for every `γ > 0`. -/
theorem signorini_activeContact_witness :
    IsSignoriniContact 0 (-2) ∧ ∀ γ : ℝ, 0 < γ → nitscheContactFun γ 0 (-2) = -2 :=
  ⟨⟨le_rfl, by norm_num, zero_mul _⟩, fun _ hγ ↦
    ((isSignoriniContact_iff_nitsche hγ).mp ⟨le_rfl, by norm_num, zero_mul _⟩).symm⟩

/-- Open-gap witness `(a, b) = (-3, 0)`: satisfies Signorini complementarity and yields
`nitscheContactFun γ (-3) 0 = 0` for every `γ ≥ 0`. -/
theorem signorini_gap_witness :
    IsSignoriniContact (-3) 0 ∧ ∀ γ : ℝ, 0 ≤ γ → nitscheContactFun γ (-3) 0 = 0 :=
  ⟨⟨by norm_num, le_rfl, mul_zero _⟩, fun _ _ ↦ nitscheContactFun_of_le (by linarith)⟩

/-- Sharpness counterexample for negative parameter `γ = -1`: both directions of the
Alart–Curnier equivalence fail at `γ = -1`. -/
theorem nitscheContactFun_neg_gamma_counterexample :
    IsSignoriniContact 0 (-2) ∧ nitscheContactFun (-1) 0 (-2) ≠ -2 ∧
      nitscheContactFun (-1) 0 2 = 2 ∧ ¬ IsSignoriniContact 0 2 := by
  refine ⟨⟨le_rfl, by norm_num, zero_mul _⟩, ?_, ?_, by simp [isSignoriniContact_iff]⟩ <;>
    (rw [nitscheContactFun_def]; norm_num)

/-- Non-contact positive traction violation witness `(a, b) = (0, 1)`: fails
`IsSignoriniContact` and fails `nitscheContactFun γ 0 1 = 1` for every `γ > 0`. -/
theorem signorini_positiveTraction_violation :
    ¬ IsSignoriniContact 0 1 ∧ ∀ γ : ℝ, 0 < γ → nitscheContactFun γ 0 1 ≠ 1 := by
  refine ⟨by simp [isSignoriniContact_iff], fun _ hγ ↦ ?_⟩
  rw [nitscheContactFun_of_le (by linarith)]; norm_num

/-- Non-vacuity witness on the 2D unit disk `Ω = ball 0 1 ⊆ ℝ²` with nonzero hydrostatic
compression `σ = (-2) • I`, `u = 0`, `φ x = x`, `ΓD = ∅`, `ΓC = univ`, and `γ = 1`: all
hypotheses of `neg_integral_inner_divMatrix_eq_integral_inner_symmGrad_nitscheContact` are jointly
satisfied, with volume strain pairing `∫_Ω ⟪σ, symmGrad φ⟫ = -4 * volume.real Ω`. -/
theorem nitscheContact_ball_fin_two_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := 0
    let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
    HasLocallyFinitePerimeterOn volume ⊤ Ω ∧ Bornology.IsBounded Ω ∧
      (∀ y ∈ univ, (σ y).IsSymm) ∧
      (∀ y ∈ univ ∩ reducedBoundary volume ⊤ Ω,
        tangentialStressVec (σ y) (outerNormal volume ⊤ Ω y) = 0 ∧
          IsSignoriniContact (⟪u y, outerNormal volume ⊤ Ω y⟫_ℝ)
            (normalStress (σ y) (outerNormal volume ⊤ Ω y))) ∧
      -(∫ x in Ω, ⟪divMatrix σ x, φ x⟫_ℝ) =
        (∫ x in Ω, ⟪σ x, symmGrad φ x⟫_ℝ) +
          (1 / 1 : ℝ) * ∫ y in univ ∩ reducedBoundary volume ⊤ Ω,
            max (⟪u y, outerNormal volume ⊤ Ω y⟫_ℝ -
              1 * normalStress (σ y) (outerNormal volume ⊤ Ω y)) 0 *
              ⟪φ y, outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[2 - 1] ∧
      ∫ x in Ω, ⟪σ x, symmGrad φ x⟫_ℝ = -4 * volume.real Ω := by
  intro Ω σ u φ
  have hΩ : HasLocallyFinitePerimeterOn volume ⊤ Ω := hasLocallyFinitePerimeterOn_ball_fin_two
  have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_ball
  have hσ_symm : ∀ y ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))), (σ y).IsSymm := fun _ _ ↦
    isSymm_one.smul (-2)
  have hτC : ∀ y ∈ univ ∩ reducedBoundary volume ⊤ Ω,
      tangentialStressVec (σ y) (outerNormal volume ⊤ Ω y) = 0 := fun y hy ↦
    tangentialStressVec_smul_one_of_norm_eq_one (-2) (norm_outerNormal hy.2)
  have hC : ∀ y ∈ univ ∩ reducedBoundary volume ⊤ Ω,
      IsSignoriniContact (⟪u y, outerNormal volume ⊤ Ω y⟫_ℝ)
        (normalStress (σ y) (outerNormal volume ⊤ Ω y)) := fun y hy ↦ by
    simp only [u, Pi.zero_apply, inner_zero_left, σ,
      normalStress_smul_one_of_norm_eq_one (-2) (norm_outerNormal hy.2)]
    exact ⟨le_rfl, by norm_num, zero_mul _⟩
  have hIBP := neg_integral_inner_divMatrix_eq_integral_inner_symmGrad_nitscheContact
    hΩ hΩ_bdd isOpen_univ (subset_univ _) contDiffOn_const contDiff_id.contDiffOn hσ_symm
    MeasurableSet.univ (fun y _ ↦ Or.inr (mem_univ y)) (empty_disjoint univ)
    (fun _ h ↦ absurd h.1 (notMem_empty _)) hτC hC one_pos
  have hsymm_one : ∀ x, symmGrad φ x = (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun x ↦ by
    have hEq : φ = fun y ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin y := by
      ext y i; simp [φ]
    rw [hEq, symmGrad_toEuclideanLin, Matrix.infinitesimalStrain_eq_self_of_isSymm isSymm_one]
  have hvol : ∫ x in Ω, ⟪σ x, symmGrad φ x⟫_ℝ = -4 * volume.real Ω := by
    have hpt : ∀ x ∈ Ω, ⟪σ x, symmGrad φ x⟫_ℝ = (-4 : ℝ) := fun x _ ↦ by
      simp only [hsymm_one x, σ, frobenius_inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, show ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = 2 by
          rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
          simp [Fin.sum_univ_two]; norm_num]
      norm_num
    rw [setIntegral_congr_fun measurableSet_ball hpt, setIntegral_const, smul_eq_mul]; ring
  exact ⟨hΩ, hΩ_bdd, hσ_symm, fun y hy ↦ ⟨hτC y hy, hC y hy⟩, hIBP, hvol⟩

end Witnesses

end Elasticity

end
