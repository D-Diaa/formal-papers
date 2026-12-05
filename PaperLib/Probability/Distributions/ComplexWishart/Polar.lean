module

public import PaperLib.Probability.Distributions.ComplexWishart.Basic

import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Polar Representation of the $2 \times 2$ Complex Wishart Distribution

Layer 3 polar-coordinate theory for the $2 \times 2$ complex Wishart family (Lee et al. 1994):
normalized and look-scaled polar coordinate maps on $2 \times 2$ Hermitian coordinates, the open
polar positive-definite cone, unscaled and $L$-look scaled polar joint Lebesgue densities,
measure-level pushforwards of `scaledComplexWishart2Measure` under both coordinate maps, exact
density normalization and first intensity moments, and the null-ray sample-phase theorem.

## Main declarations
- `ProbabilityTheory.normalizedPolarCoords2`, `ProbabilityTheory.lookScaledPolarCoords2`
- `ProbabilityTheory.IsComplexPolarCone2`, `ProbabilityTheory.complexPolarCone2`
- `ProbabilityTheory.complexWishart2PolarPDFReal`,
  `ProbabilityTheory.scaledComplexWishart2PolarPDFReal`
- `ProbabilityTheory.map_normalizedPolarCoords2_scaledComplexWishart2Measure`,
  `ProbabilityTheory.map_lookScaledPolarCoords2_scaledComplexWishart2Measure`
- `ProbabilityTheory.integral_complexWishart2PolarPDFReal_eq_one`,
  `ProbabilityTheory.integral_scaledComplexWishart2PolarPDFReal_eq_one`
- `ProbabilityTheory.integral_fst_scaledComplexWishart2PolarPDFReal`,
  `ProbabilityTheory.integral_fst_complexWishart2PolarPDFReal`
- `ProbabilityTheory.scaledComplexWishart2Measure_arg_eq_zero`,
  `ProbabilityTheory.scaledComplexWishart2Measure_arg_eq_zero_ne_one`
-/

@[expose] public section

namespace ProbabilityTheory

open Matrix MeasureTheory Real Set
open scoped ComplexOrder ENNReal

/-! ### Section 1: Polar Coordinate Maps -/

/-- Normalized polar coordinates
$(z_{11}/\sigma_{11}, z_{22}/\sigma_{22}, \lVert z_{12} \rVert / \sqrt{\sigma_{11}\sigma_{22}},
\arg z_{12}) \in \mathbb{R}^4$ relative to diagonal scales $\sigma_{11}, \sigma_{22}$. -/
noncomputable def normalizedPolarCoords2 (σ₁₁ σ₂₂ : ℝ) (x : (ℝ × ℝ) × ℂ) : ℝ × ℝ × ℝ × ℝ :=
  (x.1.1 / σ₁₁, x.1.2 / σ₂₂, ‖x.2‖ / √(σ₁₁ * σ₂₂), Complex.arg x.2)

lemma normalizedPolarCoords2_def (σ₁₁ σ₂₂ : ℝ) (x : (ℝ × ℝ) × ℂ) :
    normalizedPolarCoords2 σ₁₁ σ₂₂ x =
      (x.1.1 / σ₁₁, x.1.2 / σ₂₂, ‖x.2‖ / √(σ₁₁ * σ₂₂), Complex.arg x.2) := rfl

@[simp, grind =] lemma normalizedPolarCoords2_fst (σ₁₁ σ₂₂ : ℝ) (x : (ℝ × ℝ) × ℂ) :
    (normalizedPolarCoords2 σ₁₁ σ₂₂ x).1 = x.1.1 / σ₁₁ := rfl

@[simp, grind =] lemma normalizedPolarCoords2_snd_fst (σ₁₁ σ₂₂ : ℝ) (x : (ℝ × ℝ) × ℂ) :
    (normalizedPolarCoords2 σ₁₁ σ₂₂ x).2.1 = x.1.2 / σ₂₂ := rfl

@[simp, grind =] lemma normalizedPolarCoords2_snd_snd_fst (σ₁₁ σ₂₂ : ℝ) (x : (ℝ × ℝ) × ℂ) :
    (normalizedPolarCoords2 σ₁₁ σ₂₂ x).2.2.1 = ‖x.2‖ / √(σ₁₁ * σ₂₂) := rfl

@[simp, grind =] lemma normalizedPolarCoords2_snd_snd_snd (σ₁₁ σ₂₂ : ℝ) (x : (ℝ × ℝ) × ℂ) :
    (normalizedPolarCoords2 σ₁₁ σ₂₂ x).2.2.2 = Complex.arg x.2 := rfl

/-- Measurability of `normalizedPolarCoords2 σ₁₁ σ₂₂`. -/
@[fun_prop] theorem measurable_normalizedPolarCoords2 (σ₁₁ σ₂₂ : ℝ) :
    Measurable (normalizedPolarCoords2 σ₁₁ σ₂₂) :=
  ((measurable_fst.comp measurable_fst).div_const σ₁₁).prodMk <|
    ((measurable_snd.comp measurable_fst).div_const σ₂₂).prodMk <|
      ((continuous_norm.comp continuous_snd).measurable.div_const √(σ₁₁ * σ₂₂)).prodMk
        (Complex.measurable_arg.comp measurable_snd)

/-- Look-scaled polar coordinates
$(L z_{11}/\sigma_{11}, L z_{22}/\sigma_{22},
L \lVert z_{12} \rVert / \sqrt{\sigma_{11}\sigma_{22}}, \arg z_{12}) \in \mathbb{R}^4$. -/
noncomputable def lookScaledPolarCoords2 (L σ₁₁ σ₂₂ : ℝ) (x : (ℝ × ℝ) × ℂ) : ℝ × ℝ × ℝ × ℝ :=
  (L * x.1.1 / σ₁₁, L * x.1.2 / σ₂₂, L * ‖x.2‖ / √(σ₁₁ * σ₂₂), Complex.arg x.2)

lemma lookScaledPolarCoords2_def (L σ₁₁ σ₂₂ : ℝ) (x : (ℝ × ℝ) × ℂ) :
    lookScaledPolarCoords2 L σ₁₁ σ₂₂ x =
      (L * x.1.1 / σ₁₁, L * x.1.2 / σ₂₂, L * ‖x.2‖ / √(σ₁₁ * σ₂₂), Complex.arg x.2) := rfl

@[simp, grind =] lemma lookScaledPolarCoords2_fst (L σ₁₁ σ₂₂ : ℝ) (x : (ℝ × ℝ) × ℂ) :
    (lookScaledPolarCoords2 L σ₁₁ σ₂₂ x).1 = L * x.1.1 / σ₁₁ := rfl

@[simp, grind =] lemma lookScaledPolarCoords2_snd_fst (L σ₁₁ σ₂₂ : ℝ) (x : (ℝ × ℝ) × ℂ) :
    (lookScaledPolarCoords2 L σ₁₁ σ₂₂ x).2.1 = L * x.1.2 / σ₂₂ := rfl

@[simp, grind =] lemma lookScaledPolarCoords2_snd_snd_fst (L σ₁₁ σ₂₂ : ℝ) (x : (ℝ × ℝ) × ℂ) :
    (lookScaledPolarCoords2 L σ₁₁ σ₂₂ x).2.2.1 = L * ‖x.2‖ / √(σ₁₁ * σ₂₂) := rfl

@[simp, grind =] lemma lookScaledPolarCoords2_snd_snd_snd (L σ₁₁ σ₂₂ : ℝ) (x : (ℝ × ℝ) × ℂ) :
    (lookScaledPolarCoords2 L σ₁₁ σ₂₂ x).2.2.2 = Complex.arg x.2 := rfl

@[simp] lemma lookScaledPolarCoords2_one (σ₁₁ σ₂₂ : ℝ) (x : (ℝ × ℝ) × ℂ) :
    lookScaledPolarCoords2 1 σ₁₁ σ₂₂ x = normalizedPolarCoords2 σ₁₁ σ₂₂ x := by
  simp [lookScaledPolarCoords2_def, normalizedPolarCoords2_def]

/-- Measurability of `lookScaledPolarCoords2 L σ₁₁ σ₂₂`. -/
@[fun_prop] theorem measurable_lookScaledPolarCoords2 (L σ₁₁ σ₂₂ : ℝ) :
    Measurable (lookScaledPolarCoords2 L σ₁₁ σ₂₂) :=
  ((measurable_const.mul (measurable_fst.comp measurable_fst)).div_const σ₁₁).prodMk <|
    ((measurable_const.mul (measurable_snd.comp measurable_fst)).div_const σ₂₂).prodMk <|
      ((measurable_const.mul (continuous_norm.comp continuous_snd).measurable).div_const
        √(σ₁₁ * σ₂₂)).prodMk (Complex.measurable_arg.comp measurable_snd)

/-- Expressing `lookScaledPolarCoords2` as `normalizedPolarCoords2` with rescaled variances
$\sigma_{11}/L, \sigma_{22}/L$ when $L > 0$ and $\sigma_{11}, \sigma_{22} \ge 0$. -/
theorem lookScaledPolarCoords2_eq_normalizedPolarCoords2_div {L σ₁₁ σ₂₂ : ℝ} (hL : 0 < L)
    (h₁ : 0 ≤ σ₁₁) (h₂ : 0 ≤ σ₂₂) :
    lookScaledPolarCoords2 L σ₁₁ σ₂₂ = normalizedPolarCoords2 (σ₁₁ / L) (σ₂₂ / L) := by
  have hsq : √(σ₁₁ / L * (σ₂₂ / L)) = √(σ₁₁ * σ₂₂) / L := by
    rw [show σ₁₁ / L * (σ₂₂ / L) = (σ₁₁ * σ₂₂) / L ^ 2 by ring,
      sqrt_div (mul_nonneg h₁ h₂), sqrt_sq hL.le]
  ext x
  · dsimp only [lookScaledPolarCoords2_fst, normalizedPolarCoords2_fst]; field_simp [hL.ne']
  · dsimp only [lookScaledPolarCoords2_snd_fst, normalizedPolarCoords2_snd_fst]; field_simp [hL.ne']
  · dsimp only [lookScaledPolarCoords2_snd_snd_fst, normalizedPolarCoords2_snd_snd_fst]
    rw [hsq, div_div_eq_mul_div, mul_comm ‖x.2‖ L]
  · rfl

/-! ### Section 2: Polar Positive-Definite Cone -/

/-- Open polar positive-definite cone domain on $\mathbb{R}^4$:
$0 < B_1$, $0 < B_2$, $0 < \eta$, $\eta^2 < B_1 B_2$, and $\Delta \in (-\pi, \pi)$. -/
def IsComplexPolarCone2 (p : ℝ × ℝ × ℝ × ℝ) : Prop :=
  0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 ∧ p.2.2.1 ^ 2 < p.1 * p.2.1 ∧ p.2.2.2 ∈ Ioo (-π) π

lemma isComplexPolarCone2_def (p : ℝ × ℝ × ℝ × ℝ) :
    IsComplexPolarCone2 p ↔
      0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 ∧ p.2.2.1 ^ 2 < p.1 * p.2.1 ∧ p.2.2.2 ∈ Ioo (-π) π :=
  Iff.rfl

/-- The open polar cone set `{p : ℝ × ℝ × ℝ × ℝ | IsComplexPolarCone2 p}`. -/
def complexPolarCone2 : Set (ℝ × ℝ × ℝ × ℝ) := {p | IsComplexPolarCone2 p}

lemma complexPolarCone2_def :
    complexPolarCone2 = {p : ℝ × ℝ × ℝ × ℝ | IsComplexPolarCone2 p} := rfl

@[simp, grind =] lemma mem_complexPolarCone2_iff (p : ℝ × ℝ × ℝ × ℝ) :
    p ∈ complexPolarCone2 ↔ IsComplexPolarCone2 p := Iff.rfl

/-- The polar positive-definite cone `complexPolarCone2` is open in $\mathbb{R}^4$. -/
theorem isOpen_complexPolarCone2 : IsOpen complexPolarCone2 := by
  have hc1 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.1) := continuous_fst
  have hc2 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.1) := continuous_fst.comp continuous_snd
  have hc3 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hc4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  exact (isOpen_lt continuous_const hc1).inter <| (isOpen_lt continuous_const hc2).inter <|
    (isOpen_lt continuous_const hc3).inter <| (isOpen_lt (hc3.pow 2) (hc1.mul hc2)).inter <|
      isOpen_Ioo.preimage hc4

/-- The polar positive-definite cone `complexPolarCone2` is measurable. -/
theorem measurableSet_complexPolarCone2 : MeasurableSet complexPolarCone2 :=
  isOpen_complexPolarCone2.measurableSet

/-- Positive radial/intensity scaling invariance of `IsComplexPolarCone2`. -/
theorem isComplexPolarCone2_scale_iff {c : ℝ} (hc : 0 < c) (p : ℝ × ℝ × ℝ × ℝ) :
    IsComplexPolarCone2 (c * p.1, c * p.2.1, c * p.2.2.1, p.2.2.2) ↔ IsComplexPolarCone2 p := by
  simp only [isComplexPolarCone2_def, mul_pos_iff_of_pos_left hc]
  rw [show ((c * p.2.2.1) ^ 2 < c * p.1 * (c * p.2.1)) ↔ (p.2.2.1 ^ 2 < p.1 * p.2.1) by
    rw [show (c * p.2.2.1) ^ 2 = c ^ 2 * p.2.2.1 ^ 2 by ring,
      show c * p.1 * (c * p.2.1) = c ^ 2 * (p.1 * p.2.1) by ring]
    exact mul_lt_mul_iff_right₀ (sq_pos_of_pos hc)]

/-! ### Section 3: Unscaled and $L$-Look Scaled Polar Joint Densities -/

/-- Unscaled $2 \times 2$ complex Wishart polar joint Lebesgue density (Lee et al. 1994) on
$\mathbb{R}^4$, supported on $L > 1$, $\lVert \rho_c \rVert < 1$, and `IsComplexPolarCone2`. -/
noncomputable def complexWishart2PolarPDFReal (L : ℝ) (ρc : ℂ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  Set.indicator {q : ℝ × ℝ × ℝ × ℝ | 1 < L ∧ ‖ρc‖ < 1 ∧ IsComplexPolarCone2 q}
    (fun q ↦ q.2.2.1 * (q.1 * q.2.1 - q.2.2.1 ^ 2) ^ (L - 2) /
      (π * (1 - ‖ρc‖ ^ 2) ^ L * Gamma L * Gamma (L - 1)) *
      exp (-(q.1 + q.2.1 - 2 * q.2.2.1 * ‖ρc‖ * cos (q.2.2.2 - Complex.arg ρc)) /
        (1 - ‖ρc‖ ^ 2))) p

lemma complexWishart2PolarPDFReal_def (L : ℝ) (ρc : ℂ) (p : ℝ × ℝ × ℝ × ℝ) :
    complexWishart2PolarPDFReal L ρc p =
      Set.indicator {q : ℝ × ℝ × ℝ × ℝ | 1 < L ∧ ‖ρc‖ < 1 ∧ IsComplexPolarCone2 q}
        (fun q ↦ q.2.2.1 * (q.1 * q.2.1 - q.2.2.1 ^ 2) ^ (L - 2) /
          (π * (1 - ‖ρc‖ ^ 2) ^ L * Gamma L * Gamma (L - 1)) *
          exp (-(q.1 + q.2.1 - 2 * q.2.2.1 * ‖ρc‖ * cos (q.2.2.2 - Complex.arg ρc)) /
            (1 - ‖ρc‖ ^ 2))) p := rfl

/-- Evaluation of `complexWishart2PolarPDFReal` on its active support. -/
theorem complexWishart2PolarPDFReal_of_mem {L : ℝ} (hL : 1 < L) {ρc : ℂ} (hρ : ‖ρc‖ < 1)
    {p : ℝ × ℝ × ℝ × ℝ} (hp : IsComplexPolarCone2 p) :
    complexWishart2PolarPDFReal L ρc p =
      p.2.2.1 * (p.1 * p.2.1 - p.2.2.1 ^ 2) ^ (L - 2) /
        (π * (1 - ‖ρc‖ ^ 2) ^ L * Gamma L * Gamma (L - 1)) *
        exp (-(p.1 + p.2.1 - 2 * p.2.2.1 * ‖ρc‖ * cos (p.2.2.2 - Complex.arg ρc)) /
          (1 - ‖ρc‖ ^ 2)) := by
  rw [complexWishart2PolarPDFReal_def]; apply Set.indicator_of_mem; exact ⟨hL, hρ, hp⟩

/-- Vanishing of `complexWishart2PolarPDFReal` outside its active support. -/
theorem complexWishart2PolarPDFReal_of_not_mem {L : ℝ} {ρc : ℂ} {p : ℝ × ℝ × ℝ × ℝ}
    (h : ¬ (1 < L ∧ ‖ρc‖ < 1 ∧ IsComplexPolarCone2 p)) :
    complexWishart2PolarPDFReal L ρc p = 0 := by
  rw [complexWishart2PolarPDFReal_def]; exact Set.indicator_of_notMem h _

@[simp, grind =] lemma complexWishart2PolarPDFReal_zero (L : ℝ) (ρc : ℂ) :
    complexWishart2PolarPDFReal L ρc (0, 0, 0, 0) = 0 :=
  complexWishart2PolarPDFReal_of_not_mem fun h ↦ lt_irrefl (0 : ℝ) h.2.2.1

/-- Strict positivity of `complexWishart2PolarPDFReal` on its active support. -/
theorem complexWishart2PolarPDFReal_pos {L : ℝ} (hL : 1 < L) {ρc : ℂ} (hρ : ‖ρc‖ < 1)
    {p : ℝ × ℝ × ℝ × ℝ} (hp : IsComplexPolarCone2 p) :
    0 < complexWishart2PolarPDFReal L ρc p := by
  rw [complexWishart2PolarPDFReal_of_mem hL hρ hp]
  have hη : 0 < p.2.2.1 := hp.2.2.1
  have hdet : 0 < p.1 * p.2.1 - p.2.2.1 ^ 2 := sub_pos.mpr hp.2.2.2.1
  have h1r : 0 < 1 - ‖ρc‖ ^ 2 := by nlinarith [norm_nonneg ρc]
  have hGL := Gamma_pos_of_pos (by linarith : 0 < L)
  have hGL1 := Gamma_pos_of_pos (by linarith : 0 < L - 1); positivity

/-- Everywhere nonnegativity of `complexWishart2PolarPDFReal`. -/
theorem complexWishart2PolarPDFReal_nonneg (L : ℝ) (ρc : ℂ) (p : ℝ × ℝ × ℝ × ℝ) :
    0 ≤ complexWishart2PolarPDFReal L ρc p := by
  by_cases h : 1 < L ∧ ‖ρc‖ < 1 ∧ IsComplexPolarCone2 p
  · exact (complexWishart2PolarPDFReal_pos h.1 h.2.1 h.2.2).le
  · rw [complexWishart2PolarPDFReal_of_not_mem h]

/-- Measurability of `complexWishart2PolarPDFReal L ρc`. -/
@[fun_prop] theorem measurable_complexWishart2PolarPDFReal (L : ℝ) (ρc : ℂ) :
    Measurable (complexWishart2PolarPDFReal L ρc) := by
  by_cases h : 1 < L ∧ ‖ρc‖ < 1
  · rw [show complexWishart2PolarPDFReal L ρc = Set.indicator complexPolarCone2
        (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.1 * (q.1 * q.2.1 - q.2.2.1 ^ 2) ^ (L - 2) /
          (π * (1 - ‖ρc‖ ^ 2) ^ L * Gamma L * Gamma (L - 1)) *
          exp (-(q.1 + q.2.1 - 2 * q.2.2.1 * ‖ρc‖ * cos (q.2.2.2 - Complex.arg ρc)) /
            (1 - ‖ρc‖ ^ 2))) from by
        ext q; simp [complexWishart2PolarPDFReal_def, h.1, h.2, complexPolarCone2_def]]
    exact Measurable.indicator (by fun_prop) measurableSet_complexPolarCone2
  · rw [show complexWishart2PolarPDFReal L ρc = fun _ ↦ 0 from funext fun _ ↦
        complexWishart2PolarPDFReal_of_not_mem fun hq ↦ h ⟨hq.1, hq.2.1⟩]
    exact measurable_const

/-- $L$-look scaled $2 \times 2$ complex Wishart polar joint Lebesgue density
$L^3 f(L B_1, L B_2, L \eta, \Delta; L, \rho_c)$ of `normalizedPolarCoords2`. -/
noncomputable def scaledComplexWishart2PolarPDFReal (L : ℝ) (ρc : ℂ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  L ^ 3 * complexWishart2PolarPDFReal L ρc (L * p.1, L * p.2.1, L * p.2.2.1, p.2.2.2)

lemma scaledComplexWishart2PolarPDFReal_def (L : ℝ) (ρc : ℂ) (p : ℝ × ℝ × ℝ × ℝ) :
    scaledComplexWishart2PolarPDFReal L ρc p =
      L ^ 3 * complexWishart2PolarPDFReal L ρc (L * p.1, L * p.2.1, L * p.2.2.1, p.2.2.2) := rfl

/-- Explicit closed-form evaluation of `scaledComplexWishart2PolarPDFReal` on its active
support, with prefactor $L^{2L}$ and exponential scaling factor $L$. -/
theorem scaledComplexWishart2PolarPDFReal_of_mem {L : ℝ} (hL : 1 < L) {ρc : ℂ} (hρ : ‖ρc‖ < 1)
    {p : ℝ × ℝ × ℝ × ℝ} (hp : IsComplexPolarCone2 p) :
    scaledComplexWishart2PolarPDFReal L ρc p =
      L ^ (2 * L) * p.2.2.1 * (p.1 * p.2.1 - p.2.2.1 ^ 2) ^ (L - 2) /
        (π * (1 - ‖ρc‖ ^ 2) ^ L * Gamma L * Gamma (L - 1)) *
        exp (-L * (p.1 + p.2.1 - 2 * p.2.2.1 * ‖ρc‖ * cos (p.2.2.2 - Complex.arg ρc)) /
          (1 - ‖ρc‖ ^ 2)) := by
  have hLpos : 0 < L := by linarith
  have hdet : 0 < p.1 * p.2.1 - p.2.2.1 ^ 2 := sub_pos.mpr hp.2.2.2.1
  rw [scaledComplexWishart2PolarPDFReal_def,
    complexWishart2PolarPDFReal_of_mem hL hρ ((isComplexPolarCone2_scale_iff hLpos p).mpr hp)]
  dsimp only
  rw [show L * p.1 * (L * p.2.1) - (L * p.2.2.1) ^ 2 = L ^ 2 * (p.1 * p.2.1 - p.2.2.1 ^ 2) by ring,
    mul_rpow (sq_pos_of_pos hLpos).le hdet.le,
    show -(L * p.1 + L * p.2.1 - 2 * (L * p.2.2.1) * ‖ρc‖ * cos (p.2.2.2 - Complex.arg ρc)) =
      -L * (p.1 + p.2.1 - 2 * p.2.2.1 * ‖ρc‖ * cos (p.2.2.2 - Complex.arg ρc)) by ring]
  have hpowL : L ^ 3 * (L * (L ^ 2) ^ (L - 2)) = L ^ (2 * L) := by
    rw [← mul_assoc, show L ^ 3 * L = L ^ (4 : ℝ) by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]; ring,
      show (L ^ 2) ^ (L - 2) = L ^ (2 * (L - 2)) by
        rw [← rpow_natCast L 2, ← rpow_mul hLpos.le]; push_cast; rfl,
      ← rpow_add hLpos]; congr 1; ring
  calc L ^ 3 * (L * p.2.2.1 * ((L ^ 2) ^ (L - 2) * (p.1 * p.2.1 - p.2.2.1 ^ 2) ^ (L - 2)) /
          (π * (1 - ‖ρc‖ ^ 2) ^ L * Gamma L * Gamma (L - 1)) *
          exp (-L * (p.1 + p.2.1 - 2 * p.2.2.1 * ‖ρc‖ * cos (p.2.2.2 - Complex.arg ρc)) /
            (1 - ‖ρc‖ ^ 2)))
      = (L ^ 3 * (L * (L ^ 2) ^ (L - 2))) * p.2.2.1 * (p.1 * p.2.1 - p.2.2.1 ^ 2) ^ (L - 2) /
          (π * (1 - ‖ρc‖ ^ 2) ^ L * Gamma L * Gamma (L - 1)) *
          exp (-L * (p.1 + p.2.1 - 2 * p.2.2.1 * ‖ρc‖ * cos (p.2.2.2 - Complex.arg ρc)) /
            (1 - ‖ρc‖ ^ 2)) := by ring
    _ = _ := by rw [hpowL]

/-- Vanishing of `scaledComplexWishart2PolarPDFReal` outside its active support. -/
theorem scaledComplexWishart2PolarPDFReal_of_not_mem {L : ℝ} {ρc : ℂ} {p : ℝ × ℝ × ℝ × ℝ}
    (h : ¬ (1 < L ∧ ‖ρc‖ < 1 ∧ IsComplexPolarCone2 p)) :
    scaledComplexWishart2PolarPDFReal L ρc p = 0 := by
  rw [scaledComplexWishart2PolarPDFReal_def, complexWishart2PolarPDFReal_of_not_mem
    fun ⟨hL, hρ, hpL⟩ ↦ h ⟨hL, hρ, (isComplexPolarCone2_scale_iff (by linarith) p).mp hpL⟩,
    mul_zero]

@[simp, grind =] lemma scaledComplexWishart2PolarPDFReal_zero (L : ℝ) (ρc : ℂ) :
    scaledComplexWishart2PolarPDFReal L ρc (0, 0, 0, 0) = 0 :=
  scaledComplexWishart2PolarPDFReal_of_not_mem fun h ↦ lt_irrefl (0 : ℝ) h.2.2.1

/-- Agreement of `scaledComplexWishart2PolarPDFReal` and `complexWishart2PolarPDFReal` at
$L = 1$. -/
@[simp] theorem scaledComplexWishart2PolarPDFReal_one (ρc : ℂ) (p : ℝ × ℝ × ℝ × ℝ) :
    scaledComplexWishart2PolarPDFReal 1 ρc p = complexWishart2PolarPDFReal 1 ρc p := by
  simp [scaledComplexWishart2PolarPDFReal_def]

/-- Strict positivity of `scaledComplexWishart2PolarPDFReal` on its active support. -/
theorem scaledComplexWishart2PolarPDFReal_pos {L : ℝ} (hL : 1 < L) {ρc : ℂ} (hρ : ‖ρc‖ < 1)
    {p : ℝ × ℝ × ℝ × ℝ} (hp : IsComplexPolarCone2 p) :
    0 < scaledComplexWishart2PolarPDFReal L ρc p := by
  have hLpos : 0 < L := by linarith
  rw [scaledComplexWishart2PolarPDFReal_def]
  exact mul_pos (pow_pos hLpos 3)
    (complexWishart2PolarPDFReal_pos hL hρ ((isComplexPolarCone2_scale_iff hLpos p).mpr hp))

/-- Everywhere nonnegativity of `scaledComplexWishart2PolarPDFReal`. -/
theorem scaledComplexWishart2PolarPDFReal_nonneg (L : ℝ) (ρc : ℂ) (p : ℝ × ℝ × ℝ × ℝ) :
    0 ≤ scaledComplexWishart2PolarPDFReal L ρc p := by
  by_cases h : 1 < L ∧ ‖ρc‖ < 1 ∧ IsComplexPolarCone2 p
  · exact (scaledComplexWishart2PolarPDFReal_pos h.1 h.2.1 h.2.2).le
  · rw [scaledComplexWishart2PolarPDFReal_of_not_mem h]

/-- Measurability of `scaledComplexWishart2PolarPDFReal L ρc`. -/
@[fun_prop] theorem measurable_scaledComplexWishart2PolarPDFReal (L : ℝ) (ρc : ℂ) :
    Measurable (scaledComplexWishart2PolarPDFReal L ρc) :=
  measurable_const.mul ((measurable_complexWishart2PolarPDFReal L ρc).comp (by fun_prop))

/-! ### Section 4: Measure Pushforwards, Normalization, and First Moments -/

private lemma lintegral_real_scale {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x : ℝ, g x) = ENNReal.ofReal b * ∫⁻ y : ℝ, g (b * y) := by
  have hmap := lintegral_map hg (measurable_const_mul b) (μ := volume)
  rw [Real.map_volume_mul_left hb.ne', lintegral_smul_measure, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hb)] at hmap
  rw [← hmap, ← mul_assoc, ← ENNReal.ofReal_mul hb.le, mul_inv_cancel₀ hb.ne',
    ENNReal.ofReal_one, one_mul]

private lemma lintegral_polar_fin4 {K : (ℝ × ℝ) × ℂ → ℝ≥0∞} (hK : Measurable K) :
    (∫⁻ x : (ℝ × ℝ) × ℂ, K x) =
      ∫⁻ p : ℝ × ℝ × ℝ × ℝ,
        if 0 < p.2.2.1 ∧ p.2.2.2 ∈ Ioo (-π) π then
          ENNReal.ofReal p.2.2.1 * K ((p.1, p.2.1), Complex.polarCoord.symm (p.2.2.1, p.2.2.2))
        else 0 := by
  let G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ :=
    (univ ×ˢ polarCoord.target).indicator fun uq ↦
      ENNReal.ofReal uq.2.1 * K (uq.1, Complex.polarCoord.symm uq.2)
  have hpol_cont : Continuous (fun q : ℝ × ℝ ↦ Complex.polarCoord.symm q) :=
    Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm
  have hG_meas : Measurable G :=
    ((ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_snd)).mul
      (hK.comp (measurable_fst.prodMk (hpol_cont.measurable.comp measurable_snd)))).indicator
      (MeasurableSet.univ.prod polarCoord.open_target.measurableSet)
  rw [Measure.volume_eq_prod, lintegral_prod _ hK.aemeasurable]
  have hslice : ∀ ab : ℝ × ℝ, (∫⁻ z : ℂ, K (ab, z)) = ∫⁻ q : ℝ × ℝ, G (ab, q) := fun ab ↦ by
    rw [← Complex.lintegral_comp_polarCoord_symm (fun z ↦ K (ab, z)),
      ← lintegral_indicator polarCoord.open_target.measurableSet]
    refine lintegral_congr fun q ↦ ?_
    by_cases hq : q ∈ polarCoord.target
    · dsimp only [G]
      rw [indicator_of_mem hq, indicator_of_mem (Set.mk_mem_prod (Set.mem_univ _) hq), smul_eq_mul]
    · have hnot : (ab, q) ∉ univ ×ˢ polarCoord.target := fun h ↦ hq h.2
      dsimp only [G]; rw [indicator_of_notMem hq, indicator_of_notMem hnot]
  simp_rw [hslice, ← lintegral_prod G hG_meas.aemeasurable, ← Measure.volume_eq_prod]
  let e : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ ℝ × ℝ × ℝ × ℝ := MeasurableEquiv.prodAssoc
  let H : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if 0 < p.2.2.1 ∧ p.2.2.2 ∈ Ioo (-π) π then
      ENNReal.ofReal p.2.2.1 * K ((p.1, p.2.1), Complex.polarCoord.symm (p.2.2.1, p.2.2.2))
    else 0
  rw [← (volume_preserving_prodAssoc : MeasurePreserving e volume volume).lintegral_comp_emb
    e.measurableEmbedding H]
  refine lintegral_congr fun ⟨⟨a, b⟩, ⟨r, θ⟩⟩ ↦ ?_
  change G ((a, b), (r, θ)) = H (a, b, r, θ)
  by_cases hq : (r, θ) ∈ polarCoord.target
  · have hcond : 0 < r ∧ θ ∈ Ioo (-π) π := hq
    dsimp only [H, G]; rw [indicator_of_mem (Set.mk_mem_prod (Set.mem_univ _) hq)]
    simp only [hcond, and_self, ↓reduceIte]
  · have hcond : ¬ (0 < r ∧ θ ∈ Ioo (-π) π) := hq
    have hnot : ((a, b), (r, θ)) ∉ univ ×ˢ polarCoord.target := fun h ↦ hq h.2
    dsimp only [H, G]; rw [indicator_of_notMem hnot]; simp only [hcond, ↓reduceIte]

private lemma lintegral_scale_three_fin4 {s₁ s₂ c : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hc : 0 < c) {M : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞} (hM : Measurable M) :
    (∫⁻ p : ℝ × ℝ × ℝ × ℝ, M p) =
      ENNReal.ofReal (s₁ * s₂ * c) *
        ∫⁻ q : ℝ × ℝ × ℝ × ℝ, M (s₁ * q.1, s₂ * q.2.1, c * q.2.2.1, q.2.2.2) := by
  let M' : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞ := fun q ↦ M (s₁ * q.1, s₂ * q.2.1, c * q.2.2.1, q.2.2.2)
  have hM'_meas : Measurable M' := hM.comp (by fun_prop)
  have hprod4 : (volume : Measure (ℝ × ℝ × ℝ × ℝ)) =
      volume.prod (volume.prod (volume.prod volume)) := rfl
  rw [hprod4, lintegral_prod _ hM.aemeasurable, lintegral_prod _ hM'_meas.aemeasurable,
    lintegral_real_scale hs₁ hM.lintegral_prod_right']
  have hB₂_step : ∀ B₁ : ℝ,
      (∫⁻ y : ℝ × ℝ × ℝ, M (s₁ * B₁, y) ∂volume.prod (volume.prod volume)) =
        ENNReal.ofReal (s₂ * c) *
          ∫⁻ y : ℝ × ℝ × ℝ, M' (B₁, y) ∂volume.prod (volume.prod volume) := fun B₁ ↦ by
    have hm1 : Measurable (fun y : ℝ × ℝ × ℝ ↦ M (s₁ * B₁, y)) :=
      hM.comp (measurable_const.prodMk measurable_id)
    have hm2 : Measurable (fun y : ℝ × ℝ × ℝ ↦ M' (B₁, y)) :=
      hM'_meas.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm2.aemeasurable,
      lintegral_real_scale hs₂ hm1.lintegral_prod_right']
    have hη_step : ∀ B₂ : ℝ,
        (∫⁻ z : ℝ × ℝ, M (s₁ * B₁, s₂ * B₂, z) ∂volume.prod volume) =
          ENNReal.ofReal c * ∫⁻ z : ℝ × ℝ, M' (B₁, B₂, z) ∂volume.prod volume := fun B₂ ↦ by
      have hn1 : Measurable (fun z : ℝ × ℝ ↦ M (s₁ * B₁, s₂ * B₂, z)) :=
        hM.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have hn2 : Measurable (fun z : ℝ × ℝ ↦ M' (B₁, B₂, z)) :=
        hM'_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      rw [lintegral_prod _ hn1.aemeasurable, lintegral_prod _ hn2.aemeasurable,
        lintegral_real_scale hc hn1.lintegral_prod_right']
    simp_rw [hη_step]
    rw [lintegral_const_mul _ hm2.lintegral_prod_right', ← mul_assoc, ← ENNReal.ofReal_mul hs₂.le]
  simp_rw [hB₂_step]
  rw [lintegral_const_mul _ hM'_meas.lintegral_prod_right', ← mul_assoc,
    ← ENNReal.ofReal_mul hs₁.le, mul_assoc s₁ s₂ c]

private lemma map_normalizedPolarCoords2_withDensity {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    {f : (ℝ × ℝ) × ℂ → ℝ≥0∞} (hf : Measurable f) :
    Measure.map (normalizedPolarCoords2 s₁ s₂) (volume.withDensity f) =
      volume.withDensity (fun p : ℝ × ℝ × ℝ × ℝ ↦
        if 0 < p.2.2.1 ∧ p.2.2.2 ∈ Ioo (-π) π then
          ENNReal.ofReal ((s₁ * s₂) ^ 2 * p.2.2.1) *
            f ((s₁ * p.1, s₂ * p.2.1),
              √(s₁ * s₂) • Complex.polarCoord.symm (p.2.2.1, p.2.2.2))
        else 0) := by
  have hmeas_coord := measurable_normalizedPolarCoords2 s₁ s₂
  set c : ℝ := √(s₁ * s₂); have hc : 0 < c := sqrt_pos.mpr (mul_pos hs₁ hs₂)
  let g : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if 0 < p.2.2.1 ∧ p.2.2.2 ∈ Ioo (-π) π then
      ENNReal.ofReal ((s₁ * s₂) ^ 2 * p.2.2.1) *
        f ((s₁ * p.1, s₂ * p.2.1), c • Complex.polarCoord.symm (p.2.2.1, p.2.2.2))
    else 0
  ext t ht
  rw [Measure.map_apply hmeas_coord ht, withDensity_apply _ (hmeas_coord ht),
    withDensity_apply _ ht, ← lintegral_indicator (hmeas_coord ht), ← lintegral_indicator ht]
  let K : (ℝ × ℝ) × ℂ → ℝ≥0∞ := (normalizedPolarCoords2 s₁ s₂ ⁻¹' t).indicator f
  have hK_meas : Measurable K := hf.indicator (hmeas_coord ht)
  change (∫⁻ x : (ℝ × ℝ) × ℂ, K x) = ∫⁻ q : ℝ × ℝ × ℝ × ℝ, t.indicator g q
  rw [lintegral_polar_fin4 hK_meas]
  let M : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if 0 < p.2.2.1 ∧ p.2.2.2 ∈ Ioo (-π) π then
      ENNReal.ofReal p.2.2.1 * K ((p.1, p.2.1), Complex.polarCoord.symm (p.2.2.1, p.2.2.2))
    else 0
  have hpol_cont : Continuous (fun q : ℝ × ℝ ↦ Complex.polarCoord.symm q) :=
    Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm
  have hM_meas : Measurable M := by
    rw [show M = {p : ℝ × ℝ × ℝ × ℝ | 0 < p.2.2.1 ∧ p.2.2.2 ∈ Ioo (-π) π}.indicator
        (fun p ↦ ENNReal.ofReal p.2.2.1 *
          K ((p.1, p.2.1), Complex.polarCoord.symm (p.2.2.1, p.2.2.2))) from funext fun p ↦ by
      by_cases hp : 0 < p.2.2.1 ∧ p.2.2.2 ∈ Ioo (-π) π
      · dsimp only [M]; rw [indicator_of_mem hp]; simp only [hp, and_self, ↓reduceIte]
      · dsimp only [M]; rw [indicator_of_notMem hp]; simp only [hp, ↓reduceIte]]
    exact ((ENNReal.measurable_ofReal.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).mul <|
        hK_meas.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (hpol_cont.measurable.comp (measurable_snd.comp measurable_snd)))).indicator
      (polarCoord.open_target.measurableSet.preimage (measurable_snd.comp measurable_snd))
  have hM_scale_meas :
      Measurable (fun q : ℝ × ℝ × ℝ × ℝ ↦ M (s₁ * q.1, s₂ * q.2.1, c * q.2.2.1, q.2.2.2)) :=
    hM_meas.comp (by fun_prop)
  change (∫⁻ p : ℝ × ℝ × ℝ × ℝ, M p) = _
  rw [lintegral_scale_three_fin4 hs₁ hs₂ hc hM_meas, ← lintegral_const_mul _ hM_scale_meas]
  refine lintegral_congr fun q ↦ ?_
  dsimp only [M, K, g]
  have hpos_iff : 0 < c * q.2.2.1 ↔ 0 < q.2.2.1 := mul_pos_iff_of_pos_left hc
  by_cases hpol : 0 < q.2.2.1 ∧ q.2.2.2 ∈ Ioo (-π) π
  · have hpol_c : 0 < c * q.2.2.1 ∧ q.2.2.2 ∈ Ioo (-π) π := ⟨hpos_iff.mpr hpol.1, hpol.2⟩
    simp only [hpol_c, and_self, ↓reduceIte]
    rw [show Complex.polarCoord.symm (c * q.2.2.1, q.2.2.2) =
        c • Complex.polarCoord.symm (q.2.2.1, q.2.2.2) by
      rw [Complex.polarCoord_symm_apply, Complex.polarCoord_symm_apply, Complex.real_smul,
        Complex.ofReal_mul, mul_assoc]]
    have hcoord_eq : normalizedPolarCoords2 s₁ s₂
        ((s₁ * q.1, s₂ * q.2.1), c • Complex.polarCoord.symm (q.2.2.1, q.2.2.2)) = q := by
      rcases q with ⟨B₁, B₂, η, Δ⟩; rw [normalizedPolarCoords2_def]; dsimp only
      have h3 : ‖c • Complex.polarCoord.symm (η, Δ)‖ / c = η := by
        rw [norm_smul, Real.norm_of_nonneg hc.le, Complex.norm_polarCoord_symm,
          abs_of_pos hpol.1, mul_div_cancel_left₀ _ hc.ne']
      have h4 : Complex.arg (c • Complex.polarCoord.symm (η, Δ)) = Δ := by
        rw [Complex.real_smul, Complex.arg_real_mul _ hc]
        have hrinv := Complex.polarCoord.right_inv (x := (η, Δ)) hpol
        rw [Complex.polarCoord_apply] at hrinv; exact congr_arg Prod.snd hrinv
      rw [mul_div_cancel_left₀ B₁ hs₁.ne', mul_div_cancel_left₀ B₂ hs₂.ne', h3, h4]
    by_cases hmem_t : q ∈ t
    · have hpre : ((s₁ * q.1, s₂ * q.2.1), c • Complex.polarCoord.symm (q.2.2.1, q.2.2.2)) ∈
          normalizedPolarCoords2 s₁ s₂ ⁻¹' t := by rw [Set.mem_preimage, hcoord_eq]; exact hmem_t
      rw [indicator_of_mem hpre, indicator_of_mem hmem_t, ← mul_assoc,
        ← ENNReal.ofReal_mul (mul_pos (mul_pos hs₁ hs₂) hc).le]
      simp only [hpol, and_self, ↓reduceIte]; congr 2
      linear_combination (s₁ * s₂ * q.2.2.1) * mul_self_sqrt (mul_pos hs₁ hs₂).le
    · have hpre : ((s₁ * q.1, s₂ * q.2.1), c • Complex.polarCoord.symm (q.2.2.1, q.2.2.2)) ∉
          normalizedPolarCoords2 s₁ s₂ ⁻¹' t := by rw [Set.mem_preimage, hcoord_eq]; exact hmem_t
      rw [indicator_of_notMem hpre, indicator_of_notMem hmem_t, mul_zero, mul_zero]
  · have hpol_c : ¬ (0 < c * q.2.2.1 ∧ q.2.2.2 ∈ Ioo (-π) π) :=
      fun h ↦ hpol ⟨hpos_iff.mp h.1, h.2⟩
    simp only [hpol_c, ↓reduceIte, mul_zero]
    by_cases hmem_t : q ∈ t
    · rw [indicator_of_mem hmem_t]; simp only [hpol, ↓reduceIte]
    · rw [indicator_of_notMem hmem_t]

private lemma re_trace_inv_corrCovMatrix2_polar {σ₁₁ σ₂₂ : ℝ} (h₁ : 0 < σ₁₁)
    (h₂ : 0 < σ₂₂) {ρc : ℂ} (hρ : ‖ρc‖ < 1) (p : ℝ × ℝ × ℝ × ℝ) :
    ((corrCovMatrix2 σ₁₁ σ₂₂ ρc)⁻¹ *
      hermitianFin2 ((σ₁₁ * p.1, σ₂₂ * p.2.1),
        √(σ₁₁ * σ₂₂) • Complex.polarCoord.symm (p.2.2.1, p.2.2.2))).trace.re =
      (p.1 + p.2.1 - 2 * p.2.2.1 * ‖ρc‖ * cos (p.2.2.2 - Complex.arg ρc)) /
        (1 - ‖ρc‖ ^ 2) := by
  set c : ℝ := √(σ₁₁ * σ₂₂); have hc : 0 < c := sqrt_pos.mpr (mul_pos h₁ h₂)
  rw [corrCovMatrix2_def, re_trace_inv_mul_hermitianFin2]; dsimp only
  have hnw : ‖((c : ℂ) * ρc)‖ ^ 2 = σ₁₁ * σ₂₂ * ‖ρc‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_pow, sq_sqrt (mul_pos h₁ h₂).le]
  have hre_prod : (star ((c : ℂ) * ρc) *
      (c • Complex.polarCoord.symm (p.2.2.1, p.2.2.2))).re =
      σ₁₁ * σ₂₂ * (p.2.2.1 * ‖ρc‖ * cos (p.2.2.2 - Complex.arg ρc)) := by
    conv_lhs => rw [(Complex.norm_mul_exp_arg_mul_I ρc).symm]
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.real_smul]
    simp only [star_mul', RCLike.star_def, Complex.conj_ofReal, map_add, map_mul,
      Complex.conj_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, mul_zero, add_zero, sub_zero, mul_one,
      zero_mul, neg_zero, zero_add]
    rw [cos_sub]
    linear_combination p.2.2.1 * ‖ρc‖ *
      (cos p.2.2.2 * cos (Complex.arg ρc) + sin p.2.2.2 * sin (Complex.arg ρc)) *
      mul_self_sqrt (mul_pos h₁ h₂).le
  rw [hnw, hre_prod]
  have h1r : 1 - ‖ρc‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg ρc]
  field_simp [h₁.ne', h₂.ne', h1r]

private lemma scaledComplexWishart2PDFReal_of_not_isComplexPosDef2 (L : ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℂ) {x : (ℝ × ℝ) × ℂ} (hx : ¬ IsComplexPosDef2 x) :
    scaledComplexWishart2PDFReal L S x = 0 := by
  rw [scaledComplexWishart2PDFReal_def, scaledComplexWishartPDFReal_def]
  apply Set.indicator_of_notMem; intro h; exact hx ((posDef_hermitianFin2_iff x).mp h.2.2)

private lemma mul_scaledComplexWishart2PDFReal_polar_eq {L σ₁₁ σ₂₂ : ℝ} (hL : 1 < L)
    (h₁ : 0 < σ₁₁) (h₂ : 0 < σ₂₂) {ρc : ℂ} (hρ : ‖ρc‖ < 1) (p : ℝ × ℝ × ℝ × ℝ) :
    (if 0 < p.2.2.1 ∧ p.2.2.2 ∈ Ioo (-π) π then
      (σ₁₁ * σ₂₂) ^ 2 * p.2.2.1 *
        scaledComplexWishart2PDFReal L (corrCovMatrix2 σ₁₁ σ₂₂ ρc)
          ((σ₁₁ * p.1, σ₂₂ * p.2.1),
            √(σ₁₁ * σ₂₂) • Complex.polarCoord.symm (p.2.2.1, p.2.2.2))
    else 0) = scaledComplexWishart2PolarPDFReal L ρc p := by
  have hLpos : 0 < L := by linarith
  have hS : (corrCovMatrix2 σ₁₁ σ₂₂ ρc).PosDef :=
    (posDef_corrCovMatrix2_iff σ₁₁ σ₂₂ ρc).mpr ⟨h₁, h₂, hρ⟩
  set c : ℝ := √(σ₁₁ * σ₂₂); have hc : 0 < c := sqrt_pos.mpr (mul_pos h₁ h₂)
  set x : (ℝ × ℝ) × ℂ :=
    ((σ₁₁ * p.1, σ₂₂ * p.2.1), c • Complex.polarCoord.symm (p.2.2.1, p.2.2.2))
  by_cases hpol : 0 < p.2.2.1 ∧ p.2.2.2 ∈ Ioo (-π) π
  · simp only [hpol, and_self, ↓reduceIte]
    have hdet_x : x.1.1 * x.1.2 - ‖x.2‖ ^ 2 = σ₁₁ * σ₂₂ * (p.1 * p.2.1 - p.2.2.1 ^ 2) := by
      dsimp only [x]
      rw [norm_smul, Real.norm_of_nonneg hc.le, Complex.norm_polarCoord_symm,
        abs_of_pos hpol.1, mul_pow, sq_sqrt (mul_pos h₁ h₂).le]; ring
    by_cases hcone : 0 < p.1 ∧ 0 < p.2.1 ∧ p.2.2.1 ^ 2 < p.1 * p.2.1
    · have hp_mem : IsComplexPolarCone2 p := ⟨hcone.1, hcone.2.1, hpol.1, hcone.2.2, hpol.2⟩
      have hdet_pos : 0 < p.1 * p.2.1 - p.2.2.1 ^ 2 := sub_pos.mpr hcone.2.2
      have hx_mem : IsComplexPosDef2 x := by
        rw [isComplexPosDef2_def]
        exact ⟨mul_pos h₁ hcone.1, mul_pos h₂ hcone.2.1,
          by linarith [mul_pos (mul_pos h₁ h₂) hdet_pos, hdet_x]⟩
      rw [scaledComplexWishart2PolarPDFReal_of_mem hL hρ hp_mem,
        scaledComplexWishart2PDFReal_of_posDef hL hS hx_mem,
        re_det_hermitianFin2, hdet_x, re_det_corrCovMatrix2 h₁.le h₂.le,
        complexMultivariateGamma_two L, re_trace_inv_corrCovMatrix2_polar h₁ h₂ hρ p]
      have h1r_pos : 0 < 1 - ‖ρc‖ ^ 2 := by nlinarith [norm_nonneg ρc]
      have hGL := Gamma_pos_of_pos hLpos; have hGL1 := Gamma_pos_of_pos (by linarith : 0 < L - 1)
      have hs_pos : 0 < σ₁₁ * σ₂₂ := mul_pos h₁ h₂
      have hsL_ne : (σ₁₁ * σ₂₂) ^ L ≠ 0 := (rpow_pos_of_pos hs_pos L).ne'
      rw [mul_rpow hs_pos.le hdet_pos.le, mul_rpow hs_pos.le h1r_pos.le, ← mul_div_assoc]
      have hs_pow : (σ₁₁ * σ₂₂) ^ 2 * (σ₁₁ * σ₂₂) ^ (L - 2) = (σ₁₁ * σ₂₂) ^ L := by
        rw [← rpow_natCast (σ₁₁ * σ₂₂) 2, ← rpow_add hs_pos]; congr 1; norm_num
      calc (σ₁₁ * σ₂₂) ^ 2 * p.2.2.1 *
            (L ^ (2 * L) * ((σ₁₁ * σ₂₂) ^ (L - 2) * (p.1 * p.2.1 - p.2.2.1 ^ 2) ^ (L - 2)) /
              ((σ₁₁ * σ₂₂) ^ L * (1 - ‖ρc‖ ^ 2) ^ L * (π * Gamma L * Gamma (L - 1))) *
              exp (-L * (p.1 + p.2.1 -
                2 * p.2.2.1 * ‖ρc‖ * cos (p.2.2.2 - Complex.arg ρc)) / (1 - ‖ρc‖ ^ 2)))
          = ((σ₁₁ * σ₂₂) ^ 2 * (σ₁₁ * σ₂₂) ^ (L - 2) / (σ₁₁ * σ₂₂) ^ L) *
              (L ^ (2 * L) * p.2.2.1 * (p.1 * p.2.1 - p.2.2.1 ^ 2) ^ (L - 2) /
                (π * (1 - ‖ρc‖ ^ 2) ^ L * Gamma L * Gamma (L - 1)) *
                exp (-L * (p.1 + p.2.1 -
                  2 * p.2.2.1 * ‖ρc‖ * cos (p.2.2.2 - Complex.arg ρc)) / (1 - ‖ρc‖ ^ 2))) := by
            field_simp [hsL_ne, pi_pos.ne', (rpow_pos_of_pos h1r_pos L).ne', hGL.ne', hGL1.ne']
        _ = _ := by rw [hs_pow, div_self hsL_ne, one_mul]
    · have hx_not : ¬ IsComplexPosDef2 x := by
        rw [isComplexPosDef2_def]; rintro ⟨ha, hb, hd⟩
        refine hcone ⟨(mul_pos_iff_of_pos_left h₁).mp ha, (mul_pos_iff_of_pos_left h₂).mp hb, ?_⟩
        linarith [(mul_pos_iff_of_pos_left (mul_pos h₁ h₂)).mp
          (by linarith [hdet_x] : 0 < σ₁₁ * σ₂₂ * (p.1 * p.2.1 - p.2.2.1 ^ 2))]
      rw [scaledComplexWishart2PDFReal_of_not_isComplexPosDef2 _ _ hx_not, mul_zero,
        scaledComplexWishart2PolarPDFReal_of_not_mem fun h ↦
          hcone ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩]
  · simp only [hpol, ↓reduceIte]
    rw [scaledComplexWishart2PolarPDFReal_of_not_mem fun h ↦ hpol ⟨h.2.2.2.2.1, h.2.2.2.2.2.2⟩]

/-- Pushforward law of `normalizedPolarCoords2 σ₁₁ σ₂₂` under `scaledComplexWishart2Measure`
with correlation-parametrized covariance `corrCovMatrix2 σ₁₁ σ₂₂ ρc`. -/
theorem map_normalizedPolarCoords2_scaledComplexWishart2Measure {L σ₁₁ σ₂₂ : ℝ} (hL : 1 < L)
    (h₁ : 0 < σ₁₁) (h₂ : 0 < σ₂₂) {ρc : ℂ} (hρ : ‖ρc‖ < 1) :
    Measure.map (normalizedPolarCoords2 σ₁₁ σ₂₂)
        (scaledComplexWishart2Measure L (corrCovMatrix2 σ₁₁ σ₂₂ ρc)) =
      volume.withDensity (fun p ↦ ENNReal.ofReal (scaledComplexWishart2PolarPDFReal L ρc p)) := by
  rw [scaledComplexWishart2Measure_def, map_normalizedPolarCoords2_withDensity h₁ h₂
    (measurable_scaledComplexWishart2PDFReal L (corrCovMatrix2 σ₁₁ σ₂₂ ρc)).ennreal_ofReal]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [← mul_scaledComplexWishart2PDFReal_polar_eq hL h₁ h₂ hρ p]
  by_cases hpol : 0 < p.2.2.1 ∧ p.2.2.2 ∈ Ioo (-π) π
  · simp only [hpol, and_self, ↓reduceIte]
    rw [ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hpol.1.le)]
  · simp only [hpol, ↓reduceIte, ENNReal.ofReal_zero]

/-- Pushforward law of `lookScaledPolarCoords2 L σ₁₁ σ₂₂` under `scaledComplexWishart2Measure`
with correlation-parametrized covariance `corrCovMatrix2 σ₁₁ σ₂₂ ρc`. -/
theorem map_lookScaledPolarCoords2_scaledComplexWishart2Measure {L σ₁₁ σ₂₂ : ℝ} (hL : 1 < L)
    (h₁ : 0 < σ₁₁) (h₂ : 0 < σ₂₂) {ρc : ℂ} (hρ : ‖ρc‖ < 1) :
    Measure.map (lookScaledPolarCoords2 L σ₁₁ σ₂₂)
        (scaledComplexWishart2Measure L (corrCovMatrix2 σ₁₁ σ₂₂ ρc)) =
      volume.withDensity (fun p ↦ ENNReal.ofReal (complexWishart2PolarPDFReal L ρc p)) := by
  have hLpos : 0 < L := by linarith
  have hsq : √(σ₁₁ / L * (σ₂₂ / L)) = √(σ₁₁ * σ₂₂) / L := by
    rw [show σ₁₁ / L * (σ₂₂ / L) = (σ₁₁ * σ₂₂) / L ^ 2 by ring,
      sqrt_div (mul_nonneg h₁.le h₂.le), sqrt_sq hLpos.le]
  set S := corrCovMatrix2 σ₁₁ σ₂₂ ρc
  rw [lookScaledPolarCoords2_eq_normalizedPolarCoords2_div hLpos h₁.le h₂.le,
    scaledComplexWishart2Measure_def, map_normalizedPolarCoords2_withDensity (div_pos h₁ hLpos)
      (div_pos h₂ hLpos) (measurable_scaledComplexWishart2PDFReal L S).ennreal_ofReal]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  let q : ℝ × ℝ × ℝ × ℝ := (p.1 / L, p.2.1 / L, p.2.2.1 / L, p.2.2.2)
  have harg_x : ((σ₁₁ / L * p.1, σ₂₂ / L * p.2.1),
      √(σ₁₁ / L * (σ₂₂ / L)) • Complex.polarCoord.symm (p.2.2.1, p.2.2.2)) =
      ((σ₁₁ * q.1, σ₂₂ * q.2.1), √(σ₁₁ * σ₂₂) • Complex.polarCoord.symm (q.2.2.1, q.2.2.2)) := by
    refine Prod.ext (Prod.ext (by dsimp only [q]; ring) (by dsimp only [q]; ring)) ?_
    rw [hsq, Complex.polarCoord_symm_apply, Complex.polarCoord_symm_apply,
      Complex.real_smul, Complex.real_smul]; dsimp only [q]; push_cast; ring
  have hpt := mul_scaledComplexWishart2PDFReal_polar_eq hL h₁ h₂ hρ q
  by_cases hpol : 0 < p.2.2.1 ∧ p.2.2.2 ∈ Ioo (-π) π
  · have hpol_q : 0 < q.2.2.1 ∧ q.2.2.2 ∈ Ioo (-π) π := ⟨div_pos hpol.1 hLpos, hpol.2⟩
    simp only [hpol_q, and_self, ↓reduceIte] at hpt
    simp only [hpol, and_self, ↓reduceIte]
    rw [harg_x, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hpol.1.le)]; congr 1
    have hscale : (σ₁₁ / L * (σ₂₂ / L)) ^ 2 * p.2.2.1 =
        (L⁻¹) ^ 3 * ((σ₁₁ * σ₂₂) ^ 2 * q.2.2.1) := by dsimp only [q]; field_simp [hLpos.ne']
    rw [hscale, mul_assoc, hpt, scaledComplexWishart2PolarPDFReal_def]; dsimp only [q]
    rw [mul_div_cancel₀ _ hLpos.ne', mul_div_cancel₀ _ hLpos.ne', mul_div_cancel₀ _ hLpos.ne',
      ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hLpos.ne', one_pow, one_mul]
  · simp only [hpol, ↓reduceIte]
    rw [complexWishart2PolarPDFReal_of_not_mem fun h ↦ hpol ⟨h.2.2.2.2.1, h.2.2.2.2.2.2⟩,
      ENNReal.ofReal_zero]

private lemma integrable_of_lintegral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hm : Measurable f) (hf : ∀ x, 0 ≤ f x) {c : ℝ}
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal c) : Integrable f μ :=
  ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf), h]
    exact ENNReal.ofReal_lt_top⟩

private lemma integral_of_lintegral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hm : Measurable f) (hf : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal c) : ∫ x, f x ∂μ = c := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_lintegral_ofReal hm hf h)
    (Filter.Eventually.of_forall hf)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf) hc).mp h

private lemma lintegral_eq_one_of_map_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} (hprob : IsProbabilityMeasure μ) {ν : Measure β} {φ : α → β}
    (hφ : Measurable φ) {g : β → ℝ}
    (hmap : Measure.map φ μ = ν.withDensity (fun p ↦ ENNReal.ofReal (g p))) :
    ∫⁻ p, ENNReal.ofReal (g p) ∂ν = 1 := by
  have h := congr_arg (fun m : Measure β ↦ m Set.univ) hmap
  rw [Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ, hprob.measure_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  exact h.symm

/-- Exact `lintegral` normalization of `scaledComplexWishart2PolarPDFReal`. -/
theorem lintegral_scaledComplexWishart2PolarPDFReal_eq_one {L : ℝ} (hL : 1 < L)
    {ρc : ℂ} (hρ : ‖ρc‖ < 1) :
    ∫⁻ p : ℝ × ℝ × ℝ × ℝ, ENNReal.ofReal (scaledComplexWishart2PolarPDFReal L ρc p) = 1 :=
  lintegral_eq_one_of_map_prob
    (isProbabilityMeasure_scaledComplexWishart2Measure hL
      ((posDef_corrCovMatrix2_iff 1 1 ρc).mpr ⟨zero_lt_one, zero_lt_one, hρ⟩))
    (measurable_normalizedPolarCoords2 1 1)
    (map_normalizedPolarCoords2_scaledComplexWishart2Measure hL zero_lt_one zero_lt_one hρ)

/-- Bochner integrability of `scaledComplexWishart2PolarPDFReal L ρc`. -/
theorem integrable_scaledComplexWishart2PolarPDFReal {L : ℝ} (hL : 1 < L)
    {ρc : ℂ} (hρ : ‖ρc‖ < 1) :
    Integrable (scaledComplexWishart2PolarPDFReal L ρc) :=
  integrable_of_lintegral_ofReal (measurable_scaledComplexWishart2PolarPDFReal L ρc)
    (scaledComplexWishart2PolarPDFReal_nonneg L ρc)
    (by rw [lintegral_scaledComplexWishart2PolarPDFReal_eq_one hL hρ, ENNReal.ofReal_one])

/-- Exact Bochner normalization $\int f_{\mathrm{scaled}}(p)\,dp = 1$ for $L > 1$ and
$\lVert \rho_c \rVert < 1$. -/
theorem integral_scaledComplexWishart2PolarPDFReal_eq_one {L : ℝ} (hL : 1 < L)
    {ρc : ℂ} (hρ : ‖ρc‖ < 1) :
    ∫ p : ℝ × ℝ × ℝ × ℝ, scaledComplexWishart2PolarPDFReal L ρc p = 1 :=
  integral_of_lintegral_ofReal (measurable_scaledComplexWishart2PolarPDFReal L ρc)
    (scaledComplexWishart2PolarPDFReal_nonneg L ρc) zero_le_one
    (by rw [lintegral_scaledComplexWishart2PolarPDFReal_eq_one hL hρ, ENNReal.ofReal_one])

/-- Exact `lintegral` normalization of `complexWishart2PolarPDFReal`. -/
theorem lintegral_complexWishart2PolarPDFReal_eq_one {L : ℝ} (hL : 1 < L)
    {ρc : ℂ} (hρ : ‖ρc‖ < 1) :
    ∫⁻ p : ℝ × ℝ × ℝ × ℝ, ENNReal.ofReal (complexWishart2PolarPDFReal L ρc p) = 1 :=
  lintegral_eq_one_of_map_prob
    (isProbabilityMeasure_scaledComplexWishart2Measure hL
      ((posDef_corrCovMatrix2_iff 1 1 ρc).mpr ⟨zero_lt_one, zero_lt_one, hρ⟩))
    (measurable_lookScaledPolarCoords2 L 1 1)
    (map_lookScaledPolarCoords2_scaledComplexWishart2Measure hL zero_lt_one zero_lt_one hρ)

/-- Bochner integrability of `complexWishart2PolarPDFReal L ρc`. -/
theorem integrable_complexWishart2PolarPDFReal {L : ℝ} (hL : 1 < L)
    {ρc : ℂ} (hρ : ‖ρc‖ < 1) :
    Integrable (complexWishart2PolarPDFReal L ρc) :=
  integrable_of_lintegral_ofReal (measurable_complexWishart2PolarPDFReal L ρc)
    (complexWishart2PolarPDFReal_nonneg L ρc)
    (by rw [lintegral_complexWishart2PolarPDFReal_eq_one hL hρ, ENNReal.ofReal_one])

/-- Exact Bochner normalization $\int f(p)\,dp = 1$ for $L > 1$ and $\lVert \rho_c \rVert < 1$. -/
theorem integral_complexWishart2PolarPDFReal_eq_one {L : ℝ} (hL : 1 < L)
    {ρc : ℂ} (hρ : ‖ρc‖ < 1) :
    ∫ p : ℝ × ℝ × ℝ × ℝ, complexWishart2PolarPDFReal L ρc p = 1 :=
  integral_of_lintegral_ofReal (measurable_complexWishart2PolarPDFReal L ρc)
    (complexWishart2PolarPDFReal_nonneg L ρc) zero_le_one
    (by rw [lintegral_complexWishart2PolarPDFReal_eq_one hL hρ, ENNReal.ofReal_one])

section FirstMoments

open scoped Matrix.Norms.Elementwise

private lemma lintegral_fst_scaledComplexWishart2PDFReal {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫⁻ x : (ℝ × ℝ) × ℂ,
        ENNReal.ofReal (max x.1.1 0 * scaledComplexWishart2PDFReal L S x) =
      ENNReal.ofReal (S 0 0).re := by
  let φ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ := Complex.reCLM.comp <|
    LinearMap.mkContinuous
      ({ toFun := fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 0,
         map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℂ)
      1 (fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_norm A)
  have hφ : ∀ x : (ℝ × ℝ) × ℂ,
      φ (scaledComplexWishart2PDFReal L S x • hermitianFin2 x) =
        x.1.1 * scaledComplexWishart2PDFReal L S x := fun x ↦ by
    change ((scaledComplexWishart2PDFReal L S x • hermitianFin2 x) 0 0).re = _
    simp [Complex.real_smul, mul_comm]
  have hmat := integrable_hermitianFin2_scaledComplexWishart2PDFReal hL hS
  have hint : Integrable (fun x : (ℝ × ℝ) × ℂ ↦ x.1.1 * scaledComplexWishart2PDFReal L S x) :=
    (φ.integrable_comp hmat).congr (Filter.Eventually.of_forall hφ)
  have hint_eq : (∫ x : (ℝ × ℝ) × ℂ, x.1.1 * scaledComplexWishart2PDFReal L S x) = (S 0 0).re := by
    have h1 := integral_hermitianFin2_scaledComplexWishart2Measure hL hS
    rw [scaledComplexWishart2Measure_def, integral_withDensity_eq_integral_toReal_smul
      (measurable_scaledComplexWishart2PDFReal L S).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h1
    simp_rw [ENNReal.toReal_ofReal (scaledComplexWishart2PDFReal_nonneg L S _)] at h1
    rw [← integral_congr_ae (Filter.Eventually.of_forall hφ)]
    exact (φ.integral_comp_comm hmat).trans (by rw [h1]; rfl)
  have hmax : ∀ x : (ℝ × ℝ) × ℂ,
      max x.1.1 0 * scaledComplexWishart2PDFReal L S x =
        x.1.1 * scaledComplexWishart2PDFReal L S x := fun x ↦ by
    by_cases hx : IsComplexPosDef2 x
    · rw [max_eq_left hx.1.le]
    · rw [scaledComplexWishart2PDFReal_of_not_isComplexPosDef2 L S hx, mul_zero, mul_zero]
  simp_rw [hmax]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [← hmax]; exact mul_nonneg (le_max_right _ _)
        (scaledComplexWishart2PDFReal_nonneg L S x)), hint_eq]

private lemma lintegral_fst_of_map_withDensity {φ : (ℝ × ℝ) × ℂ → ℝ × ℝ × ℝ × ℝ}
    (hφ : Measurable φ) {f : (ℝ × ℝ) × ℂ → ℝ} (hf : Measurable f) {g : ℝ × ℝ × ℝ × ℝ → ℝ}
    (hg : Measurable g)
    (hmap : Measure.map φ (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) =
      volume.withDensity (fun p ↦ ENNReal.ofReal (g p)))
    (hsupp : ∀ p, p.1 * g p = max p.1 0 * g p) :
    ∫⁻ p : ℝ × ℝ × ℝ × ℝ, ENNReal.ofReal (p.1 * g p) =
      ∫⁻ x : (ℝ × ℝ) × ℂ, ENNReal.ofReal (f x) * ENNReal.ofReal (max (φ x).1 0) := by
  have hmax_meas : Measurable (fun p : ℝ × ℝ × ℝ × ℝ ↦ ENNReal.ofReal (max p.1 0)) :=
    (measurable_fst.max measurable_const).ennreal_ofReal
  calc ∫⁻ p : ℝ × ℝ × ℝ × ℝ, ENNReal.ofReal (p.1 * g p)
      = ∫⁻ p : ℝ × ℝ × ℝ × ℝ, ENNReal.ofReal (g p) * ENNReal.ofReal (max p.1 0) :=
        lintegral_congr fun p ↦ by rw [hsupp, ENNReal.ofReal_mul (le_max_right _ _), mul_comm]
    _ = ∫⁻ p : ℝ × ℝ × ℝ × ℝ, ENNReal.ofReal (max p.1 0)
          ∂volume.withDensity (fun p ↦ ENNReal.ofReal (g p)) :=
        (lintegral_withDensity_eq_lintegral_mul volume hg.ennreal_ofReal hmax_meas).symm
    _ = ∫⁻ p : ℝ × ℝ × ℝ × ℝ, ENNReal.ofReal (max p.1 0)
          ∂Measure.map φ (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by rw [← hmap]
    _ = ∫⁻ x : (ℝ × ℝ) × ℂ, ENNReal.ofReal (max (φ x).1 0)
          ∂volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := lintegral_map hmax_meas hφ
    _ = ∫⁻ x : (ℝ × ℝ) × ℂ, ENNReal.ofReal (f x) * ENNReal.ofReal (max (φ x).1 0) :=
        lintegral_withDensity_eq_lintegral_mul volume hf.ennreal_ofReal (hmax_meas.comp hφ)

private lemma fst_mul_scaledComplexWishart2PolarPDFReal_nonneg (L : ℝ) (ρc : ℂ)
    (p : ℝ × ℝ × ℝ × ℝ) : 0 ≤ p.1 * scaledComplexWishart2PolarPDFReal L ρc p := by
  by_cases hp : 1 < L ∧ ‖ρc‖ < 1 ∧ IsComplexPolarCone2 p
  · exact mul_nonneg hp.2.2.1.le (scaledComplexWishart2PolarPDFReal_nonneg L ρc p)
  · rw [scaledComplexWishart2PolarPDFReal_of_not_mem hp, mul_zero]

private lemma fst_mul_complexWishart2PolarPDFReal_nonneg (L : ℝ) (ρc : ℂ)
    (p : ℝ × ℝ × ℝ × ℝ) : 0 ≤ p.1 * complexWishart2PolarPDFReal L ρc p := by
  by_cases hp : 1 < L ∧ ‖ρc‖ < 1 ∧ IsComplexPolarCone2 p
  · exact mul_nonneg hp.2.2.1.le (complexWishart2PolarPDFReal_nonneg L ρc p)
  · rw [complexWishart2PolarPDFReal_of_not_mem hp, mul_zero]

private lemma lintegral_fst_scaledComplexWishart2PolarPDFReal {L : ℝ} (hL : 1 < L)
    {ρc : ℂ} (hρ : ‖ρc‖ < 1) :
    ∫⁻ p : ℝ × ℝ × ℝ × ℝ,
        ENNReal.ofReal (p.1 * scaledComplexWishart2PolarPDFReal L ρc p) = 1 := by
  set S := corrCovMatrix2 1 1 ρc
  have hS : S.PosDef := (posDef_corrCovMatrix2_iff 1 1 ρc).mpr ⟨zero_lt_one, zero_lt_one, hρ⟩
  have hmap := map_normalizedPolarCoords2_scaledComplexWishart2Measure hL zero_lt_one zero_lt_one hρ
  rw [scaledComplexWishart2Measure_def] at hmap
  rw [lintegral_fst_of_map_withDensity (measurable_normalizedPolarCoords2 1 1)
      (measurable_scaledComplexWishart2PDFReal L S)
      (measurable_scaledComplexWishart2PolarPDFReal L ρc) hmap (fun p ↦ by
        by_cases hp : 1 < L ∧ ‖ρc‖ < 1 ∧ IsComplexPolarCone2 p
        · rw [max_eq_left hp.2.2.1.le]
        · rw [scaledComplexWishart2PolarPDFReal_of_not_mem hp, mul_zero, mul_zero])]
  have hcongr : (∫⁻ x : (ℝ × ℝ) × ℂ,
        ENNReal.ofReal (scaledComplexWishart2PDFReal L S x) *
          ENNReal.ofReal (max (normalizedPolarCoords2 1 1 x).1 0)) =
      ∫⁻ x : (ℝ × ℝ) × ℂ, ENNReal.ofReal (max x.1.1 0 * scaledComplexWishart2PDFReal L S x) :=
    lintegral_congr fun x ↦ by
      rw [normalizedPolarCoords2_fst, div_one, mul_comm, ENNReal.ofReal_mul (le_max_right _ _)]
  rw [hcongr, lintegral_fst_scaledComplexWishart2PDFReal hL hS]; simp [S]

/-- Bochner integrability of the first intensity integrand under
`scaledComplexWishart2PolarPDFReal`. -/
theorem integrable_fst_scaledComplexWishart2PolarPDFReal {L : ℝ} (hL : 1 < L)
    {ρc : ℂ} (hρ : ‖ρc‖ < 1) :
    Integrable (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.1 * scaledComplexWishart2PolarPDFReal L ρc p) :=
  integrable_of_lintegral_ofReal (by fun_prop)
    (fst_mul_scaledComplexWishart2PolarPDFReal_nonneg L ρc)
    (by rw [lintegral_fst_scaledComplexWishart2PolarPDFReal hL hρ, ENNReal.ofReal_one])

/-- First intensity moment $\int B_1 f_{\mathrm{scaled}}(B_1, B_2, \eta, \Delta; L, \rho_c) = 1$
for $L > 1$ and $\lVert \rho_c \rVert < 1$. -/
theorem integral_fst_scaledComplexWishart2PolarPDFReal {L : ℝ} (hL : 1 < L)
    {ρc : ℂ} (hρ : ‖ρc‖ < 1) :
    ∫ p : ℝ × ℝ × ℝ × ℝ, p.1 * scaledComplexWishart2PolarPDFReal L ρc p = 1 :=
  integral_of_lintegral_ofReal (by fun_prop) (fst_mul_scaledComplexWishart2PolarPDFReal_nonneg L ρc)
    zero_le_one (by rw [lintegral_fst_scaledComplexWishart2PolarPDFReal hL hρ, ENNReal.ofReal_one])

private lemma lintegral_fst_complexWishart2PolarPDFReal {L : ℝ} (hL : 1 < L)
    {ρc : ℂ} (hρ : ‖ρc‖ < 1) :
    ∫⁻ p : ℝ × ℝ × ℝ × ℝ,
        ENNReal.ofReal (p.1 * complexWishart2PolarPDFReal L ρc p) = ENNReal.ofReal L := by
  have hLpos : 0 < L := by linarith
  set S := corrCovMatrix2 1 1 ρc
  have hS : S.PosDef := (posDef_corrCovMatrix2_iff 1 1 ρc).mpr ⟨zero_lt_one, zero_lt_one, hρ⟩
  have hmap := map_lookScaledPolarCoords2_scaledComplexWishart2Measure hL zero_lt_one zero_lt_one hρ
  rw [scaledComplexWishart2Measure_def] at hmap
  rw [lintegral_fst_of_map_withDensity (measurable_lookScaledPolarCoords2 L 1 1)
      (measurable_scaledComplexWishart2PDFReal L S)
      (measurable_complexWishart2PolarPDFReal L ρc) hmap (fun p ↦ by
        by_cases hp : 1 < L ∧ ‖ρc‖ < 1 ∧ IsComplexPolarCone2 p
        · rw [max_eq_left hp.2.2.1.le]
        · rw [complexWishart2PolarPDFReal_of_not_mem hp, mul_zero, mul_zero])]
  have hcongr : (∫⁻ x : (ℝ × ℝ) × ℂ,
        ENNReal.ofReal (scaledComplexWishart2PDFReal L S x) *
          ENNReal.ofReal (max (lookScaledPolarCoords2 L 1 1 x).1 0)) =
      ∫⁻ x : (ℝ × ℝ) × ℂ,
        ENNReal.ofReal L * ENNReal.ofReal (max x.1.1 0 * scaledComplexWishart2PDFReal L S x) :=
    lintegral_congr fun x ↦ by
      rw [lookScaledPolarCoords2_fst, div_one,
        show max (L * x.1.1) 0 = L * max x.1.1 0 by rw [mul_max_of_nonneg _ _ hLpos.le, mul_zero],
        ENNReal.ofReal_mul hLpos.le, ENNReal.ofReal_mul (le_max_right _ _)]; ring
  have hmeas_prod : Measurable (fun x : (ℝ × ℝ) × ℂ ↦
      ENNReal.ofReal (max x.1.1 0 * scaledComplexWishart2PDFReal L S x)) :=
    (((measurable_fst.comp measurable_fst).max measurable_const).mul
      (measurable_scaledComplexWishart2PDFReal L S)).ennreal_ofReal
  rw [hcongr, lintegral_const_mul _ hmeas_prod, lintegral_fst_scaledComplexWishart2PDFReal hL hS]
  simp [S]

/-- Bochner integrability of the first intensity integrand under `complexWishart2PolarPDFReal`. -/
theorem integrable_fst_complexWishart2PolarPDFReal {L : ℝ} (hL : 1 < L)
    {ρc : ℂ} (hρ : ‖ρc‖ < 1) :
    Integrable (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.1 * complexWishart2PolarPDFReal L ρc p) :=
  integrable_of_lintegral_ofReal (by fun_prop) (fst_mul_complexWishart2PolarPDFReal_nonneg L ρc)
    (lintegral_fst_complexWishart2PolarPDFReal hL hρ)

/-- First intensity moment $\int \widetilde{B}_1 f(\widetilde{B}_1, \widetilde{B}_2,
\widetilde{\eta}, \Delta; L, \rho_c) = L$ for $L > 1$ and $\lVert \rho_c \rVert < 1$. -/
theorem integral_fst_complexWishart2PolarPDFReal {L : ℝ} (hL : 1 < L)
    {ρc : ℂ} (hρ : ‖ρc‖ < 1) :
    ∫ p : ℝ × ℝ × ℝ × ℝ, p.1 * complexWishart2PolarPDFReal L ρc p = L :=
  integral_of_lintegral_ofReal (by fun_prop) (fst_mul_complexWishart2PolarPDFReal_nonneg L ρc)
    (by linarith) (lintegral_fst_complexWishart2PolarPDFReal hL hρ)

/-- For every $L > 1$, $\sigma_{11}, \sigma_{22} > 0$, and $\lVert \rho_c \rVert < 1$, the
pushforward of `scaledComplexWishart2Measure` under `normalizedPolarCoords2` is distinct from the
measure induced by the unscaled density `complexWishart2PolarPDFReal`. -/
theorem map_normalizedPolarCoords2_ne_withDensity_complexWishart2PolarPDFReal {L σ₁₁ σ₂₂ : ℝ}
    (hL : 1 < L) (h₁ : 0 < σ₁₁) (h₂ : 0 < σ₂₂) {ρc : ℂ} (hρ : ‖ρc‖ < 1) :
    Measure.map (normalizedPolarCoords2 σ₁₁ σ₂₂)
        (scaledComplexWishart2Measure L (corrCovMatrix2 σ₁₁ σ₂₂ ρc)) ≠
      volume.withDensity (fun p ↦ ENNReal.ofReal (complexWishart2PolarPDFReal L ρc p)) := by
  rw [map_normalizedPolarCoords2_scaledComplexWishart2Measure hL h₁ h₂ hρ]
  intro heq
  have hint_eq := congr_arg (fun μ : Measure (ℝ × ℝ × ℝ × ℝ) ↦ ∫ p, p.1 ∂μ) heq
  rw [integral_withDensity_eq_integral_toReal_smul
      (measurable_scaledComplexWishart2PolarPDFReal L ρc).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul
      (measurable_complexWishart2PolarPDFReal L ρc).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint_eq
  have h1 : (fun p : ℝ × ℝ × ℝ × ℝ ↦
      (ENNReal.ofReal (scaledComplexWishart2PolarPDFReal L ρc p)).toReal • p.1) =
      fun p ↦ p.1 * scaledComplexWishart2PolarPDFReal L ρc p := funext fun p ↦ by
    rw [ENNReal.toReal_ofReal (scaledComplexWishart2PolarPDFReal_nonneg L ρc p), smul_eq_mul,
      mul_comm]
  have h2 : (fun p : ℝ × ℝ × ℝ × ℝ ↦
      (ENNReal.ofReal (complexWishart2PolarPDFReal L ρc p)).toReal • p.1) =
      fun p ↦ p.1 * complexWishart2PolarPDFReal L ρc p := funext fun p ↦ by
    rw [ENNReal.toReal_ofReal (complexWishart2PolarPDFReal_nonneg L ρc p), smul_eq_mul, mul_comm]
  rw [h1, h2, integral_fst_scaledComplexWishart2PolarPDFReal hL hρ,
    integral_fst_complexWishart2PolarPDFReal hL hρ] at hint_eq
  linarith

end FirstMoments

/-! ### Section 5: Null-Ray Sample-Phase Theorem -/

private lemma volume_arg_eq_zero :
    (volume : Measure ((ℝ × ℝ) × ℂ)) {x : (ℝ × ℝ) × ℂ | Complex.arg x.2 = 0} = 0 := by
  have hsub : {x : (ℝ × ℝ) × ℂ | Complex.arg x.2 = 0} ⊆
      Set.univ ×ˢ {z : ℂ | z.im = 0} := fun x hx ↦
    ⟨Set.mem_univ _, (Complex.arg_eq_zero_iff.mp hx).2⟩
  refine measure_mono_null hsub ?_
  have him : (volume : Measure ℂ) {z : ℂ | z.im = 0} = 0 := by
    have hpre : {z : ℂ | z.im = 0} =
        Complex.measurableEquivRealProd ⁻¹' (Set.univ ×ˢ ({0} : Set ℝ)) := by ext z; simp
    rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  rw [Measure.volume_eq_prod, Measure.prod_prod, him, mul_zero]

/-- Under `scaledComplexWishart2Measure L S` (for any $L \in \mathbb{R}$ and $2 \times 2$ complex
matrix $S$, in particular all $L > 1$ and $S \succ 0$), the null-ray phase event
$\{\arg z_{12} = 0\}$ has measure $0$. -/
theorem scaledComplexWishart2Measure_arg_eq_zero (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    scaledComplexWishart2Measure L S {x : (ℝ × ℝ) × ℂ | Complex.arg x.2 = 0} = 0 := by
  rw [scaledComplexWishart2Measure_def]
  exact withDensity_absolutelyContinuous _ _ volume_arg_eq_zero

/-- Under `scaledComplexWishart2Measure L S` (in particular for all $L > 1$ and $S \succ 0$),
the null-ray phase event $\{\arg z_{12} = 0\}$ does not have measure $1$. -/
theorem scaledComplexWishart2Measure_arg_eq_zero_ne_one (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    scaledComplexWishart2Measure L S {x : (ℝ × ℝ) × ℂ | Complex.arg x.2 = 0} ≠ 1 := by
  rw [scaledComplexWishart2Measure_arg_eq_zero]; exact zero_ne_one

/-- Under `complexWishart2Measure L S`, the null-ray phase event $\{\arg z_{12} = 0\}$ has
measure $0$. -/
theorem complexWishart2Measure_arg_eq_zero (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    complexWishart2Measure L S {x : (ℝ × ℝ) × ℂ | Complex.arg x.2 = 0} = 0 := by
  rw [complexWishart2Measure_def]
  exact withDensity_absolutelyContinuous _ _ volume_arg_eq_zero

/-! ### Section 6: Active Non-Vacuity Witnesses -/

/-- Positive non-vacuity witness for `IsComplexPolarCone2`. -/
theorem exists_isComplexPolarCone2 : ∃ p : ℝ × ℝ × ℝ × ℝ, IsComplexPolarCone2 p :=
  ⟨(1, 1, 1 / 2, 0), by
    rw [isComplexPolarCone2_def]
    exact ⟨zero_lt_one, zero_lt_one, by norm_num, by norm_num, ⟨neg_lt_zero.mpr pi_pos, pi_pos⟩⟩⟩

/-- Negative non-tautology witness for `IsComplexPolarCone2`. -/
theorem exists_not_isComplexPolarCone2 : ∃ p : ℝ × ℝ × ℝ × ℝ, ¬ IsComplexPolarCone2 p :=
  ⟨(1, 1, 1, 0), by norm_num [isComplexPolarCone2_def]⟩

/-- Active positivity witness for `scaledComplexWishart2PolarPDFReal 2 0` at an interior cone
point. -/
theorem scaledComplexWishart2PolarPDFReal_two_zero_pos :
    0 < scaledComplexWishart2PolarPDFReal 2 0 (1, 1, 1 / 2, 0) :=
  scaledComplexWishart2PolarPDFReal_pos (by norm_num) (by simp)
    ⟨zero_lt_one, zero_lt_one, by norm_num, by norm_num, ⟨neg_lt_zero.mpr pi_pos, pi_pos⟩⟩

/-- Active positivity witness for `complexWishart2PolarPDFReal 2 0` at an interior cone point. -/
theorem complexWishart2PolarPDFReal_two_zero_pos :
    0 < complexWishart2PolarPDFReal 2 0 (1, 1, 1 / 2, 0) :=
  complexWishart2PolarPDFReal_pos (by norm_num) (by simp)
    ⟨zero_lt_one, zero_lt_one, by norm_num, by norm_num, ⟨neg_lt_zero.mpr pi_pos, pi_pos⟩⟩

end ProbabilityTheory
