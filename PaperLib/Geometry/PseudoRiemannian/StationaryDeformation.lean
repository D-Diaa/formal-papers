module

public import PaperLib.Geometry.PseudoRiemannian.StationaryWeierstrass

/-!
# Lorentz Deformations, Alías--Palmer Decomposition, and Exclusions for Stationary Surfaces

Deformation theory, stereographic chordal geometry, and algebraic exclusion tools for spacelike
stationary surfaces in four-dimensional Minkowski space $\mathbb{R}_1^4$, building on
`PaperLib.Geometry.PseudoRiemannian.StationaryWeierstrass`:

1. Classical minimal surfaces in $\mathbb{R}^3 \subset \mathbb{R}_1^4$ (`classicalMinimalPsi`),
   vanishing time coordinate, unconditional regularity, and conformal metric formula.
2. General Lorentz deformations (`lorentzDeformA`, `lorentzDeformB`, `lorentzDeformPhi`,
   `lorentzDeformPsi`, `lorentzDeformDh`, `lorentzDeformPeriods`): Weierstrass differential
   identity, exact regularity characterization (`|G|² = 1 ∧ ζ.re = 0`), two-sided conformal
   metric comparison / completeness ratio bounds, period closure under vanishing vertical periods,
   Fujimoto 5-point unit-circle attainment (`exists_normSq_eq_one_of_omits_at_most_four`,
   `exists_lorentzDeform_eq_conj_of_omits_at_most_four`), and converse period exactness and
   reconstruction (`lorentzDeform_converse_period_exact`, `lorentzDeform_converse_reconstruction`).
3. Alías--Palmer deformation (`aliasPalmerPhi`, `aliasPalmerPsi`, `aliasPalmerDh`) and its
   three-step decomposition (`associatedFamilyDh`, `lopezRosPhi`, `lopezRosPsi`,
   `aliasPalmer_eq_three_step_deformation`).
4. Stereographic antipodality, chordal metric, and algebraic exclusions:
   `IsStereographicAntipodal`, `chordalDistSq`, `chordalDistSq_eq_four_iff`, common zero/pole
   regularity failure (`not_isRegularGauge_of_common_zero_or_pole`), and odd-involution fixed-point
   triple-intersection / non-injectivity lemmas (`map_fixed_point_eq_zero_of_odd_involution`,
   `not_injective_of_odd_involution_fixed_points`,
   `three_fixed_points_mem_fiber_zero_of_odd_involution`, `card_filter_eq_zero_of_odd_involution`).
5. Positive and negative non-vacuity/separation witnesses on nontrivial carriers
   (`Fin 4 → ℝ`, `Fin 2`, `Fin 5`) for all defined predicates across both modules.

## Main declarations

- `PseudoEuclidean.classicalMinimalPsi`, `PseudoEuclidean.weierstrassVec_classicalMinimal_three`,
  `PseudoEuclidean.classicalMinimal_ne_conj_psi`,
  `PseudoEuclidean.weierstrassMetricFactor_classicalMinimal`
- `PseudoEuclidean.lorentzDeformA`, `PseudoEuclidean.lorentzDeformB`,
  `PseudoEuclidean.lorentzDeformPhi`, `PseudoEuclidean.lorentzDeformPsi`,
  `PseudoEuclidean.lorentzDeformDh`, `PseudoEuclidean.weierstrassVec_lorentzDeform`,
  `PseudoEuclidean.lorentzDeformPhi_eq_conj_lorentzDeformPsi_iff`,
  `PseudoEuclidean.weierstrassMetricFactor_lorentzDeform_lower_bound`,
  `PseudoEuclidean.exists_normSq_eq_one_of_omits_at_most_four`,
  `PseudoEuclidean.exists_lorentzDeform_eq_conj_of_omits_at_most_four`,
  `PseudoEuclidean.lorentzDeform_converse_period_exact`,
  `PseudoEuclidean.lorentzDeform_converse_reconstruction`
- `PseudoEuclidean.associatedFamilyDh`, `PseudoEuclidean.lopezRosPhi`,
  `PseudoEuclidean.lopezRosPsi`, `PseudoEuclidean.aliasPalmerPhi`,
  `PseudoEuclidean.aliasPalmerPsi`, `PseudoEuclidean.aliasPalmerDh`,
  `PseudoEuclidean.aliasPalmer_eq_three_step_deformation`
- `PseudoEuclidean.IsStereographicAntipodal`, `PseudoEuclidean.chordalDistSq`,
  `PseudoEuclidean.chordalDistSq_le_four`, `PseudoEuclidean.chordalDistSq_eq_four_iff`,
  `PseudoEuclidean.not_isRegularGauge_of_common_zero_or_pole`,
  `PseudoEuclidean.map_fixed_point_eq_zero_of_odd_involution`,
  `PseudoEuclidean.not_injective_of_odd_involution_fixed_points`,
  `PseudoEuclidean.three_fixed_points_mem_fiber_zero_of_odd_involution`,
  `PseudoEuclidean.card_filter_eq_zero_of_odd_involution`
-/

@[expose] public section

open scoped ComplexConjugate OnePoint
open Complex

namespace PseudoEuclidean

/-! ### 1. Classical Minimal Surfaces in `ℝ³ ⊂ ℝ_1^4` -/

section ClassicalMinimal

/-- Second Gauss map `ψ = -G⁻¹` of a classical minimal surface in `ℝ³ ⊂ ℝ_1^4`. -/
noncomputable def classicalMinimalPsi (G : ℂ) : ℂ := -G⁻¹

lemma classicalMinimalPsi_def (G : ℂ) : classicalMinimalPsi G = -G⁻¹ := rfl

@[simp, grind =] lemma classicalMinimalPsi_zero : classicalMinimalPsi 0 = 0 := by
  simp [classicalMinimalPsi_def]

lemma mul_classicalMinimalPsi {G : ℂ} (hG : G ≠ 0) : G * classicalMinimalPsi G = -1 := by
  rw [classicalMinimalPsi_def, mul_neg, mul_inv_cancel₀ hG]

lemma classicalMinimalPsi_mul {G : ℂ} (hG : G ≠ 0) : classicalMinimalPsi G * G = -1 := by
  rw [mul_comm, mul_classicalMinimalPsi hG]

/-- Classical minimal surfaces in `ℝ³ ⊂ ℝ_1^4` have vanishing fourth component `Θ 3 = 0`. -/
theorem weierstrassVec_classicalMinimal_three {G : ℂ} (hG : G ≠ 0) (dh : ℂ) :
    weierstrassVec G (classicalMinimalPsi G) dh 3 = 0 := by simp [mul_classicalMinimalPsi hG]

/-- Third Weierstrass differential component of a classical minimal surface equals `2 dh`. -/
theorem weierstrassVec_classicalMinimal_two {G : ℂ} (hG : G ≠ 0) (dh : ℂ) :
    weierstrassVec G (classicalMinimalPsi G) dh 2 = 2 * dh := by
  rw [weierstrassVec_two, mul_classicalMinimalPsi hG]; ring

/-- Unconditional regularity of classical minimal surfaces: `G ≠ conj (-G⁻¹)` for `G ≠ 0`. -/
theorem classicalMinimal_ne_conj_psi {G : ℂ} (hG : G ≠ 0) : G ≠ conj (classicalMinimalPsi G) := by
  intro heq
  rw [classicalMinimalPsi_def, map_neg, map_inv₀] at heq
  have hconj : conj G ≠ 0 := by rwa [ne_eq, map_eq_zero]
  have hmul : G * conj G = -1 := by
    calc G * conj G = (-(conj G)⁻¹) * conj G := by rw [← heq]
      _ = -1 := by rw [neg_mul, inv_mul_cancel₀ hconj]
  have hre := congrArg Complex.re hmul
  rw [Complex.mul_conj, Complex.ofReal_re] at hre
  norm_num at hre; linarith [Complex.normSq_nonneg G]

/-- Conformal metric density of a classical minimal surface:
`weierstrassMetricFactor G (-G⁻¹) dh = (|G|² + 1)² / |G|² * |dh|²`. -/
theorem weierstrassMetricFactor_classicalMinimal {G : ℂ} (hG : G ≠ 0) (dh : ℂ) :
    weierstrassMetricFactor G (classicalMinimalPsi G) dh =
      (Complex.normSq G + 1) ^ 2 / Complex.normSq G * Complex.normSq dh := by
  rw [weierstrassMetricFactor_def, classicalMinimalPsi_def, map_neg, map_inv₀, sub_neg_eq_add]
  have hconj : conj G ≠ 0 := by rwa [ne_eq, map_eq_zero]
  have hsum : G + (conj G)⁻¹ = ((Complex.normSq G + 1 : ℝ) : ℂ) / conj G := by
    field_simp [hconj]; rw [Complex.mul_conj]; push_cast; ring
  rw [hsum, map_div₀, Complex.normSq_ofReal, Complex.normSq_conj, sq]

theorem weierstrassMetricFactor_classicalMinimal_pos {G dh : ℂ} (hG : G ≠ 0) (hdh : dh ≠ 0) :
    0 < weierstrassMetricFactor G (classicalMinimalPsi G) dh :=
  (weierstrassMetricFactor_pos_iff G (classicalMinimalPsi G) dh).mpr
    ⟨classicalMinimal_ne_conj_psi hG, hdh⟩

end ClassicalMinimal

/-! ### 2. General Lorentz Deformation, Completeness Comparison, and Converse -/

section LorentzDeformation

/-- Lorentz deformation coefficient `a(ζ) = (ζ + ζ⁻¹) / 2`. -/
noncomputable def lorentzDeformA (ζ : ℂ) : ℂ := (ζ + ζ⁻¹) / 2

/-- Lorentz deformation coefficient `b(ζ) = (ζ - ζ⁻¹) / 2`. -/
noncomputable def lorentzDeformB (ζ : ℂ) : ℂ := (ζ - ζ⁻¹) / 2

/-- Deformed first Gauss map `φ = G / ζ` of a Lorentz deformation. -/
noncomputable def lorentzDeformPhi (ζ G : ℂ) : ℂ := G / ζ

/-- Deformed second Gauss map `ψ = -(ζ G)⁻¹` of a Lorentz deformation. -/
noncomputable def lorentzDeformPsi (ζ G : ℂ) : ℂ := -(ζ * G)⁻¹

/-- Deformed height differential `dh̃ = ζ dh` of a Lorentz deformation. -/
def lorentzDeformDh (ζ dh : ℂ) : ℂ := ζ * dh

lemma lorentzDeformA_def (ζ : ℂ) : lorentzDeformA ζ = (ζ + ζ⁻¹) / 2 := rfl

lemma lorentzDeformB_def (ζ : ℂ) : lorentzDeformB ζ = (ζ - ζ⁻¹) / 2 := rfl

lemma lorentzDeformPhi_def (ζ G : ℂ) : lorentzDeformPhi ζ G = G / ζ := rfl

lemma lorentzDeformPsi_def (ζ G : ℂ) : lorentzDeformPsi ζ G = -(ζ * G)⁻¹ := rfl

lemma lorentzDeformDh_def (ζ dh : ℂ) : lorentzDeformDh ζ dh = ζ * dh := rfl

lemma lorentzDeformA_add_lorentzDeformB (ζ : ℂ) : lorentzDeformA ζ + lorentzDeformB ζ = ζ := by
  rw [lorentzDeformA_def, lorentzDeformB_def]; ring

lemma lorentzDeformA_sub_lorentzDeformB (ζ : ℂ) : lorentzDeformA ζ - lorentzDeformB ζ = ζ⁻¹ := by
  rw [lorentzDeformA_def, lorentzDeformB_def]; ring

/-- Fundamental identity `a(ζ)² - b(ζ)² = 1` for `ζ ≠ 0`. -/
theorem lorentzDeformA_sq_sub_lorentzDeformB_sq {ζ : ℂ} (hζ : ζ ≠ 0) :
    lorentzDeformA ζ ^ 2 - lorentzDeformB ζ ^ 2 = 1 := by
  rw [lorentzDeformA_def, lorentzDeformB_def]; field_simp [hζ]; ring

/-- Constant Gauss-map product `φ ψ = -ζ⁻²` for every Lorentz deformation. -/
theorem lorentzDeformPhi_mul_lorentzDeformPsi {ζ G : ℂ} (hG : G ≠ 0) :
    lorentzDeformPhi ζ G * lorentzDeformPsi ζ G = -(ζ ^ 2)⁻¹ := by
  rw [lorentzDeformPhi_def, lorentzDeformPsi_def]
  by_cases hζ : ζ = 0
  · simp [hζ]
  · field_simp [hζ, hG]

/-- Unit-circle specialization `ζ = exp(θ i)`: `a(e^{iθ}) = cos θ` and `b(e^{iθ}) = i sin θ`. -/
theorem lorentzDeformA_B_exp_I (θ : ℝ) :
    lorentzDeformA (Complex.exp ((θ : ℂ) * I)) = (Real.cos θ : ℂ) ∧
      lorentzDeformB (Complex.exp ((θ : ℂ) * I)) = I * (Real.sin θ : ℂ) := by
  have hneg : -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I := by push_cast; ring
  rw [lorentzDeformA_def, lorentzDeformB_def, ← Complex.exp_neg, hneg, Complex.exp_mul_I,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, ofReal_neg]
  constructor <;> ring

/-- Weierstrass differential vector of the Lorentz deformation:
`Θ̃ = (Θ 0, Θ 1, a(ζ) Θ 2, b(ζ) Θ 2)`. -/
theorem weierstrassVec_lorentzDeform {ζ G : ℂ} (hζ : ζ ≠ 0) (hG : G ≠ 0) (dh : ℂ) :
    weierstrassVec (lorentzDeformPhi ζ G) (lorentzDeformPsi ζ G) (lorentzDeformDh ζ dh) =
      ![weierstrassVec G (classicalMinimalPsi G) dh 0,
        weierstrassVec G (classicalMinimalPsi G) dh 1,
        lorentzDeformA ζ * weierstrassVec G (classicalMinimalPsi G) dh 2,
        lorentzDeformB ζ * weierstrassVec G (classicalMinimalPsi G) dh 2] := by
  ext i; fin_cases i
  · change (lorentzDeformPhi ζ G + lorentzDeformPsi ζ G) * lorentzDeformDh ζ dh =
      (G + classicalMinimalPsi G) * dh
    rw [lorentzDeformPhi_def, lorentzDeformPsi_def, lorentzDeformDh_def, classicalMinimalPsi_def]
    field_simp [hζ, hG]
  · change -I * (lorentzDeformPhi ζ G - lorentzDeformPsi ζ G) * lorentzDeformDh ζ dh =
      -I * (G - classicalMinimalPsi G) * dh
    rw [lorentzDeformPhi_def, lorentzDeformPsi_def, lorentzDeformDh_def, classicalMinimalPsi_def]
    field_simp [hζ, hG]
  · change (1 - lorentzDeformPhi ζ G * lorentzDeformPsi ζ G) * lorentzDeformDh ζ dh =
      lorentzDeformA ζ * ((1 - G * classicalMinimalPsi G) * dh)
    rw [lorentzDeformPhi_mul_lorentzDeformPsi hG, lorentzDeformDh_def, lorentzDeformA_def,
      mul_classicalMinimalPsi hG]
    field_simp [hζ]; ring
  · change (1 + lorentzDeformPhi ζ G * lorentzDeformPsi ζ G) * lorentzDeformDh ζ dh =
      lorentzDeformB ζ * ((1 - G * classicalMinimalPsi G) * dh)
    rw [lorentzDeformPhi_mul_lorentzDeformPsi hG, lorentzDeformDh_def, lorentzDeformB_def,
      mul_classicalMinimalPsi hG]
    field_simp [hζ]; ring

/-- Exact singularity criterion for Lorentz deformations: for `ζ ≠ 0` and `G ≠ 0`,
`φ = conj ψ` holds iff `|G|² = 1` and `ζ.re = 0`. -/
theorem lorentzDeformPhi_eq_conj_lorentzDeformPsi_iff {ζ G : ℂ} (hζ : ζ ≠ 0) (hG : G ≠ 0) :
    lorentzDeformPhi ζ G = conj (lorentzDeformPsi ζ G) ↔ Complex.normSq G = 1 ∧ ζ.re = 0 := by
  have hζc : conj ζ ≠ 0 := by rwa [ne_eq, map_eq_zero]
  have hGc : conj G ≠ 0 := by rwa [ne_eq, map_eq_zero]
  rw [lorentzDeformPhi_def, lorentzDeformPsi_def, map_neg, map_inv₀, map_mul]
  constructor
  · intro heq
    have hmul : ((Complex.normSq G : ℝ) : ℂ) * conj ζ = -ζ := by
      have h1 : G * (conj ζ * conj G) = -ζ := by
        calc G * (conj ζ * conj G) = (G / ζ) * ζ * (conj ζ * conj G) := by
              rw [div_mul_cancel₀ _ hζ]
          _ = (-(conj ζ * conj G)⁻¹) * ζ * (conj ζ * conj G) := by rw [heq]
          _ = -ζ := by field_simp [hζc, hGc]
      calc ((Complex.normSq G : ℝ) : ℂ) * conj ζ = (G * conj G) * conj ζ := by
            rw [Complex.mul_conj]
        _ = G * (conj ζ * conj G) := by ring
        _ = -ζ := h1
    have hns := congrArg Complex.normSq hmul
    simp only [map_mul, Complex.normSq_ofReal, Complex.normSq_conj, Complex.normSq_neg] at hns
    have hζns : 0 < Complex.normSq ζ := Complex.normSq_pos.mpr hζ
    have hsq : Complex.normSq G ^ 2 = 1 := by nlinarith [Complex.normSq_nonneg G]
    have hG1 : Complex.normSq G = 1 := by nlinarith [Complex.normSq_nonneg G]
    rw [hG1, ofReal_one, one_mul] at hmul
    have hre := congrArg Complex.re hmul
    simp only [conj_re, neg_re] at hre
    exact ⟨hG1, by linarith⟩
  · rintro ⟨hG1, hre⟩
    have hconjζ : conj ζ = -ζ := Complex.ext (by simp [hre]) (by simp)
    have hGmul : G * conj G = 1 := by rw [Complex.mul_conj, hG1, ofReal_one]
    have h1 : G * (conj ζ * conj G) = -ζ := by
      calc G * (conj ζ * conj G) = (G * conj G) * conj ζ := by ring
        _ = -ζ := by rw [hGmul, one_mul, hconjζ]
    rw [div_eq_iff hζ, neg_mul, eq_neg_iff_add_eq_zero]
    have hden : conj ζ * conj G ≠ 0 := mul_ne_zero hζc hGc
    apply mul_right_cancel₀ hden
    calc (G + (conj ζ * conj G)⁻¹ * ζ) * (conj ζ * conj G)
        = G * (conj ζ * conj G) + ((conj ζ * conj G)⁻¹ * (conj ζ * conj G)) * ζ := by ring
      _ = -ζ + 1 * ζ := by rw [h1, inv_mul_cancel₀ hden]
      _ = 0 * (conj ζ * conj G) := by ring

theorem lorentzDeformPhi_ne_conj_lorentzDeformPsi {ζ G : ℂ} (hre : ζ.re ≠ 0) (hG : G ≠ 0) :
    lorentzDeformPhi ζ G ≠ conj (lorentzDeformPsi ζ G) := by
  have hζ : ζ ≠ 0 := fun h0 ↦ hre (by simp [h0])
  rw [ne_eq, lorentzDeformPhi_eq_conj_lorentzDeformPsi_iff hζ hG]; exact fun h ↦ hre h.2

/-- Exact decomposition of the Lorentz-deformed conformal metric density relative to the classical
minimal metric density. -/
theorem weierstrassMetricFactor_lorentzDeform_eq {ζ G : ℂ} (hζ : ζ ≠ 0) (hG : G ≠ 0) (dh : ℂ) :
    weierstrassMetricFactor (lorentzDeformPhi ζ G) (lorentzDeformPsi ζ G) (lorentzDeformDh ζ dh) =
      (ζ.re ^ 2 / Complex.normSq ζ) * weierstrassMetricFactor G (classicalMinimalPsi G) dh +
        (ζ.im ^ 2 / Complex.normSq ζ) *
          ((Complex.normSq G - 1) ^ 2 / Complex.normSq G) * Complex.normSq dh := by
  have hζc : conj ζ ≠ 0 := by rwa [ne_eq, map_eq_zero]
  have hGc : conj G ≠ 0 := by rwa [ne_eq, map_eq_zero]
  have hζns : Complex.normSq ζ ≠ 0 := (Complex.normSq_pos.mpr hζ).ne'
  have hGns : Complex.normSq G ≠ 0 := (Complex.normSq_pos.mpr hG).ne'
  rw [weierstrassMetricFactor_def, lorentzDeformPhi_def, lorentzDeformPsi_def, lorentzDeformDh_def,
    weierstrassMetricFactor_classicalMinimal hG dh]
  have hdiff : (G / ζ - conj (-(ζ * G)⁻¹)) * ζ =
      (Complex.normSq G * conj ζ + ζ) / (conj ζ * conj G) := by
    simp only [map_neg, map_inv₀, map_mul, sub_neg_eq_add]
    field_simp [hζ, hζc, hGc]; rw [← Complex.mul_conj G]; ring
  have hns1 : Complex.normSq (G / ζ - conj (-(ζ * G)⁻¹)) * Complex.normSq (ζ * dh) =
      Complex.normSq ((G / ζ - conj (-(ζ * G)⁻¹)) * ζ) * Complex.normSq dh := by
    simp only [map_mul]; ring
  rw [hns1, hdiff, map_div₀, map_mul, Complex.normSq_conj, Complex.normSq_conj]
  have hnum : Complex.normSq (Complex.normSq G * conj ζ + ζ) =
      ζ.re ^ 2 * (Complex.normSq G + 1) ^ 2 + ζ.im ^ 2 * (Complex.normSq G - 1) ^ 2 := by
    simp only [Complex.normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
      conj_re, conj_im]; ring
  rw [hnum]; field_simp [hζns, hGns]

/-- Uniform lower metric bound `(ζ.re² / |ζ|²) * ds₀² ≤ ds̃²`, transferring completeness when
`ζ.re ≠ 0`. -/
theorem weierstrassMetricFactor_lorentzDeform_lower_bound {ζ G : ℂ} (hζ : ζ ≠ 0) (hG : G ≠ 0)
    (dh : ℂ) :
    (ζ.re ^ 2 / Complex.normSq ζ) * weierstrassMetricFactor G (classicalMinimalPsi G) dh ≤
      weierstrassMetricFactor (lorentzDeformPhi ζ G) (lorentzDeformPsi ζ G)
        (lorentzDeformDh ζ dh) := by
  rw [weierstrassMetricFactor_lorentzDeform_eq hζ hG dh]
  have hnn : 0 ≤ (ζ.im ^ 2 / Complex.normSq ζ) *
      ((Complex.normSq G - 1) ^ 2 / Complex.normSq G) * Complex.normSq dh := by
    have h1 := Complex.normSq_nonneg ζ; have h2 := Complex.normSq_nonneg G
    have h3 := Complex.normSq_nonneg dh; positivity
  linarith

/-- Uniform upper metric bound `ds̃² ≤ ds₀²` for Lorentz deformations. -/
theorem weierstrassMetricFactor_lorentzDeform_upper_bound {ζ G : ℂ} (hζ : ζ ≠ 0) (hG : G ≠ 0)
    (dh : ℂ) :
    weierstrassMetricFactor (lorentzDeformPhi ζ G) (lorentzDeformPsi ζ G) (lorentzDeformDh ζ dh) ≤
      weierstrassMetricFactor G (classicalMinimalPsi G) dh := by
  rw [weierstrassMetricFactor_lorentzDeform_eq hζ hG dh,
    weierstrassMetricFactor_classicalMinimal hG dh]
  have hζns : 0 < Complex.normSq ζ := Complex.normSq_pos.mpr hζ
  have hGns : 0 < Complex.normSq G := Complex.normSq_pos.mpr hG
  have hsum : ζ.re ^ 2 + ζ.im ^ 2 = Complex.normSq ζ := by rw [Complex.normSq_apply]; ring
  have hdiff :
      (Complex.normSq G + 1) ^ 2 / Complex.normSq G * Complex.normSq dh -
        ((ζ.re ^ 2 / Complex.normSq ζ) *
            ((Complex.normSq G + 1) ^ 2 / Complex.normSq G * Complex.normSq dh) +
          (ζ.im ^ 2 / Complex.normSq ζ) *
            ((Complex.normSq G - 1) ^ 2 / Complex.normSq G) * Complex.normSq dh) =
      (4 * ζ.im ^ 2 / Complex.normSq ζ) * Complex.normSq dh := by
    have hζ0 : Complex.normSq ζ ≠ 0 := ne_of_gt hζns
    have hG0 : Complex.normSq G ≠ 0 := ne_of_gt hGns
    field_simp [hζ0, hG0]; linear_combination -(Complex.normSq G + 1) ^ 2 * Complex.normSq dh * hsum
  have hnn : 0 ≤ (4 * ζ.im ^ 2 / Complex.normSq ζ) * Complex.normSq dh := by
    have hdh := Complex.normSq_nonneg dh; positivity
  linarith

theorem weierstrassMetricFactor_lorentzDeform_pos {ζ G dh : ℂ} (hre : ζ.re ≠ 0) (hG : G ≠ 0)
    (hdh : dh ≠ 0) :
    0 < weierstrassMetricFactor (lorentzDeformPhi ζ G) (lorentzDeformPsi ζ G)
      (lorentzDeformDh ζ dh) := by
  have hζ : ζ ≠ 0 := fun h0 ↦ hre (by simp [h0])
  exact (weierstrassMetricFactor_pos_iff _ _ _).mpr
    ⟨lorentzDeformPhi_ne_conj_lorentzDeformPsi hre hG, mul_ne_zero hζ hdh⟩

/-- Induced period record of a Lorentz deformation with parameter `ζ`. -/
noncomputable def lorentzDeformPeriods {Γ : Type*} (ζ : ℂ) (P : WeierstrassPeriods Γ) :
    WeierstrassPeriods Γ where
  intPhiDh := P.intPhiDh
  intPsiDh := P.intPsiDh
  intDh γ := ζ * P.intDh γ
  intPhiPsiDh γ := -(ζ⁻¹) * P.intDh γ

/-- Period closure under vanishing vertical periods `∮_γ dh = 0`. -/
theorem satisfiesPeriodCond_lorentzDeformPeriods {Γ : Type*} (ζ : ℂ) {P : WeierstrassPeriods Γ}
    (hP : P.SatisfiesPeriodCond) (hvert : ∀ γ, P.intDh γ = 0) :
    (lorentzDeformPeriods ζ P).SatisfiesPeriodCond :=
  ⟨hP.1, fun γ ↦ by simp [lorentzDeformPeriods, hvert γ]⟩

/-- **Fujimoto 5-point unit-circle attainment**: any map `G : M → OnePoint ℂ` omitting at most four
points of `OnePoint ℂ` attains a finite value of modulus `1`. -/
theorem exists_normSq_eq_one_of_omits_at_most_four {M : Type*} {G : M → OnePoint ℂ}
    (h : ∃ S : Finset (OnePoint ℂ), S.card ≤ 4 ∧ ∀ w : OnePoint ℂ, w ∉ S → ∃ p : M, G p = w) :
    ∃ (p : M) (z : ℂ), G p = (z : OnePoint ℂ) ∧ Complex.normSq z = 1 := by
  classical
  rcases h with ⟨S, hcard, hsurj⟩
  let u₁ : ℂ := 1; let u₂ : ℂ := -1; let u₃ : ℂ := I; let u₄ : ℂ := -I
  let u₅ : ℂ := ((3 / 5 : ℝ) : ℂ) + ((4 / 5 : ℝ) : ℂ) * I
  let U : Finset (OnePoint ℂ) :=
    {(u₁ : OnePoint ℂ), (u₂ : OnePoint ℂ), (u₃ : OnePoint ℂ),
      (u₄ : OnePoint ℂ), (u₅ : OnePoint ℂ)}
  have hU_card : U.card = 5 := by
    have hne : ∀ a b : ℂ, a ≠ b → (a : OnePoint ℂ) ≠ (b : OnePoint ℂ) :=
      fun _ _ hab h0 ↦ hab (OnePoint.coe_injective h0)
    have h12 : u₁ ≠ u₂ := fun h0 ↦ by have := congrArg Complex.re h0; norm_num [u₁, u₂] at this
    have h13 : u₁ ≠ u₃ := fun h0 ↦ by have := congrArg Complex.re h0; norm_num [u₁, u₃] at this
    have h14 : u₁ ≠ u₄ := fun h0 ↦ by have := congrArg Complex.re h0; norm_num [u₁, u₄] at this
    have h15 : u₁ ≠ u₅ := fun h0 ↦ by have := congrArg Complex.re h0; norm_num [u₁, u₅] at this
    have h23 : u₂ ≠ u₃ := fun h0 ↦ by have := congrArg Complex.re h0; norm_num [u₂, u₃] at this
    have h24 : u₂ ≠ u₄ := fun h0 ↦ by have := congrArg Complex.re h0; norm_num [u₂, u₄] at this
    have h25 : u₂ ≠ u₅ := fun h0 ↦ by have := congrArg Complex.re h0; norm_num [u₂, u₅] at this
    have h34 : u₃ ≠ u₄ := fun h0 ↦ by have := congrArg Complex.im h0; norm_num [u₃, u₄] at this
    have h35 : u₃ ≠ u₅ := fun h0 ↦ by have := congrArg Complex.re h0; norm_num [u₃, u₅] at this
    have h45 : u₄ ≠ u₅ := fun h0 ↦ by have := congrArg Complex.re h0; norm_num [u₄, u₅] at this
    simp [U, Finset.card_insert_of_notMem, hne _ _ h12, hne _ _ h13, hne _ _ h14, hne _ _ h15,
      hne _ _ h23, hne _ _ h24, hne _ _ h25, hne _ _ h34, hne _ _ h35, hne _ _ h45]
  rcases Finset.exists_mem_notMem_of_card_lt_card (by omega : S.card < U.card) with ⟨w, hwU, hwS⟩
  rcases hsurj w hwS with ⟨p, hp⟩
  have hns : ∀ z ∈ ({u₁, u₂, u₃, u₄, u₅} : Set ℂ), Complex.normSq z = 1 := by
    intro z hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · simp [u₁]
    · simp [u₂]
    · simp [u₃]
    · simp [u₄]
    · simp [u₅, Complex.normSq_apply]; norm_num
  simp only [U, Finset.mem_insert, Finset.mem_singleton] at hwU
  rcases hwU with rfl | rfl | rfl | rfl | rfl
  · exact ⟨p, u₁, hp, hns u₁ (by simp)⟩
  · exact ⟨p, u₂, hp, hns u₂ (by simp)⟩
  · exact ⟨p, u₃, hp, hns u₃ (by simp)⟩
  · exact ⟨p, u₄, hp, hns u₄ (by simp)⟩
  · exact ⟨p, u₅, hp, hns u₅ (by simp)⟩

/-- Necessity of `ζ ∉ i ℝ` via Fujimoto's theorem: purely imaginary `ζ ≠ 0` hits a singular point
`φ = conj ψ`. -/
theorem exists_lorentzDeform_eq_conj_of_omits_at_most_four {M : Type*} {G : M → OnePoint ℂ}
    {ζ : ℂ} (hζ : ζ ≠ 0) (hre : ζ.re = 0)
    (h : ∃ S : Finset (OnePoint ℂ), S.card ≤ 4 ∧ ∀ w : OnePoint ℂ, w ∉ S → ∃ p : M, G p = w) :
    ∃ (p : M) (z : ℂ), G p = (z : OnePoint ℂ) ∧ z ≠ 0 ∧
      lorentzDeformPhi ζ z = conj (lorentzDeformPsi ζ z) := by
  rcases exists_normSq_eq_one_of_omits_at_most_four h with ⟨p, z, hp, hz1⟩
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz1
  exact ⟨p, z, hp, hz0, (lorentzDeformPhi_eq_conj_lorentzDeformPsi_iff hζ hz0).mpr ⟨hz1, hre⟩⟩

/-- **Converse period exactness**: vertical period closure with `∮_γ φ ψ dh = -ζ⁻² ∮_γ dh` and
`Im(ζ²) ≠ 0` forces `∮_γ dh = 0`. -/
theorem lorentzDeform_converse_period_exact {Γ : Type*} {P : WeierstrassPeriods Γ} {ζ : ℂ}
    (hvert : P.SatisfiesVerticalPeriod) (hζim : (ζ ^ 2).im ≠ 0)
    (hrel : ∀ γ, P.intPhiPsiDh γ = -(ζ ^ 2)⁻¹ * P.intDh γ) : ∀ γ, P.intDh γ = 0 := by
  have hζ2 : ζ ^ 2 ≠ 0 := fun h0 ↦ hζim (by simp [h0])
  intro γ
  have hre1 : (P.intDh γ).re = 0 := (hvert γ).1
  have hre2 : (-(ζ ^ 2)⁻¹ * P.intDh γ).re = 0 := by rw [← hrel γ]; exact (hvert γ).2
  have him_inv : ((ζ ^ 2)⁻¹).im ≠ 0 := by
    rw [Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.mpr hζim) (Complex.normSq_pos.mpr hζ2).ne'
  simp only [mul_re, neg_re, neg_im, hre1, mul_zero, zero_sub] at hre2
  have him1 : (P.intDh γ).im = 0 :=
    (mul_eq_zero.mp (by linarith : ((ζ ^ 2)⁻¹).im * (P.intDh γ).im = 0)).resolve_left him_inv
  exact Complex.ext hre1 him1

/-- **Converse Lorentz deformation reconstruction**: any `(φ, ψ, dh)` with `φ ψ = -ζ⁻²` (`ζ ≠ 0`)
is the Lorentz deformation of `(G, dh₀) = (ζ φ, ζ⁻¹ dh)`. -/
theorem lorentzDeform_converse_reconstruction {φ ψ dh ζ : ℂ} (hζ : ζ ≠ 0)
    (hprod : φ * ψ = -(ζ ^ 2)⁻¹) :
    let G := ζ * φ
    let dh₀ := ζ⁻¹ * dh
    G ≠ 0 ∧ lorentzDeformPhi ζ G = φ ∧ lorentzDeformPsi ζ G = ψ ∧
      lorentzDeformDh ζ dh₀ = dh := by
  intro G dh₀
  have hφ : φ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hprod
    exact inv_ne_zero (pow_ne_zero 2 hζ) (neg_eq_zero.mp hprod.symm)
  refine ⟨mul_ne_zero hζ hφ, ?_, ?_, ?_⟩
  · rw [lorentzDeformPhi_def]; dsimp only [G]; field_simp [hζ]
  · rw [lorentzDeformPsi_def]; dsimp only [G]
    have hψ : ψ = -(ζ ^ 2 * φ)⁻¹ := by
      apply mul_left_cancel₀ hφ; rw [hprod]; field_simp [hζ, hφ]
    rw [hψ]; ring_nf
  · rw [lorentzDeformDh_def]; dsimp only [dh₀]; field_simp [hζ]

end LorentzDeformation

/-! ### 3. Alías--Palmer 3-Step Decomposition -/

section AliasPalmer

/-- Associated-family / scaling transformation `dh ↦ c * dh`. -/
def associatedFamilyDh (c dh : ℂ) : ℂ := c * dh

/-- López--Ros Gauss-map scaling `G ↦ c * G`. -/
def lopezRosPhi (c G : ℂ) : ℂ := c * G

/-- Companion second Gauss map `-(c G)⁻¹` of a López--Ros deformed minimal surface. -/
noncomputable def lopezRosPsi (c G : ℂ) : ℂ := classicalMinimalPsi (lopezRosPhi c G)

/-- First Gauss map `φ = G` of the Alías--Palmer deformation. -/
def aliasPalmerPhi (G : ℂ) : ℂ := G

/-- Second Gauss map `ψ = -a / G` of the Alías--Palmer deformation. -/
noncomputable def aliasPalmerPsi (a G : ℂ) : ℂ := -a / G

/-- Height differential `dh̃ = dh` of the Alías--Palmer deformation. -/
def aliasPalmerDh (dh : ℂ) : ℂ := dh

lemma associatedFamilyDh_def (c dh : ℂ) : associatedFamilyDh c dh = c * dh := rfl

lemma lopezRosPhi_def (c G : ℂ) : lopezRosPhi c G = c * G := rfl

lemma lopezRosPsi_def (c G : ℂ) : lopezRosPsi c G = classicalMinimalPsi (lopezRosPhi c G) := rfl

lemma aliasPalmerPhi_def (G : ℂ) : aliasPalmerPhi G = G := rfl

lemma aliasPalmerPsi_def (a G : ℂ) : aliasPalmerPsi a G = -a / G := rfl

lemma aliasPalmerDh_def (dh : ℂ) : aliasPalmerDh dh = dh := rfl

/-- **Alías--Palmer 3-step decomposition**: associated-family scaling `dh ↦ s dh`, López--Ros
scaling `G ↦ s⁻¹ G`, and Lorentz deformation with `ζ = s⁻¹` yield `(G, -s² / G, dh)`. -/
theorem aliasPalmer_eq_three_step_deformation {s G : ℂ} (hs : s ≠ 0) (hG : G ≠ 0) (dh : ℂ) :
    lorentzDeformPhi s⁻¹ (lopezRosPhi s⁻¹ G) = aliasPalmerPhi G ∧
      lorentzDeformPsi s⁻¹ (lopezRosPhi s⁻¹ G) = aliasPalmerPsi (s ^ 2) G ∧
      lorentzDeformDh s⁻¹ (associatedFamilyDh s dh) = aliasPalmerDh dh := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lorentzDeformPhi_def, lopezRosPhi_def, aliasPalmerPhi_def]; field_simp [hs]
  · rw [lorentzDeformPsi_def, lopezRosPhi_def, aliasPalmerPsi_def]; field_simp [hs, hG]
  · rw [lorentzDeformDh_def, associatedFamilyDh_def, aliasPalmerDh_def]; field_simp [hs]

end AliasPalmer

/-! ### 4. Stereographic Antipodality, Chordal Metric, and Algebraic Exclusions -/

section AlgebraicExclusions

/-- Two finite stereographic points `z, w ∈ ℂ` are antipodal on `S²` iff `z * conj w = -1`. -/
def IsStereographicAntipodal (z w : ℂ) : Prop := z * starRingEnd ℂ w = -1

lemma isStereographicAntipodal_def (z w : ℂ) :
    IsStereographicAntipodal z w = (z * starRingEnd ℂ w = -1) := rfl

@[simp, grind =] lemma isStereographicAntipodal_iff (z w : ℂ) :
    IsStereographicAntipodal z w ↔ z * starRingEnd ℂ w = -1 := Iff.rfl

lemma IsStereographicAntipodal.symm {z w : ℂ} (h : IsStereographicAntipodal z w) :
    IsStereographicAntipodal w z := by
  rw [isStereographicAntipodal_iff] at h ⊢
  simpa [map_mul, mul_comm] using congrArg (starRingEnd ℂ) h

lemma isStereographicAntipodal_one_neg_one : IsStereographicAntipodal 1 (-1) := by simp

lemma not_isStereographicAntipodal_zero_left (w : ℂ) : ¬ IsStereographicAntipodal 0 w := by simp

lemma not_isStereographicAntipodal_self (z : ℂ) : ¬ IsStereographicAntipodal z z := by
  intro h; rw [isStereographicAntipodal_iff] at h
  have hre := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add,
    Complex.neg_re, Complex.one_re] at hre
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

/-- Squared Euclidean (chordal) distance on `S²` under stereographic projection:
`d²(z, w) = 4 ‖z - w‖² / ((1 + ‖z‖²)(1 + ‖w‖²))`. -/
noncomputable def chordalDistSq (z w : ℂ) : ℝ := 4 * ‖z - w‖ ^ 2 / ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2))

lemma chordalDistSq_def (z w : ℂ) :
    chordalDistSq z w = 4 * ‖z - w‖ ^ 2 / ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := rfl

theorem chordalDistSq_nonneg (z w : ℂ) : 0 ≤ chordalDistSq z w := by rw [chordalDistSq]; positivity

theorem chordalDistSq_symm (z w : ℂ) : chordalDistSq z w = chordalDistSq w z := by
  rw [chordalDistSq, chordalDistSq, norm_sub_rev, mul_comm (1 + ‖z‖ ^ 2)]

@[simp] lemma chordalDistSq_self (z : ℂ) : chordalDistSq z z = 0 := by simp [chordalDistSq]

theorem chordalDistSq_pos_iff (z w : ℂ) : 0 < chordalDistSq z w ↔ z ≠ w := by
  have hden : 0 < (1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2) := by positivity
  rw [chordalDistSq, div_pos_iff_of_pos_right hden]
  exact ⟨fun h hzw ↦ by subst hzw; simp at h,
    fun h ↦ mul_pos (by norm_num) (sq_pos_of_pos (norm_sub_pos_iff.mpr h))⟩

private lemma chordal_lagrange_identity (z w : ℂ) :
    (1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2) - ‖z - w‖ ^ 2 = ‖1 + z * starRingEnd ℂ w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im]
  ring

theorem chordalDistSq_le_four (z w : ℂ) : chordalDistSq z w ≤ 4 := by
  have hden : 0 < (1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2) := by positivity
  rw [chordalDistSq, div_le_iff₀ hden]
  nlinarith [chordal_lagrange_identity z w, sq_nonneg ‖1 + z * starRingEnd ℂ w‖]

/-- Chordal distance squared achieves its maximum `4` iff `z` and `w` are antipodal. -/
theorem chordalDistSq_eq_four_iff (z w : ℂ) :
    chordalDistSq z w = 4 ↔ IsStereographicAntipodal z w := by
  have hden : 0 < (1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2) := by positivity
  rw [chordalDistSq, div_eq_iff hden.ne', isStereographicAntipodal_iff]
  have hid := chordal_lagrange_identity z w
  constructor
  · intro h
    have h0 : ‖1 + z * starRingEnd ℂ w‖ = 0 := by nlinarith [sq_nonneg ‖1 + z * starRingEnd ℂ w‖]
    linear_combination norm_eq_zero.mp h0
  · intro h; rw [h, add_neg_cancel, norm_zero, zero_pow two_ne_zero] at hid; linarith

theorem chordalDistSq_eq_four_of_isStereographicAntipodal {z w : ℂ}
    (h : IsStereographicAntipodal z w) : chordalDistSq z w = 4 :=
  (chordalDistSq_eq_four_iff z w).mpr h

/-- Gauge regularity fails whenever `φ` and `ψ` share a common zero `(0, 0)` or common pole
`(∞, ∞)`. -/
theorem not_isRegularGauge_of_common_zero_or_pole {M : Type*} {D : WeierstrassDivisor M} {p : M}
    (h : (D.φVal p = (0 : ℂ) ∧ D.ψVal p = (0 : ℂ)) ∨ (D.φVal p = ∞ ∧ D.ψVal p = ∞)) :
    ¬ D.IsRegularGauge p := by
  rw [WeierstrassDivisor.isRegularGauge_iff, not_not]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

section OddInvolution
variable {α E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Any odd map `f ∘ ι = -f` into a real vector space vanishes at every fixed point of `ι`. -/
theorem map_fixed_point_eq_zero_of_odd_involution {ι : α → α} {f : α → E}
    (hodd : ∀ x, f (ι x) = -f x) {p : α} (hfix : ι p = p) : f p = 0 := by
  have h1 : f p = -f p := by simpa [hfix] using hodd p
  have h2 : (2 : ℝ) • f p = 0 := by rw [two_smul, ← sub_neg_eq_add]; exact sub_eq_zero.mpr h1
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- An odd map `f ∘ ι = -f` with two distinct fixed points of `ι` cannot be injective. -/
theorem not_injective_of_odd_involution_fixed_points {ι : α → α} {f : α → E}
    (hodd : ∀ x, f (ι x) = -f x) {p₁ p₂ : α} (hfix₁ : ι p₁ = p₁) (hfix₂ : ι p₂ = p₂)
    (hne : p₁ ≠ p₂) : ¬ Function.Injective f := fun hinj ↦
  hne (hinj ((map_fixed_point_eq_zero_of_odd_involution hodd hfix₁).trans
    (map_fixed_point_eq_zero_of_odd_involution hodd hfix₂).symm))

/-- Three fixed points of an odd involution all lie in the zero fiber `f ⁻¹' {0}`. -/
theorem three_fixed_points_mem_fiber_zero_of_odd_involution {ι : α → α} {f : α → E}
    (hodd : ∀ x, f (ι x) = -f x) {p₁ p₂ p₃ : α}
    (hfix₁ : ι p₁ = p₁) (hfix₂ : ι p₂ = p₂) (hfix₃ : ι p₃ = p₃) :
    p₁ ∈ f ⁻¹' {0} ∧ p₂ ∈ f ⁻¹' {0} ∧ p₃ ∈ f ⁻¹' {0} :=
  ⟨map_fixed_point_eq_zero_of_odd_involution hodd hfix₁,
   map_fixed_point_eq_zero_of_odd_involution hodd hfix₂,
   map_fixed_point_eq_zero_of_odd_involution hodd hfix₃⟩

/-- Every finite set `s` of fixed points of an odd involution lies entirely in the zero fiber. -/
theorem card_filter_eq_zero_of_odd_involution [DecidableEq E] {ι : α → α} {f : α → E}
    (hodd : ∀ x, f (ι x) = -f x) {s : Finset α} (hfix : ∀ p ∈ s, ι p = p) :
    (s.filter fun p ↦ f p = 0).card = s.card := by
  rw [Finset.filter_true_of_mem fun p hp ↦ map_fixed_point_eq_zero_of_odd_involution hodd
    (hfix p hp)]
end OddInvolution

end AlgebraicExclusions

/-! ### 5. Non-Vacuity and Separation Witnesses on Nontrivial Carriers -/

section Witnesses

/-- Positive and negative causal witnesses on `Fin 4 → ℝ`. -/
theorem exists_causal_witnesses_minkowski31 :
    (∃ u : Fin 4 → ℝ, IsSpacelike31 u) ∧ (∃ u : Fin 4 → ℝ, ¬ IsSpacelike31 u) ∧
    (∃ u : Fin 4 → ℝ, IsTimelike31 u) ∧ (∃ u : Fin 4 → ℝ, ¬ IsTimelike31 u) ∧
    (∃ u : Fin 4 → ℝ, IsLightlike31 u) ∧ (∃ u : Fin 4 → ℝ, ¬ IsLightlike31 u) :=
  ⟨⟨![1, 0, 0, 0], by simp⟩, ⟨![0, 0, 0, 1], by simp⟩, ⟨![0, 0, 0, 1], by simp⟩,
   ⟨![1, 0, 0, 0], by simp⟩, ⟨nullVecPlus, isLightlike31_nullVecPlus⟩,
   ⟨![1, 0, 0, 0], fun h ↦ by simp at h⟩⟩

/-- Positive and negative witnesses for `IsLorentz31Transformation`, `IsLorentz31Isometry`, and
`IsBlockO2O11` on `Fin 4 → ℝ`. -/
theorem exists_lorentz31_and_blockO2O11_witnesses :
    (∃ L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ), IsLorentz31Transformation L) ∧
    (∃ L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ), ¬ IsLorentz31Transformation L) ∧
    (∃ f : (Fin 4 → ℝ) → (Fin 4 → ℝ), IsLorentz31Isometry f) ∧
    (∃ f : (Fin 4 → ℝ) → (Fin 4 → ℝ), ¬ IsLorentz31Isometry f) ∧
    (∃ L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ), IsBlockO2O11 L) ∧
    (∃ L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ), ¬ IsBlockO2O11 L) := by
  refine ⟨⟨LinearMap.id, isLorentz31Transformation_id⟩,
    ⟨0, fun h ↦ by have h0 := h ![1, 0, 0, 0] ![1, 0, 0, 0]; simp at h0⟩,
    ⟨id, isLorentz31Isometry_id⟩, ⟨fun _ ↦ 0, ?_⟩,
    ⟨blockO2O11RotBoost 0 1 1 1, isBlockO2O11_blockO2O11RotBoost one_ne_zero (by norm_num)
      (by norm_num)⟩,
    ⟨0, fun h ↦ by have h0 := h.1 ![1, 0, 0, 0] ![1, 0, 0, 0]; simp at h0⟩⟩
  rintro ⟨L, b, hL, hf⟩
  have h1 := hL.injective (add_right_cancel ((hf ![1, 0, 0, 0]).symm.trans (hf 0)))
  have : (1 : ℝ) = 0 := congrFun h1 0; norm_num at this

/-- Positive and negative witnesses for `ContainedInAffine3Subspace` and
`IsFullyImmersedInMinkowski31`. -/
theorem exists_affine3Subspace_and_fullyImmersed :
    (∃ X : Fin 2 → Fin 4 → ℝ, ContainedInAffine3Subspace X) ∧
      (∃ X : (Fin 4 → ℝ) → (Fin 4 → ℝ), IsFullyImmersedInMinkowski31 X) := by
  refine ⟨⟨fun _ ↦ 0, ![0, 0, 0, 1], 0, fun h ↦ by have := congrFun h 3; norm_num at this,
      fun _ ↦ by simp⟩, ⟨id, ?_⟩⟩
  rintro ⟨n, c, hne, h⟩
  have hc : c = 0 := by simpa using (h 0).symm
  have hzero : ∀ v, signedInner minkowski31Sign n v = 0 := fun v ↦ by
    change minkowski31Inner n v = 0; simpa [hc] using h v
  exact hne (eq_zero_of_forall_signedInner isCausalSignVec_minkowski31Sign hzero)

/-- Positive and negative witnesses for all divisor and period predicates on `Fin 2`. -/
theorem exists_weierstrassDivisor_and_periods_witnesses :
    (∃ D : WeierstrassDivisor (Fin 2),
      D.IsRegularGauge 0 ∧ D.MatchesPoleOrder 0 ∧ D.AreFourFormsHolomorphic 0 ∧
      D.HaveNoCommonZero 0 ∧ D.IsRegularEnd 0 ∧
      ¬ D.IsRegularGauge 1 ∧ ¬ D.MatchesPoleOrder 1 ∧ D.IsSingularEnd 1) ∧
    (∃ P : WeierstrassPeriods (Fin 2), P.SatisfiesPeriodCond) ∧
    (∃ P : WeierstrassPeriods (Fin 2), ¬ P.SatisfiesHorizontalPeriod) ∧
    (∃ P : WeierstrassPeriods (Fin 2), ¬ P.SatisfiesVerticalPeriod) := by
  let D : WeierstrassDivisor (Fin 2) :=
    ⟨![((0 : ℂ) : OnePoint ℂ), ∞], ![∞, ∞], ![1, 0], ![-1, 0], ![1, 1]⟩
  have hM0 : D.MatchesPoleOrder 0 := by
    simp [D, WeierstrassDivisor.poleOrdPhi_def, WeierstrassDivisor.poleOrdPsi_def]
  have hHF := (D.areFourFormsHolomorphic_and_haveNoCommonZero_iff 0).mpr hM0
  refine ⟨⟨D, by simp [D], hM0, hHF.1, hHF.2, by simp [D], by simp [D],
      by simp [D, WeierstrassDivisor.poleOrdPhi_def, WeierstrassDivisor.poleOrdPsi_def],
      by simp [D]⟩,
    ⟨⟨0, 0, 0, 0⟩, fun _ ↦ by simp, fun _ ↦ by simp⟩,
    ⟨⟨fun _ ↦ 1, 0, 0, 0⟩, fun h ↦ by have := h 0; norm_num at this⟩,
    ⟨⟨0, 0, fun _ ↦ 1, 0⟩, fun h ↦ by have := (h 0).1; norm_num at this⟩⟩

/-- Positive and negative witnesses for `IsAlgebraicStationarySurface` on `Fin 5` (modeling the
genus-1, one-end, total curvature `-8π` Case 1 divisor). -/
theorem exists_algebraicStationarySurface_and_nonexample :
    (∃ S : AlgebraicStationaryDivisor (Fin 5), S.IsAlgebraicStationarySurface) ∧
      (∃ S : AlgebraicStationaryDivisor (Fin 5), ¬ S.IsAlgebraicStationarySurface) := by
  let D : WeierstrassDivisor (Fin 5) :=
    { φVal := ![((0 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), ∞, ∞, ((1 : ℂ) : OnePoint ℂ)]
      ψVal := ![∞, ((1 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), ∞]
      ordPhi := ![1, 1, -1, -1, 0], ordPsi := ![-1, 0, 1, 1, -1], ordDh := ![-3, 0, 1, 1, 1] }
  refine ⟨⟨⟨1, {1, 2, 3, 4}, {0}, D⟩, ?_⟩,
    ⟨⟨1, {1, 2, 3, 4}, {0}, { D with ordDh := ![-3, 1, 1, 1, 1] }⟩, fun h ↦ ?_⟩⟩
  · refine ⟨by decide, ?_, ?_, by decide, by decide⟩
    · intro p hp
      fin_cases p <;> simp at hp <;>
        simp [D, WeierstrassDivisor.poleOrdPhi_def, WeierstrassDivisor.poleOrdPsi_def,
          OnePoint.coe_ne_infty, OnePoint.infty_ne_coe]
    · intro p hp; have hp0 : p = 0 := Finset.mem_singleton.mp hp; subst hp0; simp [D]
  · have h1 := (h.2.1 1 (by decide)).2
    simp [D, WeierstrassDivisor.poleOrdPhi_def, WeierstrassDivisor.poleOrdPsi_def] at h1

/-- Active witnesses for regular and singular Lorentz deformations and odd-involution triple
self-intersections on `Fin 5 → (Fin 4 → ℝ)`. -/
theorem exists_lorentzDeform_and_odd_involution_witnesses :
    (∃ ζ G : ℂ, ζ ≠ 0 ∧ G ≠ 0 ∧ lorentzDeformPhi ζ G ≠ conj (lorentzDeformPsi ζ G)) ∧
    (∃ ζ G : ℂ, ζ ≠ 0 ∧ G ≠ 0 ∧ lorentzDeformPhi ζ G = conj (lorentzDeformPsi ζ G)) ∧
    (∃ (ι : Fin 5 → Fin 5) (f : Fin 5 → Fin 4 → ℝ),
      (∀ x, f (ι x) = -f x) ∧
      ({0, 1, 2} : Finset (Fin 5)).filter (fun p ↦ f p = 0) = {0, 1, 2} ∧
      ¬ Function.Injective f) := by
  let ι : Fin 5 → Fin 5 := ![0, 1, 2, 4, 3]
  let f : Fin 5 → Fin 4 → ℝ := ![0, 0, 0, ![1, 0, 0, 0], ![-1, 0, 0, 0]]
  have hodd : ∀ x, f (ι x) = -f x := fun x ↦ by
    fin_cases x <;> ext i <;> fin_cases i <;> simp [ι, f]
  refine ⟨⟨1 + I, 1, by simp [Complex.ext_iff], one_ne_zero,
      lorentzDeformPhi_ne_conj_lorentzDeformPsi (by simp) one_ne_zero⟩,
    ⟨I, 1, Complex.I_ne_zero, one_ne_zero,
      (lorentzDeformPhi_eq_conj_lorentzDeformPsi_iff Complex.I_ne_zero one_ne_zero).mpr
        ⟨by simp, by simp⟩⟩,
    ⟨ι, f, hodd, Finset.filter_true_of_mem fun p hp ↦
      map_fixed_point_eq_zero_of_odd_involution hodd (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> rfl),
      not_injective_of_odd_involution_fixed_points hodd (p₁ := 0) (p₂ := 1) rfl rfl (by decide)⟩⟩

end Witnesses

end PseudoEuclidean
