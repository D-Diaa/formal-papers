module

public import PaperLib.Analysis.FractionalSobolev.Embedding

/-!
# Fractional Gagliardo–Nirenberg Interpolation

For a nontrivial finite-dimensional real inner product space `E` of dimension
`N = Module.finrank ℝ E` equipped with Lebesgue measure, fractional order `σ > 0`, and Lebesgue
exponent `q`, this module establishes the unweighted fractional Gagliardo–Nirenberg interpolation
inequality on `PaperLib.RealFracSobolev E σ`:

1. **Scaling interpolation exponent (`fracGNExp`)**:
   `fracGNExp E σ q = (N / σ) * (1 / 2 - 1 / q)` satisfies `fracGNExp E σ 2 = 0`,
   `fracGNExp E σ (critExp E σ) = 1` when `2 * σ < N`, `fracGNExp E σ q < 1` when `N ≤ 2 * σ`
   (`0 < q`), and the admissibility equivalence
   `fracGNExp E σ q ∈ Set.Icc 0 1 ↔ 2 ≤ q ∧ (2 * σ < N → q ≤ critExp E σ)`.
2. **Fractional Gagliardo–Nirenberg interpolation inequality**:
   for `0 < σ`, `2 ≤ q`, and `2 * σ < N → q ≤ critExp E σ` (equivalently
   `0 < q` and `fracGNExp E σ q ∈ Set.Icc 0 1`), every `y : RealFracSobolev E σ` belongs to
   `L^q(E)` and satisfies
   `(eLpNorm y.toLp (ENNReal.ofReal q) volume).toReal ≤`
   `C * (Real.sqrt y.fracSeminormSq) ^ θ * ‖y.toLp‖ ^ (1 - θ)`
   with `θ = fracGNExp E σ q` (together with the `‖y.weightedFourier‖` formulation).
   - For `2 * σ < N`, the bound follows by interpolating `L²` and `L^{2^*_σ}` via
     `RealFracSobolev.eLpNorm_interp_le` and
     `RealFracSobolev.exists_eLpNorm_critExp_le_fracSeminormSq`.
   - For `N ≤ 2 * σ` and `2 < q`, applying
     `RealFracSobolev.exists_eLpNorm_le_mul_norm_of_finrank_le` to spatial dilations
     `RealFracSobolev.dilate` optimizes the dilation parameter at
     `r = (‖y.toLp‖ / Real.sqrt y.fracSeminormSq) ^ (1 / σ)` (and sends `r → ∞` when
     `y.fracSeminormSq = 0`).
3. **Non-vacuity and sharpness witnesses**:
   a nontrivial element `y : RealFracSobolev (EuclideanSpace ℝ (Fin 1)) 1` with strictly positive
   seminorm, `L²` norm, and `L⁴` norm (`exists_gagliardoNirenberg_witness`), together with failure
   of `fracGNExp E σ q ∈ Set.Icc 0 1` for `1 < q < 2` and for `critExp E σ < q` when `2 * σ < N`.

## Main declarations

* `TauCeti.RealFracSobolev.fracGNExp`, `TauCeti.RealFracSobolev.fracGNExp_def`,
  `TauCeti.RealFracSobolev.fracGNExp_two`, `TauCeti.RealFracSobolev.fracGNExp_nonneg`,
  `TauCeti.RealFracSobolev.fracGNExp_pos`, `TauCeti.RealFracSobolev.fracGNExp_critExp`,
  `TauCeti.RealFracSobolev.fracGNExp_lt_one_of_finrank_le`,
  `TauCeti.RealFracSobolev.fracGNExp_mem_Icc_iff`:
  fractional Gagliardo–Nirenberg scaling exponent and admissibility interval characterization.
* `TauCeti.RealFracSobolev.exists_eLpNorm_le_fracSeminormSq_rpow_mul_toLp`,
  `TauCeti.RealFracSobolev.exists_eLpNorm_le_weightedFourier_rpow_mul_toLp`,
  `TauCeti.RealFracSobolev.exists_eLpNorm_le_fracSeminormSq_rpow_mul_toLp_of_mem_Icc`:
  unweighted fractional Gagliardo–Nirenberg interpolation inequalities on `RealFracSobolev E σ`.
* `TauCeti.RealFracSobolev.exists_gagliardoNirenberg_witness`,
  `TauCeti.RealFracSobolev.not_fracGNExp_mem_Icc_of_lt_two`,
  `TauCeti.RealFracSobolev.not_fracGNExp_mem_Icc_of_critExp_lt`:
  concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` and exponent-sharpness bounds.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Fractional Gagliardo–Nirenberg Interpolation Exponent -/

section Exponent

variable (E : Type*) [AddCommGroup E] [Module ℝ E]

/-- The unweighted fractional Gagliardo–Nirenberg scaling exponent
`θ = (Module.finrank ℝ E / σ) * (1 / 2 - 1 / q)`. Meaningful for `0 < σ` and `0 < q`. -/
def fracGNExp (σ q : ℝ) : ℝ :=
  (Module.finrank ℝ E : ℝ) / σ * (1 / 2 - 1 / q)

/-- Definitional formula for `RealFracSobolev.fracGNExp`. -/
theorem fracGNExp_def (σ q : ℝ) :
    fracGNExp E σ q = (Module.finrank ℝ E : ℝ) / σ * (1 / 2 - 1 / q) := by rfl

variable {E}

/-- At `q = 2`, the Gagliardo–Nirenberg interpolation exponent vanishes. -/
@[simp, grind =]
theorem fracGNExp_two (σ : ℝ) : fracGNExp E σ 2 = 0 := by
  rw [fracGNExp_def, sub_self, mul_zero]

/-- For `0 < σ` and `2 ≤ q`, `fracGNExp E σ q` is nonnegative. -/
theorem fracGNExp_nonneg {σ q : ℝ} (hσ : 0 < σ) (hq2 : 2 ≤ q) :
    0 ≤ fracGNExp E σ q := by
  rw [fracGNExp_def]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hσ.le)
    (sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_two hq2))

/-- On a nontrivial finite-dimensional space, `fracGNExp E σ q` is strictly positive for `0 < σ`
and `2 < q`. -/
theorem fracGNExp_pos [Nontrivial E] [FiniteDimensional ℝ E] {σ q : ℝ}
    (hσ : 0 < σ) (hq2 : 2 < q) :
    0 < fracGNExp E σ q := by
  have hN_pos : (0 : ℝ) < Module.finrank ℝ E :=
    Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))
  rw [fracGNExp_def]
  exact mul_pos (div_pos hN_pos hσ) (sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_two hq2))

/-- In the critical/supercritical regime `dim E ≤ 2 * σ`, `fracGNExp E σ q < 1` for every
`0 < σ` and `0 < q`. -/
theorem fracGNExp_lt_one_of_finrank_le {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q)
    (hN : (Module.finrank ℝ E : ℝ) ≤ 2 * σ) :
    fracGNExp E σ q < 1 := by
  rw [fracGNExp_def]
  rcases le_or_gt q 2 with hq2 | hq2
  · have hnonpos : 1 / 2 - 1 / q ≤ 0 := sub_nonpos.mpr (one_div_le_one_div_of_le hq hq2)
    have hle : (Module.finrank ℝ E : ℝ) / σ * (1 / 2 - 1 / q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Nat.cast_nonneg _) hσ.le) hnonpos
    linarith
  · have hdiv_le : (Module.finrank ℝ E : ℝ) / σ ≤ 2 := (div_le_iff₀ hσ).mpr (by linarith)
    have hdiff_pos : 0 < 1 / 2 - 1 / q := sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_two hq2)
    have h1 : (Module.finrank ℝ E : ℝ) / σ * (1 / 2 - 1 / q) ≤ 2 * (1 / 2 - 1 / q) :=
      mul_le_mul_of_nonneg_right hdiv_le hdiff_pos.le
    have h2 : 2 * (1 / 2 - 1 / q) = 1 - 2 / q := by ring
    have hpos_div : 0 < 2 / q := div_pos zero_lt_two hq
    linarith

/-- Sharpness witness for the lower endpoint: for `0 < σ` and `1 < q < 2` on a nontrivial
finite-dimensional space, `fracGNExp E σ q ∉ Set.Icc 0 1`. -/
theorem not_fracGNExp_mem_Icc_of_lt_two [Nontrivial E] [FiniteDimensional ℝ E] {σ q : ℝ}
    (hσ : 0 < σ) (hq1 : 1 < q) (hq2 : q < 2) :
    fracGNExp E σ q ∉ Set.Icc 0 1 := by
  have hN_pos : (0 : ℝ) < Module.finrank ℝ E :=
    Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  have hneg : fracGNExp E σ q < 0 := by
    rw [fracGNExp_def]
    exact mul_neg_of_pos_of_neg (div_pos hN_pos hσ)
      (sub_neg.mpr (one_div_lt_one_div_of_lt hq_pos hq2))
  exact fun hmem ↦ hneg.not_ge hmem.1

end Exponent

section ExponentNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At the critical Sobolev exponent `q = critExp E σ` (`0 < σ`, `2 * σ < dim E`),
`fracGNExp E σ (critExp E σ) = 1`. -/
theorem fracGNExp_critExp {σ : ℝ} (hσ : 0 < σ) (hN : 2 * σ < Module.finrank ℝ E) :
    fracGNExp E σ (critExp E σ) = 1 := by
  have hN_pos : (0 : ℝ) < Module.finrank ℝ E := by linarith
  rw [fracGNExp_def, one_div, one_div, inv_critExp hσ hN]
  field_simp [hσ.ne', hN_pos.ne']
  ring

/-- Characterization of the admissible Gagliardo–Nirenberg exponent range `fracGNExp E σ q ∈ [0, 1]`
for `0 < σ` and `0 < q`: `2 ≤ q` and, in the subcritical dimension regime `2 * σ < dim E`,
`q ≤ critExp E σ`. -/
theorem fracGNExp_mem_Icc_iff [FiniteDimensional ℝ E] [Nontrivial E] {σ q : ℝ}
    (hσ : 0 < σ) (hq : 0 < q) :
    fracGNExp E σ q ∈ Set.Icc 0 1 ↔
      2 ≤ q ∧ (2 * σ < Module.finrank ℝ E → q ≤ critExp E σ) := by
  have hN_pos : (0 : ℝ) < Module.finrank ℝ E :=
    Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))
  have hdiv_pos : 0 < (Module.finrank ℝ E : ℝ) / σ := div_pos hN_pos hσ
  have hge0_iff : 0 ≤ fracGNExp E σ q ↔ 2 ≤ q := by
    rw [fracGNExp_def, mul_nonneg_iff_of_pos_left hdiv_pos, sub_nonneg,
      one_div_le_one_div hq zero_lt_two]
  constructor
  · rintro ⟨h0, h1⟩
    have hq2 : 2 ≤ q := hge0_iff.mp h0
    refine ⟨hq2, fun hN ↦ ?_⟩
    have hcrit_pos : 0 < critExp E σ := critExp_pos hσ hN
    rw [fracGNExp_def, mul_comm] at h1
    have hsub_le := (le_div_iff₀ hdiv_pos).mpr h1
    simp only [one_div, inv_div] at hsub_le
    have hinv_le : (critExp E σ)⁻¹ ≤ q⁻¹ := by
      rw [inv_critExp hσ hN]
      linarith
    exact (inv_le_inv₀ hcrit_pos hq).mp hinv_le
  · rintro ⟨hq2, hqc⟩
    refine ⟨hge0_iff.mpr hq2, ?_⟩
    by_cases hN : 2 * σ < Module.finrank ℝ E
    · have hqr : q ≤ critExp E σ := hqc hN
      have hinv_le : (critExp E σ)⁻¹ ≤ q⁻¹ := inv_anti₀ hq hqr
      rw [fracGNExp_def, one_div, one_div]
      have hdiff_le : (2 : ℝ)⁻¹ - q⁻¹ ≤ σ / (Module.finrank ℝ E : ℝ) := by
        rw [inv_critExp hσ hN] at hinv_le
        linarith
      calc (Module.finrank ℝ E : ℝ) / σ * ((2 : ℝ)⁻¹ - q⁻¹)
          ≤ (Module.finrank ℝ E : ℝ) / σ * (σ / (Module.finrank ℝ E : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiff_le hdiv_pos.le
        _ = 1 := by field_simp [hσ.ne', hN_pos.ne']
    · exact (fracGNExp_lt_one_of_finrank_le hσ hq (not_lt.mp hN)).le

/-- Sharpness witness for the upper endpoint: when `0 < σ`, `2 * σ < dim E`, and
`critExp E σ < q`, `fracGNExp E σ q ∉ Set.Icc 0 1`. -/
theorem not_fracGNExp_mem_Icc_of_critExp_lt {σ q : ℝ} (hσ : 0 < σ)
    (hN : 2 * σ < Module.finrank ℝ E) (hq : critExp E σ < q) :
    fracGNExp E σ q ∉ Set.Icc 0 1 := by
  have hN_pos : (0 : ℝ) < Module.finrank ℝ E := by linarith
  have hcrit_pos : 0 < critExp E σ := critExp_pos hσ hN
  have hq_pos : 0 < q := hcrit_pos.trans hq
  have hgt1 : 1 < fracGNExp E σ q := by
    rw [← fracGNExp_critExp hσ hN, fracGNExp_def, fracGNExp_def]
    refine mul_lt_mul_of_pos_left ?_ (div_pos hN_pos hσ)
    exact sub_lt_sub_left (one_div_lt_one_div_of_lt hcrit_pos hq) _
  exact fun hmem ↦ hgt1.not_ge hmem.2

end ExponentNormed

/-! ### 2. Unweighted Fractional Gagliardo–Nirenberg Interpolation Inequalities -/

section GagliardoNirenberg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem sqrt_rpow_eq {r t : ℝ} (hr : 0 ≤ r) :
    Real.sqrt (r ^ t) = r ^ (t / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr, one_div, ← div_eq_mul_inv]

/-- Subcritical/critical branch (`2 * σ < dim E`): interpolate between `L²` and `L^{2^*_σ}` and
apply the homogeneous critical fractional Sobolev inequality. -/
private theorem exists_eLpNorm_le_fracSeminormSq_of_lt_finrank {σ q : ℝ} (hσ : 0 < σ)
    (hN : 2 * σ < Module.finrank ℝ E) (hq2 : 2 ≤ q) (hqr : q ≤ critExp E σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : RealFracSobolev E σ,
      MemLp y.toLp (ENNReal.ofReal q) (volume : Measure E) ∧
        (eLpNorm y.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal ≤
          C * (Real.sqrt y.fracSeminormSq) ^ (fracGNExp E σ q) *
            ‖y.toLp‖ ^ (1 - fracGNExp E σ q) := by
  have hN_pos : (0 : ℝ) < Module.finrank ℝ E := by linarith
  have hr2 : 2 < critExp E σ := two_lt_critExp hσ hN
  obtain ⟨S, hS_pos, hS⟩ := exists_eLpNorm_critExp_le_fracSeminormSq (E := E) hσ hN
  set θ : ℝ := (q⁻¹ - (critExp E σ)⁻¹) / ((2 : ℝ)⁻¹ - (critExp E σ)⁻¹)
  have h1mθ : 1 - θ = fracGNExp E σ q := by
    have hden : (2 : ℝ)⁻¹ - (critExp E σ)⁻¹ = σ / (Module.finrank ℝ E : ℝ) := by
      rw [inv_critExp hσ hN]; ring
    dsimp only [θ]
    rw [hden, inv_critExp hσ hN, fracGNExp_def]
    field_simp [hσ.ne', hN_pos.ne']
    ring
  have hθ_eq : θ = 1 - fracGNExp E σ q := by linarith
  refine ⟨Real.sqrt S ^ fracGNExp E σ q, Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hS_pos) _,
    fun y ↦ ?_⟩
  refine ⟨memLp_of_le_critExp hσ hN hq2 hqr y, ?_⟩
  obtain ⟨hθ0, hθ1, -, hinterp⟩ := eLpNorm_interp_le (f := (y.toLp : E → ℝ)) (μ := volume)
    hq2 hqr hr2
  have h1mθ_nn : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  rw [← critExpENN_def] at hinterp
  have hrhs_ne :
      eLpNorm y.toLp 2 volume ^ θ * eLpNorm y.toLp (critExpENN E σ) volume ^ (1 - θ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hθ0 (Lp.eLpNorm_ne_top y.toLp))
      (ENNReal.rpow_ne_top_of_nonneg h1mθ_nn (memLp_critExp hσ hN y).eLpNorm_ne_top)
  have hreal := ENNReal.toReal_mono hrhs_ne hinterp
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← Lp.norm_def] at hreal
  have hcrit_le : (eLpNorm y.toLp (critExpENN E σ) volume).toReal ≤
      Real.sqrt S * Real.sqrt y.fracSeminormSq := by
    calc (eLpNorm y.toLp (critExpENN E σ) volume).toReal
        = Real.sqrt ((eLpNorm y.toLp (critExpENN E σ) volume).toReal ^ 2) :=
          (Real.sqrt_sq ENNReal.toReal_nonneg).symm
      _ ≤ Real.sqrt (S * y.fracSeminormSq) := Real.sqrt_le_sqrt (hS y)
      _ = Real.sqrt S * Real.sqrt y.fracSeminormSq := Real.sqrt_mul hS_pos.le _
  have hrpow_le : (eLpNorm y.toLp (critExpENN E σ) volume).toReal ^ (1 - θ) ≤
      (Real.sqrt S * Real.sqrt y.fracSeminormSq) ^ (1 - θ) :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg hcrit_le h1mθ_nn
  calc (eLpNorm y.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal
      ≤ ‖y.toLp‖ ^ θ * (eLpNorm y.toLp (critExpENN E σ) volume).toReal ^ (1 - θ) := hreal
    _ ≤ ‖y.toLp‖ ^ θ * (Real.sqrt S * Real.sqrt y.fracSeminormSq) ^ (1 - θ) :=
        mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg (norm_nonneg _) θ)
    _ = (Real.sqrt S ^ (1 - θ) * Real.sqrt y.fracSeminormSq ^ (1 - θ)) * ‖y.toLp‖ ^ θ := by
        rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]; ring
    _ = Real.sqrt S ^ fracGNExp E σ q * Real.sqrt y.fracSeminormSq ^ fracGNExp E σ q *
          ‖y.toLp‖ ^ (1 - fracGNExp E σ q) := by
        rw [h1mθ, hθ_eq]

/-- Dilation identity for `(eLpNorm y.toLp (ENNReal.ofReal q) volume).toReal` in the
critical/supercritical regime (`dim E ≤ 2 * σ`). -/
private theorem eLpNorm_toReal_le_dilate_bound [Nontrivial E] {σ q C₀ : ℝ} (hσ : 0 < σ)
    (hq2 : 2 ≤ q) (hN_le : (Module.finrank ℝ E : ℝ) ≤ 2 * σ)
    (hC₀ : ∀ u : RealFracSobolev E σ,
      eLpNorm u.toLp (ENNReal.ofReal q) (volume : Measure E) ≤
        ENNReal.ofReal C₀ * ENNReal.ofReal ‖u‖)
    (hC₀_nn : 0 ≤ C₀) {r : ℝ} (hr : 0 < r) (y : RealFracSobolev E σ) :
    (eLpNorm y.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal ≤
      C₀ * r ^ ((Module.finrank ℝ E : ℝ) / q) *
        Real.sqrt (r ^ (2 * σ - (Module.finrank ℝ E : ℝ)) * y.fracSeminormSq +
          r ^ (-(Module.finrank ℝ E : ℝ)) * ‖y.toLp‖ ^ 2) := by
  have hq_pos : 0 < q := by linarith
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  set v : RealFracSobolev E σ := dilate hσ.le hr y
  have hmem : MemLp y.toLp (ENNReal.ofReal q) volume := memLp_of_finrank_le hN_le hq2 y
  have hv_le : (eLpNorm v.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal ≤ C₀ * ‖v‖ := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (hC₀ v)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀_nn,
      ENNReal.toReal_ofReal (norm_nonneg v)] at h
  have hv_lhs : (eLpNorm v.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal =
      r ^ (-(Module.finrank ℝ E : ℝ) / q) *
        (eLpNorm y.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal := by
    rw [eLpNorm_dilate hσ.le hr hq0 ENNReal.ofReal_ne_top y, ENNReal.toReal_ofReal hq_pos.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]
  have hv_norm : ‖v‖ = Real.sqrt (r ^ (2 * σ - (Module.finrank ℝ E : ℝ)) * y.fracSeminormSq +
      r ^ (-(Module.finrank ℝ E : ℝ)) * ‖y.toLp‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg v), norm_sq_eq v, fracSeminormSq_dilate hσ.le hr y,
      norm_toLp_dilate_sq hσ.le hr y]
  rw [hv_lhs, hv_norm] at hv_le
  have hrpos : 0 < r ^ ((Module.finrank ℝ E : ℝ) / q) := Real.rpow_pos_of_pos hr _
  have hmul := mul_le_mul_of_nonneg_left hv_le hrpos.le
  have hcancel : r ^ ((Module.finrank ℝ E : ℝ) / q) * r ^ (-(Module.finrank ℝ E : ℝ) / q) = 1 := by
    rw [← Real.rpow_add hr, show (Module.finrank ℝ E : ℝ) / q +
      -(Module.finrank ℝ E : ℝ) / q = 0 by ring, Real.rpow_zero]
  calc (eLpNorm y.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal
      = (r ^ ((Module.finrank ℝ E : ℝ) / q) * r ^ (-(Module.finrank ℝ E : ℝ) / q)) *
          (eLpNorm y.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal := by
        rw [hcancel, one_mul]
    _ = r ^ ((Module.finrank ℝ E : ℝ) / q) *
          (r ^ (-(Module.finrank ℝ E : ℝ) / q) *
            (eLpNorm y.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal) := by ring
    _ ≤ r ^ ((Module.finrank ℝ E : ℝ) / q) *
          (C₀ * Real.sqrt (r ^ (2 * σ - (Module.finrank ℝ E : ℝ)) * y.fracSeminormSq +
            r ^ (-(Module.finrank ℝ E : ℝ)) * ‖y.toLp‖ ^ 2)) := hmul
    _ = C₀ * r ^ ((Module.finrank ℝ E : ℝ) / q) *
          Real.sqrt (r ^ (2 * σ - (Module.finrank ℝ E : ℝ)) * y.fracSeminormSq +
            r ^ (-(Module.finrank ℝ E : ℝ)) * ‖y.toLp‖ ^ 2) := by ring

/-- Critical/supercritical branch (`dim E ≤ 2 * σ`): combine
`exists_eLpNorm_le_mul_norm_of_finrank_le` with spatial dilation scaling. -/
private theorem exists_eLpNorm_le_fracSeminormSq_of_finrank_le [Nontrivial E] {σ q : ℝ}
    (hσ : 0 < σ) (hq2 : 2 ≤ q) (hN_le : (Module.finrank ℝ E : ℝ) ≤ 2 * σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : RealFracSobolev E σ,
      MemLp y.toLp (ENNReal.ofReal q) (volume : Measure E) ∧
        (eLpNorm y.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal ≤
          C * (Real.sqrt y.fracSeminormSq) ^ (fracGNExp E σ q) *
            ‖y.toLp‖ ^ (1 - fracGNExp E σ q) := by
  rcases eq_or_lt_of_le hq2 with rfl | hq_gt2
  · refine ⟨1, zero_lt_one, fun y ↦ ?_⟩
    refine ⟨by simpa only [ENNReal.ofReal_ofNat] using Lp.memLp y.toLp, ?_⟩
    rw [fracGNExp_two, Real.rpow_zero, sub_zero, Real.rpow_one, one_mul, one_mul,
      ENNReal.ofReal_ofNat, ← Lp.norm_def]
  have hq_pos : 0 < q := by linarith
  have hN_pos : (0 : ℝ) < Module.finrank ℝ E :=
    Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_eLpNorm_le_mul_norm_of_finrank_le (E := E) hN_le hq2
  refine ⟨C₀ * Real.sqrt 2, by positivity, fun y ↦ ⟨memLp_of_finrank_le hN_le hq2 y, ?_⟩⟩
  rcases (fracSeminormSq_nonneg y).eq_or_lt with hy_semi | hy_semi_pos
  · have hy_zero_semi : y.fracSeminormSq = 0 := hy_semi.symm
    have hbound : ∀ r : ℝ, 0 < r →
        (eLpNorm y.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal ≤
          C₀ * ‖y.toLp‖ * r ^ ((Module.finrank ℝ E : ℝ) / q - (Module.finrank ℝ E : ℝ) / 2) :=
      fun r hr ↦ by
        have h1 := eLpNorm_toReal_le_dilate_bound hσ hq2 hN_le hC₀ hC₀_pos.le hr y
        rw [hy_zero_semi, mul_zero, zero_add] at h1
        have hsq : Real.sqrt (r ^ (-(Module.finrank ℝ E : ℝ)) * ‖y.toLp‖ ^ 2) =
            r ^ (-(Module.finrank ℝ E : ℝ) / 2) * ‖y.toLp‖ := by
          rw [Real.sqrt_mul (Real.rpow_nonneg hr.le _), Real.sqrt_sq (norm_nonneg _),
            sqrt_rpow_eq hr.le]
        rw [hsq] at h1
        refine h1.trans_eq ?_
        calc C₀ * r ^ ((Module.finrank ℝ E : ℝ) / q) *
              (r ^ (-(Module.finrank ℝ E : ℝ) / 2) * ‖y.toLp‖)
            = C₀ * ‖y.toLp‖ * (r ^ ((Module.finrank ℝ E : ℝ) / q) *
                r ^ (-(Module.finrank ℝ E : ℝ) / 2)) := by ring
          _ = C₀ * ‖y.toLp‖ *
                r ^ ((Module.finrank ℝ E : ℝ) / q - (Module.finrank ℝ E : ℝ) / 2) := by
              rw [← Real.rpow_add hr]; congr 2; ring
    have hexp_neg : (Module.finrank ℝ E : ℝ) / q - (Module.finrank ℝ E : ℝ) / 2 < 0 := by
      have hdiv_lt : (Module.finrank ℝ E : ℝ) / q < (Module.finrank ℝ E : ℝ) / 2 :=
        div_lt_div_of_pos_left hN_pos zero_lt_two hq_gt2
      linarith
    have htend : Tendsto (fun r : ℝ ↦
        C₀ * ‖y.toLp‖ * r ^ ((Module.finrank ℝ E : ℝ) / q - (Module.finrank ℝ E : ℝ) / 2))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (by linarith :
          0 < -((Module.finrank ℝ E : ℝ) / q - (Module.finrank ℝ E : ℝ) / 2))).const_mul
          (C₀ * ‖y.toLp‖) |>.congr fun r ↦ by
            congr 2; ring
    have hle0 : (eLpNorm y.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal ≤ 0 :=
      ge_of_tendsto htend (eventually_atTop.mpr ⟨1, fun r hr ↦ hbound r (by linarith)⟩)
    exact hle0.trans (by positivity)
  · rcases (norm_nonneg y.toLp).eq_or_lt with hy_norm | hy_norm_pos
    · have hy_lp0 : y.toLp = 0 := norm_eq_zero.mp hy_norm.symm
      rw [eLpNorm_congr_ae (hy_lp0 ▸ Lp.coeFn_zero ℝ 2 (volume : Measure E)), eLpNorm_zero,
        ENNReal.toReal_zero]
      positivity
    · set a : ℝ := ‖y.toLp‖
      set b : ℝ := Real.sqrt y.fracSeminormSq
      have hb_pos : 0 < b := Real.sqrt_pos.mpr hy_semi_pos
      set r : ℝ := (a / b) ^ (1 / σ)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hy_norm_pos hb_pos) _
      have hr2s : r ^ (2 * σ) * y.fracSeminormSq = a ^ 2 := by
        have hpow : r ^ (2 * σ) = (a / b) ^ (2 : ℝ) := by
          dsimp only [r]
          rw [← Real.rpow_mul (div_pos hy_norm_pos hb_pos).le]
          congr 1; field_simp [hσ.ne']
        rw [hpow, Real.rpow_two, div_pow, Real.sq_sqrt hy_semi_pos.le,
          div_mul_cancel₀ _ hy_semi_pos.ne']
      have hsum : r ^ (2 * σ - (Module.finrank ℝ E : ℝ)) * y.fracSeminormSq +
          r ^ (-(Module.finrank ℝ E : ℝ)) * a ^ 2 =
          2 * r ^ (-(Module.finrank ℝ E : ℝ)) * a ^ 2 := by
        have hsplit : r ^ (2 * σ - (Module.finrank ℝ E : ℝ)) =
            r ^ (-(Module.finrank ℝ E : ℝ)) * r ^ (2 * σ) := by
          rw [← Real.rpow_add hr_pos]; congr 1; ring
        rw [hsplit, mul_assoc, hr2s]; ring
      have hsqrt_eq : Real.sqrt (r ^ (2 * σ - (Module.finrank ℝ E : ℝ)) * y.fracSeminormSq +
          r ^ (-(Module.finrank ℝ E : ℝ)) * a ^ 2) =
          Real.sqrt 2 * r ^ (-(Module.finrank ℝ E : ℝ) / 2) * a := by
        rw [hsum, mul_assoc, Real.sqrt_mul zero_le_two,
          Real.sqrt_mul (Real.rpow_nonneg hr_pos.le _), Real.sqrt_sq hy_norm_pos.le,
          sqrt_rpow_eq hr_pos.le, mul_assoc]
      have hbound := eLpNorm_toReal_le_dilate_bound hσ hq2 hN_le hC₀ hC₀_pos.le hr_pos y
      change (eLpNorm y.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal ≤
        C₀ * r ^ ((Module.finrank ℝ E : ℝ) / q) *
          Real.sqrt (r ^ (2 * σ - (Module.finrank ℝ E : ℝ)) * y.fracSeminormSq +
            r ^ (-(Module.finrank ℝ E : ℝ)) * a ^ 2) at hbound
      rw [hsqrt_eq] at hbound
      have hexp : (1 / σ) * ((Module.finrank ℝ E : ℝ) / q - (Module.finrank ℝ E : ℝ) / 2) =
          -fracGNExp E σ q := by
        rw [fracGNExp_def]; ring
      have hrpow_r : r ^ ((Module.finrank ℝ E : ℝ) / q) * r ^ (-(Module.finrank ℝ E : ℝ) / 2) =
          b ^ fracGNExp E σ q * a ^ (-fracGNExp E σ q) := by
        rw [← Real.rpow_add hr_pos,
          show (Module.finrank ℝ E : ℝ) / q + -(Module.finrank ℝ E : ℝ) / 2 =
            (Module.finrank ℝ E : ℝ) / q - (Module.finrank ℝ E : ℝ) / 2 by ring]
        dsimp only [r]
        rw [← Real.rpow_mul (div_pos hy_norm_pos hb_pos).le, hexp,
          Real.rpow_neg (div_pos hy_norm_pos hb_pos).le, Real.div_rpow hy_norm_pos.le hb_pos.le,
          inv_div, div_eq_mul_inv, ← Real.rpow_neg hy_norm_pos.le, mul_comm]
      have ha_mul : a ^ (-fracGNExp E σ q) * a = a ^ (1 - fracGNExp E σ q) := by
        conv_lhs => rhs; rw [← Real.rpow_one a]
        rw [← Real.rpow_add hy_norm_pos]
        congr 1; ring
      refine hbound.trans_eq ?_
      calc C₀ * r ^ ((Module.finrank ℝ E : ℝ) / q) *
            (Real.sqrt 2 * r ^ (-(Module.finrank ℝ E : ℝ) / 2) * a)
          = (C₀ * Real.sqrt 2) *
              (r ^ ((Module.finrank ℝ E : ℝ) / q) * r ^ (-(Module.finrank ℝ E : ℝ) / 2)) * a := by
            ring
        _ = (C₀ * Real.sqrt 2) * (b ^ fracGNExp E σ q * a ^ (-fracGNExp E σ q)) * a := by
            rw [hrpow_r]
        _ = (C₀ * Real.sqrt 2) * b ^ fracGNExp E σ q * (a ^ (-fracGNExp E σ q) * a) := by ring
        _ = (C₀ * Real.sqrt 2) * b ^ fracGNExp E σ q * a ^ (1 - fracGNExp E σ q) := by
            rw [ha_mul]

/-- **Unweighted fractional Gagliardo–Nirenberg interpolation inequality**:
for any nontrivial finite-dimensional real inner product space `E`, `0 < σ`, `2 ≤ q`, and
`2 * σ < Module.finrank ℝ E → q ≤ critExp E σ`, there exists `C > 0` such that every
`y : RealFracSobolev E σ` satisfies `MemLp y.toLp (ENNReal.ofReal q) volume` and
`(eLpNorm y.toLp (ENNReal.ofReal q) volume).toReal ≤`
`C * (Real.sqrt y.fracSeminormSq) ^ θ * ‖y.toLp‖ ^ (1 - θ)`
with `θ = fracGNExp E σ q`. -/
theorem exists_eLpNorm_le_fracSeminormSq_rpow_mul_toLp [Nontrivial E] {σ q : ℝ}
    (hσ : 0 < σ) (hq2 : 2 ≤ q) (hqc : 2 * σ < Module.finrank ℝ E → q ≤ critExp E σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : RealFracSobolev E σ,
      MemLp y.toLp (ENNReal.ofReal q) (volume : Measure E) ∧
        (eLpNorm y.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal ≤
          C * (Real.sqrt y.fracSeminormSq) ^ (fracGNExp E σ q) *
            ‖y.toLp‖ ^ (1 - fracGNExp E σ q) := by
  by_cases hN : 2 * σ < Module.finrank ℝ E
  · exact exists_eLpNorm_le_fracSeminormSq_of_lt_finrank hσ hN hq2 (hqc hN)
  · exact exists_eLpNorm_le_fracSeminormSq_of_finrank_le hσ hq2 (not_lt.mp hN)

/-- **Weighted-Fourier formulation of the fractional Gagliardo–Nirenberg inequality**:
same bound with `Real.sqrt y.fracSeminormSq` replaced by `‖y.weightedFourier‖`. -/
theorem exists_eLpNorm_le_weightedFourier_rpow_mul_toLp [Nontrivial E] {σ q : ℝ}
    (hσ : 0 < σ) (hq2 : 2 ≤ q) (hqc : 2 * σ < Module.finrank ℝ E → q ≤ critExp E σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : RealFracSobolev E σ,
      MemLp y.toLp (ENNReal.ofReal q) (volume : Measure E) ∧
        (eLpNorm y.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal ≤
          C * ‖y.weightedFourier‖ ^ (fracGNExp E σ q) * ‖y.toLp‖ ^ (1 - fracGNExp E σ q) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_eLpNorm_le_fracSeminormSq_rpow_mul_toLp (E := E) hσ hq2 hqc
  refine ⟨C, hC_pos, fun y ↦ ?_⟩
  simpa only [fracSeminormSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using hC y

/-- **Admissible-exponent formulation of the fractional Gagliardo–Nirenberg inequality**:
for `0 < σ`, `0 < q`, and `fracGNExp E σ q ∈ Set.Icc 0 1`, every `y : RealFracSobolev E σ`
belongs to `L^q(E)` and satisfies the Gagliardo–Nirenberg interpolation estimate. -/
theorem exists_eLpNorm_le_fracSeminormSq_rpow_mul_toLp_of_mem_Icc [Nontrivial E] {σ q : ℝ}
    (hσ : 0 < σ) (hq : 0 < q) (hθ : fracGNExp E σ q ∈ Set.Icc 0 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : RealFracSobolev E σ,
      MemLp y.toLp (ENNReal.ofReal q) (volume : Measure E) ∧
        (eLpNorm y.toLp (ENNReal.ofReal q) (volume : Measure E)).toReal ≤
          C * (Real.sqrt y.fracSeminormSq) ^ (fracGNExp E σ q) *
            ‖y.toLp‖ ^ (1 - fracGNExp E σ q) := by
  obtain ⟨hq2, hqc⟩ := (fracGNExp_mem_Icc_iff (E := E) hσ hq).mp hθ
  exact exists_eLpNorm_le_fracSeminormSq_rpow_mul_toLp hσ hq2 hqc

end GagliardoNirenberg

/-! ### 3. Domain-Authentic Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 1)` -/

section Witnesses

/-- **Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 1)`**:
there exists a nontrivial `y : RealFracSobolev (EuclideanSpace ℝ (Fin 1)) 1` satisfying
`0 < y.fracSeminormSq`, `0 < ‖y.toLp‖`, and
`0 < (eLpNorm y.toLp (ENNReal.ofReal 4) volume).toReal`. -/
theorem exists_gagliardoNirenberg_witness :
    ∃ y : RealFracSobolev (EuclideanSpace ℝ (Fin 1)) 1,
      y ≠ 0 ∧ 0 < y.fracSeminormSq ∧ 0 < ‖y.toLp‖ ∧
        0 < (eLpNorm y.toLp (ENNReal.ofReal 4)
          (volume : Measure (EuclideanSpace ℝ (Fin 1)))).toReal := by
  obtain ⟨y, hy_ne, -, -, -⟩ :=
    exists_nonzero_supported_in_open (E := EuclideanSpace ℝ (Fin 1)) (s := 1)
      isOpen_univ ⟨0, trivial⟩
  have hy_lp_ne : y.toLp ≠ 0 := fun h0 ↦ hy_ne (toLp_injective (h0.trans toLp_zero.symm))
  have hy_norm_pos : 0 < ‖y.toLp‖ := norm_pos_iff.mpr hy_lp_ne
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) = 1 := by simp
  obtain ⟨C, hC_pos, hC⟩ := exists_eLpNorm_le_fracSeminormSq_rpow_mul_toLp
    (E := EuclideanSpace ℝ (Fin 1)) (σ := 1) (q := 4) zero_lt_one (by norm_num)
    (fun hlt ↦ by rw [hfin] at hlt; norm_num at hlt)
  obtain ⟨hmem, hgn⟩ := hC y
  have hl4_pos : 0 < (eLpNorm y.toLp (ENNReal.ofReal 4)
      (volume : Measure (EuclideanSpace ℝ (Fin 1)))).toReal := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm fun h0 ↦ ?_)
    have heLp0 : eLpNorm y.toLp (ENNReal.ofReal 4)
        (volume : Measure (EuclideanSpace ℝ (Fin 1))) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hmem.eLpNorm_ne_top
    have hae0 : (y.toLp : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr (by norm_num)).ne').mp heLp0
    exact hy_lp_ne (Lp.eq_zero_iff_ae_eq_zero.mpr hae0)
  have hsemi_pos : 0 < y.fracSeminormSq := by
    refine lt_of_le_of_ne (fracSeminormSq_nonneg y) (Ne.symm fun h0 ↦ ?_)
    have hθ_pos : 0 < fracGNExp (EuclideanSpace ℝ (Fin 1)) 1 4 :=
      fracGNExp_pos zero_lt_one (by norm_num)
    rw [h0, Real.sqrt_zero, Real.zero_rpow hθ_pos.ne', mul_zero, zero_mul] at hgn
    linarith
  exact ⟨y, hy_ne, hsemi_pos, hy_norm_pos, hl4_pos⟩

end Witnesses

end TauCeti.RealFracSobolev
