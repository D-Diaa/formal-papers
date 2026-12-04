module

public import PaperLib.Probability.RandomMatrixUniversality.LocalLawBootstrap
public import PaperLib.Probability.RandomMatrixUniversality.BeyFluctuation
public import PaperLib.Probability.RandomMatrixUniversality.StochasticDomination

/-!
# Deterministic Vertical Bootstrap and Averaged Local Law Upgrade

This file supplies the deterministic analytic and algebraic core for Stage 1c Part 2:
semicircle Stieltjes Lipschitz and discriminant bounds, the averaged local law scale
`localLawAveragedScale`, the spectral domain `edgeAvoidDomain`, the deterministic vertical grid
bootstrap `deterministic_vertical_bootstrap`, the deterministic averaged local law upgrade
`deterministic_averaged_upgrade`, and the Lipschitz net transfer `localLaw_lipschitz_transfer`.

## Main declarations

* `ProbabilityTheory.bulk_norm_resTrans_scReal_sub_le`: elementary algebraic
  Lipschitz bound `‖m_sc(z₁) - m_sc(z₂)‖ ≤ ‖z₁ - z₂‖ / (z₁.im * z₂.im)`.
* `ProbabilityTheory.norm_semicircleStabilityDenom_ge_of_dist_two`: lower bound
  `cD ≤ ‖semicircleStabilityDenom 0 1 z‖` from `cD ≤ ‖z ± 2‖`.
* `ProbabilityTheory.localLawAveragedScale`, `ProbabilityTheory.localLawAveragedScale_def`,
  `ProbabilityTheory.localLawPsi_sq_le_three_mul_averagedScale`: averaged local law scale
  `N⁻¹ + Im m_sc(z) / (N Im z) + (N Im z)⁻²`.
* `ProbabilityTheory.edgeAvoidDomain`, `ProbabilityTheory.edgeAvoidDomain_def`: spectral domain
  away from `± 2` up to `|Re z| ≤ N^α` and down to `Im z ≥ N^{-(1 - γ)}`.
* `ProbabilityTheory.bootstrapYTop`, `ProbabilityTheory.verticalGridPt`,
  `ProbabilityTheory.deterministic_vertical_bootstrap`: deterministic induction down a vertical
  grid from `yTop` to `z.im` yielding sharp entrywise resolvent bounds.
* `ProbabilityTheory.bootstrapAvgConst`, `ProbabilityTheory.deterministic_averaged_upgrade`:
  deterministic upgrade from entrywise bounds and averaged fluctuation control to
  `‖N⁻¹ ∑ G_{ii} - m_sc(z)‖ ≤ C_avg N^{5ε₁} localLawAveragedScale N z`.
* `ProbabilityTheory.localLaw_lipschitz_transfer`: deterministic Lipschitz transfer of entrywise
  and averaged local law bounds from a net point `z₀` to a nearby spectral parameter `z`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Analytic bounds, averaged scale, and spectral domain -/

section AnalyticBounds

/-- Elementary algebraic Lipschitz bound for the semicircle Stieltjes transform:
`‖m_sc(z₁) - m_sc(z₂)‖ ≤ ‖z₁ - z₂‖ / (z₁.im * z₂.im)` for `0 < z₁.im, z₂.im`. -/
theorem bulk_norm_resTrans_scReal_sub_le {z₁ z₂ : ℂ}
    (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im) :
    ‖resolventTransform (semicircleReal 0 1) z₁ -
      resolventTransform (semicircleReal 0 1) z₂‖ ≤
      ‖z₁ - z₂‖ / (z₁.im * z₂.im) := by
  set m₁ := resolventTransform (semicircleReal 0 1) z₁
  set m₂ := resolventTransform (semicircleReal 0 1) z₂
  have hm₁_im : 0 < m₁.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz₁
  have hm₂_im : 0 < m₂.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz₂
  have hq₁ : m₁ * m₁ + z₁ * m₁ + 1 = 0 := by
    simpa [m₁, semicircleResidual_def] using
      semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz₁
  have hq₂ : m₂ * m₂ + z₂ * m₂ + 1 = 0 := by
    simpa [m₂, semicircleResidual_def] using
      semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz₂
  have hdiff : (m₁ - m₂) * (m₁ + m₂ + z₁) = -(z₁ - z₂) * m₂ := by
    linear_combination hq₁ - hq₂
  have hsum_ge : z₁.im ≤ ‖m₁ + m₂ + z₁‖ := by
    have him : (m₁ + m₂ + z₁).im = m₁.im + m₂.im + z₁.im := by simp
    have h1 : z₁.im ≤ (m₁ + m₂ + z₁).im := by linarith
    exact h1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hm₂_le : ‖m₂‖ ≤ z₂.im⁻¹ := by
    have hprod : m₂ * (m₂ + z₂) = -1 := by linear_combination hq₂
    have hn : ‖m₂‖ * ‖m₂ + z₂‖ = 1 := by
      have := congrArg norm hprod
      simpa only [norm_mul, norm_neg, norm_one] using this
    have hz₂_le : z₂.im ≤ ‖m₂ + z₂‖ := by
      have him : (m₂ + z₂).im = m₂.im + z₂.im := by simp
      have h1 : z₂.im ≤ (m₂ + z₂).im := by linarith
      exact h1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    rw [← one_div, le_div_iff₀ hz₂]
    nlinarith [norm_nonneg m₂]
  have hmul : ‖m₁ - m₂‖ * z₁.im ≤ ‖z₁ - z₂‖ * z₂.im⁻¹ := by
    calc ‖m₁ - m₂‖ * z₁.im
        ≤ ‖m₁ - m₂‖ * ‖m₁ + m₂ + z₁‖ :=
          mul_le_mul_of_nonneg_left hsum_ge (norm_nonneg _)
      _ = ‖(m₁ - m₂) * (m₁ + m₂ + z₁)‖ := (norm_mul _ _).symm
      _ = ‖-(z₁ - z₂) * m₂‖ := by rw [hdiff]
      _ = ‖z₁ - z₂‖ * ‖m₂‖ := by rw [norm_mul, norm_neg]
      _ ≤ ‖z₁ - z₂‖ * z₂.im⁻¹ := mul_le_mul_of_nonneg_left hm₂_le (norm_nonneg _)
  rw [le_div_iff₀ (mul_pos hz₁ hz₂)]
  have h2 := mul_le_mul_of_nonneg_right hmul hz₂.le
  rw [mul_assoc ‖z₁ - z₂‖, inv_mul_cancel₀ hz₂.ne', mul_one] at h2
  linarith

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

/-- If `cD ≤ ‖z - 2‖` and `cD ≤ ‖z + 2‖` with `0 ≤ cD` and `0 < z.im`, then
`cD ≤ ‖semicircleStabilityDenom 0 1 z‖`. -/
theorem norm_semicircleStabilityDenom_ge_of_dist_two {z : ℂ} (hz : 0 < z.im)
    {cD : ℝ} (hcD : 0 ≤ cD) (hm2 : cD ≤ ‖z - 2‖) (hp2 : cD ≤ ‖z + 2‖) :
    cD ≤ ‖semicircleStabilityDenom 0 1 z‖ := by
  rw [norm_semicircleStabilityDenom hz]
  have hfac : (z - ((0 : ℝ) : ℂ)) ^ 2 - 4 * (((1 : ℝ≥0) : ℝ) : ℂ) = (z - 2) * (z + 2) := by
    push_cast; ring
  rw [hfac, norm_mul]
  have hsq : cD ^ 2 ≤ ‖z - 2‖ * ‖z + 2‖ := by
    rw [sq]; exact mul_le_mul hm2 hp2 hcD (norm_nonneg _)
  simpa only [Real.sqrt_sq hcD] using Real.sqrt_le_sqrt hsq

/-- Averaged local law error scale `N⁻¹ + Im m_sc(z) / (N Im z) + (N Im z)⁻²`. -/
def localLawAveragedScale (N : ℕ) (z : ℂ) : ℝ :=
  (N : ℝ)⁻¹ + (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im) +
    ((N : ℝ) * z.im)⁻¹ ^ 2

/-- Definitional expansion of `ProbabilityTheory.localLawAveragedScale`. -/
theorem localLawAveragedScale_def (N : ℕ) (z : ℂ) :
    localLawAveragedScale N z =
      (N : ℝ)⁻¹ + (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im) +
        ((N : ℝ) * z.im)⁻¹ ^ 2 := (rfl)

/-- Nonnegativity of `localLawAveragedScale N z` in the upper half-plane. -/
theorem localLawAveragedScale_nonneg {N : ℕ} {z : ℂ} (hz : 0 < z.im) :
    0 ≤ localLawAveragedScale N z := by
  have hm : 0 ≤ (resolventTransform (semicircleReal 0 1) z).im :=
    (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le
  rw [localLawAveragedScale_def]; positivity

/-- `N⁻¹ ≤ localLawAveragedScale N z` in the upper half-plane. -/
theorem inv_nat_le_localLawAveragedScale {N : ℕ} {z : ℂ} (hz : 0 < z.im) :
    (N : ℝ)⁻¹ ≤ localLawAveragedScale N z := by
  have hm : 0 ≤ (resolventTransform (semicircleReal 0 1) z).im :=
    (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le
  rw [localLawAveragedScale_def]
  have h1 : 0 ≤ (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im) := by positivity
  have h2 : 0 ≤ ((N : ℝ) * z.im)⁻¹ ^ 2 := by positivity
  linarith

/-- Quadratic comparison `(localLawPsi N z) ^ 2 ≤ 3 * localLawAveragedScale N z`. -/
theorem localLawPsi_sq_le_three_mul_averagedScale {N : ℕ} {z : ℂ} (hz : 0 < z.im) :
    (localLawPsi N z) ^ 2 ≤ 3 * localLawAveragedScale N z := by
  have hm : 0 ≤ (resolventTransform (semicircleReal 0 1) z).im :=
    (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le
  have hdiv_nn : 0 ≤ (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im) := by
    positivity
  rw [localLawPsi_def, localLawAveragedScale_def]
  set a := (Real.sqrt N)⁻¹
  set b := Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im))
  set c := ((N : ℝ) * z.im)⁻¹
  have ha2 : a ^ 2 = (N : ℝ)⁻¹ := by
    dsimp only [a]; rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hb2 : b ^ 2 = (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im) :=
    Real.sq_sqrt hdiv_nn
  rw [← ha2, ← hb2]
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

/-- Spectral domain `D(N; cD, α, γ, Y₀)` staying distance `cD` from `± 2`, with
`|Re z| ≤ N^α` and `N^{-(1 - γ)} ≤ Im z ≤ Y₀`. -/
def edgeAvoidDomain (N : ℕ) (cD α γ Y₀ : ℝ) : Set ℂ :=
  {z : ℂ | cD ≤ ‖z - 2‖ ∧ cD ≤ ‖z + 2‖ ∧ |z.re| ≤ (N : ℝ) ^ α ∧
    (N : ℝ) ^ (-(1 - γ)) ≤ z.im ∧ z.im ≤ Y₀}

/-- Definitional membership characterization of `ProbabilityTheory.edgeAvoidDomain`. -/
theorem edgeAvoidDomain_def (N : ℕ) (cD α γ Y₀ : ℝ) (z : ℂ) :
    z ∈ edgeAvoidDomain N cD α γ Y₀ ↔
      cD ≤ ‖z - 2‖ ∧ cD ≤ ‖z + 2‖ ∧ |z.re| ≤ (N : ℝ) ^ α ∧
      (N : ℝ) ^ (-(1 - γ)) ≤ z.im ∧ z.im ≤ Y₀ := Iff.rfl

/-- If `Y₀ < N ^ (-(1 - γ))`, then `edgeAvoidDomain N cD α γ Y₀` is empty. -/
theorem edgeAvoidDomain_empty_of_lt {N : ℕ} {cD α γ Y₀ : ℝ} (h : Y₀ < (N : ℝ) ^ (-(1 - γ))) :
    edgeAvoidDomain N cD α γ Y₀ = ∅ := by
  ext z; simp only [edgeAvoidDomain_def, mem_empty_iff_false, iff_false]
  intro hz; linarith [hz.2.2.2.1, hz.2.2.2.2]

/-- Every point `z ∈ edgeAvoidDomain N cD α γ Y₀` has `0 < z.im` for `1 ≤ N`. -/
theorem edgeAvoidDomain_im_pos {N : ℕ} (hN : 1 ≤ N) {cD α γ Y₀ : ℝ} {z : ℂ}
    (hz : z ∈ edgeAvoidDomain N cD α γ Y₀) : 0 < z.im := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hz.2.2.2.1

/-- On `edgeAvoidDomain N cD α γ Y₀`, `N^γ ≤ N * z.im`. -/
theorem rpow_le_mul_im_of_mem_edgeAvoidDomain {N : ℕ} (hN : 1 ≤ N) {cD α γ Y₀ : ℝ} {z : ℂ}
    (hz : z ∈ edgeAvoidDomain N cD α γ Y₀) : (N : ℝ) ^ γ ≤ (N : ℝ) * z.im := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have heq : (N : ℝ) ^ γ = (N : ℝ) * (N : ℝ) ^ (-(1 - γ)) := by
    conv_lhs => rw [show γ = 1 + -(1 - γ) by ring]
    rw [Real.rpow_add hN_pos, Real.rpow_one]
  rw [heq]
  exact mul_le_mul_of_nonneg_left hz.2.2.2.1 hN_pos.le

/-- Uniform upper bound `localLawPsi N z ≤ 3 * N ^ (-(γ / 2))` whenever `0 < γ ≤ 1` and
`N ^ γ ≤ N * z.im`. -/
theorem localLawPsi_le_three_rpow {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    {z : ℂ} (hz : 0 < z.im) (hNy : (N : ℝ) ^ γ ≤ (N : ℝ) * z.im) :
    localLawPsi N z ≤ 3 * (N : ℝ) ^ (-(γ / 2)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hm_im : (resolventTransform (semicircleReal 0 1) z).im ≤ 1 :=
    ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
      (norm_resolventTransform_semicircleReal_zero_one_le_one hz)
  have hm_im_nn : 0 ≤ (resolventTransform (semicircleReal 0 1) z).im :=
    (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le
  have h1 : (Real.sqrt N)⁻¹ ≤ (N : ℝ) ^ (-(γ / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hN_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h2 : Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) ≤
      (N : ℝ) ^ (-(γ / 2)) := by
    have hdiv : (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im) ≤
        ((N : ℝ) ^ γ)⁻¹ := by
      calc (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)
          ≤ 1 / ((N : ℝ) * z.im) :=
            div_le_div_of_nonneg_right hm_im (mul_pos hN_pos hz).le
        _ = ((N : ℝ) * z.im)⁻¹ := one_div _
        _ ≤ ((N : ℝ) ^ γ)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hN_pos _) hNy
    calc Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im))
        ≤ Real.sqrt (((N : ℝ) ^ γ)⁻¹) := Real.sqrt_le_sqrt hdiv
      _ = (N : ℝ) ^ (-(γ / 2)) := by
          rw [← Real.rpow_neg hN_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]
          congr 1; ring
  have h3 : ((N : ℝ) * z.im)⁻¹ ≤ (N : ℝ) ^ (-(γ / 2)) := by
    calc ((N : ℝ) * z.im)⁻¹
        ≤ ((N : ℝ) ^ γ)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hN_pos _) hNy
      _ = (N : ℝ) ^ (-γ) := (Real.rpow_neg hN_pos.le γ).symm
      _ ≤ (N : ℝ) ^ (-(γ / 2)) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  rw [localLawPsi_def]; linarith

end AnalyticBounds


/-! ### Section 2: Deterministic vertical bootstrap and averaged local law upgrade -/

section DeterministicVertical

/-- Top imaginary height for the vertical bootstrap grid, depending only on `(c₁, cD, Y₀)`. -/
def bootstrapYTop (c₁ cD Y₀ : ℝ) : ℝ :=
  max Y₀ (max 600 (max (600 / c₁) (200 / cD)))

/-- Definitional expansion of `ProbabilityTheory.bootstrapYTop`. -/
theorem bootstrapYTop_def (c₁ cD Y₀ : ℝ) :
    bootstrapYTop c₁ cD Y₀ = max Y₀ (max 600 (max (600 / c₁) (200 / cD))) := (rfl)

/-- Branch-free vertical grid point descending from `yTop` to `z.im` in `K` steps. -/
def verticalGridPt (z : ℂ) (yTop : ℝ) (K k : ℕ) : ℂ :=
  ⟨z.re, yTop - ((k : ℝ) / (K : ℝ)) * (yTop - z.im)⟩

/-- Definitional expansion of `ProbabilityTheory.verticalGridPt`. -/
theorem verticalGridPt_def (z : ℂ) (yTop : ℝ) (K k : ℕ) :
    verticalGridPt z yTop K k = ⟨z.re, yTop - ((k : ℝ) / (K : ℝ)) * (yTop - z.im)⟩ := (rfl)

/-- Real part of `verticalGridPt z yTop K k` equals `z.re`. -/
@[simp] theorem verticalGridPt_re (z : ℂ) (yTop : ℝ) (K k : ℕ) :
    (verticalGridPt z yTop K k).re = z.re := by
  rw [verticalGridPt_def]

/-- At `k = 0`, `verticalGridPt z yTop K 0` has imaginary part `yTop`. -/
@[simp] theorem verticalGridPt_zero (z : ℂ) (yTop : ℝ) (K : ℕ) :
    verticalGridPt z yTop K 0 = ⟨z.re, yTop⟩ := by
  simp [verticalGridPt_def]

/-- At `k = K` (`1 ≤ K`), `verticalGridPt z yTop K K = z`. -/
theorem verticalGridPt_self (z : ℂ) (yTop : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    verticalGridPt z yTop K K = z := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply Complex.ext <;> simp [verticalGridPt_def, div_self hK_ne]

private lemma norm_sub_of_re_eq_and_im_le {z w : ℂ} (hre : w.re = z.re)
    (hz : 0 < z.im) (hle : z.im ≤ w.im) (a : ℝ) :
    ‖z - (a : ℂ)‖ ≤ ‖w - (a : ℂ)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero, hre]
  nlinarith

/-- Every point on the vertical bootstrap grid lies in `[z.im, yTop]`. -/
theorem verticalGridPt_im_bounds {z : ℂ} {yTop : ℝ} (hle : z.im ≤ yTop)
    {K k : ℕ} (hK : 1 ≤ K) (hk : k ≤ K) :
    z.im ≤ (verticalGridPt z yTop K k).im ∧ (verticalGridPt z yTop K k).im ≤ yTop := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hfrac_nn : 0 ≤ (k : ℝ) / (K : ℝ) := by positivity
  have hfrac_le : (k : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr (Nat.cast_le.mpr hk)
  simp only [verticalGridPt_def]
  constructor
  · nlinarith
  · nlinarith

private lemma norm_verticalGridPt_sub_succ {z : ℂ} {yTop : ℝ} (hle : z.im ≤ yTop)
    {K k : ℕ} (hK : 1 ≤ K) :
    ‖verticalGridPt z yTop K (k + 1) - verticalGridPt z yTop K k‖ = (yTop - z.im) / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsub : verticalGridPt z yTop K (k + 1) - verticalGridPt z yTop K k =
      (((-((yTop - z.im) / (K : ℝ))) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [verticalGridPt_def]
    · simp only [verticalGridPt_def, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
        mul_one, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
      ring
  rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (div_nonneg (by linarith) hK_pos.le)]

private lemma norm_verticalGridPt_le {z : ℂ} {yTop : ℝ} (hz : 0 < z.im) (hle : z.im ≤ yTop)
    {K k : ℕ} (hK : 1 ≤ K) (hk : k ≤ K) :
    ‖verticalGridPt z yTop K k‖ ≤ |z.re| + yTop := by
  have hb := verticalGridPt_im_bounds hle hK hk
  have him_nn : 0 ≤ (verticalGridPt z yTop K k).im := hz.le.trans hb.1
  calc ‖verticalGridPt z yTop K k‖
      ≤ |(verticalGridPt z yTop K k).re| + |(verticalGridPt z yTop K k).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |z.re| + (verticalGridPt z yTop K k).im := by
        rw [abs_of_nonneg him_nn]; simp [verticalGridPt_def]
    _ ≤ |z.re| + yTop := by linarith [hb.2]

/-- **Deterministic vertical bootstrap** down a `K`-step vertical grid from `yTop` to `z.im`. -/
theorem deterministic_vertical_bootstrap {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (μ : BUpIdx N → Measure ℂ) [∀ e, IsProbabilityMeasure (μ e)]
    (hmean : ∀ e : BUpIdx N, ∫ w, w ∂(μ e) = 0)
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) 2 (μ e))
    {c₁ c₂ c₃ cD ε₁ yTop : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hcD : 0 < cD)
    (hε₁_nn : 0 ≤ ε₁)
    (hS_lo : ∀ i j, i ≠ j → c₁ / N ≤ wignerVarianceMatrix (Measure.pi μ) i j)
    (hS_hi : ∀ i j, wignerVarianceMatrix (Measure.pi μ) i j ≤ c₂ / N)
    (hS_row : ∀ i, |∑ j : Fin N, wignerVarianceMatrix (Measure.pi μ) i j - 1| ≤ c₃ / N)
    (hN_large : 2 * (c₃ + 2 * c₁) ≤ c₁ * N) (hc₃N : c₃ ≤ N)
    {z : ℂ} (hz : 0 < z.im) (hz_le : z.im ≤ yTop)
    (hy_top : max 600 (max (600 / c₁) (200 / cD)) ≤ yTop)
    (hm2 : cD ≤ ‖z - 2‖) (hp2 : cD ≤ ‖z + 2‖)
    (hsmall_top : (N : ℝ) ^ ε₁ / Real.sqrt N ≤ 1 / 128)
    (hz_le_sqrt : |z.re| + yTop + 1 ≤ Real.sqrt ((N : ℝ) * z.im))
    (habsorb : bootstrapK0 c₁ cD *
      (2 * c₂ * ((|z.re| + yTop + 1) / ((N : ℝ) * z.im)) + c₃ / N) ≤ 1 / 4)
    (hpsi_small : ∀ k : Fin (K + 1),
      max (bootstrapCd c₁ c₂ c₃ cD) (bootstrapCo c₁ c₂ c₃ cD) *
        (N : ℝ) ^ (2 * ε₁) * localLawPsi N (verticalGridPt z yTop K k.val) ≤
          (1 / 2) * min (c₁ / 24) (min (cD / 4) ((8 * (|z.re| + yTop + 1))⁻¹)))
    (hstep_small : 2 * ((yTop - z.im) / (K : ℝ)) / z.im ^ 2 ≤
      (1 / 2) * min (c₁ / 24) (min (cD / 4) ((8 * (|z.re| + yTop + 1))⁻¹)))
    {x : BUpIdx N → ℂ}
    (hld_all : ∀ k : Fin (K + 1),
      x ∈ localLawLDEvent (verticalGridPt z yTop K k.val) ε₁
        (wignerVarianceMatrix (Measure.pi μ))) :
    (∀ i : Fin N,
      ‖(hermMatrixOfUpper x - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
        bootstrapCd c₁ c₂ c₃ cD * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z) ∧
    (∀ i j : Fin N, i ≠ j →
      ‖(hermMatrixOfUpper x - z • 1)⁻¹ i j‖ ≤
        bootstrapCo c₁ c₂ c₃ cD * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z / (‖z‖ + 1) ^ 2) := by
  set ν := Measure.pi μ
  set S := wignerVarianceMatrix ν
  set A := hermMatrixOfUpper x
  have hA : A.IsHermitian := isHermitian_hermMatrixOfUpper x
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc₂_nn : 0 ≤ c₂ := hc₁.le.trans hc₂
  let M_R : ℝ := |z.re| + yTop + 1
  have hMR_pos : 0 < M_R := by dsimp only [M_R]; linarith [abs_nonneg z.re]
  have hstep_hyp : ∀ k : Fin (K + 1),
      let w := verticalGridPt z yTop K k.val
      0 < w.im ∧ cD ≤ ‖semicircleStabilityDenom 0 1 w‖ ∧
      ‖w‖ + 1 ≤ Real.sqrt ((N : ℝ) * w.im) ∧
      bootstrapK0 c₁ cD * (2 * c₂ * ((‖w‖ + 1) / ((N : ℝ) * w.im)) + c₃ / N) ≤ 1 / 4 := by
    intro k w
    have hk : k.val ≤ K := Nat.le_of_lt_succ k.isLt
    have hb := verticalGridPt_im_bounds hz_le hK hk
    have hw_im : 0 < w.im := lt_of_lt_of_le hz hb.1
    have hw_m2 : cD ≤ ‖w - 2‖ :=
      hm2.trans (by simpa using norm_sub_of_re_eq_and_im_le (z := z) (w := w) rfl hz hb.1 2)
    have hw_p2 : cD ≤ ‖w + 2‖ := by
      have h := norm_sub_of_re_eq_and_im_le (z := z) (w := w) rfl hz hb.1 (-2)
      have h1 : z - ((-2 : ℝ) : ℂ) = z + 2 := by push_cast; ring
      have h2 : w - ((-2 : ℝ) : ℂ) = w + 2 := by push_cast; ring
      rw [h1, h2] at h; exact hp2.trans h
    have hw_norm : ‖w‖ + 1 ≤ M_R := by
      have := norm_verticalGridPt_le hz hz_le hK hk
      dsimp only [M_R]; linarith
    have hw_sqrt : ‖w‖ + 1 ≤ Real.sqrt ((N : ℝ) * w.im) :=
      hw_norm.trans (hz_le_sqrt.trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hb.1 hN_pos.le)))
    have hw_abs : bootstrapK0 c₁ cD *
        (2 * c₂ * ((‖w‖ + 1) / ((N : ℝ) * w.im)) + c₃ / N) ≤ 1 / 4 := by
      have hfrac : (‖w‖ + 1) / ((N : ℝ) * w.im) ≤ M_R / ((N : ℝ) * z.im) :=
        div_le_div₀ hMR_pos.le hw_norm (mul_pos hN_pos hz)
          (mul_le_mul_of_nonneg_left hb.1 hN_pos.le)
      have hK0_pos := bootstrapK0_pos hc₁ hcD
      calc bootstrapK0 c₁ cD * (2 * c₂ * ((‖w‖ + 1) / ((N : ℝ) * w.im)) + c₃ / N)
          ≤ bootstrapK0 c₁ cD * (2 * c₂ * (M_R / ((N : ℝ) * z.im)) + c₃ / N) := by gcongr
        _ ≤ 1 / 4 := habsorb
    exact ⟨hw_im, norm_semicircleStabilityDenom_ge_of_dist_two hw_im hcD.le hw_m2 hw_p2,
      hw_sqrt, hw_abs⟩
  have hind : ∀ k : ℕ, (hk : k ≤ K) →
      let w := verticalGridPt z yTop K k
      (∀ i : Fin N,
        ‖(A - w • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) w‖ ≤
          bootstrapCd c₁ c₂ c₃ cD * (N : ℝ) ^ (2 * ε₁) * localLawPsi N w) ∧
      (∀ i j : Fin N, i ≠ j →
        ‖(A - w • 1)⁻¹ i j‖ ≤
          bootstrapCo c₁ c₂ c₃ cD * (N : ℝ) ^ (2 * ε₁) * localLawPsi N w / (‖w‖ + 1) ^ 2) := by
    intro k
    induction k with
    | zero =>
      intro _
      set w0 := verticalGridPt z yTop K 0
      have hw0_im : w0.im = yTop := by simp [w0, verticalGridPt_zero]
      have h0 := hstep_hyp ⟨0, Nat.succ_pos K⟩
      have htop := top_bootstrap_of_ld hN hc₁ hcD (S : Matrix (Fin N) (Fin N) ℝ)
        (wignerVarianceMatrix_symm ν) hS_row hc₃N (z := w0)
        (by rw [hw0_im]; exact hy_top) hsmall_top (hld_all ⟨0, Nat.succ_pos K⟩)
      have hdiag0 : ∀ i : Fin N,
          ‖(A - w0 • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) w0‖ ≤
            min (c₁ / 24) (min (cD / 4) ((8 * (‖w0‖ + 1))⁻¹)) := fun i ↦ by
        refine (htop.1 i).trans (min_le_min (by linarith) (min_le_min (by linarith) ?_))
        have hpos : 0 < ‖w0‖ + 1 := by positivity
        rw [inv_le_inv₀ (by positivity) (by positivity)]; linarith
      have hoff0 : ∀ i j : Fin N, i ≠ j → ‖(A - w0 • 1)⁻¹ i j‖ ≤ (8 * (‖w0‖ + 1))⁻¹ :=
        fun i j hij ↦ (htop.2 i j hij).trans (by
          have hpos : 0 < ‖w0‖ + 1 := by positivity
          rw [inv_le_inv₀ (by positivity) (by positivity)]; linarith)
      exact deterministic_bootstrap_step hN μ hmean hLp hc₁ hc₂ hc₃ hcD hε₁_nn hS_lo hS_hi
        hS_row hN_large hc₃N h0.1 h0.2.1 h0.2.2.1 h0.2.2.2 (hld_all ⟨0, Nat.succ_pos K⟩)
        hdiag0 hoff0
    | succ k ih =>
      intro hk1
      have hk : k ≤ K := Nat.le_of_succ_le hk1
      have hprev := ih hk
      set wk := verticalGridPt z yTop K k
      set wk1 := verticalGridPt z yTop K (k + 1)
      have hfk : Fin (K + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
      have hfk1 : Fin (K + 1) := ⟨k + 1, Nat.lt_succ_of_le hk1⟩
      have hhk := hstep_hyp ⟨k, Nat.lt_succ_of_le hk⟩
      have hhk1 := hstep_hyp ⟨k + 1, Nat.lt_succ_of_le hk1⟩
      have hbk := verticalGridPt_im_bounds hz_le hK hk
      have hbk1 := verticalGridPt_im_bounds hz_le hK hk1
      have hdist : ‖wk1 - wk‖ = (yTop - z.im) / (K : ℝ) :=
        norm_verticalGridPt_sub_succ hz_le hK
      have hprod_im : z.im ^ 2 ≤ wk1.im * wk.im := by
        rw [sq]; exact mul_le_mul hbk1.1 hbk.1 hz.le hhk1.1.le
      have hlip_G : ∀ a b : Fin N,
          ‖(A - wk1 • 1)⁻¹ a b - (A - wk • 1)⁻¹ a b‖ ≤ ((yTop - z.im) / (K : ℝ)) / z.im ^ 2 := by
        intro a b
        have h := norm_minorRes_sub_le hA ∅ hhk1.1 hhk.1 a b
        rw [bMinRes_empty, bMinRes_empty, hdist] at h
        exact h.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hz) hprod_im)
      have hlip_m : ‖resolventTransform (semicircleReal 0 1) wk1 -
            resolventTransform (semicircleReal 0 1) wk‖ ≤ ((yTop - z.im) / (K : ℝ)) / z.im ^ 2 := by
        have h := bulk_norm_resTrans_scReal_sub_le hhk1.1 hhk.1
        rw [hdist] at h
        exact h.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hz) hprod_im)
      have hinv_le : (8 * M_R)⁻¹ ≤ (8 * (‖wk1‖ + 1))⁻¹ := by
        have h1 : ‖wk1‖ + 1 ≤ M_R := by
          have := norm_verticalGridPt_le hz hz_le hK hk1; dsimp only [M_R]; linarith
        exact inv_anti₀ (by positivity) (by linarith)
      have hmin_le : min (c₁ / 24) (min (cD / 4) ((8 * M_R)⁻¹)) ≤
          min (c₁ / 24) (min (cD / 4) ((8 * (‖wk1‖ + 1))⁻¹)) :=
        min_le_min le_rfl (min_le_min le_rfl hinv_le)
      have hpsik := hpsi_small ⟨k, Nat.lt_succ_of_le hk⟩
      have hΨk_nn : 0 ≤ localLawPsi N wk := localLawPsi_nonneg hhk.1.le
      have hdiag1 : ∀ i : Fin N,
          ‖(A - wk1 • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) wk1‖ ≤
            min (c₁ / 24) (min (cD / 4) ((8 * (‖wk1‖ + 1))⁻¹)) := fun i ↦ by
        have htri : ‖(A - wk1 • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) wk1‖ ≤
            ‖(A - wk • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) wk‖ +
              ‖(A - wk1 • 1)⁻¹ i i - (A - wk • 1)⁻¹ i i‖ +
              ‖resolventTransform (semicircleReal 0 1) wk1 -
                resolventTransform (semicircleReal 0 1) wk‖ := by
          have heq : (A - wk1 • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) wk1 =
              ((A - wk • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) wk) +
                ((A - wk1 • 1)⁻¹ i i - (A - wk • 1)⁻¹ i i) -
                (resolventTransform (semicircleReal 0 1) wk1 -
                  resolventTransform (semicircleReal 0 1) wk) := by ring
          rw [heq]
          exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        have hcd : bootstrapCd c₁ c₂ c₃ cD * (N : ℝ) ^ (2 * ε₁) * localLawPsi N wk ≤
            (1 / 2) * min (c₁ / 24) (min (cD / 4) ((8 * M_R)⁻¹)) :=
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hΨk_nn).trans hpsik
        have hst : 2 * (((yTop - z.im) / (K : ℝ)) / z.im ^ 2) ≤
            (1 / 2) * min (c₁ / 24) (min (cD / 4) ((8 * M_R)⁻¹)) := by
          simpa only [mul_div_assoc] using hstep_small
        linarith [hprev.1 i, hlip_G i i, hlip_m, hst, hmin_le]
      have hoff1 : ∀ i j : Fin N, i ≠ j → ‖(A - wk1 • 1)⁻¹ i j‖ ≤ (8 * (‖wk1‖ + 1))⁻¹ := by
        intro i j hij
        have htri : ‖(A - wk1 • 1)⁻¹ i j‖ ≤
            ‖(A - wk • 1)⁻¹ i j‖ + ‖(A - wk1 • 1)⁻¹ i j - (A - wk • 1)⁻¹ i j‖ := by
          simpa only [add_sub_cancel] using
            norm_add_le ((A - wk • 1)⁻¹ i j) ((A - wk1 • 1)⁻¹ i j - (A - wk • 1)⁻¹ i j)
        have hco : bootstrapCo c₁ c₂ c₃ cD * (N : ℝ) ^ (2 * ε₁) * localLawPsi N wk /
              (‖wk‖ + 1) ^ 2 ≤ (1 / 2) * (8 * M_R)⁻¹ := by
          have hdiv : bootstrapCo c₁ c₂ c₃ cD * (N : ℝ) ^ (2 * ε₁) * localLawPsi N wk /
                (‖wk‖ + 1) ^ 2 ≤
              bootstrapCo c₁ c₂ c₃ cD * (N : ℝ) ^ (2 * ε₁) * localLawPsi N wk :=
            div_le_self (mul_nonneg (mul_nonneg (bootstrapCo_pos c₁ c₂ c₃ cD).le (by positivity))
              hΨk_nn) (by nlinarith [norm_nonneg wk])
          have h2 : bootstrapCo c₁ c₂ c₃ cD * (N : ℝ) ^ (2 * ε₁) * localLawPsi N wk ≤
              (1 / 2) * min (c₁ / 24) (min (cD / 4) ((8 * M_R)⁻¹)) :=
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hΨk_nn).trans hpsik
          exact (hdiv.trans h2).trans
            (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num))
        have hstep2 : ((yTop - z.im) / (K : ℝ)) / z.im ^ 2 ≤ (1 / 2) * (8 * M_R)⁻¹ := by
          have hnn : 0 ≤ ((yTop - z.im) / (K : ℝ)) / z.im ^ 2 := by positivity
          have hst : 2 * (((yTop - z.im) / (K : ℝ)) / z.im ^ 2) ≤
              (1 / 2) * min (c₁ / 24) (min (cD / 4) ((8 * M_R)⁻¹)) := by
            simpa only [mul_div_assoc] using hstep_small
          have h1 : ((yTop - z.im) / (K : ℝ)) / z.im ^ 2 ≤
              (1 / 2) * min (c₁ / 24) (min (cD / 4) ((8 * M_R)⁻¹)) := by linarith
          exact h1.trans
            (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num))
        linarith [hprev.2 i j hij, hlip_G i j, hinv_le]
      exact deterministic_bootstrap_step hN μ hmean hLp hc₁ hc₂ hc₃ hcD hε₁_nn hS_lo hS_hi
        hS_row hN_large hc₃N hhk1.1 hhk1.2.1 hhk1.2.2.1 hhk1.2.2.2
        (hld_all ⟨k + 1, Nat.lt_succ_of_le hk1⟩) hdiag1 hoff1
  simpa only [verticalGridPt_self z yTop hK] using hind K le_rfl

/-- Explicit constant `C_avg(c₁, c₂, c₃, cD)` in the deterministic averaged local law upgrade. -/
def bootstrapAvgConst (c₁ c₂ c₃ cD : ℝ) : ℝ :=
  let Cd := bootstrapCd c₁ c₂ c₃ cD
  let Co := bootstrapCo c₁ c₂ c₃ cD
  (2 / cD) * (24 * Cd ^ 2 + 9 * c₃ + 3 * (max 1 Co) ^ 2 +
    3 * Cd * (8 + Real.sqrt Cd) + 25 * c₂ + 60 * Co ^ 2)

/-- Positivity of `bootstrapAvgConst`. -/
theorem bootstrapAvgConst_pos {c₁ c₂ c₃ cD : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hcD : 0 < cD) : 0 < bootstrapAvgConst c₁ c₂ c₃ cD := by
  unfold bootstrapAvgConst
  have hCd := bootstrapCd_pos hc₁ hc₂ hc₃ hcD
  have hCo := bootstrapCo_pos c₁ c₂ c₃ cD
  positivity

private lemma norm_fluctOp_inv_diag_le_sharp {N : ℕ} (hN : 1 ≤ N)
    (μ : BUpIdx N → Measure ℂ) [∀ e, IsProbabilityMeasure (μ e)]
    (hmean : ∀ e : BUpIdx N, ∫ w, w ∂(μ e) = 0)
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) 2 (μ e))
    {Cd Co ε₁ : ℝ} (hCd_pos : 0 < Cd) (hCo_pos : 0 < Co) (hε₁_nn : 0 ≤ ε₁)
    {z : ℂ} (hz : 0 < z.im) {x : BUpIdx N → ℂ}
    (hld : x ∈ localLawLDEvent z ε₁ (wignerVarianceMatrix (Measure.pi μ)))
    (hCo_small : Co * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z ≤ (8 * (‖z‖ + 1))⁻¹)
    (hdiag_sharp : ∀ i : Fin N,
      ‖(hermMatrixOfUpper x - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
        Cd * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z)
    (hoff_sharp : ∀ i j : Fin N, i ≠ j →
      ‖(hermMatrixOfUpper x - z • 1)⁻¹ i j‖ ≤
        Co * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z / (‖z‖ + 1) ^ 2)
    (hGii_lo : ∀ i : Fin N, (2 * (‖z‖ + 1))⁻¹ ≤ ‖(hermMatrixOfUpper x - z • 1)⁻¹ i i‖)
    (hGii_le5 : ∀ i : Fin N, ‖(hermMatrixOfUpper x - z • 1)⁻¹ i i‖ ≤ 5) (i : Fin N) :
    ‖fluctOp (Measure.pi μ) i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x‖ ≤
      (8 + Real.sqrt Cd) * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z := by
  set ν := Measure.pi μ
  set S := wignerVarianceMatrix ν
  set A := hermMatrixOfUpper x
  have hA : A.IsHermitian := isHermitian_hermMatrixOfUpper x
  set G := (A - z • 1)⁻¹
  set m := resolventTransform (semicircleReal 0 1) z
  set Ψ := localLawPsi N z
  set U := Cd * (N : ℝ) ^ (2 * ε₁) * Ψ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hNy_pos : 0 < (N : ℝ) * z.im := mul_pos hN_pos hz
  have hzp1_pos : 0 < ‖z‖ + 1 := by positivity
  have hzp1_ge1 : (1 : ℝ) ≤ ‖z‖ + 1 := by linarith [norm_nonneg z]
  have hΨ_nn : 0 ≤ Ψ := localLawPsi_nonneg hz.le
  have hN1_le2 : (N : ℝ) ^ ε₁ ≤ (N : ℝ) ^ (2 * ε₁) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hN2_eq : (N : ℝ) ^ (2 * ε₁) = (N : ℝ) ^ ε₁ * (N : ℝ) ^ ε₁ := by
    rw [two_mul, Real.rpow_add hN_pos]
  have hld' := (mem_localLawLDEvent_iff (S := (S : Matrix _ _ ℝ))).mp hld
  have hoff_c (p q : Fin N) (hpq : p ≠ q) : ‖G p q‖ ≤ (8 * (‖z‖ + 1))⁻¹ := by
    have hsq1 : (1 : ℝ) ≤ (‖z‖ + 1) ^ 2 := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hzp1_ge1 2
    calc ‖G p q‖ ≤ Co * (N : ℝ) ^ (2 * ε₁) * Ψ / (‖z‖ + 1) ^ 2 := hoff_sharp p q hpq
      _ ≤ Co * (N : ℝ) ^ (2 * ε₁) * Ψ := div_le_self (by positivity) hsq1
      _ ≤ (8 * (‖z‖ + 1))⁻¹ := hCo_small
  have hGmin_hi (a : Fin N) (hai : a ≠ i) : ‖bMinRes A {i} z a a‖ ≤ 6 := by
    have hupd := minorRes_update hA ∅ hz (k := i) (i := a) (j := a)
      (Finset.notMem_empty i) (by simp [hai]) (by simp [hai])
    rw [bMinRes_empty, show insert i (∅ : Finset (Fin N)) = {i} from rfl] at hupd
    have heq : bMinRes A {i} z a a = G a a - G a i * G i a / G i i := by linear_combination -hupd
    rw [heq]
    have hfrac : ‖G a i * G i a / G i i‖ ≤ 1 := by
      rw [norm_div, norm_mul]
      calc ‖G a i‖ * ‖G i a‖ / ‖G i i‖
          ≤ ((8 * (‖z‖ + 1))⁻¹ * (8 * (‖z‖ + 1))⁻¹) / (2 * (‖z‖ + 1))⁻¹ :=
            div_le_div₀ (by positivity)
              (mul_le_mul (hoff_c a i hai) (hoff_c i a hai.symm) (norm_nonneg _) (by positivity))
              (by positivity) (hGii_lo i)
        _ = (32 * (‖z‖ + 1))⁻¹ := by field_simp [hzp1_pos.ne']; ring
        _ ≤ 1 := by rw [inv_le_one_iff₀]; right; linarith
    linarith [norm_sub_le (G a a) (G a i * G i a / G i i), hGii_le5 a]
  have hminor_im_sum :
      ∑ a : Fin N, (bMinRes A {i} z a a).im ≤ (N : ℝ) * (m.im + U) + z.im⁻¹ := by
    have hsum_imG : ∑ a : Fin N, (G a a).im ≤ (N : ℝ) * (m.im + U) := by
      calc ∑ a : Fin N, (G a a).im
          ≤ ∑ _a : Fin N, (m.im + U) := Finset.sum_le_sum fun a _ ↦ by
            have : (G a a).im - m.im ≤ ‖G a a - m‖ := by
              have hsub : (G a a - m).im = (G a a).im - m.im := by simp
              rw [← hsub]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
            linarith [hdiag_sharp a]
        _ = (N : ℝ) * (m.im + U) := by simp; ring
    have htr := norm_minorRes_trace_sub_insert_le hA ∅ hz (Finset.notMem_empty i)
    rw [show insert i (∅ : Finset (Fin N)) = {i} from rfl] at htr
    have hdiff : (∑ a : Fin N, (bMinRes A {i} z a a).im) - ∑ a : Fin N, (G a a).im ≤ z.im⁻¹ := by
      have him_eq : (∑ a : Fin N, (bMinRes A {i} z a a).im) - ∑ a : Fin N, (G a a).im =
          -((∑ a : Fin N, bMinRes A ∅ z a a) - ∑ a : Fin N, bMinRes A {i} z a a).im := by
        simp [bMinRes_empty, G, Complex.im_sum]
      rw [him_eq]
      exact (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans htr)
    linarith
  have h1 : ‖-A i i‖ ≤ (N : ℝ) ^ ε₁ * Ψ := by
    rw [norm_neg]
    calc ‖A i i‖ ≤ (N : ℝ) ^ ε₁ / Real.sqrt N := hld'.1 i i
      _ = (N : ℝ) ^ ε₁ * (Real.sqrt N)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (N : ℝ) ^ ε₁ * Ψ :=
        mul_le_mul_of_nonneg_left (inv_sqrt_le_localLawPsi hz.le) (by positivity)
  have h2 : ‖∑ a ∈ Finset.univ.erase i, ((‖A i a‖ ^ 2 - S i a : ℝ) : ℂ) *
        bMinRes A {i} z a a‖ ≤ 6 * (N : ℝ) ^ ε₁ * Ψ := by
    have hsq_le : ∑ a ∈ Finset.univ.erase i, ‖bMinRes A {i} z a a‖ ^ 2 ≤ 36 * (N : ℝ) := by
      calc ∑ a ∈ Finset.univ.erase i, ‖bMinRes A {i} z a a‖ ^ 2
          ≤ ∑ _a ∈ Finset.univ.erase i, (6 : ℝ) ^ 2 := Finset.sum_le_sum fun a ha ↦
            pow_le_pow_left₀ (norm_nonneg _) (hGmin_hi a (Finset.mem_erase.mp ha).1) 2
        _ ≤ ∑ _a : Fin N, (6 : ℝ) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by norm_num
        _ = 36 * (N : ℝ) := by simp; ring
    have hrt : Real.sqrt (∑ a ∈ Finset.univ.erase i, ‖bMinRes A {i} z a a‖ ^ 2) ≤
        6 * Real.sqrt N :=
      (Real.sqrt_le_sqrt hsq_le).trans_eq (by
        rw [Real.sqrt_mul (by norm_num),
          show Real.sqrt (36 : ℝ) = 6 by
            rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]])
    calc ‖∑ a ∈ Finset.univ.erase i, ((‖A i a‖ ^ 2 - S i a : ℝ) : ℂ) *
          bMinRes A {i} z a a‖
        ≤ (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
            Real.sqrt (∑ a ∈ Finset.univ.erase i, ‖bMinRes A {i} z a a‖ ^ 2) := hld'.2.2.1 i
      _ ≤ (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ * (6 * Real.sqrt N) := by gcongr
      _ = 6 * (N : ℝ) ^ ε₁ * (Real.sqrt N)⁻¹ := by
          field_simp [hN_pos.ne', hsq_pos.ne']; exact Real.sq_sqrt hN_pos.le
      _ ≤ 6 * (N : ℝ) ^ ε₁ * Ψ := by gcongr; exact inv_sqrt_le_localLawPsi hz.le
  have h3 : ‖∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
        A i a * bMinRes A {i} z a b * A b i‖ ≤
      (N : ℝ) ^ ε₁ * Ψ + (N : ℝ) ^ ε₁ * Real.sqrt (U / ((N : ℝ) * z.im)) := by
    have hsum_le : ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
          ‖bMinRes A {i} z a b‖ ^ 2 ≤ ((N : ℝ) * (m.im + U) + z.im⁻¹) / z.im := by
      calc ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
            ‖bMinRes A {i} z a b‖ ^ 2
          ≤ ∑ a : Fin N, ∑ b : Fin N, ‖bMinRes A {i} z a b‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) |>
              (Finset.sum_le_sum fun a _ ↦
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans
        _ = ∑ a : Fin N, (bMinRes A {i} z a a).im / z.im :=
            Finset.sum_congr rfl fun a _ ↦ sum_norm_minorRes_sq hA {i} hz a
        _ = (∑ a : Fin N, (bMinRes A {i} z a a).im) / z.im := (Finset.sum_div _ _ _).symm
        _ ≤ ((N : ℝ) * (m.im + U) + z.im⁻¹) / z.im :=
            div_le_div_of_nonneg_right hminor_im_sum hz.le
    have hsq_le : (N : ℝ)⁻¹ ^ 2 *
        (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
          ‖bMinRes A {i} z a b‖ ^ 2) ≤
        m.im / ((N : ℝ) * z.im) + U / ((N : ℝ) * z.im) + ((N : ℝ) * z.im)⁻¹ ^ 2 := by
      calc (N : ℝ)⁻¹ ^ 2 *
            (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
              ‖bMinRes A {i} z a b‖ ^ 2)
          ≤ (N : ℝ)⁻¹ ^ 2 * (((N : ℝ) * (m.im + U) + z.im⁻¹) / z.im) :=
            mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
        _ = m.im / ((N : ℝ) * z.im) + U / ((N : ℝ) * z.im) + ((N : ℝ) * z.im)⁻¹ ^ 2 := by
            field_simp [hN_pos.ne', hz.ne']
    have hrt : (N : ℝ)⁻¹ *
        Real.sqrt (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
          ‖bMinRes A {i} z a b‖ ^ 2) ≤ Ψ + Real.sqrt (U / ((N : ℝ) * z.im)) := by
      have hm_im_nn : 0 ≤ m.im :=
        (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero (semicircleReal 0 1)) hz).le
      have hlhs : (N : ℝ)⁻¹ * Real.sqrt (∑ a ∈ Finset.univ.erase i,
            ∑ b ∈ (Finset.univ.erase i).erase a, ‖bMinRes A {i} z a b‖ ^ 2) =
          Real.sqrt ((N : ℝ)⁻¹ ^ 2 * (∑ a ∈ Finset.univ.erase i,
            ∑ b ∈ (Finset.univ.erase i).erase a, ‖bMinRes A {i} z a b‖ ^ 2)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hN_pos.le)]
      rw [hlhs]
      calc Real.sqrt ((N : ℝ)⁻¹ ^ 2 * (∑ a ∈ Finset.univ.erase i,
              ∑ b ∈ (Finset.univ.erase i).erase a, ‖bMinRes A {i} z a b‖ ^ 2))
          ≤ Real.sqrt (m.im / ((N : ℝ) * z.im) + U / ((N : ℝ) * z.im) +
              ((N : ℝ) * z.im)⁻¹ ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ ≤ Real.sqrt (m.im / ((N : ℝ) * z.im) + U / ((N : ℝ) * z.im)) +
              Real.sqrt (((N : ℝ) * z.im)⁻¹ ^ 2) :=
            sqrt_add_le (by positivity) (sq_nonneg _)
        _ ≤ Real.sqrt (m.im / ((N : ℝ) * z.im)) + Real.sqrt (U / ((N : ℝ) * z.im)) +
              ((N : ℝ) * z.im)⁻¹ := by
            rw [Real.sqrt_sq (inv_nonneg.mpr hNy_pos.le)]
            linarith [sqrt_add_le (by positivity : 0 ≤ m.im / ((N : ℝ) * z.im))
              (by positivity : 0 ≤ U / ((N : ℝ) * z.im))]
        _ ≤ Ψ + Real.sqrt (U / ((N : ℝ) * z.im)) := by
            dsimp only [Ψ]; rw [localLawPsi_def]
            linarith [inv_nonneg.mpr (Real.sqrt_nonneg (N : ℝ))]
    calc ‖∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
            A i a * bMinRes A {i} z a b * A b i‖
        ≤ (N : ℝ) ^ ε₁ * ((N : ℝ)⁻¹ *
            Real.sqrt (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
              ‖bMinRes A {i} z a b‖ ^ 2)) := by
            simpa only [mul_assoc] using hld'.2.2.2.1 i
      _ ≤ (N : ℝ) ^ ε₁ * (Ψ + Real.sqrt (U / ((N : ℝ) * z.im))) :=
          mul_le_mul_of_nonneg_left hrt (by positivity)
      _ = (N : ℝ) ^ ε₁ * Ψ + (N : ℝ) ^ ε₁ * Real.sqrt (U / ((N : ℝ) * z.im)) := by ring
  have hrt_U : Real.sqrt (U / ((N : ℝ) * z.im)) ≤ Real.sqrt Cd * (N : ℝ) ^ ε₁ * Ψ := by
    have hdiv : U / ((N : ℝ) * z.im) ≤ Cd * ((N : ℝ) ^ ε₁ * Ψ) ^ 2 := by
      calc U / ((N : ℝ) * z.im)
          = Cd * (N : ℝ) ^ (2 * ε₁) * Ψ * ((N : ℝ) * z.im)⁻¹ := div_eq_mul_inv _ _
        _ ≤ Cd * (N : ℝ) ^ (2 * ε₁) * Ψ * Ψ :=
            mul_le_mul_of_nonneg_left inv_mul_im_le_localLawPsi (by positivity)
        _ = Cd * ((N : ℝ) ^ ε₁ * Ψ) ^ 2 := by rw [hN2_eq]; ring
    calc Real.sqrt (U / ((N : ℝ) * z.im))
        ≤ Real.sqrt (Cd * ((N : ℝ) ^ ε₁ * Ψ) ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = Real.sqrt Cd * (N : ℝ) ^ ε₁ * Ψ := by
          rw [Real.sqrt_mul hCd_pos.le, Real.sqrt_sq (by positivity)]; ring
  have hQ_raw : ‖fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x‖ ≤
      8 * (N : ℝ) ^ ε₁ * Ψ + (N : ℝ) ^ ε₁ * Real.sqrt (U / ((N : ℝ) * z.im)) := by
    rw [fluctOp_neg_inv_diag_eq μ hz hmean hLp i x]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
  have hterm1 : 8 * (N : ℝ) ^ ε₁ * Ψ ≤ 8 * (N : ℝ) ^ (2 * ε₁) * Ψ := by gcongr
  have hterm2 : (N : ℝ) ^ ε₁ * Real.sqrt (U / ((N : ℝ) * z.im)) ≤
      Real.sqrt Cd * (N : ℝ) ^ (2 * ε₁) * Ψ := by
    calc (N : ℝ) ^ ε₁ * Real.sqrt (U / ((N : ℝ) * z.im))
        ≤ (N : ℝ) ^ ε₁ * (Real.sqrt Cd * (N : ℝ) ^ ε₁ * Ψ) :=
          mul_le_mul_of_nonneg_left hrt_U (by positivity)
      _ = Real.sqrt Cd * (N : ℝ) ^ (2 * ε₁) * Ψ := by rw [hN2_eq]; ring
  linarith

/-- **Deterministic averaged local law upgrade** from sharp entrywise bounds, `localLawLDEvent`,
and averaged fluctuation control `‖N⁻¹ ∑ Q_i‖ ≤ N^{ε₁} B²`. -/
theorem deterministic_averaged_upgrade {N : ℕ} (hN : 1 ≤ N)
    (μ : BUpIdx N → Measure ℂ) [∀ e, IsProbabilityMeasure (μ e)]
    (hmean : ∀ e : BUpIdx N, ∫ w, w ∂(μ e) = 0)
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) 2 (μ e))
    {c₁ c₂ c₃ cD ε₁ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hcD : 0 < cD)
    (hε₁_nn : 0 ≤ ε₁)
    (hS_lo : ∀ i j, i ≠ j → c₁ / N ≤ wignerVarianceMatrix (Measure.pi μ) i j)
    (hS_hi : ∀ i j, wignerVarianceMatrix (Measure.pi μ) i j ≤ c₂ / N)
    (hS_row : ∀ i, |∑ j : Fin N, wignerVarianceMatrix (Measure.pi μ) i j - 1| ≤ c₃ / N)
    (hN_large : 2 * (c₃ + 2 * c₁) ≤ c₁ * N) (hc₃N : c₃ ≤ N)
    {z : ℂ} (hz : 0 < z.im) (hdenom : cD ≤ ‖semicircleStabilityDenom 0 1 z‖)
    {x : BUpIdx N → ℂ}
    (hld : x ∈ localLawLDEvent z ε₁ (wignerVarianceMatrix (Measure.pi μ)))
    (hU_small : max (bootstrapCd c₁ c₂ c₃ cD) (bootstrapCo c₁ c₂ c₃ cD) *
      (N : ℝ) ^ (2 * ε₁) * localLawPsi N z ≤
        min (c₁ / 24) (min (cD / 4) ((8 * (‖z‖ + 1))⁻¹)))
    (hdiag_sharp : ∀ i : Fin N,
      ‖(hermMatrixOfUpper x - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
        bootstrapCd c₁ c₂ c₃ cD * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z)
    (hoff_sharp : ∀ i j : Fin N, i ≠ j →
      ‖(hermMatrixOfUpper x - z • 1)⁻¹ i j‖ ≤
        bootstrapCo c₁ c₂ c₃ cD * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z / (‖z‖ + 1) ^ 2)
    (havg_fl : ‖((N : ℂ)⁻¹) * ∑ i : Fin N,
        fluctOp (Measure.pi μ) i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x‖ ≤
      (N : ℝ) ^ ε₁ * (max 1 (bootstrapCo c₁ c₂ c₃ cD) * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z) ^ 2) :
    ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (hermMatrixOfUpper x - z • 1)⁻¹ i i -
      resolventTransform (semicircleReal 0 1) z‖ ≤
      bootstrapAvgConst c₁ c₂ c₃ cD * (N : ℝ) ^ (5 * ε₁) * localLawAveragedScale N z := by
  set ν := Measure.pi μ
  set S := wignerVarianceMatrix ν
  set A := hermMatrixOfUpper x
  set G := (A - z • 1)⁻¹
  set m := resolventTransform (semicircleReal 0 1) z
  set Ψ := localLawPsi N z
  set Savg := localLawAveragedScale N z
  set Cd := bootstrapCd c₁ c₂ c₃ cD
  set Co := bootstrapCo c₁ c₂ c₃ cD
  set U := Cd * (N : ℝ) ^ (2 * ε₁) * Ψ
  have hc₂_nn : 0 ≤ c₂ := hc₁.le.trans hc₂
  have hCd_pos : 0 < Cd := bootstrapCd_pos hc₁ hc₂_nn hc₃ hcD
  have hCo_pos : 0 < Co := bootstrapCo_pos c₁ c₂ c₃ cD
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hzp1_pos : 0 < ‖z‖ + 1 := by positivity
  have hzp1_ge1 : (1 : ℝ) ≤ ‖z‖ + 1 := by linarith [norm_nonneg z]
  have hΨ_nn : 0 ≤ Ψ := localLawPsi_nonneg hz.le
  have hSavg_nn : 0 ≤ Savg := localLawAveragedScale_nonneg hz
  have hΨ2 : Ψ ^ 2 ≤ 3 * Savg := localLawPsi_sq_le_three_mul_averagedScale hz
  have hNinv_le : (N : ℝ)⁻¹ ≤ Savg := inv_nat_le_localLawAveragedScale hz
  have hN4_le5 : (N : ℝ) ^ (4 * ε₁) ≤ (N : ℝ) ^ (5 * ε₁) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h1_le5 : (1 : ℝ) ≤ (N : ℝ) ^ (5 * ε₁) := Real.one_le_rpow hN1 (by linarith)
  have hN4_eq : (N : ℝ) ^ (4 * ε₁) = ((N : ℝ) ^ (2 * ε₁)) ^ 2 := by
    rw [sq, ← Real.rpow_add hN_pos]; congr 1; ring
  have hN5_eq : (N : ℝ) ^ (5 * ε₁) = (N : ℝ) ^ ε₁ * ((N : ℝ) ^ (2 * ε₁)) ^ 2 := by
    rw [sq, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
  have hU_le_max : U ≤ max Cd Co * (N : ℝ) ^ (2 * ε₁) * Ψ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hΨ_nn
  have hCo_le_max : Co * (N : ℝ) ^ (2 * ε₁) * Ψ ≤ max Cd Co * (N : ℝ) ^ (2 * ε₁) * Ψ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hΨ_nn
  have hU_small' : U ≤ min (c₁ / 24) (min (cD / 4) ((8 * (‖z‖ + 1))⁻¹)) :=
    hU_le_max.trans hU_small
  have hCo_small : Co * (N : ℝ) ^ (2 * ε₁) * Ψ ≤ (8 * (‖z‖ + 1))⁻¹ :=
    (hCo_le_max.trans hU_small).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hU_c1 : U ≤ c₁ / 24 := hU_small'.trans (min_le_left _ _)
  have hU_cD : U ≤ cD / 4 := hU_small'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hU_z : U ≤ (8 * (‖z‖ + 1))⁻¹ := hU_small'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hU_le1 : U ≤ 1 := hU_z.trans (by rw [inv_le_one_iff₀]; right; linarith)
  have hm_le1 : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
  have hr_sum_le2 (i : Fin N) : ∑ j : Fin N, S i j ≤ 2 := by
    have h1 : ∑ j : Fin N, S i j - 1 ≤ c₃ / N := (abs_le.mp (hS_row i)).2
    have h2 : c₃ / N ≤ 1 := (div_le_one hN_pos).mpr hc₃N
    linarith
  have hGii_lo (i : Fin N) : (2 * (‖z‖ + 1))⁻¹ ≤ ‖G i i‖ := by
    have hm_lo := inv_norm_add_one_le_norm_resolventTransform_semicircleReal_zero_one hz
    have hrev := norm_sub_norm_le m (m - G i i)
    have hsub_eq : m - (m - G i i) = G i i := by ring
    rw [hsub_eq, norm_sub_rev] at hrev
    have h1 : (‖z‖ + 1)⁻¹ - (8 * (‖z‖ + 1))⁻¹ ≤ ‖G i i‖ := by linarith [hdiag_sharp i, hU_z]
    have h2 : (2 * (‖z‖ + 1))⁻¹ ≤ (‖z‖ + 1)⁻¹ - (8 * (‖z‖ + 1))⁻¹ := by
      rw [mul_inv, mul_inv]; linarith [inv_pos.mpr hzp1_pos]
    linarith
  have hGii_hi (i : Fin N) : ‖G i i‖ ≤ 5 / (‖z‖ + 1) := by
    have hm_hi := norm_resolventTransform_semicircleReal_zero_one_le_four_div hz
    have htri : ‖G i i‖ ≤ ‖m‖ + ‖G i i - m‖ := by
      simpa only [add_sub_cancel] using norm_add_le m (G i i - m)
    have h8 : (8 * (‖z‖ + 1))⁻¹ ≤ 1 / (‖z‖ + 1) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hzp1_pos]; linarith
    linarith [hdiag_sharp i, hU_z,
      show 4 / (‖z‖ + 1) + 1 / (‖z‖ + 1) = 5 / (‖z‖ + 1) by ring]
  have hGii_le5 (i : Fin N) : ‖G i i‖ ≤ 5 :=
    (hGii_hi i).trans (div_le_self (by norm_num) hzp1_ge1)
  let u : Fin N → ℂ := fun i ↦ G i i - m
  let Q : Fin N → ℂ := fun i ↦
    fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x
  let Z' : Fin N → ℂ := fun i ↦ schurError ν S z x i
  let ubar : ℂ := ((N : ℂ)⁻¹) * ∑ i : Fin N, u i
  let v : Fin N → ℂ := fun i ↦ u i - ubar
  let r : Fin N → ℝ := fun i ↦ ∑ j : Fin N, S i j
  have hubar_eq : ubar = ((N : ℂ)⁻¹) * ∑ i : Fin N, G i i - m := by
    dsimp only [ubar, u]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
      one_mul]
  have hubar_le : ‖ubar‖ ≤ U := by
    dsimp only [ubar]; rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, u i‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖u i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, U :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hdiag_sharp i) (by positivity)
      _ = U := by simp [← mul_assoc, inv_mul_cancel₀ hN_pos.ne']
  have hv_le (i : Fin N) : ‖v i‖ ≤ 2 * U := by
    have := norm_sub_le (u i) ubar; linarith [hdiag_sharp i, hubar_le]
  have hQ_le (i : Fin N) : ‖Q i‖ ≤ (8 + Real.sqrt Cd) * (N : ℝ) ^ (2 * ε₁) * Ψ :=
    norm_fluctOp_inv_diag_le_sharp hN μ hmean hLp hCd_pos hCo_pos hε₁_nn hz hld hCo_small
      hdiag_sharp hoff_sharp hGii_lo hGii_le5 i
  -- Apply `vectorSemicircle_stability` to get the exact residual identity.
  let BZ : ℝ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i : Fin N ↦ ‖Z' i‖)
  have hBZ : ∀ i : Fin N, ‖Z' i‖ ≤ BZ :=
    fun i ↦ Finset.le_sup' (fun j : Fin N ↦ ‖Z' j‖) (Finset.mem_univ i)
  have hstab := vectorSemicircle_stability hN hc₁ hc₃ hN_large (S : Matrix (Fin N) (Fin N) ℝ)
    (wignerVarianceMatrix_symm ν) (wignerVarianceMatrix_nonneg ν) hS_lo hS_row hz u Z'
    (fun i ↦ schur_vectorSemicircle_eq μ hz hmean hLp x i) hU_c1 hdiag_sharp hBZ
  have hres_eq := hstab.2
  -- Bound each of the 5 pieces of `semicircleResidual 0 1 z (m + ubar)`.
  have hT1 : ‖((N : ℂ)⁻¹) * ∑ i : Fin N, v i * (∑ j : Fin N, (S i j : ℂ) * v j)‖ ≤
      24 * Cd ^ 2 * (N : ℝ) ^ (5 * ε₁) * Savg := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ i : Fin N, v i * (∑ j : Fin N, (S i j : ℂ) * v j)‖ ≤ (N : ℝ) * (8 * U ^ 2) := by
      calc ‖∑ i : Fin N, v i * (∑ j : Fin N, (S i j : ℂ) * v j)‖
          ≤ ∑ i : Fin N, ‖v i * (∑ j : Fin N, (S i j : ℂ) * v j)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin N, (8 * U ^ 2) := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_mul]
            have hin : ‖∑ j : Fin N, (S i j : ℂ) * v j‖ ≤ 4 * U := by
              calc ‖∑ j : Fin N, (S i j : ℂ) * v j‖
                  ≤ ∑ j : Fin N, ‖(S i j : ℂ) * v j‖ := norm_sum_le _ _
                _ ≤ ∑ j : Fin N, S i j * (2 * U) := Finset.sum_le_sum fun j _ ↦ by
                    rw [norm_mul, Complex.norm_real,
                      Real.norm_of_nonneg (wignerVarianceMatrix_nonneg ν i j)]
                    exact mul_le_mul_of_nonneg_left (hv_le j) (wignerVarianceMatrix_nonneg ν i j)
                _ = (∑ j : Fin N, S i j) * (2 * U) := (Finset.sum_mul _ _ _).symm
                _ ≤ 2 * (2 * U) := mul_le_mul_of_nonneg_right (hr_sum_le2 i) (by positivity)
                _ = 4 * U := by ring
            calc ‖v i‖ * ‖∑ j : Fin N, (S i j : ℂ) * v j‖
                ≤ (2 * U) * (4 * U) :=
                  mul_le_mul (hv_le i) hin (norm_nonneg _) (by positivity)
              _ = 8 * U ^ 2 := by ring
        _ = (N : ℝ) * (8 * U ^ 2) := by simp
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, v i * (∑ j : Fin N, (S i j : ℂ) * v j)‖
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (8 * U ^ 2)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 8 * Cd ^ 2 * (N : ℝ) ^ (4 * ε₁) * Ψ ^ 2 := by
          dsimp only [U]; rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul, hN4_eq]; ring
      _ ≤ 8 * Cd ^ 2 * (N : ℝ) ^ (5 * ε₁) * (3 * Savg) := by gcongr
      _ = 24 * Cd ^ 2 * (N : ℝ) ^ (5 * ε₁) * Savg := by ring
  have hT2 : ‖ubar * (((N : ℂ)⁻¹) * ∑ i : Fin N, ((r i - 1 : ℝ) : ℂ) * v i)‖ ≤
      2 * c₃ * (N : ℝ) ^ (5 * ε₁) * Savg := by
    have hsum : ‖∑ i : Fin N, ((r i - 1 : ℝ) : ℂ) * v i‖ ≤ (N : ℝ) * (2 * c₃ * (N : ℝ)⁻¹) := by
      calc ‖∑ i : Fin N, ((r i - 1 : ℝ) : ℂ) * v i‖
          ≤ ∑ i : Fin N, ‖((r i - 1 : ℝ) : ℂ) * v i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin N, (2 * c₃ * (N : ℝ)⁻¹) := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc |r i - 1| * ‖v i‖
                ≤ (c₃ / N) * (2 * 1) :=
                  mul_le_mul (hS_row i) ((hv_le i).trans (by linarith))
                    (norm_nonneg _) (by positivity)
              _ = 2 * c₃ * (N : ℝ)⁻¹ := by ring
        _ = (N : ℝ) * (2 * c₃ * (N : ℝ)⁻¹) := by simp
    have hfac : ‖((N : ℂ)⁻¹) * ∑ i : Fin N, ((r i - 1 : ℝ) : ℂ) * v i‖ ≤
        2 * c₃ * (N : ℝ) ^ (5 * ε₁) * Savg := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, ((r i - 1 : ℝ) : ℂ) * v i‖
          ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (2 * c₃ * (N : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 2 * c₃ * 1 * (N : ℝ)⁻¹ := by
            rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]; ring
        _ ≤ 2 * c₃ * (N : ℝ) ^ (5 * ε₁) * Savg := by gcongr
    rw [norm_mul]
    exact (mul_le_mul (hubar_le.trans hU_le1) hfac (norm_nonneg _) zero_le_one).trans
      (by rw [one_mul])
  have hT35_avg : ‖((N : ℂ)⁻¹) * ∑ i : Fin N, ((r i - 1 : ℝ) : ℂ) * u i‖ ≤
      c₃ * (N : ℝ) ^ (5 * ε₁) * Savg := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ i : Fin N, ((r i - 1 : ℝ) : ℂ) * u i‖ ≤ (N : ℝ) * (c₃ * (N : ℝ)⁻¹) := by
      calc ‖∑ i : Fin N, ((r i - 1 : ℝ) : ℂ) * u i‖
          ≤ ∑ i : Fin N, ‖((r i - 1 : ℝ) : ℂ) * u i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin N, (c₃ * (N : ℝ)⁻¹) := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc |r i - 1| * ‖u i‖
                ≤ (c₃ / N) * 1 :=
                  mul_le_mul (hS_row i) ((hdiag_sharp i).trans hU_le1)
                    (norm_nonneg _) (by positivity)
              _ = c₃ * (N : ℝ)⁻¹ := by ring
        _ = (N : ℝ) * (c₃ * (N : ℝ)⁻¹) := by simp
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, ((r i - 1 : ℝ) : ℂ) * u i‖
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (c₃ * (N : ℝ)⁻¹)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = c₃ * 1 * (N : ℝ)⁻¹ := by
          rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]; ring
      _ ≤ c₃ * (N : ℝ) ^ (5 * ε₁) * Savg := by gcongr
  have hT3 : ‖ubar * (((N : ℂ)⁻¹) * ∑ i : Fin N, ((r i - 1 : ℝ) : ℂ) * u i)‖ ≤
      c₃ * (N : ℝ) ^ (5 * ε₁) * Savg := by
    rw [norm_mul]
    exact (mul_le_mul (hubar_le.trans hU_le1) hT35_avg (norm_nonneg _) zero_le_one).trans
      (by rw [one_mul])
  have hT5 : ‖m * (((N : ℂ)⁻¹) * ∑ i : Fin N, ((r i - 1 : ℝ) : ℂ) * u i)‖ ≤
      c₃ * (N : ℝ) ^ (5 * ε₁) * Savg := by
    rw [norm_mul]
    exact (mul_le_mul hm_le1 hT35_avg (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  -- Term 4: split `(m + u i) * Z' i` into 4 pieces.
  have hT4_split : ((N : ℂ)⁻¹) * ∑ i : Fin N, (m + u i) * Z' i =
      -m * (((N : ℂ)⁻¹) * ∑ i : Fin N, Q i) -
      (((N : ℂ)⁻¹) * ∑ i : Fin N, u i * Q i) +
      (((N : ℂ)⁻¹) * ∑ i : Fin N, G i i * schurDefect S z x i) -
      (((N : ℂ)⁻¹) * ∑ i : Fin N, G i i * (((r i - 1 : ℝ) : ℂ) * m)) := by
    have hpt (i : Fin N) : (m + u i) * Z' i =
        (-m * Q i - u i * Q i) + G i i * schurDefect S z x i -
          G i i * (((r i - 1 : ℝ) : ℂ) * m) := by
      have hG : m + u i = G i i := by dsimp only [u]; ring
      have hZ : Z' i = -Q i + schurDefect S z x i - ((r i - 1 : ℝ) : ℂ) * m :=
        schurError_def ν S z x i
      rw [hZ]; linear_combination -hG * (-Q i + schurDefect S z x i - ((r i - 1 : ℝ) : ℂ) * m)
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    ring
  have hT4a : ‖-m * (((N : ℂ)⁻¹) * ∑ i : Fin N, Q i)‖ ≤
      3 * (max 1 Co) ^ 2 * (N : ℝ) ^ (5 * ε₁) * Savg := by
    rw [norm_mul, norm_neg]
    calc ‖m‖ * ‖((N : ℂ)⁻¹) * ∑ i : Fin N, Q i‖
        ≤ 1 * ((N : ℝ) ^ ε₁ * (max 1 Co * (N : ℝ) ^ (2 * ε₁) * Ψ) ^ 2) :=
          mul_le_mul hm_le1 havg_fl (norm_nonneg _) zero_le_one
      _ = (max 1 Co) ^ 2 * (N : ℝ) ^ (5 * ε₁) * Ψ ^ 2 := by rw [one_mul, hN5_eq]; ring
      _ ≤ (max 1 Co) ^ 2 * (N : ℝ) ^ (5 * ε₁) * (3 * Savg) := by gcongr
      _ = 3 * (max 1 Co) ^ 2 * (N : ℝ) ^ (5 * ε₁) * Savg := by ring
  have hT4b : ‖((N : ℂ)⁻¹) * ∑ i : Fin N, u i * Q i‖ ≤
      3 * Cd * (8 + Real.sqrt Cd) * (N : ℝ) ^ (5 * ε₁) * Savg := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ i : Fin N, u i * Q i‖ ≤
        (N : ℝ) * (Cd * (8 + Real.sqrt Cd) * (N : ℝ) ^ (4 * ε₁) * Ψ ^ 2) := by
      calc ‖∑ i : Fin N, u i * Q i‖
          ≤ ∑ i : Fin N, ‖u i * Q i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin N, (Cd * (8 + Real.sqrt Cd) * (N : ℝ) ^ (4 * ε₁) * Ψ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [norm_mul]
              calc ‖u i‖ * ‖Q i‖
                  ≤ U * ((8 + Real.sqrt Cd) * (N : ℝ) ^ (2 * ε₁) * Ψ) :=
                    mul_le_mul (hdiag_sharp i) (hQ_le i) (norm_nonneg _) (by positivity)
                _ = Cd * (8 + Real.sqrt Cd) * (N : ℝ) ^ (4 * ε₁) * Ψ ^ 2 := by
                    dsimp only [U]; rw [hN4_eq]; ring
        _ = (N : ℝ) * (Cd * (8 + Real.sqrt Cd) * (N : ℝ) ^ (4 * ε₁) * Ψ ^ 2) := by simp
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, u i * Q i‖
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (Cd * (8 + Real.sqrt Cd) * (N : ℝ) ^ (4 * ε₁) * Ψ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = Cd * (8 + Real.sqrt Cd) * (N : ℝ) ^ (4 * ε₁) * Ψ ^ 2 := by
          rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
      _ ≤ Cd * (8 + Real.sqrt Cd) * (N : ℝ) ^ (5 * ε₁) * (3 * Savg) := by gcongr
      _ = 3 * Cd * (8 + Real.sqrt Cd) * (N : ℝ) ^ (5 * ε₁) * Savg := by ring
  have hT4c : ‖((N : ℂ)⁻¹) * ∑ i : Fin N, G i i * schurDefect S z x i‖ ≤
      (25 * c₂ + 60 * Co ^ 2) * (N : ℝ) ^ (5 * ε₁) * Savg := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsd_le (i : Fin N) : ‖schurDefect S z x i‖ ≤
        (5 * c₂ + 12 * Co ^ 2) * (N : ℝ) ^ (5 * ε₁) * Savg := by
      rw [schurDefect_def]
      have hd1 : ‖(S i i : ℂ) * G i i‖ ≤ 5 * c₂ * (N : ℝ) ^ (5 * ε₁) * Savg := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wignerVarianceMatrix_nonneg ν i i)]
        calc S i i * ‖G i i‖
            ≤ (c₂ / N) * 5 := mul_le_mul (hS_hi i i) (hGii_le5 i) (norm_nonneg _) (by positivity)
          _ = 5 * c₂ * 1 * (N : ℝ)⁻¹ := by ring
          _ ≤ 5 * c₂ * (N : ℝ) ^ (5 * ε₁) * Savg := by gcongr
      have hd2 : ‖∑ a ∈ Finset.univ.erase i, (S i a : ℂ) * (G a i * G i a / G i i)‖ ≤
          12 * Co ^ 2 * (N : ℝ) ^ (5 * ε₁) * Savg := by
        have hterm (a : Fin N) (ha : a ∈ Finset.univ.erase i) :
            ‖G a i * G i a / G i i‖ ≤ 2 * Co ^ 2 * (N : ℝ) ^ (4 * ε₁) * Ψ ^ 2 := by
          have hai : a ≠ i := (Finset.mem_erase.mp ha).1
          rw [norm_div, norm_mul]
          calc ‖G a i‖ * ‖G i a‖ / ‖G i i‖
              ≤ ((Co * (N : ℝ) ^ (2 * ε₁) * Ψ / (‖z‖ + 1) ^ 2) *
                  (Co * (N : ℝ) ^ (2 * ε₁) * Ψ / (‖z‖ + 1) ^ 2)) / (2 * (‖z‖ + 1))⁻¹ :=
                div_le_div₀ (by positivity)
                  (mul_le_mul (hoff_sharp a i hai) (hoff_sharp i a hai.symm)
                    (norm_nonneg _) (by positivity))
                  (by positivity) (hGii_lo i)
            _ = (2 * Co ^ 2 * (N : ℝ) ^ (4 * ε₁) * Ψ ^ 2) / (‖z‖ + 1) ^ 3 := by
                rw [hN4_eq]; field_simp [hzp1_pos.ne']
            _ ≤ 2 * Co ^ 2 * (N : ℝ) ^ (4 * ε₁) * Ψ ^ 2 :=
                div_le_self (by positivity) (one_le_pow₀ hzp1_ge1)
        calc ‖∑ a ∈ Finset.univ.erase i, (S i a : ℂ) * (G a i * G i a / G i i)‖
            ≤ ∑ a ∈ Finset.univ.erase i, ‖(S i a : ℂ) * (G a i * G i a / G i i)‖ := norm_sum_le _ _
          _ ≤ ∑ a ∈ Finset.univ.erase i, S i a * (2 * Co ^ 2 * (N : ℝ) ^ (4 * ε₁) * Ψ ^ 2) :=
              Finset.sum_le_sum fun a ha ↦ by
                rw [norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (wignerVarianceMatrix_nonneg ν i a)]
                exact mul_le_mul_of_nonneg_left (hterm a ha) (wignerVarianceMatrix_nonneg ν i a)
          _ = (∑ a ∈ Finset.univ.erase i, S i a) * (2 * Co ^ 2 * (N : ℝ) ^ (4 * ε₁) * Ψ ^ 2) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ 2 * (2 * Co ^ 2 * (N : ℝ) ^ (4 * ε₁) * Ψ ^ 2) :=
              mul_le_mul_of_nonneg_right
                ((Finset.sum_le_univ_sum_of_nonneg fun a ↦ wignerVarianceMatrix_nonneg ν i a).trans
                  (hr_sum_le2 i)) (by positivity)
          _ = 4 * Co ^ 2 * (N : ℝ) ^ (4 * ε₁) * Ψ ^ 2 := by ring
          _ ≤ 4 * Co ^ 2 * (N : ℝ) ^ (5 * ε₁) * (3 * Savg) := by gcongr
          _ = 12 * Co ^ 2 * (N : ℝ) ^ (5 * ε₁) * Savg := by ring
      linarith [norm_add_le ((S i i : ℂ) * G i i)
        (∑ a ∈ Finset.univ.erase i, (S i a : ℂ) * (G a i * G i a / G i i))]
    have hsum : ‖∑ i : Fin N, G i i * schurDefect S z x i‖ ≤
        (N : ℝ) * ((25 * c₂ + 60 * Co ^ 2) * (N : ℝ) ^ (5 * ε₁) * Savg) := by
      calc ‖∑ i : Fin N, G i i * schurDefect S z x i‖
          ≤ ∑ i : Fin N, ‖G i i * schurDefect S z x i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin N, ((25 * c₂ + 60 * Co ^ 2) * (N : ℝ) ^ (5 * ε₁) * Savg) :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [norm_mul]
              calc ‖G i i‖ * ‖schurDefect S z x i‖
                  ≤ 5 * ((5 * c₂ + 12 * Co ^ 2) * (N : ℝ) ^ (5 * ε₁) * Savg) :=
                    mul_le_mul (hGii_le5 i) (hsd_le i) (norm_nonneg _) (by norm_num)
                _ = (25 * c₂ + 60 * Co ^ 2) * (N : ℝ) ^ (5 * ε₁) * Savg := by ring
        _ = (N : ℝ) * ((25 * c₂ + 60 * Co ^ 2) * (N : ℝ) ^ (5 * ε₁) * Savg) := by simp
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, G i i * schurDefect S z x i‖
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ((25 * c₂ + 60 * Co ^ 2) * (N : ℝ) ^ (5 * ε₁) * Savg)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (25 * c₂ + 60 * Co ^ 2) * (N : ℝ) ^ (5 * ε₁) * Savg := by
          rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  have hT4d : ‖((N : ℂ)⁻¹) * ∑ i : Fin N, G i i * (((r i - 1 : ℝ) : ℂ) * m)‖ ≤
      5 * c₃ * (N : ℝ) ^ (5 * ε₁) * Savg := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ i : Fin N, G i i * (((r i - 1 : ℝ) : ℂ) * m)‖ ≤
        (N : ℝ) * (5 * c₃ * (N : ℝ)⁻¹) := by
      calc ‖∑ i : Fin N, G i i * (((r i - 1 : ℝ) : ℂ) * m)‖
          ≤ ∑ i : Fin N, ‖G i i * (((r i - 1 : ℝ) : ℂ) * m)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin N, (5 * c₃ * (N : ℝ)⁻¹) := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc ‖G i i‖ * (|r i - 1| * ‖m‖)
                ≤ 5 * ((c₃ / N) * 1) :=
                  mul_le_mul (hGii_le5 i)
                    (mul_le_mul (hS_row i) hm_le1 (norm_nonneg _) (by positivity))
                    (by positivity) (by norm_num)
              _ = 5 * c₃ * (N : ℝ)⁻¹ := by ring
        _ = (N : ℝ) * (5 * c₃ * (N : ℝ)⁻¹) := by simp
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, G i i * (((r i - 1 : ℝ) : ℂ) * m)‖
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (5 * c₃ * (N : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 5 * c₃ * 1 * (N : ℝ)⁻¹ := by
          rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]; ring
      _ ≤ 5 * c₃ * (N : ℝ) ^ (5 * ε₁) * Savg := by gcongr
  have hT4 : ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (m + u i) * Z' i‖ ≤
      (3 * (max 1 Co) ^ 2 + 3 * Cd * (8 + Real.sqrt Cd) + 25 * c₂ + 60 * Co ^ 2 + 5 * c₃) *
        (N : ℝ) ^ (5 * ε₁) * Savg := by
    rw [hT4_split]
    exact ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)).trans
      (by linarith [hT4a, hT4b, hT4c, hT4d])
  have hres_le : ‖semicircleResidual 0 1 z (m + ubar)‖ ≤
      (24 * Cd ^ 2 + 9 * c₃ + 3 * (max 1 Co) ^ 2 +
        3 * Cd * (8 + Real.sqrt Cd) + 25 * c₂ + 60 * Co ^ 2) *
        (N : ℝ) ^ (5 * ε₁) * Savg := by
    rw [hres_eq]
    refine ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
        (by rw [norm_neg]) le_rfl)) le_rfl)) le_rfl)) le_rfl)).trans ?_
    linarith [hT1, hT2, hT3, hT4, hT5]
  have hstab2 : ‖ubar‖ ≤ 2 * ‖semicircleResidual 0 1 z (m + ubar)‖ /
      ‖semicircleStabilityDenom 0 1 z‖ := by
    have hsub : (m + ubar) - resolventTransform (semicircleReal 0 1) z = ubar := by
      dsimp only [m]; ring
    have hsmall_ubar : ((1 : ℝ≥0) : ℝ) * ‖(m + ubar) - resolventTransform (semicircleReal 0 1) z‖ ≤
        ‖semicircleStabilityDenom 0 1 z‖ / 2 := by
      rw [hsub]; simp only [NNReal.coe_one, one_mul]; linarith [hubar_le, hU_cD, hdenom]
    simpa only [hsub] using norm_sub_resolventTransform_semicircleReal_le_two_mul_div hz hsmall_ubar
  rw [← hubar_eq]
  calc ‖ubar‖
      ≤ 2 * ‖semicircleResidual 0 1 z (m + ubar)‖ / ‖semicircleStabilityDenom 0 1 z‖ := hstab2
    _ ≤ 2 * ((24 * Cd ^ 2 + 9 * c₃ + 3 * (max 1 Co) ^ 2 +
          3 * Cd * (8 + Real.sqrt Cd) + 25 * c₂ + 60 * Co ^ 2) *
          (N : ℝ) ^ (5 * ε₁) * Savg) / cD :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hres_le (by norm_num)) hcD hdenom
    _ = bootstrapAvgConst c₁ c₂ c₃ cD * (N : ℝ) ^ (5 * ε₁) * Savg := by
        unfold bootstrapAvgConst; dsimp only [Cd, Co]; ring

/-- Deterministic Lipschitz transfer of diagonal, off-diagonal, and averaged local semicircle
bounds from a net point `z₀` to a nearby spectral parameter `z` with `0 ≤ Im z - Im z₀ ≤ N⁻⁴`
and `|Re z - Re z₀| ≤ N⁻⁴`. -/
theorem localLaw_lipschitz_transfer {N : ℕ} (hN : 1 ≤ N)
    {γ Y₀ ε ε₁ Cd Co Ca : ℝ} (hγ_nn : 0 ≤ γ) (hY₀ : 1 ≤ Y₀)
    (hCd_pos : 0 < Cd) (hCo_pos : 0 < Co) (hCa_pos : 0 < Ca)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z z₀ : ℂ} (hz0_im : (N : ℝ) ^ (-(1 - γ)) ≤ z₀.im)
    (hz_ge : z₀.im ≤ z.im) (hz_im_diff : z.im - z₀.im ≤ (N : ℝ) ^ (-4 : ℝ))
    (hz_re_diff : |z.re - z₀.re| ≤ (N : ℝ) ^ (-4 : ℝ))
    (hz_re : |z.re| ≤ Real.sqrt N) (hz_im_hi : z.im ≤ Y₀)
    (hN_lip : 2 * (Y₀ + 2) ^ 2 ≤ Real.sqrt N)
    (hC_small : (4 + 3 * Cd + 12 * Co + 4 * Ca) * (N : ℝ) ^ (5 * ε₁) ≤ (N : ℝ) ^ ε)
    (hε₁_nn : 0 ≤ ε₁)
    (hdiag0 : ∀ i : Fin N,
      ‖(A - z₀ • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z₀‖ ≤
        Cd * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z₀)
    (hoff0 : ∀ i j : Fin N, i ≠ j →
      ‖(A - z₀ • 1)⁻¹ i j‖ ≤
        Co * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z₀ / (‖z₀‖ + 1) ^ 2)
    (havg0 : ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z₀ • 1)⁻¹ i i -
        resolventTransform (semicircleReal 0 1) z₀‖ ≤
      Ca * (N : ℝ) ^ (5 * ε₁) * localLawAveragedScale N z₀) :
    (∀ i : Fin N,
      ‖(A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
        (N : ℝ) ^ ε * localLawPsi N z) ∧
    (∀ i j : Fin N, i ≠ j →
      ‖(A - z • 1)⁻¹ i j‖ ≤ (N : ℝ) ^ ε * localLawPsi N z / (‖z‖ + 1) ^ 2) ∧
    ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z • 1)⁻¹ i i -
        resolventTransform (semicircleReal 0 1) z‖ ≤
      (N : ℝ) ^ ε * localLawAveragedScale N z := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hz0_inv : (N : ℝ)⁻¹ ≤ z₀.im := by
    have h1 : (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one (N : ℝ)).symm
    rw [h1]
    exact (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans hz0_im
  have hz0_pos : 0 < z₀.im := lt_of_lt_of_le (inv_pos.mpr hN_pos) hz0_inv
  have hz_pos : 0 < z.im := lt_of_lt_of_le hz0_pos hz_ge
  have hdist : ‖z - z₀‖ ≤ 2 * (N : ℝ) ^ (-4 : ℝ) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (z - z₀)
    have h2 : |(z - z₀).im| ≤ (N : ℝ) ^ (-4 : ℝ) := by
      simp only [sub_im]; rw [abs_of_nonneg (by linarith)]; exact hz_im_diff
    simp only [sub_re] at h1; linarith
  have hN_neg4 : (N : ℝ) ^ (-4 : ℝ) = ((N : ℝ) ^ 4)⁻¹ := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le, Real.rpow_natCast]
  have hN_neg2 : 2 * (N : ℝ) ^ (-4 : ℝ) / (z.im * z₀.im) ≤ 2 * ((N : ℝ) ^ 2)⁻¹ := by
    have hprod : ((N : ℝ) ^ 2)⁻¹ ≤ z.im * z₀.im := by
      rw [sq, mul_inv]
      exact mul_le_mul (hz0_inv.trans hz_ge) hz0_inv (inv_nonneg.mpr hN_pos.le) hz_pos.le
    calc 2 * (N : ℝ) ^ (-4 : ℝ) / (z.im * z₀.im)
        ≤ 2 * ((N : ℝ) ^ 4)⁻¹ / ((N : ℝ) ^ 2)⁻¹ := by
          rw [hN_neg4]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
      _ = 2 * ((N : ℝ) ^ 2)⁻¹ := by field_simp [hN_pos.ne']
  have hlip_G (a b : Fin N) : ‖(A - z • 1)⁻¹ a b - (A - z₀ • 1)⁻¹ a b‖ ≤ 2 * ((N : ℝ) ^ 2)⁻¹ := by
    have h := norm_minorRes_sub_le hA ∅ hz_pos hz0_pos a b
    rw [bMinRes_empty, bMinRes_empty] at h
    exact h.trans ((div_le_div_of_nonneg_right hdist (mul_pos hz_pos hz0_pos).le).trans hN_neg2)
  have hlip_m : ‖resolventTransform (semicircleReal 0 1) z -
      resolventTransform (semicircleReal 0 1) z₀‖ ≤ 2 * ((N : ℝ) ^ 2)⁻¹ :=
    (bulk_norm_resTrans_scReal_sub_le hz_pos hz0_pos).trans
      ((div_le_div_of_nonneg_right hdist (mul_pos hz_pos hz0_pos).le).trans hN_neg2)
  have him_ratio : z.im ≤ 2 * z₀.im := by
    have h4 : (N : ℝ) ^ (-4 : ℝ) ≤ (N : ℝ)⁻¹ := by
      rw [hN_neg4]
      exact inv_anti₀ hN_pos (by calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1 (by norm_num))
    linarith
  have hNy_ratio : ((N : ℝ) * z₀.im)⁻¹ ≤ 2 * ((N : ℝ) * z.im)⁻¹ := by
    rw [show 2 * ((N : ℝ) * z.im)⁻¹ = ((N : ℝ) * z.im / 2)⁻¹ by field_simp [hN_pos.ne', hz_pos.ne']]
    exact inv_anti₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_left him_ratio hN_pos.le])
  have hm0_im : (resolventTransform (semicircleReal 0 1) z₀).im ≤
      (resolventTransform (semicircleReal 0 1) z).im + 2 * ((N : ℝ) ^ 2)⁻¹ := by
    have hsub : (resolventTransform (semicircleReal 0 1) z₀).im -
        (resolventTransform (semicircleReal 0 1) z).im ≤
        ‖resolventTransform (semicircleReal 0 1) z -
          resolventTransform (semicircleReal 0 1) z₀‖ := by
      have : (resolventTransform (semicircleReal 0 1) z₀ -
          resolventTransform (semicircleReal 0 1) z).im ≤
          ‖resolventTransform (semicircleReal 0 1) z₀ -
            resolventTransform (semicircleReal 0 1) z‖ :=
        (le_abs_self _).trans (Complex.abs_im_le_norm _)
      rw [norm_sub_rev] at this; simpa using this
    linarith
  have hN2_le_N1 : ((N : ℝ) ^ 2)⁻¹ ≤ (N : ℝ)⁻¹ :=
    inv_anti₀ hN_pos (by rw [sq]; exact le_mul_of_one_le_right hN_pos.le hN1)
  have hdiv_im : (resolventTransform (semicircleReal 0 1) z₀).im / ((N : ℝ) * z₀.im) ≤
      2 * ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) + 2 * (N : ℝ)⁻¹ := by
    have h1 : (resolventTransform (semicircleReal 0 1) z₀).im / ((N : ℝ) * z₀.im) ≤
        ((resolventTransform (semicircleReal 0 1) z).im + 2 * ((N : ℝ) ^ 2)⁻¹) *
          ((N : ℝ) * z₀.im)⁻¹ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hm0_im (by positivity)
    have h2 : (resolventTransform (semicircleReal 0 1) z).im * ((N : ℝ) * z₀.im)⁻¹ ≤
        2 * ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) := by
      have hm_nn : 0 ≤ (resolventTransform (semicircleReal 0 1) z).im :=
        (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz_pos).le
      calc (resolventTransform (semicircleReal 0 1) z).im * ((N : ℝ) * z₀.im)⁻¹
          ≤ (resolventTransform (semicircleReal 0 1) z).im * (2 * ((N : ℝ) * z.im)⁻¹) :=
            mul_le_mul_of_nonneg_left hNy_ratio hm_nn
        _ = 2 * ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) := by
            rw [div_eq_mul_inv]; ring
    have h3 : 2 * ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * z₀.im)⁻¹ ≤ 2 * (N : ℝ)⁻¹ := by
      have hNz0 : (1 : ℝ) ≤ (N : ℝ) * z₀.im := by
        calc (1 : ℝ) = (N : ℝ) * (N : ℝ)⁻¹ := (mul_inv_cancel₀ hN_pos.ne').symm
          _ ≤ (N : ℝ) * z₀.im := mul_le_mul_of_nonneg_left hz0_inv hN_pos.le
      have hinv1 : ((N : ℝ) * z₀.im)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr hNz0
      calc 2 * ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * z₀.im)⁻¹
          ≤ 2 * (N : ℝ)⁻¹ * 1 := by gcongr
        _ = 2 * (N : ℝ)⁻¹ := mul_one _
    linarith [mul_add ((N : ℝ) * z₀.im)⁻¹ (resolventTransform (semicircleReal 0 1) z).im
      (2 * ((N : ℝ) ^ 2)⁻¹)]
  have hSavg_ratio : localLawAveragedScale N z₀ ≤ 4 * localLawAveragedScale N z := by
    rw [localLawAveragedScale_def, localLawAveragedScale_def]
    have hsq : ((N : ℝ) * z₀.im)⁻¹ ^ 2 ≤ 4 * ((N : ℝ) * z.im)⁻¹ ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hNy_ratio 2
      linarith [show (2 * ((N : ℝ) * z.im)⁻¹) ^ 2 = 4 * ((N : ℝ) * z.im)⁻¹ ^ 2 by ring]
    have hm_nn : 0 ≤ (resolventTransform (semicircleReal 0 1) z).im :=
      (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero (semicircleReal 0 1)) hz_pos).le
    linarith [inv_nonneg.mpr hN_pos.le, div_nonneg hm_nn (mul_pos hN_pos hz_pos).le]
  have hPsi_ratio : localLawPsi N z₀ ≤ 3 * localLawPsi N z := by
    rw [localLawPsi_def, localLawPsi_def]
    have hrt : Real.sqrt ((resolventTransform (semicircleReal 0 1) z₀).im / ((N : ℝ) * z₀.im)) ≤
        2 * Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
          2 * (Real.sqrt N)⁻¹ := by
      have hm_nn : 0 ≤ (resolventTransform (semicircleReal 0 1) z).im :=
        (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero (semicircleReal 0 1)) hz_pos).le
      have hrt2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc Real.sqrt ((resolventTransform (semicircleReal 0 1) z₀).im / ((N : ℝ) * z₀.im))
          ≤ Real.sqrt (2 * ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
              2 * (N : ℝ)⁻¹) := Real.sqrt_le_sqrt hdiv_im
        _ ≤ Real.sqrt (2 * ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im))) +
              Real.sqrt (2 * (N : ℝ)⁻¹) := sqrt_add_le (by positivity) (by positivity)
        _ = Real.sqrt 2 *
              Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
              Real.sqrt 2 * (Real.sqrt N)⁻¹ := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), Real.sqrt_inv]
        _ ≤ 2 * Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
              2 * (Real.sqrt N)⁻¹ := by gcongr
    linarith [inv_nonneg.mpr hsq_pos.le,
      Real.sqrt_nonneg ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)),
      inv_nonneg.mpr (mul_pos hN_pos hz_pos).le]
  have hnorm_ratio : ((‖z₀‖ + 1) ^ 2)⁻¹ ≤ 4 * ((‖z‖ + 1) ^ 2)⁻¹ := by
    have h1 : ‖z‖ + 1 ≤ 2 * (‖z₀‖ + 1) := by
      have hd1 : ‖z - z₀‖ ≤ 1 := by
        have hN2 : (2 : ℝ) ≤ (N : ℝ) ^ 4 := by
          have hsq4 : (2 : ℝ) ≤ Real.sqrt N := by
            calc (2 : ℝ) = 2 * 1 ^ 2 := by norm_num
              _ ≤ 2 * (Y₀ + 2) ^ 2 := by gcongr; linarith
              _ ≤ Real.sqrt N := hN_lip
          have hN4 : (4 : ℝ) ≤ N := by
            have := pow_le_pow_left₀ (by norm_num) hsq4 2
            rw [Real.sq_sqrt hN_pos.le] at this; linarith
          calc (2 : ℝ) ≤ (N : ℝ) := by linarith
            _ = (N : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
        rw [hN_neg4] at hdist
        exact hdist.trans (by rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hN2)
      have htri : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by
        simpa only [add_sub_cancel] using norm_add_le z₀ (z - z₀)
      linarith [norm_nonneg z₀]
    have hsq : (‖z‖ + 1) ^ 2 ≤ 4 * (‖z₀‖ + 1) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h1 2
      linarith [show (2 * (‖z₀‖ + 1)) ^ 2 = 4 * (‖z₀‖ + 1) ^ 2 by ring]
    rw [show 4 * ((‖z‖ + 1) ^ 2)⁻¹ = ((‖z‖ + 1) ^ 2 / 4)⁻¹ by
      field_simp [(by positivity : (0 : ℝ) < ‖z‖ + 1).ne']]
    exact inv_anti₀ (by positivity) (by linarith)
  have h1_le5 : (1 : ℝ) ≤ (N : ℝ) ^ (5 * ε₁) := Real.one_le_rpow hN1 (by linarith)
  have h2_le5 : (N : ℝ) ^ (2 * ε₁) ≤ (N : ℝ) ^ (5 * ε₁) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hΨ_nn : 0 ≤ localLawPsi N z := localLawPsi_nonneg hz_pos.le
  have hSavg_nn : 0 ≤ localLawAveragedScale N z := localLawAveragedScale_nonneg hz_pos
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · have htri : ‖(A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
        ‖(A - z₀ • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z₀‖ +
          ‖(A - z • 1)⁻¹ i i - (A - z₀ • 1)⁻¹ i i‖ +
          ‖resolventTransform (semicircleReal 0 1) z -
            resolventTransform (semicircleReal 0 1) z₀‖ := by
      have heq : (A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z =
          ((A - z₀ • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z₀) +
            ((A - z • 1)⁻¹ i i - (A - z₀ • 1)⁻¹ i i) -
            (resolventTransform (semicircleReal 0 1) z -
              resolventTransform (semicircleReal 0 1) z₀) := by ring
      rw [heq]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h4 : 4 * ((N : ℝ) ^ 2)⁻¹ ≤ 4 * localLawPsi N z := by
      calc 4 * ((N : ℝ) ^ 2)⁻¹ ≤ 4 * (N : ℝ)⁻¹ := by gcongr
        _ ≤ 4 * localLawPsi N z := by gcongr; exact inv_nat_le_localLawPsi hN hz_pos.le
    calc ‖(A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖
        ≤ Cd * (N : ℝ) ^ (2 * ε₁) * (3 * localLawPsi N z) + 4 * localLawPsi N z := by
          have := mul_le_mul_of_nonneg_left hPsi_ratio (by positivity : 0 ≤ Cd * (N : ℝ) ^ (2 * ε₁))
          linarith [hdiag0 i, hlip_G i i, hlip_m]
      _ = (3 * Cd * (N : ℝ) ^ (2 * ε₁) + 4) * localLawPsi N z := by ring
      _ ≤ (4 + 3 * Cd + 12 * Co + 4 * Ca) * (N : ℝ) ^ (5 * ε₁) * localLawPsi N z := by
          have h1 : 3 * Cd * (N : ℝ) ^ (2 * ε₁) ≤ 3 * Cd * (N : ℝ) ^ (5 * ε₁) := by gcongr
          have h2 : (4 : ℝ) ≤ 4 * (N : ℝ) ^ (5 * ε₁) := by linarith
          have h3 : 0 ≤ (12 * Co + 4 * Ca) * (N : ℝ) ^ (5 * ε₁) := by positivity
          have hc : 3 * Cd * (N : ℝ) ^ (2 * ε₁) + 4 ≤
              (4 + 3 * Cd + 12 * Co + 4 * Ca) * (N : ℝ) ^ (5 * ε₁) := by linarith
          exact mul_le_mul_of_nonneg_right hc hΨ_nn
      _ ≤ (N : ℝ) ^ ε * localLawPsi N z := mul_le_mul_of_nonneg_right hC_small hΨ_nn
  · have htri : ‖(A - z • 1)⁻¹ i j‖ ≤
        ‖(A - z₀ • 1)⁻¹ i j‖ + ‖(A - z • 1)⁻¹ i j - (A - z₀ • 1)⁻¹ i j‖ := by
      simpa only [add_sub_cancel] using
        norm_add_le ((A - z₀ • 1)⁻¹ i j) ((A - z • 1)⁻¹ i j - (A - z₀ • 1)⁻¹ i j)
    have hzp1_le : ‖z‖ + 1 ≤ (Y₀ + 2) * Real.sqrt N := by
      have hsq1 : (1 : ℝ) ≤ Real.sqrt N := by
        rw [Real.one_le_sqrt]; exact hN1
      have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_pos hz_pos] at h1
      calc ‖z‖ + 1 ≤ |z.re| + z.im + 1 := by linarith
        _ ≤ Real.sqrt N + (Y₀ + 1) := by linarith
        _ ≤ Real.sqrt N + (Y₀ + 1) * Real.sqrt N := by
            gcongr; exact le_mul_of_one_le_right (by positivity) hsq1
        _ = (Y₀ + 2) * Real.sqrt N := by ring
    have hlip_off : 2 * ((N : ℝ) ^ 2)⁻¹ ≤ localLawPsi N z / (‖z‖ + 1) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      calc 2 * ((N : ℝ) ^ 2)⁻¹ * (‖z‖ + 1) ^ 2
          ≤ 2 * ((N : ℝ) ^ 2)⁻¹ * ((Y₀ + 2) * Real.sqrt N) ^ 2 := by gcongr
        _ = (2 * (Y₀ + 2) ^ 2) * (N : ℝ)⁻¹ := by
            rw [mul_pow, Real.sq_sqrt hN_pos.le]; field_simp [hN_pos.ne']
        _ ≤ Real.sqrt N * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hN_lip (by positivity)
        _ = (Real.sqrt N)⁻¹ := by
            field_simp [hN_pos.ne', hsq_pos.ne']; exact Real.sq_sqrt hN_pos.le
        _ ≤ localLawPsi N z := inv_sqrt_le_localLawPsi hz_pos.le
    have h0' : Co * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z₀ / (‖z₀‖ + 1) ^ 2 ≤
        12 * Co * (N : ℝ) ^ (2 * ε₁) * (localLawPsi N z / (‖z‖ + 1) ^ 2) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      calc Co * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z₀ * ((‖z₀‖ + 1) ^ 2)⁻¹
          ≤ Co * (N : ℝ) ^ (2 * ε₁) * (3 * localLawPsi N z) * (4 * ((‖z‖ + 1) ^ 2)⁻¹) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hPsi_ratio (by positivity)) hnorm_ratio
              (by positivity) (by positivity)
        _ = 12 * Co * (N : ℝ) ^ (2 * ε₁) * (localLawPsi N z * ((‖z‖ + 1) ^ 2)⁻¹) := by ring
    calc ‖(A - z • 1)⁻¹ i j‖
        ≤ 12 * Co * (N : ℝ) ^ (2 * ε₁) * (localLawPsi N z / (‖z‖ + 1) ^ 2) +
            localLawPsi N z / (‖z‖ + 1) ^ 2 := by linarith [hoff0 i j hij, hlip_G i j]
      _ = (12 * Co * (N : ℝ) ^ (2 * ε₁) + 1) * (localLawPsi N z / (‖z‖ + 1) ^ 2) := by ring
      _ ≤ (4 + 3 * Cd + 12 * Co + 4 * Ca) * (N : ℝ) ^ (5 * ε₁) *
            (localLawPsi N z / (‖z‖ + 1) ^ 2) := by
          have h1 : 12 * Co * (N : ℝ) ^ (2 * ε₁) ≤ 12 * Co * (N : ℝ) ^ (5 * ε₁) := by gcongr
          have h2 : (1 : ℝ) ≤ 4 * (N : ℝ) ^ (5 * ε₁) := by linarith
          have h3 : 0 ≤ (3 * Cd + 4 * Ca) * (N : ℝ) ^ (5 * ε₁) := by positivity
          have hc : 12 * Co * (N : ℝ) ^ (2 * ε₁) + 1 ≤
              (4 + 3 * Cd + 12 * Co + 4 * Ca) * (N : ℝ) ^ (5 * ε₁) := by linarith
          exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ (N : ℝ) ^ ε * (localLawPsi N z / (‖z‖ + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right hC_small (by positivity)
      _ = (N : ℝ) ^ ε * localLawPsi N z / (‖z‖ + 1) ^ 2 := by ring
  · have havg_lip : ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z • 1)⁻¹ i i -
        ((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z₀ • 1)⁻¹ i i‖ ≤ 2 * ((N : ℝ) ^ 2)⁻¹ := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, ((A - z • 1)⁻¹ i i - (A - z₀ • 1)⁻¹ i i)‖
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(A - z • 1)⁻¹ i i - (A - z₀ • 1)⁻¹ i i‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (2 * ((N : ℝ) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hlip_G i i) (by positivity)
        _ = 2 * ((N : ℝ) ^ 2)⁻¹ := by simp [← mul_assoc, inv_mul_cancel₀ hN_pos.ne']
    have htri : ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) z‖ ≤
        ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z₀ • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) z₀‖ +
        ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z • 1)⁻¹ i i -
          ((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z₀ • 1)⁻¹ i i‖ +
        ‖resolventTransform (semicircleReal 0 1) z -
          resolventTransform (semicircleReal 0 1) z₀‖ := by
      have heq : ((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z • 1)⁻¹ i i -
            resolventTransform (semicircleReal 0 1) z =
          (((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z₀ • 1)⁻¹ i i -
            resolventTransform (semicircleReal 0 1) z₀) +
          (((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z • 1)⁻¹ i i -
            ((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z₀ • 1)⁻¹ i i) -
          (resolventTransform (semicircleReal 0 1) z -
            resolventTransform (semicircleReal 0 1) z₀) := by ring
      rw [heq]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h4 : 4 * ((N : ℝ) ^ 2)⁻¹ ≤ 4 * localLawAveragedScale N z := by
      calc 4 * ((N : ℝ) ^ 2)⁻¹ ≤ 4 * (N : ℝ)⁻¹ := by gcongr
        _ ≤ 4 * localLawAveragedScale N z := by
          gcongr; exact inv_nat_le_localLawAveragedScale hz_pos
    calc ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z • 1)⁻¹ i i -
            resolventTransform (semicircleReal 0 1) z‖
        ≤ Ca * (N : ℝ) ^ (5 * ε₁) * (4 * localLawAveragedScale N z) +
            4 * localLawAveragedScale N z := by
          have := mul_le_mul_of_nonneg_left hSavg_ratio
            (by positivity : 0 ≤ Ca * (N : ℝ) ^ (5 * ε₁))
          linarith [havg0, havg_lip, hlip_m]
      _ = (4 * Ca * (N : ℝ) ^ (5 * ε₁) + 4) * localLawAveragedScale N z := by ring
      _ ≤ (4 + 3 * Cd + 12 * Co + 4 * Ca) * (N : ℝ) ^ (5 * ε₁) * localLawAveragedScale N z := by
          have h2 : (4 : ℝ) ≤ 4 * (N : ℝ) ^ (5 * ε₁) := by linarith
          have h3 : 0 ≤ (3 * Cd + 12 * Co) * (N : ℝ) ^ (5 * ε₁) := by positivity
          have hc : 4 * Ca * (N : ℝ) ^ (5 * ε₁) + 4 ≤
              (4 + 3 * Cd + 12 * Co + 4 * Ca) * (N : ℝ) ^ (5 * ε₁) := by linarith
          exact mul_le_mul_of_nonneg_right hc hSavg_nn
      _ ≤ (N : ℝ) ^ ε * localLawAveragedScale N z := mul_le_mul_of_nonneg_right hC_small hSavg_nn

end DeterministicVertical


end ProbabilityTheory
