/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Quasiconformal.CurveFamily

/-!
# Admissible Densities and the Conformal $p$-Modulus

This module develops admissible measurable densities $\mathrm{Adm}(\Gamma)$ and the variational
$p$-modulus $M_p^\mu(\Gamma)$ of curve families in general metric measure spaces (under standard
Lean axioms), establishing minorization and subset monotonicity, endpoint reversal symmetry,
empty-family vanishing, outer-measure countable subadditivity, and Fuglede's characterization of
curve families of $p$-modulus zero, together with Euclidean $\mathbb{R}^n$ conformal $p$-modulus
specializations.

## Main declarations

- `PaperLib.MeasureTheory.admissibleDensities`, `PaperLib.MeasureTheory.curvePModulus`,
  `PaperLib.MeasureTheory.curvePModulusReal`: admissible densities and the metric-measure
  $p$-modulus.
- `PaperLib.MeasureTheory.curvePModulus_le_of_minorized`,
  `PaperLib.MeasureTheory.curvePModulus_iUnion_le`,
  `PaperLib.MeasureTheory.curvePModulus_eq_zero_iff`: minorization monotonicity, countable
  subadditivity, and Fuglede's zero-modulus theorem.
- `PaperLib.MeasureTheory.conformalPModulusExt`, `PaperLib.MeasureTheory.conformalPModulus`,
  `PaperLib.MeasureTheory.conformalModulusExt`, `PaperLib.MeasureTheory.conformalModulus`:
  Euclidean $\mathbb{R}^n$ conformal $p$-modulus specializations.

## References

- Bent Fuglede, *Extremal length and functional completion*, Acta Math. 98 (1957), 171–219,
  DOI: `10.1007/bf02404474`.
- Jussi Väisälä, *Lectures on $n$-Dimensional Quasiconformal Mappings*, Lecture Notes in Math.
  229, Springer, Berlin–Heidelberg, 1971, DOI: `10.1007/bfb0061216`.
- Juha Heinonen, *Lectures on Analysis on Metric Spaces*, Universitext, Springer, New York, 2001,
  DOI: `10.1007/978-1-4613-0131-8`.
-/

public section

open Set Metric MeasureTheory
open scoped ENNReal

namespace PaperLib.MeasureTheory

section MetricMeasureModulus

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The set $\mathrm{Adm}(\Gamma)$ of measurable extended-real densities
$\rho : X \to [0, \infty]$ with $\int_\gamma \rho \, ds \ge 1$ on rectifiable
$\gamma \in \Gamma$. -/
@[expose] def admissibleDensities (Γ : Set (ℝ → X)) : Set (X → ℝ≥0∞) :=
  {ρ | Measurable ρ ∧ ∀ γ ∈ Γ, Metric.IsRectifiableCurve γ → 1 ≤ curveELIntegral ρ γ}

/-- Membership characterization for `PaperLib.MeasureTheory.admissibleDensities`. -/
theorem mem_admissibleDensities_iff {Γ : Set (ℝ → X)} {ρ : X → ℝ≥0∞} :
    ρ ∈ admissibleDensities Γ ↔
      Measurable ρ ∧ ∀ γ ∈ Γ, Metric.IsRectifiableCurve γ → 1 ≤ curveELIntegral ρ γ := Iff.rfl

/-- Lifting a measurable real density $\rho : X \to \mathbb{R}$ via `ENNReal.ofReal` produces an
admissible density whenever `curveLIntegral ρ γ ≥ 1` on rectifiable $\gamma \in \Gamma$. -/
theorem mem_admissibleDensities_ofReal {Γ : Set (ℝ → X)} {ρ : X → ℝ} (hmeas : Measurable ρ)
    (hadm : ∀ γ ∈ Γ, Metric.IsRectifiableCurve γ → 1 ≤ curveLIntegral ρ γ) :
    (fun x ↦ ENNReal.ofReal (ρ x)) ∈ admissibleDensities Γ :=
  ⟨hmeas.ennreal_ofReal, fun γ hγ hr ↦ curveLIntegral_apply ρ γ ▸ hadm γ hγ hr⟩

/-- Extended-real metric-measure $p$-modulus
$M_p^\mu(\Gamma) = \inf_{\rho \in \mathrm{Adm}(\Gamma)} \int_X \rho(x)^p \, d\mu(x)$. -/
@[expose] noncomputable def curvePModulus (μ : Measure X) (p : ℝ) (Γ : Set (ℝ → X)) : ℝ≥0∞ :=
  sInf ((fun ρ : X → ℝ≥0∞ ↦ ∫⁻ x, ρ x ^ p ∂μ) '' admissibleDensities Γ)

/-- Definitional equation for `PaperLib.MeasureTheory.curvePModulus`. -/
lemma curvePModulus_def (μ : Measure X) (p : ℝ) (Γ : Set (ℝ → X)) :
    curvePModulus μ p Γ =
      sInf ((fun ρ : X → ℝ≥0∞ ↦ ∫⁻ x, ρ x ^ p ∂μ) '' admissibleDensities Γ) := rfl

/-- Finite real projection of `PaperLib.MeasureTheory.curvePModulus`. -/
@[expose] noncomputable def curvePModulusReal (μ : Measure X) (p : ℝ) (Γ : Set (ℝ → X)) : ℝ :=
  (curvePModulus μ p Γ).toReal

/-- If $\Gamma_1 > \Gamma_2$, then $\mathrm{Adm}(\Gamma_2) \subseteq \mathrm{Adm}(\Gamma_1)$. -/
theorem admissibleDensities_subset_of_minorized {Γ₁ Γ₂ : Set (ℝ → X)}
    (h : CurveFamilyMinorized Γ₁ Γ₂) : admissibleDensities Γ₂ ⊆ admissibleDensities Γ₁ :=
  fun _ ⟨hm, hadm⟩ ↦ ⟨hm, fun γ hγ hr ↦
    let ⟨_, ha, _, hb, hs⟩ := curveFamilyMinorized_iff.mp h γ hγ
    (hadm _ hs (hr.affineSubcurve ha hb)).trans (hr.curveELIntegral_affineSubcurve_le _ ha hb)⟩

/-- Minorization monotonicity of `PaperLib.MeasureTheory.curvePModulus`. -/
theorem curvePModulus_le_of_minorized (μ : Measure X) (p : ℝ) {Γ₁ Γ₂ : Set (ℝ → X)}
    (h : CurveFamilyMinorized Γ₁ Γ₂) : curvePModulus μ p Γ₁ ≤ curvePModulus μ p Γ₂ :=
  sInf_le_sInf (image_mono (admissibleDensities_subset_of_minorized h))

/-- Real-valued minorization monotonicity of `PaperLib.MeasureTheory.curvePModulusReal`. -/
theorem curvePModulusReal_le_of_minorized (μ : Measure X) (p : ℝ) {Γ₁ Γ₂ : Set (ℝ → X)}
    (h : CurveFamilyMinorized Γ₁ Γ₂) (hfin : curvePModulus μ p Γ₂ ≠ ⊤) :
    curvePModulusReal μ p Γ₁ ≤ curvePModulusReal μ p Γ₂ :=
  ENNReal.toReal_mono hfin (curvePModulus_le_of_minorized μ p h)

/-- Subset monotonicity of `PaperLib.MeasureTheory.curvePModulus`. -/
@[gcongr] theorem curvePModulus_mono (μ : Measure X) (p : ℝ) {Γ₁ Γ₂ : Set (ℝ → X)} (h : Γ₁ ⊆ Γ₂) :
    curvePModulus μ p Γ₁ ≤ curvePModulus μ p Γ₂ :=
  curvePModulus_le_of_minorized μ p (curveFamilyMinorized_of_subset h)

/-- Endpoint reversal symmetry of `PaperLib.MeasureTheory.curvePModulus` on connecting curve
families. -/
theorem curvePModulus_connectingCurves_symm (μ : Measure X) (p : ℝ) (E F D : Set X) :
    curvePModulus μ p (connectingCurves E F D) = curvePModulus μ p (connectingCurves F E D) :=
  le_antisymm
    (curvePModulus_le_of_minorized μ p (curveFamilyMinorized_connectingCurves_symm E F D))
    (curvePModulus_le_of_minorized μ p (curveFamilyMinorized_connectingCurves_symm F E D))

/-- For $p > 0$, the empty curve family has $p$-modulus zero. -/
theorem curvePModulus_empty (μ : Measure X) {p : ℝ} (hp : 0 < p) : curvePModulus μ p ∅ = 0 := by
  rw [← nonpos_iff_eq_zero]
  have h0 : (0 : X → ℝ≥0∞) ∈ admissibleDensities (∅ : Set (ℝ → X)) :=
    ⟨measurable_const, fun _ h ↦ False.elim h⟩
  exact (sInf_le (mem_image_of_mem _ h0)).trans (by simp [ENNReal.zero_rpow_of_pos hp])

/-- Countable subadditivity of the metric-measure $p$-modulus for every $p > 0$. -/
theorem curvePModulus_iUnion_le (μ : Measure X) {p : ℝ} (hp : 0 < p) (Γ : ℕ → Set (ℝ → X)) :
    curvePModulus μ p (⋃ k, Γ k) ≤ ∑' k, curvePModulus μ p (Γ k) := by
  by_cases htop : (∑' k, curvePModulus μ p (Γ k)) = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hεk : ∀ k : ℕ, 0 < (ε : ℝ≥0∞) / 2 * (2⁻¹ : ℝ≥0∞) ^ k := fun k ↦
    ENNReal.mul_pos (ENNReal.div_pos (by positivity) ENNReal.ofNat_ne_top).ne'
      (pow_ne_zero k (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
  have hex : ∀ k : ℕ, ∃ ρ : X → ℝ≥0∞, ρ ∈ admissibleDensities (Γ k) ∧
      (∫⁻ x, ρ x ^ p ∂μ) ≤ curvePModulus μ p (Γ k) + (ε : ℝ≥0∞) / 2 * (2⁻¹ : ℝ≥0∞) ^ k :=
    fun k ↦ by
    obtain ⟨_, ⟨ρ, hρ, rfl⟩, hρ_lt⟩ := sInf_lt_iff.mp (ENNReal.lt_add_right
      (ne_top_of_le_ne_top htop (le_tsum (fun j ↦ curvePModulus μ p (Γ j)) k)) (hεk k).ne')
    exact ⟨ρ, hρ, hρ_lt.le⟩
  choose ρ hρ_adm hρ_int using hex
  let σ : X → ℝ≥0∞ := fun x ↦ (∑' k, ρ k x ^ p) ^ p⁻¹
  have hσ_adm : σ ∈ admissibleDensities (⋃ k, Γ k) := by
    refine ⟨(Measurable.tsum fun k ↦ (hρ_adm k).1.pow_const p).pow_const p⁻¹, fun γ hγ hrect ↦ ?_⟩
    obtain ⟨k, hγk⟩ := mem_iUnion.mp hγ
    refine ((hρ_adm k).2 γ hγk hrect).trans (curveELIntegral_mono (fun y ↦ ?_) γ)
    calc ρ k y = (ρ k y ^ p) ^ p⁻¹ := by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]
      _ ≤ σ y := ENNReal.rpow_le_rpow (le_tsum (fun j ↦ ρ j y ^ p) k) (inv_nonneg.mpr hp.le)
  have hσ_pow : ∀ x, σ x ^ p = ∑' k, ρ k x ^ p := fun x ↦ by
    dsimp only [σ]; rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  calc curvePModulus μ p (⋃ k, Γ k)
      ≤ ∫⁻ x, σ x ^ p ∂μ := sInf_le (mem_image_of_mem _ hσ_adm)
    _ = ∑' k, ∫⁻ x, ρ k x ^ p ∂μ :=
        (lintegral_congr hσ_pow).trans
          (lintegral_tsum fun k ↦ ((hρ_adm k).1.pow_const p).aemeasurable)
    _ ≤ ∑' k, (curvePModulus μ p (Γ k) + (ε : ℝ≥0∞) / 2 * (2⁻¹ : ℝ≥0∞) ^ k) := tsum_le_tsum hρ_int
    _ = (∑' k, curvePModulus μ p (Γ k)) + ε := by
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
          ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Fuglede's zero-modulus characterization: for $p > 0$, $M_p^\mu(\Gamma) = 0$ if and only if
there exists a measurable $\rho : X \to [0, \infty]$ with $\int_X \rho^p \, d\mu < \infty$
and $\int_\gamma \rho \, ds = \infty$ for every rectifiable curve $\gamma \in \Gamma$. -/
theorem curvePModulus_eq_zero_iff (μ : Measure X) {p : ℝ} (hp : 0 < p) (Γ : Set (ℝ → X)) :
    curvePModulus μ p Γ = 0 ↔
      ∃ ρ : X → ℝ≥0∞, Measurable ρ ∧ (∫⁻ x, ρ x ^ p ∂μ) < ⊤ ∧
        ∀ γ ∈ Γ, Metric.IsRectifiableCurve γ → curveELIntegral ρ γ = ⊤ := by
  constructor
  · intro hzero
    have hex : ∀ k : ℕ, ∃ ρ : X → ℝ≥0∞, ρ ∈ admissibleDensities Γ ∧
        (∫⁻ x, ρ x ^ p ∂μ) ≤ ((k + 1 : ℝ≥0∞) ^ p)⁻¹ * (2⁻¹ : ℝ≥0∞) ^ k := fun k ↦ by
      have hnet : (k + 1 : ℝ≥0∞) ^ p ≠ ⊤ :=
        (ENNReal.rpow_lt_top_of_nonneg hp.le (by finiteness)).ne
      have hpos : 0 < ((k + 1 : ℝ≥0∞) ^ p)⁻¹ * (2⁻¹ : ℝ≥0∞) ^ k :=
        ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hnet)
          (pow_ne_zero k (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
      obtain ⟨_, ⟨ρ, hρ, rfl⟩, hρ_lt⟩ := sInf_lt_iff.mp (hzero ▸ hpos)
      exact ⟨ρ, hρ, hρ_lt.le⟩
    choose ρ hρ_adm hρ_int using hex
    let σ : X → ℝ≥0∞ := fun x ↦ (∑' k : ℕ, ((k + 1 : ℝ≥0∞) * ρ k x) ^ p) ^ p⁻¹
    have hσ_meas : Measurable σ :=
      (Measurable.tsum fun k ↦ ((measurable_const.mul (hρ_adm k).1).pow_const p)).pow_const p⁻¹
    refine ⟨σ, hσ_meas, ?_, ?_⟩
    · have hσ_pow : ∀ x, σ x ^ p = ∑' k : ℕ, ((k + 1 : ℝ≥0∞) * ρ k x) ^ p := fun x ↦ by
        dsimp only [σ]; rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
      have hlhs : (∫⁻ x, σ x ^ p ∂μ) = ∑' k : ℕ, ∫⁻ x, ((k + 1 : ℝ≥0∞) * ρ k x) ^ p ∂μ :=
        (lintegral_congr hσ_pow).trans
          (lintegral_tsum fun k ↦ ((measurable_const.mul (hρ_adm k).1).pow_const p).aemeasurable)
      rw [hlhs]
      calc (∑' k : ℕ, ∫⁻ x, ((k + 1 : ℝ≥0∞) * ρ k x) ^ p ∂μ)
          = ∑' k : ℕ, (k + 1 : ℝ≥0∞) ^ p * ∫⁻ x, ρ k x ^ p ∂μ := tsum_congr fun k ↦ by
            simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
            exact lintegral_const_mul _ ((hρ_adm k).1.pow_const p)
        _ ≤ ∑' k : ℕ, (k + 1 : ℝ≥0∞) ^ p * (((k + 1 : ℝ≥0∞) ^ p)⁻¹ * (2⁻¹ : ℝ≥0∞) ^ k) := by
            gcongr with k; exact hρ_int k
        _ = ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := tsum_congr fun k ↦ by
            have hnet := (ENNReal.rpow_lt_top_of_nonneg (x := (k + 1 : ℝ≥0∞)) hp.le
              (by finiteness)).ne
            rw [← mul_assoc, ENNReal.mul_inv_cancel (by positivity) hnet, one_mul]
        _ = 2 := ENNReal.tsum_geometric_two
        _ < ⊤ := ENNReal.ofNat_lt_top
    · intro γ hγ hrect
      by_contra hne_top
      obtain ⟨k, hk⟩ := exists_nat_gt (curveELIntegral σ γ).toReal
      have hkle : (k + 1 : ℝ≥0∞) ≤ curveELIntegral σ γ := by
        calc (k + 1 : ℝ≥0∞) = (k + 1 : ℝ≥0∞) * 1 := (mul_one _).symm
          _ ≤ (k + 1 : ℝ≥0∞) * curveELIntegral (ρ k) γ := by gcongr; exact (hρ_adm k).2 γ hγ hrect
          _ = curveELIntegral (fun y ↦ (k + 1 : ℝ≥0∞) * ρ k y) γ :=
              (curveELIntegral_const_mul (by finiteness) (ρ k) γ).symm
          _ ≤ curveELIntegral σ γ := curveELIntegral_mono (fun y ↦ by
              have hle := le_tsum (fun j : ℕ ↦ ((j + 1 : ℝ≥0∞) * ρ j y) ^ p) k
              calc (k + 1 : ℝ≥0∞) * ρ k y = (((k + 1 : ℝ≥0∞) * ρ k y) ^ p) ^ p⁻¹ := by
                    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]
                _ ≤ σ y := ENNReal.rpow_le_rpow hle (inv_nonneg.mpr hp.le)) γ
      have hck : curveELIntegral σ γ < (k + 1 : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal hne_top]
        exact (ENNReal.ofReal_le_ofReal hk.le).trans_lt ((ENNReal.ofReal_natCast k).trans_lt
          (ENNReal.lt_add_right (ENNReal.natCast_ne_top k) one_ne_zero))
      exact hck.not_ge hkle
  · rintro ⟨ρ, hρ_meas, hρ_fin, hρ_top⟩
    rw [← nonpos_iff_eq_zero]
    have hscaled : ∀ m : ℕ, 0 < m →
        curvePModulus μ p Γ ≤ ((m : ℝ≥0∞) ^ p)⁻¹ * ∫⁻ x, ρ x ^ p ∂μ := fun m hm ↦ by
      have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      let σ : X → ℝ≥0∞ := fun x ↦ (m : ℝ≥0∞)⁻¹ * ρ x
      have hσ_adm : σ ∈ admissibleDensities Γ := ⟨measurable_const.mul hρ_meas, fun γ hγ hr ↦ by
        rw [curveELIntegral_const_mul (ENNReal.inv_ne_top.mpr hm0), hρ_top γ hγ hr,
          ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top m))]
        exact le_top⟩
      refine (sInf_le (mem_image_of_mem _ hσ_adm)).trans ?_
      have hpow : ∀ x, σ x ^ p = ((m : ℝ≥0∞) ^ p)⁻¹ * ρ x ^ p := fun x ↦ by
        dsimp only [σ]; rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.inv_rpow]
      rw [lintegral_congr hpow, lintegral_const_mul _ (hρ_meas.pow_const p)]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    by_cases h0 : (∫⁻ x, ρ x ^ p ∂μ) = 0
    · exact (by simpa [h0] using hscaled 1 Nat.one_pos : curvePModulus μ p Γ ≤ 0).trans bot_le
    · have hε0 : (ε : ℝ≥0∞) ≠ 0 := by positivity
      set B := ((∫⁻ x, ρ x ^ p ∂μ) / ε) ^ p⁻¹
      have hB_fin : B ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hp.le)
        (ENNReal.div_lt_top hρ_fin.ne hε0).ne).ne
      obtain ⟨m, hm⟩ := exists_nat_gt B.toReal
      have hm_pos : 0 < m := m.eq_zero_or_pos.resolve_left fun hm0 ↦ by
        subst hm0; exact hm.not_ge (by simp)
      have hBm : B ≤ (m : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal hB_fin, ← ENNReal.ofReal_natCast m]
        exact ENNReal.ofReal_le_ofReal hm.le
      have hdiv_le : (∫⁻ x, ρ x ^ p ∂μ) / ε ≤ (m : ℝ≥0∞) ^ p := by
        simpa [B, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne'] using ENNReal.rpow_le_rpow hBm hp.le
      have hint_le : (∫⁻ x, ρ x ^ p ∂μ) ≤ (m : ℝ≥0∞) ^ p * ε :=
        (ENNReal.div_le_iff_le_mul (.inl hε0) (.inl ENNReal.coe_ne_top)).mp hdiv_le
      have hm_powt : (m : ℝ≥0∞) ^ p ≠ ⊤ :=
        (ENNReal.rpow_lt_top_of_nonneg hp.le (ENNReal.natCast_ne_top m)).ne
      calc curvePModulus μ p Γ
          ≤ ((m : ℝ≥0∞) ^ p)⁻¹ * ∫⁻ x, ρ x ^ p ∂μ := hscaled m hm_pos
        _ ≤ ((m : ℝ≥0∞) ^ p)⁻¹ * ((m : ℝ≥0∞) ^ p * ε) := by gcongr
        _ = ε := by rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) hm_powt, one_mul]

end MetricMeasureModulus

section EuclideanConformalModulus

/-- Extended-real Euclidean $p$-modulus $M_p(\Gamma)$ in $\mathbb{R}^n$. -/
@[expose] noncomputable def conformalPModulusExt (n : ℕ) (p : ℝ)
    (Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ := curvePModulus volume p Γ

/-- Definitional equation for `PaperLib.MeasureTheory.conformalPModulusExt`. -/
lemma conformalPModulusExt_def (n : ℕ) (p : ℝ) (Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))) :
    conformalPModulusExt n p Γ = curvePModulus volume p Γ := rfl

/-- Finite real projection of `PaperLib.MeasureTheory.conformalPModulusExt`. -/
@[expose] noncomputable def conformalPModulus (n : ℕ) (p : ℝ)
    (Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))) : ℝ :=
  (conformalPModulusExt n p Γ).toReal

/-- Definitional equation for `PaperLib.MeasureTheory.conformalPModulus`. -/
lemma conformalPModulus_def (n : ℕ) (p : ℝ) (Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))) :
    conformalPModulus n p Γ = (conformalPModulusExt n p Γ).toReal := rfl

/-- Extended-real conformal modulus $M(\Gamma) = M_n(\Gamma) \in [0, \infty]$ in $\mathbb{R}^n$. -/
@[expose] noncomputable def conformalModulusExt (n : ℕ)
    (Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  conformalPModulusExt n (n : ℝ) Γ

/-- Definitional equation for `PaperLib.MeasureTheory.conformalModulusExt`. -/
lemma conformalModulusExt_def (n : ℕ) (Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))) :
    conformalModulusExt n Γ = conformalPModulusExt n (n : ℝ) Γ := rfl

/-- Finite real projection of the conformal modulus $M(\Gamma) = M_n(\Gamma)$ in $\mathbb{R}^n$. -/
@[expose] noncomputable def conformalModulus (n : ℕ)
    (Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))) : ℝ :=
  conformalPModulus n (n : ℝ) Γ

/-- `PaperLib.MeasureTheory.conformalModulus` equals `(conformalModulusExt n Γ).toReal`. -/
theorem conformalModulus_eq_toReal (n : ℕ) (Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))) :
    conformalModulus n Γ = (conformalModulusExt n Γ).toReal := rfl

/-- Minorization monotonicity of `PaperLib.MeasureTheory.conformalPModulusExt`. -/
theorem conformalPModulusExt_le_of_minorized {n : ℕ} (p : ℝ)
    {Γ₁ Γ₂ : Set (ℝ → EuclideanSpace ℝ (Fin n))} (h : CurveFamilyMinorized Γ₁ Γ₂) :
    conformalPModulusExt n p Γ₁ ≤ conformalPModulusExt n p Γ₂ :=
  curvePModulus_le_of_minorized volume p h

/-- Real-valued minorization monotonicity of `PaperLib.MeasureTheory.conformalPModulus`. -/
theorem conformalPModulus_le_of_minorized {n : ℕ} (p : ℝ)
    {Γ₁ Γ₂ : Set (ℝ → EuclideanSpace ℝ (Fin n))} (h : CurveFamilyMinorized Γ₁ Γ₂)
    (hfin : conformalPModulusExt n p Γ₂ ≠ ⊤) :
    conformalPModulus n p Γ₁ ≤ conformalPModulus n p Γ₂ :=
  ENNReal.toReal_mono hfin (conformalPModulusExt_le_of_minorized p h)

/-- Minorization monotonicity of `PaperLib.MeasureTheory.conformalModulusExt`. -/
theorem conformalModulusExt_le_of_minorized {n : ℕ}
    {Γ₁ Γ₂ : Set (ℝ → EuclideanSpace ℝ (Fin n))} (h : CurveFamilyMinorized Γ₁ Γ₂) :
    conformalModulusExt n Γ₁ ≤ conformalModulusExt n Γ₂ :=
  conformalPModulusExt_le_of_minorized (n : ℝ) h

/-- Real-valued minorization monotonicity of `PaperLib.MeasureTheory.conformalModulus`. -/
theorem conformalModulus_le_of_minorized {n : ℕ}
    {Γ₁ Γ₂ : Set (ℝ → EuclideanSpace ℝ (Fin n))} (h : CurveFamilyMinorized Γ₁ Γ₂)
    (hfin : conformalModulusExt n Γ₂ ≠ ⊤) :
    conformalModulus n Γ₁ ≤ conformalModulus n Γ₂ :=
  conformalPModulus_le_of_minorized (n : ℝ) h hfin

/-- Subset monotonicity of `PaperLib.MeasureTheory.conformalPModulusExt`. -/
@[gcongr] theorem conformalPModulusExt_mono {n : ℕ} (p : ℝ)
    {Γ₁ Γ₂ : Set (ℝ → EuclideanSpace ℝ (Fin n))} (h : Γ₁ ⊆ Γ₂) :
    conformalPModulusExt n p Γ₁ ≤ conformalPModulusExt n p Γ₂ :=
  curvePModulus_mono volume p h

/-- Subset monotonicity of `PaperLib.MeasureTheory.conformalModulusExt`. -/
@[gcongr] theorem conformalModulusExt_mono {n : ℕ}
    {Γ₁ Γ₂ : Set (ℝ → EuclideanSpace ℝ (Fin n))} (h : Γ₁ ⊆ Γ₂) :
    conformalModulusExt n Γ₁ ≤ conformalModulusExt n Γ₂ :=
  conformalPModulusExt_mono (n : ℝ) h

/-- Countable subadditivity of `PaperLib.MeasureTheory.conformalPModulusExt` for $p > 0$. -/
theorem conformalPModulusExt_iUnion_le {n : ℕ} {p : ℝ} (hp : 0 < p)
    (Γ : ℕ → Set (ℝ → EuclideanSpace ℝ (Fin n))) :
    conformalPModulusExt n p (⋃ k, Γ k) ≤ ∑' k, conformalPModulusExt n p (Γ k) :=
  curvePModulus_iUnion_le volume hp Γ

/-- Countable subadditivity of `PaperLib.MeasureTheory.conformalModulusExt` for $n \ge 1$. -/
theorem conformalModulusExt_iUnion_le {n : ℕ} (hn : 0 < n)
    (Γ : ℕ → Set (ℝ → EuclideanSpace ℝ (Fin n))) :
    conformalModulusExt n (⋃ k, Γ k) ≤ ∑' k, conformalModulusExt n (Γ k) :=
  conformalPModulusExt_iUnion_le (Nat.cast_pos.mpr hn) Γ

/-- Endpoint reversal symmetry of `PaperLib.MeasureTheory.conformalPModulusExt`. -/
theorem conformalPModulusExt_connectingCurves_symm (n : ℕ) (p : ℝ)
    (E F D : Set (EuclideanSpace ℝ (Fin n))) :
    conformalPModulusExt n p (connectingCurves E F D) =
      conformalPModulusExt n p (connectingCurves F E D) :=
  curvePModulus_connectingCurves_symm volume p E F D

/-- Endpoint reversal symmetry of `PaperLib.MeasureTheory.conformalPModulus`. -/
theorem conformalPModulus_connectingCurves_symm (n : ℕ) (p : ℝ)
    (E F D : Set (EuclideanSpace ℝ (Fin n))) :
    conformalPModulus n p (connectingCurves E F D) =
      conformalPModulus n p (connectingCurves F E D) :=
  congrArg ENNReal.toReal (conformalPModulusExt_connectingCurves_symm n p E F D)

/-- Endpoint reversal symmetry of `PaperLib.MeasureTheory.conformalModulusExt`. -/
theorem conformalModulusExt_connectingCurves_symm (n : ℕ)
    (E F D : Set (EuclideanSpace ℝ (Fin n))) :
    conformalModulusExt n (connectingCurves E F D) =
      conformalModulusExt n (connectingCurves F E D) :=
  conformalPModulusExt_connectingCurves_symm n (n : ℝ) E F D

/-- Endpoint reversal symmetry of `PaperLib.MeasureTheory.conformalModulus`. -/
theorem conformalModulus_connectingCurves_symm (n : ℕ)
    (E F D : Set (EuclideanSpace ℝ (Fin n))) :
    conformalModulus n (connectingCurves E F D) =
      conformalModulus n (connectingCurves F E D) :=
  congrArg ENNReal.toReal (conformalModulusExt_connectingCurves_symm n E F D)

end EuclideanConformalModulus

end PaperLib.MeasureTheory
