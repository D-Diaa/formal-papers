module

public import PaperLib.AlgebraicGeometry.ArithmeticOkounkovFujita.FujitaBrunnMinkowski
public import PaperLib.AlgebraicGeometry.ArithmeticOkounkovFujita.ToricProjectiveLine

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Unified Chen–Okounkov–Fujita Theorems and Toric Product Surface Witness `ℙ¹_ℤ × ℙ¹_ℤ`

This module completes the Chen–Okounkov–Yuan–Fujita suite (under standard Lean axioms):

* **Arithmetic bigness criterion and unified theorem bundles**: characterization of positivity of
  `arakelovVol` and `normalizedArakelovVol` via nonemptiness of `posHypo` (and interior slices),
  monotonicity of `arakelovVol` under `ProductCompatible`, and unified theorem packages
  `chen_okounkov_volume_asymptotics`, `chen_arithmetic_brunn_minkowski`, and
  `chen_arithmetic_fujita_approximation`.
* **Witness 2 — Toric product surface `ℙ¹_ℤ × ℙ¹_ℤ` (`toricProdProjLineBundle`)**: a rank-`2`
  norm-filtered graded algebra on `MvPolynomial (Fin 2) ℚ` parameterized by `(a, b : ℕ)` and
  weights `(c, α, β : ℝ)`, with rectangular Okounkov body `[0, a] × [0, b]`, affine concave
  transform `c + α * x₀ + β * x₁`, closed-form volume
  `6 * a * b * (c + α * (a / 2) + β * (b / 2))`, product compatibility, and a strict arithmetic
  Brunn–Minkowski witness `(30^{1/3} + 42^{1/3} < 324^{1/3})`.
* **Non-vacuity joint-hypothesis witnesses**: concrete instantiations of all unified theorems on
  `toricProjLineBundle 2` and `(toricProdProjLineBundle 2 1 1 1 1,`
  `toricProdProjLineBundle 1 2 2 1 1, toricProdProjLineBundle 3 3 3 1 1)`.

## Main declarations

* `NormFilteredGradedAlgebra.arakelovVol_pos_iff_posHypo_nonempty`,
  `NormFilteredGradedAlgebra.arakelovVol_le_of_productCompatible`: arithmetic bigness criterion
  and volume monotonicity.
* `chen_okounkov_volume_asymptotics`, `chen_arithmetic_brunn_minkowski`,
  `chen_arithmetic_fujita_approximation`: unified Chen–Okounkov–Yuan–Fujita theorems.
* `toricProdProjLineBundle`, `arakelovVol_toricProdProjLineBundle`,
  `strict_brunn_minkowski_toricProdProjLine`: toric product surface witness `ℙ¹_ℤ × ℙ¹_ℤ`.
* `witness_chen_okounkov_fujita_toricProjLine`,
  `witness_chen_brunn_minkowski_toricProdProjLine`: joint-hypothesis non-vacuity witnesses.
-/

namespace AlgebraicGeometry.ArithmeticOkounkovFujita

open Filter MeasureTheory Module NumberField Set
open scoped NumberField TensorProduct Topology

public section

/-! ### 1. Arithmetic Bigness Criterion and Unified Theorems -/

namespace NormFilteredGradedAlgebra

variable {K A : Type*} [Field K] [NumberField K] [CommRing A] [Algebra K A]

/-- If the open positive-height hypograph `L.posHypo v` is nonempty under linear boundedness,
bounded Okounkov body, and full semigroup generation, then `0 < L.arakelovVol d`. -/
theorem arakelovVol_pos_of_posHypo_nonempty (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded)
    (hbdd : L.HasBoundedBody v)
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hne : (L.posHypo v).Nonempty) :
    0 < L.arakelovVol d := by
  have hreal_pos : 0 < volume.real (L.posHypo v) := ENNReal.toReal_pos
    ((L.isOpen_posHypo v hlin).measure_pos volume hne).ne'
    (ne_top_of_le_ne_top (L.volume_closedHypoInt_ne_top v hlin hbdd)
      (measure_mono (L.posHypo_subset_closedHypoInt v)))
  rw [L.volume_real_posHypo_eq_integral v hlin hbdd] at hreal_pos
  rw [L.arakelovVol_eq_factorial_mul_integral v hlin hbdd hgen]
  exact mul_pos (mul_pos (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K))
    (by exact_mod_cast Nat.factorial_pos (d + 1))) hreal_pos

/-- **Arithmetic bigness criterion**: under linear boundedness, bounded Okounkov body, and full
semigroup generation, `0 < L.arakelovVol d ↔ (L.posHypo v).Nonempty`. -/
theorem arakelovVol_pos_iff_posHypo_nonempty (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded)
    (hbdd : L.HasBoundedBody v)
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤) :
    0 < L.arakelovVol d ↔ (L.posHypo v).Nonempty :=
  ⟨L.posHypo_nonempty_of_arakelovVol_pos v hlin hbdd hgen,
    L.arakelovVol_pos_of_posHypo_nonempty v hlin hbdd hgen⟩

/-- Degree-normalized arithmetic bigness criterion:
`0 < L.normalizedArakelovVol d ↔ (L.posHypo v).Nonempty`. -/
theorem normalizedArakelovVol_pos_iff_posHypo_nonempty (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded)
    (hbdd : L.HasBoundedBody v)
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤) :
    0 < L.normalizedArakelovVol d ↔ (L.posHypo v).Nonempty := by
  rw [L.normalizedArakelovVol_def,
    div_pos_iff_of_pos_right (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K))]
  exact L.arakelovVol_pos_iff_posHypo_nonempty v hlin hbdd hgen

/-- If some positive-threshold Okounkov slice `L.okounkovSlice v t` (`t > 0`) has nonempty
interior, then `0 < L.arakelovVol d`. -/
theorem arakelovVol_pos_of_interior_okounkovSlice_nonempty (L : NormFilteredGradedAlgebra K A)
    {d : ℕ} (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded)
    (hbdd : L.HasBoundedBody v)
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hs : ∃ t : ℝ, 0 < t ∧ (interior (L.okounkovSlice v t)).Nonempty) :
    0 < L.arakelovVol d := by
  obtain ⟨t, ht, x, hx⟩ := hs
  have ht_le := L.le_concaveTransformReal_of_mem_okounkovSlice v hlin (interior_subset hx)
  exact L.arakelovVol_pos_of_posHypo_nonempty v hlin hbdd hgen
    ⟨(x, t / 2), interior_mono (L.okounkovSlice_subset_okounkovBody v t) hx,
      half_pos ht, by linarith⟩

private lemma arakelovVol_nonneg_of_body (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded)
    (hbdd : L.HasBoundedBody v)
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤) :
    0 ≤ L.arakelovVol d := by
  rw [L.arakelovVol_eq_factorial_mul_integral v hlin hbdd hgen]
  exact mul_nonneg (by positivity)
    (setIntegral_nonneg (L.isClosed_okounkovBody v).measurableSet fun _ _ ↦ le_max_right _ 0)

/-- Monotonicity of Arakelov volume under `ProductCompatible` when `L₂.okounkovSlice v 0` is
nonempty: `L₁.arakelovVol d ≤ L₃.arakelovVol d`. -/
theorem arakelovVol_le_of_productCompatible {L₁ L₂ L₃ : NormFilteredGradedAlgebra K A}
    (hcomp : ProductCompatible L₁ L₂ L₃) {d : ℕ} (v : AdmissibleFlagValuation K A d)
    (hlin₁ : L₁.IsLinearlyBounded) (hbdd₁ : L₁.HasBoundedBody v)
    (hgen₁ : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L₁.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hlin₂ : L₂.IsLinearlyBounded) (hbdd₂ : L₂.HasBoundedBody v)
    (hgen₂ : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L₂.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hlin₃ : L₃.IsLinearlyBounded) (hbdd₃ : L₃.HasBoundedBody v)
    (hgen₃ : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L₃.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hne₂ : (L₂.okounkovSlice v 0).Nonempty) :
    L₁.arakelovVol d ≤ L₃.arakelovVol d := by
  have hnn₁ := arakelovVol_nonneg_of_body L₁ v hlin₁ hbdd₁ hgen₁
  have hnn₂ := arakelovVol_nonneg_of_body L₂ v hlin₂ hbdd₂ hgen₂
  have hnn₃ := arakelovVol_nonneg_of_body L₃ v hlin₃ hbdd₃ hgen₃
  by_cases hne₁ : (L₁.okounkovSlice v 0).Nonempty
  · have hbm := arakelovVol_rpow_add_le_of_nonempty_zeroSlice hcomp v hlin₁ hbdd₁ hgen₁
      hlin₂ hbdd₂ hgen₂ hlin₃ hbdd₃ hgen₃ hne₁ hne₂
    have hle := le_trans (le_add_of_nonneg_right (Real.rpow_nonneg hnn₂ _)) hbm
    have hd1 : (0 : ℝ) < (d + 1 : ℝ) := by positivity
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn₁ _) hle hd1.le
    rwa [← Real.rpow_mul hnn₁, ← Real.rpow_mul hnn₃, inv_mul_cancel₀ hd1.ne',
      Real.rpow_one, Real.rpow_one] at hpow
  · refine le_of_eq_of_le (le_antisymm (le_of_not_gt fun hpos ↦ ?_) hnn₁) hnn₃
    obtain ⟨p, hp⟩ := L₁.posHypo_nonempty_of_arakelovVol_pos v hlin₁ hbdd₁ hgen₁ hpos
    rw [mem_posHypo_iff] at hp
    exact hne₁ ⟨p.1, L₁.okounkovSlice_anti v hp.2.1.le
      (L₁.lt_concaveTransformReal_mem_okounkovSlice v hlin₁ hp.2.1 hp.2.2)⟩

end NormFilteredGradedAlgebra

/-- **Unified Boucksom–Chen arithmetic volume asymptotics**: packages the asymptotic limit of
`h0Hat`, the Arakelov and normalized Arakelov volume integrals, and concavity of
`concaveTransformReal` on `⋃ t, L.okounkovSlice v t`. -/
theorem chen_okounkov_volume_asymptotics {K A : Type*} [Field K] [NumberField K]
    [CommRing A] [Algebra K A] (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded)
    (hbdd : L.HasBoundedBody v)
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤) :
    Tendsto (fun m : ℕ ↦ L.h0Hat m / ((m : ℝ) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)))
        atTop
        (𝓝 ((Module.finrank ℚ K : ℝ) * (Nat.factorial (d + 1) : ℝ) *
          ∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0)) ∧
      L.arakelovVol d = (Module.finrank ℚ K : ℝ) * (Nat.factorial (d + 1) : ℝ) *
        ∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0 ∧
      L.normalizedArakelovVol d = (Nat.factorial (d + 1) : ℝ) *
        ∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0 ∧
      ConcaveOn ℝ (⋃ t : ℝ, L.okounkovSlice v t) (L.concaveTransformReal v) :=
  ⟨L.tendsto_h0Hat_div_pow_div_factorial v hlin hbdd hgen,
    L.arakelovVol_eq_factorial_mul_integral v hlin hbdd hgen,
    L.normalizedArakelovVol_eq_factorial_mul_integral v hlin hbdd hgen,
    L.concaveOn_concaveTransformReal_iUnion v hlin⟩

/-- **Unified arithmetic Brunn–Minkowski theorem**: superadditivity of `vol̂^{1/(d+1)}` and
normalized `vol̂_K^{1/(d+1)}` under `ProductCompatible` whenever `L₁.okounkovSlice v 0` and
`L₂.okounkovSlice v 0` are nonempty. -/
theorem chen_arithmetic_brunn_minkowski {K A : Type*} [Field K] [NumberField K]
    [CommRing A] [Algebra K A] {L₁ L₂ L₃ : NormFilteredGradedAlgebra K A}
    (hcomp : NormFilteredGradedAlgebra.ProductCompatible L₁ L₂ L₃) {d : ℕ}
    (v : AdmissibleFlagValuation K A d)
    (hlin₁ : L₁.IsLinearlyBounded) (hbdd₁ : L₁.HasBoundedBody v)
    (hgen₁ : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L₁.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hlin₂ : L₂.IsLinearlyBounded) (hbdd₂ : L₂.HasBoundedBody v)
    (hgen₂ : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L₂.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hlin₃ : L₃.IsLinearlyBounded) (hbdd₃ : L₃.HasBoundedBody v)
    (hgen₃ : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L₃.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hne₁ : (L₁.okounkovSlice v 0).Nonempty) (hne₂ : (L₂.okounkovSlice v 0).Nonempty) :
    L₁.arakelovVol d ^ ((d + 1 : ℝ)⁻¹) + L₂.arakelovVol d ^ ((d + 1 : ℝ)⁻¹) ≤
        L₃.arakelovVol d ^ ((d + 1 : ℝ)⁻¹) ∧
      L₁.normalizedArakelovVol d ^ ((d + 1 : ℝ)⁻¹) +
          L₂.normalizedArakelovVol d ^ ((d + 1 : ℝ)⁻¹) ≤
        L₃.normalizedArakelovVol d ^ ((d + 1 : ℝ)⁻¹) :=
  ⟨NormFilteredGradedAlgebra.arakelovVol_rpow_add_le_of_nonempty_zeroSlice hcomp v
      hlin₁ hbdd₁ hgen₁ hlin₂ hbdd₂ hgen₂ hlin₃ hbdd₃ hgen₃ hne₁ hne₂,
    NormFilteredGradedAlgebra.normalizedArakelovVol_rpow_add_le_of_nonempty_zeroSlice hcomp v
      hlin₁ hbdd₁ hgen₁ hlin₂ hbdd₂ hgen₂ hlin₃ hbdd₃ hgen₃ hne₁ hne₂⟩

/-- **Unified arithmetic Fujita approximation theorem**: for any big `NormFilteredGradedAlgebra`
and any `ε > 0`, produces a single finitely generated threshold-small subalgebra `B` approximating
both `L.arakelovVol d` and `L.normalizedArakelovVol d` within `ε`. -/
theorem chen_arithmetic_fujita_approximation {K A : Type*} [Field K] [NumberField K]
    [CommRing A] [Algebra K A] (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded)
    (hbdd : L.HasBoundedBody v)
    (hgen : AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      (v.toAlgebraValuation.seriesSemigroup L.series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤)
    (hbig : 0 < L.arakelovVol d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℕ) (hp : 1 ≤ p) (t₁ : ℝ), 0 < t₁ ∧
      ∃ (F : Finset (L.series p)) (hF : ∀ x ∈ F, x ∈ L.smallIntegralSections p),
        (∀ x ∈ F, x ∈ L.thresholdIntegral p ((p : ℝ) * t₁)) ∧
        (L.subalgebraGeneratedBy p hp F hF).IsLinearlyBounded ∧
        (L.subalgebraGeneratedBy p hp F hF).HasBoundedBody v ∧
        AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
          (v.toAlgebraValuation.seriesSemigroup
            (L.subalgebraGeneratedBy p hp F hF).series : Set (Lex (Fin d → ℤ) × ℕ))) = ⊤ ∧
        L.arakelovVol d - ε <
          (L.subalgebraGeneratedBy p hp F hF).arakelovVol d / (p : ℝ) ^ (d + 1) ∧
        (L.subalgebraGeneratedBy p hp F hF).arakelovVol d / (p : ℝ) ^ (d + 1) ≤
          L.arakelovVol d ∧
        L.normalizedArakelovVol d - ε <
          (L.subalgebraGeneratedBy p hp F hF).normalizedArakelovVol d / (p : ℝ) ^ (d + 1) ∧
        (L.subalgebraGeneratedBy p hp F hF).normalizedArakelovVol d / (p : ℝ) ^ (d + 1) ≤
          L.normalizedArakelovVol d := by
  obtain ⟨p, hp, t₁, ht₁, F, hF, hthresh, hlinB, hbddB, hgenB, hlow, hup⟩ :=
    L.exists_finitelyGenerated_subalgebra_arakelovVol_sub_lt v hlin hbdd hgen hbig hε
  have hdK_ge1 : (1 : ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hdK_pos : (0 : ℝ) < Module.finrank ℚ K := by linarith
  have hnorm_low : L.normalizedArakelovVol d - ε <
      (L.subalgebraGeneratedBy p hp F hF).normalizedArakelovVol d / (p : ℝ) ^ (d + 1) := by
    rw [L.normalizedArakelovVol_def, NormFilteredGradedAlgebra.normalizedArakelovVol_def, div_div,
      mul_comm (Module.finrank ℚ K : ℝ), ← div_div, sub_lt_iff_lt_add, div_lt_iff₀ hdK_pos,
      add_mul, div_mul_cancel₀ _ hdK_pos.ne']
    linarith [le_mul_of_one_le_right hε.le hdK_ge1]
  have hnorm_up : (L.subalgebraGeneratedBy p hp F hF).normalizedArakelovVol d / (p : ℝ) ^ (d + 1) ≤
      L.normalizedArakelovVol d := by
    rw [L.normalizedArakelovVol_def, NormFilteredGradedAlgebra.normalizedArakelovVol_def, div_div,
      mul_comm (Module.finrank ℚ K : ℝ), ← div_div, div_le_div_iff_of_pos_right hdK_pos]
    exact hup
  exact ⟨p, hp, t₁, ht₁, F, hF, hthresh, hlinB, hbddB, hgenB, hlow, hup, hnorm_low, hnorm_up⟩

/-! ### 2. Bivariate Polynomial Helpers and Weighted `ℓ¹` Norms -/

private lemma finTwo_finsupp_eq (s : Fin 2 →₀ ℕ) :
    s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) :=
  Finsupp.ext fun i ↦ by fin_cases i <;> simp

private noncomputable def prodIdx (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

private lemma prodIdx_eq_iff (i₁ j₁ i₂ j₂ : ℕ) :
    prodIdx i₁ j₁ = prodIdx i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨fun h ↦ ⟨by simpa [prodIdx] using congrArg (· 0) h,
      by simpa [prodIdx] using congrArg (· 1) h⟩,
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

private lemma X_pow_mul_X_pow_eq_monomial (i j : ℕ) :
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ i * MvPolynomial.X (1 : Fin 2) ^ j =
      MvPolynomial.monomial (prodIdx i j) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, prodIdx]

private lemma coeff_X_pow_mul_X_pow (i j i' j' : ℕ) :
    ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ i *
        MvPolynomial.X (1 : Fin 2) ^ j).coeff (prodIdx i' j') =
      if i = i' ∧ j = j' then 1 else 0 := by
  rw [X_pow_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  by_cases hij : i = i' ∧ j = j' <;> simp [hij, prodIdx_eq_iff]

private noncomputable def prodSeries (a b m : ℕ) : Submodule ℚ (MvPolynomial (Fin 2) ℚ) where
  carrier := {p : MvPolynomial (Fin 2) ℚ | ∀ s ∈ p.support, s 0 ≤ m * a ∧ s 1 ≤ m * b}
  zero_mem' s hs := by simp at hs
  add_mem' {p q} hp hq s hs :=
    (Finset.mem_union.mp (MvPolynomial.support_add hs)).elim (hp s) (hq s)
  smul_mem' _ _ hp s hs := hp s (MvPolynomial.support_smul hs)

private lemma mem_prodSeries_iff {a b m : ℕ} {p : MvPolynomial (Fin 2) ℚ} :
    p ∈ prodSeries a b m ↔ ∀ s ∈ p.support, s 0 ≤ m * a ∧ s 1 ≤ m * b :=
  Iff.rfl

private lemma isGraded_prodSeries (a b : ℕ) : IsGradedLinearSeries (prodSeries a b) where
  one_mem_zero s hs := by
    have h0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset
      (show s ∈ (MvPolynomial.monomial (0 : Fin 2 →₀ ℕ) (1 : ℚ)).support from hs))
    subst h0; simp
  mul_mem {m n p q} hp hq s hs := by
    obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hs)
    simp only [Finsupp.add_apply, add_mul]
    exact ⟨add_le_add (hp s₁ hs₁).1 (hq s₂ hs₂).1, add_le_add (hp s₁ hs₁).2 (hq s₂ hs₂).2⟩

private lemma finiteDimensional_prodSeries (a b m : ℕ) :
    FiniteDimensional ℚ (prodSeries a b m) := by
  have hle : prodSeries a b m ≤ MvPolynomial.restrictDegree (Fin 2) ℚ (m * max a b) := by
    intro p hp s hs i; fin_cases i
    · exact ((mem_prodSeries_iff.mp hp) s hs).1.trans (Nat.mul_le_mul_left m (le_max_left a b))
    · exact ((mem_prodSeries_iff.mp hp) s hs).2.trans (Nat.mul_le_mul_left m (le_max_right a b))
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private lemma X_pow_mul_X_pow_mem_prodSeries {a b m i j : ℕ} (hi : i ≤ m * a) (hj : j ≤ m * b) :
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ i * MvPolynomial.X (1 : Fin 2) ^ j ∈
      prodSeries a b m := by
  rw [X_pow_mul_X_pow_eq_monomial, mem_prodSeries_iff]; intro s hs
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs)
  simp [prodIdx, hi, hj]

private noncomputable def prodMonom (a b m : ℕ) (i : Fin (m * a + 1)) (j : Fin (m * b + 1)) :
    prodSeries a b m :=
  ⟨MvPolynomial.X 0 ^ (i : ℕ) * MvPolynomial.X 1 ^ (j : ℕ),
    X_pow_mul_X_pow_mem_prodSeries (Nat.lt_succ_iff.mp i.2) (Nat.lt_succ_iff.mp j.2)⟩

private lemma prodSeries_eq_sum_prod {A B : ℕ} {p : MvPolynomial (Fin 2) ℚ}
    (hp : ∀ s ∈ p.support, s 0 ≤ A ∧ s 1 ≤ B) :
    p = ∑ ij ∈ Finset.range (A + 1) ×ˢ Finset.range (B + 1),
      MvPolynomial.C (p.coeff (prodIdx ij.1 ij.2)) *
        (MvPolynomial.X (0 : Fin 2) ^ ij.1 * MvPolynomial.X (1 : Fin 2) ^ ij.2) := by
  ext s; rw [MvPolynomial.coeff_sum]
  have hterm (ij : ℕ × ℕ) : (MvPolynomial.C (p.coeff (prodIdx ij.1 ij.2)) *
        (MvPolynomial.X (0 : Fin 2) ^ ij.1 * MvPolynomial.X (1 : Fin 2) ^ ij.2)).coeff s =
      if ij = (s 0, s 1) then p.coeff s else 0 := by
    rw [MvPolynomial.coeff_C_mul, X_pow_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    by_cases hij : ij = (s 0, s 1)
    · rw [hij]; simp [show prodIdx (s 0) (s 1) = s from (finTwo_finsupp_eq s).symm]
    · have hne : prodIdx ij.1 ij.2 ≠ s := fun h ↦ hij (Prod.ext_iff.mpr
        ((prodIdx_eq_iff ij.1 ij.2 (s 0) (s 1)).mp (h.trans (finTwo_finsupp_eq s))))
      simp [hij, hne]
  rw [Finset.sum_congr rfl fun ij _ ↦ hterm ij, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact MvPolynomial.notMem_support_iff.mp fun hs ↦ hmem (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hp s hs).1),
       Finset.mem_range.mpr (Nat.lt_succ_of_le (hp s hs).2)⟩)

private lemma prodSeries_eq_sum_fin (a b m : ℕ) (x : prodSeries a b m) :
    x = ∑ ij : Fin (m * a + 1) × Fin (m * b + 1),
      (x.1.coeff (prodIdx ij.1 ij.2)) • prodMonom a b m ij.1 ij.2 := by
  apply Subtype.ext; rw [Submodule.coe_sum, Fintype.sum_prod_type]
  conv_lhs => rw [prodSeries_eq_sum_prod (mem_prodSeries_iff.mp x.2), Finset.sum_product]
  simp_rw [← Fin.sum_univ_eq_sum_range, SetLike.val_smul, MvPolynomial.smul_eq_C_mul]; rfl

private noncomputable def prodIntegralSections (a b m : ℕ) :
    Submodule (𝓞 ℚ) (prodSeries a b m) :=
  Submodule.span (𝓞 ℚ)
    (Set.range fun ij : Fin (m * a + 1) × Fin (m * b + 1) ↦ prodMonom a b m ij.1 ij.2)

private noncomputable def prodWeightedSum (m a b : ℕ) (c α β : ℝ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m * a + 1), ∑ j ∈ Finset.range (m * b + 1),
    |f i j| * Real.exp (-((m : ℝ) * c + α * (i : ℝ) + β * (j : ℝ)))

private lemma prodWeightedSum_nonneg (m a b : ℕ) (c α β : ℝ) (f : ℕ → ℕ → ℝ) :
    0 ≤ prodWeightedSum m a b c α β f :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

private lemma prodWeightedSum_add_le (m a b : ℕ) (c α β : ℝ) (f₁ f₂ : ℕ → ℕ → ℝ) :
    prodWeightedSum m a b c α β (fun i j ↦ f₁ i j + f₂ i j) ≤
      prodWeightedSum m a b c α β f₁ + prodWeightedSum m a b c α β f₂ := by
  unfold prodWeightedSum; simp_rw [← Finset.sum_add_distrib, ← add_mul]
  exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
    mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le

private lemma prodWeightedSum_smul (m a b : ℕ) (c α β r : ℝ) (f : ℕ → ℕ → ℝ) :
    prodWeightedSum m a b c α β (fun i j ↦ r * f i j) = |r| * prodWeightedSum m a b c α β f := by
  unfold prodWeightedSum; simp_rw [Finset.mul_sum, abs_mul, mul_assoc]

private lemma prodWeightedSum_mul_le {A₁ B₁ A₂ B₂ : ℕ} {mc₁ mc₂ : ℝ} (α β : ℝ)
    {p q : MvPolynomial (Fin 2) ℚ}
    (hp : ∀ s ∈ p.support, s 0 ≤ A₁ ∧ s 1 ≤ B₁)
    (hq : ∀ s ∈ q.support, s 0 ≤ A₂ ∧ s 1 ≤ B₂) :
    (∑ i ∈ Finset.range (A₁ + A₂ + 1), ∑ j ∈ Finset.range (B₁ + B₂ + 1),
      |((p * q).coeff (prodIdx i j) : ℝ)| *
        Real.exp (-(mc₁ + mc₂ + α * (i : ℝ) + β * (j : ℝ)))) ≤
      (∑ i ∈ Finset.range (A₁ + 1), ∑ j ∈ Finset.range (B₁ + 1),
        |(p.coeff (prodIdx i j) : ℝ)| * Real.exp (-(mc₁ + α * (i : ℝ) + β * (j : ℝ)))) *
      (∑ i ∈ Finset.range (A₂ + 1), ∑ j ∈ Finset.range (B₂ + 1),
        |(q.coeff (prodIdx i j) : ℝ)| * Real.exp (-(mc₂ + α * (i : ℝ) + β * (j : ℝ)))) := by
  let S₁ := Finset.range (A₁ + 1) ×ˢ Finset.range (B₁ + 1)
  let S₂ := Finset.range (A₂ + 1) ×ˢ Finset.range (B₂ + 1)
  let S₃ := Finset.range (A₁ + A₂ + 1) ×ˢ Finset.range (B₁ + B₂ + 1)
  let T₁ (ij : ℕ × ℕ) : ℝ :=
    |(p.coeff (prodIdx ij.1 ij.2) : ℝ)| * Real.exp (-(mc₁ + α * (ij.1 : ℝ) + β * (ij.2 : ℝ)))
  let T₂ (ij : ℕ × ℕ) : ℝ :=
    |(q.coeff (prodIdx ij.1 ij.2) : ℝ)| * Real.exp (-(mc₂ + α * (ij.1 : ℝ) + β * (ij.2 : ℝ)))
  have hpq_eq : p * q = ∑ ij₁ ∈ S₁, ∑ ij₂ ∈ S₂,
      MvPolynomial.C (p.coeff (prodIdx ij₁.1 ij₁.2) * q.coeff (prodIdx ij₂.1 ij₂.2)) *
        (MvPolynomial.X (0 : Fin 2) ^ (ij₁.1 + ij₂.1) *
          MvPolynomial.X (1 : Fin 2) ^ (ij₁.2 + ij₂.2)) := by
    conv_lhs => rw [prodSeries_eq_sum_prod hp, prodSeries_eq_sum_prod hq]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [map_mul, pow_add, pow_add]; ring
  have hterm (i j : ℕ) :
      |((p * q).coeff (prodIdx i j) : ℝ)| * Real.exp (-(mc₁ + mc₂ + α * (i : ℝ) + β * (j : ℝ))) ≤
      ∑ ij₁ ∈ S₁, ∑ ij₂ ∈ S₂,
        if (ij₁.1 + ij₂.1, ij₁.2 + ij₂.2) = (i, j) then T₁ ij₁ * T₂ ij₂ else 0 := by
    have hcoeff : |((p * q).coeff (prodIdx i j) : ℝ)| ≤ ∑ ij₁ ∈ S₁, ∑ ij₂ ∈ S₂,
        if (ij₁.1 + ij₂.1, ij₁.2 + ij₂.2) = (i, j) then
          |(p.coeff (prodIdx ij₁.1 ij₁.2) : ℝ)| * |(q.coeff (prodIdx ij₂.1 ij₂.2) : ℝ)| else 0 := by
      rw [hpq_eq]; simp only [MvPolynomial.coeff_sum, Rat.cast_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij₁ _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij₂ _ ↦ ?_))
      rw [MvPolynomial.coeff_C_mul, coeff_X_pow_mul_X_pow]
      by_cases h : (ij₁.1 + ij₂.1, ij₁.2 + ij₂.2) = (i, j)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h; simp [abs_mul]
      · simp [h, mt (fun hc : ij₁.1 + ij₂.1 = i ∧ ij₁.2 + ij₂.2 = j ↦ Prod.ext hc.1 hc.2) h]
    refine (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le).trans_eq ?_
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij₁ _ ↦ Finset.sum_congr rfl fun ij₂ _ ↦ ?_
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
      have hexp : Real.exp (-(mc₁ + mc₂ + α * ((ij₁.1 + ij₂.1 : ℕ) : ℝ) +
            β * ((ij₁.2 + ij₂.2 : ℕ) : ℝ))) =
          Real.exp (-(mc₁ + α * (ij₁.1 : ℝ) + β * (ij₁.2 : ℝ))) *
            Real.exp (-(mc₂ + α * (ij₂.1 : ℝ) + β * (ij₂.2 : ℝ))) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      dsimp [T₁, T₂]; rw [hexp]; ring
    · ring
  calc
    _ ≤ ∑ ij ∈ S₃, ∑ ij₁ ∈ S₁, ∑ ij₂ ∈ S₂,
          if (ij₁.1 + ij₂.1, ij₁.2 + ij₂.2) = ij then T₁ ij₁ * T₂ ij₂ else 0 := by
        rw [Finset.sum_product]
        exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = ∑ ij₁ ∈ S₁, ∑ ij₂ ∈ S₂, T₁ ij₁ * T₂ ij₂ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ij₁ hij₁ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ij₂ hij₂ ↦ ?_
        have hmem : (ij₁.1 + ij₂.1, ij₁.2 + ij₂.2) ∈ S₃ := by
          simp only [S₁, S₂, S₃, Finset.mem_product, Finset.mem_range] at hij₁ hij₂ ⊢; omega
        rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    _ = _ := by
        rw [← Finset.sum_mul_sum]; dsimp only [S₁, S₂]
        rw [Finset.sum_product, Finset.sum_product]

private lemma prodIntegralSections_mul_mem_general {a₁ b₁ a₂ b₂ a₃ b₃ m₁ m₂ m₃ : ℕ}
    (h1 : m₁ * a₁ + m₂ * a₂ = m₃ * a₃) (h2 : m₁ * b₁ + m₂ * b₂ = m₃ * b₃)
    {x : prodSeries a₁ b₁ m₁} {y : prodSeries a₂ b₂ m₂}
    (hx : x ∈ prodIntegralSections a₁ b₁ m₁) (hy : y ∈ prodIntegralSections a₂ b₂ m₂)
    (hxy : x.1 * y.1 ∈ prodSeries a₃ b₃ m₃) :
    (⟨x.1 * y.1, hxy⟩ : prodSeries a₃ b₃ m₃) ∈ prodIntegralSections a₃ b₃ m₃ := by
  rw [prodIntegralSections, Submodule.mem_span_range_iff_exists_fun] at hx hy
  obtain ⟨fx, rfl⟩ := hx; obtain ⟨fy, rfl⟩ := hy
  let i₃ (ij₁ : Fin (m₁ * a₁ + 1) × Fin (m₁ * b₁ + 1))
      (ij₂ : Fin (m₂ * a₂ + 1) × Fin (m₂ * b₂ + 1)) : Fin (m₃ * a₃ + 1) :=
    ⟨ij₁.1 + ij₂.1, Nat.lt_succ_of_le
      ((Nat.add_le_add (Nat.lt_succ_iff.mp ij₁.1.2) (Nat.lt_succ_iff.mp ij₂.1.2)).trans_eq h1)⟩
  let j₃ (ij₁ : Fin (m₁ * a₁ + 1) × Fin (m₁ * b₁ + 1))
      (ij₂ : Fin (m₂ * a₂ + 1) × Fin (m₂ * b₂ + 1)) : Fin (m₃ * b₃ + 1) :=
    ⟨ij₁.2 + ij₂.2, Nat.lt_succ_of_le
      ((Nat.add_le_add (Nat.lt_succ_iff.mp ij₁.2.2) (Nat.lt_succ_iff.mp ij₂.2.2)).trans_eq h2)⟩
  have heq : (⟨_, hxy⟩ : prodSeries a₃ b₃ m₃) =
      ∑ ij₁, ∑ ij₂, (fx ij₁ * fy ij₂) • prodMonom a₃ b₃ m₃ (i₃ ij₁ ij₂) (j₃ ij₁ ij₂) := by
    apply Subtype.ext; dsimp only
    simp_rw [Submodule.coe_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij₁ _ ↦ Finset.sum_congr rfl fun ij₂ _ ↦ ?_
    change (algebraMap (𝓞 ℚ) ℚ (fx ij₁) • (prodMonom a₁ b₁ m₁ ij₁.1 ij₁.2).1) *
        (algebraMap (𝓞 ℚ) ℚ (fy ij₂) • (prodMonom a₂ b₂ m₂ ij₂.1 ij₂.2).1) =
      algebraMap (𝓞 ℚ) ℚ (fx ij₁ * fy ij₂) •
        (prodMonom a₃ b₃ m₃ (i₃ ij₁ ij₂) (j₃ ij₁ ij₂)).1
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, map_mul]
    congr 1; dsimp [prodMonom, i₃, j₃]; rw [pow_add, pow_add]; ring
  exact heq ▸ Submodule.sum_mem _ fun ij₁ _ ↦ Submodule.sum_mem _ fun ij₂ _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i₃ ij₁ ij₂, j₃ ij₁ ij₂), rfl⟩)

/-! ### 3. Real Scalar Extension Seminorm and `toricProdProjLineBundle` -/

private noncomputable def prodCoordExt (a b m i j : ℕ) : (ℝ ⊗[ℤ] prodSeries a b m) →ₗ[ℝ] ℝ :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun r ↦
        { toFun := fun x ↦ r * (x.1.coeff (prodIdx i j) : ℝ)
          map_add' := fun x y ↦ by simp [mul_add]
          map_smul' := fun n x ↦ by
            have hsmul : (n • x).1 = (n : ℚ) • x.1 := by
              change n • x.1 = (n : ℚ) • x.1; rw [← Int.cast_smul_eq_zsmul ℚ]
            simp only [RingHom.id_apply, hsmul, MvPolynomial.coeff_smul, smul_eq_mul,
              Rat.cast_mul, Rat.cast_intCast, zsmul_eq_mul]; ring }
      map_add' := fun r s ↦ by ext x; simp [add_mul]
      map_smul' := fun c r ↦ by ext x; simp [smul_eq_mul, mul_assoc] }

private noncomputable def prodRealExtensionNorm (a b m : ℕ) (c α β : ℝ) :
    Seminorm ℝ (ℝ ⊗[ℤ] prodSeries a b m) where
  toFun u := prodWeightedSum m a b c α β fun i j ↦ prodCoordExt a b m i j u
  map_zero' := by simp [prodWeightedSum]
  add_le' u v :=
    le_trans (by simp only [map_add]; exact le_rfl) (prodWeightedSum_add_le m a b c α β _ _)
  neg' u := by simp only [map_neg, prodWeightedSum, abs_neg]
  smul' r u := by simp only [map_smul, smul_eq_mul, prodWeightedSum_smul, Real.norm_eq_abs]

private lemma prodRealExtensionNorm_eq_zero_iff (a b m : ℕ) (c α β : ℝ)
    (u : ℝ ⊗[ℤ] prodSeries a b m) :
    prodRealExtensionNorm a b m c α β u = 0 ↔ u = 0 := by
  refine ⟨fun hu ↦ ?_, fun h ↦ by simp [h]⟩
  change prodWeightedSum m a b c α β (fun i j ↦ prodCoordExt a b m i j u) = 0 at hu
  unfold prodWeightedSum at hu
  have hcoord0 (ij : Fin (m * a + 1) × Fin (m * b + 1)) : prodCoordExt a b m ij.1 ij.2 u = 0 := by
    have hnn (i j : ℕ) : 0 ≤ |prodCoordExt a b m i j u| *
        Real.exp (-((m : ℝ) * c + α * (i : ℝ) + β * (j : ℝ))) :=
      mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ hnn i j).mp hu ij.1 (Finset.mem_range.mpr ij.1.2)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn _ j).mp
      hrow ij.2 (Finset.mem_range.mpr ij.2.2)
    exact (mul_eq_zero.mp hterm).elim abs_eq_zero.mp (fun h ↦ absurd h (Real.exp_ne_zero _))
  let inv : ((Fin (m * a + 1) × Fin (m * b + 1)) → ℝ) →ₗ[ℝ] (ℝ ⊗[ℤ] prodSeries a b m) :=
    { toFun := fun v ↦ ∑ ij, (v ij) ⊗ₜ[ℤ] prodMonom a b m ij.1 ij.2
      map_add' := fun _ _ ↦ by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, TensorProduct.smul_tmul'] }
  let proj : (ℝ ⊗[ℤ] prodSeries a b m) →ₗ[ℝ] ((Fin (m * a + 1) × Fin (m * b + 1)) → ℝ) :=
    { toFun := fun w ij ↦ prodCoordExt a b m ij.1 ij.2 w
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  have hcomp : inv.comp proj = LinearMap.id := by
    refine TensorProduct.AlgebraTensorModule.ext fun r x ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq, inv, proj,
      LinearMap.coe_mk, AddHom.coe_mk]
    let S := Finset.univ (α := Fin (m * a + 1) × Fin (m * b + 1))
    let q (ij : Fin (m * a + 1) × Fin (m * b + 1)) : ℚ := x.1.coeff (prodIdx ij.1 ij.2)
    let D : ℕ := ∏ ij ∈ S, (q ij).den
    have hD_ne : (D : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.prod_pos fun ij _ ↦ (q ij).pos).ne'
    let z (ij : Fin (m * a + 1) × Fin (m * b + 1)) : ℤ :=
      (q ij).num * ∏ kl ∈ S.erase ij, ((q kl).den : ℤ)
    have hD_mul (ij : _) : (D : ℚ) * q ij = (z ij : ℚ) := by
      simp only [D, z, Nat.cast_prod, Int.cast_mul, Int.cast_prod, Int.cast_natCast]
      calc
        (∏ x ∈ S, ((q x).den : ℚ)) * q ij
          = (∏ x ∈ S.erase ij, ((q x).den : ℚ)) * (q ij * ((q ij).den : ℚ)) := by
            rw [← Finset.mul_prod_erase S (fun kl ↦ ((q kl).den : ℚ)) (Finset.mem_univ ij)]
            ring
        _ = ((q ij).num : ℚ) * ∏ x ∈ S.erase ij, ((q x).den : ℚ) := by
            rw [Rat.mul_den_eq_num, mul_comm]
    have hDx : (D : ℤ) • x = ∑ ij ∈ S, z ij • prodMonom a b m ij.1 ij.2 := by
      apply Subtype.ext; rw [Submodule.coe_sum]
      have hx := congrArg Subtype.val (prodSeries_eq_sum_fin a b m x)
      rw [Submodule.coe_sum] at hx
      change (D : ℤ) • x.1 = _; rw [← Int.cast_smul_eq_zsmul ℚ, hx, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      change ((D : ℤ) : ℚ) • (q ij • (prodMonom a b m ij.1 ij.2).1) =
        z ij • (prodMonom a b m ij.1 ij.2).1
      rw [smul_smul, Int.cast_natCast, hD_mul ij, ← Int.cast_smul_eq_zsmul ℚ]
    change ∑ ij ∈ S, (r * (q ij : ℝ)) ⊗ₜ[ℤ] prodMonom a b m ij.1 ij.2 = r ⊗ₜ[ℤ] x
    have hsum_eq : ∑ ij ∈ S, (r * (q ij : ℝ)) ⊗ₜ[ℤ] prodMonom a b m ij.1 ij.2 =
        (r / (D : ℝ)) ⊗ₜ[ℤ] ((D : ℤ) • x) := by
      rw [hDx, TensorProduct.tmul_sum]; refine Finset.sum_congr rfl fun ij _ ↦ ?_
      have hq : (q ij : ℝ) = (z ij : ℝ) / (D : ℝ) := by
        rw [eq_div_iff hD_ne]; simpa [mul_comm] using congrArg (Rat.cast : ℚ → ℝ) (hD_mul ij)
      rw [hq, show r * ((z ij : ℝ) / (D : ℝ)) = (r / (D : ℝ)) * (z ij : ℝ) by ring,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', zsmul_eq_mul, mul_comm (r / (D : ℝ))]
    rw [hsum_eq, TensorProduct.tmul_smul, TensorProduct.smul_tmul', zsmul_eq_mul,
      Int.cast_natCast, mul_div_cancel₀ r hD_ne]
  rw [show u = inv (proj u) from (LinearMap.congr_fun hcomp u).symm,
    show proj u = 0 from funext hcoord0, map_zero]

/-- Torically metrized line bundle `𝒪(a, b)` over `ℙ¹_ℤ × ℙ¹_ℤ` realized as a
`NormFilteredGradedAlgebra` inside `MvPolynomial (Fin 2) ℚ`, with `series m` spanned by
`X₀^i X₁^j` (`i ≤ m * a, j ≤ m * b`) and archimedean exponential weights `-(m * c + α * i + β * j)`.
-/
noncomputable def toricProdProjLineBundle (a b : ℕ) (c α β : ℝ) :
    NormFilteredGradedAlgebra ℚ (MvPolynomial (Fin 2) ℚ) where
  series m := prodSeries a b m
  isGraded := isGraded_prodSeries a b
  finiteDimensional m := finiteDimensional_prodSeries a b m
  integralSections m := prodIntegralSections a b m
  one_mem_integral := by
    have h1 : (⟨1, (isGraded_prodSeries a b).one_mem_zero⟩ : prodSeries a b 0) =
        prodMonom a b 0 0 0 := Subtype.ext (by simp [prodMonom])
    exact h1 ▸ Submodule.subset_span ⟨(0, 0), rfl⟩
  mul_mem_integral {m n x y} hx hy :=
    prodIntegralSections_mul_mem_general (by ring) (by ring) hx hy
      ((isGraded_prodSeries a b).mul_mem x.2 y.2)
  finite_integral _ := Module.Finite.span_of_finite (𝓞 ℚ) (Set.finite_range _)
  span_integral_eq_top m := by
    rw [eq_top_iff]; intro x _; rw [prodSeries_eq_sum_fin a b m x]
    exact Submodule.sum_mem _ fun ij _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Submodule.subset_span ⟨ij, rfl⟩))
  placeNorm m _ x := prodWeightedSum m a b c α β fun i j ↦ (x.1.coeff (prodIdx i j) : ℝ)
  placeNorm_nonneg m _ _ := prodWeightedSum_nonneg m a b c α β _
  placeNorm_add_le m _ x y := by
    simpa only [Submodule.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Rat.cast_add]
      using prodWeightedSum_add_le m a b c α β _ _
  placeNorm_smul m w q x := by
    rw [Rat.infinitePlace_apply w q, Rat.cast_abs]
    simp_rw [show ∀ i j : ℕ, ((q • x).1.coeff (prodIdx i j) : ℝ) =
      (q : ℝ) * (x.1.coeff (prodIdx i j) : ℝ) from fun i j ↦ by simp, prodWeightedSum_smul]
  placeNorm_one_le _ := by simp [prodWeightedSum, prodIdx]
  placeNorm_mul_le m n _ x y := by
    have h := prodWeightedSum_mul_le (A₁ := m * a) (B₁ := m * b) (A₂ := n * a) (B₂ := n * b)
      (mc₁ := (m : ℝ) * c) (mc₂ := (n : ℝ) * c) α β
      (mem_prodSeries_iff.mp x.2) (mem_prodSeries_iff.mp y.2)
    simpa [prodWeightedSum, add_mul, show ((m + n : ℕ) : ℝ) * c = (m : ℝ) * c + (n : ℝ) * c by
      push_cast; ring] using h
  realExtensionNorm m := prodRealExtensionNorm a b m c α β
  realExtensionNorm_tmul_one m x := by
    have : Nonempty (InfinitePlace ℚ) := ⟨Rat.infinitePlace⟩; rw [ciSup_const]
    have hcoord (i j : ℕ) : prodCoordExt a b m i j ((1 : ℝ) ⊗ₜ[ℤ] x) =
        (x.1.coeff (prodIdx i j) : ℝ) := one_mul _
    change prodWeightedSum m a b c α β (fun i j ↦ prodCoordExt a b m i j ((1 : ℝ) ⊗ₜ[ℤ] x)) = _
    simp_rw [hcoord]
  realExtensionNorm_eq_zero_iff m u := prodRealExtensionNorm_eq_zero_iff a b m c α β u

theorem toricProdProjLineBundle_series_def (a b : ℕ) (c α β : ℝ) :
    (toricProdProjLineBundle a b c α β).series = fun m ↦
      Submodule.span ℚ (Set.range fun ij : Fin (m * a + 1) × Fin (m * b + 1) ↦
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ (ij.1 : ℕ) *
          MvPolynomial.X (1 : Fin 2) ^ (ij.2 : ℕ)) := by
  ext m p; refine ⟨fun hp ↦ ?_, fun hp ↦ Submodule.span_le.mpr ?_ hp⟩
  · rw [show p = ∑ ij : Fin (m * a + 1) × Fin (m * b + 1), (p.coeff (prodIdx ij.1 ij.2)) •
        ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ (ij.1 : ℕ) *
          MvPolynomial.X (1 : Fin 2) ^ (ij.2 : ℕ)) by
      simpa [Submodule.coe_sum, prodMonom] using
        congrArg Subtype.val (prodSeries_eq_sum_fin a b m ⟨p, hp⟩)]
    exact Submodule.sum_mem _ fun ij _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨ij, rfl⟩)
  · rintro q ⟨ij, rfl⟩
    exact X_pow_mul_X_pow_mem_prodSeries (Nat.lt_succ_iff.mp ij.1.2) (Nat.lt_succ_iff.mp ij.2.2)

theorem toricProdProjLineBundle_series_apply (a b m : ℕ) (c α β : ℝ) :
    (toricProdProjLineBundle a b c α β).series m =
      Submodule.span ℚ (Set.range fun ij : Fin (m * a + 1) × Fin (m * b + 1) ↦
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ (ij.1 : ℕ) *
          MvPolynomial.X (1 : Fin 2) ^ (ij.2 : ℕ)) :=
  congrFun (toricProdProjLineBundle_series_def a b c α β) m

@[simp]
theorem mem_toricProdProjLineBundle_series_iff (a b m : ℕ) (c α β : ℝ)
    (p : MvPolynomial (Fin 2) ℚ) :
    p ∈ (toricProdProjLineBundle a b c α β).series m ↔
      ∀ s ∈ p.support, s 0 ≤ m * a ∧ s 1 ≤ m * b :=
  Iff.rfl

private noncomputable def prodBundleMonom (a b m : ℕ) (c α β : ℝ)
    (i : Fin (m * a + 1)) (j : Fin (m * b + 1)) :
    (toricProdProjLineBundle a b c α β).series m :=
  ⟨MvPolynomial.X 0 ^ (i : ℕ) * MvPolynomial.X 1 ^ (j : ℕ),
    X_pow_mul_X_pow_mem_prodSeries (Nat.lt_succ_iff.mp i.2) (Nat.lt_succ_iff.mp j.2)⟩

private lemma mem_prodIntegralSections_iff (a b m : ℕ) (x : prodSeries a b m) :
    x ∈ prodIntegralSections a b m ↔
      ∀ i j : ℕ, i ≤ m * a → j ≤ m * b →
        ∃ z : ℤ, x.1.coeff (Finsupp.single 0 i + Finsupp.single 1 j) = (z : ℚ) := by
  rw [prodIntegralSections, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨f, rfl⟩ i j hi hj
    let target : Fin (m * a + 1) × Fin (m * b + 1) :=
      (⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩)
    refine ⟨Rat.ringOfIntegersEquiv (f target), ?_⟩
    rw [Submodule.coe_sum, MvPolynomial.coeff_sum]
    have hterm (ij : Fin (m * a + 1) × Fin (m * b + 1)) :
        (f ij • prodMonom a b m ij.1 ij.2).1.coeff (prodIdx i j) =
          if ij = target then algebraMap (𝓞 ℚ) ℚ (f ij) else 0 := by
      change (algebraMap (𝓞 ℚ) ℚ (f ij) •
          ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ (ij.1 : ℕ) *
            MvPolynomial.X (1 : Fin 2) ^ (ij.2 : ℕ))).coeff (prodIdx i j) = _
      rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_pow_mul_X_pow]
      by_cases hij : ij = target
      · subst hij; simp [target]
      · have hne : ¬((ij.1 : ℕ) = i ∧ (ij.2 : ℕ) = j) :=
          fun ⟨h1, h2⟩ ↦ hij (Prod.ext (Fin.ext h1) (Fin.ext h2))
        simp [hij, hne]
    refine (Finset.sum_congr rfl fun ij _ ↦ hterm ij).trans ?_; simp [Finset.sum_ite_eq']
  · intro hx
    choose z hzx using fun ij : Fin (m * a + 1) × Fin (m * b + 1) ↦
      hx ij.1 ij.2 (Nat.lt_succ_iff.mp ij.1.2) (Nat.lt_succ_iff.mp ij.2.2)
    refine ⟨fun ij ↦ Rat.ringOfIntegersEquiv.symm (z ij), Subtype.ext ?_⟩
    rw [Submodule.coe_sum]
    conv_rhs => rw [prodSeries_eq_sum_fin a b m x, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, ← algebraMap_smul ℚ,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap, Rat.ringOfIntegersEquiv_symm_apply_coe]
    exact congrArg (· • (prodMonom a b m ij.1 ij.2).1) (hzx ij).symm

@[simp]
theorem mem_toricProdProjLineBundle_integralSections_iff (a b m : ℕ) (c α β : ℝ)
    (x : (toricProdProjLineBundle a b c α β).series m) :
    x ∈ (toricProdProjLineBundle a b c α β).integralSections m ↔
      ∀ i j : ℕ, i ≤ m * a → j ≤ m * b →
        ∃ z : ℤ, x.1.coeff (Finsupp.single 0 i + Finsupp.single 1 j) = (z : ℚ) :=
  mem_prodIntegralSections_iff a b m x

@[simp]
theorem toricProdProjLineBundle_placeNorm_apply (a b m : ℕ) (c α β : ℝ)
    (w : InfinitePlace ℚ) (x : (toricProdProjLineBundle a b c α β).series m) :
    (toricProdProjLineBundle a b c α β).placeNorm m w x =
      ∑ i ∈ Finset.range (m * a + 1), ∑ j ∈ Finset.range (m * b + 1),
        |(x.1.coeff (Finsupp.single 0 i + Finsupp.single 1 j) : ℝ)| *
          Real.exp (-((m : ℝ) * c + α * (i : ℝ) + β * (j : ℝ))) := by
  unfold toricProdProjLineBundle prodWeightedSum prodIdx; rfl

@[simp]
theorem toricProdProjLineBundle_sectionNorm_apply (a b m : ℕ) (c α β : ℝ)
    (x : (toricProdProjLineBundle a b c α β).series m) :
    (toricProdProjLineBundle a b c α β).sectionNorm m x =
      ∑ i ∈ Finset.range (m * a + 1), ∑ j ∈ Finset.range (m * b + 1),
        |(x.1.coeff (Finsupp.single 0 i + Finsupp.single 1 j) : ℝ)| *
          Real.exp (-((m : ℝ) * c + α * (i : ℝ) + β * (j : ℝ))) := by
  have : Nonempty (InfinitePlace ℚ) := ⟨Rat.infinitePlace⟩
  rw [(toricProdProjLineBundle a b c α β).sectionNorm_eq_iSup m x]
  simp_rw [toricProdProjLineBundle_placeNorm_apply]; exact ciSup_const

/-! ### 4. Okounkov Body, Concave Transform, Volume, and Strict Brunn–Minkowski for `ℙ¹ × ℙ¹` -/

private lemma ofLex_lexFinsupp_lexExponent (s : Fin 2 →₀ ℕ) (k : Fin 2) :
    ofLex (lexFinsuppOrderAddEquiv 2 (MvPolynomial.lexExponent 2 s)) k = (s k : ℤ) := by
  rw [ofLex_lexFinsuppOrderAddEquiv_apply, MvPolynomial.ofLex_lexExponent_apply]

private lemma ofPolynomialFlag2_X_pow (i j : ℕ) :
    AdmissibleFlagValuation.ofPolynomialFlag ℚ 2
        ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ i *
          MvPolynomial.X (1 : Fin 2) ^ j) =
      ((toLex ![((i : ℤ)), ((j : ℤ))] : Lex (Fin 2 → ℤ)) :
        WithTop (Lex (Fin 2 → ℤ))) := by
  change (MvPolynomial.lexFlagValuation ℚ 2 _).map (lexFinsuppOrderAddEquiv 2) = _
  rw [X_pow_mul_X_pow_eq_monomial, MvPolynomial.lexFlagValuation_monomial ℚ 2 _ one_ne_zero,
    WithTop.map_coe, WithTop.coe_eq_coe]
  refine ofLex.injective (funext fun k ↦ ?_)
  change ofLex (lexFinsuppOrderAddEquiv 2 (MvPolynomial.lexExponent 2 (prodIdx i j))) k =
    ![((i : ℤ)), ((j : ℤ))] k
  rw [ofLex_lexFinsupp_lexExponent]; fin_cases k <;> simp [prodIdx]

private lemma coeff_ne_zero_of_ofPolynomialFlag2_eq {a b m : ℕ} {c α β : ℝ}
    {f : MvPolynomial (Fin 2) ℚ}
    (hf : f ∈ (toricProdProjLineBundle a b c α β).series m) {γ : Lex (Fin 2 → ℤ)}
    (hγ : AdmissibleFlagValuation.ofPolynomialFlag ℚ 2 f = (γ : WithTop (Lex (Fin 2 → ℤ)))) :
    ∃ i j : ℕ, i ≤ m * a ∧ j ≤ m * b ∧ (i : ℤ) = ofLex γ 0 ∧ (j : ℤ) = ofLex γ 1 ∧
      f.coeff (Finsupp.single 0 i + Finsupp.single 1 j) ≠ 0 := by
  have hf_ne : f ≠ 0 :=
    (AdmissibleFlagValuation.ofPolynomialFlag ℚ 2).toAlgebraValuation.map_ne_top_iff.mp
      (hγ ▸ WithTop.coe_ne_top)
  obtain ⟨s, hs_supp, hmin, _⟩ := MvPolynomial.exists_min_lexExponent ℚ 2 hf_ne
  have hγ_eq : lexFinsuppOrderAddEquiv 2 (MvPolynomial.lexExponent 2 s) = γ := by
    change (MvPolynomial.lexFlagValuation ℚ 2 f).map (lexFinsuppOrderAddEquiv 2) = _ at hγ
    rwa [MvPolynomial.lexFlagValuation_def, hmin, WithTop.map_coe, WithTop.coe_eq_coe] at hγ
  rw [mem_toricProdProjLineBundle_series_iff] at hf
  exact ⟨s 0, s 1, (hf s hs_supp).1, (hf s hs_supp).2,
    hγ_eq ▸ (ofLex_lexFinsupp_lexExponent s 0).symm,
    hγ_eq ▸ (ofLex_lexFinsupp_lexExponent s 1).symm,
    by rw [← finTwo_finsupp_eq s]; exact MvPolynomial.mem_support_iff.mp hs_supp⟩

private lemma tendsto_floor_mul_div_two (a b : ℕ) {x : Fin 2 → ℝ}
    (hx : 0 ≤ x 0 ∧ x 0 ≤ (a : ℝ) ∧ 0 ≤ x 1 ∧ x 1 ≤ (b : ℝ)) :
    Tendsto (fun m : ℕ ↦
        ![((Nat.floor ((m : ℝ) * x 0) : ℕ) : ℝ) / m,
          ((Nat.floor ((m : ℝ) * x 1) : ℕ) : ℝ) / m])
      atTop (𝓝 x) := by
  have hcoord (y : ℝ) (hy0 : 0 ≤ y) :
      Tendsto (fun m : ℕ ↦ ((Nat.floor ((m : ℝ) * y) : ℕ) : ℝ) / m) atTop (𝓝 y) := by
    have hlow : Tendsto (fun m : ℕ ↦ y - 1 / (m : ℝ)) atTop (𝓝 y) := by
      simpa using (tendsto_const_nhds (x := y)).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with m hm
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (Nat.cast_pos.mpr hm)]
      nlinarith [Nat.lt_floor_add_one ((m : ℝ) * y)]
    · filter_upwards [eventually_ge_atTop 1] with m hm
      rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]
      exact (Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) hy0)).trans_eq (mul_comm _ _)
  rw [tendsto_pi_nhds]; intro k; fin_cases k
  · simpa using hcoord (x 0) hx.1
  · simpa using hcoord (x 1) hx.2.2.1

private lemma term_le_prodSectionNorm {a b m i j : ℕ} {c α β : ℝ}
    (hi : i ≤ m * a) (hj : j ≤ m * b)
    (x : (toricProdProjLineBundle a b c α β).series m) :
    |(x.1.coeff (Finsupp.single 0 i + Finsupp.single 1 j) : ℝ)| *
        Real.exp (-((m : ℝ) * c + α * (i : ℝ) + β * (j : ℝ))) ≤
      (toricProdProjLineBundle a b c α β).sectionNorm m x := by
  rw [toricProdProjLineBundle_sectionNorm_apply]
  let g (i' j' : ℕ) : ℝ := |(x.1.coeff (Finsupp.single 0 i' + Finsupp.single 1 j') : ℝ)| *
    Real.exp (-((m : ℝ) * c + α * (i' : ℝ) + β * (j' : ℝ)))
  change g i j ≤ ∑ i' ∈ Finset.range (m * a + 1), ∑ j' ∈ Finset.range (m * b + 1), g i' j'
  exact (Finset.single_le_sum (f := g i)
      (fun _ _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
    (Finset.single_le_sum (f := fun i' ↦ ∑ j' ∈ Finset.range (m * b + 1), g i' j')
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

private lemma isClosed_prodBox (a b : ℕ) :
    IsClosed {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ (a : ℝ) ∧ 0 ≤ x 1 ∧ x 1 ≤ (b : ℝ)} :=
  (isClosed_le continuous_const (continuous_apply 0)).inter
    ((isClosed_le (continuous_apply 0) continuous_const).inter
    ((isClosed_le continuous_const (continuous_apply 1)).inter
    (isClosed_le (continuous_apply 1) continuous_const)))

/-- Linear boundedness of `toricProdProjLineBundle a b c α β` with constant
`C = |c| + |α| * a + |β| * b`. -/
theorem isLinearlyBounded_toricProdProjLineBundle (a b : ℕ) (c α β : ℝ) :
    (toricProdProjLineBundle a b c α β).IsLinearlyBounded := by
  refine ⟨|c| + |α| * (a : ℝ) + |β| * (b : ℝ), by positivity, fun m _ x hx hx0 ↦ ?_⟩
  obtain ⟨⟨i, j⟩, hij_ne⟩ :
      ∃ ij : Fin (m * a + 1) × Fin (m * b + 1), x.1.coeff (prodIdx ij.1 ij.2) ≠ 0 := by
    by_contra h0; push Not at h0; apply hx0; apply Subtype.ext
    rw [congrArg Subtype.val (prodSeries_eq_sum_fin a b m x), Submodule.coe_sum]
    exact Finset.sum_eq_zero fun ij _ ↦ by simp [h0 ij]
  have hi : (i : ℕ) ≤ m * a := Nat.lt_succ_iff.mp i.2
  have hj : (j : ℕ) ≤ m * b := Nat.lt_succ_iff.mp j.2
  obtain ⟨z, hz⟩ := (mem_toricProdProjLineBundle_integralSections_iff a b m c α β x).mp hx i j hi hj
  have hz_ge : (1 : ℝ) ≤
      |(x.1.coeff (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (j : ℕ)) : ℝ)| := by
    rw [hz, Rat.cast_intCast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (fun h ↦ hij_ne (by simpa [prodIdx, h] using hz))
  have hbound : (m : ℝ) * c + α * (i : ℝ) + β * (j : ℝ) ≤
      (m : ℝ) * (|c| + |α| * (a : ℝ) + |β| * (b : ℝ)) := by
    have hα : α * (i : ℝ) ≤ |α| * ((m * a : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_abs_self α) (Nat.cast_nonneg i)).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (abs_nonneg α))
    have hβ : β * (j : ℝ) ≤ |β| * ((m * b : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_abs_self β) (Nat.cast_nonneg j)).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (abs_nonneg β))
    push_cast at hα hβ; linarith [mul_le_mul_of_nonneg_left (le_abs_self c) (Nat.cast_nonneg m)]
  exact (Real.exp_le_exp.mpr (by linarith)).trans
    ((le_mul_of_one_le_left (Real.exp_pos _).le hz_ge).trans (term_le_prodSectionNorm hi hj x))

/-- The Okounkov body of `toricProdProjLineBundle a b c α β` is the rectangle `[0, a] × [0, b]`
in `Fin 2 → ℝ`. -/
theorem okounkovBody_toricProdProjLineBundle (a b : ℕ) (c α β : ℝ) :
    (toricProdProjLineBundle a b c α β).okounkovBody
        (AdmissibleFlagValuation.ofPolynomialFlag ℚ 2) =
      {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ (a : ℝ) ∧ 0 ≤ x 1 ∧ x 1 ≤ (b : ℝ)} := by
  let v := AdmissibleFlagValuation.ofPolynomialFlag ℚ 2
  rw [NormFilteredGradedAlgebra.okounkovBody_def, AlgebraValuation.seriesNewtonOkounkovBody_def,
    AddSubmonoid.newtonOkounkovBody_eq_closure_rescaledPoints]
  apply subset_antisymm
  · refine (isClosed_prodBox a b).closure_subset_iff.mpr fun y hy ↦ ?_
    obtain ⟨m, hm, γ, hγ, rfl⟩ := AddSubmonoid.mem_rescaledPoints_iff.mp hy
    obtain ⟨f, hf, hvf⟩ := (AlgebraValuation.mem_seriesSemigroup_iff ..).mp
      ((AddSubmonoid.mem_gradedLevel_iff ..).mp hγ)
    obtain ⟨i, j, hi, hj, hi_eq, hj_eq, _⟩ := coeff_ne_zero_of_ofPolynomialFlag2_eq hf hvf
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, coordMap_apply, ← hi_eq, ← hj_eq,
      ← div_eq_inv_mul]
    exact ⟨div_nonneg (Nat.cast_nonneg i) hm_pos.le,
      (div_le_iff₀ hm_pos).mpr (by exact_mod_cast hi.trans_eq (mul_comm _ _)),
      div_nonneg (Nat.cast_nonneg j) hm_pos.le,
      (div_le_iff₀ hm_pos).mpr (by exact_mod_cast hj.trans_eq (mul_comm _ _))⟩
  · intro x hx
    refine isClosed_closure.mem_of_tendsto (tendsto_floor_mul_div_two a b hx) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    let im := Nat.floor ((m : ℝ) * x 0); let jm := Nat.floor ((m : ℝ) * x 1)
    have him : im ≤ m * a := Nat.floor_le_of_le (by
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hx.2.1 (Nat.cast_nonneg m))
    have hjm : jm ≤ m * b := Nat.floor_le_of_le (by
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hx.2.2.2 (Nat.cast_nonneg m))
    refine subset_closure (AddSubmonoid.mem_rescaledPoints_iff.mpr
      ⟨m, hm, toLex ![((im : ℤ)), ((jm : ℤ))], (AddSubmonoid.mem_gradedLevel_iff ..).mpr
        ((AlgebraValuation.mem_seriesSemigroup_iff ..).mpr
          ⟨MvPolynomial.X 0 ^ im * MvPolynomial.X 1 ^ jm,
            (mem_toricProdProjLineBundle_series_iff a b m c α β _).mpr
              (mem_prodSeries_iff.mp (X_pow_mul_X_pow_mem_prodSeries him hjm)),
            ofPolynomialFlag2_X_pow im jm⟩), by
        ext k; fin_cases k
        · change ((m : ℝ)⁻¹ * (im : ℝ)) = ((im : ℝ) / m); ring
        · change ((m : ℝ)⁻¹ * (jm : ℝ)) = ((jm : ℝ) / m); ring⟩)

/-- Boundedness of the Okounkov body of `toricProdProjLineBundle a b c α β`. -/
theorem hasBoundedBody_toricProdProjLineBundle (a b : ℕ) (c α β : ℝ) :
    (toricProdProjLineBundle a b c α β).HasBoundedBody
      (AdmissibleFlagValuation.ofPolynomialFlag ℚ 2) := by
  rw [NormFilteredGradedAlgebra.hasBoundedBody_def]
  refine (isCompact_Icc (a := (0 : Fin 2 → ℝ)) (b := ![a, b])).isBounded.subset fun x hx ↦ ?_
  have hbody := AddSubmonoid.rescaledPoints_subset_newtonOkounkovBody _ _ hx
  rw [← AlgebraValuation.seriesNewtonOkounkovBody_def,
    ← NormFilteredGradedAlgebra.okounkovBody_def,
    okounkovBody_toricProdProjLineBundle a b c α β] at hbody
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> fin_cases k <;>
    first | exact hbody.1 | exact hbody.2.1 | exact hbody.2.2.1 | exact hbody.2.2.2

/-- For `1 ≤ a` and `1 ≤ b`, the valuation semigroup of `toricProdProjLineBundle a b c α β`
generates `Lex (Fin 2 → ℤ) × ℤ` as an additive subgroup. -/
theorem group_closure_semigroup_toricProdProjLineBundle {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (c α β : ℝ) :
    AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
      ((AdmissibleFlagValuation.ofPolynomialFlag ℚ 2).toAlgebraValuation.seriesSemigroup
        (toricProdProjLineBundle a b c α β).series : Set (Lex (Fin 2 → ℤ) × ℕ))) = ⊤ := by
  let v := AdmissibleFlagValuation.ofPolynomialFlag ℚ 2
  let H := AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
    (v.toAlgebraValuation.seriesSemigroup (toricProdProjLineBundle a b c α β).series :
      Set (Lex (Fin 2 → ℤ) × ℕ)))
  change H = ⊤
  have h1m : (1 : MvPolynomial (Fin 2) ℚ) ∈ prodSeries a b 1 := by
    simpa using X_pow_mul_X_pow_mem_prodSeries (a := a) (b := b) (m := 1) (i := 0) (j := 0)
      (Nat.zero_le _) (Nat.zero_le _)
  have hX0m : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ∈ prodSeries a b 1 := by
    simpa using X_pow_mul_X_pow_mem_prodSeries (a := a) (b := b) (m := 1) (i := 1) (j := 0)
      (by omega) (Nat.zero_le _)
  have hX1m : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ∈ prodSeries a b 1 := by
    simpa using X_pow_mul_X_pow_mem_prodSeries (a := a) (b := b) (m := 1) (i := 0) (j := 1)
      (Nat.zero_le _) (by omega)
  have h001 : ((0 : Lex (Fin 2 → ℤ)), (1 : ℤ)) ∈ H := AddSubgroup.subset_closure
    ⟨(0, 1), (AlgebraValuation.mem_seriesSemigroup_iff ..).mpr
      ⟨1, h1m, v.toAlgebraValuation.map_one⟩, rfl⟩
  have h101 : (toLex ![(1 : ℤ), 0], (1 : ℤ)) ∈ H := AddSubgroup.subset_closure
    ⟨(toLex ![(1 : ℤ), 0], 1), (AlgebraValuation.mem_seriesSemigroup_iff ..).mpr
      ⟨MvPolynomial.X 0, hX0m, by simpa using ofPolynomialFlag2_X_pow 1 0⟩, rfl⟩
  have h011 : (toLex ![(0 : ℤ), 1], (1 : ℤ)) ∈ H := AddSubgroup.subset_closure
    ⟨(toLex ![(0 : ℤ), 1], 1), (AlgebraValuation.mem_seriesSemigroup_iff ..).mpr
      ⟨MvPolynomial.X 1, hX1m, by simpa using ofPolynomialFlag2_X_pow 0 1⟩, rfl⟩
  have h100 : (toLex ![(1 : ℤ), 0], (0 : ℤ)) ∈ H := by
    simpa [Prod.mk_sub_mk] using H.sub_mem h101 h001
  have h010 : (toLex ![(0 : ℤ), 1], (0 : ℤ)) ∈ H := by
    simpa [Prod.mk_sub_mk] using H.sub_mem h011 h001
  refine top_unique fun ⟨γ, z⟩ _ ↦ ?_
  have hγ_eq : (γ, z) = (ofLex γ 0) • (toLex ![(1 : ℤ), 0], (0 : ℤ)) +
      (ofLex γ 1) • (toLex ![(0 : ℤ), 1], (0 : ℤ)) + z • ((0 : Lex (Fin 2 → ℤ)), 1) := by
    refine Prod.ext (ofLex.injective (funext fun k ↦ ?_)) (by simp)
    change ofLex γ k = (ofLex γ 0 * (![(1 : ℤ), 0] k) + ofLex γ 1 * (![(0 : ℤ), 1] k) + z * 0)
    fin_cases k <;> simp
  exact hγ_eq ▸ H.add_mem (H.add_mem (H.zsmul_mem h100 _) (H.zsmul_mem h010 _)) (H.zsmul_mem h001 _)

private lemma mem_thresholdIntegral_prodBundleMonom_iff {a b m : ℕ} {c α β t : ℝ}
    (i : Fin (m * a + 1)) (j : Fin (m * b + 1)) :
    prodBundleMonom a b m c α β i j ∈
        (toricProdProjLineBundle a b c α β).thresholdIntegral m ((m : ℝ) * t) ↔
      (m : ℝ) * t ≤ (m : ℝ) * c + α * (i : ℝ) + β * (j : ℝ) := by
  rw [NormFilteredGradedAlgebra.mem_thresholdIntegral_iff]
  have hint : prodBundleMonom a b m c α β i j ∈
      (toricProdProjLineBundle a b c α β).integralSections m := by
    rw [mem_toricProdProjLineBundle_integralSections_iff]; intro i' j' _ _
    change ∃ z : ℤ, ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ (i : ℕ) *
        MvPolynomial.X (1 : Fin 2) ^ (j : ℕ)).coeff (prodIdx i' j') = (z : ℚ)
    rw [coeff_X_pow_mul_X_pow]; split_ifs <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
  have hnorm : (toricProdProjLineBundle a b c α β).sectionNorm m
      (prodBundleMonom a b m c α β i j) =
      Real.exp (-((m : ℝ) * c + α * (i : ℝ) + β * (j : ℝ))) := by
    rw [toricProdProjLineBundle_sectionNorm_apply, ← Finset.sum_product']
    have hterm : ∀ ij' ∈ Finset.range (m * a + 1) ×ˢ Finset.range (m * b + 1),
        |((prodBundleMonom a b m c α β i j).1.coeff
            (Finsupp.single 0 ij'.1 + Finsupp.single 1 ij'.2) : ℝ)| *
          Real.exp (-((m : ℝ) * c + α * (ij'.1 : ℝ) + β * (ij'.2 : ℝ))) =
        if ij' = ((i : ℕ), (j : ℕ)) then
          Real.exp (-((m : ℝ) * c + α * (i : ℝ) + β * (j : ℝ))) else 0 := fun ij' _ ↦ by
      change |(((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ (i : ℕ) *
        MvPolynomial.X (1 : Fin 2) ^ (j : ℕ)).coeff (prodIdx ij'.1 ij'.2) : ℝ)| * _ = _
      rw [coeff_X_pow_mul_X_pow]
      by_cases hij : ij' = ((i : ℕ), (j : ℕ))
      · rw [hij]; simp
      · simp [hij, show ¬((i : ℕ) = ij'.1 ∧ (j : ℕ) = ij'.2) from
          fun ⟨h1, h2⟩ ↦ hij (Prod.ext h1.symm h2.symm)]
    rw [Finset.sum_congr rfl hterm]; simp [Finset.sum_ite_eq', i.2, j.2]
  rw [hnorm]
  exact ⟨fun h ↦ by linarith [Real.exp_le_exp.mp h.2],
    fun h ↦ ⟨hint, Real.exp_le_exp.mpr (by linarith)⟩⟩

private lemma le_affine_of_mem_okounkovSlice (a b : ℕ) (c α β : ℝ) {t : ℝ} {x : Fin 2 → ℝ}
    (hx : x ∈ (toricProdProjLineBundle a b c α β).okounkovSlice
      (AdmissibleFlagValuation.ofPolynomialFlag ℚ 2) t) :
    t ≤ c + α * x 0 + β * x 1 := by
  let L := toricProdProjLineBundle a b c α β
  let v := AdmissibleFlagValuation.ofPolynomialFlag ℚ 2
  change x ∈ L.okounkovSlice v t at hx
  rw [NormFilteredGradedAlgebra.okounkovSlice_def, AlgebraValuation.seriesNewtonOkounkovBody_def,
    AddSubmonoid.newtonOkounkovBody_eq_closure_rescaledPoints] at hx
  have hclosed : IsClosed {y : Fin 2 → ℝ | t ≤ c + α * y 0 + β * y 1} :=
    isClosed_le continuous_const ((continuous_const.add
      (continuous_const.mul (continuous_apply 0))).add (continuous_const.mul (continuous_apply 1)))
  refine (hclosed.closure_subset_iff.mpr fun y hy ↦ ?_) hx
  obtain ⟨m, hm, γ, hγ, rfl⟩ := AddSubmonoid.mem_rescaledPoints_iff.mp hy
  obtain ⟨f, hf_slice, hvf⟩ := (AlgebraValuation.mem_seriesSemigroup_iff ..).mp
    ((AddSubmonoid.mem_gradedLevel_iff ..).mp hγ)
  obtain ⟨i, j, hi, hj, hi_eq, hj_eq, hij_ne⟩ :=
    coeff_ne_zero_of_ofPolynomialFlag2_eq (L.slice_le_series t m hf_slice) hvf
  rcases hf_slice with ⟨u, hu_filt, rfl⟩
  obtain ⟨w, hw, hw_ne⟩ : ∃ w ∈ L.thresholdIntegral m ((m : ℝ) * t),
      w.1.coeff (Finsupp.single 0 i + Finsupp.single 1 j) ≠ 0 := by
    by_contra h0; push Not at h0
    have hvan : ∀ z ∈ L.filtration m ((m : ℝ) * t),
        z.1.coeff (Finsupp.single 0 i + Finsupp.single 1 j) = 0 := fun z hz ↦ by
      rw [NormFilteredGradedAlgebra.filtration_def] at hz
      induction hz using Submodule.span_induction with
      | mem w hw => exact h0 w hw
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
      | smul _ _ _ ih => simp [ih]
    exact hij_ne (hvan u hu_filt)
  rw [NormFilteredGradedAlgebra.mem_thresholdIntegral_iff] at hw
  obtain ⟨z, hz⟩ :=
    (mem_toricProdProjLineBundle_integralSections_iff a b m c α β w).mp hw.1 i j hi hj
  have hz_ge : (1 : ℝ) ≤ |(w.1.coeff (Finsupp.single 0 i + Finsupp.single 1 j) : ℝ)| := by
    rw [hz, Rat.cast_intCast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (fun h ↦ hw_ne (by simpa [h] using hz))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmt : (m : ℝ) * t ≤ (m : ℝ) * c + α * (i : ℝ) + β * (j : ℝ) := by
    linarith [Real.exp_le_exp.mp ((le_mul_of_one_le_left (Real.exp_pos _).le hz_ge).trans
      ((term_le_prodSectionNorm hi hj w).trans hw.2))]
  simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, coordMap_apply, ← hi_eq, ← hj_eq,
    Int.cast_natCast, ← div_eq_inv_mul]
  rw [show c + α * ((i : ℝ) / m) + β * ((j : ℝ) / m) =
      ((m : ℝ) * c + α * (i : ℝ) + β * (j : ℝ)) / m by field_simp [hm_pos.ne'], le_div_iff₀ hm_pos]
  linarith

private lemma mem_okounkovSlice_of_lt_affine (a b : ℕ) (c α β : ℝ) {t : ℝ} {x : Fin 2 → ℝ}
    (hx : 0 ≤ x 0 ∧ x 0 ≤ (a : ℝ) ∧ 0 ≤ x 1 ∧ x 1 ≤ (b : ℝ))
    (ht : t < c + α * x 0 + β * x 1) :
    x ∈ (toricProdProjLineBundle a b c α β).okounkovSlice
      (AdmissibleFlagValuation.ofPolynomialFlag ℚ 2) t := by
  let L := toricProdProjLineBundle a b c α β
  let v := AdmissibleFlagValuation.ofPolynomialFlag ℚ 2
  change x ∈ L.okounkovSlice v t
  let i (m : ℕ) : ℕ := Nat.floor ((m : ℝ) * x 0)
  let j (m : ℕ) : ℕ := Nat.floor ((m : ℝ) * x 1)
  have htend := tendsto_floor_mul_div_two a b hx
  have htend0 : Tendsto (fun m : ℕ ↦ (i m : ℝ) / m) atTop (𝓝 (x 0)) := by
    simpa using (tendsto_pi_nhds.mp htend) 0
  have htend1 : Tendsto (fun m : ℕ ↦ (j m : ℝ) / m) atTop (𝓝 (x 1)) := by
    simpa using (tendsto_pi_nhds.mp htend) 1
  have htend_aff : Tendsto (fun m : ℕ ↦ c + α * ((i m : ℝ) / m) + β * ((j m : ℝ) / m))
      atTop (𝓝 (c + α * x 0 + β * x 1)) :=
    ((tendsto_const_nhds (x := c)).add (htend0.const_mul α)).add (htend1.const_mul β)
  refine (L.isClosed_okounkovSlice v t).mem_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop 1, htend_aff.eventually (lt_mem_nhds ht)] with m hm htm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have him : i m ≤ m * a := Nat.floor_le_of_le (by
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hx.2.1 (Nat.cast_nonneg m))
  have hjm : j m ≤ m * b := Nat.floor_le_of_le (by
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hx.2.2.2 (Nat.cast_nonneg m))
  have hmt : (m : ℝ) * t ≤ (m : ℝ) * c + α * (i m : ℝ) + β * (j m : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left htm.le hm_pos.le
    rwa [show (m : ℝ) * (c + α * ((i m : ℝ) / m) + β * ((j m : ℝ) / m)) =
      (m : ℝ) * c + α * (i m : ℝ) + β * (j m : ℝ) by field_simp [hm_pos.ne']] at hmul
  have hmon_mem : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ i m *
      MvPolynomial.X (1 : Fin 2) ^ j m ∈ L.slice t m :=
    ⟨prodBundleMonom a b m c α β ⟨i m, Nat.lt_succ_of_le him⟩ ⟨j m, Nat.lt_succ_of_le hjm⟩,
      Submodule.subset_span ((mem_thresholdIntegral_prodBundleMonom_iff _ _).mpr hmt), rfl⟩
  rw [NormFilteredGradedAlgebra.okounkovSlice_def, AlgebraValuation.seriesNewtonOkounkovBody_def]
  refine AddSubmonoid.rescaledPoints_subset_newtonOkounkovBody _ _
    (AddSubmonoid.mem_rescaledPoints_iff.mpr ⟨m, hm, toLex ![((i m : ℤ)), ((j m : ℤ))],
      (AddSubmonoid.mem_gradedLevel_iff ..).mpr
        ((AlgebraValuation.mem_seriesSemigroup_iff ..).mpr ⟨_, hmon_mem,
          ofPolynomialFlag2_X_pow _ _⟩), by
      ext k; fin_cases k
      · change ((m : ℝ)⁻¹ * (i m : ℝ)) = ((i m : ℝ) / m); ring
      · change ((m : ℝ)⁻¹ * (j m : ℝ)) = ((j m : ℝ) / m); ring⟩)

/-- Exact formula for the Boucksom–Chen concave transform of `toricProdProjLineBundle a b c α β`:
`G(x) = c + α * x 0 + β * x 1` on `[0, a] × [0, b]`. -/
theorem concaveTransformReal_toricProdProjLineBundle (a b : ℕ) (c α β : ℝ) {x : Fin 2 → ℝ}
    (hx : 0 ≤ x 0 ∧ x 0 ≤ (a : ℝ) ∧ 0 ≤ x 1 ∧ x 1 ≤ (b : ℝ)) :
    (toricProdProjLineBundle a b c α β).concaveTransformReal
        (AdmissibleFlagValuation.ofPolynomialFlag ℚ 2) x =
      c + α * x 0 + β * x 1 := by
  let L := toricProdProjLineBundle a b c α β
  let v := AdmissibleFlagValuation.ofPolynomialFlag ℚ 2
  change L.concaveTransformReal v x = c + α * x 0 + β * x 1
  have hx_mem : x ∈ ⋃ t : ℝ, L.okounkovSlice v t := Set.mem_iUnion.mpr
    ⟨c + α * x 0 + β * x 1 - 1, mem_okounkovSlice_of_lt_affine a b c α β hx (sub_one_lt _)⟩
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun ε hε ↦ by
    linarith [L.le_concaveTransformReal_of_mem_okounkovSlice v
      (isLinearlyBounded_toricProdProjLineBundle a b c α β)
      (mem_okounkovSlice_of_lt_affine a b c α β hx (sub_lt_self _ hε))])
  rw [← EReal.coe_le_coe_iff, L.coe_concaveTransformReal_of_mem_iUnion v
      (isLinearlyBounded_toricProdProjLineBundle a b c α β) hx_mem,
    NormFilteredGradedAlgebra.concaveTransform_def]
  exact sSup_le fun _ ⟨_, ht, h_eq⟩ ↦
    h_eq ▸ EReal.coe_le_coe_iff.mpr (le_affine_of_mem_okounkovSlice a b c α β ht)

/-- Closed-form rank-`2` Arakelov volume of `toricProdProjLineBundle a b c α β` for
`1 ≤ a`, `1 ≤ b`, `0 ≤ c`, `0 ≤ α`, `0 ≤ β`:
`vol̂ = 6 * a * b * (c + α * (a / 2) + β * (b / 2))`. -/
theorem arakelovVol_toricProdProjLineBundle {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {c α β : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (toricProdProjLineBundle a b c α β).arakelovVol 2 =
      6 * ((a : ℝ) * (b : ℝ)) * (c + α * ((a : ℝ) / 2) + β * ((b : ℝ) / 2)) := by
  let L := toricProdProjLineBundle a b c α β
  let v := AdmissibleFlagValuation.ofPolynomialFlag ℚ 2
  let box := {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ (a : ℝ) ∧ 0 ≤ x 1 ∧ x 1 ≤ (b : ℝ)}
  rw [L.arakelovVol_eq_factorial_mul_integral v
      (isLinearlyBounded_toricProdProjLineBundle a b c α β)
      (hasBoundedBody_toricProdProjLineBundle a b c α β)
      (group_closure_semigroup_toricProdProjLineBundle ha hb c α β),
    show (Module.finrank ℚ ℚ : ℝ) * (Nat.factorial (2 + 1) : ℝ) = 6 by
      rw [Module.finrank_self]; norm_num,
    okounkovBody_toricProdProjLineBundle a b c α β]
  have hcongr : Set.EqOn
      (fun x : Fin 2 → ℝ ↦ max (L.concaveTransformReal v x) 0)
      (fun x : Fin 2 → ℝ ↦ c + α * x 0 + β * x 1) box := fun x hx ↦ by
    dsimp only
    rw [concaveTransformReal_toricProdProjLineBundle a b c α β hx, max_eq_left]
    exact add_nonneg (add_nonneg hc (mul_nonneg hα hx.1)) (mul_nonneg hβ hx.2.2.1)
  rw [setIntegral_congr_fun (isClosed_prodBox a b).measurableSet hcongr]
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ))
  have hmp_symm : MeasurePreserving e.symm volume volume := by
    have hmp₂ : MeasurePreserving
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ))
        volume volume := by
      rw [Measure.volume_eq_prod ℝ (Fin 1 → ℝ), Measure.volume_eq_prod ℝ ℝ]
      exact (MeasurePreserving.id volume).prod (volume_preserving_funUnique (Fin 1) ℝ)
    exact (hmp₂.comp (volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0)).symm
  have he_apply (x : Fin 2 → ℝ) : e x = (x 0, x 1) := by
    ext <;> [rfl; exact show x ((0 : Fin 2).succAbove 0) = x 1 from rfl]
  have himage : e.symm '' (Set.Icc 0 (a : ℝ) ×ˢ Set.Icc 0 (b : ℝ)) = box := by
    rw [e.symm.image_eq_preimage_symm]; ext x
    simp only [box, MeasurableEquiv.symm_symm, Set.mem_preimage, Set.mem_prod, Set.mem_Icc,
      Set.mem_ofPred_eq, he_apply]; tauto
  have hint_prod : ∫ x in box, (c + α * x 0 + β * x 1) =
      ∫ p in Set.Icc (0 : ℝ) (a : ℝ) ×ˢ Set.Icc (0 : ℝ) (b : ℝ), (c + α * p.1 + β * p.2) := by
    rw [← himage, hmp_symm.setIntegral_image_emb e.symm.measurableEmbedding]
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ ?_
    have hp := e.apply_symm_apply p; rw [he_apply] at hp
    rw [show e.symm p 0 = p.1 from congrArg Prod.fst hp,
      show e.symm p 1 = p.2 from congrArg Prod.snd hp]
  have hint_on : IntegrableOn (fun p : ℝ × ℝ ↦ c + α * p.1 + β * p.2)
      (Set.Icc (0 : ℝ) (a : ℝ) ×ˢ Set.Icc (0 : ℝ) (b : ℝ)) volume :=
    ((continuous_const.add (continuous_const.mul continuous_fst)).add
      (continuous_const.mul continuous_snd)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hint_lin (d₀ s₁ s₂ : ℝ) (hd₀ : 0 ≤ d₀) :
      ∫ y in Set.Icc 0 d₀, (s₁ + s₂ * y) = d₀ * s₁ + s₂ * (d₀ ^ 2 / 2) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hd₀]
    have hderiv : ∀ y ∈ Set.uIcc 0 d₀,
        HasDerivAt (fun t : ℝ ↦ s₁ * t + s₂ * (t ^ 2 / 2)) (s₁ + s₂ * y) y := fun y _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ s₁ * t) s₁ y := by
        simpa using (hasDerivAt_id y).const_mul s₁
      have h2 : HasDerivAt (fun t : ℝ ↦ s₂ * (t ^ 2 / 2)) (s₂ * y) y := by
        simpa using ((hasDerivAt_pow 2 y).div_const 2).const_mul s₂
      exact h1.add h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    ring
  rw [hint_prod, Measure.volume_eq_prod ℝ ℝ, setIntegral_prod _ hint_on]
  simp_rw [hint_lin _ _ _ (Nat.cast_nonneg b)]
  rw [show (fun u : ℝ ↦ (b : ℝ) * (c + α * u) + β * ((b : ℝ) ^ 2 / 2)) =
        fun u : ℝ ↦ ((b : ℝ) * c + β * ((b : ℝ) ^ 2 / 2)) + ((b : ℝ) * α) * u from
      funext fun _ ↦ by ring,
    hint_lin _ _ _ (Nat.cast_nonneg a)]
  ring

/-- Product compatibility of toric bundles on `ℙ¹_ℤ × ℙ¹_ℤ`:
`𝒪(a₁, b₁)_{c₁, α, β} ⊗ 𝒪(a₂, b₂)_{c₂, α, β} → 𝒪(a₁ + a₂, b₁ + b₂)_{c₁ + c₂, α, β}`. -/
theorem productCompatible_toricProdProjLineBundle (a₁ b₁ a₂ b₂ : ℕ) (c₁ c₂ α β : ℝ) :
    NormFilteredGradedAlgebra.ProductCompatible
      (toricProdProjLineBundle a₁ b₁ c₁ α β)
      (toricProdProjLineBundle a₂ b₂ c₂ α β)
      (toricProdProjLineBundle (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) α β) where
  series_mul_le m := by
    rw [Submodule.mul_le]; intro p hp q hq
    simp only [mem_toricProdProjLineBundle_series_iff] at hp hq ⊢; intro s hs
    obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hs)
    simp only [Finsupp.add_apply, mul_add]
    exact ⟨add_le_add (hp s₁ hs₁).1 (hq s₂ hs₂).1, add_le_add (hp s₁ hs₁).2 (hq s₂ hs₂).2⟩
  integral_mul_mem {m _ _} hx hy :=
    prodIntegralSections_mul_mem_general (by ring) (by ring) hx hy _
  placeNorm_mul_le m w x y := by
    simp only [toricProdProjLineBundle_placeNorm_apply]
    have h := prodWeightedSum_mul_le (A₁ := m * a₁) (B₁ := m * b₁) (A₂ := m * a₂) (B₂ := m * b₂)
      (mc₁ := (m : ℝ) * c₁) (mc₂ := (m : ℝ) * c₂) α β
      ((mem_toricProdProjLineBundle_series_iff a₁ b₁ m c₁ α β x.1).mp x.2)
      ((mem_toricProdProjLineBundle_series_iff a₂ b₂ m c₂ α β y.1).mp y.2)
    unfold prodIdx at h
    rwa [mul_add m a₁ a₂, mul_add m b₁ b₂,
      show (m : ℝ) * (c₁ + c₂) = (m : ℝ) * c₁ + (m : ℝ) * c₂ by ring]

/-- **Strict arithmetic Brunn–Minkowski witness on `ℙ¹_ℤ × ℙ¹_ℤ`**:
for `L₁ = 𝒪(2, 1)_{1,1,1}`, `L₂ = 𝒪(1, 2)_{2,1,1}`, `L₃ = 𝒪(3, 3)_{3,1,1}`, one has
`vol̂(L₁) = 30`, `vol̂(L₂) = 42`, `vol̂(L₃) = 324`, `ProductCompatible L₁ L₂ L₃`, and
`30^{1/3} + 42^{1/3} < 324^{1/3}`. -/
theorem strict_brunn_minkowski_toricProdProjLine :
    let L₁ := toricProdProjLineBundle 2 1 1 1 1
    let L₂ := toricProdProjLineBundle 1 2 2 1 1
    let L₃ := toricProdProjLineBundle 3 3 3 1 1
    L₁.arakelovVol 2 = 30 ∧ L₂.arakelovVol 2 = 42 ∧ L₃.arakelovVol 2 = 324 ∧
      NormFilteredGradedAlgebra.ProductCompatible L₁ L₂ L₃ ∧
      L₁.arakelovVol 2 ^ ((2 + 1 : ℝ)⁻¹) + L₂.arakelovVol 2 ^ ((2 + 1 : ℝ)⁻¹) <
        L₃.arakelovVol 2 ^ ((2 + 1 : ℝ)⁻¹) := by
  dsimp only
  have hv₁ : (toricProdProjLineBundle 2 1 1 1 1).arakelovVol 2 = 30 := by
    rw [arakelovVol_toricProdProjLineBundle (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num)]; norm_num
  have hv₂ : (toricProdProjLineBundle 1 2 2 1 1).arakelovVol 2 = 42 := by
    rw [arakelovVol_toricProdProjLineBundle (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num)]; norm_num
  have hv₃ : (toricProdProjLineBundle 3 3 3 1 1).arakelovVol 2 = 324 := by
    rw [arakelovVol_toricProdProjLineBundle (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num)]; norm_num
  have hcomp : NormFilteredGradedAlgebra.ProductCompatible (toricProdProjLineBundle 2 1 1 1 1)
      (toricProdProjLineBundle 1 2 2 1 1) (toricProdProjLineBundle 3 3 3 1 1) := by
    have h := productCompatible_toricProdProjLineBundle 2 1 1 2 1 2 1 1
    rwa [show (1 + 2 : ℝ) = 3 by norm_num] at h
  have hpow {x : ℝ} (hx : 0 ≤ x) : (x ^ (3 : ℝ)) ^ ((2 + 1 : ℝ)⁻¹) = x := by
    rw [← Real.rpow_mul hx, show (3 : ℝ) * (2 + 1 : ℝ)⁻¹ = 1 by norm_num, Real.rpow_one]
  have hlt {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (h : x < q ^ (3 : ℝ)) :
      x ^ ((2 + 1 : ℝ)⁻¹) < q := by
    have hr := Real.rpow_lt_rpow hx h (by norm_num : (0 : ℝ) < (2 + 1 : ℝ)⁻¹); rwa [hpow hq] at hr
  have h30 := hlt (by norm_num) (by norm_num)
    (by norm_num [Real.rpow_ofNat] : (30 : ℝ) < (16 / 5 : ℝ) ^ (3 : ℝ))
  have h42 := hlt (by norm_num) (by norm_num)
    (by norm_num [Real.rpow_ofNat] : (42 : ℝ) < (7 / 2 : ℝ) ^ (3 : ℝ))
  have h324 : (16 / 5 : ℝ) + 7 / 2 < (324 : ℝ) ^ ((2 + 1 : ℝ)⁻¹) := by
    have hr := Real.rpow_lt_rpow (by positivity)
      (by norm_num [Real.rpow_ofNat] : (16 / 5 + 7 / 2 : ℝ) ^ (3 : ℝ) < 324)
      (by norm_num : (0 : ℝ) < (2 + 1 : ℝ)⁻¹)
    rwa [hpow (by positivity)] at hr
  refine ⟨hv₁, hv₂, hv₃, hcomp, ?_⟩; rw [hv₁, hv₂, hv₃]; linarith

/-! ### 5. Non-Vacuity Joint-Hypothesis Witnesses -/

/-- Joint-hypothesis non-vacuity witness for `chen_okounkov_volume_asymptotics` and
`chen_arithmetic_fujita_approximation` instantiated on `toricProjLineBundle 2` at `ε = 1 / 2`. -/
theorem witness_chen_okounkov_fujita_toricProjLine :
    let L := toricProjLineBundle 2
    let v := AdmissibleFlagValuation.ofPolynomialFlag ℚ 1
    (Tendsto (fun m : ℕ ↦ L.h0Hat m / ((m : ℝ) ^ 2 / (Nat.factorial 2 : ℝ)))
        atTop
        (𝓝 ((Module.finrank ℚ ℚ : ℝ) * (Nat.factorial 2 : ℝ) *
          ∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0)) ∧
      L.arakelovVol 1 = 2 ∧ L.normalizedArakelovVol 1 = 2 ∧
      ConcaveOn ℝ (⋃ t : ℝ, L.okounkovSlice v t) (L.concaveTransformReal v)) ∧
    (∃ (p : ℕ) (hp : 1 ≤ p) (t₁ : ℝ), 0 < t₁ ∧
      ∃ (F : Finset (L.series p)) (hF : ∀ x ∈ F, x ∈ L.smallIntegralSections p),
        (∀ x ∈ F, x ∈ L.thresholdIntegral p ((p : ℝ) * t₁)) ∧
        (L.subalgebraGeneratedBy p hp F hF).IsLinearlyBounded ∧
        (L.subalgebraGeneratedBy p hp F hF).HasBoundedBody v ∧
        AddSubgroup.closure (Prod.map id (Nat.cast : ℕ → ℤ) ''
          (v.toAlgebraValuation.seriesSemigroup
            (L.subalgebraGeneratedBy p hp F hF).series : Set (Lex (Fin 1 → ℤ) × ℕ))) = ⊤ ∧
        L.arakelovVol 1 - (1 / 2 : ℝ) <
          (L.subalgebraGeneratedBy p hp F hF).arakelovVol 1 / (p : ℝ) ^ 2 ∧
        (L.subalgebraGeneratedBy p hp F hF).arakelovVol 1 / (p : ℝ) ^ 2 ≤ L.arakelovVol 1 ∧
        L.normalizedArakelovVol 1 - (1 / 2 : ℝ) <
          (L.subalgebraGeneratedBy p hp F hF).normalizedArakelovVol 1 / (p : ℝ) ^ 2 ∧
        (L.subalgebraGeneratedBy p hp F hF).normalizedArakelovVol 1 / (p : ℝ) ^ 2 ≤
          L.normalizedArakelovVol 1) := by
  let L := toricProjLineBundle 2; let v := AdmissibleFlagValuation.ofPolynomialFlag ℚ 1
  have hlin := isLinearlyBounded_toricProjLineBundle 2
  have hbdd := hasBoundedBody_toricProjLineBundle 2
  have hgen := group_closure_semigroup_toricProjLineBundle (by decide : 1 ≤ 2)
  have hvol2 : L.arakelovVol 1 = 2 := arakelovVol_toricProjLineBundle_two
  have hnorm2 : L.normalizedArakelovVol 1 = 2 := by
    rw [L.normalizedArakelovVol_eq_arakelovVol_of_finrank_eq_one (Module.finrank_self ℚ), hvol2]
  obtain ⟨htend, _, _, hconc⟩ := chen_okounkov_volume_asymptotics L v hlin hbdd hgen
  exact ⟨⟨htend, hvol2, hnorm2, hconc⟩,
    chen_arithmetic_fujita_approximation L v hlin hbdd hgen (by linarith) (by norm_num)⟩

/-- Joint-hypothesis non-vacuity witness for `chen_arithmetic_brunn_minkowski` and
`strict_brunn_minkowski_toricProdProjLine` on
`(toricProdProjLineBundle 2 1 1 1 1, toricProdProjLineBundle 1 2 2 1 1,
toricProdProjLineBundle 3 3 3 1 1)`. -/
theorem witness_chen_brunn_minkowski_toricProdProjLine :
    let L₁ := toricProdProjLineBundle 2 1 1 1 1
    let L₂ := toricProdProjLineBundle 1 2 2 1 1
    let L₃ := toricProdProjLineBundle 3 3 3 1 1
    L₁.arakelovVol 2 = 30 ∧ L₂.arakelovVol 2 = 42 ∧ L₃.arakelovVol 2 = 324 ∧
      L₁.arakelovVol 2 ^ ((2 + 1 : ℝ)⁻¹) + L₂.arakelovVol 2 ^ ((2 + 1 : ℝ)⁻¹) <
        L₃.arakelovVol 2 ^ ((2 + 1 : ℝ)⁻¹) ∧
      L₁.normalizedArakelovVol 2 ^ ((2 + 1 : ℝ)⁻¹) +
          L₂.normalizedArakelovVol 2 ^ ((2 + 1 : ℝ)⁻¹) ≤
        L₃.normalizedArakelovVol 2 ^ ((2 + 1 : ℝ)⁻¹) := by
  let L₁ := toricProdProjLineBundle 2 1 1 1 1; let L₂ := toricProdProjLineBundle 1 2 2 1 1
  let L₃ := toricProdProjLineBundle 3 3 3 1 1; let v := AdmissibleFlagValuation.ofPolynomialFlag ℚ 2
  obtain ⟨hv₁, hv₂, hv₃, hcomp, hstrict⟩ := strict_brunn_minkowski_toricProdProjLine
  have hbm := chen_arithmetic_brunn_minkowski hcomp v
    (isLinearlyBounded_toricProdProjLineBundle 2 1 1 1 1)
    (hasBoundedBody_toricProdProjLineBundle 2 1 1 1 1)
    (group_closure_semigroup_toricProdProjLineBundle (by decide) (by decide) 1 1 1)
    (isLinearlyBounded_toricProdProjLineBundle 1 2 2 1 1)
    (hasBoundedBody_toricProdProjLineBundle 1 2 2 1 1)
    (group_closure_semigroup_toricProdProjLineBundle (by decide) (by decide) 2 1 1)
    (isLinearlyBounded_toricProdProjLineBundle 3 3 3 1 1)
    (hasBoundedBody_toricProdProjLineBundle 3 3 3 1 1)
    (group_closure_semigroup_toricProdProjLineBundle (by decide) (by decide) 3 1 1)
    ⟨0, mem_okounkovSlice_of_lt_affine 2 1 1 1 1 ⟨le_rfl, by norm_num, le_rfl, by norm_num⟩
      (by norm_num)⟩
    ⟨0, mem_okounkovSlice_of_lt_affine 1 2 2 1 1 ⟨le_rfl, by norm_num, le_rfl, by norm_num⟩
      (by norm_num)⟩
  exact ⟨hv₁, hv₂, hv₃, hstrict, hbm.2⟩

end

end AlgebraicGeometry.ArithmeticOkounkovFujita
