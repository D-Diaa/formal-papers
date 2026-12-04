module
public import PaperLib.Dynamics.Ergodic.KoopmanSpectrum
public import PaperLib.Dynamics.NilfactorGowers.HostKraFactor
public import PaperLib.Dynamics.NilfactorGowers.HostKraSeminorm
public import PaperLib.Dynamics.NilfactorGowers.KroneckerFactor
public import PaperLib.Dynamics.NilfactorGowers.VariationOscillation
public import PaperLib.Meta.Megatheorem
public import Mathlib.Algebra.Polynomial.Eval.Defs
import PaperLib.Dynamics.NilfactorGowers.PolynomialErgodic
import PaperLib.Dynamics.NilfactorGowers.SkewProduct
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.Real.Irrational
/-!
# Bilinear Polynomial Ergodic Theorem, Variational Bounds, and Weak-Mixing Recurrence

This module defines canonical bilinear polynomial ergodic averages
$B_N^P(f_1, f_2)(x) = \frac{1}{N} \sum_{n=1}^N f_1(T^n x) f_2(T^{P(n)} x)$ for invertible
measure-preserving transformations `T : X ≃ᵐ X`, registers the Krause–Mirek–Tao bilinear
polynomial variational ergodic theorem as a canonical `megatheorem` pillar, proves (Lean with
standard axioms)
base-case witnesses and hypothesis-sharpness counterexamples, and deduces Banach-range maximal
inequalities, pointwise/$L^q$ convergence, Kronecker and Host–Kra $\mathcal{Z}_1(X)$ vanishing,
and weak-mixing bilinear mixing, natural density, and recurrence.

## Main declarations

* Averages and API: `MeasureTheory.bilinearPolyErgodicAverage` (`_def`, `_apply`,
  `measurable_bilinearPolyErgodicAverage`, `eLpNorm_bilinearPolyErgodicAverage_one_le`,
  `memLp_bilinearPolyErgodicAverage_one`).
* Canonical pillar: `MeasureTheory.krause_mirek_tao_bilinear_polynomial_ergodic`.
* Base cases (under standard Lean axioms) (`MeasurableEquiv.refl` and `ZMod 2`):
  `MeasureTheory.krause_mirek_tao_bilinear_refl`,
  `MeasureTheory.krause_mirek_tao_bilinear_zmodTwo`.
* Sharpness witnesses (under standard Lean axioms) (`r ≤ 1`, Hölder exponent `< 1` on `ZMod (R ^
  4)`,
  degree `1` on
  `AddCircle.heisenbergSkew`, and non-weakly-mixing on `ZMod 2`):
  `MeasureTheory.not_krause_mirek_tao_variation_of_le_one`,
  `MeasureTheory.not_krause_mirek_tao_variation_of_holderExp_lt_one`,
  `MeasureTheory.not_krause_mirek_tao_kronecker_of_degree_one`,
  `MeasureTheory.not_krause_mirek_tao_mixing_of_not_weaklyMixing`.
* Proved `@[megatheorem_corollary]` consequences:
  `MeasureTheory.eLpNorm_maximalSupFunctional_bilinearPolyErgodicAverage_le`,
  `MeasureTheory.exists_tendsto_ae_and_eLpNorm_bilinearPolyErgodicAverage`,
  `MeasureTheory.tendsto_ae_bilinearPolyErgodicAverage_zero_of_kroneckerProjection_eq_zero`,
  `MeasureTheory.tendsto_ae_bilinearPolyErgodicAverage_zero_of_condExp_hostKraFactor_one`,
  `MeasureTheory.tendsto_ae_bilinearPolyErgodicAverage_of_isWeaklyMixing`,
  `MeasureTheory.hasAsymptoticDensity_ae_bilinearPoly_of_isWeaklyMixing`,
  `MeasureTheory.tendsto_cesaro_inter_bilinearPoly_of_isWeaklyMixing`,
  `MeasureTheory.infinite_pos_measure_inter_bilinearPoly_of_isWeaklyMixing`.
-/
@[expose] public section
universe u
open Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace ProbabilityTheory
namespace MeasureTheory
/-! ### 1. Canonical Bilinear Polynomial Ergodic Averages and Basic API (in Lean with standard
axioms) -/
section BilinearAverages
variable {X : Type*} [MeasurableSpace X]
/-- Bilinear polynomial ergodic average
$B_N^P(f_1, f_2)(x) = \frac{1}{N} \sum_{n=1}^N f_1(T^n x) f_2(T^{P(n)} x)$. -/
noncomputable def bilinearPolyErgodicAverage (T : X ≃ᵐ X) (P : Polynomial ℤ) (N : ℕ)
    (f₁ f₂ : X → ℂ) (x : X) : ℂ :=
  ((N : ℂ))⁻¹ *
    ∑ n ∈ Finset.Icc 1 N, f₁ (T^[n] x) * f₂ ((T.toEquiv ^ P.eval (n : ℤ)) x)
theorem bilinearPolyErgodicAverage_def (T : X ≃ᵐ X) (P : Polynomial ℤ) (N : ℕ)
    (f₁ f₂ : X → ℂ) :
    bilinearPolyErgodicAverage T P N f₁ f₂ = fun x ↦ ((N : ℂ))⁻¹ *
      ∑ n ∈ Finset.Icc 1 N, f₁ (T^[n] x) * f₂ ((T.toEquiv ^ P.eval (n : ℤ)) x) := rfl
@[simp, grind =]
theorem bilinearPolyErgodicAverage_apply (T : X ≃ᵐ X) (P : Polynomial ℤ) (N : ℕ)
    (f₁ f₂ : X → ℂ) (x : X) :
    bilinearPolyErgodicAverage T P N f₁ f₂ x = ((N : ℂ))⁻¹ *
      ∑ n ∈ Finset.Icc 1 N, f₁ (T^[n] x) * f₂ ((T.toEquiv ^ P.eval (n : ℤ)) x) := rfl
private lemma bilinearPolyErgodicAverage_one_eq (T : X ≃ᵐ X) (P : Polynomial ℤ)
    (f₁ f₂ : X → ℂ) :
    bilinearPolyErgodicAverage T P 1 f₁ f₂ =
      (f₁ ∘ T) * (f₂ ∘ ⇑(T.toEquiv ^ P.eval 1)) :=
  funext fun x ↦ by simp [bilinearPolyErgodicAverage_apply]
/-- Measurability of `bilinearPolyErgodicAverage T P N f₁ f₂` for measurable `f₁, f₂`. -/
theorem measurable_bilinearPolyErgodicAverage (T : X ≃ᵐ X) (P : Polynomial ℤ) (N : ℕ)
    {f₁ f₂ : X → ℂ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable (bilinearPolyErgodicAverage T P N f₁ f₂) :=
  measurable_const.mul <| Finset.measurable_sum _ fun n _ ↦
    (hf₁.comp (T.measurable.iterate n)).mul
      (hf₂.comp (measurable_zpow_measurableEquiv T (P.eval (n : ℤ))))
/-- At `N = 1`, `bilinearPolyErgodicAverage T P 1 f₁ f₂` satisfies the Hölder `eLpNorm` bound
at exponent `(p₁⁻¹ + p₂⁻¹)⁻¹`. -/
theorem eLpNorm_bilinearPolyErgodicAverage_one_le {μ : Measure X} (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) (P : Polynomial ℤ) {p₁ p₂ : ℝ≥0∞}
    {f₁ f₂ : X → ℂ} (hf₁ : AEStronglyMeasurable f₁ μ)
    (hf₂ : AEStronglyMeasurable f₂ μ) :
    eLpNorm (bilinearPolyErgodicAverage T P 1 f₁ f₂) (p₁⁻¹ + p₂⁻¹)⁻¹ μ ≤
      eLpNorm f₁ p₁ μ * eLpNorm f₂ p₂ μ := by
  have : ENNReal.HolderTriple p₁ p₂ (p₁⁻¹ + p₂⁻¹)⁻¹ := ⟨by simp⟩
  have hmp2 := measurePreserving_zpow_of_measurableEquiv hT (P.eval 1)
  rw [bilinearPolyErgodicAverage_one_eq]
  exact (eLpNorm_smul_le_mul_eLpNorm (hf₁.comp_measurePreserving hT)
    (hf₂.comp_measurePreserving hmp2)).trans_eq
    (by rw [eLpNorm_comp_measurePreserving hf₁ hT, eLpNorm_comp_measurePreserving hf₂ hmp2])
/-- At `N = 1`, `bilinearPolyErgodicAverage T P 1 f₁ f₂` belongs to
`MemLp · (p₁⁻¹ + p₂⁻¹)⁻¹ μ` by Hölder's inequality. -/
theorem memLp_bilinearPolyErgodicAverage_one {μ : Measure X} (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) (P : Polynomial ℤ) {p₁ p₂ : ℝ≥0∞}
    {f₁ f₂ : X → ℂ} (hf₁ : MemLp f₁ p₁ μ) (hf₂ : MemLp f₂ p₂ μ) :
    MemLp (bilinearPolyErgodicAverage T P 1 f₁ f₂) (p₁⁻¹ + p₂⁻¹)⁻¹ μ := by
  have : ENNReal.HolderTriple p₁ p₂ (p₁⁻¹ + p₂⁻¹)⁻¹ := ⟨by simp⟩
  rw [bilinearPolyErgodicAverage_one_eq]
  exact (hf₁.comp_measurePreserving hT).mul
    (hf₂.comp_measurePreserving (measurePreserving_zpow_of_measurableEquiv hT (P.eval 1)))
end BilinearAverages
/-! ### 2. Canonical Missing-Pillar Megatheorem -/
section Megatheorem
end Megatheorem
/-! ### 3. Base-Case (under standard Lean axioms) Witnesses (Identity and Ergodic `ZMod 2`
Involution) -/
section BaseCases
private lemma bilinearPolyErgodicAverage_refl_eq {X : Type*} [MeasurableSpace X]
    (P : Polynomial ℤ) {N : ℕ} (hN : 1 ≤ N) (f₁ f₂ : X → ℂ) (x : X) :
    bilinearPolyErgodicAverage (MeasurableEquiv.refl X) P N f₁ f₂ x = f₁ x * f₂ x := by
  have hz (m : ℤ) : ((MeasurableEquiv.refl X).toEquiv ^ m) x = x := by
    change ((1 : Equiv.Perm X) ^ m) x = x; simp
  have hit (n : ℕ) : (MeasurableEquiv.refl X)^[n] x = x := by
    induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
  simp only [bilinearPolyErgodicAverage_apply, hit, hz, Finset.sum_const, nsmul_eq_mul,
    Nat.card_Icc, Nat.add_sub_cancel]; rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]
/-- Base-case (under standard Lean axioms) witness for
  `krause_mirek_tao_bilinear_polynomial_ergodic`
on
`MeasurableEquiv.refl X`: the bilinear $r$-variation vanishes identically and the averages converge
everywhere to `f₁ x * f₂ x`. -/
theorem krause_mirek_tao_bilinear_refl {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p : ℝ≥0∞} {r : ℝ} (hr : 0 < r) (P : Polynomial ℤ) (f₁ f₂ : X → ℂ) :
    eLpNorm (rVariationFunctional {N : ℕ | 1 ≤ N} r
        (fun N ↦ bilinearPolyErgodicAverage (MeasurableEquiv.refl X) P N f₁ f₂)) p μ = 0 ∧
      ∀ x, Tendsto (fun N ↦ bilinearPolyErgodicAverage (MeasurableEquiv.refl X) P N f₁ f₂ x)
        atTop (𝓝 (f₁ x * f₂ x)) := by
  have hv : rVariationFunctional {N : ℕ | 1 ≤ N} r
      (fun N ↦ bilinearPolyErgodicAverage (MeasurableEquiv.refl X) P N f₁ f₂) = 0 := by
    rw [rVariationFunctional_eq_of_eqOn (B := fun _ x ↦ f₁ x * f₂ x)
      (fun N hN x ↦ bilinearPolyErgodicAverage_refl_eq P hN f₁ f₂ x)]
    ext x; exact rVariationSeminorm_const_of_pos _ hr (f₁ x * f₂ x)
  exact ⟨by rw [hv, eLpNorm_zero], fun x ↦ tendsto_const_nhds.congr' <| eventually_atTop.mpr
    ⟨1, fun N hN ↦ (bilinearPolyErgodicAverage_refl_eq P hN f₁ f₂ x).symm⟩⟩
private lemma zmodTwoShift_iterate_apply (n : ℕ) (x : ZMod 2) :
    zmodTwoShift^[n] x = x + (n : ZMod 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]; change (x + (n : ZMod 2)) + 1 = _; push_cast; ring
private lemma isKoopmanEigenfunction_zmodTwoSign :
    IsKoopmanEigenfunction zmodTwoShift (ZMod.uniformMeasure 2) (-1 : ℂ) zmodTwoSign := by
  rw [isKoopmanEigenfunction_iff]
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, fun h0 ↦ ?_,
    Eventually.of_forall fun x ↦ ?_⟩
  · have hle : ZMod.uniformMeasure 2 {(0 : ZMod 2)} ≤ 0 :=
      (measure_mono (Set.singleton_subset_iff.mpr (by simp :
        (0 : ZMod 2) ∈ {x : ZMod 2 | zmodTwoSign x ≠ 0}))).trans (ae_iff.mp h0).le
    rw [ZMod.uniformMeasure_singleton] at hle
    exact ENNReal.inv_ne_zero.mpr (by norm_num) (nonpos_iff_eq_zero.mp hle)
  · dsimp only [Function.comp_apply, MeasurableEquiv.coe_addRight]
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl <;>
      simp [show (1 + 1 : ZMod 2) = 0 by decide]
private lemma eq_zero_of_orthogonal_koopman_zmodTwo {f : ZMod 2 → ℂ}
    (horth : ∀ (c : ℂ) (φ : ZMod 2 → ℂ),
      IsKoopmanEigenfunction zmodTwoShift (ZMod.uniformMeasure 2) c φ →
        ∫ x, f x * starRingEnd ℂ (φ x) ∂ZMod.uniformMeasure 2 = 0) : f = 0 := by
  have h1 := horth 1 (fun _ ↦ 1)
    (isKoopmanEigenfunction_const_one zmodTwoShift (IsProbabilityMeasure.ne_zero _))
  have h2 := horth (-1) zmodTwoSign isKoopmanEigenfunction_zmodTwoSign
  rw [ZMod.integral_uniformMeasure, Finset.expect_univ,
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, ZMod.card,
    Finset.sum_pair (by decide)] at h1 h2
  simp only [map_one, mul_one, zmodTwoSign_apply, ↓reduceIte, one_ne_zero, map_neg, mul_neg,
    ← NNRat.cast_smul_eq_nnqsmul ℝ, Complex.real_smul, NNRat.cast_inv] at h1 h2
  have hadd : f 0 + f 1 = 0 := (mul_eq_zero.mp h1).resolve_left (by norm_num)
  have hsub : f 0 + -f 1 = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
  ext x
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl
  · change f 0 = 0; linear_combination (hadd + hsub) / 2
  · change f 1 = 0; linear_combination (hadd - hsub) / 2
/-- Base-case (under standard Lean axioms) witness proving both clauses of
`krause_mirek_tao_bilinear_polynomial_ergodic` unconditionally on the ergodic two-point involution
`(ZMod 2, ZMod.uniformMeasure 2, MeasurableEquiv.addRight 1)`. -/
theorem krause_mirek_tao_bilinear_zmodTwo (P : Polynomial ℤ)
    {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 < p₁) (hp₁t : p₁ ≠ ⊤)
    (hp₂ : 1 < p₂) (hp₂t : p₂ ≠ ⊤) :
    (∀ r : ℝ, 2 < r → ∃ C : ℝ≥0,
      ∀ (f₁ f₂ : ZMod 2 → ℂ),
        MemLp f₁ p₁ (ZMod.uniformMeasure 2) → MemLp f₂ p₂ (ZMod.uniformMeasure 2) →
        eLpNorm (rVariationFunctional {N : ℕ | 1 ≤ N} r
          (fun N ↦ bilinearPolyErgodicAverage
            (MeasurableEquiv.addRight (1 : ZMod 2)) P N f₁ f₂))
          (p₁⁻¹ + p₂⁻¹)⁻¹ (ZMod.uniformMeasure 2) ≤
          (C : ℝ≥0∞) * eLpNorm f₁ p₁ (ZMod.uniformMeasure 2) *
            eLpNorm f₂ p₂ (ZMod.uniformMeasure 2)) ∧
    (Ergodic (MeasurableEquiv.addRight (1 : ZMod 2)) (ZMod.uniformMeasure 2) →
      ∀ (f₁ f₂ : ZMod 2 → ℂ),
        MemLp f₁ p₁ (ZMod.uniformMeasure 2) → MemLp f₂ p₂ (ZMod.uniformMeasure 2) →
      ((∀ (c : ℂ) (φ : ZMod 2 → ℂ),
          IsKoopmanEigenfunction (MeasurableEquiv.addRight (1 : ZMod 2))
            (ZMod.uniformMeasure 2) c φ →
            ∫ x, f₁ x * starRingEnd ℂ (φ x) ∂ZMod.uniformMeasure 2 = 0) ∨
       (∀ (c : ℂ) (φ : ZMod 2 → ℂ),
          IsKoopmanEigenfunction (MeasurableEquiv.addRight (1 : ZMod 2))
            (ZMod.uniformMeasure 2) c φ →
            ∫ x, f₂ x * starRingEnd ℂ (φ x) ∂ZMod.uniformMeasure 2 = 0)) →
      ∀ᵐ x ∂ZMod.uniformMeasure 2,
        Tendsto (fun N : ℕ ↦ bilinearPolyErgodicAverage
            (MeasurableEquiv.addRight (1 : ZMod 2)) P N f₁ f₂ x)
          atTop (𝓝 0)) := by
  have hp₁0 : p₁ ≠ 0 := (zero_lt_one.trans hp₁).ne'
  have hp₂0 : p₂ ≠ 0 := (zero_lt_one.trans hp₂).ne'
  have hq0 : (p₁⁻¹ + p₂⁻¹)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr
    ⟨ENNReal.inv_ne_top.mpr hp₁0, ENNReal.inv_ne_top.mpr hp₂0⟩)
  refine ⟨fun r hr ↦ ?_, fun _ f₁ f₂ _ _ horth ↦ ?_⟩
  · let K₁ : ℝ≥0 := (2 : ℝ≥0) ^ (1 / p₁.toReal)
    let K₂ : ℝ≥0 := (2 : ℝ≥0) ^ (1 / p₂.toReal)
    refine ⟨4 * K₁ * K₂, fun f₁ f₂ _ _ ↦ ?_⟩
    let M₁ : ℝ := max ‖f₁ 0‖ ‖f₁ 1‖; let M₂ : ℝ := max ‖f₂ 0‖ ‖f₂ 1‖
    have hM₁ : 0 ≤ M₁ := le_max_of_le_left (norm_nonneg _)
    have hM₂ : 0 ≤ M₂ := le_max_of_le_left (norm_nonneg _)
    have hbound {N : ℕ} (hN : 1 ≤ N) (x : ZMod 2) :
        ‖bilinearPolyErgodicAverage zmodTwoShift P N f₁ f₂ x -
          (f₁ (zmodTwoShift^[1] x) * f₂ ((zmodTwoShift.toEquiv ^ P.eval 1) x) +
            f₁ (zmodTwoShift^[2] x) * f₂ ((zmodTwoShift.toEquiv ^ P.eval 2) x)) / 2‖ ≤
          (M₁ * M₂) / N := by
      let u : ℕ → ℂ := fun n ↦
        f₁ (zmodTwoShift^[n] x) * f₂ ((zmodTwoShift.toEquiv ^ P.eval (n : ℤ)) x)
      refine (cesaro_two_periodic_norm_sub_le (u := u) (fun n _ ↦ by
        dsimp only [u]; rw [zmodTwoShift_iterate_apply, zmodTwoShift_iterate_apply,
          zmodTwoShift_zpow_eval_add_two]
        congr 2; push_cast; rw [show (2 : ZMod 2) = 0 by decide, add_zero]) hN).trans
        (div_le_div_of_nonneg_right (max_le ?_ ?_) (Nat.cast_nonneg N)) <;>
        · have hle (f : ZMod 2 → ℂ) (z : ZMod 2) : ‖f z‖ ≤ max ‖f 0‖ ‖f 1‖ := by
            rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) z with rfl | rfl
            · exact le_max_left _ _
            · exact le_max_right _ _
          exact (norm_mul _ _).le.trans (mul_le_mul (hle f₁ _) (hle f₂ _) (norm_nonneg _) hM₁)
    calc _ ≤ ENNReal.ofReal (4 * (M₁ * M₂)) :=
          (eLpNorm_mono_eNorm (g := fun _ : ZMod 2 ↦ ENNReal.ofReal (4 * (M₁ * M₂)))
            (measurable_of_countable _).aestronglyMeasurable fun x ↦ by
              simpa using rVariationSeminorm_le_of_norm_sub_le_div hr.le (mul_nonneg hM₁ hM₂)
                (fun N hN ↦ hbound hN x)).trans_eq <| by
            simp [eLpNorm_const _ hq0 (IsProbabilityMeasure.ne_zero _)]
      _ = 4 * ENNReal.ofReal M₁ * ENNReal.ofReal M₂ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hM₁,
            ENNReal.ofReal_ofNat, mul_assoc]
      _ ≤ 4 * ((K₁ : ℝ≥0∞) * eLpNorm f₁ p₁ (ZMod.uniformMeasure 2)) *
            ((K₂ : ℝ≥0∞) * eLpNorm f₂ p₂ (ZMod.uniformMeasure 2)) :=
          mul_le_mul' (mul_le_mul_right (ofReal_max_norm_le_eLpNorm_zmodTwo hp₁0 hp₁t f₁) 4)
            (ofReal_max_norm_le_eLpNorm_zmodTwo hp₂0 hp₂t f₂)
      _ = ((4 * K₁ * K₂ : ℝ≥0) : ℝ≥0∞) * eLpNorm f₁ p₁ (ZMod.uniformMeasure 2) *
            eLpNorm f₂ p₂ (ZMod.uniformMeasure 2) := by push_cast; ring
  · refine Eventually.of_forall fun x ↦ tendsto_const_nhds.congr fun N ↦ ?_
    rcases horth with h | h <;>
      simp [eq_zero_of_orthogonal_koopman_zmodTwo h, bilinearPolyErgodicAverage_apply]
end BaseCases
/-! ### 4. Hypothesis (under standard Lean axioms)-Sharpness Counterexamples -/
section SharpnessCounterexamples
/-- Sharpness of `2 < r` in `krause_mirek_tao_bilinear_polynomial_ergodic`: for every `0 < r ≤ 1`
and `p₁, p₂ ≠ 0`, with `P = X ^ 2 + X` (`deg P = 2`, `P(0) = 0`), the $r$-variation of
`bilinearPolyErgodicAverage (MeasurableEquiv.addRight 1) P N` on the alternating sign character
and `1` has infinite $L^{(p_1^{-1} + p_2^{-1})^{-1}}$ norm on `(ZMod 2, ZMod.uniformMeasure 2)`.
-/
theorem not_krause_mirek_tao_variation_of_le_one {p₁ p₂ : ℝ≥0∞}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (2 : WithBot ℕ) ≤ (Polynomial.X ^ 2 + Polynomial.X : Polynomial ℤ).degree ∧
      (Polynomial.X ^ 2 + Polynomial.X : Polynomial ℤ).eval 0 = 0 ∧
      eLpNorm (rVariationFunctional {N : ℕ | 1 ≤ N} r
        (fun N ↦ bilinearPolyErgodicAverage (MeasurableEquiv.addRight (1 : ZMod 2))
          (Polynomial.X ^ 2 + Polynomial.X) N
          (fun x : ZMod 2 ↦ if x = 0 then (1 : ℂ) else -1) (fun _ ↦ 1)))
        (p₁⁻¹ + p₂⁻¹)⁻¹ (ZMod.uniformMeasure 2) = ⊤ := by
  have hq0 : (p₁⁻¹ + p₂⁻¹)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr
    ⟨ENNReal.inv_ne_top.mpr hp₁, ENNReal.inv_ne_top.mpr hp₂⟩)
  refine ⟨(Polynomial.degree_add_eq_left_of_degree_lt (by simp)).ge.trans' (by simp),
    by simp, ?_⟩
  have htop : rVariationFunctional {N : ℕ | 1 ≤ N} r
      (fun N ↦ bilinearPolyErgodicAverage zmodTwoShift (Polynomial.X ^ 2 + Polynomial.X) N
        zmodTwoSign (fun _ ↦ 1)) = fun _ ↦ ⊤ := funext fun x ↦ by
    rw [rVariationFunctional_apply, show (fun N : ℕ ↦ bilinearPolyErgodicAverage zmodTwoShift
        (Polynomial.X ^ 2 + Polynomial.X) N zmodTwoSign (fun _ ↦ 1) x) =
        fun N : ℕ ↦ ((N : ℂ))⁻¹ *
          ∑ n ∈ Finset.Icc 1 N, zmodTwoSign (x + (n : ZMod 2)) from
      funext fun N ↦ by simp [bilinearPolyErgodicAverage_apply]]
    exact rVariation_zmodTwoSign_cesaro_eq_top hr0 hr1 x
  change eLpNorm (rVariationFunctional {N : ℕ | 1 ≤ N} r
      (fun N ↦ bilinearPolyErgodicAverage zmodTwoShift (Polynomial.X ^ 2 + Polynomial.X) N
        zmodTwoSign (fun _ ↦ 1))) (p₁⁻¹ + p₂⁻¹)⁻¹ (ZMod.uniformMeasure 2) = ⊤
  rw [htop]; simp [eLpNorm_const (⊤ : ℝ≥0∞) hq0 (IsProbabilityMeasure.ne_zero _)]
private lemma addRight_one_iterate_zmod {N : ℕ} (n : ℕ) (x : ZMod N) :
    (MeasurableEquiv.addRight (1 : ZMod N))^[n] x = x + (n : ZMod N) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change (x + (n : ZMod N)) + 1 = x + ((n + 1 : ℕ) : ZMod N)
    push_cast; ring
private lemma addRight_one_zpow_zmod {N : ℕ} (k : ℤ) (x : ZMod N) :
    (((MeasurableEquiv.addRight (1 : ZMod N)).toEquiv ^ k) : Equiv.Perm (ZMod N)) x =
      x + (k : ZMod N) := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
    change (x + 1) + ((n : ℤ) : ZMod N) = x + (((n : ℤ) + 1 : ℤ) : ZMod N)
    push_cast; ring
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    have hinv : ((MeasurableEquiv.addRight (1 : ZMod N)).toEquiv⁻¹ : Equiv.Perm (ZMod N)) x =
        x - 1 := by
      change (Equiv.addRight (1 : ZMod N)).symm x = x - 1; simp [sub_eq_add_neg]
    rw [hinv]; push_cast; ring
private lemma mul_lt_pow_four_of_le {R m : ℕ} (hR : 2 ≤ R) (hm : m ≤ R ^ 3 - 1) :
    m * R < R ^ 4 := by
  have hR3 : 1 ≤ R ^ 3 := Nat.one_le_pow 3 R (by omega)
  have h1 : m * R ≤ (R ^ 3 - 1) * R := Nat.mul_le_mul_right R hm
  have h2 : (R ^ 3 - 1) * R + R = R ^ 4 := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left R hR3)]; ring
  omega
private lemma four_thirds_holderExp_eq :
    (((4 : ℝ≥0∞) / 3)⁻¹ + ((4 : ℝ≥0∞) / 3)⁻¹)⁻¹ = (2 : ℝ≥0∞) / 3 := by
  have hinv : ((4 : ℝ≥0∞) / 3)⁻¹ = (3 : ℝ≥0∞) / 4 := by
    rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  rw [hinv, ← ENNReal.add_div, show (3 : ℝ≥0∞) + 3 = 6 by norm_num,
    ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    show (4 : ℝ≥0∞) = 2 * 2 by norm_num, show (6 : ℝ≥0∞) = 2 * 3 by norm_num,
    ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
private lemma eLpNorm_delta_four_thirds {N : ℕ} [NeZero N] :
    eLpNorm (fun x : ZMod N ↦ if x = 0 then (1 : ℂ) else 0) ((4 : ℝ≥0∞) / 3)
        (ZMod.uniformMeasure N) =
      ((N : ℝ≥0∞)⁻¹) ^ ((3 : ℝ) / 4) := by
  have hp0 : ((4 : ℝ≥0∞) / 3) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨by norm_num, by norm_num⟩
  have hpt : ((4 : ℝ≥0∞) / 3) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have htr : ((4 : ℝ≥0∞) / 3).toReal = (4 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (measurable_of_countable _).aestronglyMeasurable,
    htr, show (1 : ℝ) / ((4 : ℝ) / 3) = (3 : ℝ) / 4 by norm_num]
  congr 1
  rw [lintegral_fintype, Finset.sum_eq_single (0 : ZMod N)]
  · simp [ZMod.uniformMeasure_singleton]
  · intro b _ hb; simp [hb, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  · intro h; exact absurd (Finset.mem_univ 0) h
private lemma bilinear_quartic_at_point {R m : ℕ} (hR : 2 ≤ R) (hm1 : 1 ≤ m)
    (hm2 : m ≤ R ^ 3 - 1) :
    let N := R ^ 4
    let T := MeasurableEquiv.addRight (1 : ZMod N)
    let P : Polynomial ℤ := Polynomial.X ^ 4 + Polynomial.X
    let f : ZMod N → ℂ := fun x ↦ if x = 0 then 1 else 0
    let x : ZMod N := -((m * R : ℕ) : ZMod N)
    bilinearPolyErgodicAverage T P (m * R - 1) f f x = 0 ∧
      bilinearPolyErgodicAverage T P (m * R) f f x = ((m * R : ℂ))⁻¹ := by
  intro N T P f x
  have hmR_lt : m * R < N := mul_lt_pow_four_of_le hR hm2
  have hmR_ge : 2 ≤ m * R := by nlinarith
  have hNe : NeZero N := ⟨by positivity⟩
  have hzero : ∀ n ∈ Finset.Icc 1 (m * R - 1),
      f (T^[n] x) * f ((T.toEquiv ^ P.eval (n : ℤ)) x) = 0 := by
    intro n hn
    have hn_lt : n < m * R := by have := (Finset.mem_Icc.mp hn).2; omega
    have hne : T^[n] x ≠ 0 := by
      rw [addRight_one_iterate_zmod]
      intro h0
      have heq : (n : ZMod N) = ((m * R : ℕ) : ZMod N) := by
        dsimp only [x] at h0
        exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact h0)
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (hn_lt.trans hmR_lt), ZMod.val_natCast_of_lt hmR_lt] at hval
      omega
    simp [f, hne]
  constructor
  · rw [bilinearPolyErgodicAverage_apply, Finset.sum_eq_zero hzero, mul_zero]
  · rw [bilinearPolyErgodicAverage_apply]
    have hIcc : Finset.Icc 1 (m * R) = insert (m * R) (Finset.Icc 1 (m * R - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m * R ∉ Finset.Icc 1 (m * R - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_eq_zero hzero, add_zero]
    have h1 : T^[m * R] x = 0 := by rw [addRight_one_iterate_zmod]; simp [x]
    have h2 : ((T.toEquiv ^ P.eval ((m * R : ℕ) : ℤ)) : Equiv.Perm (ZMod N)) x = 0 := by
      rw [addRight_one_zpow_zmod]
      have hPeval : ((P.eval ((m * R : ℕ) : ℤ) : ℤ) : ZMod N) = ((m * R : ℕ) : ZMod N) := by
        simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Int.cast_add, Int.cast_pow, Int.cast_natCast]
        have hN0 : ((R : ZMod N) ^ 4) = 0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self N
        have hpow : (((m * R : ℕ) : ZMod N) ^ 4) = 0 := by
          push_cast; rw [mul_pow, hN0, mul_zero]
        rw [hpow, zero_add]
      rw [hPeval]; simp [x]
    rw [h1, h2]; simp [f]
private lemma lt_eLpNorm_two_thirds_of_quartic_lower {R : ℕ} [NeZero (R ^ 4)] (hR : 2 ≤ R)
    {C : ℝ≥0} (hR_gt : 8 * (C : ℝ) ^ 2 < (R : ℝ)) {g : ZMod (R ^ 4) → ℝ≥0∞}
    (hg : ∀ m ∈ Finset.Icc 1 (R ^ 3 - 1),
      ((R ^ 4 : ℕ) : ℝ≥0∞)⁻¹ ≤ g (-((m * R : ℕ) : ZMod (R ^ 4)))) :
    (C : ℝ≥0∞) * eLpNorm (fun x : ZMod (R ^ 4) ↦ if x = 0 then (1 : ℂ) else 0)
        ((4 : ℝ≥0∞) / 3) (ZMod.uniformMeasure (R ^ 4)) *
      eLpNorm (fun x : ZMod (R ^ 4) ↦ if x = 0 then (1 : ℂ) else 0)
        ((4 : ℝ≥0∞) / 3) (ZMod.uniformMeasure (R ^ 4)) <
      eLpNorm g (((4 : ℝ≥0∞) / 3)⁻¹ + ((4 : ℝ≥0∞) / 3)⁻¹)⁻¹ (ZMod.uniformMeasure (R ^ 4)) := by
  refine lt_of_not_ge fun hineq ↦ ?_
  let N : ℕ := R ^ 4
  have hN_pos : 0 < N := by positivity
  rw [four_thirds_holderExp_eq, eLpNorm_delta_four_thirds] at hineq
  have hq0 : ((2 : ℝ≥0∞) / 3) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨by norm_num, by norm_num⟩
  have hqt : ((2 : ℝ≥0∞) / 3) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have htr : ((2 : ℝ≥0∞) / 3).toReal = (2 : ℝ) / 3 := by rw [ENNReal.toReal_div]; norm_num
  have hineq_pow := ENNReal.rpow_le_rpow hineq (by norm_num : (0 : ℝ) ≤ 2 / 3)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt
      (measurable_of_countable _).aestronglyMeasurable,
    htr, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) / 3 ≠ 0),
    ENNReal.rpow_one] at hineq_pow
  have hrhs :
      ((C : ℝ≥0∞) * ((N : ℝ≥0∞)⁻¹) ^ ((3 : ℝ) / 4) * ((N : ℝ≥0∞)⁻¹) ^ ((3 : ℝ) / 4)) ^
          ((2 : ℝ) / 3) =
        (C : ℝ≥0∞) ^ ((2 : ℝ) / 3) * (N : ℝ≥0∞)⁻¹ := by
    rw [mul_assoc, ← ENNReal.rpow_add _ _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top N))
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hN_pos.ne')),
      show (3 : ℝ) / 4 + 3 / 4 = 3 / 2 by norm_num,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2 / 3),
      ← ENNReal.rpow_mul, show (3 : ℝ) / 2 * (2 / 3) = 1 by norm_num, ENNReal.rpow_one]
  rw [hrhs] at hineq_pow
  let emb : ℕ → ZMod N := fun m ↦ -((m * R : ℕ) : ZMod N)
  have hemb_inj : Set.InjOn emb (Finset.Icc 1 (R ^ 3 - 1) : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hlt₁ := mul_lt_pow_four_of_le hR (Finset.mem_Icc.mp hm₁).2
    have hlt₂ := mul_lt_pow_four_of_le hR (Finset.mem_Icc.mp hm₂).2
    have hval := congrArg ZMod.val (neg_inj.mp heq)
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < R) hval
  have hlhs :
      ((R ^ 3 - 1 : ℕ) : ℝ≥0∞) * ((N : ℝ≥0∞)⁻¹) ^ ((2 : ℝ) / 3) * (N : ℝ≥0∞)⁻¹ ≤
        ∫⁻ x, ‖g x‖ₑ ^ ((2 : ℝ) / 3) ∂ZMod.uniformMeasure N := by
    rw [lintegral_fintype]
    calc _ = ∑ _m ∈ Finset.Icc 1 (R ^ 3 - 1),
              ((N : ℝ≥0∞)⁻¹) ^ ((2 : ℝ) / 3) * (N : ℝ≥0∞)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_assoc]
      _ ≤ ∑ m ∈ Finset.Icc 1 (R ^ 3 - 1),
            ‖g (emb m)‖ₑ ^ ((2 : ℝ) / 3) * ZMod.uniformMeasure N {emb m} := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rw [ZMod.uniformMeasure_singleton]
            have hpt : ((N : ℝ≥0∞)⁻¹) ≤ ‖g (emb m)‖ₑ := by
              simpa only [emb, eNorm_eq_self] using hg m hm
            gcongr
      _ = ∑ x ∈ (Finset.Icc 1 (R ^ 3 - 1)).image emb,
            ‖g x‖ₑ ^ ((2 : ℝ) / 3) * ZMod.uniformMeasure N {x} := by
            rw [Finset.sum_image (fun a ha b hb h ↦ hemb_inj ha hb h)]
      _ ≤ ∑ x : ZMod N, ‖g x‖ₑ ^ ((2 : ℝ) / 3) * ZMod.uniformMeasure N {x} :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le
  have hcancel :
      ((R ^ 3 - 1 : ℕ) : ℝ≥0∞) * ((N : ℝ≥0∞)⁻¹) ^ ((2 : ℝ) / 3) ≤
        (C : ℝ≥0∞) ^ ((2 : ℝ) / 3) := by
    have hmulN := mul_le_mul_left (hlhs.trans hineq_pow) (N : ℝ≥0∞)
    have hinvN : (N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞) = 1 :=
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN_pos.ne') (ENNReal.natCast_ne_top N)
    calc _ = ((R ^ 3 - 1 : ℕ) : ℝ≥0∞) * ((N : ℝ≥0∞)⁻¹) ^ ((2 : ℝ) / 3) *
              (N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞) := by rw [mul_assoc, hinvN, mul_one]
      _ ≤ (C : ℝ≥0∞) ^ ((2 : ℝ) / 3) * (N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞) := hmulN
      _ = (C : ℝ≥0∞) ^ ((2 : ℝ) / 3) := by rw [mul_assoc, hinvN, mul_one]
  have hcube := ENNReal.rpow_le_rpow hcancel (by norm_num : (0 : ℝ) ≤ 3)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (2 : ℝ) / 3 * 3 = 2 by norm_num] at hcube
  have hcube_real :
      ((R ^ 3 - 1 : ℕ) : ℝ) ^ (3 : ℝ) * ((N : ℝ)⁻¹) ^ (2 : ℝ) ≤ (C : ℝ) ^ (2 : ℝ) := by
    have hL_ne : (((R ^ 3 - 1 : ℕ) : ℝ≥0∞) ^ (3 : ℝ) * ((N : ℝ≥0∞)⁻¹) ^ (2 : ℝ)) ≠ ⊤ :=
      ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.natCast_ne_top _))
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
          (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hN_pos.ne')))
    have htr' := (ENNReal.toReal_le_toReal hL_ne
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top)).mpr hcube
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.coe_toReal] at htr'
    exact htr'
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR3_cast : ((R ^ 3 - 1 : ℕ) : ℝ) = (R : ℝ) ^ 3 - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow 3 R (by omega))]; simp
  rw [hR3_cast, show (N : ℝ) = (R : ℝ) ^ 4 by simp [N],
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast] at hcube_real
  have hpos8 : (0 : ℝ) < (R : ℝ) ^ 8 := by positivity
  have hmul : ((R : ℝ) ^ 3 - 1) ^ 3 ≤ (C : ℝ) ^ 2 * (R : ℝ) ^ 8 := by
    have h1 := mul_le_mul_of_nonneg_right hcube_real hpos8.le
    have hcancel8 : (((R : ℝ) ^ 4)⁻¹) ^ 2 * (R : ℝ) ^ 8 = 1 := by
      rw [inv_pow, ← pow_mul, show 4 * 2 = 8 by norm_num, inv_mul_cancel₀ hpos8.ne']
    linarith [show ((R : ℝ) ^ 3 - 1) ^ 3 * ((((R : ℝ) ^ 4)⁻¹) ^ 2 * (R : ℝ) ^ 8) =
        ((R : ℝ) ^ 3 - 1) ^ 3 by rw [hcancel8, mul_one],
      show ((R : ℝ) ^ 3 - 1) ^ 3 * (((R : ℝ) ^ 4)⁻¹) ^ 2 * (R : ℝ) ^ 8 =
        ((R : ℝ) ^ 3 - 1) ^ 3 * ((((R : ℝ) ^ 4)⁻¹) ^ 2 * (R : ℝ) ^ 8) by ring]
  have hhalf : (R : ℝ) ^ 3 / 2 ≤ (R : ℝ) ^ 3 - 1 := by
    have hR3_real : (8 : ℝ) ≤ (R : ℝ) ^ 3 := by
      exact_mod_cast (show 8 = 2 ^ 3 by norm_num).trans_le (Nat.pow_le_pow_left hR 3)
    linarith
  have hlow : (R : ℝ) ^ 9 / 8 ≤ ((R : ℝ) ^ 3 - 1) ^ 3 := by
    have h1 : ((R : ℝ) ^ 3 / 2) ^ 3 ≤ ((R : ℝ) ^ 3 - 1) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hhalf 3
    linarith [show ((R : ℝ) ^ 3 / 2) ^ 3 = (R : ℝ) ^ 9 / 8 by ring]
  have hfinal : (R : ℝ) ^ 9 ≤ 8 * (C : ℝ) ^ 2 * (R : ℝ) ^ 8 := by linarith
  have hR_le : (R : ℝ) ≤ 8 * (C : ℝ) ^ 2 := by
    nlinarith [show (R : ℝ) ^ 9 = (R : ℝ) * (R : ℝ) ^ 8 by ring]
  linarith
/-- Sharpness of the Banach-range hypothesis `1 < (p₁⁻¹ + p₂⁻¹)⁻¹` in
`krause_mirek_tao_bilinear_polynomial_ergodic` and
`eLpNorm_maximalSupFunctional_bilinearPolyErgodicAverage_le`: for `P = X ^ 4 + X`
(`deg P = 4 ≥ 2`, `P(0) = 0`) and `p₁ = p₂ = 4 / 3` (giving Hölder exponent
`(p₁⁻¹ + p₂⁻¹)⁻¹ = 2 / 3 < 1`), no constant `C : ℝ≥0` uniformly bounds either the
`r`-variation (`r > 0`) or the maximal supremum of `bilinearPolyErgodicAverage` across finite
cyclic shifts `(ZMod N, ZMod.uniformMeasure N, MeasurableEquiv.addRight 1)`. -/
theorem not_krause_mirek_tao_variation_of_holderExp_lt_one :
    (2 : WithBot ℕ) ≤ (Polynomial.X ^ 4 + Polynomial.X : Polynomial ℤ).degree ∧
      (Polynomial.X ^ 4 + Polynomial.X : Polynomial ℤ).eval 0 = 0 ∧
      (1 : ℝ≥0∞) < (4 : ℝ≥0∞) / 3 ∧ ((4 : ℝ≥0∞) / 3) ≠ ⊤ ∧
      (((4 : ℝ≥0∞) / 3)⁻¹ + ((4 : ℝ≥0∞) / 3)⁻¹)⁻¹ < 1 ∧
      ∀ C : ℝ≥0, ∃ (N : ℕ) (_ : NeZero N) (f : ZMod N → ℂ),
        MemLp f ((4 : ℝ≥0∞) / 3) (ZMod.uniformMeasure N) ∧
        (∀ r : ℝ, 0 < r →
          (C : ℝ≥0∞) * eLpNorm f ((4 : ℝ≥0∞) / 3) (ZMod.uniformMeasure N) *
              eLpNorm f ((4 : ℝ≥0∞) / 3) (ZMod.uniformMeasure N) <
            eLpNorm (rVariationFunctional {k : ℕ | 1 ≤ k} r
              (fun k ↦ bilinearPolyErgodicAverage (MeasurableEquiv.addRight (1 : ZMod N))
                (Polynomial.X ^ 4 + Polynomial.X) k f f))
              (((4 : ℝ≥0∞) / 3)⁻¹ + ((4 : ℝ≥0∞) / 3)⁻¹)⁻¹ (ZMod.uniformMeasure N)) ∧
        (C : ℝ≥0∞) * eLpNorm f ((4 : ℝ≥0∞) / 3) (ZMod.uniformMeasure N) *
            eLpNorm f ((4 : ℝ≥0∞) / 3) (ZMod.uniformMeasure N) <
          eLpNorm (maximalSupFunctional {k : ℕ | 1 ≤ k}
            (fun k ↦ bilinearPolyErgodicAverage (MeasurableEquiv.addRight (1 : ZMod N))
              (Polynomial.X ^ 4 + Polynomial.X) k f f))
            (((4 : ℝ≥0∞) / 3)⁻¹ + ((4 : ℝ≥0∞) / 3)⁻¹)⁻¹ (ZMod.uniformMeasure N) := by
  have hdeg : (2 : WithBot ℕ) ≤ (Polynomial.X ^ 4 + Polynomial.X : Polynomial ℤ).degree := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by simp), Polynomial.degree_X_pow]
    decide
  have hp1 : (1 : ℝ≥0∞) < (4 : ℝ≥0∞) / 3 := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
  have hq_lt : (((4 : ℝ≥0∞) / 3)⁻¹ + ((4 : ℝ≥0∞) / 3)⁻¹)⁻¹ < 1 := by
    rw [four_thirds_holderExp_eq,
      ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
  refine ⟨hdeg, by simp, hp1, ENNReal.div_ne_top (by norm_num) (by norm_num), hq_lt, fun C ↦ ?_⟩
  let R : ℕ := Nat.ceil (8 * (C : ℝ) ^ 2) + 2
  have hR : 2 ≤ R := Nat.le_add_left 2 _
  have hR_gt : 8 * (C : ℝ) ^ 2 < (R : ℝ) := by
    have h1 : 8 * (C : ℝ) ^ 2 ≤ (Nat.ceil (8 * (C : ℝ) ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (8 * (C : ℝ) ^ 2) : ℝ) + 2 = (R : ℝ) := by simp [R]
    linarith
  have hNe : NeZero (R ^ 4) := ⟨by positivity⟩
  refine ⟨R ^ 4, hNe, fun x ↦ if x = 0 then 1 else 0, MemLp.of_discrete,
    fun r hr ↦ lt_eLpNorm_two_thirds_of_quartic_lower hR hR_gt fun m hm ↦ ?_,
    lt_eLpNorm_two_thirds_of_quartic_lower hR hR_gt fun m hm ↦ ?_⟩
  · have hm' := Finset.mem_Icc.mp hm
    obtain ⟨hprev, hcur⟩ := bilinear_quartic_at_point hR hm'.1 hm'.2
    have hmR_ge : 2 ≤ m * R := by nlinarith
    have hmR_le : m * R ≤ R ^ 4 := (mul_lt_pow_four_of_le hR hm'.2).le
    let s : Fin 2 → ℕ := ![m * R - 1, m * R]
    have hs_mono : StrictMono s := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd hij (lt_irrefl _)
      · change m * R - 1 < m * R; omega
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _)
    have hs_mem : ∀ j : Fin 2, s j ∈ {k : ℕ | 1 ≤ k} := fun j ↦ by
      fin_cases j <;> (simp [s]; omega)
    rw [rVariationFunctional_apply, rVariationSeminorm_def]
    refine le_trans ?_ (le_iSup_of_le 1 <| le_iSup_of_le (le_refl 1) <| le_iSup_of_le s <|
      le_iSup_of_le hs_mono <| le_iSup_of_le hs_mem le_rfl)
    rw [Fin.sum_univ_one]
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, s, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [hcur, hprev, sub_zero, ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one,
      norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast, ← Nat.cast_mul,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (by omega)), ENNReal.ofReal_natCast]
    exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr hmR_le)
  · have hm' := Finset.mem_Icc.mp hm
    obtain ⟨_, hcur⟩ := bilinear_quartic_at_point hR hm'.1 hm'.2
    have hmR_ge : 2 ≤ m * R := by nlinarith
    have hmR_le : m * R ≤ R ^ 4 := (mul_lt_pow_four_of_le hR hm'.2).le
    rw [maximalSupFunctional_apply, maximalSupSeminorm_def]
    refine le_trans ?_ (le_iSup_of_le (m * R) <| le_iSup_of_le (show 1 ≤ m * R by omega) le_rfl)
    rw [hcur, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast, ← Nat.cast_mul,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (by omega)), ENNReal.ofReal_natCast]
    exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr hmR_le)
private lemma not_ae_tendsto_zero_of_bilinear_term_eq_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (P : Polynomial ℤ)
    (f₁ f₂ : X → ℂ)
    (hterm : ∀ x n, f₁ (T^[n] x) * f₂ ((T.toEquiv ^ P.eval (n : ℤ)) x) = 1) :
    ¬ ∀ᵐ x ∂μ,
      Tendsto (fun N : ℕ ↦ bilinearPolyErgodicAverage T P N f₁ f₂ x) atTop (𝓝 0) := by
  intro h0; obtain ⟨x, hx⟩ := h0.exists
  have hone {N : ℕ} (hN : 1 ≤ N) : bilinearPolyErgodicAverage T P N f₁ f₂ x = 1 := by
    rw [bilinearPolyErgodicAverage_apply, Finset.sum_congr rfl fun n _ ↦ hterm x n,
      Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
  exact one_ne_zero (tendsto_nhds_unique
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun _ hN ↦ (hone hN).symm⟩)) hx)
private lemma compMeasurePreservingₗᵢ_toLp_of_isKoopmanEigenfunction
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) (hErg : Ergodic T μ)
    {c : ℂ} {φ : X → ℂ} (hφ : IsKoopmanEigenfunction T μ c φ) :
    let hφ2 := Ergodic.memLp_two_of_isKoopmanEigenfunction hErg hφ
    Lp.compMeasurePreservingₗᵢ ℂ T hT (hφ2.toLp φ) = c • hφ2.toLp φ := by
  intro hφ2; apply Lp.ext_iff.mpr; rw [Lp.coe_compMeasurePreservingₗᵢ]
  exact ((Lp.coeFn_compMeasurePreserving (hφ2.toLp φ) hT).trans
    (hT.quasiMeasurePreserving.ae_eq_comp hφ2.coeFn_toLp)).trans (hφ.comp_ae_eq.trans
    ((Lp.coeFn_smul c (hφ2.toLp φ)).trans
      (hφ2.coeFn_toLp.mono fun _ hx ↦ congrArg (c * ·) hx)).symm)
/-- Sharpness of `2 ≤ P.degree` in the Kronecker-vanishing clause of
`krause_mirek_tao_bilinear_polynomial_ergodic`: at `P = Polynomial.X` (degree `1`, `P(0) = 0`),
the ergodic $2$-step Heisenberg skew-product on `(AddCircle 1 × AddCircle 1, haar × haar)` at
angle `√2` admits bounded `f₁, f₂` with `f₁` orthogonal to every measurable Koopman
eigenfunction while `bilinearPolyErgodicAverage T Polynomial.X N f₁ f₂ x = 1` for `N ≥ 1`. -/
theorem not_krause_mirek_tao_kronecker_of_degree_one :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (T : X ≃ᵐ X) (f₁ f₂ : X → ℂ),
      MeasurePreserving T μ μ ∧ Ergodic T μ ∧
      (∀ p : ℝ≥0∞, MemLp f₁ p μ ∧ MemLp f₂ p μ) ∧
      (∀ (c : ℂ) (φ : X → ℂ), IsKoopmanEigenfunction T μ c φ →
        ∫ x, f₁ x * starRingEnd ℂ (φ x) ∂μ = 0) ∧
      ¬ ∀ᵐ x ∂μ,
        Tendsto (fun N : ℕ ↦ bilinearPolyErgodicAverage T Polynomial.X N f₁ f₂ x)
          atTop (𝓝 0) := by
  have hp1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let α : AddCircle (1 : ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))
  have hα : addOrderOf α = 0 := by
    rw [addOrderOf_eq_zero_iff, AddCircle.not_isOfFinAddOrder_iff_forall_rat_ne_div]
    intro q hq; rw [div_one] at hq; exact irrational_sqrt_two ⟨q, hq⟩
  let μ : Measure (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
    AddCircle.haarAddCircle.prod AddCircle.haarAddCircle
  let T := (AddCircle.heisenbergSkew α).toMeasurableEquiv
  let f₁ : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → ℂ := AddCircle.torusFourier 0 1
  let f₂ := fun q ↦ starRingEnd ℂ (f₁ q)
  have hmp : MeasurePreserving T μ μ := AddCircle.measurePreserving_heisenbergSkew α
  have herg : Ergodic T μ := AddCircle.ergodic_heisenbergSkew hα
  refine ⟨AddCircle (1 : ℝ) × AddCircle (1 : ℝ), inferInstance, μ, inferInstance, T,
    f₁, f₂, hmp, herg, fun p ↦ ⟨AddCircle.memLp_torusFourier 0 1 p,
      (memLp_top_of_bound (Complex.continuous_conj.comp
        (AddCircle.torusFourier (p := 1) 0 1).continuous).aestronglyMeasurable 1
        (Eventually.of_forall fun q ↦ by
          dsimp [f₂, f₁]
          rw [Complex.norm_conj, AddCircle.norm_torusFourier_zero_one])).mono_exponent le_top⟩,
    fun c φ hφ ↦ ?_,
    not_ae_tendsto_zero_of_bilinear_term_eq_one T Polynomial.X f₁ f₂ fun q n ↦ ?_⟩
  · have hφ2 := Ergodic.memLp_two_of_isKoopmanEigenfunction herg hφ
    have hconj : starRingEnd ℂ
        (⟪AddCircle.torusFourierLp (p := 1) 0 1, hφ2.toLp φ⟫_ℂ) = 0 := by
      rw [AddCircle.inner_torusFourierLp_eq_zero_of_vertical_ne_zero α
        (compMeasurePreservingₗᵢ_toLp_of_isKoopmanEigenfunction hmp herg hφ) 0 one_ne_zero,
        map_zero]
    rw [L2.inner_def, ← integral_conj] at hconj
    refine (integral_congr_ae ?_).symm.trans hconj
    filter_upwards [AddCircle.coeFn_torusFourierLp (p := 1) 0 1, hφ2.coeFn_toLp] with q hq1 hq2
    rw [hq1, hq2, RCLike.inner_apply, map_mul, starRingEnd_self_apply]; ring
  · rw [Polynomial.eval_X, zpow_natCast_apply]
    change f₁ (T^[n] q) * starRingEnd ℂ (f₁ (T^[n] q)) = 1
    rw [Complex.mul_conj', AddCircle.norm_torusFourier_zero_one, Complex.ofReal_one, one_pow]
/-- Sharpness of weak mixing in `tendsto_ae_bilinearPolyErgodicAverage_of_isWeaklyMixing`: on the
ergodic but non-weakly-mixing system `(ZMod 2, ZMod.uniformMeasure 2, MeasurableEquiv.addRight 1)`
with `P = Polynomial.X ^ 2` (`deg P = 2`, `P(0) = 0`), the alternating sign character has zero mean
while `bilinearPolyErgodicAverage` equals `1` for all `N ≥ 1` and all `x`. -/
theorem not_krause_mirek_tao_mixing_of_not_weaklyMixing :
    Ergodic (MeasurableEquiv.addRight (1 : ZMod 2)) (ZMod.uniformMeasure 2) ∧
      ¬ IsWeaklyMixing (MeasurableEquiv.addRight (1 : ZMod 2)) (ZMod.uniformMeasure 2) ∧
      (2 : WithBot ℕ) ≤ (Polynomial.X ^ 2 : Polynomial ℤ).degree ∧
      (Polynomial.X ^ 2 : Polynomial ℤ).eval 0 = 0 ∧
      (∫ x, (if x = 0 then (1 : ℂ) else -1) ∂ZMod.uniformMeasure 2 = 0) ∧
      ¬ ∀ᵐ x ∂ZMod.uniformMeasure 2,
        Tendsto (fun N : ℕ ↦ bilinearPolyErgodicAverage (MeasurableEquiv.addRight (1 : ZMod 2))
          (Polynomial.X ^ 2) N (fun x : ZMod 2 ↦ if x = 0 then (1 : ℂ) else -1)
          (fun x : ZMod 2 ↦ if x = 0 then (1 : ℂ) else -1) x) atTop (𝓝 0) := by
  refine ⟨ZMod.ergodic_add_one 2, fun hwm ↦ ?_, by simp, by simp, ?_,
    not_ae_tendsto_zero_of_bilinear_term_eq_one zmodTwoShift (Polynomial.X ^ 2)
      zmodTwoSign zmodTwoSign fun x n ↦ ?_⟩
  · have hc := (hwm.eq_one_and_ae_eq_const_of_isKoopmanEigenfunction
      isKoopmanEigenfunction_zmodTwoSign).1; norm_num at hc
  · rw [ZMod.integral_uniformMeasure, Finset.expect_univ,
      show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, ZMod.card,
      Finset.sum_pair (by decide)]; simp
  · rw [Polynomial.eval_pow, Polynomial.eval_X, zmodTwoShift_iterate_apply,
      zmodTwoShift_zpow_apply, show (((n : ℤ) ^ 2 : ℤ) : ZMod 2) = (n : ZMod 2) by
        push_cast
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (n : ZMod 2) with h | h <;> simp [h]]
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (x + (n : ZMod 2)) with h | h <;>
      simp [h]
end SharpnessCounterexamples
/-! ### 5. Proved `@[megatheorem_corollary]` Corollaries -/
section Corollaries
private lemma ae_bilinearPolyErgodicAverage_congr {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (P : Polynomial ℤ)
    {f₁ g₁ f₂ g₂ : X → ℂ} (h1 : f₁ =ᵐ[μ] g₁) (h2 : f₂ =ᵐ[μ] g₂) :
    ∀ᵐ x ∂μ, ∀ N : ℕ,
      bilinearPolyErgodicAverage T P N f₁ f₂ x =
        bilinearPolyErgodicAverage T P N g₁ g₂ x := by
  have hall₁ := ae_all_iff.mpr fun n ↦ (hT.iterate n).quasiMeasurePreserving.ae_eq_comp h1
  have hall₂ := ae_all_iff.mpr fun n ↦
    (measurePreserving_zpow_of_measurableEquiv hT
      (P.eval (n : ℤ))).quasiMeasurePreserving.ae_eq_comp h2
  filter_upwards [hall₁, hall₂] with _ hx1 hx2 _
  exact congrArg _ (Finset.sum_congr rfl fun n _ ↦ congrArg₂ (· * ·) (hx1 n) (hx2 n))
private lemma holderExp_pos_ne_top {p₁ p₂ : ℝ≥0∞}
    (hp₁ : 1 < p₁) (hp₁t : p₁ ≠ ⊤) (hp₂ : 1 < p₂) :
    (p₁⁻¹ + p₂⁻¹)⁻¹ ≠ 0 ∧ (p₁⁻¹ + p₂⁻¹)⁻¹ ≠ ⊤ :=
  ⟨ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr
      ⟨ENNReal.inv_ne_top.mpr (zero_lt_one.trans hp₁).ne',
        ENNReal.inv_ne_top.mpr (zero_lt_one.trans hp₂).ne'⟩),
    ENNReal.inv_ne_top.mpr fun h0 ↦ ENNReal.inv_ne_zero.mpr hp₁t (add_eq_zero.mp h0).1⟩
private lemma tendsto_floor_pow_atTop {lam : ℝ} (hlam : 1 < lam) :
    Tendsto (fun k : ℕ ↦ ⌊lam ^ k⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hlam)
private lemma exists_tendsto_cesaro_of_lacunary {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (hlac : ∀ m : ℕ, ∃ L : ℝ, Tendsto (fun k : ℕ ↦
      let N := ⌊(1 + ((m : ℝ) + 1)⁻¹) ^ k⌋₊
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, u n) atTop (𝓝 L)) :
    ∃ g : ℝ, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, u n) atTop (𝓝 g) := by
  let S (N : ℕ) : ℝ := (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, u n
  have hS_nn (N : ℕ) : 0 ≤ S N :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun n _ ↦ hu n)
  have hsand (m : ℕ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      let lam := 1 + ((m : ℝ) + 1)⁻¹
      lam⁻¹ * L - η ≤ S N ∧ S N ≤ lam * L + η := by
    let lam : ℝ := 1 + ((m : ℝ) + 1)⁻¹
    have hlam : 1 < lam := lt_add_of_pos_right 1 (by positivity)
    have hlam0 : 0 < lam := zero_lt_one.trans hlam
    obtain ⟨L, hL⟩ := hlac m
    have hL_nn : 0 ≤ L := ge_of_tendsto' hL fun k ↦ hS_nn _
    refine ⟨L, hL_nn, fun η hη ↦ ?_⟩
    have hfl := tendsto_floor_pow_atTop hlam
    have hbdd (N : ℕ) : BddAbove {k : ℕ | ⌊lam ^ k⌋₊ ≤ N} := by
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hfl.eventually_gt_atTop N)
      exact ⟨K, fun k (hk : ⌊lam ^ k⌋₊ ≤ N) ↦
        le_of_not_gt fun hgt ↦ (hk.trans_lt (hK k hgt.le)).false⟩
    let idx (N : ℕ) : ℕ := sSup {k : ℕ | ⌊lam ^ k⌋₊ ≤ N}
    have hidx_spec {N : ℕ} (hN : 1 ≤ N) :
        ⌊lam ^ idx N⌋₊ ≤ N ∧ N < ⌊lam ^ (idx N + 1)⌋₊ := by
      have hne : ({k : ℕ | ⌊lam ^ k⌋₊ ≤ N}).Nonempty := ⟨0, by simpa using hN⟩
      exact ⟨Nat.sSup_mem hne (hbdd N), lt_of_not_ge fun hle ↦
        (Nat.lt_succ_self (idx N)).not_ge (le_csSup (hbdd N) hle)⟩
    have hidx_top : Tendsto idx atTop atTop := tendsto_atTop.mpr fun K ↦
      (eventually_ge_atTop (max 1 ⌊lam ^ K⌋₊)).mono fun N hN ↦
        le_csSup (hbdd N) ((le_max_right _ _).trans hN)
    have hpow_inv : Tendsto (fun k : ℕ ↦ (lam ^ k)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hlam)
    have hlo_t : Tendsto (fun k : ℕ ↦
        (lam⁻¹ - (lam ^ (k + 1))⁻¹) * S ⌊lam ^ k⌋₊) atTop (𝓝 (lam⁻¹ * L)) := by
      simpa using ((tendsto_const_nhds.sub
        (hpow_inv.comp (tendsto_add_atTop_nat 1))).mul hL)
    have hhi_t : Tendsto (fun k : ℕ ↦
        (lam / (1 - (lam ^ k)⁻¹)) * S ⌊lam ^ (k + 1)⌋₊) atTop (𝓝 (lam * L)) := by
      have hden : Tendsto (fun k : ℕ ↦ 1 - (lam ^ k)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hpow_inv
      rw [sub_zero] at hden
      simpa using (tendsto_const_nhds.div hden one_ne_zero).mul
        (hL.comp (tendsto_add_atTop_nat 1))
    have hev_lo := (hlo_t.comp hidx_top).eventually (Ioi_mem_nhds (sub_lt_self (lam⁻¹ * L) hη))
    have hev_hi := (hhi_t.comp hidx_top).eventually
      (Iio_mem_nhds (lt_add_of_pos_right (lam * L) hη))
    have hev_pow := ((tendsto_pow_atTop_atTop_of_one_lt hlam).comp hidx_top).eventually_gt_atTop 1
    filter_upwards [eventually_ge_atTop 1, hev_lo, hev_hi, hev_pow] with N hN hlo hhi hpk
    obtain ⟨ha, hb⟩ := hidx_spec hN
    let k := idx N
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpk_pos : (0 : ℝ) < lam ^ k := by positivity
    have hpk1_pos : (0 : ℝ) < lam ^ (k + 1) := by positivity
    have ha_gt : lam ^ k - 1 < (⌊lam ^ k⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hb_le : (⌊lam ^ (k + 1)⌋₊ : ℝ) ≤ lam ^ (k + 1) := Nat.floor_le (by positivity)
    have hmul_eq (M : ℕ) (hM : 1 ≤ M) : (M : ℝ) * S M = ∑ n ∈ Finset.Icc 1 M, u n :=
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega)) _
    have ha1 : 1 ≤ ⌊lam ^ k⌋₊ := Nat.le_floor (by exact_mod_cast one_le_pow₀ hlam.le)
    have hlo_le : (lam⁻¹ - (lam ^ (k + 1))⁻¹) * S ⌊lam ^ k⌋₊ ≤ S N := by
      have hrat : lam⁻¹ - (lam ^ (k + 1))⁻¹ ≤ (⌊lam ^ k⌋₊ : ℝ) / (N : ℝ) := by
        rw [show lam⁻¹ - (lam ^ (k + 1))⁻¹ = (lam ^ k - 1) / lam ^ (k + 1) by
          have : lam ≠ 0 := hlam0.ne'; rw [pow_succ]; field_simp]
        exact div_le_div₀ (by positivity) ha_gt.le hN_pos ((Nat.cast_lt.mpr hb).trans_le hb_le).le
      calc (lam⁻¹ - (lam ^ (k + 1))⁻¹) * S ⌊lam ^ k⌋₊
          ≤ ((⌊lam ^ k⌋₊ : ℝ) / (N : ℝ)) * S ⌊lam ^ k⌋₊ := mul_le_mul_of_nonneg_right hrat (hS_nn _)
        _ = (N : ℝ)⁻¹ * ((⌊lam ^ k⌋₊ : ℝ) * S ⌊lam ^ k⌋₊) := by ring
        _ ≤ S N := mul_le_mul_of_nonneg_left (by
            rw [hmul_eq _ ha1]; exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right ha) fun n _ _ ↦ hu n) (inv_nonneg.mpr hN_pos.le)
    have hhi_ge : S N ≤ (lam / (1 - (lam ^ k)⁻¹)) * S ⌊lam ^ (k + 1)⌋₊ := by
      have hrat : (⌊lam ^ (k + 1)⌋₊ : ℝ) / (N : ℝ) ≤ lam / (1 - (lam ^ k)⁻¹) := by
        rw [show lam / (1 - (lam ^ k)⁻¹) = lam ^ (k + 1) / (lam ^ k - 1) by
          have : (lam ^ k - 1) / lam ^ k = 1 - (lam ^ k)⁻¹ := by
            rw [sub_div, div_self hpk_pos.ne', one_div]
          rw [← this, div_div_eq_mul_div, pow_succ, mul_comm (lam ^ k) lam]]
        exact div_le_div₀ hpk1_pos.le hb_le (sub_pos.mpr hpk)
          (ha_gt.trans_le (Nat.cast_le.mpr ha)).le
      calc S N = (N : ℝ)⁻¹ * ((N : ℝ) * S N) := by rw [inv_mul_cancel_left₀ hN_pos.ne']
        _ ≤ (N : ℝ)⁻¹ * ((⌊lam ^ (k + 1)⌋₊ : ℝ) * S ⌊lam ^ (k + 1)⌋₊) :=
            mul_le_mul_of_nonneg_left (by
              rw [hmul_eq N hN, hmul_eq _ (hN.trans hb.le)]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hb.le)
                fun n _ _ ↦ hu n) (inv_nonneg.mpr hN_pos.le)
        _ = ((⌊lam ^ (k + 1)⌋₊ : ℝ) / (N : ℝ)) * S ⌊lam ^ (k + 1)⌋₊ := by ring
        _ ≤ (lam / (1 - (lam ^ k)⁻¹)) * S ⌊lam ^ (k + 1)⌋₊ :=
            mul_le_mul_of_nonneg_right hrat (hS_nn _)
    exact ⟨(le_of_lt hlo).trans hlo_le, hhi_ge.trans (le_of_lt hhi)⟩
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨L₀, hL₀, h0⟩ := hsand 0
  let M : ℝ := 2 * L₀ + 1
  have hM : 1 ≤ M := by dsimp [M]; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (16 * M / ε)
  obtain ⟨L, hL, hm_ev⟩ := hsand m
  let lam : ℝ := 1 + ((m : ℝ) + 1)⁻¹
  have hlam1 : 1 < lam := lt_add_of_pos_right 1 (by positivity)
  have hlam2 : lam ≤ 2 := by
    dsimp [lam]; linarith [inv_le_one_of_one_le₀
      (by linarith [Nat.cast_nonneg (α := ℝ) m] : (1 : ℝ) ≤ (m : ℝ) + 1)]
  have hL_le : L ≤ 4 * M := by
    obtain ⟨N, hN0, hNm⟩ := ((h0 1 zero_lt_one).and (hm_ev M (zero_lt_one.trans_le hM))).exists
    have hSN : S N ≤ M := by have h := hN0.2; norm_num at h; dsimp [M]; linarith
    have h1 : lam⁻¹ * L ≤ 2 * M := by linarith [hNm.1, hSN]
    have h2 := mul_le_mul_of_nonneg_left h1 (zero_lt_one.trans hlam1).le
    rw [← mul_assoc, mul_inv_cancel₀ (zero_lt_one.trans hlam1).ne', one_mul] at h2; nlinarith
  have hgap : (lam - lam⁻¹) * L < ε / 2 := by
    have hdiff : lam - lam⁻¹ ≤ 2 * ((m : ℝ) + 1)⁻¹ := by
      have hlam_pos : 0 < lam := zero_lt_one.trans hlam1
      rw [show lam - lam⁻¹ = (lam ^ 2 - 1) / lam by field_simp, div_le_iff₀ hlam_pos]
      have hd : lam - 1 = ((m : ℝ) + 1)⁻¹ := by dsimp [lam]; ring
      nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
    have hlt : 8 * M * ((m : ℝ) + 1)⁻¹ < ε / 2 := by
      rw [mul_inv_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hε).mp hm]
    exact (mul_le_mul hdiff hL_le hL (by positivity)).trans_lt (by linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hm_ev (ε / 4) (by positivity))
  refine ⟨N₀, fun N hN N' hN' ↦ abs_lt.mpr ⟨?_, ?_⟩⟩ <;>
    linarith [(hN₀ N hN).1, (hN₀ N hN).2, (hN₀ N' hN').1, (hN₀ N' hN').2, hgap]
private noncomputable def complexPosPart : Fin 4 → ℂ → ℝ
  | 0, z => max z.re 0 | 1, z => max (-z.re) 0 | 2, z => max z.im 0 | 3, z => max (-z.im) 0
private def complexPosCoeff : Fin 4 → ℂ | 0 => 1 | 1 => -1 | 2 => Complex.I | 3 => -Complex.I
private lemma complex_eq_sum_posPart (z : ℂ) :
    z = ∑ j : Fin 4, complexPosCoeff j * (complexPosPart j z : ℂ) := by
  rw [Fin.sum_univ_four]
  have hre : max z.re 0 - max (-z.re) 0 = z.re := by
    rcases le_total 0 z.re with h | h <;> simp [h, neg_nonpos.mpr, neg_nonneg.mpr]
  have him : max z.im 0 - max (-z.im) 0 = z.im := by
    rcases le_total 0 z.im with h | h <;> simp [h, neg_nonpos.mpr, neg_nonneg.mpr]
  apply Complex.ext <;> simp [complexPosCoeff, complexPosPart, ← sub_eq_add_neg, hre, him]
private lemma complexPosPart_meas_nonneg_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} {f : X → ℂ} (hm : Measurable f) (hf : MemLp f p μ) (j : Fin 4) :
    Measurable (fun x ↦ complexPosPart j (f x)) ∧ (∀ x, 0 ≤ complexPosPart j (f x)) ∧
      MemLp (fun x ↦ (complexPosPart j (f x) : ℂ)) p μ := by
  have hcont : Continuous (complexPosPart j) := by
    fin_cases j
    exacts [Complex.continuous_re.max continuous_const,
      Complex.continuous_re.neg.max continuous_const,
      Complex.continuous_im.max continuous_const,
      Complex.continuous_im.neg.max continuous_const]
  have hmj : Measurable (fun x ↦ complexPosPart j (f x)) := hcont.measurable.comp hm
  have hnn (x : X) : 0 ≤ complexPosPart j (f x) := by fin_cases j <;> exact le_max_right _ _
  have hle (x : X) : ‖(complexPosPart j (f x) : ℂ)‖ ≤ ‖f x‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hnn x)]
    fin_cases j <;> refine max_le ?_ (norm_nonneg _)
    exacts [(le_abs_self _).trans (Complex.abs_re_le_norm _),
      (neg_le_abs _).trans (Complex.abs_re_le_norm _),
      (le_abs_self _).trans (Complex.abs_im_le_norm _),
      (neg_le_abs _).trans (Complex.abs_im_le_norm _)]
  exact ⟨hmj, hnn, hf.mono (Complex.continuous_ofReal.measurable.comp hmj).aestronglyMeasurable
    (Eventually.of_forall hle)⟩
private lemma integral_mul_conj_eq_zero_of_kroneckerProjection_eq_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) (hErg : Ergodic T μ)
    {f : X → ℂ} (hf : MemLp f 2 μ) (hK : kroneckerProjection T μ hT (hf.toLp f) = 0)
    (c : ℂ) (φ : X → ℂ) (hφ : IsKoopmanEigenfunction T μ c φ) :
    ∫ x, f x * starRingEnd ℂ (φ x) ∂μ = 0 := by
  have horth := (mem_kroneckerSubspace_orthogonal_iff_forall_inner_eq_zero hT).mp
    ((kroneckerProjection_eq_zero_iff hT).mp hK)
  have hφ2 := Ergodic.memLp_two_of_isKoopmanEigenfunction hErg hφ
  have h0 := horth c (hφ2.toLp φ)
    (compMeasurePreservingₗᵢ_toLp_of_isKoopmanEigenfunction hT hErg hφ)
  rw [L2.inner_def] at h0; refine (integral_congr_ae ?_).trans h0
  filter_upwards [hf.coeFn_toLp, hφ2.coeFn_toLp] with x hx1 hx2
  rw [hx1, hx2, RCLike.inner_apply, mul_comm]
end Corollaries
end MeasureTheory
