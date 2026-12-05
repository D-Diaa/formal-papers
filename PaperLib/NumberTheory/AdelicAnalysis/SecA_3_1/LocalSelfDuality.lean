module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_1.LocalCharacters
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_1.LocalTamagawa
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform

import PaperLib.NumberTheory.LocalField.LocalFourier
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Local Additive Fourier Self-Duality on a Number Field

This module establishes local additive Fourier inversion, Plancherel isometry, and uniqueness of
the self-dual additive Haar measure at every finite and infinite place of a number field $F$ with
respect to the standard local additive characters (`localFiniteStdAddChar`,
`localInfiniteStdAddChar`) and local additive Tamagawa measures (`localFiniteTamagawaMeasure`,
`localInfiniteTamagawaMeasure`).

## Main declarations

* Non-Archimedean local Fourier transform and self-duality:
  `localFiniteFourierTransform`, `localFiniteFourierTransform_def`,
  `localFiniteFourierInvTransform`, `localFiniteFourierInvTransform_def`,
  `localFiniteFourierInvTransform_eq_neg`, `localFiniteFourierTransform_mem_localSchwartz`,
  `localFiniteFourierTransform_inversion`, `localFiniteFourierTransform_plancherel`,
  `eq_localFiniteTamagawaMeasure_of_fourier_inversion`,
  `eq_localFiniteTamagawaMeasure_of_plancherel`.
* Archimedean local Fourier transform and real/complex self-duality:
  `localInfiniteFourierTransform`, `localInfiniteFourierTransform_def`,
  `localInfiniteFourierInvTransform`, `localInfiniteFourierInvTransform_def`,
  `localInfiniteFourierInvTransform_eq_neg`, `localInfiniteFourierTransform_eq_fourier_of_isReal`,
  `localInfiniteFourierTransform_inversion_of_isReal`,
  `localInfiniteFourierTransform_plancherel_of_isReal`,
  `localInfiniteFourierTransform_eq_fourier_of_isComplex`,
  `localInfiniteFourierTransform_inversion_of_isComplex`,
  `localInfiniteFourierTransform_plancherel_of_isComplex`,
  `localInfiniteFourierTransform_inversion`.
* Archimedean self-dual Gaussian and uniqueness:
  `localInfiniteGaussian`, `localInfiniteGaussian_def`, `continuous_localInfiniteGaussian`,
  `integrable_localInfiniteGaussian`, `localInfiniteFourierTransform_localInfiniteGaussian`,
  `eq_localInfiniteTamagawaMeasure_of_fourier_inversion`,
  `eq_localInfiniteTamagawaMeasure_of_plancherel`.

## References

* J. T. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions*, in
  J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic Number Theory*, Chapter XV.
* D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*, Chapters 5 and 7.
-/

@[expose] public section

open Filter IsDedekindDomain MeasureTheory MeasureTheory.Measure NumberField Set TauCeti
  TauCeti.GlobalNumberFields Topology ValuativeRel
open scoped AdicCompletionExtension ComplexConjugate ENNReal FourierTransform NNReal
  NumberField NumberField.AdelicTamagawa Pointwise RealInnerProductSpace SchwartzMap

namespace NumberField.AdelicTamagawa

/-! ### Non-Archimedean Local Fourier Self-Duality -/

section NonArchimedeanSelfDuality

variable {F : Type*} [Field F] [NumberField F]

section FiniteTransform
variable (v : HeightOneSpectrum (𝓞 F)) [MeasurableSpace (v.adicCompletion F)]

/-- The local additive Fourier transform at a finite place $v$ of $F$:
$(\mathcal{F}_v f)(y) = \int_{F_v} f(x)\,\psi_v(xy)\,d\mu(x)$. -/
noncomputable def localFiniteFourierTransform (μ : Measure (v.adicCompletion F))
    (f : v.adicCompletion F → ℂ) (y : v.adicCompletion F) : ℂ :=
  ∫ x, f x * localFiniteStdAddChar v (x * y) ∂μ

/-- Definitional formula for `localFiniteFourierTransform`. -/
theorem localFiniteFourierTransform_def (μ : Measure (v.adicCompletion F))
    (f : v.adicCompletion F → ℂ) (y : v.adicCompletion F) :
    localFiniteFourierTransform v μ f y = ∫ x, f x * localFiniteStdAddChar v (x * y) ∂μ := rfl

@[simp]
theorem localFiniteFourierTransform_zero (μ : Measure (v.adicCompletion F))
    (f : v.adicCompletion F → ℂ) :
    localFiniteFourierTransform v μ f 0 = ∫ x, f x ∂μ := by simp [localFiniteFourierTransform]

/-- The inverse local additive Fourier transform at a finite place $v$ of $F$:
$(\mathcal{F}_v^{-1} f)(z) = \int_{F_v} f(y)\,\psi_v(-yz)\,d\mu(y)$. -/
noncomputable def localFiniteFourierInvTransform (μ : Measure (v.adicCompletion F))
    (f : v.adicCompletion F → ℂ) (z : v.adicCompletion F) : ℂ :=
  ∫ y, f y * localFiniteStdAddChar v (-(y * z)) ∂μ

/-- Definitional formula for `localFiniteFourierInvTransform`. -/
theorem localFiniteFourierInvTransform_def (μ : Measure (v.adicCompletion F))
    (f : v.adicCompletion F → ℂ) (z : v.adicCompletion F) :
    localFiniteFourierInvTransform v μ f z =
      ∫ y, f y * localFiniteStdAddChar v (-(y * z)) ∂μ := rfl

/-- The inverse local Fourier transform at a finite place equals the forward transform evaluated at
the negated frequency. -/
theorem localFiniteFourierInvTransform_eq_neg (μ : Measure (v.adicCompletion F))
    (f : v.adicCompletion F → ℂ) (z : v.adicCompletion F) :
    localFiniteFourierInvTransform v μ f z = localFiniteFourierTransform v μ f (-z) := by
  simp_rw [localFiniteFourierInvTransform_def, localFiniteFourierTransform_def, mul_neg]
end FiniteTransform

section FiniteDuality
variable (v : HeightOneSpectrum (𝓞 F))

private lemma coe_adicCompletionIntegers_eq :
    (v.adicCompletionIntegers F : Set (v.adicCompletion F)) =
      (𝒪[v.adicCompletion F] : Set (v.adicCompletion F)) := by
  rw [v.integer_eq_adicCompletionIntegers (K := F)]; rfl

private lemma isOpen_adicCompletionIntegers :
    IsOpen (v.adicCompletionIntegers F : Set (v.adicCompletion F)) :=
  coe_adicCompletionIntegers_eq v ▸ Valuation.isOpen_integer

private lemma isCompact_adicCompletionIntegers :
    IsCompact (v.adicCompletionIntegers F : Set (v.adicCompletion F)) :=
  coe_adicCompletionIntegers_eq v ▸ IsNonarchimedeanLocalField.isCompact_closedBall _ 1

private lemma isOpen_valuationBall_adicCompletion (n : ℤ) :
    IsOpen (valuationBall (v.adicCompletion F) n) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := v.adicCompletion F) (.ofAdd 1)
  exact valuationBall_eq_smul_integer hϖ n ▸
    Valuation.isOpen_integer.smul₀ ((ϖ ^ n : (v.adicCompletion F)ˣ).ne_zero)

private lemma localSchwartz_indicator_integers :
    ((v.adicCompletionIntegers F : Set (v.adicCompletion F)).indicator fun _ ↦ (1 : ℂ)) ∈
      localSchwartz (v.adicCompletion F) :=
  localSchwartz_indicator_isCompact_isOpen (isCompact_adicCompletionIntegers v)
    (isOpen_adicCompletionIntegers v) 1

variable [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]

private lemma measureReal_valuationBall_neg_different
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure] :
    μ.real (valuationBall (v.adicCompletion F)
        (-(multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) : ℤ))) =
      (localDifferentNorm v : ℝ) *
        μ.real (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
  let L := v.adicCompletion F; let d := multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))
  have _ : v.asIdeal.LiesOver (v.under (𝓞 ℚ)).asIdeal := ⟨rfl⟩
  have hD : localDifferentNorm v = Nat.card 𝓀[L] ^ d := by
    rw [localDifferentNorm_eq_localField v,
      HeightOneSpectrum.differentExponent_adicCompletion_eq_multiplicity_differentIdeal _ v,
      HeightOneSpectrum.multiplicity_differentIdeal_adicCompletionIntegers (K := ℚ) (L := F)
        _ v, multiplicity_differentIdeal_rat_eq_int]
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := L) (.ofAdd 1)
  have hμ : μ (valuationBall L (-(d : ℤ))) =
      (localDifferentNorm v : ℝ≥0∞) * μ (v.adicCompletionIntegers F : Set L) := by
    rw [valuationBall_eq_smul_integer hϖ (-(d : ℤ)),
      TauCeti.addHaar_smul_of_isNonarchimedeanLocalField μ, ← coe_adicCompletionIntegers_eq v]
    congr 1
    rw [show normalizedAbsoluteValue L ((ϖ ^ (-(d : ℤ)) : Lˣ) : L) = (localDifferentNorm v : ℚ≥0)
      by rw [normalizedAbsoluteValue_coe, normalizedValuation_zpow_of_eq_ofAdd_one hϖ,
        toAdd_ofAdd, neg_neg, zpow_natCast, hD, Nat.cast_pow]]
    change ((((localDifferentNorm v : ℕ) : ℚ≥0) : ℝ≥0) : ℝ≥0∞) = _
    rw [NNRat.cast_natCast, ENNReal.coe_natCast]
  rw [measureReal_def, hμ, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def]

private lemma localFiniteFourierTransform_indicator_integers
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure] (y : v.adicCompletion F) :
    localFiniteFourierTransform v μ
        ((v.adicCompletionIntegers F : Set (v.adicCompletion F)).indicator fun _ ↦ (1 : ℂ)) y =
      (μ.real (v.adicCompletionIntegers F : Set (v.adicCompletion F)) : ℂ) *
        (valuationBall (v.adicCompletion F)
          (-(multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) : ℤ))).indicator
            (fun _ ↦ (1 : ℂ)) y := by
  have hO_meas : MeasurableSet (v.adicCompletionIntegers F : Set (v.adicCompletion F)) :=
    (isOpen_adicCompletionIntegers v).measurableSet
  rw [localFiniteFourierTransform_def]
  simp_rw [show ∀ x : v.adicCompletion F,
      (v.adicCompletionIntegers F : Set (v.adicCompletion F)).indicator (fun _ ↦ (1 : ℂ)) x *
          localFiniteStdAddChar v (x * y) =
        (v.adicCompletionIntegers F : Set (v.adicCompletion F)).indicator
          (fun z ↦ localFiniteStdAddChar v (z * y)) x from fun x ↦ by
    by_cases hx : x ∈ (v.adicCompletionIntegers F : Set (v.adicCompletion F))
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_mul]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]]
  rw [integral_indicator hO_meas]
  by_cases hy : y ∈ valuationBall (v.adicCompletion F)
      (-(multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) : ℤ))
  · rw [Set.indicator_of_mem hy, mul_one,
      setIntegral_congr_fun hO_meas
        ((forall_mem_integers_localFiniteStdAddChar_mul_eq_one_iff v y).mpr hy),
      setIntegral_const, Complex.real_smul, mul_one]
  · rw [Set.indicator_of_notMem hy, mul_zero]
    have hnot := mt (forall_mem_integers_localFiniteStdAddChar_mul_eq_one_iff v y).mp hy
    push Not at hnot; rcases hnot with ⟨u, huO, huy_ne⟩
    set I : ℂ := ∫ x in (v.adicCompletionIntegers F : Set (v.adicCompletion F)),
      localFiniteStdAddChar v (x * y) ∂μ
    have hshift : localFiniteStdAddChar v (u * y) * I = I := by
      dsimp only [I]; rw [← integral_const_mul]
      simp_rw [show ∀ x : v.adicCompletion F,
          localFiniteStdAddChar v (u * y) * localFiniteStdAddChar v (x * y) =
          localFiniteStdAddChar v ((x + u) * y) from fun x ↦ by
        rw [add_mul, add_comm (x * y), AddChar.map_add_eq_mul]]
      rw [← integral_indicator hO_meas, ← integral_indicator hO_meas]
      simp_rw [show ∀ x : v.adicCompletion F,
          (v.adicCompletionIntegers F : Set (v.adicCompletion F)).indicator
              (fun z ↦ localFiniteStdAddChar v ((z + u) * y)) x =
            (v.adicCompletionIntegers F : Set (v.adicCompletion F)).indicator
              (fun z ↦ localFiniteStdAddChar v (z * y)) (x + u) from fun x ↦ by
        have hiff : x ∈ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) ↔
            x + u ∈ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) :=
          ⟨fun hx ↦ add_mem hx huO, fun hxu ↦ by simpa using sub_mem hxu huO⟩
        by_cases hx : x ∈ (v.adicCompletionIntegers F : Set (v.adicCompletion F))
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mp hx)]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hiff.mpr hx)]]
      exact integral_add_right_eq_self
        ((v.adicCompletionIntegers F : Set (v.adicCompletion F)).indicator
          fun z ↦ localFiniteStdAddChar v (z * y)) u
    exact (mul_eq_zero.mp (show (localFiniteStdAddChar v (u * y) - 1) * I = 0 by
      linear_combination hshift)).resolve_left (sub_ne_zero.mpr huy_ne)

private lemma eq_localFiniteTamagawaMeasure_of_measureReal_sq_mul
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hsq : (μ.real (v.adicCompletionIntegers F : Set (v.adicCompletion F))) ^ 2 *
        (localDifferentNorm v : ℝ) = 1) :
    μ = localFiniteTamagawaMeasure v := by
  set r : ℝ := μ.real (v.adicCompletionIntegers F : Set (v.adicCompletion F))
  have hr_nonneg : 0 ≤ r := measureReal_nonneg
  have hinv_nonneg : 0 ≤ (Real.sqrt (localDifferentNorm v : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hsq_eq : r ^ 2 = ((Real.sqrt (localDifferentNorm v : ℝ))⁻¹) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; exact eq_inv_of_mul_eq_one_left hsq
  have hr_eq : r = (Real.sqrt (localDifferentNorm v : ℝ))⁻¹ := by nlinarith
  refine eq_localFiniteTamagawaMeasure_of_measure_integers v μ ?_
  rw [← hr_eq]; dsimp only [r]
  rw [measureReal_def,
    ENNReal.ofReal_toReal (isCompact_adicCompletionIntegers v).measure_lt_top.ne]

/-- **Uniqueness via Fourier inversion (non-Archimedean):** an additive Haar measure on $F_v$
satisfying Fourier inversion on $C_c^\infty(F_v)$ equals `localFiniteTamagawaMeasure v`. -/
theorem eq_localFiniteTamagawaMeasure_of_fourier_inversion
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hinv : ∀ f ∈ localSchwartz (v.adicCompletion F), ∀ z,
      localFiniteFourierInvTransform v μ (localFiniteFourierTransform v μ f) z = f z) :
    μ = localFiniteTamagawaMeasure v := by
  have h0 := hinv _ (localSchwartz_indicator_integers v) 0
  rw [localFiniteFourierInvTransform_eq_neg, neg_zero, localFiniteFourierTransform_zero] at h0
  simp_rw [localFiniteFourierTransform_indicator_integers v μ] at h0
  rw [integral_const_mul,
    integral_indicator_const _ (isOpen_valuationBall_adicCompletion v _).measurableSet,
    Complex.real_smul, mul_one, measureReal_valuationBall_neg_different v μ,
    Set.indicator_of_mem (zero_mem (v.adicCompletionIntegers F))] at h0
  exact eq_localFiniteTamagawaMeasure_of_measureReal_sq_mul v μ
    (Complex.ofReal_injective (by push_cast at h0 ⊢; linear_combination h0))

/-- **Uniqueness via Plancherel (non-Archimedean):** an additive Haar measure on $F_v$ satisfying
the Plancherel identity on $C_c^\infty(F_v)$ equals `localFiniteTamagawaMeasure v`. -/
theorem eq_localFiniteTamagawaMeasure_of_plancherel
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hplanch : ∀ f ∈ localSchwartz (v.adicCompletion F),
      ∫ y, ‖localFiniteFourierTransform v μ f y‖ ^ 2 ∂μ = ∫ x, ‖f x‖ ^ 2 ∂μ) :
    μ = localFiniteTamagawaMeasure v := by
  have hpl := hplanch _ (localSchwartz_indicator_integers v)
  have hnorm_ind (S : Set (v.adicCompletion F)) (x : v.adicCompletion F) :
      ‖S.indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2 = S.indicator (fun _ ↦ (1 : ℝ)) x := by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, norm_one, one_pow]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]
  simp_rw [localFiniteFourierTransform_indicator_integers v μ, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg measureReal_nonneg, mul_pow, hnorm_ind] at hpl
  rw [integral_const_mul,
    integral_indicator_const _ (isOpen_valuationBall_adicCompletion v _).measurableSet,
    integral_indicator_const _ (isOpen_adicCompletionIntegers v).measurableSet,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    measureReal_valuationBall_neg_different v μ] at hpl
  have hO_pos : 0 < μ.real (v.adicCompletionIntegers F : Set (v.adicCompletion F)) :=
    ENNReal.toReal_pos
      ((isOpen_adicCompletionIntegers v).measure_ne_zero μ
        ⟨0, zero_mem (v.adicCompletionIntegers F)⟩)
      (isCompact_adicCompletionIntegers v).measure_lt_top.ne
  refine eq_localFiniteTamagawaMeasure_of_measureReal_sq_mul v μ ?_
  have hfac : μ.real (v.adicCompletionIntegers F : Set (v.adicCompletion F)) *
      ((μ.real (v.adicCompletionIntegers F : Set (v.adicCompletion F))) ^ 2 *
        (localDifferentNorm v : ℝ) - 1) = 0 := by linear_combination hpl
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hO_pos.ne')

private lemma localFiniteTamagawaMeasure_fourier_duality :
    (∀ f ∈ localSchwartz (v.adicCompletion F),
      localFiniteFourierTransform v (localFiniteTamagawaMeasure v) f ∈
        localSchwartz (v.adicCompletion F)) ∧
    (∀ f ∈ localSchwartz (v.adicCompletion F), ∀ z,
      localFiniteFourierInvTransform v (localFiniteTamagawaMeasure v)
        (localFiniteFourierTransform v (localFiniteTamagawaMeasure v) f) z = f z) ∧
    (∀ f ∈ localSchwartz (v.adicCompletion F),
      ∫ y, ‖localFiniteFourierTransform v (localFiniteTamagawaMeasure v) f y‖ ^ 2
        ∂(localFiniteTamagawaMeasure v) =
      ∫ x, ‖f x‖ ^ 2 ∂(localFiniteTamagawaMeasure v)) := by
  let L := v.adicCompletion F
  let _ : MeasurableSpace (Fin 1 → L) := borel (Fin 1 → L)
  have _ : BorelSpace (Fin 1 → L) := ⟨rfl⟩
  let e : (Fin 1 → L) ≃ₜ L := Homeomorph.funUnique (Fin 1) L
  let B : LinearMap.BilinForm L (Fin 1 → L) := Matrix.toBilin' (1 : Matrix (Fin 1) (Fin 1) L)
  have hB_apply (x y : Fin 1 → L) : B x y = x 0 * y 0 := by
    rw [Matrix.toBilin'_apply', Matrix.one_mulVec]; simp [dotProduct]
  have hB_nondeg : B.Nondegenerate := by
    rw [← LinearMap.BilinForm.nondegenerate_toMatrix'_iff, LinearMap.BilinForm.toMatrix'_toBilin',
      Matrix.nondegenerate_iff_det_ne_zero]; simp
  obtain ⟨μ₁, μ₁', hμ₁, _, hself, hinv₁, hplanch₁, _, _⟩ :=
    TauCeti.poonenTate_local_fourier_plancherel
      (isSmoothUnitaryAddChar_localFiniteStdAddChar v) hB_nondeg
  have hμμ' : μ₁ = μ₁' := hself (Or.inl ⟨fun x y ↦ by rw [hB_apply, hB_apply, mul_comm]⟩)
  subst hμμ'
  let μ₀ : Measure L := μ₁.map e
  have _ : μ₀.IsAddHaarMeasure :=
    (AddEquiv.funUnique (Fin 1) L).isAddHaarMeasure_map μ₁ e.continuous e.symm.continuous
  have he_emb : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  have hfwd (f : L → ℂ) (y : L) : localFiniteFourierTransform v μ₀ f y =
      localFourierTransform B (localFiniteStdAddChar v) μ₁ (f ∘ e) (e.symm y) := by
    rw [localFiniteFourierTransform_def, localFourierTransform_def]; dsimp only [μ₀]
    rw [he_emb.integral_map]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [Function.comp_apply]; rw [hB_apply]; rfl)
  have hbwd (g : L → ℂ) (z : L) : localFiniteFourierInvTransform v μ₀ g z =
      localFourierTransform (-B.flip) (localFiniteStdAddChar v) μ₁ (g ∘ e) (e.symm z) := by
    rw [localFiniteFourierInvTransform_def, localFourierTransform_def]; dsimp only [μ₀]
    rw [he_emb.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply]; congr 2
    change -(e y * z) = -(B (e.symm z) y); rw [hB_apply, mul_comm]; rfl
  have hcomp_mem (f : L → ℂ) (hf : f ∈ localSchwartz L) : (f ∘ e) ∈ localSchwartz (Fin 1 → L) := by
    rw [localSchwartz_def] at hf ⊢; exact localSchwartz_comp_homeomorph hf e
  have hinv₀ (f : L → ℂ) (hf : f ∈ localSchwartz L) (z : L) :
      localFiniteFourierInvTransform v μ₀ (localFiniteFourierTransform v μ₀ f) z = f z := by
    rw [hbwd, show (localFiniteFourierTransform v μ₀ f) ∘ e =
        localFourierTransform B (localFiniteStdAddChar v) μ₁ (f ∘ e) from
      funext fun u ↦ by rw [Function.comp_apply, hfwd, e.symm_apply_apply],
      (hinv₁ (f ∘ e) (hcomp_mem f hf)).2.2.1]; simp
  have hμ₀_eq : μ₀ = localFiniteTamagawaMeasure v :=
    eq_localFiniteTamagawaMeasure_of_fourier_inversion v μ₀ hinv₀
  refine ⟨fun f hf ↦ ?_, fun f hf z ↦ hμ₀_eq ▸ hinv₀ f hf z, fun f hf ↦ ?_⟩
  · rw [← hμ₀_eq, show localFiniteFourierTransform v μ₀ f =
        (localFourierTransform B (localFiniteStdAddChar v) μ₁ (f ∘ e)) ∘ e.symm from
      funext fun y ↦ hfwd f y, localSchwartz_def]
    exact localSchwartz_comp_homeomorph
      (localSchwartz_def (Fin 1 → L) ▸ (hinv₁ (f ∘ e) (hcomp_mem f hf)).1) e.symm
  · rw [← hμ₀_eq]; dsimp only [μ₀]; rw [he_emb.integral_map, he_emb.integral_map]
    rw [show (fun y : Fin 1 → L ↦ ‖localFiniteFourierTransform v (μ₁.map e) f (e y)‖ ^ 2) =
        fun y ↦ ‖localFourierTransform B (localFiniteStdAddChar v) μ₁ (f ∘ e) y‖ ^ 2 from
      funext fun y ↦ by rw [hfwd, e.symm_apply_apply]]
    exact hplanch₁ (f ∘ e) (hcomp_mem f hf)

/-- The local Fourier transform at a finite place $v$ preserves $C_c^\infty(F_v)$. -/
theorem localFiniteFourierTransform_mem_localSchwartz
    {f : v.adicCompletion F → ℂ} (hf : f ∈ localSchwartz (v.adicCompletion F)) :
    localFiniteFourierTransform v (localFiniteTamagawaMeasure v) f ∈
      localSchwartz (v.adicCompletion F) :=
  (localFiniteTamagawaMeasure_fourier_duality v).1 f hf

/-- **Non-Archimedean local Fourier inversion:** for every $f \in C_c^\infty(F_v)$,
$\mathcal{F}_v^{-1}(\mathcal{F}_v f) = f$ under `localFiniteTamagawaMeasure v`. -/
theorem localFiniteFourierTransform_inversion
    {f : v.adicCompletion F → ℂ} (hf : f ∈ localSchwartz (v.adicCompletion F))
    (z : v.adicCompletion F) :
    localFiniteFourierInvTransform v (localFiniteTamagawaMeasure v)
      (localFiniteFourierTransform v (localFiniteTamagawaMeasure v) f) z = f z :=
  (localFiniteTamagawaMeasure_fourier_duality v).2.1 f hf z

/-- **Non-Archimedean local Plancherel identity:** for every $f \in C_c^\infty(F_v)$,
$\int_{F_v} \lVert \mathcal{F}_v f(y) \rVert^2 \, d\mu_v(y) =
\int_{F_v} \lVert f(x) \rVert^2 \, d\mu_v(x)$ under `localFiniteTamagawaMeasure v`. -/
theorem localFiniteFourierTransform_plancherel
    {f : v.adicCompletion F → ℂ} (hf : f ∈ localSchwartz (v.adicCompletion F)) :
    ∫ y, ‖localFiniteFourierTransform v (localFiniteTamagawaMeasure v) f y‖ ^ 2
        ∂(localFiniteTamagawaMeasure v) =
      ∫ x, ‖f x‖ ^ 2 ∂(localFiniteTamagawaMeasure v) :=
  (localFiniteTamagawaMeasure_fourier_duality v).2.2 f hf

end FiniteDuality
end NonArchimedeanSelfDuality

/-! ### Archimedean Local Fourier Self-Duality -/

section ArchimedeanSelfDuality

open InfinitePlace.Completion
variable {F : Type*} [Field F]

section InfiniteTransform
variable (w : InfinitePlace F) [MeasurableSpace w.Completion]

/-- The local additive Fourier transform at an infinite place $w$ of $F$:
$(\mathcal{F}_w f)(y) = \int_{F_w} f(x)\,\psi_w(xy)\,d\mu(x)$. -/
noncomputable def localInfiniteFourierTransform (μ : Measure w.Completion)
    (f : w.Completion → ℂ) (y : w.Completion) : ℂ :=
  ∫ x, f x * localInfiniteStdAddChar w (x * y) ∂μ

/-- Definitional formula for `localInfiniteFourierTransform`. -/
theorem localInfiniteFourierTransform_def (μ : Measure w.Completion)
    (f : w.Completion → ℂ) (y : w.Completion) :
    localInfiniteFourierTransform w μ f y = ∫ x, f x * localInfiniteStdAddChar w (x * y) ∂μ := rfl

@[simp]
theorem localInfiniteFourierTransform_zero (μ : Measure w.Completion) (f : w.Completion → ℂ) :
    localInfiniteFourierTransform w μ f 0 = ∫ x, f x ∂μ := by simp [localInfiniteFourierTransform]

/-- The inverse local additive Fourier transform at an infinite place $w$ of $F$:
$(\mathcal{F}_w^{-1} f)(z) = \int_{F_w} f(y)\,\psi_w(-yz)\,d\mu(y)$. -/
noncomputable def localInfiniteFourierInvTransform (μ : Measure w.Completion)
    (f : w.Completion → ℂ) (z : w.Completion) : ℂ :=
  ∫ y, f y * localInfiniteStdAddChar w (-(y * z)) ∂μ

/-- Definitional formula for `localInfiniteFourierInvTransform`. -/
theorem localInfiniteFourierInvTransform_def (μ : Measure w.Completion)
    (f : w.Completion → ℂ) (z : w.Completion) :
    localInfiniteFourierInvTransform w μ f z =
      ∫ y, f y * localInfiniteStdAddChar w (-(y * z)) ∂μ := rfl

/-- The inverse local Fourier transform at an infinite place equals the forward transform evaluated
at the negated frequency. -/
theorem localInfiniteFourierInvTransform_eq_neg (μ : Measure w.Completion)
    (f : w.Completion → ℂ) (z : w.Completion) :
    localInfiniteFourierInvTransform w μ f z = localInfiniteFourierTransform w μ f (-z) := by
  simp_rw [localInfiniteFourierInvTransform_def, localInfiniteFourierTransform_def, mul_neg]
end InfiniteTransform

section InfiniteHelpers
private lemma secondCountableTopology_infiniteCompletion (w : InfinitePlace F) :
    SecondCountableTopology w.Completion :=
  (isometry_extensionEmbedding w).isClosedEmbedding.secondCountableTopology

private lemma norm_isometryEquivReal_symm {w : InfinitePlace F} (hw : w.IsReal) (u : ℝ) :
    ‖(isometryEquivRealOfIsReal hw).symm u‖ = ‖u‖ :=
  (isometryEquivRealOfIsReal hw).symm.isometry.norm_map_of_map_zero
    (map_zero (ringEquivRealOfIsReal hw).symm) u

private lemma norm_isometryEquivReal {w : InfinitePlace F} (hw : w.IsReal) (x : w.Completion) :
    ‖isometryEquivRealOfIsReal hw x‖ = ‖x‖ :=
  (isometryEquivRealOfIsReal hw).isometry.norm_map_of_map_zero
    (map_zero (ringEquivRealOfIsReal hw)) x

private lemma norm_isometryEquivComplex_symm {w : InfinitePlace F} (hw : w.IsComplex) (u : ℂ) :
    ‖(isometryEquivComplexOfIsComplex hw).symm u‖ = ‖u‖ :=
  (isometryEquivComplexOfIsComplex hw).symm.isometry.norm_map_of_map_zero
    (map_zero (ringEquivComplexOfIsComplex hw).symm) u

private lemma norm_isometryEquivComplex {w : InfinitePlace F} (hw : w.IsComplex)
    (x : w.Completion) : ‖isometryEquivComplexOfIsComplex hw x‖ = ‖x‖ :=
  (isometryEquivComplexOfIsComplex hw).isometry.norm_map_of_map_zero
    (map_zero (ringEquivComplexOfIsComplex hw)) x

private lemma localInfiniteTamagawaMeasure_eq_map_symm_real {w : InfinitePlace F} (hw : w.IsReal)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion] :
    localInfiniteTamagawaMeasure w =
      (volume : Measure ℝ).map (isometryEquivRealOfIsReal hw).toHomeomorph.toMeasurableEquiv.symm :=
  (localInfiniteTamagawaMeasure_of_isReal hw).trans
    (MeasurableEquiv.map_symm (isometryEquivRealOfIsReal hw).toHomeomorph.toMeasurableEquiv).symm

private lemma localInfiniteTamagawaMeasure_eq_smul_map_symm_complex {w : InfinitePlace F}
    (hw : w.IsComplex) [MeasurableSpace w.Completion] [BorelSpace w.Completion] :
    localInfiniteTamagawaMeasure w =
      (2 : ℝ≥0∞) • (volume : Measure ℂ).map
        (isometryEquivComplexOfIsComplex hw).toHomeomorph.toMeasurableEquiv.symm := by
  rw [localInfiniteTamagawaMeasure_of_isComplex hw]
  exact congrArg ((2 : ℝ≥0∞) • ·)
    (MeasurableEquiv.map_symm
      (isometryEquivComplexOfIsComplex hw).toHomeomorph.toMeasurableEquiv).symm

private lemma integral_localInfiniteTamagawa_of_isReal {w : InfinitePlace F} (hw : w.IsReal)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : w.Completion → E) :
    ∫ x, h x ∂(localInfiniteTamagawaMeasure w) =
      ∫ u : ℝ, h ((isometryEquivRealOfIsReal hw).symm u) := by
  rw [localInfiniteTamagawaMeasure_eq_map_symm_real hw,
    (isometryEquivRealOfIsReal hw).toHomeomorph.toMeasurableEquiv.symm.measurableEmbedding
      |>.integral_map]; rfl

private lemma integrable_localInfiniteTamagawa_iff_of_isReal {w : InfinitePlace F} (hw : w.IsReal)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion]
    {E : Type*} [NormedAddCommGroup E] (h : w.Completion → E) :
    Integrable h (localInfiniteTamagawaMeasure w) ↔
      Integrable (h ∘ (isometryEquivRealOfIsReal hw).symm) := by
  rw [localInfiniteTamagawaMeasure_eq_map_symm_real hw,
    (isometryEquivRealOfIsReal hw).toHomeomorph.toMeasurableEquiv.symm.measurableEmbedding
      |>.integrable_map_iff]; rfl

private lemma integral_localInfiniteTamagawa_of_isComplex {w : InfinitePlace F} (hw : w.IsComplex)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : w.Completion → E) :
    ∫ x, h x ∂(localInfiniteTamagawaMeasure w) =
      (2 : ℝ) • ∫ u : ℂ, h ((isometryEquivComplexOfIsComplex hw).symm u) := by
  rw [localInfiniteTamagawaMeasure_eq_smul_map_symm_complex hw, integral_smul_measure,
    ENNReal.toReal_ofNat,
    (isometryEquivComplexOfIsComplex hw).toHomeomorph.toMeasurableEquiv.symm.measurableEmbedding
      |>.integral_map]; rfl

private lemma integrable_localInfiniteTamagawa_iff_of_isComplex {w : InfinitePlace F}
    (hw : w.IsComplex) [MeasurableSpace w.Completion] [BorelSpace w.Completion]
    {E : Type*} [NormedAddCommGroup E] (h : w.Completion → E) :
    Integrable h (localInfiniteTamagawaMeasure w) ↔
      Integrable (h ∘ (isometryEquivComplexOfIsComplex hw).symm) := by
  rw [localInfiniteTamagawaMeasure_eq_smul_map_symm_complex hw,
    integrable_smul_measure (by norm_num) (by norm_num),
    (isometryEquivComplexOfIsComplex hw).toHomeomorph.toMeasurableEquiv.symm.measurableEmbedding
      |>.integrable_map_iff]; rfl

private lemma integral_comp_two_mul_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℂ → E) : ∫ u : ℂ, h (2 * conj u) = (4 : ℝ)⁻¹ • ∫ v : ℂ, h v := by
  rw [show (fun u : ℂ ↦ h (2 * conj u)) = fun u ↦ h ((2 : ℝ) • Complex.conjLIE u) from
      funext fun u ↦ by simp [Complex.real_smul],
    Complex.conjLIE.measurePreserving.integral_comp
      Complex.conjLIE.toHomeomorph.measurableEmbedding (fun v : ℂ ↦ h ((2 : ℝ) • v)),
    Measure.integral_comp_smul (volume : Measure ℂ) h (2 : ℝ), Complex.finrank_real_complex]
  norm_num

private lemma integrable_comp_two_mul_conj_iff {E : Type*} [NormedAddCommGroup E] (h : ℂ → E) :
    Integrable (fun u : ℂ ↦ h (2 * conj u)) ↔ Integrable h := by
  rw [show (fun u : ℂ ↦ h (2 * conj u)) = (fun v : ℂ ↦ h ((2 : ℝ) • v)) ∘ Complex.conjLIE from
      funext fun u ↦ by simp [Complex.real_smul],
    Complex.conjLIE.measurePreserving.integrable_comp_emb
      Complex.conjLIE.toHomeomorph.measurableEmbedding]
  let s : ℂ ≃ᵐ ℂ := (Homeomorph.smul (Units.mk0 (2 : ℝ) (by norm_num))).toMeasurableEquiv
  have hiff := s.measurableEmbedding.integrable_map_iff (g := h) (μ := (volume : Measure ℂ))
  have hmap : Measure.map s (volume : Measure ℂ) =
      ENNReal.ofReal |(2 ^ Module.finrank ℝ ℂ : ℝ)⁻¹| • (volume : Measure ℂ) :=
    Measure.map_addHaar_smul (volume : Measure ℂ) (by norm_num : (2 : ℝ) ≠ 0)
  rw [hmap, integrable_smul_measure (by rw [Complex.finrank_real_complex]; norm_num)
      ENNReal.ofReal_ne_top] at hiff
  exact hiff.symm
end InfiniteHelpers

/-! #### Real and Complex Infinite Places -/

section RealAndComplexPlaces
variable {w : InfinitePlace F}

/-- At a real infinite place $w$, `localInfiniteFourierTransform` under
`localInfiniteTamagawaMeasure w` agrees with the Euclidean Fourier transform on $\mathbb{R}$ via
`isometryEquivRealOfIsReal`. -/
theorem localInfiniteFourierTransform_eq_fourier_of_isReal (hw : w.IsReal)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion]
    (f : w.Completion → ℂ) (y : w.Completion) :
    localInfiniteFourierTransform w (localInfiniteTamagawaMeasure w) f y =
      𝓕 (f ∘ (isometryEquivRealOfIsReal hw).symm) (isometryEquivRealOfIsReal hw y) := by
  let e := isometryEquivRealOfIsReal hw; let er := ringEquivRealOfIsReal hw
  rw [localInfiniteFourierTransform_def, integral_localInfiniteTamagawa_of_isReal hw,
    Real.fourier_real_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only [Function.comp_apply]
  have hmul : extensionEmbeddingOfIsReal hw (e.symm u * y) = u * e y := by
    change er (er.symm u * y) = u * er y; rw [map_mul, er.apply_symm_apply]
  rw [localInfiniteStdAddChar_apply_of_isReal hw, hmul, Circle.smul_def, smul_eq_mul, mul_comm]

/-- **Real-place Fourier inversion:** if $f$ and its local Fourier transform are integrable with
respect to `localInfiniteTamagawaMeasure w` and $f$ is continuous at $z$, then
$\mathcal{F}_w^{-1}(\mathcal{F}_w f)(z) = f(z)$. -/
theorem localInfiniteFourierTransform_inversion_of_isReal (hw : w.IsReal)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion]
    {f : w.Completion → ℂ} {z : w.Completion}
    (hf : Integrable f (localInfiniteTamagawaMeasure w))
    (hFf : Integrable (localInfiniteFourierTransform w (localInfiniteTamagawaMeasure w) f)
      (localInfiniteTamagawaMeasure w))
    (hcont : ContinuousAt f z) :
    localInfiniteFourierInvTransform w (localInfiniteTamagawaMeasure w)
      (localInfiniteFourierTransform w (localInfiniteTamagawaMeasure w) f) z = f z := by
  let e := isometryEquivRealOfIsReal hw
  have hf' : Integrable (f ∘ e.symm) := (integrable_localInfiniteTamagawa_iff_of_isReal hw f).mp hf
  have hF_comp : (localInfiniteFourierTransform w (localInfiniteTamagawaMeasure w) f) ∘ e.symm =
      𝓕 (f ∘ e.symm) := funext fun u ↦ by
    rw [Function.comp_apply, localInfiniteFourierTransform_eq_fourier_of_isReal hw,
      e.apply_symm_apply]
  have hFf' : Integrable (𝓕 (f ∘ e.symm)) :=
    hF_comp ▸ (integrable_localInfiniteTamagawa_iff_of_isReal hw _).mp hFf
  have hcont' : ContinuousAt (f ∘ e.symm) (e z) :=
    (show ContinuousAt f (e.symm (e z)) by rwa [e.symm_apply_apply]).comp
      e.symm.continuous.continuousAt
  rw [localInfiniteFourierInvTransform_eq_neg,
    localInfiniteFourierTransform_eq_fourier_of_isReal hw, hF_comp,
    show e (-z) = -(e z) from map_neg (ringEquivRealOfIsReal hw) z,
    ← Real.fourierInv_eq_fourier_neg, hf'.fourierInv_fourier_eq hFf' hcont',
    Function.comp_apply, e.symm_apply_apply]

/-- **Real-place Plancherel identity:** for every Schwartz function $g \in \mathcal{S}(\mathbb{R},
\mathbb{C})$ transported along `isometryEquivRealOfIsReal hw`, the local Fourier transform is an
$L^2$-isometry for `localInfiniteTamagawaMeasure w`. -/
theorem localInfiniteFourierTransform_plancherel_of_isReal (hw : w.IsReal)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion] (g : 𝓢(ℝ, ℂ)) :
    let f : w.Completion → ℂ := fun x ↦ g (isometryEquivRealOfIsReal hw x)
    ∫ y, ‖localInfiniteFourierTransform w (localInfiniteTamagawaMeasure w) f y‖ ^ 2
        ∂(localInfiniteTamagawaMeasure w) =
      ∫ x, ‖f x‖ ^ 2 ∂(localInfiniteTamagawaMeasure w) := by
  intro f
  have hfg : f ∘ (isometryEquivRealOfIsReal hw).symm = (g : ℝ → ℂ) :=
    funext fun u ↦ by dsimp only [f, Function.comp_apply]; rw [IsometryEquiv.apply_symm_apply]
  rw [integral_localInfiniteTamagawa_of_isReal hw, integral_localInfiniteTamagawa_of_isReal hw]
  simp_rw [localInfiniteFourierTransform_eq_fourier_of_isReal hw, hfg,
    IsometryEquiv.apply_symm_apply]
  rw [show (fun u : ℝ ↦ ‖f ((isometryEquivRealOfIsReal hw).symm u)‖ ^ 2) = fun u ↦ ‖g u‖ ^ 2 from
    funext fun u ↦ by dsimp only [f]; rw [IsometryEquiv.apply_symm_apply]]
  exact SchwartzMap.integral_norm_sq_fourier g

/-- At a complex infinite place $w$, `localInfiniteFourierTransform` under
`localInfiniteTamagawaMeasure w` equals twice the Euclidean Fourier transform on $\mathbb{C}$
evaluated at $2 \overline{e(y)}$. -/
theorem localInfiniteFourierTransform_eq_fourier_of_isComplex (hw : w.IsComplex)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion]
    (f : w.Completion → ℂ) (y : w.Completion) :
    localInfiniteFourierTransform w (localInfiniteTamagawaMeasure w) f y =
      2 * 𝓕 (f ∘ (isometryEquivComplexOfIsComplex hw).symm)
        (2 * conj (isometryEquivComplexOfIsComplex hw y)) := by
  let e := isometryEquivComplexOfIsComplex hw; let ec := ringEquivComplexOfIsComplex hw
  rw [localInfiniteFourierTransform_def, integral_localInfiniteTamagawa_of_isComplex hw,
    Complex.real_smul, Complex.ofReal_ofNat, Real.fourier_eq]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only [Function.comp_apply]
  have hmul : extensionEmbedding w (e.symm u * y) = u * e y := by
    change ec (ec.symm u * y) = u * ec y; rw [map_mul, ec.apply_symm_apply]
  have hinner : -2 * (u * e y).re = -⟪u, 2 * conj (e y)⟫ := by
    rw [Complex.inner, show 2 * conj (e y) * conj u = 2 * conj (u * e y) by rw [map_mul]; ring]
    simp [Complex.conj_re]
  rw [localInfiniteStdAddChar_apply_of_isComplex hw, hmul, hinner, Circle.smul_def, smul_eq_mul,
    mul_comm]

/-- **Complex-place Fourier inversion:** if $f$ and its local Fourier transform are integrable with
respect to `localInfiniteTamagawaMeasure w` and $f$ is continuous at $z$, then
$\mathcal{F}_w^{-1}(\mathcal{F}_w f)(z) = f(z)$. -/
theorem localInfiniteFourierTransform_inversion_of_isComplex (hw : w.IsComplex)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion]
    {f : w.Completion → ℂ} {z : w.Completion}
    (hf : Integrable f (localInfiniteTamagawaMeasure w))
    (hFf : Integrable (localInfiniteFourierTransform w (localInfiniteTamagawaMeasure w) f)
      (localInfiniteTamagawaMeasure w))
    (hcont : ContinuousAt f z) :
    localInfiniteFourierInvTransform w (localInfiniteTamagawaMeasure w)
      (localInfiniteFourierTransform w (localInfiniteTamagawaMeasure w) f) z = f z := by
  let e := isometryEquivComplexOfIsComplex hw; let g : ℂ → ℂ := f ∘ e.symm
  have hf' : Integrable g := (integrable_localInfiniteTamagawa_iff_of_isComplex hw f).mp hf
  have hF_comp : (localInfiniteFourierTransform w (localInfiniteTamagawaMeasure w) f) ∘ e.symm =
      fun u ↦ (2 : ℂ) * 𝓕 g (2 * conj u) := funext fun u ↦ by
    rw [Function.comp_apply, localInfiniteFourierTransform_eq_fourier_of_isComplex hw,
      e.apply_symm_apply]
  have hFf' : Integrable (𝓕 g) := (integrable_comp_two_mul_conj_iff (𝓕 g)).mp <|
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0)) _).mp
      (hF_comp ▸ (integrable_localInfiniteTamagawa_iff_of_isComplex hw _).mp hFf)
  have hcont' : ContinuousAt g (e z) :=
    (show ContinuousAt f (e.symm (e z)) by rwa [e.symm_apply_apply]).comp
      e.symm.continuous.continuousAt
  rw [localInfiniteFourierInvTransform_eq_neg,
    localInfiniteFourierTransform_eq_fourier_of_isComplex hw, hF_comp,
    show e (-z) = -(e z) from map_neg (ringEquivComplexOfIsComplex hw) z,
    map_neg, mul_neg, Real.fourier_eq]
  have hpt (u : ℂ) : 𝐞 (-⟪u, -(2 * conj (e z))⟫) • ((2 : ℂ) * 𝓕 g (2 * conj u)) =
      (2 : ℂ) * (𝐞 ⟪2 * conj u, e z⟫ • 𝓕 g (2 * conj u)) := by
    have hinner : -⟪u, -(2 * conj (e z))⟫ = ⟪2 * conj u, e z⟫ := by
      rw [inner_neg_right, neg_neg, Complex.inner, Complex.inner,
        show e z * conj (2 * conj u) = 2 * (u * e z) by
          rw [map_mul, Complex.conj_ofNat, starRingEnd_self_apply]; ring,
        show 2 * conj (e z) * conj u = 2 * conj (u * e z) by rw [map_mul]; ring]
      simp [Complex.conj_re]
    rw [hinner, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]; ring
  simp_rw [hpt, integral_const_mul,
    integral_comp_two_mul_conj (fun v : ℂ ↦ 𝐞 ⟪v, e z⟫ • 𝓕 g v),
    ← Real.fourierInv_eq, hf'.fourierInv_fourier_eq hFf' hcont', Complex.real_smul]
  rw [show (2 : ℂ) * ((2 : ℂ) * (((4 : ℝ)⁻¹ : ℝ) * g (e z))) = g (e z) by push_cast; ring]
  dsimp only [g, Function.comp_apply]; rw [e.symm_apply_apply]

/-- **Complex-place Plancherel identity:** for every Schwartz function
$g \in \mathcal{S}(\mathbb{C}, \mathbb{C})$ transported along `isometryEquivComplexOfIsComplex hw`,
the local Fourier transform is an $L^2$-isometry for `localInfiniteTamagawaMeasure w`. -/
theorem localInfiniteFourierTransform_plancherel_of_isComplex (hw : w.IsComplex)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion] (g : 𝓢(ℂ, ℂ)) :
    let f : w.Completion → ℂ := fun x ↦ g (isometryEquivComplexOfIsComplex hw x)
    ∫ y, ‖localInfiniteFourierTransform w (localInfiniteTamagawaMeasure w) f y‖ ^ 2
        ∂(localInfiniteTamagawaMeasure w) =
      ∫ x, ‖f x‖ ^ 2 ∂(localInfiniteTamagawaMeasure w) := by
  intro f
  have hfg : f ∘ (isometryEquivComplexOfIsComplex hw).symm = (g : ℂ → ℂ) :=
    funext fun u ↦ by dsimp only [f, Function.comp_apply]; rw [IsometryEquiv.apply_symm_apply]
  rw [integral_localInfiniteTamagawa_of_isComplex hw,
    integral_localInfiniteTamagawa_of_isComplex hw]
  simp_rw [localInfiniteFourierTransform_eq_fourier_of_isComplex hw, hfg,
    IsometryEquiv.apply_symm_apply, norm_mul, Complex.norm_ofNat, mul_pow, integral_const_mul,
    integral_comp_two_mul_conj (fun v : ℂ ↦ ‖𝓕 (g : ℂ → ℂ) v‖ ^ 2), smul_eq_mul]
  rw [show (fun u : ℂ ↦ ‖f ((isometryEquivComplexOfIsComplex hw).symm u)‖ ^ 2) =
      fun u ↦ ‖g u‖ ^ 2 from funext fun u ↦ by dsimp only [f]; rw [IsometryEquiv.apply_symm_apply],
    show (∫ v : ℂ, ‖𝓕 (g : ℂ → ℂ) v‖ ^ 2) = ∫ v : ℂ, ‖g v‖ ^ 2 from
      SchwartzMap.integral_norm_sq_fourier g]
  ring
end RealAndComplexPlaces

/-! #### Unified Archimedean Inversion, Self-Dual Gaussian, and Uniqueness -/

/-- The canonical self-dual Gaussian $x \mapsto \exp(-\pi\,\mathrm{mult}(w)\,\lVert x \rVert^2)$
on the completion $F_w$ at an infinite place $w$. -/
noncomputable def localInfiniteGaussian (w : InfinitePlace F) (x : w.Completion) : ℂ :=
  Complex.exp (-(Real.pi * (w.mult : ℝ) * ‖x‖ ^ 2 : ℝ))

/-- Definitional formula for `localInfiniteGaussian`. -/
theorem localInfiniteGaussian_def (w : InfinitePlace F) (x : w.Completion) :
    localInfiniteGaussian w x = Complex.exp (-(Real.pi * (w.mult : ℝ) * ‖x‖ ^ 2 : ℝ)) := rfl

@[simp]
theorem localInfiniteGaussian_zero (w : InfinitePlace F) :
    localInfiniteGaussian w 0 = 1 := by simp [localInfiniteGaussian]

/-- The self-dual Gaussian `localInfiniteGaussian w` is continuous. -/
@[continuity, fun_prop]
theorem continuous_localInfiniteGaussian (w : InfinitePlace F) :
    Continuous (localInfiniteGaussian w) := by
  simp only [show localInfiniteGaussian w =
      fun x ↦ Complex.exp (-(Real.pi * (w.mult : ℝ) * ‖x‖ ^ 2 : ℝ)) from
    funext (localInfiniteGaussian_def w)]
  fun_prop

private lemma localInfiniteGaussian_comp_isReal {w : InfinitePlace F} (hw : w.IsReal) :
    localInfiniteGaussian w ∘ (isometryEquivRealOfIsReal hw).symm =
      fun u : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (‖u‖ : ℂ) ^ 2) := funext fun u ↦ by
  simp only [Function.comp_apply, localInfiniteGaussian, hw.mult_eq_one,
    norm_isometryEquivReal_symm hw u]; congr 1; push_cast; ring

private lemma localInfiniteGaussian_comp_isComplex {w : InfinitePlace F} (hw : w.IsComplex) :
    localInfiniteGaussian w ∘ (isometryEquivComplexOfIsComplex hw).symm =
      fun u : ℂ ↦ Complex.exp (-(2 * Real.pi : ℂ) * (‖u‖ : ℂ) ^ 2) := funext fun u ↦ by
  simp only [Function.comp_apply, localInfiniteGaussian, hw.mult_eq_two,
    norm_isometryEquivComplex_symm hw u]; congr 1; push_cast; ring

private lemma localInfiniteFourierTransform_smul_nnreal (w : InfinitePlace F)
    [MeasurableSpace w.Completion] (c : ℝ≥0) (ν : Measure w.Completion)
    (f : w.Completion → ℂ) (y : w.Completion) :
    localInfiniteFourierTransform w (c • ν) f y =
      (c : ℂ) * localInfiniteFourierTransform w ν f y := by
  rw [localInfiniteFourierTransform_def, localInfiniteFourierTransform_def,
    integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

section UnifiedInfinite
variable (w : InfinitePlace F) [MeasurableSpace w.Completion] [BorelSpace w.Completion]

/-- **Archimedean local Fourier inversion:** at any infinite place $w$ (real or complex), if $f$
and its local Fourier transform are integrable with respect to `localInfiniteTamagawaMeasure w`
and $f$ is continuous at $z$, then $\mathcal{F}_w^{-1}(\mathcal{F}_w f)(z) = f(z)$. -/
theorem localInfiniteFourierTransform_inversion {f : w.Completion → ℂ} {z : w.Completion}
    (hf : Integrable f (localInfiniteTamagawaMeasure w))
    (hFf : Integrable (localInfiniteFourierTransform w (localInfiniteTamagawaMeasure w) f)
      (localInfiniteTamagawaMeasure w))
    (hcont : ContinuousAt f z) :
    localInfiniteFourierInvTransform w (localInfiniteTamagawaMeasure w)
      (localInfiniteFourierTransform w (localInfiniteTamagawaMeasure w) f) z = f z := by
  by_cases hw : w.IsReal
  · exact localInfiniteFourierTransform_inversion_of_isReal hw hf hFf hcont
  · exact localInfiniteFourierTransform_inversion_of_isComplex
      (InfinitePlace.not_isReal_iff_isComplex.mp hw) hf hFf hcont

/-- The self-dual Gaussian `localInfiniteGaussian w` is integrable with respect to
`localInfiniteTamagawaMeasure w`. -/
theorem integrable_localInfiniteGaussian :
    Integrable (localInfiniteGaussian w) (localInfiniteTamagawaMeasure w) := by
  by_cases hw : w.IsReal
  · rw [integrable_localInfiniteTamagawa_iff_of_isReal hw, localInfiniteGaussian_comp_isReal hw]
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (by simpa using Real.pi_pos) (0 : ℂ) (0 : ℝ)
  · have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [integrable_localInfiniteTamagawa_iff_of_isComplex hwc,
      localInfiniteGaussian_comp_isComplex hwc]
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (by simpa [Complex.mul_re] using mul_pos two_pos Real.pi_pos) (0 : ℂ) (0 : ℂ)

/-- **Self-duality of the Archimedean Gaussian:** `localInfiniteGaussian w` is fixed by the
local Fourier transform under `localInfiniteTamagawaMeasure w`. -/
theorem localInfiniteFourierTransform_localInfiniteGaussian :
    localInfiniteFourierTransform w (localInfiniteTamagawaMeasure w) (localInfiniteGaussian w) =
      localInfiniteGaussian w := by
  ext y; have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hw : w.IsReal
  · rw [localInfiniteFourierTransform_eq_fourier_of_isReal hw,
      localInfiniteGaussian_comp_isReal hw,
      fourier_gaussian_innerProductSpace (by simpa using Real.pi_pos),
      div_self hpi, Complex.one_cpow, one_mul, norm_isometryEquivReal hw y]
    simp only [localInfiniteGaussian, hw.mult_eq_one]; congr 1; push_cast; field_simp [hpi]
  · have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [localInfiniteFourierTransform_eq_fourier_of_isComplex hwc,
      localInfiniteGaussian_comp_isComplex hwc,
      fourier_gaussian_innerProductSpace
        (by simpa [Complex.mul_re] using mul_pos two_pos Real.pi_pos),
      Complex.finrank_real_complex]
    have hcoeff : (2 : ℂ) * ((Real.pi : ℂ) / (2 * Real.pi : ℂ)) ^ (((2 : ℕ) : ℂ) / 2) = 1 := by
      rw [show ((2 : ℕ) : ℂ) / 2 = 1 by norm_num, Complex.cpow_one]; field_simp [hpi]
    rw [← mul_assoc, hcoeff, one_mul]
    simp only [localInfiniteGaussian, hwc.mult_eq_two, norm_mul, Complex.norm_ofNat,
      Complex.norm_conj, norm_isometryEquivComplex hwc y]
    congr 1; push_cast; field_simp [hpi]

private lemma integral_norm_sq_localInfiniteGaussian_pos :
    0 < ∫ x, ‖localInfiniteGaussian w x‖ ^ 2 ∂(localInfiniteTamagawaMeasure w) := by
  by_cases hw : w.IsReal
  · rw [integral_localInfiniteTamagawa_of_isReal hw]
    simp_rw [show ∀ u : ℝ,
        ‖localInfiniteGaussian w ((isometryEquivRealOfIsReal hw).symm u)‖ ^ 2 =
          Real.exp (-(2 * Real.pi) * ‖u‖ ^ 2) from fun u ↦ by
      rw [localInfiniteGaussian, ← Complex.ofReal_neg, Complex.norm_exp_ofReal,
        ← Real.exp_nat_mul, hw.mult_eq_one, norm_isometryEquivReal_symm hw u]
      congr 1; push_cast; ring]
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (mul_pos two_pos Real.pi_pos)]; positivity
  · have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [integral_localInfiniteTamagawa_of_isComplex hwc, smul_eq_mul]
    simp_rw [show ∀ u : ℂ,
        ‖localInfiniteGaussian w ((isometryEquivComplexOfIsComplex hwc).symm u)‖ ^ 2 =
          Real.exp (-(4 * Real.pi) * ‖u‖ ^ 2) from fun u ↦ by
      rw [localInfiniteGaussian, ← Complex.ofReal_neg, Complex.norm_exp_ofReal,
        ← Real.exp_nat_mul, hwc.mult_eq_two, norm_isometryEquivComplex_symm hwc u]
      congr 1; push_cast; ring]
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (mul_pos (by norm_num) Real.pi_pos)]
    positivity

private lemma eq_of_addHaarScalarFactor_sq_eq_one
    (μ : Measure w.Completion) [μ.IsAddHaarMeasure]
    (hsq : ((addHaarScalarFactor μ (localInfiniteTamagawaMeasure w) : ℝ≥0) : ℝ) ^ 2 = 1) :
    μ = localInfiniteTamagawaMeasure w := by
  have _ : SecondCountableTopology w.Completion := secondCountableTopology_infiniteCompletion w
  set c : ℝ≥0 := addHaarScalarFactor μ (localInfiniteTamagawaMeasure w)
  have hc_one : c = 1 := by
    apply NNReal.eq; rw [NNReal.coe_one]
    nlinarith [NNReal.coe_pos.mpr
      (addHaarScalarFactor_pos_of_isAddHaarMeasure μ (localInfiniteTamagawaMeasure w)), hsq]
  rw [isAddLeftInvariant_eq_smul_of_regular μ (localInfiniteTamagawaMeasure w),
    show μ.addHaarScalarFactor (localInfiniteTamagawaMeasure w) = c from rfl, hc_one, one_smul]

/-- **Uniqueness via Fourier inversion (Archimedean):** an additive Haar measure on $F_w$
satisfying Fourier inversion on `localInfiniteGaussian w` equals
`localInfiniteTamagawaMeasure w`. -/
theorem eq_localInfiniteTamagawaMeasure_of_fourier_inversion
    (μ : Measure w.Completion) [μ.IsAddHaarMeasure]
    (hinv : ∀ z, localInfiniteFourierInvTransform w μ
      (localInfiniteFourierTransform w μ (localInfiniteGaussian w)) z =
      localInfiniteGaussian w z) :
    μ = localInfiniteTamagawaMeasure w := by
  have _ : SecondCountableTopology w.Completion := secondCountableTopology_infiniteCompletion w
  set c : ℝ≥0 := addHaarScalarFactor μ (localInfiniteTamagawaMeasure w)
  have h0 := hinv 0
  rw [isAddLeftInvariant_eq_smul_of_regular μ (localInfiniteTamagawaMeasure w),
    show μ.addHaarScalarFactor (localInfiniteTamagawaMeasure w) = c from rfl] at h0
  have hft : localInfiniteFourierTransform w (c • localInfiniteTamagawaMeasure w)
        (localInfiniteGaussian w) = fun y ↦ (c : ℂ) * localInfiniteGaussian w y :=
    funext fun y ↦ by
      rw [localInfiniteFourierTransform_smul_nnreal,
        localInfiniteFourierTransform_localInfiniteGaussian w]
  rw [hft, localInfiniteFourierInvTransform_eq_neg, neg_zero,
    localInfiniteFourierTransform_smul_nnreal, localInfiniteFourierTransform_zero,
    integral_const_mul,
    ← localInfiniteFourierTransform_zero w (localInfiniteTamagawaMeasure w)
      (localInfiniteGaussian w),
    localInfiniteFourierTransform_localInfiniteGaussian w, localInfiniteGaussian_zero,
    mul_one] at h0
  exact eq_of_addHaarScalarFactor_sq_eq_one w μ
    (Complex.ofReal_injective (by push_cast; linear_combination h0))

/-- **Uniqueness via Plancherel (Archimedean):** an additive Haar measure on $F_w$ satisfying the
Plancherel identity on `localInfiniteGaussian w` equals `localInfiniteTamagawaMeasure w`. -/
theorem eq_localInfiniteTamagawaMeasure_of_plancherel
    (μ : Measure w.Completion) [μ.IsAddHaarMeasure]
    (hplanch : ∫ y, ‖localInfiniteFourierTransform w μ (localInfiniteGaussian w) y‖ ^ 2 ∂μ =
      ∫ x, ‖localInfiniteGaussian w x‖ ^ 2 ∂μ) :
    μ = localInfiniteTamagawaMeasure w := by
  have _ : SecondCountableTopology w.Completion := secondCountableTopology_infiniteCompletion w
  set c : ℝ≥0 := addHaarScalarFactor μ (localInfiniteTamagawaMeasure w)
  have hc_pos : 0 < c := addHaarScalarFactor_pos_of_isAddHaarMeasure μ _
  rw [isAddLeftInvariant_eq_smul_of_regular μ (localInfiniteTamagawaMeasure w),
    show μ.addHaarScalarFactor (localInfiniteTamagawaMeasure w) = c from rfl] at hplanch
  simp_rw [localInfiniteFourierTransform_smul_nnreal,
    localInfiniteFourierTransform_localInfiniteGaussian w, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (NNReal.coe_nonneg c), mul_pow, integral_smul_nnreal_measure,
    NNReal.smul_def, smul_eq_mul, integral_const_mul] at hplanch
  have hfac : (c : ℝ) * (∫ x, ‖localInfiniteGaussian w x‖ ^ 2 ∂(localInfiniteTamagawaMeasure w)) *
      ((c : ℝ) ^ 2 - 1) = 0 := by linear_combination hplanch
  exact eq_of_addHaarScalarFactor_sq_eq_one w μ <|
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
      (mul_pos (NNReal.coe_pos.mpr hc_pos) (integral_norm_sq_localInfiniteGaussian_pos w)).ne')

end UnifiedInfinite
end ArchimedeanSelfDuality

end NumberField.AdelicTamagawa
