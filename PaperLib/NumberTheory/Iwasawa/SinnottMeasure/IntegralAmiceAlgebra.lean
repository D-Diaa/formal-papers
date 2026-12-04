module

public import Mathlib.NumberTheory.Padics.Measure.AmiceTransform
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.NumberTheory.Padics.Measure.IntegralUnitBall
public import TauCeti.NumberTheory.Padics.Measure.MahlerDuality
public import TauCeti.NumberTheory.Padics.Measure.Moments

/-!
# The Integral Mahler–Amice Isomorphism and Additive Convolution Algebra

Let `p` be a prime number and let `O` be a complete ultrametric normed commutative `ℤ_[p]`-algebra
with contractive scalar action satisfying `∀ a : O, ‖a‖ ≤ 1` (covering `ℤ_[p]`, `𝓞_ℂ_[p]`, and the
valuation subring of any complete ultrametric normed extension of `ℚ_[p]`). Following S. Lang,
*Cyclotomic Fields I and II*, Ch. 4, §1–§2, and W. Sinnott, *Invent. Math.* 75 (1984), 273–282, §1,
every formal power series `F ∈ O⟦X⟧` defines a continuous `O`-linear measure on `ℤ_[p]` via Mahler
expansion `f ↦ ∑' n, Δ^n f(0) * F.coeff n` with operator bound `≤ 1`, inverting `amiceTransform`.

## Main declarations

* `Iwasawa.IntegralAmice.mahlerSeriesMeasure`, `Iwasawa.IntegralAmice.mahlerMeasureEquiv`:
  inverse Mahler–Amice series functional and `O`-linear isomorphism `D(ℤ_[p], O) ≃ₗ[O] O⟦X⟧`, with
  `summable_mahlerEquiv_mul_coeff`, `mahlerSeriesMeasure_apply`, `hasSum_mahlerSeriesMeasure`,
  `norm_mahlerSeriesMeasure_apply_le`, `norm_measure_apply_le`,
  `amiceTransform_mahlerSeriesMeasure`, `mahlerSeriesMeasure_amiceTransform`,
  `mahlerMeasureEquiv_apply`, `mahlerMeasureEquiv_symm_eq`, `mahlerMeasureEquiv_symm_apply`, and
  `coeff_mahlerMeasureEquiv`.
* `Iwasawa.IntegralAmice.norm_le_one_padicInt`, `norm_le_one_ringOfIntegers_padicComplex`,
  `norm_le_one_valuationSubring`, `padicIntToValuationSubring`, `padicIntMahlerEquiv`,
  `padicIntMahlerEquiv_eq_amiceTransformEquiv`, `cpadicIntMahlerEquiv`,
  `valuationSubringMahlerEquiv`: unit-norm producers and specializations.
* `Iwasawa.IntegralAmice.ofAddMeasureEquiv`, `measureConv`, `mahlerMeasureAlgEquiv`,
  `padicIntMahlerAlgEquiv`, `padicIntMahlerAlgEquiv_toAlgHom`,
  `padicIntMahlerAlgEquiv_toLinearEquiv`, `cpadicIntMahlerAlgEquiv`,
  `valuationSubringMahlerAlgEquiv`: additive convolution and `O`-algebra isomorphisms.
* `Iwasawa.IntegralAmice.amiceTransform_dirac_eq_binomialSeries`, `amiceTransform_dirac_zero`,
  `amiceTransform_dirac_natCast`, `binomialSeries_add`,
  `constantCoeff_amiceTransform_eq_apply_one`, `coeff_one_amiceTransform`,
  `coeff_one_amiceTransform_padicInt`, `constantCoeff_iterate_mahlerDerivation_amiceTransform`,
  `constantCoeff_iterate_mahlerDerivation_amiceTransform_padicInt`,
  `mahlerDerivation_binomialSeries`, `mapScalars`, `map_amiceTransform_of_apply_comp`:
  Dirac binomial, Mahler-derivation moment, and continuous scalar-extension naturality API.
* `Iwasawa.IntegralAmice.dirac_one_ne_dirac_zero_two`, `measureConv_dirac_sub_add_two`,
  `padicIntMahlerEquiv_symm_X_two`, `measureConv_rational_geom_three`,
  `cpadic_measureConv_dirac_sub_add_two`, `cpadic_measureConv_rational_geom_three`,
  `not_forall_norm_le_one_padic`, `invPowPrimeSeries_notMem_range_amiceTransform`,
  `not_surjective_amiceTransform_padic`: concrete witnesses and `ℚ_[p]` sharpness.

## Source correspondence
- W. Sinnott (1984), *On the $\mu$-invariant of the $\Gamma$-transform of a rational function*,
  Invent. Math. 75, 273–282.
- S. Lang (1990), *Cyclotomic Fields I and II*, GTM 121, Springer, Ch. 4.

-/

@[expose] public section

open scoped AbstractMeasure ENNReal NNReal PowerSeries ZeroAtInfty

namespace Iwasawa.IntegralAmice

/-! ### Section 1. Complete Bounded Ultrametric `ℤ_[p]`-Algebras and Mahler–Amice Duality -/

section MahlerDuality
variable {p : ℕ} [Fact p.Prime]
variable {O : Type*} [NormedCommRing O] [Algebra ℤ_[p] O] [IsUltrametricDist O] [CompleteSpace O]
  [IsBoundedSMul ℤ_[p] O]

/-- Unconditional summability of `n ↦ Δ^n f(0) * F.coeff n` when `∀ a : O, ‖a‖ ≤ 1`. -/
theorem summable_mahlerEquiv_mul_coeff (hO : ∀ a : O, ‖a‖ ≤ 1) (F : O⟦X⟧) (f : C(ℤ_[p], O)) :
    Summable fun n ↦ PadicInt.mahlerEquiv O f n * F.coeff n := by
  let b : lp (fun _ : ℕ ↦ O) ∞ := ⟨fun n ↦ F.coeff n, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    exact hO (F.coeff n)⟩⟩
  simpa only [smul_eq_mul] using
    ZeroAtInftyContinuousMap.summable_smul (PadicInt.mahlerEquiv O f) b

/-- Inverse Mahler–Amice functional sending `F : O⟦X⟧` to `f ↦ ∑' n, Δ^n f(0) * F.coeff n`. -/
noncomputable def mahlerSeriesMeasure (hO : ∀ a : O, ‖a‖ ≤ 1) (F : O⟦X⟧) : D(ℤ_[p], O) :=
  AbstractMeasure.toCLMEquiv.symm ((ZeroAtInftyContinuousMap.linearCombination O
    ⟨fun n ↦ F.coeff n, memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩
      exact hO (F.coeff n)⟩⟩).comp
    (PadicInt.mahlerLinearIsometryEquiv O O).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Evaluating `mahlerSeriesMeasure hO F` at `f` yields `∑' n, mahlerEquiv O f n * F.coeff n`. -/
@[simp] theorem mahlerSeriesMeasure_apply (hO : ∀ a : O, ‖a‖ ≤ 1) (F : O⟦X⟧) (f : C(ℤ_[p], O)) :
    mahlerSeriesMeasure (p := p) hO F f = ∑' n, PadicInt.mahlerEquiv O f n * F.coeff n := by
  simp only [mahlerSeriesMeasure, AbstractMeasure.coe_symm_toCLMEquiv,
    ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, PadicInt.coe_mahlerLinearIsometryEquiv,
    ZeroAtInftyContinuousMap.linearCombination_apply, smul_eq_mul]

/-- Unconditional convergence of the Mahler expansion to `mahlerSeriesMeasure hO F f`. -/
theorem hasSum_mahlerSeriesMeasure (hO : ∀ a : O, ‖a‖ ≤ 1) (F : O⟦X⟧) (f : C(ℤ_[p], O)) :
    HasSum (fun n ↦ PadicInt.mahlerEquiv O f n * F.coeff n)
      (mahlerSeriesMeasure (p := p) hO F f) := by
  rw [mahlerSeriesMeasure_apply]
  exact (summable_mahlerEquiv_mul_coeff hO F f).hasSum

/-- Contractive operator bound `‖mahlerSeriesMeasure hO F f‖ ≤ ‖f‖`. -/
theorem norm_mahlerSeriesMeasure_apply_le (hO : ∀ a : O, ‖a‖ ≤ 1) (F : O⟦X⟧) (f : C(ℤ_[p], O)) :
    ‖mahlerSeriesMeasure (p := p) hO F f‖ ≤ ‖f‖ := by
  let b : lp (fun _ : ℕ ↦ O) ∞ := ⟨fun n ↦ F.coeff n, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    exact hO (F.coeff n)⟩⟩
  have hb : ‖b‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun n ↦ hO (F.coeff n)
  have hlin := ZeroAtInftyContinuousMap.norm_linearCombination_apply_le b (PadicInt.mahlerEquiv O f)
  have h1 : ‖mahlerSeriesMeasure (p := p) hO F f‖ ≤ ‖b‖ * ‖PadicInt.mahlerEquiv O f‖ := by
    simpa only [mahlerSeriesMeasure, AbstractMeasure.coe_symm_toCLMEquiv,
      ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, PadicInt.coe_mahlerLinearIsometryEquiv, b] using hlin
  calc ‖mahlerSeriesMeasure (p := p) hO F f‖ ≤ ‖b‖ * ‖PadicInt.mahlerEquiv O f‖ := h1
    _ ≤ 1 * ‖PadicInt.mahlerEquiv O f‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = ‖f‖ := by rw [one_mul, LinearIsometryEquiv.norm_map]

/-- Every `O`-valued measure on `ℤ_[p]` under `hO : ∀ a : O, ‖a‖ ≤ 1` satisfies `‖μ f‖ ≤ ‖f‖`. -/
theorem norm_measure_apply_le (hO : ∀ a : O, ‖a‖ ≤ 1) (μ : D(ℤ_[p], O)) (f : C(ℤ_[p], O)) :
    ‖μ f‖ ≤ ‖f‖ := by
  simpa only [one_mul] using
    AbstractMeasure.norm_apply_le_of_forall_norm_coeff_le μ (fun _ ↦ hO _) f

/-- Taking the Amice transform of `mahlerSeriesMeasure hO F` recovers `F`. -/
@[simp] theorem amiceTransform_mahlerSeriesMeasure (hO : ∀ a : O, ‖a‖ ≤ 1) (F : O⟦X⟧) :
    (mahlerSeriesMeasure (p := p) hO F).amiceTransform = F := by
  ext n
  rw [AbstractMeasure.coeff_amiceTransform]
  have hterm : ((mahler n : C(ℤ_[p], ℤ_[p])) • (1 : C(ℤ_[p], O))) =
      PadicInt.mahlerTerm (1 : O) n := by rw [PadicInt.mahlerTerm_eq_smul, one_smul]
  rw [hterm]
  simp only [mahlerSeriesMeasure, AbstractMeasure.coe_symm_toCLMEquiv,
    ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, PadicInt.coe_mahlerLinearIsometryEquiv,
    PadicInt.mahlerEquiv_mahlerTerm, ZeroAtInftyContinuousMap.linearCombination_single, one_smul]

/-- Reconstructing the measure from `μ.amiceTransform` recovers `μ`. -/
@[simp] theorem mahlerSeriesMeasure_amiceTransform (hO : ∀ a : O, ‖a‖ ≤ 1) (μ : D(ℤ_[p], O)) :
    mahlerSeriesMeasure (p := p) hO μ.amiceTransform = μ := by
  apply AbstractMeasure.injective_amiceTransform
  exact amiceTransform_mahlerSeriesMeasure (p := p) hO μ.amiceTransform

/-- **Mahler–Amice Linear Isomorphism** `D(ℤ_[p], O) ≃ₗ[O] O⟦X⟧` under `hO : ∀ a : O, ‖a‖ ≤ 1`. -/
noncomputable def mahlerMeasureEquiv (hO : ∀ a : O, ‖a‖ ≤ 1) : D(ℤ_[p], O) ≃ₗ[O] O⟦X⟧ where
  __ := AbstractMeasure.amiceTransform
  invFun := mahlerSeriesMeasure (p := p) hO
  left_inv := mahlerSeriesMeasure_amiceTransform (p := p) hO
  right_inv := amiceTransform_mahlerSeriesMeasure (p := p) hO

/-- The forward map of `mahlerMeasureEquiv hO` is `AbstractMeasure.amiceTransform`. -/
@[simp] theorem mahlerMeasureEquiv_apply (hO : ∀ a : O, ‖a‖ ≤ 1) (μ : D(ℤ_[p], O)) :
    mahlerMeasureEquiv hO μ = μ.amiceTransform := (rfl)

/-- The inverse of `mahlerMeasureEquiv hO` is `mahlerSeriesMeasure hO`. -/
theorem mahlerMeasureEquiv_symm_eq (hO : ∀ a : O, ‖a‖ ≤ 1) (F : O⟦X⟧) :
    (mahlerMeasureEquiv (p := p) hO).symm F = mahlerSeriesMeasure (p := p) hO F := (rfl)

/-- Evaluating `(mahlerMeasureEquiv hO).symm F` on `f` computes the Mahler expansion sum. -/
@[simp] theorem mahlerMeasureEquiv_symm_apply (hO : ∀ a : O, ‖a‖ ≤ 1) (F : O⟦X⟧) (f : C(ℤ_[p], O)) :
    (mahlerMeasureEquiv (p := p) hO).symm F f = ∑' n, PadicInt.mahlerEquiv O f n * F.coeff n :=
  mahlerSeriesMeasure_apply (p := p) hO F f

/-- The `n`-th coefficient of `mahlerMeasureEquiv hO μ` is the `n`-th Mahler moment of `μ`. -/
theorem coeff_mahlerMeasureEquiv (hO : ∀ a : O, ‖a‖ ≤ 1) (μ : D(ℤ_[p], O)) (n : ℕ) :
    (mahlerMeasureEquiv hO μ).coeff n = μ ((mahler n : C(ℤ_[p], ℤ_[p])) • (1 : C(ℤ_[p], O))) :=
  AbstractMeasure.coeff_amiceTransform μ n
end MahlerDuality

/-! ### Explicit Unit-Ball Boundedness Producers and Concrete Ring Specializations -/

section ConcreteRings
variable {p : ℕ} [Fact p.Prime]

/-- Unconditional unit-ball bound for `p`-adic integers: `‖a‖ ≤ 1` for all `a : ℤ_[p]`. -/
theorem norm_le_one_padicInt (a : ℤ_[p]) : ‖a‖ ≤ 1 := PadicInt.norm_le_one a

/-- Unconditional unit-ball bound for `𝓞_ℂ_[p]`: `‖a‖ ≤ 1` for all `a : 𝓞_ℂ_[p]`. -/
theorem norm_le_one_ringOfIntegers_padicComplex (a : 𝓞_ℂ_[p]) : ‖a‖ ≤ 1 := by
  change ‖(a : ℂ_[p])‖ ≤ 1
  rw [← PadicComplex.valuation_coe p (a : ℂ_[p])]
  exact_mod_cast (a.2 : Valued.v (a : ℂ_[p]) ≤ 1)

/-- Unconditional unit-ball bound for the valuation subring of any ultrametric normed field `K`. -/
theorem norm_le_one_valuationSubring {K : Type*} [NormedField K] [IsUltrametricDist K]
    (a : (NormedField.valuation : Valuation K ℝ≥0).valuationSubring) : ‖a‖ ≤ 1 := by
  change ‖(a : K)‖ ≤ 1
  exact_mod_cast (a.2 : NormedField.valuation (a : K) ≤ 1)

/-- Canonical `ℤ_[p]`-algebra structure on `𝓞_ℂ_[p]` via `PadicComplex.integralCoefficientMap`. -/
@[instance_reducible]
noncomputable def instAlgebraPadicIntPadicComplexInt : Algebra ℤ_[p] 𝓞_ℂ_[p] :=
  RingHom.toAlgebra (PadicComplex.integralCoefficientMap p)

attribute [local instance] instAlgebraPadicIntPadicComplexInt

private lemma norm_integralCoefficientMap_eq (a : ℤ_[p]) :
    ‖PadicComplex.integralCoefficientMap p a‖ = ‖a‖ := by
  change ‖(PadicComplex.integralCoefficientMap p a : ℂ_[p])‖ = ‖a‖
  rw [PadicComplex.integralCoefficientMap_coe, norm_algebraMap', PadicInt.norm_coe]

/-- Contractive `ℤ_[p]`-scalar action on `𝓞_ℂ_[p]`. -/
theorem instIsBoundedSMulPadicIntPadicComplexInt : IsBoundedSMul ℤ_[p] 𝓞_ℂ_[p] :=
  IsBoundedSMul.of_norm_smul_le fun a x ↦ by
    rw [Algebra.smul_def]
    refine (norm_mul_le _ _).trans ?_
    change ‖PadicComplex.integralCoefficientMap p a‖ * ‖x‖ ≤ ‖a‖ * ‖x‖
    rw [norm_integralCoefficientMap_eq]

attribute [local instance] instIsBoundedSMulPadicIntPadicComplexInt

variable (p) in
/-- Canonical `ℤ_[p]`-algebra map into the valuation subring of a normed `ℚ_[p]`-field `K`. -/
noncomputable def padicIntToValuationSubring (K : Type*)
    [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] :
    ℤ_[p] →+* (NormedField.valuation : Valuation K ℝ≥0).valuationSubring :=
  (TauCeti.padicIntAlgebraMap p K).codRestrict _ fun a ↦ by
    change NormedField.valuation (TauCeti.padicIntAlgebraMap p K a) ≤ 1
    rw [← NNReal.coe_le_coe]
    exact TauCeti.norm_padicIntAlgebraMap_le_one a

/-- Canonical `ℤ_[p]`-algebra structure on the valuation subring of a normed `ℚ_[p]`-field `K`. -/
@[instance_reducible]
noncomputable def instAlgebraPadicIntValuationSubring {K : Type*}
    [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] :
    Algebra ℤ_[p] (NormedField.valuation : Valuation K ℝ≥0).valuationSubring :=
  RingHom.toAlgebra (padicIntToValuationSubring p K)

attribute [local instance] instAlgebraPadicIntValuationSubring

/-- Contractive `ℤ_[p]`-action on the valuation subring of a normed `ℚ_[p]`-field `K`. -/
theorem instIsBoundedSMulPadicIntValuationSubring {K : Type*}
    [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] :
    IsBoundedSMul ℤ_[p] (NormedField.valuation : Valuation K ℝ≥0).valuationSubring :=
  IsBoundedSMul.of_norm_smul_le fun a x ↦ by
    rw [Algebra.smul_def]
    refine (norm_mul_le _ _).trans ?_
    have hnorm : ‖(TauCeti.padicIntAlgebraMap p K a : K)‖ = ‖a‖ :=
      TauCeti.norm_padicIntAlgebraMap a
    change ‖(TauCeti.padicIntAlgebraMap p K a : K)‖ * ‖x‖ ≤ ‖a‖ * ‖x‖
    rw [hnorm]

attribute [local instance] instIsBoundedSMulPadicIntValuationSubring

/-- Completeness of the valuation subring of a complete ultrametric normed field `K`. -/
theorem instCompleteSpaceValuationSubring {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] :
    CompleteSpace (NormedField.valuation : Valuation K ℝ≥0).valuationSubring := by
  let : Valued K ℝ≥0 := NormedField.toValued
  exact inferInstanceAs (CompleteSpace (Valued.v : Valuation K ℝ≥0).integer)

attribute [local instance] instCompleteSpaceValuationSubring

/-- Specialization of `mahlerMeasureEquiv` to `O = ℤ_[p]`. -/
noncomputable def padicIntMahlerEquiv : D(ℤ_[p], ℤ_[p]) ≃ₗ[ℤ_[p]] ℤ_[p]⟦X⟧ :=
  mahlerMeasureEquiv norm_le_one_padicInt

/-- Compatibility of `padicIntMahlerEquiv` with Mathlib's `AbstractMeasure.amiceTransformEquiv`. -/
theorem padicIntMahlerEquiv_eq_amiceTransformEquiv :
    padicIntMahlerEquiv (p := p) = AbstractMeasure.amiceTransformEquiv :=
  LinearEquiv.ext fun μ ↦ (AbstractMeasure.amiceTransformEquiv_apply μ).symm

/-- Specialization of `mahlerMeasureEquiv` to `O = 𝓞_ℂ_[p]`. -/
noncomputable def cpadicIntMahlerEquiv : D(ℤ_[p], 𝓞_ℂ_[p]) ≃ₗ[𝓞_ℂ_[p]] 𝓞_ℂ_[p]⟦X⟧ :=
  mahlerMeasureEquiv norm_le_one_ringOfIntegers_padicComplex

/-- Specialization of `mahlerMeasureEquiv` to the valuation subring of a complete `ℚ_[p]`-field. -/
noncomputable def valuationSubringMahlerEquiv (K : Type*) [NontriviallyNormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] [CompleteSpace K] :
    D(ℤ_[p], (NormedField.valuation : Valuation K ℝ≥0).valuationSubring) ≃ₗ[
      (NormedField.valuation : Valuation K ℝ≥0).valuationSubring]
      ((NormedField.valuation : Valuation K ℝ≥0).valuationSubring)⟦X⟧ :=
  mahlerMeasureEquiv norm_le_one_valuationSubring

end ConcreteRings

attribute [local instance] instAlgebraPadicIntPadicComplexInt
  instIsBoundedSMulPadicIntPadicComplexInt instAlgebraPadicIntValuationSubring
  instIsBoundedSMulPadicIntValuationSubring instCompleteSpaceValuationSubring

/-! ### Section 2. Additive Convolution Algebra & Multiplicative Mahler–Amice Isomorphism -/

section AdditiveConvolution
variable {p : ℕ} [Fact p.Prime]

section TopologicalRing
variable {O : Type*} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O]

/-- Linear equivalence `D(Multiplicative ℤ_[p], O) ≃ₗ[O] D(ℤ_[p], O)` via `Homeomorph.ofAdd`. -/
noncomputable def ofAddMeasureEquiv : D(Multiplicative ℤ_[p], O) ≃ₗ[O] D(ℤ_[p], O) :=
  AbstractMeasure.arrowCongrLeft Homeomorph.ofAdd.symm

/-- `ofAddMeasureEquiv` maps `dirac O x` to `dirac O (Multiplicative.toAdd x)`. -/
@[simp] theorem ofAddMeasureEquiv_dirac (x : Multiplicative ℤ_[p]) :
    ofAddMeasureEquiv (AbstractMeasure.dirac O x) =
      AbstractMeasure.dirac O (Multiplicative.toAdd x) := by
  ext f
  simp [ofAddMeasureEquiv]

/-- `ofAddMeasureEquiv.symm` maps `dirac O x` to `dirac O (Multiplicative.ofAdd x)`. -/
@[simp] theorem ofAddMeasureEquiv_symm_dirac (x : ℤ_[p]) :
    ofAddMeasureEquiv.symm (AbstractMeasure.dirac O x) =
      AbstractMeasure.dirac O (Multiplicative.ofAdd x) := by
  ext f
  simp [ofAddMeasureEquiv]

/-- `ofAddMeasureEquiv` sends `1 : D(Multiplicative ℤ_[p], O)` to `AbstractMeasure.dirac O 0`. -/
@[simp] theorem ofAddMeasureEquiv_one :
    ofAddMeasureEquiv (1 : D(Multiplicative ℤ_[p], O)) = AbstractMeasure.dirac O 0 := by
  ext f
  simp [ofAddMeasureEquiv]

/-- `ofAddMeasureEquiv.symm` sends `AbstractMeasure.dirac O 0` to `1`. -/
theorem ofAddMeasureEquiv_symm_dirac_zero :
    ofAddMeasureEquiv.symm (AbstractMeasure.dirac O (0 : ℤ_[p])) = 1 := by
  ext f
  simp [ofAddMeasureEquiv]

/-- **Additive convolution of measures on `ℤ_[p]`**, transported from multiplicative measures. -/
noncomputable def measureConv : D(ℤ_[p], O) →ₗ[O] D(ℤ_[p], O) →ₗ[O] D(ℤ_[p], O) :=
  LinearMap.mk₂ O
    (fun μ ν ↦ ofAddMeasureEquiv (ofAddMeasureEquiv.symm μ * ofAddMeasureEquiv.symm ν))
    (fun μ₁ μ₂ ν ↦ by simp [add_mul]) (fun c μ ν ↦ by simp)
    (fun μ ν₁ ν₂ ↦ by simp [mul_add]) (fun c μ ν ↦ by simp)

/-- Definitional transport identity for `measureConv`. -/
theorem measureConv_def (μ ν : D(ℤ_[p], O)) :
    measureConv μ ν = ofAddMeasureEquiv (ofAddMeasureEquiv.symm μ * ofAddMeasureEquiv.symm ν) :=
  (rfl)

/-- `measureConv μ ν` agrees with pushforward of `μ.prodMk' ν` along `+ : ℤ_[p] × ℤ_[p] → ℤ_[p]`. -/
theorem measureConv_eq_map_add (μ ν : D(ℤ_[p], O)) :
    measureConv μ ν =
      AbstractMeasure.map ⟨fun q : ℤ_[p] × ℤ_[p] ↦ q.1 + q.2, continuous_add⟩ (μ.prodMk' ν) := by
  ext f
  simp only [measureConv_def, ofAddMeasureEquiv, AbstractMeasure.arrowCongrLeft_symm,
    Homeomorph.symm_symm, AbstractMeasure.arrowCongrLeft_apply, AbstractMeasure.mul_apply,
    AbstractMeasure.map_apply, AbstractMeasure.prodMk'_apply]
  congr 1
  ext x
  simp only [ContinuousMap.comp_apply, AbstractMeasure.convolveFunRight_apply,
    AbstractMeasure.arrowCongrLeft_apply, AbstractMeasure.contractSnd_apply]
  congr 1

/-- Associativity of additive measure convolution on `D(ℤ_[p], O)`. -/
theorem measureConv_assoc (μ ν ρ : D(ℤ_[p], O)) :
    measureConv (measureConv μ ν) ρ = measureConv μ (measureConv ν ρ) := by
  simp only [measureConv_def, LinearEquiv.symm_apply_apply, mul_assoc]

/-- Commutativity of additive measure convolution over any `T0` topological coefficient ring `O`. -/
theorem measureConv_comm [T0Space O] (μ ν : D(ℤ_[p], O)) :
    measureConv μ ν = measureConv ν μ := by
  simp only [measureConv_def, mul_comm]

/-- Left unit law: `AbstractMeasure.dirac O 0` is a left identity for `measureConv`. -/
@[simp] theorem measureConv_dirac_zero_left (μ : D(ℤ_[p], O)) :
    measureConv (AbstractMeasure.dirac O 0) μ = μ := by
  simp only [measureConv_def, ofAddMeasureEquiv_symm_dirac_zero, one_mul,
    LinearEquiv.apply_symm_apply]

/-- Right unit law: `AbstractMeasure.dirac O 0` is a right identity for `measureConv`. -/
@[simp] theorem measureConv_dirac_zero_right (μ : D(ℤ_[p], O)) :
    measureConv μ (AbstractMeasure.dirac O 0) = μ := by
  simp only [measureConv_def, ofAddMeasureEquiv_symm_dirac_zero, mul_one,
    LinearEquiv.apply_symm_apply]

/-- Dirac convolution law: `measureConv (dirac O x) (dirac O y) = dirac O (x + y)`. -/
@[simp] theorem measureConv_dirac (x y : ℤ_[p]) :
    measureConv (AbstractMeasure.dirac O x) (AbstractMeasure.dirac O y) =
      AbstractMeasure.dirac O (x + y) := by
  rw [measureConv_def, ofAddMeasureEquiv_symm_dirac, ofAddMeasureEquiv_symm_dirac,
    AbstractMeasure.dirac_mul_dirac, ← ofAdd_add, ofAddMeasureEquiv_dirac, toAdd_ofAdd]
end TopologicalRing

section AmiceHomomorphism
variable {O : Type*} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O]
  [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O]

/-- Compatibility of `ofAddMeasureEquiv` with `amiceTransform` and `amiceTransformₐ`. -/
@[simp] theorem amiceTransform_ofAddMeasureEquiv (μ : D(Multiplicative ℤ_[p], O)) :
    (ofAddMeasureEquiv μ).amiceTransform = AbstractMeasure.amiceTransformₐ μ := by
  ext n
  rw [AbstractMeasure.coeff_amiceTransform, AbstractMeasure.coeff_amiceTransformₐ,
    ofAddMeasureEquiv, AbstractMeasure.arrowCongrLeft_apply]
  congr 1

/-- Compatibility of `ofAddMeasureEquiv.symm` with `amiceTransformₐ` and `amiceTransform`. -/
@[simp] theorem amiceTransformₐ_ofAddMeasureEquiv_symm (μ : D(ℤ_[p], O)) :
    AbstractMeasure.amiceTransformₐ (ofAddMeasureEquiv.symm μ) = μ.amiceTransform := by
  rw [← amiceTransform_ofAddMeasureEquiv, LinearEquiv.apply_symm_apply]

/-- **Convolution–Multiplication Theorem**: `amiceTransform` sends `measureConv` to `*`. -/
@[simp] theorem amiceTransform_measureConv (μ ν : D(ℤ_[p], O)) :
    (measureConv μ ν).amiceTransform = μ.amiceTransform * ν.amiceTransform := by
  rw [measureConv_def, amiceTransform_ofAddMeasureEquiv, map_mul,
    amiceTransformₐ_ofAddMeasureEquiv_symm, amiceTransformₐ_ofAddMeasureEquiv_symm]
end AmiceHomomorphism

section AlgEquiv
variable {O : Type*} [NormedCommRing O] [Algebra ℤ_[p] O] [IsUltrametricDist O] [CompleteSpace O]
  [IsBoundedSMul ℤ_[p] O]

/-- **Multiplicative Mahler–Amice Algebra Isomorphism** `D(Multiplicative ℤ_[p], O) ≃ₐ[O] O⟦X⟧`. -/
noncomputable def mahlerMeasureAlgEquiv (hO : ∀ a : O, ‖a‖ ≤ 1) :
    D(Multiplicative ℤ_[p], O) ≃ₐ[O] O⟦X⟧ :=
  AlgEquiv.ofLinearEquiv (ofAddMeasureEquiv.trans (mahlerMeasureEquiv hO))
    (by
      change (ofAddMeasureEquiv 1).amiceTransform = 1
      rw [amiceTransform_ofAddMeasureEquiv, map_one])
    (fun μ ν ↦ by
      change (ofAddMeasureEquiv (μ * ν)).amiceTransform =
        (ofAddMeasureEquiv μ).amiceTransform * (ofAddMeasureEquiv ν).amiceTransform
      rw [amiceTransform_ofAddMeasureEquiv, amiceTransform_ofAddMeasureEquiv,
        amiceTransform_ofAddMeasureEquiv, map_mul])

/-- `mahlerMeasureAlgEquiv hO` agrees on elements with `AbstractMeasure.amiceTransformₐ`. -/
@[simp] theorem mahlerMeasureAlgEquiv_apply (hO : ∀ a : O, ‖a‖ ≤ 1)
    (μ : D(Multiplicative ℤ_[p], O)) :
    mahlerMeasureAlgEquiv hO μ = AbstractMeasure.amiceTransformₐ μ :=
  amiceTransform_ofAddMeasureEquiv μ

/-- The `n`-th coefficient of `mahlerMeasureAlgEquiv hO μ` is `μ (AbstractMeasure.mulMahler n)`. -/
theorem coeff_mahlerMeasureAlgEquiv (hO : ∀ a : O, ‖a‖ ≤ 1)
    (μ : D(Multiplicative ℤ_[p], O)) (n : ℕ) :
    (mahlerMeasureAlgEquiv hO μ).coeff n = μ (AbstractMeasure.mulMahler n) := by
  rw [mahlerMeasureAlgEquiv_apply, AbstractMeasure.coeff_amiceTransformₐ]

/-- Multiplication in `O⟦X⟧` corresponds under `(mahlerMeasureEquiv hO).symm` to `measureConv`. -/
theorem mahlerMeasureEquiv_symm_mul (hO : ∀ a : O, ‖a‖ ≤ 1) (F G : O⟦X⟧) :
    (mahlerMeasureEquiv (p := p) hO).symm (F * G) =
      measureConv ((mahlerMeasureEquiv (p := p) hO).symm F)
        ((mahlerMeasureEquiv (p := p) hO).symm G) := by
  apply AbstractMeasure.injective_amiceTransform
  rw [amiceTransform_measureConv]
  simp only [mahlerMeasureEquiv_symm_eq, amiceTransform_mahlerSeriesMeasure]
end AlgEquiv

section ConcreteAlgEquiv
/-- Specialization of `mahlerMeasureAlgEquiv` to `O = ℤ_[p]`. -/
noncomputable def padicIntMahlerAlgEquiv :
    D(Multiplicative ℤ_[p], ℤ_[p]) ≃ₐ[ℤ_[p]] ℤ_[p]⟦X⟧ :=
  mahlerMeasureAlgEquiv norm_le_one_padicInt

/-- Underlying `ℤ_[p]`-algebra homomorphism of `padicIntMahlerAlgEquiv` is `amiceTransformₐ`. -/
theorem padicIntMahlerAlgEquiv_toAlgHom :
    (padicIntMahlerAlgEquiv (p := p)).toAlgHom = AbstractMeasure.amiceTransformₐ :=
  AlgHom.ext fun μ ↦ mahlerMeasureAlgEquiv_apply norm_le_one_padicInt μ

/-- Underlying linear equivalence of `padicIntMahlerAlgEquiv` factors via `amiceTransformEquiv`. -/
theorem padicIntMahlerAlgEquiv_toLinearEquiv :
    (padicIntMahlerAlgEquiv (p := p)).toLinearEquiv =
      ofAddMeasureEquiv.trans AbstractMeasure.amiceTransformEquiv :=
  LinearEquiv.ext fun μ ↦ (AbstractMeasure.amiceTransformEquiv_apply (ofAddMeasureEquiv μ)).symm

/-- Specialization of `mahlerMeasureAlgEquiv` to `O = 𝓞_ℂ_[p]`. -/
noncomputable def cpadicIntMahlerAlgEquiv :
    D(Multiplicative ℤ_[p], 𝓞_ℂ_[p]) ≃ₐ[𝓞_ℂ_[p]] 𝓞_ℂ_[p]⟦X⟧ :=
  mahlerMeasureAlgEquiv norm_le_one_ringOfIntegers_padicComplex

/-- Specialization of `mahlerMeasureAlgEquiv` to valuation subrings of complete `ℚ_[p]`-fields. -/
noncomputable def valuationSubringMahlerAlgEquiv (K : Type*) [NontriviallyNormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] [CompleteSpace K] :
    D(Multiplicative ℤ_[p], (NormedField.valuation : Valuation K ℝ≥0).valuationSubring) ≃ₐ[
      (NormedField.valuation : Valuation K ℝ≥0).valuationSubring]
      ((NormedField.valuation : Valuation K ℝ≥0).valuationSubring)⟦X⟧ :=
  mahlerMeasureAlgEquiv norm_le_one_valuationSubring
end ConcreteAlgEquiv
end AdditiveConvolution

/-! ### Section 3. Dirac Binomial Law, Total Mass, Mahler-Derivation Moments, & Naturality -/

section MomentsAndFunctoriality
variable {p : ℕ} [Fact p.Prime]

section TopologicalAlgebra
variable {O : Type*} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O]
  [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O]

/-- **Dirac Binomial Law**: `(dirac O x).amiceTransform = PowerSeries.binomialSeries O x`. -/
theorem amiceTransform_dirac_eq_binomialSeries (x : ℤ_[p]) :
    (AbstractMeasure.dirac O x).amiceTransform = PowerSeries.binomialSeries O x :=
  AbstractMeasure.amiceTransform_dirac x

/-- At `x = 0`, the Amice transform of `AbstractMeasure.dirac O 0` is `1`. -/
theorem amiceTransform_dirac_zero :
    (AbstractMeasure.dirac O (0 : ℤ_[p])).amiceTransform = 1 := by
  rw [amiceTransform_dirac_eq_binomialSeries, PowerSeries.binomialSeries_zero]

/-- At `n : ℕ`, the Amice transform of `dirac O n` is `(1 + X) ^ n`. -/
theorem amiceTransform_dirac_natCast (n : ℕ) :
    (AbstractMeasure.dirac O (n : ℤ_[p])).amiceTransform = (1 + PowerSeries.X) ^ n := by
  rw [amiceTransform_dirac_eq_binomialSeries, PowerSeries.binomialSeries_nat]

/-- **Addition Law for `p`-adic Binomial Series** via Dirac convolution. -/
theorem binomialSeries_add (x y : ℤ_[p]) :
    PowerSeries.binomialSeries O (x + y) =
      PowerSeries.binomialSeries O x * PowerSeries.binomialSeries O y := by
  rw [← amiceTransform_dirac_eq_binomialSeries, ← measureConv_dirac, amiceTransform_measureConv,
    amiceTransform_dirac_eq_binomialSeries, amiceTransform_dirac_eq_binomialSeries]

/-- **Total Mass Formula**: `(μ.amiceTransform).constantCoeff = μ 1`. -/
theorem constantCoeff_amiceTransform_eq_apply_one (μ : D(ℤ_[p], O)) :
    (μ.amiceTransform).constantCoeff = μ 1 :=
  AbstractMeasure.constantCoeff_amiceTransform μ

/-- **First Moment Formula**: `(μ.amiceTransform).coeff 1 = μ (id • 1)`. -/
theorem coeff_one_amiceTransform (μ : D(ℤ_[p], O)) :
    (μ.amiceTransform).coeff 1 = μ (ContinuousMap.id ℤ_[p] • (1 : C(ℤ_[p], O))) := by
  have hmahler1 : (mahler 1 : C(ℤ_[p], ℤ_[p])) = ContinuousMap.id ℤ_[p] := by
    ext x
    simp [mahler_apply]
  rw [AbstractMeasure.coeff_amiceTransform, hmahler1]

/-- For `ℤ_[p]`-valued measures, `(μ.amiceTransform).coeff 1 = μ id`. -/
theorem coeff_one_amiceTransform_padicInt (μ : D(ℤ_[p], ℤ_[p])) :
    (μ.amiceTransform).coeff 1 = μ (ContinuousMap.id ℤ_[p]) := by
  simpa only [smul_eq_mul, mul_one] using coeff_one_amiceTransform μ

/-- **Iterated Mahler-Derivation Moment Formula**: `constantCoeff (∂^[k] A_μ) = μ ((id • 1)^k)`. -/
theorem constantCoeff_iterate_mahlerDerivation_amiceTransform (μ : D(ℤ_[p], O)) (k : ℕ) :
    ((PowerSeries.mahlerDerivation O)^[k] μ.amiceTransform).constantCoeff =
      μ ((ContinuousMap.id ℤ_[p] • (1 : C(ℤ_[p], O))) ^ k) :=
  (AbstractMeasure.ordinaryMoment_smul_one_eq_constantCoeff μ k).symm

/-- Iterated Mahler-derivation constant-term moment formula for `O = ℤ_[p]`. -/
theorem constantCoeff_iterate_mahlerDerivation_amiceTransform_padicInt
    (μ : D(ℤ_[p], ℤ_[p])) (k : ℕ) :
    ((PowerSeries.mahlerDerivation ℤ_[p])^[k] μ.amiceTransform).constantCoeff =
      μ (ContinuousMap.id ℤ_[p] ^ k) :=
  (AbstractMeasure.ordinaryMoment_eq_constantCoeff μ k).symm

/-- Eigenfunction law: `mahlerDerivation O (binomialSeries O x) = x • binomialSeries O x`. -/
@[scoped simp] theorem mahlerDerivation_binomialSeries (x : ℤ_[p]) :
    PowerSeries.mahlerDerivation O (PowerSeries.binomialSeries O x) =
      x • PowerSeries.binomialSeries O x := by
  rw [← amiceTransform_dirac_eq_binomialSeries, ← AbstractMeasure.amiceTransform_weight_id_smul_one,
    AbstractMeasure.weight_dirac]
  have hx : (ContinuousMap.id ℤ_[p] • (1 : C(ℤ_[p], O))) x = algebraMap ℤ_[p] O x := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [hx, map_smul, algebraMap_smul]

/-- **Continuous Scalar-Extension Naturality** for any continuous `φ : O →ₐ[ℤ_[p]] O'`. -/
theorem map_amiceTransform_of_apply_comp {O' : Type*} [CommRing O'] [TopologicalSpace O']
    [IsTopologicalRing O'] [Algebra ℤ_[p] O'] [ContinuousSMul ℤ_[p] O']
    (φ : O →ₐ[ℤ_[p]] O') (hφ : Continuous φ) (μ : D(ℤ_[p], O)) (μ' : D(ℤ_[p], O'))
    (hcomp : ∀ f : C(ℤ_[p], O), μ' ((⟨φ, hφ⟩ : C(O, O')).comp f) = φ (μ f)) :
    PowerSeries.map (φ : O →+* O') μ.amiceTransform = μ'.amiceTransform := by
  ext n
  rw [PowerSeries.coeff_map, AbstractMeasure.coeff_amiceTransform,
    AbstractMeasure.coeff_amiceTransform]
  change φ (μ ((mahler n : C(ℤ_[p], ℤ_[p])) • (1 : C(ℤ_[p], O)))) = _
  rw [← hcomp]
  congr 1
  ext x
  simp
end TopologicalAlgebra

section MapScalars
variable {O O' : Type*}
  [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O]
  [NormedCommRing O'] [Algebra ℤ_[p] O'] [IsUltrametricDist O'] [CompleteSpace O']
  [IsBoundedSMul ℤ_[p] O']

/-- Under `(mahlerMeasureEquiv hO').symm`, `binomialSeries O' x` maps to `dirac O' x`. -/
@[simp] theorem mahlerMeasureEquiv_symm_binomialSeries (hO' : ∀ b : O', ‖b‖ ≤ 1) (x : ℤ_[p]) :
    (mahlerMeasureEquiv (p := p) hO').symm (PowerSeries.binomialSeries O' x) =
      AbstractMeasure.dirac O' x := by
  rw [← amiceTransform_dirac_eq_binomialSeries, ← mahlerMeasureEquiv_apply hO',
    LinearEquiv.symm_apply_apply]

/-- Under `(mahlerMeasureEquiv hO').symm`, `1 : O'⟦X⟧` maps to `AbstractMeasure.dirac O' 0`. -/
@[simp] theorem mahlerMeasureEquiv_symm_one (hO' : ∀ b : O', ‖b‖ ≤ 1) :
    (mahlerMeasureEquiv (p := p) hO').symm (1 : O'⟦X⟧) = AbstractMeasure.dirac O' (0 : ℤ_[p]) := by
  simpa only [PowerSeries.binomialSeries_zero] using
    mahlerMeasureEquiv_symm_binomialSeries (p := p) hO' 0

/-- **Scalar Extension of Integral Measures** along `φ : O →ₐ[ℤ_[p]] O'`. -/
noncomputable def mapScalars (hO' : ∀ b : O', ‖b‖ ≤ 1) (φ : O →ₐ[ℤ_[p]] O') :
    D(ℤ_[p], O) →ₛₗ[(φ : O →+* O')] D(ℤ_[p], O') where
  toFun μ := (mahlerMeasureEquiv (p := p) hO').symm
    (PowerSeries.map (φ : O →+* O') μ.amiceTransform)
  map_add' μ ν := by simp [map_add]
  map_smul' c μ := by
    rw [map_smul, ← map_smul ((mahlerMeasureEquiv (p := p) hO').symm)]
    congr 1
    ext n
    simp

/-- **Amice Naturality under `mapScalars`**: `(mapScalars hO' φ μ).amiceTransform = map φ A_μ`. -/
@[simp] theorem amiceTransform_mapScalars (hO' : ∀ b : O', ‖b‖ ≤ 1) (φ : O →ₐ[ℤ_[p]] O')
    (μ : D(ℤ_[p], O)) :
    (mapScalars (p := p) hO' φ μ).amiceTransform =
      PowerSeries.map (φ : O →+* O') μ.amiceTransform := by
  change mahlerMeasureEquiv hO' ((mahlerMeasureEquiv (p := p) hO').symm _) = _
  exact LinearEquiv.apply_symm_apply _ _

/-- Scalar extension preserves Dirac measures. -/
@[simp] theorem mapScalars_dirac (hO' : ∀ b : O', ‖b‖ ≤ 1) (φ : O →ₐ[ℤ_[p]] O') (x : ℤ_[p]) :
    mapScalars (p := p) hO' φ (AbstractMeasure.dirac O x) = AbstractMeasure.dirac O' x := by
  apply AbstractMeasure.injective_amiceTransform
  rw [amiceTransform_mapScalars, amiceTransform_dirac_eq_binomialSeries,
    amiceTransform_dirac_eq_binomialSeries]
  ext n
  simp

/-- Scalar extension preserves additive convolution `measureConv`. -/
theorem mapScalars_measureConv (hO' : ∀ b : O', ‖b‖ ≤ 1) (φ : O →ₐ[ℤ_[p]] O')
    (μ ν : D(ℤ_[p], O)) :
    mapScalars (p := p) hO' φ (measureConv μ ν) =
      measureConv (mapScalars (p := p) hO' φ μ) (mapScalars (p := p) hO' φ ν) := by
  apply AbstractMeasure.injective_amiceTransform
  rw [amiceTransform_mapScalars, amiceTransform_measureConv, amiceTransform_measureConv,
    amiceTransform_mapScalars, amiceTransform_mapScalars, map_mul]
end MapScalars

section MapScalarsComp
variable {O O' : Type*}
  [NormedCommRing O] [Algebra ℤ_[p] O] [IsUltrametricDist O] [CompleteSpace O]
  [IsBoundedSMul ℤ_[p] O]
  [NormedCommRing O'] [Algebra ℤ_[p] O'] [IsUltrametricDist O'] [CompleteSpace O']
  [IsBoundedSMul ℤ_[p] O']

/-- For continuous `φ`, `mapScalars hO' φ μ` integrates `φ ∘ f` to `φ (μ f)` for all `f`. -/
theorem mapScalars_apply_comp (hO' : ∀ b : O', ‖b‖ ≤ 1) (φ : O →ₐ[ℤ_[p]] O')
    (hφ : Continuous φ) (μ : D(ℤ_[p], O)) (f : C(ℤ_[p], O)) :
    mapScalars (p := p) hO' φ μ ((⟨φ, hφ⟩ : C(O, O')).comp f) = φ (μ f) := by
  have hmahler : ∀ n : ℕ, PadicInt.mahlerEquiv O' ((⟨φ, hφ⟩ : C(O, O')).comp f) n =
      φ (PadicInt.mahlerEquiv O f n) := fun n ↦ by
    simp only [PadicInt.mahlerEquiv_apply, fwdDiff_iter_eq_sum_shift, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, map_sum, map_zsmul]
  have hhas : HasSum
      (fun n ↦ φ (PadicInt.mahlerEquiv O f n * μ.amiceTransform.coeff n)) (φ (μ f)) :=
    (AbstractMeasure.hasSum_mahlerEquiv_mul_coeff_amiceTransform μ f).map φ.toAddMonoidHom hφ
  change (mahlerMeasureEquiv (p := p) hO').symm (PowerSeries.map (φ : O →+* O') μ.amiceTransform)
      ((⟨φ, hφ⟩ : C(O, O')).comp f) = φ (μ f)
  rw [mahlerMeasureEquiv_symm_apply]
  have hterm : (fun n ↦ PadicInt.mahlerEquiv O' ((⟨φ, hφ⟩ : C(O, O')).comp f) n *
      (PowerSeries.map (φ : O →+* O') μ.amiceTransform).coeff n) =
      fun n ↦ φ (PadicInt.mahlerEquiv O f n * μ.amiceTransform.coeff n) := by
    ext n
    rw [hmahler n, PowerSeries.coeff_map, AlgHom.coe_toRingHom, ← map_mul]
  rw [hterm]
  exact hhas.tsum_eq
end MapScalarsComp
end MomentsAndFunctoriality

/-! ### Section 4. Concrete Non-Vacuity Witnesses & `ℚ_[p]` Sharpness Unboundedness -/

section WitnessesAndSharpness
private lemma one_sub_three_X_mul_geom {R : Type*} [CommRing R] :
    (1 - PowerSeries.C (3 : R) * PowerSeries.X) * PowerSeries.mk (fun n : ℕ ↦ (3 : R) ^ n) = 1 := by
  ext n
  rcases n with _ | n
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · have hexp : (1 - PowerSeries.C (3 : R) * PowerSeries.X) *
        PowerSeries.mk (fun k : ℕ ↦ (3 : R) ^ k) = PowerSeries.mk (fun k : ℕ ↦ (3 : R) ^ k) -
        PowerSeries.C (3 : R) * (PowerSeries.X * PowerSeries.mk (fun k : ℕ ↦ (3 : R) ^ k)) := by
      ring
    rw [hexp, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, pow_succ', sub_self, PowerSeries.coeff_one]
    simp

/-- Distinctness witness at `p = 2` over `ℤ_[2]`: `dirac ℤ_[2] 1 ≠ dirac ℤ_[2] 0`. -/
theorem dirac_one_ne_dirac_zero_two :
    AbstractMeasure.dirac ℤ_[2] (1 : ℤ_[2]) ≠ AbstractMeasure.dirac ℤ_[2] (0 : ℤ_[2]) := fun h ↦ by
  have heval := congrArg (fun μ : D(ℤ_[2], ℤ_[2]) ↦ μ (ContinuousMap.id ℤ_[2])) h
  simp at heval

/-- Convolution witness at `p = 2` over `ℤ_[2]`: `(δ₁ - δ₀) * (δ₁ + δ₀) = δ₂ - δ₀`. -/
theorem measureConv_dirac_sub_add_two :
    measureConv (AbstractMeasure.dirac ℤ_[2] (1 : ℤ_[2]) - AbstractMeasure.dirac ℤ_[2] (0 : ℤ_[2]))
      (AbstractMeasure.dirac ℤ_[2] (1 : ℤ_[2]) + AbstractMeasure.dirac ℤ_[2] (0 : ℤ_[2])) =
      AbstractMeasure.dirac ℤ_[2] (2 : ℤ_[2]) - AbstractMeasure.dirac ℤ_[2] (0 : ℤ_[2]) := by
  rw [LinearMap.map_sub₂, map_add, map_add, measureConv_dirac, measureConv_dirac,
    measureConv_dirac, measureConv_dirac]
  norm_num
  abel

/-- Explicit series-inversion witness at `p = 2` over `ℤ_[2]`: `A⁻¹(X) = δ₁ - δ₀`. -/
theorem padicIntMahlerEquiv_symm_X_two :
    (padicIntMahlerEquiv (p := 2)).symm PowerSeries.X =
      AbstractMeasure.dirac ℤ_[2] (1 : ℤ_[2]) - AbstractMeasure.dirac ℤ_[2] (0 : ℤ_[2]) := by
  apply AbstractMeasure.injective_amiceTransform
  have h1 := amiceTransform_dirac_natCast (O := ℤ_[2]) (p := 2) 1
  simp only [Nat.cast_one, pow_one] at h1
  rw [padicIntMahlerEquiv, mahlerMeasureEquiv_symm_eq (p := 2),
    amiceTransform_mahlerSeriesMeasure (p := 2), map_sub, h1, amiceTransform_dirac_zero,
    add_sub_cancel_left]

/-- Rational geometric-series witness at `p = 3` over `ℤ_[3]`: `(4 δ₀ - 3 δ₁) * μ_geom = δ₀`. -/
theorem measureConv_rational_geom_three :
    measureConv ((4 : ℤ_[3]) • AbstractMeasure.dirac ℤ_[3] (0 : ℤ_[3]) -
        (3 : ℤ_[3]) • AbstractMeasure.dirac ℤ_[3] (1 : ℤ_[3]))
      ((padicIntMahlerEquiv (p := 3)).symm (PowerSeries.mk fun n : ℕ ↦ (3 : ℤ_[3]) ^ n)) =
      AbstractMeasure.dirac ℤ_[3] (0 : ℤ_[3]) := by
  apply AbstractMeasure.injective_amiceTransform
  have h1 := amiceTransform_dirac_natCast (O := ℤ_[3]) (p := 3) 1
  simp only [Nat.cast_one, pow_one] at h1
  have hlin : ((4 : ℤ_[3]) • AbstractMeasure.dirac ℤ_[3] (0 : ℤ_[3]) -
      (3 : ℤ_[3]) • AbstractMeasure.dirac ℤ_[3] (1 : ℤ_[3])).amiceTransform =
      1 - PowerSeries.C (3 : ℤ_[3]) * PowerSeries.X := by
    rw [map_sub, map_smul, map_smul, amiceTransform_dirac_zero, h1, Algebra.smul_def,
      Algebra.smul_def, PowerSeries.algebraMap_eq]
    simp only [map_ofNat]
    ring
  rw [amiceTransform_measureConv, hlin, padicIntMahlerEquiv, mahlerMeasureEquiv_symm_eq (p := 3),
    amiceTransform_mahlerSeriesMeasure (p := 3), one_sub_three_X_mul_geom,
    amiceTransform_dirac_zero]

/-- Convolution witness at `p = 2` over `𝓞_ℂ_[2]`: `(δ₁ - δ₀) * (δ₁ + δ₀) = δ₂ - δ₀`. -/
theorem cpadic_measureConv_dirac_sub_add_two :
    measureConv
        (AbstractMeasure.dirac 𝓞_ℂ_[2] (1 : ℤ_[2]) - AbstractMeasure.dirac 𝓞_ℂ_[2] (0 : ℤ_[2]))
        (AbstractMeasure.dirac 𝓞_ℂ_[2] (1 : ℤ_[2]) + AbstractMeasure.dirac 𝓞_ℂ_[2] (0 : ℤ_[2])) =
      AbstractMeasure.dirac 𝓞_ℂ_[2] (2 : ℤ_[2]) - AbstractMeasure.dirac 𝓞_ℂ_[2] (0 : ℤ_[2]) := by
  rw [LinearMap.map_sub₂, map_add, map_add, measureConv_dirac, measureConv_dirac,
    measureConv_dirac, measureConv_dirac]
  norm_num
  abel

/-- Rational geometric-series witness at `p = 3` over `𝓞_ℂ_[3]`: `(4 δ₀ - 3 δ₁) * μ_geom = δ₀`. -/
theorem cpadic_measureConv_rational_geom_three :
    measureConv ((4 : 𝓞_ℂ_[3]) • AbstractMeasure.dirac 𝓞_ℂ_[3] (0 : ℤ_[3]) -
        (3 : 𝓞_ℂ_[3]) • AbstractMeasure.dirac 𝓞_ℂ_[3] (1 : ℤ_[3]))
      ((cpadicIntMahlerEquiv (p := 3)).symm (PowerSeries.mk fun n : ℕ ↦ (3 : 𝓞_ℂ_[3]) ^ n)) =
      AbstractMeasure.dirac 𝓞_ℂ_[3] (0 : ℤ_[3]) := by
  apply AbstractMeasure.injective_amiceTransform
  have h1 := amiceTransform_dirac_natCast (O := 𝓞_ℂ_[3]) (p := 3) 1
  simp only [Nat.cast_one, pow_one] at h1
  have hlin : ((4 : 𝓞_ℂ_[3]) • AbstractMeasure.dirac 𝓞_ℂ_[3] (0 : ℤ_[3]) -
      (3 : 𝓞_ℂ_[3]) • AbstractMeasure.dirac 𝓞_ℂ_[3] (1 : ℤ_[3])).amiceTransform =
      1 - PowerSeries.C (3 : 𝓞_ℂ_[3]) * PowerSeries.X := by
    rw [map_sub, map_smul, map_smul, amiceTransform_dirac_zero, h1, Algebra.smul_def,
      Algebra.smul_def, PowerSeries.algebraMap_eq]
    simp only [map_ofNat]
    ring
  rw [amiceTransform_measureConv, hlin, cpadicIntMahlerEquiv, mahlerMeasureEquiv_symm_eq (p := 3),
    amiceTransform_mahlerSeriesMeasure (p := 3), one_sub_three_X_mul_geom,
    amiceTransform_dirac_zero]

/-- Unboundedness witness in `ℚ_[p]`: `‖p⁻¹‖ = p > 1`, so unit-ball boundedness fails on `ℚ_[p]`. -/
theorem not_forall_norm_le_one_padic {p : ℕ} [Fact p.Prime] : ¬ ∀ a : ℚ_[p], ‖a‖ ≤ 1 := fun h ↦ by
  have hp := h (p : ℚ_[p])⁻¹
  rw [norm_inv, Padic.norm_p, inv_inv] at hp
  exact (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt : (1 : ℝ) < p).not_ge hp

/-- **Sharpness of Unit-Ball Boundedness**: `∑ p⁻ⁿ Xⁿ ∉ range amiceTransform` over `ℚ_[p]`. -/
theorem invPowPrimeSeries_notMem_range_amiceTransform {p : ℕ} [Fact p.Prime] :
    (PowerSeries.mk fun n ↦ ((p : ℚ_[p]) ^ n)⁻¹) ∉
      LinearMap.range (AbstractMeasure.amiceTransform (p := p) (R := ℚ_[p])) := by
  rw [AbstractMeasure.mem_range_amiceTransform_iff]
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)
  exact hn.not_ge (by simpa using hC ⟨n, rfl⟩)

/-- Consequently, `AbstractMeasure.amiceTransform` over `ℚ_[p]` is not surjective. -/
theorem not_surjective_amiceTransform_padic {p : ℕ} [Fact p.Prime] :
    ¬ Function.Surjective (AbstractMeasure.amiceTransform (p := p) (R := ℚ_[p])) := fun hsurj ↦
  invPowPrimeSeries_notMem_range_amiceTransform (p := p) (LinearMap.mem_range.mpr (hsurj _))
end WitnessesAndSharpness
end Iwasawa.IntegralAmice
