module

public import PaperLib.Probability.StochasticCalculus.MartingaleRepresentation
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import TauCeti.Probability.BrownianMotion.RightContinuity

/-!
# Usual-Augmentation and Vector Brownian Martingale Representation

This module extends `PaperLib.Probability.StochasticCalculus.MartingaleRepresentation` in two
directions under standard Lean axioms:

1. **Usual-augmentation bridge (`MeasureTheory.Filtration` and
   `ProbabilityTheory.IsBrownianReal`)**:
   proving the filtration inclusions
   `MeasureTheory.Filtration.natural_nullAugment_le_completion` and
   `MeasureTheory.Filtration.natural_nullAugment_rightCont_le` on
   `NullMeasurableSpace Ω P` with `P.completion`, and specializing scalar martingale
   representation, conditional expectation forms, `L²`-martingale forms, and canonical
   representing integrands (`martingaleReprIntegrand`) to the usual augmented Brownian filtration
   `((Filtration.natural W hmeas).nullAugment P).rightCont` under `P.completion`.
2. **Vector (`EuclideanSpace ℝ n`) Itô calculus and martingale representation
   (`TauCeti.Probability.IsFilteredPreBrownianReal` and `ProbabilityTheory.IsBrownianReal`)**:
   defining the coordinatewise vector Itô integral `vecItoIntegral` with its `L²` isometry,
   martingale property, continuous-time Doob `L²` maximal inequality, and linearity up to
   indistinguishability; proving general-filtration (`ℱ T ≤ (Filtration.natural W hmeas).nullAugment
   P T`) and usual-augmentation vector martingale representation; and constructing the canonical
   vector representing integrand `vecMartingaleReprIntegrand` with uniqueness, congruence, and
   `ℝ`-linearity.
3. **Domain-authentic `[Nontrivial]` witnesses (`ProbabilityTheory`)**:
   a `Fin 2` representation witness `(W T, -2 * W T)` on the usual augmented canonical Wiener
   space `NullMeasurableSpace (ℕ → C(unitInterval, ℝ)) stdWienerInfinitePi`, and a sharpness
   counterexample showing that adjoining an independent fair coin flip breaks martingale
   representation even after null-augmentation and right-continuation.

## Main declarations

* `MeasureTheory.Filtration.natural_nullAugment_le_completion`,
  `MeasureTheory.Filtration.natural_nullAugment_rightCont_le`
* `ProbabilityTheory.IsBrownianReal.exists_brownianIntegrable_usualNatural`,
  `ProbabilityTheory.IsBrownianReal.exists_brownianIntegrable_condExp_usualNatural`,
  `ProbabilityTheory.IsBrownianReal.exists_brownianIntegrable_martingale_usualNatural`,
  `ProbabilityTheory.IsBrownianReal.martingaleReprIntegrand_usualNatural_ae_eq`,
  `ProbabilityTheory.IsBrownianReal.martingaleReprIntegrand_usualNatural_condExp_ae_eq`
* `TauCeti.Probability.IsFilteredPreBrownianReal.vecItoIntegral`,
  `vecItoIntegral_def`, `vecItoIntegral_apply`, `vecItoIntegral_ofLp`,
  `memLp_vecItoIntegral`, `martingale_vecItoIntegral`, `integral_norm_sq_vecItoIntegral`,
  `memLp_sSup_norm_vecItoIntegral`, `integral_sq_sSup_norm_vecItoIntegral_le`,
  `vecItoIntegral_zero_indist`, `vecItoIntegral_add_indist`, `vecItoIntegral_smul_indist`,
  `vecItoIntegral_sub_indist`, `vecItoIntegral_congr_indist`, `vecItoIntegral_indicator_Iic_indist`
* `TauCeti.Probability.IsFilteredPreBrownianReal.vecMartingaleReprIntegrand`,
  `vecMartingaleReprIntegrand_def`, `vecMartingaleReprIntegrand_apply`,
  `vecMartingaleReprIntegrand_ofLp`, `vecMartingaleReprIntegrand_eq_zero_of_gt`,
  `forall_brownianIntegrable_vecMartingaleReprIntegrand`, `vecMartingaleReprIntegrand_ae_eq`,
  `vecMartingaleReprIntegrand_condExp_ae_eq`, `vecMartingaleReprIntegrand_ae_eq_of_repr`,
  `vecMartingaleReprIntegrand_add_ae_eq`, `vecMartingaleReprIntegrand_const_mul_ae_eq`,
  `exists_vecBrownianIntegrable_ae_eq_integral_add_vecItoIntegral`,
  `exists_vecBrownianIntegrable_condExp_ae_eq`,
  `exists_vecBrownianIntegrable_martingale_ae_eq`
* `ProbabilityTheory.IsBrownianReal.exists_vecBrownianIntegrable_usualNatural`,
  `exists_vecBrownianIntegrable_condExp_usualNatural`,
  `exists_vecBrownianIntegrable_martingale_usualNatural`,
  `vecMartingaleReprIntegrand_usualNatural_ae_eq`,
  `vecMartingaleReprIntegrand_usualNatural_condExp_ae_eq`
* `ProbabilityTheory.exists_vec_brownian_martingale_repr_usualNatural`,
  `ProbabilityTheory.exists_not_representable_usual_enlarged_filtration`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Filtration Inclusions for the Usual Brownian Augmentation -/

namespace MeasureTheory.Filtration

/-- Null augmentation of the raw natural filtration of `W` under `P` is contained at every horizon
`T` in the `P.completion`-null augmentation of the natural filtration of `W` viewed on
`NullMeasurableSpace Ω P`. -/
theorem natural_nullAugment_le_completion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {W : ℝ≥0 → Ω → ℝ} (hmeas : ∀ t, StronglyMeasurable (W t)) (T : ℝ≥0) :
    (Filtration.natural W hmeas).nullAugment P T ≤
      (Filtration.natural (fun t (ω : NullMeasurableSpace Ω P) ↦ W t ω)
        (fun t ↦ (hmeas t).mono le_eventuallyMeasurableSpace)).nullAugment P.completion T := by
  intro A hA
  obtain ⟨B, hB, hAB⟩ := (Filtration.measurableSet_nullAugment_iff _ P T A).mp hA
  let W' : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := fun t ω ↦ W t ω
  let hmeas' : ∀ t, @StronglyMeasurable (NullMeasurableSpace Ω P) ℝ _ _ (W' t) :=
    fun t ↦ (hmeas t).mono le_eventuallyMeasurableSpace
  let ℱ' : Filtration ℝ≥0 (@NullMeasurableSpace.instMeasurableSpace Ω _ P) :=
    Filtration.natural W' hmeas'
  let B' : Set (NullMeasurableSpace Ω P) := B
  rw [Filtration.natural_eq_comap] at hB
  have hB_comap : MeasurableSet[
      MeasurableSpace.comap (fun (ω : NullMeasurableSpace Ω P) (j : Set.Iic T) ↦ W' j ω)
        inferInstance] B' := hB
  have hB' : MeasurableSet[ℱ' T] B' :=
    (Filtration.natural_eq_comap W' hmeas' T).symm ▸ hB_comap
  exact (Filtration.measurableSet_nullAugment_iff ℱ' P.completion T A).mpr
    ⟨B', hB', P.ae_completion.symm ▸ hAB⟩

/-- The usual augmented natural Brownian filtration `((Filtration.natural W hmeas).nullAugment
P).rightCont` at time `T` is contained in the `P.completion`-null augmentation of the natural
filtration on `NullMeasurableSpace Ω P`. -/
theorem natural_nullAugment_rightCont_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hmeas : ∀ t, StronglyMeasurable (W t)) (T : ℝ≥0) :
    ((Filtration.natural W hmeas).nullAugment P).rightCont T ≤
      (Filtration.natural (fun t (ω : NullMeasurableSpace Ω P) ↦ W t ω)
        (fun t ↦ (hmeas t).mono le_eventuallyMeasurableSpace)).nullAugment P.completion T := by
  have hrc : ((Filtration.natural W hmeas).nullAugment P).rightCont T ≤
      (Filtration.natural W hmeas).nullAugment P T := by
    rw [Filtration.rightCont_nullAugment_apply]
    intro A hA
    rw [Filtration.measurableSet_nullAugment_iff] at hA ⊢
    obtain ⟨B, hB, hAB⟩ := hA
    obtain ⟨C, hC, hBC⟩ := (Filtration.measurableSet_nullAugment_iff _ P T B).mp
      (hW.rightCont_natural_le_nullAugment hmeas T B hB)
    exact ⟨C, hC, hAB.trans hBC⟩
  exact hrc.trans (natural_nullAugment_le_completion P hmeas T)

end MeasureTheory.Filtration

/-! ### 2. Scalar Martingale Representation on the Usual Augmented Brownian Filtration -/

namespace ProbabilityTheory.IsBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- **Scalar Martingale Representation Theorem on the usual augmented Brownian filtration**:
every `((Filtration.natural W hmeas).nullAugment P).rightCont T`-strongly measurable
`ξ ∈ L²(P.completion)` admits a `BrownianIntegrable` integrand vanishing after `T` representing
`ξ =ᵐ[P.completion] E[ξ] + ∫_0^T Z_s dW_s`. -/
theorem exists_brownianIntegrable_usualNatural
    (hW : IsBrownianReal W P) (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    {ξ : NullMeasurableSpace Ω P → ℝ}
    (hξm : StronglyMeasurable[((Filtration.natural W hmeas).nullAugment P).rightCont T] ξ)
    (hξ2 : MemLp ξ 2 P.completion) :
    ∃ Z : ℝ≥0 → NullMeasurableSpace Ω P → ℝ,
      BrownianIntegrable ((Filtration.natural W hmeas).nullAugment P).rightCont P.completion Z ∧
      (∀ t ω, T < t → Z t ω = 0) ∧
      ξ =ᵐ[P.completion] fun ω ↦ (∫ ω', ξ ω' ∂P.completion) +
        (hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural hmeas).itoIntegral Z T ω :=
  (hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural
    hmeas).exists_brownianIntegrable_ae_eq_integral_add_itoIntegral
    (P.ae_completion.symm ▸ hW.cont)
    (fun t ↦ (hmeas t).mono le_eventuallyMeasurableSpace)
    (MeasureTheory.Filtration.natural_nullAugment_rightCont_le hW hmeas T) hξm hξ2

/-- **Conditional expectation form on the usual augmented Brownian filtration**: for `t ≤ T`,
`P.completion[ξ | ℱ t] =ᵐ[P.completion] E[ξ] + ∫_0^t Z_s dW_s`. -/
theorem exists_brownianIntegrable_condExp_usualNatural
    (hW : IsBrownianReal W P) (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    {ξ : NullMeasurableSpace Ω P → ℝ}
    (hξm : StronglyMeasurable[((Filtration.natural W hmeas).nullAugment P).rightCont T] ξ)
    (hξ2 : MemLp ξ 2 P.completion) :
    ∃ Z : ℝ≥0 → NullMeasurableSpace Ω P → ℝ,
      BrownianIntegrable ((Filtration.natural W hmeas).nullAugment P).rightCont P.completion Z ∧
      (∀ t ω, T < t → Z t ω = 0) ∧
      ∀ t ≤ T, P.completion[ξ | ((Filtration.natural W hmeas).nullAugment P).rightCont t]
        =ᵐ[P.completion] fun ω ↦ (∫ ω', ξ ω' ∂P.completion) +
          (hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural hmeas).itoIntegral Z t ω :=
  (hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural
    hmeas).exists_brownianIntegrable_condExp_ae_eq
    (P.ae_completion.symm ▸ hW.cont)
    (fun t ↦ (hmeas t).mono le_eventuallyMeasurableSpace)
    (MeasureTheory.Filtration.natural_nullAugment_rightCont_le hW hmeas T) hξm hξ2

/-- **`L²`-martingale representation on the usual augmented Brownian filtration**: every
`((Filtration.natural W hmeas).nullAugment P).rightCont`-martingale `M` in `L²(P.completion)` at
time `T` is represented on `[0, T]` as `E[M 0] + ∫_0^t Z_s dW_s`. -/
theorem exists_brownianIntegrable_martingale_usualNatural
    (hW : IsBrownianReal W P) (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    {M : ℝ≥0 → NullMeasurableSpace Ω P → ℝ}
    (hM : Martingale M ((Filtration.natural W hmeas).nullAugment P).rightCont P.completion)
    (hMT2 : MemLp (M T) 2 P.completion) :
    ∃ Z : ℝ≥0 → NullMeasurableSpace Ω P → ℝ,
      BrownianIntegrable ((Filtration.natural W hmeas).nullAugment P).rightCont P.completion Z ∧
      (∀ t ω, T < t → Z t ω = 0) ∧
      ∀ t ≤ T, M t =ᵐ[P.completion] fun ω ↦ (∫ ω', M 0 ω' ∂P.completion) +
        (hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural hmeas).itoIntegral Z t ω :=
  (hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural
    hmeas).exists_brownianIntegrable_martingale_ae_eq
    (P.ae_completion.symm ▸ hW.cont)
    (fun t ↦ (hmeas t).mono le_eventuallyMeasurableSpace)
    (MeasureTheory.Filtration.natural_nullAugment_rightCont_le hW hmeas T) hM hMT2

/-- Terminal representation identity for the canonical `martingaleReprIntegrand` on the usual
augmented Brownian filtration. -/
theorem martingaleReprIntegrand_usualNatural_ae_eq
    (hW : IsBrownianReal W P) (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    {ξ : NullMeasurableSpace Ω P → ℝ}
    (hξm : StronglyMeasurable[((Filtration.natural W hmeas).nullAugment P).rightCont T] ξ)
    (hξ2 : MemLp ξ 2 P.completion) :
    ξ =ᵐ[P.completion] fun ω ↦ (∫ ω', ξ ω' ∂P.completion) +
      (hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural hmeas).itoIntegral
        ((hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural hmeas).martingaleReprIntegrand
          T ξ) T ω :=
  (hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural hmeas).martingaleReprIntegrand_ae_eq
    (P.ae_completion.symm ▸ hW.cont)
    (fun t ↦ (hmeas t).mono le_eventuallyMeasurableSpace)
    (MeasureTheory.Filtration.natural_nullAugment_rightCont_le hW hmeas T) hξm hξ2

/-- Conditional expectation process identity for the canonical `martingaleReprIntegrand` on the
usual augmented Brownian filtration (`t ≤ T`). -/
theorem martingaleReprIntegrand_usualNatural_condExp_ae_eq
    (hW : IsBrownianReal W P) (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    {ξ : NullMeasurableSpace Ω P → ℝ}
    (hξm : StronglyMeasurable[((Filtration.natural W hmeas).nullAugment P).rightCont T] ξ)
    (hξ2 : MemLp ξ 2 P.completion) {t : ℝ≥0} (ht : t ≤ T) :
    P.completion[ξ | ((Filtration.natural W hmeas).nullAugment P).rightCont t]
      =ᵐ[P.completion] fun ω ↦ (∫ ω', ξ ω' ∂P.completion) +
        (hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural hmeas).itoIntegral
          ((hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural
            hmeas).martingaleReprIntegrand T ξ) t ω :=
  (hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural
    hmeas).martingaleReprIntegrand_condExp_ae_eq
    (P.ae_completion.symm ▸ hW.cont)
    (fun t ↦ (hmeas t).mono le_eventuallyMeasurableSpace)
    (MeasureTheory.Filtration.natural_nullAugment_rightCont_le hW hmeas T) hξm hξ2 ht

end ProbabilityTheory.IsBrownianReal

/-! ### 3. Vector (`EuclideanSpace ℝ n`) Brownian Itô Integral -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section VecItoIntegral

variable {Ω n : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Coordinatewise `EuclideanSpace ℝ n`-valued Brownian Itô stochastic integral
`t ↦ (∫₀^t Z_s^(i) dW_s)_{i : n}`. -/
@[expose] def vecItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ n) : ℝ≥0 → Ω → EuclideanSpace ℝ n :=
  fun t ω ↦ WithLp.toLp 2 fun i ↦ hW.itoIntegral (fun s ω' ↦ (Z s ω').ofLp i) t ω

/-- Definitional unfolding of `vecItoIntegral`. -/
theorem vecItoIntegral_def (hW : IsFilteredPreBrownianReal ℱ W P)
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ n) :
    hW.vecItoIntegral Z =
      fun t ω ↦ WithLp.toLp 2 fun i ↦ hW.itoIntegral (fun s ω' ↦ (Z s ω').ofLp i) t ω :=
  rfl

/-- Pointwise evaluation of `vecItoIntegral`. -/
theorem vecItoIntegral_apply (hW : IsFilteredPreBrownianReal ℱ W P)
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ n) (t : ℝ≥0) (ω : Ω) :
    hW.vecItoIntegral Z t ω =
      WithLp.toLp 2 fun i ↦ hW.itoIntegral (fun s ω' ↦ (Z s ω').ofLp i) t ω :=
  rfl

/-- Coordinate projection of `vecItoIntegral`. -/
@[simp, grind =]
theorem vecItoIntegral_ofLp (hW : IsFilteredPreBrownianReal ℱ W P)
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ n) (t : ℝ≥0) (ω : Ω) (i : n) :
    (hW.vecItoIntegral Z t ω).ofLp i =
      hW.itoIntegral (fun s ω' ↦ (Z s ω').ofLp i) t ω :=
  rfl

/-- Almost every sample path of `hW.vecItoIntegral Z` is continuous in `EuclideanSpace ℝ n`. -/
theorem ae_continuous_vecItoIntegral [Countable n] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {Z : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hZ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (Z s ω).ofLp i)) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ hW.vecItoIntegral Z t ω) :=
  ae_continuous_euclidean_iff.mpr fun i ↦ hW.ae_continuous_itoIntegral hc (hZ i)

/-- `hW.vecItoIntegral Z` is strongly predictable for `ℱ`. -/
theorem isStronglyPredictable_vecItoIntegral [Finite n] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {Z : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hZ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (Z s ω).ofLp i)) :
    IsStronglyPredictable ℱ (hW.vecItoIntegral Z) :=
  isStronglyPredictable_euclidean_iff.mpr fun i ↦ hW.isStronglyPredictable_itoIntegral hc (hZ i)

/-- Each marginal `hW.vecItoIntegral Z t` belongs to `L²(P; EuclideanSpace ℝ n)`. -/
theorem memLp_vecItoIntegral [Fintype n] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {Z : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hZ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (Z s ω).ofLp i)) (t : ℝ≥0) :
    MemLp (hW.vecItoIntegral Z t) 2 P :=
  memLp_two_euclidean_iff.mpr fun i ↦ hW.memLp_itoIntegral hc (hZ i) t

/-- Every vector Brownian Itô integral has expectation zero in `EuclideanSpace ℝ n`. -/
theorem integral_vecItoIntegral_eq_zero [Fintype n] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {Z : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hZ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (Z s ω).ofLp i)) (t : ℝ≥0) :
    ∫ ω, hW.vecItoIntegral Z t ω ∂P = 0 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  apply WithLp.ofLp_injective 2
  ext i
  have hint := (hW.memLp_vecItoIntegral hc hZ t).integrable one_le_two
  rw [show (∫ ω, hW.vecItoIntegral Z t ω ∂P).ofLp i =
      (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ ω, hW.vecItoIntegral Z t ω ∂P) from rfl,
    ← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint]
  simpa only [EuclideanSpace.proj, PiLp.proj_apply, vecItoIntegral_ofLp, WithLp.ofLp_zero,
    Pi.zero_apply] using hW.integral_itoIntegral_eq_zero hc (hZ i) t

/-- `hW.vecItoIntegral Z` is a `EuclideanSpace ℝ n`-valued `(ℱ, P)`-martingale. -/
theorem martingale_vecItoIntegral [Fintype n] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {Z : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hZ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (Z s ω).ofLp i)) :
    Martingale (hW.vecItoIntegral Z) ℱ P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨(hW.isStronglyPredictable_vecItoIntegral hc hZ).stronglyAdapted, fun s t hst ↦ ?_⟩
  have hcoord : ∀ i : n,
      (fun ω ↦ (P[hW.vecItoIntegral Z t | ℱ s] ω).ofLp i) =ᵐ[P]
        fun ω ↦ (hW.vecItoIntegral Z s ω).ofLp i := fun i ↦ by
    have hint := (hW.memLp_vecItoIntegral hc hZ t).integrable one_le_two
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_condExp_comm (m := ℱ s) hint
    have hmart := (hW.martingale_itoIntegral hc (hZ i)).condExp_ae_eq hst
    exact hcomm.trans hmart
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  exact WithLp.ofLp_injective 2 (funext hω)

/-- **Vector Brownian Itô isometry**: `E[‖∫₀^t Z_s dW_s‖²] = ∫_{(0, t] × Ω} ‖Z_s‖² d(μ_t ⊗ P)`. -/
theorem integral_norm_sq_vecItoIntegral [Fintype n] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {Z : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hZ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (Z s ω).ofLp i)) (t : ℝ≥0) :
    ∫ ω, ‖hW.vecItoIntegral Z t ω‖ ^ 2 ∂P =
      ∫ p, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure t).prod P) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hZ_eq : ∫ p, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure t).prod P) =
      ∑ i : n, ∫ p, ((Z p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure t).prod P) :=
    integral_norm_sq_euclidean_eq ((forall_brownianIntegrable_ofLp_iff.mp hZ).2 t)
  rw [integral_norm_sq_euclidean_eq (hW.memLp_vecItoIntegral hc hZ t), hZ_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [vecItoIntegral_ofLp] using hW.integral_sq_itoIntegral hc (hZ i) t

/-- The running supremum `ω ↦ sSup ((fun t ↦ ‖hW.vecItoIntegral Z t ω‖) '' Set.Icc 0 T)`
belongs to `L²(P)`. -/
theorem memLp_sSup_norm_vecItoIntegral [Fintype n] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {Z : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hZ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (Z s ω).ofLp i)) (T : ℝ≥0) :
    MemLp (fun ω ↦ sSup ((fun t ↦ ‖hW.vecItoIntegral Z t ω‖) '' Set.Icc 0 T)) 2 P := by
  let I := hW.vecItoIntegral Z
  let S_vec (ω : Ω) : ℝ := sSup ((fun t ↦ ‖I t ω‖) '' Set.Icc 0 T)
  let S_coord (i : n) (ω : Ω) : ℝ := sSup ((fun t ↦ |(I t ω).ofLp i|) '' Set.Icc 0 T)
  have hcI := hW.ae_continuous_vecItoIntegral hc hZ
  have hdom_lp : MemLp (fun ω ↦ ∑ i : n, S_coord i ω) 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ hW.memLp_sSup_abs_itoIntegral hc (hZ i) T
  have haesm : AEStronglyMeasurable S_vec P := by
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ≥0) T)
    let _ : Countable D := hDc.to_subtype
    have hI_meas (s : ℝ≥0) : Measurable (fun ω ↦ ‖I s ω‖) :=
      (((hW.isStronglyPredictable_vecItoIntegral hc hZ).stronglyAdapted s).mono
        (ℱ.le s)).norm.measurable
    have hsup_meas : Measurable (fun ω ↦ ⨆ d : D, ENNReal.ofReal ‖I d.1.1 ω‖) :=
      Measurable.iSup fun d : D ↦ (hI_meas d.1.1).ennreal_ofReal
    refine (hsup_meas.ennreal_toReal.aestronglyMeasurable).congr ?_
    filter_upwards [hcI] with ω hω
    have hcont : Continuous (fun s : Set.Icc (0 : ℝ≥0) T ↦ ‖I s.1 ω‖) :=
      hω.norm.comp continuous_subtype_val
    have hbdd : BddAbove ((fun s ↦ ‖I s ω‖) '' Set.Icc 0 T) :=
      (isCompact_Icc.image hω.norm).bddAbove
    have hS_nn : 0 ≤ S_vec ω :=
      (norm_nonneg (I 0 ω)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    have hfin : (⨆ d : D, ENNReal.ofReal ‖I d.1.1 ω‖) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (iSup_le fun d ↦
        ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨d.1.1, d.1.2, rfl⟩)) ENNReal.ofReal_lt_top)
    have heq_enn : ENNReal.ofReal (S_vec ω) = ⨆ d : D, ENNReal.ofReal ‖I d.1.1 ω‖ := by
      refine le_antisymm ((ENNReal.ofReal_le_iff_le_toReal hfin).mpr ?_)
        (iSup_le fun d ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨d.1.1, d.1.2, rfl⟩))
      refine csSup_le ⟨‖I 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
        (hcont.continuousAt (x := ⟨t, ht⟩)) ε hε
      obtain ⟨d, hdist, hdD⟩ := Metric.dense_iff.mp hDd ⟨t, ht⟩ δ hδ
      have hlt : dist ‖I d.1 ω‖ ‖I t ω‖ < ε := hclose (Metric.mem_ball.mp hdist)
      rw [Real.dist_eq] at hlt
      have hle_sup : ‖I d.1 ω‖ ≤ (⨆ x : D, ENNReal.ofReal ‖I x.1.1 ω‖).toReal := by
        rw [← ENNReal.ofReal_le_iff_le_toReal hfin]
        exact le_iSup (fun x : D ↦ ENNReal.ofReal ‖I x.1.1 ω‖) ⟨d, hdD⟩
      linarith [(abs_lt.mp hlt).1]
    rw [← heq_enn, ENNReal.toReal_ofReal hS_nn]
  refine hdom_lp.mono haesm ?_
  filter_upwards [hcI, ae_all_iff.mpr fun i : n ↦ hW.ae_continuous_itoIntegral hc (hZ i)]
    with ω hω hωi
  have hnn_vec : 0 ≤ S_vec ω :=
    (norm_nonneg (I 0 ω)).trans
      (le_csSup (isCompact_Icc.image hω.norm).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  have hnn_sum : 0 ≤ ∑ i : n, S_coord i ω :=
    Finset.sum_nonneg fun i _ ↦ (abs_nonneg ((I 0 ω).ofLp i)).trans
      (le_csSup (isCompact_Icc.image (hωi i).abs).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  rw [Real.norm_of_nonneg hnn_vec, Real.norm_of_nonneg hnn_sum]
  refine csSup_le ⟨‖I 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  have hnorm_le_l1 : ‖I s ω‖ ≤ ∑ i : n, |(I s ω).ofLp i| := by
    have hsq : ‖I s ω‖ ^ 2 ≤ (∑ i : n, |(I s ω).ofLp i|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : n, ‖(I s ω).ofLp i‖ ^ 2
          = ∑ i : n, |(I s ω).ofLp i| ^ 2 :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs]
        _ ≤ (∑ i : n, |(I s ω).ofLp i|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
    simpa only [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] using Real.sqrt_le_sqrt hsq
  exact hnorm_le_l1.trans (Finset.sum_le_sum fun i _ ↦
    le_csSup (isCompact_Icc.image (hωi i).abs).bddAbove ⟨s, hs, rfl⟩)

/-- **Vector Doob `L²` maximal inequality** for `hW.vecItoIntegral Z` on `[0, T]`:
`E[(sup_{t ∈ [0, T]} ‖∫₀^t Z_s dW_s‖)²] ≤ 4 * ∫_{(0, T] × Ω} ‖Z_s‖² d(μ_T ⊗ P)`. -/
theorem integral_sq_sSup_norm_vecItoIntegral_le [Fintype n]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hZ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (Z s ω).ofLp i)) (T : ℝ≥0) :
    ∫ ω, (sSup ((fun t ↦ ‖hW.vecItoIntegral Z t ω‖) '' Set.Icc 0 T)) ^ 2 ∂P ≤
      4 * ∫ p, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let I := hW.vecItoIntegral Z
  let S_vec (ω : Ω) : ℝ := sSup ((fun t ↦ ‖I t ω‖) '' Set.Icc 0 T)
  let S_coord (i : n) (ω : Ω) : ℝ := sSup ((fun t ↦ |(I t ω).ofLp i|) '' Set.Icc 0 T)
  have hcI := hW.ae_continuous_vecItoIntegral hc hZ
  have hpw_le : ∀ᵐ ω ∂P, (S_vec ω) ^ 2 ≤ ∑ i : n, (S_coord i ω) ^ 2 := by
    filter_upwards [hcI, ae_all_iff.mpr fun i : n ↦ hW.ae_continuous_itoIntegral hc (hZ i)]
      with ω hω hωi
    have hnn : 0 ≤ ∑ i : n, (S_coord i ω) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsup_le : S_vec ω ≤ Real.sqrt (∑ i : n, (S_coord i ω) ^ 2) := by
      refine csSup_le ⟨‖I 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      change ‖I s ω‖ ≤ _
      rw [← Real.sqrt_sq (norm_nonneg (I s ω)), EuclideanSpace.norm_sq_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (le_csSup (isCompact_Icc.image (hωi i).abs).bddAbove ⟨s, hs, rfl⟩) 2
    have hnn_vec : 0 ≤ S_vec ω :=
      (norm_nonneg (I 0 ω)).trans
        (le_csSup (isCompact_Icc.image hω.norm).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    exact (pow_le_pow_left₀ hnn_vec hsup_le 2).trans_eq (Real.sq_sqrt hnn)
  calc ∫ ω, (S_vec ω) ^ 2 ∂P
      ≤ ∫ ω, (∑ i : n, (S_coord i ω) ^ 2) ∂P :=
        integral_mono_ae (hW.memLp_sSup_norm_vecItoIntegral hc hZ T).integrable_sq
          (integrable_finsetSum Finset.univ fun i _ ↦
            (hW.memLp_sSup_abs_itoIntegral hc (hZ i) T).integrable_sq) hpw_le
    _ = ∑ i : n, ∫ ω, (S_coord i ω) ^ 2 ∂P :=
        integral_finsetSum Finset.univ fun i _ ↦
          (hW.memLp_sSup_abs_itoIntegral hc (hZ i) T).integrable_sq
    _ ≤ ∑ i : n, 4 * ∫ p, ((Z p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure T).prod P) :=
        Finset.sum_le_sum fun i _ ↦ hW.integral_sq_sSup_abs_itoIntegral_le hc (hZ i) T
    _ = 4 * ∑ i : n, ∫ p, ((Z p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure T).prod P) := by
        rw [← Finset.mul_sum]
    _ = 4 * ∫ p, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by
        have hZ_eq : ∫ p, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) =
            ∑ i : n, ∫ p, ((Z p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure T).prod P) :=
          integral_norm_sq_euclidean_eq ((forall_brownianIntegrable_ofLp_iff.mp hZ).2 T)
        rw [hZ_eq]

/-- Vector Itô integral of `0` is indistinguishable from `0`. -/
theorem vecItoIntegral_zero_indist [Countable n] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    hW.vecItoIntegral (0 : ℝ≥0 → Ω → EuclideanSpace ℝ n) ≡ᵐ[P] 0 := by
  have hcoord : ∀ i : n, hW.itoIntegral (0 : ℝ≥0 → Ω → ℝ) ≡ᵐ[P] 0 :=
    fun _ ↦ hW.itoIntegral_zero_indist hc
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω t
  exact WithLp.ofLp_injective 2 (funext fun i ↦ hω i t)

/-- Additivity of `vecItoIntegral` up to indistinguishability. -/
theorem vecItoIntegral_add_indist [Countable n] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {Z₁ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hZ₁ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (Z₁ s ω).ofLp i))
    (hZ₂ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (Z₂ s ω).ofLp i)) :
    hW.vecItoIntegral (Z₁ + Z₂) ≡ᵐ[P] hW.vecItoIntegral Z₁ + hW.vecItoIntegral Z₂ := by
  have hcoord : ∀ i : n,
      hW.itoIntegral (fun s ω ↦ (Z₁ s ω).ofLp i + (Z₂ s ω).ofLp i) ≡ᵐ[P]
        hW.itoIntegral (fun s ω ↦ (Z₁ s ω).ofLp i) +
          hW.itoIntegral (fun s ω ↦ (Z₂ s ω).ofLp i) :=
    fun i ↦ hW.itoIntegral_add_indist hc (hZ₁ i) (hZ₂ i)
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω t
  apply WithLp.ofLp_injective 2
  ext i
  simpa only [vecItoIntegral_ofLp, Pi.add_apply, WithLp.ofLp_add] using hω i t

/-- Scalar-multiplication linearity of `vecItoIntegral` up to indistinguishability. -/
theorem vecItoIntegral_smul_indist [Countable n] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {Z : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hZ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (Z s ω).ofLp i)) (c : ℝ) :
    hW.vecItoIntegral (fun t ω ↦ c • Z t ω) ≡ᵐ[P] fun t ω ↦ c • hW.vecItoIntegral Z t ω := by
  have hcoord : ∀ i : n,
      hW.itoIntegral (fun s ω ↦ c * (Z s ω).ofLp i) ≡ᵐ[P]
        fun t ω ↦ c * hW.itoIntegral (fun s ω' ↦ (Z s ω').ofLp i) t ω :=
    fun i ↦ hW.itoIntegral_const_mul_indist hc (hZ i) c
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω t
  apply WithLp.ofLp_injective 2
  ext i
  simpa only [vecItoIntegral_ofLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using hω i t

/-- Subtraction linearity of `vecItoIntegral` up to indistinguishability. -/
theorem vecItoIntegral_sub_indist [Countable n] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {Z₁ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hZ₁ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (Z₁ s ω).ofLp i))
    (hZ₂ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (Z₂ s ω).ofLp i)) :
    hW.vecItoIntegral (Z₁ - Z₂) ≡ᵐ[P] hW.vecItoIntegral Z₁ - hW.vecItoIntegral Z₂ := by
  have hcoord : ∀ i : n,
      hW.itoIntegral (fun s ω ↦ (Z₁ s ω).ofLp i - (Z₂ s ω).ofLp i) ≡ᵐ[P]
        hW.itoIntegral (fun s ω ↦ (Z₁ s ω).ofLp i) -
          hW.itoIntegral (fun s ω ↦ (Z₂ s ω).ofLp i) :=
    fun i ↦ hW.itoIntegral_sub_indist hc (hZ₁ i) (hZ₂ i)
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω t
  apply WithLp.ofLp_injective 2
  ext i
  simpa only [vecItoIntegral_ofLp, Pi.sub_apply, WithLp.ofLp_sub] using hω i t

/-- Product-a.e. congruence of `vecItoIntegral` up to indistinguishability. -/
theorem vecItoIntegral_congr_indist [Finite n] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {Z₁ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hZ₁ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (Z₁ s ω).ofLp i))
    (hZ₂_pred : IsStronglyPredictable ℱ Z₂)
    (heq : ∀ T : ℝ≥0, Function.uncurry Z₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry Z₂) :
    hW.vecItoIntegral Z₁ ≡ᵐ[P] hW.vecItoIntegral Z₂ := by
  have hZ₂_coord := isStronglyPredictable_euclidean_iff.mp hZ₂_pred
  have hcoord : ∀ i : n,
      hW.itoIntegral (fun s ω ↦ (Z₁ s ω).ofLp i) ≡ᵐ[P]
        hW.itoIntegral (fun s ω ↦ (Z₂ s ω).ofLp i) := fun i ↦
    hW.itoIntegral_congr_indist hc (hZ₁ i) (hZ₂_coord i) fun T ↦
      (heq T).mono fun _ hω ↦ congrArg (fun v : EuclideanSpace ℝ n ↦ v.ofLp i) hω
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω t
  exact WithLp.ofLp_injective 2 (funext fun i ↦ hω i t)

/-- Deterministic horizon stopping of `vecItoIntegral` at `S : ℝ≥0`. -/
theorem vecItoIntegral_indicator_Iic_indist [Countable n] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {Z : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hZ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (Z s ω).ofLp i)) (S : ℝ≥0) :
    hW.vecItoIntegral (fun t ω ↦ if t ≤ S then Z t ω else 0) ≡ᵐ[P]
      fun t ω ↦ hW.vecItoIntegral Z (min t S) ω := by
  have hcoord : ∀ i : n,
      hW.itoIntegral (fun t ω ↦ if t ≤ S then (Z t ω).ofLp i else 0) ≡ᵐ[P]
        fun t ω ↦ hW.itoIntegral (fun s ω' ↦ (Z s ω').ofLp i) (min t S) ω :=
    fun i ↦ hW.itoIntegral_indicator_Iic_indist hc (hZ i) S
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω t
  apply WithLp.ofLp_injective 2
  ext i
  have hite : (if t ≤ S then Z t ω else 0).ofLp i = if t ≤ S then (Z t ω).ofLp i else 0 := by
    split_ifs <;> simp
  simpa only [vecItoIntegral_ofLp, hite] using by
    have := hω i t
    simpa only [apply_ite (fun v : EuclideanSpace ℝ n ↦ v.ofLp i), WithLp.ofLp_zero,
      Pi.zero_apply] using this

end VecItoIntegral

/-! ### 4. Vector (`EuclideanSpace ℝ n`) Martingale Representation -/

section VecMartingaleRepr

variable {Ω n : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **Uniqueness of vector representing integrand**: if `hW.vecItoIntegral Z₁ T =ᵐ[P]
hW.vecItoIntegral Z₂ T`, then `Z₁ = Z₂` `((timeMeasure T).prod P)`-a.e. -/
theorem vecBrownianIntegrable_ae_eq_of_vecItoIntegral_ae_eq [Countable n]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Z₁ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hZ₁ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (Z₁ s ω).ofLp i))
    (hZ₂ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (Z₂ s ω).ofLp i)) {T : ℝ≥0}
    (heq : hW.vecItoIntegral Z₁ T =ᵐ[P] hW.vecItoIntegral Z₂ T) :
    Function.uncurry Z₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry Z₂ := by
  have hcoord : ∀ i : n,
      Function.uncurry (fun s ω ↦ (Z₁ s ω).ofLp i) =ᵐ[(timeMeasure T).prod P]
        Function.uncurry (fun s ω ↦ (Z₂ s ω).ofLp i) := fun i ↦
    hW.brownianIntegrable_ae_eq_of_itoIntegral_ae_eq hc (hZ₁ i) (hZ₂ i)
      (heq.mono fun _ hω ↦ congrArg (fun v : EuclideanSpace ℝ n ↦ v.ofLp i) hω)
  filter_upwards [ae_all_iff.mpr hcoord] with ⟨t, ω⟩ hω
  exact WithLp.ofLp_injective 2 (funext hω)

/-- **Joint uniqueness of vector constant and integrand**. -/
theorem eq_and_ae_eq_of_const_add_vecItoIntegral_ae_eq [Countable n]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {c₁ c₂ : EuclideanSpace ℝ n} {Z₁ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hZ₁ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (Z₁ s ω).ofLp i))
    (hZ₂ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (Z₂ s ω).ofLp i)) {T : ℝ≥0}
    (heq : (fun ω ↦ c₁ + hW.vecItoIntegral Z₁ T ω) =ᵐ[P]
      fun ω ↦ c₂ + hW.vecItoIntegral Z₂ T ω) :
    c₁ = c₂ ∧ Function.uncurry Z₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry Z₂ := by
  have hcoord : ∀ i : n,
      c₁.ofLp i = c₂.ofLp i ∧
        Function.uncurry (fun s ω ↦ (Z₁ s ω).ofLp i) =ᵐ[(timeMeasure T).prod P]
          Function.uncurry (fun s ω ↦ (Z₂ s ω).ofLp i) := fun i ↦
    hW.eq_and_ae_eq_of_const_add_itoIntegral_ae_eq hc (hZ₁ i) (hZ₂ i)
      (heq.mono fun _ hω ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ n ↦ v.ofLp i) hω
        simpa only [WithLp.ofLp_add, Pi.add_apply, vecItoIntegral_ofLp] using this)
  refine ⟨WithLp.ofLp_injective 2 (funext fun i ↦ (hcoord i).1), ?_⟩
  filter_upwards [ae_all_iff.mpr fun i ↦ (hcoord i).2] with ⟨t, ω⟩ hω
  exact WithLp.ofLp_injective 2 (funext hω)

/-- **Conditional expectation process form** for a vector martingale representation on `[0, T]`. -/
theorem condExp_ae_eq_integral_add_vecItoIntegral_of_repr [Fintype n]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ξ : Ω → EuclideanSpace ℝ n} {Z : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hZ : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (Z s ω).ofLp i)) {T : ℝ≥0}
    (hrepr : ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + hW.vecItoIntegral Z T ω)
    {t : ℝ≥0} (ht : t ≤ T) :
    P[ξ | ℱ t] =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + hW.vecItoIntegral Z t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let c : EuclideanSpace ℝ n := ∫ ω', ξ ω' ∂P
  have hI_int : Integrable (hW.vecItoIntegral Z T) P :=
    (hW.memLp_vecItoIntegral hc hZ T).integrable one_le_two
  have h1 := condExp_congr_ae (m := ℱ t) hrepr
  have h2 : P[fun ω ↦ c + hW.vecItoIntegral Z T ω | ℱ t] =ᵐ[P]
      P[fun _ ↦ c | ℱ t] + P[hW.vecItoIntegral Z T | ℱ t] :=
    condExp_add (m := ℱ t) (integrable_const (μ := P) c) hI_int
  have h3 := (hW.martingale_vecItoIntegral hc hZ).condExp_ae_eq ht
  filter_upwards [h1, h2, h3] with ω h1ω h2ω h3ω
  rw [h1ω, h2ω, Pi.add_apply, condExp_const (ℱ.le t) c, h3ω]

/-- **Vector Brownian Martingale Representation Theorem (terminal form)** on any filtered Brownian
space satisfying `ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T`. -/
theorem exists_vecBrownianIntegrable_ae_eq_integral_add_vecItoIntegral [Fintype n]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {ξ : Ω → EuclideanSpace ℝ n} (hξm : StronglyMeasurable[ℱ T] ξ) (hξ2 : MemLp ξ 2 P) :
    ∃ Z : ℝ≥0 → Ω → EuclideanSpace ℝ n,
      (∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp i)) ∧
      (∀ t ω, T < t → Z t ω = 0) ∧
      ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + hW.vecItoIntegral Z T ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hex : ∀ i : n, ∃ z : ℝ≥0 → Ω → ℝ, BrownianIntegrable ℱ P z ∧
      (∀ t ω, T < t → z t ω = 0) ∧
      (fun ω ↦ (ξ ω).ofLp i) =ᵐ[P] fun ω ↦
        (∫ ω', (ξ ω').ofLp i ∂P) + hW.itoIntegral z T ω := fun i ↦
    hW.exists_brownianIntegrable_ae_eq_integral_add_itoIntegral hc hmeas hnat
      (stronglyMeasurable_euclidean_iff.mp hξm i) (memLp_two_euclidean_iff.mp hξ2 i)
  choose z hz_bi hz_zero hz_repr using hex
  let Z : ℝ≥0 → Ω → EuclideanSpace ℝ n := fun t ω ↦ WithLp.toLp 2 fun i ↦ z i t ω
  refine ⟨Z, hz_bi, fun t ω ht ↦ WithLp.ofLp_injective 2 (funext fun i ↦ hz_zero i t ω ht), ?_⟩
  have hint := hξ2.integrable one_le_two
  have hmean (i : n) : ∫ ω', (ξ ω').ofLp i ∂P = (∫ ω', ξ ω' ∂P).ofLp i := by
    simpa only [EuclideanSpace.proj, PiLp.proj_apply] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint
  filter_upwards [ae_all_iff.mpr hz_repr] with ω hω
  apply WithLp.ofLp_injective 2
  ext i
  simpa only [WithLp.ofLp_add, Pi.add_apply, vecItoIntegral_ofLp, Z, WithLp.ofLp_toLp,
    hmean i] using hω i

/-- **Vector Brownian Martingale Representation Theorem (conditional expectation form)** on any
filtered Brownian space satisfying `ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T`. -/
theorem exists_vecBrownianIntegrable_condExp_ae_eq [Fintype n]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {ξ : Ω → EuclideanSpace ℝ n} (hξm : StronglyMeasurable[ℱ T] ξ) (hξ2 : MemLp ξ 2 P) :
    ∃ Z : ℝ≥0 → Ω → EuclideanSpace ℝ n,
      (∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp i)) ∧
      (∀ t ω, T < t → Z t ω = 0) ∧
      ∀ t ≤ T, P[ξ | ℱ t] =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + hW.vecItoIntegral Z t ω := by
  obtain ⟨Z, hZ, hZ0, hrepr⟩ :=
    hW.exists_vecBrownianIntegrable_ae_eq_integral_add_vecItoIntegral hc hmeas hnat hξm hξ2
  exact ⟨Z, hZ, hZ0,
    fun _ ht ↦ hW.condExp_ae_eq_integral_add_vecItoIntegral_of_repr hc hZ hrepr ht⟩

/-- **Vector Brownian Martingale Representation Theorem (`L²`-martingale form)**: every
`EuclideanSpace ℝ n`-valued `(ℱ, P)`-martingale `M` with `M T ∈ L²(P)` is `P`-a.e. represented on
`[0, T]` as `E[M 0] + ∫_0^t Z_s dW_s`. -/
theorem exists_vecBrownianIntegrable_martingale_ae_eq [Fintype n]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {M : ℝ≥0 → Ω → EuclideanSpace ℝ n} (hM : Martingale M ℱ P) (hMT2 : MemLp (M T) 2 P) :
    ∃ Z : ℝ≥0 → Ω → EuclideanSpace ℝ n,
      (∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp i)) ∧
      (∀ t ω, T < t → Z t ω = 0) ∧
      ∀ t ≤ T, M t =ᵐ[P] fun ω ↦ (∫ ω', M 0 ω' ∂P) + hW.vecItoIntegral Z t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨Z, hZ, hZ0, hce⟩ :=
    hW.exists_vecBrownianIntegrable_condExp_ae_eq hc hmeas hnat (hM.stronglyAdapted T) hMT2
  have hmean : ∫ ω', M T ω' ∂P = ∫ ω', M 0 ω' ∂P := by
    have hset := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
    simpa only [Measure.restrict_univ] using hset.symm
  refine ⟨Z, hZ, hZ0, fun t ht ↦ ?_⟩
  filter_upwards [(hM.condExp_ae_eq ht).symm, hce t ht] with ω h1 h2
  rw [h1, h2, hmean]

/-- Canonical `EuclideanSpace ℝ n`-valued Brownian martingale representation integrand for `ξ` on
`[0, T]`, defined coordinatewise via `hW.martingaleReprIntegrand`. -/
@[expose] def vecMartingaleReprIntegrand (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (ξ : Ω → EuclideanSpace ℝ n) : ℝ≥0 → Ω → EuclideanSpace ℝ n :=
  fun t ω ↦ WithLp.toLp 2 fun i ↦ hW.martingaleReprIntegrand T (fun ω' ↦ (ξ ω').ofLp i) t ω

/-- Definitional unfolding of `vecMartingaleReprIntegrand`. -/
theorem vecMartingaleReprIntegrand_def (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (ξ : Ω → EuclideanSpace ℝ n) :
    hW.vecMartingaleReprIntegrand T ξ =
      fun t ω ↦ WithLp.toLp 2 fun i ↦
        hW.martingaleReprIntegrand T (fun ω' ↦ (ξ ω').ofLp i) t ω :=
  rfl

/-- Pointwise evaluation of `vecMartingaleReprIntegrand`. -/
theorem vecMartingaleReprIntegrand_apply (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (ξ : Ω → EuclideanSpace ℝ n) (t : ℝ≥0) (ω : Ω) :
    hW.vecMartingaleReprIntegrand T ξ t ω =
      WithLp.toLp 2 fun i ↦ hW.martingaleReprIntegrand T (fun ω' ↦ (ξ ω').ofLp i) t ω :=
  rfl

/-- Coordinate projection of `vecMartingaleReprIntegrand`. -/
@[simp, grind =]
theorem vecMartingaleReprIntegrand_ofLp (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (ξ : Ω → EuclideanSpace ℝ n) (t : ℝ≥0) (ω : Ω) (i : n) :
    (hW.vecMartingaleReprIntegrand T ξ t ω).ofLp i =
      hW.martingaleReprIntegrand T (fun ω' ↦ (ξ ω').ofLp i) t ω :=
  rfl

/-- `hW.vecMartingaleReprIntegrand T ξ` vanishes identically strictly after horizon `T`. -/
theorem vecMartingaleReprIntegrand_eq_zero_of_gt (hW : IsFilteredPreBrownianReal ℱ W P)
    (T : ℝ≥0) (ξ : Ω → EuclideanSpace ℝ n) {t : ℝ≥0} (ht : T < t) (ω : Ω) :
    hW.vecMartingaleReprIntegrand T ξ t ω = 0 :=
  WithLp.ofLp_injective 2 (funext fun i ↦
    hW.martingaleReprIntegrand_eq_zero_of_gt T (fun ω' ↦ (ξ ω').ofLp i) ht ω)

/-- Every coordinate of `hW.vecMartingaleReprIntegrand T ξ` is `BrownianIntegrable ℱ P`. -/
theorem forall_brownianIntegrable_vecMartingaleReprIntegrand
    (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0) (ξ : Ω → EuclideanSpace ℝ n) (i : n) :
    BrownianIntegrable ℱ P (fun t ω ↦ (hW.vecMartingaleReprIntegrand T ξ t ω).ofLp i) :=
  hW.brownianIntegrable_martingaleReprIntegrand T (fun ω' ↦ (ξ ω').ofLp i)

/-- `hW.vecMartingaleReprIntegrand T ξ` is strongly predictable for `ℱ`. -/
theorem isStronglyPredictable_vecMartingaleReprIntegrand [Finite n]
    (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0) (ξ : Ω → EuclideanSpace ℝ n) :
    IsStronglyPredictable ℱ (hW.vecMartingaleReprIntegrand T ξ) :=
  isStronglyPredictable_euclidean_iff.mpr fun i ↦
    (hW.forall_brownianIntegrable_vecMartingaleReprIntegrand T ξ i).isStronglyPredictable

/-- On every finite horizon `S : ℝ≥0`, `hW.vecMartingaleReprIntegrand T ξ` belongs to
`L²((timeMeasure S).prod P; EuclideanSpace ℝ n)`. -/
theorem memLp_vecMartingaleReprIntegrand_timeMeasure [Fintype n]
    (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0) (ξ : Ω → EuclideanSpace ℝ n) (S : ℝ≥0) :
    MemLp (Function.uncurry (hW.vecMartingaleReprIntegrand T ξ)) 2 ((timeMeasure S).prod P) :=
  (forall_brownianIntegrable_ofLp_iff.mp
    (hW.forall_brownianIntegrable_vecMartingaleReprIntegrand T ξ)).2 S

/-- Terminal representation identity for `hW.vecMartingaleReprIntegrand T ξ`. -/
theorem vecMartingaleReprIntegrand_ae_eq [Fintype n] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hmeas : ∀ t, StronglyMeasurable (W t))
    {T : ℝ≥0} (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {ξ : Ω → EuclideanSpace ℝ n} (hξm : StronglyMeasurable[ℱ T] ξ) (hξ2 : MemLp ξ 2 P) :
    ξ =ᵐ[P] fun ω ↦
      (∫ ω', ξ ω' ∂P) + hW.vecItoIntegral (hW.vecMartingaleReprIntegrand T ξ) T ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hint := hξ2.integrable one_le_two
  have hmean (i : n) : ∫ ω', (ξ ω').ofLp i ∂P = (∫ ω', ξ ω' ∂P).ofLp i := by
    simpa only [EuclideanSpace.proj, PiLp.proj_apply] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint
  have hcoord : ∀ i : n, (fun ω ↦ (ξ ω).ofLp i) =ᵐ[P] fun ω ↦
      (∫ ω', ξ ω' ∂P).ofLp i +
        (hW.vecItoIntegral (hW.vecMartingaleReprIntegrand T ξ) T ω).ofLp i := fun i ↦ by
    simpa only [vecItoIntegral_ofLp, vecMartingaleReprIntegrand_ofLp, hmean i] using
      hW.martingaleReprIntegrand_ae_eq hc hmeas hnat
        (stronglyMeasurable_euclidean_iff.mp hξm i) (memLp_two_euclidean_iff.mp hξ2 i)
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  exact WithLp.ofLp_injective 2 (funext hω)

/-- Conditional expectation process identity for `hW.vecMartingaleReprIntegrand T ξ` (`t ≤ T`). -/
theorem vecMartingaleReprIntegrand_condExp_ae_eq [Fintype n]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {ξ : Ω → EuclideanSpace ℝ n} (hξm : StronglyMeasurable[ℱ T] ξ) (hξ2 : MemLp ξ 2 P)
    {t : ℝ≥0} (ht : t ≤ T) :
    P[ξ | ℱ t] =ᵐ[P] fun ω ↦
      (∫ ω', ξ ω' ∂P) + hW.vecItoIntegral (hW.vecMartingaleReprIntegrand T ξ) t ω :=
  hW.condExp_ae_eq_integral_add_vecItoIntegral_of_repr hc
    (hW.forall_brownianIntegrable_vecMartingaleReprIntegrand T ξ)
    (hW.vecMartingaleReprIntegrand_ae_eq hc hmeas hnat hξm hξ2) ht

/-- Uniqueness of `vecMartingaleReprIntegrand` against any coordinatewise `BrownianIntegrable`
representing process. -/
theorem vecMartingaleReprIntegrand_ae_eq_of_repr [Fintype n]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {T : ℝ≥0} {ξ : Ω → EuclideanSpace ℝ n} {Z : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hZ : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp i))
    (hrepr : ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + hW.vecItoIntegral Z T ω) :
    Function.uncurry (hW.vecMartingaleReprIntegrand T ξ) =ᵐ[(timeMeasure T).prod P]
      Function.uncurry Z := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hξ2 : MemLp ξ 2 P :=
    ((memLp_const _).add (hW.memLp_vecItoIntegral hc hZ T)).ae_eq hrepr.symm
  have hint := hξ2.integrable one_le_two
  have hmean (i : n) : ∫ ω', (ξ ω').ofLp i ∂P = (∫ ω', ξ ω' ∂P).ofLp i := by
    simpa only [EuclideanSpace.proj, PiLp.proj_apply] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint
  have hcoord : ∀ i : n,
      Function.uncurry (fun t ω ↦ (hW.vecMartingaleReprIntegrand T ξ t ω).ofLp i)
          =ᵐ[(timeMeasure T).prod P]
        Function.uncurry (fun t ω ↦ (Z t ω).ofLp i) := fun i ↦ by
    refine hW.martingaleReprIntegrand_ae_eq_of_repr hc (hZ i) ?_
    filter_upwards [hrepr] with ω hω
    have := congrArg (fun v : EuclideanSpace ℝ n ↦ v.ofLp i) hω
    simpa only [WithLp.ofLp_add, Pi.add_apply, vecItoIntegral_ofLp, hmean i] using this
  filter_upwards [ae_all_iff.mpr hcoord] with ⟨t, ω⟩ hω
  exact WithLp.ofLp_injective 2 (funext hω)

/-- `P`-a.e. equal vector terminal functionals have `((timeMeasure T).prod P)`-a.e. equal
canonical representing integrands. -/
theorem vecMartingaleReprIntegrand_congr_ae [Fintype n] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hmeas : ∀ t, StronglyMeasurable (W t))
    {T : ℝ≥0} (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ n} (hξ₁m : StronglyMeasurable[ℱ T] ξ₁) (hξ₁2 : MemLp ξ₁ 2 P)
    (heq : ξ₁ =ᵐ[P] ξ₂) :
    Function.uncurry (hW.vecMartingaleReprIntegrand T ξ₁) =ᵐ[(timeMeasure T).prod P]
      Function.uncurry (hW.vecMartingaleReprIntegrand T ξ₂) := by
  have hrepr₂ : ξ₂ =ᵐ[P] fun ω ↦
      (∫ ω', ξ₂ ω' ∂P) + hW.vecItoIntegral (hW.vecMartingaleReprIntegrand T ξ₁) T ω := by
    rw [← integral_congr_ae heq]
    exact heq.symm.trans (hW.vecMartingaleReprIntegrand_ae_eq hc hmeas hnat hξ₁m hξ₁2)
  exact (hW.vecMartingaleReprIntegrand_ae_eq_of_repr hc
    (hW.forall_brownianIntegrable_vecMartingaleReprIntegrand T ξ₁) hrepr₂).symm

/-- Constant vector terminal payoffs have zero representing integrand `((timeMeasure T).prod
P)`-a.e. -/
theorem vecMartingaleReprIntegrand_const_ae_eq [Countable n] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (T : ℝ≥0) (c : EuclideanSpace ℝ n) :
    Function.uncurry (hW.vecMartingaleReprIntegrand T (fun _ ↦ c))
      =ᵐ[(timeMeasure T).prod P] 0 := by
  have hcoord : ∀ i : n,
      Function.uncurry (hW.martingaleReprIntegrand T (fun _ ↦ c.ofLp i))
        =ᵐ[(timeMeasure T).prod P] 0 := fun i ↦ hW.martingaleReprIntegrand_const_ae_eq hc T _
  filter_upwards [ae_all_iff.mpr hcoord] with ⟨t, ω⟩ hω
  exact WithLp.ofLp_injective 2 (funext fun i ↦ hω i)

/-- Additivity of `vecMartingaleReprIntegrand` up to `((timeMeasure T).prod P)`-a.e. equality. -/
theorem vecMartingaleReprIntegrand_add_ae_eq [Fintype n] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hmeas : ∀ t, StronglyMeasurable (W t))
    {T : ℝ≥0} (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ n}
    (hξ₁m : StronglyMeasurable[ℱ T] ξ₁) (hξ₁2 : MemLp ξ₁ 2 P)
    (hξ₂m : StronglyMeasurable[ℱ T] ξ₂) (hξ₂2 : MemLp ξ₂ 2 P) :
    Function.uncurry (hW.vecMartingaleReprIntegrand T (ξ₁ + ξ₂)) =ᵐ[(timeMeasure T).prod P]
      Function.uncurry
        (hW.vecMartingaleReprIntegrand T ξ₁ + hW.vecMartingaleReprIntegrand T ξ₂) := by
  have hcoord : ∀ i : n,
      Function.uncurry (hW.martingaleReprIntegrand T
          (fun ω ↦ (ξ₁ ω).ofLp i + (ξ₂ ω).ofLp i)) =ᵐ[(timeMeasure T).prod P]
        Function.uncurry (hW.martingaleReprIntegrand T (fun ω ↦ (ξ₁ ω).ofLp i) +
          hW.martingaleReprIntegrand T (fun ω ↦ (ξ₂ ω).ofLp i)) := fun i ↦
    hW.martingaleReprIntegrand_add_ae_eq hc hmeas hnat
      (stronglyMeasurable_euclidean_iff.mp hξ₁m i) (memLp_two_euclidean_iff.mp hξ₁2 i)
      (stronglyMeasurable_euclidean_iff.mp hξ₂m i) (memLp_two_euclidean_iff.mp hξ₂2 i)
  filter_upwards [ae_all_iff.mpr hcoord] with ⟨t, ω⟩ hω
  apply WithLp.ofLp_injective 2
  ext i
  simpa only [Function.uncurry_apply_pair, vecMartingaleReprIntegrand_ofLp, Pi.add_apply,
    WithLp.ofLp_add] using hω i

/-- Scalar-multiplication linearity of `vecMartingaleReprIntegrand` up to
`((timeMeasure T).prod P)`-a.e. equality. -/
theorem vecMartingaleReprIntegrand_const_mul_ae_eq [Fintype n]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {ξ : Ω → EuclideanSpace ℝ n} (hξm : StronglyMeasurable[ℱ T] ξ) (hξ2 : MemLp ξ 2 P)
    (a : ℝ) :
    Function.uncurry (hW.vecMartingaleReprIntegrand T (fun ω ↦ a • ξ ω))
        =ᵐ[(timeMeasure T).prod P]
      Function.uncurry (fun t ω ↦ a • hW.vecMartingaleReprIntegrand T ξ t ω) := by
  have hcoord : ∀ i : n,
      Function.uncurry (hW.martingaleReprIntegrand T
          (fun ω ↦ a * (ξ ω).ofLp i)) =ᵐ[(timeMeasure T).prod P]
        Function.uncurry (fun t ω ↦
          a * hW.martingaleReprIntegrand T (fun ω' ↦ (ξ ω').ofLp i) t ω) := fun i ↦
    hW.martingaleReprIntegrand_const_mul_ae_eq hc hmeas hnat
      (stronglyMeasurable_euclidean_iff.mp hξm i) (memLp_two_euclidean_iff.mp hξ2 i) a
  filter_upwards [ae_all_iff.mpr hcoord] with ⟨t, ω⟩ hω
  apply WithLp.ofLp_injective 2
  ext i
  simpa only [Function.uncurry_apply_pair, vecMartingaleReprIntegrand_ofLp, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul] using hω i

end VecMartingaleRepr

end TauCeti.Probability.IsFilteredPreBrownianReal

namespace ProbabilityTheory.IsBrownianReal

variable {Ω n : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- **Vector Martingale Representation Theorem on the usual augmented Brownian filtration**:
every `((Filtration.natural W hmeas).nullAugment P).rightCont T`-strongly measurable
`ξ : NullMeasurableSpace Ω P → EuclideanSpace ℝ n` in `L²(P.completion)` is represented
`P.completion`-a.e. as `E[ξ] + ∫_0^T Z_s dW_s`. -/
theorem exists_vecBrownianIntegrable_usualNatural [Fintype n]
    (hW : IsBrownianReal W P) (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    {ξ : NullMeasurableSpace Ω P → EuclideanSpace ℝ n}
    (hξm : StronglyMeasurable[((Filtration.natural W hmeas).nullAugment P).rightCont T] ξ)
    (hξ2 : MemLp ξ 2 P.completion) :
    ∃ Z : ℝ≥0 → NullMeasurableSpace Ω P → EuclideanSpace ℝ n,
      (∀ i : n, BrownianIntegrable ((Filtration.natural W hmeas).nullAugment P).rightCont
        P.completion (fun t ω ↦ (Z t ω).ofLp i)) ∧
      (∀ t ω, T < t → Z t ω = 0) ∧
      ξ =ᵐ[P.completion] fun ω ↦ (∫ ω', ξ ω' ∂P.completion) +
        (hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural hmeas).vecItoIntegral Z T ω :=
  (hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural
    hmeas).exists_vecBrownianIntegrable_ae_eq_integral_add_vecItoIntegral
    (P.ae_completion.symm ▸ hW.cont)
    (fun t ↦ (hmeas t).mono le_eventuallyMeasurableSpace)
    (MeasureTheory.Filtration.natural_nullAugment_rightCont_le hW hmeas T) hξm hξ2

/-- **Vector conditional expectation form on the usual augmented Brownian filtration**. -/
theorem exists_vecBrownianIntegrable_condExp_usualNatural [Fintype n]
    (hW : IsBrownianReal W P) (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    {ξ : NullMeasurableSpace Ω P → EuclideanSpace ℝ n}
    (hξm : StronglyMeasurable[((Filtration.natural W hmeas).nullAugment P).rightCont T] ξ)
    (hξ2 : MemLp ξ 2 P.completion) :
    ∃ Z : ℝ≥0 → NullMeasurableSpace Ω P → EuclideanSpace ℝ n,
      (∀ i : n, BrownianIntegrable ((Filtration.natural W hmeas).nullAugment P).rightCont
        P.completion (fun t ω ↦ (Z t ω).ofLp i)) ∧
      (∀ t ω, T < t → Z t ω = 0) ∧
      ∀ t ≤ T, P.completion[ξ | ((Filtration.natural W hmeas).nullAugment P).rightCont t]
        =ᵐ[P.completion] fun ω ↦ (∫ ω', ξ ω' ∂P.completion) +
          (hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural hmeas).vecItoIntegral
            Z t ω :=
  (hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural
    hmeas).exists_vecBrownianIntegrable_condExp_ae_eq
    (P.ae_completion.symm ▸ hW.cont)
    (fun t ↦ (hmeas t).mono le_eventuallyMeasurableSpace)
    (MeasureTheory.Filtration.natural_nullAugment_rightCont_le hW hmeas T) hξm hξ2

/-- **Vector `L²`-martingale representation on the usual augmented Brownian filtration**. -/
theorem exists_vecBrownianIntegrable_martingale_usualNatural [Fintype n]
    (hW : IsBrownianReal W P) (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    {M : ℝ≥0 → NullMeasurableSpace Ω P → EuclideanSpace ℝ n}
    (hM : Martingale M ((Filtration.natural W hmeas).nullAugment P).rightCont P.completion)
    (hMT2 : MemLp (M T) 2 P.completion) :
    ∃ Z : ℝ≥0 → NullMeasurableSpace Ω P → EuclideanSpace ℝ n,
      (∀ i : n, BrownianIntegrable ((Filtration.natural W hmeas).nullAugment P).rightCont
        P.completion (fun t ω ↦ (Z t ω).ofLp i)) ∧
      (∀ t ω, T < t → Z t ω = 0) ∧
      ∀ t ≤ T, M t =ᵐ[P.completion] fun ω ↦ (∫ ω', M 0 ω' ∂P.completion) +
        (hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural hmeas).vecItoIntegral
          Z t ω :=
  (hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural
    hmeas).exists_vecBrownianIntegrable_martingale_ae_eq
    (P.ae_completion.symm ▸ hW.cont)
    (fun t ↦ (hmeas t).mono le_eventuallyMeasurableSpace)
    (MeasureTheory.Filtration.natural_nullAugment_rightCont_le hW hmeas T) hM hMT2

/-- Terminal representation identity for `vecMartingaleReprIntegrand` on the usual augmented
Brownian filtration. -/
theorem vecMartingaleReprIntegrand_usualNatural_ae_eq [Fintype n]
    (hW : IsBrownianReal W P) (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    {ξ : NullMeasurableSpace Ω P → EuclideanSpace ℝ n}
    (hξm : StronglyMeasurable[((Filtration.natural W hmeas).nullAugment P).rightCont T] ξ)
    (hξ2 : MemLp ξ 2 P.completion) :
    ξ =ᵐ[P.completion] fun ω ↦ (∫ ω', ξ ω' ∂P.completion) +
      (hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural hmeas).vecItoIntegral
        ((hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural
          hmeas).vecMartingaleReprIntegrand T ξ) T ω :=
  (hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural
    hmeas).vecMartingaleReprIntegrand_ae_eq
    (P.ae_completion.symm ▸ hW.cont)
    (fun t ↦ (hmeas t).mono le_eventuallyMeasurableSpace)
    (MeasureTheory.Filtration.natural_nullAugment_rightCont_le hW hmeas T) hξm hξ2

/-- Conditional expectation process identity for `vecMartingaleReprIntegrand` on the usual
augmented Brownian filtration (`t ≤ T`). -/
theorem vecMartingaleReprIntegrand_usualNatural_condExp_ae_eq [Fintype n]
    (hW : IsBrownianReal W P) (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    {ξ : NullMeasurableSpace Ω P → EuclideanSpace ℝ n}
    (hξm : StronglyMeasurable[((Filtration.natural W hmeas).nullAugment P).rightCont T] ξ)
    (hξ2 : MemLp ξ 2 P.completion) {t : ℝ≥0} (ht : t ≤ T) :
    P.completion[ξ | ((Filtration.natural W hmeas).nullAugment P).rightCont t]
      =ᵐ[P.completion] fun ω ↦ (∫ ω', ξ ω' ∂P.completion) +
        (hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural hmeas).vecItoIntegral
          ((hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural
            hmeas).vecMartingaleReprIntegrand T ξ) t ω :=
  (hW.isFilteredPreBrownianReal_rightCont_nullAugment_natural
    hmeas).vecMartingaleReprIntegrand_condExp_ae_eq
    (P.ae_completion.symm ▸ hW.cont)
    (fun t ↦ (hmeas t).mono le_eventuallyMeasurableSpace)
    (MeasureTheory.Filtration.natural_nullAugment_rightCont_le hW hmeas T) hξm hξ2 ht

end ProbabilityTheory.IsBrownianReal

/-! ### 5. Domain-Authentic `[Nontrivial]` Witnesses -/

namespace ProbabilityTheory

/-- **Positive witness on the usual augmented Wiener space in `EuclideanSpace ℝ (Fin 2)`**:
for `ξ ω = (W T ω, -2 * W T ω)`, one has `E[ξ] = 0`, the canonical vector representing integrand
`hW.vecMartingaleReprIntegrand T ξ` agrees `((timeMeasure T).prod P)`-a.e. with `(1, -2)`, and
`ξ =ᵐ[P] E[ξ] + ∫_0^T Z_s dW_s`. -/
theorem exists_vec_brownian_martingale_repr_usualNatural (T : ℝ≥0) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (hW : IsFilteredPreBrownianReal ℱ W P) (ξ : Ω → EuclideanSpace ℝ (Fin 2)),
      Nontrivial Ω ∧ ℱ.IsRightContinuous ∧ ℱ.IsComplete P ∧
      (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      (∫ ω, ξ ω ∂P = 0) ∧
      (Function.uncurry (hW.vecMartingaleReprIntegrand T ξ) =ᵐ[(timeMeasure T).prod P]
        fun _ ↦ WithLp.toLp 2 ![1, -2]) ∧
      ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) +
        hW.vecItoIntegral (hW.vecMartingaleReprIntegrand T ξ) T ω := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hP_prob : IsProbabilityMeasure (stdWienerInfinitePi.completion) :=
    ⟨(stdWienerInfinitePi.completion_apply Set.univ).trans measure_univ⟩
  let hW :=
    isBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_rightCont_nullAugment_natural hm
  let W : ℝ≥0 → NullMeasurableSpace (ℕ → C(unitInterval, ℝ)) stdWienerInfinitePi → ℝ :=
    fun t ω ↦ gluedWienerProcess t ω
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi.completion, Continuous (fun t ↦ W t ω) :=
    .of_forall continuous_gluedWienerProcess
  have hcomp :
      (((Filtration.natural gluedWienerProcess hm).nullAugment
        stdWienerInfinitePi).rightCont).IsComplete stdWienerInfinitePi.completion :=
    ⟨fun s hs t ↦ Filtration.le_rightCont _ t _
      (Filtration.measurableSet_nullAugment_of_null _ stdWienerInfinitePi t
        ((stdWienerInfinitePi.completion_apply s).symm.trans hs))⟩
  let Z0 : ℝ≥0 → NullMeasurableSpace (ℕ → C(unitInterval, ℝ)) stdWienerInfinitePi →
      EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ↦ WithLp.toLp 2 ![1, -2]
  have hZ0 : ∀ i : Fin 2, BrownianIntegrable
      ((Filtration.natural gluedWienerProcess hm).nullAugment stdWienerInfinitePi).rightCont
      stdWienerInfinitePi.completion (fun t ω ↦ (Z0 t ω).ofLp i) := fun i ↦
    (brownianIntegrable_const_iff (P := stdWienerInfinitePi.completion)).mpr
      ⟨stronglyMeasurable_const, memLp_const _⟩
  have hW_int : hW.itoIntegral 1 T =ᵐ[stdWienerInfinitePi.completion] W T :=
    ((hW.itoIntegral_one_indist hc).ae_eq_eval T).mono fun ω hω ↦ by
      simpa [W, gluedWienerProcess_zero] using hω
  let ξ : NullMeasurableSpace (ℕ → C(unitInterval, ℝ)) stdWienerInfinitePi →
      EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ WithLp.toLp 2 ![W T ω, -2 * W T ω]
  have hI_ξ : hW.vecItoIntegral Z0 T =ᵐ[stdWienerInfinitePi.completion] ξ := by
    have h0 : hW.itoIntegral (fun t ω ↦ (Z0 t ω).ofLp 0) T
        =ᵐ[stdWienerInfinitePi.completion] fun ω ↦ W T ω := by
      have heq1 : (fun t ω ↦ (Z0 t ω).ofLp 0) =
          (1 : ℝ≥0 → NullMeasurableSpace (ℕ → C(unitInterval, ℝ)) stdWienerInfinitePi → ℝ) :=
        rfl
      rw [heq1]
      exact hW_int
    have h1_mul : hW.itoIntegral (fun t ω ↦ (Z0 t ω).ofLp 1) T
        =ᵐ[stdWienerInfinitePi.completion] fun ω ↦ -2 * W T ω := by
      have hbi1 : BrownianIntegrable
          ((Filtration.natural gluedWienerProcess hm).nullAugment stdWienerInfinitePi).rightCont
          stdWienerInfinitePi.completion
          (1 : ℝ≥0 → NullMeasurableSpace (ℕ → C(unitInterval, ℝ)) stdWienerInfinitePi → ℝ) :=
        (brownianIntegrable_const_iff (P := stdWienerInfinitePi.completion)).mpr
          ⟨stronglyMeasurable_const, memLp_const 1⟩
      have hconst := (hW.itoIntegral_const_mul_indist hc hbi1 (-2)).ae_eq_eval T
      have hZ1 : (fun t ω ↦ (Z0 t ω).ofLp 1) = fun t ω ↦ (-2 : ℝ) *
          (1 : ℝ≥0 → NullMeasurableSpace (ℕ → C(unitInterval, ℝ)) stdWienerInfinitePi → ℝ)
            t ω := by
        ext _ _; simp [Z0]
      filter_upwards [hconst, hW_int] with ω h1 h2
      rw [hZ1, h1]
      exact congrArg (-2 * ·) h2
    filter_upwards [h0, h1_mul] with ω ha hb
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i
    · change hW.itoIntegral (fun t ω' ↦ (Z0 t ω').ofLp 0) T ω = W T ω
      exact ha
    · change hW.itoIntegral (fun t ω' ↦ (Z0 t ω').ofLp 1) T ω = -2 * W T ω
      exact hb
  have hmean : ∫ ω, ξ ω ∂stdWienerInfinitePi.completion = 0 := by
    rw [← integral_congr_ae hI_ξ]
    exact hW.integral_vecItoIntegral_eq_zero hc hZ0 T
  have hrepr_Z0 : ξ =ᵐ[stdWienerInfinitePi.completion] fun ω ↦
      (∫ ω', ξ ω' ∂stdWienerInfinitePi.completion) + hW.vecItoIntegral Z0 T ω := by
    rw [hmean]
    exact hI_ξ.symm.mono fun _ hω ↦ by dsimp only; rw [zero_add, hω]
  have hξm : StronglyMeasurable[
      ((Filtration.natural gluedWienerProcess hm).nullAugment stdWienerInfinitePi).rightCont T]
      ξ :=
    stronglyMeasurable_euclidean_iff.mpr fun i ↦ by
      fin_cases i
      · exact ((hW.adapted T).stronglyMeasurable).mono le_rfl
      · exact ((hW.adapted T).stronglyMeasurable.const_mul (-2)).mono le_rfl
  have hξ2 : MemLp ξ 2 stdWienerInfinitePi.completion :=
    (hW.memLp_vecItoIntegral hc hZ0 T).ae_eq hI_ξ
  have hmeas' : ∀ t, StronglyMeasurable (W t) :=
    fun t ↦ (hm t).mono le_eventuallyMeasurableSpace
  refine ⟨NullMeasurableSpace (ℕ → C(unitInterval, ℝ)) stdWienerInfinitePi, inferInstance,
    stdWienerInfinitePi.completion, hP_prob,
    ((Filtration.natural gluedWienerProcess hm).nullAugment stdWienerInfinitePi).rightCont,
    W, hW, ξ,
    ⟨fun _ ↦ ContinuousMap.const unitInterval (0 : ℝ),
      fun _ ↦ ContinuousMap.const unitInterval (1 : ℝ),
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    ⟨(Filtration.rightCont_self _).le⟩, hcomp, continuous_gluedWienerProcess, hmean,
    hW.vecMartingaleReprIntegrand_ae_eq_of_repr hc hZ0 hrepr_Z0,
    hW.vecMartingaleReprIntegrand_ae_eq hc hmeas'
      (MeasureTheory.Filtration.natural_nullAugment_rightCont_le
        isBrownianReal_gluedWienerProcess hm T) hξm hξ2⟩

private lemma not_representable_of_initial_rademacher
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ p ∂P, Continuous (fun t ↦ W t p))
    {ξ : Ω → ℝ} (hξ0 : StronglyMeasurable[ℱ 0] ξ) (hξ2 : MemLp ξ 2 P)
    (hξ_mean : ∫ p, ξ p ∂P = 0) (hξ_sq : ∫ p, ξ p ^ 2 ∂P = 1) :
    ¬ ∃ (c : ℝ) (Z : ℝ≥0 → Ω → ℝ), BrownianIntegrable ℱ P Z ∧
      ξ =ᵐ[P] fun ω ↦ c + hW.itoIntegral Z 1 ω := by
  rintro ⟨c, Z, hZ, hrepr⟩
  have hc0 : c = 0 := by
    have hint := integral_congr_ae hrepr
    rw [hξ_mean, integral_add (integrable_const c)
      ((hW.memLp_itoIntegral hc hZ 1).integrable one_le_two),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      hW.integral_itoIntegral_eq_zero hc hZ 1, add_zero] at hint
    exact hint.symm
  have horth : ∫ p, ξ p * hW.itoIntegral Z 1 p ∂P = 0 := by
    have hI_int := (hW.memLp_itoIntegral hc hZ 1).integrable one_le_two
    have hmul_int := hξ2.integrable_mul (hW.memLp_itoIntegral hc hZ 1)
    have hce0 : P[ξ * hW.itoIntegral Z 1 | ℱ 0] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ 0) hξ0 hmul_int hI_int,
        (hW.martingale_itoIntegral hc hZ).condExp_ae_eq (zero_le : (0 : ℝ≥0) ≤ 1),
        hW.itoIntegral_zero_ae_eq hc hZ] with p h1 h2 h0
      rw [h1, Pi.mul_apply, h2, h0, Pi.zero_apply, mul_zero]
    change ∫ p, (ξ * hW.itoIntegral Z 1) p ∂P = 0
    rw [← integral_condExp (ℱ.le 0), integral_congr_ae hce0, integral_const, smul_zero]
  have hsq0 : ∫ p, ξ p ^ 2 ∂P = 0 := by
    rw [← horth]
    exact integral_congr_ae (hrepr.mono fun p hp ↦ by
      dsimp only at hp ⊢; rw [hp, hc0, zero_add]; ring)
  linarith

/-- **Sharpness counterexample on a usual augmented enlarged filtration**: enlarging the natural
Brownian filtration by an independent fair coin flip and then passing to the usual augmentation
(both `P`-complete and right-continuous) still breaks martingale representation. -/
theorem exists_not_representable_usual_enlarged_filtration :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (hW : IsFilteredPreBrownianReal ℱ W P) (ξ : Ω → ℝ),
      Nontrivial Ω ∧ ℱ.IsRightContinuous ∧ ℱ.IsComplete P ∧
      (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      StronglyMeasurable[ℱ 1] ξ ∧ MemLp ξ 2 P ∧
      ¬ ∃ (c : ℝ) (Z : ℝ≥0 → Ω → ℝ), BrownianIntegrable ℱ P Z ∧
        ξ =ᵐ[P] fun ω ↦ c + hW.itoIntegral Z 1 ω := by
  let Ω₁ := ℕ → C(unitInterval, ℝ)
  let P₁ : Measure Ω₁ := stdWienerInfinitePi
  let P₂ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hP₂_prob : IsProbabilityMeasure P₂ := ⟨by
    simp only [P₂, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  let Ω₀ := Ω₁ × Bool
  let P₀ : Measure Ω₀ := P₁.prod P₂
  have hm₁ : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ₁ := Filtration.natural gluedWienerProcess hm₁
  let hW₁ := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm₁
  let W₀ : ℝ≥0 → Ω₀ → ℝ := fun t p ↦ gluedWienerProcess t p.1
  let ℱ₀ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀) :=
    { seq := fun t ↦ (ℱ₁ t).comap Prod.fst ⊔ MeasurableSpace.comap Prod.snd inferInstance
      mono' := fun _ _ hst ↦ sup_le_sup_right (MeasurableSpace.comap_mono (ℱ₁.mono hst)) _
      le' := fun t ↦ sup_le ((MeasurableSpace.comap_mono (ℱ₁.le t)).trans measurable_fst.comap_le)
        measurable_snd.comap_le }
  have hW_pre : IsPreBrownianReal W₀ P₀ := by
    have hmap : Measure.map Prod.fst P₀ = P₁ := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    refine ⟨fun I ↦ ?_⟩
    have hmeas_res : Measurable (fun ω : Ω₁ ↦ I.restrict fun x ↦ gluedWienerProcess x ω) :=
      measurable_pi_iff.mpr fun i ↦ (hm₁ i).measurable
    have hcomp : (fun p : Ω₀ ↦ I.restrict fun x ↦ W₀ x p) =
        (fun ω : Ω₁ ↦ I.restrict fun x ↦ gluedWienerProcess x ω) ∘ Prod.fst := rfl
    refine ⟨hmeas_res.aemeasurable.comp_measurable measurable_fst, ?_⟩
    rw [hcomp, ← Measure.map_map hmeas_res measurable_fst, hmap]
    exact (hW₁.toIsPreBrownianReal.hasLaw I).map_eq
  have hW₀ : IsFilteredPreBrownianReal ℱ₀ W₀ P₀ :=
    { toIsPreBrownianReal := hW_pre
      adapted := fun t ↦ ((hW₁.adapted t).comp (comap_measurable Prod.fst)).mono le_sup_left le_rfl
      indep_sub := fun s t hst ↦ by
        let 𝒞₁ : Set (Set Ω₀) := {E | ∃ A, MeasurableSet[MeasurableSpace.comap
          (gluedWienerProcess t - gluedWienerProcess s) inferInstance] A ∧ E = Prod.fst ⁻¹' A}
        let 𝒞₂ : Set (Set Ω₀) := {E | ∃ A B, MeasurableSet[ℱ₁ s] A ∧ MeasurableSet B ∧ E = A ×ˢ B}
        have hgen₁ : MeasurableSpace.comap (W₀ t - W₀ s) inferInstance =
            MeasurableSpace.generateFrom 𝒞₁ := by
          apply le_antisymm
          · rintro _ ⟨U, hU, rfl⟩
            exact MeasurableSpace.measurableSet_generateFrom
              ⟨(gluedWienerProcess t - gluedWienerProcess s) ⁻¹' U, ⟨U, hU, rfl⟩, rfl⟩
          · refine MeasurableSpace.generateFrom_le ?_
            rintro _ ⟨_, ⟨U, hU, rfl⟩, rfl⟩; exact ⟨U, hU, rfl⟩
        have hgen₂ : ℱ₀ s = MeasurableSpace.generateFrom 𝒞₂ := by
          apply le_antisymm
          · refine sup_le ?_ ?_
            · rintro _ ⟨A, hA, rfl⟩
              exact MeasurableSpace.measurableSet_generateFrom
                ⟨A, Set.univ, hA, MeasurableSet.univ, (Set.prod_univ).symm⟩
            · rintro _ ⟨B, hB, rfl⟩
              exact MeasurableSpace.measurableSet_generateFrom
                ⟨Set.univ, B, @MeasurableSet.univ Ω₁ (ℱ₁ s), hB, (Set.univ_prod).symm⟩
          · refine MeasurableSpace.generateFrom_le ?_
            rintro _ ⟨A, B, hA, hB, rfl⟩
            exact ((le_sup_left : (ℱ₁ s).comap Prod.fst ≤ ℱ₀ s) _ ⟨A, hA, rfl⟩).inter
              ((le_sup_right : MeasurableSpace.comap Prod.snd inferInstance ≤ ℱ₀ s) _ ⟨B, hB, rfl⟩)
        have hpi₁ : IsPiSystem 𝒞₁ := by
          rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ _
          exact ⟨A₁ ∩ A₂, hA₁.inter hA₂, rfl⟩
        have hpi₂ : IsPiSystem 𝒞₂ := by
          rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
          exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, Set.prod_inter_prod⟩
        have hind_sets : IndepSets 𝒞₁ 𝒞₂ P₀ := by
          rw [IndepSets_iff]
          rintro _ _ ⟨A₁, hA₁, rfl⟩ ⟨A₂, B₂, hA₂, hB₂, rfl⟩
          have hind_eq : P₁ (A₁ ∩ A₂) = P₁ A₁ * P₁ A₂ :=
            (Indep_iff _ _ _).mp (hW₁.indep_sub hst) A₁ A₂ hA₁ hA₂
          rw [show Prod.fst ⁻¹' A₁ ∩ (A₂ ×ˢ B₂) = (A₁ ∩ A₂) ×ˢ B₂ by
              ext ⟨_, _⟩; simp [and_assoc],
            show Prod.fst ⁻¹' A₁ = A₁ ×ˢ (Set.univ : Set Bool) by ext ⟨_, _⟩; simp,
            Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, hind_eq, measure_univ, mul_one]
          ring
        exact hind_sets.indep
          (((hm₁ t).measurable.sub (hm₁ s).measurable).comp measurable_fst).comap_le (ℱ₀.le s)
          hpi₁ hpi₂ hgen₁ hgen₂ }
  have hP_prob : IsProbabilityMeasure P₀.completion :=
    ⟨(P₀.completion_apply Set.univ).trans measure_univ⟩
  let W : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ := fun t p ↦ W₀ t p
  have hW : @IsFilteredPreBrownianReal (NullMeasurableSpace Ω₀ P₀) inferInstance
      (ℱ₀.nullAugment P₀).rightCont W P₀.completion :=
    hW₀.rightCont_nullAugment fun _ ↦ .of_forall fun p ↦
      (continuous_gluedWienerProcess p.1).continuousAt.continuousWithinAt
  have hcomp : ((ℱ₀.nullAugment P₀).rightCont).IsComplete P₀.completion :=
    ⟨fun s hs t ↦ Filtration.le_rightCont _ t _
      (Filtration.measurableSet_nullAugment_of_null _ P₀ t
        ((P₀.completion_apply s).symm.trans hs))⟩
  have hc : ∀ᵐ p ∂P₀.completion, Continuous (fun t ↦ W t p) :=
    .of_forall fun p ↦ continuous_gluedWienerProcess p.1
  let ξ : NullMeasurableSpace Ω₀ P₀ → ℝ := fun p ↦ if p.2 then 1 else -1
  have hξ_raw0 : StronglyMeasurable[ℱ₀ 0] ξ :=
    (((measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
      (comap_measurable Prod.snd)).stronglyMeasurable).mono le_sup_right
  have hξ0 : StronglyMeasurable[(ℱ₀.nullAugment P₀).rightCont 0] ξ :=
    (hξ_raw0.mono (ℱ₀.le_nullAugment P₀ 0)).mono (Filtration.le_rightCont _ 0)
  have hξ1 : StronglyMeasurable[(ℱ₀.nullAugment P₀).rightCont 1] ξ :=
    hξ0.mono ((ℱ₀.nullAugment P₀).rightCont.mono (zero_le : (0 : ℝ≥0) ≤ 1))
  have hξ2 : MemLp ξ 2 P₀.completion :=
    MemLp.of_bound (hξ1.mono ((ℱ₀.nullAugment P₀).rightCont.le 1)).aestronglyMeasurable 1
      (.of_forall fun ⟨_, b⟩ ↦ by cases b <;> simp [ξ])
  have hξ_mean : ∫ p, ξ p ∂P₀.completion = 0 := by
    let S_t : Set (NullMeasurableSpace Ω₀ P₀) := {p | p.2 = true}
    let S_f : Set (NullMeasurableSpace Ω₀ P₀) := {p | p.2 = false}
    let S_t0 : Set Ω₀ := {p | p.2 = true}
    let S_f0 : Set Ω₀ := {p | p.2 = false}
    have hSt_m : @MeasurableSet (NullMeasurableSpace Ω₀ P₀) _ S_t :=
      (measurable_snd (measurableSet_singleton true)).nullMeasurableSet
    have hSf_m : @MeasurableSet (NullMeasurableSpace Ω₀ P₀) _ S_f :=
      (measurable_snd (measurableSet_singleton false)).nullMeasurableSet
    have hdec : ξ = fun p ↦ Set.indicator S_t (fun _ ↦ (1 : ℝ)) p +
        Set.indicator S_f (fun _ ↦ (-1 : ℝ)) p := by
      funext p
      by_cases hb : p.2 = true
      · have hmt : p ∈ S_t := hb
        have hnf : p ∉ S_f := by simp [S_f, hb]
        rw [Set.indicator_of_mem hmt, Set.indicator_of_notMem hnf, add_zero]
        change (if p.2 then (1 : ℝ) else -1) = 1
        simp [hb]
      · have hnt : p ∉ S_t := hb
        have hmf : p ∈ S_f := by
          change p.2 = false
          cases h : p.2
          · rfl
          · exact absurd h hb
        rw [Set.indicator_of_notMem hnt, Set.indicator_of_mem hmf, zero_add]
        change (if p.2 then (1 : ℝ) else -1) = -1
        simp [hb]
    have hSt0 : S_t0 = (Set.univ : Set Ω₁) ×ˢ ({true} : Set Bool) := by
      rw [Set.univ_prod]
      ext ⟨_, b⟩
      simp [S_t0]
    have hSf0 : S_f0 = (Set.univ : Set Ω₁) ×ˢ ({false} : Set Bool) := by
      rw [Set.univ_prod]
      ext ⟨_, b⟩
      simp [S_f0]
    have hPt : P₀.completion.real S_t = 1 / 2 := by
      have hmeas_eq : P₀.completion S_t = P₀ S_t0 := P₀.completion_apply S_t0
      rw [Measure.real_def, hmeas_eq, hSt0, Measure.prod_prod, measure_univ, one_mul]
      simp [P₂]
    have hPf : P₀.completion.real S_f = 1 / 2 := by
      have hmeas_eq : P₀.completion S_f = P₀ S_f0 := P₀.completion_apply S_f0
      rw [Measure.real_def, hmeas_eq, hSf0, Measure.prod_prod, measure_univ, one_mul]
      simp [P₂]
    rw [hdec, integral_add ((integrable_const (1 : ℝ)).indicator hSt_m)
        ((integrable_const (-1 : ℝ)).indicator hSf_m),
      integral_indicator hSt_m, integral_indicator hSf_m, setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul, hPt, hPf]
    norm_num
  have hξ_sq : ∫ p, ξ p ^ 2 ∂P₀.completion = 1 := by
    have : (fun p : NullMeasurableSpace Ω₀ P₀ ↦ ξ p ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ⟨_, b⟩; cases b <;> norm_num [ξ]
    rw [this, integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact ⟨NullMeasurableSpace Ω₀ P₀, inferInstance, P₀.completion, hP_prob,
    (ℱ₀.nullAugment P₀).rightCont, W, hW, ξ,
    ⟨⟨0, false⟩, ⟨0, true⟩, fun h ↦ by cases h⟩,
    ⟨(Filtration.rightCont_self _).le⟩, hcomp, fun p ↦ continuous_gluedWienerProcess p.1,
    hξ1, hξ2, not_representable_of_initial_rademacher hW hc hξ0 hξ2 hξ_mean hξ_sq⟩

end ProbabilityTheory

end
end
