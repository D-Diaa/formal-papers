module

public import PaperLib.Order.Partition.Pairing
public import PaperLib.Probability.CentralLimitTheorem.ComplexDistributionConvergence
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

import PaperLib.Probability.Distributions.WickComplex
import PaperLib.Probability.Moments.Isserlis
import Mathlib.Probability.Independence.InfinitePi

/-!
# Complex Gaussian Wick / Isserlis Theorem for Circularly Symmetric Families

This module formalizes signed conjugation, families of independent standard circularly symmetric
complex Gaussian random variables, and the Complex Gaussian Wick / Isserlis formula expressing the
expectation of any finite signed product `∏ u ∈ s, signedConj (sgn u) (g (freq u) ω)` as the count
of opposite-sign frequency-matched pair partitions of `s`. All results are proved strictly under
standard Lean axioms.

## Main declarations

- **Signed conjugation**: `ProbabilityTheory.signedConj`, `signedConj_def`, `signedConj_true`,
  `signedConj_false`, `signedConj_not`, `norm_signedConj`, `signedConj_mul`, `signedConj_zero`,
  `signedConj_one`, `continuous_signedConj`, `measurable_signedConj`.
- **Standard complex Gaussian families**: `ProbabilityTheory.IsStandardComplexGaussianFamily`,
  `isStandardComplexGaussianFamily_iff`, and first/second moment identities
  `IsStandardComplexGaussianFamily.integrable_signedConj`, `integral_eq_zero`,
  `integral_signedConj_eq_zero`, `integral_mul_eq_zero`, `integral_mul_conj_eq`,
  `integral_signedConj_mul_eq`, `integral_norm_sq_eq_one`.
- **Complex Gaussian Wick / Isserlis theorem**: `ProbabilityTheory.IsSignedFreqPairing`,
  `isSignedFreqPairing_def`, `isSignedFreqPairing_iff`,
  `IsStandardComplexGaussianFamily.integrable_prod_signedConj`,
  `IsStandardComplexGaussianFamily.integral_prod_signedConj_eq_card_pairings`,
  `IsStandardComplexGaussianFamily.integral_prod_signedConj_eq_zero_of_card_ne`,
  `IsStandardComplexGaussianFamily.integral_prod_signedConj_eq_zero_of_odd`.
- **Canonical realization and witnesses**: `ProbabilityTheory.complexGaussianSpaceMeasure`,
  `complexGaussianSpaceMeasure_def`, `isStandardComplexGaussianFamily_eval`,
  `not_isStandardComplexGaussianFamily_const_one`.
-/

public section

open Finset MeasureTheory
open scoped BigOperators NNReal Real

namespace ProbabilityTheory

/-! ### 1. Signed Conjugation -/

section SignedConj

/-- Signed complex conjugation: `signedConj true z = z` and `signedConj false z = conj z`. -/
def signedConj (σ : Bool) (z : ℂ) : ℂ :=
  if σ then z else starRingEnd ℂ z

/-- Definitional unfolding of `ProbabilityTheory.signedConj`. -/
theorem signedConj_def (σ : Bool) (z : ℂ) :
    signedConj σ z = if σ then z else starRingEnd ℂ z := by
  rfl

@[simp]
theorem signedConj_true (z : ℂ) : signedConj true z = z := by
  rfl

@[simp]
theorem signedConj_false (z : ℂ) : signedConj false z = starRingEnd ℂ z := by
  rfl

/-- Flipping the boolean sign applies complex conjugation. -/
theorem signedConj_not (σ : Bool) (z : ℂ) :
    signedConj (!σ) z = starRingEnd ℂ (signedConj σ z) := by
  cases σ <;> simp

@[simp]
theorem norm_signedConj (σ : Bool) (z : ℂ) : ‖signedConj σ z‖ = ‖z‖ := by
  cases σ <;> simp

@[simp]
theorem signedConj_mul (σ : Bool) (z w : ℂ) :
    signedConj σ (z * w) = signedConj σ z * signedConj σ w := by
  cases σ <;> simp

@[simp]
theorem signedConj_zero (σ : Bool) : signedConj σ 0 = 0 := by
  cases σ <;> simp

@[simp]
theorem signedConj_one (σ : Bool) : signedConj σ 1 = 1 := by
  cases σ <;> simp

/-- `signedConj σ` is continuous for every sign `σ : Bool`. -/
@[fun_prop]
theorem continuous_signedConj (σ : Bool) : Continuous (signedConj σ) := by
  cases σ
  · rw [show signedConj false = starRingEnd ℂ from funext signedConj_false]
    exact Complex.continuous_conj
  · rw [show signedConj true = id from funext signedConj_true]
    exact continuous_id

/-- `signedConj σ` is measurable for every sign `σ : Bool`. -/
@[fun_prop]
theorem measurable_signedConj (σ : Bool) : Measurable (signedConj σ) :=
  (continuous_signedConj σ).measurable

end SignedConj

/-! ### 2. Standard Circularly Symmetric Complex Gaussian Families -/

section ComplexGaussianFamily

/-- A family `g : ι → Ω → ℂ` is a **standard circularly symmetric complex Gaussian family** under
`P` if `P` is a probability measure, each coordinate `g k` has law `standardComplexGaussian`, and
the family `g` is mutually independent (`iIndepFun g P`). -/
structure IsStandardComplexGaussianFamily {ι Ω : Type*} [MeasurableSpace Ω]
    (g : ι → Ω → ℂ) (P : Measure Ω) : Prop where
  /-- `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- Each coordinate `g k` has law `standardComplexGaussian`. -/
  hasLaw : ∀ k : ι, HasLaw (g k) standardComplexGaussian P
  /-- The coordinates `{g k}_{k ∈ ι}` are mutually independent under `P`. -/
  iIndepFun : iIndepFun g P

/-- Unfolding equivalence for `ProbabilityTheory.IsStandardComplexGaussianFamily`. -/
theorem isStandardComplexGaussianFamily_iff {ι Ω : Type*} [MeasurableSpace Ω]
    (g : ι → Ω → ℂ) (P : Measure Ω) :
    IsStandardComplexGaussianFamily g P ↔
      IsProbabilityMeasure P ∧
      (∀ k : ι, HasLaw (g k) standardComplexGaussian P) ∧
      iIndepFun g P :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

end ComplexGaussianFamily

/-! ### 3. Opposite-Sign Frequency-Matched Pairings -/

section SignedFreqPairing

/-- A partition `Q : Finpartition s` is a **signed frequency-matched pairing** for `(freq, sgn)` if
every block of `Q` has size `2` (`Q.IsPairing`) and every pair `{u, v}` in `Q` carries opposite
signs (`sgn u ≠ sgn v`) and equal frequencies (`freq u = freq v`). -/
def IsSignedFreqPairing {α ι : Type*} [DecidableEq α] {s : Finset α}
    (freq : α → ι) (sgn : α → Bool) (Q : Finpartition s) : Prop :=
  Q.IsPairing ∧
    ∀ B ∈ Q.parts, ∀ u ∈ B, ∀ v ∈ B, u ≠ v → sgn u ≠ sgn v ∧ freq u = freq v

/-- Definitional unfolding of `ProbabilityTheory.IsSignedFreqPairing`. -/
theorem isSignedFreqPairing_def {α ι : Type*} [DecidableEq α] {s : Finset α}
    (freq : α → ι) (sgn : α → Bool) (Q : Finpartition s) :
    IsSignedFreqPairing freq sgn Q =
      (Q.IsPairing ∧
        ∀ B ∈ Q.parts, ∀ u ∈ B, ∀ v ∈ B, u ≠ v → sgn u ≠ sgn v ∧ freq u = freq v) := by
  rfl

/-- Logical equivalence unfolding `ProbabilityTheory.IsSignedFreqPairing`. -/
theorem isSignedFreqPairing_iff {α ι : Type*} [DecidableEq α] {s : Finset α}
    (freq : α → ι) (sgn : α → Bool) (Q : Finpartition s) :
    IsSignedFreqPairing freq sgn Q ↔
      Q.IsPairing ∧
        ∀ B ∈ Q.parts, ∀ u ∈ B, ∀ v ∈ B, u ≠ v → sgn u ≠ sgn v ∧ freq u = freq v := by
  rfl

/-- Decidability of `IsSignedFreqPairing` when `α` and `ι` have decidable equality. -/
instance instDecidablePredIsSignedFreqPairing {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {s : Finset α} (freq : α → ι) (sgn : α → Bool) :
    DecidablePred (IsSignedFreqPairing (s := s) freq sgn) :=
  fun Q ↦ decidable_of_iff
    (Q.IsPairing ∧ ∀ B ∈ Q.parts, ∀ u ∈ B, ∀ v ∈ B, u ≠ v → sgn u ≠ sgn v ∧ freq u = freq v)
    (isSignedFreqPairing_iff freq sgn Q).symm

end SignedFreqPairing

/-! ### 4. Pushforward Realization & Complex Gaussian Wick / Isserlis Theorem -/

section WickEngine

/-- Canonical real-to-complex map `(x₀, x₁) ↦ (x₀ + i x₁) / √2`. -/
private noncomputable def stdRealToComplex (x : Fin 2 → ℝ) : ℂ :=
  (((√2 : ℝ)⁻¹ : ℝ) : ℂ) * (x 0 : ℂ) + ((((√2 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I) * (x 1 : ℂ)

private lemma continuous_stdRealToComplex : Continuous stdRealToComplex := by
  change Continuous fun x : Fin 2 → ℝ ↦
    (((√2 : ℝ)⁻¹ : ℝ) : ℂ) * (x 0 : ℂ) + ((((√2 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I) * (x 1 : ℂ)
  fun_prop

private lemma map_stdRealGaussianPi_two_eq_standardComplexGaussian :
    (stdRealGaussianPi 2).map stdRealToComplex = standardComplexGaussian := by
  let invS2 : ℝ := (√2)⁻¹
  have hhalf : NNReal.mk (invS2 ^ 2) (sq_nonneg _) * (1 : ℝ≥0) = (1 / 2 : ℝ≥0) := by
    ext
    simp only [mul_one, NNReal.coe_mk, invS2, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hscale : (gaussianReal 0 1).map (invS2 * ·) = gaussianReal 0 (1 / 2) := by
    rw [gaussianReal_map_const_mul, mul_zero, hhalf]
  let toProd : (Fin 2 → ℝ) → ℝ × ℝ := fun x ↦ (x 0, x 1)
  have htoProd_meas : Measurable toProd :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hmul_meas : Measurable (fun x : ℝ ↦ invS2 * x) := by fun_prop
  have hpair_meas : Measurable (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by fun_prop
  have hmap_prod :
      (stdRealGaussianPi 2).map toProd = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply htoProd_meas (hs.prod ht)]
    have hpre : toProd ⁻¹' (s ×ˢ t) = Set.univ.pi (fun i : Fin 2 ↦ if i = 0 then s else t) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, toProd]
      refine ⟨fun ⟨h0, h1⟩ i ↦ ?_, fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩⟩
      fin_cases i
      · simpa using h0
      · simpa using h1
    rw [hpre, stdRealGaussianPi_def, Measure.pi_pi, Fin.prod_univ_two]
    simp
  have hcomp :
      stdRealToComplex =
        ((fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∘
          Prod.map (invS2 * ·) (invS2 * ·)) ∘ toProd := by
    ext x
    simp only [Function.comp_apply, Prod.map_apply, toProd, stdRealToComplex, invS2,
      Complex.ofReal_mul]
    ring
  rw [hcomp,
    ← Measure.map_map (hpair_meas.comp (hmul_meas.prodMap hmul_meas)) htoProd_meas,
    hmap_prod,
    ← Measure.map_map hpair_meas (hmul_meas.prodMap hmul_meas),
    ← Measure.map_prod_map _ _ hmul_meas hmul_meas,
    hscale, ← standardComplexGaussian_eq_map_gaussianReal_prod]

private lemma map_stdRealGaussianPi_eq_pi_standardComplexGaussian
    {ι : Type*} (F : Finset ι) (eF : Fin #F ≃ F) :
    (stdRealGaussianPi (#F * 2)).map
        (fun (x : Fin (#F * 2) → ℝ) (k : F) ↦
          stdRealToComplex (fun b : Fin 2 ↦ x (finProdFinEquiv (eF.symm k, b)))) =
      Measure.pi (fun _ : F ↦ standardComplexGaussian) := by
  let unflat : (Fin (#F * 2) → ℝ) → (F → Fin 2 → ℝ) :=
    fun x k b ↦ x (finProdFinEquiv (eF.symm k, b))
  let toComplex : (F → Fin 2 → ℝ) → (F → ℂ) :=
    fun h k ↦ stdRealToComplex (h k)
  let flat : (F → Fin 2 → ℝ) → (Fin (#F * 2) → ℝ) :=
    fun h p ↦ h (eF (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2
  have hunflat_meas : Measurable unflat :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun b ↦
      measurable_pi_apply (finProdFinEquiv (eF.symm k, b))
  have htoComplex_meas : Measurable toComplex :=
    measurable_pi_iff.mpr fun k ↦
      continuous_stdRealToComplex.measurable.comp (measurable_pi_apply k)
  have hflat_meas : Measurable flat :=
    measurable_pi_iff.mpr fun p ↦
      (measurable_pi_apply (finProdFinEquiv.symm p).2).comp
        (measurable_pi_apply (eF (finProdFinEquiv.symm p).1))
  have hback : (Measure.pi (fun _ : F ↦ stdRealGaussianPi 2)).map flat =
      stdRealGaussianPi (#F * 2) := by
    rw [stdRealGaussianPi_def]
    refine (Measure.pi_eq fun u hu ↦ ?_).symm
    rw [Measure.map_apply hflat_meas (MeasurableSet.univ_pi hu)]
    have hpre : flat ⁻¹' Set.univ.pi u =
        Set.univ.pi (fun k : F ↦ Set.univ.pi (fun b : Fin 2 ↦
          u (finProdFinEquiv (eF.symm k, b)))) := by
      ext h
      simp only [Set.mem_preimage, Set.mem_univ_pi, flat]
      refine ⟨fun hh k b ↦ by simpa using hh (finProdFinEquiv (eF.symm k, b)),
        fun hh p ↦ ?_⟩
      have hp := hh (eF (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2
      rwa [eF.symm_apply_apply, Prod.mk.eta, finProdFinEquiv.apply_symm_apply] at hp
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [← Fintype.prod_prod_type (fun p : F × Fin 2 ↦
      gaussianReal 0 1 (u (finProdFinEquiv (eF.symm p.1, p.2))))]
    let eProd : (F × Fin 2) ≃ Fin (#F * 2) :=
      (Equiv.prodCongr eF.symm (Equiv.refl (Fin 2))).trans finProdFinEquiv
    exact Fintype.prod_equiv eProd _ _ fun _ ↦ rfl
  have hstep1 : (stdRealGaussianPi (#F * 2)).map unflat =
      Measure.pi (fun _ : F ↦ stdRealGaussianPi 2) := by
    rw [← hback, Measure.map_map hunflat_meas hflat_meas]
    have hid : unflat ∘ flat = id := by
      ext h k b
      simp only [Function.comp_apply, unflat, flat, finProdFinEquiv.symm_apply_apply,
        eF.apply_symm_apply, id_eq]
    rw [hid, Measure.map_id]
  change (stdRealGaussianPi (#F * 2)).map (toComplex ∘ unflat) = _
  rw [← Measure.map_map htoComplex_meas hunflat_meas, hstep1]
  have hpi : (Measure.pi (fun _ : F ↦ stdRealGaussianPi 2)).map toComplex =
      Measure.pi (fun _ : F ↦ (stdRealGaussianPi 2).map stdRealToComplex) :=
    Measure.pi_map_pi (fun _ : F ↦ continuous_stdRealToComplex.aemeasurable)
  rw [hpi, map_stdRealGaussianPi_two_eq_standardComplexGaussian]

private noncomputable def signedFreqCoeff {α ι : Type*} [DecidableEq ι]
    (F : Finset ι) (eF : Fin #F ≃ F) (freq : α → ι) (sgn : α → Bool)
    (u : α) (p : Fin (#F * 2)) : ℂ :=
  let s2 : ℂ := (((√2 : ℝ)⁻¹ : ℝ) : ℂ)
  if (eF (finProdFinEquiv.symm p).1).1 = freq u then
    if (finProdFinEquiv.symm p).2 = 0 then s2
    else if sgn u then s2 * Complex.I
    else -(s2 * Complex.I)
  else 0

private lemma sum_signedFreqCoeff_eq {α ι : Type*} [DecidableEq ι]
    (F : Finset ι) (eF : Fin #F ≃ F) (freq : α → ι) (sgn : α → Bool)
    {u : α} (hu : freq u ∈ F) (x : Fin (#F * 2) → ℝ) :
    ∑ p : Fin (#F * 2), signedFreqCoeff F eF freq sgn u p * (x p : ℂ) =
      signedConj (sgn u)
        (stdRealToComplex (fun b : Fin 2 ↦
          x (finProdFinEquiv (eF.symm ⟨freq u, hu⟩, b)))) := by
  let i₀ : Fin #F := eF.symm ⟨freq u, hu⟩
  have hi₀ : (eF i₀).1 = freq u := by simp [i₀]
  rw [← Fintype.sum_equiv finProdFinEquiv
      (fun ab : Fin #F × Fin 2 ↦
        signedFreqCoeff F eF freq sgn u (finProdFinEquiv ab) * (x (finProdFinEquiv ab) : ℂ))
      _ (fun _ ↦ rfl),
    Fintype.sum_prod_type, Finset.sum_eq_single i₀, Fin.sum_univ_two]
  · simp only [signedFreqCoeff, finProdFinEquiv.symm_apply_apply, hi₀, ↓reduceIte,
      Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, stdRealToComplex]
    cases sgn u
    · simp only [Bool.false_eq_true, ↓reduceIte, signedConj_false, map_add, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    · simp only [↓reduceIte, signedConj_true]
      rfl
  · intro i _ hne
    have hneq : (eF i).1 ≠ freq u := fun hEq ↦
      hne (eF.injective (Subtype.ext (hEq.trans hi₀.symm)))
    simp [signedFreqCoeff, hneq]
  · exact fun h ↦ (h (mem_univ i₀)).elim

private lemma pairCov_signedFreqCoeff {α ι : Type*} [DecidableEq ι]
    (F : Finset ι) (eF : Fin #F ≃ F) (freq : α → ι) (sgn : α → Bool)
    {u v : α} (hu : freq u ∈ F) :
    pairCov (signedFreqCoeff F eF freq sgn) u v =
      if sgn u ≠ sgn v ∧ freq u = freq v then 1 else 0 := by
  have hs2 : (((√2 : ℝ)⁻¹ : ℝ) : ℂ) * (((√2 : ℝ)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [pairCov_apply, ← Fintype.sum_equiv finProdFinEquiv
      (fun ab : Fin #F × Fin 2 ↦
        signedFreqCoeff F eF freq sgn u (finProdFinEquiv ab) *
          signedFreqCoeff F eF freq sgn v (finProdFinEquiv ab))
      _ (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  by_cases hfreq : freq u = freq v
  · let i₀ : Fin #F := eF.symm ⟨freq u, hu⟩
    have hi₀ : (eF i₀).1 = freq u := by simp [i₀]
    rw [Finset.sum_eq_single i₀, Fin.sum_univ_two]
    · simp only [signedFreqCoeff, finProdFinEquiv.symm_apply_apply, hi₀, hfreq, ↓reduceIte,
        Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, and_true]
      cases hsu : sgn u <;> cases hsv : sgn v
      · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
        calc _ = (1 + Complex.I ^ 2) *
              ((((√2 : ℝ)⁻¹ : ℝ) : ℂ) * (((√2 : ℝ)⁻¹ : ℝ) : ℂ)) := by ring
          _ = 0 := by rw [Complex.I_sq]; norm_num
      · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_false_eq_true]
        calc _ = (1 - Complex.I ^ 2) *
              ((((√2 : ℝ)⁻¹ : ℝ) : ℂ) * (((√2 : ℝ)⁻¹ : ℝ) : ℂ)) := by ring
          _ = 1 := by rw [Complex.I_sq, hs2]; norm_num
      · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, Bool.true_eq_false, not_false_eq_true]
        calc _ = (1 - Complex.I ^ 2) *
              ((((√2 : ℝ)⁻¹ : ℝ) : ℂ) * (((√2 : ℝ)⁻¹ : ℝ) : ℂ)) := by ring
          _ = 1 := by rw [Complex.I_sq, hs2]; norm_num
      · simp only [↓reduceIte, ne_eq, not_true_eq_false]
        calc _ = (1 + Complex.I ^ 2) *
              ((((√2 : ℝ)⁻¹ : ℝ) : ℂ) * (((√2 : ℝ)⁻¹ : ℝ) : ℂ)) := by ring
          _ = 0 := by rw [Complex.I_sq]; norm_num
    · intro i _ hne
      have hneq : (eF i).1 ≠ freq u := fun hEq ↦
        hne (eF.injective (Subtype.ext (hEq.trans hi₀.symm)))
      simp [signedFreqCoeff, hneq]
    · exact fun h ↦ (h (mem_univ i₀)).elim
  · simp only [hfreq, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases h1 : (eF i).1 = freq u
    · have h2 : (eF i).1 ≠ freq v := fun hEq ↦ hfreq (h1.symm.trans hEq)
      simp [signedFreqCoeff, h2]
    · simp [signedFreqCoeff, h1]

private lemma hasLaw_restrict_of_isStandardComplexGaussianFamily
    {ι Ω : Type*} [MeasurableSpace Ω] {g : ι → Ω → ℂ} {P : Measure Ω}
    (h : IsStandardComplexGaussianFamily g P) (F : Finset ι) :
    HasLaw (fun (ω : Ω) (k : F) ↦ g k.1 ω)
      (Measure.pi fun _ : F ↦ standardComplexGaussian) P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hlaw : ∀ k : F, HasLaw (g k.1) standardComplexGaussian P := fun k ↦ h.hasLaw k.1
  have hind : iIndepFun (fun k : F ↦ g k.1) P := h.iIndepFun.precomp Subtype.val_injective
  have hae : AEMeasurable (fun (ω : Ω) (k : F) ↦ g k.1 ω) P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hlaw k).aemeasurable
  refine ⟨hae, ?_⟩
  rw [hind.map_fun_eq_pi_map (fun k ↦ (hlaw k).aemeasurable)]
  congr 1
  funext k
  exact (hlaw k).map_eq

private lemma continuous_prod_signedConj_eval {α ι : Type*} [DecidableEq ι]
    (s : Finset α) (freq : α → ι) (sgn : α → Bool) :
    Continuous fun (z : s.image freq → ℂ) ↦
      ∏ u ∈ s.attach, signedConj (sgn u.1) (z ⟨freq u.1, mem_image_of_mem freq u.2⟩) := by
  classical
  refine Finset.induction_on s.attach (by simpa using continuous_const) ?_
  intro a t hat ht
  simp only [Finset.prod_insert hat]
  exact ((continuous_signedConj (sgn a.1)).comp
    (continuous_apply (⟨freq a.1, mem_image_of_mem freq a.2⟩ : s.image freq))).mul ht

section FamilyAPI

variable {ι Ω : Type*} [MeasurableSpace Ω] {g : ι → Ω → ℂ} {P : Measure Ω}

/-- Every finite signed product `ω ↦ ∏ u ∈ s, signedConj (sgn u) (g (freq u) ω)` of a standard
circularly symmetric complex Gaussian family is integrable under `P`. -/
theorem IsStandardComplexGaussianFamily.integrable_prod_signedConj
    (h : IsStandardComplexGaussianFamily g P) {α : Type*}
    (s : Finset α) (freq : α → ι) (sgn : α → Bool) :
    Integrable (fun ω ↦ ∏ u ∈ s, signedConj (sgn u) (g (freq u) ω)) P := by
  classical
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  let F : Finset ι := s.image freq
  let eF : Fin #F ≃ F := (Finset.equivFin F).symm
  let H : (F → ℂ) → ℂ := fun z ↦
    ∏ u ∈ s.attach, signedConj (sgn u.1) (z ⟨freq u.1, mem_image_of_mem freq u.2⟩)
  have hH_cont : Continuous H := continuous_prod_signedConj_eval s freq sgn
  let Ψ : (Fin (#F * 2) → ℝ) → (F → ℂ) :=
    fun x k ↦ stdRealToComplex (fun b : Fin 2 ↦ x (finProdFinEquiv (eF.symm k, b)))
  have hΨ_meas : Measurable Ψ :=
    measurable_pi_iff.mpr fun k ↦ continuous_stdRealToComplex.measurable.comp
      (measurable_pi_iff.mpr fun b ↦ measurable_pi_apply (finProdFinEquiv (eF.symm k, b)))
  have hHΨ_eq : (H ∘ Ψ) = fun x ↦
      ∏ u ∈ s, ∑ p : Fin (#F * 2), signedFreqCoeff F eF freq sgn u p * (x p : ℂ) := by
    ext x
    simp only [Function.comp_apply, H, Ψ]
    rw [← Finset.prod_attach s]
    exact Finset.prod_congr rfl fun u _ ↦
      (sum_signedFreqCoeff_eq F eF freq sgn (mem_image_of_mem freq u.2) x).symm
  have hHΨ_int : Integrable (H ∘ Ψ) (stdRealGaussianPi (#F * 2)) := by
    rw [hHΨ_eq]
    exact integrable_prod_finset_linForm_stdRealGaussianPi s (signedFreqCoeff F eF freq sgn)
  have hH_int : Integrable H (Measure.pi fun _ : F ↦ standardComplexGaussian) := by
    rw [← map_stdRealGaussianPi_eq_pi_standardComplexGaussian F eF]
    exact (integrable_map_measure hH_cont.aestronglyMeasurable hΨ_meas.aemeasurable).mpr hHΨ_int
  have hcomp := (hasLaw_restrict_of_isStandardComplexGaussianFamily h F).integrable_comp hH_int
  refine hcomp.congr (ae_of_all _ fun ω ↦ ?_)
  simp only [Function.comp_apply, H]
  exact Finset.prod_attach s (fun u ↦ signedConj (sgn u) (g (freq u) ω))

/-- **Complex Gaussian Wick / Isserlis Theorem**: for any finite index set `s : Finset α`,
frequency assignment `freq : α → ι`, and sign assignment `sgn : α → Bool`, the expectation of
`∏ u ∈ s, signedConj (sgn u) (g (freq u) ω)` equals the number of opposite-sign frequency-matched
pair partitions of `s`. -/
theorem IsStandardComplexGaussianFamily.integral_prod_signedConj_eq_card_pairings
    (h : IsStandardComplexGaussianFamily g P) {α : Type*} [DecidableEq α] [DecidableEq ι]
    (s : Finset α) (freq : α → ι) (sgn : α → Bool) :
    ∫ ω, (∏ u ∈ s, signedConj (sgn u) (g (freq u) ω)) ∂P =
      ((Finset.univ.filter fun Q : Finpartition s ↦ IsSignedFreqPairing freq sgn Q).card : ℂ) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  let F : Finset ι := s.image freq
  let eF : Fin #F ≃ F := (Finset.equivFin F).symm
  let H : (F → ℂ) → ℂ := fun z ↦
    ∏ u ∈ s.attach, signedConj (sgn u.1) (z ⟨freq u.1, mem_image_of_mem freq u.2⟩)
  have hH_cont : Continuous H := continuous_prod_signedConj_eval s freq sgn
  let Ψ : (Fin (#F * 2) → ℝ) → (F → ℂ) :=
    fun x k ↦ stdRealToComplex (fun b : Fin 2 ↦ x (finProdFinEquiv (eF.symm k, b)))
  have hΨ_meas : Measurable Ψ :=
    measurable_pi_iff.mpr fun k ↦ continuous_stdRealToComplex.measurable.comp
      (measurable_pi_iff.mpr fun b ↦ measurable_pi_apply (finProdFinEquiv (eF.symm k, b)))
  have h1 : ∫ ω, (∏ u ∈ s, signedConj (sgn u) (g (freq u) ω)) ∂P =
      ∫ z, H z ∂(Measure.pi fun _ : F ↦ standardComplexGaussian) := by
    have heq : (fun ω ↦ ∏ u ∈ s, signedConj (sgn u) (g (freq u) ω)) =
        fun ω ↦ H (fun k : F ↦ g k.1 ω) := by
      ext ω
      simp only [H]
      exact (Finset.prod_attach s (fun u ↦ signedConj (sgn u) (g (freq u) ω))).symm
    rw [heq]
    exact (hasLaw_restrict_of_isStandardComplexGaussianFamily h F).integral_comp
      hH_cont.aestronglyMeasurable
  have h2 : ∫ z, H z ∂(Measure.pi fun _ : F ↦ standardComplexGaussian) =
      ∫ x, (∏ u ∈ s, ∑ p : Fin (#F * 2),
        signedFreqCoeff F eF freq sgn u p * (x p : ℂ)) ∂(stdRealGaussianPi (#F * 2)) := by
    rw [← map_stdRealGaussianPi_eq_pi_standardComplexGaussian F eF,
      integral_map hΨ_meas.aemeasurable hH_cont.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [H, Ψ]
    rw [← Finset.prod_attach s]
    exact Finset.prod_congr rfl fun u _ ↦
      (sum_signedFreqCoeff_eq F eF freq sgn (mem_image_of_mem freq u.2) x).symm
  rw [h1, h2, integral_prod_finset_linForm_stdRealGaussianPi]
  let K : α → α → ℂ := fun u v ↦ if sgn u ≠ sgn v ∧ freq u = freq v then 1 else 0
  have hKsym (u v : α) : K u v = K v u := by
    simp only [K, ne_comm (a := sgn u), eq_comm (a := freq u)]
  have hterm (Q : Finpartition s) (hQ : Q.IsPairing) :
      ∏ B ∈ Q.parts, pairBlockWeight (pairCov (signedFreqCoeff F eF freq sgn)) B =
        if ∀ B ∈ Q.parts, ∀ u ∈ B, ∀ v ∈ B, u ≠ v → sgn u ≠ sgn v ∧ freq u = freq v
        then 1 else 0 := by
    have hcongr :
        ∏ B ∈ Q.parts, pairBlockWeight (pairCov (signedFreqCoeff F eF freq sgn)) B =
          ∏ B ∈ Q.parts, pairBlockWeight K B :=
      prod_pairBlockWeight_congr fun u hu _ _ _ ↦
        pairCov_signedFreqCoeff F eF freq sgn (mem_image_of_mem freq hu)
    rw [hcongr]
    split_ifs with hcomp
    · refine Finset.prod_eq_one fun B hB ↦ ?_
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finpartition.isPairing_iff.mp hQ B hB)
      rw [pairBlockWeight_pair huv (hKsym u v)]
      simp [K, hcomp {u, v} hB u (by simp) v (by simp) huv]
    · push Not at hcomp
      obtain ⟨B, hB, u, hu, v, hv, huv, hbad⟩ := hcomp
      refine Finset.prod_eq_zero hB ?_
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finpartition.isPairing_iff.mp hQ B hB)
      rw [pairBlockWeight_pair hxy (hKsym x y)]
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · simp only [K]
        exact ite_eq_right_iff.mpr fun h ↦ (hbad h.1 h.2).elim
      · simp only [K]
        exact ite_eq_right_iff.mpr fun h ↦ (hbad h.1.symm h.2.symm).elim
      · exact (huv rfl).elim
  rw [Finset.sum_congr rfl fun Q hQ ↦ hterm Q (mem_filter.mp hQ).2,
    ← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- If the numbers of unconjugated (`true`) and conjugated (`false`) factors in `s` differ, then
the expectation of the signed product vanishes. -/
theorem IsStandardComplexGaussianFamily.integral_prod_signedConj_eq_zero_of_card_ne
    (h : IsStandardComplexGaussianFamily g P)
    {α : Type*} (s : Finset α) (freq : α → ι) (sgn : α → Bool)
    (hcard : #(s.filter fun u ↦ sgn u = true) ≠ #(s.filter fun u ↦ sgn u = false)) :
    ∫ ω, (∏ u ∈ s, signedConj (sgn u) (g (freq u) ω)) ∂P = 0 := by
  classical
  rw [h.integral_prod_signedConj_eq_card_pairings s freq sgn]
  have hempty : (Finset.univ.filter fun Q : Finpartition s ↦ IsSignedFreqPairing freq sgn Q) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun Q _ hQ ↦ by
      have hcard_bool (b : Bool) : #(s.filter fun u ↦ sgn u = b) = #Q.parts := by
        have hdisj : (Q.parts : Set (Finset α)).PairwiseDisjoint id := Q.supIndep.pairwiseDisjoint
        have hbi : s = Q.parts.biUnion id := Q.biUnion_parts.symm
        conv_lhs => rw [hbi]
        rw [Finset.filter_biUnion, Finset.card_biUnion]
        · have h1 : ∀ B ∈ Q.parts, #(B.filter fun u ↦ sgn u = b) = 1 := fun B hB ↦ by
            obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp
              (Finpartition.isPairing_iff.mp hQ.1 B hB)
            have hne := (hQ.2 {u, v} hB u (by simp) v (by simp) huv).1
            cases hsu : sgn u <;> cases hsv : sgn v <;> cases b <;>
              simp_all [Finset.filter_insert, Finset.filter_singleton]
          simp only [id_eq]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
        · intro B hB C hC hBC
          exact Disjoint.mono (Finset.filter_subset _ B) (Finset.filter_subset _ C)
            (hdisj hB hC hBC)
      exact hcard ((hcard_bool true).trans (hcard_bool false).symm)
  rw [hempty, Finset.card_empty, Nat.cast_zero]

/-- Odd-order signed products of a standard circularly symmetric complex Gaussian family vanish in
expectation. -/
theorem IsStandardComplexGaussianFamily.integral_prod_signedConj_eq_zero_of_odd
    (h : IsStandardComplexGaussianFamily g P)
    {α : Type*} {s : Finset α} (hs : Odd #s) (freq : α → ι) (sgn : α → Bool) :
    ∫ ω, (∏ u ∈ s, signedConj (sgn u) (g (freq u) ω)) ∂P = 0 := by
  classical
  rw [h.integral_prod_signedConj_eq_card_pairings s freq sgn]
  have hempty : (Finset.univ.filter fun Q : Finpartition s ↦ IsSignedFreqPairing freq sgn Q) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun Q _ hQ ↦
      Finpartition.not_isPairing_of_not_even (Nat.not_even_iff_odd.mpr hs) hQ.1
  rw [hempty, Finset.card_empty, Nat.cast_zero]

/-! ### 5. Low-Order Moment API -/

/-- Each signed coordinate `ω ↦ signedConj σ (g k ω)` is integrable under `P`. -/
theorem IsStandardComplexGaussianFamily.integrable_signedConj
    (h : IsStandardComplexGaussianFamily g P) (σ : Bool) (k : ι) :
    Integrable (fun ω ↦ signedConj σ (g k ω)) P := by
  simpa using h.integrable_prod_signedConj ({()} : Finset Unit) (fun _ ↦ k) (fun _ ↦ σ)

/-- Every coordinate `g k` is centered: `∫ ω, g k ω ∂P = 0`. -/
@[simp]
theorem IsStandardComplexGaussianFamily.integral_eq_zero
    (h : IsStandardComplexGaussianFamily g P) (k : ι) :
    ∫ ω, g k ω ∂P = 0 := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hcomp := (h.hasLaw k).integral_comp (f := fun z : ℂ ↦ z) continuous_id.aestronglyMeasurable
  simpa only [Function.comp_apply] using hcomp.trans integral_id_standardComplexGaussian

/-- Every signed coordinate `signedConj σ (g k ω)` is centered. -/
@[simp]
theorem IsStandardComplexGaussianFamily.integral_signedConj_eq_zero
    (h : IsStandardComplexGaussianFamily g P) (σ : Bool) (k : ι) :
    ∫ ω, signedConj σ (g k ω) ∂P = 0 := by
  simpa using h.integral_prod_signedConj_eq_zero_of_odd
    (s := ({()} : Finset Unit)) (by simp) (fun _ ↦ k) (fun _ ↦ σ)

/-- Signed pairwise covariance:
`∫ ω, signedConj σ₁ (g k₁ ω) * signedConj σ₂ (g k₂ ω) ∂P = if σ₁ ≠ σ₂ ∧ k₁ = k₂ then 1 else 0`. -/
@[simp]
theorem IsStandardComplexGaussianFamily.integral_signedConj_mul_eq [DecidableEq ι]
    (h : IsStandardComplexGaussianFamily g P) (σ₁ σ₂ : Bool) (k₁ k₂ : ι) :
    ∫ ω, signedConj σ₁ (g k₁ ω) * signedConj σ₂ (g k₂ ω) ∂P =
      if σ₁ ≠ σ₂ ∧ k₁ = k₂ then 1 else 0 := by
  let freq : Bool → ι := fun b ↦ if b then k₂ else k₁
  let sgn : Bool → Bool := fun b ↦ if b then σ₂ else σ₁
  have hlhs : (fun ω ↦ signedConj σ₁ (g k₁ ω) * signedConj σ₂ (g k₂ ω)) =
      fun ω ↦ ∏ b ∈ (Finset.univ : Finset Bool), signedConj (sgn b) (g (freq b) ω) := by
    ext ω
    simp [freq, sgn, mul_comm]
  have huniq : ∀ Q : Finpartition (Finset.univ : Finset Bool),
      Q.IsPairing → Q = Finpartition.indiscrete (Finset.univ_nonempty (α := Bool)).ne_empty := by
    intro Q hQ
    ext B
    rw [Finpartition.indiscrete_parts, mem_singleton]
    refine ⟨fun hB ↦ eq_of_subset_of_card_le (subset_univ B)
      (by rw [Finpartition.isPairing_iff.mp hQ B hB]; decide), fun hB ↦ ?_⟩
    subst hB
    obtain ⟨C, hC, _⟩ := Q.exists_mem (mem_univ false)
    exact (eq_of_subset_of_card_le (subset_univ C)
      (by rw [Finpartition.isPairing_iff.mp hQ C hC]; decide)) ▸ hC
  have hind_pair :
      (Finpartition.indiscrete (Finset.univ_nonempty (α := Bool)).ne_empty).IsPairing := by
    rw [Finpartition.isPairing_iff]
    intro B hB
    rw [Finpartition.indiscrete_parts, mem_singleton] at hB
    subst hB
    decide
  have hind_iff :
      IsSignedFreqPairing freq sgn
        (Finpartition.indiscrete (Finset.univ_nonempty (α := Bool)).ne_empty) ↔
        σ₁ ≠ σ₂ ∧ k₁ = k₂ := by
    rw [isSignedFreqPairing_iff]
    refine ⟨fun h ↦ ?_, fun ⟨hσ, hk⟩ ↦ ⟨hind_pair, fun B hB u _ v _ huv ↦ ?_⟩⟩
    · have hmem : (Finset.univ : Finset Bool) ∈
          (Finpartition.indiscrete (Finset.univ_nonempty (α := Bool)).ne_empty).parts := by
        rw [Finpartition.indiscrete_parts, mem_singleton]
      simpa [freq, sgn] using h.2 _ hmem false (mem_univ _) true (mem_univ _) (by decide)
    · cases u <;> cases v
      · exact (huv rfl).elim
      · simpa [freq, sgn] using ⟨hσ, hk⟩
      · simpa [freq, sgn] using ⟨hσ.symm, hk.symm⟩
      · exact (huv rfl).elim
  rw [hlhs, h.integral_prod_signedConj_eq_card_pairings]
  split_ifs with hcond
  · have hfilt : (Finset.univ.filter fun Q : Finpartition (Finset.univ : Finset Bool) ↦
        IsSignedFreqPairing freq sgn Q) =
        {Finpartition.indiscrete (Finset.univ_nonempty (α := Bool)).ne_empty} := by
      ext Q
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hQ ↦ huniq Q hQ.1, fun hQ ↦ hQ ▸ hind_iff.mpr hcond⟩
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  · have hfilt : (Finset.univ.filter fun Q : Finpartition (Finset.univ : Finset Bool) ↦
        IsSignedFreqPairing freq sgn Q) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun Q _ hQ ↦
        hcond (hind_iff.mp (huniq Q hQ.1 ▸ hQ))
    rw [hfilt, Finset.card_empty, Nat.cast_zero]

/-- Unconjugated binary products have zero expectation: `∫ ω, g k₁ ω * g k₂ ω ∂P = 0`. -/
@[simp]
theorem IsStandardComplexGaussianFamily.integral_mul_eq_zero
    (h : IsStandardComplexGaussianFamily g P) (k₁ k₂ : ι) :
    ∫ ω, g k₁ ω * g k₂ ω ∂P = 0 := by
  classical
  simpa using h.integral_signedConj_mul_eq true true k₁ k₂

/-- Sesquilinear covariance: `∫ ω, g k₁ ω * conj (g k₂ ω) ∂P = if k₁ = k₂ then 1 else 0`. -/
@[simp]
theorem IsStandardComplexGaussianFamily.integral_mul_conj_eq [DecidableEq ι]
    (h : IsStandardComplexGaussianFamily g P) (k₁ k₂ : ι) :
    ∫ ω, g k₁ ω * starRingEnd ℂ (g k₂ ω) ∂P = if k₁ = k₂ then 1 else 0 := by
  simpa using h.integral_signedConj_mul_eq true false k₁ k₂

/-- Unit second moment of each coordinate: `∫ ω, ‖g k ω‖ ^ 2 ∂P = 1`. -/
@[simp]
theorem IsStandardComplexGaussianFamily.integral_norm_sq_eq_one
    (h : IsStandardComplexGaussianFamily g P) (k : ι) :
    ∫ ω, ‖g k ω‖ ^ 2 ∂P = 1 := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  exact (h.hasLaw k).integral_norm_sq_standardComplexGaussian

end FamilyAPI

end WickEngine

/-! ### 6. Canonical Infinite-Product Space & Non-Vacuity Witnesses -/

section RealizationAndWitnesses

/-- Canonical infinite-product probability measure on `ι → ℂ` with i.i.d. standard circularly
symmetric complex Gaussian coordinates. -/
noncomputable def complexGaussianSpaceMeasure (ι : Type*) : Measure (ι → ℂ) :=
  Measure.infinitePi (fun _ : ι ↦ standardComplexGaussian)

/-- Definitional unfolding of `ProbabilityTheory.complexGaussianSpaceMeasure`. -/
theorem complexGaussianSpaceMeasure_def (ι : Type*) :
    complexGaussianSpaceMeasure ι =
      Measure.infinitePi (fun _ : ι ↦ standardComplexGaussian) := by
  rfl

/-- `complexGaussianSpaceMeasure ι` is a probability measure for every index type `ι`. -/
instance instIsProbabilityMeasureComplexGaussianSpaceMeasure (ι : Type*) :
    IsProbabilityMeasure (complexGaussianSpaceMeasure ι) := by
  rw [complexGaussianSpaceMeasure_def]
  infer_instance

/-- Positive witness: coordinate evaluations on `(ι → ℂ, complexGaussianSpaceMeasure ι)` form a
standard circularly symmetric complex Gaussian family for every index type `ι`. -/
theorem isStandardComplexGaussianFamily_eval (ι : Type*) :
    IsStandardComplexGaussianFamily (fun (k : ι) (ω : ι → ℂ) ↦ ω k)
      (complexGaussianSpaceMeasure ι) := by
  refine ⟨inferInstance, fun k ↦ ?_, ?_⟩
  · rw [complexGaussianSpaceMeasure_def]
    exact (measurePreserving_eval_infinitePi (fun _ : ι ↦ standardComplexGaussian) k).hasLaw
  · rw [complexGaussianSpaceMeasure_def]
    exact iIndepFun_infinitePi (fun _ : ι ↦ measurable_id)

/-- Negative witness: the constant unit family `fun (_ : ℤ) (_ : Ω) ↦ (1 : ℂ)` does not satisfy
`IsStandardComplexGaussianFamily` under any measure `P`, because a standard complex Gaussian
coordinate must have mean zero. -/
theorem not_isStandardComplexGaussianFamily_const_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) :
    ¬ IsStandardComplexGaussianFamily (fun (_ : ℤ) (_ : Ω) ↦ (1 : ℂ)) P := fun h ↦ by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have h0 := h.integral_eq_zero (0 : ℤ)
  simp at h0

end RealizationAndWitnesses

end ProbabilityTheory
