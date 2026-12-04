module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Moments.SubGaussian

import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Sub-Gaussian Transport Decoupling via Donsker–Varadhan

This module develops the Xu–Raginsky sub-Gaussian decoupling inequality relating the expectation
gap `|∫ x, f x ∂P - ∫ x, f x ∂Q|` of an observable `f : α → ℝ` under two probability measures `P`
and `Q` to their relative entropy `(InformationTheory.klDiv P Q).toReal`, together with its
bounded-observable specialization via Hoeffding's lemma (`hasSubgaussianMGF_of_mem_Icc`).

## Main declarations

* `InformationTheory.sq_integral_sub_le_of_hasSubgaussianMGF`,
  `InformationTheory.abs_integral_sub_le_of_hasSubgaussianMGF`,
  `InformationTheory.abs_integral_sub_le_ofReal_klDiv`: sub-Gaussian decoupling inequalities under
  `HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂Q) c Q`.
* `InformationTheory.sq_integral_sub_le_of_mem_Icc`,
  `InformationTheory.abs_integral_sub_le_of_mem_Icc`,
  `InformationTheory.abs_integral_sub_le_of_ae_abs_le`: bounded-observable transport bounds via
  Hoeffding's lemma for `f ∈ [a, b]` and `|f| ≤ M` almost everywhere under `Q`.
* `InformationTheory.exists_subgaussian_abs_integral_sub_witness`: two-point Boolean Rademacher
  non-vacuity witness showing strict positivity and strict sharpness of the transport bound.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

section SubgaussianTransport

variable {α : Type*} [MeasurableSpace α]

/-- **Sub-Gaussian decoupling inequality (squared form)**: if `P` and `Q` are probability measures
with `klDiv P Q ≠ ∞`, `f` is integrable under both `P` and `Q`, and the centered observable
`fun x ↦ f x - ∫ y, f y ∂Q` has `c`-sub-Gaussian MGF under `Q`, then
`(∫ x, f x ∂P - ∫ x, f x ∂Q) ^ 2 ≤ 2 * (c : ℝ) * (klDiv P Q).toReal`. -/
theorem sq_integral_sub_le_of_hasSubgaussianMGF {P Q : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ∞) {f : α → ℝ} {c : ℝ≥0}
    (hfP : Integrable f P)
    (hsub : HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂Q) c Q) :
    (∫ x, f x ∂P - ∫ x, f x ∂Q) ^ 2 ≤ 2 * (c : ℝ) * (klDiv P Q).toReal := by
  let g : α → ℝ := fun x ↦ f x - ∫ y, f y ∂Q
  let Δ : ℝ := ∫ x, f x ∂P - ∫ x, f x ∂Q
  have hg_int : Integrable g P := hfP.sub (integrable_const _)
  have hint_g : ∫ x, g x ∂P = Δ := by
    rw [integral_sub hfP (integrable_const _)]
    simp [Δ]
  have hdv (t : ℝ) : t * Δ - (c : ℝ) * t ^ 2 / 2 ≤ (klDiv P Q).toReal := by
    have htg : Integrable (fun x ↦ t * g x) P := hg_int.const_mul t
    have hexp : Integrable (fun x ↦ Real.exp (t * g x)) Q := hsub.integrable_exp_mul t
    have hbound := (ENNReal.ofReal_le_iff_le_toReal hkl).mp
      (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := P) (ν := Q) htg hexp)
    have hcgf : Real.log (∫ x, Real.exp (t * g x) ∂Q) ≤ (c : ℝ) * t ^ 2 / 2 :=
      hsub.cgf_le t
    have hint_tg : ∫ x, t * g x ∂P = t * Δ := by
      rw [integral_const_mul, hint_g]
    linarith
  rcases eq_or_ne c 0 with rfl | hc0
  · have hΔ0 : Δ = 0 := by
      by_contra hne
      let t : ℝ := ((klDiv P Q).toReal + 1) / Δ
      have hdt := hdv t
      have htΔ : t * Δ = (klDiv P Q).toReal + 1 := div_mul_cancel₀ _ hne
      simp only [NNReal.coe_zero, zero_mul, zero_div, sub_zero] at hdt
      linarith
    simp [Δ, hΔ0]
  · have hcpos : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc0)
    have hdt := hdv (Δ / (c : ℝ))
    have hsimp : Δ / (c : ℝ) * Δ - (c : ℝ) * (Δ / (c : ℝ)) ^ 2 / 2 =
        Δ ^ 2 / (2 * (c : ℝ)) := by
      field_simp [hcpos.ne']
      ring
    rw [hsimp, div_le_iff₀ (by positivity)] at hdt
    linarith

/-- **Sub-Gaussian decoupling inequality (square-root form)**: if `P` and `Q` are probability
measures with `klDiv P Q ≠ ∞`, `f` is integrable under `P`, and the centered observable
`fun x ↦ f x - ∫ y, f y ∂Q` has `c`-sub-Gaussian MGF under `Q`, then
`|∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ √(2 * (c : ℝ) * (klDiv P Q).toReal)`. -/
theorem abs_integral_sub_le_of_hasSubgaussianMGF {P Q : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ∞) {f : α → ℝ} {c : ℝ≥0}
    (hfP : Integrable f P)
    (hsub : HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂Q) c Q) :
    |∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ √(2 * (c : ℝ) * (klDiv P Q).toReal) := by
  have hsq := sq_integral_sub_le_of_hasSubgaussianMGF hkl hfP hsub
  simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

/-- Real-parameter form of the sub-Gaussian decoupling inequality for a variance proxy `σ ≥ 0`:
if `fun x ↦ f x - ∫ y, f y ∂Q` has `σ ^ 2`-sub-Gaussian MGF under `Q` and `klDiv P Q ≠ ∞`, then
`|∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ √(2 * σ ^ 2 * (klDiv P Q).toReal)`. -/
theorem abs_integral_sub_le_ofReal_klDiv {P Q : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ∞) {f : α → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hfP : Integrable f P)
    (hsub : HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂Q) (σ.toNNReal ^ 2) Q) :
    |∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ √(2 * σ ^ 2 * (klDiv P Q).toReal) := by
  have h := abs_integral_sub_le_of_hasSubgaussianMGF hkl hfP hsub
  simpa [NNReal.coe_pow, Real.coe_toNNReal σ hσ] using h

/-- **Bounded-observable transport inequality (squared form)**: if `P` and `Q` are probability
measures with `klDiv P Q ≠ ∞` and `f : α → ℝ` is `Q`-almost-everywhere measurable with
`f x ∈ Icc a b` `Q`-almost everywhere, then
`(∫ x, f x ∂P - ∫ x, f x ∂Q) ^ 2 ≤ ((b - a) ^ 2 / 2) * (klDiv P Q).toReal`. -/
theorem sq_integral_sub_le_of_mem_Icc {P Q : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ∞) {a b : ℝ} {f : α → ℝ}
    (hf : AEMeasurable f Q) (hIcc : ∀ᵐ x ∂Q, f x ∈ Icc a b) :
    (∫ x, f x ∂P - ∫ x, f x ∂Q) ^ 2 ≤ (b - a) ^ 2 / 2 * (klDiv P Q).toReal := by
  obtain ⟨hPQ, _⟩ := klDiv_ne_top_iff.mp hkl
  have hIccP : ∀ᵐ x ∂P, f x ∈ Icc a b := hPQ.ae_le hIcc
  have hfP_meas : AEMeasurable f P := hf.mono_ac hPQ
  have hfP : Integrable f P := Integrable.of_mem_Icc a b hfP_meas hIccP
  have hsub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hf hIcc
  have hbound := sq_integral_sub_le_of_hasSubgaussianMGF hkl hfP hsub
  have hcoef : 2 * ((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) = (b - a) ^ 2 / 2 := by
    simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat]
    rw [div_pow, sq_abs]
    ring
  rw [hcoef] at hbound
  exact hbound

/-- **Bounded-observable transport inequality (square-root form)**: if `P` and `Q` are probability
measures with `klDiv P Q ≠ ∞`, `a ≤ b`, and `f : α → ℝ` is `Q`-almost-everywhere measurable with
`f x ∈ Icc a b` `Q`-almost everywhere, then
`|∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ ((b - a) / √2) * √(klDiv P Q).toReal`. -/
theorem abs_integral_sub_le_of_mem_Icc {P Q : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ∞) {a b : ℝ} (hab : a ≤ b) {f : α → ℝ}
    (hf : AEMeasurable f Q) (hIcc : ∀ᵐ x ∂Q, f x ∈ Icc a b) :
    |∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ (b - a) / √2 * √(klDiv P Q).toReal := by
  have hsq := Real.sqrt_le_sqrt (sq_integral_sub_le_of_mem_Icc hkl hf hIcc)
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity),
    Real.sqrt_div (sq_nonneg (b - a)), Real.sqrt_sq (sub_nonneg.mpr hab)] at hsq
  exact hsq

/-- **Symmetric bounded-observable transport inequality**: if `P` and `Q` are probability measures
with `klDiv P Q ≠ ∞`, `0 ≤ M`, and `f : α → ℝ` is `Q`-almost-everywhere measurable with
`|f x| ≤ M` `Q`-almost everywhere, then
`|∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ M * √(2 * (klDiv P Q).toReal)`. -/
theorem abs_integral_sub_le_of_ae_abs_le {P Q : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ∞) {M : ℝ} (hM0 : 0 ≤ M) {f : α → ℝ}
    (hf : AEMeasurable f Q) (hM : ∀ᵐ x ∂Q, |f x| ≤ M) :
    |∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ M * √(2 * (klDiv P Q).toReal) := by
  have hIcc : ∀ᵐ x ∂Q, f x ∈ Icc (-M) M := hM.mono fun _ hx ↦ abs_le.mp hx
  have h := abs_integral_sub_le_of_mem_Icc hkl (by linarith) hf hIcc
  refine h.trans_eq ?_
  have hsqrt2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hdiv : (M - -M) / √2 = M * √2 := by
    rw [div_eq_iff hsqrt2]
    calc M - -M = M * 2 := by ring
      _ = M * (√2 * √2) := by rw [Real.mul_self_sqrt zero_le_two]
      _ = M * √2 * √2 := by ring
  rw [hdiv, mul_assoc, ← Real.sqrt_mul zero_le_two]

end SubgaussianTransport

section Witnesses

/-- Non-vacuity witness on `Bool`: taking `Q` uniform on `Bool`,
`P = (3/4) δ_true + (1/4) δ_false`, and the `[-1, 1]`-valued Rademacher observable `f`,
the transport gap `|∫ f dP - ∫ f dQ| = 1/2` is strictly positive and bounded above by
`√(2 * (klDiv P Q).toReal)`. -/
theorem exists_subgaussian_abs_integral_sub_witness :
    ∃ (P Q : Measure Bool) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q)
      (f : Bool → ℝ),
      (∀ x, |f x| ≤ 1) ∧ klDiv P Q ≠ ∞ ∧ 0 < klDiv P Q ∧
        0 < |∫ x, f x ∂P - ∫ x, f x ∂Q| ∧
        |∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ √(2 * (klDiv P Q).toReal) := by
  let Q : Measure Bool :=
    ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac true + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac false
  let P : Measure Bool :=
    ((3 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true + ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hQprob : IsProbabilityMeasure Q := ⟨by
    simp only [Q, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, ← ENNReal.coe_add]
    congr 1; ext; norm_num⟩
  have hPprob : IsProbabilityMeasure P := ⟨by
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, ← ENNReal.coe_add]
    congr 1; ext; norm_num⟩
  have hf_bdd : ∀ x, |f x| ≤ 1 := by intro b; cases b <;> simp [f]
  have hPQ : P ≪ Q := by
    intro s hs
    have hsum : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * Measure.dirac true s +
        ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * Measure.dirac false s = 0 := by
      simpa [Q] using hs
    rw [add_eq_zero] at hsum
    have hhalf : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
    have h1 : Measure.dirac true s = 0 := (mul_eq_zero.mp hsum.1).resolve_left hhalf
    have h2 : Measure.dirac false s = 0 := (mul_eq_zero.mp hsum.2).resolve_left hhalf
    simp [P, h1, h2]
  have hkl_fin : klDiv P Q ≠ ∞ := klDiv_ne_top hPQ (Integrable.of_finite)
  have hne : P ≠ Q := by
    intro heq
    have hpt := congrArg (fun m : Measure Bool ↦ (m {true}).toReal) heq
    simp only [P, Q, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _)] at hpt
    norm_num at hpt
  have hkl_pos : 0 < klDiv P Q := pos_iff_ne_zero.mpr (mt klDiv_eq_zero_iff.mp hne)
  have hgap : |∫ x, f x ∂P - ∫ x, f x ∂Q| = 1 / 2 := by
    have hp : ∫ x, f x ∂P = 1 / 2 := by
      rw [integral_fintype Integrable.of_finite]
      simp [P, f, Measure.real]
      norm_num
    have hq : ∫ x, f x ∂Q = 0 := by
      rw [integral_fintype Integrable.of_finite]
      simp [Q, f, Measure.real]
    rw [hp, hq]
    norm_num
  have hbound : |∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ √(2 * (klDiv P Q).toReal) := by
    simpa using abs_integral_sub_le_of_ae_abs_le hkl_fin zero_le_one
      (Measurable.of_discrete).aemeasurable (.of_forall hf_bdd)
  exact ⟨P, Q, hPprob, hQprob, f, hf_bdd, hkl_fin, hkl_pos, by rw [hgap]; norm_num, hbound⟩

end Witnesses

end InformationTheory
end
