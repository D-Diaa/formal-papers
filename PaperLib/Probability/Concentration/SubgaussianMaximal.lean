module

public import PaperLib.Probability.Concentration.GaussianLinearForm

import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Finite Sub-Gaussian and Centered Gaussian Maximal Inequalities

This module develops integrability, exponential moment envelopes, and Pisier–Massart finite
maximal expectation bounds for arbitrary nonempty finite families of sub-Gaussian random variables
(`ProbabilityTheory.HasSubgaussianMGF`), and specializes them to Lifshits' finite maximal
inequality for centered real Gaussian random variables (`ProbabilityTheory.gaussianReal 0 v`) with
no independence assumptions, accompanied by singleton-equality and hypothesis-sharpness witnesses.

## Main declarations

- **Integrability and exponential moment envelope of finite sub-Gaussian maxima**:
  `PaperLib.ProbabilityTheory.HasSubgaussianMGF.aemeasurable_sup'`,
  `PaperLib.ProbabilityTheory.HasSubgaussianMGF.integrable_sup'`,
  `PaperLib.ProbabilityTheory.HasSubgaussianMGF.integrable_sup'_abs`,
  `PaperLib.ProbabilityTheory.HasSubgaussianMGF.integrable_exp_mul_sup'`,
  `PaperLib.ProbabilityTheory.HasSubgaussianMGF.exp_mul_integral_sup'_le`.
- **Pisier–Massart one-sided and two-sided finite sub-Gaussian maximal inequalities**:
  `PaperLib.ProbabilityTheory.integral_sup'_le_of_hasSubgaussianMGF`,
  `PaperLib.ProbabilityTheory.integral_sup'_abs_le_of_hasSubgaussianMGF`.
- **Centered real Gaussian sub-Gaussianity and Lifshits' finite maximal inequality**:
  `ProbabilityTheory.hasSubgaussianMGF_of_hasLaw_gaussianReal_zero` (re-exported from
  `PaperLib.Probability.Concentration.GaussianLinearForm`),
  `PaperLib.ProbabilityTheory.hasSubgaussianMGF_of_hasLaw_gaussianReal_zero_of_le`,
  `PaperLib.ProbabilityTheory.integral_sup'_le_of_centered_gaussianReal`,
  `PaperLib.ProbabilityTheory.integral_univ_sup'_le_of_centered_gaussianReal`.
- **Singleton equality and sharpness of nonnegativity and zero mean**:
  `PaperLib.ProbabilityTheory.integral_sup'_singleton_centered_gaussianReal`,
  `PaperLib.ProbabilityTheory.exists_centered_gaussianReal_neg_sigma_gt`,
  `PaperLib.ProbabilityTheory.exists_uncentered_gaussianReal_sup'_gt`.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Integrability and Exponential Moment Envelope of Finite Sub-Gaussian Maxima -/

section SubgaussianIntegrable

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The pointwise maximum over a nonempty finite set `s` of `c`-sub-Gaussian random variables is
`P`-integrable. -/
theorem HasSubgaussianMGF.integrable_sup' {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} {c : ℝ≥0} (hsub : ∀ j ∈ s, HasSubgaussianMGF (X j) c P) :
    Integrable (fun ω ↦ s.sup' hs (fun j ↦ X j ω)) P :=
  integrable_finset_sup' hs fun j hj ↦ (hsub j hj).integrable

/-- The pointwise maximum over a nonempty finite set `s` of `c`-sub-Gaussian random variables is
`P`-almost everywhere measurable. -/
theorem HasSubgaussianMGF.aemeasurable_sup' {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} {c : ℝ≥0} (hsub : ∀ j ∈ s, HasSubgaussianMGF (X j) c P) :
    AEMeasurable (fun ω ↦ s.sup' hs (fun j ↦ X j ω)) P :=
  (HasSubgaussianMGF.integrable_sup' hs hsub).aemeasurable

/-- The pointwise absolute maximum over a nonempty finite set `s` of `c`-sub-Gaussian random
variables is `P`-integrable. -/
theorem HasSubgaussianMGF.integrable_sup'_abs {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} {c : ℝ≥0} (hsub : ∀ j ∈ s, HasSubgaussianMGF (X j) c P) :
    Integrable (fun ω ↦ s.sup' hs (fun j ↦ |X j ω|)) P :=
  integrable_finset_sup' hs fun j hj ↦ (hsub j hj).integrable.abs

/-- For any real parameter `t : ℝ`, `ω ↦ exp (t * sup'_{j ∈ s} X_j(ω))` is `P`-integrable whenever
each `X j` (`j ∈ s`) has a `c`-sub-Gaussian moment-generating function under `P`. -/
theorem HasSubgaussianMGF.integrable_exp_mul_sup' {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} {c : ℝ≥0} (hsub : ∀ j ∈ s, HasSubgaussianMGF (X j) c P) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * s.sup' hs (fun j ↦ X j ω))) P := by
  have hsum : Integrable (fun ω ↦ ∑ j ∈ s, Real.exp (t * X j ω)) P :=
    integrable_finsetSum s fun j hj ↦ (hsub j hj).integrable_exp_mul t
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (t * s.sup' hs (fun j ↦ X j ω))) P :=
    ((HasSubgaussianMGF.aemeasurable_sup' hs hsub).const_mul t).exp.aestronglyMeasurable
  refine hsum.mono' hmeas (ae_of_all P fun ω ↦ ?_)
  obtain ⟨j₀, hj₀, hsup⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ X j ω)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), hsup]
  exact Finset.single_le_sum (fun j _ ↦ Real.exp_nonneg (t * X j ω)) hj₀

end SubgaussianIntegrable

/-! ### 2. Pisier–Massart Finite Sub-Gaussian Maximal Inequalities -/

section SubgaussianMaximal

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Exponential moment envelope for the finite maximum of `c`-sub-Gaussian random variables:
for any `t ≥ 0`, `exp (t * 𝔼[max_{j ∈ s} X_j]) ≤ |s| * exp (c * t ^ 2 / 2)`. -/
theorem HasSubgaussianMGF.exp_mul_integral_sup'_le {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} {c : ℝ≥0} (hsub : ∀ j ∈ s, HasSubgaussianMGF (X j) c P)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (t * ∫ ω, s.sup' hs (fun j ↦ X j ω) ∂P) ≤
      (s.card : ℝ) * Real.exp ((c : ℝ) * t ^ 2 / 2) := by
  let M : Ω → ℝ := fun ω ↦ s.sup' hs (fun j ↦ X j ω)
  let m : ℝ := ∫ ω, M ω ∂P
  have hM_int : Integrable M P := HasSubgaussianMGF.integrable_sup' hs hsub
  have hM_exp : Integrable (fun ω ↦ Real.exp (t * M ω)) P :=
    HasSubgaussianMGF.integrable_exp_mul_sup' hs hsub t
  have hsub_int : Integrable (fun ω ↦ M ω - m) P := hM_int.sub (integrable_const m)
  have hlin_int : Integrable (fun ω ↦ 1 + t * (M ω - m)) P :=
    (integrable_const 1).add (hsub_int.const_mul t)
  have hmono : Monotone (fun x : ℝ ↦ Real.exp (t * x)) := fun x y hxy ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy ht)
  have hpt : ∀ ω, 1 + t * (M ω - m) ≤ Real.exp (-t * m) * Real.exp (t * M ω) := fun ω ↦ calc
    1 + t * (M ω - m) = t * (M ω - m) + 1 := add_comm _ _
    _ ≤ Real.exp (t * (M ω - m)) := Real.add_one_le_exp _
    _ = Real.exp (-t * m) * Real.exp (t * M ω) := by
      rw [← Real.exp_add]
      congr 1
      ring
  have hint_le : ∫ ω, (1 + t * (M ω - m)) ∂P ≤
      ∫ ω, Real.exp (-t * m) * Real.exp (t * M ω) ∂P :=
    integral_mono hlin_int (hM_exp.const_mul (Real.exp (-t * m))) hpt
  have hlhs : ∫ ω, (1 + t * (M ω - m)) ∂P = 1 := by
    rw [integral_add (integrable_const 1) (hsub_int.const_mul t), integral_const_mul,
      integral_sub hM_int (integrable_const m), integral_const, integral_const, probReal_univ]
    simp [m]
  rw [hlhs, integral_const_mul] at hint_le
  have hjensen : Real.exp (t * m) ≤ ∫ ω, Real.exp (t * M ω) ∂P := calc
    Real.exp (t * m) = Real.exp (t * m) * 1 := (mul_one _).symm
    _ ≤ Real.exp (t * m) * (Real.exp (-t * m) * ∫ ω, Real.exp (t * M ω) ∂P) :=
      mul_le_mul_of_nonneg_left hint_le (Real.exp_nonneg _)
    _ = Real.exp (t * m + -t * m) * ∫ ω, Real.exp (t * M ω) ∂P := by
      rw [Real.exp_add, mul_assoc]
    _ = ∫ ω, Real.exp (t * M ω) ∂P := by simp
  have hsum_int : Integrable (fun ω ↦ ∑ j ∈ s, Real.exp (t * X j ω)) P :=
    integrable_finsetSum s fun j hj ↦ (hsub j hj).integrable_exp_mul t
  have hsup_eq : (fun ω ↦ Real.exp (t * M ω)) =
      fun ω ↦ s.sup' hs (fun j ↦ Real.exp (t * X j ω)) := by
    ext ω
    exact Finset.apply_sup'_eq_sup'_comp hs (fun x : ℝ ↦ Real.exp (t * x))
      (fun x y ↦ hmono.map_sup x y)
  have hsup_int : Integrable (fun ω ↦ s.sup' hs (fun j ↦ Real.exp (t * X j ω))) P :=
    hsup_eq ▸ hM_exp
  calc Real.exp (t * m)
    _ ≤ ∫ ω, Real.exp (t * M ω) ∂P := hjensen
    _ = ∫ ω, s.sup' hs (fun j ↦ Real.exp (t * X j ω)) ∂P := by rw [hsup_eq]
    _ ≤ ∫ ω, (∑ j ∈ s, Real.exp (t * X j ω)) ∂P :=
      integral_mono hsup_int hsum_int fun ω ↦
        Finset.sup'_le hs _ fun j hj ↦
          Finset.single_le_sum (fun k _ ↦ Real.exp_nonneg (t * X k ω)) hj
    _ = ∑ j ∈ s, mgf (X j) P t :=
      integral_finsetSum s fun j hj ↦ (hsub j hj).integrable_exp_mul t
    _ ≤ ∑ _j ∈ s, Real.exp ((c : ℝ) * t ^ 2 / 2) :=
      Finset.sum_le_sum fun j hj ↦ (hsub j hj).mgf_le t
    _ = (s.card : ℝ) * Real.exp ((c : ℝ) * t ^ 2 / 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]

/-- **Pisier–Massart finite sub-Gaussian maximal inequality**: on a probability space, for any
nonempty finite family `(X j)_{j ∈ s}` of `c`-sub-Gaussian random variables (with no independence
assumption), `𝔼[max_{j ∈ s} X_j] ≤ √(2 * log |s|) * √c`. -/
theorem integral_sup'_le_of_hasSubgaussianMGF {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} {c : ℝ≥0} (hsub : ∀ j ∈ s, HasSubgaussianMGF (X j) c P) :
    ∫ ω, s.sup' hs (fun j ↦ X j ω) ∂P ≤ √(2 * Real.log (s.card : ℝ)) * √(c : ℝ) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs.card_pos) with hcard1 | hcard2
  · obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp hcard1.symm
    have hmean := (hsub j₀ (Finset.mem_singleton_self j₀)).integral_eq_zero
    simpa only [Finset.sup'_singleton, Finset.card_singleton, Nat.cast_one, Real.log_one,
      mul_zero, Real.sqrt_zero, zero_mul] using hmean.le
  rcases eq_zero_or_pos c with rfl | hc
  · have hae_all : ∀ᵐ ω ∂P, ∀ j ∈ s, X j ω = 0 :=
      (ae_ball_iff s.countable_toSet).mpr fun j hj ↦
        (hsub j hj).ae_eq_zero_of_hasSubgaussianMGF_zero
    have hae : (fun ω ↦ s.sup' hs (fun j ↦ X j ω)) =ᵐ[P] 0 := by
      filter_upwards [hae_all] with ω hω
      obtain ⟨j₀, hj₀, hsup⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ X j ω)
      simp [hsup, hω j₀ hj₀]
    rw [integral_congr_ae hae]
    simp
  have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr hc
  have hcard_gt_one : (1 : ℝ) < (s.card : ℝ) := Nat.one_lt_cast.mpr hcard2
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := zero_lt_one.trans hcard_gt_one
  have hlog_pos : 0 < Real.log (s.card : ℝ) := Real.log_pos hcard_gt_one
  have h2log_pos : 0 < 2 * Real.log (s.card : ℝ) := mul_pos two_pos hlog_pos
  have hsqrt_c_pos : 0 < √(c : ℝ) := Real.sqrt_pos.mpr hc_pos
  let t : ℝ := √(2 * Real.log (s.card : ℝ)) / √(c : ℝ)
  have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr h2log_pos) hsqrt_c_pos
  have hbound := HasSubgaussianMGF.exp_mul_integral_sup'_le hs hsub ht_pos.le
  rw [← Real.exp_log hcard_pos, ← Real.exp_add] at hbound
  have hexp_le : t * ∫ ω, s.sup' hs (fun j ↦ X j ω) ∂P ≤
      Real.log (s.card : ℝ) + (c : ℝ) * t ^ 2 / 2 :=
    Real.exp_le_exp.mp hbound
  have hct_eq : (c : ℝ) * t ^ 2 / 2 = Real.log (s.card : ℝ) := by
    dsimp only [t]
    rw [div_pow, Real.sq_sqrt h2log_pos.le, Real.sq_sqrt hc_pos.le]
    field_simp [hc_pos.ne']
  have hprod_eq : t * (√(2 * Real.log (s.card : ℝ)) * √(c : ℝ)) =
      2 * Real.log (s.card : ℝ) := by
    dsimp only [t]
    field_simp [hsqrt_c_pos.ne']
    rw [Real.sq_sqrt h2log_pos.le]
  exact le_of_mul_le_mul_left (by linarith) ht_pos

/-- **Two-sided Pisier–Massart finite sub-Gaussian maximal inequality**: on a probability space,
for any nonempty finite family `(X j)_{j ∈ s}` of `c`-sub-Gaussian random variables,
`𝔼[max_{j ∈ s} |X_j|] ≤ √(2 * log (2 * |s|)) * √c`. -/
theorem integral_sup'_abs_le_of_hasSubgaussianMGF {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} {c : ℝ≥0} (hsub : ∀ j ∈ s, HasSubgaussianMGF (X j) c P) :
    ∫ ω, s.sup' hs (fun j ↦ |X j ω|) ∂P ≤ √(2 * Real.log (2 * (s.card : ℝ))) * √(c : ℝ) := by
  let s₂ : Finset (ι × Bool) := s ×ˢ Finset.univ
  have hs₂ : s₂.Nonempty := hs.product Finset.univ_nonempty
  let Y : ι × Bool → Ω → ℝ := fun p ↦ if p.2 then X p.1 else -X p.1
  have hY : ∀ p ∈ s₂, HasSubgaussianMGF (Y p) c P := by
    intro p hp
    have hp1 : p.1 ∈ s := (Finset.mem_product.mp hp).1
    cases h : p.2
    · simpa only [Y, h, Bool.false_eq_true, ↓reduceIte] using (hsub p.1 hp1).neg
    · simpa only [Y, h, ↓reduceIte] using hsub p.1 hp1
  have hsup_eq : ∀ ω, s.sup' hs (fun j ↦ |X j ω|) = s₂.sup' hs₂ (fun p ↦ Y p ω) := by
    intro ω
    refine le_antisymm
      (Finset.sup'_le hs _ fun j hj ↦ ?_)
      (Finset.sup'_le hs₂ _ fun p hp ↦ ?_)
    · rcases le_total 0 (X j ω) with h0 | h0
      · have hmem : (j, true) ∈ s₂ := Finset.mem_product.mpr ⟨hj, Finset.mem_univ true⟩
        rw [abs_of_nonneg h0]
        exact Finset.le_sup' (f := fun p : ι × Bool ↦ Y p ω) hmem
      · have hmem : (j, false) ∈ s₂ := Finset.mem_product.mpr ⟨hj, Finset.mem_univ false⟩
        rw [abs_of_nonpos h0]
        exact Finset.le_sup' (f := fun p : ι × Bool ↦ Y p ω) hmem
    · have hp1 : p.1 ∈ s := (Finset.mem_product.mp hp).1
      cases h : p.2
      · simp only [Y, h, Bool.false_eq_true, ↓reduceIte, Pi.neg_apply]
        exact (neg_le_abs (X p.1 ω)).trans (Finset.le_sup' (f := fun j ↦ |X j ω|) hp1)
      · simp only [Y, h, ↓reduceIte]
        exact (le_abs_self (X p.1 ω)).trans (Finset.le_sup' (f := fun j ↦ |X j ω|) hp1)
  have hcard : (s₂.card : ℝ) = 2 * (s.card : ℝ) := by
    simp only [s₂, Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.cast_mul,
      Nat.cast_ofNat]
    ring
  simp_rw [hsup_eq]
  simpa only [hcard] using integral_sup'_le_of_hasSubgaussianMGF hs₂ hY

end SubgaussianMaximal

/-! ### 3. Centered Gaussian Finite Maximal Inequalities (Lifshits) -/

section CenteredGaussianMaximal

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Every centered real Gaussian random variable `HasLaw X (gaussianReal 0 v) P` has a
`c`-sub-Gaussian moment-generating function under `P` for every variance proxy `c ≥ v`. -/
theorem hasSubgaussianMGF_of_hasLaw_gaussianReal_zero_of_le {X : Ω → ℝ} {v c : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (hvc : v ≤ c) :
    HasSubgaussianMGF X c P := by
  have hsub := hasSubgaussianMGF_of_hasLaw_gaussianReal_zero hX
  refine ⟨hsub.integrable_exp_mul, fun t ↦ (hsub.mgf_le t).trans ?_⟩
  exact Real.exp_le_exp.mpr <|
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hvc) (sq_nonneg t)) zero_le_two

/-- **Centered Gaussian finite maximal inequality (Lifshits 1995, p. 180)**: for any nonempty
finite family `(X j)_{j ∈ s}` of centered real Gaussian random variables on `(Ω, P)` satisfying
`∫ ω, X j ω ^ 2 ∂P ≤ σ ^ 2` with `0 ≤ σ` (and no independence assumption),
`∫ ω, s.sup' hs (fun j ↦ X j ω) ∂P ≤ √(2 * log |s|) * σ`. -/
theorem integral_sup'_le_of_centered_gaussianReal {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hgauss : ∀ j ∈ s, ∃ v : ℝ≥0, HasLaw (X j) (gaussianReal 0 v) P)
    (hvar : ∀ j ∈ s, ∫ ω, X j ω ^ 2 ∂P ≤ σ ^ 2) :
    ∫ ω, s.sup' hs (fun j ↦ X j ω) ∂P ≤ √(2 * Real.log (s.card : ℝ)) * σ := by
  have ⟨j₀, hj₀⟩ := hs
  obtain ⟨v₀, hv₀⟩ := hgauss j₀ hj₀
  have hmap_prob : IsProbabilityMeasure (P.map (X j₀)) :=
    hv₀.map_eq.symm ▸ inferInstance
  have hprob : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hv₀.aemeasurable).mp hmap_prob
  let c : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hsub : ∀ j ∈ s, HasSubgaussianMGF (X j) c P := by
    intro j hj
    obtain ⟨v, hv⟩ := hgauss j hj
    have hsq_eq : (v : ℝ) = ∫ ω, X j ω ^ 2 ∂P := by
      have hmap_sq : ∫ x : ℝ, x ^ 2 ∂(P.map (X j)) = ∫ ω, X j ω ^ 2 ∂P :=
        integral_map hv.aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable
      rw [hv.map_eq, TauCeti.Probability.integral_sq_gaussianReal 0 v] at hmap_sq
      simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using hmap_sq
    have hvc : v ≤ c := NNReal.coe_le_coe.mp (hsq_eq.trans_le (hvar j hj))
    exact hasSubgaussianMGF_of_hasLaw_gaussianReal_zero_of_le hv hvc
  calc ∫ ω, s.sup' hs (fun j ↦ X j ω) ∂P
    _ ≤ √(2 * Real.log (s.card : ℝ)) * √(c : ℝ) :=
      integral_sup'_le_of_hasSubgaussianMGF hs hsub
    _ = √(2 * Real.log (s.card : ℝ)) * σ := by
      have hc_coe : (c : ℝ) = σ ^ 2 := rfl
      rw [hc_coe, Real.sqrt_sq hσ]

/-- Finite-index-type form of Lifshits' centered Gaussian maximal inequality over `[Fintype ι]`
`[Nonempty ι]`: if each `X j` is a centered real Gaussian under `P` and
`max_{j : ι} ∫ ω, X j ω ^ 2 ∂P ≤ σ ^ 2` with `0 ≤ σ`, then
`∫ ω, max_{j : ι} X j ω ∂P ≤ √(2 * log |ι|) * σ`. -/
theorem integral_univ_sup'_le_of_centered_gaussianReal [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hgauss : ∀ j : ι, ∃ v : ℝ≥0, HasLaw (X j) (gaussianReal 0 v) P)
    (hvar : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∫ ω, X j ω ^ 2 ∂P) ≤ σ ^ 2) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ X j ω) ∂P ≤
      √(2 * Real.log (Fintype.card ι : ℝ)) * σ := by
  have h := integral_sup'_le_of_centered_gaussianReal Finset.univ_nonempty hσ
    (fun j _ ↦ hgauss j)
    (fun j hj ↦ (Finset.le_sup' (fun k ↦ ∫ ω, X k ω ^ 2 ∂P) hj).trans hvar)
  rwa [Finset.card_univ] at h

end CenteredGaussianMaximal

/-! ### 4. Singleton Equality and Hypothesis-Sharpness Witnesses -/

section SharpnessWitnesses

/-- Singleton base case: for a single centered Gaussian variable `X j₀` with law
`gaussianReal 0 v`, both the expected maximum over `{j₀}` and the upper bound
`√(2 * log |{j₀}|) * σ` vanish identically. -/
theorem integral_sup'_singleton_centered_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (j₀ : ι) {X : ι → Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw (X j₀) (gaussianReal 0 v) P) (σ : ℝ) :
    ∫ ω, ({j₀} : Finset ι).sup' (Finset.singleton_nonempty j₀) (fun j ↦ X j ω) ∂P = 0 ∧
      ∫ ω, ({j₀} : Finset ι).sup' (Finset.singleton_nonempty j₀) (fun j ↦ X j ω) ∂P =
        √(2 * Real.log (({j₀} : Finset ι).card : ℝ)) * σ := by
  have hmean : ∫ ω, X j₀ ω ∂P = 0 := by
    have hmap : ∫ x : ℝ, x ∂(P.map (X j₀)) = ∫ ω, X j₀ ω ∂P :=
      integral_map hX.aemeasurable measurable_id.aestronglyMeasurable
    rw [hX.map_eq, integral_id_gaussianReal] at hmap
    exact hmap.symm
  simp only [Finset.sup'_singleton, Finset.card_singleton, Nat.cast_one, Real.log_one, mul_zero,
    Real.sqrt_zero, zero_mul, hmean, and_self]

/-- Sharpness of `0 ≤ σ`: on `gaussianReal 0 1` with `N = 2` centered standard Gaussians `id` and
`-id` and `σ = -1 < 0`, every second moment equals `1 ≤ σ ^ 2`, yet
`√(2 * log 2) * σ < 0 < √(2 / π) = 𝔼[max(X_0, X_1)]`. -/
theorem exists_centered_gaussianReal_neg_sigma_gt :
    ∃ (X : Fin 2 → ℝ → ℝ) (σ : ℝ),
      σ < 0 ∧
      (∀ j : Fin 2, ∃ v : ℝ≥0, HasLaw (X j) (gaussianReal 0 v) (gaussianReal 0 1)) ∧
      (∀ j : Fin 2, ∫ x, X j x ^ 2 ∂gaussianReal 0 1 ≤ σ ^ 2) ∧
      √(2 * Real.log (Fintype.card (Fin 2) : ℝ)) * σ <
        ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ X j x) ∂gaussianReal 0 1 := by
  let X : Fin 2 → ℝ → ℝ := fun j ↦ if j.1 = 0 then id else -id
  refine ⟨X, -1, by norm_num, ?_, ?_, ?_⟩
  · intro j
    refine ⟨1, ?_⟩
    have hid : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
    fin_cases j
    · simpa only [X, Fin.zero_eta, Fin.val_zero, ↓reduceIte] using hid
    · have hneg := gaussianReal_neg hid
      rw [neg_zero] at hneg
      simpa only [X, Fin.mk_one, Fin.val_one, one_ne_zero, ↓reduceIte] using hneg
  · intro j
    have hsq : (fun x : ℝ ↦ X j x ^ 2) = fun x : ℝ ↦ x ^ 2 := by
      ext x
      fin_cases j <;> simp [X]
    rw [hsq, TauCeti.Probability.integral_sq_gaussianReal 0 1]
    norm_num
  · have hsup : ∀ x : ℝ, Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 2 ↦ X j x) = |x| := by
      intro x
      have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      have h01 : ({0, 1} : Finset (Fin 2)).sup' ⟨0, by simp⟩ (fun j ↦ X j x) =
          max x (-x) := by
        rw [Finset.sup'_insert ⟨1, Finset.mem_singleton_self 1⟩, Finset.sup'_singleton]
        simp [X]
      have hcongr : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 2 ↦ X j x) =
          ({0, 1} : Finset (Fin 2)).sup' ⟨0, by simp⟩ (fun j ↦ X j x) := by
        congr
      rw [hcongr, h01, abs_eq_max_neg]
    simp_rw [hsup]
    rw [TauCeti.Probability.integral_abs_gaussianReal 1]
    have hpos_rhs : 0 < √(2 * ((1 : ℝ≥0) : ℝ) / π) :=
      Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)
    have hlog2 : 0 < Real.log (Fintype.card (Fin 2) : ℝ) := by
      rw [Fintype.card_fin]
      exact Real.log_pos (by norm_num)
    have hneg_lhs : √(2 * Real.log (Fintype.card (Fin 2) : ℝ)) * (-1) < 0 := by
      have hsqrt_pos : 0 < √(2 * Real.log (Fintype.card (Fin 2) : ℝ)) :=
        Real.sqrt_pos.mpr (mul_pos two_pos hlog2)
      linarith
    exact hneg_lhs.trans hpos_rhs

/-- Sharpness of centeredness (`m = 0`): under the uncentered degenerate Gaussian law
`gaussianReal 1 0 = Measure.dirac 1` with `σ = 1 ≥ 0`, the coordinate variable is Gaussian with
both raw second moment and variance at most `σ ^ 2`, yet `√(2 * log 1) * σ = 0 < 1 = 𝔼[max X_j]`. -/
theorem exists_uncentered_gaussianReal_sup'_gt :
    ∃ (X : Fin 1 → ℝ → ℝ) (m : ℝ) (v : ℝ≥0) (σ : ℝ),
      0 ≤ σ ∧
      (∀ j : Fin 1, HasLaw (X j) (gaussianReal m v) (gaussianReal 1 0)) ∧
      (∀ j : Fin 1, ∫ x, X j x ^ 2 ∂gaussianReal 1 0 ≤ σ ^ 2) ∧
      (∀ j : Fin 1, Var[X j; gaussianReal 1 0] ≤ σ ^ 2) ∧
      √(2 * Real.log (Fintype.card (Fin 1) : ℝ)) * σ <
        ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ X j x) ∂gaussianReal 1 0 := by
  refine ⟨fun _ x ↦ x, 1, 0, 1, zero_le_one, ?_, ?_, ?_, ?_⟩
  · intro _
    exact ⟨measurable_id.aemeasurable, Measure.map_id⟩
  · intro _
    rw [TauCeti.Probability.integral_sq_gaussianReal 1 0]
    norm_num
  · intro _
    rw [variance_fun_id_gaussianReal]
    norm_num
  · have hsup : ∀ x : ℝ, Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 1 ↦ x) = x :=
      fun x ↦ Finset.sup'_const Finset.univ_nonempty x
    simp_rw [hsup]
    rw [integral_id_gaussianReal, Fintype.card_fin, Nat.cast_one, Real.log_one, mul_zero,
      Real.sqrt_zero, zero_mul]
    exact zero_lt_one

end SharpnessWitnesses

end PaperLib.ProbabilityTheory
