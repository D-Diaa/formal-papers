module

public import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.BasisHilbertSchmidt
public import PaperLib.Probability.StochasticPartialDifferentialEquation.MildSolution

import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.HilbertMartingaleBdg
import PaperLib.Probability.VariationalSPDE.CylindricalElem
import PaperLib.Probability.VariationalSPDE.CylindricalStop
import PaperLib.Probability.VariationalSPDE.CylindricalWiener
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Singular Spectral Semigroup Kernel Operators and $L^p$ Continuity

Reusable kernel operators, uniform damped trace bounds, Hilbert–Schmidt energy integrability, and
$L^p$ temporal continuity estimates for Da Prato–Zabczyk singular mild stochastic convolutions on
spectral embeddings `IsSpectralEmbedding b ev c η₀ ι e₀ M₀`.

## Main definitions

- `PaperLib.ProbabilityTheory.singularVec`: basis-vector columns of the singular mild
  convolution kernel at terminal time `t`.
- `PaperLib.ProbabilityTheory.singularOp`: Hilbert–Schmidt singular mild kernel operator at time
  `t` built from `singularVec`.

## Main results

- `PaperLib.ProbabilityTheory.exists_null_mask_set`: null-set masking at time `0` for complete
  filtrations.
- `PaperLib.ProbabilityTheory.exists_uniform_damped_trace_bound`: uniform trace-decay bound for
  `HasSpectralSummabilityGap`.
- `PaperLib.ProbabilityTheory.continuous_spectralSemigroupOp_joint`: joint continuity of
  `(t, x) ↦ S(t) x`.
- `PaperLib.ProbabilityTheory.isCylindricalHSWienerIntegral_mono_horizon`: restriction of a
  cylindrical Hilbert–Schmidt Wiener integral to a smaller horizon `t ≤ T`.
- `PaperLib.ProbabilityTheory.integrable_sq_of_nonneg_integrable_rpow`: `L^p(P)` to `L^2(P)`
  embedding for nonnegative functions on a finite measure space (`2 ≤ p`).
- `PaperLib.ProbabilityTheory.singularOp_eq_zero`,
  `PaperLib.ProbabilityTheory.singularVec_summable`,
  `PaperLib.ProbabilityTheory.singularVec_isStronglyProgressiveOn`,
  `PaperLib.ProbabilityTheory.singularOp_comp_inner_eq`,
  `PaperLib.ProbabilityTheory.singularOp_hsNorm_sq_eq`,
  `PaperLib.ProbabilityTheory.singularOp_hsNorm_sq_integrable`: coordinate, progressive
  measurability, norm, and square-integrability properties of `singularVec` and `singularOp`.
- `PaperLib.ProbabilityTheory.singularOp_diff_Lp_tendsto`: $L^p(P)$ continuity on `[0, T]` of
  the diagonal singular Wiener integral `t ↦ Y t t`.

## References

- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
  University Press, 2014, Chapter 5, DOI `10.1017/CBO9781107295513`.
-/

public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace NNReal ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Null Masking, Damped Trace Bound, and Semigroup Continuity -/

section Helpers

/-- Mask an `a.e.` property `Q` on a `P`-full `ℱ 0`-measurable set `G` whenever `P`-null sets are
`ℱ 0`-measurable. -/
theorem exists_null_mask_set {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂P, Q ω)
    (hnull : ∀ ⦃N : Set Ω⦄, MeasurableSet[mΩ] N → P N = 0 → MeasurableSet[ℱ 0] N) :
    ∃ G : Set Ω, MeasurableSet[ℱ 0] G ∧ (∀ᵐ ω ∂P, ω ∈ G) ∧ ∀ ω ∈ G, Q ω := by
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hQ)
  refine ⟨Nᶜ, (hnull hN_meas hN_zero).compl, ?_, fun ω hω ↦ ?_⟩
  · rw [ae_iff]
    simpa only [Set.mem_compl_iff, not_not, Set.ofPred_mem_eq] using hN_zero
  · by_contra hnot
    exact hω (hN_sub hnot)

/-- Uniform damped trace bound for any `HasSpectralSummabilityGap ev c η₀` and `α ∈ [0, η₀ / 2)`. -/
theorem exists_uniform_damped_trace_bound {ev : ℕ → ℝ} {c η₀ : ℝ}
    (hgap : HasSpectralSummabilityGap ev c η₀) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) (η₀ / 2)) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ C > 0, 2 * α + r < 1 ∧
      ∀ {lam u : ℝ}, 0 ≤ lam → 0 < u →
        Summable (fun k : ℕ ↦ Real.exp (-2 * (ev k + lam) * u)) ∧
        u ^ (-2 * α) * (∑' k : ℕ, Real.exp (-2 * (ev k + lam) * u)) ≤
          C * u ^ (-(2 * α + r)) := by
  have hη₀_pos : 0 < η₀ := hgap.2.1
  let η : ℝ := (η₀ + 2 * α) / 2
  have hη0 : 0 < η := by dsimp [η]; linarith [hα.1]
  have hη1 : η < η₀ := by dsimp [η]; linarith [hα.2]
  let r : ℝ := 1 - η
  have hr0 : 0 < r := by dsimp [r]; linarith [hgap.2.2.1]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have h2αr : 2 * α + r < 1 := by dsimp [r, η]; linarith [hα.2]
  have hsum_ev : Summable fun k : ℕ ↦ (ev k) ^ (-r) := hgap.2.2.2.2 η ⟨hη0, hη1⟩
  have hS_pos : 0 < ∑' k : ℕ, (ev k) ^ (-r) :=
    hsum_ev.tsum_pos (fun k ↦ Real.rpow_nonneg (hgap.nonneg_at k) _) 0
      (Real.rpow_pos_of_pos (hgap.pos_at 0) _)
  let K : ℝ := (r / (2 * Real.exp 1)) ^ r
  have hK_pos : 0 < K := Real.rpow_pos_of_pos (div_pos hr0 (by positivity)) r
  refine ⟨r, ⟨hr0, hr1⟩, K * ∑' k : ℕ, (ev k) ^ (-r), mul_pos hK_pos hS_pos, h2αr,
    fun {lam u} hlam hu ↦ ?_⟩
  have hpt : ∀ k : ℕ, Real.exp (-2 * (ev k + lam) * u) ≤
      (K * u ^ (-r)) * (ev k) ^ (-r) := fun k ↦ by
    have hevk : 0 < ev k := hgap.pos_at k
    have h1 : Real.exp (-2 * (ev k + lam) * u) ≤ Real.exp (-2 * (ev k * u)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 := exp_neg_two_mul_le_rpow hr0 (mul_pos hevk hu)
    rw [Real.mul_rpow hevk.le hu.le] at h2
    calc Real.exp (-2 * (ev k + lam) * u)
        ≤ Real.exp (-2 * (ev k * u)) := h1
      _ ≤ K * ((ev k) ^ (-r) * u ^ (-r)) := h2
      _ = (K * u ^ (-r)) * (ev k) ^ (-r) := by ring
  have hsumm : Summable fun k : ℕ ↦ Real.exp (-2 * (ev k + lam) * u) :=
    Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) hpt (hsum_ev.mul_left _)
  refine ⟨hsumm, ?_⟩
  have hsum_le : ∑' k : ℕ, Real.exp (-2 * (ev k + lam) * u) ≤
      (K * ∑' k : ℕ, (ev k) ^ (-r)) * u ^ (-r) := by
    calc ∑' k : ℕ, Real.exp (-2 * (ev k + lam) * u)
        ≤ ∑' k : ℕ, (K * u ^ (-r)) * (ev k) ^ (-r) :=
          hsumm.tsum_le_tsum hpt (hsum_ev.mul_left _)
      _ = (K * ∑' k : ℕ, (ev k) ^ (-r)) * u ^ (-r) := by
          rw [tsum_mul_left]; ring
  calc u ^ (-2 * α) * ∑' k : ℕ, Real.exp (-2 * (ev k + lam) * u)
      ≤ u ^ (-2 * α) * ((K * ∑' k : ℕ, (ev k) ^ (-r)) * u ^ (-r)) :=
        mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hu.le _)
    _ = (K * ∑' k : ℕ, (ev k) ^ (-r)) * (u ^ (-2 * α) * u ^ (-r)) := by ring
    _ = (K * ∑' k : ℕ, (ev k) ^ (-r)) * u ^ (-(2 * α + r)) := by
        rw [← Real.rpow_add hu]; congr 2; ring

/-- Joint continuity of `(t, x) ↦ b.spectralSemigroupOp ev hev t x` on `ℝ × H`. -/
theorem continuous_spectralSemigroupOp_joint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k) :
    Continuous (fun p : ℝ × H ↦ b.spectralSemigroupOp ev hev p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
    (b.continuous_spectralSemigroupOp_real_apply ev hev x₀).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun {p} hp ↦ ?_⟩
  have hp1 : dist p.1 t₀ < δ := (le_max_left _ _).trans_lt (hp.trans_le (min_le_left _ _))
  have hp2 : dist p.2 x₀ < ε / 2 := (le_max_right _ _).trans_lt (hp.trans_le (min_le_right _ _))
  have h1 : ‖b.spectralSemigroupOp ev hev p.1 (p.2 - x₀)‖ ≤ ‖p.2 - x₀‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (b.norm_spectralSemigroupOp_le_one ev hev p.1))
  have h2 : ‖b.spectralSemigroupOp ev hev p.1 x₀ - b.spectralSemigroupOp ev hev t₀ x₀‖ <
      ε / 2 := by
    simpa [dist_eq_norm] using hcont hp1
  rw [dist_eq_norm] at hp2 ⊢
  calc ‖b.spectralSemigroupOp ev hev p.1 p.2 - b.spectralSemigroupOp ev hev t₀ x₀‖
      = ‖b.spectralSemigroupOp ev hev p.1 (p.2 - x₀) +
          (b.spectralSemigroupOp ev hev p.1 x₀ - b.spectralSemigroupOp ev hev t₀ x₀)‖ := by
          rw [map_sub]; abel_nf
    _ ≤ ‖b.spectralSemigroupOp ev hev p.1 (p.2 - x₀)‖ +
          ‖b.spectralSemigroupOp ev hev p.1 x₀ - b.spectralSemigroupOp ev hev t₀ x₀‖ :=
          norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (h1.trans_lt hp2) h2
    _ = ε := add_halves ε

/-- Restriction of a cylindrical Hilbert–Schmidt Wiener integral from `[0, T]` to `[0, t]` for
`t ≤ T`. -/
theorem isCylindricalHSWienerIntegral_mono_horizon {Ω κ U H : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {t T : ℝ≥0} (ht : t ≤ T)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) :
    IsCylindricalHSWienerIntegral ℱ P β e t Φ I := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  have hsup_sm : HasContinuousSupMoment ℱ P t 2 I := by
    refine ⟨fun u hu ↦ hI.hasContinuousSupMoment.stronglyAdapted (hu.trans ht),
      fun ω ↦ (hI.hasContinuousSupMoment.continuousOn_path ω).mono (Set.Iic_subset_Iic.mpr ht), ?_⟩
    have hmeas := measurable_sSup_norm_image_Iic (T := t)
      (fun u hu ↦ (hI.hasContinuousSupMoment.stronglyAdapted (hu.trans ht)).mono (ℱ.le u))
      (fun ω ↦ (hI.hasContinuousSupMoment.continuousOn_path ω).mono (Set.Iic_subset_Iic.mpr ht))
    refine hI.hasContinuousSupMoment.memLp_sSup_norm.mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hcomp_t : IsCompact (Iic t) := by rw [← Icc_bot]; exact isCompact_Icc
    have hcomp_T : IsCompact (Iic T) := by rw [← Icc_bot]; exact isCompact_Icc
    have hbdd_t : BddAbove ((fun s : ℝ≥0 ↦ ‖I s ω‖) '' Iic t) :=
      (hcomp_t.image_of_continuousOn
        ((hI.hasContinuousSupMoment.continuousOn_path ω).mono
          (Set.Iic_subset_Iic.mpr ht)).norm).bddAbove
    have hbdd_T : BddAbove ((fun s : ℝ≥0 ↦ ‖I s ω‖) '' Iic T) :=
      (hcomp_T.image_of_continuousOn
        (hI.hasContinuousSupMoment.continuousOn_path ω).norm).bddAbove
    rw [Real.norm_of_nonneg ((norm_nonneg _).trans
      (le_csSup hbdd_t ⟨0, (zero_le : (0 : ℝ≥0) ≤ t), rfl⟩))]
    refine csSup_le ((nonempty_Iic (a := t)).image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact le_csSup hbdd_T ⟨u, hu.trans ht, rfl⟩
  have hae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 t) :=
    hI.ae_integrableOn_hilbertSchmidtNorm_sq.mono fun ω hω ↦ hω.mono_set hsub
  have hint : Integrable (fun ω ↦
      ∫ s in Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
    have hsm : StronglyMeasurable[ℱ t] (fun ω ↦
        ∫ s in Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) :=
      (isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hI.isStronglyProgressiveOn
        (fun _ hs ω ↦ hI.isHilbertSchmidt hs ω)).stronglyMeasurable_setIntegral_Icc ht
    refine hI.integrable_integral_hilbertSchmidtNorm_sq.mono'
      (StronglyMeasurable.aestronglyMeasurable (StronglyMeasurable.mono hsm (ℱ.le t))) ?_
    filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq, hae] with ω hωT _
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    exact setIntegral_mono_set hωT (.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun s hs ↦ hsub hs)
  refine ⟨fun u hu ↦ hI.isStronglyProgressiveOn u (hu.trans ht),
    fun u hu ω ↦ hI.isHilbertSchmidt (hu.trans ht) ω, hae, hint, hsup_sm, hI.eval_zero,
    fun u hu ↦ hI.integral_eq_zero (hu.trans ht),
    fun u hu ↦ hI.integral_norm_sq_eq (hu.trans ht),
    fun u hu n F τ Ψ ↦ hI.tendsto_elemIntegral (hu.trans ht)⟩

/-- On a finite measure space, a nonnegative function in `L^p(P)` (`2 ≤ p`) lies in `L^2(P)`. -/
theorem integrable_sq_of_nonneg_integrable_rpow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {M : Ω → ℝ} (hM_nn : ∀ ω, 0 ≤ M ω)
    {p : ℝ} (hp : 2 ≤ p) (hM_meas : AEStronglyMeasurable M P)
    (hM_int : Integrable (fun ω ↦ M ω ^ p) P) :
    Integrable (fun ω ↦ M ω ^ 2) P := by
  refine ((integrable_const (1 : ℝ)).add hM_int).mono'
    (AEStronglyMeasurable.pow hM_meas 2) ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change M ω ^ 2 ≤ 1 + M ω ^ p
  rcases le_total (M ω) 1 with h1 | h1
  · have hsq : M ω ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (hM_nn ω) h1 2
    linarith [Real.rpow_nonneg (hM_nn ω) p]
  · have hpow : M ω ^ 2 ≤ M ω ^ p := by
      rw [← Real.rpow_natCast (M ω) 2]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by exact_mod_cast hp)
    linarith

end Helpers

/-! ### 2. Singular Mild Semigroup Operator and Kernel API -/

section SingularOpAPI

/-- Basis-vector columns of the singular mild convolution kernel at terminal time `t`. -/
@[expose] def singularVec {Ω H H₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (e₀ : ℕ → H₀) (α lam T : ℝ) (Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)) (t : ℝ≥0) (j : ℕ)
    (s : ℝ≥0) (ω : Ω) : H :=
  if 0 < (s : ℝ) ∧ s < t ∧ (s : ℝ) ≤ T then
    (((t : ℝ) - (s : ℝ)) ^ (-α) * Real.exp (-lam * ((t : ℝ) - (s : ℝ)))) •
      b.spectralSemigroupOp ev hev ((t : ℝ) - (s : ℝ)) (Φ s ω (e₀ j))
  else 0

/-- Hilbert–Schmidt singular mild kernel operator at time `t` built from `singularVec`. -/
@[expose] def singularOp {Ω H H₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ)
    (hev : ∀ k, 0 ≤ ev k) (e₀ : ℕ → H₀) (α lam T : ℝ) (Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H))
    (t s : ℝ≥0) (ω : Ω) : H →L[ℝ] H :=
  hsOpOfBasisVecs b (fun j ↦ singularVec b ev hev e₀ α lam T Φ t j s ω)

/-- Outside `0 < (s : ℝ) ∧ s < t ∧ (s : ℝ) ≤ T`, `singularOp` vanishes. -/
theorem singularOp_eq_zero {Ω H H₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ)
    (hev : ∀ k, 0 ≤ ev k) (e₀ : ℕ → H₀) (α lam T : ℝ) (Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H))
    {t s : ℝ≥0} (ω : Ω) (hs : ¬ (0 < (s : ℝ) ∧ s < t ∧ (s : ℝ) ≤ T)) :
    singularOp b ev hev e₀ α lam T Φ t s ω = 0 := by
  ext x
  have hvec0 : ∀ j : ℕ, singularVec b ev hev e₀ α lam T Φ t j s ω = 0 :=
    fun j ↦ by rw [singularVec]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hs h)
  simp [singularOp, hvec0]

/-- Square-norm summability of the basis-column family `singularVec`. -/
theorem singularVec_summable {Ω H H₀ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {α lam T : ℝ} (hα : α ∈ Ico (0 : ℝ) (η₀ / 2)) (hlam : 0 ≤ lam)
    {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)}
    (hsymm : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ s ω))
    (t s : ℝ≥0) (ω : Ω) :
    Summable fun j : ℕ ↦
      ‖singularVec b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ α lam T Φ
        t j s ω‖ ^ 2 := by
  classical
  have hgap := (isSpectralEmbedding_iff.mp hemb).1
  by_cases hs : 0 < (s : ℝ) ∧ s < t ∧ (s : ℝ) ≤ T
  · obtain ⟨r, _, C, _, _, htr⟩ := exists_uniform_damped_trace_bound hgap hα
    have hts : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hs.2.1)
    have hsumm_exp := (htr hlam hts).1
    have hts_eq : ∀ j : ℕ, ‖singularVec b ev hgap.nonneg_at e₀ α lam T Φ t j s ω‖ ^ 2 =
        ((t : ℝ) - (s : ℝ)) ^ (-2 * α) *
          ‖Real.exp (-lam * ((t : ℝ) - (s : ℝ))) •
            b.spectralSemigroupOp ev hgap.nonneg_at ((t : ℝ) - (s : ℝ)) (Φ s ω (e₀ j))‖ ^ 2 :=
      fun j ↦ by
        rw [singularVec, ite_eq_left_iff.mpr fun h ↦ False.elim (h hs), mul_smul, norm_smul,
          mul_pow, Real.norm_of_nonneg (Real.rpow_nonneg hts.le _), ← Real.rpow_natCast,
          ← Real.rpow_mul hts.le]
        ring_nf
    simp_rw [hts_eq]
    exact (tsum_norm_sq_damped_spectralSemigroupOp_le b hgap.nonneg_at
      (isSpectralEmbedding_iff.mp hemb).2.2.2.2
      (isSymmetricOnBasis_iff.mp (hsymm s ω hs.1 hs.2.2)) hts.le hsumm_exp).1.mul_left _
  · have h0 : ∀ j : ℕ, singularVec b ev hgap.nonneg_at e₀ α lam T Φ t j s ω = 0 :=
      fun j ↦ by rw [singularVec]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hs h)
    simp [h0]

/-- Strong progressive measurability of each basis column `singularVec`. -/
theorem singularVec_isStronglyProgressiveOn {Ω H H₀ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {ℱ : Filtration ℝ≥0 mΩ} (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (e₀ : ℕ → H₀) (α lam T : ℝ) {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)}
    (hprog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ s ω (e₀ j)))
    (t M : ℝ≥0) (j : ℕ) :
    IsStronglyProgressiveOn ℱ M (singularVec b ev hev e₀ α lam T Φ t j) := by
  classical
  have _ : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have _ : SecondCountableTopology H := secondCountableTopology_of_hilbertBasis b
  let mH : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  intro u _
  let mU : MeasurableSpace (Iic u × Ω) := Subtype.instMeasurableSpace.prod (ℱ u)
  let Φ_cut : Iic u × Ω → H := fun p ↦
    if (p.1 : ℝ) ≤ T then Φ (min p.1.1 T.toNNReal) p.2 (e₀ j) else 0
  have hcoe_meas : @Measurable (Iic u × Ω) ℝ mU inferInstance
      (fun p : Iic u × Ω ↦ (p.1 : ℝ)) :=
    (NNReal.continuous_coe.measurable.comp continuous_subtype_val.measurable).comp
      (@measurable_fst _ _ Subtype.instMeasurableSpace (ℱ u))
  have hΦ_cut_sm : StronglyMeasurable[mU] Φ_cut := by
    have hset : @MeasurableSet (Iic u × Ω) mU {p : Iic u × Ω | (p.1 : ℝ) ≤ T} :=
      hcoe_meas measurableSet_Iic
    refine StronglyMeasurable.ite hset ?_ stronglyMeasurable_const
    by_cases huT : u ≤ T.toNNReal
    · exact (show (fun p : Iic u × Ω ↦ Φ (min p.1.1 T.toNNReal) p.2 (e₀ j)) =
        fun p : Iic u × Ω ↦ Φ p.1.1 p.2 (e₀ j) from
        funext fun p ↦ congrArg (fun r ↦ Φ r p.2 (e₀ j)) (min_eq_left (p.1.2.trans huT))) ▸
          hprog j u huT
    · let ψ : Iic u × Ω → Iic T.toNNReal × Ω :=
        fun p ↦ (⟨min p.1.1 T.toNNReal, min_le_right _ _⟩, p.2)
      have hTle : T.toNNReal ≤ u := le_of_not_ge huT
      have hψ : @Measurable (Iic u × Ω) (Iic T.toNNReal × Ω) mU
          (Subtype.instMeasurableSpace.prod (ℱ T.toNNReal)) ψ := by
        refine @Measurable.prodMk (Iic u × Ω) mU (Iic T.toNNReal) Ω
          Subtype.instMeasurableSpace (ℱ T.toNNReal) _ _ ?_ ?_
        · exact ((continuous_subtype_val.measurable.min measurable_const).comp
            (@measurable_fst _ _ Subtype.instMeasurableSpace (ℱ u))).subtype_mk
        · exact (@measurable_snd (Iic u) Ω Subtype.instMeasurableSpace (ℱ T.toNNReal)).mono
            (MeasurableSpace.prod_mono le_rfl (ℱ.mono hTle)) le_rfl
      exact (hprog j T.toNNReal le_rfl).comp_measurable hψ
  let G : ℝ × H → H := fun q ↦
    (((t : ℝ) - q.1) ^ (-α) * Real.exp (-lam * ((t : ℝ) - q.1))) •
      b.spectralSemigroupOp ev hev ((t : ℝ) - q.1) q.2
  have hG_meas : @Measurable (ℝ × H) H inferInstance mH G := by
    have hsc : Measurable
        (fun r : ℝ ↦ ((t : ℝ) - r) ^ (-α) * Real.exp (-lam * ((t : ℝ) - r))) :=
      (((measurable_const.sub measurable_id).pow_const (-α)).mul
        (Real.measurable_exp.comp (measurable_const.mul (measurable_const.sub measurable_id))))
    have hop : @Continuous (ℝ × H) H _ _
        (fun q : ℝ × H ↦ b.spectralSemigroupOp ev hev ((t : ℝ) - q.1) q.2) :=
      (continuous_spectralSemigroupOp_joint b ev hev).comp
        ((continuous_const.sub continuous_fst).prodMk continuous_snd)
    exact (hsc.comp measurable_fst).smul hop.measurable
  have hpair_meas : @Measurable (Iic u × Ω) (ℝ × H) mU inferInstance
      (fun p : Iic u × Ω ↦ ((p.1 : ℝ), Φ_cut p)) :=
    @Measurable.prodMk (Iic u × Ω) mU ℝ H inferInstance mH _ _
      hcoe_meas hΦ_cut_sm.measurable
  have hcomp_sm : StronglyMeasurable[mU] (fun p : Iic u × Ω ↦ G ((p.1 : ℝ), Φ_cut p)) :=
    (hG_meas.comp hpair_meas).stronglyMeasurable
  have hcond : @MeasurableSet (Iic u × Ω) mU
      {p : Iic u × Ω | 0 < (p.1 : ℝ) ∧ p.1.1 < t ∧ (p.1 : ℝ) ≤ T} := by
    have hval_meas : @Measurable (Iic u × Ω) ℝ≥0 mU inferInstance (fun p : Iic u × Ω ↦ p.1.1) :=
      continuous_subtype_val.measurable.comp
        (@measurable_fst _ _ Subtype.instMeasurableSpace (ℱ u))
    exact (hcoe_meas measurableSet_Ioi).inter
      ((hval_meas measurableSet_Iio).inter (hcoe_meas measurableSet_Iic))
  rw [show (fun p : Iic u × Ω ↦ singularVec b ev hev e₀ α lam T Φ t j p.1.1 p.2) =
      fun p : Iic u × Ω ↦
        if 0 < (p.1 : ℝ) ∧ p.1.1 < t ∧ (p.1 : ℝ) ≤ T then G ((p.1 : ℝ), Φ_cut p) else 0 from
    funext fun p ↦ by
      by_cases hp : 0 < (p.1 : ℝ) ∧ p.1.1 < t ∧ (p.1 : ℝ) ≤ T
      · have hp_le : p.1.1 ≤ T.toNNReal :=
          NNReal.coe_le_coe.mp (by
            rw [Real.coe_toNNReal T (p.1.1.coe_nonneg.trans hp.2.2)]; exact hp.2.2)
        simp only [singularVec, G, Φ_cut, hp, ↓reduceIte, min_eq_left hp_le]
      · simp only [singularVec, hp, ↓reduceIte]]
  exact StronglyMeasurable.ite hcond hcomp_sm stronglyMeasurable_const

/-- Composition of `innerSL ℝ (b k)` with `singularOp` recovers the scalar singular damped
functional along `Φ s ω (e₀ k)`. -/
theorem singularOp_comp_inner_eq {Ω H H₀ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {α lam T : ℝ} (hα : α ∈ Ico (0 : ℝ) (η₀ / 2)) (hlam : 0 ≤ lam)
    {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)}
    (hsymm : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ s ω))
    {t s : ℝ≥0} {ω : Ω} (hs0 : 0 < (s : ℝ)) (hst : s < t) (hsT : (s : ℝ) ≤ T) (k : ℕ) :
    (innerSL ℝ (b k)).comp
        (singularOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ α lam T Φ t s ω) =
      (((t : ℝ) - (s : ℝ)) ^ (-α) * Real.exp (-(ev k + lam) * ((t : ℝ) - (s : ℝ)))) •
        innerSL ℝ (Φ s ω (e₀ k)) := by
  have hev := (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
  have hsumm := singularVec_summable hemb hα hlam hsymm t s ω
  have hs : 0 < (s : ℝ) ∧ s < t ∧ (s : ℝ) ≤ T := ⟨hs0, hst, hsT⟩
  have hts : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
  let L : H →L[ℝ] ℝ := (innerSL ℝ (b k)).comp (singularOp b ev hev e₀ α lam T Φ t s ω)
  let R : H →L[ℝ] ℝ :=
    (((t : ℝ) - (s : ℝ)) ^ (-α) * Real.exp (-(ev k + lam) * ((t : ℝ) - (s : ℝ)))) •
      innerSL ℝ (Φ s ω (e₀ k))
  change L = R
  ext x
  have hL : HasSum (fun j : ℕ ↦ (b.repr x j) • L (b j)) (L x) :=
    (L.hasSum (b.hasSum_repr x)).congr_fun fun j ↦ by simp
  have hR : HasSum (fun j : ℕ ↦ (b.repr x j) • R (b j)) (R x) :=
    (R.hasSum (b.hasSum_repr x)).congr_fun fun j ↦ by simp
  refine hL.unique (hR.congr_fun fun j ↦ ?_)
  simp only [L, R, ContinuousLinearMap.comp_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul]
  rw [singularOp, hsOpOfBasisVecs_apply_basis b hsumm j, singularVec,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hs), real_inner_smul_right]
  have hrepr : ⟪b k, b.spectralSemigroupOp ev hev ((t : ℝ) - (s : ℝ)) (Φ s ω (e₀ j))⟫_ℝ =
      Real.exp (-ev k * ((t : ℝ) - (s : ℝ))) * ⟪Φ s ω (e₀ k), b j⟫_ℝ := by
    have h1 : ⟪b k, b.spectralSemigroupOp ev hev ((t : ℝ) - (s : ℝ)) (Φ s ω (e₀ j))⟫_ℝ =
        b.repr (b.spectralSemigroupOp ev hev ((t : ℝ) - (s : ℝ)) (Φ s ω (e₀ j))) k :=
      (b.repr_apply_apply _ _).symm
    rw [h1, b.repr_spectralSemigroupOp, max_eq_left hts.le, b.repr_apply_apply,
      real_inner_comm ((Φ s ω) (e₀ j)) (b k),
      isSymmetricOnBasis_iff.mp (hsymm s ω hs0 hsT) j k,
      real_inner_comm ((Φ s ω) (e₀ k)) (b j)]
  rw [hrepr]
  have hexp : Real.exp (-lam * ((t : ℝ) - (s : ℝ))) * Real.exp (-ev k * ((t : ℝ) - (s : ℝ))) =
      Real.exp (-(ev k + lam) * ((t : ℝ) - (s : ℝ))) := by
    rw [← Real.exp_add]; congr 1; ring
  calc b.repr x j * (((t : ℝ) - (s : ℝ)) ^ (-α) * Real.exp (-lam * ((t : ℝ) - (s : ℝ))) *
        (Real.exp (-ev k * ((t : ℝ) - (s : ℝ))) * ⟪Φ s ω (e₀ k), b j⟫_ℝ))
      = b.repr x j * (((t : ℝ) - (s : ℝ)) ^ (-α) *
          (Real.exp (-lam * ((t : ℝ) - (s : ℝ))) * Real.exp (-ev k * ((t : ℝ) - (s : ℝ)))) *
          ⟪Φ s ω (e₀ k), b j⟫_ℝ) := by ring
    _ = b.repr x j * (((t : ℝ) - (s : ℝ)) ^ (-α) *
          Real.exp (-(ev k + lam) * ((t : ℝ) - (s : ℝ))) * ⟪Φ s ω (e₀ k), b j⟫_ℝ) := by
          rw [hexp]

/-- Exact formula for `(singularOp ... t s ω).hilbertSchmidtNorm ^ 2`. -/
theorem singularOp_hsNorm_sq_eq {Ω H H₀ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {α lam T : ℝ} (hα : α ∈ Ico (0 : ℝ) (η₀ / 2)) (hlam : 0 ≤ lam)
    {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)}
    (hsymm : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ s ω))
    (t s : ℝ≥0) (ω : Ω) :
    (singularOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
        e₀ α lam T Φ t s ω).hilbertSchmidtNorm ^ 2 =
      if 0 < (s : ℝ) ∧ s < t ∧ (s : ℝ) ≤ T then
        ((t : ℝ) - (s : ℝ)) ^ (-2 * α) * ∑' j : ℕ,
          ‖Real.exp (-lam * ((t : ℝ) - (s : ℝ))) •
            b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at ((t : ℝ) -
              (s : ℝ))
              (Φ s ω (e₀ j))‖ ^ 2
      else 0 := by
  have hev := (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
  have hsumm := singularVec_summable hemb hα hlam hsymm t s ω
  rw [singularOp, hilbertSchmidtNorm_sq_hsOpOfBasisVecs b hsumm]
  by_cases hs : 0 < (s : ℝ) ∧ s < t ∧ (s : ℝ) ≤ T
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hs), ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hts : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hs.2.1)
    rw [singularVec, ite_eq_left_iff.mpr fun h ↦ False.elim (h hs), mul_smul, norm_smul,
      mul_pow, Real.norm_of_nonneg (Real.rpow_nonneg hts.le _), ← Real.rpow_natCast,
      ← Real.rpow_mul hts.le]
    ring_nf
  · have h0 : ∀ j : ℕ, singularVec b ev hev e₀ α lam T Φ t j s ω = 0 :=
      fun j ↦ by rw [singularVec]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hs h)
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hs h)]
    simp [h0]

/-- Strong progressive measurability, Hilbert–Schmidt property, pathwise `L^2([0, M])`
integrability, and uniform damped singular trace dominance for `singularOp`. -/
theorem singularOp_hsNorm_sq_integrable {Ω H H₀ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {ℱ : Filtration ℝ≥0 mΩ}
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {α lam T : ℝ} (hα : α ∈ Ico (0 : ℝ) (η₀ / 2)) (hlam : 0 ≤ lam)
    {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {M_Φ : Ω → ℝ}
    (hprog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ s ω (e₀ j)))
    (hsymm : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ s ω))
    (hΦ_bd : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → ‖Φ s ω‖ ≤ M_Φ ω)
    (t M : ℝ≥0) :
    let K := singularOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ α lam T Φ t
    IsStronglyProgressiveOn ℱ M K ∧
      (∀ s ≤ M, ∀ ω, (K s ω).IsHilbertSchmidt) ∧
      (∀ ω, IntegrableOn (fun s : ℝ ↦ (K s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 M)) ∧
      (∃ r ∈ Ioo (0 : ℝ) 1, ∃ C > 0, 2 * α + r < 1 ∧
        ∀ ω (s : ℝ), s ∈ Icc (0 : ℝ) (M : ℝ) →
          (K s.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
            if s < (t : ℝ) then C * M_Φ ω ^ 2 * ((t : ℝ) - s) ^ (-(2 * α + r)) else 0) := by
  classical
  have _ : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have hgap := (isSpectralEmbedding_iff.mp hemb).1
  have hev := hgap.nonneg_at
  have hK_prog : IsStronglyProgressiveOn ℱ M (singularOp b ev hev e₀ α lam T Φ t) :=
    isStronglyProgressiveOn_hsOpOfBasisVecs b _
      (fun j ↦ singularVec_isStronglyProgressiveOn b ev hev e₀ α lam T hprog t M j)
      (fun s _ ω ↦ singularVec_summable hemb hα hlam hsymm t s ω)
  have hK_hs : ∀ s ≤ M, ∀ ω, (singularOp b ev hev e₀ α lam T Φ t s ω).IsHilbertSchmidt :=
    fun _ _ _ ↦ isHilbertSchmidt_hsOpOfBasisVecs b _
  obtain ⟨r, ⟨hr0, hr1⟩, C₀, hC₀, h2αr, htr⟩ := exists_uniform_damped_trace_bound hgap hα
  let C : ℝ := M₀ ^ 2 * C₀
  have hC_pos : 0 < C := mul_pos (sq_pos_of_pos (isSpectralEmbedding_iff.mp hemb).2.2.1) hC₀
  have hbound : ∀ ω (s : ℝ), s ∈ Icc (0 : ℝ) (M : ℝ) →
      (singularOp b ev hev e₀ α lam T Φ t s.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
        if s < (t : ℝ) then C * M_Φ ω ^ 2 * ((t : ℝ) - s) ^ (-(2 * α + r)) else 0 := by
    intro ω s hs_mem
    rw [singularOp_hsNorm_sq_eq b hemb hα hlam hsymm t s.toNNReal ω]
    by_cases hs : 0 < (s.toNNReal : ℝ) ∧ s.toNNReal < t ∧ (s.toNNReal : ℝ) ≤ T
    · have hscoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs_mem.1
      have hst : s < (t : ℝ) := hscoe ▸ NNReal.coe_lt_coe.mpr hs.2.1
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hs),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hst), hscoe]
      have hts : 0 < (t : ℝ) - s := sub_pos.mpr hst
      have htrace := tsum_norm_sq_damped_spectralSemigroupOp_le b hev
        (isSpectralEmbedding_iff.mp hemb).2.2.2.2
        (isSymmetricOnBasis_iff.mp (hsymm s.toNNReal ω hs.1 hs.2.2)) hts.le (htr hlam hts).1
      have hnorm : ‖Φ s.toNNReal ω‖ ^ 2 ≤ M_Φ ω ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hΦ_bd s.toNNReal ω hs.1 hs.2.2) 2
      have h1 : (t - s) ^ (-2 * α) * ∑' j : ℕ,
            ‖Real.exp (-lam * (t - s)) •
              b.spectralSemigroupOp ev hev (t - s) (Φ s.toNNReal ω (e₀ j))‖ ^ 2 ≤
          (t - s) ^ (-2 * α) *
            (M₀ ^ 2 * M_Φ ω ^ 2 * ∑' k : ℕ, Real.exp (-2 * (ev k + lam) * (t - s))) := by
        refine mul_le_mul_of_nonneg_left (htrace.2.trans ?_) (Real.rpow_nonneg hts.le _)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnorm (sq_nonneg M₀))
          (tsum_nonneg fun _ ↦ Real.exp_nonneg _)
      have h2 := (htr hlam hts).2
      calc (t - s) ^ (-2 * α) * ∑' j : ℕ,
            ‖Real.exp (-lam * (t - s)) •
              b.spectralSemigroupOp ev hev (t - s) (Φ s.toNNReal ω (e₀ j))‖ ^ 2
          ≤ (t - s) ^ (-2 * α) *
              (M₀ ^ 2 * M_Φ ω ^ 2 * ∑' k : ℕ, Real.exp (-2 * (ev k + lam) * (t - s))) := h1
        _ = (M₀ ^ 2 * M_Φ ω ^ 2) *
              ((t - s) ^ (-2 * α) * ∑' k : ℕ, Real.exp (-2 * (ev k + lam) * (t - s))) := by ring
        _ ≤ (M₀ ^ 2 * M_Φ ω ^ 2) * (C₀ * (t - s) ^ (-(2 * α + r))) :=
              mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = C * M_Φ ω ^ 2 * (t - s) ^ (-(2 * α + r)) := by dsimp [C]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hs h)]
      split_ifs with hst
      · exact mul_nonneg (mul_nonneg hC_pos.le (sq_nonneg _))
          (Real.rpow_nonneg (sub_nonneg.mpr hst.le) _)
      · exact le_rfl
  have hsq_prog := isStronglyProgressiveOn_hilbertSchmidtNorm_sq b hK_prog hK_hs
  have hae_int : ∀ ω, IntegrableOn
      (fun s : ℝ ↦ (singularOp b ev hev e₀ α lam T Φ t s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Icc 0 M) := fun ω ↦ by
    have hsm : AEStronglyMeasurable (fun s : ℝ ↦
        (singularOp b ev hev e₀ α lam T Φ t s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (volume.restrict (Icc 0 (M : ℝ))) :=
      AEStronglyMeasurable.congr
        (StronglyMeasurable.aestronglyMeasurable
          (hsq_prog.stronglyMeasurable_indicator_Icc.comp_measurable
            (measurable_id.prodMk (measurable_const (a := ω))))).restrict
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
          dsimp only [Function.comp_apply, id_eq]; rw [Set.indicator_of_mem hs])
    have hrpow_dom : IntegrableOn
        (fun s : ℝ ↦ if s < (t : ℝ) then C * M_Φ ω ^ 2 * ((t : ℝ) - s) ^ (-(2 * α + r)) else 0)
        (Icc 0 (M : ℝ)) := by
      let bnd : ℝ := min (t : ℝ) (M : ℝ)
      have hrpow : IntegrableOn (fun s : ℝ ↦ ((t : ℝ) - s) ^ (-(2 * α + r)))
          (Icc (0 : ℝ) (t : ℝ)) := by
        have h1 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := (t : ℝ))
          (by linarith : -1 < -(2 * α + r))).comp_sub_left (t : ℝ)).symm
        rw [sub_self, sub_zero] at h1
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le t.coe_nonneg).mp h1
      have hdom : IntegrableOn (fun s : ℝ ↦ C * M_Φ ω ^ 2 * ((t : ℝ) - s) ^ (-(2 * α + r)))
          (Icc (0 : ℝ) bnd) :=
        (hrpow.mono_set (Icc_subset_Icc_right (min_le_left _ _))).const_mul _
      rw [← integrable_indicator_iff measurableSet_Icc]
      refine (hdom.integrable_indicator measurableSet_Icc).congr ?_
      have hne_t : ∀ᵐ s : ℝ ∂volume, s ≠ (t : ℝ) :=
        ae_iff.mpr (by simp)
      filter_upwards [hne_t] with s hs_ne
      by_cases hsm : s ∈ Icc (0 : ℝ) (M : ℝ)
      · rw [Set.indicator_of_mem hsm]
        by_cases hst : s < (t : ℝ)
        · have hs_bnd : s ∈ Icc (0 : ℝ) bnd := ⟨hsm.1, le_min hst.le hsm.2⟩
          rw [Set.indicator_of_mem hs_bnd, ite_eq_left_iff.mpr fun h ↦ False.elim (h hst)]
        · have hs_not : s ∉ Icc (0 : ℝ) bnd :=
            fun h ↦ hst (lt_of_le_of_ne (h.2.trans (min_le_left _ _)) hs_ne)
          rw [Set.indicator_of_notMem hs_not, ite_eq_right_iff.mpr fun h ↦ False.elim (hst h)]
      · have hs_not : s ∉ Icc (0 : ℝ) bnd := fun h ↦ hsm ⟨h.1, h.2.trans (min_le_right _ _)⟩
        rw [Set.indicator_of_notMem hsm, Set.indicator_of_notMem hs_not]
    refine hrpow_dom.mono' hsm (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbound ω s hs
  exact ⟨hK_prog, hK_hs, hae_int, r, ⟨hr0, hr1⟩, C, hC_pos, h2αr, hbound⟩

end SingularOpAPI

/-! ### 3. $L^p$ Temporal Continuity of the Singular Diagonal Integral -/

section LpContinuity

private lemma sq_add_le_two_mul_sq_add (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- **Temporal $L^p(P)$ continuity on `[0, T]`** of the diagonal singular Wiener integral
`t ↦ Y t t` via Burkholder–Davis–Gundy difference bounds and dominated convergence. -/
theorem singularOp_diff_Lp_tendsto {Ω H H₀ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {α lam T p : ℝ} (hα : α ∈ Ico (0 : ℝ) (η₀ / 2)) (hlam : 0 ≤ lam) (hT : 0 < T) (hp : 2 ≤ p)
    {Φ_mask : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {M_Φ : Ω → ℝ}
    (hΦm_prog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ_mask s ω (e₀ j)))
    (hΦm_symm : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ_mask s ω))
    (hM_nn : ∀ ω, 0 ≤ M_Φ ω) (hM_int : Integrable (fun ω ↦ M_Φ ω ^ p) P)
    (hΦm_bd : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → ‖Φ_mask s ω‖ ≤ M_Φ ω)
    {Y : ℝ≥0 → ℝ≥0 → Ω → H}
    (hY_int : ∀ t : ℝ≥0, IsCylindricalHSWienerIntegral ℱ P β b (max T.toNNReal t)
      (singularOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ α lam T Φ_mask t) (Y t)) :
    ∀ t ∈ Icc (0 : ℝ) T,
      Tendsto (fun u ↦ ∫ ω, ‖Y u.toNNReal u.toNNReal ω - Y t.toNNReal t.toNNReal ω‖ ^ p ∂P)
        (𝓝[Icc (0 : ℝ) T] t) (𝓝 0) := by
  classical
  have _ : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have hev := (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
  have hT_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  intro t ht
  obtain ⟨r, ⟨_, _⟩, C_tr, hC_tr, h2αr, htr⟩ :=
    exists_uniform_damped_trace_bound (isSpectralEmbedding_iff.mp hemb).1 hα
  let C : ℝ := M₀ ^ 2 * C_tr
  have hC_pos : 0 < C := mul_pos (sq_pos_of_pos (isSpectralEmbedding_iff.mp hemb).2.2.1) hC_tr
  let exp1 : ℝ := 1 - 2 * α - r
  have hexp1 : 0 < exp1 := by dsimp [exp1]; linarith
  let K (v : ℝ) (s : ℝ≥0) (ω : Ω) : H →L[ℝ] H :=
    singularOp b ev hev e₀ α lam T Φ_mask v.toNNReal s ω
  let D_op (u : ℝ) (s : ℝ≥0) (ω : Ω) : H →L[ℝ] H := K u s ω - K t s ω
  have hD_norm_sq : ∀ (u : ℝ) (s : ℝ≥0) (ω : Ω),
      (D_op u s ω).hilbertSchmidtNorm ^ 2 =
        ∑' j : ℕ, ‖singularVec b ev hev e₀ α lam T Φ_mask u.toNNReal j s ω -
          singularVec b ev hev e₀ α lam T Φ_mask t.toNNReal j s ω‖ ^ 2 := fun u s ω ↦ by
    have hhs : (D_op u s ω).IsHilbertSchmidt :=
      (isHilbertSchmidt_hsOpOfBasisVecs b _).sub (isHilbertSchmidt_hsOpOfBasisVecs b _)
    rw [← hhs.tsum_norm_sq_apply b]
    refine tsum_congr fun j ↦ ?_
    dsimp only [D_op, K, singularOp]
    rw [sub_apply,
      hsOpOfBasisVecs_apply_basis b (singularVec_summable hemb hα hlam hΦm_symm _ s ω) j,
      hsOpOfBasisVecs_apply_basis b (singularVec_summable hemb hα hlam hΦm_symm _ s ω) j]
  have hK_Ioo_bound : ∀ (v : ℝ) (ω : Ω) (a : ℝ), v ∈ Icc (0 : ℝ) T → a ∈ Icc (0 : ℝ) T →
      IntegrableOn (fun s : ℝ ↦ (K v s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T) ∧
      (∫ s in Ioc a T, (K v s.toNNReal ω).hilbertSchmidtNorm ^ 2) ≤
        (C / exp1 * (max (v - a) 0) ^ exp1) * M_Φ ω ^ 2 := by
    intro v ω a hv ha
    obtain ⟨_, _, hK_ae, _, _, _, _, _, _⟩ :=
      singularOp_hsNorm_sq_integrable hemb hα hlam hΦm_prog hΦm_symm hΦm_bd v.toNNReal T.toNNReal
    have hint_v : IntegrableOn (fun s : ℝ ↦ (K v s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Icc 0 T) := by simpa only [hT_coe, K] using hK_ae ω
    refine ⟨hint_v, ?_⟩
    rcases le_or_gt v a with hva | hav
    · have hzero : ∫ s in Ioc a T, (K v s.toNNReal ω).hilbertSchmidtNorm ^ 2 = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
          dsimp only [K]
          rw [singularOp_hsNorm_sq_eq b hemb hα hlam hΦm_symm v.toNNReal s.toNNReal ω]
          have hnot : ¬ s.toNNReal < v.toNNReal := by
            rw [not_lt]; exact Real.toNNReal_le_toNNReal (hva.trans hs.1.le)
          simp [hnot]
      rw [hzero]
      exact mul_nonneg (mul_nonneg (div_pos hC_pos hexp1).le
        (Real.rpow_nonneg (le_max_right _ _) _)) (sq_nonneg _)
    · have hva_pos : 0 < v - a := sub_pos.mpr hav
      rw [max_eq_left hva_pos.le]
      have hvc : (v.toNNReal : ℝ) = v := Real.coe_toNNReal v hv.1
      have hrpow_dom : IntegrableOn (fun s : ℝ ↦ (C * M_Φ ω ^ 2) * (v - s) ^ (-(2 * α + r)))
          (Ioo a v) := by
        have h1 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := v - a)
          (by linarith [hexp1] : -1 < -(2 * α + r))).comp_sub_left v).symm
        rw [sub_sub_cancel, sub_zero] at h1
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hav.le).mp h1 |>.mono_set
          Ioo_subset_Ioc_self).const_mul _
      have heq_Ioo : ∫ s in Ioc a T, (K v s.toNNReal ω).hilbertSchmidtNorm ^ 2 =
          ∫ s in Ioo a v, (K v s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
        rw [integral_Ioc_eq_integral_Ioo]
        conv_lhs => rw [← integral_indicator measurableSet_Ioo]
        conv_rhs => rw [← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        by_cases hs : s ∈ Ioo a T
        · rw [Set.indicator_of_mem hs]
          by_cases hsv : s < v
          · rw [Set.indicator_of_mem (show s ∈ Ioo a v from ⟨hs.1, hsv⟩)]
          · have hnot : ¬ s.toNNReal < v.toNNReal := by
              rw [not_lt, ← NNReal.coe_le_coe, Real.coe_toNNReal s (ha.1.trans hs.1.le), hvc]
              exact not_lt.mp hsv
            dsimp only [K]
            rw [Set.indicator_of_notMem (show s ∉ Ioo a v from fun h ↦ hsv h.2),
              singularOp_hsNorm_sq_eq b hemb hα hlam hΦm_symm v.toNNReal s.toNNReal ω,
              ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h.2.1)]
        · have hs_not : s ∉ Ioo a v := fun h ↦ hs ⟨h.1, h.2.trans_le hv.2⟩
          rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs_not]
      rw [heq_Ioo]
      have hdom_on : ∀ s ∈ Ioo a v,
          (K v s.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
            (C * M_Φ ω ^ 2) * (v - s) ^ (-(2 * α + r)) := fun s hs ↦ by
        have hs0 : 0 < s := ha.1.trans_lt hs.1
        have hsc : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs0.le
        have hs_pos : 0 < (s.toNNReal : ℝ) := by rw [hsc]; exact hs0
        have hs_lt : s.toNNReal < v.toNNReal := by
          rw [← NNReal.coe_lt_coe, hsc, hvc]; exact hs.2
        have hsT : (s.toNNReal : ℝ) ≤ T := by rw [hsc]; exact hs.2.le.trans hv.2
        dsimp only [K]
        rw [singularOp_hsNorm_sq_eq b hemb hα hlam hΦm_symm v.toNNReal s.toNNReal ω,
          ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hs_pos, hs_lt, hsT⟩), hvc, hsc]
        have hvs : 0 < v - s := sub_pos.mpr hs.2
        have htrace := tsum_norm_sq_damped_spectralSemigroupOp_le b hev
          (isSpectralEmbedding_iff.mp hemb).2.2.2.2
          (isSymmetricOnBasis_iff.mp (hΦm_symm s.toNNReal ω hs_pos hsT)) hvs.le (htr hlam hvs).1
        have hnorm : ‖Φ_mask s.toNNReal ω‖ ^ 2 ≤ M_Φ ω ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hsc ▸ hΦm_bd s.toNNReal ω hs_pos hsT) 2
        calc (v - s) ^ (-2 * α) * ∑' j : ℕ,
              ‖Real.exp (-lam * (v - s)) •
                b.spectralSemigroupOp ev hev (v - s) (Φ_mask s.toNNReal ω (e₀ j))‖ ^ 2
            ≤ (v - s) ^ (-2 * α) *
                (M₀ ^ 2 * M_Φ ω ^ 2 * ∑' k : ℕ, Real.exp (-2 * (ev k + lam) * (v - s))) :=
              mul_le_mul_of_nonneg_left (htrace.2.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hnorm (sq_nonneg M₀))
                (tsum_nonneg fun _ ↦ Real.exp_nonneg _))) (Real.rpow_nonneg hvs.le _)
          _ ≤ (M₀ ^ 2 * M_Φ ω ^ 2) * (C_tr * (v - s) ^ (-(2 * α + r))) := by
              have := (htr hlam hvs).2
              nlinarith [mul_nonneg (sq_nonneg M₀) (sq_nonneg (M_Φ ω))]
          _ = (C * M_Φ ω ^ 2) * (v - s) ^ (-(2 * α + r)) := by dsimp [C]; ring
      have hint_Ioo : IntegrableOn (fun s : ℝ ↦ (K v s.toNNReal ω).hilbertSchmidtNorm ^ 2)
          (Ioo a v) := hint_v.mono_set fun s hs ↦ ⟨ha.1.trans hs.1.le, hs.2.le.trans hv.2⟩
      have hmono := setIntegral_mono_on hint_Ioo hrpow_dom measurableSet_Ioo hdom_on
      have heval : ∫ s in Ioo a v, (v - s) ^ (-(2 * α + r)) = (v - a) ^ exp1 / exp1 := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hav.le,
          intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-(2 * α + r))) v,
          sub_self, integral_rpow (Or.inl (by linarith [hexp1] : (-1 : ℝ) < -(2 * α + r))),
          Real.zero_rpow (by linarith), sub_zero,
          show -(2 * α + r) + 1 = exp1 by dsimp [exp1]; ring]
      calc ∫ s in Ioo a v, (K v s.toNNReal ω).hilbertSchmidtNorm ^ 2
          ≤ (C * M_Φ ω ^ 2) * ∫ s in Ioo a v, (v - s) ^ (-(2 * α + r)) := by
            simpa [integral_const_mul] using hmono
        _ = (C / exp1 * (v - a) ^ exp1) * M_Φ ω ^ 2 := by rw [heval]; ring
  have hK_D_prog : ∀ u : ℝ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ D_op u s ω) :=
    fun u w hw ↦ by
      obtain ⟨hpu, _⟩ :=
        singularOp_hsNorm_sq_integrable hemb hα hlam hΦm_prog hΦm_symm hΦm_bd u.toNNReal T.toNNReal
      obtain ⟨hpt, _⟩ :=
        singularOp_hsNorm_sq_integrable hemb hα hlam hΦm_prog hΦm_symm hΦm_bd t.toNNReal T.toNNReal
      exact (hpu w hw).sub (hpt w hw)
  have hD_pt_le : ∀ (u s : ℝ) (ω : Ω),
      (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
        2 * (K u s.toNNReal ω).hilbertSchmidtNorm ^ 2 +
          2 * (K t s.toNNReal ω).hilbertSchmidtNorm ^ 2 := fun u s ω ↦ by
    have hsum_u := singularVec_summable hemb hα hlam hΦm_symm u.toNNReal s.toNNReal ω
    have hsum_t := singularVec_summable hemb hα hlam hΦm_symm t.toNNReal s.toNNReal ω
    have hsq_u : (K u s.toNNReal ω).hilbertSchmidtNorm ^ 2 =
        ∑' j : ℕ, ‖singularVec b ev hev e₀ α lam T Φ_mask u.toNNReal j s.toNNReal ω‖ ^ 2 := by
      dsimp only [K]; rw [singularOp, hilbertSchmidtNorm_sq_hsOpOfBasisVecs b hsum_u]
    have hsq_t : (K t s.toNNReal ω).hilbertSchmidtNorm ^ 2 =
        ∑' j : ℕ, ‖singularVec b ev hev e₀ α lam T Φ_mask t.toNNReal j s.toNNReal ω‖ ^ 2 := by
      dsimp only [K]; rw [singularOp, hilbertSchmidtNorm_sq_hsOpOfBasisVecs b hsum_t]
    have hpt_j : ∀ j : ℕ,
        ‖singularVec b ev hev e₀ α lam T Φ_mask u.toNNReal j s.toNNReal ω -
          singularVec b ev hev e₀ α lam T Φ_mask t.toNNReal j s.toNNReal ω‖ ^ 2 ≤
        2 * ‖singularVec b ev hev e₀ α lam T Φ_mask u.toNNReal j s.toNNReal ω‖ ^ 2 +
          2 * ‖singularVec b ev hev e₀ α lam T Φ_mask t.toNNReal j s.toNNReal ω‖ ^ 2 :=
      fun j ↦ by
        have htri := pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_le (singularVec b ev hev e₀ α lam T Φ_mask u.toNNReal j s.toNNReal ω)
            (singularVec b ev hev e₀ α lam T Φ_mask t.toNNReal j s.toNNReal ω)) 2
        nlinarith [sq_nonneg
          (‖singularVec b ev hev e₀ α lam T Φ_mask u.toNNReal j s.toNNReal ω‖ -
            ‖singularVec b ev hev e₀ α lam T Φ_mask t.toNNReal j s.toNNReal ω‖)]
    rw [hD_norm_sq, hsq_u, hsq_t, ← tsum_mul_left, ← tsum_mul_left,
      ← (hsum_u.mul_left 2).tsum_add (hsum_t.mul_left 2)]
    exact (((hsum_u.mul_left 2).add (hsum_t.mul_left 2)).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) hpt_j).tsum_le_tsum hpt_j
      ((hsum_u.mul_left 2).add (hsum_t.mul_left 2))
  have hD_intOn : ∀ (u : ℝ) (ω : Ω), u ∈ Icc (0 : ℝ) T →
      IntegrableOn (fun s : ℝ ↦ (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T) ∧
      (∫ s in Icc (0 : ℝ) T, (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2) ≤
        (4 * (C / exp1 * T ^ exp1)) * M_Φ ω ^ 2 := fun u ω hu ↦ by
    have h1 := hK_Ioo_bound u ω 0 hu ⟨le_rfl, hT.le⟩
    have h2 := hK_Ioo_bound t ω 0 ht ⟨le_rfl, hT.le⟩
    have hdom_sq : IntegrableOn (fun s : ℝ ↦
        2 * (K u s.toNNReal ω).hilbertSchmidtNorm ^ 2 +
          2 * (K t s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T) :=
      (h1.1.const_mul 2).add (h2.1.const_mul 2)
    have hD_sm : AEStronglyMeasurable
        (fun s : ℝ ↦ (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2) (volume.restrict (Icc 0 T)) := by
      have hsq := (isStronglyProgressiveOn_hilbertSchmidtNorm_sq b (hK_D_prog u)
        (fun _ _ _ ↦ (isHilbertSchmidt_hsOpOfBasisVecs b _).sub
          (isHilbertSchmidt_hsOpOfBasisVecs b _))).stronglyMeasurable_indicator_Icc
      refine AEStronglyMeasurable.congr
        (StronglyMeasurable.aestronglyMeasurable
          (hsq.comp_measurable (measurable_id.prodMk (measurable_const (a := ω))))).restrict
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)
      dsimp only [Function.comp_apply, id_eq]; rw [hT_coe, Set.indicator_of_mem hs]
    have hD_int : IntegrableOn
        (fun s : ℝ ↦ (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T) :=
      hdom_sq.mono' hD_sm (ae_restrict_of_forall_mem measurableSet_Icc fun s _ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hD_pt_le u s ω)
    refine ⟨hD_int, ?_⟩
    have hmono := setIntegral_mono_on hD_int hdom_sq measurableSet_Icc fun s _ ↦ hD_pt_le u s ω
    have hadd_eq : ∫ s in Icc (0 : ℝ) T,
          (2 * (K u s.toNNReal ω).hilbertSchmidtNorm ^ 2 +
            2 * (K t s.toNNReal ω).hilbertSchmidtNorm ^ 2) =
        (2 * ∫ s in Icc (0 : ℝ) T, (K u s.toNNReal ω).hilbertSchmidtNorm ^ 2) +
          (2 * ∫ s in Icc (0 : ℝ) T, (K t s.toNNReal ω).hilbertSchmidtNorm ^ 2) := by
      rw [integral_add (h1.1.const_mul 2) (h2.1.const_mul 2), integral_const_mul,
        integral_const_mul]
    have hbound_Icc : ∀ w ∈ Icc (0 : ℝ) T,
        (IntegrableOn (fun s : ℝ ↦ (K w s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T) ∧
         (∫ s in Ioc 0 T, (K w s.toNNReal ω).hilbertSchmidtNorm ^ 2) ≤
          (C / exp1 * (max (w - 0) 0) ^ exp1) * M_Φ ω ^ 2) →
        ∫ s in Icc (0 : ℝ) T, (K w s.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
        (C / exp1 * T ^ exp1) * M_Φ ω ^ 2 := fun w hw hbw ↦ by
      rw [integral_Icc_eq_integral_Ioc]
      refine hbw.2.trans ?_
      rw [sub_zero, max_eq_left hw.1]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hw.1 hw.2 hexp1.le)
          (div_pos hC_pos hexp1).le) (sq_nonneg _)
    linarith [hbound_Icc u hu h1, hbound_Icc t ht h2]
  have hY_diag_ae : ∀ v ∈ Icc (0 : ℝ) T,
      Y v.toNNReal T.toNNReal =ᵐ[P] fun ω ↦ Y v.toNNReal v.toNNReal ω := fun v hv ↦ by
    have hvT : v.toNNReal ≤ T.toNNReal := Real.toNNReal_le_toNNReal hv.2
    have hY_v : IsCylindricalHSWienerIntegral ℱ P β b T.toNNReal (K v) (Y v.toNNReal) :=
      isCylindricalHSWienerIntegral_mono_horizon (le_max_left _ _) (hY_int v.toNNReal)
    have hY_v_stop := hY_v.stopped hβ (τ := fun _ ↦ v.toNNReal) (fun _ ↦ hvT)
      (fun s _ ↦ by by_cases hvs : v.toNNReal ≤ s <;> simp [hvs, MeasurableSet.univ])
    have hcongr_k : ∀ s ≤ T.toNNReal, ∀ ω,
        (if s ≤ v.toNNReal then K v s ω else 0) = K v s ω := fun s _ ω ↦ by
      by_cases hvs : s ≤ v.toNNReal
      · simp [hvs]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvs]
        ext x
        have hvec0 : ∀ j, singularVec b ev hev e₀ α lam T Φ_mask v.toNNReal j s ω = 0 :=
          fun j ↦ by simp [singularVec, show ¬ s < v.toNNReal from fun h ↦ hvs h.le]
        simp [K, singularOp, hvec0]
    have hae_eq := hY_v.ae_forall_eq_of_ae_eq hβ (hY_v_stop.congr_integrand hcongr_k)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hae_eq] with ω hω
    simpa [min_eq_right hvT] using hω T.toNNReal le_rfl
  have hD_pow_le : ∀ {u : ℝ} {ω : Ω}, u ∈ Icc (0 : ℝ) T →
      (∫ s in Icc (0 : ℝ) T, (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2) ^ (p / 2) ≤
        (4 * (C / exp1 * T ^ exp1)) ^ (p / 2) * M_Φ ω ^ p := fun {u ω} hu ↦ by
    let K_u := 4 * (C / exp1 * T ^ exp1)
    have hnn : 0 ≤ ∫ s in Icc (0 : ℝ) T, (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    calc (∫ s in Icc (0 : ℝ) T, (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2) ^ (p / 2)
        ≤ (K_u * M_Φ ω ^ 2) ^ (p / 2) :=
          Real.rpow_le_rpow hnn (hD_intOn u ω hu).2 (by linarith)
      _ = K_u ^ (p / 2) * (M_Φ ω ^ 2) ^ (p / 2) := Real.mul_rpow (by positivity) (sq_nonneg _)
      _ = K_u ^ (p / 2) * M_Φ ω ^ p := by
          rw [← Real.rpow_natCast (M_Φ ω) 2, ← Real.rpow_mul (hM_nn ω),
            show ((2 : ℕ) : ℝ) * (p / 2) = p by norm_num; ring]
  have hbdg_diff : ∀ u ∈ Icc (0 : ℝ) T,
      ∫ ω, ‖Y u.toNNReal u.toNNReal ω - Y t.toNNReal t.toNNReal ω‖ ^ p ∂P ≤ hilbertBdgConst p *
        ∫ ω, (∫ s in Icc (0 : ℝ) T, (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2) ^ (p / 2) ∂P := by
    intro u hu
    have hW_int : IsCylindricalHSWienerIntegral ℱ P β b T.toNNReal (D_op u)
        (fun s ω ↦ Y u.toNNReal s ω - Y t.toNNReal s ω) :=
      (isCylindricalHSWienerIntegral_mono_horizon (le_max_left _ _) (hY_int u.toNNReal)).wSub hβ
        (isCylindricalHSWienerIntegral_mono_horizon (le_max_left _ _) (hY_int t.toNNReal))
    have hD_sm_ω : StronglyMeasurable[ℱ T.toNNReal] (fun ω ↦
        ∫ s in Icc (0 : ℝ) (T.toNNReal : ℝ), (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2) :=
      (isStronglyProgressiveOn_hilbertSchmidtNorm_sq b (hK_D_prog u)
        (fun _ _ _ ↦ (isHilbertSchmidt_hsOpOfBasisVecs b _).sub
          (isHilbertSchmidt_hsOpOfBasisVecs b _))).stronglyMeasurable_setIntegral_Icc le_rfl
    have hD_p_int : Integrable (fun ω ↦
        (∫ s in Icc (0 : ℝ) (T.toNNReal : ℝ),
          (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2) ^ (p / 2)) P := by
      refine (hM_int.const_mul ((4 * (C / exp1 * T ^ exp1)) ^ (p / 2))).mono'
        (StronglyMeasurable.aestronglyMeasurable
          ((Real.continuous_rpow_const (by linarith : 0 ≤ p / 2)).comp_stronglyMeasurable
            (StronglyMeasurable.mono hD_sm_ω (ℱ.le _))))
        (Eventually.of_forall fun ω ↦ ?_)
      have hnn : 0 ≤ ∫ s in Icc (0 : ℝ) (T.toNNReal : ℝ),
          (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2 :=
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _)]
      simpa only [hT_coe] using hD_pow_le hu
    have hbd := IsCylindricalHSWienerIntegral.memLp_and_integral_norm_rpow_le_bdg
      hβ le_rfl hW_int (by linarith : 0 < p) hD_p_int
    have hae_norm : (fun ω ↦ ‖Y u.toNNReal u.toNNReal ω - Y t.toNNReal t.toNNReal ω‖ ^ p) =ᵐ[P]
        fun ω ↦ ‖Y u.toNNReal T.toNNReal ω - Y t.toNNReal T.toNNReal ω‖ ^ p := by
      filter_upwards [hY_diag_ae u hu, hY_diag_ae t ht] with ω hwu hwt
      rw [hwu, hwt]
    rw [integral_congr_ae hae_norm]
    refine hbd.2.2.2.trans_eq ?_
    simp_rw [hT_coe]
  have hpt_ω : ∀ ω : Ω, Tendsto
      (fun u ↦ (∫ s in Icc (0 : ℝ) T, (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2) ^ (p / 2))
      (𝓝[Icc (0 : ℝ) T] t) (𝓝 0) := fun ω ↦ by
    have hp2_pos : 0 < p / 2 := by linarith
    suffices hinner : Tendsto
        (fun u ↦ ∫ s in Icc (0 : ℝ) T, (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (𝓝[Icc (0 : ℝ) T] t) (𝓝 0) by
      have hcomp :=
        ((Real.continuousAt_rpow_const 0 (p / 2) (Or.inr hp2_pos.le)).tendsto).comp hinner
      rw [Real.zero_rpow hp2_pos.ne'] at hcomp
      exact hcomp
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let M_sc : ℝ := 4 * (C / exp1) * (M_Φ ω ^ 2 + 1)
    have hM_sc : 0 < M_sc := by positivity
    obtain ⟨η0, hη0_pos, hη0_lt⟩ : ∃ η > 0, (2 * η) ^ exp1 < (ε / 2) / M_sc := by
      let q0 : ℝ := ((ε / 2) / M_sc) ^ (1 / exp1)
      have hq0_pos : 0 < q0 := Real.rpow_pos_of_pos (div_pos (half_pos hε) hM_sc) _
      refine ⟨q0 / 4, by positivity, ?_⟩
      calc (2 * (q0 / 4)) ^ exp1
          = (q0 / 2) ^ exp1 := by ring_nf
        _ < q0 ^ exp1 := Real.rpow_lt_rpow (by positivity) (by linarith) hexp1
        _ = (ε / 2) / M_sc := by
            dsimp [q0]; rw [← Real.rpow_mul (div_pos (half_pos hε) hM_sc).le,
              one_div_mul_cancel hexp1.ne', Real.rpow_one]
    have h_tail_small : ∀ (v₁ v₂ a : ℝ), v₁ ∈ Icc (0 : ℝ) T → v₂ ∈ Icc (0 : ℝ) T →
        a ∈ Icc (0 : ℝ) T → max (v₁ - a) 0 < 2 * η0 → max (v₂ - a) 0 < 2 * η0 →
        2 * ((C / exp1 * (max (v₁ - a) 0) ^ exp1) * M_Φ ω ^ 2) +
          2 * ((C / exp1 * (max (v₂ - a) 0) ^ exp1) * M_Φ ω ^ 2) < ε / 2 := by
      intro v₁ v₂ a _ _ _ hv1 hv2
      have hpow1 : (max (v₁ - a) 0) ^ exp1 ≤ (2 * η0) ^ exp1 :=
        Real.rpow_le_rpow (le_max_right _ _) hv1.le hexp1.le
      have hpow2 : (max (v₂ - a) 0) ^ exp1 ≤ (2 * η0) ^ exp1 :=
        Real.rpow_le_rpow (le_max_right _ _) hv2.le hexp1.le
      have hsum_le : 2 * ((C / exp1 * (max (v₁ - a) 0) ^ exp1) * M_Φ ω ^ 2) +
          2 * ((C / exp1 * (max (v₂ - a) 0) ^ exp1) * M_Φ ω ^ 2) ≤
          M_sc * (2 * η0) ^ exp1 := by
        have hCexp : 0 ≤ C / exp1 := (div_pos hC_pos hexp1).le
        have hMle : M_Φ ω ^ 2 ≤ M_Φ ω ^ 2 + 1 := by linarith
        dsimp [M_sc]
        nlinarith [mul_nonneg hCexp (sq_nonneg (M_Φ ω)),
          Real.rpow_nonneg (by positivity : 0 ≤ 2 * η0) exp1]
      have hlt_sc : M_sc * (2 * η0) ^ exp1 < ε / 2 := by
        have := mul_lt_mul_of_pos_left hη0_lt hM_sc
        rwa [mul_div_cancel₀ _ hM_sc.ne'] at this
      exact hsum_le.trans_lt hlt_sc
    rcases le_or_gt t η0 with htη | hη_lt_t
    · refine ⟨η0, hη0_pos, fun u hu hut ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
      have h1 := hK_Ioo_bound u ω 0 hu ⟨le_rfl, hT.le⟩
      have h2 := hK_Ioo_bound t ω 0 ht ⟨le_rfl, hT.le⟩
      rw [← integral_Icc_eq_integral_Ioc] at h1 h2
      have hdom_sq : IntegrableOn (fun s : ℝ ↦
          2 * (K u s.toNNReal ω).hilbertSchmidtNorm ^ 2 +
            2 * (K t s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T) :=
        (h1.1.const_mul 2).add (h2.1.const_mul 2)
      have hmono := setIntegral_mono_on (hD_intOn u ω hu).1 hdom_sq measurableSet_Icc
        fun s _ ↦ hD_pt_le u s ω
      rw [integral_add (h1.1.const_mul 2) (h2.1.const_mul 2), integral_const_mul,
        integral_const_mul] at hmono
      have hut' : |u - t| < η0 := by simpa [Real.dist_eq] using hut
      have hu_lt : max (u - 0) 0 < 2 * η0 := by
        rw [sub_zero, max_eq_left hu.1]; linarith [(abs_lt.mp hut').2]
      have ht_lt : max (t - 0) 0 < 2 * η0 := by
        rw [sub_zero, max_eq_left ht.1]; linarith
      have hsum_bd0 := add_le_add (mul_le_mul_of_nonneg_left h1.2 zero_le_two)
        (mul_le_mul_of_nonneg_left h2.2 zero_le_two)
      exact (hmono.trans hsum_bd0).trans_lt
        ((h_tail_small u t 0 hu ht ⟨le_rfl, hT.le⟩ hu_lt ht_lt).trans (half_lt_self hε))
    · let η : ℝ := min (η0 / 2) (t / 2)
      have hη_pos : 0 < η := lt_min (half_pos hη0_pos) (half_pos (hη0_pos.trans hη_lt_t))
      let a : ℝ := t - η
      have ha0 : 0 < a := by dsimp [a, η]; linarith [min_le_right (η0 / 2) (t / 2)]
      have haT : a ≤ T := by dsimp [a]; linarith [ht.2]
      have ha_mem : a ∈ Icc (0 : ℝ) T := ⟨ha0.le, haT⟩
      let x0 : ℝ := η / 2
      have hx0_pos : 0 < x0 := half_pos hη_pos
      let Lφ : ℝ := α * x0 ^ (-α - 1) + lam * x0 ^ (-α)
      have hLφ_nn : 0 ≤ Lφ := by
        dsimp [Lφ]
        exact add_nonneg (mul_nonneg hα.1 (Real.rpow_nonneg hx0_pos.le _))
          (mul_nonneg hlam (Real.rpow_nonneg hx0_pos.le _))
      let S_tr0 : ℝ := ∑' k : ℕ, Real.exp (-2 * ev k * x0)
      have hS_tr0_sum : Summable fun k : ℕ ↦ Real.exp (-2 * ev k * x0) := by
        have h1 := (htr le_rfl hx0_pos).1
        exact h1.congr fun k ↦ by ring_nf
      let C_sc_t : ℝ := η ^ (-α)
      let B_ev : ℕ → ℝ := fun k ↦ Real.exp (-2 * ev k * x0)
      have hB_ev_lim : Tendsto (fun u ↦ ∑' k : ℕ, B_ev k * (1 - Real.exp (-ev k * |u - t|)) ^ 2)
          (𝓝 t) (𝓝 0) := by
        have hzero : (∑' k : ℕ, (0 : ℝ)) = 0 := tsum_zero
        rw [← hzero]
        refine tendsto_tsum_of_dominated_convergence hS_tr0_sum (fun k ↦ ?_) ?_
        · have hlim_k : Tendsto (fun u ↦ 1 - Real.exp (-ev k * |u - t|)) (𝓝 t) (𝓝 0) := by
            have hc : Continuous (fun u : ℝ ↦ 1 - Real.exp (-ev k * |u - t|)) := by fun_prop
            simpa using hc.tendsto t
          simpa using tendsto_const_nhds.mul (hlim_k.pow 2)
        · refine Eventually.of_forall fun u k ↦ ?_
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
          refine mul_le_of_le_one_right (Real.exp_nonneg _) ?_
          have h01 : 0 ≤ 1 - Real.exp (-ev k * |u - t|) := by
            refine sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_)
            rw [neg_mul, neg_nonpos]
            exact mul_nonneg ((isSpectralEmbedding_iff.mp hemb).1.nonneg_at k) (abs_nonneg _)
          have hle1 : 1 - Real.exp (-ev k * |u - t|) ≤ 1 := by
            linarith [Real.exp_pos (-ev k * |u - t|)]
          simpa using pow_le_pow_left₀ h01 hle1 2
      let target : ℝ := ε / (2 * (a + 1))
      have htarget_pos : 0 < target := div_pos hε (by positivity)
      obtain ⟨δ1, hδ1_pos, hδ1⟩ : ∃ δ1 > 0,
          2 * (Lφ * δ1) ^ 2 * (M₀ ^ 2 * M_Φ ω ^ 2 * S_tr0) < target / 2 := by
        let D1 : ℝ := 2 * Lφ ^ 2 * (M₀ ^ 2 * M_Φ ω ^ 2 * S_tr0) + 1
        have hD1 : 0 < D1 := by positivity
        refine ⟨Real.sqrt (target / (2 * D1)),
          Real.sqrt_pos.mpr (div_pos htarget_pos (by positivity)), ?_⟩
        have hsq : Real.sqrt (target / (2 * D1)) ^ 2 = target / (2 * D1) :=
          Real.sq_sqrt (div_pos htarget_pos (by positivity)).le
        calc 2 * (Lφ * Real.sqrt (target / (2 * D1))) ^ 2 * (M₀ ^ 2 * M_Φ ω ^ 2 * S_tr0)
            = (2 * Lφ ^ 2 * (M₀ ^ 2 * M_Φ ω ^ 2 * S_tr0)) * Real.sqrt (target / (2 * D1)) ^ 2 := by
              ring
          _ = (2 * Lφ ^ 2 * (M₀ ^ 2 * M_Φ ω ^ 2 * S_tr0)) * (target / (2 * D1)) := by rw [hsq]
          _ < D1 * (target / (2 * D1)) :=
              mul_lt_mul_of_pos_right (by dsimp [D1]; linarith)
                (div_pos htarget_pos (by positivity))
          _ = target / 2 := by field_simp [hD1.ne']
      let D2 : ℝ := 2 * C_sc_t ^ 2 * (M₀ ^ 2 * M_Φ ω ^ 2) + 1
      have hD2 : 0 < D2 := by positivity
      obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.tendsto_nhds_nhds.mp hB_ev_lim
        (target / (2 * D2)) (div_pos htarget_pos (by positivity))
      let δ : ℝ := min (η / 2) (min δ1 δ2)
      refine ⟨δ, lt_min (half_pos hη_pos) (lt_min hδ1_pos hδ2_pos), fun u hu hut ↦ ?_⟩
      have hut_abs : |u - t| < δ := by simpa [Real.dist_eq] using hut
      have hut_η : |u - t| < η / 2 := hut_abs.trans_le (min_le_left _ _)
      have hut_1 : |u - t| < δ1 := hut_abs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hut_2 : |u - t| < δ2 := hut_abs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hD_sub : (∫ s in Icc (0 : ℝ) T, (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2) =
          (∫ s in Icc (0 : ℝ) a, (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2) +
            (∫ s in Ioc a T, (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2) := by
        have hsplit : Icc (0 : ℝ) a ∪ Ioc a T = Icc (0 : ℝ) T := Icc_union_Ioc_eq_Icc ha0.le haT
        have hdisj : Disjoint (Icc (0 : ℝ) a) (Ioc a T) :=
          disjoint_left.2 fun _ hx hy ↦ not_lt_of_ge hx.2 hy.1
        rw [← hsplit, setIntegral_union hdisj measurableSet_Ioc
          ((hD_intOn u ω hu).1.mono_set (Icc_subset_Icc_right haT))
          ((hD_intOn u ω hu).1.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ha0.le)))]
      have hIoc_bound : ∫ s in Ioc a T, (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2 < ε / 2 := by
        have h1 := hK_Ioo_bound u ω a hu ha_mem
        have h2 := hK_Ioo_bound t ω a ht ha_mem
        have hIoc_sub : Ioc a T ⊆ Icc (0 : ℝ) T :=
          Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ha0.le)
        have hdom_sq : IntegrableOn (fun s : ℝ ↦
            2 * (K u s.toNNReal ω).hilbertSchmidtNorm ^ 2 +
              2 * (K t s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Ioc a T) :=
          ((h1.1.mono_set hIoc_sub).const_mul 2).add ((h2.1.mono_set hIoc_sub).const_mul 2)
        have hmono := setIntegral_mono_on ((hD_intOn u ω hu).1.mono_set hIoc_sub) hdom_sq
          measurableSet_Ioc fun s _ ↦ hD_pt_le u s ω
        rw [integral_add ((h1.1.mono_set hIoc_sub).const_mul 2)
            ((h2.1.mono_set hIoc_sub).const_mul 2), integral_const_mul, integral_const_mul]
          at hmono
        have hua : max (u - a) 0 < 2 * η0 := by
          have h1' : u - a = (u - t) + η := by dsimp [a]; ring
          have h2' : η ≤ η0 / 2 := min_le_left _ _
          rw [max_lt_iff]
          exact ⟨by linarith [(abs_lt.mp hut_η).2], by positivity⟩
        have hta : max (t - a) 0 < 2 * η0 := by
          have h1' : t - a = η := by dsimp [a]; ring
          have h2' : η ≤ η0 / 2 := min_le_left _ _
          rw [max_lt_iff]
          exact ⟨by linarith, by positivity⟩
        have hsum_bd : (2 * ∫ s in Ioc a T, (K u s.toNNReal ω).hilbertSchmidtNorm ^ 2) +
            (2 * ∫ s in Ioc a T, (K t s.toNNReal ω).hilbertSchmidtNorm ^ 2) ≤
            2 * ((C / exp1 * (max (u - a) 0) ^ exp1) * M_Φ ω ^ 2) +
              2 * ((C / exp1 * (max (t - a) 0) ^ exp1) * M_Φ ω ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left h1.2 zero_le_two)
            (mul_le_mul_of_nonneg_left h2.2 zero_le_two)
        exact (hmono.trans hsum_bd).trans_lt (h_tail_small u t a hu ht ha_mem hua hta)
      have hIcc_bound : ∫ s in Icc (0 : ℝ) a,
        (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2 < ε / 2 := by
        rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
        have hexp_mono : ∀ (k : ℕ) {w : ℝ}, x0 ≤ w →
            Real.exp (-2 * ev k * w) ≤ Real.exp (-2 * ev k * x0) := fun k {w} hw ↦
          Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_left hw (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hev k)))
        have hexp_mono1 : ∀ (k : ℕ) {w : ℝ}, x0 ≤ w →
            Real.exp (-ev k * w) ≤ Real.exp (-ev k * x0) := fun k {w} hw ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hw (neg_nonpos.mpr (hev k)))
        have hpt_Ioo : ∀ s ∈ Ioo (0 : ℝ) a,
            (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤ target := fun s hs ↦ by
          have hscoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
          have hs_pos : 0 < (s.toNNReal : ℝ) := by rw [hscoe]; exact hs.1
          have hus : x0 ≤ u - s := by dsimp [x0, a] at hs ⊢; linarith [(abs_lt.mp hut_η).1, hs.2]
          have hts : x0 ≤ t - s := by dsimp [x0, a] at hs ⊢; linarith [hs.2]
          have hs_lt_u : s.toNNReal < u.toNNReal := by
            rw [← NNReal.coe_lt_coe, hscoe, Real.coe_toNNReal u hu.1]; linarith
          have hs_lt_t : s.toNNReal < t.toNNReal := by
            rw [← NNReal.coe_lt_coe, hscoe, Real.coe_toNNReal t ht.1]; linarith
          have hsT : (s.toNNReal : ℝ) ≤ T := by rw [hscoe]; exact hs.2.le.trans haT
          let cu : ℝ := (u - s) ^ (-α) * Real.exp (-lam * (u - s))
          let ct : ℝ := (t - s) ^ (-α) * Real.exp (-lam * (t - s))
          have hvec_eq : ∀ j : ℕ,
              singularVec b ev hev e₀ α lam T Φ_mask u.toNNReal j s.toNNReal ω -
                singularVec b ev hev e₀ α lam T Φ_mask t.toNNReal j s.toNNReal ω =
              (cu - ct) • b.spectralSemigroupOp ev hev (u - s) (Φ_mask s.toNNReal ω (e₀ j)) +
                ct • (b.spectralSemigroupOp ev hev (u - s) (Φ_mask s.toNNReal ω (e₀ j)) -
                  b.spectralSemigroupOp ev hev (t - s) (Φ_mask s.toNNReal ω (e₀ j))) := fun j ↦ by
            have hcond_u : 0 < (s.toNNReal : ℝ) ∧ s.toNNReal < u.toNNReal ∧ (s.toNNReal : ℝ) ≤ T :=
              ⟨hs_pos, hs_lt_u, hsT⟩
            have hcond_t : 0 < (s.toNNReal : ℝ) ∧ s.toNNReal < t.toNNReal ∧ (s.toNNReal : ℝ) ≤ T :=
              ⟨hs_pos, hs_lt_t, hsT⟩
            rw [singularVec, ite_eq_left_iff.mpr fun h ↦ False.elim (h hcond_u),
              singularVec, ite_eq_left_iff.mpr fun h ↦ False.elim (h hcond_t),
              Real.coe_toNNReal u hu.1, Real.coe_toNNReal t ht.1, hscoe]
            dsimp only [cu, ct]
            rw [smul_sub, sub_smul, sub_add_sub_cancel]
          have hcu_ct : |cu - ct| ≤ Lφ * δ1 := by
            let φ : ℝ → ℝ := fun x ↦ x ^ (-α) * Real.exp (-lam * x)
            let φ' : ℝ → ℝ := fun x ↦
              (-α * x ^ (-α - 1)) * Real.exp (-lam * x) + x ^ (-α) * (-lam * Real.exp (-lam * x))
            have hderiv : ∀ x ∈ Icc x0 T, HasDerivAt φ (φ' x) x := fun x hx ↦ by
              have hx_pos : 0 < x := hx0_pos.trans_le hx.1
              have h1 : HasDerivAt (fun y : ℝ ↦ y ^ (-α)) (-α * x ^ (-α - 1)) x :=
                (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')).congr_deriv (by ring)
              have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-lam * y))
                  (-lam * Real.exp (-lam * x)) x := by
                simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-lam)).exp
              exact h1.mul h2
            have hderiv_le : ∀ x ∈ Icc x0 T, ‖φ' x‖ ≤ Lφ := fun x hx ↦ by
              have hx_pos : 0 < x := hx0_pos.trans_le hx.1
              rw [Real.norm_eq_abs]
              have hexp_le : Real.exp (-lam * x) ≤ 1 := by
                rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
                exact mul_nonneg hlam hx_pos.le
              have hp1 : x ^ (-α - 1) ≤ x0 ^ (-α - 1) :=
                Real.rpow_le_rpow_of_nonpos hx0_pos hx.1 (by linarith [hα.1])
              have hp2 : x ^ (-α) ≤ x0 ^ (-α) :=
                Real.rpow_le_rpow_of_nonpos hx0_pos hx.1 (by linarith [hα.1])
              have hab1 : |(-α * x ^ (-α - 1)) * Real.exp (-lam * x)| ≤ α * x0 ^ (-α - 1) := by
                rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hα.1,
                  abs_of_nonneg (Real.rpow_nonneg hx_pos.le _), abs_of_pos (Real.exp_pos _)]
                exact mul_le_of_le_one_right (mul_nonneg hα.1 (Real.rpow_nonneg hx0_pos.le _))
                  hexp_le |>.trans' (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hp1 hα.1) (Real.exp_pos _).le)
              have hab2 : |x ^ (-α) * (-lam * Real.exp (-lam * x))| ≤ lam * x0 ^ (-α) := by
                rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hlam,
                  abs_of_nonneg (Real.rpow_nonneg hx_pos.le _), abs_of_pos (Real.exp_pos _)]
                calc x ^ (-α) * (lam * Real.exp (-lam * x))
                    = (lam * x ^ (-α)) * Real.exp (-lam * x) := by ring
                  _ ≤ (lam * x0 ^ (-α)) * 1 :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hp2 hlam) hexp_le
                        (Real.exp_pos _).le (mul_nonneg hlam (Real.rpow_nonneg hx0_pos.le _))
                  _ = lam * x0 ^ (-α) := mul_one _
              exact (abs_add_le _ _).trans (add_le_add hab1 hab2)
            have hmv := (convex_Icc x0 T).norm_image_sub_le_of_norm_deriv_le
              (fun x hx ↦ (hderiv x hx).differentiableAt)
              (fun x hx ↦ by rw [(hderiv x hx).deriv]; exact hderiv_le x hx)
              (⟨hts, by linarith [ht.2, hs.1]⟩ : t - s ∈ Icc x0 T)
              (⟨hus, by linarith [hu.2, hs.1]⟩ : u - s ∈ Icc x0 T)
            rw [Real.norm_eq_abs, Real.norm_eq_abs, show (u - s) - (t - s) = u - t by ring] at hmv
            exact hmv.trans (mul_le_mul_of_nonneg_left hut_1.le hLφ_nn)
          have hct_le : |ct| ≤ C_sc_t := by
            have hts0 : 0 ≤ t - s := hx0_pos.le.trans hts
            have hexp_le : Real.exp (-lam * (t - s)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_nonpos]; exact mul_nonneg hlam hts0)
            have hp_le : (t - s) ^ (-α) ≤ η ^ (-α) :=
              Real.rpow_le_rpow_of_nonpos hη_pos (by dsimp [a] at hs; linarith [hs.2])
                (by linarith [hα.1])
            dsimp only [ct, C_sc_t]
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hts0 _), abs_of_pos (Real.exp_pos _)]
            exact (mul_le_of_le_one_right (Real.rpow_nonneg hts0 _) hexp_le).trans hp_le
          have hS_le_u : Summable fun k : ℕ ↦ Real.exp (-2 * ev k * (u - s)) :=
            hS_tr0_sum.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) fun k ↦ hexp_mono k hus
          have hS_le_t : Summable fun k : ℕ ↦ Real.exp (-2 * ev k * (t - s)) :=
            hS_tr0_sum.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) fun k ↦ hexp_mono k hts
          have hsym_s : ∀ j k : ℕ, ⟪Φ_mask s.toNNReal ω (e₀ j), b k⟫_ℝ =
              ⟪b j, Φ_mask s.toNNReal ω (e₀ k)⟫_ℝ :=
            isSymmetricOnBasis_iff.mp (hΦm_symm s.toNNReal ω hs_pos hsT)
          have htr_u := tsum_norm_sq_damped_spectralSemigroupOp_le b hev
            (isSpectralEmbedding_iff.mp hemb).2.2.2.2 hsym_s
            (hx0_pos.le.trans hus) (lam := 0) (by simpa [add_zero] using hS_le_u)
          have htr_t := tsum_norm_sq_damped_spectralSemigroupOp_le b hev
            (isSpectralEmbedding_iff.mp hemb).2.2.2.2 hsym_s
            (hx0_pos.le.trans hts) (lam := 0) (by simpa [add_zero] using hS_le_t)
          have hterm1 : ∑' j : ℕ, ‖(cu - ct) •
                b.spectralSemigroupOp ev hev (u - s) (Φ_mask s.toNNReal ω (e₀ j))‖ ^ 2 ≤
              (Lφ * δ1) ^ 2 * (M₀ ^ 2 * M_Φ ω ^ 2 * S_tr0) := by
            have hpt_1 : ∀ j : ℕ, ‖(cu - ct) •
                  b.spectralSemigroupOp ev hev (u - s) (Φ_mask s.toNNReal ω (e₀ j))‖ ^ 2 ≤
                (Lφ * δ1) ^ 2 *
                  ‖b.spectralSemigroupOp ev hev (u - s) (Φ_mask s.toNNReal ω (e₀ j))‖ ^ 2 :=
              fun j ↦ by
                rw [norm_smul, Real.norm_eq_abs, mul_pow]
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hcu_ct 2)
                  (sq_nonneg _)
            have htsum_sem : ∑' j : ℕ,
                  ‖b.spectralSemigroupOp ev hev (u - s) (Φ_mask s.toNNReal ω (e₀ j))‖ ^ 2 ≤
                M₀ ^ 2 * M_Φ ω ^ 2 * S_tr0 := by
              have h1 := htr_u.2
              simp only [neg_zero, zero_mul, Real.exp_zero, one_smul, add_zero] at h1
              have hbd_Φ : ‖Φ_mask s.toNNReal ω‖ ^ 2 ≤ M_Φ ω ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (hΦm_bd s.toNNReal ω hs_pos hsT) 2
              have hsum_cmp : ∑' k : ℕ, Real.exp (-2 * ev k * (u - s)) ≤ S_tr0 :=
                hS_le_u.tsum_le_tsum (fun k ↦ hexp_mono k hus) hS_tr0_sum
              calc ∑' j : ℕ, ‖b.spectralSemigroupOp ev hev (u - s) (Φ_mask s.toNNReal ω (e₀ j))‖ ^ 2
                  ≤ M₀ ^ 2 * ‖Φ_mask s.toNNReal ω‖ ^ 2 *
                      ∑' k : ℕ, Real.exp (-2 * ev k * (u - s)) := h1
                _ ≤ M₀ ^ 2 * M_Φ ω ^ 2 * S_tr0 :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hbd_Φ (sq_nonneg M₀)) hsum_cmp
                      (tsum_nonneg fun _ ↦ Real.exp_nonneg _)
                        (mul_nonneg (sq_nonneg M₀) (sq_nonneg _))
            have hsumm_l : Summable fun j : ℕ ↦ ‖(cu - ct) •
                b.spectralSemigroupOp ev hev (u - s) (Φ_mask s.toNNReal ω (e₀ j))‖ ^ 2 :=
              (htr_u.1.mul_left ((cu - ct) ^ 2)).congr fun j ↦ by
                simp only [neg_zero, zero_mul, Real.exp_zero, one_smul, norm_smul,
                  Real.norm_eq_abs, mul_pow, sq_abs]
            have hsumm_r : Summable fun j : ℕ ↦ (Lφ * δ1) ^ 2 *
                ‖b.spectralSemigroupOp ev hev (u - s) (Φ_mask s.toNNReal ω (e₀ j))‖ ^ 2 :=
              (htr_u.1.mul_left ((Lφ * δ1) ^ 2)).congr fun j ↦ by
                simp only [neg_zero, zero_mul, Real.exp_zero, one_smul]
            refine (hsumm_l.tsum_le_tsum hpt_1 hsumm_r).trans ?_
            rw [tsum_mul_left]
            exact mul_le_mul_of_nonneg_left htsum_sem (sq_nonneg _)
          have hterm2 : ∑' j : ℕ, ‖ct •
                (b.spectralSemigroupOp ev hev (u - s) (Φ_mask s.toNNReal ω (e₀ j)) -
                  b.spectralSemigroupOp ev hev (t - s) (Φ_mask s.toNNReal ω (e₀ j)))‖ ^ 2 ≤
              C_sc_t ^ 2 * (M₀ ^ 2 * M_Φ ω ^ 2 *
                ∑' k : ℕ, B_ev k * (1 - Real.exp (-ev k * |u - t|)) ^ 2) := by
            let Δ (j k : ℕ) : ℝ :=
              (Real.exp (-ev k * (u - s)) - Real.exp (-ev k * (t - s))) ^ 2 *
                ⟪Φ_mask s.toNNReal ω (e₀ j), b k⟫_ℝ ^ 2
            have hcoeff_bd : ∀ k : ℕ,
                (Real.exp (-ev k * (u - s)) - Real.exp (-ev k * (t - s))) ^ 2 ≤
                  B_ev k * (1 - Real.exp (-ev k * |u - t|)) ^ 2 := fun k ↦ by
              have h1_ab : 0 ≤ 1 - Real.exp (-ev k * |u - t|) := by
                refine sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_)
                rw [neg_mul, neg_nonpos]; exact mul_nonneg (hev k) (abs_nonneg _)
              have hfact : |Real.exp (-ev k * (u - s)) - Real.exp (-ev k * (t - s))| ≤
                  Real.exp (-ev k * x0) * (1 - Real.exp (-ev k * |u - t|)) := by
                rcases le_total u t with hut_le | htu_le
                · have hle_et : Real.exp (-ev k * (t - s)) ≤ Real.exp (-ev k * (u - s)) :=
                    Real.exp_le_exp.mpr (by
                      rw [neg_mul, neg_mul, neg_le_neg_iff]
                      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hut_le s) (hev k))
                  have htu_abs : t - u = |u - t| := by
                    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hut_le)]
                  have heq_e : Real.exp (-ev k * (u - s)) - Real.exp (-ev k * (t - s)) =
                      Real.exp (-ev k * (u - s)) * (1 - Real.exp (-ev k * |u - t|)) := by
                    rw [← htu_abs, mul_one_sub, ← Real.exp_add]; congr 2; ring
                  rw [abs_of_nonneg (sub_nonneg.mpr hle_et), heq_e]
                  exact mul_le_mul_of_nonneg_right (hexp_mono1 k hus) h1_ab
                · have hle_eu : Real.exp (-ev k * (u - s)) ≤ Real.exp (-ev k * (t - s)) :=
                    Real.exp_le_exp.mpr (by
                      rw [neg_mul, neg_mul, neg_le_neg_iff]
                      exact mul_le_mul_of_nonneg_left (sub_le_sub_right htu_le s) (hev k))
                  have hut_abs2 : u - t = |u - t| := (abs_of_nonneg (sub_nonneg.mpr htu_le)).symm
                  have heq_e : Real.exp (-ev k * (t - s)) - Real.exp (-ev k * (u - s)) =
                      Real.exp (-ev k * (t - s)) * (1 - Real.exp (-ev k * |u - t|)) := by
                    rw [← hut_abs2, mul_one_sub, ← Real.exp_add]; congr 2; ring
                  rw [abs_sub_comm (Real.exp (-ev k * (u - s))),
                    abs_of_nonneg (sub_nonneg.mpr hle_eu), heq_e]
                  exact mul_le_mul_of_nonneg_right (hexp_mono1 k hts) h1_ab
              have hsq := pow_le_pow_left₀ (abs_nonneg _) hfact 2
              rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at hsq
              exact hsq.trans_eq (by dsimp [B_ev]; ring_nf)
            have hparseval_j : ∀ j : ℕ,
                ‖b.spectralSemigroupOp ev hev (u - s) (Φ_mask s.toNNReal ω (e₀ j)) -
                  b.spectralSemigroupOp ev hev (t - s) (Φ_mask s.toNNReal ω (e₀ j))‖ ^ 2 =
                ∑' k : ℕ, Δ j k := fun j ↦ by
              rw [← b.tsum_norm_sq_inner]
              refine tsum_congr fun k ↦ ?_
              rw [inner_sub_right, ← b.repr_apply_apply, ← b.repr_apply_apply,
                b.repr_spectralSemigroupOp, b.repr_spectralSemigroupOp,
                max_eq_left (hx0_pos.le.trans hus), max_eq_left (hx0_pos.le.trans hts),
                b.repr_apply_apply, real_inner_comm ((Φ_mask s.toNNReal ω) (e₀ j)) (b k),
                ← sub_mul, Real.norm_eq_abs, sq_abs, mul_pow]
            have hsumm_k : ∀ j : ℕ, Summable (fun k : ℕ ↦ Δ j k) := fun j ↦ by
              have := b.summable_norm_sq_inner (Φ_mask s.toNNReal ω (e₀ j))
              refine (this.mul_left 4).of_nonneg_of_le
                (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) fun k ↦ ?_
              have h1 : (Real.exp (-ev k * (u - s)) - Real.exp (-ev k * (t - s))) ^ 2 ≤ 4 := by
                have hle1 : Real.exp (-ev k * (u - s)) ≤ 1 := Real.exp_le_one_iff.mpr
                  (by rw [neg_mul, neg_nonpos]; exact mul_nonneg (hev k) (hx0_pos.le.trans hus))
                have hle2 : Real.exp (-ev k * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr
                  (by rw [neg_mul, neg_nonpos]; exact mul_nonneg (hev k) (hx0_pos.le.trans hts))
                have hab : |Real.exp (-ev k * (u - s)) - Real.exp (-ev k * (t - s))| ≤ 2 :=
                  (abs_sub _ _).trans (by
                    rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
                    linarith)
                rw [← sq_abs]
                exact (pow_le_pow_left₀ (abs_nonneg _) hab 2).trans_eq (by norm_num)
              calc Δ j k ≤ 4 * ⟪Φ_mask s.toNNReal ω (e₀ j), b k⟫_ℝ ^ 2 :=
                    mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
                _ = 4 * ‖⟪b k, Φ_mask s.toNNReal ω (e₀ j)⟫_ℝ‖ ^ 2 := by
                    rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
            have hsumm_j_col : ∀ k : ℕ, Summable (fun j : ℕ ↦ Δ j k) := fun k ↦ by
              have hcol : Summable fun j : ℕ ↦ ⟪Φ_mask s.toNNReal ω (e₀ j), b k⟫_ℝ ^ 2 :=
                (b.summable_norm_sq_inner (Φ_mask s.toNNReal ω (e₀ k))).congr fun j ↦ by
                  rw [Real.norm_eq_abs, sq_abs, hsym_s j k]
              exact (hcol.mul_left _).congr fun j ↦ by dsimp [Δ]
            have hcol_bound : ∀ k : ℕ, ∑' j : ℕ, Δ j k ≤
                (M₀ ^ 2 * M_Φ ω ^ 2) * (B_ev k * (1 - Real.exp (-ev k * |u - t|)) ^ 2) := fun k ↦ by
              have htsum_le : ∑' j : ℕ, ⟪Φ_mask s.toNNReal ω (e₀ j), b k⟫_ℝ ^ 2 ≤
                  M₀ ^ 2 * M_Φ ω ^ 2 := by
                rw [tsum_inner_sq_eq_norm_sq_of_symm b hsym_s k]
                have h1 := norm_sq_apply_le_of_norm_le (isSpectralEmbedding_iff.mp hemb).2.2.2.2
                  (Φ_mask s.toNNReal ω) k
                exact h1.trans (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) (hΦm_bd s.toNNReal ω hs_pos hsT) 2)
                  (sq_nonneg M₀))
              dsimp [Δ]; rw [tsum_mul_left]
              exact mul_le_mul (hcoeff_bd k) htsum_le (tsum_nonneg fun _ ↦ sq_nonneg _)
                (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)) |>.trans_eq (by ring)
            have hdom_k : Summable fun k : ℕ ↦
                (M₀ ^ 2 * M_Φ ω ^ 2) * (B_ev k * (1 - Real.exp (-ev k * |u - t|)) ^ 2) := by
              refine (hS_tr0_sum.mul_left (M₀ ^ 2 * M_Φ ω ^ 2)).of_nonneg_of_le
                (fun _ ↦ by positivity) fun k ↦ ?_
              have h01 : 0 ≤ 1 - Real.exp (-ev k * |u - t|) := by
                refine sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_)
                rw [neg_mul, neg_nonpos]; exact mul_nonneg (hev k) (abs_nonneg _)
              have hle1 : 1 - Real.exp (-ev k * |u - t|) ≤ 1 := by
                linarith [Real.exp_pos (-ev k * |u - t|)]
              exact mul_le_mul_of_nonneg_left
                (mul_le_of_le_one_right (Real.exp_nonneg _)
                  (by simpa using pow_le_pow_left₀ h01 hle1 2))
                (mul_nonneg (sq_nonneg M₀) (sq_nonneg _))
            have hsum_col : Summable fun k : ℕ ↦ ∑' j : ℕ, Δ j k :=
              hdom_k.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦
                mul_nonneg (sq_nonneg _) (sq_nonneg _)) hcol_bound
            have hsumm_prod_swap : Summable (Function.uncurry (fun k j ↦ Δ j k)) :=
              (summable_prod_of_nonneg (show (0 : ℕ × ℕ → ℝ) ≤
                  Function.uncurry (fun k j ↦ Δ j k) from
                fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))).mpr ⟨hsumm_j_col, hsum_col⟩
            have hsumm_prod : Summable (Function.uncurry Δ) :=
              hsumm_prod_swap.prod_symm.congr fun ⟨_, _⟩ ↦ rfl
            have hrow : Summable fun j : ℕ ↦ ∑' k : ℕ, Δ j k :=
              ((summable_prod_of_nonneg (show (0 : ℕ × ℕ → ℝ) ≤ Function.uncurry Δ from
                fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))).mp hsumm_prod).2
            have htsum_j_sem : ∑' j : ℕ,
                  ‖b.spectralSemigroupOp ev hev (u - s) (Φ_mask s.toNNReal ω (e₀ j)) -
                    b.spectralSemigroupOp ev hev (t - s) (Φ_mask s.toNNReal ω (e₀ j))‖ ^ 2 ≤
                M₀ ^ 2 * M_Φ ω ^ 2 *
                  ∑' k : ℕ, B_ev k * (1 - Real.exp (-ev k * |u - t|)) ^ 2 := by
              simp_rw [hparseval_j]
              rw [hsumm_prod.tsum_comm.symm]
              exact (hsum_col.tsum_le_tsum hcol_bound hdom_k).trans_eq tsum_mul_left
            have hsumm_ct : Summable fun j : ℕ ↦ ‖ct •
                (b.spectralSemigroupOp ev hev (u - s) (Φ_mask s.toNNReal ω (e₀ j)) -
                  b.spectralSemigroupOp ev hev (t - s) (Φ_mask s.toNNReal ω (e₀ j)))‖ ^ 2 :=
              (hrow.mul_left (ct ^ 2)).congr fun j ↦ by
                conv_rhs =>
                  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hparseval_j j]
            have hsumm_r : Summable fun j : ℕ ↦ C_sc_t ^ 2 *
                ‖b.spectralSemigroupOp ev hev (u - s) (Φ_mask s.toNNReal ω (e₀ j)) -
                  b.spectralSemigroupOp ev hev (t - s) (Φ_mask s.toNNReal ω (e₀ j))‖ ^ 2 :=
              (hrow.congr fun j ↦ (hparseval_j j).symm).mul_left (C_sc_t ^ 2)
            refine (hsumm_ct.tsum_le_tsum (fun j ↦ ?_) hsumm_r).trans ?_
            · rw [norm_smul, Real.norm_eq_abs, mul_pow]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hct_le 2)
                (sq_nonneg _)
            · rw [tsum_mul_left]
              exact mul_le_mul_of_nonneg_left htsum_j_sem (sq_nonneg _)
          have hD_split : (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
              2 * (Lφ * δ1) ^ 2 * (M₀ ^ 2 * M_Φ ω ^ 2 * S_tr0) +
                2 * (C_sc_t ^ 2 * (M₀ ^ 2 * M_Φ ω ^ 2 *
                  ∑' k : ℕ, B_ev k * (1 - Real.exp (-ev k * |u - t|)) ^ 2)) := by
            have hsum_1 : Summable fun j : ℕ ↦ ‖(cu - ct) •
                b.spectralSemigroupOp ev hev (u - s) (Φ_mask s.toNNReal ω (e₀ j))‖ ^ 2 :=
              (htr_u.1.mul_left ((cu - ct) ^ 2)).congr fun j ↦ by
                simp only [neg_zero, zero_mul, Real.exp_zero, one_smul, norm_smul,
                  Real.norm_eq_abs, mul_pow, sq_abs]
            have hsum_2 : Summable fun j : ℕ ↦ ‖ct •
                (b.spectralSemigroupOp ev hev (u - s) (Φ_mask s.toNNReal ω (e₀ j)) -
                  b.spectralSemigroupOp ev hev (t - s) (Φ_mask s.toNNReal ω (e₀ j)))‖ ^ 2 := by
              have h1u := htr_u.1; have h1t := htr_t.1
              simp only [neg_zero, zero_mul, Real.exp_zero, one_smul] at h1u h1t
              refine ((h1u.mul_left (2 * ct ^ 2)).add (h1t.mul_left (2 * ct ^ 2))).of_nonneg_of_le
                (fun _ ↦ sq_nonneg _) fun j ↦ ?_
              rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
              have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le
                (b.spectralSemigroupOp ev hev (u - s) (Φ_mask s.toNNReal ω (e₀ j)))
                (b.spectralSemigroupOp ev hev (t - s) (Φ_mask s.toNNReal ω (e₀ j)))) 2
              have h2sq := htri.trans (sq_add_le_two_mul_sq_add _ _)
              exact (mul_le_mul_of_nonneg_left h2sq (sq_nonneg ct)).trans_eq (by ring)
            have hvec_pt : ∀ j : ℕ,
                ‖singularVec b ev hev e₀ α lam T Φ_mask u.toNNReal j s.toNNReal ω -
                  singularVec b ev hev e₀ α lam T Φ_mask t.toNNReal j s.toNNReal ω‖ ^ 2 ≤
                2 * ‖(cu - ct) •
                    b.spectralSemigroupOp ev hev (u - s) (Φ_mask s.toNNReal ω (e₀ j))‖ ^ 2 +
                  2 * ‖ct • (b.spectralSemigroupOp ev hev (u - s) (Φ_mask s.toNNReal ω (e₀ j)) -
                    b.spectralSemigroupOp ev hev (t - s) (Φ_mask s.toNNReal ω (e₀ j)))‖ ^ 2 :=
              fun j ↦ by
                rw [hvec_eq j]
                exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
                  (sq_add_le_two_mul_sq_add _ _)
            have hsum_D : Summable fun j : ℕ ↦
                ‖singularVec b ev hev e₀ α lam T Φ_mask u.toNNReal j s.toNNReal ω -
                  singularVec b ev hev e₀ α lam T Φ_mask t.toNNReal j s.toNNReal ω‖ ^ 2 :=
              ((hsum_1.mul_left 2).add (hsum_2.mul_left 2)).of_nonneg_of_le
                (fun _ ↦ sq_nonneg _) hvec_pt
            rw [hD_norm_sq]
            have hle_sum := hsum_D.tsum_le_tsum hvec_pt
              ((hsum_1.mul_left 2).add (hsum_2.mul_left 2))
            rw [(hsum_1.mul_left 2).tsum_add (hsum_2.mul_left 2), tsum_mul_left, tsum_mul_left]
              at hle_sum
            exact hle_sum.trans (add_le_add
              (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hterm1 zero_le_two)
              (mul_le_mul_of_nonneg_left hterm2 zero_le_two))
          have hterm2_lt : 2 * (C_sc_t ^ 2 * (M₀ ^ 2 * M_Φ ω ^ 2 *
                ∑' k : ℕ, B_ev k * (1 - Real.exp (-ev k * |u - t|)) ^ 2)) < target / 2 := by
            have h2' := hδ2 hut_2
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦
              mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))] at h2'
            have hD2_le : 2 * (C_sc_t ^ 2 * (M₀ ^ 2 * M_Φ ω ^ 2)) ≤ D2 := by
              dsimp [D2]; linarith
            have h1' : 2 * (C_sc_t ^ 2 * (M₀ ^ 2 * M_Φ ω ^ 2 *
                  ∑' k : ℕ, B_ev k * (1 - Real.exp (-ev k * |u - t|)) ^ 2)) ≤
                D2 * ∑' k : ℕ, B_ev k * (1 - Real.exp (-ev k * |u - t|)) ^ 2 := by
              rw [show 2 * (C_sc_t ^ 2 * (M₀ ^ 2 * M_Φ ω ^ 2 *
                  ∑' k : ℕ, B_ev k * (1 - Real.exp (-ev k * |u - t|)) ^ 2)) =
                (2 * (C_sc_t ^ 2 * (M₀ ^ 2 * M_Φ ω ^ 2))) *
                  ∑' k : ℕ, B_ev k * (1 - Real.exp (-ev k * |u - t|)) ^ 2 by ring]
              exact mul_le_mul_of_nonneg_right hD2_le
                (tsum_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
            have h3' := mul_lt_mul_of_pos_left h2' hD2
            rw [show D2 * (target / (2 * D2)) = target / 2 by field_simp [hD2.ne']] at h3'
            exact h1'.trans_lt h3'
          exact hD_split.trans ((add_lt_add hδ1 hterm2_lt).trans_eq (add_halves target)).le
        have hIoo_sub : Ioo (0 : ℝ) a ⊆ Icc (0 : ℝ) T :=
          fun s hs ↦ ⟨hs.1.le, hs.2.le.trans haT⟩
        have hmono := setIntegral_mono_on ((hD_intOn u ω hu).1.mono_set hIoo_sub)
          (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo hpt_Ioo
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr ha0.le), sub_zero] at hmono
        calc ∫ s in Ioo (0 : ℝ) a, (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2
            ≤ a * target := hmono
          _ = (a / (a + 1)) * (ε / 2) := by
              dsimp [target]; have ha1 : a + 1 ≠ 0 := by positivity
              field_simp [ha1]
          _ < 1 * (ε / 2) :=
            mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (lt_add_one a))
              (half_pos hε)
          _ = ε / 2 := one_mul _
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _), hD_sub]
      exact (add_lt_add hIcc_bound hIoc_bound).trans_eq (add_halves ε)
  have hF_meas : ∀ u : ℝ, AEStronglyMeasurable (fun ω ↦
      (∫ s in Icc (0 : ℝ) T, (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2) ^ (p / 2)) P :=
    fun u ↦ by
      have hD_sm : StronglyMeasurable[ℱ T.toNNReal] (fun ω ↦
          ∫ s in Icc (0 : ℝ) T, (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2) := by
        have := (isStronglyProgressiveOn_hilbertSchmidtNorm_sq b (hK_D_prog u)
          (fun _ _ _ ↦ (isHilbertSchmidt_hsOpOfBasisVecs b _).sub
            (isHilbertSchmidt_hsOpOfBasisVecs b _))).stronglyMeasurable_setIntegral_Icc le_rfl
        simpa only [hT_coe] using this
      exact StronglyMeasurable.aestronglyMeasurable
        ((Real.continuous_rpow_const (by linarith : 0 ≤ p / 2)).comp_stronglyMeasurable
          (StronglyMeasurable.mono hD_sm (ℱ.le _)))
  have hF_bd : ∀ᶠ u in 𝓝[Icc (0 : ℝ) T] t, ∀ᵐ ω ∂P,
      ‖(∫ s in Icc (0 : ℝ) T, (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2) ^ (p / 2)‖ ≤
        (4 * (C / exp1 * T ^ exp1)) ^ (p / 2) * M_Φ ω ^ p := by
    filter_upwards [eventually_mem_nhdsWithin] with u hu
    refine Eventually.of_forall fun ω ↦ ?_
    have hnn : 0 ≤ ∫ s in Icc (0 : ℝ) T, (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _)]
    exact hD_pow_le hu
  have hlim_rhs : Tendsto (fun u ↦ hilbertBdgConst p * ∫ ω,
        (∫ s in Icc (0 : ℝ) T, (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2) ^ (p / 2) ∂P)
      (𝓝[Icc (0 : ℝ) T] t) (𝓝 0) := by
    simpa only [mul_zero, integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence (F := fun u ω ↦
        (∫ s in Icc (0 : ℝ) T, (D_op u s.toNNReal ω).hilbertSchmidtNorm ^ 2) ^ (p / 2))
        (bound := fun ω ↦ (4 * (C / exp1 * T ^ exp1)) ^ (p / 2) * M_Φ ω ^ p)
        (Eventually.of_forall hF_meas) hF_bd (hM_int.const_mul _)
        (Eventually.of_forall hpt_ω)).const_mul (hilbertBdgConst p)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun u ↦ integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
  filter_upwards [eventually_mem_nhdsWithin] with u hu
  exact hbdg_diff u hu

end LpContinuity

end PaperLib.ProbabilityTheory
