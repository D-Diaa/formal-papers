/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_2_2P1.DPrimeSequence
public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_2_2P1.Indentation
public import TauCeti.MeasureTheory.Group.TypeTags

import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_2_2P1.QuotientPullback
import PaperLib.GroupTheory.ArithmeticLattice.Lattice
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Regular Points Along the Diagonal and Indentation Lifts

Two-variable harmonic analysis on locally compact abelian groups modulo discrete subgroups,
assembling quotient Haar disintegration, open Edwards–Hewitt `D'`-sequences, `H`-indentations,
diagonal indentation kernels `u₀^Δ`, and diagonal indentation lifts `Ψ^Δ_{u₀}`.

## Main results

All public declarations live in `namespace PaperLib.MeasureTheory.DiagonalIndentation`:

* `radonLift_integrable_iff`, `radonLift_integral`: Bochner integrability characterization and
  Weil summation formula for the invariant Radon lift `radonLift H lam` of a Borel measure `lam`
  on `G ⧸ H`.
* `IsIndentation.continuous_tensor`, `IsIndentation.hasSum_diagIndentation`,
  `diagIndentation_smul`, `IsIndentation.diagIndentation_prop`: pointwise convergence, continuity,
  nonnegativity, diagonal `H`-invariance, and counting-Haar integral identity for the diagonal
  indentation kernel `diagIndentation H u₀`.
* `IsOpenDPrimeSequence.aestronglyMeasurable_diag_smoothening`,
  `IsIndentation.aestronglyMeasurable_sheared_lift`,
  `IsIndentation.integrable_diagIndentationLift_sheared_left_prod`,
  `IsIndentation.integrable_diagIndentationLift_sheared_left_prod_symm`,
  `IsIndentation.integrable_diagIndentationLift_sheared_right_prod`,
  `IsIndentation.integrable_diagIndentationLift_sheared_right_prod_symm`,
  `IsIndentation.abs_convergent_diagIndentationLift_sheared_left`,
  `IsIndentation.abs_convergent_diagIndentationLift_sheared_right`,
  `IsIndentation.integral_diag_eq_integral_sheared_left`,
  `IsIndentation.integral_diag_eq_integral_sheared_right`,
  `IsIndentation.diagonal_shearing_of_smoothening`: measurability along the diagonal, joint and
  iterated absolute convergence, and all four Fubini/shearing integral identities for
  `∫ q, ũ (q, q) ∂μGH` over `D` and `H`.
* `diagIndentationLift_mul_compactlySupported_ae`,
  `IsIndentation.locallyIntegrable_diagIndentationLift_mul_compactlySupported`: almost-everywhere
  `C_c((G ⧸ H) × (G ⧸ H), ℂ)` module compatibility and local integrability of
  `diagIndentationLift`.
* `IsIndentation.isDPrimeRegularPoint_diagIndentationLift_of_quotient`,
  `IsIndentation.smoothening_diagIndentationLift_of_regular`,
  `IsIndentation.tendsto_dPrimeAverage_diagIndentationLift_of_regular`,
  `IsIndentation.isDPrimeRegularPoint_diagIndentationLift_iff_of_ne_zero`,
  `IsIndentation.isDPrimeRegularPoint_diagIndentationLift_diag_iff`,
  `IsPosIndentation.isDPrimeRegularPoint_diagIndentationLift_iff`,
  `IsIndentation.ae_tendsto_diagIndentationLift_smoothening`,
  `IsIndentation.ae_eq_limUnder_diagIndentationLift`: transfer of `D'`-regular points and
  smoothenings under `diagIndentationLift`, and the almost-everywhere differentiation limit for
  `Ψ^Δ_{u₀}(ũ)`.
* `exists_diagonalIndentation_witness_multiplicative_real`: concrete non-degenerate witness on
  `Multiplicative ℝ` modulo `ℤ` with Lebesgue Haar measure.

## References

* [V. I. Bogachev, *Measure Theory*][bogachev2007] (2007), Springer-Verlag, Berlin, Vol. I–II,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* [P. R. Halmos, *Measure Theory*][halmos1950measure] (1950), Springer-Verlag, New York,
  doi:10.1007/978-1-4684-9440-2, ISBN 978-1-4684-9440-2.
* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), 3rd ed., McGraw-Hill Book Company,
  Chapters 7–8, ISBN 0-07-100276-6.
* N. Bourbaki, *Integration II. Chapters 7–9* (2004), Elements of Mathematics, Springer-Verlag,
  Berlin, Chapter VII, Section 2.
* A. Deitmar and S. Echterhoff, *Principles of Harmonic Analysis* (2014), 2nd ed., Universitext,
  Springer, Cham, Sections 1.4–1.5.
* R. E. Edwards and E. Hewitt, *Pointwise limits for sequences of convolution operators* (1965),
  Acta Mathematica **113**, 181–218, Sections 1–4.

## Tags

harmonic analysis, locally compact abelian group, discrete subgroup, Haar measure, Radon lift,
indentation kernel, Lebesgue differentiation, shearing identity
-/

public section

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Set TopologicalSpace Topology
open MeasureTheory.DiagonalIndentation
open scoped ENNReal NNReal Pointwise CompactlySupported

namespace PaperLib.MeasureTheory.DiagonalIndentation

/-! ### 1. Bochner integration for Radon lifts and quotient `D'`-sequences -/

private lemma tsum_mul_eq_tsum_mul_out_local {G : Type*} [CommGroup G] {H : Subgroup G}
    {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (f : G → M) {x : G} {q : G ⧸ H} (hx : (QuotientGroup.mk x : G ⧸ H) = q) :
    (∑' h : H, f ((h : G) * x)) = ∑' h : H, f ((h : G) * q.out) := by
  have hq : (QuotientGroup.mk q.out : G ⧸ H) = q := QuotientGroup.out_eq' q
  have hrel : x⁻¹ * q.out ∈ H := QuotientGroup.eq.mp (hx.trans hq.symm)
  let h₀ : H := ⟨x⁻¹ * q.out, hrel⟩
  have heq : ∀ h : H, (h : G) * x = ((h * h₀⁻¹ : H) : G) * q.out := fun h ↦ by
    change (h : G) * x = (h : G) * (x⁻¹ * q.out)⁻¹ * q.out
    rw [mul_inv_rev, inv_inv, mul_assoc, mul_assoc, mul_comm x q.out, inv_mul_cancel_left]
  simp_rw [heq]
  exact (Equiv.mulRight h₀⁻¹).tsum_eq (fun k : H ↦ f ((k : G) * q.out))

section RadonLiftBochner

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [DiscreteTopology H]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]

private lemma ae_coset_eq_of_ae_eq_radonLift (lam : Measure (G ⧸ H)) {α : Type*}
    {f₁ f₂ : G → α} (h : f₁ =ᵐ[radonLift H lam] f₂) :
    ∀ᵐ q : G ⧸ H ∂lam, ∀ h₀ : H, f₁ ((h₀ : G) * q.out) = f₂ ((h₀ : G) * q.out) := by
  have : Countable H := H.countable_of_discreteTopology
  obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_null⟩ :=
    exists_measurable_superset_of_null (h : radonLift H lam {x : G | f₁ x ≠ f₂ x} = 0)
  rw [radonLift_apply H lam hN₀_meas] at hN₀_null
  have hae : ∀ᵐ q : G ⧸ H ∂lam,
      (∑' h₀ : H, N₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((h₀ : G) * q.out)) = 0 :=
    (lintegral_eq_zero_iff (measurable_tsum_mul_out_ennreal H
      (measurable_const.indicator hN₀_meas))).mp hN₀_null
  filter_upwards [hae] with q hq h₀
  by_contra hne
  have hle : (1 : ℝ≥0∞) ≤ ∑' k : H, N₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((k : G) * q.out) :=
    (indicator_of_mem (hN₀_sub hne) _).symm.trans_le
      (le_tsum (fun k : H ↦ N₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((k : G) * q.out)) h₀)
  rw [hq] at hle
  exact one_ne_zero (nonpos_iff_eq_zero.mp hle)

private lemma aestronglyMeasurable_tsum_mul_out_radonLift (lam : Measure (G ⧸ H))
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : G → E} (hf : AEStronglyMeasurable f (radonLift H lam)) :
    AEStronglyMeasurable (fun q : G ⧸ H ↦ ∑' h : H, f ((h : G) * q.out)) lam := by
  refine ⟨fun q : G ⧸ H ↦ ∑' h : H, hf.mk f ((h : G) * q.out),
    stronglyMeasurable_tsum_mul_out H hf.stronglyMeasurable_mk, ?_⟩
  filter_upwards [ae_coset_eq_of_ae_eq_radonLift H lam hf.ae_eq_mk] with q hq
  exact tsum_congr hq

private lemma lintegral_enorm_tsum_mul_out_le_radonLift (lam : Measure (G ⧸ H))
    {E : Type*} [NormedAddCommGroup E] {f₀ : G → E} {f : G → E}
    (hf_ae : f =ᵐ[radonLift H lam] f₀)
    (hae_sum : ∀ᵐ q : G ⧸ H ∂lam, Summable fun h : H ↦ ‖f ((h : G) * q.out)‖) :
    (fun q : G ⧸ H ↦ ‖∑' h : H, ‖f ((h : G) * q.out)‖‖ₑ) =ᵐ[lam]
      fun q : G ⧸ H ↦ ∑' h : H, ‖f₀ ((h : G) * q.out)‖ₑ := by
  filter_upwards [hae_sum, ae_coset_eq_of_ae_eq_radonLift H lam hf_ae] with q hq_sum hq_eq
  have hnonneg : 0 ≤ ∑' h : H, ‖f ((h : G) * q.out)‖ := tsum_nonneg fun _ ↦ norm_nonneg _
  rw [Real.eNorm_eq_ofReal hnonneg,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hq_sum]
  exact tsum_congr fun h ↦ by rw [hq_eq h, ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]

/-- Characterization of Bochner integrability with respect to `radonLift H lam`: `f : G → E` is
`radonLift H lam`-integrable if and only if it is `radonLift H lam`-a.e. strongly measurable,
`Summable (fun h : H ↦ ‖f ((h : G) * q.out)‖)` for `lam`-a.e. `q`, and
`q ↦ ∑' h : H, ‖f ((h : G) * q.out)‖` is `lam`-integrable. -/
theorem radonLift_integrable_iff (lam : Measure (G ⧸ H))
    {E : Type*} [NormedAddCommGroup E] {f : G → E} :
    Integrable f (radonLift H lam) ↔
      AEStronglyMeasurable f (radonLift H lam) ∧
      (∀ᵐ q : G ⧸ H ∂lam, Summable fun h : H ↦ ‖f ((h : G) * q.out)‖) ∧
      Integrable (fun q : G ⧸ H ↦ ∑' h : H, ‖f ((h : G) * q.out)‖) lam := by
  have : Countable H := H.countable_of_discreteTopology
  constructor
  · intro hf
    let f₀ : G → E := hf.aestronglyMeasurable.mk f
    let fn : G → ℝ≥0∞ := fun x ↦ ‖f₀ x‖ₑ
    have hfn_meas : Measurable fn := hf.aestronglyMeasurable.stronglyMeasurable_mk.eNorm
    have hlint : ∫⁻ q : G ⧸ H, (∑' h : H, fn ((h : G) * q.out)) ∂lam < ∞ := by
      rw [← radonLift_lintegral H lam hfn_meas,
        lintegral_congr_ae (hf.aestronglyMeasurable.ae_eq_mk.symm.mono fun x hx ↦
          congrArg (‖·‖ₑ) hx)]
      exact hf.hasFiniteIntegral
    have hae_fin : ∀ᵐ q : G ⧸ H ∂lam, (∑' h : H, fn ((h : G) * q.out)) < ∞ :=
      ae_lt_top (measurable_tsum_mul_out_ennreal H hfn_meas) hlint.ne
    have hae_sum : ∀ᵐ q : G ⧸ H ∂lam, Summable fun h : H ↦ ‖f ((h : G) * q.out)‖ := by
      filter_upwards [hae_fin, ae_coset_eq_of_ae_eq_radonLift H lam
        hf.aestronglyMeasurable.ae_eq_mk] with q hq_fin hq_eq
      have hsum_nn : Summable fun h : H ↦ ‖f₀ ((h : G) * q.out)‖₊ :=
        ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [fn, eNorm_eq_nnNorm] using hq_fin.ne)
      exact (NNReal.summable_coe.mpr hsum_nn).congr fun h ↦ by
        change (‖f₀ ((h : G) * q.out)‖ : ℝ) = ‖f ((h : G) * q.out)‖; rw [hq_eq h]
    refine ⟨hf.aestronglyMeasurable, hae_sum,
      aestronglyMeasurable_tsum_mul_out_radonLift H lam hf.norm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm,
      lintegral_congr_ae (lintegral_enorm_tsum_mul_out_le_radonLift H lam
        hf.aestronglyMeasurable.ae_eq_mk hae_sum)]
    exact hlint
  · rintro ⟨hf_meas, hae_sum, hf_int⟩
    refine ⟨hf_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm,
      lintegral_congr_ae (hf_meas.ae_eq_mk.mono fun x hx ↦ congrArg (‖·‖ₑ) hx),
      radonLift_lintegral H lam hf_meas.stronglyMeasurable_mk.eNorm,
      ← lintegral_congr_ae (lintegral_enorm_tsum_mul_out_le_radonLift H lam hf_meas.ae_eq_mk
        hae_sum)]
    exact hf_int.hasFiniteIntegral

/-- **Bochner integration formula for `radonLift H lam`**: for any `radonLift H lam`-integrable
`f : G → E`, `∫ x, f x ∂(radonLift H lam) = ∫ q, (∑' h : H, f ((h : G) * q.out)) ∂lam`. -/
theorem radonLift_integral (lam : Measure (G ⧸ H))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : G → E} (hf : Integrable f (radonLift H lam)) :
    ∫ x, f x ∂(radonLift H lam) = ∫ q : G ⧸ H, (∑' h : H, f ((h : G) * q.out)) ∂lam := by
  by_cases hE : CompleteSpace E; swap
  · simp only [integral_of_not_completeSpace hE]
  have : Countable H := H.countable_of_discreteTopology
  -- Step 1: Choose a Borel measurable section `s` and decompose `radonLift H lam` as `∑ μs h`.
  let s := (exists_measurable_section_quotientGroup H).choose
  have hs_meas : Measurable s := (exists_measurable_section_quotientGroup H).choose_spec.1
  have hs_sec : ∀ q : G ⧸ H, (QuotientGroup.mk (s q) : G ⧸ H) = q :=
    (exists_measurable_section_quotientGroup H).choose_spec.2
  let μs : H → Measure G := fun h ↦ lam.map ((fun x : G ↦ (h : G) * x) ∘ s)
  have hle_sum : ∀ h : H, μs h ≤ radonLift H lam := fun h ↦ by
    rw [radonLift_def]
    exact Measure.le_sum μs h
  have hsum_int : ∫ x, f x ∂(radonLift H lam) = ∑' h : H, ∫ x, f x ∂(μs h) := by
    have hf' : Integrable f (Measure.sum μs) := by rwa [← radonLift_def]
    rw [radonLift_def]
    exact integral_sum_measure hf'
  have hterm : ∀ h : H, ∫ x, f x ∂(μs h) = ∫ q : G ⧸ H, f ((h : G) * s q) ∂lam := fun h ↦
    integral_map ((measurable_const_mul (h : G)).comp hs_meas).aemeasurable
      (hf.mono_measure (hle_sum h)).aestronglyMeasurable
  -- Step 2: Verify the Fubini condition `∑' h, ∫⁻ q, ‖f (h * s q)‖ₑ < ⊤` and swap sum/integral.
  have hae_comp : ∀ h : H, AEStronglyMeasurable (fun q : G ⧸ H ↦ f ((h : G) * s q)) lam :=
    fun h ↦ (hf.mono_measure (hle_sum h)).aestronglyMeasurable.comp_quasiMeasurePreserving
      ⟨((measurable_const_mul (h : G)).comp hs_meas).aemeasurable,
        Measure.AbsolutelyContinuous.rfl⟩
  have htsum_lt : (∑' h : H, ∫⁻ q : G ⧸ H, ‖f ((h : G) * s q)‖ₑ ∂lam) ≠ ⊤ := by
    let fn : G → ℝ≥0∞ := fun x ↦ ‖hf.aestronglyMeasurable.mk f x‖ₑ
    have hfn_meas : Measurable fn := hf.aestronglyMeasurable.stronglyMeasurable_mk.eNorm
    have hcongr_l : (∑' h : H, ∫⁻ q : G ⧸ H, ‖f ((h : G) * s q)‖ₑ ∂lam) =
        ∑' h : H, ∫⁻ q : G ⧸ H, fn ((h : G) * s q) ∂lam := by
      refine tsum_congr fun h ↦ lintegral_congr_ae ?_
      have hae_h : f =ᵐ[μs h] hf.aestronglyMeasurable.mk f :=
        hf.aestronglyMeasurable.ae_eq_mk.filter_mono (ae_mono (hle_sum h))
      exact (ae_of_ae_map (((measurable_const_mul (h : G)).comp hs_meas).aemeasurable) hae_h).mono
        fun q hq ↦ congrArg (‖·‖ₑ) hq
    have hle : (∑' h : H, ∫⁻ q : G ⧸ H, ‖f ((h : G) * s q)‖ₑ ∂lam) ≤
        ∫⁻ x, ‖f x‖ₑ ∂(radonLift H lam) := by
      rw [hcongr_l]
      have hmap_eq : ∀ h : H, ∫⁻ q : G ⧸ H, fn ((h : G) * s q) ∂lam = ∫⁻ x, fn x ∂(μs h) :=
        fun h ↦ (lintegral_map hfn_meas ((measurable_const_mul (h : G)).comp hs_meas)).symm
      simp_rw [hmap_eq]
      rw [← lintegral_sum_measure fn μs, ← radonLift_def]
      exact (lintegral_congr_ae (hf.aestronglyMeasurable.ae_eq_mk.symm.mono fun x hx ↦
        congrArg (‖·‖ₑ) hx)).le
    exact (lt_of_le_of_lt hle hf.hasFiniteIntegral).ne
  -- Step 3: Re-index each coset sum from `s q` to `q.out`.
  rw [hsum_int]
  simp_rw [hterm]
  rw [(integral_tsum hae_comp htsum_lt).symm]
  exact integral_congr_ae (Eventually.of_forall fun q ↦
    tsum_mul_eq_tsum_mul_out_local f (hs_sec q))

end RadonLiftBochner

/-! ### 2. Diagonal indentation kernel properties -/

section DiagIndentationKernel

namespace IsIndentation

/-- Continuity of the tensor function `(x, y) ↦ u₀ x * u₀ y` on `G × G` for an `H`-indentation
`u₀`. -/
theorem continuous_tensor {G : Type*} [Group G] [TopologicalSpace G]
    {H : Subgroup G} {u₀ : G → ℝ} (hu₀ : IsIndentation H u₀) :
    Continuous (fun p : G × G ↦ u₀ p.1 * u₀ p.2) :=
  (hu₀.continuous.comp continuous_fst).mul (hu₀.continuous.comp continuous_snd)

/-- Pointwise convergence of the series defining `diagIndentation H u₀` everywhere on `G × G`. -/
theorem hasSum_diagIndentation {G : Type*} [Group G] [TopologicalSpace G]
    {H : Subgroup G} {u₀ : G → ℝ} (hu₀ : IsIndentation H u₀) (p : G × G) :
    HasSum (fun h : H ↦ u₀ ((h : G)⁻¹ * p.1) * u₀ ((h : G)⁻¹ * p.2))
      (diagIndentation H u₀ p) := by
  rw [diagIndentation_def]
  exact (hu₀.summable_diagIndentation p).hasSum

end IsIndentation

/-- Diagonal `H`-invariance of `diagIndentation` under the diagonal `SMul H (G × G)` action. -/
theorem diagIndentation_smul {G : Type*} [Group G] (H : Subgroup G) (u₀ : G → ℝ)
    (h : H) (p : G × G) :
    diagIndentation H u₀ (h • p) = diagIndentation H u₀ p :=
  diagIndentation_mul_left H u₀ h p.1 p.2

namespace IsIndentation

/-- Summary of the properties of the diagonal indentation kernel `diagIndentation H u₀` for any
`H`-indentation `u₀` on a second-countable topological group `G` and discrete subgroup `H` with
normalized counting Haar measure `μH {1} = 1`.

For individual components, prefer the atomic lemmas `IsIndentation.continuous_tensor`,
`IsIndentation.integrable_diagIndentation_haar`,
`IsIndentation.integral_diagIndentation_haar_eq`, `IsIndentation.continuous_diagIndentation`,
`IsIndentation.diagIndentation_nonneg`, and `diagIndentation_smul`. -/
theorem diagIndentation_prop {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G]
    {H : Subgroup G} [DiscreteTopology H] [MeasurableSpace H] [BorelSpace H]
    (μH : Measure H) [IsHaarMeasure μH] (hμH : μH {(1 : H)} = 1)
    {u₀ : G → ℝ} (hu₀ : IsIndentation H u₀) :
    Continuous (fun p : G × G ↦ u₀ p.1 * u₀ p.2) ∧
      (∀ p : G × G, Integrable (fun h : H ↦ u₀ ((h : G)⁻¹ * p.1) * u₀ ((h : G)⁻¹ * p.2)) μH) ∧
      (∀ p : G × G,
        ∫ h : H, u₀ ((h : G)⁻¹ * p.1) * u₀ ((h : G)⁻¹ * p.2) ∂μH = diagIndentation H u₀ p) ∧
      Continuous (diagIndentation H u₀) ∧
      (∀ p : G × G, 0 ≤ diagIndentation H u₀ p) ∧
      (∀ (h : H) (p : G × G), diagIndentation H u₀ (h • p) = diagIndentation H u₀ p) := by
  have : Countable H := H.countable_of_discreteTopology
  refine ⟨IsIndentation.continuous_tensor hu₀,
    fun p ↦ hu₀.integrable_diagIndentation_haar μH hμH p.1 p.2,
    fun p ↦ hu₀.integral_diagIndentation_haar_eq μH hμH p.1 p.2,
    hu₀.continuous_diagIndentation,
    hu₀.diagIndentation_nonneg,
    diagIndentation_smul H u₀⟩

end IsIndentation

end DiagIndentationKernel

/-! ### 3. Diagonal measurability, absolute convergence, and shearing identities -/

section DiagonalShearing

private lemma isHaarMeasure_of_quotientMeasureEqMeasurePreimage
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {H : Subgroup G} [DiscreteTopology H] [MeasurableSpace G] [BorelSpace G]
    [BorelSpace (G ⧸ H)] (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG) :
    IsHaarMeasure μGH := by
  rw [((isFundamentalDomain_op_of_commGroup hD).projection_respects_measure μGH).trans
    (fundDomainQuotientHaar_def μG D).symm]
  exact isHaarMeasure_fundDomainQuotientHaar μG hD

private lemma sigmaFinite_haar_discrete_one {G : Type*} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] {H : Subgroup G} [DiscreteTopology H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [IsHaarMeasure μH]
    (hμH : μH {(1 : H)} = 1) : SigmaFinite μH := by
  have : Countable H := H.countable_of_discreteTopology
  rw [haarMeasure_eq_count_of_singleton_one μH hμH]
  infer_instance

private lemma measurePreserving_quotientGroup_mk_restrict
    {G : Type*} [CommGroup G] [MeasurableSpace G] {H : Subgroup G}
    (μG : Measure G) (μGH : Measure (G ⧸ H)) [QuotientMeasureEqMeasurePreimage μG μGH]
    {D : Set G} (hD : IsFundamentalDomain H D μG) :
    MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μGH :=
  ⟨QuotientGroup.measurable_coe,
    ((isFundamentalDomain_op_of_commGroup hD).projection_respects_measure μGH).symm⟩

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {H : Subgroup G} [DiscreteTopology H]
  [MeasurableSpace G] [BorelSpace G] [BorelSpace (G ⧸ H)]

namespace IsOpenDPrimeSequence

/-- When `μGH`-almost every diagonal point `(q, q)` is `D'`-regular for a locally integrable
quotient kernel `u`, the diagonal restriction `q ↦ uSmooth (q, q)` of the smoothening is
`μGH`-a.e. strongly measurable and equals the pointwise limit of `dPrimeAverage` `μGH`-a.e. -/
theorem aestronglyMeasurable_diag_smoothening
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {U : ℕ → Set G} (hU : IsOpenDPrimeSequence μG U) (hUD : ∀ k, U k ⊆ D)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : (G ⧸ H) × (G ⧸ H) → E} (hu : LocallyIntegrable u (μGH.prod μGH))
    (hreg : ∀ᵐ q : G ⧸ H ∂μGH,
      IsDPrimeRegularPoint (μGH.prod μGH)
        (fun k ↦ ((QuotientGroup.mk : G → G ⧸ H) '' U k) ×ˢ
          ((QuotientGroup.mk : G → G ⧸ H) '' U k)) u (q, q)) :
    let W := fun k ↦ ((QuotientGroup.mk : G → G ⧸ H) '' U k) ×ˢ
      ((QuotientGroup.mk : G → G ⧸ H) '' U k)
    let uSmooth := smoothening (μGH.prod μGH) W u
    AEStronglyMeasurable (fun q : G ⧸ H ↦ uSmooth (q, q)) μGH ∧
      ∀ᵐ q : G ⧸ H ∂μGH,
        Tendsto (fun k ↦ dPrimeAverage (μGH.prod μGH) W u k (q, q)) atTop (𝓝 (uSmooth (q, q))) := by
  have : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  have : IsHaarMeasure μGH := isHaarMeasure_of_quotientMeasureEqMeasurePreimage μG μGH hD
  have : BorelSpace ((G ⧸ H) × (G ⧸ H)) := Prod.borelSpace
  have hW := hU.quotient_prod_self μGH hD hUD
  refine ⟨hW.aestronglyMeasurable_smoothening_comp hu (measurable_id.prodMk measurable_id) hreg, ?_⟩
  filter_upwards [hreg] with q hq
  exact hq.tendsto_dPrimeAverage hW

end IsOpenDPrimeSequence

namespace IsIndentation

omit [T2Space G] in
/-- Measurability of the pullback `x ↦ v (π x, π x)` and the left/right sheared indentation lifts
`(x, h) ↦ Ψ^Δ_{u₀}(v)(h⁻¹ * x, x)` and `(x, h) ↦ Ψ^Δ_{u₀}(v)(x, h⁻¹ * x)` on `G × H` and
`H × G` for any `μGH`-a.e. strongly measurable diagonal function `q ↦ v (q, q)`. -/
theorem aestronglyMeasurable_sheared_lift
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    (μH : Measure H) [IsHaarMeasure μH] (hμH : μH {(1 : H)} = 1)
    {u₀ : G → ℝ} (hu₀ : IsIndentation H u₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : (G ⧸ H) × (G ⧸ H) → E}
    (hv : AEStronglyMeasurable (fun q : G ⧸ H ↦ v (q, q)) μGH) :
    AEStronglyMeasurable (fun x : G ↦ v (QuotientGroup.mk x, QuotientGroup.mk x)) μG ∧
      AEStronglyMeasurable
        (fun p : G × H ↦ diagIndentationLift H u₀ v ((p.2 : G)⁻¹ * p.1, p.1)) (μG.prod μH) ∧
      AEStronglyMeasurable
        (fun p : H × G ↦ diagIndentationLift H u₀ v ((p.1 : G)⁻¹ * p.2, p.2)) (μH.prod μG) ∧
      AEStronglyMeasurable
        (fun p : G × H ↦ diagIndentationLift H u₀ v (p.1, (p.2 : G)⁻¹ * p.1)) (μG.prod μH) ∧
      AEStronglyMeasurable
        (fun p : H × G ↦ diagIndentationLift H u₀ v (p.2, (p.1 : G)⁻¹ * p.2)) (μH.prod μG) := by
  have : SigmaFinite μG := inferInstance
  have : SigmaFinite μH := sigmaFinite_haar_discrete_one μH hμH
  have hvG : AEStronglyMeasurable (fun x : G ↦ v (QuotientGroup.mk x, QuotientGroup.mk x)) μG :=
    hv.comp_quasiMeasurePreserving (quasiMeasurePreserving_quotientGroup_mk μG μGH hD)
  have hvGH := hvG.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst (ν := μH))
  have hvHG := hvG.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd (μ := μH))
  have hcl : Continuous fun p : G × H ↦ ((p.2 : G)⁻¹ * p.1, p.1) :=
    ((continuous_subtype_val.comp continuous_snd).inv.mul continuous_fst).prodMk continuous_fst
  have hcr : Continuous fun p : G × H ↦ (p.1, (p.2 : G)⁻¹ * p.1) :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).inv.mul continuous_fst)
  have hcl' : Continuous fun p : H × G ↦ ((p.1 : G)⁻¹ * p.2, p.2) :=
    ((continuous_subtype_val.comp continuous_fst).inv.mul continuous_snd).prodMk continuous_snd
  have hcr' : Continuous fun p : H × G ↦ (p.2, (p.1 : G)⁻¹ * p.2) :=
    continuous_snd.prodMk ((continuous_subtype_val.comp continuous_fst).inv.mul continuous_snd)
  refine ⟨hvG, ?_, ?_, ?_, ?_⟩
  · simp_rw [diagIndentationLift_mul_left_first]
    exact (hu₀.continuous_diagIndentation.comp hcl).aestronglyMeasurable.smul hvGH
  · simp_rw [diagIndentationLift_mul_left_first]
    exact (hu₀.continuous_diagIndentation.comp hcl').aestronglyMeasurable.smul hvHG
  · simp_rw [diagIndentationLift_mul_left_second]
    exact (hu₀.continuous_diagIndentation.comp hcr).aestronglyMeasurable.smul hvGH
  · simp_rw [diagIndentationLift_mul_left_second]
    exact (hu₀.continuous_diagIndentation.comp hcr').aestronglyMeasurable.smul hvHG

end IsIndentation

omit [BorelSpace (G ⧸ H)] in
/-- Helper: joint `(μG.restrict D).prod μH`-integrability of a sheared scalar weight
`w : G × H → ℝ` with `∫ h, w (x, h) ∂μH = 1` times `g (π x)`. -/
private lemma integrable_sheared_weight_prod_aux
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    (μH : Measure H) [IsHaarMeasure μH] (hμH : μH {(1 : H)} = 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : G × H → ℝ} (hw_cont : Continuous w) (hw_nonneg : ∀ p, 0 ≤ w p)
    (hw_sum : ∀ x : G, HasSum (fun h : H ↦ w (x, h)) 1)
    {g : G ⧸ H → E} (hg : Integrable g μGH) :
    Integrable (fun p : G × H ↦ w p • g (QuotientGroup.mk p.1)) ((μG.restrict D).prod μH) := by
  have : Countable H := H.countable_of_discreteTopology
  have : SigmaFinite μG := inferInstance
  have : SigmaFinite μH := sigmaFinite_haar_discrete_one μH hμH
  -- Step 1: Establish joint `AEStronglyMeasurable` via the projection `D × H → G ⧸ H`.
  have hmp : MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict D) μGH :=
    measurePreserving_quotientGroup_mk_restrict μG μGH hD
  have hqmp : QuasiMeasurePreserving (fun p : G × H ↦ (QuotientGroup.mk p.1 : G ⧸ H))
      ((μG.restrict D).prod μH) μGH :=
    hmp.quasiMeasurePreserving.comp Measure.quasiMeasurePreserving_fst
  refine ⟨hw_cont.aestronglyMeasurable.smul
    (hg.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp), ?_⟩
  -- Step 2: Bound the joint `eNorm` integral via Tonelli on `(μG.restrict D).prod μH`.
  rw [hasFiniteIntegral_iff_eNorm]
  let g₀ : G ⧸ H → E := hg.aestronglyMeasurable.mk g
  have hg₀_enorm : Measurable fun q : G ⧸ H ↦ ‖g₀ q‖ₑ :=
    hg.aestronglyMeasurable.stronglyMeasurable_mk.eNorm
  have hae_g := hqmp.ae_eq_comp hg.aestronglyMeasurable.ae_eq_mk
  have hF_meas : Measurable fun p : G × H ↦
      ENNReal.ofReal (w p) * ‖g₀ (QuotientGroup.mk p.1)‖ₑ :=
    hw_cont.measurable.ennreal_ofReal.mul
      (hg₀_enorm.comp (QuotientGroup.measurable_coe.comp measurable_fst))
  have hcongr_l : ∫⁻ p : G × H, ‖w p • g (QuotientGroup.mk p.1)‖ₑ ∂((μG.restrict D).prod μH) =
      ∫⁻ p : G × H, ENNReal.ofReal (w p) * ‖g₀ (QuotientGroup.mk p.1)‖ₑ
        ∂((μG.restrict D).prod μH) :=
    lintegral_congr_ae (hae_g.mono fun p hp ↦ by
      have hp' : g (QuotientGroup.mk p.1) = g₀ (QuotientGroup.mk p.1) := hp
      dsimp only
      rw [hp', eNorm_smul, Real.eNorm_eq_ofReal (hw_nonneg p)])
  rw [hcongr_l, lintegral_prod _ hF_meas.aemeasurable]
  have hinner : ∀ x : G,
      ∫⁻ h : H, ENNReal.ofReal (w (x, h)) * ‖g₀ (QuotientGroup.mk x)‖ₑ ∂μH =
        ‖g₀ (QuotientGroup.mk x)‖ₑ := fun x ↦ by
    have hw_meas : Measurable fun h : H ↦ ENNReal.ofReal (w (x, h)) :=
      (hw_cont.comp (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
    rw [lintegral_mul_const _ hw_meas,
      haarMeasure_eq_count_of_singleton_one μH hμH, lintegral_count,
      ← ENNReal.ofReal_tsum_of_nonneg (fun h ↦ hw_nonneg (x, h)) (hw_sum x).summable,
      (hw_sum x).tsum_eq, ENNReal.ofReal_one, one_mul]
  simp_rw [hinner]
  rw [lintegral_comp_quotientMk_restrict μG μGH hD hg₀_enorm.aemeasurable,
    lintegral_congr_ae (hg.aestronglyMeasurable.ae_eq_mk.symm.mono fun q hq ↦
      congrArg (‖·‖ₑ) hq)]
  exact hasFiniteIntegral_iff_eNorm.mp hg.hasFiniteIntegral

namespace IsIndentation

omit [BorelSpace (G ⧸ H)] in
/-- Joint integrability of the left-sheared diagonal lift `(x, h) ↦ Ψ^Δ_{u₀}(v)(h⁻¹ * x, x)`
with respect to `(μG.restrict D).prod μH`. -/
theorem integrable_diagIndentationLift_sheared_left_prod
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    (μH : Measure H) [IsHaarMeasure μH] (hμH : μH {(1 : H)} = 1)
    {u₀ : G → ℝ} (hu₀ : IsIndentation H u₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : (G ⧸ H) × (G ⧸ H) → E} (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μGH) :
    Integrable (fun p : G × H ↦ diagIndentationLift H u₀ v ((p.2 : G)⁻¹ * p.1, p.1))
      ((μG.restrict D).prod μH) := by
  have hcont : Continuous fun p : G × H ↦ diagIndentation H u₀ ((p.2 : G)⁻¹ * p.1, p.1) :=
    hu₀.continuous_diagIndentation.comp
      (((continuous_subtype_val.comp continuous_snd).inv.mul continuous_fst).prodMk continuous_fst)
  simp_rw [diagIndentationLift_mul_left_first]
  exact integrable_sheared_weight_prod_aux μG μGH hD μH hμH hcont
    (fun p ↦ hu₀.diagIndentation_nonneg _) hu₀.hasSum_diagIndentation_left hv

omit [BorelSpace (G ⧸ H)] in
/-- Joint integrability of the left-sheared diagonal lift `(h, x) ↦ Ψ^Δ_{u₀}(v)(h⁻¹ * x, x)`
with respect to `μH.prod (μG.restrict D)`. -/
theorem integrable_diagIndentationLift_sheared_left_prod_symm
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    (μH : Measure H) [IsHaarMeasure μH] (hμH : μH {(1 : H)} = 1)
    {u₀ : G → ℝ} (hu₀ : IsIndentation H u₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : (G ⧸ H) × (G ⧸ H) → E} (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μGH) :
    Integrable (fun p : H × G ↦ diagIndentationLift H u₀ v ((p.1 : G)⁻¹ * p.2, p.2))
      (μH.prod (μG.restrict D)) := by
  have : SigmaFinite μG := inferInstance
  have : SigmaFinite μH := sigmaFinite_haar_discrete_one μH hμH
  exact (IsIndentation.integrable_diagIndentationLift_sheared_left_prod
    μG μGH hD μH hμH hu₀ hv).swap

omit [BorelSpace (G ⧸ H)] in
/-- Joint integrability of the right-sheared diagonal lift `(x, h) ↦ Ψ^Δ_{u₀}(v)(x, h⁻¹ * x)`
with respect to `(μG.restrict D).prod μH`. -/
theorem integrable_diagIndentationLift_sheared_right_prod
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    (μH : Measure H) [IsHaarMeasure μH] (hμH : μH {(1 : H)} = 1)
    {u₀ : G → ℝ} (hu₀ : IsIndentation H u₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : (G ⧸ H) × (G ⧸ H) → E} (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μGH) :
    Integrable (fun p : G × H ↦ diagIndentationLift H u₀ v (p.1, (p.2 : G)⁻¹ * p.1))
      ((μG.restrict D).prod μH) := by
  have hcont : Continuous fun p : G × H ↦ diagIndentation H u₀ (p.1, (p.2 : G)⁻¹ * p.1) :=
    hu₀.continuous_diagIndentation.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).inv.mul continuous_fst))
  simp_rw [diagIndentationLift_mul_left_second]
  exact integrable_sheared_weight_prod_aux μG μGH hD μH hμH hcont
    (fun p ↦ hu₀.diagIndentation_nonneg _) hu₀.hasSum_diagIndentation_right hv

omit [BorelSpace (G ⧸ H)] in
/-- Joint integrability of the right-sheared diagonal lift `(h, x) ↦ Ψ^Δ_{u₀}(v)(x, h⁻¹ * x)`
with respect to `μH.prod (μG.restrict D)`. -/
theorem integrable_diagIndentationLift_sheared_right_prod_symm
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    (μH : Measure H) [IsHaarMeasure μH] (hμH : μH {(1 : H)} = 1)
    {u₀ : G → ℝ} (hu₀ : IsIndentation H u₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : (G ⧸ H) × (G ⧸ H) → E} (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μGH) :
    Integrable (fun p : H × G ↦ diagIndentationLift H u₀ v (p.2, (p.1 : G)⁻¹ * p.2))
      (μH.prod (μG.restrict D)) := by
  have : SigmaFinite μG := inferInstance
  have : SigmaFinite μH := sigmaFinite_haar_discrete_one μH hμH
  exact (IsIndentation.integrable_diagIndentationLift_sheared_right_prod
    μG μGH hD μH hμH hu₀ hv).swap

end IsIndentation

omit [T2Space G] [BorelSpace (G ⧸ H)] in
private lemma abs_convergent_of_integrable_prod_haar_one
    (μG : Measure G) [IsHaarMeasure μG] (D : Set G) (μH : Measure H) [IsHaarMeasure μH]
    (hμH : μH {(1 : H)} = 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : G × H → E} (hF : Integrable F ((μG.restrict D).prod μH))
    (hx_int : ∀ x : G, Integrable (fun h : H ↦ F (x, h)) μH) :
    (∀ x : G, Integrable (fun h : H ↦ F (x, h)) μH) ∧
      Integrable (fun x : G ↦ ∫ h : H, ‖F (x, h)‖ ∂μH) (μG.restrict D) ∧
      Integrable (fun x : G ↦ ∫ h : H, F (x, h) ∂μH) (μG.restrict D) ∧
      (∀ h : H, IntegrableOn (fun x : G ↦ F (x, h)) D μG) ∧
      Integrable (fun h : H ↦ ∫ x in D, ‖F (x, h)‖ ∂μG) μH ∧
      Integrable (fun h : H ↦ ∫ x in D, F (x, h) ∂μG) μH := by
  have : Countable H := H.countable_of_discreteTopology
  have : SigmaFinite μG := inferInstance
  have : SigmaFinite μH := sigmaFinite_haar_discrete_one μH hμH
  have hh_int : ∀ h : H, IntegrableOn (fun x : G ↦ F (x, h)) D μG := by
    have hae := hF.prod_left_ae
    rw [haarMeasure_eq_count_of_singleton_one μH hμH, ae_count_iff] at hae
    exact hae
  exact ⟨hx_int, hF.norm.integral_prod_left, hF.integral_prod_left, hh_int,
    hF.norm.integral_prod_right, hF.integral_prod_right⟩

namespace IsIndentation

omit [BorelSpace (G ⧸ H)] in
/-- Iterated absolute convergence for the left-sheared diagonal lift
`Ψ^Δ_{u₀}(v)(h⁻¹ * x, x)` over `D` and `H`. -/
theorem abs_convergent_diagIndentationLift_sheared_left
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    (μH : Measure H) [IsHaarMeasure μH] (hμH : μH {(1 : H)} = 1)
    {u₀ : G → ℝ} (hu₀ : IsIndentation H u₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : (G ⧸ H) × (G ⧸ H) → E} (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μGH) :
    (∀ x : G, Integrable (fun h : H ↦ diagIndentationLift H u₀ v ((h : G)⁻¹ * x, x)) μH) ∧
      Integrable (fun x : G ↦ ∫ h : H, ‖diagIndentationLift H u₀ v ((h : G)⁻¹ * x, x)‖ ∂μH)
        (μG.restrict D) ∧
      Integrable (fun x : G ↦ ∫ h : H, diagIndentationLift H u₀ v ((h : G)⁻¹ * x, x) ∂μH)
        (μG.restrict D) ∧
      (∀ h : H,
        IntegrableOn (fun x : G ↦ diagIndentationLift H u₀ v ((h : G)⁻¹ * x, x)) D μG) ∧
      Integrable
        (fun h : H ↦ ∫ x in D, ‖diagIndentationLift H u₀ v ((h : G)⁻¹ * x, x)‖ ∂μG) μH ∧
      Integrable
        (fun h : H ↦ ∫ x in D, diagIndentationLift H u₀ v ((h : G)⁻¹ * x, x) ∂μG) μH :=
  abs_convergent_of_integrable_prod_haar_one μG D μH hμH
    (IsIndentation.integrable_diagIndentationLift_sheared_left_prod
      μG μGH hD μH hμH hu₀ hv) fun x ↦ by
      have : Countable H := H.countable_of_discreteTopology
      simp_rw [diagIndentationLift_mul_left_first]
      exact (hu₀.integrable_diagIndentation_left_haar μH hμH x).smul_const _

omit [BorelSpace (G ⧸ H)] in
/-- Iterated absolute convergence for the right-sheared diagonal lift
`Ψ^Δ_{u₀}(v)(x, h⁻¹ * x)` over `D` and `H`. -/
theorem abs_convergent_diagIndentationLift_sheared_right
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    (μH : Measure H) [IsHaarMeasure μH] (hμH : μH {(1 : H)} = 1)
    {u₀ : G → ℝ} (hu₀ : IsIndentation H u₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : (G ⧸ H) × (G ⧸ H) → E} (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μGH) :
    (∀ x : G, Integrable (fun h : H ↦ diagIndentationLift H u₀ v (x, (h : G)⁻¹ * x)) μH) ∧
      Integrable (fun x : G ↦ ∫ h : H, ‖diagIndentationLift H u₀ v (x, (h : G)⁻¹ * x)‖ ∂μH)
        (μG.restrict D) ∧
      Integrable (fun x : G ↦ ∫ h : H, diagIndentationLift H u₀ v (x, (h : G)⁻¹ * x) ∂μH)
        (μG.restrict D) ∧
      (∀ h : H,
        IntegrableOn (fun x : G ↦ diagIndentationLift H u₀ v (x, (h : G)⁻¹ * x)) D μG) ∧
      Integrable
        (fun h : H ↦ ∫ x in D, ‖diagIndentationLift H u₀ v (x, (h : G)⁻¹ * x)‖ ∂μG) μH ∧
      Integrable
        (fun h : H ↦ ∫ x in D, diagIndentationLift H u₀ v (x, (h : G)⁻¹ * x) ∂μG) μH :=
  abs_convergent_of_integrable_prod_haar_one μG D μH hμH
    (IsIndentation.integrable_diagIndentationLift_sheared_right_prod
      μG μGH hD μH hμH hu₀ hv) fun x ↦ by
      have : Countable H := H.countable_of_discreteTopology
      simp_rw [diagIndentationLift_mul_left_second]
      exact (hu₀.integrable_diagIndentation_right_haar μH hμH x).smul_const _

/-- Fubini and shearing identities equating `∫ q, v (q, q) ∂μGH` with the iterated integrals
`∫ x in D, ∫ h : H, Ψ^Δ_{u₀}(v)(h⁻¹ * x, x) ∂μH ∂μG` and
`∫ h : H, ∫ x in D, Ψ^Δ_{u₀}(v)(h⁻¹ * x, x) ∂μG ∂μH`. -/
theorem integral_diag_eq_integral_sheared_left
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    (μH : Measure H) [IsHaarMeasure μH] (hμH : μH {(1 : H)} = 1)
    {u₀ : G → ℝ} (hu₀ : IsIndentation H u₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : (G ⧸ H) × (G ⧸ H) → E} (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μGH) :
    (∫ q : G ⧸ H, v (q, q) ∂μGH =
      ∫ x in D, ∫ h : H, diagIndentationLift H u₀ v ((h : G)⁻¹ * x, x) ∂μH ∂μG) ∧
    (∫ x in D, ∫ h : H, diagIndentationLift H u₀ v ((h : G)⁻¹ * x, x) ∂μH ∂μG =
      ∫ h : H, ∫ x in D, diagIndentationLift H u₀ v ((h : G)⁻¹ * x, x) ∂μG ∂μH) := by
  by_cases hE : CompleteSpace E; swap
  · simp only [integral_of_not_completeSpace hE, and_self]
  have : Countable H := H.countable_of_discreteTopology
  have : SigmaFinite μG := inferInstance
  have : SigmaFinite μH := sigmaFinite_haar_discrete_one μH hμH
  have hprod := IsIndentation.integrable_diagIndentationLift_sheared_left_prod
    μG μGH hD μH hμH hu₀ hv
  have hinner : ∀ x : G,
      (∫ h : H, diagIndentationLift H u₀ v ((h : G)⁻¹ * x, x) ∂μH) =
        v (QuotientGroup.mk x, QuotientGroup.mk x) := fun x ↦ by
    simp_rw [diagIndentationLift_mul_left_first]
    rw [integral_smul_const, hu₀.integral_diagIndentation_left_haar_eq_one μH hμH x, one_smul]
  refine ⟨?_, (integral_prod _ hprod).symm.trans (integral_prod_symm _ hprod)⟩
  simp_rw [hinner]
  exact (integral_comp_quotientMk_restrict μG μGH hD fun q ↦ v (q, q)).symm

/-- Fubini and shearing identities equating `∫ q, v (q, q) ∂μGH` with the iterated integrals
`∫ h : H, ∫ x in D, Ψ^Δ_{u₀}(v)(x, h⁻¹ * x) ∂μG ∂μH` and
`∫ x in D, ∫ h : H, Ψ^Δ_{u₀}(v)(x, h⁻¹ * x) ∂μH ∂μG`. -/
theorem integral_diag_eq_integral_sheared_right
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    (μH : Measure H) [IsHaarMeasure μH] (hμH : μH {(1 : H)} = 1)
    {u₀ : G → ℝ} (hu₀ : IsIndentation H u₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : (G ⧸ H) × (G ⧸ H) → E} (hv : Integrable (fun q : G ⧸ H ↦ v (q, q)) μGH) :
    (∫ q : G ⧸ H, v (q, q) ∂μGH =
      ∫ h : H, ∫ x in D, diagIndentationLift H u₀ v (x, (h : G)⁻¹ * x) ∂μG ∂μH) ∧
    (∫ h : H, ∫ x in D, diagIndentationLift H u₀ v (x, (h : G)⁻¹ * x) ∂μG ∂μH =
      ∫ x in D, ∫ h : H, diagIndentationLift H u₀ v (x, (h : G)⁻¹ * x) ∂μH ∂μG) := by
  by_cases hE : CompleteSpace E; swap
  · simp only [integral_of_not_completeSpace hE, and_self]
  have : Countable H := H.countable_of_discreteTopology
  have : SigmaFinite μG := inferInstance
  have : SigmaFinite μH := sigmaFinite_haar_discrete_one μH hμH
  have hprod := IsIndentation.integrable_diagIndentationLift_sheared_right_prod
    μG μGH hD μH hμH hu₀ hv
  have hinner : ∀ x : G,
      (∫ h : H, diagIndentationLift H u₀ v (x, (h : G)⁻¹ * x) ∂μH) =
        v (QuotientGroup.mk x, QuotientGroup.mk x) := fun x ↦ by
    simp_rw [diagIndentationLift_mul_left_second]
    rw [integral_smul_const, hu₀.integral_diagIndentation_right_haar_eq_one μH hμH x, one_smul]
  have h1 : ∫ q : G ⧸ H, v (q, q) ∂μGH =
      ∫ x in D, ∫ h : H, diagIndentationLift H u₀ v (x, (h : G)⁻¹ * x) ∂μH ∂μG := by
    simp_rw [hinner]
    exact (integral_comp_quotientMk_restrict μG μGH hD fun q ↦ v (q, q)).symm
  have h2 := (integral_prod _ hprod).symm.trans (integral_prod_symm _ hprod)
  exact ⟨h1.trans h2, h2.symm⟩

/-- Full diagonal measurability, absolute convergence, and four-way shearing identity for
`uSmooth = smoothening (μGH.prod μGH) W u` when `uSmooth (q, q)` is `μGH`-integrable and
`μGH`-a.e. diagonal point is `D'`-regular. -/
theorem diagonal_shearing_of_smoothening
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    (μH : Measure H) [IsHaarMeasure μH] (hμH : μH {(1 : H)} = 1)
    {U : ℕ → Set G} (hU : IsOpenDPrimeSequence μG U) (hUD : ∀ k, U k ⊆ D)
    {u₀ : G → ℝ} (hu₀ : IsIndentation H u₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : (G ⧸ H) × (G ⧸ H) → E} (hu : LocallyIntegrable u (μGH.prod μGH))
    (hreg : ∀ᵐ q : G ⧸ H ∂μGH,
      IsDPrimeRegularPoint (μGH.prod μGH)
        (fun k ↦ ((QuotientGroup.mk : G → G ⧸ H) '' U k) ×ˢ
          ((QuotientGroup.mk : G → G ⧸ H) '' U k)) u (q, q))
    (hint : Integrable (fun q : G ⧸ H ↦
      smoothening (μGH.prod μGH)
        (fun k ↦ ((QuotientGroup.mk : G → G ⧸ H) '' U k) ×ˢ
          ((QuotientGroup.mk : G → G ⧸ H) '' U k)) u (q, q)) μGH) :
    let W := fun k ↦ ((QuotientGroup.mk : G → G ⧸ H) '' U k) ×ˢ
      ((QuotientGroup.mk : G → G ⧸ H) '' U k)
    let uSmooth := smoothening (μGH.prod μGH) W u
    AEStronglyMeasurable (fun q : G ⧸ H ↦ uSmooth (q, q)) μGH ∧
      AEStronglyMeasurable
        (fun p : G × H ↦ diagIndentationLift H u₀ uSmooth ((p.2 : G)⁻¹ * p.1, p.1))
        (μG.prod μH) ∧
      AEStronglyMeasurable
        (fun p : G × H ↦ diagIndentationLift H u₀ uSmooth (p.1, (p.2 : G)⁻¹ * p.1))
        (μG.prod μH) ∧
      Integrable (fun p : G × H ↦ diagIndentationLift H u₀ uSmooth ((p.2 : G)⁻¹ * p.1, p.1))
        ((μG.restrict D).prod μH) ∧
      Integrable (fun p : G × H ↦ diagIndentationLift H u₀ uSmooth (p.1, (p.2 : G)⁻¹ * p.1))
        ((μG.restrict D).prod μH) ∧
      (∫ q : G ⧸ H, uSmooth (q, q) ∂μGH =
        ∫ x in D, ∫ h : H, diagIndentationLift H u₀ uSmooth ((h : G)⁻¹ * x, x) ∂μH ∂μG) ∧
      (∫ x in D, ∫ h : H, diagIndentationLift H u₀ uSmooth ((h : G)⁻¹ * x, x) ∂μH ∂μG =
        ∫ h : H, ∫ x in D, diagIndentationLift H u₀ uSmooth ((h : G)⁻¹ * x, x) ∂μG ∂μH) ∧
      (∫ h : H, ∫ x in D, diagIndentationLift H u₀ uSmooth ((h : G)⁻¹ * x, x) ∂μG ∂μH =
        ∫ h : H, ∫ x in D, diagIndentationLift H u₀ uSmooth (x, (h : G)⁻¹ * x) ∂μG ∂μH) ∧
      (∫ h : H, ∫ x in D, diagIndentationLift H u₀ uSmooth (x, (h : G)⁻¹ * x) ∂μG ∂μH =
        ∫ x in D, ∫ h : H, diagIndentationLift H u₀ uSmooth (x, (h : G)⁻¹ * x) ∂μH ∂μG) := by
  have hm := IsOpenDPrimeSequence.aestronglyMeasurable_diag_smoothening
    μG μGH hD hU hUD hu hreg
  have hs := IsIndentation.aestronglyMeasurable_sheared_lift μG μGH hD μH hμH hu₀ hm.1
  have hL := IsIndentation.integral_diag_eq_integral_sheared_left μG μGH hD μH hμH hu₀ hint
  have hR := IsIndentation.integral_diag_eq_integral_sheared_right μG μGH hD μH hμH hu₀ hint
  refine ⟨hm.1, hs.2.1, hs.2.2.2.1,
    IsIndentation.integrable_diagIndentationLift_sheared_left_prod μG μGH hD μH hμH hu₀ hint,
    IsIndentation.integrable_diagIndentationLift_sheared_right_prod μG μGH hD μH hμH hu₀ hint,
    hL.1, hL.2, (hL.1.trans hL.2).symm.trans hR.1, hR.2⟩

end IsIndentation

end DiagonalShearing

/-! ### 4. Compactly supported module compatibility -/

section CompactSupportMultiplier

/-- Almost-everywhere `C_c((G ⧸ H) × (G ⧸ H), ℂ)` module compatibility of `diagIndentationLift` on
`G × G`: `Ψ^Δ_{u₀}(ρ * u)(x, y) = ρ(π x, π y) * Ψ^Δ_{u₀}(u)(x, y)` `(μG.prod μG)`-a.e. -/
theorem diagIndentationLift_mul_compactlySupported_ae {G : Type*} [CommGroup G]
    [TopologicalSpace G] [MeasurableSpace G] (H : Subgroup G) (u₀ : G → ℝ) (μG : Measure G)
    (ρ : C_c((G ⧸ H) × (G ⧸ H), ℂ)) (u : (G ⧸ H) × (G ⧸ H) → ℂ) :
    diagIndentationLift H u₀ (fun q ↦ ρ q * u q) =ᵐ[μG.prod μG]
      fun p ↦ ρ (QuotientGroup.mk p.1, QuotientGroup.mk p.2) * diagIndentationLift H u₀ u p :=
  Filter.Eventually.of_forall (diagIndentationLift_mul_compactlySupported H u₀ ρ u)

namespace IsIndentation

/-- Multiplying a locally integrable quotient kernel `u` by a compactly supported continuous
function `ρ : C_c((G ⧸ H) × (G ⧸ H), ℂ)` preserves local integrability of its diagonal indentation
lift on `G × G`. -/
theorem locallyIntegrable_diagIndentationLift_mul_compactlySupported
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {H : Subgroup G} [DiscreteTopology H] [MeasurableSpace G] [BorelSpace G]
    [BorelSpace (G ⧸ H)] (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {u₀ : G → ℝ} (hu₀ : IsIndentation H u₀)
    (ρ : C_c((G ⧸ H) × (G ⧸ H), ℂ)) {u : (G ⧸ H) × (G ⧸ H) → ℂ}
    (hu : LocallyIntegrable u (μGH.prod μGH)) :
    LocallyIntegrable
      (fun p : G × G ↦ ρ (QuotientGroup.mk p.1, QuotientGroup.mk p.2) *
        diagIndentationLift H u₀ u p)
      (μG.prod μG) := by
  have : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  have : T2Space (G ⧸ H) := inferInstance
  have hmul : LocallyIntegrable (fun q ↦ ρ q * u q) (μGH.prod μGH) :=
    hu.continuous_mul ρ.continuous
  exact (hu₀.locallyIntegrable_diagIndentationLift μG μGH hD hmul).congr
    (diagIndentationLift_mul_compactlySupported_ae H u₀ μG ρ u)

end IsIndentation

end CompactSupportMultiplier

/-! ### 5. Regular-point transfer and differentiation limit -/

section RegularPointTransfer

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {H : Subgroup G} [DiscreteTopology H]
  [MeasurableSpace G] [BorelSpace G] [BorelSpace (G ⧸ H)]

namespace IsIndentation

/-- Forward regularity transfer under `diagIndentationLift H u₀`: if `(π x, π y)` is `D'`-regular
for `u`, then `(x, y)` is `D'`-regular for `diagIndentationLift H u₀ u`. -/
theorem isDPrimeRegularPoint_diagIndentationLift_of_quotient
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {U : ℕ → Set G} (hU : IsOpenDPrimeSequence μG U) (hUD : ∀ k, U k ⊆ D)
    {u₀ : G → ℝ} (hu₀ : IsIndentation H u₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : (G ⧸ H) × (G ⧸ H) → E) {x y : G}
    (hreg : IsDPrimeRegularPoint (μGH.prod μGH)
      (fun k ↦ ((QuotientGroup.mk : G → G ⧸ H) '' U k) ×ˢ
        ((QuotientGroup.mk : G → G ⧸ H) '' U k))
      u (QuotientGroup.mk x, QuotientGroup.mk y)) :
    IsDPrimeRegularPoint (μG.prod μG) (fun k ↦ U k ×ˢ U k)
      (diagIndentationLift H u₀ u) (x, y) := by
  have : SigmaFinite μG := inferInstance
  have hcomp_reg :=
    (isDPrimeRegularPoint_comp_prod_quotientGroup_mk_iff μG μGH hD hU hUD u x y).mpr hreg
  rw [diagIndentationLift_def H u₀ u]
  exact hU.prod_self.isDPrimeRegularPoint_smul_of_continuousAt
    hu₀.continuous_diagIndentation.aestronglyMeasurable
    hu₀.continuous_diagIndentation.continuousAt hcomp_reg

/-- At any `(x, y)` whose projection `(π x, π y)` is `D'`-regular for `u`, the smoothening of
`diagIndentationLift H u₀ u` equals `diagIndentationLift H u₀ uSmooth (x, y)`. -/
theorem smoothening_diagIndentationLift_of_regular
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {U : ℕ → Set G} (hU : IsOpenDPrimeSequence μG U) (hUD : ∀ k, U k ⊆ D)
    {u₀ : G → ℝ} (hu₀ : IsIndentation H u₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : (G ⧸ H) × (G ⧸ H) → E) {x y : G}
    (hreg : IsDPrimeRegularPoint (μGH.prod μGH)
      (fun k ↦ ((QuotientGroup.mk : G → G ⧸ H) '' U k) ×ˢ
        ((QuotientGroup.mk : G → G ⧸ H) '' U k))
      u (QuotientGroup.mk x, QuotientGroup.mk y)) :
    smoothening (μG.prod μG) (fun k ↦ U k ×ˢ U k) (diagIndentationLift H u₀ u) (x, y) =
      diagIndentationLift H u₀
        (smoothening (μGH.prod μGH)
          (fun k ↦ ((QuotientGroup.mk : G → G ⧸ H) '' U k) ×ˢ
            ((QuotientGroup.mk : G → G ⧸ H) '' U k)) u) (x, y) := by
  have : SigmaFinite μG := inferInstance
  have hcomp_reg :=
    (isDPrimeRegularPoint_comp_prod_quotientGroup_mk_iff μG μGH hD hU hUD u x y).mpr hreg
  rw [diagIndentationLift_def H u₀ u, hU.prod_self.smoothening_smul_of_continuousAt
      hu₀.continuous_diagIndentation.aestronglyMeasurable
      hu₀.continuous_diagIndentation.continuousAt hcomp_reg,
    smoothening_comp_prod_quotientGroup_mk μG μGH hD hU hUD u x y, diagIndentationLift_apply]

/-- At any `(x, y)` whose projection `(π x, π y)` is `D'`-regular for `u`, the box averages of
`diagIndentationLift H u₀ u` converge to `diagIndentationLift H u₀ uSmooth (x, y)`. -/
theorem tendsto_dPrimeAverage_diagIndentationLift_of_regular
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {U : ℕ → Set G} (hU : IsOpenDPrimeSequence μG U) (hUD : ∀ k, U k ⊆ D)
    {u₀ : G → ℝ} (hu₀ : IsIndentation H u₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : (G ⧸ H) × (G ⧸ H) → E) {x y : G}
    (hreg : IsDPrimeRegularPoint (μGH.prod μGH)
      (fun k ↦ ((QuotientGroup.mk : G → G ⧸ H) '' U k) ×ˢ
        ((QuotientGroup.mk : G → G ⧸ H) '' U k))
      u (QuotientGroup.mk x, QuotientGroup.mk y)) :
    Tendsto
      (fun k ↦ (μG.real (U k) ^ 2)⁻¹ •
        ∫ p in (x • U k) ×ˢ (y • U k), diagIndentationLift H u₀ u p ∂(μG.prod μG))
      atTop
      (𝓝 (diagIndentationLift H u₀
        (smoothening (μGH.prod μGH)
          (fun k ↦ ((QuotientGroup.mk : G → G ⧸ H) '' U k) ×ˢ
            ((QuotientGroup.mk : G → G ⧸ H) '' U k)) u) (x, y))) := by
  have : SigmaFinite μG := inferInstance
  have hlift_reg :=
    IsIndentation.isDPrimeRegularPoint_diagIndentationLift_of_quotient
      μG μGH hD hU hUD hu₀ u hreg
  have ht := hlift_reg.tendsto_dPrimeAverage hU.prod_self
  rw [IsIndentation.smoothening_diagIndentationLift_of_regular μG μGH hD hU hUD hu₀ u hreg] at ht
  exact ht.congr fun k ↦ dPrimeAverage_prod_eq μG U (diagIndentationLift H u₀ u) k x y

/-- Equivalence of `D'`-regularity at `(x, y)` for `diagIndentationLift H u₀ u` and at `(π x, π y)`
for `u` whenever `diagIndentation H u₀ (x, y) ≠ 0`. -/
theorem isDPrimeRegularPoint_diagIndentationLift_iff_of_ne_zero
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {U : ℕ → Set G} (hU : IsOpenDPrimeSequence μG U) (hUD : ∀ k, U k ⊆ D)
    {u₀ : G → ℝ} (hu₀ : IsIndentation H u₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : (G ⧸ H) × (G ⧸ H) → E) {x y : G} (hne : diagIndentation H u₀ (x, y) ≠ 0) :
    IsDPrimeRegularPoint (μG.prod μG) (fun k ↦ U k ×ˢ U k)
        (diagIndentationLift H u₀ u) (x, y) ↔
      IsDPrimeRegularPoint (μGH.prod μGH)
        (fun k ↦ ((QuotientGroup.mk : G → G ⧸ H) '' U k) ×ˢ
           ((QuotientGroup.mk : G → G ⧸ H) '' U k))
        u (QuotientGroup.mk x, QuotientGroup.mk y) := by
  have : SigmaFinite μG := inferInstance
  rw [diagIndentationLift_def H u₀ u,
    hU.prod_self.isDPrimeRegularPoint_smul_iff_of_continuousAt_ne_zero
      hu₀.continuous_diagIndentation.aestronglyMeasurable
      hu₀.continuous_diagIndentation.continuousAt hne]
  exact isDPrimeRegularPoint_comp_prod_quotientGroup_mk_iff μG μGH hD hU hUD u x y

/-- Unconditional equivalence of `D'`-regularity along the diagonal `(x, x)` for
`diagIndentationLift H u₀ u` and at `(π x, π x)` for `u`. -/
theorem isDPrimeRegularPoint_diagIndentationLift_diag_iff
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {U : ℕ → Set G} (hU : IsOpenDPrimeSequence μG U) (hUD : ∀ k, U k ⊆ D)
    {u₀ : G → ℝ} (hu₀ : IsIndentation H u₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : (G ⧸ H) × (G ⧸ H) → E) (x : G) :
    IsDPrimeRegularPoint (μG.prod μG) (fun k ↦ U k ×ˢ U k)
        (diagIndentationLift H u₀ u) (x, x) ↔
      IsDPrimeRegularPoint (μGH.prod μGH)
        (fun k ↦ ((QuotientGroup.mk : G → G ⧸ H) '' U k) ×ˢ
          ((QuotientGroup.mk : G → G ⧸ H) '' U k))
        u (QuotientGroup.mk x, QuotientGroup.mk x) :=
  IsIndentation.isDPrimeRegularPoint_diagIndentationLift_iff_of_ne_zero
    μG μGH hD hU hUD hu₀ u (hu₀.diagIndentation_diag_pos x).ne'

end IsIndentation

namespace IsPosIndentation

/-- Global equivalence of `D'`-regularity everywhere on `G × G` for a strictly positive
`H`-indentation `u₀`. -/
theorem isDPrimeRegularPoint_diagIndentationLift_iff
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {U : ℕ → Set G} (hU : IsOpenDPrimeSequence μG U) (hUD : ∀ k, U k ⊆ D)
    {u₀ : G → ℝ} (hu₀ : IsPosIndentation H u₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : (G ⧸ H) × (G ⧸ H) → E) (x y : G) :
    IsDPrimeRegularPoint (μG.prod μG) (fun k ↦ U k ×ˢ U k)
        (diagIndentationLift H u₀ u) (x, y) ↔
      IsDPrimeRegularPoint (μGH.prod μGH)
        (fun k ↦ ((QuotientGroup.mk : G → G ⧸ H) '' U k) ×ˢ
          ((QuotientGroup.mk : G → G ⧸ H) '' U k))
        u (QuotientGroup.mk x, QuotientGroup.mk y) :=
  IsIndentation.isDPrimeRegularPoint_diagIndentationLift_iff_of_ne_zero
    μG μGH hD hU hUD hu₀.toIsIndentation u (hu₀.diagIndentation_pos (x, y)).ne'

end IsPosIndentation

namespace IsIndentation

/-- For any locally integrable quotient kernel `u`, the box averages of `Ψ^Δ_{u₀}(u)` converge
`(μG.prod μG)`-a.e. to `Ψ^Δ_{u₀}(uSmooth)`. -/
theorem ae_tendsto_diagIndentationLift_smoothening
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {U : ℕ → Set G} (hU : IsOpenDPrimeSequence μG U) (hUD : ∀ k, U k ⊆ D)
    {u₀ : G → ℝ} (hu₀ : IsIndentation H u₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : (G ⧸ H) × (G ⧸ H) → E} (hu : LocallyIntegrable u (μGH.prod μGH)) :
    ∀ᵐ p : G × G ∂(μG.prod μG),
      Tendsto
        (fun k ↦ (μG.real (U k) ^ 2)⁻¹ •
          ∫ y in (p.1 • U k) ×ˢ (p.2 • U k), diagIndentationLift H u₀ u y ∂(μG.prod μG))
        atTop
        (𝓝 (diagIndentationLift H u₀
          (smoothening (μGH.prod μGH)
            (fun k ↦ ((QuotientGroup.mk : G → G ⧸ H) '' U k) ×ˢ
              ((QuotientGroup.mk : G → G ⧸ H) '' U k)) u) p)) := by
  have : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  have : IsHaarMeasure μGH := isHaarMeasure_of_quotientMeasureEqMeasurePreimage μG μGH hD
  have : BorelSpace ((G ⧸ H) × (G ⧸ H)) := Prod.borelSpace
  have : SigmaFinite μG := inferInstance
  have hae_reg_q :=
    (hU.quotient_prod_self μGH hD hUD).ae_isDPrimeRegularPoint_of_locallyIntegrable hu
  have hqmp := (quasiMeasurePreserving_quotientGroup_mk μG μGH hD).prodMap
    (quasiMeasurePreserving_quotientGroup_mk μG μGH hD)
  filter_upwards [hqmp.ae hae_reg_q] with ⟨x, y⟩ hreg
  exact IsIndentation.tendsto_dPrimeAverage_diagIndentationLift_of_regular
    μG μGH hD hU hUD hu₀ u hreg

/-- Almost-everywhere differentiation limit for `Ψ^Δ_{u₀}(uSmooth)`: for `(μG.prod μG)`-a.e.
`(x, y) : G × G`, `Ψ^Δ_{u₀}(uSmooth)(x, y)` equals the `limUnder` limit of the box averages
`(μG.real (U k) ^ 2)⁻¹ • ∫ y in (x • U k) ×ˢ (y • U k), Ψ^Δ_{u₀}(u) y ∂(μG.prod μG)`. -/
theorem ae_eq_limUnder_diagIndentationLift
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {U : ℕ → Set G} (hU : IsOpenDPrimeSequence μG U) (hUD : ∀ k, U k ⊆ D)
    {u₀ : G → ℝ} (hu₀ : IsIndentation H u₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : (G ⧸ H) × (G ⧸ H) → E} (hu : LocallyIntegrable u (μGH.prod μGH)) :
    ∀ᵐ p : G × G ∂(μG.prod μG),
      diagIndentationLift H u₀
        (smoothening (μGH.prod μGH)
          (fun k ↦ ((QuotientGroup.mk : G → G ⧸ H) '' U k) ×ˢ
            ((QuotientGroup.mk : G → G ⧸ H) '' U k)) u) p =
        limUnder atTop
          (fun k ↦ (μG.real (U k) ^ 2)⁻¹ •
            ∫ y in (p.1 • U k) ×ˢ (p.2 • U k), diagIndentationLift H u₀ u y ∂(μG.prod μG)) := by
  filter_upwards [IsIndentation.ae_tendsto_diagIndentationLift_smoothening
    μG μGH hD hU hUD hu₀ hu] with p hp
  exact hp.limUnder_eq.symm

end IsIndentation

end RegularPointTransfer

/-! ### 6. Concrete intended-domain witness on `Multiplicative ℝ` -/

section Witness

/-- Concrete non-degenerate witness of two-variable diagonal indentation, quotient `D'`-sequences,
integrability, and regular-point equivalence on `G = Multiplicative ℝ` (noncompact LCA group),
`H = ℤ` (`AddSubgroup.zmultiples 1`), Lebesgue Haar measure `μG`, fundamental domain `(-1/2, 1/2]`,
symmetric box `D'`-sequence `U k = (-1/(2*(k+2)), 1/(2*(k+2)))`, a strictly positive
`H`-indentation `u₀`, and a non-constant continuous quotient kernel `u`. -/
theorem exists_diagonalIndentation_witness_multiplicative_real :
    let H : Subgroup (Multiplicative ℝ) := (AddSubgroup.zmultiples (1 : ℝ)).toSubgroup
    let μG : Measure (Multiplicative ℝ) := (volume : Measure ℝ)
    let D : Set (Multiplicative ℝ) :=
      Multiplicative.toAdd ⁻¹' Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)
    let U : ℕ → Set (Multiplicative ℝ) := fun k ↦
      Multiplicative.toAdd ⁻¹' Set.Ioo (-(1 / (2 * ((k : ℝ) + 2)))) (1 / (2 * ((k : ℝ) + 2)))
    ∃ (_ : DiscreteTopology H) (_ : IsHaarMeasure μG)
      (_ : BorelSpace (Multiplicative ℝ ⧸ H))
      (μGH : Measure (Multiplicative ℝ ⧸ H)),
      IsHaarMeasure μGH ∧
      QuotientMeasureEqMeasurePreimage μG μGH ∧
      IsFundamentalDomain H D μG ∧
      IsOpenDPrimeSequence μG U ∧
      (∀ k, U k ⊆ D) ∧
      (∀ k, (U k)⁻¹ = U k) ∧
      (∃ u₀ : Multiplicative ℝ → ℝ, IsPosIndentation H u₀ ∧
        ∃ u : (Multiplicative ℝ ⧸ H) × (Multiplicative ℝ ⧸ H) → ℂ,
          Continuous u ∧
          LocallyIntegrable u (μGH.prod μGH) ∧
          (∃ q₁ q₂, u q₁ ≠ u q₂) ∧
          ∫ q : Multiplicative ℝ ⧸ H, u (q, q) ∂μGH = 1 ∧
          (∀ x y : Multiplicative ℝ,
            IsDPrimeRegularPoint (μG.prod μG) (fun k ↦ U k ×ˢ U k)
              (diagIndentationLift H u₀ u) (x, y) ↔
              IsDPrimeRegularPoint (μGH.prod μGH)
                (fun k ↦ ((QuotientGroup.mk : Multiplicative ℝ → Multiplicative ℝ ⧸ H) '' U k) ×ˢ
                  ((QuotientGroup.mk : Multiplicative ℝ → Multiplicative ℝ ⧸ H) '' U k))
                u (QuotientGroup.mk x, QuotientGroup.mk y))) := by
  let H : Subgroup (Multiplicative ℝ) := (AddSubgroup.zmultiples (1 : ℝ)).toSubgroup
  let μG : Measure (Multiplicative ℝ) := (volume : Measure ℝ)
  let D : Set (Multiplicative ℝ) := Multiplicative.toAdd ⁻¹' Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)
  let U : ℕ → Set (Multiplicative ℝ) := fun k ↦
    Multiplicative.toAdd ⁻¹' Set.Ioo (-(1 / (2 * ((k : ℝ) + 2)))) (1 / (2 * ((k : ℝ) + 2)))
  -- Step 1: Establish topology, Haar measure, and the fundamental domain `D = (-1/2, 1/2]` on `ℝ`.
  have hH_disc : DiscreteTopology H :=
    (AddSubgroup.isUniformLattice_zmultiples_real one_ne_zero).discreteTopology
  have hμG_haar : IsHaarMeasure μG :=
    TauCeti.instIsHaarMeasureMultiplicative (volume : Measure ℝ)
  have hH_closed : IsClosed (H : Set (Multiplicative ℝ)) := H.isClosed_of_discreteTopology
  have hQ_borel : BorelSpace (Multiplicative ℝ ⧸ H) := QuotientGroup.borelSpace
  have hD_add : IsAddFundamentalDomain (AddSubgroup.zmultiples (1 : ℝ))
      (Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)) (volume : Measure ℝ) :=
    isAddFundamentalDomain_Ioc one_pos (-1 / 2) volume
  have hD : IsFundamentalDomain H D μG :=
    { nullMeasurableSet := hD_add.nullMeasurableSet
      ae_covers := hD_add.ae_covers.mono fun x ⟨h, hx⟩ ↦
        ⟨⟨Multiplicative.ofAdd (h : ℝ), h.2⟩, hx⟩
      aedisjoint := fun a b hab ↦ by
        have hab' : (⟨Multiplicative.toAdd (a : Multiplicative ℝ), a.2⟩ :
            ↥(AddSubgroup.zmultiples (1 : ℝ))) ≠
            ⟨Multiplicative.toAdd (b : Multiplicative ℝ), b.2⟩ := fun heq ↦
          hab (Subtype.ext (Multiplicative.toAdd.injective (Subtype.ext_iff.mp heq)))
        exact hD_add.aedisjoint hab' }
  let μGH : Measure (Multiplicative ℝ ⧸ H) := fundDomainQuotientHaar (H := H) μG D
  have hμGH_haar : IsHaarMeasure μGH := isHaarMeasure_fundDomainQuotientHaar μG hD
  have hμGH_q : QuotientMeasureEqMeasurePreimage μG μGH :=
    quotientMeasureEqMeasurePreimage_fundDomainQuotientHaar μG hD
  -- Step 2: Verify that `U k = (-1 / (2 * (k + 2)), 1 / (2 * (k + 2)))` is a symmetric
  -- open `D'`-sequence contained in `D`.
  let r : ℕ → ℝ := fun k ↦ 1 / (2 * ((k : ℝ) + 2))
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by dsimp only [r]; positivity
  have hr_anti : Antitone r := fun i j hij ↦ by dsimp only [r]; gcongr
  have hU_tend : ∀ W ∈ 𝓝 (1 : Multiplicative ℝ), ∀ᶠ k in atTop, U k ⊆ W := fun W hW ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      ((continuous_ofAdd.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
        (by rw [ofAdd_zero]; exact hW))
    have hlim : Tendsto r atTop (𝓝 0) := by
      have hr' : r = fun k : ℕ ↦ (2 : ℝ)⁻¹ * (1 / ((k : ℝ) + 1 + 1)) := funext fun k ↦ by
        dsimp only [r]
        have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hk2]
        ring
      rw [hr']
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (tendsto_add_atTop_nat 1)).const_mul (2 : ℝ)⁻¹
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 hδ)] with k hk t ht
    have hrk : r k < δ := by simpa [Real.dist_eq, abs_of_pos (hr_pos k)] using hk
    have hmt : Multiplicative.toAdd t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨(neg_lt_neg hrk).trans ht.1, ht.2.trans hrk⟩
    exact (ofAdd_toAdd t) ▸ hball hmt
  have hU_doub : ∃ C : ℝ≥0, ∀ k, μG (U k * (U k)⁻¹) ≤ C * μG (U k) := by
    refine ⟨2, fun k ↦ ?_⟩
    have hmul : U k * (U k)⁻¹ = Multiplicative.toAdd ⁻¹' Set.Ioo (-(2 * r k)) (2 * r k) := by
      ext x
      simp only [U, Set.mem_mul, Set.mem_inv, Set.mem_preimage]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        rw [toAdd_mul]
        rw [toAdd_inv] at hb
        exact ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
      · intro hx
        refine ⟨Multiplicative.ofAdd (Multiplicative.toAdd x / 2), ?_,
          Multiplicative.ofAdd (Multiplicative.toAdd x / 2), ?_, ?_⟩
        · rw [toAdd_ofAdd]
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        · rw [toAdd_inv, toAdd_ofAdd]
          exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
        · apply Multiplicative.toAdd.injective
          rw [toAdd_mul, toAdd_ofAdd]
          ring
    change (volume : Measure ℝ) (U k * (U k)⁻¹) ≤ (2 : ℝ≥0∞) * (volume : Measure ℝ) (U k)
    rw [hmul]
    change (volume : Measure ℝ) (Set.Ioo (-(2 * r k)) (2 * r k)) ≤
      (2 : ℝ≥0∞) * (volume : Measure ℝ) (Set.Ioo (-(r k)) (r k))
    rw [Real.volume_Ioo, Real.volume_Ioo,
      show 2 * r k - -(2 * r k) = 2 * (r k - -(r k)) by ring,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hU : IsOpenDPrimeSequence μG U :=
    { isOpen := fun k ↦ isOpen_Ioo.preimage continuous_toAdd
      one_mem := fun k ↦ ⟨neg_lt_zero.mpr (hr_pos k), hr_pos k⟩
      isCompact_closure := fun k ↦ by
        have hK : IsCompact (Multiplicative.toAdd ⁻¹' Set.Icc (-(r k)) (r k)) :=
          (Homeomorph.ofAdd.symm (X := ℝ)).isCompact_preimage.mpr isCompact_Icc
        exact hK.of_isClosed_subset isClosed_closure
          (closure_minimal (fun _ ht ↦ Set.Ioo_subset_Icc_self ht) hK.isClosed)
      antitone := fun _ _ hij _ ht ↦
        ⟨(neg_le_neg (hr_anti hij)).trans_lt ht.1, ht.2.trans_le (hr_anti hij)⟩
      tendsto_nhds := hU_tend
      exists_doubling := hU_doub }
  have hUD : ∀ k, U k ⊆ D := fun k _ ht ↦ by
    have hrk : r k ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by
      linarith [Nat.cast_nonneg (α := ℝ) k])
    exact ⟨by linarith [ht.1, hrk], by linarith [ht.2, hrk]⟩
  have hU_inv : ∀ k, (U k)⁻¹ = U k := fun k ↦ by
    ext x
    change -Multiplicative.toAdd x ∈ Set.Ioo (-(r k)) (r k) ↔
      Multiplicative.toAdd x ∈ Set.Ioo (-(r k)) (r k)
    constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
  -- Step 3: Obtain a strictly positive `H`-indentation `u₀` and build the continuous
  -- quotient character kernel `u (q₁, q₂) = χ q₁ * conj (χ q₂)`.
  obtain ⟨u₀, hu₀⟩ := exists_isPosIndentation H
  let χ₀ : Multiplicative ℝ → ℂ := fun x ↦
    Complex.exp (2 * Real.pi * Complex.I * ((Multiplicative.toAdd x : ℝ) : ℂ))
  have hχ₀_cont : Continuous χ₀ :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_toAdd))
  have hχ₀_inv : ∀ (x : Multiplicative ℝ) (h : H), χ₀ (x * (h : Multiplicative ℝ)) = χ₀ x := by
    intro x ⟨h, hh⟩
    have hh_add : Multiplicative.toAdd h ∈ AddSubgroup.zmultiples (1 : ℝ) := hh
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hh_add
    have hhn : Multiplicative.toAdd h = (n : ℝ) := by
      simpa [smul_eq_mul, mul_one] using hn.symm
    dsimp only [χ₀]
    rw [toAdd_mul, hhn, Complex.ofReal_add, mul_add, Complex.exp_add]
    have hper : Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_intCast]
      simpa [mul_comm, mul_assoc, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I n
    rw [hper, mul_one]
  let χ : Multiplicative ℝ ⧸ H → ℂ := Quotient.lift χ₀ fun a b hab ↦ by
    have hmem : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
    have heq : b = a * ((⟨a⁻¹ * b, hmem⟩ : H) : Multiplicative ℝ) := by
      change b = a * (a⁻¹ * b); simp
    rw [heq]; exact (hχ₀_inv a ⟨a⁻¹ * b, hmem⟩).symm
  have hχ_cont : Continuous χ :=
    (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr hχ₀_cont
  have hχ_norm : ∀ q, χ q * starRingEnd ℂ (χ q) = 1 := fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    change χ₀ x * starRingEnd ℂ (χ₀ x) = 1
    dsimp only [χ₀]
    rw [← Complex.exp_conj, map_mul, map_mul, map_mul, Complex.conj_ofNat, Complex.conj_ofReal,
      Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add,
      show 2 * ↑Real.pi * Complex.I * ↑(Multiplicative.toAdd x) +
        2 * ↑Real.pi * -Complex.I * ↑(Multiplicative.toAdd x) = 0 by ring, Complex.exp_zero]
  let u : (Multiplicative ℝ ⧸ H) × (Multiplicative ℝ ⧸ H) → ℂ :=
    fun q ↦ χ q.1 * starRingEnd ℂ (χ q.2)
  have hu_cont : Continuous u :=
    (hχ_cont.comp continuous_fst).mul (Complex.continuous_conj.comp (hχ_cont.comp continuous_snd))
  -- Step 4: Verify unit diagonal integral, non-constancy, and global regular-point equivalence.
  have hvol_D : μG D = 1 := by
    change (volume : Measure ℝ) (Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)) = 1
    rw [Real.volume_Ioc]; norm_num
  have hμGH_univ : μGH Set.univ = 1 := by
    rw [fundDomainQuotientHaar_apply μG D MeasurableSet.univ, preimage_univ, univ_inter, hvol_D]
  have hu_int_diag : ∫ q : Multiplicative ℝ ⧸ H, u (q, q) ∂μGH = 1 := by
    simp_rw [show ∀ q, u (q, q) = 1 from fun q ↦ hχ_norm q]
    rw [integral_const, Complex.real_smul, measureReal_def, hμGH_univ, ENNReal.toReal_one,
      Complex.ofReal_one, mul_one]
  have hu_nonconst : ∃ q₁ q₂ : (Multiplicative ℝ ⧸ H) × (Multiplicative ℝ ⧸ H), u q₁ ≠ u q₂ := by
    refine ⟨(QuotientGroup.mk (Multiplicative.ofAdd 0), QuotientGroup.mk (Multiplicative.ofAdd 0)),
      (QuotientGroup.mk (Multiplicative.ofAdd 0),
        QuotientGroup.mk (Multiplicative.ofAdd (1 / 2))), ?_⟩
    have h1 : u (QuotientGroup.mk (Multiplicative.ofAdd 0),
        QuotientGroup.mk (Multiplicative.ofAdd 0)) = 1 := hχ_norm _
    have h2 : u (QuotientGroup.mk (Multiplicative.ofAdd 0),
        QuotientGroup.mk (Multiplicative.ofAdd (1 / 2))) = -1 := by
      change χ₀ (Multiplicative.ofAdd 0) * starRingEnd ℂ (χ₀ (Multiplicative.ofAdd (1 / 2))) = -1
      dsimp only [χ₀]
      rw [toAdd_ofAdd, toAdd_ofAdd, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
        ← Complex.exp_conj, map_mul, map_mul, map_mul, Complex.conj_ofNat, Complex.conj_ofReal,
        Complex.conj_I, Complex.conj_ofReal,
        show (2 : ℂ) * Real.pi * -Complex.I * ((1 / 2 : ℝ) : ℂ) = -(Real.pi * Complex.I) by
          push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [h1, h2]; norm_num
  refine ⟨hH_disc, hμG_haar, hQ_borel, μGH, hμGH_haar, hμGH_q, hD, hU, hUD, hU_inv,
    u₀, hu₀, u, hu_cont, hu_cont.locallyIntegrable, hu_nonconst, hu_int_diag,
    fun x y ↦ IsPosIndentation.isDPrimeRegularPoint_diagIndentationLift_iff
      μG μGH hD hU hUD hu₀ u x y⟩

end Witness

end PaperLib.MeasureTheory.DiagonalIndentation
