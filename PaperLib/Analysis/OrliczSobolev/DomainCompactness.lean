module

public import PaperLib.Analysis.OrliczSobolev.DomainEmbedding

import TauCeti.Analysis.Normed.Operator.Compact.Interpolation

/-!
# Rellich–Kondrachov and Cianchi Compact Embeddings on Domain Orlicz–Sobolev Spaces

This file proves the compact embedding theorems for `OrliczW1Phi0 E Φ μ Ω` and
`OrliczW1Phi0Grad E Φ μ Ω` on bounded open sets `Ω`:

* `MeasureTheory.OrliczW1Phi0.isCompactOperator_toLp`: subcritical Rellich–Kondrachov compact
  embedding into `L^q(Ω)` for `1 ≤ q < sobolevConjugateExp N p`.
* `MeasureTheory.OrliczW1Phi0.isCompactOperator_valL`: critical-scaling Rellich–Kondrachov compact
  embedding into `OrliczSpace ℝ Φ (μ.restrict Ω)` under Simonenko scaling bounds
  `HasScalingBounds Φ ℓ m` (`0 < ℓ ≤ m < N`).
* `MeasureTheory.OrliczW1Phi0.toOrliczL`, `MeasureTheory.OrliczW1Phi0.coeFn_toOrliczL`,
  `MeasureTheory.OrliczW1Phi0.isCompactOperator_toOrliczL`: Cianchi's general target-Orlicz
  continuous and compact embedding into `OrliczSpace ℝ B (μ.restrict Ω)` for any `N`-function `B`
  satisfying `Δ₂` and `B(t) / sobolevConjugate N Φ t → 0` as `t → ∞`.
* `MeasureTheory.OrliczW1Phi0Grad.toOrliczL`, `MeasureTheory.OrliczW1Phi0Grad.coeFn_toOrliczL`,
  `MeasureTheory.OrliczW1Phi0Grad.isCompactOperator_toOrliczL`: Cianchi's general target-Orlicz
  continuous and compact embedding on the gradient-normed space `OrliczW1Phi0Grad E Φ μ Ω`.
* `MeasureTheory.OrliczW1Phi0.isCompactOperator_valL_of_pow_bounds`: subcritical Rellich–Kondrachov
  compact embedding into `OrliczSpace ℝ Φ (μ.restrict Ω)` under global `Δ₂` and two-sided
  subcritical power bounds.
-/

public noncomputable section

open Bornology Filter MeasureTheory PaperLib.MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section DomainCompactness

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
private lemma memOrlicz_of_integrable_comp_norm {ν : Measure E}
    (hΔ : SatisfiesDelta2 (toYoungFunction Φ))
    {f : E → ℝ} (hf : AEStronglyMeasurable f ν) (hint : Integrable (fun x ↦ Φ ‖f x‖) ν) :
    MemOrlicz (toYoungFunction Φ) f ν := by
  refine (memOrlicz_iff_orliczModular_lt_top hΦ.out.isYoungFunction hΔ).2 ⟨hf, ?_⟩
  rw [orliczModular_def]
  have h := (lintegral_ofReal_ne_top_iff_integrable
    (hΦ.out.continuous.comp_aestronglyMeasurable hf.norm)
    (Eventually.of_forall fun _ ↦ hΦ.out.nonneg _)).2 hint
  simpa only [toYoungFunction_apply, coe_nnNorm] using lt_top_iff_ne_top.2 h

/-- **Subcritical Rellich–Kondrachov compact embedding into `L^q(Ω)`**. -/
theorem OrliczW1Phi0.isCompactOperator_toLp {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    {C p q : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p) (hpN : p < (Module.finrank ℝ E : ℝ))
    (hpow : ∀ t, C * |t| ^ p ≤ Φ t)
    (hq1 : 1 ≤ q) (hq_lt : q < sobolevConjugateExp (Module.finrank ℝ E) p)
    [Fact (1 ≤ ENNReal.ofReal q)] :
    IsCompactOperator (OrliczW1Phi0.toLpL (E := E) (Φ := Φ) (μ := μ)
      hΩ hC hp1 hpN hpow hq1 hq_lt.le) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hμΩ : (μ.restrict (Ω : Set E)) univ < ∞ := by
    simpa [Measure.restrict_apply_univ] using hΩ.measure_lt_top
  have : IsFiniteMeasure (μ.restrict (Ω : Set E)) := ⟨hμΩ⟩
  let S₀ : OrliczW1Phi0 E Φ μ Ω →L[ℝ] Lp ℝ (ENNReal.ofReal p) (μ.restrict Ω) :=
    (TauCeti.W1p0.valueL (mu := μ) (Omega := Ω)).comp (OrliczW1Phi0.toW1p0L hC hp1 hpow)
  have hS₀ : IsCompactOperator S₀ :=
    (TauCeti.W1p0.isCompactOperator_valueL ENNReal.ofReal_ne_top hΩ).comp_clm
      (OrliczW1Phi0.toW1p0L hC hp1 hpow)
  have hS₀_ae : ∀ u : OrliczW1Phi0 E Φ μ Ω,
      (OrliczW1Phi0.toLpL (μ := μ) hΩ hC hp1 hpN hpow hq1 hq_lt.le u : E → ℝ) =ᵐ[μ.restrict Ω]
        S₀ u :=
    fun u ↦ by
      change (OrliczW1Phi0.toLpL (μ := μ) hΩ hC hp1 hpN hpow hq1 hq_lt.le u : E → ℝ) =ᵐ[
          μ.restrict Ω]
        (TauCeti.W1p0.valueL (mu := μ) (Omega := Ω) (OrliczW1Phi0.toW1p0L hC hp1 hpow u) : E → ℝ)
      rw [TauCeti.W1p0.valueL_apply]
      exact (OrliczW1Phi0.coeFn_toLpL (μ := μ) hΩ hC hp1 hpN hpow hq1 hq_lt.le u).trans
        (OrliczW1Phi0.coeFn_value_toW1p0L hC hp1 hpow u).symm
  rcases le_or_gt q p with hqp | hpq
  · exact IsCompactOperator.of_forall_ae_eq_of_le hS₀ (ENNReal.ofReal_le_ofReal hqp) hS₀_ae
  · set pstar : ℝ := sobolevConjugateExp (Module.finrank ℝ E) p
    have hpstar1 : 1 ≤ pstar := (one_lt_sobolevConjugateExp hp1 hpN).le
    have : Fact (1 ≤ ENNReal.ofReal pstar) := ⟨ENNReal.one_le_ofReal.2 hpstar1⟩
    let T := OrliczW1Phi0.toLpL (μ := μ) hΩ hC hp1 hpN hpow hpstar1 le_rfl
    let θ : ℝ := (p⁻¹ - q⁻¹) / (p⁻¹ - pstar⁻¹)
    have hdiff_pos : 0 < p⁻¹ - pstar⁻¹ :=
      sub_pos.2 (inv_strictAnti₀ hp0 (lt_sobolevConjugateExp hp0 hpN))
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 (inv_anti₀ hp0 hpq.le)) hdiff_pos.le
    have hθ1 : θ < 1 := (div_lt_one hdiff_pos).2 (sub_lt_sub_left (inv_strictAnti₀ hq0 hq_lt) p⁻¹)
    have hexp : (ENNReal.ofReal q)⁻¹ =
        ENNReal.ofReal (1 - θ) * (ENNReal.ofReal p)⁻¹ +
          ENNReal.ofReal θ * (ENNReal.ofReal pstar)⁻¹ := by
      have hpstar0 : 0 < pstar := zero_lt_one.trans_le hpstar1
      have h1sub : 1 - θ = (q⁻¹ - pstar⁻¹) / (p⁻¹ - pstar⁻¹) := by
        rw [one_sub_div hdiff_pos.ne']; ring
      have hreal : q⁻¹ = (1 - θ) * p⁻¹ + θ * pstar⁻¹ := by
        rw [h1sub, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
          eq_div_iff hdiff_pos.ne']
        ring
      rw [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hp0,
        ← ENNReal.ofReal_inv_of_pos hpstar0,
        ← ENNReal.ofReal_mul (sub_nonneg.2 hθ1.le), ← ENNReal.ofReal_mul hθ0,
        ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 hθ1.le) (inv_nonneg.2 hp0.le))
          (mul_nonneg hθ0 (inv_nonneg.2 hpstar0.le)), hreal]
    exact IsCompactOperator.of_forall_ae_eq_of_interpolation hS₀ T hθ0 hθ1 hexp hS₀_ae
      fun u ↦ (OrliczW1Phi0.coeFn_toLpL (μ := μ) hΩ hC hp1 hpN hpow hq1 hq_lt.le u).trans
        (OrliczW1Phi0.coeFn_toLpL (μ := μ) hΩ hC hp1 hpN hpow hpstar1 le_rfl u).symm

private lemma isCompactOperator_seq_of_clm {Ω : Opens E} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : OrliczW1Phi0 E Φ μ Ω →L[ℝ] Y)
    (hseq : ∀ u : ℕ → OrliczW1Phi0 E Φ μ Ω, (∀ n, ‖u n‖ ≤ 1) →
      ∃ z : Y, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ T (u (φ n))) atTop (𝓝 z)) :
    IsCompactOperator T := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (T : OrliczW1Phi0 E Φ μ Ω →ₗ[ℝ] Y) zero_lt_one).2
    (isCompact_iff_isSeqCompact.2 fun y hy ↦ ?_)
  have hex_u : ∀ n : ℕ, ∃ u : OrliczW1Phi0 E Φ μ Ω,
      ‖u‖ ≤ 1 ∧ dist (y n) (T u) < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨z, hz_mem, hz_dist⟩ :=
      Metric.mem_closure_iff.1 (hy n) (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨u, hu_mem, hu_eq⟩ := hz_mem
    rw [← hu_eq] at hz_dist
    exact ⟨u, (dist_zero_right u).symm.trans_le (Metric.mem_closedBall.1 hu_mem), hz_dist⟩
  choose u hu_le hu_dist using hex_u
  obtain ⟨z, φ, hφ, hz⟩ := hseq u hu_le
  have hz_mem : z ∈ closure (T '' Metric.closedBall (0 : OrliczW1Phi0 E Φ μ Ω) 1) :=
    isClosed_closure.mem_of_tendsto hz (Eventually.of_forall fun n ↦
      subset_closure ⟨u (φ n),
        Metric.mem_closedBall.2 ((dist_zero_right _).trans_le (hu_le (φ n))), rfl⟩)
  have hz_tend : Tendsto (fun n ↦ dist (T (u (φ n))) z) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hz
  have hdist_tend : Tendsto (fun n ↦ dist (y (φ n)) (T (u (φ n)))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hu_dist (φ n)).le)
      ((tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hφ.tendsto_atTop)
  refine ⟨z, hz_mem, φ, hφ, tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_triangle _ (T (u (φ n))) _) ?_)⟩
  simpa using hdist_tend.add hz_tend

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
private lemma tendsto_orliczSpace_of_valleePoussin {ν : Measure E} [IsFiniteMeasure ν]
    {B Ψ : ℝ → ℝ} [hB : Fact (IsNFunction B)] (hΔ : SatisfiesDelta2 (toYoungFunction B))
    (f : ℕ → OrliczSpace ℝ B ν) {z₀ : E → ℝ}
    (hz_mem : MemOrlicz (toYoungFunction B) z₀ ν)
    (hae : ∀ᵐ x ∂ν, Tendsto (fun n ↦ f n x) atTop (𝓝 (hz_mem.toOrliczSpace z₀ x)))
    (hΨ_cont : Continuous Ψ) (hΨ_nonneg : ∀ t ≥ 0, 0 ≤ Ψ t)
    (hΨ_pos : ∀ᶠ t in atTop, 0 < Ψ t)
    (hΨ_dom : Tendsto (fun t ↦ B t / Ψ t) atTop (𝓝 0))
    (hΨ_int : ∀ n, Integrable (fun x ↦ Ψ ‖f n x‖) ν)
    {C : ℝ} (hC : 0 ≤ C) (hC_bound : ∀ n, ∫ x, Ψ ‖f n x‖ ∂ν ≤ C) :
    Tendsto f atTop (𝓝 (hz_mem.toOrliczSpace z₀)) := by
  let z : OrliczSpace ℝ B ν := hz_mem.toOrliczSpace z₀
  have hvp := tendsto_luxemburgNorm_of_ae_tendsto_of_valleePoussin (E := ℝ) (Φ := B)
    (μ := ν) hB.out hΔ (fun n ↦ OrliczSpace.aestronglyMeasurable (f n)) hae
    hΨ_cont hΨ_nonneg hΨ_pos hΨ_dom hΨ_int hC hC_bound
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ ?_) hvp)
  have hsub_mem : MemOrlicz (toYoungFunction B) (fun x ↦ f n x - z x) ν :=
    (OrliczSpace.memOrlicz (f n)).sub hB.out.isYoungFunction (OrliczSpace.memOrlicz z)
  rw [OrliczSpace.norm_def, luxemburgNorm_def, luxemburgNorm_def]
  refine ENNReal.toReal_mono hsub_mem.eLuxemburgNorm_lt_top.ne
    (eLuxemburgNorm_mono_ae hB.out.isYoungFunction.monotone ?_)
  filter_upwards [OrliczSpace.coeFn_sub (f n) z] with x hx
  rw [hx, Pi.sub_apply]

/-- **Rellich–Kondrachov compact embedding into `OrliczSpace ℝ Φ (μ.restrict Ω)`** under Simonenko
scaling bounds `HasScalingBounds Φ ℓ m` (`0 < ℓ ≤ m < Module.finrank ℝ E`) on bounded `Ω`. -/
theorem OrliczW1Phi0.isCompactOperator_valL {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m) :
    IsCompactOperator (OrliczW1Phi0.valL (E := E) (Φ := Φ) (μ := μ) (Ω := Ω)) := by
  set N := Module.finrank ℝ E
  set Φs := sobolevConjugate N Φ
  have hΦs : IsNFunction Φs := isNFunction_sobolevConjugate hΦ.out hℓ hℓm hmN hsc
  have hΔ : SatisfiesDelta2 (toYoungFunction Φ) := hsc.satisfiesDelta2 hΦ.out hℓm
  have hμΩ : (μ.restrict (Ω : Set E)) univ < ∞ := by
    simpa [Measure.restrict_apply_univ] using hΩ.measure_lt_top
  have : IsFiniteMeasure (μ.restrict (Ω : Set E)) := ⟨hμΩ⟩
  refine isCompactOperator_seq_of_clm _ fun u hu_le ↦ ?_
  obtain ⟨z₀, φ, hφ, hz₀_meas, hae_u, hint_u, hint_z, C_vp, hCvp_nn, hC_bound⟩ :=
    OrliczW1Phi0.exists_subseq_ae_and_modular_bound hN hℓ hℓm hmN hsc u hu_le
  have hdom := tendsto_div_sobolevConjugate_atTop hΦ.out hℓ hℓm hmN hsc
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hdom.eventually (eventually_le_nhds zero_lt_one))
  let T₁ : ℝ := max T₀ 1
  have hT₁_ge1 : 1 ≤ T₁ := le_max_right T₀ 1
  have hz_mem_orlicz : MemOrlicz (toYoungFunction Φ) z₀ (μ.restrict Ω) := by
    refine memOrlicz_of_integrable_comp_norm hΔ hz₀_meas ?_
    refine ((integrable_const (Φ T₁)).add hint_z).mono'
      (hΦ.out.continuous.comp_aestronglyMeasurable hz₀_meas.norm)
      (Eventually.of_forall fun x ↦ ?_)
    have hnx : 0 ≤ ‖z₀ x‖ := norm_nonneg _
    rw [Real.norm_of_nonneg (hΦ.out.nonneg _)]
    rcases le_or_gt ‖z₀ x‖ T₁ with hx1 | hx1
    · exact (hΦ.out.strictMonoOn_Ici.monotoneOn hnx (zero_le_one.trans hT₁_ge1) hx1).trans
        (le_add_of_nonneg_right (hΦs.nonneg _))
    · have hdiv := hT₀ ‖z₀ x‖ ((le_max_left T₀ 1).trans hx1.le)
      have hpos : 0 < Φs ‖z₀ x‖ := hΦs.pos_of_ne_zero (by linarith)
      rw [div_le_one hpos] at hdiv
      exact hdiv.trans (le_add_of_nonneg_of_le (hΦ.out.nonneg T₁) le_rfl)
  let z : OrliczSpace ℝ Φ (μ.restrict Ω) := hz_mem_orlicz.toOrliczSpace z₀
  have hae_z : ∀ᵐ x ∂μ.restrict Ω,
      Tendsto (fun n ↦ OrliczW1Phi0.val (u (φ n)) x) atTop (𝓝 (z x)) := by
    filter_upwards [hae_u, OrliczSpace.coeFn_toOrliczSpace hz_mem_orlicz] with x htx hzx
    rwa [hzx]
  refine ⟨z, φ, hφ, ?_⟩
  simpa only [OrliczW1Phi0.valL_apply] using tendsto_orliczSpace_of_valleePoussin
    (B := Φ) hΔ (fun n ↦ OrliczW1Phi0.val (u (φ n))) hz_mem_orlicz hae_z
    hΦs.continuous (fun t _ ↦ hΦs.nonneg t)
    (eventually_atTop.2 ⟨1, fun t ht ↦ hΦs.pos_of_ne_zero (by linarith)⟩)
    hdom hint_u hCvp_nn hC_bound

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
private lemma coeFn_toOrliczSpace_add {G : Type*} [NormedAddCommGroup G] {ν : Measure E}
    {Ψ : ℝ → ℝ} [Fact (IsNFunction Ψ)] {f g : E → G}
    (hf : MemOrlicz (toYoungFunction Ψ) f ν) (hg : MemOrlicz (toYoungFunction Ψ) g ν) :
    ⇑(hf.toOrliczSpace f + hg.toOrliczSpace g) =ᵐ[ν] fun x ↦ f x + g x := by
  let xf := hf.toOrliczSpace f
  let xg := hg.toOrliczSpace g
  change ⇑(xf + xg) =ᵐ[ν] fun x ↦ f x + g x
  filter_upwards [OrliczSpace.coeFn_add xf xg,
    OrliczSpace.coeFn_toOrliczSpace hf, OrliczSpace.coeFn_toOrliczSpace hg] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
private lemma coeFn_toOrliczSpace_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ν : Measure E} {Ψ : ℝ → ℝ} [Fact (IsNFunction Ψ)] (r : ℝ) {f : E → G}
    (hf : MemOrlicz (toYoungFunction Ψ) f ν) :
    ⇑(r • hf.toOrliczSpace f) =ᵐ[ν] fun x ↦ r • f x := by
  let xf := hf.toOrliczSpace f
  change ⇑(r • xf) =ᵐ[ν] fun x ↦ r • f x
  filter_upwards [OrliczSpace.coeFn_smul r xf,
    OrliczSpace.coeFn_toOrliczSpace hf] with x h1 h2
  rw [h1, Pi.smul_apply, h2]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
private lemma orliczOfDom_mem_and_norm {ν : Measure E} [IsFiniteMeasure ν]
    {A B : ℝ → ℝ} [hA : Fact (IsNFunction A)] [hB : Fact (IsNFunction B)]
    (hdom : Tendsto (fun t ↦ B t / A t) atTop (𝓝 0)) :
    ∃ K : ℝ, 0 < K ∧ ∀ f : OrliczSpace ℝ A ν,
      MemOrlicz (toYoungFunction B) (f : E → ℝ) ν ∧
        eLuxemburgNorm (toYoungFunction B) (f : E → ℝ) ν ≤ ENNReal.ofReal K * ‖f‖ₑ := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
    (hdom.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let T : ℝ := max T₀ 1
  have hT_pos : 0 < T := zero_lt_one.trans_le (le_max_right T₀ 1)
  let M : ℝ := (ν univ).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  let K : ℝ := max 2 (2 * B T * (M + 1))
  have hK_ge2 : 2 ≤ K := le_max_left 2 _
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun f ↦ ?_⟩
  have haesm : AEStronglyMeasurable (f : E → ℝ) ν := OrliczSpace.aestronglyMeasurable f
  have hB_scale : ∀ s ≥ 0, B (s / K) ≤ K⁻¹ * B s := fun s hs ↦ by
    have hKinv0 : 0 ≤ K⁻¹ := inv_nonneg.2 hK_pos.le
    have hKinv1 : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hconv := hB.out.convexOn.2 (Set.mem_univ s) (Set.mem_univ (0 : ℝ)) hKinv0
      (sub_nonneg.2 hKinv1) (add_sub_cancel _ _)
    simp only [smul_eq_mul, hB.out.map_zero, mul_zero, add_zero] at hconv
    rw [div_eq_inv_mul]; exact hconv
  let Knn : ℝ≥0 := K.toNNReal
  have hKnn_coe : (Knn : ℝ) = K := Real.coe_toNNReal K hK_pos.le
  have hKnn_pos : 0 < Knn := NNReal.coe_pos.1 (hKnn_coe.symm ▸ hK_pos)
  have h_eLux : eLuxemburgNorm (toYoungFunction B) (f : E → ℝ) ν ≤ ENNReal.ofReal K * ‖f‖ₑ := by
    rw [← ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.2 hK_pos).ne' ENNReal.ofReal_ne_top,
      OrliczSpace.enorm_def, eLuxemburgNorm_def (toYoungFunction A)]
    refine le_iInf₂ fun r (hr_pos : 0 < r) ↦ le_iInf fun hr_int ↦ ?_
    have hr_int_B : ∫⁻ x, toYoungFunction B (‖f x‖₊ / (Knn * r)) ∂ν ≤ 1 := by
      have hpt : ∀ x, toYoungFunction B (‖f x‖₊ / (Knn * r)) ≤
          ENNReal.ofReal (1 / 2) * toYoungFunction A (‖f x‖₊ / r) +
            ENNReal.ofReal (1 / (2 * (M + 1))) := fun x ↦ by
        rw [toYoungFunction_apply, toYoungFunction_apply, NNReal.coe_div, NNReal.coe_div,
          NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, hKnn_coe]
        set s : ℝ := |f x| / (r : ℝ)
        have hs_nn : 0 ≤ s := div_nonneg (abs_nonneg _) (NNReal.coe_nonneg _)
        have hdiv_eq : |f x| / (K * (r : ℝ)) = s / K := by ring
        rw [hdiv_eq]
        have hreal : B (s / K) ≤ (1 / 2) * A s + 1 / (2 * (M + 1)) := by
          rcases le_or_gt s T with hsT | hsT
          · calc B (s / K) ≤ K⁻¹ * B s := hB_scale s hs_nn
              _ ≤ K⁻¹ * B T := mul_le_mul_of_nonneg_left
                  (hB.out.strictMonoOn_Ici.monotoneOn hs_nn hT_pos.le hsT) (inv_nonneg.2 hK_pos.le)
              _ ≤ 1 / (2 * (M + 1)) := by
                  rw [inv_mul_eq_div, div_le_div_iff₀ hK_pos (by positivity)]
                  have hK2 : 2 * B T * (M + 1) ≤ K := le_max_right 2 _
                  linarith
              _ ≤ (1 / 2) * A s + 1 / (2 * (M + 1)) :=
                  le_add_of_nonneg_left (mul_nonneg (by positivity) (hA.out.nonneg s))
          · have h1 : B (s / K) ≤ K⁻¹ * B s := hB_scale s hs_nn
            have h2 : K⁻¹ * B s ≤ (1 / 2) * B s :=
              mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ (by norm_num) (by linarith))
                (hB.out.nonneg s)
            have h3 : B s / A s ≤ 1 / 2 := hT₀ s ((le_max_left T₀ 1).trans hsT.le)
            have hAs_pos : 0 < A s := hA.out.pos_of_ne_zero (by linarith)
            have h4 : B s ≤ (1 / 2) * A s := (div_le_iff₀ hAs_pos).1 h3
            have h_pos2 : 0 ≤ (1 : ℝ) / (2 * (M + 1)) := by positivity
            linarith
        refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
        rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (hA.out.nonneg _)) (by positivity),
          ENNReal.ofReal_mul (by positivity)]
      calc ∫⁻ x, toYoungFunction B (‖f x‖₊ / (Knn * r)) ∂ν
          ≤ ∫⁻ x, (ENNReal.ofReal (1 / 2) * toYoungFunction A (‖f x‖₊ / r) +
              ENNReal.ofReal (1 / (2 * (M + 1)))) ∂ν :=
            lintegral_mono hpt
        _ = ENNReal.ofReal (1 / 2) * ∫⁻ x, toYoungFunction A (‖f x‖₊ / r) ∂ν +
              ENNReal.ofReal (1 / (2 * (M + 1))) * ν univ := by
            rw [lintegral_add_right _ measurable_const,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const]
        _ ≤ ENNReal.ofReal (1 / 2) * 1 +
              ENNReal.ofReal (1 / (2 * (M + 1))) * ENNReal.ofReal M := by
            refine add_le_add (mul_le_mul_of_nonneg_left hr_int zero_le) ?_
            rw [ENNReal.ofReal_toReal (measure_ne_top ν univ)]
        _ ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
            refine add_le_add (mul_one _).le ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
        _ = 1 := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num
    have h1 := (eLuxemburgNorm_le_coe_iff hB.out.isYoungFunction haesm
      (mul_pos hKnn_pos hr_pos)).2 hr_int_B
    rw [ENNReal.coe_mul] at h1
    exact (ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.2 hK_pos).ne' ENNReal.ofReal_ne_top).2 h1
  have hlt : eLuxemburgNorm (toYoungFunction B) (f : E → ℝ) ν < ∞ := by
    rw [OrliczSpace.enorm_def] at h_eLux
    exact h_eLux.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (OrliczSpace.eLuxemburgNorm_lt_top f))
  exact ⟨memOrlicz_iff.2 ⟨haesm, hlt⟩, h_eLux⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private def orliczOfDomCLM {ν : Measure E} [IsFiniteMeasure ν]
    (A B : ℝ → ℝ) [hA : Fact (IsNFunction A)] [hB : Fact (IsNFunction B)]
    (hdom : Tendsto (fun t ↦ B t / A t) atTop (𝓝 0)) :
    OrliczSpace ℝ A ν →L[ℝ] OrliczSpace ℝ B ν :=
  let hSpec := orliczOfDom_mem_and_norm (ν := ν) hdom
  let K : ℝ := Classical.choose hSpec
  let hK_pos : 0 < K := (Classical.choose_spec hSpec).1
  let hSpec2 := (Classical.choose_spec hSpec).2
  let L : OrliczSpace ℝ A ν →ₗ[ℝ] OrliczSpace ℝ B ν :=
    { toFun := fun f ↦ (hSpec2 f).1.toOrliczSpace (f : E → ℝ)
      map_add' := fun f g ↦ OrliczSpace.ext (by
        filter_upwards [OrliczSpace.coeFn_toOrliczSpace (hSpec2 (f + g)).1,
          coeFn_toOrliczSpace_add (hSpec2 f).1 (hSpec2 g).1,
          OrliczSpace.coeFn_add f g] with x h1 h2 h3
        rw [h1, h2, h3, Pi.add_apply])
      map_smul' := fun r f ↦ OrliczSpace.ext (by
        filter_upwards [OrliczSpace.coeFn_toOrliczSpace (hSpec2 (r • f)).1,
          coeFn_toOrliczSpace_smul r (hSpec2 f).1,
          OrliczSpace.coeFn_smul r f] with x h1 h2 h3
        rw [RingHom.id_apply, h1, h2, h3, Pi.smul_apply]) }
  L.mkContinuous K fun f ↦ by
    change ‖(hSpec2 f).1.toOrliczSpace (f : E → ℝ)‖ ≤ K * ‖f‖
    rw [OrliczSpace.norm_toOrliczSpace (hSpec2 f).1, OrliczSpace.norm_def, luxemburgNorm_def]
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK_pos.le (norm_nonneg f)) ?_
    have h2 := (hSpec2 f).2
    rw [OrliczSpace.enorm_def] at h2
    rw [ENNReal.ofReal_mul hK_pos.le, luxemburgNorm_def,
      ENNReal.ofReal_toReal (OrliczSpace.eLuxemburgNorm_lt_top f).ne]
    exact h2

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
private lemma coeFn_orliczOfDomCLM {ν : Measure E} [IsFiniteMeasure ν]
    (A B : ℝ → ℝ) [hA : Fact (IsNFunction A)] [hB : Fact (IsNFunction B)]
    (hdom : Tendsto (fun t ↦ B t / A t) atTop (𝓝 0))
    (f : OrliczSpace ℝ A ν) :
    ⇑(orliczOfDomCLM (ν := ν) A B hdom f) =ᵐ[ν] f := by
  dsimp [orliczOfDomCLM]; exact OrliczSpace.coeFn_toOrliczSpace _

/-- **Cianchi general target-Orlicz embedding on `OrliczW1Phi0 E Φ μ Ω`**.
When `2 ≤ Module.finrank ℝ E`, `Ω` is bounded, `HasScalingBounds Φ ℓ m` holds with `0 < ℓ ≤ m < N`,
and `B` is an `N`-function dominated at infinity by the Sobolev conjugate `sobolevConjugate N Φ`
(`Tendsto (fun t ↦ B t / sobolevConjugate N Φ t) atTop (𝓝 0)`), the value map embeds continuously
into `OrliczSpace ℝ B (μ.restrict Ω)`. -/
def OrliczW1Phi0.toOrliczL {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    (B : ℝ → ℝ) [Fact (IsNFunction B)]
    (hdom : Tendsto (fun t ↦ B t / sobolevConjugate (Module.finrank ℝ E) Φ t) atTop (𝓝 0)) :
    OrliczW1Phi0 E Φ μ Ω →L[ℝ] OrliczSpace ℝ B (μ.restrict Ω) :=
  have : Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ)) :=
    ⟨isNFunction_sobolevConjugate hΦ.out hℓ hℓm hmN hsc⟩
  have : IsFiniteMeasure (μ.restrict (Ω : Set E)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩ.measure_lt_top⟩
  (orliczOfDomCLM (ν := μ.restrict Ω) (sobolevConjugate (Module.finrank ℝ E) Φ) B hdom).comp
    (OrliczW1Phi0.sobolevEmbeddingL hN hℓ hℓm hmN hsc)

/-- The Cianchi target-Orlicz embedding `OrliczW1Phi0.toOrliczL` agrees `μ.restrict Ω`-almost
everywhere with the underlying value representative `OrliczW1Phi0.val u`. -/
theorem OrliczW1Phi0.coeFn_toOrliczL {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    (B : ℝ → ℝ) [Fact (IsNFunction B)]
    (hdom : Tendsto (fun t ↦ B t / sobolevConjugate (Module.finrank ℝ E) Φ t) atTop (𝓝 0))
    (u : OrliczW1Phi0 E Φ μ Ω) :
    ⇑(OrliczW1Phi0.toOrliczL hΩ hN hℓ hℓm hmN hsc B hdom u) =ᵐ[μ.restrict Ω]
      OrliczW1Phi0.val u := by
  have : Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ)) :=
    ⟨isNFunction_sobolevConjugate hΦ.out hℓ hℓm hmN hsc⟩
  have : IsFiniteMeasure (μ.restrict (Ω : Set E)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩ.measure_lt_top⟩
  rw [OrliczW1Phi0.toOrliczL, ContinuousLinearMap.comp_apply]
  exact (coeFn_orliczOfDomCLM (ν := μ.restrict Ω) _ B hdom _).trans
    (OrliczW1Phi0.coeFn_sobolevEmbeddingL_ae hN hℓ hℓm hmN hsc u)

/-- **Cianchi's general target-Orlicz compact embedding on `OrliczW1Phi0 E Φ μ Ω`**: for any
`N`-function `B` satisfying `Δ₂` and `B(t) / Φ_*(t) → 0` as `t → ∞`, the continuous embedding
`OrliczW1Phi0.toOrliczL` into `OrliczSpace ℝ B (μ.restrict Ω)` is a compact linear operator. -/
theorem OrliczW1Phi0.isCompactOperator_toOrliczL {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E))
    {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    (B : ℝ → ℝ) [hB : Fact (IsNFunction B)]
    (hΔ_B : SatisfiesDelta2 (toYoungFunction B))
    (hdom : Tendsto (fun t ↦ B t / sobolevConjugate (Module.finrank ℝ E) Φ t) atTop (𝓝 0)) :
    IsCompactOperator (OrliczW1Phi0.toOrliczL (E := E) (Φ := Φ) (μ := μ)
      hΩ hN hℓ hℓm hmN hsc B hdom) := by
  let T := OrliczW1Phi0.toOrliczL (E := E) (Φ := Φ) (μ := μ) hΩ hN hℓ hℓm hmN hsc B hdom
  set Φs := sobolevConjugate (Module.finrank ℝ E) Φ
  have hΦs : IsNFunction Φs := isNFunction_sobolevConjugate hΦ.out hℓ hℓm hmN hsc
  have hμΩ : (μ.restrict (Ω : Set E)) univ < ∞ := by
    simpa [Measure.restrict_apply_univ] using hΩ.measure_lt_top
  have : IsFiniteMeasure (μ.restrict (Ω : Set E)) := ⟨hμΩ⟩
  refine isCompactOperator_seq_of_clm T fun u hu_le ↦ ?_
  obtain ⟨z₀, φ, hφ, hz₀_meas, hae_u, hint_u, hint_z, C_vp, hCvp_nn, hC_bound⟩ :=
    OrliczW1Phi0.exists_subseq_ae_and_modular_bound hN hℓ hℓm hmN hsc u hu_le
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hdom.eventually (eventually_le_nhds zero_lt_one))
  let T₁ : ℝ := max T₀ 1
  have hT₁_ge1 : 1 ≤ T₁ := le_max_right T₀ 1
  have hz_mem : MemOrlicz (toYoungFunction B) z₀ (μ.restrict Ω) := by
    refine memOrlicz_of_integrable_comp_norm (Φ := B) hΔ_B hz₀_meas ?_
    refine ((integrable_const (B T₁)).add hint_z).mono'
      (hB.out.continuous.comp_aestronglyMeasurable hz₀_meas.norm)
      (Eventually.of_forall fun x ↦ ?_)
    have hnx : 0 ≤ ‖z₀ x‖ := norm_nonneg _
    rw [Real.norm_of_nonneg (hB.out.nonneg _)]
    rcases le_or_gt ‖z₀ x‖ T₁ with hx1 | hx1
    · exact (hB.out.strictMonoOn_Ici.monotoneOn hnx (zero_le_one.trans hT₁_ge1) hx1).trans
        (le_add_of_nonneg_right (hΦs.nonneg _))
    · have hdiv := hT₀ ‖z₀ x‖ ((le_max_left T₀ 1).trans hx1.le)
      have hpos : 0 < Φs ‖z₀ x‖ := hΦs.pos_of_ne_zero (by linarith)
      rw [div_le_one hpos] at hdiv
      exact hdiv.trans (le_add_of_nonneg_of_le (hB.out.nonneg T₁) le_rfl)
  let z : OrliczSpace ℝ B (μ.restrict Ω) := hz_mem.toOrliczSpace z₀
  have hae_T : ∀ n, ⇑(T (u (φ n))) =ᵐ[μ.restrict Ω] OrliczW1Phi0.val (u (φ n)) := fun n ↦
    OrliczW1Phi0.coeFn_toOrliczL hΩ hN hℓ hℓm hmN hsc B hdom (u (φ n))
  have hae_z : ∀ᵐ x ∂μ.restrict Ω,
      Tendsto (fun n ↦ T (u (φ n)) x) atTop (𝓝 (z x)) := by
    filter_upwards [hae_u, ae_all_iff.2 hae_T, OrliczSpace.coeFn_toOrliczSpace hz_mem] with
      x htx hfx hzx
    rw [hzx]; exact htx.congr fun n ↦ (hfx n).symm
  refine ⟨z, φ, hφ, tendsto_orliczSpace_of_valleePoussin
    (B := B) hΔ_B (fun n ↦ T (u (φ n))) hz_mem hae_z
    hΦs.continuous (fun t _ ↦ hΦs.nonneg t)
    (eventually_atTop.2 ⟨1, fun t ht ↦ hΦs.pos_of_ne_zero (by linarith)⟩)
    hdom
    (fun n ↦ (hint_u n).congr ((hae_T n).symm.mono fun x hx ↦ by
      dsimp only [T, Φs] at hx ⊢; rw [hx]))
    hCvp_nn
    (fun n ↦ by
      have hint_eq : (∫ x, Φs ‖(T (u (φ n)) : E → ℝ) x‖ ∂(μ.restrict Ω)) =
          ∫ x, Φs ‖OrliczW1Phi0.val (u (φ n)) x‖ ∂(μ.restrict Ω) :=
        integral_congr_ae ((hae_T n).mono fun x hx ↦ by
          dsimp only [T, Φs] at hx ⊢; rw [hx])
      rw [hint_eq]; exact hC_bound n)⟩

/-- **Cianchi general target-Orlicz embedding on `OrliczW1Phi0Grad E Φ μ Ω`**. -/
def OrliczW1Phi0Grad.toOrliczL {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    (B : ℝ → ℝ) [Fact (IsNFunction B)]
    (hdom : Tendsto (fun t ↦ B t / sobolevConjugate (Module.finrank ℝ E) Φ t) atTop (𝓝 0)) :
    OrliczW1Phi0Grad E Φ μ Ω →L[ℝ] OrliczSpace ℝ B (μ.restrict Ω) :=
  let _ : Nontrivial E := Module.finrank_pos_iff.1 (zero_lt_two.trans_le hN)
  (OrliczW1Phi0.toOrliczL hΩ hN hℓ hℓm hmN hsc B hdom).comp
    (OrliczW1Phi0Grad.toOrliczW1Phi0CLE hΩ).toContinuousLinearMap

/-- The gradient-normed Cianchi target-Orlicz embedding `OrliczW1Phi0Grad.toOrliczL` agrees
`μ.restrict Ω`-almost everywhere with `OrliczW1Phi0.val u.toOrliczW1Phi0`. -/
theorem OrliczW1Phi0Grad.coeFn_toOrliczL {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    (B : ℝ → ℝ) [Fact (IsNFunction B)]
    (hdom : Tendsto (fun t ↦ B t / sobolevConjugate (Module.finrank ℝ E) Φ t) atTop (𝓝 0))
    (u : OrliczW1Phi0Grad E Φ μ Ω) :
    ⇑(OrliczW1Phi0Grad.toOrliczL hΩ hN hℓ hℓm hmN hsc B hdom u) =ᵐ[μ.restrict Ω]
      OrliczW1Phi0.val u.toOrliczW1Phi0 := by
  let _ : Nontrivial E := Module.finrank_pos_iff.1 (zero_lt_two.trans_le hN)
  rw [OrliczW1Phi0Grad.toOrliczL, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, OrliczW1Phi0Grad.toOrliczW1Phi0CLE_apply]
  exact OrliczW1Phi0.coeFn_toOrliczL hΩ hN hℓ hℓm hmN hsc B hdom u.toOrliczW1Phi0

/-- **Cianchi's general target-Orlicz compact embedding on `OrliczW1Phi0Grad E Φ μ Ω`**. -/
theorem OrliczW1Phi0Grad.isCompactOperator_toOrliczL {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E))
    {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    (B : ℝ → ℝ) [Fact (IsNFunction B)]
    (hΔ_B : SatisfiesDelta2 (toYoungFunction B))
    (hdom : Tendsto (fun t ↦ B t / sobolevConjugate (Module.finrank ℝ E) Φ t) atTop (𝓝 0)) :
    IsCompactOperator (OrliczW1Phi0Grad.toOrliczL (E := E) (Φ := Φ) (μ := μ)
      hΩ hN hℓ hℓm hmN hsc B hdom) := by
  let _ : Nontrivial E := Module.finrank_pos_iff.1 (zero_lt_two.trans_le hN)
  exact (OrliczW1Phi0.isCompactOperator_toOrliczL hΩ hN hℓ hℓm hmN hsc B hΔ_B hdom).comp_clm
    (OrliczW1Phi0Grad.toOrliczW1Phi0CLE hΩ).toContinuousLinearMap

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
private lemma integrable_abs_rpow_of_lp {ν : Measure E} {r : ℝ} (hr : 0 < r)
    [Fact (1 ≤ ENNReal.ofReal r)] (g : Lp ℝ (ENNReal.ofReal r) ν) :
    Integrable (fun x ↦ |g x| ^ r) ν ∧ ∫ x, |g x| ^ r ∂ν = ‖g‖ ^ r := by
  have hg_mem : MemLp (g : E → ℝ) (ENNReal.ofReal r) ν := Lp.memLp g
  have h1 : (∫⁻ x, ‖g x‖ₑ ^ r ∂ν) = ‖g‖ₑ ^ r := by
    rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr).ne'
      ENNReal.ofReal_ne_top hg_mem.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
  have hpt : (fun x ↦ ENNReal.ofReal (|g x| ^ r)) = fun x ↦ ‖g x‖ₑ ^ r := by
    ext x
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le, ← Real.norm_eq_abs, ofReal_norm]
  have hint : Integrable (fun x ↦ |g x| ^ r) ν := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      (hg_mem.aestronglyMeasurable.norm.aemeasurable.pow_const r).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).1 ?_
    have hne : ‖g‖ₑ ≠ ∞ := by rw [Lp.eNorm_def]; exact Lp.eLpNorm_ne_top g
    have hpt2 : (fun x ↦ ENNReal.ofReal (‖g x‖ ^ r)) = fun x ↦ ‖g x‖ₑ ^ r := by
      ext x; rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le, ofReal_norm]
    rw [hpt2, h1]
    exact ENNReal.rpow_ne_top_of_nonneg hr.le hne
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (norm_nonneg g) _),
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) _),
    hpt, h1, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg g) hr.le, ofReal_norm]

/-- **Subcritical Rellich–Kondrachov compact embedding into `OrliczSpace ℝ Φ (μ.restrict Ω)`**
under global `Δ₂` and two-sided subcritical power bounds. -/
theorem OrliczW1Phi0.isCompactOperator_valL_of_pow_bounds {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hΔ : SatisfiesDelta2 (toYoungFunction Φ))
    {C₁ C₂ p q : ℝ} (hC₁ : 0 < C₁) (hp1 : 1 ≤ p) (hpN : p < (Module.finrank ℝ E : ℝ))
    (hpow_lo : ∀ t, C₁ * |t| ^ p ≤ Φ t) (hC₂ : 0 ≤ C₂)
    (hq_lt : q < sobolevConjugateExp (Module.finrank ℝ E) p)
    (hpow_hi : ∀ t ≥ 1, Φ t ≤ C₂ * t ^ q) :
    IsCompactOperator (OrliczW1Phi0.valL (E := E) (Φ := Φ) (μ := μ) (Ω := Ω)) := by
  have hμΩ : (μ.restrict (Ω : Set E)) univ < ∞ := by
    simpa [Measure.restrict_apply_univ] using hΩ.measure_lt_top
  have : IsFiniteMeasure (μ.restrict (Ω : Set E)) := ⟨hμΩ⟩
  refine isCompactOperator_seq_of_clm _ fun u hu_le ↦ ?_
  let q' : ℝ := max p ((q + sobolevConjugateExp (Module.finrank ℝ E) p) / 2)
  have hq'1 : 1 ≤ q' := hp1.trans (le_max_left _ _)
  have hq'_lt : q' < sobolevConjugateExp (Module.finrank ℝ E) p :=
    max_lt (lt_sobolevConjugateExp (zero_lt_one.trans_le hp1) hpN) (by linarith)
  have hqq' : q < q' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have : Fact (1 ≤ ENNReal.ofReal q') := ⟨ENNReal.one_le_ofReal.2 hq'1⟩
  let T := OrliczW1Phi0.toLpL (μ := μ) hΩ hC₁ hp1 hpN hpow_lo hq'1 hq'_lt.le
  obtain ⟨z_lp, _, φ₁, hφ₁, hlim_lp⟩ :=
    ((OrliczW1Phi0.isCompactOperator_toLp (μ := μ) hΩ hC₁ hp1 hpN hpow_lo hq'1
      hq'_lt).isCompact_closure_image_closedBall 1).isSeqCompact
      (fun n ↦ subset_closure ⟨u n, mem_closedBall_zero_iff.2 (hu_le n), rfl⟩)
  have hq'0 : 0 < q' := zero_lt_one.trans_le hq'1
  have ht_meas : TendstoInMeasure (μ.restrict Ω)
      (fun n ↦ (T (u (φ₁ n)) : E → ℝ)) atTop (z_lp : E → ℝ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := ENNReal.ofReal q')
      (ENNReal.ofReal_pos.2 hq'0).ne' ?_
    have hnorm : Tendsto (fun n ↦ ‖T (u (φ₁ n)) - z_lp‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hlim_lp
    have h_enorm : Tendsto (fun n ↦ ENNReal.ofReal ‖T (u (φ₁ n)) - z_lp‖) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
    refine h_enorm.congr fun n ↦ ?_
    rw [ofReal_norm, Lp.eNorm_def]
    exact eLpNorm_congr_ae (Lp.coeFn_sub (T (u (φ₁ n))) z_lp)
  obtain ⟨φ₂, hφ₂, hae⟩ := TendstoInMeasure.exists_seq_tendsto_ae ht_meas
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hae_u : ∀ᵐ x ∂μ.restrict Ω,
      Tendsto (fun n ↦ OrliczW1Phi0.val (u (φ n)) x) atTop (𝓝 (z_lp x)) := by
    have hae_eq : ∀ n, ⇑(T (u (φ n))) =ᵐ[μ.restrict Ω] OrliczW1Phi0.val (u (φ n)) := fun n ↦
      OrliczW1Phi0.coeFn_toLpL (μ := μ) hΩ hC₁ hp1 hpN hpow_lo hq'1 hq'_lt.le (u (φ n))
    filter_upwards [hae, ae_all_iff.2 hae_eq] with x htx hfx
    exact htx.congr fun n ↦ hfx n
  let Ψ : ℝ → ℝ := fun t ↦ |t| ^ q'
  have hΨ_dom : Tendsto (fun t ↦ Φ t / Ψ t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.2 hqq')).const_mul C₂)
      ((eventually_ge_atTop (1 : ℝ)).mono fun t _ ↦
        div_nonneg (hΦ.out.nonneg t) (Real.rpow_nonneg (abs_nonneg t) _))
      ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have habs : |t| = t := abs_of_nonneg ht_pos.le
    have hsub_add : q - q' + q' = q := sub_add_cancel q q'
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (by rwa [habs]) _), habs, mul_assoc,
      ← Real.rpow_add ht_pos, hsub_add]
    exact hpow_hi t ht
  have hae_lp_val : ∀ n, (T (u (φ n)) : E → ℝ) =ᵐ[μ.restrict Ω]
      OrliczW1Phi0.val (u (φ n)) := fun n ↦
    OrliczW1Phi0.coeFn_toLpL (μ := μ) hΩ hC₁ hp1 hpN hpow_lo hq'1 hq'_lt.le (u (φ n))
  have hΨ_int : ∀ n, Integrable (fun x ↦ Ψ ‖OrliczW1Phi0.val (u (φ n)) x‖) (μ.restrict Ω) :=
    fun n ↦ (integrable_abs_rpow_of_lp hq'0 (T (u (φ n)))).1.congr
      ((hae_lp_val n).mono fun x hx ↦ by simp [Ψ, hx])
  have hC_int : ∀ n, ∫ x, Ψ ‖OrliczW1Phi0.val (u (φ n)) x‖ ∂(μ.restrict Ω) ≤ ‖T‖ ^ q' :=
    fun n ↦ by
      have h1 : (∫ x, Ψ ‖OrliczW1Phi0.val (u (φ n)) x‖ ∂(μ.restrict Ω)) =
          ‖T (u (φ n))‖ ^ q' := by
        rw [← (integrable_abs_rpow_of_lp hq'0 (T (u (φ n)))).2]
        exact integral_congr_ae ((hae_lp_val n).symm.mono fun x hx ↦ by simp [Ψ, hx])
      rw [h1]
      exact Real.rpow_le_rpow (norm_nonneg _)
        ((T.le_opNorm (u (φ n))).trans (mul_le_of_le_one_right (norm_nonneg T) (hu_le (φ n))))
        hq'0.le
  have hz_mem_orlicz : MemOrlicz (toYoungFunction Φ) (z_lp : E → ℝ) (μ.restrict Ω) := by
    have hz_int_q' : Integrable (fun x ↦ |z_lp x| ^ q') (μ.restrict Ω) :=
      (integrable_abs_rpow_of_lp hq'0 z_lp).1
    refine memOrlicz_of_integrable_comp_norm hΔ (Lp.aestronglyMeasurable z_lp) ?_
    refine ((integrable_const (Φ 1)).add (hz_int_q'.const_mul C₂)).mono'
      (hΦ.out.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable z_lp).norm)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hΦ.out.nonneg _), Real.norm_eq_abs]
    rcases le_or_gt |z_lp x| 1 with hx1 | hx1
    · exact (hΦ.out.strictMonoOn_Ici.monotoneOn (abs_nonneg _) zero_le_one hx1).trans
        (le_add_of_nonneg_right (mul_nonneg hC₂ (Real.rpow_nonneg (abs_nonneg _) _)))
    · refine (hpow_hi |z_lp x| hx1.le).trans (le_add_of_nonneg_of_le (hΦ.out.nonneg 1) ?_)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1.le hqq'.le) hC₂
  let z : OrliczSpace ℝ Φ (μ.restrict Ω) := hz_mem_orlicz.toOrliczSpace (z_lp : E → ℝ)
  have hae_z : ∀ᵐ x ∂μ.restrict Ω,
      Tendsto (fun n ↦ OrliczW1Phi0.val (u (φ n)) x) atTop (𝓝 (z x)) := by
    filter_upwards [hae_u, OrliczSpace.coeFn_toOrliczSpace hz_mem_orlicz] with x htx hzx
    rwa [hzx]
  refine ⟨z, φ, hφ, ?_⟩
  simpa only [OrliczW1Phi0.valL_apply] using tendsto_orliczSpace_of_valleePoussin
    (B := Φ) hΔ (fun n ↦ OrliczW1Phi0.val (u (φ n))) hz_mem_orlicz hae_z
    (continuous_abs.rpow_const fun _ ↦ Or.inr hq'0.le)
    (fun t _ ↦ Real.rpow_nonneg (abs_nonneg t) _)
    ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ Real.rpow_pos_of_pos (by positivity) _)
    hΨ_dom hΨ_int (Real.rpow_nonneg (norm_nonneg T) _) hC_int

end DomainCompactness

end MeasureTheory
