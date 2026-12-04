/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.ResolventSpaces

import PaperLib.Analysis.StokesOseenExterior.BogovskiiRaw
import TauCeti.Analysis.Normed.Lp.SmoothApprox
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Smooth Zero-Mean Density and Approximation Transfer on Open Domains

This module proves that $C_{c,0}^\infty(\Omega)$ is dense in $L^q_0(\Omega)$ ($1 < q < \infty$) for
every open finite-measure set $\Omega \subseteq \mathbb{R}^3$ admitting a smooth compactly
supported unit-integral bump function, and establishes standalone $L^q$-limit transfer lemmas for
zero Dirichlet trace, weak divergence, and formal adjoint pairings on arbitrary sets
$\Omega \subseteq \mathbb{R}^3$.

## Main declarations

* `PaperLib.Analysis.StokesOseenExterior.tsupport_subset_of_isSmoothCompactComplexTestOn`:
  topological support inclusion for complex smooth compactly supported test functions.
* `PaperLib.Analysis.StokesOseenExterior.isSmoothCompactComplexTestOn_of_contDiff_tsupport`:
  constructor for `IsSmoothCompactComplexTestOn`.
* `PaperLib.Analysis.StokesOseenExterior.classicalGradVec3C_linear`: complex linearity of
  `classicalGradVec3C` on smooth vector fields.
* `PaperLib.Analysis.StokesOseenExterior.memLp_restrict_of_continuous_of_isBounded`:
  $L^p(\Omega)$ membership of continuous functions on bounded sets $\Omega \subseteq \mathbb{R}^3$.
* `PaperLib.Analysis.StokesOseenExterior.exists_seq_smooth_zeroMean_tendsto`: density of
  $C_{c,0}^\infty(\Omega)$ in $L^q_0(\Omega)$ with $L^q(\mathbb{R}^3)$ convergence to the
  zero-extended datum.
* `PaperLib.Analysis.StokesOseenExterior.hasZeroDirichletTraceOn_of_smooth_approx`: zero Dirichlet
  trace transfer from $W^{1,q}(\Omega)$-convergent smooth compactly supported approximants.
* `PaperLib.Analysis.StokesOseenExterior.divOfGrad_ae_eq_of_smooth_approx`: weak divergence transfer
  from $L^q(\Omega)$-convergent approximants.
* `PaperLib.Analysis.StokesOseenExterior.integral_eq_adjoint_of_smooth_approx`: formal adjoint
  pairing transfer from $L^q(\Omega)$-convergent approximants.
-/

public section

noncomputable section

namespace PaperLib.Analysis.StokesOseenExterior

open MeasureTheory Metric Set Filter Topology TauCeti.PDE
open scoped ContDiff ENNReal NNReal Real InnerProductSpace

/-! ### Smooth Test Helpers and Classical Gradient Linearity -/

/-- A smooth compactly supported complex test function on `U` has topological support in `U`. -/
lemma tsupport_subset_of_isSmoothCompactComplexTestOn {U : Set Euclid3}
    {h : Euclid3 → ℂ} (hh : IsSmoothCompactComplexTestOn U h) : tsupport h ⊆ U := by
  have hsub : Function.support h ⊆
      tsupport (fun x ↦ (h x).re) ∪ tsupport (fun x ↦ (h x).im) := by
    intro x hx; rw [Function.mem_support] at hx; by_contra hnot; apply hx
    exact Complex.ext
      (image_eq_zero_of_notMem_tsupport (f := fun x ↦ (h x).re) fun hm ↦ hnot (Or.inl hm))
      (image_eq_zero_of_notMem_tsupport (f := fun x ↦ (h x).im) fun hm ↦ hnot (Or.inr hm))
  exact (closure_minimal hsub ((isClosed_tsupport _).union (isClosed_tsupport _))).trans
    (union_subset hh.1.2.2 hh.2.2.2)

/-- Construct `IsSmoothCompactComplexTestOn U h` from smoothness and compact support inside `U`. -/
lemma isSmoothCompactComplexTestOn_of_contDiff_tsupport {U : Set Euclid3}
    {h : Euclid3 → ℂ} (hcs : HasCompactSupport h) (hcd : ContDiff ℝ ∞ h)
    (hsub : tsupport h ⊆ U) : IsSmoothCompactComplexTestOn U h := by
  rw [isSmoothCompactComplexTestOn_iff]
  refine ⟨⟨hcs.comp_left Complex.zero_re, Complex.reCLM.contDiff.comp hcd, ?_⟩,
    ⟨hcs.comp_left Complex.zero_im, Complex.imCLM.contDiff.comp hcd, ?_⟩⟩
  · exact (closure_mono fun x hx ↦ by
      rw [Function.mem_support] at hx ⊢; intro h0; exact hx (by simp [h0])).trans hsub
  · exact (closure_mono fun x hx ↦ by
      rw [Function.mem_support] at hx ⊢; intro h0; exact hx (by simp [h0])).trans hsub

/-- Complex linearity of `classicalGradVec3C` on smooth vector fields. -/
lemma classicalGradVec3C_linear (c₁ c₂ : ℂ) {u₁ u₂ : Euclid3 → Vec3C}
    (hu₁ : ContDiff ℝ ∞ u₁) (hu₂ : ContDiff ℝ ∞ u₂) :
    classicalGradVec3C (c₁ • u₁ + c₂ • u₂) =
      c₁ • classicalGradVec3C u₁ + c₂ • classicalGradVec3C u₂ := by
  have hdiff : ∀ {u : Euclid3 → Vec3C}, ContDiff ℝ ∞ u →
      ∀ (x : Euclid3) (j : Fin 3), DifferentiableAt ℝ (fun y ↦ u y j) x := fun hu x j ↦
    (((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j).contDiff.comp hu).differentiable
      (by simp)).differentiableAt
  have hcd_sum : ContDiff ℝ ∞ (c₁ • u₁ + c₂ • u₂) :=
    (hu₁.const_smul c₁).add (hu₂.const_smul c₂)
  ext x ⟨j, k⟩
  simp only [Pi.add_apply, Pi.smul_apply, WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul]
  rw [classicalGradVec3C_eq_partialDerivComplex (hdiff hcd_sum x) j k,
    classicalGradVec3C_eq_partialDerivComplex (hdiff hu₁ x) j k,
    classicalGradVec3C_eq_partialDerivComplex (hdiff hu₂ x) j k]
  have hf1 : HasFDerivAt (fun y : Euclid3 ↦ c₁ * u₁ y j)
      (c₁ • fderiv ℝ (fun y ↦ u₁ y j) x) x :=
    (hdiff hu₁ x j).hasFDerivAt.const_mul c₁
  have hf2 : HasFDerivAt (fun y : Euclid3 ↦ c₂ * u₂ y j)
      (c₂ • fderiv ℝ (fun y ↦ u₂ y j) x) x :=
    (hdiff hu₂ x j).hasFDerivAt.const_mul c₂
  have heq : (fun y : Euclid3 ↦ (c₁ • u₁ + c₂ • u₂) y j) =
      (fun y ↦ c₁ * u₁ y j) + (fun y ↦ c₂ * u₂ y j) := by
    ext y; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq, partialDerivComplex_apply, (hf1.add hf2).fderiv]
  simp [partialDerivComplex_apply, smul_eq_mul]

private lemma norm_coord_le_piLp {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) (i : ι) :
    ‖v i‖ ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v i

private lemma enorm_coord_le_piLp {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) (i : ι) :
    ‖v i‖ₑ ≤ ‖v‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_coord_le_piLp v i)

private lemma eLpNorm_finsetSum_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} (hp1 : 1 ≤ p) {ι : Type*} (s : Finset ι) (f : ι → α → E) :
    eLpNorm (fun x ↦ ∑ i ∈ s, f i x) p μ ≤ ∑ i ∈ s, eLpNorm (f i) p μ := by
  have heq : (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by ext x; simp
  rw [heq]
  exact eLpNorm_sum_le hp1

private lemma eLpNorm_piLp_le_sum {ι : Type*} [Fintype ι] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {μ : Measure Euclid3} {f : Euclid3 → PiLp 2 (fun _ : ι ↦ ℂ)}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ≤ ∑ a : ι, eLpNorm (fun x ↦ f x a) p μ := by
  have hsq_le : ∀ (s : Finset ι) (g : ι → ℝ), (∀ a ∈ s, 0 ≤ g a) →
      ∑ a ∈ s, (g a) ^ 2 ≤ (∑ a ∈ s, g a) ^ 2 := by
    intro s g hg
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
      have ha0 : 0 ≤ g a := hg a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∑ b ∈ s, g b :=
        Finset.sum_nonneg fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
      have hih := ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
      nlinarith
  have hle : eLpNorm f p μ ≤ eLpNorm (fun x ↦ ∑ a : ι, ‖f x a‖) p μ :=
    eLpNorm_mono_eNorm hf fun x ↦ by
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), PiLp.norm_eq_of_L2]
      exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
        hsq_le Finset.univ (fun a ↦ ‖f x a‖) fun _ _ ↦ norm_nonneg _⟩
  have hsum : eLpNorm (fun x ↦ ∑ a : ι, ‖f x a‖) p μ ≤
      ∑ a : ι, eLpNorm (fun x ↦ ‖f x a‖) p μ :=
    eLpNorm_finsetSum_le hp1 Finset.univ (fun a x ↦ ‖f x a‖)
  refine hle.trans (hsum.trans (le_of_eq ?_))
  exact Finset.sum_congr rfl fun a _ ↦
    eLpNorm_norm (fun x ↦ f x a)
      ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) a).comp_aestronglyMeasurable hf)

/-- A continuous function on `ℝ^3` belongs to `L^p(Ω)` for every bounded set `Ω` and every
exponent `p : ℝ≥0∞`. -/
lemma memLp_restrict_of_continuous_of_isBounded {E : Type*} [NormedAddCommGroup E]
    {Ω : Set Euclid3} (hΩ : Bornology.IsBounded Ω) {f : Euclid3 → E}
    (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict Ω) := by
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall (0 : Euclid3)
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : Euclid3) R)) :=
    ⟨by simp [measure_closedBall_lt_top]⟩
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : Euclid3) R).exists_bound_of_continuousOn hf.continuousOn
  exact (MemLp.of_bound hf.aestronglyMeasurable M
    (ae_restrict_of_forall_mem isClosed_closedBall.measurableSet hM)).mono_measure
    (Measure.restrict_mono hR le_rfl)

/-! ### Density of $C_{c,0}^\infty(\Omega)$ in $L^q_0(\Omega)$ -/

/-- Every zero-mean $h \in L^q(\Omega)$ ($1 < q < \infty$) on an open finite-measure set
$\Omega \subseteq \mathbb{R}^3$ admitting a smooth compactly supported unit-integral bump function
$b$ is approximated in $L^q(\mathbb{R}^3)$ (after extension by zero outside $\Omega$) by a
sequence $g_n \in C_{c,0}^\infty(\Omega)$. -/
theorem exists_seq_smooth_zeroMean_tendsto {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (hΩ_fin : volume Ω < ⊤) {b : Euclid3 → ℝ} (hb : IsSmoothCompactSupportedOn Ω b)
    (hb_int : ∫ y : Euclid3, b y = 1) {q : ℝ} (hq : 1 < q) {h : Euclid3 → ℂ}
    (hmean : IsZeroMeanOn Ω h)
    (hh : MemLp h (ENNReal.ofReal q) (volume.restrict Ω)) :
    ∃ g : ℕ → Euclid3 → ℂ,
      (∀ n, IsSmoothCompactComplexTestOn Ω (g n)) ∧
      (∀ n, IsZeroMeanOn Ω (g n)) ∧
      Tendsto (fun n ↦ eLpNorm (Ω.indicator h - g n) (ENNReal.ofReal q) volume)
        atTop (𝓝 0) := by
  let p : ℝ≥0∞ := ENNReal.ofReal q
  let μΩ : Measure Euclid3 := volume.restrict Ω
  have hΩ_meas : MeasurableSet Ω := hΩ.measurableSet
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqsub : 0 < q - 1 := sub_pos.mpr hq
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr hq.le
  have hp_ne_top : p ≠ ⊤ := ENNReal.ofReal_ne_top
  let q' : ℝ := q / (q - 1)
  let p' : ℝ≥0∞ := ENNReal.ofReal q'
  have hconj : p'.HolderConjugate p := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos (div_pos hq0 hqsub),
      ← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hsum : q'⁻¹ + q⁻¹ = 1 := by dsimp only [q']; field_simp [hq0.ne', hqsub.ne']; ring
    rw [hsum, ENNReal.ofReal_one]
  have : p'.HolderConjugate p := hconj
  let h0 : Euclid3 → ℂ := Ω.indicator h
  have hh0 : MemLp h0 p volume := (memLp_indicator_iff_restrict hΩ_meas.nullMeasurableSet).mpr hh
  let K : ℕ → Set Euclid3 := fun m ↦
    closedBall (0 : Euclid3) ((m : ℝ) + 1) ∩
      ⋂ y ∈ Ωᶜ, {x : Euclid3 | ((m : ℝ) + 1)⁻¹ ≤ dist x y}
  have hK_closed : ∀ m : ℕ, IsClosed (K m) := fun m ↦
    isClosed_closedBall.inter (isClosed_biInter fun _ _ ↦
      isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hK_sub : ∀ m : ℕ, K m ⊆ Ω := fun m x hx ↦ by
    by_contra hxΩ
    have hle : ((m : ℝ) + 1)⁻¹ ≤ dist x x := mem_iInter₂.mp hx.2 x hxΩ
    rw [dist_self] at hle
    exact not_lt_of_ge hle (by positivity)
  have hK_tend : Tendsto (fun m ↦ eLpNorm ((K m).indicator h0 - h0) p volume) atTop (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto hp_ne_top
      (Eventually.of_forall fun m ↦
        (hh0.indicator (hK_closed m).measurableSet.nullMeasurableSet).aestronglyMeasurable)
      hh0 (C := 1) (Eventually.of_forall fun m ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · by_cases hx : x ∈ K m
      · simp [indicator_of_mem hx]
      · simp [indicator_of_notMem hx]
    · by_cases hxΩ : x ∈ Ω
      · obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hΩ x hxΩ
        have h_inv : ∀ᶠ m : ℕ in atTop, ((m : ℝ) + 1)⁻¹ ≤ r :=
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).eventually
            (Iic_mem_nhds hr_pos)
        have h_norm : ∀ᶠ m : ℕ in atTop, ‖x‖ ≤ (m : ℝ) + 1 :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually
            (Ici_mem_atTop ‖x‖)
        exact tendsto_const_nhds.congr' ((h_inv.and h_norm).mono fun m ⟨hm_inv, hm_norm⟩ ↦ by
          have hxK : x ∈ K m := by
            refine ⟨by simpa [mem_closedBall, dist_zero_right] using hm_norm, ?_⟩
            refine mem_iInter₂.mpr fun y hyΩ ↦ hm_inv.trans ?_
            by_contra hlt
            push Not at hlt
            exact hyΩ (hr_ball (by simpa [mem_ball, dist_comm] using hlt))
          simp [indicator_of_mem hxK])
      · refine tendsto_const_nhds.congr fun m ↦ ?_
        have hxK : x ∉ K m := fun hm ↦ hxΩ (hK_sub m hm)
        simp [indicator_of_notMem hxK, h0, indicator_of_notMem hxΩ]
  let cV : ℝ≥0∞ := volume Ω ^ (1 / q')
  have hcV_ne : cV ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) hΩ_fin.ne).ne
  have hb_mem : MemLp (fun x : Euclid3 ↦ (b x : ℂ)) p volume :=
    (Complex.continuous_ofReal.comp hb.2.1.continuous).memLp_of_hasCompactSupport
      (hb.1.comp_left Complex.ofReal_zero)
  let Mb : ℝ := (eLpNorm (fun x : Euclid3 ↦ (b x : ℂ)) p volume).toReal + 1
  have hMb_pos : 0 < Mb := by dsimp only [Mb]; positivity
  let Kcorr : ℝ := 1 + cV.toReal * Mb
  have hKcorr_pos : 0 < Kcorr := by
    have h1 : 0 ≤ cV.toReal := ENNReal.toReal_nonneg
    dsimp only [Kcorr]; positivity
  have hstep : ∀ ε : ℝ, 0 < ε → ∃ g : Euclid3 → ℂ,
      IsSmoothCompactComplexTestOn Ω g ∧ IsZeroMeanOn Ω g ∧
        eLpNorm (h0 - g) p volume ≤ ENNReal.ofReal ε := by
    intro ε hε
    let η : ℝ := ε / (2 * Kcorr)
    have hη_pos : 0 < η := div_pos hε (by positivity)
    have hev_m : ∀ᶠ m in atTop, eLpNorm ((K m).indicator h0 - h0) p volume <
        ENNReal.ofReal (η / 2) :=
      hK_tend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
    obtain ⟨m, hm⟩ := hev_m.exists
    obtain ⟨φ, hφ_cs, hφ_cd, hφ_supp, hφ_dist⟩ :=
      (hh0.indicator (hK_closed m).measurableSet.nullMeasurableSet)
        |>.exist_contDiff_tsupport_subset_eLpNorm_sub_le
          hp_ne_top hp1 (hK_closed m) (hΩ.mem_nhdsSet.mpr (hK_sub m))
          (Eventually.of_forall fun y hy ↦ indicator_of_notMem hy _) (by positivity : 0 < η / 2)
    have hφ_err : eLpNorm (h0 - φ) p volume ≤ ENNReal.ofReal η := by
      have heq : h0 - φ = (h0 - (K m).indicator h0) + ((K m).indicator h0 - φ) := by ext x; simp
      rw [heq]
      calc eLpNorm ((h0 - (K m).indicator h0) + ((K m).indicator h0 - φ)) p volume
          ≤ eLpNorm (h0 - (K m).indicator h0) p volume +
              eLpNorm ((K m).indicator h0 - φ) p volume := eLpNorm_add_le hp1
        _ = eLpNorm ((K m).indicator h0 - h0) p volume +
              eLpNorm ((K m).indicator h0 - φ) p volume := by rw [eLpNorm_sub_comm]
        _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hm.le hφ_dist
        _ = ENNReal.ofReal η := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    let c : ℂ := ∫ y in Ω, φ y
    let g : Euclid3 → ℂ := fun x ↦ φ x - c * (b x : ℂ)
    have hg_cd : ContDiff ℝ ∞ g :=
      hφ_cd.sub (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hb.2.1))
    have hg_supp : tsupport g ⊆ Ω := by
      have hsub : Function.support g ⊆ tsupport φ ∪ tsupport b := by
        intro x hx; rw [Function.mem_support] at hx; by_contra hnot; apply hx
        have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h1 ↦ hnot (Or.inl h1)
        have h2 : b x = 0 := image_eq_zero_of_notMem_tsupport fun h2 ↦ hnot (Or.inr h2)
        simp [g, h1, h2]
      exact (closure_minimal hsub ((isClosed_tsupport _).union (isClosed_tsupport _))).trans
        (union_subset hφ_supp hb.2.2)
    have hg_cs : HasCompactSupport g :=
      hφ_cs.sub ((hb.1.comp_left Complex.ofReal_zero).mul_left)
    have hg_test : IsSmoothCompactComplexTestOn Ω g :=
      isSmoothCompactComplexTestOn_of_contDiff_tsupport hg_cs hg_cd hg_supp
    have hφ_int : IntegrableOn φ Ω volume :=
      (hφ_cd.continuous.integrable_of_hasCompactSupport hφ_cs).integrableOn
    have hb_int_Ω : IntegrableOn (fun x : Euclid3 ↦ (b x : ℂ)) Ω volume :=
      ((Complex.continuous_ofReal.comp hb.2.1.continuous).integrable_of_hasCompactSupport
        (hb.1.comp_left Complex.ofReal_zero)).integrableOn
    have hb_int_eq : ∫ y in Ω, (b y : ℂ) = 1 := by
      have hind : ∫ y in Ω, (b y : ℂ) = ∫ y : Euclid3, (b y : ℂ) := by
        rw [← integral_indicator hΩ_meas]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        by_cases hy : y ∈ Ω
        · rw [indicator_of_mem hy]
        · rw [indicator_of_notMem hy]
          have h0b : b y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hb.2.2 hm)
          simp [h0b]
      have hcast : (∫ y : Euclid3, (b y : ℂ)) = ((∫ y : Euclid3, b y : ℝ) : ℂ) := integral_ofReal
      rw [hind, hcast, hb_int, Complex.ofReal_one]
    have hg_mean : IsZeroMeanOn Ω g := by
      rw [isZeroMeanOn_iff]
      refine ⟨hφ_int.sub (hb_int_Ω.const_mul c), ?_⟩
      change ∫ y in Ω, (φ y - c * (b y : ℂ)) = 0
      rw [integral_sub hφ_int (hb_int_Ω.const_mul c), integral_const_mul, hb_int_eq, mul_one,
        sub_self]
    have hc_bd : ‖c‖ₑ ≤ cV * ENNReal.ofReal η := by
      have hc_eq : c = ∫ y in Ω, (1 : ℂ) * (φ y - h y) := by
        simp only [one_mul]
        rw [integral_sub hφ_int hmean.1, hmean.2, sub_zero]
      have h1_eLp : eLpNorm (fun _ : Euclid3 ↦ (1 : ℂ)) p' μΩ ≤ cV := by
        rw [eLpNorm_const' (1 : ℂ) (ENNReal.ofReal_pos.mpr (div_pos hq0 hqsub)).ne'
          ENNReal.ofReal_ne_top, eNorm_one, one_mul, Measure.restrict_apply_univ]
        rw [ENNReal.toReal_ofReal (div_pos hq0 hqsub).le]
      have hsub_eq : eLpNorm (φ - h) p μΩ ≤ eLpNorm (h0 - φ) p volume := by
        calc eLpNorm (φ - h) p μΩ = eLpNorm (h - φ) p μΩ := eLpNorm_sub_comm _ _ _ _
          _ = eLpNorm (h0 - φ) p μΩ := eLpNorm_congr_ae (by
              filter_upwards [ae_restrict_mem hΩ_meas] with y hy
              simp [h0, indicator_of_mem hy])
          _ ≤ eLpNorm (h0 - φ) p volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      rw [hc_eq]
      calc ‖∫ y in Ω, (1 : ℂ) * (φ y - h y)‖ₑ
          ≤ eLpNorm (fun _ : Euclid3 ↦ (1 : ℂ)) p' μΩ * eLpNorm (φ - h) p μΩ :=
            TauCeti.enorm_integral_mul_le
        _ ≤ cV * eLpNorm (h0 - φ) p volume := mul_le_mul' h1_eLp hsub_eq
        _ ≤ cV * ENNReal.ofReal η := by gcongr
    have hg_err : eLpNorm (h0 - g) p volume ≤ ENNReal.ofReal ε := by
      have hdiff : h0 - g = (h0 - φ) + c • (fun x : Euclid3 ↦ (b x : ℂ)) := by
        ext x; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, g]; ring
      rw [hdiff]
      calc eLpNorm ((h0 - φ) + c • (fun x : Euclid3 ↦ (b x : ℂ))) p volume
          ≤ eLpNorm (h0 - φ) p volume +
              eLpNorm (c • (fun x : Euclid3 ↦ (b x : ℂ))) p volume := eLpNorm_add_le hp1
        _ = eLpNorm (h0 - φ) p volume +
              ‖c‖ₑ * eLpNorm (fun x : Euclid3 ↦ (b x : ℂ)) p volume := by
            rw [eLpNorm_const_smul]
        _ ≤ ENNReal.ofReal η + (cV * ENNReal.ofReal η) * ENNReal.ofReal Mb := by
            gcongr
            rw [← ENNReal.ofReal_toReal hb_mem.eLpNorm_lt_top.ne]
            exact ENNReal.ofReal_le_ofReal (by dsimp only [Mb]; linarith)
        _ = ENNReal.ofReal (Kcorr * η) := by
            rw [← ENNReal.ofReal_toReal hcV_ne,
              show ENNReal.ofReal cV.toReal * ENNReal.ofReal η * ENNReal.ofReal Mb =
                ENNReal.ofReal (cV.toReal * Mb) * ENNReal.ofReal η by
                rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]; ring,
              show ENNReal.ofReal η + ENNReal.ofReal (cV.toReal * Mb) * ENNReal.ofReal η =
                ENNReal.ofReal (1 + cV.toReal * Mb) * ENNReal.ofReal η by
                rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]; ring,
              ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by
            dsimp only [η]
            have hK : Kcorr * (ε / (2 * Kcorr)) = ε / 2 := by field_simp [hKcorr_pos.ne']
            linarith)
    exact ⟨g, hg_test, hg_mean, hg_err⟩
  choose g hg_test hg_mean hg_err using fun n : ℕ ↦ hstep (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨g, hg_test, hg_mean, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ bot_le) hg_err
  have h0_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h0_inv

/-! ### Limit-Transfer Lemmas from Smooth Compactly Supported Approximants -/

/-- Zero Dirichlet trace transfer from $W^{1,q}(\Omega)$-convergent smooth compactly supported
fields on any set $\Omega \subseteq \mathbb{R}^3$. -/
theorem hasZeroDirichletTraceOn_of_smooth_approx {Ω : Set Euclid3} {q : ℝ} (hq : 1 < q)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict Ω))
    (hDu : MemLp Du (ENNReal.ofReal q) (volume.restrict Ω))
    {vn : ℕ → Euclid3 → Vec3C}
    (hvn : ∀ n, IsSmoothCompactVec3TestOn Ω (vn n))
    (htu : Tendsto (fun n ↦ eLpNorm (u - vn n) (ENNReal.ofReal q) (volume.restrict Ω))
      atTop (𝓝 0))
    (htDu : Tendsto (fun n ↦ eLpNorm (Du - classicalGradVec3C (vn n))
      (ENNReal.ofReal q) (volume.restrict Ω)) atTop (𝓝 0)) :
    HasZeroDirichletTraceOn Ω q u Du := by
  let p := ENNReal.ofReal q
  let μΩ := volume.restrict Ω
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr hq.le
  rw [hasZeroDirichletTraceOn_iff]
  intro R _
  refine ⟨hu.mono_measure (Measure.restrict_mono (truncatedDomain_subset Ω R) le_rfl),
    hDu.mono_measure (Measure.restrict_mono (truncatedDomain_subset Ω R) le_rfl),
    fun ψ hψ ↦ ?_⟩
  let Φseq : ℕ → Euclid3 → Vec3C := fun n x ↦ (ψ x : ℂ) • vn n x
  have hΦ_test : ∀ n, IsSmoothCompactVec3TestOn (truncatedDomain Ω R) (Φseq n) := fun n j ↦ by
    rw [isSmoothCompactComplexTestOn_iff,
      show (fun x ↦ ((Φseq n x) j).re) = fun x ↦ ψ x * (vn n x j).re by ext; simp [Φseq],
      show (fun x ↦ ((Φseq n x) j).im) = fun x ↦ ψ x * (vn n x j).im by ext; simp [Φseq]]
    refine ⟨⟨hψ.1.mul_right, hψ.2.1.mul (hvn n j).1.2.1, ?_⟩,
      ⟨hψ.1.mul_right, hψ.2.1.mul (hvn n j).2.2.1, ?_⟩⟩ <;> rw [truncatedDomain_def]
    · exact subset_inter (tsupport_mul_subset_right.trans (hvn n j).1.2.2)
        (tsupport_mul_subset_left.trans hψ.2.2)
    · exact subset_inter (tsupport_mul_subset_right.trans (hvn n j).2.2.2)
        (tsupport_mul_subset_left.trans hψ.2.2)
  refine ⟨Φseq, hΦ_test, ?_⟩
  obtain ⟨M₀, hM₀⟩ := hψ.1.isCompact.exists_bound_of_continuousOn
    hψ.2.1.continuous.continuousOn
  have hM_der : ∀ k : Fin 3, ∃ Mk : ℝ,
      ∀ x : Euclid3, ‖partialDerivReal k ψ x‖ ≤ Mk := by
    intro k
    have hcs_k := HasCompactSupport.of_support_subset_isCompact hψ.1.isCompact
      ((subset_tsupport _).trans (tsupport_partialDerivReal_subset k ψ))
    obtain ⟨Mk, hMk⟩ := hcs_k.isCompact.exists_bound_of_continuousOn
      (contDiff_partialDerivReal k hψ.2.1).continuous.continuousOn
    refine ⟨max Mk 0, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport (partialDerivReal k ψ)
    · exact (hMk x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _
  choose Mk hMk using hM_der
  let Mψ : ℝ := max (max M₀ 0) (∑ k : Fin 3, max (Mk k) 0)
  have hMψ0 : 0 ≤ Mψ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hψ_bd : ∀ x : Euclid3, ‖ψ x‖ ≤ Mψ := fun x ↦ by
    by_cases hx : x ∈ tsupport ψ
    · exact (hM₀ x hx).trans ((le_max_left _ _).trans (le_max_left _ _))
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact hMψ0
  have hdψ_bd : ∀ (k : Fin 3) (x : Euclid3),
      ‖partialDerivReal k ψ x‖ ≤ Mψ := fun k x ↦
    ((hMk k x).trans (le_max_left _ _)).trans
      ((Finset.single_le_sum (fun l _ ↦ le_max_right _ _) (Finset.mem_univ k)).trans
        (le_max_right _ _))
  have hprod_grad : ∀ (n : ℕ) (x : Euclid3) (ij : Fin 3 × Fin 3),
      classicalGradVec3C (Φseq n) x ij =
        vn n x ij.1 * (partialDerivReal ij.2 ψ x : ℂ) +
          (ψ x : ℂ) * classicalGradVec3C (vn n) x ij := fun n x ⟨j, k⟩ ↦ by
    have hd (f : Euclid3 → ℝ) (hf : ContDiff ℝ ∞ f) :
        partialDerivReal k (fun y ↦ ψ y * f y) x =
          f x * partialDerivReal k ψ x + ψ x * partialDerivReal k f x := by
      rw [partialDerivReal_apply, partialDerivReal_apply, partialDerivReal_apply,
        fderiv_fun_mul (hψ.2.1.differentiable (by simp) x) (hf.differentiable (by simp) x)]
      simp; ring
    simp only [classicalGradVec3C_apply,
      show (fun y ↦ (Φseq n y j).re) = fun y ↦ ψ y * (vn n y j).re by ext; simp [Φseq],
      show (fun y ↦ (Φseq n y j).im) = fun y ↦ ψ y * (vn n y j).im by ext; simp [Φseq],
      hd _ (hvn n j).1.2.1, hd _ (hvn n j).2.2.1]
    rw [← Complex.re_add_im (vn n x j)]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_add]
    push_cast; ring
  have hle_n : ∀ n : ℕ, sobolevW1qNormOn q (truncatedDomain Ω R)
        (fun x ↦ (ψ x : ℂ) • u x - Φseq n x)
        (fun x ↦ WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 ↦
          u x ij.1 * (partialDerivReal ij.2 ψ x : ℂ) +
            (ψ x : ℂ) * Du x ij - classicalGradVec3C (Φseq n) x ij)) ≤
      (10 * Mψ) * ((eLpNorm (u - vn n) p μΩ).toReal +
        (eLpNorm (Du - classicalGradVec3C (vn n)) p μΩ).toReal) := by
    intro n
    let μR := volume.restrict (truncatedDomain Ω R)
    have hμR_le : μR ≤ μΩ := Measure.restrict_mono (truncatedDomain_subset Ω R) le_rfl
    have hm_vn := memLp_of_isSmoothCompactVec3TestOn_lp (hvn n) p (U := Ω)
    have hm_Φ := memLp_of_isSmoothCompactVec3TestOn_lp (hΦ_test n) p (U := truncatedDomain Ω R)
    have hE1 : eLpNorm (fun x ↦ (ψ x : ℂ) • u x - Φseq n x) p μR ≤
        ENNReal.ofReal Mψ * eLpNorm (u - vn n) p μΩ := by
      have hm1 : AEStronglyMeasurable (fun x ↦ (ψ x : ℂ) • u x - Φseq n x) μR := by
        have heq : (fun x ↦ (ψ x : ℂ) • u x - Φseq n x) =
            fun x ↦ (ψ x : ℂ) • (u x - vn n x) := by ext x; simp [Φseq, smul_sub]
        rw [heq]
        exact (Complex.continuous_ofReal.comp hψ.2.1.continuous).aestronglyMeasurable.smul
          ((hu.sub hm_vn.1).aestronglyMeasurable.mono_measure hμR_le)
      calc eLpNorm (fun x ↦ (ψ x : ℂ) • u x - Φseq n x) p μR
          ≤ eLpNorm ((Mψ : ℝ) • (u - vn n)) p μR :=
            eLpNorm_mono_eNorm hm1 fun x ↦ by
              rw [show (ψ x : ℂ) • u x - Φseq n x = (ψ x : ℂ) • (u x - vn n x) by
                  simp [Φseq, smul_sub],
                Pi.smul_apply, Pi.sub_apply, ← ofReal_norm, ← ofReal_norm,
                norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hMψ0]
              exact ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_right (hψ_bd x) (norm_nonneg _))
        _ ≤ eLpNorm ((Mψ : ℝ) • (u - vn n)) p μΩ := eLpNorm_mono_measure _ hμR_le
        _ = ENNReal.ofReal Mψ * eLpNorm (u - vn n) p μΩ := by
            rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hMψ0]
    have hE2 : eLpNorm (fun x ↦ WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 ↦
          u x ij.1 * (partialDerivReal ij.2 ψ x : ℂ) +
            (ψ x : ℂ) * Du x ij - classicalGradVec3C (Φseq n) x ij)) p μR ≤
        ENNReal.ofReal (9 * Mψ) * (eLpNorm (u - vn n) p μΩ +
          eLpNorm (Du - classicalGradVec3C (vn n)) p μΩ) := by
      have hmeas_ij : ∀ ij : Fin 3 × Fin 3,
          AEStronglyMeasurable (fun x ↦ u x ij.1 * (partialDerivReal ij.2 ψ x : ℂ) +
            (ψ x : ℂ) * Du x ij - classicalGradVec3C (Φseq n) x ij) μR := fun ij ↦
        (((((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) ij.1).comp_aestronglyMeasurable
          (hu.aestronglyMeasurable.mono_measure hμR_le)).mul
          (Complex.continuous_ofReal.comp
            (contDiff_partialDerivReal ij.2 hψ.2.1).continuous).aestronglyMeasurable).add
          ((Complex.continuous_ofReal.comp hψ.2.1.continuous).aestronglyMeasurable.mul
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 × Fin 3 ↦ ℂ) ij)
              |>.comp_aestronglyMeasurable
                (hDu.aestronglyMeasurable.mono_measure hμR_le)))).sub
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 × Fin 3 ↦ ℂ) ij).comp_aestronglyMeasurable
            hm_Φ.2.1.aestronglyMeasurable))
      have hmeas : AEStronglyMeasurable (fun x ↦ WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 ↦
          u x ij.1 * (partialDerivReal ij.2 ψ x : ℂ) +
            (ψ x : ℂ) * Du x ij - classicalGradVec3C (Φseq n) x ij)) μR := by
        have heq : (fun x ↦ WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 ↦
            u x ij.1 * (partialDerivReal ij.2 ψ x : ℂ) +
              (ψ x : ℂ) * Du x ij - classicalGradVec3C (Φseq n) x ij)) =
            fun x ↦ ∑ ij : Fin 3 × Fin 3,
              (u x ij.1 * (partialDerivReal ij.2 ψ x : ℂ) +
                (ψ x : ℂ) * Du x ij - classicalGradVec3C (Φseq n) x ij) •
              EuclideanSpace.single ij (1 : ℂ) := by
          ext x ij; simp [Pi.single_apply]
        rw [heq]
        exact Finset.aestronglyMeasurable_fun_sum _ fun ij _ ↦ (hmeas_ij ij).smul_const _
      have hcoord : ∀ ij : Fin 3 × Fin 3,
          eLpNorm (fun x ↦ u x ij.1 * (partialDerivReal ij.2 ψ x : ℂ) +
            (ψ x : ℂ) * Du x ij - classicalGradVec3C (Φseq n) x ij) p μR ≤
          ENNReal.ofReal Mψ * (eLpNorm (u - vn n) p μΩ +
            eLpNorm (Du - classicalGradVec3C (vn n)) p μΩ) := fun ij ↦ by
        have heq_ij : (fun x ↦ u x ij.1 * (partialDerivReal ij.2 ψ x : ℂ) +
              (ψ x : ℂ) * Du x ij - classicalGradVec3C (Φseq n) x ij) =
            (fun x ↦ (u x ij.1 - vn n x ij.1) * (partialDerivReal ij.2 ψ x : ℂ)) +
            (fun x ↦ (ψ x : ℂ) * (Du x ij - classicalGradVec3C (vn n) x ij)) := by
          ext x; rw [hprod_grad n x ij]; simp only [Pi.add_apply]; ring
        rw [heq_ij]
        have hm_t1 : AEStronglyMeasurable (fun x ↦ (u x ij.1 - vn n x ij.1) *
            (partialDerivReal ij.2 ψ x : ℂ)) μR :=
          (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) ij.1).comp_aestronglyMeasurable
            ((hu.sub hm_vn.1).aestronglyMeasurable.mono_measure hμR_le)).mul
            (Complex.continuous_ofReal.comp
              (contDiff_partialDerivReal ij.2 hψ.2.1).continuous).aestronglyMeasurable)
        have ht1 : eLpNorm (fun x ↦ (u x ij.1 - vn n x ij.1) *
              (partialDerivReal ij.2 ψ x : ℂ)) p μR ≤
            ENNReal.ofReal Mψ * eLpNorm (u - vn n) p μΩ := by
          calc _ ≤ eLpNorm ((Mψ : ℝ) • (u - vn n)) p μR :=
                eLpNorm_mono_eNorm hm_t1 fun x ↦ by
                  rw [Pi.smul_apply, Pi.sub_apply, ← ofReal_norm, ← ofReal_norm,
                    norm_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hMψ0]
                  exact ENNReal.ofReal_le_ofReal (by
                    have h1 := norm_coord_le_piLp (u x - vn n x) ij.1
                    rw [mul_comm]
                    exact mul_le_mul (hdψ_bd ij.2 x) (by simpa using h1) (norm_nonneg _) hMψ0)
            _ ≤ eLpNorm ((Mψ : ℝ) • (u - vn n)) p μΩ := eLpNorm_mono_measure _ hμR_le
            _ = ENNReal.ofReal Mψ * eLpNorm (u - vn n) p μΩ := by
                rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hMψ0]
        have hm_t2 : AEStronglyMeasurable (fun x ↦ (ψ x : ℂ) *
            (Du x ij - classicalGradVec3C (vn n) x ij)) μR :=
          ((Complex.continuous_ofReal.comp hψ.2.1.continuous).aestronglyMeasurable.mul
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 × Fin 3 ↦ ℂ) ij)
              |>.comp_aestronglyMeasurable
                ((hDu.sub hm_vn.2.1).aestronglyMeasurable.mono_measure hμR_le)))
        have ht2 : eLpNorm (fun x ↦ (ψ x : ℂ) *
              (Du x ij - classicalGradVec3C (vn n) x ij)) p μR ≤
            ENNReal.ofReal Mψ * eLpNorm (Du - classicalGradVec3C (vn n)) p μΩ := by
          calc _ ≤ eLpNorm ((Mψ : ℝ) • (Du - classicalGradVec3C (vn n))) p μR :=
                eLpNorm_mono_eNorm hm_t2 fun x ↦ by
                  rw [Pi.smul_apply, Pi.sub_apply, ← ofReal_norm, ← ofReal_norm,
                    norm_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hMψ0]
                  exact ENNReal.ofReal_le_ofReal (by
                    have h1 := norm_coord_le_piLp (Du x - classicalGradVec3C (vn n) x) ij
                    exact mul_le_mul (hψ_bd x) (by simpa using h1) (norm_nonneg _) hMψ0)
            _ ≤ eLpNorm ((Mψ : ℝ) • (Du - classicalGradVec3C (vn n))) p μΩ :=
                eLpNorm_mono_measure _ hμR_le
            _ = ENNReal.ofReal Mψ * eLpNorm (Du - classicalGradVec3C (vn n)) p μΩ := by
                rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hMψ0]
        exact (eLpNorm_add_le hp1).trans (by rw [mul_add]; exact add_le_add ht1 ht2)
      calc _ ≤ ∑ ij : Fin 3 × Fin 3, eLpNorm (fun x ↦
              u x ij.1 * (partialDerivReal ij.2 ψ x : ℂ) +
                (ψ x : ℂ) * Du x ij - classicalGradVec3C (Φseq n) x ij) p μR :=
            eLpNorm_piLp_le_sum hp1 hmeas
        _ ≤ ∑ _ij : Fin 3 × Fin 3, ENNReal.ofReal Mψ * (eLpNorm (u - vn n) p μΩ +
              eLpNorm (Du - classicalGradVec3C (vn n)) p μΩ) :=
            Finset.sum_le_sum fun ij _ ↦ hcoord ij
        _ = ENNReal.ofReal (9 * Mψ) * (eLpNorm (u - vn n) p μΩ +
              eLpNorm (Du - classicalGradVec3C (vn n)) p μΩ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, ← mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9),
              ENNReal.ofReal_ofNat]
            norm_num
    have hfin1 : eLpNorm (u - vn n) p μΩ ≠ ⊤ := (hu.sub hm_vn.1).eLpNorm_lt_top.ne
    have hfin2 : eLpNorm (Du - classicalGradVec3C (vn n)) p μΩ ≠ ⊤ :=
      (hDu.sub hm_vn.2.1).eLpNorm_lt_top.ne
    rw [sobolevW1qNormOn_def, ← toReal_eLpNorm, ← toReal_eLpNorm]
    have hto1 : (eLpNorm (fun x ↦ (ψ x : ℂ) • u x - Φseq n x) p μR).toReal ≤
        Mψ * (eLpNorm (u - vn n) p μΩ).toReal := by
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMψ0] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin1) hE1
    have hto2 : (eLpNorm (fun x ↦ WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 ↦
          u x ij.1 * (partialDerivReal ij.2 ψ x : ℂ) +
            (ψ x : ℂ) * Du x ij - classicalGradVec3C (Φseq n) x ij)) p μR).toReal ≤
        (9 * Mψ) * ((eLpNorm (u - vn n) p μΩ).toReal +
          (eLpNorm (Du - classicalGradVec3C (vn n)) p μΩ).toReal) := by
      simpa [ENNReal.toReal_mul, ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_ofReal hMψ0,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ 9 * Mψ)] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)) hE2
    have hnn2 : 0 ≤ (eLpNorm (Du - classicalGradVec3C (vn n)) p μΩ).toReal :=
      ENNReal.toReal_nonneg
    nlinarith
  refine squeeze_zero (fun n ↦ sobolevW1qNormOn_nonneg _ _ _ _) hle_n ?_
  have h1 : Tendsto (fun n ↦ (eLpNorm (u - vn n) p μΩ).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htu
  have h2 : Tendsto (fun n ↦ (eLpNorm (Du - classicalGradVec3C (vn n)) p μΩ).toReal)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htDu
  simpa using (h1.add h2).const_mul (10 * Mψ)

/-- Weak divergence transfer from $L^q(\Omega)$-convergent approximants on $\Omega \subseteq
\mathbb{R}^3$. -/
theorem divOfGrad_ae_eq_of_smooth_approx {Ω : Set Euclid3} {q : ℝ} (hq : 1 < q)
    {h : Euclid3 → ℂ} {Du : Euclid3 → Mat3C}
    (hDu : MemLp Du (ENNReal.ofReal q) (volume.restrict Ω))
    {gn : ℕ → Euclid3 → ℂ} {Dvn : ℕ → Euclid3 → Mat3C}
    (hDvn_mem : ∀ n, MemLp (Dvn n) (ENNReal.ofReal q) (volume.restrict Ω))
    (hdiv : ∀ n, ∀ᵐ x ∂(volume.restrict Ω), divOfGrad (Dvn n x) = gn n x)
    (hgn_tend : Tendsto (fun n ↦ eLpNorm (h - gn n) (ENNReal.ofReal q) (volume.restrict Ω))
      atTop (𝓝 0))
    (hDvn_tend : Tendsto (fun n ↦ eLpNorm (Du - Dvn n) (ENNReal.ofReal q) (volume.restrict Ω))
      atTop (𝓝 0)) :
    ∀ᵐ x ∂(volume.restrict Ω), divOfGrad (Du x) = h x := by
  let p := ENNReal.ofReal q
  let μΩ := volume.restrict Ω
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr hq.le
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hq)).ne'
  have hzero_norm : eLpNorm (fun x ↦ divOfGrad (Du x) - h x) p μΩ = 0 := by
    have hle_n : ∀ n, eLpNorm (fun x ↦ divOfGrad (Du x) - h x) p μΩ ≤
        3 * eLpNorm (Du - Dvn n) p μΩ + eLpNorm (h - gn n) p μΩ := fun n ↦ by
      have hae : (fun x ↦ divOfGrad (Du x) - h x) =ᵐ[μΩ]
          (fun x ↦ ∑ k : Fin 3, (Du x (k, k) - Dvn n x (k, k))) +
          (fun x ↦ gn n x - h x) := by
        filter_upwards [hdiv n] with x hx
        simp only [Pi.add_apply, ← hx, divOfGrad_def, Finset.sum_sub_distrib]
        ring
      rw [eLpNorm_congr_ae hae]
      refine (eLpNorm_add_le hp1).trans (add_le_add ?_
        (by rw [show (fun x ↦ gn n x - h x) = gn n - h from rfl, eLpNorm_sub_comm]))
      calc eLpNorm (fun x ↦ ∑ k : Fin 3, (Du x (k, k) - Dvn n x (k, k))) p μΩ
          ≤ ∑ k : Fin 3, eLpNorm (fun x ↦ Du x (k, k) - Dvn n x (k, k)) p μΩ :=
            eLpNorm_finsetSum_le hp1 _ _
        _ ≤ ∑ _k : Fin 3, eLpNorm (Du - Dvn n) p μΩ :=
            Finset.sum_le_sum fun k _ ↦ eLpNorm_mono_eNorm
              ((PiLp.continuous_apply 2 (fun _ : Fin 3 × Fin 3 ↦ ℂ) (k, k))
                |>.comp_aestronglyMeasurable (hDu.sub (hDvn_mem n)).aestronglyMeasurable)
              fun x ↦ by simpa using enorm_coord_le_piLp (Du x - Dvn n x) (k, k)
        _ = 3 * eLpNorm (Du - Dvn n) p μΩ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    have ht0 : Tendsto (fun n ↦ 3 * eLpNorm (Du - Dvn n) p μΩ + eLpNorm (h - gn n) p μΩ)
        atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul hDvn_tend (Or.inr (by norm_num))).add hgn_tend
    exact le_antisymm (ge_of_tendsto ht0 (Eventually.of_forall hle_n)) bot_le
  filter_upwards [(eLpNorm_eq_zero_iff hp0).mp hzero_norm] with x hx
  exact sub_eq_zero.mp hx

/-- Formal adjoint pairing transfer from $L^q(\Omega)$-convergent approximants on $\Omega \subseteq
\mathbb{R}^3$. -/
theorem integral_eq_adjoint_of_smooth_approx {Ω : Set Euclid3} {q : ℝ} (hq : 1 < q)
    {h : Euclid3 → ℂ} {u : Euclid3 → Vec3C} {Ψ : Euclid3 → Vec3C} {adjΨ : Euclid3 → ℂ}
    (hh : MemLp h (ENNReal.ofReal q) (volume.restrict Ω))
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict Ω))
    (hΨ : MemLp Ψ (ENNReal.ofReal (q / (q - 1))) (volume.restrict Ω))
    (hadjΨ : MemLp adjΨ (ENNReal.ofReal (q / (q - 1))) (volume.restrict Ω))
    {gn : ℕ → Euclid3 → ℂ} {un : ℕ → Euclid3 → Vec3C}
    (hgn_mem : ∀ n, MemLp (gn n) (ENNReal.ofReal q) (volume.restrict Ω))
    (hun_mem : ∀ n, MemLp (un n) (ENNReal.ofReal q) (volume.restrict Ω))
    (hpair : ∀ n,
      ∫ x in Ω, ∑ j : Fin 3, un n x j * Ψ x j = ∫ y in Ω, gn n y * adjΨ y)
    (hgn_tend : Tendsto (fun n ↦ eLpNorm (h - gn n) (ENNReal.ofReal q) (volume.restrict Ω))
      atTop (𝓝 0))
    (hun_tend : Tendsto (fun n ↦ eLpNorm (u - un n) (ENNReal.ofReal q) (volume.restrict Ω))
      atTop (𝓝 0)) :
    ∫ x in Ω, ∑ j : Fin 3, u x j * Ψ x j = ∫ y in Ω, h y * adjΨ y := by
  let p := ENNReal.ofReal q
  let μΩ := volume.restrict Ω
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqsub : 0 < q - 1 := sub_pos.mpr hq
  let q' : ℝ := q / (q - 1)
  let p' : ℝ≥0∞ := ENNReal.ofReal q'
  have hconj : p'.HolderConjugate p := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos (div_pos hq0 hqsub),
      ← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hsum : q'⁻¹ + q⁻¹ = 1 := by dsimp only [q']; field_simp [hq0.ne', hqsub.ne']; ring
    rw [hsum, ENNReal.ofReal_one]
  have : p'.HolderConjugate p := hconj
  have : p.HolderConjugate p' := hconj.symm
  have hL_tend : Tendsto (fun n ↦ ∫ x in Ω, ∑ j : Fin 3, un n x j * Ψ x j) atTop
      (𝓝 (∫ x in Ω, ∑ j : Fin 3, u x j * Ψ x j)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hint_pair : ∀ {w : Euclid3 → Vec3C}, MemLp w p μΩ →
        Integrable (fun x ↦ ∑ j : Fin 3, w x j * Ψ x j) μΩ := fun {w} hw ↦
      integrable_finsetSum _ fun j _ ↦ by
        have hj1 : MemLp (fun x ↦ w x j) p μΩ :=
          (PiLp.proj (p := 2) (𝕜 := ℂ) (fun _ : Fin 3 ↦ ℂ) j).comp_memLp' hw
        have hj2 : MemLp (fun x ↦ Ψ x j) p' μΩ :=
          (PiLp.proj (p := 2) (𝕜 := ℂ) (fun _ : Fin 3 ↦ ℂ) j).comp_memLp' hΨ
        exact (hj2.integrable_mul hj1).congr (ae_of_all _ fun x ↦ mul_comm _ _)
    have hbd : ∀ n, ‖(∫ x in Ω, ∑ j : Fin 3, un n x j * Ψ x j) -
          (∫ x in Ω, ∑ j : Fin 3, u x j * Ψ x j)‖ ≤
        3 * (eLpNorm Ψ p' μΩ).toReal * (eLpNorm (u - un n) p μΩ).toReal := fun n ↦ by
      have hcln := hun_mem n
      rw [← integral_sub (hint_pair hcln) (hint_pair hu)]
      have hsub : (fun x ↦ (∑ j : Fin 3, un n x j * Ψ x j) - ∑ j : Fin 3, u x j * Ψ x j) =
          fun x ↦ ∑ j : Fin 3, (un n x j - u x j) * Ψ x j := by
        ext x; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsub, integral_finsetSum _ fun j _ ↦ by
        have hsub_u : MemLp (fun x ↦ un n x j - u x j) p μΩ :=
          (PiLp.proj (p := 2) (𝕜 := ℂ) (fun _ : Fin 3 ↦ ℂ) j).comp_memLp' (hcln.sub hu)
        have hj2 : MemLp (fun x ↦ Ψ x j) p' μΩ :=
          (PiLp.proj (p := 2) (𝕜 := ℂ) (fun _ : Fin 3 ↦ ℂ) j).comp_memLp' hΨ
        exact (hj2.integrable_mul hsub_u).congr (ae_of_all _ fun x ↦ mul_comm _ _)]
      have hterm : ∀ j : Fin 3,
          ‖∫ x in Ω, (un n x j - u x j) * Ψ x j‖ ≤
            (eLpNorm Ψ p' μΩ).toReal * (eLpNorm (u - un n) p μΩ).toReal := by
        intro j
        have he : ‖∫ x in Ω, (un n x j - u x j) * Ψ x j‖ₑ ≤
            eLpNorm Ψ p' μΩ * eLpNorm (u - un n) p μΩ := by
          have h1 : ‖∫ x in Ω, (un n x j - u x j) * Ψ x j‖ₑ ≤
              eLpNorm (fun x ↦ un n x j - u x j) p μΩ * eLpNorm (fun x ↦ Ψ x j) p' μΩ :=
            TauCeti.enorm_integral_mul_le
          have hle1 : eLpNorm (fun x ↦ un n x j - u x j) p μΩ ≤ eLpNorm (u - un n) p μΩ := by
            calc eLpNorm (fun x ↦ un n x j - u x j) p μΩ
                ≤ eLpNorm (un n - u) p μΩ :=
                  eLpNorm_mono_eNorm
                    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) j).comp_aestronglyMeasurable
                      (hcln.sub hu).aestronglyMeasurable) fun x ↦ by
                    simpa using enorm_coord_le_piLp (un n x - u x) j
              _ = eLpNorm (u - un n) p μΩ := eLpNorm_sub_comm _ _ _ _
          have hle2 : eLpNorm (fun x ↦ Ψ x j) p' μΩ ≤ eLpNorm Ψ p' μΩ :=
            eLpNorm_mono_eNorm
              ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) j).comp_aestronglyMeasurable
                hΨ.aestronglyMeasurable) fun x ↦ enorm_coord_le_piLp (Ψ x) j
          exact h1.trans (by rw [mul_comm]; exact mul_le_mul' hle2 hle1)
        have hfin : eLpNorm Ψ p' μΩ * eLpNorm (u - un n) p μΩ ≠ ⊤ :=
          ENNReal.mul_ne_top hΨ.eLpNorm_lt_top.ne (hu.sub hcln).eLpNorm_lt_top.ne
        simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono hfin he
      calc ‖∑ j : Fin 3, ∫ x in Ω, (un n x j - u x j) * Ψ x j‖
          ≤ ∑ j : Fin 3, ‖∫ x in Ω, (un n x j - u x j) * Ψ x j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin 3, (eLpNorm Ψ p' μΩ).toReal * (eLpNorm (u - un n) p μΩ).toReal :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = 3 * (eLpNorm Ψ p' μΩ).toReal * (eLpNorm (u - un n) p μΩ).toReal := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
    have h0 : Tendsto (fun n ↦ (eLpNorm (u - un n) p μΩ).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hun_tend
    simpa using h0.const_mul (3 * (eLpNorm Ψ p' μΩ).toReal)
  have hR_tend : Tendsto (fun n ↦ ∫ y in Ω, gn n y * adjΨ y) atTop
      (𝓝 (∫ y in Ω, h y * adjΨ y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd : ∀ n, ‖(∫ y in Ω, gn n y * adjΨ y) - (∫ y in Ω, h y * adjΨ y)‖ ≤
        (eLpNorm adjΨ p' μΩ).toReal * (eLpNorm (h - gn n) p μΩ).toReal := fun n ↦ by
      have hint_n : Integrable (fun y ↦ gn n y * adjΨ y) μΩ :=
        (hadjΨ.integrable_mul (hgn_mem n)).congr (ae_of_all _ fun y ↦ mul_comm _ _)
      have hint_h : Integrable (fun y ↦ h y * adjΨ y) μΩ :=
        (hadjΨ.integrable_mul hh).congr (ae_of_all _ fun y ↦ mul_comm _ _)
      rw [← integral_sub hint_n hint_h]
      have hsub : (fun y ↦ gn n y * adjΨ y - h y * adjΨ y) =
          fun y ↦ (gn n y - h y) * adjΨ y := by ext y; ring
      rw [hsub]
      have he : ‖∫ y in Ω, (gn n y - h y) * adjΨ y‖ₑ ≤
          eLpNorm adjΨ p' μΩ * eLpNorm (h - gn n) p μΩ := by
        have h1 : ‖∫ y in Ω, (gn n y - h y) * adjΨ y‖ₑ ≤
            eLpNorm (gn n - h) p μΩ * eLpNorm adjΨ p' μΩ := TauCeti.enorm_integral_mul_le
        rw [eLpNorm_sub_comm] at h1
        rwa [mul_comm] at h1
      have hfin : eLpNorm adjΨ p' μΩ * eLpNorm (h - gn n) p μΩ ≠ ⊤ :=
        ENNReal.mul_ne_top hadjΨ.eLpNorm_lt_top.ne (hh.sub (hgn_mem n)).eLpNorm_lt_top.ne
      simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono hfin he
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
    have h0 : Tendsto (fun n ↦ (eLpNorm (h - gn n) p μΩ).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hgn_tend
    simpa using h0.const_mul (eLpNorm adjΨ p' μΩ).toReal
  exact tendsto_nhds_unique (hL_tend.congr hpair) hR_tend

end PaperLib.Analysis.StokesOseenExterior
