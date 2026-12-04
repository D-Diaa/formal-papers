/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.ExteriorCutoff

/-!
# Complex $L^2$ Pairing Limits and Smooth Cut-Off Integration by Parts

This module provides reusable $L^2$ complex pairing convergence lemmas, complex weak-derivative
integration-by-parts identities, and smooth cut-off skew-symmetry identities on truncated exterior
domains.

## Main results

* `PaperLib.Analysis.StokesOseenExterior.integrable_mul_and_norm_integral_le_two`,
  `PaperLib.Analysis.StokesOseenExterior.tendsto_integral_mul_right_L2`,
  `PaperLib.Analysis.StokesOseenExterior.tendsto_integral_mul_both_L2`: Cauchy--Schwarz
  integrability and $L^2$ pairing continuity on arbitrary measure spaces.
* `PaperLib.Analysis.StokesOseenExterior.setIntegral_ibp_complex`,
  `PaperLib.Analysis.StokesOseenExterior.setIntegral_ibp_sub_const`: weak-derivative integration by
  parts against complex smooth compactly supported test functions.
* `PaperLib.Analysis.StokesOseenExterior.smooth_re_convection_radialCutoff_eq_zero`,
  `PaperLib.Analysis.StokesOseenExterior.smooth_re_gradCutoff_eq_neg_half_laplacian`: skew-symmetry
  and radial-cutoff Laplacian identities for smooth compactly supported complex vector fields.

## References

* J. G. Heywood, *On uniqueness questions in the theory of viscous flow*, Acta Math. 136 (1976),
  61--102, DOI: 10.1007/bf02392043.
* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier-Stokes Equations*,
  Springer Tracts in Natural Philosophy, Springer, 1994, ISBN: 9781461253662.
-/

public section

namespace PaperLib.Analysis.StokesOseenExterior

open Filter MeasureTheory Metric Set Topology TauCeti.PDE
open scoped ContDiff ENNReal

section EnergyPairingHelpers

/-! ### Part 1: $L^2$ complex pairing limits and weak-derivative IBP helpers -/

/-- Componentwise `MemLp` projection for `PiLp 2` functions on an arbitrary measure space. -/
theorem memLp_piLp_apply {α ι E : Type*} [MeasurableSpace α] [Fintype ι]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞}
    {f : α → PiLp 2 (fun _ : ι ↦ E)} (hf : MemLp f p μ) (i : ι) :
    MemLp (fun x ↦ f x i) p μ :=
  hf.mono ((PiLp.continuous_apply 2 (fun _ : ι ↦ E) i).comp_aestronglyMeasurable
    hf.aestronglyMeasurable) (ae_of_all _ fun x ↦ PiLp.norm_apply_le (f x) i)

/-- Pointwise complex conjugation preserves $L^2$ on an arbitrary measure space. -/
theorem memLp_conj_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun x ↦ starRingEnd ℂ (f x)) 2 μ :=
  hf.mono (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by simp)

/-- Componentwise $L^p$ membership implies `PiLp 2` $L^p$ membership on an arbitrary measure
space. -/
theorem memLp_piLp_of_entries {α ι E : Type*} [MeasurableSpace α] [Fintype ι]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞}
    {f : α → ι → E} (hf : ∀ i : ι, MemLp (fun x ↦ f x i) p μ) :
    MemLp (fun x ↦ WithLp.toLp 2 (f x)) p μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ WithLp.toLp 2 (f x)) μ := by
    classical
    have hEq : (fun x ↦ WithLp.toLp 2 (f x)) =
        fun x ↦ ∑ i : ι, WithLp.toLp 2 (fun j : ι ↦ if j = i then f x i else 0) := by
      funext x; ext j
      change f x j = (WithLp.ofLp (∑ i : ι, WithLp.toLp 2
        (fun j : ι ↦ if j = i then f x i else 0))) j
      simp
    rw [hEq]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    have hcont : Continuous
        (fun y : E ↦ WithLp.toLp 2 (fun j : ι ↦ if j = i then y else 0)) := by
      refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ E)).comp (continuous_pi fun j ↦ ?_)
      by_cases hij : j = i
      · simp only [hij, ↓reduceIte]; fun_prop
      · simp only [hij, ↓reduceIte]; fun_prop
    exact hcont.comp_aestronglyMeasurable (hf i).aestronglyMeasurable
  have hsum : MemLp (fun x ↦ ∑ i : ι, ‖f x i‖) p μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hf i).norm
  refine hsum.mono hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  have hsq : ‖WithLp.toLp 2 (f x)‖ ^ 2 ≤ (∑ i : ι, ‖f x i‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
  nlinarith [norm_nonneg (WithLp.toLp 2 (f x)),
    Finset.sum_nonneg (s := Finset.univ) fun (i : ι) _ ↦ norm_nonneg (f x i)]

/-- Cauchy--Schwarz integrability and integral bound for two $L^2$ complex functions on an
arbitrary measure space. -/
theorem integrable_mul_and_norm_integral_le_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ f x * g x) μ ∧
      ‖∫ x, f x * g x ∂μ‖ ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
  have ht : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 :=
    ⟨by rw [inv_one]; exact ENNReal.inv_two_add_inv_two⟩
  have hprod : Integrable (fun x ↦ f x * g x) μ := by
    simpa only [memLp_one_iff_integrable] using hf.fun_mul hg (hpqr := ht)
  have hhold : lpNorm (fun x ↦ f x * g x) 1 μ ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
    rw [lpNorm, lpNorm, lpNorm, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne) ?_
    change eLpNorm (f • g) 1 μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ
    exact eLpNorm_smul_le_mul_eLpNorm_of_pos one_pos (hpqr := ht)
  rw [lpNorm_one_eq_integral_norm hprod.aestronglyMeasurable] at hhold
  exact ⟨hprod, (norm_integral_le_integral_norm _).trans hhold⟩

/-- Continuity of the $L^2$ complex pairing in the second argument on an arbitrary measure
space. -/
theorem tendsto_integral_mul_right_L2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} {gseq : ℕ → α → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hgseq : ∀ n, MemLp (gseq n) 2 μ)
    (hlim : Tendsto (fun n ↦ lpNorm (fun x ↦ g x - gseq n x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, f x * gseq n x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [mul_zero] using hlim.const_mul (lpNorm f 2 μ))
  have h1 := (integrable_mul_and_norm_integral_le_two hf (hgseq n)).1
  have h2 := (integrable_mul_and_norm_integral_le_two hf hg).1
  have hsub : (∫ x, f x * gseq n x ∂μ) - (∫ x, f x * g x ∂μ) =
      -(∫ x, f x * (g x - gseq n x) ∂μ) := by
    rw [← integral_sub h1 h2, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [hsub, norm_neg]
  exact (integrable_mul_and_norm_integral_le_two hf (hg.sub (hgseq n))).2

/-- Joint continuity of the $L^2$ complex pairing in both arguments on an arbitrary measure
space. -/
theorem tendsto_integral_mul_both_L2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} {fseq gseq : ℕ → α → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfseq : ∀ n, MemLp (fseq n) 2 μ) (hgseq : ∀ n, MemLp (gseq n) 2 μ)
    (hflim : Tendsto (fun n ↦ lpNorm (fun x ↦ f x - fseq n x) 2 μ) atTop (𝓝 0))
    (hglim : Tendsto (fun n ↦ lpNorm (fun x ↦ g x - gseq n x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, fseq n x * gseq n x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrhs_lim : Tendsto (fun n ↦
      lpNorm (fun x ↦ f x - fseq n x) 2 μ *
        (lpNorm g 2 μ + lpNorm (fun x ↦ g x - gseq n x) 2 μ) +
      lpNorm f 2 μ * lpNorm (fun x ↦ g x - gseq n x) 2 μ) atTop (𝓝 0) := by
    have h1 := hflim.mul ((tendsto_const_nhds (x := lpNorm g 2 μ)).add hglim)
    have h2 := hglim.const_mul (lpNorm f 2 μ)
    simpa only [add_zero, zero_mul, mul_zero] using h1.add h2
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hrhs_lim
  have h1 := (integrable_mul_and_norm_integral_le_two (hfseq n) (hgseq n)).1
  have h2 := (integrable_mul_and_norm_integral_le_two hf hg).1
  have h3 : Integrable (fun x ↦ (fseq n x - f x) * gseq n x) μ :=
    (integrable_mul_and_norm_integral_le_two ((hfseq n).sub hf) (hgseq n)).1
  have h4 : Integrable (fun x ↦ f x * (gseq n x - g x)) μ :=
    (integrable_mul_and_norm_integral_le_two hf ((hgseq n).sub hg)).1
  have hsplit : (∫ x, fseq n x * gseq n x ∂μ) - (∫ x, f x * g x ∂μ) =
      (∫ x, (fseq n x - f x) * gseq n x ∂μ) + (∫ x, f x * (gseq n x - g x) ∂μ) := by
    rw [← integral_sub h1 h2, ← integral_add h3 h4]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [hsplit]
  have hb1 : ‖∫ x, (fseq n x - f x) * gseq n x ∂μ‖ ≤
      lpNorm (fun x ↦ f x - fseq n x) 2 μ * lpNorm (gseq n) 2 μ := by
    have heq : (∫ x, (fseq n x - f x) * gseq n x ∂μ) =
        -(∫ x, (f x - fseq n x) * gseq n x ∂μ) := by
      rw [← integral_neg]; refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    rw [heq, norm_neg]
    exact (integrable_mul_and_norm_integral_le_two (hf.sub (hfseq n)) (hgseq n)).2
  have hb2 : ‖∫ x, f x * (gseq n x - g x) ∂μ‖ ≤
      lpNorm f 2 μ * lpNorm (fun x ↦ g x - gseq n x) 2 μ := by
    have heq : (∫ x, f x * (gseq n x - g x) ∂μ) = -(∫ x, f x * (g x - gseq n x) ∂μ) := by
      rw [← integral_neg]; refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    rw [heq, norm_neg]
    exact (integrable_mul_and_norm_integral_le_two hf (hg.sub (hgseq n))).2
  have hgseq_le :
      lpNorm (gseq n) 2 μ ≤ lpNorm g 2 μ + lpNorm (fun x ↦ g x - gseq n x) 2 μ := by
    have htri :
        eLpNorm (gseq n) 2 μ ≤ eLpNorm g 2 μ + eLpNorm (fun x ↦ g x - gseq n x) 2 μ := by
      calc eLpNorm (gseq n) 2 μ
          = eLpNorm (g + -(fun x ↦ g x - gseq n x)) 2 μ := by congr 1; ext x; simp
        _ ≤ eLpNorm g 2 μ + eLpNorm (-(fun x ↦ g x - gseq n x)) 2 μ :=
            eLpNorm_add_le one_le_two
        _ = eLpNorm g 2 μ + eLpNorm (fun x ↦ g x - gseq n x) 2 μ := by rw [eLpNorm_neg]
    have hsub_ne : eLpNorm (fun x ↦ g x - gseq n x) 2 μ ≠ (∞ : ℝ≥0∞) :=
      (hg.sub (hgseq n)).eLpNorm_lt_top.ne
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hg.eLpNorm_lt_top.ne, hsub_ne⟩) htri
    rw [ENNReal.toReal_add hg.eLpNorm_lt_top.ne hsub_ne] at hto
    exact hto
  exact (norm_add_le _ _).trans
    (add_le_add (hb1.trans (mul_le_mul_of_nonneg_left hgseq_le lpNorm_nonneg)) hb2)

/-- Multiplying an $L^2$ complex function by an a.e. bounded real weight preserves $L^2$ on an
arbitrary measure space. -/
theorem memLp_bounded_real_mul_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ} {f : α → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hw_meas : AEStronglyMeasurable w μ) (hw_bd : ∀ᵐ x ∂μ, |w x| ≤ M)
    (hf : MemLp f 2 μ) :
    MemLp (fun x ↦ (w x : ℂ) * f x) 2 μ :=
  (hf.const_mul (M : ℂ)).mono
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hw_meas).mul hf.aestronglyMeasurable)
    (hw_bd.mono fun x hx ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- Multiplying an $L^2$ complex function on the right by `radialCutoff R` preserves $L^2$. -/
theorem memLp_mul_radialCutoff_two {μ : Measure Euclid3} (R : ℝ)
    {f : Euclid3 → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun x ↦ f x * (radialCutoff R x : ℂ)) 2 μ :=
  (memLp_bounded_real_mul_two zero_le_one
    (contDiff_radialCutoff R).continuous.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [abs_of_nonneg (radialCutoff_nonneg R x)]; exact radialCutoff_le_one R x)
    hf).ae_eq (ae_of_all _ fun x ↦ mul_comm _ _)

/-- Multiplying an $L^2$ complex function on the right by $\partial_k \chi_R$ preserves $L^2$. -/
theorem memLp_mul_dchi_two {μ : Measure Euclid3} {R C₁ : ℝ} {k : Fin 3}
    (hR : 0 < R) (hC₁ : 0 < C₁)
    (hbd : ∀ x, |partialDerivReal k (radialCutoff R) x| ≤ C₁ / R)
    {f : Euclid3 → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun x ↦ f x * (partialDerivReal k (radialCutoff R) x : ℂ)) 2 μ :=
  (memLp_bounded_real_mul_two (by positivity : 0 ≤ C₁ / R)
    ((isSmoothCompactSupportedOn_radialCutoff hR).partialDerivReal
      k).2.1.continuous.aestronglyMeasurable
    (ae_of_all _ hbd) hf).ae_eq (ae_of_all _ fun x ↦ mul_comm _ _)

/-- Lipschitz $L^2$ bound for multiplying by a bounded real weight on an arbitrary measure
space. -/
theorem lpNorm_bounded_real_mul_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ} {f g : α → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hw_meas : AEStronglyMeasurable w μ) (hw_bd : ∀ᵐ x ∂μ, |w x| ≤ M)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    lpNorm (fun x ↦ (w x : ℂ) * f x - (w x : ℂ) * g x) 2 μ ≤
      M * lpNorm (fun x ↦ f x - g x) 2 μ := by
  have hmem_d : MemLp (fun x ↦ f x - g x) 2 μ := hf.sub hg
  have hle : eLpNorm (fun x ↦ (w x : ℂ) * f x - (w x : ℂ) * g x) 2 μ ≤
      eLpNorm (fun x ↦ (M : ℂ) * (f x - g x)) 2 μ := by
    refine eLpNorm_mono_ae
      ((memLp_bounded_real_mul_two hM hw_meas hw_bd hmem_d).aestronglyMeasurable.congr
        (ae_of_all _ fun x ↦ by ring)) ?_
    filter_upwards [hw_bd] with x hx
    rw [← mul_sub, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hfin : eLpNorm (fun x ↦ (M : ℂ) * (f x - g x)) 2 μ ≠ (∞ : ℝ≥0∞) :=
    (hmem_d.const_mul (M : ℂ)).eLpNorm_lt_top.ne
  have hto := ENNReal.toReal_mono hfin hle
  rw [show (fun x ↦ (M : ℂ) * (f x - g x)) = (M : ℂ) • (fun x ↦ f x - g x) from rfl,
    eLpNorm_const_smul, ENNReal.toReal_mul] at hto
  have hMnorm : (‖(M : ℂ)‖ₑ).toReal = M := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM,
      ENNReal.toReal_ofReal hM]
  rw [hMnorm] at hto
  exact hto

/-- Complex conjugation is an isometry for `lpNorm · 2 μ` on an arbitrary measure space. -/
theorem lpNorm_conj_sub_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} :
    lpNorm (fun x ↦ starRingEnd ℂ (f x) - starRingEnd ℂ (g x)) 2 μ =
      lpNorm (fun x ↦ f x - g x) 2 μ := by
  simp only [lpNorm]
  congr 1
  have hmeas :
      ∀ x, ‖starRingEnd ℂ (f x) - starRingEnd ℂ (g x)‖ₑ = ‖f x - g x‖ₑ := fun x ↦ by
    rw [← map_sub, ← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
  have haesm : AEStronglyMeasurable (fun x ↦ starRingEnd ℂ (f x) - starRingEnd ℂ (g x)) μ ↔
      AEStronglyMeasurable (fun x ↦ f x - g x) μ :=
    ⟨fun h ↦ (Complex.continuous_conj.comp_aestronglyMeasurable h).congr
        (ae_of_all _ fun x ↦ by simp),
      fun h ↦ (Complex.continuous_conj.comp_aestronglyMeasurable h).congr
        (ae_of_all _ fun x ↦ by simp)⟩
  simp only [eLpNorm, eLpNorm', OfNat.ofNat_ne_zero, ENNReal.ofNat_ne_top, ↓reduceIte, hmeas]
  by_cases h : AEStronglyMeasurable (fun x ↦ f x - g x) μ
  · simp only [haesm.2 h, h, ↓reduceIte]
  · simp only [mt haesm.1 h, h, ↓reduceIte]

/-- Componentwise $L^p$ norm is bounded by the `PiLp 2` norm on an arbitrary measure space. -/
theorem lpNorm_piLp_comp_le {α ι E : Type*} [MeasurableSpace α] [Fintype ι]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞}
    {f : α → PiLp 2 (fun _ : ι ↦ E)} (hf : MemLp f p μ) (i : ι) :
    lpNorm (fun x ↦ f x i) p μ ≤ lpNorm f p μ := by
  simp only [lpNorm]
  refine ENNReal.toReal_mono hf.eLpNorm_lt_top.ne ?_
  exact eLpNorm_mono_ae
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ E) i).comp_aestronglyMeasurable
      hf.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ PiLp.norm_apply_le (f x) i)

/-- Interchange of a double finite sum with Bochner integration on an arbitrary measure space. -/
theorem integral_finsetSum_finsetSum {α ι κ E : Type*} [MeasurableSpace α]
    [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α}
    {F : ι → κ → α → E} (hF : ∀ i k, Integrable (F i k) μ) :
    ∫ x, ∑ i : ι, ∑ k : κ, F i k x ∂μ =
      ∑ i : ι, ∑ k : κ, ∫ x, F i k x ∂μ := by
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hF i k]
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun k _ ↦ hF i k

private lemma setIntegral_eq_of_subset_of_compl_zero {U Ω : Set Euclid3}
    (hsub : U ⊆ Ω) {f : Euclid3 → ℂ} (hf0 : ∀ x ∉ U, f x = 0) :
    ∫ x in U, f x = ∫ x in Ω, f x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hf0,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hf0 x fun hxU ↦ hx (hsub hxU)]

/-- Multiplying a smooth compactly supported test function on $\Omega$ by `radialCutoff R`
produces a smooth compactly supported test function on $\Omega_{R_2}$ whenever $2 R < R_2$. -/
theorem isSmoothCompactSupportedOn_radialCutoff_mul {Ω : Set Euclid3} {R R₂ : ℝ}
    (hR : 0 < R) (hR₂ : 2 * R < R₂) {f : Euclid3 → ℝ}
    (hf : IsSmoothCompactSupportedOn Ω f) :
    IsSmoothCompactSupportedOn (truncatedDomain Ω R₂) (fun x ↦ radialCutoff R x * f x) := by
  refine ⟨(hasCompactSupport_radialCutoff hR).mul_right,
    (contDiff_radialCutoff R).mul hf.2.1, fun x hx ↦ ?_⟩
  have h1 : x ∈ tsupport (radialCutoff R) := tsupport_mul_subset_left hx
  have h2 : x ∈ tsupport f := tsupport_mul_subset_right hx
  have hΩx : x ∈ Ω := hf.2.2 h2
  have hnorm : ‖x‖ ≤ 2 * R := mem_closedBall_zero_iff.1 (tsupport_radialCutoff_subset hR h1)
  exact mem_truncatedDomain.2 ⟨hΩx, by linarith⟩

private lemma integrable_mul_of_locallyIntegrableOn {U Ω : Set Euclid3} (hsub : U ⊆ Ω)
    {g : Euclid3 → ℂ} (hgRe : LocallyIntegrableOn (fun x ↦ (g x).re) Ω volume)
    (hgIm : LocallyIntegrableOn (fun x ↦ (g x).im) Ω volume)
    {ψ : Euclid3 → ℝ} (hψ : IsSmoothCompactSupportedOn U ψ) :
    Integrable (fun x ↦ g x * (ψ x : ℂ)) (volume.restrict U) := by
  have hψΩ : IsSmoothCompactSupportedOn Ω ψ := ⟨hψ.1, hψ.2.1, hψ.2.2.trans hsub⟩
  have hreal (u : Euclid3 → ℝ) (hu : LocallyIntegrableOn u Ω volume) :
      Integrable (fun x ↦ u x * ψ x) (volume.restrict U) := by
    have hK : IntegrableOn u (tsupport ψ) volume :=
      hu.integrableOn_compact_subset hψΩ.2.2 hψΩ.1
    obtain ⟨M, hM⟩ := hψΩ.2.1.continuous.bounded_above_of_compact_support hψΩ.1
    have hprodK : IntegrableOn (fun x ↦ u x * ψ x) (tsupport ψ) volume :=
      (hK.norm.const_mul (max M 0)).mono'
        (hK.aestronglyMeasurable.mul hψΩ.2.1.continuous.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm (max M 0), ← Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            ((Real.norm_eq_abs _ ▸ hM x).trans (le_max_left _ _)) (norm_nonneg _))
    exact (integrable_of_integrableOn_of_eq_zero_compl (isClosed_tsupport ψ).measurableSet
      hprodK fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]).integrableOn
  have hEq : (fun x ↦ g x * (ψ x : ℂ)) =
      fun x ↦ (((g x).re * ψ x : ℝ) : ℂ) + Complex.I * (((g x).im * ψ x : ℝ) : ℂ) := by
    ext x; apply Complex.ext <;> simp
  rw [hEq]
  exact (Complex.ofRealCLM.integrable_comp (hreal _ hgRe)).add
    ((Complex.ofRealCLM.integrable_comp (hreal _ hgIm)).const_mul Complex.I)

/-- Integration by parts for a complex weak first derivative against a complex-valued smooth
compactly supported test `a + i b` on $U \subseteq \Omega$. -/
theorem setIntegral_ibp_complex {U Ω : Set Euclid3} (hsub : U ⊆ Ω) {k : Fin 3}
    {f df : Euclid3 → ℂ} (h : HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k) f df)
    {a b : Euclid3 → ℝ} (ha : IsSmoothCompactSupportedOn U a)
    (hb : IsSmoothCompactSupportedOn U b) :
    ∫ x in U, df x * ((a x : ℂ) + Complex.I * (b x : ℂ)) =
      -∫ x in U, f x * ((partialDerivReal k a x : ℂ) +
        Complex.I * (partialDerivReal k b x : ℂ)) := by
  have hibp (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn U ψ) :
      ∫ x in U, df x * (ψ x : ℂ) = -∫ x in U, f x * (partialDerivReal k ψ x : ℂ) := by
    have hψΩ : IsSmoothCompactSupportedOn Ω ψ := ⟨hψ.1, hψ.2.1, hψ.2.2.trans hsub⟩
    have hm := h.setIntegral_mul_eq hψΩ
    rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
      neg_one_mul] at hm
    have h1 := setIntegral_eq_of_subset_of_compl_zero hsub (f := fun x ↦ df x * (ψ x : ℂ))
      fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport fun m ↦ hx (hψ.2.2 m)]; simp
    have h2 := setIntegral_eq_of_subset_of_compl_zero hsub
      (f := fun x ↦ f x * (partialDerivReal k ψ x : ℂ)) fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun m ↦ hx ((hψ.partialDerivReal k).2.2 m)]; simp
    rw [h1, h2, hm, neg_neg]
  have h1a := integrable_mul_of_locallyIntegrableOn hsub h.1.2.1 h.2.2.1 ha
  have h1b := (integrable_mul_of_locallyIntegrableOn hsub h.1.2.1 h.2.2.1 hb).const_mul Complex.I
  have h2a := integrable_mul_of_locallyIntegrableOn hsub h.1.1 h.2.1 (ha.partialDerivReal k)
  have h2b :=
    (integrable_mul_of_locallyIntegrableOn hsub h.1.1 h.2.1 (hb.partialDerivReal k)).const_mul
      Complex.I
  have hlhs : ∫ x in U, df x * ((a x : ℂ) + Complex.I * (b x : ℂ)) =
      (∫ x in U, df x * (a x : ℂ)) + Complex.I * (∫ x in U, df x * (b x : ℂ)) := by
    rw [← integral_const_mul, ← integral_add h1a h1b]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hrhs : ∫ x in U, f x * ((partialDerivReal k a x : ℂ) +
      Complex.I * (partialDerivReal k b x : ℂ)) =
      (∫ x in U, f x * (partialDerivReal k a x : ℂ)) +
        Complex.I * (∫ x in U, f x * (partialDerivReal k b x : ℂ)) := by
    rw [← integral_const_mul, ← integral_add h2a h2b]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [hlhs, hrhs, hibp a ha, hibp b hb]
  ring

/-- Integration by parts for a weak scalar gradient replacing `p` by `pH - c`. -/
theorem setIntegral_ibp_sub_const {U Ω : Set Euclid3} (hsub : U ⊆ Ω) {k : Fin 3}
    {p pH dp : Euclid3 → ℂ} (c : ℂ)
    (h : HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k) p dp)
    (hpH : pH =ᵐ[volume.restrict Ω] p)
    {a b : Euclid3 → ℝ} (ha : IsSmoothCompactSupportedOn U a)
    (hb : IsSmoothCompactSupportedOn U b) :
    ∫ x in U, dp x * ((a x : ℂ) + Complex.I * (b x : ℂ)) =
      -∫ x in U, (pH x - c) * ((partialDerivReal k a x : ℂ) +
        Complex.I * (partialDerivReal k b x : ℂ)) := by
  have h_pH : HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k) pH dp :=
    h.congr_ae hpH.symm EventuallyEq.rfl
  rw [setIntegral_ibp_complex hsub h_pH ha hb]
  have hint_c (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn U ψ) :
      Integrable (fun x ↦ c * (partialDerivReal k ψ x : ℂ)) (volume.restrict U) :=
    ((Complex.continuous_ofReal.comp
      (hψ.partialDerivReal k).2.1.continuous).integrable_of_hasCompactSupport
      ((hψ.partialDerivReal k).1.comp_left Complex.ofReal_zero)).integrableOn.const_mul c
  have hzero_c (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn U ψ) :
      ∫ x in U, c * (partialDerivReal k ψ x : ℂ) = 0 := by
    rw [integral_const_mul]
    have hcast : ∫ x in U, (partialDerivReal k ψ x : ℂ) =
        ((∫ x in U, partialDerivReal k ψ x : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm
        ((hψ.partialDerivReal k).2.1.continuous.integrable_of_hasCompactSupport
          (hψ.partialDerivReal k).1).integrableOn
    rw [hcast, setIntegral_partialDeriv_eq_zero_of_isSmoothCompactSupportedOn hψ k]
    simp
  have hint_f (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn U ψ) :
      Integrable (fun x ↦ pH x * (partialDerivReal k ψ x : ℂ)) (volume.restrict U) :=
    integrable_mul_of_locallyIntegrableOn hsub h_pH.1.1 h_pH.2.1 (hψ.partialDerivReal k)
  have h1 : Integrable (fun x ↦ pH x * ((partialDerivReal k a x : ℂ) +
      Complex.I * (partialDerivReal k b x : ℂ))) (volume.restrict U) :=
    ((hint_f a ha).add ((hint_f b hb).const_mul Complex.I)).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.add_apply]; ring)
  have h2 : Integrable (fun x ↦ c * ((partialDerivReal k a x : ℂ) +
      Complex.I * (partialDerivReal k b x : ℂ))) (volume.restrict U) :=
    ((hint_c a ha).add ((hint_c b hb).const_mul Complex.I)).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.add_apply]; ring)
  have hsub_int : ∫ x in U, (pH x - c) * ((partialDerivReal k a x : ℂ) +
      Complex.I * (partialDerivReal k b x : ℂ)) =
      (∫ x in U, pH x * ((partialDerivReal k a x : ℂ) +
        Complex.I * (partialDerivReal k b x : ℂ))) -
      (∫ x in U, c * ((partialDerivReal k a x : ℂ) +
        Complex.I * (partialDerivReal k b x : ℂ))) := by
    rw [← integral_sub h1 h2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have h2_zero : ∫ x in U, c * ((partialDerivReal k a x : ℂ) +
      Complex.I * (partialDerivReal k b x : ℂ)) = 0 := by
    have heq : ∫ x in U, c * ((partialDerivReal k a x : ℂ) +
        Complex.I * (partialDerivReal k b x : ℂ)) =
        (∫ x in U, c * (partialDerivReal k a x : ℂ)) +
          Complex.I * (∫ x in U, c * (partialDerivReal k b x : ℂ)) := by
      rw [← integral_const_mul,
        ← integral_add (hint_c a ha) ((hint_c b hb).const_mul Complex.I)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    rw [heq, hzero_c a ha, hzero_c b hb]; simp
  rw [hsub_int, h2_zero, sub_zero]

/-! ### Part 2: Smooth test-field real-part identities -/

private lemma partialDerivReal_crossE1Euclid3_self (k : Fin 3) (x : Euclid3) :
    partialDerivReal k (fun y : Euclid3 ↦ crossE1Euclid3 y k) x = 0 := by
  match k with
  | 0 =>
      have hEq : (fun y : Euclid3 ↦ crossE1Euclid3 y 0) = fun _ ↦ (0 : ℝ) :=
        funext fun y ↦ crossE1Euclid3_zero y
      rw [hEq]; simp [partialDerivReal_apply]
  | 1 =>
      have hEq : (fun y : Euclid3 ↦ crossE1Euclid3 y 1) =
          ⇑(-(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)) :=
        funext fun y ↦ crossE1Euclid3_one y
      rw [hEq, partialDerivReal_apply, ContinuousLinearMap.fderiv]
      simp
  | 2 =>
      have hEq : (fun y : Euclid3 ↦ crossE1Euclid3 y 2) =
          ⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : Euclid3 →L[ℝ] ℝ) :=
        funext fun y ↦ crossE1Euclid3_two y
      rw [hEq, partialDerivReal_apply, ContinuousLinearMap.fderiv]
      simp

private lemma smooth_re_weighted_grad_ibp {U : Set Euclid3} (k : Fin 3)
    {c : Euclid3 → ℝ} (hc_cd : ContDiff ℝ ∞ c)
    {a b : Euclid3 → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hsupp : IsSmoothCompactSupportedOn U (fun x ↦ c x * (a x ^ 2 + b x ^ 2))) :
    ∫ x in U, c x * (partialDerivReal k a x * a x + partialDerivReal k b x * b x) =
      -(1 / 2 : ℝ) * ∫ x in U, partialDerivReal k c x * (a x ^ 2 + b x ^ 2) := by
  have hsq_cd : ContDiff ℝ ∞ (fun y ↦ a y ^ 2 + b y ^ 2) := (ha.pow 2).add (hb.pow 2)
  have hpd_sq : ∀ x, partialDerivReal k (fun y ↦ a y ^ 2 + b y ^ 2) x =
      2 * (partialDerivReal k a x * a x + partialDerivReal k b x * b x) := fun x ↦ by
    have hEq : (fun y ↦ a y ^ 2 + b y ^ 2) = fun y ↦ a y * a y + b y * b y :=
      funext fun y ↦ by ring
    rw [hEq]
    have hfd := ((ha.mul ha).differentiable (by simp) x).hasFDerivAt.fun_add
      ((hb.mul hb).differentiable (by simp) x).hasFDerivAt
    rw [partialDerivReal_apply, hfd.fderiv]
    simp only [add_apply, ← partialDerivReal_apply]
    rw [partialDerivReal_mul_eq ha ha k x, partialDerivReal_mul_eq hb hb k x]
    ring
  have hprod : ∀ x, partialDerivReal k (fun y ↦ c y * (a y ^ 2 + b y ^ 2)) x =
      partialDerivReal k c x * (a x ^ 2 + b x ^ 2) +
        2 * (c x * (partialDerivReal k a x * a x + partialDerivReal k b x * b x)) := fun x ↦ by
    rw [partialDerivReal_mul_eq hc_cd hsq_cd k x, hpd_sq x]; ring
  have hcs1 : HasCompactSupport (fun x ↦ partialDerivReal k c x * (a x ^ 2 + b x ^ 2)) := by
    have hts2 : tsupport (fun x ↦ partialDerivReal k c x * (a x ^ 2 + b x ^ 2)) ⊆
        tsupport (fun x ↦ c x * (a x ^ 2 + b x ^ 2)) := by
      refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
      by_contra hnot
      have hopen : IsOpen (tsupport (fun y ↦ c y * (a y ^ 2 + b y ^ 2)))ᶜ :=
        (isClosed_tsupport _).isOpen_compl
      by_cases hab : a x ^ 2 + b x ^ 2 = 0
      · exact hx (by simp [hab])
      · have hpos : 0 < a x ^ 2 + b x ^ 2 :=
          lt_of_le_of_ne (by positivity) (Ne.symm hab)
        have hopen2 : IsOpen {y | 0 < a y ^ 2 + b y ^ 2} :=
          isOpen_lt continuous_const hsq_cd.continuous
        have hev : c =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(hopen.inter hopen2).mem_nhds ⟨hnot, hpos⟩] with y ⟨hy1, hy2⟩
          have hz : c y * (a y ^ 2 + b y ^ 2) = 0 :=
            image_eq_zero_of_notMem_tsupport (f := fun z ↦ c z * (a z ^ 2 + b z ^ 2)) hy1
          exact (mul_eq_zero.1 hz).resolve_right hy2.ne'
        have hdc0 : partialDerivReal k c x = 0 := by
          rw [partialDerivReal_apply, hev.fderiv_eq]; simp
        exact hx (by dsimp only; rw [hdc0, zero_mul])
    exact hsupp.1.of_isClosed_subset (isClosed_tsupport _) hts2
  have hint1 : Integrable (fun x ↦ partialDerivReal k c x * (a x ^ 2 + b x ^ 2))
      (volume.restrict U) :=
    (((contDiff_partialDerivReal k hc_cd).continuous.mul
      hsq_cd.continuous).integrable_of_hasCompactSupport hcs1).integrableOn
  have hint0 : Integrable (fun x ↦ partialDerivReal k (fun y ↦ c y * (a y ^ 2 + b y ^ 2)) x)
      (volume.restrict U) :=
    ((hsupp.partialDerivReal k).2.1.continuous.integrable_of_hasCompactSupport
      (hsupp.partialDerivReal k).1).integrableOn
  have h2_eq : (fun x ↦ c x * (partialDerivReal k a x * a x + partialDerivReal k b x * b x)) =
      fun x ↦ (1 / 2 : ℝ) * (partialDerivReal k (fun y ↦ c y * (a y ^ 2 + b y ^ 2)) x -
        partialDerivReal k c x * (a x ^ 2 + b x ^ 2)) :=
    funext fun x ↦ by rw [hprod x]; ring
  rw [h2_eq, integral_const_mul, integral_sub hint0 hint1,
    setIntegral_partialDeriv_eq_zero_of_isSmoothCompactSupportedOn hsupp k]
  ring

private lemma continuous_classicalGradVec3C_of_test {U : Set Euclid3} {Φ : Euclid3 → Vec3C}
    (hΦ : IsSmoothCompactVec3TestOn U Φ) (j k : Fin 3) :
    Continuous (fun x ↦ classicalGradVec3C Φ x (j, k)) := by
  have hEq : (fun x ↦ classicalGradVec3C Φ x (j, k)) = fun x ↦
      ((partialDerivReal k (fun y ↦ (Φ y j).re) x : ℝ) : ℂ) +
        Complex.I * ((partialDerivReal k (fun y ↦ (Φ y j).im) x : ℝ) : ℂ) :=
    funext fun x ↦ by apply Complex.ext <;> simp [classicalGradVec3C_apply]
  rw [hEq]
  exact (Complex.continuous_ofReal.comp ((hΦ j).1.partialDerivReal k).2.1.continuous).add
    ((continuous_const (y := Complex.I)).mul
      (Complex.continuous_ofReal.comp ((hΦ j).2.partialDerivReal k).2.1.continuous))

private lemma continuous_conj_of_test {U : Set Euclid3} {Φ : Euclid3 → Vec3C}
    (hΦ : IsSmoothCompactVec3TestOn U Φ) (j : Fin 3) :
    Continuous (fun x ↦ starRingEnd ℂ (Φ x j)) := by
  have hEq : (fun x ↦ starRingEnd ℂ (Φ x j)) = fun x ↦
      (((Φ x j).re : ℝ) : ℂ) - Complex.I * (((Φ x j).im : ℝ) : ℂ) :=
    funext fun x ↦ by apply Complex.ext <;> simp
  rw [hEq]
  exact (Complex.continuous_ofReal.comp (hΦ j).1.2.1.continuous).sub
    ((continuous_const (y := Complex.I)).mul
      (Complex.continuous_ofReal.comp (hΦ j).2.2.1.continuous))

private lemma tsupport_re_sq_add_im_sq_subset {U : Set Euclid3} {Φ : Euclid3 → Vec3C}
    (hΦ : IsSmoothCompactVec3TestOn U Φ) (j : Fin 3) :
    tsupport (fun y ↦ (Φ y j).re ^ 2 + (Φ y j).im ^ 2) ⊆ U := by
  intro x hx
  have h1 : tsupport (fun z ↦ (Φ z j).re ^ 2) ⊆ tsupport (fun z ↦ (Φ z j).re) := by
    have hpow : (fun z ↦ (Φ z j).re ^ 2) = fun z ↦ (Φ z j).re * (Φ z j).re :=
      funext fun z ↦ sq _
    rw [hpow]; exact tsupport_mul_subset_left
  have h2 : tsupport (fun z ↦ (Φ z j).im ^ 2) ⊆ tsupport (fun z ↦ (Φ z j).im) := by
    have hpow : (fun z ↦ (Φ z j).im ^ 2) = fun z ↦ (Φ z j).im * (Φ z j).im :=
      funext fun z ↦ sq _
    rw [hpow]; exact tsupport_mul_subset_left
  have hadd := tsupport_add (f := fun z ↦ (Φ z j).re ^ 2) (g := fun z ↦ (Φ z j).im ^ 2)
  rcases (subset_trans hadd (union_subset_union h1 h2)) hx with hr | hi
  · exact (hΦ j).1.2.2 hr
  · exact (hΦ j).2.2.2 hi

/-- The real part of the radial-cutoff rotational convection pairing vanishes on $\Omega_{R_2}$
for smooth tests compactly supported in $\Omega$ whenever $2 R < R_2$. -/
theorem smooth_re_convection_radialCutoff_eq_zero {Ω : Set Euclid3} {R R₂ : ℝ}
    (hR : 0 < R) (hR₂ : 2 * R < R₂) {Φ : Euclid3 → Vec3C}
    (hΦ : IsSmoothCompactVec3TestOn Ω Φ) :
    (∫ x in truncatedDomain Ω R₂, ∑ j : Fin 3,
      (∑ k : Fin 3, (crossE1Euclid3 x k : ℂ) * classicalGradVec3C Φ x (j, k)) *
        (radialCutoff R x : ℂ) * starRingEnd ℂ (Φ x j)).re = 0 := by
  let ΩR₂ := truncatedDomain Ω R₂
  let χ := radialCutoff R
  have hint_jk (j k : Fin 3) : Integrable (fun x ↦
      (crossE1Euclid3 x k : ℂ) * classicalGradVec3C Φ x (j, k) *
        (χ x : ℂ) * starRingEnd ℂ (Φ x j)) (volume.restrict ΩR₂) := by
    have hcont : Continuous (fun x ↦ (crossE1Euclid3 x k : ℂ) * classicalGradVec3C Φ x (j, k) *
        (χ x : ℂ) * starRingEnd ℂ (Φ x j)) :=
      (((Complex.continuous_ofReal.comp (contDiff_crossE1Euclid3_apply k).continuous).mul
        (continuous_classicalGradVec3C_of_test hΦ j k)).mul
        (Complex.continuous_ofReal.comp (contDiff_radialCutoff R).continuous)).mul
        (continuous_conj_of_test hΦ j)
    have hcs : HasCompactSupport (fun x ↦ (crossE1Euclid3 x k : ℂ) *
        classicalGradVec3C Φ x (j, k) * (χ x : ℂ) * starRingEnd ℂ (Φ x j)) :=
      (((hasCompactSupport_radialCutoff hR).comp_left Complex.ofReal_zero).mul_left).mul_right
    exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn
  have hsum_int : Integrable (fun x ↦ ∑ j : Fin 3,
      (∑ k : Fin 3, (crossE1Euclid3 x k : ℂ) * classicalGradVec3C Φ x (j, k)) *
        (χ x : ℂ) * starRingEnd ℂ (Φ x j)) (volume.restrict ΩR₂) := by
    have hEq : (fun x ↦ ∑ j : Fin 3,
        (∑ k : Fin 3, (crossE1Euclid3 x k : ℂ) * classicalGradVec3C Φ x (j, k)) *
          (χ x : ℂ) * starRingEnd ℂ (Φ x j)) =
        fun x ↦ ∑ j : Fin 3, ∑ k : Fin 3,
          (crossE1Euclid3 x k : ℂ) * classicalGradVec3C Φ x (j, k) *
            (χ x : ℂ) * starRingEnd ℂ (Φ x j) :=
      funext fun x ↦ Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul, Finset.sum_mul]
    rw [hEq]
    exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_jk j k
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hsum_int]
  simp only [Complex.reCLM_apply, Complex.re_sum]
  rw [integral_finsetSum _ fun j _ ↦ by
    have hEq : (fun x ↦ ((∑ k : Fin 3, (crossE1Euclid3 x k : ℂ) *
        classicalGradVec3C Φ x (j, k)) * (χ x : ℂ) * starRingEnd ℂ (Φ x j)).re) =
        fun x ↦ ∑ k : Fin 3, ((crossE1Euclid3 x k : ℂ) * classicalGradVec3C Φ x (j, k) *
          (χ x : ℂ) * starRingEnd ℂ (Φ x j)).re :=
      funext fun x ↦ by rw [Finset.sum_mul, Finset.sum_mul, Complex.re_sum]
    rw [hEq]
    exact integrable_finsetSum _ fun k _ ↦ Complex.reCLM.integrable_comp (hint_jk j k)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hpt_jk (k : Fin 3) (x : Euclid3) :
      ((crossE1Euclid3 x k : ℂ) * classicalGradVec3C Φ x (j, k) *
        (χ x : ℂ) * starRingEnd ℂ (Φ x j)).re =
      (χ x * crossE1Euclid3 x k) *
        (partialDerivReal k (fun y ↦ (Φ y j).re) x * (Φ x j).re +
          partialDerivReal k (fun y ↦ (Φ y j).im) x * (Φ x j).im) := by
    simp only [classicalGradVec3C_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hre_j : (fun x ↦ ((∑ k : Fin 3, (crossE1Euclid3 x k : ℂ) *
      classicalGradVec3C Φ x (j, k)) * (χ x : ℂ) * starRingEnd ℂ (Φ x j)).re) =
      fun x ↦ ∑ k : Fin 3, (χ x * crossE1Euclid3 x k) *
        (partialDerivReal k (fun y ↦ (Φ y j).re) x * (Φ x j).re +
          partialDerivReal k (fun y ↦ (Φ y j).im) x * (Φ x j).im) :=
    funext fun x ↦ by
      rw [Finset.sum_mul, Finset.sum_mul, Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ ↦ hpt_jk k x
  rw [hre_j, integral_finsetSum _ fun k _ ↦ (Complex.reCLM.integrable_comp (hint_jk j k)).congr
    (ae_of_all _ fun x ↦ hpt_jk k x)]
  have hibp_k (k : Fin 3) :
      ∫ x in ΩR₂, (χ x * crossE1Euclid3 x k) *
          (partialDerivReal k (fun y ↦ (Φ y j).re) x * (Φ x j).re +
            partialDerivReal k (fun y ↦ (Φ y j).im) x * (Φ x j).im) =
        -(1 / 2 : ℝ) * ∫ x in ΩR₂, partialDerivReal k (fun y ↦ χ y * crossE1Euclid3 y k) x *
          ((Φ x j).re ^ 2 + (Φ x j).im ^ 2) := by
    have hsupp : IsSmoothCompactSupportedOn ΩR₂
        (fun x ↦ (χ x * crossE1Euclid3 x k) * ((Φ x j).re ^ 2 + (Φ x j).im ^ 2)) := by
      refine ⟨((hasCompactSupport_radialCutoff hR).mul_right).mul_right,
        ((contDiff_radialCutoff R).mul (contDiff_crossE1Euclid3_apply k)).mul
          (((hΦ j).1.2.1.pow 2).add ((hΦ j).2.2.1.pow 2)), fun x hx ↦ ?_⟩
      have h1 : x ∈ tsupport χ := tsupport_mul_subset_left (tsupport_mul_subset_left hx)
      have hΩx : x ∈ Ω := tsupport_re_sq_add_im_sq_subset hΦ j (tsupport_mul_subset_right hx)
      have hnorm : ‖x‖ ≤ 2 * R := mem_closedBall_zero_iff.1 (tsupport_radialCutoff_subset hR h1)
      exact mem_truncatedDomain.2 ⟨hΩx, by linarith⟩
    exact smooth_re_weighted_grad_ibp k
      ((contDiff_radialCutoff R).mul (contDiff_crossE1Euclid3_apply k))
      (hΦ j).1.2.1 (hΦ j).2.2.1 hsupp
  simp_rw [hibp_k]
  have hint_sq (k : Fin 3) : Integrable (fun x ↦
      partialDerivReal k (fun y ↦ χ y * crossE1Euclid3 y k) x *
        ((Φ x j).re ^ 2 + (Φ x j).im ^ 2)) (volume.restrict ΩR₂) := by
    have hcd := (contDiff_partialDerivReal k
      ((contDiff_radialCutoff R).mul (contDiff_crossE1Euclid3_apply k))).continuous.mul
      (((hΦ j).1.2.1.pow 2).add ((hΦ j).2.2.1.pow 2)).continuous
    have hcs_sq : HasCompactSupport (fun x ↦ (Φ x j).re ^ 2 + (Φ x j).im ^ 2) := by
      have h1 : HasCompactSupport (fun x ↦ (Φ x j).re ^ 2) := by
        have hEq :
            (fun x ↦ (Φ x j).re ^ 2) = (fun x ↦ (Φ x j).re) * (fun x ↦ (Φ x j).re) :=
          funext fun x ↦ sq _
        rw [hEq]; exact (hΦ j).1.1.mul_right
      have h2 : HasCompactSupport (fun x ↦ (Φ x j).im ^ 2) := by
        have hEq :
            (fun x ↦ (Φ x j).im ^ 2) = (fun x ↦ (Φ x j).im) * (fun x ↦ (Φ x j).im) :=
          funext fun x ↦ sq _
        rw [hEq]; exact (hΦ j).2.1.mul_right
      exact h1.add h2
    exact (hcd.integrable_of_hasCompactSupport hcs_sq.mul_left).integrableOn
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun k _ ↦ hint_sq k]
  have hzero : (fun x ↦
      ∑ k : Fin 3, partialDerivReal k (fun y ↦ χ y * crossE1Euclid3 y k) x *
        ((Φ x j).re ^ 2 + (Φ x j).im ^ 2)) = fun _ ↦ (0 : ℝ) := by
    funext x
    rw [← Finset.sum_mul]
    have hdiv0 : ∑ k : Fin 3, partialDerivReal k (fun y ↦ χ y * crossE1Euclid3 y k) x = 0 := by
      have h1 : ∀ k : Fin 3, partialDerivReal k (fun y ↦ χ y * crossE1Euclid3 y k) x =
          crossE1Euclid3 x k * partialDerivReal k χ x := fun k ↦ by
        rw [partialDerivReal_mul_eq (contDiff_radialCutoff R) (contDiff_crossE1Euclid3_apply k)
          k x, partialDerivReal_crossE1Euclid3_self k x]
        ring
      simp_rw [h1]
      exact sum_crossE1Euclid3_mul_partialDerivReal_radialCutoff R x
    rw [hdiv0, zero_mul]
  rw [hzero, integral_zero, mul_zero]

/-- Smooth integration-by-parts identity rewriting $\mathrm{Re} \int_{\Omega_{R_2}}
(D\Phi \cdot \nabla\chi_R) \cdot \overline{\Phi}$ as $-\frac{1}{2} \int_{\Omega_{R_2}}
(\Delta \chi_R) \|\Phi\|^2$ for smooth tests compactly supported in $\Omega$ whenever
$2 R < R_2$. -/
theorem smooth_re_gradCutoff_eq_neg_half_laplacian {Ω : Set Euclid3} {R R₂ : ℝ}
    (hR : 0 < R) (hR₂ : 2 * R < R₂) {Φ : Euclid3 → Vec3C}
    (hΦ : IsSmoothCompactVec3TestOn Ω Φ) :
    (∫ x in truncatedDomain Ω R₂, ∑ j : Fin 3, ∑ k : Fin 3,
      classicalGradVec3C Φ x (j, k) *
        (partialDerivReal k (radialCutoff R) x : ℂ) * starRingEnd ℂ (Φ x j)).re =
      -(1 / 2 : ℝ) * ∫ x in truncatedDomain Ω R₂,
        (∑ k : Fin 3, partialDerivReal k (partialDerivReal k (radialCutoff R)) x) *
          ‖Φ x‖ ^ 2 := by
  let ΩR₂ := truncatedDomain Ω R₂
  let χ := radialCutoff R
  have hint_jk (j k : Fin 3) : Integrable (fun x ↦
      classicalGradVec3C Φ x (j, k) * (partialDerivReal k χ x : ℂ) *
        starRingEnd ℂ (Φ x j)) (volume.restrict ΩR₂) := by
    have hcont : Continuous (fun x ↦ classicalGradVec3C Φ x (j, k) *
        (partialDerivReal k χ x : ℂ) * starRingEnd ℂ (Φ x j)) :=
      ((continuous_classicalGradVec3C_of_test hΦ j k).mul
        (Complex.continuous_ofReal.comp
          ((isSmoothCompactSupportedOn_radialCutoff hR).partialDerivReal k).2.1.continuous)).mul
        (continuous_conj_of_test hΦ j)
    have hcs : HasCompactSupport (fun x ↦ classicalGradVec3C Φ x (j, k) *
        (partialDerivReal k χ x : ℂ) * starRingEnd ℂ (Φ x j)) :=
      (((isSmoothCompactSupportedOn_radialCutoff hR).partialDerivReal k).1.comp_left
        Complex.ofReal_zero).mul_left.mul_right
    exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn
  have hsum_int : Integrable (fun x ↦ ∑ j : Fin 3, ∑ k : Fin 3,
      classicalGradVec3C Φ x (j, k) * (partialDerivReal k χ x : ℂ) *
        starRingEnd ℂ (Φ x j)) (volume.restrict ΩR₂) :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_jk j k
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hsum_int]
  simp only [Complex.reCLM_apply, Complex.re_sum]
  rw [integral_finsetSum_finsetSum fun j k ↦ by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.integrable_comp (hint_jk j k)]
  have hibp_jk (j k : Fin 3) :
      ∫ x in ΩR₂, (classicalGradVec3C Φ x (j, k) * (partialDerivReal k χ x : ℂ) *
          starRingEnd ℂ (Φ x j)).re =
        -(1 / 2 : ℝ) * ∫ x in ΩR₂, partialDerivReal k (partialDerivReal k χ) x *
          ((Φ x j).re ^ 2 + (Φ x j).im ^ 2) := by
    have hre_eq : (fun x ↦ (classicalGradVec3C Φ x (j, k) * (partialDerivReal k χ x : ℂ) *
        starRingEnd ℂ (Φ x j)).re) =
        fun x ↦ partialDerivReal k χ x *
          (partialDerivReal k (fun y ↦ (Φ y j).re) x * (Φ x j).re +
            partialDerivReal k (fun y ↦ (Φ y j).im) x * (Φ x j).im) :=
      funext fun x ↦ by
        simp only [classicalGradVec3C_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.conj_re, Complex.conj_im]
        ring
    rw [hre_eq]
    have hsupp : IsSmoothCompactSupportedOn ΩR₂
        (fun x ↦ partialDerivReal k χ x * ((Φ x j).re ^ 2 + (Φ x j).im ^ 2)) := by
      have hdχ := (isSmoothCompactSupportedOn_radialCutoff hR).partialDerivReal k
      refine ⟨hdχ.1.mul_right,
        hdχ.2.1.mul (((hΦ j).1.2.1.pow 2).add ((hΦ j).2.2.1.pow 2)), fun x hx ↦ ?_⟩
      have h1 : x ∈ tsupport (partialDerivReal k χ) := tsupport_mul_subset_left hx
      have hnorm : ‖x‖ ≤ 2 * R := by
        by_contra hgt
        push Not at hgt
        have hopen : IsOpen {y : Euclid3 | 2 * R < ‖y‖} :=
          isOpen_lt continuous_const continuous_norm
        have hnot : x ∉ tsupport (partialDerivReal k χ) :=
          notMem_tsupport_iff_eventuallyEq.2 <| Filter.eventually_of_mem (hopen.mem_nhds hgt)
            fun y hy ↦ partialDerivReal_radialCutoff_eq_zero_of_gt hR k hy
        exact hnot h1
      have hΩx : x ∈ Ω := tsupport_re_sq_add_im_sq_subset hΦ j (tsupport_mul_subset_right hx)
      exact mem_truncatedDomain.2 ⟨hΩx, by linarith⟩
    exact smooth_re_weighted_grad_ibp k (contDiff_partialDerivReal k (contDiff_radialCutoff R))
      (hΦ j).1.2.1 (hΦ j).2.2.1 hsupp
  have hint_rhs (j k : Fin 3) : Integrable (fun x ↦ partialDerivReal k (partialDerivReal k χ) x *
      ((Φ x j).re ^ 2 + (Φ x j).im ^ 2)) (volume.restrict ΩR₂) := by
    have hd2 :=
      ((isSmoothCompactSupportedOn_radialCutoff hR).partialDerivReal k).partialDerivReal k
    exact ((hd2.2.1.continuous.mul (((hΦ j).1.2.1.pow 2).add
      ((hΦ j).2.2.1.pow 2)).continuous).integrable_of_hasCompactSupport
      hd2.1.mul_right).integrableOn
  have hsum_step : ∑ j : Fin 3, ∑ k : Fin 3,
      ∫ x in ΩR₂, (classicalGradVec3C Φ x (j, k) * (partialDerivReal k χ x : ℂ) *
        starRingEnd ℂ (Φ x j)).re =
      -(1 / 2 : ℝ) * ∫ x in ΩR₂, ∑ j : Fin 3, ∑ k : Fin 3,
        partialDerivReal k (partialDerivReal k χ) x * ((Φ x j).re ^ 2 + (Φ x j).im ^ 2) := by
    rw [integral_finsetSum_finsetSum hint_rhs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hibp_jk j k
  rw [hsum_step]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Finset.sum_comm]
  have hnorm_sq : ∑ j : Fin 3, ((Φ x j).re ^ 2 + (Φ x j).im ^ 2) = ‖Φ x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp_rw [← Finset.mul_sum, hnorm_sq, ← Finset.sum_mul]
  rfl

end EnergyPairingHelpers

end PaperLib.Analysis.StokesOseenExterior
