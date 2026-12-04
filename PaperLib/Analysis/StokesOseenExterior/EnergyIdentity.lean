/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.StokesOseenExterior.EnergyPairing
public import PaperLib.Analysis.StokesOseenExterior.FarFieldDecay

import PaperLib.Analysis.StokesOseenExterior.ZeroTraceApprox

/-!
# Exterior Pure-Stokes Cut-Off $L^2$ Energy Identity

This module proves `TauCeti.PDE.energy_identity_radialCutoff`: for a strong homogeneous pure-Stokes
($\lambda = 0$) rotating resolvent solution $(v, p)$ on a connected $C^{1, 1}$ exterior domain
$\Omega \subset \mathbb{R}^3$, testing the strong momentum equation against
$\chi_R \overline{\Phi_n}$ along a $W^{1, 2}(\Omega_{3R})$ smooth compactly supported
approximating sequence $\Phi_n \to v$, taking real parts, and passing $n \to \infty$ yields
$$
\int_{\Omega_{3R}} \chi_R \|Dv\|^2
  = \frac{1}{2} \int_{\Omega_{3R}} (\Delta \chi_R) \|v\|^2
  + \mathrm{Re} \int_{\Omega_{3R}} (p_H - c) (\nabla \chi_R \cdot \overline{v}).
$$
-/

@[expose] public section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal

section EnergyIdentityProof

open PaperLib.Analysis.StokesOseenExterior

private lemma isSmoothCompactVec3TestOn_mono {U Ω : Set Euclid3} (hsub : U ⊆ Ω)
    {Φ : Euclid3 → Vec3C} (hΦ : IsSmoothCompactVec3TestOn U Φ) :
    IsSmoothCompactVec3TestOn Ω Φ :=
  fun j ↦ ⟨⟨(hΦ j).1.1, (hΦ j).1.2.1, (hΦ j).1.2.2.trans hsub⟩,
    ⟨(hΦ j).2.1, (hΦ j).2.2.1, (hΦ j).2.2.2.trans hsub⟩⟩

private lemma energy_step_sum_eq_zero {Ω : Set Euclid3}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) {om s R C₁ : ℝ}
    (hR : 0 < R) (hC₁ : 0 < C₁)
    (hχ_d1 : ∀ x (k : Fin 3), |partialDerivReal k (radialCutoff R) x| ≤ C₁ / R)
    {v Φ : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C}
    {p pH : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C} {c : ℂ}
    (hhess : HasWeakSpatialHessVec Ω v Dv D2v) (hgradp : HasWeakGradScalarOn Ω p Dp)
    (hpH_ae : pH =ᵐ[volume.restrict Ω] p)
    (hmom_3 : ∀ᵐ x ∂(volume.restrict (truncatedDomain Ω (3 * R))),
      (Complex.I * (s : ℂ)) • v x + (om : ℂ) • rotationalDriftVal x (v x) (Dv x) -
        laplacianOfHess (D2v x) + Dp x = 0)
    (hv2 : MemLp v 2 (volume.restrict (truncatedDomain Ω (3 * R))))
    (hDv2 : MemLp Dv 2 (volume.restrict (truncatedDomain Ω (3 * R))))
    (hp2 : MemLp (fun x ↦ pH x - c) 2 (volume.restrict (truncatedDomain Ω (3 * R))))
    (hD2v1 : Integrable D2v (volume.restrict (truncatedDomain Ω (3 * R))))
    (hDp1 : Integrable Dp (volume.restrict (truncatedDomain Ω (3 * R))))
    (hΦ : IsSmoothCompactVec3TestOn (truncatedDomain Ω (9 * R)) Φ) :
    let Ω3R := truncatedDomain Ω (3 * R)
    let χ := radialCutoff R
    (∫ x in Ω3R, ∑ j : Fin 3,
      (Complex.I * (s : ℂ)) * v x j * (χ x : ℂ) * starRingEnd ℂ (Φ x j)) +
    (∫ x in Ω3R, ∑ j : Fin 3,
      (om : ℂ) * crossE1Vec3C (v x) j * (χ x : ℂ) * starRingEnd ℂ (Φ x j)) +
    (-∫ x in Ω3R, ∑ j : Fin 3,
      (om : ℂ) * (∑ k : Fin 3, (crossE1Euclid3 x k : ℂ) * Dv x (j, k)) *
        (χ x : ℂ) * starRingEnd ℂ (Φ x j)) +
    ((∫ x in Ω3R, ∑ j : Fin 3, ∑ k : Fin 3,
        Dv x (j, k) * (χ x : ℂ) * starRingEnd ℂ (classicalGradVec3C Φ x (j, k))) +
      (∫ x in Ω3R, ∑ j : Fin 3, ∑ k : Fin 3,
        Dv x (j, k) * (partialDerivReal k χ x : ℂ) * starRingEnd ℂ (Φ x j))) +
    ((-∫ x in Ω3R, ∑ j : Fin 3,
        (pH x - c) * (χ x : ℂ) * starRingEnd ℂ (classicalGradVec3C Φ x (j, j))) +
      (-∫ x in Ω3R, ∑ j : Fin 3,
        (pH x - c) * (partialDerivReal j χ x : ℂ) * starRingEnd ℂ (Φ x j))) = 0 := by
  intro Ω3R χ
  set μ := volume.restrict Ω3R
  have hΩ3R_sub_Ω : Ω3R ⊆ Ω := fun x hx ↦ (mem_truncatedDomain.1 hx).1
  have hΩ9R_sub_Ω : truncatedDomain Ω (9 * R) ⊆ Ω := fun x hx ↦ (mem_truncatedDomain.1 hx).1
  have hΩ3R_sub_9 : Ω3R ⊆ truncatedDomain Ω (9 * R) := fun x hx ↦
    mem_truncatedDomain.2 ⟨(mem_truncatedDomain.1 hx).1, by linarith [(mem_truncatedDomain.1 hx).2]⟩
  have hΦ2 : MemLp Φ 2 μ :=
    ((memLp_of_isSmoothCompactVec3TestOn_lp hΦ 2
      (U := truncatedDomain Ω (9 * R))).1).mono_measure (Measure.restrict_mono hΩ3R_sub_9 le_rfl)
  have hDΦ2 : MemLp (classicalGradVec3C Φ) 2 μ :=
    ((memLp_of_isSmoothCompactVec3TestOn_lp hΦ 2
      (U := truncatedDomain Ω (9 * R))).2.1).mono_measure (Measure.restrict_mono hΩ3R_sub_9 le_rfl)
  have hfin3 : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]; exact volume_truncatedDomain_lt_top Ω (3 * R)⟩
  have hΦΩ : IsSmoothCompactVec3TestOn Ω Φ := isSmoothCompactVec3TestOn_mono hΩ9R_sub_Ω hΦ
  have hψ_re (j : Fin 3) :=
    isSmoothCompactSupportedOn_radialCutoff_mul (R₂ := 3 * R) hR (by linarith) (hΦΩ j).1
  have hψ_im (j : Fin 3) : IsSmoothCompactSupportedOn Ω3R (fun x ↦ -(χ x * (Φ x j).im)) := by
    have h0 := isSmoothCompactSupportedOn_radialCutoff_mul (R₂ := 3 * R) hR (by linarith) (hΦΩ j).2
    exact ⟨h0.1.neg, h0.2.1.neg, by simpa [tsupport_neg] using h0.2.2⟩
  have hψ_eq (j : Fin 3) (x : Euclid3) :
      (χ x : ℂ) * starRingEnd ℂ (Φ x j) =
        ((χ x * (Φ x j).re : ℝ) : ℂ) + Complex.I * ((-(χ x * (Φ x j).im) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  have hψ_pd_eq (j k : Fin 3) (x : Euclid3) :
      ((partialDerivReal k (fun y ↦ χ y * (Φ y j).re) x : ℝ) : ℂ) +
        Complex.I * ((partialDerivReal k (fun y ↦ -(χ y * (Φ y j).im)) x : ℝ) : ℂ) =
      (partialDerivReal k χ x : ℂ) * starRingEnd ℂ (Φ x j) +
        (χ x : ℂ) * starRingEnd ℂ (classicalGradVec3C Φ x (j, k)) := by
    have h1 : partialDerivReal k (fun y ↦ χ y * (Φ y j).re) x =
        partialDerivReal k χ x * (Φ x j).re + χ x * partialDerivReal k (fun y ↦ (Φ y j).re) x :=
      partialDerivReal_mul_eq (contDiff_radialCutoff R) (hΦ j).1.2.1 k x
    have h2 : partialDerivReal k (fun y ↦ -(χ y * (Φ y j).im)) x =
        -(partialDerivReal k χ x * (Φ x j).im +
          χ x * partialDerivReal k (fun y ↦ (Φ y j).im) x) := by
      have hfd := (((contDiff_radialCutoff R).mul (hΦ j).2.2.1).differentiable
        (by simp) x).hasFDerivAt.neg
      have hneg : partialDerivReal k (fun y ↦ -(χ y * (Φ y j).im)) x =
          -partialDerivReal k (fun y ↦ χ y * (Φ y j).im) x := by
        change (fderiv ℝ (-fun y ↦ radialCutoff R y * (Φ y j).im) x)
          (EuclideanSpace.single k 1) = _
        rw [hfd.fderiv]; simp [partialDerivReal_apply]; rfl
      rw [hneg, partialDerivReal_mul_eq (contDiff_radialCutoff R) (hΦ j).2.2.1 k x]
    apply Complex.ext
    · simp only [classicalGradVec3C_apply, Complex.add_re, Complex.mul_re, Complex.neg_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im, map_add, map_mul, Complex.conj_I, h1]
      ring
    · simp only [classicalGradVec3C_apply, Complex.add_im, Complex.mul_im, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im, map_add, map_mul, Complex.conj_I, h2]
      ring
  have hmul_int {f : Euclid3 → ℂ} (hf : Integrable f μ) (j : Fin 3) :
      Integrable (fun x ↦ f x * ((χ x : ℂ) * starRingEnd ℂ (Φ x j))) μ := by
    obtain ⟨M₁, hM₁⟩ := (hψ_re j).2.1.continuous.bounded_above_of_compact_support (hψ_re j).1
    obtain ⟨M₂, hM₂⟩ := (hψ_im j).2.1.continuous.bounded_above_of_compact_support (hψ_im j).1
    have hcont : Continuous (fun x ↦ (χ x : ℂ) * starRingEnd ℂ (Φ x j)) := by
      rw [funext (hψ_eq j)]
      exact (Complex.continuous_ofReal.comp (hψ_re j).2.1.continuous).add
        ((continuous_const (y := Complex.I)).mul
          (Complex.continuous_ofReal.comp (hψ_im j).2.1.continuous))
    refine (hf.norm.const_mul (max M₁ 0 + max M₂ 0)).mono'
      (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, mul_comm (max M₁ 0 + max M₂ 0)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [hψ_eq j x]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real]; exact (hM₁ x).trans (le_max_left _ _)
    · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      exact (hM₂ x).trans (le_max_left _ _)
  have hi1 : Integrable (fun x ↦ ∑ j : Fin 3,
      (Complex.I * (s : ℂ)) * v x j * (χ x : ℂ) * starRingEnd ℂ (Φ x j)) μ :=
    integrable_finsetSum _ fun j _ ↦
      (hmul_int (((memLp_piLp_apply hv2 j).integrable one_le_two).const_mul
        (Complex.I * (s : ℂ))) j).congr (ae_of_all _ fun x ↦ by ring)
  have hi2 : Integrable (fun x ↦ ∑ j : Fin 3,
      (om : ℂ) * crossE1Vec3C (v x) j * (χ x : ℂ) * starRingEnd ℂ (Φ x j)) μ :=
    integrable_finsetSum _ fun j _ ↦ by
      have hc_int : Integrable (fun x ↦ crossE1Vec3C (v x) j) μ := by
        match j with
        | 0 => simp only [crossE1Vec3C_zero]; exact integrable_zero _ _ _
        | 1 =>
            simp only [crossE1Vec3C_one]
            exact ((memLp_piLp_apply hv2 2).integrable one_le_two).neg
        | 2 => simp only [crossE1Vec3C_two]; exact (memLp_piLp_apply hv2 1).integrable one_le_two
      exact (hmul_int (hc_int.const_mul (om : ℂ)) j).congr (ae_of_all _ fun x ↦ by ring)
  have hi3 : Integrable (fun x ↦ ∑ j : Fin 3,
      (om : ℂ) * (∑ k : Fin 3, (crossE1Euclid3 x k : ℂ) * Dv x (j, k)) *
        (χ x : ℂ) * starRingEnd ℂ (Φ x j)) μ :=
    integrable_finsetSum _ fun j _ ↦ by
      have hconv_int : Integrable (fun x ↦
          ∑ k : Fin 3, (crossE1Euclid3 x k : ℂ) * Dv x (j, k)) μ :=
        integrable_finsetSum _ fun k _ ↦
          (memLp_bounded_real_mul_two (by positivity : 0 ≤ 3 * R)
            (contDiff_crossE1Euclid3_apply k).continuous.aestronglyMeasurable
            (by
              filter_upwards [ae_restrict_mem
                (isOpen_truncatedDomain hΩ.isOpen (3 * R)).measurableSet] with x hx
              exact (norm_proj_le_euclid3 (crossE1Euclid3 x) k).trans
                ((norm_crossE1Euclid3_le x).trans (mem_truncatedDomain.1 hx).2.le))
            (memLp_piLp_apply hDv2 (j, k))).integrable one_le_two
      exact (hmul_int (hconv_int.const_mul (om : ℂ)) j).congr (ae_of_all _ fun x ↦ by ring)
  have hi4_jk (j k : Fin 3) : Integrable (fun x ↦
      D2v x (j, k, k) * (χ x : ℂ) * starRingEnd ℂ (Φ x j)) μ := by
    have hd_int : Integrable (fun x ↦ D2v x (j, k, k)) μ :=
      hD2v1.norm.mono'
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 × Fin 3 × Fin 3 ↦ ℂ)
          (j, k, k)).comp_aestronglyMeasurable hD2v1.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ PiLp.norm_apply_le (D2v x) (j, k, k))
    exact (hmul_int hd_int j).congr (ae_of_all _ fun x ↦ by ring)
  have hi4 : Integrable (fun x ↦ ∑ j : Fin 3,
      laplacianOfHess (D2v x) j * (χ x : ℂ) * starRingEnd ℂ (Φ x j)) μ :=
    (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hi4_jk j k).congr
      (ae_of_all _ fun x ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [laplacianOfHess_apply, Finset.sum_mul, Finset.sum_mul])
  have hi5_j (j : Fin 3) : Integrable (fun x ↦
      Dp x j * (χ x : ℂ) * starRingEnd ℂ (Φ x j)) μ := by
    have hdp_int : Integrable (fun x ↦ Dp x j) μ :=
      hDp1.norm.mono'
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) j).comp_aestronglyMeasurable
          hDp1.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ PiLp.norm_apply_le (Dp x) j)
    exact (hmul_int hdp_int j).congr (ae_of_all _ fun x ↦ by ring)
  have hi5 : Integrable (fun x ↦ ∑ j : Fin 3,
      Dp x j * (χ x : ℂ) * starRingEnd ℂ (Φ x j)) μ :=
    integrable_finsetSum _ fun j _ ↦ hi5_j j
  have hT4_eq : -(∫ x in Ω3R, ∑ j : Fin 3,
      laplacianOfHess (D2v x) j * (χ x : ℂ) * starRingEnd ℂ (Φ x j)) =
      (∫ x in Ω3R, ∑ j : Fin 3, ∑ k : Fin 3,
        Dv x (j, k) * (χ x : ℂ) * starRingEnd ℂ (classicalGradVec3C Φ x (j, k))) +
      (∫ x in Ω3R, ∑ j : Fin 3, ∑ k : Fin 3,
        Dv x (j, k) * (partialDerivReal k χ x : ℂ) * starRingEnd ℂ (Φ x j)) := by
    have hi4a_jk (j k : Fin 3) : Integrable (fun x ↦
        Dv x (j, k) * (χ x : ℂ) * starRingEnd ℂ (classicalGradVec3C Φ x (j, k))) μ :=
      (integrable_mul_and_norm_integral_le_two
        (memLp_mul_radialCutoff_two R (memLp_piLp_apply hDv2 (j, k)))
        (memLp_conj_two (memLp_piLp_apply hDΦ2 (j, k)))).1
    have hi4b_jk (j k : Fin 3) : Integrable (fun x ↦
        Dv x (j, k) * (partialDerivReal k χ x : ℂ) * starRingEnd ℂ (Φ x j)) μ :=
      (integrable_mul_and_norm_integral_le_two
        (memLp_mul_dchi_two hR hC₁ (fun x ↦ hχ_d1 x k) (memLp_piLp_apply hDv2 (j, k)))
        (memLp_conj_two (memLp_piLp_apply hΦ2 j))).1
    have h_lhs : ∫ x in Ω3R, ∑ j : Fin 3,
        laplacianOfHess (D2v x) j * (χ x : ℂ) * starRingEnd ℂ (Φ x j) =
        ∑ j : Fin 3, ∑ k : Fin 3,
          ∫ x in Ω3R, D2v x (j, k, k) * (χ x : ℂ) * starRingEnd ℂ (Φ x j) := by
      have hEq : (fun x ↦ ∑ j : Fin 3,
          laplacianOfHess (D2v x) j * (χ x : ℂ) * starRingEnd ℂ (Φ x j)) =
          fun x ↦ ∑ j : Fin 3, ∑ k : Fin 3,
            D2v x (j, k, k) * (χ x : ℂ) * starRingEnd ℂ (Φ x j) :=
        funext fun x ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [laplacianOfHess_apply, Finset.sum_mul, Finset.sum_mul]
      rw [hEq, integral_finsetSum_finsetSum hi4_jk]
    rw [h_lhs, ← Finset.sum_neg_distrib, integral_finsetSum_finsetSum hi4a_jk,
      integral_finsetSum_finsetSum hi4b_jk, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hstep := setIntegral_ibp_complex hΩ3R_sub_Ω (hhess.2 j k k).2 (hψ_re j) (hψ_im j)
      have hl : ∫ x in Ω3R, D2v x (j, k, k) * (χ x : ℂ) * starRingEnd ℂ (Φ x j) =
          ∫ x in Ω3R, D2v x (j, k, k) *
            (((χ x * (Φ x j).re : ℝ) : ℂ) +
              Complex.I * ((-(χ x * (Φ x j).im) : ℝ) : ℂ)) :=
        integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [mul_assoc, hψ_eq j x])
      have hr : ∫ x in Ω3R, Dv x (j, k) *
            (((partialDerivReal k (fun y ↦ χ y * (Φ y j).re) x : ℝ) : ℂ) +
              Complex.I * ((partialDerivReal k (fun y ↦ -(χ y * (Φ y j).im)) x : ℝ) : ℂ)) =
          (∫ x in Ω3R, Dv x (j, k) * (χ x : ℂ) *
              starRingEnd ℂ (classicalGradVec3C Φ x (j, k))) +
            (∫ x in Ω3R, Dv x (j, k) * (partialDerivReal k χ x : ℂ) *
              starRingEnd ℂ (Φ x j)) := by
        rw [← integral_add (hi4a_jk j k) (hi4b_jk j k)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hψ_pd_eq j k x]; ring)
      rw [hl, hstep, neg_neg, hr]
  have hT5_eq : ∫ x in Ω3R, ∑ j : Fin 3, Dp x j * (χ x : ℂ) * starRingEnd ℂ (Φ x j) =
      (-∫ x in Ω3R, ∑ j : Fin 3,
        (pH x - c) * (χ x : ℂ) * starRingEnd ℂ (classicalGradVec3C Φ x (j, j))) +
      (-∫ x in Ω3R, ∑ j : Fin 3,
        (pH x - c) * (partialDerivReal j χ x : ℂ) * starRingEnd ℂ (Φ x j)) := by
    have hi5a_j (j : Fin 3) : Integrable (fun x ↦
        (pH x - c) * (χ x : ℂ) * starRingEnd ℂ (classicalGradVec3C Φ x (j, j))) μ :=
      (integrable_mul_and_norm_integral_le_two
        (memLp_mul_radialCutoff_two R hp2)
        (memLp_conj_two (memLp_piLp_apply hDΦ2 (j, j)))).1
    have hi5b_j (j : Fin 3) : Integrable (fun x ↦
        (pH x - c) * (partialDerivReal j χ x : ℂ) * starRingEnd ℂ (Φ x j)) μ :=
      (integrable_mul_and_norm_integral_le_two
        (memLp_mul_dchi_two hR hC₁ (fun x ↦ hχ_d1 x j) hp2)
        (memLp_conj_two (memLp_piLp_apply hΦ2 j))).1
    rw [integral_finsetSum _ fun j _ ↦ hi5_j j,
      integral_finsetSum _ fun j _ ↦ hi5a_j j, integral_finsetSum _ fun j _ ↦ hi5b_j j,
      ← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hstep := setIntegral_ibp_sub_const hΩ3R_sub_Ω c (hgradp j) hpH_ae (hψ_re j) (hψ_im j)
    have hl : ∫ x in Ω3R, Dp x j * (χ x : ℂ) * starRingEnd ℂ (Φ x j) =
        ∫ x in Ω3R, Dp x j *
          (((χ x * (Φ x j).re : ℝ) : ℂ) +
            Complex.I * ((-(χ x * (Φ x j).im) : ℝ) : ℂ)) :=
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [mul_assoc, hψ_eq j x])
    have hr : ∫ x in Ω3R, (pH x - c) *
          (((partialDerivReal j (fun y ↦ χ y * (Φ y j).re) x : ℝ) : ℂ) +
            Complex.I * ((partialDerivReal j (fun y ↦ -(χ y * (Φ y j).im)) x : ℝ) : ℂ)) =
        (∫ x in Ω3R, (pH x - c) * (χ x : ℂ) *
            starRingEnd ℂ (classicalGradVec3C Φ x (j, j))) +
          (∫ x in Ω3R, (pH x - c) * (partialDerivReal j χ x : ℂ) *
            starRingEnd ℂ (Φ x j)) := by
      rw [← integral_add (hi5a_j j) (hi5b_j j)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hψ_pd_eq j j x]; ring)
    rw [hl, hstep, hr]
  rw [← hT4_eq, ← hT5_eq]
  have hcomb : (∫ x in Ω3R, ∑ j : Fin 3,
        (Complex.I * (s : ℂ)) * v x j * (χ x : ℂ) * starRingEnd ℂ (Φ x j)) +
      (∫ x in Ω3R, ∑ j : Fin 3,
        (om : ℂ) * crossE1Vec3C (v x) j * (χ x : ℂ) * starRingEnd ℂ (Φ x j)) +
      (-∫ x in Ω3R, ∑ j : Fin 3,
        (om : ℂ) * (∑ k : Fin 3, (crossE1Euclid3 x k : ℂ) * Dv x (j, k)) *
          (χ x : ℂ) * starRingEnd ℂ (Φ x j)) +
      (-∫ x in Ω3R, ∑ j : Fin 3,
        laplacianOfHess (D2v x) j * (χ x : ℂ) * starRingEnd ℂ (Φ x j)) +
      (∫ x in Ω3R, ∑ j : Fin 3,
        Dp x j * (χ x : ℂ) * starRingEnd ℂ (Φ x j)) =
      ∫ x in Ω3R, ∑ j : Fin 3,
        (((Complex.I * (s : ℂ)) • v x + (om : ℂ) • rotationalDriftVal x (v x) (Dv x) -
          laplacianOfHess (D2v x) + Dp x) j) *
          (χ x : ℂ) * starRingEnd ℂ (Φ x j) := by
    have hi12 := hi1.fun_add hi2
    have hi123 := hi12.fun_add hi3.fun_neg
    have hi1234 := hi123.fun_add hi4.fun_neg
    rw [← integral_neg, ← integral_neg, ← integral_add hi1 hi2,
      ← integral_add hi12 hi3.fun_neg,
      ← integral_add hi123 hi4.fun_neg,
      ← integral_add hi1234 hi5]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      rotationalDriftVal_apply, directionalConvect_apply]
    ring
  rw [hcomb]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hmom_3] with x hx
  rw [hx]
  simp

private lemma energy_T3_re_tendsto_zero {Ω : Set Euclid3}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) {om R : ℝ} (hR : 0 < R)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {Φseq : ℕ → Euclid3 → Vec3C}
    (hv2 : MemLp v 2 (volume.restrict (truncatedDomain Ω (3 * R))))
    (hDv2 : MemLp Dv 2 (volume.restrict (truncatedDomain Ω (3 * R))))
    (hΦ_test : ∀ n, IsSmoothCompactVec3TestOn (truncatedDomain Ω (9 * R)) (Φseq n))
    (hΦ2 : ∀ n, MemLp (Φseq n) 2 (volume.restrict (truncatedDomain Ω (3 * R))))
    (hDΦ2 : ∀ n, MemLp (classicalGradVec3C (Φseq n)) 2
      (volume.restrict (truncatedDomain Ω (3 * R))))
    (hlim_vj : ∀ j : Fin 3, Tendsto (fun n ↦
      lpNorm (fun x ↦ starRingEnd ℂ (v x j) - starRingEnd ℂ (Φseq n x j)) 2
        (volume.restrict (truncatedDomain Ω (3 * R)))) atTop (𝓝 0))
    (hlim_Djk : ∀ j k : Fin 3, Tendsto (fun n ↦
      lpNorm (fun x ↦ Dv x (j, k) - classicalGradVec3C (Φseq n) x (j, k)) 2
        (volume.restrict (truncatedDomain Ω (3 * R)))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (-∫ x in truncatedDomain Ω (3 * R), ∑ j : Fin 3,
      (om : ℂ) * (∑ k : Fin 3, (crossE1Euclid3 x k : ℂ) * Dv x (j, k)) *
        (radialCutoff R x : ℂ) * starRingEnd ℂ (Φseq n x j)).re) atTop (𝓝 0) := by
  let Ω3R := truncatedDomain Ω (3 * R)
  set μ := volume.restrict Ω3R
  let χ := radialCutoff R
  have hbd_χe (k : Fin 3) : ∀ᵐ x ∂μ, |χ x * crossE1Euclid3 x k| ≤ 3 * R := by
    filter_upwards [ae_restrict_mem (isOpen_truncatedDomain hΩ.isOpen (3 * R)).measurableSet]
      with x hx
    rw [abs_mul, abs_of_nonneg (radialCutoff_nonneg R x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (radialCutoff_le_one R x)).trans
      ((norm_proj_le_euclid3 (crossE1Euclid3 x) k).trans
        ((norm_crossE1Euclid3_le x).trans (mem_truncatedDomain.1 hx).2.le))
  have hmeas_χe (k : Fin 3) : AEStronglyMeasurable (fun x ↦ χ x * crossE1Euclid3 x k) μ :=
    ((contDiff_radialCutoff R).continuous.mul
      (contDiff_crossE1Euclid3_apply k).continuous).aestronglyMeasurable
  let L3 : ℂ := -((om : ℂ) * ∑ j : Fin 3, ∑ k : Fin 3, ∫ x in Ω3R,
      ((χ x * crossE1Euclid3 x k : ℝ) : ℂ) * Dv x (j, k) * starRingEnd ℂ (v x j))
  have hlim_T3 : Tendsto (fun n ↦ -∫ x in Ω3R, ∑ j : Fin 3,
      (om : ℂ) * (∑ k : Fin 3, (crossE1Euclid3 x k : ℂ) * Dv x (j, k)) *
        (χ x : ℂ) * starRingEnd ℂ (Φseq n x j)) atTop (𝓝 L3) := by
    have hjk (j k : Fin 3) := tendsto_integral_mul_right_L2
      (memLp_bounded_real_mul_two (by positivity : 0 ≤ 3 * R) (hmeas_χe k) (hbd_χe k)
        (memLp_piLp_apply hDv2 (j, k)))
      (memLp_conj_two (memLp_piLp_apply hv2 j))
      (fun n ↦ memLp_conj_two (memLp_piLp_apply (hΦ2 n) j))
      (hlim_vj j)
    refine (((tendsto_finsetSum Finset.univ fun j _ ↦
      tendsto_finsetSum Finset.univ fun k _ ↦ hjk j k).const_mul (om : ℂ)).neg).congr fun n ↦ ?_
    congr 1
    have hi_jk (j k : Fin 3) : Integrable (fun x ↦
        ((χ x * crossE1Euclid3 x k : ℝ) : ℂ) * Dv x (j, k) * starRingEnd ℂ (Φseq n x j)) μ :=
      (integrable_mul_and_norm_integral_le_two
        (memLp_bounded_real_mul_two (by positivity : 0 ≤ 3 * R) (hmeas_χe k) (hbd_χe k)
          (memLp_piLp_apply hDv2 (j, k)))
        (memLp_conj_two (memLp_piLp_apply (hΦ2 n) j))).1
    rw [← integral_finsetSum_finsetSum hi_jk, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.mul_sum, Finset.sum_mul, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hL3_re : L3.re = 0 := by
    let J3 (n : ℕ) : ℂ := -((om : ℂ) * ∫ x in Ω3R, ∑ j : Fin 3,
      (∑ k : Fin 3, (crossE1Euclid3 x k : ℂ) * classicalGradVec3C (Φseq n) x (j, k)) *
        (χ x : ℂ) * starRingEnd ℂ (Φseq n x j))
    have hJ3_re : ∀ n, (J3 n).re = 0 := fun n ↦ by
      dsimp only [J3]
      rw [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        smooth_re_convection_radialCutoff_eq_zero (R₂ := 3 * R) hR (by linarith)
          (isSmoothCompactVec3TestOn_mono (fun _ hx ↦ (mem_truncatedDomain.1 hx).1) (hΦ_test n))]
      ring
    have hJ3_lim : Tendsto J3 atTop (𝓝 L3) := by
      have hjk (j k : Fin 3) : Tendsto (fun n ↦ ∫ x in Ω3R,
            (((χ x * crossE1Euclid3 x k : ℝ) : ℂ) * classicalGradVec3C (Φseq n) x (j, k)) *
              starRingEnd ℂ (Φseq n x j)) atTop
          (𝓝 (∫ x in Ω3R,
            (((χ x * crossE1Euclid3 x k : ℝ) : ℂ) * Dv x (j, k)) * starRingEnd ℂ (v x j))) :=
        tendsto_integral_mul_both_L2
          (memLp_bounded_real_mul_two (by positivity : 0 ≤ 3 * R) (hmeas_χe k) (hbd_χe k)
            (memLp_piLp_apply hDv2 (j, k)))
          (memLp_conj_two (memLp_piLp_apply hv2 j))
          (fun n ↦ memLp_bounded_real_mul_two (by positivity : 0 ≤ 3 * R) (hmeas_χe k)
            (hbd_χe k) (memLp_piLp_apply (hDΦ2 n) (j, k)))
          (fun n ↦ memLp_conj_two (memLp_piLp_apply (hΦ2 n) j))
          (squeeze_zero (fun _ ↦ lpNorm_nonneg)
            (fun n ↦ lpNorm_bounded_real_mul_sub_le (by positivity : 0 ≤ 3 * R) (hmeas_χe k)
              (hbd_χe k) (memLp_piLp_apply hDv2 (j, k)) (memLp_piLp_apply (hDΦ2 n) (j, k)))
            (by simpa only [mul_zero] using (hlim_Djk j k).const_mul (3 * R)))
          (hlim_vj j)
      refine (((tendsto_finsetSum Finset.univ fun j _ ↦
        tendsto_finsetSum Finset.univ fun k _ ↦ hjk j k).const_mul (om : ℂ)).neg).congr fun n ↦ ?_
      dsimp only [J3]
      congr 2
      have hi_jk (j k : Fin 3) : Integrable (fun x ↦
          (((χ x * crossE1Euclid3 x k : ℝ) : ℂ) * classicalGradVec3C (Φseq n) x (j, k)) *
            starRingEnd ℂ (Φseq n x j)) μ :=
        (integrable_mul_and_norm_integral_le_two
          (memLp_bounded_real_mul_two (by positivity : 0 ≤ 3 * R) (hmeas_χe k) (hbd_χe k)
            (memLp_piLp_apply (hDΦ2 n) (j, k)))
          (memLp_conj_two (memLp_piLp_apply (hΦ2 n) j))).1
      rw [← integral_finsetSum_finsetSum hi_jk]
      refine integral_congr_ae (ae_of_all _ fun x ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
      simp only [Finset.sum_mul, Complex.ofReal_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    exact tendsto_nhds_unique ((Complex.continuous_re.tendsto L3).comp hJ3_lim)
      (tendsto_const_nhds.congr fun n ↦ (hJ3_re n).symm)
  exact (((Complex.continuous_re.tendsto L3).comp hlim_T3).congr fun _ ↦ rfl).trans (by rw [hL3_re])

private lemma energy_T4b_re_tendsto {Ω : Set Euclid3} {R C₁ C₂ : ℝ}
    (hR : 0 < R) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hχ_db : ∀ x, (∀ k : Fin 3, |partialDerivReal k (radialCutoff R) x| ≤ C₁ / R) ∧
      (∀ m : Fin 3, |partialDerivReal m (partialDerivReal m (radialCutoff R)) x| ≤ C₂ / R ^ 2))
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {Φseq : ℕ → Euclid3 → Vec3C}
    (hv2 : MemLp v 2 (volume.restrict (truncatedDomain Ω (3 * R))))
    (hDv2 : MemLp Dv 2 (volume.restrict (truncatedDomain Ω (3 * R))))
    (hΦ_test : ∀ n, IsSmoothCompactVec3TestOn (truncatedDomain Ω (9 * R)) (Φseq n))
    (hΦ2 : ∀ n, MemLp (Φseq n) 2 (volume.restrict (truncatedDomain Ω (3 * R))))
    (hDΦ2 : ∀ n, MemLp (classicalGradVec3C (Φseq n)) 2
      (volume.restrict (truncatedDomain Ω (3 * R))))
    (hΦ_vlim : Tendsto (fun n ↦ lpNorm (fun x ↦ v x - Φseq n x) 2
      (volume.restrict (truncatedDomain Ω (3 * R)))) atTop (𝓝 0))
    (hlim_vj : ∀ j : Fin 3, Tendsto (fun n ↦
      lpNorm (fun x ↦ starRingEnd ℂ (v x j) - starRingEnd ℂ (Φseq n x j)) 2
        (volume.restrict (truncatedDomain Ω (3 * R)))) atTop (𝓝 0))
    (hlim_Djk : ∀ j k : Fin 3, Tendsto (fun n ↦
      lpNorm (fun x ↦ Dv x (j, k) - classicalGradVec3C (Φseq n) x (j, k)) 2
        (volume.restrict (truncatedDomain Ω (3 * R)))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (∫ x in truncatedDomain Ω (3 * R), ∑ j : Fin 3, ∑ k : Fin 3,
      Dv x (j, k) * (partialDerivReal k (radialCutoff R) x : ℂ) *
        starRingEnd ℂ (Φseq n x j)).re) atTop
      (𝓝 (-(1 / 2 : ℝ) * ∫ x in truncatedDomain Ω (3 * R),
        (∑ k : Fin 3, partialDerivReal k (partialDerivReal k (radialCutoff R)) x) *
          ‖v x‖ ^ 2)) := by
  let Ω3R := truncatedDomain Ω (3 * R)
  set μ := volume.restrict Ω3R
  let χ := radialCutoff R
  have hmeas_dχ (k : Fin 3) : AEStronglyMeasurable (partialDerivReal k χ) μ :=
    ((isSmoothCompactSupportedOn_radialCutoff hR).partialDerivReal
      k).2.1.continuous.aestronglyMeasurable
  have hbd_dχ (k : Fin 3) : ∀ᵐ x ∂μ, |partialDerivReal k χ x| ≤ C₁ / R :=
    ae_of_all _ fun x ↦ (hχ_db x).1 k
  let L4b : ℂ := ∑ j : Fin 3, ∑ k : Fin 3, ∫ x in Ω3R,
    (partialDerivReal k χ x : ℂ) * Dv x (j, k) * starRingEnd ℂ (v x j)
  have hlim_T4b : Tendsto (fun n ↦ ∫ x in Ω3R, ∑ j : Fin 3, ∑ k : Fin 3,
      Dv x (j, k) * (partialDerivReal k χ x : ℂ) * starRingEnd ℂ (Φseq n x j))
      atTop (𝓝 L4b) := by
    have hjk (j k : Fin 3) := tendsto_integral_mul_right_L2
      (memLp_bounded_real_mul_two (by positivity : 0 ≤ C₁ / R) (hmeas_dχ k) (hbd_dχ k)
        (memLp_piLp_apply hDv2 (j, k)))
      (memLp_conj_two (memLp_piLp_apply hv2 j))
      (fun n ↦ memLp_conj_two (memLp_piLp_apply (hΦ2 n) j))
      (hlim_vj j)
    refine (tendsto_finsetSum Finset.univ fun j _ ↦
      tendsto_finsetSum Finset.univ fun k _ ↦ hjk j k).congr fun n ↦ ?_
    rw [← integral_finsetSum_finsetSum fun j k ↦
      (integrable_mul_and_norm_integral_le_two
        (memLp_bounded_real_mul_two (by positivity : 0 ≤ C₁ / R) (hmeas_dχ k) (hbd_dχ k)
          (memLp_piLp_apply hDv2 (j, k)))
        (memLp_conj_two (memLp_piLp_apply (hΦ2 n) j))).1]
    refine integral_congr_ae (ae_of_all _ fun x ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring)
  have hL4b_re : L4b.re = -(1 / 2 : ℝ) * ∫ x in Ω3R,
      (∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x) * ‖v x‖ ^ 2 := by
    let J4b (n : ℕ) : ℂ := ∫ x in Ω3R, ∑ j : Fin 3, ∑ k : Fin 3,
      classicalGradVec3C (Φseq n) x (j, k) * (partialDerivReal k χ x : ℂ) *
        starRingEnd ℂ (Φseq n x j)
    have hJ4b_lim : Tendsto J4b atTop (𝓝 L4b) := by
      have hjk (j k : Fin 3) := tendsto_integral_mul_both_L2
        (memLp_bounded_real_mul_two (by positivity : 0 ≤ C₁ / R) (hmeas_dχ k) (hbd_dχ k)
          (memLp_piLp_apply hDv2 (j, k)))
        (memLp_conj_two (memLp_piLp_apply hv2 j))
        (fun n ↦ memLp_bounded_real_mul_two (by positivity : 0 ≤ C₁ / R) (hmeas_dχ k) (hbd_dχ k)
          (memLp_piLp_apply (hDΦ2 n) (j, k)))
        (fun n ↦ memLp_conj_two (memLp_piLp_apply (hΦ2 n) j))
        (squeeze_zero (fun _ ↦ lpNorm_nonneg)
          (fun n ↦ lpNorm_bounded_real_mul_sub_le (by positivity : 0 ≤ C₁ / R) (hmeas_dχ k)
            (hbd_dχ k) (memLp_piLp_apply hDv2 (j, k)) (memLp_piLp_apply (hDΦ2 n) (j, k)))
          (by simpa only [mul_zero] using (hlim_Djk j k).const_mul (C₁ / R)))
        (hlim_vj j)
      refine (tendsto_finsetSum Finset.univ fun j _ ↦
        tendsto_finsetSum Finset.univ fun k _ ↦ hjk j k).congr fun n ↦ ?_
      dsimp only [J4b]
      rw [← integral_finsetSum_finsetSum fun j k ↦
        (integrable_mul_and_norm_integral_le_two
          (memLp_bounded_real_mul_two (by positivity : 0 ≤ C₁ / R) (hmeas_dχ k) (hbd_dχ k)
            (memLp_piLp_apply (hDΦ2 n) (j, k)))
          (memLp_conj_two (memLp_piLp_apply (hΦ2 n) j))).1]
      refine integral_congr_ae (ae_of_all _ fun x ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring)
    have hΔ_bd : ∀ x, |∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x| ≤
        3 * C₂ / R ^ 2 := fun x ↦ by
      calc |∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x|
          ≤ ∑ k : Fin 3, |partialDerivReal k (partialDerivReal k χ) x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin 3, C₂ / R ^ 2 := Finset.sum_le_sum fun k _ ↦ (hχ_db x).2 k
        _ = 3 * C₂ / R ^ 2 := by simp [Finset.sum_const]; ring
    have hΔ_meas : AEStronglyMeasurable
        (fun x ↦ ∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x) μ :=
      (continuous_finsetSum _ fun k _ ↦
        (((isSmoothCompactSupportedOn_radialCutoff hR).partialDerivReal k).partialDerivReal
          k).2.1.continuous).aestronglyMeasurable
    have hre_lim2 : Tendsto (fun n ↦ (J4b n).re) atTop
        (𝓝 (-(1 / 2 : ℝ) * ∫ x in Ω3R,
          (∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x) * ‖v x‖ ^ 2)) := by
      have hlim_c : Tendsto (fun n ↦ ∑ j : Fin 3, ∫ x in Ω3R,
            (((∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x : ℝ) : ℂ) * Φseq n x j) *
              starRingEnd ℂ (Φseq n x j)) atTop
          (𝓝 (∑ j : Fin 3, ∫ x in Ω3R,
            (((∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x : ℝ) : ℂ) * v x j) *
              starRingEnd ℂ (v x j))) :=
        tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_integral_mul_both_L2
          (memLp_bounded_real_mul_two (by positivity : 0 ≤ 3 * C₂ / R ^ 2) hΔ_meas
            (ae_of_all _ hΔ_bd) (memLp_piLp_apply hv2 j))
          (memLp_conj_two (memLp_piLp_apply hv2 j))
          (fun n ↦ memLp_bounded_real_mul_two (by positivity : 0 ≤ 3 * C₂ / R ^ 2) hΔ_meas
            (ae_of_all _ hΔ_bd) (memLp_piLp_apply (hΦ2 n) j))
          (fun n ↦ memLp_conj_two (memLp_piLp_apply (hΦ2 n) j))
          (squeeze_zero (fun _ ↦ lpNorm_nonneg)
            (fun n ↦ (lpNorm_bounded_real_mul_sub_le (by positivity : 0 ≤ 3 * C₂ / R ^ 2) hΔ_meas
              (ae_of_all _ hΔ_bd) (memLp_piLp_apply hv2 j) (memLp_piLp_apply (hΦ2 n) j)).trans
              (mul_le_mul_of_nonneg_left
                (lpNorm_piLp_comp_le (show MemLp (fun x ↦ v x - Φseq n x) 2 μ from
                  hv2.sub (hΦ2 n)) j) (by positivity)))
            (by simpa only [mul_zero] using hΦ_vlim.const_mul (3 * C₂ / R ^ 2)))
          (hlim_vj j)
      have hre_id (u : Euclid3 → Vec3C) (hu : MemLp u 2 μ) :
          (∑ j : Fin 3, ∫ x in Ω3R,
            (((∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x : ℝ) : ℂ) * u x j) *
              starRingEnd ℂ (u x j)).re =
          ∫ x in Ω3R, (∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x) * ‖u x‖ ^ 2 := by
        have hi (j : Fin 3) := (integrable_mul_and_norm_integral_le_two
          (memLp_bounded_real_mul_two (by positivity : 0 ≤ 3 * C₂ / R ^ 2) hΔ_meas
            (ae_of_all _ hΔ_bd) (memLp_piLp_apply hu j))
          (memLp_conj_two (memLp_piLp_apply hu j))).1
        have hpt (x : Euclid3) : ∑ j : Fin 3,
            (((∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x : ℝ) : ℂ) * u x j) *
              starRingEnd ℂ (u x j) =
            (((∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x) *
              ‖u x‖ ^ 2 : ℝ) : ℂ) := by
          rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]; push_cast
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hmul : u x j * starRingEnd ℂ (u x j) = ((‖u x j‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [mul_assoc, hmul]
          push_cast
          rfl
        rw [← integral_finsetSum _ fun j _ ↦ hi j, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm (integrable_finsetSum _ fun j _ ↦ hi j)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        change (∑ j : Fin 3,
          (((∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x : ℝ) : ℂ) * u x j) *
            starRingEnd ℂ (u x j)).re = _
        rw [hpt x, Complex.ofReal_re]
      have hstep := ((Complex.continuous_re.tendsto _).comp hlim_c).const_mul (-(1 / 2 : ℝ))
      rw [hre_id v hv2] at hstep
      refine hstep.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [hre_id (Φseq n) (hΦ2 n)]
      exact (smooth_re_gradCutoff_eq_neg_half_laplacian (R₂ := 3 * R) hR (by linarith)
        (isSmoothCompactVec3TestOn_mono (fun _ hx ↦ (mem_truncatedDomain.1 hx).1)
          (hΦ_test n))).symm
    exact tendsto_nhds_unique ((Complex.continuous_re.tendsto L4b).comp hJ4b_lim) hre_lim2
  exact (((Complex.continuous_re.tendsto L4b).comp hlim_T4b).congr fun _ ↦ rfl).trans
    (by rw [hL4b_re])

/-- Cut-off $L^2$ energy identity on $\Omega_{3R}$ for a homogeneous pure-Stokes ($\lambda = 0$)
rotating resolvent solution $(v, p)$ on a connected $C^{1, 1}$ exterior domain $\Omega$. -/
theorem energy_identity_radialCutoff {Ω : Set Euclid3}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) {q r om s R₁ R : ℝ}
    (hq1 : 1 < q) (hr1 : 1 ≤ r) (hR₁ : 0 < R₁) (hR_ge : R₁ ≤ R)
    (hcompl : (closedBall (0 : Euclid3) R₁)ᶜ ⊆ Ω)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C}
    {p pH : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C} {c : ℂ}
    (hsol : IsDistributionalOseenResolventOn Ω 0 om s 0 v p)
    (htrace : HasZeroDirichletTraceOn Ω q v Dv)
    (hhess : HasWeakSpatialHessVec Ω v Dv D2v) (hgradp : HasWeakGradScalarOn Ω p Dp)
    (hD2vq : MemLp D2v (ENNReal.ofReal q) (volume.restrict Ω))
    (hDpq : MemLp Dp (ENNReal.ofReal q) (volume.restrict Ω))
    (hvr : MemLp v (ENNReal.ofReal r) (volume.restrict Ω))
    (hpH_ae : pH =ᵐ[volume.restrict Ω] p) :
    ∫ x in truncatedDomain Ω (3 * R), radialCutoff R x * ‖Dv x‖ ^ 2 =
      (1 / 2 : ℝ) * (∫ x in truncatedDomain Ω (3 * R),
        (∑ k : Fin 3, partialDerivReal k (partialDerivReal k (radialCutoff R)) x) * ‖v x‖ ^ 2) +
      (∫ x in truncatedDomain Ω (3 * R), (pH x - c) *
        ∑ j : Fin 3, (partialDerivReal j (radialCutoff R) x : ℂ) * starRingEnd ℂ (v x j)).re := by
  have hR : 0 < R := lt_of_lt_of_le hR₁ hR_ge
  let Ω3R := truncatedDomain Ω (3 * R)
  let Ω9R := truncatedDomain Ω (9 * R)
  let Ω10R := truncatedDomain Ω (10 * R)
  set μ := volume.restrict Ω3R
  let χ := radialCutoff R
  have hΩ3R_sub_Ω : Ω3R ⊆ Ω := fun x hx ↦ (mem_truncatedDomain.1 hx).1
  have hΩ3R_sub_9 : Ω3R ⊆ Ω9R := fun x hx ↦
    mem_truncatedDomain.2 ⟨(mem_truncatedDomain.1 hx).1, by linarith [(mem_truncatedDomain.1 hx).2]⟩
  have hΩ9R_sub_10 : Ω9R ⊆ Ω10R := fun x hx ↦
    mem_truncatedDomain.2 ⟨(mem_truncatedDomain.1 hx).1, by linarith [(mem_truncatedDomain.1 hx).2]⟩
  have hfin10 : IsFiniteMeasure (volume.restrict Ω10R) := ⟨by
    rw [Measure.restrict_apply_univ]; exact volume_truncatedDomain_lt_top Ω (10 * R)⟩
  have hfin3 : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]; exact volume_truncatedDomain_lt_top Ω (3 * R)⟩
  have hcompl5 : (closedBall (0 : Euclid3) (5 * R))ᶜ ⊆ Ω := fun x hx ↦
    hcompl fun hle ↦ hx (closedBall_subset_closedBall (by linarith) hle)
  obtain ⟨c', hv6_10, hDv2_10, hp2_10, hD2v65_10, hDp65_10⟩ :=
    local_L2_regularity_truncatedDomain hΩ (by positivity : 0 < 5 * R) hcompl5 hq1 hr1 hsol htrace
      hhess hgradp hD2vq hDpq hvr
  have h2R10 : 2 * (5 * R) = 10 * R := by ring
  rw [h2R10] at hv6_10 hDv2_10 hp2_10 hD2v65_10 hDp65_10
  have hv2_10 : MemLp v 2 (volume.restrict Ω10R) :=
    hv6_10.mono_exponent (by
      rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal (by norm_num))
  have hv2_9 : MemLp v 2 (volume.restrict Ω9R) :=
    hv2_10.mono_measure (Measure.restrict_mono hΩ9R_sub_10 le_rfl)
  have hDv2_9 : MemLp Dv 2 (volume.restrict Ω9R) :=
    hDv2_10.mono_measure (Measure.restrict_mono hΩ9R_sub_10 le_rfl)
  have hv2_3 : MemLp v 2 μ := hv2_9.mono_measure (Measure.restrict_mono hΩ3R_sub_9 le_rfl)
  have hDv2_3 : MemLp Dv 2 μ := hDv2_9.mono_measure (Measure.restrict_mono hΩ3R_sub_9 le_rfl)
  have hp2_3 : MemLp (fun x ↦ pH x - c) 2 μ := by
    have h1 : MemLp (fun x ↦ p x - c') 2 μ :=
      hp2_10.mono_measure (Measure.restrict_mono (hΩ3R_sub_9.trans hΩ9R_sub_10) le_rfl)
    refine (h1.add (memLp_const (c' - c))).ae_eq ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hΩ3R_sub_Ω hpH_ae] with x hx
    simp only [Pi.add_apply, hx]; ring
  have hD2v1_3 : Integrable D2v μ :=
    (hD2v65_10.mono_measure
      (Measure.restrict_mono (hΩ3R_sub_9.trans hΩ9R_sub_10) le_rfl)).integrable
      (ENNReal.one_le_ofReal.2 (by norm_num))
  have hDp1_3 : Integrable Dp μ :=
    (hDp65_10.mono_measure (Measure.restrict_mono (hΩ3R_sub_9.trans hΩ9R_sub_10) le_rfl)).integrable
      (ENNReal.one_le_ofReal.2 (by norm_num))
  obtain ⟨hdiv_ae, hmom_ae⟩ := strong_oseen_pde_ae hΩ.isOpen hsol hhess hgradp
  have hdiv_3 : ∀ᵐ x ∂μ, divOfGrad (Dv x) = 0 :=
    ae_restrict_of_ae_restrict_of_subset hΩ3R_sub_Ω hdiv_ae
  have hmom_3 : ∀ᵐ x ∂μ, (Complex.I * (s : ℂ)) • v x +
      (om : ℂ) • rotationalDriftVal x (v x) (Dv x) - laplacianOfHess (D2v x) + Dp x = 0 :=
    ae_restrict_of_ae_restrict_of_subset hΩ3R_sub_Ω hmom_ae
  have h9eq : 3 * (3 * R) = 9 * R := by ring
  obtain ⟨Φseq, hΦ_test, hΦ_vlim9, hΦ_glim9⟩ :=
    exists_smoothCompact_W12_approx_radialCutoff hΩ hq1 (by positivity : 0 < 3 * R) htrace
      (by rwa [h9eq]) (by rwa [h9eq])
  rw [h9eq] at hΦ_test hΦ_vlim9 hΦ_glim9
  obtain ⟨C₁, C₂, hC₁, hC₂, hχ_db⟩ := exists_deriv_bounds_radialCutoff
  have hΦ_vlim : Tendsto (fun n ↦ lpNorm (fun x ↦ v x - Φseq n x) 2 μ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) hΦ_vlim9
    have hae : (fun x ↦ v x - Φseq n x) =ᵐ[μ]
        fun x ↦ (radialCutoff (3 * R) x : ℂ) • v x - Φseq n x := by
      filter_upwards [ae_restrict_mem (isOpen_truncatedDomain hΩ.isOpen (3 * R)).measurableSet]
        with x hx
      rw [radialCutoff_eq_one_of_le (by positivity) (mem_truncatedDomain.1 hx).2.le]; simp
    simp only [lpNorm]
    rw [eLpNorm_congr_ae hae]
    have h1 : MemLp (fun x ↦ (radialCutoff (3 * R) x : ℂ) • v x) 2 (volume.restrict Ω9R) :=
      hv2_9.mono ((Complex.continuous_ofReal.comp
        (contDiff_radialCutoff (3 * R)).continuous).aestronglyMeasurable.smul
        hv2_9.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (radialCutoff_nonneg _ _)]
          exact mul_le_of_le_one_left (norm_nonneg _) (radialCutoff_le_one _ _))
    have h2 : MemLp (Φseq n) 2 (volume.restrict Ω9R) :=
      (memLp_of_isSmoothCompactVec3TestOn_lp (hΦ_test n) 2 (U := Ω9R)).1
    exact ENNReal.toReal_mono (h1.sub h2).eLpNorm_lt_top.ne
      (eLpNorm_mono_measure _ (Measure.restrict_mono hΩ3R_sub_9 le_rfl))
  have hΦ_glim : Tendsto (fun n ↦ lpNorm (fun x ↦ Dv x - classicalGradVec3C (Φseq n) x) 2 μ)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) hΦ_glim9
    have hae : (fun x ↦ Dv x - classicalGradVec3C (Φseq n) x) =ᵐ[μ]
        fun x ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
          v x p.1 * (partialDerivReal p.2 (radialCutoff (3 * R)) x : ℂ) +
            (radialCutoff (3 * R) x : ℂ) * Dv x p) -
          classicalGradVec3C (Φseq n) x := by
      filter_upwards [ae_restrict_mem (isOpen_truncatedDomain hΩ.isOpen (3 * R)).measurableSet]
        with x hx
      have hlt : ‖x‖ < 3 * R := (mem_truncatedDomain.1 hx).2
      congr 1; ext p
      rw [WithLp.ofLp_toLp]
      dsimp only
      rw [partialDerivReal_radialCutoff_eq_zero_of_lt (by positivity) p.2 hlt,
        radialCutoff_eq_one_of_le (by positivity) hlt.le]
      simp
    simp only [lpNorm]
    rw [eLpNorm_congr_ae hae]
    have h1 : MemLp (fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
        v x p.1 * (partialDerivReal p.2 (radialCutoff (3 * R)) x : ℂ) +
          (radialCutoff (3 * R) x : ℂ) * Dv x p) 2 (volume.restrict Ω9R) :=
      memLp_piLp_of_entries fun p ↦
        (memLp_mul_dchi_two (by positivity : 0 < 3 * R) hC₁
          (fun x ↦ (hχ_db (by positivity : 0 < 3 * R) x).1 p.2)
          (memLp_piLp_apply hv2_9 p.1)).add
          ((memLp_mul_radialCutoff_two (3 * R) (memLp_piLp_apply hDv2_9 p)).ae_eq
            (ae_of_all _ fun x ↦ mul_comm _ _))
    have h2 : MemLp (classicalGradVec3C (Φseq n)) 2 (volume.restrict Ω9R) :=
      (memLp_of_isSmoothCompactVec3TestOn_lp (hΦ_test n) 2 (U := Ω9R)).2.1
    exact ENNReal.toReal_mono (h1.sub h2).eLpNorm_lt_top.ne
      (eLpNorm_mono_measure _ (Measure.restrict_mono hΩ3R_sub_9 le_rfl))
  have hΦ2 (n : ℕ) : MemLp (Φseq n) 2 μ :=
    ((memLp_of_isSmoothCompactVec3TestOn_lp (hΦ_test n) 2 (U := Ω9R)).1).mono_measure
      (Measure.restrict_mono hΩ3R_sub_9 le_rfl)
  have hDΦ2 (n : ℕ) : MemLp (classicalGradVec3C (Φseq n)) 2 μ :=
    ((memLp_of_isSmoothCompactVec3TestOn_lp (hΦ_test n) 2 (U := Ω9R)).2.1).mono_measure
      (Measure.restrict_mono hΩ3R_sub_9 le_rfl)
  have hlim_vj (j : Fin 3) :
      Tendsto (fun n ↦ lpNorm (fun x ↦ starRingEnd ℂ (v x j) - starRingEnd ℂ (Φseq n x j)) 2 μ)
        atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ lpNorm_nonneg)
      (fun n ↦ by
        rw [lpNorm_conj_sub_eq]
        exact lpNorm_piLp_comp_le (show MemLp (fun x ↦ v x - Φseq n x) 2 μ from
          hv2_3.sub (hΦ2 n)) j) hΦ_vlim
  have hlim_Djk (j k : Fin 3) :
      Tendsto (fun n ↦ lpNorm (fun x ↦ Dv x (j, k) - classicalGradVec3C (Φseq n) x (j, k)) 2 μ)
        atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ lpNorm_nonneg)
      (fun n ↦ lpNorm_piLp_comp_le (show MemLp (fun x ↦ Dv x - classicalGradVec3C (Φseq n) x) 2 μ
        from hDv2_3.sub (hDΦ2 n)) (j, k)) hΦ_glim
  have hlim_Djk_conj (j k : Fin 3) :
      Tendsto (fun n ↦ lpNorm (fun x ↦
          starRingEnd ℂ (Dv x (j, k)) - starRingEnd ℂ (classicalGradVec3C (Φseq n) x (j, k))) 2 μ)
        atTop (𝓝 0) :=
    (hlim_Djk j k).congr fun _ ↦ lpNorm_conj_sub_eq.symm
  let T1 (n : ℕ) : ℂ := ∫ x in Ω3R, ∑ j : Fin 3,
    (Complex.I * (s : ℂ)) * v x j * (χ x : ℂ) * starRingEnd ℂ (Φseq n x j)
  let T2 (n : ℕ) : ℂ := ∫ x in Ω3R, ∑ j : Fin 3,
    (om : ℂ) * crossE1Vec3C (v x) j * (χ x : ℂ) * starRingEnd ℂ (Φseq n x j)
  let T3 (n : ℕ) : ℂ := -∫ x in Ω3R, ∑ j : Fin 3,
    (om : ℂ) * (∑ k : Fin 3, (crossE1Euclid3 x k : ℂ) * Dv x (j, k)) *
      (χ x : ℂ) * starRingEnd ℂ (Φseq n x j)
  let T4a (n : ℕ) : ℂ := ∫ x in Ω3R, ∑ j : Fin 3, ∑ k : Fin 3,
    Dv x (j, k) * (χ x : ℂ) * starRingEnd ℂ (classicalGradVec3C (Φseq n) x (j, k))
  let T4b (n : ℕ) : ℂ := ∫ x in Ω3R, ∑ j : Fin 3, ∑ k : Fin 3,
    Dv x (j, k) * (partialDerivReal k χ x : ℂ) * starRingEnd ℂ (Φseq n x j)
  let T5a (n : ℕ) : ℂ := -∫ x in Ω3R, ∑ j : Fin 3,
    (pH x - c) * (χ x : ℂ) * starRingEnd ℂ (classicalGradVec3C (Φseq n) x (j, j))
  let T5b (n : ℕ) : ℂ := -∫ x in Ω3R, ∑ j : Fin 3,
    (pH x - c) * (partialDerivReal j χ x : ℂ) * starRingEnd ℂ (Φseq n x j)
  have hsum_zero : ∀ n : ℕ,
      T1 n + T2 n + T3 n + (T4a n + T4b n) + (T5a n + T5b n) = 0 := fun n ↦
    energy_step_sum_eq_zero hΩ hR hC₁ (fun x k ↦ (hχ_db hR x).1 k) hhess hgradp hpH_ae hmom_3
      hv2_3 hDv2_3 hp2_3 hD2v1_3 hDp1_3 (hΦ_test n)
  have hT1_lim : Tendsto (fun n ↦ (T1 n).re) atTop (𝓝 0) := by
    have hf1 (j : Fin 3) : MemLp (fun x ↦ (Complex.I * (s : ℂ)) * v x j * (χ x : ℂ)) 2 μ :=
      ((memLp_mul_radialCutoff_two R (memLp_piLp_apply hv2_3 j)).const_mul
        (Complex.I * (s : ℂ))).ae_eq (ae_of_all _ fun x ↦ by ring)
    have hlim : Tendsto T1 atTop (𝓝 (∫ x in Ω3R, ∑ j : Fin 3,
        (Complex.I * (s : ℂ)) * v x j * (χ x : ℂ) * starRingEnd ℂ (v x j))) := by
      have hsum := tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_integral_mul_right_L2 (hf1 j)
        (memLp_conj_two (memLp_piLp_apply hv2_3 j))
        (fun n ↦ memLp_conj_two (memLp_piLp_apply (hΦ2 n) j)) (hlim_vj j)
      rw [← integral_finsetSum _ fun j _ ↦
        (integrable_mul_and_norm_integral_le_two (hf1 j)
          (memLp_conj_two (memLp_piLp_apply hv2_3 j))).1] at hsum
      refine hsum.congr fun n ↦ ?_
      dsimp only [T1]
      rw [integral_finsetSum _ fun j _ ↦ (integrable_mul_and_norm_integral_le_two (hf1 j)
        (memLp_conj_two (memLp_piLp_apply (hΦ2 n) j))).1]
    have hre0 : (∫ x in Ω3R, ∑ j : Fin 3,
        (Complex.I * (s : ℂ)) * v x j * (χ x : ℂ) * starRingEnd ℂ (v x j)).re = 0 := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
        (integrable_finsetSum _ fun j _ ↦ (integrable_mul_and_norm_integral_le_two (hf1 j)
          (memLp_conj_two (memLp_piLp_apply hv2_3 j))).1)]
      refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
      have hfac : ∑ j : Fin 3, (Complex.I * (s : ℂ)) * v x j * (χ x : ℂ) *
          starRingEnd ℂ (v x j) =
          (χ x : ℂ) * ∑ j : Fin 3, (Complex.I * (s : ℂ)) * v x j * starRingEnd ℂ (v x j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      change (∑ j : Fin 3, (Complex.I * (s : ℂ)) * v x j * (χ x : ℂ) *
        starRingEnd ℂ (v x j)).re = 0
      rw [hfac, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        re_dot_imag_resolvent_self s (v x)]
      ring
    exact (((Complex.continuous_re.tendsto _).comp hlim).congr fun _ ↦ rfl).trans (by rw [hre0])
  have hT2_lim : Tendsto (fun n ↦ (T2 n).re) atTop (𝓝 0) := by
    have hcross2 (j : Fin 3) : MemLp (fun x ↦ crossE1Vec3C (v x) j) 2 μ := by
      match j with
      | 0 => simp only [crossE1Vec3C_zero]; exact MemLp.zero
      | 1 => simp only [crossE1Vec3C_one]; exact (memLp_piLp_apply hv2_3 2).neg
      | 2 => simp only [crossE1Vec3C_two]; exact memLp_piLp_apply hv2_3 1
    have hf2 (j : Fin 3) : MemLp (fun x ↦ (om : ℂ) * crossE1Vec3C (v x) j * (χ x : ℂ)) 2 μ :=
      ((memLp_mul_radialCutoff_two R (hcross2 j)).const_mul (om : ℂ)).ae_eq
        (ae_of_all _ fun x ↦ by ring)
    have hlim : Tendsto T2 atTop (𝓝 (∫ x in Ω3R, ∑ j : Fin 3,
        (om : ℂ) * crossE1Vec3C (v x) j * (χ x : ℂ) * starRingEnd ℂ (v x j))) := by
      have hsum := tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_integral_mul_right_L2 (hf2 j)
        (memLp_conj_two (memLp_piLp_apply hv2_3 j))
        (fun n ↦ memLp_conj_two (memLp_piLp_apply (hΦ2 n) j)) (hlim_vj j)
      rw [← integral_finsetSum _ fun j _ ↦
        (integrable_mul_and_norm_integral_le_two (hf2 j)
          (memLp_conj_two (memLp_piLp_apply hv2_3 j))).1] at hsum
      refine hsum.congr fun n ↦ ?_
      dsimp only [T2]
      rw [integral_finsetSum _ fun j _ ↦ (integrable_mul_and_norm_integral_le_two (hf2 j)
        (memLp_conj_two (memLp_piLp_apply (hΦ2 n) j))).1]
    have hre0 : (∫ x in Ω3R, ∑ j : Fin 3,
        (om : ℂ) * crossE1Vec3C (v x) j * (χ x : ℂ) * starRingEnd ℂ (v x j)).re = 0 := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
        (integrable_finsetSum _ fun j _ ↦ (integrable_mul_and_norm_integral_le_two (hf2 j)
          (memLp_conj_two (memLp_piLp_apply hv2_3 j))).1)]
      refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
      have hfac : ∑ j : Fin 3, (om : ℂ) * crossE1Vec3C (v x) j * (χ x : ℂ) *
          starRingEnd ℂ (v x j) =
          ((om * χ x : ℝ) : ℂ) * ∑ j : Fin 3, crossE1Vec3C (v x) j * starRingEnd ℂ (v x j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
      change (∑ j : Fin 3, (om : ℂ) * crossE1Vec3C (v x) j * (χ x : ℂ) *
        starRingEnd ℂ (v x j)).re = 0
      rw [hfac, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        re_dot_crossE1Vec3C_self (v x)]
      ring
    exact (((Complex.continuous_re.tendsto _).comp hlim).congr fun _ ↦ rfl).trans (by rw [hre0])
  have hT3_lim : Tendsto (fun n ↦ (T3 n).re) atTop (𝓝 0) :=
    energy_T3_re_tendsto_zero hΩ hR hv2_3 hDv2_3 hΦ_test hΦ2 hDΦ2 hlim_vj hlim_Djk
  have hT4a_lim : Tendsto (fun n ↦ (T4a n).re) atTop
      (𝓝 (∫ x in Ω3R, χ x * ‖Dv x‖ ^ 2)) := by
    let L4a : ℂ := ∑ j : Fin 3, ∑ k : Fin 3, ∫ x in Ω3R,
      (Dv x (j, k) * (χ x : ℂ)) * starRingEnd ℂ (Dv x (j, k))
    have hlim : Tendsto T4a atTop (𝓝 L4a) := by
      have hjk (j k : Fin 3) := tendsto_integral_mul_right_L2
        (memLp_mul_radialCutoff_two R (memLp_piLp_apply hDv2_3 (j, k)))
        (memLp_conj_two (memLp_piLp_apply hDv2_3 (j, k)))
        (fun n ↦ memLp_conj_two (memLp_piLp_apply (hDΦ2 n) (j, k)))
        (hlim_Djk_conj j k)
      refine (tendsto_finsetSum Finset.univ fun j _ ↦
        tendsto_finsetSum Finset.univ fun k _ ↦ hjk j k).congr fun n ↦ ?_
      dsimp only [T4a]
      rw [← integral_finsetSum_finsetSum fun j k ↦
        (integrable_mul_and_norm_integral_le_two
          (memLp_mul_radialCutoff_two R (memLp_piLp_apply hDv2_3 (j, k)))
          (memLp_conj_two (memLp_piLp_apply (hDΦ2 n) (j, k)))).1]
    have hL4a_re : L4a.re = ∫ x in Ω3R, χ x * ‖Dv x‖ ^ 2 := by
      have hi (j k : Fin 3) := (integrable_mul_and_norm_integral_le_two
        (memLp_mul_radialCutoff_two R (memLp_piLp_apply hDv2_3 (j, k)))
        (memLp_conj_two (memLp_piLp_apply hDv2_3 (j, k)))).1
      have hpt : ∀ x, ∑ j : Fin 3, ∑ k : Fin 3,
          (Dv x (j, k) * (χ x : ℂ)) * starRingEnd ℂ (Dv x (j, k)) =
          ((χ x * ‖Dv x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
        rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Finset.mul_sum]
        push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hmul : Dv x (j, k) * starRingEnd ℂ (Dv x (j, k)) = ((‖Dv x (j, k)‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc Dv x (j, k) * (χ x : ℂ) * starRingEnd ℂ (Dv x (j, k))
            = (χ x : ℂ) * (Dv x (j, k) * starRingEnd ℂ (Dv x (j, k))) := by ring
          _ = (χ x : ℂ) * ((‖Dv x (j, k)‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]
          _ = (χ x : ℂ) * (‖Dv x (j, k)‖ : ℂ) ^ 2 := by push_cast; rfl
      dsimp only [L4a]
      rw [← integral_finsetSum_finsetSum hi, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm
          (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hi j k)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change (∑ j : Fin 3, ∑ k : Fin 3,
        (Dv x (j, k) * (χ x : ℂ)) * starRingEnd ℂ (Dv x (j, k))).re = _
      rw [hpt x, Complex.ofReal_re]
    exact (((Complex.continuous_re.tendsto L4a).comp hlim).congr fun _ ↦ rfl).trans
      (by rw [hL4a_re])
  have hT4b_lim : Tendsto (fun n ↦ (T4b n).re) atTop
      (𝓝 (-(1 / 2 : ℝ) * ∫ x in Ω3R,
        (∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x) * ‖v x‖ ^ 2)) :=
    energy_T4b_re_tendsto hR hC₁ hC₂ (hχ_db hR) hv2_3 hDv2_3 hΦ_test hΦ2 hDΦ2 hΦ_vlim hlim_vj
      hlim_Djk
  have hT5a_lim : Tendsto (fun n ↦ (T5a n).re) atTop (𝓝 0) := by
    have hlim : Tendsto T5a atTop (𝓝 (-∫ x in Ω3R,
        (pH x - c) * (χ x : ℂ) * starRingEnd ℂ (divOfGrad (Dv x)))) := by
      have hj (j : Fin 3) := tendsto_integral_mul_right_L2
        (memLp_mul_radialCutoff_two R hp2_3)
        (memLp_conj_two (memLp_piLp_apply hDv2_3 (j, j)))
        (fun n ↦ memLp_conj_two (memLp_piLp_apply (hDΦ2 n) (j, j)))
        (hlim_Djk_conj j j)
      have hsum := (tendsto_finsetSum Finset.univ fun j _ ↦ hj j).neg
      have hrhs_eq : -(∑ j : Fin 3, ∫ x in Ω3R,
          ((pH x - c) * (χ x : ℂ)) * starRingEnd ℂ (Dv x (j, j))) =
          -∫ x in Ω3R, (pH x - c) * (χ x : ℂ) * starRingEnd ℂ (divOfGrad (Dv x)) := by
        congr 1
        rw [← integral_finsetSum _ fun j _ ↦ (integrable_mul_and_norm_integral_le_two
          (memLp_mul_radialCutoff_two R hp2_3)
          (memLp_conj_two (memLp_piLp_apply hDv2_3 (j, j)))).1]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [divOfGrad_def, map_sum, Finset.mul_sum]
      rw [hrhs_eq] at hsum
      refine hsum.congr fun n ↦ ?_
      dsimp only [T5a]
      congr 1
      rw [← integral_finsetSum _ fun j _ ↦ (integrable_mul_and_norm_integral_le_two
        (memLp_mul_radialCutoff_two R hp2_3)
        (memLp_conj_two (memLp_piLp_apply (hDΦ2 n) (j, j)))).1]
    have hzero : -∫ x in Ω3R, (pH x - c) * (χ x : ℂ) * starRingEnd ℂ (divOfGrad (Dv x)) = 0 := by
      rw [integral_eq_zero_of_ae (hdiv_3.mono fun x hx ↦ by simp [hx]), neg_zero]
    rw [hzero] at hlim
    exact (((Complex.continuous_re.tendsto 0).comp hlim).congr fun _ ↦ rfl).trans
      (by rw [Complex.zero_re])
  have hT5b_lim : Tendsto (fun n ↦ (T5b n).re) atTop
      (𝓝 (-(∫ x in Ω3R, (pH x - c) *
        ∑ j : Fin 3, (partialDerivReal j χ x : ℂ) * starRingEnd ℂ (v x j)).re)) := by
    have hj (j : Fin 3) := tendsto_integral_mul_right_L2
      (memLp_mul_dchi_two hR hC₁ (fun x ↦ (hχ_db hR x).1 j) hp2_3)
      (memLp_conj_two (memLp_piLp_apply hv2_3 j))
      (fun n ↦ memLp_conj_two (memLp_piLp_apply (hΦ2 n) j))
      (hlim_vj j)
    have hsum := (tendsto_finsetSum Finset.univ fun j _ ↦ hj j).neg
    have hrhs_eq : -(∑ j : Fin 3, ∫ x in Ω3R,
        ((pH x - c) * (partialDerivReal j χ x : ℂ)) * starRingEnd ℂ (v x j)) =
        -∫ x in Ω3R, (pH x - c) *
          ∑ j : Fin 3, (partialDerivReal j χ x : ℂ) * starRingEnd ℂ (v x j) := by
      congr 1
      rw [← integral_finsetSum _ fun j _ ↦ (integrable_mul_and_norm_integral_le_two
        (memLp_mul_dchi_two hR hC₁ (fun x ↦ (hχ_db hR x).1 j) hp2_3)
        (memLp_conj_two (memLp_piLp_apply hv2_3 j))).1]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrhs_eq] at hsum
    have hT5b_c : Tendsto T5b atTop (𝓝 (-∫ x in Ω3R, (pH x - c) *
        ∑ j : Fin 3, (partialDerivReal j χ x : ℂ) * starRingEnd ℂ (v x j))) := by
      refine hsum.congr fun n ↦ ?_
      dsimp only [T5b]
      congr 1
      rw [← integral_finsetSum _ fun j _ ↦ (integrable_mul_and_norm_integral_le_two
        (memLp_mul_dchi_two hR hC₁ (fun x ↦ (hχ_db hR x).1 j) hp2_3)
        (memLp_conj_two (memLp_piLp_apply (hΦ2 n) j))).1]
    exact (((Complex.continuous_re.tendsto _).comp hT5b_c).congr fun _ ↦ rfl).trans
      (by rw [Complex.neg_re])
  have htot := (((hT1_lim.add hT2_lim).add hT3_lim).add (hT4a_lim.add hT4b_lim)).add
    (hT5a_lim.add hT5b_lim)
  have htot0 : Tendsto (fun n ↦ (T1 n).re + (T2 n).re + (T3 n).re +
      ((T4a n).re + (T4b n).re) + ((T5a n).re + (T5b n).re)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n ↦ by
      have h0 := congrArg Complex.re (hsum_zero n)
      simp only [Complex.add_re, Complex.zero_re] at h0
      exact h0.symm
  have heq0 := tendsto_nhds_unique htot htot0
  linarith

end EnergyIdentityProof

end TauCeti.PDE
