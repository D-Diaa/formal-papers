/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.TruncatedDivPot
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.InteriorStokes
public import PaperLib.Analysis.PDE.TruncatedStokes.BoundaryStripCutoff
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.ChartDiffeo

import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Uniform-in-$s$ Dual $W^{-1,q}$ Estimates for Localized Stokes Divergence Potentials

Proves the uniform-in-$s$ $W^{-1,q}$ dual pairing estimate on a bounded truncated $C^{1,1}$
exterior domain $\Omega_R = \Omega \cap B(0, R)$ ($1 < q < \infty$), together with the resulting
$|s|$-weighted $L^q$ bounds for the Newtonian divergence potentials of localized Stokes solutions:

* `TauCeti.PDE.exists_stokes_dual_pairing_bound`: uniform-in-$s$ pairing bound for
  $(i s) \int_{\Omega_R} (\nabla\eta \cdot u) w$ against $W^{1,q'}(\Omega_R)$ test functions $w$;
* `TauCeti.PDE.exists_interior_divPot_dual_bound`: $|s|$-weighted $L^q(\mathbb{R}^3)$ bound for
  `newtonDivPot (locDiv η u)` for interior cutoffs $\eta \in C_c^\infty(\Omega_R)$;
* `TauCeti.PDE.exists_boundary_divPot_dual_bound`: $|s|$-weighted $L^q(\mathbb{R}^3_+)$ bound for
  `newtonDivPot (evenExtHs (locDiv η u ∘ chartF z Q ψ))` for boundary-chart cutoffs.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open PaperLib.Analysis.PDE
open _root_.MeasureTheory Metric Set Filter Topology ContinuousLinearMap
open scoped ContDiff ENNReal NNReal

section DualStokesHelpers

private abbrev pQ (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal q

private abbrev qConj (q : ℝ) : ℝ := q / (q - 1)

private abbrev e3 (k : Fin 3) : Euclid3 := EuclideanSpace.single k (1 : ℝ)

private abbrev gradC1 (φ : Euclid3 → ℂ) (x : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun k : Fin 3 ↦ fderiv ℝ φ x (e3 k)

private lemma lpNorm_nonneg_ds {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {μ : Measure Euclid3} {f : Euclid3 → E} : 0 ≤ lpNorm f p μ := ENNReal.toReal_nonneg

private lemma ofReal_q_gt_one_ds {q : ℝ} (hq : 1 < q) : (1 : ℝ≥0∞) < pQ q := by
  rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq

private lemma lpNorm_mono_measure_ds {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {μ ν : Measure Euclid3} (h : μ ≤ ν) {f : Euclid3 → E} (hf : MemLp f p ν) :
    lpNorm f p μ ≤ lpNorm f p ν :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f h)

private lemma lpNorm_add_le_ds {E : Type*} [NormedAddCommGroup E] {q : ℝ} (hq : 1 < q)
    {μ : Measure Euclid3} {f g : Euclid3 → E}
    (hf : MemLp f (pQ q) μ) (hg : MemLp g (pQ q) μ) :
    lpNorm (fun x ↦ f x + g x) (pQ q) μ ≤ lpNorm f (pQ q) μ + lpNorm g (pQ q) μ := by
  have hle : eLpNorm (f + g) (pQ q) μ ≤ eLpNorm f (pQ q) μ + eLpNorm g (pQ q) μ :=
    eLpNorm_add_le (ofReal_q_gt_one_ds hq).le
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    hle).trans_eq (ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top)

private lemma memLp_coord_ds {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {μ : Measure Euclid3}
    {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f p μ) (i : ι) :
    MemLp (fun x ↦ f x i) p μ :=
  (EuclideanSpace.proj (𝕜 := ℂ) i).comp_memLp' hf

private lemma lpNorm_coord_le_ds {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {μ : Measure Euclid3}
    {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f p μ) (i : ι) :
    lpNorm (fun x ↦ f x i) p μ ≤ lpNorm f p μ :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_ae (memLp_coord_ds hf i).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ PiLp.norm_apply_le (f x) i))

private lemma norm_toLp_le_sum_ds (v : Fin 3 → ℂ) :
    ‖WithLp.toLp 2 v‖ ≤ ∑ j : Fin 3, ‖v j‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
  simpa only [Real.norm_eq_abs, sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun j : Fin 3 ↦ ‖v j‖) (fun _ _ ↦ norm_nonneg _)

private lemma lpNorm_toLp_le_sum_ds {q : ℝ} (hq : 1 < q) {μ : Measure Euclid3}
    {f : Fin 3 → Euclid3 → ℂ} (hf : ∀ j, MemLp (f j) (pQ q) μ) :
    MemLp (fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ f j x) (pQ q) μ ∧
      lpNorm (fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ f j x) (pQ q) μ ≤
        ∑ j : Fin 3, lpNorm (f j) (pQ q) μ := by
  have hm : MemLp (fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ f j x) (pQ q) μ :=
    memLp_piLp_iff.mpr hf
  have hsum_le : eLpNorm (fun x ↦ ∑ j : Fin 3, ‖f j x‖) (pQ q) μ ≤
      ∑ j : Fin 3, eLpNorm (f j) (pQ q) μ := by
    rw [show (fun x ↦ ∑ j : Fin 3, ‖f j x‖) = ∑ j : Fin 3, fun x ↦ ‖f j x‖ from
      funext fun x ↦ (Finset.sum_apply x Finset.univ fun j x ↦ ‖f j x‖).symm]
    exact (eLpNorm_sum_le (ofReal_q_gt_one_ds hq).le).trans_eq
      (Finset.sum_congr rfl fun j _ ↦ eLpNorm_norm (f j) (hf j).aestronglyMeasurable)
  have h1 := (eLpNorm_mono hm.aestronglyMeasurable fun x ↦ by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact norm_toLp_le_sum_ds _).trans hsum_le
  refine ⟨hm, (ENNReal.toReal_mono
    (ENNReal.sum_lt_top.mpr fun j _ ↦ (hf j).eLpNorm_lt_top).ne h1).trans_eq ?_⟩
  exact ENNReal.toReal_sum fun j _ ↦ (hf j).eLpNorm_lt_top.ne

private lemma memLp_and_lpNorm_real_mul_ds {μ : Measure Euclid3} {p : ℝ≥0∞} {B : ℝ}
    (hB : 0 ≤ B) {a : Euclid3 → ℝ} (ha_c : Continuous a) (ha_bd : ∀ x, |a x| ≤ B)
    {v : Euclid3 → ℂ} (hv : MemLp v p μ) :
    MemLp (fun x ↦ (a x : ℂ) * v x) p μ ∧
      lpNorm (fun x ↦ (a x : ℂ) * v x) p μ ≤ B * lpNorm v p μ := by
  have hsm : AEStronglyMeasurable (fun x ↦ (a x : ℂ) * v x) μ :=
    (Complex.continuous_ofReal.comp ha_c).aestronglyMeasurable.mul hv.aestronglyMeasurable
  have hdom : ∀ᵐ x ∂μ, ‖(a x : ℂ) * v x‖ ≤ ‖B • v x‖ :=
    Eventually.of_forall fun x ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hB]
      exact mul_le_mul_of_nonneg_right (ha_bd x) (norm_nonneg _)
  have hle : eLpNorm (fun x ↦ (a x : ℂ) * v x) p μ ≤ ENNReal.ofReal B * eLpNorm v p μ := by
    refine (eLpNorm_mono_ae hsm hdom).trans ((eLpNorm_const_smul_le (c := B) (f := v)).trans_eq ?_)
    rw [Real.eNorm_eq_ofReal hB]
  refine ⟨hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.eLpNorm_lt_top), ?_⟩
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.eLpNorm_ne_top)
    hle).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, lpNorm])

private lemma holder_mul_ds {μ : Measure Euclid3} {q : ℝ} (hq : 1 < q)
    {f g : Euclid3 → ℂ} (hf : MemLp f (pQ q) μ) (hg : MemLp g (pQ (qConj q)) μ) :
    Integrable (fun x ↦ f x * g x) μ ∧
      ‖∫ x, f x * g x ∂μ‖ ≤ lpNorm f (pQ q) μ * lpNorm g (pQ (qConj q)) μ := by
  obtain ⟨hrc, hec, hq'⟩ := holderConjugate_of_one_lt hq
  have : (pQ q).HolderConjugate (pQ (qConj q)) := hec
  have hi : Integrable (fun x ↦ f x * g x) μ := hf.integrable_mul hg
  refine ⟨hi, (norm_integral_le_integral_norm _).trans ?_⟩
  have hq0 : 0 < q := by linarith
  have hq'0 : 0 < qConj q := by linarith
  have hlint : ∫⁻ x, ‖f x * g x‖ₑ ∂μ ≤
      eLpNorm f (pQ q) μ * eLpNorm g (pQ (qConj q)) μ := by
    rw [show (fun x ↦ ‖f x * g x‖ₑ) = fun x ↦ ‖f x‖ₑ * ‖g x‖ₑ from
      funext fun _ ↦ eNorm_mul ..]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hrc
      hf.aestronglyMeasurable.eNorm hg.aestronglyMeasurable.eNorm).trans_eq ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
        ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq'0).ne'
        ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hq'0.le]
  rw [integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable, lpNorm, lpNorm,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hlint

private lemma tendsto_integral_mul_right_ds {μ : Measure Euclid3} {q : ℝ} (hq : 1 < q)
    {f : Euclid3 → ℂ} (hf : MemLp f (pQ q) μ)
    {gn : ℕ → Euclid3 → ℂ} {g : Euclid3 → ℂ}
    (hgn : ∀ n, MemLp (gn n) (pQ (qConj q)) μ) (hg : MemLp g (pQ (qConj q)) μ)
    (ht : Tendsto (fun n ↦ lpNorm (fun x ↦ gn n x - g x) (pQ (qConj q)) μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, f x * gn n x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa [mul_zero] using ht.const_mul (lpNorm f (pQ q) μ))
  rw [← integral_sub (holder_mul_ds hq hf (hgn n)).1 (holder_mul_ds hq hf hg).1,
    show (fun x ↦ f x * gn n x - f x * g x) = fun x ↦ f x * (gn n x - g x) from
      funext fun _ ↦ by ring]
  exact (holder_mul_ds hq hf ((hgn n).sub hg)).2

private lemma hasWeakDeriv_smooth_mul_ds {D : Set Euclid3} (hD : IsOpen D)
    {a : Euclid3 → ℝ} (ha : IsSmoothCompactSupportedOn Set.univ a)
    {w g : Euclid3 → ℂ} {k : Fin 3}
    (hw : HasComplexMultiIndexWeakDeriv D (unitMultiIndex k) w g) :
    HasComplexMultiIndexWeakDeriv D (unitMultiIndex k)
      (fun x ↦ (a x : ℂ) * w x)
      (fun x ↦ (a x : ℂ) * g x + (partialDerivReal k a x : ℂ) * w x) := by
  obtain ⟨_, _, _, _, K, hlip⟩ := smooth_lipschitz_bound ha
  refine (hasComplexWeakDeriv_lipschitz_mul_on hD hlip hw).congr_ae EventuallyEq.rfl
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hld : lineDeriv ℝ a x (e3 k) = partialDerivReal k a x := by
    rw [partialDerivReal_apply, (ha.2.1.differentiable (by simp) x).lineDeriv_eq_fderiv]
  rw [hld]

private lemma ibp_cutoff_w1q_w1q'_ds {Ω : Set Euclid3} {R q : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 < q)
    {χ : Euclid3 → ℝ} (hχ : IsSmoothCompactSupportedOn (truncatedDomain Ω R) χ) (k : Fin 3)
    {f df w : Euclid3 → ℂ} {Dw : Euclid3 → Vec3C}
    (hf_wk : HasComplexMultiIndexWeakDeriv (truncatedDomain Ω R) (unitMultiIndex k) f df)
    (hf : MemLp f (pQ q) (volume.restrict (truncatedDomain Ω R)))
    (hdf : MemLp df (pQ q) (volume.restrict (truncatedDomain Ω R)))
    (hw_wk : HasWeakGradScalarOn (truncatedDomain Ω R) w Dw)
    (hw : MemLp w (pQ (qConj q)) (volume.restrict (truncatedDomain Ω R)))
    (hDw : MemLp Dw (pQ (qConj q)) (volume.restrict (truncatedDomain Ω R))) :
    ∫ x in truncatedDomain Ω R, df x * ((χ x : ℂ) * w x) =
      -∫ x in truncatedDomain Ω R,
        f x * ((partialDerivReal k χ x : ℂ) * w x + (χ x : ℂ) * Dw x k) := by
  set ΩR := truncatedDomain Ω R; set μ := volume.restrict ΩR; set q' := qConj q
  have hq'1 : 1 ≤ q' := (holderConjugate_of_one_lt hq).2.2.le
  obtain ⟨B₀, hB₀⟩ := hχ.1.exists_bound_of_continuous hχ.2.1.continuous
  obtain ⟨B₁, hB₁⟩ :=
    (hχ.partialDerivReal k).1.exists_bound_of_continuous (hχ.partialDerivReal k).2.1.continuous
  have hB₀_nn : 0 ≤ B₀ := (norm_nonneg _).trans (hB₀ 0)
  have hB₁_nn : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0)
  have hB₀' (x : Euclid3) : |χ x| ≤ B₀ := Real.norm_eq_abs _ ▸ hB₀ x
  have hB₁' (x : Euclid3) : |partialDerivReal k χ x| ≤ B₁ := Real.norm_eq_abs _ ▸ hB₁ x
  have hmul_tendsto (a : Euclid3 → ℝ) (B : ℝ) (hB : 0 ≤ B) (ha_c : Continuous a)
      (ha_bd : ∀ x, |a x| ≤ B) {vn : ℕ → Euclid3 → ℝ} {v : Euclid3 → ℝ}
      (hvn : ∀ n, MemLp (vn n) (pQ q') μ) (hv : MemLp v (pQ q') μ)
      (ht : Tendsto (fun n ↦ lpNorm (fun x ↦ vn n x - v x) (pQ q') μ) atTop (𝓝 0)) :
      Tendsto (fun n ↦ lpNorm (fun x ↦ (a x : ℂ) * (vn n x : ℂ) - (a x : ℂ) * (v x : ℂ))
        (pQ q') μ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg_ds) (fun n ↦ ?_)
      (by simpa [mul_zero] using ht.const_mul B)
    have hsub_c : MemLp (fun x ↦ ((vn n x - v x : ℝ) : ℂ)) (pQ q') μ :=
      Complex.ofRealCLM.comp_memLp' ((hvn n).sub hv)
    have hbd := (memLp_and_lpNorm_real_mul_ds hB ha_c ha_bd hsub_c).2
    have heq : (fun x ↦ (a x : ℂ) * (vn n x : ℂ) - (a x : ℂ) * (v x : ℂ)) =
        fun x ↦ (a x : ℂ) * ((vn n x - v x : ℝ) : ℂ) := funext fun _ ↦ by push_cast; ring
    have hnrm : lpNorm (fun x ↦ ((vn n x - v x : ℝ) : ℂ)) (pQ q') μ =
        lpNorm (fun x ↦ vn n x - v x) (pQ q') μ :=
      congrArg ENNReal.toReal (eLpNorm_congr_norm_ae hsub_c.aestronglyMeasurable
        ((hvn n).sub hv).aestronglyMeasurable (Eventually.of_forall fun _ ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]))
    rw [heq]; exact hbd.trans_eq (by rw [hnrm])
  have hreal (v : Euclid3 → ℝ) (Dv : Euclid3 → Euclid3)
      (hvwk : ∀ l : Fin 3, HasMultiIndexWeakDeriv ΩR (unitMultiIndex l) v (fun x ↦ Dv x l))
      (hv : MemLp v (pQ q') μ) (hDv : MemLp Dv (pQ q') μ) :
      ∫ x in ΩR, df x * ((χ x : ℂ) * (v x : ℂ)) =
        -∫ x in ΩR, f x * ((partialDerivReal k χ x : ℂ) * (v x : ℂ) +
          (χ x : ℂ) * (Dv x k : ℂ)) := by
    obtain ⟨φn, hφn, ht0, ht1⟩ :=
      exists_smooth_approx_w1p_real_truncatedDomain hΩ hR hcompl hq'1 hvwk hv hDv
    have hφn_m (n : ℕ) : MemLp (φn n) (pQ q') μ :=
      ((hφn n).2.1.continuous.memLp_of_hasCompactSupport (hφn n).1).mono_measure
        Measure.restrict_le_self
    have hdφn_m (n : ℕ) : MemLp (partialDerivReal k (φn n)) (pQ q') μ :=
      (((hφn n).partialDerivReal k).2.1.continuous.memLp_of_hasCompactSupport
        ((hφn n).partialDerivReal k).1).mono_measure Measure.restrict_le_self
    have hDv_k : MemLp (fun x ↦ Dv x k) (pQ q') μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hDv
    have ht1_k : Tendsto (fun n ↦ lpNorm (fun x ↦ partialDerivReal k (φn n) x - Dv x k)
        (pQ q') μ) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ lpNorm_nonneg_ds) (fun n ↦ by
        have htot : MemLp (fun x ↦
            WithLp.toLp 2 (fun l : Fin 3 ↦ partialDerivReal l (φn n) x) - Dv x) (pQ q') μ :=
          (memLp_piLp_iff.mpr fun l ↦
            (((hφn n).partialDerivReal l).2.1.continuous.memLp_of_hasCompactSupport
              ((hφn n).partialDerivReal l).1).mono_measure Measure.restrict_le_self).sub hDv
        exact ENNReal.toReal_mono htot.eLpNorm_ne_top
          (eLpNorm_mono_ae ((hdφn_m n).sub hDv_k).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ by
              simpa only [PiLp.sub_apply] using PiLp.norm_apply_le
                (WithLp.toLp 2 (fun l : Fin 3 ↦ partialDerivReal l (φn n) x) - Dv x) k))) ht1
    have hibp_n (n : ℕ) : ∫ x in ΩR, df x * ((χ x : ℂ) * (φn n x : ℂ)) =
        -∫ x in ΩR, f x * ((partialDerivReal k χ x : ℂ) * (φn n x : ℂ) +
          (χ x : ℂ) * (partialDerivReal k (φn n) x : ℂ)) := by
      have hψn : IsSmoothCompactSupportedOn ΩR (fun x ↦ χ x * φn n x) :=
        ⟨hχ.1.mul_right, hχ.2.1.mul (hφn n).2.1, tsupport_mul_subset_left.trans hχ.2.2⟩
      have hm := hf_wk.setIntegral_mul_eq hψn
      rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
        neg_one_mul] at hm
      have hL_eq : (∫ x in ΩR, df x * ((χ x : ℂ) * (φn n x : ℂ))) =
          ∫ x in ΩR, df x * ((fun y ↦ χ y * φn n y) x : ℂ) :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; push_cast; rfl)
      have hR_eq : (∫ x in ΩR, f x * ((partialDerivReal k χ x : ℂ) * (φn n x : ℂ) +
            (χ x : ℂ) * (partialDerivReal k (φn n) x : ℂ))) =
          ∫ x in ΩR, f x * (partialDerivReal k (fun y ↦ χ y * φn n y) x : ℂ) :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only
          have hleib : partialDerivReal k (fun y ↦ χ y * φn n y) x =
              partialDerivReal k χ x * φn n x + χ x * partialDerivReal k (φn n) x := by
            rw [partialDerivReal_apply, partialDerivReal_apply, partialDerivReal_apply,
              fderiv_fun_mul (hχ.2.1.differentiable (by simp) x)
                ((hφn n).2.1.differentiable (by simp) x)]
            simp only [add_apply, smul_apply, smul_eq_mul]; ring
          rw [hleib]; push_cast; rfl)
      rw [hL_eq, hR_eq, hm, neg_neg]
    have hLt := tendsto_integral_mul_right_ds hq hdf
      (fun n ↦ (memLp_and_lpNorm_real_mul_ds hB₀_nn hχ.2.1.continuous hB₀'
        (Complex.ofRealCLM.comp_memLp' (hφn_m n))).1)
      (memLp_and_lpNorm_real_mul_ds hB₀_nn hχ.2.1.continuous hB₀'
        (Complex.ofRealCLM.comp_memLp' hv)).1
      (hmul_tendsto χ B₀ hB₀_nn hχ.2.1.continuous hB₀' hφn_m hv ht0)
    have hRt1 := tendsto_integral_mul_right_ds hq hf
      (fun n ↦ (memLp_and_lpNorm_real_mul_ds hB₁_nn
        (hχ.partialDerivReal k).2.1.continuous hB₁'
        (Complex.ofRealCLM.comp_memLp' (hφn_m n))).1)
      (memLp_and_lpNorm_real_mul_ds hB₁_nn (hχ.partialDerivReal k).2.1.continuous hB₁'
        (Complex.ofRealCLM.comp_memLp' hv)).1
      (hmul_tendsto (partialDerivReal k χ) B₁ hB₁_nn (hχ.partialDerivReal k).2.1.continuous
        hB₁' hφn_m hv ht0)
    have hRt2 := tendsto_integral_mul_right_ds hq hf
      (fun n ↦ (memLp_and_lpNorm_real_mul_ds hB₀_nn hχ.2.1.continuous hB₀'
        (Complex.ofRealCLM.comp_memLp' (hdφn_m n))).1)
      (memLp_and_lpNorm_real_mul_ds hB₀_nn hχ.2.1.continuous hB₀'
        (Complex.ofRealCLM.comp_memLp' hDv_k)).1
      (hmul_tendsto χ B₀ hB₀_nn hχ.2.1.continuous hB₀' hdφn_m hDv_k ht1_k)
    have hcomb {a b : Euclid3 → ℂ} (ha : MemLp a (pQ q') μ) (hb : MemLp b (pQ q') μ) :
        -((∫ x in ΩR, f x * a x) + ∫ x in ΩR, f x * b x) =
          -∫ x in ΩR, f x * (a x + b x) := by
      rw [← integral_add (holder_mul_ds hq hf ha).1 (holder_mul_ds hq hf hb).1]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have hRt := ((hRt1.add hRt2).neg).congr fun n ↦ hcomb
      (memLp_and_lpNorm_real_mul_ds hB₁_nn (hχ.partialDerivReal k).2.1.continuous hB₁'
        (Complex.ofRealCLM.comp_memLp' (hφn_m n))).1
      (memLp_and_lpNorm_real_mul_ds hB₀_nn hχ.2.1.continuous hB₀'
        (Complex.ofRealCLM.comp_memLp' (hdφn_m n))).1
    rw [hcomb (memLp_and_lpNorm_real_mul_ds hB₁_nn (hχ.partialDerivReal k).2.1.continuous hB₁'
        (Complex.ofRealCLM.comp_memLp' hv)).1
      (memLp_and_lpNorm_real_mul_ds hB₀_nn hχ.2.1.continuous hB₀'
        (Complex.ofRealCLM.comp_memLp' hDv_k)).1] at hRt
    exact tendsto_nhds_unique (hLt.congr hibp_n) hRt
  have hre := hreal (fun x ↦ (w x).re) (fun x ↦ WithLp.toLp 2 fun l : Fin 3 ↦ (Dw x l).re)
    (fun l ↦ (hw_wk l).1) (Complex.reCLM.comp_memLp' hw)
    (memLp_piLp_iff.mpr fun l ↦ Complex.reCLM.comp_memLp' (memLp_coord_ds hDw l))
  have him := hreal (fun x ↦ (w x).im) (fun x ↦ WithLp.toLp 2 fun l : Fin 3 ↦ (Dw x l).im)
    (fun l ↦ (hw_wk l).2) (Complex.imCLM.comp_memLp' hw)
    (memLp_piLp_iff.mpr fun l ↦ Complex.imCLM.comp_memLp' (memLp_coord_ds hDw l))
  have hre_m : MemLp (fun x ↦ ((w x).re : ℂ)) (pQ q') μ :=
    Complex.ofRealCLM.comp_memLp' (Complex.reCLM.comp_memLp' hw)
  have him_m : MemLp (fun x ↦ ((w x).im : ℂ)) (pQ q') μ :=
    Complex.ofRealCLM.comp_memLp' (Complex.imCLM.comp_memLp' hw)
  have hDre_m : MemLp (fun x ↦ ((Dw x k).re : ℂ)) (pQ q') μ :=
    Complex.ofRealCLM.comp_memLp' (Complex.reCLM.comp_memLp' (memLp_coord_ds hDw k))
  have hDim_m : MemLp (fun x ↦ ((Dw x k).im : ℂ)) (pQ q') μ :=
    Complex.ofRealCLM.comp_memLp' (Complex.imCLM.comp_memLp' (memLp_coord_ds hDw k))
  have hsplit_c (z : ℂ) : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by
    simpa [mul_comm] using (Complex.re_add_im z).symm
  have hL : ∫ x in ΩR, df x * ((χ x : ℂ) * w x) =
      (∫ x in ΩR, df x * ((χ x : ℂ) * ((w x).re : ℂ))) +
        Complex.I * ∫ x in ΩR, df x * ((χ x : ℂ) * ((w x).im : ℂ)) := by
    have hi1 := (holder_mul_ds hq hdf
      (memLp_and_lpNorm_real_mul_ds hB₀_nn hχ.2.1.continuous hB₀' hre_m).1).1
    have hi2 : Integrable (fun x ↦ Complex.I * (df x * ((χ x : ℂ) * ((w x).im : ℂ)))) μ := by
      have hm := (memLp_and_lpNorm_real_mul_ds hB₀_nn hχ.2.1.continuous hB₀' him_m).1
      exact (holder_mul_ds hq hdf hm).1.const_mul Complex.I
    rw [← integral_const_mul, ← integral_add hi1 hi2]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; conv_lhs => rw [hsplit_c (w x)]
      ring)
  have hR : ∫ x in ΩR, f x * ((partialDerivReal k χ x : ℂ) * w x + (χ x : ℂ) * Dw x k) =
      (∫ x in ΩR, f x * ((partialDerivReal k χ x : ℂ) * ((w x).re : ℂ) +
          (χ x : ℂ) * ((Dw x k).re : ℂ))) +
        Complex.I * ∫ x in ΩR, f x * ((partialDerivReal k χ x : ℂ) * ((w x).im : ℂ) +
          (χ x : ℂ) * ((Dw x k).im : ℂ)) := by
    have hdχc := (hχ.partialDerivReal k).2.1.continuous
    have hm1 : MemLp (fun x ↦ (partialDerivReal k χ x : ℂ) * ((w x).re : ℂ) +
        (χ x : ℂ) * ((Dw x k).re : ℂ)) (pQ q') μ :=
      (memLp_and_lpNorm_real_mul_ds hB₁_nn hdχc hB₁' hre_m).1.add
        (memLp_and_lpNorm_real_mul_ds hB₀_nn hχ.2.1.continuous hB₀' hDre_m).1
    have hm2 : MemLp (fun x ↦ (partialDerivReal k χ x : ℂ) * ((w x).im : ℂ) +
        (χ x : ℂ) * ((Dw x k).im : ℂ)) (pQ q') μ :=
      (memLp_and_lpNorm_real_mul_ds hB₁_nn hdχc hB₁' him_m).1.add
        (memLp_and_lpNorm_real_mul_ds hB₀_nn hχ.2.1.continuous hB₀' hDim_m).1
    rw [← integral_const_mul, ← integral_add (holder_mul_ds hq hf hm1).1
      ((holder_mul_ds hq hf hm2).1.const_mul Complex.I)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; conv_lhs => rw [hsplit_c (w x), hsplit_c (Dw x k)]
      ring)
  rw [hL, hR, hre, him]; ring

private lemma norm_integral_weakDeriv_mul_le {Ω : Set Euclid3} {R q K_s M_χ : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 < q)
    (hM : 1 ≤ M_χ)
    {χ : Euclid3 → ℝ} (hχ : IsSmoothCompactSupportedOn (truncatedDomain Ω R) χ)
    (hχ_01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχ_d : ∀ l : Fin 3, ∀ x, |partialDerivReal l χ x| ≤ M_χ)
    (k : Fin 3) {f df v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (hf_wk : HasComplexMultiIndexWeakDeriv (truncatedDomain Ω R) (unitMultiIndex k) f df)
    (hf : MemLp f (pQ q) (volume.restrict (truncatedDomain Ω R)))
    (hdf : MemLp df (pQ q) (volume.restrict (truncatedDomain Ω R)))
    (hv_wk : HasWeakGradScalarOn (truncatedDomain Ω R) v Dv)
    (hv : MemLp v (pQ (qConj q)) (volume.restrict (truncatedDomain Ω R)))
    (hDv : MemLp Dv (pQ (qConj q)) (volume.restrict (truncatedDomain Ω R)))
    (hstrip : lpNorm (fun x ↦ (1 - χ x) • v x) (pQ (qConj q))
        (volume.restrict (truncatedDomain Ω R)) ≤
      K_s * (lpNorm v (pQ (qConj q)) (volume.restrict (truncatedDomain Ω R)) +
        lpNorm Dv (pQ (qConj q)) (volume.restrict (truncatedDomain Ω R)))) :
    let ΩR := truncatedDomain Ω R; let μ := volume.restrict ΩR; let q' := qConj q
    ‖∫ x in ΩR, df x * v x‖ ≤
      (K_s * lpNorm df (pQ q) μ + M_χ * lpNorm f (pQ q) μ) *
        (lpNorm v (pQ q') μ + lpNorm Dv (pQ q') μ) := by
  intro ΩR μ q'
  have hq' : 1 < q' := (holderConjugate_of_one_lt hq).2.2
  have hχ_bd (x : Euclid3) : |χ x| ≤ 1 := by rw [abs_of_nonneg (hχ_01 x).1]; exact (hχ_01 x).2
  have h1χ_bd (x : Euclid3) : |1 - χ x| ≤ 1 := by
    rw [abs_of_nonneg (by linarith [(hχ_01 x).2])]; linarith [(hχ_01 x).1]
  have hmv1 : MemLp (fun x ↦ ((1 - χ x : ℝ) : ℂ) * v x) (pQ q') μ :=
    (memLp_and_lpNorm_real_mul_ds zero_le_one (continuous_const.sub hχ.2.1.continuous)
      h1χ_bd hv).1
  have hmv2 : MemLp (fun x ↦ (χ x : ℂ) * v x) (pQ q') μ :=
    (memLp_and_lpNorm_real_mul_ds zero_le_one hχ.2.1.continuous hχ_bd hv).1
  have hsplit : ∫ x in ΩR, df x * v x =
      (∫ x in ΩR, df x * (((1 - χ x : ℝ) : ℂ) * v x)) +
      (∫ x in ΩR, df x * ((χ x : ℂ) * v x)) := by
    rw [← integral_add (holder_mul_ds hq hdf hmv1).1 (holder_mul_ds hq hdf hmv2).1]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by push_cast; ring)
  have hpart1 : ‖∫ x in ΩR, df x * (((1 - χ x : ℝ) : ℂ) * v x)‖ ≤
      K_s * lpNorm df (pQ q) μ * (lpNorm v (pQ q') μ + lpNorm Dv (pQ q') μ) := by
    have hsm_eq : (fun x ↦ ((1 - χ x : ℝ) : ℂ) * v x) = fun x ↦ (1 - χ x) • v x :=
      funext fun _ ↦ (Complex.real_smul ..).symm
    calc ‖∫ x in ΩR, df x * (((1 - χ x : ℝ) : ℂ) * v x)‖
        ≤ lpNorm df (pQ q) μ * lpNorm (fun x ↦ ((1 - χ x : ℝ) : ℂ) * v x) (pQ q') μ :=
          (holder_mul_ds hq hdf hmv1).2
      _ ≤ lpNorm df (pQ q) μ * (K_s * (lpNorm v (pQ q') μ + lpNorm Dv (pQ q') μ)) := by
          rw [hsm_eq]; exact mul_le_mul_of_nonneg_left hstrip lpNorm_nonneg_ds
      _ = K_s * lpNorm df (pQ q) μ * (lpNorm v (pQ q') μ + lpNorm Dv (pQ q') μ) := by ring
  have hpart2 : ‖∫ x in ΩR, df x * ((χ x : ℂ) * v x)‖ ≤
      M_χ * lpNorm f (pQ q) μ * (lpNorm v (pQ q') μ + lpNorm Dv (pQ q') μ) := by
    rw [ibp_cutoff_w1q_w1q'_ds hΩ hR hcompl hq hχ k hf_wk hf hdf hv_wk hv hDv, norm_neg]
    obtain ⟨hm1, hb1⟩ := memLp_and_lpNorm_real_mul_ds (by linarith)
      (hχ.partialDerivReal k).2.1.continuous (hχ_d k) hv
    obtain ⟨hm2, hb2⟩ := memLp_and_lpNorm_real_mul_ds zero_le_one hχ.2.1.continuous hχ_bd
      (memLp_coord_ds hDv k)
    have hb2' : lpNorm (fun x ↦ (χ x : ℂ) * Dv x k) (pQ q') μ ≤
        M_χ * lpNorm Dv (pQ q') μ := by
      have h1 : lpNorm (fun x ↦ (χ x : ℂ) * Dv x k) (pQ q') μ ≤ 1 * lpNorm Dv (pQ q') μ :=
        hb2.trans (mul_le_mul_of_nonneg_left (lpNorm_coord_le_ds hDv k) zero_le_one)
      nlinarith [lpNorm_nonneg_ds (f := Dv) (p := pQ q') (μ := μ)]
    calc ‖∫ x in ΩR, f x * ((partialDerivReal k χ x : ℂ) * v x + (χ x : ℂ) * Dv x k)‖
        ≤ lpNorm f (pQ q) μ * lpNorm (fun x ↦ (partialDerivReal k χ x : ℂ) * v x +
            (χ x : ℂ) * Dv x k) (pQ q') μ := (holder_mul_ds hq hf (hm1.add hm2)).2
      _ ≤ lpNorm f (pQ q) μ * (M_χ * lpNorm v (pQ q') μ + M_χ * lpNorm Dv (pQ q') μ) :=
          mul_le_mul_of_nonneg_left ((lpNorm_add_le_ds hq' hm1 hm2).trans (add_le_add hb1 hb2'))
            lpNorm_nonneg_ds
      _ = M_χ * lpNorm f (pQ q) μ * (lpNorm v (pQ q') μ + lpNorm Dv (pQ q') μ) := by ring
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add hpart1 hpart2).trans_eq (by ring))

private lemma hasWeakGradScalarOn_of_contDiff_one {U : Set Euclid3} (hU : IsOpen U)
    {φ : Euclid3 → ℂ} (hφ : ContDiff ℝ 1 φ) :
    HasWeakGradScalarOn U φ (gradC1 φ) :=
  hasWeakGradScalarOn_of_hasWeakFDerivOn hU
    (hasWeakFDerivOn_of_differentiableOn
      ((hφ.continuous_fderiv one_ne_zero).continuousOn.locallyIntegrableOn hU.measurableSet)
      fun x _ ↦ hφ.differentiable one_ne_zero x)

private lemma memLp_continuous_ball_ds {E : Type*} [NormedAddCommGroup E] {R₀ : ℝ}
    {p : ℝ≥0∞} {f : Euclid3 → E} (hf : Continuous f) :
    MemLp f p (volume.restrict (ball (0 : Euclid3) R₀)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Euclid3) R₀)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euclid3) R₀).exists_bound_of_continuousOn
    hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ hM x (ball_subset_closedBall hx))

private lemma opNorm_le_three_norm_grad_ds (L : Euclid3 →L[ℝ] ℂ) :
    ‖L‖ ≤ 3 * ‖WithLp.toLp 2 fun k : Fin 3 ↦ L (e3 k)‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
    have hv : v = ∑ k : Fin 3, v k • e3 k := by
      ext i; simp only [Fin.sum_univ_three]; fin_cases i <;> simp [e3]
    conv_lhs => arg 1; arg 2; rw [hv]
    rw [map_sum]
    calc ‖∑ k : Fin 3, L (v k • e3 k)‖
        ≤ ∑ k : Fin 3, ‖L (v k • e3 k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin 3, ‖v‖ * ‖WithLp.toLp 2 fun j : Fin 3 ↦ L (e3 j)‖ :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [map_smul, norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v k)
              (PiLp.norm_apply_le (WithLp.toLp 2 fun j : Fin 3 ↦ L (e3 j)) k)
              (norm_nonneg _) (norm_nonneg _)
      _ = 3 * ‖WithLp.toLp 2 fun j : Fin 3 ↦ L (e3 j)‖ * ‖v‖ := by simp; ring

private lemma memLp_and_lpNorm_comp_mp_ds {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {D B : Set Euclid3} (hB : MeasurableSet B) {T : Euclid3 → Euclid3}
    (hT_mp : MeasurePreserving T volume volume) (hT_maps : MapsTo T D B)
    {f : Euclid3 → E} (hf : MemLp f p (volume.restrict B)) :
    MemLp (f ∘ T) p (volume.restrict D) ∧
      lpNorm (f ∘ T) p (volume.restrict D) ≤ lpNorm f p (volume.restrict B) := by
  have hres : MeasurePreserving T (volume.restrict (T ⁻¹' B)) (volume.restrict B) :=
    hT_mp.restrict_preimage hB
  have hcomp : MemLp (f ∘ T) p (volume.restrict (T ⁻¹' B)) := hf.comp_measurePreserving hres
  have hmono : volume.restrict D ≤ volume.restrict (T ⁻¹' B) :=
    Measure.restrict_mono hT_maps le_rfl
  refine ⟨hcomp.mono_measure hmono, ?_⟩
  exact (lpNorm_mono_measure_ds hmono hcomp).trans_eq
    (congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hres))

private lemma evenExtHs_apply_ds (f : Euclid3 → ℂ) (x : Euclid3) :
    evenExtHs f x = if 0 < x 2 then f x else f (reflectHs3 x) := rfl

private lemma integral_univ_eq_hs_add_ref_ds {f : Euclid3 → ℂ} (hf : Integrable f volume) :
    ∫ x : Euclid3, f x = (∫ x in halfSpace3, f x) + ∫ x in halfSpace3, f (reflectHs3 x) := by
  let hsNeg : Set Euclid3 := {x : Euclid3 | x 2 < 0}
  have hmeasNeg : MeasurableSet hsNeg :=
    (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2) continuous_const).measurableSet
  let S : Submodule ℝ Euclid3 :=
    LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).toLinearMap
  have hhyp : (volume : Measure Euclid3) {x : Euclid3 | x 2 = 0} = 0 :=
    Measure.addHaar_submodule volume S fun htop ↦ by
      have h1 : (e3 2) 2 = 0 := by
        change e3 2 ∈ S; rw [htop]; exact Submodule.mem_top
      simp [e3] at h1
  have hunion : (halfSpace3 ∪ hsNeg : Set Euclid3) =ᵐ[volume] Set.univ := by
    rw [ae_eq_set]
    exact ⟨by simp, measure_mono_null (fun x hx ↦ by
      simp only [Set.mem_sdiff, mem_univ, true_and, mem_union, mem_halfSpace3_iff, hsNeg,
        mem_ofPred_eq, not_or, not_lt] at hx
      exact le_antisymm hx.1 hx.2) hhyp⟩
  rw [← setIntegral_univ, ← setIntegral_congr_set hunion, setIntegral_union
    (Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr ((mem_halfSpace3_iff x).mp h1).le h2)
    hmeasNeg hf.integrableOn hf.integrableOn]
  congr 1
  have hmp : MeasurePreserving reflectHs3 (volume.restrict halfSpace3) (volume.restrict hsNeg) := by
    simpa [show reflectHs3 ⁻¹' hsNeg = halfSpace3 by
      ext x; simp [hsNeg, mem_halfSpace3_iff, reflectHs3_apply]] using
      reflectHs3.measurePreserving.restrict_preimage hmeasNeg
  exact (hmp.integral_comp' (f := reflectHs3.toHomeomorph.toMeasurableEquiv) (g := f)).symm

private lemma contDiff_one_chartFinv_ds (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    {ψ : Euc2 → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) : ContDiff ℝ 1 (chartFinv z Q ψ) := by
  let tanCLM : Euclid3 →L[ℝ] Euc2 :=
    (WithLp.sndL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearMap
  have hlin : ContDiff ℝ 1 (fun x : Euclid3 ↦ Q.symm (x - z)) :=
    Q.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  exact hlin.sub ((hψ_cd.comp (tanCLM.contDiff.comp hlin)).smul contDiff_const)

private lemma mul_abs_lpNorm_newtonDivPot_le {q R₀ C_dp s A : ℝ}
    (hC_pos : 0 < C_dp) (hA_nn : 0 ≤ A)
    (hdp : ∀ (g : Euclid3 → ℂ) (B : ℝ), 0 ≤ B →
      MemLp g (pQ q) volume → (∀ x : Euclid3, x ∉ ball 0 R₀ → g x = 0) →
      ∫ x : Euclid3, g x = 0 →
      (∀ (φ : Euclid3 → ℂ), ContDiff ℝ 1 φ →
        ‖∫ y : Euclid3, g y * φ y‖ ≤
          B * (lpNorm φ (pQ (qConj q)) (volume.restrict (ball 0 R₀)) +
            lpNorm (gradC1 φ) (pQ (qConj q)) (volume.restrict (ball 0 R₀)))) →
      lpNorm (newtonDivPot g) (pQ q) volume ≤ C_dp * B)
    {g : Euclid3 → ℂ} (hg : MemLp g (pQ q) volume)
    (hsupp : ∀ x : Euclid3, x ∉ ball 0 R₀ → g x = 0) (hmean : ∫ x : Euclid3, g x = 0)
    (hpair : ∀ (φ : Euclid3 → ℂ), ContDiff ℝ 1 φ →
      ‖(Complex.I * (s : ℂ)) * ∫ y : Euclid3, g y * φ y‖ ≤
        A * (lpNorm φ (pQ (qConj q)) (volume.restrict (ball 0 R₀)) +
          lpNorm (gradC1 φ) (pQ (qConj q)) (volume.restrict (ball 0 R₀)))) :
    |s| * lpNorm (newtonDivPot g) (pQ q) volume ≤ C_dp * A := by
  by_cases hs : s = 0
  · rw [hs, abs_zero, zero_mul]; exact mul_nonneg hC_pos.le hA_nn
  · have hs_pos : 0 < |s| := abs_pos.mpr hs
    have hdual : ∀ (φ : Euclid3 → ℂ), ContDiff ℝ 1 φ →
        ‖∫ y : Euclid3, g y * φ y‖ ≤
          (A / |s|) * (lpNorm φ (pQ (qConj q)) (volume.restrict (ball 0 R₀)) +
            lpNorm (gradC1 φ) (pQ (qConj q)) (volume.restrict (ball 0 R₀))) := fun φ hφ ↦ by
      have hp := hpair φ hφ
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hp
      rw [div_mul_eq_mul_div, le_div_iff₀' hs_pos]
      exact hp
    have hbd := hdp g (A / |s|) (div_nonneg hA_nn hs_pos.le) hg hsupp hmean hdual
    calc |s| * lpNorm (newtonDivPot g) (pQ q) volume
        ≤ |s| * (C_dp * (A / |s|)) := mul_le_mul_of_nonneg_left hbd hs_pos.le
      _ = C_dp * A := by field_simp [hs_pos.ne']

end DualStokesHelpers

section DualStokesTheorems

/-- Uniform-in-$s$ dual pairing estimate for $(i s) \int_{\Omega_R} (\nabla\eta \cdot u) w$
against any $W^{1,q'}(\Omega_R)$ test function $w$, isolating the highest-order terms $D^2 u$ and
$D\pi$ with an arbitrarily small factor $\varepsilon > 0$ via the boundary-strip cutoff. -/
theorem exists_stokes_dual_pairing_bound {Ω : Set Euclid3} {R q : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 < q)
    {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn Set.univ η) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    let q' := q / (q - 1)
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, 0 < C_ε ∧
      ∀ (s : ℝ) (F u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C)
        (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
        IsDirichletStokesResolventOn ΩR q s F u Du D2u pi Dpi →
        MemLp F (ENNReal.ofReal q) μ → MemLp u (ENNReal.ofReal q) μ →
        MemLp Du (ENNReal.ofReal q) μ → MemLp D2u (ENNReal.ofReal q) μ →
        MemLp pi (ENNReal.ofReal q) μ → MemLp Dpi (ENNReal.ofReal q) μ →
        ∀ (w : Euclid3 → ℂ) (Dw : Euclid3 → Vec3C),
          HasWeakGradScalarOn ΩR w Dw →
          MemLp w (ENNReal.ofReal q') μ → MemLp Dw (ENNReal.ofReal q') μ →
          ‖(Complex.I * (s : ℂ)) * ∫ x in ΩR, locDiv η u x * w x‖ ≤
            (C₀ * lpNorm F (ENNReal.ofReal q) μ +
              ε * (lpNorm D2u (ENNReal.ofReal q) μ + lpNorm Dpi (ENNReal.ofReal q) μ) +
              C_ε * (lpNorm Du (ENNReal.ofReal q) μ + lpNorm pi (ENNReal.ofReal q) μ)) *
              (lpNorm w (ENNReal.ofReal q') μ + lpNorm Dw (ENNReal.ofReal q') μ) := by
  intro ΩR μ q'
  have hopen : IsOpen ΩR := isOpen_truncatedDomain hΩ.isOpen R
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((measure_mono (truncatedDomain_subset_ball Ω R)).trans_lt measure_ball_lt_top).ne
  have hq' : 1 < q' := (holderConjugate_of_one_lt hq).2.2
  have hq'0 : 0 < q' := by linarith
  have hη_b (j : Fin 3) := smooth_lipschitz_bound (hη.partialDerivReal j)
  choose Bj hBj_pos hBj0 hBj1 _ using hη_b
  let B_η : ℝ := ∑ j : Fin 3, Bj j
  have hBη_pos : 0 < B_η := Finset.sum_pos (fun j _ ↦ hBj_pos j) Finset.univ_nonempty
  have hB1 (j : Fin 3) (x : Euclid3) : |partialDerivReal j η x| ≤ B_η :=
    (hBj0 j x).trans (Finset.single_le_sum (fun i _ ↦ (hBj_pos i).le) (Finset.mem_univ j))
  have hB2 (j k : Fin 3) (x : Euclid3) : |partialDerivReal k (partialDerivReal j η) x| ≤ B_η :=
    (hBj1 j k x).trans (Finset.single_le_sum (fun i _ ↦ (hBj_pos i).le) (Finset.mem_univ j))
  obtain ⟨C_b, δ₀, hCb_pos, hδ₀_pos, hstrip_all⟩ :=
    exists_boundaryStrip_cutoff_bound hΩ hR hcompl hq'
  refine ⟨3 * B_η, by positivity, fun ε hε ↦ ?_⟩
  let t : ℝ := ε / (36 * B_η * C_b)
  have ht_pos : 0 < t := by positivity
  let δ : ℝ := min (δ₀ / 2) (t ^ q')
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (Real.rpow_pos_of_pos ht_pos q')
  have hδ_lt : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  have hδ_pow : 36 * B_η * C_b * δ ^ (1 / q') ≤ ε := by
    have h1 : δ ^ (1 / q') ≤ t := by
      calc δ ^ (1 / q') ≤ (t ^ q') ^ (1 / q') :=
            Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) (by positivity)
        _ = t := by rw [← Real.rpow_mul ht_pos.le, mul_one_div_cancel hq'0.ne', Real.rpow_one]
    calc 36 * B_η * C_b * δ ^ (1 / q') ≤ 36 * B_η * C_b * t := by gcongr
      _ = ε := by dsimp only [t]; field_simp [hBη_pos.ne', hCb_pos.ne']
  obtain ⟨χ, hχ, hχ_01, hχ_sc, _⟩ := hstrip_all δ hδ_pos hδ_lt
  obtain ⟨B_χ, hBχ_pos, _, hBχ_d, _⟩ :=
    smooth_lipschitz_bound ⟨hχ.1, hχ.2.1, subset_univ _⟩
  let M_χ : ℝ := max 1 B_χ
  have hM_ge1 : 1 ≤ M_χ := le_max_left 1 B_χ
  have hM_d (l : Fin 3) (x : Euclid3) : |partialDerivReal l χ x| ≤ M_χ :=
    (hBχ_d l x).trans (le_max_right 1 B_χ)
  refine ⟨36 * B_η * M_χ, by positivity, fun s F u Du D2u pi Dpi hsol hF hu hDu hD2u hpi hDpi
      w Dw hw_wk hw hDw ↦ ?_⟩
  obtain ⟨hmom, _⟩ := ae_stokes_equations_of_isDirichletStokesResolventOn hopen hq hsol
    hF hu hDu hD2u hpi hDpi
  let v (j : Fin 3) (x : Euclid3) : ℂ := (partialDerivReal j η x : ℂ) * w x
  let Dv (j : Fin 3) (x : Euclid3) : Vec3C := WithLp.toLp 2 fun k : Fin 3 ↦
    (partialDerivReal j η x : ℂ) * Dw x k +
      (partialDerivReal k (partialDerivReal j η) x : ℂ) * w x
  have hv_wk (j : Fin 3) : HasWeakGradScalarOn ΩR (v j) (Dv j) := fun k ↦
    hasWeakDeriv_smooth_mul_ds hopen (hη.partialDerivReal j) (hw_wk k)
  have hv_m_bd (j : Fin 3) :
      MemLp (v j) (pQ q') μ ∧ lpNorm (v j) (pQ q') μ ≤ B_η * lpNorm w (pQ q') μ :=
    memLp_and_lpNorm_real_mul_ds hBη_pos.le (hη.partialDerivReal j).2.1.continuous (hB1 j) hw
  have hDv_m_bd (j : Fin 3) : MemLp (Dv j) (pQ q') μ ∧
      lpNorm (Dv j) (pQ q') μ ≤ 3 * B_η * (lpNorm w (pQ q') μ + lpNorm Dw (pQ q') μ) := by
    have hc (k : Fin 3) : MemLp (fun x ↦ Dv j x k) (pQ q') μ ∧
        lpNorm (fun x ↦ Dv j x k) (pQ q') μ ≤
          B_η * (lpNorm w (pQ q') μ + lpNorm Dw (pQ q') μ) := by
      obtain ⟨hm1, hb1⟩ := memLp_and_lpNorm_real_mul_ds hBη_pos.le
        (hη.partialDerivReal j).2.1.continuous (hB1 j) (memLp_coord_ds hDw k)
      obtain ⟨hm2, hb2⟩ := memLp_and_lpNorm_real_mul_ds hBη_pos.le
        ((hη.partialDerivReal j).partialDerivReal k).2.1.continuous (hB2 j k) hw
      refine ⟨hm1.add hm2, (lpNorm_add_le_ds hq' hm1 hm2).trans ?_⟩
      have hb1' : lpNorm (fun x ↦ (partialDerivReal j η x : ℂ) * Dw x k) (pQ q') μ ≤
          B_η * lpNorm Dw (pQ q') μ :=
        hb1.trans (mul_le_mul_of_nonneg_left (lpNorm_coord_le_ds hDw k) hBη_pos.le)
      linarith
    obtain ⟨hm, hsum⟩ := lpNorm_toLp_le_sum_ds hq' fun k ↦ (hc k).1
    refine ⟨hm, hsum.trans <| (Finset.sum_le_sum fun k _ ↦ (hc k).2).trans_eq (by simp; ring)⟩
  have hv_tot (j : Fin 3) : lpNorm (v j) (pQ q') μ + lpNorm (Dv j) (pQ q') μ ≤
      4 * B_η * (lpNorm w (pQ q') μ + lpNorm Dw (pQ q') μ) := by
    have hnn : 0 ≤ lpNorm Dw (pQ q') μ := lpNorm_nonneg_ds
    linarith [(hv_m_bd j).2, (hDv_m_bd j).2, mul_nonneg hBη_pos.le hnn]
  have hdecomp : (Complex.I * (s : ℂ)) * ∫ x in ΩR, locDiv η u x * w x =
      (∑ j : Fin 3, ∫ x in ΩR, F x j * v j x) +
      (∑ j : Fin 3, ∑ k : Fin 3, ∫ x in ΩR, D2u x (j, k, k) * v j x) -
      (∑ j : Fin 3, ∫ x in ΩR, Dpi x j * v j x) := by
    have hiF (j : Fin 3) := (holder_mul_ds hq (memLp_coord_ds hF j) (hv_m_bd j).1).1
    have hiD2 (j k : Fin 3) := (holder_mul_ds hq (memLp_coord_ds hD2u (j, k, k)) (hv_m_bd j).1).1
    have hiD2j (j : Fin 3) := integrable_finsetSum Finset.univ fun k _ ↦ hiD2 j k
    have hiDp (j : Fin 3) := (holder_mul_ds hq (memLp_coord_ds hDpi j) (hv_m_bd j).1).1
    have hsumD2 (j : Fin 3) : (∑ k : Fin 3, ∫ x in ΩR, D2u x (j, k, k) * v j x) =
        ∫ x in ΩR, ∑ k : Fin 3, D2u x (j, k, k) * v j x :=
      (integral_finsetSum Finset.univ fun k _ ↦ hiD2 j k).symm
    have hiFsum : Integrable (fun x ↦ ∑ j : Fin 3, F x j * v j x) μ :=
      integrable_finsetSum Finset.univ fun j _ ↦ hiF j
    have hiD2sum :
        Integrable (fun x ↦ ∑ j : Fin 3, ∑ k : Fin 3, D2u x (j, k, k) * v j x) μ :=
      integrable_finsetSum Finset.univ fun j _ ↦ hiD2j j
    have hiDpsum : Integrable (fun x ↦ ∑ j : Fin 3, Dpi x j * v j x) μ :=
      integrable_finsetSum Finset.univ fun j _ ↦ hiDp j
    have hiAdd : Integrable (fun x ↦ (∑ j : Fin 3, F x j * v j x) +
        ∑ j : Fin 3, ∑ k : Fin 3, D2u x (j, k, k) * v j x) μ := hiFsum.add hiD2sum
    simp_rw [hsumD2]
    rw [← integral_const_mul,
      ← integral_finsetSum Finset.univ fun j _ ↦ hiF j,
      ← integral_finsetSum Finset.univ fun j _ ↦ hiD2j j,
      ← integral_finsetSum Finset.univ fun j _ ↦ hiDp j,
      ← integral_add hiFsum hiD2sum,
      ← integral_sub hiAdd hiDpsum]
    refine integral_congr_ae (hmom.mono fun x hx ↦ ?_)
    have hxj (j : Fin 3) : (Complex.I * (s : ℂ)) * u x j =
        F x j + (∑ k : Fin 3, D2u x (j, k, k)) - Dpi x j := by
      have h := congrArg (fun vec : Vec3C ↦ vec j) hx
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        laplacianOfHess_apply] at h
      linear_combination h
    simp only [locDiv_apply, Finset.sum_mul, Finset.mul_sum, v]
    have hterm (j : Fin 3) :
        (Complex.I * (s : ℂ)) * ((partialDerivReal j η x : ℂ) * u x j * w x) =
        F x j * ((partialDerivReal j η x : ℂ) * w x) +
          (∑ k : Fin 3, D2u x (j, k, k) * ((partialDerivReal j η x : ℂ) * w x)) -
          Dpi x j * ((partialDerivReal j η x : ℂ) * w x) := by
      rw [← Finset.sum_mul]
      linear_combination ((partialDerivReal j η x : ℂ) * w x) * hxj j
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  set W := lpNorm w (pQ q') μ + lpNorm Dw (pQ q') μ
  have hW_nn : 0 ≤ W := add_nonneg lpNorm_nonneg_ds lpNorm_nonneg_ds
  have hDw_nn : 0 ≤ lpNorm Dw (pQ q') μ := lpNorm_nonneg_ds
  have hK_nn : 0 ≤ C_b * δ ^ (1 / q') := by positivity
  have hF_bd : ‖∑ j : Fin 3, ∫ x in ΩR, F x j * v j x‖ ≤
      3 * B_η * lpNorm F (pQ q) μ * W := by
    have hj (j : Fin 3) : ‖∫ x in ΩR, F x j * v j x‖ ≤ B_η * lpNorm F (pQ q) μ * W := by
      have h1 := (holder_mul_ds hq (memLp_coord_ds hF j) (hv_m_bd j).1).2
      have h2 : lpNorm (v j) (pQ q') μ ≤ B_η * W :=
        (hv_m_bd j).2.trans (mul_le_mul_of_nonneg_left (by linarith) hBη_pos.le)
      calc ‖∫ x in ΩR, F x j * v j x‖
          ≤ lpNorm (fun x ↦ F x j) (pQ q) μ * lpNorm (v j) (pQ q') μ := h1
        _ ≤ lpNorm F (pQ q) μ * (B_η * W) :=
            mul_le_mul (lpNorm_coord_le_ds hF j) h2 lpNorm_nonneg_ds lpNorm_nonneg_ds
        _ = B_η * lpNorm F (pQ q) μ * W := by ring
    exact (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hj j).trans_eq (by simp; ring))
  have hD2u_bd : ‖∑ j : Fin 3, ∑ k : Fin 3, ∫ x in ΩR, D2u x (j, k, k) * v j x‖ ≤
      (ε * lpNorm D2u (pQ q) μ + 36 * B_η * M_χ * lpNorm Du (pQ q) μ) * W := by
    have hjk (j k : Fin 3) : ‖∫ x in ΩR, D2u x (j, k, k) * v j x‖ ≤
        (4 * B_η * (C_b * δ ^ (1 / q')) * lpNorm D2u (pQ q) μ +
          4 * B_η * M_χ * lpNorm Du (pQ q) μ) * W := by
      have h1 := norm_integral_weakDeriv_mul_le hΩ hR hcompl hq hM_ge1 hχ hχ_01 hM_d k
        (hsol.2.2.1.2 j k k).2 (memLp_coord_ds hDu (j, k)) (memLp_coord_ds hD2u (j, k, k))
        (hv_wk j) (hv_m_bd j).1 (hDv_m_bd j).1 (hχ_sc (v j) (Dv j) (hv_wk j) (hv_m_bd j).1
          (hDv_m_bd j).1)
      have h2 : C_b * δ ^ (1 / q') * lpNorm (fun x ↦ D2u x (j, k, k)) (pQ q) μ +
          M_χ * lpNorm (fun x ↦ Du x (j, k)) (pQ q) μ ≤
          C_b * δ ^ (1 / q') * lpNorm D2u (pQ q) μ + M_χ * lpNorm Du (pQ q) μ :=
        add_le_add (mul_le_mul_of_nonneg_left (lpNorm_coord_le_ds hD2u (j, k, k)) hK_nn)
          (mul_le_mul_of_nonneg_left (lpNorm_coord_le_ds hDu (j, k)) (by linarith))
      calc ‖∫ x in ΩR, D2u x (j, k, k) * v j x‖
          ≤ (C_b * δ ^ (1 / q') * lpNorm D2u (pQ q) μ + M_χ * lpNorm Du (pQ q) μ) *
              (4 * B_η * W) := h1.trans (mul_le_mul h2 (hv_tot j)
                (add_nonneg lpNorm_nonneg_ds lpNorm_nonneg_ds)
                (add_nonneg (mul_nonneg hK_nn lpNorm_nonneg_ds)
                  (mul_nonneg (by linarith) lpNorm_nonneg_ds)))
        _ = (4 * B_η * (C_b * δ ^ (1 / q')) * lpNorm D2u (pQ q) μ +
              4 * B_η * M_χ * lpNorm Du (pQ q) μ) * W := by ring
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j : Fin 3, ‖∑ k : Fin 3, ∫ x in ΩR, D2u x (j, k, k) * v j x‖
        ≤ ∑ j : Fin 3, ∑ k : Fin 3, ‖∫ x in ΩR, D2u x (j, k, k) * v j x‖ :=
          Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
      _ ≤ ∑ _j : Fin 3, ∑ _k : Fin 3,
            (4 * B_η * (C_b * δ ^ (1 / q')) * lpNorm D2u (pQ q) μ +
              4 * B_η * M_χ * lpNorm Du (pQ q) μ) * W :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hjk j k
      _ = (36 * B_η * C_b * δ ^ (1 / q') * lpNorm D2u (pQ q) μ +
            36 * B_η * M_χ * lpNorm Du (pQ q) μ) * W := by simp; ring
      _ ≤ (ε * lpNorm D2u (pQ q) μ + 36 * B_η * M_χ * lpNorm Du (pQ q) μ) * W :=
          mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right hδ_pow
            lpNorm_nonneg_ds) le_rfl) hW_nn
  have hDpi_bd : ‖∑ j : Fin 3, ∫ x in ΩR, Dpi x j * v j x‖ ≤
      (ε * lpNorm Dpi (pQ q) μ + 36 * B_η * M_χ * lpNorm pi (pQ q) μ) * W := by
    have hj (j : Fin 3) : ‖∫ x in ΩR, Dpi x j * v j x‖ ≤
        (4 * B_η * (C_b * δ ^ (1 / q')) * lpNorm Dpi (pQ q) μ +
          4 * B_η * M_χ * lpNorm pi (pQ q) μ) * W := by
      have h1 := norm_integral_weakDeriv_mul_le hΩ hR hcompl hq hM_ge1 hχ hχ_01 hM_d j
        (hsol.2.2.2 j) hpi (memLp_coord_ds hDpi j) (hv_wk j) (hv_m_bd j).1 (hDv_m_bd j).1
        (hχ_sc (v j) (Dv j) (hv_wk j) (hv_m_bd j).1 (hDv_m_bd j).1)
      have h2 : C_b * δ ^ (1 / q') * lpNorm (fun x ↦ Dpi x j) (pQ q) μ +
          M_χ * lpNorm pi (pQ q) μ ≤
          C_b * δ ^ (1 / q') * lpNorm Dpi (pQ q) μ + M_χ * lpNorm pi (pQ q) μ :=
        add_le_add (mul_le_mul_of_nonneg_left (lpNorm_coord_le_ds hDpi j) hK_nn) le_rfl
      calc ‖∫ x in ΩR, Dpi x j * v j x‖
          ≤ (C_b * δ ^ (1 / q') * lpNorm Dpi (pQ q) μ + M_χ * lpNorm pi (pQ q) μ) *
              (4 * B_η * W) := h1.trans (mul_le_mul h2 (hv_tot j)
                (add_nonneg lpNorm_nonneg_ds lpNorm_nonneg_ds)
                (add_nonneg (mul_nonneg hK_nn lpNorm_nonneg_ds)
                  (mul_nonneg (by linarith) lpNorm_nonneg_ds)))
        _ = (4 * B_η * (C_b * δ ^ (1 / q')) * lpNorm Dpi (pQ q) μ +
              4 * B_η * M_χ * lpNorm pi (pQ q) μ) * W := by ring
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j : Fin 3, ‖∫ x in ΩR, Dpi x j * v j x‖
        ≤ ∑ _j : Fin 3, (4 * B_η * (C_b * δ ^ (1 / q')) * lpNorm Dpi (pQ q) μ +
            4 * B_η * M_χ * lpNorm pi (pQ q) μ) * W := Finset.sum_le_sum fun j _ ↦ hj j
      _ = (12 * B_η * C_b * δ ^ (1 / q') * lpNorm Dpi (pQ q) μ +
            12 * B_η * M_χ * lpNorm pi (pQ q) μ) * W := by simp; ring
      _ ≤ (ε * lpNorm Dpi (pQ q) μ + 36 * B_η * M_χ * lpNorm pi (pQ q) μ) * W := by
          have h12 : 12 * B_η * C_b * δ ^ (1 / q') ≤ ε := by
            have : 0 ≤ B_η * C_b * δ ^ (1 / q') := by positivity
            linarith
          have h12M : 12 * B_η * M_χ ≤ 36 * B_η * M_χ := by
            have : 0 ≤ B_η * M_χ := by positivity
            linarith
          exact mul_le_mul_of_nonneg_right (add_le_add
            (mul_le_mul_of_nonneg_right h12 lpNorm_nonneg_ds)
            (mul_le_mul_of_nonneg_right h12M lpNorm_nonneg_ds)) hW_nn
  rw [hdecomp]
  have htri : ‖(∑ j : Fin 3, ∫ x in ΩR, F x j * v j x) +
      (∑ j : Fin 3, ∑ k : Fin 3, ∫ x in ΩR, D2u x (j, k, k) * v j x) -
      (∑ j : Fin 3, ∫ x in ΩR, Dpi x j * v j x)‖ ≤
      ‖∑ j : Fin 3, ∫ x in ΩR, F x j * v j x‖ +
      ‖∑ j : Fin 3, ∑ k : Fin 3, ∫ x in ΩR, D2u x (j, k, k) * v j x‖ +
      ‖∑ j : Fin 3, ∫ x in ΩR, Dpi x j * v j x‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- Uniform-in-$s$ $|s|$-weighted $L^q(\mathbb{R}^3)$ dual bound for the Newtonian divergence
potential `newtonDivPot (locDiv η u)` of an interior-localized Stokes solution. -/
theorem exists_interior_divPot_dual_bound {Ω : Set Euclid3} {R q : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 < q)
    {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn (truncatedDomain Ω R) η) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, 0 < C_ε ∧
      ∀ (s : ℝ) (F u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C)
        (D2u : Euclid3 → Hess3C) (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
        IsDirichletStokesResolventOn ΩR q s F u Du D2u pi Dpi →
        MemLp F (ENNReal.ofReal q) μ → MemLp u (ENNReal.ofReal q) μ →
        MemLp Du (ENNReal.ofReal q) μ →
        MemLp D2u (ENNReal.ofReal q) μ →
        MemLp pi (ENNReal.ofReal q) μ → MemLp Dpi (ENNReal.ofReal q) μ →
        |s| * lpNorm (newtonDivPot (locDiv η u)) (ENNReal.ofReal q) volume ≤
          C₀ * lpNorm F (ENNReal.ofReal q) μ +
            ε * (lpNorm D2u (ENNReal.ofReal q) μ + lpNorm Dpi (ENNReal.ofReal q) μ) +
            C_ε * (lpNorm Du (ENNReal.ofReal q) μ + lpNorm pi (ENNReal.ofReal q) μ) := by
  intro ΩR μ
  have hopen : IsOpen ΩR := isOpen_truncatedDomain hΩ.isOpen R
  have hsub : ΩR ⊆ ball 0 R := truncatedDomain_subset_ball Ω R
  have hη_u : IsSmoothCompactSupportedOn Set.univ η := ⟨hη.1, hη.2.1, subset_univ _⟩
  obtain ⟨C_dp, hCdp_pos, hdp⟩ := newtonDivPot_dual_bound_wholeSpace hq hR
  obtain ⟨C₀', hC₀'_pos, hpair_all⟩ :=
    exists_stokes_dual_pairing_bound hΩ hR hcompl hq hη_u
  refine ⟨C_dp * C₀', by positivity, fun ε hε ↦ ?_⟩
  obtain ⟨C_ε', hCε'_pos, hpair_ε⟩ := hpair_all (ε / C_dp) (div_pos hε hCdp_pos)
  refine ⟨C_dp * C_ε', by positivity,
    fun s F u Du D2u pi Dpi hsol hF hu hDu hD2u hpi hDpi ↦ ?_⟩
  have hloc := interior_localized_stokes_wholeSpace (lam₀ := 0) hopen hR hsub hq hη hsol
    hF hu hDu hD2u hpi hDpi
  have hm_div : MemLp (locDiv η u) (pQ q) volume := hloc.2.2.2.2.2.2.2.1
  have hz_div : ∀ x, x ∉ tsupport η → locDiv η u x = 0 :=
    hloc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmean : ∫ x : Euclid3, locDiv η u x = 0 :=
    hloc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsupp : ∀ x : Euclid3, x ∉ ball 0 R → locDiv η u x = 0 := fun x hx ↦
    hz_div x fun hm ↦ hx (hsub (hη.2.2 hm))
  let A : ℝ := C₀' * lpNorm F (pQ q) μ +
    (ε / C_dp) * (lpNorm D2u (pQ q) μ + lpNorm Dpi (pQ q) μ) +
    C_ε' * (lpNorm Du (pQ q) μ + lpNorm pi (pQ q) μ)
  have hA_nn : 0 ≤ A := by
    have : 0 ≤ lpNorm F (pQ q) μ := lpNorm_nonneg_ds
    have : 0 ≤ lpNorm D2u (pQ q) μ := lpNorm_nonneg_ds
    have : 0 ≤ lpNorm Dpi (pQ q) μ := lpNorm_nonneg_ds
    have : 0 ≤ lpNorm Du (pQ q) μ := lpNorm_nonneg_ds
    have : 0 ≤ lpNorm pi (pQ q) μ := lpNorm_nonneg_ds
    positivity
  have hle := mul_abs_lpNorm_newtonDivPot_le (s := s) (A := A) hCdp_pos hA_nn hdp hm_div
    hsupp hmean fun φ hφ ↦ by
      have hDφ_c : Continuous (gradC1 φ) := (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).comp
        (continuous_pi fun k ↦ (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      have hφ_B : MemLp φ (pQ (qConj q)) (volume.restrict (ball 0 R)) :=
        memLp_continuous_ball_ds hφ.continuous
      have hDφ_B : MemLp (gradC1 φ) (pQ (qConj q)) (volume.restrict (ball 0 R)) :=
        memLp_continuous_ball_ds hDφ_c
      have hμ_le : μ ≤ volume.restrict (ball 0 R) := Measure.restrict_mono hsub le_rfl
      have hint_eq : ∫ y : Euclid3, locDiv η u y * φ y = ∫ y in ΩR, locDiv η u y * φ y :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
          rw [hz_div y fun hm ↦ hy (hη.2.2 hm), zero_mul]).symm
      rw [hint_eq]
      exact (hpair_ε s F u Du D2u pi Dpi hsol hF hu hDu hD2u hpi hDpi φ (gradC1 φ)
        (hasWeakGradScalarOn_of_contDiff_one hopen hφ) (hφ_B.mono_measure hμ_le)
        (hDφ_B.mono_measure hμ_le)).trans (mul_le_mul_of_nonneg_left
          (add_le_add (lpNorm_mono_measure_ds hμ_le hφ_B) (lpNorm_mono_measure_ds hμ_le hDφ_B))
          hA_nn)
  refine hle.trans_eq ?_
  dsimp only [A]; field_simp [hCdp_pos.ne']

/-- Uniform-in-$s$ $|s|$-weighted $L^q(\mathbb{R}^3_+)$ dual bound for the Newtonian divergence
potential of the even-reflected boundary-chart pullback of `locDiv η u`. -/
theorem exists_boundary_divPot_dual_bound {Ω : Set Euclid3} {R q : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 < q)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hρ : 0 < ρ) (hψ_cd : ContDiff ℝ 1 ψ)
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ →
      (z + Q y ∈ truncatedDomain Ω R ↔ ψ (tangentialCoord y) < verticalCoord y))
    {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn (ball z (ρ / 2)) η) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, 0 < C_ε ∧
      ∀ (s : ℝ) (F u : Euclid3 → Vec3C)
        (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C)
        (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
        IsDirichletStokesResolventOn ΩR q s F u Du D2u pi Dpi →
        MemLp F (ENNReal.ofReal q) μ →
        MemLp u (ENNReal.ofReal q) μ → MemLp Du (ENNReal.ofReal q) μ →
        MemLp D2u (ENNReal.ofReal q) μ → MemLp pi (ENNReal.ofReal q) μ →
        MemLp Dpi (ENNReal.ofReal q) μ →
        |s| * lpNorm (newtonDivPot (evenExtHs (fun y ↦ locDiv η u (chartF z Q ψ y))))
            (ENNReal.ofReal q) (volume.restrict halfSpace3) ≤
          C₀ * lpNorm F (ENNReal.ofReal q) μ +
            ε * (lpNorm D2u (ENNReal.ofReal q) μ + lpNorm Dpi (ENNReal.ofReal q) μ) +
            C_ε * (lpNorm Du (ENNReal.ofReal q) μ + lpNorm pi (ENNReal.ofReal q) μ) := by
  intro ΩR μ
  have hopen : IsOpen ΩR := isOpen_truncatedDomain hΩ.isOpen R
  have hsub : ΩR ⊆ ball 0 R := truncatedDomain_subset_ball Ω R
  have hq' : 1 < qConj q := (holderConjugate_of_one_lt hq).2.2
  have hη_u : IsSmoothCompactSupportedOn Set.univ η := ⟨hη.1, hη.2.1, subset_univ _⟩
  let cF := chartF z Q ψ; let cFinv := chartFinv z Q ψ
  let R₀ : ℝ := max (‖cFinv z‖ + ρ + 1) (‖cFinv 0‖ + 2 * R + 1)
  have hR₀ : 0 < R₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let B0 : Set Euclid3 := ball (0 : Euclid3) R₀
  have hFinv_lip : LipschitzWith 2 cFinv := lipschitz_chartFinv z Q hψ_cd hDψ_bd
  have hFinv_cd : ContDiff ℝ 1 cFinv := contDiff_one_chartFinv_ds z Q hψ_cd
  have hFinv_mp : MeasurePreserving cFinv volume volume := measurePreserving_chartFinv z Q hψ_cd
  have hRFinv_mp : MeasurePreserving (reflectHs3 ∘ cFinv) volume volume :=
    reflectHs3.measurePreserving.comp hFinv_mp
  have hmaps1 : MapsTo cFinv ΩR B0 := fun x hx ↦ by
    have hxR : ‖x‖ < R := by simpa [mem_ball_zero_iff] using hsub hx
    have hd : ‖cFinv x - cFinv 0‖ ≤ 2 * ‖x‖ := by
      simpa [dist_eq_norm] using hFinv_lip.dist_le_mul x 0
    have htri : ‖cFinv x‖ ≤ ‖cFinv 0‖ + ‖cFinv x - cFinv 0‖ := by
      simpa [sub_add_cancel] using
        (norm_add_le (cFinv x - cFinv 0) (cFinv 0)).trans_eq (add_comm ..)
    have hle : ‖cFinv 0‖ + 2 * R + 1 ≤ R₀ := le_max_right _ _
    simpa [B0, mem_ball_zero_iff] using (show ‖cFinv x‖ < R₀ by linarith)
  have hmaps2 : MapsTo (reflectHs3 ∘ cFinv) ΩR B0 := fun x hx ↦ by
    simpa [B0, mem_ball_zero_iff, reflectHs3.norm_map] using hmaps1 hx
  have hts_ball : tsupport η ⊆ ball z ρ := hη.2.2.trans (ball_subset_ball (by linarith))
  have hchart_not_ts (y : Euclid3) (hy : y ∉ B0) : cF y ∉ tsupport η := fun hm ↦ by
    have hfz : ‖cF y - z‖ < ρ / 2 := by simpa [mem_ball, dist_eq_norm] using hη.2.2 hm
    have hyR : R₀ ≤ ‖y‖ := by simpa [B0, mem_ball_zero_iff] using hy
    have hd : ‖cFinv (cF y) - cFinv z‖ ≤ 2 * ‖cF y - z‖ := by
      simpa [dist_eq_norm] using hFinv_lip.dist_le_mul (cF y) z
    have hcf : cFinv (cF y) = y := chartFinv_chartF z Q ψ y
    rw [hcf] at hd
    have htri : ‖y‖ ≤ ‖cFinv z‖ + ‖y - cFinv z‖ := by
      simpa [sub_add_cancel] using
        (norm_add_le (y - cFinv z) (cFinv z)).trans_eq (add_comm ..)
    have hle : ‖cFinv z‖ + ρ + 1 ≤ R₀ := le_max_left _ _
    linarith
  obtain ⟨C_dp, hCdp_pos, hdp⟩ := newtonDivPot_dual_bound_wholeSpace hq hR₀
  obtain ⟨_, _, hwhole⟩ := newtonDivPot_props_wholeSpace hq hR₀
  obtain ⟨C₀', hC₀'_pos, hpair_all⟩ :=
    exists_stokes_dual_pairing_bound hΩ hR hcompl hq hη_u
  refine ⟨36 * C_dp * C₀', by positivity, fun ε hε ↦ ?_⟩
  obtain ⟨C_ε', hCε'_pos, hpair_ε⟩ := hpair_all (ε / (36 * C_dp)) (by positivity)
  refine ⟨36 * C_dp * C_ε', by positivity,
    fun s F u Du D2u pi Dpi hsol hF hu hDu hD2u hpi hDpi ↦ ?_⟩
  have hloc := localized_stokes_on_domain (lam₀ := 0) hopen hR hsub hq hη_u hsol
    hF hu hDu hD2u hpi hDpi
  have hm_div : MemLp (locDiv η u) (pQ q) μ := hloc.2.2.2.2.2.2.2.2.2.1
  have hint_div : ∫ x in ΩR, locDiv η u x = 0 := hloc.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hdiv_zero (x : Euclid3) (hx : x ∉ tsupport η) : locDiv η u x = 0 := by
    simp only [locDiv_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_partialDerivReal_subset k η hm),
      Complex.ofReal_zero, zero_mul]
  let g : Euclid3 → ℂ := fun y ↦ locDiv η u (cF y)
  have hg_mem_hs : MemLp g (pQ q) (volume.restrict halfSpace3) :=
    (chartF_memLp_pullback hopen hψ_cd hmatch hts_ball hm_div hdiv_zero).1
  have hge_mem : MemLp (evenExtHs g) (pQ q) volume := (memLp_evenExtHs hq hg_mem_hs).1
  have hge_supp (y : Euclid3) (hy : y ∉ B0) : evenExtHs g y = 0 := by
    have hyr : reflectHs3 y ∉ B0 := by simpa [B0, mem_ball_zero_iff, reflectHs3.norm_map] using hy
    rw [evenExtHs_apply_ds]
    split_ifs <;> exact hdiv_zero _ (hchart_not_ts _ ‹_›)
  have hge_int : Integrable (evenExtHs g) volume := by
    have : IsFiniteMeasure (volume.restrict B0) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hi : Integrable (evenExtHs g) (volume.restrict B0) :=
      (hge_mem.mono_measure (Measure.restrict_le_self (s := B0))).integrable
        (ofReal_q_gt_one_ds hq).le
    refine ((integrable_indicator_iff measurableSet_ball).mpr hi).congr (Eventually.of_forall
      fun y ↦ ?_)
    by_cases hy : y ∈ B0
    · simp [B0, hy]
    · rw [Set.indicator_of_notMem hy, hge_supp y hy]
  have hge_pos (y : Euclid3) (hy : y ∈ halfSpace3) : evenExtHs g y = g y :=
    evenExtHs_of_pos g ((mem_halfSpace3_iff y).mp hy)
  have hge_ref (y : Euclid3) (hy : y ∈ halfSpace3) : evenExtHs g (reflectHs3 y) = g y := by
    rw [evenExtHs_apply_ds, reflectHs3_apply, reflectHs3_invol]
    simp [not_lt.mpr (neg_nonpos.mpr ((mem_halfSpace3_iff y).mp hy).le)]
  have hge_mean : ∫ y : Euclid3, evenExtHs g y = 0 := by
    rw [integral_univ_eq_hs_add_ref_ds hge_int,
      setIntegral_congr_fun measurableSet_halfSpace3 hge_pos,
      setIntegral_congr_fun measurableSet_halfSpace3 hge_ref,
      chartF_integral_eq hopen hψ_cd hmatch hts_ball hdiv_zero, hint_div, add_zero]
  have hG_mem : MemLp (newtonDivPot (evenExtHs g)) (pQ q) volume :=
    (hwhole (evenExtHs g) hge_mem hge_supp hge_mean).1
  let A : ℝ := C₀' * lpNorm F (pQ q) μ +
    (ε / (36 * C_dp)) * (lpNorm D2u (pQ q) μ + lpNorm Dpi (pQ q) μ) +
    C_ε' * (lpNorm Du (pQ q) μ + lpNorm pi (pQ q) μ)
  have hA_nn : 0 ≤ A := by
    have : 0 ≤ lpNorm F (pQ q) μ := lpNorm_nonneg_ds
    have : 0 ≤ lpNorm D2u (pQ q) μ := lpNorm_nonneg_ds
    have : 0 ≤ lpNorm Dpi (pQ q) μ := lpNorm_nonneg_ds
    have : 0 ≤ lpNorm Du (pQ q) μ := lpNorm_nonneg_ds
    have : 0 ≤ lpNorm pi (pQ q) μ := lpNorm_nonneg_ds
    positivity
  have hle_vol := mul_abs_lpNorm_newtonDivPot_le (s := s) (A := 36 * A) hCdp_pos
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 36) hA_nn) hdp hge_mem hge_supp hge_mean
    fun φ hφ ↦ by
      have hφ_B : MemLp φ (pQ (qConj q)) (volume.restrict B0) :=
        memLp_continuous_ball_ds hφ.continuous
      have hDφ_c : Continuous (gradC1 φ) := (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).comp
        (continuous_pi fun k ↦ (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      have hDφ_B : MemLp (gradC1 φ) (pQ (qConj q)) (volume.restrict B0) :=
        memLp_continuous_ball_ds hDφ_c
      let w (x : Euclid3) : ℂ := φ (cFinv x) + φ (reflectHs3 (cFinv x))
      have hw_cd : ContDiff ℝ 1 w :=
        (hφ.comp hFinv_cd).add
          (hφ.comp (reflectHs3.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
            hFinv_cd))
      have hpair_eq : ∫ y : Euclid3, evenExtHs g y * φ y =
          ∫ x in ΩR, locDiv η u x * w x := by
        have hmul_int : Integrable (fun y : Euclid3 ↦ evenExtHs g y * φ y) volume := by
          obtain ⟨Mφ, hMφ⟩ :=
            (isCompact_closedBall (0 : Euclid3) R₀).exists_bound_of_continuousOn
              hφ.continuous.continuousOn
          refine (hge_int.norm.const_mul (max Mφ 0)).mono'
            (hge_mem.aestronglyMeasurable.mul hφ.continuous.aestronglyMeasurable)
            (Eventually.of_forall fun y ↦ ?_)
          by_cases hy : y ∈ B0
          · rw [norm_mul, mul_comm (max Mφ 0)]
            exact mul_le_mul_of_nonneg_left ((hMφ y (ball_subset_closedBall hy)).trans
              (le_max_left _ _)) (norm_nonneg _)
          · simp [hge_supp y hy]
        have hi1 : IntegrableOn (fun y : Euclid3 ↦ g y * φ y) halfSpace3 volume :=
          hmul_int.integrableOn.congr_fun (fun y hy ↦ by dsimp only; rw [hge_pos y hy])
            measurableSet_halfSpace3
        have hi2 : IntegrableOn (fun y : Euclid3 ↦ g y * φ (reflectHs3 y)) halfSpace3 volume :=
          ((reflectHs3.measurePreserving.integrable_comp_emb
            reflectHs3.toHomeomorph.measurableEmbedding).mpr hmul_int).integrableOn.congr_fun
            (fun y hy ↦ by dsimp only [Function.comp_apply]; rw [hge_ref y hy])
            measurableSet_halfSpace3
        have hs1 : ∫ y in halfSpace3, evenExtHs g y * φ y = ∫ y in halfSpace3, g y * φ y :=
          setIntegral_congr_fun measurableSet_halfSpace3 fun y hy ↦ by rw [hge_pos y hy]
        have hs2 : ∫ y in halfSpace3, evenExtHs g (reflectHs3 y) * φ (reflectHs3 y) =
            ∫ y in halfSpace3, g y * φ (reflectHs3 y) :=
          setIntegral_congr_fun measurableSet_halfSpace3 fun y hy ↦ by rw [hge_ref y hy]
        rw [integral_univ_eq_hs_add_ref_ds hmul_int, hs1, hs2, ← integral_add hi1 hi2]
        have hrew : ∫ y in halfSpace3, (g y * φ y + g y * φ (reflectHs3 y)) =
            ∫ y in halfSpace3, locDiv η u (cF y) * w (cF y) :=
          setIntegral_congr_fun measurableSet_halfSpace3 fun y _ ↦ by
            simp only [g, w, cF, cFinv, chartFinv_chartF]; ring
        rw [hrew]
        exact chartF_integral_eq hopen hψ_cd hmatch hts_ball (f := fun x ↦ locDiv η u x * w x)
          fun x hx ↦ by rw [hdiv_zero x hx, zero_mul]
      obtain ⟨hw1_m, hw1_le⟩ :=
        memLp_and_lpNorm_comp_mp_ds measurableSet_ball hFinv_mp hmaps1 hφ_B
      obtain ⟨hw2_m, hw2_le⟩ :=
        memLp_and_lpNorm_comp_mp_ds measurableSet_ball hRFinv_mp hmaps2 hφ_B
      obtain ⟨hd1_m, hd1_le⟩ :=
        memLp_and_lpNorm_comp_mp_ds measurableSet_ball hFinv_mp hmaps1 hDφ_B
      obtain ⟨hd2_m, hd2_le⟩ :=
        memLp_and_lpNorm_comp_mp_ds measurableSet_ball hRFinv_mp hmaps2 hDφ_B
      have hw_m : MemLp w (pQ (qConj q)) μ := hw1_m.add hw2_m
      have hw_le : lpNorm w (pQ (qConj q)) μ ≤
          2 * lpNorm φ (pQ (qConj q)) (volume.restrict B0) :=
        (lpNorm_add_le_ds hq' hw1_m hw2_m).trans (by linarith)
      let gsum (x : Euclid3) : ℝ :=
        ‖gradC1 φ (cFinv x)‖ + ‖gradC1 φ (reflectHs3 (cFinv x))‖
      have hDw_pt (x : Euclid3) : ‖gradC1 w x‖ ≤ 18 * gsum x := by
        have hdFinv : DifferentiableAt ℝ cFinv x := hFinv_cd.differentiable one_ne_zero x
        have hfd_w : fderiv ℝ w x =
            (fderiv ℝ φ (cFinv x)).comp (fderiv ℝ cFinv x) +
            ((fderiv ℝ φ (reflectHs3 (cFinv x))).comp
              reflectHs3.toContinuousLinearEquiv.toContinuousLinearMap).comp (fderiv ℝ cFinv x) :=
          (((hφ.differentiable one_ne_zero (cFinv x)).hasFDerivAt.comp x hdFinv.hasFDerivAt).add
            (((hφ.differentiable one_ne_zero (reflectHs3 (cFinv x))).hasFDerivAt.comp (cFinv x)
              reflectHs3.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp x
              hdFinv.hasFDerivAt)).fderiv
        have hFinv_op : ‖fderiv ℝ cFinv x‖ ≤ 2 := by
          simpa using norm_fderiv_le_of_lipschitz ℝ hFinv_lip (x₀ := x)
        have hk (k : Fin 3) : ‖fderiv ℝ w x (e3 k)‖ ≤ 6 * gsum x := by
          rw [hfd_w, add_apply, comp_apply, comp_apply, comp_apply]
          have hve : ‖(fderiv ℝ cFinv x) (e3 k)‖ ≤ 2 :=
            (ContinuousLinearMap.le_opNorm _ _).trans (by
              rw [show ‖e3 k‖ = 1 by simp [e3], mul_one]; exact hFinv_op)
          have hve2 : ‖reflectHs3 ((fderiv ℝ cFinv x) (e3 k))‖ ≤ 2 := by
            rw [reflectHs3.norm_map]; exact hve
          have ht1 : ‖(fderiv ℝ φ (cFinv x)) ((fderiv ℝ cFinv x) (e3 k))‖ ≤
              6 * ‖gradC1 φ (cFinv x)‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              ((mul_le_mul (opNorm_le_three_norm_grad_ds _) hve (norm_nonneg _)
                (by positivity)).trans_eq (by ring))
          have ht2 : ‖(fderiv ℝ φ (reflectHs3 (cFinv x)))
              (reflectHs3 ((fderiv ℝ cFinv x) (e3 k)))‖ ≤
              6 * ‖gradC1 φ (reflectHs3 (cFinv x))‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              ((mul_le_mul (opNorm_le_three_norm_grad_ds _) hve2 (norm_nonneg _)
                (by positivity)).trans_eq (by ring))
          have hcoe : (reflectHs3.toContinuousLinearEquiv.toContinuousLinearMap)
              ((fderiv ℝ cFinv x) (e3 k)) = reflectHs3 ((fderiv ℝ cFinv x) (e3 k)) := rfl
          rw [hcoe]
          dsimp only [gsum]
          linarith [norm_add_le ((fderiv ℝ φ (cFinv x)) ((fderiv ℝ cFinv x) (e3 k)))
            ((fderiv ℝ φ (reflectHs3 (cFinv x))) (reflectHs3 ((fderiv ℝ cFinv x) (e3 k))))]
        exact (norm_toLp_le_sum_ds _).trans
          ((Finset.sum_le_sum fun k _ ↦ hk k).trans_eq (by simp; ring))
      have hDw_c : Continuous (gradC1 w) := (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).comp
        (continuous_pi fun k ↦ (hw_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      have hdom_m : MemLp (fun x ↦ (18 : ℝ) • gsum x) (pQ (qConj q)) μ :=
        (hd1_m.norm.add hd2_m.norm).const_smul (18 : ℝ)
      have hDw_m : MemLp (gradC1 w) (pQ (qConj q)) μ := hdom_m.mono' hDw_c.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by simpa only [smul_eq_mul] using hDw_pt x)
      have hDw_le : lpNorm (gradC1 w) (pQ (qConj q)) μ ≤
          36 * lpNorm (gradC1 φ) (pQ (qConj q)) (volume.restrict B0) := by
        have h1 : lpNorm (gradC1 w) (pQ (qConj q)) μ ≤
            18 * lpNorm gsum (pQ (qConj q)) μ := by
          have hel : eLpNorm (gradC1 w) (pQ (qConj q)) μ ≤
              eLpNorm (fun x ↦ (18 : ℝ) • gsum x) (pQ (qConj q)) μ :=
            eLpNorm_mono_ae hDw_c.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num),
                Real.norm_of_nonneg (by dsimp only [gsum]; positivity)]
              exact hDw_pt x)
          have hsc : eLpNorm (fun x ↦ (18 : ℝ) • gsum x) (pQ (qConj q)) μ =
              ENNReal.ofReal 18 * eLpNorm gsum (pQ (qConj q)) μ := by
            rw [← Real.eNorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 18)]
            exact eLpNorm_const_smul (18 : ℝ) gsum (pQ (qConj q)) μ
          have htr := ENNReal.toReal_mono (hsc ▸ hdom_m.eLpNorm_ne_top) (hel.trans_eq hsc)
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at htr
        have h2 : lpNorm gsum (pQ (qConj q)) μ ≤
            2 * lpNorm (gradC1 φ) (pQ (qConj q)) (volume.restrict B0) := by
          have ha := lpNorm_add_le_ds hq' hd1_m.norm hd2_m.norm
          have hn1 : lpNorm (fun x ↦ ‖(gradC1 φ ∘ cFinv) x‖) (pQ (qConj q)) μ =
              lpNorm (gradC1 φ ∘ cFinv) (pQ (qConj q)) μ :=
            congrArg ENNReal.toReal (eLpNorm_norm _ hd1_m.aestronglyMeasurable)
          have hn2 :
              lpNorm (fun x ↦ ‖(gradC1 φ ∘ (reflectHs3 ∘ cFinv)) x‖) (pQ (qConj q)) μ =
              lpNorm (gradC1 φ ∘ (reflectHs3 ∘ cFinv)) (pQ (qConj q)) μ :=
            congrArg ENNReal.toReal (eLpNorm_norm _ hd2_m.aestronglyMeasurable)
          rw [hn1, hn2] at ha
          exact ha.trans (by linarith)
        linarith
      rw [hpair_eq]
      have htot_w : lpNorm w (pQ (qConj q)) μ + lpNorm (gradC1 w) (pQ (qConj q)) μ ≤
          36 * (lpNorm φ (pQ (qConj q)) (volume.restrict B0) +
            lpNorm (gradC1 φ) (pQ (qConj q)) (volume.restrict B0)) := by
        have : 0 ≤ lpNorm φ (pQ (qConj q)) (volume.restrict B0) := lpNorm_nonneg_ds
        linarith
      exact (hpair_ε s F u Du D2u pi Dpi hsol hF hu hDu hD2u hpi hDpi w (gradC1 w)
        (hasWeakGradScalarOn_of_contDiff_one hopen hw_cd) hw_m hDw_m).trans
        ((mul_le_mul_of_nonneg_left htot_w hA_nn).trans_eq (by ring))
  calc |s| * lpNorm (newtonDivPot (evenExtHs g)) (pQ q) (volume.restrict halfSpace3)
      ≤ |s| * lpNorm (newtonDivPot (evenExtHs g)) (pQ q) volume :=
        mul_le_mul_of_nonneg_left (lpNorm_mono_measure_ds Measure.restrict_le_self hG_mem)
          (abs_nonneg s)
    _ ≤ C_dp * (36 * A) := hle_vol
    _ = 36 * C_dp * C₀' * lpNorm F (pQ q) μ +
          ε * (lpNorm D2u (pQ q) μ + lpNorm Dpi (pQ q) μ) +
          36 * C_dp * C_ε' * (lpNorm Du (pQ q) μ + lpNorm pi (pQ q) μ) := by
        dsimp only [A]; field_simp [hCdp_pos.ne']

end DualStokesTheorems

end TauCeti.PDE
