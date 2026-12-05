/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.BoundaryNeumann
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.NeumannCharts
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.SobolevBridge
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.TruncatedCompactness
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.Restriction

/-!
# Truncated-Domain Neumann Gluing and $H^2(\Omega_R)$ Existence

This file provides the foundational global Neumann gluing and Hilbert-space ($q = 2$) theory on
a bounded $C^{1,1}$ truncated exterior domain $\Omega_R = \Omega \cap B(0, R)$:

1. **Dual-witness & mean-subtraction helpers** (`dualWitness`, `dualWitness_props`,
   `lpNorm_le_of_dual_bound`, `subtract_mean_props`).
2. **Global partition-of-unity gluing** across `RotatedChart.exists_c11_partition_of_unity`,
   `NeumannCharts.interior_neumann_localize`, and `BoundaryNeumann.boundary_neumann_localize_*`,
   yielding `global_neumann_compat_any_lam` and `global_neumann_apriori_shift` for arbitrary
   $\lambda \in \mathbb{R}$.
3. **Lax-Milgram $H^1$ existence upgraded to $H^2(\Omega_R)$** for both the Neumann resolvent
   $(\lambda - \Delta) v = g$ ($\lambda > 0$, `exists_h2_neumann_resolvent_l2`) and the zero-mean
   pure Neumann problem $-\Delta v = g$ (`exists_h2_pure_neumann_l2`).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open PaperLib.Analysis.StokesOseenExterior.TruncatedStokes PaperLib.Analysis.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace RealInnerProductSpace

section TruncatedNeumannH1

private abbrev pQ (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal q

private abbrev qConj (q : ℝ) : ℝ := q / (q - 1)

private lemma qConj_gt_one {q : ℝ} (hq : 1 < q) : 1 < qConj q := by
  have h1 : 0 < q - 1 := by linarith
  rw [qConj, one_lt_div h1]; linarith

private lemma realHolderConj {q : ℝ} (hq : 1 < q) : Real.HolderConjugate q (qConj q) :=
  Real.holderConjugate_iff.mpr ⟨hq, by
    dsimp only [qConj]; field_simp [show q - 1 ≠ 0 by linarith]; ring⟩

private lemma holderConj_pQ {q : ℝ} (hq : 1 < q) :
    ENNReal.HolderConjugate (pQ q) (pQ (qConj q)) :=
  ⟨by
    rw [pQ, pQ, ← ENNReal.ofReal_inv_of_pos (by linarith),
      ← ENNReal.ofReal_inv_of_pos (div_pos (by linarith) (by linarith)),
      ← ENNReal.ofReal_add (by positivity) (by positivity), (realHolderConj hq).inv_add_inv_eq_one,
      ENNReal.ofReal_one, inv_one]⟩

private lemma fact_pQ_ge_one {q : ℝ} (hq : 1 ≤ q) : Fact ((1 : ℝ≥0∞) ≤ pQ q) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq⟩

private lemma isFiniteMeasure_truncated {Ω : Set Euclid3} {R : ℝ} :
    IsFiniteMeasure (volume.restrict (truncatedDomain Ω R)) :=
  isFiniteMeasure_restrict.mpr
    ((measure_mono (truncatedDomain_subset_ball Ω R)).trans_lt measure_ball_lt_top).ne

private lemma measure_truncated_pos {Ω : Set Euclid3} {R : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) :
    0 < (volume (truncatedDomain Ω R)).toReal := by
  have hopen : IsOpen (truncatedDomain Ω R) := isOpen_truncatedDomain hΩ.isOpen R
  have hne : (truncatedDomain Ω R).Nonempty := by
    rw [truncatedDomain_def]
    by_cases hempty : Ωᶜ = ∅
    · refine ⟨0, ?_, mem_ball_self hR⟩
      have hΩu : Ω = Set.univ := compl_empty_iff.mp hempty
      rw [hΩu]; trivial
    · have hne_c : Ωᶜ.Nonempty := nonempty_iff_ne_empty.mpr hempty
      have hcomp_c : IsCompact Ωᶜ :=
        isCompact_iff_isClosed_bounded.mpr
          ⟨hΩ.isOpen.isClosed_compl, isBounded_ball.subset hcompl⟩
      obtain ⟨x₀, hx₀, hmax⟩ := hcomp_c.exists_isMaxOn hne_c continuous_norm.continuousOn
      have hx₀_lt : ‖x₀‖ < R := by simpa [mem_ball_zero_iff] using hcompl hx₀
      let t : ℝ := (‖x₀‖ + R) / 2
      have ht_pos : 0 < t := by dsimp only [t]; linarith [norm_nonneg x₀]
      have ht_lt : t < R := by dsimp only [t]; linarith
      let z : Euclid3 := t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
      have he0 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by
        simp [EuclideanSpace.single]
      have hznorm : ‖z‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he0, mul_one]
      refine ⟨z, ?_, by rw [mem_ball_zero_iff, hznorm]; exact ht_lt⟩
      by_contra hz
      have hle : ‖z‖ ≤ ‖x₀‖ := hmax hz
      dsimp only [t] at hznorm; linarith
  have hlt : volume (truncatedDomain Ω R) < ⊤ :=
    (measure_mono (truncatedDomain_subset_ball Ω R)).trans_lt measure_ball_lt_top
  exact ENNReal.toReal_pos (hopen.measure_pos volume hne).ne' hlt.ne

private lemma memLp_piLp_apply {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Euclid3} {p : ℝ≥0∞} {f : Euclid3 → WithLp 2 (ι → E)}
    (hf : MemLp f p μ) (i : ι) : MemLp (fun x ↦ f x i) p μ :=
  (memLp_piLp_iff.mp hf) i

private lemma lpNorm_congr_ae {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {p : ℝ≥0∞} {f g : Euclid3 → E} (h : f =ᵐ[μ] g) : lpNorm f p μ = lpNorm g p μ := by
  simp only [lpNorm, eLpNorm_congr_ae h]

private lemma integrable_mul_conj {μ : Measure Euclid3} {q : ℝ} (hq : 1 < q)
    {f g : Euclid3 → ℂ} (hf : MemLp f (pQ q) μ) (hg : MemLp g (pQ (qConj q)) μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  have : ENNReal.HolderConjugate (pQ q) (pQ (qConj q)) := holderConj_pQ hq
  exact hf.integrable_mul hg

private lemma norm_integral_mul_le {μ : Measure Euclid3} {q : ℝ} (hq : 1 < q)
    {f g : Euclid3 → ℂ} (hf : MemLp f (pQ q) μ) (hg : MemLp g (pQ (qConj q)) μ) :
    ‖∫ x, f x * g x ∂μ‖ ≤ lpNorm f (pQ q) μ * lpNorm g (pQ (qConj q)) μ := by
  have hle : (∫⁻ x, ‖f x * g x‖ₑ ∂μ) ≤ eLpNorm f (pQ q) μ * eLpNorm g (pQ (qConj q)) μ := by
    have hq0 : (pQ q) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hq'0 : (pQ (qConj q)) ≠ 0 := (ENNReal.ofReal_pos.mpr (by
      have := qConj_gt_one hq; linarith)).ne'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq'0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by
        have := qConj_gt_one hq; linarith)]
    simpa only [eNorm_mul, Pi.mul_apply] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq μ (realHolderConj hq)
        hf.aestronglyMeasurable.eNorm hg.aestronglyMeasurable.eNorm
  have hne : eLpNorm f (pQ q) μ * eLpNorm g (pQ (qConj q)) μ ≠ ⊤ :=
    ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top
  calc ‖∫ x, f x * g x ∂μ‖
      ≤ ∫ x, ‖f x * g x‖ ∂μ := norm_integral_le_integral_norm _
    _ = (∫⁻ x, ‖f x * g x‖ₑ ∂μ).toReal :=
        integral_norm_eq_lintegral_eNorm (integrable_mul_conj hq hf hg).aestronglyMeasurable
    _ ≤ (eLpNorm f (pQ q) μ * eLpNorm g (pQ (qConj q)) μ).toReal := ENNReal.toReal_mono hne hle
    _ = lpNorm f (pQ q) μ * lpNorm g (pQ (qConj q)) μ := ENNReal.toReal_mul

private lemma lpNorm_add_le' {μ : Measure Euclid3} {q : ℝ} (hq : 1 ≤ q)
    {E : Type*} [NormedAddCommGroup E] {f g : Euclid3 → E}
    (hf : MemLp f (pQ q) μ) (hg : MemLp g (pQ q) μ) :
    lpNorm (fun x ↦ f x + g x) (pQ q) μ ≤ lpNorm f (pQ q) μ + lpNorm g (pQ q) μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQ q := (fact_pQ_ge_one hq).out
  have h : eLpNorm (f + g) (pQ q) μ ≤ eLpNorm f (pQ q) μ + eLpNorm g (pQ q) μ :=
    eLpNorm_add_le hp1
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    h).trans_eq (ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top)

private lemma lpNorm_sub_le' {μ : Measure Euclid3} {q : ℝ} (hq : 1 ≤ q)
    {E : Type*} [NormedAddCommGroup E] {f g : Euclid3 → E}
    (hf : MemLp f (pQ q) μ) (hg : MemLp g (pQ q) μ) :
    lpNorm (fun x ↦ f x - g x) (pQ q) μ ≤ lpNorm f (pQ q) μ + lpNorm g (pQ q) μ := by
  have heq : (fun x ↦ f x - g x) = fun x ↦ f x + (-g x) := by ext x; abel
  rw [heq]
  exact (lpNorm_add_le' hq hf hg.neg).trans_eq (by simp [lpNorm])

private lemma lpNorm_finsetSum_le {ι : Type*} {s : Finset ι} {μ : Measure Euclid3} {q : ℝ}
    (hq : 1 ≤ q) {E : Type*} [NormedAddCommGroup E] {f : ι → Euclid3 → E}
    (hf : ∀ i ∈ s, MemLp (f i) (pQ q) μ) :
    lpNorm (fun x ↦ ∑ i ∈ s, f i x) (pQ q) μ ≤ ∑ i ∈ s, lpNorm (f i) (pQ q) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lpNorm]
  | insert a s ha ih =>
    have hfa : MemLp (f a) (pQ q) μ := hf a (Finset.mem_insert_self a s)
    have hfs : MemLp (fun x ↦ ∑ i ∈ s, f i x) (pQ q) μ :=
      memLp_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha]
    exact (lpNorm_add_le' hq hfa hfs).trans
      (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma lpNorm_const_mul_eq {μ : Measure Euclid3} {q : ℝ} (c : ℂ) (f : Euclid3 → ℂ) :
    lpNorm (fun x ↦ c * f x) (pQ q) μ = ‖c‖ * lpNorm f (pQ q) μ := by
  rw [lpNorm, show (fun x ↦ c * f x) = c • f from rfl, eLpNorm_const_smul, ENNReal.toReal_mul,
    toReal_eNorm, lpNorm]

private lemma lpNorm_real_mul_le {μ : Measure Euclid3} {q B : ℝ} (hB : 0 ≤ B)
    {a : Euclid3 → ℝ} (ha_m : AEStronglyMeasurable a μ) (ha : ∀ᵐ x ∂μ, |a x| ≤ B)
    {f : Euclid3 → ℂ} (hf : MemLp f (pQ q) μ) :
    MemLp (fun x ↦ (a x : ℂ) * f x) (pQ q) μ ∧
      lpNorm (fun x ↦ (a x : ℂ) * f x) (pQ q) μ ≤ B * lpNorm f (pQ q) μ := by
  have hm : AEStronglyMeasurable (fun x ↦ (a x : ℂ) * f x) μ :=
    (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable ha_m).mul hf.aestronglyMeasurable
  have hle : eLpNorm (fun x ↦ (a x : ℂ) * f x) (pQ q) μ ≤
      ENNReal.ofReal B * eLpNorm f (pQ q) μ :=
    (eLpNorm_mono_ae (g := B • f) hm (ha.mono fun x hx ↦ by
      simp only [Pi.smul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul,
        abs_of_nonneg hB]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))).trans_eq (by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hB])
  refine ⟨hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top), ?_⟩
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] at htr

private lemma memLp_smooth_ofReal {D : Set Euclid3} {r : ℝ} {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    MemLp (fun x ↦ (φ x : ℂ)) (pQ r) (volume.restrict D) :=
  (Complex.ofRealCLM.comp_memLp'
    (hφ.2.1.continuous.memLp_of_hasCompactSupport hφ.1)).mono_measure Measure.restrict_le_self

/-! ### Section 1: $L^q$-Norm-Achieving Dual Witness and Mean Subtraction -/

/-- The canonical $L^{q'}$-dual witness $h(x) = \|v(x)\|^{q - 2} \overline{v(x)}$ achieving
$\int v h = \|v\|_q^q$ and $\|h\|_{q'} = \|v\|_q^{q - 1}$. -/
@[expose] def dualWitness (q : ℝ) (v : Euclid3 → ℂ) (x : Euclid3) : ℂ :=
  ((‖v x‖ ^ (q - 2) : ℝ) : ℂ) * starRingEnd ℂ (v x)

/-- Membership, $L^{q'}$-norm, and pairing identity for `dualWitness q v`. -/
theorem dualWitness_props {μ : Measure Euclid3} {q : ℝ} (hq : 1 < q)
    {v : Euclid3 → ℂ} (hv : MemLp v (ENNReal.ofReal q) μ) :
    MemLp (dualWitness q v) (ENNReal.ofReal (q / (q - 1))) μ ∧
    lpNorm (dualWitness q v) (ENNReal.ofReal (q / (q - 1))) μ =
      (lpNorm v (ENNReal.ofReal q) μ) ^ (q - 1) ∧
    ∫ x, v x * dualWitness q v x ∂μ = (((lpNorm v (ENNReal.ofReal q) μ) ^ q : ℝ) : ℂ) := by
  set h := dualWitness q v
  set q' := qConj q
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hq'0 : 0 < q' := div_pos hq0 hq1
  have hq'1 : (q - 1) * q' = q := by dsimp only [q']; field_simp [hq1.ne']
  have hnorm_pt (x : Euclid3) : ‖h x‖ = ‖v x‖ ^ (q - 1) := by
    dsimp only [h, dualWitness]
    by_cases hvx : v x = 0
    · simp [hvx, Real.zero_rpow hq1.ne']
    · have hpos : 0 < ‖v x‖ := norm_pos_iff.mpr hvx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _),
        RCLike.norm_conj, ← Real.rpow_add_one hpos.ne']
      ring_nf
  have hprod_pt (x : Euclid3) : v x * h x = ((‖v x‖ ^ q : ℝ) : ℂ) := by
    dsimp only [h, dualWitness]
    by_cases hvx : v x = 0
    · simp [hvx, Real.zero_rpow hq0.ne']
    · have hpos : 0 < ‖v x‖ := norm_pos_iff.mpr hvx
      have hmul : v x * starRingEnd ℂ (v x) = ((‖v x‖ ^ (2 : ℝ) : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Real.rpow_two]
      calc v x * (((‖v x‖ ^ (q - 2) : ℝ) : ℂ) * starRingEnd ℂ (v x))
          = ((‖v x‖ ^ (q - 2) : ℝ) : ℂ) * (v x * starRingEnd ℂ (v x)) := by ring
        _ = ((‖v x‖ ^ (q - 2) * ‖v x‖ ^ (2 : ℝ) : ℝ) : ℂ) := by rw [hmul]; push_cast; rfl
        _ = ((‖v x‖ ^ q : ℝ) : ℂ) := by rw [← Real.rpow_add hpos]; congr 2; ring
  have hm_h : AEStronglyMeasurable h μ :=
    (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
      (hv.aestronglyMeasurable.norm.aemeasurable.pow_const (q - 2)).aestronglyMeasurable).mul
      (Complex.conjCLE.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
  have hlint : ∫⁻ x, ‖h x‖ₑ ^ q' ∂μ = ∫⁻ x, ‖v x‖ₑ ^ q ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm, hnorm_pt x,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq1.le, ← ENNReal.rpow_mul, hq'1]
  have hpq_ne0 : pQ q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hpq'_ne0 : pQ q' ≠ 0 := (ENNReal.ofReal_pos.mpr hq'0).ne'
  have heLp_v : eLpNorm v (pQ q) μ = (∫⁻ x, ‖v x‖ₑ ^ q ∂μ) ^ (1 / q) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpq_ne0 ENNReal.ofReal_ne_top
      hv.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
  have heLp_h : eLpNorm h (pQ q') μ = (eLpNorm v (pQ q) μ) ^ (q - 1) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpq'_ne0 ENNReal.ofReal_ne_top hm_h,
      ENNReal.toReal_ofReal hq'0.le, hlint, heLp_v, ← ENNReal.rpow_mul]
    congr 1; dsimp only [q']; field_simp [hq0.ne', hq1.ne']
  have hmem_h : MemLp h (pQ q') μ := by
    change eLpNorm h (pQ q') μ < ⊤
    rw [heLp_h]
    exact lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg hq1.le hv.eLpNorm_ne_top)
  have hnorm_h : lpNorm h (pQ q') μ = (lpNorm v (pQ q) μ) ^ (q - 1) := by
    rw [lpNorm, lpNorm, heLp_h, ENNReal.toReal_rpow]
  have hint_eq : ∫ x, v x * h x ∂μ = (((lpNorm v (pQ q) μ) ^ q : ℝ) : ℂ) := by
    simp_rw [hprod_pt]
    have hnn : ∀ x, 0 ≤ ‖v x‖ ^ q := fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hint_r : Integrable (fun x ↦ ‖v x‖ ^ q) μ := by
      have hi := (integrable_mul_conj hq hv hmem_h).re
      simpa only [hprod_pt, RCLike.re_to_complex, Complex.ofReal_re] using hi
    have hcomp : ∫ x, ((‖v x‖ ^ q : ℝ) : ℂ) ∂μ = ((∫ x, ‖v x‖ ^ q ∂μ : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint_r
    rw [hcomp]
    congr 1
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hint_r.aestronglyMeasurable]
    have hlint_eq : ∫⁻ x, ENNReal.ofReal (‖v x‖ ^ q) ∂μ = (eLpNorm v (pQ q) μ) ^ q := by
      rw [heLp_v, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      refine lintegral_congr fun x ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le, ofReal_norm]
    rw [hlint_eq, lpNorm, ENNReal.toReal_rpow]
  exact ⟨hmem_h, hnorm_h, hint_eq⟩

/-- Duality bound criterion: if `‖∫ v * dualWitness q v‖ ≤ M * ‖dualWitness q v‖_{q'}` then
`‖v‖_q ≤ M`. -/
theorem lpNorm_le_of_dual_bound {μ : Measure Euclid3} {q M : ℝ} (hq : 1 < q) (hM : 0 ≤ M)
    {v : Euclid3 → ℂ} (hv : MemLp v (ENNReal.ofReal q) μ)
    (hbd : ‖∫ x, v x * dualWitness q v x ∂μ‖ ≤
      M * lpNorm (dualWitness q v) (ENNReal.ofReal (q / (q - 1))) μ) :
    lpNorm v (ENNReal.ofReal q) μ ≤ M := by
  obtain ⟨_, hnh, hint⟩ := dualWitness_props hq hv
  set t := lpNorm v (ENNReal.ofReal q) μ
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  rw [hint, hnh, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg ht0 _)] at hbd
  by_cases htz : t = 0
  · linarith
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htz)
    have hrp : t ^ q = t * t ^ (q - 1) := by
      rw [← Real.rpow_one_add' ht0 (by linarith : 1 + (q - 1) ≠ 0)]; congr 1; ring
    rw [hrp] at hbd
    exact le_of_mul_le_mul_right hbd (Real.rpow_pos_of_pos htpos _)

/-- Subtracting the spatial mean over $\Omega_R$ yields a zero-mean $L^q(\Omega_R)$ function with
$L^q$-norm at most $2 \|f\|_{L^q(\Omega_R)}$. -/
theorem subtract_mean_props {Ω : Set Euclid3} {R q : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 < q)
    {f : Euclid3 → ℂ} (hf : MemLp f (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R))) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    let c : ℂ := ((volume ΩR).toReal : ℂ)⁻¹ * ∫ x in ΩR, f x
    let f₀ : Euclid3 → ℂ := fun x ↦ f x - c
    IsZeroMeanOn ΩR f₀ ∧ MemLp f₀ (ENNReal.ofReal q) μ ∧
      lpNorm f₀ (ENNReal.ofReal q) μ ≤ 2 * lpNorm f (ENNReal.ofReal q) μ := by
  intro ΩR μ c f₀
  have : IsFiniteMeasure μ := isFiniteMeasure_truncated
  have hvol_pos : 0 < (volume ΩR).toReal := measure_truncated_pos hΩ hR hcompl
  have hμ_ne0 : μ ≠ 0 := by
    intro h0
    have h1 : (volume ΩR).toReal = 0 := by
      rw [← Measure.restrict_apply_univ (μ := volume) (s := ΩR)]
      change (μ Set.univ).toReal = 0
      rw [h0]; simp
    linarith
  have hvol_ne : ((volume ΩR).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvol_pos.ne'
  have hfi : Integrable f μ := hf.integrable (fact_pQ_ge_one hq.le).out
  have hzm : IsZeroMeanOn ΩR f₀ := by
    refine isZeroMeanOn_iff.mpr ⟨hfi.sub (integrable_const c), ?_⟩
    rw [integral_sub hfi (integrable_const c), integral_const]
    change (∫ x in ΩR, f x) - (volume.restrict ΩR).real Set.univ • c = 0
    rw [Measure.real, Measure.restrict_apply_univ, Complex.real_smul]
    dsimp only [c]; rw [← mul_assoc, mul_inv_cancel₀ hvol_ne, one_mul, sub_self]
  have hc_m : MemLp (fun _ : Euclid3 ↦ c) (pQ q) μ := memLp_const c
  have hf₀_m : MemLp f₀ (pQ q) μ := hf.sub hc_m
  have hq0 : 0 < q := by linarith
  have hc_norm : lpNorm (fun _ : Euclid3 ↦ c) (pQ q) μ ≤ lpNorm f (pQ q) μ := by
    have h1 : lpNorm (fun _ : Euclid3 ↦ c) (pQ q) μ = ‖c‖ * (volume ΩR).toReal ^ (1 / q) := by
      rw [lpNorm, eLpNorm_const c (ENNReal.ofReal_pos.mpr hq0).ne' hμ_ne0,
        Measure.restrict_apply_univ, ENNReal.toReal_mul, toReal_eNorm,
        ENNReal.toReal_ofReal hq0.le, ← ENNReal.toReal_rpow, one_div]
    have h1m : MemLp (fun _ : Euclid3 ↦ (1 : ℂ)) (pQ (qConj q)) μ := memLp_const 1
    have h1n : lpNorm (fun _ : Euclid3 ↦ (1 : ℂ)) (pQ (qConj q)) μ =
        (volume ΩR).toReal ^ (1 / qConj q) := by
      rw [lpNorm, eLpNorm_const (1 : ℂ) (ENNReal.ofReal_pos.mpr (by
        have := qConj_gt_one hq; linarith)).ne' hμ_ne0,
        Measure.restrict_apply_univ, ENNReal.toReal_mul, toReal_eNorm, norm_one, one_mul,
        ENNReal.toReal_ofReal (by have := qConj_gt_one hq; linarith), ← ENNReal.toReal_rpow,
        one_div]
    have hint_bd : ‖∫ x in ΩR, f x‖ ≤ lpNorm f (pQ q) μ * (volume ΩR).toReal ^ (1 / qConj q) := by
      have h := norm_integral_mul_le hq hf h1m
      simp only [mul_one] at h; rwa [h1n] at h
    have hexp : 1 / qConj q + 1 / q = 1 := by
      dsimp only [qConj]; field_simp [hq0.ne', show q - 1 ≠ 0 by linarith]; ring
    rw [h1]
    calc ‖c‖ * (volume ΩR).toReal ^ (1 / q)
        = (volume ΩR).toReal⁻¹ * ‖∫ x in ΩR, f x‖ * (volume ΩR).toReal ^ (1 / q) := by
            simp [c, abs_of_pos hvol_pos]
      _ ≤ (volume ΩR).toReal⁻¹ * (lpNorm f (pQ q) μ * (volume ΩR).toReal ^ (1 / qConj q)) *
            (volume ΩR).toReal ^ (1 / q) := by gcongr
      _ = lpNorm f (pQ q) μ * ((volume ΩR).toReal⁻¹ *
            ((volume ΩR).toReal ^ (1 / qConj q) * (volume ΩR).toReal ^ (1 / q))) := by ring
      _ = lpNorm f (pQ q) μ := by
            rw [← Real.rpow_add hvol_pos, hexp, Real.rpow_one, inv_mul_cancel₀ hvol_pos.ne',
              mul_one]
  refine ⟨hzm, hf₀_m, ?_⟩
  have hsub := lpNorm_sub_le' hq.le hf hc_m
  linarith

/-! ### Section 2: Partition-of-Unity Gluing and Global Shifted Neumann Estimates -/

/-- Shifting the spectral parameter $\lambda \mapsto \lambda'$ in `IsTruncatedNeumannResolvent`
for any $W^{1,q}$ solution with $g \in L^q$. -/
theorem isTruncatedNeumannResolvent_shift {D : Set Euclid3} {q lam lam' : ℝ} (hq : 1 < q)
    {g v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (hsol : IsTruncatedNeumannResolvent D lam g v Dv)
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict D))
    (hv : MemLp v (ENNReal.ofReal q) (volume.restrict D))
    (hDv : MemLp Dv (ENNReal.ofReal q) (volume.restrict D)) :
    IsTruncatedNeumannResolvent D lam' (fun x ↦ g x + ((lam' - lam : ℝ) : ℂ) * v x) v Dv := by
  refine ⟨hsol.isOpen, hsol.hasWeakGrad, (hg.add (hv.const_mul _)).locallyIntegrable
    (fact_pQ_ge_one hq.le).out, hsol.locallyIntegrable_v, hsol.locallyIntegrable_Dv, fun φ hφ ↦ ?_⟩
  set μ := volume.restrict D; have h1 := hsol.weak_eq φ hφ
  have hi_v : Integrable (fun x ↦ v x * (φ x : ℂ)) μ :=
    integrable_mul_conj hq hv (memLp_smooth_ofReal hφ)
  have hi_g : Integrable (fun x ↦ g x * (φ x : ℂ)) μ :=
    integrable_mul_conj hq hg (memLp_smooth_ofReal hφ)
  have hi_Dv : Integrable (fun x ↦ ∑ k : Fin 3, Dv x k * (partialDerivReal k φ x : ℂ)) μ :=
    integrable_finsetSum Finset.univ fun k _ ↦
      integrable_mul_conj hq (memLp_piLp_apply hDv k)
        (memLp_smooth_ofReal (hφ.partialDerivReal k))
  have hlhs : (∫ x in D, ((lam' : ℂ) * v x * (φ x : ℂ) +
        ∑ k : Fin 3, Dv x k * (partialDerivReal k φ x : ℂ))) =
      (∫ x in D, ((lam : ℂ) * v x * (φ x : ℂ) +
        ∑ k : Fin 3, Dv x k * (partialDerivReal k φ x : ℂ))) +
      ((lam' - lam : ℝ) : ℂ) * ∫ x in D, v x * (φ x : ℂ) := by
    have hiL : Integrable (fun x ↦ (lam : ℂ) * v x * (φ x : ℂ) +
        ∑ k : Fin 3, Dv x k * (partialDerivReal k φ x : ℂ)) μ :=
      ((hi_v.const_mul (lam : ℂ)).congr (Eventually.of_forall fun x ↦ by ring)).add hi_Dv
    rw [← integral_const_mul, ← integral_add hiL (hi_v.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by push_cast; ring)
  have hrhs : ∫ x in D, (g x + ((lam' - lam : ℝ) : ℂ) * v x) * (φ x : ℂ) =
      (∫ x in D, g x * (φ x : ℂ)) + ((lam' - lam : ℝ) : ℂ) * ∫ x in D, v x * (φ x : ℂ) := by
    rw [← integral_const_mul, ← integral_add hi_g (hi_v.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [hlhs, hrhs, h1]

/-- Linearity (difference) of `IsTruncatedNeumannResolvent` for $W^{1,q}$ solutions. -/
theorem isTruncatedNeumannResolvent_sub {D : Set Euclid3} {q lam : ℝ} (hq : 1 < q)
    {g₁ g₂ v₁ v₂ : Euclid3 → ℂ} {Dv₁ Dv₂ : Euclid3 → Vec3C}
    (h1 : IsTruncatedNeumannResolvent D lam g₁ v₁ Dv₁)
    (h2 : IsTruncatedNeumannResolvent D lam g₂ v₂ Dv₂)
    (hg₁ : MemLp g₁ (ENNReal.ofReal q) (volume.restrict D))
    (hg₂ : MemLp g₂ (ENNReal.ofReal q) (volume.restrict D))
    (hv₁ : MemLp v₁ (ENNReal.ofReal q) (volume.restrict D))
    (hv₂ : MemLp v₂ (ENNReal.ofReal q) (volume.restrict D))
    (hDv₁ : MemLp Dv₁ (ENNReal.ofReal q) (volume.restrict D))
    (hDv₂ : MemLp Dv₂ (ENNReal.ofReal q) (volume.restrict D)) :
    IsTruncatedNeumannResolvent D lam (fun x ↦ g₁ x - g₂ x)
      (fun x ↦ v₁ x - v₂ x) (fun x ↦ Dv₁ x - Dv₂ x) := by
  have hp1 := (fact_pQ_ge_one hq.le).out; refine ⟨h1.isOpen, fun k ↦ (h1.hasWeakGrad k).sub
    (h2.hasWeakGrad k), (hg₁.sub hg₂).locallyIntegrable hp1, (hv₁.sub hv₂).locallyIntegrable hp1,
    (hDv₁.sub hDv₂).locallyIntegrable hp1, fun φ hφ ↦ ?_⟩
  set μ := volume.restrict D
  have hi_l {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
      (hv : MemLp v (pQ q) μ) (hDv : MemLp Dv (pQ q) μ) :
      Integrable (fun x ↦ (lam : ℂ) * v x * (φ x : ℂ) +
        ∑ k : Fin 3, Dv x k * (partialDerivReal k φ x : ℂ)) μ :=
    ((integrable_mul_conj hq hv (memLp_smooth_ofReal hφ)).const_mul _).congr
      (Eventually.of_forall fun x ↦ by ring) |>.add
      (integrable_finsetSum Finset.univ fun k _ ↦
        integrable_mul_conj hq (memLp_piLp_apply hDv k)
          (memLp_smooth_ofReal (hφ.partialDerivReal k)))
  have hsub_l : (fun x ↦ (lam : ℂ) * (v₁ x - v₂ x) * (φ x : ℂ) +
      ∑ k : Fin 3, (Dv₁ x - Dv₂ x) k * (partialDerivReal k φ x : ℂ)) =
      fun x ↦ ((lam : ℂ) * v₁ x * (φ x : ℂ) + ∑ k : Fin 3, Dv₁ x k * (partialDerivReal k φ x : ℂ)) -
        ((lam : ℂ) * v₂ x * (φ x : ℂ) + ∑ k : Fin 3, Dv₂ x k * (partialDerivReal k φ x : ℂ)) := by
    ext x; simp only [PiLp.sub_apply, Fin.sum_univ_three]; ring
  have hsub_r : (fun x ↦ (g₁ x - g₂ x) * (φ x : ℂ)) =
      fun x ↦ g₁ x * (φ x : ℂ) - g₂ x * (φ x : ℂ) := by ext x; ring
  rw [hsub_l, hsub_r, integral_sub (hi_l hv₁ hDv₁) (hi_l hv₂ hDv₂),
    integral_sub (integrable_mul_conj hq hg₁ (memLp_smooth_ofReal hφ))
      (integrable_mul_conj hq hg₂ (memLp_smooth_ofReal hφ)), h1.weak_eq φ hφ, h2.weak_eq φ hφ]

private lemma hasWeakSpatialGradVec_finsetSum {D : Set Euclid3} {ι : Type*} (s : Finset ι)
    {u : ι → Euclid3 → Vec3C} {Du : ι → Euclid3 → Mat3C}
    (h : ∀ i ∈ s, HasWeakSpatialGradVec D (u i) (Du i)) :
    HasWeakSpatialGradVec D (fun x ↦ ∑ i ∈ s, u i x) (fun x ↦ ∑ i ∈ s, Du i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j l
    have h0 : HasComplexMultiIndexWeakDeriv D (unitMultiIndex l) (fun _ ↦ (0 : ℂ))
        (fun _ ↦ (0 : ℂ)) :=
      ⟨hasMultiIndexWeakDeriv_zero_fun D (unitMultiIndex l),
        hasMultiIndexWeakDeriv_zero_fun D (unitMultiIndex l)⟩
    simpa only [Finset.sum_empty, PiLp.zero_apply] using h0
  | insert a s ha ih =>
    intro j l
    have hadd := (h a (Finset.mem_insert_self a s) j l).add
      (ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)) j l)
    have hfn : ∀ x, (u a x j + (∑ i ∈ s, u i x) j) = (∑ i ∈ insert a s, u i x) j := fun x ↦ by
      rw [Finset.sum_insert ha]; rfl
    have hgr : ∀ x, (Du a x (j, l) + (∑ i ∈ s, Du i x) (j, l)) =
        (∑ i ∈ insert a s, Du i x) (j, l) := fun x ↦ by
      rw [Finset.sum_insert ha]; rfl
    exact ⟨⟨LocallyIntegrableOn.congr (Eventually.of_forall fun x ↦ congrArg Complex.re (hfn x))
          hadd.1.1,
        LocallyIntegrableOn.congr (Eventually.of_forall fun x ↦ congrArg Complex.re (hgr x))
          hadd.1.2.1,
        fun φ hφ ↦ (integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only [Pi.add_apply]; rw [← hfn x])).trans ((hadd.1.2.2 φ hφ).trans
          (congrArg _ (integral_congr_ae (Eventually.of_forall fun x ↦ by
            dsimp only [Pi.add_apply]; rw [hgr x]))))⟩,
      ⟨LocallyIntegrableOn.congr (Eventually.of_forall fun x ↦ congrArg Complex.im (hfn x))
          hadd.2.1,
        LocallyIntegrableOn.congr (Eventually.of_forall fun x ↦ congrArg Complex.im (hgr x))
          hadd.2.2.1,
        fun φ hφ ↦ (integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only [Pi.add_apply]; rw [← hfn x])).trans ((hadd.2.2.2 φ hφ).trans
          (congrArg _ (integral_congr_ae (Eventually.of_forall fun x ↦ by
            dsimp only [Pi.add_apply]; rw [hgr x]))))⟩⟩

private lemma glue_partition_of_unity_hess {D : Set Euclid3} (hD : IsOpen D) {q : ℝ} (hq : 1 ≤ q)
    {N : ℕ} {η₀ : Euclid3 → ℝ} {η : Fin N → Euclid3 → ℝ}
    (hη₀ : ContDiff ℝ ∞ η₀) (hη : ∀ i, ContDiff ℝ ∞ (η i))
    (hsum1 : ∀ x ∈ closure D, η₀ x + ∑ i : Fin N, η i x = 1)
    {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    {D2w₀ : Euclid3 → Mat3C} {D2w : Fin N → Euclid3 → Mat3C}
    (h0_wk : HasWeakSpatialGradVec D
      (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
        (η₀ x : ℂ) * Dv x k + v x * (partialDerivReal k η₀ x : ℂ)) D2w₀)
    (hi_wk : ∀ i : Fin N, HasWeakSpatialGradVec D
      (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
        (η i x : ℂ) * Dv x k + v x * (partialDerivReal k (η i) x : ℂ)) (D2w i))
    (h0_m : MemLp D2w₀ (pQ q) (volume.restrict D))
    (hi_m : ∀ i : Fin N, MemLp (D2w i) (pQ q) (volume.restrict D)) :
    let μ := volume.restrict D
    let D2v : Euclid3 → Mat3C := fun x ↦ D2w₀ x + ∑ i : Fin N, D2w i x
    HasWeakSpatialGradVec D Dv D2v ∧ MemLp D2v (pQ q) μ ∧
      lpNorm D2v (pQ q) μ ≤ lpNorm D2w₀ (pQ q) μ + ∑ i : Fin N, lpNorm (D2w i) (pQ q) μ ∧
      (∀ x ∈ D, v x = (η₀ x : ℂ) * v x + ∑ i : Fin N, (η i x : ℂ) * v x) ∧
      (∀ x ∈ D, Dv x = (WithLp.toLp 2 fun k : Fin 3 ↦
          (η₀ x : ℂ) * Dv x k + v x * (partialDerivReal k η₀ x : ℂ)) +
        ∑ i : Fin N, WithLp.toLp 2 fun k : Fin 3 ↦
          (η i x : ℂ) * Dv x k + v x * (partialDerivReal k (η i) x : ℂ)) := by
  intro μ D2v
  have hsum_d (x : Euclid3) (hx : x ∈ D) (k : Fin 3) :
      partialDerivReal k η₀ x + ∑ i : Fin N, partialDerivReal k (η i) x = 0 := by
    have hev : (fun y ↦ η₀ y + ∑ i : Fin N, η i y) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hD.mem_nhds hx] with y hy
      exact hsum1 y (subset_closure hy)
    have hd0 : DifferentiableAt ℝ η₀ x := (hη₀.differentiable (by simp)) x
    have hdi (i : Fin N) : DifferentiableAt ℝ (η i) x := ((hη i).differentiable (by simp)) x
    have hfd_sum : HasFDerivAt (fun y ↦ η₀ y + ∑ i : Fin N, η i y)
        (fderiv ℝ η₀ x + ∑ i : Fin N, fderiv ℝ (η i) x) x :=
      hd0.hasFDerivAt.add (HasFDerivAt.fun_sum fun i _ ↦ (hdi i).hasFDerivAt)
    have hfd_zero : fderiv ℝ η₀ x + ∑ i : Fin N, fderiv ℝ (η i) x = 0 := by
      rw [← hfd_sum.fderiv, hev.fderiv_eq, fderiv_const_apply]
    have happ := congrArg (fun L : Euclid3 →L[ℝ] ℝ ↦ L (EuclideanSpace.single k 1)) hfd_zero
    rw [FunLike.coe_add, FunLike.coe_sum, Pi.add_apply, Finset.sum_apply,
      zero_apply] at happ
    simpa only [partialDerivReal_apply] using happ
  have hv_eq (x : Euclid3) (hx : x ∈ D) :
      v x = (η₀ x : ℂ) * v x + ∑ i : Fin N, (η i x : ℂ) * v x := by
    have h1 := hsum1 x (subset_closure hx)
    rw [← Finset.sum_mul, ← add_mul]
    have hcast : ((η₀ x : ℂ) + ∑ i : Fin N, (η i x : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, ← Complex.ofReal_add, h1, Complex.ofReal_one]
    rw [hcast, one_mul]
  have hDv_eq (x : Euclid3) (hx : x ∈ D) :
      Dv x = (WithLp.toLp 2 fun k : Fin 3 ↦
          (η₀ x : ℂ) * Dv x k + v x * (partialDerivReal k η₀ x : ℂ)) +
        ∑ i : Fin N, WithLp.toLp 2 fun k : Fin 3 ↦
          (η i x : ℂ) * Dv x k + v x * (partialDerivReal k (η i) x : ℂ) := by
    ext k
    simp only [PiLp.add_apply]
    have hsum_comp : (∑ i : Fin N, (WithLp.toLp 2 fun k' : Fin 3 ↦
        (η i x : ℂ) * Dv x k' + v x * (partialDerivReal k' (η i) x : ℂ))) k =
        ∑ i : Fin N, ((η i x : ℂ) * Dv x k + v x * (partialDerivReal k (η i) x : ℂ)) := by
      induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    rw [hsum_comp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have h1 : (η₀ x : ℂ) + ∑ i : Fin N, (η i x : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, ← Complex.ofReal_add, hsum1 x (subset_closure hx),
        Complex.ofReal_one]
    have h0 : (partialDerivReal k η₀ x : ℂ) +
        ∑ i : Fin N, (partialDerivReal k (η i) x : ℂ) = 0 := by
      rw [← Complex.ofReal_sum, ← Complex.ofReal_add, hsum_d x hx k, Complex.ofReal_zero]
    calc Dv x k = 1 * Dv x k + v x * 0 := by ring
      _ = ((η₀ x : ℂ) + ∑ i : Fin N, (η i x : ℂ)) * Dv x k +
          v x * ((partialDerivReal k η₀ x : ℂ) +
            ∑ i : Fin N, (partialDerivReal k (η i) x : ℂ)) := by
          rw [h1, h0]
      _ = _ := by ring
  let Dw₀ : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
    (η₀ x : ℂ) * Dv x k + v x * (partialDerivReal k η₀ x : ℂ)
  let Dwi : Fin N → Euclid3 → Vec3C := fun i x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
    (η i x : ℂ) * Dv x k + v x * (partialDerivReal k (η i) x : ℂ)
  have hsum_wk := hasWeakSpatialGradVec_finsetSum Finset.univ fun i _ ↦ hi_wk i
  have htot_wk : HasWeakSpatialGradVec D (fun x ↦ Dw₀ x + ∑ i : Fin N, Dwi i x) D2v :=
    fun j l ↦ (h0_wk j l).add (hsum_wk j l)
  have hDv_wk : HasWeakSpatialGradVec D Dv D2v := fun j l ↦ by
    have hae : (fun x ↦ (Dw₀ x + ∑ i : Fin N, Dwi i x) j) =ᵐ[μ] (fun x ↦ Dv x j) :=
      (ae_restrict_iff' hD.measurableSet).mpr (Eventually.of_forall fun x hx ↦
        congrArg (fun p : Vec3C ↦ p j) (hDv_eq x hx).symm)
    have hpart {f1 f2 g : Euclid3 → ℝ} (he : f1 =ᵐ[μ] f2)
        (h : HasMultiIndexWeakDeriv D (unitMultiIndex l) f1 g) :
        HasMultiIndexWeakDeriv D (unitMultiIndex l) f2 g :=
      ⟨LocallyIntegrableOn.congr he h.1, h.2.1, fun φ hφ ↦
        (integral_congr_ae (he.mono fun x hx ↦ by rw [hx])).symm.trans (h.2.2 φ hφ)⟩
    exact ⟨hpart (hae.mono fun x hx ↦ congrArg Complex.re hx) (htot_wk j l).1,
      hpart (hae.mono fun x hx ↦ congrArg Complex.im hx) (htot_wk j l).2⟩
  have hsum_m : MemLp (fun x ↦ ∑ i : Fin N, D2w i x) (pQ q) μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ hi_m i
  refine ⟨hDv_wk, h0_m.add hsum_m,
    (lpNorm_add_le' hq h0_m hsum_m).trans (add_le_add le_rfl
      (lpNorm_finsetSum_le hq fun i _ ↦ hi_m i)), hv_eq, hDv_eq⟩

private lemma combine_pou_resolvent_bound {D : Set Euclid3} (hD : IsOpen D) {q : ℝ} (hq : 1 < q)
    {N : ℕ} {η₀ : Euclid3 → ℝ} {η : Fin N → Euclid3 → ℝ}
    (hη_s : ∀ i, IsSmoothCompactSupportedOn Set.univ (η i))
    {C₀ lam₁ lam : ℝ} {Ci : Fin N → ℝ}
    (hC₀ : 0 < C₀) (hCi : ∀ i, 0 < Ci i) (hlam₁_ge1 : 1 ≤ lam₁)
    (hsqrt_ge : 2 * (C₀ + ∑ i : Fin N, Ci i) + 1 ≤ √lam₁)
    {g v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C} {D2v D2w₀ : Euclid3 → Mat3C}
    {D2wi : Fin N → Euclid3 → Mat3C}
    (hg : MemLp g (pQ q) (volume.restrict D)) (hv : MemLp v (pQ q) (volume.restrict D))
    (hDv : MemLp Dv (pQ q) (volume.restrict D))
    (hw₀_m : MemLp (fun x ↦ (η₀ x : ℂ) * v x) (pQ q) (volume.restrict D))
    (hDw₀_m : MemLp (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
      (η₀ x : ℂ) * Dv x k + v x * (partialDerivReal k η₀ x : ℂ)) (pQ q) (volume.restrict D))
    (hv_eq : ∀ x ∈ D, v x = (η₀ x : ℂ) * v x + ∑ i : Fin N, (η i x : ℂ) * v x)
    (hDv_eq : ∀ x ∈ D, Dv x = (WithLp.toLp 2 fun k : Fin 3 ↦
        (η₀ x : ℂ) * Dv x k + v x * (partialDerivReal k η₀ x : ℂ)) +
      ∑ i : Fin N, WithLp.toLp 2 fun k : Fin 3 ↦
        (η i x : ℂ) * Dv x k + v x * (partialDerivReal k (η i) x : ℂ))
    (hD2v_le : lpNorm D2v (pQ q) (volume.restrict D) ≤
      lpNorm D2w₀ (pQ q) (volume.restrict D) +
        ∑ i : Fin N, lpNorm (D2wi i) (pQ q) (volume.restrict D))
    (hbd₀ : lam₁ * lpNorm (fun x ↦ (η₀ x : ℂ) * v x) (pQ q) (volume.restrict D) +
      √lam₁ * lpNorm (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
        (η₀ x : ℂ) * Dv x k + v x * (partialDerivReal k η₀ x : ℂ)) (pQ q) (volume.restrict D) +
      lpNorm D2w₀ (pQ q) (volume.restrict D) ≤
      C₀ * (lpNorm (fun x ↦ g x + ((lam₁ - lam : ℝ) : ℂ) * v x) (pQ q) (volume.restrict D) +
        lpNorm v (pQ q) (volume.restrict D) + lpNorm Dv (pQ q) (volume.restrict D)))
    (hbdi : ∀ i : Fin N, lam₁ * lpNorm (fun x ↦ (η i x : ℂ) * v x) (pQ q) (volume.restrict D) +
      √lam₁ * lpNorm (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
        (η i x : ℂ) * Dv x k + v x * (partialDerivReal k (η i) x : ℂ)) (pQ q) (volume.restrict D) +
      lpNorm (D2wi i) (pQ q) (volume.restrict D) ≤
      Ci i * (lpNorm (fun x ↦ g x + ((lam₁ - lam : ℝ) : ℂ) * v x) (pQ q) (volume.restrict D) +
        (√lam₁ + 1) * lpNorm v (pQ q) (volume.restrict D) + lpNorm Dv (pQ q) (volume.restrict D))) :
    let μ := volume.restrict D
    lpNorm v (pQ q) μ + lpNorm Dv (pQ q) μ + lpNorm D2v (pQ q) μ ≤
      (2 * (C₀ + ∑ i : Fin N, Ci i) * (1 + |lam₁ - lam| + √lam₁ + 1)) *
        (lpNorm g (pQ q) μ + lpNorm v (pQ q) μ) := by
  intro μ
  set C_sum : ℝ := C₀ + ∑ i : Fin N, Ci i
  set g₁ : Euclid3 → ℂ := fun x ↦ g x + ((lam₁ - lam : ℝ) : ℂ) * v x
  have hC_sum_pos : 0 < C_sum :=
    add_pos_of_pos_of_nonneg hC₀ (Finset.sum_nonneg fun i _ ↦ (hCi i).le)
  have hlam₁_pos : 0 < lam₁ := lt_of_lt_of_le zero_lt_one hlam₁_ge1
  have hsqrt_ge1 : 1 ≤ √lam₁ := Real.one_le_sqrt.mpr hlam₁_ge1
  have hwi_m (i : Fin N) : MemLp (fun x ↦ (η i x : ℂ) * v x) (pQ q) μ := by
    obtain ⟨B, hB⟩ := (hη_s i).1.exists_bound_of_continuous (hη_s i).2.1.continuous
    exact (lpNorm_real_mul_le (le_trans (abs_nonneg _) (hB 0))
      (hη_s i).2.1.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hB x) hv).1
  have hDwi_m (i : Fin N) : MemLp (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
      (η i x : ℂ) * Dv x k + v x * (partialDerivReal k (η i) x : ℂ)) (pQ q) μ := by
    refine memLp_piLp_iff.mpr fun k ↦ ?_
    obtain ⟨B0, hB0⟩ := (hη_s i).1.exists_bound_of_continuous (hη_s i).2.1.continuous
    obtain ⟨B1, hB1⟩ := ((hη_s i).partialDerivReal k).1.exists_bound_of_continuous
      ((hη_s i).partialDerivReal k).2.1.continuous
    have hm1 := (lpNorm_real_mul_le (le_trans (abs_nonneg _) (hB0 0))
      (hη_s i).2.1.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hB0 x)
      (memLp_piLp_apply hDv k)).1
    have hm2 := (lpNorm_real_mul_le (le_trans (abs_nonneg _) (hB1 0))
      ((hη_s i).partialDerivReal k).2.1.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hB1 x) hv).1
    exact hm1.add (MemLp.ae_eq (Eventually.of_forall fun x ↦ by ring) hm2)
  have hv_le : lpNorm v (pQ q) μ ≤ lpNorm (fun x ↦ (η₀ x : ℂ) * v x) (pQ q) μ +
      ∑ i : Fin N, lpNorm (fun x ↦ (η i x : ℂ) * v x) (pQ q) μ := by
    have hae : v =ᵐ[μ] fun x ↦ (η₀ x : ℂ) * v x + ∑ i : Fin N, (η i x : ℂ) * v x :=
      (ae_restrict_iff' hD.measurableSet).mpr (Eventually.of_forall hv_eq)
    rw [lpNorm_congr_ae hae]
    exact (lpNorm_add_le' hq.le hw₀_m (memLp_finsetSum _ fun i _ ↦ hwi_m i)).trans
      (add_le_add le_rfl (lpNorm_finsetSum_le hq.le fun i _ ↦ hwi_m i))
  have hDv_le : lpNorm Dv (pQ q) μ ≤
      lpNorm (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
        (η₀ x : ℂ) * Dv x k + v x * (partialDerivReal k η₀ x : ℂ)) (pQ q) μ +
      ∑ i : Fin N, lpNorm (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
        (η i x : ℂ) * Dv x k + v x * (partialDerivReal k (η i) x : ℂ)) (pQ q) μ := by
    have hae : Dv =ᵐ[μ] fun x ↦ (WithLp.toLp 2 fun k : Fin 3 ↦
        (η₀ x : ℂ) * Dv x k + v x * (partialDerivReal k η₀ x : ℂ)) +
        ∑ i : Fin N, WithLp.toLp 2 fun k : Fin 3 ↦
          (η i x : ℂ) * Dv x k + v x * (partialDerivReal k (η i) x : ℂ) :=
      (ae_restrict_iff' hD.measurableSet).mpr (Eventually.of_forall hDv_eq)
    rw [lpNorm_congr_ae hae]
    exact (lpNorm_add_le' hq.le hDw₀_m (memLp_finsetSum _ fun i _ ↦ hDwi_m i)).trans
      (add_le_add le_rfl (lpNorm_finsetSum_le hq.le fun i _ ↦ hDwi_m i))
  have hbd₀' : lam₁ * lpNorm (fun x ↦ (η₀ x : ℂ) * v x) (pQ q) μ +
      √lam₁ * lpNorm (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
        (η₀ x : ℂ) * Dv x k + v x * (partialDerivReal k η₀ x : ℂ)) (pQ q) μ +
      lpNorm D2w₀ (pQ q) μ ≤
      C₀ * (lpNorm g₁ (pQ q) μ + (√lam₁ + 1) * lpNorm v (pQ q) μ + lpNorm Dv (pQ q) μ) := by
    have hle : lpNorm v (pQ q) μ ≤ (√lam₁ + 1) * lpNorm v (pQ q) μ :=
      le_mul_of_one_le_left ENNReal.toReal_nonneg (by linarith)
    exact hbd₀.trans (mul_le_mul_of_nonneg_left (by linarith) hC₀.le)
  have htot : lam₁ * lpNorm v (pQ q) μ + √lam₁ * lpNorm Dv (pQ q) μ + lpNorm D2v (pQ q) μ ≤
      C_sum * (lpNorm g₁ (pQ q) μ + (√lam₁ + 1) * lpNorm v (pQ q) μ + lpNorm Dv (pQ q) μ) := by
    have hv_m := mul_le_mul_of_nonneg_left hv_le hlam₁_pos.le
    have hDv_m := mul_le_mul_of_nonneg_left hDv_le (Real.sqrt_nonneg lam₁)
    rw [mul_add, Finset.mul_sum] at hv_m hDv_m
    have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hbdi i
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum_i
    dsimp only [C_sum]; linarith
  have hg₁_bd : lpNorm g₁ (pQ q) μ ≤ lpNorm g (pQ q) μ + |lam₁ - lam| * lpNorm v (pQ q) μ := by
    refine (lpNorm_add_le' hq.le hg (hv.const_mul _)).trans ?_
    rw [lpNorm_const_mul_eq, Complex.norm_real, Real.norm_eq_abs]
  have h0v : 0 ≤ lpNorm v (pQ q) μ := ENNReal.toReal_nonneg
  have h0Dv : 0 ≤ lpNorm Dv (pQ q) μ := ENNReal.toReal_nonneg
  have h0D2v : 0 ≤ lpNorm D2v (pQ q) μ := ENNReal.toReal_nonneg
  have h0g : 0 ≤ lpNorm g (pQ q) μ := ENNReal.toReal_nonneg
  have hDv_abs : C_sum * lpNorm Dv (pQ q) μ ≤ (√lam₁ / 2) * lpNorm Dv (pQ q) μ :=
    mul_le_mul_of_nonneg_right (by linarith) h0Dv
  have hstep : lpNorm v (pQ q) μ + (√lam₁ / 2) * lpNorm Dv (pQ q) μ + lpNorm D2v (pQ q) μ ≤
      C_sum * (lpNorm g (pQ q) μ + (|lam₁ - lam| + √lam₁ + 1) * lpNorm v (pQ q) μ) := by
    have hlv : lpNorm v (pQ q) μ ≤ lam₁ * lpNorm v (pQ q) μ := le_mul_of_one_le_left h0v hlam₁_ge1
    have hCg := mul_le_mul_of_nonneg_left hg₁_bd hC_sum_pos.le
    linarith
  have hhalf : (1 / 2 : ℝ) * (lpNorm v (pQ q) μ + lpNorm Dv (pQ q) μ + lpNorm D2v (pQ q) μ) ≤
      lpNorm v (pQ q) μ + (√lam₁ / 2) * lpNorm Dv (pQ q) μ + lpNorm D2v (pQ q) μ := by
    have h1 : (1 / 2 : ℝ) * lpNorm Dv (pQ q) μ ≤ (√lam₁ / 2) * lpNorm Dv (pQ q) μ :=
      mul_le_mul_of_nonneg_right (by linarith) h0Dv
    linarith
  have hrhs_le : C_sum * (lpNorm g (pQ q) μ + (|lam₁ - lam| + √lam₁ + 1) * lpNorm v (pQ q) μ) ≤
      (C_sum * (1 + |lam₁ - lam| + √lam₁ + 1)) * (lpNorm g (pQ q) μ + lpNorm v (pQ q) μ) := by
    have h1 : 0 ≤ (|lam₁ - lam| + √lam₁ + 1) * lpNorm g (pQ q) μ := by positivity
    have h3 : lpNorm g (pQ q) μ + (|lam₁ - lam| + √lam₁ + 1) * lpNorm v (pQ q) μ ≤
        (1 + |lam₁ - lam| + √lam₁ + 1) * (lpNorm g (pQ q) μ + lpNorm v (pQ q) μ) := by linarith
    exact (mul_le_mul_of_nonneg_left h3 hC_sum_pos.le).trans_eq (by ring)
  linarith

private lemma global_neumann_h1_to_h2_shift {Ω : Set Euclid3} {R lam : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∃ C : ℝ, 0 < C ∧ ∀ (g v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C),
      IsTruncatedNeumannResolvent ΩR lam g v Dv →
      MemLp g (pQ 2) μ → MemLp v (pQ 2) μ → MemLp Dv (pQ 2) μ →
      ∃ D2v : Euclid3 → Mat3C,
        HasWeakSpatialGradVec ΩR Dv D2v ∧ MemLp D2v (pQ 2) μ ∧
        lpNorm v (pQ 2) μ + lpNorm Dv (pQ 2) μ + lpNorm D2v (pQ 2) μ ≤
          C * (lpNorm g (pQ 2) μ + lpNorm v (pQ 2) μ) := by
  intro ΩR μ
  obtain ⟨_, _, hbdry⟩ := hasCkHolderBoundary_truncatedDomain hΩ hR hcompl
  have hopen : IsOpen ΩR := hbdry.isOpen
  have hbdd : Bornology.IsBounded ΩR := isBounded_ball.subset (truncatedDomain_subset_ball Ω R)
  obtain ⟨ε₀, hε₀, hloc_b⟩ := boundary_neumann_localize_h2 hΩ hR hcompl
  obtain ⟨N, z, Q, ρ, M_lip, ψ, η₀, η, hchart, ⟨hη₀_s, _⟩, hη_s, hsum1⟩ :=
    exists_c11_partition_of_unity hbdry hbdd hε₀
  obtain ⟨C₀, hC₀_pos, hloc_i⟩ := interior_neumann_localize hopen (q := 2) (by norm_num) hη₀_s
  choose Ci lam_i hCi_pos hlam_i_pos hbd_i using fun i : Fin N ↦
    hloc_b (z i) (Q i) (ρ i) (M_lip i) (ψ i) (hchart i).2.1 (hchart i).2.2.1
      (hchart i).2.2.2.2.2.1 (hchart i).2.2.2.2.2.2.2.2.1 (hchart i).2.2.2.2.2.2.2.2.2.1
      (hchart i).2.2.2.2.2.2.2.2.2.2 (η i) (hη_s i).1
  let C_sum : ℝ := C₀ + ∑ i : Fin N, Ci i
  have hC_sum_pos : 0 < C_sum :=
    add_pos_of_pos_of_nonneg hC₀_pos (Finset.sum_nonneg fun i _ ↦ (hCi_pos i).le)
  let lam_max : ℝ := 1 + ∑ i : Fin N, lam_i i
  let lam₁ : ℝ := max lam_max ((2 * C_sum + 1) ^ 2 + 1)
  have hlam₁_ge1 : 1 ≤ lam₁ :=
    (show (1 : ℝ) ≤ lam_max by
      dsimp only [lam_max]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hlam_i_pos i).le]).trans
      (le_max_left _ _)
  have hlam₁_pos : 0 < lam₁ := lt_of_lt_of_le zero_lt_one hlam₁_ge1
  have hlam₁_ge_i (i : Fin N) : lam_i i ≤ lam₁ := by
    have h1 : lam_i i ≤ ∑ j : Fin N, lam_i j :=
      Finset.single_le_sum (fun j _ ↦ (hlam_i_pos j).le) (Finset.mem_univ i)
    exact (by linarith : lam_i i ≤ lam_max).trans (le_max_left _ _)
  have hsqrt_ge : 2 * C_sum + 1 ≤ √lam₁ :=
    (Real.le_sqrt (by positivity) hlam₁_pos.le).mpr
      ((by linarith : (2 * C_sum + 1) ^ 2 ≤ (2 * C_sum + 1) ^ 2 + 1).trans (le_max_right _ _))
  refine ⟨2 * C_sum * (1 + |lam₁ - lam| + √lam₁ + 1), by positivity, fun g v Dv hsol hg hv hDv ↦ ?_⟩
  let g₁ : Euclid3 → ℂ := fun x ↦ g x + ((lam₁ - lam : ℝ) : ℂ) * v x
  have hg₁_m : MemLp g₁ (pQ 2) μ := hg.add (hv.const_mul _)
  have hsol₁ : IsTruncatedNeumannResolvent ΩR lam₁ g₁ v Dv :=
    isTruncatedNeumannResolvent_shift (by norm_num) hsol hg hv hDv
  obtain ⟨D2w₀, hD2w₀_wk, hw₀_m, hDw₀_m, hD2w₀_m, hbd₀⟩ :=
    hloc_i lam₁ hlam₁_pos g₁ v Dv hsol₁ hg₁_m hv hDv
  choose D2wi hD2wi_wk hD2wi_m hbdi using fun i : Fin N ↦
    hbd_i i lam₁ (hlam₁_ge_i i) g₁ v Dv hsol₁ hg₁_m hv hDv
  obtain ⟨hD2v_wk, hD2v_m, hD2v_le, hv_eq, hDv_eq⟩ :=
    glue_partition_of_unity_hess hopen (by norm_num) hη₀_s.2.1 (fun i ↦ (hη_s i).1.2.1) hsum1
      hD2w₀_wk hD2wi_wk hD2w₀_m hD2wi_m
  refine ⟨fun x ↦ D2w₀ x + ∑ i : Fin N, D2wi i x, hD2v_wk, hD2v_m,
    combine_pou_resolvent_bound hopen (by norm_num)
      (fun i ↦ ⟨(hη_s i).1.1, (hη_s i).1.2.1, fun _ _ ↦ trivial⟩)
      hC₀_pos hCi_pos hlam₁_ge1 hsqrt_ge
      hg hv hDv hw₀_m hDw₀_m hv_eq hDv_eq hD2v_le hbd₀ hbdi⟩

/-- **Global $W^{2,p} \cap W^{1,r} \to W^{2,r}$ Neumann regularity upgrade on $\Omega_R$**
for arbitrary spectral parameter $\lambda \in \mathbb{R}$. -/
theorem global_neumann_compat_any_lam {Ω : Set Euclid3} {R p r lam : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hp : 1 < p) (hr : 1 < r)
    {g v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C} {D2v : Euclid3 → Mat3C}
    (hsol : IsTruncatedNeumannResolvent (truncatedDomain Ω R) lam g v Dv)
    (hD2v_wk : HasWeakSpatialGradVec (truncatedDomain Ω R) Dv D2v)
    (hgp : MemLp g (ENNReal.ofReal p) (volume.restrict (truncatedDomain Ω R)))
    (hvp : MemLp v (ENNReal.ofReal p) (volume.restrict (truncatedDomain Ω R)))
    (hDvp : MemLp Dv (ENNReal.ofReal p) (volume.restrict (truncatedDomain Ω R)))
    (hD2vp : MemLp D2v (ENNReal.ofReal p) (volume.restrict (truncatedDomain Ω R)))
    (hgr : MemLp g (ENNReal.ofReal r) (volume.restrict (truncatedDomain Ω R)))
    (hvr : MemLp v (ENNReal.ofReal r) (volume.restrict (truncatedDomain Ω R)))
    (hDvr : MemLp Dv (ENNReal.ofReal r) (volume.restrict (truncatedDomain Ω R))) :
    MemLp D2v (ENNReal.ofReal r) (volume.restrict (truncatedDomain Ω R)) := by
  set ΩR := truncatedDomain Ω R
  set μ := volume.restrict ΩR
  obtain ⟨_, _, hbdry⟩ := hasCkHolderBoundary_truncatedDomain hΩ hR hcompl
  have hopen : IsOpen ΩR := hbdry.isOpen
  have hbdd : Bornology.IsBounded ΩR := isBounded_ball.subset (truncatedDomain_subset_ball Ω R)
  obtain ⟨ε₀, hε₀, hloc_b⟩ := boundary_neumann_localize_compat hΩ hR hcompl hp hr
  obtain ⟨N, z, Q, ρ, M_lip, ψ, η₀, η, hchart, ⟨hη₀_s, _⟩, hη_s, hsum1⟩ :=
    exists_c11_partition_of_unity hbdry hbdd hε₀
  obtain ⟨_, _, hloc_i⟩ := interior_neumann_localize hopen hr hη₀_s
  choose lam_i hlam_i_pos hbd_i using fun i : Fin N ↦
    hloc_b (z i) (Q i) (ρ i) (M_lip i) (ψ i) (hchart i).2.1 (hchart i).2.2.1
      (hchart i).2.2.2.2.2.1 (hchart i).2.2.2.2.2.2.2.2.1 (hchart i).2.2.2.2.2.2.2.2.2.1
      (hchart i).2.2.2.2.2.2.2.2.2.2 (η i) (hη_s i).1
  let lam₁ : ℝ := 1 + ∑ i : Fin N, lam_i i
  have hlam₁_pos : 0 < lam₁ :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦ (hlam_i_pos i).le)
  have hlam₁_ge_i (i : Fin N) : lam_i i ≤ lam₁ := by
    have h1 : lam_i i ≤ ∑ j : Fin N, lam_i j :=
      Finset.single_le_sum (fun j _ ↦ (hlam_i_pos j).le) (Finset.mem_univ i)
    linarith
  let g₁ : Euclid3 → ℂ := fun x ↦ g x + ((lam₁ - lam : ℝ) : ℂ) * v x
  have hsol₁ : IsTruncatedNeumannResolvent ΩR lam₁ g₁ v Dv :=
    isTruncatedNeumannResolvent_shift hp hsol hgp hvp hDvp
  have hg₁_p : MemLp g₁ (pQ p) μ := hgp.add (hvp.const_mul _)
  have hg₁_r : MemLp g₁ (pQ r) μ := hgr.add (hvr.const_mul _)
  obtain ⟨D2w₀, hD2w₀_wk, _, _, hD2w₀_m, _⟩ := hloc_i lam₁ hlam₁_pos g₁ v Dv hsol₁ hg₁_r hvr hDvr
  choose D2wi hD2wi_wk hD2wi_m using fun i : Fin N ↦
    hbd_i i lam₁ (hlam₁_ge_i i) g₁ v Dv D2v hsol₁ hD2v_wk hg₁_p hvp hDvp hD2vp hg₁_r hvr hDvr
  obtain ⟨hD2v'_wk, hD2v'_m, _, _, _⟩ :=
    glue_partition_of_unity_hess hopen hr.le hη₀_s.2.1 (fun i ↦ (hη_s i).1.2.1) hsum1
      hD2w₀_wk hD2wi_wk hD2w₀_m hD2wi_m
  set D2v' : Euclid3 → Mat3C := fun x ↦ D2w₀ x + ∑ i : Fin N, D2wi i x
  have hae : D2v' =ᵐ[μ] D2v := by
    have hall : ∀ᵐ x ∂μ, ∀ p : Fin 3 × Fin 3, D2v' x p = D2v x p :=
      ae_all_iff.mpr fun ⟨j, l⟩ ↦ weakDeriv_ae_eq hopen (hD2v'_wk j l) (hD2v_wk j l)
    exact hall.mono fun x hx ↦ by ext p; exact hx p
  exact MemLp.ae_eq hae hD2v'_m

/-- **Global shifted $W^{2,q}(\Omega_R)$ a priori estimate** for arbitrary $\lambda \in \mathbb{R}$:
$\|v\|_q + \|Dv\|_q + \|D^2 v\|_q \le C (\|g\|_q + \|v\|_q)$. -/
theorem global_neumann_apriori_shift {Ω : Set Euclid3} {R q lam : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 < q) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∃ C : ℝ, 0 < C ∧ ∀ (g v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) (D2v : Euclid3 → Mat3C),
      IsTruncatedNeumannResolvent ΩR lam g v Dv →
      HasWeakSpatialGradVec ΩR Dv D2v →
      MemLp g (ENNReal.ofReal q) μ → MemLp v (ENNReal.ofReal q) μ →
      MemLp Dv (ENNReal.ofReal q) μ → MemLp D2v (ENNReal.ofReal q) μ →
      lpNorm v (ENNReal.ofReal q) μ + lpNorm Dv (ENNReal.ofReal q) μ +
        lpNorm D2v (ENNReal.ofReal q) μ ≤
        C * (lpNorm g (ENNReal.ofReal q) μ + lpNorm v (ENNReal.ofReal q) μ) := by
  intro ΩR μ
  obtain ⟨_, _, hbdry⟩ := hasCkHolderBoundary_truncatedDomain hΩ hR hcompl
  have hopen : IsOpen ΩR := hbdry.isOpen
  have hbdd : Bornology.IsBounded ΩR := isBounded_ball.subset (truncatedDomain_subset_ball Ω R)
  obtain ⟨ε₀, hε₀, hloc_b⟩ := boundary_neumann_localize_apriori hΩ hR hcompl hq
  obtain ⟨N, z, Q, ρ, M_lip, ψ, η₀, η, hchart, ⟨hη₀_s, _⟩, hη_s, hsum1⟩ :=
    exists_c11_partition_of_unity hbdry hbdd hε₀
  obtain ⟨C₀, hC₀_pos, hloc_i⟩ := interior_neumann_localize hopen hq hη₀_s
  choose Ci lam_i hCi_pos hlam_i_pos hbd_i using fun i : Fin N ↦
    hloc_b (z i) (Q i) (ρ i) (M_lip i) (ψ i) (hchart i).2.1 (hchart i).2.2.1
      (hchart i).2.2.2.2.2.1 (hchart i).2.2.2.2.2.2.2.2.1 (hchart i).2.2.2.2.2.2.2.2.2.1
      (hchart i).2.2.2.2.2.2.2.2.2.2 (η i) (hη_s i).1
  let C_sum : ℝ := C₀ + ∑ i : Fin N, Ci i
  have hC_sum_pos : 0 < C_sum :=
    add_pos_of_pos_of_nonneg hC₀_pos (Finset.sum_nonneg fun i _ ↦ (hCi_pos i).le)
  let lam_max : ℝ := 1 + ∑ i : Fin N, lam_i i
  let lam₁ : ℝ := max lam_max ((2 * C_sum + 1) ^ 2 + 1)
  have hlam₁_ge1 : 1 ≤ lam₁ :=
    (show (1 : ℝ) ≤ lam_max by
      dsimp only [lam_max]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hlam_i_pos i).le]).trans
      (le_max_left _ _)
  have hlam₁_pos : 0 < lam₁ := lt_of_lt_of_le zero_lt_one hlam₁_ge1
  have hlam₁_ge_i (i : Fin N) : lam_i i ≤ lam₁ := by
    have h1 : lam_i i ≤ ∑ j : Fin N, lam_i j :=
      Finset.single_le_sum (fun j _ ↦ (hlam_i_pos j).le) (Finset.mem_univ i)
    exact (by linarith : lam_i i ≤ lam_max).trans (le_max_left _ _)
  have hsqrt_ge : 2 * C_sum + 1 ≤ √lam₁ :=
    (Real.le_sqrt (by positivity) hlam₁_pos.le).mpr
      ((by linarith : (2 * C_sum + 1) ^ 2 ≤ (2 * C_sum + 1) ^ 2 + 1).trans (le_max_right _ _))
  refine ⟨2 * C_sum * (1 + |lam₁ - lam| + √lam₁ + 1), by positivity,
    fun g v Dv D2v hsol hD2v_wk hg hv hDv hD2v ↦ ?_⟩
  let g₁ : Euclid3 → ℂ := fun x ↦ g x + ((lam₁ - lam : ℝ) : ℂ) * v x
  have hg₁_m : MemLp g₁ (pQ q) μ := hg.add (hv.const_mul _)
  have hsol₁ : IsTruncatedNeumannResolvent ΩR lam₁ g₁ v Dv :=
    isTruncatedNeumannResolvent_shift hq hsol hg hv hDv
  obtain ⟨D2w₀, hD2w₀_wk, hw₀_m, hDw₀_m, hD2w₀_m, hbd₀⟩ :=
    hloc_i lam₁ hlam₁_pos g₁ v Dv hsol₁ hg₁_m hv hDv
  choose D2wi hD2wi_wk hD2wi_m hbdi using fun i : Fin N ↦
    hbd_i i lam₁ (hlam₁_ge_i i) g₁ v Dv D2v hsol₁ hD2v_wk hg₁_m hv hDv hD2v
  obtain ⟨hD2v'_wk, _, hD2v'_le, hv_eq, hDv_eq⟩ :=
    glue_partition_of_unity_hess hopen hq.le hη₀_s.2.1 (fun i ↦ (hη_s i).1.2.1) hsum1
      hD2w₀_wk hD2wi_wk hD2w₀_m hD2wi_m
  set D2v' : Euclid3 → Mat3C := fun x ↦ D2w₀ x + ∑ i : Fin N, D2wi i x
  have hD2v_ae : D2v' =ᵐ[μ] D2v := by
    have hall : ∀ᵐ x ∂μ, ∀ p : Fin 3 × Fin 3, D2v' x p = D2v x p :=
      ae_all_iff.mpr fun ⟨j, l⟩ ↦ weakDeriv_ae_eq hopen (hD2v'_wk j l) (hD2v_wk j l)
    exact hall.mono fun x hx ↦ by ext p; exact hx p
  have hD2v_le : lpNorm D2v (pQ q) μ ≤
      lpNorm D2w₀ (pQ q) μ + ∑ i : Fin N, lpNorm (D2wi i) (pQ q) μ := by
    rwa [← lpNorm_congr_ae hD2v_ae]
  exact combine_pou_resolvent_bound hopen hq
    (fun i ↦ ⟨(hη_s i).1.1, (hη_s i).1.2.1, fun _ _ ↦ trivial⟩)
    hC₀_pos hCi_pos hlam₁_ge1 hsqrt_ge hg hv hDv hw₀_m hDw₀_m hv_eq hDv_eq hD2v_le hbd₀ hbdi

/-! ### Section 3: $H^1(\Omega_R)$ Lax-Milgram Existence Upgraded to $H^2(\Omega_R)$ -/

private lemma smooth_to_w1p2 {U : Opens Euclid3} {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    ∃ w : W1p volume U 2,
      W1p.value w =ᵐ[volume.restrict (U : Set Euclid3)] φ ∧
      W1p.gradient w =ᵐ[volume.restrict (U : Set Euclid3)]
        fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ partialDerivReal k φ x := by
  let ψ : 𝓓((⊤ : Opens Euclid3), ℝ) := ⟨φ, hφ.2.1, hφ.1, by simp⟩
  let w : W1p volume U 2 := W1p.restrictL (le_top : U ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
  have hv_top : W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 ψ) =ᵐ[volume] φ := by
    rw [W1p.value_ofTestFunctionₗ]
    have h := testFunctionLp_apply_ae (mu := (volume : Measure Euclid3)) 2 ψ
    simp only [Opens.coe_top, Measure.restrict_univ] at h
    exact h
  have hg_top : W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 ψ) =ᵐ[volume]
      fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ partialDerivReal k φ x := by
    rw [W1p.gradient_ofTestFunctionₗ]
    have h := gradientTestFunctionLp_apply_ae (mu := (volume : Measure Euclid3)) 2 ψ
    simp only [Opens.coe_top, Measure.restrict_univ] at h
    refine h.mono fun x hx ↦ hx.trans ?_
    apply ext_inner_right ℝ; intro v
    have hgrad_inner : ⟪∇ φ x, v⟫_ℝ = fderiv ℝ φ x v := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    have hlin : fderiv ℝ φ x v = ∑ k : Fin 3, v k * partialDerivReal k φ x := by
      have hv_eq : v = ∑ k : Fin 3, v k • EuclideanSpace.single k (1 : ℝ) := by
        ext j; fin_cases j <;> simp [Fin.sum_univ_three, EuclideanSpace.single]
      conv_lhs => rw [hv_eq]
      simp only [map_sum, map_smul, smul_eq_mul, partialDerivReal_apply]
    change ⟪∇ φ x, v⟫_ℝ = ⟪WithLp.toLp 2 fun k : Fin 3 ↦ partialDerivReal k φ x, v⟫_ℝ
    rw [hgrad_inner, hlin, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  exact ⟨w,
    (W1p.value_restrictL_ae (le_top : U ≤ ⊤) _).trans (ae_mono Measure.restrict_le_self hv_top),
    (W1p.gradient_restrictL_ae (le_top : U ≤ ⊤) _).trans (ae_mono Measure.restrict_le_self hg_top)⟩

private lemma w1p2_grad_inner_eq {U : Opens Euclid3} (u w : W1p volume U 2) :
    ⟪W1p.gradient u, W1p.gradient w⟫_ℝ =
      ∫ x in (U : Set Euclid3), ∑ k : Fin 3, W1p.gradient u x k * W1p.gradient w x k := by
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

private lemma w1p2_hasWeakGrad {U : Opens Euclid3} (u : W1p volume U 2) :
    ∀ k : Fin 3, HasMultiIndexWeakDeriv (U : Set Euclid3) (unitMultiIndex k)
      (fun x ↦ W1p.value u x) (fun x ↦ W1p.gradient u x k) := by
  have hfd : TauCeti.HasWeakFDerivOn volume U (fun x ↦ W1p.value u x)
      (fun x ↦ innerSL ℝ (W1p.gradient u x)) := W1p.hasWeakFDerivOn u
  exact (hasWeakFDerivOn_iff_hasMultiIndexWeakDeriv U).mpr hfd

private def pullInner {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : E →L[ℝ] H) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E H ℝ).flip T).comp ((innerSL ℝ).comp T)

private lemma pullInner_apply {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : E →L[ℝ] H) (u w : E) :
    pullInner T u w = ⟪T u, T w⟫_ℝ := by
  simp only [pullInner, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, innerSL_apply_apply]

private lemma exists_h1_neumann_real {Ω : Set Euclid3} {R lam : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hlam : 0 < lam) {g : Euclid3 → ℝ}
    (hg : MemLp g (pQ 2) (volume.restrict (truncatedDomain Ω R))) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∃ (v : Euclid3 → ℝ) (Dv : Euclid3 → Euclid3),
      (∀ k : Fin 3, HasMultiIndexWeakDeriv ΩR (unitMultiIndex k) v (fun x ↦ Dv x k)) ∧
      MemLp v (pQ 2) μ ∧ MemLp Dv (pQ 2) μ ∧
      (∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Set.univ φ →
        ∫ x in ΩR, (lam * v x * φ x + ∑ k : Fin 3, Dv x k * partialDerivReal k φ x) =
          ∫ x in ΩR, g x * φ x) ∧
      lpNorm v (pQ 2) μ + lpNorm Dv (pQ 2) μ ≤ (2 / min lam 1) * lpNorm g (pQ 2) μ := by
  intro ΩR μ
  have hopen : IsOpen ΩR := isOpen_truncatedDomain hΩ.isOpen R
  let U : Opens Euclid3 := ⟨ΩR, hopen⟩
  have hU_eq : (U : Set Euclid3) = ΩR := rfl
  have hg2 : MemLp g 2 (volume.restrict (U : Set Euclid3)) := by
    rw [hU_eq]; rwa [pQ, ENNReal.ofReal_ofNat] at hg
  let gL2 : Lp ℝ 2 (volume.restrict (U : Set Euclid3)) := hg2.toLp g
  let B : W1p volume U 2 →L[ℝ] W1p volume U 2 →L[ℝ] ℝ :=
    lam • pullInner (W1p.valueL (mu := volume) (Omega := U) (p := 2)) +
      pullInner (W1p.gradientL (mu := volume) (Omega := U) (p := 2))
  have hB_apply (u w : W1p volume U 2) :
      B u w = lam * ⟪W1p.value u, W1p.value w⟫_ℝ + ⟪W1p.gradient u, W1p.gradient w⟫_ℝ := by
    simp only [B, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      pullInner_apply, W1p.valueL_apply, W1p.gradientL_apply]
  have hB_coerc (u : W1p volume U 2) : min lam 1 * ‖u‖ * ‖u‖ ≤ B u u := by
    rw [hB_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_assoc, ← sq,
      W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u]
    have h1 : min lam 1 * ‖W1p.value u‖ ^ 2 ≤ lam * ‖W1p.value u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left lam 1) (sq_nonneg _)
    have h2 : min lam 1 * ‖W1p.gradient u‖ ^ 2 ≤ 1 * ‖W1p.gradient u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right lam 1) (sq_nonneg _)
    linarith
  have hcoerc : IsCoercive B := ⟨min lam 1, lt_min hlam zero_lt_one, hB_coerc⟩
  let ℓ : StrongDual ℝ (W1p volume U 2) := (innerSL ℝ gL2).comp W1p.valueL
  have hℓ_apply (w : W1p volume U 2) : ℓ w = ⟪gL2, W1p.value w⟫_ℝ := by
    simp only [ℓ, ContinuousLinearMap.comp_apply, W1p.valueL_apply, innerSL_apply_apply]
  obtain ⟨u, hu_eq, _⟩ := hcoerc.existsUnique_forall_eq ℓ
  have hmin_pos : 0 < min lam 1 := lt_min hlam zero_lt_one
  have hu_norm : ‖u‖ ≤ ‖gL2‖ / min lam 1 := by
    have h1 := hB_coerc u
    have h2 : B u u = ⟪gL2, W1p.value u⟫_ℝ := (hu_eq u).trans (hℓ_apply u)
    have h3 : ⟪gL2, W1p.value u⟫_ℝ ≤ ‖gL2‖ * ‖u‖ :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (W1p.norm_value_le u) (norm_nonneg _))
    rw [h2] at h1
    by_cases huz : ‖u‖ = 0
    · rw [huz]; exact div_nonneg (norm_nonneg _) hmin_pos.le
    · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm huz)
      rw [le_div_iff₀ hmin_pos]
      exact le_of_mul_le_mul_right (by linarith : ‖u‖ * min lam 1 * ‖u‖ ≤ ‖gL2‖ * ‖u‖) hupos
  have hv_mem : MemLp (fun x ↦ W1p.value u x) (pQ 2) μ := by
    rw [pQ, ENNReal.ofReal_ofNat]; exact Lp.memLp (W1p.value u)
  have hDv_mem : MemLp (fun x ↦ W1p.gradient u x) (pQ 2) μ := by
    rw [pQ, ENNReal.ofReal_ofNat]; exact Lp.memLp (W1p.gradient u)
  refine ⟨fun x ↦ W1p.value u x, fun x ↦ W1p.gradient u x, w1p2_hasWeakGrad u, hv_mem, hDv_mem,
    fun φ hφ ↦ ?_, ?_⟩
  · obtain ⟨w, hw_v, hw_g⟩ := smooth_to_w1p2 (U := U) hφ
    have hvar : lam * ⟪W1p.value u, W1p.value w⟫_ℝ + ⟪W1p.gradient u, W1p.gradient w⟫_ℝ =
        ⟪gL2, W1p.value w⟫_ℝ := by rw [← hB_apply, hu_eq w, hℓ_apply]
    rw [W1p.inner_value_eq_setIntegral, w1p2_grad_inner_eq, L2.inner_def] at hvar
    have h1 : (∫ x in (U : Set Euclid3), W1p.value u x * W1p.value w x) =
        ∫ x in ΩR, W1p.value u x * φ x :=
      integral_congr_ae (hw_v.mono fun x hx ↦ by dsimp only; rw [hx])
    have h2 : (∫ x in (U : Set Euclid3), ∑ k : Fin 3, W1p.gradient u x k * W1p.gradient w x k) =
        ∫ x in ΩR, ∑ k : Fin 3, W1p.gradient u x k * partialDerivReal k φ x :=
      integral_congr_ae (hw_g.mono fun x hx ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hx])
    have h3 : (∫ x in (U : Set Euclid3), ⟪gL2 x, W1p.value w x⟫_ℝ) = ∫ x in ΩR, g x * φ x :=
      integral_congr_ae ((hg2.coeFn_toLp.and hw_v).mono fun x ⟨ha, hb⟩ ↦ by
        dsimp only; rw [ha, hb, RCLike.inner_apply]; simp [mul_comm])
    rw [h1, h2, h3] at hvar
    have hi1 : Integrable (fun x ↦ lam * W1p.value u x * φ x) μ := by
      have hm1 := Lp.memLp (W1p.value u)
      have hm2 : MemLp φ 2 μ :=
        (hφ.2.1.continuous.memLp_of_hasCompactSupport hφ.1).mono_measure Measure.restrict_le_self
      exact ((hm1.integrable_mul hm2).const_mul lam).congr
        (Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
    have hi2 : Integrable (fun x ↦ ∑ k : Fin 3, W1p.gradient u x k * partialDerivReal k φ x) μ :=
      integrable_finsetSum Finset.univ fun k _ ↦ by
        have h1 : MemLp (fun x ↦ W1p.gradient u x k) 2 μ :=
          memLp_piLp_apply (Lp.memLp (W1p.gradient u)) k
        have h2 : MemLp (partialDerivReal k φ) 2 μ :=
          ((hφ.partialDerivReal k).2.1.continuous.memLp_of_hasCompactSupport
            (hφ.partialDerivReal k).1).mono_measure Measure.restrict_le_self
        exact h1.integrable_mul h2
    rw [integral_add hi1 hi2, show (fun x ↦ lam * W1p.value u x * φ x) =
      fun x ↦ lam * (W1p.value u x * φ x) from by ext x; ring, integral_const_mul]
    exact hvar
  · have hv_n : lpNorm (fun x ↦ W1p.value u x) (pQ 2) μ = ‖W1p.value u‖ := by
      rw [lpNorm, pQ, ENNReal.ofReal_ofNat, Lp.norm_def]; rfl
    have hDv_n : lpNorm (fun x ↦ W1p.gradient u x) (pQ 2) μ = ‖W1p.gradient u‖ := by
      rw [lpNorm, pQ, ENNReal.ofReal_ofNat, Lp.norm_def]; rfl
    have hg_n : ‖gL2‖ = lpNorm g (pQ 2) μ := by
      rw [Lp.norm_def, lpNorm, pQ, ENNReal.ofReal_ofNat, eLpNorm_congr_ae hg2.coeFn_toLp]; rfl
    rw [hv_n, hDv_n, ← hg_n]
    have h1 := W1p.norm_value_le u
    have h2 := W1p.norm_gradient_le u
    have h3 : 2 * ‖u‖ ≤ 2 * (‖gL2‖ / min lam 1) := mul_le_mul_of_nonneg_left hu_norm (by norm_num)
    linarith [show (2 : ℝ) * (‖gL2‖ / min lam 1) = (2 / min lam 1) * ‖gL2‖ by ring]

private lemma w1p2_real_poincare_sq {Ω : Set Euclid3} {R C_PW : ℝ}
    (hopen : IsOpen (truncatedDomain Ω R))
    (hPW : ∀ (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
      HasWeakGradScalarOn (truncatedDomain Ω R) pi Dpi → IsZeroMeanOn (truncatedDomain Ω R) pi →
      MemLp pi (pQ 2) (volume.restrict (truncatedDomain Ω R)) →
      MemLp Dpi (pQ 2) (volume.restrict (truncatedDomain Ω R)) →
      lpNorm pi (pQ 2) (volume.restrict (truncatedDomain Ω R)) ≤
        C_PW * lpNorm Dpi (pQ 2) (volume.restrict (truncatedDomain Ω R)))
    (u : W1p volume ⟨truncatedDomain Ω R, hopen⟩ 2)
    (hzm_r : ∫ x in truncatedDomain Ω R, W1p.value u x = 0) :
    ‖W1p.value u‖ ^ 2 ≤ C_PW ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
  let ΩR := truncatedDomain Ω R
  let μ := volume.restrict ΩR
  have : IsFiniteMeasure μ := isFiniteMeasure_truncated
  have hvu_m : MemLp (W1p.value u) 2 μ := Lp.memLp (W1p.value u)
  have hgu_m : MemLp (W1p.gradient u) 2 μ := Lp.memLp (W1p.gradient u)
  have hm_v : MemLp (fun x ↦ (W1p.value u x : ℂ)) (pQ 2) μ := by
    rw [pQ, ENNReal.ofReal_ofNat]; exact Complex.ofRealCLM.comp_memLp' hvu_m
  have hm_g : MemLp (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (W1p.gradient u x k : ℂ)) (pQ 2) μ := by
    rw [pQ, ENNReal.ofReal_ofNat]
    exact memLp_piLp_iff.mpr fun k ↦ Complex.ofRealCLM.comp_memLp' (memLp_piLp_apply hgu_m k)
  have hzm : IsZeroMeanOn ΩR (fun x ↦ (W1p.value u x : ℂ)) := by
    refine isZeroMeanOn_iff.mpr ⟨hm_v.integrable (by norm_num), ?_⟩
    have hcomp := Complex.ofRealCLM.integral_comp_comm (hvu_m.integrable (by norm_num))
    rw [show (∫ x in ΩR, (W1p.value u x : ℂ)) = ((∫ x in ΩR, W1p.value u x : ℝ) : ℂ) from hcomp,
      hzm_r, Complex.ofReal_zero]
  have hgrad_c : HasWeakGradScalarOn ΩR (fun x ↦ (W1p.value u x : ℂ))
      (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (W1p.gradient u x k : ℂ)) := fun k ↦
    ⟨by simpa only [Complex.ofReal_re, Opens.coe_mk] using w1p2_hasWeakGrad u k,
      by simpa only [Complex.ofReal_im] using hasMultiIndexWeakDeriv_zero_fun ΩR (unitMultiIndex k)⟩
  have hpw_le := hPW _ _ hgrad_c hzm hm_v hm_g
  have hnv : lpNorm (fun x ↦ (W1p.value u x : ℂ)) (pQ 2) μ = ‖W1p.value u‖ := by
    rw [lpNorm, pQ, ENNReal.ofReal_ofNat, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
      (Complex.ofRealCLM.comp_memLp' hvu_m).aestronglyMeasurable hvu_m.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simp))
  have hng : lpNorm (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (W1p.gradient u x k : ℂ)) (pQ 2) μ =
      ‖W1p.gradient u‖ := by
    rw [lpNorm, pQ, ENNReal.ofReal_ofNat, Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae ?_ hgu_m.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_))
    · exact (memLp_piLp_iff.mpr fun k ↦
        Complex.ofRealCLM.comp_memLp' (memLp_piLp_apply hgu_m k)).aestronglyMeasurable
    · simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, Complex.norm_real]
  rw [hnv, hng] at hpw_le
  nlinarith [norm_nonneg (W1p.value u), norm_nonneg (W1p.gradient u)]

private lemma exists_one_w1p2 {Ω : Set Euclid3} {R : ℝ} (hR : 0 < R)
    (hopen : IsOpen (truncatedDomain Ω R)) :
    let ΩR := truncatedDomain Ω R
    ∃ oneW : W1p volume ⟨ΩR, hopen⟩ 2,
      W1p.value oneW =ᵐ[volume.restrict ΩR] (fun _ ↦ (1 : ℝ)) ∧
      W1p.gradient oneW = 0 := by
  intro ΩR
  let U : Opens Euclid3 := ⟨ΩR, hopen⟩
  let bump : ContDiffBump (0 : Euclid3) := ⟨R, R + 1, hR, by linarith⟩
  have hcb : IsSmoothCompactSupportedOn Set.univ (fun x ↦ bump x) :=
    ⟨bump.hasCompactSupport, bump.contDiff, fun _ _ ↦ trivial⟩
  obtain ⟨oneW, hv0, hg0⟩ := smooth_to_w1p2 (U := U) hcb
  have hv1 : W1p.value oneW =ᵐ[volume.restrict ΩR] fun _ ↦ (1 : ℝ) :=
    hv0.trans ((ae_restrict_iff' hopen.measurableSet).mpr (Eventually.of_forall fun x hx ↦
      bump.one_of_mem_closedBall (ball_subset_closedBall (truncatedDomain_subset_ball Ω R hx))))
  have hg1 : W1p.gradient oneW =ᵐ[volume.restrict ΩR] fun _ ↦ (0 : Euclid3) :=
    hg0.trans ((ae_restrict_iff' hopen.measurableSet).mpr (Eventually.of_forall fun x hx ↦ by
      ext k
      have hev : (fun y ↦ bump y) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds (truncatedDomain_subset_ball Ω R hx)] with y hy
        exact bump.one_of_mem_closedBall (ball_subset_closedBall hy)
      simp [partialDerivReal_apply, hev.fderiv_eq]))
  refine ⟨oneW, hv1, ?_⟩
  exact Lp.ext (hg1.trans (Lp.coeFn_zero Euclid3 2 (volume.restrict (U : Set Euclid3))).symm)

private lemma real_aug_coerc_ineq {C_PW vol a b g m w1 : ℝ} (hvol : 0 < vol)
    (ha : 0 ≤ a) (hw1 : w1 ^ 2 = vol)
    (hpw : b ^ 2 ≤ C_PW ^ 2 * g ^ 2) (htri : a ≤ b + |m / vol| * w1) :
    (1 / max (2 * C_PW ^ 2 + 1) (2 / vol)) * (a ^ 2 + g ^ 2) ≤ g ^ 2 + m * m := by
  have hM_pos : 0 < max (2 * C_PW ^ 2 + 1) (2 / vol) :=
    lt_of_lt_of_le (by positivity : 0 < 2 * C_PW ^ 2 + 1) (le_max_left _ _)
  have hc2 : (|m / vol| * w1) ^ 2 = (1 / vol) * (m * m) := by
    rw [mul_pow, sq_abs, hw1, div_pow, div_mul_eq_mul_div, sq, sq,
      mul_div_mul_right _ _ hvol.ne', one_div, inv_mul_eq_div]
  have hsq2 : (b + |m / vol| * w1) ^ 2 ≤ 2 * b ^ 2 + 2 * (|m / vol| * w1) ^ 2 := by
    nlinarith [sq_nonneg (b - |m / vol| * w1)]
  have ha2 : a ^ 2 ≤ (b + |m / vol| * w1) ^ 2 := by nlinarith
  have h1 : (2 * C_PW ^ 2 + 1) * g ^ 2 ≤ max (2 * C_PW ^ 2 + 1) (2 / vol) * g ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have h2 : (2 / vol) * (m * m) ≤ max (2 * C_PW ^ 2 + 1) (2 / vol) * (m * m) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_self_nonneg _)
  have h2' : 2 * (1 / vol * (m * m)) = (2 / vol) * (m * m) := by ring
  rw [one_div, inv_mul_le_iff₀ hM_pos]
  rw [hc2] at hsq2; linarith

private lemma w1p2_aug_coercive {U : Opens Euclid3} {C_PW vol : ℝ} (hvol : 0 < vol)
    (oneW : W1p volume U 2) (meanCLM : W1p volume U 2 →L[ℝ] ℝ)
    (hone_g : W1p.gradient oneW = 0) (hone_mean : meanCLM oneW = vol)
    (hone_norm_sq : ‖W1p.value oneW‖ ^ 2 = vol)
    (hPW : ∀ u : W1p volume U 2, meanCLM u = 0 →
      ‖W1p.value u‖ ^ 2 ≤ C_PW ^ 2 * ‖W1p.gradient u‖ ^ 2)
    (u : W1p volume U 2) :
    (1 / max (2 * C_PW ^ 2 + 1) (2 / vol)) * ‖u‖ * ‖u‖ ≤
      ‖W1p.gradient u‖ ^ 2 + meanCLM u * meanCLM u := by
  rw [mul_assoc, ← sq, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u]
  let c : ℝ := meanCLM u / vol
  let u₀ : W1p volume U 2 := u - c • oneW
  have hu₀_mean : meanCLM u₀ = 0 := by
    change meanCLM (u - c • oneW) = 0
    rw [map_sub meanCLM, map_smul meanCLM, smul_eq_mul, hone_mean]
    dsimp only [c]; rw [div_mul_cancel₀ _ hvol.ne', sub_self]
  have hu₀_grad : W1p.gradient u₀ = W1p.gradient u := by
    have h1 := map_sub (W1p.gradientL (mu := volume) (Omega := U) (p := 2)) u (c • oneW)
    have h2 := map_smul (W1p.gradientL (mu := volume) (Omega := U) (p := 2)) c oneW
    simp only [W1p.gradientL_apply] at h1 h2
    change W1p.gradient (u - c • oneW) = W1p.gradient u
    rw [h1, h2, hone_g, smul_zero, sub_zero]
  have hpw : ‖W1p.value u₀‖ ^ 2 ≤ C_PW ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
    rw [← hu₀_grad]; exact hPW u₀ hu₀_mean
  have hv_eq : W1p.value u = W1p.value u₀ + c • W1p.value oneW := by
    have h1 := map_sub (W1p.valueL (mu := volume) (Omega := U) (p := 2)) u (c • oneW)
    have h2 := map_smul (W1p.valueL (mu := volume) (Omega := U) (p := 2)) c oneW
    simp only [W1p.valueL_apply] at h1 h2
    change W1p.value u = W1p.value (u - c • oneW) + c • W1p.value oneW
    rw [h1, h2, sub_add_cancel]
  have htri : ‖W1p.value u‖ ≤ ‖W1p.value u₀‖ + |c| * ‖W1p.value oneW‖ := by
    rw [hv_eq]
    exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
  exact real_aug_coerc_ineq hvol (norm_nonneg _) hone_norm_sq hpw htri

private lemma exists_h1_pure_neumann_real {Ω : Set Euclid3} {R : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Euclid3 → ℝ), MemLp g (pQ 2) μ → (∫ x in ΩR, g x) = 0 →
      ∃ (v : Euclid3 → ℝ) (Dv : Euclid3 → Euclid3),
        (∀ k : Fin 3, HasMultiIndexWeakDeriv ΩR (unitMultiIndex k) v (fun x ↦ Dv x k)) ∧
        (∫ x in ΩR, v x) = 0 ∧ MemLp v (pQ 2) μ ∧ MemLp Dv (pQ 2) μ ∧
        (∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Set.univ φ →
          ∫ x in ΩR, ∑ k : Fin 3, Dv x k * partialDerivReal k φ x = ∫ x in ΩR, g x * φ x) ∧
        lpNorm v (pQ 2) μ + lpNorm Dv (pQ 2) μ ≤ C * lpNorm g (pQ 2) μ := by
  intro ΩR μ
  have : IsFiniteMeasure μ := isFiniteMeasure_truncated
  have hopen : IsOpen ΩR := isOpen_truncatedDomain hΩ.isOpen R
  have hvol_pos : 0 < (volume ΩR).toReal := measure_truncated_pos hΩ hR hcompl
  obtain ⟨C_PW, _, hPW⟩ :=
    exists_poincare_wirtinger_truncatedDomain hΩ hR hcompl (q := 2) (by norm_num)
  let U : Opens Euclid3 := ⟨ΩR, hopen⟩
  have hU_eq : (U : Set Euclid3) = ΩR := rfl
  obtain ⟨oneW, hone_v, hone_g⟩ := exists_one_w1p2 hR hopen
  let const1 : Lp ℝ 2 (volume.restrict (U : Set Euclid3)) := W1p.value oneW
  let meanCLM : W1p volume U 2 →L[ℝ] ℝ := (innerSL ℝ const1).comp W1p.valueL
  have hmean_apply (u : W1p volume U 2) : meanCLM u = ∫ x in ΩR, W1p.value u x := by
    have h0 : meanCLM u = ⟪const1, W1p.value u⟫_ℝ := by
      simp only [meanCLM, ContinuousLinearMap.comp_apply, W1p.valueL_apply, innerSL_apply_apply]
    rw [h0, L2.inner_def]
    exact integral_congr_ae (hone_v.mono fun x hx ↦ by
      dsimp only [const1]; rw [hx]; simp [RCLike.inner_apply])
  have hone_mean : meanCLM oneW = (volume ΩR).toReal := by
    rw [hmean_apply, integral_congr_ae hone_v, integral_const]
    change (volume.restrict ΩR).real Set.univ • (1 : ℝ) = (volume ΩR).toReal
    rw [Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one]
  have hone_norm_sq : ‖W1p.value oneW‖ ^ 2 = (volume ΩR).toReal := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have h1 : (∫ x in (U : Set Euclid3), ⟪W1p.value oneW x, W1p.value oneW x⟫_ℝ) =
        ∫ _x in ΩR, (1 : ℝ) :=
      integral_congr_ae (hone_v.mono fun x hx ↦ by dsimp only; rw [hx]; simp)
    rw [h1, integral_const]
    change (volume.restrict ΩR).real Set.univ • (1 : ℝ) = (volume ΩR).toReal
    rw [Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one]
  let B : W1p volume U 2 →L[ℝ] W1p volume U 2 →L[ℝ] ℝ :=
    pullInner (W1p.gradientL (mu := volume) (Omega := U) (p := 2)) + pullInner meanCLM
  have hB_apply (u w : W1p volume U 2) :
      B u w = ⟪W1p.gradient u, W1p.gradient w⟫_ℝ + meanCLM u * meanCLM w := by
    simp only [B, FunLike.coe_add, Pi.add_apply, pullInner_apply, W1p.gradientL_apply,
      RCLike.inner_apply, conj_trivial]; ring
  let M : ℝ := max (2 * C_PW ^ 2 + 1) (2 / (volume ΩR).toReal)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity : 0 < 2 * C_PW ^ 2 + 1) (le_max_left _ _)
  have hB_coerc (u : W1p volume U 2) : (1 / M) * ‖u‖ * ‖u‖ ≤ B u u := by
    rw [hB_apply, real_inner_self_eq_norm_sq]
    exact w1p2_aug_coercive hvol_pos oneW meanCLM hone_g hone_mean hone_norm_sq
      (fun v hv ↦ w1p2_real_poincare_sq hopen hPW v (by rw [← hmean_apply v]; exact hv)) u
  have hcoerc : IsCoercive B := ⟨1 / M, by positivity, hB_coerc⟩
  refine ⟨2 * M, by positivity, fun g hg hg_zm ↦ ?_⟩
  have hg2 : MemLp g 2 (volume.restrict (U : Set Euclid3)) := by
    rw [hU_eq]; rwa [pQ, ENNReal.ofReal_ofNat] at hg
  let gL2 : Lp ℝ 2 (volume.restrict (U : Set Euclid3)) := hg2.toLp g
  let ℓ : StrongDual ℝ (W1p volume U 2) := (innerSL ℝ gL2).comp W1p.valueL
  have hℓ_apply (w : W1p volume U 2) : ℓ w = ⟪gL2, W1p.value w⟫_ℝ := by
    simp only [ℓ, ContinuousLinearMap.comp_apply, W1p.valueL_apply, innerSL_apply_apply]
  obtain ⟨u, hu_eq, _⟩ := hcoerc.existsUnique_forall_eq ℓ
  have hu_zm : meanCLM u = 0 := by
    have h := (hu_eq oneW).trans (hℓ_apply oneW)
    rw [hB_apply, hone_g, inner_zero_right, zero_add, hone_mean, L2.inner_def] at h
    have hae : (fun x ↦ ⟪gL2 x, W1p.value oneW x⟫_ℝ) =ᵐ[volume.restrict (U : Set Euclid3)] g :=
      (hg2.coeFn_toLp.and hone_v).mono fun x ⟨h1, h2⟩ ↦ by
        dsimp only; rw [h1, h2, RCLike.inner_apply]; simp
    rw [integral_congr_ae hae, show (∫ x in (U : Set Euclid3), g x) = 0 from hg_zm] at h
    exact (mul_eq_zero.mp h).resolve_right hvol_pos.ne'
  have hu_norm : ‖u‖ ≤ M * ‖gL2‖ := by
    have h1 := hB_coerc u
    rw [(hu_eq u).trans (hℓ_apply u)] at h1
    have h3 : ⟪gL2, W1p.value u⟫_ℝ ≤ ‖gL2‖ * ‖u‖ :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (W1p.norm_value_le u) (norm_nonneg _))
    by_cases huz : ‖u‖ = 0
    · rw [huz]; positivity
    · have hmul : (1 / M) * ‖u‖ ≤ ‖gL2‖ :=
        le_of_mul_le_mul_right (by linarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm huz))
      rw [one_div, inv_mul_le_iff₀ hM_pos] at hmul; linarith
  refine ⟨fun x ↦ W1p.value u x, fun x ↦ W1p.gradient u x, w1p2_hasWeakGrad u,
    by rw [← hmean_apply u]; exact hu_zm,
    by rw [pQ, ENNReal.ofReal_ofNat]; exact Lp.memLp (W1p.value u),
    by rw [pQ, ENNReal.ofReal_ofNat]; exact Lp.memLp (W1p.gradient u), fun φ hφ ↦ ?_, ?_⟩
  · obtain ⟨w, hw_v, hw_g⟩ := smooth_to_w1p2 (U := U) hφ
    have hvar := (hu_eq w).trans (hℓ_apply w)
    rw [hB_apply, hu_zm, zero_mul, add_zero, w1p2_grad_inner_eq, L2.inner_def] at hvar
    have hlhs : (∫ x in (U : Set Euclid3), ∑ k : Fin 3,
          W1p.gradient u x k * W1p.gradient w x k) =
        ∫ x in ΩR, ∑ k : Fin 3, W1p.gradient u x k * partialDerivReal k φ x :=
      integral_congr_ae (hw_g.mono fun x hx ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hx])
    have hrhs : (∫ x in (U : Set Euclid3), ⟪gL2 x, W1p.value w x⟫_ℝ) = ∫ x in ΩR, g x * φ x :=
      integral_congr_ae ((hg2.coeFn_toLp.and hw_v).mono fun x ⟨h1, h2⟩ ↦ by
        dsimp only; rw [h1, h2, RCLike.inner_apply]; simp [mul_comm])
    rw [← hlhs, hvar, hrhs]
  · have hv_n : lpNorm (fun x ↦ W1p.value u x) (pQ 2) μ = ‖W1p.value u‖ := by
      rw [lpNorm, pQ, ENNReal.ofReal_ofNat, Lp.norm_def]; rfl
    have hDv_n : lpNorm (fun x ↦ W1p.gradient u x) (pQ 2) μ = ‖W1p.gradient u‖ := by
      rw [lpNorm, pQ, ENNReal.ofReal_ofNat, Lp.norm_def]; rfl
    have hg_n : ‖gL2‖ = lpNorm g (pQ 2) μ := by
      rw [Lp.norm_def, lpNorm, pQ, ENNReal.ofReal_ofNat, eLpNorm_congr_ae hg2.coeFn_toLp]; rfl
    rw [hv_n, hDv_n, ← hg_n]
    linarith [W1p.norm_value_le u, W1p.norm_gradient_le u]

private lemma complexify_h1_neumann {D : Set Euclid3} (hD : IsOpen D) {lam C : ℝ} (hC : 0 ≤ C)
    {g : Euclid3 → ℂ} (hg : MemLp g (pQ 2) (volume.restrict D))
    {v_r v_i : Euclid3 → ℝ} {Dv_r Dv_i : Euclid3 → Euclid3}
    (hwk_r : ∀ k : Fin 3, HasMultiIndexWeakDeriv D (unitMultiIndex k) v_r (fun x ↦ Dv_r x k))
    (hwk_i : ∀ k : Fin 3, HasMultiIndexWeakDeriv D (unitMultiIndex k) v_i (fun x ↦ Dv_i x k))
    (hvr : MemLp v_r (pQ 2) (volume.restrict D)) (hvi : MemLp v_i (pQ 2) (volume.restrict D))
    (hDvr : MemLp Dv_r (pQ 2) (volume.restrict D)) (hDvi : MemLp Dv_i (pQ 2) (volume.restrict D))
    (heq_r : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Set.univ φ →
      ∫ x in D, (lam * v_r x * φ x + ∑ k : Fin 3, Dv_r x k * partialDerivReal k φ x) =
        ∫ x in D, (g x).re * φ x)
    (heq_i : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Set.univ φ →
      ∫ x in D, (lam * v_i x * φ x + ∑ k : Fin 3, Dv_i x k * partialDerivReal k φ x) =
        ∫ x in D, (g x).im * φ x)
    (hbd_r : lpNorm v_r (pQ 2) (volume.restrict D) + lpNorm Dv_r (pQ 2) (volume.restrict D) ≤
      C * lpNorm (fun x ↦ (g x).re) (pQ 2) (volume.restrict D))
    (hbd_i : lpNorm v_i (pQ 2) (volume.restrict D) + lpNorm Dv_i (pQ 2) (volume.restrict D) ≤
      C * lpNorm (fun x ↦ (g x).im) (pQ 2) (volume.restrict D)) :
    let μ := volume.restrict D
    let v : Euclid3 → ℂ := fun x ↦ ⟨v_r x, v_i x⟩
    let Dv : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ ⟨Dv_r x k, Dv_i x k⟩
    IsTruncatedNeumannResolvent D lam g v Dv ∧ MemLp v (pQ 2) μ ∧ MemLp Dv (pQ 2) μ ∧
      lpNorm v (pQ 2) μ + lpNorm Dv (pQ 2) μ ≤ 2 * C * lpNorm g (pQ 2) μ := by
  intro μ v Dv
  have hv_m : MemLp v (pQ 2) μ := by
    have h1 := Complex.ofRealCLM.comp_memLp' hvr
    have h2 := (Complex.ofRealCLM.comp_memLp' hvi).const_mul Complex.I
    refine MemLp.ae_eq (Eventually.of_forall fun x ↦ ?_) (h1.add h2)
    apply Complex.ext <;> simp [v]
  have hDv_m : MemLp Dv (pQ 2) μ := memLp_piLp_iff.mpr fun k ↦ by
    have h1 := Complex.ofRealCLM.comp_memLp' (memLp_piLp_apply hDvr k)
    have h2 := (Complex.ofRealCLM.comp_memLp' (memLp_piLp_apply hDvi k)).const_mul Complex.I
    refine MemLp.ae_eq (Eventually.of_forall fun x ↦ ?_) (h1.add h2)
    apply Complex.ext <;> simp [Dv]
  have hsol : IsTruncatedNeumannResolvent D lam g v Dv := by
    have hp1 : (1 : ℝ≥0∞) ≤ pQ 2 := (fact_pQ_ge_one (by norm_num)).out
    refine ⟨hD, fun k ↦ ⟨hwk_r k, hwk_i k⟩, hg.locallyIntegrable hp1, hv_m.locallyIntegrable hp1,
      hDv_m.locallyIntegrable hp1, fun φ hφ ↦ ?_⟩
    have hcr : ∀ x, ((lam : ℂ) * v x * (φ x : ℂ) +
        ∑ k : Fin 3, Dv x k * (partialDerivReal k φ x : ℂ)).re =
        lam * v_r x * φ x + ∑ k : Fin 3, Dv_r x k * partialDerivReal k φ x := fun x ↦ by
      simp [v, Dv, Fin.sum_univ_three]
    have hci : ∀ x, ((lam : ℂ) * v x * (φ x : ℂ) +
        ∑ k : Fin 3, Dv x k * (partialDerivReal k φ x : ℂ)).im =
        lam * v_i x * φ x + ∑ k : Fin 3, Dv_i x k * partialDerivReal k φ x := fun x ↦ by
      simp [v, Dv, Fin.sum_univ_three]
    have hiL : Integrable (fun x ↦ (lam : ℂ) * v x * (φ x : ℂ) +
        ∑ k : Fin 3, Dv x k * (partialDerivReal k φ x : ℂ)) μ :=
      ((integrable_mul_conj (q := 2) (by norm_num) hv_m (memLp_smooth_ofReal hφ)).const_mul _).congr
        (Eventually.of_forall fun x ↦ by ring) |>.add
        (integrable_finsetSum Finset.univ fun k _ ↦
          integrable_mul_conj (q := 2) (by norm_num) (memLp_piLp_apply hDv_m k)
            (memLp_smooth_ofReal (hφ.partialDerivReal k)))
    have hiR : Integrable (fun x ↦ g x * (φ x : ℂ)) μ :=
      integrable_mul_conj (q := 2) (by norm_num) hg (memLp_smooth_ofReal hφ)
    apply Complex.ext
    · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hiL,
        ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hiR]
      simp only [Complex.reCLM_apply, hcr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]; exact heq_r φ hφ
    · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hiL,
        ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hiR]
      simp only [Complex.imCLM_apply, hci, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add]; exact heq_i φ hφ
  have hnv : lpNorm v (pQ 2) μ ≤ lpNorm v_r (pQ 2) μ + lpNorm v_i (pQ 2) μ := by
    have h1 : MemLp (fun x ↦ (v_r x : ℂ)) (pQ 2) μ := Complex.ofRealCLM.comp_memLp' hvr
    have h2 : MemLp (fun x ↦ Complex.I * (v_i x : ℂ)) (pQ 2) μ :=
      (Complex.ofRealCLM.comp_memLp' hvi).const_mul Complex.I
    have heq : v = fun x ↦ (v_r x : ℂ) + Complex.I * (v_i x : ℂ) := by
      ext x; apply Complex.ext <;> simp [v]
    rw [heq]
    have hadd := lpNorm_add_le' (by norm_num) h1 h2
    have hn1 : lpNorm (fun x ↦ (v_r x : ℂ)) (pQ 2) μ = lpNorm v_r (pQ 2) μ := by
      rw [lpNorm, lpNorm]; congr 1
      exact eLpNorm_congr_norm_ae h1.aestronglyMeasurable hvr.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by simp)
    have hn2 : lpNorm (fun x ↦ Complex.I * (v_i x : ℂ)) (pQ 2) μ = lpNorm v_i (pQ 2) μ := by
      rw [lpNorm, lpNorm]; congr 1
      exact eLpNorm_congr_norm_ae h2.aestronglyMeasurable hvi.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by simp)
    rwa [hn1, hn2] at hadd
  have hnDv : lpNorm Dv (pQ 2) μ ≤ lpNorm Dv_r (pQ 2) μ + lpNorm Dv_i (pQ 2) μ := by
    let DrC : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k ↦ (Dv_r x k : ℂ)
    let DiC : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k ↦ Complex.I * (Dv_i x k : ℂ)
    have h1 : MemLp DrC (pQ 2) μ :=
      memLp_piLp_iff.mpr fun k ↦ Complex.ofRealCLM.comp_memLp' (memLp_piLp_apply hDvr k)
    have h2 : MemLp DiC (pQ 2) μ :=
      memLp_piLp_iff.mpr fun k ↦
        (Complex.ofRealCLM.comp_memLp' (memLp_piLp_apply hDvi k)).const_mul Complex.I
    have heq : Dv = fun x ↦ DrC x + DiC x := by
      ext x k; apply Complex.ext <;> simp [Dv, DrC, DiC]
    rw [heq]
    have hadd := lpNorm_add_le' (by norm_num) h1 h2
    have hn1 : lpNorm DrC (pQ 2) μ = lpNorm Dv_r (pQ 2) μ := by
      rw [lpNorm, lpNorm]; congr 1
      refine eLpNorm_congr_norm_ae h1.aestronglyMeasurable hDvr.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      simp only [DrC, EuclideanSpace.norm_eq, Complex.norm_real, Real.norm_eq_abs]
    have hn2 : lpNorm DiC (pQ 2) μ = lpNorm Dv_i (pQ 2) μ := by
      rw [lpNorm, lpNorm]; congr 1
      refine eLpNorm_congr_norm_ae h2.aestronglyMeasurable hDvi.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      simp only [DiC, EuclideanSpace.norm_eq, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
    rwa [hn1, hn2] at hadd
  have hgr_le : lpNorm (fun x ↦ (g x).re) (pQ 2) μ ≤ lpNorm g (pQ 2) μ :=
    ENNReal.toReal_mono hg.eLpNorm_ne_top
      (eLpNorm_mono (Complex.reCLM.comp_memLp' hg).aestronglyMeasurable
        fun x ↦ Complex.abs_re_le_norm (g x))
  have hgi_le : lpNorm (fun x ↦ (g x).im) (pQ 2) μ ≤ lpNorm g (pQ 2) μ :=
    ENNReal.toReal_mono hg.eLpNorm_ne_top
      (eLpNorm_mono (Complex.imCLM.comp_memLp' hg).aestronglyMeasurable
        fun x ↦ Complex.abs_im_le_norm (g x))
  refine ⟨hsol, hv_m, hDv_m, ?_⟩
  nlinarith [hbd_r, hbd_i, hnv, hnDv, hgr_le, hgi_le, hC]

/-- **$H^2(\Omega_R)$ existence and bound for the Neumann resolvent $(\lambda - \Delta) v = g$**
with $\lambda > 0$ and $g \in L^2(\Omega_R; \mathbb{C})$. -/
theorem exists_h2_neumann_resolvent_l2 {Ω : Set Euclid3} {R lam : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hlam : 0 < lam) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∃ C : ℝ, 0 < C ∧ ∀ g : Euclid3 → ℂ, MemLp g (ENNReal.ofReal 2) μ →
      ∃ (v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) (D2v : Euclid3 → Mat3C),
        IsTruncatedNeumannResolvent ΩR lam g v Dv ∧ HasWeakSpatialGradVec ΩR Dv D2v ∧
        MemLp v (ENNReal.ofReal 2) μ ∧ MemLp Dv (ENNReal.ofReal 2) μ ∧
        MemLp D2v (ENNReal.ofReal 2) μ ∧
        lpNorm v (ENNReal.ofReal 2) μ + lpNorm Dv (ENNReal.ofReal 2) μ +
          lpNorm D2v (ENNReal.ofReal 2) μ ≤ C * lpNorm g (ENNReal.ofReal 2) μ := by
  intro ΩR μ
  obtain ⟨Ch2, hCh2_pos, hh2⟩ := global_neumann_h1_to_h2_shift (lam := lam) hΩ hR hcompl
  have hmin_pos : 0 < min lam 1 := lt_min hlam zero_lt_one
  let C1 : ℝ := 2 / min lam 1
  refine ⟨Ch2 * (1 + 2 * C1), by positivity, fun g hg ↦ ?_⟩
  have hgr : MemLp (fun x ↦ (g x).re) (pQ 2) μ := Complex.reCLM.comp_memLp' hg
  have hgi : MemLp (fun x ↦ (g x).im) (pQ 2) μ := Complex.imCLM.comp_memLp' hg
  obtain ⟨vr, Dvr, hwk_r, hvr_m, hDvr_m, heq_r, hbd_r⟩ := exists_h1_neumann_real hΩ hlam hgr
  obtain ⟨vi, Dvi, hwk_i, hvi_m, hDvi_m, heq_i, hbd_i⟩ := exists_h1_neumann_real hΩ hlam hgi
  obtain ⟨hsol, hv_m, hDv_m, hbd1⟩ := complexify_h1_neumann (isOpen_truncatedDomain hΩ.isOpen R)
    (by positivity : (0 : ℝ) ≤ C1) hg hwk_r hwk_i hvr_m hvi_m hDvr_m hDvi_m heq_r heq_i hbd_r hbd_i
  obtain ⟨D2v, hD2v_wk, hD2v_m, hbd2⟩ := hh2 g _ _ hsol hg hv_m hDv_m
  refine ⟨_, _, D2v, hsol, hD2v_wk, hv_m, hDv_m, hD2v_m, ?_⟩
  have h0Dv : 0 ≤ lpNorm (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (⟨Dvr x k, Dvi x k⟩ : ℂ))
      (pQ 2) μ := ENNReal.toReal_nonneg
  have hv_le : lpNorm (fun x ↦ (⟨vr x, vi x⟩ : ℂ)) (pQ 2) μ ≤ 2 * C1 * lpNorm g (pQ 2) μ := by
    linarith
  calc lpNorm (fun x ↦ (⟨vr x, vi x⟩ : ℂ)) (pQ 2) μ +
        lpNorm (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (⟨Dvr x k, Dvi x k⟩ : ℂ)) (pQ 2) μ +
        lpNorm D2v (pQ 2) μ
      ≤ Ch2 * (lpNorm g (pQ 2) μ + lpNorm (fun x ↦ (⟨vr x, vi x⟩ : ℂ)) (pQ 2) μ) := hbd2
    _ ≤ Ch2 * (lpNorm g (pQ 2) μ + 2 * C1 * lpNorm g (pQ 2) μ) :=
        mul_le_mul_of_nonneg_left (by linarith) hCh2_pos.le
    _ = Ch2 * (1 + 2 * C1) * lpNorm g (pQ 2) μ := by ring

/-- **$H^2(\Omega_R)$ existence and bound for the zero-mean pure Neumann problem $-\Delta v = g$**
with zero-mean $g \in L^2(\Omega_R; \mathbb{C})$. -/
theorem exists_h2_pure_neumann_l2 {Ω : Set Euclid3} {R : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∃ C : ℝ, 0 < C ∧ ∀ g : Euclid3 → ℂ, MemLp g (ENNReal.ofReal 2) μ → IsZeroMeanOn ΩR g →
      ∃ (v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) (D2v : Euclid3 → Mat3C),
        IsTruncatedNeumannResolvent ΩR 0 g v Dv ∧ HasWeakSpatialGradVec ΩR Dv D2v ∧
        IsZeroMeanOn ΩR v ∧
        MemLp v (ENNReal.ofReal 2) μ ∧ MemLp Dv (ENNReal.ofReal 2) μ ∧
        MemLp D2v (ENNReal.ofReal 2) μ ∧
        lpNorm v (ENNReal.ofReal 2) μ + lpNorm Dv (ENNReal.ofReal 2) μ +
          lpNorm D2v (ENNReal.ofReal 2) μ ≤ C * lpNorm g (ENNReal.ofReal 2) μ := by
  intro ΩR μ
  have : IsFiniteMeasure μ := isFiniteMeasure_truncated
  obtain ⟨Ch2, hCh2_pos, hh2⟩ := global_neumann_h1_to_h2_shift (lam := 0) hΩ hR hcompl
  obtain ⟨C1, hC1_pos, hpure⟩ := exists_h1_pure_neumann_real hΩ hR hcompl
  refine ⟨Ch2 * (1 + 2 * C1), by positivity, fun g hg hgzm ↦ ?_⟩
  have hgi_int : Integrable g μ := hg.integrable (by norm_num)
  have hgr_zm : ∫ x in ΩR, (g x).re = 0 := by
    have h := congrArg Complex.re (isZeroMeanOn_iff.mp hgzm).2
    rwa [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hgi_int] at h
  have hgi_zm : ∫ x in ΩR, (g x).im = 0 := by
    have h := congrArg Complex.im (isZeroMeanOn_iff.mp hgzm).2
    rwa [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hgi_int] at h
  obtain ⟨vr, Dvr, hwk_r, hvr_zm, hvr_m, hDvr_m, heq_r, hbd_r⟩ :=
    hpure (fun x ↦ (g x).re) (Complex.reCLM.comp_memLp' hg) hgr_zm
  obtain ⟨vi, Dvi, hwk_i, hvi_zm, hvi_m, hDvi_m, heq_i, hbd_i⟩ :=
    hpure (fun x ↦ (g x).im) (Complex.imCLM.comp_memLp' hg) hgi_zm
  obtain ⟨hsol, hv_m, hDv_m, hbd1⟩ := complexify_h1_neumann (isOpen_truncatedDomain hΩ.isOpen R)
    (lam := 0) hC1_pos.le hg hwk_r hwk_i hvr_m hvi_m hDvr_m hDvi_m
    (fun φ hφ ↦ by simpa only [zero_mul, zero_add] using heq_r φ hφ)
    (fun φ hφ ↦ by simpa only [zero_mul, zero_add] using heq_i φ hφ) hbd_r hbd_i
  obtain ⟨D2v, hD2v_wk, hD2v_m, hbd2⟩ := hh2 g _ _ hsol hg hv_m hDv_m
  have hv_zm : IsZeroMeanOn ΩR (fun x ↦ (⟨vr x, vi x⟩ : ℂ)) := by
    have hint : Integrable (fun x ↦ (⟨vr x, vi x⟩ : ℂ)) μ := hv_m.integrable (by norm_num)
    refine isZeroMeanOn_iff.mpr ⟨hint, ?_⟩
    apply Complex.ext
    · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]; exact hvr_zm
    · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]; exact hvi_zm
  refine ⟨_, _, D2v, hsol, hD2v_wk, hv_zm, hv_m, hDv_m, hD2v_m, ?_⟩
  have h0Dv : 0 ≤ lpNorm (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (⟨Dvr x k, Dvi x k⟩ : ℂ))
      (pQ 2) μ := ENNReal.toReal_nonneg
  have hv_le : lpNorm (fun x ↦ (⟨vr x, vi x⟩ : ℂ)) (pQ 2) μ ≤ 2 * C1 * lpNorm g (pQ 2) μ := by
    linarith
  calc lpNorm (fun x ↦ (⟨vr x, vi x⟩ : ℂ)) (pQ 2) μ +
        lpNorm (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (⟨Dvr x k, Dvi x k⟩ : ℂ)) (pQ 2) μ +
        lpNorm D2v (pQ 2) μ
      ≤ Ch2 * (lpNorm g (pQ 2) μ + lpNorm (fun x ↦ (⟨vr x, vi x⟩ : ℂ)) (pQ 2) μ) := hbd2
    _ ≤ Ch2 * (lpNorm g (pQ 2) μ + 2 * C1 * lpNorm g (pQ 2) μ) :=
        mul_le_mul_of_nonneg_left (by linarith) hCh2_pos.le
    _ = Ch2 * (1 + 2 * C1) * lpNorm g (pQ 2) μ := by ring

end TruncatedNeumannH1
end TauCeti.PDE
end
