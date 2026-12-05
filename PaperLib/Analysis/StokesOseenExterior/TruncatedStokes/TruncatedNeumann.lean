/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.TruncatedNeumannLp
public import PaperLib.Analysis.PDE.TruncatedStokes.BoundaryStripCutoff
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Truncated-Domain Neumann Theory and Uniform-in-$s$ Stokes Pressure Estimate

This module re-exports the complete $W^{2,q}(\Omega_R)$ ($1 < q < \infty$) Neumann resolvent and
zero-mean pure Neumann theory from `TruncatedNeumannLp` together with the boundary-strip cutoff
machinery from `BoundaryStripCutoff`, and establishes the uniform-in-$s$ interior-cutoff pressure
estimate for `IsDirichletStokesResolventOn`:

* `exists_truncated_stokes_pressure_bound`: for every $1 < q < \infty$ there exists $C_0 > 0$
  (independent of $\varepsilon$ and $s$) such that for every $\varepsilon > 0$ there exists
  $C_\varepsilon > 0$ (independent of $s$) with
  $$\|\pi\|_{L^q(\Omega_R)} \le C_0 \|F\|_{L^q(\Omega_R)} + \varepsilon \|D^2 u\|_{L^q(\Omega_R)}
    + C_\varepsilon \|Du\|_{L^q(\Omega_R)}$$
  for every zero-mean pressure solution $(u, Du, D^2 u, \pi, D\pi)$ of
  `IsDirichletStokesResolventOn ΩR q s F u Du D2u pi Dpi`.

## Proof strategy

Given a zero-mean pressure $\pi \in W^{1,q}(\Omega_R)$ solving $(i s - \Delta) u + \nabla \pi = F$,
$\mathrm{div}\,u = 0$, $u|_{\partial\Omega_R} = 0$, we take the dual witness
$h \in L^{q'}(\Omega_R)$ for $\|\pi\|_{L^q}$, subtract its mean to form
$h_0 \in L^{q'}_0(\Omega_R)$, and solve the pure
Neumann problem $-\Delta w = h_0$ in $W^{2,q'}(\Omega_R)$ via `exists_truncated_pure_neumann_w2q`.
Testing against $(\pi, D\pi) \in W^{1,q}$ yields $\int \pi h_0 = \int D\pi \cdot Dw$, where:
1. the $(i s u, Dw)$ pairing vanishes identically by zero Dirichlet trace approximation and
   $\mathrm{div}\,u = 0$ (eliminating all $s$-dependence);
2. the $(F, Dw)$ pairing is bounded by $C_0 \|F\|_{L^q} \|h\|_{L^{q'}}$;
3. the $(\Delta u, Dw)$ pairing is split via the interior cutoff $\chi \in C_c^\infty(\Omega_R)$
   from `exists_boundaryStrip_cutoff_bound`: the boundary-strip piece $(1 - \chi) Dw$ contributes
   at most $\varepsilon \|D^2 u\|_{L^q} \|h\|_{L^{q'}}$, while the interior piece $\chi Dw$ is
   integrated by parts once to contribute at most $C_\varepsilon \|Du\|_{L^q} \|h\|_{L^{q'}}$.
-/

public section

noncomputable section

namespace TauCeti.PDE

open PaperLib.Analysis.PDE
open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal

section TruncatedStokesPressure

/-! ### Section 1: Elementary $L^q$ / Hölder Helpers and a.e. Stokes PDE Extraction -/

private abbrev pQ (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal q

private abbrev qConj (q : ℝ) : ℝ := q / (q - 1)

private lemma qConj_gt_one {q : ℝ} (hq : 1 < q) : 1 < qConj q := by
  rw [qConj, one_lt_div (by linarith)]; linarith

private lemma qConj_qConj {q : ℝ} (hq : 1 < q) : qConj (qConj q) = q := by
  have h1 : q - 1 ≠ 0 := by linarith
  have h2 : q / (q - 1) - 1 = 1 / (q - 1) := by field_simp [h1]; ring
  dsimp only [qConj]; rw [h2]; field_simp [h1]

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

private lemma memLp_piLp_apply {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Euclid3} {p : ℝ≥0∞} {f : Euclid3 → WithLp 2 (ι → E)}
    (hf : MemLp f p μ) (i : ι) : MemLp (fun x ↦ f x i) p μ :=
  (memLp_piLp_iff.mp hf) i

private lemma lpNorm_piLp_apply_le {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Euclid3} {p : ℝ≥0∞} {f : Euclid3 → WithLp 2 (ι → E)}
    (hf : MemLp f p μ) (i : ι) :
    lpNorm (fun x ↦ f x i) p μ ≤ lpNorm f p μ :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_ae (memLp_piLp_apply hf i).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ PiLp.norm_apply_le (f x) i))

private lemma lpNorm_add_le' {μ : Measure Euclid3} {q : ℝ} (hq : 1 ≤ q)
    {E : Type*} [NormedAddCommGroup E] {f g : Euclid3 → E}
    (hf : MemLp f (pQ q) μ) (hg : MemLp g (pQ q) μ) :
    lpNorm (fun x ↦ f x + g x) (pQ q) μ ≤ lpNorm f (pQ q) μ + lpNorm g (pQ q) μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQ q := (fact_pQ_ge_one hq).out
  have h : eLpNorm (f + g) (pQ q) μ ≤ eLpNorm f (pQ q) μ + eLpNorm g (pQ q) μ :=
    eLpNorm_add_le hp1
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    h).trans_eq (ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top)

private lemma memLp_bdd_smul_real {μ : Measure Euclid3} {p : ℝ≥0∞} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Euclid3 → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (ha_c : Continuous a) (ha_bd : ∀ x, ‖a x‖ ≤ B) {v : Euclid3 → E} (hv : MemLp v p μ) :
    MemLp (fun x ↦ a x • v x) p μ :=
  (hv.const_smul B).mono (ha_c.aestronglyMeasurable.smul hv.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hB]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using ha_bd x) (norm_nonneg _))

private lemma memLp_bdd_mul_real {μ : Measure Euclid3} {p : ℝ≥0∞} {a : Euclid3 → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (ha_c : Continuous a) (ha_bd : ∀ x, ‖a x‖ ≤ B) {v : Euclid3 → ℂ}
    (hv : MemLp v p μ) : MemLp (fun x ↦ (a x : ℂ) * v x) p μ :=
  (memLp_bdd_smul_real hB ha_c ha_bd hv).ae_eq (Eventually.of_forall fun _ ↦ Complex.real_smul ..)

private lemma integrable_mul_conj {μ : Measure Euclid3} {q : ℝ} (hq : 1 < q)
    {f g : Euclid3 → ℂ} (hf : MemLp f (pQ q) μ) (hg : MemLp g (pQ (qConj q)) μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  have : ENNReal.HolderConjugate (pQ q) (pQ (qConj q)) := holderConj_pQ hq
  exact hf.integrable_mul hg

private lemma norm_integral_mul_le {μ : Measure Euclid3} {q : ℝ} (hq : 1 < q)
    {f g : Euclid3 → ℂ} (hf : MemLp f (pQ q) μ) (hg : MemLp g (pQ (qConj q)) μ) :
    ‖∫ x, f x * g x ∂μ‖ ≤ lpNorm f (pQ q) μ * lpNorm g (pQ (qConj q)) μ := by
  have hle : (∫⁻ x, ‖f x * g x‖ₑ ∂μ) ≤ eLpNorm f (pQ q) μ * eLpNorm g (pQ (qConj q)) μ := by
    have hq0 : pQ q ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hq'0 : pQ (qConj q) ≠ 0 := (ENNReal.ofReal_pos.mpr (by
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

private lemma tendsto_integral_mul_left_conj {μ : Measure Euclid3} {q : ℝ} (hq : 1 < q)
    {fn : ℕ → Euclid3 → ℂ} {f g : Euclid3 → ℂ}
    (hfn : ∀ n, MemLp (fn n) (pQ q) μ) (hf : MemLp f (pQ q) μ) (hg : MemLp g (pQ (qConj q)) μ)
    (ht : Tendsto (fun n ↦ lpNorm (fun x ↦ fn n x - f x) (pQ q) μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, fn n x * g x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa [zero_mul] using ht.mul_const (lpNorm g (pQ (qConj q)) μ))
  have hsub : (∫ x, fn n x * g x ∂μ) - (∫ x, f x * g x ∂μ) =
      ∫ x, (fn n x - f x) * g x ∂μ := by
    rw [← integral_sub (integrable_mul_conj hq (hfn n) hg) (integrable_mul_conj hq hf hg)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [hsub]
  exact norm_integral_mul_le hq ((hfn n).sub hf) hg

private lemma tendsto_integral_mul_right_conj {μ : Measure Euclid3} {q : ℝ} (hq : 1 < q)
    {f : Euclid3 → ℂ} {gn : ℕ → Euclid3 → ℂ} {g : Euclid3 → ℂ}
    (hf : MemLp f (pQ q) μ) (hgn : ∀ n, MemLp (gn n) (pQ (qConj q)) μ)
    (hg : MemLp g (pQ (qConj q)) μ)
    (ht : Tendsto (fun n ↦ lpNorm (fun x ↦ gn n x - g x) (pQ (qConj q)) μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, f x * gn n x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
  have hf' : MemLp f (pQ (qConj (qConj q))) μ := by rwa [qConj_qConj hq]
  have h := tendsto_integral_mul_left_conj (qConj_gt_one hq) hgn hg hf' ht
  have hcomm (a b : Euclid3 → ℂ) : (∫ x, a x * b x ∂μ) = ∫ x, b x * a x ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  rw [hcomm g f] at h
  exact h.congr fun n ↦ hcomm (gn n) f

private lemma memLp_smooth_ofReal_on {D : Set Euclid3} {r : ℝ} {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn D φ) :
    MemLp (fun x ↦ (φ x : ℂ)) (pQ r) (volume.restrict D) :=
  (Complex.ofRealCLM.comp_memLp'
    (hφ.2.1.continuous.memLp_of_hasCompactSupport hφ.1)).mono_measure Measure.restrict_le_self

private lemma isSmoothCompactSupportedOn_zero (D : Set Euclid3) :
    IsSmoothCompactSupportedOn D (fun _ : Euclid3 ↦ (0 : ℝ)) :=
  ⟨HasCompactSupport.zero, contDiff_const, by simp [tsupport]⟩

private lemma ae_eq_zero_of_forall_setIntegral_mul_test_eq_zero {D : Set Euclid3} (hD : IsOpen D)
    {f : Euclid3 → ℂ} (hf : LocallyIntegrableOn f D volume)
    (h : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn D φ →
      ∫ x in D, f x * (φ x : ℂ) = 0) :
    f =ᵐ[volume.restrict D] 0 := by
  have hae := hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf fun φ hcd hcpt hts ↦ by
    have hsm : (fun x ↦ φ x • f x) = fun x ↦ f x * (φ x : ℂ) := by
      ext x; rw [Complex.real_smul, mul_comm]
    rw [hsm, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hts hmem), Complex.ofReal_zero,
        mul_zero]]
    exact h φ ⟨hcpt, hcd, hts⟩
  exact (ae_restrict_iff' hD.measurableSet).mpr hae

private lemma ae_div_zero_of_isDirichletStokesResolventOn {D : Set Euclid3} (hD : IsOpen D)
    {q s : ℝ} (hq : 1 < q) [IsFiniteMeasure (volume.restrict D)]
    {F u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    {pi : Euclid3 → ℂ} {Dpi : Euclid3 → Vec3C}
    (hsol : IsDirichletStokesResolventOn D q s F u Du D2u pi Dpi)
    (hu : MemLp u (pQ q) (volume.restrict D)) (hDu : MemLp Du (pQ q) (volume.restrict D)) :
    (fun x ↦ ∑ k : Fin 3, Du x (k, k)) =ᵐ[volume.restrict D] 0 := by
  set μ := volume.restrict D
  have hp1 : (1 : ℝ≥0∞) ≤ pQ q := (fact_pQ_ge_one hq.le).out
  rcases hsol with ⟨hdist, _, hhess, _⟩
  have hloc : LocallyIntegrableOn (fun x ↦ ∑ k : Fin 3, Du x (k, k)) D volume :=
    IntegrableOn.locallyIntegrableOn
      (integrable_finsetSum Finset.univ fun k _ ↦ (memLp_piLp_apply hDu (k, k)).integrable hp1)
  refine ae_eq_zero_of_forall_setIntegral_mul_test_eq_zero hD hloc fun φ hφ ↦ ?_
  have hi_u (k : Fin 3) : Integrable (fun x ↦ u x k * (partialDerivReal k φ x : ℂ)) μ :=
    integrable_mul_conj hq (memLp_piLp_apply hu k)
      (memLp_smooth_ofReal_on (hφ.partialDerivReal k))
  have hi_Du (k : Fin 3) : Integrable (fun x ↦ Du x (k, k) * (φ x : ℂ)) μ :=
    integrable_mul_conj hq (memLp_piLp_apply hDu (k, k)) (memLp_smooth_ofReal_on hφ)
  have hd := hdist.2.2.2.1 φ hφ
  rw [integral_finsetSum Finset.univ fun k _ ↦ hi_u k] at hd
  have hsum : ∫ x in D, (∑ k : Fin 3, Du x (k, k)) * (φ x : ℂ) =
      ∑ k : Fin 3, ∫ x in D, Du x (k, k) * (φ x : ℂ) := by
    simp_rw [Finset.sum_mul]
    exact integral_finsetSum Finset.univ fun k _ ↦ hi_Du k
  rw [hsum]
  have hneg : ∑ k : Fin 3, ∫ x in D, Du x (k, k) * (φ x : ℂ) =
      -∑ k : Fin 3, ∫ x in D, u x k * (partialDerivReal k φ x : ℂ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hibp := (hhess.1 k k).setIntegral_mul_eq hφ
    rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
      neg_one_mul] at hibp
    rw [hibp, neg_neg]
  rw [hneg, hd, neg_zero]

private lemma ae_momentum_of_isDirichletStokesResolventOn {D : Set Euclid3} (hD : IsOpen D)
    {q s : ℝ} (hq : 1 < q) [IsFiniteMeasure (volume.restrict D)]
    {F u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    {pi : Euclid3 → ℂ} {Dpi : Euclid3 → Vec3C}
    (hsol : IsDirichletStokesResolventOn D q s F u Du D2u pi Dpi)
    (hF : MemLp F (pQ q) (volume.restrict D)) (hu : MemLp u (pQ q) (volume.restrict D))
    (hD2u : MemLp D2u (pQ q) (volume.restrict D)) (hpi : MemLp pi (pQ q) (volume.restrict D))
    (hDpi : MemLp Dpi (pQ q) (volume.restrict D)) (j : Fin 3) :
    (fun x ↦ Dpi x j) =ᵐ[volume.restrict D]
      fun x ↦ F x j + (∑ k : Fin 3, D2u x (j, k, k)) - (Complex.I * (s : ℂ)) * u x j := by
  set μ := volume.restrict D
  have hp1 : (1 : ℝ≥0∞) ≤ pQ q := (fact_pQ_ge_one hq.le).out
  rcases hsol with ⟨hdist, _, hhess, hpgrad⟩
  let diff : Euclid3 → ℂ := fun x ↦
    (Complex.I * (s : ℂ)) * u x j - (∑ k : Fin 3, D2u x (j, k, k)) + Dpi x j - F x j
  have hdiff_m : MemLp diff (pQ q) μ :=
    ((((memLp_piLp_apply hu j).const_mul (Complex.I * (s : ℂ))).sub
      (memLp_finsetSum Finset.univ fun k _ ↦ memLp_piLp_apply hD2u (j, k, k))).add
      (memLp_piLp_apply hDpi j)).sub (memLp_piLp_apply hF j)
  have hzero : diff =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_mul_test_eq_zero hD
      (IntegrableOn.locallyIntegrableOn (hdiff_m.integrable hp1)) fun φ hφ ↦ ?_
    let Φ : Euclid3 → Fin 3 → ℝ := fun x j' ↦ if j' = j then φ x else 0
    have hΦ (j' : Fin 3) : IsSmoothCompactSupportedOn D (fun x ↦ Φ x j') := by
      by_cases hjj : j' = j
      · simpa [Φ, hjj] using hφ
      · simpa [Φ, hjj] using isSmoothCompactSupportedOn_zero D
    have hd := hdist.2.2.2.2 Φ hΦ
    have hΦ_eq : (fun y ↦ Φ y j) = φ := by ext y; simp [Φ]
    have hΦ_ne {j' : Fin 3} (hj' : j' ≠ j) : (fun y ↦ Φ y j') = fun _ ↦ (0 : ℝ) := by
      ext y; simp [Φ, hj']
    have hmd0 (k : Fin 3) (x : Euclid3) :
        multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) (fun _ ↦ (0 : ℝ)) x = 0 := by
      rw [multiIndexPartialDeriv_add _ _ contDiff_const, multiIndexPartialDeriv_unitMultiIndex,
        multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_const]
      exact congrFun (partialDerivReal_const k 0) x
    have hi_u : Integrable (fun x ↦ (Complex.I * (s : ℂ)) * u x j * (φ x : ℂ)) μ :=
      ((integrable_mul_conj hq (memLp_piLp_apply hu j) (memLp_smooth_ofReal_on hφ)).const_mul
        (Complex.I * (s : ℂ))).congr (Eventually.of_forall fun x ↦ by ring)
    have hi_lap (k : Fin 3) : Integrable (fun x ↦ u x j *
        (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) μ :=
      integrable_mul_conj hq (memLp_piLp_apply hu j)
        (memLp_smooth_ofReal_on (hφ.multiIndexPartialDeriv _))
    have hi_d2u (k : Fin 3) : Integrable (fun x ↦ D2u x (j, k, k) * (φ x : ℂ)) μ :=
      integrable_mul_conj hq (memLp_piLp_apply hD2u (j, k, k)) (memLp_smooth_ofReal_on hφ)
    have hi_pi : Integrable (fun x ↦ pi x * (partialDerivReal j φ x : ℂ)) μ :=
      integrable_mul_conj hq hpi (memLp_smooth_ofReal_on (hφ.partialDerivReal j))
    have hi_Dpi : Integrable (fun x ↦ Dpi x j * (φ x : ℂ)) μ :=
      integrable_mul_conj hq (memLp_piLp_apply hDpi j) (memLp_smooth_ofReal_on hφ)
    have hi_F : Integrable (fun x ↦ F x j * (φ x : ℂ)) μ :=
      integrable_mul_conj hq (memLp_piLp_apply hF j) (memLp_smooth_ofReal_on hφ)
    have hrhs : ∫ x in D, (∑ j' : Fin 3, F x j' * (Φ x j' : ℂ)) =
        ∫ x in D, F x j * (φ x : ℂ) := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Finset.sum_eq_single j]
      · simp [Φ]
      · intro j' _ hj'; simp [Φ, hj']
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hlhs : ∫ x in D, ((∑ j' : Fin 3, u x j' *
          ((Complex.I * (s : ℂ)) * (Φ x j' : ℂ) -
            ((0 : ℝ) : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j' : ℝ) : ℂ) +
            ((0 : ℝ) : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
              (partialDerivReal k (fun y ↦ Φ y j') x : ℂ)) -
            (∑ k : Fin 3, (multiIndexPartialDeriv
              (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j') x : ℂ)) +
            ((0 : ℝ) : ℂ) * (partialDerivReal 0 (fun y ↦ Φ y j') x : ℂ))) -
          pi x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) =
        (∫ x in D, (Complex.I * (s : ℂ)) * u x j * (φ x : ℂ)) -
        (∑ k : Fin 3, ∫ x in D, u x j *
          (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) -
        (∫ x in D, pi x * (partialDerivReal j φ x : ℂ)) := by
      have hi12 : Integrable (fun x ↦ (Complex.I * (s : ℂ)) * u x j * (φ x : ℂ) -
          ∑ k : Fin 3, u x j *
            (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) μ :=
        hi_u.sub (integrable_finsetSum Finset.univ fun k _ ↦ hi_lap k)
      rw [← integral_finsetSum Finset.univ fun k _ ↦ hi_lap k,
        ← integral_sub hi_u (integrable_finsetSum Finset.univ fun k _ ↦ hi_lap k),
        ← integral_sub hi12 hi_pi]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hsum1 : (∑ j' : Fin 3, u x j' *
          ((Complex.I * (s : ℂ)) * (Φ x j' : ℂ) -
            ((0 : ℝ) : ℂ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j' : ℝ) : ℂ) +
            ((0 : ℝ) : ℂ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
              (partialDerivReal k (fun y ↦ Φ y j') x : ℂ)) -
            (∑ k : Fin 3, (multiIndexPartialDeriv
              (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j') x : ℂ)) +
            ((0 : ℝ) : ℂ) * (partialDerivReal 0 (fun y ↦ Φ y j') x : ℂ))) =
          u x j * ((Complex.I * (s : ℂ)) * (φ x : ℂ) -
            ∑ k : Fin 3, (multiIndexPartialDeriv
              (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) := by
        rw [Finset.sum_eq_single j]
        · simp [Φ]
        · intro j' _ hj'; simp [Φ, hj', hmd0]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hsum2 : ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ) =
          (partialDerivReal j φ x : ℂ) := by
        rw [Finset.sum_eq_single j]
        · simp [hΦ_eq]
        · intro k _ hkj; simp [hΦ_ne hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hsum1, hsum2, mul_sub, Finset.mul_sum]
      ring
    have hibp_lap (k : Fin 3) :
        ∫ x in D, u x j *
          (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ) =
        ∫ x in D, D2u x (j, k, k) * (φ x : ℂ) := by
      have hm := (hhess.2 j k k).1.setIntegral_mul_eq hφ
      rw [show multiIndexAbs (unitMultiIndex k + unitMultiIndex k) = 2 by
        rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex]] at hm
      simpa only [neg_one_sq, one_mul] using hm
    have hibp_pi : ∫ x in D, pi x * (partialDerivReal j φ x : ℂ) =
        -∫ x in D, Dpi x j * (φ x : ℂ) := by
      have hm := (hpgrad j).setIntegral_mul_eq hφ
      rwa [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
        neg_one_mul] at hm
    have hcomb : (∫ x in D, (Complex.I * (s : ℂ)) * u x j * (φ x : ℂ)) -
        (∑ k : Fin 3, ∫ x in D, D2u x (j, k, k) * (φ x : ℂ)) +
        (∫ x in D, Dpi x j * (φ x : ℂ)) - (∫ x in D, F x j * (φ x : ℂ)) = 0 := by
      rw [hlhs, hrhs] at hd
      simp_rw [hibp_lap] at hd
      rw [hibp_pi, sub_neg_eq_add] at hd
      exact sub_eq_zero.mpr hd
    have hsplit : ∫ x in D, diff x * (φ x : ℂ) =
        (∫ x in D, (Complex.I * (s : ℂ)) * u x j * (φ x : ℂ)) -
        (∑ k : Fin 3, ∫ x in D, D2u x (j, k, k) * (φ x : ℂ)) +
        (∫ x in D, Dpi x j * (φ x : ℂ)) - (∫ x in D, F x j * (φ x : ℂ)) := by
      have h1 : Integrable (fun x ↦ (Complex.I * (s : ℂ)) * u x j * (φ x : ℂ) -
          ∑ k : Fin 3, D2u x (j, k, k) * (φ x : ℂ)) μ :=
        hi_u.sub (integrable_finsetSum Finset.univ fun k _ ↦ hi_d2u k)
      have h12 : Integrable (fun x ↦ (Complex.I * (s : ℂ)) * u x j * (φ x : ℂ) -
          (∑ k : Fin 3, D2u x (j, k, k) * (φ x : ℂ)) + Dpi x j * (φ x : ℂ)) μ :=
        h1.add hi_Dpi
      rw [← integral_finsetSum Finset.univ fun k _ ↦ hi_d2u k,
        ← integral_sub hi_u (integrable_finsetSum Finset.univ fun k _ ↦ hi_d2u k),
        ← integral_add h1 hi_Dpi, ← integral_sub h12 hi_F]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp only [diff, sub_mul, add_mul, Finset.sum_mul])
    rw [hsplit, hcomb]
  refine hzero.mono fun x hx ↦ ?_
  simp only [Pi.zero_apply, diff] at hx
  linear_combination hx

/-! ### Section 2: Zero-Trace Annihilation of $i s u$ and Interior-Cutoff IBP -/

private lemma sum_integral_mul_grad_eq_zero_of_zeroTrace_divZero {D : Set Euclid3} (hD : IsOpen D)
    {R q : ℝ} (hR : 0 < R) (hsub : D ⊆ ball 0 R) (hq : 1 < q)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {w : Euclid3 → ℂ} {Dw : Euclid3 → Vec3C}
    (htrace : HasZeroDirichletTraceOn D q u Du)
    (hdiv : (fun x ↦ ∑ j : Fin 3, Du x (j, j)) =ᵐ[volume.restrict D] 0)
    (hw_wk : HasWeakGradScalarOn D w Dw)
    (hw : MemLp w (pQ (qConj q)) (volume.restrict D))
    (hDw : MemLp Dw (pQ (qConj q)) (volume.restrict D)) :
    ∑ j : Fin 3, ∫ x in D, u x j * Dw x j = 0 := by
  set μ := volume.restrict D
  obtain ⟨hu, hDu, Φseq, hΦ, htend⟩ :=
    hasZeroDirichletTraceOn_approx_on_bounded hD hR hsub htrace
  have hΦ_m (n : ℕ) (j : Fin 3) : MemLp (fun x ↦ Φseq n x j) (pQ q) μ := by
    have hre := memLp_smooth_ofReal_on (r := q) (hΦ n j).1
    have him := (memLp_smooth_ofReal_on (r := q) (hΦ n j).2).const_mul Complex.I
    refine (hre.add him).ae_eq (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]; rw [mul_comm, Complex.re_add_im]
  have hGΦ_m (n : ℕ) (j : Fin 3) :
      MemLp (fun x ↦ classicalGradVec3C (Φseq n) x (j, j)) (pQ q) μ := by
    have hre := memLp_smooth_ofReal_on (r := q) ((hΦ n j).1.partialDerivReal j)
    have him := (memLp_smooth_ofReal_on (r := q) ((hΦ n j).2.partialDerivReal j)).const_mul
      Complex.I
    refine (hre.add him).ae_eq (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, classicalGradVec3C_apply]
  have hΦ_u_t (j : Fin 3) :
      Tendsto (fun n ↦ lpNorm (fun x ↦ Φseq n x j - u x j) (pQ q) μ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) htend
    have hneg : lpNorm (fun x ↦ Φseq n x j - u x j) (pQ q) μ =
        lpNorm (fun x ↦ u x j - Φseq n x j) (pQ q) μ := by
      have heq : (fun x ↦ Φseq n x j - u x j) = -(fun x ↦ u x j - Φseq n x j) := by
        ext x; simp
      rw [heq]; simp [lpNorm]
    rw [hneg, sobolevW1qNormOn_def]
    have hle : lpNorm (fun x ↦ u x j - Φseq n x j) (pQ q) μ ≤
        lpNorm (fun x ↦ u x - Φseq n x) (pQ q) μ :=
      lpNorm_piLp_apply_le (hu.sub (memLp_piLp_iff.mpr (hΦ_m n))) j
    linarith [lpNorm_nonneg (f := fun x ↦ Du x - classicalGradVec3C (Φseq n) x)
      (p := pQ q) (μ := μ)]
  have hGΦ_Du_t (j : Fin 3) :
      Tendsto (fun n ↦ lpNorm (fun x ↦ classicalGradVec3C (Φseq n) x (j, j) - Du x (j, j))
        (pQ q) μ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) htend
    have hneg : lpNorm (fun x ↦ classicalGradVec3C (Φseq n) x (j, j) - Du x (j, j)) (pQ q) μ =
        lpNorm (fun x ↦ Du x (j, j) - classicalGradVec3C (Φseq n) x (j, j)) (pQ q) μ := by
      have heq : (fun x ↦ classicalGradVec3C (Φseq n) x (j, j) - Du x (j, j)) =
          -(fun x ↦ Du x (j, j) - classicalGradVec3C (Φseq n) x (j, j)) := by ext x; simp
      rw [heq]; simp [lpNorm]
    rw [hneg, sobolevW1qNormOn_def]
    have hG_m : MemLp (classicalGradVec3C (Φseq n)) (pQ q) μ :=
      memLp_piLp_iff.mpr fun p ↦ by
        have hre := memLp_smooth_ofReal_on (r := q) ((hΦ n p.1).1.partialDerivReal p.2)
        have him := (memLp_smooth_ofReal_on (r := q) ((hΦ n p.1).2.partialDerivReal p.2)).const_mul
          Complex.I
        refine (hre.add him).ae_eq (Eventually.of_forall fun x ↦ ?_)
        simp only [Pi.add_apply, classicalGradVec3C_apply]
    have hle : lpNorm (fun x ↦ Du x (j, j) - classicalGradVec3C (Φseq n) x (j, j)) (pQ q) μ ≤
        lpNorm (fun x ↦ Du x - classicalGradVec3C (Φseq n) x) (pQ q) μ :=
      lpNorm_piLp_apply_le (hDu.sub hG_m) (j, j)
    linarith [lpNorm_nonneg (f := fun x ↦ u x - Φseq n x) (p := pQ q) (μ := μ)]
  have hibp_n (n : ℕ) (j : Fin 3) :
      ∫ x in D, Φseq n x j * Dw x j =
        -∫ x in D, classicalGradVec3C (Φseq n) x (j, j) * w x := by
    have hre := (hw_wk j).setIntegral_mul_eq (hΦ n j).1
    have him := (hw_wk j).setIntegral_mul_eq (hΦ n j).2
    rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
      neg_one_mul] at hre him
    have hi_re : Integrable (fun x ↦ ((Φseq n x j).re : ℂ) * Dw x j) μ :=
      integrable_mul_conj hq (memLp_smooth_ofReal_on (hΦ n j).1) (memLp_piLp_apply hDw j)
    have hi_dre : Integrable
        (fun x ↦ (partialDerivReal j (fun y ↦ (Φseq n y j).re) x : ℂ) * w x) μ :=
      integrable_mul_conj hq (memLp_smooth_ofReal_on ((hΦ n j).1.partialDerivReal j)) hw
    have hL : ∫ x in D, Φseq n x j * Dw x j =
        (∫ x in D, ((Φseq n x j).re : ℂ) * Dw x j) +
          Complex.I * ∫ x in D, ((Φseq n x j).im : ℂ) * Dw x j := by
      rw [← integral_const_mul, ← integral_add hi_re
        ((integrable_mul_conj hq (memLp_smooth_ofReal_on (hΦ n j).2)
          (memLp_piLp_apply hDw j)).const_mul Complex.I)]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only
        have hs : Φseq n x j = ((Φseq n x j).re : ℂ) + Complex.I * ((Φseq n x j).im : ℂ) := by
          simpa [mul_comm] using (Complex.re_add_im (Φseq n x j)).symm
        conv_lhs => rw [hs]
        ring)
    have hR : ∫ x in D, classicalGradVec3C (Φseq n) x (j, j) * w x =
        (∫ x in D, (partialDerivReal j (fun y ↦ (Φseq n y j).re) x : ℂ) * w x) +
          Complex.I * ∫ x in D, (partialDerivReal j (fun y ↦ (Φseq n y j).im) x : ℂ) * w x := by
      rw [← integral_const_mul, ← integral_add hi_dre
        ((integrable_mul_conj hq (memLp_smooth_ofReal_on ((hΦ n j).2.partialDerivReal j))
          hw).const_mul Complex.I)]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp only [classicalGradVec3C_apply]; ring)
    have hre' : ∫ x in D, ((Φseq n x j).re : ℂ) * Dw x j =
        -∫ x in D, (partialDerivReal j (fun y ↦ (Φseq n y j).re) x : ℂ) * w x := by
      rw [show (∫ x in D, ((Φseq n x j).re : ℂ) * Dw x j) =
            ∫ x in D, Dw x j * ((Φseq n x j).re : ℂ) from
          integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _),
        show (∫ x in D, (partialDerivReal j (fun y ↦ (Φseq n y j).re) x : ℂ) * w x) =
            ∫ x in D, w x * (partialDerivReal j (fun y ↦ (Φseq n y j).re) x : ℂ) from
          integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _), hre, neg_neg]
    have him' : ∫ x in D, ((Φseq n x j).im : ℂ) * Dw x j =
        -∫ x in D, (partialDerivReal j (fun y ↦ (Φseq n y j).im) x : ℂ) * w x := by
      rw [show (∫ x in D, ((Φseq n x j).im : ℂ) * Dw x j) =
            ∫ x in D, Dw x j * ((Φseq n x j).im : ℂ) from
          integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _),
        show (∫ x in D, (partialDerivReal j (fun y ↦ (Φseq n y j).im) x : ℂ) * w x) =
            ∫ x in D, w x * (partialDerivReal j (fun y ↦ (Φseq n y j).im) x : ℂ) from
          integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _), him, neg_neg]
    rw [hL, hR, hre', him']; ring
  have hLt (j : Fin 3) :=
    tendsto_integral_mul_left_conj hq (fun n ↦ hΦ_m n j) (memLp_piLp_apply hu j)
      (memLp_piLp_apply hDw j) (hΦ_u_t j)
  have hRt (j : Fin 3) :=
    (tendsto_integral_mul_left_conj hq (fun n ↦ hGΦ_m n j) (memLp_piLp_apply hDu (j, j))
      hw (hGΦ_Du_t j)).neg
  have hj_eq (j : Fin 3) : ∫ x in D, u x j * Dw x j = -∫ x in D, Du x (j, j) * w x :=
    tendsto_nhds_unique ((hLt j).congr fun n ↦ hibp_n n j) (hRt j)
  rw [Finset.sum_congr rfl fun j _ ↦ hj_eq j, Finset.sum_neg_distrib,
    ← integral_finsetSum Finset.univ fun j _ ↦
      integrable_mul_conj hq (memLp_piLp_apply hDu (j, j)) hw]
  have hae0 : (fun x ↦ ∑ j : Fin 3, Du x (j, j) * w x) =ᵐ[μ] 0 :=
    hdiv.mono fun x hx ↦ by
      simp only [Pi.zero_apply] at hx ⊢
      rw [← Finset.sum_mul, hx, zero_mul]
  rw [integral_congr_ae hae0]; simp

private lemma ibp_cutoff_w1q_w1q' {Ω : Set Euclid3} {R q : ℝ}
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
  set ΩR := truncatedDomain Ω R
  set μ := volume.restrict ΩR
  set q' := qConj q
  have hq'1 : 1 ≤ q' := (qConj_gt_one hq).le
  obtain ⟨B₀, hB₀⟩ := hχ.1.exists_bound_of_continuous hχ.2.1.continuous
  obtain ⟨B₁, hB₁⟩ :=
    (hχ.partialDerivReal k).1.exists_bound_of_continuous (hχ.partialDerivReal k).2.1.continuous
  have hB₀_nn : 0 ≤ B₀ := (norm_nonneg _).trans (hB₀ 0)
  have hB₁_nn : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0)
  have hmul_c (a : Euclid3 → ℝ) (B : ℝ) (hB : 0 ≤ B) (ha_c : Continuous a)
      (ha_bd : ∀ x, ‖a x‖ ≤ B) {v : Euclid3 → ℂ} (hv : MemLp v (pQ q') μ) :
      MemLp (fun x ↦ (a x : ℂ) * v x) (pQ q') μ :=
    memLp_bdd_mul_real hB ha_c ha_bd hv
  have hmul_tendsto (a : Euclid3 → ℝ) (B : ℝ) (hB : 0 ≤ B) (ha_c : Continuous a)
      (ha_bd : ∀ x, ‖a x‖ ≤ B) {vn : ℕ → Euclid3 → ℝ} {v : Euclid3 → ℝ}
      (hvn : ∀ n, MemLp (vn n) (pQ q') μ) (hv : MemLp v (pQ q') μ)
      (ht : Tendsto (fun n ↦ lpNorm (fun x ↦ vn n x - v x) (pQ q') μ) atTop (𝓝 0)) :
      Tendsto (fun n ↦ lpNorm (fun x ↦ (a x : ℂ) * (vn n x : ℂ) - (a x : ℂ) * (v x : ℂ))
        (pQ q') μ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_)
      (by simpa [mul_zero] using ht.const_mul B)
    have hsm : AEStronglyMeasurable
        (fun x ↦ (a x : ℂ) * (vn n x : ℂ) - (a x : ℂ) * (v x : ℂ)) μ :=
      ((Complex.continuous_ofReal.comp ha_c).aestronglyMeasurable.mul
        (Complex.ofRealCLM.comp_memLp' (hvn n)).aestronglyMeasurable).sub
        ((Complex.continuous_ofReal.comp ha_c).aestronglyMeasurable.mul
          (Complex.ofRealCLM.comp_memLp' hv).aestronglyMeasurable)
    have hbd : ∀ᵐ x ∂μ, ‖(a x : ℂ) * (vn n x : ℂ) - (a x : ℂ) * (v x : ℂ)‖ ≤
        ‖B • (vn n x - v x)‖ := Eventually.of_forall fun x ↦ by
      rw [← mul_sub, norm_mul, Complex.norm_real, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_nonneg hB,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using ha_bd x) (abs_nonneg _)
    have hsm_B : MemLp (fun x ↦ B • (vn n x - v x)) (pQ q') μ := ((hvn n).sub hv).const_smul B
    have hle := ENNReal.toReal_mono hsm_B.eLpNorm_ne_top (eLpNorm_mono_ae hsm hbd)
    have hsc : eLpNorm (fun x ↦ B • (vn n x - v x)) (pQ q') μ =
        ‖B‖ₑ * eLpNorm (fun x ↦ vn n x - v x) (pQ q') μ :=
      eLpNorm_const_smul B (fun x ↦ vn n x - v x) (pQ q') μ
    rw [hsc, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs, abs_of_nonneg hB] at hle
    exact hle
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
    have hφn_c (n : ℕ) : MemLp (fun x ↦ (φn n x : ℂ)) (pQ q') μ :=
      Complex.ofRealCLM.comp_memLp' (hφn_m n)
    have hdφn_c (n : ℕ) : MemLp (fun x ↦ (partialDerivReal k (φn n) x : ℂ)) (pQ q') μ :=
      Complex.ofRealCLM.comp_memLp' (hdφn_m n)
    have hv_c : MemLp (fun x ↦ (v x : ℂ)) (pQ q') μ := Complex.ofRealCLM.comp_memLp' hv
    have hDv_c : MemLp (fun x ↦ (Dv x k : ℂ)) (pQ q') μ :=
      Complex.ofRealCLM.comp_memLp' (memLp_piLp_apply hDv k)
    have ht1_k : Tendsto (fun n ↦ lpNorm (fun x ↦ partialDerivReal k (φn n) x - Dv x k)
        (pQ q') μ) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ by
        have htot : MemLp (fun x ↦ WithLp.toLp 2 (fun l : Fin 3 ↦ partialDerivReal l (φn n) x) -
            Dv x) (pQ q') μ :=
          (memLp_piLp_iff.mpr fun l ↦
            (((hφn n).partialDerivReal l).2.1.continuous.memLp_of_hasCompactSupport
              ((hφn n).partialDerivReal l).1).mono_measure Measure.restrict_le_self).sub hDv
        exact ENNReal.toReal_mono htot.eLpNorm_ne_top
          (eLpNorm_mono_ae ((hdφn_m n).sub (memLp_piLp_apply hDv k)).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ by
              simpa only [PiLp.sub_apply] using PiLp.norm_apply_le
                (WithLp.toLp 2 (fun l : Fin 3 ↦ partialDerivReal l (φn n) x) - Dv x) k))) ht1
    have hψn (n : ℕ) : IsSmoothCompactSupportedOn ΩR (fun x ↦ χ x * φn n x) :=
      ⟨hχ.1.mul_right, hχ.2.1.mul (hφn n).2.1,
        (tsupport_mul_subset_left (f := χ) (g := φn n)).trans hχ.2.2⟩
    have hleib (n : ℕ) (x : Euclid3) :
        partialDerivReal k (fun y ↦ χ y * φn n y) x =
          partialDerivReal k χ x * φn n x + χ x * partialDerivReal k (φn n) x := by
      rw [partialDerivReal_apply, partialDerivReal_apply, partialDerivReal_apply,
        fderiv_fun_mul (hχ.2.1.differentiable (by simp) x)
          ((hφn n).2.1.differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    have hibp_n (n : ℕ) : ∫ x in ΩR, df x * ((χ x : ℂ) * (φn n x : ℂ)) =
        -∫ x in ΩR, f x * ((partialDerivReal k χ x : ℂ) * (φn n x : ℂ) +
          (χ x : ℂ) * (partialDerivReal k (φn n) x : ℂ)) := by
      have hm := hf_wk.setIntegral_mul_eq (hψn n)
      rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
        neg_one_mul] at hm
      have hL_eq : (∫ x in ΩR, df x * ((χ x : ℂ) * (φn n x : ℂ))) =
          ∫ x in ΩR, df x * ((fun y ↦ χ y * φn n y) x : ℂ) :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; push_cast; rfl)
      have hR_eq : (∫ x in ΩR, f x * ((partialDerivReal k χ x : ℂ) * (φn n x : ℂ) +
            (χ x : ℂ) * (partialDerivReal k (φn n) x : ℂ))) =
          ∫ x in ΩR, f x * (partialDerivReal k (fun y ↦ χ y * φn n y) x : ℂ) :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [hleib n x]; push_cast; rfl)
      rw [hL_eq, hR_eq, hm, neg_neg]
    have hLt := tendsto_integral_mul_right_conj hq hdf
      (fun n ↦ hmul_c χ B₀ hB₀_nn hχ.2.1.continuous hB₀ (hφn_c n))
      (hmul_c χ B₀ hB₀_nn hχ.2.1.continuous hB₀ hv_c)
      (hmul_tendsto χ B₀ hB₀_nn hχ.2.1.continuous hB₀ hφn_m hv ht0)
    have hRt1 := tendsto_integral_mul_right_conj hq hf
      (fun n ↦ hmul_c (partialDerivReal k χ) B₁ hB₁_nn
        (hχ.partialDerivReal k).2.1.continuous hB₁ (hφn_c n))
      (hmul_c (partialDerivReal k χ) B₁ hB₁_nn
        (hχ.partialDerivReal k).2.1.continuous hB₁ hv_c)
      (hmul_tendsto (partialDerivReal k χ) B₁ hB₁_nn
        (hχ.partialDerivReal k).2.1.continuous hB₁ hφn_m hv ht0)
    have hRt2 := tendsto_integral_mul_right_conj hq hf
      (fun n ↦ hmul_c χ B₀ hB₀_nn hχ.2.1.continuous hB₀ (hdφn_c n))
      (hmul_c χ B₀ hB₀_nn hχ.2.1.continuous hB₀ hDv_c)
      (hmul_tendsto χ B₀ hB₀_nn hχ.2.1.continuous hB₀ hdφn_m (memLp_piLp_apply hDv k) ht1_k)
    have hRt_comb : Tendsto (fun n ↦ -∫ x in ΩR,
        f x * ((partialDerivReal k χ x : ℂ) * (φn n x : ℂ) +
          (χ x : ℂ) * (partialDerivReal k (φn n) x : ℂ))) atTop
        (𝓝 (-∫ x in ΩR, f x * ((partialDerivReal k χ x : ℂ) * (v x : ℂ) +
          (χ x : ℂ) * (Dv x k : ℂ)))) := by
      have hadd := (hRt1.add hRt2).neg
      have hlim_eq : -((∫ x in ΩR, f x * ((partialDerivReal k χ x : ℂ) * (v x : ℂ))) +
          (∫ x in ΩR, f x * ((χ x : ℂ) * (Dv x k : ℂ)))) =
          -∫ x in ΩR, f x * ((partialDerivReal k χ x : ℂ) * (v x : ℂ) +
            (χ x : ℂ) * (Dv x k : ℂ)) := by
        rw [← integral_add
          (integrable_mul_conj hq hf (hmul_c (partialDerivReal k χ) B₁ hB₁_nn
            (hχ.partialDerivReal k).2.1.continuous hB₁ hv_c))
          (integrable_mul_conj hq hf (hmul_c χ B₀ hB₀_nn hχ.2.1.continuous hB₀ hDv_c))]
        congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      rw [hlim_eq] at hadd
      refine hadd.congr fun n ↦ ?_
      rw [← integral_add
        (integrable_mul_conj hq hf (hmul_c (partialDerivReal k χ) B₁ hB₁_nn
          (hχ.partialDerivReal k).2.1.continuous hB₁ (hφn_c n)))
        (integrable_mul_conj hq hf (hmul_c χ B₀ hB₀_nn hχ.2.1.continuous hB₀ (hdφn_c n)))]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    exact tendsto_nhds_unique (hLt.congr hibp_n) hRt_comb
  have hre := hreal (fun x ↦ (w x).re) (fun x ↦ WithLp.toLp 2 fun l : Fin 3 ↦ (Dw x l).re)
    (fun l ↦ (hw_wk l).1) (Complex.reCLM.comp_memLp' hw)
    (memLp_piLp_iff.mpr fun l ↦ Complex.reCLM.comp_memLp' (memLp_piLp_apply hDw l))
  have him := hreal (fun x ↦ (w x).im) (fun x ↦ WithLp.toLp 2 fun l : Fin 3 ↦ (Dw x l).im)
    (fun l ↦ (hw_wk l).2) (Complex.imCLM.comp_memLp' hw)
    (memLp_piLp_iff.mpr fun l ↦ Complex.imCLM.comp_memLp' (memLp_piLp_apply hDw l))
  have hre_m : MemLp (fun x ↦ ((w x).re : ℂ)) (pQ q') μ :=
    Complex.ofRealCLM.comp_memLp' (Complex.reCLM.comp_memLp' hw)
  have him_m : MemLp (fun x ↦ ((w x).im : ℂ)) (pQ q') μ :=
    Complex.ofRealCLM.comp_memLp' (Complex.imCLM.comp_memLp' hw)
  have hDre_m : MemLp (fun x ↦ ((Dw x k).re : ℂ)) (pQ q') μ :=
    Complex.ofRealCLM.comp_memLp' (Complex.reCLM.comp_memLp' (memLp_piLp_apply hDw k))
  have hDim_m : MemLp (fun x ↦ ((Dw x k).im : ℂ)) (pQ q') μ :=
    Complex.ofRealCLM.comp_memLp' (Complex.imCLM.comp_memLp' (memLp_piLp_apply hDw k))
  have hL : ∫ x in ΩR, df x * ((χ x : ℂ) * w x) =
      (∫ x in ΩR, df x * ((χ x : ℂ) * ((w x).re : ℂ))) +
        Complex.I * ∫ x in ΩR, df x * ((χ x : ℂ) * ((w x).im : ℂ)) := by
    rw [← integral_const_mul, ← integral_add
      (integrable_mul_conj hq hdf (hmul_c χ B₀ hB₀_nn hχ.2.1.continuous hB₀ hre_m))
      ((integrable_mul_conj hq hdf (hmul_c χ B₀ hB₀_nn hχ.2.1.continuous hB₀ him_m)).const_mul
        Complex.I)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      have hs : w x = ((w x).re : ℂ) + Complex.I * ((w x).im : ℂ) := by
        simpa [mul_comm] using (Complex.re_add_im (w x)).symm
      conv_lhs => rw [hs]
      ring)
  have hR : ∫ x in ΩR, f x * ((partialDerivReal k χ x : ℂ) * w x + (χ x : ℂ) * Dw x k) =
      (∫ x in ΩR, f x * ((partialDerivReal k χ x : ℂ) * ((w x).re : ℂ) +
          (χ x : ℂ) * ((Dw x k).re : ℂ))) +
        Complex.I * ∫ x in ΩR, f x * ((partialDerivReal k χ x : ℂ) * ((w x).im : ℂ) +
          (χ x : ℂ) * ((Dw x k).im : ℂ)) := by
    have hm_re : MemLp (fun x ↦ (partialDerivReal k χ x : ℂ) * ((w x).re : ℂ) +
        (χ x : ℂ) * ((Dw x k).re : ℂ)) (pQ q') μ :=
      (hmul_c (partialDerivReal k χ) B₁ hB₁_nn
          (hχ.partialDerivReal k).2.1.continuous hB₁ hre_m).add
        (hmul_c χ B₀ hB₀_nn hχ.2.1.continuous hB₀ hDre_m)
    have hm_im : MemLp (fun x ↦ (partialDerivReal k χ x : ℂ) * ((w x).im : ℂ) +
        (χ x : ℂ) * ((Dw x k).im : ℂ)) (pQ q') μ :=
      (hmul_c (partialDerivReal k χ) B₁ hB₁_nn
          (hχ.partialDerivReal k).2.1.continuous hB₁ him_m).add
        (hmul_c χ B₀ hB₀_nn hχ.2.1.continuous hB₀ hDim_m)
    rw [← integral_const_mul, ← integral_add (integrable_mul_conj hq hf hm_re)
      ((integrable_mul_conj hq hf hm_im).const_mul Complex.I)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      have hsw : w x = ((w x).re : ℂ) + Complex.I * ((w x).im : ℂ) := by
        simpa [mul_comm] using (Complex.re_add_im (w x)).symm
      have hsd : Dw x k = ((Dw x k).re : ℂ) + Complex.I * ((Dw x k).im : ℂ) := by
        simpa [mul_comm] using (Complex.re_add_im (Dw x k)).symm
      conv_lhs => rw [hsw, hsd]
      ring)
  rw [hL, hR, hre, him]; ring

/-! ### Section 3: Main Uniform-in-$s$ Pressure Estimate for the Truncated Stokes Resolvent -/

/-- **Uniform-in-$s$ interior-cutoff pressure estimate for `IsDirichletStokesResolventOn`**:
for every $1 < q < \infty$ there exists $C_0 > 0$ (independent of $\varepsilon$ and $s$) such that
for every $\varepsilon > 0$ there exists $C_\varepsilon > 0$ (independent of $s$) with
$$\|\pi\|_{L^q(\Omega_R)} \le C_0 \|F\|_{L^q(\Omega_R)} + \varepsilon \|D^2 u\|_{L^q(\Omega_R)}
  + C_\varepsilon \|Du\|_{L^q(\Omega_R)}$$
for every strong Dirichlet Stokes resolvent solution with zero-mean pressure. -/
theorem exists_truncated_stokes_pressure_bound {Ω : Set Euclid3} {R q : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hq : 1 < q) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, 0 < C_ε ∧
      ∀ (s : ℝ) (F u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C)
        (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
        IsDirichletStokesResolventOn ΩR q s F u Du D2u pi Dpi →
        IsZeroMeanOn ΩR pi →
        MemLp F (ENNReal.ofReal q) μ → MemLp u (ENNReal.ofReal q) μ →
        MemLp Du (ENNReal.ofReal q) μ → MemLp D2u (ENNReal.ofReal q) μ →
        MemLp pi (ENNReal.ofReal q) μ → MemLp Dpi (ENNReal.ofReal q) μ →
        lpNorm pi (ENNReal.ofReal q) μ ≤
          C₀ * lpNorm F (ENNReal.ofReal q) μ +
          ε * lpNorm D2u (ENNReal.ofReal q) μ +
          C_ε * lpNorm Du (ENNReal.ofReal q) μ := by
  intro ΩR μ
  have : IsFiniteMeasure μ := isFiniteMeasure_truncated
  have hopen : IsOpen ΩR := isOpen_truncatedDomain hΩ.isOpen R
  have hsub : ΩR ⊆ ball 0 R := truncatedDomain_subset_ball Ω R
  set q' := qConj q
  have hq' : 1 < q' := qConj_gt_one hq
  obtain ⟨C_N, hCN_pos, hNeum⟩ := exists_truncated_pure_neumann_w2q hΩ hR hcompl hq'
  obtain ⟨C_b, δ₀, hCb_pos, hδ₀_pos, hCut⟩ := exists_boundaryStrip_cutoff_bound hΩ hR hcompl hq'
  refine ⟨6 * C_N, by positivity, fun ε hε ↦ ?_⟩
  let K : ℝ := 18 * C_b * C_N + 1
  have hK_pos : 0 < K := by positivity
  let δ : ℝ := min (δ₀ / 2) ((ε / K) ^ q')
  have hδ_pos : 0 < δ := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) q')
  have hδ_lt : δ < δ₀ := (min_le_left _ _).trans_lt (by linarith)
  have hδ_rpow : 18 * C_b * C_N * δ ^ (1 / q') ≤ ε := by
    have hle1 : δ ^ (1 / q') ≤ ((ε / K) ^ q') ^ (1 / q') :=
      Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) (by positivity)
    rw [← Real.rpow_mul (by positivity : 0 ≤ ε / K), mul_one_div_cancel (by linarith : q' ≠ 0),
      Real.rpow_one] at hle1
    have hK_ge : 18 * C_b * C_N ≤ K := by dsimp only [K]; linarith
    calc 18 * C_b * C_N * δ ^ (1 / q')
        ≤ 18 * C_b * C_N * (ε / K) := mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_right hK_ge (by positivity)
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  obtain ⟨χ, hχ_scs, hχ_01, _, hχ_vec⟩ := hCut δ hδ_pos hδ_lt
  have hB_ex (k : Fin 3) : ∃ Bk : ℝ, ∀ x : Euclid3, ‖partialDerivReal k χ x‖ ≤ Bk :=
    (hχ_scs.partialDerivReal k).1.exists_bound_of_continuous
      (hχ_scs.partialDerivReal k).2.1.continuous
  choose B hB using hB_ex
  let M_χ : ℝ := 1 + ∑ k : Fin 3, max 0 (B k)
  have hM_ge1 : 1 ≤ M_χ := by
    dsimp only [M_χ]
    have hnn : 0 ≤ ∑ k : Fin 3, max 0 (B k) := Finset.sum_nonneg fun k _ ↦ le_max_left 0 (B k)
    linarith
  have hM_pos : 0 < M_χ := by linarith
  have hB_le_M (k : Fin 3) (x : Euclid3) : ‖partialDerivReal k χ x‖ ≤ M_χ := by
    have h1 : ‖partialDerivReal k χ x‖ ≤ max 0 (B k) := (hB k x).trans (le_max_right 0 (B k))
    have h2 : max 0 (B k) ≤ ∑ l : Fin 3, max 0 (B l) :=
      Finset.single_le_sum (fun l _ ↦ le_max_left 0 (B l)) (Finset.mem_univ k)
    dsimp only [M_χ]; linarith
  have hχ_bd (x : Euclid3) : ‖χ x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hχ_01 x).1]; exact (hχ_01 x).2
  refine ⟨18 * M_χ * C_N, by positivity,
    fun s F u Du D2u pi Dpi hsol hpi_zm hF hu hDu hD2u hpi hDpi ↦ ?_⟩
  have hM_nn : 0 ≤ 6 * C_N * lpNorm F (pQ q) μ + ε * lpNorm D2u (pQ q) μ +
      18 * M_χ * C_N * lpNorm Du (pQ q) μ := by
    have h1 := lpNorm_nonneg (f := F) (p := pQ q) (μ := μ)
    have h2 := lpNorm_nonneg (f := D2u) (p := pQ q) (μ := μ)
    have h3 := lpNorm_nonneg (f := Du) (p := pQ q) (μ := μ)
    positivity
  refine lpNorm_le_of_dual_bound hq hM_nn hpi ?_
  set h := dualWitness q pi
  obtain ⟨hh_m, _, _⟩ := dualWitness_props hq hpi
  set c : ℂ := ((volume ΩR).toReal : ℂ)⁻¹ * ∫ x in ΩR, h x
  set h₀ : Euclid3 → ℂ := fun x ↦ h x - c
  obtain ⟨hh₀_zm, hh₀_m, hh₀_le⟩ := subtract_mean_props hΩ hR hcompl hq' hh_m
  obtain ⟨w, Dw, D2w, hw_sol, hD2w_wk, _, hw_m, hDw_m, hD2w_m, hw_bd⟩ :=
    hNeum h₀ hh₀_m hh₀_zm
  have hDw_D2w_le : lpNorm Dw (pQ q') μ + lpNorm D2w (pQ q') μ ≤ 2 * C_N * lpNorm h (pQ q') μ := by
    have h0w : 0 ≤ lpNorm w (pQ q') μ := lpNorm_nonneg
    have h1 : lpNorm Dw (pQ q') μ + lpNorm D2w (pQ q') μ ≤ C_N * lpNorm h₀ (pQ q') μ := by
      have hw_bd' : lpNorm w (pQ q') μ + lpNorm Dw (pQ q') μ + lpNorm D2w (pQ q') μ ≤
          C_N * lpNorm h₀ (pQ q') μ := hw_bd
      linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left hh₀_le hCN_pos.le).trans_eq (by ring))
  have hDw_le : lpNorm Dw (pQ q') μ ≤ 2 * C_N * lpNorm h (pQ q') μ := by
    linarith [lpNorm_nonneg (f := D2w) (p := pQ q') (μ := μ)]
  have hint_h0 : ∫ x in ΩR, pi x * h x = ∫ x in ΩR, pi x * h₀ x := by
    have hsub_i : (∫ x in ΩR, pi x * h₀ x) =
        (∫ x in ΩR, pi x * h x) - (∫ x in ΩR, pi x * c) := by
      rw [← integral_sub (integrable_mul_conj hq hpi hh_m)
        (integrable_mul_conj hq hpi (memLp_const c))]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [h₀]; ring)
    have hpc0 : ∫ x in ΩR, pi x * c = 0 := by rw [integral_mul_const, hpi_zm.2, zero_mul]
    rw [hsub_i, hpc0, sub_zero]
  have hpi_q'' : MemLp pi (pQ (qConj q')) μ := by rwa [qConj_qConj hq]
  have hDpi_q'' : MemLp Dpi (pQ (qConj q')) μ := by rwa [qConj_qConj hq]
  have htest := isTruncatedNeumannResolvent_test_w1p hΩ hR hcompl hq' hw_sol hh₀_m hw_m hDw_m
    hsol.2.2.2 hpi_q'' hDpi_q''
  have hpair_Dpi : ∫ x in ΩR, pi x * h₀ x = ∑ j : Fin 3, ∫ x in ΩR, Dpi x j * Dw x j := by
    have hcomm1 : ∫ x in ΩR, pi x * h₀ x = ∫ x in ΩR, h₀ x * pi x :=
      integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
    rw [hcomm1, ← htest]
    simp only [Complex.ofReal_zero, zero_mul, zero_add]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      (integrable_mul_conj hq (memLp_piLp_apply hDpi j) (memLp_piLp_apply hDw_m j)).congr
        (Eventually.of_forall fun x ↦ mul_comm _ _)]
    exact Finset.sum_congr rfl fun j _ ↦
      integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hdiv : (fun x ↦ ∑ j : Fin 3, Du x (j, j)) =ᵐ[μ] 0 :=
    ae_div_zero_of_isDirichletStokesResolventOn hopen hq hsol hu hDu
  have his_zero : ∑ j : Fin 3, ∫ x in ΩR, u x j * Dw x j = 0 :=
    sum_integral_mul_grad_eq_zero_of_zeroTrace_divZero hopen hR hsub hq hsol.2.1 hdiv
      hw_sol.hasWeakGrad hw_m hDw_m
  have hdecomp : ∫ x in ΩR, pi x * h x =
      (∑ j : Fin 3, ∫ x in ΩR, F x j * Dw x j) +
      (∑ j : Fin 3, ∑ k : Fin 3, ∫ x in ΩR, D2u x (j, k, k) * Dw x j) := by
    rw [hint_h0, hpair_Dpi]
    have hj_eq (j : Fin 3) : ∫ x in ΩR, Dpi x j * Dw x j =
        (∫ x in ΩR, F x j * Dw x j) +
        (∑ k : Fin 3, ∫ x in ΩR, D2u x (j, k, k) * Dw x j) -
        (Complex.I * (s : ℂ)) * (∫ x in ΩR, u x j * Dw x j) := by
      have hmom := ae_momentum_of_isDirichletStokesResolventOn hopen hq hsol hF hu hD2u hpi hDpi j
      have hiF := integrable_mul_conj hq (memLp_piLp_apply hF j) (memLp_piLp_apply hDw_m j)
      have hiD2 (k : Fin 3) :=
        integrable_mul_conj hq (memLp_piLp_apply hD2u (j, k, k)) (memLp_piLp_apply hDw_m j)
      have hiu := integrable_mul_conj hq (memLp_piLp_apply hu j) (memLp_piLp_apply hDw_m j)
      have hi12 : Integrable
          (fun x ↦ F x j * Dw x j + ∑ k : Fin 3, D2u x (j, k, k) * Dw x j) μ :=
        hiF.add (integrable_finsetSum Finset.univ fun k _ ↦ hiD2 k)
      rw [← integral_finsetSum Finset.univ fun k _ ↦ hiD2 k,
        ← integral_add hiF (integrable_finsetSum Finset.univ fun k _ ↦ hiD2 k),
        ← integral_const_mul, ← integral_sub hi12 (hiu.const_mul (Complex.I * (s : ℂ)))]
      exact integral_congr_ae (hmom.mono fun x hx ↦ by
        dsimp only at hx ⊢
        rw [hx]
        simp only [sub_mul, add_mul, Finset.sum_mul]; ring)
    simp_rw [hj_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      his_zero, mul_zero, sub_zero]
  have hF_bd : ‖∑ j : Fin 3, ∫ x in ΩR, F x j * Dw x j‖ ≤
      6 * C_N * lpNorm F (pQ q) μ * lpNorm h (pQ q') μ := by
    calc ‖∑ j : Fin 3, ∫ x in ΩR, F x j * Dw x j‖
        ≤ ∑ j : Fin 3, ‖∫ x in ΩR, F x j * Dw x j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin 3, lpNorm (fun x ↦ F x j) (pQ q) μ * lpNorm (fun x ↦ Dw x j) (pQ q') μ :=
          Finset.sum_le_sum fun j _ ↦
            norm_integral_mul_le hq (memLp_piLp_apply hF j) (memLp_piLp_apply hDw_m j)
      _ ≤ ∑ _j : Fin 3, lpNorm F (pQ q) μ * lpNorm Dw (pQ q') μ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul (lpNorm_piLp_apply_le hF j)
            (lpNorm_piLp_apply_le hDw_m j) lpNorm_nonneg lpNorm_nonneg
      _ = 3 * lpNorm F (pQ q) μ * lpNorm Dw (pQ q') μ := by simp; ring
      _ ≤ 3 * lpNorm F (pQ q) μ * (2 * C_N * lpNorm h (pQ q') μ) :=
          mul_le_mul_of_nonneg_left hDw_le (mul_nonneg (by norm_num) lpNorm_nonneg)
      _ = 6 * C_N * lpNorm F (pQ q) μ * lpNorm h (pQ q') μ := by ring
  have h1mχ_bd (x : Euclid3) : ‖1 - χ x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hχ_01 x).2])]; linarith [(hχ_01 x).1]
  have hstrip_m (j : Fin 3) :
      MemLp (fun x ↦ ((1 - χ x : ℝ) : ℂ) * Dw x j) (pQ q') μ :=
    memLp_bdd_mul_real zero_le_one (continuous_const.sub hχ_scs.2.1.continuous) h1mχ_bd
      (memLp_piLp_apply hDw_m j)
  have hcut_m (j : Fin 3) : MemLp (fun x ↦ (χ x : ℂ) * Dw x j) (pQ q') μ :=
    memLp_bdd_mul_real zero_le_one hχ_scs.2.1.continuous hχ_bd (memLp_piLp_apply hDw_m j)
  have hstrip_full_m : MemLp (fun x ↦ (1 - χ x) • Dw x) (pQ q') μ :=
    memLp_bdd_smul_real zero_le_one (continuous_const.sub hχ_scs.2.1.continuous) h1mχ_bd hDw_m
  have hstrip_j_le (j : Fin 3) :
      lpNorm (fun x ↦ ((1 - χ x : ℝ) : ℂ) * Dw x j) (pQ q') μ ≤
        lpNorm (fun x ↦ (1 - χ x) • Dw x) (pQ q') μ :=
    ENNReal.toReal_mono hstrip_full_m.eLpNorm_ne_top
      (eLpNorm_mono_ae (hstrip_m j).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        have h1 := PiLp.norm_apply_le ((1 - χ x) • Dw x) j
        simpa only [PiLp.smul_apply, Complex.real_smul] using h1))
  have hstrip_bd : lpNorm (fun x ↦ (1 - χ x) • Dw x) (pQ q') μ ≤
      2 * C_b * C_N * δ ^ (1 / q') * lpNorm h (pQ q') μ := by
    have h1 := hχ_vec Dw D2w hD2w_wk hDw_m hD2w_m
    calc lpNorm (fun x ↦ (1 - χ x) • Dw x) (pQ q') μ
        ≤ C_b * δ ^ (1 / q') * (lpNorm Dw (pQ q') μ + lpNorm D2w (pQ q') μ) := h1
      _ ≤ C_b * δ ^ (1 / q') * (2 * C_N * lpNorm h (pQ q') μ) :=
          mul_le_mul_of_nonneg_left hDw_D2w_le (by positivity)
      _ = 2 * C_b * C_N * δ ^ (1 / q') * lpNorm h (pQ q') μ := by ring
  have hterm_jk (j k : Fin 3) : ‖∫ x in ΩR, D2u x (j, k, k) * Dw x j‖ ≤
      2 * C_b * C_N * δ ^ (1 / q') * lpNorm D2u (pQ q) μ * lpNorm h (pQ q') μ +
      2 * M_χ * C_N * lpNorm Du (pQ q) μ * lpNorm h (pQ q') μ := by
    have hsplit : ∫ x in ΩR, D2u x (j, k, k) * Dw x j =
        (∫ x in ΩR, D2u x (j, k, k) * (((1 - χ x : ℝ) : ℂ) * Dw x j)) +
        (∫ x in ΩR, D2u x (j, k, k) * ((χ x : ℂ) * Dw x j)) := by
      rw [← integral_add (integrable_mul_conj hq (memLp_piLp_apply hD2u (j, k, k)) (hstrip_m j))
        (integrable_mul_conj hq (memLp_piLp_apply hD2u (j, k, k)) (hcut_m j))]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by push_cast; ring)
    have hpartA : ‖∫ x in ΩR, D2u x (j, k, k) * (((1 - χ x : ℝ) : ℂ) * Dw x j)‖ ≤
        2 * C_b * C_N * δ ^ (1 / q') * lpNorm D2u (pQ q) μ * lpNorm h (pQ q') μ := by
      calc ‖∫ x in ΩR, D2u x (j, k, k) * (((1 - χ x : ℝ) : ℂ) * Dw x j)‖
          ≤ lpNorm (fun x ↦ D2u x (j, k, k)) (pQ q) μ *
              lpNorm (fun x ↦ ((1 - χ x : ℝ) : ℂ) * Dw x j) (pQ q') μ :=
            norm_integral_mul_le hq (memLp_piLp_apply hD2u (j, k, k)) (hstrip_m j)
        _ ≤ lpNorm D2u (pQ q) μ * lpNorm (fun x ↦ (1 - χ x) • Dw x) (pQ q') μ :=
            mul_le_mul (lpNorm_piLp_apply_le hD2u (j, k, k)) (hstrip_j_le j)
              lpNorm_nonneg lpNorm_nonneg
        _ ≤ lpNorm D2u (pQ q) μ * (2 * C_b * C_N * δ ^ (1 / q') * lpNorm h (pQ q') μ) :=
            mul_le_mul_of_nonneg_left hstrip_bd lpNorm_nonneg
        _ = 2 * C_b * C_N * δ ^ (1 / q') * lpNorm D2u (pQ q) μ * lpNorm h (pQ q') μ := by ring
    have hpartB : ‖∫ x in ΩR, D2u x (j, k, k) * ((χ x : ℂ) * Dw x j)‖ ≤
        2 * M_χ * C_N * lpNorm Du (pQ q) μ * lpNorm h (pQ q') μ := by
      have hD2w_row_m : MemLp (fun x ↦ WithLp.toLp 2 fun l : Fin 3 ↦ D2w x (j, l)) (pQ q') μ :=
        memLp_piLp_iff.mpr fun l ↦ memLp_piLp_apply hD2w_m (j, l)
      have hibp := ibp_cutoff_w1q_w1q' hΩ hR hcompl hq hχ_scs k (hsol.2.2.1.2 j k k).2
        (memLp_piLp_apply hDu (j, k)) (memLp_piLp_apply hD2u (j, k, k))
        (fun l ↦ hD2w_wk j l) (memLp_piLp_apply hDw_m j) hD2w_row_m
      rw [hibp, norm_neg]
      have hm1 : MemLp (fun x ↦ (partialDerivReal k χ x : ℂ) * Dw x j) (pQ q') μ :=
        memLp_bdd_mul_real hM_pos.le (hχ_scs.partialDerivReal k).2.1.continuous (hB_le_M k)
          (memLp_piLp_apply hDw_m j)
      have hm2 : MemLp (fun x ↦ (χ x : ℂ) * D2w x (j, k)) (pQ q') μ :=
        memLp_bdd_mul_real zero_le_one hχ_scs.2.1.continuous hχ_bd
          (memLp_piLp_apply hD2w_m (j, k))
      have h1_le : lpNorm (fun x ↦ (partialDerivReal k χ x : ℂ) * Dw x j) (pQ q') μ ≤
          M_χ * lpNorm Dw (pQ q') μ := by
        have hM_m : MemLp (fun x ↦ M_χ • Dw x) (pQ q') μ := hDw_m.const_smul M_χ
        have hle := ENNReal.toReal_mono hM_m.eLpNorm_ne_top
          (eLpNorm_mono_ae hm1.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
            simp only [norm_mul, Complex.norm_real, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg hM_pos.le]
            exact mul_le_mul (by simpa [Real.norm_eq_abs] using hB_le_M k x)
              (PiLp.norm_apply_le (Dw x) j) (norm_nonneg _) hM_pos.le))
        have hsc : eLpNorm (fun x ↦ M_χ • Dw x) (pQ q') μ = ‖M_χ‖ₑ * eLpNorm Dw (pQ q') μ :=
          eLpNorm_const_smul M_χ Dw (pQ q') μ
        rw [hsc, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs,
          abs_of_nonneg hM_pos.le] at hle
        exact hle
      have h2_le : lpNorm (fun x ↦ (χ x : ℂ) * D2w x (j, k)) (pQ q') μ ≤
          M_χ * lpNorm D2w (pQ q') μ := by
        have hM_m : MemLp (fun x ↦ M_χ • D2w x) (pQ q') μ := hD2w_m.const_smul M_χ
        have hle := ENNReal.toReal_mono hM_m.eLpNorm_ne_top
          (eLpNorm_mono_ae hm2.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
            simp only [norm_mul, Complex.norm_real, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg hM_pos.le]
            exact mul_le_mul (by simpa [Real.norm_eq_abs] using (hχ_bd x).trans hM_ge1)
              (PiLp.norm_apply_le (D2w x) (j, k)) (norm_nonneg _) hM_pos.le))
        have hsc : eLpNorm (fun x ↦ M_χ • D2w x) (pQ q') μ = ‖M_χ‖ₑ * eLpNorm D2w (pQ q') μ :=
          eLpNorm_const_smul M_χ D2w (pQ q') μ
        rw [hsc, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs,
          abs_of_nonneg hM_pos.le] at hle
        exact hle
      have hsum_le : lpNorm (fun x ↦ (partialDerivReal k χ x : ℂ) * Dw x j +
            (χ x : ℂ) * D2w x (j, k)) (pQ q') μ ≤ 2 * M_χ * C_N * lpNorm h (pQ q') μ := by
        calc lpNorm (fun x ↦ (partialDerivReal k χ x : ℂ) * Dw x j +
              (χ x : ℂ) * D2w x (j, k)) (pQ q') μ
            ≤ lpNorm (fun x ↦ (partialDerivReal k χ x : ℂ) * Dw x j) (pQ q') μ +
              lpNorm (fun x ↦ (χ x : ℂ) * D2w x (j, k)) (pQ q') μ :=
              lpNorm_add_le' hq'.le hm1 hm2
          _ ≤ M_χ * lpNorm Dw (pQ q') μ + M_χ * lpNorm D2w (pQ q') μ := add_le_add h1_le h2_le
          _ = M_χ * (lpNorm Dw (pQ q') μ + lpNorm D2w (pQ q') μ) := by ring
          _ ≤ M_χ * (2 * C_N * lpNorm h (pQ q') μ) :=
              mul_le_mul_of_nonneg_left hDw_D2w_le hM_pos.le
          _ = 2 * M_χ * C_N * lpNorm h (pQ q') μ := by ring
      calc ‖∫ x in ΩR, Du x (j, k) *
              ((partialDerivReal k χ x : ℂ) * Dw x j + (χ x : ℂ) * D2w x (j, k))‖
          ≤ lpNorm (fun x ↦ Du x (j, k)) (pQ q) μ *
              lpNorm (fun x ↦ (partialDerivReal k χ x : ℂ) * Dw x j +
                (χ x : ℂ) * D2w x (j, k)) (pQ q') μ :=
            norm_integral_mul_le hq (memLp_piLp_apply hDu (j, k)) (hm1.add hm2)
        _ ≤ lpNorm Du (pQ q) μ * (2 * M_χ * C_N * lpNorm h (pQ q') μ) :=
            mul_le_mul (lpNorm_piLp_apply_le hDu (j, k)) hsum_le lpNorm_nonneg lpNorm_nonneg
        _ = 2 * M_χ * C_N * lpNorm Du (pQ q) μ * lpNorm h (pQ q') μ := by ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hpartA hpartB)
  have hD2u_bd : ‖∑ j : Fin 3, ∑ k : Fin 3, ∫ x in ΩR, D2u x (j, k, k) * Dw x j‖ ≤
      (ε * lpNorm D2u (pQ q) μ + 18 * M_χ * C_N * lpNorm Du (pQ q) μ) * lpNorm h (pQ q') μ := by
    calc ‖∑ j : Fin 3, ∑ k : Fin 3, ∫ x in ΩR, D2u x (j, k, k) * Dw x j‖
        ≤ ∑ j : Fin 3, ‖∑ k : Fin 3, ∫ x in ΩR, D2u x (j, k, k) * Dw x j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin 3, ∑ k : Fin 3, ‖∫ x in ΩR, D2u x (j, k, k) * Dw x j‖ :=
          Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _
      _ ≤ ∑ _j : Fin 3, ∑ _k : Fin 3,
            (2 * C_b * C_N * δ ^ (1 / q') * lpNorm D2u (pQ q) μ * lpNorm h (pQ q') μ +
              2 * M_χ * C_N * lpNorm Du (pQ q) μ * lpNorm h (pQ q') μ) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hterm_jk j k
      _ = (18 * C_b * C_N * δ ^ (1 / q')) * lpNorm D2u (pQ q) μ * lpNorm h (pQ q') μ +
            18 * M_χ * C_N * lpNorm Du (pQ q) μ * lpNorm h (pQ q') μ := by simp; ring
      _ ≤ ε * lpNorm D2u (pQ q) μ * lpNorm h (pQ q') μ +
            18 * M_χ * C_N * lpNorm Du (pQ q) μ * lpNorm h (pQ q') μ := by
          have hmul : (18 * C_b * C_N * δ ^ (1 / q')) * lpNorm D2u (pQ q) μ * lpNorm h (pQ q') μ ≤
              ε * lpNorm D2u (pQ q) μ * lpNorm h (pQ q') μ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hδ_rpow lpNorm_nonneg) lpNorm_nonneg
          linarith
      _ = (ε * lpNorm D2u (pQ q) μ + 18 * M_χ * C_N * lpNorm Du (pQ q) μ) *
            lpNorm h (pQ q') μ := by ring
  rw [hdecomp]
  calc ‖(∑ j : Fin 3, ∫ x in ΩR, F x j * Dw x j) +
          (∑ j : Fin 3, ∑ k : Fin 3, ∫ x in ΩR, D2u x (j, k, k) * Dw x j)‖
      ≤ ‖∑ j : Fin 3, ∫ x in ΩR, F x j * Dw x j‖ +
          ‖∑ j : Fin 3, ∑ k : Fin 3, ∫ x in ΩR, D2u x (j, k, k) * Dw x j‖ := norm_add_le _ _
    _ ≤ 6 * C_N * lpNorm F (pQ q) μ * lpNorm h (pQ q') μ +
          (ε * lpNorm D2u (pQ q) μ + 18 * M_χ * C_N * lpNorm Du (pQ q) μ) * lpNorm h (pQ q') μ :=
        add_le_add hF_bd hD2u_bd
    _ = (6 * C_N * lpNorm F (pQ q) μ + ε * lpNorm D2u (pQ q) μ +
          18 * M_χ * C_N * lpNorm Du (pQ q) μ) * lpNorm h (pQ q') μ := by ring

end TruncatedStokesPressure

end TauCeti.PDE

end
