/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.ResolventSpaces

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import PaperLib.Analysis.Sobolev.TruncatedRellich
import PaperLib.MeasureTheory.Function.Lp.LpNorm
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Rellich--Kondrachov Compactness on Truncated Lipschitz Domains

This module establishes sequential strong-and-weak Rellich--Kondrachov compactness on any
truncated domain $\Omega_R = \Omega \cap B(0, R)$ ($\Omega \subseteq \mathbb{R}^3$ with
uniformly Lipschitz boundary, $\Omega^c \subseteq B(0, R)$, $R > 0$, $1 < q < \infty$) for
$W^{2,q}(\Omega_R)^3 \hookrightarrow W^{1,q}(\Omega_R)^3$,
$W^{1,q}(\Omega_R) \hookrightarrow L^q(\Omega_R)$, and
$L^q(\Omega_R)^3 \hookrightarrow W^{-1,q}(\Omega_R)^3$.

## Main declarations

* `PaperLib.Analysis.StokesOseenExterior.rellich_kondrachov_w2q_truncatedDomain`:
  $W^{2,q}(\Omega_R)^3 \hookrightarrow W^{1,q}(\Omega_R)^3$ strong compactness, weak $L^q$
  convergence of $D^2 u$, norm lower semicontinuity, and zero-Dirichlet-trace stability.
* `PaperLib.Analysis.StokesOseenExterior.rellich_kondrachov_w1q_truncatedDomain`:
  $W^{1,q}(\Omega_R) \hookrightarrow L^q(\Omega_R)$ strong compactness, weak $L^q$ convergence
  of $Dp$, and norm lower semicontinuity.
* `PaperLib.Analysis.StokesOseenExterior.rellich_kondrachov_lq_negSobolev_truncatedDomain`:
  $L^q(\Omega_R)^3 \hookrightarrow W^{-1,q}(\Omega_R)^3$ strong compactness, weak $L^q$
  convergence, and norm bound `lpNorm w₀ (ENNReal.ofReal q) μ ≤ max M 0`.

## References

* M. S. Agranovich, *Sobolev Spaces, Their Generalizations and Elliptic Problems in Smooth and
  Lipschitz Domains*, Springer, 2015 (`doi:10.1007/978-3-319-14648-5`).
* R. Farwig and H. Sohr, *Generalized resolvent estimates for the Stokes system in bounded and
  unbounded domains*, J. Math. Soc. Japan 46 (1994), 607–643 (`doi:10.2969/jmsj/04640607`).
* G. P. Galdi and C. G. Simader, *Existence, uniqueness and $L^q$-estimates for the Stokes problem
  in an exterior domain*, Arch. Rational Mech. Anal. 112 (1990), 291–318 (`doi:10.1007/bf02384076`).
* H. Kozono and H. Sohr, *Density properties for solenoidal vector fields, with applications to the
  Navier--Stokes equations in exterior domains*, J. Math. Soc. Japan 44 (1992), 307–330
  (`doi:10.2969/jmsj/04420307`).
* G. Leoni, *A First Course in Sobolev Spaces*, 2nd ed., Graduate Studies in Mathematics 181,
  American Mathematical Society, 2017 (`doi:10.1090/gsm/181`).
-/

public section

noncomputable section

open Filter _root_.MeasureTheory Metric Set TopologicalSpace TauCeti.PDE
open scoped ContDiff ENNReal NNReal Topology

namespace PaperLib.Analysis.StokesOseenExterior

/-! ### Section 1 — Weak Line-Derivative Bridge and Distributional Limit Helpers -/

private lemma hasWeakLineDerivOn_of_hasMultiIndexWeakDeriv {U : Set Euclid3} (hU : IsOpen U)
    {k : Fin 3} {f g : Euclid3 → ℝ}
    (h : HasMultiIndexWeakDeriv U (unitMultiIndex k) f g) :
    TauCeti.HasWeakLineDerivOn volume ⟨U, hU⟩ f g (EuclideanSpace.single k 1) := by
  rw [TauCeti.hasWeakLineDerivOn_iff h.1 h.2.1]
  intro φ hφ_cd hφ_cs hφ_sub
  have hφ : IsSmoothCompactSupportedOn U φ := ⟨hφ_cs, hφ_cd, hφ_sub⟩
  have hdφ : IsSmoothCompactSupportedOn U (multiIndexPartialDeriv (unitMultiIndex k) φ) :=
    hφ.multiIndexPartialDeriv (unitMultiIndex k)
  have hline : ∀ x, lineDeriv ℝ φ x (EuclideanSpace.single k 1) =
      multiIndexPartialDeriv (unitMultiIndex k) φ x := fun x ↦ by
    rw [((hφ_cd.of_le (by simp)).differentiable one_ne_zero x).lineDeriv_eq_fderiv,
      multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_apply]
  have hL : ∫ x, lineDeriv ℝ φ x (EuclideanSpace.single k 1) • f x =
      ∫ x in U, f x * multiIndexPartialDeriv (unitMultiIndex k) φ x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx ↦ by
      rw [hline x, image_eq_zero_of_notMem_tsupport
        (f := multiIndexPartialDeriv (unitMultiIndex k) φ) fun hm ↦ hx (hdφ.2.2 hm),
        zero_smul]]
    refine setIntegral_congr_fun hU.measurableSet fun x _ ↦ ?_
    rw [hline x, smul_eq_mul, mul_comm]
  have hR : ∫ x, φ x • g x = ∫ x in U, g x * φ x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦ hx (hφ_sub hm), zero_smul]]
    refine setIntegral_congr_fun hU.measurableSet fun x _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
  rw [hL, hR, h.2.2 φ hφ, multiIndexAbs_unitMultiIndex]
  ring

private lemma tendsto_setIntegral_mul_of_tendsto_lpNorm {ΩR : Set Euclid3} {q : ℝ} (hq : 1 < q)
    {u : ℕ → Euclid3 → ℂ} {u₀ : Euclid3 → ℂ}
    (hu : ∀ k, MemLp (u k) (ENNReal.ofReal q) (volume.restrict ΩR))
    (hu₀ : MemLp u₀ (ENNReal.ofReal q) (volume.restrict ΩR))
    (htend : Tendsto (fun k ↦ lpNorm (u k - u₀) (ENNReal.ofReal q) (volume.restrict ΩR))
      atTop (𝓝 0))
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn ΩR φ) :
    Tendsto (fun k ↦ ∫ x in ΩR, u k x * (φ x : ℂ)) atTop
      (𝓝 (∫ x in ΩR, u₀ x * (φ x : ℂ))) := by
  set p := ENNReal.ofReal q
  set p' := ENNReal.ofReal (q / (q - 1))
  set μ := volume.restrict ΩR
  have hφ_mem : MemLp (fun x ↦ (φ x : ℂ)) p' μ :=
    ((Complex.continuous_ofReal.comp hφ.2.1.continuous).memLp_of_hasCompactSupport
      (hφ.1.comp_left Complex.ofReal_zero)).restrict ΩR
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa using htend.mul_const (lpNorm (fun x ↦ (φ x : ℂ)) p' μ))
  have hsub : (∫ x in ΩR, u k x * (φ x : ℂ)) - (∫ x in ΩR, u₀ x * (φ x : ℂ)) =
      ∫ x in ΩR, (u k - u₀) x * (φ x : ℂ) := by
    rw [← integral_sub
      (PaperLib.MeasureTheory.Lp.integrable_and_norm_integral_mul_le hq (hu k) hφ_mem).1
      (PaperLib.MeasureTheory.Lp.integrable_and_norm_integral_mul_le hq hu₀ hφ_mem).1]
    congr 1 with x
    simp [sub_mul]
  rw [hsub]
  exact (PaperLib.MeasureTheory.Lp.integrable_and_norm_integral_mul_le hq
    ((hu k).sub hu₀) hφ_mem).2

private lemma tendsto_setIntegral_coord_of_weak {ι : Type*} [Fintype ι] {ΩR : Set Euclid3}
    {q : ℝ} {F : ℕ → Euclid3 → EuclideanSpace ℂ ι}
    {F₀ : Euclid3 → EuclideanSpace ℂ ι}
    (hweak : ∀ Ψ : Euclid3 → EuclideanSpace ℂ ι,
      MemLp Ψ (ENNReal.ofReal (q / (q - 1))) (volume.restrict ΩR) →
      Tendsto (fun k ↦ ∫ x in ΩR, ∑ j : ι, F k x j * Ψ x j) atTop
        (𝓝 (∫ x in ΩR, ∑ j : ι, F₀ x j * Ψ x j)))
    (i : ι) {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn ΩR φ) :
    Tendsto (fun k ↦ ∫ x in ΩR, F k x i * (φ x : ℂ)) atTop
      (𝓝 (∫ x in ΩR, F₀ x i * (φ x : ℂ))) := by
  classical
  let Ψ : Euclid3 → EuclideanSpace ℂ ι := fun x ↦
    (φ x : ℂ) • EuclideanSpace.single i (1 : ℂ)
  have hΨ_mem : MemLp Ψ (ENNReal.ofReal (q / (q - 1))) (volume.restrict ΩR) := by
    have hcont : Continuous Ψ :=
      (Complex.continuous_ofReal.comp hφ.2.1.continuous).smul continuous_const
    have hcs : HasCompactSupport Ψ :=
      hφ.1.comp_left
        (g := fun r : ℝ ↦ (r : ℂ) • EuclideanSpace.single i (1 : ℂ)) (by simp)
    exact (hcont.memLp_of_hasCompactSupport hcs).restrict ΩR
  have hsum : ∀ (G : Euclid3 → EuclideanSpace ℂ ι) (x : Euclid3),
      ∑ j : ι, G x j * Ψ x j = G x i * (φ x : ℂ) := fun G x ↦ by
    simp [Ψ, PiLp.single_apply]
  simpa only [hsum] using hweak Ψ hΨ_mem

private lemma hasComplexMultiIndexWeakDeriv_of_tendsto_setIntegral {ΩR : Set Euclid3}
    (hfin : volume ΩR < ⊤) {q : ℝ} (hq : 1 < q) {α : Fin 3 → ℕ}
    {u w : ℕ → Euclid3 → ℂ} {u₀ w₀ : Euclid3 → ℂ}
    (hu₀ : MemLp u₀ (ENNReal.ofReal q) (volume.restrict ΩR))
    (hw₀ : MemLp w₀ (ENNReal.ofReal q) (volume.restrict ΩR))
    (hweak : ∀ m, HasComplexMultiIndexWeakDeriv ΩR α (u m) (w m))
    (htu : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn ΩR φ →
      Tendsto (fun m ↦ ∫ x in ΩR, u m x * (φ x : ℂ)) atTop
        (𝓝 (∫ x in ΩR, u₀ x * (φ x : ℂ))))
    (htw : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn ΩR φ →
      Tendsto (fun m ↦ ∫ x in ΩR, w m x * (φ x : ℂ)) atTop
        (𝓝 (∫ x in ΩR, w₀ x * (φ x : ℂ)))) :
    HasComplexMultiIndexWeakDeriv ΩR α u₀ w₀ := by
  have : IsFiniteMeasure (volume.restrict ΩR) := isFiniteMeasure_restrict.mpr hfin.ne
  have hp1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
  have hu₀_int : IntegrableOn u₀ ΩR volume := hu₀.integrable hp1
  have hw₀_int : IntegrableOn w₀ ΩR volume := hw₀.integrable hp1
  have hibp : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn ΩR φ →
      ∫ x in ΩR, u₀ x * (multiIndexPartialDeriv α φ x : ℂ) =
        (-1 : ℂ) ^ multiIndexAbs α * ∫ x in ΩR, w₀ x * (φ x : ℂ) := fun φ hφ ↦ by
    have hL := htu (multiIndexPartialDeriv α φ) (hφ.multiIndexPartialDeriv α)
    have hR := (htw φ hφ).const_mul ((-1 : ℂ) ^ multiIndexAbs α)
    have heq : (fun m ↦ ∫ x in ΩR, u m x * (multiIndexPartialDeriv α φ x : ℂ)) =
        fun m ↦ (-1 : ℂ) ^ multiIndexAbs α * ∫ x in ΩR, w m x * (φ x : ℂ) :=
      funext fun m ↦ (hweak m).setIntegral_mul_eq hφ
    rw [heq] at hL
    exact tendsto_nhds_unique hL hR
  have hmul_int : ∀ {v : Euclid3 → ℂ} {g : Euclid3 → ℝ}, IntegrableOn v ΩR volume →
      IsSmoothCompactSupportedOn ΩR g →
      Integrable (fun x ↦ v x * (g x : ℂ)) (volume.restrict ΩR) := fun {v g} hv hg ↦ by
    obtain ⟨C, hC⟩ := hg.1.exists_bound_of_continuous hg.2.1.continuous
    exact (hv.norm.const_mul C).mono'
      (hv.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp hg.2.1.continuous).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul, Complex.norm_real, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  have hcast_pow :
      ((-1 : ℂ) ^ multiIndexAbs α) = (((-1 : ℝ) ^ multiIndexAbs α : ℝ) : ℂ) := by
    push_cast; rfl
  have hmul_re : ∀ (r : ℝ) (z : ℂ), Complex.reCLM ((r : ℂ) * z) = r * Complex.reCLM z :=
    fun r z ↦ by simp
  have hmul_im : ∀ (r : ℝ) (z : ℂ), Complex.imCLM ((r : ℂ) * z) = r * Complex.imCLM z :=
    fun r z ↦ by simp
  rw [hasComplexMultiIndexWeakDeriv_iff]
  refine ⟨⟨IntegrableOn.locallyIntegrableOn (Complex.reCLM.integrable_comp hu₀_int),
      IntegrableOn.locallyIntegrableOn (Complex.reCLM.integrable_comp hw₀_int),
      fun φ hφ ↦ ?_⟩,
    ⟨IntegrableOn.locallyIntegrableOn (Complex.imCLM.integrable_comp hu₀_int),
      IntegrableOn.locallyIntegrableOn (Complex.imCLM.integrable_comp hw₀_int),
      fun φ hφ ↦ ?_⟩⟩
  · have hre := congrArg Complex.reCLM (hibp φ hφ)
    rw [← Complex.reCLM.integral_comp_comm (hmul_int hu₀_int (hφ.multiIndexPartialDeriv α)),
      hcast_pow, hmul_re ((-1 : ℝ) ^ multiIndexAbs α),
      ← Complex.reCLM.integral_comp_comm (hmul_int hw₀_int hφ)] at hre
    simpa only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] using hre
  · have him := congrArg Complex.imCLM (hibp φ hφ)
    rw [← Complex.imCLM.integral_comp_comm (hmul_int hu₀_int (hφ.multiIndexPartialDeriv α)),
      hcast_pow, hmul_im ((-1 : ℝ) ^ multiIndexAbs α),
      ← Complex.imCLM.integral_comp_comm (hmul_int hw₀_int hφ)] at him
    simpa only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add] using him

private lemma hasZeroDirichletTraceOn_of_tendsto_sobolevW1q {ΩR : Set Euclid3} {q : ℝ}
    (hq : 1 < q) {u : ℕ → Euclid3 → Vec3C} {Du : ℕ → Euclid3 → Mat3C}
    {u₀ : Euclid3 → Vec3C} {Du₀ : Euclid3 → Mat3C}
    (hu : ∀ k, MemLp (u k) (ENNReal.ofReal q) (volume.restrict ΩR))
    (hDu : ∀ k, MemLp (Du k) (ENNReal.ofReal q) (volume.restrict ΩR))
    (hu₀ : MemLp u₀ (ENNReal.ofReal q) (volume.restrict ΩR))
    (hDu₀ : MemLp Du₀ (ENNReal.ofReal q) (volume.restrict ΩR))
    (htrace : ∀ k, HasZeroDirichletTraceOn ΩR q (u k) (Du k))
    (htend : Tendsto (fun k ↦ lpNorm (u k - u₀) (ENNReal.ofReal q) (volume.restrict ΩR) +
      lpNorm (Du k - Du₀) (ENNReal.ofReal q) (volume.restrict ΩR)) atTop (𝓝 0)) :
    HasZeroDirichletTraceOn ΩR q u₀ Du₀ := by
  set p := ENNReal.ofReal q
  set μ := volume.restrict ΩR
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr hq.le
  rw [hasZeroDirichletTraceOn_iff]
  intro R' hR'
  set U := truncatedDomain ΩR R'
  have hU_sub : U ⊆ ΩR := truncatedDomain_subset ΩR R'
  have hμU : volume.restrict U ≤ μ := Measure.restrict_mono hU_sub le_rfl
  refine ⟨hu₀.mono_measure hμU, hDu₀.mono_measure hμU, fun ψ hψ ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := hψ.1.exists_bound_of_continuous hψ.2.1.continuous
  have hd_bdd : ∀ l : Fin 3, ∃ C : ℝ, ∀ x : Euclid3,
      ‖partialDerivReal l ψ x‖ ≤ C := fun l ↦
    (hψ.partialDerivReal l).1.exists_bound_of_continuous (hψ.partialDerivReal l).2.1.continuous
  choose Cd hCd using hd_bdd
  set C : ℝ := max (max C₀ (max (Cd 0) (max (Cd 1) (Cd 2)))) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hψ_le : ∀ x, ‖(ψ x : ℂ)‖ ≤ C := fun x ↦ by
    rw [Complex.norm_real]
    exact (hC₀ x).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hdψ_le : ∀ l : Fin 3, ∀ x, ‖(partialDerivReal l ψ x : ℂ)‖ ≤ C := fun l x ↦ by
    rw [Complex.norm_real]
    refine (hCd l x).trans ?_
    fin_cases l
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    · exact (le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hψ_meas : AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) (volume.restrict U) :=
    (Complex.continuous_ofReal.comp hψ.2.1.continuous).aestronglyMeasurable
  let P₁ : (Euclid3 → Vec3C) → Euclid3 → Vec3C := fun v x ↦ (ψ x : ℂ) • v x
  let P₂ : (Euclid3 → Vec3C) → (Euclid3 → Mat3C) → Euclid3 → Mat3C := fun v Dv x ↦
    WithLp.toLp 2 (fun idx : Fin 3 × Fin 3 ↦
      v x idx.1 * (partialDerivReal idx.2 ψ x : ℂ) + (ψ x : ℂ) * Dv x idx)
  have hP₁_mem : ∀ {v}, MemLp v p (volume.restrict U) →
      MemLp (P₁ v) p (volume.restrict U) := fun {v} hv ↦
    PaperLib.MeasureTheory.Lp.memLp_bdd_smul hψ_meas hv hψ_le
  have hP₂_mem : ∀ {v Dv}, MemLp v p (volume.restrict U) → MemLp Dv p (volume.restrict U) →
      MemLp (P₂ v Dv) p (volume.restrict U) := fun {v Dv} hv hDv ↦ by
    have heq : P₂ v Dv = fun x ↦ ∑ idx : Fin 3 × Fin 3,
        (v x idx.1 * (partialDerivReal idx.2 ψ x : ℂ) + (ψ x : ℂ) * Dv x idx) •
          EuclideanSpace.single idx (1 : ℂ) := by
      ext x idx; simp [P₂, Pi.single_apply]
    rw [heq]
    refine PaperLib.MeasureTheory.Lp.memLp_finset_sum Finset.univ fun idx _ ↦ ?_
    have hm1 : MemLp (fun x ↦ v x idx.1 * (partialDerivReal idx.2 ψ x : ℂ)) p
        (volume.restrict U) :=
      MemLp.ae_eq (Eventually.of_forall fun _ ↦ mul_comm _ _)
        (PaperLib.MeasureTheory.Lp.memLp_bdd_smul
          (Complex.continuous_ofReal.comp
            (hψ.partialDerivReal idx.2).2.1.continuous).aestronglyMeasurable
          (PaperLib.MeasureTheory.Lp.memLp_coord_euclidean hv idx.1) (hdψ_le idx.2))
    have hm2 : MemLp (fun x ↦ (ψ x : ℂ) * Dv x idx) p (volume.restrict U) :=
      PaperLib.MeasureTheory.Lp.memLp_bdd_smul hψ_meas
        (PaperLib.MeasureTheory.Lp.memLp_coord_euclidean hDv idx) hψ_le
    exact (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
      (EuclideanSpace.single idx (1 : ℂ))).comp_memLp' (hm1.add hm2)
  have hdiff_le : ∀ k,
      sobolevW1qNormOn q U (P₁ u₀ - P₁ (u k)) (P₂ u₀ Du₀ - P₂ (u k) (Du k)) ≤
        3 * C * (lpNorm (u k - u₀) p μ + lpNorm (Du k - Du₀) p μ) := fun k ↦ by
    rw [sobolevW1qNormOn_def]
    have h1 : lpNorm (P₁ u₀ - P₁ (u k)) p (volume.restrict U) ≤
        C * lpNorm (u k - u₀) p μ := by
      have hU1 : lpNorm (P₁ u₀ - P₁ (u k)) p (volume.restrict U) ≤
          C * lpNorm (u k - u₀) p (volume.restrict U) := by
        refine PaperLib.MeasureTheory.Lp.lpNorm_mono_ae_mul hC_pos.le
          ((hP₁_mem (hu₀.mono_measure hμU)).sub
            (hP₁_mem ((hu k).mono_measure hμU))).aestronglyMeasurable
          (((hu k).sub hu₀).mono_measure hμU) (Eventually.of_forall fun x ↦ ?_)
        simp only [Pi.sub_apply, P₁, ← smul_sub, norm_smul, norm_sub_rev (u₀ x) (u k x)]
        exact mul_le_mul_of_nonneg_right (hψ_le x) (norm_nonneg _)
      exact hU1.trans (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono ((hu k).sub hu₀).eLpNorm_lt_top.ne (eLpNorm_mono_measure _ hμU))
        hC_pos.le)
    have h2 : lpNorm (P₂ u₀ Du₀ - P₂ (u k) (Du k)) p (volume.restrict U) ≤
        2 * C * lpNorm (u k - u₀) p μ + C * lpNorm (Du k - Du₀) p μ := by
      let A : Euclid3 → Mat3C := fun x ↦ WithLp.toLp 2 fun idx : Fin 3 × Fin 3 ↦
        (u₀ x idx.1 - u k x idx.1) * (partialDerivReal idx.2 ψ x : ℂ)
      let B : Euclid3 → Mat3C := fun x ↦ (ψ x : ℂ) • (Du₀ x - Du k x)
      have hsplit : P₂ u₀ Du₀ - P₂ (u k) (Du k) = A + B := by
        ext x idx
        simp only [Pi.sub_apply, Pi.add_apply, P₂, A, B, PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        ring
      have hA_pt : ∀ x, ‖A x‖ ≤ 2 * C * ‖(u k - u₀) x‖ := fun x ↦ by
        rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _)),
          EuclideanSpace.norm_sq_eq]
        have hsum_le : ∑ idx : Fin 3 × Fin 3, ‖A x idx‖ ^ 2 ≤
            3 * C ^ 2 * ‖(u k - u₀) x‖ ^ 2 := by
          calc ∑ idx : Fin 3 × Fin 3, ‖A x idx‖ ^ 2
              = ∑ j : Fin 3, ∑ l : Fin 3,
                  ‖u₀ x j - u k x j‖ ^ 2 * ‖(partialDerivReal l ψ x : ℂ)‖ ^ 2 := by
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
                simp [A, mul_pow]
            _ ≤ ∑ j : Fin 3, ∑ _l : Fin 3, ‖u₀ x j - u k x j‖ ^ 2 * C ^ 2 := by
                refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) (hdψ_le l x) 2) (sq_nonneg _)
            _ = 3 * C ^ 2 * ∑ j : Fin 3, ‖(u k - u₀) x j‖ ^ 2 := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  Nat.cast_ofNat, Pi.sub_apply, PiLp.sub_apply, norm_sub_rev (u₀ x _)]
                rw [← Finset.mul_sum, ← Finset.sum_mul]
                ring
            _ = 3 * C ^ 2 * ‖(u k - u₀) x‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
        nlinarith [sq_nonneg C, sq_nonneg ‖(u k - u₀) x‖]
      have hB_pt : ∀ x, ‖B x‖ ≤ C * ‖(Du k - Du₀) x‖ := fun x ↦ by
        simpa only [B, norm_smul, Pi.sub_apply, norm_sub_rev (Du₀ x)] using
          mul_le_mul_of_nonneg_right (hψ_le x) (norm_nonneg _)
      have hB_mem : MemLp B p (volume.restrict U) :=
        PaperLib.MeasureTheory.Lp.memLp_bdd_smul hψ_meas ((hDu₀.sub (hDu k)).mono_measure hμU)
          hψ_le
      have hA_mem : MemLp A p (volume.restrict U) := by
        have hA_eq : A = (P₂ u₀ Du₀ - P₂ (u k) (Du k)) - B := by rw [hsplit]; simp
        rw [hA_eq]
        exact ((hP₂_mem (hu₀.mono_measure hμU) (hDu₀.mono_measure hμU)).sub
          (hP₂_mem ((hu k).mono_measure hμU) ((hDu k).mono_measure hμU))).sub hB_mem
      rw [hsplit]
      refine (PaperLib.MeasureTheory.Lp.lpNorm_add_le_of_memLp hp1 hA_mem hB_mem).trans
        (add_le_add ?_ ?_)
      · exact (PaperLib.MeasureTheory.Lp.lpNorm_mono_ae_mul (by positivity)
          hA_mem.aestronglyMeasurable (((hu k).sub hu₀).mono_measure hμU)
          (Eventually.of_forall hA_pt)).trans
          (mul_le_mul_of_nonneg_left
            (ENNReal.toReal_mono ((hu k).sub hu₀).eLpNorm_lt_top.ne (eLpNorm_mono_measure _ hμU))
            (by positivity))
      · exact (PaperLib.MeasureTheory.Lp.lpNorm_mono_ae_mul hC_pos.le
          hB_mem.aestronglyMeasurable (((hDu k).sub hDu₀).mono_measure hμU)
          (Eventually.of_forall hB_pt)).trans
          (mul_le_mul_of_nonneg_left
            (ENNReal.toReal_mono ((hDu k).sub hDu₀).eLpNorm_lt_top.ne
              (eLpNorm_mono_measure _ hμU))
            hC_pos.le)
    dsimp only [p] at h1 h2 ⊢
    nlinarith [hC_pos, lpNorm_nonneg (f := Du k - Du₀) (p := ENNReal.ofReal q) (μ := μ)]
  have hex_approx : ∀ m : ℕ, ∃ Φ : Euclid3 → Vec3C,
      IsSmoothCompactVec3TestOn U Φ ∧
      sobolevW1qNormOn q U (fun x ↦ P₁ u₀ x - Φ x)
        (fun x ↦ WithLp.toLp 2 (fun idx : Fin 3 × Fin 3 ↦
          u₀ x idx.1 * (partialDerivReal idx.2 ψ x : ℂ) +
            (ψ x : ℂ) * Du₀ x idx - classicalGradVec3C Φ x idx)) <
        1 / ((m : ℝ) + 1) := fun m ↦ by
    set ε : ℝ := 1 / (2 * ((m : ℝ) + 1))
    have hε : 0 < ε := by positivity
    have hscaled : Tendsto
        (fun k ↦ 3 * C * (lpNorm (u k - u₀) p μ + lpNorm (Du k - Du₀) p μ))
        atTop (𝓝 0) := by simpa using htend.const_mul (3 * C)
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hscaled ε hε
    have hk_lt : sobolevW1qNormOn q U
        (P₁ u₀ - P₁ (u k)) (P₂ u₀ Du₀ - P₂ (u k) (Du k)) < ε := by
      have hdist : 3 * C * (lpNorm (u k - u₀) p μ + lpNorm (Du k - Du₀) p μ) < ε := by
        have hnn : 0 ≤ 3 * C * (lpNorm (u k - u₀) p μ + lpNorm (Du k - Du₀) p μ) :=
          mul_nonneg (by positivity) (add_nonneg lpNorm_nonneg lpNorm_nonneg)
        have hk0 := hk k le_rfl
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hk0
      exact (hdiff_le k).trans_lt hdist
    obtain ⟨_, _, htr⟩ := (hasZeroDirichletTraceOn_iff.mp (htrace k)) R' hR'
    obtain ⟨Φseq, hΦseq, hΦtend⟩ := htr ψ hψ
    obtain ⟨j, hj⟩ := Metric.tendsto_atTop.mp hΦtend ε hε
    have hj_lt : sobolevW1qNormOn q U (P₁ (u k) - Φseq j)
        (P₂ (u k) (Du k) - classicalGradVec3C (Φseq j)) < ε := by
      have hj0 := hj j le_rfl
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (sobolevW1qNormOn_nonneg q (truncatedDomain ΩR R') _ _)] at hj0
      have h2eq : P₂ (u k) (Du k) - classicalGradVec3C (Φseq j) =
          fun x ↦ WithLp.toLp 2 (fun idx : Fin 3 × Fin 3 ↦
            u k x idx.1 * (partialDerivReal idx.2 ψ x : ℂ) +
              (ψ x : ℂ) * Du k x idx - classicalGradVec3C (Φseq j) x idx) := by
        ext x idx; simp [P₂]
      rw [h2eq]
      exact hj0
    refine ⟨Φseq j, hΦseq j, ?_⟩
    obtain ⟨hΦ_mem, hDΦ_mem, _⟩ := memLp_of_isSmoothCompactVec3TestOn_lp (hΦseq j) p (U := U)
    have hsplit1 : (fun x ↦ P₁ u₀ x - Φseq j x) =
        (P₁ u₀ - P₁ (u k)) + (P₁ (u k) - Φseq j) := by
      ext x idx; simp [P₁]
    have hsplit2 : (fun x ↦ WithLp.toLp 2 (fun idx : Fin 3 × Fin 3 ↦
        u₀ x idx.1 * (partialDerivReal idx.2 ψ x : ℂ) +
          (ψ x : ℂ) * Du₀ x idx - classicalGradVec3C (Φseq j) x idx)) =
        (P₂ u₀ Du₀ - P₂ (u k) (Du k)) +
          (P₂ (u k) (Du k) - classicalGradVec3C (Φseq j)) := by
      ext x idx; simp [P₂]
    rw [sobolevW1qNormOn_def, hsplit1, hsplit2]
    have htri1 := PaperLib.MeasureTheory.Lp.lpNorm_add_le_of_memLp hp1
      ((hP₁_mem (hu₀.mono_measure hμU)).sub (hP₁_mem ((hu k).mono_measure hμU)))
      ((hP₁_mem ((hu k).mono_measure hμU)).sub hΦ_mem)
    have htri2 := PaperLib.MeasureTheory.Lp.lpNorm_add_le_of_memLp hp1
      ((hP₂_mem (hu₀.mono_measure hμU) (hDu₀.mono_measure hμU)).sub
        (hP₂_mem ((hu k).mono_measure hμU) ((hDu k).mono_measure hμU)))
      ((hP₂_mem ((hu k).mono_measure hμU) ((hDu k).mono_measure hμU)).sub hDΦ_mem)
    dsimp only [p] at htri1 htri2
    rw [sobolevW1qNormOn_def] at hk_lt hj_lt
    have hsum : ε + ε = 1 / ((m : ℝ) + 1) := by dsimp [ε]; field_simp; ring
    linarith
  choose Φseq hΦseq hΦlt using hex_approx
  refine ⟨Φseq, hΦseq, ?_⟩
  refine squeeze_zero (fun m ↦ sobolevW1qNormOn_nonneg q U _ _)
    (fun m ↦ (hΦlt m).le) ?_
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-! ### Section 2 — Truncated-Domain Rellich--Kondrachov Compactness Theorems -/

/-- Rellich--Kondrachov sequential compactness in $W^{2,q}(\Omega_R; \mathbb{C}^3) \hookrightarrow
W^{1,q}(\Omega_R; \mathbb{C}^3)$ ($1 < q < \infty$) on a truncated domain
$\Omega_R = \Omega \cap B(0, R)$ of an open set $\Omega \subseteq \mathbb{R}^3$ with uniformly
Lipschitz boundary ($\Omega^c \subseteq B(0, R)$), yielding strong $W^{1,q}$ convergence, weak
$L^q$ convergence of $D^2 u$, top-order norm lower semicontinuity, and zero-Dirichlet-trace
stability. -/
theorem rellich_kondrachov_w2q_truncatedDomain
    {Ω : Set Euclid3} {r₀ M_lip R q : ℝ} (hΩ : HasLipschitzBoundary r₀ M_lip Ω)
    (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 < q) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∀ (u : ℕ → Euclid3 → Vec3C) (Du : ℕ → Euclid3 → Mat3C)
        (D2u : ℕ → Euclid3 → Hess3C) (M : ℝ),
      (∀ n, HasWeakSpatialHessVec ΩR (u n) (Du n) (D2u n) ∧
        MemLp (u n) (ENNReal.ofReal q) μ ∧
        MemLp (Du n) (ENNReal.ofReal q) μ ∧
        MemLp (D2u n) (ENNReal.ofReal q) μ ∧
        lpNorm (u n) (ENNReal.ofReal q) μ + lpNorm (Du n) (ENNReal.ofReal q) μ +
          lpNorm (D2u n) (ENNReal.ofReal q) μ ≤ M) →
      ∃ (φ : ℕ → ℕ) (u₀ : Euclid3 → Vec3C) (Du₀ : Euclid3 → Mat3C)
        (D2u₀ : Euclid3 → Hess3C),
        StrictMono φ ∧
        HasWeakSpatialHessVec ΩR u₀ Du₀ D2u₀ ∧
        MemLp u₀ (ENNReal.ofReal q) μ ∧
        MemLp Du₀ (ENNReal.ofReal q) μ ∧
        MemLp D2u₀ (ENNReal.ofReal q) μ ∧
        (∀ M₂ : ℝ, (∀ n, lpNorm (D2u n) (ENNReal.ofReal q) μ ≤ M₂) →
          lpNorm D2u₀ (ENNReal.ofReal q) μ ≤ M₂) ∧
        (∀ Ψ : Euclid3 → Hess3C, MemLp Ψ (ENNReal.ofReal (q / (q - 1))) μ →
          Tendsto
            (fun k ↦ ∫ x in ΩR, ∑ idx : Fin 3 × Fin 3 × Fin 3, D2u (φ k) x idx * Ψ x idx)
            atTop
            (𝓝 (∫ x in ΩR, ∑ idx : Fin 3 × Fin 3 × Fin 3, D2u₀ x idx * Ψ x idx))) ∧
        ((∀ n, HasZeroDirichletTraceOn ΩR q (u n) (Du n)) →
          HasZeroDirichletTraceOn ΩR q u₀ Du₀) ∧
        Tendsto (fun k ↦ lpNorm (u (φ k) - u₀) (ENNReal.ofReal q) μ +
          lpNorm (Du (φ k) - Du₀) (ENNReal.ofReal q) μ) atTop (𝓝 0) := by
  dsimp only
  rw [truncatedDomain_def]
  set ΩR := Ω ∩ ball 0 R
  set μ := volume.restrict ΩR
  set p := ENNReal.ofReal q
  have hΩR_open : IsOpen ΩR := (hasLipschitzBoundary_iff.mp hΩ).2.2.2.1.inter isOpen_ball
  have hfin : volume ΩR < ⊤ := (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin.ne
  intro u Du D2u M hdata
  obtain ⟨φ₁, u₀, hφ₁, hu₀, htu₁⟩ :=
    PaperLib.Analysis.Sobolev.rellich_kondrachov_complex_vec_inter_ball
      (n := 3) (by omega) hΩ hR hcompl hq.le
      u (fun n j k x ↦ Du n x (j, k)) (10 * M)
      (fun n j k ↦ hasWeakLineDerivOn_of_hasMultiIndexWeakDeriv hΩR_open
        ((hasWeakSpatialHessVec_iff.mp (hdata n).1).1 j k).1)
      (fun n j k ↦ hasWeakLineDerivOn_of_hasMultiIndexWeakDeriv hΩR_open
        ((hasWeakSpatialHessVec_iff.mp (hdata n).1).1 j k).2)
      (fun n ↦ (hdata n).2.1)
      (fun n j k ↦ PaperLib.MeasureTheory.Lp.memLp_coord_euclidean (hdata n).2.2.1 (j, k))
      (fun n ↦ by
        have hsum : ∑ j : Fin 3, ∑ k : Fin 3, lpNorm (fun x ↦ Du n x (j, k)) p μ ≤
            9 * lpNorm (Du n) p μ := by
          calc ∑ j : Fin 3, ∑ k : Fin 3, lpNorm (fun x ↦ Du n x (j, k)) p μ
              ≤ ∑ _j : Fin 3, ∑ _k : Fin 3, lpNorm (Du n) p μ :=
                Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
                  PaperLib.MeasureTheory.Lp.lpNorm_coord_le (hdata n).2.2.1 (j, k)
            _ = 9 * lpNorm (Du n) p μ := by simp [Finset.sum_const]; ring
        have hle := (hdata n).2.2.2.2
        linarith [lpNorm_nonneg (f := u n) (p := p) (μ := μ),
          lpNorm_nonneg (f := Du n) (p := p) (μ := μ),
          lpNorm_nonneg (f := D2u n) (p := p) (μ := μ)])
  obtain ⟨φ₂, Du₀, hφ₂, hDu₀, htDu₂⟩ :=
    PaperLib.Analysis.Sobolev.rellich_kondrachov_complex_vec_inter_ball
      (n := 3) (by omega) hΩ hR hcompl hq.le
      (fun k ↦ Du (φ₁ k)) (fun k jk l x ↦ D2u (φ₁ k) x (jk.1, jk.2, l)) (28 * M)
      (fun k jk l ↦ hasWeakLineDerivOn_of_hasMultiIndexWeakDeriv hΩR_open
        ((hasWeakSpatialHessVec_iff.mp (hdata (φ₁ k)).1).2 jk.1 jk.2 l).2.1)
      (fun k jk l ↦ hasWeakLineDerivOn_of_hasMultiIndexWeakDeriv hΩR_open
        ((hasWeakSpatialHessVec_iff.mp (hdata (φ₁ k)).1).2 jk.1 jk.2 l).2.2)
      (fun k ↦ (hdata (φ₁ k)).2.2.1)
      (fun k jk l ↦ PaperLib.MeasureTheory.Lp.memLp_coord_euclidean
        (hdata (φ₁ k)).2.2.2.1 (jk.1, jk.2, l))
      (fun k ↦ by
        have hsum : ∑ jk : Fin 3 × Fin 3, ∑ l : Fin 3,
            lpNorm (fun x ↦ D2u (φ₁ k) x (jk.1, jk.2, l)) p μ ≤
            27 * lpNorm (D2u (φ₁ k)) p μ := by
          calc ∑ jk : Fin 3 × Fin 3, ∑ l : Fin 3,
                lpNorm (fun x ↦ D2u (φ₁ k) x (jk.1, jk.2, l)) p μ
              ≤ ∑ _jk : Fin 3 × Fin 3, ∑ _l : Fin 3, lpNorm (D2u (φ₁ k)) p μ :=
                Finset.sum_le_sum fun jk _ ↦ Finset.sum_le_sum fun l _ ↦
                  PaperLib.MeasureTheory.Lp.lpNorm_coord_le (hdata (φ₁ k)).2.2.2.1
                    (jk.1, jk.2, l)
            _ = 27 * lpNorm (D2u (φ₁ k)) p μ := by simp [Finset.sum_const]; ring
        have hle := (hdata (φ₁ k)).2.2.2.2
        linarith [lpNorm_nonneg (f := u (φ₁ k)) (p := p) (μ := μ),
          lpNorm_nonneg (f := Du (φ₁ k)) (p := p) (μ := μ),
          lpNorm_nonneg (f := D2u (φ₁ k)) (p := p) (μ := μ)])
  obtain ⟨φ₃, D2u₀, hφ₃, hD2u₀, hwlsc, hweakD2⟩ :=
    PaperLib.MeasureTheory.Lp.exists_subseq_weak_compact_euclideanLp hq
      (fun k ↦ D2u (φ₁ (φ₂ k))) M
      (fun k ↦ (hdata (φ₁ (φ₂ k))).2.2.2.1)
      (fun k ↦ by
        have hle := (hdata (φ₁ (φ₂ k))).2.2.2.2
        linarith [lpNorm_nonneg (f := u (φ₁ (φ₂ k))) (p := p) (μ := μ),
          lpNorm_nonneg (f := Du (φ₁ (φ₂ k))) (p := p) (μ := μ)])
  let φ : ℕ → ℕ := φ₁ ∘ φ₂ ∘ φ₃
  have hφ : StrictMono φ := hφ₁.comp (hφ₂.comp hφ₃)
  have htu : Tendsto (fun k ↦ lpNorm (u (φ k) - u₀) p μ) atTop (𝓝 0) :=
    htu₁.comp (hφ₂.comp hφ₃).tendsto_atTop
  have htDu : Tendsto (fun k ↦ lpNorm (Du (φ k) - Du₀) p μ) atTop (𝓝 0) :=
    htDu₂.comp hφ₃.tendsto_atTop
  have htsum : Tendsto (fun k ↦ lpNorm (u (φ k) - u₀) p μ + lpNorm (Du (φ k) - Du₀) p μ)
      atTop (𝓝 0) := by simpa only [add_zero] using htu.add htDu
  have htu_coord : ∀ j : Fin 3, ∀ ψ : Euclid3 → ℝ, IsSmoothCompactSupportedOn ΩR ψ →
      Tendsto (fun k ↦ ∫ x in ΩR, u (φ k) x j * (ψ x : ℂ)) atTop
        (𝓝 (∫ x in ΩR, u₀ x j * (ψ x : ℂ))) := fun j ψ hψ ↦
    tendsto_setIntegral_mul_of_tendsto_lpNorm hq
      (fun k ↦ PaperLib.MeasureTheory.Lp.memLp_coord_euclidean (hdata (φ k)).2.1 j)
      (PaperLib.MeasureTheory.Lp.memLp_coord_euclidean hu₀ j)
      (squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun k ↦ by
        have hfun : (fun x ↦ u (φ k) x j) - (fun x ↦ u₀ x j) =
            fun x ↦ (u (φ k) - u₀) x j := by ext x; simp
        rw [hfun]
        exact PaperLib.MeasureTheory.Lp.lpNorm_coord_le ((hdata (φ k)).2.1.sub hu₀) j) htu) hψ
  have htDu_coord : ∀ jk : Fin 3 × Fin 3, ∀ ψ : Euclid3 → ℝ,
      IsSmoothCompactSupportedOn ΩR ψ →
      Tendsto (fun k ↦ ∫ x in ΩR, Du (φ k) x jk * (ψ x : ℂ)) atTop
        (𝓝 (∫ x in ΩR, Du₀ x jk * (ψ x : ℂ))) := fun jk ψ hψ ↦
    tendsto_setIntegral_mul_of_tendsto_lpNorm hq
      (fun k ↦ PaperLib.MeasureTheory.Lp.memLp_coord_euclidean (hdata (φ k)).2.2.1 jk)
      (PaperLib.MeasureTheory.Lp.memLp_coord_euclidean hDu₀ jk)
      (squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun k ↦ by
        have hfun : (fun x ↦ Du (φ k) x jk) - (fun x ↦ Du₀ x jk) =
            fun x ↦ (Du (φ k) - Du₀) x jk := by ext x; simp
        rw [hfun]
        exact PaperLib.MeasureTheory.Lp.lpNorm_coord_le ((hdata (φ k)).2.2.1.sub hDu₀) jk) htDu)
      hψ
  have hhess₀ : HasWeakSpatialHessVec ΩR u₀ Du₀ D2u₀ := by
    rw [hasWeakSpatialHessVec_iff, hasWeakSpatialGradVec_iff]
    refine ⟨fun j k ↦ hasComplexMultiIndexWeakDeriv_of_tendsto_setIntegral hfin hq
        (PaperLib.MeasureTheory.Lp.memLp_coord_euclidean hu₀ j)
        (PaperLib.MeasureTheory.Lp.memLp_coord_euclidean hDu₀ (j, k))
        (fun m ↦ (hasWeakSpatialHessVec_iff.mp (hdata (φ m)).1).1 j k)
        (fun ψ hψ ↦ htu_coord j ψ hψ) (fun ψ hψ ↦ htDu_coord (j, k) ψ hψ),
      fun j k l ↦ ⟨hasComplexMultiIndexWeakDeriv_of_tendsto_setIntegral hfin hq
          (PaperLib.MeasureTheory.Lp.memLp_coord_euclidean hu₀ j)
          (PaperLib.MeasureTheory.Lp.memLp_coord_euclidean hD2u₀ (j, k, l))
          (fun m ↦ ((hasWeakSpatialHessVec_iff.mp (hdata (φ m)).1).2 j k l).1)
          (fun ψ hψ ↦ htu_coord j ψ hψ)
          (fun ψ hψ ↦ tendsto_setIntegral_coord_of_weak hweakD2 (j, k, l) hψ),
        hasComplexMultiIndexWeakDeriv_of_tendsto_setIntegral hfin hq
          (PaperLib.MeasureTheory.Lp.memLp_coord_euclidean hDu₀ (j, k))
          (PaperLib.MeasureTheory.Lp.memLp_coord_euclidean hD2u₀ (j, k, l))
          (fun m ↦ ((hasWeakSpatialHessVec_iff.mp (hdata (φ m)).1).2 j k l).2)
          (fun ψ hψ ↦ htDu_coord (j, k) ψ hψ)
          (fun ψ hψ ↦ tendsto_setIntegral_coord_of_weak hweakD2 (j, k, l) hψ)⟩⟩
  exact ⟨φ, u₀, Du₀, D2u₀, hφ, hhess₀, hu₀, hDu₀, hD2u₀,
    fun M₂ hM₂ ↦ hwlsc M₂ fun k ↦ hM₂ (φ₁ (φ₂ k)),
    hweakD2,
    fun htr ↦ hasZeroDirichletTraceOn_of_tendsto_sobolevW1q hq
      (fun k ↦ (hdata (φ k)).2.1) (fun k ↦ (hdata (φ k)).2.2.1) hu₀ hDu₀
      (fun k ↦ htr (φ k)) htsum,
    htsum⟩

/-- Rellich--Kondrachov sequential compactness in $W^{1,q}(\Omega_R; \mathbb{C}) \hookrightarrow
L^q(\Omega_R; \mathbb{C})$ ($1 < q < \infty$) on a truncated domain
$\Omega_R = \Omega \cap B(0, R)$ of an open set $\Omega \subseteq \mathbb{R}^3$ with uniformly
Lipschitz boundary ($\Omega^c \subseteq B(0, R)$), yielding strong $L^q$ convergence of $p$, weak
$L^q$ convergence of $Dp$, and top-order norm lower semicontinuity. -/
theorem rellich_kondrachov_w1q_truncatedDomain
    {Ω : Set Euclid3} {r₀ M_lip R q : ℝ} (hΩ : HasLipschitzBoundary r₀ M_lip Ω)
    (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 < q) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∀ (p : ℕ → Euclid3 → ℂ) (Dp : ℕ → Euclid3 → Vec3C) (M : ℝ),
      (∀ n, HasWeakGradScalarOn ΩR (p n) (Dp n) ∧
        MemLp (p n) (ENNReal.ofReal q) μ ∧
        MemLp (Dp n) (ENNReal.ofReal q) μ ∧
        lpNorm (p n) (ENNReal.ofReal q) μ + lpNorm (Dp n) (ENNReal.ofReal q) μ ≤ M) →
      ∃ (φ : ℕ → ℕ) (p₀ : Euclid3 → ℂ) (Dp₀ : Euclid3 → Vec3C),
        StrictMono φ ∧
        HasWeakGradScalarOn ΩR p₀ Dp₀ ∧
        MemLp p₀ (ENNReal.ofReal q) μ ∧
        MemLp Dp₀ (ENNReal.ofReal q) μ ∧
        (∀ M₁ : ℝ, (∀ n, lpNorm (Dp n) (ENNReal.ofReal q) μ ≤ M₁) →
          lpNorm Dp₀ (ENNReal.ofReal q) μ ≤ M₁) ∧
        (∀ Ψ : Euclid3 → Vec3C, MemLp Ψ (ENNReal.ofReal (q / (q - 1))) μ →
          Tendsto (fun k ↦ ∫ x in ΩR, ∑ j : Fin 3, Dp (φ k) x j * Ψ x j) atTop
            (𝓝 (∫ x in ΩR, ∑ j : Fin 3, Dp₀ x j * Ψ x j))) ∧
        Tendsto (fun k ↦ lpNorm (p (φ k) - p₀) (ENNReal.ofReal q) μ) atTop (𝓝 0) := by
  dsimp only
  rw [truncatedDomain_def]
  set ΩR := Ω ∩ ball 0 R
  set μ := volume.restrict ΩR
  set p := ENNReal.ofReal q
  have hΩR_open : IsOpen ΩR := (hasLipschitzBoundary_iff.mp hΩ).2.2.2.1.inter isOpen_ball
  have hfin : volume ΩR < ⊤ := (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin.ne
  intro ps Dp M hdata
  let Pvec : ℕ → Euclid3 → EuclideanSpace ℂ Unit :=
    fun n x ↦ WithLp.toLp 2 fun _ ↦ ps n x
  have hPvec_norm : ∀ n x, ‖Pvec n x‖ = ‖ps n x‖ := fun n x ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [Pvec]
  have hPvec_mem : ∀ n, MemLp (Pvec n) p μ := fun n ↦
    MemLp.ae_eq
      (Eventually.of_forall fun x ↦ by ext u; cases u; simp [Pvec])
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
        (EuclideanSpace.single () (1 : ℂ))).comp_memLp' (hdata n).2.1)
  obtain ⟨φ₁, P₀, hφ₁, hP₀, htP₁⟩ :=
    PaperLib.Analysis.Sobolev.rellich_kondrachov_complex_vec_inter_ball
      (n := 3) (by omega) hΩ hR hcompl hq.le
      Pvec (fun n _ k x ↦ Dp n x k) (4 * M)
      (fun n _ k ↦ hasWeakLineDerivOn_of_hasMultiIndexWeakDeriv hΩR_open
        ((hasWeakGradScalarOn_iff.mp (hdata n).1) k).1)
      (fun n _ k ↦ hasWeakLineDerivOn_of_hasMultiIndexWeakDeriv hΩR_open
        ((hasWeakGradScalarOn_iff.mp (hdata n).1) k).2)
      hPvec_mem
      (fun n _ k ↦ PaperLib.MeasureTheory.Lp.memLp_coord_euclidean (hdata n).2.2.1 k)
      (fun n ↦ by
        have h1 : lpNorm (Pvec n) p μ = lpNorm (ps n) p μ := by
          rw [lpNorm, lpNorm]
          exact congrArg ENNReal.toReal
            (eLpNorm_congr_norm_ae (hPvec_mem n).aestronglyMeasurable
              (hdata n).2.1.aestronglyMeasurable (Eventually.of_forall (hPvec_norm n)))
        have h2 : ∑ _u : Unit, ∑ k : Fin 3, lpNorm (fun x ↦ Dp n x k) p μ ≤
            3 * lpNorm (Dp n) p μ := by
          calc ∑ _u : Unit, ∑ k : Fin 3, lpNorm (fun x ↦ Dp n x k) p μ
              ≤ ∑ _u : Unit, ∑ _k : Fin 3, lpNorm (Dp n) p μ :=
                Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun k _ ↦
                  PaperLib.MeasureTheory.Lp.lpNorm_coord_le (hdata n).2.2.1 k
            _ = 3 * lpNorm (Dp n) p μ := by simp [Finset.sum_const]
        have hle := (hdata n).2.2.2
        linarith [lpNorm_nonneg (f := ps n) (p := p) (μ := μ),
          lpNorm_nonneg (f := Dp n) (p := p) (μ := μ)])
  obtain ⟨φ₂, Dp₀, hφ₂, hDp₀, hwlsc, hweakDp⟩ :=
    PaperLib.MeasureTheory.Lp.exists_subseq_weak_compact_euclideanLp hq
      (fun k ↦ Dp (φ₁ k)) M
      (fun k ↦ (hdata (φ₁ k)).2.2.1)
      (fun k ↦ by
        have hle := (hdata (φ₁ k)).2.2.2
        linarith [lpNorm_nonneg (f := ps (φ₁ k)) (p := p) (μ := μ)])
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  let p₀ : Euclid3 → ℂ := fun x ↦ P₀ x ()
  have hp₀ : MemLp p₀ p μ := PaperLib.MeasureTheory.Lp.memLp_coord_euclidean hP₀ ()
  have htp : Tendsto (fun k ↦ lpNorm (ps (φ k) - p₀) p μ) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun k ↦ by
      have hfun : ps (φ k) - p₀ = fun x ↦ (Pvec (φ k) - P₀) x () := by
        ext x; simp [Pvec, p₀]
      rw [hfun]
      exact PaperLib.MeasureTheory.Lp.lpNorm_coord_le ((hPvec_mem (φ k)).sub hP₀) ())
      (htP₁.comp hφ₂.tendsto_atTop)
  have hgrad₀ : HasWeakGradScalarOn ΩR p₀ Dp₀ := by
    rw [hasWeakGradScalarOn_iff]
    intro k
    exact hasComplexMultiIndexWeakDeriv_of_tendsto_setIntegral hfin hq hp₀
      (PaperLib.MeasureTheory.Lp.memLp_coord_euclidean hDp₀ k)
      (fun m ↦ (hasWeakGradScalarOn_iff.mp (hdata (φ m)).1) k)
      (fun ψ hψ ↦ tendsto_setIntegral_mul_of_tendsto_lpNorm hq
        (fun m ↦ (hdata (φ m)).2.1) hp₀ htp hψ)
      (fun ψ hψ ↦ tendsto_setIntegral_coord_of_weak hweakDp k hψ)
  exact ⟨φ, p₀, Dp₀, hφ₁.comp hφ₂, hgrad₀, hp₀, hDp₀,
    fun M₁ hM₁ ↦ hwlsc M₁ fun k ↦ hM₁ (φ₁ k), hweakDp, htp⟩

/-- Rellich--Kondrachov sequential compactness in $L^q(\Omega_R; \mathbb{C}^3) \hookrightarrow
W^{-1,q}(\Omega_R; \mathbb{C}^3)$ ($1 < q < \infty$) on a truncated domain
$\Omega_R = \Omega \cap B(0, R)$ of an open set $\Omega \subseteq \mathbb{R}^3$ with uniformly
Lipschitz boundary ($\Omega^c \subseteq B(0, R)$), yielding weak $L^q$ convergence, the norm bound
`lpNorm w₀ (ENNReal.ofReal q) μ ≤ max M 0`, and strong $W^{-1,q}(\Omega_R)$ convergence. -/
theorem rellich_kondrachov_lq_negSobolev_truncatedDomain
    {Ω : Set Euclid3} {r₀ M_lip R q : ℝ} (hΩ : HasLipschitzBoundary r₀ M_lip Ω)
    (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 < q) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∀ (w : ℕ → Euclid3 → Vec3C) (M : ℝ),
      (∀ n, MemLp (w n) (ENNReal.ofReal q) μ ∧ lpNorm (w n) (ENNReal.ofReal q) μ ≤ M) →
      ∃ (φ : ℕ → ℕ) (w₀ : Euclid3 → Vec3C),
        StrictMono φ ∧
        MemLp w₀ (ENNReal.ofReal q) μ ∧
        lpNorm w₀ (ENNReal.ofReal q) μ ≤ max M 0 ∧
        (∀ Ψ : Euclid3 → Vec3C, MemLp Ψ (ENNReal.ofReal (q / (q - 1))) μ →
          Tendsto (fun k ↦ ∫ x in ΩR, ∑ j : Fin 3, w (φ k) x j * Ψ x j) atTop
            (𝓝 (∫ x in ΩR, ∑ j : Fin 3, w₀ x j * Ψ x j))) ∧
        Tendsto (fun k ↦ negSobolevNormOn q ΩR (w (φ k) - w₀)) atTop (𝓝 0) := by
  dsimp only
  rw [truncatedDomain_def]
  set ΩR := Ω ∩ ball 0 R
  set μ := volume.restrict ΩR
  set p := ENNReal.ofReal q
  set q' := q / (q - 1)
  set p' := ENNReal.ofReal q'
  have hΩR_open : IsOpen ΩR := (hasLipschitzBoundary_iff.mp hΩ).2.2.2.1.inter isOpen_ball
  have hfin : volume ΩR < ⊤ := (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin.ne
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr hq.le
  have hq'1 : 1 < q' := by rw [one_lt_div (sub_pos.mpr hq)]; linarith
  intro w M hw
  obtain ⟨φ, w₀, hφ, hw₀, hwlsc, hweakw⟩ :=
    PaperLib.MeasureTheory.Lp.exists_subseq_weak_compact_euclideanLp hq w M
      (fun n ↦ (hw n).1) (fun n ↦ (hw n).2)
  have hw₀_le : lpNorm w₀ p μ ≤ max M 0 :=
    hwlsc (max M 0) fun n ↦ (hw n).2.trans (le_max_left M 0)
  refine ⟨φ, w₀, hφ, hw₀, hw₀_le, hweakw, ?_⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ k in atTop, ε ≤ negSobolevNormOn q ΩR (w (φ k) - w₀) := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hkN, hk⟩ := hfreq N
    refine ⟨k, hkN, ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (negSobolevNormOn_nonneg q ΩR _)] using hk
  obtain ⟨ψ, hψ, hψ_ge⟩ := Filter.extraction_of_frequently_atTop hfreq'
  have hexΦ : ∀ m : ℕ, ∃ Φ : Euclid3 → Vec3C,
      IsSmoothCompactVec3TestOn ΩR Φ ∧
      sobolevW1qNormOn q' ΩR Φ (classicalGradVec3C Φ) ≤ 1 ∧
      ε / 2 < ‖∫ x in ΩR, ∑ j : Fin 3, (w (φ (ψ m)) - w₀) x j * Φ x j‖ := by
    intro m
    have hlt : ε / 2 < negSobolevNormOn q ΩR (w (φ (ψ m)) - w₀) :=
      (half_lt_self hε).trans_le (hψ_ge m)
    rw [negSobolevNormOn_def] at hlt
    have hne : {r : ℝ | ∃ Φ : Euclid3 → Vec3C, IsSmoothCompactVec3TestOn ΩR Φ ∧
        sobolevW1qNormOn q' ΩR Φ (classicalGradVec3C Φ) ≤ 1 ∧
        r = ‖∫ x in ΩR, ∑ j : Fin 3, (w (φ (ψ m)) - w₀) x j * Φ x j‖}.Nonempty := by
      refine ⟨0, 0, fun _ ↦ ⟨⟨HasCompactSupport.zero, contDiff_const, by simp⟩,
        ⟨HasCompactSupport.zero, contDiff_const, by simp⟩⟩, by simp, by simp⟩
    obtain ⟨r, ⟨Φ, hΦ, hnorm1, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne hlt
    exact ⟨Φ, hΦ, hnorm1, hr⟩
  choose Φ hΦ hΦ_norm hΦ_gt using hexΦ
  obtain ⟨τ, Φ₀, hτ, hΦ₀, htΦ⟩ :=
    PaperLib.Analysis.Sobolev.rellich_kondrachov_complex_vec_inter_ball
      (n := 3) (by omega) hΩ hR hcompl hq'1.le
      Φ (fun m j k x ↦ classicalGradVec3C (Φ m) x (j, k)) 10
      (fun m j k ↦ hasWeakLineDerivOn_of_hasMultiIndexWeakDeriv hΩR_open
        ((hasWeakSpatialHessVec_iff.mp
          (hasWeakSpatialHessVec_of_isSmoothCompactVec3TestOn (hΦ m))).1 j k).1)
      (fun m j k ↦ hasWeakLineDerivOn_of_hasMultiIndexWeakDeriv hΩR_open
        ((hasWeakSpatialHessVec_iff.mp
          (hasWeakSpatialHessVec_of_isSmoothCompactVec3TestOn (hΦ m))).1 j k).2)
      (fun m ↦ (memLp_of_isSmoothCompactVec3TestOn_lp (hΦ m) p').1)
      (fun m j k ↦ PaperLib.MeasureTheory.Lp.memLp_coord_euclidean
        (memLp_of_isSmoothCompactVec3TestOn_lp (hΦ m) p').2.1 (j, k))
      (fun m ↦ by
        have h1 : lpNorm (Φ m) p' μ + lpNorm (classicalGradVec3C (Φ m)) p' μ ≤ 1 := by
          simpa only [sobolevW1qNormOn_def] using hΦ_norm m
        have h2 : ∑ j : Fin 3, ∑ k : Fin 3,
            lpNorm (fun x ↦ classicalGradVec3C (Φ m) x (j, k)) p' μ ≤
            9 * lpNorm (classicalGradVec3C (Φ m)) p' μ := by
          calc ∑ j : Fin 3, ∑ k : Fin 3,
                lpNorm (fun x ↦ classicalGradVec3C (Φ m) x (j, k)) p' μ
              ≤ ∑ _j : Fin 3, ∑ _k : Fin 3, lpNorm (classicalGradVec3C (Φ m)) p' μ :=
                Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
                  PaperLib.MeasureTheory.Lp.lpNorm_coord_le
                    (memLp_of_isSmoothCompactVec3TestOn_lp (hΦ m) p').2.1 (j, k)
            _ = 9 * lpNorm (classicalGradVec3C (Φ m)) p' μ := by simp [Finset.sum_const]; ring
        linarith [lpNorm_nonneg (f := Φ m) (p := p') (μ := μ),
          lpNorm_nonneg (f := classicalGradVec3C (Φ m)) (p := p') (μ := μ)])
  have ht_term1 : Tendsto (fun l ↦
      (2 * max M 0) * lpNorm (Φ (τ l) - Φ₀) p' μ) atTop (𝓝 0) := by
    simpa using htΦ.const_mul (2 * max M 0)
  have ht_term2 : Tendsto (fun l ↦
      ‖(∫ x in ΩR, ∑ j : Fin 3, w (φ (ψ (τ l))) x j * Φ₀ x j) -
        (∫ x in ΩR, ∑ j : Fin 3, w₀ x j * Φ₀ x j)‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp ((hweakw Φ₀ hΦ₀).comp (hψ.comp hτ).tendsto_atTop)
  have ht_pair : Tendsto (fun l ↦
      ‖∫ x in ΩR, ∑ j : Fin 3, (w (φ (ψ (τ l))) - w₀) x j * Φ (τ l) x j‖)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
      (by simpa only [add_zero] using ht_term1.add ht_term2)
    set v_l : Euclid3 → Vec3C := w (φ (ψ (τ l))) - w₀
    have hv_l : MemLp v_l p μ := (hw (φ (ψ (τ l)))).1.sub hw₀
    have hΦ_l : MemLp (Φ (τ l)) p' μ :=
      (memLp_of_isSmoothCompactVec3TestOn_lp (hΦ (τ l)) p').1
    have hsplit : ∫ x in ΩR, ∑ j : Fin 3, v_l x j * Φ (τ l) x j =
        (∫ x in ΩR, ∑ j : Fin 3, v_l x j * (Φ (τ l) - Φ₀) x j) +
          ((∫ x in ΩR, ∑ j : Fin 3, w (φ (ψ (τ l))) x j * Φ₀ x j) -
            (∫ x in ΩR, ∑ j : Fin 3, w₀ x j * Φ₀ x j)) := by
      have hintA :=
        (PaperLib.MeasureTheory.Lp.integrable_and_norm_integral_sum_mul_euclidean_le hq hv_l
          (hΦ_l.sub hΦ₀)).1
      have hintB :=
        (PaperLib.MeasureTheory.Lp.integrable_and_norm_integral_sum_mul_euclidean_le hq hv_l
          hΦ₀).1
      have hintW :=
        (PaperLib.MeasureTheory.Lp.integrable_and_norm_integral_sum_mul_euclidean_le hq
          (hw (φ (ψ (τ l)))).1 hΦ₀).1
      have hintW0 :=
        (PaperLib.MeasureTheory.Lp.integrable_and_norm_integral_sum_mul_euclidean_le hq hw₀
          hΦ₀).1
      have hB : ∫ x in ΩR, ∑ j : Fin 3, v_l x j * Φ₀ x j =
          (∫ x in ΩR, ∑ j : Fin 3, w (φ (ψ (τ l))) x j * Φ₀ x j) -
            (∫ x in ΩR, ∑ j : Fin 3, w₀ x j * Φ₀ x j) := by
        rw [← integral_sub hintW hintW0]
        congr 1 with x
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [v_l, sub_mul]
      rw [← hB, ← integral_add hintA hintB]
      congr 1 with x
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [mul_sub]
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (PaperLib.MeasureTheory.Lp.integrable_and_norm_integral_sum_mul_euclidean_le hq hv_l
      (hΦ_l.sub hΦ₀)).2.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ lpNorm_nonneg
    have hv_norm : lpNorm v_l p μ ≤ 2 * max M 0 := by
      have htri : lpNorm v_l p μ ≤ lpNorm (w (φ (ψ (τ l)))) p μ + lpNorm w₀ p μ := by
        have hsub_eq : v_l = w (φ (ψ (τ l))) + (-w₀) := by
          ext x j; simp [v_l, sub_eq_add_neg]
        rw [hsub_eq]
        simpa only [lpNorm_neg] using PaperLib.MeasureTheory.Lp.lpNorm_add_le_of_memLp hp1
          (hw _).1 hw₀.neg
      linarith [(hw (φ (ψ (τ l)))).2.trans (le_max_left M 0), hw₀_le]
    exact hv_norm
  obtain ⟨l, hl⟩ := Metric.tendsto_atTop.mp ht_pair (ε / 2) (half_pos hε)
  have hlt : ‖∫ x in ΩR,
      ∑ j : Fin 3, (w (φ (ψ (τ l))) - w₀) x j * Φ (τ l) x j‖ < ε / 2 := by
    have hl0 := hl l le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hl0
  exact lt_asymm (hΦ_gt (τ l)) hlt

end PaperLib.Analysis.StokesOseenExterior

end
