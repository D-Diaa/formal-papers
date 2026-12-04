/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.StokesGlobal
public import PaperLib.Analysis.StokesOseenExterior.StokesComplex
public import PaperLib.Analysis.StokesOseenExterior.StokesPressure
public import PaperLib.Analysis.StokesOseenExterior.BogovskiiGluing
public import PaperLib.Analysis.StokesOseenExterior.SobolevBridge
public import PaperLib.Analysis.StokesOseenExterior.DomainGeometry
public import PaperLib.Analysis.StokesOseenExterior.HelmholtzLaplacian
import PaperLib.Analysis.PDE.StokesOseenExterior.StokesTransfer

/-!
# Uniform Invading-Domain Stokes Coercivity (`HeywoodStokes`)

This module establishes the $R$-uniform invading-domain Stokes $H^2 \times H^1$ coercivity
estimate on $\Omega_R = \Omega \cap B(0, R)$ ($R \ge R_0 + 1$) together with the $R$-uniform
annular Nečas pressure bound used both here and in the rotational commutator analysis.

## Main Results

* `TauCeti.PDE.lpNorm_two_subset_le_of_hasZeroDirichletTraceOn`: $R$-uniform $L^2$ bound on any
  fixed bounded measurable subset $S \subseteq D$ from the domain-uniform $L^6$ Sobolev embedding.
* `TauCeti.PDE.exists_necas_annulus_pressure_bound`: $R$-uniform Nečas bound on a fixed inner
  annulus $A \Subset \Omega_{R_0 + 1}$ after subtracting the annular average of the pressure.
* `TauCeti.PDE.exists_uniform_stokes_coercivity`: Part 2 of
  `heywood_invading_domain_stokes_coercivity`, proving
  $\|D^2 w\|_{L^2(\Omega_R)} + \|D\pi\|_{L^2(\Omega_R)} \le C_H (\|F\|_{L^2(\Omega_R)} +
  \|Dw\|_{L^2(\Omega_R)})$ with $C_H$ independent of $R \ge R_0 + 1$.
-/

namespace TauCeti.PDE

open Bornology Filter _root_.MeasureTheory Metric Set TopologicalSpace
open PaperLib.Analysis.StokesOseenExterior
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

public section HeywoodStokesCoercivity

/-! ### Section 1: Annular $L^6 \to L^2$ Bound and Component Norm Helpers -/

private lemma lpNorm_two_le_of_lpNorm_six_subset {E : Type*} [NormedAddCommGroup E]
    {S D : Set Euclid3} (hSD : S ⊆ D) (hS_bdd : Bornology.IsBounded S)
    {f : Euclid3 → E} (hf : MemLp f (ENNReal.ofReal 6) (volume.restrict D)) :
    lpNorm f 2 (volume.restrict S) ≤
      (volume S).toReal ^ (1 / 3 : ℝ) * lpNorm f (ENNReal.ofReal 6) (volume.restrict D) := by
  have h6eq : ENNReal.ofReal 6 = (6 : ℝ≥0∞) := by norm_num
  rw [h6eq] at hf ⊢
  have hS_lt : volume S ≠ ⊤ := hS_bdd.measure_lt_top.ne
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := f)
    (μ := volume.restrict S) (p := 2) (q := 6) (by norm_num) (by norm_num)
  have hexp : 1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal = (1 / 3 : ℝ) := by norm_num
  rw [hexp, Measure.restrict_apply_univ] at hcmp
  have hmono : eLpNorm f 6 (volume.restrict S) ≤ eLpNorm f 6 (volume.restrict D) :=
    eLpNorm_mono_measure f (Measure.restrict_mono hSD le_rfl)
  have hle : eLpNorm f 2 (volume.restrict S) ≤
      eLpNorm f 6 (volume.restrict D) * (volume S) ^ (1 / 3 : ℝ) :=
    hcmp.trans (mul_le_mul_of_nonneg_right hmono (zero_le : 0 ≤ (volume S) ^ (1 / 3 : ℝ)))
  have hprod_ne : eLpNorm f 6 (volume.restrict D) * (volume S) ^ (1 / 3 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top hf.eLpNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hS_lt)
  have hreal := ENNReal.toReal_mono hprod_ne hle
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, mul_comm] at hreal
  exact hreal

/-- $R$-uniform $L^2(S)$ bound on a fixed bounded subset $S \subseteq D$ for any zero-trace pair
`(w, Dw)` on a bounded open set $D \subset \mathbb{R}^3$. -/
theorem lpNorm_two_subset_le_of_hasZeroDirichletTraceOn {S D : Set Euclid3} (hSD : S ⊆ D)
    (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D) (hS_bdd : Bornology.IsBounded S)
    {w : Euclid3 → Vec3C} {Dw : Euclid3 → Mat3C}
    (htr : HasZeroDirichletTraceOn D 2 w Dw) (hDw : MemLp Dw 2 (volume.restrict D)) :
    lpNorm w 2 (volume.restrict S) ≤
      (volume S).toReal ^ (1 / 3 : ℝ) * uniformSobolevConst *
        lpNorm Dw 2 (volume.restrict D) := by
  obtain ⟨hw6, hsob⟩ := memLp_six_and_lpNorm_le_of_hasZeroDirichletTraceOn hD_open hD_bdd htr hDw
  calc lpNorm w 2 (volume.restrict S)
      ≤ (volume S).toReal ^ (1 / 3 : ℝ) * lpNorm w (ENNReal.ofReal 6) (volume.restrict D) :=
        lpNorm_two_le_of_lpNorm_six_subset hSD hS_bdd hw6
    _ ≤ (volume S).toReal ^ (1 / 3 : ℝ) * (uniformSobolevConst * lpNorm Dw 2 (volume.restrict D)) :=
        mul_le_mul_of_nonneg_left hsob (by positivity)
    _ = (volume S).toReal ^ (1 / 3 : ℝ) * uniformSobolevConst *
          lpNorm Dw 2 (volume.restrict D) := by ring

private lemma lp_norm_le_lpNorm_of_ae_norm_le {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {μ : Measure Euclid3} (g : Lp E 2 μ) {f : Euclid3 → F}
    (hf : MemLp f 2 μ) (hle : ∀ᵐ x ∂μ, ‖(g : Euclid3 → E) x‖ ≤ ‖f x‖) :
    ‖g‖ ≤ lpNorm f 2 μ := by
  rw [Lp.norm_def, lpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_ae (Lp.aestronglyMeasurable g) hle)

private lemma sum_lp_norm_vec3C_re_im {μ : Measure Euclid3} {F : Euclid3 → Vec3C}
    (hF : MemLp F 2 μ) (fRe fIm : Fin 3 → Lp ℝ 2 μ)
    (hf : ∀ j : Fin 3, (fRe j : Euclid3 → ℝ) =ᵐ[μ] (fun x ↦ (F x j).re) ∧
      (fIm j : Euclid3 → ℝ) =ᵐ[μ] (fun x ↦ (F x j).im)) :
    (∑ j : Fin 3, ‖fRe j‖) ≤ 3 * lpNorm F 2 μ ∧ (∑ j : Fin 3, ‖fIm j‖) ≤ 3 * lpNorm F 2 μ := by
  have h1 : ∀ j : Fin 3, ‖fRe j‖ ≤ lpNorm F 2 μ ∧ ‖fIm j‖ ≤ lpNorm F 2 μ := fun j ↦ by
    refine ⟨lp_norm_le_lpNorm_of_ae_norm_le (fRe j) hF ((hf j).1.mono fun x hx ↦ ?_),
      lp_norm_le_lpNorm_of_ae_norm_le (fIm j) hF ((hf j).2.mono fun x hx ↦ ?_)⟩
    · rw [hx, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm (F x j)).trans (PiLp.norm_apply_le (F x) j)
    · rw [hx, Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm (F x j)).trans (PiLp.norm_apply_le (F x) j)
  refine ⟨(Finset.sum_le_sum fun j _ ↦ (h1 j).1).trans (by simp),
    (Finset.sum_le_sum fun j _ ↦ (h1 j).2).trans (by simp)⟩

private lemma sum_grad_norm_mat3C_re_im {D : Opens Euclid3} {Dw : Euclid3 → Mat3C}
    (hDw : MemLp Dw 2 (volume.restrict (D : Set Euclid3))) (uRe uIm : Fin 3 → W1p volume D 2)
    (hgr : ∀ j : Fin 3,
      (W1p.gradient (uRe j) : Euclid3 → Euclid3) =ᵐ[volume.restrict (D : Set Euclid3)]
        (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dw x (j, k)).re) ∧
      (W1p.gradient (uIm j) : Euclid3 → Euclid3) =ᵐ[volume.restrict (D : Set Euclid3)]
        (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dw x (j, k)).im)) :
    (∑ j : Fin 3, ‖W1p.gradient (uRe j)‖) ≤
      3 * lpNorm Dw 2 (volume.restrict (D : Set Euclid3)) ∧
    (∑ j : Fin 3, ‖W1p.gradient (uIm j)‖) ≤
      3 * lpNorm Dw 2 (volume.restrict (D : Set Euclid3)) := by
  have hrow : ∀ (j : Fin 3) (x : Euclid3) (g : Fin 3 → ℝ),
      (∀ k, |g k| ≤ ‖Dw x (j, k)‖) → ‖WithLp.toLp 2 g‖ ≤ ‖Dw x‖ := fun j x g hg ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_)
      (Finset.single_le_sum (f := fun i : Fin 3 ↦ ∑ k : Fin 3, ‖Dw x (i, k)‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
    rw [Real.norm_eq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (hg k)
  have h1 : ∀ j : Fin 3,
      ‖W1p.gradient (uRe j)‖ ≤ lpNorm Dw 2 (volume.restrict (D : Set Euclid3)) ∧
      ‖W1p.gradient (uIm j)‖ ≤ lpNorm Dw 2 (volume.restrict (D : Set Euclid3)) := fun j ↦
    ⟨lp_norm_le_lpNorm_of_ae_norm_le _ hDw ((hgr j).1.mono fun x hx ↦
        hx ▸ hrow j x _ fun k ↦ Complex.abs_re_le_norm _),
     lp_norm_le_lpNorm_of_ae_norm_le _ hDw ((hgr j).2.mono fun x hx ↦
        hx ▸ hrow j x _ fun k ↦ Complex.abs_im_le_norm _)⟩
  refine ⟨(Finset.sum_le_sum fun j _ ↦ (h1 j).1).trans (by simp),
    (Finset.sum_le_sum fun j _ ↦ (h1 j).2).trans (by simp)⟩

/-- A spherical shell $\{r_1 < \|x\| < r_2\}$ with $R_0 < r_1$ and $r_2 \le R$ lies inside the
truncated exterior domain $\Omega_R = \Omega \cap B(0, R)$ when $\Omega^c \subseteq B(0, R_0)$. -/
theorem sphericalShell_subset_truncatedDomain {Ω : Set Euclid3} {R₀ r₁ r₂ R : ℝ}
    (hcompl : Ωᶜ ⊆ ball 0 R₀) (hr₁ : R₀ < r₁) (hr₂ : r₂ ≤ R) :
    sphericalShell 3 r₁ r₂ ⊆ truncatedDomain Ω R := by
  intro x hx
  rw [sphericalShell_def] at hx
  refine mem_truncatedDomain.mpr ⟨?_, hx.2.trans_le hr₂⟩
  by_contra hnot
  linarith [mem_ball_zero_iff.mp (hcompl hnot), hx.1]

/-! ### Section 2: $R$-Uniform Nečas Annulus Pressure Bound -/

private lemma necas_annulus_restrict_eq {A ΩR : Opens Euclid3} (hAΩR : A ≤ ΩR)
    {p0 p : Lp ℝ 2 (volume.restrict (ΩR : Set Euclid3))}
    {pA : Lp ℝ 2 (volume.restrict (A : Set Euclid3))} {c : ℝ}
    (hsub : (p : Euclid3 → ℝ) =ᵐ[volume.restrict (ΩR : Set Euclid3)]
      fun x ↦ (p0 : Euclid3 → ℝ) x - c)
    (hpA : (pA : Euclid3 → ℝ) =ᵐ[volume.restrict (A : Set Euclid3)]
      fun x ↦ (Wkp.restrictL hAΩR 0 p0 : Euclid3 → ℝ) x - c) :
    Wkp.restrictL hAΩR 0 p = pA := by
  apply Lp.ext
  filter_upwards [Wkp.value_restrictL_ae hAΩR 0 p,
    ae_restrict_of_ae_restrict_of_subset hAΩR hsub,
    Wkp.value_restrictL_ae hAΩR 0 p0, hpA] with x h1 h2 h3 h4
  rw [Wkp.value_zero, Wkp.value_zero] at h1 h3
  rw [h1, h2, ← h3, h4]

private lemma necas_annulus_comp_bound {A ΩR : Opens Euclid3} (hAΩR : A ≤ ΩR)
    {B_norm : ℝ} (hB_nn : 0 ≤ B_norm)
    {F : Euclid3 → Vec3C} {Dw : Euclid3 → Mat3C}
    {pX : Lp ℝ 2 (volume.restrict (ΩR : Set Euclid3))}
    {pAX : Lp ℝ 2 (volume.restrict (A : Set Euclid3))}
    {uX : Fin 3 → W1p volume ΩR 2}
    {fX : Fin 3 → Lp ℝ 2 (volume.restrict (ΩR : Set Euclid3))}
    (heq : Wkp.restrictL hAΩR 0 pX = pAX)
    (hne : ‖pAX‖ ≤ B_norm * (∑ j : Fin 3, ‖W1p.gradient (W1p.restrictL hAΩR (uX j))‖ +
      ∑ j : Fin 3, ‖Wkp.restrictL hAΩR 0 (fX j)‖))
    (hgr : (∑ j : Fin 3, ‖W1p.gradient (uX j)‖) ≤
      3 * lpNorm Dw 2 (volume.restrict (ΩR : Set Euclid3)))
    (hf : (∑ j : Fin 3, ‖fX j‖) ≤ 3 * lpNorm F 2 (volume.restrict (ΩR : Set Euclid3))) :
    ‖Wkp.restrictL hAΩR 0 pX‖ ≤ (3 * B_norm + 1) *
      (lpNorm F 2 (volume.restrict (ΩR : Set Euclid3)) +
        lpNorm Dw 2 (volume.restrict (ΩR : Set Euclid3))) := by
  rw [heq]
  have h1 := (Finset.sum_le_sum fun j _ ↦ lp_norm_restrictL_grad_le hAΩR (uX j)).trans hgr
  have h2 := (Finset.sum_le_sum fun j _ ↦ Wkp.norm_restrictL_le hAΩR 0 (fX j)).trans hf
  have hF_nn : 0 ≤ lpNorm F 2 (volume.restrict (ΩR : Set Euclid3)) := lpNorm_nonneg
  have hD_nn : 0 ≤ lpNorm Dw 2 (volume.restrict (ΩR : Set Euclid3)) := lpNorm_nonneg
  calc ‖pAX‖ ≤ B_norm * (3 * lpNorm Dw 2 (volume.restrict (ΩR : Set Euclid3)) +
          3 * lpNorm F 2 (volume.restrict (ΩR : Set Euclid3))) :=
        hne.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hB_nn)
    _ ≤ (3 * B_norm + 1) * (lpNorm F 2 (volume.restrict (ΩR : Set Euclid3)) +
          lpNorm Dw 2 (volume.restrict (ΩR : Set Euclid3))) := by linarith

private lemma lpNorm_sub_cplx_le_of_re_im {A ΩR : Opens Euclid3} (hAΩR : A ≤ ΩR)
    {pi : Euclid3 → ℂ} {pRe pIm : Lp ℝ 2 (volume.restrict (ΩR : Set Euclid3))} {cRe cIm : ℝ}
    (hpRe : (pRe : Euclid3 → ℝ) =ᵐ[volume.restrict (ΩR : Set Euclid3)] fun x ↦ (pi x).re - cRe)
    (hpIm : (pIm : Euclid3 → ℝ) =ᵐ[volume.restrict (ΩR : Set Euclid3)] fun x ↦ (pi x).im - cIm) :
    lpNorm (fun x ↦ pi x - ((cRe : ℂ) + Complex.I * (cIm : ℂ))) 2
        (volume.restrict (A : Set Euclid3)) ≤
      ‖Wkp.restrictL hAΩR 0 pRe‖ + ‖Wkp.restrictL hAΩR 0 pIm‖ := by
  let μA := volume.restrict (A : Set Euclid3)
  let rRe : Lp ℝ 2 μA := Wkp.restrictL hAΩR 0 pRe
  let rIm : Lp ℝ 2 μA := Wkp.restrictL hAΩR 0 pIm
  have hre_A : (rRe : Euclid3 → ℝ) =ᵐ[μA] fun x ↦ (pi x).re - cRe := by
    filter_upwards [Wkp.value_restrictL_ae hAΩR 0 pRe,
      ae_restrict_of_ae_restrict_of_subset hAΩR hpRe] with x h1 h2
    rw [Wkp.value_zero, Wkp.value_zero] at h1; rw [h1, h2]
  have him_A : (rIm : Euclid3 → ℝ) =ᵐ[μA] fun x ↦ (pi x).im - cIm := by
    filter_upwards [Wkp.value_restrictL_ae hAΩR 0 pIm,
      ae_restrict_of_ae_restrict_of_subset hAΩR hpIm] with x h1 h2
    rw [Wkp.value_zero, Wkp.value_zero] at h1; rw [h1, h2]
  have hpt : (fun x ↦ pi x - ((cRe : ℂ) + Complex.I * (cIm : ℂ))) =ᵐ[μA]
      fun x ↦ (rRe x : ℂ) + Complex.I * (rIm x : ℂ) := by
    filter_upwards [hre_A, him_A] with x h1 h2
    apply Complex.ext <;> simp [h1, h2]
  have hm1 : MemLp (fun x ↦ (rRe x : ℂ)) 2 μA := Complex.ofRealCLM.comp_memLp' (Lp.memLp rRe)
  have hm2 : MemLp (fun x ↦ Complex.I * (rIm x : ℂ)) 2 μA :=
    (Complex.ofRealCLM.comp_memLp' (Lp.memLp rIm)).const_mul Complex.I
  rw [lpNorm, eLpNorm_congr_ae hpt]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hm1.eLpNorm_ne_top, hm2.eLpNorm_ne_top⟩)
    (eLpNorm_add_le one_le_two)).trans ?_
  rw [ENNReal.toReal_add hm1.eLpNorm_ne_top hm2.eLpNorm_ne_top]
  have hn1 : (eLpNorm (fun x ↦ (rRe x : ℂ)) 2 μA).toReal = ‖rRe‖ := by
    rw [Lp.norm_def]; congr 1
    exact eLpNorm_congr_norm_ae hm1.aestronglyMeasurable (Lp.aestronglyMeasurable rRe)
      (Eventually.of_forall fun x ↦ by simp)
  have hn2 : (eLpNorm (fun x ↦ Complex.I * (rIm x : ℂ)) 2 μA).toReal = ‖rIm‖ := by
    rw [Lp.norm_def]; congr 1
    exact eLpNorm_congr_norm_ae hm2.aestronglyMeasurable (Lp.aestronglyMeasurable rIm)
      (Eventually.of_forall fun x ↦ by simp)
  rw [hn1, hn2]

private lemma necas_annulus_pressure_bound_at_R {A_set ΩR_set : Set Euclid3}
    (hA_open : IsOpen A_set) (hΩR_open : IsOpen ΩR_set) (hAΩR : A_set ⊆ ΩR_set)
    (hA_bdd : Bornology.IsBounded A_set) (hΩR_bdd : Bornology.IsBounded ΩR_set)
    {r_R M_R : ℝ} (hΩR_ck : HasCkHolderBoundary 3 0 r_R M_R ΩR_set)
    {B_A : l2ZeroMeanSubmodule ⟨A_set, hA_open⟩ →L[ℝ] SobolevH10Vec ⟨A_set, hA_open⟩}
    (hB_A : ∀ f : l2ZeroMeanSubmodule ⟨A_set, hA_open⟩,
      sobolevDivH10L (B_A f) = (f : Lp ℝ 2 (volume.restrict A_set)))
    {F w : Euclid3 → Vec3C} {Dw : Euclid3 → Mat3C} {D2w : Euclid3 → Hess3C}
    {pi : Euclid3 → ℂ} {Dpi : Euclid3 → Vec3C}
    (hs : IsDirichletStokesResolventOn ΩR_set 2 0 F w Dw D2w pi Dpi)
    (hF : MemLp F 2 (volume.restrict ΩR_set))
    (hDw : MemLp Dw 2 (volume.restrict ΩR_set))
    (hDpi : MemLp Dpi 2 (volume.restrict ΩR_set)) :
    let A : Opens Euclid3 := ⟨A_set, hA_open⟩
    let ΩR : Opens Euclid3 := ⟨ΩR_set, hΩR_open⟩
    let μR := volume.restrict ΩR_set
    ∃ (fRe fIm : Fin 3 → Lp ℝ 2 μR) (uRe uIm : Fin 3 → W1p volume ΩR 2)
      (pRe pIm : Lp ℝ 2 μR) (cRe cIm : ℝ),
      (∀ j : Fin 3, uRe j ∈ w1p0Submodule volume ΩR 2 ∧
        uIm j ∈ w1p0Submodule volume ΩR 2) ∧
      (∀ j : Fin 3, (fRe j : Euclid3 → ℝ) =ᵐ[μR] (fun x ↦ (F x j).re) ∧
        (fIm j : Euclid3 → ℝ) =ᵐ[μR] (fun x ↦ (F x j).im)) ∧
      (∀ j : Fin 3, (W1p.value (uRe j) : Euclid3 → ℝ) =ᵐ[μR] (fun x ↦ (w x j).re) ∧
        (W1p.value (uIm j) : Euclid3 → ℝ) =ᵐ[μR] (fun x ↦ (w x j).im) ∧
        (W1p.gradient (uRe j) : Euclid3 → Euclid3) =ᵐ[μR]
          (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dw x (j, k)).re) ∧
        (W1p.gradient (uIm j) : Euclid3 → Euclid3) =ᵐ[μR]
          (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dw x (j, k)).im)) ∧
      ((pRe : Euclid3 → ℝ) =ᵐ[μR] (fun x ↦ (pi x).re - cRe) ∧
        (pIm : Euclid3 → ℝ) =ᵐ[μR] (fun x ↦ (pi x).im - cIm)) ∧
      IsWeakStokesOn ΩR fRe 0 uRe pRe ∧ IsWeakStokesOn ΩR fIm 0 uIm pIm ∧
      ‖Wkp.restrictL (U := A) (Omega := ΩR) hAΩR 0 pRe‖ ≤
        (3 * ‖B_A‖ + 1) * (lpNorm F 2 μR + lpNorm Dw 2 μR) ∧
      ‖Wkp.restrictL (U := A) (Omega := ΩR) hAΩR 0 pIm‖ ≤
        (3 * ‖B_A‖ + 1) * (lpNorm F 2 μR + lpNorm Dw 2 μR) ∧
      lpNorm (fun x ↦ pi x - ((cRe : ℂ) + Complex.I * (cIm : ℂ))) 2 (volume.restrict A_set) ≤
        2 * (3 * ‖B_A‖ + 1) * (lpNorm F 2 μR + lpNorm Dw 2 μR) := by
  intro A ΩR μR
  have hpi_mem : MemLp pi 2 μR := by
    let gRe : Euclid3 → Euclid3 := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dpi x k).re
    let gIm : Euclid3 → Euclid3 := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dpi x k).im
    let LRe : Euclid3 → Euclid3 →L[ℝ] ℝ := fun x ↦ innerSL ℝ (gRe x)
    let LIm : Euclid3 → Euclid3 →L[ℝ] ℝ := fun x ↦ innerSL ℝ (gIm x)
    have hLRe_mem : MemLp LRe 2 μR := by
      have hc : Continuous (fun v : Vec3C ↦
          innerSL ℝ (WithLp.toLp 2 fun k : Fin 3 ↦ (v k).re)) :=
        (innerSL ℝ : Euclid3 →L[ℝ] (Euclid3 →L[ℝ] ℝ)).continuous.comp
          ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
            Complex.continuous_re.comp (PiLp.continuous_apply 2 _ k)))
      refine hDpi.norm.mono' (hc.comp_aestronglyMeasurable hDpi.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      dsimp only [LRe, gRe]
      rw [innerSL_apply_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      simp only [Real.norm_eq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_re_le_norm _)
    have hLIm_mem : MemLp LIm 2 μR := by
      have hc : Continuous (fun v : Vec3C ↦
          innerSL ℝ (WithLp.toLp 2 fun k : Fin 3 ↦ (v k).im)) :=
        (innerSL ℝ : Euclid3 →L[ℝ] (Euclid3 →L[ℝ] ℝ)).continuous.comp
          ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
            Complex.continuous_im.comp (PiLp.continuous_apply 2 _ k)))
      refine hDpi.norm.mono' (hc.comp_aestronglyMeasurable hDpi.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      dsimp only [LIm, gIm]
      rw [innerSL_apply_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      simp only [Real.norm_eq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_im_le_norm _)
    have hΩR_lip : IsBoundedLipschitzDomain (ΩR : Set Euclid3) :=
      isBoundedLipschitzDomain_iff.2 ⟨hΩR_bdd, r_R, M_R, hΩR_ck.hasLipschitzBoundary⟩
    exact PaperLib.Analysis.memLp_complex_of_hasWeakFDerivOn_of_isBoundedLipschitzDomain
      hΩR_lip one_le_two ENNReal.ofNat_ne_top (hs.2.2.2 0).1.1 (hs.2.2.2 0).2.1
      (hasWeakFDerivOn_of_hasMultiIndexWeakDeriv₁ fun k ↦ (hs.2.2.2 k).1)
      (hasWeakFDerivOn_of_hasMultiIndexWeakDeriv₁ fun k ↦ (hs.2.2.2 k).2)
      hLRe_mem hLIm_mem
  refine (exists_w1p0_of_hasZeroDirichletTraceOn hΩR_open hΩR_bdd hs.2.1).elim
    fun u0Re h0 ↦ h0.elim fun u0Im hu0 ↦ ?_
  let uRe : Fin 3 → W1p volume ΩR 2 := fun j ↦ (u0Re j : W1p volume ΩR 2)
  let uIm : Fin 3 → W1p volume ΩR 2 := fun j ↦ (u0Im j : W1p volume ΩR 2)
  have hfRe_m : ∀ j : Fin 3, MemLp (fun x ↦ (F x j).re) 2 μR := fun j ↦
    Complex.reCLM.comp_memLp' ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).comp_memLp' hF)
  have hfIm_m : ∀ j : Fin 3, MemLp (fun x ↦ (F x j).im) 2 μR := fun j ↦
    Complex.imCLM.comp_memLp' ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).comp_memLp' hF)
  let fRe : Fin 3 → Lp ℝ 2 μR := fun j ↦ (hfRe_m j).toLp _
  let fIm : Fin 3 → Lp ℝ 2 μR := fun j ↦ (hfIm_m j).toLp _
  have hp0Re_m : MemLp (fun x ↦ (pi x).re) 2 μR := Complex.reCLM.comp_memLp' hpi_mem
  have hp0Im_m : MemLp (fun x ↦ (pi x).im) 2 μR := Complex.imCLM.comp_memLp' hpi_mem
  let p0Re : Lp ℝ 2 μR := hp0Re_m.toLp _
  let p0Im : Lp ℝ 2 μR := hp0Im_m.toLp _
  have hf_ae : ∀ j : Fin 3, (fRe j : Euclid3 → ℝ) =ᵐ[μR] (fun x ↦ (F x j).re) ∧
      (fIm j : Euclid3 → ℝ) =ᵐ[μR] (fun x ↦ (F x j).im) :=
    fun j ↦ ⟨(hfRe_m j).coeFn_toLp, (hfIm_m j).coeFn_toLp⟩
  have hu_ae : ∀ j : Fin 3, (W1p.value (uRe j) : Euclid3 → ℝ) =ᵐ[μR] (fun x ↦ (w x j).re) ∧
      (W1p.value (uIm j) : Euclid3 → ℝ) =ᵐ[μR] (fun x ↦ (w x j).im) ∧
      (W1p.gradient (uRe j) : Euclid3 → Euclid3) =ᵐ[μR]
        (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dw x (j, k)).re) ∧
      (W1p.gradient (uIm j) : Euclid3 → Euclid3) =ᵐ[μR]
        (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dw x (j, k)).im) := fun j ↦ hu0 j
  have hs0 := isWeakStokesOn_re_im_of_distributional_stokes (D := ΩR) hs.1 fRe fIm
    uRe uIm p0Re p0Im hf_ae (fun j ↦ ⟨(hu_ae j).1, (hu_ae j).2.1⟩)
    ⟨hp0Re_m.coeFn_toLp, hp0Im_m.coeFn_toLp⟩
  have hAΩR' : A ≤ ΩR := hAΩR
  refine ((hs0.1.restrict hAΩR').exists_sub_avg_pressure_bound hA_bdd hB_A).elim fun pARe hARe ↦ ?_
  refine ((hs0.2.restrict hAΩR').exists_sub_avg_pressure_bound hA_bdd hB_A).elim fun pAIm hAIm ↦ ?_
  let cRe : ℝ := ⨍ y in A_set, (Wkp.restrictL hAΩR' 0 p0Re : Euclid3 → ℝ) y
  let cIm : ℝ := ⨍ y in A_set, (Wkp.restrictL hAΩR' 0 p0Im : Euclid3 → ℝ) y
  refine (hs0.1.sub_const_pressure hΩR_bdd cRe).elim fun pRe hRe ↦ ?_
  refine (hs0.2.sub_const_pressure hΩR_bdd cIm).elim fun pIm hIm ↦ ?_
  have hpRe_ae : (pRe : Euclid3 → ℝ) =ᵐ[μR] fun x ↦ (pi x).re - cRe := by
    filter_upwards [hRe.1, hp0Re_m.coeFn_toLp] with x h1 h2; rw [h1, h2]
  have hpIm_ae : (pIm : Euclid3 → ℝ) =ᵐ[μR] fun x ↦ (pi x).im - cIm := by
    filter_upwards [hIm.1, hp0Im_m.coeFn_toLp] with x h1 h2; rw [h1, h2]
  have hf_sum := sum_lp_norm_vec3C_re_im hF fRe fIm hf_ae
  have hgr_sum :=
    sum_grad_norm_mat3C_re_im (D := ΩR) hDw uRe uIm (fun j ↦ ⟨(hu_ae j).2.2.1, (hu_ae j).2.2.2⟩)
  have hbd_re := necas_annulus_comp_bound hAΩR' (norm_nonneg B_A)
    (necas_annulus_restrict_eq hAΩR' hRe.1 hARe.1) hARe.2.2 hgr_sum.1 hf_sum.1
  have hbd_im := necas_annulus_comp_bound hAΩR' (norm_nonneg B_A)
    (necas_annulus_restrict_eq hAΩR' hIm.1 hAIm.1) hAIm.2.2 hgr_sum.2 hf_sum.2
  have hbd_cplx : lpNorm (fun x ↦ pi x - ((cRe : ℂ) + Complex.I * (cIm : ℂ))) 2
        (volume.restrict A_set) ≤
      2 * (3 * ‖B_A‖ + 1) * (lpNorm F 2 μR + lpNorm Dw 2 μR) :=
    (lpNorm_sub_cplx_le_of_re_im hAΩR' hpRe_ae hpIm_ae).trans
      ((add_le_add hbd_re hbd_im).trans_eq (by dsimp only [μR, ΩR]; simp only [Opens.coe_mk]; ring))
  exact ⟨fRe, fIm, uRe, uIm, pRe, pIm, cRe, cIm, fun j ↦ ⟨(u0Re j).2, (u0Im j).2⟩, hf_ae, hu_ae,
    ⟨hpRe_ae, hpIm_ae⟩, hRe.2, hIm.2, hbd_re, hbd_im, hbd_cplx⟩

/-- **$R$-Uniform Nečas Annulus Pressure Bound**: for any fixed open annulus
$A = \{r_1 < \|x\| < r_2\} \Subset \Omega_{R_0+1}$, there exists $C_{\mathrm{nec}} > 0$
independent of $R \ge R_0 + 1$ such that every Dirichlet Stokes resolvent solution
$(w, Dw, D^2 w, \pi, D\pi)$ on $\Omega_R$ admits real/imaginary weak Stokes representatives
$(f_{\mathrm{Re}}, f_{\mathrm{Im}}, u_{\mathrm{Re}}, u_{\mathrm{Im}}, p_{\mathrm{Re}},
p_{\mathrm{Im}})$ shifted by the annular average $(c_{\mathrm{Re}}, c_{\mathrm{Im}})$ with
$\|p_{\mathrm{Re}}|_A\|_{L^2(A)}, \|p_{\mathrm{Im}}|_A\|_{L^2(A)} \le C_{\mathrm{nec}}
(\|F\|_{L^2(\Omega_R)} + \|Dw\|_{L^2(\Omega_R)})$. -/
theorem exists_necas_annulus_pressure_bound {Ω : Set Euclid3} {R₀ r₁ r₂ : ℝ}
    (hΩ : IsExteriorCkHolderDomain 3 0 Ω) (hR₀ : 0 < R₀) (hcompl : Ωᶜ ⊆ ball 0 R₀)
    (hr₁ : R₀ < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < R₀ + 1) :
    let A : Opens Euclid3 := ⟨sphericalShell 3 r₁ r₂, isOpen_sphericalShell 3 r₁ r₂⟩
    ∃ C_nec : ℝ, 0 < C_nec ∧
      ∀ {R : ℝ} (hR : R₀ + 1 ≤ R),
        let ΩR : Opens Euclid3 := ⟨truncatedDomain Ω R, isOpen_truncatedDomain hΩ.isOpen R⟩
        let μR := volume.restrict (ΩR : Set Euclid3)
        let hAΩR : A ≤ ΩR := sphericalShell_subset_truncatedDomain hcompl hr₁ (hr₂.le.trans hR)
        ∀ {F w : Euclid3 → Vec3C} {Dw : Euclid3 → Mat3C} {D2w : Euclid3 → Hess3C}
          {pi : Euclid3 → ℂ} {Dpi : Euclid3 → Vec3C},
          IsDirichletStokesResolventOn (ΩR : Set Euclid3) 2 0 F w Dw D2w pi Dpi →
          MemLp F 2 μR → MemLp Dw 2 μR → MemLp Dpi 2 μR →
          ∃ (fRe fIm : Fin 3 → Lp ℝ 2 μR) (uRe uIm : Fin 3 → W1p volume ΩR 2)
            (pRe pIm : Lp ℝ 2 μR) (cRe cIm : ℝ),
            (∀ j : Fin 3, uRe j ∈ w1p0Submodule volume ΩR 2 ∧
              uIm j ∈ w1p0Submodule volume ΩR 2) ∧
            (∀ j : Fin 3, (fRe j : Euclid3 → ℝ) =ᵐ[μR] (fun x ↦ (F x j).re) ∧
              (fIm j : Euclid3 → ℝ) =ᵐ[μR] (fun x ↦ (F x j).im)) ∧
            (∀ j : Fin 3, (W1p.value (uRe j) : Euclid3 → ℝ) =ᵐ[μR] (fun x ↦ (w x j).re) ∧
              (W1p.value (uIm j) : Euclid3 → ℝ) =ᵐ[μR] (fun x ↦ (w x j).im) ∧
              (W1p.gradient (uRe j) : Euclid3 → Euclid3) =ᵐ[μR]
                (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dw x (j, k)).re) ∧
              (W1p.gradient (uIm j) : Euclid3 → Euclid3) =ᵐ[μR]
                (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dw x (j, k)).im)) ∧
            ((pRe : Euclid3 → ℝ) =ᵐ[μR] (fun x ↦ (pi x).re - cRe) ∧
              (pIm : Euclid3 → ℝ) =ᵐ[μR] (fun x ↦ (pi x).im - cIm)) ∧
            IsWeakStokesOn ΩR fRe 0 uRe pRe ∧ IsWeakStokesOn ΩR fIm 0 uIm pIm ∧
            ‖Wkp.restrictL hAΩR 0 pRe‖ ≤ C_nec * (lpNorm F 2 μR + lpNorm Dw 2 μR) ∧
            ‖Wkp.restrictL hAΩR 0 pIm‖ ≤ C_nec * (lpNorm F 2 μR + lpNorm Dw 2 μR) ∧
            lpNorm (fun x ↦ pi x - ((cRe : ℂ) + Complex.I * (cIm : ℂ))) 2
                (volume.restrict (A : Set Euclid3)) ≤
              2 * C_nec * (lpNorm F 2 μR + lpNorm Dw 2 μR) := by
  intro A
  have hr₁_pos : 0 < r₁ := hR₀.trans hr₁
  have hA_lip : IsBoundedLipschitzDomain (sphericalShell 3 r₁ r₂) :=
    isBoundedLipschitzDomain_sphericalShell3 hr₁_pos hr₁₂
  have hA_conn : IsConnected (sphericalShell 3 r₁ r₂) :=
    isConnected_sphericalShell3₁ hr₁_pos.le hr₁₂
  have hA_bdd : Bornology.IsBounded (sphericalShell 3 r₁ r₂) :=
    (isBoundedLipschitzDomain_iff.mp hA_lip).1
  refine (exists_bogovskii_isBoundedLipschitzDomain hA_lip hA_conn).elim fun B_A hB_A ↦ ?_
  refine ⟨3 * ‖B_A‖ + 1, by positivity, fun {R} hR ↦ ?_⟩
  intro ΩR μR hAΩR F w Dw D2w pi Dpi hs hF hDw hDpi
  refine (exists_hasCkHolderBoundary_truncatedDomain hΩ hR₀ hcompl
    (by linarith : R₀ < R)).elim fun r_R h1 ↦ h1.elim fun M_R hΩR_ck ↦ ?_
  exact necas_annulus_pressure_bound_at_R hA_lip.isOpen (isOpen_truncatedDomain hΩ.isOpen R)
    hAΩR hA_bdd (isBounded_truncatedDomain Ω R) hΩR_ck hB_A hs hF hDw hDpi

/-! ### Section 3: Weak-Derivative Matching and Uniform Invading-Domain Stokes Coercivity -/

private lemma hasWeakGradScalarOn_mono {Ω₁ Ω₂ : Set Euclid3} (hsub : Ω₁ ⊆ Ω₂)
    {p : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C} (h : HasWeakGradScalarOn Ω₂ p Dp) :
    HasWeakGradScalarOn Ω₁ p Dp := fun k ↦ (h k).mono hsub

private lemma hasWeakGradScalarOn_congr_ae {Ω : Set Euclid3} {p₁ p₂ : Euclid3 → ℂ}
    {Dp₁ Dp₂ : Euclid3 → Vec3C} (h : HasWeakGradScalarOn Ω p₁ Dp₁)
    (hp : p₁ =ᵐ[volume.restrict Ω] p₂) (hDp : Dp₁ =ᵐ[volume.restrict Ω] Dp₂) :
    HasWeakGradScalarOn Ω p₂ Dp₂ := fun k ↦
  (h k).congr_ae hp (hDp.mono fun _ hx ↦ congrArg (fun v : Vec3C ↦ v k) hx)

private lemma hasWeakGradScalarOn_sub_const {Ω : Set Euclid3} {p : Euclid3 → ℂ}
    {Dp : Euclid3 → Vec3C} (h : HasWeakGradScalarOn Ω p Dp) (c : ℂ) :
    HasWeakGradScalarOn Ω (fun x ↦ p x - c) Dp := by
  intro k
  have hcr : HasMultiIndexWeakDeriv Ω (unitMultiIndex k) (fun _ ↦ c.re) (fun _ ↦ 0) := by
    have h0 := hasMultiIndexWeakDeriv_of_contDiff (Ω := Ω) (unitMultiIndex k)
      (contDiff_const (c := c.re))
    rw [multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_const] at h0
    exact h0
  have hci : HasMultiIndexWeakDeriv Ω (unitMultiIndex k) (fun _ ↦ c.im) (fun _ ↦ 0) := by
    have h0 := hasMultiIndexWeakDeriv_of_contDiff (Ω := Ω) (unitMultiIndex k)
      (contDiff_const (c := c.im))
    rw [multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_const] at h0
    exact h0
  have hc : HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k) (fun _ ↦ c) 0 := ⟨hcr, hci⟩
  exact ((h k).sub hc).congr_ae (Eventually.of_forall fun _ ↦ rfl)
    (Eventually.of_forall fun _ ↦ by simp)

private lemma hasWeakGradScalarOn_ae_eq {Ω : Set Euclid3} (hΩ : IsOpen Ω) {p : Euclid3 → ℂ}
    {Dp₁ Dp₂ : Euclid3 → Vec3C} (h₁ : HasWeakGradScalarOn Ω p Dp₁)
    (h₂ : HasWeakGradScalarOn Ω p Dp₂) : Dp₁ =ᵐ[volume.restrict Ω] Dp₂ :=
  (ae_all_iff.mpr fun k : Fin 3 ↦ (h₁ k).ae_eq hΩ (h₂ k)).mono fun _ hk ↦ by ext k; exact hk k

private lemma lpNorm_two_sq_eq_integral {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Euclid3} {f : Euclid3 → E} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hn : lpNorm f 2 μ = ‖hf.norm.toLp (fun x ↦ ‖f x‖)‖ := by
    rw [lpNorm, Lp.norm_def]
    congr 1
    exact (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) hf.aestronglyMeasurable
      (hf.norm.coeFn_toLp.mono fun x hx ↦ by
        rw [hx, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)])).symm
  rw [hn, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (hf.norm.coeFn_toLp.mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma lpNorm_two_le_add_of_subset_union {E : Type*} [NormedAddCommGroup E]
    {S U₁ U₂ : Set Euclid3} (hsub : S ⊆ U₁ ∪ U₂) (hU₁ : MeasurableSet U₁) (hU₂ : MeasurableSet U₂)
    {f : Euclid3 → E} (hfS : MemLp f 2 (volume.restrict S))
    (hf₁ : MemLp f 2 (volume.restrict U₁)) (hf₂ : MemLp f 2 (volume.restrict U₂)) :
    lpNorm f 2 (volume.restrict S) ≤
      lpNorm f 2 (volume.restrict U₁) + lpNorm f 2 (volume.restrict U₂) := by
  have h1 : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) U₁ volume := hf₁.norm.integrable_sq
  have h2 : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) U₂ volume := hf₂.norm.integrable_sq
  have h2' : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (U₂ \ U₁) volume := h2.mono_set sdiff_subset
  have hU : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (U₁ ∪ U₂) volume := integrableOn_union.mpr ⟨h1, h2⟩
  have hS_sq : ∫ x in S, ‖f x‖ ^ 2 ≤ (∫ x in U₁, ‖f x‖ ^ 2) + ∫ x in U₂, ‖f x‖ ^ 2 := by
    calc ∫ x in S, ‖f x‖ ^ 2
        ≤ ∫ x in U₁ ∪ U₂, ‖f x‖ ^ 2 :=
          setIntegral_mono_set hU (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall fun _ hx ↦ hsub hx)
      _ = ∫ x in U₁ ∪ (U₂ \ U₁), ‖f x‖ ^ 2 := by rw [union_sdiff_self]
      _ = (∫ x in U₁, ‖f x‖ ^ 2) + ∫ x in U₂ \ U₁, ‖f x‖ ^ 2 :=
          setIntegral_union disjoint_sdiff_self_right (hU₂.diff hU₁) h1 h2'
      _ ≤ (∫ x in U₁, ‖f x‖ ^ 2) + ∫ x in U₂, ‖f x‖ ^ 2 :=
          add_le_add le_rfl (setIntegral_mono_set h2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall fun _ hx ↦ hx.1))
  have hlS := lpNorm_two_sq_eq_integral hfS
  have hl1 := lpNorm_two_sq_eq_integral hf₁
  have hl2 := lpNorm_two_sq_eq_integral hf₂
  have hsq : lpNorm f 2 (volume.restrict S) ^ 2 ≤
      (lpNorm f 2 (volume.restrict U₁) + lpNorm f 2 (volume.restrict U₂)) ^ 2 := by
    nlinarith [hlS, hl1, hl2, hS_sq, lpNorm_nonneg (f := f) (p := 2) (μ := volume.restrict U₁),
      lpNorm_nonneg (f := f) (p := 2) (μ := volume.restrict U₂)]
  exact le_of_sq_le_sq hsq (add_nonneg lpNorm_nonneg lpNorm_nonneg)

private lemma lpNorm_piece_bound_of_wkp2 {ΩR V U : Opens Euclid3} (hUΩ : U ≤ ΩR) (hUV : U ≤ V)
    {w : Euclid3 → Vec3C} {Dw : Euclid3 → Mat3C} {D2w : Euclid3 → Hess3C}
    {pi : Euclid3 → ℂ} {Dpi : Euclid3 → Vec3C}
    (hhess : HasWeakSpatialHessVec (ΩR : Set Euclid3) w Dw D2w)
    (hgrad_pi : HasWeakGradScalarOn (ΩR : Set Euclid3) pi Dpi)
    {uVRe uVIm : Fin 3 → W1p volume V 2} {pVRe pVIm : Lp ℝ 2 (volume.restrict (V : Set Euclid3))}
    (WRe WIm : Fin 3 → Wkp volume V 2 2) (PRe PIm : W1p volume V 2)
    (hWRe : ∀ j : Fin 3, Wkp.lowerOrder 1 (WRe j) = uVRe j)
    (hWIm : ∀ j : Fin 3, Wkp.lowerOrder 1 (WIm j) = uVIm j)
    (hPRe : W1p.value PRe = pVRe) (hPIm : W1p.value PIm = pVIm)
    (cRe cIm : ℝ)
    (hu_eq : ∀ j : Fin 3,
      (W1p.value (uVRe j) : Euclid3 → ℝ) =ᵐ[volume.restrict (U : Set Euclid3)]
        (fun x ↦ (w x j).re) ∧
      (W1p.value (uVIm j) : Euclid3 → ℝ) =ᵐ[volume.restrict (U : Set Euclid3)]
        (fun x ↦ (w x j).im))
    (hp_eq : (pVRe : Euclid3 → ℝ) =ᵐ[volume.restrict (U : Set Euclid3)] (fun x ↦ (pi x).re - cRe) ∧
      (pVIm : Euclid3 → ℝ) =ᵐ[volume.restrict (U : Set Euclid3)] (fun x ↦ (pi x).im - cIm)) :
    lpNorm D2w 2 (volume.restrict (U : Set Euclid3)) ≤
      Real.sqrt 3 * (∑ j : Fin 3, (‖Wkp.iteratedGradient 1 (WRe j)‖ +
        ‖Wkp.iteratedGradient 1 (WIm j)‖)) ∧
    lpNorm Dpi 2 (volume.restrict (U : Set Euclid3)) ≤
      ‖W1p.gradient PRe‖ + ‖W1p.gradient PIm‖ := by
  let μV := volume.restrict (V : Set Euclid3)
  let μU := volume.restrict (U : Set Euclid3)
  let vV : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
    (W1p.value (uVRe j) x : ℂ) + Complex.I * (W1p.value (uVIm j) x : ℂ)
  let DvV : Euclid3 → Mat3C := fun x ↦ WithLp.toLp 2 fun jk : Fin 3 × Fin 3 ↦
    (W1p.gradient (uVRe jk.1) x jk.2 : ℂ) + Complex.I * (W1p.gradient (uVIm jk.1) x jk.2 : ℂ)
  let pV : Euclid3 → ℂ := fun x ↦ (pVRe x : ℂ) + Complex.I * (pVIm x : ℂ)
  obtain ⟨D2V, DpV, hhessV, hD2V_mem, hD2V_bd, hgradV, hDpV_mem, hDpV_bd⟩ :=
    exists_complex_hess_and_grad_of_real_wkp2 (v := vV) (Dv := DvV) (p := pV) WRe WIm PRe PIm
      (fun j ↦ ⟨by rw [Wkp.value_succ, Wkp.value_one, hWRe j]
                   exact Eventually.of_forall fun x ↦ by simp [vV],
                 by rw [Wkp.value_succ, Wkp.value_one, hWIm j]
                    exact Eventually.of_forall fun x ↦ by simp [vV]⟩)
      (fun j ↦ ⟨by rw [hWRe j]; exact Eventually.of_forall fun x ↦ by ext k; simp [DvV],
                 by rw [hWIm j]; exact Eventually.of_forall fun x ↦ by ext k; simp [DvV]⟩)
      ⟨by rw [hPRe]; exact Eventually.of_forall fun x ↦ by simp [pV],
       by rw [hPIm]; exact Eventually.of_forall fun x ↦ by simp [pV]⟩
  have hv_aeU : vV =ᵐ[μU] w := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hu_eq j).1, ae_all_iff.mpr fun j ↦ (hu_eq j).2] with
      x hre him
    ext j; apply Complex.ext <;> simp [vV, hre j, him j]
  have hDv_aeU : DvV =ᵐ[μU] Dw :=
    ((hhessV.1.mono hUV).congr_ae hv_aeU EventuallyEq.rfl).ae_eq U.isOpen (hhess.1.mono hUΩ)
  have hD2_aeU : D2V =ᵐ[μU] D2w :=
    (((hhessV.mono hUV).congr_ae hv_aeU hDv_aeU EventuallyEq.rfl).ae_eq U.isOpen
      (hhess.mono hUΩ)).2
  have hp_aeU : pV =ᵐ[μU] fun x ↦ pi x - ((cRe : ℂ) + Complex.I * (cIm : ℂ)) := by
    filter_upwards [hp_eq.1, hp_eq.2] with x hre him
    apply Complex.ext <;> simp [pV, hre, him]
  have hDp_aeU : DpV =ᵐ[μU] Dpi :=
    hasWeakGradScalarOn_ae_eq U.isOpen
      (hasWeakGradScalarOn_congr_ae (hasWeakGradScalarOn_mono hUV hgradV) hp_aeU EventuallyEq.rfl)
      (hasWeakGradScalarOn_sub_const (hasWeakGradScalarOn_mono hUΩ hgrad_pi) _)
  refine ⟨?_, ?_⟩
  · have hmono : lpNorm D2w 2 μU ≤ lpNorm D2V 2 μV := by
      rw [lpNorm, lpNorm, eLpNorm_congr_ae hD2_aeU.symm]
      exact ENNReal.toReal_mono hD2V_mem.eLpNorm_ne_top
        (eLpNorm_mono_measure _ (Measure.restrict_mono hUV le_rfl))
    exact hmono.trans hD2V_bd
  · have hmono : lpNorm Dpi 2 μU ≤ lpNorm DpV 2 μV := by
      rw [lpNorm, lpNorm, eLpNorm_congr_ae hDp_aeU.symm]
      exact ENNReal.toReal_mono hDpV_mem.eLpNorm_ne_top
        (eLpNorm_mono_measure _ (Measure.restrict_mono hUV le_rfl))
    exact hmono.trans hDpV_bd

private lemma ae_eq_of_indicator_mul_one {U ΩR V : Opens Euclid3} (hUΩ : U ≤ ΩR) (hUV : U ≤ V)
    {ψ : Euclid3 → ℝ} (hψ1 : ∀ x ∈ (U : Set Euclid3), ψ x = 1)
    {f g h : Euclid3 → ℝ}
    (hf : f =ᵐ[volume.restrict (V : Set Euclid3)]
      ((ΩR ⊓ V : Opens Euclid3) : Set Euclid3).indicator (fun x ↦ ψ x * g x))
    (hg : g =ᵐ[volume.restrict (ΩR : Set Euclid3)] h) :
    f =ᵐ[volume.restrict (U : Set Euclid3)] h := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hUV hf,
    ae_restrict_of_ae_restrict_of_subset hUΩ hg,
    ae_restrict_mem U.isOpen.measurableSet] with x h1 h2 hxU
  have hxW : x ∈ ((ΩR ⊓ V : Opens Euclid3) : Set Euclid3) := ⟨hUΩ hxU, hUV hxU⟩
  rw [h1, indicator_of_mem hxW, hψ1 x hxU, one_mul, h2]

private lemma combine_piece_wkp2_bound {U V : Opens Euclid3} {D2w : Euclid3 → Hess3C}
    {Dpi : Euclid3 → Vec3C} {WRe WIm : Fin 3 → Wkp volume V 2 2} {PRe PIm : W1p volume V 2}
    {B : ℝ}
    (hpiece : lpNorm D2w 2 (volume.restrict (U : Set Euclid3)) ≤
        Real.sqrt 3 * ∑ j : Fin 3,
          (‖Wkp.iteratedGradient 1 (WRe j)‖ + ‖Wkp.iteratedGradient 1 (WIm j)‖) ∧
      lpNorm Dpi 2 (volume.restrict (U : Set Euclid3)) ≤
        ‖W1p.gradient PRe‖ + ‖W1p.gradient PIm‖)
    (hWRe : ∀ j : Fin 3, ‖Wkp.iteratedGradient 1 (WRe j)‖ ≤ B)
    (hWIm : ∀ j : Fin 3, ‖Wkp.iteratedGradient 1 (WIm j)‖ ≤ B)
    (hPRe : ‖W1p.gradient PRe‖ ≤ B) (hPIm : ‖W1p.gradient PIm‖ ≤ B) :
    lpNorm D2w 2 (volume.restrict (U : Set Euclid3)) +
      lpNorm Dpi 2 (volume.restrict (U : Set Euclid3)) ≤ (6 * Real.sqrt 3 + 2) * B := by
  have hsumW : ∑ j : Fin 3,
      (‖Wkp.iteratedGradient 1 (WRe j)‖ + ‖Wkp.iteratedGradient 1 (WIm j)‖) ≤ 6 * B := by
    have h1 : ∀ j : Fin 3, ‖Wkp.iteratedGradient 1 (WRe j)‖ +
        ‖Wkp.iteratedGradient 1 (WIm j)‖ ≤ 2 * B := fun j ↦ by linarith [hWRe j, hWIm j]
    exact (Finset.sum_le_sum fun j _ ↦ h1 j).trans (by simp; ring_nf; rfl)
  have hD2 := hpiece.1.trans (mul_le_mul_of_nonneg_left hsumW (Real.sqrt_nonneg 3))
  linarith [hpiece.2]

private lemma outer_cutoff_props {A : Opens Euclid3} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hA : (A : Set Euclid3) = sphericalShell 3 (R₀ + 1 / 8) (R₀ + 15 / 16)) :
    ∃ (η : Euclid3 → ℝ) (C_η : ℝ), 0 < C_η ∧
      (∀ x : Euclid3, ‖x‖ ≤ R₀ + 1 / 4 → η x = 0) ∧
      (∀ x : Euclid3, R₀ + 1 / 2 ≤ ‖x‖ → η x = 1) ∧
      ∀ {U V : Opens Euclid3} (hAU : A ≤ U), A ≤ V →
        (V : Set Euclid3) ∩ tsupport η ⊆ (U : Set Euclid3) →
        (U : Set Euclid3) ∩ tsupport η ⊆ (V : Set Euclid3) →
        ∀ {f : Fin 3 → Lp ℝ 2 (volume.restrict (U : Set Euclid3))}
          {u : Fin 3 → W1p volume U 2} {p : Lp ℝ 2 (volume.restrict (U : Set Euclid3))},
          IsWeakStokesOn U f 0 u p → (∀ j : Fin 3, u j ∈ w1p0Submodule volume U 2) →
          ∃ (fV : Fin 3 → Lp ℝ 2 (volume.restrict (V : Set Euclid3))) (hV : W1p volume V 2)
            (uV : Fin 3 → W1p volume V 2) (pV : Lp ℝ 2 (volume.restrict (V : Set Euclid3))),
            IsWeakStokesOn V fV (W1p.value hV) uV pV ∧
            (∀ j : Fin 3, uV j ∈ w1p0Submodule volume V 2) ∧
            (∀ j : Fin 3, (W1p.value (uV j) : Euclid3 → ℝ) =ᵐ[volume.restrict (V : Set Euclid3)]
              ((U ⊓ V : Opens Euclid3) : Set Euclid3).indicator
                (fun x ↦ η x * (W1p.value (u j) : Euclid3 → ℝ) x)) ∧
            ((pV : Euclid3 → ℝ) =ᵐ[volume.restrict (V : Set Euclid3)]
              ((U ⊓ V : Opens Euclid3) : Set Euclid3).indicator
                (fun x ↦ η x * (p : Euclid3 → ℝ) x)) ∧
            ∑ l : Fin 3, ‖fV l‖ + ‖W1p.gradient hV‖ + ‖W1p.value hV‖ +
              ∑ l : Fin 3, ‖W1p.gradient (uV l)‖ ≤
              C_η * (∑ l : Fin 3, ‖f l‖ + ∑ l : Fin 3, ‖W1p.gradient (u l)‖ +
                ∑ l : Fin 3, ‖W1p.value (W1p.restrictL hAU (u l))‖ +
                ‖Wkp.restrictL hAU 0 p‖) := by
  obtain ⟨χ₂, hχ₂_cd, hχ₂_cs, _, hχ₂_01, hχ₂_one, hχ₂_zero, _⟩ :=
    exists_radial_smooth_cutoff (r₁ := R₀ + 1 / 4) (r₂ := R₀ + 1 / 2)
      (by linarith) (by linarith)
  obtain ⟨N₀₂, hN₀₂, _, hgχ₂N⟩ :=
    (hχ₂_cd.of_le (by simp)).exists_abs_le_and_norm_gradient_le hχ₂_cs
  let η : Euclid3 → ℝ := fun x ↦ 1 - χ₂ x
  have hη_cd : ContDiff ℝ ∞ η := contDiff_const.sub hχ₂_cd
  have hgη_eq : ∇ η = -(∇ χ₂) := by
    ext x
    have h1 : fderiv ℝ η x = -(fderiv ℝ χ₂ x) := by
      have hsub : HasFDerivAt η (0 - fderiv ℝ χ₂ x) x :=
        (hasFDerivAt_const (1 : ℝ) x).sub (hχ₂_cd.differentiable (by simp) x).hasFDerivAt
      simpa only [zero_sub] using hsub.fderiv
    simp [gradient, h1]
  have hη_N : ∀ x, |η x| ≤ N₀₂ + 1 := fun x ↦ by
    dsimp only [η]; rw [abs_of_nonneg (by linarith [(hχ₂_01 x).2])]; linarith [(hχ₂_01 x).1, hN₀₂]
  have hgη_N : ∀ x, ‖∇ η x‖ ≤ N₀₂ + 1 := fun x ↦ by
    rw [hgη_eq, Pi.neg_apply, norm_neg]; linarith [hgχ₂N x]
  have hgη_cs : HasCompactSupport (∇ η) := by
    rw [hgη_eq]; exact (HasCompactSupport.gradient hχ₂_cs).neg
  have hgη_sub : tsupport (∇ η) ⊆ (A : Set Euclid3) := by
    rw [hA, hgη_eq, tsupport_neg]
    exact tsupport_grad_radial_cutoff_subset (by linarith) (by linarith) hχ₂_one hχ₂_zero
  obtain ⟨C_η, hC_η, htr₂⟩ :=
    exists_transfer_weakStokes (A := A) hη_cd (by linarith) hη_N hgη_N hgη_cs hgη_sub
  refine ⟨η, C_η, hC_η, fun x hx ↦ ?_, fun x hx ↦ ?_, htr₂⟩
  · dsimp only [η]; rw [hχ₂_one x hx, sub_self]
  · dsimp only [η]; rw [hχ₂_zero x hx, sub_zero]

private lemma stokes_piece_transfer_bound {A ΩR V U : Opens Euclid3}
    (hAΩ : A ≤ ΩR) (hUΩ : U ≤ ΩR) (hUV : U ≤ V)
    {ψ : Euclid3 → ℝ} (hUψ : ∀ x ∈ (U : Set Euclid3), ψ x = 1)
    {C_tr C_gl s m E_in : ℝ} (hC_tr : 0 ≤ C_tr) (hC_gl : 0 ≤ C_gl)
    (hm_pos : 0 ≤ m) (h1m : 1 ≤ m) (hsm : s ≤ m)
    {w : Euclid3 → Vec3C} {Dw : Euclid3 → Mat3C} {D2w : Euclid3 → Hess3C}
    {pi : Euclid3 → ℂ} {Dpi : Euclid3 → Vec3C}
    (hhess : HasWeakSpatialHessVec (ΩR : Set Euclid3) w Dw D2w)
    (hgrad_pi : HasWeakGradScalarOn (ΩR : Set Euclid3) pi Dpi)
    {fRe fIm : Fin 3 → Lp ℝ 2 (volume.restrict (ΩR : Set Euclid3))}
    {uRe uIm : Fin 3 → W1p volume ΩR 2}
    {pRe pIm : Lp ℝ 2 (volume.restrict (ΩR : Set Euclid3))} {cRe cIm : ℝ}
    (hu0 : ∀ j : Fin 3, uRe j ∈ w1p0Submodule volume ΩR 2 ∧ uIm j ∈ w1p0Submodule volume ΩR 2)
    (hu_ae : ∀ j : Fin 3,
      (W1p.value (uRe j) : Euclid3 → ℝ) =ᵐ[volume.restrict (ΩR : Set Euclid3)]
        (fun x ↦ (w x j).re) ∧
      (W1p.value (uIm j) : Euclid3 → ℝ) =ᵐ[volume.restrict (ΩR : Set Euclid3)]
        (fun x ↦ (w x j).im))
    (hp_ae : (pRe : Euclid3 → ℝ) =ᵐ[volume.restrict (ΩR : Set Euclid3)] (fun x ↦ (pi x).re - cRe) ∧
      (pIm : Euclid3 → ℝ) =ᵐ[volume.restrict (ΩR : Set Euclid3)] (fun x ↦ (pi x).im - cIm))
    (hsRe : IsWeakStokesOn ΩR fRe 0 uRe pRe) (hsIm : IsWeakStokesOn ΩR fIm 0 uIm pIm)
    (hE_re : ∑ l : Fin 3, ‖fRe l‖ + ∑ l : Fin 3, ‖W1p.gradient (uRe l)‖ +
      ∑ l : Fin 3, ‖W1p.value (W1p.restrictL hAΩ (uRe l))‖ + ‖Wkp.restrictL hAΩ 0 pRe‖ ≤ E_in)
    (hE_im : ∑ l : Fin 3, ‖fIm l‖ + ∑ l : Fin 3, ‖W1p.gradient (uIm l)‖ +
      ∑ l : Fin 3, ‖W1p.value (W1p.restrictL hAΩ (uIm l))‖ + ‖Wkp.restrictL hAΩ 0 pIm‖ ≤ E_in)
    (htr : ∀ {f : Fin 3 → Lp ℝ 2 (volume.restrict (ΩR : Set Euclid3))}
      {u : Fin 3 → W1p volume ΩR 2} {p : Lp ℝ 2 (volume.restrict (ΩR : Set Euclid3))},
      IsWeakStokesOn ΩR f 0 u p → (∀ j : Fin 3, u j ∈ w1p0Submodule volume ΩR 2) →
      ∃ (fV : Fin 3 → Lp ℝ 2 (volume.restrict (V : Set Euclid3))) (hV : W1p volume V 2)
        (uV : Fin 3 → W1p volume V 2) (pV : Lp ℝ 2 (volume.restrict (V : Set Euclid3))),
        IsWeakStokesOn V fV (W1p.value hV) uV pV ∧
        (∀ j : Fin 3, uV j ∈ w1p0Submodule volume V 2) ∧
        (∀ j : Fin 3, (W1p.value (uV j) : Euclid3 → ℝ) =ᵐ[volume.restrict (V : Set Euclid3)]
          ((ΩR ⊓ V : Opens Euclid3) : Set Euclid3).indicator
            (fun x ↦ ψ x * (W1p.value (u j) : Euclid3 → ℝ) x)) ∧
        ((pV : Euclid3 → ℝ) =ᵐ[volume.restrict (V : Set Euclid3)]
          ((ΩR ⊓ V : Opens Euclid3) : Set Euclid3).indicator
            (fun x ↦ ψ x * (p : Euclid3 → ℝ) x)) ∧
        ∑ l : Fin 3, ‖fV l‖ + ‖W1p.gradient hV‖ + ‖W1p.value hV‖ +
          ∑ l : Fin 3, ‖W1p.gradient (uV l)‖ ≤
          C_tr * (∑ l : Fin 3, ‖f l‖ + ∑ l : Fin 3, ‖W1p.gradient (u l)‖ +
            ∑ l : Fin 3, ‖W1p.value (W1p.restrictL hAΩ (u l))‖ + ‖Wkp.restrictL hAΩ 0 p‖))
    (hglob : ∀ {f : Fin 3 → Lp ℝ 2 (volume.restrict (V : Set Euclid3))} {h : W1p volume V 2}
      {u : Fin 3 → W1p volume V 2} {p : Lp ℝ 2 (volume.restrict (V : Set Euclid3))},
      IsWeakStokesOn V f (W1p.value h) u p → (∀ j : Fin 3, u j ∈ w1p0Submodule volume V 2) →
      (∀ j : Fin 3, ∃ W : Wkp volume V 2 2, Wkp.lowerOrder 1 W = u j ∧
        ‖Wkp.iteratedGradient 1 W‖ ≤
          C_gl * (∑ l : Fin 3, ‖f l‖ + ‖W1p.gradient h‖ + s * ‖W1p.value h‖ +
            s * ∑ l : Fin 3, ‖W1p.gradient (u l)‖)) ∧
      ∃ P : W1p volume V 2, W1p.value P = p ∧
        ‖W1p.gradient P‖ ≤
          C_gl * (∑ l : Fin 3, ‖f l‖ + ‖W1p.gradient h‖ + s * ‖W1p.value h‖ +
            s * ∑ l : Fin 3, ‖W1p.gradient (u l)‖)) :
    lpNorm D2w 2 (volume.restrict (U : Set Euclid3)) +
      lpNorm Dpi 2 (volume.restrict (U : Set Euclid3)) ≤
      (6 * Real.sqrt 3 + 2) * C_gl * m * C_tr * E_in := by
  obtain ⟨fVRe, hVRe, uVRe, pVRe, hsVRe, huVRe0, huVRe_ae, hpVRe_ae, hbdRe⟩ :=
    htr hsRe (fun j ↦ (hu0 j).1)
  obtain ⟨fVIm, hVIm, uVIm, pVIm, hsVIm, huVIm0, huVIm_ae, hpVIm_ae, hbdIm⟩ :=
    htr hsIm (fun j ↦ (hu0 j).2)
  obtain ⟨hWRe_ex, PRe, hPRe_v, hPRe_g⟩ := hglob hsVRe huVRe0
  obtain ⟨hWIm_ex, PIm, hPIm_v, hPIm_g⟩ := hglob hsVIm huVIm0
  choose WRe hWRe_lo hWRe_n using hWRe_ex
  choose WIm hWIm_lo hWIm_n using hWIm_ex
  have hpiece := lpNorm_piece_bound_of_wkp2 hUΩ hUV hhess hgrad_pi WRe WIm PRe PIm
    hWRe_lo hWIm_lo hPRe_v hPIm_v cRe cIm
    (fun j ↦ ⟨ae_eq_of_indicator_mul_one hUΩ hUV hUψ (huVRe_ae j) (hu_ae j).1,
      ae_eq_of_indicator_mul_one hUΩ hUV hUψ (huVIm_ae j) (hu_ae j).2⟩)
    ⟨ae_eq_of_indicator_mul_one hUΩ hUV hUψ hpVRe_ae hp_ae.1,
      ae_eq_of_indicator_mul_one hUΩ hUV hUψ hpVIm_ae hp_ae.2⟩
  let B : ℝ := C_gl * m * C_tr * E_in
  have hscale : ∀ (a b c d : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      a + b + c + d ≤ C_tr * E_in → C_gl * (a + b + s * c + s * d) ≤ B :=
    fun a b c d ha hb hc hd hsum ↦ by
      have ha' : a ≤ m * a := by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1m ha
      have hb' : b ≤ m * b := by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1m hb
      have hc' : s * c ≤ m * c := mul_le_mul_of_nonneg_right hsm hc
      have hd' : s * d ≤ m * d := mul_le_mul_of_nonneg_right hsm hd
      have h1 : a + b + s * c + s * d ≤ m * (a + b + c + d) := by linarith
      exact (mul_le_mul_of_nonneg_left
        (h1.trans (mul_le_mul_of_nonneg_left hsum hm_pos)) hC_gl).trans_eq
        (by dsimp only [B]; ring)
  have hRe_rhs : C_gl * (∑ l : Fin 3, ‖fVRe l‖ + ‖W1p.gradient hVRe‖ +
      s * ‖W1p.value hVRe‖ + s * ∑ l : Fin 3, ‖W1p.gradient (uVRe l)‖) ≤ B :=
    hscale _ _ _ _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (hbdRe.trans (mul_le_mul_of_nonneg_left hE_re hC_tr))
  have hIm_rhs : C_gl * (∑ l : Fin 3, ‖fVIm l‖ + ‖W1p.gradient hVIm‖ +
      s * ‖W1p.value hVIm‖ + s * ∑ l : Fin 3, ‖W1p.gradient (uVIm l)‖) ≤ B :=
    hscale _ _ _ _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (hbdIm.trans (mul_le_mul_of_nonneg_left hE_im hC_tr))
  exact (combine_piece_wkp2_bound hpiece (fun j ↦ (hWRe_n j).trans hRe_rhs)
    (fun j ↦ (hWIm_n j).trans hIm_rhs) (hPRe_g.trans hRe_rhs)
    (hPIm_g.trans hIm_rhs)).trans_eq (by dsimp only [B]; ring)

/-- **$R$-Uniform Invading-Domain Stokes Coercivity** (Part 2 of
`heywood_invading_domain_stokes_coercivity`): for any exterior $C^{3,0}$ domain $\Omega \subset
\mathbb{R}^3$ with $\Omega^c \subseteq B(0, R_0)$, there exists $C_H > 0$ independent of
$R \ge R_0 + 1$ such that every Dirichlet Stokes resolvent solution on $\Omega_R$ satisfies
$\|D^2 w\|_{L^2(\Omega_R)} + \|D\pi\|_{L^2(\Omega_R)} \le C_H (\|F\|_{L^2(\Omega_R)} +
\|Dw\|_{L^2(\Omega_R)})$. -/
theorem exists_uniform_stokes_coercivity {Ω : Set Euclid3} {R₀ : ℝ}
    (hΩ : IsExteriorCkHolderDomain 3 0 Ω) (hR₀ : 0 < R₀) (hcompl : Ωᶜ ⊆ ball 0 R₀) :
    ∃ C_H : ℝ, 0 < C_H ∧
      ∀ (R : ℝ) (F w : Euclid3 → Vec3C) (Dw : Euclid3 → Mat3C) (D2w : Euclid3 → Hess3C)
        (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
        R₀ + 1 ≤ R →
        let ΩR := truncatedDomain Ω R
        let μR := volume.restrict ΩR
        IsDirichletStokesResolventOn ΩR 2 0 F w Dw D2w pi Dpi →
        MemLp F 2 μR → MemLp Dw 2 μR → MemLp D2w 2 μR → MemLp Dpi 2 μR →
        lpNorm D2w 2 μR + lpNorm Dpi 2 μR ≤ C_H * (lpNorm F 2 μR + lpNorm Dw 2 μR) := by
  let A : Opens Euclid3 :=
    ⟨sphericalShell 3 (R₀ + 1 / 8) (R₀ + 15 / 16), isOpen_sphericalShell 3 _ _⟩
  have hA_bdd : Bornology.IsBounded (A : Set Euclid3) :=
    (isBoundedLipschitzDomain_iff.mp
      (isBoundedLipschitzDomain_sphericalShell3 (by linarith) (by linarith))).1
  let D₁ : Opens Euclid3 := ⟨truncatedDomain Ω (R₀ + 1), isOpen_truncatedDomain hΩ.isOpen (R₀ + 1)⟩
  obtain ⟨r₁_ck, M₁_ck, hD₁_ck⟩ :=
    exists_hasCkHolderBoundary_truncatedDomain hΩ hR₀ hcompl (by linarith : R₀ < R₀ + 1)
  obtain ⟨C_D₁, hC_D₁, hglob_D₁⟩ :=
    exists_global_stokes_h2_of_hasCkHolderBoundary (D := D₁)
      (isBounded_truncatedDomain Ω (R₀ + 1)) hD₁_ck
  obtain ⟨C_ball, hC_ball, hglob_ball⟩ := exists_scale_invariant_stokes_h2_ball
  obtain ⟨C_nec, hC_nec, hnec⟩ := exists_necas_annulus_pressure_bound hΩ hR₀ hcompl
    (r₁ := R₀ + 1 / 8) (r₂ := R₀ + 15 / 16) (by linarith) (by linarith) (by linarith)
  obtain ⟨χ₁, hχ₁_cd, hχ₁_cs, hχ₁_ts, _, hχ₁_one, hχ₁_zero, _⟩ :=
    exists_radial_smooth_cutoff (r₁ := R₀ + 3 / 4) (r₂ := R₀ + 7 / 8)
      (by linarith) (by linarith)
  obtain ⟨N₀₁, hN₀₁, hχ₁N, hgχ₁N⟩ :=
    (hχ₁_cd.of_le (by simp)).exists_abs_le_and_norm_gradient_le hχ₁_cs
  obtain ⟨C_ψ₁, hC_ψ₁, htr₁⟩ := exists_transfer_weakStokes (A := A) hχ₁_cd hN₀₁ hχ₁N hgχ₁N
    (HasCompactSupport.gradient hχ₁_cs)
    (tsupport_grad_radial_cutoff_subset (by linarith) (by linarith) hχ₁_one hχ₁_zero)
  obtain ⟨η, C_η, hC_η, hη_zero, hη_one, htr₂⟩ := outer_cutoff_props (A := A) hR₀ rfl
  let C_A : ℝ := (volume (A : Set Euclid3)).toReal ^ (1 / 3 : ℝ) * uniformSobolevConst
  have hC_A_nn : 0 ≤ C_A :=
    mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) uniformSobolevConst_pos.le
  let K_in : ℝ := 3 + 3 * C_A + C_nec
  have hK_in_pos : 0 < K_in := by dsimp only [K_in]; positivity
  let m₀ : ℝ := max 1 (R₀ + 1)⁻¹
  have h1_le_m : (1 : ℝ) ≤ m₀ := le_max_left _ _
  have hm_pos : 0 < m₀ := lt_of_lt_of_le one_pos h1_le_m
  let K_1 : ℝ := (6 * Real.sqrt 3 + 2) * C_D₁ * 1 * C_ψ₁ * K_in
  let K_2 : ℝ := (6 * Real.sqrt 3 + 2) * C_ball * m₀ * C_η * K_in
  have hK1_pos : 0 < K_1 := by dsimp only [K_1]; positivity
  have hK2_pos : 0 < K_2 := by dsimp only [K_2]; positivity
  refine ⟨K_1 + K_2 + 1, by positivity, fun R F w Dw D2w pi Dpi hR ↦ ?_⟩
  intro ΩR_set μR hs hF hDw hD2w hDpi
  let ΩR : Opens Euclid3 := ⟨ΩR_set, isOpen_truncatedDomain hΩ.isOpen R⟩
  let B_R : Opens Euclid3 := ⟨ball 0 R, isOpen_ball⟩
  have hΩR_bdd : Bornology.IsBounded (ΩR : Set Euclid3) := isBounded_truncatedDomain Ω R
  have hAΩR : A ≤ ΩR := sphericalShell_subset_truncatedDomain hcompl (by linarith) (by linarith)
  have hAD₁ : A ≤ D₁ := sphericalShell_subset_truncatedDomain hcompl (by linarith) (by linarith)
  have hABR : A ≤ B_R := fun x hx ↦ by
    change x ∈ sphericalShell 3 (R₀ + 1 / 8) (R₀ + 15 / 16) at hx
    rw [sphericalShell_def] at hx
    exact mem_ball_zero_iff.mpr (hx.2.trans_le (by linarith))
  obtain ⟨fRe, fIm, uRe, uIm, pRe, pIm, cRe, cIm, hu0, hf_ae, hu_ae, hp_ae, hsRe, hsIm,
    hpARe_bd, hpAIm_bd, _⟩ := hnec hR hs hF hDw hDpi
  have hwA_bd : lpNorm w 2 (volume.restrict (A : Set Euclid3)) ≤ C_A * lpNorm Dw 2 μR :=
    lpNorm_two_subset_le_of_hasZeroDirichletTraceOn hAΩR ΩR.isOpen hΩR_bdd hA_bdd hs.2.1 hDw
  obtain ⟨hfRe_s, hfIm_s⟩ := sum_lp_norm_vec3C_re_im hF fRe fIm hf_ae
  obtain ⟨hgRe_s, hgIm_s⟩ :=
    sum_grad_norm_mat3C_re_im (D := ΩR) hDw uRe uIm (fun j ↦ ⟨(hu_ae j).2.2.1, (hu_ae j).2.2.2⟩)
  have hwA_mem : MemLp w 2 (volume.restrict (A : Set Euclid3)) := by
    obtain ⟨hw6, _⟩ := memLp_six_and_lpNorm_le_of_hasZeroDirichletTraceOn ΩR.isOpen hΩR_bdd
      hs.2.1 hDw
    have h6eq : ENNReal.ofReal 6 = (6 : ℝ≥0∞) := by norm_num
    rw [h6eq] at hw6
    have hfin : IsFiniteMeasure (volume.restrict (A : Set Euclid3)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hA_bdd.measure_lt_top⟩
    exact (hw6.mono_measure (Measure.restrict_mono hAΩR le_rfl)).mono_exponent (by norm_num)
  have huA_re_im : (∑ l : Fin 3, ‖W1p.value (W1p.restrictL hAΩR (uRe l))‖) ≤
      3 * lpNorm w 2 (volume.restrict (A : Set Euclid3)) ∧
    (∑ l : Fin 3, ‖W1p.value (W1p.restrictL hAΩR (uIm l))‖) ≤
      3 * lpNorm w 2 (volume.restrict (A : Set Euclid3)) :=
    sum_lp_norm_vec3C_re_im hwA_mem (fun l ↦ W1p.value (W1p.restrictL hAΩR (uRe l)))
      (fun l ↦ W1p.value (W1p.restrictL hAΩR (uIm l))) fun l ↦
      ⟨(W1p.value_restrictL_ae hAΩR (uRe l)).trans
          (ae_restrict_of_ae_restrict_of_subset hAΩR (hu_ae l).1),
       (W1p.value_restrictL_ae hAΩR (uIm l)).trans
          (ae_restrict_of_ae_restrict_of_subset hAΩR (hu_ae l).2.1)⟩
  have hF_nn : 0 ≤ lpNorm F 2 μR := lpNorm_nonneg
  have hD_nn : 0 ≤ lpNorm Dw 2 μR := lpNorm_nonneg
  have h3CA_F : 0 ≤ 3 * C_A * lpNorm F 2 μR := by positivity
  have hE_re : ∑ l : Fin 3, ‖fRe l‖ + ∑ l : Fin 3, ‖W1p.gradient (uRe l)‖ +
      ∑ l : Fin 3, ‖W1p.value (W1p.restrictL hAΩR (uRe l))‖ + ‖Wkp.restrictL hAΩR 0 pRe‖ ≤
      K_in * (lpNorm F 2 μR + lpNorm Dw 2 μR) := by
    have h1 := huA_re_im.1.trans (mul_le_mul_of_nonneg_left hwA_bd (by norm_num))
    have hp1 : ‖Wkp.restrictL hAΩR 0 pRe‖ ≤ C_nec * (lpNorm F 2 μR + lpNorm Dw 2 μR) := hpARe_bd
    have hg1 : ∑ j : Fin 3, ‖W1p.gradient (uRe j)‖ ≤ 3 * lpNorm Dw 2 μR := hgRe_s
    dsimp only [K_in]; linarith
  have hE_im : ∑ l : Fin 3, ‖fIm l‖ + ∑ l : Fin 3, ‖W1p.gradient (uIm l)‖ +
      ∑ l : Fin 3, ‖W1p.value (W1p.restrictL hAΩR (uIm l))‖ + ‖Wkp.restrictL hAΩR 0 pIm‖ ≤
      K_in * (lpNorm F 2 μR + lpNorm Dw 2 μR) := by
    have h1 := huA_re_im.2.trans (mul_le_mul_of_nonneg_left hwA_bd (by norm_num))
    have hp1 : ‖Wkp.restrictL hAΩR 0 pIm‖ ≤ C_nec * (lpNorm F 2 μR + lpNorm Dw 2 μR) := hpAIm_bd
    have hg1 : ∑ j : Fin 3, ‖W1p.gradient (uIm j)‖ ≤ 3 * lpNorm Dw 2 μR := hgIm_s
    dsimp only [K_in]; linarith
  -- Piece 1: inner domain `D₁`, covering `U₁ = ΩR ∩ ball 0 (R₀ + 3 / 4)`
  have hD₁_χ₁ : (D₁ : Set Euclid3) ∩ tsupport χ₁ ⊆ (ΩR : Set Euclid3) :=
    fun _ hx ↦ truncatedDomain_mono Ω hR hx.1
  have hΩR_χ₁ : (ΩR : Set Euclid3) ∩ tsupport χ₁ ⊆ (D₁ : Set Euclid3) := fun x hx ↦
    mem_truncatedDomain.mpr ⟨(mem_truncatedDomain.mp hx.1).1,
      (mem_ball_zero_iff.mp (hχ₁_ts hx.2)).trans (by linarith)⟩
  let U₁ : Opens Euclid3 :=
    ⟨(ΩR : Set Euclid3) ∩ ball 0 (R₀ + 3 / 4), ΩR.isOpen.inter isOpen_ball⟩
  have hU₁Ω : U₁ ≤ ΩR := inter_subset_left
  have hU₁D₁ : U₁ ≤ D₁ := fun x hx ↦ mem_truncatedDomain.mpr
    ⟨(mem_truncatedDomain.mp hx.1).1, (mem_ball_zero_iff.mp hx.2).trans (by linarith)⟩
  have hpiece1_bd : lpNorm D2w 2 (volume.restrict (U₁ : Set Euclid3)) +
      lpNorm Dpi 2 (volume.restrict (U₁ : Set Euclid3)) ≤
      K_1 * (lpNorm F 2 μR + lpNorm Dw 2 μR) := by
    refine (stokes_piece_transfer_bound hAΩR hU₁Ω hU₁D₁
      (fun x hx ↦ hχ₁_one x (mem_ball_zero_iff.mp hx.2).le)
      hC_ψ₁.le hC_D₁.le zero_le_one le_rfl le_rfl hs.2.2.1 hs.2.2.2 hu0
      (fun j ↦ ⟨(hu_ae j).1, (hu_ae j).2.1⟩) hp_ae hsRe hsIm hE_re hE_im
      (fun hst h0 ↦ htr₁ hAΩR hAD₁ hD₁_χ₁ hΩR_χ₁ hst h0)
      (fun hst h0 ↦ by simpa only [one_mul] using hglob_D₁ hst h0)).trans_eq ?_
    dsimp only [K_1]; ring
  -- Piece 2: outer ball `B_R`, covering `U₂ = ball 0 R \ closedBall 0 (R₀ + 1 / 2)`
  have hBR_η : (B_R : Set Euclid3) ∩ tsupport η ⊆ (ΩR : Set Euclid3) := fun x hx ↦ by
    refine mem_truncatedDomain.mpr ⟨?_, mem_ball_zero_iff.mp hx.1⟩
    by_contra hnot
    have hlt : ‖x‖ < R₀ := mem_ball_zero_iff.mp (hcompl hnot)
    have hnx : x ∉ tsupport η := by
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [isOpen_ball.mem_nhds
        (show x ∈ ball (0 : Euclid3) (R₀ + 1 / 4) by rw [mem_ball_zero_iff]; linarith)] with y hy
      exact hη_zero y (mem_ball_zero_iff.mp hy).le
    exact hnx hx.2
  have hΩR_η : (ΩR : Set Euclid3) ∩ tsupport η ⊆ (B_R : Set Euclid3) := fun _ hx ↦
    mem_ball_zero_iff.mpr (mem_truncatedDomain.mp hx.1).2
  let U₂ : Opens Euclid3 :=
    ⟨ball 0 R \ closedBall 0 (R₀ + 1 / 2), isOpen_ball.sdiff isClosed_closedBall⟩
  have hU₂BR : U₂ ≤ B_R := sdiff_subset
  have hU₂Ω : U₂ ≤ ΩR := fun x hx ↦ by
    refine mem_truncatedDomain.mpr ⟨?_, mem_ball_zero_iff.mp hx.1⟩
    by_contra hnot
    exact hx.2 (mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp (hcompl hnot)]))
  have hU₂_η : ∀ x ∈ (U₂ : Set Euclid3), η x = 1 := fun x hx ↦
    hη_one x (lt_of_not_ge (fun h ↦ hx.2 (mem_closedBall_zero_iff.mpr h))).le
  have hRinv_le : R⁻¹ ≤ m₀ := (inv_anti₀ (by linarith) hR).trans (le_max_right _ _)
  have hpiece2_bd : lpNorm D2w 2 (volume.restrict (U₂ : Set Euclid3)) +
      lpNorm Dpi 2 (volume.restrict (U₂ : Set Euclid3)) ≤
      K_2 * (lpNorm F 2 μR + lpNorm Dw 2 μR) := by
    refine (stokes_piece_transfer_bound hAΩR hU₂Ω hU₂BR hU₂_η
      hC_η.le hC_ball.le hm_pos.le h1_le_m hRinv_le hs.2.2.1 hs.2.2.2 hu0
      (fun j ↦ ⟨(hu_ae j).1, (hu_ae j).2.1⟩) hp_ae hsRe hsIm hE_re hE_im
      (fun hst h0 ↦ htr₂ hAΩR hABR hBR_η hΩR_η hst h0)
      (fun hst h0 ↦ hglob_ball (by linarith) hst h0)).trans_eq ?_
    dsimp only [K_2]; ring
  -- Combine `U₁` and `U₂` covering `ΩR`
  have hcov : (ΩR : Set Euclid3) ⊆ (U₁ : Set Euclid3) ∪ (U₂ : Set Euclid3) := fun x hx ↦ by
    by_cases hlt : ‖x‖ < R₀ + 3 / 4
    · exact Or.inl ⟨hx, mem_ball_zero_iff.mpr hlt⟩
    · refine Or.inr ⟨mem_ball_zero_iff.mpr (mem_truncatedDomain.mp hx).2, fun hc ↦ hlt ?_⟩
      linarith [mem_closedBall_zero_iff.mp hc]
  have hD2_tot : lpNorm D2w 2 μR ≤ lpNorm D2w 2 (volume.restrict (U₁ : Set Euclid3)) +
      lpNorm D2w 2 (volume.restrict (U₂ : Set Euclid3)) :=
    lpNorm_two_le_add_of_subset_union hcov U₁.isOpen.measurableSet U₂.isOpen.measurableSet hD2w
      (hD2w.mono_measure (Measure.restrict_mono hU₁Ω le_rfl))
      (hD2w.mono_measure (Measure.restrict_mono hU₂Ω le_rfl))
  have hDp_tot : lpNorm Dpi 2 μR ≤ lpNorm Dpi 2 (volume.restrict (U₁ : Set Euclid3)) +
      lpNorm Dpi 2 (volume.restrict (U₂ : Set Euclid3)) :=
    lpNorm_two_le_add_of_subset_union hcov U₁.isOpen.measurableSet U₂.isOpen.measurableSet hDpi
      (hDpi.mono_measure (Measure.restrict_mono hU₁Ω le_rfl))
      (hDpi.mono_measure (Measure.restrict_mono hU₂Ω le_rfl))
  linarith [hD2_tot, hDp_tot, hpiece1_bd, hpiece2_bd, hF_nn, hD_nn]

end HeywoodStokesCoercivity

end TauCeti.PDE
