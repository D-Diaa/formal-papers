/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.NonlocalTransport.Defs

import PaperLib.Analysis.KineticTransport.NonlocalTransport.Characteristics
import PaperLib.Analysis.PDE.NonlocalTransport.CharacteristicPicard
import PaperLib.Analysis.PDE.NonlocalTransport.LiouvilleJacobian
import PaperLib.Analysis.PDE.NonlocalTransport.ParametricRegularity
import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Existence and Uniqueness for Nonlocal Parameter-Preserving One-Dimensional Transport Equations

Global-in-time existence, uniqueness, compact-support preservation, and nonnegativity preservation
for classical $C^1$ solutions of the parameter-preserving nonlocal conservation law
\[
  \partial_t f(t, \eta, r) + \partial_r \bigl(a[f](t, \eta, r)\, f(t, \eta, r)\bigr) = 0,
  \qquad f(0, \eta, r) = f_0(\eta, r)
\]
on $[0, \infty) \times P \times \mathbb{R}$, where $\eta \in P$ lies in a finite-dimensional real
normed space and $a[f](t, \eta, r) = \int_{P \times \mathbb{R}} \mathcal{K}(\eta, r, \eta', r')\,
f(t, \eta', r')\, d\eta'\, dr'$.

## Main definitions

* `PaperLib.KineticTransport.HasNonlocalTransportKernelHyp`: hypotheses `(i)–(iii)` on the
  interaction kernel $\mathcal{K}$ ($C^1$ regularity of $\mathcal{K}$ and $\partial_r \mathcal{K}$,
  plus uniform boundedness on compact parameter slices).

## Main results

* `PaperLib.KineticTransport.exists_unique_classicalNonlocalTransportOn`: existence and uniqueness
  of a classical $C^1$ solution on $[0, T]$ (for any $T > 0$) for compactly supported $C^1$ initial
  data.
* `PaperLib.KineticTransport.exists_unique_globalClassicalNonlocalTransport`: existence, uniqueness,
  and positivity preservation of the global classical $C^1$ solution on $[0, \infty)$.

## References

* R. M. Colombo, M. Herty, and M. Mercier, *Control of the continuity equation with a non local
  flow*, ESAIM: Control, Optimisation and Calculus of Variations 17 (2011), 353–379,
  DOI `10.1051/cocv/2010007`.
* G. Crippa and M. Lécureux-Mercier, *Existence and uniqueness of measure solutions for a system of
  continuity equations with non-local flow*, Nonlinear Differential Equations and Applications
  NoDEA 20 (2013), 523–537, DOI `10.1007/s00030-012-0164-3`.
* R. L. Dobrushin, *Vlasov equations*, Functional Analysis and Its Applications 13 (1979),
  115–123, DOI `10.1007/bf01077243`.
* C. Villani, *Topics in Optimal Transportation*, Graduate Studies in Mathematics 58, AMS (2003),
  DOI `10.1090/gsm/058`.
-/

public section

open Filter Function intervalIntegral KineticTransport MeasureTheory Metric Set Topology
open scoped ContDiff NNReal

namespace PaperLib.KineticTransport

section KernelHypotheses

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Hypotheses `(i)–(iii)` ensuring global classical well-posedness for the nonlocal
parameter-preserving 1D transport PDE $\partial_t f + \partial_r(a[f] f) = 0$:

* (i) $\mathcal{K}$ is $C^1$ jointly on $(P \times \mathbb{R}) \times (P \times \mathbb{R})$;
* (ii) $(p, q) \mapsto \partial_r \mathcal{K}(p, q)$ is $C^1$ jointly on
  $(P \times \mathbb{R}) \times (P \times \mathbb{R})$;
* (iii) $\mathcal{K}(\eta, r, \eta', r')$ is uniformly bounded when $\eta \in S_1$ and
  $\eta' \in S_2$ vary over compact subsets of $P$ and $r, r' \in \mathbb{R}$ are arbitrary. -/
@[expose] def HasNonlocalTransportKernelHyp (K : (P × ℝ) → (P × ℝ) → ℝ) : Prop :=
  ContDiff ℝ 1 (Function.uncurry K) ∧
  ContDiff ℝ 1 (fun q : (P × ℝ) × (P × ℝ) ↦ deriv (fun y : ℝ ↦ K (q.1.1, y) q.2) q.1.2) ∧
  ∀ S₁ S₂ : Set P, IsCompact S₁ → IsCompact S₂ →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ η ∈ S₁, ∀ η' ∈ S₂, ∀ r r' : ℝ, |K (η, r) (η', r')| ≤ B

/-- Definitional expansion of `PaperLib.KineticTransport.HasNonlocalTransportKernelHyp`. -/
theorem hasNonlocalTransportKernelHyp_def (K : (P × ℝ) → (P × ℝ) → ℝ) :
    HasNonlocalTransportKernelHyp K =
      (ContDiff ℝ 1 (Function.uncurry K) ∧
      ContDiff ℝ 1 (fun q : (P × ℝ) × (P × ℝ) ↦ deriv (fun y : ℝ ↦ K (q.1.1, y) q.2) q.1.2) ∧
      ∀ S₁ S₂ : Set P, IsCompact S₁ → IsCompact S₂ →
        ∃ B : ℝ, 0 ≤ B ∧ ∀ η ∈ S₁, ∀ η' ∈ S₂, ∀ r r' : ℝ, |K (η, r) (η', r')| ≤ B) := rfl

/-- Characterization of `PaperLib.KineticTransport.HasNonlocalTransportKernelHyp`. -/
theorem hasNonlocalTransportKernelHyp_iff {K : (P × ℝ) → (P × ℝ) → ℝ} :
    HasNonlocalTransportKernelHyp K ↔
      ContDiff ℝ 1 (Function.uncurry K) ∧
      ContDiff ℝ 1 (fun q : (P × ℝ) × (P × ℝ) ↦ deriv (fun y : ℝ ↦ K (q.1.1, y) q.2) q.1.2) ∧
      ∀ S₁ S₂ : Set P, IsCompact S₁ → IsCompact S₂ →
        ∃ B : ℝ, 0 ≤ B ∧ ∀ η ∈ S₁, ∀ η' ∈ S₂, ∀ r r' : ℝ, |K (η, r) (η', r')| ≤ B := Iff.rfl

end KernelHypotheses

section WellPosedness

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasureSpace P]

private lemma hasDerivAt_of_contDiff1_real {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (x : ℝ) :
    HasDerivAt g (deriv g x) x :=
  (hg.differentiable one_ne_zero x).hasDerivAt

/-- Differentiating a compactly supported kernel integral in the scalar spatial variable `r`. -/
private lemma hasDerivAt_kernel_integral_r [BorelSpace P]
    [IsFiniteMeasureOnCompacts (volume : Measure P)] {M : (P × ℝ) × (P × ℝ) → ℝ}
    (hM : ContDiff ℝ 1 M) {f₀ : P → ℝ → ℝ} (hf₀_cont : Continuous (Function.uncurry f₀))
    {K_P : Set P} (hK_P : IsCompact K_P) {R₀ : ℝ}
    (hf₀_supp : ∀ η r, ¬(η ∈ K_P ∧ |r| ≤ R₀) → f₀ η r = 0)
    {Ψ : P → ℝ → ℝ} (hΨ_cont : ContinuousOn (Function.uncurry Ψ) (K_P ×ˢ Icc (-R₀) R₀))
    (η : P) (r : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ∫ p : P × ℝ, M ((η, y), (p.1, Ψ p.1 p.2)) * f₀ p.1 p.2)
      (∫ p : P × ℝ, deriv (fun z : ℝ ↦ M ((η, z), (p.1, Ψ p.1 p.2))) r * f₀ p.1 p.2) r := by
  let S₀ : Set (P × ℝ) := K_P ×ˢ Icc (-R₀) R₀
  have hS₀_comp : IsCompact S₀ := hK_P.prod isCompact_Icc
  have hS₀_meas : MeasurableSet S₀ := hS₀_comp.measurableSet
  have : CompactSpace S₀ := isCompact_iff_compactSpace.mp hS₀_comp
  let μ₀ : Measure S₀ := (volume : Measure (P × ℝ)).comap Subtype.val
  have hf₀_int : Integrable (fun p : P × ℝ ↦ f₀ p.1 p.2) volume :=
    hf₀_cont.integrable_of_hasCompactSupport (HasCompactSupport.intro hS₀_comp fun p hp ↦
      hf₀_supp p.1 p.2 fun ⟨h1, h2⟩ ↦ hp ⟨h1, abs_le.mp h2⟩)
  let g : S₀ → ℝ := fun y ↦ f₀ y.1.1 y.1.2
  have hg_int : Integrable g μ₀ :=
    (integrableOn_iff_comap_subtypeVal hS₀_meas).mp hf₀_int.integrableOn
  have hΨ_sub : Continuous (fun y : S₀ ↦ Ψ y.1.1 y.1.2) :=
    continuousOn_iff_continuous_domRestrict.mp hΨ_cont
  let ι : S₀ → P × ℝ := fun y ↦ (y.1.1, Ψ y.1.1 y.1.2)
  have hι_cont : Continuous ι := (continuous_fst.comp continuous_subtype_val).prodMk hΨ_sub
  let M' : ℝ × (P × ℝ) → ℝ := fun w ↦ M ((η, w.1), w.2)
  have hM' : ContDiff ℝ 1 M' :=
    hM.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have hfd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hg_int hι_cont isOpen_univ
    hM'.contDiffOn (fun _ ↦ mem_univ _) (x₀ := r)
  have hsub (y : ℝ) :
      (∫ p : P × ℝ, M ((η, y), (p.1, Ψ p.1 p.2)) * f₀ p.1 p.2) =
        ∫ z : S₀, g z • M' (y, ι z) ∂μ₀ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S₀) fun p hp ↦ by
      rw [hf₀_supp p.1 p.2 fun ⟨h1, h2⟩ ↦ hp ⟨h1, abs_le.mp h2⟩, mul_zero]]
    rw [← integral_subtype hS₀_meas]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [g, M', ι]; rw [smul_eq_mul, mul_comm]
  have hd_sub :
      (∫ z : S₀, g z • fderiv ℝ (fun y : ℝ ↦ M' (y, ι z)) r ∂μ₀) 1 =
        ∫ p : P × ℝ, deriv (fun z : ℝ ↦ M ((η, z), (p.1, Ψ p.1 p.2))) r * f₀ p.1 p.2 := by
    have hL_cont : Continuous (fun z : S₀ ↦ fderiv ℝ (fun y : ℝ ↦ M' (y, ι z)) r) := by
      have hfd_eq (z : S₀) : fderiv ℝ (fun y : ℝ ↦ M' (y, ι z)) r =
          (fderiv ℝ M' (r, ι z)).comp (ContinuousLinearMap.inl ℝ ℝ (P × ℝ)) := by
        have h := ((hM'.differentiable one_ne_zero (r, ι z)).hasFDerivAt.comp r
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) r (ι z))).fderiv
        simpa only [Function.comp_def] using h
      rw [funext hfd_eq]
      exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × (P × ℝ)) ℝ).flip
        (ContinuousLinearMap.inl ℝ ℝ (P × ℝ))).continuous.comp
        ((hM'.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk hι_cont))
    obtain ⟨C_L, hCL⟩ := isCompact_univ.exists_bound_of_continuousOn hL_cont.continuousOn
    have hL_int : Integrable (fun z : S₀ ↦ g z • fderiv ℝ (fun y : ℝ ↦ M' (y, ι z)) r) μ₀ := by
      refine (hg_int.norm.const_mul (max C_L 0)).mono'
        (hg_int.aestronglyMeasurable.smul hL_cont.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hCL z (mem_univ _)).trans (le_max_left _ _)) (abs_nonneg _)
    have hclm : ((∫ z : S₀, g z • fderiv ℝ (fun y : ℝ ↦ M' (y, ι z)) r ∂μ₀) 1) =
        ∫ z : S₀, (g z • fderiv ℝ (fun y : ℝ ↦ M' (y, ι z)) r) 1 ∂μ₀ :=
      ContinuousLinearMap.integral_apply hL_int 1
    rw [hclm, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S₀) fun p hp ↦ by
      rw [hf₀_supp p.1 p.2 fun ⟨h1, h2⟩ ↦ hp ⟨h1, abs_le.mp h2⟩, mul_zero],
      ← integral_subtype hS₀_meas]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [g, M', ι, deriv]
    rw [smul_apply, smul_eq_mul, mul_comm]
  simpa only [funext hsub, hd_sub] using hfd.hasDerivAt

/-- Differentiating `nonlocalDrift K g t η r` in `r` when `g(t, ·, ·)` is continuous and compactly
supported. -/
private lemma hasDerivAt_nonlocalDrift_r [BorelSpace P]
    [IsFiniteMeasureOnCompacts (volume : Measure P)] {K : (P × ℝ) → (P × ℝ) → ℝ}
    (hK : ContDiff ℝ 1 (uncurry K)) {g : ℝ → P → ℝ → ℝ} {t : ℝ}
    (hg_cont : Continuous (uncurry (g t))) {S : Set (P × ℝ)} (hS_comp : IsCompact S)
    (hg_supp : ∀ η r, (η, r) ∉ S → g t η r = 0) (η : P) (r : ℝ) :
    HasDerivAt (fun y : ℝ ↦ nonlocalDrift K g t η y)
      (∫ p : P × ℝ, deriv (fun z : ℝ ↦ K (η, z) p) r * g t p.1 p.2) r := by
  obtain ⟨R_S, hRS⟩ := hS_comp.isBounded.subset_closedBall (0 : P × ℝ)
  let K_P : Set P := Prod.fst '' S
  have hKP_comp : IsCompact K_P := hS_comp.image continuous_fst
  let R₀ : ℝ := max R_S 0 + 1
  have hsupp_box : ∀ η' r', ¬(η' ∈ K_P ∧ |r'| ≤ R₀) → g t η' r' = 0 := fun η' r' hnot ↦ by
    apply hg_supp
    intro hmem
    apply hnot
    refine ⟨⟨(η', r'), hmem, rfl⟩, ?_⟩
    have hb := hRS hmem
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] at hb
    exact ((le_max_right _ _).trans hb).trans ((le_max_left _ _).trans (by linarith))
  have h := hasDerivAt_kernel_integral_r hK hg_cont hKP_comp hsupp_box
    (Ψ := fun _ y ↦ y) continuous_snd.continuousOn η r
  simpa only [nonlocalDrift_apply, Function.uncurry_apply_pair] using h

/-- Joint `C¹` regularity of `nonlocalDrift K g` and `∂_r (nonlocalDrift K g)` on `[0, T] × P × ℝ`
for any classical solution `g` on `[0, T]`. -/
private lemma nonlocalDrift_contDiffOn_of_classical [FiniteDimensional ℝ P] [BorelSpace P]
    [IsFiniteMeasureOnCompacts (volume : Measure P)] {K : (P × ℝ) → (P × ℝ) → ℝ}
    (hK : HasNonlocalTransportKernelHyp K) {g : ℝ → P → ℝ → ℝ} {f₀ : P → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hg : IsClassicalNonlocalTransportOn K g f₀ (Icc 0 T)) :
    ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ nonlocalDrift K g q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ 1
      (fun q : ℝ × P × ℝ ↦ deriv (fun y : ℝ ↦ nonlocalDrift K g q.1 q.2.1 y) q.2.2)
      (Icc 0 T ×ˢ univ) := by
  obtain ⟨_, _, _, hg_cd, _, hg_supp_fn, _⟩ := hg
  obtain ⟨S_g, hSg_comp, hSg_zero⟩ := hg_supp_fn (Icc 0 T) Subset.rfl isCompact_Icc
  let S_ext : Set (P × ℝ) := S_g ∪ ({(0 : P)} ×ˢ Icc (-1 : ℝ) 1)
  have hSext_comp : IsCompact S_ext := hSg_comp.union (isCompact_singleton.prod isCompact_Icc)
  have hSext_meas : MeasurableSet S_ext := hSext_comp.measurableSet
  have : CompactSpace S_ext := isCompact_iff_compactSpace.mp hSext_comp
  let μ₀ : Measure S_ext := (volume : Measure (P × ℝ)).comap Subtype.val
  have : IsFiniteMeasure μ₀ := ⟨by
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun s hs ↦ (MeasurableEmbedding.subtype_coe hSext_meas).measurableSet_image.mpr hs)
      _ MeasurableSet.univ, Set.image_univ, Subtype.range_val]
    exact hSext_comp.measure_lt_top⟩
  have h_gen : ∀ {M : (P × ℝ) × (P × ℝ) → ℝ}, ContDiff ℝ 1 M →
      ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ ∫ p : P × ℝ, M ((q.2.1, q.2.2), p) * g q.1 p.1 p.2)
        (Icc 0 T ×ˢ univ) := by
    intro M hM
    let S_all : Set (ℝ × P × ℝ) := Icc 0 T ×ˢ univ
    have hSall_uniq : UniqueDiffOn ℝ S_all := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
    let G_x : ℝ × (P × ℝ) → ((P × ℝ) →L[ℝ] ℝ) := fun q ↦
      ∫ y : S_ext, g q.1 y.1.1 y.1.2 • fderiv ℝ (fun z : P × ℝ ↦ M (z, y.1)) q.2 ∂μ₀
    have hint_sub (t : ℝ) (ht : t ∈ Icc 0 T) (x : P × ℝ) :
        (∫ p : P × ℝ, M (x, p) * g t p.1 p.2) =
          ∫ y : S_ext, g t y.1.1 y.1.2 • M (x, y.1) ∂μ₀ := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S_ext) fun p hp ↦ by
        rw [hSg_zero t ht p.1 p.2 fun hmem ↦ hp (Or.inl hmem), mul_zero],
        ← integral_subtype hSext_meas]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only; rw [smul_eq_mul, mul_comm]
    have hg_slice_cont (t : ℝ) (ht : t ∈ Icc 0 T) : Continuous (fun y : S_ext ↦ g t y.1.1 y.1.2) :=
      hg_cd.continuousOn.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        fun _ ↦ ⟨ht, mem_univ _⟩
    have hg_slice_int (t : ℝ) (ht : t ∈ Icc 0 T) :
        Integrable (fun y : S_ext ↦ g t y.1.1 y.1.2) μ₀ :=
      (hg_slice_cont t ht).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hGx_diff : ∀ t ∈ Icc 0 T, ∀ x : P × ℝ,
        HasFDerivAt (fun z : P × ℝ ↦ ∫ p : P × ℝ, M (z, p) * g t p.1 p.2) (G_x (t, x)) x :=
      fun t ht x ↦ by
        have hfd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn (hg_slice_int t ht)
          continuous_subtype_val isOpen_univ hM.contDiffOn (fun _ ↦ mem_univ _) (x₀ := x)
        exact hfd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ hint_sub t ht z)
    have hGx_cont : ContinuousOn G_x (Icc 0 T ×ˢ univ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_iff_continuousAt.mpr fun q₀ ↦ ?_
      let K_box : Set ((P × ℝ) × (P × ℝ)) := closedBall q₀.1.2 1 ×ˢ S_ext
      have hKbox_comp : IsCompact K_box := (isCompact_closedBall _ 1).prod hSext_comp
      have hfdM_cont : Continuous (fun w : (P × ℝ) × (P × ℝ) ↦
          (fderiv ℝ M w).comp (ContinuousLinearMap.inl ℝ (P × ℝ) (P × ℝ))) :=
        ((ContinuousLinearMap.compL ℝ (P × ℝ) ((P × ℝ) × (P × ℝ)) ℝ).flip
          (ContinuousLinearMap.inl ℝ (P × ℝ) (P × ℝ))).continuous.comp
          (hM.continuous_fderiv one_ne_zero)
      obtain ⟨C_D, hCD⟩ := hKbox_comp.exists_bound_of_continuousOn hfdM_cont.continuousOn
      have hg_joint : Continuous (fun w : Icc 0 T × S_ext ↦ g w.1.1 w.2.1.1 w.2.1.2) :=
        hg_cd.continuousOn.comp_continuous
          ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd))
          fun w ↦ ⟨w.1.2, mem_univ _⟩
      obtain ⟨C_g, hCg⟩ :=
        (isCompact_univ.prod isCompact_univ).exists_bound_of_continuousOn hg_joint.continuousOn
      have hD_eq (q : Icc 0 T ×ˢ (univ : Set (P × ℝ))) (y : S_ext) :
          g q.1.1 y.1.1 y.1.2 • fderiv ℝ (fun z : P × ℝ ↦ M (z, y.1)) q.1.2 =
            g q.1.1 y.1.1 y.1.2 • ((fderiv ℝ M (q.1.2, y.1)).comp
              (ContinuousLinearMap.inl ℝ (P × ℝ) (P × ℝ))) := by
        congr 1
        exact ((hM.differentiable one_ne_zero (q.1.2, y.1)).hasFDerivAt.comp q.1.2
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1.2 y.1)).fderiv
      refine continuousAt_of_dominated
        (F := fun (q : Icc 0 T ×ˢ (univ : Set (P × ℝ))) (y : S_ext) ↦
          g q.1.1 y.1.1 y.1.2 • fderiv ℝ (fun z : P × ℝ ↦ M (z, y.1)) q.1.2)
        (bound := fun _ : S_ext ↦ max C_g 0 * max C_D 0)
        (Eventually.of_forall fun q ↦ by
          rw [funext (hD_eq q)]
          exact ((hg_slice_cont q.1.1 q.2.1).aestronglyMeasurable).smul
            ((hfdM_cont.comp ((continuous_const (y := q.1.2)).prodMk
              continuous_subtype_val)).aestronglyMeasurable))
        ?_ (integrable_const _) (ae_of_all _ fun y ↦ ?_)
      · filter_upwards [Metric.closedBall_mem_nhds q₀ zero_lt_one] with q hq
        refine ae_of_all _ fun y ↦ ?_
        rw [hD_eq q y, norm_smul, Real.norm_eq_abs]
        have hq_dist : dist q.1.2 q₀.1.2 ≤ 1 := by
          rw [Metric.mem_closedBall, Subtype.dist_eq, Prod.dist_eq] at hq
          exact (le_max_right _ _).trans hq
        exact mul_le_mul ((hCg (⟨q.1.1, q.2.1⟩, y) ⟨mem_univ _, mem_univ _⟩).trans
          (le_max_left _ _)) ((hCD (q.1.2, y.1) ⟨Metric.mem_closedBall.mpr hq_dist, y.2⟩).trans
          (le_max_left _ _)) (norm_nonneg _) (by positivity)
      · simp_rw [hD_eq _ y]
        exact ((hg_joint.comp ((Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val)
          fun q ↦ q.2.1).prodMk continuous_const)).continuousAt).smul
          ((hfdM_cont.comp ((continuous_snd.comp continuous_subtype_val).prodMk
            continuous_const)).continuousAt)
    let dg_dt : ℝ → P → ℝ → ℝ := fun t η r ↦
      fderivWithin ℝ (fun w : ℝ × P × ℝ ↦ g w.1 w.2.1 w.2.2) S_all (t, η, r) (1, (0, 0))
    have hdg_cont : ContinuousOn (fun w : ℝ × P × ℝ ↦ dg_dt w.1 w.2.1 w.2.2) S_all :=
      (hg_cd.continuousOn_fderivWithin hSall_uniq le_rfl).clm_apply continuousOn_const
    have hdg_deriv : ∀ t ∈ Icc 0 T, ∀ p : P × ℝ,
        HasDerivWithinAt (fun s : ℝ ↦ g s p.1 p.2) (dg_dt t p.1 p.2) (Icc 0 T) t :=
      fun t ht p ↦ by
        have h1 : HasFDerivWithinAt (fun s : ℝ ↦ (s, p)) ((ContinuousLinearMap.id ℝ ℝ).prod 0)
            (Icc 0 T) t :=
          (hasFDerivWithinAt_id t (Icc 0 T)).prodMk (hasFDerivWithinAt_const p t (Icc 0 T))
        have hcomp :=
          (hg_cd.differentiableOn one_ne_zero (t, p) ⟨ht, mem_univ _⟩).hasFDerivWithinAt.comp
            t h1 (fun (_ : ℝ) (hs : _ ∈ Icc 0 T) ↦ show (_, p) ∈ S_all from ⟨hs, mem_univ _⟩)
        refine hcomp.hasDerivWithinAt.congr_deriv ?_
        simp [dg_dt, S_all, ContinuousLinearMap.comp_apply, Prod.zero_eq_mk]
    let G_t : ℝ × (P × ℝ) → ℝ := fun q ↦ ∫ y : S_ext, dg_dt q.1 y.1.1 y.1.2 • M (q.2, y.1) ∂μ₀
    have hdg_joint : Continuous (fun w : Icc 0 T × S_ext ↦ dg_dt w.1.1 w.2.1.1 w.2.1.2) :=
      hdg_cont.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
        fun w ↦ ⟨w.1.2, mem_univ _⟩
    have hGt_cont : ContinuousOn G_t (Icc 0 T ×ˢ univ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_iff_continuousAt.mpr fun q₀ ↦ ?_
      obtain ⟨C_dg, hCdg⟩ :=
        (isCompact_univ.prod isCompact_univ).exists_bound_of_continuousOn hdg_joint.continuousOn
      obtain ⟨C_M, hCM⟩ :=
        ((isCompact_closedBall q₀.1.2 1).prod hSext_comp).exists_bound_of_continuousOn
          hM.continuous.continuousOn
      refine continuousAt_of_dominated
        (F := fun (q : Icc 0 T ×ˢ (univ : Set (P × ℝ))) (y : S_ext) ↦
          dg_dt q.1.1 y.1.1 y.1.2 • M (q.1.2, y.1))
        (bound := fun _ : S_ext ↦ max C_dg 0 * max C_M 0)
        (Eventually.of_forall fun q ↦
          ((hdg_joint.comp ((continuous_const (y := (⟨q.1.1, q.2.1⟩ : Icc 0 T))).prodMk
            continuous_id)).aestronglyMeasurable).smul
            ((hM.continuous.comp ((continuous_const (y := q.1.2)).prodMk
              continuous_subtype_val)).aestronglyMeasurable))
        ?_ (integrable_const _) (ae_of_all _ fun y ↦ ?_)
      · filter_upwards [Metric.closedBall_mem_nhds q₀ zero_lt_one] with q hq
        refine ae_of_all _ fun y ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hq_dist : dist q.1.2 q₀.1.2 ≤ 1 := by
          rw [Metric.mem_closedBall, Subtype.dist_eq, Prod.dist_eq] at hq
          exact (le_max_right _ _).trans hq
        exact mul_le_mul ((hCdg (⟨q.1.1, q.2.1⟩, y) ⟨mem_univ _, mem_univ _⟩).trans
          (le_max_left _ _)) ((hCM (q.1.2, y.1) ⟨Metric.mem_closedBall.mpr hq_dist, y.2⟩).trans
          (le_max_left _ _)) (abs_nonneg _) (by positivity)
      · exact ((hdg_joint.comp ((Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val)
          fun q ↦ q.2.1).prodMk continuous_const)).continuousAt).smul
          ((hM.continuous.comp ((continuous_snd.comp continuous_subtype_val).prodMk
            continuous_const)).continuousAt)
    have hGt_diff : ∀ t ∈ Icc 0 T, ∀ x : P × ℝ,
        HasDerivWithinAt (fun s : ℝ ↦ ∫ p : P × ℝ, M ((s, x).2, p) * g (s, x).1 p.1 p.2)
          (G_t (t, x)) (Icc 0 T) t := fun t ht x ↦ by
      rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      obtain ⟨C_M, hCM⟩ :=
        (isCompact_singleton.prod hSext_comp).exists_bound_of_continuousOn
          hM.continuous.continuousOn
      let M_bound : ℝ := max C_M 0 * (μ₀ univ).toReal + 1
      have hMb_pos : 0 < M_bound := by positivity
      have hdg_unif : UniformContinuous (fun w : Icc 0 T × S_ext ↦ dg_dt w.1.1 w.2.1.1 w.2.1.2) :=
        CompactSpace.uniformContinuous_of_continuous hdg_joint
      obtain ⟨δ, hδ, hnear⟩ := Metric.uniformContinuous_iff.mp hdg_unif
        (c / M_bound) (div_pos hc hMb_pos)
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ)] with s hs hs_ball
      rw [Metric.mem_ball, Real.dist_eq] at hs_ball
      rw [hint_sub s hs x, hint_sub t ht x]
      have hMs_int : Integrable (fun y : S_ext ↦ g s y.1.1 y.1.2 • M (x, y.1)) μ₀ :=
        ((hg_slice_cont s hs).mul (hM.continuous.comp
          (continuous_const.prodMk continuous_subtype_val))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hMt_int : Integrable (fun y : S_ext ↦ g t y.1.1 y.1.2 • M (x, y.1)) μ₀ :=
        ((hg_slice_cont t ht).mul (hM.continuous.comp
          (continuous_const.prodMk continuous_subtype_val))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hdgM_int : Integrable (fun y : S_ext ↦ dg_dt t y.1.1 y.1.2 • M (x, y.1)) μ₀ :=
        (((hdg_joint.comp ((continuous_const (y := (⟨t, ht⟩ : Icc 0 T))).prodMk
          continuous_id)).mul (hM.continuous.comp
            (continuous_const.prodMk continuous_subtype_val)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h_rew : (∫ y : S_ext, g s y.1.1 y.1.2 • M (x, y.1) ∂μ₀) -
          (∫ y : S_ext, g t y.1.1 y.1.2 • M (x, y.1) ∂μ₀) - (s - t) • G_t (t, x) =
          ∫ y : S_ext, (g s y.1.1 y.1.2 - g t y.1.1 y.1.2 - (s - t) * dg_dt t y.1.1 y.1.2) •
            M (x, y.1) ∂μ₀ := by
        rw [← integral_sub hMs_int hMt_int,
          ← MeasureTheory.integral_smul (s - t) (fun y : S_ext ↦ dg_dt t y.1.1 y.1.2 • M (x, y.1))]
        exact (integral_sub (hMs_int.sub hMt_int) (hdgM_int.smul (s - t))).symm.trans
          (integral_congr_ae (ae_of_all _ fun y ↦ by
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring))
      rw [h_rew]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hpt : ∀ y : S_ext,
          ‖(g s y.1.1 y.1.2 - g t y.1.1 y.1.2 - (s - t) * dg_dt t y.1.1 y.1.2) • M (x, y.1)‖ ≤
            ((c / M_bound) * |s - t|) * max C_M 0 := fun y ↦ by
        rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hmvt := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun τ : ℝ ↦ g τ y.1.1 y.1.2 - τ * dg_dt t y.1.1 y.1.2)
          (f' := fun τ : ℝ ↦ dg_dt τ y.1.1 y.1.2 - dg_dt t y.1.1 y.1.2)
          (fun τ hτ ↦ (((hdg_deriv τ (uIcc_subset_Icc ht hs hτ) y.1).fun_sub
            ((hasDerivWithinAt_id τ (Icc 0 T)).mul_const (dg_dt t y.1.1 y.1.2))).mono
            (uIcc_subset_Icc ht hs)).congr_deriv (by ring))
          (fun τ hτ ↦ by
            have hτ' : τ ∈ Icc 0 T := uIcc_subset_Icc ht hs hτ
            have hpair : dist ((⟨τ, hτ'⟩ : Icc 0 T), y) (⟨t, ht⟩, y) < δ := by
              rw [Prod.dist_eq, Subtype.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
              have hle : |τ - t| ≤ |s - t| := by
                have hτ_mem := mem_uIcc.mp hτ
                rw [abs_le]
                rcases hτ_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                  exact ⟨by linarith [le_abs_self (s - t), neg_le_abs (s - t)],
                    by linarith [le_abs_self (s - t), neg_le_abs (s - t)]⟩
              exact hle.trans_lt hs_ball
            have hd := (hnear hpair).le
            rwa [Real.dist_eq] at hd)
          left_mem_uIcc right_mem_uIcc
        have hrew : g s y.1.1 y.1.2 - g t y.1.1 y.1.2 - (s - t) * dg_dt t y.1.1 y.1.2 =
            (g s y.1.1 y.1.2 - s * dg_dt t y.1.1 y.1.2) -
              (g t y.1.1 y.1.2 - t * dg_dt t y.1.1 y.1.2) := by ring
        rw [hrew, ← Real.norm_eq_abs]
        exact mul_le_mul hmvt ((hCM (x, y.1) ⟨mem_singleton x, y.2⟩).trans (le_max_left _ _))
          (abs_nonneg _) (by positivity)
      have hint_bnd : (∫ _ : S_ext, ((c / M_bound) * |s - t|) * max C_M 0 ∂μ₀) ≤ c * ‖s - t‖ := by
        rw [MeasureTheory.integral_const, smul_eq_mul, Measure.real, Real.norm_eq_abs]
        calc (μ₀ univ).toReal * (((c / M_bound) * |s - t|) * max C_M 0)
          _ = ((c / M_bound) * (max C_M 0 * (μ₀ univ).toReal)) * |s - t| := by ring
          _ ≤ ((c / M_bound) * M_bound) * |s - t| := by
              gcongr; linarith
          _ = c * |s - t| := by field_simp
      exact (MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_const _) (ae_of_all _ hpt)).trans hint_bnd
    exact contDiffOn_of_hasDerivWithinAt_hasFDerivAt hT hGt_cont hGx_cont hGt_diff hGx_diff
  refine ⟨h_gen hK.1, (h_gen hK.2.1).congr fun q hq ↦ ?_⟩
  have hg_slice : Continuous (uncurry (g q.1)) :=
    hg_cd.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨hq.1, mem_univ _⟩
  exact (hasDerivAt_nonlocalDrift_r hK.1 hg_slice hSg_comp (hSg_zero q.1 hq.1) q.2.1 q.2.2).deriv

/-- Any classical solution `g` on `[0, T]` satisfies `g(t, η, Ψ(t, η, r₀)) * ∂_{r₀}Ψ(t, η, r₀) =
f₀(η, r₀)` along the forward characteristic flow `Ψ` of any globally Lipschitz `C¹` velocity field
`V_cut` agreeing with `nonlocalDrift K g` on a neighborhood of the compact support of `g`. -/
private lemma classicalNonlocalTransportOn_transport_identity [FiniteDimensional ℝ P] [BorelSpace P]
    [IsFiniteMeasureOnCompacts (volume : Measure P)] {K : (P × ℝ) → (P × ℝ) → ℝ}
    (hK : HasNonlocalTransportKernelHyp K) {f₀ : P → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    {g : ℝ → P → ℝ → ℝ} (hg : IsClassicalNonlocalTransportOn K g f₀ (Icc 0 T))
    {K_S : Set P} {R_S : ℝ} (_hRS : 0 ≤ R_S)
    (hg_box : ∀ t ∈ Icc 0 T, ∀ η r, (η, r) ∉ K_S ×ˢ Icc (-R_S) R_S → g t η r = 0)
    {V_cut : ℝ → P → ℝ → ℝ} {L_cut : ℝ}
    (hVcut_cd : ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ V_cut q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ))
    (hVcut_deriv_cd :
      ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ deriv (fun y : ℝ ↦ V_cut q.1 q.2.1 y) q.2.2)
        (Icc 0 T ×ˢ univ))
    (hVcut_lip :
      ∀ t ∈ Icc 0 T, ∀ η : P, ∀ r₁ r₂ : ℝ, |V_cut t η r₁ - V_cut t η r₂| ≤ L_cut * |r₁ - r₂|)
    (hVcut_agree : ∀ t ∈ Icc 0 T, ∀ η ∈ K_S, ∀ r : ℝ, |r| ≤ R_S + 1 →
      V_cut t η r = nonlocalDrift K g t η r)
    {t : ℝ} (ht : t ∈ Icc 0 T) (η : P) (r₀ : ℝ) :
    g t η (ODE.nonautFlow (fun τ y ↦ V_cut τ η y) 0 T 0 r₀ t) *
      deriv (fun y : ℝ ↦ ODE.nonautFlow (fun τ z ↦ V_cut τ η z) 0 T 0 y t) r₀ = f₀ η r₀ := by
  obtain ⟨hVg_cd, _⟩ := nonlocalDrift_contDiffOn_of_classical hK hT hg
  obtain ⟨_, _, _, hg_cd, hg_init, _, hg_pde⟩ := hg
  have hVc_slice_cont : ContinuousOn (fun p : ℝ × ℝ ↦ V_cut p.1 η p.2) (Icc 0 T ×ˢ univ) :=
    hVcut_cd.continuousOn.comp
      (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
      fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hVc_slice_smooth (τ : ℝ) (hτ : τ ∈ Icc 0 T) : ContDiff ℝ 1 (V_cut τ η) :=
    contDiffOn_univ.mp (hVcut_cd.comp
      ((contDiff_const (c := τ)).prodMk ((contDiff_const (c := η)).prodMk contDiff_id)).contDiffOn
      fun _ _ ↦ ⟨hτ, mem_univ _⟩)
  have hVc_slice_deriv_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (V_cut p.1 η) p.2) (Icc 0 T ×ˢ univ) :=
    hVcut_deriv_cd.continuousOn.comp
      (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
      fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hVc_lip (τ : ℝ) (hτ : τ ∈ Icc 0 T) (r₁ r₂ : ℝ) :
      ‖V_cut τ η r₁ - V_cut τ η r₂‖ ≤ L_cut * ‖r₁ - r₂‖ := by
    simpa only [Real.norm_eq_abs] using hVcut_lip τ hτ η r₁ r₂
  let Ψ : ℝ → ℝ := fun s ↦ ODE.nonautFlow (fun τ y ↦ V_cut τ η y) 0 T 0 r₀ s
  let J_f : ℝ → ℝ := fun s ↦ deriv (fun y : ℝ ↦ ODE.nonautFlow (fun τ z ↦ V_cut τ η z) 0 T 0 y s) r₀
  have hJf_exp (s : ℝ) (hs : s ∈ Icc 0 T) :
      J_f s = Real.exp (∫ τ in (0 : ℝ)..s, deriv (V_cut τ η) (Ψ τ)) :=
    deriv_nonautFlow_frozen_eq_exp ⟨le_rfl, hT.le⟩ hs hVc_slice_cont
      hVc_slice_smooth hVc_slice_deriv_cont (fun τ hτ r₁ r₂ ↦ hVcut_lip τ hτ η r₁ r₂) r₀
  let H : ℝ → ℝ := fun s ↦ g s η (Ψ s) * J_f s
  have hH_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt H 0 (Icc 0 T) s := fun s hs ↦ by
    let y := Ψ s
    have hΨ_d : HasDerivWithinAt Ψ (V_cut s η y) (Icc 0 T) s :=
      ODE.hasDerivWithinAt_nonautFlow ⟨le_rfl, hT.le⟩ hVc_slice_cont hVc_lip r₀ hs
    obtain ⟨dv, hdv_r, hdv_t⟩ := hg_pde s hs η y
    have hg_comp : HasDerivWithinAt (fun τ : ℝ ↦ g τ η (Ψ τ))
        (-dv + V_cut s η y * deriv (fun z ↦ g s η z) y) (Icc 0 T) s := by
      let g_η : ℝ × ℝ → ℝ := fun p ↦ g p.1 η p.2
      have hgη_cd : ContDiffOn ℝ 1 g_η (Icc 0 T ×ˢ univ) :=
        hg_cd.comp (contDiff_fst.prodMk ((contDiff_const (c := η)).prodMk contDiff_snd)).contDiffOn
          fun _ hp ↦ ⟨hp.1, mem_univ _⟩
      let df := fderivWithin ℝ g_η (Icc 0 T ×ˢ univ) (s, y)
      have hdf : HasFDerivWithinAt g_η df (Icc 0 T ×ˢ univ) (s, y) :=
        (hgη_cd.differentiableOn one_ne_zero (s, y) ⟨hs, mem_univ _⟩).hasFDerivWithinAt
      have hpath := (hasFDerivWithinAt_id s (Icc 0 T)).prodMk hΨ_d.hasFDerivWithinAt
      have hcomp := (hdf.comp s hpath
        (fun (_ : ℝ) hτ ↦
          show (_, _) ∈ Icc 0 T ×ˢ univ from ⟨hτ, mem_univ _⟩)).hasDerivWithinAt
      have ht_path := (hasFDerivWithinAt_id s (Icc 0 T)).prodMk
        (hasFDerivWithinAt_const (𝕜 := ℝ) (E := ℝ) y s (Icc 0 T))
      have ht_comp := (hdf.comp s ht_path
        (fun (_ : ℝ) hτ ↦
          show (_, _) ∈ Icc 0 T ×ˢ univ from ⟨hτ, mem_univ _⟩)).hasDerivWithinAt
      have hdf_t : df (1, 0) = -dv := by
        have hu := (uniqueDiffOn_Icc hT s hs).eq ht_comp hdv_t
        simpa [ContinuousLinearMap.comp_apply, Function.comp_def] using hu
      have hr_path := (hasFDerivAt_const (𝕜 := ℝ) (E := ℝ) s y).prodMk (hasFDerivAt_id y)
      have hr_comp := (hdf.comp_hasFDerivAt y hr_path
        (Filter.Eventually.of_forall fun _ ↦ ⟨hs, mem_univ _⟩)).hasDerivAt
      have hdf_r : df (0, 1) = deriv (fun z ↦ g s η z) y := by
        simpa [ContinuousLinearMap.comp_apply, Function.comp_def, g_η] using hr_comp.deriv.symm
      have hvec : ((1, V_cut s η y) : ℝ × ℝ) = (1, 0) + V_cut s η y • (0, 1) := by
        ext <;> simp
      have hval : (df ∘SL (ContinuousLinearMap.id ℝ ℝ).prod
          (ContinuousLinearMap.toSpanSingleton ℝ (V_cut s η y))) 1 =
          -dv + V_cut s η y * deriv (fun z ↦ g s η z) y := by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
        rw [hvec, map_add, map_smul, smul_eq_mul, hdf_t, hdf_r]
      have hcomp' : HasDerivWithinAt (fun τ : ℝ ↦ g_η (id τ, Ψ τ)) _ (Icc 0 T) s := hcomp
      dsimp only [g_η, id_eq] at hcomp'
      exact hcomp'.congr_deriv hval
    let α : ℝ → ℝ := fun τ ↦ deriv (V_cut τ η) (Ψ τ)
    have hα_cont : ContinuousOn α (Icc 0 T) :=
      hVc_slice_deriv_cont.comp
        (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow ⟨le_rfl, hT.le⟩
          hVc_slice_cont hVc_lip r₀)) fun τ hτ ↦ ⟨hτ, mem_univ _⟩
    let αp : ℝ → ℝ := fun τ ↦ α (projIcc 0 T hT.le τ)
    have hαp_cont : Continuous αp :=
      hα_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hT.le)))
        fun τ ↦ (projIcc 0 T hT.le τ).2
    have hJf_d : HasDerivWithinAt J_f (α s * J_f s) (Icc 0 T) s := by
      have hexp_d : HasDerivWithinAt (Real.exp ∘ fun u ↦ ∫ τ in (0 : ℝ)..u, αp τ)
          (Real.exp (∫ τ in (0 : ℝ)..s, αp τ) * αp s) (Icc 0 T) s :=
        ((Real.hasDerivAt_exp (∫ τ in (0 : ℝ)..s, αp τ)).comp s
          (hαp_cont.integral_hasStrictDerivAt 0 s).hasDerivAt).hasDerivWithinAt
      simp only [αp, projIcc_of_mem hT.le hs] at hexp_d
      refine (hexp_d.congr_of_eventuallyEq
        (Eventually.mono self_mem_nhdsWithin fun τ hτ ↦ ?_) ?_).congr_deriv ?_
      · rw [hJf_exp τ hτ]
        congr 1
        exact intervalIntegral.integral_congr fun u hu ↦ by
          dsimp only [αp, α]; rw [projIcc_of_mem hT.le (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hτ hu)]
      · rw [hJf_exp s hs]
        congr 1
        exact intervalIntegral.integral_congr fun u hu ↦ by
          dsimp only [αp, α]; rw [projIcc_of_mem hT.le (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hs hu)]
      · rw [mul_comm, hJf_exp s hs]
        congr 2
        exact intervalIntegral.integral_congr fun u hu ↦ by
          dsimp only [αp, α]; rw [projIcc_of_mem hT.le (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hs hu)]
    have hres_zero : -dv + V_cut s η y * deriv (fun z ↦ g s η z) y + α s * g s η y = 0 := by
      by_cases hy_mem : (η, y) ∈ K_S ×ˢ Icc (-R_S) R_S
      · have hy_abs : |y| ≤ R_S + 1 := by
          have hb := mem_Icc.mp hy_mem.2; dsimp only at hb
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hVc_eq : V_cut s η y = nonlocalDrift K g s η y :=
          hVcut_agree s hs η hy_mem.1 y hy_abs
        have hVc_der_eq : α s = deriv (fun z ↦ nonlocalDrift K g s η z) y := by
          dsimp only [α]
          have hev : (fun z ↦ V_cut s η z) =ᶠ[𝓝 y] (fun z ↦ nonlocalDrift K g s η z) := by
            have hy_ioo : y ∈ Ioo (-(R_S + 1)) (R_S + 1) := by
              have hb := mem_Icc.mp hy_mem.2; dsimp only at hb; exact ⟨by linarith, by linarith⟩
            filter_upwards [isOpen_Ioo.mem_nhds hy_ioo] with z hz
            exact hVcut_agree s hs η hy_mem.1 z (abs_le.mpr ⟨hz.1.le, hz.2.le⟩)
          exact hev.deriv_eq
        have hVg_slice : ContDiff ℝ 1 (nonlocalDrift K g s η) :=
          contDiffOn_univ.mp (hVg_cd.comp
            ((contDiff_const (c := s)).prodMk
              ((contDiff_const (c := η)).prodMk contDiff_id)).contDiffOn
            fun _ _ ↦ ⟨hs, mem_univ _⟩)
        have hg_slice : ContDiff ℝ 1 (g s η) :=
          contDiffOn_univ.mp (hg_cd.comp
            ((contDiff_const (c := s)).prodMk
              ((contDiff_const (c := η)).prodMk contDiff_id)).contDiffOn
            fun _ _ ↦ ⟨hs, mem_univ _⟩)
        have hprod := ((hVg_slice.differentiable one_ne_zero y).hasDerivAt.mul
          (hg_slice.differentiable one_ne_zero y).hasDerivAt).unique hdv_r
        rw [hVc_eq, hVc_der_eq, ← hprod]; ring
      · have hg_y0 : g s η y = 0 := hg_box s hs η y hy_mem
        have hg_ry0 : deriv (fun z ↦ g s η z) y = 0 := by
          have hev : (fun z ↦ g s η z) =ᶠ[𝓝 y] fun _ ↦ 0 := by
            by_cases hηS : η ∈ K_S
            · have hy_not_Icc : y ∉ Icc (-R_S) R_S := fun hyI ↦ hy_mem ⟨hηS, hyI⟩
              filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy_not_Icc] with z hz
              exact hg_box s hs η z fun hm ↦ hz hm.2
            · exact Eventually.of_forall fun z ↦ hg_box s hs η z fun hm ↦ hηS hm.1
          exact hev.deriv_eq.trans (by simp)
        have hdv_0 : dv = 0 := by
          have hev : (fun z ↦ nonlocalDrift K g s η z * g s η z) =ᶠ[𝓝 y] fun _ ↦ 0 := by
            by_cases hηS : η ∈ K_S
            · have hy_not_Icc : y ∉ Icc (-R_S) R_S := fun hyI ↦ hy_mem ⟨hηS, hyI⟩
              filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy_not_Icc] with z hz
              simp [hg_box s hs η z fun hm ↦ hz hm.2]
            · exact Eventually.of_forall fun z ↦ by simp [hg_box s hs η z fun hm ↦ hηS hm.1]
          exact ((hasDerivAt_const y 0).congr_of_eventuallyEq hev).unique hdv_r |>.symm
        rw [hdv_0, hg_y0, hg_ry0]; ring
    have hmul := hg_comp.mul hJf_d
    refine hmul.congr_deriv ?_
    calc (-dv + V_cut s η y * deriv (fun z ↦ g s η z) y) * J_f s + g s η y * (α s * J_f s)
      _ = (-dv + V_cut s η y * deriv (fun z ↦ g s η z) y + α s * g s η y) * J_f s := by ring
      _ = 0 := by rw [hres_zero, zero_mul]
  have hmvt := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ ↦ (0 : ℝ)) (C := (0 : ℝ))
    (fun s hs ↦ hH_deriv s hs)
    (fun s _ ↦ by rw [norm_zero])
    ⟨le_rfl, hT.le⟩ ht
  rw [norm_sub_rev, zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
  have hH0 : H 0 = f₀ η r₀ := by
    have hΨ0 : (fun y : ℝ ↦ ODE.nonautFlow (fun τ z ↦ V_cut τ η z) 0 T 0 y 0) = id := funext fun y ↦
      ODE.nonautFlow_init _ ⟨le_rfl, hT.le⟩ y
    dsimp only [H, J_f, Ψ]
    rw [hΨ0, deriv_id, ODE.nonautFlow_init _ ⟨le_rfl, hT.le⟩ r₀, hg_init, mul_one]
  exact hmvt.symm.trans hH0

/-- Uniqueness of classical solutions on `[0, T]` via transport along forward characteristics. -/
private lemma classicalNonlocalTransportOn_eq_of_eq [FiniteDimensional ℝ P] [BorelSpace P]
    [IsFiniteMeasureOnCompacts (volume : Measure P)] {K : (P × ℝ) → (P × ℝ) → ℝ}
    (hK : HasNonlocalTransportKernelHyp K) {f₀ : P → ℝ → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀)) {K_P : Set P} (hK_P : IsCompact K_P)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hf₀_supp : ∀ η r, ¬(η ∈ K_P ∧ |r| ≤ R₀) → f₀ η r = 0)
    {T : ℝ} (hT : 0 < T) {g₁ g₂ : ℝ → P → ℝ → ℝ}
    (hg₁ : IsClassicalNonlocalTransportOn K g₁ f₀ (Icc 0 T))
    (hg₂ : IsClassicalNonlocalTransportOn K g₂ f₀ (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, ∀ η r, g₁ t η r = g₂ t η r := by
  obtain ⟨B₀, R_T, hB₀_nn, hRT_ge, hB₀, hRT_eq, Φ, _, _, _, hΦ_uniq⟩ :=
    exists_unique_characteristic_fixedPoint hK.1 hK.2.2 hf₀.continuous hK_P hR₀ hf₀_supp hT
  let S₀ : Set (P × ℝ) := K_P ×ˢ Icc (-R₀) R₀
  have hS₀_comp : IsCompact S₀ := hK_P.prod isCompact_Icc
  have hf₀_int : Integrable (fun p : P × ℝ ↦ f₀ p.1 p.2) volume :=
    hf₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.intro hS₀_comp fun p hp ↦
      hf₀_supp p.1 p.2 fun ⟨h1, h2⟩ ↦ hp ⟨h1, abs_le.mp h2⟩)
  have h_ident : ∀ {g : ℝ → P → ℝ → ℝ}, IsClassicalNonlocalTransportOn K g f₀ (Icc 0 T) →
      ∀ t ∈ Icc 0 T, ∀ η r,
        (¬(η ∈ K_P ∧ |r| ≤ R_T) → g t η r = 0) ∧ nonlocalDrift K g t η r =
          ∫ p : P × ℝ, K (η, r) (p.1, Φ t p.1 p.2) * f₀ p.1 p.2 := by
    intro g hg
    obtain ⟨hVg_cd, hVg_deriv_cd⟩ := nonlocalDrift_contDiffOn_of_classical hK hT hg
    have hg_cd := hg.2.2.2.1
    have hg_supp_fn := hg.2.2.2.2.2.1
    obtain ⟨S_g, hSg_comp, hSg_zero⟩ := hg_supp_fn (Icc 0 T) Subset.rfl isCompact_Icc
    let K_S : Set P := K_P ∪ Prod.fst '' S_g
    have hKS_comp : IsCompact K_S := hK_P.union (hSg_comp.image continuous_fst)
    obtain ⟨R_S0, hRS0⟩ := hSg_comp.isBounded.subset_closedBall (0 : P × ℝ)
    let R_S : ℝ := max R_T (max R_S0 0 + 1)
    have hRS_ge_RT : R_T ≤ R_S := le_max_left _ _
    have hRS_nn : 0 ≤ R_S := (hR₀.trans hRT_ge).trans hRS_ge_RT
    have hSg_sub : S_g ⊆ K_S ×ˢ Icc (-R_S) R_S := fun p hp ↦ by
      refine ⟨Or.inr ⟨p, hp, rfl⟩, abs_le.mp ?_⟩
      have hb := hRS0 hp
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] at hb
      exact ((le_max_right _ _).trans hb).trans
        (((le_max_left _ _).trans (by linarith)).trans (le_max_right _ _))
    have hg_box : ∀ t ∈ Icc 0 T, ∀ η r, (η, r) ∉ K_S ×ˢ Icc (-R_S) R_S → g t η r = 0 :=
      fun t ht η r hnot ↦ hSg_zero t ht η r fun hp ↦ hnot (hSg_sub hp)
    obtain ⟨V_cut, L_cut, _, hVcut_cd, hVcut_deriv_cd, hVcut_lip, hVcut_agree, hVcut_supp⟩ :=
      exists_smooth_cutoff_vel hKS_comp hRS_nn hVg_cd hVg_deriv_cd
    have hVc_slice_cont (η : P) :
        ContinuousOn (fun p : ℝ × ℝ ↦ V_cut p.1 η p.2) (Icc 0 T ×ˢ univ) :=
      hVcut_cd.continuousOn.comp
        (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
        fun p hp ↦ ⟨hp.1, mem_univ _⟩
    have hVc_slice_smooth (η : P) (τ : ℝ) (hτ : τ ∈ Icc 0 T) : ContDiff ℝ 1 (V_cut τ η) :=
      contDiffOn_univ.mp (hVcut_cd.comp
        ((contDiff_const (c := τ)).prodMk ((contDiff_const (c := η)).prodMk contDiff_id)).contDiffOn
        fun _ _ ↦ ⟨hτ, mem_univ _⟩)
    have hVc_slice_deriv_cont (η : P) :
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (V_cut p.1 η) p.2) (Icc 0 T ×ˢ univ) :=
      hVcut_deriv_cd.continuousOn.comp
        (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
        fun p hp ↦ ⟨hp.1, mem_univ _⟩
    have hVcut_lip_η (η : P) (τ : ℝ) (hτ : τ ∈ Icc 0 T) (r₁ r₂ : ℝ) :
        |V_cut τ η r₁ - V_cut τ η r₂| ≤ L_cut * |r₁ - r₂| :=
      hVcut_lip τ hτ η r₁ r₂
    have hVc_lip (η : P) (τ : ℝ) (hτ : τ ∈ Icc 0 T) (r₁ r₂ : ℝ) :
        ‖V_cut τ η r₁ - V_cut τ η r₂‖ ≤ L_cut * ‖r₁ - r₂‖ := by
      simpa only [Real.norm_eq_abs] using hVcut_lip τ hτ η r₁ r₂
    let Ψ : ℝ → P → ℝ → ℝ := fun s η r₀ ↦
      ODE.nonautFlow (fun τ y ↦ V_cut τ η y) 0 T 0 r₀ s
    let J_f : ℝ → P → ℝ → ℝ := fun s η r₀ ↦
      deriv (fun y : ℝ ↦ Ψ s η y) r₀
    have hJf_pos (s : ℝ) (hs : s ∈ Icc 0 T) (η : P) (r₀ : ℝ) : 0 < J_f s η r₀ := by
      dsimp only [J_f, Ψ]
      rw [deriv_nonautFlow_frozen_eq_exp ⟨le_rfl, hT.le⟩ hs (hVc_slice_cont η)
        (hVc_slice_smooth η) (hVc_slice_deriv_cont η) (hVcut_lip_η η) r₀]
      exact Real.exp_pos _
    have htrans (t : ℝ) (ht : t ∈ Icc 0 T) (η : P) (r₀ : ℝ) :
        g t η (Ψ t η r₀) * J_f t η r₀ = f₀ η r₀ :=
      classicalNonlocalTransportOn_transport_identity hK hT hg hRS_nn hg_box hVcut_cd
        hVcut_deriv_cd hVcut_lip hVcut_agree ht η r₀
    have hΨ_joint_cont : ContinuousOn (fun q : ℝ × P × ℝ ↦ Ψ q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ) :=
      continuousOn_forwardFlow hT hVcut_cd hVcut_supp
    have hdrift_eq (t : ℝ) (ht : t ∈ Icc 0 T) (η : P) (r : ℝ) :
        nonlocalDrift K g t η r = ∫ p : P × ℝ, K (η, r) (p.1, Ψ t p.1 p.2) * f₀ p.1 p.2 := by
      have hg_eq (η' : P) (r' : ℝ) :
          g t η' r' = f₀ η' (backwardChar V_cut T t η' r') *
            deriv (fun y : ℝ ↦ backwardChar V_cut T t η' y) r' := by
        let r₀' := backwardChar V_cut T t η' r'
        have hinv : Ψ t η' r₀' = r' :=
          nonautFlow_zero_backwardChar ht (hVc_slice_cont η') (hVcut_lip_η η') r'
        have hchain := (hasDerivAt_of_contDiff1_real
          (contDiff_nonautFlow_frozen ⟨le_rfl, hT.le⟩ ht (hVc_slice_cont η')
            (hVc_slice_smooth η') (hVc_slice_deriv_cont η') (hVcut_lip_η η')) r₀').comp r'
          (hasDerivAt_of_contDiff1_real
            (contDiff_backwardChar_r ht (hVc_slice_cont η') (hVc_slice_smooth η')
              (hVc_slice_deriv_cont η') (hVcut_lip_η η')) r')
        have hcomp_id : ((fun r : ℝ ↦ ODE.nonautFlow (fun τ y ↦ V_cut τ η' y) 0 T 0 r t) ∘
            fun r : ℝ ↦ backwardChar V_cut T t η' r) = id := funext fun y ↦
          nonautFlow_zero_backwardChar ht (hVc_slice_cont η') (hVcut_lip_η η') y
        rw [hcomp_id] at hchain
        have hmul1 : J_f t η' r₀' * deriv (fun y : ℝ ↦ backwardChar V_cut T t η' y) r' = 1 :=
          hchain.unique (hasDerivAt_id r')
        have ht1 := htrans t ht η' r₀'
        rw [hinv] at ht1
        calc g t η' r'
          _ = (g t η' r' * J_f t η' r₀') * deriv (fun y : ℝ ↦ backwardChar V_cut T t η' y) r' := by
              rw [mul_assoc, hmul1, mul_one]
          _ = f₀ η' (backwardChar V_cut T t η' r') *
                deriv (fun y : ℝ ↦ backwardChar V_cut T t η' y) r' := by rw [ht1]
      have h_int_left : Integrable (fun p : P × ℝ ↦ K (η, r) p * g t p.1 p.2) volume := by
        have hc : Continuous (fun p : P × ℝ ↦ K (η, r) p * g t p.1 p.2) :=
          ((hK.1.continuous.comp (continuous_const.prodMk continuous_id))).mul
            (hg_cd.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
              fun _ ↦ ⟨ht, mem_univ _⟩)
        exact hc.integrable_of_hasCompactSupport
          (HasCompactSupport.intro hSg_comp fun p hp ↦ by rw [hSg_zero t ht p.1 p.2 hp, mul_zero])
      have h_int_right :
          Integrable (fun p : P × ℝ ↦ K (η, r) (p.1, Ψ t p.1 p.2) * f₀ p.1 p.2) volume := by
        have hΨ_c : Continuous (fun p : P × ℝ ↦ Ψ t p.1 p.2) :=
          hΨ_joint_cont.comp_continuous (continuous_const.prodMk continuous_id)
            fun _ ↦ ⟨ht, mem_univ _⟩
        have hc : Continuous (fun p : P × ℝ ↦ K (η, r) (p.1, Ψ t p.1 p.2) * f₀ p.1 p.2) :=
          (hK.1.continuous.comp (continuous_const.prodMk (continuous_fst.prodMk hΨ_c))).mul
            hf₀.continuous
        exact hc.integrable_of_hasCompactSupport
          (HasCompactSupport.intro hS₀_comp fun p hp ↦ by
            rw [hf₀_supp p.1 p.2 fun ⟨h1, h2⟩ ↦ hp ⟨h1, abs_le.mp h2⟩, mul_zero])
      rw [nonlocalDrift_apply, Measure.volume_eq_prod,
        MeasureTheory.integral_prod (fun p : P × ℝ ↦ K (η, r) p * g t p.1 p.2) h_int_left,
        MeasureTheory.integral_prod
          (fun p : P × ℝ ↦ K (η, r) (p.1, Ψ t p.1 p.2) * f₀ p.1 p.2) h_int_right]
      refine integral_congr_ae (ae_of_all _ fun η' ↦ ?_)
      have hcov := integral_comp_backwardChar_mul_deriv ht (hVc_slice_cont η')
        (hVc_slice_smooth η') (hVc_slice_deriv_cont η') (hVcut_lip_η η')
        (fun y : ℝ ↦ K (η, r) (η', Ψ t η' y) * f₀ η' y)
      dsimp only
      rw [← hcov]
      refine integral_congr_ae (ae_of_all _ fun r' ↦ ?_)
      dsimp only [Ψ]
      rw [nonautFlow_zero_backwardChar ht (hVc_slice_cont η') (hVcut_lip_η η') r',
        hg_eq η' r', mul_assoc]
    have hΨ_bd : ∀ t ∈ Icc 0 T, ∀ η ∈ K_P, ∀ r₀ ∈ Icc (-R₀) R₀, |Ψ t η r₀| ≤ R_T := by
      intro t ht η hη r₀ hr₀
      have hr₀_abs : |r₀| ≤ R₀ := abs_le.mpr hr₀
      have hdrift_bnd (s : ℝ) (hs : s ∈ Icc 0 T) (y : ℝ) :
          |nonlocalDrift K g s η y| ≤ B₀ * (∫ p : P × ℝ, |f₀ p.1 p.2|) := by
        rw [hdrift_eq s hs η y, ← Real.norm_eq_abs]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
        have h_le : ∀ p : P × ℝ,
            ‖K (η, y) (p.1, Ψ s p.1 p.2) * f₀ p.1 p.2‖ ≤ B₀ * |f₀ p.1 p.2| := fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          by_cases hp : p ∈ S₀
          · exact mul_le_mul_of_nonneg_right (hB₀ η hη p.1 hp.1 _ _) (abs_nonneg _)
          · rw [hf₀_supp p.1 p.2 fun ⟨h1, h2⟩ ↦ hp ⟨h1, abs_le.mp h2⟩, abs_zero, mul_zero]
            exact mul_nonneg hB₀_nn le_rfl
        refine (MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hf₀_int.norm.const_mul B₀) (ae_of_all _ h_le)).trans_eq ?_
        rw [MeasureTheory.integral_const_mul]; rfl
      have hΨ_lt : ∀ s ∈ Icc 0 T, |Ψ s η r₀| < R_T + 1 := by
        by_contra hnot
        push Not at hnot
        let S_bad : Set ℝ := {s ∈ Icc 0 T | R_T + 1 ≤ |Ψ s η r₀|}
        have hSbad_ne : S_bad.Nonempty := hnot
        have hΨ_cont_t : ContinuousOn (fun s ↦ Ψ s η r₀) (Icc 0 T) :=
          ODE.continuousOn_nonautFlow ⟨le_rfl, hT.le⟩ (hVc_slice_cont η) (hVc_lip η) r₀
        have hSbad_closed : IsClosed S_bad :=
          hΨ_cont_t.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        let t_star : ℝ := sInf S_bad
        have ht_mem : t_star ∈ S_bad := hSbad_closed.csInf_mem hSbad_ne ⟨0, fun _ hs ↦ hs.1.1⟩
        have ht_pos : 0 < t_star := by
          refine lt_of_le_of_ne ht_mem.1.1 fun h0 ↦ ?_
          have h0_eq : Ψ 0 η r₀ = r₀ := ODE.nonautFlow_init _ ⟨le_rfl, hT.le⟩ r₀
          have hb := ht_mem.2
          rw [← h0, h0_eq] at hb; linarith
        have h_all_le : ∀ s ∈ Icc 0 t_star, |Ψ s η r₀| ≤ R_T + 1 := by
          intro s hs
          by_cases hlt : s < t_star
          · by_contra hgt
            push Not at hgt
            have hSbad_bdd : BddBelow S_bad := ⟨0, fun _ hx ↦ hx.1.1⟩
            exact not_lt_of_ge
              (csInf_le hSbad_bdd (show s ∈ S_bad from ⟨⟨hs.1, hs.2.trans ht_mem.1.2⟩, hgt.le⟩))
              hlt
          · have heq : s = t_star := le_antisymm hs.2 (le_of_not_gt hlt)
            rw [heq]
            have hseq : Tendsto (fun n : ℕ ↦ t_star - min (t_star / 2) (1 / ((n : ℝ) + 1)))
                atTop (𝓝 t_star) := by
              have h0 : Tendsto (fun n : ℕ ↦ min (t_star / 2) (1 / ((n : ℝ) + 1)))
                  atTop (𝓝 0) := by
                simpa [min_eq_right (by positivity : (0 : ℝ) ≤ t_star / 2)] using
                  (tendsto_const_nhds (x := t_star / 2)).min
                    tendsto_one_div_add_atTop_nhds_zero_nat
              simpa using tendsto_const_nhds.sub h0
            have hbound_seq : ∀ n : ℕ,
                |Ψ (t_star - min (t_star / 2) (1 / ((n : ℝ) + 1))) η r₀| ≤ R_T + 1 := fun n ↦ by
              have hmin_pos : 0 < min (t_star / 2) (1 / ((n : ℝ) + 1)) := by positivity
              have hmin_le : min (t_star / 2) (1 / ((n : ℝ) + 1)) ≤ t_star / 2 := min_le_left _ _
              set u := t_star - min (t_star / 2) (1 / ((n : ℝ) + 1))
              have hu_mem : u ∈ Icc 0 T :=
                ⟨by linarith, (by linarith : u ≤ t_star).trans ht_mem.1.2⟩
              by_contra hgt
              push Not at hgt
              have hSbad_bdd : BddBelow S_bad := ⟨0, fun _ hx ↦ hx.1.1⟩
              have hle_inf := csInf_le hSbad_bdd (show u ∈ S_bad from ⟨hu_mem, hgt.le⟩)
              linarith
            have hlim := ((hΨ_cont_t t_star ht_mem.1).norm.tendsto).comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
                (Eventually.of_forall fun n ↦ ⟨by
                  have := min_le_left (t_star / 2) (1 / ((n : ℝ) + 1)); linarith,
                  (sub_le_self _ (by positivity)).trans ht_mem.1.2⟩))
            exact le_of_tendsto' hlim hbound_seq
        have hflow_int := ODE.nonautFlow_eq_integral ⟨le_rfl, hT.le⟩ (hVc_slice_cont η) (hVc_lip η)
          r₀ ht_mem.1
        have ht_ge : R_T + 1 ≤ |ODE.nonautFlow (fun t ↦ V_cut t η) 0 T 0 r₀ t_star| := ht_mem.2
        rw [hflow_int] at ht_ge
        have hint_le : |∫ s in (0 : ℝ)..t_star, V_cut s η (Ψ s η r₀)| ≤
            B₀ * (∫ p : P × ℝ, |f₀ p.1 p.2|) * t_star := by
          rw [← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le
            (g := fun _ ↦ B₀ * (∫ p : P × ℝ, |f₀ p.1 p.2|)) ht_mem.1.1
            (Eventually.of_forall fun s hs ↦ ?_) continuousOn_const.intervalIntegrable).trans ?_
          · have hs_mem : s ∈ Icc 0 t_star := ⟨hs.1.le, hs.2⟩
            have hs_T : s ∈ Icc 0 T := ⟨hs_mem.1, hs_mem.2.trans ht_mem.1.2⟩
            rw [Real.norm_eq_abs, hVcut_agree s hs_T η (Or.inl hη) (Ψ s η r₀)
              ((h_all_le s hs_mem).trans (by linarith))]
            exact hdrift_bnd s hs_T (Ψ s η r₀)
          · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
        have habs_tot : |r₀ + ∫ s in (0 : ℝ)..t_star, V_cut s η (Ψ s η r₀)| ≤ R_T := by
          calc |r₀ + ∫ s in (0 : ℝ)..t_star, V_cut s η (Ψ s η r₀)|
            _ ≤ |r₀| + |∫ s in (0 : ℝ)..t_star, V_cut s η (Ψ s η r₀)| := abs_add_le _ _
            _ ≤ R₀ + B₀ * (∫ p : P × ℝ, |f₀ p.1 p.2|) * t_star := add_le_add hr₀_abs hint_le
            _ ≤ R₀ + B₀ * (∫ p : P × ℝ, |f₀ p.1 p.2|) * T := by
                gcongr; exact ht_mem.1.2
            _ = R_T := hRT_eq.symm
        linarith [ht_ge]
      have hflow_int := ODE.nonautFlow_eq_integral ⟨le_rfl, hT.le⟩ (hVc_slice_cont η) (hVc_lip η)
        r₀ ht
      dsimp only [Ψ]
      rw [hflow_int]
      have hint_le :
          |∫ s in (0 : ℝ)..t, V_cut s η (ODE.nonautFlow (fun τ y ↦ V_cut τ η y) 0 T 0 r₀ s)| ≤
          B₀ * (∫ p : P × ℝ, |f₀ p.1 p.2|) * t := by
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le
          (g := fun _ ↦ B₀ * (∫ p : P × ℝ, |f₀ p.1 p.2|)) ht.1
          (Eventually.of_forall fun s hs ↦ ?_) continuousOn_const.intervalIntegrable).trans ?_
        · have hs_T : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
          rw [Real.norm_eq_abs, hVcut_agree s hs_T η (Or.inl hη) (Ψ s η r₀)
            ((hΨ_lt s hs_T).le.trans (by linarith))]
          exact hdrift_bnd s hs_T (Ψ s η r₀)
        · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
      calc |r₀ + ∫ s in (0 : ℝ)..t, V_cut s η (ODE.nonautFlow (fun τ y ↦ V_cut τ η y) 0 T 0 r₀ s)|
        _ ≤ |r₀| +
            |∫ s in (0 : ℝ)..t, V_cut s η (ODE.nonautFlow (fun τ y ↦ V_cut τ η y) 0 T 0 r₀ s)| :=
            abs_add_le _ _
        _ ≤ R₀ + B₀ * (∫ p : P × ℝ, |f₀ p.1 p.2|) * t := add_le_add hr₀_abs hint_le
        _ ≤ R₀ + B₀ * (∫ p : P × ℝ, |f₀ p.1 p.2|) * T := by gcongr; exact ht.2
        _ = R_T := hRT_eq.symm
    have hΨ_eq_Φ : EqOn (fun q : ℝ × P × ℝ ↦ Ψ q.1 q.2.1 q.2.2)
        (fun q : ℝ × P × ℝ ↦ Φ q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ S₀) := by
      refine hΦ_uniq Ψ (hΨ_joint_cont.mono (prod_mono le_rfl (subset_univ _))) hΨ_bd
        fun t ht η hη r₀ hr₀ ↦ ?_
      dsimp only [Ψ]
      rw [ODE.nonautFlow_eq_integral ⟨le_rfl, hT.le⟩ (hVc_slice_cont η) (hVc_lip η) r₀ ht]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs_T : s ∈ Icc 0 T := uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht hs
      rw [hVcut_agree s hs_T η (Or.inl hη) (Ψ s η r₀)
        ((hΨ_bd s hs_T η hη r₀ hr₀).trans (by linarith)), hdrift_eq s hs_T η (Ψ s η r₀)]
    intro t ht η r
    refine ⟨fun hnot ↦ ?_, ?_⟩
    · by_contra hne
      let r₀ := backwardChar V_cut T t η r
      have hinv : Ψ t η r₀ = r :=
        nonautFlow_zero_backwardChar ht (hVc_slice_cont η) (hVcut_lip_η η) r
      have ht1 := htrans t ht η r₀
      rw [hinv] at ht1
      have hf₀_ne : f₀ η r₀ ≠ 0 := by
        rw [← ht1]; exact mul_ne_zero hne (hJf_pos t ht η r₀).ne'
      have hmem0 : η ∈ K_P ∧ |r₀| ≤ R₀ := by
        by_contra hnot0; exact hf₀_ne (hf₀_supp η r₀ hnot0)
      have hr_le : |r| ≤ R_T := by
        rw [← hinv]; exact hΨ_bd t ht η hmem0.1 r₀ (abs_le.mp hmem0.2)
      exact hnot ⟨hmem0.1, hr_le⟩
    · rw [hdrift_eq t ht η r]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      by_cases hp : p ∈ S₀
      · have heq := hΨ_eq_Φ (show (t, p) ∈ Icc 0 T ×ˢ S₀ from ⟨ht, hp⟩)
        dsimp only at heq ⊢; rw [heq]
      · dsimp only; rw [hf₀_supp p.1 p.2 fun ⟨h1, h2⟩ ↦ hp ⟨h1, abs_le.mp h2⟩, mul_zero, mul_zero]
  obtain ⟨hVg₁_cd, hVg₁_deriv_cd⟩ := nonlocalDrift_contDiffOn_of_classical hK hT hg₁
  obtain ⟨V_cut, L_cut, _, hVcut_cd, hVcut_deriv_cd, hVcut_lip, hVcut_agree, _⟩ :=
    exists_smooth_cutoff_vel hK_P (hR₀.trans hRT_ge) hVg₁_cd hVg₁_deriv_cd
  have hVc_slice_cont (η : P) :
      ContinuousOn (fun p : ℝ × ℝ ↦ V_cut p.1 η p.2) (Icc 0 T ×ˢ univ) :=
    hVcut_cd.continuousOn.comp
      (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
      fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hVc_slice_smooth (η : P) (τ : ℝ) (hτ : τ ∈ Icc 0 T) : ContDiff ℝ 1 (V_cut τ η) :=
    contDiffOn_univ.mp (hVcut_cd.comp
      ((contDiff_const (c := τ)).prodMk ((contDiff_const (c := η)).prodMk contDiff_id)).contDiffOn
      fun _ _ ↦ ⟨hτ, mem_univ _⟩)
  have hVc_slice_deriv_cont (η : P) :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (V_cut p.1 η) p.2) (Icc 0 T ×ˢ univ) :=
    hVcut_deriv_cd.continuousOn.comp
      (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
      fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hVcut_lip_η (η : P) (τ : ℝ) (hτ : τ ∈ Icc 0 T) (r₁ r₂ : ℝ) :
      |V_cut τ η r₁ - V_cut τ η r₂| ≤ L_cut * |r₁ - r₂| :=
    hVcut_lip τ hτ η r₁ r₂
  have hbox1 : ∀ t ∈ Icc 0 T, ∀ η r, (η, r) ∉ K_P ×ˢ Icc (-R_T) R_T → g₁ t η r = 0 :=
    fun t ht η r hnot ↦ (h_ident hg₁ t ht η r).1 fun ⟨h1, h2⟩ ↦ hnot ⟨h1, abs_le.mp h2⟩
  have hbox2 : ∀ t ∈ Icc 0 T, ∀ η r, (η, r) ∉ K_P ×ˢ Icc (-R_T) R_T → g₂ t η r = 0 :=
    fun t ht η r hnot ↦ (h_ident hg₂ t ht η r).1 fun ⟨h1, h2⟩ ↦ hnot ⟨h1, abs_le.mp h2⟩
  have hVcut_agree₂ : ∀ t ∈ Icc 0 T, ∀ η ∈ K_P, ∀ r : ℝ, |r| ≤ R_T + 1 →
      V_cut t η r = nonlocalDrift K g₂ t η r := fun t ht η hη r hr ↦ by
    rw [hVcut_agree t ht η hη r hr, (h_ident hg₁ t ht η r).2, (h_ident hg₂ t ht η r).2]
  intro t ht η r
  let r₀ := backwardChar V_cut T t η r
  have hinv : ODE.nonautFlow (fun τ y ↦ V_cut τ η y) 0 T 0 r₀ t = r :=
    nonautFlow_zero_backwardChar ht (hVc_slice_cont η) (hVcut_lip_η η) r
  have hid1 := classicalNonlocalTransportOn_transport_identity hK hT hg₁ (hR₀.trans hRT_ge) hbox1
    hVcut_cd hVcut_deriv_cd hVcut_lip hVcut_agree ht η r₀
  have hid2 := classicalNonlocalTransportOn_transport_identity hK hT hg₂ (hR₀.trans hRT_ge) hbox2
    hVcut_cd hVcut_deriv_cd hVcut_lip hVcut_agree₂ ht η r₀
  rw [hinv] at hid1 hid2
  have hJ_pos : 0 < deriv (fun y : ℝ ↦ ODE.nonautFlow (fun τ z ↦ V_cut τ η z) 0 T 0 y t) r₀ := by
    rw [deriv_nonautFlow_frozen_eq_exp ⟨le_rfl, hT.le⟩ ht (hVc_slice_cont η)
      (hVc_slice_smooth η) (hVc_slice_deriv_cont η) (hVcut_lip_η η) r₀]
    exact Real.exp_pos _
  exact mul_right_cancel₀ hJ_pos.ne' (hid1.trans hid2.symm)

/-- **Finite-horizon well-posedness** (`\label{thm:nt-existence}`(i)): for any $T > 0$ and any
compactly supported $C^1$ initial datum $f_0 \colon P \times \mathbb{R} \to \mathbb{R}$, there
exists a unique classical $C^1$ solution $f$ on $[0, T]$ to
$\partial_t f + \partial_r(a[f] f) = 0$ with $f(0, \cdot, \cdot) = f_0$. Moreover, $f$ remains
uniformly compactly supported in $K_P \times [-R_T, R_T]$ on $[0, T]$, and $f \ge 0$ whenever
$f_0 \ge 0$. -/
theorem exists_unique_classicalNonlocalTransportOn [FiniteDimensional ℝ P] [BorelSpace P]
    [IsFiniteMeasureOnCompacts (volume : Measure P)] {K : (P × ℝ) → (P × ℝ) → ℝ}
    (hK : HasNonlocalTransportKernelHyp K) {f₀ : P → ℝ → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀)) {K_P : Set P} (hK_P : IsCompact K_P)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hf₀_supp : ∀ η r, ¬(η ∈ K_P ∧ |r| ≤ R₀) → f₀ η r = 0)
    {T : ℝ} (hT : 0 < T) :
    ∃ f : ℝ → P → ℝ → ℝ, ∃ R_T : ℝ, R₀ ≤ R_T ∧
      IsClassicalNonlocalTransportOn K f f₀ (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ∀ η r, ¬(η ∈ K_P ∧ |r| ≤ R_T) → f t η r = 0) ∧
      ((∀ η r, 0 ≤ f₀ η r) → ∀ t ∈ Icc 0 T, ∀ η r, 0 ≤ f t η r) ∧
      ∀ g : ℝ → P → ℝ → ℝ,
        IsClassicalNonlocalTransportOn K g f₀ (Icc 0 T) →
        ∀ t ∈ Icc 0 T, ∀ η r, g t η r = f t η r := by
  obtain ⟨_, R_T, _, hRT_ge, _, _, Φ, hΦ_cont, hΦ_bd, hΦ_int, _⟩ :=
    exists_unique_characteristic_fixedPoint hK.1 hK.2.2 hf₀.continuous hK_P hR₀ hf₀_supp hT
  let S₀ : Set (P × ℝ) := K_P ×ˢ Icc (-R₀) R₀
  have hS₀_comp : IsCompact S₀ := hK_P.prod isCompact_Icc
  have hS₀_meas : MeasurableSet S₀ := hS₀_comp.measurableSet
  have : CompactSpace S₀ := isCompact_iff_compactSpace.mp hS₀_comp
  let μ₀ : Measure S₀ := (volume : Measure (P × ℝ)).comap Subtype.val
  have : IsFiniteMeasure μ₀ := ⟨by
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun s hs ↦ (MeasurableEmbedding.subtype_coe hS₀_meas).measurableSet_image.mpr hs)
      _ MeasurableSet.univ, Set.image_univ, Subtype.range_val]
    exact hS₀_comp.measure_lt_top⟩
  let V : ℝ → P → ℝ → ℝ := fun t η r ↦
    ∫ p : P × ℝ, K (η, r) (p.1, Φ t p.1 p.2) * f₀ p.1 p.2
  have hV_cont : ContinuousOn (fun q : ℝ × P × ℝ ↦ V q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_continuousAt.mpr fun q₀ ↦ ?_
    let Φ_sub : (Icc 0 T ×ˢ (univ : Set (P × ℝ))) × S₀ → ℝ := fun w ↦
      Φ w.1.1.1 w.2.1.1 w.2.1.2
    have hΦsub_cont : Continuous Φ_sub :=
      (continuousOn_iff_continuous_domRestrict.mp hΦ_cont).comp
        (Continuous.subtype_mk
          ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
            (continuous_subtype_val.comp continuous_snd))
          fun w ↦ ⟨w.1.2.1, w.2.2⟩)
    let G_int : (Icc 0 T ×ˢ (univ : Set (P × ℝ))) × S₀ → ℝ := fun w ↦
      K (w.1.1.2.1, w.1.1.2.2) (w.2.1.1, Φ_sub w) * f₀ w.2.1.1 w.2.1.2
    have hGint_cont : Continuous G_int :=
      (hK.1.continuous.comp
        (((continuous_fst.comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_fst))).prodMk
          (continuous_snd.comp (continuous_snd.comp
            (continuous_subtype_val.comp continuous_fst)))).prodMk
          ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
            hΦsub_cont))).mul
        (hf₀.continuous.comp (continuous_subtype_val.comp continuous_snd))
    let K_box : Set ((ℝ × P × ℝ) × S₀) := (Icc 0 T ×ˢ closedBall q₀.1.2 1) ×ˢ univ
    have hKbox_comp : IsCompact K_box :=
      (isCompact_Icc.prod (isCompact_closedBall q₀.1.2 1)).prod isCompact_univ
    have : CompactSpace K_box := isCompact_iff_compactSpace.mp hKbox_comp
    let f_embed : K_box → (Icc 0 T ×ˢ (univ : Set (P × ℝ))) × S₀ :=
      fun w ↦ (⟨w.1.1, ⟨w.2.1.1, mem_univ _⟩⟩, w.1.2)
    have hfemb_cont : Continuous f_embed :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk fun w ↦ ⟨w.2.1.1, mem_univ _⟩).prodMk
        (continuous_snd.comp continuous_subtype_val)
    obtain ⟨C_G, hCG⟩ := (isCompact_univ (X := K_box)).exists_bound_of_continuousOn
      (hGint_cont.comp hfemb_cont).continuousOn
    have hsub_eq : (Icc 0 T ×ˢ univ).domRestrict (fun q : ℝ × P × ℝ ↦ V q.1 q.2.1 q.2.2) =
        fun q : Icc 0 T ×ˢ (univ : Set (P × ℝ)) ↦ ∫ y : S₀, G_int (q, y) ∂μ₀ := by
      ext q
      change V q.1.1 q.1.2.1 q.1.2.2 = ∫ y : S₀, G_int (q, y) ∂μ₀
      dsimp only [V]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S₀) fun p hp ↦ by
        rw [hf₀_supp p.1 p.2 fun ⟨h1, h2⟩ ↦ hp ⟨h1, abs_le.mp h2⟩, mul_zero],
        ← integral_subtype hS₀_meas]
      rfl
    rw [hsub_eq]
    refine continuousAt_of_dominated (bound := fun _ : S₀ ↦ max C_G 0)
      (Eventually.of_forall fun q ↦
        (hGint_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ?_ (integrable_const _) (ae_of_all _ fun y ↦
        (hGint_cont.comp (continuous_id.prodMk continuous_const)).continuousAt)
    filter_upwards [Metric.closedBall_mem_nhds q₀ zero_lt_one] with q hq
    refine ae_of_all _ fun y ↦ ?_
    rw [Real.norm_eq_abs]
    have hq_dist : dist q.1.2 q₀.1.2 ≤ 1 := by
      rw [Metric.mem_closedBall, Subtype.dist_eq, Prod.dist_eq] at hq
      exact (le_max_right _ _).trans hq
    exact (hCG ⟨(q.1, y), ⟨⟨q.2.1, Metric.mem_closedBall.mpr hq_dist⟩, mem_univ _⟩⟩
      (mem_univ _)).trans (le_max_left _ _)
  have hΦ_deriv : ∀ t ∈ Icc 0 T, ∀ η ∈ K_P, ∀ r₀ ∈ Icc (-R₀) R₀,
      HasDerivWithinAt (fun s : ℝ ↦ Φ s η r₀) (V t η (Φ t η r₀)) (Icc 0 T) t := by
    intro t ht η hη r₀ hr₀
    let g_s : ℝ → ℝ := fun s ↦
      V (projIcc 0 T hT.le s) η (Φ (projIcc 0 T hT.le s) η r₀)
    have hgs_cont : Continuous g_s := by
      have hΦ_s : Continuous (fun s : ℝ ↦ Φ (projIcc 0 T hT.le s) η r₀) :=
        hΦ_cont.comp_continuous
          ((continuous_subtype_val.comp (continuous_projIcc (h := hT.le))).prodMk
            (continuous_const.prodMk continuous_const))
          fun s ↦ ⟨(projIcc 0 T hT.le s).2, ⟨hη, hr₀⟩⟩
      have hp : Continuous (fun s : ℝ ↦
          ((projIcc 0 T hT.le s : ℝ), η, Φ (projIcc 0 T hT.le s) η r₀)) :=
        (continuous_subtype_val.comp (continuous_projIcc (h := hT.le))).prodMk
          (continuous_const.prodMk hΦ_s)
      exact hV_cont.comp_continuous hp fun s ↦ ⟨(projIcc 0 T hT.le s).2, mem_univ _⟩
    have hprim :=
      ((hgs_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add r₀).hasDerivWithinAt
        (s := Icc 0 T)
    simp only [g_s, projIcc_of_mem hT.le ht] at hprim
    refine hprim.congr_of_eventuallyEq
      (Eventually.mono self_mem_nhdsWithin fun s hs ↦ ?_) ?_
    · dsimp only
      rw [hΦ_int s hs η hη r₀ hr₀]
      congr 1
      exact intervalIntegral.integral_congr fun u hu ↦ by
        rw [projIcc_of_mem hT.le (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hs hu)]
    · rw [hΦ_int t ht η hη r₀ hr₀]
      congr 1
      exact intervalIntegral.integral_congr fun u hu ↦ by
        rw [projIcc_of_mem hT.le (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht hu)]
  have hV_cd : ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ V q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ) :=
    contDiffOn_kernel_flow_integral hT hK_P hf₀.continuous hf₀_supp hΦ_cont hV_cont hΦ_deriv hK.1
  have hV_deriv_cd :
      ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ deriv (fun y : ℝ ↦ V q.1 q.2.1 y) q.2.2)
        (Icc 0 T ×ˢ univ) := by
    refine (contDiffOn_kernel_flow_integral hT hK_P hf₀.continuous hf₀_supp hΦ_cont hV_cont
      hΦ_deriv hK.2.1).congr fun q hq ↦ ?_
    have hΦ_slice : ContinuousOn (Function.uncurry (Φ q.1)) S₀ :=
      hΦ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨hq.1, hp⟩
    exact
      (hasDerivAt_kernel_integral_r hK.1 hf₀.continuous hK_P hf₀_supp hΦ_slice q.2.1 q.2.2).deriv
  obtain ⟨V_cut, L_cut, _, hVcut_cd, hVcut_deriv_cd, hVcut_lip, hVcut_agree, hVcut_supp⟩ :=
    exists_smooth_cutoff_vel hK_P (hR₀.trans hRT_ge) hV_cd hV_deriv_cd
  have hVc_slice_cont (η : P) :
      ContinuousOn (fun p : ℝ × ℝ ↦ V_cut p.1 η p.2) (Icc 0 T ×ˢ univ) :=
    hVcut_cd.continuousOn.comp
      (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
      fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hVc_slice_smooth (η : P) (τ : ℝ) (hτ : τ ∈ Icc 0 T) : ContDiff ℝ 1 (V_cut τ η) :=
    contDiffOn_univ.mp (hVcut_cd.comp
      ((contDiff_const (c := τ)).prodMk ((contDiff_const (c := η)).prodMk contDiff_id)).contDiffOn
      fun _ _ ↦ ⟨hτ, mem_univ _⟩)
  have hVc_slice_deriv_cont (η : P) :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (V_cut p.1 η) p.2) (Icc 0 T ×ˢ univ) :=
    hVcut_deriv_cd.continuousOn.comp
      (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
      fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hVcut_lip_η (η : P) (τ : ℝ) (hτ : τ ∈ Icc 0 T) (r₁ r₂ : ℝ) :
      |V_cut τ η r₁ - V_cut τ η r₂| ≤ L_cut * |r₁ - r₂| := hVcut_lip τ hτ η r₁ r₂
  have hVc_lip (η : P) (τ : ℝ) (hτ : τ ∈ Icc 0 T) (r₁ r₂ : ℝ) :
      ‖V_cut τ η r₁ - V_cut τ η r₂‖ ≤ L_cut * ‖r₁ - r₂‖ := by
    simpa only [Real.norm_eq_abs] using hVcut_lip τ hτ η r₁ r₂
  have hΦ_eq_flow {t : ℝ} (ht : t ∈ Icc 0 T) {η : P} (hη : η ∈ K_P) {r₀ : ℝ}
      (hr₀ : r₀ ∈ Icc (-R₀) R₀) :
      Φ t η r₀ = ODE.nonautFlow (fun τ y ↦ V_cut τ η y) 0 T 0 r₀ t := by
    have hΦ_line : ContinuousOn (fun s : ℝ ↦ Φ s η r₀) (Icc 0 T) :=
      hΦ_cont.comp (f := fun s : ℝ ↦ (s, (η, r₀)))
        (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, ⟨hη, hr₀⟩⟩
    refine ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, hT.le⟩ (hVc_slice_cont η) (hVc_lip η)
      hΦ_line
      (by rw [hΦ_int 0 ⟨le_rfl, hT.le⟩ η hη r₀ hr₀, intervalIntegral.integral_same, add_zero])
      (fun s hs ↦ ?_) ht
    have hs_mem : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
    have hd := (hΦ_deriv s hs_mem η hη r₀ hr₀).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    rw [hVcut_agree s hs_mem η hη (Φ s η r₀)
      ((hΦ_bd s hs_mem η hη r₀ hr₀).trans (by linarith))]
    exact hd
  let r₀_fn : ℝ → P → ℝ → ℝ := fun t η r ↦ backwardChar V_cut T t η r
  let J_fn : ℝ → P → ℝ → ℝ := fun t η r ↦ deriv (fun y : ℝ ↦ backwardChar V_cut T t η y) r
  have hr₀_cd : ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ r₀_fn q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ) :=
    contDiffOn_backwardChar hT hVcut_cd.continuousOn
      (fun t ht ↦
        hVcut_cd.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ ↦ ⟨ht, mem_univ _⟩)
      (continuousOn_fderiv_space_of_contDiffOn hT hVcut_cd) hVcut_supp
  have hJ_cd : ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ J_fn q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ) :=
    contDiffOn_deriv_backwardChar hT hVcut_cd.continuousOn hVcut_cd hVcut_deriv_cd hVcut_supp
  let f : ℝ → P → ℝ → ℝ := fun t η r ↦ f₀ η (r₀_fn t η r) * J_fn t η r
  have hf_cd : ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ f q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ) :=
    (hf₀.comp_contDiffOn ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk hr₀_cd)).mul hJ_cd
  have hf_init : ∀ η r, f 0 η r = f₀ η r := fun η r ↦ by
    have hr0 : (fun y : ℝ ↦ backwardChar V_cut T 0 η y) = id := funext fun y ↦
      backwardChar_zero V_cut hT.le η y
    dsimp only [f, J_fn, r₀_fn]
    rw [hr0, deriv_id r, mul_one, backwardChar_zero V_cut hT.le η r]
  have hf_box : ∀ t ∈ Icc 0 T, ∀ η r, ¬(η ∈ K_P ∧ |r| ≤ R_T) → f t η r = 0 := by
    intro t ht η r hnot
    by_contra hne
    have hf₀_ne : f₀ η (r₀_fn t η r) ≠ 0 := left_ne_zero_of_mul hne
    have hmem0 : η ∈ K_P ∧ |r₀_fn t η r| ≤ R₀ := by
      by_contra hnot0; exact hf₀_ne (hf₀_supp η (r₀_fn t η r) hnot0)
    have hflow := hΦ_eq_flow ht hmem0.1 (abs_le.mp hmem0.2)
    rw [nonautFlow_zero_backwardChar ht (hVc_slice_cont η) (hVcut_lip_η η) r] at hflow
    have hr_le : |r| ≤ R_T := by
      rw [← hflow]; exact hΦ_bd t ht η hmem0.1 (r₀_fn t η r) (abs_le.mp hmem0.2)
    exact hnot ⟨hmem0.1, hr_le⟩
  have hdrift_eq (t : ℝ) (ht : t ∈ Icc 0 T) (η : P) (r : ℝ) :
      nonlocalDrift K f t η r = V t η r := by
    have h_int_left : Integrable (fun p : P × ℝ ↦ K (η, r) p * f t p.1 p.2) volume := by
      have hc : Continuous (fun p : P × ℝ ↦ K (η, r) p * f t p.1 p.2) :=
        (hK.1.continuous.comp (continuous_const.prodMk continuous_id)).mul
          (hf_cd.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
            fun _ ↦ ⟨ht, mem_univ _⟩)
      exact hc.integrable_of_hasCompactSupport
        (HasCompactSupport.intro (hK_P.prod isCompact_Icc) fun p hp ↦ by
          rw [hf_box t ht p.1 p.2 fun ⟨h1, h2⟩ ↦ hp ⟨h1, abs_le.mp h2⟩, mul_zero])
    have h_int_right :
        Integrable (fun p : P × ℝ ↦ K (η, r) (p.1, Φ t p.1 p.2) * f₀ p.1 p.2) volume := by
      have hflow_c : Continuous (fun p : P × ℝ ↦
          ODE.nonautFlow (fun τ y ↦ V_cut τ p.1 y) 0 T 0 p.2 t) :=
        (continuousOn_forwardFlow hT hVcut_cd hVcut_supp).comp_continuous
          (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, mem_univ _⟩
      have hc : Continuous (fun p : P × ℝ ↦
          K (η, r) (p.1, ODE.nonautFlow (fun τ y ↦ V_cut τ p.1 y) 0 T 0 p.2 t) * f₀ p.1 p.2) :=
        (hK.1.continuous.comp (continuous_const.prodMk (continuous_fst.prodMk hflow_c))).mul
          hf₀.continuous
      have hint_flow : Integrable (fun p : P × ℝ ↦
          K (η, r) (p.1, ODE.nonautFlow (fun τ y ↦ V_cut τ p.1 y) 0 T 0 p.2 t) * f₀ p.1 p.2)
          volume :=
        hc.integrable_of_hasCompactSupport
          (HasCompactSupport.intro hS₀_comp fun p hp ↦ by
            rw [hf₀_supp p.1 p.2 fun ⟨h1, h2⟩ ↦ hp ⟨h1, abs_le.mp h2⟩, mul_zero])
      refine hint_flow.congr (ae_of_all _ fun p ↦ ?_)
      by_cases hp : p ∈ S₀
      · dsimp only; rw [hΦ_eq_flow ht hp.1 hp.2]
      · dsimp only; rw [hf₀_supp p.1 p.2 fun ⟨h1, h2⟩ ↦ hp ⟨h1, abs_le.mp h2⟩, mul_zero, mul_zero]
    dsimp only [V]
    rw [nonlocalDrift_apply, Measure.volume_eq_prod,
      MeasureTheory.integral_prod (fun p : P × ℝ ↦ K (η, r) p * f t p.1 p.2) h_int_left,
      MeasureTheory.integral_prod
        (fun p : P × ℝ ↦ K (η, r) (p.1, Φ t p.1 p.2) * f₀ p.1 p.2) h_int_right]
    refine integral_congr_ae (ae_of_all _ fun η' ↦ ?_)
    have hcov := integral_comp_backwardChar_mul_deriv ht (hVc_slice_cont η')
      (hVc_slice_smooth η') (hVc_slice_deriv_cont η') (hVcut_lip_η η')
      (fun y : ℝ ↦ K (η, r) (η', ODE.nonautFlow (fun τ z ↦ V_cut τ η' z) 0 T 0 y t) * f₀ η' y)
    have hrhs_eq : (∫ y : ℝ, K (η, r) (η', Φ t η' y) * f₀ η' y) =
        ∫ y : ℝ, K (η, r) (η', ODE.nonautFlow (fun τ z ↦ V_cut τ η' z) 0 T 0 y t) * f₀ η' y := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hmem : η' ∈ K_P ∧ y ∈ Icc (-R₀) R₀
      · dsimp only; rw [hΦ_eq_flow ht hmem.1 hmem.2]
      · dsimp only
        have hf0 : f₀ η' y = 0 := hf₀_supp η' y fun ⟨h1, h2⟩ ↦ hmem ⟨h1, abs_le.mp h2⟩
        simp [hf0]
    dsimp only
    rw [hrhs_eq, ← hcov]
    refine integral_congr_ae (ae_of_all _ fun r' ↦ ?_)
    dsimp only [f, r₀_fn, J_fn]
    rw [nonautFlow_zero_backwardChar ht (hVc_slice_cont η') (hVcut_lip_η η') r', mul_assoc]
  have hf_pde : ∀ t ∈ Icc 0 T, ∀ η r, ∃ dv : ℝ,
      HasDerivAt (fun y ↦ nonlocalDrift K f t η y * f t η y) dv r ∧
      HasDerivWithinAt (fun s ↦ f s η r) (-dv) (Icc 0 T) t := by
    intro t ht η r
    have hr₀_dt : HasDerivWithinAt (fun s ↦ r₀_fn s η r)
        (-(V_cut t η r * J_fn t η r)) (Icc 0 T) t :=
      hasDerivWithinAt_backwardChar_time ht (hVc_slice_cont η) (hVc_slice_smooth η)
        (hVc_slice_deriv_cont η) (hVcut_lip_η η) r
    have hJ_dt : HasDerivWithinAt (fun s ↦ J_fn s η r)
        (-(deriv (fun y : ℝ ↦ V_cut t η y * J_fn t η y) r)) (Icc 0 T) t := by
      have hVc_d1 (τ : ℝ) (hτ : τ ∈ Icc 0 T) : ContDiff ℝ 1 (deriv (V_cut τ η)) :=
        contDiffOn_univ.mp (hVcut_deriv_cd.comp
          ((contDiff_const (c := τ)).prodMk
            ((contDiff_const (c := η)).prodMk contDiff_id)).contDiffOn
          fun _ _ ↦ ⟨hτ, mem_univ _⟩)
      have hVc_d2 : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (V_cut p.1 η)) p.2)
          (Icc 0 T ×ˢ univ) := by
        let S_all : Set (ℝ × P × ℝ) := Icc 0 T ×ˢ univ
        have hSall_uniq : UniqueDiffOn ℝ S_all := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
        have hfd_cont : ContinuousOn (fun p : ℝ × ℝ ↦
            fderivWithin ℝ (fun z : ℝ × P × ℝ ↦ deriv (fun y : ℝ ↦ V_cut z.1 z.2.1 y) z.2.2)
              S_all (p.1, η, p.2)) (Icc 0 T ×ˢ univ) :=
          (hVcut_deriv_cd.continuousOn_fderivWithin hSall_uniq le_rfl).comp
            (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
            fun p hp ↦ ⟨hp.1, mem_univ _⟩
        refine (hfd_cont.clm_apply
          (continuousOn_const (c := ((0 : ℝ), ((0 : P), (1 : ℝ)))))).congr
          fun p hp ↦ ?_
        have h1 :
            HasFDerivWithinAt (fun z : ℝ × P × ℝ ↦ deriv (fun y : ℝ ↦ V_cut z.1 z.2.1 y) z.2.2)
              (fderivWithin ℝ (fun z : ℝ × P × ℝ ↦ deriv (fun y : ℝ ↦ V_cut z.1 z.2.1 y) z.2.2)
                S_all (p.1, η, p.2)) S_all (p.1, η, p.2) :=
          (hVcut_deriv_cd.differentiableOn one_ne_zero (p.1, η, p.2)
            ⟨hp.1, mem_univ _⟩).hasFDerivWithinAt
        have hline : HasFDerivAt (fun w : ℝ ↦ (p.1, η, w))
            ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] P).prod (ContinuousLinearMap.id ℝ ℝ))) p.2 :=
          (hasFDerivAt_const p.1 p.2).prodMk
            ((hasFDerivAt_const η p.2).prodMk (hasFDerivAt_id p.2))
        have hcomp := (h1.comp_hasFDerivAt p.2 hline
          (Filter.Eventually.of_forall fun _ ↦
            show (p.1, η, _) ∈ S_all from ⟨hp.1, mem_univ _⟩)).hasDerivAt
        simpa [ContinuousLinearMap.comp_apply, Function.comp_def] using hcomp.deriv
      exact hasDerivWithinAt_jacobian_time hT ht (hVc_slice_cont η) (hVc_slice_smooth η)
        (hVc_slice_deriv_cont η) hVc_d1 hVc_d2 (hVcut_lip_η η) r
    have hf₀_slice : ContDiff ℝ 1 (f₀ η) :=
      hf₀.comp (contDiff_const.prodMk contDiff_id)
    have hf₀_dt : HasDerivWithinAt (fun s ↦ f₀ η (r₀_fn s η r))
        (deriv (f₀ η) (r₀_fn t η r) * (-(V_cut t η r * J_fn t η r))) (Icc 0 T) t :=
      (hasDerivAt_of_contDiff1_real hf₀_slice (r₀_fn t η r)).comp_hasDerivWithinAt t hr₀_dt
    have hf_dt : HasDerivWithinAt (fun s ↦ f s η r)
        (deriv (f₀ η) (r₀_fn t η r) * (-(V_cut t η r * J_fn t η r)) * J_fn t η r +
          f₀ η (r₀_fn t η r) * (-(deriv (fun y : ℝ ↦ V_cut t η y * J_fn t η y) r)))
        (Icc 0 T) t :=
      hf₀_dt.mul hJ_dt
    by_cases hmem : η ∈ K_P ∧ |r| ≤ R_T
    · have hJ_slice : ContDiff ℝ 1 (J_fn t η) :=
        contDiffOn_univ.mp (hJ_cd.comp
          ((contDiff_const (c := t)).prodMk
            ((contDiff_const (c := η)).prodMk contDiff_id)).contDiffOn
          fun _ _ ↦ ⟨ht, mem_univ _⟩)
      have hr₀_slice : ContDiff ℝ 1 (r₀_fn t η) :=
        contDiffOn_univ.mp (hr₀_cd.comp
          ((contDiff_const (c := t)).prodMk
            ((contDiff_const (c := η)).prodMk contDiff_id)).contDiffOn
          fun _ _ ↦ ⟨ht, mem_univ _⟩)
      have hd_prod : HasDerivAt (fun y : ℝ ↦ V_cut t η y * f t η y)
          (deriv (fun y : ℝ ↦ V_cut t η y * J_fn t η y) r * f₀ η (r₀_fn t η r) +
            (V_cut t η r * J_fn t η r) * (deriv (f₀ η) (r₀_fn t η r) * J_fn t η r)) r := by
        have h1 : HasDerivAt (fun y : ℝ ↦ (V_cut t η y * J_fn t η y) * f₀ η (r₀_fn t η y))
            (deriv (fun y : ℝ ↦ V_cut t η y * J_fn t η y) r * f₀ η (r₀_fn t η r) +
              (V_cut t η r * J_fn t η r) * (deriv (f₀ η) (r₀_fn t η r) * J_fn t η r)) r :=
          (hasDerivAt_of_contDiff1_real ((hVc_slice_smooth η t ht).mul hJ_slice) r).mul
            ((hasDerivAt_of_contDiff1_real hf₀_slice (r₀_fn t η r)).comp r
              (hasDerivAt_of_contDiff1_real hr₀_slice r))
        exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp only [f]; ring)
      have hev_drift : (fun y : ℝ ↦ nonlocalDrift K f t η y * f t η y) =ᶠ[𝓝 r]
          (fun y : ℝ ↦ V_cut t η y * f t η y) := by
        have hr_ioo : r ∈ Ioo (-(R_T + 1)) (R_T + 1) := by
          have hb := abs_le.mp hmem.2; exact ⟨by linarith, by linarith⟩
        filter_upwards [isOpen_Ioo.mem_nhds hr_ioo] with y hy
        rw [hdrift_eq t ht η y, hVcut_agree t ht η hmem.1 y (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)]
      refine ⟨_, hd_prod.congr_of_eventuallyEq hev_drift, hf_dt.congr_deriv ?_⟩
      ring
    · have hev_zero_f : (fun y : ℝ ↦ f t η y) =ᶠ[𝓝 r] fun _ ↦ 0 := by
        by_cases hηP : η ∈ K_P
        · have hr_gt : R_T < |r| := lt_of_not_ge fun hle ↦ hmem ⟨hηP, hle⟩
          have hr_open : IsOpen {y : ℝ | R_T < |y|} := isOpen_lt continuous_const continuous_abs
          filter_upwards [hr_open.mem_nhds hr_gt] with y hy
          exact hf_box t ht η y fun hm ↦ not_lt_of_ge hm.2 hy
        · exact Eventually.of_forall fun y ↦ hf_box t ht η y fun hm ↦ hηP hm.1
      have hev_zero_prod : (fun y : ℝ ↦ nonlocalDrift K f t η y * f t η y) =ᶠ[𝓝 r] fun _ ↦ 0 := by
        filter_upwards [hev_zero_f] with y hy
        simp [hy]
      have hf_r0 : f t η r = 0 := hf_box t ht η r hmem
      have hf₀_r0 : f₀ η (r₀_fn t η r) = 0 := by
        have hJ_ne : J_fn t η r ≠ 0 :=
          (deriv_backwardChar_pos ht (hVc_slice_cont η) (hVc_slice_smooth η)
            (hVc_slice_deriv_cont η) (hVcut_lip_η η) r).ne'
        exact (mul_eq_zero.mp hf_r0).resolve_right hJ_ne
      have hd_f0 : deriv (f₀ η) (r₀_fn t η r) = 0 := by
        have hev_r0 : (fun y : ℝ ↦ f₀ η y) =ᶠ[𝓝 (r₀_fn t η r)] fun _ ↦ 0 := by
          by_cases hηP : η ∈ K_P
          · have hr0_gt : R₀ < |r₀_fn t η r| := by
              by_contra hle
              push Not at hle
              have hflow := hΦ_eq_flow ht hηP (abs_le.mp hle)
              rw [nonautFlow_zero_backwardChar ht (hVc_slice_cont η) (hVcut_lip_η η) r] at hflow
              have hr_le : |r| ≤ R_T := by
                rw [← hflow]; exact hΦ_bd t ht η hηP _ (abs_le.mp hle)
              exact hmem ⟨hηP, hr_le⟩
            have hr0_open : IsOpen {y : ℝ | R₀ < |y|} := isOpen_lt continuous_const continuous_abs
            filter_upwards [hr0_open.mem_nhds hr0_gt] with y hy
            exact hf₀_supp η y fun hm ↦ not_lt_of_ge hm.2 hy
          · exact Eventually.of_forall fun y ↦ hf₀_supp η y fun hm ↦ hηP hm.1
        exact hev_r0.deriv_eq.trans (deriv_const (r₀_fn t η r) 0)
      refine ⟨0, (hasDerivAt_const r 0).congr_of_eventuallyEq hev_zero_prod, ?_⟩
      rw [neg_zero]
      refine hf_dt.congr_deriv ?_
      rw [hf₀_r0, hd_f0]; ring
  have hsol : IsClassicalNonlocalTransportOn K f f₀ (Icc 0 T) :=
    ⟨⟨le_rfl, hT.le⟩, ⟨0, ⟨le_rfl, hT.le⟩, T, ⟨hT.le, le_rfl⟩, hT.ne⟩, convex_Icc 0 T,
      hf_cd, hf_init, fun J hJ _ ↦ ⟨K_P ×ˢ Icc (-R_T) R_T, hK_P.prod isCompact_Icc,
        fun t ht η r hnot ↦ hf_box t (hJ ht) η r fun ⟨h1, h2⟩ ↦ hnot ⟨h1, abs_le.mp h2⟩⟩,
      hf_pde⟩
  refine ⟨f, R_T, hRT_ge, hsol, hf_box, fun hf₀_nn t ht η r ↦ ?_,
    fun g hg t ht η r ↦ classicalNonlocalTransportOn_eq_of_eq hK hf₀ hK_P hR₀ hf₀_supp hT hg hsol
      t ht η r⟩
  exact mul_nonneg (hf₀_nn η (r₀_fn t η r))
    (deriv_backwardChar_pos ht (hVc_slice_cont η) (hVc_slice_smooth η)
      (hVc_slice_deriv_cont η) (hVcut_lip_η η) r).le

/-- **Global-in-time well-posedness** (`\label{thm:nt-existence}`(ii)): under
`HasNonlocalTransportKernelHyp K`, for every compactly supported $C^1$ initial datum
$f_0 \colon P \times \mathbb{R} \to \mathbb{R}$, there exists a unique global-in-time classical
$C^1$ solution $f$ on $[0, \infty)$ to $\partial_t f + \partial_r(a[f] f) = 0$ with
$f(0, \cdot, \cdot) = f_0$, and $f \ge 0$ everywhere whenever $f_0 \ge 0$. -/
theorem exists_unique_globalClassicalNonlocalTransport [FiniteDimensional ℝ P] [BorelSpace P]
    [IsFiniteMeasureOnCompacts (volume : Measure P)] {K : (P × ℝ) → (P × ℝ) → ℝ}
    (hK : HasNonlocalTransportKernelHyp K) {f₀ : P → ℝ → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀)) {K_P : Set P} (hK_P : IsCompact K_P)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hf₀_supp : ∀ η r, ¬(η ∈ K_P ∧ |r| ≤ R₀) → f₀ η r = 0) :
    ∃ f : ℝ → P → ℝ → ℝ,
      IsGlobalClassicalNonlocalTransport K f f₀ ∧
      ((∀ η r, 0 ≤ f₀ η r) → ∀ t : ℝ, 0 ≤ t → ∀ η r, 0 ≤ f t η r) ∧
      ∀ g : ℝ → P → ℝ → ℝ,
        IsGlobalClassicalNonlocalTransport K g f₀ →
        ∀ t : ℝ, 0 ≤ t → ∀ η r, g t η r = f t η r := by
  classical
  have hex_n (n : ℕ) := exists_unique_classicalNonlocalTransportOn hK hf₀ hK_P hR₀ hf₀_supp
    (by positivity : (0 : ℝ) < (n : ℝ) + 1)
  let f_n : ℕ → ℝ → P → ℝ → ℝ := fun n ↦ Classical.choose (hex_n n)
  let R_n : ℕ → ℝ := fun n ↦ Classical.choose (Classical.choose_spec (hex_n n))
  have hspec_n (n : ℕ) := Classical.choose_spec (Classical.choose_spec (hex_n n))
  have hsol_n (n : ℕ) := (hspec_n n).2.1
  have hsupp_n (n : ℕ) := (hspec_n n).2.2.1
  have hpos_n (n : ℕ) := (hspec_n n).2.2.2.1
  have huniq_n (n : ℕ) := (hspec_n n).2.2.2.2
  have hrestrict_sol {T₁ : ℝ} (hT₁ : 0 < T₁) {I : Set ℝ} (hsub : Icc 0 T₁ ⊆ I)
      {g : ℝ → P → ℝ → ℝ} (hg : IsClassicalNonlocalTransportOn K g f₀ I) :
      IsClassicalNonlocalTransportOn K g f₀ (Icc 0 T₁) := by
    obtain ⟨_, _, _, hg_cd, hg_init, hg_supp, hg_pde⟩ := hg
    refine ⟨⟨le_rfl, hT₁.le⟩, ⟨0, ⟨le_rfl, hT₁.le⟩, T₁, ⟨hT₁.le, le_rfl⟩, hT₁.ne⟩,
      convex_Icc 0 T₁, hg_cd.mono (prod_mono hsub le_rfl), hg_init,
      fun J hJ hJc ↦ hg_supp J (hJ.trans hsub) hJc, fun t ht η r ↦ ?_⟩
    obtain ⟨dv, hdv_r, hdv_t⟩ := hg_pde t (hsub ht) η r
    exact ⟨dv, hdv_r, hdv_t.mono hsub⟩
  have hcompat {m n : ℕ} (hmn : m ≤ n) {t : ℝ} (ht : t ∈ Icc 0 ((m : ℝ) + 1)) (η : P) (r : ℝ) :
      f_n n t η r = f_n m t η r := by
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact huniq_n m (f_n n) (hrestrict_sol (by positivity) (Icc_subset_Icc_right hle) (hsol_n n))
      t ht η r
  let f : ℝ → P → ℝ → ℝ := fun t η r ↦ f_n ⌊max t 0⌋₊ t η r
  have hf_agree (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 ((n : ℝ) + 1)) (η : P) (r : ℝ) :
      f t η r = f_n n t η r := by
    let m := ⌊max t 0⌋₊
    have hm_mem : t ∈ Icc 0 ((m : ℝ) + 1) := by
      refine ⟨ht.1, ?_⟩
      have hmax : max t 0 = t := max_eq_left ht.1
      have hlt : t < (m : ℝ) + 1 := by
        dsimp only [m]; rw [hmax]; exact Nat.lt_floor_add_one t
      exact hlt.le
    rcases le_total m n with hmn | hnm
    · exact (hcompat hmn hm_mem η r).symm
    · exact hcompat hnm ht η r
  have hf_cd : ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ f q.1 q.2.1 q.2.2) (Ici 0 ×ˢ univ) := by
    intro q₀ hq₀
    let n : ℕ := ⌊q₀.1⌋₊ + 1
    have hq₀_lt : q₀.1 < (n : ℝ) + 1 := by
      have := Nat.lt_floor_add_one q₀.1; push_cast [n]; linarith
    have hopen : IsOpen ((Iio ((n : ℝ) + 1)) ×ˢ (univ : Set (P × ℝ))) := isOpen_Iio.prod isOpen_univ
    have hsub : (Ici (0 : ℝ) ×ˢ (univ : Set (P × ℝ))) ∩
        ((Iio ((n : ℝ) + 1)) ×ˢ (univ : Set (P × ℝ))) ⊆ Icc 0 ((n : ℝ) + 1) ×ˢ univ :=
      fun q hq ↦ ⟨⟨hq.1.1, hq.2.1.le⟩, mem_univ _⟩
    have hq₀_mem : q₀ ∈ Icc (0 : ℝ) ((n : ℝ) + 1) ×ˢ (univ : Set (P × ℝ)) :=
      ⟨⟨hq₀.1, hq₀_lt.le⟩, mem_univ _⟩
    have hcd_n := ((hsol_n n).2.2.2.1 q₀ hq₀_mem).congr
      (fun q hq ↦ hf_agree n hq.1 q.2.1 q.2.2) (hf_agree n hq₀_mem.1 q₀.2.1 q₀.2.2)
    exact (hcd_n.mono hsub).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hopen.mem_nhds ⟨hq₀_lt, mem_univ _⟩)))
  have hf_init : ∀ η r, f 0 η r = f₀ η r := fun η r ↦ by
    rw [hf_agree 0 ⟨le_rfl, by norm_num⟩ η r]
    exact (hsol_n 0).2.2.2.2.1 η r
  have hf_supp : ∀ J ⊆ Ici (0 : ℝ), IsCompact J → ∃ S : Set (P × ℝ), IsCompact S ∧
      ∀ t ∈ J, ∀ η r, (η, r) ∉ S → f t η r = 0 := by
    intro J hJ hJc
    by_cases hJ_ne : J.Nonempty
    · obtain ⟨B, hB⟩ := hJc.bddAbove
      let n : ℕ := ⌊max B 0⌋₊ + 1
      have hJ_sub : J ⊆ Icc 0 ((n : ℝ) + 1) := fun t ht ↦ by
        refine ⟨hJ ht, ?_⟩
        have htB : t ≤ max B 0 := (hB ht).trans (le_max_left _ _)
        have hlt : max B 0 < (⌊max B 0⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        push_cast [n]; linarith
      refine ⟨K_P ×ˢ Icc (-(R_n n)) (R_n n), hK_P.prod isCompact_Icc, fun t ht η r hnot ↦ ?_⟩
      rw [hf_agree n (hJ_sub ht) η r]
      exact hsupp_n n t (hJ_sub ht) η r fun ⟨h1, h2⟩ ↦ hnot ⟨h1, abs_le.mp h2⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hJ_ne
      exact ⟨∅, isCompact_empty, fun t ht ↦ by simp [hJ_ne] at ht⟩
  have ht_mem_n : ∀ {t : ℝ}, 0 ≤ t → t ∈ Icc 0 (((⌊t⌋₊ + 1 : ℕ) : ℝ) + 1) := fun {t} ht ↦
    ⟨ht, by have := Nat.lt_floor_add_one t; push_cast; linarith⟩
  have hf_pde : ∀ t ∈ Ici (0 : ℝ), ∀ η r, ∃ dv : ℝ,
      HasDerivAt (fun y ↦ nonlocalDrift K f t η y * f t η y) dv r ∧
      HasDerivWithinAt (fun s ↦ f s η r) (-dv) (Ici 0) t := by
    intro t ht η r
    let n : ℕ := ⌊t⌋₊ + 1
    have ht_lt : t < (n : ℝ) + 1 := by
      have := Nat.lt_floor_add_one t; push_cast [n]; linarith
    obtain ⟨dv, hdv_r, hdv_t⟩ := (hsol_n n).2.2.2.2.2.2 t (ht_mem_n ht) η r
    have hdrift_eq : (fun y : ℝ ↦ nonlocalDrift K f t η y * f t η y) =
        fun y : ℝ ↦ nonlocalDrift K (f_n n) t η y * f_n n t η y := funext fun y ↦ by
      simp only [nonlocalDrift_apply, hf_agree n (ht_mem_n ht)]
    refine ⟨dv, hdrift_eq ▸ hdv_r, ?_⟩
    have hnhds : Icc 0 ((n : ℝ) + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
      Filter.mem_of_superset
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds ht_lt)))
        fun s hs ↦ ⟨hs.1, hs.2.le⟩
    exact (hdv_t.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds fun s hs ↦ hf_agree n hs η r)
      (hf_agree n (ht_mem_n ht) η r)
  have hglobal : IsGlobalClassicalNonlocalTransport K f f₀ :=
    ⟨self_mem_Ici, ⟨0, self_mem_Ici, 1, zero_le_one, zero_ne_one⟩, convex_Ici 0,
      hf_cd, hf_init, hf_supp, hf_pde⟩
  refine ⟨f, hglobal, fun hf₀_nn t ht η r ↦ ?_, fun g hg t ht η r ↦ ?_⟩
  · rw [hf_agree (⌊t⌋₊ + 1) (ht_mem_n ht) η r]
    exact hpos_n (⌊t⌋₊ + 1) hf₀_nn t (ht_mem_n ht) η r
  · let n : ℕ := ⌊t⌋₊ + 1
    rw [hf_agree n (ht_mem_n ht) η r]
    exact huniq_n n g (hrestrict_sol (by positivity) Icc_subset_Ici_self hg) t (ht_mem_n ht) η r

end WellPosedness

end PaperLib.KineticTransport
