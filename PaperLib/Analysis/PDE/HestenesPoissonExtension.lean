/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import PaperLib.Analysis.EllipticPDE.DirichletLaplacian
import PaperLib.Analysis.FreeBoundary.SmoothDomain
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts
import PaperLib.Analysis.PDE.HestenesExtension
import PaperLib.Analysis.ParabolicInverseSource.MorsePhase
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Topology.UniformSpace.UniformEmbedding
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# `C²` Hestenes Reflection Extension of Dirichlet Poisson Solutions

This module constructs global `C²(ℝⁿ)` extensions of smooth-domain Dirichlet Poisson solutions
`u ∈ C^{2,1/2}(closure Ω) ∩ C₀(closure Ω)` solving `Δ u = ψ` in `Ω` for arbitrary compactly
supported smooth data `ψ ∈ 𝓓(Ω)` on any smooth bounded connected domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), under
standard Lean axioms.

In dimension `n = 1`, the domain is a bounded open interval `(a, b)` and an explicit double
antiderivative with an affine Dirichlet boundary corrector provides a global `C²` solution. In
dimensions `n ≥ 2`, a classical Schauder solution `u ∈ C^{2,1/2}(closure Ω)` from
`TauCeti.PDE.exists_dirichlet_laplacian_solution` is flattened along local smooth boundary graph
charts, shown to have uniformly continuous first and second derivatives on the flattened upper
half-box, extended across the boundary hyperplane via the three-point `C²` Hestenes reflection
`6 w(R₁ p) - 8 w(R₂ p) + 3 w(R₃ p)` with removable hyperplane differentiability
(`PaperLib.PDE.hasFDerivAt_of_continuousOn_of_ker_ne_zero`), and patched globally via a smooth
partition of unity.

## Main results

* `PaperLib.PDE.exists_contDiff_two_dirichlet_poisson_extension`: for any dimension `n ≥ 1`, any
  smooth bounded connected domain `Ω ⊆ ℝⁿ`, and any test function `ψ : 𝓓(⟨Ω, hΩ.isOpen⟩, ℝ)`, there
  exists a globally `C²` function `U : ℝⁿ → ℝ` vanishing on `frontier Ω` and satisfying `Δ U = ψ`
  throughout `Ω`.

## References

* M. R. Hestenes, *Extension of the range of a differentiable function*, Duke Math. J. **8**
  (1941), 183–192, DOI `10.1215/s0012-7094-41-00812-8`.
* R. T. Seeley, *Extension of $C^\infty$ functions defined in a half space*, Proc. Amer. Math. Soc.
  **15** (1964), 625–626, DOI `10.1090/s0002-9939-1964-0165392-8`.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Ch. 6 & 8, DOI `10.1007/978-3-642-61798-0`.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, Ch. 5 & 6,
  DOI `10.1090/gsm/019`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter Function MeasureTheory Metric Set Topology
open TauCeti (normalCylinder mem_normalCylinder)
open TauCeti.PDE (IsSmoothConnectedDomain)
open scoped ContDiff ENNReal InnerProductSpace Laplacian Manifold NNReal

section HestenesC2PoissonExtension

private lemma uniformContinuousOn_extend_closure {E F : Type*}
    [UniformSpace E] [UniformSpace F] [CompleteSpace F] [T0Space F] [Zero F]
    {f : E → F} {s : Set E} (hf : UniformContinuousOn f s) :
    ∃ g : E → F, ContinuousOn g (closure s) ∧ ∀ x ∈ s, g x = f x := by
  classical
  let S : Set E := closure s
  let s₀ : Set S := ((↑) : S → E) ⁻¹' s
  have hs₀_dense : Dense s₀ := by
    rw [dense_iff_closure_eq, eq_univ_iff_forall]
    intro x; rw [_root_.mem_closure_iff]; intro U hU hxU
    rw [isOpen_induced_iff] at hU; rcases hU with ⟨V, hV, rfl⟩
    obtain ⟨y, hyV, hys⟩ := _root_.mem_closure_iff.mp x.2 V hV hxU
    exact ⟨⟨y, subset_closure hys⟩, hyV, hys⟩
  have hφ_uc : UniformContinuous (fun p : s₀ ↦ (⟨p.1.1, p.2⟩ : s)) := by
    rw [(isUniformInducing_val s).uniformContinuous_iff]
    exact (uniformContinuous_subtype_val (p := (· ∈ S))).comp
      (uniformContinuous_subtype_val (p := (· ∈ s₀)))
  have hf₀_uc : UniformContinuous (fun p : s₀ ↦ f p.1.1) :=
    (uniformContinuousOn_iff_restrict.mp hf).comp hφ_uc
  let g₀ : S → F := hs₀_dense.extend (fun p : s₀ ↦ f p.1.1)
  let g : E → F := fun x ↦ if hx : x ∈ S then g₀ ⟨x, hx⟩ else 0
  refine ⟨g, ?_, fun x hx ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict,
      show S.domRestrict g = g₀ from funext fun x ↦ by simp [g, x.2]]
    exact (hs₀_dense.uniformContinuous_extend hf₀_uc).continuous
  · have hxS : x ∈ S := subset_closure hx
    simp only [g, hxS, ↓reduceDIte]
    exact hs₀_dense.extend_of_ind hf₀_uc ⟨⟨x, hxS⟩, hx⟩

private lemma bilinear_uniformContinuousOn_comp {X E₁ E₂ E₃ : Type*}
    [PseudoMetricSpace X] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {s : Set X} {f : X → E₁} {g : X → E₂} {Mf Mg : ℝ}
    (hf_uc : UniformContinuousOn f s) (hg_uc : UniformContinuousOn g s)
    (hf_bd : ∀ x ∈ s, ‖f x‖ ≤ Mf) (hg_bd : ∀ x ∈ s, ‖g x‖ ≤ Mg) :
    UniformContinuousOn (fun x ↦ B (f x) (g x)) s := by
  rw [Metric.uniformContinuousOn_iff_le] at hf_uc hg_uc ⊢
  intro ε hε
  let M : ℝ := (‖B‖ + 1) * (max Mf 0 + max Mg 0 + 1)
  have hM_pos : 0 < M := by positivity
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf_uc (ε / (2 * M)) (by positivity)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg_uc (ε / (2 * M)) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx y hy hxy ↦ ?_⟩
  have hx1 := h₁ x hx y hy (hxy.trans (min_le_left _ _))
  have hy2 := h₂ x hx y hy (hxy.trans (min_le_right _ _))
  have hdiff : B (f x) (g x) - B (f y) (g y) = B (f x - f y) (g x) + B (f y) (g x - g y) := by
    rw [map_sub, sub_apply, map_sub]; abel
  have hB1 : ‖B‖ * ‖g x‖ ≤ M := by
    have : ‖g x‖ ≤ max Mg 0 := (hg_bd x hx).trans (le_max_left _ _)
    dsimp only [M]; gcongr <;> linarith [le_max_right Mf 0]
  have hB2 : ‖B‖ * ‖f y‖ ≤ M := by
    have : ‖f y‖ ≤ max Mf 0 := (hf_bd y hy).trans (le_max_left _ _)
    dsimp only [M]; gcongr <;> linarith [le_max_right Mg 0]
  have hnorm1 : ‖B (f x - f y) (g x)‖ ≤ ε / 2 :=
    (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans <| by
        rw [← dist_eq_norm, mul_right_comm]
        exact (mul_le_mul hB1 hx1 dist_nonneg hM_pos.le).trans_eq (by field_simp [hM_pos.ne'])
  have hnorm2 : ‖B (f y) (g x - g y)‖ ≤ ε / 2 :=
    (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans <| by
        rw [← dist_eq_norm]
        exact (mul_le_mul hB2 hy2 dist_nonneg hM_pos.le).trans_eq (by field_simp [hM_pos.ne'])
  rw [dist_eq_norm, hdiff]; exact (norm_add_le _ _).trans (by linarith)

private lemma lipschitzOnWith_of_contDiff_of_isBounded
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {s : Set E} (hg : ContDiff ℝ 1 g) (hs : Bornology.IsBounded s) :
    ∃ K : ℝ≥0, LipschitzOnWith K g s := by
  obtain ⟨R, hR⟩ := hs.subset_ball (0 : E)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    ((hg.continuous_fderiv one_ne_zero).norm).continuousOn
  refine ⟨M.toNNReal, (Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun y _ ↦ hg.differentiable one_ne_zero y) (fun y hy ↦ ?_) (convex_ball 0 R)).mono hR⟩
  have hle : ‖fderiv ℝ g y‖ ≤ M := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM y (ball_subset_closedBall hy)
  rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hle.trans (Real.le_coe_toNNReal M)

private lemma continuousOn_if_fst_pos {E' F : Type*}
    [TopologicalSpace E'] [TopologicalSpace F] {s : Set (ℝ × E')} {f₁ f₂ : ℝ × E' → F}
    (hf₁ : ContinuousOn f₁ {p ∈ s | 0 ≤ p.1}) (hf₂ : ContinuousOn f₂ {p ∈ s | p.1 ≤ 0})
    (hmatch : ∀ p ∈ s, p.1 = 0 → f₁ p = f₂ p) :
    ContinuousOn (fun p ↦ if 0 < p.1 then f₁ p else f₂ p) s := by
  let f : ℝ × E' → F := fun p ↦ if 0 < p.1 then f₁ p else f₂ p
  let s₁ : Set (ℝ × E') := {p ∈ s | 0 ≤ p.1}
  let s₂ : Set (ℝ × E') := {p ∈ s | p.1 ≤ 0}
  have hs_eq : s = s₁ ∪ s₂ := Set.ext fun p ↦
    ⟨fun hp ↦ (le_total 0 p.1).imp (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩),
      by rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp⟩
  have hf_s1 : ContinuousOn f s₁ := hf₁.congr fun p hp ↦ by
    rcases lt_or_eq_of_le hp.2 with hgt | heq
    · simp [f, hgt]
    · simp only [f, ← heq, lt_self_iff_false, ↓reduceIte]; exact (hmatch p hp.1 heq.symm).symm
  have hf_s2 : ContinuousOn f s₂ := hf₂.congr fun p hp ↦ by simp [f, not_lt.mpr hp.2]
  intro p hp
  rw [ContinuousWithinAt, hs_eq, nhdsWithin_union, tendsto_sup]
  refine ⟨?_, ?_⟩
  · by_cases hp1 : p ∈ s₁
    · exact hf_s1 p hp1
    · have hempty : ∅ ∈ 𝓝[s₁] p := by
        have hdisj : s₁ ∩ {q : ℝ × E' | q.1 < 0} = ∅ :=
          eq_empty_of_forall_notMem fun q ⟨hq1, hq2⟩ ↦ not_lt.mpr hq1.2 hq2
        rw [← hdisj]
        exact inter_mem_nhdsWithin s₁
          ((isOpen_lt continuous_fst continuous_const).mem_nhds (not_le.mp fun h ↦ hp1 ⟨hp, h⟩))
      simp [Filter.empty_mem_iff_bot.mp hempty]
  · by_cases hp2 : p ∈ s₂
    · exact hf_s2 p hp2
    · have hempty : ∅ ∈ 𝓝[s₂] p := by
        have hdisj : s₂ ∩ {q : ℝ × E' | 0 < q.1} = ∅ :=
          eq_empty_of_forall_notMem fun q ⟨hq1, hq2⟩ ↦ not_lt.mpr hq1.2 hq2
        rw [← hdisj]
        exact inter_mem_nhdsWithin s₂
          ((isOpen_lt continuous_const continuous_fst).mem_nhds (not_le.mp fun h ↦ hp2 ⟨hp, h⟩))
      simp [Filter.empty_mem_iff_bot.mp hempty]

private def reflectProd {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (c : ℝ) :
    ℝ × E' →L[ℝ] ℝ × E' :=
  ContinuousLinearMap.prod ((-c : ℝ) • ContinuousLinearMap.fst ℝ ℝ E')
    (ContinuousLinearMap.snd ℝ ℝ E')

private lemma reflectProd_fst_zero {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (c : ℝ) {p : ℝ × E'} (hp : p.1 = 0) : reflectProd c p = p := by
  ext <;> simp [reflectProd, hp]

private lemma six_smul_reflectProd_combo {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] :
    (6 : ℝ) • reflectProd (E' := E') 1 - (8 : ℝ) • reflectProd 2 + (3 : ℝ) • reflectProd 3 =
      ContinuousLinearMap.id ℝ (ℝ × E') := by
  apply ContinuousLinearMap.ext; intro p; ext <;> simp [reflectProd]
  · ring
  · module

private def pullBilinear {E' F : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ × E' →L[ℝ] ℝ × E') (B : ℝ × E' →L[ℝ] ℝ × E' →L[ℝ] F) :
    ℝ × E' →L[ℝ] ℝ × E' →L[ℝ] F :=
  ((ContinuousLinearMap.compL ℝ (ℝ × E') (ℝ × E') F).flip T).comp (B.comp T)

private lemma pullBilinear_reflectProd_combo {E' F : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : ℝ × E' →L[ℝ] ℝ × E' →L[ℝ] F) :
    (6 : ℝ) • pullBilinear (reflectProd 1) B -
        (8 : ℝ) • pullBilinear (reflectProd 2) B +
        (3 : ℝ) • pullBilinear (reflectProd 3) B = B := by
  apply ContinuousLinearMap.ext; intro v; apply ContinuousLinearMap.ext; intro w
  have hv : v = (v.1, (0 : E')) + (0, v.2) := by ext <;> simp
  have hw : w = (w.1, (0 : E')) + (0, w.2) := by ext <;> simp
  have hT : ∀ c : ℝ,
      B (reflectProd c v) (reflectProd c w) =
        (c ^ 2) • B (v.1, 0) (w.1, 0) - c • B (v.1, 0) (0, w.2) -
          c • B (0, v.2) (w.1, 0) + B (0, v.2) (0, w.2) := fun c ↦ by
    rw [show reflectProd c v = (-c) • (v.1, (0 : E')) + (0, v.2) by ext <;> simp [reflectProd],
      show reflectProd c w = (-c) • (w.1, (0 : E')) + (0, w.2) by ext <;> simp [reflectProd]]
    simp only [map_add, map_smul, add_apply, smul_apply]
    module
  have hB : B v w =
      B (v.1, 0) (w.1, 0) + B (v.1, 0) (0, w.2) + B (0, v.2) (w.1, 0) + B (0, v.2) (0, w.2) := by
    conv_lhs => rw [hv, hw]
    simp only [map_add, add_apply]; module
  simp only [add_apply, sub_apply, smul_apply, pullBilinear, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, hT]
  rw [hB]; module

private lemma second_chain_uniformContinuousOn {X A B C : Type*}
    [PseudoMetricSpace X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {s : Set X} {f1 : X → (B →L[ℝ] C)} {f2 : X → (B →L[ℝ] B →L[ℝ] C)}
    {g1 : X → (A →L[ℝ] B)} {g2 : X → (A →L[ℝ] A →L[ℝ] B)} {M1 M2 N1 N2 : ℝ}
    (hf1_uc : UniformContinuousOn f1 s)
    (hf2_uc : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ δ → ‖f2 x - f2 y‖ ≤ ε)
    (hg1_uc : UniformContinuousOn g1 s)
    (hg2_uc : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ δ → ‖g2 x - g2 y‖ ≤ ε)
    (hf1_bd : ∀ x ∈ s, ‖f1 x‖ ≤ M1) (hf2_bd : ∀ x ∈ s, ‖f2 x‖ ≤ M2)
    (hg1_bd : ∀ x ∈ s, ‖g1 x‖ ≤ N1) (hg2_bd : ∀ x ∈ s, ‖g2 x‖ ≤ N2) :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ δ →
      ‖(((ContinuousLinearMap.compL ℝ A B C (f1 x)).comp (g2 x)) +
        (((ContinuousLinearMap.compL ℝ A B C).flip (g1 x)).comp ((f2 x).comp (g1 x)))) -
       (((ContinuousLinearMap.compL ℝ A B C (f1 y)).comp (g2 y)) +
        (((ContinuousLinearMap.compL ℝ A B C).flip (g1 y)).comp ((f2 y).comp (g1 y))))‖ ≤ ε := by
  rw [Metric.uniformContinuousOn_iff_le] at hf1_uc hg1_uc
  intro ε hε
  let m1 := max M1 0; let m2 := max M2 0; let n1 := max N1 0; let n2 := max N2 0
  let K : ℝ := n2 + m1 + n1 * n1 + 2 * m2 * n1 + 1
  have hK : 0 < K := by positivity
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf1_uc (ε / (5 * K)) (by positivity)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hf2_uc (ε / (5 * K)) (by positivity)
  obtain ⟨δ₃, hδ₃, h₃⟩ := hg1_uc (ε / (5 * K)) (by positivity)
  obtain ⟨δ₄, hδ₄, h₄⟩ := hg2_uc (ε / (5 * K)) (by positivity)
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄),
    fun x hx y hy hxy ↦ ?_⟩
  have hf1_d : ‖f1 x - f1 y‖ ≤ ε / (5 * K) := by
    simpa [dist_eq_norm] using h₁ x hx y hy (hxy.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hf2_d : ‖f2 x - f2 y‖ ≤ ε / (5 * K) :=
    h₂ x hx y hy (hxy.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hg1_d : ‖g1 x - g1 y‖ ≤ ε / (5 * K) := by
    simpa [dist_eq_norm] using h₃ x hx y hy (hxy.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hg2_d : ‖g2 x - g2 y‖ ≤ ε / (5 * K) :=
    h₄ x hx y hy (hxy.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hm1_y : ‖f1 y‖ ≤ m1 := (hf1_bd y hy).trans (le_max_left _ _)
  have hm2_y : ‖f2 y‖ ≤ m2 := (hf2_bd y hy).trans (le_max_left _ _)
  have hn1_x : ‖g1 x‖ ≤ n1 := (hg1_bd x hx).trans (le_max_left _ _)
  have hn1_y : ‖g1 y‖ ≤ n1 := (hg1_bd y hy).trans (le_max_left _ _)
  have hn2_x : ‖g2 x‖ ≤ n2 := (hg2_bd x hx).trans (le_max_left _ _)
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply]
  have hsplit :
      (f1 x (g2 x v w) + f2 x (g1 x v) (g1 x w)) - (f1 y (g2 y v w) + f2 y (g1 y v) (g1 y w)) =
        (f1 x - f1 y) (g2 x v w) + f1 y ((g2 x - g2 y) v w) +
        (f2 x - f2 y) (g1 x v) (g1 x w) + f2 y ((g1 x - g1 y) v) (g1 x w) +
        f2 y (g1 y v) ((g1 x - g1 y) w) := by
    simp only [sub_apply, map_sub]; abel
  rw [hsplit]
  have hb1 : ‖(f1 x - f1 y) (g2 x v w)‖ ≤ (ε / (5 * K)) * n2 * ‖v‖ * ‖w‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)))
        (norm_nonneg _)).trans <| by
          have : ‖f1 x - f1 y‖ * (‖g2 x‖ * ‖v‖ * ‖w‖) = ‖f1 x - f1 y‖ * ‖g2 x‖ * ‖v‖ * ‖w‖ := by
            ring
          rw [this]; gcongr
  have hb2 : ‖f1 y ((g2 x - g2 y) v w)‖ ≤ m1 * (ε / (5 * K)) * ‖v‖ * ‖w‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)))
        (norm_nonneg _)).trans <| by
          have : ‖f1 y‖ * (‖g2 x - g2 y‖ * ‖v‖ * ‖w‖) = ‖f1 y‖ * ‖g2 x - g2 y‖ * ‖v‖ * ‖w‖ := by
            ring
          rw [this]; gcongr
  have hb3 : ‖(f2 x - f2 y) (g1 x v) (g1 x w)‖ ≤ (ε / (5 * K)) * (n1 * n1) * ‖v‖ * ‖w‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)))
        (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (by positivity)).trans <| by
          have : ‖f2 x - f2 y‖ * (‖g1 x‖ * ‖v‖) * (‖g1 x‖ * ‖w‖) =
              ‖f2 x - f2 y‖ * (‖g1 x‖ * ‖g1 x‖) * ‖v‖ * ‖w‖ := by ring
          rw [this]; gcongr
  have hb4 : ‖f2 y ((g1 x - g1 y) v) (g1 x w)‖ ≤ m2 * n1 * (ε / (5 * K)) * ‖v‖ * ‖w‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)))
        (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (by positivity)).trans <| by
          have : ‖f2 y‖ * (‖g1 x - g1 y‖ * ‖v‖) * (‖g1 x‖ * ‖w‖) =
              ‖f2 y‖ * ‖g1 x‖ * ‖g1 x - g1 y‖ * ‖v‖ * ‖w‖ := by ring
          rw [this]; gcongr
  have hb5 : ‖f2 y (g1 y v) ((g1 x - g1 y) w)‖ ≤ m2 * n1 * (ε / (5 * K)) * ‖v‖ * ‖w‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)))
        (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (by positivity)).trans <| by
          have : ‖f2 y‖ * (‖g1 y‖ * ‖v‖) * (‖g1 x - g1 y‖ * ‖w‖) =
              ‖f2 y‖ * ‖g1 y‖ * ‖g1 x - g1 y‖ * ‖v‖ * ‖w‖ := by ring
          rw [this]; gcongr
  have hsum : (ε / (5 * K)) * n2 * ‖v‖ * ‖w‖ + m1 * (ε / (5 * K)) * ‖v‖ * ‖w‖ +
      (ε / (5 * K)) * (n1 * n1) * ‖v‖ * ‖w‖ + m2 * n1 * (ε / (5 * K)) * ‖v‖ * ‖w‖ +
      m2 * n1 * (ε / (5 * K)) * ‖v‖ * ‖w‖ ≤ ε * ‖v‖ * ‖w‖ := by
    have hle : (ε / (5 * K)) * (n2 + m1 + n1 * n1 + 2 * m2 * n1) ≤ ε := by
      have hK_le : n2 + m1 + n1 * n1 + 2 * m2 * n1 ≤ 5 * K := by dsimp only [K]; linarith
      calc (ε / (5 * K)) * (n2 + m1 + n1 * n1 + 2 * m2 * n1)
          ≤ (ε / (5 * K)) * (5 * K) := mul_le_mul_of_nonneg_left hK_le (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)
    have hfac : (ε / (5 * K)) * n2 * ‖v‖ * ‖w‖ + m1 * (ε / (5 * K)) * ‖v‖ * ‖w‖ +
        (ε / (5 * K)) * (n1 * n1) * ‖v‖ * ‖w‖ + m2 * n1 * (ε / (5 * K)) * ‖v‖ * ‖w‖ +
        m2 * n1 * (ε / (5 * K)) * ‖v‖ * ‖w‖ =
        (ε / (5 * K)) * (n2 + m1 + n1 * n1 + 2 * m2 * n1) * ‖v‖ * ‖w‖ := by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (norm_nonneg _)
  have htri :
      ‖(f1 x - f1 y) (g2 x v w) + f1 y ((g2 x - g2 y) v w) +
        (f2 x - f2 y) (g1 x v) (g1 x w) + f2 y ((g1 x - g1 y) v) (g1 x w) +
        f2 y (g1 y v) ((g1 x - g1 y) w)‖ ≤
      ‖(f1 x - f1 y) (g2 x v w)‖ + ‖f1 y ((g2 x - g2 y) v w)‖ +
        ‖(f2 x - f2 y) (g1 x v) (g1 x w)‖ + ‖f2 y ((g1 x - g1 y) v) (g1 x w)‖ +
        ‖f2 y (g1 y v) ((g1 x - g1 y) w)‖ :=
    (norm_add_le _ _).trans <| add_le_add ((norm_add_le _ _).trans <|
      add_le_add ((norm_add_le _ _).trans <| add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
  exact htri.trans ((add_le_add (add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4) hb5).trans
    hsum)

private lemma clm_dist_eq_norm {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f g : X →L[ℝ] Y) : dist f g = ‖f - g‖ :=
  dist_eq_norm f g

private lemma chart_pullback_uniformContinuousOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    (u : TauCeti.PDE.DirichletC2AlphaSpace (1 / 2 : ℝ≥0) hΩ_open)
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin (n - 1))}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΨ_cd : ContDiff ℝ ∞ Ψ)
    (hLeft_all : ∀ x, Ψ (Φ x) = x) (hRight_all : ∀ p, Φ (Ψ p) = p)
    {a' b' : ℝ} (hΨ_Ω : MapsTo Ψ (Ioo 0 a' ×ˢ ball 0 b') Ω) :
    UniformContinuousOn (fderiv ℝ (fun p ↦ (u : EuclideanSpace ℝ (Fin n) → ℝ) (Ψ p)))
      (Ioo 0 a' ×ˢ ball 0 b') ∧
    UniformContinuousOn (fderiv ℝ (fderiv ℝ (fun p ↦ (u : EuclideanSpace ℝ (Fin n) → ℝ) (Ψ p))))
      (Ioo 0 a' ×ˢ ball 0 b') := by
  let E := EuclideanSpace ℝ (Fin n); let E' := EuclideanSpace ℝ (Fin (n - 1))
  let Q_pos : Set (ℝ × E') := Ioo 0 a' ×ˢ ball 0 b'
  have hQ_pos_open : IsOpen Q_pos := isOpen_Ioo.prod isOpen_ball
  let w : ℝ × E' → ℝ := fun p ↦ (u : E → ℝ) (Ψ p)
  have hw_cd : ContDiffOn ℝ 2 w Q_pos :=
    u.contDiffOn_two.comp (hΨ_cd.of_le (by simp)).contDiffOn hΨ_Ω
  have hu_diff1 : ∀ p ∈ Q_pos,
      HasFDerivAt (u : E → ℝ) (fderiv ℝ (u : E → ℝ) (Ψ p)) (Ψ p) := fun p hp ↦
    ((u.contDiffOn_two.contDiffAt (hΩ_open.mem_nhds (hΨ_Ω hp))).differentiableAt
      two_ne_zero).hasFDerivAt
  have hu_diff2 : ∀ p ∈ Q_pos,
      HasFDerivAt (fderiv ℝ (u : E → ℝ)) (fderiv ℝ (fderiv ℝ (u : E → ℝ)) (Ψ p)) (Ψ p) :=
    fun p hp ↦ (((u.contDiffOn_two.fderiv_of_isOpen hΩ_open (m := 1) le_rfl).contDiffAt
      (hΩ_open.mem_nhds (hΨ_Ω hp))).differentiableAt one_ne_zero).hasFDerivAt
  have hDw_eq : ∀ p ∈ Q_pos,
      fderiv ℝ w p = (fderiv ℝ (u : E → ℝ) (Ψ p)).comp (fderiv ℝ Ψ p) := fun p hp ↦
    ((hu_diff1 p hp).comp p (hΨ_cd.differentiable (by simp) p).hasFDerivAt).fderiv
  have hD2w_eq : ∀ p ∈ Q_pos,
      fderiv ℝ (fderiv ℝ w) p =
        ((ContinuousLinearMap.compL ℝ (ℝ × E') E ℝ (fderiv ℝ (u : E → ℝ) (Ψ p))).comp
          (fderiv ℝ (fderiv ℝ Ψ) p)) +
        (((ContinuousLinearMap.compL ℝ (ℝ × E') E ℝ).flip (fderiv ℝ Ψ p)).comp
          ((fderiv ℝ (fderiv ℝ (u : E → ℝ)) (Ψ p)).comp (fderiv ℝ Ψ p))) := fun p hp ↦ by
    have hc := (hu_diff2 p hp).comp p (hΨ_cd.differentiable (by simp) p).hasFDerivAt
    have hd := ((hΨ_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p).hasFDerivAt
    exact ((hc.clm_comp hd).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hQ_pos_open.mem_nhds hp) hDw_eq)).fderiv
  have hQ_pos_bdd : Bornology.IsBounded Q_pos :=
    (Metric.isBounded_Ioo 0 a').prod Metric.isBounded_ball
  have hQ_cl_cpt : IsCompact (closure Q_pos) := hQ_pos_bdd.isCompact_closure
  obtain ⟨M_Ψ1, hM_Ψ1⟩ := hQ_cl_cpt.exists_bound_of_continuousOn
    (hΨ_cd.continuous_fderiv (by simp)).continuousOn
  obtain ⟨M_Ψ2, hM_Ψ2⟩ := hQ_cl_cpt.exists_bound_of_continuousOn
    ((hΨ_cd.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)).continuousOn
  obtain ⟨M_ΦΨ, hM_ΦΨ⟩ := hQ_cl_cpt.exists_bound_of_continuousOn
    ((hΦ_cd.continuous_fderiv (by simp)).comp hΨ_cd.continuous).continuousOn
  have hu2_bd : ∀ p ∈ Q_pos, ‖fderiv ℝ (fderiv ℝ (u : E → ℝ)) (Ψ p)‖ ≤ ‖u‖ := fun p hp ↦ by
    rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two, LinearIsometryEquiv.norm_map]
    exact u.norm_iteratedFDeriv_two_le_norm (hΨ_Ω hp)
  have hDw_uc : UniformContinuousOn (fderiv ℝ w) Q_pos := by
    let M2 : ℝ := ‖u‖ * max M_Ψ2 0 + ‖u‖ * max M_Ψ1 0 * max M_Ψ1 0
    have hM2_nn : 0 ≤ M2 := by positivity
    refine (Convex.lipschitzOnWith_of_nnNorm_fderiv_le (C := M2.toNNReal)
      (fun p hp ↦ (((hw_cd.fderiv_of_isOpen hQ_pos_open (m := 1) le_rfl).contDiffAt
        (hQ_pos_open.mem_nhds hp)).differentiableAt one_ne_zero))
      (fun p hp ↦ ?_) ((convex_Ioo 0 a').prod (convex_ball 0 b'))).uniformContinuousOn
    have h1 := u.norm_fderiv_le_norm (hΨ_Ω hp)
    have h2 := hu2_bd p hp
    have h3 : ‖fderiv ℝ Ψ p‖ ≤ max M_Ψ1 0 := (hM_Ψ1 p (subset_closure hp)).trans (le_max_left _ _)
    have h4 : ‖fderiv ℝ (fderiv ℝ Ψ) p‖ ≤ max M_Ψ2 0 :=
      (hM_Ψ2 p (subset_closure hp)).trans (le_max_left _ _)
    have hnorm : ‖fderiv ℝ (fderiv ℝ w) p‖ ≤ M2 := by
      rw [hD2w_eq p hp]
      refine ContinuousLinearMap.opNorm_le_bound _ hM2_nn fun v ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.flip_apply]
      have ht1 : ‖fderiv ℝ (u : E → ℝ) (Ψ p) (fderiv ℝ (fderiv ℝ Ψ) p v z)‖ ≤
          (‖u‖ * max M_Ψ2 0) * ‖v‖ * ‖z‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans <|
          (mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)))
            (norm_nonneg _)).trans <| by
              have hre : ‖fderiv ℝ (u : E → ℝ) (Ψ p)‖ *
                  (‖fderiv ℝ (fderiv ℝ Ψ) p‖ * ‖v‖ * ‖z‖) =
                  (‖fderiv ℝ (u : E → ℝ) (Ψ p)‖ * ‖fderiv ℝ (fderiv ℝ Ψ) p‖) * ‖v‖ * ‖z‖ := by
                ring
              rw [hre]; gcongr
      have ht2 : ‖fderiv ℝ (fderiv ℝ (u : E → ℝ)) (Ψ p) (fderiv ℝ Ψ p v) (fderiv ℝ Ψ p z)‖ ≤
          (‖u‖ * max M_Ψ1 0 * max M_Ψ1 0) * ‖v‖ * ‖z‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans <|
          (mul_le_mul
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)))
            (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (by positivity)).trans <| by
              have hre : ‖fderiv ℝ (fderiv ℝ (u : E → ℝ)) (Ψ p)‖ * (‖fderiv ℝ Ψ p‖ * ‖v‖) *
                  (‖fderiv ℝ Ψ p‖ * ‖z‖) =
                  (‖fderiv ℝ (fderiv ℝ (u : E → ℝ)) (Ψ p)‖ * ‖fderiv ℝ Ψ p‖ * ‖fderiv ℝ Ψ p‖) *
                    ‖v‖ * ‖z‖ := by ring
              rw [hre]; gcongr
      exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by dsimp only [M2]; ring))
    rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hnorm.trans (Real.le_coe_toNNReal M2)
  obtain ⟨_, hK_Ψ⟩ := lipschitzOnWith_of_contDiff_of_isBounded (hΨ_cd.of_le (by simp)) hQ_pos_bdd
  obtain ⟨_, hK_Ψ1⟩ := lipschitzOnWith_of_contDiff_of_isBounded
    ((hΨ_cd.fderiv_right (m := ∞) (by simp)).of_le (by simp)) hQ_pos_bdd
  obtain ⟨_, hK_Ψ2⟩ := lipschitzOnWith_of_contDiff_of_isBounded
    (((hΨ_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).of_le (by simp))
    hQ_pos_bdd
  obtain ⟨_, hK_ΦΨ⟩ := lipschitzOnWith_of_contDiff_of_isBounded
    (((hΦ_cd.fderiv_right (m := ∞) (by simp)).of_le (by simp)).comp (hΨ_cd.of_le (by simp)))
    hQ_pos_bdd
  have hDu_Ψ_eq : ∀ p ∈ Q_pos,
      fderiv ℝ (u : E → ℝ) (Ψ p) = (fderiv ℝ w p).comp (fderiv ℝ Φ (Ψ p)) := fun p hp ↦ by
    have hid : fderiv ℝ Ψ p ∘L fderiv ℝ Φ (Ψ p) = ContinuousLinearMap.id ℝ E := by
      have h1 : HasFDerivAt Ψ (fderiv ℝ Ψ p) (Φ (Ψ p)) := by
        rw [hRight_all p]; exact (hΨ_cd.differentiable (by simp) p).hasFDerivAt
      have hc := h1.comp (Ψ p) (hΦ_cd.differentiable (by simp) (Ψ p)).hasFDerivAt
      rw [show Ψ ∘ Φ = id from funext hLeft_all] at hc
      exact hc.unique (hasFDerivAt_id (Ψ p))
    rw [hDw_eq p hp, ContinuousLinearMap.comp_assoc, hid, ContinuousLinearMap.comp_id]
  have hDu_Ψ_uc : UniformContinuousOn (fun p ↦ fderiv ℝ (u : E → ℝ) (Ψ p)) Q_pos :=
    (bilinear_uniformContinuousOn_comp (ContinuousLinearMap.compL ℝ E (ℝ × E') ℝ)
      hDw_uc hK_ΦΨ.uniformContinuousOn
      (fun p hp ↦ by
        rw [hDw_eq p hp]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (u.norm_fderiv_le_norm (hΨ_Ω hp))
            ((hM_Ψ1 p (subset_closure hp)).trans (le_max_left M_Ψ1 0))
            (norm_nonneg _) (norm_nonneg _)))
      (fun p hp ↦ (hM_ΦΨ p (subset_closure hp)).trans (le_max_left M_ΦΨ 0))).congr
        fun p hp ↦ (hDu_Ψ_eq p hp).symm
  have hD2u_Ψ_uc : ∀ ε > 0, ∃ δ > 0, ∀ p ∈ Q_pos, ∀ q ∈ Q_pos, dist p q ≤ δ →
      ‖fderiv ℝ (fderiv ℝ (u : E → ℝ)) (Ψ p) - fderiv ℝ (fderiv ℝ (u : E → ℝ)) (Ψ q)‖ ≤ ε := by
    have huc := (((TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).mpr
      u.holderOnWith_iteratedFDeriv_two).uniformContinuousOn (by norm_num)).comp
        hK_Ψ.uniformContinuousOn hΨ_Ω
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.mp huc ε hε
    exact ⟨δ, hδ, fun p hp q hq hpq ↦ by simpa [dist_eq_norm] using h p hp q hq hpq⟩
  have hK_Ψ2_uc : ∀ ε > 0, ∃ δ > 0, ∀ p ∈ Q_pos, ∀ q ∈ Q_pos, dist p q ≤ δ →
      ‖fderiv ℝ (fderiv ℝ Ψ) p - fderiv ℝ (fderiv ℝ Ψ) q‖ ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.mp hK_Ψ2.uniformContinuousOn ε hε
    exact ⟨δ, hδ, fun p hp q hq hpq ↦ by simpa [dist_eq_norm] using h p hp q hq hpq⟩
  have hD2w_raw : UniformContinuousOn (fun p ↦
      ((ContinuousLinearMap.compL ℝ (ℝ × E') E ℝ (fderiv ℝ (u : E → ℝ) (Ψ p))).comp
        (fderiv ℝ (fderiv ℝ Ψ) p)) +
      (((ContinuousLinearMap.compL ℝ (ℝ × E') E ℝ).flip (fderiv ℝ Ψ p)).comp
        ((fderiv ℝ (fderiv ℝ (u : E → ℝ)) (Ψ p)).comp (fderiv ℝ Ψ p)))) Q_pos := by
    refine (Metric.uniformContinuousOn_iff_le (β := ℝ × E' →L[ℝ] ℝ × E' →L[ℝ] ℝ)).mpr
      fun ε hε ↦ ?_
    obtain ⟨δ, hδ, h⟩ := second_chain_uniformContinuousOn hDu_Ψ_uc hD2u_Ψ_uc
      hK_Ψ1.uniformContinuousOn hK_Ψ2_uc
      (fun p hp ↦ u.norm_fderiv_le_norm (hΨ_Ω hp)) hu2_bd
      (fun p hp ↦ (hM_Ψ1 p (subset_closure hp)).trans (le_max_left M_Ψ1 0))
      (fun p hp ↦ (hM_Ψ2 p (subset_closure hp)).trans (le_max_left M_Ψ2 0)) ε hε
    exact ⟨δ, hδ, fun p hp q hq hpq ↦ by rw [clm_dist_eq_norm]; exact h p hp q hq hpq⟩
  exact ⟨hDw_uc, hD2w_raw.congr fun p hp ↦ (hD2w_eq p hp).symm⟩

private lemma continuousOn_three_point_combo {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set X} {f : ℝ → X → F}
    (hf : ∀ c : ℝ, 1 ≤ c → c ≤ 3 → ContinuousOn (f c) s) :
    ContinuousOn (fun p ↦ (6 : ℝ) • f 1 p - (8 : ℝ) • f 2 p + (3 : ℝ) • f 3 p) s :=
  (((hf 1 le_rfl (by norm_num)).const_smul (6 : ℝ)).sub
    ((hf 2 (by norm_num) (by norm_num)).const_smul (8 : ℝ))).add
    ((hf 3 (by norm_num) le_rfl).const_smul (3 : ℝ))

private lemma hestenes_reflect_contDiffOn_two {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {a' b' : ℝ} (ha' : 0 < a') (hb' : 0 < b') {w : ℝ × E' → ℝ}
    (hw_cont_cl : ContinuousOn w (closure (Ioo 0 a' ×ˢ ball 0 b')))
    (hw_cd : ContDiffOn ℝ 2 w (Ioo 0 a' ×ˢ ball 0 b'))
    (hDw_uc : UniformContinuousOn (fderiv ℝ w) (Ioo 0 a' ×ˢ ball 0 b'))
    (hD2w_uc : UniformContinuousOn (fderiv ℝ (fderiv ℝ w)) (Ioo 0 a' ×ˢ ball 0 b')) :
    ∃ w_ext : ℝ × E' → ℝ,
      ContDiffOn ℝ 2 w_ext (Ioo (-a' / 3) a' ×ˢ ball 0 b') ∧
      ∀ p ∈ Ioo (-a' / 3) a' ×ˢ ball 0 b', 0 ≤ p.1 → w_ext p = w p := by
  let Q_pos : Set (ℝ × E') := Ioo 0 a' ×ˢ ball 0 b'
  let Q_flat : Set (ℝ × E') := Ioo (-a' / 3) a' ×ˢ ball 0 b'
  have hQ_pos_open : IsOpen Q_pos := isOpen_Ioo.prod isOpen_ball
  have hQ_flat_open : IsOpen Q_flat := isOpen_Ioo.prod isOpen_ball
  have hQ_pos_cl : closure Q_pos = Icc 0 a' ×ˢ closedBall 0 b' := by
    rw [closure_prod_eq, closure_Ioo ha'.ne, closure_ball 0 hb'.ne']
  obtain ⟨G_cl, hG_cl_cont, hG_cl_eq⟩ := uniformContinuousOn_extend_closure hDw_uc
  obtain ⟨H_cl, hH_cl_cont, hH_cl_eq⟩ := uniformContinuousOn_extend_closure hD2w_uc
  let w_ext : ℝ × E' → ℝ := fun p ↦ if 0 < p.1 then w p else
    6 * w (reflectProd 1 p) - 8 * w (reflectProd 2 p) + 3 * w (reflectProd 3 p)
  let G_ext : ℝ × E' → (ℝ × E' →L[ℝ] ℝ) := fun p ↦ if 0 < p.1 then G_cl p else
    (6 : ℝ) • (G_cl (reflectProd 1 p)).comp (reflectProd 1) -
      (8 : ℝ) • (G_cl (reflectProd 2 p)).comp (reflectProd 2) +
      (3 : ℝ) • (G_cl (reflectProd 3 p)).comp (reflectProd 3)
  let H_ext : ℝ × E' → (ℝ × E' →L[ℝ] ℝ × E' →L[ℝ] ℝ) := fun p ↦ if 0 < p.1 then H_cl p else
    (6 : ℝ) • pullBilinear (reflectProd 1) (H_cl (reflectProd 1 p)) -
      (8 : ℝ) • pullBilinear (reflectProd 2) (H_cl (reflectProd 2 p)) +
      (3 : ℝ) • pullBilinear (reflectProd 3) (H_cl (reflectProd 3 p))
  have hQ_pos_maps : MapsTo id {p ∈ Q_flat | 0 ≤ p.1} (closure Q_pos) := fun p hp ↦ by
    rw [hQ_pos_cl]; exact ⟨⟨hp.2, hp.1.1.2.le⟩, ball_subset_closedBall hp.1.2⟩
  have hR_maps_pos : ∀ c : ℝ, 1 ≤ c → c ≤ 3 →
      MapsTo (reflectProd (E' := E') c) {p ∈ Q_flat | p.1 ≤ 0} (closure Q_pos) :=
    fun c hc1 hc3 p hp ↦ by
      rw [hQ_pos_cl]; have hp1 : -a' / 3 < p.1 := hp.1.1.1
      exact ⟨⟨by change 0 ≤ -c * p.1; nlinarith [hp.2],
        by change -c * p.1 ≤ a'; nlinarith [hp1, hp.2]⟩,
        by simpa [reflectProd] using ball_subset_closedBall hp.1.2⟩
  have hR_maps_open : ∀ c : ℝ, 1 ≤ c → c ≤ 3 →
      ∀ p ∈ Q_flat, p.1 < 0 → reflectProd (E' := E') c p ∈ Q_pos :=
    fun c hc1 hc3 p hp hpneg ↦
      ⟨⟨by change 0 < -c * p.1; nlinarith, by change -c * p.1 < a'; nlinarith [hp.1.1]⟩,
        by simpa [reflectProd] using hp.2⟩
  have hw_ext_cont : ContinuousOn w_ext Q_flat := by
    refine continuousOn_if_fst_pos (hw_cont_cl.mono hQ_pos_maps) ?_ fun p _ hp0 ↦ by
      simp only [reflectProd_fst_zero _ hp0]; ring
    simpa only [smul_eq_mul] using
      continuousOn_three_point_combo (f := fun c p ↦ w (reflectProd c p)) fun c hc1 hc3 ↦
        hw_cont_cl.comp (reflectProd c).continuous.continuousOn (hR_maps_pos c hc1 hc3)
  have hG_ext_cont : ContinuousOn G_ext Q_flat := by
    refine continuousOn_if_fst_pos (hG_cl_cont.mono hQ_pos_maps)
      (continuousOn_three_point_combo
        (f := fun c p ↦ (G_cl (reflectProd c p)).comp (reflectProd c)) fun c hc1 hc3 ↦
        ((ContinuousLinearMap.compL ℝ (ℝ × E') (ℝ × E') ℝ).flip
          (reflectProd c)).continuous.comp_continuousOn
          (hG_cl_cont.comp (reflectProd c).continuous.continuousOn (hR_maps_pos c hc1 hc3)))
      fun p _ hp0 ↦ ?_
    simp only [reflectProd_fst_zero _ hp0]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hid := congrArg (fun L : ℝ × E' →L[ℝ] ℝ × E' ↦ G_cl p (L v))
      (six_smul_reflectProd_combo (E' := E'))
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_sub,
      map_smul] at hid
    simpa [smul_eq_mul] using hid.symm
  have hpull_cont : ∀ c : ℝ,
      Continuous (pullBilinear (E' := E') (F := ℝ) (reflectProd (E' := E') c)) := fun c ↦ by
    refine (Metric.continuous_iff (α := ℝ × E' →L[ℝ] ℝ × E' →L[ℝ] ℝ)
      (β := ℝ × E' →L[ℝ] ℝ × E' →L[ℝ] ℝ)).mpr fun B ε hε ↦ ?_
    let R := reflectProd (E' := E') c
    refine ⟨ε / (‖R‖ * ‖R‖ + 1), by positivity, fun B' hB' ↦ ?_⟩
    rw [clm_dist_eq_norm] at hB' ⊢
    have hsub : pullBilinear R B' - pullBilinear R B = pullBilinear R (B' - B) := by
      apply ContinuousLinearMap.ext; intro v; apply ContinuousLinearMap.ext; intro w
      simp [pullBilinear]
    rw [hsub]
    have hle : ‖pullBilinear R (B' - B)‖ ≤ ‖R‖ * ‖R‖ * ‖B' - B‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      simp only [pullBilinear, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply]
      calc ‖(B' - B) (R v) (R w)‖
          ≤ ‖(B' - B) (R v)‖ * ‖R w‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖B' - B‖ * ‖R v‖) * (‖R‖ * ‖w‖) :=
            mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
              (norm_nonneg _) (by positivity)
        _ ≤ (‖B' - B‖ * (‖R‖ * ‖v‖)) * (‖R‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
                (ContinuousLinearMap.opNorm_nonneg _))
              (by positivity)
        _ = ‖R‖ * ‖R‖ * ‖B' - B‖ * ‖v‖ * ‖w‖ := by ring
    calc ‖pullBilinear R (B' - B)‖
        ≤ ‖R‖ * ‖R‖ * ‖B' - B‖ := hle
      _ ≤ (‖R‖ * ‖R‖ + 1) * ‖B' - B‖ := by nlinarith [ContinuousLinearMap.opNorm_nonneg (B' - B)]
      _ < (‖R‖ * ‖R‖ + 1) * (ε / (‖R‖ * ‖R‖ + 1)) :=
          mul_lt_mul_of_pos_left hB' (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hH_ext_cont : ContinuousOn H_ext Q_flat := by
    refine continuousOn_if_fst_pos (hH_cl_cont.mono hQ_pos_maps)
      (continuousOn_three_point_combo
        (f := fun c p ↦ pullBilinear (reflectProd (E' := E') c)
          (H_cl (reflectProd (E' := E') c p))) fun c hc1 hc3 ↦
        (hpull_cont c).comp_continuousOn
          (hH_cl_cont.comp (reflectProd (E' := E') c).continuous.continuousOn
            (hR_maps_pos c hc1 hc3)))
      fun p _ hp0 ↦ by
        simp only [reflectProd_fst_zero _ hp0]
        exact (pullBilinear_reflectProd_combo (H_cl p)).symm
  have hw_deriv_ne : ∀ p ∈ Q_flat, (ContinuousLinearMap.fst ℝ ℝ E') p ≠ 0 →
      HasFDerivAt w_ext (G_ext p) p := fun p hp hne ↦ by
    change p.1 ≠ 0 at hne
    rcases lt_or_gt_of_ne hne with hpneg | hppos
    · have hev : w_ext =ᶠ[𝓝 p] fun q ↦
          6 * w (reflectProd 1 q) - 8 * w (reflectProd 2 q) + 3 * w (reflectProd 3 q) :=
        Filter.eventually_of_mem
          ((hQ_flat_open.inter (isOpen_lt continuous_fst continuous_const)).mem_nhds ⟨hp, hpneg⟩)
          fun q ⟨_, hq⟩ ↦ by simp [w_ext, not_lt.mpr (show q.1 < 0 from hq).le]
      have hterm : ∀ c : ℝ, 1 ≤ c → c ≤ 3 → HasFDerivAt (fun q ↦ w (reflectProd c q))
            ((G_cl (reflectProd c p)).comp (reflectProd c)) p := fun c hc1 hc3 ↦ by
        have hRp := hR_maps_open c hc1 hc3 p hp hpneg
        have hw_at : HasFDerivAt w (G_cl (reflectProd c p)) (reflectProd c p) := by
          rw [hG_cl_eq _ hRp]
          exact ((hw_cd.contDiffAt (hQ_pos_open.mem_nhds hRp)).differentiableAt
            two_ne_zero).hasFDerivAt
        exact hw_at.comp p (ContinuousLinearMap.hasFDerivAt (reflectProd (E' := E') c))
      rw [show G_ext p = (6 : ℝ) • (G_cl (reflectProd 1 p)).comp (reflectProd 1) -
          (8 : ℝ) • (G_cl (reflectProd 2 p)).comp (reflectProd 2) +
          (3 : ℝ) • (G_cl (reflectProd 3 p)).comp (reflectProd 3) by
            simp [G_ext, not_lt.mpr hpneg.le]]
      exact ((((hterm 1 le_rfl (by norm_num)).const_smul (6 : ℝ)).sub
        ((hterm 2 (by norm_num) (by norm_num)).const_smul (8 : ℝ))).add
        ((hterm 3 (by norm_num) le_rfl).const_smul (3 : ℝ))).congr_of_eventuallyEq hev
    · have hp_pos : p ∈ Q_pos := ⟨⟨hppos, hp.1.2⟩, hp.2⟩
      have hev : w_ext =ᶠ[𝓝 p] w := Filter.eventually_of_mem
        ((hQ_flat_open.inter (isOpen_lt continuous_const continuous_fst)).mem_nhds ⟨hp, hppos⟩)
        fun q ⟨_, hq⟩ ↦ by simp [w_ext, show 0 < q.1 from hq]
      rw [show G_ext p = G_cl p by simp [G_ext, hppos], hG_cl_eq p hp_pos]
      exact (((hw_cd.contDiffAt (hQ_pos_open.mem_nhds hp_pos)).differentiableAt
        two_ne_zero).hasFDerivAt).congr_of_eventuallyEq hev
  have hG_deriv_ne : ∀ p ∈ Q_flat, (ContinuousLinearMap.fst ℝ ℝ E') p ≠ 0 →
      HasFDerivAt G_ext (H_ext p) p := fun p hp hne ↦ by
    change p.1 ≠ 0 at hne
    rcases lt_or_gt_of_ne hne with hpneg | hppos
    · have hev : G_ext =ᶠ[𝓝 p] fun q ↦
          (6 : ℝ) • (G_cl (reflectProd 1 q)).comp (reflectProd 1) -
            (8 : ℝ) • (G_cl (reflectProd 2 q)).comp (reflectProd 2) +
            (3 : ℝ) • (G_cl (reflectProd 3 q)).comp (reflectProd 3) :=
        Filter.eventually_of_mem
          ((hQ_flat_open.inter (isOpen_lt continuous_fst continuous_const)).mem_nhds ⟨hp, hpneg⟩)
          fun q ⟨_, hq⟩ ↦ by simp [G_ext, not_lt.mpr (show q.1 < 0 from hq).le]
      have hterm : ∀ c : ℝ, 1 ≤ c → c ≤ 3 →
          HasFDerivAt (fun q ↦ (G_cl (reflectProd c q)).comp (reflectProd c))
            (pullBilinear (reflectProd c) (H_cl (reflectProd c p))) p := fun c hc1 hc3 ↦ by
        have hRp := hR_maps_open c hc1 hc3 p hp hpneg
        have hG_at : HasFDerivAt G_cl (H_cl (reflectProd c p)) (reflectProd c p) := by
          rw [hH_cl_eq _ hRp]
          exact (((hw_cd.fderiv_of_isOpen hQ_pos_open (m := 1) le_rfl).contDiffAt
            (hQ_pos_open.mem_nhds hRp)).differentiableAt one_ne_zero).hasFDerivAt
            |>.congr_of_eventuallyEq (Filter.eventually_of_mem (hQ_pos_open.mem_nhds hRp) hG_cl_eq)
        let preC := (ContinuousLinearMap.compL ℝ (ℝ × E') (ℝ × E') ℝ).flip (reflectProd c)
        refine (preC.hasFDerivAt.comp p
          (hG_at.comp p (ContinuousLinearMap.hasFDerivAt (reflectProd (E' := E') c)))).congr_fderiv
          ?_
        apply ContinuousLinearMap.ext; intro v; apply ContinuousLinearMap.ext; intro y; rfl
      rw [show H_ext p = (6 : ℝ) • pullBilinear (reflectProd 1) (H_cl (reflectProd 1 p)) -
          (8 : ℝ) • pullBilinear (reflectProd 2) (H_cl (reflectProd 2 p)) +
          (3 : ℝ) • pullBilinear (reflectProd 3) (H_cl (reflectProd 3 p)) by
            simp [H_ext, not_lt.mpr hpneg.le]]
      exact ((((hterm 1 le_rfl (by norm_num)).const_smul (6 : ℝ)).sub
        ((hterm 2 (by norm_num) (by norm_num)).const_smul (8 : ℝ))).add
        ((hterm 3 (by norm_num) le_rfl).const_smul (3 : ℝ))).congr_of_eventuallyEq hev
    · have hp_pos : p ∈ Q_pos := ⟨⟨hppos, hp.1.2⟩, hp.2⟩
      have hev_G : G_ext =ᶠ[𝓝 p] fderiv ℝ w := Filter.eventually_of_mem
        ((hQ_flat_open.inter (isOpen_lt continuous_const continuous_fst)).mem_nhds ⟨hp, hppos⟩)
        fun q ⟨hqF, hq⟩ ↦ by
          have hq' : 0 < q.1 := hq
          simp [G_ext, hq', hG_cl_eq q ⟨⟨hq', hqF.1.2⟩, hqF.2⟩]
      rw [show H_ext p = H_cl p by simp [H_ext, hppos], hH_cl_eq p hp_pos]
      exact (((hw_cd.fderiv_of_isOpen hQ_pos_open (m := 1) le_rfl).contDiffAt
        (hQ_pos_open.mem_nhds hp_pos)).differentiableAt one_ne_zero).hasFDerivAt
        |>.congr_of_eventuallyEq hev_G
  have hw_deriv_all := hasFDerivAt_of_continuousOn_of_ker_ne_zero
    (ContinuousLinearMap.fst ℝ ℝ E') ((1 : ℝ), (0 : E')) rfl hQ_flat_open
    hw_ext_cont hG_ext_cont hw_deriv_ne
  have hG_deriv_all := hasFDerivAt_of_continuousOn_of_ker_ne_zero
    (ContinuousLinearMap.fst ℝ ℝ E') ((1 : ℝ), (0 : E')) rfl hQ_flat_open
    hG_ext_cont hH_ext_cont hG_deriv_ne
  have hG_cd1 : ContDiffOn ℝ 1 G_ext Q_flat := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hQ_flat_open]
    exact ⟨fun p hp ↦ (hG_deriv_all p hp).differentiableAt.differentiableWithinAt, by simp,
      by rw [Nat.cast_zero, contDiffOn_zero]
         exact hH_ext_cont.congr fun p hp ↦ (hG_deriv_all p hp).fderiv⟩
  have hw_ext_cd2 : ContDiffOn ℝ 2 w_ext Q_flat := by
    rw [← one_add_one_eq_two, contDiffOn_succ_iff_fderiv_of_isOpen hQ_flat_open]
    exact ⟨fun p hp ↦ (hw_deriv_all p hp).differentiableAt.differentiableWithinAt, by simp,
      hG_cd1.congr fun p hp ↦ (hw_deriv_all p hp).fderiv⟩
  refine ⟨w_ext, hw_ext_cd2, fun p _ hp0 ↦ ?_⟩
  rcases lt_or_eq_of_le hp0 with hgt | heq
  · simp [w_ext, hgt]
  · simp only [w_ext, ← heq, lt_self_iff_false, ↓reduceIte, reflectProd_fst_zero _ heq.symm]; ring

private lemma exists_local_contDiffOn_two_extension {n : ℕ} (hn : 2 ≤ n)
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hΩ_open : IsOpen Ω)
    (hV : IsOpen V) (hx₀V : x₀ ∈ V) (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ x₀ = 0)
    (hgrad : gradient φ x₀ ≠ 0) (hchart : V ∩ Ω = V ∩ {x | φ x < 0})
    (u : TauCeti.PDE.DirichletC2AlphaSpace (1 / 2 : ℝ≥0) hΩ_open) :
    ∃ U_loc : Set (EuclideanSpace ℝ (Fin n)), ∃ v_loc : EuclideanSpace ℝ (Fin n) → ℝ,
      IsOpen U_loc ∧ x₀ ∈ U_loc ∧ ContDiffOn ℝ 2 v_loc U_loc ∧
      ∀ x ∈ U_loc ∩ closure Ω, v_loc x = u x := by
  let E := EuclideanSpace ℝ (Fin n); let E' := EuclideanSpace ℝ (Fin (n - 1))
  obtain ⟨e, g, a, b, hex₀, -, ha, hb, hg_cd, -, hg0, -, -, hg_bd, hmem_Ω, _, hmem_cl⟩ :=
    TauCeti.PDE.exists_smoothGraphChart_of_definingFunction hn hΩ_open hV hx₀V hφ hφ0 hgrad hchart
  let toProd : WithLp 2 (ℝ × E') ≃L[ℝ] ℝ × E' := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E'
  let Φ : E → ℝ × E' := fun x ↦ ((toProd (e x)).1 - g (toProd (e x)).2, (toProd (e x)).2)
  let Ψ : ℝ × E' → E := fun p ↦ e.symm (toProd.symm (p.1 + g p.2, p.2))
  have he_cd : ContDiff ℝ ∞ (e : E → WithLp 2 (ℝ × E')) := by
    have hfun : (e : E → WithLp 2 (ℝ × E')) =
        fun x ↦ e.linearIsometryEquiv.toContinuousLinearEquiv x + e 0 := funext fun x ↦ by
      simpa only [vadd_eq_add, add_zero, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
        e.map_vadd (0 : E) x
    rw [hfun]
    exact e.linearIsometryEquiv.toContinuousLinearEquiv.contDiff.add contDiff_const
  have he_symm_cd : ContDiff ℝ ∞ (e.symm : WithLp 2 (ℝ × E') → E) := by
    have hfun : (e.symm : WithLp 2 (ℝ × E') → E) =
        fun x ↦ e.symm.linearIsometryEquiv.toContinuousLinearEquiv x + e.symm 0 := funext fun x ↦ by
      simpa only [vadd_eq_add, add_zero, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
        e.symm.map_vadd (0 : WithLp 2 (ℝ × E')) x
    rw [hfun]
    exact e.symm.linearIsometryEquiv.toContinuousLinearEquiv.contDiff.add contDiff_const
  have hΦ_cd : ContDiff ℝ ∞ Φ :=
    have he : ContDiff ℝ ∞ (fun x ↦ toProd (e x)) := toProd.contDiff.comp he_cd
    ((contDiff_fst.comp he).sub (hg_cd.comp (contDiff_snd.comp he))).prodMk (contDiff_snd.comp he)
  have hΨ_cd : ContDiff ℝ ∞ Ψ :=
    he_symm_cd.comp <| toProd.symm.contDiff.comp <|
      (contDiff_fst.add (hg_cd.comp contDiff_snd)).prodMk contDiff_snd
  have hLeft_all : ∀ x, Ψ (Φ x) = x := fun x ↦ by
    simp [Ψ, Φ]
  have hRight_all : ∀ p, Φ (Ψ p) = p := fun p ↦ by
    ext <;> simp [Ψ, Φ]
  have hΨ_eq : ∀ p : ℝ × E', Ψ p = e.symm (WithLp.toLp 2 (p.1 + g p.2, p.2)) := fun _ ↦ rfl
  let a' : ℝ := a / 4; let b' : ℝ := b / 2
  have ha' : 0 < a' := by positivity
  have hb' : 0 < b' := by positivity
  let Q_pos : Set (ℝ × E') := Ioo 0 a' ×ˢ ball 0 b'
  let Q_box : Set (ℝ × E') := Icc (-a') a' ×ˢ closedBall 0 b'
  let Q_flat : Set (ℝ × E') := Ioo (-a' / 3) a' ×ˢ ball 0 b'
  have hQ_pos_cl : closure Q_pos = Icc 0 a' ×ˢ closedBall 0 b' := by
    rw [closure_prod_eq, closure_Ioo ha'.ne, closure_ball 0 hb'.ne']
  have hQ_cl_sub : closure Q_pos ⊆ Q_box := by
    rw [hQ_pos_cl]; exact prod_mono (Icc_subset_Icc_left (by linarith)) Subset.rfl
  have hQ_flat_sub : Q_flat ⊆ Q_box :=
    prod_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (by linarith))) ball_subset_closedBall
  have hbox_cyl : ∀ p ∈ Q_box, WithLp.toLp 2 (p.1 + g p.2, p.2) ∈ normalCylinder a b :=
    fun p hp ↦ by
      have hp1 : |p.1| ≤ a / 4 := abs_le.mpr hp.1
      have hp2 : ‖p.2‖ < b := by
        have hle : ‖p.2‖ ≤ b' := by simpa [mem_closedBall, dist_zero_right] using hp.2
        dsimp only [b'] at hle; linarith
      have h0_cyl : WithLp.toLp 2 ((0 : ℝ), p.2) ∈ normalCylinder a b := by
        rw [mem_normalCylinder]
        change -a < (0 : ℝ) ∧ (0 : ℝ) < a ∧ ‖p.2‖ < b
        exact ⟨by linarith, by linarith, hp2⟩
      have hg_lt : |g p.2| < a / 2 := hg_bd (WithLp.toLp 2 ((0 : ℝ), p.2)) h0_cyl
      have hsum : |p.1 + g p.2| < a :=
        (abs_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt hp1 hg_lt).trans (by linarith))
      rw [mem_normalCylinder]
      change -a < p.1 + g p.2 ∧ p.1 + g p.2 < a ∧ ‖p.2‖ < b
      exact ⟨(abs_lt.mp hsum).1, (abs_lt.mp hsum).2, hp2⟩
  have hΨ_Ω : MapsTo Ψ Q_pos Ω := fun p hp ↦ by
    rw [hΨ_eq]; exact (hmem_Ω _ (hbox_cyl p (hQ_cl_sub (subset_closure hp)))).mpr
      (by change g p.2 < p.1 + g p.2; linarith [hp.1.1])
  have hΨ_cl : ∀ p ∈ Q_box, (Ψ p ∈ closure Ω ↔ 0 ≤ p.1) := fun p hp ↦ by
    rw [hΨ_eq, hmem_cl _ (hbox_cyl p hp)]
    change g p.2 ≤ p.1 + g p.2 ↔ 0 ≤ p.1; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hΨ_maps_cl : MapsTo Ψ (closure Q_pos) (closure Ω) := fun p hp ↦
    (hΨ_cl p (hQ_cl_sub hp)).mpr (by rw [hQ_pos_cl] at hp; exact hp.1.1)
  obtain ⟨hDw_uc, hD2w_uc⟩ := chart_pullback_uniformContinuousOn hΩ_open u hΦ_cd hΨ_cd
    hLeft_all hRight_all hΨ_Ω
  obtain ⟨w_ext, hw_ext_cd2, hw_ext_eq⟩ := hestenes_reflect_contDiffOn_two ha' hb'
    (u.continuousOn_closure.comp hΨ_cd.continuous.continuousOn hΨ_maps_cl)
    (u.contDiffOn_two.comp (hΨ_cd.of_le (by simp)).contDiffOn hΨ_Ω) hDw_uc hD2w_uc
  refine ⟨Φ ⁻¹' Q_flat, w_ext ∘ Φ, (isOpen_Ioo.prod isOpen_ball).preimage hΦ_cd.continuous,
    ?_, hw_ext_cd2.comp (hΦ_cd.of_le (by simp)).contDiffOn (fun _ hx ↦ hx), fun x hx ↦ ?_⟩
  · have hΦx₀ : Φ x₀ = (0, 0) := by
      have h0 : Ψ (0, 0) = x₀ := by
        rw [hΨ_eq, hg0, add_zero]; exact (e.symm_apply_eq).mpr hex₀.symm
      rw [← h0, hRight_all]
    change Φ x₀ ∈ Q_flat; rw [hΦx₀]; exact ⟨⟨by linarith, ha'⟩, mem_ball_self hb'⟩
  · have h0_le : 0 ≤ (Φ x).1 := by rw [← hΨ_cl _ (hQ_flat_sub hx.1), hLeft_all]; exact hx.2
    simpa [hLeft_all x] using hw_ext_eq (Φ x) hx.1 h0_le

open scoped Distributions in
private lemma poisson_extension_oneDim
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : IsSmoothConnectedDomain Ω)
    (ψ : 𝓓(⟨Ω, hΩ.isOpen⟩, ℝ)) :
    ∃ U : EuclideanSpace ℝ (Fin 1) → ℝ,
      ContDiff ℝ 2 U ∧ (∀ x ∈ frontier Ω, U x = 0) ∧ (∀ x ∈ Ω, Δ U x = ψ x) := by
  obtain ⟨a, b, hab, hΩ_eq⟩ :=
    ParabolicInverseSource.exists_Ioo_of_isSmoothConnectedDomain_oneDim hΩ
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let ψ₁ : ℝ → ℝ := fun t ↦ ψ (t • e₀)
  have hψ₁_cont : Continuous ψ₁ := ψ.continuous.comp (continuous_id.smul continuous_const)
  let g₁ : ℝ → ℝ := fun t ↦ ∫ s in a..t, ψ₁ s
  have hg₁_deriv : ∀ t : ℝ, HasDerivAt g₁ (ψ₁ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hψ₁_cont.intervalIntegrable a t)
      (hψ₁_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hψ₁_cont.continuousAt
  have hg₁_cont : Continuous g₁ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hg₁_deriv t).continuousAt
  let F₁ : ℝ → ℝ := fun t ↦ ∫ r in a..t, g₁ r
  have hF₁_deriv : ∀ t : ℝ, HasDerivAt F₁ (g₁ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg₁_cont.intervalIntegrable a t)
      (hg₁_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg₁_cont.continuousAt
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  let c₀ : ℝ := F₁ b / (b - a)
  let H' : ℝ → ℝ := fun t ↦ g₁ t - c₀
  let H : ℝ → ℝ := fun t ↦ F₁ t - ((t - a) / (b - a)) * F₁ b
  have hH_deriv : ∀ t : ℝ, HasDerivAt H (H' t) t := fun t ↦
    (hF₁_deriv t).sub ((((hasDerivAt_id t).sub_const a).div_const (b - a)).mul_const (F₁ b)
      |>.congr_deriv (by simp [c₀, mul_comm, div_eq_mul_inv]))
  have hH'_deriv : ∀ t : ℝ, HasDerivAt H' (ψ₁ t) t := fun t ↦ by
    simpa [H'] using (hg₁_deriv t).sub_const c₀
  let U : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ H (p₀ x)
  have hU_fderiv : ∀ x, HasFDerivAt U (H' (p₀ x) • p₀) x := fun x ↦
    (((hH_deriv (p₀ x)).hasFDerivAt).comp x p₀.hasFDerivAt).congr_fderiv
      (by ext v; simp [smul_eq_mul, mul_comm])
  have hDU_fderiv : ∀ x, HasFDerivAt (fderiv ℝ U) ((ψ₁ (p₀ x) • p₀).smulRight p₀) x := fun x ↦ by
    rw [show fderiv ℝ U = fun y ↦ H' (p₀ y) • p₀ from funext fun y ↦ (hU_fderiv y).fderiv]
    exact ((((hH'_deriv (p₀ x)).hasFDerivAt).comp x p₀.hasFDerivAt).congr_fderiv
      (by ext v; simp [smul_eq_mul, mul_comm])).smul_const p₀
  have hH_cd2 : ContDiff ℝ 2 H := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hH_deriv t).differentiableAt, by simp, ?_⟩
    rw [show deriv H = H' from funext fun t ↦ (hH_deriv t).deriv,
      show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hH'_deriv t).differentiableAt, by simp, ?_⟩
    rw [show deriv H' = ψ₁ from funext fun t ↦ (hH'_deriv t).deriv, Nat.cast_zero, contDiff_zero]
    exact hψ₁_cont
  refine ⟨U, hH_cd2.comp (p₀.contDiff.of_le le_top), fun x hx ↦ ?_, fun x _ ↦ ?_⟩
  · have hx_cl : x ∈ {y : EuclideanSpace ℝ (Fin 1) | a ≤ y 0 ∧ y 0 ≤ b} :=
      closure_minimal (fun y hy ↦ by rw [hΩ_eq] at hy; exact ⟨hy.1.le, hy.2.le⟩)
        ((isClosed_le continuous_const p₀.continuous).inter
          (isClosed_le p₀.continuous continuous_const)) hx.1
    have hx_not : ¬ (a < x 0 ∧ x 0 < b) := by
      have hnot : x ∉ Ω := by rw [frontier, hΩ.isOpen.interior_eq] at hx; exact hx.2
      simpa [hΩ_eq] using hnot
    change H (x 0) = 0
    rcases lt_or_eq_of_le hx_cl.1 with ha_lt | ha_eq
    · rw [le_antisymm hx_cl.2 (not_lt.mp fun hb_lt ↦ hx_not ⟨ha_lt, hb_lt⟩)]
      dsimp only [H]; rw [div_self hba, one_mul, sub_self]
    · rw [← ha_eq]; simp [H, F₁]
  · rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 1) ℝ)
      (hDU_fderiv x).differentiableAt, Fin.sum_univ_one]
    have hbas : (EuclideanSpace.basisFun (Fin 1) ℝ 0 : EuclideanSpace ℝ (Fin 1)) = e₀ := by
      ext i; fin_cases i; simp [e₀]
    have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ U y e₀)
        ((ContinuousLinearMap.apply ℝ ℝ e₀).comp ((ψ₁ (p₀ x) • p₀).smulRight p₀)) x :=
      (ContinuousLinearMap.apply ℝ ℝ e₀).hasFDerivAt.comp x (hDU_fderiv x)
    rw [hbas, hcomp.fderiv]
    have hx_eq : p₀ x • e₀ = x := by ext i; fin_cases i; simp [p₀, e₀]
    have heval : (((ContinuousLinearMap.apply ℝ ℝ e₀).comp
        ((ψ₁ (p₀ x) • p₀).smulRight p₀)) e₀) = ψ₁ (p₀ x) := by simp [p₀, e₀]
    rw [heval]; dsimp only [ψ₁]; rw [hx_eq]

open scoped Distributions

private lemma poisson_extension_two_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothConnectedDomain Ω)
    (ψ : 𝓓(⟨Ω, hΩ.isOpen⟩, ℝ)) :
    ∃ U : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 2 U ∧ (∀ x ∈ frontier Ω, U x = 0) ∧ (∀ x ∈ Ω, Δ U x = ψ x) := by
  let α : ℝ≥0 := 1 / 2
  have hα : 0 < α := by norm_num [α]
  have hα1 : α < 1 := by norm_num [α]
  obtain ⟨_, hψ_hol, hψ_bd⟩ :=
    (ψ.contDiff.of_le (by norm_num)).exists_holderWith_and_norm_le_of_hasCompactSupport
      ψ.hasCompactSupport (by norm_num [α] : α ≤ 1)
  let f : TauCeti.HolderSpace α Ω ℝ :=
    TauCeti.PDE.holderSpaceOfHolderOnWith hα ψ (fun x _ ↦ hψ_bd x) (hψ_hol.holderOnWith Ω)
  have hf_eq : ∀ x (hx : x ∈ Ω), f ⟨x, hx⟩ = ψ x := fun x hx ↦
    TauCeti.PDE.holderSpaceOfHolderOnWith_apply hα ψ (fun x _ ↦ hψ_bd x)
      (hψ_hol.holderOnWith Ω) ⟨x, hx⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let E := EuclideanSpace ℝ (Fin (m + 1))
  obtain ⟨u, hu_Δ⟩ := TauCeti.PDE.exists_dirichlet_laplacian_solution hα hα1
    (hΩ.toIsC2AlphaDomain hn hα1.le) f
  have hloc : ∀ x₀ : frontier Ω,
      ∃ (U_loc : Set E) (v_loc : E → ℝ),
        IsOpen U_loc ∧ x₀.1 ∈ U_loc ∧ ContDiffOn ℝ 2 v_loc U_loc ∧
        ∀ x ∈ U_loc ∩ closure Ω, v_loc x = u x := fun x₀ ↦ by
    obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ :=
      (TauCeti.PDE.isSmoothBoundedDomain_iff.mp hΩ.isSmoothBoundedDomain).2.2 x₀.1 x₀.2
    exact exists_local_contDiffOn_two_extension hn hΩ.isOpen hV hx₀V hφ hφ0 hgrad hchart u
  choose U_loc v_loc hU_loc_open hx₀_loc hv_loc_cd hv_loc_eq using hloc
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isSmoothBoundedDomain.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure
  obtain ⟨t, ht⟩ := hfr_cpt.elim_finite_subcover U_loc hU_loc_open fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hx₀_loc ⟨x, hx⟩⟩
  let ι := Option (Option t)
  let Ucov : ι → Set E := fun
    | none => Ω
    | some none => (closure Ω)ᶜ
    | some (some i) => U_loc i.1
  have hUcov_open : ∀ i : ι, IsOpen (Ucov i) := by
    rintro (_ | _ | i)
    · exact hΩ.isOpen
    · exact isClosed_closure.isOpen_compl
    · exact hU_loc_open i.1
  have hUcov_sub : (univ : Set E) ⊆ ⋃ i : ι, Ucov i := fun x _ ↦ by
    by_cases hxΩ : x ∈ Ω
    · exact mem_iUnion.mpr ⟨none, hxΩ⟩
    · by_cases hxcl : x ∈ closure Ω
      · obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.mp (ht ⟨hxcl, by rwa [hΩ.isOpen.interior_eq]⟩)
        exact mem_iUnion.mpr ⟨some (some ⟨i, hit⟩), hxi⟩
      · exact mem_iUnion.mpr ⟨some none, hxcl⟩
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ
    Ucov hUcov_open hUcov_sub
  let floc : ι → E → ℝ := fun
    | none => u
    | some none => 0
    | some (some i) => v_loc i.1
  have hfloc_cd : ∀ i : ι, ContDiffOn ℝ 2 (floc i) (Ucov i) := by
    rintro (_ | _ | i)
    · exact u.contDiffOn_two
    · exact contDiffOn_const
    · exact hv_loc_cd i.1
  let U_ext : E → ℝ := fun x ↦ ∑ i : ι, χ i x * floc i x
  have hU_ext_cd : ContDiff ℝ 2 U_ext :=
    ContDiff.sum fun i _ ↦ contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases hxU : x ∈ Ucov i
    · exact ((χ i).contMDiff.contDiff.of_le (by simp)).contDiffAt.mul
        ((hfloc_cd i).contDiffAt ((hUcov_open i).mem_nhds hxU))
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq <|
        Filter.eventually_of_mem ((isClosed_tsupport (χ i)).isOpen_compl.mem_nhds
          fun h ↦ hxU (hχ i h)) fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]
  have hU_ext_eq_u : ∀ x ∈ closure Ω, U_ext x = u x := fun x hxcl ↦ by
    have hterm : ∀ i : ι, χ i x * floc i x = χ i x * u x := fun i ↦ by
      by_cases h0 : χ i x = 0
      · simp [h0]
      · have hxU := hχ i (subset_tsupport (χ i) h0)
        rcases i with _ | _ | i
        · rfl
        · exact (hxU hxcl).elim
        · rw [show floc (some (some i)) x = v_loc i.1 x from rfl, hv_loc_eq i.1 x ⟨hxU, hxcl⟩]
    have hsum1 : ∑ i : ι, χ i x = 1 := by
      simpa [finsum_eq_sum_of_fintype] using χ.sum_eq_one (mem_univ x)
    calc U_ext x = ∑ i : ι, χ i x * u x := Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = (∑ i : ι, χ i x) * u x := (Finset.sum_mul ..).symm
      _ = u x := by rw [hsum1, one_mul]
  refine ⟨U_ext, hU_ext_cd, fun x hxfr ↦ by
    rw [hU_ext_eq_u x (frontier_subset_closure hxfr), u.eq_zero_of_mem_frontier hxfr],
    fun x hxΩ ↦ ?_⟩
  have hev : U_ext =ᶠ[𝓝 x] (u : E → ℝ) :=
    Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hxΩ) fun y hy ↦ hU_ext_eq_u y (subset_closure hy)
  rw [TauCeti.laplacian_eq_traceL, hev.fderiv.fderiv_eq, ← TauCeti.laplacian_eq_traceL,
    hu_Δ ⟨x, hxΩ⟩, hf_eq x hxΩ]

/-- **`C²` Hestenes reflection extension of Dirichlet Poisson solutions.**
For any dimension `n ≥ 1`, smooth bounded connected domain `Ω ⊆ ℝⁿ`, and smooth compactly supported
test function `ψ ∈ 𝓓(Ω)`, there exists a globally `C²` function `U ∈ C²(ℝⁿ)` satisfying `U = 0` on
`frontier Ω` and `Δ U = ψ` throughout `Ω`. -/
theorem exists_contDiff_two_dirichlet_poisson_extension {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothConnectedDomain Ω)
    (ψ : 𝓓(⟨Ω, hΩ.isOpen⟩, ℝ)) :
    ∃ U : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 2 U ∧ (∀ x ∈ frontier Ω, U x = 0) ∧ (∀ x ∈ Ω, Δ U x = ψ x) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact poisson_extension_oneDim hΩ ψ
  · exact poisson_extension_two_le hgt hΩ ψ

end HestenesC2PoissonExtension

end PaperLib.PDE

end
end
