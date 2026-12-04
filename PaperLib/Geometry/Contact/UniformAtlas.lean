/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Contact.MetricAtlas
public import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Uniform Strict Contact Darboux Atlas on Closed Contact Three-Manifolds

This module constructs a uniform family of strict symmetric Darboux charts on a compact, Hausdorff,
boundaryless $C^\infty$ contact three-manifold `(Y, α)` modeled on `𝓘(ℝ, E)` (`finrank ℝ E = 3`),
normalized with respect to a globally smooth unimodular contact metric `g_ξ` on `ker α`, together
with a Whitney embedding `emb : Y → EuclideanSpace ℝ (Fin N)` inducing an ambient Euclidean metric
`distY p q = ‖emb p - emb q‖`.

## Main definitions and results

* `PaperLib.Contact.UniformContactAtlas`: bundled ambient Whitney embedding and uniform family of
  strict symmetric Darboux charts `chart p` centered at every `p : Y`, with uniform chart radius
  `r₀`, bi-Lipschitz constants `cLip, CLip, δLip`, transition `C¹`/`C²` bounds `CTr, M₂`, and
  linear almost-complex Gram deviation bound `CAnti`.
* `PaperLib.Contact.exists_uniformContactAtlas`: every compact Hausdorff nonempty boundaryless
  $C^\infty$ contact three-manifold `(Y, α)` admits a `UniformContactAtlas α`.

## References

* E. Giroux, *Géométrie de contact : de la dimension trois vers les dimensions supérieures*,
  Proceedings of the International Congress of Mathematicians (Beijing, 2002), Vol. II, Higher
  Education Press, 2002, pp. 405–414, Theorem 3.
* S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*, Journal of Differential
  Geometry **44** (1996), no. 4, 666–705.
* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008.
-/

public section

open Function Set Topology Metric TauCeti
open scoped ContDiff Manifold Contact

namespace PaperLib.Contact

section UniformAtlasStructure

/-- A uniform strict symmetric Darboux atlas on a compact contact three-manifold `(Y, α)` modeled
on `𝓘(ℝ, E)`, equipped with a Whitney Euclidean embedding `emb : Y → EuclideanSpace ℝ (Fin N)` and
uniform chart, bi-Lipschitz, transition `C¹`/`C²`, and almost-complex Gram deviation bounds. -/
structure UniformContactAtlas
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (α : SmoothForm 𝓘(ℝ, E) Y ℝ 1) where
  /-- Ambient Euclidean dimension of the Whitney embedding. -/
  N : ℕ
  /-- Smooth closed Whitney embedding into `EuclideanSpace ℝ (Fin N)`. -/
  emb : Y → EuclideanSpace ℝ (Fin N)
  emb_contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ emb
  emb_isClosedEmbedding : Topology.IsClosedEmbedding emb
  /-- Strict symmetric Darboux chart centered at every `p : Y`, normalized for a smooth
  unimodular contact metric `g_ξ`. -/
  chart : Y → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) Y (ℂ × ℝ) ∞
  mem_source : ∀ p : Y, p ∈ (chart p).source
  chart_self : ∀ p : Y, chart p p = 0
  chart_pullback : ∀ p : Y, ∀ y ∈ (chart p).source, ∀ v : TangentSpace 𝓘(ℝ, E) y,
    symDarbouxForm.1 (chart p y) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (chart p) y v] = α.1 y ![v]
  /-- Uniform chart radius `r₀ ∈ (0, 1]`. -/
  r₀ : ℝ
  r₀_pos : 0 < r₀
  r₀_le_one : r₀ ≤ 1
  closedBall_subset_target : ∀ p : Y, Metric.closedBall (0 : ℂ × ℝ) r₀ ⊆ (chart p).target
  /-- Lower bi-Lipschitz constant between ambient Euclidean distance and `chart p`. -/
  cLip : ℝ
  /-- Upper bi-Lipschitz constant between ambient Euclidean distance and `chart p`. -/
  CLip : ℝ
  /-- Ambient distance threshold guaranteeing membership in `(chart p).source`. -/
  δLip : ℝ
  cLip_pos : 0 < cLip
  CLip_pos : 0 < CLip
  δLip_pos : 0 < δLip
  le_dist_of_mem_closedBall : ∀ p : Y,
    ∀ z₁ ∈ Metric.closedBall (0 : ℂ × ℝ) r₀, ∀ z₂ ∈ Metric.closedBall (0 : ℂ × ℝ) r₀,
      cLip * ‖z₁ - z₂‖ ≤ ‖emb ((chart p).symm z₁) - emb ((chart p).symm z₂)‖
  dist_le_of_mem_closedBall : ∀ p : Y,
    ∀ z₁ ∈ Metric.closedBall (0 : ℂ × ℝ) r₀, ∀ z₂ ∈ Metric.closedBall (0 : ℂ × ℝ) r₀,
      ‖emb ((chart p).symm z₁) - emb ((chart p).symm z₂)‖ ≤ CLip * ‖z₁ - z₂‖
  mem_source_of_dist_lt : ∀ p y : Y, ‖emb p - emb y‖ < δLip →
    y ∈ (chart p).source ∧ chart p y ∈ Metric.ball (0 : ℂ × ℝ) (r₀ / 2)
  /-- Uniform transition map domain radius. -/
  rTr : ℝ
  /-- Ambient distance threshold for chart transition control. -/
  δTr : ℝ
  /-- Uniform `C¹` bound for chart transitions. -/
  CTr : ℝ
  /-- Uniform `C²` bound for chart transitions. -/
  M₂ : ℝ
  /-- Almost-complex Gram deviation constant for chart transitions. -/
  CAnti : ℝ
  rTr_pos : 0 < rTr
  rTr_le : rTr ≤ r₀ / 2
  δTr_pos : 0 < δTr
  δTr_le : δTr ≤ δLip
  CTr_pos : 0 < CTr
  M₂_nonneg : 0 ≤ M₂
  CAnti_nonneg : 0 ≤ CAnti
  trans_mapsTo : ∀ p q : Y, ‖emb p - emb q‖ < δTr →
    ∀ z ∈ Metric.closedBall (0 : ℂ × ℝ) rTr,
      (chart p).symm z ∈ (chart q).source ∧
      chart q ((chart p).symm z) ∈ Metric.ball (0 : ℂ × ℝ) r₀
  trans_contDiffOn : ∀ p q : Y, ‖emb p - emb q‖ < δTr →
    ContDiffOn ℝ ∞ (fun z ↦ chart q ((chart p).symm z)) (Metric.ball (0 : ℂ × ℝ) rTr)
  trans_fderiv_le : ∀ p q : Y, ‖emb p - emb q‖ < δTr →
    ∀ z ∈ Metric.ball (0 : ℂ × ℝ) rTr,
      ‖fderiv ℝ (fun u ↦ chart q ((chart p).symm u)) z‖ ≤ CTr
  trans_fderiv2_le : ∀ p q : Y, ‖emb p - emb q‖ < δTr →
    ∀ z ∈ Metric.ball (0 : ℂ × ℝ) rTr,
      ‖fderiv ℝ (fderiv ℝ (fun u ↦ chart q ((chart p).symm u))) z‖ ≤ M₂
  trans_gram_bound : ∀ p q : Y, ‖emb p - emb q‖ < δTr →
    let A : ℂ →L[ℝ] ℂ :=
      (ContinuousLinearMap.fst ℝ ℂ ℝ).comp
        ((fderiv ℝ (fun z ↦ chart q ((chart p).symm z)) 0).comp
          (ContinuousLinearMap.inl ℝ ℂ ℝ))
    |‖A 1‖ ^ 2 - 1| ≤ CAnti * ‖emb p - emb q‖ ∧
    |‖A Complex.I‖ ^ 2 - 1| ≤ CAnti * ‖emb p - emb q‖ ∧
    |cpxInner (A 1) (A Complex.I)| ≤ CAnti * ‖emb p - emb q‖

/-- Ambient Euclidean distance on `Y` induced by a `UniformContactAtlas`. -/
@[expose] noncomputable def UniformContactAtlas.distY
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1} (U : UniformContactAtlas α) (p q : Y) : ℝ :=
  ‖U.emb p - U.emb q‖

theorem UniformContactAtlas.distY_def
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1} (U : UniformContactAtlas α) (p q : Y) :
    U.distY p q = ‖U.emb p - U.emb q‖ := rfl

@[simp] theorem UniformContactAtlas.distY_self
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1} (U : UniformContactAtlas α) (p : Y) :
    U.distY p p = 0 := by simp [UniformContactAtlas.distY_def]

end UniformAtlasStructure

section FiniteCoverBounds

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1}

private theorem closedBall_mul_subset_target (C : FiniteDarbouxCover α) (j : Fin C.J)
    {c : ℝ} (hc4 : c ≤ 4) :
    Metric.closedBall (0 : ℂ × ℝ) (c * C.ρ j) ⊆ (C.φ j).target := fun _ hz ↦
  C.closedBall_subset_target j (mem_closedBall_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp hz).trans (mul_le_mul_of_nonneg_right hc4 (C.ρ_pos j).le)))

private theorem isCompact_symm_closedBall (C : FiniteDarbouxCover α) (j : Fin C.J)
    {c : ℝ} (hc4 : c ≤ 4) :
    IsCompact ((C.φ j).symm '' Metric.closedBall (0 : ℂ × ℝ) (c * C.ρ j)) :=
  (isCompact_closedBall 0 (c * C.ρ j)).image_of_continuousOn
    ((C.φ j).symm.toOpenPartialHomeomorph.continuousOn.mono
      (closedBall_mul_subset_target C j hc4))

private theorem exists_gram_upper_bound (C : FiniteDarbouxCover α) :
    ∃ M_g : ℝ, 1 ≤ M_g ∧ ∀ j : Fin C.J, ∀ z ∈ Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ j),
      C.normGram (C.φ j) ((C.φ j).symm z) 1 1 ≤ M_g ∧
      |C.normGram (C.φ j) ((C.φ j).symm z) 1 Complex.I| ≤ M_g ∧
      C.normGram (C.φ j) ((C.φ j).symm z) Complex.I Complex.I ≤ M_g := by
  have hper : ∀ j : Fin C.J, ∃ Mj : ℝ, 1 ≤ Mj ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ j),
        C.normGram (C.φ j) ((C.φ j).symm z) 1 1 ≤ Mj ∧
        |C.normGram (C.φ j) ((C.φ j).symm z) 1 Complex.I| ≤ Mj ∧
        C.normGram (C.φ j) ((C.φ j).symm z) Complex.I Complex.I ≤ Mj := by
    intro j
    set K := Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ j)
    have hK : IsCompact K := isCompact_closedBall 0 (2 * C.ρ j)
    have hKne : K.Nonempty := ⟨0, mem_closedBall_self (by linarith [C.ρ_pos j])⟩
    have hKsub : K ⊆ Metric.ball (0 : ℂ × ℝ) (4 * C.ρ j) := fun z hz ↦
      mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz)
        (by linarith [C.ρ_pos j]))
    obtain ⟨z1, _, hz1⟩ :=
      hK.exists_isMaxOn hKne ((C.normGram_smooth j 1 1).continuousOn.mono hKsub)
    obtain ⟨z2, _, hz2⟩ :=
      hK.exists_isMaxOn hKne ((C.normGram_smooth j 1 Complex.I).continuousOn.mono hKsub).abs
    obtain ⟨z3, _, hz3⟩ :=
      hK.exists_isMaxOn hKne ((C.normGram_smooth j Complex.I Complex.I).continuousOn.mono hKsub)
    set Mj := max 1 (max (C.normGram (C.φ j) ((C.φ j).symm z1) 1 1)
      (max |C.normGram (C.φ j) ((C.φ j).symm z2) 1 Complex.I|
        (C.normGram (C.φ j) ((C.φ j).symm z3) Complex.I Complex.I)))
    refine ⟨Mj, le_max_left _ _, fun z hz ↦ ⟨?_, ?_, ?_⟩⟩
    · exact (hz1 hz).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hz2 hz).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (hz3 hz).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  choose Mj hMj hbd using hper
  have hne : (Finset.univ : Finset (Fin C.J)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp C.J_pos)
  obtain ⟨jM, _, hjM⟩ := Finset.exists_max_image Finset.univ Mj hne
  exact ⟨Mj jM, hMj jM, fun j z hz ↦
    ⟨(hbd j z hz).1.trans (hjM j (Finset.mem_univ j)),
     (hbd j z hz).2.1.trans (hjM j (Finset.mem_univ j)),
     (hbd j z hz).2.2.trans (hjM j (Finset.mem_univ j))⟩⟩

private theorem exists_gram_lipschitz (C : FiniteDarbouxCover α) :
    ∃ L_g : ℝ, 0 ≤ L_g ∧ ∀ k : Fin C.J,
      ∀ z₁ ∈ Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ k),
      ∀ z₂ ∈ Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ k),
        |C.normGram (C.φ k) ((C.φ k).symm z₁) 1 1 -
          C.normGram (C.φ k) ((C.φ k).symm z₂) 1 1| ≤ L_g * ‖z₁ - z₂‖ ∧
        |C.normGram (C.φ k) ((C.φ k).symm z₁) 1 Complex.I -
          C.normGram (C.φ k) ((C.φ k).symm z₂) 1 Complex.I| ≤ L_g * ‖z₁ - z₂‖ ∧
        |C.normGram (C.φ k) ((C.φ k).symm z₁) Complex.I Complex.I -
          C.normGram (C.φ k) ((C.φ k).symm z₂) Complex.I Complex.I| ≤ L_g * ‖z₁ - z₂‖ := by
  have hper : ∀ k : Fin C.J, ∃ Lk : ℝ, 0 ≤ Lk ∧
      ∀ z₁ ∈ Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ k),
      ∀ z₂ ∈ Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ k),
        |C.normGram (C.φ k) ((C.φ k).symm z₁) 1 1 -
          C.normGram (C.φ k) ((C.φ k).symm z₂) 1 1| ≤ Lk * ‖z₁ - z₂‖ ∧
        |C.normGram (C.φ k) ((C.φ k).symm z₁) 1 Complex.I -
          C.normGram (C.φ k) ((C.φ k).symm z₂) 1 Complex.I| ≤ Lk * ‖z₁ - z₂‖ ∧
        |C.normGram (C.φ k) ((C.φ k).symm z₁) Complex.I Complex.I -
          C.normGram (C.φ k) ((C.φ k).symm z₂) Complex.I Complex.I| ≤ Lk * ‖z₁ - z₂‖ := by
    intro k
    set K := Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ k)
    have hK : IsCompact K := isCompact_closedBall 0 (2 * C.ρ k)
    have hKne : K.Nonempty := ⟨0, mem_closedBall_self (by linarith [C.ρ_pos k])⟩
    have hKsub : K ⊆ Metric.ball (0 : ℂ × ℝ) (4 * C.ρ k) := fun z hz ↦
      mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz)
        (by linarith [C.ρ_pos k]))
    have hD : ∀ w₁ w₂ : ℂ, ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ z₁ ∈ K, ∀ z₂ ∈ K,
        |C.normGram (C.φ k) ((C.φ k).symm z₁) w₁ w₂ -
          C.normGram (C.φ k) ((C.φ k).symm z₂) w₁ w₂| ≤ Cw * ‖z₁ - z₂‖ := by
      intro w₁ w₂
      have hcd := C.normGram_smooth k w₁ w₂
      have hDc := (hcd.fderiv_of_isOpen Metric.isOpen_ball (m := 1) (by simp)).continuousOn
      obtain ⟨z0, _, hz0⟩ := hK.exists_isMaxOn hKne (hDc.mono hKsub).norm
      refine ⟨‖fderiv ℝ (fun z ↦ C.normGram (C.φ k) ((C.φ k).symm z) w₁ w₂) z0‖, norm_nonneg _,
        fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (s := K) (f := fun z ↦ C.normGram (C.φ k) ((C.φ k).symm z) w₁ w₂)
        (fun z hz ↦
          (hcd.contDiffAt (Metric.isOpen_ball.mem_nhds (hKsub hz))).differentiableAt (by simp))
        (fun z hz ↦ hz0 hz) (convex_closedBall 0 (2 * C.ρ k)) hz₂ hz₁
      simpa [Real.norm_eq_abs] using hmvt
    obtain ⟨C1, hC1, hbd1⟩ := hD 1 1
    obtain ⟨C2, hC2, hbd2⟩ := hD 1 Complex.I
    obtain ⟨C3, hC3, hbd3⟩ := hD Complex.I Complex.I
    set Lk := max C1 (max C2 C3)
    exact ⟨Lk, le_trans hC1 (le_max_left _ _), fun z₁ hz₁ z₂ hz₂ ↦
      ⟨(hbd1 z₁ hz₁ z₂ hz₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
       (hbd2 z₁ hz₁ z₂ hz₂).trans (mul_le_mul_of_nonneg_right
         ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)),
       (hbd3 z₁ hz₁ z₂ hz₂).trans (mul_le_mul_of_nonneg_right
         ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))⟩⟩
  choose Lk hLk hbd using hper
  have hne : (Finset.univ : Finset (Fin C.J)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp C.J_pos)
  obtain ⟨k0, _, hk0⟩ := Finset.exists_max_image Finset.univ Lk hne
  exact ⟨Lk k0, hLk k0, fun k z₁ hz₁ z₂ hz₂ ↦
    ⟨(hbd k z₁ hz₁ z₂ hz₂).1.trans
      (mul_le_mul_of_nonneg_right (hk0 k (Finset.mem_univ k)) (norm_nonneg _)),
     (hbd k z₁ hz₁ z₂ hz₂).2.1.trans
      (mul_le_mul_of_nonneg_right (hk0 k (Finset.mem_univ k)) (norm_nonneg _)),
     (hbd k z₁ hz₁ z₂ hz₂).2.2.trans
      (mul_le_mul_of_nonneg_right (hk0 k (Finset.mem_univ k)) (norm_nonneg _))⟩⟩

private theorem exists_finite_biLipschitz (C : FiniteDarbouxCover α) {N : ℕ}
    {emb : Y → EuclideanSpace ℝ (Fin N)}
    (hemb_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ emb)
    (hemb_inj : Function.Injective emb)
    (hemb_imm : ∀ y : Y, Function.Injective
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) emb y)) :
    ∃ c_f C_f : ℝ, 0 < c_f ∧ 0 < C_f ∧
      ∀ j : Fin C.J, ∀ z₁ ∈ Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ j),
        ∀ z₂ ∈ Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ j),
          c_f * ‖z₁ - z₂‖ ≤ ‖emb ((C.φ j).symm z₁) - emb ((C.φ j).symm z₂)‖ ∧
          ‖emb ((C.φ j).symm z₁) - emb ((C.φ j).symm z₂)‖ ≤ C_f * ‖z₁ - z₂‖ := by
  have hper : ∀ j : Fin C.J, ∃ cj Cj : ℝ, 0 < cj ∧ 0 < Cj ∧
      ∀ z₁ ∈ Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ j),
        ∀ z₂ ∈ Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ j),
          cj * ‖z₁ - z₂‖ ≤ ‖emb ((C.φ j).symm z₁) - emb ((C.φ j).symm z₂)‖ ∧
          ‖emb ((C.φ j).symm z₁) - emb ((C.φ j).symm z₂)‖ ≤ Cj * ‖z₁ - z₂‖ := by
    intro j
    have hU_sub : Metric.ball (0 : ℂ × ℝ) (4 * C.ρ j) ⊆ (C.φ j).target :=
      Metric.ball_subset_closedBall.trans (C.closedBall_subset_target j)
    have hRU : Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ j) ⊆
        Metric.ball (0 : ℂ × ℝ) (4 * C.ρ j) := fun z hz ↦
      mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz)
        (by linarith [C.ρ_pos j]))
    have hf_cd : ContDiffOn ℝ 2 (fun z ↦ emb ((C.φ j).symm z))
        (Metric.ball (0 : ℂ × ℝ) (4 * C.ρ j)) :=
      contMDiffOn_iff_contDiffOn.mp
        ((hemb_cd.comp_contMDiffOn ((C.φ j).symm.contMDiffOn.mono hU_sub)).of_le (by simp))
    have hf_inj : Set.InjOn (fun z ↦ emb ((C.φ j).symm z))
        (Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ j)) := fun z₁ hz₁ z₂ hz₂ h ↦ by
      have hy := hemb_inj h
      have hri1 : C.φ j ((C.φ j).symm z₁) = z₁ :=
        (C.φ j).toPartialEquiv.right_inv (hU_sub (hRU hz₁))
      have hri2 : C.φ j ((C.φ j).symm z₂) = z₂ :=
        (C.φ j).toPartialEquiv.right_inv (hU_sub (hRU hz₂))
      have := congrArg (C.φ j) hy
      rwa [hri1, hri2] at this
    have hf_imm : ∀ z ∈ Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ j),
        Function.Injective (fderiv ℝ (fun u ↦ emb ((C.φ j).symm u)) z) := by
      intro z hz v₁ v₂ hv
      have hzt : z ∈ (C.φ j).target := hU_sub (hRU hz)
      have hmd₁ := (C.φ j).symm.mdifferentiableAt (by simp) hzt
      have hmd₂ := hemb_cd.mdifferentiableAt (by simp) (x := (C.φ j).symm z)
      have hcomp : ∀ v, fderiv ℝ (fun u ↦ emb ((C.φ j).symm u)) z v =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) emb ((C.φ j).symm z)
            (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) (C.φ j).symm z v) := fun v ↦ by
        have h1 : mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
            (fun u ↦ emb ((C.φ j).symm u)) z v =
            fderiv ℝ (fun u ↦ emb ((C.φ j).symm u)) z v := by
          rw [mfderiv_eq_fderiv]; rfl
        rw [← h1]; exact mfderiv_comp_apply z hmd₂ hmd₁ v
      rw [hcomp v₁, hcomp v₂] at hv
      have hv' := hemb_imm ((C.φ j).symm z) hv
      exact ((C.φ j).symm.isInvertible_mfderiv (by simp) hzt).injective hv'
    exact exists_biLipschitz_on_closedBall (by linarith [C.ρ_pos j]) Metric.isOpen_ball hRU
      hf_cd hf_inj hf_imm
  choose cj Cj hcj hCj hbd using hper
  have hne : (Finset.univ : Finset (Fin C.J)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp C.J_pos)
  obtain ⟨jc, _, hjc⟩ := Finset.exists_min_image Finset.univ cj hne
  obtain ⟨jC, _, hjC⟩ := Finset.exists_max_image Finset.univ Cj hne
  exact ⟨cj jc, Cj jC, hcj jc, hCj jC, fun j z₁ hz₁ z₂ hz₂ ↦
    ⟨(mul_le_mul_of_nonneg_right (hjc j (Finset.mem_univ j)) (norm_nonneg _)).trans
      (hbd j z₁ hz₁ z₂ hz₂).1,
     (hbd j z₁ hz₁ z₂ hz₂).2.trans
      (mul_le_mul_of_nonneg_right (hjC j (Finset.mem_univ j)) (norm_nonneg _))⟩⟩

private theorem exists_finite_sep_K2 [CompactSpace Y] (C : FiniteDarbouxCover α) {N : ℕ}
    {emb : Y → EuclideanSpace ℝ (Fin N)}
    (hemb_cont : Continuous emb) (hemb_inj : Function.Injective emb) :
    ∃ δ_K2 : ℝ, 0 < δ_K2 ∧ ∀ j : Fin C.J,
      ∀ p ∈ (C.φ j).symm '' Metric.closedBall (0 : ℂ × ℝ) (C.ρ j),
      ∀ y : Y, ‖emb p - emb y‖ < δ_K2 →
        y ∈ (C.φ j).source ∧ C.φ j y ∈ Metric.ball (0 : ℂ × ℝ) (2 * C.ρ j) := by
  have hper : ∀ j : Fin C.J, ∃ δj : ℝ, 0 < δj ∧
      ∀ p ∈ (C.φ j).symm '' Metric.closedBall (0 : ℂ × ℝ) (C.ρ j),
      ∀ y : Y, ‖emb p - emb y‖ < δj →
        y ∈ (C.φ j).source ∧ C.φ j y ∈ Metric.ball (0 : ℂ × ℝ) (2 * C.ρ j) := by
    intro j
    have hK : IsCompact ((C.φ j).symm '' Metric.closedBall (0 : ℂ × ℝ) (C.ρ j)) := by
      simpa using isCompact_symm_closedBall C j (c := 1) (by norm_num)
    have hU : IsOpen ((C.φ j).source ∩ (C.φ j) ⁻¹' Metric.ball (0 : ℂ × ℝ) (2 * C.ρ j)) :=
      (C.φ j).toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
        (C.φ j).open_source Metric.isOpen_ball
    have hKU : (C.φ j).symm '' Metric.closedBall (0 : ℂ × ℝ) (C.ρ j) ⊆
        (C.φ j).source ∩ (C.φ j) ⁻¹' Metric.ball (0 : ℂ × ℝ) (2 * C.ρ j) := by
      rintro y ⟨z, hz, rfl⟩
      have hzt := closedBall_mul_subset_target C j (c := 1) (by norm_num) (by simpa using hz)
      refine ⟨(C.φ j).map_target hzt, ?_⟩
      have hri : C.φ j ((C.φ j).symm z) = z := (C.φ j).toPartialEquiv.right_inv hzt
      rw [mem_preimage, hri, mem_ball_zero_iff]
      exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith [C.ρ_pos j])
    exact exists_pos_forall_mem_of_isCompact_subset_isOpen hemb_cont hemb_inj hK hU hKU
  choose δj hδj hbd using hper
  have hne : (Finset.univ : Finset (Fin C.J)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp C.J_pos)
  obtain ⟨j0, _, hj0⟩ := Finset.exists_min_image Finset.univ δj hne
  exact ⟨δj j0, hδj j0, fun j p hp y hdist ↦
    hbd j p hp y (lt_of_lt_of_le hdist (hj0 j (Finset.mem_univ j)))⟩

private theorem exists_finite_transition_bounds [T2Space Y] (C : FiniteDarbouxCover α) :
    ∃ M1_f M2_f : ℝ, 1 ≤ M1_f ∧ 0 ≤ M2_f ∧
      ∀ j k : Fin C.J, ∀ z ∈ Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ j),
        (C.φ j).symm z ∈ (C.φ k).symm '' Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ k) →
        ‖fderiv ℝ (fun u ↦ C.φ k ((C.φ j).symm u)) z‖ ≤ M1_f ∧
        ‖fderiv ℝ (fderiv ℝ (fun u ↦ C.φ k ((C.φ j).symm u))) z‖ ≤ M2_f := by
  have hper : ∀ p : Fin C.J × Fin C.J, ∃ m1 m2 : ℝ, 1 ≤ m1 ∧ 0 ≤ m2 ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ p.1),
        (C.φ p.1).symm z ∈ (C.φ p.2).symm '' Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ p.2) →
        ‖fderiv ℝ (fun u ↦ C.φ p.2 ((C.φ p.1).symm u)) z‖ ≤ m1 ∧
        ‖fderiv ℝ (fderiv ℝ (fun u ↦ C.φ p.2 ((C.φ p.1).symm u))) z‖ ≤ m2 := by
    rintro ⟨j, k⟩
    let Ujk : Set (ℂ × ℝ) := Metric.ball (0 : ℂ × ℝ) (4 * C.ρ j) ∩ (C.φ j).symm ⁻¹' (C.φ k).source
    have hUj_sub : Metric.ball (0 : ℂ × ℝ) (4 * C.ρ j) ⊆ (C.φ j).target :=
      Metric.ball_subset_closedBall.trans (C.closedBall_subset_target j)
    have hUjk_open : IsOpen Ujk :=
      ((C.φ j).symm.toOpenPartialHomeomorph.continuousOn.mono hUj_sub).isOpen_inter_preimage
        Metric.isOpen_ball (C.φ k).open_source
    let Cjk : Set (ℂ × ℝ) := Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ j) ∩
      (C.φ j).symm ⁻¹' ((C.φ k).symm '' Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ k))
    have hK2k_closed : IsClosed ((C.φ k).symm '' Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ k)) :=
      (isCompact_symm_closedBall C k (c := 2) (by norm_num)).isClosed
    have hCjk_comp : IsCompact Cjk := by
      have h1 : IsCompact (Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ j)) :=
        isCompact_closedBall 0 (2 * C.ρ j)
      have hcont : ContinuousOn (C.φ j).symm (Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ j)) :=
        (C.φ j).symm.toOpenPartialHomeomorph.continuousOn.mono
          (closedBall_mul_subset_target C j (c := 2) (by norm_num))
      exact h1.of_isClosed_subset
        (hcont.preimage_isClosed_of_isClosed isClosed_closedBall hK2k_closed)
        (fun _ hz ↦ hz.1)
    have hCjk_sub : Cjk ⊆ Ujk := fun z hz ↦ by
      refine ⟨mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz.1)
        (by linarith [C.ρ_pos j])), ?_⟩
      obtain ⟨w, hw, heq⟩ := hz.2
      rw [mem_preimage, ← heq]
      exact (C.φ k).map_target (closedBall_mul_subset_target C k (c := 2) (by norm_num) hw)
    have htr_cd : ContDiffOn ℝ ∞ (fun u ↦ C.φ k ((C.φ j).symm u)) Ujk :=
      contMDiffOn_iff_contDiffOn.mp <|
        (C.φ k).contMDiffOn.comp ((C.φ j).symm.contMDiffOn.mono fun _ hu ↦ hUj_sub hu.1)
          (fun _ hu ↦ hu.2)
    have hD1_cd : ContDiffOn ℝ 1 (fderiv ℝ (fun u ↦ C.φ k ((C.φ j).symm u))) Ujk :=
      htr_cd.fderiv_of_isOpen hUjk_open (m := 1) (by simp)
    have hD1_cont : ContinuousOn (fderiv ℝ (fun u ↦ C.φ k ((C.φ j).symm u))) Ujk :=
      hD1_cd.continuousOn
    have hD2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ (fun u ↦ C.φ k ((C.φ j).symm u)))) Ujk :=
      (hD1_cd.fderiv_of_isOpen hUjk_open (m := 0) (by simp)).continuousOn
    by_cases hne : Cjk.Nonempty
    · obtain ⟨z1, _, hz1⟩ := hCjk_comp.exists_isMaxOn hne (hD1_cont.mono hCjk_sub).norm
      obtain ⟨z2, _, hz2⟩ := hCjk_comp.exists_isMaxOn hne (hD2_cont.mono hCjk_sub).norm
      exact ⟨max ‖fderiv ℝ (fun u ↦ C.φ k ((C.φ j).symm u)) z1‖ 1,
        ‖fderiv ℝ (fderiv ℝ (fun u ↦ C.φ k ((C.φ j).symm u))) z2‖,
        le_max_right _ _, norm_nonneg _, fun z hz1' hz2' ↦
          ⟨(hz1 ⟨hz1', hz2'⟩).trans (le_max_left _ _), hz2 ⟨hz1', hz2'⟩⟩⟩
    · exact ⟨1, 0, le_rfl, le_rfl, fun z hz1' hz2' ↦ absurd ⟨z, hz1', hz2'⟩ hne⟩
  choose m1 m2 hm1 hm2 hbd using hper
  have hne : (Finset.univ : Finset (Fin C.J × Fin C.J)).Nonempty :=
    ⟨(⟨0, C.J_pos⟩, ⟨0, C.J_pos⟩), Finset.mem_univ _⟩
  obtain ⟨p1, _, hp1⟩ := Finset.exists_max_image Finset.univ m1 hne
  obtain ⟨p2, _, hp2⟩ := Finset.exists_max_image Finset.univ m2 hne
  exact ⟨m1 p1, m2 p2, hm1 p1, hm2 p2, fun j k z hz1 hz2 ↦
    ⟨(hbd (j, k) z hz1 hz2).1.trans (hp1 (j, k) (Finset.mem_univ _)),
     (hbd (j, k) z hz1 hz2).2.trans (hp2 (j, k) (Finset.mem_univ _))⟩⟩

end FiniteCoverBounds

section NormalizedCharts

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1}

/-- The `SL(2, ℝ)` equivalence diagonalizing `C.normGram (C.φ j) p` at `p ∈ (C.φ j).source`. -/
private noncomputable def normEquiv (C : FiniteDarbouxCover α) {j : Fin C.J} {p : Y}
    (hp : p ∈ (C.φ j).source) : ℂ ≃L[ℝ] ℂ :=
  sl2SymSqrtEquiv (C.normGram_props (C.φ j) (C.pullback j) hp).1
    (C.normGram_props (C.φ j) (C.pullback j) hp).2

/-- The affine strict contactomorphism of `ℂ × ℝ` centering `C.φ j p` to `0` and diagonalizing
`C.normGram (C.φ j) p`. -/
private noncomputable def normTransform (C : FiniteDarbouxCover α) {j : Fin C.J} {p : Y}
    (hp : p ∈ (C.φ j).source) : Diffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (ℂ × ℝ) ∞ :=
  (heisenbergTranslate (C.φ j p)).symm.trans (sl2ContactMap (normEquiv C hp))

/-- Normalized strict symmetric Darboux chart centered at `p` built from `C.φ j`. -/
private noncomputable def normChart (C : FiniteDarbouxCover α) {j : Fin C.J} {p : Y}
    (hp : p ∈ (C.φ j).source) : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) Y (ℂ × ℝ) ∞ :=
  (C.φ j).trans (normTransform C hp).toPartialDiffeomorph

private noncomputable def dNormFwd (C : FiniteDarbouxCover α) {j : Fin C.J} {p : Y}
    (hp : p ∈ (C.φ j).source) : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ) :=
  ((normEquiv C hp : ℂ →L[ℝ] ℂ).prodMap (ContinuousLinearMap.id ℝ ℝ)).comp
    (heisenbergLin (-(C.φ j p).1))

private noncomputable def dNormInv (C : FiniteDarbouxCover α) {j : Fin C.J} {p : Y}
    (hp : p ∈ (C.φ j).source) : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ) :=
  (heisenbergLin (C.φ j p).1).comp
    (((normEquiv C hp).symm : ℂ →L[ℝ] ℂ).prodMap (ContinuousLinearMap.id ℝ ℝ))

private theorem hasFDerivAt_normTransform (C : FiniteDarbouxCover α) {j : Fin C.J} {p : Y}
    (hp : p ∈ (C.φ j).source) (z : ℂ × ℝ) :
    HasFDerivAt (normTransform C hp : ℂ × ℝ → ℂ × ℝ) (dNormFwd C hp) z :=
  (hasFDerivAt_sl2ContactMap (normEquiv C hp) _).comp z
    (hasFDerivAt_heisenbergTranslate_symm _ z)

private theorem hasFDerivAt_normTransform_symm (C : FiniteDarbouxCover α) {j : Fin C.J} {p : Y}
    (hp : p ∈ (C.φ j).source) (z : ℂ × ℝ) :
    HasFDerivAt ((normTransform C hp).symm : ℂ × ℝ → ℂ × ℝ) (dNormInv C hp) z := by
  have heq : ((sl2ContactMap (normEquiv C hp)).symm : ℂ × ℝ → ℂ × ℝ) =
      sl2ContactMap (normEquiv C hp).symm := funext fun q ↦ by
    rw [sl2ContactMap_symm_apply, sl2ContactMap_apply]
  have h1 : HasFDerivAt ((sl2ContactMap (normEquiv C hp)).symm : ℂ × ℝ → ℂ × ℝ)
      (((normEquiv C hp).symm : ℂ →L[ℝ] ℂ).prodMap (ContinuousLinearMap.id ℝ ℝ)) z := by
    rw [heq]; exact hasFDerivAt_sl2ContactMap (normEquiv C hp).symm z
  exact (hasFDerivAt_heisenbergTranslate _ _).comp z h1

private theorem normChart_source (C : FiniteDarbouxCover α) {j : Fin C.J} {p : Y}
    (hp : p ∈ (C.φ j).source) : (normChart C hp).source = (C.φ j).source := by
  ext y; simp [normChart, Diffeomorph.toPartialDiffeomorph_toPartialEquiv]

private theorem normChart_target (C : FiniteDarbouxCover α) {j : Fin C.J} {p : Y}
    (hp : p ∈ (C.φ j).source) :
    (normChart C hp).target = (normTransform C hp).symm ⁻¹' (C.φ j).target := by
  ext z; simp [normChart, Diffeomorph.toPartialDiffeomorph_toPartialEquiv]

private theorem normChart_apply (C : FiniteDarbouxCover α) {j : Fin C.J} {p : Y}
    (hp : p ∈ (C.φ j).source) (y : Y) :
    normChart C hp y = normTransform C hp (C.φ j y) := by
  simp [normChart, Diffeomorph.toPartialDiffeomorph_toPartialEquiv]

private theorem normChart_symm_apply (C : FiniteDarbouxCover α) {j : Fin C.J} {p : Y}
    (hp : p ∈ (C.φ j).source) (z : ℂ × ℝ) :
    (normChart C hp).symm z = (C.φ j).symm ((normTransform C hp).symm z) := by
  simp [normChart, Diffeomorph.toPartialDiffeomorph_toPartialEquiv]

private theorem normChart_self (C : FiniteDarbouxCover α) {j : Fin C.J} {p : Y}
    (hp : p ∈ (C.φ j).source) : normChart C hp p = 0 := by
  rw [normChart_apply]
  change sl2ContactMap (normEquiv C hp) ((heisenbergTranslate (C.φ j p)).symm (C.φ j p)) = 0
  rw [heisenbergTranslate_symm_self, sl2ContactMap_apply]
  change (normEquiv C hp 0, (0 : ℝ)) = 0
  rw [map_zero]; rfl

private theorem normChart_pullback (C : FiniteDarbouxCover α) {j : Fin C.J} {p : Y}
    (hp : p ∈ (C.φ j).source) :
    ∀ y ∈ (normChart C hp).source, ∀ v : TangentSpace 𝓘(ℝ, E) y,
      symDarbouxForm.1 (normChart C hp y) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (normChart C hp) y v] =
        α.1 y ![v] := by
  intro y hy v
  have hy0 : y ∈ (C.φ j).source := (normChart_source C hp) ▸ hy
  have hT_strict : (normTransform C hp).IsStrictContactomorphism symDarbouxForm symDarbouxForm := by
    have h1 := (isStrictContactomorphism_heisenbergTranslate (C.φ j p)).symm
    have hprops := C.normGram_props (C.φ j) (C.pullback j) hp
    have h2 : (sl2ContactMap (normEquiv C hp)).IsStrictContactomorphism
        symDarbouxForm symDarbouxForm :=
      isStrictContactomorphism_sl2ContactMap fun u v ↦ by
        change cpxOmega (sl2SymSqrtEquiv hprops.1 hprops.2 u)
          (sl2SymSqrtEquiv hprops.1 hprops.2 v) = cpxOmega u v
        rw [sl2SymSqrtEquiv_apply, sl2SymSqrtEquiv_apply]
        exact sl2SymSqrt_preserves_cpxOmega hprops.1 hprops.2 u v
    exact h1.trans h2
  have hmd₁ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (C.φ j) y :=
    (C.φ j).mdifferentiableAt (by simp) hy0
  have hmd₂ : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (normTransform C hp) (C.φ j y) :=
    (normTransform C hp).contMDiff.mdifferentiableAt (by simp)
  have hcoe : (normChart C hp : Y → ℂ × ℝ) = (normTransform C hp) ∘ (C.φ j) :=
    funext (normChart_apply C hp)
  have hcomp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (normChart C hp) y v =
      mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (normTransform C hp) (C.φ j y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (C.φ j) y v) := by
    rw [hcoe]; exact mfderiv_comp_apply y hmd₂ hmd₁ v
  rw [hcomp, normChart_apply]
  have hpbT := SmoothForm.mpullback_apply_one (f := normTransform C hp)
    (normTransform C hp).contMDiff symDarbouxForm (C.φ j y)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (C.φ j) y v)
  rw [← hpbT, Diffeomorph.isStrictContactomorphism_def.mp hT_strict]
  exact C.pullback j y hy0 v

private theorem normChart_normGram_at (C : FiniteDarbouxCover α) {j : Fin C.J} {p : Y}
    (hp : p ∈ (C.φ j).source) {y : Y} (hy : y ∈ (normChart C hp).source) (w₁ w₂ : ℂ) :
    C.normGram (normChart C hp) y w₁ w₂ =
      C.normGram (C.φ j) y ((normEquiv C hp).symm w₁) ((normEquiv C hp).symm w₂) := by
  have hy_φ : y ∈ (C.φ j).source := (normChart_source C hp) ▸ hy
  have hpb := C.normGram_pullback (normChart C hp) (C.φ j) (normChart_pullback C hp)
    (C.pullback j) hy hy_φ w₁ w₂
  have htr_id : (fun z ↦ C.φ j ((normChart C hp).symm z)) =ᶠ[𝓝 (normChart C hp y)]
      ((normTransform C hp).symm : ℂ × ℝ → ℂ × ℝ) := by
    filter_upwards [(normChart C hp).open_target.mem_nhds ((normChart C hp).map_source hy)]
      with z hz
    rw [normChart_symm_apply]
    have hzt : (normTransform C hp).symm z ∈ (C.φ j).target := by
      rwa [normChart_target] at hz
    exact (C.φ j).toPartialEquiv.right_inv hzt
  have hA : ∀ w : ℂ,
      (fderiv ℝ (fun z ↦ C.φ j ((normChart C hp).symm z)) (normChart C hp y) (w, 0)).1 =
        (normEquiv C hp).symm w := fun w ↦ by
    rw [htr_id.fderiv_eq, (hasFDerivAt_normTransform_symm C hp _).fderiv]
    simp [dNormInv, heisenbergLin_apply]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.coe_fst', hA] using hpb

private theorem normChart_normGram_self (C : FiniteDarbouxCover α) {j : Fin C.J} {p : Y}
    (hp : p ∈ (C.φ j).source) (u v : ℂ) :
    C.normGram (normChart C hp) p u v = cpxInner u v := by
  rw [normChart_normGram_at C hp ((normChart_source C hp).symm ▸ hp) u v, C.normGram_bilin]
  have hprops := C.normGram_props (C.φ j) (C.pullback j) hp
  rw [← sl2SymSqrt_gram hprops.1 hprops.2]
  have hS : ∀ w : ℂ,
      sl2SymSqrt (C.normGram (C.φ j) p 1 1) (C.normGram (C.φ j) p 1 Complex.I)
        (C.normGram (C.φ j) p Complex.I Complex.I) ((normEquiv C hp).symm w) = w := fun w ↦ by
    have h1 := sl2SymSqrtEquiv_apply hprops.1 hprops.2 ((normEquiv C hp).symm w)
    rw [← h1]
    exact (normEquiv C hp).apply_symm_apply w
  rw [hS u, hS v]

end NormalizedCharts

section Existence

/-- **Existence of a uniform strict symmetric Darboux atlas** on any compact, Hausdorff, nonempty,
boundaryless $C^\infty$ contact three-manifold `(Y, α)` modeled on `𝓘(ℝ, E)`. -/
theorem exists_uniformContactAtlas
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    [CompactSpace Y] [T2Space Y] [Nonempty Y]
    (hdim : Module.finrank ℝ E = 3)
    {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1} (hα : α.IsContactForm) :
    Nonempty (UniformContactAtlas α) := by
  classical
  -- Step 1: Whitney embedding and finite Darboux cover with smooth unimodular contact metric.
  obtain ⟨N, emb, hemb_cd, hemb_closed, hemb_imm⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := Y)
  have hemb_cont : Continuous emb := hemb_closed.continuous
  have hemb_inj : Function.Injective emb := hemb_closed.injective
  obtain ⟨C⟩ := exists_finiteDarbouxCover hdim hα
  -- Step 2: Uniform finite-cover bounds.
  have hJ_ne : (Finset.univ : Finset (Fin C.J)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp C.J_pos)
  obtain ⟨jρ, _, hjρ⟩ := Finset.exists_min_image Finset.univ C.ρ hJ_ne
  set ρ_min : ℝ := C.ρ jρ
  have hρ_min_pos : 0 < ρ_min := C.ρ_pos jρ
  have hρ_min_le : ∀ j : Fin C.J, ρ_min ≤ C.ρ j := fun j ↦ hjρ j (Finset.mem_univ j)
  obtain ⟨M_g, hM_g_ge, hgram_bd⟩ := exists_gram_upper_bound C
  obtain ⟨L_g, hL_g_nn, hgram_lip⟩ := exists_gram_lipschitz C
  obtain ⟨c_f, C_f, hc_f_pos, hC_f_pos, hbilip_fin⟩ :=
    exists_finite_biLipschitz C hemb_cd hemb_inj hemb_imm
  obtain ⟨δ_K2, hδ_K2_pos, hsep_K2⟩ := exists_finite_sep_K2 C hemb_cont hemb_inj
  obtain ⟨M1_f, M2_f, hM1_ge, hM2_nn, htrans_fin⟩ := exists_finite_transition_bounds C
  -- Step 3: Normalized chart centered at every `p : Y`.
  choose idx hidx_src hidx_ball using C.covers
  let chart (p : Y) : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) Y (ℂ × ℝ) ∞ :=
    normChart C (hidx_src p)
  have hp_in_K : ∀ p : Y, C.φ (idx p) p ∈ Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ (idx p)) :=
    fun p ↦ mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp (hidx_ball p)).le.trans
      (by linarith [C.ρ_pos (idx p)]))
  have hp_in_K1 : ∀ p : Y,
      p ∈ (C.φ (idx p)).symm '' Metric.closedBall (0 : ℂ × ℝ) (C.ρ (idx p)) := fun p ↦
    ⟨C.φ (idx p) p, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp (hidx_ball p)).le,
      (C.φ (idx p)).toPartialEquiv.left_inv (hidx_src p)⟩
  -- Step 4: Uniform operator norm bounds `C_S` and `C_T` for `normEquiv` and `normTransform`.
  let C_S : ℝ := 4 * M_g + 2
  have hC_S_ge : 1 ≤ C_S := by dsimp [C_S]; linarith
  have hC_S_pos : 0 < C_S := by linarith
  let C_T : ℝ := 2 * C_S
  have hC_T_pos : 0 < C_T := by positivity
  have hS_norm : ∀ p : Y,
      ‖(normEquiv C (hidx_src p) : ℂ →L[ℝ] ℂ)‖ ≤ C_S ∧
      ‖((normEquiv C (hidx_src p)).symm : ℂ →L[ℝ] ℂ)‖ ≤ C_S := by
    intro p
    have hbd := hgram_bd (idx p) (C.φ (idx p) p) (hp_in_K p)
    have hli : (C.φ (idx p)).symm (C.φ (idx p) p) = p :=
      (C.φ (idx p)).toPartialEquiv.left_inv (hidx_src p)
    rw [hli] at hbd
    have hprops := C.normGram_props (C.φ (idx p)) (C.pullback (idx p)) (hidx_src p)
    refine ⟨(norm_sl2SymSqrtEquiv_le hprops.1 hprops.2).trans (by dsimp [C_S]; linarith),
      (norm_sl2SymSqrtEquiv_symm_le hprops.1 hprops.2).trans (by dsimp [C_S]; linarith)⟩
  have hdT_norm : ∀ p : Y,
      ‖dNormFwd C (hidx_src p)‖ ≤ C_T ∧ ‖dNormInv C (hidx_src p)‖ ≤ C_T := by
    intro p
    have hφp_le : ‖(C.φ (idx p) p).1‖ ≤ 1 :=
      (norm_fst_le _).trans ((mem_ball_zero_iff.mp (hidx_ball p)).le.trans (C.ρ_le_one (idx p)))
    have hH1 : ‖heisenbergLin (-(C.φ (idx p) p).1)‖ ≤ 2 := by
      calc ‖heisenbergLin (-(C.φ (idx p) p).1)‖ ≤ 1 + ‖-(C.φ (idx p) p).1‖ :=
            norm_heisenbergLin_le _
        _ = 1 + ‖(C.φ (idx p) p).1‖ := by rw [norm_neg]
        _ ≤ 2 := by linarith
    have hH2 : ‖heisenbergLin (C.φ (idx p) p).1‖ ≤ 2 :=
      (norm_heisenbergLin_le _).trans (by linarith)
    have hL1 : ‖(normEquiv C (hidx_src p) : ℂ →L[ℝ] ℂ).prodMap
        (ContinuousLinearMap.id ℝ ℝ)‖ ≤ C_S :=
      (norm_sl2ContactMap_lin_le _).trans (max_le (hS_norm p).1 hC_S_ge)
    have hL2 : ‖((normEquiv C (hidx_src p)).symm : ℂ →L[ℝ] ℂ).prodMap
        (ContinuousLinearMap.id ℝ ℝ)‖ ≤ C_S :=
      (norm_sl2ContactMap_lin_le _).trans (max_le (hS_norm p).2 hC_S_ge)
    refine ⟨?_, ?_⟩
    · calc ‖dNormFwd C (hidx_src p)‖
          ≤ ‖(normEquiv C (hidx_src p) : ℂ →L[ℝ] ℂ).prodMap (ContinuousLinearMap.id ℝ ℝ)‖ *
              ‖heisenbergLin (-(C.φ (idx p) p).1)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ C_S * 2 := mul_le_mul hL1 hH1 (norm_nonneg _) hC_S_pos.le
        _ = C_T := by ring
    · calc ‖dNormInv C (hidx_src p)‖
          ≤ ‖heisenbergLin (C.φ (idx p) p).1‖ *
              ‖((normEquiv C (hidx_src p)).symm : ℂ →L[ℝ] ℂ).prodMap
                (ContinuousLinearMap.id ℝ ℝ)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 2 * C_S := mul_le_mul hH2 hL2 (norm_nonneg _) (by positivity)
        _ = C_T := by ring
  have hTinv_lip : ∀ p z₁ z₂,
      ‖(normTransform C (hidx_src p)).symm z₁ - (normTransform C (hidx_src p)).symm z₂‖ ≤
        C_T * ‖z₁ - z₂‖ := fun p z₁ z₂ ↦
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := (normTransform C (hidx_src p)).symm) (s := Set.univ) (C := C_T)
      (fun z _ ↦ (hasFDerivAt_normTransform_symm C (hidx_src p) z).differentiableAt)
      (fun z _ ↦ by
        rw [(hasFDerivAt_normTransform_symm C (hidx_src p) z).fderiv]; exact (hdT_norm p).2)
      convex_univ (mem_univ z₂) (mem_univ z₁)
  have hTfwd_lip : ∀ p w₁ w₂,
      ‖normTransform C (hidx_src p) w₁ - normTransform C (hidx_src p) w₂‖ ≤
        C_T * ‖w₁ - w₂‖ := fun p w₁ w₂ ↦
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := normTransform C (hidx_src p)) (s := Set.univ) (C := C_T)
      (fun z _ ↦ (hasFDerivAt_normTransform C (hidx_src p) z).differentiableAt)
      (fun z _ ↦ by
        rw [(hasFDerivAt_normTransform C (hidx_src p) z).fderiv]; exact (hdT_norm p).1)
      convex_univ (mem_univ w₂) (mem_univ w₁)
  -- Step 5: Uniform radius `r₀`, bi-Lipschitz constants `cLip, CLip, δLip`, and transitions.
  let r₀ : ℝ := min (ρ_min / (2 * C_T)) 1
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) zero_lt_one
  have hr₀_le_one : r₀ ≤ 1 := min_le_right _ _
  have hTinv_maps : ∀ p : Y, ∀ z ∈ Metric.closedBall (0 : ℂ × ℝ) r₀,
      (normTransform C (hidx_src p)).symm z ∈
        Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ (idx p)) := by
    intro p z hz
    have h0 : (normTransform C (hidx_src p)).symm 0 = C.φ (idx p) p := by
      have h := normChart_self C (hidx_src p)
      rw [normChart_apply] at h
      rw [← h, (normTransform C (hidx_src p)).symm_apply_apply]
    have hdist : ‖(normTransform C (hidx_src p)).symm z - C.φ (idx p) p‖ ≤ C_T * r₀ := by
      rw [← h0]
      calc ‖(normTransform C (hidx_src p)).symm z - (normTransform C (hidx_src p)).symm 0‖
          ≤ C_T * ‖z - 0‖ := hTinv_lip p z 0
        _ = C_T * ‖z‖ := by rw [sub_zero]
        _ ≤ C_T * r₀ := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hC_T_pos.le
    have hCTr₀ : C_T * r₀ ≤ ρ_min / 2 := by
      have hle : r₀ ≤ ρ_min / (2 * C_T) := min_le_left _ _
      have := mul_le_mul_of_nonneg_left hle hC_T_pos.le
      rwa [show C_T * (ρ_min / (2 * C_T)) = ρ_min / 2 by field_simp [hC_T_pos.ne']] at this
    rw [mem_closedBall_zero_iff]
    have h1 : ‖C.φ (idx p) p‖ ≤ C.ρ (idx p) := (mem_ball_zero_iff.mp (hidx_ball p)).le
    have h2 : ρ_min ≤ C.ρ (idx p) := hρ_min_le (idx p)
    calc ‖(normTransform C (hidx_src p)).symm z‖
        ≤ ‖(normTransform C (hidx_src p)).symm z - C.φ (idx p) p‖ + ‖C.φ (idx p) p‖ := by
          simpa [sub_add_cancel] using
            norm_add_le ((normTransform C (hidx_src p)).symm z - C.φ (idx p) p) (C.φ (idx p) p)
      _ ≤ 2 * C.ρ (idx p) := by linarith
  have hcb_target : ∀ p : Y, Metric.closedBall (0 : ℂ × ℝ) r₀ ⊆ (chart p).target := fun p z hz ↦ by
    rw [normChart_target, mem_preimage]
    exact closedBall_mul_subset_target C (idx p) (c := 2) (by norm_num) (hTinv_maps p z hz)
  let cLip : ℝ := c_f / C_T
  let CLip : ℝ := C_f * C_T
  let δLip : ℝ := min δ_K2 (c_f * r₀ / (2 * C_T))
  have hc_lip_pos : 0 < cLip := by positivity
  have hC_lip_pos : 0 < CLip := by positivity
  have hδ_lip_pos : 0 < δLip := lt_min hδ_K2_pos (by positivity)
  have hle_dist : ∀ p : Y,
      ∀ z₁ ∈ Metric.closedBall (0 : ℂ × ℝ) r₀, ∀ z₂ ∈ Metric.closedBall (0 : ℂ × ℝ) r₀,
        cLip * ‖z₁ - z₂‖ ≤ ‖emb ((chart p).symm z₁) - emb ((chart p).symm z₂)‖ := by
    intro p z₁ hz₁ z₂ hz₂
    rw [normChart_symm_apply, normChart_symm_apply]
    have h1 := (hbilip_fin (idx p) ((normTransform C (hidx_src p)).symm z₁) (hTinv_maps p z₁ hz₁)
      ((normTransform C (hidx_src p)).symm z₂) (hTinv_maps p z₂ hz₂)).1
    have h2 : ‖z₁ - z₂‖ ≤
        C_T * ‖(normTransform C (hidx_src p)).symm z₁ -
          (normTransform C (hidx_src p)).symm z₂‖ := by
      have := hTfwd_lip p ((normTransform C (hidx_src p)).symm z₁)
        ((normTransform C (hidx_src p)).symm z₂)
      simpa [(normTransform C (hidx_src p)).apply_symm_apply] using this
    have h3 : (1 / C_T) * ‖z₁ - z₂‖ ≤
        ‖(normTransform C (hidx_src p)).symm z₁ - (normTransform C (hidx_src p)).symm z₂‖ := by
      rw [one_div, inv_mul_le_iff₀ hC_T_pos]; exact h2
    calc cLip * ‖z₁ - z₂‖ = c_f * ((1 / C_T) * ‖z₁ - z₂‖) := by dsimp [cLip]; ring
      _ ≤ c_f * ‖(normTransform C (hidx_src p)).symm z₁ -
            (normTransform C (hidx_src p)).symm z₂‖ :=
          mul_le_mul_of_nonneg_left h3 hc_f_pos.le
      _ ≤ _ := h1
  have hdist_le : ∀ p : Y,
      ∀ z₁ ∈ Metric.closedBall (0 : ℂ × ℝ) r₀, ∀ z₂ ∈ Metric.closedBall (0 : ℂ × ℝ) r₀,
        ‖emb ((chart p).symm z₁) - emb ((chart p).symm z₂)‖ ≤ CLip * ‖z₁ - z₂‖ := by
    intro p z₁ hz₁ z₂ hz₂
    rw [normChart_symm_apply, normChart_symm_apply]
    have h1 := (hbilip_fin (idx p) ((normTransform C (hidx_src p)).symm z₁) (hTinv_maps p z₁ hz₁)
      ((normTransform C (hidx_src p)).symm z₂) (hTinv_maps p z₂ hz₂)).2
    calc ‖emb ((C.φ (idx p)).symm ((normTransform C (hidx_src p)).symm z₁)) -
          emb ((C.φ (idx p)).symm ((normTransform C (hidx_src p)).symm z₂))‖
        ≤ C_f * ‖(normTransform C (hidx_src p)).symm z₁ -
            (normTransform C (hidx_src p)).symm z₂‖ := h1
      _ ≤ C_f * (C_T * ‖z₁ - z₂‖) := mul_le_mul_of_nonneg_left (hTinv_lip p z₁ z₂) hC_f_pos.le
      _ = CLip * ‖z₁ - z₂‖ := by dsimp [CLip]; ring
  have hmem_src_lt : ∀ p y : Y, ‖emb p - emb y‖ < δLip →
      y ∈ (chart p).source ∧ chart p y ∈ Metric.ball (0 : ℂ × ℝ) (r₀ / 2) := by
    intro p y hdist
    obtain ⟨hy_src, hy_ball⟩ := hsep_K2 (idx p) p (hp_in_K1 p) y
      (lt_of_lt_of_le hdist (min_le_left _ _))
    refine ⟨(normChart_source C (hidx_src p)).symm ▸ hy_src, ?_⟩
    rw [mem_ball_zero_iff]
    have h1 := (hbilip_fin (idx p) (C.φ (idx p) p) (hp_in_K p)
      (C.φ (idx p) y) (Metric.ball_subset_closedBall hy_ball)).1
    have hli_p : (C.φ (idx p)).symm (C.φ (idx p) p) = p :=
      (C.φ (idx p)).toPartialEquiv.left_inv (hidx_src p)
    have hli_y : (C.φ (idx p)).symm (C.φ (idx p) y) = y :=
      (C.φ (idx p)).toPartialEquiv.left_inv hy_src
    rw [hli_p, hli_y] at h1
    have h2 : ‖chart p y‖ ≤ C_T * ‖C.φ (idx p) y - C.φ (idx p) p‖ := by
      have := hTfwd_lip p (C.φ (idx p) y) (C.φ (idx p) p)
      have h0 : normTransform C (hidx_src p) (C.φ (idx p) p) = 0 := by
        rw [← normChart_apply]; exact normChart_self C (hidx_src p)
      rw [h0, sub_zero] at this
      rwa [normChart_apply]
    rw [norm_sub_rev (C.φ (idx p) y) (C.φ (idx p) p)] at h2
    have h3 : ‖C.φ (idx p) p - C.φ (idx p) y‖ < r₀ / (2 * C_T) := by
      have hlt : ‖emb p - emb y‖ < c_f * r₀ / (2 * C_T) :=
        lt_of_lt_of_le hdist (min_le_right _ _)
      have : c_f * ‖C.φ (idx p) p - C.φ (idx p) y‖ < c_f * (r₀ / (2 * C_T)) := by
        calc c_f * ‖C.φ (idx p) p - C.φ (idx p) y‖ ≤ ‖emb p - emb y‖ := h1
          _ < c_f * r₀ / (2 * C_T) := hlt
          _ = c_f * (r₀ / (2 * C_T)) := by ring
      exact lt_of_mul_lt_mul_left this hc_f_pos.le
    calc ‖chart p y‖ ≤ C_T * ‖C.φ (idx p) p - C.φ (idx p) y‖ := h2
      _ < C_T * (r₀ / (2 * C_T)) := mul_lt_mul_of_pos_left h3 hC_T_pos
      _ = r₀ / 2 := by field_simp [hC_T_pos.ne']
  let δTr : ℝ := δLip / 2
  let rTr : ℝ := min (r₀ / 2) (δLip / (4 * CLip))
  let CTr : ℝ := C_T ^ 2 * M1_f
  let M₂ : ℝ := C_T ^ 3 * M2_f
  let CAnti : ℝ := 4 * C_S ^ 2 * CTr ^ 2 * (L_g / c_f)
  have hδ_tr_pos : 0 < δTr := by positivity
  have hδ_tr_le : δTr ≤ δLip := by dsimp [δTr]; linarith
  have hr_tr_pos : 0 < rTr := lt_min (by positivity) (by positivity)
  have hr_tr_le : rTr ≤ r₀ / 2 := min_le_left _ _
  have hC_tr_pos : 0 < CTr := by positivity
  have htrans_geom : ∀ p q : Y, ‖emb p - emb q‖ < δTr →
      ∀ z ∈ Metric.closedBall (0 : ℂ × ℝ) rTr,
        (chart p).symm z ∈ (chart q).source ∧
        chart q ((chart p).symm z) ∈ Metric.ball (0 : ℂ × ℝ) r₀ ∧
        (C.φ (idx p)).symm ((normTransform C (hidx_src p)).symm z) ∈
          (C.φ (idx q)).symm '' Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ (idx q)) := by
    intro p q hpq z hz
    have hz_r0 : z ∈ Metric.closedBall (0 : ℂ × ℝ) r₀ :=
      mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans
        (hr_tr_le.trans (by linarith)))
    have hdist_pz : ‖emb ((chart p).symm z) - emb p‖ ≤ CLip * rTr := by
      have h0 : (chart p).symm 0 = p := by
        have hli : (chart p).symm (chart p p) = p :=
          (chart p).toPartialEquiv.left_inv ((normChart_source C (hidx_src p)).symm ▸ hidx_src p)
        rwa [normChart_self] at hli
      have h1 := hdist_le p z hz_r0 0 (mem_closedBall_self hr₀_pos.le)
      rw [h0, sub_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hC_lip_pos.le)
    have hCr_lt : CLip * rTr ≤ δLip / 4 := by
      have hle : rTr ≤ δLip / (4 * CLip) := min_le_right _ _
      have := mul_le_mul_of_nonneg_left hle hC_lip_pos.le
      rwa [show CLip * (δLip / (4 * CLip)) = δLip / 4 by field_simp [hC_lip_pos.ne']] at this
    have hdist_qz : ‖emb q - emb ((chart p).symm z)‖ < δLip := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (emb q) (emb p) (emb ((chart p).symm z))
      rw [norm_sub_rev (emb q) (emb p), norm_sub_rev (emb p) (emb ((chart p).symm z))] at htri
      dsimp only [δTr] at hpq
      linarith
    obtain ⟨hsrc_q, hball_q⟩ := hmem_src_lt q ((chart p).symm z) hdist_qz
    obtain ⟨hsrc_φq, hball_φq⟩ := hsep_K2 (idx q) q (hp_in_K1 q) ((chart p).symm z)
      (lt_of_lt_of_le hdist_qz (min_le_left _ _))
    refine ⟨hsrc_q, mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hball_q).trans (by linarith)), ?_⟩
    rw [normChart_symm_apply] at hsrc_φq hball_φq
    exact ⟨C.φ (idx q) ((C.φ (idx p)).symm ((normTransform C (hidx_src p)).symm z)),
      Metric.ball_subset_closedBall hball_φq, (C.φ (idx q)).toPartialEquiv.left_inv hsrc_φq⟩
  have htrans_deriv : ∀ p q : Y, ‖emb p - emb q‖ < δTr →
      ∀ z ∈ Metric.closedBall (0 : ℂ × ℝ) rTr,
        ‖fderiv ℝ (fun u ↦ chart q ((chart p).symm u)) z‖ ≤ CTr ∧
        ‖fderiv ℝ (fderiv ℝ (fun u ↦ chart q ((chart p).symm u))) z‖ ≤ M₂ := by
    intro p q hpq z hz
    let j := idx p
    let k := idx q
    let Ujk : Set (ℂ × ℝ) := Metric.ball (0 : ℂ × ℝ) (4 * C.ρ j) ∩ (C.φ j).symm ⁻¹' (C.φ k).source
    have hUj_sub : Metric.ball (0 : ℂ × ℝ) (4 * C.ρ j) ⊆ (C.φ j).target :=
      Metric.ball_subset_closedBall.trans (C.closedBall_subset_target j)
    have hUjk_open : IsOpen Ujk :=
      ((C.φ j).symm.toOpenPartialHomeomorph.continuousOn.mono hUj_sub).isOpen_inter_preimage
        Metric.isOpen_ball (C.φ k).open_source
    have htr_inf : ContDiffOn ℝ ∞ (fun u ↦ C.φ k ((C.φ j).symm u)) Ujk :=
      contMDiffOn_iff_contDiffOn.mp <|
        (C.φ k).contMDiffOn.comp ((C.φ j).symm.contMDiffOn.mono fun _ hu ↦ hUj_sub hu.1)
          (fun _ hu ↦ hu.2)
    have htr_cd : ContDiffOn ℝ 2 (fun u ↦ C.φ k ((C.φ j).symm u)) Ujk :=
      htr_inf.of_le (by simp)
    have hz_r0 : z ∈ Metric.closedBall (0 : ℂ × ℝ) r₀ :=
      mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans
        (hr_tr_le.trans (by linarith)))
    have hw_K2 := hTinv_maps p z hz_r0
    have hw_img := (htrans_geom p q hpq z hz).2.2
    have hw_Ujk : (normTransform C (hidx_src p)).symm z ∈ Ujk := by
      refine ⟨mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hw_K2)
        (by linarith [C.ρ_pos j])), ?_⟩
      obtain ⟨u, hu, heq⟩ := hw_img
      rw [mem_preimage, ← heq]
      exact (C.φ k).map_target (closedBall_mul_subset_target C k (c := 2) (by norm_num) hu)
    have heq_fun : (fun u ↦ chart q ((chart p).symm u)) =
        fun u ↦ normTransform C (hidx_src q) (C.φ k ((C.φ j).symm
          ((normTransform C (hidx_src p)).symm u))) :=
      funext fun u ↦ by rw [normChart_apply, normChart_symm_apply]
    rw [heq_fun]
    have hchain := norm_fderiv_and_fderiv2_affine_comp hUjk_open htr_cd
      (hasFDerivAt_normTransform_symm C (hidx_src p))
      (hasFDerivAt_normTransform C (hidx_src q)) hw_Ujk
    have hbd := htrans_fin j k ((normTransform C (hidx_src p)).symm z) hw_K2 hw_img
    refine ⟨?_, ?_⟩
    · calc ‖fderiv ℝ (fun x ↦ normTransform C (hidx_src q)
              (C.φ k ((C.φ j).symm ((normTransform C (hidx_src p)).symm x)))) z‖
          ≤ ‖dNormFwd C (hidx_src q)‖ *
              ‖fderiv ℝ (fun u ↦ C.φ k ((C.φ j).symm u)) ((normTransform C (hidx_src p)).symm z)‖ *
              ‖dNormInv C (hidx_src p)‖ := hchain.2.1
        _ ≤ C_T * M1_f * C_T := mul_le_mul
            (mul_le_mul (hdT_norm q).1 hbd.1 (norm_nonneg _) hC_T_pos.le)
            (hdT_norm p).2 (norm_nonneg _) (by positivity)
        _ = CTr := by dsimp [CTr]; ring
    · calc ‖fderiv ℝ (fderiv ℝ (fun x ↦ normTransform C (hidx_src q)
              (C.φ k ((C.φ j).symm ((normTransform C (hidx_src p)).symm x))))) z‖
          ≤ ‖dNormFwd C (hidx_src q)‖ *
              ‖fderiv ℝ (fderiv ℝ (fun u ↦ C.φ k ((C.φ j).symm u)))
                ((normTransform C (hidx_src p)).symm z)‖ *
              ‖dNormInv C (hidx_src p)‖ ^ 2 := hchain.2.2
        _ ≤ C_T * M2_f * C_T ^ 2 := mul_le_mul
            (mul_le_mul (hdT_norm q).1 hbd.2 (norm_nonneg _) hC_T_pos.le)
            (pow_le_pow_left₀ (norm_nonneg _) (hdT_norm p).2 2) (sq_nonneg _) (by positivity)
        _ = M₂ := by dsimp [M₂]; ring
  -- Step 6: Assemble `UniformContactAtlas α`.
  refine ⟨{
    N := N
    emb := emb
    emb_contMDiff := hemb_cd
    emb_isClosedEmbedding := hemb_closed
    chart := chart
    mem_source := fun p ↦ (normChart_source C (hidx_src p)).symm ▸ hidx_src p
    chart_self := fun p ↦ normChart_self C (hidx_src p)
    chart_pullback := fun p ↦ normChart_pullback C (hidx_src p)
    r₀ := r₀
    r₀_pos := hr₀_pos
    r₀_le_one := hr₀_le_one
    closedBall_subset_target := hcb_target
    cLip := cLip
    CLip := CLip
    δLip := δLip
    cLip_pos := hc_lip_pos
    CLip_pos := hC_lip_pos
    δLip_pos := hδ_lip_pos
    le_dist_of_mem_closedBall := hle_dist
    dist_le_of_mem_closedBall := hdist_le
    mem_source_of_dist_lt := hmem_src_lt
    rTr := rTr
    δTr := δTr
    CTr := CTr
    M₂ := M₂
    CAnti := CAnti
    rTr_pos := hr_tr_pos
    rTr_le := hr_tr_le
    δTr_pos := hδ_tr_pos
    δTr_le := hδ_tr_le
    CTr_pos := hC_tr_pos
    M₂_nonneg := by positivity
    CAnti_nonneg := by positivity
    trans_mapsTo := fun p q hpq z hz ↦
      ⟨(htrans_geom p q hpq z hz).1, (htrans_geom p q hpq z hz).2.1⟩
    trans_contDiffOn := fun p q hpq ↦ contMDiffOn_iff_contDiffOn.mp <|
      (chart q).contMDiffOn.comp
        ((chart p).symm.contMDiffOn.mono fun z hz ↦
          hcb_target p (mem_closedBall_zero_iff.mpr
            ((mem_ball_zero_iff.mp hz).le.trans (hr_tr_le.trans (by linarith)))))
        (fun z hz ↦ (htrans_geom p q hpq z (Metric.ball_subset_closedBall hz)).1)
    trans_fderiv_le := fun p q hpq z hz ↦
      (htrans_deriv p q hpq z (Metric.ball_subset_closedBall hz)).1
    trans_fderiv2_le := fun p q hpq z hz ↦
      (htrans_deriv p q hpq z (Metric.ball_subset_closedBall hz)).2
    trans_gram_bound := fun p q hpq ↦ by
      dsimp only
      let A : ℂ →L[ℝ] ℂ :=
        (ContinuousLinearMap.fst ℝ ℂ ℝ).comp
          ((fderiv ℝ (fun z ↦ chart q ((chart p).symm z)) 0).comp
            (ContinuousLinearMap.inl ℝ ℂ ℝ))
      have hp_p_src : p ∈ (chart p).source := (normChart_source C (hidx_src p)).symm ▸ hidx_src p
      have hp_q_src : p ∈ (chart q).source := by
        have h0 := (htrans_geom p q hpq 0 (mem_closedBall_self hr_tr_pos.le)).1
        have hli : (chart p).symm (chart p p) = p := (chart p).toPartialEquiv.left_inv hp_p_src
        rw [normChart_self] at hli
        rwa [hli] at h0
      have hq_q_src : q ∈ (chart q).source := (normChart_source C (hidx_src q)).symm ▸ hidx_src q
      have hp_φq_src : p ∈ (C.φ (idx q)).source := (normChart_source C (hidx_src q)) ▸ hp_q_src
      have hA_norm : ‖A‖ ≤ CTr := by
        have hD0 := (htrans_deriv p q hpq 0 (mem_closedBall_self hr_tr_pos.le)).1
        refine ContinuousLinearMap.opNorm_le_bound _ hC_tr_pos.le fun w ↦ ?_
        calc ‖A w‖ ≤ ‖fderiv ℝ (fun z ↦ chart q ((chart p).symm z)) 0 (w, 0)‖ := norm_fst_le _
          _ ≤ ‖fderiv ℝ (fun z ↦ chart q ((chart p).symm z)) 0‖ * ‖(w, (0 : ℝ))‖ :=
              (fderiv ℝ (fun z ↦ chart q ((chart p).symm z)) 0).le_opNorm (w, 0)
          _ ≤ CTr * ‖w‖ := by
              have hnw : ‖(w, (0 : ℝ))‖ = ‖w‖ := by simp [Prod.norm_def]
              rw [hnw]; exact mul_le_mul_of_nonneg_right hD0 (norm_nonneg w)
      have hgram_diff : ∀ u v : ℂ,
          |cpxInner (A u) (A v) - cpxInner u v| ≤ CAnti * ‖emb p - emb q‖ * ‖u‖ * ‖v‖ := by
        intro u v
        have hpb_pq := C.normGram_pullback (chart p) (chart q) (normChart_pullback C (hidx_src p))
          (normChart_pullback C (hidx_src q)) hp_p_src hp_q_src u v
        rw [normChart_self, normChart_normGram_self C (hidx_src p) u v] at hpb_pq
        rw [hpb_pq, ← normChart_normGram_self C (hidx_src q) (A u) (A v),
          normChart_normGram_at C (hidx_src q) hq_q_src (A u) (A v),
          normChart_normGram_at C (hidx_src q) hp_q_src (A u) (A v)]
        set w₁ := (normEquiv C (hidx_src q)).symm (A u)
        set w₂ := (normEquiv C (hidx_src q)).symm (A v)
        have hbil_diff : C.normGram (C.φ (idx q)) q w₁ w₂ - C.normGram (C.φ (idx q)) p w₁ w₂ =
            (C.normGram (C.φ (idx q)) q 1 1 - C.normGram (C.φ (idx q)) p 1 1) * w₁.re * w₂.re +
            (C.normGram (C.φ (idx q)) q 1 Complex.I - C.normGram (C.φ (idx q)) p 1 Complex.I) *
              (w₁.re * w₂.im + w₁.im * w₂.re) +
            (C.normGram (C.φ (idx q)) q Complex.I Complex.I -
              C.normGram (C.φ (idx q)) p Complex.I Complex.I) * w₁.im * w₂.im := by
          rw [C.normGram_bilin (C.φ (idx q)) q w₁ w₂, C.normGram_bilin (C.φ (idx q)) p w₁ w₂]
          ring
        rw [hbil_diff]
        have hp_K2 : C.φ (idx q) p ∈ Metric.closedBall (0 : ℂ × ℝ) (2 * C.ρ (idx q)) :=
          Metric.ball_subset_closedBall
            (hsep_K2 (idx q) q (hp_in_K1 q) p
              (lt_of_lt_of_le (by rw [norm_sub_rev]; exact hpq)
                (hδ_tr_le.trans (min_le_left _ _)))).2
        have hq_K2 := hp_in_K q
        have hlip := hgram_lip (idx q) (C.φ (idx q) q) hq_K2 (C.φ (idx q) p) hp_K2
        have hli_q : (C.φ (idx q)).symm (C.φ (idx q) q) = q :=
          (C.φ (idx q)).toPartialEquiv.left_inv (hidx_src q)
        have hli_p : (C.φ (idx q)).symm (C.φ (idx q) p) = p :=
          (C.φ (idx q)).toPartialEquiv.left_inv hp_φq_src
        rw [hli_q, hli_p] at hlip
        have hdist_z : ‖C.φ (idx q) q - C.φ (idx q) p‖ ≤ ‖emb p - emb q‖ / c_f := by
          have hb := (hbilip_fin (idx q) (C.φ (idx q) q) hq_K2 (C.φ (idx q) p) hp_K2).1
          rw [hli_q, hli_p, norm_sub_rev (emb q) (emb p)] at hb
          exact (le_div_iff₀' hc_f_pos).mpr hb
        set D := L_g * (‖emb p - emb q‖ / c_f)
        have hD_nn : 0 ≤ D := by positivity
        have hda : |C.normGram (C.φ (idx q)) q 1 1 - C.normGram (C.φ (idx q)) p 1 1| ≤ D :=
          hlip.1.trans (mul_le_mul_of_nonneg_left hdist_z hL_g_nn)
        have hdb : |C.normGram (C.φ (idx q)) q 1 Complex.I -
            C.normGram (C.φ (idx q)) p 1 Complex.I| ≤ D :=
          hlip.2.1.trans (mul_le_mul_of_nonneg_left hdist_z hL_g_nn)
        have hdc : |C.normGram (C.φ (idx q)) q Complex.I Complex.I -
            C.normGram (C.φ (idx q)) p Complex.I Complex.I| ≤ D :=
          hlip.2.2.trans (mul_le_mul_of_nonneg_left hdist_z hL_g_nn)
        have hw1_le : ‖w₁‖ ≤ C_S * CTr * ‖u‖ := by
          calc ‖w₁‖ ≤ ‖((normEquiv C (hidx_src q)).symm : ℂ →L[ℝ] ℂ)‖ * ‖A u‖ :=
                ((normEquiv C (hidx_src q)).symm : ℂ →L[ℝ] ℂ).le_opNorm _
            _ ≤ C_S * (CTr * ‖u‖) :=
                mul_le_mul (hS_norm q).2 ((A.le_opNorm u).trans
                  (mul_le_mul_of_nonneg_right hA_norm (norm_nonneg u)))
                  (norm_nonneg _) hC_S_pos.le
            _ = C_S * CTr * ‖u‖ := by ring
        have hw2_le : ‖w₂‖ ≤ C_S * CTr * ‖v‖ := by
          calc ‖w₂‖ ≤ ‖((normEquiv C (hidx_src q)).symm : ℂ →L[ℝ] ℂ)‖ * ‖A v‖ :=
                ((normEquiv C (hidx_src q)).symm : ℂ →L[ℝ] ℂ).le_opNorm _
            _ ≤ C_S * (CTr * ‖v‖) :=
                mul_le_mul (hS_norm q).2 ((A.le_opNorm v).trans
                  (mul_le_mul_of_nonneg_right hA_norm (norm_nonneg v)))
                  (norm_nonneg _) hC_S_pos.le
            _ = C_S * CTr * ‖v‖ := by ring
        have hr1 : |w₁.re| ≤ ‖w₁‖ := Complex.abs_re_le_norm w₁
        have hi1 : |w₁.im| ≤ ‖w₁‖ := Complex.abs_im_le_norm w₁
        have hr2 : |w₂.re| ≤ ‖w₂‖ := Complex.abs_re_le_norm w₂
        have hi2 : |w₂.im| ≤ ‖w₂‖ := Complex.abs_im_le_norm w₂
        have ht1 : |(C.normGram (C.φ (idx q)) q 1 1 - C.normGram (C.φ (idx q)) p 1 1) *
            w₁.re * w₂.re| ≤ D * ‖w₁‖ * ‖w₂‖ := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul hda hr1 (abs_nonneg _) hD_nn) hr2
            (abs_nonneg _) (by positivity)
        have ht2 : |(C.normGram (C.φ (idx q)) q 1 Complex.I -
            C.normGram (C.φ (idx q)) p 1 Complex.I) * (w₁.re * w₂.im + w₁.im * w₂.re)| ≤
            2 * D * ‖w₁‖ * ‖w₂‖ := by
          rw [abs_mul]
          have hmid : |w₁.re * w₂.im + w₁.im * w₂.re| ≤ 2 * ‖w₁‖ * ‖w₂‖ := by
            calc |w₁.re * w₂.im + w₁.im * w₂.re|
                ≤ |w₁.re * w₂.im| + |w₁.im * w₂.re| := abs_add_le _ _
              _ = |w₁.re| * |w₂.im| + |w₁.im| * |w₂.re| := by rw [abs_mul, abs_mul]
              _ ≤ ‖w₁‖ * ‖w₂‖ + ‖w₁‖ * ‖w₂‖ :=
                  add_le_add (mul_le_mul hr1 hi2 (abs_nonneg _) (norm_nonneg _))
                    (mul_le_mul hi1 hr2 (abs_nonneg _) (norm_nonneg _))
              _ = 2 * ‖w₁‖ * ‖w₂‖ := by ring
          calc |C.normGram (C.φ (idx q)) q 1 Complex.I - C.normGram (C.φ (idx q)) p 1 Complex.I| *
                |w₁.re * w₂.im + w₁.im * w₂.re|
              ≤ D * (2 * ‖w₁‖ * ‖w₂‖) := mul_le_mul hdb hmid (abs_nonneg _) hD_nn
            _ = 2 * D * ‖w₁‖ * ‖w₂‖ := by ring
        have ht3 : |(C.normGram (C.φ (idx q)) q Complex.I Complex.I -
            C.normGram (C.φ (idx q)) p Complex.I Complex.I) * w₁.im * w₂.im| ≤
            D * ‖w₁‖ * ‖w₂‖ := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul hdc hi1 (abs_nonneg _) hD_nn) hi2
            (abs_nonneg _) (by positivity)
        calc |(C.normGram (C.φ (idx q)) q 1 1 - C.normGram (C.φ (idx q)) p 1 1) * w₁.re * w₂.re +
              (C.normGram (C.φ (idx q)) q 1 Complex.I - C.normGram (C.φ (idx q)) p 1 Complex.I) *
                (w₁.re * w₂.im + w₁.im * w₂.re) +
              (C.normGram (C.φ (idx q)) q Complex.I Complex.I -
                C.normGram (C.φ (idx q)) p Complex.I Complex.I) * w₁.im * w₂.im|
            ≤ |(C.normGram (C.φ (idx q)) q 1 1 - C.normGram (C.φ (idx q)) p 1 1) * w₁.re * w₂.re +
                (C.normGram (C.φ (idx q)) q 1 Complex.I - C.normGram (C.φ (idx q)) p 1 Complex.I) *
                  (w₁.re * w₂.im + w₁.im * w₂.re)| +
              |(C.normGram (C.φ (idx q)) q Complex.I Complex.I -
                C.normGram (C.φ (idx q)) p Complex.I Complex.I) * w₁.im * w₂.im| := abs_add_le _ _
          _ ≤ (D * ‖w₁‖ * ‖w₂‖ + 2 * D * ‖w₁‖ * ‖w₂‖) + D * ‖w₁‖ * ‖w₂‖ :=
              add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3
          _ = 4 * D * ‖w₁‖ * ‖w₂‖ := by ring
          _ ≤ 4 * D * (C_S * CTr * ‖u‖) * (C_S * CTr * ‖v‖) := mul_le_mul
              (mul_le_mul_of_nonneg_left hw1_le (by positivity : 0 ≤ 4 * D))
              hw2_le (norm_nonneg _) (by positivity)
          _ = CAnti * ‖emb p - emb q‖ * ‖u‖ * ‖v‖ := by dsimp [CAnti, D]; ring
      have hsq_eq : ∀ z : ℂ, cpxInner z z = ‖z‖ ^ 2 := fun z ↦ by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [cpxInner_def]
      refine ⟨?_, ?_, ?_⟩
      · have h := hgram_diff 1 1
        rw [hsq_eq] at h
        simpa [cpxInner_def, A] using h
      · have h := hgram_diff Complex.I Complex.I
        rw [hsq_eq] at h
        simpa [cpxInner_def, A] using h
      · have h := hgram_diff 1 Complex.I
        simpa [cpxInner_def, A] using h
  }⟩

end Existence

end PaperLib.Contact
