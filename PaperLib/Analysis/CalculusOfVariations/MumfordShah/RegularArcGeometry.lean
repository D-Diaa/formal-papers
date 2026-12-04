/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.MumfordShah.CurveNetwork
public import PaperLib.Analysis.MumfordShah.Defs
public import TauCeti.Analysis.PDE.EnergyForm.HyperplaneReflection
public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import PaperLib.Analysis.CalculusOfVariations.MumfordShah.NeumannDecay
import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving

/-!
# Local Geometry, Planar Half-Disk Coordinates, and Neumann Reflection Along a $C^1$ Regular Arc

This module develops the local geometric normalization, weak Neumann outer variation, planar
complex–Euclidean coordinate and half-disk infrastructure, and the complex Neumann even-reflection
bridge along an interior $C^1$ regular arc of a planar Dirichlet Mumford–Shah minimizer (proved
under standard Lean axioms).

## Main definitions

- **Graph regions**: `PaperLib.MumfordShah.upperHalfGraph`, `PaperLib.MumfordShah.lowerHalfGraph`.
- **Planar coordinates & half-disks**: `PaperLib.MumfordShah.E2`, `PaperLib.MumfordShah.e2Unit`,
  `PaperLib.MumfordShah.complexToE2`, `PaperLib.MumfordShah.upperHalfBallC`,
  `PaperLib.MumfordShah.upperHalfBallE2`.

## Main results

- **Affine isometry invariance**: `PaperLib.MumfordShah.measurePreserving_affineIsometryEquiv`,
  `PaperLib.MumfordShah.msDirichletEnergy_comp_affineIsometryEquiv`,
  `PaperLib.MumfordShah.isMSDirichletAdmissible_comp_affineIsometryEquiv`,
  `PaperLib.MumfordShah.isMSDirichletMinimizer_comp_affineIsometryEquiv`,
  `PaperLib.MumfordShah.isC1RegularArcPoint_comp_affineIsometryEquiv`.
- **Smooth bump & $C^1$ graph parametrization**: `PaperLib.MumfordShah.exists_smooth_bump_unit`,
  `PaperLib.MumfordShah.exists_c1_graph_of_isC1RegularArcPoint`.
- **Weak Neumann outer variation & complex even-reflection bridge**:
  `PaperLib.MumfordShah.neumann_eq_upperHalfGraph`,
  `PaperLib.MumfordShah.exists_w1p_evenReflection_neumann_complex`.

## References

* C. De Lellis, M. Focardi, *The Regularity Theory for the Mumford–Shah Functional on the Plane*,
  Lecture Notes in Mathematics 2368, Springer, 2025, Chapters 2–3.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.MumfordShah

/-! ### Affine isometry invariance of Dirichlet Mumford–Shah minimizers and regular arcs -/

private theorem affineIsometryEquiv_apply_eq (e : ℂ ≃ᵃⁱ[ℝ] ℂ) (z : ℂ) :
    e z = e.linearIsometryEquiv.toContinuousLinearEquiv z + e 0 := by
  simpa using e.map_vadd 0 z

theorem measurePreserving_affineIsometryEquiv (e : ℂ ≃ᵃⁱ[ℝ] ℂ) :
    MeasurePreserving e volume volume := by
  have heq : (e : ℂ → ℂ) = (fun w ↦ w + e 0) ∘ (e.linearIsometryEquiv : ℂ → ℂ) :=
    funext fun z ↦ affineIsometryEquiv_apply_eq e z
  rw [heq]
  exact (measurePreserving_add_right volume (e 0)).comp e.linearIsometryEquiv.measurePreserving

/-- Precomposing with a planar affine isometry preserves `MeasureTheory.msDirichletEnergy`. -/
theorem msDirichletEnergy_comp_affineIsometryEquiv (e : ℂ ≃ᵃⁱ[ℝ] ℂ) {B K : Set ℂ}
    (hK : IsClosed K) (g u : ℂ → ℝ) :
    msDirichletEnergy (e ⁻¹' B) (g ∘ e) (u ∘ e) (e ⁻¹' K) = msDirichletEnergy B g u K := by
  classical
  have hK' : IsClosed (e ⁻¹' K) := hK.preimage e.continuous
  have hOeq : Opens.interior (e ⁻¹' K)ᶜ =
      (Opens.interior Kᶜ).comap (⟨e, e.continuous⟩ : C(ℂ, ℂ)) := by
    ext z
    simp [hK.isOpen_compl.interior_eq, hK'.isOpen_compl.interior_eq]
  have hpw : Set.piecewise (e ⁻¹' B) (u ∘ e) (g ∘ e) = (Set.piecewise B u g) ∘ e := by
    ext z; by_cases h : e z ∈ B <;> simp [Set.piecewise, h]
  have hs : B \ K ⊆ (Opens.interior Kᶜ : Set ℂ) := by
    change B \ K ⊆ interior Kᶜ
    rw [hK.isOpen_compl.interior_eq]
    exact sdiff_subset_compl B K
  have hH : μH[1] (e ⁻¹' K) = μH[1] K := e.toIsometryEquiv.hausdorffMeasure_preimage 1 K
  rw [msDirichletEnergy_def, msDirichletEnergy_def, hOeq, hpw, ← preimage_sdiff,
    dirichletEnergyOn_comp_affineIsometryEquiv e hs, hH]

private theorem memWkpLoc_comp_affineIsometryEquiv (e : ℂ ≃ᵃⁱ[ℝ] ℂ) {U : Set ℂ} (hUo : IsOpen U)
    {f : ℂ → ℝ} (hf : TauCeti.MemWkpLoc 2 U 1 f) :
    TauCeti.MemWkpLoc 2 (e ⁻¹' U) 1 (f ∘ e) := by
  have hUo' : IsOpen (e ⁻¹' U) := hUo.preimage e.continuous
  obtain ⟨hf_lp, Df, hDf, hDf_lp⟩ :=
    (TauCeti.memWkpLoc_succ_iff_of_isOpen (Ω := (⟨U, hUo⟩ : Opens ℂ))).1 hf
  set A : ℂ ≃L[ℝ] ℂ := e.linearIsometryEquiv.toContinuousLinearEquiv
  have hmp := measurePreserving_affineIsometryEquiv e
  have hemb : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hmaps : MapsTo (fun z ↦ A z + e 0) (⟨e ⁻¹' U, hUo'⟩ : Opens ℂ) (⟨U, hUo⟩ : Opens ℂ) :=
    fun z hz ↦ by
      change A z + e 0 ∈ U
      rw [← affineIsometryEquiv_apply_eq e z]
      exact hz
  have hDf' : TauCeti.HasWeakFDerivOn volume ⟨e ⁻¹' U, hUo'⟩ (f ∘ e)
      (fun z ↦ (Df (e z)).comp (A : ℂ →L[ℝ] ℂ)) := by
    convert hDf.comp_continuousLinearEquiv_add (U := ⟨e ⁻¹' U, hUo'⟩) A (e 0) hmaps using 1
    · funext z; exact congrArg f (affineIsometryEquiv_apply_eq e z)
    · funext z; rw [← affineIsometryEquiv_apply_eq e z]
  refine (TauCeti.memWkpLoc_succ_iff_of_isOpen (Ω := (⟨e ⁻¹' U, hUo'⟩ : Opens ℂ))).2
    ⟨?_, _, hDf', ?_⟩
  · refine TauCeti.memLpLoc_iff.2 fun C hCU hCc ↦ ?_
    have h1 : MemLp f 2 (volume.restrict (e '' C)) :=
      (TauCeti.memLpLoc_iff.1 hf_lp) (e '' C) (image_subset_iff.2 hCU) (hCc.image e.continuous)
    have hpre : e ⁻¹' (e '' C) = C := preimage_image_eq C e.injective
    have hmpC : MeasurePreserving e (volume.restrict C) (volume.restrict (e '' C)) := by
      simpa [hpre] using hmp.restrict_preimage_emb hemb (e '' C)
    exact h1.comp_measurePreserving hmpC
  · refine TauCeti.memWkpLoc_zero_iff.2 (TauCeti.memLpLoc_iff.2 fun C hCU hCc ↦ ?_)
    have h1 : MemLp Df 2 (volume.restrict (e '' C)) :=
      (TauCeti.memLpLoc_iff.1 (TauCeti.memWkpLoc_zero_iff.1 hDf_lp))
        (e '' C) (image_subset_iff.2 hCU) (hCc.image e.continuous)
    have hpre : e ⁻¹' (e '' C) = C := preimage_image_eq C e.injective
    have hmpC : MeasurePreserving e (volume.restrict C) (volume.restrict (e '' C)) := by
      simpa [hpre] using hmp.restrict_preimage_emb hemb (e '' C)
    have h2 : MemLp (Df ∘ e) 2 (volume.restrict C) := h1.comp_measurePreserving hmpC
    refine h2.norm.mono' ?_ (Eventually.of_forall fun z ↦ ?_)
    · exact ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip (A : ℂ →L[ℝ] ℂ)).continuous
        |>.comp_aestronglyMeasurable h2.aestronglyMeasurable
    · exact le_of_eq (by
        rw [Function.comp_apply,
          ContinuousLinearMap.opNorm_comp_linearIsometryEquiv (Df (e z)) e.linearIsometryEquiv])

/-- Precomposing with a planar affine isometry preserves Dirichlet Mumford–Shah admissibility. -/
theorem isMSDirichletAdmissible_comp_affineIsometryEquiv (e : ℂ ≃ᵃⁱ[ℝ] ℂ)
    {B K : Set ℂ} {g u : ℂ → ℝ} (h : IsMSDirichletAdmissible B g u K) :
    IsMSDirichletAdmissible (e ⁻¹' B) (g ∘ e) (u ∘ e) (e ⁻¹' K) := by
  classical
  rw [isMSDirichletAdmissible_iff] at h ⊢
  obtain ⟨hK, hKcl, hW, hE⟩ := h
  have hpw : Set.piecewise (e ⁻¹' B) (u ∘ e) (g ∘ e) = (Set.piecewise B u g) ∘ e := by
    ext z; by_cases h : e z ∈ B <;> simp [Set.piecewise, h]
  have hcl : e ⁻¹' closure B = closure (e ⁻¹' B) := e.toHomeomorph.preimage_closure B
  refine ⟨hK.preimage e.continuous, ?_, ?_, ?_⟩
  · rw [← hcl]
    exact preimage_mono hKcl
  · rw [hpw, ← preimage_compl]
    exact memWkpLoc_comp_affineIsometryEquiv e hK.isOpen_compl hW
  · rwa [msDirichletEnergy_comp_affineIsometryEquiv e hK]

/-- Precomposing with a planar affine isometry preserves Dirichlet Mumford–Shah minimality. -/
theorem isMSDirichletMinimizer_comp_affineIsometryEquiv (e : ℂ ≃ᵃⁱ[ℝ] ℂ)
    {B K : Set ℂ} {g u : ℂ → ℝ} (hmin : IsMSDirichletMinimizer B g u K) :
    IsMSDirichletMinimizer (e ⁻¹' B) (g ∘ e) (u ∘ e) (e ⁻¹' K) := by
  rw [isMSDirichletMinimizer_iff]
  refine ⟨isMSDirichletAdmissible_comp_affineIsometryEquiv e hmin.isMSDirichletAdmissible,
    fun v J hvJ ↦ ?_⟩
  have hvJ' : IsMSDirichletAdmissible B g (v ∘ e.symm) (e.symm ⁻¹' J) := by
    have h1 := isMSDirichletAdmissible_comp_affineIsometryEquiv e.symm hvJ
    have hB : e.symm ⁻¹' (e ⁻¹' B) = B := by ext z; simp
    have hg : (g ∘ e) ∘ e.symm = g := by ext z; simp
    rwa [hB, hg] at h1
  have hle := hmin.energy_le hvJ'
  have hE1 := msDirichletEnergy_comp_affineIsometryEquiv e (B := B)
    hmin.isMSDirichletAdmissible.isClosed g u
  have hE2 := msDirichletEnergy_comp_affineIsometryEquiv e.symm (B := e ⁻¹' B)
    hvJ.isClosed (g ∘ e) v
  have hB : e.symm ⁻¹' (e ⁻¹' B) = B := by ext z; simp
  have hg : (g ∘ e) ∘ e.symm = g := by ext z; simp
  rw [hB, hg] at hE2
  rw [hE1, ← hE2]
  exact hle

/-- Planar affine isometries preserve `MeasureTheory.IsC1RegularArcPoint`. -/
theorem isC1RegularArcPoint_comp_affineIsometryEquiv (e : ℂ ≃ᵃⁱ[ℝ] ℂ)
    {K : Set ℂ} {x : ℂ} (hreg : IsC1RegularArcPoint K x) :
    IsC1RegularArcPoint (e ⁻¹' K) (e.symm x) := by
  rw [isC1RegularArcPoint_def] at hreg ⊢
  obtain ⟨hxK, r, hr, γ, hγcd, hγinj, hγd, hγ0, hγm1, hγ1, hsub1, hsub2⟩ := hreg
  have hmem : e.symm x ∈ e ⁻¹' K := by simpa using hxK
  refine ⟨hmem, r, hr, e.symm ∘ γ, ?_, e.symm.injective.injOn.comp hγinj (mapsTo_image _ _),
    ?_, by simp [hγ0], ?_, ?_, ?_, ?_⟩
  · have heq : (e.symm : ℂ → ℂ) =
        fun w ↦ e.symm.linearIsometryEquiv.toContinuousLinearEquiv w + e.symm 0 :=
      funext fun w ↦ affineIsometryEquiv_apply_eq e.symm w
    have hcd : ContDiff ℝ 1 (e.symm : ℂ → ℂ) := by
      rw [heq]
      exact (e.symm.linearIsometryEquiv.toContinuousLinearEquiv.contDiff).add contDiff_const
    exact hcd.comp_contDiffOn hγcd
  · intro t ht
    have hγdiff : DifferentiableAt ℝ γ t := by
      have h1 : ContDiffWithinAt ℝ 1 γ (Icc (-1) 1) t := hγcd t ht
      by_cases ht' : t ∈ Ioo (-1) 1
      · exact (h1.contDiffAt (Icc_mem_nhds ht'.1 ht'.2)).differentiableAt one_ne_zero
      · by_contra h0
        exact hγd t ht (deriv_zero_of_not_differentiableAt h0)
    have heq : (e.symm : ℂ → ℂ) =
        fun w ↦ e.symm.linearIsometryEquiv.toContinuousLinearEquiv w + e.symm 0 :=
      funext fun w ↦ affineIsometryEquiv_apply_eq e.symm w
    have hfd : HasFDerivAt (e.symm : ℂ → ℂ)
        (e.symm.linearIsometryEquiv.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) (γ t) := by
      rw [heq]
      exact (e.symm.linearIsometryEquiv.toContinuousLinearEquiv.hasFDerivAt).add_const (e.symm 0)
    have hd : HasDerivAt (e.symm ∘ γ)
        (e.symm.linearIsometryEquiv (deriv γ t)) t :=
      hfd.comp_hasDerivAt t hγdiff.hasDerivAt
    rw [hd.deriv]
    intro hzero
    exact hγd t ht (e.symm.linearIsometryEquiv.injective (by simpa using hzero))
  · simpa [mem_ball, e.symm.dist_map] using hγm1
  · simpa [mem_ball, e.symm.dist_map] using hγ1
  · rintro _ ⟨t, ht, rfl⟩
    exact hsub1 ⟨t, ht, by simp⟩
  · rintro z ⟨hzK, hzb⟩
    have hzb' : e z ∈ ball x r := by
      rw [mem_ball] at hzb ⊢
      rw [← e.apply_symm_apply x, e.dist_map]
      exact hzb
    obtain ⟨t, ht, hγt⟩ := hsub2 ⟨hzK, hzb'⟩
    exact ⟨t, ht, by simp [hγt]⟩

/-! ### Fixed smooth 1D bump function -/

/-- A fixed smooth 1D cutoff `χ : ℝ → ℝ` with `0 ≤ χ ≤ 1`, `χ = 1` on `[-1, 1]`, `χ = 0` outside
`(-2, 2)`, and globally bounded derivative. -/
theorem exists_smooth_bump_unit :
    ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, χ t = 1) ∧ (∀ t : ℝ, 2 ≤ |t| → χ t = 0) ∧
      ∃ M > (0 : ℝ), ∀ t : ℝ, |deriv χ t| ≤ M := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨b, b.contDiff, fun t ↦ ⟨b.nonneg, b.le_one⟩, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · exact b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
      exact ht)
  · exact b.zero_of_le_dist (by simpa [dist_zero_right, Real.norm_eq_abs] using ht)
  · have hcont : Continuous (fun t : ℝ ↦ |deriv b t|) :=
      ((b.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)).abs
    obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc (a := (-2 : ℝ)) (b := 2).exists_isMaxOn
      (nonempty_Icc.2 (by norm_num)) hcont.continuousOn
    refine ⟨|deriv b t₀| + 1, by positivity, fun t ↦ ?_⟩
    by_cases ht : |t| ≤ 2
    · exact (ht₀ (abs_le.1 ht)).trans (by linarith)
    · push Not at ht
      have hev : (b : ℝ → ℝ) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds ht] with s hs
        exact b.zero_of_le_dist (by simpa [dist_zero_right, Real.norm_eq_abs] using hs.le)
      rw [hev.deriv_eq, deriv_const, abs_zero]
      positivity

/-! ### Local $C^1$ graph parametrization and half-ball regions -/

/-- Upper side of the graph of `φ` inside `ball 0 R`. -/
def upperHalfGraph (R : ℝ) (φ : ℝ → ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) R | φ z.re < z.im}

@[simp]
theorem mem_upperHalfGraph {R : ℝ} {φ : ℝ → ℝ} {z : ℂ} :
    z ∈ upperHalfGraph R φ ↔ z ∈ ball (0 : ℂ) R ∧ φ z.re < z.im := Iff.rfl

/-- Lower side of the graph of `φ` inside `ball 0 R`. -/
def lowerHalfGraph (R : ℝ) (φ : ℝ → ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) R | z.im < φ z.re}

@[simp]
theorem mem_lowerHalfGraph {R : ℝ} {φ : ℝ → ℝ} {z : ℂ} :
    z ∈ lowerHalfGraph R φ ↔ z ∈ ball (0 : ℂ) R ∧ z.im < φ z.re := Iff.rfl

theorem isOpen_upperHalfGraph {R : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) :
    IsOpen (upperHalfGraph R φ) :=
  isOpen_ball.inter (isOpen_lt (hφ.comp Complex.continuous_re) Complex.continuous_im)

theorem isOpen_lowerHalfGraph {R : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) :
    IsOpen (lowerHalfGraph R φ) :=
  isOpen_ball.inter (isOpen_lt Complex.continuous_im (hφ.comp Complex.continuous_re))

theorem disjoint_upperHalfGraph_lowerHalfGraph (R : ℝ) (φ : ℝ → ℝ) :
    Disjoint (upperHalfGraph R φ) (lowerHalfGraph R φ) :=
  Set.disjoint_left.2 fun _ h1 h2 ↦ lt_asymm h1.2 h2.2

theorem isConnected_upperHalfGraph {R : ℝ} (hR : 0 < R) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ0 : φ 0 = 0) (hφ' : ∀ s, |deriv φ s| ≤ 1 / 8) :
    IsConnected (upperHalfGraph R φ) := by
  have hlip : ∀ a b : ℝ, |φ a - φ b| ≤ (1 / 8 : ℝ) * |a - b| := by
    intro a b
    have hdiff : Differentiable ℝ φ := hφ.differentiable one_ne_zero
    have hbd : ∀ x : ℝ, ‖deriv φ x‖ ≤ (1 / 8 : ℝ) := fun x ↦ by
      simpa [Real.norm_eq_abs] using hφ' x
    have := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hdiff x)
      (fun x _ ↦ hbd x) convex_univ (mem_univ b) (mem_univ a)
    simpa [Real.norm_eq_abs] using this
  let p₀ : ℂ := ⟨0, R / 2⟩
  have hp₀ : p₀ ∈ upperHalfGraph R φ := by
    refine ⟨?_, by simp [p₀, hφ0, hR]⟩
    rw [mem_ball, dist_zero_right, Complex.norm_eq_sqrt_sq_add_sq]
    simp only [p₀, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by linarith : (0 : ℝ) ≤ R / 2)]
    linarith
  have hpc : IsPathConnected (upperHalfGraph R φ) := by
    refine ⟨p₀, hp₀, fun z hz ↦ ?_⟩
    let γ : ℝ → ℂ := fun t ↦
      ⟨t * z.re, φ (t * z.re) + t * (z.im - φ z.re) + (1 - t) * (R / 2)⟩
    have hγ_cont : Continuous γ := by
      have hφc := hφ.continuous
      have h1 : Continuous fun t : ℝ ↦ ((t * z.re : ℝ) : ℂ) := by fun_prop
      have h2 : Continuous fun t : ℝ ↦
          ((φ (t * z.re) + t * (z.im - φ z.re) + (1 - t) * (R / 2) : ℝ) : ℂ) * Complex.I := by
        fun_prop
      have heq : γ = fun t ↦ ((t * z.re : ℝ) : ℂ) +
          ((φ (t * z.re) + t * (z.im - φ z.re) + (1 - t) * (R / 2) : ℝ) : ℂ) * Complex.I :=
        funext fun t ↦ by apply Complex.ext <;> simp [γ]
      rw [heq]; exact h1.add h2
    refine ⟨⟨⟨fun t ↦ γ t, hγ_cont.comp continuous_subtype_val⟩, ?_, ?_⟩, ?_⟩
    · apply Complex.ext <;> simp [γ, p₀, hφ0]
    · apply Complex.ext <;> simp [γ]
    · rintro ⟨t, ht0, ht1⟩
      have hzR : ‖z‖ < R := by simpa [mem_ball, dist_zero_right] using hz.1
      have hzre : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans hzR.le
      have hpos : φ (γ t).re < (γ t).im := by
        dsimp only [γ]
        have h1 : 0 ≤ t * (z.im - φ z.re) := mul_nonneg ht0 (sub_pos.2 hz.2).le
        have h2 : 0 ≤ (1 - t) * (R / 2) := mul_nonneg (sub_nonneg.2 ht1) (by linarith)
        by_cases ht_eq : t = 1
        · subst ht_eq; simp only [sub_self, one_mul, zero_mul, add_zero]; linarith [hz.2]
        · have ht_lt : t < 1 := lt_of_le_of_ne ht1 ht_eq
          have : 0 < (1 - t) * (R / 2) := mul_pos (sub_pos.2 ht_lt) (by linarith)
          linarith
      refine ⟨?_, hpos⟩
      rw [mem_ball, dist_zero_right]
      change ‖γ t‖ < R
      have hdecomp : γ t = t • z + (1 - t) • p₀ +
          ((φ (t * z.re) - φ z.re + (1 - t) * φ z.re : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp [γ, p₀, Complex.real_smul]
        · simp [γ, p₀, Complex.real_smul]; ring
      rw [hdecomp]
      have htri := norm_add_le (t • z + (1 - t) • p₀)
        (((φ (t * z.re) - φ z.re + (1 - t) * φ z.re : ℝ) : ℂ) * Complex.I)
      have htri2 := norm_add_le (t • z) ((1 - t) • p₀)
      have hI : ‖(((φ (t * z.re) - φ z.re + (1 - t) * φ z.re : ℝ) : ℂ) * Complex.I)‖ =
          |φ (t * z.re) - φ z.re + (1 - t) * φ z.re| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hp0_norm : ‖p₀‖ = R / 2 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        simp [p₀, Real.sqrt_sq (by linarith : (0 : ℝ) ≤ R / 2)]
      have hlip1 : |φ (t * z.re) - φ z.re| ≤ (1 / 8 : ℝ) * ((1 - t) * R) := by
        have h1 := hlip (t * z.re) z.re
        have h2 : |t * z.re - z.re| = (1 - t) * |z.re| := by
          rw [show t * z.re - z.re = -((1 - t) * z.re) by ring, abs_neg, abs_mul,
            abs_of_nonneg (sub_nonneg.2 ht1)]
        rw [h2] at h1
        exact h1.trans (by nlinarith)
      have hlip2 : |(1 - t) * φ z.re| ≤ (1 / 8 : ℝ) * ((1 - t) * R) := by
        have h1 := hlip z.re 0
        rw [hφ0, sub_zero, sub_zero] at h1
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 ht1)]
        nlinarith
      have herr : |φ (t * z.re) - φ z.re + (1 - t) * φ z.re| ≤ (1 / 4 : ℝ) * ((1 - t) * R) :=
        (abs_add_le _ _).trans (by linarith)
      have hmain : ‖t • z‖ + ‖(1 - t) • p₀‖ + (1 / 4 : ℝ) * ((1 - t) * R) < R := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht1),
          Real.norm_of_nonneg ht0, hp0_norm]
        by_cases ht_eq : t = 1
        · subst ht_eq; linarith
        · have ht_lt : t < 1 := lt_of_le_of_ne ht1 ht_eq
          nlinarith
      linarith
  exact hpc.isConnected

theorem zero_mem_frontier_upperHalfGraph {R : ℝ} (hR : 0 < R) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hφ0 : φ 0 = 0) :
    (0 : ℂ) ∈ frontier (upperHalfGraph R φ) := by
  rw [frontier, (isOpen_upperHalfGraph hφ).interior_eq]
  refine ⟨Metric.mem_closure_iff.2 fun ε hε ↦ ?_, fun h0 ↦ by simp [upperHalfGraph, hφ0] at h0⟩
  let δ : ℝ := min (ε / 2) (R / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hR)
  refine ⟨⟨0, δ⟩, ⟨?_, by simp [hφ0, hδ]⟩, ?_⟩
  · rw [mem_ball, dist_zero_right, Complex.norm_eq_sqrt_sq_add_sq]
    simp only [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hδ.le]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR)
  · rw [dist_zero_left, Complex.norm_eq_sqrt_sq_add_sq]
    simp only [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hδ.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)

/-- **Local $C^1$ graph parametrization of a regular arc.** Given a $C^1$ regular arc point
`x ∈ B` (with `B` open) and any slope tolerance `ε > 0`, there exists a planar affine isometry
`e : ℂ ≃ᵃⁱ[ℝ] ℂ` with `e 0 = x`, a radius `R₀ > 0`, and a globally $C^1$ function `φ : ℝ → ℝ`
such that `ball 0 R₀ ⊆ e ⁻¹' B`, `φ 0 = 0`, `deriv φ 0 = 0`, `∀ s, |deriv φ s| ≤ ε`,
`∀ s, 2 * R₀ ≤ |s| → φ s = 0`, and `(e ⁻¹' K) ∩ ball 0 R₀ = {z ∈ ball 0 R₀ | z.im = φ z.re}`. -/
theorem exists_c1_graph_of_isC1RegularArcPoint {B K : Set ℂ} (hBo : IsOpen B)
    {x : ℂ} (hxB : x ∈ B) (hreg : IsC1RegularArcPoint K x) {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : ℂ ≃ᵃⁱ[ℝ] ℂ) (R₀ : ℝ) (φ : ℝ → ℝ),
      e 0 = x ∧ 0 < R₀ ∧ ball (0 : ℂ) R₀ ⊆ e ⁻¹' B ∧
      ContDiff ℝ 1 φ ∧ φ 0 = 0 ∧ deriv φ 0 = 0 ∧ (∀ s : ℝ, |deriv φ s| ≤ ε) ∧
      (∀ s : ℝ, 2 * R₀ ≤ |s| → φ s = 0) ∧
      (e ⁻¹' K) ∩ ball (0 : ℂ) R₀ = {z ∈ ball (0 : ℂ) R₀ | z.im = φ z.re} := by
  rw [isC1RegularArcPoint_def] at hreg
  obtain ⟨hxK, r₁, hr₁, γ₀, hγ₀cd, hγ₀inj, hγ₀d, hγ₀0, hγ₀m1, hγ₀1, hsub₁, hsub₂⟩ := hreg
  have hv₀_ne : deriv γ₀ 0 ≠ 0 := hγ₀d 0 (by simp)
  let u₀ : ℂ := (‖deriv γ₀ 0‖ : ℂ)⁻¹ * deriv γ₀ 0
  have hu₀_norm : ‖u₀‖ = 1 := by
    simp [u₀, Complex.norm_real, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀_ne)]
  let rot : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z ↦ u₀ * z
      invFun := fun z ↦ u₀⁻¹ * z
      left_inv := fun z ↦ by
        have : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
        simp [← mul_assoc, inv_mul_cancel₀ this]
      right_inv := fun z ↦ by
        have : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
        simp [← mul_assoc, mul_inv_cancel₀ this]
      map_add' := fun a b ↦ mul_add u₀ a b
      map_smul' := fun r z ↦ by simp [Complex.real_smul]; ring
      norm_map' := fun z ↦ by change ‖u₀ * z‖ = ‖z‖; rw [norm_mul, hu₀_norm, one_mul] }
  let e : ℂ ≃ᵃⁱ[ℝ] ℂ :=
    rot.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ x)
  have he0 : e 0 = x := by simp [e, rot]
  have he_symm : ∀ z, e.symm z = u₀⁻¹ * (z - x) := fun z ↦ by
    have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
    refine e.symm_apply_eq.2 ?_
    symm
    change u₀ * (u₀⁻¹ * (z - x)) + x = z
    rw [← mul_assoc, mul_inv_cancel₀ hu₀_ne, one_mul, sub_add_cancel]
  let γ : ℝ → ℂ := e.symm ∘ γ₀
  have hγ_eq : γ = fun t ↦ u₀⁻¹ * (γ₀ t - x) := funext fun t ↦ he_symm (γ₀ t)
  have hγcd : ContDiffOn ℝ 1 γ (Icc (-1) 1) := by
    have h1 : ContDiff ℝ 1 (e.symm : ℂ → ℂ) := by
      have heq : (e.symm : ℂ → ℂ) =
          fun w ↦ e.symm.linearIsometryEquiv.toContinuousLinearEquiv w + e.symm 0 :=
        funext fun w ↦ affineIsometryEquiv_apply_eq e.symm w
      rw [heq]
      exact e.symm.linearIsometryEquiv.toContinuousLinearEquiv.contDiff.add contDiff_const
    exact h1.comp_contDiffOn hγ₀cd
  have hγinj : InjOn γ (Icc (-1) 1) := e.symm.injective.injOn.comp hγ₀inj (mapsTo_image _ _)
  have hγ0 : γ 0 = 0 := by simp [γ, he_symm, hγ₀0]
  have hγ0_at : ContDiffAt ℝ 1 γ 0 :=
    (hγcd 0 (by simp)).contDiffAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have hγ0_deriv : deriv γ 0 = (‖deriv γ₀ 0‖ : ℂ) := by
    have hγ₀_diff : DifferentiableAt ℝ γ₀ 0 :=
      ((hγ₀cd 0 (by simp)).contDiffAt (Icc_mem_nhds (by norm_num) (by norm_num))).differentiableAt
        one_ne_zero
    have hd : HasDerivAt γ (u₀⁻¹ * deriv γ₀ 0) 0 := by
      rw [hγ_eq]
      exact (hγ₀_diff.hasDerivAt.sub_const x).const_mul u₀⁻¹
    rw [hd.deriv]
    simp only [u₀, mul_inv, inv_inv]
    rw [mul_right_comm, mul_assoc, mul_inv_cancel₀ hv₀_ne, mul_one]
  let f : ℝ → ℝ := fun t ↦ (γ t).re
  have hf_at : ContDiffAt ℝ 1 f 0 := Complex.reCLM.contDiff.contDiffAt.comp 0 hγ0_at
  have hf0 : f 0 = 0 := by simp [f, hγ0]
  have hfd0 : HasDerivAt f ‖deriv γ₀ 0‖ 0 := by
    have h1 : HasDerivAt (Complex.reCLM ∘ γ) (Complex.reCLM (deriv γ 0)) 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hγ0_at.differentiableAt one_ne_zero).hasDerivAt
    have hval : Complex.reCLM (deriv γ 0) = ‖deriv γ₀ 0‖ := by
      rw [hγ0_deriv, Complex.reCLM_apply, Complex.ofReal_re]
    rw [hval] at h1
    exact h1
  have hv_pos : 0 < ‖deriv γ₀ 0‖ := norm_pos_iff.2 hv₀_ne
  let f'equiv : ℝ ≃L[ℝ] ℝ :=
    (LinearEquiv.smulOfNeZero ℝ ℝ ‖deriv γ₀ 0‖ hv_pos.ne').toContinuousLinearEquiv
  have hfd0' : HasFDerivAt f (f'equiv : ℝ →L[ℝ] ℝ) 0 := by
    convert hfd0.hasFDerivAt using 1
    ext
    simp [f'equiv]
  let σ : ℝ → ℝ := hf_at.localInverse hfd0' one_ne_zero
  have hσ_at : ContDiffAt ℝ 1 σ 0 := by
    simpa [hf0] using hf_at.to_localInverse hfd0' one_ne_zero
  have hσ0 : σ 0 = 0 := by simpa [hf0] using hf_at.localInverse_apply_image hfd0' one_ne_zero
  have h_left : ∀ᶠ t in 𝓝 (0 : ℝ), σ (f t) = t :=
    (hf_at.hasStrictFDerivAt hfd0' one_ne_zero).eventually_left_inverse
  have h_right : ∀ᶠ s in 𝓝 (0 : ℝ), f (σ s) = s := by
    simpa [σ, ContDiffAt.localInverse, hf0] using
      (hf_at.hasStrictFDerivAt hfd0' one_ne_zero).eventually_right_inverse
  let φ₀ : ℝ → ℝ := fun s ↦ (γ (σ s)).im
  have hφ₀_at : ContDiffAt ℝ 1 φ₀ 0 := by
    have h1 : ContDiffAt ℝ 1 (γ ∘ σ) 0 := (hσ0 ▸ hγ0_at).comp 0 hσ_at
    exact Complex.imCLM.contDiff.contDiffAt.comp 0 h1
  have hφ₀0 : φ₀ 0 = 0 := by simp [φ₀, hσ0, hγ0]
  have hφ₀'0 : deriv φ₀ 0 = 0 := by
    have hγd0 : HasDerivAt (fun t ↦ (γ t).im) 0 (σ 0) := by
      rw [hσ0]
      have h1 : HasDerivAt (Complex.imCLM ∘ γ) (Complex.imCLM (deriv γ 0)) 0 :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
          (hγ0_at.differentiableAt one_ne_zero).hasDerivAt
      have hval : Complex.imCLM (deriv γ 0) = 0 := by
        rw [hγ0_deriv, Complex.imCLM_apply, Complex.ofReal_im]
      rw [hval] at h1
      exact h1
    have hσd0 : HasDerivAt σ (deriv σ 0) 0 := (hσ_at.differentiableAt one_ne_zero).hasDerivAt
    have hcomp := hγd0.comp 0 hσd0
    have hd := hcomp.deriv
    rw [zero_mul] at hd
    exact hd
  -- Choose a fixed bump `χ` with derivative bound `M`.
  obtain ⟨χ, hχcd, hχ01, hχ1, hχ0, M, hM, hχ'⟩ := exists_smooth_bump_unit
  let η : ℝ := ε / (2 * M + 2)
  have hη : 0 < η := div_pos hε (by positivity)
  -- Pick `δ ∈ (0, 1)` where `σ (f t) = t`.
  obtain ⟨δ, hδ_pos, hδ_inv⟩ := Metric.eventually_nhds_iff.1 h_left
  let δ₀ : ℝ := min (δ / 2) (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ_pos) (by norm_num)
  have hδ₀_lt1 : δ₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  -- Pick `a > 0` where on `ball 0 a`: `φ₀` is `C^1`, `|deriv φ₀ s| ≤ η`, `f (σ s) = s`,
  -- and `σ s ∈ Ioo (-δ₀) δ₀`.
  have hφ₀_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 φ₀ s :=
    hφ₀_at.eventually (by simp)
  have hφ₀'_cont : ContinuousAt (deriv φ₀) 0 :=
    (hφ₀_at.derivWithin (m := 0) (by simp)).continuousAt
  have hφ₀'_ev : ∀ᶠ s in 𝓝 (0 : ℝ), |deriv φ₀ s| < η := by
    have h := (continuous_abs.continuousAt.comp hφ₀'_cont).eventually
      (gt_mem_nhds (by simpa [hφ₀'0] using hη))
    exact h
  have hσ_ev : ∀ᶠ s in 𝓝 (0 : ℝ), σ s ∈ Ioo (-δ₀) δ₀ :=
    hσ_at.continuousAt.eventually (Ioo_mem_nhds (by linarith [hσ0]) (by linarith [hσ0]))
  obtain ⟨a, ha_pos, ha_prop⟩ := Metric.eventually_nhds_iff.1
    (hφ₀_ev.and (hφ₀'_ev.and (h_right.and hσ_ev)))
  -- The far part of `γ` on `Icc (-1) 1 \ Ioo (-δ₀) δ₀` stays bounded away from `0`.
  let Sfar : Set ℝ := Icc (-1 : ℝ) 1 \ Ioo (-δ₀) δ₀
  have hSfar_c : IsCompact Sfar := isCompact_Icc.diff isOpen_Ioo
  have hSfar_sub : Sfar ⊆ Icc (-1 : ℝ) 1 := sdiff_subset
  have h0_notin : (0 : ℂ) ∉ γ '' Sfar := by
    rintro ⟨t, ht, hγt⟩
    have ht0 : t = 0 := hγinj (hSfar_sub ht) (by simp) (hγt.trans hγ0.symm)
    subst ht0
    exact ht.2 ⟨by linarith, hδ₀_pos⟩
  have hR₁_ex : ∃ R₁ > 0, Disjoint (ball (0 : ℂ) R₁) (γ '' Sfar) := by
    have hcl : IsClosed (γ '' Sfar) :=
      (hSfar_c.image_of_continuousOn (hγcd.continuousOn.mono hSfar_sub)).isClosed
    obtain ⟨R₁, hR₁, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl 0 h0_notin
    exact ⟨R₁, hR₁, Set.disjoint_left.2 fun z hz1 hz2 ↦ hball hz1 hz2⟩
  obtain ⟨R₁, hR₁, hR₁_disj⟩ := hR₁_ex
  -- Also `0 ∈ e ⁻¹' B` (open), so pick `R_B > 0` with `ball 0 R_B ⊆ e ⁻¹' B`.
  obtain ⟨R_B, hRB, hballB⟩ := Metric.isOpen_iff.1 (hBo.preimage e.continuous) 0
    (by simpa [he0] using hxB)
  -- Choose `R₀ > 0` with `2 * R₀ < a`, `R₀ ≤ r₁`, `R₀ ≤ R₁`, `R₀ ≤ R_B`.
  let R₀ : ℝ := min (min (a / 3) r₁) (min R₁ R_B)
  have hR₀_pos : 0 < R₀ := lt_min (lt_min (by positivity) hr₁) (lt_min hR₁ hRB)
  have h2R₀_lt_a : 2 * R₀ < a := by
    have : R₀ ≤ a / 3 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hR₀_le_r₁ : R₀ ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hR₀_le_R₁ : R₀ ≤ R₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hR₀_le_RB : R₀ ≤ R_B := (min_le_right _ _).trans (min_le_right _ _)
  -- Define the global `C^1` cutoff `φ(s) := χ(s / R₀) * φ₀(s)` (zero for `|s| ≥ 2 R₀`).
  let φ : ℝ → ℝ := fun s ↦ χ (s / R₀) * φ₀ s
  have hφ_eq_zero : ∀ s : ℝ, 2 * R₀ ≤ |s| → φ s = 0 := by
    intro s hs
    have hdiv : 2 ≤ |s / R₀| := by
      rw [abs_div, abs_of_pos hR₀_pos, le_div_iff₀ hR₀_pos]
      exact hs
    simp [φ, hχ0 (s / R₀) hdiv]
  have hφ_cd : ContDiff ℝ 1 φ := by
    refine contDiff_iff_contDiffAt.2 fun s ↦ ?_
    by_cases hs : |s| < a
    · have h1 : ContDiffAt ℝ 1 (fun t ↦ χ (t / R₀)) s :=
        (hχcd.of_le (by simp)).contDiffAt.comp s ((contDiff_id.div_const R₀).contDiffAt)
      have h2 : ContDiffAt ℝ 1 φ₀ s := (ha_prop (by simpa [Real.dist_eq] using hs)).1
      exact h1.mul h2
    · push Not at hs
      have hgt : 2 * R₀ < |s| := h2R₀_lt_a.trans_le hs
      have hev : φ =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds hgt] with t ht
        exact hφ_eq_zero t ht.le
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  have hφ_eq_φ₀ : ∀ s : ℝ, |s| ≤ R₀ → φ s = φ₀ s := by
    intro s hs
    have hdiv : s / R₀ ∈ Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hR₀_pos, div_le_one hR₀_pos]
      exact hs
    simp [φ, hχ1 (s / R₀) hdiv]
  have hφ0 : φ 0 = 0 := by rw [hφ_eq_φ₀ 0 (by simp [hR₀_pos.le]), hφ₀0]
  have hφ'0 : deriv φ 0 = 0 := by
    have hev : φ =ᶠ[𝓝 (0 : ℝ)] φ₀ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hR₀_pos] with s hs
      exact hφ_eq_φ₀ s (by simpa [Real.norm_eq_abs] using (mem_ball_zero_iff.1 hs).le)
    rw [hev.deriv_eq, hφ₀'0]
  have hφ_lip : ∀ s : ℝ, |deriv φ s| ≤ ε := by
    intro s
    by_cases hs : 2 * R₀ < |s|
    · have hev : φ =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds hs] with t ht
        exact hφ_eq_zero t ht.le
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact hε.le
    · push Not at hs
      have hsa : |s| < a := hs.trans_lt h2R₀_lt_a
      have hφ₀d : DifferentiableAt ℝ φ₀ s :=
        ((ha_prop (by simpa [Real.dist_eq] using hsa)).1).differentiableAt one_ne_zero
      have hχd : HasDerivAt (fun t ↦ χ (t / R₀)) (deriv χ (s / R₀) * R₀⁻¹) s := by
        have h1 := ((hχcd.differentiable (by simp)) (s / R₀)).hasDerivAt
        have h2 : HasDerivAt (fun t : ℝ ↦ t / R₀) R₀⁻¹ s := by
          simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const R₀⁻¹
        exact h1.comp s h2
      have hprod := hχd.mul hφ₀d.hasDerivAt
      have hd_eq : deriv φ s = deriv χ (s / R₀) * R₀⁻¹ * φ₀ s + χ (s / R₀) * deriv φ₀ s :=
        hprod.deriv
      -- Bound `|φ₀ s| ≤ η * |s| ≤ η * (2 * R₀)` by MVT on `ball 0 a`.
      have hφ₀_bd : |φ₀ s| ≤ η * (2 * R₀) := by
        have hdiff_on : ∀ t ∈ Metric.ball (0 : ℝ) a, DifferentiableAt ℝ φ₀ t := fun t ht ↦
          ((ha_prop ht).1).differentiableAt one_ne_zero
        have hder_on : ∀ t ∈ Metric.ball (0 : ℝ) a, ‖deriv φ₀ t‖ ≤ η := fun t ht ↦ by
          simpa [Real.norm_eq_abs] using (ha_prop ht).2.1.le
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
          hdiff_on hder_on (convex_ball 0 a)
          (Metric.mem_ball_self ha_pos) (by simpa [mem_ball, Real.dist_eq] using hsa)
        simp only [hφ₀0, sub_zero, Real.norm_eq_abs] at hmvt
        exact hmvt.trans (mul_le_mul_of_nonneg_left hs hη.le)
      have hterm1 : |deriv χ (s / R₀) * R₀⁻¹ * φ₀ s| ≤ 2 * M * η := by
        rw [abs_mul, abs_mul, abs_inv, abs_of_pos hR₀_pos]
        have h1 := hχ' (s / R₀)
        calc |deriv χ (s / R₀)| * R₀⁻¹ * |φ₀ s|
            ≤ M * R₀⁻¹ * (η * (2 * R₀)) := by gcongr
          _ = 2 * M * η := by field_simp [hR₀_pos.ne']
      have hterm2 : |χ (s / R₀) * deriv φ₀ s| ≤ η := by
        rw [abs_mul, abs_of_nonneg (hχ01 (s / R₀)).1]
        have h1 := (hχ01 (s / R₀)).2
        have h2 := (ha_prop (by simpa [Real.dist_eq] using hsa)).2.1.le
        nlinarith [abs_nonneg (deriv φ₀ s)]
      rw [hd_eq]
      calc |deriv χ (s / R₀) * R₀⁻¹ * φ₀ s + χ (s / R₀) * deriv φ₀ s|
          ≤ |deriv χ (s / R₀) * R₀⁻¹ * φ₀ s| + |χ (s / R₀) * deriv φ₀ s| := abs_add_le _ _
        _ ≤ 2 * M * η + η := add_le_add hterm1 hterm2
        _ ≤ (2 * M + 2) * η := by linarith
        _ = ε := by dsimp only [η]; field_simp [show (2 * M + 2 : ℝ) ≠ 0 by positivity]
  -- Finally verify `(e ⁻¹' K) ∩ ball 0 R₀ = {z ∈ ball 0 R₀ | z.im = φ z.re}`.
  have hK_eq : (e ⁻¹' K) ∩ ball (0 : ℂ) R₀ = {z ∈ ball (0 : ℂ) R₀ | z.im = φ z.re} := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨hzK, hzb⟩
      have hzb_norm : ‖z‖ < R₀ := by simpa [mem_ball, dist_zero_right] using hzb
      have hz_r₁ : e z ∈ ball x r₁ := by
        rw [mem_ball, ← he0, e.dist_map, dist_zero_right]
        exact hzb_norm.trans_le hR₀_le_r₁
      obtain ⟨t, ht, hγ₀t⟩ := hsub₂ ⟨hzK, hz_r₁⟩
      have hγt : γ t = z := by simp [γ, hγ₀t]
      have ht_small : t ∈ Ioo (-δ₀) δ₀ := by
        by_contra hnot
        have hmem : t ∈ Sfar := ⟨Ioo_subset_Icc_self ht, hnot⟩
        have hzb1 : z ∈ ball (0 : ℂ) R₁ :=
          ball_subset_ball hR₀_le_R₁ hzb
        exact Set.disjoint_left.1 hR₁_disj hzb1 ⟨t, hmem, hγt⟩
      have ht_δ : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        have hle : δ₀ ≤ δ / 2 := min_le_left _ _
        exact ⟨by linarith [ht_small.1], by linarith [ht_small.2]⟩
      have hσ_ft : σ (f t) = t := hδ_inv ht_δ
      have hzre_le : |z.re| ≤ R₀ := (Complex.abs_re_le_norm z).trans hzb_norm.le
      refine ⟨hzb, ?_⟩
      rw [hφ_eq_φ₀ z.re hzre_le]
      change z.im = (γ (σ z.re)).im
      have hft : f t = z.re := by simp [f, hγt]
      rw [← hft, hσ_ft, hγt]
    · rintro ⟨hzb, hzim⟩
      have hzb_norm : ‖z‖ < R₀ := by simpa [mem_ball, dist_zero_right] using hzb
      have hzre_le : |z.re| ≤ R₀ := (Complex.abs_re_le_norm z).trans hzb_norm.le
      have hzre_a : dist z.re 0 < a := by
        rw [Real.dist_eq, sub_zero]
        linarith
      have hprop := ha_prop hzre_a
      let t : ℝ := σ z.re
      have ht_ioo : t ∈ Ioo (-1 : ℝ) 1 :=
        ⟨by linarith [hprop.2.2.2.1], by linarith [hprop.2.2.2.2]⟩
      have hγt : γ t = z := by
        apply Complex.ext
        · exact hprop.2.2.1
        · rw [hzim, hφ_eq_φ₀ z.re hzre_le]
      have hγ₀t : γ₀ t = e z := by
        have := congrArg e hγt
        simpa [γ] using this
      exact ⟨hγ₀t ▸ hsub₁ ⟨t, ht_ioo, rfl⟩, hzb⟩
  exact ⟨e, R₀, φ, he0, hR₀_pos, (ball_subset_ball hR₀_le_RB).trans hballB,
    hφ_cd, hφ0, hφ'0, hφ_lip, hφ_eq_zero, hK_eq⟩

/-! ### Outer variation: weak Neumann equation on `upperHalfGraph R₀ φ` -/

/-- **Weak Neumann equation on the upper side of a $C^1$ regular arc.** Let `(u, K)` be a
Dirichlet Mumford–Shah minimizer on `(B, g)`, with `ball 0 R₀ ⊆ B` and
`K ∩ ball 0 R₀ = {z ∈ ball 0 R₀ | z.im = φ z.re}` for a continuous `φ`. Let `Du` be the weak
Fréchet derivative of `Set.piecewise B u g` on `Opens.interior Kᶜ`. Then for every `C^1` function
`η : ℂ → ℝ` compactly supported in `ball 0 R₀`,
`∫ z in upperHalfGraph R₀ φ, ⟪(toDual ℝ ℂ).symm (Du z), (toDual ℝ ℂ).symm (fderiv ℝ η z)⟫_ℝ = 0`.
-/
theorem neumann_eq_upperHalfGraph {B K : Set ℂ} (hBo : IsOpen B) {g u : ℂ → ℝ}
    (hmin : IsMSDirichletMinimizer B g u K)
    {R₀ : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) (hballB : ball (0 : ℂ) R₀ ⊆ B)
    (hK_eq : K ∩ ball (0 : ℂ) R₀ = {z ∈ ball (0 : ℂ) R₀ | z.im = φ z.re})
    {Du : ℂ → ℂ →L[ℝ] ℝ}
    (hDu : TauCeti.HasWeakFDerivOn volume (Opens.interior Kᶜ)
      (@Set.piecewise ℂ (fun _ ↦ ℝ) B u g (Classical.decPred (· ∈ B))) Du)
    {η : ℂ → ℝ} (hηcd : ContDiff ℝ 1 η) (hηsupp : HasCompactSupport η)
    (hηsub : tsupport η ⊆ ball (0 : ℂ) R₀) :
    ∫ z in upperHalfGraph R₀ φ,
      ⟪(InnerProductSpace.toDual ℝ ℂ).symm (Du z),
        (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ η z)⟫_ℝ = 0 := by
  classical
  have hKcl : IsClosed K := hmin.isMSDirichletAdmissible.isClosed
  have hKc_open : IsOpen Kᶜ := hKcl.isOpen_compl
  have hInt_eq : (Opens.interior Kᶜ : Set ℂ) = Kᶜ := hKc_open.interior_eq
  let U₁ : Set ℂ := upperHalfGraph R₀ φ
  let U₂ : Set ℂ := lowerHalfGraph R₀ φ
  have hU₁o : IsOpen U₁ := isOpen_upperHalfGraph hφ
  have hU₂o : IsOpen U₂ := isOpen_lowerHalfGraph hφ
  have hU₁_sub_B : U₁ ⊆ B := fun z hz ↦ hballB hz.1
  have hU₁_sub_Kc : U₁ ⊆ Kᶜ := fun z hz hzK ↦ by
    have hmem : z ∈ K ∩ ball (0 : ℂ) R₀ := ⟨hzK, hz.1⟩
    rw [hK_eq] at hmem
    linarith [hmem.2, hz.2]
  have hU₁_sub_BK : U₁ ⊆ B \ K := subset_sdiff.2 ⟨hU₁_sub_B, Set.disjoint_right.2 fun z hzK hz ↦
    hU₁_sub_Kc hz hzK⟩
  -- Define the one-sided perturbation `ψ := U₁.indicator η`.
  let ψ : ℂ → ℝ := U₁.indicator η
  have hψ_cd : ContDiffOn ℝ 1 ψ Kᶜ := by
    intro z hz
    by_cases hz1 : z ∈ U₁
    · have hev : ψ =ᶠ[𝓝 z] η := by
        filter_upwards [hU₁o.mem_nhds hz1] with w hw
        exact indicator_of_mem hw η
      exact (hηcd.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
    · by_cases hzb : z ∈ ball (0 : ℂ) R₀
      · have hz2 : z ∈ U₂ := by
          refine ⟨hzb, lt_of_le_of_ne (not_lt.1 fun hlt ↦ hz1 ⟨hzb, hlt⟩) fun heq ↦ ?_⟩
          have : z ∈ K ∩ ball (0 : ℂ) R₀ := by rw [hK_eq]; exact ⟨hzb, heq⟩
          exact hz this.1
        have hev : ψ =ᶠ[𝓝 z] 0 := by
          filter_upwards [hU₂o.mem_nhds hz2] with w hw
          exact indicator_of_notMem (Set.disjoint_right.1
            (disjoint_upperHalfGraph_lowerHalfGraph R₀ φ) hw) η
        exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev).contDiffWithinAt
      · have hnot : z ∉ tsupport η := fun h ↦ hzb (hηsub h)
        have hev : ψ =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with w hw
          by_cases hw1 : w ∈ U₁
          · simp [ψ, indicator_of_mem hw1, image_eq_zero_of_notMem_tsupport hw]
          · simp [ψ, indicator_of_notMem hw1]
        exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev).contDiffWithinAt
  have hψ_fderiv_U₁ : ∀ z ∈ U₁, fderiv ℝ ψ z = fderiv ℝ η z := fun z hz ↦
    Filter.EventuallyEq.fderiv_eq (by
      filter_upwards [hU₁o.mem_nhds hz] with w hw; exact indicator_of_mem hw η)
  have hψ_fderiv_notU₁ : ∀ z ∈ Kᶜ \ U₁, fderiv ℝ ψ z = 0 := by
    intro z ⟨hzKc, hz1⟩
    by_cases hzb : z ∈ ball (0 : ℂ) R₀
    · have hz2 : z ∈ U₂ := by
        refine ⟨hzb, lt_of_le_of_ne (not_lt.1 fun hlt ↦ hz1 ⟨hzb, hlt⟩) fun heq ↦ ?_⟩
        have : z ∈ K ∩ ball (0 : ℂ) R₀ := by rw [hK_eq]; exact ⟨hzb, heq⟩
        exact hzKc this.1
      have hev : ψ =ᶠ[𝓝 z] 0 := by
        filter_upwards [hU₂o.mem_nhds hz2] with w hw
        exact indicator_of_notMem (Set.disjoint_right.1
          (disjoint_upperHalfGraph_lowerHalfGraph R₀ φ) hw) η
      rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    · have hnot : z ∉ tsupport η := fun h ↦ hzb (hηsub h)
      have hev : ψ =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with w hw
        by_cases hw1 : w ∈ U₁
        · simp [ψ, indicator_of_mem hw1, image_eq_zero_of_notMem_tsupport hw]
        · simp [ψ, indicator_of_notMem hw1]
      rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
  -- Check `Du` and `fderiv ℝ η` are in `L²(U₁)`.
  have hE_lt_top : msDirichletEnergy B g u K < ⊤ :=
    hmin.isMSDirichletAdmissible.msDirichletEnergy_lt_top
  rw [msDirichletEnergy_def] at hE_lt_top
  have hD_lt_top : dirichletEnergyOn (Opens.interior Kᶜ) (Set.piecewise B u g) (B \ K) < ⊤ :=
    lt_of_le_of_lt le_self_add hE_lt_top
  have hH_lt_top : μH[1] K < ⊤ := lt_of_le_of_lt le_add_self hE_lt_top
  have hBK_sub : B \ K ⊆ (Opens.interior Kᶜ : Set ℂ) := by
    rw [hInt_eq]; exact sdiff_subset_compl B K
  have hDu_int_BK : ∫⁻ z in B \ K, ENNReal.ofReal (‖Du z‖ ^ 2) ∂volume < ⊤ := by
    have hD_eq := dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn
      (by convert hDu using 1) hBK_sub
    rwa [← hD_eq]
  have hDu_meas_U₁ : AEStronglyMeasurable Du (volume.restrict U₁) :=
    hDu.locallyIntegrableOn_deriv.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (by rw [hInt_eq]; exact hU₁_sub_Kc) le_rfl)
  have hDu_int_U₁ : IntegrableOn (fun z ↦ ‖Du z‖ ^ 2) U₁ volume := by
    have hlt : ∫⁻ z in U₁, ENNReal.ofReal (‖Du z‖ ^ 2) ∂volume < ⊤ :=
      lt_of_le_of_lt (lintegral_mono_set hU₁_sub_BK) hDu_int_BK
    refine ⟨hDu_meas_U₁.norm.pow 2, ?_⟩
    simpa only [HasFiniteIntegral, Real.norm_of_nonneg (sq_nonneg _),
      Real.eNorm_eq_ofReal (sq_nonneg _)] using hlt
  have hη_fderiv_cont : Continuous (fderiv ℝ η) := hηcd.continuous_fderiv one_ne_zero
  have hη_fderiv_int : IntegrableOn (fun z ↦ ‖fderiv ℝ η z‖ ^ 2) U₁ volume := by
    have hsupp : HasCompactSupport (fun z ↦ ‖fderiv ℝ η z‖ ^ 2) :=
      HasCompactSupport.comp_left (g := fun r : ℝ ↦ r ^ 2) ((hηsupp.fderiv ℝ).norm) (by norm_num)
    exact (hη_fderiv_cont.norm.pow 2).integrable_of_hasCompactSupport hsupp |>.integrableOn
  -- Inner product helper in `ℂ →L[ℝ] ℝ` via `(toDual ℝ ℂ).symm`.
  let Gu : ℂ → ℂ := fun z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (Du z)
  let Gη : ℂ → ℂ := fun z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ η z)
  have hinner_int : IntegrableOn (fun z ↦ ⟪Gu z, Gη z⟫_ℝ) U₁ volume := by
    refine ((hDu_int_U₁.add hη_fderiv_int).div_const 2).mono' ?_ (Eventually.of_forall fun z ↦ ?_)
    · exact ((InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp_aestronglyMeasurable
        hDu_meas_U₁).inner
        ((InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp_aestronglyMeasurable
          hη_fderiv_cont.aestronglyMeasurable)
    · rw [Real.norm_eq_abs]
      dsimp only [Pi.add_apply]
      have hcs := abs_real_inner_le_norm (Gu z) (Gη z)
      have h1 : ‖Gu z‖ = ‖Du z‖ := LinearIsometryEquiv.norm_map _ _
      have h2 : ‖Gη z‖ = ‖fderiv ℝ η z‖ := LinearIsometryEquiv.norm_map _ _
      rw [h1, h2] at hcs
      nlinarith [sq_nonneg (‖Du z‖ - ‖fderiv ℝ η z‖)]
  -- Quadratic inequality for every `t : ℝ` via minimality against `(u + t • ψ, K)`.
  have hquad : ∀ t : ℝ,
      0 ≤ 2 * t * (∫ z in U₁, ⟪Gu z, Gη z⟫_ℝ) + t ^ 2 * (∫ z in U₁, ‖fderiv ℝ η z‖ ^ 2) := by
    intro t
    let ut : ℂ → ℝ := fun z ↦ u z + t * ψ z
    have hpw_t : Set.piecewise B ut g =
        fun z ↦ Set.piecewise B u g z + t * ψ z := by
      ext z
      simp only [Set.piecewise, ut]
      split_ifs with hzB
      · rfl
      · have hz1 : z ∉ U₁ := fun h ↦ hzB (hU₁_sub_B h)
        simp [ψ, indicator_of_notMem hz1]
    have hψ_wkp : TauCeti.MemWkpLoc 2 Kᶜ 1 ψ :=
      hψ_cd.memWkpLoc (Ω := ⟨Kᶜ, hKc_open⟩) Subset.rfl
    have hψ_weak : TauCeti.HasWeakFDerivOn volume (Opens.interior Kᶜ) ψ (fderiv ℝ ψ) := by
      have hcd' : ContDiffOn ℝ 1 ψ (Opens.interior Kᶜ : Set ℂ) := by rwa [hInt_eq]
      exact hcd'.hasWeakFDerivOn_fderiv
    have hDut : TauCeti.HasWeakFDerivOn volume (Opens.interior Kᶜ)
        (Set.piecewise B ut g) (fun z ↦ Du z + t • fderiv ℝ ψ z) := by
      rw [hpw_t]
      exact (by convert hDu using 1 : TauCeti.HasWeakFDerivOn volume (Opens.interior Kᶜ)
        (Set.piecewise B u g) Du).add (hψ_weak.const_smul t)
    -- Compute the energy of `ut` on `B \ K` by splitting into `(B \ K) \ U₁` and `U₁`.
    have hU₁_m : MeasurableSet U₁ := hU₁o.measurableSet
    have hBK_m : MeasurableSet (B \ K) := hBo.measurableSet.diff hKcl.measurableSet
    have hrest_m : MeasurableSet ((B \ K) \ U₁) := hBK_m.diff hU₁_m
    have hsplit : B \ K = ((B \ K) \ U₁) ∪ U₁ := by
      rw [union_comm]; exact (union_sdiff_cancel hU₁_sub_BK).symm
    have hdisj : Disjoint ((B \ K) \ U₁) U₁ := disjoint_sdiff_self_left
    have hrest_eq :
        ∫⁻ z in (B \ K) \ U₁, ENNReal.ofReal (‖Du z + t • fderiv ℝ ψ z‖ ^ 2) ∂volume =
          ∫⁻ z in (B \ K) \ U₁, ENNReal.ofReal (‖Du z‖ ^ 2) ∂volume := by
      refine setLIntegral_congr_fun hrest_m fun z ⟨⟨_, hzK⟩, hz1⟩ ↦ ?_
      rw [hψ_fderiv_notU₁ z ⟨hzK, hz1⟩, smul_zero, add_zero]
    have hU₁_eq : ∀ z ∈ U₁,
        ‖Du z + t • fderiv ℝ ψ z‖ ^ 2 =
          ‖Du z‖ ^ 2 + 2 * t * ⟪Gu z, Gη z⟫_ℝ + t ^ 2 * ‖fderiv ℝ η z‖ ^ 2 := by
      intro z hz
      rw [hψ_fderiv_U₁ z hz]
      have h1 : ‖Du z + t • fderiv ℝ η z‖ = ‖Gu z + t • Gη z‖ := by
        rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ ℂ).symm, map_add, map_smul]
      rw [h1, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
      ring
    have hInt_U₁_t : IntegrableOn (fun z ↦ ‖Du z + t • fderiv ℝ ψ z‖ ^ 2) U₁ volume :=
      ((hDu_int_U₁.add (hinner_int.const_mul (2 * t))).add
        (hη_fderiv_int.const_mul (t ^ 2))).congr_fun (fun z hz ↦ (hU₁_eq z hz).symm) hU₁_m
    have hU₁_t_lt : ∫⁻ z in U₁, ENNReal.ofReal (‖Du z + t • fderiv ℝ ψ z‖ ^ 2) ∂volume < ⊤ := by
      simpa only [HasFiniteIntegral, Real.norm_of_nonneg (sq_nonneg _),
        Real.eNorm_eq_ofReal (sq_nonneg _)] using hInt_U₁_t.hasFiniteIntegral
    have hrest_lt : ∫⁻ z in (B \ K) \ U₁, ENNReal.ofReal (‖Du z‖ ^ 2) ∂volume < ⊤ :=
      lt_of_le_of_lt (lintegral_mono_set sdiff_subset) hDu_int_BK
    have hD_ut_eq : dirichletEnergyOn (Opens.interior Kᶜ) (Set.piecewise B ut g) (B \ K) =
        (∫⁻ z in (B \ K) \ U₁, ENNReal.ofReal (‖Du z‖ ^ 2) ∂volume) +
          ∫⁻ z in U₁, ENNReal.ofReal (‖Du z + t • fderiv ℝ ψ z‖ ^ 2) ∂volume := by
      rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDut hBK_sub]
      conv_lhs => rw [hsplit]
      rw [lintegral_union hU₁_m hdisj, hrest_eq]
    have hD_u_eq : dirichletEnergyOn (Opens.interior Kᶜ) (Set.piecewise B u g) (B \ K) =
        (∫⁻ z in (B \ K) \ U₁, ENNReal.ofReal (‖Du z‖ ^ 2) ∂volume) +
          ∫⁻ z in U₁, ENNReal.ofReal (‖Du z‖ ^ 2) ∂volume := by
      rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn (by convert hDu using 1) hBK_sub]
      conv_lhs => rw [hsplit]
      rw [lintegral_union hU₁_m hdisj]
    have hadm : IsMSDirichletAdmissible B g ut K := by
      rw [isMSDirichletAdmissible_iff]
      refine ⟨hKcl, hmin.isMSDirichletAdmissible.subset_closure, ?_, ?_⟩
      · rw [hpw_t]
        exact hmin.isMSDirichletAdmissible.memWkpLoc.add (hψ_wkp.const_smul t)
      · rw [msDirichletEnergy_def, hD_ut_eq]
        exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hrest_lt, hU₁_t_lt⟩, hH_lt_top⟩
    have hle := hmin.energy_le hadm
    rw [msDirichletEnergy_def, msDirichletEnergy_def, hD_u_eq, hD_ut_eq] at hle
    have hle1 : ∫⁻ z in U₁, ENNReal.ofReal (‖Du z‖ ^ 2) ∂volume ≤
        ∫⁻ z in U₁, ENNReal.ofReal (‖Du z + t • fderiv ℝ ψ z‖ ^ 2) ∂volume := by
      have h1 := ENNReal.le_of_add_le_add_right hH_lt_top.ne hle
      exact ENNReal.le_of_add_le_add_left hrest_lt.ne h1
    rw [← ofReal_integral_eq_lintegral_ofReal hDu_int_U₁
        (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hInt_U₁_t
        (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg hU₁_m fun _ _ ↦ sq_nonneg _)] at hle1
    have hInt_expand : ∫ z in U₁, ‖Du z + t • fderiv ℝ ψ z‖ ^ 2 =
        (∫ z in U₁, ‖Du z‖ ^ 2) + 2 * t * (∫ z in U₁, ⟪Gu z, Gη z⟫_ℝ) +
          t ^ 2 * (∫ z in U₁, ‖fderiv ℝ η z‖ ^ 2) := by
      calc ∫ z in U₁, ‖Du z + t • fderiv ℝ ψ z‖ ^ 2
          = ∫ z in U₁, (‖Du z‖ ^ 2 + 2 * t * ⟪Gu z, Gη z⟫_ℝ +
              t ^ 2 * ‖fderiv ℝ η z‖ ^ 2) := setIntegral_congr_fun hU₁_m hU₁_eq
        _ = (∫ z in U₁, (‖Du z‖ ^ 2 + 2 * t * ⟪Gu z, Gη z⟫_ℝ)) +
              ∫ z in U₁, t ^ 2 * ‖fderiv ℝ η z‖ ^ 2 :=
            integral_add (hDu_int_U₁.add (hinner_int.const_mul (2 * t)))
              (hη_fderiv_int.const_mul (t ^ 2))
        _ = (∫ z in U₁, ‖Du z‖ ^ 2) + (∫ z in U₁, 2 * t * ⟪Gu z, Gη z⟫_ℝ) +
              ∫ z in U₁, t ^ 2 * ‖fderiv ℝ η z‖ ^ 2 := by
            rw [integral_add hDu_int_U₁ (hinner_int.const_mul (2 * t))]
        _ = (∫ z in U₁, ‖Du z‖ ^ 2) + 2 * t * (∫ z in U₁, ⟪Gu z, Gη z⟫_ℝ) +
              t ^ 2 * (∫ z in U₁, ‖fderiv ℝ η z‖ ^ 2) := by
            rw [integral_const_mul, integral_const_mul]
    linarith
  -- Deduce `∫ ⟪Gu, Gη⟫ = 0` from `0 ≤ 2 t A + t² B` for all `t`.
  let A : ℝ := ∫ z in U₁, ⟪Gu z, Gη z⟫_ℝ
  let B₀ : ℝ := ∫ z in U₁, ‖fderiv ℝ η z‖ ^ 2
  have hB₀ : 0 ≤ B₀ := setIntegral_nonneg hU₁o.measurableSet fun _ _ ↦ sq_nonneg _
  by_contra hA
  let t₀ : ℝ := -A / (B₀ + 1)
  have hq := hquad t₀
  have hcalc : 2 * t₀ * A + t₀ ^ 2 * B₀ = -(A ^ 2 * (B₀ + 2)) / (B₀ + 1) ^ 2 := by
    dsimp only [t₀]; field_simp [show B₀ + 1 ≠ 0 by linarith]; ring
  rw [hcalc] at hq
  have hnum : 0 < A ^ 2 * (B₀ + 2) := mul_pos (sq_pos_of_ne_zero hA) (by linarith)
  have hden : 0 < (B₀ + 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hneg : -(A ^ 2 * (B₀ + 2)) / (B₀ + 1) ^ 2 < 0 := by
    rw [neg_div]; exact neg_lt_zero.2 (div_pos hnum hden)
  linarith

/-! ### Planar Euclidean–complex coordinates and horizontal reflection -/

/-- Planar two-dimensional Euclidean space `EuclideanSpace ℝ (Fin 2)`. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The upward vertical basis vector `(0, 1)` in `E2`. -/
noncomputable def e2Unit : E2 := EuclideanSpace.single 1 1

/-- The canonical real linear isometry `ℂ ≃ₗᵢ[ℝ] E2` sending `z` to `(z.re, z.im)`. -/
noncomputable def complexToE2 : ℂ ≃ₗᵢ[ℝ] E2 where
  toFun z := WithLp.toLp 2 ![z.re, z.im]
  invFun x := ⟨x 0, x 1⟩
  left_inv z := by apply Complex.ext <;> rfl
  right_inv x := by
    ext i
    fin_cases i <;> rfl
  map_add' z w := by
    ext i
    fin_cases i <;> simp
  map_smul' r z := by
    ext i
    fin_cases i <;> simp
  norm_map' z := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply, sq]

@[simp]
theorem complexToE2_apply_zero (z : ℂ) : complexToE2 z 0 = z.re := by
  unfold complexToE2; rfl

@[simp]
theorem complexToE2_apply_one (z : ℂ) : complexToE2 z 1 = z.im := by
  unfold complexToE2; rfl

@[simp]
theorem complexToE2_symm_re (x : E2) : (complexToE2.symm x).re = x 0 := by
  unfold complexToE2; rfl

@[simp]
theorem complexToE2_symm_im (x : E2) : (complexToE2.symm x).im = x 1 := by
  unfold complexToE2; rfl

theorem e2Unit_ne_zero : e2Unit ≠ 0 := by
  intro h
  have h1 : e2Unit 1 = 0 := by rw [h]; rfl
  simp [e2Unit] at h1

theorem inner_e2Unit (x : E2) : ⟪x, e2Unit⟫_ℝ = x 1 := by
  simp [e2Unit, EuclideanSpace.inner_single_right]

theorem norm_e2Unit : ‖e2Unit‖ = 1 := by
  simp [e2Unit]

@[simp]
theorem e2Unit_apply_zero : e2Unit 0 = 0 := by
  simp [e2Unit]

@[simp]
theorem e2Unit_apply_one : e2Unit 1 = 1 := by
  simp [e2Unit]

theorem hyperplaneReflection_e2Unit_apply (x : E2) :
    TauCeti.hyperplaneReflection e2Unit 0 x = WithLp.toLp 2 ![x 0, -x 1] := by
  ext i
  rw [TauCeti.hyperplaneReflection_apply, inner_e2Unit, norm_e2Unit]
  fin_cases i
  · simp [e2Unit]
  · simp [e2Unit]; ring

theorem hyperplaneReflection_e2Unit_complex (z : ℂ) :
    complexToE2.symm (TauCeti.hyperplaneReflection e2Unit 0 (complexToE2 z)) =
      ⟨z.re, -z.im⟩ := by
  apply Complex.ext
  · simp [hyperplaneReflection_e2Unit_apply]
  · simp [hyperplaneReflection_e2Unit_apply]

/-! ### Half-disk regions and complex Neumann even reflection -/

/-- The upper half-disk `B_R^+ = ball 0 R ∩ {z | 0 < z.im}` in `ℂ`. -/
noncomputable def upperHalfBallC (R : ℝ) : Set ℂ := ball (0 : ℂ) R ∩ {z : ℂ | 0 < z.im}

@[simp]
theorem mem_upperHalfBallC {R : ℝ} {z : ℂ} :
    z ∈ upperHalfBallC R ↔ z ∈ ball (0 : ℂ) R ∧ 0 < z.im := Iff.rfl

theorem isOpen_upperHalfBallC (R : ℝ) : IsOpen (upperHalfBallC R) :=
  isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)

theorem convex_upperHalfBallC (R : ℝ) : Convex ℝ (upperHalfBallC R) :=
  (convex_ball 0 R).inter (convex_halfSpace_gt Complex.imCLM.isLinear 0)

/-- The upper half-disk in `E2`: `{x ∈ ball 0 R | 0 < x 1}`. -/
noncomputable def upperHalfBallE2 (R : ℝ) : Set E2 := ball (0 : E2) R ∩ {x : E2 | 0 < x 1}

@[simp]
theorem mem_upperHalfBallE2 {R : ℝ} {x : E2} :
    x ∈ upperHalfBallE2 R ↔ x ∈ ball (0 : E2) R ∧ 0 < x 1 := Iff.rfl

theorem isOpen_upperHalfBallE2 (R : ℝ) : IsOpen (upperHalfBallE2 R) :=
  isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous)

theorem complexToE2_preimage_upperHalfBallE2 (R : ℝ) :
    complexToE2 ⁻¹' upperHalfBallE2 R = upperHalfBallC R := by
  ext z
  simp [upperHalfBallE2, upperHalfBallC]

theorem complexToE2_image_upperHalfBallC (R : ℝ) :
    complexToE2 '' upperHalfBallC R = upperHalfBallE2 R := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩; simpa [upperHalfBallC, upperHalfBallE2] using hz
  · intro hx; exact ⟨complexToE2.symm x, by simpa [upperHalfBallC, upperHalfBallE2] using hx,
      complexToE2.apply_symm_apply x⟩

/-- **Neumann even reflection across `{x 1 = 0}`.** Let `R : ℝ`, let `v : ℂ → ℝ` belong to
`W^{1,2}_loc(B_R^+)` with finite `L²` weak derivative on `B_R^+`, and let `a : E2 → Matrix (Fin 2)
(Fin 2) ℝ` be bounded and measurable on `B_R^+`. Suppose `v` (transported to `E2`) satisfies the
weak homogeneous Neumann equation `∫_{B_R^+} ⟨a ∇v, ∇φ⟩ = 0` for every test function `φ` on the
full disk `B_R`. Then the even reflection `w(x) = v(x₀, |x₁|)` defines an element `W ∈ W^{1,2}(B_R)`
solving `energyFormH1 (reflectPrincipal e2Unit 0 a) 0 0 W φ = 0` for all `φ ∈ 𝓓(B_R, ℝ)`. -/
theorem exists_w1p_evenReflection_neumann_complex {R : ℝ} {v : ℂ → ℝ}
    (hv : TauCeti.MemWkpLoc 2 (upperHalfBallC R) 1 v)
    {Dv : ℂ → ℂ →L[ℝ] ℝ}
    (hDv : TauCeti.HasWeakFDerivOn volume ⟨upperHalfBallC R, isOpen_upperHalfBallC R⟩ v Dv)
    (hDvL2 : MemLp Dv 2 (volume.restrict (upperHalfBallC R)))
    {a : E2 → Matrix (Fin 2) (Fin 2) ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict (upperHalfBallE2 R)))
    {Lam : ℝ} (ha_bd : ∀ x ∈ upperHalfBallE2 R, ‖TauCeti.PDE.matrixBilinearForm (a x)‖ ≤ Lam)
    (hNeumann : ∀ φ : 𝓓((⟨ball (0 : E2) R, isOpen_ball⟩ : Opens E2), ℝ),
      ∫ x in upperHalfBallE2 R,
        TauCeti.PDE.matrixBilinearForm (a x)
          (∇ (φ : E2 → ℝ) x)
          (complexToE2 ((InnerProductSpace.toDual ℝ ℂ).symm (Dv (complexToE2.symm x)))) = 0) :
    ∃ W : TauCeti.W1p volume (⟨ball (0 : E2) R, isOpen_ball⟩ : Opens E2) 2,
      (TauCeti.W1p.value W =ᵐ[volume.restrict (ball (0 : E2) R)]
        fun x ↦ v ⟨x 0, |x 1|⟩) ∧
      (TauCeti.W1p.gradient W =ᵐ[volume.restrict (upperHalfBallE2 R)]
        fun x ↦ complexToE2 ((InnerProductSpace.toDual ℝ ℂ).symm (Dv (complexToE2.symm x)))) ∧
      (∀ φ : 𝓓((⟨ball (0 : E2) R, isOpen_ball⟩ : Opens E2), ℝ),
        TauCeti.PDE.energyFormH1 (TauCeti.PDE.reflectPrincipal e2Unit 0 a) 0 0 W
          (TauCeti.W1p.ofTestFunctionₗ volume ⟨ball (0 : E2) R, isOpen_ball⟩ 2 φ) = 0) := by
  obtain ⟨hmemLpLoc, -⟩ :=
    (TauCeti.memWkpLoc_succ_iff_of_isOpen
      (Ω := (⟨upperHalfBallC R, isOpen_upperHalfBallC R⟩ : Opens ℂ))).1 hv
  have hu_loc : ∀ V : Opens ℂ, IsCompact (closure (V : Set ℂ)) →
      closure (V : Set ℂ) ⊆ upperHalfBallC R → MemLp v 2 (volume.restrict (V : Set ℂ)) := by
    intro V hVc hVsub
    have hcl : MemLp v 2 (volume.restrict (closure (V : Set ℂ))) :=
      (TauCeti.memLpLoc_iff.1 hmemLpLoc) (closure (V : Set ℂ)) hVsub hVc
    exact hcl.mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hvL2 : MemLp v 2 (volume.restrict (upperHalfBallC R)) :=
    memLp_of_memWkpLoc_convex_finite_grad (convex_upperHalfBallC R)
      (isBounded_ball.subset inter_subset_left) (by norm_num) (by norm_num) hu_loc hDv hDvL2
  let B_E2 : Opens E2 := ⟨ball (0 : E2) R, isOpen_ball⟩
  let H_E2 : Opens E2 := ⟨{x : E2 | 0 < x 1},
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous⟩
  have hBH_eq : ((B_E2 ⊓ H_E2 : Opens E2) : Set E2) = upperHalfBallE2 R := rfl
  let vE2 : E2 → ℝ := v ∘ complexToE2.symm
  let DvE2 : E2 → E2 →L[ℝ] ℝ := fun x ↦
    (Dv (complexToE2.symm x)).comp
      (complexToE2.symm.toContinuousLinearEquiv : E2 →L[ℝ] ℂ)
  have hmaps : MapsTo (complexToE2.symm.toContinuousLinearEquiv : E2 → ℂ)
      ((B_E2 ⊓ H_E2 : Opens E2) : Set E2) (upperHalfBallC R) := by
    intro x hx
    change complexToE2.symm x ∈ upperHalfBallC R
    rw [mem_upperHalfBallC, mem_ball, dist_zero_right, complexToE2.symm.norm_map,
      complexToE2_symm_im]
    exact ⟨by simpa [B_E2] using hx.1, hx.2⟩
  have hDvE2 : TauCeti.HasWeakFDerivOn volume (B_E2 ⊓ H_E2) vE2 DvE2 :=
    hDv.comp_continuousLinearEquiv complexToE2.symm.toContinuousLinearEquiv
      complexToE2.symm.measurePreserving hmaps
  have hpre_half : complexToE2.symm ⁻¹' upperHalfBallC R =
      ((B_E2 ⊓ H_E2 : Opens E2) : Set E2) := by
    ext x
    simp [B_E2, H_E2, upperHalfBallC]
  have hmp_half : MeasurePreserving complexToE2.symm
      (volume.restrict ((B_E2 ⊓ H_E2 : Opens E2) : Set E2))
      (volume.restrict (upperHalfBallC R)) := by
    rw [← hpre_half]
    exact complexToE2.symm.measurePreserving.restrict_preimage_emb
      complexToE2.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding (upperHalfBallC R)
  have hvE2_L2 : MemLp vE2 2 (volume.restrict ((B_E2 ⊓ H_E2 : Opens E2) : Set E2)) :=
    hvL2.comp_measurePreserving hmp_half
  have hDvE2_L2 : MemLp DvE2 2 (volume.restrict ((B_E2 ⊓ H_E2 : Opens E2) : Set E2)) := by
    have h1 : MemLp (fun x : E2 ↦ Dv (complexToE2.symm x)) 2
        (volume.restrict ((B_E2 ⊓ H_E2 : Opens E2) : Set E2)) :=
      hDvL2.comp_measurePreserving hmp_half
    let L : (ℂ →L[ℝ] ℝ) →L[ℝ] (E2 →L[ℝ] ℝ) :=
      ContinuousLinearMap.compL ℝ E2 ℂ ℝ |>.flip
        (complexToE2.symm.toContinuousLinearEquiv : E2 →L[ℝ] ℂ)
    exact (h1.norm.const_mul ‖L‖).mono'
      (L.continuous.comp_aestronglyMeasurable h1.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ L.le_opNorm _)
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨v_E2, hvE2_val, hvE2_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hvE2_L2 hDvE2_L2 hDvE2
  have hgrad_id : ∀ x : E2,
      (InnerProductSpace.toDual ℝ E2).symm (DvE2 x) =
        complexToE2 ((InnerProductSpace.toDual ℝ ℂ).symm (Dv (complexToE2.symm x))) := by
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [InnerProductSpace.toDual_symm_apply]
    change Dv (complexToE2.symm x) (complexToE2.symm y) = _
    rw [← complexToE2.symm.inner_map_map, complexToE2.symm_apply_apply,
      InnerProductSpace.toDual_symm_apply]
  have hH : ∀ x : E2, x ∈ H_E2 ↔ 0 < ⟪x, e2Unit⟫_ℝ := fun x ↦ by simp [H_E2, inner_e2Unit]
  have hU_inv : MapsTo (TauCeti.hyperplaneReflection e2Unit 0)
      (B_E2 : Set E2) (B_E2 : Set E2) := by
    intro x hx
    simp only [B_E2, Opens.coe_mk, mem_ball, dist_zero_right,
      hyperplaneReflection_e2Unit_apply] at hx ⊢
    have hnorm : ‖WithLp.toLp 2 ![x 0, -x 1]‖ = ‖x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, sq]
    rwa [hnorm]
  have hNeumann' : ∀ φ : 𝓓(B_E2, ℝ),
      ∫ x in (B_E2 : Set E2) ∩ (H_E2 : Set E2),
        TauCeti.PDE.matrixBilinearForm (a x)
          (∇ (φ : E2 → ℝ) x) (TauCeti.W1p.gradient v_E2 x) = 0 := by
    intro φ
    have hcongr : (fun x ↦ TauCeti.PDE.matrixBilinearForm (a x)
          (∇ (φ : E2 → ℝ) x) (TauCeti.W1p.gradient v_E2 x)) =ᵐ[volume.restrict (upperHalfBallE2 R)]
        fun x ↦ TauCeti.PDE.matrixBilinearForm (a x) (∇ (φ : E2 → ℝ) x)
          (complexToE2 ((InnerProductSpace.toDual ℝ ℂ).symm (Dv (complexToE2.symm x)))) := by
      filter_upwards [hvE2_grad] with x hx
      rw [hx, hgrad_id x]
    rw [show (B_E2 : Set E2) ∩ (H_E2 : Set E2) = upperHalfBallE2 R from rfl,
      integral_congr_ae hcongr]
    exact hNeumann φ
  obtain ⟨W, hW_val, hW_grad, -, hW_pde⟩ :=
    exists_w1p_evenReflection_neumann e2Unit_ne_zero hH hU_inv v_E2 ha_meas ha_bd hNeumann'
  refine ⟨W, ?_, ?_, hW_pde⟩
  · let Bpos : Set E2 := upperHalfBallE2 R
    let Bneg : Set E2 := ball (0 : E2) R ∩ {x : E2 | x 1 < 0}
    have hBpos_m : MeasurableSet Bpos := (isOpen_upperHalfBallE2 R).measurableSet
    have hBneg_m : MeasurableSet Bneg :=
      (isOpen_ball.inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          continuous_const)).measurableSet
    have hvol_axis : volume {x : E2 | x 1 = 0} = 0 := by
      have hsub : {x : E2 | x 1 = 0} =
          (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : E2 →ₗ[ℝ] ℝ) : Set E2) := by
        ext x; simp
      rw [hsub]
      refine Measure.addHaar_submodule volume _ ?_
      intro htop
      have hmem : e2Unit ∈
          LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : E2 →ₗ[ℝ] ℝ) :=
        htop ▸ Submodule.mem_top
      simp at hmem
    have hsplit : (ball (0 : E2) R : Set E2) =ᵐ[volume] Bpos ∪ Bneg := by
      refine ae_eq_set.2 ⟨?_, measure_mono_null (fun x hx ↦ by
        simp only [Bpos, Bneg, upperHalfBallE2, Set.mem_sdiff, mem_union, mem_inter_iff] at hx
        exact hx.2 (hx.1.elim And.left And.left)) measure_empty⟩
      refine measure_mono_null (fun x hx ↦ ?_) hvol_axis
      simp only [Bpos, Bneg, upperHalfBallE2, Set.mem_sdiff, mem_union, mem_inter_iff,
        mem_ofPred_eq, not_or, not_and, not_lt] at hx
      exact le_antisymm (hx.2.1 hx.1) (hx.2.2 hx.1)
    have hdisj : Disjoint Bpos Bneg :=
      disjoint_left.2 fun x h1 h2 ↦ not_lt.2 (show (0 : ℝ) < x 1 from h1.2).le h2.2
    let ρ : E2 ≃ᵃⁱ[ℝ] E2 := TauCeti.hyperplaneReflection e2Unit 0
    have hρ_mp : MeasurePreserving ρ volume volume :=
      TauCeti.measurePreserving_hyperplaneReflection volume e2Unit 0
    have hρ_emb : MeasurableEmbedding ρ := ρ.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have hρ_pre : ρ ⁻¹' Bpos = Bneg := by
      ext x
      simp only [ρ, Bpos, Bneg, upperHalfBallE2, mem_preimage, mem_inter_iff, mem_ball,
        dist_zero_right, mem_ofPred_eq, hyperplaneReflection_e2Unit_apply]
      have hnorm : ‖WithLp.toLp 2 ![x 0, -x 1]‖ = ‖x‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, sq]
      rw [hnorm]; simp
    have hmp_neg : MeasurePreserving ρ (volume.restrict Bneg) (volume.restrict Bpos) := by
      simpa [hρ_pre] using hρ_mp.restrict_preimage_emb hρ_emb Bpos
    have hvE2_pos : TauCeti.W1p.value v_E2 =ᵐ[volume.restrict Bpos]
        fun x ↦ v (complexToE2.symm x) :=
      hvE2_val
    have hvE2_neg : (fun x ↦ TauCeti.W1p.value v_E2 (ρ x)) =ᵐ[volume.restrict Bneg]
        fun x ↦ v (complexToE2.symm (ρ x)) :=
      hmp_neg.quasiMeasurePreserving.ae hvE2_val
    have hW_val_pos : ∀ᵐ x ∂volume.restrict Bpos, TauCeti.W1p.value W x =
        if 0 ≤ ⟪x, e2Unit⟫_ℝ then TauCeti.W1p.value v_E2 x
        else TauCeti.W1p.value v_E2 (ρ x) :=
      ae_mono (Measure.restrict_mono (show Bpos ⊆ (B_E2 : Set E2) from inter_subset_left) le_rfl)
        hW_val
    have hW_val_neg : ∀ᵐ x ∂volume.restrict Bneg, TauCeti.W1p.value W x =
        if 0 ≤ ⟪x, e2Unit⟫_ℝ then TauCeti.W1p.value v_E2 x
        else TauCeti.W1p.value v_E2 (ρ x) :=
      ae_mono (Measure.restrict_mono (show Bneg ⊆ (B_E2 : Set E2) from inter_subset_left) le_rfl)
        hW_val
    rw [Measure.restrict_congr_set hsplit, Measure.restrict_union hdisj hBneg_m,
      EventuallyEq, ae_add_measure_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [hW_val_pos, hvE2_pos, ae_restrict_mem hBpos_m] with x hxW hxv hx
      have hx1 : 0 < x 1 := hx.2
      have hpos : 0 ≤ ⟪x, e2Unit⟫_ℝ := by rw [inner_e2Unit]; exact hx1.le
      simp only [hxW, hpos, ↓reduceIte, hxv]
      congr 1
      apply Complex.ext <;> simp [abs_of_pos hx1]
    · filter_upwards [hW_val_neg, hvE2_neg, ae_restrict_mem hBneg_m] with x hxW hxv hx
      have hx1 : x 1 < 0 := hx.2
      have hneg : ¬ (0 ≤ ⟪x, e2Unit⟫_ℝ) := by rw [inner_e2Unit]; exact not_le.2 hx1
      simp only [hxW, hneg, ↓reduceIte, hxv]
      congr 1
      apply Complex.ext
      · simp [ρ, hyperplaneReflection_e2Unit_apply]
      · simp [ρ, hyperplaneReflection_e2Unit_apply, abs_of_neg hx1]
  · filter_upwards [hW_grad, hvE2_grad] with x hx1 hx2
    rw [hx1, hx2, hgrad_id x]

end PaperLib.MumfordShah
