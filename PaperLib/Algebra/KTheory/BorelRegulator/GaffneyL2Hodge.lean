/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure

/-!
# Gaffney–Stokes $L^2$ Orthogonality, Harmonic Injectivity, and Hilbert $L^2$ Hodge Decomposition

Following M. P. Gaffney (*Ann. of Math.* (2) **60** (1954), 140–145) and A. Borel
(*Ann. Sci. Éc. Norm. Supér.* (4) **7** (1974), 235–272, §§5–6), this module proves under
standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Gaffney Cutoff Exhaustions and $L^2$-Stokes Orthogonality**:
   defines `GaffneyExhaustion`, shows compact manifolds carry the constant exhaustion
   `compactGaffneyExhaustion`, proves the sharp Koszul wedge-gradient inequality
   `‖u ∧ x‖ ≤ ‖u‖ * ‖x‖`, and derives `gaffney_integral_inner_mextDeriv_eq_zero` and
   harmonic injectivity `eq_zero_of_codifferential_eq_zero_of_eq_mextDeriv_l2`.
2. **Hilbert-Space $L^2$ Hodge Decomposition**:
   for any closed two-step Hilbert cochain complex `ClosedL2Step`, proves unique orthogonal
   decomposition `l2Hodge_orthogonal_decomp`, the reduced $L^2$ Hodge isomorphism
   `l2HodgeReducedEquiv`, injectivity into unreduced cohomology
   `l2Hodge_harmonic_to_cohomology_injective`, closed-range criterion
   `isClosed_l2Coboundaries_of_spectral_gap`, and unreduced $L^2$ Hodge isomorphism
   `l2HodgeUnreducedEquiv`.
3. **Non-$L^2$ Sharpness Witness**:
   proves `sharpness_nonL2_harmonic_exact_realLine`, showing that `dx` on the infinite-volume
   line `ℝ` is nonzero and closed yet exact (`dx = d(id)`), so the $L^2$ / finite-volume
   hypothesis cannot be dropped.
-/

public noncomputable section

open Bundle Filter MeasureTheory Set Topology
open TauCeti
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

namespace PaperLib.Algebra.KTheory.BorelRegulator.GaffneyL2Hodge

/-! ### 1. Gaffney Cutoff Exhaustions and $L^2$-Stokes Orthogonality -/

/-- A **Gaffney cutoff exhaustion** on a smooth Riemannian manifold `M`: compactly supported
smooth functions `χ_n` with `0 ≤ χ_n ≤ 1`, `χ_n → 1` pointwise, and uniform gradient decay
`‖∇χ_n‖ → 0` (`\label{def:br-glh-gaffney}`). -/
structure GaffneyExhaustion {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] where
  /-- Sequence of smooth cutoff functions. -/
  cutoff : ℕ → C^∞⟮I, M; ℝ⟯
  /-- Each cutoff has compact support. -/
  hasCompactSupport_cutoff : ∀ n, HasCompactSupport (cutoff n)
  /-- Nonnegativity `0 ≤ χ_n(x)`. -/
  nonneg_cutoff : ∀ n x, 0 ≤ cutoff n x
  /-- Upper bound `χ_n(x) ≤ 1`. -/
  le_one_cutoff : ∀ n x, cutoff n x ≤ 1
  /-- Pointwise convergence `χ_n(x) → 1`. -/
  tendsto_cutoff : ∀ x, Tendsto (fun n ↦ cutoff n x) atTop (𝓝 1)
  /-- Uniform gradient bound sequence `ε_n → 0`. -/
  gradBound : ℕ → ℝ
  /-- Vanishing of the gradient bound `ε_n → 0`. -/
  tendsto_gradBound : Tendsto gradBound atTop (𝓝 0)
  /-- Pointwise gradient control `‖∇χ_n(x)‖ ≤ ε_n`. -/
  norm_mgradient_le : ∀ n x, ‖Manifold.mgradient I (cutoff n) x‖ ≤ gradBound n

section CompactExhaustion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Every compact Riemannian manifold admits the constant Gaffney exhaustion `χ_n ≡ 1`
(`\label{lem:br-glh-compact}`). -/
def compactGaffneyExhaustion [CompactSpace M] : GaffneyExhaustion I M where
  cutoff _ := ⟨fun _ ↦ 1, contMDiff_const⟩
  hasCompactSupport_cutoff _ := HasCompactSupport.of_compactSpace _
  nonneg_cutoff _ _ := zero_le_one
  le_one_cutoff _ _ := le_rfl
  tendsto_cutoff _ := tendsto_const_nhds
  gradBound _ := 0
  tendsto_gradBound := tendsto_const_nhds
  norm_mgradient_le _ x := by
    have h0 : Manifold.mgradient I (fun _ : M ↦ (1 : ℝ)) x = 0 := by
      apply ext_inner_right ℝ
      intro v
      rw [Manifold.inner_mgradient, mvfderiv_const, inner_zero_left]
      rfl
    change ‖Manifold.mgradient I (fun _ : M ↦ (1 : ℝ)) x‖ ≤ 0
    rw [h0, norm_zero]

/-- Constant cutoff evaluation for `compactGaffneyExhaustion`
(`\label{lem:br-glh-compact}`). -/
@[simp]
theorem compactGaffneyExhaustion_cutoff [CompactSpace M] (n : ℕ) (x : M) :
    (compactGaffneyExhaustion (I := I) (M := M)).cutoff n x = 1 := by
  simp [compactGaffneyExhaustion]

/-- Zero gradient bound for `compactGaffneyExhaustion`
(`\label{lem:br-glh-compact}`). -/
@[simp]
theorem compactGaffneyExhaustion_gradBound [CompactSpace M] (n : ℕ) :
    (compactGaffneyExhaustion (I := I) (M := M)).gradBound n = 0 := by
  simp [compactGaffneyExhaustion]

end CompactExhaustion

section GaffneyOrthogonality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem norm_wedgeLeft_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (u : V) (k : ℕ) (x : ⋀[ℝ]^k V) :
    ‖ExteriorAlgebra.wedgeLeft u k x‖ ≤ ‖u‖ * ‖x‖ := by
  have hsq : ‖ExteriorAlgebra.wedgeLeft u k x‖ ^ 2 ≤ (‖u‖ * ‖x‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_wedgeLeft_eq_inner_koszulDifferential]
    rcases k with _ | k
    · have h0 := LinearMap.congr_fun (koszulDifferential_comp_wedgeLeft_zero (innerₗ V u) u) x
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
        innerₗ_apply_apply, real_inner_self_eq_norm_sq] at h0
      rw [h0, real_inner_smul_right, real_inner_self_eq_norm_sq, mul_pow]
    · have h1 := LinearMap.congr_fun
        (wedgeLeft_comp_koszulDifferential_add (innerₗ V u) u k) x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.id_apply, innerₗ_apply_apply, real_inner_self_eq_norm_sq] at h1
      have hnn :
          0 ≤ ⟪x, ExteriorAlgebra.wedgeLeft u k (koszulDifferential (innerₗ V u) k x)⟫ := by
        rw [real_inner_comm, inner_wedgeLeft_eq_inner_koszulDifferential]
        exact real_inner_self_nonneg
      have hsum :
          ⟪x, ExteriorAlgebra.wedgeLeft u k (koszulDifferential (innerₗ V u) k x)⟫ +
          ⟪x, koszulDifferential (innerₗ V u) (k + 1)
            (ExteriorAlgebra.wedgeLeft u (k + 1) x)⟫ = ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
        rw [← inner_add_right, h1, real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [mul_pow]
      linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg u) (norm_nonneg x))

/-- **Gaffney–Stokes $L^2$-Orthogonality Theorem**: on an oriented boundaryless Riemannian
manifold with a `GaffneyExhaustion`, every $L^2$ coclosed `(k + 1)`-form $\varphi$
(`d* φ = 0`) is $L^2$-orthogonal to $d\eta$ for every smooth `k`-form $\eta$ with
$\eta, d\eta \in L^2$ (`\label{thm:br-glh-gaffney-ortho}`). -/
theorem gaffney_integral_inner_mextDeriv_eq_zero {m k l : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (G : GaffneyExhaustion I M)
    {η : SmoothForm I M ℝ k} {φ : SmoothForm I M ℝ (k + 1)}
    (hφ_coclosed : SmoothForm.codifferential o hkl φ = 0)
    (hη_l2 : Integrable (fun x ↦ alternatingFormInner (TangentSpace I x) k (η.1 x) (η.1 x))
      (riemannianVolume I M))
    (hdη_l2 : Integrable (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
      ((mextDerivₗ I k η).1 x) ((mextDerivₗ I k η).1 x)) (riemannianVolume I M))
    (hφ_l2 : Integrable (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
      (φ.1 x) (φ.1 x)) (riemannianVolume I M)) :
    ∫ x, alternatingFormInner (TangentSpace I x) (k + 1) ((mextDerivₗ I k η).1 x) (φ.1 x)
      ∂riemannianVolume I M = 0 := by
  have : LindelofSpace M := inferInstance
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    rw [show (∞ : ℕ∞ω) + 1 = (∞ : ℕ∞ω) by simp]
    infer_instance
  let f : M → ℝ := fun x ↦
    alternatingFormInner (TangentSpace I x) (k + 1) ((mextDerivₗ I k η).1 x) (φ.1 x)
  have hf_cont : Continuous f :=
    ((mextDerivₗ I k η).isSmoothForm.contMDiff_alternatingFormInner (n := ∞)
      φ.isSmoothForm).continuous
  have hf_bound (x : M) : |f x| ≤
      (alternatingFormInner (TangentSpace I x) (k + 1) ((mextDerivₗ I k η).1 x)
        ((mextDerivₗ I k η).1 x) +
      alternatingFormInner (TangentSpace I x) (k + 1) (φ.1 x) (φ.1 x)) / 2 := by
    let a := (alternatingFormEquiv (TangentSpace I x) (k + 1)).symm ((mextDerivₗ I k η).1 x)
    let b := (alternatingFormEquiv (TangentSpace I x) (k + 1)).symm (φ.1 x)
    have hcs : |⟪a, b⟫| ≤ ‖a‖ * ‖b‖ := abs_real_inner_le_norm a b
    have ham : ‖a‖ * ‖b‖ ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    simpa [f, a, b, alternatingFormInner_apply, real_inner_self_eq_norm_sq] using hcs.trans ham
  have hlim₁ : Tendsto (fun n ↦ ∫ x, G.cutoff n x * f x ∂riemannianVolume I M) atTop
      (𝓝 (∫ x, f x ∂riemannianVolume I M)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ (alternatingFormInner (TangentSpace I x) (k + 1) ((mextDerivₗ I k η).1 x)
          ((mextDerivₗ I k η).1 x) +
        alternatingFormInner (TangentSpace I x) (k + 1) (φ.1 x) (φ.1 x)) / 2)
      (fun n ↦ ((G.cutoff n).2.continuous.mul hf_cont).aestronglyMeasurable)
      ((hdη_l2.add hφ_l2).div_const 2)
      (fun n ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ by
        simpa [one_mul] using (G.tendsto_cutoff x).mul_const (f x))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (G.nonneg_cutoff n x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (G.le_one_cutoff n x)).trans (hf_bound x)
  have hbound_int (n : ℕ) :
      |∫ x, G.cutoff n x * f x ∂riemannianVolume I M| ≤
        |G.gradBound n| * ∫ x, (alternatingFormInner (TangentSpace I x) k (η.1 x) (η.1 x) +
          alternatingFormInner (TangentSpace I x) (k + 1) (φ.1 x) (φ.1 x)) / 2
          ∂riemannianVolume I M := by
    let α := SmoothForm.funSMulₗ (G.cutoff n) η
    have hα_cpt : α ∈ compactlySupportedForms I M k := by
      rw [mem_compactlySupportedForms]
      refine (G.hasCompactSupport_cutoff n).of_isClosed_subset (_root_.isClosed_tsupport _)
        (closure_mono fun x hx ↦ Function.mem_support.2 fun h0 ↦ hx ?_)
      ext v
      simp [α, SmoothForm.coe_funSMulₗ, h0]
      rfl
    have hstokes := SmoothForm.integralTopForm_inner_mextDeriv_eq_inner_codifferential
      o hkl α φ (.inl hα_cpt)
    rw [hφ_coclosed] at hstokes
    have hzero_top : integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
        ((mextDerivₗ I k α).1 x) (φ.1 x) • riemannianVolumeForm o x) = 0 := by
      rw [hstokes]
      simp only [ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, zero_smul]
      exact integralTopForm_zero o
    have hcont_α : Continuous (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
        ((mextDerivₗ I k α).1 x) (φ.1 x)) :=
      ((mextDerivₗ I k α).isSmoothForm.contMDiff_alternatingFormInner (n := ∞)
        φ.isSmoothForm).continuous
    have hcpt_α : HasCompactSupport (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
        ((mextDerivₗ I k α).1 x) (φ.1 x)) := by
      refine ((mem_compactlySupportedForms I).1
          (mextDerivₗ_mem_compactlySupportedForms I hα_cpt)).of_isClosed_subset
        isClosed_closure (closure_mono fun x hx ↦ ?_)
      intro h0
      have h0' :
          (mextDerivₗ I k α).1 x = (0 : TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) := h0
      exact hx (by dsimp only; rw [h0', map_zero, LinearMap.zero_apply])
    have hzero_vol : ∫ x, alternatingFormInner (TangentSpace I x) (k + 1)
        ((mextDerivₗ I k α).1 x) (φ.1 x) ∂riemannianVolume I M = 0 := by
      rw [← integralTopForm_smul_riemannianVolumeForm o hcont_α hcpt_α, hzero_top]
    let g : M → ℝ := fun x ↦
      alternatingFormInner (TangentSpace I x) (k + 1)
        (alternatingFormEquiv (TangentSpace I x) (k + 1)
          (ExteriorAlgebra.wedgeLeft (Manifold.mgradient I (G.cutoff n) x) k
            ((alternatingFormEquiv (TangentSpace I x) k).symm (η.1 x)))) (φ.1 x)
    have hsplit (x : M) : alternatingFormInner (TangentSpace I x) (k + 1)
        ((mextDerivₗ I k α).1 x) (φ.1 x) = g x + G.cutoff n x * f x := by
      have hleib : (mextDerivₗ I k α).1 x =
          alternatingFormEquiv (TangentSpace I x) (k + 1)
            (ExteriorAlgebra.wedgeLeft (Manifold.mgradient I (G.cutoff n) x) k
              ((alternatingFormEquiv (TangentSpace I x) k).symm (η.1 x))) +
            G.cutoff n x • (mextDerivₗ I k η).1 x := by
        have hdf : mvfderiv I (G.cutoff n) x =
            innerSL ℝ (Manifold.mgradient I (G.cutoff n) x) := by
          ext w; rw [innerSL_apply_apply, Manifold.inner_mgradient]
        ext v
        rw [SmoothForm.mextDerivₗ_funSMulₗ_apply, ContinuousAlternatingMap.add_apply,
          ContinuousAlternatingMap.smul_apply, smul_eq_mul,
          alternatingFormEquiv_wedgeLeft_apply, LinearEquiv.apply_symm_apply,
          RoughForm.wedge_def, RoughForm.wedgeWith_apply',
          ← ContinuousAlternatingMap.wedge_def, mextDeriv_ofFunction, hdf]
      rw [hleib, LinearMap.map_add₂, LinearMap.map_smul₂, smul_eq_mul]
    have hcont_χf : Continuous (fun x ↦ G.cutoff n x * f x) :=
      (G.cutoff n).2.continuous.mul hf_cont
    have hint_χf : Integrable (fun x ↦ G.cutoff n x * f x) (riemannianVolume I M) :=
      hcont_χf.integrable_of_hasCompactSupport ((G.hasCompactSupport_cutoff n).mul_right)
    have hint_g : Integrable g (riemannianVolume I M) := by
      have heq : g = fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
          ((mextDerivₗ I k α).1 x) (φ.1 x) - G.cutoff n x * f x := by
        funext x; linarith [hsplit x]
      rw [heq]
      exact (hcont_α.integrable_of_hasCompactSupport hcpt_α).sub hint_χf
    have hneg_eq : ∫ x, G.cutoff n x * f x ∂riemannianVolume I M =
        -(∫ x, g x ∂riemannianVolume I M) := by
      have hadd : (∫ x, g x ∂riemannianVolume I M) +
          (∫ x, G.cutoff n x * f x ∂riemannianVolume I M) = 0 := by
        rw [← integral_add hint_g hint_χf]
        simp_rw [← hsplit]
        exact hzero_vol
      linarith
    have hg_pt (x : M) : |g x| ≤ |G.gradBound n| *
        ((alternatingFormInner (TangentSpace I x) k (η.1 x) (η.1 x) +
          alternatingFormInner (TangentSpace I x) (k + 1) (φ.1 x) (φ.1 x)) / 2) := by
      let u := Manifold.mgradient I (G.cutoff n) x
      let a := (alternatingFormEquiv (TangentSpace I x) k).symm (η.1 x)
      let b := (alternatingFormEquiv (TangentSpace I x) (k + 1)).symm (φ.1 x)
      have hcs : |g x| ≤ ‖ExteriorAlgebra.wedgeLeft u k a‖ * ‖b‖ := by
        simpa [g, u, a, b, alternatingFormInner_apply] using
          abs_real_inner_le_norm (ExteriorAlgebra.wedgeLeft u k a) b
      have hw := norm_wedgeLeft_le u k a
      have hu : ‖u‖ ≤ |G.gradBound n| := (G.norm_mgradient_le n x).trans (le_abs_self _)
      have ham : ‖a‖ * ‖b‖ ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
      calc |g x| ≤ ‖ExteriorAlgebra.wedgeLeft u k a‖ * ‖b‖ := hcs
        _ ≤ (‖u‖ * ‖a‖) * ‖b‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg b)
        _ = ‖u‖ * (‖a‖ * ‖b‖) := mul_assoc _ _ _
        _ ≤ |G.gradBound n| * ((‖a‖ ^ 2 + ‖b‖ ^ 2) / 2) :=
            mul_le_mul hu ham (by positivity) (abs_nonneg _)
        _ = |G.gradBound n| * ((alternatingFormInner (TangentSpace I x) k (η.1 x) (η.1 x) +
            alternatingFormInner (TangentSpace I x) (k + 1) (φ.1 x) (φ.1 x)) / 2) := by
            simp [a, b, alternatingFormInner_apply]
    rw [hneg_eq, abs_neg]
    calc |∫ x, g x ∂riemannianVolume I M|
        ≤ ∫ x, |g x| ∂riemannianVolume I M := abs_integral_le_integral_abs
      _ ≤ ∫ x, |G.gradBound n| *
            ((alternatingFormInner (TangentSpace I x) k (η.1 x) (η.1 x) +
              alternatingFormInner (TangentSpace I x) (k + 1) (φ.1 x) (φ.1 x)) / 2)
            ∂riemannianVolume I M :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (((hη_l2.add hφ_l2).div_const 2).const_mul _) (ae_of_all _ hg_pt)
      _ = |G.gradBound n| * ∫ x, (alternatingFormInner (TangentSpace I x) k (η.1 x) (η.1 x) +
            alternatingFormInner (TangentSpace I x) (k + 1) (φ.1 x) (φ.1 x)) / 2
            ∂riemannianVolume I M := integral_const_mul _ _
  have hlim₂ :
      Tendsto (fun n ↦ ∫ x, G.cutoff n x * f x ∂riemannianVolume I M) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun n ↦ |G.gradBound n| *
        ∫ x, (alternatingFormInner (TangentSpace I x) k (η.1 x) (η.1 x) +
          alternatingFormInner (TangentSpace I x) (k + 1) (φ.1 x) (φ.1 x)) / 2
          ∂riemannianVolume I M) atTop (𝓝 0) := by
      simpa [abs_zero, zero_mul] using (G.tendsto_gradBound.abs).mul_const _
    exact squeeze_zero_norm hbound_int hrhs
  exact tendsto_nhds_unique hlim₁ hlim₂

/-- **Gaffney–Borel $L^2$-Harmonic Injectivity Theorem**: on an oriented boundaryless Riemannian
manifold with a `GaffneyExhaustion`, a coclosed $L^2$ smooth `(k + 1)`-form $\varphi$ that is
the exterior derivative of an $L^2$ smooth `k`-form $\eta$ vanishes identically
(`\label{thm:br-glh-gaffney-inj}`). -/
theorem eq_zero_of_codifferential_eq_zero_of_eq_mextDeriv_l2 {m k l : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (G : GaffneyExhaustion I M)
    {η : SmoothForm I M ℝ k} {φ : SmoothForm I M ℝ (k + 1)}
    (hφ_coclosed : SmoothForm.codifferential o hkl φ = 0)
    (hφ_exact : mextDerivₗ I k η = φ)
    (hη_l2 : Integrable (fun x ↦ alternatingFormInner (TangentSpace I x) k (η.1 x) (η.1 x))
      (riemannianVolume I M))
    (hφ_l2 : Integrable (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
      (φ.1 x) (φ.1 x)) (riemannianVolume I M)) :
    φ = 0 := by
  have : LindelofSpace M := inferInstance
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    rw [show (∞ : ℕ∞ω) + 1 = (∞ : ℕ∞ω) by simp]
    infer_instance
  have hint := gaffney_integral_inner_mextDeriv_eq_zero o hkl G hφ_coclosed hη_l2
    (hφ_exact ▸ hφ_l2) hφ_l2
  rw [hφ_exact] at hint
  have hcont :
      Continuous (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1) (φ.1 x) (φ.1 x)) :=
    (φ.isSmoothForm.contMDiff_alternatingFormInner (n := ∞) φ.isSmoothForm).continuous
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ alternatingFormInner_self_nonneg (φ.1 x))
    hφ_l2).1 hint
  have hzero := (hcont.ae_eq_iff_eq (riemannianVolume I M) continuous_zero).1 hae
  ext x v
  have hx := alternatingFormInner_self_eq_zero.1 (congrFun hzero x)
  rw [hx]; rfl

end GaffneyOrthogonality

/-! ### 2. Hilbert-Space $L^2$ Hodge Decomposition and Closed-Range Criterion -/

section HilbertL2Hodge

/-- A closed two-step Hilbert cochain complex $H_0 \xrightarrow{d_0} H_1 \xrightarrow{d_1} H_2$
(`\label{def:br-glh-l2hodge}`). -/
structure ClosedL2Step (H₀ H₁ H₂ : Type*)
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] where
  /-- Incoming differential $d_{q-1} : H_0 \to H_1$. -/
  dPrev : H₀ →L[ℝ] H₁
  /-- Outgoing differential $d_q : H_1 \to H_2$. -/
  dCurr : H₁ →L[ℝ] H₂
  /-- Cochain condition $d_q \circ d_{q-1} = 0$. -/
  comp_zero : dCurr.comp dPrev = 0

variable {H₀ H₁ H₂ : Type*}
  [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Closed $L^2$ cocycles $Z^q_{(2)} = \ker d_q$ (`\label{def:br-glh-l2hodge}`). -/
def l2Cocycles (S : ClosedL2Step H₀ H₁ H₂) : Submodule ℝ H₁ :=
  LinearMap.ker S.dCurr.toLinearMap

/-- $L^2$ coboundaries $B^q_{(2)} = \mathrm{im}\, d_{q-1}$ (`\label{def:br-glh-l2hodge}`). -/
def l2Coboundaries (S : ClosedL2Step H₀ H₁ H₂) : Submodule ℝ H₁ :=
  LinearMap.range S.dPrev.toLinearMap

/-- Closure $\overline{B}^q_{(2)}$ of $L^2$ coboundaries (`\label{def:br-glh-l2hodge}`). -/
def l2ClosedCoboundaries (S : ClosedL2Step H₀ H₁ H₂) : Submodule ℝ H₁ :=
  (l2Coboundaries S).topologicalClosure

/-- $L^2$ harmonic space $\mathcal{H}^q_{(2)} = \ker d_q \cap (\mathrm{im}\, d_{q-1})^\perp$
(`\label{def:br-glh-l2hodge}`). -/
def l2Harmonic (S : ClosedL2Step H₀ H₁ H₂) : Submodule ℝ H₁ :=
  l2Cocycles S ⊓ (l2Coboundaries S)ᗮ

/-- Unreduced $L^2$ cohomology $H^q_{(2)} = Z^q_{(2)} / B^q_{(2)}$
(`\label{def:br-glh-l2hodge}`). -/
abbrev l2Cohomology (S : ClosedL2Step H₀ H₁ H₂) : Type _ :=
  l2Cocycles S ⧸ (l2Coboundaries S).comap (l2Cocycles S).subtype

/-- Reduced $L^2$ cohomology $\overline{H}^q_{(2)} = Z^q_{(2)} / \overline{B}^q_{(2)}$
(`\label{def:br-glh-l2hodge}`). -/
abbrev l2ReducedCohomology (S : ClosedL2Step H₀ H₁ H₂) : Type _ :=
  l2Cocycles S ⧸ (l2ClosedCoboundaries S).comap (l2Cocycles S).subtype

/-- Every $L^2$ harmonic element is an $L^2$ cocycle (`\label{def:br-glh-l2hodge}`). -/
theorem l2Harmonic_le_l2Cocycles (S : ClosedL2Step H₀ H₁ H₂) :
    l2Harmonic S ≤ l2Cocycles S :=
  inf_le_left

/-- Membership characterization for `l2Cocycles S` (`\label{def:br-glh-l2hodge}`). -/
@[simp]
theorem mem_l2Cocycles {S : ClosedL2Step H₀ H₁ H₂} {x : H₁} :
    x ∈ l2Cocycles S ↔ S.dCurr x = 0 :=
  Iff.rfl

/-- Membership characterization for `l2Harmonic S` (`\label{def:br-glh-l2hodge}`). -/
@[simp]
theorem mem_l2Harmonic {S : ClosedL2Step H₀ H₁ H₂} {x : H₁} :
    x ∈ l2Harmonic S ↔ x ∈ l2Cocycles S ∧ x ∈ (l2Coboundaries S)ᗮ :=
  Iff.rfl

private theorem l2Harmonic_le_orthogonal (S : ClosedL2Step H₀ H₁ H₂) :
    l2Harmonic S ≤ (l2Coboundaries S)ᗮ :=
  inf_le_right

private theorem mem_orthogonal_l2ClosedCoboundaries {S : ClosedL2Step H₀ H₁ H₂} {v : H₁}
    (hv : v ∈ (l2Coboundaries S)ᗮ) : v ∈ (l2ClosedCoboundaries S)ᗮ := by
  have hle : l2ClosedCoboundaries S ≤ ((l2Coboundaries S)ᗮ)ᗮ :=
    Submodule.topologicalClosure_minimal _ (l2Coboundaries S).le_orthogonal_orthogonal
      (l2Coboundaries S)ᗮ.isClosed_orthogonal
  exact fun y hy ↦ (real_inner_comm _ _).trans (hle hy v hv)

private theorem l2Coboundaries_le_l2Cocycles (S : ClosedL2Step H₀ H₁ H₂) :
    l2Coboundaries S ≤ l2Cocycles S := by
  rintro _ ⟨x, rfl⟩
  change S.dCurr (S.dPrev x) = 0
  simpa using DFunLike.congr_fun S.comp_zero x

private theorem isClosed_l2Cocycles (S : ClosedL2Step H₀ H₁ H₂) :
    IsClosed (l2Cocycles S : Set H₁) :=
  isClosed_singleton.preimage S.dCurr.continuous

private theorem l2ClosedCoboundaries_le_l2Cocycles (S : ClosedL2Step H₀ H₁ H₂) :
    l2ClosedCoboundaries S ≤ l2Cocycles S :=
  Submodule.topologicalClosure_minimal _ (l2Coboundaries_le_l2Cocycles S) (isClosed_l2Cocycles S)

/-- **Orthogonal $L^2$ Hodge Decomposition**: every $L^2$ cocycle $z \in Z^q_{(2)}$ decomposes
uniquely as $z = h + b$ with $h \in \mathcal{H}^q_{(2)}$ harmonic and $b \in \overline{B}^q_{(2)}$
(`\label{thm:br-glh-l2hodge}`). -/
theorem l2Hodge_orthogonal_decomp (S : ClosedL2Step H₀ H₁ H₂) (z : l2Cocycles S) :
    ∃! p : l2Harmonic S × l2ClosedCoboundaries S,
      (z : H₁) = p.1.1 + p.2.1 := by
  have : CompleteSpace (l2ClosedCoboundaries S) :=
    (l2Coboundaries S).isClosed_topologicalClosure.completeSpace_coe
  have : (l2ClosedCoboundaries S).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  let b : l2ClosedCoboundaries S := (l2ClosedCoboundaries S).orthogonalProjectionOnto z.1
  let h : H₁ := z.1 - b.1
  have hb_coc : b.1 ∈ l2Cocycles S := l2ClosedCoboundaries_le_l2Cocycles S b.2
  have hh_orth : h ∈ (l2ClosedCoboundaries S)ᗮ :=
    (l2ClosedCoboundaries S).sub_starProjection_mem_orthogonal z.1
  have hh_harm : h ∈ l2Harmonic S :=
    ⟨sub_mem z.2 hb_coc, Submodule.orthogonal_le (Submodule.le_topologicalClosure _) hh_orth⟩
  refine ⟨(⟨h, hh_harm⟩, b), by simp [h], ?_⟩
  rintro ⟨⟨h', hh'⟩, ⟨b', hb'⟩⟩ heq
  have hdiff : h' - h = b.1 - b' := by
    have : h' + b' = h + b.1 := by rw [← heq]; simp [h]
    exact sub_eq_sub_iff_add_eq_add.2 (by rw [this, add_comm])
  have hmem_orth : h' - h ∈ (l2ClosedCoboundaries S)ᗮ :=
    sub_mem (mem_orthogonal_l2ClosedCoboundaries (l2Harmonic_le_orthogonal S hh')) hh_orth
  have hmem_cl : h' - h ∈ l2ClosedCoboundaries S := hdiff ▸ sub_mem b.2 hb'
  have hzero : h' - h = 0 := inner_self_eq_zero.mp (hmem_orth (h' - h) hmem_cl)
  have hh_eq : h' = h := sub_eq_zero.mp hzero
  have hb_eq : b' = b.1 := by
    rw [hh_eq, sub_self] at hdiff
    exact (sub_eq_zero.mp hdiff.symm).symm
  exact Prod.ext (Subtype.ext hh_eq) (Subtype.ext hb_eq)

/-- Canonical map $\mathcal{H}^q_{(2)} \to \overline{H}^q_{(2)}$ (`\label{thm:br-glh-l2hodge}`). -/
def l2HarmonicToReduced (S : ClosedL2Step H₀ H₁ H₂) :
    l2Harmonic S →ₗ[ℝ] l2ReducedCohomology S :=
  (Submodule.mkQ _).comp (Submodule.inclusion (l2Harmonic_le_l2Cocycles S))

/-- **Reduced $L^2$ Hodge Isomorphism**: $\mathcal{H}^q_{(2)} \xrightarrow{\sim}
\overline{H}^q_{(2)}$ (`\label{thm:br-glh-l2hodge}`). -/
def l2HodgeReducedEquiv (S : ClosedL2Step H₀ H₁ H₂) :
    l2Harmonic S ≃ₗ[ℝ] l2ReducedCohomology S :=
  LinearEquiv.ofBijective (l2HarmonicToReduced S)
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro h hh
      rw [LinearMap.mem_ker, l2HarmonicToReduced, LinearMap.comp_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hh
      have horth : (h : H₁) ∈ (l2ClosedCoboundaries S)ᗮ :=
        mem_orthogonal_l2ClosedCoboundaries (l2Harmonic_le_orthogonal S h.2)
      exact Subtype.ext (inner_self_eq_zero.mp (horth h.1 hh)),
     by
      intro c
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨⟨h, b⟩, hzb, _⟩ := l2Hodge_orthogonal_decomp S z
      refine ⟨h, ?_⟩
      change Submodule.Quotient.mk ⟨h.1, l2Harmonic_le_l2Cocycles S h.2⟩ =
        Submodule.Quotient.mk z
      rw [Submodule.Quotient.eq, Submodule.mem_comap]
      change h.1 - z.1 ∈ l2ClosedCoboundaries S
      have hsub : h.1 - z.1 = -b.1 := by rw [hzb]; abel
      rw [hsub]
      exact neg_mem b.2⟩

/-- **Injectivity of $L^2$ Harmonic Forms into Unreduced $L^2$ Cohomology**
(`\label{thm:br-glh-l2hodge}`). -/
theorem l2Hodge_harmonic_to_cohomology_injective (S : ClosedL2Step H₀ H₁ H₂) :
    Function.Injective
      ((Submodule.mkQ ((l2Coboundaries S).comap (l2Cocycles S).subtype)).comp
        (Submodule.inclusion (l2Harmonic_le_l2Cocycles S))) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro h hh
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hh
  exact Subtype.ext (inner_self_eq_zero.mp (l2Harmonic_le_orthogonal S h.2 h.1 hh))

/-- A spectral gap `c * ‖x‖ ≤ ‖d_{q-1} x‖` on `(ker d_{q-1})ᗮ` forces `l2Coboundaries S`
to be closed (`\label{thm:br-glh-l2hodge-gap}`). -/
theorem isClosed_l2Coboundaries_of_spectral_gap (S : ClosedL2Step H₀ H₁ H₂)
    {c : ℝ} (hc : 0 < c)
    (hgap : ∀ x ∈ (LinearMap.ker S.dPrev.toLinearMap)ᗮ, c * ‖x‖ ≤ ‖S.dPrev x‖) :
    IsClosed (l2Coboundaries S : Set H₁) := by
  have hker_cl : IsClosed (LinearMap.ker S.dPrev.toLinearMap : Set H₀) :=
    isClosed_singleton.preimage S.dPrev.continuous
  have : CompleteSpace (LinearMap.ker S.dPrev.toLinearMap) := hker_cl.completeSpace_coe
  have : (LinearMap.ker S.dPrev.toLinearMap).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  let K : Submodule ℝ H₀ := LinearMap.ker S.dPrev.toLinearMap
  have hrange_eq : (l2Coboundaries S : Set H₁) = Set.range (fun x : Kᗮ ↦ S.dPrev x.1) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      let x₀ := K.orthogonalProjectionOnto x
      refine ⟨⟨x - x₀.1, K.sub_starProjection_mem_orthogonal x⟩, ?_⟩
      change S.dPrev (x - x₀.1) = S.dPrev x
      rw [map_sub, show S.dPrev x₀.1 = 0 from x₀.2, sub_zero]
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, rfl⟩
  rw [hrange_eq]
  have hlip : AntilipschitzWith (Real.toNNReal c⁻¹) (fun x : Kᗮ ↦ S.dPrev x.1) := by
    refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc.le), dist_eq_norm, dist_eq_norm, ← map_sub]
    have hsub := hgap (x.1 - y.1) (sub_mem x.2 y.2)
    have := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hc.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at this
  have : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  exact hlip.isClosed_range (S.dPrev.uniformContinuous.comp uniformContinuous_subtype_val)

/-- **Unreduced $L^2$ Hodge Isomorphism under Spectral Gap**: when $d_{q-1}$ satisfies a spectral
gap on $(\ker d_{q-1})^\perp$, every unreduced $L^2$ cohomology class in $H^q_{(2)}$ has a unique
$L^2$ harmonic representative (`\label{thm:br-glh-l2hodge-gap}`). -/
def l2HodgeUnreducedEquiv (S : ClosedL2Step H₀ H₁ H₂)
    {c : ℝ} (hc : 0 < c)
    (hgap : ∀ x ∈ (LinearMap.ker S.dPrev.toLinearMap)ᗮ, c * ‖x‖ ≤ ‖S.dPrev x‖) :
    l2Harmonic S ≃ₗ[ℝ] l2Cohomology S := by
  have hcl : l2ClosedCoboundaries S = l2Coboundaries S :=
    SetLike.coe_injective (isClosed_l2Coboundaries_of_spectral_gap S hc hgap).closure_eq
  exact (l2HodgeReducedEquiv S).trans (Submodule.quotEquivOfEq _ _ (by rw [hcl]))

end HilbertL2Hodge

/-! ### 3. Non-$L^2$ Sharpness Counterexample on `ℝ` -/

section Sharpness

/-- **Non-$L^2$ Sharpness Counterexample on `ℝ`**: the constant unit-norm translation-invariant
$1$-form `realLineCoordForm` (`dx`) on the infinite-volume line `ℝ` is nonzero and closed, yet
exact (`dx = d(id)`), demonstrating that finite-volume / $L^2$ integrability in
`eq_zero_of_codifferential_eq_zero_of_eq_mextDeriv_l2` cannot be dropped
(`\label{prop:br-glh-sharpness}`). -/
theorem sharpness_nonL2_harmonic_exact_realLine :
    SmoothForm.realLineCoordForm ≠ 0 ∧
      mextDerivₗ 𝓘(ℝ, ℝ) 1 SmoothForm.realLineCoordForm = 0 ∧
      SmoothForm.realLineCoordForm ∈ exactForms 𝓘(ℝ, ℝ) ℝ 1 ∧
      (∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂volume) = ⊤ := by
  refine ⟨fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by
    have h := congrArg
      (fun φ : SmoothForm 𝓘(ℝ) ℝ ℝ 1 ↦
        φ.1 (0 : ℝ) (fun _ ↦ (1 : TangentSpace 𝓘(ℝ) (0 : ℝ)))) h0
    rw [SmoothForm.realLineCoordForm_apply] at h
    exact h),
    (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).1
      (mem_closedForms_of_finrank_le 𝓘(ℝ, ℝ) (by simp) _),
    ?_, by simp⟩
  rw [exactForms_succ, LinearMap.mem_range]
  refine ⟨⟨RoughForm.ofFunction 𝓘(ℝ, ℝ) id,
    (isSmoothForm_ofFunction_iff.mpr contMDiff_id).mem_smoothBundleForms⟩, ?_⟩
  ext x v
  rw [mextDerivₗ_apply, mextDeriv_ofFunction, SmoothForm.realLineCoordForm_apply]
  simp [ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  rfl

end Sharpness

end PaperLib.Algebra.KTheory.BorelRegulator.GaffneyL2Hodge

end
