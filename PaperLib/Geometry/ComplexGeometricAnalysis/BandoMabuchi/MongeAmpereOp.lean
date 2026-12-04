/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.HolderAlgebra
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.HolderSpaces
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.KahlerChartOp
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.KahlerIntegration
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.RicciPotential
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.TopFormRatio

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame

/-!
# Nonlinear Monge–Ampère and Bifurcation Operators on `C^{2,α}(M) → C^{0,α}(M)`

This file builds the smooth (`ContDiff ℝ ∞`) Banach-space operators governing Aubin's continuity
path and Bando–Mabuchi's `t = 1` bifurcation without ever taking logarithms in Banach spaces:

1. **Chart-invariant squared volume-ratio operator `volRatioSqOp`**: for any Kähler form `σ` and
   `u ∈ ManifoldC2Alpha A α`, `volRatioSqOp σ hσ A hα1 u := (det G_σ)⁻¹ * det (G_σ + δG_u)`
   is chart-invariant, `ContDiff ℝ ∞`, equals `(volumeRatioFun σ (σ + i∂∂̄ φ))²` on smooth
   Kähler potentials, and has exact Jacobi Fréchet derivative `volRatioSqOp(φ) * Δ_{σ_φ}`.
2. **Polynomial quotient `volRatioSqQuot`**: satisfies
   `volRatioSqOp (s • w) = 1 + s • volRatioSqQuot s w`, `volRatioSqQuot 0 w = Δ_σ w`, and is
   `ContDiff ℝ ∞` on `ℝ × ManifoldC2Alpha A α`.
3. **Continuity and bifurcation operators `contOp` and `bifurcOp`**: formulated via
   `NormedSpace.exp` and `expDiv`, both `ContDiff ℝ ∞`, with explicit `HasStrictFDerivAt`
   matching the linearized operators in `EllipticInvert` and `EigenOneSpace`.
-/

@[expose] public section
noncomputable section

open Bundle Filter Metric Set Topology
open scoped ContDiff Manifold Matrix NNReal RealInnerProductSpace TauCeti.ComplexManifold

namespace TauCeti
namespace BandoMabuchi

/-! ### Part 1: Chart-Invariant Squared Volume-Ratio Operator `volRatioSqOp` and `volRatioSqQuot` -/

section VolRatioSq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Evaluation of a bilinear operator `E →L[ℝ] E →L[ℝ] ℝ` at a pair of vectors `(v, w)` as a
continuous linear functional. -/
def evalBilinCLM (v w : E) : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)

omit [FiniteDimensional ℂ E] in
@[simp]
theorem evalBilinCLM_apply (v w : E) (L : E →L[ℝ] E →L[ℝ] ℝ) :
    evalBilinCLM v w L = L v w := rfl

/-- The `(a, c)`-entry of the chartwise Levi-form perturbation
`δG_u(i, a, c)(y) = (1/2) (D²(u ∘ e_i⁻¹) y (b a) (b c) + D²(u ∘ e_i⁻¹) y (I • b a) (I • b c))`
as a continuous linear map `ManifoldC2Alpha A α →L[ℝ] HolderSpace α (A.innerClosedBall i) ℝ`. -/
def chartLeviEntryCLM (A : PrecompactAtlas E M) (α : ℝ≥0) (i : Fin A.N)
    (a c : Fin (Module.finrank ℝ E)) :
    ManifoldC2Alpha A α →L[ℝ] HolderSpace α ↥(A.innerClosedBall i) ℝ :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let b := Module.finBasis ℝ E
  (2⁻¹ : ℝ) •
    ((HolderSpace.compLeftL (α := α) (evalBilinCLM (b a) (b c))).comp
        (ManifoldC2Alpha.chartSecondFDerivCLM A α i) +
     (HolderSpace.compLeftL (α := α) (evalBilinCLM (Complex.I • b a) (Complex.I • b c))).comp
        (ManifoldC2Alpha.chartSecondFDerivCLM A α i))

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem chartLeviEntryCLM_apply (A : PrecompactAtlas E M) (α : ℝ≥0) (i : Fin A.N)
    (a c : Fin (Module.finrank ℝ E)) (u : ManifoldC2Alpha A α)
    (y : ↥(A.innerClosedBall i)) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let b := Module.finBasis ℝ E
    chartLeviEntryCLM A α i a c u y =
      (2⁻¹ : ℝ) * (u.chartSecondFDeriv i y (b a) (b c) +
        u.chartSecondFDeriv i y (Complex.I • b a) (Complex.I • b c)) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  simp only [chartLeviEntryCLM, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, HolderSpace.smul_apply, HolderSpace.add_apply,
    HolderSpace.compLeftL_apply, ManifoldC2Alpha.chartSecondFDerivCLM_apply,
    evalBilinCLM_apply, smul_eq_mul]

omit [FiniteDimensional ℂ E] in
/-- The real second derivative of a `ℂ`-holomorphic map satisfies
`D²Φ(v, w) + D²Φ(I•v, I•w) = 0`. -/
private theorem fderiv_fderiv_holomorphic_add_I {Φ : E → E} {y : E}
    (hΦ : ContDiffAt ℂ 2 Φ y) (v w : E) :
    fderiv ℝ (fderiv ℝ Φ) y v w + fderiv ℝ (fderiv ℝ Φ) y (Complex.I • v) (Complex.I • w) = 0 := by
  have hfc_at : ContDiffAt ℂ 1 (fderiv ℂ Φ) y := by
    obtain ⟨u, hu, hΦu⟩ := hΦ.contDiffOn (m := 2) le_rfl (by simp)
    obtain ⟨U, hUu, hU_open, hyU⟩ := _root_.mem_nhds_iff.1 hu
    have h1 : ContDiffOn ℂ 1 (fderiv ℂ Φ) U := (hΦu.mono hUu).fderiv_of_isOpen hU_open (by norm_num)
    exact h1.contDiffAt (hU_open.mem_nhds hyU)
  have hfc_diff : DifferentiableAt ℂ (fderiv ℂ Φ) y := hfc_at.differentiableAt one_ne_zero
  have hev : fderiv ℝ Φ =ᶠ[𝓝 y] fun z ↦ (fderiv ℂ Φ z).restrictScalars ℝ := by
    obtain ⟨u, hu, hΦu⟩ := hΦ.contDiffOn (m := 1) (by norm_num) (by simp)
    obtain ⟨U, hUu, hU_open, hyU⟩ := _root_.mem_nhds_iff.1 hu
    have hΦU := hΦu.mono hUu
    filter_upwards [hU_open.mem_nhds hyU] with z hz
    exact ((hΦU.contDiffAt (hU_open.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
      |>.restrictScalars ℝ |>.fderiv
  let R : (E →L[ℂ] E) →L[ℝ] (E →L[ℝ] E) :=
    LinearMap.mkContinuous
      { toFun := fun L ↦ L.restrictScalars ℝ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun L ↦ by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun x ↦ L.le_opNorm x
  have hfd_R : HasFDerivAt (fun z ↦ (fderiv ℂ Φ z).restrictScalars ℝ)
      (R.comp ((fderiv ℂ (fderiv ℂ Φ) y).restrictScalars ℝ)) y :=
    R.hasFDerivAt.comp y (hfc_diff.hasFDerivAt.restrictScalars ℝ)
  have hfd_eq : fderiv ℝ (fderiv ℝ Φ) y =
      R.comp ((fderiv ℂ (fderiv ℂ Φ) y).restrictScalars ℝ) := by
    rw [hev.fderiv_eq, hfd_R.fderiv]
  rw [hfd_eq]
  change (fderiv ℂ (fderiv ℂ Φ) y v) w +
      (fderiv ℂ (fderiv ℂ Φ) y (Complex.I • v)) (Complex.I • w) = 0
  simp only [map_smul, smul_apply]
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel]

omit [FiniteDimensional ℂ E] in
/-- Second-order chain rule in `E`: for `f` `C^2` at `Φ y` and `Φ` `C^2` at `y`,
`D²(f ∘ Φ)(y)(v, w) = D²f(Φ y)(DΦ y v, DΦ y w) + Df(Φ y)(D²Φ y v w)`. -/
private theorem fderiv_fderiv_comp_nhds {f : E → ℝ} {Φ : E → E} {y : E}
    (hf : ContDiffAt ℝ 2 f (Φ y)) (hΦ : ContDiffAt ℝ 2 Φ y) (v w : E) :
    fderiv ℝ (fderiv ℝ (f ∘ Φ)) y v w =
      fderiv ℝ (fderiv ℝ f) (Φ y) (fderiv ℝ Φ y v) (fderiv ℝ Φ y w) +
      fderiv ℝ f (Φ y) (fderiv ℝ (fderiv ℝ Φ) y v w) := by
  obtain ⟨u, hu, hΦu⟩ := hΦ.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨U, hUu, hU_open, hyU⟩ := _root_.mem_nhds_iff.1 hu
  have hΦU := hΦu.mono hUu
  obtain ⟨v₀, hv₀, hfv₀⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨V, hVv, hV_open, hΦyV⟩ := _root_.mem_nhds_iff.1 hv₀
  have hfV := hfv₀.mono hVv
  have hΦ_fdiff : DifferentiableAt ℝ (fderiv ℝ Φ) y :=
    ((hΦU.fderiv_of_isOpen hU_open (by norm_num)).contDiffAt
      (hU_open.mem_nhds hyU)).differentiableAt one_ne_zero
  have hf_fdiff : DifferentiableAt ℝ (fderiv ℝ f) (Φ y) :=
    ((hfV.fderiv_of_isOpen hV_open (by norm_num)).contDiffAt
      (hV_open.mem_nhds hΦyV)).differentiableAt one_ne_zero
  have hev : fderiv ℝ (f ∘ Φ) =ᶠ[𝓝 y] fun z ↦ (fderiv ℝ f (Φ z)).comp (fderiv ℝ Φ z) := by
    have hmem : ∀ᶠ z in 𝓝 y, z ∈ U ∧ Φ z ∈ V :=
      Filter.inter_mem (hU_open.mem_nhds hyU)
        (hΦ.continuousAt.preimage_mem_nhds (hV_open.mem_nhds hΦyV))
    filter_upwards [hmem] with z ⟨hzU, hΦzV⟩
    have h1 := ((hfV.contDiffAt (hV_open.mem_nhds hΦzV)).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((hΦU.contDiffAt (hU_open.mem_nhds hzU)).differentiableAt (by simp)).hasFDerivAt
    exact (h1.comp z h2).fderiv
  have hcomp_fd : HasFDerivAt (fun z ↦ (fderiv ℝ f (Φ z)).comp (fderiv ℝ Φ z))
      (((ContinuousLinearMap.compL ℝ E E ℝ) (fderiv ℝ f (Φ y))).comp (fderiv ℝ (fderiv ℝ Φ) y) +
        ((ContinuousLinearMap.compL ℝ E E ℝ).flip (fderiv ℝ Φ y)).comp
          ((fderiv ℝ (fderiv ℝ f) (Φ y)).comp (fderiv ℝ Φ y))) y :=
    (hf_fdiff.hasFDerivAt.comp y (hΦ.differentiableAt (by simp)).hasFDerivAt).clm_comp
      hΦ_fdiff.hasFDerivAt
  rw [hev.fderiv_eq, hcomp_fd.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply]
  abel

/-- Holomorphic transition invariance of the Levi form of any `C^{2,α}` function `u`:
`δG_u^{(i)}(y) = Jᵀ * δG_u^{(j)}(z) * J` where `J` is the Jacobian matrix of `e_j ∘ e_i⁻¹`. -/
private theorem chartLeviEntry_transition (A : PrecompactAtlas E M) (α : ℝ≥0)
    (u : ManifoldC2Alpha A α) (i j : Fin A.N)
    (y : ↥(A.innerClosedBall i)) (z : ↥(A.innerClosedBall j))
    (hyz : (A.chart i).symm y = (A.chart j).symm z) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let b := Module.finBasis ℝ E
    let Φ : E → E := A.chart j ∘ (A.chart i).symm
    let Jm : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
      Matrix.of fun a c ↦ b.repr (fderiv ℝ Φ y (b c)) a
    Matrix.of (fun a c ↦ chartLeviEntryCLM A α i a c u y) =
      Jmᵀ * Matrix.of (fun a c ↦ chartLeviEntryCLM A α j a c u z) * Jm := by
  intro _ b Φ Jm
  have hy_tgt : (y : E) ∈ (A.chart i).target := A.innerClosedBall_subset_target i y.2
  have hz_tgt : (z : E) ∈ (A.chart j).target := A.innerClosedBall_subset_target j z.2
  have hx_src_j : (A.chart i).symm y ∈ (A.chart j).source := by
    rw [hyz]; exact (A.chart j).map_target hz_tgt
  have hΦy : Φ y = z := by
    change A.chart j ((A.chart i).symm y) = z
    rw [hyz, (A.chart j).right_inv hz_tgt]
  have hopen : IsOpen ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.chart j).source) :=
    (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) (A.pt i)).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) (A.pt i))
      (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (A.pt j))
  have hΦ_hol : ContDiffAt ℂ 2 Φ y := by
    have hcm : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ Φ
        ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.chart j).source) :=
      (contMDiffOn_extChartAt (I := 𝓘(ℂ, E)) (x := A.pt j)).comp
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E)) (A.pt i)).mono Set.inter_subset_left)
        (fun w hw ↦ by simpa only [extChartAt_source] using hw.2)
    exact ((contMDiffOn_iff_contDiffOn.mp hcm).contDiffAt
      (hopen.mem_nhds ⟨hy_tgt, hx_src_j⟩)).of_le (by simp)
  have hΦ_real : ContDiffAt ℝ 2 Φ y := hΦ_hol.restrict_scalars ℝ
  have hf_at : ContDiffAt ℝ 2 (u ∘ (A.chart j).symm) (Φ y) := by
    rw [hΦy]
    exact (u.contDiffOn_chart j).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) _).mem_nhds hz_tgt)
  have hev_u : (u ∘ (A.chart i).symm) =ᶠ[𝓝 (y : E)] (u ∘ (A.chart j).symm) ∘ Φ := by
    filter_upwards [hopen.mem_nhds ⟨hy_tgt, hx_src_j⟩] with w ⟨_, hwj⟩
    simp only [Function.comp_apply, Φ]
    rw [(A.chart j).left_inv hwj]
  have h1_ev : fderiv ℝ (u ∘ (A.chart i).symm) =ᶠ[𝓝 (y : E)]
      fderiv ℝ ((u ∘ (A.chart j).symm) ∘ Φ) := by
    filter_upwards [eventually_eventually_nhds.mpr hev_u] with w hw
    exact Filter.EventuallyEq.fderiv_eq hw
  have h2_eq : fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) y =
      fderiv ℝ (fderiv ℝ ((u ∘ (A.chart j).symm) ∘ Φ)) y :=
    Filter.EventuallyEq.fderiv_eq h1_ev
  have hDΦ_I (v : E) : fderiv ℝ Φ y (Complex.I • v) = Complex.I • fderiv ℝ Φ y v := by
    have h1 := ((hΦ_hol.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).fderiv
    rw [h1, ContinuousLinearMap.coe_restrictScalars', map_smul]
  ext a c
  rw [Matrix.of_apply, chartLeviEntryCLM_apply, u.chartSecondFDeriv_apply i y, h2_eq]
  rw [fderiv_fderiv_comp_nhds hf_at hΦ_real (b a) (b c),
    fderiv_fderiv_comp_nhds hf_at hΦ_real (Complex.I • b a) (Complex.I • b c),
    hDΦ_I (b a), hDΦ_I (b c)]
  have hcancel :
      fderiv ℝ (u ∘ (A.chart j).symm) (Φ y) (fderiv ℝ (fderiv ℝ Φ) y (b a) (b c)) +
      fderiv ℝ (u ∘ (A.chart j).symm) (Φ y)
        (fderiv ℝ (fderiv ℝ Φ) y (Complex.I • b a) (Complex.I • b c)) = 0 := by
    rw [← map_add, fderiv_fderiv_holomorphic_add_I hΦ_hol (b a) (b c), map_zero]
  have hadd_eq :
      fderiv ℝ (fderiv ℝ (u ∘ (A.chart j).symm)) (Φ y) (fderiv ℝ Φ y (b a)) (fderiv ℝ Φ y (b c)) +
        fderiv ℝ (u ∘ (A.chart j).symm) (Φ y) (fderiv ℝ (fderiv ℝ Φ) y (b a) (b c)) +
      (fderiv ℝ (fderiv ℝ (u ∘ (A.chart j).symm)) (Φ y)
          (Complex.I • fderiv ℝ Φ y (b a)) (Complex.I • fderiv ℝ Φ y (b c)) +
        fderiv ℝ (u ∘ (A.chart j).symm) (Φ y)
          (fderiv ℝ (fderiv ℝ Φ) y (Complex.I • b a) (Complex.I • b c))) =
      fderiv ℝ (fderiv ℝ (u ∘ (A.chart j).symm)) z (fderiv ℝ Φ y (b a)) (fderiv ℝ Φ y (b c)) +
      fderiv ℝ (fderiv ℝ (u ∘ (A.chart j).symm)) z
        (Complex.I • fderiv ℝ Φ y (b a)) (Complex.I • fderiv ℝ Φ y (b c)) := by
    rw [hΦy] at hcancel ⊢
    linarith
  rw [hadd_eq]
  have hexp (k : Fin (Module.finrank ℝ E)) :
      fderiv ℝ Φ y (b k) = ∑ r : Fin (Module.finrank ℝ E), Jm r k • b r :=
    (b.sum_repr (fderiv ℝ Φ y (b k))).symm
  have hexpI (k : Fin (Module.finrank ℝ E)) :
      Complex.I • fderiv ℝ Φ y (b k) =
        ∑ r : Fin (Module.finrank ℝ E), Jm r k • (Complex.I • b r) := by
    rw [hexp k, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ smul_comm Complex.I (Jm r k) (b r)
  conv_lhs =>
    rw [hexpI a, hexpI c, hexp a, hexp c]
  simp only [map_sum, sum_apply, map_smul, smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    chartLeviEntryCLM_apply, u.chartSecondFDeriv_apply j z]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only [b]
  ring

/-- Chart Gram matrix transforms by congruence `G^{(i)}(y) = Jᵀ * G^{(j)}(z) * J`. -/
private theorem chartGramMatrix_transition {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) (i j : Fin A.N)
    (y : ↥(A.innerClosedBall i)) (z : ↥(A.innerClosedBall j))
    (hyz : (A.chart i).symm y = (A.chart j).symm z) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := kahlerRiemannianBundle hσ
    let b := Module.finBasis ℝ E
    let Φ : E → E := A.chart j ∘ (A.chart i).symm
    let Jm : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
      Matrix.of fun a c ↦ b.repr (fderiv ℝ Φ y (b c)) a
    Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i) ((A.chart i).symm y) =
      Jmᵀ * Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt j) ((A.chart j).symm z) *
        Jm := by
  intro _ _ b Φ Jm
  set yE : E := (y : E)
  set zE : E := (z : E)
  set x : M := (A.chart i).symm yE
  have hy_tgt : yE ∈ (A.chart i).target := A.innerClosedBall_subset_target i y.2
  have hz_tgt : zE ∈ (A.chart j).target := A.innerClosedBall_subset_target j z.2
  have hxi : x ∈ (chartAt E (A.pt i)).source := by
    simpa only [← extChartAt_source (I := 𝓘(ℝ, E))] using (A.chart i).map_target hy_tgt
  have hxj : x ∈ (chartAt E (A.pt j)).source := by
    simpa only [← extChartAt_source (I := 𝓘(ℝ, E)), ← hyz] using (A.chart j).map_target hz_tgt
  have hxj' : x ∈ (A.chart j).source := by
    simpa only [extChartAt_source] using hxj
  have hΦy : Φ yE = zE := by
    change A.chart j x = zE
    rw [hyz, (A.chart j).right_inv hz_tgt]
  have hframe_eq (c : Fin (Module.finrank ℝ E)) :
      Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) (A.pt i) c x =
        ∑ r : Fin (Module.finrank ℝ E),
          Jm r c • Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) (A.pt j) r x := by
    have hopen : IsOpen ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.chart j).source) :=
      (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) (A.pt i)).isOpen_inter_preimage
        (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) (A.pt i))
        (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (A.pt j))
    have hmem_open : yE ∈ (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.chart j).source :=
      ⟨hy_tgt, hxj'⟩
    have hev : (A.chart i).symm =ᶠ[𝓝 yE] (A.chart j).symm ∘ Φ := by
      filter_upwards [hopen.mem_nhds hmem_open] with w ⟨_, hwj⟩
      simp only [Function.comp_apply, Φ]
      rw [(A.chart j).left_inv hwj]
    have hmd_j : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (A.chart j).symm zE := by
      have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E)) (x := A.pt j) hz_tgt
      simpa only [modelWithCornersSelf_coe, range_id, mdifferentiableWithinAt_univ] using h
    have hmd_Φ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Φ yE := by
      have hcm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ
          ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.chart j).source) :=
        (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := A.pt j)).comp
          ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (A.pt i)).mono Set.inter_subset_left)
          (fun w hw ↦ by simpa only [extChartAt_source] using hw.2)
      exact (hcm.contMDiffAt (hopen.mem_nhds hmem_open)).mdifferentiableAt (by simp)
    have hmd_Φ' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) Φ yE (fderiv ℝ Φ yE) := by
      have hdiff : DifferentiableAt ℝ Φ yE := by
        simpa only [mdifferentiableAt_iff_differentiableAt] using hmd_Φ
      exact hasMFDerivAt_iff_hasFDerivAt.2 hdiff.hasFDerivAt
    have hcomp_mf : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) ((A.chart j).symm ∘ Φ) yE
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (A.chart j).symm zE).comp (fderiv ℝ Φ yE)) := by
      have hj' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (A.chart j).symm (Φ yE)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (A.chart j).symm zE) := by
        rw [hΦy]; exact hmd_j.hasMFDerivAt
      exact hj'.comp yE hmd_Φ'
    have hchain : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (A.chart i).symm yE =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (A.chart j).symm zE).comp (fderiv ℝ Φ yE) :=
      (hcomp_mf.congr_of_eventuallyEq hev).mfderiv
    have h1 (k : Fin A.N) (w : E) (hw : w ∈ (A.chart k).target) (v : E)
        (hsrc : (A.chart k).symm w ∈ (chartAt E (A.pt k)).source) :
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (A.chart k).symm w v =
          (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.pt k)).symmL ℝ ((A.chart k).symm w) v := by
      have hrw : (extChartAt 𝓘(ℝ, E) (A.pt k)) ((A.chart k).symm w) = w := (A.chart k).right_inv hw
      rw [TangentBundle.symmL_trivializationAt hsrc, hrw]
      simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
      rfl
    rw [Riemannian.Tensor.chartLocalFrame_eq_symmL, ← h1 i yE hy_tgt (b c) hxi, hchain]
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (A.chart j).symm zE) (fderiv ℝ Φ yE (b c)) = _
    have hexp : fderiv ℝ Φ yE (b c) = ∑ r : Fin (Module.finrank ℝ E), Jm r c • b r :=
      (b.sum_repr (fderiv ℝ Φ yE (b c))).symm
    refine (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (A.chart j).symm zE) hexp).trans ?_
    refine (map_sum (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (A.chart j).symm zE)
      (fun r ↦ Jm r c • b r) Finset.univ).trans ?_
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine (map_smul (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (A.chart j).symm zE) (Jm r c) (b r)).trans ?_
    refine congrArg (Jm r c • ·) ?_
    refine (h1 j zE hz_tgt (b r) (hyz ▸ hxj)).trans ?_
    rw [← hyz, ← Riemannian.Tensor.chartLocalFrame_eq_symmL]
  ext a c
  simp only [Riemannian.Tensor.chartGramMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [hframe_eq a, hframe_eq c, ← hyz]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

/-- Chartwise Kähler metric Gram entry as a constant element of `HolderSpace α K_i ℝ`. -/
def chartKahlerGramHolder {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) (i : Fin A.N)
    (a c : Fin (Module.finrank ℝ E)) :
    HolderSpace α ↥(A.innerClosedBall i) ℝ :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerContMDiffRiemannianBundle hσ
  have hcd : ContDiffOn ℝ 1
      (fun y : E ↦ Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
        ((A.chart i).symm y) a c) (A.chart i).target := by
    have hcm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
        (fun x ↦ Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i) x a c)
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.pt i)).baseSet :=
      Riemannian.Tensor.contMDiffOn_chartGramMatrix_entry (I := 𝓘(ℝ, E)) (n := ∞) (A.pt i) a c
    exact (contMDiffOn_iff_contDiffOn.mp (hcm.comp (contMDiffOn_extChartAt_symm (A.pt i))
      fun y hy ↦ map_target_mem_baseSet (A.pt i) hy)).of_le (by simp)
  chartCoeffHolder A hα1 i hcd

theorem chartKahlerGramHolder_apply {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) (i : Fin A.N)
    (a c : Fin (Module.finrank ℝ E)) (y : ↥(A.innerClosedBall i)) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := kahlerRiemannianBundle hσ
    chartKahlerGramHolder hσ A hα1 i a c y =
      Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i) ((A.chart i).symm y) a c := by
  intro _ _
  exact chartCoeffHolder_apply A hα1 i _ y

/-- Chartwise inverse Gram determinant `(det G_σ)⁻¹` in `HolderSpace α K_i ℝ`. -/
def chartInvDetGramHolder {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) (i : Fin A.N) :
    HolderSpace α ↥(A.innerClosedBall i) ℝ :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerContMDiffRiemannianBundle hσ
  have hdet_cd : ContDiffOn ℝ 1
      (fun y : E ↦ (Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
        ((A.chart i).symm y)).det) (A.chart i).target := by
    have hcm := Riemannian.Tensor.contMDiffOn_chartGramMatrix_det
      (I := 𝓘(ℝ, E)) (n := ∞) (A.pt i)
    exact (contMDiffOn_iff_contDiffOn.mp (hcm.comp (contMDiffOn_extChartAt_symm (A.pt i))
      fun y hy ↦ map_target_mem_baseSet (A.pt i) hy)).of_le (by simp)
  have hinv_cd : ContDiffOn ℝ 1
      (fun y : E ↦ ((Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
        ((A.chart i).symm y)).det)⁻¹) (A.chart i).target :=
    hdet_cd.inv fun y hy ↦ (Riemannian.Tensor.chartGramMatrix_det_pos (I := 𝓘(ℝ, E)) (A.pt i)
      (map_target_mem_baseSet (A.pt i) hy)).ne'
  chartCoeffHolder A hα1 i hinv_cd

theorem chartInvDetGramHolder_apply {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) (i : Fin A.N)
    (y : ↥(A.innerClosedBall i)) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := kahlerRiemannianBundle hσ
    chartInvDetGramHolder hσ A hα1 i y =
      ((Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
        ((A.chart i).symm y)).det)⁻¹ := by
  intro _ _
  exact chartCoeffHolder_apply A hα1 i _ y

/-- Chartwise perturbed Gram matrix `G_σ + δG_u` with entries in `HolderSpace α K_i ℝ`. -/
def chartPerturbedGram {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) (i : Fin A.N)
    (u : ManifoldC2Alpha A α) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E))
      (HolderSpace α ↥(A.innerClosedBall i) ℝ) :=
  Matrix.of fun a c ↦ chartKahlerGramHolder hσ A hα1 i a c + chartLeviEntryCLM A α i a c u

/-- Pointwise evaluation of `chartPerturbedGram` as a real matrix at `y`. -/
def chartPerturbedGramAt {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) (i : Fin A.N)
    (u : ManifoldC2Alpha A α) (y : ↥(A.innerClosedBall i)) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun a c ↦ chartPerturbedGram hσ A hα1 i u a c y

/-- Chartwise squared volume ratio `(det G_σ)⁻¹ * det (G_σ + δG_u)` in `HolderSpace α K_i ℝ`. -/
def chartVolRatioSq {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) (i : Fin A.N)
    (u : ManifoldC2Alpha A α) :
    HolderSpace α ↥(A.innerClosedBall i) ℝ :=
  chartInvDetGramHolder hσ A hα1 i * (chartPerturbedGram hσ A hα1 i u).det

private theorem holderSpace_eval_det {X : Type*} [MetricSpace X] {α : ℝ≥0} {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (HolderSpace α X ℝ)) (y : X) :
    M.det y = (Matrix.of fun a c ↦ M a c y).det := by
  let ev : HolderSpace α X ℝ →+* ℝ :=
    { toFun := fun f ↦ f y
      map_one' := HolderSpace.one_apply y
      map_mul' := fun f g ↦ HolderSpace.mul_apply f g y
      map_zero' := HolderSpace.zero_apply y
      map_add' := fun f g ↦ HolderSpace.add_apply f g y }
  change ev M.det = _
  rw [RingHom.map_det ev M]
  congr 1

theorem chartVolRatioSq_apply {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) (i : Fin A.N)
    (u : ManifoldC2Alpha A α) (y : ↥(A.innerClosedBall i)) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := kahlerRiemannianBundle hσ
    chartVolRatioSq hσ A hα1 i u y =
      ((Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
        ((A.chart i).symm y)).det)⁻¹ * (chartPerturbedGramAt hσ A hα1 i u y).det := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRiemannianBundle hσ
  rw [chartVolRatioSq, HolderSpace.mul_apply, chartInvDetGramHolder_apply, holderSpace_eval_det]
  rfl

/-- **Chart-invariant squared volume-ratio operator `volRatioSqOp : C^{2,α}(M) → C^{0,α}(M)`**:
maps `u` to `(det G_σ)⁻¹ * det (G_σ + δG_u)`. -/
def volRatioSqOp {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (u : ManifoldC2Alpha A α) : ManifoldC0Alpha A α :=
  ⟨fun i ↦ chartVolRatioSq hσ A hα1 i u, fun i j y z hyz ↦ by
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := kahlerRiemannianBundle hσ
    rw [chartVolRatioSq_apply, chartVolRatioSq_apply]
    let b := Module.finBasis ℝ E
    let Φ : E → E := A.chart j ∘ (A.chart i).symm
    let Jm : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
      Matrix.of fun a c ↦ b.repr (fderiv ℝ Φ y (b c)) a
    have hG := chartGramMatrix_transition hσ A i j y z hyz
    have hL := chartLeviEntry_transition A α u i j y z hyz
    have hGu : chartPerturbedGramAt hσ A hα1 i u y =
        Jmᵀ * chartPerturbedGramAt hσ A hα1 j u z * Jm := by
      have hsplit (k : Fin A.N) (w : ↥(A.innerClosedBall k)) :
          chartPerturbedGramAt hσ A hα1 k u w =
            Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt k) ((A.chart k).symm w) +
            Matrix.of (fun a c ↦ chartLeviEntryCLM A α k a c u w) := by
        ext a c
        simp only [chartPerturbedGramAt, chartPerturbedGram, Matrix.of_apply, Matrix.add_apply,
          HolderSpace.add_apply, chartKahlerGramHolder_apply]
      rw [hsplit i y, hsplit j z, hG, hL, Matrix.mul_add, Matrix.add_mul]
    have hdetG : (Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
        ((A.chart i).symm y)).det =
        Jm.det * Jm.det * (Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt j)
          ((A.chart j).symm z)).det := by
      rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      ring
    have hdetGu : (chartPerturbedGramAt hσ A hα1 i u y).det =
        Jm.det * Jm.det * (chartPerturbedGramAt hσ A hα1 j u z).det := by
      rw [hGu, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      ring
    have hJne : Jm.det ≠ 0 := by
      have hpos : 0 < (Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
          ((A.chart i).symm y)).det :=
        Riemannian.Tensor.chartGramMatrix_det_pos (I := 𝓘(ℝ, E)) (A.pt i)
          (map_target_mem_baseSet (A.pt i) (A.innerClosedBall_subset_target i y.2))
      intro h0
      rw [h0, zero_mul, zero_mul] at hdetG
      exact hpos.ne' hdetG
    rw [hdetG, hdetGu, mul_inv]
    field_simp [hJne]⟩

theorem volRatioSqOp_chartVal {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (u : ManifoldC2Alpha A α) (i : Fin A.N) :
    (volRatioSqOp hσ A hα1 u).chartVal i = chartVolRatioSq hσ A hα1 i u := rfl

theorem volRatioSqOp_zero {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) :
    volRatioSqOp hσ A hα1 0 = 1 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRiemannianBundle hσ
  refine ManifoldC0Alpha.ext fun x ↦ ?_
  let i := A.chartIndex x
  let y : ↥(A.innerClosedBall i) := ⟨A.chart i x, A.mem_innerClosedBall_chartIndex x⟩
  have h1 : (volRatioSqOp hσ A hα1 0).chartVal i y = (1 : ManifoldC0Alpha A α).chartVal i y := by
    rw [volRatioSqOp_chartVal, chartVolRatioSq_apply, ManifoldC0Alpha.chartVal_one,
      HolderSpace.one_apply]
    have hG0 : chartPerturbedGramAt hσ A hα1 i 0 y =
        Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i) ((A.chart i).symm y) := by
      ext a c
      simp [chartPerturbedGramAt, chartPerturbedGram, chartKahlerGramHolder_apply]
    rw [hG0, inv_mul_cancel₀ (Riemannian.Tensor.chartGramMatrix_det_pos (I := 𝓘(ℝ, E)) (A.pt i)
      (map_target_mem_baseSet (A.pt i) (A.innerClosedBall_subset_target i y.2))).ne']
  have hx : (A.chart i).symm y = x := (A.chart i).left_inv (A.mem_source_chartIndex x)
  rw [ManifoldC0Alpha.chartVal_apply, ManifoldC0Alpha.chartVal_apply, hx] at h1
  exact h1

/-- `volRatioSqOp` is `ContDiff ℝ ∞` on the entire Banach space `ManifoldC2Alpha A α`. -/
theorem contDiff_volRatioSqOp {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) :
    ContDiff ℝ ∞ (volRatioSqOp hσ A hα1) := by
  refine contDiff_infty_toManifoldC0Alpha fun i ↦ ?_
  have hfun : (fun u : ManifoldC2Alpha A α ↦ (volRatioSqOp hσ A hα1 u).chartVal i) =
      fun u ↦ chartInvDetGramHolder hσ A hα1 i *
        ∑ q : Equiv.Perm (Fin (Module.finrank ℝ E)),
          ((Equiv.Perm.sign q : ℤ) : ℝ) •
            ∏ a : Fin (Module.finrank ℝ E),
              (chartKahlerGramHolder hσ A hα1 i (q a) a +
                chartLeviEntryCLM A α i (q a) a u) := funext fun u ↦ by
    rw [volRatioSqOp_chartVal, chartVolRatioSq, Matrix.det_apply]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
    rfl
  rw [hfun]
  refine contDiff_const.mul
    (ContDiff.sum fun q _ ↦ (contDiff_prod fun a _ ↦ ?_).const_smul _)
  exact contDiff_const.add (chartLeviEntryCLM A α i (q a) a).contDiff

/-- On a smooth Kähler potential `φ`, `chartPerturbedGramAt` equals the chart Gram matrix of
`τ = σ.perturbedForm φ`. -/
theorem chartPerturbedGramAt_ofSmooth {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hτ : (σ.perturbedForm φ).IsKahler E)
    (i : Fin A.N) (y : ↥(A.innerClosedBall i)) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    chartPerturbedGramAt hσ A hα1 i (ManifoldC2Alpha.ofSmooth A α hα1 φ) y =
      @Riemannian.Tensor.chartGramMatrix E _ _ _ E _ 𝓘(ℝ, E) M _ _ _
        (kahlerRiemannianBundle hτ) (A.pt i) ((A.chart i).symm y) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hx : (A.chart i).symm y ∈ (chartAt E (A.pt i)).source := by
    simpa only [← extChartAt_source (I := 𝓘(ℝ, E))] using
      (A.chart i).map_target (A.innerClosedBall_subset_target i y.2)
  ext a c
  simp only [chartPerturbedGramAt, chartPerturbedGram, Matrix.of_apply, HolderSpace.add_apply,
    chartKahlerGramHolder_apply, chartLeviEntryCLM_apply]
  have h2 := (ManifoldC2Alpha.ofSmooth A α hα1 φ).chartSecondFDeriv_apply i y
  have hfun : ((ManifoldC2Alpha.ofSmooth A α hα1 φ : M → ℝ) ∘ (A.chart i).symm) =
      (φ ∘ (A.chart i).symm) :=
    funext fun w ↦ ManifoldC2Alpha.ofSmooth_apply A α hα1 φ _
  rw [h2, hfun]
  have hrw : (A.chart i) ((A.chart i).symm y) = y :=
    (A.chart i).right_inv (A.innerClosedBall_subset_target i y.2)
  have hLevi := realIDelDelBar_eval₂_chartLocalFrame_J (A.pt i) φ hx a c
  dsimp only at hLevi
  rw [show extChartAt 𝓘(ℝ, E) (A.pt i) = A.chart i from rfl, hrw] at hLevi
  let v (k : Fin (Module.finrank ℝ E)) :=
    Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) (A.pt i) k ((A.chart i).symm y)
  have hGσ : (@Riemannian.Tensor.chartGramMatrix E _ _ _ E _ 𝓘(ℝ, E) M _ _ _
      (kahlerRiemannianBundle hσ) (A.pt i) ((A.chart i).symm y)) a c =
      σ.eval₂ ((A.chart i).symm y) (v a)
        (SmoothAlmostComplexStructure.ofComplexManifold E M ((A.chart i).symm y) (v c)) := by
    let _ := kahlerRiemannianBundle hσ
    rw [Riemannian.Tensor.chartGramMatrix_apply]
    exact hσ.toContMDiffRiemannianMetric_inner ((A.chart i).symm y) (v a) (v c)
  have hGτ : (@Riemannian.Tensor.chartGramMatrix E _ _ _ E _ 𝓘(ℝ, E) M _ _ _
      (kahlerRiemannianBundle hτ) (A.pt i) ((A.chart i).symm y)) a c =
      (σ.perturbedForm φ).eval₂ ((A.chart i).symm y) (v a)
        (SmoothAlmostComplexStructure.ofComplexManifold E M ((A.chart i).symm y) (v c)) := by
    let _ := kahlerRiemannianBundle hτ
    rw [Riemannian.Tensor.chartGramMatrix_apply]
    exact hτ.toContMDiffRiemannianMetric_inner ((A.chart i).symm y) (v a) (v c)
  rw [← hLevi, hGσ, hGτ, SmoothTwoForm.perturbedForm_def, SmoothBundleForm.eval₂_add]

/-- On a smooth Kähler potential `φ`,
`volRatioSqOp hσ (ofSmooth φ) x = (volumeRatioFun σ τ hn x)²`. -/
theorem volRatioSqOp_ofSmooth_apply {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hτ : (σ.perturbedForm φ).IsKahler E) (x : M) :
    volRatioSqOp hσ A hα1 (ManifoldC2Alpha.ofSmooth A α hα1 φ) x =
      (volumeRatioFun σ (σ.perturbedForm φ) hn x) ^ 2 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let i := A.chartIndex x
  let y : ↥(A.innerClosedBall i) := ⟨A.chart i x, A.mem_innerClosedBall_chartIndex x⟩
  have hx : (A.chart i).symm y = x := (A.chart i).left_inv (A.mem_source_chartIndex x)
  have hxbase : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.pt i)).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    simpa only [← extChartAt_source (I := 𝓘(ℝ, E))] using A.mem_source_chartIndex x
  have hval : volRatioSqOp hσ A hα1 (ManifoldC2Alpha.ofSmooth A α hα1 φ) x =
      chartVolRatioSq hσ A hα1 i (ManifoldC2Alpha.ofSmooth A α hα1 φ) y := rfl
  rw [hval, chartVolRatioSq_apply, chartPerturbedGramAt_ofSmooth hσ A hα1 hτ i y, hx,
    volumeRatioFun_eq_div_chartVolumeDensity hσ hτ hn (A.pt i) hxbase, div_pow]
  have hρ_sq (η : SmoothTwoForm 𝓘(ℝ, E) M) (hη : η.IsKahler E) :
      (@chartVolumeDensity E _ _ _ E _ 𝓘(ℝ, E) M _ _ _
        (kahlerRiemannianBundle hη) (A.pt i) x) ^ 2 =
      (@Riemannian.Tensor.chartGramMatrix E _ _ _ E _ 𝓘(ℝ, E) M _ _ _
        (kahlerRiemannianBundle hη) (A.pt i) x).det := by
    let _ := kahlerRiemannianBundle hη
    rw [chartVolumeDensity_def, Real.sq_sqrt (Riemannian.Tensor.chartGramMatrix_det_pos
      (I := 𝓘(ℝ, E)) (A.pt i) hxbase).le]
  rw [hρ_sq _ hτ, hρ_sq _ hσ, div_eq_inv_mul]

/-- The Laplace–Beltrami CLM attached to a Kähler metric `hσ`. -/
def kahlerLaplaceCLM {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) :
    ManifoldC2Alpha A α →L[ℝ] ManifoldC0Alpha A α :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerContMDiffRiemannianBundle hσ
  laplaceBeltramiCLM A α hα1

theorem kahlerLaplaceCLM_ofSmooth_apply {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    kahlerLaplaceCLM hσ A hα1 (ManifoldC2Alpha.ofSmooth A α hα1 φ) x =
      kahlerLaplacian hσ φ x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerContMDiffRiemannianBundle hσ
  rw [kahlerLaplaceCLM, laplaceBeltramiCLM_apply]
  have hfun : (ManifoldC2Alpha.ofSmooth A α hα1 φ : M → ℝ) = (φ : M → ℝ) :=
    funext fun z ↦ ManifoldC2Alpha.ofSmooth_apply A α hα1 φ z
  rw [hfun]
  exact (kahlerLaplacian_eq_laplaceBeltrami hσ (φ.contMDiff.of_le (by simp)).contMDiffAt).symm

/-- On any Kähler manifold (`[T2Space M]`), `kahlerLaplaceCLM hσ` acts on ANY `u ∈ C^{2,α}(M)` by
the pure trace formula `tr(G_σ⁻¹ · δG_u)`. -/
theorem kahlerLaplaceCLM_chartVal_apply [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (u : ManifoldC2Alpha A α) (i : Fin A.N) (y : ↥(A.innerClosedBall i)) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := kahlerRiemannianBundle hσ
    (kahlerLaplaceCLM hσ A hα1 u).chartVal i y =
      ((Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) (A.pt i) ((A.chart i).symm y)) *
        Matrix.of (fun a c ↦ chartLeviEntryCLM A α i a c u y)).trace := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerContMDiffRiemannianBundle hσ
  have hy_tgt : (y : E) ∈ (A.chart i).target := A.innerClosedBall_subset_target i y.2
  have hx_src : (A.chart i).symm y ∈ (chartAt E (A.pt i)).source := by
    simpa only [← extChartAt_source (I := 𝓘(ℝ, E))] using (A.chart i).map_target hy_tgt
  have h1 : (kahlerLaplaceCLM hσ A hα1 u).chartVal i y =
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u ((A.chart i).symm y) :=
    chartLaplaceBeltramiCLM_apply A α hα1 i u y
  rw [h1, laplaceBeltrami_comp_symm_eq (E := E) (A.pt i) u.contMDiff_two hy_tgt]
  have hB0 : ∀ j : Fin (Module.finrank ℝ E), laplaceCoeffB (E := E) (A.pt i) y j = 0 :=
    fun j ↦ laplaceCoeffB_eq_zero_of_isKahler hσ (A.pt i) hy_tgt j
  simp only [hB0, zero_mul, Finset.sum_const_zero, add_zero]
  let b := Module.finBasis ℝ E
  let Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun v w ↦ fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) y v w)
      (fun v₁ v₂ w ↦ by simp) (fun r v w ↦ by simp)
      (fun v w₁ w₂ ↦ by simp) (fun r v w ↦ by simp)
  have hI := sum_chartInvGramMatrix_mul_I hσ (A.pt i) hx_src Q
  have hsym : ∀ a c : Fin (Module.finrank ℝ E),
      fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) y (b c) (b a) =
        fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) y (b a) (b c) := fun a c ↦
    ((u.contDiffOn_chart i).contDiffAt
      ((isOpen_extChartAt_target _).mem_nhds hy_tgt)).isSymmSndFDerivAt (by simp) (b c) (b a)
  have hsymI : ∀ a c : Fin (Module.finrank ℝ E),
      fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) y (Complex.I • b c) (Complex.I • b a) =
        fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) y (Complex.I • b a) (Complex.I • b c) :=
    fun a c ↦ ((u.contDiffOn_chart i).contDiffAt
      ((isOpen_extChartAt_target _).mem_nhds hy_tgt)).isSymmSndFDerivAt (by simp)
      (Complex.I • b c) (Complex.I • b a)
  have hrhs_eq :
      ((Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) (A.pt i) ((A.chart i).symm y)) *
        Matrix.of (fun a c ↦ chartLeviEntryCLM A α i a c u y)).trace =
      (2⁻¹ : ℝ) * ∑ k, ∑ j, Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
          ((A.chart i).symm y) k j * Q (b k) (b j) +
        (2⁻¹ : ℝ) * ∑ k, ∑ j, Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
          ((A.chart i).symm y) k j * Q (Complex.I • b k) (Complex.I • b j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
      chartLeviEntryCLM_apply, u.chartSecondFDeriv_apply i y]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change _ = 2⁻¹ * (_ * fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) y (b k) (b j)) +
      2⁻¹ * (_ * fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) y (Complex.I • b k) (Complex.I • b j))
    rw [hsym k j, hsymI k j]
    ring
  rw [hrhs_eq, hI]
  change ∑ k, ∑ j, Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
    ((A.chart i).symm y) k j * Q (b k) (b j) = _
  ring

/-- **Jacobi strict Fréchet derivative of `volRatioSqOp`** at any smooth Kähler potential `φ`:
`D(volRatioSqOp σ)(ofSmooth φ)(h) = volRatioSqOp σ (ofSmooth φ) * Δ_{σ + i∂∂̄ φ} h`. -/
theorem hasStrictFDerivAt_volRatioSqOp [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hτ : (σ.perturbedForm φ).IsKahler E) :
    HasStrictFDerivAt (volRatioSqOp hσ A hα1)
      ((ManifoldC0Alpha.mulCLM
        (volRatioSqOp hσ A hα1 (ManifoldC2Alpha.ofSmooth A α hα1 φ))).comp
        (kahlerLaplaceCLM hτ A hα1))
      (ManifoldC2Alpha.ofSmooth A α hα1 φ) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let u₀ := ManifoldC2Alpha.ofSmooth A α hα1 φ
  have hcd := (contDiff_volRatioSqOp hσ A hα1).contDiffAt (x := u₀)
  have hstrict := hcd.hasStrictFDerivAt_fderiv (by simp)
  set L : ManifoldC2Alpha A α →L[ℝ] ManifoldC0Alpha A α := fderiv ℝ (volRatioSqOp hσ A hα1) u₀
  suffices hL : L = (ManifoldC0Alpha.mulCLM (volRatioSqOp hσ A hα1 u₀)).comp
      (kahlerLaplaceCLM hτ A hα1) by
    rwa [← hL]
  ext1 h
  refine ManifoldC0Alpha.ext fun x ↦ ?_
  let i := A.chartIndex x
  let y : ↥(A.innerClosedBall i) := ⟨A.chart i x, A.mem_innerClosedBall_chartIndex x⟩
  have hline : HasDerivAt (fun s : ℝ ↦ volRatioSqOp hσ A hα1 (u₀ + s • h)) (L h) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ u₀ + s • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add u₀
    have hstrict' : HasFDerivAt (volRatioSqOp hσ A hα1) L (u₀ + (0 : ℝ) • h) := by
      simpa only [zero_smul, add_zero] using hstrict.hasFDerivAt
    exact hstrict'.comp_hasDerivAt 0 h1
  have heval1 : HasDerivAt (fun s : ℝ ↦ (volRatioSqOp hσ A hα1 (u₀ + s • h)) x) (L h x) 0 :=
    (ManifoldC0Alpha.evalCLM (A := A) (α := α) x).hasFDerivAt.comp_hasDerivAt 0 hline
  have hmat (s : ℝ) : chartPerturbedGramAt hσ A hα1 i (u₀ + s • h) y =
      chartPerturbedGramAt hσ A hα1 i u₀ y +
        s • Matrix.of (fun a c ↦ chartLeviEntryCLM A α i a c h y) := by
    ext a c
    simp only [chartPerturbedGramAt, chartPerturbedGram, Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, map_add, map_smul, HolderSpace.add_apply, HolderSpace.smul_apply,
      smul_eq_mul]
    ring
  have hGτ := chartPerturbedGramAt_ofSmooth hσ A hα1 hτ i y
  have hdet_unit : IsUnit (chartPerturbedGramAt hσ A hα1 i u₀ y).det := by
    rw [hGτ]
    let _ := kahlerRiemannianBundle hτ
    exact isUnit_iff_ne_zero.2 (Riemannian.Tensor.chartGramMatrix_det_pos (I := 𝓘(ℝ, E)) (A.pt i)
      (map_target_mem_baseSet (A.pt i) (A.innerClosedBall_subset_target i y.2))).ne'
  have htr : ((chartPerturbedGramAt hσ A hα1 i u₀ y)⁻¹ *
      Matrix.of (fun a c ↦ chartLeviEntryCLM A α i a c h y)).trace =
      kahlerLaplaceCLM hτ A hα1 h x := by
    have hlap := kahlerLaplaceCLM_chartVal_apply hτ A hα1 h i y
    change _ = (kahlerLaplaceCLM hτ A hα1 h).chartVal i y
    let _ := kahlerRiemannianBundle hτ
    rw [hlap, hGτ, Riemannian.Tensor.chartInvGramMatrix_def]
  have heval2 : HasDerivAt (fun s : ℝ ↦ (volRatioSqOp hσ A hα1 (u₀ + s • h)) x)
      ((volRatioSqOp hσ A hα1 u₀ x) * (kahlerLaplaceCLM hτ A hα1 h x)) 0 := by
    let _ := kahlerRiemannianBundle hσ
    have hfun : (fun s : ℝ ↦ (volRatioSqOp hσ A hα1 (u₀ + s • h)) x) =
        fun s : ℝ ↦ ((Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
          ((A.chart i).symm y)).det)⁻¹ *
          (chartPerturbedGramAt hσ A hα1 i u₀ y +
            s • Matrix.of (fun a c ↦ chartLeviEntryCLM A α i a c h y)).det := funext fun s ↦ by
      change chartVolRatioSq hσ A hα1 i (u₀ + s • h) y = _
      rw [chartVolRatioSq_apply, hmat s]
    rw [hfun]
    have hj := (hasDerivAt_det_add_smul (chartPerturbedGramAt hσ A hα1 i u₀ y)
      (Matrix.of (fun a c ↦ chartLeviEntryCLM A α i a c h y)) hdet_unit).const_mul
      ((Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i) ((A.chart i).symm y)).det)⁻¹
    refine hj.congr_deriv ?_
    rw [← mul_assoc]
    have hv0 : ((Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
        ((A.chart i).symm y)).det)⁻¹ * (chartPerturbedGramAt hσ A hα1 i u₀ y).det =
        volRatioSqOp hσ A hα1 u₀ x :=
      (chartVolRatioSq_apply hσ A hα1 i u₀ y).symm
    rw [hv0, htr]
  have heq := heval1.unique heval2
  simpa only [ContinuousLinearMap.comp_apply, ManifoldC0Alpha.mulCLM_apply,
    ManifoldC0Alpha.mul_apply] using heq

/-- Chartwise polynomial quotient `(volRatioSqOp (s • w) - 1) / s` in `HolderSpace α K_i ℝ`. -/
def chartVolRatioSqQuot {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) (i : Fin A.N)
    (s : ℝ) (w : ManifoldC2Alpha A α) :
    HolderSpace α ↥(A.innerClosedBall i) ℝ :=
  chartInvDetGramHolder hσ A hα1 i *
    ∑ q : Equiv.Perm (Fin (Module.finrank ℝ E)),
      ((Equiv.Perm.sign q : ℤ) : ℝ) •
        ∑ S ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))).powerset.erase Finset.univ,
          s ^ ((Finset.univ \ S).card - 1) •
            ((∏ a ∈ S, chartKahlerGramHolder hσ A hα1 i (q a) a) *
              (∏ a ∈ Finset.univ \ S, chartLeviEntryCLM A α i (q a) a w))

/-- Exact polynomial factorization on chart `i`:
`chartVolRatioSq i (s • w) = 1 + s • chartVolRatioSqQuot i s w`. -/
private theorem chartVolRatioSq_smul_eq {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) (i : Fin A.N)
    (s : ℝ) (w : ManifoldC2Alpha A α) :
    chartVolRatioSq hσ A hα1 i (s • w) =
      1 + s • chartVolRatioSqQuot hσ A hα1 i s w := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRiemannianBundle hσ
  have h1 : chartInvDetGramHolder hσ A hα1 i *
      (Matrix.of fun a c ↦ chartKahlerGramHolder hσ A hα1 i a c).det = 1 := by
    refine HolderSpace.ext fun y ↦ ?_
    rw [HolderSpace.mul_apply, HolderSpace.one_apply, chartInvDetGramHolder_apply,
      holderSpace_eval_det]
    simp only [Matrix.of_apply]
    have hM : (Matrix.of fun a c ↦ chartKahlerGramHolder hσ A hα1 i a c y) =
        Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i) ((A.chart i).symm y) := by
      ext a c; exact chartKahlerGramHolder_apply hσ A hα1 i a c y
    rw [hM, inv_mul_cancel₀ (Riemannian.Tensor.chartGramMatrix_det_pos (I := 𝓘(ℝ, E)) (A.pt i)
      (map_target_mem_baseSet (A.pt i) (A.innerClosedBall_subset_target i y.2))).ne']
  rw [← h1, chartVolRatioSq, chartVolRatioSqQuot, ← mul_smul_comm, ← mul_add]
  congr 1
  rw [Matrix.det_apply, Matrix.det_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ,
    smul_comm s, ← smul_add]
  congr 1
  have hprod : ∏ a : Fin (Module.finrank ℝ E),
      chartPerturbedGram hσ A hα1 i (s • w) (q a) a =
      ∑ S ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))).powerset,
        (∏ a ∈ S, chartKahlerGramHolder hσ A hα1 i (q a) a) *
          (∏ a ∈ Finset.univ \ S, s • chartLeviEntryCLM A α i (q a) a w) := by
    rw [← Finset.prod_add]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp only [chartPerturbedGram, Matrix.of_apply, map_smul]
  rw [hprod, ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self _)]
  simp only [Finset.sdiff_self, Finset.prod_empty, mul_one, Matrix.of_apply, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hne : (Finset.univ \ S).Nonempty := by
    rw [Finset.mem_erase, Finset.mem_powerset] at hS
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hS.1 (Finset.Subset.antisymm hS.2 hsub)
  have hpos : 1 ≤ (Finset.univ \ S).card := Finset.one_le_card.2 hne
  have hprod_smul : ∏ a ∈ Finset.univ \ S, s • chartLeviEntryCLM A α i (q a) a w =
      s ^ (Finset.univ \ S).card •
        ∏ a ∈ Finset.univ \ S, chartLeviEntryCLM A α i (q a) a w := by
    simp only [Algebra.smul_def, Finset.prod_mul_distrib, Finset.prod_const, map_pow]
  rw [hprod_smul, mul_smul_comm, smul_smul, ← pow_succ', Nat.sub_add_cancel hpos]

/-- **Polynomial quotient operator `volRatioSqQuot : ℝ → C^{2,α}(M) → C^{0,α}(M)`**, satisfying
`volRatioSqOp (s • w) = 1 + s • volRatioSqQuot s w` and `volRatioSqQuot 0 w = Δ_σ w`. -/
def volRatioSqQuot {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (s : ℝ) (w : ManifoldC2Alpha A α) : ManifoldC0Alpha A α :=
  ⟨fun i ↦ chartVolRatioSqQuot hσ A hα1 i s w, fun i j y z hyz ↦ by
    have hnonzero : ∀ t : ℝ, t ≠ 0 →
        chartVolRatioSqQuot hσ A hα1 i t w y = chartVolRatioSqQuot hσ A hα1 j t w z :=
      fun t ht ↦ by
        have hcomp := (volRatioSqOp hσ A hα1 (t • w)).2 i j y z hyz
        change chartVolRatioSq hσ A hα1 i (t • w) y =
          chartVolRatioSq hσ A hα1 j (t • w) z at hcomp
        rw [chartVolRatioSq_smul_eq, chartVolRatioSq_smul_eq, HolderSpace.add_apply,
          HolderSpace.add_apply, HolderSpace.one_apply, HolderSpace.one_apply,
          HolderSpace.smul_apply, HolderSpace.smul_apply, smul_eq_mul, smul_eq_mul] at hcomp
        exact mul_left_cancel₀ ht (by linarith)
    by_cases hs : s = 0
    · subst hs
      have hcont (k : Fin A.N) (p : ↥(A.innerClosedBall k)) :
          Continuous (fun t : ℝ ↦ chartVolRatioSqQuot hσ A hα1 k t w p) := by
        have hcd : Continuous (fun t : ℝ ↦ chartVolRatioSqQuot hσ A hα1 k t w) := by
          unfold chartVolRatioSqQuot
          fun_prop
        simpa only [Function.comp_def, HolderSpace.evalCLM_apply] using
          (HolderSpace.evalCLM p).continuous.comp hcd
      have hev : (fun t : ℝ ↦ chartVolRatioSqQuot hσ A hα1 i t w y) =ᶠ[𝓝[≠] (0 : ℝ)]
          fun t : ℝ ↦ chartVolRatioSqQuot hσ A hα1 j t w z :=
        Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ hnonzero t ht
      have hlim1 : Tendsto (fun t : ℝ ↦ chartVolRatioSqQuot hσ A hα1 i t w y)
          (𝓝[≠] (0 : ℝ)) (𝓝 (chartVolRatioSqQuot hσ A hα1 i 0 w y)) :=
        (hcont i y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim2 : Tendsto (fun t : ℝ ↦ chartVolRatioSqQuot hσ A hα1 j t w z)
          (𝓝[≠] (0 : ℝ)) (𝓝 (chartVolRatioSqQuot hσ A hα1 j 0 w z)) :=
        (hcont j z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique (hlim1.congr' hev) hlim2
    · exact hnonzero s hs⟩

theorem volRatioSqOp_smul_eq {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (s : ℝ) (w : ManifoldC2Alpha A α) :
    volRatioSqOp hσ A hα1 (s • w) = 1 + s • volRatioSqQuot hσ A hα1 s w :=
  Subtype.ext (funext fun i ↦ chartVolRatioSq_smul_eq hσ A hα1 i s w)

/-- `volRatioSqQuot` is `ContDiff ℝ ∞` jointly in `(s, w) : ℝ × ManifoldC2Alpha A α`. -/
theorem contDiff_volRatioSqQuot {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) :
    ContDiff ℝ ∞ (fun p : ℝ × ManifoldC2Alpha A α ↦ volRatioSqQuot hσ A hα1 p.1 p.2) := by
  refine contDiff_infty_toManifoldC0Alpha fun i ↦ ?_
  change ContDiff ℝ ∞ fun p : ℝ × ManifoldC2Alpha A α ↦ chartVolRatioSqQuot hσ A hα1 i p.1 p.2
  unfold chartVolRatioSqQuot
  refine contDiff_const.mul (ContDiff.sum fun q _ ↦ (ContDiff.sum fun S _ ↦
    (ContDiff.smul (f := fun p : ℝ × ManifoldC2Alpha A α ↦ p.1 ^ ((Finset.univ \ S).card - 1))
      (contDiff_fst.pow _)
      (contDiff_const.mul (contDiff_prod fun a _ ↦
        (chartLeviEntryCLM A α i (q a) a).contDiff.comp contDiff_snd)))).const_smul _)

/-- At `s = 0`, `volRatioSqQuot 0 w` equals the Kähler Laplacian `kahlerLaplaceCLM hσ w`. -/
theorem volRatioSqQuot_zero [T2Space M] {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) (w : ManifoldC2Alpha A α) :
    volRatioSqQuot hσ A hα1 0 w = kahlerLaplaceCLM hσ A hα1 w := by
  let z0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := 0
  have hz0_eq : ManifoldC2Alpha.ofSmooth A α hα1 z0 = 0 :=
    ManifoldC2Alpha.ext fun x ↦ ManifoldC2Alpha.ofSmooth_apply A α hα1 z0 x
  have hτ_eq : σ.perturbedForm z0 = σ := by
    rw [SmoothTwoForm.perturbedForm_def]
    have hd : realIDelDelBar E z0 = 0 := map_zero _
    rw [hd, add_zero]
  have hτ0 : (σ.perturbedForm z0).IsKahler E := by rwa [hτ_eq]
  have hfd := hasStrictFDerivAt_volRatioSqOp hσ A hα1 hτ0
  rw [hz0_eq, volRatioSqOp_zero] at hfd
  have hfd' : HasFDerivAt (volRatioSqOp hσ A hα1)
      ((ManifoldC0Alpha.mulCLM 1).comp (kahlerLaplaceCLM hτ0 A hα1)) ((0 : ℝ) • w) := by
    simpa only [zero_smul] using hfd.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ s • w) w 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
  have h2_all : HasDerivAt (fun s : ℝ ↦ volRatioSqOp hσ A hα1 (s • w))
      (kahlerLaplaceCLM hτ0 A hα1 w) 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ManifoldC0Alpha.mulCLM_apply,
      ManifoldC0Alpha.one_mul'] using hfd'.comp_hasDerivAt 0 hline
  have hq_cont : Continuous (fun s : ℝ ↦ volRatioSqQuot hσ A hα1 s w) :=
    ((contDiff_volRatioSqQuot hσ A hα1).comp (contDiff_id.prodMk contDiff_const)).continuous
  refine ManifoldC0Alpha.ext fun x ↦ ?_
  let ev := ManifoldC0Alpha.evalCLM (A := A) (α := α) x
  have h2x : HasDerivAt (fun s : ℝ ↦ ev (volRatioSqOp hσ A hα1 (s • w)))
      (ev (kahlerLaplaceCLM hτ0 A hα1 w)) 0 :=
    ev.hasFDerivAt.comp_hasDerivAt 0 h2_all
  have hgx_cont : Continuous (fun s : ℝ ↦ ev (volRatioSqQuot hσ A hα1 s w)) :=
    ev.continuous.comp hq_cont
  have h1x : HasDerivAt (fun s : ℝ ↦ ev (volRatioSqOp hσ A hα1 (s • w)))
      (ev (volRatioSqQuot hσ A hα1 0 w)) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hev : (fun t : ℝ ↦ t⁻¹ • (ev (volRatioSqOp hσ A hα1 ((0 + t) • w)) -
        ev (volRatioSqOp hσ A hα1 ((0 : ℝ) • w)))) =ᶠ[𝓝[≠] (0 : ℝ)]
        fun t : ℝ ↦ ev (volRatioSqQuot hσ A hα1 t w) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [zero_add, zero_smul, volRatioSqOp_zero, volRatioSqOp_smul_eq, map_add, map_smul,
        add_sub_cancel_left, smul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ ht]
    exact (hgx_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
  have heq : volRatioSqQuot hσ A hα1 0 w x = kahlerLaplaceCLM hτ0 A hα1 w x := h1x.unique h2x
  rw [heq]
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let i := A.chartIndex x
  let y : ↥(A.innerClosedBall i) := ⟨A.chart i x, A.mem_innerClosedBall_chartIndex x⟩
  change (kahlerLaplaceCLM hτ0 A hα1 w).chartVal i y = (kahlerLaplaceCLM hσ A hα1 w).chartVal i y
  rw [kahlerLaplaceCLM_chartVal_apply hτ0 A hα1 w i y,
    kahlerLaplaceCLM_chartVal_apply hσ A hα1 w i y]
  congr 2
  have hG : @Riemannian.Tensor.chartGramMatrix E _ _ _ E _ 𝓘(ℝ, E) M _ _ _
      (kahlerRiemannianBundle hτ0) (A.pt i) ((A.chart i).symm y) =
      @Riemannian.Tensor.chartGramMatrix E _ _ _ E _ 𝓘(ℝ, E) M _ _ _
      (kahlerRiemannianBundle hσ) (A.pt i) ((A.chart i).symm y) := by
    let v (k : Fin (Module.finrank ℝ E)) :=
      Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) (A.pt i) k ((A.chart i).symm y)
    ext a c
    have hG1 : (@Riemannian.Tensor.chartGramMatrix E _ _ _ E _ 𝓘(ℝ, E) M _ _ _
        (kahlerRiemannianBundle hτ0) (A.pt i) ((A.chart i).symm y)) a c =
        (σ.perturbedForm z0).eval₂ ((A.chart i).symm y) (v a)
          (SmoothAlmostComplexStructure.ofComplexManifold E M ((A.chart i).symm y) (v c)) := by
      let _ := kahlerRiemannianBundle hτ0
      rw [Riemannian.Tensor.chartGramMatrix_apply]
      exact hτ0.toContMDiffRiemannianMetric_inner ((A.chart i).symm y) (v a) (v c)
    have hG2 : (@Riemannian.Tensor.chartGramMatrix E _ _ _ E _ 𝓘(ℝ, E) M _ _ _
        (kahlerRiemannianBundle hσ) (A.pt i) ((A.chart i).symm y)) a c =
        σ.eval₂ ((A.chart i).symm y) (v a)
          (SmoothAlmostComplexStructure.ofComplexManifold E M ((A.chart i).symm y) (v c)) := by
      let _ := kahlerRiemannianBundle hσ
      rw [Riemannian.Tensor.chartGramMatrix_apply]
      exact hσ.toContMDiffRiemannianMetric_inner ((A.chart i).symm y) (v a) (v c)
    rw [hG1, hG2, hτ_eq]
  simp only [Riemannian.Tensor.chartInvGramMatrix_def, hG]

end VolRatioSq

/-! ### Part 2: Continuity Operator `contOp` and Bifurcation Operator `bifurcOp` -/

section ContinuityAndBifurcation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Aubin continuity operator `contOp : ℝ × C^{2,α}(M) → C^{0,α}(M)`**:
`contOp (t, u) = volRatioSqOp σ₁ u - exp ((-2 t) • toC0Alpha u)`. -/
def contOp {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (p : ℝ × ManifoldC2Alpha A α) : ManifoldC0Alpha A α :=
  volRatioSqOp hσ₁ A hα1 p.2 -
    ManifoldC0Alpha.exp ((-2 * p.1) • ManifoldC2Alpha.toC0Alpha A α hα1 p.2)

theorem contDiff_contOp {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) :
    ContDiff ℝ ∞ (contOp hσ₁ A hα1) := by
  unfold contOp
  refine ((contDiff_volRatioSqOp hσ₁ A hα1).comp contDiff_snd).sub ?_
  exact ManifoldC0Alpha.contDiff_exp.comp
    ((contDiff_const.mul contDiff_fst).smul
      ((ManifoldC2Alpha.toC0Alpha A α hα1).contDiff.comp contDiff_snd))

/-- On a smooth Kähler potential `φ`, `contOp (t, ofSmooth φ) = 0` iff
`volumeRatioFun σ₁ (σ₁ + i∂∂̄ φ) = exp (-t φ)`. -/
theorem contOp_ofSmooth_eq_zero_iff {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (t : ℝ) {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hτ : (σ₁.perturbedForm φ).IsKahler E) :
    contOp hσ₁ A hα1 (t, ManifoldC2Alpha.ofSmooth A α hα1 φ) = 0 ↔
      ∀ x : M, volumeRatioFun σ₁ (σ₁.perturbedForm φ) hn x = Real.exp (-t * φ x) := by
  constructor
  · intro h0 x
    have hx := congrArg (fun f : ManifoldC0Alpha A α ↦ f x) h0
    rw [contOp, ManifoldC0Alpha.sub_apply, ManifoldC0Alpha.zero_apply, sub_eq_zero,
      volRatioSqOp_ofSmooth_apply hσ₁ hn A hα1 hτ x, ManifoldC0Alpha.exp_apply,
      ManifoldC0Alpha.smul_apply, ManifoldC2Alpha.toC0Alpha_apply,
      ManifoldC2Alpha.ofSmooth_apply] at hx
    have hsq : (volumeRatioFun σ₁ (σ₁.perturbedForm φ) hn x) ^ 2 = (Real.exp (-t * φ x)) ^ 2 := by
      rw [hx, ← Real.exp_nat_mul]
      congr 1; ring
    have hpos1 := volumeRatioFun_pos hσ₁ hτ hn x
    have hpos2 := Real.exp_pos (-t * φ x)
    nlinarith
  · intro hMA
    refine ManifoldC0Alpha.ext fun x ↦ ?_
    rw [contOp, ManifoldC0Alpha.sub_apply, ManifoldC0Alpha.zero_apply, sub_eq_zero,
      volRatioSqOp_ofSmooth_apply hσ₁ hn A hα1 hτ x, ManifoldC0Alpha.exp_apply,
      ManifoldC0Alpha.smul_apply, ManifoldC2Alpha.toC0Alpha_apply,
      ManifoldC2Alpha.ofSmooth_apply, hMA x, ← Real.exp_nat_mul]
    congr 1; ring

/-- Strict partial Fréchet derivative of `contOp` with respect to `u` at a smooth solution
`(t₀, ofSmooth φ₀)`:
`D_u contOp (t₀, ofSmooth φ₀) h = (2 • exp ((-2 t₀) • φ₀)) * ((1/2) Δ_{σ_{φ₀}} h + t₀ h)`. -/
theorem hasStrictFDerivAt_contOp_snd [T2Space M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (t₀ : ℝ) {φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hτ₀ : (σ₁.perturbedForm φ₀).IsKahler E)
    (hsol : contOp hσ₁ A hα1 (t₀, ManifoldC2Alpha.ofSmooth A α hα1 φ₀) = 0) :
    let u₀ := ManifoldC2Alpha.ofSmooth A α hα1 φ₀
    let e₀ := ManifoldC0Alpha.exp ((-2 * t₀) • ManifoldC2Alpha.toC0Alpha A α hα1 u₀)
    HasStrictFDerivAt (fun u ↦ contOp hσ₁ A hα1 (t₀, u))
      ((ManifoldC0Alpha.mulCLM ((2 : ℝ) • e₀)).comp
        ((2⁻¹ : ℝ) • kahlerLaplaceCLM hτ₀ A hα1 +
          t₀ • ManifoldC2Alpha.toC0Alpha A α hα1))
      u₀ := by
  intro u₀ e₀
  have hv0 : volRatioSqOp hσ₁ A hα1 u₀ = e₀ := sub_eq_zero.1 hsol
  have h1 := hasStrictFDerivAt_volRatioSqOp hσ₁ A hα1 hτ₀
  rw [hv0] at h1
  have hexp_strict : HasStrictFDerivAt
      (fun u : ManifoldC2Alpha A α ↦
        ManifoldC0Alpha.exp ((-2 * t₀) • ManifoldC2Alpha.toC0Alpha A α hα1 u))
      ((ManifoldC0Alpha.mulCLM e₀).comp ((-2 * t₀) • ManifoldC2Alpha.toC0Alpha A α hα1)) u₀ :=
    (ManifoldC0Alpha.hasStrictFDerivAt_exp ((-2 * t₀) • ManifoldC2Alpha.toC0Alpha A α hα1 u₀)).comp
      u₀ (((-2 * t₀) • ManifoldC2Alpha.toC0Alpha A α hα1).hasStrictFDerivAt)
  have hsub := h1.sub hexp_strict
  have hlin_eq :
      (ManifoldC0Alpha.mulCLM e₀).comp (kahlerLaplaceCLM hτ₀ A hα1) -
      (ManifoldC0Alpha.mulCLM e₀).comp ((-2 * t₀) • ManifoldC2Alpha.toC0Alpha A α hα1) =
      (ManifoldC0Alpha.mulCLM ((2 : ℝ) • e₀)).comp
        ((2⁻¹ : ℝ) • kahlerLaplaceCLM hτ₀ A hα1 + t₀ • ManifoldC2Alpha.toC0Alpha A α hα1) := by
    ext1 h
    refine ManifoldC0Alpha.ext fun x ↦ ?_
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      ManifoldC0Alpha.mulCLM_apply, smul_apply, add_apply, ManifoldC0Alpha.sub_apply,
      ManifoldC0Alpha.mul_apply, ManifoldC0Alpha.smul_apply, ManifoldC0Alpha.add_apply]
    ring
  rwa [hlin_eq] at hsub

/-- **Bifurcation operator at `t = 1`** (for Step B): given Kähler–Einstein `σ₂` and a smooth
parameter family `ψ : (Fin k → ℝ) → ManifoldC0Alpha A α`,
`bifurcOp (t, c, w) = (1/2) volRatioSqQuot σ₂ (1 - t) w - q * expDiv (2 (1 - t) q)`
where `q = ψ c - t • w`. -/
def bifurcOp {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) {k : ℕ}
    (ψ : (Fin k → ℝ) → ManifoldC0Alpha A α)
    (p : ℝ × (Fin k → ℝ) × ManifoldC2Alpha A α) : ManifoldC0Alpha A α :=
  let t := p.1
  let c := p.2.1
  let w := p.2.2
  let q := ψ c - t • ManifoldC2Alpha.toC0Alpha A α hα1 w
  (2⁻¹ : ℝ) • volRatioSqQuot hσ₂ A hα1 (1 - t) w -
    q * ManifoldC0Alpha.expDiv ((2 * (1 - t)) • q)

theorem contDiff_bifurcOp {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) {k : ℕ}
    {ψ : (Fin k → ℝ) → ManifoldC0Alpha A α} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (bifurcOp hσ₂ A hα1 ψ) := by
  unfold bifurcOp
  have h1mt : ContDiff ℝ ∞ (fun p : ℝ × (Fin k → ℝ) × ManifoldC2Alpha A α ↦ 1 - p.1) :=
    contDiff_const.sub contDiff_fst
  have hq : ContDiff ℝ ∞ (fun p : ℝ × (Fin k → ℝ) × ManifoldC2Alpha A α ↦
      ψ p.2.1 - p.1 • ManifoldC2Alpha.toC0Alpha A α hα1 p.2.2) :=
    (hψ.comp (contDiff_fst.comp contDiff_snd)).sub
      (ContDiff.smul (f := fun p : ℝ × (Fin k → ℝ) × ManifoldC2Alpha A α ↦ p.1) contDiff_fst
        (g := fun p : ℝ × (Fin k → ℝ) × ManifoldC2Alpha A α ↦
          ManifoldC2Alpha.toC0Alpha A α hα1 p.2.2)
        ((ManifoldC2Alpha.toC0Alpha A α hα1).contDiff.comp (contDiff_snd.comp contDiff_snd)))
  refine (((contDiff_volRatioSqQuot hσ₂ A hα1).comp
    (h1mt.prodMk (contDiff_snd.comp contDiff_snd))).const_smul _).sub ?_
  exact ManifoldC0Alpha.contDiff_mul hq
    (ManifoldC0Alpha.contDiff_expDiv.comp ((contDiff_const.mul h1mt).smul hq))

/-- At `t = 1`, `bifurcOp (1, c, w)` simplifies to the linear-in-`w` operator
`(1/2) Δ_{σ₂} w + w - ψ c`. -/
theorem bifurcOp_one [T2Space M] {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) {k : ℕ}
    (ψ : (Fin k → ℝ) → ManifoldC0Alpha A α) (c : Fin k → ℝ) (w : ManifoldC2Alpha A α) :
    bifurcOp hσ₂ A hα1 ψ (1, c, w) =
      ((2⁻¹ : ℝ) • kahlerLaplaceCLM hσ₂ A hα1 w + ManifoldC2Alpha.toC0Alpha A α hα1 w) - ψ c := by
  simp only [bifurcOp, sub_self, mul_zero, zero_smul, one_smul, ManifoldC0Alpha.expDiv_zero,
    ManifoldC0Alpha.mul_one', volRatioSqQuot_zero]
  abel

/-- Strict partial Fréchet derivative of `bifurcOp` with respect to `(c, w)` at `(1, 0, w₀)`:
`(δc, δw) ↦ ((1/2) Δ_{σ₂} δw + δw) - Dψ₀ δc`. -/
theorem hasStrictFDerivAt_bifurcOp_snd_at_one [T2Space M]
    {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) {k : ℕ}
    {ψ : (Fin k → ℝ) → ManifoldC0Alpha A α}
    {Dψ₀ : (Fin k → ℝ) →L[ℝ] ManifoldC0Alpha A α}
    (hDψ₀ : HasStrictFDerivAt ψ Dψ₀ 0) (w₀ : ManifoldC2Alpha A α) :
    HasStrictFDerivAt (fun cw : (Fin k → ℝ) × ManifoldC2Alpha A α ↦
        bifurcOp hσ₂ A hα1 ψ (1, cw.1, cw.2))
      ((((2⁻¹ : ℝ) • kahlerLaplaceCLM hσ₂ A hα1 + ManifoldC2Alpha.toC0Alpha A α hα1).comp
          (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (ManifoldC2Alpha A α))) -
        Dψ₀.comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (ManifoldC2Alpha A α)))
      (0, w₀) := by
  have hfun : (fun cw : (Fin k → ℝ) × ManifoldC2Alpha A α ↦
      bifurcOp hσ₂ A hα1 ψ (1, cw.1, cw.2)) =
      fun cw ↦ (((2⁻¹ : ℝ) • kahlerLaplaceCLM hσ₂ A hα1 +
        ManifoldC2Alpha.toC0Alpha A α hα1) cw.2) - ψ cw.1 :=
    funext fun cw ↦ bifurcOp_one hσ₂ A hα1 ψ cw.1 cw.2
  rw [hfun]
  have h1 : HasStrictFDerivAt (fun cw : (Fin k → ℝ) × ManifoldC2Alpha A α ↦
      (((2⁻¹ : ℝ) • kahlerLaplaceCLM hσ₂ A hα1 + ManifoldC2Alpha.toC0Alpha A α hα1) cw.2))
      ((((2⁻¹ : ℝ) • kahlerLaplaceCLM hσ₂ A hα1 + ManifoldC2Alpha.toC0Alpha A α hα1).comp
        (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (ManifoldC2Alpha A α)))) (0, w₀) :=
    (((2⁻¹ : ℝ) • kahlerLaplaceCLM hσ₂ A hα1 + ManifoldC2Alpha.toC0Alpha A α hα1).comp
      (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (ManifoldC2Alpha A α))).hasStrictFDerivAt
  have h2 : HasStrictFDerivAt (fun cw : (Fin k → ℝ) × ManifoldC2Alpha A α ↦ ψ cw.1)
      (Dψ₀.comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (ManifoldC2Alpha A α))) (0, w₀) :=
    hDψ₀.comp (0, w₀)
      (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (ManifoldC2Alpha A α)).hasStrictFDerivAt
  exact h1.sub h2

/-- For `t ≠ 1`, `bifurcOp (t, c, w) = 0` is equivalent to the exact squared Monge–Ampère
identity `volRatioSqOp σ₂ ((1 - t) • w) = exp (2 (1 - t) (ψ c - t • toC0Alpha w))`. -/
theorem bifurcOp_eq_zero_iff {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) {k : ℕ}
    (ψ : (Fin k → ℝ) → ManifoldC0Alpha A α) {t : ℝ} (ht : t ≠ 1)
    (c : Fin k → ℝ) (w : ManifoldC2Alpha A α) :
    bifurcOp hσ₂ A hα1 ψ (t, c, w) = 0 ↔
      volRatioSqOp hσ₂ A hα1 ((1 - t) • w) =
        ManifoldC0Alpha.exp
          ((2 * (1 - t)) • (ψ c - t • ManifoldC2Alpha.toC0Alpha A α hα1 w)) := by
  set q := ψ c - t • ManifoldC2Alpha.toC0Alpha A α hα1 w
  have h2ne : (2 * (1 - t) : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.2 ht.symm)
  have hmul_eq : (2 * (1 - t)) • bifurcOp hσ₂ A hα1 ψ (t, c, w) =
      volRatioSqOp hσ₂ A hα1 ((1 - t) • w) - ManifoldC0Alpha.exp ((2 * (1 - t)) • q) := by
    rw [bifurcOp, smul_sub, smul_smul,
      show (2 * (1 - t)) * (2⁻¹ : ℝ) = 1 - t from by ring,
      ← ManifoldC0Alpha.smul_mul_assoc', ManifoldC0Alpha.mul_expDiv ((2 * (1 - t)) • q),
      volRatioSqOp_smul_eq hσ₂ A hα1 (1 - t) w]
    abel
  constructor
  · intro h0
    rw [h0, smul_zero] at hmul_eq
    exact sub_eq_zero.1 hmul_eq.symm
  · intro heq
    have h0 : (2 * (1 - t)) • bifurcOp hσ₂ A hα1 ψ (t, c, w) = 0 := by
      rw [hmul_eq, heq, sub_self]
    exact (smul_eq_zero.1 h0).resolve_left h2ne

end ContinuityAndBifurcation

end BandoMabuchi
end TauCeti

end
