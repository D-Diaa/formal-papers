module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.SobolevGraph
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.WeakDerivative
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.Slobodeckij

import PaperLib.Analysis.LipschitzMaxwellRegularity.GraphCurlModel
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.LineDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Local Lipschitz Graph Piola Reflection for $\mathbf{H}(\mathrm{curl})$

This module constructs the local reflection extension operator for $\mathbf{H}(\mathrm{curl})$
vector fields supported near the origin in a Lipschitz graph cylinder
$\mathcal{C}_+ = \{y \in \mathcal{C}_3(r_0, M) : \psi(y') < y_2\}$. Using the involutive graph
reflection $R(y', y_2) = (y', 2\psi(y') - y_2)$ and its a.e. Jacobian matrix $J(y')$, the
1-form pullback / 2-form pushforward extension
$$
  \tilde u(y) = J(y')^T u(R(y)), \qquad \tilde g(y) = -J(y') g(R(y)) \quad (y_2 < \psi(y'))
$$
preserves the distributional curl relation on all of $\mathbb{R}^3$ (proved via upward-shifted
bump mollifications $\tilde\psi_n = \rho_n \star \psi + 2 M r_{\mathrm{out}}(\rho_n)$ and smooth
boundary cutoffs, avoiding any tangential trace theory) with explicit $L^2$ operator norm
controlled by $3 + 4M$.

## Main declarations

* `MeasureTheory.exists_graph_hCurl_extension`: local $\mathbf{H}(\mathrm{curl})$ extension from a
  Lipschitz epigraph cylinder to all of $\mathbb{R}^3$.
-/

@[expose] public section

namespace MeasureTheory

section GraphCurlReflection

open ContinuousLinearMap Filter Metric Set
open scoped ContDiff Convolution ENNReal InnerProductSpace Matrix NNReal Topology

/-! ### Smooth Upper-Profile Distributional Pairing Identity -/

private lemma hasCompactSupport_classicalCurlVec3C {Φ : Euclid3 → Vec3C}
    (hcs : HasCompactSupport Φ) : HasCompactSupport (classicalCurlVec3C Φ) :=
  HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx ↦ by
    by_contra hnot
    have hpd (k j : Fin 3) :
        fderiv ℝ (fun y ↦ (Φ y).ofLp j) x (EuclideanSpace.single k 1) = 0 := by
      have hsub : Function.support (fun y ↦ (Φ y).ofLp j) ⊆ Function.support Φ := fun y hy h0 ↦
        Function.mem_support.mp hy (by simp [h0])
      have hnotj : x ∉ tsupport (fun y ↦ (Φ y).ofLp j) := fun hm ↦ hnot (closure_mono hsub hm)
      rw [fderiv_of_notMem_tsupport ℝ hnotj]; rfl
    refine hx ?_
    ext j; fin_cases j
    · simp [classicalCurlVec3C_apply_zero, hpd]
    · simp [classicalCurlVec3C_apply_one, hpd]
    · simp [classicalCurlVec3C_apply_two, hpd]

private lemma integrable_inner_of_memLp {μ : Measure Euclid3} {f g : Euclid3 → Vec3C}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℂ) μ :=
  (L2.integrable_inner (hf.toLp f) (hg.toLp g)).congr
    ((hf.coeFn_toLp.and hg.coeFn_toLp).mono fun _ ⟨h1, h2⟩ ↦ by simp [h1, h2])

private lemma norm_euclideanSpace_single_one {m : ℕ} (j : Fin m) :
    ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
  rw [PiLp.norm_single 2 (fun _ : Fin m ↦ ℝ), norm_one]

private lemma tendsto_realMatrixActVec3C_reflMat {a₀ a₁ : ℕ → ℝ} {l₀ l₁ : ℝ} {v : ℕ → Vec3C}
    {lv : Vec3C} (ha₀ : Tendsto a₀ atTop (𝓝 l₀)) (ha₁ : Tendsto a₁ atTop (𝓝 l₁))
    (hv : Tendsto v atTop (𝓝 lv)) :
    Tendsto (fun n ↦ realMatrixActVec3C (reflMat (a₀ n) (a₁ n)) (v n)) atTop
      (𝓝 (realMatrixActVec3C (reflMat l₀ l₁) lv)) := by
  change Tendsto
    (WithLp.toLp 2 ∘ fun n j ↦ (realMatrixActVec3C (reflMat (a₀ n) (a₁ n)) (v n)).ofLp j)
    atTop (𝓝 (WithLp.toLp 2 fun j ↦ (realMatrixActVec3C (reflMat l₀ l₁) lv).ofLp j))
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun j ↦ ?_)
  fin_cases j
  · simp only [Fin.zero_eta, (reflMat_act_apply _ _ _).1]
    exact ((EuclideanSpace.proj (0 : Fin 3) : Vec3C →L[ℂ] ℂ).continuous.tendsto _).comp hv
  · simp only [Fin.mk_one, (reflMat_act_apply _ _ _).2.1]
    exact ((EuclideanSpace.proj (1 : Fin 3) : Vec3C →L[ℂ] ℂ).continuous.tendsto _).comp hv
  · simp only [Fin.reduceFinMk, (reflMat_act_apply _ _ _).2.2]
    have h0 := ((EuclideanSpace.proj (0 : Fin 3) : Vec3C →L[ℂ] ℂ).continuous.tendsto _).comp hv
    have h1 := ((EuclideanSpace.proj (1 : Fin 3) : Vec3C →L[ℂ] ℂ).continuous.tendsto _).comp hv
    have h2 := ((EuclideanSpace.proj (2 : Fin 3) : Vec3C →L[ℂ] ℂ).continuous.tendsto _).comp hv
    have hc0 := (Complex.ofRealCLM.continuous.tendsto _).comp (ha₀.const_mul 2)
    have hc1 := (Complex.ofRealCLM.continuous.tendsto _).comp (ha₁.const_mul 2)
    simpa using ((hc0.mul h0).add (hc1.mul h1)).sub h2

private lemma tendsto_realMatrixActVec3C_reflMat_transpose {a₀ a₁ : ℕ → ℝ} {l₀ l₁ : ℝ}
    {v : ℕ → Vec3C} {lv : Vec3C} (ha₀ : Tendsto a₀ atTop (𝓝 l₀)) (ha₁ : Tendsto a₁ atTop (𝓝 l₁))
    (hv : Tendsto v atTop (𝓝 lv)) :
    Tendsto (fun n ↦ realMatrixActVec3C (reflMat (a₀ n) (a₁ n))ᵀ (v n)) atTop
      (𝓝 (realMatrixActVec3C (reflMat l₀ l₁)ᵀ lv)) := by
  change Tendsto
    (WithLp.toLp 2 ∘ fun n j ↦ (realMatrixActVec3C (reflMat (a₀ n) (a₁ n))ᵀ (v n)).ofLp j)
    atTop (𝓝 (WithLp.toLp 2 fun j ↦ (realMatrixActVec3C (reflMat l₀ l₁)ᵀ lv).ofLp j))
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun j ↦ ?_)
  fin_cases j
  · simp only [Fin.zero_eta, (reflMat_transpose_act_apply _ _ _).1]
    have h0 := ((EuclideanSpace.proj (0 : Fin 3) : Vec3C →L[ℂ] ℂ).continuous.tendsto _).comp hv
    have h2 := ((EuclideanSpace.proj (2 : Fin 3) : Vec3C →L[ℂ] ℂ).continuous.tendsto _).comp hv
    have hc0 := (Complex.ofRealCLM.continuous.tendsto _).comp (ha₀.const_mul 2)
    simpa using h0.add (hc0.mul h2)
  · simp only [Fin.mk_one, (reflMat_transpose_act_apply _ _ _).2.1]
    have h1 := ((EuclideanSpace.proj (1 : Fin 3) : Vec3C →L[ℂ] ℂ).continuous.tendsto _).comp hv
    have h2 := ((EuclideanSpace.proj (2 : Fin 3) : Vec3C →L[ℂ] ℂ).continuous.tendsto _).comp hv
    have hc1 := (Complex.ofRealCLM.continuous.tendsto _).comp (ha₁.const_mul 2)
    simpa using h1.add (hc1.mul h2)
  · simp only [Fin.reduceFinMk, (reflMat_transpose_act_apply _ _ _).2.2]
    exact (((EuclideanSpace.proj (2 : Fin 3) : Vec3C →L[ℂ] ℂ).continuous.tendsto _).comp hv).neg

private lemma continuous_realMatrixActVec3C_reflMat {α : Type*} [TopologicalSpace α]
    {a₀ a₁ : α → ℝ} {v : α → Vec3C}
    (ha₀ : Continuous a₀) (ha₁ : Continuous a₁) (hv : Continuous v) :
    Continuous (fun x ↦ realMatrixActVec3C (reflMat (a₀ x) (a₁ x)) (v x)) := by
  change Continuous
    (WithLp.toLp 2 ∘ fun x j ↦ (realMatrixActVec3C (reflMat (a₀ x) (a₁ x)) (v x)).ofLp j)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).comp (continuous_pi fun j ↦ ?_)
  fin_cases j
  · simp only [Fin.zero_eta, (reflMat_act_apply _ _ _).1]
    exact (EuclideanSpace.proj (0 : Fin 3) : Vec3C →L[ℂ] ℂ).continuous.comp hv
  · simp only [Fin.mk_one, (reflMat_act_apply _ _ _).2.1]
    exact (EuclideanSpace.proj (1 : Fin 3) : Vec3C →L[ℂ] ℂ).continuous.comp hv
  · simp only [Fin.reduceFinMk, (reflMat_act_apply _ _ _).2.2]
    have hc0 : Continuous (fun x ↦ (2 : ℂ) * (a₀ x : ℂ)) :=
      continuous_const.mul (Complex.ofRealCLM.continuous.comp ha₀)
    have hc1 : Continuous (fun x ↦ (2 : ℂ) * (a₁ x : ℂ)) :=
      continuous_const.mul (Complex.ofRealCLM.continuous.comp ha₁)
    exact ((hc0.mul ((EuclideanSpace.proj 0 : Vec3C →L[ℂ] ℂ).continuous.comp hv)).add
      (hc1.mul ((EuclideanSpace.proj 1 : Vec3C →L[ℂ] ℂ).continuous.comp hv))).sub
        ((EuclideanSpace.proj 2 : Vec3C →L[ℂ] ℂ).continuous.comp hv)

/-- For a smooth upper approximation `φ > ψ` keeping `graphRefl φ '' tsupport Φ ⊆ boundaryCylinder`,
cutting off `Ξ = Φ - J_φᵀ (Φ ∘ R_φ)` away from `{y₂ = φ(y')}` and passing to the limit yields
the distributional pairing identity on `{y ∈ Cpos : φ(y') < y₂}`. -/
private lemma smooth_profile_pairing_identity {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    {ψ φ : Euclid2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hgt : ∀ y' : Euclid2, ψ y' < φ y')
    {u g : Euclid3 → Vec3C}
    (hu : MemLp u 2 (volume.restrict (graphEpigraph r₀ M ψ)))
    (hg : MemLp g 2 (volume.restrict (graphEpigraph r₀ M ψ)))
    (hcurl : HasWeakCurlOn (graphEpigraph r₀ M ψ) u g)
    {Φ : Euclid3 → Vec3C} (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ)
    (hΦ_sub : tsupport Φ ⊆ boundaryCylinder 3 r₀ M)
    (hΦR_sub : graphRefl φ '' tsupport Φ ⊆ boundaryCylinder 3 r₀ M) :
    (∫ x in graphEpigraph r₀ M ψ,
      Set.indicator {y : Euclid3 | φ (tangentialCoord y) < verticalCoord y}
        (fun y ↦ ⟪u y, classicalCurlVec3C Φ y +
          realMatrixActVec3C
            (reflMat (smoothPartial2D 0 φ (tangentialCoord y))
              (smoothPartial2D 1 φ (tangentialCoord y)))
            (classicalCurlVec3C Φ (graphRefl φ y))⟫_ℂ) x) =
    (∫ x in graphEpigraph r₀ M ψ,
      Set.indicator {y : Euclid3 | φ (tangentialCoord y) < verticalCoord y}
        (fun y ↦ ⟪g y, Φ y - smoothReflPullback φ Φ y⟫_ℂ) x) := by
  let Cpos : Set Euclid3 := graphEpigraph r₀ M ψ
  have hfin : IsFiniteMeasure (volume.restrict Cpos) := isFiniteMeasure_graphEpigraph hr₀ hM ψ
  have hu_int : Integrable (fun x ↦ ‖u x‖) (volume.restrict Cpos) :=
    (hu.integrable one_le_two).norm
  have hg_int : Integrable (fun x ↦ ‖g x‖) (volume.restrict Cpos) :=
    (hg.integrable one_le_two).norm
  let Ξ : Euclid3 → Vec3C := fun x ↦ Φ x - smoothReflPullback φ Φ x
  have hΞ_cd : ContDiff ℝ ∞ Ξ := hΦ_cd.sub (contDiff_smoothReflPullback hφ hΦ_cd)
  have hK_cpt : IsCompact (tsupport Φ ∪ graphRefl φ '' tsupport Φ) :=
    hΦ_cs.isCompact.union (hΦ_cs.isCompact.image (continuous_graphRefl hφ.continuous))
  have hΞ_supp : tsupport Ξ ⊆ tsupport Φ ∪ graphRefl φ '' tsupport Φ := by
    refine closure_minimal (fun x hx ↦ ?_) hK_cpt.isClosed
    by_contra hnot
    rw [mem_union, not_or] at hnot
    have h1 : Φ x = 0 := image_eq_zero_of_notMem_tsupport hnot.1
    have hRnot : graphRefl φ x ∉ tsupport Φ := fun hmem ↦
      hnot.2 ⟨graphRefl φ x, hmem, graphRefl_involutive φ x⟩
    have h2 : Φ (graphRefl φ x) = 0 := image_eq_zero_of_notMem_tsupport hRnot
    exact hx (by simp [Ξ, smoothReflPullback_apply, h1, h2, realMatrixActVec3C_zero])
  have hΞ_cs : HasCompactSupport Ξ :=
    HasCompactSupport.of_support_subset_isCompact hK_cpt ((subset_tsupport _).trans hΞ_supp)
  have hΞ_cyl : tsupport Ξ ⊆ boundaryCylinder 3 r₀ M :=
    hΞ_supp.trans (union_subset hΦ_sub hΦR_sub)
  have hcurl_Ξ (x : Euclid3) :
      classicalCurlVec3C Ξ x =
        classicalCurlVec3C Φ x +
          realMatrixActVec3C
            (reflMat (smoothPartial2D 0 φ (tangentialCoord x))
              (smoothPartial2D 1 φ (tangentialCoord x)))
            (classicalCurlVec3C Φ (graphRefl φ x)) := by
    rw [classicalCurlVec3C_sub_smooth hΦ_cd (contDiff_smoothReflPullback hφ hΦ_cd) x,
      classicalCurlVec3C_smoothReflPullback hφ hΦ_cd x, sub_neg_eq_add]
  let W : Euclid3 → Vec3C := fun x ↦ crossVec3C (graphNormalVec φ (tangentialCoord x)) (Ξ x)
  have hN_cd : ContDiff ℝ ∞ (fun x : Euclid3 ↦ graphNormalVec φ (tangentialCoord x)) := by
    refine contDiff_piLp' 2 fun j ↦ ?_
    fin_cases j
    · exact (Complex.ofRealCLM.contDiff.comp (contDiff_smoothPartial2D_tangential 0 hφ)).neg
    · exact (Complex.ofRealCLM.contDiff.comp (contDiff_smoothPartial2D_tangential 1 hφ)).neg
    · exact contDiff_const
  have hW_cd : ContDiff ℝ ∞ W := by
    have hNj (j : Fin 3) :
        ContDiff ℝ ∞ (fun x : Euclid3 ↦ graphNormalVec φ (tangentialCoord x) j) :=
      ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hN_cd
    have hΞj (j : Fin 3) : ContDiff ℝ ∞ (fun x ↦ Ξ x j) :=
      ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hΞ_cd
    refine contDiff_piLp' 2 fun j ↦ ?_
    fin_cases j
    · exact ((hNj 1).mul (hΞj 2)).sub ((hNj 2).mul (hΞj 1))
    · exact ((hNj 2).mul (hΞj 0)).sub ((hNj 0).mul (hΞj 2))
    · exact ((hNj 0).mul (hΞj 1)).sub ((hNj 1).mul (hΞj 0))
  have hW_cs : HasCompactSupport W :=
    HasCompactSupport.of_support_subset_isCompact hΞ_cs.isCompact fun x hx ↦ by
      by_contra hnot
      have h0 : Ξ x = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hx (by simp [W, h0])
  obtain ⟨L_W, hLW⟩ := (hW_cd.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hW_cs.fderiv ℝ)
  have hLW_nn : 0 ≤ max L_W 0 := le_max_right _ _
  have hW_lip (x : Euclid3) (hx : φ (tangentialCoord x) < verticalCoord x) :
      ‖W x‖ ≤ max L_W 0 * (verticalCoord x - φ (tangentialCoord x)) := by
    let xb : Euclid3 := @euclideanSplitJoin 3 (tangentialCoord x) (φ (tangentialCoord x))
    have hWxb : W xb = 0 := by
      dsimp only [W]
      exact crossVec3C_graphNormalVec_eq_zero_on_graph φ Φ (x := xb) (by simp [xb])
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (C := max L_W 0)
      (fun y _ ↦ hW_cd.differentiable (by simp) y)
      (fun y _ ↦ (hLW y).trans (le_max_left L_W 0)) (mem_univ xb) (mem_univ x)
    have hdist : ‖x - xb‖ = verticalCoord x - φ (tangentialCoord x) := by
      have hsub : x - xb =
          @euclideanSplitJoin 3 (0 : Euclid2) (verticalCoord x - φ (tangentialCoord x)) := by
        ext i
        have := euclideanSplitJoin_tangentialCoord_verticalCoord x
        conv_lhs => rw [← this]
        simp only [xb, PiLp.sub_apply, euclideanSplitJoin_apply, PiLp.zero_apply]
        split_ifs <;> ring
      rw [hsub, ← sq_eq_sq₀ (norm_nonneg _) (by linarith),
        norm_sq_euclideanSplitJoin (by omega : 0 < 3), norm_zero, zero_pow two_ne_zero, zero_add]
    rwa [hWxb, sub_zero, hdist] at hmv
  obtain ⟨C_st, hCst_nn, hCst⟩ := exists_bound_deriv_smoothTransition
  obtain ⟨B_curl, hBcurl⟩ :=
    (contDiff_classicalCurlVec3C hΞ_cd).continuous.bounded_above_of_compact_support
      (hasCompactSupport_classicalCurlVec3C hΞ_cs)
  obtain ⟨B_Ξ, hBΞ⟩ := hΞ_cd.continuous.bounded_above_of_compact_support hΞ_cs
  let χ (k : ℕ) (x : Euclid3) : ℝ :=
    Real.smoothTransition ((k + 1 : ℝ) * (verticalCoord x - φ (tangentialCoord x)) - 1)
  have hχ_cd (k : ℕ) : ContDiff ℝ ∞ (χ k) := by
    have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := ⊤)
    have harg : ContDiff ℝ ∞ (fun x : Euclid3 ↦
        (k + 1 : ℝ) * (verticalCoord x - φ (tangentialCoord x)) - 1) := by
      have heq : (fun x : Euclid3 ↦
          (k + 1 : ℝ) * (verticalCoord x - φ (tangentialCoord x)) - 1) =
          fun x ↦ (k + 1 : ℝ) * (verticalCLM x - φ (tangentialCLM x)) - 1 :=
        funext fun x ↦ by simp [tangentialCLM_apply, verticalCLM_apply]
      rw [heq]
      exact (contDiff_const.mul (verticalCLM.contDiff.sub (hφ.comp tangentialCLM.contDiff))).sub
        contDiff_const
    exact hst.comp harg
  have hχ_grad (k : ℕ) (x : Euclid3) :
      (WithLp.toLp 2 fun j : Fin 3 ↦ (partialDerivReal j (χ k) x : ℂ)) =
        (((k + 1 : ℝ) * deriv Real.smoothTransition
          ((k + 1 : ℝ) * (verticalCoord x - φ (tangentialCoord x)) - 1) : ℝ) : ℂ) •
          graphNormalVec φ (tangentialCoord x) := by
    let g_arg : Euclid3 → ℝ := fun y ↦
      (k + 1 : ℝ) * (verticalCLM y - φ (tangentialCLM y)) - 1
    have hg_fderiv : HasFDerivAt g_arg
        ((k + 1 : ℝ) • (verticalCLM - (fderiv ℝ φ (tangentialCoord x)).comp tangentialCLM)) x :=
      ((verticalCLM.hasFDerivAt.sub
        ((hφ.differentiable (by simp) (tangentialCoord x)).hasFDerivAt.comp x
          tangentialCLM.hasFDerivAt)).const_mul (k + 1 : ℝ)).sub_const 1
    have hst_d : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (g_arg x)) (g_arg x) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) (g_arg x)).hasDerivAt
    have hχ_eq : χ k = Real.smoothTransition ∘ g_arg :=
      funext fun y ↦ by simp [χ, g_arg, tangentialCLM_apply, verticalCLM_apply]
    have hχ_fd : fderiv ℝ (χ k) x =
        (deriv Real.smoothTransition (g_arg x) * (k + 1 : ℝ)) •
          (verticalCLM - (fderiv ℝ φ (tangentialCoord x)).comp tangentialCLM) := by
      rw [hχ_eq, (hst_d.comp_hasFDerivAt x hg_fderiv).fderiv, smul_smul]
    have hg_val : g_arg x = (k + 1 : ℝ) * (verticalCoord x - φ (tangentialCoord x)) - 1 := by
      simp [g_arg, tangentialCLM_apply, verticalCLM_apply]
    have hN := graphNormalVec_apply φ (tangentialCoord x)
    ext j; fin_cases j
    · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, partialDerivReal_apply, hχ_fd,
        _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
        verticalCLM_single_zero, tangentialCLM_single_zero, zero_sub, hg_val, hN.1]
      rw [← smoothPartial2D_apply 0 φ (tangentialCoord x)]
      push_cast; ring
    · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, partialDerivReal_apply, hχ_fd,
        _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
        verticalCLM_single_one, tangentialCLM_single_one, zero_sub, hg_val, hN.2.1]
      rw [← smoothPartial2D_apply 1 φ (tangentialCoord x)]
      push_cast; ring
    · simp only [Fin.reduceFinMk, PiLp.smul_apply, smul_eq_mul, partialDerivReal_apply, hχ_fd,
        _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
        verticalCLM_single_two, tangentialCLM_single_two, map_zero, sub_zero, hg_val, hN.2.2]
      push_cast; ring
  have hpair (k : ℕ) :
      (∫ x in Cpos, ⟪u x, classicalCurlVec3C (fun y ↦ (χ k y : ℂ) • Ξ y) x⟫_ℂ) =
      (∫ x in Cpos, ⟪g x, (χ k x : ℂ) • Ξ x⟫_ℂ) := by
    refine hcurl.2.2 (fun y ↦ (χ k y : ℂ) • Ξ y) ?_
    refine isSmoothCompactVec3TestOn_of_contDiff_tsupport
      ((Complex.ofRealCLM.contDiff.comp (hχ_cd k)).smul hΞ_cd)
      (HasCompactSupport.of_support_subset_isCompact hΞ_cs.isCompact fun x hx ↦
        subset_tsupport _ fun h0 ↦ hx (by simp [h0])) ?_
    have hcl_half : IsClosed
        {y : Euclid3 | φ (tangentialCoord y) + 1 / (k + 1 : ℝ) ≤ verticalCoord y} :=
      isClosed_le ((hφ.continuous.comp tangentialCLM.continuous).add continuous_const)
        (continuous_verticalCoord 3)
    have hsub_half : tsupport (fun y ↦ (χ k y : ℂ) • Ξ y) ⊆
        {y : Euclid3 | φ (tangentialCoord y) + 1 / (k + 1 : ℝ) ≤ verticalCoord y} := by
      refine closure_minimal (fun y hy ↦ ?_) hcl_half
      have hχne : χ k y ≠ 0 := fun h0 ↦ Function.mem_support.mp hy (by simp [h0])
      have hpos : 0 < (k + 1 : ℝ) * (verticalCoord y - φ (tangentialCoord y)) - 1 := by
        by_contra hle; exact hχne (Real.smoothTransition.zero_of_nonpos (not_lt.mp hle))
      have hkpos : (0 : ℝ) < k + 1 := by positivity
      have hdiv : 1 / (k + 1 : ℝ) < verticalCoord y - φ (tangentialCoord y) := by
        rw [div_lt_iff₀ hkpos]; linarith
      change φ (tangentialCoord y) + 1 / (k + 1 : ℝ) ≤ verticalCoord y
      linarith
    have hsub_cyl : tsupport (fun y ↦ (χ k y : ℂ) • Ξ y) ⊆ boundaryCylinder 3 r₀ M :=
      (closure_mono fun y hy ↦ Function.mem_support.mpr fun h0 ↦
        Function.mem_support.mp hy (by simp [h0])).trans hΞ_cyl
    intro y hy
    refine ⟨hsub_cyl hy, ?_⟩
    have h1 : φ (tangentialCoord y) + 1 / (k + 1 : ℝ) ≤ verticalCoord y := hsub_half hy
    have h2 := hgt (tangentialCoord y)
    have h3 : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    linarith
  have hcurl_smul (k : ℕ) (x : Euclid3) :
      classicalCurlVec3C (fun y ↦ (χ k y : ℂ) • Ξ y) x =
        (χ k x : ℂ) • classicalCurlVec3C Ξ x +
          (((k + 1 : ℝ) * deriv Real.smoothTransition
            ((k + 1 : ℝ) * (verticalCoord x - φ (tangentialCoord x)) - 1) : ℝ) : ℂ) • W x := by
    rw [classicalCurlVec3C_real_smul (hχ_cd k) hΞ_cd x, hχ_grad k x]
    congr 1; ext j; fin_cases j <;> simp [W, crossVec3C_apply_zero, crossVec3C_apply_one,
      crossVec3C_apply_two] <;> ring
  have hlhs_tendsto : Tendsto
      (fun k : ℕ ↦ ∫ x in Cpos, ⟪u x, classicalCurlVec3C (fun y ↦ (χ k y : ℂ) • Ξ y) x⟫_ℂ)
      atTop
      (𝓝 (∫ x in Cpos,
        Set.indicator {y : Euclid3 | φ (tangentialCoord y) < verticalCoord y}
          (fun y ↦ ⟪u y, classicalCurlVec3C Ξ y⟫_ℂ) x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖u x‖ * (max B_curl 0 + 2 * C_st * max L_W 0)) ?_ ?_ ?_ ?_
    · intro k
      exact hu.aestronglyMeasurable.inner
        (contDiff_classicalCurlVec3C ((Complex.ofRealCLM.contDiff.comp (hχ_cd k)).smul
          hΞ_cd)).continuous.aestronglyMeasurable
    · exact hu_int.mul_const _
    · intro k
      refine Eventually.of_forall fun x ↦ ?_
      rw [hcurl_smul k x]
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (Real.smoothTransition.le_one _)).trans ((hBcurl x).trans (le_max_left _ _))
      · let s : ℝ := (k + 1 : ℝ) * (verticalCoord x - φ (tangentialCoord x)) - 1
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        by_cases hs0 : s ≤ 0
        · rw [deriv_smoothTransition_eq_zero_of_nonpos hs0, mul_zero, abs_zero, zero_mul]
          positivity
        · by_cases hs1 : 1 ≤ s
          · rw [deriv_smoothTransition_eq_zero_of_one_le hs1, mul_zero, abs_zero, zero_mul]
            positivity
          · have hdiff_pos : 0 < verticalCoord x - φ (tangentialCoord x) := by
              have hkpos : (0 : ℝ) < k + 1 := by positivity
              have hsgt : 0 < s := lt_of_not_ge hs0
              nlinarith
            have hdiff_lt : (k + 1 : ℝ) * (verticalCoord x - φ (tangentialCoord x)) < 2 := by
              linarith [lt_of_not_ge hs1]
            have hWbd := hW_lip x (by linarith)
            have hdst : |deriv Real.smoothTransition s| ≤ C_st := by
              simpa [Real.norm_eq_abs] using hCst s
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < k + 1)]
            calc (k + 1 : ℝ) * |deriv Real.smoothTransition s| * ‖W x‖
                ≤ (k + 1 : ℝ) * C_st *
                    (max L_W 0 * (verticalCoord x - φ (tangentialCoord x))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hdst (by positivity)) hWbd
                    (norm_nonneg _) (by positivity)
              _ = ((k + 1 : ℝ) * (verticalCoord x - φ (tangentialCoord x))) *
                    (C_st * max L_W 0) := by ring
              _ ≤ 2 * (C_st * max L_W 0) :=
                  mul_le_mul_of_nonneg_right hdiff_lt.le (mul_nonneg hCst_nn hLW_nn)
              _ = 2 * C_st * max L_W 0 := by ring
    · refine Eventually.of_forall fun x ↦ ?_
      by_cases hx : φ (tangentialCoord x) < verticalCoord x
      · rw [Set.indicator_of_mem (show x ∈ {y : Euclid3 | φ (tangentialCoord y) < verticalCoord y}
          from hx)]
        have hev : ∀ᶠ k : ℕ in atTop,
            ⟪u x, classicalCurlVec3C (fun y ↦ (χ k y : ℂ) • Ξ y) x⟫_ℂ =
              ⟪u x, classicalCurlVec3C Ξ x⟫_ℂ := by
          obtain ⟨N, hN⟩ := exists_nat_gt (2 / (verticalCoord x - φ (tangentialCoord x)))
          filter_upwards [Filter.eventually_ge_atTop N] with k hk
          have hpos : 0 < verticalCoord x - φ (tangentialCoord x) := sub_pos.mpr hx
          have hge1 : 1 ≤ (k + 1 : ℝ) * (verticalCoord x - φ (tangentialCoord x)) - 1 := by
            have hkN : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
            have h2 : 2 < (k + 1 : ℝ) * (verticalCoord x - φ (tangentialCoord x)) := by
              have hlt : 2 / (verticalCoord x - φ (tangentialCoord x)) < k + 1 := by linarith
              rwa [div_lt_iff₀ hpos] at hlt
            linarith
          rw [hcurl_smul k x]
          dsimp only [χ]
          rw [Real.smoothTransition.one_of_one_le hge1,
            deriv_smoothTransition_eq_zero_of_one_le hge1]
          simp
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      · rw [Set.indicator_of_notMem
          (show x ∉ {y : Euclid3 | φ (tangentialCoord y) < verticalCoord y} from hx)]
        have hzero : ∀ k : ℕ, ⟪u x, classicalCurlVec3C (fun y ↦ (χ k y : ℂ) • Ξ y) x⟫_ℂ = 0 := by
          intro k
          have hle0 : (k + 1 : ℝ) * (verticalCoord x - φ (tangentialCoord x)) - 1 ≤ 0 := by
            have : verticalCoord x - φ (tangentialCoord x) ≤ 0 := sub_nonpos.mpr (not_lt.mp hx)
            nlinarith
          rw [hcurl_smul k x]
          dsimp only [χ]
          rw [Real.smoothTransition.zero_of_nonpos hle0,
            deriv_smoothTransition_eq_zero_of_nonpos hle0]
          simp
        simp_rw [hzero]
        exact tendsto_const_nhds
  have hrhs_tendsto : Tendsto
      (fun k : ℕ ↦ ∫ x in Cpos, ⟪g x, (χ k x : ℂ) • Ξ x⟫_ℂ)
      atTop
      (𝓝 (∫ x in Cpos,
        Set.indicator {y : Euclid3 | φ (tangentialCoord y) < verticalCoord y}
          (fun y ↦ ⟪g y, Ξ y⟫_ℂ) x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖g x‖ * max B_Ξ 0) ?_ ?_ ?_ ?_
    · intro k
      exact hg.aestronglyMeasurable.inner
        ((Complex.ofRealCLM.contDiff.comp (hχ_cd k)).smul hΞ_cd).continuous.aestronglyMeasurable
    · exact hg_int.mul_const _
    · intro k
      refine Eventually.of_forall fun x ↦ ?_
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (Real.smoothTransition.le_one _)).trans ((hBΞ x).trans (le_max_left _ _))
    · refine Eventually.of_forall fun x ↦ ?_
      by_cases hx : φ (tangentialCoord x) < verticalCoord x
      · rw [Set.indicator_of_mem (show x ∈ {y : Euclid3 | φ (tangentialCoord y) < verticalCoord y}
          from hx)]
        have hev : ∀ᶠ k : ℕ in atTop, ⟪g x, (χ k x : ℂ) • Ξ x⟫_ℂ = ⟪g x, Ξ x⟫_ℂ := by
          obtain ⟨N, hN⟩ := exists_nat_gt (2 / (verticalCoord x - φ (tangentialCoord x)))
          filter_upwards [Filter.eventually_ge_atTop N] with k hk
          have hpos : 0 < verticalCoord x - φ (tangentialCoord x) := sub_pos.mpr hx
          have hge1 : 1 ≤ (k + 1 : ℝ) * (verticalCoord x - φ (tangentialCoord x)) - 1 := by
            have hkN : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
            have hlt : 2 / (verticalCoord x - φ (tangentialCoord x)) < k + 1 := by linarith
            rw [div_lt_iff₀ hpos] at hlt; linarith
          dsimp only [χ]
          rw [Real.smoothTransition.one_of_one_le hge1]
          simp
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      · rw [Set.indicator_of_notMem
          (show x ∉ {y : Euclid3 | φ (tangentialCoord y) < verticalCoord y} from hx)]
        have hzero : ∀ k : ℕ, ⟪g x, (χ k x : ℂ) • Ξ x⟫_ℂ = 0 := by
          intro k
          have hle0 : (k + 1 : ℝ) * (verticalCoord x - φ (tangentialCoord x)) - 1 ≤ 0 := by
            have : verticalCoord x - φ (tangentialCoord x) ≤ 0 := sub_nonpos.mpr (not_lt.mp hx)
            nlinarith
          dsimp only [χ]
          rw [Real.smoothTransition.zero_of_nonpos hle0]
          simp
        simp_rw [hzero]
        exact tendsto_const_nhds
  have heq_lim := tendsto_nhds_unique
    (hlhs_tendsto.congr hpair) hrhs_tendsto
  refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).symm.trans heq_lim
  dsimp only [Set.indicator]
  split_ifs <;> simp [hcurl_Ξ]

/-! ### Mollifier Distance Bound and Limit Passage to Lipschitz Profile -/

private lemma abs_normed_convolution_sub_le {M : ℝ} (hM : 0 ≤ M) {ψ : Euclid2 → ℝ}
    (hψlip : ∀ a b : Euclid2, |ψ a - ψ b| ≤ M * ‖a - b‖)
    (ρ : ContDiffBump (0 : Euclid2)) (y' : Euclid2) :
    |(ρ.normed volume ⋆[lsmul ℝ ℝ, volume] ψ) y' - ψ y'| ≤ M * ρ.rOut := by
  have hψc : Continuous ψ :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M) fun a b ↦ by
      simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal M hM] using
        hψlip a b).continuous
  have hρc : Continuous (ρ.normed volume) := (ρ.contDiff_normed (n := 0)).continuous
  have h1 : Integrable (fun t : Euclid2 ↦ ρ.normed volume t * ψ (y' - t)) volume :=
    ρ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) hρc hψc.locallyIntegrable y'
  have h2 : Integrable (fun t : Euclid2 ↦ ρ.normed volume t * ψ y') volume :=
    (hρc.integrable_of_hasCompactSupport ρ.hasCompactSupport_normed).mul_const (ψ y')
  have hdiff : (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] ψ) y' - ψ y' =
      ∫ t : Euclid2, ρ.normed volume t * (ψ (y' - t) - ψ y') := by
    rw [convolution_def]
    simp only [lsmul_apply, smul_eq_mul]
    have hc : ψ y' = ∫ t : Euclid2, ρ.normed volume t * ψ y' := by
      rw [integral_mul_const, ρ.integral_normed, one_mul]
    conv_lhs => rw [hc]
    rw [← integral_sub h1 h2]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
  rw [hdiff, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hdom : Integrable (fun t : Euclid2 ↦ ρ.normed volume t * (M * ρ.rOut)) volume :=
    (hρc.integrable_of_hasCompactSupport ρ.hasCompactSupport_normed).mul_const _
  refine (integral_mono
    ((h1.sub h2).congr (Eventually.of_forall fun t ↦ by simp only [Pi.sub_apply]; ring)).norm hdom
    fun t ↦ ?_).trans ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ρ.nonneg_normed t)]
    by_cases ht : t ∈ Metric.ball (0 : Euclid2) ρ.rOut
    · rw [mem_ball_zero_iff] at ht
      have hlip := hψlip (y' - t) y'
      rw [sub_sub_cancel_left, norm_neg] at hlip
      exact mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left ht.le hM))
        (ρ.nonneg_normed t)
    · have h0 : ρ.normed volume t = 0 := by
        by_contra hne
        exact ht (by rwa [← ρ.support_normed_eq (μ := volume), Function.mem_support])
      simp [h0]
  · rw [integral_mul_const, ρ.integral_normed, one_mul]

private lemma lipschitz_profile_pairing_identity {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    {ψ : Euclid2 → ℝ} (hψ0 : ψ 0 = 0)
    (hψlip : ∀ a b : Euclid2, |ψ a - ψ b| ≤ M * ‖a - b‖)
    {u g : Euclid3 → Vec3C}
    (hu : MemLp u 2 (volume.restrict (graphEpigraph r₀ M ψ)))
    (hg : MemLp g 2 (volume.restrict (graphEpigraph r₀ M ψ)))
    (hcurl : HasWeakCurlOn (graphEpigraph r₀ M ψ) u g)
    {Φ : Euclid3 → Vec3C} (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ)
    (hΦ_sub : tsupport Φ ⊆
      {y : Euclid3 | ‖tangentialCoord y‖ < r₀ / 2 ∧ |verticalCoord y| < (M + 1) * r₀}) :
    (∫ x in graphEpigraph r₀ M ψ,
      ⟪u x, classicalCurlVec3C Φ x +
        realMatrixActVec3C
          (reflMat (lineDeriv ℝ ψ (tangentialCoord x) (EuclideanSpace.single 0 1))
            (lineDeriv ℝ ψ (tangentialCoord x) (EuclideanSpace.single 1 1)))
          (classicalCurlVec3C Φ (graphRefl ψ x))⟫_ℂ) =
    (∫ x in graphEpigraph r₀ M ψ,
      ⟪g x, Φ x -
        realMatrixActVec3C
          (reflMat (lineDeriv ℝ ψ (tangentialCoord x) (EuclideanSpace.single 0 1))
            (lineDeriv ℝ ψ (tangentialCoord x) (EuclideanSpace.single 1 1)))ᵀ
          (Φ (graphRefl ψ x))⟫_ℂ) := by
  let Cpos : Set Euclid3 := graphEpigraph r₀ M ψ
  have hfin : IsFiniteMeasure (volume.restrict Cpos) := isFiniteMeasure_graphEpigraph hr₀ hM ψ
  have hu_int : Integrable (fun x ↦ ‖u x‖) (volume.restrict Cpos) :=
    (hu.integrable one_le_two).norm
  have hg_int : Integrable (fun x ↦ ‖g x‖) (volume.restrict Cpos) :=
    (hg.integrable one_le_two).norm
  let K : ℝ≥0 := Real.toNNReal M
  have hK : LipschitzWith K ψ :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, K,
        Real.coe_toNNReal M hM.le] using hψlip a b
  let δ : ℝ := r₀ / (12 * M + 12)
  have hδ : 0 < δ := by positivity
  let ρ (n : ℕ) : ContDiffBump (0 : Euclid2) := ContDiffBump.shrinking hδ n
  let φ (n : ℕ) (y' : Euclid2) : ℝ :=
    ((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] ψ) y' + 2 * M * (ρ n).rOut
  have hφ_cd (n : ℕ) : ContDiff ℝ ∞ (φ n) :=
    ((ρ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) (ρ n).contDiff_normed
      hK.continuous.locallyIntegrable).add contDiff_const
  have hφ_dist (n : ℕ) (y' : Euclid2) :
      M * (ρ n).rOut ≤ φ n y' - ψ y' ∧ φ n y' - ψ y' ≤ 3 * M * (ρ n).rOut := by
    have hbd := abs_le.mp (abs_normed_convolution_sub_le hM.le hψlip (ρ n) y')
    constructor <;> dsimp only [φ] <;> linarith
  have hφ_gt (n : ℕ) (y' : Euclid2) : ψ y' < φ n y' := by
    have hrpos : 0 < (ρ n).rOut := (ρ n).rOut_pos
    have h1 := (hφ_dist n y').1
    nlinarith
  have hφ_cyl (n : ℕ) : graphRefl (φ n) '' tsupport Φ ⊆ boundaryCylinder 3 r₀ M := by
    rintro z ⟨y, hy, rfl⟩
    have hy2 := hΦ_sub hy
    rw [mem_boundaryCylinder, tangentialCoord_graphRefl, verticalCoord_graphRefl]
    refine ⟨by linarith [hy2.1], ?_⟩
    have hψ_bd : |ψ (tangentialCoord y)| ≤ M * (r₀ / 2) := by
      have h1 := hψlip (tangentialCoord y) 0
      rw [hψ0, sub_zero, sub_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hy2.1.le hM.le)
    have hrOut_le : (ρ n).rOut ≤ δ := by
      simp only [ρ, ContDiffBump.rOut_shrinking]
      exact div_le_self hδ.le (by linarith)
    have h6Mδ : 6 * M * δ ≤ r₀ / 2 := by
      dsimp only [δ]
      rw [show 6 * M * (r₀ / (12 * M + 12)) = (6 * M / (12 * M + 12)) * r₀ by ring]
      have hfrac : 6 * M / (12 * M + 12) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      nlinarith
    have hφ_sub := hφ_dist n (tangentialCoord y)
    have hφ_abs : |φ n (tangentialCoord y)| ≤ M * (r₀ / 2) + 3 * M * δ := by
      have htr : |φ n (tangentialCoord y)| ≤
          |φ n (tangentialCoord y) - ψ (tangentialCoord y)| + |ψ (tangentialCoord y)| := by
        simpa using abs_add_le (φ n (tangentialCoord y) - ψ (tangentialCoord y))
          (ψ (tangentialCoord y))
      have habs : |φ n (tangentialCoord y) - ψ (tangentialCoord y)| ≤ 3 * M * δ := by
        rw [abs_of_nonneg (by linarith [hφ_gt n (tangentialCoord y)])]
        exact hφ_sub.2.trans (by nlinarith)
      linarith
    have htot : |2 * φ n (tangentialCoord y) - verticalCoord y| ≤
        2 * |φ n (tangentialCoord y)| + |verticalCoord y| := by
      calc |2 * φ n (tangentialCoord y) - verticalCoord y|
          ≤ |2 * φ n (tangentialCoord y)| + |verticalCoord y| := abs_sub _ _
        _ = 2 * |φ n (tangentialCoord y)| + |verticalCoord y| := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    linarith [hy2.2]
  have hΦ_cyl : tsupport Φ ⊆ boundaryCylinder 3 r₀ M := fun y hy ↦ by
    have hy2 := hΦ_sub hy
    rw [mem_boundaryCylinder]
    exact ⟨by linarith [hy2.1], by nlinarith [hy2.2]⟩
  have hpair_n (n : ℕ) := smooth_profile_pairing_identity hr₀ hM (hφ_cd n) (hφ_gt n)
    hu hg hcurl hΦ_cd hΦ_cs hΦ_cyl (hφ_cyl n)
  have hp_eq (n : ℕ) (j : Fin 2) (y' : Euclid2) :
      smoothPartial2D j (φ n) y' =
        fderiv ℝ ((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] ψ) y' (EuclideanSpace.single j 1) := by
    rw [smoothPartial2D_apply]
    dsimp only [φ]
    rw [fderiv_add_const]
  have hp_bd (n : ℕ) (j : Fin 2) (y' : Euclid2) : |smoothPartial2D j (φ n) y'| ≤ M := by
    rw [hp_eq n j y', ← Real.norm_eq_abs]
    simpa only [K, Real.coe_toNNReal M hM.le, norm_euclideanSpace_single_one, mul_one] using
      hK.norm_fderiv_normed_convolution_apply_le (μ := volume) (ρ n) y' (EuclideanSpace.single j 1)
  have hp_ae (j : Fin 2) :
      ∀ᵐ x : Euclid3 ∂volume, Tendsto (fun n ↦ smoothPartial2D j (φ n) (tangentialCoord x)) atTop
        (𝓝 (lineDeriv ℝ ψ (tangentialCoord x) (EuclideanSpace.single j 1))) := by
    have h2d := hK.ae_tendsto_fderiv_normed_convolution_apply (μ := volume)
      (ContDiffBump.tendsto_rOut_shrinking hδ)
      (Eventually.of_forall fun n ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn hδ n).le)
      (EuclideanSpace.single j 1)
    filter_upwards [quasiMeasurePreserving_tangentialCoord.ae h2d] with x hx
    simpa only [hp_eq] using hx
  have hφ_tendsto (y' : Euclid2) : Tendsto (fun n ↦ φ n y') atTop (𝓝 (ψ y')) := by
    have h0 : Tendsto (fun n ↦ 3 * M * (ρ n).rOut) atTop (𝓝 0) := by
      simpa only [ρ, mul_zero] using (ContDiffBump.tendsto_rOut_shrinking hδ).const_mul (3 * M)
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hφ_gt n y').le)]
    have hNn := hN n hn
    have hrpos : 0 < (ρ n).rOut := (ρ n).rOut_pos
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNn
    linarith [(hφ_dist n y').2]
  have hR_tendsto (x : Euclid3) :
      Tendsto (fun n ↦ graphRefl (φ n) x) atTop (𝓝 (graphRefl ψ x)) := by
    have heq (n : ℕ) : graphRefl (φ n) x =
        splitJoinCLM (tangentialCLM x, 2 * φ n (tangentialCLM x) - verticalCLM x) :=
      graphRefl_eq_splitJoin (φ n) x
    simp_rw [heq]
    rw [graphRefl_eq_splitJoin ψ x]
    exact splitJoinCLM.continuous.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds
        (((hφ_tendsto (tangentialCLM x)).const_mul 2).sub tendsto_const_nhds))
  obtain ⟨B₁, hB₁⟩ :=
    (contDiff_classicalCurlVec3C hΦ_cd).continuous.bounded_above_of_compact_support
      (hasCompactSupport_classicalCurlVec3C hΦ_cs)
  obtain ⟨B₂, hB₂⟩ := hΦ_cd.continuous.bounded_above_of_compact_support hΦ_cs
  have hcurlΦ_cont : Continuous (classicalCurlVec3C Φ) :=
    (contDiff_classicalCurlVec3C hΦ_cd).continuous
  have hCpos_open : IsOpen Cpos := by
    have hcyl_open : IsOpen (boundaryCylinder 3 r₀ M) := by
      rw [boundaryCylinder_def]
      exact (isOpen_lt (continuous_norm.comp tangentialCLM.continuous) continuous_const).inter
        (isOpen_lt (continuous_abs.comp (continuous_verticalCoord 3)) continuous_const)
    exact hcyl_open.inter (isOpen_lt (hK.continuous.comp tangentialCLM.continuous)
      (continuous_verticalCoord 3))
  have hlhs_lim : Tendsto
      (fun n : ℕ ↦ ∫ x in Cpos,
        Set.indicator {y : Euclid3 | φ n (tangentialCoord y) < verticalCoord y}
          (fun y ↦ ⟪u y, classicalCurlVec3C Φ y +
            realMatrixActVec3C
              (reflMat (smoothPartial2D 0 (φ n) (tangentialCoord y))
                (smoothPartial2D 1 (φ n) (tangentialCoord y)))
              (classicalCurlVec3C Φ (graphRefl (φ n) y))⟫_ℂ) x)
      atTop
      (𝓝 (∫ x in Cpos,
        ⟪u x, classicalCurlVec3C Φ x +
          realMatrixActVec3C
            (reflMat (lineDeriv ℝ ψ (tangentialCoord x) (EuclideanSpace.single 0 1))
              (lineDeriv ℝ ψ (tangentialCoord x) (EuclideanSpace.single 1 1)))
            (classicalCurlVec3C Φ (graphRefl ψ x))⟫_ℂ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖u x‖ * ((3 + 4 * M) * max B₁ 0)) ?_ ?_ ?_ ?_
    · intro n
      have hs : MeasurableSet {y : Euclid3 | φ n (tangentialCoord y) < verticalCoord y} :=
        (isOpen_lt ((hφ_cd n).continuous.comp tangentialCLM.continuous)
          (continuous_verticalCoord 3)).measurableSet
      have hcont_rhs : Continuous (fun y : Euclid3 ↦ classicalCurlVec3C Φ y +
          realMatrixActVec3C
            (reflMat (smoothPartial2D 0 (φ n) (tangentialCoord y))
              (smoothPartial2D 1 (φ n) (tangentialCoord y)))
            (classicalCurlVec3C Φ (graphRefl (φ n) y))) :=
        hcurlΦ_cont.add (continuous_realMatrixActVec3C_reflMat
          ((contDiff_smoothPartial2D 0 (hφ_cd n)).continuous.comp tangentialCLM.continuous)
          ((contDiff_smoothPartial2D 1 (hφ_cd n)).continuous.comp tangentialCLM.continuous)
          (hcurlΦ_cont.comp (continuous_graphRefl (hφ_cd n).continuous)))
      exact (hu.aestronglyMeasurable.inner hcont_rhs.aestronglyMeasurable).indicator hs
    · exact hu_int.mul_const _
    · intro n
      refine Eventually.of_forall fun x ↦ ?_
      refine (norm_indicator_le_norm_self _ _).trans ?_
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have h1 : ‖classicalCurlVec3C Φ x‖ ≤ max B₁ 0 := (hB₁ x).trans (le_max_left _ _)
      have h2 : ‖realMatrixActVec3C
          (reflMat (smoothPartial2D 0 (φ n) (tangentialCoord x))
            (smoothPartial2D 1 (φ n) (tangentialCoord x)))
          (classicalCurlVec3C Φ (graphRefl (φ n) x))‖ ≤ (2 + 4 * M) * max B₁ 0 :=
        (norm_reflMat_act_le hM.le (hp_bd n 0 _) (hp_bd n 1 _) _).trans
          (mul_le_mul_of_nonneg_left ((hB₁ _).trans (le_max_left _ _)) (by linarith))
      linarith [norm_add_le (classicalCurlVec3C Φ x) (realMatrixActVec3C
        (reflMat (smoothPartial2D 0 (φ n) (tangentialCoord x))
          (smoothPartial2D 1 (φ n) (tangentialCoord x)))
        (classicalCurlVec3C Φ (graphRefl (φ n) x)))]
    · have hae0 := ae_restrict_of_ae (s := Cpos) (hp_ae 0)
      have hae1 := ae_restrict_of_ae (s := Cpos) (hp_ae 1)
      filter_upwards [ae_restrict_mem hCpos_open.measurableSet, hae0, hae1] with x hxC h0 h1
      have hlt : ψ (tangentialCoord x) < verticalCoord x := hxC.2
      have hev : ∀ᶠ n : ℕ in atTop, φ n (tangentialCoord x) < verticalCoord x :=
        (hφ_tendsto (tangentialCoord x)).eventually (Iio_mem_nhds hlt)
      have htend : Tendsto (fun n ↦ ⟪u x, classicalCurlVec3C Φ x +
          realMatrixActVec3C
            (reflMat (smoothPartial2D 0 (φ n) (tangentialCoord x))
              (smoothPartial2D 1 (φ n) (tangentialCoord x)))
            (classicalCurlVec3C Φ (graphRefl (φ n) x))⟫_ℂ) atTop
          (𝓝 ⟪u x, classicalCurlVec3C Φ x +
            realMatrixActVec3C
              (reflMat (lineDeriv ℝ ψ (tangentialCoord x) (EuclideanSpace.single 0 1))
                (lineDeriv ℝ ψ (tangentialCoord x) (EuclideanSpace.single 1 1)))
              (classicalCurlVec3C Φ (graphRefl ψ x))⟫_ℂ) :=
        tendsto_const_nhds.inner (tendsto_const_nhds.add
          (tendsto_realMatrixActVec3C_reflMat h0 h1
            ((hcurlΦ_cont.tendsto _).comp (hR_tendsto x))))
      exact htend.congr' (hev.mono fun n hn ↦ (Set.indicator_of_mem hn _).symm)
  have hrhs_lim : Tendsto
      (fun n : ℕ ↦ ∫ x in Cpos,
        Set.indicator {y : Euclid3 | φ n (tangentialCoord y) < verticalCoord y}
          (fun y ↦ ⟪g y, Φ y - smoothReflPullback (φ n) Φ y⟫_ℂ) x)
      atTop
      (𝓝 (∫ x in Cpos,
        ⟪g x, Φ x -
          realMatrixActVec3C
            (reflMat (lineDeriv ℝ ψ (tangentialCoord x) (EuclideanSpace.single 0 1))
              (lineDeriv ℝ ψ (tangentialCoord x) (EuclideanSpace.single 1 1)))ᵀ
            (Φ (graphRefl ψ x))⟫_ℂ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖g x‖ * ((3 + 4 * M) * max B₂ 0)) ?_ ?_ ?_ ?_
    · intro n
      have hs : MeasurableSet {y : Euclid3 | φ n (tangentialCoord y) < verticalCoord y} :=
        (isOpen_lt ((hφ_cd n).continuous.comp tangentialCLM.continuous)
          (continuous_verticalCoord 3)).measurableSet
      have hsub_cont : Continuous (fun y ↦ Φ y - smoothReflPullback (φ n) Φ y) :=
        (hΦ_cd.sub (contDiff_smoothReflPullback (hφ_cd n) hΦ_cd)).continuous
      exact (hg.aestronglyMeasurable.inner hsub_cont.aestronglyMeasurable).indicator hs
    · exact hg_int.mul_const _
    · intro n
      refine Eventually.of_forall fun x ↦ ?_
      refine (norm_indicator_le_norm_self _ _).trans ?_
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have h1 : ‖Φ x‖ ≤ max B₂ 0 := (hB₂ x).trans (le_max_left _ _)
      have h2 : ‖smoothReflPullback (φ n) Φ x‖ ≤ (2 + 4 * M) * max B₂ 0 :=
        (norm_reflMat_transpose_act_le hM.le (hp_bd n 0 _) (hp_bd n 1 _) _).trans
          (mul_le_mul_of_nonneg_left ((hB₂ _).trans (le_max_left _ _)) (by linarith))
      linarith [norm_sub_le (Φ x) (smoothReflPullback (φ n) Φ x)]
    · have hae0 := ae_restrict_of_ae (s := Cpos) (hp_ae 0)
      have hae1 := ae_restrict_of_ae (s := Cpos) (hp_ae 1)
      filter_upwards [ae_restrict_mem hCpos_open.measurableSet, hae0, hae1] with x hxC h0 h1
      have hlt : ψ (tangentialCoord x) < verticalCoord x := hxC.2
      have hev : ∀ᶠ n : ℕ in atTop, φ n (tangentialCoord x) < verticalCoord x :=
        (hφ_tendsto (tangentialCoord x)).eventually (Iio_mem_nhds hlt)
      have htend : Tendsto (fun n ↦ ⟪g x, Φ x - smoothReflPullback (φ n) Φ x⟫_ℂ) atTop
          (𝓝 ⟪g x, Φ x -
            realMatrixActVec3C
              (reflMat (lineDeriv ℝ ψ (tangentialCoord x) (EuclideanSpace.single 0 1))
                (lineDeriv ℝ ψ (tangentialCoord x) (EuclideanSpace.single 1 1)))ᵀ
              (Φ (graphRefl ψ x))⟫_ℂ) :=
        tendsto_const_nhds.inner (tendsto_const_nhds.sub
          (tendsto_realMatrixActVec3C_reflMat_transpose h0 h1
            ((hΦ_cd.continuous.tendsto _).comp (hR_tendsto x))))
      exact htend.congr' (hev.mono fun n hn ↦ (Set.indicator_of_mem hn _).symm)
  exact tendsto_nhds_unique (hlhs_lim.congr hpair_n) hrhs_lim

/-! ### Main Local Lipschitz Graph $\mathbf{H}(\mathrm{curl})$ Extension Theorem -/

/-- Local $\mathbf{H}(\mathrm{curl})$ Piola reflection extension on a Lipschitz graph cylinder:
a field `(u, g)` with weak curl on `Cpos = {y ∈ boundaryCylinder 3 r₀ M : ψ(y') < y₂}` vanishing
outside `ball 0 (r₀ / 8)` extends to `(u_ext, g_ext) ∈ H(curl, ℝ³)` supported inside
`boundaryCylinder 3 r₀ M`, agreeing with `u` on `Cpos` (and outside `boundaryCylinder 3 r₀ M`),
with $L^2$ norm inflated by at most `3 + 4 * M`. -/
theorem exists_graph_hCurl_extension {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ0 : ψ 0 = 0)
    (hψlip : ∀ a b : EuclideanSpace ℝ (Fin 2), |ψ a - ψ b| ≤ M * ‖a - b‖)
    {u g : Euclid3 → Vec3C}
    (hu : MemLp u 2 (volume.restrict
      {y : Euclid3 | y ∈ boundaryCylinder 3 r₀ M ∧ ψ (tangentialCoord y) < verticalCoord y}))
    (hg : MemLp g 2 (volume.restrict
      {y : Euclid3 | y ∈ boundaryCylinder 3 r₀ M ∧ ψ (tangentialCoord y) < verticalCoord y}))
    (hcurl : HasWeakCurlOn
      {y : Euclid3 | y ∈ boundaryCylinder 3 r₀ M ∧ ψ (tangentialCoord y) < verticalCoord y}
      u g)
    (hsupp_u : ∀ y : Euclid3, y ∉ Metric.ball (0 : Euclid3) (r₀ / 8) → u y = 0)
    (hsupp_g : ∀ y : Euclid3, y ∉ Metric.ball (0 : Euclid3) (r₀ / 8) → g y = 0) :
    ∃ u_ext g_ext : Euclid3 → Vec3C,
      MemLp u_ext 2 (volume.restrict (univ : Set Euclid3)) ∧
      MemLp g_ext 2 (volume.restrict (univ : Set Euclid3)) ∧
      HasWeakCurlOn univ u_ext g_ext ∧
      (∀ y : Euclid3, y ∈ boundaryCylinder 3 r₀ M → ψ (tangentialCoord y) < verticalCoord y →
        u_ext y = u y) ∧
      (∀ y : Euclid3, y ∉ boundaryCylinder 3 r₀ M → u_ext y = 0) ∧
      lpNorm u_ext 2 (volume.restrict (univ : Set Euclid3)) ≤
        (3 + 4 * M) * lpNorm u 2 (volume.restrict
          {y : Euclid3 | y ∈ boundaryCylinder 3 r₀ M ∧ ψ (tangentialCoord y) < verticalCoord y}) ∧
      lpNorm g_ext 2 (volume.restrict (univ : Set Euclid3)) ≤
        (3 + 4 * M) * lpNorm g 2 (volume.restrict
          {y : Euclid3 | y ∈ boundaryCylinder 3 r₀ M ∧ ψ (tangentialCoord y) < verticalCoord y}) :=
  by
  let Cpos : Set Euclid3 := graphEpigraph r₀ M ψ
  let K : ℝ≥0 := Real.toNNReal M
  have hK : LipschitzWith K ψ :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, K,
        Real.coe_toNNReal M hM.le] using hψlip a b
  have hCpos_open : IsOpen Cpos := by
    have hcyl_open : IsOpen (boundaryCylinder 3 r₀ M) := by
      rw [boundaryCylinder_def]
      exact (isOpen_lt (continuous_norm.comp tangentialCLM.continuous) continuous_const).inter
        (isOpen_lt (continuous_abs.comp (continuous_verticalCoord 3)) continuous_const)
    exact hcyl_open.inter
      (isOpen_lt (hK.continuous.comp tangentialCLM.continuous) (continuous_verticalCoord 3))
  have hCpos_meas : MeasurableSet Cpos := hCpos_open.measurableSet
  let Sneg : Set Euclid3 := {y : Euclid3 | verticalCoord y < ψ (tangentialCoord y)}
  have hSneg_meas : MeasurableSet Sneg :=
    (isOpen_lt (continuous_verticalCoord 3)
      (hK.continuous.comp tangentialCLM.continuous)).measurableSet
  let p₀ (y : Euclid3) : ℝ := lineDeriv ℝ ψ (tangentialCoord y) (EuclideanSpace.single 0 1)
  let p₁ (y : Euclid3) : ℝ := lineDeriv ℝ ψ (tangentialCoord y) (EuclideanSpace.single 1 1)
  have hp_meas (j : Fin 2) :
      Measurable (fun y : Euclid3 ↦
        lineDeriv ℝ ψ (tangentialCoord y) (EuclideanSpace.single j 1)) :=
    (measurable_lineDeriv hK.continuous).comp tangentialCLM.continuous.measurable
  have hp_bd (j : Fin 2) (y : Euclid3) :
      |lineDeriv ℝ ψ (tangentialCoord y) (EuclideanSpace.single j 1)| ≤ M := by
    rw [← Real.norm_eq_abs]
    simpa only [K, Real.coe_toNNReal M hM.le, norm_euclideanSpace_single_one, mul_one] using
      norm_lineDeriv_le_of_lipschitz ℝ hK
        (x₀ := tangentialCoord y) (v := EuclideanSpace.single j 1)
  let u₀ : Euclid3 → Vec3C := Set.indicator Cpos u
  let g₀ : Euclid3 → Vec3C := Set.indicator Cpos g
  let u₁ : Euclid3 → Vec3C := Set.indicator Sneg fun y ↦
    realMatrixActVec3C (reflMat (p₀ y) (p₁ y))ᵀ (u₀ (graphRefl ψ y))
  let g₁ : Euclid3 → Vec3C := Set.indicator Sneg fun y ↦
    -realMatrixActVec3C (reflMat (p₀ y) (p₁ y)) (g₀ (graphRefl ψ y))
  let u_ext : Euclid3 → Vec3C := fun y ↦ u₀ y + u₁ y
  let g_ext : Euclid3 → Vec3C := fun y ↦ g₀ y + g₁ y
  have hmp : MeasurePreserving (graphRefl ψ) volume volume :=
    measurePreserving_graphRefl hK.continuous
  have hu₀_lp : MemLp u₀ 2 volume :=
    (memLp_indicator_iff_restrict hCpos_meas.nullMeasurableSet).mpr hu
  have hg₀_lp : MemLp g₀ 2 volume :=
    (memLp_indicator_iff_restrict hCpos_meas.nullMeasurableSet).mpr hg
  have hcoord_aem {f : Euclid3 → Vec3C} (hf : AEStronglyMeasurable f volume) (j : Fin 3) :
      AEMeasurable (fun y ↦ f y j) volume :=
    ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable hf).aemeasurable
  have hmatT_aem {f : Euclid3 → Vec3C} (hf : AEStronglyMeasurable f volume) :
      AEStronglyMeasurable (fun y ↦ realMatrixActVec3C (reflMat (p₀ y) (p₁ y))ᵀ (f y)) volume := by
    have hpc0 : Measurable (fun y ↦ (2 * p₀ y : ℂ)) :=
      measurable_const.mul (Complex.ofRealCLM.continuous.measurable.comp (hp_meas 0))
    have hpc1 : Measurable (fun y ↦ (2 * p₁ y : ℂ)) :=
      measurable_const.mul (Complex.ofRealCLM.continuous.measurable.comp (hp_meas 1))
    change AEStronglyMeasurable
      (WithLp.toLp 2 ∘ fun y j ↦ (realMatrixActVec3C (reflMat (p₀ y) (p₁ y))ᵀ (f y)).ofLp j) volume
    refine ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun j ↦ ?_)).aestronglyMeasurable
    fin_cases j
    · simp only [Fin.zero_eta, (reflMat_transpose_act_apply _ _ _).1]
      exact (hcoord_aem hf 0).add (hpc0.aemeasurable.mul (hcoord_aem hf 2))
    · simp only [Fin.mk_one, (reflMat_transpose_act_apply _ _ _).2.1]
      exact (hcoord_aem hf 1).add (hpc1.aemeasurable.mul (hcoord_aem hf 2))
    · simp only [Fin.reduceFinMk, (reflMat_transpose_act_apply _ _ _).2.2]
      exact (hcoord_aem hf 2).neg
  have hmat_aem {f : Euclid3 → Vec3C} (hf : AEStronglyMeasurable f volume) :
      AEStronglyMeasurable (fun y ↦ realMatrixActVec3C (reflMat (p₀ y) (p₁ y)) (f y)) volume := by
    have hpc0 : Measurable (fun y ↦ (2 * p₀ y : ℂ)) :=
      measurable_const.mul (Complex.ofRealCLM.continuous.measurable.comp (hp_meas 0))
    have hpc1 : Measurable (fun y ↦ (2 * p₁ y : ℂ)) :=
      measurable_const.mul (Complex.ofRealCLM.continuous.measurable.comp (hp_meas 1))
    change AEStronglyMeasurable
      (WithLp.toLp 2 ∘ fun y j ↦ (realMatrixActVec3C (reflMat (p₀ y) (p₁ y)) (f y)).ofLp j) volume
    refine ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun j ↦ ?_)).aestronglyMeasurable
    fin_cases j
    · simp only [Fin.zero_eta, (reflMat_act_apply _ _ _).1]
      exact hcoord_aem hf 0
    · simp only [Fin.mk_one, (reflMat_act_apply _ _ _).2.1]
      exact hcoord_aem hf 1
    · simp only [Fin.reduceFinMk, (reflMat_act_apply _ _ _).2.2]
      exact ((hpc0.aemeasurable.mul (hcoord_aem hf 0)).add
        (hpc1.aemeasurable.mul (hcoord_aem hf 1))).sub (hcoord_aem hf 2)
  have hu₀R_lp : MemLp (fun y ↦ u₀ (graphRefl ψ y)) 2 volume := hu₀_lp.comp_measurePreserving hmp
  have hg₀R_lp : MemLp (fun y ↦ g₀ (graphRefl ψ y)) 2 volume := hg₀_lp.comp_measurePreserving hmp
  have hu₁_bound (y : Euclid3) : ‖u₁ y‖ ≤ ‖(2 + 4 * M) • u₀ (graphRefl ψ y)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact (norm_indicator_le_norm_self _ _).trans
      (norm_reflMat_transpose_act_le hM.le (hp_bd 0 y) (hp_bd 1 y) _)
  have hg₁_bound (y : Euclid3) : ‖g₁ y‖ ≤ ‖(2 + 4 * M) • g₀ (graphRefl ψ y)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact (norm_indicator_le_norm_self _ _).trans
      (by rw [norm_neg]; exact norm_reflMat_act_le hM.le (hp_bd 0 y) (hp_bd 1 y) _)
  have hu₁_lp : MemLp u₁ 2 volume :=
    (hu₀R_lp.const_smul (2 + 4 * M)).mono ((hmatT_aem hu₀R_lp.aestronglyMeasurable).indicator
      hSneg_meas) (Eventually.of_forall hu₁_bound)
  have hg₁_lp : MemLp g₁ 2 volume :=
    (hg₀R_lp.const_smul (2 + 4 * M)).mono (((hmat_aem hg₀R_lp.aestronglyMeasurable).neg).indicator
      hSneg_meas) (Eventually.of_forall hg₁_bound)
  have hu_ext_lp : MemLp u_ext 2 (volume.restrict (univ : Set Euclid3)) := by
    rw [Measure.restrict_univ]; exact hu₀_lp.add hu₁_lp
  have hg_ext_lp : MemLp g_ext 2 (volume.restrict (univ : Set Euclid3)) := by
    rw [Measure.restrict_univ]; exact hg₀_lp.add hg₁_lp
  have hnorm_sum_bound {f₀ f₁ f : Euclid3 → Vec3C}
      (hf : MemLp f 2 (volume.restrict Cpos)) (hf₀ : f₀ = Set.indicator Cpos f)
      (hf₁_aem : AEStronglyMeasurable f₁ volume)
      (hf₁_bd : ∀ y, ‖f₁ y‖ ≤ ‖(2 + 4 * M) • f₀ (graphRefl ψ y)‖) :
      lpNorm (fun y ↦ f₀ y + f₁ y) 2 (volume.restrict (univ : Set Euclid3)) ≤
        (3 + 4 * M) * lpNorm f 2 (volume.restrict Cpos) := by
    have hf₀_lp : MemLp f₀ 2 volume :=
      hf₀ ▸ (memLp_indicator_iff_restrict hCpos_meas.nullMeasurableSet).mpr hf
    have he₀ : eLpNorm f₀ 2 volume = eLpNorm f 2 (volume.restrict Cpos) := by
      rw [hf₀, eLpNorm_indicator_eq_eLpNorm_restrict hCpos_meas.nullMeasurableSet]
    have he₁ : eLpNorm f₁ 2 volume ≤
        ENNReal.ofReal (2 + 4 * M) * eLpNorm f 2 (volume.restrict Cpos) := by
      calc eLpNorm f₁ 2 volume
          ≤ eLpNorm ((2 + 4 * M) • (f₀ ∘ graphRefl ψ)) 2 volume := eLpNorm_mono hf₁_aem hf₁_bd
        _ = ENNReal.ofReal (2 + 4 * M) * eLpNorm (f₀ ∘ graphRefl ψ) 2 volume := by
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by linarith)]
        _ = ENNReal.ofReal (2 + 4 * M) * eLpNorm f 2 (volume.restrict Cpos) := by
            rw [eLpNorm_comp_measurePreserving hf₀_lp.aestronglyMeasurable hmp, he₀]
    have hadd : eLpNorm (f₀ + f₁) 2 volume ≤
        ENNReal.ofReal (3 + 4 * M) * eLpNorm f 2 (volume.restrict Cpos) := by
      calc eLpNorm (f₀ + f₁) 2 volume
          ≤ eLpNorm f₀ 2 volume + eLpNorm f₁ 2 volume := eLpNorm_add_le one_le_two
        _ ≤ eLpNorm f 2 (volume.restrict Cpos) +
              ENNReal.ofReal (2 + 4 * M) * eLpNorm f 2 (volume.restrict Cpos) :=
            add_le_add he₀.le he₁
        _ = (1 + ENNReal.ofReal (2 + 4 * M)) * eLpNorm f 2 (volume.restrict Cpos) := by
            rw [add_mul, one_mul]
        _ = ENNReal.ofReal (3 + 4 * M) * eLpNorm f 2 (volume.restrict Cpos) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith)]
            ring_nf
    rw [Measure.restrict_univ, ← toReal_eLpNorm, ← toReal_eLpNorm]
    calc (eLpNorm (f₀ + f₁) 2 volume).toReal
        ≤ (ENNReal.ofReal (3 + 4 * M) * eLpNorm f 2 (volume.restrict Cpos)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne) hadd
      _ = (3 + 4 * M) * (eLpNorm f 2 (volume.restrict Cpos)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  have hu_norm : lpNorm u_ext 2 (volume.restrict (univ : Set Euclid3)) ≤
      (3 + 4 * M) * lpNorm u 2 (volume.restrict Cpos) :=
    hnorm_sum_bound hu rfl hu₁_lp.aestronglyMeasurable hu₁_bound
  have hg_norm : lpNorm g_ext 2 (volume.restrict (univ : Set Euclid3)) ≤
      (3 + 4 * M) * lpNorm g 2 (volume.restrict Cpos) :=
    hnorm_sum_bound hg rfl hg₁_lp.aestronglyMeasurable hg₁_bound
  let D₁ : Set Euclid3 :=
    {y : Euclid3 | ‖tangentialCoord y‖ < r₀ / 4 ∧ |verticalCoord y| < (M + 1) * r₀ / 2}
  have hD₁_open : IsOpen D₁ :=
    (isOpen_lt (continuous_norm.comp tangentialCLM.continuous) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_verticalCoord 3)) continuous_const)
  have hball_D₁ {y : Euclid3} (hy : y ∈ Metric.ball (0 : Euclid3) (r₀ / 8)) : y ∈ D₁ := by
    rw [mem_ball_zero_iff] at hy
    have hv : |verticalCoord y| ≤ ‖y‖ := by
      simpa [verticalCoord_apply_of_pos (by omega : 0 < 3)] using PiLp.norm_apply_le y 2
    exact ⟨(norm_tangentialCoord_le y).trans_lt (by linarith), hv.trans_lt (by nlinarith)⟩
  have hRball_D₁ {y : Euclid3} (hy : graphRefl ψ y ∈ Metric.ball (0 : Euclid3) (r₀ / 8)) :
      y ∈ D₁ := by
    rw [mem_ball_zero_iff] at hy
    have ht : ‖tangentialCoord y‖ < r₀ / 8 := by
      rw [← tangentialCoord_graphRefl ψ y]
      exact (norm_tangentialCoord_le _).trans_lt hy
    have hvR : |verticalCoord (graphRefl ψ y)| < r₀ / 8 := by
      have hle : |verticalCoord (graphRefl ψ y)| ≤ ‖graphRefl ψ y‖ := by
        simpa [verticalCoord_apply_of_pos (by omega : 0 < 3)] using
          PiLp.norm_apply_le (graphRefl ψ y) 2
      exact hle.trans_lt hy
    have hψy : |ψ (tangentialCoord y)| ≤ M * (r₀ / 8) := by
      have h1 := hψlip (tangentialCoord y) 0
      rw [hψ0, sub_zero, sub_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left ht.le hM.le)
    have hvy : |verticalCoord y| ≤ 2 * |ψ (tangentialCoord y)| +
        |verticalCoord (graphRefl ψ y)| := by
      have heq : verticalCoord y =
          2 * ψ (tangentialCoord y) - verticalCoord (graphRefl ψ y) := by
        rw [verticalCoord_graphRefl]; ring
      rw [heq]
      calc |2 * ψ (tangentialCoord y) - verticalCoord (graphRefl ψ y)|
          ≤ |2 * ψ (tangentialCoord y)| + |verticalCoord (graphRefl ψ y)| := abs_sub _ _
        _ = 2 * |ψ (tangentialCoord y)| + |verticalCoord (graphRefl ψ y)| := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    exact ⟨by linarith, by nlinarith⟩
  have hu_ext_zero_of_notMem_D₁ {y : Euclid3} (hy : y ∉ D₁) : u_ext y = 0 := by
    have h0 : u₀ y = 0 := by
      dsimp only [u₀]
      by_cases hyC : y ∈ Cpos
      · rw [Set.indicator_of_mem hyC]
        exact hsupp_u y fun hb ↦ hy (hball_D₁ hb)
      · exact Set.indicator_of_notMem hyC _
    have h1 : u₁ y = 0 := by
      dsimp only [u₁]
      by_cases hyS : y ∈ Sneg
      · rw [Set.indicator_of_mem hyS]
        have huR : u₀ (graphRefl ψ y) = 0 := by
          dsimp only [u₀]
          by_cases hRC : graphRefl ψ y ∈ Cpos
          · rw [Set.indicator_of_mem hRC]
            exact hsupp_u (graphRefl ψ y) fun hb ↦ hy (hRball_D₁ hb)
          · exact Set.indicator_of_notMem hRC _
        rw [huR, realMatrixActVec3C_zero]
      · exact Set.indicator_of_notMem hyS _
    simp [u_ext, h0, h1]
  have hg_ext_zero_of_notMem_D₁ {y : Euclid3} (hy : y ∉ D₁) : g_ext y = 0 := by
    have h0 : g₀ y = 0 := by
      dsimp only [g₀]
      by_cases hyC : y ∈ Cpos
      · rw [Set.indicator_of_mem hyC]
        exact hsupp_g y fun hb ↦ hy (hball_D₁ hb)
      · exact Set.indicator_of_notMem hyC _
    have h1 : g₁ y = 0 := by
      dsimp only [g₁]
      by_cases hyS : y ∈ Sneg
      · rw [Set.indicator_of_mem hyS]
        have hgR : g₀ (graphRefl ψ y) = 0 := by
          dsimp only [g₀]
          by_cases hRC : graphRefl ψ y ∈ Cpos
          · rw [Set.indicator_of_mem hRC]
            exact hsupp_g (graphRefl ψ y) fun hb ↦ hy (hRball_D₁ hb)
          · exact Set.indicator_of_notMem hRC _
        rw [hgR, realMatrixActVec3C_zero, neg_zero]
      · exact Set.indicator_of_notMem hyS _
    simp [g_ext, h0, h1]
  have hu_ext_agree (y : Euclid3) (hcyl : y ∈ boundaryCylinder 3 r₀ M)
      (hgt : ψ (tangentialCoord y) < verticalCoord y) : u_ext y = u y := by
    have hyC : y ∈ Cpos := ⟨hcyl, hgt⟩
    have hyS : y ∉ Sneg := not_lt.mpr hgt.le
    simp [u_ext, u₀, u₁, Set.indicator_of_mem hyC, Set.indicator_of_notMem hyS]
  have hu_ext_outside (y : Euclid3) (hcyl : y ∉ boundaryCylinder 3 r₀ M) : u_ext y = 0 := by
    refine hu_ext_zero_of_notMem_D₁ fun hyD ↦ hcyl ?_
    rw [mem_boundaryCylinder]
    exact ⟨by linarith [hyD.1], by nlinarith [hyD.2]⟩
  have hcurl_ext : HasWeakCurlOn univ u_ext g_ext := by
    refine ⟨((hu₀_lp.add hu₁_lp).locallyIntegrable one_le_two).locallyIntegrableOn _,
      ((hg₀_lp.add hg₁_lp).locallyIntegrable one_le_two).locallyIntegrableOn _, fun Φ hΦ ↦ ?_⟩
    rw [Measure.restrict_univ]
    have hΦ_cd : ContDiff ℝ ∞ Φ :=
      contDiff_piLp' 2 fun j ↦ contDiff_of_isSmoothCompactComplexTestOn (hΦ j)
    let b_tan : ContDiffBump (0 : Euclid2) :=
      ⟨r₀ / 4, 3 * r₀ / 8, by positivity, by linarith⟩
    let b_vert : ContDiffBump (0 : ℝ) :=
      ⟨(M + 1) * r₀ / 2, 3 * (M + 1) * r₀ / 4, by positivity, by nlinarith⟩
    let θ (y : Euclid3) : ℝ := b_tan (tangentialCoord y) * b_vert (verticalCoord y)
    have hθ_cd : ContDiff ℝ ∞ θ :=
      (b_tan.contDiff.comp tangentialCLM.contDiff).mul
        (b_vert.contDiff.comp (by
          have heq : (verticalCoord (n := 3)) = verticalCLM :=
            funext fun y ↦ (verticalCLM_apply y).symm
          rw [heq]; exact verticalCLM.contDiff))
    let Φ₀ : Euclid3 → Vec3C := fun y ↦ (θ y : ℂ) • Φ y
    have hΦ₀_cd : ContDiff ℝ ∞ Φ₀ := (Complex.ofRealCLM.contDiff.comp hθ_cd).smul hΦ_cd
    let Kθ : Set Euclid3 :=
      {y : Euclid3 | ‖tangentialCoord y‖ ≤ 3 * r₀ / 8 ∧ |verticalCoord y| ≤ 3 * (M + 1) * r₀ / 4}
    have hKθ_closed : IsClosed Kθ :=
      (isClosed_le (continuous_norm.comp tangentialCLM.continuous) continuous_const).inter
        (isClosed_le (continuous_abs.comp (continuous_verticalCoord 3)) continuous_const)
    have hKθ_cpt : IsCompact Kθ := by
      refine isCompact_of_isClosed_isBounded hKθ_closed ?_
      rw [Metric.isBounded_iff_subset_closedBall (0 : Euclid3)]
      refine ⟨(M + 2) * r₀, fun y hy ↦ ?_⟩
      rw [mem_closedBall_zero_iff]
      have hsq := norm_sq_euclideanSplitJoin (by omega : 0 < 3) (tangentialCoord y)
        (verticalCoord y)
      rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
      have ht_sq : ‖tangentialCoord y‖ ^ 2 ≤ (3 * r₀ / 8) ^ 2 := by
        nlinarith [norm_nonneg (tangentialCoord y), hy.1]
      have hv_sq : verticalCoord y ^ 2 ≤ (3 * (M + 1) * r₀ / 4) ^ 2 := by
        nlinarith [abs_le.mp hy.2]
      rw [← sq_le_sq₀ (norm_nonneg y) (by positivity)]
      nlinarith
    have hΦ₀_tsupp_Kθ : tsupport Φ₀ ⊆ Kθ := by
      refine closure_minimal (fun y hy ↦ ?_) hKθ_closed
      have hθne : θ y ≠ 0 := fun h0 ↦ hy (by simp [Φ₀, h0])
      have h1 : b_tan (tangentialCoord y) ≠ 0 := fun h0 ↦
        hθne (by dsimp only [θ]; rw [h0, zero_mul])
      have h2 : b_vert (verticalCoord y) ≠ 0 := fun h0 ↦
        hθne (by dsimp only [θ]; rw [h0, mul_zero])
      have ht : tangentialCoord y ∈ closedBall (0 : Euclid2) (3 * r₀ / 8) := by
        have := subset_tsupport b_tan h1
        rwa [b_tan.tsupport_eq] at this
      have hv : verticalCoord y ∈ closedBall (0 : ℝ) (3 * (M + 1) * r₀ / 4) := by
        have := subset_tsupport b_vert h2
        rwa [b_vert.tsupport_eq] at this
      rw [mem_closedBall_zero_iff] at ht hv
      exact ⟨ht, by simpa [Real.norm_eq_abs] using hv⟩
    have hΦ₀_cs : HasCompactSupport Φ₀ :=
      HasCompactSupport.of_support_subset_isCompact hKθ_cpt ((subset_tsupport _).trans hΦ₀_tsupp_Kθ)
    have hΦ₀_sub : tsupport Φ₀ ⊆
        {y : Euclid3 | ‖tangentialCoord y‖ < r₀ / 2 ∧ |verticalCoord y| < (M + 1) * r₀} :=
      hΦ₀_tsupp_Kθ.trans fun y hy ↦ ⟨by linarith [hy.1], by nlinarith [hy.2]⟩
    have hΦ₀_eq_D₁ : ∀ y ∈ D₁, Φ₀ y = Φ y := fun y hy ↦ by
      have h1 : b_tan (tangentialCoord y) = 1 :=
        b_tan.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hy.1.le)
      have h2 : b_vert (verticalCoord y) = 1 :=
        b_vert.one_of_mem_closedBall
          (by rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact hy.2.le)
      dsimp only [Φ₀, θ]
      rw [h1, h2]
      simp
    have hcurlΦ₀_eq_D₁ : ∀ y ∈ D₁, classicalCurlVec3C Φ₀ y = classicalCurlVec3C Φ y := by
      intro y hy
      have hev : Φ₀ =ᶠ[𝓝 y] Φ :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨D₁, hD₁_open.mem_nhds hy, hΦ₀_eq_D₁⟩
      have hpd (k j : Fin 3) :
          partialDerivComplex k (fun z ↦ Φ₀ z j) y = partialDerivComplex k (fun z ↦ Φ z j) y := by
        rw [partialDerivComplex_apply, partialDerivComplex_apply]
        have hevj : (fun z ↦ Φ₀ z j) =ᶠ[𝓝 y] (fun z ↦ Φ z j) :=
          hev.mono fun z hz ↦ congrArg (fun v : Vec3C ↦ v j) hz
        rw [hevj.fderiv_eq]
      ext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one,
        classicalCurlVec3C_apply_two, hpd]
    have hlhs_cut :
        (∫ x, ⟪u_ext x, classicalCurlVec3C Φ x⟫_ℂ) =
          ∫ x, ⟪u_ext x, classicalCurlVec3C Φ₀ x⟫_ℂ := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ D₁
      · rw [hcurlΦ₀_eq_D₁ x hx]
      · simp [hu_ext_zero_of_notMem_D₁ hx]
    have hrhs_cut :
        (∫ x, ⟪g_ext x, Φ x⟫_ℂ) = ∫ x, ⟪g_ext x, Φ₀ x⟫_ℂ := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ D₁
      · rw [hΦ₀_eq_D₁ x hx]
      · simp [hg_ext_zero_of_notMem_D₁ hx]
    rw [hlhs_cut, hrhs_cut]
    have hlip_id := lipschitz_profile_pairing_identity hr₀ hM hψ0 hψlip hu hg hcurl
      hΦ₀_cd hΦ₀_cs hΦ₀_sub
    let hR_homeo : Euclid3 ≃ₜ Euclid3 :=
      { toFun := graphRefl ψ
        invFun := graphRefl ψ
        left_inv := graphRefl_involutive ψ
        right_inv := graphRefl_involutive ψ
        continuous_toFun := continuous_graphRefl hK.continuous
        continuous_invFun := continuous_graphRefl hK.continuous }
    have hR_me : MeasurableEmbedding (graphRefl ψ) := hR_homeo.measurableEmbedding
    have hΦ₀_lp : MemLp Φ₀ 2 volume :=
      hΦ₀_cd.continuous.memLp_of_hasCompactSupport hΦ₀_cs
    have hcurlΦ₀_cs : HasCompactSupport (classicalCurlVec3C Φ₀) :=
      hasCompactSupport_classicalCurlVec3C hΦ₀_cs
    have hcurlΦ₀_lp : MemLp (classicalCurlVec3C Φ₀) 2 volume :=
      (contDiff_classicalCurlVec3C hΦ₀_cd).continuous.memLp_of_hasCompactSupport hcurlΦ₀_cs
    have hfin : IsFiniteMeasure (volume.restrict Cpos) := isFiniteMeasure_graphEpigraph hr₀ hM ψ
    have hu_int0 : Integrable (fun x ↦ ⟪u₀ x, classicalCurlVec3C Φ₀ x⟫_ℂ) volume :=
      integrable_inner_of_memLp hu₀_lp hcurlΦ₀_lp
    have hu_int1 : Integrable (fun x ↦ ⟪u₁ x, classicalCurlVec3C Φ₀ x⟫_ℂ) volume :=
      integrable_inner_of_memLp hu₁_lp hcurlΦ₀_lp
    have hg_int0 : Integrable (fun x ↦ ⟪g₀ x, Φ₀ x⟫_ℂ) volume :=
      integrable_inner_of_memLp hg₀_lp hΦ₀_lp
    have hg_int1 : Integrable (fun x ↦ ⟪g₁ x, Φ₀ x⟫_ℂ) volume :=
      integrable_inner_of_memLp hg₁_lp hΦ₀_lp
    have hlhs_eq :
        (∫ x, ⟪u_ext x, classicalCurlVec3C Φ₀ x⟫_ℂ) =
        ∫ x in Cpos, ⟪u x, classicalCurlVec3C Φ₀ x +
          realMatrixActVec3C (reflMat (p₀ x) (p₁ x))
            (classicalCurlVec3C Φ₀ (graphRefl ψ x))⟫_ℂ := by
      have hsplit : (∫ x, ⟪u_ext x, classicalCurlVec3C Φ₀ x⟫_ℂ) =
          (∫ x, ⟪u₀ x, classicalCurlVec3C Φ₀ x⟫_ℂ) +
          (∫ x, ⟪u₁ x, classicalCurlVec3C Φ₀ x⟫_ℂ) := by
        rw [← integral_add hu_int0 hu_int1]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only [u_ext]; rw [inner_add_left])
      have hterm0 : (∫ x, ⟪u₀ x, classicalCurlVec3C Φ₀ x⟫_ℂ) =
          ∫ x in Cpos, ⟪u x, classicalCurlVec3C Φ₀ x⟫_ℂ := by
        rw [← integral_indicator hCpos_meas]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only [u₀, Set.indicator]; split_ifs <;> simp)
      have hterm1 : (∫ x, ⟪u₁ x, classicalCurlVec3C Φ₀ x⟫_ℂ) =
          ∫ x in Cpos, ⟪u x, realMatrixActVec3C (reflMat (p₀ x) (p₁ x))
            (classicalCurlVec3C Φ₀ (graphRefl ψ x))⟫_ℂ := by
        rw [← integral_indicator hCpos_meas, ← hmp.integral_comp hR_me]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only [Function.comp_apply, u₁, u₀, Set.indicator]
        rw [graphRefl_involutive]
        by_cases hyC : y ∈ Cpos
        · have hRS : graphRefl ψ y ∈ Sneg := by
            change verticalCoord (graphRefl ψ y) < ψ (tangentialCoord (graphRefl ψ y))
            rw [tangentialCoord_graphRefl, verticalCoord_graphRefl]
            linarith [hyC.2]
          simp only [hyC, hRS, ↓reduceIte]
          rw [realMatrixActVec3C_inner_right]
          simp only [p₀, p₁, tangentialCoord_graphRefl]
        · simp only [hyC, ↓reduceIte, realMatrixActVec3C_zero]
          split_ifs <;> simp
      have hint_a :
          Integrable (fun x ↦ ⟪u x, classicalCurlVec3C Φ₀ x⟫_ℂ) (volume.restrict Cpos) :=
        integrable_inner_of_memLp hu (hcurlΦ₀_lp.restrict Cpos)
      have hint_b : Integrable
          (fun x ↦ ⟪u x, realMatrixActVec3C (reflMat (p₀ x) (p₁ x))
            (classicalCurlVec3C Φ₀ (graphRefl ψ x))⟫_ℂ) (volume.restrict Cpos) := by
        have hcomp_lp : MemLp (fun x ↦ realMatrixActVec3C (reflMat (p₀ x) (p₁ x))
            (classicalCurlVec3C Φ₀ (graphRefl ψ x))) 2 volume :=
          ((hcurlΦ₀_lp.comp_measurePreserving hmp).const_smul (2 + 4 * M)).mono
            (hmat_aem (hcurlΦ₀_lp.comp_measurePreserving hmp).aestronglyMeasurable)
            (Eventually.of_forall fun x ↦ by
              simp only [Pi.smul_apply, Function.comp_apply]
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
              exact norm_reflMat_act_le hM.le (hp_bd 0 x) (hp_bd 1 x) _)
        exact integrable_inner_of_memLp hu (hcomp_lp.restrict Cpos)
      rw [hsplit, hterm0, hterm1, ← integral_add hint_a hint_b]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [inner_add_right])
    have hrhs_eq :
        (∫ x, ⟪g_ext x, Φ₀ x⟫_ℂ) =
        ∫ x in Cpos, ⟪g x, Φ₀ x -
          realMatrixActVec3C (reflMat (p₀ x) (p₁ x))ᵀ (Φ₀ (graphRefl ψ x))⟫_ℂ := by
      have hsplit : (∫ x, ⟪g_ext x, Φ₀ x⟫_ℂ) =
          (∫ x, ⟪g₀ x, Φ₀ x⟫_ℂ) + (∫ x, ⟪g₁ x, Φ₀ x⟫_ℂ) := by
        rw [← integral_add hg_int0 hg_int1]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only [g_ext]; rw [inner_add_left])
      have hterm0 : (∫ x, ⟪g₀ x, Φ₀ x⟫_ℂ) = ∫ x in Cpos, ⟪g x, Φ₀ x⟫_ℂ := by
        rw [← integral_indicator hCpos_meas]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only [g₀, Set.indicator]; split_ifs <;> simp)
      have hterm1 : (∫ x, ⟪g₁ x, Φ₀ x⟫_ℂ) =
          ∫ x in Cpos, ⟪g x, -realMatrixActVec3C (reflMat (p₀ x) (p₁ x))ᵀ
            (Φ₀ (graphRefl ψ x))⟫_ℂ := by
        rw [← integral_indicator hCpos_meas, ← hmp.integral_comp hR_me]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only [Function.comp_apply, g₁, g₀, Set.indicator]
        rw [graphRefl_involutive]
        by_cases hyC : y ∈ Cpos
        · have hRS : graphRefl ψ y ∈ Sneg := by
            change verticalCoord (graphRefl ψ y) < ψ (tangentialCoord (graphRefl ψ y))
            rw [tangentialCoord_graphRefl, verticalCoord_graphRefl]
            linarith [hyC.2]
          simp only [hyC, hRS, ↓reduceIte]
          rw [inner_neg_right, inner_neg_left, realMatrixActVec3C_inner_right,
            Matrix.transpose_transpose]
          simp only [p₀, p₁, tangentialCoord_graphRefl]
        · simp only [hyC, ↓reduceIte, realMatrixActVec3C_zero, neg_zero]
          split_ifs <;> simp
      have hint_a : Integrable (fun x ↦ ⟪g x, Φ₀ x⟫_ℂ) (volume.restrict Cpos) :=
        integrable_inner_of_memLp hg (hΦ₀_lp.restrict Cpos)
      have hint_b : Integrable
          (fun x ↦ ⟪g x, -realMatrixActVec3C (reflMat (p₀ x) (p₁ x))ᵀ
            (Φ₀ (graphRefl ψ x))⟫_ℂ) (volume.restrict Cpos) := by
        have hcomp_lp : MemLp (fun x ↦ -realMatrixActVec3C (reflMat (p₀ x) (p₁ x))ᵀ
            (Φ₀ (graphRefl ψ x))) 2 volume :=
          ((hΦ₀_lp.comp_measurePreserving hmp).const_smul (2 + 4 * M)).mono
            ((hmatT_aem (hΦ₀_lp.comp_measurePreserving hmp).aestronglyMeasurable).neg)
            (Eventually.of_forall fun x ↦ by
              simp only [Pi.smul_apply, Function.comp_apply]
              rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
              exact norm_reflMat_transpose_act_le hM.le (hp_bd 0 x) (hp_bd 1 x) _)
        exact integrable_inner_of_memLp hg (hcomp_lp.restrict Cpos)
      rw [hsplit, hterm0, hterm1, ← integral_add hint_a hint_b]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [← inner_add_right, ← sub_eq_add_neg])
    rw [hlhs_eq, hrhs_eq]
    exact hlip_id
  exact ⟨u_ext, g_ext, hu_ext_lp, hg_ext_lp, hcurl_ext, hu_ext_agree, hu_ext_outside,
    hu_norm, hg_norm⟩

end GraphCurlReflection

end MeasureTheory
