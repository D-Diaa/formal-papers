module

public import PaperLib.Geometry.Riemannian.ExteriorVariation
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.Instances.Stiefel
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Compactness Paired-Flow Contraction and Round-Sphere Exterior Second Variation

Building on `PaperLib.Geometry.Riemannian.ExteriorVariation`, this module establishes the
global compactness contraction consequences of negative pointwise exterior second variation and
evaluates the Lawson–Simons sum on round spheres:

1. On a compact smooth boundaryless Riemannian manifold, if a finite family of smooth vector
   fields `V₁, …, V_m` (`m > 0`) satisfies `∑_A Q_P(V_A) < 0` on every `p`-plane `P ≤ T_x M`,
   then there exist a uniform margin `κ > 0` and a time step `τ > 0` yielding both
   `∑_A Q_ξ(V_A) ≤ -κ` and the uniform paired-flow Taylor contraction bound
   `∑_A (‖(φ_τ^{V_A})_* ξ‖ + ‖(φ_{-τ}^{V_A})_* ξ‖) ≤ 2 m - κ τ² / 2` over all orthonormal
   `p`-frames (`exists_uniform_margin_and_pairedFlow_contraction`,
   `exists_uniform_margin_sum_exteriorSecondVariation`).
2. Any nonnegative functional driven by an action satisfying the corresponding paired-flow
   average contraction decays geometrically to zero along an explicit sequence of signed flow
   steps (`exists_iterated_pairedFlow_decay`).
3. On the round unit `n`-sphere `S^n ⊂ E` (`finrank ℝ E = n + 1`), summing the pointwise second
   variations over the height-gradient vector fields `grad (q ↦ ⟪b_A, q⟫)` of any orthonormal
   basis `b` of `E` yields `-p (n - p)` on every orthonormal `p`-frame, hence is strictly
   negative for `0 < p < n` (`sum_exteriorSecondVariation_sphere_heightGradient`,
   `sum_exteriorSecondVariation_sphere_heightGradient_neg`).

## Main declarations
* `TauCeti.Manifold.exists_uniform_margin_and_pairedFlow_contraction`: uniform compactness
  margin `κ > 0` and uniform paired-flow contraction bound on compact Riemannian manifolds.
* `TauCeti.Manifold.exists_uniform_margin_sum_exteriorSecondVariation`: corollary extracting the
  uniform margin `κ > 0` on pointwise second-variation sums.
* `TauCeti.Manifold.exists_iterated_pairedFlow_decay`: abstract geometric iterated decay under
  paired-flow contraction.
* `TauCeti.Manifold.sum_exteriorSecondVariation_sphere_heightGradient`: exact identity
  `∑_A Q_ξ(grad h_A) = -p (n - p)` on the round unit `n`-sphere.
* `TauCeti.Manifold.sum_exteriorSecondVariation_sphere_heightGradient_neg`: strict negativity
  for `0 < p < n` on the round unit `n`-sphere.
-/

public section

open Bundle CovariantDerivative Filter Manifold Metric Module Set TauCeti
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace TauCeti.Manifold


/-- Helper lemma: inner products at two equal base points `y = x` agree on equal model vectors. -/
private theorem inner_tangentSpace_congr_base
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    {y x : M} (hyx : y = x)
    (v₁ w₁ : TangentSpace I y) (v₂ w₂ : TangentSpace I x)
    (hv : HEq v₁ v₂) (hw : HEq w₁ w₂) :
    inner ℝ v₁ w₁ = inner ℝ v₂ w₂ := by
  subst hyx
  rw [eq_of_heq hv, eq_of_heq hw]


section CompactnessContraction

/-- Second-order mean value upper bound on `[0, τ]`: if `g` is continuous on `[0, τ]`, `g'` exists
and is continuous on `[0, τ]` with `g'(0) = 0`, and `g''(t) ≤ -c` on `(0, τ)`, then
`g(τ) ≤ g(0) - c * τ^2 / 2`. -/
private theorem le_sub_half_sq_of_deriv2_le {g g' g'' : ℝ → ℝ} {τ c : ℝ} (hτ : 0 ≤ τ)
    (hg : ∀ t ∈ Set.Icc 0 τ, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc 0 τ, HasDerivAt g' (g'' t) t)
    (hg'0 : g' 0 = 0) (hg'' : ∀ t ∈ Set.Icc 0 τ, g'' t ≤ -c) :
    g τ ≤ g 0 - c * τ ^ 2 / 2 := by
  let h₁ : ℝ → ℝ := fun t ↦ g' t + c * t
  have hh₁_deriv : ∀ t ∈ Set.Icc 0 τ, HasDerivAt h₁ (g'' t + c) t := fun t ht ↦ by
    have hc : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    exact (hg' t ht).fun_add hc
  have hh₁_anti : AntitoneOn h₁ (Set.Icc 0 τ) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 τ)
      (fun t ht ↦ (hh₁_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hh₁_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by linarith [hg'' t (interior_subset ht)])
  have hg'_le : ∀ t ∈ Set.Icc 0 τ, g' t ≤ -c * t := fun t ht ↦ by
    have hle := hh₁_anti ⟨le_rfl, hτ⟩ ht ht.1
    dsimp only [h₁] at hle
    linarith [hg'0]
  let h₂ : ℝ → ℝ := fun t ↦ g t + c * t ^ 2 / 2
  have hh₂_deriv : ∀ t ∈ Set.Icc 0 τ, HasDerivAt h₂ (g' t + c * t) t := fun t ht ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ c * s ^ 2 / 2) (c * t) t := by
      have hp := ((hasDerivAt_pow 2 t).const_mul c).div_const 2
      exact hp.congr_deriv (by ring)
    exact (hg t ht).fun_add hsq
  have hh₂_anti : AntitoneOn h₂ (Set.Icc 0 τ) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 τ)
      (fun t ht ↦ (hh₂_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hh₂_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by linarith [hg'_le t (interior_subset ht)])
  have hfinal := hh₂_anti ⟨le_rfl, hτ⟩ ⟨hτ, le_rfl⟩ hτ
  dsimp only [h₂] at hfinal
  linarith

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [I.Boundaryless]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]

/-- Joint `C^∞` regularity at `t = 0` of the local-frame exterior norm
`(t, y, c) ↦ ‖(φ_t^V)_* (ιMulti (∑_k c_{ik} u_k(y)))‖` over an open set `U` carrying a smooth
local frame `u`, at an orthonormal coefficient tuple `c₀`. -/
private theorem contMDiffAt_local_exteriorNorm_flowPushforward {p d : ℕ}
    {V : Π y : M, TangentSpace I y}
    (hV : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)))
    {U : Set M} (hU : IsOpen U) {u : Fin d → Π y : M, TangentSpace I y}
    (hu : ∀ k, ContMDiffOn I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (u k y)) U)
    (hu_orth : ∀ y ∈ U, Orthonormal ℝ (fun k ↦ u k y))
    {x₀ : M} (hx₀ : x₀ ∈ U)
    {c₀ : Fin p → EuclideanSpace ℝ (Fin d)} (hc₀ : Orthonormal ℝ c₀) :
    ContMDiffAt
      (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin p → EuclideanSpace ℝ (Fin d)))) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M × (Fin p → EuclideanSpace ℝ (Fin d)) ↦
        exteriorNorm p (exteriorFlowPushforward I p V q.1 q.2.1
          (exteriorPower.ιMulti ℝ p
            (fun i ↦ ∑ k : Fin d, (q.2.2 i).ofLp k • u k q.2.1))))
      (0, x₀, c₀) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hV1 : CMDiff 1 (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)) := hV.of_le (by simp)
  let P := ℝ × M × (Fin p → EuclideanSpace ℝ (Fin d))
  let JP := 𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin p → EuclideanSpace ℝ (Fin d)))
  let q₀ : P := (0, x₀, c₀)
  have hbase_q : ContMDiffAt JP I ∞ (fun q : P ↦ q.2.1) q₀ :=
    contMDiff_fst.comp contMDiff_snd |>.contMDiffAt
  have ht_q : ContMDiffAt JP 𝓘(ℝ, ℝ) ∞ (fun q : P ↦ q.1) q₀ := contMDiff_fst.contMDiffAt
  have hc_q : ∀ (i : Fin p) (k : Fin d), ContMDiffAt JP 𝓘(ℝ, ℝ) ∞
      (fun q : P ↦ (q.2.2 i).ofLp k) q₀ := fun i k ↦ by
    have hlin : ContDiff ℝ ∞ (fun c : Fin p → EuclideanSpace ℝ (Fin d) ↦ (c i).ofLp k) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) k).contDiff (n := ∞)).comp
        (contDiff_apply ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin d)) i)
    exact (contMDiff_iff_contDiff.mpr hlin).contMDiffAt.comp q₀
      (contMDiff_snd.comp contMDiff_snd).contMDiffAt
  have hu_q : ∀ k : Fin d, ContMDiffAt JP I.tangent ∞
      (fun q : P ↦ TotalSpace.mk' E q.2.1 (u k q.2.1)) q₀ := fun k ↦
    ((hu k).contMDiffAt (hU.mem_nhds hx₀)).comp q₀ hbase_q
  let frameVec : Fin p → ∀ q : P, TangentSpace I q.2.1 :=
    fun i q ↦ ∑ k : Fin d, (q.2.2 i).ofLp k • u k q.2.1
  have hframe_q : ∀ i : Fin p, ContMDiffAt JP I.tangent ∞
      (fun q : P ↦ TotalSpace.mk' E q.2.1 (frameVec i q)) q₀ := fun i ↦
    ContMDiffAt.sum_sectionAlong (F := E) (V := TangentSpace I) Finset.univ
      (fun k q ↦ (q.2.2 i).ofLp k • u k q.2.1) hbase_q
      fun k _ ↦ (hc_q i k).smul_totalSpace (hu_q k)
  let ι : Fin p → P → TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M) := fun i q ↦
    (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ I M).symm
      (TotalSpace.mk' ℝ q.1 0, TotalSpace.mk' E q.2.1 (frameVec i q))
  have hι_q : ∀ i : Fin p, ContMDiffAt JP (𝓘(ℝ, ℝ).prod I).tangent ∞ (ι i) q₀ := fun i ↦
    contMDiff_equivTangentBundleProd_symm.contMDiffAt.comp q₀
      ((contMDiff_tangentBundle_mk_zero contMDiff_fst).contMDiffAt.prodMk (hframe_q i))
  have hdom0 : ((0 : ℝ), x₀) ∈ flowDomain V := mem_flowDomain_zero hV1 x₀
  have hflow_at : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞
      (fun r : ℝ × M ↦ flowOf V r.1 r.2) (0, x₀) :=
    (contMDiffOn_flowOf (n := (⊤ : ℕ∞)) (by simp) hV).contMDiffAt
      ((isOpen_flowDomain hV1).mem_nhds hdom0)
  have hpush_vec : ∀ i : Fin p, ContMDiffAt JP I.tangent ∞
      (fun q : P ↦ TotalSpace.mk' E (flowOf V q.1 q.2.1)
        (mfderiv I I (flowOf V q.1) q.2.1 (frameVec i q))) q₀ := fun i ↦ by
    have htmap := (hflow_at.contMDiffAt_tangentMap (X := ι i q₀) (m := ∞) (by simp)).comp q₀
      (hι_q i)
    have hdom_ev : ∀ᶠ q : P in 𝓝 q₀, (q.1, q.2.1) ∈ flowDomain V :=
      (ht_q.continuousAt.prodMk hbase_q.continuousAt).preimage_mem_nhds
        ((isOpen_flowDomain hV1).mem_nhds hdom0)
    refine htmap.congr_of_eventuallyEq ?_
    filter_upwards [hdom_ev] with q hq
    simp only [Function.comp_apply, tangentMap, ι, equivTangentBundleProd]
    refine congrArg (TotalSpace.mk' E (flowOf V q.1 q.2.1)) ?_
    have hm := mfderiv_flowOf_comp_apply (I := I) hV1 (J := I) (f := id) (p := (q.1, q.2.1))
      contMDiffAt_id hq ((0 : ℝ), frameVec i q)
    have hm' : mfderiv (𝓘(ℝ, ℝ).prod I) I (fun r : ℝ × M ↦ flowOf V r.1 r.2) (q.1, q.2.1)
        ((0 : ℝ), frameVec i q) = mfderiv I I (flowOf V q.1) q.2.1 (frameVec i q) := by
      simpa [mfderiv_id] using hm
    exact hm'.symm
  have hentry : ∀ i j : Fin p, ContMDiffAt JP 𝓘(ℝ, ℝ) ∞
      (fun q : P ↦ ⟪mfderiv I I (flowOf V q.1) q.2.1 (frameVec i q),
        mfderiv I I (flowOf V q.1) q.2.1 (frameVec j q)⟫) q₀ := fun i j ↦
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
      (hpush_vec i) (hpush_vec j)
  let G : P → Matrix (Fin p) (Fin p) ℝ := fun q ↦ Matrix.of fun i j ↦
    ⟪mfderiv I I (flowOf V q.1) q.2.1 (frameVec i q),
      mfderiv I I (flowOf V q.1) q.2.1 (frameVec j q)⟫
  have hdet : ContMDiffAt JP 𝓘(ℝ, ℝ) ∞ (fun q : P ↦ (G q).det) q₀ := by
    have hsum : ContMDiffAt JP 𝓘(ℝ, ℝ) ∞
        (fun q : P ↦ ∑ σ : Equiv.Perm (Fin p),
          (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin p, G q (σ i) i) q₀ := by
      classical
      exact ContMDiffAt.sum fun σ _ ↦
        contMDiffAt_const.mul (ContMDiffAt.prod fun i _ ↦ hentry (σ i) i)
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by
      simp [Matrix.det_apply'])
  have hframe0_orth : Orthonormal ℝ (fun i ↦ frameVec i q₀) := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only [frameVec, q₀]
    simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    have hu0 := orthonormal_iff_ite.mp (hu_orth x₀ hx₀)
    have hstep : (∑ k : Fin d, ∑ l : Fin d,
        (c₀ i).ofLp k * ((c₀ j).ofLp l * ⟪u k x₀, u l x₀⟫)) =
        ∑ k : Fin d, (c₀ i).ofLp k * (c₀ j).ofLp k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [hu0 k]
    rw [hstep]
    have hc_inner : ⟪c₀ i, c₀ j⟫ = ∑ k : Fin d, (c₀ i).ofLp k * (c₀ j).ofLp k := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [mul_comm]
    rw [← hc_inner]
    exact orthonormal_iff_ite.mp hc₀ i j
  have hdet0 : (G q₀).det = 1 := by
    suffices G q₀ = 1 by rw [this, Matrix.det_one]
    ext i j
    simp only [G, Matrix.of_apply, Matrix.one_apply, q₀]
    have hfl : (flowOf V 0 : M → M) = id := funext (flowOf_zero V)
    have hm : ⟪mfderiv I I (flowOf V 0) x₀ (frameVec i q₀),
        mfderiv I I (flowOf V 0) x₀ (frameVec j q₀)⟫ = ⟪frameVec i q₀, frameVec j q₀⟫ := by
      refine inner_tangentSpace_congr_base (flowOf_zero V x₀) _ _ _ _ ?_ ?_ <;>
      · rw [hfl]; simp [mfderiv_id]
    rw [hm]
    exact orthonormal_iff_ite.mp hframe0_orth i j
  have hsqrt : ContMDiffAt JP 𝓘(ℝ, ℝ) ∞ (fun q : P ↦ Real.sqrt (G q).det) q₀ :=
    (contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_sqrt (by linarith))).comp q₀ hdet
  refine hsqrt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only [G, frameVec]
  rw [exteriorFlowPushforward_ιMulti, exteriorNorm_def, exteriorInner_ιMulti_self]
  rfl

/-- Local `C^3` continuity of the second time-derivative of a `C^3` function `F : ℝ × Z → ℝ` on a
boundaryless manifold `Z`. -/
private theorem continuousAt_deriv_deriv_fst
    {FZ : Type*} [NormedAddCommGroup FZ] [NormedSpace ℝ FZ]
    {HZ : Type*} [TopologicalSpace HZ] {JZ : ModelWithCorners ℝ FZ HZ} [JZ.Boundaryless]
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z] [IsManifold JZ 3 Z]
    {F : ℝ × Z → ℝ} {t₀ : ℝ} {z₀ : Z}
    (hF : ContMDiffAt (𝓘(ℝ, ℝ).prod JZ) 𝓘(ℝ, ℝ) 3 F (t₀, z₀)) :
    ContinuousAt (fun q : ℝ × Z ↦ deriv (fun s ↦ deriv (fun r ↦ F (r, q.2)) s) q.1) (t₀, z₀) := by
  let φ := extChartAt JZ z₀
  have hz_mem : z₀ ∈ φ.source := mem_extChartAt_source z₀
  have hchart_symm : ContMDiffAt 𝓘(ℝ, ℝ × FZ) (𝓘(ℝ, ℝ).prod JZ) 3
      (fun r : ℝ × FZ ↦ (r.1, φ.symm r.2)) (t₀, φ z₀) := by
    have hfst : ContMDiffAt 𝓘(ℝ, ℝ × FZ) 𝓘(ℝ, ℝ) 3 (fun r : ℝ × FZ ↦ r.1) (t₀, φ z₀) :=
      (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffAt
    have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × FZ) 𝓘(ℝ, FZ) 3 (fun r : ℝ × FZ ↦ r.2) (t₀, φ z₀) :=
      (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffAt
    have hsymm : ContMDiffAt 𝓘(ℝ, FZ) JZ 3 φ.symm (φ z₀) :=
      (contMDiffOn_extChartAt_symm (n := (3 : ℕ∞ω)) z₀).contMDiffAt
        (extChartAt_target_mem_nhds z₀)
    exact hfst.prodMk (hsymm.comp (t₀, φ z₀) hsnd)
  let Φ : ℝ × FZ → ℝ := fun r ↦ F (r.1, φ.symm r.2)
  have hcomp_C3 : ContDiffAt ℝ 3 Φ (t₀, φ z₀) := by
    have htarget : (t₀, φ.symm (φ z₀)) = (t₀, z₀) := by rw [φ.left_inv hz_mem]
    exact contMDiffAt_iff_contDiffAt.mp <|
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ).prod JZ) (g := F) (t₀, φ z₀) (htarget ▸ hF) hchart_symm
  have hcomp_d1 : ContDiffAt ℝ 2
      (fun r : ℝ × FZ ↦ deriv (fun s ↦ Φ (s, r.2)) r.1) (t₀, φ z₀) := by
    have hf := hcomp_C3.fderiv_right (m := 2) (by norm_num)
    have hdir : ContDiffAt ℝ 2 (fun r : ℝ × FZ ↦ fderiv ℝ Φ r (1, 0)) (t₀, φ z₀) :=
      hf.clm_apply contDiffAt_const
    refine hdir.congr_of_eventuallyEq ?_
    obtain ⟨O, hO_nhds, hO_diff⟩ := hcomp_C3.contDiffOn (m := 1) (by norm_num) (by simp)
    filter_upwards [(hO_diff.differentiableOn one_ne_zero).eventually_differentiableAt hO_nhds]
      with r hr
    have hslice : HasDerivAt (fun s ↦ Φ (s, r.2)) (fderiv ℝ Φ r (1, 0)) r.1 := by
      simpa [Function.comp_def] using
        hr.hasFDerivAt.comp_hasDerivAt r.1 ((hasDerivAt_id r.1).prodMk (hasDerivAt_const r.1 r.2))
    exact hslice.deriv
  let Φ₁ : ℝ × FZ → ℝ := fun r ↦ deriv (fun s ↦ Φ (s, r.2)) r.1
  let Φ₂ : ℝ × FZ → ℝ := fun r ↦ deriv (fun s ↦ Φ₁ (s, r.2)) r.1
  have hcomp_d2 : ContDiffAt ℝ 1 Φ₂ (t₀, φ z₀) := by
    have hf := hcomp_d1.fderiv_right (m := 1) (by norm_num)
    have hdir : ContDiffAt ℝ 1 (fun r : ℝ × FZ ↦ fderiv ℝ Φ₁ r (1, 0)) (t₀, φ z₀) :=
      hf.clm_apply contDiffAt_const
    refine hdir.congr_of_eventuallyEq ?_
    obtain ⟨O, hO_nhds, hO_diff⟩ := hcomp_d1.contDiffOn (m := 1) (by norm_num) (by simp)
    filter_upwards [(hO_diff.differentiableOn one_ne_zero).eventually_differentiableAt hO_nhds]
      with r hr
    have hslice : HasDerivAt (fun s ↦ Φ₁ (s, r.2)) (fderiv ℝ Φ₁ r (1, 0)) r.1 := by
      simpa [Function.comp_def] using
        hr.hasFDerivAt.comp_hasDerivAt r.1 ((hasDerivAt_id r.1).prodMk (hasDerivAt_const r.1 r.2))
    exact hslice.deriv
  have hchart_cont : ContinuousAt (fun q : ℝ × Z ↦ (q.1, φ q.2)) (t₀, z₀) :=
    continuous_fst.continuousAt.prodMk
      ((continuousAt_extChartAt (I := JZ) z₀).comp (f := Prod.snd) continuous_snd.continuousAt)
  have hcomp_cont : ContinuousAt (fun q : ℝ × Z ↦ Φ₂ (q.1, φ q.2)) (t₀, z₀) :=
    ContinuousAt.comp (g := Φ₂) (f := fun q : ℝ × Z ↦ (q.1, φ q.2))
      hcomp_d2.continuousAt hchart_cont
  refine hcomp_cont.congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := JZ) z₀)] with q hq_src
  change deriv (fun s ↦ deriv (fun r ↦ F (r, q.2)) s) q.1 =
    deriv (fun s ↦ deriv (fun r ↦ F (r, φ.symm (φ q.2))) s) q.1
  rw [φ.left_inv hq_src]

/-- Second derivative at `t = 0` of a paired even function `t ↦ f(t) + f(-t)` for a `C^2` map. -/
private theorem hasDerivAt_deriv_paired_zero {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    HasDerivAt (deriv fun t ↦ f t + f (-t)) (2 * deriv (deriv f) 0) 0 := by
  obtain ⟨O, hO_nhds, hO_c2⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hO_nhds
  have hf_d1 : ∀ t, |t| < δ → HasDerivAt f (deriv f t) t := fun t ht ↦ by
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
      simpa [Metric.mem_ball, Real.dist_eq] using ht
    have hmem : O ∈ 𝓝 t :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ht_ball) hδ_sub
    exact ((hO_c2.contDiffAt hmem).differentiableAt (by norm_num)).hasDerivAt
  have hf'_diff : DifferentiableAt ℝ (deriv f) 0 :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hpair_d1 : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s ↦ f s + f (-s)) (deriv f t - deriv f (-t)) t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht
    have ht' : |t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have hd_pos := hf_d1 t ht'
    have hd_neg : HasDerivAt (fun s ↦ f (-s)) (-deriv f (-t)) t := by
      have hcomp := (hf_d1 (-t) (by simpa using ht')).comp t (hasDerivAt_id t).neg
      simpa [Function.comp_def] using hcomp
    simpa [sub_eq_add_neg] using hd_pos.fun_add hd_neg
  have hpair_d1_eq : (deriv fun s ↦ f s + f (-s)) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ deriv f t - deriv f (-t) := hpair_d1.mono fun t ht ↦ ht.deriv
  have hd2_pos : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 := hf'_diff.hasDerivAt
  have hd2_neg : HasDerivAt (fun t ↦ deriv f (-t)) (-deriv (deriv f) 0) 0 := by
    have h0 : HasDerivAt (deriv f) (deriv (deriv f) 0) (-(0 : ℝ)) := by simpa using hd2_pos
    simpa [Function.comp_def] using h0.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg
  have hd2_sum := (hd2_pos.fun_sub hd2_neg).congr_of_eventuallyEq hpair_d1_eq
  refine hd2_sum.congr_deriv ?_
  ring

/-- Local paired-flow `C^3` regularity and second-derivative evaluation at `t = 0` for a finite
family of smooth vector fields `V` in an orthonormal local frame `u`. -/
private theorem local_pairedSum_smooth_and_deriv2 {m p d : ℕ}
    {V : Fin m → Π y : M, TangentSpace I y}
    (hV : ∀ A, ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, V A y⟩ : TangentBundle I M)))
    {U : Set M} (hU : IsOpen U)
    {u : Fin d → Π y : M, TangentSpace I y}
    (hu : ∀ k, ContMDiffOn I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (u k y)) U)
    (hu_orth : ∀ y ∈ U, Orthonormal ℝ (fun k ↦ u k y))
    {x : M} (hx : x ∈ U) {c : Fin p → EuclideanSpace ℝ (Fin d)}
    (hc : c ∈ stiefel (EuclideanSpace ℝ (Fin d)) p) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin p → EuclideanSpace ℝ (Fin d)))) 𝓘(ℝ, ℝ) 3
      (fun q : ℝ × M × (Fin p → EuclideanSpace ℝ (Fin d)) ↦
        ∑ A : Fin m,
          (exteriorNorm p (exteriorFlowPushforward I p (V A) q.1 q.2.1
              (exteriorPower.ιMulti ℝ p (fun i ↦ ∑ k : Fin d, (q.2.2 i).ofLp k • u k q.2.1))) +
            exteriorNorm p (exteriorFlowPushforward I p (V A) (-q.1) q.2.1
              (exteriorPower.ιMulti ℝ p (fun i ↦ ∑ k : Fin d, (q.2.2 i).ofLp k • u k q.2.1)))))
      (0, (x, c)) ∧
      deriv (fun s ↦ deriv (fun r ↦
        ∑ A : Fin m,
          (exteriorNorm p (exteriorFlowPushforward I p (V A) r x
              (exteriorPower.ιMulti ℝ p (fun i ↦ ∑ k : Fin d, (c i).ofLp k • u k x))) +
            exteriorNorm p (exteriorFlowPushforward I p (V A) (-r) x
              (exteriorPower.ιMulti ℝ p (fun i ↦ ∑ k : Fin d, (c i).ofLp k • u k x))))) s) 0 =
        2 * ∑ A : Fin m, exteriorSecondVariation I p (V A) x
          (exteriorPower.ιMulti ℝ p (fun i ↦ ∑ k : Fin d, (c i).ofLp k • u k x)) := by
  let JP := 𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin p → EuclideanSpace ℝ (Fin d)))
  let h : Fin m → ℝ × M × (Fin p → EuclideanSpace ℝ (Fin d)) → ℝ := fun A q ↦
    exteriorNorm p (exteriorFlowPushforward I p (V A) q.1 q.2.1
      (exteriorPower.ιMulti ℝ p (fun i ↦ ∑ k : Fin d, (q.2.2 i).ofLp k • u k q.2.1)))
  let Gsum : ℝ × M × (Fin p → EuclideanSpace ℝ (Fin d)) → ℝ := fun q ↦
    ∑ A : Fin m, (h A q + h A (-q.1, q.2))
  have hh_at : ∀ A : Fin m, ContMDiffAt JP 𝓘(ℝ, ℝ) 3 (h A) (0, (x, c)) := fun A ↦
    (contMDiffAt_local_exteriorNorm_flowPushforward (hV A) hU hu hu_orth
      hx (mem_stiefel_iff.mp hc)).of_le (by simp : (3 : ℕ∞ω) ≤ ∞)
  have hG_smooth : ContMDiffAt JP 𝓘(ℝ, ℝ) 3 Gsum (0, (x, c)) := by
    refine ContMDiffAt.sum fun A _ ↦ (hh_at A).add ?_
    have hneg_map : ContMDiff JP JP 3 (fun q : ℝ × M × (Fin p → EuclideanSpace ℝ (Fin d)) ↦
        (-q.1, q.2)) := (contMDiff_fst.neg).prodMk contMDiff_snd
    have hp0 : (-(0 : ℝ), (x, c)) = ((0 : ℝ), (x, c)) := by simp
    exact ContMDiffAt.comp_of_eq (I' := JP) (g := h A) (hh_at A) hneg_map.contMDiffAt hp0
  have hh_c2 : ∀ A : Fin m, ContDiffAt ℝ 2 (fun t ↦ h A (t, (x, c))) 0 := fun A ↦ by
    have hslice : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 (fun t : ℝ ↦ h A (t, (x, c))) 0 :=
      ContMDiffAt.comp (I' := JP) (g := h A) (0 : ℝ) ((hh_at A).of_le (by norm_num))
        (contMDiffAt_id.prodMk contMDiffAt_const)
    exact contMDiffAt_iff_contDiffAt.mp hslice
  have hterm_d2 : ∀ A : Fin m, HasDerivAt
      (deriv fun t ↦ h A (t, (x, c)) + h A (-t, (x, c)))
      (2 * exteriorSecondVariation I p (V A) x
        (exteriorPower.ιMulti ℝ p (fun i ↦ ∑ k : Fin d, (c i).ofLp k • u k x))) 0 := fun A ↦ by
    rw [exteriorSecondVariation_def]
    exact hasDerivAt_deriv_paired_zero (hh_c2 A)
  have hsum_d1 : (deriv fun r ↦ Gsum (r, (x, c))) =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ ∑ A : Fin m, deriv (fun r ↦ h A (r, (x, c)) + h A (-r, (x, c))) s := by
    have hall : ∀ A : Fin m, ∀ᶠ s in 𝓝 (0 : ℝ),
        DifferentiableAt ℝ (fun r ↦ h A (r, (x, c)) + h A (-r, (x, c))) s := fun A ↦ by
      have hneg_at : ContDiffAt ℝ 2 (fun r ↦ h A (-r, (x, c))) 0 :=
        (by simpa using hh_c2 A : ContDiffAt ℝ 2 (fun r ↦ h A (r, (x, c))) (-(0 : ℝ))).comp
          0 contDiff_neg.contDiffAt
      have hc2 : ContDiffAt ℝ 2 (fun r ↦ h A (r, (x, c)) + h A (-r, (x, c))) 0 :=
        (hh_c2 A).add hneg_at
      obtain ⟨O, hO, hOc⟩ := hc2.contDiffOn (m := 1) (by norm_num) (by simp)
      exact (hOc.differentiableOn one_ne_zero).eventually_differentiableAt hO
    filter_upwards [Filter.eventually_all.mpr hall] with s hs
    exact (HasDerivAt.fun_sum fun A _ ↦ (hs A).hasDerivAt).deriv
  have hsum_d2 : HasDerivAt
      (fun s ↦ ∑ A : Fin m, deriv (fun r ↦ h A (r, (x, c)) + h A (-r, (x, c))) s)
      (∑ A : Fin m, 2 * exteriorSecondVariation I p (V A) x
        (exteriorPower.ιMulti ℝ p (fun i ↦ ∑ k : Fin d, (c i).ofLp k • u k x))) 0 :=
    HasDerivAt.fun_sum fun A _ ↦ hterm_d2 A
  refine ⟨hG_smooth, ?_⟩
  rw [(hsum_d2.congr_of_eventuallyEq hsum_d1).deriv, ← Finset.mul_sum]

/-- Abstract `C^3` compactness margin and Taylor contraction on a compact set `KS` for an even
paired function `Gsum : ℝ × Z → ℝ` with `Gsum(0, z) = C₀` and `∂²_t Gsum(0, z) < 0`. -/
private theorem exists_margin_and_taylor_contraction_of_even
    {FZ : Type*} [NormedAddCommGroup FZ] [NormedSpace ℝ FZ]
    {HZ : Type*} [TopologicalSpace HZ] {JZ : ModelWithCorners ℝ FZ HZ} [JZ.Boundaryless]
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z] [IsManifold JZ 3 Z]
    {KS : Set Z} (hKS_comp : IsCompact KS) (hKS_ne : KS.Nonempty)
    {Gsum : ℝ × Z → ℝ} {C₀ : ℝ}
    (hG_smooth : ∀ z ∈ KS, ContMDiffAt (𝓘(ℝ, ℝ).prod JZ) 𝓘(ℝ, ℝ) 3 Gsum (0, z))
    (hG_even : ∀ t z, Gsum (-t, z) = Gsum (t, z))
    (hG0 : ∀ z ∈ KS, Gsum (0, z) = C₀)
    (hG2_neg : ∀ z ∈ KS, deriv (fun s ↦ deriv (fun r ↦ Gsum (r, z)) s) 0 < 0) :
    ∃ κ > 0, ∃ τ₀ > 0,
      (∀ z ∈ KS, deriv (fun s ↦ deriv (fun r ↦ Gsum (r, z)) s) 0 ≤ -2 * κ) ∧
      (∀ t ∈ Set.Icc 0 τ₀, ∀ z ∈ KS, Gsum (t, z) ≤ C₀ - κ * t ^ 2 / 2) := by
  let JP := 𝓘(ℝ, ℝ).prod JZ
  have hopen_C3 : IsOpen {q | ContMDiffAt JP 𝓘(ℝ, ℝ) 3 Gsum q} :=
    TauCeti.isOpen_setOfPred_contMDiffAt (by simp)
  have hsub : ({0} : Set ℝ) ×ˢ KS ⊆ {q | ContMDiffAt JP 𝓘(ℝ, ℝ) 3 Gsum q} := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    change t ∈ ({0} : Set ℝ) at ht
    rw [Set.mem_singleton_iff.mp ht]
    exact hG_smooth z hz
  obtain ⟨W_t, W_z, hWt_open, hWz_open, h0_Wt, hKS_Wz, hW_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hKS_comp hopen_C3 hsub
  let G2 : ℝ × Z → ℝ := fun q ↦ deriv (fun s ↦ deriv (fun r ↦ Gsum (r, q.2)) s) q.1
  have hG2_cont : ∀ q ∈ W_t ×ˢ W_z, ContinuousAt G2 q := by
    rintro ⟨t₀, z₀⟩ hq
    exact continuousAt_deriv_deriv_fst (hW_sub hq)
  have hQ_contOn : ContinuousOn (fun z ↦ G2 (0, z)) KS := fun z hz ↦
    ((hG2_cont (0, z) ⟨h0_Wt (Set.mem_singleton 0), hKS_Wz hz⟩).comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  obtain ⟨z_max, hz_max, hmax⟩ := hKS_comp.exists_isMaxOn hKS_ne hQ_contOn
  have hmax_neg : G2 (0, z_max) < 0 := hG2_neg z_max hz_max
  let κ : ℝ := -G2 (0, z_max) / 4
  have hκ_pos : 0 < κ := by dsimp only [κ]; linarith
  have hQ_bound : ∀ z ∈ KS, G2 (0, z) ≤ -2 * κ := fun z hz ↦ by
    have hle : G2 (0, z) ≤ G2 (0, z_max) := hmax hz
    dsimp only [κ]
    linarith
  let U_neg : Set (ℝ × Z) := {q ∈ W_t ×ˢ W_z | G2 q < -κ}
  have hU_neg_open : IsOpen U_neg := by
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨hqW, hq_lt⟩
    exact Filter.inter_mem ((hWt_open.prod hWz_open).mem_nhds hqW)
      ((hG2_cont q hqW).eventually (isOpen_Iio.mem_nhds hq_lt))
  have h0_U_neg : ({0} : Set ℝ) ×ˢ KS ⊆ U_neg := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    change t ∈ ({0} : Set ℝ) at ht
    rw [Set.mem_singleton_iff.mp ht]
    refine ⟨⟨h0_Wt (Set.mem_singleton 0), hKS_Wz hz⟩, ?_⟩
    have hle : G2 (0, z) ≤ G2 (0, z_max) := hmax hz
    dsimp only [κ]
    linarith
  obtain ⟨V_t, V_z, hVt_open, _, h0_Vt, hKS_Vz, hV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hKS_comp hU_neg_open h0_U_neg
  obtain ⟨τ₀, hτ₀_pos, hball_Vt⟩ := Metric.isOpen_iff.mp hVt_open 0 (h0_Vt (Set.mem_singleton 0))
  refine ⟨κ, hκ_pos, τ₀ / 2, half_pos hτ₀_pos, hQ_bound, fun t ht z hz ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ Gsum (s, z)
  have hs_Vt : ∀ s ∈ Set.Icc 0 t, s ∈ V_t := fun s hs ↦ by
    refine hball_Vt ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2, ht.2]
  have hg_c3 : ∀ s ∈ Set.Icc 0 t, ContDiffAt ℝ 3 g s := fun s hs ↦ by
    have hq_mem : (s, z) ∈ W_t ×ˢ W_z := (hV_sub ⟨hs_Vt s hs, hKS_Vz hz⟩).1
    have hm_at : ContMDiffAt JP 𝓘(ℝ, ℝ) 3 Gsum (s, z) := hW_sub hq_mem
    exact contMDiffAt_iff_contDiffAt.mp
      (ContMDiffAt.comp (I' := JP) (g := Gsum) s hm_at (contMDiffAt_id.prodMk contMDiffAt_const))
  have hg_d1 : ∀ s ∈ Set.Icc 0 t, HasDerivAt g (deriv g s) s := fun s hs ↦
    ((hg_c3 s hs).differentiableAt (by norm_num)).hasDerivAt
  have hg_d2 : ∀ s ∈ Set.Icc 0 t, HasDerivAt (deriv g) (deriv (deriv g) s) s := fun s hs ↦
    (((hg_c3 s hs).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hg'0 : deriv g 0 = 0 := by
    have hd := hg_d1 0 ⟨le_rfl, ht.1⟩
    have hd_neg : HasDerivAt (fun s ↦ g (-s)) (-deriv g 0) 0 := by
      simpa [Function.comp_def] using
        (by simpa using hd : HasDerivAt g (deriv g 0) (-(0 : ℝ))).comp (0 : ℝ)
          (hasDerivAt_id (0 : ℝ)).neg
    have hev : (fun s ↦ g (-s)) = g := funext fun s ↦ hG_even s z
    rw [hev] at hd_neg
    linarith [hd.unique hd_neg]
  have hg''_le : ∀ s ∈ Set.Icc 0 t, deriv (deriv g) s ≤ -κ := fun s hs ↦ by
    have hlt : G2 (s, z) < -κ := (hV_sub ⟨hs_Vt s hs, hKS_Vz hz⟩).2
    exact hlt.le
  have hmvt := le_sub_half_sq_of_deriv2_le ht.1 hg_d1 hg_d2 hg'0 hg''_le
  rw [show g 0 = C₀ from hG0 z hz] at hmvt
  exact hmvt

/-- Local compactness and `C^2` Taylor contraction on a compact subset `K ⊆ U` inside a single
orthonormal local frame `u`: if `∑_A Q_e(V_A) < 0` on `K`, there exist `κ > 0` and `τ > 0`
bounding `∑_A Q_e(V_A) ≤ -κ` and the paired-flow sum on `[0, τ]` uniformly over `K`. -/
private theorem exists_local_margin_and_contraction {m p d : ℕ}
    {V : Fin m → Π y : M, TangentSpace I y}
    (hV : ∀ A, ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, V A y⟩ : TangentBundle I M)))
    {U K : Set M} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hK_ne : K.Nonempty)
    {u : Fin d → Π y : M, TangentSpace I y}
    (hu : ∀ k, ContMDiffOn I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (u k y)) U)
    (hu_orth : ∀ y ∈ U, Orthonormal ℝ (fun k ↦ u k y))
    (hneg : ∀ x ∈ K, ∀ e : Fin p → TangentSpace I x, Orthonormal ℝ e →
      (∑ A : Fin m, exteriorSecondVariation I p (V A) x (exteriorPower.ιMulti ℝ p e)) < 0) :
    (stiefel (EuclideanSpace ℝ (Fin d)) p).Nonempty →
    ∃ κ > 0, ∃ τ₀ > 0,
      (∀ x ∈ K, ∀ c ∈ stiefel (EuclideanSpace ℝ (Fin d)) p,
        (∑ A : Fin m, exteriorSecondVariation I p (V A) x
          (exteriorPower.ιMulti ℝ p (fun i ↦ ∑ k, (c i).ofLp k • u k x))) ≤ -κ) ∧
      (∀ t ∈ Set.Icc 0 τ₀, ∀ x ∈ K, ∀ c ∈ stiefel (EuclideanSpace ℝ (Fin d)) p,
        (∑ A : Fin m,
          (exteriorNorm p (exteriorFlowPushforward I p (V A) t x
              (exteriorPower.ιMulti ℝ p (fun i ↦ ∑ k, (c i).ofLp k • u k x))) +
            exteriorNorm p (exteriorFlowPushforward I p (V A) (-t) x
              (exteriorPower.ιMulti ℝ p (fun i ↦ ∑ k, (c i).ofLp k • u k x))))) ≤
          2 * (m : ℝ) - κ * t ^ 2 / 2) := by
  intro hst_ne
  let S := stiefel (EuclideanSpace ℝ (Fin d)) p
  let frame : ∀ (y : M) (c : Fin p → EuclideanSpace ℝ (Fin d)), Fin p → TangentSpace I y :=
    fun y c i ↦ ∑ k : Fin d, (c i).ofLp k • u k y
  have hframe_orth : ∀ {y : M} {c : Fin p → EuclideanSpace ℝ (Fin d)},
      y ∈ U → c ∈ S → Orthonormal ℝ (frame y c) := fun {y c} hy hc ↦ by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only [frame]
    simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    have huy := orthonormal_iff_ite.mp (hu_orth y hy)
    have hstep : (∑ k : Fin d, ∑ l : Fin d,
        (c i).ofLp k * ((c j).ofLp l * ⟪u k y, u l y⟫)) =
        ∑ k : Fin d, (c i).ofLp k * (c j).ofLp k :=
      Finset.sum_congr rfl fun k _ ↦ by simp [huy k]
    rw [hstep]
    have hc_in : ⟪c i, c j⟫ = ∑ k : Fin d, (c i).ofLp k * (c j).ofLp k := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
    rw [← hc_in]
    exact orthonormal_iff_ite.mp (mem_stiefel_iff.mp hc) i j
  let Gsum : ℝ × M × (Fin p → EuclideanSpace ℝ (Fin d)) → ℝ := fun q ↦
    ∑ A : Fin m,
      (exteriorNorm p (exteriorFlowPushforward I p (V A) q.1 q.2.1
          (exteriorPower.ιMulti ℝ p (frame q.2.1 q.2.2))) +
        exteriorNorm p (exteriorFlowPushforward I p (V A) (-q.1) q.2.1
          (exteriorPower.ιMulti ℝ p (frame q.2.1 q.2.2))))
  have hinfo : ∀ z ∈ K ×ˢ S,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, Fin p → EuclideanSpace ℝ (Fin d)))) 𝓘(ℝ, ℝ) 3 Gsum
        (0, z) ∧
      deriv (fun s ↦ deriv (fun r ↦ Gsum (r, z)) s) 0 =
        2 * ∑ A : Fin m, exteriorSecondVariation I p (V A) z.1
          (exteriorPower.ιMulti ℝ p (frame z.1 z.2)) := fun z hz ↦
    local_pairedSum_smooth_and_deriv2 hV hU hu hu_orth (hKU hz.1) hz.2
  have hG_even : ∀ t z, Gsum (-t, z) = Gsum (t, z) := fun t z ↦ by
    dsimp only [Gsum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [neg_neg, add_comm]
  have hG0 : ∀ z ∈ K ×ˢ S, Gsum (0, z) = 2 * (m : ℝ) := fun z hz ↦ by
    dsimp only [Gsum]
    have hfl : ∀ A, (flowOf (V A) 0 : M → M) = id := fun A ↦ funext (flowOf_zero (V A))
    have hterm : ∀ A : Fin m,
        exteriorNorm p (exteriorFlowPushforward I p (V A) 0 z.1
          (exteriorPower.ιMulti ℝ p (frame z.1 z.2))) = 1 := fun A ↦ by
      rw [exteriorFlowPushforward_ιMulti, exteriorNorm_def, exteriorInner_ιMulti_self]
      suffices (Matrix.gram ℝ fun i : Fin p ↦
          mfderiv I I (flowOf (V A) 0) z.1 (frame z.1 z.2 i)) = 1 by
        rw [this, Matrix.det_one, Real.sqrt_one]
      ext i j
      simp only [Matrix.gram_apply, Matrix.one_apply]
      rw [inner_tangentSpace_congr_base (flowOf_zero (V A) z.1) _ _ (frame z.1 z.2 i)
        (frame z.1 z.2 j) (by rw [hfl A]; simp [mfderiv_id]) (by rw [hfl A]; simp [mfderiv_id])]
      exact orthonormal_iff_ite.mp (hframe_orth (hKU hz.1) hz.2) i j
    have hpair : ∀ A : Fin m,
        exteriorNorm p (exteriorFlowPushforward I p (V A) 0 z.1
            (exteriorPower.ιMulti ℝ p (frame z.1 z.2))) +
          exteriorNorm p (exteriorFlowPushforward I p (V A) (-0) z.1
            (exteriorPower.ιMulti ℝ p (frame z.1 z.2))) = 2 := fun A ↦ by
      rw [neg_zero, hterm A]; norm_num
    simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have : IsManifold I 3 M := (inferInstance : IsManifold I ∞ M).of_le (by simp)
  have : IsManifold (I.prod 𝓘(ℝ, Fin p → EuclideanSpace ℝ (Fin d))) 3
      (M × (Fin p → EuclideanSpace ℝ (Fin d))) := inferInstance
  obtain ⟨κ, hκ, τ₀, hτ₀, hQ2, hGb⟩ := exists_margin_and_taylor_contraction_of_even
    (JZ := I.prod 𝓘(ℝ, Fin p → EuclideanSpace ℝ (Fin d)))
    (hK.prod (isCompact_stiefel (EuclideanSpace ℝ (Fin d)) p)) (hK_ne.prod hst_ne)
    (fun z hz ↦ (hinfo z hz).1) hG_even hG0
    (fun z hz ↦ by
      rw [(hinfo z hz).2]
      linarith [hneg z.1 hz.1 (frame z.1 z.2) (hframe_orth (hKU hz.1) hz.2)])
  refine ⟨κ, hκ, τ₀, hτ₀, fun x hx c hc ↦ ?_, fun t ht x hx c hc ↦ hGb t ht (x, c) ⟨hx, hc⟩⟩
  have hle := hQ2 (x, c) ⟨hx, hc⟩
  rw [(hinfo (x, c) ⟨hx, hc⟩).2] at hle
  linarith

/-- **Uniform margin and paired-flow contraction on compact manifolds.** Let `M` be a compact
smooth boundaryless Riemannian manifold and `V₁, …, V_m` (`m > 0`) smooth vector fields such that
`∑_A Q_P(V_A) < 0` for every `x ∈ M` and every `p`-dimensional subspace `P ≤ T_x M`. Then:
1. There exists `κ > 0` such that `∑_A Q_ξ(V_A) ≤ -κ` for every `x ∈ M` and every orthonormal
   `p`-frame `e` at `x` (`ξ = e₁ ∧ ⋯ ∧ e_p`).
2. There exists `τ > 0` such that `ρ = 1 - κ * τ^2 / (4 * m) ∈ (0, 1)` and for every `x ∈ M` and
   orthonormal `p`-frame `e` at `x`,
   `∑_A (‖(φ_τ^{V_A})_* ξ‖ + ‖(φ_{-τ}^{V_A})_* ξ‖) ≤ 2 * m - κ * τ^2 / 2 = 2 * m * ρ`. -/
theorem exists_uniform_margin_and_pairedFlow_contraction [CompactSpace M] {m p : ℕ} (hm : 0 < m)
    {V : Fin m → Π y : M, TangentSpace I y}
    (hV : ∀ A, ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, V A y⟩ : TangentBundle I M)))
    (hneg : ∀ (x : M) (P : Submodule ℝ (TangentSpace I x)),
      Module.finrank ℝ P = p → (∑ A : Fin m, subspaceSecondVariation I (V A) x P) < 0) :
    ∃ κ > 0, ∃ τ > 0,
      1 - κ * τ ^ 2 / (4 * (m : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ (x : M) {e : Fin p → TangentSpace I x}, Orthonormal ℝ e →
        (∑ A : Fin m, exteriorSecondVariation I p (V A) x (exteriorPower.ιMulti ℝ p e)) ≤ -κ) ∧
      (∀ (x : M) {e : Fin p → TangentSpace I x}, Orthonormal ℝ e →
        (∑ A : Fin m,
          (exteriorNorm p (exteriorFlowPushforward I p (V A) τ x (exteriorPower.ιMulti ℝ p e)) +
            exteriorNorm p (exteriorFlowPushforward I p (V A) (-τ) x
              (exteriorPower.ιMulti ℝ p e)))) ≤
          2 * (m : ℝ) - κ * τ ^ 2 / 2) := by
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  by_cases hM : Nonempty M
  · by_cases hp_dim : p ≤ Module.finrank ℝ E
    · have : LocallyCompactSpace H := I.locallyCompactSpace
      have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
      have : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
        simpa [WithTop.top_add] using (inferInstance : IsManifold I ∞ M)
      have : ContMDiffVectorBundle ∞ E (TangentSpace I) I :=
        TangentBundle.contMDiffVectorBundle (I := I) (M := M)
      let d := Module.finrank ℝ E
      have hst_ne : (stiefel (EuclideanSpace ℝ (Fin d)) p).Nonempty := by
        rw [nonempty_stiefel, finrank_euclideanSpace_fin]
        exact hp_dim
      have hneg_frame : ∀ (x : M) (e : Fin p → TangentSpace I x), Orthonormal ℝ e →
          (∑ A : Fin m, exteriorSecondVariation I p (V A) x (exteriorPower.ιMulti ℝ p e)) < 0 := by
        intro x e he
        let P := Submodule.span ℝ (Set.range e)
        have hdimP : Module.finrank ℝ P = p := by
          rw [finrank_span_eq_card he.linearIndependent, Fintype.card_fin]
        have heq : ∀ A, subspaceSecondVariation I (V A) x P =
            exteriorSecondVariation I p (V A) x (exteriorPower.ιMulti ℝ p e) :=
          fun A ↦ subspaceSecondVariation_eq_of_orthonormal I (V A) x P he rfl
        simpa [heq] using hneg x P hdimP
      have hloc : ∀ x₀ : M, ∃ W : Set M, IsOpen W ∧ x₀ ∈ W ∧
          ∃ κ > 0, ∃ τ₀ > 0,
            (∀ x ∈ W, ∀ {e : Fin p → TangentSpace I x}, Orthonormal ℝ e →
              (∑ A : Fin m, exteriorSecondVariation I p (V A) x (exteriorPower.ιMulti ℝ p e)) ≤
                -κ) ∧
            (∀ t ∈ Set.Icc 0 τ₀, ∀ x ∈ W, ∀ {e : Fin p → TangentSpace I x}, Orthonormal ℝ e →
              (∑ A : Fin m,
                (exteriorNorm p (exteriorFlowPushforward I p (V A) t x
                    (exteriorPower.ιMulti ℝ p e)) +
                  exteriorNorm p (exteriorFlowPushforward I p (V A) (-t) x
                    (exteriorPower.ιMulti ℝ p e)))) ≤
                2 * (m : ℝ) - κ * t ^ 2 / 2) := fun x₀ ↦ by
        obtain ⟨U, hU_open, hx₀U, u, hu_frame, hu_orth⟩ :=
          TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I)
            (n := ∞) x₀
        obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds x₀
        obtain ⟨V₀, hV₀_sub, hV₀_open, hx₀_V₀⟩ := _root_.mem_nhds_iff.mp
          (Filter.inter_mem hK_nhds (hU_open.mem_nhds hx₀U))
        obtain ⟨K₀, hK₀_comp, hx₀_intK₀, hK₀_sub⟩ := exists_compact_subset hV₀_open hx₀_V₀
        have hK₀_U : K₀ ⊆ U := fun y hy ↦ (hV₀_sub (hK₀_sub hy)).2
        obtain ⟨κ, hκ, τ₀, hτ₀, hQb, hGb⟩ := exists_local_margin_and_contraction hV
          hU_open hK₀_comp hK₀_U ⟨x₀, interior_subset hx₀_intK₀⟩
          (fun k ↦ hu_frame.contMDiffOn k) hu_orth
          (fun x _ e he ↦ hneg_frame x e he) hst_ne
        have hrep : ∀ x ∈ K₀, ∀ {e : Fin p → TangentSpace I x}, Orthonormal ℝ e →
            ∃ c ∈ stiefel (EuclideanSpace ℝ (Fin d)) p,
              e = fun i ↦ ∑ k : Fin d, (c i).ofLp k • u k x := fun x hx {e} he ↦ by
          let c : Fin p → EuclideanSpace ℝ (Fin d) :=
            fun i ↦ WithLp.toLp 2 (fun k ↦ ⟪u k x, e i⟫)
          let hu_b : OrthonormalBasis (Fin d) ℝ (TangentSpace I x) :=
            (Module.Basis.mk (hu_orth x (hK₀_U hx)).linearIndependent
              (hu_frame.generating (hK₀_U hx)).ge).toOrthonormalBasis
              (by simpa using hu_orth x (hK₀_U hx))
          have hu_b_apply : ∀ k, hu_b k = u k x := fun k ↦ by simp [hu_b]
          have he_eq : ∀ i, e i = ∑ k : Fin d, (c i).ofLp k • u k x := fun i ↦ by
            have hrepr := (hu_b.sum_repr' (e i)).symm
            simpa [c, hu_b_apply] using hrepr
          have hc_orth : Orthonormal ℝ c := by
            rw [orthonormal_iff_ite]
            intro i j
            have hin : ⟪e i, e j⟫ = ∑ k : Fin d, (c i).ofLp k * (c j).ofLp k := by
              conv_lhs => rw [he_eq i, he_eq j]
              simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
              have huy := orthonormal_iff_ite.mp (hu_orth x (hK₀_U hx))
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp [huy k]
            have hcl : ⟪c i, c j⟫ = ∑ k : Fin d, (c i).ofLp k * (c j).ofLp k := by
              rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
            rw [hcl, ← hin]
            exact orthonormal_iff_ite.mp he i j
          exact ⟨c, mem_stiefel_iff.mpr hc_orth, funext he_eq⟩
        refine ⟨interior K₀, isOpen_interior, hx₀_intK₀, κ, hκ, τ₀, hτ₀, ?_, ?_⟩
        · intro x hx e he
          obtain ⟨c, hc, rfl⟩ := hrep x (interior_subset hx) he
          exact hQb x (interior_subset hx) c hc
        · intro t ht x hx e he
          obtain ⟨c, hc, rfl⟩ := hrep x (interior_subset hx) he
          exact hGb t ht x (interior_subset hx) c hc
      choose W hW_open hxW κ_loc hκ_loc τ_loc hτ_loc hQ_loc hG_loc using hloc
      obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover W hW_open
        fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxW x⟩
      have hs_ne : s.Nonempty := by
        rcases hM with ⟨x₀⟩
        obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ x₀))
        exact ⟨y, hy⟩
      let κ := s.inf' hs_ne κ_loc
      have hκ_pos : 0 < κ := (Finset.lt_inf'_iff hs_ne).mpr fun y _ ↦ hκ_loc y
      let τ₁ := s.inf' hs_ne τ_loc
      have hτ₁_pos : 0 < τ₁ := (Finset.lt_inf'_iff hs_ne).mpr fun y _ ↦ hτ_loc y
      let τ := min τ₁ (Real.sqrt ((2 * (m : ℝ)) / κ) / 2)
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hτ_pos : 0 < τ := lt_min hτ₁_pos (half_pos (Real.sqrt_pos.mpr (by positivity)))
      have hρ_mem : 1 - κ * τ ^ 2 / (4 * (m : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 := by
        have hpos_term : 0 < κ * τ ^ 2 / (4 * (m : ℝ)) := by positivity
        have hτ_le : τ ≤ Real.sqrt ((2 * (m : ℝ)) / κ) / 2 := min_le_right _ _
        have hτ_sq : τ ^ 2 ≤ ((2 * (m : ℝ)) / κ) / 4 := by
          have hnonneg : 0 ≤ Real.sqrt ((2 * (m : ℝ)) / κ) / 2 := by positivity
          calc
            τ ^ 2 ≤ (Real.sqrt ((2 * (m : ℝ)) / κ) / 2) ^ 2 :=
              sq_le_sq' (by linarith) hτ_le
            _ = (Real.sqrt ((2 * (m : ℝ)) / κ)) ^ 2 / 4 := by ring
            _ = ((2 * (m : ℝ)) / κ) / 4 := by rw [Real.sq_sqrt (by positivity)]
        have hlt_one : κ * τ ^ 2 / (4 * (m : ℝ)) < 1 := by
          have hle_eighth : κ * τ ^ 2 / (4 * (m : ℝ)) ≤ 1 / 8 := by
            have hmul : κ * τ ^ 2 ≤ (m : ℝ) / 2 := by
              have h := mul_le_mul_of_nonneg_left hτ_sq hκ_pos.le
              have hsimp : κ * (2 * (m : ℝ) / κ / 4) = (m : ℝ) / 2 := by
                field_simp [hκ_pos.ne']
                ring
              linarith
            rw [div_le_iff₀ (by positivity)]
            linarith
          linarith
        exact ⟨by linarith, by linarith⟩
      refine ⟨κ, hκ_pos, τ, hτ_pos, hρ_mem, ?_, ?_⟩
      · intro x e he
        obtain ⟨y, hy_s, hx_Wy⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ x))
        have hκ_le : κ ≤ κ_loc y := Finset.inf'_le κ_loc hy_s
        linarith [hQ_loc y x hx_Wy he]
      · intro x e he
        obtain ⟨y, hy_s, hx_Wy⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ x))
        have hκ_le : κ ≤ κ_loc y := Finset.inf'_le κ_loc hy_s
        have hτ_le : τ ≤ τ_loc y := (min_le_left _ _).trans (Finset.inf'_le τ_loc hy_s)
        have h1 := hG_loc y τ ⟨hτ_pos.le, hτ_le⟩ x hx_Wy he
        have hmono : κ * τ ^ 2 / 2 ≤ κ_loc y * τ ^ 2 / 2 := by
          nlinarith [sq_nonneg τ]
        linarith
    · -- Vacuous frame case `p > finrank ℝ E`: no orthonormal `p`-frame exists at any `x`.
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      refine ⟨1, zero_lt_one, 1, zero_lt_one, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · rw [sub_pos, div_lt_one (by positivity)]
          linarith
        · have : (0 : ℝ) < 1 * 1 ^ 2 / (4 * m) := by positivity
          linarith
      · intro x e he
        exfalso
        have hcard := he.linearIndependent.fintype_card_le_finrank
        rw [Fintype.card_fin, TauCeti.finrank_tangentSpace] at hcard
        omega
      · intro x e he
        exfalso
        have hcard := he.linearIndependent.fintype_card_le_finrank
        rw [Fintype.card_fin, TauCeti.finrank_tangentSpace] at hcard
        omega
  · -- Empty manifold case.
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    refine ⟨1, zero_lt_one, 1, zero_lt_one, ?_, fun x ↦ (hM ⟨x⟩).elim, fun x ↦ (hM ⟨x⟩).elim⟩
    refine ⟨?_, ?_⟩
    · rw [sub_pos, div_lt_one (by positivity)]
      linarith
    · have : (0 : ℝ) < 1 * 1 ^ 2 / (4 * m) := by positivity
      linarith

/-- Corollary extracting the uniform pointwise second-variation margin `κ > 0` on compact `M`. -/
theorem exists_uniform_margin_sum_exteriorSecondVariation [CompactSpace M] {m p : ℕ} (hm : 0 < m)
    {V : Fin m → Π y : M, TangentSpace I y}
    (hV : ∀ A, ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, V A y⟩ : TangentBundle I M)))
    (hneg : ∀ (x : M) (P : Submodule ℝ (TangentSpace I x)),
      Module.finrank ℝ P = p → (∑ A : Fin m, subspaceSecondVariation I (V A) x P) < 0) :
    ∃ κ > 0, ∀ (x : M) {e : Fin p → TangentSpace I x}, Orthonormal ℝ e →
      (∑ A : Fin m, exteriorSecondVariation I p (V A) x (exteriorPower.ιMulti ℝ p e)) ≤ -κ := by
  obtain ⟨κ, hκ, _, _, _, hQ, _⟩ := exists_uniform_margin_and_pairedFlow_contraction hm hV hneg
  exact ⟨κ, hκ, hQ⟩

end CompactnessContraction

section IteratedDecay

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Abstract paired-flow single-step contraction and iterated geometric decay.**
Given `m > 0`, a contraction factor `ρ ∈ (0, 1)`, an action `act : (M → M) → α → α` with
`act id = id` and `act (f ∘ g) = act f ∘ act g`, and a nonnegative functional `area : α → ℝ`
satisfying the paired-flow average bound
`∑_A (area (act (flowOf (V A) τ) K) + area (act (flowOf (V A) (-τ)) K)) ≤ 2 * m * ρ * area K`
for all `K : α`, every `K₀ : α` admits a sequence `ψ : ℕ → (M → M)` obtained by composing
`j` single-step flows `flowOf (V A_r) (±τ)` (`ψ 0 = id`) such that
`area (act (ψ j) K₀) ≤ ρ ^ j * area K₀` for all `j` and `area (act (ψ j) K₀) → 0` as `j → ∞`. -/
theorem exists_iterated_pairedFlow_decay {α : Type*} {m : ℕ} (hm : 0 < m)
    (V : Fin m → Π y : M, TangentSpace I y) {τ ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (act : (M → M) → α → α) (hact_id : ∀ K, act id K = K)
    (hact_comp : ∀ f g K, act (f ∘ g) K = act f (act g K))
    (area : α → ℝ) (harea_nonneg : ∀ K, 0 ≤ area K)
    (hsum_le : ∀ K,
      (∑ A : Fin m, (area (act (flowOf (V A) τ) K) + area (act (flowOf (V A) (-τ)) K))) ≤
        2 * (m : ℝ) * ρ * area K)
    (K₀ : α) :
    ∃ (steps : ℕ → Fin m × Bool),
      let ψ : ℕ → (M → M) := fun j ↦
        Nat.rec id (fun r prev ↦
          flowOf (V (steps r).1) (if (steps r).2 then τ else -τ) ∘ prev) j
      (∀ j : ℕ, area (act (ψ j) K₀) ≤ ρ ^ j * area K₀) ∧
        Filter.Tendsto (fun j ↦ area (act (ψ j) K₀)) Filter.atTop (𝓝 0) := by
  have hstep : ∀ K : α, ∃ p : Fin m × Bool,
      area (act (flowOf (V p.1) (if p.2 then τ else -τ)) K) ≤ ρ * area K := fun K ↦ by
    by_contra! hgt
    have hsum_gt : 2 * (m : ℝ) * ρ * area K <
        ∑ A : Fin m, (area (act (flowOf (V A) τ) K) + area (act (flowOf (V A) (-τ)) K)) := by
      have hA : ∀ A : Fin m, 2 * ρ * area K <
          area (act (flowOf (V A) τ) K) + area (act (flowOf (V A) (-τ)) K) := fun A ↦ by
        have h1 := hgt (A, true)
        have h2 := hgt (A, false)
        simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
        linarith
      have : Finset.univ.Nonempty (α := Fin m) :=
        have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; Finset.univ_nonempty
      have hlt := Finset.sum_lt_sum_of_nonempty this fun A _ ↦ hA A
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
      linarith
    linarith [hsum_le K]
  choose nextStep hnextStep using hstep
  let state : ℕ → α := fun j ↦
    Nat.rec K₀ (fun _ prevK ↦
      act (flowOf (V (nextStep prevK).1) (if (nextStep prevK).2 then τ else -τ)) prevK) j
  let steps : ℕ → Fin m × Bool := fun r ↦ nextStep (state r)
  let ψ : ℕ → (M → M) := fun j ↦
    Nat.rec id (fun r prev ↦
      flowOf (V (steps r).1) (if (steps r).2 then τ else -τ) ∘ prev) j
  have hstate_eq : ∀ j : ℕ, act (ψ j) K₀ = state j := fun j ↦ by
    induction j with
    | zero => exact hact_id K₀
    | succ r ih =>
      change act (flowOf (V (steps r).1) (if (steps r).2 then τ else -τ) ∘ ψ r) K₀ = _
      rw [hact_comp, ih]
  have hdecay : ∀ j : ℕ, area (act (ψ j) K₀) ≤ ρ ^ j * area K₀ := fun j ↦ by
    rw [hstate_eq j]
    induction j with
    | zero => simp [state]
    | succ r ih =>
      calc
        area (state (r + 1)) ≤ ρ * area (state r) := hnextStep (state r)
        _ ≤ ρ * (ρ ^ r * area K₀) := mul_le_mul_of_nonneg_left ih hρ.1.le
        _ = ρ ^ (r + 1) * area K₀ := by ring
  refine ⟨steps, hdecay, ?_⟩
  refine squeeze_zero (fun j ↦ harea_nonneg _) hdecay ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).mul_const (area K₀)

end IteratedDecay


/-! ### 2. Round-sphere height-gradient witnesses -/

section SphereWitnesses

/-- The Levi-Civita covariant derivative of a sphere height-gradient vector field
`V_a(q) = grad (q ↦ ⟪a, q⟫)` on the round unit sphere `S^n ⊂ E`:
`∇_u V_a = -⟪a, x⟫ • u` for every `u ∈ T_x S^n`. -/
private theorem leviCivitaConnection_mgradient_height_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)]
    (a : E) (x : Metric.sphere (0 : E) 1) (u : TangentSpace (𝓡 n) x) :
    let V : Π q : Metric.sphere (0 : E) 1, TangentSpace (𝓡 n) q :=
      fun q ↦ mgradient (𝓡 n) (fun r : Metric.sphere (0 : E) 1 ↦ ⟪a, (r : E)⟫) q
    leviCivitaConnection (𝓡 n) (Metric.sphere (0 : E) 1) V x u = -⟪a, (x : E)⟫ • u := by
  have : FiniteDimensional ℝ E :=
    FiniteDimensional.of_finrank_pos (by rw [(Fact.out : Module.finrank ℝ E = n + 1)]; omega)
  intro V
  let ι : Metric.sphere (0 : E) 1 → E := Subtype.val
  have hheight : ContMDiff (𝓡 n) 𝓘(ℝ) ω (fun q : Metric.sphere (0 : E) 1 ↦ ⟪a, (q : E)⟫) :=
    (innerSL ℝ a).contDiff.contMDiff.comp contMDiff_coe_sphere
  have hV_smooth : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      (fun q ↦ (⟨q, V q⟩ : TangentBundle (𝓡 n) (Metric.sphere (0 : E) 1))) :=
    contMDiff_mgradient (hheight.of_le le_top)
  let U : Π q : Metric.sphere (0 : E) 1, TangentSpace (𝓡 n) q :=
    fun q ↦ mgradient (𝓡 n) (fun r : Metric.sphere (0 : E) 1 ↦ ⟪mvfderiv (𝓡 n) ι x u, (r : E)⟫) q
  have hU_x : U x = u := by
    apply injective_mvfderiv_subtypeVal_sphere x
    rw [mvfderiv_coe_mgradient_inner_coe_sphere, real_inner_comm,
      inner_coe_mvfderiv_subtypeVal_sphere, zero_smul, sub_zero]
  have hU_smooth : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      (fun q ↦ (⟨q, U q⟩ : TangentBundle (𝓡 n) (Metric.sphere (0 : E) 1))) :=
    contMDiff_mgradient
      (((innerSL ℝ (mvfderiv (𝓡 n) ι x u)).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le
        le_top)
  rw [← hU_x]
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [(isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 n)).inner_apply_eq_inner_mvfderiv
    (contMDiff_coe_sphere (m := 2) x) inner_tangentSpace_sphere
    (hU_smooth x |>.mdifferentiableAt (by simp)) (hV_smooth x |>.mdifferentiableAt (by simp))]
  have heq : (fun y ↦ mvfderiv (𝓡 n) ι y (V y)) =
      fun y : Metric.sphere (0 : E) 1 ↦ a - ⟪a, (y : E)⟫ • (y : E) :=
    funext fun y ↦ mvfderiv_coe_mgradient_inner_coe_sphere a y
  have hι : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ι x :=
    (contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero
  have hh : MDifferentiableAt (𝓡 n) 𝓘(ℝ) (fun q : Metric.sphere (0 : E) 1 ↦ ⟪a, (q : E)⟫) x :=
    (hheight x).mdifferentiableAt (by simp)
  have hdiff_rhs : mvfderiv (𝓡 n) (fun y : Metric.sphere (0 : E) 1 ↦ a - ⟪a, (y : E)⟫ • (y : E)) x =
      -(⟪a, (x : E)⟫ • mvfderiv (𝓡 n) ι x +
        (mvfderiv (𝓡 n) (fun q : Metric.sphere (0 : E) 1 ↦ ⟪a, (q : E)⟫) x).smulRight (x : E)) := by
    have hsub := mvfderiv_fun_sub (I := 𝓡 n) (g := fun _ : Metric.sphere (0 : E) 1 ↦ a)
      (g' := fun y : Metric.sphere (0 : E) 1 ↦ ⟪a, (y : E)⟫ • (y : E))
      mdifferentiableAt_const (hh.smul hι)
    have hsmul := mvfderiv_fun_smul (I := 𝓡 n) hh hι
    rw [hsub, hsmul, mvfderiv_const, zero_sub]
  rw [heq, hdiff_rhs]
  simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    mvfderiv_inner_coe_sphere, inner_neg_left, inner_add_left, real_inner_smul_left,
    inner_coe_mvfderiv_subtypeVal_sphere]
  have hinner : ⟪mvfderiv (𝓡 n) ι x (U x), mvfderiv (𝓡 n) Subtype.val x w⟫ = ⟪U x, w⟫ :=
    (inner_tangentSpace_sphere x (U x) w).symm
  rw [hinner]
  ring

/-- On the round unit sphere `S^n ⊂ ℝ^{n + 1}`, summing the pointwise second variations over the
gradient vector fields `V_A = grad (q ↦ ⟪b_A, q⟫)` of any orthonormal basis `b` of `ℝ^{n + 1}`
yields `-p * (n - p)` on every orthonormal `p`-frame `e`; in particular this sum is strictly
negative whenever `0 < p < n`. -/
theorem sum_exteriorSecondVariation_sphere_heightGradient {n p : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = n + 1)]
    (b : OrthonormalBasis (Fin (n + 1)) ℝ E)
    (x : Metric.sphere (0 : E) 1) {e : Fin p → TangentSpace (𝓡 n) x} (he : Orthonormal ℝ e) :
    (∑ A : Fin (n + 1),
      exteriorSecondVariation (𝓡 n) p
        (fun q ↦ mgradient (𝓡 n) (fun r : Metric.sphere (0 : E) 1 ↦ ⟪b A, (r : E)⟫) q) x
        (exteriorPower.ιMulti ℝ p e)) = -((p : ℝ) * ((n : ℝ) - p)) := by
  let cov := leviCivitaConnection (𝓡 n) (Metric.sphere (0 : E) 1)
  let V : Fin (n + 1) → Π q : Metric.sphere (0 : E) 1, TangentSpace (𝓡 n) q :=
    fun A q ↦ mgradient (𝓡 n) (fun r : Metric.sphere (0 : E) 1 ↦ ⟪b A, (r : E)⟫) q
  let P := Submodule.span ℝ (Set.range e)
  let f := stdOrthonormalBasis ℝ Pᗮ
  have hV_smooth : ∀ A, ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      (fun q ↦ (⟨q, V A q⟩ : TangentBundle (𝓡 n) (Metric.sphere (0 : E) 1))) := fun A ↦
    contMDiff_mgradient
      (((innerSL ℝ (b A)).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top)
  have hcovV : ∀ A (q : Metric.sphere (0 : E) 1) (u : TangentSpace (𝓡 n) q),
      cov (V A) q u = -⟪b A, (q : E)⟫ • u := fun A q u ↦
    leviCivitaConnection_mgradient_height_sphere (b A) q u
  have hcovVV : ∀ A (u : TangentSpace (𝓡 n) x),
      cov (fun q ↦ cov (V A) q (V A q)) x u =
        ⟪b A, (x : E)⟫ ^ 2 • u - ⟪V A x, u⟫ • V A x := fun A u ↦ by
    have hfun : (fun q ↦ cov (V A) q (V A q)) =
        (fun q : Metric.sphere (0 : E) 1 ↦ -⟪b A, (q : E)⟫) • V A :=
      funext fun q ↦ hcovV A q (V A q)
    have hheightA : ContMDiff (𝓡 n) 𝓘(ℝ) ω
        (fun q : Metric.sphere (0 : E) 1 ↦ -⟪b A, (q : E)⟫) :=
      ((innerSL ℝ (b A)).contDiff.contMDiff.comp contMDiff_coe_sphere).neg
    have hg : MDifferentiableAt (𝓡 n) 𝓘(ℝ)
        (fun q : Metric.sphere (0 : E) 1 ↦ -⟪b A, (q : E)⟫) x :=
      (hheightA x).mdifferentiableAt (by simp)
    rw [hfun, cov.isCovariantDerivativeOnUniv.leibniz
      ((hV_smooth A x).mdifferentiableAt (by simp)) hg]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hcovV,
      mvfderiv_fun_neg, neg_apply, mvfderiv_inner_coe_sphere, smul_smul]
    have hin : ⟪b A, mvfderiv (𝓡 n) Subtype.val x u⟫ = ⟪V A x, u⟫ := by
      rw [inner_mgradient, mvfderiv_inner_coe_sphere]
    rw [hin]
    have hsq : (-⟪b A, (x : E)⟫) * (-⟪b A, (x : E)⟫) = ⟪b A, (x : E)⟫ ^ 2 := by ring
    rw [hsq, neg_smul, sub_eq_add_neg, add_comm]
  have hterm : ∀ A : Fin (n + 1),
      exteriorSecondVariation (𝓡 n) p (V A) x (exteriorPower.ιMulti ℝ p e) =
        (p : ℝ) ^ 2 * ⟪b A, (x : E)⟫ ^ 2 - (p : ℝ) * ‖V A x‖ ^ 2 := fun A ↦ by
    rw [exteriorSecondVariation_ιMulti_orthonormal (hV_smooth A) x he f]
    have he_ij : ∀ i j : Fin p, ⟪cov (V A) x (e i), e j⟫ =
        if i = j then -⟪b A, (x : E)⟫ else 0 := fun i j ↦ by
      rw [hcovV, real_inner_smul_left, orthonormal_iff_ite.mp he i j]
      split_ifs <;> ring
    have he_f : ∀ (i : Fin p) (α : Fin (Module.finrank ℝ Pᗮ)),
        ⟪cov (V A) x (e i), (f α : TangentSpace (𝓡 n) x)⟫ = 0 := fun i α ↦ by
      rw [hcovV, real_inner_smul_left,
        Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self i))
          (f α).2, mul_zero]
    have h1 : (∑ i : Fin p, ⟪cov (fun q ↦ cov (V A) q (V A q)) x (e i), e i⟫) =
        (p : ℝ) * ⟪b A, (x : E)⟫ ^ 2 - ∑ i : Fin p, ⟪V A x, e i⟫ ^ 2 := by
      have hi : ∀ i : Fin p, ⟪cov (fun q ↦ cov (V A) q (V A q)) x (e i), e i⟫ =
          ⟪b A, (x : E)⟫ ^ 2 - ⟪V A x, e i⟫ ^ 2 := fun i ↦ by
        rw [hcovVV, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
          orthonormal_iff_ite.mp he i i]
        simp [sq]
      simp_rw [hi, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have h2 : (∑ i : Fin p, ⟪cov.curvatureTensor x (V A x) (e i) (V A x), e i⟫) =
        (∑ i : Fin p, ⟪V A x, e i⟫ ^ 2) - (p : ℝ) * ‖V A x‖ ^ 2 := by
      have hi : ∀ i : Fin p, ⟪cov.curvatureTensor x (V A x) (e i) (V A x), e i⟫ =
          ⟪V A x, e i⟫ ^ 2 - ‖V A x‖ ^ 2 := fun i ↦ by
        rw [curvatureTensor_sphere, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
          orthonormal_iff_ite.mp he i i, real_inner_self_eq_norm_sq,
          real_inner_comm (e i) (V A x)]
        simp [sq]
      simp_rw [hi, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have h3 : (∑ i : Fin p, ⟪cov (V A) x (e i), e i⟫) ^ 2 = (p : ℝ) ^ 2 * ⟪b A, (x : E)⟫ ^ 2 := by
      have hi : ∀ i : Fin p, ⟪cov (V A) x (e i), e i⟫ = -⟪b A, (x : E)⟫ := fun i ↦ by
        rw [he_ij i i]; simp
      simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have h4 : (∑ i : Fin p, ∑ j : Fin p, ⟪cov (V A) x (e i), e j⟫ * ⟪cov (V A) x (e j), e i⟫) =
        (p : ℝ) * ⟪b A, (x : E)⟫ ^ 2 := by
      have hi : ∀ i : Fin p,
          (∑ j : Fin p, ⟪cov (V A) x (e i), e j⟫ * ⟪cov (V A) x (e j), e i⟫) =
            ⟪b A, (x : E)⟫ ^ 2 := fun i ↦ by
        have hj : ∀ j : Fin p, ⟪cov (V A) x (e i), e j⟫ * ⟪cov (V A) x (e j), e i⟫ =
            if j = i then ⟪b A, (x : E)⟫ ^ 2 else 0 := fun j ↦ by
          rw [he_ij i j, he_ij j i]
          by_cases hji : j = i
          · subst hji; simp; ring
          · have hij : i ≠ j := Ne.symm hji; simp [hji, hij]
        simp_rw [hj, Finset.sum_ite_eq', Finset.mem_univ]
        simp
      simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h5 : (∑ i : Fin p, ∑ α : Fin (Module.finrank ℝ Pᗮ),
        ⟪cov (V A) x (e i), (f α : TangentSpace (𝓡 n) x)⟫ ^ 2) = 0 := by
      simp [he_f]
    change (∑ i : Fin p, ⟪cov (fun q ↦ cov (V A) q (V A q)) x (e i), e i⟫) +
      (∑ i : Fin p, ⟪cov.curvatureTensor x (V A x) (e i) (V A x), e i⟫) +
      (∑ i : Fin p, ⟪cov (V A) x (e i), e i⟫) ^ 2 -
      (∑ i : Fin p, ∑ j : Fin p, ⟪cov (V A) x (e i), e j⟫ * ⟪cov (V A) x (e j), e i⟫) +
      (∑ i : Fin p, ∑ α : Fin (Module.finrank ℝ Pᗮ),
        ⟪cov (V A) x (e i), (f α : TangentSpace (𝓡 n) x)⟫ ^ 2) = _
    rw [h1, h2, h3, h4, h5]
    ring
  change (∑ A : Fin (n + 1), exteriorSecondVariation (𝓡 n) p (V A) x
    (exteriorPower.ιMulti ℝ p e)) = _
  simp_rw [hterm]
  have hbx_sum : (∑ A : Fin (n + 1), ⟪b A, (x : E)⟫ ^ 2) = 1 := by
    rw [b.sum_sq_inner_right, norm_eq_of_mem_sphere x, one_pow]
  have hnormV_sum : (∑ A : Fin (n + 1), ‖V A x‖ ^ 2) = n := by
    have hV_sq : ∀ A : Fin (n + 1), ‖V A x‖ ^ 2 = 1 - ⟪b A, (x : E)⟫ ^ 2 := fun A ↦ by
      rw [norm_mgradient_inner_coe_sphere_sq, b.orthonormal.1 A, one_pow]
    simp_rw [hV_sq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hbx_sum]
    push_cast
    ring
  calc
    (∑ A : Fin (n + 1), ((p : ℝ) ^ 2 * ⟪b A, (x : E)⟫ ^ 2 - (p : ℝ) * ‖V A x‖ ^ 2))
        = (p : ℝ) ^ 2 * (∑ A : Fin (n + 1), ⟪b A, (x : E)⟫ ^ 2) -
            (p : ℝ) * (∑ A : Fin (n + 1), ‖V A x‖ ^ 2) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (p : ℝ) ^ 2 * 1 - (p : ℝ) * (n : ℝ) := by rw [hbx_sum, hnormV_sum]
    _ = -((p : ℝ) * ((n : ℝ) - p)) := by ring

/-- Strict negativity corollary on the round unit `n`-sphere (`n ≥ 2`, `0 < p < n`). -/
theorem sum_exteriorSecondVariation_sphere_heightGradient_neg {n p : ℕ} (hp0 : 0 < p) (hpn : p < n)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = n + 1)]
    (b : OrthonormalBasis (Fin (n + 1)) ℝ E)
    (x : Metric.sphere (0 : E) 1) {e : Fin p → TangentSpace (𝓡 n) x} (he : Orthonormal ℝ e) :
    (∑ A : Fin (n + 1),
      exteriorSecondVariation (𝓡 n) p
        (fun q ↦ mgradient (𝓡 n) (fun r : Metric.sphere (0 : E) 1 ↦ ⟪b A, (r : E)⟫) q) x
        (exteriorPower.ιMulti ℝ p e)) < 0 := by
  rw [sum_exteriorSecondVariation_sphere_heightGradient b x he]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp0
  have hsub_pos : (0 : ℝ) < (n : ℝ) - p := sub_pos.mpr (Nat.cast_lt.mpr hpn)
  linarith [mul_pos hp_pos hsub_pos]

end SphereWitnesses

end TauCeti.Manifold
