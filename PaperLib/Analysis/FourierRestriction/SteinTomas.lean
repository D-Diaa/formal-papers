module

public import PaperLib.Analysis.FourierRestriction.SteinTomasGraph
public import TauCeti.MeasureTheory.Function.AreaFormula.Integral

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Endpoint Stein–Tomas / Bak–Seeger Fourier Restriction Theorem

This module proves the full endpoint Stein–Tomas (Bak–Seeger)
$L^p(\mathbb{R}^N) \to L^2(M, d\sigma)$ Fourier restriction theorem for compact regular
hypersurfaces $M = F^{-1}\{0\} \subset \mathbb{R}^N$ ($N \ge 2$) with at least $k \ge 1$ nonzero
principal curvatures and every $1 \le p \le p_c(k) = \frac{2(k+2)}{k+4}$, together with uniform
constants across nearby level hypersurfaces $M_\tau = F^{-1}\{\tau\}$ ($|\tau| \le \tau_0$).

## Main declarations

* `Microlocal.exists_steinTomas_tube_uniform` and
  `Microlocal.exists_steinTomas_tube_uniform_integral`: uniform Stein–Tomas Fourier restriction on
  a tubular neighborhood $U \supseteq F^{-1}\{0\}$ across nearby level sets $F^{-1}\{\tau\} \cap U$.
* `Microlocal.exists_steinTomas_levelSet`: global Stein–Tomas restriction on $F^{-1}\{0\}$.
* `Microlocal.exists_steinTomas_levelSet_uniform`,
  `Microlocal.exists_steinTomas_levelSet_uniform_integral`, and
  `Microlocal.exists_isCompact_preimage_Icc_of_tendsto_cocompact`: global uniform-in-$\tau$
  Stein–Tomas Fourier restriction on $F^{-1}\{\tau\}$ when a thin slab $F^{-1}[-\delta, \delta]$
  is compact.
* `Microlocal.euclideanHausdorffMeasure_unitSphere_pos` and
  `Microlocal.exists_steinTomas_unitSphere`: positive non-vacuity witness on the unit sphere
  $S^{N-1} \subset \mathbb{R}^N$ ($k = N - 1$, $p_c = \frac{2(N+1)}{N+3}$).
* `Microlocal.not_exists_steinTomas_two_unitSphere`: sharpness counterexample showing that the
  $L^2(\mathbb{R}^N) \to L^2(S^{N-1}, d\sigma)$ restriction inequality fails for every $N \ge 2$.
-/

@[expose] public section

open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Convolution ENNReal FourierTransform Gradient InnerProductSpace NNReal
  Pointwise Real Topology

namespace Microlocal

private lemma iteratedFDeriv_slice_eq {E W F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) (j : W →L[ℝ] E) {n : ℕ} {f : E → F} (hf : ContDiffOn ℝ n f U)
    {q : E} {i : ℕ} (hi : i ≤ n) :
    ∀ {w : W}, q + j w ∈ U →
      iteratedFDeriv ℝ i (fun z : W ↦ f (q + j z)) w =
        (iteratedFDeriv ℝ i f (q + j w)).compContinuousLinearMap fun _ ↦ j := by
  induction i with
  | zero =>
    intro w _
    ext m
    simp [iteratedFDeriv_zero_apply]
  | succ i ih =>
    intro w hqw
    let Φ := ContinuousMultilinearMap.compContinuousLinearMapL (F := F) (fun _ : Fin i ↦ j)
    have hV : {z : W | q + j z ∈ U} ∈ 𝓝 w :=
      (hU.preimage (continuous_const.add j.continuous)).mem_nhds hqw
    have hev : iteratedFDeriv ℝ i (fun z : W ↦ f (q + j z)) =ᶠ[𝓝 w]
        fun z : W ↦ Φ (iteratedFDeriv ℝ i f (q + j z)) := by
      filter_upwards [hV] with z hz
      exact ih (Nat.le_of_succ_le hi) hz
    have hcd : ContDiffAt ℝ 1 (iteratedFDeriv ℝ i f) (q + j w) := by
      have h1 : (1 : WithTop ℕ∞) + (i : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by
        rw [add_comm]; exact_mod_cast hi
      exact (hf.contDiffAt (hU.mem_nhds hqw)).iteratedFDeriv_right h1
    have haff : HasFDerivAt (fun z : W ↦ q + j z) j w := j.hasFDerivAt.const_add q
    have hcomp : HasFDerivAt (fun z : W ↦ Φ (iteratedFDeriv ℝ i f (q + j z)))
        (Φ.comp ((fderiv ℝ (iteratedFDeriv ℝ i f) (q + j w)).comp j)) w :=
      Φ.hasFDerivAt.comp w ((hcd.differentiableAt one_ne_zero).hasFDerivAt.comp w haff)
    have hfderiv : fderiv ℝ (iteratedFDeriv ℝ i (fun z : W ↦ f (q + j z))) w =
        Φ.comp ((fderiv ℝ (iteratedFDeriv ℝ i f) (q + j w)).comp j) := by
      rw [hev.fderiv.eq_of_nhds, hcomp.fderiv]
    ext m
    rw [iteratedFDeriv_succ_apply_left, hfderiv]
    simp only [ContinuousLinearMap.comp_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, Φ,
      ContinuousMultilinearMap.compContinuousLinearMapL_apply, iteratedFDeriv_succ_apply_left]
    rfl

private lemma norm_iteratedFDeriv_slice_le' {E W F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) (j : W →L[ℝ] E) (hnorm : ‖j‖ ≤ 1)
    {n : ℕ} {f : E → F} (hf : ContDiffOn ℝ n f U) {q : E} {w : W} (hqw : q + j w ∈ U)
    {i : ℕ} (hi : i ≤ n) :
    ‖iteratedFDeriv ℝ i (fun z : W ↦ f (q + j z)) w‖ ≤ ‖iteratedFDeriv ℝ i f (q + j w)‖ := by
  rw [iteratedFDeriv_slice_eq hU j hf hi hqw]
  refine ((iteratedFDeriv ℝ i f (q + j w)).norm_compContinuousLinearMap_le _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hnorm)

/-! ### Section 3: Compact Regular Hypersurface Stein–Tomas Theorem -/

section LevelHypersurfaceSteinTomas

private lemma norm_dropLastCoord_le {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    ‖EuclideanSpace.dropLastCoord (N := N) x‖ ≤ ‖x‖ := by
  have hsq : ‖EuclideanSpace.dropLastCoord (N := N) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc]
    have hsum : ∑ i : Fin (m + 1 - 1),
        ‖(EuclideanSpace.dropLastCoord (N := m + 1) x).ofLp i‖ ^ 2 =
        ∑ i : Fin m, ‖x.ofLp i.castSucc‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        change ‖EuclideanSpace.dropLastCoord (N := m + 1) x i‖ ^ 2 = ‖x i.castSucc‖ ^ 2
        rw [EuclideanSpace.dropLastCoord_apply]; rfl
    rw [hsum]
    linarith [sq_nonneg ‖x.ofLp (Fin.last m)‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma lintegral_biUnion_finset_le' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (A : ι → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ s, A i, f x ∂μ ≤ ∑ i ∈ s, ∫⁻ x in A i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (lintegral_union_le f (A a) (⋃ i ∈ s, A i)).trans (add_le_add le_rfl ih)

/-- Uniform subspace Hessian lower bound across slices `τ ∈ Icc (-τ₁) τ₁` for a smooth local graph
family `ϕ : E' → ℝ → ℝ` with Hessian rank `≥ k` at `(0, 0)`. -/
private lemma exists_local_hessian_lower_bound_uniform {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] {k : ℕ} (hk : 1 ≤ k)
    {r_g δ_g : ℝ} (hr_g : 0 < r_g) (hδ_g : 0 < δ_g) {ϕ : E' → ℝ → ℝ}
    (hϕ_smooth : ContDiffOn ℝ ∞ ϕ.uncurry (ball (0 : E') r_g ×ˢ Ioo (-δ_g) δ_g))
    (hrank : k ≤ Module.finrank ℝ
      (LinearMap.range (fderiv ℝ (∇ (fun y : E' ↦ ϕ y 0)) 0).toLinearMap)) :
    ∃ (W : Submodule ℝ E') (c₀ τ₁ : ℝ),
      Module.finrank ℝ W = k ∧ 0 < c₀ ∧ 0 < τ₁ ∧ τ₁ < δ_g ∧
      ∀ τ ∈ Icc (-τ₁) τ₁, ∀ w : W,
        (c₀ / 2) * ‖w‖ ≤ ‖W.orthogonalProjectionOnto (fderiv ℝ (∇ (fun y ↦ ϕ y τ)) 0 w)‖ := by
  have hU_open : IsOpen (ball (0 : E') r_g ×ˢ Ioo (-δ_g) δ_g) := isOpen_ball.prod isOpen_Ioo
  have h00_mem : ((0 : E'), (0 : ℝ)) ∈ ball (0 : E') r_g ×ˢ Ioo (-δ_g) δ_g :=
    ⟨mem_ball_self hr_g, ⟨neg_lt_zero.mpr hδ_g, hδ_g⟩⟩
  have hϕ0_c2 : ContDiffAt ℝ (2 : ℕ) (fun y : E' ↦ ϕ y 0) 0 := by
    have h1 : ContDiffAt ℝ ∞ (fun y : E' ↦ ϕ.uncurry (y, (0 : ℝ))) 0 :=
      ContDiffAt.comp (g := ϕ.uncurry) (f := fun y : E' ↦ (y, (0 : ℝ))) (0 : E')
        (hϕ_smooth.contDiffAt (hU_open.mem_nhds h00_mem))
        (contDiff_id.prodMk contDiff_const).contDiffAt
    exact h1.of_le (by simp)
  obtain ⟨W, c₀, hW_dim, hc₀, hHess0⟩ :=
    exists_subspace_hessian_lower_bound_of_finrank_range hk hϕ0_c2 hrank
  let ι : E' →L[ℝ] E' × ℝ := ContinuousLinearMap.inl ℝ E' ℝ
  have hslice_fderiv : ∀ y ∈ ball (0 : E') r_g, ∀ τ ∈ Ioo (-δ_g) δ_g,
      fderiv ℝ (fun y' : E' ↦ ϕ y' τ) y = (fderiv ℝ ϕ.uncurry (y, τ)).comp ι := fun y hy τ hτ ↦ by
    have hcd : ContDiffAt ℝ ∞ ϕ.uncurry (y, τ) := hϕ_smooth.contDiffAt (hU_open.mem_nhds ⟨hy, hτ⟩)
    have hlin : HasFDerivAt (fun y' : E' ↦ (y', τ)) ι y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const τ y)
    exact ((hcd.differentiableAt (by simp)).hasFDerivAt.comp y hlin).fderiv
  let G_grad : E' × ℝ → E' := fun q ↦ (toDual ℝ E').symm ((fderiv ℝ ϕ.uncurry q).comp ι)
  have hG_smooth : ContDiffOn ℝ ∞ G_grad (ball (0 : E') r_g ×ˢ Ioo (-δ_g) δ_g) := by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ ϕ.uncurry) (ball (0 : E') r_g ×ˢ Ioo (-δ_g) δ_g) := by
      rw [hU_open.contDiffOn_iff]
      exact fun q hq ↦ (hϕ_smooth.contDiffAt (hU_open.mem_nhds hq)).fderiv_right (m := ∞) (by simp)
    have hcomp_fd : ContDiffOn ℝ ∞ (fun q ↦ (fderiv ℝ ϕ.uncurry q).comp ι)
        (ball (0 : E') r_g ×ˢ Ioo (-δ_g) δ_g) :=
      ((ContinuousLinearMap.compL ℝ E' (E' × ℝ) ℝ).flip ι).contDiff.comp_contDiffOn hfd
    exact (toDual ℝ E').symm.toContinuousLinearMap.contDiff.comp_contDiffOn hcomp_fd
  have hhess_eq : ∀ τ ∈ Ioo (-δ_g) δ_g,
      fderiv ℝ (∇ (fun y' : E' ↦ ϕ y' τ)) 0 = (fderiv ℝ G_grad (0, τ)).comp ι := fun τ hτ ↦ by
    have hev : ∇ (fun y' : E' ↦ ϕ y' τ) =ᶠ[𝓝 (0 : E')] fun y' : E' ↦ G_grad (y', τ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_g)] with y hy
      rw [gradient, hslice_fderiv y hy τ hτ]
    rw [hev.fderiv.eq_of_nhds]
    have hcd := hG_smooth.contDiffAt
      (hU_open.mem_nhds (x := ((0 : E'), τ)) ⟨mem_ball_self hr_g, hτ⟩)
    have hlin : HasFDerivAt (fun y' : E' ↦ (y', τ)) ι 0 :=
      (hasFDerivAt_id (0 : E')).prodMk (hasFDerivAt_const τ (0 : E'))
    exact ((hcd.differentiableAt (by simp)).hasFDerivAt.comp (0 : E') hlin).fderiv
  have hH_cont : ContinuousAt (fun τ : ℝ ↦ (fderiv ℝ G_grad (0, τ)).comp ι) 0 := by
    have hfd_cont : ContinuousAt (fderiv ℝ G_grad) (0, 0) :=
      ((hG_smooth.contDiffAt (hU_open.mem_nhds h00_mem)).fderiv_right (m := 1)
        (by simp)).continuousAt
    exact (((ContinuousLinearMap.compL ℝ E' (E' × ℝ) E').flip ι).continuous.continuousAt.comp
      (hfd_cont.comp (continuous_const.prodMk continuous_id).continuousAt))
  have hH_ev : ∀ᶠ τ : ℝ in 𝓝 (0 : ℝ),
      ‖(fderiv ℝ G_grad (0, τ)).comp ι - (fderiv ℝ G_grad (0, 0)).comp ι‖ < c₀ / 2 :=
    (hH_cont.sub continuousAt_const).norm.eventually (Iio_mem_nhds (by simpa using half_pos hc₀))
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hH_ev
  let τ₁ : ℝ := min (δ_g / 2) (δ₁ / 2)
  have hτ₁_pos : 0 < τ₁ := lt_min (half_pos hδ_g) (half_pos hδ₁_pos)
  have hτ₁_lt_δ : τ₁ < δ_g := (min_le_left _ _).trans_lt (half_lt_self hδ_g)
  have hτ₁_lt_δ₁ : τ₁ < δ₁ := (min_le_right _ _).trans_lt (half_lt_self hδ₁_pos)
  refine ⟨W, c₀, τ₁, hW_dim, hc₀, hτ₁_pos, hτ₁_lt_δ, fun τ hτ w ↦ ?_⟩
  have hτ_ioo : τ ∈ Ioo (-δ_g) δ_g := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hτ_ball : τ ∈ ball (0 : ℝ) δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hdiff : ‖fderiv ℝ (∇ (fun y ↦ ϕ y τ)) 0 - fderiv ℝ (∇ (fun y ↦ ϕ y 0)) 0‖ ≤ c₀ / 2 := by
    rw [hhess_eq τ hτ_ioo, hhess_eq 0 ⟨neg_lt_zero.mpr hδ_g, hδ_g⟩]
    exact (hδ₁_sub hτ_ball).le
  have herr : ‖W.orthogonalProjectionOnto
      ((fderiv ℝ (∇ (fun y ↦ ϕ y τ)) 0 - fderiv ℝ (∇ (fun y ↦ ϕ y 0)) 0) w)‖ ≤
      (c₀ / 2) * ‖w‖ :=
    (W.norm_orthogonalProjectionOnto_apply_le _).trans
      (((fderiv ℝ (∇ (fun y ↦ ϕ y τ)) 0 - fderiv ℝ (∇ (fun y ↦ ϕ y 0)) 0).le_opNorm w.1).trans
        ((mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)).trans_eq (by simp)))
  have htri : ‖W.orthogonalProjectionOnto (fderiv ℝ (∇ (fun y ↦ ϕ y 0)) 0 w)‖ ≤
      ‖W.orthogonalProjectionOnto
        ((fderiv ℝ (∇ (fun y ↦ ϕ y τ)) 0 - fderiv ℝ (∇ (fun y ↦ ϕ y 0)) 0) w)‖ +
      ‖W.orthogonalProjectionOnto (fderiv ℝ (∇ (fun y ↦ ϕ y τ)) 0 w)‖ := by
    have heq : W.orthogonalProjectionOnto (fderiv ℝ (∇ (fun y ↦ ϕ y 0)) 0 w) =
        -W.orthogonalProjectionOnto
          ((fderiv ℝ (∇ (fun y ↦ ϕ y τ)) 0 - fderiv ℝ (∇ (fun y ↦ ϕ y 0)) 0) w) +
        W.orthogonalProjectionOnto (fderiv ℝ (∇ (fun y ↦ ϕ y τ)) 0 w) := by simp [map_sub]
    exact (congrArg norm heq).le.trans ((norm_add_le _ _).trans_eq (by rw [norm_neg]))
  linarith [hHess0 w]

/-- Uniform `C^{k+2}` derivative bound for horizontal slices `y ↦ ϕ y τ` across
`closedBall 0 (r_g / 3) ×ˢ Icc (-τ₁) τ₁`. -/
private lemma exists_local_slice_iteratedFDeriv_bound {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] {k : ℕ}
    {r_g δ_g τ₁ : ℝ} (hr_g : 0 < r_g) (hτ₁_lt_δ : τ₁ < δ_g) {ϕ : E' → ℝ → ℝ}
    (hϕ_smooth : ContDiffOn ℝ ∞ ϕ.uncurry (ball (0 : E') r_g ×ˢ Ioo (-δ_g) δ_g)) :
    ∃ Bϕ ≥ 0, ∀ τ ∈ Icc (-τ₁) τ₁, ∀ j ≤ k + 2, ∀ y ∈ closedBall (0 : E') (r_g / 3),
      ‖iteratedFDeriv ℝ j (fun y' : E' ↦ ϕ y' τ) y‖ ≤ Bϕ := by
  have hU_open : IsOpen (ball (0 : E') r_g ×ˢ Ioo (-δ_g) δ_g) := isOpen_ball.prod isOpen_Ioo
  let ι : E' →L[ℝ] E' × ℝ := ContinuousLinearMap.inl ℝ E' ℝ
  have hι_norm : ‖ι‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp [ι]
  have hK_sub : closedBall (0 : E') (r_g / 3) ×ˢ Icc (-τ₁) τ₁ ⊆
      ball (0 : E') r_g ×ˢ Ioo (-δ_g) δ_g :=
    Set.prod_mono (closedBall_subset_ball (by linarith))
      fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hϕ_ck : ContDiffOn ℝ (k + 2 : ℕ) ϕ.uncurry (ball (0 : E') r_g ×ˢ Ioo (-δ_g) δ_g) :=
    hϕ_smooth.of_le (by simp)
  obtain ⟨Bϕ, hBϕ0, hBϕ⟩ :=
    hϕ_ck.exists_nonneg_bound_iteratedFDeriv_of_isOpen
      hU_open ((isCompact_closedBall 0 (r_g / 3)).prod isCompact_Icc) hK_sub
  refine ⟨Bϕ, hBϕ0, fun τ hτ j hj y hy ↦ ?_⟩
  have hmem : (y, τ) ∈ closedBall (0 : E') (r_g / 3) ×ˢ Icc (-τ₁) τ₁ := ⟨hy, hτ⟩
  have hadd : ((0 : E'), τ) + ι y = (y, τ) := by simp [ι]
  have hq_mem : ((0 : E'), τ) + ι y ∈ ball (0 : E') r_g ×ˢ Ioo (-δ_g) δ_g := by
    rw [hadd]; exact hK_sub hmem
  have heq : (fun y' : E' ↦ ϕ y' τ) = fun y' : E' ↦ ϕ.uncurry (((0 : E'), τ) + ι y') := by
    ext y'; simp [ι]
  rw [heq]
  have hstep := norm_iteratedFDeriv_slice_le' hU_open ι hι_norm hϕ_ck hq_mem hj
  rw [hadd] at hstep
  exact hstep.trans (hBϕ j hj (y, τ) hmem)

/-- **Local chart uniform Stein–Tomas estimate** around a single regular point `ξ₀ ∈ F ⁻¹' {0}`
with at least `k ≥ 1` nonzero principal curvatures: returns an open ball `ball ξ₀ ε₀`, a slice
threshold `τ₁ > 0`, and `C > 0` such that for all `τ ∈ Icc (-τ₁) τ₁` and all integrable `f`,
the `L²(F ⁻¹' {τ} ∩ ball ξ₀ ε₀, μHE[N - 1])` norm of `𝓕 f` is at most `C * eLpNorm f p`. -/
private theorem exists_local_steinTomas_chart_uniform {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F)
    {ξ₀ : EuclideanSpace ℝ (Fin N)} (hF0 : F ξ₀ = 0) (hgrad : gradient F ξ₀ ≠ 0)
    (hcurv : k ≤ EuclideanSpace.principalCurvatureCount F ξ₀)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpc : p ≤ steinTomasExponent k) :
    ∃ (ε₀ τ₁ C : ℝ), 0 < ε₀ ∧ 0 < τ₁ ∧ 0 < C ∧
      ∀ τ ∈ Icc (-τ₁) τ₁, ∀ {f : EuclideanSpace ℝ (Fin N) → ℂ}, Integrable f volume →
        (∫⁻ ξ in F ⁻¹' {τ} ∩ ball ξ₀ ε₀, ‖𝓕 f ξ‖ₑ ^ 2 ∂μHE[N - 1]) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal C * eLpNorm f p volume := by
  have hN1 : 1 ≤ N := by omega
  let E' := EuclideanSpace ℝ (Fin (N - 1))
  obtain ⟨Q, r_g, δ_g, _, _, ϕ, hr_g, hδ_g, _, _, _, hϕ_smooth, _, _, _,
    ⟨ε_u, hε_u, huniq⟩, _, _, hrank_eq⟩ :=
    EuclideanSpace.exists_local_parametric_graph hN hF hF0 hgrad
  obtain ⟨W, c₀, τ₁, hW_dim, hc₀, hτ₁_pos, hτ₁_lt_δ, hHess_unif⟩ :=
    exists_local_hessian_lower_bound_uniform hk hr_g hδ_g hϕ_smooth (hrank_eq ▸ hcurv)
  obtain ⟨Bϕ, hBϕ0, hϕ_slice_bound⟩ :=
    exists_local_slice_iteratedFDeriv_bound (k := k) hr_g hτ₁_lt_δ hϕ_smooth
  let r₀ : ℝ := r_g / 3
  have hr₀_pos : 0 < r₀ := by positivity
  have hU_open : IsOpen (ball (0 : E') r_g ×ˢ Ioo (-δ_g) δ_g) := isOpen_ball.prod isOpen_Ioo
  have hK_sub : closedBall (0 : E') r₀ ×ˢ Icc (-τ₁) τ₁ ⊆ ball (0 : E') r_g ×ˢ Ioo (-δ_g) δ_g :=
    Set.prod_mono (closedBall_subset_ball (by dsimp [r₀]; linarith))
      fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  obtain ⟨r, hr_pos, hr_lt_r₀, C_gr, hCgr_pos, hgr⟩ :=
    exists_euclidean_graph_fourierRestriction_uniform hN hk hp1 hpc Q ξ₀ W hW_dim hr₀_pos hBϕ0
      (half_pos hc₀)
  -- Uniform Jacobian bound `J ≥ 1` on `closedBall 0 (r / 2) ×ˢ Icc (-τ₁) τ₁`.
  let ι : E' →L[ℝ] E' × ℝ := ContinuousLinearMap.inl ℝ E' ℝ
  let L_Q : (E' × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    Q.toContinuousLinearMap.comp (EuclideanSpace.appendCoordEquiv hN1).toContinuousLinearMap
  let Dψ : E' × ℝ → (E' →L[ℝ] EuclideanSpace ℝ (Fin N)) := fun q ↦
    L_Q.comp ((ContinuousLinearMap.id ℝ E').prod ((fderiv ℝ ϕ.uncurry q).comp ι))
  have hDψ_cont : ContinuousOn (fun q ↦ (Dψ q).normDet)
      (closedBall (0 : E') (r / 2) ×ˢ Icc (-τ₁) τ₁) := by
    have hfd_cont : ContinuousOn (fderiv ℝ ϕ.uncurry) (ball (0 : E') r_g ×ˢ Ioo (-δ_g) δ_g) := by
      have hcd : ContDiffOn ℝ 1 (fderiv ℝ ϕ.uncurry) (ball (0 : E') r_g ×ˢ Ioo (-δ_g) δ_g) := by
        rw [hU_open.contDiffOn_iff]
        exact fun q hq ↦
          (hϕ_smooth.contDiffAt (hU_open.mem_nhds hq)).fderiv_right (m := 1) (by simp)
      exact hcd.continuousOn
    have hDψ_eq : Dψ = fun q ↦ L_Q.comp ι +
        (L_Q.comp (ContinuousLinearMap.inr ℝ E' ℝ)).comp ((fderiv ℝ ϕ.uncurry q).comp ι) := by
      ext q v
      simp [Dψ, ι, ← map_add]
    have hcomp_cont : ContinuousOn Dψ (ball (0 : E') r_g ×ˢ Ioo (-δ_g) δ_g) := by
      rw [hDψ_eq]
      exact continuousOn_const.add
        (((ContinuousLinearMap.compL ℝ E' ℝ (EuclideanSpace ℝ (Fin N)))
          (L_Q.comp (ContinuousLinearMap.inr ℝ E' ℝ))).continuous.comp_continuousOn
          (((ContinuousLinearMap.compL ℝ E' (E' × ℝ) ℝ).flip ι).continuous.comp_continuousOn
            hfd_cont))
    have hK2_sub : closedBall (0 : E') (r / 2) ×ˢ Icc (-τ₁) τ₁ ⊆
        ball (0 : E') r_g ×ˢ Ioo (-δ_g) δ_g :=
      (Set.prod_mono (closedBall_subset_closedBall (by linarith : r / 2 ≤ r₀)) Subset.rfl).trans
        hK_sub
    exact (ContinuousLinearMap.continuous_normDet.comp_continuousOn hcomp_cont).mono hK2_sub
  have hK2_cpt : IsCompact (closedBall (0 : E') (r / 2) ×ˢ Icc (-τ₁) τ₁) :=
    (isCompact_closedBall 0 (r / 2)).prod isCompact_Icc
  have hK2_ne : (closedBall (0 : E') (r / 2) ×ˢ Icc (-τ₁) τ₁).Nonempty :=
    (nonempty_closedBall.mpr (half_pos hr_pos).le).prod ⟨0, neg_nonpos.mpr hτ₁_pos.le, hτ₁_pos.le⟩
  obtain ⟨q_max, _, hq_max⟩ := hK2_cpt.exists_isMaxOn hK2_ne hDψ_cont
  let J : ℝ := max 1 (Dψ q_max).normDet
  have hJ_pos : 0 < J := zero_lt_one.trans_le (le_max_left _ _)
  let ε₀ : ℝ := min ε_u (r / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hε_u (half_pos hr_pos)
  refine ⟨ε₀, τ₁, Real.sqrt J * C_gr, hε₀_pos, hτ₁_pos, by positivity, fun τ hτ {f} hf ↦ ?_⟩
  have hτ_ioo : τ ∈ Ioo (-δ_g) δ_g := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  let ψτ : E' → EuclideanSpace ℝ (Fin N) := fun y ↦
    ξ₀ + Q (EuclideanSpace.appendCoord (N := N) y (ϕ y τ))
  have hψτ_inj : Function.Injective ψτ := fun y₁ y₂ h ↦ by
    have h1 : EuclideanSpace.appendCoord (N := N) y₁ (ϕ y₁ τ) =
        EuclideanSpace.appendCoord (N := N) y₂ (ϕ y₂ τ) := Q.injective (add_left_cancel h)
    have h2 := congrArg (EuclideanSpace.dropLastCoord (N := N)) h1
    simpa [EuclideanSpace.dropLastCoord_appendCoord] using h2
  have hψτ_fderiv : ∀ y ∈ closedBall (0 : E') (r / 2), HasFDerivAt ψτ (Dψ (y, τ)) y := fun y hy ↦ by
    have hq_mem : (y, τ) ∈ ball (0 : E') r_g ×ˢ Ioo (-δ_g) δ_g :=
      hK_sub ⟨closedBall_subset_closedBall (by linarith : r / 2 ≤ r₀) hy, hτ⟩
    have hcd := hϕ_smooth.contDiffAt (hU_open.mem_nhds hq_mem)
    have hlin : HasFDerivAt (fun y' : E' ↦ (y', τ)) ι y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const τ y)
    have hϕy : HasFDerivAt (fun y' : E' ↦ ϕ y' τ) ((fderiv ℝ ϕ.uncurry (y, τ)).comp ι) y :=
      HasFDerivAt.comp (g := ϕ.uncurry) y (hcd.differentiableAt (by simp)).hasFDerivAt hlin
    have hpair : HasFDerivAt (fun y' : E' ↦ (y', ϕ y' τ))
        ((ContinuousLinearMap.id ℝ E').prod ((fderiv ℝ ϕ.uncurry (y, τ)).comp ι)) y :=
      (hasFDerivAt_id y).prodMk hϕy
    exact (L_Q.hasFDerivAt.comp y hpair).const_add ξ₀
  have hψτ_fderiv_inj : ∀ y ∈ closedBall (0 : E') (r / 2), Function.Injective (fderiv ℝ ψτ y) := by
    intro y hy v₁ v₂ hv
    rw [(hψτ_fderiv y hy).fderiv] at hv
    have h1 := congrArg (fun z ↦ ((EuclideanSpace.appendCoordEquiv hN1).symm (Q.symm z)).1) hv
    simpa [Dψ, L_Q] using h1
  have hsub_img : F ⁻¹' {τ} ∩ ball ξ₀ ε₀ ⊆ ψτ '' closedBall (0 : E') (r / 2) := by
    rintro ξ ⟨hFξ, hξ_ball⟩
    have hξ_u : ξ ∈ ball ξ₀ ε_u := ball_subset_ball (min_le_left _ _) hξ_ball
    obtain ⟨_, hξ_eq⟩ := huniq ξ hξ_u τ hτ_ioo hFξ
    let y : E' := EuclideanSpace.dropLastCoord (Q.symm (ξ - ξ₀))
    refine ⟨y, ?_, hξ_eq.symm⟩
    have hy_norm : ‖y‖ ≤ ‖ξ - ξ₀‖ :=
      (norm_dropLastCoord_le hN1 _).trans_eq (Q.symm.norm_map _)
    have hdist : ‖ξ - ξ₀‖ < r / 2 := by
      have h := ball_subset_ball (min_le_right _ _) hξ_ball
      simpa [Metric.mem_ball, dist_eq_norm] using h
    rw [mem_closedBall_zero_iff]; linarith
  have harea : ∫⁻ ξ in ψτ '' closedBall (0 : E') (r / 2), ‖𝓕 f ξ‖ₑ ^ 2 ∂μHE[N - 1] =
      ∫⁻ y in closedBall (0 : E') (r / 2),
        ENNReal.ofReal (fderiv ℝ ψτ y).normDet * ‖𝓕 f (ψτ y)‖ₑ ^ 2 := by
    have hdim : Module.finrank ℝ E' = N - 1 := finrank_euclideanSpace_fin
    simpa [hdim] using TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul
      (f := ψτ) (s := closedBall (0 : E') (r / 2)) isClosed_closedBall.measurableSet
      (fun y hy ↦ (hψτ_fderiv y hy).differentiableAt) hψτ_fderiv_inj hψτ_inj.injOn
      (fun ξ ↦ ‖𝓕 f ξ‖ₑ ^ 2)
  have hle_J : ∫⁻ ξ in F ⁻¹' {τ} ∩ ball ξ₀ ε₀, ‖𝓕 f ξ‖ₑ ^ 2 ∂μHE[N - 1] ≤
      ENNReal.ofReal J * ∫⁻ y in closedBall (0 : E') (r / 2), ‖𝓕 f (ψτ y)‖ₑ ^ 2 := by
    calc ∫⁻ ξ in F ⁻¹' {τ} ∩ ball ξ₀ ε₀, ‖𝓕 f ξ‖ₑ ^ 2 ∂μHE[N - 1]
        ≤ ∫⁻ ξ in ψτ '' closedBall (0 : E') (r / 2), ‖𝓕 f ξ‖ₑ ^ 2 ∂μHE[N - 1] :=
          lintegral_mono_set hsub_img
      _ = ∫⁻ y in closedBall (0 : E') (r / 2),
            ENNReal.ofReal (fderiv ℝ ψτ y).normDet * ‖𝓕 f (ψτ y)‖ₑ ^ 2 := harea
      _ ≤ ∫⁻ y in closedBall (0 : E') (r / 2), ENNReal.ofReal J * ‖𝓕 f (ψτ y)‖ₑ ^ 2 := by
          refine setLIntegral_mono_ae' isClosed_closedBall.measurableSet (ae_of_all _ fun y hy ↦ ?_)
          rw [(hψτ_fderiv y hy).fderiv]
          gcongr
          exact (isMaxOn_iff.mp hq_max (y, τ) ⟨hy, hτ⟩).trans (le_max_right _ _)
      _ = ENNReal.ofReal J * ∫⁻ y in closedBall (0 : E') (r / 2), ‖𝓕 f (ψτ y)‖ₑ ^ 2 :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hϕ_ck : ContDiffOn ℝ (k + 2 : ℕ) ϕ.uncurry (ball (0 : E') r_g ×ˢ Ioo (-δ_g) δ_g) :=
    hϕ_smooth.of_le (by simp)
  have hϕτ_cd : ContDiffOn ℝ (k + 2 : ℕ) (fun y : E' ↦ ϕ y τ) (ball 0 (2 * r₀)) :=
    hϕ_ck.comp (contDiffOn_id.prodMk contDiffOn_const) fun y hy ↦
      ⟨ball_subset_ball (by dsimp [r₀]; linarith) hy, hτ_ioo⟩
  have hgr_τ := hgr (fun y ↦ ϕ y τ) hϕτ_cd (hϕ_slice_bound τ hτ) (hHess_unif τ hτ) hf
  calc (∫⁻ ξ in F ⁻¹' {τ} ∩ ball ξ₀ ε₀, ‖𝓕 f ξ‖ₑ ^ 2 ∂μHE[N - 1]) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal J *
          ∫⁻ y in closedBall (0 : E') (r / 2), ‖𝓕 f (ψτ y)‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hle_J (by positivity)
    _ = (ENNReal.ofReal J) ^ (1 / 2 : ℝ) *
          (∫⁻ y in closedBall (0 : E') (r / 2), ‖𝓕 f (ψτ y)‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ ≤ ENNReal.ofReal (Real.sqrt J) * (ENNReal.ofReal C_gr * eLpNorm f p volume) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hJ_pos.le (by positivity), ← Real.sqrt_eq_rpow]
        gcongr
    _ = ENNReal.ofReal (Real.sqrt J * C_gr) * eLpNorm f p volume := by
        rw [← mul_assoc, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

/-- **Tubular uniform Stein–Tomas / Bak–Seeger Fourier restriction theorem**: for `N ≥ 2`, `k ≥ 1`,
a smooth function `F : EuclideanSpace ℝ (Fin N) → ℝ` whose zero level set `M = F ⁻¹' {0}` is
compact, regular (`∀ ξ ∈ M, gradient F ξ ≠ 0`), and has at least `k` nonzero principal curvatures
everywhere (`HasNonzeroPrincipalCurvatures F M k`), and any `1 ≤ p ≤ steinTomasExponent k`, there
exist an open neighborhood `U ⊇ M`, a threshold `τ₀ > 0`, and a constant `C > 0` such that for
every `τ ∈ Icc (-τ₀) τ₀` and every integrable `f : EuclideanSpace ℝ (Fin N) → ℂ`,
`(∫⁻ ξ in F ⁻¹' {τ} ∩ U, ‖𝓕 f ξ‖ₑ ^ 2 ∂μHE[N - 1]) ^ (1 / 2 : ℝ) ≤`
`ENNReal.ofReal C * eLpNorm f p`. -/
theorem exists_steinTomas_tube_uniform {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hM_cpt : IsCompact (F ⁻¹' {0})) (hreg : ∀ ξ ∈ F ⁻¹' {0}, gradient F ξ ≠ 0)
    (hcurv : EuclideanSpace.HasNonzeroPrincipalCurvatures F (F ⁻¹' {0}) k)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpc : p ≤ steinTomasExponent k) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin N))) (τ₀ C : ℝ),
      IsOpen U ∧ F ⁻¹' {0} ⊆ U ∧ 0 < τ₀ ∧ 0 < C ∧
      ∀ τ ∈ Icc (-τ₀) τ₀, ∀ {f : EuclideanSpace ℝ (Fin N) → ℂ}, Integrable f volume →
        (∫⁻ ξ in F ⁻¹' {τ} ∩ U, ‖𝓕 f ξ‖ₑ ^ 2 ∂μHE[N - 1]) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal C * eLpNorm f p volume := by
  classical
  let M : Set (EuclideanSpace ℝ (Fin N)) := F ⁻¹' {0}
  by_cases hM_empty : M = ∅
  · refine ⟨∅, 1, 1, isOpen_empty, by simp [M, hM_empty], zero_lt_one, zero_lt_one,
      fun τ _ {f} _ ↦ by simp⟩
  have hM_ne : M.Nonempty := Set.nonempty_iff_ne_empty.mpr hM_empty
  have hchart : ∀ ξ : M, ∃ (ε τ C : ℝ), 0 < ε ∧ 0 < τ ∧ 0 < C ∧
      ∀ t ∈ Icc (-τ) τ, ∀ {f : EuclideanSpace ℝ (Fin N) → ℂ}, Integrable f volume →
        (∫⁻ ζ in F ⁻¹' {t} ∩ ball ξ.1 ε, ‖𝓕 f ζ‖ₑ ^ 2 ∂μHE[N - 1]) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal C * eLpNorm f p volume := fun ξ ↦
    exists_local_steinTomas_chart_uniform hN hk hF ξ.2 (hreg ξ.1 ξ.2) (hcurv ξ.1 ξ.2) hp1 hpc
  choose ε τ_loc C_loc hε_pos hτ_pos hC_pos hbd using hchart
  obtain ⟨s, hs_sub⟩ := hM_cpt.elim_finite_subcover (fun ξ : M ↦ ball ξ.1 (ε ξ))
    (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hε_pos ⟨x, hx⟩)⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hM_ne
    have hmem := hs_sub hx₀
    simp only [mem_iUnion] at hmem
    obtain ⟨ξ, hξs, _⟩ := hmem
    exact ⟨ξ, hξs⟩
  let U : Set (EuclideanSpace ℝ (Fin N)) := ⋃ ξ ∈ s, ball ξ.1 (ε ξ)
  let τ₀ : ℝ := s.inf' hs_ne τ_loc
  let C_sq : ℝ := ∑ ξ ∈ s, (C_loc ξ) ^ 2
  have hτ₀_pos : 0 < τ₀ := (Finset.lt_inf'_iff hs_ne).mpr fun ξ _ ↦ hτ_pos ξ
  have hCsq_pos : 0 < C_sq :=
    Finset.sum_pos (fun ξ _ ↦ sq_pos_of_pos (hC_pos ξ)) hs_ne
  refine ⟨U, τ₀, Real.sqrt C_sq, isOpen_biUnion fun _ _ ↦ isOpen_ball, hs_sub,
    hτ₀_pos, Real.sqrt_pos.mpr hCsq_pos, fun t ht {f} hf ↦ ?_⟩
  have hsq_sum : ∫⁻ ζ in F ⁻¹' {t} ∩ U, ‖𝓕 f ζ‖ₑ ^ 2 ∂μHE[N - 1] ≤
      ENNReal.ofReal C_sq * (eLpNorm f p volume) ^ 2 := by
    have hunion : F ⁻¹' {t} ∩ U = ⋃ ξ ∈ s, (F ⁻¹' {t} ∩ ball ξ.1 (ε ξ)) := by
      ext ζ; simp [U]
    rw [hunion]
    calc ∫⁻ ζ in ⋃ ξ ∈ s, (F ⁻¹' {t} ∩ ball ξ.1 (ε ξ)), ‖𝓕 f ζ‖ₑ ^ 2 ∂μHE[N - 1]
        ≤ ∑ ξ ∈ s, ∫⁻ ζ in F ⁻¹' {t} ∩ ball ξ.1 (ε ξ), ‖𝓕 f ζ‖ₑ ^ 2 ∂μHE[N - 1] :=
          lintegral_biUnion_finset_le' s _ _
      _ ≤ ∑ ξ ∈ s, ENNReal.ofReal ((C_loc ξ) ^ 2) * (eLpNorm f p volume) ^ 2 := by
          refine Finset.sum_le_sum fun ξ hξ ↦ ?_
          have ht_ξ : t ∈ Icc (-τ_loc ξ) (τ_loc ξ) := by
            have hle : τ₀ ≤ τ_loc ξ := Finset.inf'_le τ_loc hξ
            exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have h1 := hbd ξ t ht_ξ hf
          have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
          rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (hC_pos ξ).le (by norm_num),
            ENNReal.rpow_two, Real.rpow_two] at h2
          exact h2
      _ = (∑ ξ ∈ s, ENNReal.ofReal ((C_loc ξ) ^ 2)) * (eLpNorm f p volume) ^ 2 := by
          rw [Finset.sum_mul]
      _ = ENNReal.ofReal C_sq * (eLpNorm f p volume) ^ 2 := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun ξ _ ↦ sq_nonneg _]
  calc (∫⁻ ζ in F ⁻¹' {t} ∩ U, ‖𝓕 f ζ‖ₑ ^ 2 ∂μHE[N - 1]) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal C_sq * (eLpNorm f p volume) ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq_sum (by positivity)
    _ = (ENNReal.ofReal C_sq) ^ (1 / 2 : ℝ) * ((eLpNorm f p volume) ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal (Real.sqrt C_sq) * eLpNorm f p volume := by
        rw [ENNReal.ofReal_rpow_of_nonneg hCsq_pos.le (by positivity), ← Real.sqrt_eq_rpow,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

/-- **Bochner `ℝ`-valued form of the tubular uniform Stein–Tomas theorem**: for `f ∈ L¹ ∩ L^p`,
`‖𝓕 f‖²` is `μHE[N - 1]`-integrable on `F ⁻¹' {τ} ∩ U` with uniform bound
`∫ ξ in F ⁻¹' {τ} ∩ U, ‖𝓕 f ξ‖ ^ 2 ∂μHE[N - 1] ≤ C ^ 2 * (eLpNorm f p volume).toReal ^ 2`. -/
theorem exists_steinTomas_tube_uniform_integral {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hM_cpt : IsCompact (F ⁻¹' {0})) (hreg : ∀ ξ ∈ F ⁻¹' {0}, gradient F ξ ≠ 0)
    (hcurv : EuclideanSpace.HasNonzeroPrincipalCurvatures F (F ⁻¹' {0}) k)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpc : p ≤ steinTomasExponent k) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin N))) (τ₀ C : ℝ),
      IsOpen U ∧ F ⁻¹' {0} ⊆ U ∧ 0 < τ₀ ∧ 0 < C ∧
      ∀ τ ∈ Icc (-τ₀) τ₀, ∀ {f : EuclideanSpace ℝ (Fin N) → ℂ},
        Integrable f volume → MemLp f p volume →
        IntegrableOn (fun ξ ↦ ‖𝓕 f ξ‖ ^ 2) (F ⁻¹' {τ} ∩ U) μHE[N - 1] ∧
        ∫ ξ in F ⁻¹' {τ} ∩ U, ‖𝓕 f ξ‖ ^ 2 ∂μHE[N - 1] ≤
          C ^ 2 * (eLpNorm f p volume).toReal ^ 2 := by
  obtain ⟨U, τ₀, C, hU, hMU, hτ₀, hC, hbd⟩ :=
    exists_steinTomas_tube_uniform hN hk hF hM_cpt hreg hcurv hp1 hpc
  refine ⟨U, τ₀, C, hU, hMU, hτ₀, hC, fun τ hτ {f} hf hfp ↦ ?_⟩
  have h1 := ENNReal.rpow_le_rpow (hbd τ hτ hf) (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hC.le (by norm_num), ENNReal.rpow_two, Real.rpow_two] at h1
  have hlt : ∫⁻ ξ in F ⁻¹' {τ} ∩ U, ‖𝓕 f ξ‖ₑ ^ 2 ∂μHE[N - 1] < ⊤ :=
    h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hfp.eLpNorm_lt_top))
  have hint : IntegrableOn (fun ξ ↦ ‖𝓕 f ξ‖ ^ 2) (F ⁻¹' {τ} ∩ U) μHE[N - 1] := by
    have hcont : Continuous (𝓕 f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hf
    refine ⟨(hcont.norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine (lintegral_congr fun ξ ↦ ?_).trans_lt hlt
    rw [Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
  refine ⟨hint, ?_⟩
  have htoReal : ∫ ξ in F ⁻¹' {τ} ∩ U, ‖𝓕 f ξ‖ ^ 2 ∂μHE[N - 1] =
      (∫⁻ ξ in F ⁻¹' {τ} ∩ U, ‖𝓕 f ξ‖ₑ ^ 2 ∂μHE[N - 1]).toReal := by
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    congr 1; refine lintegral_congr fun ξ ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [htoReal]
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hfp.eLpNorm_lt_top)).ne h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_pow] at htr

/-- **Compact regular hypersurface Stein–Tomas / Bak–Seeger Fourier restriction theorem** on
`M = F ⁻¹' {0}`: for `N ≥ 2`, `k ≥ 1`, smooth `F : EuclideanSpace ℝ (Fin N) → ℝ` with compact
regular level set `M = F ⁻¹' {0}` having at least `k` nonzero principal curvatures everywhere,
and any `1 ≤ p ≤ steinTomasExponent k`, there exists `C > 0` such that for every integrable `f`,
`(∫⁻ ξ in F ⁻¹' {0}, ‖𝓕 f ξ‖ₑ ^ 2 ∂μHE[N - 1]) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal C * eLpNorm f p`. -/
theorem exists_steinTomas_levelSet {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hM_cpt : IsCompact (F ⁻¹' {0})) (hreg : ∀ ξ ∈ F ⁻¹' {0}, gradient F ξ ≠ 0)
    (hcurv : EuclideanSpace.HasNonzeroPrincipalCurvatures F (F ⁻¹' {0}) k)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpc : p ≤ steinTomasExponent k) :
    ∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin N) → ℂ}, Integrable f volume →
      (∫⁻ ξ in F ⁻¹' {0}, ‖𝓕 f ξ‖ₑ ^ 2 ∂μHE[N - 1]) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal C * eLpNorm f p volume := by
  obtain ⟨U, τ₀, C, _, hMU, hτ₀, hC, hbd⟩ :=
    exists_steinTomas_tube_uniform hN hk hF hM_cpt hreg hcurv hp1 hpc
  refine ⟨C, hC, fun {f} hf ↦ ?_⟩
  have h0 := hbd 0 ⟨neg_nonpos.mpr hτ₀.le, hτ₀.le⟩ hf
  rwa [inter_eq_left.mpr hMU] at h0

/-- Coercivity criterion: if `|F ξ| → +∞` along the cocompact filter, then `F ⁻¹' Icc (-δ) δ`
is compact for every `δ > 0`. -/
theorem exists_isCompact_preimage_Icc_of_tendsto_cocompact {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : Continuous F)
    (hcoerc : Tendsto (fun ξ ↦ |F ξ|) (cocompact (EuclideanSpace ℝ (Fin N))) atTop) :
    ∃ δ > 0, IsCompact (F ⁻¹' Icc (-δ) δ) := by
  refine ⟨1, zero_lt_one, ?_⟩
  have hmem : {ξ | 1 < |F ξ|} ∈ cocompact (EuclideanSpace ℝ (Fin N)) :=
    hcoerc.eventually (eventually_gt_atTop 1)
  rw [mem_cocompact] at hmem
  obtain ⟨K, hK_cpt, hK_sub⟩ := hmem
  refine hK_cpt.of_isClosed_subset (isClosed_Icc.preimage hF) fun ξ hξ ↦ ?_
  by_contra hnot
  have hgt : 1 < |F ξ| := hK_sub hnot
  have hle : |F ξ| ≤ 1 := abs_le.mpr hξ
  linarith

/-- **Global uniform-in-`τ` Stein–Tomas / Bak–Seeger Fourier restriction theorem**: if in addition
a thin slab `F ⁻¹' Icc (-δ) δ` around `M = F ⁻¹' {0}` is compact (preventing new level-set
components from entering from infinity for `τ ≠ 0`), then there exist `τ₀ > 0` and `C > 0` such
that the exact endpoint and subcritical Stein–Tomas bound holds uniformly on the **entire** level
set `F ⁻¹' {τ}` for every `τ ∈ Icc (-τ₀) τ₀`. -/
theorem exists_steinTomas_levelSet_uniform {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hslab : ∃ δ > 0, IsCompact (F ⁻¹' Icc (-δ) δ))
    (hreg : ∀ ξ ∈ F ⁻¹' {0}, gradient F ξ ≠ 0)
    (hcurv : EuclideanSpace.HasNonzeroPrincipalCurvatures F (F ⁻¹' {0}) k)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpc : p ≤ steinTomasExponent k) :
    ∃ (τ₀ C : ℝ), 0 < τ₀ ∧ 0 < C ∧
      ∀ τ ∈ Icc (-τ₀) τ₀, ∀ {f : EuclideanSpace ℝ (Fin N) → ℂ}, Integrable f volume →
        (∫⁻ ξ in F ⁻¹' {τ}, ‖𝓕 f ξ‖ₑ ^ 2 ∂μHE[N - 1]) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal C * eLpNorm f p volume := by
  obtain ⟨δ, hδ_pos, hδ_cpt⟩ := hslab
  have hM_cpt : IsCompact (F ⁻¹' {0}) :=
    hδ_cpt.of_isClosed_subset (isClosed_singleton.preimage hF.continuous) fun ξ hξ ↦ by
      rw [mem_preimage, mem_singleton_iff] at hξ
      exact ⟨by linarith, by linarith⟩
  obtain ⟨U, τ₁, C, hU_open, hMU, hτ₁_pos, hC_pos, hbd⟩ :=
    exists_steinTomas_tube_uniform hN hk hF hM_cpt hreg hcurv hp1 hpc
  -- Show `∃ τ₂ ∈ (0, δ], F ⁻¹' Icc (-τ₂) τ₂ ⊆ U` by compactness of `(F ⁻¹' Icc (-δ) δ) \ U`.
  let K_out : Set (EuclideanSpace ℝ (Fin N)) := (F ⁻¹' Icc (-δ) δ) \ U
  have hKout_cpt : IsCompact K_out := hδ_cpt.diff hU_open
  obtain ⟨τ₂, hτ₂_pos, hτ₂_sub⟩ : ∃ τ₂ > 0, F ⁻¹' Icc (-τ₂) τ₂ ⊆ U := by
    by_cases hne : K_out.Nonempty
    · obtain ⟨ξ_m, hξ_m, hmin⟩ := hKout_cpt.exists_isMinOn hne hF.continuous.abs.continuousOn
      have hpos : 0 < |F ξ_m| := abs_pos.mpr fun h0 ↦ hξ_m.2 (hMU h0)
      refine ⟨min δ (|F ξ_m| / 2), lt_min hδ_pos (half_pos hpos), fun ξ hξ ↦ ?_⟩
      by_contra hnotU
      have hξ_out : ξ ∈ K_out := ⟨⟨by linarith [hξ.1, min_le_left δ (|F ξ_m| / 2)],
        by linarith [hξ.2, min_le_left δ (|F ξ_m| / 2)]⟩, hnotU⟩
      have hge : |F ξ_m| ≤ |F ξ| := isMinOn_iff.mp hmin ξ hξ_out
      have hle : |F ξ| ≤ |F ξ_m| / 2 := abs_le.mpr
        ⟨by linarith [hξ.1, min_le_right δ (|F ξ_m| / 2)],
         by linarith [hξ.2, min_le_right δ (|F ξ_m| / 2)]⟩
      linarith
    · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hne
      exact ⟨δ, hδ_pos, hne⟩
  let τ₀ : ℝ := min τ₁ τ₂
  have hτ₀_pos : 0 < τ₀ := lt_min hτ₁_pos hτ₂_pos
  refine ⟨τ₀, C, hτ₀_pos, hC_pos, fun τ hτ {f} hf ↦ ?_⟩
  have hτ_1 : τ ∈ Icc (-τ₁) τ₁ :=
    ⟨by linarith [hτ.1, min_le_left τ₁ τ₂], by linarith [hτ.2, min_le_left τ₁ τ₂]⟩
  have hsub_U : F ⁻¹' {τ} ⊆ U := fun ξ hξ ↦ by
    rw [mem_preimage, mem_singleton_iff] at hξ
    exact hτ₂_sub ⟨by linarith [hτ.1, min_le_right τ₁ τ₂], by linarith [hτ.2, min_le_right τ₁ τ₂]⟩
  have hstep := hbd τ hτ_1 hf
  rwa [inter_eq_left.mpr hsub_U] at hstep

/-- **Bochner `ℝ`-valued form of `exists_steinTomas_levelSet_uniform`**. -/
theorem exists_steinTomas_levelSet_uniform_integral {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hslab : ∃ δ > 0, IsCompact (F ⁻¹' Icc (-δ) δ))
    (hreg : ∀ ξ ∈ F ⁻¹' {0}, gradient F ξ ≠ 0)
    (hcurv : EuclideanSpace.HasNonzeroPrincipalCurvatures F (F ⁻¹' {0}) k)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpc : p ≤ steinTomasExponent k) :
    ∃ (τ₀ C : ℝ), 0 < τ₀ ∧ 0 < C ∧
      ∀ τ ∈ Icc (-τ₀) τ₀, ∀ {f : EuclideanSpace ℝ (Fin N) → ℂ},
        Integrable f volume → MemLp f p volume →
        IntegrableOn (fun ξ ↦ ‖𝓕 f ξ‖ ^ 2) (F ⁻¹' {τ}) μHE[N - 1] ∧
        ∫ ξ in F ⁻¹' {τ}, ‖𝓕 f ξ‖ ^ 2 ∂μHE[N - 1] ≤
          C ^ 2 * (eLpNorm f p volume).toReal ^ 2 := by
  obtain ⟨τ₀, C, hτ₀, hC, hbd⟩ :=
    exists_steinTomas_levelSet_uniform hN hk hF hslab hreg hcurv hp1 hpc
  refine ⟨τ₀, C, hτ₀, hC, fun τ hτ {f} hf hfp ↦ ?_⟩
  have h1 := ENNReal.rpow_le_rpow (hbd τ hτ hf) (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hC.le (by norm_num), ENNReal.rpow_two, Real.rpow_two] at h1
  have hlt : ∫⁻ ξ in F ⁻¹' {τ}, ‖𝓕 f ξ‖ₑ ^ 2 ∂μHE[N - 1] < ⊤ :=
    h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hfp.eLpNorm_lt_top))
  have hint : IntegrableOn (fun ξ ↦ ‖𝓕 f ξ‖ ^ 2) (F ⁻¹' {τ}) μHE[N - 1] := by
    have hcont : Continuous (𝓕 f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hf
    refine ⟨(hcont.norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine (lintegral_congr fun ξ ↦ ?_).trans_lt hlt
    rw [Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
  refine ⟨hint, ?_⟩
  have htoReal : ∫ ξ in F ⁻¹' {τ}, ‖𝓕 f ξ‖ ^ 2 ∂μHE[N - 1] =
      (∫⁻ ξ in F ⁻¹' {τ}, ‖𝓕 f ξ‖ₑ ^ 2 ∂μHE[N - 1]).toReal := by
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    congr 1; refine lintegral_congr fun ξ ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [htoReal]
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hfp.eLpNorm_lt_top)).ne h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_pow] at htr

end LevelHypersurfaceSteinTomas

/-! ### Section 4: Positive Non-Vacuity Witness and `L²` Sharpness Counterexample on `S^{N-1}` -/

section Witnesses

/-- Upper spherical cap parametrization `y ↦ appendCoord y (sqrt (1 - ‖y‖^2))` on `ℝ^{N-1}`. -/
private noncomputable def upperSphereCap (N : ℕ) (y : EuclideanSpace ℝ (Fin (N - 1))) :
    EuclideanSpace ℝ (Fin N) :=
  EuclideanSpace.appendCoord (N := N) y (Real.sqrt (1 - ‖y‖ ^ 2))

private lemma upperSphereCap_mem_sphere {N : ℕ} (hN : 2 ≤ N) {y : EuclideanSpace ℝ (Fin (N - 1))}
    (hy : ‖y‖ ≤ 1) : upperSphereCap N y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := by
  have hN1 : 1 ≤ N := by omega
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖upperSphereCap N y‖ ^ 2 = 1 := by
    have hnorm := (appendCoordLI hN1).norm_map (WithLp.toLp 2 (y, Real.sqrt (1 - ‖y‖ ^ 2)))
    rw [appendCoordLI_apply, WithLp.toLp_fst, WithLp.toLp_snd] at hnorm
    change ‖EuclideanSpace.appendCoord (N := N) y (Real.sqrt (1 - ‖y‖ ^ 2))‖ ^ 2 = 1
    rw [hnorm, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (by nlinarith [norm_nonneg y])]
    ring
  nlinarith [norm_nonneg (upperSphereCap N y)]

private lemma volume_le_euclideanHausdorffMeasure_upperSphereCap {N : ℕ} (hN : 2 ≤ N)
    (s : Set (EuclideanSpace ℝ (Fin (N - 1)))) :
    volume s ≤ μHE[N - 1] (upperSphereCap N '' s) := by
  let E' := EuclideanSpace ℝ (Fin (N - 1))
  have hlip : LipschitzWith 1 (EuclideanSpace.dropLastCoord (N := N)) := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsub : EuclideanSpace.dropLastCoord (N := N) x₁ -
        EuclideanSpace.dropLastCoord (N := N) x₂ =
        EuclideanSpace.dropLastCoord (N := N) (x₁ - x₂) := by
      ext i; simp only [PiLp.sub_apply, EuclideanSpace.dropLastCoord_apply]
    rw [hsub]
    exact norm_dropLastCoord_le (by omega) (x₁ - x₂)
  have h := hlip.lipschitzOnWith.euclideanHausdorffMeasure_image_le
    (N - 1) (s := upperSphereCap N '' s)
  have himg : EuclideanSpace.dropLastCoord (N := N) '' (upperSphereCap N '' s) = s := by
    rw [image_image]
    simp only [upperSphereCap, EuclideanSpace.dropLastCoord_appendCoord, image_id']
  have hdim : Module.finrank ℝ E' = N - 1 := finrank_euclideanSpace_fin
  have hvol : μHE[N - 1] s = volume s := by
    have h1 : μHE[Module.finrank ℝ E'] s = volume s := by
      rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    rwa [hdim] at h1
  rw [himg, hvol] at h
  simpa using h

/-- **Non-vacuity witness**: the `(N - 1)`-dimensional Euclidean Hausdorff measure of the unit
sphere `S^{N-1} ⊂ ℝ^N` is strictly positive for every `N ≥ 2`. -/
theorem euclideanHausdorffMeasure_unitSphere_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < μHE[N - 1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  let s : Set (EuclideanSpace ℝ (Fin (N - 1))) := closedBall 0 (1 / 2)
  have hs_pos : 0 < volume s :=
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (N - 1))) (by norm_num)).trans_le
      (measure_mono ball_subset_closedBall)
  have hsub : upperSphereCap N '' s ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact upperSphereCap_mem_sphere hN
      ((mem_closedBall_zero_iff.mp hy).trans (by norm_num))
  exact hs_pos.trans_le ((volume_le_euclideanHausdorffMeasure_upperSphereCap hN s).trans
    (measure_mono hsub))

/-- **Positive witness (classical Stein–Tomas theorem on the unit sphere `S^{N-1}`)**: for every
`N ≥ 2`, the unit sphere `M = {ξ | ‖ξ‖² - 1 = 0}` has `0 < μHE[N - 1] (sphere 0 1)` and satisfies
the exact endpoint `p_c = 2(N + 1)/(N + 3)` Stein–Tomas Fourier restriction inequality uniformly
across all nearby spheres `F ⁻¹' {τ}` (`|τ| ≤ τ₀`). -/
theorem exists_steinTomas_unitSphere {N : ℕ} (hN : 2 ≤ N) :
    let F : EuclideanSpace ℝ (Fin N) → ℝ := fun ξ ↦ ‖ξ‖ ^ 2 - 1
    0 < μHE[N - 1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) ∧
    ∃ (τ₀ C : ℝ), 0 < τ₀ ∧ 0 < C ∧
      ∀ τ ∈ Icc (-τ₀) τ₀, ∀ {f : EuclideanSpace ℝ (Fin N) → ℂ}, Integrable f volume →
        (∫⁻ ξ in F ⁻¹' {τ}, ‖𝓕 f ξ‖ₑ ^ 2 ∂μHE[N - 1]) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal C * eLpNorm f (steinTomasExponent (N - 1)) volume := by
  intro F
  refine ⟨euclideanHausdorffMeasure_unitSphere_pos hN, ?_⟩
  have hF_smooth : ContDiff ℝ ∞ F := (contDiff_id.norm_sq ℝ).sub contDiff_const
  have hslab : ∃ δ > 0, IsCompact (F ⁻¹' Icc (-δ) δ) := by
    refine ⟨1 / 2, by norm_num,
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 2).of_isClosed_subset
        (isClosed_Icc.preimage hF_smooth.continuous) fun ξ hξ ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    have hsq : ‖ξ‖ ^ 2 ≤ 3 / 2 := by dsimp [F] at hξ; linarith [hξ.2]
    nlinarith [norm_nonneg ξ]
  have hreg : ∀ ξ ∈ F ⁻¹' {0}, gradient F ξ ≠ 0 := fun ξ hξ ↦ by
    have h1 : ‖ξ‖ ^ 2 = 1 := sub_eq_zero.mp hξ
    have hne : ξ ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero, zero_pow two_ne_zero] at h1
      exact zero_ne_one h1
    rw [EuclideanSpace.gradient_norm_sq_sub_one]; exact smul_ne_zero two_ne_zero hne
  exact exists_steinTomas_levelSet_uniform hN (by omega : 1 ≤ N - 1) hF_smooth hslab hreg
    EuclideanSpace.unitSphere_hasNonzeroPrincipalCurvatures (one_le_steinTomasExponent _) le_rfl

/-- **Negative sharpness witness (`L²` restriction fails on `S^{N-1}`)**: for every `N ≥ 2`,
there is NO finite constant `C > 0` such that the `L²(ℝ^N) → L²(S^{N-1}, μHE[N - 1])` Fourier
restriction inequality holds for all integrable `f : EuclideanSpace ℝ (Fin N) → ℂ`. -/
theorem not_exists_steinTomas_two_unitSphere {N : ℕ} (hN : 2 ≤ N) :
    ¬ ∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin N) → ℂ}, Integrable f volume →
      (∫⁻ ξ in Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        ‖𝓕 f ξ‖ₑ ^ 2 ∂μHE[N - 1]) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal C * eLpNorm f 2 volume := by
  rintro ⟨C, hC_pos, hbd⟩
  have hN1 : 1 ≤ N := by omega
  let E := EuclideanSpace ℝ (Fin N)
  let E' := EuclideanSpace ℝ (Fin (N - 1))
  let e_last : E := EuclideanSpace.single ⟨N - 1, by omega⟩ 1
  -- Measure of the unit closed ball in `ℝ^{N-1}` is strictly positive and finite.
  let c_vol : ℝ := (volume (closedBall (0 : E') 1)).toReal
  have hvol_pos : 0 < volume (closedBall (0 : E') 1) :=
    (Metric.measure_ball_pos volume (0 : E') zero_lt_one).trans_le
      (measure_mono ball_subset_closedBall)
  have hvol_lt_top : volume (closedBall (0 : E') 1) < ⊤ :=
    (isCompact_closedBall (0 : E') 1).measure_lt_top
  have hcvol_pos : 0 < c_vol := ENNReal.toReal_pos hvol_pos.ne' hvol_lt_top.ne
  -- Test against modulated Gaussians
  -- `f_t(x) = (π / t)^(N / 2) * exp (-(π² / t) * ‖x‖² + 2π i ⟪e_last, x⟫)`.
  have hkey : ∀ t : ℝ, 4 ≤ t →
      Real.exp (-4) * c_vol * t ^ (1 / 2 : ℝ) ≤ C ^ 2 * (π / 2) ^ ((N : ℝ) / 2) := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    let b : ℝ := π ^ 2 / t
    have hb_pos : 0 < b := div_pos (sq_pos_of_pos Real.pi_pos) ht_pos
    let α : ℝ := (π / t) ^ ((N : ℝ) / 2)
    have hα_pos : 0 < α := Real.rpow_pos_of_pos (div_pos Real.pi_pos ht_pos) _
    let f : E → ℂ := fun x ↦
      (α : ℂ) * Complex.exp (-(b : ℂ) * ((‖x‖ : ℂ) ^ 2) + 2 * (π : ℂ) * Complex.I * ⟪e_last, x⟫_ℝ)
    have hf_norm : ∀ x : E, ‖f x‖ = α * Real.exp (-b * ‖x‖ ^ 2) := fun x ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le, Complex.norm_exp]
      congr 2; simp [pow_two]
    have hgauss_int : Integrable (fun x : E ↦ Real.exp (-b * ‖x‖ ^ 2)) volume :=
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (b : ℂ))
        (by simpa using hb_pos) 0 0).norm.congr
        (ae_of_all _ fun x ↦ by simp [Complex.norm_exp, ← Complex.ofReal_pow])
    have hf_cont : Continuous f :=
      continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul ((Complex.continuous_ofReal.comp continuous_norm).pow 2)).add
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.inner continuous_id)))))
    have hf_int : Integrable f volume :=
      (hgauss_int.const_mul α).mono' hf_cont.aestronglyMeasurable
        (ae_of_all _ fun x ↦ (hf_norm x).le)
    -- Compute `𝓕 f ξ = exp (-t * ‖e_last - ξ‖ ^ 2)`.
    have hFf : ∀ ξ : E, 𝓕 f ξ = Complex.exp (-(t : ℂ) * ((‖e_last - ξ‖ : ℂ) ^ 2)) := fun ξ ↦ by
      have h1 := fourier_gaussian_innerProductSpace' (V := E) (b := (b : ℂ))
        (by simpa using hb_pos) e_last ξ
      have hlin : 𝓕 f ξ = (α : ℂ) * 𝓕 (fun v : E ↦
          Complex.exp (-(b : ℂ) * ((‖v‖ : ℂ) ^ 2) +
            2 * (π : ℂ) * Complex.I * ⟪e_last, v⟫_ℝ)) ξ := by
        rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [f, smul_eq_mul]; ring
      rw [hlin, h1]
      have hdimE : Module.finrank ℝ E = N := finrank_euclideanSpace_fin
      have hcoef : (α : ℂ) * ((π : ℂ) / (b : ℂ)) ^ (Module.finrank ℝ E / 2 : ℂ) = 1 := by
        rw [hdimE]
        have hpb : (π : ℂ) / (b : ℂ) = (t / π : ℝ) := by
          dsimp [b]; push_cast; field_simp [Real.pi_ne_zero, ht_pos.ne']
        have hexp_cast : ((N : ℂ) / 2) = (((N : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hpb, hexp_cast, ← Complex.ofReal_cpow (div_nonneg ht_pos.le Real.pi_pos.le),
          ← Complex.ofReal_mul]
        have hr : α * (t / π) ^ ((N : ℝ) / 2) = 1 := by
          dsimp [α]
          rw [← Real.mul_rpow (div_nonneg Real.pi_pos.le ht_pos.le)
            (div_nonneg ht_pos.le Real.pi_pos.le)]
          have h1 : (π / t) * (t / π) = 1 := by field_simp [Real.pi_ne_zero, ht_pos.ne']
          rw [h1, Real.one_rpow]
        simp [hr]
      have hexp_eq : -((π : ℂ) ^ 2) * ((‖e_last - ξ‖ : ℂ) ^ 2) / (b : ℂ) =
          -(t : ℂ) * ((‖e_last - ξ‖ : ℂ) ^ 2) := by
        dsimp [b]; push_cast; field_simp [Real.pi_ne_zero, ht_pos.ne']
      rw [← mul_assoc, hcoef, one_mul, hexp_eq]
    -- Compute `(eLpNorm f 2 volume) ^ 2 = ENNReal.ofReal ((π / (2 * t)) ^ (N / 2))`.
    have hl2_sq : (eLpNorm f 2 volume) ^ 2 =
        ENNReal.ofReal ((π / (2 * t)) ^ ((N : ℝ) / 2)) := by
      have h2b_pos : 0 < 2 * b := by positivity
      have hsq_int : Integrable (fun x : E ↦ ‖f x‖ ^ 2) volume := by
        have h2g : Integrable (fun x : E ↦ Real.exp (-(2 * b) * ‖x‖ ^ 2)) volume :=
          (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := ((2 * b : ℝ) : ℂ))
            (by simpa using h2b_pos) 0 0).norm.congr
            (ae_of_all _ fun x ↦ by simp [Complex.norm_exp, ← Complex.ofReal_pow])
        refine (h2g.const_mul (α ^ 2)).congr (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [hf_norm x, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      have hnorm_sq_val : ∫ x : E, ‖f x‖ ^ 2 = (π / (2 * t)) ^ ((N : ℝ) / 2) := by
        have heq : (fun x : E ↦ ‖f x‖ ^ 2) = fun x : E ↦ α ^ 2 * Real.exp (-(2 * b) * ‖x‖ ^ 2) := by
          ext x; rw [hf_norm x, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
        rw [heq, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm h2b_pos]
        have hdimE : Module.finrank ℝ E = N := finrank_euclideanSpace_fin
        rw [hdimE]
        have hα2 : α ^ 2 = (π / t) ^ (N : ℝ) := by
          dsimp [α]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg Real.pi_pos.le ht_pos.le)]
          congr 1; push_cast; ring
        have hfrac : π / (2 * b) = t / (2 * π) := by
          dsimp [b]; field_simp [Real.pi_ne_zero, ht_pos.ne']
        rw [hα2, hfrac]
        have hsplit : (π / t) ^ (N : ℝ) = (π / t) ^ ((N : ℝ) / 2) * (π / t) ^ ((N : ℝ) / 2) := by
          rw [← Real.rpow_add (div_pos Real.pi_pos ht_pos)]; congr 1; ring
        rw [hsplit, mul_assoc, ← Real.mul_rpow (div_nonneg Real.pi_pos.le ht_pos.le)
          (div_nonneg ht_pos.le (by positivity)),
          ← Real.mul_rpow (div_nonneg Real.pi_pos.le ht_pos.le) (by positivity)]
        congr 1; field_simp [Real.pi_ne_zero, ht_pos.ne']
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hf_cont.aestronglyMeasurable, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
      rw [← hnorm_sq_val, ofReal_integral_eq_lintegral_ofReal hsq_int
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun x ↦ ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    -- Lower bound the surface integral over `upperSphereCap N '' closedBall 0 (t ^ (-1 / 2))`.
    let ρ : ℝ := t ^ (-(1 / 2 : ℝ))
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos ht_pos _
    have hρ_sq : ρ ^ 2 = t⁻¹ := by
      dsimp [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
      exact Real.rpow_neg_one t
    have hρ_le_half : ρ ≤ 1 / 2 := by
      have h1 : ρ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [hρ_sq]; rw [inv_le_comm₀ ht_pos (by norm_num)]; linarith
      nlinarith [hρ_pos]
    let s : Set E' := closedBall (0 : E') ρ
    have hcap_sub : upperSphereCap N '' s ⊆ Metric.sphere (0 : E) 1 := by
      rintro _ ⟨y, hy, rfl⟩
      exact upperSphereCap_mem_sphere hN ((mem_closedBall_zero_iff.mp hy).trans (by linarith))
    have hcap_lb : ∀ ξ ∈ upperSphereCap N '' s, ENNReal.ofReal (Real.exp (-4)) ≤ ‖𝓕 f ξ‖ₑ ^ 2 := by
      rintro _ ⟨y, hy, rfl⟩
      have hy_le : ‖y‖ ≤ ρ := mem_closedBall_zero_iff.mp hy
      have hy_sq : ‖y‖ ^ 2 ≤ t⁻¹ := by
        calc ‖y‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy_le 2
          _ = t⁻¹ := hρ_sq
      have hdist_sq : ‖e_last - upperSphereCap N y‖ ^ 2 ≤ 2 * t⁻¹ := by
        have he_eq : e_last = appendCoordLI hN1 (WithLp.toLp 2 ((0 : E'), (1 : ℝ))) := by
          rw [appendCoordLI_apply, WithLp.toLp_fst, WithLp.toLp_snd,
            EuclideanSpace.appendCoord_zero_one hN1]
        have hdiff : e_last - upperSphereCap N y =
            appendCoordLI hN1 (WithLp.toLp 2 (-y, 1 - Real.sqrt (1 - ‖y‖ ^ 2))) := by
          rw [he_eq, show upperSphereCap N y =
            appendCoordLI hN1 (WithLp.toLp 2 (y, Real.sqrt (1 - ‖y‖ ^ 2))) from rfl,
            ← map_sub]
          congr 1; apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp
        rw [hdiff, (appendCoordLI hN1).norm_map, WithLp.prod_norm_sq_eq_of_L2,
          WithLp.toLp_fst, WithLp.toLp_snd, norm_neg, Real.norm_eq_abs, sq_abs]
        have h1y : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [hρ_le_half, hy_le, norm_nonneg y]
        have hsqrt_le : 1 - Real.sqrt (1 - ‖y‖ ^ 2) ≤ ‖y‖ ^ 2 := by
          have h1 : 1 - ‖y‖ ^ 2 ≤ Real.sqrt (1 - ‖y‖ ^ 2) := by
            have := Real.sqrt_le_sqrt (show (1 - ‖y‖ ^ 2) ^ 2 ≤ 1 - ‖y‖ ^ 2 by nlinarith)
            rwa [Real.sqrt_sq h1y] at this
          linarith
        have hsqrt_nonneg : 0 ≤ 1 - Real.sqrt (1 - ‖y‖ ^ 2) := by
          have : Real.sqrt (1 - ‖y‖ ^ 2) ≤ 1 :=
            Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ‖y‖])
          linarith
        have hsq2 : (1 - Real.sqrt (1 - ‖y‖ ^ 2)) ^ 2 ≤ ‖y‖ ^ 2 := by
          nlinarith [sq_nonneg ‖y‖, hy_le, hρ_le_half]
        linarith
      rw [hFf, ← ofReal_norm, Complex.norm_exp]
      have hre : (-(t : ℂ) * ((‖e_last - upperSphereCap N y‖ : ℂ) ^ 2)).re =
          -t * ‖e_last - upperSphereCap N y‖ ^ 2 := by simp [pow_two]
      rw [hre, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hprod : t * ‖e_last - upperSphereCap N y‖ ^ 2 ≤ 2 := by
        calc t * ‖e_last - upperSphereCap N y‖ ^ 2 ≤ t * (2 * t⁻¹) :=
              mul_le_mul_of_nonneg_left hdist_sq ht_pos.le
          _ = 2 := by field_simp [ht_pos.ne']
      push_cast; linarith
    have hvol_s : volume s = ENNReal.ofReal (ρ ^ (N - 1)) * volume (closedBall (0 : E') 1) := by
      have hs_eq : s = ρ • closedBall (0 : E') 1 := by
        ext y
        simp only [s, mem_closedBall_zero_iff, Set.mem_smul_set]
        refine ⟨fun hy ↦ ⟨ρ⁻¹ • y, ?_, smul_inv_smul₀ hρ_pos.ne' y⟩, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
          exact (inv_mul_le_iff₀ hρ_pos).mpr (by simpa using hy)
        · rintro ⟨z, hz, rfl⟩
          rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
          exact mul_le_of_le_one_right hρ_pos.le hz
      rw [hs_eq, Measure.addHaar_smul_of_nonneg volume hρ_pos.le (closedBall (0 : E') 1),
        finrank_euclideanSpace_fin]
    have hsurf_lb : ENNReal.ofReal (Real.exp (-4) * ρ ^ (N - 1) * c_vol) ≤
        ∫⁻ ξ in Metric.sphere (0 : E) 1, ‖𝓕 f ξ‖ₑ ^ 2 ∂μHE[N - 1] := by
      calc ENNReal.ofReal (Real.exp (-4) * ρ ^ (N - 1) * c_vol)
          = ENNReal.ofReal (Real.exp (-4)) *
              (ENNReal.ofReal (ρ ^ (N - 1)) * volume (closedBall (0 : E') 1)) := by
            rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (pow_nonneg hρ_pos.le _)),
              ENNReal.ofReal_mul (Real.exp_pos _).le,
              ENNReal.ofReal_toReal hvol_lt_top.ne, mul_assoc]
        _ = ENNReal.ofReal (Real.exp (-4)) * volume s := by rw [hvol_s]
        _ ≤ ENNReal.ofReal (Real.exp (-4)) * μHE[N - 1] (upperSphereCap N '' s) := by
            gcongr; exact volume_le_euclideanHausdorffMeasure_upperSphereCap hN s
        _ = ∫⁻ _ in upperSphereCap N '' s, ENNReal.ofReal (Real.exp (-4)) ∂μHE[N - 1] := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ ξ in upperSphereCap N '' s, ‖𝓕 f ξ‖ₑ ^ 2 ∂μHE[N - 1] :=
            setLIntegral_mono' (by
              have hcont : ContinuousOn (upperSphereCap N) s :=
                ((appendCoordLI hN1).continuous.comp
                  ((WithLp.prodContinuousLinearEquiv 2 ℝ E' ℝ).symm.continuous.comp
                    (continuous_id.prodMk (Real.continuous_sqrt.comp
                      (continuous_const.sub (continuous_norm.pow 2)))))).continuousOn
              exact ((isCompact_closedBall (0 : E') ρ).image_of_continuousOn hcont).measurableSet)
              hcap_lb
        _ ≤ ∫⁻ ξ in Metric.sphere (0 : E) 1, ‖𝓕 f ξ‖ₑ ^ 2 ∂μHE[N - 1] :=
            lintegral_mono_set hcap_sub
    -- Combine with the assumed `L²` restriction bound!
    have hass := ENNReal.rpow_le_rpow (hbd hf_int) (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hC_pos.le (by norm_num),
      ENNReal.rpow_two, Real.rpow_two, hl2_sq, ← ENNReal.ofReal_mul (sq_nonneg C)] at hass
    have hreal : Real.exp (-4) * ρ ^ (N - 1) * c_vol ≤ C ^ 2 * (π / (2 * t)) ^ ((N : ℝ) / 2) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hsurf_lb.trans hass)
    have hpow_ρ : ρ ^ (N - 1) * t ^ ((N : ℝ) / 2) = t ^ (1 / 2 : ℝ) := by
      dsimp [ρ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos]
      congr 1
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simpa using Nat.cast_sub hN1
      rw [hcast]; ring
    have hpow_rhs : (π / (2 * t)) ^ ((N : ℝ) / 2) * t ^ ((N : ℝ) / 2) =
        (π / 2) ^ ((N : ℝ) / 2) := by
      rw [← Real.mul_rpow (by positivity) ht_pos.le]
      congr 1; field_simp [ht_pos.ne']
    have hmul := mul_le_mul_of_nonneg_right hreal (Real.rpow_nonneg ht_pos.le ((N : ℝ) / 2))
    calc Real.exp (-4) * c_vol * t ^ (1 / 2 : ℝ)
        = (Real.exp (-4) * ρ ^ (N - 1) * c_vol) * t ^ ((N : ℝ) / 2) := by
          rw [← hpow_ρ]; ring
      _ ≤ (C ^ 2 * (π / (2 * t)) ^ ((N : ℝ) / 2)) * t ^ ((N : ℝ) / 2) := hmul
      _ = C ^ 2 * (π / 2) ^ ((N : ℝ) / 2) := by rw [mul_assoc, hpow_rhs]
  -- Choose `t` large enough to contradict `hkey`.
  let M_rhs : ℝ := C ^ 2 * (π / 2) ^ ((N : ℝ) / 2)
  let c_lhs : ℝ := Real.exp (-4) * c_vol
  have hclhs_pos : 0 < c_lhs := mul_pos (Real.exp_pos _) hcvol_pos
  let t₀ : ℝ := max 4 ((M_rhs / c_lhs + 1) ^ 2)
  have ht₀_ge : 4 ≤ t₀ := le_max_left _ _
  have ht₀_sqrt : M_rhs / c_lhs + 1 ≤ t₀ ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have h1 : (M_rhs / c_lhs + 1) ^ 2 ≤ t₀ := le_max_right _ _
    have hnonneg : 0 ≤ M_rhs / c_lhs + 1 := by
      have : 0 ≤ M_rhs := by dsimp [M_rhs]; positivity
      positivity
    simpa [Real.sqrt_sq hnonneg] using Real.sqrt_le_sqrt h1
  have hcontr := hkey t₀ ht₀_ge
  have hgt : M_rhs < c_lhs * t₀ ^ (1 / 2 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left ht₀_sqrt hclhs_pos.le
    rw [mul_add, mul_div_cancel₀ _ hclhs_pos.ne', mul_one] at h1
    linarith
  linarith

end Witnesses

end Microlocal
