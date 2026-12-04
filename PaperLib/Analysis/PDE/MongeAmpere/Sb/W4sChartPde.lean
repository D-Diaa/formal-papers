/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.FlattenedChart
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.SchurPatch
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.W4sInteriorCauchy
public import TauCeti.Analysis.Normed.Lp.GraphDomain
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.Localization
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Topology.Algebra.Module.Trace
import TauCeti.Topology.Instances.Matrix

/-!
# Flat-Chart Half-Space Equivalence, Vanishing Boundary, and Twice-Differentiated PDE

Provides the half-space coordinate transport and twice-differentiated chart PDE machinery for
boundary `W^{4,s}` (`s > n`) Monge–Ampère estimates in a `GraphBoundaryChart`:

1. `eucSplitEquiv`, `halfBallEuc`, `ballEuc`: isometric equivalence
   `ℝ^{m+1} ≃ₗᵢ WithLp 2 (ℝ × ℝ^m)` preserving volume and aligning `halfBallOpen m r` with
   `normalHalfSpace 0 ∩ ballEuc m r`, together with `traceCLM` conjugation and matrix inverse
   differentiation helpers.
2. Vanishing-boundary membership in `W^{1,s}_0(halfBallEuc m r)` for `ζ * ∂_q ∂_p ((u - φ) ∘ c.Φ)`
   (`p ≠ 0, q ≠ 0`) via `W1p.mem_w1p0Submodule_of_continuousOn_closure`.
3. Twice-differentiated chart PDE identity and difference identity, plus localized half-space
   Calderón–Zygmund `L^s` estimates for tangential fourth partials `p ≠ 0, q ≠ 0`.
-/

@[expose] public section

noncomputable section

open PaperLib.PDE (DomainCkHolderSpace)
open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

open MongeAmpere (ballOpen mem_ballOpen)
open PaperLib.Analysis.PDE.MongeAmpere

/-! ## Section 1: Half-space splitting, measure preservation, and trace/inverse helpers -/

section ChartHalfSpace

/-- Linear isometry equivalence splitting off the normal `0`-th coordinate:
`EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))`. -/
def eucSplitEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 (fun i : Fin m ↦ x i.succ))
  invFun y := WithLp.toLp 2 (Fin.cons (WithLp.ofLp y).1 (WithLp.ofLp y).2)
  map_add' x y := congrArg (WithLp.toLp 2) (Prod.ext rfl (by ext i; rfl))
  map_smul' c x := congrArg (WithLp.toLp 2) (Prod.ext rfl (by ext i; rfl))
  left_inv x := by
    ext j
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro i; rfl
  right_inv y := by
    rcases y with ⟨a, b⟩
    exact congrArg (WithLp.toLp 2) (Prod.ext rfl (by ext i; rfl))
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [Fin.sum_univ_succ]
    simp only [Real.norm_eq_abs, sq_abs]
    change (x 0) ^ 2 + ∑ i : Fin m, (x i.succ) ^ 2 = x 0 ^ 2 + ∑ i : Fin m, x i.succ ^ 2
    rfl

@[simp]
theorem eucSplitEquiv_fst {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (eucSplitEquiv m x).fst = x 0 := rfl

@[simp]
theorem eucSplitEquiv_symm_zero {m : ℕ}
    (y : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :
    (eucSplitEquiv m).symm y 0 = (WithLp.ofLp y).1 := rfl

theorem measurePreserving_eucSplitEquiv (m : ℕ) :
    MeasurePreserving (eucSplitEquiv m) volume volume :=
  (eucSplitEquiv m).measurePreserving

/-- Image of `halfBallOpen m r` in `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))`. -/
def halfBallEuc (m : ℕ) (r : ℝ) : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :=
  ⟨eucSplitEquiv m '' (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))),
    (eucSplitEquiv m).toHomeomorph.isOpenMap _ (halfBallOpen m r).isOpen⟩

/-- Image of `ballOpen m r` in `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))`. -/
def ballEuc (m : ℕ) (r : ℝ) : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :=
  ⟨eucSplitEquiv m '' (ballOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))),
    (eucSplitEquiv m).toHomeomorph.isOpenMap _ (ballOpen m r).isOpen⟩

theorem mem_halfBallEuc_iff {m : ℕ} {r : ℝ}
    {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))} :
    z ∈ (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) ↔
      (eucSplitEquiv m).symm z ∈ halfBallOpen m r := by
  change z ∈ eucSplitEquiv m '' (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))) ↔ _
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨_, h, (eucSplitEquiv m).apply_symm_apply z⟩

theorem mem_ballEuc_iff {m : ℕ} {r : ℝ}
    {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))} :
    z ∈ (ballEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) ↔
      (eucSplitEquiv m).symm z ∈ ballOpen m r := by
  change z ∈ eucSplitEquiv m '' (ballOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))) ↔ _
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨_, h, (eucSplitEquiv m).apply_symm_apply z⟩

theorem halfBallEuc_inter_ballEuc_eq (m : ℕ) (r : ℝ) :
    (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) ∩
        (ballEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) =
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin m)) 0 :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) ∩
        (ballEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) := by
  ext z
  change (z ∈ (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) ∧
      z ∈ (ballEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))) ↔
    (z ∈ (normalHalfSpace (E := EuclideanSpace ℝ (Fin m)) 0 :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) ∧
      z ∈ (ballEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))))
  rw [mem_halfBallEuc_iff, mem_ballEuc_iff, mem_halfBallOpen, mem_ballOpen, SetLike.mem_coe,
    mem_normalHalfSpace, eucSplitEquiv_symm_zero]
  tauto

theorem isBounded_halfBallEuc (m : ℕ) (r : ℝ) :
    Bornology.IsBounded
      (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) := by
  refine (isBounded_ball (x := (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) (r := r)).subset ?_
  intro z hz
  rw [mem_halfBallEuc_iff, mem_halfBallOpen] at hz
  simpa [mem_ball, dist_zero_right, (eucSplitEquiv m).symm.norm_map] using hz.1

theorem frontier_halfBallEuc_subset (m : ℕ) (r : ℝ) :
    frontier (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) ⊆
      (eucSplitEquiv m) ''
        frontier (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
  have h := (eucSplitEquiv m).toHomeomorph.image_frontier
    (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))
  exact h.symm.le

/-- Matrix-to-CLM conjugation by `eucSplitEquiv m` preserves uniform ellipticity. -/
theorem eucSplit_clm_quadratic_ge {m : ℕ} {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {lam : ℝ} (hB : ∀ η : EuclideanSpace ℝ (Fin (m + 1)), lam * ‖η‖ ^ 2 ≤ B.toQuadraticForm' η)
    (ξ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :
    let e := eucSplitEquiv m
    let B_clm : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) :=
      e.toContinuousLinearMap ∘L
        (Matrix.toEuclideanCLM (𝕜 := ℝ) B :
          EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) ∘L
        e.symm.toContinuousLinearMap
    lam * ‖ξ‖ ^ 2 ≤ ⟪B_clm ξ, ξ⟫_ℝ := by
  intro e B_clm
  have h1 : ⟪B_clm ξ, ξ⟫_ℝ =
      ⟪(Matrix.toEuclideanCLM (𝕜 := ℝ) B) (e.symm ξ), e.symm ξ⟫_ℝ := by
    dsimp [B_clm]
    calc ⟪e ((Matrix.toEuclideanCLM (𝕜 := ℝ) B) (e.symm ξ)), ξ⟫_ℝ
        = ⟪e ((Matrix.toEuclideanCLM (𝕜 := ℝ) B) (e.symm ξ)), e (e.symm ξ)⟫_ℝ := by
          rw [e.apply_symm_apply]
      _ = ⟪(Matrix.toEuclideanCLM (𝕜 := ℝ) B) (e.symm ξ), e.symm ξ⟫_ℝ :=
          e.inner_map_map _ _
  have h2 : ⟪(Matrix.toEuclideanCLM (𝕜 := ℝ) B) (e.symm ξ), e.symm ξ⟫_ℝ =
      B.toQuadraticForm' (e.symm ξ) := by
    simp only [Matrix.toQuadraticForm'_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, Matrix.toEuclideanCLM_apply]
    rfl
  rw [h1, h2, ← e.symm.norm_map ξ]
  exact hB (e.symm ξ)

/-- Operator norm bound for `e ∘L Matrix.toEuclideanCLM B ∘L e.symm` via max matrix entry. -/
theorem norm_eucSplit_clm_le {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ i j, |B i j| ≤ M) :
    let e := eucSplitEquiv m
    ‖e.toContinuousLinearMap ∘L
        (Matrix.toEuclideanCLM (𝕜 := ℝ) B :
          EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) ∘L
        e.symm.toContinuousLinearMap‖ ≤
      ((m + 1 : ℕ) : ℝ) * M := by
  intro e
  have hB_op : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) B :
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))‖ ≤
      ((m + 1 : ℕ) : ℝ) * M := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin (m + 1),
        ‖((Matrix.toEuclideanCLM (𝕜 := ℝ) B) η) i‖ ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * (M * ‖η‖) ^ 2 := by
      intro i
      rw [Real.norm_eq_abs, sq_abs]
      simp only [Matrix.toEuclideanCLM_apply]
      calc (∑ j : Fin (m + 1), B i j * η j) ^ 2
          ≤ (∑ j : Fin (m + 1), (B i j) ^ 2) * (∑ j : Fin (m + 1), (η j) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ B i j) (fun j ↦ η j)
        _ ≤ (∑ _j : Fin (m + 1), M ^ 2) * ‖η‖ ^ 2 := by
            refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
            · refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [← sq_abs (B i j)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hB i j) 2
            · rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_le_sum fun j _ ↦ ?_
              simp [Real.norm_eq_abs, sq_abs]
        _ = ((m + 1 : ℕ) : ℝ) * (M * ‖η‖) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    calc ∑ i : Fin (m + 1), ‖((Matrix.toEuclideanCLM (𝕜 := ℝ) B) η) i‖ ^ 2
        ≤ ∑ _i : Fin (m + 1), ((m + 1 : ℕ) : ℝ) * (M * ‖η‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (((m + 1 : ℕ) : ℝ) * M * ‖η‖) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
  calc ‖(e.toContinuousLinearMap ∘L
          (Matrix.toEuclideanCLM (𝕜 := ℝ) B :
            EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) ∘L
          e.symm.toContinuousLinearMap) ξ‖
      = ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) B) (e.symm ξ)‖ := by
        simp [e.norm_map]
    _ ≤ ((m + 1 : ℕ) : ℝ) * M * ‖e.symm ξ‖ :=
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) B).le_opNorm (e.symm ξ)).trans
          (mul_le_mul_of_nonneg_right hB_op (norm_nonneg _))
    _ = ((m + 1 : ℕ) : ℝ) * M * ‖ξ‖ := by rw [e.symm.norm_map]

/-- Conjugation by `eucSplitEquiv` identifies `traceCLM (B_clm ∘L D²(z ∘ e.symm))` with the
coordinate sum `∑ i, ∑ j, B i j * ∂_{i j} z`. -/
theorem traceCLM_eucSplit_eq {m : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hS : IsOpen S)
    {z : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hz : ContDiffOn ℝ 2 z S)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ S)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hB : B.IsSymm) :
    let e := eucSplitEquiv m
    let B_clm : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) :=
      e.toContinuousLinearMap ∘L
        (Matrix.toEuclideanCLM (𝕜 := ℝ) B :
          EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) ∘L
        e.symm.toContinuousLinearMap
    traceCLM ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
        (B_clm ∘L iteratedGradientChain (z ∘ e.symm) 1 (e y)) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        B i j * fderiv ℝ (fderiv ℝ z) y (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) := by
  intro e B_clm
  have hgrad_chain : iteratedGradientChain (z ∘ e.symm) 1 (e y) =
      e.toContinuousLinearMap ∘L iteratedGradientChain z 1 y ∘L
        e.symm.toContinuousLinearMap := by
    have hev : iteratedGradientChain (z ∘ e.symm) 0 =ᶠ[𝓝 (e y)]
        fun w ↦ e (iteratedGradientChain z 0 (e.symm w)) := by
      filter_upwards [(e.symm.continuous.continuousAt.preimage_mem_nhds
        (hS.mem_nhds (by simpa using hy)))] with w hw
      have hzd : DifferentiableAt ℝ z (e.symm w) :=
        ((hz.contDiffAt (hS.mem_nhds hw)).differentiableAt (by norm_num))
      apply ext_inner_right ℝ
      intro v
      rw [iteratedGradientChain_zero, iteratedGradientChain_zero, gradient, gradient]
      have hcomp : fderiv ℝ (z ∘ e.symm) w v = fderiv ℝ z (e.symm w) (e.symm v) := by
        have hdf := hzd.hasFDerivAt.comp w e.symm.hasFDerivAt
        rw [hdf.fderiv]; rfl
      calc ⟪(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (z ∘ e.symm) w), v⟫_ℝ
          = fderiv ℝ (z ∘ e.symm) w v := InnerProductSpace.toDual_symm_apply
        _ = fderiv ℝ z (e.symm w) (e.symm v) := hcomp
        _ = ⟪(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ z (e.symm w)), e.symm v⟫_ℝ :=
            InnerProductSpace.toDual_symm_apply.symm
        _ = ⟪e ((InnerProductSpace.toDual ℝ _).symm (fderiv ℝ z (e.symm w))),
              e (e.symm v)⟫_ℝ := (e.inner_map_map _ _).symm
        _ = ⟪e ((InnerProductSpace.toDual ℝ _).symm (fderiv ℝ z (e.symm w))), v⟫_ℝ := by
            rw [e.apply_symm_apply]
    have hz1 : ContDiffAt ℝ 1 (iteratedGradientChain z 0) y :=
      contDiffAt_iteratedGradientChain (hz.contDiffAt (hS.mem_nhds hy)) 0 (by norm_num)
    have hfd1 : HasFDerivAt (fun x ↦ e (iteratedGradientChain z 0 x))
        (e.toContinuousLinearMap ∘L fderiv ℝ (iteratedGradientChain z 0) y) (e.symm (e y)) := by
      rw [e.symm_apply_apply]
      exact e.hasFDerivAt.comp y (hz1.differentiableAt one_ne_zero).hasFDerivAt
    have hfd := hfd1.comp (e y) e.symm.hasFDerivAt
    rw [iteratedGradientChain_succ, iteratedGradientChain_succ, hev.fderiv_eq]
    ext v
    have hv := congrArg (fun L : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ↦ L v) hfd.fderiv
    simpa [Function.comp_def, ContinuousLinearMap.comp_assoc] using hv
  rw [hgrad_chain]
  have hconj :
      B_clm ∘L (e.toContinuousLinearMap ∘L iteratedGradientChain z 1 y ∘L
          e.symm.toContinuousLinearMap) =
        e.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) B :
            EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) ∘L
            iteratedGradientChain z 1 y) ∘L
          e.toContinuousLinearEquiv.symm.toContinuousLinearMap := by
    ext v; simp [B_clm]
  rw [hconj, ContinuousLinearEquiv.traceCLM_comp_comp_symm, traceCLM_apply]
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, OrthonormalBasis.coe_toBasis]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (b.repr ((Matrix.toEuclideanCLM (𝕜 := ℝ) B)
    (iteratedGradientChain z 1 y (b j)))) j = _
  rw [EuclideanSpace.basisFun_repr]
  simp only [b, EuclideanSpace.basisFun_apply]
  have hmat : ((Matrix.toEuclideanCLM (𝕜 := ℝ) B)
      (iteratedGradientChain z 1 y (EuclideanSpace.single j (1 : ℝ)))) j =
      ∑ i : Fin (m + 1), B j i *
        (iteratedGradientChain z 1 y (EuclideanSpace.single j (1 : ℝ))) i := by
    rfl
  rw [hmat]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsym : B j i = B i j := congrFun (congrFun hB.eq i) j
  rw [hsym]
  congr 1
  have h1 := snd_partial_inner_iteratedGradientChain hS hz hy j i
  have h2 : ⟪iteratedGradientChain z 1 y (EuclideanSpace.single j (1 : ℝ)),
      EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      (iteratedGradientChain z 1 y (EuclideanSpace.single j (1 : ℝ))) i := by
    rw [real_inner_comm, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
  rw [← h2]
  exact h1.trans ((hz.contDiffAt (hS.mem_nhds hy)).isSymmSndFDerivAt (by norm_num) _ _)

/-- Differentiability and explicit formula `(A⁻¹)' = - A⁻¹ * A' * A⁻¹` for an invertible
matrix curve `A : ℝ → Matrix (Fin N) (Fin N) ℝ`. -/
theorem hasDerivAt_matrix_inv_of_det_ne_zero {N : ℕ}
    {A : ℝ → Matrix (Fin N) (Fin N) ℝ} {A' : Matrix (Fin N) (Fin N) ℝ}
    (hdet : (A 0).det ≠ 0) (hA : ∀ i j : Fin N, HasDerivAt (fun t ↦ A t i j) (A' i j) 0) :
    ∀ i j : Fin N,
      HasDerivAt (fun t ↦ (A t)⁻¹ i j) ((-(A 0)⁻¹ * A' * (A 0)⁻¹) i j) 0 := by
  have hA_cont : ContinuousAt A 0 :=
    continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ (hA i j).continuousAt
  have hdet_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), (A t).det ≠ 0 :=
    ((Continuous.matrix_det continuous_id).continuousAt.comp hA_cont).eventually_ne hdet
  have hinv_cont : ContinuousAt (fun t ↦ (A t)⁻¹) 0 := by
    have hsm : ContinuousAt (fun t ↦ ((A t).det)⁻¹ • (A t).adjugate) 0 :=
      (((Continuous.matrix_det continuous_id).continuousAt.comp hA_cont).inv₀ hdet).smul
        ((Continuous.matrix_adjugate continuous_id).continuousAt.comp hA_cont)
    refine hsm.congr ?_
    filter_upwards [hdet_nhds] with t ht
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  intro i j
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope_eq : (fun t : ℝ ↦ slope (fun s ↦ (A s)⁻¹ i j) 0 t) =ᶠ[𝓝[≠] 0]
      fun t : ℝ ↦ ∑ k : Fin N, ∑ l : Fin N,
        (-(A t)⁻¹ i k) * slope (fun s ↦ A s k l) 0 t * ((A 0)⁻¹ l j) := by
    have hnhds_ne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (A t).det ≠ 0 ∧ t ≠ 0 :=
      Eventually.and (nhdsWithin_le_nhds hdet_nhds) self_mem_nhdsWithin
    filter_upwards [hnhds_ne] with t ⟨ht_det, _⟩
    have hAt_unit : IsUnit (A t).det := isUnit_iff_ne_zero.2 ht_det
    have hA0_unit : IsUnit (A 0).det := isUnit_iff_ne_zero.2 hdet
    have hsub : (A t)⁻¹ - (A 0)⁻¹ = -(A t)⁻¹ * (A t - A 0) * (A 0)⁻¹ := by
      calc (A t)⁻¹ - (A 0)⁻¹
          = (A t)⁻¹ * 1 - (A t)⁻¹ * (A t * (A 0)⁻¹) := by
            rw [Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAt_unit,
              Matrix.one_mul]
        _ = (A t)⁻¹ * (A 0 * (A 0)⁻¹) - (A t)⁻¹ * (A t * (A 0)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hA0_unit]
        _ = -(A t)⁻¹ * (A t - A 0) * (A 0)⁻¹ := by
            simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
            abel
    have hij : t⁻¹ * ((A t)⁻¹ i j - (A 0)⁻¹ i j) =
        t⁻¹ * (-(A t)⁻¹ * (A t - A 0) * (A 0)⁻¹) i j := by
      simpa [smul_eq_mul] using congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ t⁻¹ • M i j) hsub
    simp only [slope_def_module, sub_zero, smul_eq_mul]
    rw [hij]
    simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.sub_apply, neg_mul, mul_neg,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  refine Tendsto.congr' hslope_eq.symm ?_
  have hsum_lim : ∀ {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℝ},
      (∀ x ∈ s, Tendsto (f x) (𝓝[≠] 0) (𝓝 (a x))) →
      Tendsto (fun t ↦ ∑ x ∈ s, f x t) (𝓝[≠] 0) (𝓝 (∑ x ∈ s, a x)) := by
    intro ι s f a h
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      exact (h x (Finset.mem_insert_self _ _)).add
        (ih fun y hy ↦ h y (Finset.mem_insert_of_mem hy))
  have hlim_sum : Tendsto (fun t : ℝ ↦ ∑ k : Fin N, ∑ l : Fin N,
      (-(A t)⁻¹ i k) * slope (fun s ↦ A s k l) 0 t * ((A 0)⁻¹ l j)) (𝓝[≠] 0)
      (𝓝 (∑ k : Fin N, ∑ l : Fin N, (-(A 0)⁻¹ i k) * A' k l * ((A 0)⁻¹ l j))) := by
    refine hsum_lim Finset.univ fun k _ ↦ hsum_lim Finset.univ fun l _ ↦ ?_
    have h_inv_t : Tendsto (fun t : ℝ ↦ -(A t)⁻¹ i k) (𝓝[≠] 0) (𝓝 (-(A 0)⁻¹ i k)) := by
      have hc : ContinuousAt (fun t ↦ -(A t)⁻¹ i k) 0 :=
        ((continuous_apply k).comp ((continuous_apply i).comp continuous_id)).continuousAt.comp
          hinv_cont |>.neg
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have h_slope_t : Tendsto (fun t : ℝ ↦ slope (fun s ↦ A s k l) 0 t) (𝓝[≠] 0) (𝓝 (A' k l)) :=
      (hasDerivAt_iff_tendsto_slope.1 (hA k l))
    exact (h_inv_t.mul h_slope_t).mul_const ((A 0)⁻¹ l j)
  have htarget : (-(A 0)⁻¹ * A' * (A 0)⁻¹) i j =
      ∑ k : Fin N, ∑ l : Fin N, (-(A 0)⁻¹ i k) * A' k l * ((A 0)⁻¹ l j) := by
    simp only [Matrix.mul_apply, Matrix.neg_apply, Finset.sum_mul,
      Finset.sum_neg_distrib, neg_mul, mul_assoc]
    congr 1
    exact Finset.sum_comm
  rw [htarget]
  exact hlim_sum

end ChartHalfSpace

/-! ## Section 2: Smooth cutoffs and vanishing-boundary tangential derivatives -/

section VanishingTangential

/-- Existence of a smooth cutoff `ζ` on `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))` equal to `1`
on `halfBallEuc m (r / 2)`, compactly supported inside `ballEuc m r`, taking values in `[0, 1]`,
with explicit first and second derivative bounds. -/
theorem exists_smooth_cutoff_euc (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ (ζ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ) (M₁ M₂ : ℝ),
      0 ≤ M₁ ∧ 0 ≤ M₂ ∧ ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧
      tsupport ζ ⊆ (ballEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) ∧
      (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧
      (∀ z ∈ (halfBallEuc m (r / 2) : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))), ζ z = 1) ∧
      (∀ z, ‖∇ ζ z‖ ≤ M₁) ∧ (∀ z, ‖fderiv ℝ (∇ ζ) z‖ ≤ M₂) := by
  obtain ⟨c, hc, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall
    (E := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
  have hr2 : 0 ≤ r / 2 := by positivity
  have hr3 : r / 2 < 3 * r / 4 := by linarith
  obtain ⟨ζ, hζ_cd, hζ_rng, hζ_one, hζ_ts, hζ_g, hζ_H⟩ := hcut 0 hr2 hr3
  have hts_ball : tsupport ζ ⊆
      (ballEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) := by
    intro z hz
    rw [mem_ballEuc_iff, mem_ballOpen, mem_ball, dist_zero_right]
    rw [(eucSplitEquiv m).symm.norm_map]
    have hcb : z ∈ closedBall (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) (3 * r / 4) :=
      hζ_ts hz
    rw [mem_closedBall, dist_zero_right] at hcb
    linarith
  have hcpt : HasCompactSupport ζ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (3 * r / 4))
      (subset_closure.trans hζ_ts)
  refine ⟨ζ, c / (3 * r / 4 - r / 2), c / (3 * r / 4 - r / 2) ^ 2,
    by positivity, by positivity, hζ_cd, hcpt, hts_ball, fun z ↦ ?_, fun z hz ↦ ?_, hζ_g, hζ_H⟩
  · exact hζ_rng ⟨z, rfl⟩
  · rw [mem_halfBallEuc_iff, mem_halfBallOpen] at hz
    refine hζ_one ?_
    rw [mem_closedBall, dist_zero_right, ← (eucSplitEquiv m).symm.norm_map]
    have hz1 : ‖(eucSplitEquiv m).symm z‖ < r / 2 := by simpa [mem_ball, dist_zero_right] using hz.1
    exact hz1.le

/-- **Tangential boundary vanishing via Mean Value Theorem.** If `f` is continuous on
`closure (halfBallOpen m r)`, `C¹` on `halfBallOpen m r`, vanishes on `ball 0 r ∩ {y | y 0 = 0}`,
and `df_ext` is continuous on `closure (halfBallOpen m r)` agreeing with `∂_p f` (`p ≠ 0`) on
`halfBallOpen m r`, then `df_ext y₀ = 0` at every `y₀ ∈ ball 0 r` with `y₀ 0 = 0`. -/
theorem tangential_deriv_zero_on_flat_boundary {m : ℕ} {r : ℝ}
    {p : Fin (m + 1)} (hp0 : p ≠ 0)
    {f df_ext : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf_cont : ContinuousOn f (closure (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (hf_cd : ContDiffOn ℝ 1 f (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hf_zero : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, y 0 = 0 → f y = 0)
    (hdf_cont : ContinuousOn df_ext
      (closure (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (hdf_eq : ∀ y ∈ (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      df_ext y = fderiv ℝ f y (EuclideanSpace.single p 1))
    {y₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (hy₀_ball : y₀ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r) (hy₀_0 : y₀ 0 = 0) :
    df_ext y₀ = 0 := by
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := halfBallOpen m r
  have hS_open : IsOpen S := (halfBallOpen m r).isOpen
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  let ep : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single p 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hep_norm : ‖ep‖ = 1 := by simp [ep, PiLp.norm_single]
  have hep_0 : ep 0 = 0 := by
    simp [ep, hp0.symm]
  have hy₀_cl : y₀ ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (ε / 2) ((r - ‖y₀‖) / 2)
    have hgap : 0 < r - ‖y₀‖ := sub_pos.2 (by simpa [mem_ball, dist_zero_right] using hy₀_ball)
    have ht_pos : 0 < t := lt_min (half_pos hε) (half_pos hgap)
    refine ⟨y₀ + t • e₀, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_zero_right]
      calc ‖y₀ + t • e₀‖ ≤ ‖y₀‖ + ‖t • e₀‖ := norm_add_le _ _
        _ = ‖y₀‖ + t := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he₀_norm, mul_one]
        _ < r := by
          have ht_le : t ≤ (r - ‖y₀‖) / 2 := min_le_right _ _
          linarith
    · simp [e₀, hy₀_0, ht_pos]
    · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos, he₀_norm, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
  rw [zero_add]
  have hdf_ca : ContinuousWithinAt df_ext (closure S) y₀ := hdf_cont y₀ hy₀_cl
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousWithinAt_iff.1 hdf_ca ε hε
  have hgap : 0 < r - ‖y₀‖ := sub_pos.2 (by simpa [mem_ball, dist_zero_right] using hy₀_ball)
  let a : ℝ := min (η / 4) ((r - ‖y₀‖) / 4)
  have ha_pos : 0 < a := lt_min (by positivity) (by positivity)
  let y_a : EuclideanSpace ℝ (Fin (m + 1)) := y₀ + a • ep
  have hy_a_ball : y_a ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r := by
    rw [mem_ball, dist_zero_right]
    calc ‖y₀ + a • ep‖ ≤ ‖y₀‖ + ‖a • ep‖ := norm_add_le _ _
      _ = ‖y₀‖ + a := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos, hep_norm, mul_one]
      _ < r := by
        have ha_le : a ≤ (r - ‖y₀‖) / 4 := min_le_right _ _
        linarith
  have hy_a_0 : y_a 0 = 0 := by simp [y_a, hy₀_0, hep_0]
  have hy_a_cl : y_a ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have hgap_a : 0 < r - ‖y_a‖ := sub_pos.2 (by simpa [mem_ball, dist_zero_right] using hy_a_ball)
    let t : ℝ := min (δ / 2) ((r - ‖y_a‖) / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ) (half_pos hgap_a)
    refine ⟨y_a + t • e₀, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_zero_right]
      calc ‖y_a + t • e₀‖ ≤ ‖y_a‖ + ‖t • e₀‖ := norm_add_le _ _
        _ = ‖y_a‖ + t := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he₀_norm, mul_one]
        _ < r := by have := min_le_right (δ / 2) ((r - ‖y_a‖) / 2); linarith
    · simp [e₀, hy_a_0, ht_pos]
    · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos, he₀_norm, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hmvt : ∀ t ∈ Ioo (0 : ℝ) a, |f (y₀ + t • e₀ + a • ep) - f (y₀ + t • e₀) - a * df_ext y₀| <
      a * ε := fun t ⟨ht_pos, ht_lt⟩ ↦ by
    let g : ℝ → ℝ := fun τ ↦ f (y₀ + t • e₀ + τ • ep)
    let g' : ℝ → ℝ := fun τ ↦ df_ext (y₀ + t • e₀ + τ • ep)
    have hpt_in : ∀ τ ∈ Icc (0 : ℝ) a, y₀ + t • e₀ + τ • ep ∈ S := fun τ ⟨h0τ, hτa⟩ ↦ by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_zero_right]
        calc ‖y₀ + t • e₀ + τ • ep‖ ≤ ‖y₀ + t • e₀‖ + ‖τ • ep‖ := norm_add_le _ _
          _ ≤ ‖y₀‖ + ‖t • e₀‖ + ‖τ • ep‖ := add_le_add (norm_add_le _ _) le_rfl
          _ = ‖y₀‖ + t + τ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he₀_norm, mul_one,
                norm_smul, Real.norm_eq_abs, abs_of_nonneg h0τ, hep_norm, mul_one]
          _ < r := by
              have ha_le : a ≤ (r - ‖y₀‖) / 4 := min_le_right _ _
              linarith
      · simp [e₀, hep_0, hy₀_0, ht_pos]
    have hg_cont : ContinuousOn g (Icc 0 a) :=
      hf_cont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        fun τ hτ ↦ subset_closure (hpt_in τ hτ)
    have hg_deriv : ∀ τ ∈ Ioo 0 a, HasDerivAt g (g' τ) τ := fun τ hτ ↦ by
      have hmem : y₀ + t • e₀ + τ • ep ∈ S := hpt_in τ ⟨hτ.1.le, hτ.2.le⟩
      have hfd := ((hf_cd.contDiffAt (hS_open.mem_nhds hmem)).differentiableAt
        one_ne_zero).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ y₀ + t • e₀ + s • ep) ep τ := by
        simpa using ((hasDerivAt_id τ).smul_const ep).const_add (y₀ + t • e₀)
      have hc := hfd.comp_hasDerivAt τ hline
      change HasDerivAt (f ∘ fun s : ℝ ↦ y₀ + t • e₀ + s • ep) (df_ext (y₀ + t • e₀ + τ • ep)) τ
      rw [hdf_eq _ hmem]
      exact hc
    obtain ⟨τ, hτ, hslope⟩ := exists_hasDerivAt_eq_slope g g' ha_pos hg_cont hg_deriv
    have hτ_dist : dist (y₀ + t • e₀ + τ • ep) y₀ < η := by
      rw [dist_eq_norm, show y₀ + t • e₀ + τ • ep - y₀ = t • e₀ + τ • ep by abel]
      calc ‖t • e₀ + τ • ep‖ ≤ ‖t • e₀‖ + ‖τ • ep‖ := norm_add_le _ _
        _ = t + τ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he₀_norm, mul_one,
              norm_smul, Real.norm_eq_abs, abs_of_pos hτ.1, hep_norm, mul_one]
        _ < 2 * a := by linarith [hτ.2]
        _ ≤ η / 2 := by linarith [min_le_left (η / 4) ((r - ‖y₀‖) / 4)]
        _ < η := half_lt_self hη
    have hε_τ : |df_ext (y₀ + t • e₀ + τ • ep) - df_ext y₀| < ε := by
      simpa only [Real.dist_eq] using
        hη_ball (subset_closure (hpt_in τ ⟨hτ.1.le, hτ.2.le⟩)) hτ_dist
    have hdiff : g a - g 0 = a * g' τ := by
      rw [sub_zero] at hslope
      have := congrArg (a * ·) hslope.symm
      field_simp [ha_pos.ne'] at this ⊢
      linarith
    have hg0 : g 0 = f (y₀ + t • e₀) := by simp [g]
    have hsub : f (y₀ + t • e₀ + a • ep) - f (y₀ + t • e₀) - a * df_ext y₀ =
        a * (df_ext (y₀ + t • e₀ + τ • ep) - df_ext y₀) := by
      have hga : g a = f (y₀ + t • e₀ + a • ep) := rfl
      rw [← hga, ← hg0, hdiff]
      dsimp only [g']
      ring
    rw [hsub, abs_mul, abs_of_pos ha_pos]
    exact mul_lt_mul_of_pos_left hε_τ ha_pos
  have ht_mem_cl : ∀ t ∈ Ioo (0 : ℝ) a,
      y₀ + t • e₀ + a • ep ∈ closure S ∧ y₀ + t • e₀ ∈ closure S := fun t ⟨ht_pos, ht_lt⟩ ↦ by
    have ha_le : a ≤ (r - ‖y₀‖) / 4 := min_le_right _ _
    have h1 : y₀ + t • e₀ + a • ep ∈ S := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_zero_right]
        calc ‖y₀ + t • e₀ + a • ep‖ ≤ ‖y₀ + t • e₀‖ + ‖a • ep‖ := norm_add_le _ _
          _ ≤ ‖y₀‖ + ‖t • e₀‖ + ‖a • ep‖ := add_le_add (norm_add_le _ _) le_rfl
          _ = ‖y₀‖ + t + a := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he₀_norm, mul_one,
                norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos, hep_norm, mul_one]
          _ < r := by linarith
      · simp [e₀, hep_0, hy₀_0, ht_pos]
    have h2 : y₀ + t • e₀ ∈ S := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_zero_right]
        calc ‖y₀ + t • e₀‖ ≤ ‖y₀‖ + ‖t • e₀‖ := norm_add_le _ _
          _ = ‖y₀‖ + t := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he₀_norm, mul_one]
          _ < r := by linarith
      · simp [e₀, hy₀_0, ht_pos]
    exact ⟨subset_closure h1, subset_closure h2⟩
  have hlim1 : Tendsto (fun t : ℝ ↦ f (y₀ + t • e₀ + a • ep)) (𝓝[>] 0) (𝓝 0) := by
    have hca : ContinuousWithinAt f (closure S) y_a := hf_cont y_a hy_a_cl
    have hpt : Tendsto (fun t : ℝ ↦ y₀ + t • e₀ + a • ep) (𝓝[>] 0) (𝓝[closure S] y_a) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun t : ℝ ↦ y₀ + t • e₀ + a • ep) :=
          (continuous_const.add (continuous_id.smul continuous_const)).add continuous_const
        simpa [y_a] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT ha_pos] with t ht
        exact (ht_mem_cl t ht).1
    have hres : Tendsto (f ∘ fun t : ℝ ↦ y₀ + t • e₀ + a • ep) (𝓝[>] 0) (𝓝 (f y_a)) :=
      hca.tendsto.comp hpt
    rwa [hf_zero y_a hy_a_ball hy_a_0] at hres
  have hlim2 : Tendsto (fun t : ℝ ↦ f (y₀ + t • e₀)) (𝓝[>] 0) (𝓝 0) := by
    have hca : ContinuousWithinAt f (closure S) y₀ := hf_cont y₀ hy₀_cl
    have hpt : Tendsto (fun t : ℝ ↦ y₀ + t • e₀) (𝓝[>] 0) (𝓝[closure S] y₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun t : ℝ ↦ y₀ + t • e₀) :=
          continuous_const.add (continuous_id.smul continuous_const)
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT ha_pos] with t ht
        exact (ht_mem_cl t ht).2
    have hres : Tendsto (f ∘ fun t : ℝ ↦ y₀ + t • e₀) (𝓝[>] 0) (𝓝 (f y₀)) :=
      hca.tendsto.comp hpt
    rwa [hf_zero y₀ hy₀_ball hy₀_0] at hres
  have hlim : Tendsto (fun t : ℝ ↦ |f (y₀ + t • e₀ + a • ep) - f (y₀ + t • e₀) - a * df_ext y₀|)
      (𝓝[>] 0) (𝓝 |0 - 0 - a * df_ext y₀|) :=
    ((hlim1.sub hlim2).sub_const (a * df_ext y₀)).abs
  have hle_aε : |0 - 0 - a * df_ext y₀| ≤ a * ε :=
    le_of_tendsto hlim (Filter.Eventually.mono (Ioo_mem_nhdsGT ha_pos) fun t ht ↦ (hmvt t ht).le)
  have hle' : a * |df_ext y₀| ≤ a * ε := by
    simpa [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos ha_pos] using hle_aε
  exact le_of_mul_le_mul_left hle' ha_pos

private lemma mem_wkp_of_contDiffOn_bound_euc {m : ℕ} {r : ℝ}
    {s : ℝ≥0∞} [Fact (1 ≤ s)] {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M : ℝ≥0}
    (hf_cd : ContDiffOn ℝ 2 f (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hf_bnd : ∀ k ≤ 2, ∀ y ∈ (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ‖iteratedFDeriv ℝ k f y‖ ≤ M) :
    ∃ zW : Wkp (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) (halfBallEuc m r) s 2,
      (Wkp.value 2 zW : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ) =ᵐ[
        volume.restrict (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))]
        (fun z ↦ f ((eucSplitEquiv m).symm z)) := by
  let e := eucSplitEquiv m
  have hf_euc : ContDiffOn ℝ 2 (f ∘ e.symm)
      (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) :=
    hf_cd.comp e.symm.contDiff.contDiffOn fun z hz ↦ mem_halfBallEuc_iff.1 hz
  have hf_mem : ∀ k ≤ 2, MemLp (iteratedFDeriv ℝ k (f ∘ e.symm)) s
      (volume.restrict (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))) :=
    fun k hk ↦ by
      have : IsFiniteMeasure
          (volume.restrict (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))) :=
        isFiniteMeasure_restrict.2 (isBounded_halfBallEuc m r).measure_lt_top.ne
      have hcont : ContinuousOn (iteratedFDeriv ℝ k (f ∘ e.symm))
          (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) :=
        ContinuousOn.continuousOn_iteratedFDeriv hf_euc (halfBallEuc m r).isOpen
          (by exact_mod_cast hk)
      refine MemLp.of_bound (hcont.aestronglyMeasurable (halfBallEuc m r).isOpen.measurableSet)
        M ((ae_restrict_mem (halfBallEuc m r).isOpen.measurableSet).mono fun z hz ↦ ?_)
      rw [e.symm.norm_iteratedFDeriv_comp_right]
      exact hf_bnd k hk (e.symm z) (mem_halfBallEuc_iff.1 hz)
  exact TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn 2 hf_euc hf_mem

private lemma tangential_snd_deriv_zero_ext {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {r : ℝ} (hr_lt : r < c.R)
    {u φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hu : ContDiffOn ℝ 4 u Ω)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ : ContDiffOn ℝ 4 φ Ω)
    (hbdry : EqOn u φ (frontier Ω))
    {M_h : ℝ≥0}
    (hh_bnd : ∀ k ≤ 4, ∀ y ∈ (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ‖iteratedFDeriv ℝ k (fun w ↦ u (c.Φ w) - φ (c.Φ w)) y‖ ≤ M_h)
    {p q : Fin (m + 1)} (hp0 : p ≠ 0) (hq0 : q ≠ 0) :
    ContDiffOn ℝ 2
      (fun w ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ u (c.Φ y) - φ (c.Φ y)) z
        (EuclideanSpace.single p 1)) w (EuclideanSpace.single q 1))
      (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))) ∧
    (∀ k ≤ 2, ∀ y ∈ (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ‖iteratedFDeriv ℝ k
        (fun w ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ u (c.Φ y) - φ (c.Φ y)) z
          (EuclideanSpace.single p 1)) w (EuclideanSpace.single q 1)) y‖ ≤ M_h) ∧
    ∃ zpq_ext : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContinuousOn zpq_ext
        (closure (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))) ∧
      (∀ y ∈ (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        zpq_ext y = fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ u (c.Φ y) - φ (c.Φ y)) z
          (EuclideanSpace.single p 1)) y (EuclideanSpace.single q 1)) ∧
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, y 0 = 0 → zpq_ext y = 0) := by
  let ep : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single p 1
  let eq_ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single q 1
  let h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun w ↦ u (c.Φ w) - φ (c.Φ w)
  let wp : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun w ↦ fderiv ℝ h w ep
  let zpq : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun w ↦ fderiv ℝ wp w eq_
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := halfBallOpen m r
  have hS_open : IsOpen S := (halfBallOpen m r).isOpen
  have hS_conv : Convex ℝ S := Sb.convex_halfBallOpen
  have hS_bdd : Bornology.IsBounded S := isBounded_ball.subset inter_subset_left
  have hmaps : MapsTo c.Φ S Ω := fun y hy ↦
    (c.mem_Ω_iff y (ball_subset_ball hr_lt.le hy.1)).2 hy.2
  have hΦ4 : ContDiffOn ℝ 4 c.Φ S :=
    (c.contDiffOn_Φ.of_le (by norm_num)).mono (fun y hy ↦ ball_subset_ball hr_lt.le hy.1)
  have hh_cd : ContDiffOn ℝ 4 h S := (hu.comp hΦ4 hmaps).sub (hφ.comp hΦ4 hmaps)
  have hep_norm : ‖ep‖ = 1 := by simp [ep, PiLp.norm_single]
  have heq_norm : ‖eq_‖ = 1 := by simp [eq_, PiLp.norm_single]
  let ev_p : (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ep
  let ev_q : (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ eq_
  have hevp_norm : ‖ev_p‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
    simpa [ev_p, hep_norm] using L.le_opNorm ep
  have hevq_norm : ‖ev_q‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
    simpa [ev_q, heq_norm] using L.le_opNorm eq_
  have hwp_cd : ContDiffOn ℝ 3 wp S :=
    ev_p.contDiff.comp_contDiffOn (hh_cd.fderiv_of_isOpen (m := 3) hS_open (by norm_num))
  have hzpq_cd : ContDiffOn ℝ 2 zpq S :=
    ev_q.contDiff.comp_contDiffOn (hwp_cd.fderiv_of_isOpen (m := 2) hS_open (by norm_num))
  have hwp_bnd : ∀ k ≤ 3, ∀ y ∈ S, ‖iteratedFDeriv ℝ k wp y‖ ≤ M_h := fun k hk y hy ↦ by
    have hfd_cd : ContDiffAt ℝ k (fderiv ℝ h) y :=
      ((hh_cd.fderiv_of_isOpen (m := 3) hS_open (by norm_num)).of_le
        (by exact_mod_cast hk)).contDiffAt (hS_open.mem_nhds hy)
    calc ‖iteratedFDeriv ℝ k wp y‖
        ≤ ‖ev_p‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ h) y‖ :=
          ev_p.norm_iteratedFDeriv_comp_left hfd_cd le_rfl
      _ ≤ 1 * ‖iteratedFDeriv ℝ (k + 1) h y‖ := by
          rw [norm_iteratedFDeriv_fderiv]
          exact mul_le_mul_of_nonneg_right hevp_norm (norm_nonneg _)
      _ ≤ M_h := by rw [one_mul]; exact hh_bnd (k + 1) (by omega) y hy
  have hzpq_bnd : ∀ k ≤ 2, ∀ y ∈ S, ‖iteratedFDeriv ℝ k zpq y‖ ≤ M_h := fun k hk y hy ↦ by
    have hfd_cd : ContDiffAt ℝ k (fderiv ℝ wp) y :=
      ((hwp_cd.fderiv_of_isOpen (m := 2) hS_open (by norm_num)).of_le
        (by exact_mod_cast hk)).contDiffAt (hS_open.mem_nhds hy)
    calc ‖iteratedFDeriv ℝ k zpq y‖
        ≤ ‖ev_q‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ wp) y‖ :=
          ev_q.norm_iteratedFDeriv_comp_left hfd_cd le_rfl
      _ ≤ 1 * ‖iteratedFDeriv ℝ (k + 1) wp y‖ := by
          rw [norm_iteratedFDeriv_fderiv]
          exact mul_le_mul_of_nonneg_right hevq_norm (norm_nonneg _)
      _ ≤ M_h := by rw [one_mul]; exact hwp_bnd (k + 1) (by omega) y hy
  refine ⟨hzpq_cd, hzpq_bnd, ?_⟩
  have hwp_loc : LocalCkHolder 0 (1 / 2 : ℝ≥0) M_h
      (M_h * (Metric.diam S).toNNReal ^ ((1 : ℝ) - (1 / 2 : ℝ≥0))) wp S :=
    localCkHolder_of_contDiffOn_succ_bound hS_open hS_conv hS_bdd (by norm_num)
      (hwp_cd.of_le (by norm_num)) (fun k hk y hy ↦ hwp_bnd k (by omega) y hy)
  obtain ⟨wp_dom, hwp_dom_eq, -⟩ :=
    exists_domainCkHolder_of_localCkHolder hS_open hS_conv (by norm_num) hwp_loc
  have hzpq_loc : LocalCkHolder 0 (1 / 2 : ℝ≥0) M_h
      (M_h * (Metric.diam S).toNNReal ^ ((1 : ℝ) - (1 / 2 : ℝ≥0))) zpq S :=
    localCkHolder_of_contDiffOn_succ_bound hS_open hS_conv hS_bdd (by norm_num)
      (hzpq_cd.of_le (by norm_num)) (fun k hk y hy ↦ hzpq_bnd k (by omega) y hy)
  obtain ⟨zpq_dom, hzpq_dom_eq, -⟩ :=
    exists_domainCkHolder_of_localCkHolder hS_open hS_conv (by norm_num) hzpq_loc
  have hcl_sub : closure S ⊆ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R :=
    (closure_minimal (fun (y : EuclideanSpace ℝ (Fin (m + 1))) (hy : y ∈ S) ↦
      ball_subset_closedBall hy.1) isClosed_closedBall).trans (closedBall_subset_ball hr_lt)
  have hcl_maps : MapsTo c.Φ (closure S) (closure Ω) := fun y hy ↦ by
    have hy0 : 0 ≤ y 0 := by
      have h1 : closure S ⊆ closure {z : EuclideanSpace ℝ (Fin (m + 1)) | 0 < z 0} :=
        closure_mono (fun z hz ↦ hz.2)
      have h2 : closure {z : EuclideanSpace ℝ (Fin (m + 1)) | 0 < z 0} ⊆ {z | 0 ≤ z 0} :=
        closure_minimal (fun (z : EuclideanSpace ℝ (Fin (m + 1))) (hz : 0 < z 0) ↦ le_of_lt hz)
          (isClosed_le continuous_const (EuclideanSpace.proj 0).continuous)
      exact h2 (h1 hy)
    exact (c.mem_closure_iff (hcl_sub hy)).2 hy0
  have hh_cont_cl : ContinuousOn h (closure S) :=
    (hu_cont.sub hφ_cont).comp (c.contDiffOn_Φ.continuousOn.mono hcl_sub) hcl_maps
  have hh_zero : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, y 0 = 0 → h y = 0 :=
    fun y hy hy0 ↦ by
      have hyR : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R := ball_subset_ball hr_lt.le hy
      have hfr : c.Φ y ∈ frontier Ω := (c.mem_frontier_iff hΩ_open hyR).2 hy0
      change u (c.Φ y) - φ (c.Φ y) = 0
      rw [hbdry hfr, sub_self]
  have hwp_ext_eq : ∀ y ∈ S, wp_dom.toAmbientFun y = fderiv ℝ h y ep := fun y hy ↦ by
    rw [wp_dom.toAmbientFun_of_mem (subset_closure hy), DomainCkHolderSpace.toFun_eq_coe,
      hwp_dom_eq y hy]
  have hwp_zero : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, y 0 = 0 →
      wp_dom.toAmbientFun y = 0 := fun y hy hy0 ↦
    tangential_deriv_zero_on_flat_boundary hp0 hh_cont_cl (hh_cd.of_le (by norm_num))
      hh_zero wp_dom.continuousOn_closure hwp_ext_eq hy hy0
  have hwp_cd1 : ContDiffOn ℝ 1 wp_dom.toAmbientFun S :=
    (hwp_cd.of_le (by norm_num)).congr fun y hy ↦ hwp_ext_eq y hy
  have hzpq_ext_eq : ∀ y ∈ S, zpq_dom.toAmbientFun y = fderiv ℝ wp_dom.toAmbientFun y eq_ :=
    fun y hy ↦ by
      rw [zpq_dom.toAmbientFun_of_mem (subset_closure hy), DomainCkHolderSpace.toFun_eq_coe,
        hzpq_dom_eq y hy]
      have hev : wp_dom.toAmbientFun =ᶠ[𝓝 y] wp :=
        eventually_of_mem (hS_open.mem_nhds hy) fun w hw ↦ hwp_ext_eq w hw
      rw [hev.fderiv_eq]
  have hzpq_zero : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, y 0 = 0 →
      zpq_dom.toAmbientFun y = 0 := fun y hy hy0 ↦
    tangential_deriv_zero_on_flat_boundary hq0 wp_dom.continuousOn_closure hwp_cd1
      hwp_zero zpq_dom.continuousOn_closure hzpq_ext_eq hy hy0
  refine ⟨zpq_dom.toAmbientFun, zpq_dom.continuousOn_closure, fun y hy ↦ ?_, hzpq_zero⟩
  rw [zpq_dom.toAmbientFun_of_mem (subset_closure hy), DomainCkHolderSpace.toFun_eq_coe,
    hzpq_dom_eq y hy]

private lemma mem_w1p0_mul_euc {m : ℕ} {r : ℝ}
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    {M : ℝ≥0} {zpq zpq_ext : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hzpq_cd : ContDiffOn ℝ 2 zpq (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hzpq_bnd : ∀ k ≤ 2, ∀ y ∈ (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ‖iteratedFDeriv ℝ k zpq y‖ ≤ M)
    (hzpq_cont : ContinuousOn zpq_ext
      (closure (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (hzpq_eq : ∀ y ∈ (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      zpq_ext y = zpq y)
    (hzpq_zero : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, y 0 = 0 → zpq_ext y = 0)
    {ζ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cpt : HasCompactSupport ζ)
    (hζ_sub : tsupport ζ ⊆ (ballEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))) :
    ∃ (zW : Wkp (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))
        (halfBallEuc m r) s 2)
      (v0 : W1p0 (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))
        (halfBallEuc m r) s),
      (Wkp.value 2 zW : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ) =ᵐ[
        volume.restrict (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))]
        (fun z ↦ zpq ((eucSplitEquiv m).symm z)) ∧
      (W1p.value (v0 : W1p volume (halfBallEuc m r) s) :
          WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ) =ᵐ[
        volume.restrict (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))]
        (fun z ↦ ζ z * Wkp.value 2 zW z) := by
  let e := eucSplitEquiv m
  obtain ⟨zW, hzW_ae⟩ := mem_wkp_of_contDiffOn_bound_euc (s := s) hzpq_cd hzpq_bnd
  obtain ⟨w, hw_ae⟩ :=
    TauCeti.Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hζ_cd hζ_cpt zW
  let G : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ := fun z ↦ ζ z * zpq_ext (e.symm z)
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := halfBallOpen m r
  have hS_open : IsOpen S := (halfBallOpen m r).isOpen
  have hG_cont : ContinuousOn G
      (closure (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))) := by
    refine hζ_cd.continuous.continuousOn.mul (hzpq_cont.comp
      e.symm.continuous.continuousOn fun z hz ↦ ?_)
    have hcl : closure (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) =
        e '' closure S := (e.toHomeomorph.image_closure S).symm
    rw [hcl] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    simpa [e.symm_apply_apply] using hy
  have hG_fr : ∀ z ∈ frontier (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))),
      G z = 0 := fun z hz ↦ by
    obtain ⟨y, hy_fr, rfl⟩ := frontier_halfBallEuc_subset m r hz
    by_cases hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r
    · have hy_cl : y ∈ closure S := hy_fr.1
      have hy_ge : 0 ≤ y 0 := by
        have h1 : closure S ⊆ closure {z : EuclideanSpace ℝ (Fin (m + 1)) | 0 < z 0} :=
          closure_mono (fun z hz ↦ hz.2)
        have h2 : closure {z : EuclideanSpace ℝ (Fin (m + 1)) | 0 < z 0} ⊆ {z | 0 ≤ z 0} :=
          closure_minimal (fun (z : EuclideanSpace ℝ (Fin (m + 1))) (hz : 0 < z 0) ↦ le_of_lt hz)
            (isClosed_le continuous_const (EuclideanSpace.proj 0).continuous)
        exact h2 (h1 hy_cl)
      have hy_not_S : y ∉ S := fun hmem ↦ hy_fr.2 (hS_open.interior_eq.symm ▸ hmem)
      have hy_le : y 0 ≤ 0 := by
        by_contra hpos
        exact hy_not_S ⟨hy_ball, not_le.1 hpos⟩
      dsimp only [G]
      rw [e.symm_apply_apply, hzpq_zero y hy_ball (le_antisymm hy_le hy_ge), mul_zero]
    · have hnot_ts : e y ∉ tsupport ζ := fun hmem ↦ by
        have hb := hζ_sub hmem
        rw [mem_ballEuc_iff, e.symm_apply_apply] at hb
        exact hy_ball hb
      dsimp only [G]
      rw [image_eq_zero_of_notMem_tsupport hnot_ts, zero_mul]
  have hw_G : (W1p.value (TauCeti.Wkp.firstOrder 1 w) :
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ) =ᵐ[
      volume.restrict (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))] G := by
    rw [TauCeti.Wkp.value_firstOrder]
    filter_upwards [hw_ae, hzW_ae, ae_restrict_mem (halfBallEuc m r).isOpen.measurableSet] with
      z h1 h2 hz
    dsimp only [G]
    rw [h1, h2, hzpq_eq (e.symm z) (mem_halfBallEuc_iff.1 hz)]
  have hw0_mem : TauCeti.Wkp.firstOrder 1 w ∈ w1p0Submodule volume (halfBallEuc m r) s :=
    TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure hs_top (isBounded_halfBallEuc m r)
      hG_cont hG_fr hw_G
  exact ⟨zW, ⟨TauCeti.Wkp.firstOrder 1 w, hw0_mem⟩, hzW_ae, by
    rw [TauCeti.Wkp.value_firstOrder]; exact hw_ae⟩

/-- Vanishing-boundary membership in `W^{1,s}_0(halfBallEuc m r)` for `ζ * ∂_q ∂_p ((u - φ) ∘ c.Φ)`
(`p ≠ 0, q ≠ 0`) when `u = φ` on `frontier Ω` and `(u - φ) ∘ c.Φ` has bounded derivatives through
order `4` on `halfBallOpen m r`. -/
theorem exists_w1p0_tangential_snd_deriv_euc {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < c.R)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    {u φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hu : ContDiffOn ℝ 4 u Ω)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ : ContDiffOn ℝ 4 φ Ω)
    (hbdry : EqOn u φ (frontier Ω))
    {M_h : ℝ≥0}
    (hh_bnd : ∀ k ≤ 4, ∀ y ∈ (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ‖iteratedFDeriv ℝ k (fun w ↦ u (c.Φ w) - φ (c.Φ w)) y‖ ≤ M_h)
    {ζ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cpt : HasCompactSupport ζ)
    (hζ_sub : tsupport ζ ⊆ (ballEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))))
    {p q : Fin (m + 1)} (hp0 : p ≠ 0) (hq0 : q ≠ 0) :
    ∃ (zW : Wkp (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))
        (halfBallEuc m r) s 2)
      (v0 : W1p0 (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))
        (halfBallEuc m r) s),
      (Wkp.value 2 zW : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ) =ᵐ[
        volume.restrict (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))]
        (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ u (c.Φ y) - φ (c.Φ y)) w
          (EuclideanSpace.single p 1)) ((eucSplitEquiv m).symm z) (EuclideanSpace.single q 1)) ∧
      (W1p.value (v0 : W1p volume (halfBallEuc m r) s) :
          WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ) =ᵐ[
        volume.restrict (halfBallEuc m r : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))))]
        (fun z ↦ ζ z * Wkp.value 2 zW z) := by
  have _ := hr_pos
  obtain ⟨hzpq_cd, hzpq_bnd, zpq_ext, hzpq_cont, hzpq_eq, hzpq_zero⟩ :=
    tangential_snd_deriv_zero_ext hΩ_open c hr_lt hu_cont hu hφ_cont hφ hbdry hh_bnd hp0 hq0
  exact mem_w1p0_mul_euc hs_top hzpq_cd hzpq_bnd hzpq_cont hzpq_eq hzpq_zero hζ_cd hζ_cpt hζ_sub

end VanishingTangential

end TauCeti.PDE

end
