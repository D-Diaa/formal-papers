module

public import PaperLib.Analysis.Approximation.KolmogorovWidth
public import PaperLib.NumericalAnalysis.OptimalRecovery.ChebyshevRecovery
public import PaperLib.NumericalAnalysis.OptimalRecovery.SubspaceAngle

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Parametrized-Background Data-Weak Recovery, Cylinder Optimality, and Optimal Affine Recovery

Basis-free linear and affine Parametrized-Background Data-Weak (PBDW) recovery operators in
arbitrary real inner product and Hilbert spaces (without any finite-dimensionality assumption on
the ambient space `V`), cylinder Chebyshev-center and minimax optimality, the observation-lifting
characterization of affine PBDW maps, and unconditional existence of optimal affine recovery maps
over bounded model classes:

1. **Basis-free linear PBDW (`OptimalRecovery.pbdwReducedState`, `OptimalRecovery.linearPBDW`)**:
   the reduced-space least-squares estimator $v_{U, W}^*(w) = N_{U, W}^{-1} P_{U \mid W} w$ and
   linear PBDW operator $A_{U, W}(w) = w + v_{U, W}^*(w) - P_W v_{U, W}^*(w)$, with bridge to
   `Submodule.pbdwState`, observation consistency $P_W(A_{U, W}(w)) = w$, unique slice-distance
   variational characterization over $w + W^\perp$, exact reproduction and range identification on
   $U \sqcup (U^\perp \sqcap W)$, operator-norm bound and equality $\|A_{U, W}\| = \mu(U, W)$, and
   sharp BCDDPW reconstruction error bounds.
2. **Approximation cylinders and minimax optimality (`OptimalRecovery.cylinderSet`)**:
   boundedness and central symmetry of every cylinder slice $\mathcal{K}_w(U, \varepsilon)$ around
   $A_{U, W}(w)$, identification $\mathrm{cen}(\mathcal{K}_w(U, \varepsilon)) = A_{U, W}(w)$, and
   global minimax optimality $E_{\mathrm{wc}}(A_{U, W}, \mathcal{K}(U, \varepsilon)) =
   E_{\mathrm{wc}}^*(\mathcal{K}(U, \varepsilon), W)$ (equal to $\mu(U, W)\varepsilon$ when
   $W \neq \top$).
3. **Affine PBDW, observation-lifting bijection, and optimal affine recovery
   (`OptimalRecovery.affinePBDW`, `OptimalRecovery.optimalAffineError`)**:
   affine PBDW maps $A_{\bar{u}, U, W}$, unique slice-distance minimization to $\bar{u} + U$,
   equivalence between observation-consistent affine maps on finite-dimensional $W$ and affine PBDW
   maps with $\dim U \le \dim W$, comparison with `OptimalRecovery.optimalWorstCaseError` and
   `Metric.kolmogorovWidth`, and unconditional existence of an observation-consistent optimal
   affine recovery map via weak compactness in a Hilbert parameter space.

## Main declarations

- `OptimalRecovery.pbdwReducedState`, `OptimalRecovery.linearPBDW`,
  `OptimalRecovery.linearPBDW_bot`, `OptimalRecovery.coe_pbdwReducedState_eq_pbdwPredictor`,
  `OptimalRecovery.linearPBDW_eq_pbdwState`, `OptimalRecovery.starProjection_linearPBDW_apply`,
  `OptimalRecovery.orthogonalProjectionOnto_linearPBDW_apply`,
  `OptimalRecovery.mem_vadd_orthogonal_and_forall_infDist_le_iff_eq_linearPBDW`,
  `OptimalRecovery.linearPBDW_orthogonalProjectionOnto_of_mem_sup`,
  `OptimalRecovery.range_linearPBDW`, `OptimalRecovery.norm_linearPBDW_le`,
  `OptimalRecovery.norm_linearPBDW_eq`,
  `OptimalRecovery.norm_sub_linearPBDW_orthogonalProjectionOnto_le_infDist_sup`,
  `OptimalRecovery.norm_sub_linearPBDW_orthogonalProjectionOnto_le_infDist`.
- `OptimalRecovery.cylinderSet`, `OptimalRecovery.observationSlice_cylinderSet_nonempty_iff`,
  `OptimalRecovery.isBounded_observationSlice_cylinderSet`,
  `OptimalRecovery.two_smul_linearPBDW_sub_mem_observationSlice_cylinderSet`,
  `OptimalRecovery.chebyshevCenter_observationSlice_cylinderSet`,
  `OptimalRecovery.worstCaseError_linearPBDW_cylinderSet_eq`,
  `OptimalRecovery.worstCaseError_linearPBDW_cylinderSet_eq_invInfSup_mul`.
- `OptimalRecovery.affinePBDW`, `OptimalRecovery.orthogonalProjectionOnto_affinePBDW_apply`,
  `OptimalRecovery.mem_vadd_orthogonal_and_forall_infDist_vadd_le_iff_eq_affinePBDW`,
  `OptimalRecovery.norm_sub_affinePBDW_orthogonalProjectionOnto_le_infDist_sup`,
  `OptimalRecovery.norm_sub_affinePBDW_orthogonalProjectionOnto_le_infDist`,
  `OptimalRecovery.forall_orthogonalProjectionOnto_eq_iff_exists_affineMap_orthogonal`,
  `OptimalRecovery.forall_orthogonalProjectionOnto_eq_iff_exists_affinePBDW`.
- `OptimalRecovery.optimalAffineError`, `OptimalRecovery.bddAbove_worstCaseError_of_affineMap`,
  `OptimalRecovery.optimalWorstCaseError_le_optimalAffineError`,
  `OptimalRecovery.kolmogorovWidth_le_worstCaseError_affineMap`,
  `OptimalRecovery.kolmogorovWidth_le_optimalAffineError`,
  `OptimalRecovery.exists_optimalAffineRecovery`.
-/

open scoped InnerProductSpace RealInnerProductSpace Pointwise BigOperators

namespace OptimalRecovery

/-! ### 1. Basis-Free Linear PBDW Operator -/

section LinearPBDW

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section FixedSubspaces

variable (U W : Submodule ℝ V) [U.HasOrthogonalProjection] [W.HasOrthogonalProjection]
  [Module.Finite ℝ U]

/-- The basis-free PBDW reduced-space estimator $v_{U, W}^* = N_{U, W}^{-1} \circ P_{U \mid W} :
W \toL[\mathbb{R}] U$ associated with a finite-dimensional reduced model subspace $U \le V$ and an
observation subspace $W \le V$ satisfying $U \sqcap W^\perp = \perp$. -/
@[expose] public noncomputable def pbdwReducedState (hUW : U ⊓ Wᗮ = ⊥) : W →L[ℝ] U :=
  (U.normalProjEquiv W hUW).symm.toContinuousLinearMap.comp (U.restrictProj W)

/-- Definitional unfolding of `OptimalRecovery.pbdwReducedState`. -/
public theorem pbdwReducedState_def (hUW : U ⊓ Wᗮ = ⊥) :
    pbdwReducedState U W hUW =
      (U.normalProjEquiv W hUW).symm.toContinuousLinearMap.comp (U.restrictProj W) := rfl

/-- Pointwise formula for `OptimalRecovery.pbdwReducedState`. -/
@[grind =] public theorem pbdwReducedState_apply (hUW : U ⊓ Wᗮ = ⊥) (w : W) :
    pbdwReducedState U W hUW w = (U.normalProjEquiv W hUW).symm (U.restrictProj W w) := rfl

@[simp] public theorem normalProjOp_pbdwReducedState_apply (hUW : U ⊓ Wᗮ = ⊥) (w : W) :
    U.normalProjOp W (pbdwReducedState U W hUW w) = U.restrictProj W w :=
  U.normalProjOp_normalProjEquiv_symm_apply W hUW (U.restrictProj W w)

/-- The observation residual $(w : V) - P_W(v_{U, W}^*(w))$ belongs to $U^\perp \sqcap W$. -/
public theorem sub_starProjection_pbdwReducedState_mem (hUW : U ⊓ Wᗮ = ⊥) (w : W) :
    (w : V) - W.starProjection (pbdwReducedState U W hUW w : V) ∈ Uᗮ ⊓ W := by
  refine ⟨(U.starProjection_apply_eq_zero_iff).mp ?_, W.sub_mem w.2 (W.starProjection_apply_mem _)⟩
  have hnorm : U.starProjection (W.starProjection (pbdwReducedState U W hUW w : V)) =
      U.starProjection (w : V) := by
    simpa only [Submodule.coe_normalProjOp_apply, Submodule.coe_restrictProj_apply] using
      congrArg (Subtype.val : U → V) (normalProjOp_pbdwReducedState_apply U W hUW w)
  rw [map_sub, hnorm, sub_self]

private lemma inner_sub_starProjection_pbdwReducedState_left (hUW : U ⊓ Wᗮ = ⊥) (w : W)
    {u : V} (hu : u ∈ U) :
    ⟪(w : V) - W.starProjection (pbdwReducedState U W hUW w : V),
      W.starProjection u⟫_ℝ = 0 := by
  have hmem := sub_starProjection_pbdwReducedState_mem U W hUW w
  rw [← W.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.mpr hmem.2]
  exact U.inner_left_of_mem_orthogonal hu hmem.1

/-- The basis-free linear PBDW recovery operator $A_{U, W} : W \toL[\mathbb{R}] V$ defined by
$A_{U, W}(w) = w + v_{U, W}^*(w) - P_W(v_{U, W}^*(w))$. -/
@[expose] public noncomputable def linearPBDW (hUW : U ⊓ Wᗮ = ⊥) : W →L[ℝ] V :=
  W.subtypeL + (U.subtypeL - W.starProjection.comp U.subtypeL).comp (pbdwReducedState U W hUW)

/-- Definitional unfolding of `OptimalRecovery.linearPBDW`. -/
public theorem linearPBDW_def (hUW : U ⊓ Wᗮ = ⊥) :
    linearPBDW U W hUW =
      W.subtypeL +
        (U.subtypeL - W.starProjection.comp U.subtypeL).comp (pbdwReducedState U W hUW) := rfl

/-- Pointwise formula for `OptimalRecovery.linearPBDW`. -/
@[grind =] public theorem linearPBDW_apply (hUW : U ⊓ Wᗮ = ⊥) (w : W) :
    linearPBDW U W hUW w =
      (w : V) + (pbdwReducedState U W hUW w : V) -
        W.starProjection (pbdwReducedState U W hUW w : V) := by
  rw [linearPBDW_def]
  simp only [add_apply, ContinuousLinearMap.comp_apply, sub_apply, Submodule.coe_subtypeL]; abel

/-- Basis invariance and bridge to `Submodule.pbdwPredictor`: for any finite basis `bU` of `U`,
`pbdwReducedState U W hUW w` coincides in `V` with `W.pbdwPredictor (fun i ↦ (bU i : V)) w`. -/
public theorem coe_pbdwReducedState_eq_pbdwPredictor {ν : Type*} [Fintype ν] [DecidableEq ν]
    (hUW : U ⊓ Wᗮ = ⊥) (bU : Module.Basis ν ℝ U) (w : W) :
    (pbdwReducedState U W hUW w : V) = W.pbdwPredictor (fun i ↦ (bU i : V)) (w : V) := by
  set ρ : ν → V := fun i ↦ (bU i : V)
  have hspan : Submodule.span ℝ (Set.range ρ) = U := by
    have hmap : (Submodule.span ℝ (Set.range bU)).map U.subtype = U := by
      rw [bU.span_eq, Submodule.map_top, U.range_subtype]
    rwa [Submodule.map_span, ← Set.range_comp] at hmap
  have hli : LinearIndependent ℝ ρ := bU.linearIndependent.map' U.subtype U.ker_subtype
  have hG : IsUnit (W.projectedGramMatrix ρ) :=
    (W.posDef_projectedGramMatrix_of_disjoint_orthogonal hli
      (by rw [hspan, disjoint_iff]; exact hUW)).isUnit
  set vStar : V := (pbdwReducedState U W hUW w : V)
  set vPred : V := W.pbdwPredictor ρ (w : V)
  have hdiff_mem : vStar - vPred ∈ U :=
    U.sub_mem (pbdwReducedState U W hUW w).2 (hspan ▸ W.pbdwPredictor_mem ρ (w : V))
  have hnorm_eq :
      ⟪W.starProjection vStar, W.starProjection (vStar - vPred)⟫_ℝ =
        ⟪W.starProjection vPred, W.starProjection (vStar - vPred)⟫_ℝ := by
    have h1 := inner_sub_starProjection_pbdwReducedState_left U W hUW w hdiff_mem
    rw [inner_sub_left, sub_eq_zero] at h1
    have h2 := W.inner_starProjection_pbdwPredictor hG (w : V) (hspan.symm ▸ hdiff_mem)
    rw [W.starProjection_eq_self_iff.mpr w.2] at h2
    exact h1.symm.trans h2.symm
  have hproj_zero : W.starProjection (vStar - vPred) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [map_sub] at hnorm_eq ⊢; rw [inner_sub_left, hnorm_eq, sub_self]
  have hmem_bot : vStar - vPred ∈ U ⊓ Wᗮ :=
    ⟨hdiff_mem, (W.starProjection_apply_eq_zero_iff).mp hproj_zero⟩
  rw [hUW, Submodule.mem_bot] at hmem_bot
  exact sub_eq_zero.mp hmem_bot

/-- Basis invariance and bridge to `Submodule.pbdwState`: for any finite basis `bU` of `U`,
`linearPBDW U W hUW w` coincides with `W.pbdwState (fun i ↦ (bU i : V)) (w : V)`. -/
theorem linearPBDW_eq_pbdwState {ν : Type*} [Fintype ν] [DecidableEq ν]
    (hUW : U ⊓ Wᗮ = ⊥) (bU : Module.Basis ν ℝ U) (w : W) :
    linearPBDW U W hUW w = W.pbdwState (fun i ↦ (bU i : V)) (w : V) := by
  rw [W.pbdwState_def, W.pbdwOptCorrector_def, W.pbdwCorrector_def, linearPBDW_apply,
    coe_pbdwReducedState_eq_pbdwPredictor U W hUW bU w, W.starProjection_eq_self_iff.mpr w.2]
  abel

@[simp, grind =] theorem starProjection_linearPBDW_apply (hUW : U ⊓ Wᗮ = ⊥) (w : W) :
    W.starProjection (linearPBDW U W hUW w) = (w : V) := by
  rw [linearPBDW_apply, map_sub, map_add, W.starProjection_eq_self_iff.mpr w.2,
    W.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem _), add_sub_cancel_right]

@[simp, grind =] theorem orthogonalProjectionOnto_linearPBDW_apply (hUW : U ⊓ Wᗮ = ⊥) (w : W) :
    W.orthogonalProjectionOnto (linearPBDW U W hUW w) = w :=
  Subtype.ext (starProjection_linearPBDW_apply U W hUW w)

/-- Every linear PBDW reconstruction `linearPBDW U W hUW w` lies in the observation slice
`(w : V) +ᵥ (Wᗮ : Set V)`. -/
theorem linearPBDW_mem_vadd_orthogonal (hUW : U ⊓ Wᗮ = ⊥) (w : W) :
    linearPBDW U W hUW w ∈ (w : V) +ᵥ (Wᗮ : Set V) := by
  rw [Set.mem_vadd_set]
  refine ⟨Wᗮ.starProjection (pbdwReducedState U W hUW w : V), Wᗮ.starProjection_apply_mem _, ?_⟩
  rw [W.starProjection_orthogonal_val, vadd_eq_add, linearPBDW_apply]; abel

private lemma mem_vadd_orthogonal_iff_starProjection_eq {W' : Submodule ℝ V}
    [W'.HasOrthogonalProjection] (w : W') (u : V) :
    u ∈ (w : V) +ᵥ (W'ᗮ : Set V) ↔ W'.starProjection u = (w : V) := by
  simpa [observationSlice_def] using mem_observationSlice_iff W' Set.univ w u

private lemma norm_sub_sq_eq_of_mem_vadd_orthogonal (hUW : U ⊓ Wᗮ = ⊥) {w : W} {u v : V}
    (hu : u ∈ (w : V) +ᵥ (Wᗮ : Set V)) (hv : v ∈ U) :
    ‖u - v‖ ^ 2 =
      ‖(w : V) - W.starProjection (pbdwReducedState U W hUW w : V)‖ ^ 2 +
        ‖W.starProjection (v - (pbdwReducedState U W hUW w : V))‖ ^ 2 +
        ‖Wᗮ.starProjection (u - v)‖ ^ 2 := by
  have huW : W.starProjection u = (w : V) := (mem_vadd_orthogonal_iff_starProjection_eq w u).mp hu
  have hpy := Submodule.norm_sq_eq_add_norm_sq_starProjection (u - v) W
  set vStar : V := (pbdwReducedState U W hUW w : V)
  have hsplit : W.starProjection (u - v) =
      ((w : V) - W.starProjection vStar) - W.starProjection (v - vStar) := by
    rw [map_sub, map_sub, huW]; abel
  have horth := inner_sub_starProjection_pbdwReducedState_left U W hUW w
    (U.sub_mem hv (pbdwReducedState U W hUW w).2)
  have hW_sq : ‖W.starProjection (u - v)‖ ^ 2 =
      ‖(w : V) - W.starProjection vStar‖ ^ 2 + ‖W.starProjection (v - vStar)‖ ^ 2 := by
    rw [hsplit, norm_sub_sq_real, horth, mul_zero, sub_zero]
  linarith

private lemma infDist_linearPBDW_eq (hUW : U ⊓ Wᗮ = ⊥) (w : W) :
    Metric.infDist (linearPBDW U W hUW w) (U : Set V) =
      ‖(w : V) - W.starProjection (pbdwReducedState U W hUW w : V)‖ := by
  have hmem := sub_starProjection_pbdwReducedState_mem U W hUW w
  have hproj : U.starProjection (linearPBDW U W hUW w) = (pbdwReducedState U W hUW w : V) :=
    U.eq_starProjection_of_mem_orthogonal' (u := linearPBDW U W hUW w)
      (pbdwReducedState U W hUW w).2 hmem.1 (by rw [linearPBDW_apply]; abel)
  rw [Metric.infDist_eq_norm_sub_starProjection U, hproj]; congr 1; rw [linearPBDW_apply]; abel

/-- **Unique slice-distance variational characterization of `OptimalRecovery.linearPBDW`**: an
element $u \in V$ belongs to $w + W^\perp$ and minimizes $\mathrm{dist}(\cdot, U)$ over
$w + W^\perp$ if and only if $u = A_{U, W}(w)$. -/
theorem mem_vadd_orthogonal_and_forall_infDist_le_iff_eq_linearPBDW
    (hUW : U ⊓ Wᗮ = ⊥) (w : W) (u : V) :
    (u ∈ (w : V) +ᵥ (Wᗮ : Set V) ∧
        ∀ u' ∈ (w : V) +ᵥ (Wᗮ : Set V),
          Metric.infDist u (U : Set V) ≤ Metric.infDist u' (U : Set V)) ↔
      u = linearPBDW U W hUW w := by
  set uStar : V := linearPBDW U W hUW w
  set vStar : V := (pbdwReducedState U W hUW w : V)
  have hle_all : ∀ u' ∈ (w : V) +ᵥ (Wᗮ : Set V),
      Metric.infDist uStar (U : Set V) ≤ Metric.infDist u' (U : Set V) := fun u' hu' ↦ by
    have hpy := norm_sub_sq_eq_of_mem_vadd_orthogonal U W hUW hu' (U.starProjection_apply_mem u')
    rw [← Metric.infDist_eq_norm_sub_starProjection U u', ← infDist_linearPBDW_eq U W hUW w] at hpy
    refine (sq_le_sq₀ Metric.infDist_nonneg Metric.infDist_nonneg).mp ?_
    nlinarith [sq_nonneg ‖W.starProjection (U.starProjection u' - vStar)‖,
      sq_nonneg ‖Wᗮ.starProjection (u' - U.starProjection u')‖]
  refine ⟨fun ⟨hu, hmin⟩ ↦ ?_, fun h ↦ h ▸ ⟨linearPBDW_mem_vadd_orthogonal U W hUW w, hle_all⟩⟩
  have heq : Metric.infDist u (U : Set V) = Metric.infDist uStar (U : Set V) :=
    le_antisymm (hmin uStar (linearPBDW_mem_vadd_orthogonal U W hUW w)) (hle_all u hu)
  set v : V := U.starProjection u
  have hpy := norm_sub_sq_eq_of_mem_vadd_orthogonal U W hUW hu (U.starProjection_apply_mem u)
  rw [← Metric.infDist_eq_norm_sub_starProjection U u, heq, infDist_linearPBDW_eq U W hUW w] at hpy
  have h1 : W.starProjection (v - vStar) = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
    le_antisymm (by nlinarith [sq_nonneg ‖Wᗮ.starProjection (u - v)‖]) (sq_nonneg _)
  have h2 : Wᗮ.starProjection (u - v) = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
    le_antisymm (by nlinarith [sq_nonneg ‖W.starProjection (v - vStar)‖]) (sq_nonneg _)
  have hv_mem : v - vStar ∈ U ⊓ Wᗮ :=
    ⟨U.sub_mem (U.starProjection_apply_mem u) (pbdwReducedState U W hUW w).2,
      (W.starProjection_apply_eq_zero_iff).mp h1⟩
  rw [hUW, Submodule.mem_bot] at hv_mem
  have hv_eq : v = vStar := sub_eq_zero.mp hv_mem
  have huW : W.starProjection u = (w : V) := (mem_vadd_orthogonal_iff_starProjection_eq w u).mp hu
  have huWp : Wᗮ.starProjection u = Wᗮ.starProjection vStar := by
    rw [map_sub, hv_eq, sub_eq_zero] at h2; exact h2
  calc
    u = W.starProjection u + Wᗮ.starProjection u := by
      rw [W.starProjection_orthogonal_val, add_sub_cancel]
    _ = (w : V) + Wᗮ.starProjection vStar := by rw [huW, huWp]
    _ = uStar := by
      rw [W.starProjection_orthogonal_val]; dsimp only [uStar, vStar]; rw [linearPBDW_apply]; abel

/-- Every linear PBDW reconstruction belongs to $U \sqcup (U^\perp \sqcap W)$. -/
theorem linearPBDW_mem_sup_inf_orthogonal (hUW : U ⊓ Wᗮ = ⊥) (w : W) :
    linearPBDW U W hUW w ∈ U ⊔ (Uᗮ ⊓ W) := by
  rw [show linearPBDW U W hUW w = (pbdwReducedState U W hUW w : V) +
    ((w : V) - W.starProjection (pbdwReducedState U W hUW w : V)) by rw [linearPBDW_apply]; abel]
  exact Submodule.add_mem_sup (pbdwReducedState U W hUW w).2
    (sub_starProjection_pbdwReducedState_mem U W hUW w)

/-- Exact reproduction on $U \sqcup (U^\perp \sqcap W)$: for every
$u \in U \sqcup (U^\perp \sqcap W)$, `linearPBDW U W hUW (W.orthogonalProjectionOnto u) = u`. -/
theorem linearPBDW_orthogonalProjectionOnto_of_mem_sup (hUW : U ⊓ Wᗮ = ⊥) {u : V}
    (hu : u ∈ U ⊔ (Uᗮ ⊓ W)) :
    linearPBDW U W hUW (W.orthogonalProjectionOnto u) = u := by
  rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, z, ⟨hzU, hzW⟩, rfl⟩
  rw [map_add, map_add]
  have h1 : linearPBDW U W hUW (W.orthogonalProjectionOnto u₁) = u₁ := by
    have hrest : U.restrictProj W (W.orthogonalProjectionOnto u₁) = U.normalProjOp W ⟨u₁, hu₁⟩ :=
      Subtype.ext (by simp)
    have hred : pbdwReducedState U W hUW (W.orthogonalProjectionOnto u₁) = ⟨u₁, hu₁⟩ := by
      rw [pbdwReducedState_apply, hrest, U.normalProjEquiv_symm_normalProjOp_apply W hUW]
    rw [linearPBDW_apply, hred, W.coe_orthogonalProjectionOnto_apply]; abel
  have h2 : linearPBDW U W hUW (W.orthogonalProjectionOnto z) = z := by
    have hrest : U.restrictProj W (W.orthogonalProjectionOnto z) = 0 := by
      ext; simp [W.starProjection_eq_self_iff.mpr hzW, U.starProjection_apply_eq_zero_iff.mpr hzU]
    have hred : pbdwReducedState U W hUW (W.orthogonalProjectionOnto z) = 0 := by
      rw [pbdwReducedState_apply, hrest, map_zero]
    rw [linearPBDW_apply, hred, Submodule.coe_zero, map_zero, add_zero, sub_zero,
      W.coe_orthogonalProjectionOnto_apply, W.starProjection_eq_self_iff.mpr hzW]
  rw [h1, h2]

/-- Exact range identification: the range of `linearPBDW U W hUW` equals
$U \sqcup (U^\perp \sqcap W)$. -/
theorem range_linearPBDW (hUW : U ⊓ Wᗮ = ⊥) :
    LinearMap.range (linearPBDW U W hUW).toLinearMap = U ⊔ (Uᗮ ⊓ W) :=
  le_antisymm (by rintro _ ⟨w, rfl⟩; exact linearPBDW_mem_sup_inf_orthogonal U W hUW w)
    fun u hu ↦
      ⟨W.orthogonalProjectionOnto u, linearPBDW_orthogonalProjectionOnto_of_mem_sup U W hUW hu⟩

/-- Pointwise stability estimate `‖linearPBDW U W hUW w‖ ≤ U.invInfSup W * ‖w‖` for all `w : W`. -/
theorem norm_linearPBDW_apply_le (hUW : U ⊓ Wᗮ = ⊥) (w : W) :
    ‖linearPBDW U W hUW w‖ ≤ U.invInfSup W * ‖w‖ := by
  set vStar : V := (pbdwReducedState U W hUW w : V)
  set d : V := (w : V) - W.starProjection vStar
  have hd_mem : d ∈ Uᗮ ⊓ W := sub_starProjection_pbdwReducedState_mem U W hUW w
  have horth_vd : ⟪vStar, d⟫_ℝ = 0 :=
    U.inner_right_of_mem_orthogonal (pbdwReducedState U W hUW w).2 hd_mem.1
  have horth_Pvd : ⟪W.starProjection vStar, d⟫_ℝ = 0 := by
    rw [W.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.mpr hd_mem.2]
    exact horth_vd
  have hnorm_A : ‖linearPBDW U W hUW w‖ ^ 2 = ‖vStar‖ ^ 2 + ‖d‖ ^ 2 := by
    rw [show linearPBDW U W hUW w = vStar + d by dsimp only [vStar, d]; rw [linearPBDW_apply]; abel,
      norm_add_sq_real, horth_vd, mul_zero, add_zero]
  have hnorm_w : ‖(w : V)‖ ^ 2 = ‖W.starProjection vStar‖ ^ 2 + ‖d‖ ^ 2 := by
    rw [show (w : V) = W.starProjection vStar + d by dsimp only [d]; abel,
      norm_add_sq_real, horth_Pvd, mul_zero, add_zero]
  have hμ_ge : 1 ≤ U.invInfSup W :=
    U.one_le_invInfSup ((U.infSupCos_pos_iff_inf_orthogonal_eq_bot W).mpr hUW)
  have hμ_sq : 1 ≤ U.invInfSup W ^ 2 := by nlinarith
  have hv_le : ‖vStar‖ ^ 2 ≤ U.invInfSup W ^ 2 * ‖W.starProjection vStar‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (U.norm_le_invInfSup_mul_norm_starProjection hUW (pbdwReducedState U W hUW w).2) 2
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, ← Submodule.norm_coe, hnorm_A, hnorm_w]; nlinarith [sq_nonneg ‖d‖]

/-- Operator-norm stability bound `‖linearPBDW U W hUW‖ ≤ U.invInfSup W`. -/
theorem norm_linearPBDW_le (hUW : U ⊓ Wᗮ = ⊥) :
    ‖linearPBDW U W hUW‖ ≤ U.invInfSup W :=
  (linearPBDW U W hUW).opNorm_le_bound
    (zero_le_one.trans (U.one_le_invInfSup ((U.infSupCos_pos_iff_inf_orthogonal_eq_bot W).mpr hUW)))
    (norm_linearPBDW_apply_le U W hUW)

/-- Exact operator norm of `OptimalRecovery.linearPBDW` on any nontrivial observation subspace
`W ≠ ⊥`: `‖linearPBDW U W hUW‖ = U.invInfSup W`. -/
theorem norm_linearPBDW_eq (hUW : U ⊓ Wᗮ = ⊥) (hW : W ≠ ⊥) :
    ‖linearPBDW U W hUW‖ = U.invInfSup W := by
  refine le_antisymm (norm_linearPBDW_le U W hUW) ?_
  by_cases hU : U = ⊥
  · conv_lhs => rw [hU, Submodule.invInfSup_bot]
    obtain ⟨w₀, hw₀, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have hv0 : (pbdwReducedState U W hUW ⟨w₀, hw₀⟩ : V) = 0 :=
      (Submodule.mem_bot ℝ).mp (hU ▸ (pbdwReducedState U W hUW ⟨w₀, hw₀⟩).2)
    have hAw : linearPBDW U W hUW ⟨w₀, hw₀⟩ = w₀ := by
      rw [linearPBDW_apply, hv0, map_zero, add_zero, sub_zero]
    have hle := (linearPBDW U W hUW).le_opNorm ⟨w₀, hw₀⟩
    rw [hAw, show ‖(⟨w₀, hw₀⟩ : W)‖ = ‖w₀‖ from rfl] at hle
    exact (le_mul_iff_one_le_left (norm_pos_iff.mpr hw₀_ne)).mp hle
  · obtain ⟨u, hu, hu_norm, hu_proj⟩ :=
      U.exists_norm_eq_one_norm_starProjection_eq_infSupCos W hU
    have hβ_pos : 0 < U.infSupCos W := (U.infSupCos_pos_iff_inf_orthogonal_eq_bot W).mpr hUW
    set w : W := W.orthogonalProjectionOnto u
    have hw_norm : ‖w‖ = U.infSupCos W := by
      rw [← Submodule.norm_coe, W.coe_orthogonalProjectionOnto_apply, hu_proj]
    have hAw := linearPBDW_orthogonalProjectionOnto_of_mem_sup U W hUW (Submodule.mem_sup_left hu)
    have hle := (linearPBDW U W hUW).le_opNorm w
    rw [hAw, hu_norm, hw_norm] at hle
    rw [U.invInfSup_def, inv_le_iff_one_le_mul₀' hβ_pos]; linarith

private lemma hasOrthogonalProjection_sup_orthogonal_inf :
    (U ⊔ (Uᗮ ⊓ W)).HasOrthogonalProjection := by
  let F : Submodule ℝ W := LinearMap.range (W.restrictProj U).toLinearMap
  refine ⟨fun v ↦ ?_⟩
  set u₁ : V := U.starProjection v
  set u₂ : V := v - u₁
  have hu₂_orth : u₂ ∈ Uᗮ := U.sub_starProjection_mem_orthogonal v
  set w₂ : W := W.orthogonalProjectionOnto u₂
  set f₂ : W := F.starProjection w₂
  set η₂ : W := w₂ - f₂
  have hη₂_F : η₂ ∈ Fᗮ := F.sub_starProjection_mem_orthogonal w₂
  have hη₂_U : (η₂ : V) ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal]; intro x hx
    have h0 : ⟪(W.restrictProj U ⟨x, hx⟩ : W), η₂⟫_ℝ = 0 :=
      F.inner_right_of_mem_orthogonal ⟨⟨x, hx⟩, rfl⟩ hη₂_F
    change ⟪W.starProjection x, (η₂ : V)⟫_ℝ = 0 at h0
    rwa [W.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.mpr η₂.2] at h0
  refine ⟨u₁ + (η₂ : V),
    Submodule.add_mem_sup (U.starProjection_apply_mem v) ⟨hη₂_U, η₂.2⟩, ?_⟩
  rw [show v - (u₁ + (η₂ : V)) = u₂ - (η₂ : V) by dsimp [u₂]; abel, Submodule.mem_orthogonal]
  intro z hz
  rcases Submodule.mem_sup.mp hz with ⟨x, hx, ζ, ⟨hζU, hζW⟩, rfl⟩
  rw [inner_add_left]
  have h1 : ⟪x, u₂ - (η₂ : V)⟫_ℝ = 0 :=
    U.inner_right_of_mem_orthogonal hx (Uᗮ.sub_mem hu₂_orth hη₂_U)
  have h2 : ⟪ζ, u₂ - (η₂ : V)⟫_ℝ = 0 := by
    let ζW : W := ⟨ζ, hζW⟩
    have hζF : ζW ∈ Fᗮ := by
      rw [Submodule.mem_orthogonal]; rintro _ ⟨y, rfl⟩
      change ⟪W.starProjection (y : V), ζ⟫_ℝ = 0
      rw [W.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.mpr hζW]
      exact U.inner_right_of_mem_orthogonal y.2 hζU
    have hf₂_ζ : ⟪ζW, f₂⟫_ℝ = 0 :=
      F.inner_left_of_mem_orthogonal (F.starProjection_apply_mem w₂) hζF
    have hu₂_ζ : ⟪ζ, u₂⟫_ℝ = ⟪ζW, w₂⟫_ℝ := by
      change ⟪ζ, u₂⟫_ℝ = ⟪ζ, W.starProjection u₂⟫_ℝ
      rw [← W.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.mpr hζW]
    rw [inner_sub_right, hu₂_ζ]; change ⟪ζW, w₂⟫_ℝ - ⟪ζW, η₂⟫_ℝ = 0
    rw [← inner_sub_right, show w₂ - η₂ = f₂ by dsimp [η₂]; abel, hf₂_ζ]
  rw [h1, h2, add_zero]

/-- **Sharp BCDDPW reconstruction error bound** in the direct sum $U \sqcup (U^\perp \sqcap W)$:
every $u \in V$ satisfies
$\|u - A_{U, W}(P_W u)\| \le \mu(U, W)\, \mathrm{dist}(u, U \sqcup (U^\perp \sqcap W))$. -/
theorem norm_sub_linearPBDW_orthogonalProjectionOnto_le_infDist_sup
    (hUW : U ⊓ Wᗮ = ⊥) (u : V) :
    ‖u - linearPBDW U W hUW (W.orthogonalProjectionOnto u)‖ ≤
      U.invInfSup W * Metric.infDist u ((U ⊔ (Uᗮ ⊓ W) : Submodule ℝ V) : Set V) := by
  let Z : Submodule ℝ V := U ⊔ (Uᗮ ⊓ W)
  have : Z.HasOrthogonalProjection := hasOrthogonalProjection_sup_orthogonal_inf U W
  set z : V := Z.starProjection u
  set e : V := u - z
  have heZ : e ∈ Zᗮ := Z.sub_starProjection_mem_orthogonal u
  have heU : e ∈ Uᗮ := Submodule.orthogonal_le le_sup_left heZ
  have heUW : e ∈ (Uᗮ ⊓ W)ᗮ := Submodule.orthogonal_le le_sup_right heZ
  have hinf : Metric.infDist u (Z : Set V) = ‖e‖ := Metric.infDist_eq_norm_sub_starProjection Z u
  have hsub_eq : u - linearPBDW U W hUW (W.orthogonalProjectionOnto u) =
      e - linearPBDW U W hUW (W.orthogonalProjectionOnto e) := by
    have hz_eq :=
      linearPBDW_orthogonalProjectionOnto_of_mem_sup U W hUW (Z.starProjection_apply_mem u)
    conv_lhs => rw [show u = e + z by dsimp [e]; abel, map_add, map_add, hz_eq]
    abel
  rw [hsub_eq, hinf]
  set w : W := W.orthogonalProjectionOnto e
  set vStar : V := (pbdwReducedState U W hUW w : V)
  set d : V := (w : V) - W.starProjection vStar
  have hd_mem : d ∈ Uᗮ ⊓ W := sub_starProjection_pbdwReducedState_mem U W hUW w
  have hd_zero : d = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have h1 : ⟪(w : V), d⟫_ℝ = 0 := by
      change ⟪W.starProjection e, d⟫_ℝ = 0
      rw [W.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.mpr hd_mem.2]
      exact (Uᗮ ⊓ W).inner_left_of_mem_orthogonal hd_mem heUW
    have h2 : ⟪W.starProjection vStar, d⟫_ℝ = 0 := by
      rw [W.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.mpr hd_mem.2]
      exact U.inner_right_of_mem_orthogonal (pbdwReducedState U W hUW w).2 hd_mem.1
    dsimp only [d]; rw [inner_sub_left, h1, h2, sub_zero]
  have hPe_eq : W.starProjection e = W.starProjection vStar := sub_eq_zero.mp hd_zero
  have hAe_eq : linearPBDW U W hUW w = vStar := by
    rw [show linearPBDW U W hUW w = vStar + d by dsimp only [vStar, d]; rw [linearPBDW_apply]; abel,
      hd_zero, add_zero]
  rw [hAe_eq]
  have he_v : ⟪e, vStar⟫_ℝ = 0 :=
    U.inner_left_of_mem_orthogonal (pbdwReducedState U W hUW w).2 heU
  have hev_sq : ‖e - vStar‖ ^ 2 = ‖e‖ ^ 2 + ‖vStar‖ ^ 2 := by
    rw [norm_sub_sq_real, he_v, mul_zero, sub_zero]
  set μ : ℝ := U.invInfSup W
  have hμ_ge : 1 ≤ μ :=
    U.one_le_invInfSup ((U.infSupCos_pos_iff_inf_orthogonal_eq_bot W).mpr hUW)
  by_cases hPv : W.starProjection vStar = 0
  · have hv_est : ‖vStar‖ ≤ μ * ‖W.starProjection vStar‖ :=
      U.norm_le_invInfSup_mul_norm_starProjection hUW (pbdwReducedState U W hUW w).2
    rw [hPv, norm_zero, mul_zero] at hv_est
    rw [norm_eq_zero.mp (le_antisymm hv_est (norm_nonneg _)), sub_zero]
    exact le_mul_of_one_le_left (norm_nonneg e) hμ_ge
  · have hPv_pos : 0 < ‖W.starProjection vStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hPv)
    have hpy_e := Submodule.norm_sq_eq_add_norm_sq_starProjection e W
    have hpy_v := Submodule.norm_sq_eq_add_norm_sq_starProjection vStar W
    rw [hPe_eq] at hpy_e
    have hv_le : ‖vStar‖ ^ 2 ≤ μ ^ 2 * ‖W.starProjection vStar‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (U.norm_le_invInfSup_mul_norm_starProjection hUW (pbdwReducedState U W hUW w).2) 2
    have hinner_split :
        ‖W.starProjection vStar‖ ^ 2 + ⟪Wᗮ.starProjection e, Wᗮ.starProjection vStar⟫_ℝ = 0 := by
      have hdecomp : ∀ x : V, x = W.starProjection x + Wᗮ.starProjection x := fun x ↦ by
        rw [W.starProjection_orthogonal_val, add_sub_cancel]
      have h0 : ⟪W.starProjection e + Wᗮ.starProjection e,
          W.starProjection vStar + Wᗮ.starProjection vStar⟫_ℝ = 0 := by
        rwa [← hdecomp e, ← hdecomp vStar]
      rw [inner_add_left, inner_add_right, inner_add_right,
        W.inner_right_of_mem_orthogonal (W.starProjection_apply_mem e)
          (Wᗮ.starProjection_apply_mem vStar),
        W.inner_left_of_mem_orthogonal (W.starProjection_apply_mem vStar)
          (Wᗮ.starProjection_apply_mem e),
        add_zero, zero_add, hPe_eq, real_inner_self_eq_norm_sq] at h0
      exact h0
    have hcs_sq : ‖W.starProjection vStar‖ ^ 4 ≤
        ‖Wᗮ.starProjection e‖ ^ 2 * ‖Wᗮ.starProjection vStar‖ ^ 2 := by
      have hcs : ‖W.starProjection vStar‖ ^ 2 ≤
          ‖Wᗮ.starProjection e‖ * ‖Wᗮ.starProjection vStar‖ :=
        (show ‖W.starProjection vStar‖ ^ 2 =
            -⟪Wᗮ.starProjection e, Wᗮ.starProjection vStar⟫_ℝ by linarith) ▸
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      have hpow := pow_le_pow_left₀ (sq_nonneg _) hcs 2
      rwa [← pow_mul, mul_pow] at hpow
    have hprod_le : ‖W.starProjection vStar‖ ^ 4 ≤
        (‖e‖ ^ 2 - ‖W.starProjection vStar‖ ^ 2) *
          ((μ ^ 2 - 1) * ‖W.starProjection vStar‖ ^ 2) := by
      refine hcs_sq.trans ?_
      rw [show ‖e‖ ^ 2 - ‖W.starProjection vStar‖ ^ 2 = ‖Wᗮ.starProjection e‖ ^ 2 by linarith]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have hdiv : ‖W.starProjection vStar‖ ^ 2 ≤
        (‖e‖ ^ 2 - ‖W.starProjection vStar‖ ^ 2) * (μ ^ 2 - 1) :=
      le_of_mul_le_mul_right (by linarith) hPv_pos
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, hev_sq]; linarith

/-- **Pointwise BCDDPW error bound** against $\mathrm{dist}(u, U)$: every $u \in V$ satisfies
$\|u - A_{U, W}(P_W u)\| \le \mu(U, W)\, \mathrm{dist}(u, U)$. -/
theorem norm_sub_linearPBDW_orthogonalProjectionOnto_le_infDist
    (hUW : U ⊓ Wᗮ = ⊥) (u : V) :
    ‖u - linearPBDW U W hUW (W.orthogonalProjectionOnto u)‖ ≤
      U.invInfSup W * Metric.infDist u (U : Set V) := by
  have hμ_nonneg : 0 ≤ U.invInfSup W :=
    zero_le_one.trans (U.one_le_invInfSup ((U.infSupCos_pos_iff_inf_orthogonal_eq_bot W).mpr hUW))
  have hsub : (U : Set V) ⊆ ((U ⊔ (Uᗮ ⊓ W) : Submodule ℝ V) : Set V) :=
    (le_sup_left : U ≤ U ⊔ (Uᗮ ⊓ W))
  exact (norm_sub_linearPBDW_orthogonalProjectionOnto_le_infDist_sup U W hUW u).trans
    (mul_le_mul_of_nonneg_left (Metric.infDist_le_infDist_of_subset hsub ⟨0, U.zero_mem⟩)
      hμ_nonneg)

end FixedSubspaces

@[simp] theorem pbdwReducedState_bot (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    (hUW : (⊥ : Submodule ℝ V) ⊓ Wᗮ = ⊥ := by simp) :
    pbdwReducedState (⊥ : Submodule ℝ V) W hUW = 0 := by ext w

@[simp] theorem linearPBDW_bot (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    (hUW : (⊥ : Submodule ℝ V) ⊓ Wᗮ = ⊥ := by simp) :
    linearPBDW (⊥ : Submodule ℝ V) W hUW = W.subtypeL := by
  ext w; simp [linearPBDW_apply, pbdwReducedState_bot W hUW]

end LinearPBDW

/-! ### 2. Approximation Cylinders, Slice Chebyshev Centers, and Minimax Optimality -/

section CylinderDef

variable {V : Type*} [SeminormedAddCommGroup V] [Module ℝ V]

/-- The approximation cylinder $\mathcal{K}(U, \varepsilon) = \{v \in V \mid \mathrm{dist}(v, U)
\le \varepsilon\}$ around a subspace $U \le V$. -/
def cylinderSet (U : Submodule ℝ V) (ε : ℝ) : Set V :=
  {v : V | Metric.infDist v (U : Set V) ≤ ε}

/-- Definitional unfolding of `OptimalRecovery.cylinderSet`. -/
theorem cylinderSet_def (U : Submodule ℝ V) (ε : ℝ) :
    cylinderSet U ε = {v : V | Metric.infDist v (U : Set V) ≤ ε} := rfl

@[simp, grind =] theorem mem_cylinderSet_iff (U : Submodule ℝ V) (ε : ℝ) (v : V) :
    v ∈ cylinderSet U ε ↔ Metric.infDist v (U : Set V) ≤ ε := Iff.rfl

end CylinderDef

section Cylinder

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Every observation slice `observationSlice W (cylinderSet U ε) w` of an approximation cylinder
around a finite-dimensional subspace `U` satisfying `U ⊓ Wᗮ = ⊥` is bounded in `V`. -/
theorem isBounded_observationSlice_cylinderSet {U : Submodule ℝ V} (W : Submodule ℝ V)
    [Module.Finite ℝ U] (hUW : U ⊓ Wᗮ = ⊥) (ε : ℝ) (w : W) :
    Bornology.IsBounded (observationSlice W (cylinderSet U ε) w) := by
  by_cases hε : ε < 0
  · have hemp : observationSlice W (cylinderSet U ε) w = ∅ := by
      ext u; simp only [observationSlice_def, Set.mem_inter_iff, mem_cylinderSet_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hu _ ↦ by linarith [Metric.infDist_nonneg (x := u) (s := (U : Set V))]
    rw [hemp]; exact Bornology.isBounded_empty
  · push Not at hε
    by_cases hU : U = ⊥
    · subst hU
      refine (Metric.isBounded_closedBall (x := (0 : V)) (r := ε)).subset fun u hu ↦ ?_
      simpa [Submodule.bot_coe, Metric.infDist_singleton, dist_zero_right,
        Metric.mem_closedBall] using (hu.1 : Metric.infDist u ((⊥ : Submodule ℝ V) : Set V) ≤ ε)
    · obtain ⟨u₀, hu₀, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
      let S : Set U := Metric.sphere (0 : U) 1
      have hS_ne : S.Nonempty :=
        ⟨‖u₀‖⁻¹ • ⟨u₀, hu₀⟩, by simp [S, norm_smul, norm_ne_zero_iff.mpr hu₀_ne]⟩
      let g : U → ℝ := fun v ↦ Metric.infDist (v : V) (Wᗮ : Set V)
      have hg : Continuous g :=
        (Metric.continuous_infDist_pt (Wᗮ : Set V)).comp continuous_subtype_val
      obtain ⟨v₀, hv₀S, hv₀_min⟩ :=
        (isCompact_sphere (0 : U) 1).exists_isMinOn hS_ne hg.continuousOn
      have hv₀_norm : ‖(v₀ : V)‖ = 1 := by simpa [S] using hv₀S
      have hc_pos : 0 < g v₀ := lt_of_le_of_ne Metric.infDist_nonneg fun h0 ↦ by
        have hmem_cl : (v₀ : V) ∈ closure (Wᗮ : Set V) :=
          (Metric.mem_closure_iff_infDist_zero ⟨0, Wᗮ.zero_mem⟩).mpr h0.symm
        rw [W.isClosed_orthogonal.closure_eq] at hmem_cl
        have hbot : (v₀ : V) ∈ U ⊓ Wᗮ := ⟨v₀.2, hmem_cl⟩
        rw [hUW, Submodule.mem_bot] at hbot; rw [hbot, norm_zero] at hv₀_norm
        exact zero_ne_one hv₀_norm
      have hcoerc : ∀ v ∈ U, g v₀ * ‖v‖ ≤ Metric.infDist v (Wᗮ : Set V) := fun v hv ↦ by
        by_cases hv0 : v = 0
        · simp [hv0, Metric.infDist_nonneg]
        · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          let y : U := ‖v‖⁻¹ • ⟨v, hv⟩
          have hmin : g v₀ ≤ g y := hv₀_min (by simp [y, norm_smul, hv_pos.ne'])
          have hgy : g y = ‖v‖⁻¹ * Metric.infDist v (Wᗮ : Set V) := by
            simpa [g, y] using Metric.infDist_smul_submodule ‖v‖⁻¹ v Wᗮ
          rw [hgy] at hmin; rw [mul_comm]; exact (le_inv_mul_iff₀ hv_pos).mp hmin
      refine (Metric.isBounded_closedBall (x := (0 : V))
        (r := (g v₀)⁻¹ * (ε + ‖(w : V)‖) + ε)).subset fun u hu ↦ ?_
      rw [observationSlice_def] at hu
      rcases hu with ⟨hu_cyl, z, hzW, rfl⟩
      set x : V := (w : V) +ᵥ z
      set v : V := U.starProjection x
      have hxv : ‖x - v‖ ≤ ε := (Metric.infDist_eq_norm_sub_starProjection U x) ▸ hu_cyl
      have hdist_z : Metric.infDist v (Wᗮ : Set V) ≤ ε + ‖(w : V)‖ := calc
        Metric.infDist v (Wᗮ : Set V) ≤ dist v z := Metric.infDist_le_dist_of_mem hzW
        _ = ‖(v - x) + (w : V)‖ := by
          rw [dist_eq_norm]; congr 1; change v - z = (v - ((w : V) + z)) + (w : V); abel
        _ ≤ ‖x - v‖ + ‖(w : V)‖ := by rw [← norm_sub_rev v x]; exact norm_add_le _ _
        _ ≤ ε + ‖(w : V)‖ := add_le_add_left hxv _
      have hv_bound : ‖v‖ ≤ (g v₀)⁻¹ * (ε + ‖(w : V)‖) :=
        (le_inv_mul_iff₀ hc_pos).mpr ((hcoerc v (U.starProjection_apply_mem x)).trans hdist_z)
      rw [Metric.mem_closedBall, dist_zero_right, show ‖x‖ = ‖v + (x - v)‖ by abel_nf]
      exact (norm_add_le _ _).trans (add_le_add hv_bound hxv)

section CylinderProj

variable (U W : Submodule ℝ V) [U.HasOrthogonalProjection] [W.HasOrthogonalProjection]
  [Module.Finite ℝ U]

/-- An observation slice `observationSlice W (cylinderSet U ε) w` is nonempty if and only if
`‖(w : V) - W.starProjection (pbdwReducedState U W hUW w : V)‖ ≤ ε`. -/
theorem observationSlice_cylinderSet_nonempty_iff (hUW : U ⊓ Wᗮ = ⊥) (ε : ℝ) (w : W) :
    (observationSlice W (cylinderSet U ε) w).Nonempty ↔
      ‖(w : V) - W.starProjection (pbdwReducedState U W hUW w : V)‖ ≤ ε := by
  rw [← infDist_linearPBDW_eq U W hUW w]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ ⟨linearPBDW U W hUW w, ?_⟩⟩
  · rw [observationSlice_def] at hu
    exact (((mem_vadd_orthogonal_and_forall_infDist_le_iff_eq_linearPBDW U W hUW w
      (linearPBDW U W hUW w)).mpr rfl).2 u hu.2).trans hu.1
  · rw [mem_observationSlice_iff]; exact ⟨h, starProjection_linearPBDW_apply U W hUW w⟩

/-- **Central symmetry of cylinder observation slices**: every slice
`observationSlice W (cylinderSet U ε) w` is centrally symmetric around `linearPBDW U W hUW w`. -/
theorem two_smul_linearPBDW_sub_mem_observationSlice_cylinderSet (hUW : U ⊓ Wᗮ = ⊥)
    {ε : ℝ} {w : W} {u : V} (hu : u ∈ observationSlice W (cylinderSet U ε) w) :
    (2 : ℝ) • linearPBDW U W hUW w - u ∈ observationSlice W (cylinderSet U ε) w := by
  rw [mem_observationSlice_iff, mem_cylinderSet_iff] at hu ⊢
  set uStar : V := linearPBDW U W hUW w
  set vStar : V := (pbdwReducedState U W hUW w : V)
  set a : V := uStar - vStar
  have ha_mem : a ∈ Uᗮ ⊓ W := by
    rw [show a = (w : V) - W.starProjection vStar by
      dsimp only [a, uStar, vStar]; rw [linearPBDW_apply]; abel]
    exact sub_starProjection_pbdwReducedState_mem U W hUW w
  refine ⟨?_, ?_⟩
  · set v : V := U.starProjection u
    set vRefl : V := (2 : ℝ) • vStar - v
    have hvRefl_mem : vRefl ∈ U :=
      U.sub_mem (U.smul_mem 2 (pbdwReducedState U W hUW w).2) (U.starProjection_apply_mem u)
    set b : V := (u - uStar) - (v - vStar)
    have hu_orth : u - uStar ∈ Wᗮ := by
      rw [← W.starProjection_apply_eq_zero_iff, map_sub, hu.2,
        starProjection_linearPBDW_apply U W hUW w, sub_self]
    have hab_orth : ⟪a, b⟫_ℝ = 0 := by
      dsimp only [b]
      rw [inner_sub_right, W.inner_right_of_mem_orthogonal ha_mem.2 hu_orth,
        U.inner_left_of_mem_orthogonal
          (U.sub_mem (U.starProjection_apply_mem u) (pbdwReducedState U W hUW w).2) ha_mem.1,
        sub_zero]
    have hnorm_eq : ‖((2 : ℝ) • uStar - u) - vRefl‖ = ‖u - v‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [show ((2 : ℝ) • uStar - u) - vRefl = a - b by
          dsimp [vRefl, a, b]; rw [two_smul, two_smul]; abel,
        show u - v = a + b by dsimp [a, b]; abel,
        norm_sub_sq_real, norm_add_sq_real, hab_orth, mul_zero, sub_zero, add_zero]
    calc
      Metric.infDist ((2 : ℝ) • uStar - u) (U : Set V) ≤
          dist ((2 : ℝ) • uStar - u) vRefl := Metric.infDist_le_dist_of_mem hvRefl_mem
      _ = ‖u - v‖ := by rw [dist_eq_norm, hnorm_eq]
      _ = Metric.infDist u (U : Set V) := (Metric.infDist_eq_norm_sub_starProjection U u).symm
      _ ≤ ε := hu.1
  · rw [map_sub, map_smul, starProjection_linearPBDW_apply U W hUW w, hu.2, two_smul,
      add_sub_cancel_right]

/-- **Chebyshev center of cylinder observation slices**: in a real Hilbert space `V`, the Chebyshev
center of any nonempty cylinder slice `observationSlice W (cylinderSet U ε) w` equals
`linearPBDW U W hUW w`. -/
theorem chebyshevCenter_observationSlice_cylinderSet [CompleteSpace V] (hUW : U ⊓ Wᗮ = ⊥)
    {ε : ℝ} {w : W} (hw : (observationSlice W (cylinderSet U ε) w).Nonempty) :
    InnerProductSpace.chebyshevCenter (observationSlice W (cylinderSet U ε) w) =
      linearPBDW U W hUW w :=
  InnerProductSpace.chebyshevCenter_eq_of_symmetric hw
    (isBounded_observationSlice_cylinderSet W hUW ε w)
    fun _ hu ↦ two_smul_linearPBDW_sub_mem_observationSlice_cylinderSet U W hUW hu

private lemma bddAbove_worstCaseError_linearPBDW_cylinderSet (hUW : U ⊓ Wᗮ = ⊥) (ε : ℝ) :
    BddAbove ((fun u ↦ ‖u - linearPBDW U W hUW (W.orthogonalProjectionOnto u)‖) ''
      cylinderSet U ε) := by
  have hμ_nonneg : 0 ≤ U.invInfSup W :=
    zero_le_one.trans (U.one_le_invInfSup ((U.infSupCos_pos_iff_inf_orthogonal_eq_bot W).mpr hUW))
  refine ⟨U.invInfSup W * ε, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (norm_sub_linearPBDW_orthogonalProjectionOnto_le_infDist U W hUW u).trans
    (mul_le_mul_of_nonneg_left hu hμ_nonneg)

/-- **Global minimax optimality of `OptimalRecovery.linearPBDW` on approximation cylinders**: for
every $\varepsilon \ge 0$, `linearPBDW U W hUW` achieves `optimalWorstCaseError W (cylinderSet U ε)`
among all linear and nonlinear recovery maps $A : W \to V$. -/
theorem worstCaseError_linearPBDW_cylinderSet_eq (hUW : U ⊓ Wᗮ = ⊥) {ε : ℝ} (hε : 0 ≤ ε) :
    worstCaseError W (linearPBDW U W hUW) (cylinderSet U ε) =
      optimalWorstCaseError W (cylinderSet U ε) := by
  have hbdd_lin := bddAbove_worstCaseError_linearPBDW_cylinderSet U W hUW ε
  refine le_antisymm ?_ (optimalWorstCaseError_le_worstCaseError W _ hbdd_lin)
  have hne : (cylinderSet U ε).Nonempty :=
    ⟨0, by simpa [Metric.infDist_zero_of_mem U.zero_mem] using hε⟩
  rw [optimalWorstCaseError_def]
  refine le_csInf ⟨_, linearPBDW U W hUW, hbdd_lin, rfl⟩ ?_
  rintro _ ⟨A, hA_bdd, rfl⟩
  rw [worstCaseError_le_iff W (linearPBDW U W hUW) hne hbdd_lin]
  intro u hu
  set w : W := W.orthogonalProjectionOnto u
  set uStar : V := linearPBDW U W hUW w
  have hu'_slice := two_smul_linearPBDW_sub_mem_observationSlice_cylinderSet U W hUW
    ((mem_observationSlice_iff W (cylinderSet U ε) w u).mpr ⟨hu, rfl⟩)
  rw [mem_observationSlice_iff] at hu'_slice
  set u' : V := (2 : ℝ) • uStar - u
  have h1 := norm_sub_le_worstCaseError W A hA_bdd hu
  have h2 := norm_sub_le_worstCaseError W A hA_bdd hu'_slice.1
  rw [show W.orthogonalProjectionOnto u' = w from Subtype.ext hu'_slice.2] at h2
  have htri : 2 * ‖u - uStar‖ ≤ ‖u - A w‖ + ‖u' - A w‖ := calc
    2 * ‖u - uStar‖ = ‖(2 : ℝ) • (u - uStar)‖ := by simp [norm_smul]
    _ = ‖(u - A w) - (u' - A w)‖ := by congr 1; dsimp [u']; rw [two_smul, two_smul]; abel
    _ ≤ ‖u - A w‖ + ‖u' - A w‖ := norm_sub_le _ _
  linarith

/-- When $W \neq \top$ and $\varepsilon \ge 0$, the worst-case (and optimal worst-case) recovery
error on `cylinderSet U ε` equals `U.invInfSup W * ε` identically. -/
theorem worstCaseError_linearPBDW_cylinderSet_eq_invInfSup_mul (hUW : U ⊓ Wᗮ = ⊥) (hW : W ≠ ⊤)
    {ε : ℝ} (hε : 0 ≤ ε) :
    worstCaseError W (linearPBDW U W hUW) (cylinderSet U ε) = U.invInfSup W * ε := by
  have hbdd_lin := bddAbove_worstCaseError_linearPBDW_cylinderSet U W hUW ε
  have hne : (cylinderSet U ε).Nonempty :=
    ⟨0, by simpa [Metric.infDist_zero_of_mem U.zero_mem] using hε⟩
  have hμ_nonneg : 0 ≤ U.invInfSup W :=
    zero_le_one.trans (U.one_le_invInfSup ((U.infSupCos_pos_iff_inf_orthogonal_eq_bot W).mpr hUW))
  refine le_antisymm ((worstCaseError_le_iff W _ hne hbdd_lin).mpr fun u hu ↦
    (norm_sub_linearPBDW_orthogonalProjectionOnto_le_infDist U W hUW u).trans
      (mul_le_mul_of_nonneg_left hu hμ_nonneg)) ?_
  have hW_orth_ne : Wᗮ ≠ ⊥ := fun hbot ↦ hW <| by
    have htop := W.isCompl_orthogonal.sup_eq_top; rwa [hbot, sup_bot_eq] at htop
  obtain ⟨η_raw, hη_raw, hη_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_orth_ne
  let η₁ : V := ‖η_raw‖⁻¹ • η_raw
  have hη₁_mem : η₁ ∈ Wᗮ := Wᗮ.smul_mem _ hη_raw
  have hη₁_norm : ‖η₁‖ = 1 := by simp [η₁, norm_smul, norm_ne_zero_iff.mpr hη_ne]
  by_cases hU : U = ⊥
  · subst hU; rw [Submodule.invInfSup_bot, one_mul]
    set ξ : V := ε • η₁
    have hξ_mem : ξ ∈ cylinderSet ⊥ ε := by
      rw [mem_cylinderSet_iff, Submodule.bot_coe, Metric.infDist_singleton, dist_zero_right]
      simp [ξ, norm_smul, hη₁_norm, abs_of_nonneg hε]
    have hξ_proj : W.orthogonalProjectionOnto ξ = 0 :=
      Subtype.ext ((W.starProjection_apply_eq_zero_iff).mpr (Wᗮ.smul_mem ε hη₁_mem))
    have hle := norm_sub_le_worstCaseError W (linearPBDW ⊥ W hUW) hbdd_lin hξ_mem
    rw [hξ_proj, map_zero, sub_zero] at hle
    simpa [ξ, norm_smul, hη₁_norm, abs_of_nonneg hε] using hle
  · obtain ⟨u₀, hu₀, hu₀_norm, hu₀_proj⟩ :=
      U.exists_norm_eq_one_norm_starProjection_eq_infSupCos W hU
    set β : ℝ := U.infSupCos W
    have hβ_pos : 0 < β := (U.infSupCos_pos_iff_inf_orthogonal_eq_bot W).mpr hUW
    set s : ℝ := ‖Wᗮ.starProjection u₀‖
    have hpy : β ^ 2 + s ^ 2 = 1 := by
      have h := Submodule.norm_sq_eq_add_norm_sq_starProjection u₀ W
      rw [hu₀_norm, one_pow, hu₀_proj] at h; exact h.symm
    obtain ⟨η₀, hη₀_mem, hη₀_norm, hη₀_eq⟩ :
        ∃ η₀ ∈ Wᗮ, ‖η₀‖ = 1 ∧ Wᗮ.starProjection u₀ = s • η₀ := by
      by_cases hs : s = 0
      · exact ⟨η₁, hη₁_mem, hη₁_norm, by rw [hs, zero_smul]; exact norm_eq_zero.mp hs⟩
      · have hs_pos : 0 < s := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs)
        refine ⟨s⁻¹ • Wᗮ.starProjection u₀, Wᗮ.smul_mem _ (Wᗮ.starProjection_apply_mem u₀),
          ?_, (smul_inv_smul₀ hs _).symm⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), inv_mul_cancel₀ hs]
    set ξ : V := (ε / β) • η₀
    set v' : V := (ε * s / β) • u₀
    have hξ_W : ξ ∈ Wᗮ := Wᗮ.smul_mem _ hη₀_mem
    have hdist_sq : ‖ξ - v'‖ ^ 2 = ε ^ 2 := by
      have hpy_diff := Submodule.norm_sq_eq_add_norm_sq_starProjection (ξ - v') W
      have hW_diff : W.starProjection (ξ - v') = -((ε * s / β) • W.starProjection u₀) := by
        rw [map_sub, (W.starProjection_apply_eq_zero_iff).mpr hξ_W, zero_sub, map_smul]
      have hWp_diff : Wᗮ.starProjection (ξ - v') = (ε * β) • η₀ := by
        rw [map_sub, Wᗮ.starProjection_eq_self_iff.mpr hξ_W, map_smul, hη₀_eq, smul_smul]
        dsimp only [ξ]; rw [← sub_smul]; congr 1; field_simp [hβ_pos.ne']; nlinarith
      rw [hpy_diff, hW_diff, hWp_diff, norm_neg, norm_smul, norm_smul, hu₀_proj, hη₀_norm,
        mul_one, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]
      field_simp [hβ_pos.ne']; nlinarith
    have hξ_cyl : ξ ∈ cylinderSet U ε := (Metric.infDist_le_dist_of_mem (U.smul_mem _ hu₀)).trans
      (by rw [dist_eq_norm]; exact ((sq_eq_sq₀ (norm_nonneg _) hε).mp hdist_sq).le)
    have hξ_proj : W.orthogonalProjectionOnto ξ = 0 :=
      Subtype.ext ((W.starProjection_apply_eq_zero_iff).mpr hξ_W)
    have hle := norm_sub_le_worstCaseError W (linearPBDW U W hUW) hbdd_lin hξ_cyl
    rw [hξ_proj, map_zero, sub_zero] at hle
    rwa [show ‖ξ‖ = U.invInfSup W * ε by
      dsimp [ξ, β]; rw [norm_smul, hη₀_norm, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hε hβ_pos.le), U.invInfSup_def, div_eq_inv_mul]] at hle

end CylinderProj

end Cylinder

/-! ### 3. Affine PBDW, Observation-Lifting Bijection, and Optimal Affine Recovery -/

section AffinePBDW

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
private lemma infDist_vadd_eq_infDist_sub (uBar u : V) (S : Set V) :
    Metric.infDist u (uBar +ᵥ S) = Metric.infDist (u - uBar) S := by
  have hiso : Isometry fun x : V ↦ (-uBar) +ᵥ x :=
    Isometry.of_dist_eq fun x y ↦ by simp [dist_eq_norm, vadd_eq_add]
  have h := (Metric.infDist_image hiso (x := u) (t := uBar +ᵥ S)).symm
  rwa [Set.image_vadd, neg_vadd_vadd, vadd_eq_add, neg_add_eq_sub] at h

section FixedAffine

variable (uBar : V) (U W : Submodule ℝ V) [U.HasOrthogonalProjection] [W.HasOrthogonalProjection]
  [Module.Finite ℝ U]

/-- The affine PBDW recovery map $A_{\bar{u}, U, W} : W \toᵃ[\mathbb{R}] V$ associated with an
affine reduced model $\bar{u} + U$, sending $w \mapsto \bar{u} + A_{U, W}(w - P_W \bar{u})$. -/
noncomputable def affinePBDW (hUW : U ⊓ Wᗮ = ⊥) : W →ᵃ[ℝ] V :=
  AffineMap.mk (fun w ↦ uBar + linearPBDW U W hUW (w - W.orthogonalProjectionOnto uBar))
    (linearPBDW U W hUW).toLinearMap fun p v ↦ by
      change uBar + linearPBDW U W hUW ((v + p) - W.orthogonalProjectionOnto uBar) =
        linearPBDW U W hUW v + (uBar + linearPBDW U W hUW (p - W.orthogonalProjectionOnto uBar))
      rw [show v + p - W.orthogonalProjectionOnto uBar =
        v + (p - W.orthogonalProjectionOnto uBar) by abel, map_add]; abel

/-- Definitional unfolding of `OptimalRecovery.affinePBDW`. -/
theorem affinePBDW_def (hUW : U ⊓ Wᗮ = ⊥) :
    affinePBDW uBar U W hUW =
      AffineMap.mk (fun w ↦ uBar + linearPBDW U W hUW (w - W.orthogonalProjectionOnto uBar))
        (linearPBDW U W hUW).toLinearMap (fun p v ↦ by
          change uBar + linearPBDW U W hUW ((v + p) - W.orthogonalProjectionOnto uBar) =
            linearPBDW U W hUW v + (uBar + linearPBDW U W hUW (p - W.orthogonalProjectionOnto uBar))
          rw [show v + p - W.orthogonalProjectionOnto uBar =
            v + (p - W.orthogonalProjectionOnto uBar) by abel, map_add]; abel) := rfl

/-- Pointwise formula for `OptimalRecovery.affinePBDW`. -/
@[grind =] theorem affinePBDW_apply (hUW : U ⊓ Wᗮ = ⊥) (w : W) :
    affinePBDW uBar U W hUW w =
      uBar + linearPBDW U W hUW (w - W.orthogonalProjectionOnto uBar) := rfl

@[simp] theorem affinePBDW_linear (hUW : U ⊓ Wᗮ = ⊥) :
    (affinePBDW uBar U W hUW).linear = (linearPBDW U W hUW).toLinearMap := rfl

@[simp, grind =] theorem starProjection_affinePBDW_apply (hUW : U ⊓ Wᗮ = ⊥) (w : W) :
    W.starProjection (affinePBDW uBar U W hUW w) = (w : V) := by
  rw [affinePBDW_apply, map_add, starProjection_linearPBDW_apply, Submodule.coe_sub,
    W.coe_orthogonalProjectionOnto_apply, add_sub_cancel]

@[simp, grind =] theorem orthogonalProjectionOnto_affinePBDW_apply (hUW : U ⊓ Wᗮ = ⊥) (w : W) :
    W.orthogonalProjectionOnto (affinePBDW uBar U W hUW w) = w :=
  Subtype.ext (starProjection_affinePBDW_apply uBar U W hUW w)

/-- **Unique slice-distance variational characterization of `OptimalRecovery.affinePBDW`**: an
element $u \in V$ belongs to $w + W^\perp$ and minimizes $\mathrm{dist}(\cdot, \bar{u} + U)$ over
$w + W^\perp$ if and only if $u = A_{\bar{u}, U, W}(w)$. -/
theorem mem_vadd_orthogonal_and_forall_infDist_vadd_le_iff_eq_affinePBDW
    (hUW : U ⊓ Wᗮ = ⊥) (w : W) (u : V) :
    (u ∈ (w : V) +ᵥ (Wᗮ : Set V) ∧
        ∀ u' ∈ (w : V) +ᵥ (Wᗮ : Set V),
          Metric.infDist u (uBar +ᵥ (U : Set V)) ≤ Metric.infDist u' (uBar +ᵥ (U : Set V))) ↔
      u = affinePBDW uBar U W hUW w := by
  set w' : W := w - W.orthogonalProjectionOnto uBar
  have hmem_shift : ∀ x : V,
      x ∈ (w : V) +ᵥ (Wᗮ : Set V) ↔ x - uBar ∈ (w' : V) +ᵥ (Wᗮ : Set V) := fun x ↦ by
    rw [mem_vadd_orthogonal_iff_starProjection_eq, mem_vadd_orthogonal_iff_starProjection_eq,
      map_sub, Submodule.coe_sub, W.coe_orthogonalProjectionOnto_apply, sub_left_inj]
  have hlin := mem_vadd_orthogonal_and_forall_infDist_le_iff_eq_linearPBDW U W hUW w' (u - uBar)
  refine ⟨fun ⟨hu, hmin⟩ ↦ ?_, fun heq ↦ ?_⟩
  · have hsub_eq : u - uBar = linearPBDW U W hUW w' :=
      hlin.mp ⟨(hmem_shift u).mp hu, fun y hy ↦ by
        have hle := hmin (y + uBar) (by rw [hmem_shift, add_sub_cancel_right]; exact hy)
        rwa [infDist_vadd_eq_infDist_sub, infDist_vadd_eq_infDist_sub, add_sub_cancel_right] at hle⟩
    rw [affinePBDW_apply, ← hsub_eq]; abel
  · obtain ⟨hu_shift, hmin_shift⟩ := hlin.mpr (by rw [heq, affinePBDW_apply]; abel)
    refine ⟨(hmem_shift u).mpr hu_shift, fun u' hu' ↦ ?_⟩
    rw [infDist_vadd_eq_infDist_sub, infDist_vadd_eq_infDist_sub]
    exact hmin_shift (u' - uBar) ((hmem_shift u').mp hu')

/-- Sharp affine BCDDPW error bound against $\bar{u} + (U \sqcup (U^\perp \sqcap W))$. -/
theorem norm_sub_affinePBDW_orthogonalProjectionOnto_le_infDist_sup
    (hUW : U ⊓ Wᗮ = ⊥) (u : V) :
    ‖u - affinePBDW uBar U W hUW (W.orthogonalProjectionOnto u)‖ ≤
      U.invInfSup W * Metric.infDist u (uBar +ᵥ ((U ⊔ (Uᗮ ⊓ W) : Submodule ℝ V) : Set V)) := by
  have hsub : u - affinePBDW uBar U W hUW (W.orthogonalProjectionOnto u) =
      (u - uBar) - linearPBDW U W hUW (W.orthogonalProjectionOnto (u - uBar)) := by
    rw [affinePBDW_apply]; simp only [map_sub]; abel
  rw [hsub, infDist_vadd_eq_infDist_sub]
  exact norm_sub_linearPBDW_orthogonalProjectionOnto_le_infDist_sup U W hUW (u - uBar)

/-- Pointwise affine BCDDPW error bound: every $u \in V$ satisfies
$\|u - A_{\bar{u}, U, W}(P_W u)\| \le \mu(U, W)\, \mathrm{dist}(u, \bar{u} + U)$. -/
theorem norm_sub_affinePBDW_orthogonalProjectionOnto_le_infDist
    (hUW : U ⊓ Wᗮ = ⊥) (u : V) :
    ‖u - affinePBDW uBar U W hUW (W.orthogonalProjectionOnto u)‖ ≤
      U.invInfSup W * Metric.infDist u (uBar +ᵥ (U : Set V)) := by
  have hsub : u - affinePBDW uBar U W hUW (W.orthogonalProjectionOnto u) =
      (u - uBar) - linearPBDW U W hUW (W.orthogonalProjectionOnto (u - uBar)) := by
    rw [affinePBDW_apply]; simp only [map_sub]; abel
  rw [hsub, infDist_vadd_eq_infDist_sub]
  exact norm_sub_linearPBDW_orthogonalProjectionOnto_le_infDist U W hUW (u - uBar)

end FixedAffine

@[simp] theorem affinePBDW_zero (U W : Submodule ℝ V)
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] [Module.Finite ℝ U]
    (hUW : U ⊓ Wᗮ = ⊥) :
    affinePBDW (0 : V) U W hUW = (linearPBDW U W hUW).toLinearMap.toAffineMap := by
  ext w; simp [affinePBDW_apply]

/-- Decomposition of observation-consistent affine maps: `A : W →ᵃ[ℝ] V` satisfies
`∀ w, W.orthogonalProjectionOnto (A w) = w` if and only if there exists `B : W →ᵃ[ℝ] Wᗮ` with
`∀ w, A w = (w : V) + (B w : V)`. -/
theorem forall_orthogonalProjectionOnto_eq_iff_exists_affineMap_orthogonal
    (W : Submodule ℝ V) [W.HasOrthogonalProjection] (A : W →ᵃ[ℝ] V) :
    (∀ w : W, W.orthogonalProjectionOnto (A w) = w) ↔
      ∃ B : W →ᵃ[ℝ] Wᗮ, ∀ w : W, A w = (w : V) + (B w : V) := by
  refine ⟨fun hA ↦ ⟨Wᗮ.orthogonalProjectionOnto.toLinearMap.toAffineMap.comp A, fun w ↦ ?_⟩, ?_⟩
  · have hproj : W.starProjection (A w) = (w : V) := congrArg Subtype.val (hA w)
    simp only [AffineMap.comp_apply, LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe,
      Submodule.coe_orthogonalProjectionOnto_apply, W.starProjection_orthogonal_val, ← hproj,
      add_sub_cancel]
  · rintro ⟨B, hB⟩ w; ext
    rw [W.coe_orthogonalProjectionOnto_apply, hB w, map_add, W.starProjection_eq_self_iff.mpr w.2,
      (W.starProjection_apply_eq_zero_iff).mpr (B w).2, add_zero]

/-- **Observation-lifting characterization of affine PBDW**: for a finite-dimensional
observation subspace `W`, an affine map `A : W →ᵃ[ℝ] V` satisfies
`∀ w, W.orthogonalProjectionOnto (A w) = w` if and only if `A` coincides with
`affinePBDW uBar U W hUW` for some offset `uBar : V` and finite-dimensional subspace `U ≤ V`
satisfying `U ⊓ Wᗮ = ⊥` and `Module.finrank ℝ U ≤ Module.finrank ℝ W`. -/
theorem forall_orthogonalProjectionOnto_eq_iff_exists_affinePBDW
    (W : Submodule ℝ V) [W.HasOrthogonalProjection] [Module.Finite ℝ W] (A : W →ᵃ[ℝ] V) :
    (∀ w : W, W.orthogonalProjectionOnto (A w) = w) ↔
      ∃ (uBar : V) (U : Submodule ℝ V) (_ : Module.Finite ℝ U) (hUW : U ⊓ Wᗮ = ⊥),
        Module.finrank ℝ U ≤ Module.finrank ℝ W ∧
          ∀ w : W, A w = affinePBDW uBar U W hUW w := by
  refine ⟨fun hA ↦ ?_, fun ⟨uBar, U, _, hUW, _, hA_eq⟩ w ↦ by
    rw [hA_eq w, orthogonalProjectionOnto_affinePBDW_apply]⟩
  let uBar : V := A 0
  have huBar_proj : W.orthogonalProjectionOnto uBar = 0 := hA 0
  let L : W →ₗ[ℝ] V := A.linear
  have hAw_eq : ∀ w : W, A w = uBar + L w := fun w ↦ by
    simpa [uBar, L, vadd_eq_add, add_comm] using A.map_vadd 0 w
  have hLw_proj : ∀ w : W, W.starProjection (L w) = (w : V) := fun w ↦ by
    have h1 : W.starProjection (A w) = (w : V) := congrArg Subtype.val (hA w)
    have h0 : W.starProjection uBar = 0 := by simpa using congrArg Subtype.val huBar_proj
    rwa [hAw_eq w, map_add, h0, zero_add] at h1
  let U : Submodule ℝ V := LinearMap.range L
  have hUW : U ⊓ Wᗮ = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨⟨w, rfl⟩, hxW⟩
    have hw_zero : w = 0 :=
      Subtype.ext ((hLw_proj w).symm.trans ((W.starProjection_apply_eq_zero_iff).mpr hxW))
    simp [hw_zero]
  refine ⟨uBar, U, inferInstance, hUW, Submodule.finrank_le_of_inf_orthogonal_eq_bot hUW,
    fun w ↦ ?_⟩
  have hLw_onto : W.orthogonalProjectionOnto (L w) = w := Subtype.ext (hLw_proj w)
  have hrepro : linearPBDW U W hUW w = L w := by
    conv_lhs => rw [← hLw_onto]
    exact linearPBDW_orthogonalProjectionOnto_of_mem_sup U W hUW (Submodule.mem_sup_left ⟨w, rfl⟩)
  rw [affinePBDW_apply, huBar_proj, sub_zero, hrepro, hAw_eq w]

/-! ### 4. Optimal Affine Recovery Benchmark and Unconditional Existence -/

/-- The optimal worst-case affine recovery error
$E_{\mathrm{wca}}^*(M, W) = \inf_{A : W \toᵃ[\mathbb{R}] V} E_{\mathrm{wc}}(A, M)$. -/
noncomputable def optimalAffineError (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    (M : Set V) : ℝ :=
  sInf ((fun A : W →ᵃ[ℝ] V ↦ worstCaseError W A M) '' Set.univ)

/-- Definitional unfolding of `OptimalRecovery.optimalAffineError`. -/
theorem optimalAffineError_def (W : Submodule ℝ V) [W.HasOrthogonalProjection] (M : Set V) :
    optimalAffineError W M =
      sInf ((fun A : W →ᵃ[ℝ] V ↦ worstCaseError W A M) '' Set.univ) := rfl

private lemma bddBelow_image_worstCaseError_affineMap (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] (M : Set V) :
    BddBelow ((fun A : W →ᵃ[ℝ] V ↦ worstCaseError W A M) '' Set.univ) :=
  ⟨0, by rintro _ ⟨A, _, rfl⟩; exact worstCaseError_nonneg W A M⟩

/-- The optimal affine recovery error is always nonnegative. -/
theorem optimalAffineError_nonneg (W : Submodule ℝ V) [W.HasOrthogonalProjection] (M : Set V) :
    0 ≤ optimalAffineError W M :=
  Real.sInf_nonneg fun _ ⟨A, _, hr⟩ ↦ hr ▸ worstCaseError_nonneg W A M

/-- `optimalAffineError W M` is bounded above by the worst-case error of every affine recovery map
`A : W →ᵃ[ℝ] V`. -/
theorem optimalAffineError_le_worstCaseError (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    (A : W →ᵃ[ℝ] V) (M : Set V) :
    optimalAffineError W M ≤ worstCaseError W A M :=
  csInf_le (bddBelow_image_worstCaseError_affineMap W M) ⟨A, Set.mem_univ A, rfl⟩

@[simp, grind =] theorem optimalAffineError_empty (W : Submodule ℝ V) [W.HasOrthogonalProjection] :
    optimalAffineError W (∅ : Set V) = 0 :=
  le_antisymm (by simpa using optimalAffineError_le_worstCaseError W (0 : W →ₗ[ℝ] V).toAffineMap ∅)
    (optimalAffineError_nonneg W ∅)

/-- When `W` is finite-dimensional and `M` is bounded, every affine map `A : W →ᵃ[ℝ] V` is
continuous and therefore has bounded pointwise recovery errors on `M`. -/
theorem bddAbove_worstCaseError_of_affineMap (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    [Module.Finite ℝ W] (A : W →ᵃ[ℝ] V) {M : Set V} (hbdd : Bornology.IsBounded M) :
    BddAbove ((fun u ↦ ‖u - A (W.orthogonalProjectionOnto u)‖) '' M) := by
  let L : W →L[ℝ] V := A.linear.toContinuousLinearMap
  obtain ⟨R, hR⟩ := hbdd.exists_norm_le
  refine ⟨R + ‖L‖ * max R 0 + ‖A 0‖, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have huR : ‖u‖ ≤ max R 0 := (hR u hu).trans (le_max_left R 0)
  have hAw : A (W.orthogonalProjectionOnto u) = L (W.orthogonalProjectionOnto u) + A 0 := by
    simpa [L, vadd_eq_add] using A.map_vadd 0 (W.orthogonalProjectionOnto u)
  have hLw : ‖L (W.orthogonalProjectionOnto u)‖ ≤ ‖L‖ * max R 0 := by
    refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
    rw [← Submodule.norm_coe, W.coe_orthogonalProjectionOnto_apply]
    exact (W.norm_starProjection_apply_le u).trans huR
  calc
    ‖u - A (W.orthogonalProjectionOnto u)‖ ≤ ‖u‖ + ‖A (W.orthogonalProjectionOnto u)‖ :=
      norm_sub_le _ _
    _ ≤ R + (‖L (W.orthogonalProjectionOnto u)‖ + ‖A 0‖) := by
      rw [hAw]; exact add_le_add (hR u hu) (norm_add_le _ _)
    _ ≤ R + ‖L‖ * max R 0 + ‖A 0‖ := by linarith

/-- For a finite-dimensional observation subspace `W` and bounded model class `M`, the nonlinear
optimal worst-case benchmark is bounded above by `optimalAffineError W M`. -/
theorem optimalWorstCaseError_le_optimalAffineError (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] [Module.Finite ℝ W] {M : Set V} (hbdd : Bornology.IsBounded M) :
    optimalWorstCaseError W M ≤ optimalAffineError W M := by
  rw [optimalAffineError_def]
  refine le_csInf (Set.univ_nonempty.image _) ?_
  rintro _ ⟨A, _, rfl⟩
  exact optimalWorstCaseError_le_worstCaseError W A (bddAbove_worstCaseError_of_affineMap W A hbdd)

/-- **Kolmogorov width lower bound for affine recovery maps**: when `W` is finite-dimensional and
`M` is bounded, every affine map `A : W →ᵃ[ℝ] V` satisfies
`Metric.kolmogorovWidth ℝ M (Module.finrank ℝ W + 1) ≤ worstCaseError W A M`. -/
theorem kolmogorovWidth_le_worstCaseError_affineMap (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] [Module.Finite ℝ W] (A : W →ᵃ[ℝ] V) {M : Set V}
    (hbdd : Bornology.IsBounded M) :
    Metric.kolmogorovWidth ℝ M (Module.finrank ℝ W + 1) ≤ worstCaseError W A M := by
  rcases Set.eq_empty_or_nonempty M with rfl | _
  · simp
  · let F : Submodule ℝ V := LinearMap.range A.linear ⊔ (ℝ ∙ A 0)
    have hspan_le : Module.finrank ℝ (ℝ ∙ A 0) ≤ 1 := by
      by_cases hA0 : A 0 = 0
      · rw [hA0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
      · rw [finrank_span_singleton hA0]
    have hfin : Module.finrank ℝ F ≤ Module.finrank ℝ W + 1 := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A.linear) (ℝ ∙ A 0)
      have hrange := LinearMap.finrank_range_le A.linear
      dsimp only [F]; omega
    have hrank : Module.rank ℝ F ≤ (Module.finrank ℝ W + 1 : ℕ) := by
      rw [← Module.finrank_eq_rank]; exact_mod_cast hfin
    have hA_bdd := bddAbove_worstCaseError_of_affineMap W A hbdd
    refine Metric.kolmogorovWidth_le_of_forall_infDist_le hrank (worstCaseError_nonneg W A M)
      fun u hu ↦ ?_
    have hAw_mem : A (W.orthogonalProjectionOnto u) ∈ F := by
      rw [show A (W.orthogonalProjectionOnto u) = A.linear (W.orthogonalProjectionOnto u) + A 0
        by simpa [vadd_eq_add] using A.map_vadd 0 (W.orthogonalProjectionOnto u)]
      exact Submodule.add_mem_sup ⟨W.orthogonalProjectionOnto u, rfl⟩
        (Submodule.subset_span (Set.mem_singleton _))
    exact (Metric.infDist_le_dist_of_mem hAw_mem).trans
      (by rw [dist_eq_norm]; exact norm_sub_le_worstCaseError W A hA_bdd hu)

/-- **Kolmogorov `(finrank W + 1)`-width barrier for optimal affine recovery**: when `W` is
finite-dimensional and `M` is bounded,
`Metric.kolmogorovWidth ℝ M (Module.finrank ℝ W + 1) ≤ optimalAffineError W M`. -/
theorem kolmogorovWidth_le_optimalAffineError (W : Submodule ℝ V)
    [W.HasOrthogonalProjection] [Module.Finite ℝ W] {M : Set V} (hbdd : Bornology.IsBounded M) :
    Metric.kolmogorovWidth ℝ M (Module.finrank ℝ W + 1) ≤ optimalAffineError W M := by
  rw [optimalAffineError_def]
  refine le_csInf (Set.univ_nonempty.image _) ?_
  rintro _ ⟨A, _, rfl⟩
  exact kolmogorovWidth_le_worstCaseError_affineMap W A hbdd

end AffinePBDW

section Existence

private lemma exists_le_of_isClosed_convex_isBounded_sublevel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : H → ℝ} {rStar : ℝ}
    (hclosed : ∀ d : ℝ, IsClosed {x : H | Φ x ≤ d})
    (hconv : ∀ d : ℝ, Convex ℝ {x : H | Φ x ≤ d})
    (hbdd : ∀ d : ℝ, Bornology.IsBounded {x : H | Φ x ≤ d})
    (hne : ∀ k : ℕ, ∃ x : H, Φ x ≤ rStar + 1 / ((k : ℝ) + 1)) :
    ∃ xStar : H, Φ xStar ≤ rStar := by
  let d_seq : ℕ → ℝ := fun k ↦ rStar + 1 / ((k : ℝ) + 1)
  let K_seq : ℕ → Set (WeakSpace ℝ H) := fun k ↦ toWeakSpace ℝ H '' {x : H | Φ x ≤ d_seq k}
  have hK_anti : ∀ k : ℕ, K_seq (k + 1) ⊆ K_seq k := fun k ↦
    Set.image_mono fun x (hx : Φ x ≤ d_seq (k + 1)) ↦ show Φ x ≤ d_seq k from hx.trans <| by
      dsimp only [d_seq]; push_cast; gcongr; linarith
  have hK_ne : ∀ k : ℕ, (K_seq k).Nonempty := fun k ↦ by
    obtain ⟨x, hx⟩ := hne k; exact ⟨_, Set.mem_image_of_mem _ hx⟩
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hK_compact : ∀ k : ℕ, IsCompact (K_seq k) := fun k ↦
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hrefl
      (hclosed (d_seq k)) (hconv (d_seq k)) (hbdd (d_seq k))
  obtain ⟨yStar, hyStar⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K_seq hK_anti hK_ne (hK_compact 0) fun k ↦ (hK_compact k).isClosed
  let xStar : H := (toWeakSpace ℝ H).symm yStar
  have hxStar_mem : ∀ k : ℕ, Φ xStar ≤ d_seq k := fun k ↦ by
    obtain ⟨x, hx, hx_eq⟩ := Set.mem_iInter.mp hyStar k
    have hxeq : x = xStar := by dsimp [xStar]; rw [← hx_eq, LinearEquiv.symm_apply_apply]
    rwa [← hxeq]
  have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨xStar, le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa [d_seq] using tendsto_const_nhds.add h0) hxStar_mem⟩

private lemma isClosed_and_convex_sublevel_of_forall_norm_sub_le {ι H E : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set ι} {Φ : H → ℝ} {z : ι → E} {T : ι → H →L[ℝ] E}
    (hΦ : ∀ (x : H) (d : ℝ), Φ x ≤ d ↔ ∀ u ∈ M, ‖z u - T u x‖ ≤ d) (d : ℝ) :
    IsClosed {x : H | Φ x ≤ d} ∧ Convex ℝ {x : H | Φ x ≤ d} := by
  refine ⟨?_, fun x hx y hy a c ha hc hac ↦ ?_⟩
  · rw [show {x : H | Φ x ≤ d} = ⋂ u ∈ M, {x : H | ‖z u - T u x‖ ≤ d} by ext x; simp [hΦ]]
    exact isClosed_biInter fun u _ ↦
      isClosed_le ((continuous_const.sub (T u).continuous).norm) continuous_const
  · rw [Set.mem_ofPred_eq, hΦ] at hx hy ⊢; intro u hu
    have hsplit : z u - T u (a • x + c • y) = a • (z u - T u x) + c • (z u - T u y) := by
      have hu1 : z u = a • z u + c • z u := by rw [← add_smul, hac, one_smul]
      conv_lhs => rw [hu1, map_add, map_smul, map_smul]
      rw [smul_sub, smul_sub]; abel
    calc
      ‖z u - T u (a • x + c • y)‖ ≤ ‖a • (z u - T u x)‖ + ‖c • (z u - T u y)‖ := by
        rw [hsplit]; exact norm_add_le _ _
      _ = a * ‖z u - T u x‖ + c * ‖z u - T u y‖ := by
        simp [norm_smul, abs_of_nonneg ha, abs_of_nonneg hc]
      _ ≤ a * d + c * d := add_le_add (mul_le_mul_of_nonneg_left (hx u hu) ha)
        (mul_le_mul_of_nonneg_left (hy u hu) hc)
      _ = d := by rw [← add_mul, hac, one_mul]

/-- **Unconditional existence of an optimal observation-consistent affine recovery map**: in any
real Hilbert space `V`, for any finite-dimensional observation subspace `W ≤ V` and any bounded
model class `M ⊆ V`, there exists an affine map `A : W →ᵃ[ℝ] V` satisfying
`∀ w : W, W.orthogonalProjectionOnto (A w) = w` and
`worstCaseError W A M = optimalAffineError W M`. -/
theorem exists_optimalAffineRecovery {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (W : Submodule ℝ V) [W.HasOrthogonalProjection] [Module.Finite ℝ W]
    {M : Set V} (hbdd : Bornology.IsBounded M) :
    ∃ A : W →ᵃ[ℝ] V,
      (∀ w : W, W.orthogonalProjectionOnto (A w) = w) ∧
        worstCaseError W A M = optimalAffineError W M := by
  classical
  rcases Set.eq_empty_or_nonempty M with rfl | ⟨u₀, hu₀⟩
  · exact ⟨W.subtypeL.toLinearMap.toAffineMap, fun w ↦ by ext; simp, by simp⟩
  · have hne : M.Nonempty := ⟨u₀, hu₀⟩
    obtain ⟨RM, hRM⟩ := hbdd.exists_norm_le
    have hRM_nonneg : 0 ≤ RM := (norm_nonneg u₀).trans (hRM u₀ hu₀)
    set w₀ : W := W.orthogonalProjectionOnto u₀
    let S_gen : Set W := (fun u ↦ W.orthogonalProjectionOnto u - w₀) '' M
    let W₀ : Submodule ℝ W := Submodule.span ℝ S_gen
    obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ S_gen
    have : Finite b := Cardinal.lt_aleph0_iff_finite.mp hb_li.lt_aleph0_of_finiteDimensional
    let _ : Fintype b := Fintype.ofFinite b
    have hspan_eq : Submodule.span ℝ (Set.range ((↑) : b → W)) = W₀ := by
      rw [Subtype.range_coe, hb_span]
    let bW₀ : Module.Basis b ℝ W₀ := (Module.Basis.span hb_li).map (LinearEquiv.ofEq _ _ hspan_eq)
    have hbW₀_coe : ∀ e : b, (bW₀ e : W) = (e : W) := fun e ↦ by simp [bW₀, Module.Basis.span_apply]
    have hex_ub : ∀ e : b, ∃ u ∈ M, W.orthogonalProjectionOnto u - w₀ = (e : W) := fun e ↦ by
      obtain ⟨u, huM, hu_eq⟩ := hb_sub e.2; exact ⟨u, huM, hu_eq⟩
    choose u_b hu_b_mem hu_b_eq using hex_ub
    have : CompleteSpace Wᗮ := W.isClosed_orthogonal.completeSpace_coe
    let H := PiLp 2 (fun _ : Option b ↦ Wᗮ)
    let B_lin : H → W →ₗ[ℝ] Wᗮ := fun x ↦
      (bW₀.constr ℝ fun e : b ↦ x (some e)).comp W₀.orthogonalProjectionOnto.toLinearMap
    let A_of : H → W →ᵃ[ℝ] V := fun x ↦
      AffineMap.mk (fun w ↦ (w : V) + ((x none + B_lin x (w - w₀) : Wᗮ) : V))
        (W.subtypeL.toLinearMap + Wᗮ.subtype.comp (B_lin x)) fun p v ↦ by
          change ((v + p : W) : V) + ((x none + B_lin x ((v + p) - w₀) : Wᗮ) : V) =
            ((v : V) + (B_lin x v : V)) + ((p : V) + ((x none + B_lin x (p - w₀) : Wᗮ) : V))
          rw [show v + p - w₀ = v + (p - w₀) by abel, map_add]; simp only [Submodule.coe_add]; abel
    have hA_of_lift : ∀ (x : H) (w : W), W.orthogonalProjectionOnto (A_of x w) = w := fun x w ↦ by
      ext; change W.starProjection ((w : V) + ((x none + B_lin x (w - w₀) : Wᗮ) : V)) = (w : V)
      rw [map_add, W.starProjection_eq_self_iff.mpr w.2,
        (W.starProjection_apply_eq_zero_iff).mpr (x none + B_lin x (w - w₀)).2, add_zero]
    let α : V → b → ℝ := fun u ↦
      bW₀.equivFun (W₀.orthogonalProjectionOnto (W.orthogonalProjectionOnto u - w₀))
    have hB_lin_eq : ∀ (x : H) (u : V),
        B_lin x (W.orthogonalProjectionOnto u - w₀) = ∑ e : b, α u e • x (some e) := fun x u ↦ by
      set y : W₀ := W₀.orthogonalProjectionOnto (W.orthogonalProjectionOnto u - w₀)
      change (bW₀.constr ℝ fun e : b ↦ x (some e)) y = _
      conv_lhs => rw [← bW₀.sum_equivFun y]
      simp [α, y, map_sum, map_smul]
    let T_u : V → H →L[ℝ] Wᗮ := fun u ↦
      PiLp.proj (p := 2) (fun _ : Option b ↦ Wᗮ) none +
        ∑ e : b, α u e • PiLp.proj (p := 2) (fun _ : Option b ↦ Wᗮ) (some e)
    have hTu_apply : ∀ (u : V) (x : H), T_u u x = x none + ∑ e : b, α u e • x (some e) :=
      fun u x ↦ by simp only [T_u, add_apply, sum_apply, smul_apply]; rfl
    let g_u : V → H → ℝ := fun u x ↦ ‖Wᗮ.orthogonalProjectionOnto u - T_u u x‖
    let Φ : H → ℝ := fun x ↦ worstCaseError W (A_of x) M
    have hΦ_le_iff : ∀ (x : H) (d : ℝ), Φ x ≤ d ↔ ∀ u ∈ M, g_u u x ≤ d := fun x d ↦ by
      rw [worstCaseError_le_iff W (A_of x) hne
        (bddAbove_worstCaseError_of_affineMap W (A_of x) hbdd)]
      refine forall₂_congr fun u _ ↦ ?_
      have hdiff : u - A_of x (W.orthogonalProjectionOnto u) =
          ((Wᗮ.orthogonalProjectionOnto u - T_u u x : Wᗮ) : V) := by
        rw [hTu_apply, ← hB_lin_eq x u]
        change u - ((W.orthogonalProjectionOnto u : V) +
          ((x none + B_lin x (W.orthogonalProjectionOnto u - w₀) : Wᗮ) : V)) = _
        rw [Submodule.coe_sub, W.coe_orthogonalProjectionOnto_apply,
          Wᗮ.coe_orthogonalProjectionOnto_apply, W.starProjection_orthogonal_val]; abel
      rw [hdiff, Submodule.norm_coe]
    have hcc := isClosed_and_convex_sublevel_of_forall_norm_sub_le hΦ_le_iff
    have hbdd_sub : ∀ d : ℝ, Bornology.IsBounded {x : H | Φ x ≤ d} := fun d ↦ by
      set C : ℝ := 2 * (max d 0 + RM)
      refine (Metric.isBounded_closedBall (x := (0 : H))
        (r := Real.sqrt (Fintype.card (Option b) * C ^ 2))).subset fun x hx ↦ ?_
      rw [Set.mem_ofPred_eq, hΦ_le_iff] at hx
      have hd_nonneg : 0 ≤ d := (norm_nonneg _).trans (hx u₀ hu₀)
      have hmax_d : max d 0 = d := max_eq_left hd_nonneg
      have horth_le : ∀ {u : V}, u ∈ M → ‖Wᗮ.orthogonalProjectionOnto u‖ ≤ RM := fun {u} hu ↦ by
        rw [← Submodule.norm_coe, Wᗮ.coe_orthogonalProjectionOnto_apply]
        exact (Wᗮ.norm_starProjection_apply_le u).trans (hRM u hu)
      have hx0 : ‖x none‖ ≤ d + RM := by
        have h := hx u₀ hu₀; dsimp only [g_u] at h
        rw [hTu_apply, show α u₀ = 0 by simp [α, w₀]] at h
        have hg0 : ‖Wᗮ.orthogonalProjectionOnto u₀ - x none‖ ≤ d := by simpa using h
        have htri := norm_sub_le (Wᗮ.orthogonalProjectionOnto u₀)
          (Wᗮ.orthogonalProjectionOnto u₀ - x none)
        rw [sub_sub_cancel] at htri; linarith [horth_le hu₀]
      have hxe : ∀ e : b, ‖x (some e)‖ ≤ C := fun e ↦ by
        have hmem_e : (e : W) ∈ W₀ := by
          change (e : W) ∈ Submodule.span ℝ S_gen; rw [← hb_span]; exact Submodule.subset_span e.2
        have honto_e : W₀.orthogonalProjectionOnto (W.orthogonalProjectionOnto (u_b e) - w₀) =
            bW₀ e := Subtype.ext <| by
          rw [W₀.coe_orthogonalProjectionOnto_apply, hu_b_eq e, hbW₀_coe e,
            W₀.starProjection_eq_self_iff.mpr hmem_e]
        have hsum_e : (∑ k : b, α (u_b e) k • x (some k)) = x (some e) := by
          dsimp only [α]; rw [honto_e]; simp
        have h := hx (u_b e) (hu_b_mem e); dsimp only [g_u] at h; rw [hTu_apply, hsum_e] at h
        have htri1 := norm_sub_le (Wᗮ.orthogonalProjectionOnto (u_b e) - x none)
          (Wᗮ.orthogonalProjectionOnto (u_b e) - (x none + x (some e)))
        rw [show (Wᗮ.orthogonalProjectionOnto (u_b e) - x none) -
          (Wᗮ.orthogonalProjectionOnto (u_b e) - (x none + x (some e))) = x (some e) by abel]
          at htri1
        have htri2 := norm_sub_le (Wᗮ.orthogonalProjectionOnto (u_b e)) (x none)
        dsimp only [C]; rw [hmax_d]; linarith [horth_le (hu_b_mem e)]
      have hcoord : ∀ j : Option b, ‖x j‖ ≤ C := by
        rintro (_ | e); · dsimp only [C]; rw [hmax_d]; linarith
        · exact hxe e
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ Fintype.card (Option b) * C ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord j) 2).trans_eq
          (by simp)
      exact (Real.sqrt_sq (norm_nonneg x)) ▸ Real.sqrt_le_sqrt hsq
    obtain ⟨xStar, hxStar⟩ := exists_le_of_isClosed_convex_isBounded_sublevel
      (rStar := optimalAffineError W M) (fun d ↦ (hcc d).1) (fun d ↦ (hcc d).2) hbdd_sub fun k ↦ by
        have hlt : sInf ((fun A : W →ᵃ[ℝ] V ↦ worstCaseError W A M) '' Set.univ) <
            optimalAffineError W M + 1 / ((k : ℝ) + 1) := by
          rw [← optimalAffineError_def]
          exact lt_add_of_pos_right _ (by positivity)
        obtain ⟨_, ⟨A, _, rfl⟩, hA_lt⟩ := exists_lt_of_csInf_lt (Set.univ_nonempty.image _) hlt
        let xA : H := WithLp.toLp 2 fun j ↦ match j with
          | none => Wᗮ.orthogonalProjectionOnto (A w₀)
          | some e => Wᗮ.orthogonalProjectionOnto (A.linear (e : W))
        refine ⟨xA, ((hΦ_le_iff xA _).mpr fun u hu ↦ ?_).trans hA_lt.le⟩
        set y : W₀ := W₀.orthogonalProjectionOnto (W.orthogonalProjectionOnto u - w₀)
        have hy_val : (y : W) = W.orthogonalProjectionOnto u - w₀ := by
          rw [W₀.coe_orthogonalProjectionOnto_apply,
            W₀.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨_, hu, rfl⟩)]
        have hdecomp : W.orthogonalProjectionOnto u - w₀ = ∑ e : b, α u e • (e : W) := by
          rw [← hy_val]
          simpa [α, y, map_sum, map_smul, hbW₀_coe] using
            congrArg W₀.subtype (bW₀.sum_equivFun y).symm
        have hsum_xA : (∑ e : b, α u e • xA (some e)) =
            Wᗮ.orthogonalProjectionOnto (A.linear (W.orthogonalProjectionOnto u - w₀)) := by
          conv_rhs => rw [hdecomp]; simp [xA, map_sum, map_smul]
        have hTA : T_u u xA = Wᗮ.orthogonalProjectionOnto (A (W.orthogonalProjectionOnto u)) := by
          have hAw : A (W.orthogonalProjectionOnto u) =
              A.linear (W.orthogonalProjectionOnto u - w₀) + A w₀ := by
            simpa [vadd_eq_add] using A.map_vadd w₀ (W.orthogonalProjectionOnto u - w₀)
          rw [hTu_apply, hsum_xA, hAw, map_add, add_comm]
        dsimp only [g_u]
        rw [hTA, ← map_sub, ← Submodule.norm_coe, Wᗮ.coe_orthogonalProjectionOnto_apply]
        exact (Wᗮ.norm_starProjection_apply_le _).trans (norm_sub_le_worstCaseError W A
          (bddAbove_worstCaseError_of_affineMap W A hbdd) hu)
    exact ⟨A_of xStar, hA_of_lift xStar,
      le_antisymm hxStar (optimalAffineError_le_worstCaseError W (A_of xStar) M)⟩

end Existence

end OptimalRecovery
