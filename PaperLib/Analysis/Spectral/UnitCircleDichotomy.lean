module

public import PaperLib.Analysis.Spectral.HolomorphicProjection
public import Mathlib.Analysis.Normed.Module.Complemented
public import Mathlib.Topology.Algebra.Module.Complement
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import PaperLib.Analysis.Spectral.RieszPerturbation
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-!
# Unit-Circle Spectral Dichotomy and Complementary Closed Subspaces

Spectral dichotomy with respect to the unit circle `Metric.sphere (0 : ℂ) 1` for bounded linear
operators on complex Banach spaces, together with Banach-space complementary-subspace geometry:

* Continuous projections `Submodule.projAlong` onto a closed subspace `M` along a closed complement
  `N` (reusing `Submodule.IsCompl.isTopCompl_of_isClosed` and `Submodule.projectionL`), graph
  characterization of all closed complements of `M`, quotient conjugacy of compressed operators
  on complementary subspaces for an `A`-invariant subspace `M`, and block-triangular spectral
  inclusion (`spectrum 𝕜 A ⊆ spectrum 𝕜 A_M ∪ spectrum 𝕜 A_N`).
* Unit-circle dichotomy `ContinuousLinearMap.IsUnitCircleDichotomous A` (`Disjoint (spectrum ℂ A)
  (Metric.sphere 0 1)`), conjugacy and unit-inverse invariance, circle Riesz spectral projection
  `unitCircleSpectralProj A`, direct-sum splitting into closed `A`-invariant stable and
  anti-stable subspaces `unitCircleStableSubspace` and `unitCircleAntiStableSubspace`, exact
  spectral characterization of `unitCircleStablePart` (`σ(A_s) = σ(A) ∩ B(0, 1)`) and
  `unitCircleAntiStablePart` (`σ(A_u) = σ(A) \ B(0, 1)`, invertibility with
  `σ(A_u⁻¹) ⊆ B(0, 1)`), and uniqueness of any closed invariant dichotomous splitting.
* Concrete non-degenerate positive, non-orthogonal upper-triangular, and negative sharpness
  witnesses on `EuclideanSpace ℂ (Fin 2)` under standard Lean axioms.
-/

public section

noncomputable section

open Complex Metric Set Topology TauCeti.Contour
open scoped Real InnerProductSpace

/-! ## Section 1: Closed Complementary Subspaces, Graph Characterization, and Conjugacy -/

namespace Submodule

section ProjAlong

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E]

/-- The continuous linear projection onto a closed subspace `M` along a closed complementary
subspace `N` in a Banach space `E`. -/
def projAlong (M N : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hMN : IsCompl M N) : E →L[𝕜] E :=
  M.projectionL N (Submodule.IsCompl.isTopCompl_of_isClosed hMN hM hN)

/-- Unfolding lemma for `Submodule.projAlong`. -/
theorem projAlong_def (M N : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hMN : IsCompl M N) :
    M.projAlong N hM hN hMN =
      M.projectionL N (Submodule.IsCompl.isTopCompl_of_isClosed hMN hM hN) := by
  rw [projAlong]

/-- Underlying linear map of `Submodule.projAlong`. -/
theorem toLinearMap_projAlong (M N : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hMN : IsCompl M N) :
    (M.projAlong N hM hN hMN : E →ₗ[𝕜] E) = M.projection N hMN := by
  rw [projAlong_def]; rfl

/-- Underlying function of `Submodule.projAlong`. -/
theorem coe_projAlong (M N : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hMN : IsCompl M N) :
    ⇑(M.projAlong N hM hN hMN) = M.projection N hMN := by
  rw [projAlong_def]; rfl

/-- Every value of `M.projAlong N hM hN hMN` lies in `M`. -/
theorem projAlong_apply_mem (M N : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hMN : IsCompl M N) (x : E) :
    M.projAlong N hM hN hMN x ∈ M := by
  rw [projAlong_def]
  exact Submodule.projectionL_apply_mem (Submodule.IsCompl.isTopCompl_of_isClosed hMN hM hN) x

/-- `M.projAlong N hM hN hMN` fixes every vector in `M`. -/
@[simp, grind =]
theorem projAlong_apply_left (M N : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hMN : IsCompl M N) (x : M) :
    M.projAlong N hM hN hMN x = x := by
  rw [projAlong_def]
  exact Submodule.projectionL_apply_left (Submodule.IsCompl.isTopCompl_of_isClosed hMN hM hN) x

/-- `M.projAlong N hM hN hMN` fixes any vector belonging to `M`. -/
theorem projAlong_apply_of_mem_left {M N : Submodule 𝕜 E} (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hMN : IsCompl M N) {x : E} (hx : x ∈ M) :
    M.projAlong N hM hN hMN x = x :=
  M.projAlong_apply_left N hM hN hMN ⟨x, hx⟩

/-- `M.projAlong N hM hN hMN` annihilates every vector in `N`. -/
@[simp, grind =]
theorem projAlong_apply_right (M N : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hMN : IsCompl M N) (x : N) :
    M.projAlong N hM hN hMN x = 0 := by
  rw [projAlong_def]
  exact Submodule.projectionL_apply_right (Submodule.IsCompl.isTopCompl_of_isClosed hMN hM hN) x

/-- `M.projAlong N hM hN hMN` annihilates any vector belonging to `N`. -/
theorem projAlong_apply_of_mem_right {M N : Submodule 𝕜 E} (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hMN : IsCompl M N) {x : E} (hx : x ∈ N) :
    M.projAlong N hM hN hMN x = 0 :=
  M.projAlong_apply_right N hM hN hMN ⟨x, hx⟩

/-- `M.projAlong N hM hN hMN x = 0` if and only if `x ∈ N`. -/
theorem projAlong_apply_eq_zero_iff (M N : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hMN : IsCompl M N) {x : E} :
    M.projAlong N hM hN hMN x = 0 ↔ x ∈ N := by
  rw [projAlong_def]
  exact Submodule.projectionL_apply_eq_zero_iff
    (Submodule.IsCompl.isTopCompl_of_isClosed hMN hM hN)

/-- `M.projAlong N hM hN hMN x = x` if and only if `x ∈ M`. -/
theorem projAlong_eq_self_iff (M N : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hMN : IsCompl M N) (x : E) :
    M.projAlong N hM hN hMN x = x ↔ x ∈ M := by
  rw [projAlong_def]
  exact Submodule.projectionL_eq_self_iff (Submodule.IsCompl.isTopCompl_of_isClosed hMN hM hN) x

/-- `M.projAlong N hM hN hMN` is idempotent. -/
@[simp]
theorem isIdempotentElem_projAlong (M N : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hMN : IsCompl M N) :
    IsIdempotentElem (M.projAlong N hM hN hMN) := by
  rw [projAlong_def]
  exact Submodule.isIdempotentElem_projectionL (Submodule.IsCompl.isTopCompl_of_isClosed hMN hM hN)

/-- Product idempotence `P * P = P` for `Submodule.projAlong`. -/
@[simp]
theorem projAlong_mul_self (M N : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hMN : IsCompl M N) :
    M.projAlong N hM hN hMN * M.projAlong N hM hN hMN = M.projAlong N hM hN hMN :=
  (isIdempotentElem_projAlong M N hM hN hMN).eq

/-- The range of `M.projAlong N hM hN hMN` equals `M`. -/
@[simp]
theorem range_projAlong (M N : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hMN : IsCompl M N) :
    LinearMap.range (M.projAlong N hM hN hMN).toLinearMap = M := by
  rw [projAlong_def]
  exact Submodule.range_projectionL (Submodule.IsCompl.isTopCompl_of_isClosed hMN hM hN)

/-- The kernel of `M.projAlong N hM hN hMN` equals `N`. -/
@[simp]
theorem ker_projAlong (M N : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hMN : IsCompl M N) :
    LinearMap.ker (M.projAlong N hM hN hMN).toLinearMap = N := by
  rw [projAlong_def]
  exact Submodule.ker_projectionL (Submodule.IsCompl.isTopCompl_of_isClosed hMN hM hN)

/-- The complementary projections onto `M` along `N` and onto `N` along `M` sum to the identity. -/
theorem projAlong_add_symm_eq_id (M N : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hMN : IsCompl M N) :
    M.projAlong N hM hN hMN + N.projAlong M hN hM hMN.symm = .id 𝕜 E := by
  ext x
  rw [_root_.add_apply, ContinuousLinearMap.id_apply, projAlong_def, projAlong_def]
  exact Submodule.projectionL_add_projectionL_eq_self
    (Submodule.IsCompl.isTopCompl_of_isClosed hMN hM hN) x

/-- Pointwise decomposition `M.projAlong N ... x + N.projAlong M ... x = x`. -/
theorem projAlong_add_symm_apply (M N : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hMN : IsCompl M N) (x : E) :
    M.projAlong N hM hN hMN x + N.projAlong M hN hM hMN.symm x = x := by
  simpa using DFunLike.congr_fun (projAlong_add_symm_eq_id M N hM hN hMN) x

/-- The complementary projection onto `N` along `M` equals `id - M.projAlong N ...`. -/
theorem projAlong_symm_eq_id_sub (M N : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hMN : IsCompl M N) :
    N.projAlong M hN hM hMN.symm = .id 𝕜 E - M.projAlong N hM hN hMN :=
  eq_sub_of_add_eq' (projAlong_add_symm_eq_id M N hM hN hMN)

/-- Any continuous idempotent operator with range `M` and kernel `N` equals
`M.projAlong N hM hN hMN`. -/
theorem projAlong_eq_of_isIdempotentElem {P : E →L[𝕜] E} (hP : IsIdempotentElem P)
    {M N : Submodule 𝕜 E} (hM : IsClosed (M : Set E)) (hN : IsClosed (N : Set E))
    (hMN : IsCompl M N) (hr : LinearMap.range P.toLinearMap = M)
    (hk : LinearMap.ker P.toLinearMap = N) :
    P = M.projAlong N hM hN hMN :=
  (ContinuousLinearMap.IsIdempotentElem.ext_iff hP (isIdempotentElem_projAlong M N hM hN hMN)).mpr
    ⟨hr.trans (range_projAlong M N hM hN hMN).symm, hk.trans (ker_projAlong M N hM hN hMN).symm⟩

end ProjAlong

section GraphCharacterization

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E]

/-- Given complementary closed subspaces `M` and `N` of a Banach space `E` and any continuous
linear map `Q : N →L[𝕜] M`, the graph subspace `range (M.subtypeL ∘L Q + N.subtypeL)` is closed
and complementary to `M`. -/
theorem isCompl_range_graphMap {M N : Submodule 𝕜 E} (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hMN : IsCompl M N) (Q : N →L[𝕜] M) :
    let N' := LinearMap.range (M.subtypeL ∘L Q + N.subtypeL).toLinearMap
    IsClosed (N' : Set E) ∧ IsCompl M N' := by
  intro N'
  have hTop : M.IsTopCompl N := Submodule.IsCompl.isTopCompl_of_isClosed hMN hM hN
  let ιQ : N →L[𝕜] E := M.subtypeL ∘L Q + N.subtypeL
  let πN : E →L[𝕜] N := N.projectionOntoL M hTop.symm
  have hleft : Function.LeftInverse πN ιQ := fun y ↦ by
    change πN ((Q y : E) + (y : E)) = y
    rw [map_add, Submodule.projectionOntoL_apply_right hTop.symm ⟨Q y, (Q y).2⟩, zero_add,
      Submodule.projectionOntoL_apply_left hTop.symm y]
  have hTopN'M : ιQ.range.IsTopCompl πN.ker :=
    ContinuousLinearMap.isTopCompl_range_ker_of_leftInverse ιQ πN hleft
  have hTopMN' : M.IsTopCompl N' := by
    rw [← Submodule.ker_projectionOntoL hTop.symm, isTopCompl_comm]
    exact hTopN'M
  exact ⟨hTopMN'.isClosed', hTopMN'.isCompl⟩

omit [CompleteSpace E] in
private lemma mem_range_graphMap_iff {M N : Submodule 𝕜 E} (Q : N →L[𝕜] M) (x : E) :
    x ∈ LinearMap.range (M.subtypeL ∘L Q + N.subtypeL).toLinearMap ↔
      ∃ y : N, (Q y : E) + (y : E) = x :=
  Iff.rfl

/-- **Graph characterization of complementary closed subspaces (set-graph form).** Given closed
complements `M` and `N` in a Banach space `E` and a closed subspace `N'`, `IsCompl M N'` holds if
and only if there exists a unique `Q : N →L[𝕜] M` whose graph `{Q y + y | y ∈ N}` equals `N'`. -/
theorem isCompl_iff_existsUnique_graph {M N : Submodule 𝕜 E} (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hMN : IsCompl M N) {N' : Submodule 𝕜 E}
    (hN' : IsClosed (N' : Set E)) :
    IsCompl M N' ↔
      ∃! Q : N →L[𝕜] M, (N' : Set E) = {x : E | ∃ y : N, (Q y : E) + (y : E) = x} := by
  have hTop : M.IsTopCompl N := Submodule.IsCompl.isTopCompl_of_isClosed hMN hM hN
  constructor
  · intro hMN'
    have hTop' : M.IsTopCompl N' := Submodule.IsCompl.isTopCompl_of_isClosed hMN' hM hN'
    let Q : N →L[𝕜] M := -(M.projectionOntoL N' hTop').comp N.subtypeL
    have hQ_mem : ∀ y : N, (Q y : E) + (y : E) =
        ((N'.projectionOntoL M hTop'.symm (y : E) : N') : E) := fun y ↦ by
      have hsum := M.projectionL_add_projectionL_eq_self hTop' (y : E)
      change (M.projectionOntoL N' hTop' (y : E) : E) +
          (N'.projectionOntoL M hTop'.symm (y : E) : E) = (y : E) at hsum
      change -(M.projectionOntoL N' hTop' (y : E) : E) + (y : E) = _
      conv_lhs => rhs; rw [← hsum]
      abel
    refine ⟨Q, ?_, ?_⟩
    · ext x
      simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
      constructor
      · intro hx
        let y : N := N.projectionOntoL M hTop.symm x
        refine ⟨y, ?_⟩
        have hsum := M.projAlong_add_symm_apply N hM hN hMN x
        have hy_sub_mem : (y : E) - x ∈ M := by
          have heq : (y : E) - x = -(M.projAlong N hM hN hMN x) := by
            have hy_eq : (y : E) = N.projAlong M hN hM hMN.symm x := by
              rw [Submodule.projAlong_def]; rfl
            exact eq_neg_of_add_eq_zero_left <| by
              calc ((y : E) - x) + M.projAlong N hM hN hMN x
                  = (M.projAlong N hM hN hMN x + (y : E)) - x := by abel
                _ = x - x := by rw [hy_eq, hsum]
                _ = 0 := sub_self x
          rw [heq]; exact M.neg_mem (M.projAlong_apply_mem N hM hN hMN x)
        have hPM_y : M.projectionOntoL N' hTop' (y : E) = ⟨(y : E) - x, hy_sub_mem⟩ := by
          have hdecomp : (y : E) = ((y : E) - x) + x := by abel
          conv_lhs => rw [hdecomp]
          rw [map_add, Submodule.projectionOntoL_apply_left hTop' ⟨(y : E) - x, hy_sub_mem⟩,
            Submodule.projectionOntoL_apply_right hTop' ⟨x, hx⟩, add_zero]
        change -(M.projectionOntoL N' hTop' (y : E) : E) + (y : E) = x
        rw [hPM_y]
        change -((y : E) - x) + (y : E) = x
        abel
      · rintro ⟨y, rfl⟩
        rw [hQ_mem y]
        exact (N'.projectionOntoL M hTop'.symm (y : E)).2
    · intro Q' hQ'
      apply ContinuousLinearMap.ext; intro y; apply Subtype.ext
      have hmem1 : (Q y : E) + (y : E) ∈ N' := by
        rw [hQ_mem y]; exact (N'.projectionOntoL M hTop'.symm (y : E)).2
      have hmem2 : (Q y : E) + (y : E) ∈ {x : E | ∃ y₀ : N, (Q' y₀ : E) + (y₀ : E) = x} := by
        rwa [← hQ']
      obtain ⟨y', hy'⟩ := hmem2
      have hdiff : ((Q' y' - Q y : M) : E) = ((y - y' : N) : E) := by
        simp only [Submodule.coe_sub]
        rw [sub_eq_sub_iff_add_eq_add]
        calc (Q' y' : E) + (y' : E) = (Q y : E) + (y : E) := hy'
          _ = (y : E) + (Q y : E) := add_comm _ _
      have hbot : ((y - y' : N) : E) ∈ M ⊓ N := ⟨hdiff ▸ (Q' y' - Q y).2, (y - y').2⟩
      rw [hMN.disjoint.eq_bot, Submodule.mem_bot] at hbot
      have hy_eq : y = y' := sub_eq_zero.mp (Subtype.ext hbot)
      subst hy_eq
      exact sub_eq_zero.mp (by rw [← Submodule.coe_sub]; exact hdiff.trans hbot)
  · rintro ⟨Q, hQ, -⟩
    have hN'_eq : N' = LinearMap.range (M.subtypeL ∘L Q + N.subtypeL).toLinearMap := by
      ext x; rw [mem_range_graphMap_iff]; exact Set.ext_iff.mp hQ x
    rw [hN'_eq]
    exact (isCompl_range_graphMap hM hN hMN Q).2

/-- **Graph characterization of complementary closed subspaces (range-map form).** -/
theorem isCompl_iff_existsUnique_range_graph {M N : Submodule 𝕜 E} (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hMN : IsCompl M N) {N' : Submodule 𝕜 E}
    (hN' : IsClosed (N' : Set E)) :
    IsCompl M N' ↔
      ∃! Q : N →L[𝕜] M, N' = LinearMap.range (M.subtypeL ∘L Q + N.subtypeL).toLinearMap := by
  have heq : ∀ Q : N →L[𝕜] M,
      ((N' : Set E) = {x : E | ∃ y : N, (Q y : E) + (y : E) = x}) ↔
      (N' = LinearMap.range (M.subtypeL ∘L Q + N.subtypeL).toLinearMap) := fun Q ↦ by
    simp only [SetLike.ext_iff, Set.ext_iff, SetLike.mem_coe, Set.mem_ofPred_eq,
      mem_range_graphMap_iff]
  rw [isCompl_iff_existsUnique_graph hM hN hMN hN']
  exact ⟨fun ⟨Q, h1, h2⟩ ↦ ⟨Q, (heq Q).mp h1, fun Q' h' ↦ h2 Q' ((heq Q').mpr h')⟩,
    fun ⟨Q, h1, h2⟩ ↦ ⟨Q, (heq Q).mpr h1, fun Q' h' ↦ h2 Q' ((heq Q').mp h')⟩⟩

/-- Explicit formula for the projection onto a graph complement `N' = range (M.subtypeL ∘L Q +
N.subtypeL)` along `M`. -/
theorem projAlong_graph_right {M N N' : Submodule 𝕜 E} (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hN' : IsClosed (N' : Set E)) (hMN : IsCompl M N)
    (hMN' : IsCompl M N') (Q : N →L[𝕜] M)
    (hQ : N' = LinearMap.range (M.subtypeL ∘L Q + N.subtypeL).toLinearMap) :
    N'.projAlong M hN' hM hMN'.symm =
      M.subtypeL ∘L Q ∘L
        N.projectionOntoL M (Submodule.IsCompl.isTopCompl_of_isClosed hMN hM hN).symm +
        N.projAlong M hN hM hMN.symm := by
  have hTop : M.IsTopCompl N := Submodule.IsCompl.isTopCompl_of_isClosed hMN hM hN
  let P_N' : E →L[𝕜] E :=
    M.subtypeL ∘L Q ∘L N.projectionOntoL M hTop.symm + N.projAlong M hN hM hMN.symm
  have hP_N'_apply : ∀ x : E, P_N' x =
      (Q (N.projectionOntoL M hTop.symm x) : E) + (N.projectionOntoL M hTop.symm x : E) :=
    fun _ ↦ rfl
  have hP_N'_idem : IsIdempotentElem P_N' := by
    ext x; change P_N' (P_N' x) = P_N' x
    have hπ : N.projectionOntoL M hTop.symm (P_N' x) = N.projectionOntoL M hTop.symm x := by
      rw [hP_N'_apply, map_add,
        Submodule.projectionOntoL_apply_right hTop.symm ⟨_, (Q _).2⟩, zero_add,
        Submodule.projectionOntoL_apply_left hTop.symm]
    rw [hP_N'_apply (P_N' x), hπ, ← hP_N'_apply x]
  have hr : LinearMap.range P_N'.toLinearMap = N' := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [hQ, mem_range_graphMap_iff]
      exact ⟨N.projectionOntoL M hTop.symm x, (hP_N'_apply x).symm⟩
    · intro x hx
      rw [hQ, mem_range_graphMap_iff] at hx
      obtain ⟨y, rfl⟩ := hx
      refine ⟨(Q y : E) + (y : E), ?_⟩
      change P_N' ((Q y : E) + (y : E)) = (Q y : E) + (y : E)
      have hπ : N.projectionOntoL M hTop.symm ((Q y : E) + (y : E)) = y := by
        rw [map_add, Submodule.projectionOntoL_apply_right hTop.symm ⟨Q y, (Q y).2⟩, zero_add,
          Submodule.projectionOntoL_apply_left hTop.symm y]
      rw [hP_N'_apply, hπ]
  have hk : LinearMap.ker P_N'.toLinearMap = M := by
    ext x; rw [LinearMap.mem_ker]; change P_N' x = 0 ↔ x ∈ M; rw [hP_N'_apply]
    constructor
    · intro h0
      have hbot : (N.projectionOntoL M hTop.symm x : E) ∈ M ⊓ N :=
        ⟨by
          have heq : (N.projectionOntoL M hTop.symm x : E) =
              -(Q (N.projectionOntoL M hTop.symm x) : E) := eq_neg_of_add_eq_zero_right h0
          rw [heq]; exact M.neg_mem (Q _).2,
        (N.projectionOntoL M hTop.symm x).2⟩
      rw [hMN.disjoint.eq_bot, Submodule.mem_bot] at hbot
      exact (Submodule.projectionOntoL_apply_eq_zero_iff hTop.symm).mp (Subtype.ext hbot)
    · intro hxM
      have hπ0 : N.projectionOntoL M hTop.symm x = 0 :=
        (Submodule.projectionOntoL_apply_eq_zero_iff hTop.symm).mpr hxM
      simp [hπ0]
  exact (projAlong_eq_of_isIdempotentElem hP_N'_idem hN' hM hMN'.symm hr hk).symm

/-- Explicit formula for the projection onto `M` along a graph complement
`N' = range (M.subtypeL ∘L Q + N.subtypeL)`. -/
theorem projAlong_graph_left {M N N' : Submodule 𝕜 E} (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hN' : IsClosed (N' : Set E)) (hMN : IsCompl M N)
    (hMN' : IsCompl M N') (Q : N →L[𝕜] M)
    (hQ : N' = LinearMap.range (M.subtypeL ∘L Q + N.subtypeL).toLinearMap) :
    M.projAlong N' hM hN' hMN' =
      M.projAlong N hM hN hMN -
        M.subtypeL ∘L Q ∘L
          N.projectionOntoL M (Submodule.IsCompl.isTopCompl_of_isClosed hMN hM hN).symm := by
  have h1 : M.projAlong N' hM hN' hMN' = .id 𝕜 E - N'.projAlong M hN' hM hMN'.symm :=
    eq_sub_of_add_eq (M.projAlong_add_symm_eq_id N' hM hN' hMN')
  rw [h1, projAlong_graph_right hM hN hN' hMN hMN' Q hQ,
    projAlong_symm_eq_id_sub M N hM hN hMN]
  abel

end GraphCharacterization

end Submodule

section QuotientConjugacy

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Conjugation by a continuous linear equivalence `e : E ≃L[𝕜] F` preserves the spectrum. -/
theorem ContinuousLinearEquiv.spectrum_conj (e : E ≃L[𝕜] F) (T : E →L[𝕜] E) :
    spectrum 𝕜 (e.conjContinuousAlgEquiv T) = spectrum 𝕜 T :=
  AlgEquiv.spectrum_eq e.conjContinuousAlgEquiv.toAlgEquiv T

/-- If `e : E ≃L[𝕜] F` intertwines `T : E →L[𝕜] E` and `S : F →L[𝕜] F` (`∀ x, e (T x) = S (e x)`),
then `spectrum 𝕜 S = spectrum 𝕜 T`. -/
theorem ContinuousLinearMap.spectrum_eq_of_conj (e : E ≃L[𝕜] F) {T : E →L[𝕜] E} {S : F →L[𝕜] F}
    (h : ∀ x : E, e (T x) = S (e x)) :
    spectrum 𝕜 S = spectrum 𝕜 T := by
  have hconj : e.conjContinuousAlgEquiv T = S := by
    ext y
    rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, h (e.symm y),
      e.apply_symm_apply]
  rw [← hconj]; exact e.spectrum_conj T

variable [CompleteSpace E]

/-- Given two closed complements `N` and `N'` of a closed subspace `M` in a Banach space `E`,
the canonical continuous linear equivalence `N ≃L[𝕜] N'` factored through `E ⧸ M`. -/
def Submodule.complEquiv (M N N' : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hN' : IsClosed (N' : Set E))
    (hMN : IsCompl M N) (hMN' : IsCompl M N') : N ≃L[𝕜] N' :=
  (M.quotientEquivOfIsTopCompl N (Submodule.IsCompl.isTopCompl_of_isClosed hMN hM hN)).symm.trans
    (M.quotientEquivOfIsTopCompl N' (Submodule.IsCompl.isTopCompl_of_isClosed hMN' hM hN'))

/-- Unfolding lemma for `Submodule.complEquiv`. -/
theorem Submodule.complEquiv_def (M N N' : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hN' : IsClosed (N' : Set E))
    (hMN : IsCompl M N) (hMN' : IsCompl M N') :
    M.complEquiv N N' hM hN hN' hMN hMN' =
      (M.quotientEquivOfIsTopCompl N
          (Submodule.IsCompl.isTopCompl_of_isClosed hMN hM hN)).symm.trans
        (M.quotientEquivOfIsTopCompl N'
          (Submodule.IsCompl.isTopCompl_of_isClosed hMN' hM hN')) := by
  rw [Submodule.complEquiv]

/-- Pointwise evaluation of `Submodule.complEquiv` in the ambient Banach space `E`. -/
@[simp, grind =]
theorem Submodule.coe_complEquiv_apply (M N N' : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hN' : IsClosed (N' : Set E))
    (hMN : IsCompl M N) (hMN' : IsCompl M N') (y : N) :
    ((M.complEquiv N N' hM hN hN' hMN hMN' y : N') : E) =
      N'.projAlong M hN' hM hMN'.symm (y : E) := by
  rw [Submodule.complEquiv_def, ContinuousLinearEquiv.trans_apply,
    Submodule.quotientEquivOfIsTopCompl_symm_apply, Submodule.mkQ_apply,
    Submodule.quotientEquivOfIsTopCompl_apply_mk, Submodule.projAlong_def]
  rfl

/-- Inverse evaluation of `Submodule.complEquiv` in the ambient Banach space `E`. -/
@[simp, grind =]
theorem Submodule.coe_symm_complEquiv_apply (M N N' : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    (hN : IsClosed (N : Set E)) (hN' : IsClosed (N' : Set E))
    (hMN : IsCompl M N) (hMN' : IsCompl M N') (y' : N') :
    (((M.complEquiv N N' hM hN hN' hMN hMN').symm y' : N) : E) =
      N.projAlong M hN hM hMN.symm (y' : E) := by
  rw [Submodule.complEquiv_def, ContinuousLinearEquiv.symm_trans_apply,
    ContinuousLinearEquiv.symm_symm, Submodule.quotientEquivOfIsTopCompl_symm_apply,
    Submodule.mkQ_apply, Submodule.quotientEquivOfIsTopCompl_apply_mk, Submodule.projAlong_def]
  rfl

/-- **Quotient conjugacy for invariant subspaces.** If `M` is `A`-invariant and `N, N'` are closed
complements of `M`, then `M.complEquiv N N'` intertwines the compressed operators `(P ∘L A)|_N`
and `(P' ∘L A)|_{N'}`. -/
theorem ContinuousLinearMap.complProj_conj_eq {A : E →L[𝕜] E} {M N N' : Submodule 𝕜 E}
    (hM : IsClosed (M : Set E)) (hN : IsClosed (N : Set E)) (hN' : IsClosed (N' : Set E))
    (hMN : IsCompl M N) (hMN' : IsCompl M N') (hMA : ∀ x ∈ M, A x ∈ M) :
    let P := N.projAlong M hN hM hMN.symm
    let P' := N'.projAlong M hN' hM hMN'.symm
    let hPN : ∀ y ∈ N, (P ∘L A) y ∈ N := fun y _ ↦ N.projAlong_apply_mem M hN hM hMN.symm (A y)
    let hPN' : ∀ y ∈ N', (P' ∘L A) y ∈ N' := fun y _ ↦
      N'.projAlong_apply_mem M hN' hM hMN'.symm (A y)
    let e := M.complEquiv N N' hM hN hN' hMN hMN'
    ∀ y : N, e (((P ∘L A).restrict hPN) y) = ((P' ∘L A).restrict hPN') (e y) := by
  intro P P' hPN hPN' e y
  refine Subtype.ext ?_
  rw [Submodule.coe_complEquiv_apply, coe_restrict_apply, coe_restrict_apply, comp_apply,
    comp_apply, Submodule.coe_complEquiv_apply]
  have hy_sub : (y : E) - P' (y : E) ∈ M := by
    have hsum := M.projAlong_add_symm_apply N' hM hN' hMN' (y : E)
    have heq : (y : E) - P' (y : E) = M.projAlong N' hM hN' hMN' (y : E) := by
      conv_lhs => lhs; rw [← hsum]
      abel
    rw [heq]; exact M.projAlong_apply_mem N' hM hN' hMN' (y : E)
  have hAy_sub : A (y : E) - P (A (y : E)) ∈ M := by
    have hsum := M.projAlong_add_symm_apply N hM hN hMN (A (y : E))
    have heq : A (y : E) - P (A (y : E)) = M.projAlong N hM hN hMN (A (y : E)) := by
      conv_lhs => lhs; rw [← hsum]
      abel
    rw [heq]; exact M.projAlong_apply_mem N hM hN hMN (A (y : E))
  have h1 : P' (P (A (y : E))) = P' (A (y : E)) := by
    have h0 := N'.projAlong_apply_of_mem_right hN' hM hMN'.symm hAy_sub
    change P' (A (y : E) - P (A (y : E))) = 0 at h0
    rw [map_sub, sub_eq_zero] at h0; exact h0.symm
  have h2 : P' (A (P' (y : E))) = P' (A (y : E)) := by
    have h0 := N'.projAlong_apply_of_mem_right hN' hM hMN'.symm (hMA _ hy_sub)
    change P' (A ((y : E) - P' (y : E))) = 0 at h0
    rw [map_sub, map_sub, sub_eq_zero] at h0; exact h0.symm
  exact h1.trans h2.symm

/-- **Spectral invariance of compressed operators across closed complements of an invariant
subspace.** -/
theorem ContinuousLinearMap.spectrum_restrict_projAlong_eq {A : E →L[𝕜] E}
    {M N N' : Submodule 𝕜 E} (hM : IsClosed (M : Set E)) (hN : IsClosed (N : Set E))
    (hN' : IsClosed (N' : Set E)) (hMN : IsCompl M N) (hMN' : IsCompl M N')
    (hMA : ∀ x ∈ M, A x ∈ M) :
    let P := N.projAlong M hN hM hMN.symm
    let P' := N'.projAlong M hN' hM hMN'.symm
    let hPN : ∀ y ∈ N, (P ∘L A) y ∈ N := fun y _ ↦ N.projAlong_apply_mem M hN hM hMN.symm (A y)
    let hPN' : ∀ y ∈ N', (P' ∘L A) y ∈ N' := fun y _ ↦
      N'.projAlong_apply_mem M hN' hM hMN'.symm (A y)
    spectrum 𝕜 ((P' ∘L A).restrict hPN') = spectrum 𝕜 ((P ∘L A).restrict hPN) :=
  ContinuousLinearMap.spectrum_eq_of_conj (M.complEquiv N N' hM hN hN' hMN hMN')
    (ContinuousLinearMap.complProj_conj_eq hM hN hN' hMN hMN' hMA)

end QuotientConjugacy

section BlockTriangularSpectrum

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E]

/-- **Block-triangular resolvent theorem.** If `M` is closed and `A`-invariant with closed
complement `N`, and `z` lies in the resolvent sets of both `A|_M` and `(P_N ∘L A)|_N`, then
`z ∈ resolventSet 𝕜 A`. -/
theorem ContinuousLinearMap.mem_resolventSet_of_invariant_compl {A : E →L[𝕜] E}
    {M N : Submodule 𝕜 E} (hM : IsClosed (M : Set E)) (hN : IsClosed (N : Set E))
    (hMN : IsCompl M N) (hMA : ∀ x ∈ M, A x ∈ M) {z : 𝕜}
    (hzM : z ∈ resolventSet 𝕜 (A.restrict hMA))
    (hzN : z ∈ resolventSet 𝕜 ((N.projAlong M hN hM hMN.symm ∘L A).restrict
      (p := N) (q := N) fun y _ ↦ N.projAlong_apply_mem M hN hM hMN.symm (A y))) :
    z ∈ resolventSet 𝕜 A := by
  have hTop : M.IsTopCompl N := Submodule.IsCompl.isTopCompl_of_isClosed hMN hM hN
  let A_M : M →L[𝕜] M := A.restrict hMA
  let P_N : E →L[𝕜] E := N.projAlong M hN hM hMN.symm
  let A_N : N →L[𝕜] N := (P_N ∘L A).restrict (p := N) (q := N)
    fun y _ ↦ N.projAlong_apply_mem M hN hM hMN.symm (A y)
  let B : N →L[𝕜] M := (M.projectionOntoL N hTop).comp (A.comp N.subtypeL)
  let e : (M × N) ≃L[𝕜] E := M.prodEquivOfIsTopCompl N hTop
  let R_M : M →L[𝕜] M := ((hzM.unit⁻¹ : (M →L[𝕜] M)ˣ) : M →L[𝕜] M)
  let R_N : N →L[𝕜] N := ((hzN.unit⁻¹ : (N →L[𝕜] N)ˣ) : N →L[𝕜] N)
  let Rprod : (M × N) →L[𝕜] (M × N) :=
    (R_M.comp (ContinuousLinearMap.fst 𝕜 M N) +
      (R_M.comp B).comp (R_N.comp (ContinuousLinearMap.snd 𝕜 M N))).prod
      (R_N.comp (ContinuousLinearMap.snd 𝕜 M N))
  let R : E →L[𝕜] E := e.toContinuousLinearMap ∘L Rprod ∘L e.symm.toContinuousLinearMap
  have hRM_eq : ∀ u : M, z • u - A_M u = (algebraMap 𝕜 (M →L[𝕜] M) z - A_M) u := fun u ↦ by
    rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
  have hRM_r : ∀ u : M, z • R_M u - A_M (R_M u) = u := fun u ↦ by
    have h := DFunLike.congr_fun hzM.mul_val_inv u
    rw [mul_apply_eq_comp, one_apply_eq_self] at h; exact (hRM_eq (R_M u)).trans h
  have hRM_l : ∀ u : M, R_M (z • u - A_M u) = u := fun u ↦ by
    have h := DFunLike.congr_fun hzM.val_inv_mul u
    rw [mul_apply_eq_comp, one_apply_eq_self] at h; rw [hRM_eq u]; exact h
  have hRN_eq : ∀ v : N, z • v - A_N v = (algebraMap 𝕜 (N →L[𝕜] N) z - A_N) v := fun v ↦ by
    rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
  have hRN_r : ∀ v : N, z • R_N v - A_N (R_N v) = v := fun v ↦ by
    have h := DFunLike.congr_fun hzN.mul_val_inv v
    rw [mul_apply_eq_comp, one_apply_eq_self] at h; exact (hRN_eq (R_N v)).trans h
  have hRN_l : ∀ v : N, R_N (z • v - A_N v) = v := fun v ↦ by
    have h := DFunLike.congr_fun hzN.val_inv_mul v
    rw [mul_apply_eq_comp, one_apply_eq_self] at h; rw [hRN_eq v]; exact h
  have hB_eq : ∀ v : N, (B v : E) + (A_N v : E) = A (v : E) := fun v ↦
    M.projAlong_add_symm_apply N hM hN hMN (A (v : E))
  have hT_prod : ∀ u : M, ∀ v : N,
      (algebraMap 𝕜 (E →L[𝕜] E) z - A) (e (u, v)) =
        e (z • u - A_M u - B v, z • v - A_N v) := fun u v ↦ by
    rw [Submodule.prodEquivOfIsTopCompl_apply, Submodule.prodEquivOfIsTopCompl_apply]
    change z • ((u : E) + (v : E)) - A ((u : E) + (v : E)) =
      ((z • u - A_M u - B v : M) : E) + ((z • v - A_N v : N) : E)
    rw [smul_add, map_add, Submodule.coe_sub, Submodule.coe_sub, Submodule.coe_sub,
      Submodule.coe_smul, Submodule.coe_smul, ContinuousLinearMap.coe_restrict_apply,
      eq_sub_of_add_eq (hB_eq v)]
    abel
  have hR_prod : ∀ u : M, ∀ v : N,
      R (e (u, v)) = e (R_M u + R_M (B (R_N v)), R_N v) := fun u v ↦ by
    change e (Rprod (e.symm (e (u, v)))) = _; rw [e.symm_apply_apply]; rfl
  have hmul_right : (algebraMap 𝕜 (E →L[𝕜] E) z - A) * R = 1 := by
    ext x; obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x
    change (algebraMap 𝕜 (E →L[𝕜] E) z - A) (R (e (u, v))) = e (u, v)
    rw [hR_prod, hT_prod]
    refine congrArg e (Prod.ext ?_ (hRN_r v))
    rw [smul_add, map_add]
    calc z • R_M u + z • R_M (B (R_N v)) - (A_M (R_M u) + A_M (R_M (B (R_N v)))) - B (R_N v)
        = (z • R_M u - A_M (R_M u)) +
          (z • R_M (B (R_N v)) - A_M (R_M (B (R_N v)))) - B (R_N v) := by abel
      _ = u + B (R_N v) - B (R_N v) := by rw [hRM_r u, hRM_r (B (R_N v))]
      _ = u := add_sub_cancel_right u _
  have hmul_left : R * (algebraMap 𝕜 (E →L[𝕜] E) z - A) = 1 := by
    ext x; obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x
    change R ((algebraMap 𝕜 (E →L[𝕜] E) z - A) (e (u, v))) = e (u, v)
    rw [hT_prod, hR_prod]
    refine congrArg e (Prod.ext ?_ (hRN_l v))
    rw [hRN_l v, ← map_add]
    have hadd : (z • u - A_M u - B v) + B v = z • u - A_M u := by abel
    rw [hadd]; exact hRM_l u
  exact ⟨⟨algebraMap 𝕜 (E →L[𝕜] E) z - A, R, hmul_right, hmul_left⟩, rfl⟩

/-- **Block-triangular spectral inclusion.** If `M` is closed and `A`-invariant with closed
complement `N`, then `spectrum 𝕜 A ⊆ spectrum 𝕜 A_M ∪ spectrum 𝕜 A_N`. -/
theorem ContinuousLinearMap.spectrum_subset_union_of_invariant_compl {A : E →L[𝕜] E}
    {M N : Submodule 𝕜 E} (hM : IsClosed (M : Set E)) (hN : IsClosed (N : Set E))
    (hMN : IsCompl M N) (hMA : ∀ x ∈ M, A x ∈ M) :
    spectrum 𝕜 A ⊆
      spectrum 𝕜 (A.restrict hMA) ∪
      spectrum 𝕜 ((N.projAlong M hN hM hMN.symm ∘L A).restrict
        (p := N) (q := N) fun y _ ↦ N.projAlong_apply_mem M hN hM hMN.symm (A y)) := by
  intro z hz; by_contra hnot; rw [Set.mem_union, not_or] at hnot
  exact hz (ContinuousLinearMap.mem_resolventSet_of_invariant_compl hM hN hMN hMA
    (spectrum.mem_resolventSet_iff.mpr (spectrum.notMem_iff.mp hnot.1))
    (spectrum.mem_resolventSet_iff.mpr (spectrum.notMem_iff.mp hnot.2)))

end BlockTriangularSpectrum

/-! ## Section 2: Unit-Circle Dichotomy, Riesz Splitting, and Uniqueness -/

namespace ContinuousLinearMap

section DichotomyDef

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A bounded operator `A : E →L[ℂ] E` satisfies the **unit-circle dichotomy** if its spectrum is
disjoint from the unit circle `Metric.sphere (0 : ℂ) 1`. -/
def IsUnitCircleDichotomous (A : E →L[ℂ] E) : Prop :=
  Disjoint (spectrum ℂ A) (Metric.sphere (0 : ℂ) 1)

/-- Definitional equality for `ContinuousLinearMap.IsUnitCircleDichotomous`. -/
theorem isUnitCircleDichotomous_def (A : E →L[ℂ] E) :
    A.IsUnitCircleDichotomous = Disjoint (spectrum ℂ A) (Metric.sphere (0 : ℂ) 1) := by
  rw [IsUnitCircleDichotomous]

/-- Unfolding characterization of `ContinuousLinearMap.IsUnitCircleDichotomous`. -/
@[simp, grind =]
theorem isUnitCircleDichotomous_iff (A : E →L[ℂ] E) :
    A.IsUnitCircleDichotomous ↔ Disjoint (spectrum ℂ A) (Metric.sphere (0 : ℂ) 1) := by
  rw [isUnitCircleDichotomous_def]

/-- `A` is unit-circle dichotomous iff the unit circle lies in `resolventSet ℂ A`. -/
theorem isUnitCircleDichotomous_iff_sphere_subset_resolventSet (A : E →L[ℂ] E) :
    A.IsUnitCircleDichotomous ↔ Metric.sphere (0 : ℂ) 1 ⊆ resolventSet ℂ A := by
  rw [isUnitCircleDichotomous_iff]; exact Set.disjoint_compl_left_iff_subset

/-- Topological conjugacy preserves unit-circle dichotomy. -/
theorem IsUnitCircleDichotomous.conj (e : E ≃L[ℂ] F) {A : E →L[ℂ] E}
    (hA : A.IsUnitCircleDichotomous) :
    (e.conjContinuousAlgEquiv A).IsUnitCircleDichotomous := by
  rwa [isUnitCircleDichotomous_iff, e.spectrum_conj]

/-- Conjugacy invariance of `IsUnitCircleDichotomous` as an equivalence. -/
theorem isUnitCircleDichotomous_conj_iff (e : E ≃L[ℂ] F) (A : E →L[ℂ] E) :
    (e.conjContinuousAlgEquiv A).IsUnitCircleDichotomous ↔ A.IsUnitCircleDichotomous := by
  rw [isUnitCircleDichotomous_iff, isUnitCircleDichotomous_iff, e.spectrum_conj]

/-- An invertible operator `u` satisfies the unit-circle dichotomy if and only if `u⁻¹` does. -/
theorem IsUnitCircleDichotomous.inv_iff (u : (E →L[ℂ] E)ˣ) :
    IsUnitCircleDichotomous (u : E →L[ℂ] E) ↔ IsUnitCircleDichotomous (↑u⁻¹ : E →L[ℂ] E) := by
  rw [isUnitCircleDichotomous_iff, isUnitCircleDichotomous_iff, ← spectrum.map_inv u,
    Set.disjoint_left, Set.disjoint_left]
  have hsph_inv : ∀ w ∈ Metric.sphere (0 : ℂ) 1, w⁻¹ ∈ Metric.sphere (0 : ℂ) 1 := fun w hw ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hw ⊢
    rw [norm_inv, hw, inv_one]
  refine ⟨fun h z hz hsph ↦ h hz (hsph_inv z hsph), fun h z hz hsph ↦ @h z⁻¹ ?_ (hsph_inv z hsph)⟩
  simpa only [Set.mem_inv, inv_inv] using hz

/-- **Block-triangular unit-circle dichotomy transfer.** If `M` is closed and `A`-invariant with
closed complement `N`, and both `A|_M` and `(P_N ∘L A)|_N` have spectra disjoint from the unit
circle, then `A` is unit-circle dichotomous. -/
theorem isUnitCircleDichotomous_of_invariant_compl [CompleteSpace E] {A : E →L[ℂ] E}
    {M N : Submodule ℂ E} (hM : IsClosed (M : Set E)) (hN : IsClosed (N : Set E))
    (hMN : IsCompl M N) (hMA : ∀ x ∈ M, A x ∈ M)
    (hdM : Disjoint (spectrum ℂ (A.restrict hMA)) (Metric.sphere (0 : ℂ) 1))
    (hdN : Disjoint (spectrum ℂ ((N.projAlong M hN hM hMN.symm ∘L A).restrict
      (p := N) (q := N) fun y _ ↦ N.projAlong_apply_mem M hN hM hMN.symm (A y)))
      (Metric.sphere (0 : ℂ) 1)) :
    A.IsUnitCircleDichotomous := by
  rw [isUnitCircleDichotomous_iff]
  exact (hdM.union_left hdN).mono_left
    (spectrum_subset_union_of_invariant_compl hM hN hMN hMA)

end DichotomyDef

section SpectralSplitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **unit-circle spectral projection** `A.circleRieszProjection 0 1` associated with `A`. -/
def unitCircleSpectralProj (A : E →L[ℂ] E) : E →L[ℂ] E :=
  A.circleRieszProjection 0 1

/-- Unfolding lemma for `ContinuousLinearMap.unitCircleSpectralProj`. -/
theorem unitCircleSpectralProj_def (A : E →L[ℂ] E) :
    A.unitCircleSpectralProj = A.circleRieszProjection 0 1 := by
  rw [unitCircleSpectralProj]

/-- The **stable spectral subspace** `range (A.unitCircleSpectralProj)`. -/
def unitCircleStableSubspace (A : E →L[ℂ] E) : Submodule ℂ E :=
  LinearMap.range A.unitCircleSpectralProj.toLinearMap

/-- Unfolding lemma for `ContinuousLinearMap.unitCircleStableSubspace`. -/
theorem unitCircleStableSubspace_def (A : E →L[ℂ] E) :
    A.unitCircleStableSubspace = LinearMap.range A.unitCircleSpectralProj.toLinearMap := by
  rw [unitCircleStableSubspace]

/-- The **anti-stable spectral subspace** `ker (A.unitCircleSpectralProj)`. -/
def unitCircleAntiStableSubspace (A : E →L[ℂ] E) : Submodule ℂ E :=
  LinearMap.ker A.unitCircleSpectralProj.toLinearMap

/-- Unfolding lemma for `ContinuousLinearMap.unitCircleAntiStableSubspace`. -/
theorem unitCircleAntiStableSubspace_def (A : E →L[ℂ] E) :
    A.unitCircleAntiStableSubspace = LinearMap.ker A.unitCircleSpectralProj.toLinearMap := by
  rw [unitCircleAntiStableSubspace]

/-- Membership in `A.unitCircleAntiStableSubspace` means annihilation by the spectral projection. -/
@[simp, grind =]
theorem mem_unitCircleAntiStableSubspace_iff (A : E →L[ℂ] E) {x : E} :
    x ∈ A.unitCircleAntiStableSubspace ↔ A.unitCircleSpectralProj x = 0 := by
  rw [unitCircleAntiStableSubspace_def, LinearMap.mem_ker]
  rfl

/-- Identification of `unitCircleSpectralProj A` with the Dunford–Riesz projection along
`TauCeti.Contour.circleCycle 0 1`. -/
theorem unitCircleSpectralProj_eq_rieszProjection {A : E →L[ℂ] E}
    (hA : A.IsUnitCircleDichotomous) :
    A.unitCircleSpectralProj =
      (A.toLinearMap.toPMap ⊤).rieszProjection (circleCycle 0 1) := by
  rw [unitCircleSpectralProj_def]
  exact circleRieszProjection_eq_rieszProjection zero_le_one
    ((isUnitCircleDichotomous_iff_sphere_subset_resolventSet A).mp hA)

/-- The kernel `A.unitCircleAntiStableSubspace` is always closed. -/
theorem isClosed_unitCircleAntiStableSubspace (A : E →L[ℂ] E) :
    IsClosed (A.unitCircleAntiStableSubspace : Set E) := by
  rw [unitCircleAntiStableSubspace_def]
  exact A.unitCircleSpectralProj.isClosed_ker

variable [CompleteSpace E]

private lemma isSpectralCycle_circleCycle_of_sphere_subset {T : E →L[ℂ] E} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hres : Metric.sphere c R ⊆ resolventSet ℂ T) :
    (T.toLinearMap.toPMap ⊤).IsSpectralCycle
      (spectrum ℂ T ∩ Metric.ball c R) (circleCycle c R) := by
  have hcl : Metric.closedBall c R ∩ spectrum ℂ T = spectrum ℂ T ∩ Metric.ball c R := by
    ext z
    refine ⟨fun ⟨hcb, hsp⟩ ↦ ⟨hsp, Metric.mem_ball.mpr
      (lt_of_le_of_ne (Metric.mem_closedBall.mp hcb) fun heq ↦
        (spectrum.mem_iff.mp hsp) (hres (Metric.mem_sphere.mpr heq)))⟩,
      fun ⟨hsp, hb⟩ ↦ ⟨Metric.ball_subset_closedBall hb, hsp⟩⟩
  have hspec_closed : IsClosed (spectrum ℂ T) := spectrum.isClosed T
  have hsdiff : spectrum ℂ T \ (spectrum ℂ T ∩ Metric.ball c R) =
      spectrum ℂ T ∩ (Metric.ball c R)ᶜ := by ext z; simp [and_comm]
  refine ⟨?_, ?_, hcl ▸ (isCompact_closedBall c R).inter_right hspec_closed, ?_,
    fun w hw ↦ Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (Metric.mem_ball.mp hw.2), ?_⟩
  · rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hR]
    exact fun z hz ↦ (mem_resolventSet_toPMap_top_iff _ _).mpr (hres hz)
  · rw [spectrum_toPMap_top]; exact inter_subset_left
  · rw [spectrum_toPMap_top, hsdiff]
    exact hspec_closed.inter Metric.isOpen_ball.isClosed_compl
  · intro w hw
    rw [spectrum_toPMap_top] at hw
    have hnot : w ∉ Metric.closedBall c R := fun hcb ↦ hw.2 (hcl ▸ ⟨hcb, hw.1⟩)
    exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR.le
      (not_le.mp (by simpa [Metric.mem_closedBall] using hnot))

/-- When `A` satisfies the unit-circle dichotomy, `circleCycle 0 1` is a spectral cycle for
`spectrum ℂ A ∩ Metric.ball 0 1`. -/
theorem isSpectralCycle_unitCircle {A : E →L[ℂ] E} (hA : A.IsUnitCircleDichotomous) :
    (A.toLinearMap.toPMap ⊤).IsSpectralCycle
      (spectrum ℂ A ∩ Metric.ball (0 : ℂ) 1) (circleCycle 0 1) :=
  isSpectralCycle_circleCycle_of_sphere_subset zero_lt_one
    ((isUnitCircleDichotomous_iff_sphere_subset_resolventSet A).mp hA)

/-- Product idempotence `P * P = P` of the unit-circle spectral projection. -/
theorem unitCircleSpectralProj_mul_self {A : E →L[ℂ] E} (hA : A.IsUnitCircleDichotomous) :
    A.unitCircleSpectralProj * A.unitCircleSpectralProj = A.unitCircleSpectralProj := by
  rw [unitCircleSpectralProj_def]
  exact circleRieszProjection_mul_self zero_lt_one
    ((isUnitCircleDichotomous_iff_sphere_subset_resolventSet A).mp hA)

/-- Idempotence of the unit-circle spectral projection. -/
theorem isIdempotentElem_unitCircleSpectralProj {A : E →L[ℂ] E}
    (hA : A.IsUnitCircleDichotomous) :
    IsIdempotentElem A.unitCircleSpectralProj :=
  unitCircleSpectralProj_mul_self hA

/-- Pointwise idempotence `P (P x) = P x` of the unit-circle spectral projection. -/
theorem unitCircleSpectralProj_apply_idem {A : E →L[ℂ] E} (hA : A.IsUnitCircleDichotomous)
    (x : E) :
    A.unitCircleSpectralProj (A.unitCircleSpectralProj x) = A.unitCircleSpectralProj x :=
  DFunLike.congr_fun (unitCircleSpectralProj_mul_self hA) x

/-- Membership in `A.unitCircleStableSubspace` holds iff `A.unitCircleSpectralProj x = x`. -/
theorem mem_unitCircleStableSubspace_iff {A : E →L[ℂ] E} (hA : A.IsUnitCircleDichotomous)
    {x : E} :
    x ∈ A.unitCircleStableSubspace ↔ A.unitCircleSpectralProj x = x := by
  rw [unitCircleStableSubspace_def]
  constructor
  · rintro ⟨y, rfl⟩; exact unitCircleSpectralProj_apply_idem hA y
  · intro hx; exact ⟨x, hx⟩

/-- Commutation of the unit-circle spectral projection with `A`: `P * A = A * P`. -/
theorem unitCircleSpectralProj_mul_comm {A : E →L[ℂ] E} (hA : A.IsUnitCircleDichotomous) :
    A.unitCircleSpectralProj * A = A * A.unitCircleSpectralProj := by
  rw [unitCircleSpectralProj_def]
  exact circleRieszProjection_mul_comm zero_lt_one
    ((isUnitCircleDichotomous_iff_sphere_subset_resolventSet A).mp hA)

/-- When `A` is unit-circle dichotomous, `A.unitCircleStableSubspace` is closed. -/
theorem isClosed_unitCircleStableSubspace {A : E →L[ℂ] E} (hA : A.IsUnitCircleDichotomous) :
    IsClosed (A.unitCircleStableSubspace : Set E) := by
  rw [unitCircleStableSubspace_def]
  exact ContinuousLinearMap.IsIdempotentElem.isClosed_range
    (isIdempotentElem_unitCircleSpectralProj hA)

/-- The stable and anti-stable spectral subspaces are algebraically complementary. -/
theorem isCompl_unitCircleSubspaces {A : E →L[ℂ] E} (hA : A.IsUnitCircleDichotomous) :
    IsCompl A.unitCircleStableSubspace A.unitCircleAntiStableSubspace := by
  rw [unitCircleStableSubspace_def, unitCircleAntiStableSubspace_def]
  exact (ContinuousLinearMap.IsIdempotentElem.isTopCompl
    (isIdempotentElem_unitCircleSpectralProj hA)).isCompl

/-- The stable and anti-stable spectral subspaces are topologically complementary. -/
theorem isTopCompl_unitCircleSubspaces {A : E →L[ℂ] E} (hA : A.IsUnitCircleDichotomous) :
    Submodule.IsTopCompl A.unitCircleStableSubspace A.unitCircleAntiStableSubspace := by
  rw [unitCircleStableSubspace_def, unitCircleAntiStableSubspace_def]
  exact ContinuousLinearMap.IsIdempotentElem.isTopCompl
    (isIdempotentElem_unitCircleSpectralProj hA)

/-- `A` maps `A.unitCircleStableSubspace` into itself. -/
theorem mapsTo_unitCircleStableSubspace {A : E →L[ℂ] E} (hA : A.IsUnitCircleDichotomous) :
    ∀ x ∈ A.unitCircleStableSubspace, A x ∈ A.unitCircleStableSubspace := by
  intro x hx
  rw [mem_unitCircleStableSubspace_iff hA] at hx ⊢
  calc A.unitCircleSpectralProj (A x)
      = (A.unitCircleSpectralProj * A) x := rfl
    _ = (A * A.unitCircleSpectralProj) x := by rw [unitCircleSpectralProj_mul_comm hA]
    _ = A (A.unitCircleSpectralProj x) := rfl
    _ = A x := by rw [hx]

/-- `A` maps `A.unitCircleAntiStableSubspace` into itself. -/
theorem mapsTo_unitCircleAntiStableSubspace {A : E →L[ℂ] E} (hA : A.IsUnitCircleDichotomous) :
    ∀ x ∈ A.unitCircleAntiStableSubspace, A x ∈ A.unitCircleAntiStableSubspace := by
  intro x hx
  rw [mem_unitCircleAntiStableSubspace_iff] at hx ⊢
  calc A.unitCircleSpectralProj (A x)
      = (A.unitCircleSpectralProj * A) x := rfl
    _ = (A * A.unitCircleSpectralProj) x := by rw [unitCircleSpectralProj_mul_comm hA]
    _ = A (A.unitCircleSpectralProj x) := rfl
    _ = A 0 := by rw [hx]
    _ = 0 := A.map_zero

/-- The **stable part** of a unit-circle dichotomous operator `A`, obtained by restricting `A` to
`A.unitCircleStableSubspace`. -/
def unitCircleStablePart {A : E →L[ℂ] E} (hA : A.IsUnitCircleDichotomous) :
    A.unitCircleStableSubspace →L[ℂ] A.unitCircleStableSubspace :=
  A.restrict (mapsTo_unitCircleStableSubspace hA)

/-- Unfolding lemma for `ContinuousLinearMap.unitCircleStablePart`. -/
theorem unitCircleStablePart_def {A : E →L[ℂ] E} (hA : A.IsUnitCircleDichotomous) :
    unitCircleStablePart hA = A.restrict (mapsTo_unitCircleStableSubspace hA) := by
  rw [unitCircleStablePart]

/-- Ambient evaluation of `ContinuousLinearMap.unitCircleStablePart`. -/
@[simp, grind =]
theorem coe_unitCircleStablePart_apply {A : E →L[ℂ] E} (hA : A.IsUnitCircleDichotomous)
    (x : A.unitCircleStableSubspace) :
    (unitCircleStablePart hA x : E) = A (x : E) := by
  rw [unitCircleStablePart_def]; rfl

/-- The **anti-stable part** of a unit-circle dichotomous operator `A`, obtained by restricting `A`
to `A.unitCircleAntiStableSubspace`. -/
def unitCircleAntiStablePart {A : E →L[ℂ] E} (hA : A.IsUnitCircleDichotomous) :
    A.unitCircleAntiStableSubspace →L[ℂ] A.unitCircleAntiStableSubspace :=
  A.restrict (mapsTo_unitCircleAntiStableSubspace hA)

/-- Unfolding lemma for `ContinuousLinearMap.unitCircleAntiStablePart`. -/
theorem unitCircleAntiStablePart_def {A : E →L[ℂ] E} (hA : A.IsUnitCircleDichotomous) :
    unitCircleAntiStablePart hA = A.restrict (mapsTo_unitCircleAntiStableSubspace hA) := by
  rw [unitCircleAntiStablePart]

/-- Ambient evaluation of `ContinuousLinearMap.unitCircleAntiStablePart`. -/
@[simp, grind =]
theorem coe_unitCircleAntiStablePart_apply {A : E →L[ℂ] E} (hA : A.IsUnitCircleDichotomous)
    (x : A.unitCircleAntiStableSubspace) :
    (unitCircleAntiStablePart hA x : E) = A (x : E) := by
  rw [unitCircleAntiStablePart_def]; rfl

/-- **Spectrum of the stable part.** `spectrum ℂ (unitCircleStablePart hA) = spectrum ℂ A ∩
Metric.ball 0 1`. -/
theorem spectrum_unitCircleStablePart {A : E →L[ℂ] E} (hA : A.IsUnitCircleDichotomous) :
    spectrum ℂ (unitCircleStablePart hA) = spectrum ℂ A ∩ Metric.ball (0 : ℂ) 1 := by
  have hC := isSpectralCycle_unitCircle hA
  have hP := unitCircleSpectralProj_eq_rieszProjection hA
  have hsub : A.unitCircleStableSubspace =
      LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection (circleCycle 0 1)).toLinearMap := by
    rw [unitCircleStableSubspace_def, hP]
  let e := ContinuousLinearEquiv.ofEq _ _ hsub
  have hconj : ∀ x : A.unitCircleStableSubspace,
      e (unitCircleStablePart hA x) = LinearPMap.spectralPartOnRange hC (e x) := fun x ↦ by
    apply Subtype.ext
    change (unitCircleStablePart hA x : E) = (LinearPMap.spectralPartOnRange hC (e x) : E)
    rw [coe_unitCircleStablePart_apply, LinearPMap.coe_spectralPartOnRange_apply]
    rfl
  rw [← spectrum_eq_of_conj e hconj]
  exact LinearPMap.spectrum_spectralPartOnRange hC

/-- Every spectral value of the stable part lies strictly inside the open unit disk. -/
theorem spectrum_unitCircleStablePart_subset_ball {A : E →L[ℂ] E}
    (hA : A.IsUnitCircleDichotomous) :
    spectrum ℂ (unitCircleStablePart hA) ⊆ Metric.ball (0 : ℂ) 1 := by
  rw [spectrum_unitCircleStablePart hA]
  exact inter_subset_right

/-- **Spectrum of the anti-stable part.** `spectrum ℂ (unitCircleAntiStablePart hA) =
spectrum ℂ A \ Metric.ball 0 1`. -/
theorem spectrum_unitCircleAntiStablePart {A : E →L[ℂ] E} (hA : A.IsUnitCircleDichotomous) :
    spectrum ℂ (unitCircleAntiStablePart hA) = spectrum ℂ A \ Metric.ball (0 : ℂ) 1 := by
  have hC := isSpectralCycle_unitCircle hA
  have hP := unitCircleSpectralProj_eq_rieszProjection hA
  have hsub : A.unitCircleAntiStableSubspace =
      LinearMap.ker ((A.toLinearMap.toPMap ⊤).rieszProjection (circleCycle 0 1)).toLinearMap := by
    rw [unitCircleAntiStableSubspace_def, hP]
  let e := ContinuousLinearEquiv.ofEq _ _ hsub
  let N_R := LinearMap.ker ((A.toLinearMap.toPMap ⊤).rieszProjection (circleCycle 0 1)).toLinearMap
  have hinv := LinearPMap.isInvariant_ker_rieszProjection hC.isIn_resolventSet
  let A_N : N_R →L[ℂ] N_R := (A.comp N_R.subtypeL).codRestrict N_R fun x ↦
    hinv.apply_mem ⟨(x : E), Submodule.mem_top⟩ x.2
  have hAN_eq : A_N.toLinearMap.toPMap ⊤ = LinearPMap.spectralPartOnKer hC.isIn_resolventSet := by
    refine LinearPMap.ext ?_ fun x _ hy ↦ Subtype.ext ?_
    · ext u
      change u ∈ (⊤ : Submodule ℂ N_R) ↔
        u ∈ (LinearPMap.spectralPartOnKer hC.isIn_resolventSet).domain
      rw [LinearPMap.mem_spectralPartOnKer_domain]
      exact ⟨fun _ ↦ ⟨⟩, fun _ ↦ ⟨⟩⟩
    · change (A_N x : E) = ((LinearPMap.spectralPartOnKer hC.isIn_resolventSet ⟨x, hy⟩ : N_R) : E)
      rw [LinearPMap.coe_spectralPartOnKer_apply]
      rfl
  have hconj : ∀ x : A.unitCircleAntiStableSubspace,
      e (unitCircleAntiStablePart hA x) = A_N (e x) := fun x ↦ by
    apply Subtype.ext
    change (unitCircleAntiStablePart hA x : E) = A (x : E)
    rw [coe_unitCircleAntiStablePart_apply]
  rw [← spectrum_eq_of_conj e hconj, ← spectrum_toPMap_top, hAN_eq,
    LinearPMap.spectrum_spectralPartOnKer hC, spectrum_toPMap_top]
  ext z
  simp only [mem_sdiff, mem_inter_iff]
  tauto

/-- Every spectral value of the anti-stable part lies strictly outside the closed unit disk. -/
theorem spectrum_unitCircleAntiStablePart_subset_compl_closedBall {A : E →L[ℂ] E}
    (hA : A.IsUnitCircleDichotomous) :
    spectrum ℂ (unitCircleAntiStablePart hA) ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ := by
  intro z hz hcb
  rw [spectrum_unitCircleAntiStablePart hA, Set.mem_sdiff, Metric.mem_ball, dist_zero_right,
    not_lt] at hz
  rw [Metric.mem_closedBall, dist_zero_right] at hcb
  have hnorm : ‖z‖ = 1 := le_antisymm hcb hz.2
  exact Set.disjoint_left.mp ((isUnitCircleDichotomous_iff A).mp hA) hz.1
    (by simpa [Metric.mem_sphere, dist_zero_right] using hnorm)

/-- The anti-stable part `unitCircleAntiStablePart hA` is invertible. -/
theorem isUnit_unitCircleAntiStablePart {A : E →L[ℂ] E} (hA : A.IsUnitCircleDichotomous) :
    IsUnit (unitCircleAntiStablePart hA) := by
  have h0_not_mem : (0 : ℂ) ∉ spectrum ℂ (unitCircleAntiStablePart hA) := fun h0 ↦
    (spectrum_unitCircleAntiStablePart_subset_compl_closedBall hA h0)
      (Metric.mem_closedBall_self zero_le_one)
  rw [spectrum.mem_iff, not_not, map_zero, zero_sub, IsUnit.neg_iff] at h0_not_mem
  exact h0_not_mem

/-- **Exact spectrum of the inverse anti-stable part:**
`spectrum ℂ (A_u⁻¹) = (·⁻¹) '' (spectrum ℂ A \ Metric.ball 0 1)`. -/
theorem spectrum_inv_unitCircleAntiStablePart {A : E →L[ℂ] E} (hA : A.IsUnitCircleDichotomous) :
    spectrum ℂ (((isUnit_unitCircleAntiStablePart hA).unit⁻¹ :
        (A.unitCircleAntiStableSubspace →L[ℂ] A.unitCircleAntiStableSubspace)ˣ) :
        A.unitCircleAntiStableSubspace →L[ℂ] A.unitCircleAntiStableSubspace) =
      (·⁻¹) '' (spectrum ℂ A \ Metric.ball (0 : ℂ) 1) := by
  let u := (isUnit_unitCircleAntiStablePart hA).unit
  rw [← spectrum.map_inv u, IsUnit.unit_spec, spectrum_unitCircleAntiStablePart hA]
  ext z; simp only [Set.mem_inv, Set.mem_image]
  exact ⟨fun hz ↦ ⟨z⁻¹, hz, inv_inv z⟩, fun ⟨w, hw, hwz⟩ ↦ by simpa only [← hwz, inv_inv] using hw⟩

/-- Every spectral value of `(unitCircleAntiStablePart hA)⁻¹` lies in the open unit disk. -/
theorem spectrum_inv_unitCircleAntiStablePart_subset_ball {A : E →L[ℂ] E}
    (hA : A.IsUnitCircleDichotomous) :
    spectrum ℂ (((isUnit_unitCircleAntiStablePart hA).unit⁻¹ :
        (A.unitCircleAntiStableSubspace →L[ℂ] A.unitCircleAntiStableSubspace)ˣ) :
        A.unitCircleAntiStableSubspace →L[ℂ] A.unitCircleAntiStableSubspace) ⊆
      Metric.ball (0 : ℂ) 1 := by
  intro w hw
  rw [spectrum_inv_unitCircleAntiStablePart hA] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  have hz_out : z ∉ Metric.closedBall (0 : ℂ) 1 := by
    have hz' : z ∈ spectrum ℂ (unitCircleAntiStablePart hA) := by
      rwa [spectrum_unitCircleAntiStablePart hA]
    exact spectrum_unitCircleAntiStablePart_subset_compl_closedBall hA hz'
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz_out
  rw [Metric.mem_ball, dist_zero_right, norm_inv]
  exact inv_lt_one_of_one_lt₀ hz_out

end SpectralSplitting

section SplittingUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private lemma spectrum_subset_compl_closedBall_of_unit_inv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {B : F →L[ℂ] F} (hB_unit : IsUnit B)
    (hB_inv : spectrum ℂ ((hB_unit.unit⁻¹ : (F →L[ℂ] F)ˣ) : F →L[ℂ] F) ⊆ Metric.ball (0 : ℂ) 1) :
    spectrum ℂ B ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ := by
  intro z hz hcb
  have hz' : z ∈ spectrum ℂ (hB_unit.unit : F →L[ℂ] F) := by simpa only [IsUnit.unit_spec] using hz
  have hne : z ≠ 0 := spectrum.ne_zero_of_mem_of_unit hz'
  have hzinv : z⁻¹ ∈ spectrum ℂ ((hB_unit.unit⁻¹ : (F →L[ℂ] F)ˣ) : F →L[ℂ] F) := by
    rw [← spectrum.map_inv hB_unit.unit, IsUnit.unit_spec]
    simpa only [Set.mem_inv, inv_inv] using hz
  have hball := hB_inv hzinv
  rw [Metric.mem_ball, dist_zero_right, norm_inv] at hball
  rw [Metric.mem_closedBall, dist_zero_right] at hcb
  have hlt : 1 < ‖z‖ :=
    (inv_lt_one_iff₀.mp hball).resolve_left (not_le_of_gt (norm_pos_iff.mpr hne))
  linarith

/-- **Existence of unit-circle dichotomy from an invariant dichotomous splitting.** -/
theorem isUnitCircleDichotomous_of_splitting {A : E →L[ℂ] E} {M N : Submodule ℂ E}
    (hM_cl : IsClosed (M : Set E)) (hN_cl : IsClosed (N : Set E)) (hMN : IsCompl M N)
    (hM : ∀ x ∈ M, A x ∈ M) (hN : ∀ x ∈ N, A x ∈ N)
    (hM_spec : spectrum ℂ (A.restrict hM) ⊆ Metric.ball (0 : ℂ) 1)
    (hN_unit : IsUnit (A.restrict hN))
    (hN_spec : spectrum ℂ ((hN_unit.unit⁻¹ : (N →L[ℂ] N)ˣ) : N →L[ℂ] N) ⊆
      Metric.ball (0 : ℂ) 1) :
    A.IsUnitCircleDichotomous := by
  let P_N := N.projAlong M hN_cl hM_cl hMN.symm
  have hPN : ∀ y ∈ N, (P_N ∘L A) y ∈ N := fun y _ ↦
    N.projAlong_apply_mem M hN_cl hM_cl hMN.symm (A y)
  have hAN_eq : (P_N ∘L A).restrict (p := N) (q := N) hPN = A.restrict hN := by
    ext y; change P_N (A (y : E)) = A (y : E)
    exact N.projAlong_apply_of_mem_left hN_cl hM_cl hMN.symm (hN (y : E) y.2)
  have hdM : Disjoint (spectrum ℂ (A.restrict hM)) (Metric.sphere (0 : ℂ) 1) :=
    Set.disjoint_left.mpr fun z hz hsph ↦
      (Metric.mem_ball.mp (hM_spec hz)).ne (Metric.mem_sphere.mp hsph)
  have hN_out : spectrum ℂ (A.restrict hN) ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ :=
    spectrum_subset_compl_closedBall_of_unit_inv hN_unit hN_spec
  have hdN : Disjoint (spectrum ℂ ((P_N ∘L A).restrict (p := N) (q := N) hPN))
      (Metric.sphere (0 : ℂ) 1) := by
    rw [hAN_eq]
    exact Set.disjoint_left.mpr fun z hz hsph ↦ hN_out hz (Metric.sphere_subset_closedBall hsph)
  exact isUnitCircleDichotomous_of_invariant_compl hM_cl hN_cl hMN hM hdM hdN

omit [CompleteSpace E] in
private lemma resolvent_subtype_eq_of_mapsTo {A : E →L[ℂ] E} {M : Submodule ℂ E}
    (hM : ∀ x ∈ M, A x ∈ M) {z : ℂ} (hz : z ∈ resolventSet ℂ A)
    (hzM : z ∈ resolventSet ℂ (A.restrict hM)) (u : M) :
    _root_.resolvent A z (u : E) = (_root_.resolvent (A.restrict hM) z u : E) := by
  have hmul_A : _root_.resolvent A z * (algebraMap ℂ (E →L[ℂ] E) z - A) = 1 := by
    rw [spectrum.resolvent_eq hz]; exact hz.val_inv_mul
  have hmul_M : (algebraMap ℂ (M →L[ℂ] M) z - A.restrict hM) *
      _root_.resolvent (A.restrict hM) z = 1 := by
    rw [spectrum.resolvent_eq hzM]; exact hzM.mul_val_inv
  have hval : (algebraMap ℂ (E →L[ℂ] E) z - A)
      ((_root_.resolvent (A.restrict hM) z u : M) : E) = (u : E) := by
    have hM_val := congrArg (fun v : M ↦ (v : E)) (DFunLike.congr_fun hmul_M u)
    change z • ((_root_.resolvent (A.restrict hM) z u : M) : E) -
        A ((_root_.resolvent (A.restrict hM) z u : M) : E) = (u : E)
    simpa [mul_apply_eq_comp] using hM_val
  have hleft := congrArg (fun x : E ↦ _root_.resolvent A z x) hval
  have h1 := DFunLike.congr_fun hmul_A ((_root_.resolvent (A.restrict hM) z u : M) : E)
  change _root_.resolvent A z ((algebraMap ℂ (E →L[ℂ] E) z - A)
    ((_root_.resolvent (A.restrict hM) z u : M) : E)) =
    ((_root_.resolvent (A.restrict hM) z u : M) : E) at h1
  exact (h1.symm.trans hleft).symm

private lemma rieszProjection_circle_eq_one_of_spectrum_subset_ball {M : Type*}
    [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M] {T : M →L[ℂ] M}
    (hT : spectrum ℂ T ⊆ Metric.ball (0 : ℂ) 1) :
    (T.toLinearMap.toPMap ⊤).rieszProjection (circleCycle 0 1) = 1 := by
  have hres : Metric.sphere (0 : ℂ) 1 ⊆ resolventSet ℂ T := fun z hz ↦
    spectrum.mem_resolventSet_iff.mpr (spectrum.notMem_iff.mp fun hspec ↦
      (Metric.mem_ball.mp (hT hspec)).ne (Metric.mem_sphere.mp hz))
  have hsc := isSpectralCycle_circleCycle_of_sphere_subset zero_lt_one hres
  rw [Set.inter_eq_left.mpr hT] at hsc
  exact ContinuousLinearMap.rieszProjection_spectrum_eq_one hsc

private lemma rieszProjection_circle_eq_zero_of_spectrum_subset_compl_closedBall {N : Type*}
    [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N] {T : N →L[ℂ] N}
    (hT : spectrum ℂ T ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ) :
    (T.toLinearMap.toPMap ⊤).rieszProjection (circleCycle 0 1) = 0 := by
  have hres : Metric.sphere (0 : ℂ) 1 ⊆ resolventSet ℂ T := fun z hz ↦
    spectrum.mem_resolventSet_iff.mpr (spectrum.notMem_iff.mp fun hspec ↦
      hT hspec (Metric.sphere_subset_closedBall hz))
  have hCD : (circleCycle 0 1).IsIn (resolventSet ℂ T) := by
    rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos zero_lt_one]; exact hres
  have hwind : ∀ z ∈ spectrum ℂ T, Cycle.windingNumber z (circleCycle 0 1) = 0 := fun z hz ↦ by
    have hz_out := hT hz
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz_out
    exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist zero_le_one
      (by simpa [dist_zero_right] using hz_out)
  exact ContinuousLinearMap.rieszProjection_eq_zero_of_windingNumber_eq_zero hCD hwind

private lemma unitCircleSpectralProj_apply_of_mapsTo {A : E →L[ℂ] E}
    (hA : A.IsUnitCircleDichotomous) {M : Submodule ℂ E} (hM_cl : IsClosed (M : Set E))
    (hM : ∀ x ∈ M, A x ∈ M) (hM_res : Metric.sphere (0 : ℂ) 1 ⊆ resolventSet ℂ (A.restrict hM))
    (u : M) :
    A.unitCircleSpectralProj (u : E) =
      (((A.restrict hM).toLinearMap.toPMap ⊤).rieszProjection (circleCycle 0 1) u : E) := by
  have : CompleteSpace M := hM_cl.completeSpace_coe
  have hresA : Metric.sphere (0 : ℂ) 1 ⊆ resolventSet ℂ A :=
    (isUnitCircleDichotomous_iff_sphere_subset_resolventSet A).mp hA
  have hcontA : ContinuousOn (_root_.resolvent A) (Cycle.trace (circleCycle 0 1)) := by
    rw [Cycle.trace_circleCycle, abs_of_pos zero_lt_one]
    exact ((A.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono fun z hz ↦
      (mem_resolventSet_toPMap_top_iff A z).mpr (hresA hz)).congr
      fun _ hz ↦ (resolvent_toPMap_top A (hresA hz)).symm
  have hcontM :
      ContinuousOn (_root_.resolvent (A.restrict hM)) (Cycle.trace (circleCycle 0 1)) := by
    rw [Cycle.trace_circleCycle, abs_of_pos zero_lt_one]
    exact (((A.restrict hM).toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono
      fun z hz ↦ (mem_resolventSet_toPMap_top_iff (A.restrict hM) z).mpr (hM_res hz)).congr
      fun _ hz ↦ (resolvent_toPMap_top (A.restrict hM) (hM_res hz)).symm
  let evA : (E →L[ℂ] E) →L[ℂ] E := ContinuousLinearMap.apply ℂ E (u : E)
  let evM : (M →L[ℂ] M) →L[ℂ] E := M.subtypeL.comp (ContinuousLinearMap.apply ℂ M u)
  have hcommA := Cycle.integral_comp_comm
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcontA hγ) evA
  have hcommM := Cycle.integral_comp_comm
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcontM hγ) evM
  have hcongr : Cycle.integral (fun z ↦ evA (_root_.resolvent A z)) (circleCycle 0 1) =
      Cycle.integral (fun z ↦ evM (_root_.resolvent (A.restrict hM) z)) (circleCycle 0 1) := by
    refine Cycle.integral_congr fun z hz ↦ ?_
    rw [Cycle.trace_circleCycle, abs_of_pos zero_lt_one] at hz
    exact resolvent_subtype_eq_of_mapsTo hM (hresA hz) (hM_res hz) u
  have hP_A : A.unitCircleSpectralProj = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      Cycle.integral (_root_.resolvent A) (circleCycle 0 1) := by
    rw [unitCircleSpectralProj_def, circleRieszProjection_def, Cycle.integral_circleCycle]
  have hP_M : ((A.restrict hM).toLinearMap.toPMap ⊤).rieszProjection (circleCycle 0 1) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (_root_.resolvent (A.restrict hM)) (circleCycle 0 1) := by
    rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def]; congr 1
    exact Cycle.integral_congr fun z hz ↦ by
      rw [one_smul]; rw [Cycle.trace_circleCycle, abs_of_pos zero_lt_one] at hz
      exact resolvent_toPMap_top (A.restrict hM) (hM_res hz)
  change evA A.unitCircleSpectralProj = evM _
  rw [hP_A, hP_M, evA.map_smul, evM.map_smul, ← hcommA, ← hcommM, hcongr]

private lemma eq_of_le_of_isCompl {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P₁ P₂ Q₁ Q₂ : Submodule R M} (hP : P₁ ≤ P₂) (hQ : Q₁ ≤ Q₂)
    (h1 : IsCompl P₁ Q₁) (h2 : IsCompl P₂ Q₂) : P₁ = P₂ ∧ Q₁ = Q₂ := by
  have hP' : P₂ ≤ P₁ := fun x hx ↦ by
    obtain ⟨p, q, hpq, -⟩ := Submodule.existsUnique_add_of_isCompl h1 x
    have hq_mem : (q : M) ∈ P₂ ⊓ Q₂ := ⟨by
      have heq : (q : M) = x - (p : M) := eq_sub_of_add_eq' hpq
      rw [heq]; exact P₂.sub_mem hx (hP p.2), hQ q.2⟩
    rw [h2.disjoint.eq_bot, Submodule.mem_bot] at hq_mem
    rw [← hpq, hq_mem, add_zero]; exact p.2
  have hQ' : Q₂ ≤ Q₁ := fun x hx ↦ by
    obtain ⟨p, q, hpq, -⟩ := Submodule.existsUnique_add_of_isCompl h1 x
    have hp_mem : (p : M) ∈ P₂ ⊓ Q₂ := ⟨hP p.2, by
      have heq : (p : M) = x - (q : M) := eq_sub_of_add_eq hpq
      rw [heq]; exact Q₂.sub_mem hx (hQ q.2)⟩
    rw [h2.disjoint.eq_bot, Submodule.mem_bot] at hp_mem
    rw [← hpq, hp_mem, zero_add]; exact q.2
  exact ⟨le_antisymm hP hP', le_antisymm hQ hQ'⟩

private lemma splitting_sub_eq {A : E →L[ℂ] E} {M N : Submodule ℂ E}
    (hM_cl : IsClosed (M : Set E)) (hN_cl : IsClosed (N : Set E)) (hMN : IsCompl M N)
    (hM : ∀ x ∈ M, A x ∈ M) (hN : ∀ x ∈ N, A x ∈ N)
    (hM_spec : spectrum ℂ (A.restrict hM) ⊆ Metric.ball (0 : ℂ) 1)
    (hN_unit : IsUnit (A.restrict hN))
    (hN_spec : spectrum ℂ ((hN_unit.unit⁻¹ : (N →L[ℂ] N)ˣ) : N →L[ℂ] N) ⊆
      Metric.ball (0 : ℂ) 1) :
    M = A.unitCircleStableSubspace ∧ N = A.unitCircleAntiStableSubspace := by
  have hA := isUnitCircleDichotomous_of_splitting hM_cl hN_cl hMN hM hN hM_spec hN_unit hN_spec
  have : CompleteSpace M := hM_cl.completeSpace_coe
  have : CompleteSpace N := hN_cl.completeSpace_coe
  have hM_res : Metric.sphere (0 : ℂ) 1 ⊆ resolventSet ℂ (A.restrict hM) := fun z hz ↦
    spectrum.mem_resolventSet_iff.mpr (spectrum.notMem_iff.mp fun hsp ↦
      (Metric.mem_ball.mp (hM_spec hsp)).ne (Metric.mem_sphere.mp hz))
  have hN_out : spectrum ℂ (A.restrict hN) ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ :=
    spectrum_subset_compl_closedBall_of_unit_inv hN_unit hN_spec
  have hN_res : Metric.sphere (0 : ℂ) 1 ⊆ resolventSet ℂ (A.restrict hN) := fun z hz ↦
    spectrum.mem_resolventSet_iff.mpr (spectrum.notMem_iff.mp fun hsp ↦
      hN_out hsp (Metric.sphere_subset_closedBall hz))
  have hM_le : M ≤ A.unitCircleStableSubspace := fun x hx ↦ by
    have hP := unitCircleSpectralProj_apply_of_mapsTo hA hM_cl hM hM_res ⟨x, hx⟩
    rw [rieszProjection_circle_eq_one_of_spectrum_subset_ball hM_spec] at hP
    exact (mem_unitCircleStableSubspace_iff hA).mpr hP
  have hN_le : N ≤ A.unitCircleAntiStableSubspace := fun y hy ↦ by
    have hP := unitCircleSpectralProj_apply_of_mapsTo hA hN_cl hN hN_res ⟨y, hy⟩
    rw [rieszProjection_circle_eq_zero_of_spectrum_subset_compl_closedBall hN_out,
      _root_.zero_apply, Submodule.coe_zero] at hP
    exact (mem_unitCircleAntiStableSubspace_iff A).mpr hP
  exact eq_of_le_of_isCompl hM_le hN_le hMN (isCompl_unitCircleSubspaces hA)

/-- **Uniqueness of the stable subspace.** Any closed `A`-invariant complement splitting `M ⊕ N`
whose `M`-part has spectrum inside `Metric.ball 0 1` and whose `N`-part is invertible with inverse
spectrum inside `Metric.ball 0 1` satisfies `M = A.unitCircleStableSubspace`. -/
theorem eq_unitCircleStableSubspace_of_splitting {A : E →L[ℂ] E} {M N : Submodule ℂ E}
    (hM_cl : IsClosed (M : Set E)) (hN_cl : IsClosed (N : Set E)) (hMN : IsCompl M N)
    (hM : ∀ x ∈ M, A x ∈ M) (hN : ∀ x ∈ N, A x ∈ N)
    (hM_spec : spectrum ℂ (A.restrict hM) ⊆ Metric.ball (0 : ℂ) 1)
    (hN_unit : IsUnit (A.restrict hN))
    (hN_spec : spectrum ℂ ((hN_unit.unit⁻¹ : (N →L[ℂ] N)ˣ) : N →L[ℂ] N) ⊆
      Metric.ball (0 : ℂ) 1) :
    M = A.unitCircleStableSubspace :=
  (splitting_sub_eq hM_cl hN_cl hMN hM hN hM_spec hN_unit hN_spec).1

/-- **Uniqueness of the anti-stable subspace.** Under the hypotheses of
`eq_unitCircleStableSubspace_of_splitting`, `N = A.unitCircleAntiStableSubspace`. -/
theorem eq_unitCircleAntiStableSubspace_of_splitting {A : E →L[ℂ] E} {M N : Submodule ℂ E}
    (hM_cl : IsClosed (M : Set E)) (hN_cl : IsClosed (N : Set E)) (hMN : IsCompl M N)
    (hM : ∀ x ∈ M, A x ∈ M) (hN : ∀ x ∈ N, A x ∈ N)
    (hM_spec : spectrum ℂ (A.restrict hM) ⊆ Metric.ball (0 : ℂ) 1)
    (hN_unit : IsUnit (A.restrict hN))
    (hN_spec : spectrum ℂ ((hN_unit.unit⁻¹ : (N →L[ℂ] N)ˣ) : N →L[ℂ] N) ⊆
      Metric.ball (0 : ℂ) 1) :
    N = A.unitCircleAntiStableSubspace :=
  (splitting_sub_eq hM_cl hN_cl hMN hM hN hM_spec hN_unit hN_spec).2

end SplittingUniqueness

/-! ## Section 3: Concrete Non-Degenerate Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- Upper-triangular `2 × 2` bounded operator `[[c₀, b], [0, c₁]]` on
`EuclideanSpace ℂ (Fin 2)`. -/
def upperTriTwoOp (c₀ b c₁ : ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![c₀ * x 0 + b * x 1, c₁ * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]; ring
      map_smul' := fun a x ↦ by ext i; fin_cases i <;> simp [mul_left_comm]; ring }

/-- Definitional expansion for `ContinuousLinearMap.upperTriTwoOp`. -/
theorem upperTriTwoOp_def (c₀ b c₁ : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    upperTriTwoOp c₀ b c₁ x = WithLp.toLp 2 ![c₀ * x 0 + b * x 1, c₁ * x 1] := by
  rw [upperTriTwoOp]; rfl

/-- Coordinate `0` evaluation of `upperTriTwoOp`. -/
@[simp, grind =]
theorem upperTriTwoOp_apply_zero (c₀ b c₁ : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    upperTriTwoOp c₀ b c₁ x 0 = c₀ * x 0 + b * x 1 := by
  rw [upperTriTwoOp_def]; rfl

/-- Coordinate `1` evaluation of `upperTriTwoOp`. -/
@[simp, grind =]
theorem upperTriTwoOp_apply_one (c₀ b c₁ : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    upperTriTwoOp c₀ b c₁ x 1 = c₁ * x 1 := by
  rw [upperTriTwoOp_def]; rfl

private lemma scalar_restrict_eq_smul_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} {M : Submodule ℂ E} (hM : ∀ x ∈ M, T x ∈ M) {c : ℂ}
    (hc : ∀ x : M, T (x : E) = c • (x : E)) :
    T.restrict hM = c • (1 : M →L[ℂ] M) := by
  ext x
  change ((T.restrict hM x : M) : E) = ((c • (1 : M →L[ℂ] M) x : M) : E)
  rw [coe_restrict_apply, one_apply_eq_self, Submodule.coe_smul, hc x]

private lemma spectrum_smul_one_subset {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    (c : ℂ) : spectrum ℂ (c • (1 : M →L[ℂ] M)) ⊆ {c} := by
  intro z hz; by_contra hne; apply hz
  rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one, ← sub_smul]
  have hsub : z - c ≠ 0 := sub_ne_zero.mpr (Set.mem_singleton_iff.not.mp hne)
  exact ⟨⟨(z - c) • (1 : M →L[ℂ] M), (z - c)⁻¹ • (1 : M →L[ℂ] M),
    by rw [smul_mul_smul_comm, mul_inv_cancel₀ hsub, mul_one, one_smul],
    by rw [smul_mul_smul_comm, inv_mul_cancel₀ hsub, mul_one, one_smul]⟩, rfl⟩

private lemma dichotomy_of_half_two_splitting {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {A : E →L[ℂ] E} {M N : Submodule ℂ E}
    (hM_cl : IsClosed (M : Set E)) (hN_cl : IsClosed (N : Set E)) (hMN : IsCompl M N)
    (hM : ∀ x ∈ M, A x ∈ M) (hN : ∀ x ∈ N, A x ∈ N)
    (hAM : A.restrict hM = (1 / 2 : ℂ) • (1 : M →L[ℂ] M))
    (hAN : A.restrict hN = (2 : ℂ) • (1 : N →L[ℂ] N)) :
    A.IsUnitCircleDichotomous ∧ M = A.unitCircleStableSubspace ∧
      N = A.unitCircleAntiStableSubspace := by
  have hM_spec : spectrum ℂ (A.restrict hM) ⊆ Metric.ball (0 : ℂ) 1 := by
    rw [hAM]; refine (spectrum_smul_one_subset (1 / 2 : ℂ)).trans fun z hz ↦ ?_
    rw [Set.mem_singleton_iff.mp hz, Metric.mem_ball, dist_zero_right]; norm_num
  have hN_unit : IsUnit (A.restrict hN) := by
    rw [hAN]
    exact ⟨⟨(2 : ℂ) • (1 : N →L[ℂ] N), (1 / 2 : ℂ) • (1 : N →L[ℂ] N),
      by simp [smul_smul], by simp [smul_smul]⟩, rfl⟩
  have hN_inv_eq : ((hN_unit.unit⁻¹ : (N →L[ℂ] N)ˣ) : N →L[ℂ] N) =
      (1 / 2 : ℂ) • (1 : N →L[ℂ] N) := by
    refine (hN_unit.unit.eq_inv_of_mul_eq_one_left ?_).symm
    rw [IsUnit.unit_spec, hAN, smul_mul_smul_comm, mul_one]; norm_num
  have hN_spec : spectrum ℂ ((hN_unit.unit⁻¹ : (N →L[ℂ] N)ˣ) : N →L[ℂ] N) ⊆
      Metric.ball (0 : ℂ) 1 := by
    rw [hN_inv_eq]; refine (spectrum_smul_one_subset (1 / 2 : ℂ)).trans fun z hz ↦ ?_
    rw [Set.mem_singleton_iff.mp hz, Metric.mem_ball, dist_zero_right]; norm_num
  exact ⟨isUnitCircleDichotomous_of_splitting hM_cl hN_cl hMN hM hN hM_spec hN_unit hN_spec,
    eq_unitCircleStableSubspace_of_splitting hM_cl hN_cl hMN hM hN hM_spec hN_unit hN_spec,
    eq_unitCircleAntiStableSubspace_of_splitting hM_cl hN_cl hMN hM hN hM_spec hN_unit hN_spec⟩

/-- **Positive diagonal witness.** The operator `diag(1/2, 2)` on `EuclideanSpace ℂ (Fin 2)` is
unit-circle dichotomous with stable subspace `ℂ • e₀`, anti-stable subspace `ℂ • e₁`, and
spectral projection `diag(1, 0)`. -/
theorem diagTwoOp_half_two_unitCircleDichotomy :
    let D := LinearPMap.diagTwoOp (1 / 2 : ℂ) 2
    let M₀ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
      { carrier := {x | x 1 = 0}
        add_mem' := fun hx hy ↦ by simp_all
        zero_mem' := rfl
        smul_mem' := fun c x hx ↦ by have hx1 : x 1 = 0 := hx; simp [hx1] }
    let N₀ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
      { carrier := {x | x 0 = 0}
        add_mem' := fun hx hy ↦ by simp_all
        zero_mem' := rfl
        smul_mem' := fun c x hx ↦ by have hx0 : x 0 = 0 := hx; simp [hx0] }
    D.IsUnitCircleDichotomous ∧
      D.unitCircleStableSubspace = M₀ ∧
      D.unitCircleAntiStableSubspace = N₀ ∧
      D.unitCircleSpectralProj = LinearPMap.diagTwoOp 1 0 := by
  intro D M₀ N₀
  have hM_cl : IsClosed (M₀ : Set (EuclideanSpace ℂ (Fin 2))) :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 1) continuous_const
  have hN_cl : IsClosed (N₀ : Set (EuclideanSpace ℂ (Fin 2))) :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 0) continuous_const
  have hMN : IsCompl M₀ N₀ := by
    refine ⟨Submodule.disjoint_def.mpr fun x hxM hxN ↦ ?_,
      codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun x ↦ ?_)⟩
    · ext i; fin_cases i <;> [exact hxN; exact hxM]
    · have hx : x = WithLp.toLp 2 ![x 0, 0] + WithLp.toLp 2 ![0, x 1] := by
        ext i; fin_cases i <;> simp
      rw [hx]
      exact Submodule.add_mem_sup (show WithLp.toLp 2 ![x 0, 0] ∈ M₀ by rfl)
        (show WithLp.toLp 2 ![0, x 1] ∈ N₀ by rfl)
  have hM : ∀ x ∈ M₀, D x ∈ M₀ := fun x hx ↦ by
    have hx1 : x 1 = 0 := hx; change D x 1 = 0; simp [D, hx1]
  have hN : ∀ x ∈ N₀, D x ∈ N₀ := fun x hx ↦ by
    have hx0 : x 0 = 0 := hx; change D x 0 = 0; simp [D, hx0]
  have hDM : D.restrict hM = (1 / 2 : ℂ) • (1 : M₀ →L[ℂ] M₀) :=
    scalar_restrict_eq_smul_one hM fun x ↦ by
      have hx1 : (x : EuclideanSpace ℂ (Fin 2)) 1 = 0 := x.2
      ext i; fin_cases i <;> simp [D, hx1]
  have hDN : D.restrict hN = (2 : ℂ) • (1 : N₀ →L[ℂ] N₀) :=
    scalar_restrict_eq_smul_one hN fun x ↦ by
      have hx0 : (x : EuclideanSpace ℂ (Fin 2)) 0 = 0 := x.2
      ext i; fin_cases i <;> simp [D, hx0]
  obtain ⟨hD, hst, han⟩ := dichotomy_of_half_two_splitting hM_cl hN_cl hMN hM hN hDM hDN
  let P₀ := LinearPMap.diagTwoOp (1 : ℂ) 0
  have hP₀_idem : IsIdempotentElem P₀ := by ext x i; fin_cases i <;> simp [P₀]
  have hP₀_range : LinearMap.range P₀.toLinearMap = M₀ := by
    ext x; constructor
    · rintro ⟨y, rfl⟩; change P₀ y 1 = 0; simp [P₀]
    · intro hx; have hx1 : x 1 = 0 := hx
      refine ⟨x, ?_⟩; ext i; fin_cases i <;> simp [P₀, hx1]
  have hP₀_ker : LinearMap.ker P₀.toLinearMap = N₀ := by
    ext x; rw [LinearMap.mem_ker]; change P₀ x = 0 ↔ x 0 = 0
    constructor
    · intro h0; simpa [P₀] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0
    · intro hx0; ext i; fin_cases i <;> simp [P₀, hx0]
  have hP_eq : D.unitCircleSpectralProj = P₀ := by
    refine (ContinuousLinearMap.IsIdempotentElem.ext_iff
      (isIdempotentElem_unitCircleSpectralProj hD) hP₀_idem).mpr ?_
    rw [← unitCircleStableSubspace_def, ← unitCircleAntiStableSubspace_def, hst.symm, han.symm,
      hP₀_range, hP₀_ker]
    exact ⟨rfl, rfl⟩
  exact ⟨hD, hst.symm, han.symm, hP_eq⟩

/-- **Non-orthogonal upper-triangular positive witness.** The upper-triangular operator
`A = [[1/2, 1], [0, 2]]` on `EuclideanSpace ℂ (Fin 2)` is unit-circle dichotomous, with stable
subspace `ℂ • (1, 0)` and anti-stable subspace `ℂ • (2/3, 1)` that are non-orthogonal
(`⟪e₀, w⟫_ℂ ≠ 0`). -/
theorem upperTriTwoOp_half_one_two_unitCircleDichotomy :
    let A := upperTriTwoOp (1 / 2) 1 2
    let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![2 / 3, 1]
    A.IsUnitCircleDichotomous ∧
      A.unitCircleStableSubspace = Submodule.span ℂ {e₀} ∧
      A.unitCircleAntiStableSubspace = Submodule.span ℂ {w} ∧
      e₀ ∈ A.unitCircleStableSubspace ∧
      w ∈ A.unitCircleAntiStableSubspace ∧
      ⟪e₀, w⟫_ℂ ≠ 0 ∧
      A.unitCircleStableSubspace ≠ (A.unitCircleAntiStableSubspace)ᗮ := by
  intro A e₀ w
  let M : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {e₀}
  let N : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {w}
  have he₀_mem : ∀ x : EuclideanSpace ℂ (Fin 2), x ∈ M ↔ x 1 = 0 := fun x ↦ by
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩; simp [e₀]
    · intro hx; refine ⟨x 0, ?_⟩; ext i; fin_cases i <;> simp [e₀, hx]
  have hw_mem : ∀ x : EuclideanSpace ℂ (Fin 2), x ∈ N ↔ x 0 = (2 / 3 : ℂ) * x 1 := fun x ↦ by
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩; simp [w]; ring
    · intro hx; refine ⟨x 1, ?_⟩; ext i; fin_cases i <;> simp [w, hx]; ring
  have hM_cl : IsClosed (M : Set (EuclideanSpace ℂ (Fin 2))) := by
    have heq : (M : Set (EuclideanSpace ℂ (Fin 2))) = {x | x 1 = 0} := Set.ext he₀_mem
    rw [heq]; exact isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 1) continuous_const
  have hN_cl : IsClosed (N : Set (EuclideanSpace ℂ (Fin 2))) := by
    have heq : (N : Set (EuclideanSpace ℂ (Fin 2))) =
        {x | x 0 = (2 / 3 : ℂ) * x 1} := Set.ext hw_mem
    rw [heq]
    exact isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 0)
      (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 1))
  have hMN : IsCompl M N := by
    refine ⟨Submodule.disjoint_def.mpr fun x hxM hxN ↦ ?_,
      codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun x ↦ ?_)⟩
    · rw [he₀_mem] at hxM; rw [hw_mem] at hxN
      ext i; fin_cases i <;> [simp [hxN, hxM]; exact hxM]
    · let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![x 0 - (2 / 3 : ℂ) * x 1, 0]
      let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(2 / 3 : ℂ) * x 1, x 1]
      have hx : x = u + v := by ext i; fin_cases i <;> simp [u, v]
      rw [hx]
      exact Submodule.add_mem_sup ((he₀_mem u).mpr (by simp [u])) ((hw_mem v).mpr (by simp [v]))
  have hM : ∀ x ∈ M, A x ∈ M := fun x hx ↦ by rw [he₀_mem] at hx ⊢; simp [A, hx]
  have hN : ∀ x ∈ N, A x ∈ N := fun x hx ↦ by
    rw [hw_mem] at hx ⊢; simp only [A, upperTriTwoOp_apply_zero, upperTriTwoOp_apply_one, hx]; ring
  have hAM : A.restrict hM = (1 / 2 : ℂ) • (1 : M →L[ℂ] M) :=
    scalar_restrict_eq_smul_one hM fun x ↦ by
      have hx1 : (x : EuclideanSpace ℂ (Fin 2)) 1 = 0 := (he₀_mem x).mp x.2
      ext i; fin_cases i <;> simp [A, hx1]
  have hAN : A.restrict hN = (2 : ℂ) • (1 : N →L[ℂ] N) :=
    scalar_restrict_eq_smul_one hN fun x ↦ by
      have hx0 : (x : EuclideanSpace ℂ (Fin 2)) 0 =
          (2 / 3 : ℂ) * (x : EuclideanSpace ℂ (Fin 2)) 1 := (hw_mem x).mp x.2
      ext i; fin_cases i
      · simp [A, hx0]; ring
      · simp [A]
  obtain ⟨hA, hst, han⟩ := dichotomy_of_half_two_splitting hM_cl hN_cl hMN hM hN hAM hAN
  have he₀_in : e₀ ∈ A.unitCircleStableSubspace := hst ▸ Submodule.mem_span_singleton_self e₀
  have hw_in : w ∈ A.unitCircleAntiStableSubspace := han ▸ Submodule.mem_span_singleton_self w
  have hinner : ⟪e₀, w⟫_ℂ = (2 / 3 : ℂ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀, w]
  have hinner_ne : ⟪e₀, w⟫_ℂ ≠ 0 := by rw [hinner]; norm_num
  have hnot_orth : A.unitCircleStableSubspace ≠ (A.unitCircleAntiStableSubspace)ᗮ := fun heq ↦ by
    have he₀_orth : e₀ ∈ (A.unitCircleAntiStableSubspace)ᗮ := heq ▸ he₀_in
    exact hinner_ne ((Submodule.mem_orthogonal' _ _).mp he₀_orth w hw_in)
  exact ⟨hA, hst.symm, han.symm, he₀_in, hw_in, hinner_ne, hnot_orth⟩

/-- **Negative sharpness witness.** The operator `diag(1/2, 1)` on `EuclideanSpace ℂ (Fin 2)` has
`1 ∈ spectrum ℂ A ∩ Metric.sphere 0 1`, so it is not unit-circle dichotomous. -/
theorem not_isUnitCircleDichotomous_diagTwoOp_half_one :
    ¬ (LinearPMap.diagTwoOp (1 / 2 : ℂ) 1).IsUnitCircleDichotomous := by
  intro hD
  have h1_spec : (1 : ℂ) ∈ spectrum ℂ (LinearPMap.diagTwoOp (1 / 2 : ℂ) 1) := by
    rw [← spectrum_toPMap_top, LinearPMap.spectrum_diagTwoOp]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton 1)
  have h1_sph : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  exact Set.disjoint_left.mp ((isUnitCircleDichotomous_iff _).mp hD) h1_spec h1_sph

end Witnesses

end ContinuousLinearMap

end
