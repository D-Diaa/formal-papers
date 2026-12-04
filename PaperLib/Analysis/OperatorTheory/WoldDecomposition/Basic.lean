module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

import PaperLib.Analysis.InnerProductSpace.OrthogonalSum

/-!
# Wold Decomposition for Hilbert-Space Isometries

Wandering subspaces (`PaperLib.Submodule.IsWanderingSubspace`), unilateral shifts
(`PaperLib.ContinuousLinearMap.IsUnilateralShift`), canonical Wold subspaces
(`PaperLib.ContinuousLinearMap.woldUnitarySubspace`,
`PaperLib.ContinuousLinearMap.woldWanderingSubspace`,
`PaperLib.ContinuousLinearMap.woldShiftSubspace`), the Wold–von Neumann orthogonal decomposition of
an isometry on a Hilbert space over `[RCLike 𝕜]`, strong adjoint-power asymptotics, and uniqueness.

## Main declarations

* `PaperLib.Submodule.IsWanderingSubspace`,
  `PaperLib.Submodule.isWanderingSubspace_iff_forall_succ`,
  `PaperLib.Submodule.IsWanderingSubspace.isClosed_map_pow`,
  `PaperLib.Submodule.completeSpace_map_pow`,
  `PaperLib.Submodule.IsWanderingSubspace.orthogonalFamily_map_pow`,
  `PaperLib.Submodule.IsWanderingSubspace.starProjection_map_pow_apply_pow`.
* `PaperLib.ContinuousLinearMap.IsUnilateralShift`,
  `PaperLib.ContinuousLinearMap.IsUnilateralShift.wanderingSubspace_eq_ker_adjoint`,
  `PaperLib.ContinuousLinearMap.IsUnilateralShift.isWanderingSubspace_ker_adjoint`,
  `PaperLib.ContinuousLinearMap.IsUnilateralShift.hasSum_starProjection`,
  `PaperLib.ContinuousLinearMap.IsUnilateralShift.tendsto_adjoint_pow_zero`,
  `PaperLib.ContinuousLinearMap.isUnilateralShift_iff_tendsto_adjoint_pow_zero`.
* `PaperLib.ContinuousLinearMap.woldUnitarySubspace`,
  `PaperLib.ContinuousLinearMap.woldWanderingSubspace`,
  `PaperLib.ContinuousLinearMap.woldShiftSubspace`,
  `PaperLib.ContinuousLinearMap.isClosed_woldUnitarySubspace`,
  `PaperLib.ContinuousLinearMap.completeSpace_woldUnitarySubspace`,
  `PaperLib.ContinuousLinearMap.mem_woldUnitarySubspace_iff_pow_mul_adjoint_pow`,
  `PaperLib.ContinuousLinearMap.mem_woldUnitarySubspace_iff_norm_adjoint_pow`,
  `PaperLib.ContinuousLinearMap.isWanderingSubspace_woldWanderingSubspace`.
* `PaperLib.ContinuousLinearMap` projection, orthogonality, and reducing-subspace results
  (`sub_pow_mul_adjoint_pow_eq_sum_starProjection_woldWanderingSubspace`,
  `PaperLib.ContinuousLinearMap.orthogonal_woldShiftSubspace_eq_woldUnitarySubspace`,
  `PaperLib.ContinuousLinearMap.orthogonal_woldUnitarySubspace_eq_woldShiftSubspace`,
  `PaperLib.ContinuousLinearMap.isOrtho_woldUnitarySubspace_woldShiftSubspace`,
  `PaperLib.ContinuousLinearMap.sup_woldUnitarySubspace_woldShiftSubspace_eq_top`,
  `PaperLib.ContinuousLinearMap.isReducing_woldUnitarySubspace`,
  `PaperLib.ContinuousLinearMap.isReducing_woldShiftSubspace`,
  `PaperLib.ContinuousLinearMap.restrict_woldUnitarySubspace_mem_unitary`,
  `PaperLib.ContinuousLinearMap.surjective_restrict_woldUnitarySubspace`,
  `PaperLib.ContinuousLinearMap.woldUnitarySubspaceEquiv`,
  `PaperLib.ContinuousLinearMap.isUnilateralShift_restrict_woldShiftSubspace`,
  `PaperLib.ContinuousLinearMap.hasSum_starProjection_woldShiftSubspace`).
* `PaperLib.ContinuousLinearMap.tendsto_adjoint_pow_zero_of_mem_woldShiftSubspace`,
  `PaperLib.ContinuousLinearMap.norm_adjoint_pow_eq_of_mem_woldUnitarySubspace`,
  `PaperLib.ContinuousLinearMap.tendsto_norm_adjoint_pow_of_isometry`,
  `PaperLib.ContinuousLinearMap.woldDecomposition_unique`.
* `PaperLib.ContinuousLinearMap.natRightShift`,
  `PaperLib.ContinuousLinearMap.isUnilateralShift_natRightShift`,
  `PaperLib.ContinuousLinearMap.directSumShift`.

## References

* Béla Sz.-Nagy, Ciprian Foiaş, Hari Bercovici, and László Kérchy,
  *Harmonic Analysis of Operators on Hilbert Space*, 2nd ed., Springer, 2010,
  DOI `10.1007/978-1-4419-6094-8`.
* Paul S. Muhly and Baruch Solel, *Tensor Algebras, Induced Representations, and the Wold
  Decomposition*, Canadian Journal of Mathematics 51 (1999), no. 4, 850–880,
  DOI `10.4153/cjm-1999-037-8`.
* Jaydeb Sarkar, *Wold decomposition for doubly commuting isometries*,
  Linear Algebra and its Applications 445 (2014), 289–301,
  DOI `10.1016/j.laa.2013.12.011`.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal InnerProduct InnerProductSpace

/-! ### Section 1: Wandering Subspaces -/

namespace PaperLib.Submodule
section Wandering
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- `K` is a **wandering subspace** for `T` if `K` is closed and `(T ^ n)(K)` are pairwise
orthogonal. -/
@[expose] def IsWanderingSubspace (T : H →L[𝕜] H) (K : Submodule 𝕜 H) : Prop :=
  IsClosed (K : Set H) ∧
    Pairwise fun p q : ℕ ↦ (K.map (T ^ p).toLinearMap).IsOrtho (K.map (T ^ q).toLinearMap)

/-- Definitional equation for `PaperLib.Submodule.IsWanderingSubspace`. -/
theorem isWanderingSubspace_def (T : H →L[𝕜] H) (K : Submodule 𝕜 H) :
    IsWanderingSubspace T K = (IsClosed (K : Set H) ∧
      Pairwise fun p q : ℕ ↦ (K.map (T ^ p).toLinearMap).IsOrtho (K.map (T ^ q).toLinearMap)) :=
  rfl

@[grind =]
theorem isWanderingSubspace_iff {T : H →L[𝕜] H} {K : Submodule 𝕜 H} :
    IsWanderingSubspace T K ↔ IsClosed (K : Set H) ∧
      Pairwise fun p q : ℕ ↦ (K.map (T ^ p).toLinearMap).IsOrtho (K.map (T ^ q).toLinearMap) :=
  Iff.rfl

/-- A wandering subspace is closed. -/
theorem IsWanderingSubspace.isClosed {T : H →L[𝕜] H} {K : Submodule 𝕜 H}
    (hK : IsWanderingSubspace T K) : IsClosed (K : Set H) := hK.1

/-- Distinct iterates of a wandering subspace are orthogonal. -/
theorem IsWanderingSubspace.isOrtho {T : H →L[𝕜] H} {K : Submodule 𝕜 H}
    (hK : IsWanderingSubspace T K) {p q : ℕ} (hpq : p ≠ q) :
    (K.map (T ^ p).toLinearMap).IsOrtho (K.map (T ^ q).toLinearMap) := hK.2 hpq

/-- Vectors in a wandering subspace have orthogonal images under distinct powers of `T`. -/
theorem IsWanderingSubspace.inner_pow_eq_zero {T : H →L[𝕜] H} {K : Submodule 𝕜 H}
    (hK : IsWanderingSubspace T K) {p q : ℕ} (hpq : p ≠ q) {x y : H}
    (hx : x ∈ K) (hy : y ∈ K) : ⟪(T ^ p) x, (T ^ q) y⟫_𝕜 = 0 :=
  (hK.isOrtho hpq).inner_eq ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

private def linearIsometryOfIsometry {T : H →L[𝕜] H} (hT : Isometry T) : H →ₗᵢ[𝕜] H where
  toLinearMap := T.toLinearMap
  norm_map' x := hT.norm_map_of_map_zero (map_zero T) x

private theorem isometry_pow {T : H →L[𝕜] H} (hT : Isometry T) (n : ℕ) : Isometry (T ^ n) := by
  induction n with
  | zero => simpa using isometry_id
  | succ n ih => simpa [pow_succ'] using hT.comp ih

private theorem map_pow_zero (T : H →L[𝕜] H) (K : Submodule 𝕜 H) :
    K.map (T ^ 0).toLinearMap = K := by ext z; simp

/-- For an isometry `T`, `K` is wandering iff `K` is closed and orthogonal to `T^(n+1)(K)`. -/
theorem isWanderingSubspace_iff_forall_succ {T : H →L[𝕜] H} (hT : Isometry T) (K : Submodule 𝕜 H) :
    IsWanderingSubspace T K ↔
      IsClosed (K : Set H) ∧ ∀ n : ℕ, K.IsOrtho (K.map (T ^ (n + 1)).toLinearMap) := by
  refine ⟨fun hK ↦ ⟨hK.isClosed, fun n ↦ ?_⟩, fun ⟨hclosed, horth⟩ ↦ ⟨hclosed, ?_⟩⟩
  · simpa only [map_pow_zero] using hK.isOrtho (Nat.zero_ne_add_one n)
  · intro p q hpq; rw [Submodule.isOrtho_iff_inner_eq]; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hinner : ∀ (k : ℕ) (a b : H), ⟪(T ^ k) a, (T ^ k) b⟫_𝕜 = ⟪a, b⟫_𝕜 := fun k ↦
      (linearIsometryOfIsometry (isometry_pow hT k)).inner_map_map
    rcases Nat.lt_or_gt_of_ne hpq with hlt | hgt
    · rw [show q = p + (q - p - 1 + 1) by omega, pow_add]
      change ⟪(T ^ p) x, (T ^ p) ((T ^ (q - p - 1 + 1)) y)⟫_𝕜 = 0
      rw [hinner p]; exact (horth (q - p - 1)).inner_eq hx ⟨y, hy, rfl⟩
    · rw [show p = q + (p - q - 1 + 1) by omega, pow_add]
      change ⟪(T ^ q) ((T ^ (p - q - 1 + 1)) x), (T ^ q) y⟫_𝕜 = 0
      rw [hinner q, inner_eq_zero_symm]; exact (horth (p - q - 1)).inner_eq hy ⟨x, hx, rfl⟩

/-- A wandering subspace of a Hilbert space is complete. -/
theorem IsWanderingSubspace.completeSpace [CompleteSpace H] {T : H →L[𝕜] H}
    {K : Submodule 𝕜 H} (hK : IsWanderingSubspace T K) : CompleteSpace K :=
  hK.isClosed.completeSpace_coe

/-- The image of a complete subspace under any power `T ^ n` of an isometry `T` is complete. -/
theorem completeSpace_map_pow (K : Submodule 𝕜 H) [CompleteSpace K]
    {T : H →L[𝕜] H} (hT : Isometry T) (n : ℕ) : CompleteSpace ↥(K.map (T ^ n).toLinearMap) :=
  LinearIsometry.completeSpace_map (linearIsometryOfIsometry (isometry_pow hT n)) K

/-- For an isometry `T` on a Hilbert space and a wandering subspace `K`, `K.map (T ^ n)` is
closed. -/
theorem IsWanderingSubspace.isClosed_map_pow [CompleteSpace H] {T : H →L[𝕜] H}
    {K : Submodule 𝕜 H} (hK : IsWanderingSubspace T K) (hT : Isometry T) (n : ℕ) :
    IsClosed ((K.map (T ^ n).toLinearMap : Submodule 𝕜 H) : Set H) :=
  have : CompleteSpace K := hK.completeSpace
  (completeSpace_coe_iff_isComplete.mp (completeSpace_map_pow K hT n)).isClosed

/-- For an isometry `T` on a Hilbert space and a wandering subspace `K`, `K.map (T ^ n)` admits
an orthogonal projection. -/
theorem IsWanderingSubspace.hasOrthogonalProjection_map_pow [CompleteSpace H] {T : H →L[𝕜] H}
    {K : Submodule 𝕜 H} (hK : IsWanderingSubspace T K) (hT : Isometry T) (n : ℕ) :
    (K.map (T ^ n).toLinearMap).HasOrthogonalProjection :=
  have : CompleteSpace K := hK.completeSpace
  have : CompleteSpace ↥(K.map (T ^ n).toLinearMap) := completeSpace_map_pow K hT n
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The forward iterates of a wandering subspace form an orthogonal family of subspaces. -/
theorem IsWanderingSubspace.orthogonalFamily_map_pow {T : H →L[𝕜] H} {K : Submodule 𝕜 H}
    (hK : IsWanderingSubspace T K) :
    OrthogonalFamily 𝕜 (fun n : ℕ ↦ ↥(K.map (T ^ n).toLinearMap))
      (fun n ↦ (K.map (T ^ n).toLinearMap).subtypeₗᵢ) := OrthogonalFamily.of_pairwise hK.2

/-- Projecting `(T ^ q) x` (`x ∈ K`) onto `K.map (T ^ p)` yields `(T ^ p) x` if `p = q` else `0`.
-/
theorem IsWanderingSubspace.starProjection_map_pow_apply_pow {T : H →L[𝕜] H}
    {K : Submodule 𝕜 H} (hK : IsWanderingSubspace T K) (p q : ℕ)
    [(K.map (T ^ p).toLinearMap).HasOrthogonalProjection] {x : H} (hx : x ∈ K) :
    (K.map (T ^ p).toLinearMap).starProjection ((T ^ q) x) = if p = q then (T ^ p) x else 0 := by
  by_cases hpq : p = q
  · subst hpq; simp only [↓reduceIte]; exact Submodule.starProjection_eq_self_iff.mpr ⟨x, hx, rfl⟩
  · simp only [hpq, ↓reduceIte]
    exact (Submodule.starProjection_apply_eq_zero_iff _).mpr
      (Submodule.isOrtho_iff_le.mp (hK.isOrtho hpq).symm ⟨x, hx, rfl⟩)

end Wandering
end PaperLib.Submodule

/-! ### Section 2: Unilateral Shifts -/

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section Helpers
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private theorem isometry_pow_clm {T : H →L[𝕜] H} (hT : Isometry T) (n : ℕ) :
    Isometry (T ^ n) := by
  induction n with
  | zero => simpa using isometry_id
  | succ n ih => simpa [pow_succ'] using hT.comp ih

private theorem adjoint_pow_clm [CompleteSpace H] (T : H →L[𝕜] H) (n : ℕ) :
    (T ^ n)† = T† ^ n := by rw [← star_eq_adjoint, star_pow, star_eq_adjoint]

private theorem hasOrthogonalProjection_range_of_isometry [CompleteSpace H] {B : H →L[𝕜] H}
    (hB : Isometry B) : (LinearMap.range (B : H →ₗ[𝕜] H)).HasOrthogonalProjection :=
  have heq : (LinearMap.range (B : H →ₗ[𝕜] H) : Set H) = Set.range B := rfl
  have : CompleteSpace (LinearMap.range (B : H →ₗ[𝕜] H)) :=
    (heq ▸ hB.isUniformInducing.isComplete_range.isClosed).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

private theorem starProjection_range_of_isometry [CompleteSpace H] {B : H →L[𝕜] H}
    (hB : Isometry B) [(LinearMap.range (B : H →ₗ[𝕜] H)).HasOrthogonalProjection] :
    (LinearMap.range (B : H →ₗ[𝕜] H)).starProjection = B ∘L B† := by
  have hBB : B† ∘L B = 1 := (isometry_iff_adjoint_comp_self B).mp hB
  ext x; dsimp only [comp_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (LinearMap.mem_range_self (B : H →ₗ[𝕜] H) ((B†) x)) ?_
  rintro _ ⟨y, rfl⟩
  change ⟪x - B ((B†) x), B y⟫_𝕜 = 0
  rw [← adjoint_inner_left, map_sub, ← comp_apply, hBB, one_apply_eq_self, sub_self,
    inner_zero_left]

private theorem starProjection_map_pow_apply_eq [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : Isometry T) (K : Submodule 𝕜 H) [K.HasOrthogonalProjection] (k : ℕ)
    [(K.map (T ^ k).toLinearMap).HasOrthogonalProjection] (x : H) :
    (K.map (T ^ k).toLinearMap).starProjection x = (T ^ k) (K.starProjection ((T† ^ k) x)) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.mem_map.mpr ⟨K.starProjection ((T† ^ k) x), K.starProjection_apply_mem _, rfl⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  change ⟪x - (T ^ k) (K.starProjection ((T† ^ k) x)), (T ^ k) y⟫_𝕜 = 0
  rw [← adjoint_inner_left, map_sub, ← comp_apply,
    (isometry_iff_adjoint_comp_self (T ^ k)).mp (isometry_pow_clm hT k), one_apply_eq_self,
    adjoint_pow_clm]
  exact K.starProjection_inner_eq_zero ((T† ^ k) x) y hy

private theorem sub_pow_mul_adjoint_pow_eq_sum_starProjection_orthogonal_range [CompleteSpace H]
    {T : H →L[𝕜] H} (hT : Isometry T)
    [∀ k : ℕ, ((LinearMap.range (T : H →ₗ[𝕜] H))ᗮ.map (T ^ k).toLinearMap).HasOrthogonalProjection]
    (n : ℕ) (x : H) :
    x - (T ^ n) ((T† ^ n) x) = ∑ k ∈ Finset.range n,
      ((LinearMap.range (T : H →ₗ[𝕜] H))ᗮ.map (T ^ k).toLinearMap).starProjection x := by
  have := hasOrthogonalProjection_range_of_isometry hT
  have hterm : ∀ k : ℕ,
      ((LinearMap.range (T : H →ₗ[𝕜] H))ᗮ.map (T ^ k).toLinearMap).starProjection x =
        (T ^ k) ((T† ^ k) x) - (T ^ (k + 1)) ((T† ^ (k + 1)) x) := fun k ↦ by
    rw [starProjection_map_pow_apply_eq hT _ k x, Submodule.starProjection_orthogonal_val,
      starProjection_range_of_isometry hT, comp_apply, map_sub]
    congr 1; rw [pow_succ, pow_succ', mul_def, mul_def, comp_apply, comp_apply]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k,
    Finset.sum_range_sub' (fun k ↦ (T ^ k) ((T† ^ k) x)) n]; simp

private theorem isWanderingSubspace_orthogonal_range {T : H →L[𝕜] H} (hT : Isometry T) :
    PaperLib.Submodule.IsWanderingSubspace T (LinearMap.range (T : H →ₗ[𝕜] H))ᗮ := by
  rw [PaperLib.Submodule.isWanderingSubspace_iff_forall_succ hT]
  refine ⟨Submodule.isClosed_orthogonal _, fun n ↦ ?_⟩
  rw [Submodule.isOrtho_iff_inner_eq]; rintro u hu _ ⟨v, _, rfl⟩
  have hvmem : (T ^ (n + 1)) v ∈ LinearMap.range (T : H →ₗ[𝕜] H) :=
    ⟨(T ^ n) v, by rw [pow_succ', mul_def, comp_apply]; rfl⟩
  rw [inner_eq_zero_symm]
  exact Submodule.inner_right_of_mem_orthogonal hvmem hu

end Helpers

section UnilateralShift
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- `T : H →L[𝕜] H` is a **unilateral shift** if it is an isometry admitting a wandering
subspace `K` whose forward iterates span a dense subspace of `H`. -/
@[expose] def IsUnilateralShift (T : H →L[𝕜] H) : Prop :=
  Isometry T ∧ ∃ K : Submodule 𝕜 H,
    PaperLib.Submodule.IsWanderingSubspace T K ∧
      (⨆ n : ℕ, K.map (T ^ n).toLinearMap).topologicalClosure = ⊤

/-- Definitional equation for `PaperLib.ContinuousLinearMap.IsUnilateralShift`. -/
theorem isUnilateralShift_def (T : H →L[𝕜] H) :
    IsUnilateralShift T = (Isometry T ∧ ∃ K : Submodule 𝕜 H,
      PaperLib.Submodule.IsWanderingSubspace T K ∧
        (⨆ n : ℕ, K.map (T ^ n).toLinearMap).topologicalClosure = ⊤) := rfl

theorem isUnilateralShift_iff {T : H →L[𝕜] H} :
    IsUnilateralShift T ↔ Isometry T ∧ ∃ K : Submodule 𝕜 H,
      PaperLib.Submodule.IsWanderingSubspace T K ∧
        (⨆ n : ℕ, K.map (T ^ n).toLinearMap).topologicalClosure = ⊤ := Iff.rfl

/-- Every unilateral shift is an isometry. -/
theorem IsUnilateralShift.isometry {T : H →L[𝕜] H} (hT : IsUnilateralShift T) :
    Isometry T := hT.1

private theorem hasSum_starProjection_of_wandering [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : Isometry T) {K : Submodule 𝕜 H} (hK : PaperLib.Submodule.IsWanderingSubspace T K)
    (hspan : (⨆ n : ℕ, K.map (T ^ n).toLinearMap).topologicalClosure = ⊤)
    [∀ n : ℕ, (K.map (T ^ n).toLinearMap).HasOrthogonalProjection] (x : H) :
    HasSum (fun n : ℕ ↦ (K.map (T ^ n).toLinearMap).starProjection x) x := by
  have : ∀ n : ℕ, CompleteSpace ↥(K.map (T ^ n).toLinearMap) := fun n ↦
    (hK.isClosed_map_pow hT n).completeSpace_coe
  simpa only [Submodule.coe_hilbertSumEquiv_apply] using
    Submodule.hasSum_coe_hilbertSumEquiv (fun n : ℕ ↦ K.map (T ^ n).toLinearMap)
      hK.orthogonalFamily_map_pow (Submodule.topologicalClosure_eq_top_iff.mp hspan) x

/-- Any witnessing wandering subspace for a unilateral shift `T` equals `LinearMap.ker T†`. -/
theorem IsUnilateralShift.wanderingSubspace_eq_ker_adjoint [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : IsUnilateralShift T) {K : Submodule 𝕜 H}
    (hK : PaperLib.Submodule.IsWanderingSubspace T K)
    (hspan : (⨆ n : ℕ, K.map (T ^ n).toLinearMap).topologicalClosure = ⊤) :
    K = LinearMap.ker (T† : H →ₗ[𝕜] H) := by
  have : CompleteSpace K := hK.completeSpace
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  apply le_antisymm
  · intro x hx; rw [LinearMap.mem_ker, coe_coe]
    have horth : ∀ z ∈ ⨆ n : ℕ, K.map (T ^ n).toLinearMap, ⟪z, (T†) x⟫_𝕜 = 0 := by
      have hle : ⨆ n : ℕ, K.map (T ^ n).toLinearMap ≤ (𝕜 ∙ (T†) x)ᗮ := iSup_le fun n ↦ by
        rintro _ ⟨w, hw, rfl⟩
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, adjoint_inner_right]
        change ⟪T ((T ^ n) w), x⟫_𝕜 = 0; rw [← comp_apply, ← mul_def, ← pow_succ']
        simpa only [pow_zero, one_apply_eq_self] using
          hK.inner_pow_eq_zero (Nat.add_one_ne_zero n) hw hx
      exact fun z hz ↦ Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hz)
    exact inner_self_eq_zero.mp
      ((Submodule.orthogonal_closure' _ ((T†) x)).mp horth ((T†) x) (hspan.symm ▸ trivial))
  · intro x hx
    have : ∀ n : ℕ, (K.map (T ^ n).toLinearMap).HasOrthogonalProjection := fun n ↦
      hK.hasOrthogonalProjection_map_pow hT.isometry n
    have hsum := hasSum_starProjection_of_wandering hT.isometry hK hspan x
    have htail : ∀ n : ℕ, (K.map (T ^ (n + 1)).toLinearMap).starProjection x = 0 := fun n ↦ by
      obtain ⟨y, _, hy⟩ := (K.map (T ^ (n + 1)).toLinearMap).starProjection_apply_mem x
      have hmem : (K.map (T ^ (n + 1)).toLinearMap).starProjection x ∈
          LinearMap.range (T : H →ₗ[𝕜] H) := ⟨(T ^ n) y, by
        rw [← hy]; change T ((T ^ n) y) = (T ^ (n + 1)) y; rw [pow_succ', mul_def, comp_apply]⟩
      have horth : ⟪x, (K.map (T ^ (n + 1)).toLinearMap).starProjection x⟫_𝕜 = 0 := by
        rw [inner_eq_zero_symm]
        exact Submodule.inner_right_of_mem_orthogonal hmem (T.orthogonal_range ▸ hx)
      have hre := Submodule.re_inner_starProjection_eq_normSq (K.map (T ^ (n + 1)).toLinearMap) x
      rw [inner_re_symm, horth, map_zero] at hre
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hre.symm)
    have hmap0 : K.map (T ^ 0).toLinearMap = K := by ext z; simp
    have hconst : HasSum (fun n : ℕ ↦ (K.map (T ^ n).toLinearMap).starProjection x)
        (K.starProjection x) := by
      convert hasSum_single 0 fun n hn ↦ ?_
      · simp only [hmap0]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; exact htail m
    rw [hsum.unique hconst]; exact K.starProjection_apply_mem x

/-- For a unilateral shift `T` on a Hilbert space, `LinearMap.ker T†` is wandering. -/
theorem IsUnilateralShift.isWanderingSubspace_ker_adjoint [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : IsUnilateralShift T) :
    PaperLib.Submodule.IsWanderingSubspace T (LinearMap.ker (T† : H →ₗ[𝕜] H)) := by
  obtain ⟨K, hK, hspan⟩ := hT.2; rwa [← hT.wanderingSubspace_eq_ker_adjoint hK hspan]

/-- Every `x : H` expands unconditionally along the iterates of `LinearMap.ker T†`. -/
theorem IsUnilateralShift.hasSum_starProjection [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : IsUnilateralShift T)
    [∀ n : ℕ, ((LinearMap.ker (T† : H →ₗ[𝕜] H)).map (T ^ n).toLinearMap).HasOrthogonalProjection]
    (x : H) :
    HasSum
      (fun n : ℕ ↦ ((LinearMap.ker (T† : H →ₗ[𝕜] H)).map (T ^ n).toLinearMap).starProjection x)
      x := by
  obtain ⟨K, hK, hspan⟩ := hT.2
  have hKeq := hT.wanderingSubspace_eq_ker_adjoint hK hspan; subst hKeq
  exact hasSum_starProjection_of_wandering hT.isometry hK hspan x

/-- For a unilateral shift `T` on a Hilbert space, `(T† ^ n) x → 0` for every `x : H`. -/
theorem IsUnilateralShift.tendsto_adjoint_pow_zero [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : IsUnilateralShift T) (x : H) : Tendsto (fun n : ℕ ↦ (T† ^ n) x) atTop (𝓝 0) := by
  have hinst : ∀ n : ℕ,
      ((LinearMap.ker (T† : H →ₗ[𝕜] H)).map (T ^ n).toLinearMap).HasOrthogonalProjection :=
    fun n ↦ hT.isWanderingSubspace_ker_adjoint.hasOrthogonalProjection_map_pow hT.isometry n
  have : ∀ n : ℕ,
      ((LinearMap.range (T : H →ₗ[𝕜] H))ᗮ.map (T ^ n).toLinearMap).HasOrthogonalProjection :=
    fun n ↦ by simpa [T.orthogonal_range] using hinst n
  have htele : ∀ n : ℕ, x - (T ^ n) ((T† ^ n) x) = ∑ k ∈ Finset.range n,
      ((LinearMap.ker (T† : H →ₗ[𝕜] H)).map (T ^ k).toLinearMap).starProjection x := fun n ↦ by
    simpa [T.orthogonal_range] using
      sub_pow_mul_adjoint_pow_eq_sum_starProjection_orthogonal_range hT.isometry n x
  have hpow_tend : Tendsto (fun n : ℕ ↦ (T ^ n) ((T† ^ n) x)) atTop (𝓝 0) := by
    simpa only [sub_sub_cancel, sub_self] using (tendsto_const_nhds (x := x)).sub
      ((hT.hasSum_starProjection x).tendsto_sum_nat.congr fun n ↦ (htele n).symm)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    ((by simpa only [norm_zero] using hpow_tend.norm :
        Tendsto (fun n : ℕ ↦ ‖(T ^ n) ((T† ^ n) x)‖) atTop (𝓝 0)).congr fun n ↦
      (isometry_pow_clm hT.isometry n).norm_map_of_map_zero (map_zero _) _)

/-- An isometry `T` on a Hilbert space is a unilateral shift iff `(T† ^ n) x → 0` for all `x`. -/
theorem isUnilateralShift_iff_tendsto_adjoint_pow_zero [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : Isometry T) :
    IsUnilateralShift T ↔ ∀ x : H, Tendsto (fun n : ℕ ↦ (T† ^ n) x) atTop (𝓝 0) := by
  refine ⟨fun h x ↦ h.tendsto_adjoint_pow_zero x, fun htend ↦ ⟨hT, ?_⟩⟩
  let K : Submodule 𝕜 H := (LinearMap.range (T : H →ₗ[𝕜] H))ᗮ
  have hK : PaperLib.Submodule.IsWanderingSubspace T K := isWanderingSubspace_orthogonal_range hT
  refine ⟨K, hK, ?_⟩
  rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]; intro x hx
  have : ∀ k : ℕ, (K.map (T ^ k).toLinearMap).HasOrthogonalProjection := fun k ↦
    hK.hasOrthogonalProjection_map_pow hT k
  have hproj0 : ∀ k : ℕ, (K.map (T ^ k).toLinearMap).starProjection x = 0 := fun k ↦
    (Submodule.starProjection_apply_eq_zero_iff _).mpr
      (Submodule.orthogonal_le (le_iSup (fun m ↦ K.map (T ^ m).toLinearMap) k) hx)
  have hx_eq : ∀ n : ℕ, (T ^ n) ((T† ^ n) x) = x := fun n ↦ by
    have htele := sub_pow_mul_adjoint_pow_eq_sum_starProjection_orthogonal_range hT n x
    rw [Finset.sum_eq_zero fun k _ ↦ hproj0 k, sub_eq_zero] at htele; exact htele.symm
  have hnorm_eq : ∀ n : ℕ, ‖(T† ^ n) x‖ = ‖x‖ := fun n ↦ by
    have hn := (isometry_pow_clm hT n).norm_map_of_map_zero (map_zero _) ((T† ^ n) x)
    rw [hx_eq n] at hn; exact hn.symm
  exact (Submodule.mem_bot 𝕜).mpr (norm_eq_zero.mp (tendsto_nhds_unique
    (tendsto_const_nhds.congr fun n ↦ (hnorm_eq n).symm)
    (by simpa only [norm_zero] using (htend x).norm)))

end UnilateralShift

/-! ### Section 3: Canonical Wold Subspaces -/

section CanonicalSubspaces
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The **canonical Wold unitary subspace** `⨅ n : ℕ, LinearMap.range (T ^ n : H →ₗ[𝕜] H)`. -/
@[expose] def woldUnitarySubspace (T : H →L[𝕜] H) : Submodule 𝕜 H :=
  ⨅ n : ℕ, LinearMap.range ((T ^ n : H →L[𝕜] H) : H →ₗ[𝕜] H)

/-- Definitional equation for `PaperLib.ContinuousLinearMap.woldUnitarySubspace`. -/
theorem woldUnitarySubspace_def (T : H →L[𝕜] H) :
    woldUnitarySubspace T = ⨅ n : ℕ, LinearMap.range ((T ^ n : H →L[𝕜] H) : H →ₗ[𝕜] H) := rfl

theorem mem_woldUnitarySubspace_iff {T : H →L[𝕜] H} {x : H} :
    x ∈ woldUnitarySubspace T ↔ ∀ n : ℕ, ∃ y : H, (T ^ n) y = x := by
  simp only [woldUnitarySubspace, Submodule.mem_iInf, LinearMap.mem_range, coe_coe]

/-- For an isometry `T` on a Hilbert space, `woldUnitarySubspace T` is closed. -/
theorem isClosed_woldUnitarySubspace [CompleteSpace H] {T : H →L[𝕜] H} (hT : Isometry T) :
    IsClosed (woldUnitarySubspace T : Set H) := by
  rw [woldUnitarySubspace_def, Submodule.coe_iInf]
  exact isClosed_iInter fun n ↦
    (show (LinearMap.range ((T ^ n : H →L[𝕜] H) : H →ₗ[𝕜] H) : Set H) = Set.range (T ^ n) from rfl)
      ▸ (isometry_pow_clm hT n).isUniformInducing.isComplete_range.isClosed

/-- For an isometry `T` on a Hilbert space, `woldUnitarySubspace T` is complete. -/
theorem completeSpace_woldUnitarySubspace [CompleteSpace H] {T : H →L[𝕜] H} (hT : Isometry T) :
    CompleteSpace (woldUnitarySubspace T) := (isClosed_woldUnitarySubspace hT).completeSpace_coe

/-- Characterization of `woldUnitarySubspace T` by `(T ^ n) ((T† ^ n) x) = x` for all `n`. -/
theorem mem_woldUnitarySubspace_iff_pow_mul_adjoint_pow [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : Isometry T) {x : H} :
    x ∈ woldUnitarySubspace T ↔ ∀ n : ℕ, (T ^ n) ((T† ^ n) x) = x := by
  rw [mem_woldUnitarySubspace_iff]
  refine forall_congr' fun n ↦ ⟨?_, fun h ↦ ⟨(T† ^ n) x, h⟩⟩
  have := hasOrthogonalProjection_range_of_isometry (isometry_pow_clm hT n)
  rintro ⟨y, rfl⟩
  have hmul : (T ^ n) ((T† ^ n) ((T ^ n) y)) = ((T ^ n) ∘L (T ^ n)†) ((T ^ n) y) := by
    rw [comp_apply, adjoint_pow_clm]
  rw [hmul, ← starProjection_range_of_isometry (isometry_pow_clm hT n)]
  exact Submodule.starProjection_eq_self_iff.mpr ⟨y, rfl⟩

/-- Characterization of `woldUnitarySubspace T` by `‖(T† ^ n) x‖ = ‖x‖` for all `n`. -/
theorem mem_woldUnitarySubspace_iff_norm_adjoint_pow [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : Isometry T) {x : H} :
    x ∈ woldUnitarySubspace T ↔ ∀ n : ℕ, ‖(T† ^ n) x‖ = ‖x‖ := by
  rw [mem_woldUnitarySubspace_iff]
  refine forall_congr' fun n ↦ ?_
  have := hasOrthogonalProjection_range_of_isometry (isometry_pow_clm hT n)
  have hnorm : ‖(LinearMap.range ((T ^ n : H →L[𝕜] H) : H →ₗ[𝕜] H)).starProjection x‖ =
      ‖(T† ^ n) x‖ := by
    rw [starProjection_range_of_isometry (isometry_pow_clm hT n), comp_apply, adjoint_pow_clm]
    exact (isometry_pow_clm hT n).norm_map_of_map_zero (map_zero _) _
  rw [← hnorm, ← Submodule.mem_iff_norm_starProjection]; rfl

/-- The **canonical Wold wandering subspace** `(LinearMap.range (T : H →ₗ[𝕜] H))ᗮ`. -/
@[expose] def woldWanderingSubspace (T : H →L[𝕜] H) : Submodule 𝕜 H :=
  (LinearMap.range (T : H →ₗ[𝕜] H))ᗮ

/-- Definitional equation for `PaperLib.ContinuousLinearMap.woldWanderingSubspace`. -/
theorem woldWanderingSubspace_def (T : H →L[𝕜] H) :
    woldWanderingSubspace T = (LinearMap.range (T : H →ₗ[𝕜] H))ᗮ := rfl

/-- On a Hilbert space, `woldWanderingSubspace T` equals `LinearMap.ker T†`. -/
theorem woldWanderingSubspace_eq_ker_adjoint [CompleteSpace H] (T : H →L[𝕜] H) :
    woldWanderingSubspace T = LinearMap.ker (T† : H →ₗ[𝕜] H) := by
  rw [woldWanderingSubspace_def, T.orthogonal_range]

/-- `woldWanderingSubspace T` is always closed. -/
theorem isClosed_woldWanderingSubspace (T : H →L[𝕜] H) :
    IsClosed (woldWanderingSubspace T : Set H) := Submodule.isClosed_orthogonal _

/-- On a Hilbert space, `woldWanderingSubspace T` is complete. -/
instance instCompleteSpaceWoldWanderingSubspace [CompleteSpace H] (T : H →L[𝕜] H) :
    CompleteSpace (woldWanderingSubspace T) :=
  (isClosed_woldWanderingSubspace T).completeSpace_coe

/-- For an isometry `T`, `woldWanderingSubspace T` is a wandering subspace for `T`. -/
theorem isWanderingSubspace_woldWanderingSubspace {T : H →L[𝕜] H} (hT : Isometry T) :
    PaperLib.Submodule.IsWanderingSubspace T (woldWanderingSubspace T) :=
  isWanderingSubspace_orthogonal_range hT

/-- The **canonical Wold shift subspace** generated by `woldWanderingSubspace T`. -/
@[expose] def woldShiftSubspace (T : H →L[𝕜] H) : Submodule 𝕜 H :=
  (⨆ n : ℕ, (woldWanderingSubspace T).map (T ^ n).toLinearMap).topologicalClosure

/-- Definitional equation for `PaperLib.ContinuousLinearMap.woldShiftSubspace`. -/
theorem woldShiftSubspace_def (T : H →L[𝕜] H) :
    woldShiftSubspace T =
      (⨆ n : ℕ, (woldWanderingSubspace T).map (T ^ n).toLinearMap).topologicalClosure := rfl

/-- `woldShiftSubspace T` is always closed. -/
theorem isClosed_woldShiftSubspace (T : H →L[𝕜] H) :
    IsClosed (woldShiftSubspace T : Set H) := Submodule.isClosed_topologicalClosure _

/-- On a Hilbert space, `woldShiftSubspace T` is complete. -/
theorem completeSpace_woldShiftSubspace [CompleteSpace H] (T : H →L[𝕜] H) :
    CompleteSpace (woldShiftSubspace T) := (isClosed_woldShiftSubspace T).completeSpace_coe

/-- On a Hilbert space, `woldShiftSubspace T` is a complete subspace. -/
instance instCompleteSpaceWoldShiftSubspace [CompleteSpace H] (T : H →L[𝕜] H) :
    CompleteSpace (woldShiftSubspace T) := completeSpace_woldShiftSubspace T

end CanonicalSubspaces

/-! ### Section 4: The Wold Decomposition Theorem -/

section WoldDecomposition
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Telescoping Wold identity**: `x - (T ^ n) ((T† ^ n) x)` equals the sum of orthogonal
projections onto `(woldWanderingSubspace T).map (T ^ k).toLinearMap` for `k < n`. -/
theorem sub_pow_mul_adjoint_pow_eq_sum_starProjection_woldWanderingSubspace [CompleteSpace H]
    {T : H →L[𝕜] H} (hT : Isometry T)
    [∀ k : ℕ, ((woldWanderingSubspace T).map (T ^ k).toLinearMap).HasOrthogonalProjection]
    (n : ℕ) (x : H) :
    x - (T ^ n) ((T† ^ n) x) = ∑ k ∈ Finset.range n,
      ((woldWanderingSubspace T).map (T ^ k).toLinearMap).starProjection x := by
  have : ∀ k : ℕ,
      ((LinearMap.range (T : H →ₗ[𝕜] H))ᗮ.map (T ^ k).toLinearMap).HasOrthogonalProjection :=
    ‹_›
  exact sub_pow_mul_adjoint_pow_eq_sum_starProjection_orthogonal_range hT n x

/-- The orthogonal complement of `woldShiftSubspace T` is `woldUnitarySubspace T`. -/
theorem orthogonal_woldShiftSubspace_eq_woldUnitarySubspace [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : Isometry T) : (woldShiftSubspace T)ᗮ = woldUnitarySubspace T := by
  have : ∀ k : ℕ, ((woldWanderingSubspace T).map (T ^ k).toLinearMap).HasOrthogonalProjection :=
    fun k ↦ (isWanderingSubspace_woldWanderingSubspace hT).hasOrthogonalProjection_map_pow hT k
  ext x
  rw [woldShiftSubspace_def, Submodule.orthogonal_closure,
    mem_woldUnitarySubspace_iff_pow_mul_adjoint_pow hT]
  refine ⟨fun hx n ↦ ?_, fun hx ↦ ?_⟩
  · have hzero : ∀ k : ℕ,
        ((woldWanderingSubspace T).map (T ^ k).toLinearMap).starProjection x = 0 :=
      fun k ↦ (Submodule.starProjection_apply_eq_zero_iff _).mpr (Submodule.orthogonal_le
        (le_iSup (fun m ↦ (woldWanderingSubspace T).map (T ^ m).toLinearMap) k) hx)
    have htele := sub_pow_mul_adjoint_pow_eq_sum_starProjection_woldWanderingSubspace hT n x
    rw [Finset.sum_eq_zero fun k _ ↦ hzero k, sub_eq_zero] at htele; exact htele.symm
  · rw [Submodule.mem_orthogonal]; intro y hy
    have hxperp : ∀ k : ℕ, x ∈ ((woldWanderingSubspace T).map (T ^ k).toLinearMap)ᗮ := fun k ↦ by
      rw [← Submodule.starProjection_apply_eq_zero_iff]
      have h1 := sub_pow_mul_adjoint_pow_eq_sum_starProjection_woldWanderingSubspace hT k x
      have h2 := sub_pow_mul_adjoint_pow_eq_sum_starProjection_woldWanderingSubspace hT (k + 1) x
      rw [hx k, sub_self] at h1
      rw [hx (k + 1), sub_self, Finset.sum_range_succ, ← h1, zero_add] at h2; exact h2.symm
    have hmem : ⨆ k : ℕ, (woldWanderingSubspace T).map (T ^ k).toLinearMap ≤ (𝕜 ∙ x)ᗮ :=
      iSup_le fun k z hz ↦ Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        (Submodule.inner_right_of_mem_orthogonal hz (hxperp k))
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hmem hy)

/-- The orthogonal complement of `woldUnitarySubspace T` is `woldShiftSubspace T`. -/
theorem orthogonal_woldUnitarySubspace_eq_woldShiftSubspace [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : Isometry T) : (woldUnitarySubspace T)ᗮ = woldShiftSubspace T := by
  rw [← orthogonal_woldShiftSubspace_eq_woldUnitarySubspace hT, Submodule.orthogonal_orthogonal]

/-- `woldUnitarySubspace T` and `woldShiftSubspace T` are orthogonal. -/
theorem isOrtho_woldUnitarySubspace_woldShiftSubspace [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : Isometry T) : (woldUnitarySubspace T).IsOrtho (woldShiftSubspace T) := by
  rw [← orthogonal_woldShiftSubspace_eq_woldUnitarySubspace hT]
  exact Submodule.isOrtho_orthogonal_left _

/-- `woldUnitarySubspace T` and `woldShiftSubspace T` span `H`. -/
theorem sup_woldUnitarySubspace_woldShiftSubspace_eq_top [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : Isometry T) : woldUnitarySubspace T ⊔ woldShiftSubspace T = ⊤ := by
  rw [← orthogonal_woldShiftSubspace_eq_woldUnitarySubspace hT, sup_comm]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- `woldUnitarySubspace T` is `T`-invariant. -/
theorem woldUnitarySubspace_mapsTo (T : H →L[𝕜] H) :
    ∀ x ∈ woldUnitarySubspace T, T x ∈ woldUnitarySubspace T := by
  intro x hx; rw [mem_woldUnitarySubspace_iff] at hx ⊢
  rintro (_ | m)
  · exact ⟨T x, rfl⟩
  · obtain ⟨y, hy⟩ := hx m; exact ⟨y, by rw [pow_succ', mul_def, comp_apply, hy]⟩

/-- `woldShiftSubspace T` is `T`-invariant. -/
theorem woldShiftSubspace_mapsTo (T : H →L[𝕜] H) :
    ∀ x ∈ woldShiftSubspace T, T x ∈ woldShiftSubspace T := by
  intro x hx; rw [woldShiftSubspace_def] at hx ⊢
  have himg : T ''
      ((⨆ n : ℕ, (woldWanderingSubspace T).map (T ^ n).toLinearMap : Submodule 𝕜 H) : Set H) ⊆
      ((⨆ n : ℕ, (woldWanderingSubspace T).map (T ^ n).toLinearMap : Submodule 𝕜 H) : Set H) := by
    rintro _ ⟨y, hy, rfl⟩
    have hle : (⨆ n : ℕ, (woldWanderingSubspace T).map (T ^ n).toLinearMap).map T.toLinearMap ≤
        ⨆ n : ℕ, (woldWanderingSubspace T).map (T ^ n).toLinearMap :=
      Submodule.map_le_iff_le_comap.mpr <| iSup_le fun n ↦ by
        rintro _ ⟨w, hw, rfl⟩; refine Submodule.mem_iSup_of_mem (n + 1) ⟨w, hw, ?_⟩
        change (T ^ (n + 1)) w = T ((T ^ n) w); rw [pow_succ', mul_def, comp_apply]
    exact hle (Submodule.mem_map_of_mem hy)
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx ⊢
  exact (image_closure_subset_closure_image T.continuous).trans (closure_mono himg) ⟨x, hx, rfl⟩

/-- On a Hilbert space, `woldUnitarySubspace T` reduces any isometry `T`. -/
theorem isReducing_woldUnitarySubspace [CompleteSpace H] {T : H →L[𝕜] H} (hT : Isometry T) :
    (woldUnitarySubspace T).IsReducing (T : Module.End 𝕜 H) := by
  rw [Submodule.isReducing_iff, orthogonal_woldUnitarySubspace_eq_woldShiftSubspace hT,
    Module.End.mem_invtSubmodule_iff_forall_mem_of_mem,
    Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  exact ⟨woldUnitarySubspace_mapsTo T, woldShiftSubspace_mapsTo T⟩

/-- On a Hilbert space, `woldShiftSubspace T` reduces any isometry `T`. -/
theorem isReducing_woldShiftSubspace [CompleteSpace H] {T : H →L[𝕜] H} (hT : Isometry T) :
    (woldShiftSubspace T).IsReducing (T : Module.End 𝕜 H) := by
  rw [← orthogonal_woldUnitarySubspace_eq_woldShiftSubspace hT]
  have : CompleteSpace (woldUnitarySubspace T) := completeSpace_woldUnitarySubspace hT
  have : (woldUnitarySubspace T).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  exact (Submodule.isReducing_orthogonal_iff (woldUnitarySubspace T) (T : Module.End 𝕜 H)).mpr
    (isReducing_woldUnitarySubspace hT)

/-- The restriction of an isometry `T` to `woldUnitarySubspace T` is surjective. -/
theorem surjective_restrict_woldUnitarySubspace {T : H →L[𝕜] H} (hT : Isometry T) :
    Function.Surjective (T.restrict (woldUnitarySubspace_mapsTo T)) := by
  rintro ⟨x, hx⟩; rw [mem_woldUnitarySubspace_iff] at hx
  obtain ⟨y, hy⟩ := hx 1; rw [pow_one] at hy
  refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
  rw [mem_woldUnitarySubspace_iff]; intro m
  obtain ⟨z, hz⟩ := hx (m + 1)
  exact ⟨z, hT.injective (by rw [hy, ← hz, pow_succ', mul_def, comp_apply])⟩

/-- Linear isometric equivalence `woldUnitarySubspace T ≃ₗᵢ[𝕜] woldUnitarySubspace T` induced
by an isometry `T`. -/
@[expose] def woldUnitarySubspaceEquiv {T : H →L[𝕜] H} (hT : Isometry T) :
    ↥(woldUnitarySubspace T) ≃ₗᵢ[𝕜] ↥(woldUnitarySubspace T) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (T.restrict (woldUnitarySubspace_mapsTo T)).toLinearMap
      norm_map' x := hT.norm_map_of_map_zero (map_zero T) (x : H) }
    (surjective_restrict_woldUnitarySubspace hT)

/-- Definitional equation for `PaperLib.ContinuousLinearMap.woldUnitarySubspaceEquiv`. -/
theorem woldUnitarySubspaceEquiv_def {T : H →L[𝕜] H} (hT : Isometry T) :
    woldUnitarySubspaceEquiv hT =
      LinearIsometryEquiv.ofSurjective
        { toLinearMap := (T.restrict (woldUnitarySubspace_mapsTo T)).toLinearMap
          norm_map' x := hT.norm_map_of_map_zero (map_zero T) (x : H) }
        (surjective_restrict_woldUnitarySubspace hT) := rfl

@[simp, grind =]
theorem woldUnitarySubspaceEquiv_apply {T : H →L[𝕜] H} (hT : Isometry T)
    (x : woldUnitarySubspace T) :
    (woldUnitarySubspaceEquiv hT x : H) = T (x : H) := rfl

/-- On a Hilbert space, the restriction of an isometry `T` to `woldUnitarySubspace T` is
unitary. -/
theorem restrict_woldUnitarySubspace_mem_unitary {T : H →L[𝕜] H}
    (hT : Isometry T) [CompleteSpace ↥(woldUnitarySubspace T)] :
    T.restrict (woldUnitarySubspace_mapsTo T) ∈
      unitary (↥(woldUnitarySubspace T) →L[𝕜] ↥(woldUnitarySubspace T)) := by
  have he : (woldUnitarySubspaceEquiv hT :
      ↥(woldUnitarySubspace T) →L[𝕜] ↥(woldUnitarySubspace T)) =
      T.restrict (woldUnitarySubspace_mapsTo T) := by ext x; rfl
  rw [← he,
    ← Unitary.coe_symm_linearIsometryEquiv_apply (woldUnitarySubspaceEquiv hT)]
  exact (Unitary.linearIsometryEquiv.symm (woldUnitarySubspaceEquiv hT)).property

private theorem restrict_pow_coe {T : H →L[𝕜] H} {M : Submodule 𝕜 H}
    (hM : ∀ x ∈ M, T x ∈ M) (n : ℕ) (x : M) :
    (((T.restrict hM ^ n) x : M) : H) = (T ^ n) (x : H) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_def, mul_def, comp_apply, comp_apply, coe_restrict_apply, ih]

private theorem orthogonal_iSup_comap_woldShiftSubspace_eq_bot (T : H →L[𝕜] H)
    (M : ℕ → Submodule 𝕜 ↥(woldShiftSubspace T))
    (hM_mem : ∀ n w, w ∈ (woldWanderingSubspace T).map (T ^ n).toLinearMap →
      ∃ y ∈ M n, (y : H) = w) : (⨆ n : ℕ, M n)ᗮ = ⊥ := by
  rw [eq_bot_iff]; intro y hy
  have hy_orth : (y : H) ∈ (⨆ n : ℕ, (woldWanderingSubspace T).map (T ^ n).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro z hz
    have hle : ⨆ n : ℕ, (woldWanderingSubspace T).map (T ^ n).toLinearMap ≤ (𝕜 ∙ (y : H))ᗮ :=
      iSup_le fun n w hw ↦ by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        obtain ⟨u, hu, rfl⟩ := hM_mem n w hw
        exact (Submodule.mem_orthogonal _ _).mp hy u (Submodule.mem_iSup_of_mem n hu)
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hz)
  rw [← Submodule.orthogonal_closure, ← woldShiftSubspace_def] at hy_orth
  exact Subtype.ext ((Submodule.mem_bot 𝕜).mp
    ((woldShiftSubspace T).inf_orthogonal_eq_bot ▸ ⟨y.2, hy_orth⟩))

/-- On a Hilbert space, the restriction of an isometry `T` to `woldShiftSubspace T` is a
unilateral shift. -/
theorem isUnilateralShift_restrict_woldShiftSubspace [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : Isometry T) : IsUnilateralShift (T.restrict (woldShiftSubspace_mapsTo T)) := by
  have hTs_iso : Isometry (T.restrict (woldShiftSubspace_mapsTo T)) := by
    rw [AddMonoidHomClass.isometry_iff_norm]; intro x
    rw [← Submodule.norm_coe, coe_restrict_apply, ← Submodule.norm_coe]
    exact hT.norm_map_of_map_zero (map_zero T) (x : H)
  let K₀ : Submodule 𝕜 ↥(woldShiftSubspace T) :=
    (woldWanderingSubspace T).comap (woldShiftSubspace T).subtype
  have hK₀_wand :
      PaperLib.Submodule.IsWanderingSubspace (T.restrict (woldShiftSubspace_mapsTo T)) K₀ := by
    refine ⟨(isClosed_woldWanderingSubspace T).preimage continuous_subtype_val, fun p q hpq ↦ ?_⟩
    dsimp only; rw [Submodule.isOrtho_iff_inner_eq]; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change ⟪(((T.restrict (woldShiftSubspace_mapsTo T) ^ p) x : ↥(woldShiftSubspace T)) : H),
      (((T.restrict (woldShiftSubspace_mapsTo T) ^ q) y : ↥(woldShiftSubspace T)) : H)⟫_𝕜 = 0
    rw [restrict_pow_coe, restrict_pow_coe]
    exact (isWanderingSubspace_woldWanderingSubspace hT).inner_pow_eq_zero hpq hx hy
  refine ⟨hTs_iso, K₀, hK₀_wand, ?_⟩
  rw [Submodule.topologicalClosure_eq_top_iff]
  have hK_le : woldWanderingSubspace T ≤ woldShiftSubspace T := fun w hw ↦
    Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem 0 ⟨w, hw, by simp⟩)
  refine orthogonal_iSup_comap_woldShiftSubspace_eq_bot T _ fun n w hw ↦ ?_
  obtain ⟨z, hz, rfl⟩ := hw
  exact ⟨(T.restrict (woldShiftSubspace_mapsTo T) ^ n) ⟨z, hK_le hz⟩,
    ⟨⟨z, hK_le hz⟩, hz, rfl⟩, restrict_pow_coe _ n _⟩

/-- Every `x ∈ woldShiftSubspace T` expands unconditionally along the iterates of
`woldWanderingSubspace T`. -/
theorem hasSum_starProjection_woldShiftSubspace [CompleteSpace H] {T : H →L[𝕜] H} (hT : Isometry T)
    [∀ n : ℕ, ((woldWanderingSubspace T).map (T ^ n).toLinearMap).HasOrthogonalProjection]
    {x : H} (hx : x ∈ woldShiftSubspace T) :
    HasSum
      (fun n : ℕ ↦ ((woldWanderingSubspace T).map (T ^ n).toLinearMap).starProjection x) x := by
  have hK := isWanderingSubspace_woldWanderingSubspace hT
  let M : ℕ → Submodule 𝕜 ↥(woldShiftSubspace T) := fun n ↦
    ((woldWanderingSubspace T).map (T ^ n).toLinearMap).comap (woldShiftSubspace T).subtype
  have hM_le : ∀ n : ℕ,
      (woldWanderingSubspace T).map (T ^ n).toLinearMap ≤ woldShiftSubspace T :=
    fun n ↦ (le_iSup (fun m ↦ (woldWanderingSubspace T).map (T ^ m).toLinearMap) n).trans
      (Submodule.le_topologicalClosure _)
  have : ∀ n : ℕ, CompleteSpace ↥(M n) := fun n ↦
    ((hK.isClosed_map_pow hT n).preimage continuous_subtype_val).completeSpace_coe
  have hM_orth : OrthogonalFamily 𝕜 (fun n ↦ ↥(M n)) (fun n ↦ (M n).subtypeₗᵢ) := by
    apply OrthogonalFamily.of_pairwise; intro p q hpq; dsimp only [Function.onFun]
    rw [Submodule.isOrtho_iff_inner_eq]; intro u hu v hv; exact (hK.isOrtho hpq).inner_eq hu hv
  have hM_tot : (⨆ n : ℕ, M n)ᗮ = ⊥ :=
    orthogonal_iSup_comap_woldShiftSubspace_eq_bot T M fun n w hw ↦ ⟨⟨w, hM_le n hw⟩, hw, rfl⟩
  have hsum_sub :
      HasSum (fun n : ℕ ↦ ((M n).starProjection ⟨x, hx⟩ : ↥(woldShiftSubspace T)))
        ⟨x, hx⟩ := by
    simpa only [Submodule.coe_hilbertSumEquiv_apply] using
      Submodule.hasSum_coe_hilbertSumEquiv M hM_orth hM_tot ⟨x, hx⟩
  refine ((woldShiftSubspace T).subtypeL.hasSum hsum_sub).congr_fun fun n ↦ ?_
  rw [Submodule.subtypeL_apply]
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := (woldWanderingSubspace T).map (T ^ n).toLinearMap) (u := x)
    ((M n).starProjection_apply_mem ⟨x, hx⟩)
    fun w hw ↦ (M n).starProjection_inner_eq_zero ⟨x, hx⟩ ⟨w, hM_le n hw⟩ hw

end WoldDecomposition

/-! ### Section 5: Asymptotics and Uniqueness -/

section AsymptoticsAndUniqueness
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private theorem adjoint_pow_restrict_coe [CompleteSpace H] {T : H →L[𝕜] H}
    {M : Submodule 𝕜 H} [CompleteSpace M] (hRed : M.IsReducing (T : Module.End 𝕜 H))
    (hM : ∀ x ∈ M, T x ∈ M) (n : ℕ) (x : M) :
    (((T.restrict hM)† ^ n) x : H) = (T† ^ n) (x : H) := by
  have hMadj : ∀ z ∈ M, (T†) z ∈ M := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
    ((isReducing_iff_mem_invtSubmodule_adjoint.mp hRed).2)
  rw [adjoint_restrict hM hMadj]; exact restrict_pow_coe hMadj n x

/-- On a Hilbert space, `(T† ^ n) x → 0` as `n → ∞` for every `x ∈ woldShiftSubspace T`. -/
theorem tendsto_adjoint_pow_zero_of_mem_woldShiftSubspace [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : Isometry T) {x : H} (hx : x ∈ woldShiftSubspace T) :
    Tendsto (fun n : ℕ ↦ (T† ^ n) x) atTop (𝓝 0) := by
  have hcoe := ((woldShiftSubspace T).subtypeL.continuous.tendsto 0).comp
    ((isUnilateralShift_restrict_woldShiftSubspace hT).tendsto_adjoint_pow_zero ⟨x, hx⟩)
  simp only [Function.comp_def, Submodule.subtypeL_apply, Submodule.coe_zero] at hcoe
  exact hcoe.congr fun n ↦
    adjoint_pow_restrict_coe (isReducing_woldShiftSubspace hT) (woldShiftSubspace_mapsTo T) n
      ⟨x, hx⟩

/-- For every `x ∈ woldUnitarySubspace T` and `n : ℕ`, `‖(T† ^ n) x‖ = ‖x‖`. -/
theorem norm_adjoint_pow_eq_of_mem_woldUnitarySubspace [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : Isometry T) {x : H} (hx : x ∈ woldUnitarySubspace T) (n : ℕ) :
    ‖(T† ^ n) x‖ = ‖x‖ := (mem_woldUnitarySubspace_iff_norm_adjoint_pow hT).mp hx n

/-- For any isometry `T` on a Hilbert space and `x : H`,
`‖(T† ^ n) x‖ → ‖(woldUnitarySubspace T).starProjection x‖` as `n → ∞`. -/
theorem tendsto_norm_adjoint_pow_of_isometry [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : Isometry T) [(woldUnitarySubspace T).HasOrthogonalProjection] (x : H) :
    Tendsto (fun n : ℕ ↦ ‖(T† ^ n) x‖) atTop
      (𝓝 ‖(woldUnitarySubspace T).starProjection x‖) := by
  let u := (woldUnitarySubspace T).starProjection x
  let v := (woldShiftSubspace T).starProjection x
  have hadd : u + v = x := by
    have hv_eq : v = (woldUnitarySubspace T)ᗮ.starProjection x := by
      simp only [v, orthogonal_woldUnitarySubspace_eq_woldShiftSubspace hT]
    rw [hv_eq]; exact (woldUnitarySubspace T).starProjection_add_starProjection_orthogonal x
  have hpow_mem : ∀ {M : Submodule 𝕜 H} [M.HasOrthogonalProjection],
      M.IsReducing (T : Module.End 𝕜 H) → ∀ {w : H}, w ∈ M → ∀ n : ℕ, (T† ^ n) w ∈ M := by
    intro M _ hRed w hw n
    have hM : ∀ z ∈ M, (T†) z ∈ M := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
      ((isReducing_iff_mem_invtSubmodule_adjoint.mp hRed).2)
    induction n with
    | zero => simpa only [pow_zero, one_apply_eq_self] using hw
    | succ n ih => rw [pow_succ', mul_def, comp_apply]; exact hM _ ih
  have hsq_eq : ∀ n : ℕ, ‖(T† ^ n) x‖ ^ 2 = ‖u‖ ^ 2 + ‖(T† ^ n) v‖ ^ 2 := fun n ↦ by
    have horth : ⟪(T† ^ n) u, (T† ^ n) v⟫_𝕜 = 0 :=
      (isOrtho_woldUnitarySubspace_woldShiftSubspace hT).inner_eq
        (hpow_mem (isReducing_woldUnitarySubspace hT)
          ((woldUnitarySubspace T).starProjection_apply_mem x) n)
        (hpow_mem (isReducing_woldShiftSubspace hT)
          ((woldShiftSubspace T).starProjection_apply_mem x) n)
    rw [show (T† ^ n) x = (T† ^ n) u + (T† ^ n) v by rw [← hadd, map_add]]
    simp only [sq]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq, ← sq,
      norm_adjoint_pow_eq_of_mem_woldUnitarySubspace hT
        ((woldUnitarySubspace T).starProjection_apply_mem x) n]
  have hv2 : Tendsto (fun n : ℕ ↦ ‖(T† ^ n) v‖ ^ 2) atTop (𝓝 0) := by
    simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      (tendsto_adjoint_pow_zero_of_mem_woldShiftSubspace hT
        ((woldShiftSubspace T).starProjection_apply_mem x)).norm.pow 2
  have hsq_tend : Tendsto (fun n : ℕ ↦ ‖(T† ^ n) x‖ ^ 2) atTop (𝓝 (‖u‖ ^ 2)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hv2).congr fun n ↦ (hsq_eq n).symm
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto (‖u‖ ^ 2)).comp hsq_tend

/-- **Uniqueness of the Wold decomposition**: if `H₀` and `H₁` are closed pairwise orthogonal
subspaces spanning `H`, both `T`-invariant, with `T.restrict h₀` surjective (or unitary) and
`T.restrict h₁` a unilateral shift, then `H₀ = woldUnitarySubspace T` and
`H₁ = woldShiftSubspace T`. -/
theorem woldDecomposition_unique [CompleteSpace H] {T : H →L[𝕜] H} (hT : Isometry T)
    {H₀ H₁ : Submodule 𝕜 H} (hH₀ : IsClosed (H₀ : Set H)) (hH₁ : IsClosed (H₁ : Set H))
    (horth : H₀.IsOrtho H₁) (htop : H₀ ⊔ H₁ = ⊤)
    (h₀ : ∀ x ∈ H₀, T x ∈ H₀) (h₁ : ∀ x ∈ H₁, T x ∈ H₁)
    (hsurj : Function.Surjective (T.restrict h₀))
    (hshift : IsUnilateralShift (T.restrict h₁)) :
    H₀ = woldUnitarySubspace T ∧ H₁ = woldShiftSubspace T := by
  have : CompleteSpace H₀ := hH₀.completeSpace_coe
  have : CompleteSpace H₁ := hH₁.completeSpace_coe
  have : H₀.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have hH₁_eq : H₁ = H₀ᗮ := by
    apply le_antisymm horth.symm; intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (htop.symm ▸ trivial : z ∈ H₀ ⊔ H₁)
    have ha_orth : a ∈ H₀ᗮ := by
      have hsub := H₀ᗮ.sub_mem hz (horth.symm hb); rwa [add_sub_cancel_right] at hsub
    have ha0 : a = 0 := (Submodule.mem_bot 𝕜).mp (H₀.inf_orthogonal_eq_bot ▸ ⟨ha, ha_orth⟩)
    simpa only [ha0, zero_add] using hb
  have hRed₁ : H₁.IsReducing (T : Module.End 𝕜 H) := by
    rw [Submodule.isReducing_iff, Module.End.mem_invtSubmodule_iff_forall_mem_of_mem,
      Module.End.mem_invtSubmodule_iff_forall_mem_of_mem, hH₁_eq, Submodule.orthogonal_orthogonal]
    exact ⟨hH₁_eq ▸ h₁, h₀⟩
  have hH₀_le : H₀ ≤ woldUnitarySubspace T := fun u hu ↦ by
    rw [mem_woldUnitarySubspace_iff]; intro n
    have hsurj_n : Function.Surjective ((T.restrict h₀) ^ n) := by
      induction n with
      | zero => simpa using Function.surjective_id
      | succ n ih => rw [pow_succ']; exact hsurj.comp ih
    obtain ⟨w, hw⟩ := hsurj_n ⟨u, hu⟩
    exact ⟨(w : H), by simpa only [restrict_pow_coe] using congrArg Subtype.val hw⟩
  have hU_eq : H₀ = woldUnitarySubspace T := by
    apply le_antisymm hH₀_le; intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (htop.symm ▸ trivial : x ∈ H₀ ⊔ H₁)
    have hnorm_v := norm_adjoint_pow_eq_of_mem_woldUnitarySubspace hT
      (by simpa only [add_sub_cancel_left] using (woldUnitarySubspace T).sub_mem hx (hH₀_le hu))
    have htend_v : Tendsto (fun n : ℕ ↦ (T† ^ n) v) atTop (𝓝 0) := by
      have hcoe := (H₁.subtypeL.continuous.tendsto 0).comp (hshift.tendsto_adjoint_pow_zero ⟨v, hv⟩)
      simp only [Function.comp_def, Submodule.subtypeL_apply, Submodule.coe_zero] at hcoe
      exact hcoe.congr fun n ↦ adjoint_pow_restrict_coe hRed₁ h₁ n ⟨v, hv⟩
    have hv0 : v = 0 := norm_eq_zero.mp (tendsto_nhds_unique
      (tendsto_const_nhds.congr fun n ↦ (hnorm_v n).symm)
      (by simpa only [norm_zero] using htend_v.norm))
    simpa only [hv0, add_zero] using hu
  exact ⟨hU_eq, by rw [hH₁_eq, hU_eq, orthogonal_woldUnitarySubspace_eq_woldShiftSubspace hT]⟩

/-- Unitary-hypothesis variant of `PaperLib.ContinuousLinearMap.woldDecomposition_unique`
(`H₀` complete and `H₁` closed). -/
theorem woldDecomposition_unique_of_unitary [CompleteSpace H] {T : H →L[𝕜] H} (hT : Isometry T)
    {H₀ H₁ : Submodule 𝕜 H} [CompleteSpace H₀] (hH₁ : IsClosed (H₁ : Set H))
    (horth : H₀.IsOrtho H₁) (htop : H₀ ⊔ H₁ = ⊤)
    (h₀ : ∀ x ∈ H₀, T x ∈ H₀) (h₁ : ∀ x ∈ H₁, T x ∈ H₁)
    (hunit : T.restrict h₀ ∈ unitary (↥H₀ →L[𝕜] ↥H₀))
    (hshift : IsUnilateralShift (T.restrict h₁)) :
    H₀ = woldUnitarySubspace T ∧ H₁ = woldShiftSubspace T :=
  woldDecomposition_unique hT (completeSpace_coe_iff_isComplete.mp ‹_›).isClosed hH₁ horth htop
    h₀ h₁
    (fun y ↦ ⟨(star (T.restrict h₀)) y, by
      simpa only [mul_def, comp_apply, one_apply_eq_self] using
        DFunLike.congr_fun (Unitary.mul_star_self_of_mem hunit) y⟩)
    hshift

end AsymptoticsAndUniqueness

/-! ### Section 6: Concrete Realizations and Sharpness Examples -/

section Witnesses

/-- Unilateral right shift `S` on `lp (fun _ : ℕ ↦ ℂ) 2`: `(S f)_0 = 0`, `(S f)_{n + 1} = f_n`. -/
@[expose] def natRightShift : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun n ↦ if n = 0 then 0 else f (n - 1), by
        refine (memℓp_gen_iff (by norm_num)).mpr ?_
        rw [← summable_nat_add_iff 1]; simpa using (lp.memℓp f).summable (by norm_num)⟩
      map_add' := fun _ _ ↦ by ext (_ | _) <;> [exact (add_zero 0).symm; rfl]
      map_smul' := fun c _ ↦ by ext (_ | _) <;> [exact (mul_zero c).symm; rfl] }
    1 fun f ↦ by
      rw [one_mul]; refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg f) fun s ↦ ?_
      calc ∑ i ∈ s, ‖if i = 0 then (0 : ℂ) else f (i - 1)‖ ^ (2 : ℝ≥0∞).toReal
          ≤ ∑ i ∈ Finset.range (s.sup id + 1),
              ‖if i = 0 then (0 : ℂ) else f (i - 1)‖ ^ (2 : ℝ≥0∞).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)))
              fun _ _ _ ↦ by positivity
        _ = ∑ k ∈ Finset.range (s.sup id), ‖f k‖ ^ (2 : ℝ≥0∞).toReal := by
            rw [Finset.sum_range_succ']; simp
        _ ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal := lp.sum_rpow_le_norm_rpow (by norm_num) f _

/-- Definitional equation for `PaperLib.ContinuousLinearMap.natRightShift`. -/
theorem natRightShift_def (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    natRightShift f n = if n = 0 then 0 else f (n - 1) := rfl

@[simp, grind =]
theorem natRightShift_apply_zero (f : lp (fun _ : ℕ ↦ ℂ) 2) : natRightShift f 0 = 0 := rfl

@[simp, grind =]
theorem natRightShift_apply_succ (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    natRightShift f (n + 1) = f n := rfl

/-- Unilateral left shift `S†` on `lp (fun _ : ℕ ↦ ℂ) 2`: `(S† f)_n = f_{n + 1}`. -/
@[expose] def natLeftShift : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun n ↦ f (n + 1), (memℓp_gen_iff (by norm_num)).mpr
        (((lp.memℓp f).summable (by norm_num)).comp_injective Nat.succ_injective)⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
    1 fun f ↦ by
      rw [one_mul]; refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg f) fun s ↦ ?_
      calc ∑ i ∈ s, ‖f (i + 1)‖ ^ (2 : ℝ≥0∞).toReal
          = ∑ j ∈ s.image (fun n : ℕ ↦ n + 1), ‖f j‖ ^ (2 : ℝ≥0∞).toReal :=
            (Finset.sum_image (f := fun j : ℕ ↦ ‖f j‖ ^ (2 : ℝ≥0∞).toReal)
              fun a _ b _ h ↦ Nat.succ_injective h).symm
        _ ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal := lp.sum_rpow_le_norm_rpow (by norm_num) f _

@[simp, grind =]
theorem natLeftShift_apply (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    natLeftShift f n = f (n + 1) := rfl

/-- The Hilbert adjoint of `natRightShift` is `natLeftShift`. -/
@[simp]
theorem adjoint_natRightShift : natRightShift† = natLeftShift := by
  symm; rw [eq_adjoint_iff]; intro f g
  have hf := lp.hasSum_inner (G := fun _ : ℕ ↦ ℂ) (𝕜 := ℂ) (natLeftShift f) g
  have hg := (hasSum_nat_add_iff' (f := fun k : ℕ ↦ ⟪f k, natRightShift g k⟫_ℂ) 1).mpr
    (lp.hasSum_inner (G := fun _ : ℕ ↦ ℂ) (𝕜 := ℂ) f (natRightShift g))
  have h0 : ∑ i ∈ Finset.range 1, ⟪f i, natRightShift g i⟫_ℂ = 0 := by simp
  rw [h0, sub_zero] at hg; exact hf.unique hg

/-- `natLeftShift ∘L natRightShift = 1` on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
@[simp]
theorem natLeftShift_comp_natRightShift : natLeftShift ∘L natRightShift = 1 := by ext f n; rfl

/-- `natRightShift` is an isometry on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem isometry_natRightShift : Isometry natRightShift := by
  rw [isometry_iff_adjoint_comp_self, adjoint_natRightShift, natLeftShift_comp_natRightShift]

private theorem natLeftShift_pow_apply (n : ℕ) (f : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    (natLeftShift ^ n) f k = f (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_def, comp_apply, natLeftShift_apply, ih (k + 1), add_assoc, add_comm 1 n]

private lemma hasSum_norm_sq_lp (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    HasSum (fun k : ℕ ↦ ‖f k‖ ^ 2) (‖f‖ ^ 2) := by
  have hre := RCLike.reCLM.hasSum (lp.hasSum_inner (G := fun _ : ℕ ↦ ℂ) (𝕜 := ℂ) f f)
  simpa only [RCLike.reCLM_apply, inner_self_eq_norm_sq_to_K, RCLike.re_to_complex,
    Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] using hre

private theorem tendsto_natLeftShift_pow_zero (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    Tendsto (fun n : ℕ ↦ (natRightShift† ^ n) f) atTop (𝓝 0) := by
  rw [adjoint_natRightShift, tendsto_zero_iff_norm_tendsto_zero]
  have ha := hasSum_norm_sq_lp f
  have hsq : ∀ n : ℕ, ‖(natLeftShift ^ n) f‖ ^ 2 = ‖f‖ ^ 2 - ∑ k ∈ Finset.range n, ‖f k‖ ^ 2 :=
    fun n ↦ (hasSum_norm_sq_lp ((natLeftShift ^ n) f)).unique
      (by simpa only [natLeftShift_pow_apply] using (hasSum_nat_add_iff' n).mpr ha)
  have hsq_tend : Tendsto (fun n : ℕ ↦ ‖(natLeftShift ^ n) f‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds.sub ha.tendsto_sum_nat).congr
      fun n ↦ (hsq n).symm
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq_tend

/-- `natRightShift` is a unilateral shift on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem isUnilateralShift_natRightShift : IsUnilateralShift natRightShift :=
  (isUnilateralShift_iff_tendsto_adjoint_pow_zero isometry_natRightShift).mpr
    tendsto_natLeftShift_pow_zero

/-- The canonical unitary subspace of `natRightShift` on `lp (fun _ : ℕ ↦ ℂ) 2` is `⊥`. -/
theorem woldUnitarySubspace_natRightShift : woldUnitarySubspace natRightShift = ⊥ := by
  rw [eq_bot_iff]; intro f hf
  have hnorm := norm_adjoint_pow_eq_of_mem_woldUnitarySubspace isometry_natRightShift hf
  exact (Submodule.mem_bot ℂ).mpr (norm_eq_zero.mp (tendsto_nhds_unique
    (tendsto_const_nhds.congr fun n ↦ (hnorm n).symm)
    (by simpa only [norm_zero] using (tendsto_natLeftShift_pow_zero f).norm)))

/-- The canonical shift subspace of `natRightShift` on `lp (fun _ : ℕ ↦ ℂ) 2` is `⊤`. -/
theorem woldShiftSubspace_natRightShift : woldShiftSubspace natRightShift = ⊤ := by
  rw [← orthogonal_woldUnitarySubspace_eq_woldShiftSubspace isometry_natRightShift,
    woldUnitarySubspace_natRightShift, Submodule.bot_orthogonal_eq_top]

/-- The canonical wandering subspace of `natRightShift` is `ℂ ∙ lp.single 2 0 1`. -/
theorem woldWanderingSubspace_natRightShift :
    woldWanderingSubspace natRightShift = ℂ ∙ lp.single 2 (0 : ℕ) (1 : ℂ) := by
  rw [woldWanderingSubspace_eq_ker_adjoint, adjoint_natRightShift]
  ext f; simp only [LinearMap.mem_ker, coe_coe, Submodule.mem_span_singleton]
  refine ⟨fun hf ↦ ⟨f 0, ?_⟩, ?_⟩
  · ext (_ | n)
    · simp
    · have hn : f (n + 1) = 0 := congrArg (fun g : lp (fun _ : ℕ ↦ ℂ) 2 ↦ g n) hf
      simp [hn]
  · rintro ⟨c, rfl⟩; ext n; simp

section IdentityAndZero
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The canonical unitary subspace of `1 : H →L[𝕜] H` is `⊤`. -/
theorem woldUnitarySubspace_one : woldUnitarySubspace (1 : H →L[𝕜] H) = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ mem_woldUnitarySubspace_iff.mpr fun _ ↦ ⟨x, by simp⟩

/-- The canonical wandering subspace of `1 : H →L[𝕜] H` is `⊥`. -/
theorem woldWanderingSubspace_one : woldWanderingSubspace (1 : H →L[𝕜] H) = ⊥ := by
  rw [woldWanderingSubspace_def,
    show LinearMap.range ((1 : H →L[𝕜] H) : H →ₗ[𝕜] H) = ⊤ from eq_top_iff.mpr fun x _ ↦ ⟨x, rfl⟩,
    Submodule.top_orthogonal_eq_bot]

/-- The canonical shift subspace of `1 : H →L[𝕜] H` is `⊥`. -/
theorem woldShiftSubspace_one : woldShiftSubspace (1 : H →L[𝕜] H) = ⊥ := by
  rw [woldShiftSubspace_def, woldWanderingSubspace_one]; simp

/-- On any nontrivial Hilbert space, `1 : H →L[𝕜] H` is not a unilateral shift. -/
theorem not_isUnilateralShift_one [CompleteSpace H] [Nontrivial H] :
    ¬ IsUnilateralShift (1 : H →L[𝕜] H) := by
  intro h1; obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hconst : (fun n : ℕ ↦ ((1 : H →L[𝕜] H)† ^ n) x) = fun _ ↦ x := by
    ext n; simp [← ContinuousLinearMap.star_eq_adjoint]
  exact hx (tendsto_nhds_unique tendsto_const_nhds (hconst ▸ h1.tendsto_adjoint_pow_zero x))

/-- On any nontrivial inner product space, `0 : H →L[𝕜] H` is not an isometry. -/
theorem not_isometry_zero [Nontrivial H] : ¬ Isometry (0 : H →L[𝕜] H) := by
  intro h0; obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hnorm : ‖(0 : H →L[𝕜] H) x‖ = ‖x‖ := h0.norm_map_of_map_zero (map_zero _) x
  rw [zero_apply, norm_zero, eq_comm, norm_eq_zero] at hnorm; exact hx hnorm

end IdentityAndZero

example :
    Isometry (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
      woldUnitarySubspace (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = ⊤ ∧
      woldShiftSubspace (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = ⊥ ∧
      ¬ IsUnilateralShift (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  ⟨isometry_id, woldUnitarySubspace_one, woldShiftSubspace_one, not_isUnilateralShift_one⟩

/-- Block direct sum `1 ⊕ natRightShift` on
`WithLp 2 (EuclideanSpace ℂ (Fin 2) × lp (fun _ : ℕ ↦ ℂ) 2)`. -/
@[expose] def directSumShift :
    WithLp 2 (EuclideanSpace ℂ (Fin 2) × lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ]
      WithLp 2 (EuclideanSpace ℂ (Fin 2) × lp (fun _ : ℕ ↦ ℂ) 2) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap ∘L
    ((ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))).prodMap natRightShift) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap

/-- Definitional equation for `PaperLib.ContinuousLinearMap.directSumShift`. -/
theorem directSumShift_def :
    directSumShift =
      (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap ∘L
        ((ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))).prodMap natRightShift) ∘L
        (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap := rfl

@[simp, grind =]
theorem directSumShift_apply (z : WithLp 2 (EuclideanSpace ℂ (Fin 2) × lp (fun _ : ℕ ↦ ℂ) 2)) :
    directSumShift z = WithLp.toLp 2 (z.fst, natRightShift z.snd) := rfl

/-- `directSumShift` is an isometry. -/
theorem isometry_directSumShift : Isometry directSumShift := by
  rw [AddMonoidHomClass.isometry_iff_norm]; intro z
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2, directSumShift_apply]
  simp [isometry_natRightShift.norm_map_of_map_zero (map_zero _)]

private theorem directSumShift_pow_apply (n : ℕ)
    (z : WithLp 2 (EuclideanSpace ℂ (Fin 2) × lp (fun _ : ℕ ↦ ℂ) 2)) :
    (directSumShift ^ n) z = WithLp.toLp 2 (z.fst, (natRightShift ^ n) z.snd) := by
  induction n with
  | zero => apply WithLp.ofLp_injective 2; ext <;> simp
  | succ n ih => rw [pow_succ', mul_def, comp_apply, ih, directSumShift_apply]; simp [pow_succ']

/-- `woldUnitarySubspace directSumShift` is nontrivial. -/
theorem woldUnitarySubspace_directSumShift_ne_bot : woldUnitarySubspace directSumShift ≠ ⊥ := by
  let v : WithLp 2 (EuclideanSpace ℂ (Fin 2) × lp (fun _ : ℕ ↦ ℂ) 2) :=
    WithLp.toLp 2 (EuclideanSpace.basisFun (Fin 2) ℂ 0, 0)
  have hv_mem : v ∈ woldUnitarySubspace directSumShift :=
    mem_woldUnitarySubspace_iff.mpr fun n ↦ ⟨v, by rw [directSumShift_pow_apply]; simp [v]⟩
  have hv_ne : v ≠ 0 := fun h0 ↦
    (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.ne_zero 0 (congrArg WithLp.fst h0)
  intro hbot; rw [hbot, Submodule.mem_bot] at hv_mem; exact hv_ne hv_mem

/-- `woldShiftSubspace directSumShift` is nontrivial. -/
theorem woldShiftSubspace_directSumShift_ne_bot : woldShiftSubspace directSumShift ≠ ⊥ := by
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 (0 : ℕ) (1 : ℂ)
  let w : WithLp 2 (EuclideanSpace ℂ (Fin 2) × lp (fun _ : ℕ ↦ ℂ) 2) := WithLp.toLp 2 (0, e₀)
  have hw_wand : w ∈ woldWanderingSubspace directSumShift := by
    rw [woldWanderingSubspace_def, Submodule.mem_orthogonal]
    rintro _ ⟨z, rfl⟩; change ⟪directSumShift z, w⟫_ℂ = 0
    rw [directSumShift_apply, WithLp.prod_inner_apply]; simp [w, e₀, lp.inner_single_right]
  have hw_shift : w ∈ woldShiftSubspace directSumShift :=
    Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem 0 (by simpa using hw_wand))
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have hsnd := congrArg
      (fun p : WithLp 2 (EuclideanSpace ℂ (Fin 2) × lp (fun _ : ℕ ↦ ℂ) 2) ↦ p.snd 0) h0
    simp [w, e₀] at hsnd
  intro hbot; rw [hbot, Submodule.mem_bot] at hw_shift; exact hw_ne hw_shift

example :
    Isometry directSumShift ∧ woldUnitarySubspace directSumShift ≠ ⊥ ∧
      woldShiftSubspace directSumShift ≠ ⊥ ∧ ¬ IsUnilateralShift directSumShift ∧
      directSumShift ∉ unitary _ := by
  refine ⟨isometry_directSumShift, woldUnitarySubspace_directSumShift_ne_bot,
    woldShiftSubspace_directSumShift_ne_bot, ?_, ?_⟩
  · intro hshift; apply woldUnitarySubspace_directSumShift_ne_bot; rw [eq_bot_iff]; intro z hz
    have hnorm := norm_adjoint_pow_eq_of_mem_woldUnitarySubspace isometry_directSumShift hz
    exact (Submodule.mem_bot ℂ).mpr (norm_eq_zero.mp (tendsto_nhds_unique
      (tendsto_const_nhds.congr fun n ↦ (hnorm n).symm)
      (by simpa only [norm_zero] using (hshift.tendsto_adjoint_pow_zero z).norm)))
  · intro hunit; apply woldShiftSubspace_directSumShift_ne_bot
    have hsurj : Function.Surjective directSumShift := fun y ↦
      ⟨(star directSumShift) y, by
        simpa only [mul_def, comp_apply, one_apply_eq_self] using
          DFunLike.congr_fun (Unitary.mul_star_self_of_mem hunit) y⟩
    have hwand : woldWanderingSubspace directSumShift = ⊥ := by
      rw [woldWanderingSubspace_def, LinearMap.range_eq_top.mpr hsurj,
        Submodule.top_orthogonal_eq_bot]
    rw [woldShiftSubspace_def, hwand]; simp

example :
    ¬ Isometry (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
      (∀ x : EuclideanSpace ℂ (Fin 2),
        Tendsto (fun n : ℕ ↦ ((0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))† ^ n)
          x) atTop (𝓝 0)) ∧
      ¬ IsUnilateralShift (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  refine ⟨not_isometry_zero, fun x ↦ tendsto_const_nhds.congr' ?_,
    fun h ↦ not_isometry_zero h.isometry⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp [pow_succ']

example :
    let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (2⁻¹ : ℂ) • 1
    ¬ Isometry T ∧ woldUnitarySubspace T = ⊤ ∧
      (∀ x : EuclideanSpace ℂ (Fin 2), Tendsto (fun n : ℕ ↦ (T† ^ n) x) atTop (𝓝 0)) ∧
      ¬ IsUnilateralShift T := by
  intro T
  let e₀ := EuclideanSpace.basisFun (Fin 2) ℂ 0
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 0
  have hnot_iso : ¬ Isometry T := by
    intro hT
    have hnorm : ‖T e₀‖ = ‖e₀‖ := hT.norm_map_of_map_zero (map_zero T) e₀
    have hhalf : ‖T e₀‖ = (2 : ℝ)⁻¹ := by simp [T, norm_smul, he₀]
    rw [he₀, hhalf] at hnorm; norm_num at hnorm
  have hpow : ∀ (S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (c : ℂ) (n : ℕ)
      (x : EuclideanSpace ℂ (Fin 2)), S = c • 1 → (S ^ n) x = (c ^ n) • x := by
    intro S c n x hS; subst hS
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_def, comp_apply, ih]; simp [smul_smul, pow_succ', mul_comm]
  have hU : woldUnitarySubspace T = ⊤ := by
    rw [eq_top_iff]; intro x _; rw [mem_woldUnitarySubspace_iff]; intro n
    refine ⟨((2 : ℂ) ^ n) • x, ?_⟩
    rw [hpow T (2⁻¹ : ℂ) n (((2 : ℂ) ^ n) • x) rfl, smul_smul, ← mul_pow,
      inv_mul_cancel₀ (by norm_num), one_pow, one_smul]
  have htend : ∀ x : EuclideanSpace ℂ (Fin 2), Tendsto (fun n : ℕ ↦ (T† ^ n) x) atTop (𝓝 0) := by
    intro x
    have hadj : T† = (2⁻¹ : ℂ) • 1 := by simp [T, ← ContinuousLinearMap.star_eq_adjoint]
    have hpow' : ∀ n : ℕ, (T† ^ n) x = ((2⁻¹ : ℂ) ^ n) • x := fun n ↦
      hpow (T†) (2⁻¹ : ℂ) n x hadj
    simp_rw [hpow']
    have htend_c : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℂ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
    simpa only [zero_smul] using htend_c.smul (tendsto_const_nhds (x := x))
  exact ⟨hnot_iso, hU, htend, fun h ↦ hnot_iso h.isometry⟩

end Witnesses

end PaperLib.ContinuousLinearMap
