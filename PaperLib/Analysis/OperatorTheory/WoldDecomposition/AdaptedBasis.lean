/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorTheory.WoldDecomposition.Basic
public import PaperLib.Analysis.Spectral.HolomorphicCalculus

import Mathlib.Analysis.Complex.TaylorSeries
import PaperLib.Analysis.Fourier.FejerRiesz.BlockCholesky

/-!
# Wold-Adapted Orthonormal Bases and Taylor-Coefficient Kernel Projections

This module extends `PaperLib.Analysis.OperatorTheory.WoldDecomposition.Basic` and
`PaperLib.Analysis.Fourier.FejerRiesz.BlockCholesky` with Wold-adapted orthonormal bases for a
Hilbert-space isometry `V`, the Taylor-coefficient projection formula for holomorphic functional
calculus of `V†`, and a canonical basis example on `PaperLib.ContinuousLinearMap.natRightShift`:

1. **Wold-adapted orthonormal bases**: `PaperLib.ContinuousLinearMap.IsWoldAdaptedBasis`,
   `PaperLib.ContinuousLinearMap.isWoldAdaptedBasis_of_isUnit`, and
   `PaperLib.ContinuousLinearMap.exists_isWoldAdaptedBasis`.
2. **Taylor-coefficient projection on `ker (V†)`**:
   `PaperLib.ContinuousLinearMap.starProjection_ker_adjoint_eq_one_sub_comp_adjoint`,
   `PaperLib.ContinuousLinearMap.starProjection_ker_adjoint_pow_adjoint_pow`, and
   `PaperLib.ContinuousLinearMap.starProjection_ker_adjoint_holoCalc_adjoint_pow`.
3. **Standard orthonormal basis**: `PaperLib.ContinuousLinearMap.lpStdBasis`,
   `PaperLib.ContinuousLinearMap.lpStdBasis_apply`, and
   `PaperLib.ContinuousLinearMap.isWoldAdaptedBasis_natRightShift_lpStdBasis`.

## Main declarations

* `PaperLib.ContinuousLinearMap.IsWoldAdaptedBasis`,
  `PaperLib.ContinuousLinearMap.isWoldAdaptedBasis_def`,
  `PaperLib.ContinuousLinearMap.isWoldAdaptedBasis_iff`,
  `PaperLib.ContinuousLinearMap.isWoldAdaptedBasis_of_isUnit`,
  `PaperLib.ContinuousLinearMap.exists_isWoldAdaptedBasis`.
* `PaperLib.ContinuousLinearMap.starProjection_ker_adjoint_eq_one_sub_comp_adjoint`,
  `PaperLib.ContinuousLinearMap.starProjection_ker_adjoint_pow_adjoint_pow`,
  `PaperLib.ContinuousLinearMap.starProjection_ker_adjoint_holoCalc_adjoint_pow`.
* `PaperLib.ContinuousLinearMap.lpStdBasis`, `PaperLib.ContinuousLinearMap.lpStdBasis_apply`,
  `PaperLib.ContinuousLinearMap.isWoldAdaptedBasis_natRightShift_lpStdBasis`.

## References

* Béla Sz.-Nagy, Ciprian Foiaş, Hari Bercovici, and László Kérchy,
  *Harmonic Analysis of Operators on Hilbert Space*, 2nd ed., Springer, 2010,
  DOI `10.1007/978-1-4419-6094-8`.
* Paul S. Muhly and Baruch Solel, *Tensor Algebras, Induced Representations, and the Wold
  Decomposition*, Canadian Journal of Mathematics 51 (1999), no. 4, 850–880,
  DOI `10.4153/cjm-1999-037-8`.
* Zbigniew Burdak, Marek Kosiek, and Marek Słociński, *The canonical Wold decomposition of
  commuting isometries with finite dimensional wandering spaces*, Bulletin des Sciences
  Mathématiques 137 (2013), no. 5, 653–658, DOI `10.1016/j.bulsci.2012.12.007`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped ENNReal InnerProductSpace InnerProduct lp

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

universe u

section WoldAdaptedBasis

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- An orthonormal basis `b : HilbertBasis ι 𝕜 H` is **Wold-adapted** to `V : H →L[𝕜] H` if
every basis vector `b i` either lies in `woldUnitarySubspace V` or is a forward shift `(V ^ s) u`
of some unit vector `u ∈ LinearMap.ker (V† : H →ₗ[𝕜] H)`. -/
@[expose] def IsWoldAdaptedBasis {ι : Type*} (V : H →L[𝕜] H) (b : HilbertBasis ι 𝕜 H) : Prop :=
  ∀ i : ι, b i ∈ woldUnitarySubspace V ∨
    ∃ (s : ℕ) (u : H), u ∈ LinearMap.ker (V† : H →ₗ[𝕜] H) ∧ ‖u‖ = 1 ∧ b i = (V ^ s) u

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.IsWoldAdaptedBasis`. -/
theorem isWoldAdaptedBasis_def {ι : Type*} (V : H →L[𝕜] H) (b : HilbertBasis ι 𝕜 H) :
    IsWoldAdaptedBasis V b =
      (∀ i : ι, b i ∈ woldUnitarySubspace V ∨
        ∃ (s : ℕ) (u : H), u ∈ LinearMap.ker (V† : H →ₗ[𝕜] H) ∧ ‖u‖ = 1 ∧ b i = (V ^ s) u) := by
  rfl

/-- Characterization of `PaperLib.ContinuousLinearMap.IsWoldAdaptedBasis`. -/
@[grind =]
theorem isWoldAdaptedBasis_iff {ι : Type*} {V : H →L[𝕜] H} {b : HilbertBasis ι 𝕜 H} :
    IsWoldAdaptedBasis V b ↔
      ∀ i : ι, b i ∈ woldUnitarySubspace V ∨
        ∃ (s : ℕ) (u : H), u ∈ LinearMap.ker (V† : H →ₗ[𝕜] H) ∧ ‖u‖ = 1 ∧ b i = (V ^ s) u :=
  Iff.rfl

/-- Every orthonormal basis is Wold-adapted to any invertible operator `U` (since
`woldUnitarySubspace U = ⊤`). -/
theorem isWoldAdaptedBasis_of_isUnit {ι : Type*} {U : H →L[𝕜] H} (hU : IsUnit U)
    (b : HilbertBasis ι 𝕜 H) : IsWoldAdaptedBasis U b := fun i ↦ by
  left
  rw [mem_woldUnitarySubspace_iff]
  intro j
  exact (isUnit_iff_bijective.mp (hU.pow j)).2 (b i)

private lemma inner_pow_adjoint_eq {V : H →L[𝕜] H} (j : ℕ) (x y : H) :
    ⟪(V† ^ j) x, y⟫_𝕜 = ⟪x, (V ^ j) y⟫_𝕜 := by
  induction j generalizing x y with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, adjoint_inner_left, ih]

end WoldAdaptedBasis

/-- Every isometry `V` on a complete Hilbert space `H : Type u` admits a Wold-adapted orthonormal
basis. -/
theorem exists_isWoldAdaptedBasis {𝕜 : Type*} [RCLike 𝕜] {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {V : H →L[𝕜] H} (hV : Isometry V) :
    ∃ (ι : Type u) (b : HilbertBasis ι 𝕜 H), IsWoldAdaptedBasis V b := by
  classical
  have : CompleteSpace (woldUnitarySubspace V) := completeSpace_woldUnitarySubspace hV
  have : CompleteSpace (woldShiftSubspace V) := completeSpace_woldShiftSubspace V
  have : CompleteSpace (LinearMap.ker (V† : H →ₗ[𝕜] H)) := V†.isClosed_ker.completeSpace_coe
  obtain ⟨s₁, b₁, _⟩ := exists_hilbertBasis 𝕜 (woldUnitarySubspace V)
  obtain ⟨s₂, b₂, _⟩ := exists_hilbertBasis 𝕜 (LinearMap.ker (V† : H →ₗ[𝕜] H))
  let v : (↥s₁ ⊕ (ℕ × ↥s₂)) → H := Sum.elim (fun i ↦ (b₁ i : H)) (fun p ↦ (V ^ p.1) (b₂ p.2 : H))
  have hv_ortho : Orthonormal 𝕜 v := by
    have hker_wand : PaperLib.Submodule.IsWanderingSubspace V (LinearMap.ker (V† : H →ₗ[𝕜] H)) := by
      rw [← woldWanderingSubspace_eq_ker_adjoint]
      exact isWanderingSubspace_woldWanderingSubspace hV
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rcases i with i | ⟨k, i⟩
      · change ‖(b₁ i : H)‖ = 1
        rw [Submodule.norm_coe, b₁.orthonormal.1 i]
      · change ‖(V ^ k) (b₂ i : H)‖ = 1
        rw [norm_pow_apply_eq hV k, Submodule.norm_coe, b₂.orthonormal.1 i]
    · rcases i with i | ⟨k₁, i₁⟩ <;> rcases j with j | ⟨k₂, i₂⟩
      · exact b₁.orthonormal.2 fun h ↦ hij (congrArg Sum.inl h)
      · have hmem1 : (b₁ i : H) ∈ woldUnitarySubspace V := (b₁ i).2
        have hmem2 : (V ^ k₂) (b₂ i₂ : H) ∈ woldShiftSubspace V := by
          rw [woldShiftSubspace_def]
          exact Submodule.le_topologicalClosure _
            (Submodule.mem_iSup_of_mem k₂
              ⟨(b₂ i₂ : H), (woldWanderingSubspace_eq_ker_adjoint V).symm ▸ (b₂ i₂).2, rfl⟩)
        exact (isOrtho_woldUnitarySubspace_woldShiftSubspace hV).inner_eq hmem1 hmem2
      · have hmem1 : (b₁ j : H) ∈ woldUnitarySubspace V := (b₁ j).2
        have hmem2 : (V ^ k₁) (b₂ i₁ : H) ∈ woldShiftSubspace V := by
          rw [woldShiftSubspace_def]
          exact Submodule.le_topologicalClosure _
            (Submodule.mem_iSup_of_mem k₁
              ⟨(b₂ i₁ : H), (woldWanderingSubspace_eq_ker_adjoint V).symm ▸ (b₂ i₁).2, rfl⟩)
        exact inner_eq_zero_symm.mpr
          ((isOrtho_woldUnitarySubspace_woldShiftSubspace hV).inner_eq hmem1 hmem2)
      · by_cases hk : k₁ = k₂
        · subst hk
          have hi : i₁ ≠ i₂ := fun h ↦ hij (by rw [h])
          have hiso := isometry_pow hV k₁
          let hli : H →ₗᵢ[𝕜] H := ⟨(V ^ k₁).toLinearMap, hiso.norm_map_of_map_zero (map_zero _)⟩
          exact (hli.inner_map_map (b₂ i₁ : H) (b₂ i₂ : H)).trans (b₂.orthonormal.2 hi)
        · exact hker_wand.inner_pow_eq_zero hk (b₂ i₁).2 (b₂ i₂).2
  have hv_span : (Submodule.span 𝕜 (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx_orth : ∀ i, ⟪x, v i⟫_𝕜 = 0 := fun i ↦
      (Submodule.mem_orthogonal' _ x).mp hx _ (Submodule.subset_span ⟨i, rfl⟩)
    have hsplit : x = (woldUnitarySubspace V).starProjection x +
        (woldUnitarySubspace V)ᗮ.starProjection x := by
      rw [Submodule.starProjection_orthogonal, sub_apply, id_apply, add_sub_cancel]
    have hx1_orth : ∀ i : ↥s₁,
        ⟪(b₁ i : H), (woldUnitarySubspace V).starProjection x⟫_𝕜 = 0 := fun i ↦ by
      have h2 : ⟪(woldUnitarySubspace V)ᗮ.starProjection x, (b₁ i : H)⟫_𝕜 = 0 :=
        inner_eq_zero_symm.mpr ((Submodule.mem_orthogonal (woldUnitarySubspace V) _).mp
          ((woldUnitarySubspace V)ᗮ.starProjection_apply_mem x) (b₁ i : H) (b₁ i).2)
      have hsum := hx_orth (Sum.inl i)
      dsimp only [v, Sum.elim_inl] at hsum
      rw [hsplit, inner_add_left, h2, add_zero] at hsum
      exact inner_eq_zero_symm.mpr hsum
    have hx1_zero : (woldUnitarySubspace V).starProjection x = 0 := by
      let p₁ : woldUnitarySubspace V :=
        ⟨(woldUnitarySubspace V).starProjection x, Submodule.starProjection_apply_mem _ _⟩
      have hp₁ : p₁ = 0 := b₁.repr.injective (by
        ext i; simp [b₁.repr_apply_apply, show ⟪b₁ i, p₁⟫_𝕜 = 0 from hx1_orth i])
      exact congrArg Subtype.val hp₁
    have hx2 : x ∈ woldShiftSubspace V := by
      rw [← orthogonal_woldUnitarySubspace_eq_woldShiftSubspace hV]
      have hsub := (woldUnitarySubspace V)ᗮ.starProjection_apply_mem x
      have hxeq : (woldUnitarySubspace V)ᗮ.starProjection x = x := by
        calc (woldUnitarySubspace V)ᗮ.starProjection x
            = 0 + (woldUnitarySubspace V)ᗮ.starProjection x := (zero_add _).symm
          _ = (woldUnitarySubspace V).starProjection x +
                (woldUnitarySubspace V)ᗮ.starProjection x := by rw [hx1_zero]
          _ = x := hsplit.symm
      rwa [hxeq] at hsub
    have hx2_orth : x ∈ (woldShiftSubspace V)ᗮ := by
      rw [woldShiftSubspace_def, Submodule.orthogonal_closure, Submodule.mem_orthogonal']
      intro y hy
      have hsub : ⨆ j : ℕ, (woldWanderingSubspace V).map (V ^ j).toLinearMap ≤
          (Submodule.span 𝕜 ({x} : Set H))ᗮ := by
        refine iSup_le fun j ↦ ?_
        rintro _ ⟨u, hu, rfl⟩
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        have hu_ker : u ∈ LinearMap.ker (V† : H →ₗ[𝕜] H) :=
          woldWanderingSubspace_eq_ker_adjoint V ▸ hu
        have hmem_orth : ∀ i : ↥s₂, ⟪(b₂ i : H), (V† ^ j) x⟫_𝕜 = 0 := fun i ↦ by
          have h := hx_orth (Sum.inr (j, i))
          dsimp only [v, Sum.elim_inr] at h
          rw [← inner_pow_adjoint_eq j x (b₂ i : H)] at h
          exact inner_eq_zero_symm.mpr h
        have hu_inner : ⟪(V† ^ j) x, u⟫_𝕜 = 0 := by
          let P : LinearMap.ker (V† : H →ₗ[𝕜] H) :=
            ⟨(LinearMap.ker (V† : H →ₗ[𝕜] H)).starProjection ((V† ^ j) x),
              Submodule.starProjection_apply_mem _ _⟩
          have hP_orth : ∀ i : ↥s₂, ⟪b₂ i, P⟫_𝕜 = 0 := fun i ↦ by
            change ⟪(b₂ i : H), (P : H)⟫_𝕜 = 0
            have hsub' : ⟪(b₂ i : H), ((V† ^ j) x - (P : H))⟫_𝕜 = 0 :=
              inner_eq_zero_symm.mpr (Submodule.starProjection_inner_eq_zero _ _ (b₂ i).2)
            rw [inner_sub_right, sub_eq_zero] at hsub'
            rw [← hsub', hmem_orth i]
          have hP_zero : P = 0 := b₂.repr.injective (by
            ext i; simp [b₂.repr_apply_apply, hP_orth i])
          have h1 : ⟪(V† ^ j) x, u⟫_𝕜 = ⟪(P : H), u⟫_𝕜 := by
            have hsub' : ⟪((V† ^ j) x - (P : H)), u⟫_𝕜 = 0 :=
              Submodule.starProjection_inner_eq_zero _ _ hu_ker
            rw [inner_sub_left, sub_eq_zero] at hsub'
            exact hsub'
          rw [h1, show (P : H) = 0 from congrArg Subtype.val hP_zero, inner_zero_left]
        change ⟪x, (V ^ j) u⟫_𝕜 = 0
        rw [← inner_pow_adjoint_eq j x u, hu_inner]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hsub hy)
    exact inner_self_eq_zero.mp (hx2_orth x hx2)
  refine ⟨↥s₁ ⊕ (ℕ × ↥s₂), HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_span, fun i ↦ ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  rcases i with i | ⟨s, i⟩
  · left; exact (b₁ i).2
  · right
    refine ⟨s, (b₂ i : H), (b₂ i).2, ?_, rfl⟩
    rw [Submodule.norm_coe, b₂.orthonormal.1 i]

section TaylorKernelProjections

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- For an isometry `V : H →L[𝕜] H`, `starProjection (ker V†) = 1 - V ∘L V†`. -/
theorem starProjection_ker_adjoint_eq_one_sub_comp_adjoint {V : H →L[𝕜] H} (hV : Isometry V)
    [(LinearMap.ker (V† : H →ₗ[𝕜] H)).HasOrthogonalProjection] :
    (LinearMap.ker (V† : H →ₗ[𝕜] H)).starProjection = 1 - V ∘L V† := by
  have : (wanderingSubspace V).HasOrthogonalProjection := by
    rw [wanderingSubspace_eq_ker_adjoint]
    infer_instance
  have hP_eq : (LinearMap.ker (V† : H →ₗ[𝕜] H)).starProjection =
      (wanderingSubspace V).starProjection := by
    congr 1
    exact (wanderingSubspace_eq_ker_adjoint V).symm
  rw [hP_eq, ← wanderingProj_def, wanderingProj_eq_one_sub_comp_adjoint hV]

/-- For an isometry `V : H →L[𝕜] H` and `u ∈ ker (V†)`,
`P_{ker V†} ((V†) ^ r ((V ^ s) u)) = if r = s then u else 0`. -/
theorem starProjection_ker_adjoint_pow_adjoint_pow {V : H →L[𝕜] H} (hV : Isometry V)
    [(LinearMap.ker (V† : H →ₗ[𝕜] H)).HasOrthogonalProjection]
    {u : H} (hu : u ∈ LinearMap.ker (V† : H →ₗ[𝕜] H)) (r s : ℕ) :
    (LinearMap.ker (V† : H →ₗ[𝕜] H)).starProjection (((V† ^ r) ((V ^ s) u)) : H) =
      if r = s then u else 0 := by
  have hu' : u ∈ wanderingSubspace V := (wanderingSubspace_eq_ker_adjoint V).symm ▸ hu
  have h := wanderingProj_adjoint_pow_pow_of_mem hV r s ⟨u, hu'⟩
  have hP : (wanderingSubspace V).starProjection =
      (LinearMap.ker (V† : H →ₗ[𝕜] H)).starProjection := by
    congr 1
    exact wanderingSubspace_eq_ker_adjoint V
  rw [wanderingProj_def, hP] at h
  simpa [eq_comm] using h

end TaylorKernelProjections

/-- **Taylor-coefficient projection formula for `holoCalc` of `V†`.** If `V : H →L[ℂ] H` is an
isometry, `1 < R`, `φ` is complex differentiable on `Metric.ball 0 R`, and `u ∈ ker (V†)`, then
`P_{ker V†} (holoCalc (Metric.ball 0 R) φ (V†) ((V ^ s) u)) =
((s ! : ℂ)⁻¹ * iteratedDeriv s φ 0) • u`. -/
theorem starProjection_ker_adjoint_holoCalc_adjoint_pow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {V : H →L[ℂ] H} (hV : Isometry V) {R : ℝ}
    (hR : 1 < R) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 R))
    {u : H} (hu : u ∈ LinearMap.ker (V† : H →ₗ[ℂ] H)) (s : ℕ) :
    (LinearMap.ker (V† : H →ₗ[ℂ] H)).starProjection
      (holoCalc (Metric.ball 0 R) φ (V†) ((V ^ s) u)) =
      ((s.factorial : ℂ)⁻¹ * iteratedDeriv s φ 0) • u := by
  have : CompleteSpace (LinearMap.ker (V† : H →ₗ[ℂ] H)) := V†.isClosed_ker.completeSpace_coe
  have hV_norm : ‖V‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, hV.norm_map_of_map_zero (map_zero V)]
  have hVadj_norm : ‖V†‖ < R := by
    simpa [LinearIsometryEquiv.norm_map] using hV_norm.trans_lt hR
  have hspec : spectrum ℂ (V†) ⊆ Metric.ball (0 : ℂ) R := by
    refine fun z hz ↦ Metric.closedBall_subset_ball hVadj_norm ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (_root_.spectrum.norm_le_norm_mul_of_mem hz).trans
      (mul_le_of_le_one_right (norm_nonneg (V†)) norm_id_le)
  let c : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n φ 0
  have hsum_op : HasSum (fun n : ℕ ↦ c n • (V†) ^ n) (holoCalc (Metric.ball 0 R) φ (V†)) :=
    holoCalc_hasSum_pow isOpen_ball Subset.rfl hspec hφ fun z hz ↦ by
      simpa [c, smul_eq_mul, sub_zero, mul_left_comm, mul_comm] using
        Complex.hasSum_taylorSeries_on_ball hφ hz
  have hsum_vec : HasSum (fun n : ℕ ↦ c n • (((V†) ^ n) ((V ^ s) u)))
      (holoCalc (Metric.ball 0 R) φ (V†) ((V ^ s) u)) :=
    (ContinuousLinearMap.apply ℂ H ((V ^ s) u)).hasSum hsum_op
  let P : H →L[ℂ] H := (LinearMap.ker (V† : H →ₗ[ℂ] H)).starProjection
  have hsum_P : HasSum (fun n : ℕ ↦ P (c n • (((V†) ^ n) ((V ^ s) u))))
      (P (holoCalc (Metric.ball 0 R) φ (V†) ((V ^ s) u))) :=
    P.hasSum hsum_vec
  have hterm : (fun n : ℕ ↦ P (c n • (((V†) ^ n) ((V ^ s) u)))) =
      fun n : ℕ ↦ if n = s then c s • u else 0 := funext fun n ↦ by
    rw [map_smul]
    change c n • (LinearMap.ker (V† : H →ₗ[ℂ] H)).starProjection (((V†) ^ n) ((V ^ s) u)) = _
    rw [starProjection_ker_adjoint_pow_adjoint_pow hV hu n s]
    split_ifs with hns
    · subst hns; rfl
    · simp
  rw [hterm] at hsum_P
  dsimp only [P] at hsum_P
  exact hsum_P.unique (hasSum_ite_eq s (c s • u))

section Witness

private lemma orthonormal_lpStdVec : Orthonormal ℂ (fun n : ℕ ↦ lp.single 2 n (1 : ℂ)) := by
  refine ⟨fun n ↦ ?_, fun m n hmn ↦ ?_⟩
  · simp
  · dsimp only
    rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hmn, inner_zero_right]

private lemma orthogonal_span_lpStdVec_eq_bot :
    (Submodule.span ℂ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℂ)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  ext n
  have hx0 := (Submodule.mem_orthogonal' _ x).mp hx (lp.single 2 n (1 : ℂ))
    (Submodule.subset_span ⟨n, rfl⟩)
  simpa [lp.inner_single_right] using hx0

/-- Standard orthonormal basis `n ↦ lp.single 2 n (1 : ℂ)` of `ℓ²(ℕ, ℂ)`. -/
def lpStdBasis : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_lpStdVec orthogonal_span_lpStdVec_eq_bot

/-- Evaluation of `PaperLib.ContinuousLinearMap.lpStdBasis` on `ℕ`. -/
@[simp]
theorem lpStdBasis_apply (n : ℕ) : lpStdBasis n = lp.single 2 n (1 : ℂ) := by
  change HilbertBasis.mkOfOrthogonalEqBot orthonormal_lpStdVec orthogonal_span_lpStdVec_eq_bot n = _
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- The canonical unilateral shift `PaperLib.ContinuousLinearMap.natRightShift` admits `lpStdBasis`
as a Wold-adapted orthonormal basis. -/
theorem isWoldAdaptedBasis_natRightShift_lpStdBasis :
    IsWoldAdaptedBasis natRightShift lpStdBasis := by
  intro n
  right
  refine ⟨n, lpStdBasis 0, ?_, lpStdBasis.orthonormal.1 0, ?_⟩
  · rw [LinearMap.mem_ker, coe_coe, adjoint_natRightShift]
    ext k
    simp [natLeftShift_apply, lpStdBasis_apply, lp.single_apply]
  · induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ← ih]
      ext m
      cases m with
      | zero => simp [lpStdBasis_apply, lp.single_apply]
      | succ m' => simp [lpStdBasis_apply, lp.single_apply, Pi.single_apply]

end Witness

end PaperLib.ContinuousLinearMap
