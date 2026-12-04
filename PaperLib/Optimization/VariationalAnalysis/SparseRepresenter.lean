/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Convex.MinkowskiCaratheodory
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

import PaperLib.Topology.ContinuousMap.ExtremePoints
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme

/-!
# Variational Sparse Representer Theorem (Bredies–Carioni)

Establishes the finite-dimensional sparse representer theorem of Bredies and Carioni (2020,
Theorem 3.3) for norm-regularized variational problems on a real normed space `F` paired with a
locally convex Hausdorff topology `τ` making norm balls `τ`-compact:

`min_{μ ∈ F} (G (A μ) + ‖μ‖)`,

where `A : F →ₗ[ℝ] H` is a `τ`-to-norm continuous linear map into a real normed space `H` with
finite-dimensional range `LinearMap.range A`, and `G : H → ℝ` is lower semicontinuous and bounded
below. We prove existence of a sparse global minimizer `μ* = ∑ i : Fin p, γ i • μ i` with
`p ≤ dim (range A)`, `γ i > 0`, `μ i ∈ ext (closedBall 0 1)`, and exact norm attainment
`‖μ*‖ = ∑ i, γ i`.

Specializations cover convex coercive data functions `G` on finite-dimensional `H` via automatic
continuity in finite dimensions, as well as dual Banach spaces `StrongDual ℝ K` equipped with the
weak-* topology via Banach–Alaoglu. General positive witnesses on finite-dimensional real inner
product spaces and finite coordinate duals, alongside negative witnesses on indiscrete
`C₀(ℝ, ℝ)` and `StrongDual ℝ C₀(ℕ, ℝ)`, demonstrate non-vacuity and sharpness of the Hausdorff and
`τ`-continuity hypotheses.

## Main declarations

* `Optimization.lowerSemicontinuous_norm_of_isCompact_closedBall`: `τ`-compactness of closed balls
  in a Hausdorff topology implies `τ`-lower semicontinuous norm.
* `Optimization.exists_sparse_minimizer_linearMap`: Bredies–Carioni sparse representer theorem for
  lower semicontinuous bounded-below data `G` and `τ`-continuous linear observation `A` with
  finite-dimensional range.
* `Optimization.exists_sparse_minimizer_of_convex_coercive`: specialization to convex coercive
  data functions `G : H → ℝ` with bound `p ≤ Module.finrank ℝ H`.
* `Optimization.exists_sparse_minimizer_weakDual_linearMap`: weak-* Banach–Alaoglu
  specialization on `StrongDual ℝ K` for lower semicontinuous bounded-below `G` and
  finite-dimensional `range A`.
* `Optimization.exists_sparse_minimizer_weakDual`: convex coercive weak-* specialization on
  `StrongDual ℝ K`.
* `Optimization.exists_nontrivial_sparse_minimizer_innerProduct`,
  `Optimization.exists_nontrivial_sparse_minimizer_pi`,
  `Optimization.exists_nontrivial_sparse_minimizer_witness`,
  `Optimization.extremePoints_closedBall_indiscrete_c0_empty`,
  `Optimization.exists_nonWeakStarContinuous_not_isMinOn_witness`: non-vacuity and sharpness
  witnesses.
-/

noncomputable section

open Filter Metric Set Topology
open scoped ZeroAtInfty

namespace Optimization

/-! ### Private auxiliary-topology wrapper and boundary/face lemmas -/

section PrivateHelpers

/-- Type synonym isolating an auxiliary topology `τ` on `F` from the norm topology on `F`. -/
private structure AuxTop (F : Type*) (τ : TopologicalSpace F) where
  val : F

private instance instAddCommGroupAuxTop {F : Type*} [AddCommGroup F] (τ : TopologicalSpace F) :
    AddCommGroup (AuxTop F τ) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc _ _ _ := congrArg AuxTop.mk (add_assoc _ _ _)
  zero_add _ := congrArg AuxTop.mk (zero_add _)
  add_zero _ := congrArg AuxTop.mk (add_zero _)
  nsmul_zero _ := congrArg AuxTop.mk (zero_nsmul _)
  nsmul_succ _ _ := congrArg AuxTop.mk (succ_nsmul _ _)
  zsmul_zero' _ := congrArg AuxTop.mk (zero_zsmul _)
  zsmul_succ' n x := congrArg AuxTop.mk (by
    change (Int.ofNat n.succ) • x.val = (Int.ofNat n) • x.val + x.val
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := congrArg AuxTop.mk (by
    change (Int.negSucc n) • x.val = -((Int.ofNat n.succ) • x.val)
    rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])
  neg_add_cancel _ := congrArg AuxTop.mk (neg_add_cancel _)
  add_comm _ _ := congrArg AuxTop.mk (add_comm _ _)
  sub_eq_add_neg _ _ := congrArg AuxTop.mk (sub_eq_add_neg _ _)

private instance instModuleAuxTop {F : Type*} [AddCommGroup F] [Module ℝ F]
    (τ : TopologicalSpace F) : Module ℝ (AuxTop F τ) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := congrArg AuxTop.mk (one_smul ℝ _)
  mul_smul _ _ _ := congrArg AuxTop.mk (mul_smul _ _ _)
  smul_zero _ := congrArg AuxTop.mk (smul_zero _)
  smul_add _ _ _ := congrArg AuxTop.mk (smul_add _ _ _)
  add_smul _ _ _ := congrArg AuxTop.mk (add_smul _ _ _)
  zero_smul _ := congrArg AuxTop.mk (zero_smul ℝ _)

private def auxTopLinearEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    (τ : TopologicalSpace F) : AuxTop F τ ≃ₗ[ℝ] F where
  toFun := AuxTop.val
  invFun := AuxTop.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private instance instTopologicalSpaceAuxTop {F : Type*} (τ : TopologicalSpace F) :
    TopologicalSpace (AuxTop F τ) :=
  TopologicalSpace.induced AuxTop.val τ

private def auxTopHomeomorph {F : Type*} (τ : TopologicalSpace F) :
    let _ : TopologicalSpace F := τ
    AuxTop F τ ≃ₜ F :=
  let _ : TopologicalSpace F := τ
  { toFun := AuxTop.val
    invFun := AuxTop.mk
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := continuous_induced_dom
    continuous_invFun := continuous_induced_rng.mpr continuous_id }

private lemma isCompact_auxTop_iff {F : Type*} {τ : TopologicalSpace F} {s : Set F} :
    IsCompact (AuxTop.mk '' s : Set (AuxTop F τ)) ↔ @IsCompact F τ s := by
  let _ : TopologicalSpace F := τ
  have himg : auxTopHomeomorph τ '' (AuxTop.mk '' s : Set (AuxTop F τ)) = s := by
    ext x; simp [auxTopHomeomorph]
  rw [← (auxTopHomeomorph τ).isCompact_image, himg]

private lemma t2Space_auxTop {F : Type*} {τ : TopologicalSpace F} (h : @T2Space F τ) :
    T2Space (AuxTop F τ) := by
  let _ : TopologicalSpace F := τ
  exact (auxTopHomeomorph τ).isEmbedding.t2Space

private lemma isTopologicalAddGroup_auxTop {F : Type*} [AddCommGroup F] {τ : TopologicalSpace F}
    (h : @IsTopologicalAddGroup F τ _) : IsTopologicalAddGroup (AuxTop F τ) := by
  let _ : TopologicalSpace F := τ
  let e : AuxTop F τ ≃ₜ F := auxTopHomeomorph τ
  refine { continuous_add := ?_, continuous_neg := ?_ }
  · rw [continuous_induced_rng]
    exact continuous_add.comp (e.continuous.fst'.prodMk e.continuous.snd')
  · rw [continuous_induced_rng]
    exact continuous_neg.comp e.continuous

private lemma continuousSMul_auxTop {F : Type*} [AddCommGroup F] [Module ℝ F]
    {τ : TopologicalSpace F} (h : @ContinuousSMul ℝ F _ _ τ) : ContinuousSMul ℝ (AuxTop F τ) := by
  let _ : TopologicalSpace F := τ
  let e : AuxTop F τ ≃ₜ F := auxTopHomeomorph τ
  refine ⟨?_⟩
  rw [continuous_induced_rng]
  exact continuous_smul.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))

private lemma locallyConvexSpace_auxTop {F : Type*} [AddCommGroup F] [Module ℝ F]
    {τ : TopologicalSpace F} (h : @LocallyConvexSpace ℝ F _ _ _ _ τ) :
    LocallyConvexSpace ℝ (AuxTop F τ) :=
  let _ : TopologicalSpace F := τ
  LocallyConvexSpace.induced (auxTopLinearEquiv τ).toLinearMap

/-- For a linear map `A : F →ₗ[ℝ] H` with finite-dimensional range, `0` lies in the interior
(relative to `LinearMap.range A`) of the image of `closedBall (0 : F) 1`. -/
private lemma zero_mem_interior_preimage_range {F H : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : F →ₗ[ℝ] H) [FiniteDimensional ℝ (LinearMap.range A)] :
    (0 : LinearMap.range A) ∈
      interior (Subtype.val ⁻¹' (A '' Metric.closedBall (0 : F) 1)) := by
  let R := LinearMap.range A
  let K_R : Set R := Subtype.val ⁻¹' (A '' Metric.closedBall (0 : F) 1)
  change (0 : R) ∈ interior K_R
  by_cases hsub : Subsingleton R
  · rw [show K_R = Set.univ from Set.eq_univ_of_forall fun x ↦ by
      rw [Subsingleton.elim x 0]
      exact ⟨0, Metric.mem_closedBall_self zero_le_one, map_zero A⟩, interior_univ]
    trivial
  · rw [not_subsingleton_iff_nontrivial] at hsub
    let b := Module.finBasis ℝ R
    let d := Module.finrank ℝ R
    have hd_pos : 0 < d := Module.finrank_pos
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd_pos
    have hpre : ∀ i : Fin d, ∃ ν : F, A ν = (b i : H) := fun i ↦ (b i).2
    choose ν hν using hpre
    let M : ℝ := ∑ i : Fin d, (‖ν i‖ + 1)
    have hM_pos : 0 < M := Finset.sum_pos (fun i _ ↦ by positivity) Finset.univ_nonempty
    let U : Set R := {y | ∀ i : Fin d, |b.repr y i| ≤ M⁻¹}
    have hU_sub : U ⊆ K_R := by
      intro y hy
      let μ : F := ∑ i : Fin d, b.repr y i • ν i
      have hμ_norm : ‖μ‖ ≤ 1 := by
        calc ‖μ‖ ≤ ∑ i : Fin d, ‖b.repr y i • ν i‖ := norm_sum_le _ _
          _ = ∑ i : Fin d, |b.repr y i| * ‖ν i‖ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ∑ i : Fin d, M⁻¹ * (‖ν i‖ + 1) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact mul_le_mul (hy i) (by linarith) (norm_nonneg _) (inv_nonneg.mpr hM_pos.le)
          _ = M⁻¹ * M := by rw [← Finset.mul_sum]
          _ = 1 := inv_mul_cancel₀ hM_pos.ne'
      refine ⟨μ, mem_closedBall_zero_iff.mpr hμ_norm, ?_⟩
      have hy_repr : y = ∑ i : Fin d, b.repr y i • b i := (b.sum_repr y).symm
      rw [map_sum]
      calc ∑ i : Fin d, A (b.repr y i • ν i)
          = ∑ i : Fin d, b.repr y i • (b i : H) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, hν i]
        _ = (∑ i : Fin d, b.repr y i • b i : R).1 := by
            simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        _ = (y : H) := congrArg Subtype.val hy_repr.symm
    have hU_nhds : U ∈ 𝓝 (0 : R) := by
      have hU_eq : U = ⋂ i : Fin d, {y : R | |b.repr y i| ≤ M⁻¹} := by
        ext y; simp [U]
      rw [hU_eq, Filter.iInter_mem]
      intro i
      have hcont : Continuous (fun y : R ↦ |b.repr y i|) :=
        continuous_abs.comp
          (((Finsupp.lapply i).comp b.repr.toLinearMap).continuous_of_finiteDimensional)
      exact (hcont.tendsto 0).eventually (Iic_mem_nhds (by simp [inv_pos.mpr hM_pos]))
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hU_nhds hU_sub)

end PrivateHelpers

end Optimization

public section

namespace Optimization

/-! ### Lower semicontinuity of the norm from compact sublevels -/

section NormLsc

/-- If every positive-radius closed norm ball in a normed space `F` is compact for a Hausdorff
topology `τ`, then the norm `‖·‖ : F → ℝ` is `τ`-lower semicontinuous. -/
theorem lowerSemicontinuous_norm_of_isCompact_closedBall {F : Type*}
    [NormedAddCommGroup F] (τ : TopologicalSpace F) (hτ_t2 : @T2Space F τ)
    (hτ_comp : ∀ α : ℝ, 0 < α → @IsCompact F τ (Metric.closedBall (0 : F) α)) :
    @LowerSemicontinuous F ℝ τ _ (fun μ : F ↦ ‖μ‖) := by
  let _ : TopologicalSpace F := τ
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  change IsClosed {μ : F | ‖μ‖ ≤ a}
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have h_empty : {μ : F | ‖μ‖ ≤ a} = ∅ := by
      ext μ; simp [not_le.mpr (ha.trans_le (norm_nonneg μ))]
    rw [h_empty]
    exact isClosed_empty
  · have h_sing : {μ : F | ‖μ‖ ≤ (0 : ℝ)} = {(0 : F)} := by
      ext μ
      simp only [mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun h ↦ norm_eq_zero.mp (le_antisymm h (norm_nonneg μ)), fun h ↦ by simp [h]⟩
    rw [h_sing]
    exact isClosed_singleton
  · have h_ball : {μ : F | ‖μ‖ ≤ a} = Metric.closedBall (0 : F) a := by
      ext μ; simp [Metric.mem_closedBall, dist_zero_right]
    rw [h_ball]
    exact (hτ_comp a ha).isClosed

end NormLsc

/-! ### Bredies–Carioni variational sparse representer theorem -/

section BrediesCarioni

/-- **Bredies–Carioni Sparse Representer Theorem.** Let `F` be a real normed space equipped with a
locally convex Hausdorff topology `τ` for which every closed norm ball `closedBall (0 : F) α`
(`α > 0`) is `τ`-compact. Let `H` be a real normed space, `A : F →ₗ[ℝ] H` a `τ`-to-norm continuous
linear map with finite-dimensional range `LinearMap.range A`, and `G : H → ℝ` a lower
semicontinuous function bounded below. Then the variational problem `min_{μ ∈ F} (G (A μ) + ‖μ‖)`
admits a sparse global minimizer `μ* = ∑ i : Fin p, γ i • μ i` with
`p ≤ Module.finrank ℝ (LinearMap.range A)`, weights `γ i > 0`, extreme points
`μ i ∈ (Metric.closedBall (0 : F) 1).extremePoints ℝ`, and exact norm attainment
`‖μ*‖ = ∑ i, γ i`. -/
theorem exists_sparse_minimizer_linearMap {F H : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (τ : TopologicalSpace F) (hτ_t2 : @T2Space F τ)
    (hτ_add : @IsTopologicalAddGroup F τ _) (hτ_smul : @ContinuousSMul ℝ F _ _ τ)
    (hτ_lc : @LocallyConvexSpace ℝ F _ _ _ _ τ)
    (hτ_comp : ∀ α : ℝ, 0 < α → @IsCompact F τ (Metric.closedBall (0 : F) α))
    (A : F →ₗ[ℝ] H) [FiniteDimensional ℝ (LinearMap.range A)]
    (hA_cont : @Continuous F H τ _ A)
    {G : H → ℝ} (hG_lsc : LowerSemicontinuous G) (hG_bdd : BddBelow (Set.range G)) :
    ∃ (p : ℕ) (γ : Fin p → ℝ) (μ : Fin p → F),
      p ≤ Module.finrank ℝ (LinearMap.range A) ∧
      (∀ i, 0 < γ i) ∧
      (∀ i, μ i ∈ (Metric.closedBall (0 : F) 1).extremePoints ℝ) ∧
      IsMinOn (fun x : F ↦ G (A x) + ‖x‖) Set.univ (∑ i, γ i • μ i) ∧
      ‖∑ i, γ i • μ i‖ = ∑ i, γ i := by
  classical
  let _ : T2Space (AuxTop F τ) := t2Space_auxTop hτ_t2
  let _ : IsTopologicalAddGroup (AuxTop F τ) := isTopologicalAddGroup_auxTop hτ_add
  let _ : ContinuousSMul ℝ (AuxTop F τ) := continuousSMul_auxTop hτ_smul
  let _ : LocallyConvexSpace ℝ (AuxTop F τ) := locallyConvexSpace_auxTop hτ_lc
  -- Step 1: Existence of a global minimizer `μ₀ : F` of `J x = G (A x) + ‖x‖`.
  let J : F → ℝ := fun x ↦ G (A x) + ‖x‖
  obtain ⟨M, hM⟩ := hG_bdd
  have hM_le : ∀ w : H, M ≤ G w := fun w ↦ hM ⟨w, rfl⟩
  let α₀ : ℝ := max 1 (J 0 - M)
  have hα₀_pos : 0 < α₀ := by positivity
  let S_aux : Set (AuxTop F τ) := AuxTop.mk '' Metric.closedBall (0 : F) α₀
  have hS_comp : IsCompact S_aux := isCompact_auxTop_iff.mpr (hτ_comp α₀ hα₀_pos)
  have hS_ne : S_aux.Nonempty := ⟨AuxTop.mk 0, 0, Metric.mem_closedBall_self hα₀_pos.le, rfl⟩
  have hJ_lsc_aux : LowerSemicontinuous (fun x : AuxTop F τ ↦ J x.val) := by
    have hA_aux : Continuous (fun x : AuxTop F τ ↦ A x.val) := by
      let _ : TopologicalSpace F := τ
      exact hA_cont.comp (auxTopHomeomorph τ).continuous
    have hnorm_aux : LowerSemicontinuous (fun x : AuxTop F τ ↦ ‖x.val‖) := by
      have hnorm_τ := lowerSemicontinuous_norm_of_isCompact_closedBall τ hτ_t2 hτ_comp
      let _ : TopologicalSpace F := τ
      exact hnorm_τ.comp (auxTopHomeomorph τ).continuous
    exact (hG_lsc.comp hA_aux).add hnorm_aux
  obtain ⟨u₀, -, hu₀_min⟩ :=
    LowerSemicontinuousOn.exists_isMinOn hS_ne hS_comp (hJ_lsc_aux.lowerSemicontinuousOn S_aux)
  let μ₀ : F := u₀.val
  have hμ₀_min : IsMinOn J Set.univ μ₀ := by
    intro x _
    by_cases hx : ‖x‖ ≤ α₀
    · exact hu₀_min ⟨x, mem_closedBall_zero_iff.mpr hx, rfl⟩
    · push Not at hx
      have hJ0 : J μ₀ ≤ J 0 :=
        hu₀_min ⟨0, Metric.mem_closedBall_self hα₀_pos.le, rfl⟩
      have hMx : J 0 < J x := by
        have hle : J 0 - M < ‖x‖ := lt_of_le_of_lt (le_max_right 1 (J 0 - M)) hx
        dsimp [J]
        linarith [hM_le (A x)]
      exact hJ0.trans hMx.le
  -- Step 2: Case split on `μ₀ = 0` vs `μ₀ ≠ 0`.
  by_cases hμ₀ : μ₀ = 0
  · refine ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_, ?_⟩
    · simpa [hμ₀] using hμ₀_min
    · simp
  -- Step 3: Nonzero minimizer `α = ‖μ₀‖ > 0` pushes to boundary of `K_R = A(B_F)` in `range A`.
  set α : ℝ := ‖μ₀‖
  have hα_pos : 0 < α := norm_pos_iff.mpr hμ₀
  have hμ₀_min_fib : ∀ μ : F, A μ = A μ₀ → α ≤ ‖μ‖ := fun μ hAeq ↦ by
    have hle := hμ₀_min (mem_univ μ)
    dsimp [J] at hle
    rw [hAeq] at hle
    linarith
  have hw₀_ne : A μ₀ ≠ 0 := by
    intro h0
    have hle := hμ₀_min_fib 0 (by simp [h0])
    rw [norm_zero] at hle
    linarith
  let R := LinearMap.range A
  have hR_nt : Nontrivial R := ⟨⟨⟨A μ₀, ⟨μ₀, rfl⟩⟩, 0, fun h ↦ hw₀_ne (congrArg Subtype.val h)⟩⟩
  let z₀ : R := ⟨α⁻¹ • A μ₀, ⟨α⁻¹ • μ₀, by rw [map_smul]⟩⟩
  let K_R : Set R := Subtype.val ⁻¹' (A '' Metric.closedBall (0 : F) 1)
  have hz₀_mem : z₀ ∈ K_R := by
    refine ⟨α⁻¹ • μ₀, mem_closedBall_zero_iff.mpr ?_, by rw [map_smul]⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_pos), inv_mul_cancel₀ hα_pos.ne']
  have hB1_comp_aux : IsCompact (AuxTop.mk '' Metric.closedBall (0 : F) 1 : Set (AuxTop F τ)) :=
    isCompact_auxTop_iff.mpr (hτ_comp 1 zero_lt_one)
  have hA_aux_cont : Continuous (fun x : AuxTop F τ ↦ A x.val) := by
    let _ : TopologicalSpace F := τ
    exact hA_cont.comp (auxTopHomeomorph τ).continuous
  have hK_comp : IsCompact (A '' Metric.closedBall (0 : F) 1) := by
    have himg : (fun x : AuxTop F τ ↦ A x.val) '' (AuxTop.mk '' Metric.closedBall (0 : F) 1) =
        A '' Metric.closedBall (0 : F) 1 := by
      ext y; simp
    rw [← himg]
    exact hB1_comp_aux.image hA_aux_cont
  have hKR_comp : IsCompact K_R := by
    have hR_closed : IsClosed (R : Set H) := Submodule.isClosed_of_finiteDimensional R
    exact hR_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hK_comp
  have hKR_conv : Convex ℝ K_R :=
    ((convex_closedBall (0 : F) 1).linear_image A).linear_preimage R.subtype
  have hz₀_not_int : z₀ ∉ interior K_R := by
    intro hz₀_int
    have hcont : Continuous (fun t : ℝ ↦ (1 + t) • z₀) :=
      (continuous_const.add continuous_id).smul continuous_const
    have hnhds : (fun t : ℝ ↦ (1 + t) • z₀) ⁻¹' interior K_R ∈ 𝓝 (0 : ℝ) :=
      (isOpen_interior.preimage hcont).mem_nhds (by simpa using hz₀_int)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hmem : (1 + δ / 2) • z₀ ∈ K_R :=
      interior_subset (hball (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_of_pos (half_pos hδ_pos)]; linarith))
    obtain ⟨μ₁, hμ₁_ball, hμ₁_eq⟩ := hmem
    have hμ₁_norm : ‖μ₁‖ ≤ 1 := mem_closedBall_zero_iff.mp hμ₁_ball
    let μ' : F := (α / (1 + δ / 2)) • μ₁
    have hpos1 : 0 < 1 + δ / 2 := by linarith
    have hAμ' : A μ' = A μ₀ := by
      have h1 : A μ₁ = ((1 + δ / 2) * α⁻¹) • A μ₀ := by
        simpa [z₀, smul_smul] using hμ₁_eq
      dsimp only [μ']
      rw [map_smul, h1, smul_smul]
      have : (α / (1 + δ / 2)) * ((1 + δ / 2) * α⁻¹) = 1 := by
        field_simp [hpos1.ne', hα_pos.ne']
      rw [this, one_smul]
    have hnorm_lt : ‖μ'‖ < α := by
      dsimp only [μ']
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hα_pos hpos1)]
      calc (α / (1 + δ / 2)) * ‖μ₁‖ ≤ (α / (1 + δ / 2)) * 1 :=
            mul_le_mul_of_nonneg_left hμ₁_norm (div_pos hα_pos hpos1).le
        _ = α / (1 + δ / 2) := mul_one _
        _ < α := div_lt_self hα_pos (by linarith)
    linarith [hμ₀_min_fib μ' hAμ']
  -- Step 4: Hahn–Banach supporting functional exposes a boundary face `F_exp` of `K_R`.
  have h0_int : (0 : R) ∈ interior K_R := zero_mem_interior_preimage_range A
  obtain ⟨l, hl_lt⟩ :=
    geometric_hahn_banach_open_point hKR_conv.interior isOpen_interior hz₀_not_int
  have hl_z₀_pos : 0 < l z₀ := by simpa using hl_lt 0 h0_int
  have hl_ne : l ≠ 0 := fun h ↦ by simp [h] at hl_z₀_pos
  have hl_le : ∀ y ∈ K_R, l y ≤ l z₀ := fun y hy ↦ by
    have hy_cl : y ∈ closure (interior K_R) := by
      rw [hKR_conv.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0_int⟩]
      exact subset_closure hy
    exact closure_minimal (fun u hu ↦ (hl_lt u hu).le) (isClosed_le l.continuous continuous_const)
      hy_cl
  let F_exp : Set R := l.toExposed K_R
  have hF_exp : IsExposed ℝ K_R F_exp := ContinuousLinearMap.toExposed.isExposed
  have hz₀_F : z₀ ∈ F_exp := ⟨hz₀_mem, fun y hy ↦ hl_le y hy⟩
  have hF_comp : IsCompact F_exp := hF_exp.isCompact hKR_comp
  have hF_conv : Convex ℝ F_exp := hF_exp.convex hKR_conv
  have hF_hull : convexHull ℝ (F_exp.extremePoints ℝ) = F_exp :=
    hF_comp.convexHull_extremePoints hF_conv
  have hz₀_hull : z₀ ∈ convexHull ℝ (F_exp.extremePoints ℝ) := hF_hull.symm ▸ hz₀_F
  -- Step 5: Carathéodory on `F_exp.extremePoints ℝ` gives at most `finrank R` points.
  rw [convexHull_eq_union (𝕜 := ℝ)] at hz₀_hull
  simp only [mem_iUnion, exists_prop] at hz₀_hull
  obtain ⟨T_raw, hT_raw_sub, hT_raw_aff, hz₀_T_raw⟩ := hz₀_hull
  have hT_card_le : T_raw.card ≤ Module.finrank ℝ R := by
    have hker_sub : vectorSpan ℝ (T_raw : Set R) ≤ LinearMap.ker l.toLinearMap := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub]
      have haF : a ∈ F_exp := extremePoints_subset (hT_raw_sub ha)
      have hbF : b ∈ F_exp := extremePoints_subset (hT_raw_sub hb)
      have hla : l a = l z₀ := le_antisymm (hl_le a haF.1) (haF.2 z₀ hz₀_mem)
      have hlb : l b = l z₀ := le_antisymm (hl_le b hbF.1) (hbF.2 z₀ hz₀_mem)
      change l a - l b = 0
      rw [hla, hlb, sub_self]
    have hdim_ker : Module.finrank ℝ (LinearMap.ker l.toLinearMap) + 1 ≤ Module.finrank ℝ R := by
      have hrange : Module.finrank ℝ (LinearMap.range l.toLinearMap) = 1 := by
        have htop : LinearMap.range l.toLinearMap = ⊤ := by
          rw [eq_top_iff]
          intro c _
          refine ⟨(c / l z₀) • z₀, ?_⟩
          simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hl_z₀_pos.ne']
        rw [htop, finrank_top, Module.finrank_self]
      have hadd := LinearMap.finrank_range_add_finrank_ker l.toLinearMap
      omega
    have hcard : Fintype.card T_raw ≤
        Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : T_raw → R))) + 1 :=
      AffineIndependent.card_le_finrank_succ hT_raw_aff
    rw [Fintype.card_coe, show Set.range ((↑) : T_raw → R) = (T_raw : Set R) from Subtype.range_coe]
      at hcard
    exact hcard.trans ((Nat.add_le_add_right (Submodule.finrank_mono hker_sub) 1).trans hdim_ker)
  -- Express `z₀` with strictly positive weights on a subset `T ⊆ F_exp.extremePoints ℝ`.
  rw [Finset.convexHull_eq] at hz₀_T_raw
  obtain ⟨w, hw_nn, hw_sum1, hw_eq⟩ := hz₀_T_raw
  let T : Finset R := T_raw.filter (fun y ↦ 0 < w y)
  have hT_sub_KR : (T : Set R) ⊆ K_R.extremePoints ℝ := fun y hy ↦
    hF_exp.isExtreme.extremePoints_subset_extremePoints
      (hT_raw_sub (Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1))
  have hT_card : T.card ≤ Module.finrank ℝ R :=
    (Finset.card_filter_le _ _).trans hT_card_le
  have hw_pos : ∀ y ∈ T, 0 < w y := fun y hy ↦ (Finset.mem_filter.mp hy).2
  have hw_sum1_T : ∑ y ∈ T, w y = 1 := by
    rw [← hw_sum1]
    exact Finset.sum_filter_of_ne fun y hy hne ↦
      (hw_nn y hy).lt_of_ne' hne
  have hw_eq_T : T.centerMass w id = z₀ := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum1_T, ← hw_eq,
      Finset.centerMass_eq_of_sum_1 _ _ hw_sum1]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot ↦ ?_
    have hle : w y ≤ 0 := by simpa [T, hy] using hnot
    have h0 : w y = 0 := le_antisymm hle (hw_nn y hy)
    simp [h0]
  -- Step 6: Lift each extreme point of `K_R` through `Subtype.val` and `A` to `ext(B_F)`.
  let p := T.card
  let eFin : Fin p ≃ T :=
    Fintype.equivOfCardEq ((Fintype.card_fin p).trans (Fintype.card_coe T).symm)
  have h_lift : ∀ y ∈ K_R.extremePoints ℝ,
      ∃ ν ∈ (Metric.closedBall (0 : F) 1).extremePoints ℝ, A ν = (y : H) := by
    intro y hy
    have hy_H : (y : H) ∈ (A '' Metric.closedBall (0 : F) 1).extremePoints ℝ := by
      have hiff := (TauCeti.mem_extremePoints_iff_linearMap_mem_extremePoints (𝕜 := ℝ)
        (C := K_R) (D := A '' Metric.closedBall (0 : F) 1) (D' := A '' Metric.closedBall (0 : F) 1)
        y IsExtreme.rfl R.subtype Subtype.coe_injective (fun _ ↦ Iff.rfl)
        (fun _ hx ↦ hx) (fun z ⟨ν, _, hν⟩ ↦ ⟨⟨z, ⟨ν, hν⟩⟩, rfl⟩))
      exact hiff.mp hy
    let A_clm : AuxTop F τ →L[ℝ] H := ⟨A.comp (auxTopLinearEquiv τ).toLinearMap, hA_aux_cont⟩
    let A_aff : AuxTop F τ →ᴬ[ℝ] H := A_clm.toContinuousAffineMap
    have himg_eq : A_aff '' (AuxTop.mk '' Metric.closedBall (0 : F) 1) =
        A '' Metric.closedBall (0 : F) 1 := by
      ext z; simp [A_aff, A_clm, auxTopLinearEquiv]
    have hsurj := surjOn_extremePoints_image A_aff hB1_comp_aux
    rw [himg_eq] at hsurj
    obtain ⟨u, hu_ext, hu_eq⟩ := hsurj hy_H
    have hu_mem : u.val ∈ (Metric.closedBall (0 : F) 1).extremePoints ℝ := by
      have hmem := (TauCeti.mem_extremePoints_iff_linearMap_mem_extremePoints (𝕜 := ℝ)
        (C := Metric.closedBall (0 : F) 1)
        (D := (AuxTop.mk '' Metric.closedBall (0 : F) 1 : Set (AuxTop F τ)))
        (D' := (AuxTop.mk '' Metric.closedBall (0 : F) 1 : Set (AuxTop F τ)))
        u.val IsExtreme.rfl (auxTopLinearEquiv τ).symm.toLinearMap
        (auxTopLinearEquiv τ).symm.injective
        (fun x ↦ by simp [auxTopLinearEquiv])
        (fun x hx ↦ ⟨x, hx, rfl⟩)
        (fun z _ ↦ ⟨z.val, rfl⟩))
      exact hmem.mpr hu_ext
    exact ⟨u.val, hu_mem, hu_eq⟩
  choose lift hlift_ext hlift_eq using fun i : Fin p ↦
    h_lift (eFin i).1 (hT_sub_KR (eFin i).2)
  let γ : Fin p → ℝ := fun i ↦ α * w (eFin i).1
  have hγ_pos : ∀ i : Fin p, 0 < γ i := fun i ↦ mul_pos hα_pos (hw_pos _ (eFin i).2)
  have hγ_sum : ∑ i : Fin p, γ i = α := by
    dsimp [γ]
    rw [← Finset.mul_sum, Equiv.sum_comp eFin (fun x : T ↦ w x.1),
      Finset.univ_eq_attach, Finset.sum_attach T w, hw_sum1_T, mul_one]
  let μ_star : F := ∑ i : Fin p, γ i • lift i
  have hA_star : A μ_star = A μ₀ := by
    dsimp only [μ_star]
    rw [map_sum]
    have h1 : ∑ i : Fin p, A (γ i • lift i) = ∑ i : Fin p, (α * w (eFin i).1) • ((eFin i).1 : H) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hlift_eq i]
    rw [h1]
    simp_rw [← smul_smul]
    rw [← Finset.smul_sum, Equiv.sum_comp eFin (fun x : T ↦ w x.1 • (x.1 : H))]
    have hsum_R : ∑ x ∈ T, w x • (x : H) = ((T.centerMass w id : R) : H) := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum1_T]
      simp [AddSubmonoidClass.coe_finsetSum]
    rw [Finset.univ_eq_attach, Finset.sum_attach T (fun x ↦ w x • (x : H)), hsum_R, hw_eq_T]
    change α • (α⁻¹ • A μ₀) = A μ₀
    rw [smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]
  have hnorm_le : ‖μ_star‖ ≤ α := by
    calc ‖μ_star‖ ≤ ∑ i : Fin p, ‖γ i • lift i‖ := norm_sum_le _ _
      _ = ∑ i : Fin p, γ i * ‖lift i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hγ_pos i)]
      _ ≤ ∑ i : Fin p, γ i * 1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (mem_closedBall_zero_iff.mp (extremePoints_subset (hlift_ext i))) (hγ_pos i).le
      _ = α := by simp_rw [mul_one, hγ_sum]
  have hnorm_ge : α ≤ ‖μ_star‖ := hμ₀_min_fib μ_star hA_star
  have hnorm_eq : ‖μ_star‖ = ∑ i : Fin p, γ i := by rw [hγ_sum]; exact le_antisymm hnorm_le hnorm_ge
  have hstar_min : IsMinOn J Set.univ μ_star := fun x _ ↦ by
    have hle := hμ₀_min (mem_univ x)
    dsimp [J] at hle ⊢
    rw [hA_star, le_antisymm hnorm_le hnorm_ge]
    exact hle
  exact ⟨p, γ, lift, hT_card, hγ_pos, hlift_ext, hstar_min, hnorm_eq⟩

/-! ### Convex coercive finite-dimensional specialization -/

/-- **Convex coercive specialization** of `exists_sparse_minimizer_linearMap`: if `G : H → ℝ` is
convex on `Set.univ` and coercive (`Tendsto G (cocompact H) atTop`) on a finite-dimensional real
normed space `H`, then `G` is continuous and bounded below, yielding a sparse minimizer with
`p ≤ Module.finrank ℝ H`. -/
theorem exists_sparse_minimizer_of_convex_coercive {F H : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (τ : TopologicalSpace F) (hτ_t2 : @T2Space F τ)
    (hτ_add : @IsTopologicalAddGroup F τ _) (hτ_smul : @ContinuousSMul ℝ F _ _ τ)
    (hτ_lc : @LocallyConvexSpace ℝ F _ _ _ _ τ)
    (hτ_comp : ∀ α : ℝ, 0 < α → @IsCompact F τ (Metric.closedBall (0 : F) α))
    (A : F →ₗ[ℝ] H) (hA_cont : @Continuous F H τ _ A)
    {G : H → ℝ} (hG_conv : ConvexOn ℝ Set.univ G) (hG_coerc : Tendsto G (cocompact H) atTop) :
    ∃ (p : ℕ) (γ : Fin p → ℝ) (μ : Fin p → F),
      p ≤ Module.finrank ℝ H ∧
      (∀ i, 0 < γ i) ∧
      (∀ i, μ i ∈ (Metric.closedBall (0 : F) 1).extremePoints ℝ) ∧
      IsMinOn (fun x : F ↦ G (A x) + ‖x‖) Set.univ (∑ i, γ i • μ i) ∧
      ‖∑ i, γ i • μ i‖ = ∑ i, γ i := by
  have hG_cont : Continuous G := hG_conv.locallyLipschitz.continuous
  have hG_bdd : BddBelow (Set.range G) := by
    obtain ⟨K, hK_comp, hK_ge⟩ := mem_cocompact.mp (hG_coerc.eventually_ge_atTop (G 0))
    obtain ⟨M, hM⟩ := hK_comp.bddBelow_image hG_cont.continuousOn
    refine ⟨min (G 0) M, ?_⟩
    rintro _ ⟨w, rfl⟩
    by_cases hw : w ∈ K
    · exact (min_le_right _ _).trans (hM (mem_image_of_mem G hw))
    · exact (min_le_left _ _).trans (hK_ge hw)
  obtain ⟨p, γ, μ, hp_le, hγ, hμ, hmin, hnorm⟩ := exists_sparse_minimizer_linearMap
    τ hτ_t2 hτ_add hτ_smul hτ_lc hτ_comp A hA_cont hG_cont.lowerSemicontinuous hG_bdd
  exact ⟨p, γ, μ, hp_le.trans (Submodule.finrank_le _), hγ, hμ, hmin, hnorm⟩

/-! ### Weak-* Banach–Alaoglu dual-space specialization -/

/-- **Weak-* dual-space specialization** of `exists_sparse_minimizer_of_convex_coercive`: when
`F = StrongDual ℝ K` for a real normed space `K` and `A : StrongDual ℝ K →ₗ[ℝ] H` is
weak-*-to-norm continuous (meaning `WeakDual.toStrongDual ∘ ...` is continuous from `WeakDual ℝ K`
to `H`), Banach–Alaoglu automatically supplies the locally convex Hausdorff topology with compact
norm balls, giving a sparse global minimizer of `μ ↦ G (A μ) + ‖μ‖`. -/
theorem exists_sparse_minimizer_weakDual {K H : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (A : StrongDual ℝ K →ₗ[ℝ] H)
    (hA_weak : Continuous (fun μ : WeakDual ℝ K ↦ A (WeakDual.toStrongDual μ)))
    {G : H → ℝ} (hG_conv : ConvexOn ℝ Set.univ G) (hG_coerc : Tendsto G (cocompact H) atTop) :
    ∃ (p : ℕ) (γ : Fin p → ℝ) (μ : Fin p → StrongDual ℝ K),
      p ≤ Module.finrank ℝ H ∧
      (∀ i, 0 < γ i) ∧
      (∀ i, μ i ∈ (Metric.closedBall (0 : StrongDual ℝ K) 1).extremePoints ℝ) ∧
      IsMinOn (fun x : StrongDual ℝ K ↦ G (A x) + ‖x‖) Set.univ (∑ i, γ i • μ i) ∧
      ‖∑ i, γ i • μ i‖ = ∑ i, γ i := by
  let e := (StrongDual.toWeakDual (𝕜 := ℝ) (E := K))
  let τ : TopologicalSpace (StrongDual ℝ K) :=
    TopologicalSpace.induced e (inferInstance : TopologicalSpace (WeakDual ℝ K))
  let he_homeo : let _ : TopologicalSpace (StrongDual ℝ K) := τ
      StrongDual ℝ K ≃ₜ WeakDual ℝ K :=
    let _ : TopologicalSpace (StrongDual ℝ K) := τ
    { toFun := e
      invFun := WeakDual.toStrongDual
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr continuous_id }
  have hW_add : IsTopologicalAddGroup (WeakDual ℝ K) :=
    (WeakDual.withSeminorms ℝ K).isTopologicalAddGroup
  have hW_smul : ContinuousSMul ℝ (WeakDual ℝ K) :=
    (WeakDual.withSeminorms ℝ K).continuousSMul
  have hW_lc : LocallyConvexSpace ℝ (WeakDual ℝ K) :=
    (WeakDual.withSeminorms ℝ K).toLocallyConvexSpace
  have hτ_t2 : @T2Space (StrongDual ℝ K) τ := by
    let _ : TopologicalSpace (StrongDual ℝ K) := τ
    exact he_homeo.isEmbedding.t2Space
  have hτ_add : @IsTopologicalAddGroup (StrongDual ℝ K) τ _ :=
    isTopologicalAddGroup_induced e.toAddMonoidHom
  have hτ_smul : @ContinuousSMul ℝ (StrongDual ℝ K) _ _ τ :=
    ContinuousSMul.induced e.toLinearMap
  have hτ_lc : @LocallyConvexSpace ℝ (StrongDual ℝ K) _ _ _ _ τ :=
    LocallyConvexSpace.induced e.toLinearMap
  have hτ_comp : ∀ α : ℝ, 0 < α → @IsCompact (StrongDual ℝ K) τ (Metric.closedBall 0 α) := by
    intro α _
    let _ : TopologicalSpace (StrongDual ℝ K) := τ
    rw [← he_homeo.isCompact_image]
    have himg : he_homeo '' Metric.closedBall (0 : StrongDual ℝ K) α =
        WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 α := by
      ext y
      simp only [mem_image, mem_preimage, mem_closedBall_zero_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        exact ⟨WeakDual.toStrongDual y, hy, rfl⟩
    rw [himg]
    exact WeakDual.isCompact_closedBall 0 α
  have hA_cont : @Continuous (StrongDual ℝ K) H τ _ A := by
    let _ : TopologicalSpace (StrongDual ℝ K) := τ
    exact hA_weak.comp he_homeo.continuous
  exact exists_sparse_minimizer_of_convex_coercive
    τ hτ_t2 hτ_add hτ_smul hτ_lc hτ_comp A hA_cont hG_conv hG_coerc

end BrediesCarioni

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive non-vacuity witness on an arbitrary nontrivial finite-dimensional real inner product
space `E`: there exists a unit vector `v : E` for which the Riesz-dual quadratic objective
`x ↦ ‖(InnerProductSpace.toDual ℝ E).symm x - 3 • v‖ ^ 2 + ‖x‖` attains its global minimum on
`StrongDual ℝ E` at a nonzero sparse combination `∑ i : Fin p, γ i • μ i` with
`1 ≤ p ≤ Module.finrank ℝ E`, `γ i > 0`, and `μ i ∈ (closedBall 0 1).extremePoints ℝ`. -/
theorem exists_nontrivial_sparse_minimizer_innerProduct {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] :
    ∃ v : E, ‖v‖ = 1 ∧
      ∃ (p : ℕ) (γ : Fin p → ℝ) (μ : Fin p → StrongDual ℝ E),
        1 ≤ p ∧ p ≤ Module.finrank ℝ E ∧
        (∀ i, 0 < γ i) ∧
        (∀ i, μ i ∈ (Metric.closedBall (0 : StrongDual ℝ E) 1).extremePoints ℝ) ∧
        IsMinOn (fun x : StrongDual ℝ E ↦
          ‖(InnerProductSpace.toDual ℝ E).symm x - (3 : ℝ) • v‖ ^ 2 + ‖x‖)
          Set.univ (∑ i, γ i • μ i) ∧
        ‖∑ i, γ i • μ i‖ = ∑ i, γ i := by
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : E)
  let v : E := ‖w₀‖⁻¹ • w₀
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hw₀
  let A : StrongDual ℝ E →ₗ[ℝ] E := (InnerProductSpace.toDual ℝ E).symm.toLinearMap
  let b := stdOrthonormalBasis ℝ E
  have hA_eq : ∀ μ : WeakDual ℝ E, A (WeakDual.toStrongDual μ) = ∑ i, μ (b i) • b i := by
    intro μ
    rw [← b.sum_repr' (A (WeakDual.toStrongDual μ))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hA_weak : Continuous (fun μ : WeakDual ℝ E ↦ A (WeakDual.toStrongDual μ)) := by
    simp_rw [hA_eq]
    refine Finset.induction_on Finset.univ ?_ ?_
    · simpa using continuous_const
    · intro i s hi ih
      simp only [Finset.sum_insert hi]
      exact ((WeakDual.eval_continuous (b i)).smul continuous_const).add ih
  let G : E → ℝ := fun w ↦ ‖w - (3 : ℝ) • v‖ ^ 2
  have hG_conv : ConvexOn ℝ Set.univ G := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp [G]
    let u₁ : E := x - (3 : ℝ) • v
    let u₂ : E := y - (3 : ℝ) • v
    have hcomb : (a • x + b • y) - (3 : ℝ) • v = a • u₁ + b • u₂ := by
      dsimp only [u₁, u₂]
      calc (a • x + b • y) - (3 : ℝ) • v
          = (a • x + b • y) - (a + b) • ((3 : ℝ) • v) := by rw [hab, one_smul]
        _ = a • (x - (3 : ℝ) • v) + b • (y - (3 : ℝ) • v) := by module
    rw [hcomb]
    have h1 : ‖a • u₁ + b • u₂‖ ^ 2 =
        a ^ 2 * ‖u₁‖ ^ 2 + 2 * (a * b) * inner ℝ u₁ u₂ + b ^ 2 * ‖u₂‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ha, abs_of_nonneg hb, inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]
      ring
    have h2 : ‖u₁ - u₂‖ ^ 2 = ‖u₁‖ ^ 2 - 2 * inner ℝ u₁ u₂ + ‖u₂‖ ^ 2 := norm_sub_sq_real u₁ u₂
    have h3 : a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 - ‖a • u₁ + b • u₂‖ ^ 2 =
        (a * b) * ‖u₁ - u₂‖ ^ 2 := by
      have hb' : b = 1 - a := by linarith
      rw [h1, h2, hb']
      ring
    have h4 : 0 ≤ (a * b) * ‖u₁ - u₂‖ ^ 2 := by positivity
    linarith
  have hG_coerc : Tendsto G (cocompact E) atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    change {w : E | R ≤ G w} ∈ cocompact E
    rw [mem_cocompact]
    let M : ℝ := Real.sqrt (max R 0) + 3
    refine ⟨Metric.closedBall (0 : E) M, isCompact_closedBall 0 M, fun w hw ↦ ?_⟩
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hw
    have h3v : ‖(3 : ℝ) • v‖ = 3 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hv, mul_one]
    have hsub : Real.sqrt (max R 0) < ‖w - (3 : ℝ) • v‖ := by
      have htri : ‖w‖ ≤ ‖w - (3 : ℝ) • v‖ + ‖(3 : ℝ) • v‖ := by
        simpa using norm_add_le (w - (3 : ℝ) • v) ((3 : ℝ) • v)
      linarith
    have hsq : max R 0 < ‖w - (3 : ℝ) • v‖ ^ 2 := by
      have hsq' : (Real.sqrt (max R 0)) ^ 2 < ‖w - (3 : ℝ) • v‖ ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg (max R 0)]) hsub
      rwa [Real.sq_sqrt (le_max_right R 0)] at hsq'
    dsimp [G]
    linarith [le_max_left R 0]
  obtain ⟨p, γ, μ, hp_le, hγ, hμ, hmin, hnorm⟩ :=
    exists_sparse_minimizer_weakDual A hA_weak hG_conv hG_coerc
  have hp_pos : 1 ≤ p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    subst hpz
    have hsum0 : (∑ i : Fin 0, γ i • μ i) = 0 := Finset.sum_empty
    rw [hsum0] at hmin
    let x₁ : StrongDual ℝ E := InnerProductSpace.toDual ℝ E v
    have hle := hmin (mem_univ x₁)
    have hAx₁ : (InnerProductSpace.toDual ℝ E).symm x₁ = v :=
      (InnerProductSpace.toDual ℝ E).symm_apply_apply v
    have hnx₁ : ‖x₁‖ = 1 := by
      dsimp [x₁]
      rw [LinearIsometryEquiv.norm_map, hv]
    have h0v : ‖(0 : E) - (3 : ℝ) • v‖ = 3 := by
      rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), hv, mul_one]
    have hvv : ‖v - (3 : ℝ) • v‖ = 2 := by
      have heq : v - (3 : ℝ) • v = (-2 : ℝ) • v := by module
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num), hv]
      norm_num
    dsimp [A, G] at hle
    change ‖(InnerProductSpace.toDual ℝ E).symm 0 - (3 : ℝ) • v‖ ^ 2 +
        ‖(0 : StrongDual ℝ E)‖ ≤
        ‖(InnerProductSpace.toDual ℝ E).symm x₁ - (3 : ℝ) • v‖ ^ 2 + ‖x₁‖ at hle
    rw [map_zero, hAx₁, h0v, hvv, hnx₁, norm_zero] at hle
    norm_num at hle
  refine ⟨v, hv, p, γ, μ, hp_pos, hp_le, hγ, hμ, ?_, hnorm⟩
  simpa [A, G] using hmin

/-- Positive non-vacuity witness on the dual of a finite coordinate space `ι → ℝ`: for any index
`i₀ : ι`, the coordinate-evaluation quadratic objective
`x ↦ (x (Pi.single i₀ 1) - 3) ^ 2 + (∑ j ∈ Finset.univ.erase i₀, (x (Pi.single j 1)) ^ 2) + ‖x‖`
attains its global minimum on `StrongDual ℝ (ι → ℝ)` at a nonzero sparse combination
`∑ i : Fin p, γ i • μ i` with `1 ≤ p ≤ Fintype.card ι`, `γ i > 0`, and
`μ i ∈ (closedBall 0 1).extremePoints ℝ`. -/
theorem exists_nontrivial_sparse_minimizer_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) :
    ∃ (p : ℕ) (γ : Fin p → ℝ) (μ : Fin p → StrongDual ℝ (ι → ℝ)),
      1 ≤ p ∧ p ≤ Fintype.card ι ∧
      (∀ i, 0 < γ i) ∧
      (∀ i, μ i ∈ (Metric.closedBall (0 : StrongDual ℝ (ι → ℝ)) 1).extremePoints ℝ) ∧
      IsMinOn (fun x : StrongDual ℝ (ι → ℝ) ↦
        (x (Pi.single i₀ 1) - 3) ^ 2 +
          (∑ j ∈ Finset.univ.erase i₀, (x (Pi.single j 1)) ^ 2) + ‖x‖)
        Set.univ (∑ i, γ i • μ i) ∧
      ‖∑ i, γ i • μ i‖ = ∑ i, γ i := by
  let A : StrongDual ℝ (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x j ↦ x (Pi.single j 1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hA_weak : Continuous (fun μ : WeakDual ℝ (ι → ℝ) ↦ A (WeakDual.toStrongDual μ)) :=
    continuous_pi fun j ↦ WeakDual.eval_continuous (Pi.single j 1)
  let G : (ι → ℝ) → ℝ := fun w ↦
    (w i₀ - 3) ^ 2 + ∑ j ∈ Finset.univ.erase i₀, (w j) ^ 2
  have hG_conv : ConvexOn ℝ Set.univ G := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp [G]
    have hb' : b = 1 - a := by linarith
    subst hb'
    have h0 : a * (x i₀ - 3) ^ 2 + (1 - a) * (y i₀ - 3) ^ 2 -
        (a * x i₀ + (1 - a) * y i₀ - 3) ^ 2 =
        a * (1 - a) * ((x i₀ - 3) - (y i₀ - 3)) ^ 2 := by ring
    have h0_nn : 0 ≤ a * (1 - a) * ((x i₀ - 3) - (y i₀ - 3)) ^ 2 := by positivity
    have hsum : ∑ j ∈ Finset.univ.erase i₀, (a * x j + (1 - a) * y j) ^ 2 ≤
        a * (∑ j ∈ Finset.univ.erase i₀, (x j) ^ 2) +
          (1 - a) * (∑ j ∈ Finset.univ.erase i₀, (y j) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj_id : a * (x j) ^ 2 + (1 - a) * (y j) ^ 2 - (a * x j + (1 - a) * y j) ^ 2 =
          a * (1 - a) * (x j - y j) ^ 2 := by ring
      have hj_nn : 0 ≤ a * (1 - a) * (x j - y j) ^ 2 := by positivity
      linarith
    linarith
  have hG_coerc : Tendsto G (cocompact (ι → ℝ)) atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    change {w : ι → ℝ | R ≤ G w} ∈ cocompact (ι → ℝ)
    rw [mem_cocompact]
    let M : ℝ := max 3 (Real.sqrt (max R 0) + 3)
    refine ⟨Metric.closedBall 0 M, isCompact_closedBall 0 M, fun w hw ↦ ?_⟩
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hw
    have hj : ∃ j : ι, M < ‖w j‖ := by
      by_contra! hall
      exact (not_le_of_gt hw) ((pi_norm_le_iff_of_nonneg (by positivity)).mpr hall)
    obtain ⟨j, hj⟩ := hj
    rw [Real.norm_eq_abs] at hj
    by_cases hji : j = i₀
    · subst hji
      have hsq : max R 0 < (w j - 3) ^ 2 := by
        have hgt : Real.sqrt (max R 0) < |w j - 3| := by
          have : Real.sqrt (max R 0) + 3 < |w j| := lt_of_le_of_lt (le_max_right _ _) hj
          rcases abs_cases (w j) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [abs_nonneg (w j - 3),
            neg_abs_le (w j - 3), le_abs_self (w j - 3)]
        have hsq_abs : (Real.sqrt (max R 0)) ^ 2 < |w j - 3| ^ 2 :=
          sq_lt_sq' (by linarith [Real.sqrt_nonneg (max R 0)]) hgt
        rwa [Real.sq_sqrt (le_max_right R 0), sq_abs] at hsq_abs
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.erase j, (w k) ^ 2 :=
        Finset.sum_nonneg fun k _ ↦ sq_nonneg _
      dsimp [G]
      linarith [le_max_left R 0]
    · have hmem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      have hsq : max R 0 < (w j) ^ 2 := by
        have hgt : Real.sqrt (max R 0) < |w j| :=
          lt_of_le_of_lt (by linarith [le_max_right (3 : ℝ) (Real.sqrt (max R 0) + 3)]) hj
        have hsq_abs : (Real.sqrt (max R 0)) ^ 2 < |w j| ^ 2 :=
          sq_lt_sq' (by linarith [Real.sqrt_nonneg (max R 0)]) hgt
        rwa [Real.sq_sqrt (le_max_right R 0), sq_abs] at hsq_abs
      have hle_sum : (w j) ^ 2 ≤ ∑ k ∈ Finset.univ.erase i₀, (w k) ^ 2 :=
        Finset.single_le_sum (fun k _ ↦ sq_nonneg (w k)) hmem
      have h0_nn : 0 ≤ (w i₀ - 3) ^ 2 := sq_nonneg _
      dsimp [G]
      linarith [le_max_left R 0]
  obtain ⟨p, γ, μ, hp_le, hγ, hμ, hmin, hnorm⟩ :=
    exists_sparse_minimizer_weakDual A hA_weak hG_conv hG_coerc
  have hp_pos : 1 ≤ p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    subst hpz
    have hsum0 : (∑ i : Fin 0, γ i • μ i) = 0 := Finset.sum_empty
    rw [hsum0] at hmin
    let x₁ : StrongDual ℝ (ι → ℝ) := ContinuousLinearMap.proj (R := ℝ) i₀
    have hle := hmin (mem_univ x₁)
    have hx₁0 : x₁ (Pi.single i₀ 1) = 1 := by simp [x₁]
    have hx₁_other : ∀ j ∈ Finset.univ.erase i₀, x₁ (Pi.single j 1) = 0 := fun j hj ↦ by
      have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      simp [x₁, Pi.single_eq_of_ne hne.symm]
    have hnx₁ : ‖x₁‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      simpa [x₁] using norm_le_pi_norm v i₀
    dsimp [A, G] at hle
    change (0 - 3 : ℝ) ^ 2 + (∑ _j ∈ Finset.univ.erase i₀, (0 : ℝ) ^ 2) +
        ‖(0 : StrongDual ℝ (ι → ℝ))‖ ≤
        (x₁ (Pi.single i₀ 1) - 3) ^ 2 +
          (∑ j ∈ Finset.univ.erase i₀, (x₁ (Pi.single j 1)) ^ 2) + ‖x₁‖ at hle
    have hsum_x₁ : (∑ j ∈ Finset.univ.erase i₀, (x₁ (Pi.single j 1)) ^ 2) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hx₁_other j hj]; norm_num
    rw [hx₁0, hsum_x₁, norm_zero] at hle
    simp only [zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at hle
    nlinarith [norm_nonneg x₁]
  refine ⟨p, γ, μ, hp_pos, ?_, hγ, hμ, ?_, hnorm⟩
  · simpa [Module.finrank_pi] using hp_le
  · simpa [A, G] using hmin

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Positive non-vacuity witness: on `F = StrongDual ℝ (Fin 2 → ℝ)` with `A = id` and
`G w = (w 0 - 3)^2 + (w 1)^2`, `exists_sparse_minimizer_weakDual` produces a nonzero sparse global
minimizer supported on extreme points of the dual unit ball. -/
theorem exists_nontrivial_sparse_minimizer_witness :
    ∃ (p : ℕ) (γ : Fin p → ℝ) (μ : Fin p → StrongDual ℝ (Fin 2 → ℝ)),
      1 ≤ p ∧ p ≤ 2 ∧
      (∀ i, 0 < γ i) ∧
      (∀ i, μ i ∈ (Metric.closedBall (0 : StrongDual ℝ (Fin 2 → ℝ)) 1).extremePoints ℝ) ∧
      IsMinOn (fun x : StrongDual ℝ (Fin 2 → ℝ) ↦
        (x (Pi.single 0 1) - 3) ^ 2 + (x (Pi.single 1 1)) ^ 2 + ‖x‖)
        Set.univ (∑ i, γ i • μ i) ∧
      ‖∑ i, γ i • μ i‖ = ∑ i, γ i := by
  obtain ⟨p, γ, μ, hp_pos, hp_le, hγ, hμ, hmin, hnorm⟩ :=
    exists_nontrivial_sparse_minimizer_pi (0 : Fin 2)
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  refine ⟨p, γ, μ, hp_pos, by simpa using hp_le, hγ, hμ, ?_, hnorm⟩
  simpa [herase] using hmin

/-- Sharpness witness for the Hausdorff hypothesis (`hτ_t2`): on `C₀(ℝ, ℝ)` equipped with the
indiscrete topology `⊤`, every subset is compact and `(C₀(ℝ, ℝ), ⊤)` is locally convex, yet the
closed unit ball has no extreme points (`extremePoints ℝ (closedBall 0 1) = ∅`). -/
theorem extremePoints_closedBall_indiscrete_c0_empty :
    @LocallyConvexSpace ℝ C₀(ℝ, ℝ) _ _ _ _ ⊤ ∧
      (∀ α : ℝ, 0 < α → @IsCompact C₀(ℝ, ℝ) ⊤ (Metric.closedBall 0 α)) ∧
      (Metric.closedBall (0 : C₀(ℝ, ℝ)) 1).extremePoints ℝ = ∅ := by
  refine ⟨?_, fun _ _ ↦ ?_,
    ZeroAtInftyContinuousMap.extremePoints_closedBall_one_eq_empty fun hcomp ↦ ?_⟩
  · let _ : TopologicalSpace C₀(ℝ, ℝ) := ⊤
    refine ⟨fun x ↦ Filter.hasBasis_iff.2 fun s ↦ ⟨fun hs ↦ ?_, fun ⟨w, ⟨hw, _⟩, hws⟩ ↦ ?_⟩⟩
    · rw [nhds_top] at hs
      refine ⟨Set.univ, ⟨by rw [nhds_top]; exact Filter.univ_mem, convex_univ⟩, ?_⟩
      rw [Filter.mem_top.mp hs]
      exact subset_rfl
    · exact Filter.mem_of_superset hw hws
  · let _ : TopologicalSpace C₀(ℝ, ℝ) := ⊤
    rw [isCompact_iff_finite_subcover]
    intro ι U hU_open hU_cov
    by_cases h0 : (0 : C₀(ℝ, ℝ)) ∈ Metric.closedBall 0 ‹_›
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hU_cov h0)
      have hU_univ : U i = Set.univ := by
        rcases (TopologicalSpace.isOpen_top_iff (U i)).mp (hU_open i) with h_emp | h_univ
        · simp [h_emp] at hi
        · exact h_univ
      exact ⟨{i}, fun x _ ↦ mem_iUnion.mpr ⟨i, by simp [hU_univ]⟩⟩
    · refine ⟨∅, fun x hx ↦ False.elim (h0 ?_)⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      exact le_trans (norm_zero.le) (le_trans (norm_nonneg x) hx)
  · obtain ⟨B, hB⟩ := hcomp.isCompact_univ.bddAbove
    linarith [hB (Set.mem_univ (B + 1))]

/-- Sharpness witness for the `τ`-continuity hypothesis (`hA_cont`): on `F = StrongDual ℝ C₀(ℕ, ℝ)`
equipped with the weak-* topology, Banach–Alaoglu holds, yet the norm-continuous functional
`Ψ μ = ∑' n, (1 - 1 / (n + 2)) * μ e_n` (whose dual norm is `1` and unattained for `μ ≠ 0`) fails
weak-* continuity and yields a convex coercive loss `G(t) = (t - 2)²` for which
`μ ↦ (Ψ μ - 2)² + ‖μ‖` attains no global minimum on `F` (its infimum is `7 / 4`, approached along
`(3 / 2) • δ_n` of norm `3 / 2`, while any `μ` satisfies
`(Ψ μ - 2)² + ‖μ‖ > (‖μ‖ - 2)² + ‖μ‖ ≥ 7 / 4` for `μ ≠ 0` and `4 > 7 / 4` at `0`). -/
theorem exists_nonWeakStarContinuous_not_isMinOn_witness :
    ∃ Ψ : StrongDual ℝ (StrongDual ℝ C₀(ℕ, ℝ)),
      ¬ ∃ μ₀ : StrongDual ℝ C₀(ℕ, ℝ),
        IsMinOn (fun μ ↦ (Ψ μ - 2) ^ 2 + ‖μ‖) Set.univ μ₀ := by
  classical
  -- Basis functions `e n : C₀(ℕ, ℝ)` (`Pi.single n 1`).
  let e : ℕ → C₀(ℕ, ℝ) := fun n ↦
    { toFun := fun k ↦ if k = n then 1 else 0
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [_root_.tendsto_nhds]
        intro s hs h0s
        rw [cocompact_eq_cofinite, Filter.mem_cofinite]
        refine Set.Finite.subset (Set.finite_singleton n) fun k hk ↦ ?_
        simp only [mem_compl_iff, mem_preimage] at hk
        by_contra hne
        simp only [mem_singleton_iff] at hne
        exact hk (by simpa [hne] using h0s) }
  have he_norm : ∀ n : ℕ, ‖e n‖ = 1 := fun n ↦ by
    apply le_antisymm
    · rw [ZeroAtInftyContinuousMap.norm_le zero_le_one]
      intro k
      by_cases hk : k = n <;> simp [e, hk]
    · calc (1 : ℝ) = ‖(e n) n‖ := by simp [e]
        _ ≤ ‖e n‖ := (e n).norm_coe_le_norm n
  have hsum_abs_le : ∀ (μ : StrongDual ℝ C₀(ℕ, ℝ)) (s : Finset ℕ),
      ∑ n ∈ s, |μ (e n)| ≤ ‖μ‖ := by
    intro μ s
    let f : C₀(ℕ, ℝ) := ∑ n ∈ s, (if 0 ≤ μ (e n) then (1 : ℝ) else -1) • e n
    have hf_apply : ∀ k : ℕ, f k = if k ∈ s then (if 0 ≤ μ (e k) then 1 else -1) else 0 := by
      intro k
      have hf_sum : f k = ∑ n ∈ s, (if 0 ≤ μ (e n) then (1 : ℝ) else -1) * (e n) k := by
        dsimp only [f]
        simp only [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        split_ifs <;> simp
      rw [hf_sum]
      by_cases hk : k ∈ s
      · rw [Finset.sum_eq_single k (fun n _ hne ↦ by simp [e, hne.symm]) (fun h ↦ absurd hk h)]
        simp [e, hk]
      · rw [Finset.sum_eq_zero fun n hn ↦ by simp [e, show k ≠ n from fun h ↦ hk (h ▸ hn)]]
        simp [hk]
    have hf_norm : ‖f‖ ≤ 1 := by
      rw [ZeroAtInftyContinuousMap.norm_le zero_le_one]
      intro k
      rw [hf_apply k]
      split_ifs <;> norm_num
    have hμf : μ f = ∑ n ∈ s, |μ (e n)| := by
      dsimp only [f]
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      by_cases hn : 0 ≤ μ (e n)
      · simp [hn, abs_of_nonneg hn]
      · simp [hn, abs_of_neg (lt_of_not_ge hn)]
    rw [← hμf]
    exact (le_abs_self (μ f)).trans
      ((μ.le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg μ) hf_norm))
  have hsummable_abs : ∀ μ : StrongDual ℝ C₀(ℕ, ℝ), Summable (fun n : ℕ ↦ |μ (e n)|) :=
    fun μ ↦ summable_of_sum_le (fun _ ↦ abs_nonneg _) (fun s ↦ hsum_abs_le μ s)
  let w : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have hw_lt : ∀ n : ℕ, 0 ≤ w n ∧ w n < 1 := fun n ↦ by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith)), sub_lt_self _ (by positivity)⟩
  have hsummable_w : ∀ μ : StrongDual ℝ C₀(ℕ, ℝ), Summable (fun n : ℕ ↦ w n * μ (e n)) := by
    intro μ
    refine Summable.of_norm_bounded (hsummable_abs μ) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_lt n).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw_lt n).2.le
  let Ψlin : StrongDual ℝ C₀(ℕ, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun μ ↦ ∑' n : ℕ, w n * μ (e n)
      map_add' := fun μ ν ↦ by
        simp only [add_apply, mul_add]
        exact (hsummable_w μ).tsum_add (hsummable_w ν)
      map_smul' := fun c μ ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]
        exact (hsummable_w μ).tsum_const_smul c }
  have hΨ_bound : ∀ μ : StrongDual ℝ C₀(ℕ, ℝ), ‖Ψlin μ‖ ≤ 1 * ‖μ‖ := fun μ ↦ by
    rw [one_mul, Real.norm_eq_abs]
    have h1 : ‖∑' n : ℕ, w n * μ (e n)‖ ≤ ∑' n : ℕ, ‖w n * μ (e n)‖ :=
      norm_tsum_le_tsum_norm (hsummable_w μ).abs
    rw [Real.norm_eq_abs] at h1
    have h2 : ∑' n : ℕ, |w n * μ (e n)| ≤ ∑' n : ℕ, |μ (e n)| := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_) (hsummable_w μ).abs (hsummable_abs μ)
      rw [abs_mul, abs_of_nonneg (hw_lt n).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hw_lt n).2.le
    have h3 : ∑' n : ℕ, |μ (e n)| ≤ ‖μ‖ := (hsummable_abs μ).tsum_le_of_sum_le (hsum_abs_le μ)
    change |∑' n : ℕ, w n * μ (e n)| ≤ ‖μ‖
    have h1' : |∑' n : ℕ, w n * μ (e n)| ≤ ∑' n : ℕ, |w n * μ (e n)| := by
      simpa only [Real.norm_eq_abs] using h1
    linarith
  let Ψ : StrongDual ℝ (StrongDual ℝ C₀(ℕ, ℝ)) := LinearMap.mkContinuous Ψlin 1 hΨ_bound
  have hΨ_strict : ∀ μ : StrongDual ℝ C₀(ℕ, ℝ), μ ≠ 0 → Ψ μ < ‖μ‖ := by
    intro μ hμ_ne
    have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ_ne
    by_cases hall : ∀ n : ℕ, μ (e n) = 0
    · have hΨ0 : Ψ μ = 0 := by
        change ∑' n : ℕ, w n * μ (e n) = 0
        simp [hall]
      linarith
    · push Not at hall
      obtain ⟨n₀, hn₀⟩ := hall
      have hdiff_pos : 0 < (1 - w n₀) * |μ (e n₀)| :=
        mul_pos (sub_pos.mpr (hw_lt n₀).2) (abs_pos.mpr hn₀)
      have hterm_le : ∀ n : ℕ, w n * μ (e n) ≤ |μ (e n)| := fun n ↦
        (le_abs_self _).trans (by
          rw [abs_mul, abs_of_nonneg (hw_lt n).1]
          exact mul_le_of_le_one_left (abs_nonneg _) (hw_lt n).2.le)
      have hdiff_nonneg : ∀ n : ℕ, 0 ≤ |μ (e n)| - w n * μ (e n) :=
        fun n ↦ sub_nonneg.mpr (hterm_le n)
      have hsub_summable : Summable (fun n : ℕ ↦ |μ (e n)| - w n * μ (e n)) :=
        (hsummable_abs μ).sub (hsummable_w μ)
      have hle_diff : (1 - w n₀) * |μ (e n₀)| ≤ ∑' n : ℕ, (|μ (e n)| - w n * μ (e n)) := by
        calc (1 - w n₀) * |μ (e n₀)| = |μ (e n₀)| - w n₀ * |μ (e n₀)| := by ring
          _ ≤ |μ (e n₀)| - w n₀ * μ (e n₀) := by
              nlinarith [(hw_lt n₀).1, le_abs_self (μ (e n₀))]
          _ ≤ ∑' n : ℕ, (|μ (e n)| - w n * μ (e n)) :=
              Summable.le_tsum hsub_summable n₀ (fun n _ ↦ hdiff_nonneg n)
      rw [(hsummable_abs μ).tsum_sub (hsummable_w μ)] at hle_diff
      have hsum_le : ∑' n : ℕ, |μ (e n)| ≤ ‖μ‖ :=
        (hsummable_abs μ).tsum_le_of_sum_le (hsum_abs_le μ)
      change ∑' n : ℕ, w n * μ (e n) < ‖μ‖
      linarith
  refine ⟨Ψ, ?_⟩
  rintro ⟨μ₀, hμ₀_min⟩
  have hJ_val : ∀ n : ℕ, ∃ ν : StrongDual ℝ C₀(ℕ, ℝ),
      (Ψ ν - 2) ^ 2 + ‖ν‖ = (3 / 2 * w n - 2) ^ 2 + 3 / 2 := by
    intro n
    let ev_n : StrongDual ℝ C₀(ℕ, ℝ) := (3 / 2 : ℝ) • ZeroAtInftyContinuousMap.evalCLM ℝ n
    have hev_norm : ‖ev_n‖ = 3 / 2 := by
      apply le_antisymm
      · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f ↦ ?_
        rw [Real.norm_eq_abs]
        have hevn_f : ev_n f = (3 / 2 : ℝ) * f n := by
          simp [ev_n, ZeroAtInftyContinuousMap.evalCLM_apply]
        rw [hevn_f, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
        exact mul_le_mul_of_nonneg_left (by simpa using f.norm_coe_le_norm n) (by norm_num)
      · have hle := ev_n.le_opNorm (e n)
        rw [he_norm, mul_one] at hle
        have hevn : ev_n (e n) = 3 / 2 := by simp [ev_n, e]
        rw [hevn, Real.norm_of_nonneg (by norm_num)] at hle
        exact hle
    have hΨev : Ψ ev_n = 3 / 2 * w n := by
      change ∑' k : ℕ, w k * ev_n (e k) = 3 / 2 * w n
      rw [tsum_eq_single n]
      · simp [ev_n, e, mul_comm]
      · intro k hk
        have hzero : (e k) n = 0 := by simp [e, hk.symm]
        simp [ev_n, ZeroAtInftyContinuousMap.evalCLM_apply, hzero]
    refine ⟨ev_n, ?_⟩
    rw [hΨev, hev_norm]
  have hJ_le_7_4 : (Ψ μ₀ - 2) ^ 2 + ‖μ₀‖ ≤ 7 / 4 := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let δ : ℝ := min (ε / 3) (Real.sqrt (ε / 2))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ / (3 / 2) by positivity)
    obtain ⟨ν, hν⟩ := hJ_val n
    have hle : (Ψ μ₀ - 2) ^ 2 + ‖μ₀‖ ≤ (Ψ ν - 2) ^ 2 + ‖ν‖ := hμ₀_min (mem_univ ν)
    rw [hν] at hle
    have hdiff : 3 / 2 * w n - 2 = -(1 / 2 + 3 / 2 * ((n : ℝ) + 2)⁻¹) := by simp [w]; ring
    have hsq_eq : (3 / 2 * w n - 2) ^ 2 + 3 / 2 =
        7 / 4 + 3 / 2 * ((n : ℝ) + 2)⁻¹ + (3 / 2 * ((n : ℝ) + 2)⁻¹) ^ 2 := by
      rw [hdiff]; ring
    have hn_lt : 3 / 2 * ((n : ℝ) + 2)⁻¹ < δ := by
      have hn1 : 1 / ((n : ℝ) + 1) < δ / (3 / 2) := hn
      have hn2 : ((n : ℝ) + 2)⁻¹ < 1 / ((n : ℝ) + 1) := by
        rw [one_div]
        exact inv_strictAnti₀ (by positivity) (by linarith)
      linarith
    have hn_pos : 0 < 3 / 2 * ((n : ℝ) + 2)⁻¹ := by positivity
    have h1 : 3 / 2 * ((n : ℝ) + 2)⁻¹ < ε / 3 := hn_lt.trans_le (min_le_left _ _)
    have h2 : (3 / 2 * ((n : ℝ) + 2)⁻¹) ^ 2 < ε / 2 := by
      calc (3 / 2 * ((n : ℝ) + 2)⁻¹) ^ 2 < (Real.sqrt (ε / 2)) ^ 2 :=
            sq_lt_sq' (by linarith [Real.sqrt_nonneg (ε / 2)]) (hn_lt.trans_le (min_le_right _ _))
        _ = ε / 2 := Real.sq_sqrt (by positivity)
    rw [hsq_eq] at hle
    linarith
  by_cases hμ₀ : μ₀ = 0
  · subst hμ₀
    simp only [map_zero, zero_sub, norm_zero, add_zero] at hJ_le_7_4
    norm_num at hJ_le_7_4
  · have hlt : Ψ μ₀ < ‖μ₀‖ := hΨ_strict μ₀ hμ₀
    have hsq_id : (Ψ μ₀ - 2) ^ 2 + Ψ μ₀ = (Ψ μ₀ - 3 / 2) ^ 2 + 7 / 4 := by ring
    linarith [sq_nonneg (Ψ μ₀ - 3 / 2)]

end Witnesses

end Optimization
