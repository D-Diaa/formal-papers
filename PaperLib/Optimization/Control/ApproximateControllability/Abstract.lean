module

public import PaperLib.Optimization.Control.SemilinearControl.LinearGramian

import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# Abstract Semigroup Approximate Controllability and Observability Duality

This module develops approximate controllability for abstract linear evolution control systems
$$z'(t) = A z(t) + B u(t), \qquad 0 < t \le T, \quad z(0) = z_0,$$
driven by a strongly continuous semigroup $S$ on a real Banach or Hilbert space with bounded input
operator $B \in \mathcal{L}(U, H)$ and controls $u \in L^2(0, T; U)$.

We define `IsApproximatelyControllable`, verify that linear exact controllability implies
approximate controllability, establish the Hilbert-space duality characterizations via dense range
of `linearReachMap`, injectivity of its adjoint, and finite-horizon observability on `[0, T]`
(including restriction to $\ker(B^*)$), construct the closed unobservable subspace
`unobservableSubspace` and finite-horizon unobservable subspace `unobservableSubspaceOn`,
prove invariance of the unobservable subspace and its orthogonal complement under the semigroup,
adjoint semigroup, and $B B^*$, develop invariant-subspace restrictions (`restrictSemigroup` and
`restrictControlOp`), prove approximate controllability on `(unobservableSubspace S B)ᗮ` whenever
`unobservableSubspaceOn S B T ≤ unobservableSubspace S B`, and supply positive and negative/subspace
witnesses on `WithLp 2 (ℝ × ℝ)`.

## Main definitions

* `PaperLib.Optimization.Control.ApproximateControllability.IsApproximatelyControllable`:
  approximate controllability for linear mild solutions on `[0, T]`.
* `PaperLib.Optimization.Control.ApproximateControllability.unobservableSubspace`,
  `PaperLib.Optimization.Control.ApproximateControllability.unobservableSubspaceOn`:
  global and finite-horizon unobservable subspaces of `(S, B)`.
* `PaperLib.Optimization.Control.ApproximateControllability.restrictSemigroup`,
  `PaperLib.Optimization.Control.ApproximateControllability.restrictControlOp`:
  restrictions of a strongly continuous semigroup and a control operator to a closed invariant
  subspace.

## Main results

* `IsLinearlyPartiallyExactlyControllable.isApproximatelyControllable`:
  linear exact controllability implies approximate controllability on `[0, T]`.
* `isApproximatelyControllable_iff_denseRange_linearReachMap`,
  `isApproximatelyControllable_iff_ker_adjoint_linearReachMap`,
  `adjoint_linearReachMap_id_eq_zero_iff`,
  `isApproximatelyControllable_iff_observability`,
  `isApproximatelyControllable_iff_observability_ker_adjoint`:
  Hilbert-space reachability-density and observability-duality equivalences.
* `isClosed_unobservableSubspace`, `unobservableSubspace_le_ker_adjoint`,
  `range_le_orthogonal_unobservableSubspace`,
  `closure_range_le_orthogonal_unobservableSubspace`,
  `hilbertAdjoint_realOperator_mem_unobservableSubspace`,
  `realOperator_mem_orthogonal_unobservableSubspace`,
  `realOperator_mem_unobservableSubspace`,
  `hilbertAdjoint_realOperator_mem_orthogonal_unobservableSubspace`,
  `comp_adjoint_mem_unobservableSubspace`,
  `comp_adjoint_mem_orthogonal_unobservableSubspace`:
  closedness, range inclusions, and invariance of `unobservableSubspace` and its orthogonal
  complement under `S†`, `S`, and `B ∘L B†`.
* `restrictSemigroup_realOperator_apply`, `adjoint_restrictSemigroup`,
  `adjoint_restrictSemigroup_of_isSelfAdjoint`, `adjoint_restrictControlOp`:
  real-time evaluation and Hilbert-space adjoints of restricted semigroups and control operators.
* `isApproximatelyControllable_orthogonal_unobservableSubspace`:
  approximate controllability of the restricted system on `(unobservableSubspace S B)ᗮ`.
* `exists_isApproximatelyControllable_prod`,
  `exists_not_isApproximatelyControllable_prod_and_subspace`:
  concrete positive and negative/subspace witnesses on `WithLp 2 (ℝ × ℝ)`.

All public declarations live in namespace
`PaperLib.Optimization.Control.ApproximateControllability`.

## References

* M. Tucsnak and G. Weiss, *Observation and Control for Operator Semigroups*, Birkhäuser, 2009.
  doi:10.1007/978-3-7643-8994-9.
* R. F. Curtain and H. Zwart, *An Introduction to Infinite-Dimensional Linear Systems Theory*,
  Springer, 1995. doi:10.1007/978-1-4612-4224-6.
* J.-L. Lions, *Exact Controllability, Stabilization and Perturbations for Distributed Systems*,
  SIAM Review 30(1) (1988), 1–68. doi:10.1137/1030001.
* H. O. Fattorini, *Boundary Control Systems*, SIAM Journal on Control 6(3) (1968), 349–385.
  doi:10.1137/0306025.
* R. Triggiani, *Controllability and Observability in Banach Space with Bounded Operators*,
  SIAM Journal on Control 13(2) (1975), 462–491. doi:10.1137/0313028.

## Tags

approximate controllability, observability duality, unobservable subspace, operator semigroup,
Hilbert space, invariant subspace
-/

public section

noncomputable section

open ContinuousLinearMap (adjoint)
open Filter MeasureTheory Set PaperLib.SemilinearControl TauCeti.Semigroups
open scoped InnerProductSpace NNReal Topology

namespace PaperLib.Optimization.Control.ApproximateControllability

/-! ### Approximate controllability definition -/

section ApproximateControllability

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A linear evolution system `(S, B)` is **approximately controllable** on `[0, T]` if every
initial state `z₀` can be steered arbitrarily close to every target state `z₁` at time `T` using
some control `u ∈ L²(0, T; U)`. -/
def IsApproximatelyControllable (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (T : ℝ) : Prop :=
  ∀ (z₀ z₁ : X) {ε : ℝ}, 0 < ε →
    ∃ u : ℝ → U, MemLp u 2 (MeasureTheory.volume.restrict (Set.Ioc 0 T)) ∧
      ‖linearMildSolution S B z₀ u T - z₁‖ ≤ ε

/-- Equational unfolding of `IsApproximatelyControllable`. -/
theorem isApproximatelyControllable_def (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (T : ℝ) :
    IsApproximatelyControllable S B T =
      (∀ (z₀ z₁ : X) {ε : ℝ}, 0 < ε →
        ∃ u : ℝ → U, MemLp u 2 (MeasureTheory.volume.restrict (Set.Ioc 0 T)) ∧
          ‖linearMildSolution S B z₀ u T - z₁‖ ≤ ε) := by rfl

/-- Logical characterization of `IsApproximatelyControllable`. -/
@[grind =]
theorem isApproximatelyControllable_iff {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {T : ℝ} :
    IsApproximatelyControllable S B T ↔
      ∀ (z₀ z₁ : X) {ε : ℝ}, 0 < ε →
        ∃ u : ℝ → U, MemLp u 2 (MeasureTheory.volume.restrict (Set.Ioc 0 T)) ∧
          ‖linearMildSolution S B z₀ u T - z₁‖ ≤ ε := Iff.rfl

/-- Linear exact controllability (`id`-partial linear controllability) implies approximate
controllability on `[0, T]`. -/
theorem IsLinearlyPartiallyExactlyControllable.isApproximatelyControllable
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {T : ℝ}
    (h : IsLinearlyPartiallyExactlyControllable S B (ContinuousLinearMap.id ℝ X) T) :
    IsApproximatelyControllable S B T := fun z₀ z₁ {_} hε ↦ by
  obtain ⟨u, hu, hu_eq⟩ := isLinearlyPartiallyExactlyControllable_iff.mp h z₀ z₁
  refine ⟨u, hu, ?_⟩
  simp only [ContinuousLinearMap.id_apply] at hu_eq
  rw [hu_eq, sub_self, norm_zero]
  exact hε.le

end ApproximateControllability

/-! ### Reachability-density and observability-duality characterizations -/

section ObservabilityDuality

section DenseRangeCharacterization

variable {H U : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- For `0 ≤ T`, `(S, B)` is approximately controllable on `[0, T]` iff the linear reachability map
`linearReachMap S B (ContinuousLinearMap.id ℝ H) T` has dense range in `H`. -/
theorem isApproximatelyControllable_iff_denseRange_linearReachMap
    {S : StronglyContinuousSemigroup H} {B : U →L[ℝ] H} {T : ℝ} (hT : 0 ≤ T) :
    IsApproximatelyControllable S B T ↔
      DenseRange (linearReachMap S B (ContinuousLinearMap.id ℝ H) T) := by
  let Φ := linearReachMap S B (ContinuousLinearMap.id ℝ H) T
  constructor
  · intro hctrl
    refine Metric.denseRange_iff.mpr fun z ε hε ↦ ?_
    obtain ⟨u, hu, hnorm⟩ := hctrl 0 z (half_pos hε)
    have hphi : Φ (hu.toLp u) = linearMildSolution S B 0 u T := by
      have hdec := map_linearMildSolution_eq_add_linearReachMap
        S B (ContinuousLinearMap.id ℝ H) hT 0 hu
      simpa only [ContinuousLinearMap.id_apply, map_zero, zero_add] using hdec.symm
    refine ⟨hu.toLp u, ?_⟩
    rw [dist_eq_norm, norm_sub_rev, hphi]
    exact lt_of_le_of_lt hnorm (half_lt_self hε)
  · intro hdense z₀ z₁ ε hε
    obtain ⟨u, hu⟩ := Metric.denseRange_iff.mp hdense (z₁ - S.realOperator T z₀) ε hε
    refine ⟨⇑u, Lp.memLp u, ?_⟩
    have hdec := map_linearMildSolution_eq_add_linearReachMap
      S B (ContinuousLinearMap.id ℝ H) hT z₀ (Lp.memLp u)
    have hdiff : S.realOperator T z₀ + Φ u - z₁ = Φ u - (z₁ - S.realOperator T z₀) := by abel
    simp only [ContinuousLinearMap.id_apply, Lp.toLp_coeFn] at hdec
    rw [hdec, hdiff]
    rw [dist_eq_norm, norm_sub_rev] at hu
    exact hu.le

end DenseRangeCharacterization

section HilbertDuality

variable {H U : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- For `0 ≤ T`, `(S, B)` is approximately controllable on `[0, T]` iff the adjoint of
`linearReachMap S B (ContinuousLinearMap.id ℝ H) T` has trivial kernel. -/
theorem isApproximatelyControllable_iff_ker_adjoint_linearReachMap
    {S : StronglyContinuousSemigroup H} {B : U →L[ℝ] H} {T : ℝ} (hT : 0 ≤ T) :
    IsApproximatelyControllable S B T ↔
      LinearMap.ker (adjoint (linearReachMap S B (ContinuousLinearMap.id ℝ H) T) :
        H →ₗ[ℝ] Lp U 2 (volume.restrict (Ioc 0 T))) = ⊥ := by
  let Φ := linearReachMap S B (ContinuousLinearMap.id ℝ H) T
  rw [isApproximatelyControllable_iff_denseRange_linearReachMap hT]
  change Dense (Set.range Φ) ↔
    LinearMap.ker (adjoint Φ : H →ₗ[ℝ] Lp U 2 (volume.restrict (Ioc 0 T))) = ⊥
  rw [← ContinuousLinearMap.coe_coe Φ, ← LinearMap.coe_range,
    Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Φ.orthogonal_range]

/-- For `0 < T`, a vector `y : H` lies in the kernel of the adjoint reachability map iff
`B† (S†.realOperator t y) = 0` for all `t ∈ [0, T]`. -/
theorem adjoint_linearReachMap_id_eq_zero_iff {S : StronglyContinuousSemigroup H}
    {B : U →L[ℝ] H} {T : ℝ} (hT : 0 < T) {y : H} :
    adjoint (linearReachMap S B (ContinuousLinearMap.id ℝ H) T) y = 0 ↔
      ∀ t ∈ Icc 0 T, adjoint B (S.hilbertAdjoint.realOperator t y) = 0 := by
  let g : ℝ → ℝ := fun s ↦ ‖adjoint B (S.hilbertAdjoint.realOperator s y)‖ ^ 2
  have hg_cont : Continuous g :=
    (((adjoint B).continuous.comp (S.hilbertAdjoint.continuous_realOperator_apply y)).norm).pow 2
  have hnorm_sq :
      ‖adjoint (linearReachMap S B (ContinuousLinearMap.id ℝ H) T) y‖ ^ 2 =
        ∫ s in (0 : ℝ)..T, g s := by
    rw [norm_adjoint_linearReachMap_sq, inner_partialGramian_self _ _ _ hT.le]
    simp [ContinuousLinearMap.adjoint_id, g]
  constructor
  · intro hy
    rw [hy, norm_zero, sq, mul_zero] at hnorm_sq
    intro t ht
    by_contra hne
    have hpos : 0 < g t := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hint_pos : 0 < ∫ s in (0 : ℝ)..T, g s :=
      intervalIntegral.integral_pos hT hg_cont.continuousOn (fun _ _ ↦ sq_nonneg _) ⟨t, ht, hpos⟩
    linarith
  · intro hobs
    have hint_zero : ∫ s in (0 : ℝ)..T, g s = 0 := by
      rw [intervalIntegral.integral_of_le hT.le]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        simp only [g, hobs s (Ioc_subset_Icc_self hs), norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
    rw [hint_zero, sq_eq_zero_iff, norm_eq_zero] at hnorm_sq
    exact hnorm_sq

/-- **Observability Duality for Approximate Controllability.** For `0 < T`, `(S, B)` is
approximately controllable on `[0, T]` iff `B† (S†.realOperator t y) = 0` for all `t ∈ [0, T]`
implies `y = 0`. -/
theorem isApproximatelyControllable_iff_observability
    {S : StronglyContinuousSemigroup H} {B : U →L[ℝ] H} {T : ℝ} (hT : 0 < T) :
    IsApproximatelyControllable S B T ↔
      ∀ y : H, (∀ t ∈ Icc 0 T, adjoint B (S.hilbertAdjoint.realOperator t y) = 0) → y = 0 := by
  rw [isApproximatelyControllable_iff_ker_adjoint_linearReachMap hT.le, Submodule.eq_bot_iff]
  refine forall_congr' fun y ↦ ?_
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, adjoint_linearReachMap_id_eq_zero_iff hT]

/-- **Kernel-Restricted Observability Duality.** For `0 < T`, approximate controllability of
`(S, B)` on `[0, T]` is equivalent to observability restricted to
`y ∈ LinearMap.ker (adjoint B)`. -/
theorem isApproximatelyControllable_iff_observability_ker_adjoint
    {S : StronglyContinuousSemigroup H} {B : U →L[ℝ] H} {T : ℝ} (hT : 0 < T) :
    IsApproximatelyControllable S B T ↔
      ∀ y ∈ LinearMap.ker (adjoint B : H →ₗ[ℝ] U),
        (∀ t ∈ Icc 0 T, adjoint B (S.hilbertAdjoint.realOperator t y) = 0) → y = 0 := by
  rw [isApproximatelyControllable_iff_observability hT]
  refine ⟨fun h y _ hy ↦ h y hy, fun h y hy ↦ h y ?_ hy⟩
  have hy0 := hy 0 ⟨le_rfl, hT.le⟩
  rwa [StronglyContinuousSemigroup.realOperator_zero, ContinuousLinearMap.id_apply] at hy0

end HilbertDuality

end ObservabilityDuality

/-! ### Invariant-subspace restrictions of semigroups and control operators -/

section Restriction

section NormedRestriction

variable {H U : Type*}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Restriction of a strongly continuous semigroup `S` on `H` to a closed `S`-invariant submodule
`V : Submodule ℝ H`. -/
def restrictSemigroup {S : StronglyContinuousSemigroup H} {V : Submodule ℝ H}
    (hV_closed : IsClosed (V : Set H)) (hV_inv : ∀ t : ℝ≥0, ∀ y ∈ V, S t y ∈ V) :
    StronglyContinuousSemigroup V where
  toFun t := (S t).restrict (hV_inv t)
  map_zero' := by ext v; simp
  map_add' s t := by ext v; simp
  continuousAt_zero' v :=
    (V.isClosedEmbedding_subtypeL hV_closed).isInducing.continuousAt_iff.mpr
      (S.continuousAt_zero (v : H))

/-- Function-level unfolding of `restrictSemigroup`. -/
theorem restrictSemigroup_def {S : StronglyContinuousSemigroup H} {V : Submodule ℝ H}
    (hV_closed : IsClosed (V : Set H)) (hV_inv : ∀ t : ℝ≥0, ∀ y ∈ V, S t y ∈ V) :
    ⇑(restrictSemigroup hV_closed hV_inv) = fun t ↦ (S t).restrict (hV_inv t) := by rfl

/-- Operator of `restrictSemigroup` at nonnegative time `t`. -/
theorem restrictSemigroup_apply {S : StronglyContinuousSemigroup H} {V : Submodule ℝ H}
    (hV_closed : IsClosed (V : Set H)) (hV_inv : ∀ t : ℝ≥0, ∀ y ∈ V, S t y ∈ V) (t : ℝ≥0) :
    restrictSemigroup hV_closed hV_inv t = (S t).restrict (hV_inv t) := by rfl

/-- Coercing the restricted semigroup action back into `H` recovers `S t`. -/
@[simp, grind =]
theorem coe_restrictSemigroup_apply {S : StronglyContinuousSemigroup H} {V : Submodule ℝ H}
    (hV_closed : IsClosed (V : Set H)) (hV_inv : ∀ t : ℝ≥0, ∀ y ∈ V, S t y ∈ V)
    (t : ℝ≥0) (v : V) :
    ((restrictSemigroup hV_closed hV_inv t v : V) : H) = S t v := by rfl

/-- Real-time evaluation of `restrictSemigroup` coerced back into `H`. -/
@[simp, grind =]
theorem restrictSemigroup_realOperator_apply {S : StronglyContinuousSemigroup H}
    {V : Submodule ℝ H} (hV_closed : IsClosed (V : Set H))
    (hV_inv : ∀ t : ℝ≥0, ∀ y ∈ V, S t y ∈ V) (t : ℝ) (v : V) :
    (((restrictSemigroup hV_closed hV_inv).realOperator t v : V) : H) = S.realOperator t v := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.realOperator_def,
    coe_restrictSemigroup_apply]

/-- Restriction of the control operator `B : U →L[ℝ] H` into a submodule `V` containing
`LinearMap.range B`. -/
def restrictControlOp {B : U →L[ℝ] H} {V : Submodule ℝ H}
    (hB : LinearMap.range (B : U →ₗ[ℝ] H) ≤ V) :
    U →L[ℝ] V :=
  B.codRestrict V fun u ↦ hB (LinearMap.mem_range_self (B : U →ₗ[ℝ] H) u)

/-- Equational unfolding of `restrictControlOp`. -/
theorem restrictControlOp_def {B : U →L[ℝ] H} {V : Submodule ℝ H}
    (hB : LinearMap.range (B : U →ₗ[ℝ] H) ≤ V) :
    restrictControlOp hB =
      B.codRestrict V fun u ↦ hB (LinearMap.mem_range_self (B : U →ₗ[ℝ] H) u) := by rfl

/-- Coercing `restrictControlOp` back into `H` recovers `B`. -/
@[simp, grind =]
theorem coe_restrictControlOp_apply {B : U →L[ℝ] H} {V : Submodule ℝ H}
    (hB : LinearMap.range (B : U →ₗ[ℝ] H) ≤ V) (u : U) :
    ((restrictControlOp hB u : V) : H) = B u := by rfl

end NormedRestriction

section HilbertRestriction

variable {H U : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- If a closed subspace `V` is invariant under both `S` and `S.hilbertAdjoint`, then the adjoint
semigroup of `restrictSemigroup` is the restriction of `S.hilbertAdjoint`. -/
theorem adjoint_restrictSemigroup {S : StronglyContinuousSemigroup H} {V : Submodule ℝ H}
    [CompleteSpace V] (hV_closed : IsClosed (V : Set H))
    (hV_inv : ∀ t : ℝ≥0, ∀ y ∈ V, S t y ∈ V)
    (hV_adj : ∀ t : ℝ≥0, ∀ y ∈ V, S.hilbertAdjoint t y ∈ V) :
    (restrictSemigroup hV_closed hV_inv).hilbertAdjoint =
      restrictSemigroup hV_closed hV_adj := by
  ext t v
  rw [StronglyContinuousSemigroup.hilbertAdjoint_apply, restrictSemigroup_apply,
    restrictSemigroup_apply]
  have hV_adj' : ∀ y ∈ V, adjoint (S t) y ∈ V := fun y hy ↦ by
    simpa only [StronglyContinuousSemigroup.hilbertAdjoint_apply] using hV_adj t y hy
  rw [ContinuousLinearMap.adjoint_restrict (hV_inv t) hV_adj']
  simp [ContinuousLinearMap.coe_restrict_apply, StronglyContinuousSemigroup.hilbertAdjoint_apply]

/-- If `S t` is self-adjoint for all `t : ℝ≥0`, then `restrictSemigroup` on any closed invariant
subspace is self-adjoint. -/
theorem adjoint_restrictSemigroup_of_isSelfAdjoint {S : StronglyContinuousSemigroup H}
    {V : Submodule ℝ H} [CompleteSpace V] (hV_closed : IsClosed (V : Set H))
    (hV_inv : ∀ t : ℝ≥0, ∀ y ∈ V, S t y ∈ V) (hS : ∀ t : ℝ≥0, IsSelfAdjoint (S t)) :
    (restrictSemigroup hV_closed hV_inv).hilbertAdjoint =
      restrictSemigroup hV_closed hV_inv := by
  have hV_adj : ∀ t : ℝ≥0, ∀ y ∈ V, S.hilbertAdjoint t y ∈ V := fun t y hy ↦ by
    rw [StronglyContinuousSemigroup.hilbertAdjoint_apply, (hS t).adjoint_eq]
    exact hV_inv t y hy
  rw [adjoint_restrictSemigroup hV_closed hV_inv hV_adj]
  ext t v
  simp [StronglyContinuousSemigroup.hilbertAdjoint_apply, (hS t).adjoint_eq]

/-- The Hilbert-space adjoint of `restrictControlOp hB` agrees with `adjoint B` on `V`. -/
@[simp, grind =]
theorem adjoint_restrictControlOp {B : U →L[ℝ] H} {V : Submodule ℝ H} [CompleteSpace V]
    (hB : LinearMap.range (B : U →ₗ[ℝ] H) ≤ V) (v : V) :
    adjoint (restrictControlOp hB) v = adjoint B v := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    Submodule.coe_inner, coe_restrictControlOp_apply]

end HilbertRestriction

end Restriction

/-! ### Unobservable subspaces and approximate controllability on the orthogonal complement -/

section UnobservableSubspace

variable {H U : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- The **unobservable subspace** of `(S, B)` over all nonnegative times:
`{y : H | ∀ t ≥ 0, B† (S†.realOperator t y) = 0}`. -/
def unobservableSubspace (S : StronglyContinuousSemigroup H) (B : U →L[ℝ] H) :
    Submodule ℝ H where
  carrier := {y : H | ∀ t : ℝ, 0 ≤ t → adjoint B (S.hilbertAdjoint.realOperator t y) = 0}
  zero_mem' := fun _ _ ↦ by simp
  add_mem' := fun hx hy t ht ↦ by simp only [map_add, hx t ht, hy t ht, add_zero]
  smul_mem' := fun _ _ hx t ht ↦ by simp only [map_smul, hx t ht, smul_zero]

/-- Membership characterization for `unobservableSubspace`. -/
@[grind =]
theorem mem_unobservableSubspace_iff {S : StronglyContinuousSemigroup H} {B : U →L[ℝ] H}
    {y : H} :
    y ∈ unobservableSubspace S B ↔
      ∀ t : ℝ, 0 ≤ t → adjoint B (S.hilbertAdjoint.realOperator t y) = 0 := Iff.rfl

/-- `unobservableSubspace S B` is a closed subspace of `H`. -/
theorem isClosed_unobservableSubspace (S : StronglyContinuousSemigroup H) (B : U →L[ℝ] H) :
    IsClosed (unobservableSubspace S B : Set H) := by
  have hset : (unobservableSubspace S B : Set H) =
      ⋂ t : {t : ℝ // 0 ≤ t}, (adjoint B ∘L S.hilbertAdjoint.realOperator t.1) ⁻¹' {0} := by
    ext y
    simp [Set.mem_iInter, mem_unobservableSubspace_iff]
  rw [hset]
  exact isClosed_iInter fun t ↦
    isClosed_singleton.preimage (adjoint B ∘L S.hilbertAdjoint.realOperator t.1).continuous

/-- Every element of `unobservableSubspace S B` lies in `LinearMap.ker (adjoint B)`. -/
theorem unobservableSubspace_le_ker_adjoint (S : StronglyContinuousSemigroup H)
    (B : U →L[ℝ] H) :
    unobservableSubspace S B ≤ LinearMap.ker (adjoint B : H →ₗ[ℝ] U) := fun y hy ↦ by
  have hy0 := hy 0 le_rfl
  rwa [StronglyContinuousSemigroup.realOperator_zero, ContinuousLinearMap.id_apply] at hy0

/-- `LinearMap.range B` is contained in the orthogonal complement `(unobservableSubspace S B)ᗮ`. -/
theorem range_le_orthogonal_unobservableSubspace (S : StronglyContinuousSemigroup H)
    (B : U →L[ℝ] H) :
    LinearMap.range (B : U →ₗ[ℝ] H) ≤ (unobservableSubspace S B)ᗮ := by
  rintro _ ⟨u, rfl⟩ y hy
  have hker : adjoint B y = 0 := unobservableSubspace_le_ker_adjoint S B hy
  change ⟪y, B u⟫_ℝ = 0
  rw [← ContinuousLinearMap.adjoint_inner_left, hker, inner_zero_left]

/-- The closure of `LinearMap.range B` is contained in `(unobservableSubspace S B)ᗮ`. -/
theorem closure_range_le_orthogonal_unobservableSubspace (S : StronglyContinuousSemigroup H)
    (B : U →L[ℝ] H) :
    (LinearMap.range (B : U →ₗ[ℝ] H)).topologicalClosure ≤ (unobservableSubspace S B)ᗮ :=
  (LinearMap.range (B : U →ₗ[ℝ] H)).topologicalClosure_minimal
    (range_le_orthogonal_unobservableSubspace S B) (Submodule.isClosed_orthogonal _)

/-- `unobservableSubspace S B` is invariant under `S.hilbertAdjoint.realOperator s` for every
`s : ℝ`. -/
theorem hilbertAdjoint_realOperator_mem_unobservableSubspace
    (S : StronglyContinuousSemigroup H) (B : U →L[ℝ] H) (s : ℝ) {y : H}
    (hy : y ∈ unobservableSubspace S B) :
    S.hilbertAdjoint.realOperator s y ∈ unobservableSubspace S B := fun t ht ↦ by
  rcases le_total s 0 with hs | hs
  · rw [S.hilbertAdjoint.realOperator_of_nonpos_apply hs, hy t ht]
  · rw [← S.hilbertAdjoint.realOperator_add_apply t s ht hs]
    exact hy (t + s) (add_nonneg ht hs)

/-- `(unobservableSubspace S B)ᗮ` is invariant under `S.realOperator s` for every `s : ℝ`. -/
theorem realOperator_mem_orthogonal_unobservableSubspace
    (S : StronglyContinuousSemigroup H) (B : U →L[ℝ] H) (s : ℝ) {x : H}
    (hx : x ∈ (unobservableSubspace S B)ᗮ) :
    S.realOperator s x ∈ (unobservableSubspace S B)ᗮ := fun y hy ↦ by
  rw [← ContinuousLinearMap.adjoint_inner_left (S.realOperator s),
    ← S.hilbertAdjoint_realOperator s]
  exact hx _ (hilbertAdjoint_realOperator_mem_unobservableSubspace S B s hy)

/-- When `S t` is self-adjoint for every `t : ℝ≥0`, `unobservableSubspace S B` is invariant under
`S.realOperator s` for every `s : ℝ`. -/
theorem realOperator_mem_unobservableSubspace
    (S : StronglyContinuousSemigroup H) (B : U →L[ℝ] H)
    (hS : ∀ t : ℝ≥0, IsSelfAdjoint (S t)) (s : ℝ) {y : H}
    (hy : y ∈ unobservableSubspace S B) :
    S.realOperator s y ∈ unobservableSubspace S B := by
  have heq : S.realOperator s = S.hilbertAdjoint.realOperator s := by
    rw [S.hilbertAdjoint_realOperator s, StronglyContinuousSemigroup.realOperator_def,
      (hS s.toNNReal).adjoint_eq, ← StronglyContinuousSemigroup.realOperator_def]
  rw [heq]
  exact hilbertAdjoint_realOperator_mem_unobservableSubspace S B s hy

/-- When `S t` is self-adjoint for every `t : ℝ≥0`, `(unobservableSubspace S B)ᗮ` is invariant
under `S.hilbertAdjoint.realOperator s` for every `s : ℝ`. -/
theorem hilbertAdjoint_realOperator_mem_orthogonal_unobservableSubspace
    (S : StronglyContinuousSemigroup H) (B : U →L[ℝ] H)
    (hS : ∀ t : ℝ≥0, IsSelfAdjoint (S t)) (s : ℝ) {x : H}
    (hx : x ∈ (unobservableSubspace S B)ᗮ) :
    S.hilbertAdjoint.realOperator s x ∈ (unobservableSubspace S B)ᗮ := by
  rw [S.hilbertAdjoint_realOperator s, StronglyContinuousSemigroup.realOperator_def,
    (hS s.toNNReal).adjoint_eq, ← StronglyContinuousSemigroup.realOperator_def]
  exact realOperator_mem_orthogonal_unobservableSubspace S B s hx

/-- `unobservableSubspace S B` is invariant under `B ∘L adjoint B` (in fact annihilated by it). -/
theorem comp_adjoint_mem_unobservableSubspace (S : StronglyContinuousSemigroup H)
    (B : U →L[ℝ] H) {y : H} (hy : y ∈ unobservableSubspace S B) :
    B (adjoint B y) ∈ unobservableSubspace S B := by
  have hker : adjoint B y = 0 := unobservableSubspace_le_ker_adjoint S B hy
  rw [hker, map_zero]
  exact (unobservableSubspace S B).zero_mem

/-- `(unobservableSubspace S B)ᗮ` contains `B (adjoint B x)` for every `x : H` (and hence is
invariant under `B ∘L adjoint B`). -/
theorem comp_adjoint_mem_orthogonal_unobservableSubspace (S : StronglyContinuousSemigroup H)
    (B : U →L[ℝ] H) (x : H) :
    B (adjoint B x) ∈ (unobservableSubspace S B)ᗮ :=
  range_le_orthogonal_unobservableSubspace S B
    (LinearMap.mem_range_self (B : U →ₗ[ℝ] H) (adjoint B x))

/-- The **finite-horizon unobservable subspace** of `(S, B)` on `[0, T]`:
`{y : H | ∀ t ∈ Set.Icc 0 T, B† (S†.realOperator t y) = 0}`. -/
def unobservableSubspaceOn (S : StronglyContinuousSemigroup H) (B : U →L[ℝ] H) (T : ℝ) :
    Submodule ℝ H where
  carrier := {y : H | ∀ t ∈ Icc 0 T, adjoint B (S.hilbertAdjoint.realOperator t y) = 0}
  zero_mem' := fun _ _ ↦ by simp
  add_mem' := fun hx hy t ht ↦ by simp only [map_add, hx t ht, hy t ht, add_zero]
  smul_mem' := fun _ _ hx t ht ↦ by simp only [map_smul, hx t ht, smul_zero]

/-- Membership characterization for `unobservableSubspaceOn`. -/
@[grind =]
theorem mem_unobservableSubspaceOn_iff {S : StronglyContinuousSemigroup H} {B : U →L[ℝ] H}
    {T : ℝ} {y : H} :
    y ∈ unobservableSubspaceOn S B T ↔
      ∀ t ∈ Icc 0 T, adjoint B (S.hilbertAdjoint.realOperator t y) = 0 := Iff.rfl

/-- **Approximate Controllability on the Orthogonal Complement of the Unobservable Subspace.**
Whenever `0 < T` and every vector unobservable on `[0, T]` is globally unobservable
(`unobservableSubspaceOn S B T ≤ unobservableSubspace S B`), the restricted system on
`(unobservableSubspace S B)ᗮ` is approximately controllable on `[0, T]`. -/
theorem isApproximatelyControllable_orthogonal_unobservableSubspace
    {S : StronglyContinuousSemigroup H} {B : U →L[ℝ] H} {T : ℝ} (hT : 0 < T)
    (hobs : unobservableSubspaceOn S B T ≤ unobservableSubspace S B) :
    IsApproximatelyControllable
      (restrictSemigroup (Submodule.isClosed_orthogonal (unobservableSubspace S B))
        (fun t _ hx ↦ S.realOperator_coe t ▸
          realOperator_mem_orthogonal_unobservableSubspace S B t hx))
      (restrictControlOp (range_le_orthogonal_unobservableSubspace S B)) T := by
  let S_V := restrictSemigroup (Submodule.isClosed_orthogonal (unobservableSubspace S B))
    (fun t _ hx ↦ S.realOperator_coe t ▸
      realOperator_mem_orthogonal_unobservableSubspace S B t hx)
  let B_V := restrictControlOp (range_le_orthogonal_unobservableSubspace S B)
  rw [isApproximatelyControllable_iff_observability hT]
  intro v hv
  have hv_obs : (v : H) ∈ unobservableSubspaceOn S B T := by
    intro t ht
    refine ext_inner_right ℝ fun u ↦ ?_
    calc ⟪adjoint B (S.hilbertAdjoint.realOperator t (v : H)), u⟫_ℝ
        = ⟪S.hilbertAdjoint.realOperator t (v : H), B u⟫_ℝ :=
          ContinuousLinearMap.adjoint_inner_left _ _ _
      _ = ⟪(v : H), S.realOperator t (B u)⟫_ℝ := by
          rw [S.hilbertAdjoint_realOperator t, ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪v, S_V.realOperator t (B_V u)⟫_ℝ := by
          rw [Submodule.coe_inner, restrictSemigroup_realOperator_apply,
            coe_restrictControlOp_apply]
      _ = ⟪S_V.hilbertAdjoint.realOperator t v, B_V u⟫_ℝ := by
          rw [S_V.hilbertAdjoint_realOperator t, ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪adjoint B_V (S_V.hilbertAdjoint.realOperator t v), u⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪(0 : U), u⟫_ℝ := by rw [hv t ht]
  have hv_mem : (v : H) ∈ unobservableSubspace S B := hobs hv_obs
  have hv_zero : (v : H) = 0 :=
    inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hv_mem v.2)
  exact Subtype.ext hv_zero

end UnobservableSubspace

/-! ### Concrete finite-dimensional product-space witnesses -/

section Witnesses

private lemma adjoint_withLp_diag_apply (y : WithLp 2 (ℝ × ℝ)) :
    adjoint (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm :
        ℝ × ℝ →L[ℝ] WithLp 2 (ℝ × ℝ)).comp
        ((ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) y =
      (WithLp.ofLp y).1 + (WithLp.ofLp y).2 := by
  let B : ℝ →L[ℝ] WithLp 2 (ℝ × ℝ) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm :
      ℝ × ℝ →L[ℝ] WithLp 2 (ℝ × ℝ)).comp
      ((ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ))
  have h1 := ContinuousLinearMap.adjoint_inner_right B (1 : ℝ) y
  simp only [RCLike.inner_apply, conj_trivial, mul_one] at h1
  rw [h1, WithLp.prod_inner_apply]
  change (WithLp.ofLp y).1 * 1 + (WithLp.ofLp y).2 * 1 = (WithLp.ofLp y).1 + (WithLp.ofLp y).2
  ring

private lemma adjoint_withLp_inl_apply (y : WithLp 2 (ℝ × ℝ)) :
    adjoint (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm :
        ℝ × ℝ →L[ℝ] WithLp 2 (ℝ × ℝ)).comp
        (ContinuousLinearMap.inl ℝ ℝ ℝ)) y = (WithLp.ofLp y).1 := by
  let B : ℝ →L[ℝ] WithLp 2 (ℝ × ℝ) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm :
      ℝ × ℝ →L[ℝ] WithLp 2 (ℝ × ℝ)).comp
      (ContinuousLinearMap.inl ℝ ℝ ℝ)
  have h1 := ContinuousLinearMap.adjoint_inner_right B (1 : ℝ) y
  simp only [RCLike.inner_apply, conj_trivial, mul_one] at h1
  rw [h1, WithLp.prod_inner_apply]
  change (WithLp.ofLp y).1 * 1 + (WithLp.ofLp y).2 * 0 = (WithLp.ofLp y).1
  ring

private lemma id_real_hilbertAdjoint :
    (StronglyContinuousSemigroup.id ℝ).hilbertAdjoint = StronglyContinuousSemigroup.id ℝ := by
  ext t
  rw [StronglyContinuousSemigroup.hilbertAdjoint_apply, StronglyContinuousSemigroup.id_apply,
    ContinuousLinearMap.adjoint_id]

/-- Positive witness on `WithLp 2 (ℝ × ℝ)`: with `S(t)(x₁, x₂) = (x₁, exp(-t) x₂)` and scalar
input `B u = (u, u)`, the control operator `B` is not surjective, yet `(S, B)` is approximately
controllable on `[0, 1]`. -/
theorem exists_isApproximatelyControllable_prod :
    ∃ (S : StronglyContinuousSemigroup (WithLp 2 (ℝ × ℝ)))
      (B : ℝ →L[ℝ] WithLp 2 (ℝ × ℝ)),
      IsApproximatelyControllable S B 1 ∧ ¬ Function.Surjective B := by
  let S₁ := StronglyContinuousSemigroup.id ℝ
  let S₂ := (StronglyContinuousSemigroup.id ℝ).expShift 1
  let S := S₁.prodL2 S₂
  let B : ℝ →L[ℝ] WithLp 2 (ℝ × ℝ) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm :
      ℝ × ℝ →L[ℝ] WithLp 2 (ℝ × ℝ)).comp
      ((ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ))
  have hS_adj : S.hilbertAdjoint = S := by
    rw [StronglyContinuousSemigroup.prodL2_hilbertAdjoint,
      StronglyContinuousSemigroup.hilbertAdjoint_expShift, id_real_hilbertAdjoint]
  have hctrl : IsApproximatelyControllable S B 1 := by
    rw [isApproximatelyControllable_iff_observability zero_lt_one]
    intro y hy
    have hy0 := hy 0 ⟨le_rfl, zero_le_one⟩
    have hy1 := hy 1 ⟨zero_le_one, le_rfl⟩
    rw [hS_adj, S.realOperator_zero, ContinuousLinearMap.id_apply, adjoint_withLp_diag_apply]
      at hy0
    rw [hS_adj] at hy1
    have hS1_fst : (S.realOperator 1 y).fst = (WithLp.ofLp y).1 := by
      rw [StronglyContinuousSemigroup.prodL2_realOperator_fst,
        StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply]
      rfl
    have hS1_snd : (S.realOperator 1 y).snd = Real.exp (-1) * (WithLp.ofLp y).2 := by
      rw [StronglyContinuousSemigroup.prodL2_realOperator_snd,
        StronglyContinuousSemigroup.expShift_realOperator_apply_of_nonneg _ _ _ zero_le_one,
        StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply]
      simp [smul_eq_mul]
    rw [adjoint_withLp_diag_apply] at hy1
    change (S.realOperator 1 y).fst + (S.realOperator 1 y).snd = 0 at hy1
    rw [hS1_fst, hS1_snd] at hy1
    have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h2 : (WithLp.ofLp y).2 = 0 := by
      have hmul : (1 - Real.exp (-1)) * (WithLp.ofLp y).2 = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hexp.ne')
    have h1 : (WithLp.ofLp y).1 = 0 := by linarith
    exact WithLp.ofLp_injective 2 (Prod.ext h1 h2)
  have hnsurj : ¬ Function.Surjective B := fun hsurj ↦ by
    obtain ⟨u, hu⟩ := hsurj (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))
    have hfst := congrArg (fun p : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp p).1) hu
    have hsnd := congrArg (fun p : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp p).2) hu
    change u = 0 at hfst
    change u = 1 at hsnd
    exact zero_ne_one (hfst.symm.trans hsnd)
  exact ⟨S, B, hctrl, hnsurj⟩

/-- Negative and subspace-controllability witness on `WithLp 2 (ℝ × ℝ)`: with
`S(t)(x₁, x₂) = (x₁, exp(-t) x₂)` and `B u = (u, 0)`, `(S, B)` is not approximately controllable on
`[0, 1]`, both `unobservableSubspace S B` and its orthogonal complement are nontrivial, and the
restricted system on `(unobservableSubspace S B)ᗮ` is approximately controllable on `[0, 1]`. -/
theorem exists_not_isApproximatelyControllable_prod_and_subspace :
    ∃ (S : StronglyContinuousSemigroup (WithLp 2 (ℝ × ℝ)))
      (B : ℝ →L[ℝ] WithLp 2 (ℝ × ℝ)),
      ¬ IsApproximatelyControllable S B 1 ∧
        unobservableSubspace S B ≠ ⊥ ∧
        (unobservableSubspace S B)ᗮ ≠ ⊥ ∧
        IsApproximatelyControllable
          (restrictSemigroup (Submodule.isClosed_orthogonal (unobservableSubspace S B))
            (fun t _ hx ↦ S.realOperator_coe t ▸
              realOperator_mem_orthogonal_unobservableSubspace S B t hx))
          (restrictControlOp (range_le_orthogonal_unobservableSubspace S B)) 1 := by
  let S₁ := StronglyContinuousSemigroup.id ℝ
  let S₂ := (StronglyContinuousSemigroup.id ℝ).expShift 1
  let S := S₁.prodL2 S₂
  let B : ℝ →L[ℝ] WithLp 2 (ℝ × ℝ) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm :
      ℝ × ℝ →L[ℝ] WithLp 2 (ℝ × ℝ)).comp
      (ContinuousLinearMap.inl ℝ ℝ ℝ)
  have hS_adj : S.hilbertAdjoint = S := by
    rw [StronglyContinuousSemigroup.prodL2_hilbertAdjoint,
      StronglyContinuousSemigroup.hilbertAdjoint_expShift, id_real_hilbertAdjoint]
  let e₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))
  let e₂ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))
  have hBadj_S : ∀ t : ℝ, ∀ y : WithLp 2 (ℝ × ℝ),
      adjoint B (S.hilbertAdjoint.realOperator t y) = (WithLp.ofLp y).1 := fun t y ↦ by
    rw [hS_adj, adjoint_withLp_inl_apply]
    change (S.realOperator t y).fst = (WithLp.ofLp y).1
    rw [StronglyContinuousSemigroup.prodL2_realOperator_fst,
      StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply,
      ContinuousLinearMap.id_apply]
    rfl
  have he₂_mem : e₂ ∈ unobservableSubspace S B := fun t _ ↦ by
    rw [hBadj_S]
  have he₂_ne : e₂ ≠ 0 := fun h ↦ by
    have h2 := congrArg (fun p : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp p).2) h
    change (1 : ℝ) = 0 at h2
    exact one_ne_zero h2
  have hM_ne : unobservableSubspace S B ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Submodule.mem_bot] at he₂_mem
    exact he₂_ne he₂_mem
  have hnot_ctrl : ¬ IsApproximatelyControllable S B 1 := by
    rw [isApproximatelyControllable_iff_observability zero_lt_one]
    intro hobs
    exact he₂_ne (hobs e₂ fun t ht ↦ he₂_mem t ht.1)
  have he₁_mem : e₁ ∈ (unobservableSubspace S B)ᗮ := fun y hy ↦ by
    have hy0 := hy 0 le_rfl
    rw [hBadj_S] at hy0
    rw [WithLp.prod_inner_apply, RCLike.inner_apply, RCLike.inner_apply, conj_trivial,
      conj_trivial]
    change (WithLp.ofLp e₁).1 * (WithLp.ofLp y).1 + (WithLp.ofLp e₁).2 * (WithLp.ofLp y).2 = 0
    have he1 : (WithLp.ofLp e₁).1 = 1 := rfl
    have he2 : (WithLp.ofLp e₁).2 = 0 := rfl
    rw [he1, he2, hy0]
    ring
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun p : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp p).1) h
    change (1 : ℝ) = 0 at h1
    exact one_ne_zero h1
  have hV_ne : (unobservableSubspace S B)ᗮ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Submodule.mem_bot] at he₁_mem
    exact he₁_ne he₁_mem
  have hobs_le : unobservableSubspaceOn S B 1 ≤ unobservableSubspace S B := fun y hy t _ ↦ by
    have hy0 := hy 0 ⟨le_rfl, zero_le_one⟩
    rw [hBadj_S] at hy0 ⊢
    exact hy0
  exact ⟨S, B, hnot_ctrl, hM_ne, hV_ne,
    isApproximatelyControllable_orthogonal_unobservableSubspace zero_lt_one hobs_le⟩

end Witnesses

end PaperLib.Optimization.Control.ApproximateControllability

end
