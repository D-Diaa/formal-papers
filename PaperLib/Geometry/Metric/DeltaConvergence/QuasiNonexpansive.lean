module

public import PaperLib.Geometry.Metric.DeltaConvergence.Basic
public import PaperLib.Geometry.Metric.HadamardProximal.Demiclosed
public import PaperLib.Geometry.Metric.JostResolvent

import PaperLib.Geometry.Hyperbolic.Horoconvex

/-!
# Strongly Quasi-Nonexpansive and $\Delta$-Demiclosed Mappings

This module develops quasi-nonexpansive, strongly quasi-nonexpansive, and orbital
$\Delta$-demiclosed mappings on pseudometric, metric, and $\mathrm{CAT}(0)$ / Hadamard spaces on
top of canonical `Metric.DeltaConverges`, `Metric.IsDeltaDemiclosedOn`,
`PaperLib.Geometry.Metric.DeltaConvergence.Basic`, and `PaperLib.Geometry.Metric.JostResolvent`:

- **Quasi-nonexpansive and strongly quasi-nonexpansive mappings**
  (`PaperLib.Metric.IsQuasiNonexpansiveMap`, `PaperLib.Metric.IsStronglyQuasiNonexpansive`): orbit
  boundedness, monotone Fejér distance along orbits, fixed-point detection at equality, and the
  implication from Ariza-Ruiz--López-Acedo--Nicolae's property $(P_2)$
  (`PaperLib.Metric.IsP2.isStronglyQuasiNonexpansive`).
- **$\Delta$-demiclosedness and orbital $\Delta$-demiclosedness**
  (`Metric.IsDeltaDemiclosedOn`, `PaperLib.Metric.IsOrbitalDeltaDemiclosed`): global
  characterization on `Set.univ` (`PaperLib.Metric.isDeltaDemiclosedOn_univ_iff`), implication from
  $\Delta$-demiclosedness to orbital $\Delta$-demiclosedness, $\Delta$-closedness of fixed-point
  sets (`PaperLib.Metric.isDeltaClosed_fixedPoints_of_isDeltaDemiclosedOn_univ`), and
  $\Delta$-demiclosedness of every $1$-Lipschitz self-map on a metric space
  (`PaperLib.Metric.isDeltaDemiclosedOn_univ_of_lipschitzWith_one`).
- **Hadamard projections and Jost resolvents**: identification of the fixed points of
  `Metric.catZeroProj` with `C`, strong quasi-nonexpansiveness and $\Delta$-demiclosedness of
  nearest-point projections, $W$-hyperbolic firmly nonexpansive maps on $\mathrm{CAT}(0)$ spaces,
  and Jost resolvents `Metric.jostResolvent`.
- **Separation theorems**: sharp existential separation theorems on `ℝ` separating
  quasi-nonexpansiveness from strong quasi-nonexpansiveness and orbital $\Delta$-demiclosedness
  from full $\Delta$-demiclosedness on `Set.univ`.

## Main definitions

- `PaperLib.Metric.IsQuasiNonexpansiveMap`: metric quasi-nonexpansiveness of a self-map with
  nonempty fixed-point set.
- `PaperLib.Metric.IsStronglyQuasiNonexpansive`: Bruck--Reich strong quasi-nonexpansiveness.
- `PaperLib.Metric.IsOrbitalDeltaDemiclosed`: orbital $\Delta$-demiclosedness along orbit
  subsequences with respect to `Metric.DeltaConverges`.

## Main results

- `PaperLib.Metric.isQuasiNonexpansiveMap_iff`,
  `PaperLib.Metric.IsQuasiNonexpansiveMap.nonempty_fixedPoints`,
  `PaperLib.Metric.IsQuasiNonexpansiveMap.dist_le`,
  `PaperLib.Metric.IsQuasiNonexpansiveMap.dist_iterate_le`,
  `PaperLib.Metric.IsQuasiNonexpansiveMap.antitone_dist_iterate`,
  `PaperLib.Metric.IsQuasiNonexpansiveMap.isBounded_orbit`,
  `PaperLib.Metric.isQuasiNonexpansiveMap_id`,
  `PaperLib.Metric.isQuasiNonexpansiveMap_of_lipschitzWith`
- `PaperLib.Metric.isStronglyQuasiNonexpansive_iff`,
  `PaperLib.Metric.IsStronglyQuasiNonexpansive.isQuasiNonexpansiveMap`,
  `PaperLib.Metric.IsStronglyQuasiNonexpansive.nonempty_fixedPoints`,
  `PaperLib.Metric.IsStronglyQuasiNonexpansive.dist_le`,
  `PaperLib.Metric.IsStronglyQuasiNonexpansive.tendsto_dist_self_apply`,
  `PaperLib.Metric.IsStronglyQuasiNonexpansive.dist_self_apply_eq_zero`,
  `PaperLib.Metric.IsStronglyQuasiNonexpansive.isFixedPt_of_dist_eq`,
  `PaperLib.Metric.IsP2.isStronglyQuasiNonexpansive`
- `PaperLib.Metric.isDeltaDemiclosedOn_univ_iff`,
  `PaperLib.Metric.isOrbitalDeltaDemiclosed_iff`,
  `PaperLib.Metric.isOrbitalDeltaDemiclosed_of_isDeltaDemiclosedOn_univ`,
  `PaperLib.Metric.isDeltaClosed_fixedPoints_of_isDeltaDemiclosedOn_univ`,
  `PaperLib.Metric.isDeltaDemiclosedOn_univ_id`,
  `PaperLib.Metric.isDeltaDemiclosedOn_univ_of_lipschitzWith_one`
- `PaperLib.Metric.fixedPoints_catZeroProj`,
  `PaperLib.Metric.isStronglyQuasiNonexpansive_catZeroProj`,
  `PaperLib.Metric.isDeltaDemiclosedOn_univ_catZeroProj`,
  `PaperLib.Metric.WHyperbolicSpace.IsFirmlyNonexpansive.isStronglyQuasiNonexpansive`,
  `PaperLib.Metric.WHyperbolicSpace.IsFirmlyNonexpansive.isDeltaDemiclosedOn_univ`,
  `PaperLib.Metric.isStronglyQuasiNonexpansive_jostResolvent`,
  `PaperLib.Metric.isDeltaDemiclosedOn_univ_jostResolvent`
- `PaperLib.Metric.exists_isQuasiNonexpansiveMap_not_isStronglyQuasiNonexpansive_real`,
  `PaperLib.Metric.exists_isOrbitalDeltaDemiclosed_not_isDeltaDemiclosedOn_real`

## References

- S. Dhompongsa and B. Panyanak, *On Δ-convergence theorems in CAT(0) spaces*, Comput. Math. Appl.
  **56** (2008), 2572–2579, `doi:10.1016/j.camwa.2008.05.036`.
- D. Ariza-Ruiz, L. Leuştean, and G. López-Acedo, *Firmly nonexpansive mappings in classes of
  geodesic spaces*, Trans. Amer. Math. Soc. **366** (2014), 4299–4322,
  `doi:10.1090/s0002-9947-2014-05968-0`.
- J. Jost, *Convex functionals and generalized harmonic maps into spaces of non positive
  curvature*, Comment. Math. Helv. **70** (1995), 659–673, `doi:10.1007/bf02566027`.
- M. Bačák, *Convex Analysis and Optimization in Hadamard Spaces*, De Gruyter Series in
  Nonlinear Analysis and Applications **22**, Walter de Gruyter, Berlin, 2014,
  `doi:10.1515/9783110361629`.
-/

public section
open PaperLib.Geometry.Hyperbolic

namespace PaperLib.Metric

open _root_.Metric _root_.Filter Set
open scoped Topology

/-! ### 1. Quasi-Nonexpansive and Strongly Quasi-Nonexpansive Mappings -/

section QuasiNonexpansive

variable {X : Type*} [PseudoMetricSpace X]

private lemma isBoundedUnder_dist_seq_qne {u : ℕ → X}
    (hbdd : Bornology.IsBounded (Set.range u)) (x : X) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ dist x (u n)) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall x
  exact isBoundedUnder_of ⟨R, fun n ↦ mem_closedBall'.1 (hR (mem_range_self n))⟩

/-- A self-mapping `S : X → X` on a pseudometric space is *quasi-nonexpansive* if its fixed-point
set `Function.fixedPoints S` is nonempty and `dist (S x) q ≤ dist x q` for all `x : X` and
`q ∈ Function.fixedPoints S`. -/
@[expose] def IsQuasiNonexpansiveMap (S : X → X) : Prop :=
  (Function.fixedPoints S).Nonempty ∧
    ∀ x : X, ∀ q ∈ Function.fixedPoints S, dist (S x) q ≤ dist x q

/-- Characterization of `PaperLib.Metric.IsQuasiNonexpansiveMap`. -/
@[grind =]
theorem isQuasiNonexpansiveMap_iff {S : X → X} :
    IsQuasiNonexpansiveMap S ↔
      (Function.fixedPoints S).Nonempty ∧
        ∀ x : X, ∀ q ∈ Function.fixedPoints S, dist (S x) q ≤ dist x q :=
  Iff.rfl

/-- A quasi-nonexpansive mapping has at least one fixed point. -/
theorem IsQuasiNonexpansiveMap.nonempty_fixedPoints {S : X → X}
    (hS : IsQuasiNonexpansiveMap S) : (Function.fixedPoints S).Nonempty :=
  hS.1

/-- Distance contraction toward any fixed point for a quasi-nonexpansive mapping. -/
theorem IsQuasiNonexpansiveMap.dist_le {S : X → X} (hS : IsQuasiNonexpansiveMap S) (x : X)
    {q : X} (hq : q ∈ Function.fixedPoints S) : dist (S x) q ≤ dist x q :=
  hS.2 x q hq

/-- Every iterate `S^[n]` of a quasi-nonexpansive mapping does not increase distance to any fixed
point. -/
theorem IsQuasiNonexpansiveMap.dist_iterate_le {S : X → X} (hS : IsQuasiNonexpansiveMap S)
    (n : ℕ) (x : X) {q : X} (hq : q ∈ Function.fixedPoints S) :
    dist (S^[n] x) q ≤ dist x q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (hS.dist_le _ hq).trans ih

/-- Along any Picard orbit `n ↦ S^[n] x` of a quasi-nonexpansive mapping, distances to any fixed
point are antitone in `n`. -/
theorem IsQuasiNonexpansiveMap.antitone_dist_iterate {S : X → X} (hS : IsQuasiNonexpansiveMap S)
    (x : X) {q : X} (hq : q ∈ Function.fixedPoints S) :
    Antitone (fun n : ℕ ↦ dist (S^[n] x) q) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact hS.dist_le _ hq

/-- Every Picard orbit `n ↦ S^[n] x` of a quasi-nonexpansive mapping is bounded. -/
theorem IsQuasiNonexpansiveMap.isBounded_orbit {S : X → X} (hS : IsQuasiNonexpansiveMap S)
    (x : X) : Bornology.IsBounded (Set.range (fun n : ℕ ↦ S^[n] x)) := by
  obtain ⟨q, hq⟩ := hS.nonempty_fixedPoints
  refine (isBounded_closedBall (x := q) (r := dist x q)).subset ?_
  rintro _ ⟨n, rfl⟩
  rw [mem_closedBall]
  exact hS.dist_iterate_le n x hq

/-- On any nonempty pseudometric space, the identity mapping is quasi-nonexpansive. -/
theorem isQuasiNonexpansiveMap_id [Nonempty X] : IsQuasiNonexpansiveMap (id : X → X) :=
  ⟨⟨Classical.arbitrary X, rfl⟩, fun _ _ _ ↦ le_rfl⟩

/-- Every $1$-Lipschitz mapping with a fixed point is quasi-nonexpansive. -/
theorem isQuasiNonexpansiveMap_of_lipschitzWith {S : X → X} (hS : LipschitzWith 1 S)
    (hfix : (Function.fixedPoints S).Nonempty) : IsQuasiNonexpansiveMap S := by
  refine ⟨hfix, fun x q hq ↦ ?_⟩
  have h := hS.dist_le_mul x q
  rw [Function.mem_fixedPoints_iff.1 hq, NNReal.coe_one, one_mul] at h
  exact h

/-- A self-mapping `S : X → X` on a pseudometric space is *strongly quasi-nonexpansive* if it is
quasi-nonexpansive and for every bounded sequence `u : ℕ → X` and fixed point
`q ∈ Function.fixedPoints S` with `dist (u n) q - dist (S (u n)) q → 0`, one has
`dist (u n) (S (u n)) → 0`. -/
@[expose] def IsStronglyQuasiNonexpansive (S : X → X) : Prop :=
  IsQuasiNonexpansiveMap S ∧
    ∀ ⦃u : ℕ → X⦄ ⦃q : X⦄, q ∈ Function.fixedPoints S →
      Bornology.IsBounded (Set.range u) →
      Tendsto (fun n ↦ dist (u n) q - dist (S (u n)) q) atTop (𝓝 0) →
      Tendsto (fun n ↦ dist (u n) (S (u n))) atTop (𝓝 0)

/-- Characterization of `PaperLib.Metric.IsStronglyQuasiNonexpansive`. -/
@[grind =]
theorem isStronglyQuasiNonexpansive_iff {S : X → X} :
    IsStronglyQuasiNonexpansive S ↔
      IsQuasiNonexpansiveMap S ∧
        ∀ ⦃u : ℕ → X⦄ ⦃q : X⦄, q ∈ Function.fixedPoints S →
          Bornology.IsBounded (Set.range u) →
          Tendsto (fun n ↦ dist (u n) q - dist (S (u n)) q) atTop (𝓝 0) →
          Tendsto (fun n ↦ dist (u n) (S (u n))) atTop (𝓝 0) :=
  Iff.rfl

/-- Every strongly quasi-nonexpansive mapping is quasi-nonexpansive. -/
theorem IsStronglyQuasiNonexpansive.isQuasiNonexpansiveMap {S : X → X}
    (hS : IsStronglyQuasiNonexpansive S) : IsQuasiNonexpansiveMap S :=
  hS.1

/-- Every strongly quasi-nonexpansive mapping has nonempty fixed-point set. -/
theorem IsStronglyQuasiNonexpansive.nonempty_fixedPoints {S : X → X}
    (hS : IsStronglyQuasiNonexpansive S) : (Function.fixedPoints S).Nonempty :=
  hS.1.nonempty_fixedPoints

/-- Distance contraction toward any fixed point for a strongly quasi-nonexpansive mapping. -/
theorem IsStronglyQuasiNonexpansive.dist_le {S : X → X} (hS : IsStronglyQuasiNonexpansive S)
    (x : X) {q : X} (hq : q ∈ Function.fixedPoints S) : dist (S x) q ≤ dist x q :=
  hS.1.dist_le x hq

/-- Strong quasi-nonexpansiveness residual implication along a bounded sequence. -/
theorem IsStronglyQuasiNonexpansive.tendsto_dist_self_apply {S : X → X}
    (hS : IsStronglyQuasiNonexpansive S) {u : ℕ → X} {q : X} (hq : q ∈ Function.fixedPoints S)
    (hbdd : Bornology.IsBounded (Set.range u))
    (hdiff : Tendsto (fun n ↦ dist (u n) q - dist (S (u n)) q) atTop (𝓝 0)) :
    Tendsto (fun n ↦ dist (u n) (S (u n))) atTop (𝓝 0) :=
  hS.2 hq hbdd hdiff

/-- If `S` is strongly quasi-nonexpansive and `dist x q ≤ dist (S x) q` at some fixed point
`q ∈ Function.fixedPoints S`, then `dist x (S x) = 0`. -/
theorem IsStronglyQuasiNonexpansive.dist_self_apply_eq_zero {S : X → X}
    (hS : IsStronglyQuasiNonexpansive S) {x q : X} (hq : q ∈ Function.fixedPoints S)
    (hd : dist x q ≤ dist (S x) q) : dist x (S x) = 0 := by
  have heq : dist (S x) q = dist x q := le_antisymm (hS.dist_le x hq) hd
  have hbdd : Bornology.IsBounded (Set.range (fun _ : ℕ ↦ x)) :=
    Bornology.isBounded_singleton.subset Set.range_const_subset
  have hdiff : Tendsto (fun _ : ℕ ↦ dist x q - dist (S x) q) atTop (𝓝 0) := by
    rw [heq, sub_self]
    exact tendsto_const_nhds
  have hlim := hS.tendsto_dist_self_apply hq hbdd hdiff
  exact tendsto_nhds_unique tendsto_const_nhds hlim

private lemma isStronglyQuasiNonexpansive_of_dist_sq_add_le {S : X → X}
    (hfix : (Function.fixedPoints S).Nonempty)
    (hsq_le : ∀ x : X, ∀ q ∈ Function.fixedPoints S,
      dist (S x) q ^ 2 + dist x (S x) ^ 2 ≤ dist x q ^ 2) :
    IsStronglyQuasiNonexpansive S := by
  have hqne : IsQuasiNonexpansiveMap S := by
    refine ⟨hfix, fun x q hq ↦ ?_⟩
    have hsq : dist (S x) q ^ 2 ≤ dist x q ^ 2 := by
      linarith [hsq_le x q hq, sq_nonneg (dist x (S x))]
    nlinarith [dist_nonneg (x := S x) (y := q), dist_nonneg (x := x) (y := q)]
  refine ⟨hqne, fun u q hq hbdd hdiff ↦ ?_⟩
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall q
  set C : ℝ := 2 * max R 0
  rw [_root_.Metric.tendsto_atTop]
  intro ε hε
  have hlim_mul : Tendsto (fun n ↦ C * (dist (u n) q - dist (S (u n)) q)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hdiff
  obtain ⟨N, hN⟩ :=
    (hlim_mul.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  have hun : dist (u n) q ≤ max R 0 :=
    (mem_closedBall.1 (hR (mem_range_self n))).trans (le_max_left R 0)
  have hsun : dist (S (u n)) q ≤ max R 0 := (hqne.dist_le (u n) hq).trans hun
  have hnonneg : 0 ≤ dist (u n) q - dist (S (u n)) q := sub_nonneg.2 (hqne.dist_le (u n) hq)
  have hbound : dist (u n) (S (u n)) ^ 2 ≤ C * (dist (u n) q - dist (S (u n)) q) := by
    calc dist (u n) (S (u n)) ^ 2
        ≤ dist (u n) q ^ 2 - dist (S (u n)) q ^ 2 := by linarith [hsq_le (u n) q hq]
      _ = (dist (u n) q + dist (S (u n)) q) * (dist (u n) q - dist (S (u n)) q) := by ring
      _ ≤ C * (dist (u n) q - dist (S (u n)) q) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hnonneg
  have hsq : dist (u n) (S (u n)) ^ 2 < ε ^ 2 := hbound.trans_lt (hN n hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  nlinarith [dist_nonneg (x := u n) (y := S (u n))]

/-- Every mapping satisfying property $(P_2)$ with a nonempty fixed-point set is strongly
quasi-nonexpansive. -/
theorem IsP2.isStronglyQuasiNonexpansive {S : X → X} (hS : IsP2 S)
    (hfix : (Function.fixedPoints S).Nonempty) : IsStronglyQuasiNonexpansive S := by
  refine isStronglyQuasiNonexpansive_of_dist_sq_add_le hfix fun x q hq ↦ ?_
  have hp2 := hS (x := x) (y := q)
  rw [Function.mem_fixedPoints_iff.1 hq, dist_self, zero_pow two_ne_zero, sub_zero,
    dist_comm q (S x)] at hp2
  linarith

end QuasiNonexpansive

section StronglyQNEFixedPt

variable {X : Type*} [MetricSpace X]

/-- In a metric space, if `S` is strongly quasi-nonexpansive and `dist x q ≤ dist (S x) q` at some
fixed point `q ∈ Function.fixedPoints S`, then `S x = x`. -/
theorem IsStronglyQuasiNonexpansive.isFixedPt_of_dist_eq {S : X → X}
    (hS : IsStronglyQuasiNonexpansive S) {x q : X} (hq : q ∈ Function.fixedPoints S)
    (hd : dist x q ≤ dist (S x) q) : Function.IsFixedPt S x :=
  (dist_eq_zero.1 (hS.dist_self_apply_eq_zero hq hd)).symm

end StronglyQNEFixedPt

/-! ### 2. $\Delta$-Demiclosedness and Orbital $\Delta$-Demiclosedness -/

section DemiclosedPseudo

variable {X : Type*} [PseudoMetricSpace X]

/-- Characterization of global $\Delta$-demiclosedness `Metric.IsDeltaDemiclosedOn Set.univ`. -/
@[grind =]
theorem isDeltaDemiclosedOn_univ_iff {S : X → X} :
    IsDeltaDemiclosedOn Set.univ S ↔
      ∀ ⦃u : ℕ → X⦄ ⦃z : X⦄,
        DeltaConverges u z →
        Tendsto (fun n ↦ dist (u n) (S (u n))) atTop (𝓝 0) →
        z ∈ Function.fixedPoints S :=
  ⟨fun h _ _ hu hres ↦ h (fun _ ↦ mem_univ _) hu hres, fun h _ _ _ hu hres ↦ h hu hres⟩

/-- A self-mapping `S : X → X` on a pseudometric space is *orbital $\Delta$-demiclosed* if
whenever a subsequence `u k = S^[φ k] xHat` of an orbit of `S` $\Delta$-converges to `z` and
`dist (S (u k)) (u k) → 0`, the limit `z` belongs to `Function.fixedPoints S`. -/
@[expose] def IsOrbitalDeltaDemiclosed (S : X → X) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃z : X⦄,
    DeltaConverges u z →
    Tendsto (fun k ↦ dist (S (u k)) (u k)) atTop (𝓝 0) →
    (∃ (xHat : X) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, u k = S^[φ k] xHat) →
    z ∈ Function.fixedPoints S

/-- Characterization of `PaperLib.Metric.IsOrbitalDeltaDemiclosed`. -/
@[grind =]
theorem isOrbitalDeltaDemiclosed_iff {S : X → X} :
    IsOrbitalDeltaDemiclosed S ↔
      ∀ ⦃u : ℕ → X⦄ ⦃z : X⦄,
        DeltaConverges u z →
        Tendsto (fun k ↦ dist (S (u k)) (u k)) atTop (𝓝 0) →
        (∃ (xHat : X) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, u k = S^[φ k] xHat) →
        z ∈ Function.fixedPoints S :=
  Iff.rfl

/-- Every mapping $\Delta$-demiclosed on `Set.univ` is orbital $\Delta$-demiclosed. -/
theorem isOrbitalDeltaDemiclosed_of_isDeltaDemiclosedOn_univ {S : X → X}
    (hS : IsDeltaDemiclosedOn Set.univ S) : IsOrbitalDeltaDemiclosed S := by
  intro u z hu hres _
  refine (isDeltaDemiclosedOn_univ_iff.1 hS) hu ?_
  simpa only [dist_comm] using hres

/-- The fixed-point set of any mapping $\Delta$-demiclosed on `Set.univ` is $\Delta$-closed. -/
theorem isDeltaClosed_fixedPoints_of_isDeltaDemiclosedOn_univ {S : X → X}
    (hS : IsDeltaDemiclosedOn Set.univ S) : IsDeltaClosed (Function.fixedPoints S) := by
  intro u z hu hz
  refine (isDeltaDemiclosedOn_univ_iff.1 hS) hz ?_
  have hzero : (fun n ↦ dist (u n) (S (u n))) = fun _ ↦ 0 := by
    funext n
    rw [Function.mem_fixedPoints_iff.1 (hu n), dist_self]
  rw [hzero]
  exact tendsto_const_nhds

/-- The identity mapping on a pseudometric space is $\Delta$-demiclosed on `Set.univ`. -/
theorem isDeltaDemiclosedOn_univ_id : IsDeltaDemiclosedOn Set.univ (id : X → X) :=
  fun _ _ _ _ _ ↦ rfl

end DemiclosedPseudo

section DemiclosedMetric

variable {X : Type*} [MetricSpace X]

/-- **Demiclosedness Principle for Nonexpansive Maps**: every $1$-Lipschitz self-mapping on a
metric space is $\Delta$-demiclosed on `Set.univ`. -/
theorem isDeltaDemiclosedOn_univ_of_lipschitzWith_one {S : X → X} (hS : LipschitzWith 1 S) :
    IsDeltaDemiclosedOn Set.univ S := by
  rw [isDeltaDemiclosedOn_univ_iff]
  intro u z hu hres
  have hlim_le : asymptoticLimsup (S z) u ≤ asymptoticLimsup z u := by
    refine le_of_forall_pos_le_add fun ε hε ↦
      limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun _ ↦ dist_nonneg) ?_
    have hres_ev : ∀ᶠ n in atTop, dist (u n) (S (u n)) < ε / 2 :=
      hres.eventually (gt_mem_nhds (half_pos hε))
    have hz_ev : ∀ᶠ n in atTop, dist z (u n) < asymptoticLimsup z u + ε / 2 :=
      eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (half_pos hε))
        (isBoundedUnder_dist_seq_qne hu.isBounded_range z)
    filter_upwards [hres_ev, hz_ev] with n hn_res hn_z
    have hlip : dist (S z) (S (u n)) ≤ dist z (u n) := by
      simpa only [NNReal.coe_one, one_mul] using hS.dist_le_mul z (u n)
    have htri := dist_triangle (S z) (S (u n)) (u n)
    rw [dist_comm (S (u n)) (u n)] at htri
    linarith
  have hz_mem : z ∈ asymptoticCenterOn Set.univ u := by
    rw [deltaConverges_asymptoticCenterOn_self hu]; exact mem_singleton z
  have hSz_mem : S z ∈ asymptoticCenterOn Set.univ u :=
    ⟨mem_univ (S z), le_antisymm (hlim_le.trans hz_mem.2.le)
      (asymptoticRadiusOn_le_asymptoticLimsup hu.isBounded_range (mem_univ (S z)))⟩
  have hSz_sing : S z ∈ ({z} : Set X) := deltaConverges_asymptoticCenterOn_self hu ▸ hSz_mem
  exact mem_singleton_iff.1 hSz_sing

end DemiclosedMetric

/-! ### 3. Hadamard Projections, Firmly Nonexpansive Maps, and Jost Resolvents -/

section HadamardOperators

variable {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]

/-- The fixed-point set of the Chebyshev nearest-point projection `Metric.catZeroProj` onto a
nonempty, complete, geodesically convex subset `C` of a $\mathrm{CAT}(0)$ space equals `C`. -/
@[simp]
theorem fixedPoints_catZeroProj {C : Set X} (hC_ne : C.Nonempty) (hC_comp : IsComplete C)
    (hC_conv : IsGeodesicallyConvex C) :
    Function.fixedPoints (catZeroProj hC_ne hC_comp hC_conv) = C := by
  ext x
  rw [Function.mem_fixedPoints_iff]
  exact ⟨fun hx ↦ hx ▸ catZeroProj_mem hC_ne hC_comp hC_conv x,
    fun hx ↦ catZeroProj_eq_self hC_ne hC_comp hC_conv hx⟩

/-- Every Chebyshev nearest-point projection `Metric.catZeroProj` in a $\mathrm{CAT}(0)$ space is
strongly quasi-nonexpansive. -/
theorem isStronglyQuasiNonexpansive_catZeroProj {C : Set X} (hC_ne : C.Nonempty)
    (hC_comp : IsComplete C) (hC_conv : IsGeodesicallyConvex C) :
    IsStronglyQuasiNonexpansive (catZeroProj hC_ne hC_comp hC_conv) := by
  refine isStronglyQuasiNonexpansive_of_dist_sq_add_le
    (by rwa [fixedPoints_catZeroProj hC_ne hC_comp hC_conv]) fun x q hq ↦ ?_
  rw [fixedPoints_catZeroProj hC_ne hC_comp hC_conv] at hq
  linarith [dist_catZeroProj_sq_add_dist_sq_le hC_ne hC_comp hC_conv x hq]

/-- Every Chebyshev nearest-point projection `Metric.catZeroProj` in a $\mathrm{CAT}(0)$ space is
$\Delta$-demiclosed on `Set.univ`. -/
theorem isDeltaDemiclosedOn_univ_catZeroProj {C : Set X} (hC_ne : C.Nonempty)
    (hC_comp : IsComplete C) (hC_conv : IsGeodesicallyConvex C) :
    IsDeltaDemiclosedOn Set.univ (catZeroProj hC_ne hC_comp hC_conv) :=
  isDeltaDemiclosedOn_univ_of_lipschitzWith_one
    (lipschitzWith_one_catZeroProj hC_ne hC_comp hC_conv)

/-- On a $\mathrm{CAT}(0)$ metric space, every $W$-hyperbolic firmly nonexpansive self-mapping with
a nonempty fixed-point set is strongly quasi-nonexpansive. -/
theorem WHyperbolicSpace.IsFirmlyNonexpansive.isStronglyQuasiNonexpansive {S : X → X}
    (hS : (WHyperbolicSpace.ofCATZeroSpace X).IsFirmlyNonexpansive S)
    (hfix : (Function.fixedPoints S).Nonempty) :
    IsStronglyQuasiNonexpansive S := by
  have hjfne : (WHyperbolicSpace.ofCATZeroSpace X).IsJointlyFirmlyNonexpansive
      (fun _ : Unit ↦ S) (fun _ : Unit ↦ (1 : ℝ)) :=
    (WHyperbolicSpace.isJointlyFirmlyNonexpansive_const_one_iff).2 hS
  exact IsP2.isStronglyQuasiNonexpansive (hjfne.isJointlyP2.isP2 ()) hfix

/-- On a $\mathrm{CAT}(0)$ metric space, every $W$-hyperbolic firmly nonexpansive self-mapping is
$\Delta$-demiclosed on `Set.univ`. -/
theorem WHyperbolicSpace.IsFirmlyNonexpansive.isDeltaDemiclosedOn_univ {S : X → X}
    (hS : (WHyperbolicSpace.ofCATZeroSpace X).IsFirmlyNonexpansive S) :
    IsDeltaDemiclosedOn Set.univ S :=
  isDeltaDemiclosedOn_univ_of_lipschitzWith_one hS.lipschitzWith_one

section HadamardResolvent

variable [CompleteSpace X]

/-- In a Hadamard space, Jost's resolvent `Metric.jostResolvent f γ` (`0 < γ`) of a proper,
$0$-geodesically convex, lower semicontinuous functional `f` admitting a global minimizer is
strongly quasi-nonexpansive. -/
theorem isStronglyQuasiNonexpansive_jostResolvent {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f) {γ : ℝ} (hγ : 0 < γ)
    (hmin : {x : X | IsMinOn f Set.univ x}.Nonempty) :
    IsStronglyQuasiNonexpansive (jostResolvent f γ) := by
  refine IsP2.isStronglyQuasiNonexpansive (isP2_jostResolvent hf hconv hlsc hγ) ?_
  rwa [fixedPoints_jostResolvent hf hconv hlsc hγ]

/-- In a Hadamard space, Jost's resolvent `Metric.jostResolvent f γ` (`0 < γ`) of a proper,
$0$-geodesically convex, lower semicontinuous functional `f` is $\Delta$-demiclosed on
`Set.univ`. -/
theorem isDeltaDemiclosedOn_univ_jostResolvent {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f) {γ : ℝ} (hγ : 0 < γ) :
    IsDeltaDemiclosedOn Set.univ (jostResolvent f γ) :=
  isDeltaDemiclosedOn_univ_of_lipschitzWith_one
    (lipschitzWith_one_jostResolvent hf hconv hlsc hγ)

end HadamardResolvent

end HadamardOperators

/-! ### 4. Separation Theorems and Sanity Witnesses -/

section Witnesses

private theorem isStronglyQuasiNonexpansive_catZeroProj_unitBall_euclideanSpace :
    IsStronglyQuasiNonexpansive
        (catZeroProj
          (C := (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 : Set (EuclideanSpace ℝ (Fin 2))))
          ⟨0, mem_closedBall_self zero_le_one⟩ isClosed_closedBall.isComplete
          (isGeodesicallyConvex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∧
      IsDeltaDemiclosedOn Set.univ
        (catZeroProj
          (C := (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 : Set (EuclideanSpace ℝ (Fin 2))))
          ⟨0, mem_closedBall_self zero_le_one⟩ isClosed_closedBall.isComplete
          (isGeodesicallyConvex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∧
      IsOrbitalDeltaDemiclosed
        (catZeroProj
          (C := (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 : Set (EuclideanSpace ℝ (Fin 2))))
          ⟨0, mem_closedBall_self zero_le_one⟩ isClosed_closedBall.isComplete
          (isGeodesicallyConvex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  have hsq := isStronglyQuasiNonexpansive_catZeroProj
    ⟨0, mem_closedBall_self zero_le_one⟩ isClosed_closedBall.isComplete
    (isGeodesicallyConvex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hdem := isDeltaDemiclosedOn_univ_catZeroProj
    ⟨0, mem_closedBall_self zero_le_one⟩ isClosed_closedBall.isComplete
    (isGeodesicallyConvex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  exact ⟨hsq, hdem, isOrbitalDeltaDemiclosed_of_isDeltaDemiclosedOn_univ hdem⟩

private theorem isStronglyQuasiNonexpansive_jostResolvent_hyperboloid :
    IsStronglyQuasiNonexpansive
        (jostResolvent
          (fun y : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) ↦
            ((dist y HyperboloidSpace.origin ^ 2 : ℝ) : EReal)) 1) ∧
      IsDeltaDemiclosedOn Set.univ
        (jostResolvent
          (fun y : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) ↦
            ((dist y HyperboloidSpace.origin ^ 2 : ℝ) : EReal)) 1) ∧
      HyperboloidSpace.origin ∈
        Function.fixedPoints
          (jostResolvent
            (fun y : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) ↦
              ((dist y HyperboloidSpace.origin ^ 2 : ℝ) : EReal)) 1) := by
  let f : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) → EReal :=
    fun y ↦ ((dist y HyperboloidSpace.origin ^ 2 : ℝ) : EReal)
  have hf : TauCeti.IsProper f :=
    TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, HyperboloidSpace.origin,
      EReal.coe_ne_top _⟩
  have hconv : TauCeti.GeodesicallyConvex 0 f :=
    (TauCeti.convexAlongGeodesics_dist_sq HyperboloidSpace.origin).geodesicallyConvex.mono
      (by norm_num)
  have hlsc : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp
      ((continuous_id.dist continuous_const).pow 2)).lowerSemicontinuous
  have hmin : IsMinOn f Set.univ HyperboloidSpace.origin := by
    rw [isMinOn_univ_iff]
    intro y
    simp only [f, dist_self, zero_pow two_ne_zero, EReal.coe_zero]
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    positivity
  refine ⟨isStronglyQuasiNonexpansive_jostResolvent hf hconv hlsc zero_lt_one
      ⟨HyperboloidSpace.origin, hmin⟩,
    isDeltaDemiclosedOn_univ_jostResolvent hf hconv hlsc zero_lt_one, ?_⟩
  rw [fixedPoints_jostResolvent hf hconv hlsc zero_lt_one]
  exact hmin

/-- Separation theorem on `ℝ`: there exists a self-mapping `S : ℝ → ℝ` (witnessed by `x ↦ -x`)
that is quasi-nonexpansive and $\Delta$-demiclosed on `Set.univ`, yet fails strong
quasi-nonexpansiveness. -/
theorem exists_isQuasiNonexpansiveMap_not_isStronglyQuasiNonexpansive_real :
    ∃ S : ℝ → ℝ,
      IsQuasiNonexpansiveMap S ∧
        IsDeltaDemiclosedOn Set.univ S ∧
        ¬ IsStronglyQuasiNonexpansive S := by
  let S : ℝ → ℝ := fun x ↦ -x
  have hfix : Function.fixedPoints S = {0} := by
    ext x
    simp only [Function.mem_fixedPoints_iff, S, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  have h0fix : (0 : ℝ) ∈ Function.fixedPoints S :=
    Function.mem_fixedPoints_iff.2 (by simp [S])
  have hqne : IsQuasiNonexpansiveMap S := by
    refine ⟨⟨0, h0fix⟩, fun x q hq ↦ ?_⟩
    rw [hfix, mem_singleton_iff] at hq
    subst hq
    simp [S]
  have hdem : IsDeltaDemiclosedOn Set.univ S :=
    isDeltaDemiclosedOn_univ_of_lipschitzWith_one lipschitzWith_one_neg_id
  refine ⟨S, hqne, hdem, fun hsq ↦ ?_⟩
  have hlim := hsq.tendsto_dist_self_apply (u := fun _ : ℕ ↦ (1 : ℝ)) h0fix
    (Bornology.isBounded_singleton.subset Set.range_const_subset) (by simp [S])
  have heq : (2 : ℝ) = 0 := by
    have hconst : (fun _ : ℕ ↦ dist (1 : ℝ) (S 1)) = fun _ ↦ 2 := by
      funext _; simp [S, Real.dist_eq]; norm_num
    rw [hconst] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at heq

/-- Separation theorem on `ℝ`: there exists a self-mapping `S : ℝ → ℝ` (witnessed by
`x ↦ if 1 < x ∧ x ≤ 2 then 1 else 0`) that is strongly quasi-nonexpansive and orbital
$\Delta$-demiclosed, yet fails $\Delta$-demiclosedness on `Set.univ`. -/
theorem exists_isOrbitalDeltaDemiclosed_not_isDeltaDemiclosedOn_real :
    ∃ S : ℝ → ℝ,
      IsStronglyQuasiNonexpansive S ∧
        IsOrbitalDeltaDemiclosed S ∧
        ¬ IsDeltaDemiclosedOn Set.univ S := by
  let S : ℝ → ℝ := fun x ↦ if 1 < x ∧ x ≤ 2 then 1 else 0
  have hfix : Function.fixedPoints S = {0} := by
    ext x
    simp only [Function.mem_fixedPoints_iff, S, mem_singleton_iff]
    split_ifs with h
    · exact ⟨fun h1 ↦ by linarith, fun h0 ↦ by linarith⟩
    · exact eq_comm
  have hS0 : S 0 = 0 := by simp [S]
  have hS1 : S 1 = 0 := by simp [S]
  have h0fix : (0 : ℝ) ∈ Function.fixedPoints S := Function.mem_fixedPoints_iff.2 hS0
  have hdist_eq (x : ℝ) : dist x (S x) = dist x 0 - dist (S x) 0 := by
    simp only [S, Real.dist_eq, sub_zero]
    split_ifs with h
    · rw [abs_of_pos (by linarith : 0 < x - 1), abs_of_pos (by linarith : 0 < x), abs_one]
    · simp
  have hsq : IsStronglyQuasiNonexpansive S := by
    refine ⟨⟨⟨0, h0fix⟩, fun x q hq ↦ ?_⟩, fun u q hq _ hdiff ↦ ?_⟩
    · rw [hfix, mem_singleton_iff] at hq
      subst hq
      dsimp only [S]
      split_ifs with h
      · simp only [Real.dist_eq, sub_zero, abs_one]
        rw [abs_of_pos (by linarith : 0 < x)]
        linarith
      · simp
    · rw [hfix, mem_singleton_iff] at hq
      subst hq
      simpa only [← hdist_eq] using hdiff
  have hiter_add (xHat : ℝ) (m : ℕ) : S^[m + 2] xHat = 0 := by
    induction m with
    | zero =>
      rw [Nat.zero_add, Function.iterate_succ_apply', Function.iterate_one]
      have hcases : S xHat = 0 ∨ S xHat = 1 := by
        dsimp only [S]; split_ifs <;> simp
      rcases hcases with h | h <;> rw [h]
      · exact hS0
      · exact hS1
    | succ m ih =>
      rw [Nat.add_right_comm m 1 2, Function.iterate_succ_apply', ih, hS0]
  have horb : IsOrbitalDeltaDemiclosed S := by
    intro u z hu _ ⟨xHat, φ, hφ, hu_eq⟩
    have hshift : (fun n ↦ u (n + 2)) = fun _ ↦ 0 := by
      funext n
      rw [hu_eq (n + 2)]
      have hge : 2 ≤ φ (n + 2) := le_trans (Nat.le_add_left 2 n) (hφ.id_le (n + 2))
      have hadd : φ (n + 2) - 2 + 2 = φ (n + 2) := Nat.sub_add_cancel hge
      rw [← hadd]
      exact hiter_add xHat (φ (n + 2) - 2)
    have hz_shift : DeltaConverges (fun n ↦ u (n + 2)) z := deltaConverges_add_nat hu 2
    rw [hshift] at hz_shift
    have hz0 : z = 0 := hz_shift.unique (deltaConverges_const 0)
    rw [hfix, mem_singleton_iff]
    exact hz0
  refine ⟨S, hsq, horb, fun hdem ↦ ?_⟩
  let u : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  have hu_tend : Tendsto u atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hSu (n : ℕ) : S (u n) = 1 := by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hgt : 1 < u n := lt_add_of_pos_right 1 (by positivity)
    have hle : u n ≤ 2 := by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hn1.le
      dsimp only [u]; linarith
    simp [S, hgt, hle]
  have hres : Tendsto (fun n ↦ dist (u n) (S (u n))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have heq : (fun n ↦ dist (u n) (S (u n))) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
      funext n
      rw [hSu n, Real.dist_eq]
      dsimp only [u]
      rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    rwa [heq]
  have hmem : (1 : ℝ) ∈ Function.fixedPoints S :=
    (isDeltaDemiclosedOn_univ_iff.1 hdem) (DeltaConverges.of_tendsto hu_tend) hres
  rw [hfix, mem_singleton_iff] at hmem
  norm_num at hmem

end Witnesses

end PaperLib.Metric
