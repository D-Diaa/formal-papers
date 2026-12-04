/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.InvariantSet
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Maximal Positive Invariant Sets

Theory of the maximal positive invariant subset $\mathcal{O}_\infty(g, \mathbb{X})$ of a
constraint set $\mathbb{X}$ under an autonomous discrete-time map $g : X \to X$ under standard
Lean axioms, built directly on `Dynamics.IsPositiveInvariantSet`:

1. **Definition and order-theoretic maximality**: `PaperLib.Dynamics.maxPositiveInvariantSet` as
   the union of all positive invariant subsets of `𝕏` under `g`, `IsPositiveInvariantSet`
   closure, and the `IsGreatest` characterization.
2. **Orbit characterization and structural preservation**: infinite-horizon forward-iterate
   characterization `∀ k : ℕ, g^[k] x ∈ 𝕏` and `⋂ k : ℕ, (g^[k]) ⁻¹' 𝕏`, fixed-point membership,
   monotonicity in `𝕏`, closedness under continuous maps, compactness in `T2Space`, convexity under
   affine maps `x ↦ Φ x + c`, and algebraic rewriting of affine closed-loop feedback steps on
   `EuclideanSpace ℝ n` (plus a `Matrix.mulVec` form over arbitrary rings).
3. **Normed-space scaling theorems and `EuclideanSpace ℝ (Fin 2)` examples**: general scalar
   scaling results `x ↦ c • x` on `Metric.closedBall 0 r` (yielding `closedBall 0 r` when
   `|c| ≤ 1` and collapsing to `{0}` when `1 < |c|` and `0 ≤ r`), together with concrete
   contracting (`c = 1 / 2`) and expanding (`c = 2`) specializations on `EuclideanSpace ℝ (Fin 2)`.

## Main definitions

- `PaperLib.Dynamics.maxPositiveInvariantSet`: the maximal positive invariant subset
  $\mathcal{O}_\infty(g, \mathbb{X})$ of `𝕏` under `g`.

## Main results

- `PaperLib.Dynamics.maxPositiveInvariantSet_def`,
  `PaperLib.Dynamics.mem_maxPositiveInvariantSet_iff`,
  `PaperLib.Dynamics.isPositiveInvariantSet_maxPositiveInvariantSet`,
  `PaperLib.Dynamics.subset_maxPositiveInvariantSet_of_isPositiveInvariantSet`,
  `PaperLib.Dynamics.isGreatest_maxPositiveInvariantSet`.
- `PaperLib.Dynamics.maxPositiveInvariantSet_subset_init`,
  `PaperLib.Dynamics.step_mem_maxPositiveInvariantSet`,
  `PaperLib.Dynamics.iterate_mem_maxPositiveInvariantSet`,
  `PaperLib.Dynamics.mem_maxPositiveInvariantSet_iff_forall_iterate`,
  `PaperLib.Dynamics.maxPositiveInvariantSet_eq_iInter_preimage`,
  `PaperLib.Dynamics.mem_maxPositiveInvariantSet_of_fixed`,
  `PaperLib.Dynamics.maxPositiveInvariantSet_mono`,
  `PaperLib.Dynamics.maxPositiveInvariantSet_empty`,
  `PaperLib.Dynamics.maxPositiveInvariantSet_inter`,
  `PaperLib.Dynamics.maxPositiveInvariantSet_iInter`,
  `PaperLib.Dynamics.maxPositiveInvariantSet_eq_self_of_mapsTo`.
- `PaperLib.Dynamics.isClosed_maxPositiveInvariantSet`,
  `PaperLib.Dynamics.isCompact_maxPositiveInvariantSet`,
  `PaperLib.Dynamics.convex_maxPositiveInvariantSet`,
  `PaperLib.Dynamics.affine_closedLoop_mulVec_eq`,
  `PaperLib.Dynamics.affine_closedLoop_step_eq`,
  `PaperLib.Dynamics.isCompact_maxPositiveInvariantSet_affine_closedLoop`,
  `PaperLib.Dynamics.convex_maxPositiveInvariantSet_affine_closedLoop`.
- `PaperLib.Dynamics.maxPositiveInvariantSet_smul_closedBall_of_abs_le_one`,
  `PaperLib.Dynamics.exists_iterate_smul_not_mem_closedBall`,
  `PaperLib.Dynamics.maxPositiveInvariantSet_smul_closedBall_of_one_lt_abs`,
  `PaperLib.Dynamics.maxPositiveInvariantSet_contracting_fin_two`,
  `PaperLib.Dynamics.maxPositiveInvariantSet_expanding_fin_two`.

## References

- F. Borrelli, A. Bemporad, and M. Morari, *Predictive Control for Linear and Hybrid Systems*,
  Cambridge University Press, 2017, `doi:10.1017/9781139061759`.
- D. Q. Mayne, M. M. Seron, and S. V. Raković, *Robust model predictive control of constrained
  linear systems with bounded disturbances*, Automatica **41** (2005), 219–224,
  `doi:10.1016/j.automatica.2004.08.019`.
- S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*, Society for Industrial and Applied Mathematics, 1994,
  `doi:10.1137/1.9781611970777`.
-/

public section

open _root_.Dynamics
open scoped Matrix

namespace PaperLib.Dynamics

/-! ### Definition and order-theoretic maximality -/

section MaxPositiveInvariantBasic

variable {X : Type*}

/-- Maximal positive invariant set $\mathcal{O}_\infty(g, \mathbb{X})$ for `g : X → X` inside
`𝕏 : Set X`, defined as the union of all positive invariant subsets of `𝕏` under `g`. -/
@[expose] def maxPositiveInvariantSet (g : X → X) (𝕏 : Set X) : Set X :=
  ⋃₀ {Ω : Set X | IsPositiveInvariantSet g 𝕏 Ω}

/-- Definitional characterization of `PaperLib.Dynamics.maxPositiveInvariantSet`. -/
theorem maxPositiveInvariantSet_def (g : X → X) (𝕏 : Set X) :
    maxPositiveInvariantSet g 𝕏 = ⋃₀ {Ω : Set X | IsPositiveInvariantSet g 𝕏 Ω} := rfl

/-- Membership characterization of `PaperLib.Dynamics.maxPositiveInvariantSet`. -/
lemma mem_maxPositiveInvariantSet_iff {g : X → X} {𝕏 : Set X} {x : X} :
    x ∈ maxPositiveInvariantSet g 𝕏 ↔ ∃ Ω, IsPositiveInvariantSet g 𝕏 Ω ∧ x ∈ Ω :=
  Set.mem_sUnion

/-- `PaperLib.Dynamics.maxPositiveInvariantSet g 𝕏` is itself a positive invariant set for `g`
inside `𝕏`. -/
theorem isPositiveInvariantSet_maxPositiveInvariantSet (g : X → X) (𝕏 : Set X) :
    IsPositiveInvariantSet g 𝕏 (maxPositiveInvariantSet g 𝕏) := by
  refine isPositiveInvariantSet_iff.mpr ⟨?_, fun x hx ↦ ?_⟩
  · exact Set.sUnion_subset fun Ω hΩ ↦ hΩ.subset
  · rcases mem_maxPositiveInvariantSet_iff.mp hx with ⟨Ω, hΩ, hxΩ⟩
    exact mem_maxPositiveInvariantSet_iff.mpr ⟨Ω, hΩ, hΩ.mapsTo hxΩ⟩

/-- Every positive invariant subset `Ω` of `𝕏` under `g` is contained in
`PaperLib.Dynamics.maxPositiveInvariantSet g 𝕏`. -/
theorem subset_maxPositiveInvariantSet_of_isPositiveInvariantSet {g : X → X} {𝕏 Ω : Set X}
    (hΩ : IsPositiveInvariantSet g 𝕏 Ω) : Ω ⊆ maxPositiveInvariantSet g 𝕏 :=
  fun _ hx ↦ mem_maxPositiveInvariantSet_iff.mpr ⟨Ω, hΩ, hx⟩

/-- `PaperLib.Dynamics.maxPositiveInvariantSet g 𝕏` is the greatest positive invariant set for
`g` inside `𝕏`. -/
theorem isGreatest_maxPositiveInvariantSet (g : X → X) (𝕏 : Set X) :
    IsGreatest {Ω : Set X | IsPositiveInvariantSet g 𝕏 Ω} (maxPositiveInvariantSet g 𝕏) :=
  ⟨isPositiveInvariantSet_maxPositiveInvariantSet g 𝕏,
    fun _ hΩ ↦ subset_maxPositiveInvariantSet_of_isPositiveInvariantSet hΩ⟩

/-- `PaperLib.Dynamics.maxPositiveInvariantSet g 𝕏` is contained in `𝕏`. -/
theorem maxPositiveInvariantSet_subset_init (g : X → X) (𝕏 : Set X) :
    maxPositiveInvariantSet g 𝕏 ⊆ 𝕏 :=
  (isPositiveInvariantSet_maxPositiveInvariantSet g 𝕏).subset

/-- One-step invariance of `PaperLib.Dynamics.maxPositiveInvariantSet g 𝕏` under `g`. -/
theorem step_mem_maxPositiveInvariantSet {g : X → X} {𝕏 : Set X} {x : X}
    (hx : x ∈ maxPositiveInvariantSet g 𝕏) : g x ∈ maxPositiveInvariantSet g 𝕏 :=
  (isPositiveInvariantSet_maxPositiveInvariantSet g 𝕏).mapsTo hx

/-- Forward-iterate invariance of `PaperLib.Dynamics.maxPositiveInvariantSet g 𝕏` under
`g^[k]`. -/
theorem iterate_mem_maxPositiveInvariantSet {g : X → X} {𝕏 : Set X} {x : X}
    (hx : x ∈ maxPositiveInvariantSet g 𝕏) (k : ℕ) :
    g^[k] x ∈ maxPositiveInvariantSet g 𝕏 := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step_mem_maxPositiveInvariantSet ih

/-- Orbit characterization: `x ∈ maxPositiveInvariantSet g 𝕏` if and only if every forward
iterate `g^[k] x` remains in `𝕏`. -/
theorem mem_maxPositiveInvariantSet_iff_forall_iterate {g : X → X} {𝕏 : Set X} {x : X} :
    x ∈ maxPositiveInvariantSet g 𝕏 ↔ ∀ k : ℕ, g^[k] x ∈ 𝕏 := by
  refine ⟨fun hx k ↦ maxPositiveInvariantSet_subset_init g 𝕏
    (iterate_mem_maxPositiveInvariantSet hx k), fun hiter ↦ ?_⟩
  refine mem_maxPositiveInvariantSet_iff.mpr ⟨Set.range (fun k : ℕ ↦ g^[k] x), ?_, 0, rfl⟩
  refine isPositiveInvariantSet_iff.mpr ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact hiter k
  · rintro _ ⟨k, rfl⟩
    exact ⟨k + 1, Function.iterate_succ_apply' g k x⟩

/-- Intersection-of-preimages representation
`maxPositiveInvariantSet g 𝕏 = ⋂ k : ℕ, (g^[k]) ⁻¹' 𝕏`. -/
theorem maxPositiveInvariantSet_eq_iInter_preimage (g : X → X) (𝕏 : Set X) :
    maxPositiveInvariantSet g 𝕏 = ⋂ k : ℕ, (g^[k]) ⁻¹' 𝕏 := by
  ext x
  simp only [mem_maxPositiveInvariantSet_iff_forall_iterate, Set.mem_iInter, Set.mem_preimage]

/-- Any fixed point of `g` lying in `𝕏` belongs to
`PaperLib.Dynamics.maxPositiveInvariantSet g 𝕏`. -/
theorem mem_maxPositiveInvariantSet_of_fixed {g : X → X} {𝕏 : Set X} {x : X}
    (hx : x ∈ 𝕏) (hfix : g x = x) : x ∈ maxPositiveInvariantSet g 𝕏 :=
  mem_maxPositiveInvariantSet_iff_forall_iterate.mpr fun k ↦ by
    simpa only [Function.iterate_fixed hfix k] using hx

/-- Monotonicity of `PaperLib.Dynamics.maxPositiveInvariantSet` in the constraint set `𝕏`. -/
theorem maxPositiveInvariantSet_mono {g : X → X} {𝕏₁ 𝕏₂ : Set X} (hX : 𝕏₁ ⊆ 𝕏₂) :
    maxPositiveInvariantSet g 𝕏₁ ⊆ maxPositiveInvariantSet g 𝕏₂ :=
  fun _ hx ↦ mem_maxPositiveInvariantSet_iff_forall_iterate.mpr fun k ↦
    hX (mem_maxPositiveInvariantSet_iff_forall_iterate.mp hx k)

/-- The maximal positive invariant set inside the empty set is empty. -/
@[simp]
theorem maxPositiveInvariantSet_empty (g : X → X) :
    maxPositiveInvariantSet g (∅ : Set X) = ∅ :=
  Set.subset_empty_iff.mp (maxPositiveInvariantSet_subset_init g ∅)

/-- `PaperLib.Dynamics.maxPositiveInvariantSet` distributes over binary intersection of
constraint sets. -/
theorem maxPositiveInvariantSet_inter (g : X → X) (𝕏₁ 𝕏₂ : Set X) :
    maxPositiveInvariantSet g (𝕏₁ ∩ 𝕏₂) =
      maxPositiveInvariantSet g 𝕏₁ ∩ maxPositiveInvariantSet g 𝕏₂ := by
  ext x
  simp only [mem_maxPositiveInvariantSet_iff_forall_iterate, Set.mem_inter_iff, forall_and]

/-- `PaperLib.Dynamics.maxPositiveInvariantSet` distributes over indexed intersections of
constraint sets. -/
theorem maxPositiveInvariantSet_iInter {ι : Sort*} (g : X → X) (𝕏 : ι → Set X) :
    maxPositiveInvariantSet g (⋂ i, 𝕏 i) = ⋂ i, maxPositiveInvariantSet g (𝕏 i) := by
  ext x
  simp only [mem_maxPositiveInvariantSet_iff_forall_iterate, Set.mem_iInter]
  exact forall_comm

/-- If `𝕏` is already mapped into itself by `g`, then `maxPositiveInvariantSet g 𝕏 = 𝕏`. -/
theorem maxPositiveInvariantSet_eq_self_of_mapsTo {g : X → X} {𝕏 : Set X}
    (hmap : Set.MapsTo g 𝕏 𝕏) : maxPositiveInvariantSet g 𝕏 = 𝕏 :=
  Set.Subset.antisymm (maxPositiveInvariantSet_subset_init g 𝕏)
    (subset_maxPositiveInvariantSet_of_isPositiveInvariantSet
      (isPositiveInvariantSet_iff.mpr ⟨Set.Subset.rfl, hmap⟩))

end MaxPositiveInvariantBasic

/-! ### Topological and convex preservation and closed-loop affine rewriting -/

section StructuralPreservation

/-- Closedness of `PaperLib.Dynamics.maxPositiveInvariantSet g 𝕏` when `g` is continuous and
`𝕏` is closed. -/
theorem isClosed_maxPositiveInvariantSet {X : Type*} [TopologicalSpace X]
    {g : X → X} {𝕏 : Set X} (hg : Continuous g) (h𝕏 : IsClosed 𝕏) :
    IsClosed (maxPositiveInvariantSet g 𝕏) := by
  rw [maxPositiveInvariantSet_eq_iInter_preimage]
  exact isClosed_iInter fun k ↦ h𝕏.preimage (hg.iterate k)

/-- Compactness of `PaperLib.Dynamics.maxPositiveInvariantSet g 𝕏` in a `T2Space` when `g` is
continuous and `𝕏` is compact. -/
theorem isCompact_maxPositiveInvariantSet {X : Type*} [TopologicalSpace X] [T2Space X]
    {g : X → X} {𝕏 : Set X} (hg : Continuous g) (h𝕏 : IsCompact 𝕏) :
    IsCompact (maxPositiveInvariantSet g 𝕏) :=
  h𝕏.of_isClosed_subset (isClosed_maxPositiveInvariantSet hg h𝕏.isClosed)
    (maxPositiveInvariantSet_subset_init g 𝕏)

/-- Convexity of `PaperLib.Dynamics.maxPositiveInvariantSet (fun x ↦ Φ x + c) 𝕏` for any real
linear map `Φ : X →ₗ[ℝ] X`, offset `c : X`, and convex set `𝕏 : Set X`. -/
theorem convex_maxPositiveInvariantSet {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (Φ : X →ₗ[ℝ] X) (c : X) {𝕏 : Set X} (h𝕏 : Convex ℝ 𝕏) :
    Convex ℝ (maxPositiveInvariantSet (fun x ↦ Φ x + c) 𝕏) := by
  rw [maxPositiveInvariantSet_eq_iInter_preimage]
  refine convex_iInter fun k ↦ ?_
  induction k with
  | zero => exact h𝕏
  | succ k ih =>
    have hpre : ((fun x ↦ Φ x + c)^[k + 1]) ⁻¹' 𝕏 =
        Φ ⁻¹' ((fun y ↦ y + c) ⁻¹' (((fun x ↦ Φ x + c)^[k]) ⁻¹' 𝕏)) := rfl
    rw [hpre]
    exact (ih.translate_preimage_left c).linear_preimage Φ

/-- Algebraic rewriting of an affine closed-loop step
`A *ᵥ s + B *ᵥ (vStar + K *ᵥ (s - sStar))` over any ring `R` as
`(A + B * K) *ᵥ s + B *ᵥ (vStar - K *ᵥ sStar)`. -/
theorem affine_closedLoop_mulVec_eq {R n m : Type*} [Ring R] [Fintype n] [Fintype m]
    (A : Matrix n n R) (B : Matrix n m R) (K : Matrix m n R)
    (sStar : n → R) (vStar : m → R) (s : n → R) :
    A *ᵥ s + B *ᵥ (vStar + K *ᵥ (s - sStar)) =
      (A + B * K) *ᵥ s + B *ᵥ (vStar - K *ᵥ sStar) := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  abel

/-- Algebraic rewriting of an affine closed-loop step on `EuclideanSpace ℝ n` around
`(sStar, vStar)` as a linear map `(A + B * K).toEuclideanLin s` plus constant offset
`B.toEuclideanLin (vStar - K.toEuclideanLin sStar)`. -/
theorem affine_closedLoop_step_eq {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (sStar : EuclideanSpace ℝ n) (vStar : EuclideanSpace ℝ m) (s : EuclideanSpace ℝ n) :
    A.toEuclideanLin s + B.toEuclideanLin (vStar + K.toEuclideanLin (s - sStar)) =
      (A + B * K).toEuclideanLin s + B.toEuclideanLin (vStar - K.toEuclideanLin sStar) := by
  simp only [map_add, map_sub, LinearMap.add_apply, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  abel

/-- Compactness of the maximal positive invariant set of a compact constraint set `𝕏` under the
affine closed-loop step `s ↦ A s + B (vStar + K (s - sStar))` on `EuclideanSpace ℝ n`. -/
theorem isCompact_maxPositiveInvariantSet_affine_closedLoop {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (sStar : EuclideanSpace ℝ n) (vStar : EuclideanSpace ℝ m)
    {𝕏 : Set (EuclideanSpace ℝ n)} (h𝕏 : IsCompact 𝕏) :
    IsCompact (maxPositiveInvariantSet
      (fun s ↦ A.toEuclideanLin s + B.toEuclideanLin (vStar + K.toEuclideanLin (s - sStar)))
      𝕏) := by
  simp_rw [affine_closedLoop_step_eq]
  exact isCompact_maxPositiveInvariantSet
    ((A + B * K).toEuclideanLin.continuous_of_finiteDimensional.add continuous_const) h𝕏

/-- Convexity of the maximal positive invariant set of a convex constraint set `𝕏` under the
affine closed-loop step `s ↦ A s + B (vStar + K (s - sStar))` on `EuclideanSpace ℝ n`. -/
theorem convex_maxPositiveInvariantSet_affine_closedLoop {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (sStar : EuclideanSpace ℝ n) (vStar : EuclideanSpace ℝ m)
    {𝕏 : Set (EuclideanSpace ℝ n)} (h𝕏 : Convex ℝ 𝕏) :
    Convex ℝ (maxPositiveInvariantSet
      (fun s ↦ A.toEuclideanLin s + B.toEuclideanLin (vStar + K.toEuclideanLin (s - sStar)))
      𝕏) := by
  simp_rw [affine_closedLoop_step_eq]
  exact convex_maxPositiveInvariantSet (A + B * K).toEuclideanLin
    (B.toEuclideanLin (vStar - K.toEuclideanLin sStar)) h𝕏

end StructuralPreservation

/-! ### Concrete positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanFinTwoWitnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: for the contracting map `s ↦ (1 / 2 : ℝ) • s`
on the closed unit ball `Metric.closedBall 0 1`, the maximal positive invariant set equals
`Metric.closedBall 0 1` and is compact, convex, and nonempty. -/
theorem maxPositiveInvariantSet_contracting_fin_two :
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun s ↦ (1 / 2 : ℝ) • s
    let 𝕏 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    maxPositiveInvariantSet g 𝕏 = 𝕏 ∧
      IsCompact (maxPositiveInvariantSet g 𝕏) ∧
      Convex ℝ (maxPositiveInvariantSet g 𝕏) ∧
      (maxPositiveInvariantSet g 𝕏).Nonempty := by
  intro g 𝕏
  have hmap : Set.MapsTo g 𝕏 𝕏 := by
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right] at hs ⊢
    change ‖(1 / 2 : ℝ) • s‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have heq : maxPositiveInvariantSet g 𝕏 = 𝕏 := maxPositiveInvariantSet_eq_self_of_mapsTo hmap
  have hcomp : IsCompact (maxPositiveInvariantSet g 𝕏) :=
    isCompact_maxPositiveInvariantSet (continuous_const_smul (1 / 2 : ℝ)) (isCompact_closedBall 0 1)
  have hconv : Convex ℝ (maxPositiveInvariantSet g 𝕏) := by
    rw [heq]
    exact convex_closedBall 0 1
  have hne : (maxPositiveInvariantSet g 𝕏).Nonempty := by
    rw [heq]
    exact ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  exact ⟨heq, hcomp, hconv, hne⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: for the expanding map `s ↦ (2 : ℝ) • s` on
`Metric.closedBall 0 1`, the maximal positive invariant set collapses to `{0}`, every nonzero
point eventually leaves `Metric.closedBall 0 1`, and a concrete point inside
`Metric.closedBall 0 1 \ {0}` leaves the ball in one step. -/
theorem maxPositiveInvariantSet_expanding_fin_two :
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun s ↦ (2 : ℝ) • s
    let 𝕏 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    maxPositiveInvariantSet g 𝕏 = {0} ∧
      (∀ s : EuclideanSpace ℝ (Fin 2), s ≠ 0 → ∃ k : ℕ, g^[k] s ∉ 𝕏) ∧
      ∃ s₀ ∈ 𝕏, s₀ ∉ ({0} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        g s₀ ∉ 𝕏 ∧ s₀ ∉ maxPositiveInvariantSet g 𝕏 := by
  intro g 𝕏
  have hiter : ∀ (k : ℕ) (s : EuclideanSpace ℝ (Fin 2)), g^[k] s = (2 ^ k : ℝ) • s := by
    intro k s
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      change (2 : ℝ) • ((2 ^ k : ℝ) • s) = (2 ^ (k + 1) : ℝ) • s
      rw [smul_smul, pow_succ']
  have hleave : ∀ s : EuclideanSpace ℝ (Fin 2), s ≠ 0 → ∃ k : ℕ, g^[k] s ∉ 𝕏 := by
    intro s hs
    have hnorm : 0 < ‖s‖ := norm_pos_iff.mpr hs
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ‖s‖) one_lt_two
    refine ⟨k, fun hmem ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, hiter k s, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (by norm_num) k)] at hmem
    have hlt : 1 < (2 : ℝ) ^ k * ‖s‖ := (div_lt_iff₀ hnorm).mp hk
    linarith
  have heq : maxPositiveInvariantSet g 𝕏 = {0} := by
    refine Set.Subset.antisymm (fun s hs ↦ ?_) ?_
    · by_contra hne
      obtain ⟨k, hk⟩ := hleave s (Set.mem_singleton_iff.not.mp hne)
      exact hk (mem_maxPositiveInvariantSet_iff_forall_iterate.mp hs k)
    · rw [Set.singleton_subset_iff]
      exact mem_maxPositiveInvariantSet_of_fixed (Metric.mem_closedBall_self zero_le_one)
        (smul_zero (2 : ℝ))
  let s₀ : EuclideanSpace ℝ (Fin 2) := (3 / 4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  have hs₀_norm : ‖s₀‖ = 3 / 4 := by
    simp [s₀, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  have hs₀_mem : s₀ ∈ 𝕏 := by
    rw [Metric.mem_closedBall, dist_zero_right, hs₀_norm]
    norm_num
  have hs₀_ne : s₀ ∉ ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Set.mem_singleton_iff]
    intro h0
    have hn := congrArg norm h0
    rw [hs₀_norm, norm_zero] at hn
    norm_num at hn
  have hs₀_step : g s₀ ∉ 𝕏 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ¬ ‖(2 : ℝ) • s₀‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hs₀_norm]
    norm_num
  have hs₀_not_max : s₀ ∉ maxPositiveInvariantSet g 𝕏 := by
    rw [heq]
    exact hs₀_ne
  exact ⟨heq, hleave, s₀, hs₀_mem, hs₀_ne, hs₀_step, hs₀_not_max⟩

end EuclideanFinTwoWitnesses

end PaperLib.Dynamics
