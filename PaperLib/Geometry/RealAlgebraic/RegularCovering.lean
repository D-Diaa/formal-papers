module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.Analysis.Normed.Module.CoveringNumber

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Slice Regularity and Covering Numbers of Real Affine Varieties

This module formalizes generic affine-slice regularity (`MvPolynomial.slicePlane`,
`MvPolynomial.IsSliceRegularSet`) for subsets of `EuclideanSpace ℝ (Fin d)`, proves
slice-regularity and sharpness theorems for fundamental geometric families (the empty set, ambient
Euclidean space, finite point sets, arbitrary affine subspaces, and the unit circle in `ℝ²`),
records the covering-bound hypothesis predicate `MvPolynomial.ZhangKileelCoveringHypothesis` for
`(β, dV)`-regular sets (following Y. Zhang and J. Kileel, "Covering number of real algebraic
varieties and beyond: Improved bounds and applications", 2023) together with its logarithmic
metric-entropy corollary, and proves sharp ambient-dimension-free covering-number and
metric-entropy bounds for arbitrary affine subspaces intersected with Euclidean balls (`β = 1`).

## Main declarations

- `MvPolynomial.slicePlane`: the affine slice `{x ∈ ℝ^d | A *ᵥ x = b}` cut out by `k` linear
  equations, with `MvPolynomial.slicePlane_zero`, `MvPolynomial.isClosed_slicePlane`, and
  `MvPolynomial.convex_slicePlane`.
- `MvPolynomial.IsSliceRegularSet`: `(β, dV)`-slice-regularity in `EuclideanSpace ℝ (Fin d)`,
  bounding generic codimension-`(d - dL)` slice path-component counts by `β` when `d - dL ≤ dV`
  and requiring almost-everywhere empty generic slices when `dV < d - dL`, with monotonicity
  lemmas `MvPolynomial.IsSliceRegularSet.mono_beta` and `MvPolynomial.IsSliceRegularSet.mono_dim`.
- `MvPolynomial.isSliceRegularSet_empty`, `MvPolynomial.isSliceRegularSet_univ`,
  `MvPolynomial.isSliceRegularSet_of_finite`, `Set.Finite.isSliceRegularSet`,
  `MvPolynomial.isSliceRegularSet_singleton`, `MvPolynomial.isSliceRegularSet_affineSubspace`:
  slice-regularity theorems for standard geometric families.
- `MvPolynomial.isSliceRegularSet_unitCircle_fin_two`,
  `MvPolynomial.not_isSliceRegularSet_unitCircle_one_one`,
  `MvPolynomial.not_isSliceRegularSet_unitCircle_two_zero`: `(2, 1)`-regularity of the unit
  circle in `EuclideanSpace ℝ (Fin 2)` and sharpness counterexamples showing neither `β` nor `dV`
  can be lowered.
- `MvPolynomial.ZhangKileelCoveringHypothesis` and
  `MvPolynomial.ZhangKileelCoveringHypothesis.log_coveringNumber_le`: hypothesis predicate for the
  `(β, dV)`-slice-regular covering bound and its logarithmic form.
- `MvPolynomial.coveringNumber_affineSubspace_inter_closedBall_le_pow`,
  `MvPolynomial.log_coveringNumber_affineSubspace_inter_closedBall_le_mul_log`,
  `MvPolynomial.coveringNumber_affineSubspace_inter_closedBall_le`, and
  `MvPolynomial.log_coveringNumber_affineSubspace_inter_closedBall_le`: covering and
  metric-entropy bounds for `W ∩ closedBall 0 R` for any affine subspace `W` in
  `EuclideanSpace ℝ (Fin d)`, proved via orthogonal projection and volumetric ball packing.
-/

public section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Matrix

namespace MvPolynomial

/-! ### 1. Affine Slice Planes and `(β, dV)`-Slice-Regularity -/

/-- The affine slice plane `{x ∈ ℝ^d | A *ᵥ x = b}` in `EuclideanSpace ℝ (Fin d)` cut out by `k`
linear equations with coefficient matrix `A : Fin k → Fin d → ℝ` and right-hand side
`b : Fin k → ℝ`. -/
def slicePlane (k d : ℕ) (A : Fin k → Fin d → ℝ) (b : Fin k → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | Matrix.of A *ᵥ x.ofLp = b}

/-- Definitional unfolding of `MvPolynomial.slicePlane`. -/
theorem slicePlane_def (k d : ℕ) (A : Fin k → Fin d → ℝ) (b : Fin k → ℝ) :
    slicePlane k d A b = {x | Matrix.of A *ᵥ x.ofLp = b} := by
  rfl

/-- Membership characterization for `MvPolynomial.slicePlane`. -/
@[simp, grind =]
theorem mem_slicePlane_iff {k d : ℕ} {A : Fin k → Fin d → ℝ} {b : Fin k → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ slicePlane k d A b ↔ Matrix.of A *ᵥ x.ofLp = b := by
  rfl

/-- With `0` defining linear equations, the affine slice plane equals all of
`EuclideanSpace ℝ (Fin d)`. -/
@[simp]
theorem slicePlane_zero (d : ℕ) (A : Fin 0 → Fin d → ℝ) (b : Fin 0 → ℝ) :
    slicePlane 0 d A b = Set.univ := by
  ext x
  simp [Subsingleton.elim (Matrix.of A *ᵥ x.ofLp) b]

private def sliceLinearMap (k d : ℕ) (A : Fin k → Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin k → ℝ) :=
  (Matrix.mulVecLin (Matrix.of A)).comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap

private theorem continuous_mulVec_ofLp (k d : ℕ) :
    Continuous (fun p : ((Fin k → Fin d → ℝ) × (Fin k → ℝ)) × EuclideanSpace ℝ (Fin d) ↦
      Matrix.of p.1.1 *ᵥ p.2.ofLp) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous (fun p : ((Fin k → Fin d → ℝ) × (Fin k → ℝ)) × EuclideanSpace ℝ (Fin d) ↦
    ∑ j : Fin d, p.1.1 i j * p.2 j)
  fun_prop

/-- Every affine slice plane `slicePlane k d A b` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_slicePlane (k d : ℕ) (A : Fin k → Fin d → ℝ) (b : Fin k → ℝ) :
    IsClosed (slicePlane k d A b) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ Matrix.of A *ᵥ x.ofLp) :=
    (continuous_mulVec_ofLp k d).comp ((continuous_const (y := (A, b))).prodMk continuous_id)
  rw [slicePlane_def]
  exact isClosed_eq hcont continuous_const

/-- Every affine slice plane `slicePlane k d A b` is convex in `EuclideanSpace ℝ (Fin d)`. -/
theorem convex_slicePlane (k d : ℕ) (A : Fin k → Fin d → ℝ) (b : Fin k → ℝ) :
    Convex ℝ (slicePlane k d A b) := by
  rw [slicePlane_def]
  change Convex ℝ (sliceLinearMap k d A ⁻¹' {b})
  exact (convex_singleton b).linear_preimage (sliceLinearMap k d A)

/-- A subset `V ⊆ EuclideanSpace ℝ (Fin d)` is `(β, dV)`-slice-regular if, for every `dL ≤ d`,
generic codimension-`(d - dL)` affine slices of `V` have at most `β` path-connected components
when `d - dL ≤ dV` and are empty almost everywhere when `dV < d - dL`. -/
def IsSliceRegularSet (β dV : ℕ) {d : ℕ} (V : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ dL : ℕ, dL ≤ d → d - dL ≤ dV →
    ∀ᵐ p : (Fin (d - dL) → Fin d → ℝ) × (Fin (d - dL) → ℝ) ∂MeasureTheory.volume,
      ENat.card (ZerothHomotopy ↥(V ∩ slicePlane (d - dL) d p.1 p.2)) ≤ (β : ℕ∞)) ∧
  (∀ dL : ℕ, dL ≤ d → dV < d - dL →
    ∀ᵐ p : (Fin (d - dL) → Fin d → ℝ) × (Fin (d - dL) → ℝ) ∂MeasureTheory.volume,
      V ∩ slicePlane (d - dL) d p.1 p.2 = ∅)

/-- Definitional unfolding of `MvPolynomial.IsSliceRegularSet`. -/
theorem isSliceRegularSet_def (β dV : ℕ) {d : ℕ} (V : Set (EuclideanSpace ℝ (Fin d))) :
    IsSliceRegularSet β dV V ↔
      (∀ dL : ℕ, dL ≤ d → d - dL ≤ dV →
        ∀ᵐ p : (Fin (d - dL) → Fin d → ℝ) × (Fin (d - dL) → ℝ) ∂MeasureTheory.volume,
          ENat.card (ZerothHomotopy ↥(V ∩ slicePlane (d - dL) d p.1 p.2)) ≤ (β : ℕ∞)) ∧
      (∀ dL : ℕ, dL ≤ d → dV < d - dL →
        ∀ᵐ p : (Fin (d - dL) → Fin d → ℝ) × (Fin (d - dL) → ℝ) ∂MeasureTheory.volume,
          V ∩ slicePlane (d - dL) d p.1 p.2 = ∅) := by
  rfl

/-- Characterization of `MvPolynomial.IsSliceRegularSet`. -/
theorem isSliceRegularSet_iff (β dV : ℕ) {d : ℕ} (V : Set (EuclideanSpace ℝ (Fin d))) :
    IsSliceRegularSet β dV V ↔
      (∀ dL : ℕ, dL ≤ d → d - dL ≤ dV →
        ∀ᵐ p : (Fin (d - dL) → Fin d → ℝ) × (Fin (d - dL) → ℝ) ∂MeasureTheory.volume,
          ENat.card (ZerothHomotopy ↥(V ∩ slicePlane (d - dL) d p.1 p.2)) ≤ (β : ℕ∞)) ∧
      (∀ dL : ℕ, dL ≤ d → dV < d - dL →
        ∀ᵐ p : (Fin (d - dL) → Fin d → ℝ) × (Fin (d - dL) → ℝ) ∂MeasureTheory.volume,
          V ∩ slicePlane (d - dL) d p.1 p.2 = ∅) := by
  rfl

private theorem card_zerothHomotopy_eq_zero_of_eq_empty {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : S = ∅) :
    ENat.card (ZerothHomotopy ↥S) = 0 := by
  subst hS
  exact (ENat.card_eq_zero_iff_empty _).mpr ⟨Quot.ind fun x ↦ x.2⟩

private theorem card_zerothHomotopy_le_encard {X : Type*} [TopologicalSpace X] (S : Set X) :
    ENat.card (ZerothHomotopy ↥S) ≤ S.encard := by
  classical
  have hsurj : Function.Surjective (Quot.mk _ : ↥S → ZerothHomotopy ↥S) := Quot.mk_surjective
  have hinj : Function.Injective (Function.surjInv hsurj) :=
    Function.injective_surjInv hsurj
  rw [← ENat.card_coe_set_eq S]
  exact ENat.card_le_card_of_injective hinj

private theorem card_zerothHomotopy_le_one_of_isPathConnected {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsPathConnected S) :
    ENat.card (ZerothHomotopy ↥S) ≤ 1 := by
  have : PathConnectedSpace ↥S := isPathConnected_iff_pathConnectedSpace.mp hS
  have : Subsingleton (ZerothHomotopy ↥S) :=
    ⟨Quot.ind fun x ↦ Quot.ind fun y ↦ Quot.sound (PathConnectedSpace.joined x y)⟩
  exact ENat.card_le_one

private theorem card_zerothHomotopy_le_one_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {S : Set E} (hS : Convex ℝ S) :
    ENat.card (ZerothHomotopy ↥S) ≤ 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [card_zerothHomotopy_eq_zero_of_eq_empty rfl]
  · exact card_zerothHomotopy_le_one_of_isPathConnected (hS.isPathConnected hne)

/-- Monotonicity of `IsSliceRegularSet` in the component-count bound `β`. -/
theorem IsSliceRegularSet.mono_beta {β₁ β₂ dV d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hβ : β₁ ≤ β₂) (hV : IsSliceRegularSet β₁ dV V) :
    IsSliceRegularSet β₂ dV V :=
  ⟨fun dL hdL hcodim ↦ (hV.1 dL hdL hcodim).mono fun _ hp ↦ hp.trans (Nat.cast_le.mpr hβ), hV.2⟩

/-- Monotonicity of `IsSliceRegularSet` in the slice-dimension threshold `dV`. -/
theorem IsSliceRegularSet.mono_dim {β dV₁ dV₂ d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hdV : dV₁ ≤ dV₂) (hV : IsSliceRegularSet β dV₁ V) :
    IsSliceRegularSet β dV₂ V := by
  refine ⟨fun dL hdL hcodim ↦ ?_, fun dL hdL hgt ↦ hV.2 dL hdL (lt_of_le_of_lt hdV hgt)⟩
  by_cases hle : d - dL ≤ dV₁
  · exact hV.1 dL hdL hle
  · refine (hV.2 dL hdL (Nat.lt_of_not_le hle)).mono fun p hp ↦ ?_
    simp [card_zerothHomotopy_eq_zero_of_eq_empty hp]

/-! ### 2. Unconditional Slice-Regularity Theorems -/

/-- The empty set in `EuclideanSpace ℝ (Fin d)` is `(β, dV)`-slice-regular for all `β, dV : ℕ`. -/
theorem isSliceRegularSet_empty (β dV d : ℕ) :
    IsSliceRegularSet β dV (∅ : Set (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨fun dL _ _ ↦ Filter.Eventually.of_forall fun p ↦ ?_,
    fun dL _ _ ↦ Filter.Eventually.of_forall fun p ↦ by simp⟩
  have hS : (∅ : Set (EuclideanSpace ℝ (Fin d))) ∩ slicePlane (d - dL) d p.1 p.2 = ∅ := by simp
  simp [card_zerothHomotopy_eq_zero_of_eq_empty hS]

/-- Ambient Euclidean space `EuclideanSpace ℝ (Fin d)` is `(1, d)`-slice-regular. -/
theorem isSliceRegularSet_univ (d : ℕ) :
    IsSliceRegularSet 1 d (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨fun dL _ _ ↦ Filter.Eventually.of_forall fun p ↦ ?_, fun dL _ hgt ↦ by omega⟩
  rw [Set.univ_inter]
  exact card_zerothHomotopy_le_one_of_convex (convex_slicePlane (d - dL) d p.1 p.2)

private theorem volume_slice_compact_eq_zero_of_slice_ae_zero {k d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hslice : ∀ᵐ A : Fin k → Fin d → ℝ ∂MeasureTheory.volume,
      MeasureTheory.volume {b : Fin k → ℝ | (K ∩ slicePlane k d A b).Nonempty} = 0) :
    MeasureTheory.volume
      {p : (Fin k → Fin d → ℝ) × (Fin k → ℝ) | (K ∩ slicePlane k d p.1 p.2).Nonempty} = 0 := by
  let S : Set ((Fin k → Fin d → ℝ) × (Fin k → ℝ)) :=
    {p | (K ∩ slicePlane k d p.1 p.2).Nonempty}
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let Z : Set (((Fin k → Fin d → ℝ) × (Fin k → ℝ)) × ↥K) :=
    {q | Matrix.of q.1.1 *ᵥ q.2.1.ofLp = q.1.2}
  have hZ_closed : IsClosed Z :=
    isClosed_eq
      ((continuous_mulVec_ofLp k d).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      (continuous_snd.comp continuous_fst)
  have hS_eq : S = Prod.fst '' Z := by
    ext p
    simp [S, Z, Set.Nonempty]
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact (isClosedMap_fst_of_compactSpace _ hZ_closed).measurableSet
  change MeasureTheory.volume S = 0
  rw [MeasureTheory.Measure.volume_eq_prod]
  exact MeasureTheory.Measure.measure_prod_null_of_ae_null hS_meas hslice

private theorem volume_singleton_fin_fun_eq_zero {k : ℕ} (hk : 0 < k) (c : Fin k → ℝ) :
    MeasureTheory.volume ({c} : Set (Fin k → ℝ)) = 0 := by
  have hne : (⊥ : Submodule ℝ (Fin k → ℝ)) ≠ ⊤ := by
    intro h
    have hfin : Module.finrank ℝ (⊥ : Submodule ℝ (Fin k → ℝ)) =
        Module.finrank ℝ (⊤ : Submodule ℝ (Fin k → ℝ)) := by rw [h]
    simp only [finrank_bot, finrank_top, Module.finrank_fin_fun] at hfin
    omega
  have hbot : MeasureTheory.volume ((⊥ : Submodule ℝ (Fin k → ℝ)) : Set (Fin k → ℝ)) = 0 :=
    MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _ hne
  have hsub : ({c} : Set (Fin k → ℝ)) ⊆
      (fun x ↦ x + -c) ⁻¹' ((⊥ : Submodule ℝ (Fin k → ℝ)) : Set (Fin k → ℝ)) := by
    rintro x rfl
    simp
  refine measure_mono_null hsub ?_
  rwa [MeasureTheory.measure_preimage_add_right]

/-- Every finite subset `V ⊆ EuclideanSpace ℝ (Fin d)` is `(V.ncard, 0)`-slice-regular. -/
theorem isSliceRegularSet_of_finite {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : V.Finite) :
    IsSliceRegularSet V.ncard 0 V := by
  refine ⟨fun dL _ _ ↦ Filter.Eventually.of_forall fun p ↦ ?_, fun dL _ hk ↦ ?_⟩
  · calc ENat.card (ZerothHomotopy ↥(V ∩ slicePlane (d - dL) d p.1 p.2))
        ≤ (V ∩ slicePlane (d - dL) d p.1 p.2).encard := card_zerothHomotopy_le_encard _
      _ ≤ V.encard := Set.encard_le_encard Set.inter_subset_left
      _ = (V.ncard : ℕ∞) := hV.cast_ncard_eq.symm
  · rw [Filter.eventually_iff_exists_mem]
    refine ⟨{p | (V ∩ slicePlane (d - dL) d p.1 p.2).Nonempty}ᶜ, ?_, fun _ hp ↦
      Set.not_nonempty_iff_eq_empty.mp hp⟩
    rw [MeasureTheory.mem_ae_iff, compl_compl]
    exact volume_slice_compact_eq_zero_of_slice_ae_zero hV.isCompact
      (Filter.Eventually.of_forall fun A ↦ by
        have hsub : {b : Fin (d - dL) → ℝ | (V ∩ slicePlane (d - dL) d A b).Nonempty} ⊆
            ⋃ v ∈ V, {Matrix.of A *ᵥ v.ofLp} := by
          intro b ⟨v, hvV, hvb⟩
          exact Set.mem_biUnion hvV (mem_slicePlane_iff.mp hvb).symm
        exact measure_mono_null hsub
          ((MeasureTheory.measure_biUnion_null_iff hV.countable).mpr fun v _ ↦
            volume_singleton_fin_fun_eq_zero hk _))

/-- Every singleton `{x}` in `EuclideanSpace ℝ (Fin d)` is `(1, 0)`-slice-regular. -/
theorem isSliceRegularSet_singleton {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    IsSliceRegularSet 1 0 ({x} : Set (EuclideanSpace ℝ (Fin d))) := by
  simpa using isSliceRegularSet_of_finite (Set.finite_singleton x)

/-- Every affine subspace `W` of `EuclideanSpace ℝ (Fin d)` of direction dimension
`m = Module.finrank ℝ W.direction` is `(1, m)`-slice-regular. -/
theorem isSliceRegularSet_affineSubspace {d : ℕ}
    (W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    IsSliceRegularSet 1 (Module.finrank ℝ W.direction)
      (W : Set (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨fun dL _ _ ↦ Filter.Eventually.of_forall fun p ↦
    card_zerothHomotopy_le_one_of_convex
      (W.convex.inter (convex_slicePlane (d - dL) d p.1 p.2)),
    fun dL _ hm_lt ↦ ?_⟩
  rcases (W : Set (EuclideanSpace ℝ (Fin d))).eq_empty_or_nonempty with hW_emp | ⟨x₀, hx₀⟩
  · exact Filter.Eventually.of_forall fun p ↦ by simp [hW_emp]
  · rw [Filter.eventually_iff_exists_mem]
    refine ⟨{p | ((W : Set _) ∩ slicePlane (d - dL) d p.1 p.2).Nonempty}ᶜ, ?_,
      fun _ hp ↦ Set.not_nonempty_iff_eq_empty.mp hp⟩
    rw [MeasureTheory.mem_ae_iff, compl_compl]
    have hcov : {p : (Fin (d - dL) → Fin d → ℝ) × (Fin (d - dL) → ℝ) |
        ((W : Set _) ∩ slicePlane (d - dL) d p.1 p.2).Nonempty} ⊆
        ⋃ N : ℕ, {p | (((W : Set _) ∩ Metric.closedBall 0 N) ∩
          slicePlane (d - dL) d p.1 p.2).Nonempty} := by
      intro p ⟨x, hxW, hxp⟩
      obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      refine Set.mem_iUnion.mpr ⟨N, x, ⟨hxW, ?_⟩, hxp⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hN
    refine measure_mono_null hcov (MeasureTheory.measure_iUnion_null fun N ↦ ?_)
    have hK_compact :
        IsCompact ((W : Set _) ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) N) :=
      (isCompact_closedBall 0 N).inter_left W.isClosed_of_finiteDimensional
    refine volume_slice_compact_eq_zero_of_slice_ae_zero hK_compact
      (Filter.Eventually.of_forall fun A ↦ ?_)
    let L := sliceLinearMap (d - dL) d A
    let U : Submodule ℝ (Fin (d - dL) → ℝ) := W.direction.map L
    have hU_ne_top : U ≠ ⊤ := by
      intro htop
      have hle : Module.finrank ℝ U ≤ Module.finrank ℝ W.direction :=
        W.direction.finrank_map_le L
      have htop_rk : Module.finrank ℝ U = d - dL := by
        rw [htop, finrank_top, Module.finrank_fin_fun]
      omega
    have hU_null : MeasureTheory.volume (U : Set (Fin (d - dL) → ℝ)) = 0 :=
      MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume U hU_ne_top
    have hsub : {b : Fin (d - dL) → ℝ |
        (((W : Set _) ∩ Metric.closedBall 0 N) ∩ slicePlane (d - dL) d A b).Nonempty} ⊆
        (fun b ↦ b + -L x₀) ⁻¹' (U : Set (Fin (d - dL) → ℝ)) := by
      intro b ⟨x, ⟨hxW, _⟩, hxb⟩
      have hmem : x -ᵥ x₀ ∈ W.direction := AffineSubspace.vsub_mem_direction hxW hx₀
      have hLx : L x = b := mem_slicePlane_iff.mp hxb
      change b + -L x₀ ∈ U
      rw [← hLx, ← sub_eq_add_neg, ← map_sub]
      exact ⟨x - x₀, hmem, rfl⟩
    refine measure_mono_null hsub ?_
    rwa [MeasureTheory.measure_preimage_add_right]

/-! ### 3. Unit Circle `(2, 1)`-Regularity and Sharpness Counterexamples -/

private theorem eq_or_eq_of_circle_line_left {α β c u₀ u₁ v₀ v₁ w₀ w₁ : ℝ} (hα : α ≠ 0)
    (huS : u₀ ^ 2 + u₁ ^ 2 = 1) (huL : α * u₀ + β * u₁ = c)
    (hvS : v₀ ^ 2 + v₁ ^ 2 = 1) (hvL : α * v₀ + β * v₁ = c)
    (hwS : w₀ ^ 2 + w₁ ^ 2 = 1) (hwL : α * w₀ + β * w₁ = c) :
    (u₀ = v₀ ∧ u₁ = v₁) ∨ (u₀ = w₀ ∧ u₁ = w₁) ∨ (v₀ = w₀ ∧ v₁ = w₁) := by
  have coord_eq : ∀ {x₀ x₁ y₀ y₁ : ℝ}, α * x₀ + β * x₁ = c → α * y₀ + β * y₁ = c →
      x₁ = y₁ → x₀ = y₀ := by
    intro x₀ x₁ y₀ y₁ hx hy h₁
    subst h₁
    apply mul_left_cancel₀ hα
    linarith
  by_cases huv : u₁ = v₁
  · exact Or.inl ⟨coord_eq huL hvL huv, huv⟩
  by_cases huw : u₁ = w₁
  · exact Or.inr (Or.inl ⟨coord_eq huL hwL huw, huw⟩)
  right; right
  have hquad : ∀ {x₀ x₁ : ℝ}, x₀ ^ 2 + x₁ ^ 2 = 1 → α * x₀ + β * x₁ = c →
      (c - β * x₁) ^ 2 + α ^ 2 * x₁ ^ 2 = α ^ 2 := by
    intro x₀ x₁ hS hL
    have h1 : α * x₀ = c - β * x₁ := by linarith
    calc (c - β * x₁) ^ 2 + α ^ 2 * x₁ ^ 2
        = (α * x₀) ^ 2 + α ^ 2 * x₁ ^ 2 := by rw [h1]
      _ = α ^ 2 * (x₀ ^ 2 + x₁ ^ 2) := by ring
      _ = α ^ 2 := by rw [hS, mul_one]
  have hqu := hquad huS huL
  have hqv := hquad hvS hvL
  have hqw := hquad hwS hwL
  have hsum_uv : (α ^ 2 + β ^ 2) * (u₁ + v₁) - 2 * β * c = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr huv)
    linarith [show (u₁ - v₁) * ((α ^ 2 + β ^ 2) * (u₁ + v₁) - 2 * β * c) =
      ((c - β * u₁) ^ 2 + α ^ 2 * u₁ ^ 2) - ((c - β * v₁) ^ 2 + α ^ 2 * v₁ ^ 2) by ring]
  have hsum_uw : (α ^ 2 + β ^ 2) * (u₁ + w₁) - 2 * β * c = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr huw)
    linarith [show (u₁ - w₁) * ((α ^ 2 + β ^ 2) * (u₁ + w₁) - 2 * β * c) =
      ((c - β * u₁) ^ 2 + α ^ 2 * u₁ ^ 2) - ((c - β * w₁) ^ 2 + α ^ 2 * w₁ ^ 2) by ring]
  have hvw₁ : v₁ = w₁ := by
    have hpos : 0 < α ^ 2 + β ^ 2 := by positivity
    have hdiff : (α ^ 2 + β ^ 2) * (v₁ - w₁) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hpos.ne')
  exact ⟨coord_eq hvL hwL hvw₁, hvw₁⟩

private theorem encard_le_two_of_forall_three {α : Type*} {T : Set α}
    (h3 : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x = y ∨ x = z ∨ y = z) :
    T.encard ≤ 2 := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  by_cases hsub1 : T ⊆ {x}
  · exact (Set.encard_le_encard hsub1).trans (by simp)
  obtain ⟨y, hyT, hyx⟩ := Set.not_subset.mp hsub1
  have hxy : x ≠ y := fun h ↦ hyx (by simp [h.symm])
  have hsub2 : T ⊆ {x, y} := by
    intro z hzT
    rcases h3 x hx y hyT z hzT with h | rfl | rfl
    · exact absurd h hxy
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine (Set.encard_le_encard hsub2).trans ((Set.encard_insert_le {y} x).trans ?_)
  simp only [Set.encard_singleton]
  norm_num

private theorem mem_unitCircle_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  constructor
  · intro hx
    nlinarith
  · intro hsq
    have hle : ‖x‖ ^ 2 = 1 ^ 2 := by linarith
    have hnn : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith [sq_eq_sq₀ hnn zero_le_one]

private theorem mem_slicePlane_one_two_iff {A : Fin 1 → Fin 2 → ℝ} {b : Fin 1 → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ slicePlane 1 2 A b ↔ A 0 0 * x 0 + A 0 1 * x 1 = b 0 := by
  rw [mem_slicePlane_iff]
  constructor
  · intro h
    have h0 := congr_fun h 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  · intro h
    ext i
    fin_cases i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h

/-- The unit circle `Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin 2)` is
`(2, 1)`-slice-regular. -/
theorem isSliceRegularSet_unitCircle_fin_two :
    IsSliceRegularSet 2 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  refine ⟨fun dL hdL hcodim ↦ ?_, fun dL hdL hgt ↦ ?_⟩
  · match dL with
    | 0 => omega
    | 2 =>
      refine Filter.Eventually.of_forall fun p ↦ ?_
      change ENat.card (ZerothHomotopy ↥(S ∩ slicePlane 0 2 p.1 p.2)) ≤ 2
      rw [slicePlane_zero, Set.inter_univ]
      have hrk : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        norm_num
      exact (card_zerothHomotopy_le_one_of_isPathConnected
        (isPathConnected_sphere hrk 0 zero_le_one)).trans (by norm_num)
    | 1 =>
      change ∀ᵐ p : (Fin 1 → Fin 2 → ℝ) × (Fin 1 → ℝ) ∂MeasureTheory.volume,
        ENat.card (ZerothHomotopy ↥(S ∩ slicePlane 1 2 p.1 p.2)) ≤ 2
      have hae : ∀ᵐ p : (Fin 1 → Fin 2 → ℝ) × (Fin 1 → ℝ) ∂MeasureTheory.volume, p.1 0 ≠ 0 := by
        rw [Filter.eventually_iff_exists_mem]
        refine ⟨({(0 : Fin 1 → Fin 2 → ℝ)} ×ˢ Set.univ)ᶜ, ?_, ?_⟩
        · rw [MeasureTheory.mem_ae_iff, compl_compl, MeasureTheory.Measure.volume_eq_prod,
            MeasureTheory.Measure.prod_prod]
          have hne : (⊥ : Submodule ℝ (Fin 1 → Fin 2 → ℝ)) ≠ ⊤ := by
            intro h
            have hfin : Module.finrank ℝ (⊥ : Submodule ℝ (Fin 1 → Fin 2 → ℝ)) =
                Module.finrank ℝ (⊤ : Submodule ℝ (Fin 1 → Fin 2 → ℝ)) := by rw [h]
            simp only [finrank_bot, finrank_top, Module.finrank_pi_fintype,
              Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul] at hfin
            omega
          have h0 : MeasureTheory.volume ({(0 : Fin 1 → Fin 2 → ℝ)} : Set _) = 0 :=
            MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume
              (⊥ : Submodule ℝ (Fin 1 → Fin 2 → ℝ)) hne
          simp [h0]
        · intro p hp h0
          apply hp
          refine ⟨?_, trivial⟩
          ext i j
          fin_cases i
          exact congr_fun h0 j
      refine hae.mono fun p hp ↦ (card_zerothHomotopy_le_encard _).trans ?_
      refine encard_le_two_of_forall_three fun u hu v hv w hw ↦ ?_
      have huS := mem_unitCircle_iff.mp hu.1
      have hvS := mem_unitCircle_iff.mp hv.1
      have hwS := mem_unitCircle_iff.mp hw.1
      have huL := mem_slicePlane_one_two_iff.mp hu.2
      have hvL := mem_slicePlane_one_two_iff.mp hv.2
      have hwL := mem_slicePlane_one_two_iff.mp hw.2
      have hnz : p.1 0 0 ≠ 0 ∨ p.1 0 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hp
        ext j
        fin_cases j <;> simp [h.1, h.2]
      have ext2 : ∀ {x y : EuclideanSpace ℝ (Fin 2)}, x 0 = y 0 → x 1 = y 1 → x = y := by
        intro x y h0 h1
        ext j
        fin_cases j <;> assumption
      rcases hnz with hα | hβ
      · rcases eq_or_eq_of_circle_line_left hα huS huL hvS hvL hwS hwL with
          ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
        · exact Or.inl (ext2 h0 h1)
        · exact Or.inr (Or.inl (ext2 h0 h1))
        · exact Or.inr (Or.inr (ext2 h0 h1))
      · rcases eq_or_eq_of_circle_line_left hβ
          (by linarith : u 1 ^ 2 + u 0 ^ 2 = 1)
          (by linarith : p.1 0 1 * u 1 + p.1 0 0 * u 0 = p.2 0)
          (by linarith : v 1 ^ 2 + v 0 ^ 2 = 1)
          (by linarith : p.1 0 1 * v 1 + p.1 0 0 * v 0 = p.2 0)
          (by linarith : w 1 ^ 2 + w 0 ^ 2 = 1)
          (by linarith : p.1 0 1 * w 1 + p.1 0 0 * w 0 = p.2 0)
          with ⟨h1, h0⟩ | ⟨h1, h0⟩ | ⟨h1, h0⟩
        · exact Or.inl (ext2 h0 h1)
        · exact Or.inr (Or.inl (ext2 h0 h1))
        · exact Or.inr (Or.inr (ext2 h0 h1))
    | dL + 3 => omega
  · match dL with
    | 0 =>
      change ∀ᵐ p : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → ℝ) ∂MeasureTheory.volume,
        S ∩ slicePlane 2 2 p.1 p.2 = ∅
      rw [Filter.eventually_iff_exists_mem]
      refine ⟨{p | (S ∩ slicePlane 2 2 p.1 p.2).Nonempty}ᶜ, ?_,
        fun _ hp ↦ Set.not_nonempty_iff_eq_empty.mp hp⟩
      rw [MeasureTheory.mem_ae_iff, compl_compl]
      refine volume_slice_compact_eq_zero_of_slice_ae_zero (isCompact_sphere 0 1)
        (Filter.Eventually.of_forall fun A ↦ ?_)
      have hsub : {b : Fin 2 → ℝ | (S ∩ slicePlane 2 2 A b).Nonempty} ⊆
          Matrix.mulVecLin (Matrix.of A) '' ((WithLp.toLp 2) ⁻¹' S) := by
        intro b ⟨x, hxS, hxb⟩
        exact ⟨x.ofLp, hxS, mem_slicePlane_iff.mp hxb⟩
      have hvolS0 : MeasureTheory.volume ((WithLp.toLp 2 : (Fin 2 → ℝ) → _) ⁻¹' S) = 0 := by
        rw [(PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
          (isCompact_sphere 0 1).measurableSet.nullMeasurableSet]
        exact MeasureTheory.Measure.addHaar_sphere MeasureTheory.volume
          (0 : EuclideanSpace ℝ (Fin 2)) 1
      refine measure_mono_null hsub ?_
      rw [MeasureTheory.Measure.addHaar_image_linearMap MeasureTheory.volume
        (Matrix.mulVecLin (Matrix.of A)) ((WithLp.toLp 2) ⁻¹' S), hvolS0, mul_zero]
    | dL + 1 => omega

private def transverseBoxUnitCircle : Set ((Fin 1 → Fin 2 → ℝ) × (Fin 1 → ℝ)) :=
  {p | 1 / 2 < p.1 0 0 ∧ |p.1 0 1| < 1 / 4 ∧ |p.2 0| < 1 / 4}

private theorem volume_transverseBoxUnitCircle_ne_zero :
    MeasureTheory.volume transverseBoxUnitCircle ≠ 0 := by
  let frow : Fin 2 → Set ℝ := fun j ↦
    if j = 0 then Set.Ioo (1 / 2 : ℝ) 2 else Set.Ioo (-1 / 4 : ℝ) (1 / 4)
  let Abox : Set (Fin 1 → Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.univ.pi frow
  let bbox : Set (Fin 1 → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo (-1 / 4 : ℝ) (1 / 4)
  have hsub : Abox ×ˢ bbox ⊆ transverseBoxUnitCircle := by
    rintro ⟨A, b⟩ ⟨hA, hb⟩
    have hA0 := hA 0 trivial 0 trivial
    have hA1 := hA 0 trivial 1 trivial
    have hb0 := hb 0 trivial
    simp only [frow, Fin.isValue, ↓reduceIte, Set.mem_Ioo,
      show (1 : Fin 2) ≠ 0 by decide] at hA0 hA1 hb0
    exact ⟨hA0.1, abs_lt.mpr ⟨by linarith [hA1.1], hA1.2⟩,
      abs_lt.mpr ⟨by linarith [hb0.1], hb0.2⟩⟩
  have hfvol : MeasureTheory.volume (Set.univ.pi frow) =
      ENNReal.ofReal (2 - 1 / 2) * ENNReal.ofReal (1 / 4 - (-1 / 4)) := by
    rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_two]
    simp [frow, Real.volume_Ioo]
  have hAvol : MeasureTheory.volume Abox =
      ENNReal.ofReal (2 - 1 / 2) * ENNReal.ofReal (1 / 4 - (-1 / 4)) := by
    rw [show Abox = Set.univ.pi fun _ ↦ Set.univ.pi frow from rfl,
      MeasureTheory.volume_pi_pi, Fin.prod_univ_one, hfvol]
  have hbvol : MeasureTheory.volume bbox = ENNReal.ofReal (1 / 4 - (-1 / 4)) := by
    rw [show bbox = Set.univ.pi fun _ ↦ Set.Ioo (-1 / 4 : ℝ) (1 / 4) from rfl,
      MeasureTheory.volume_pi_pi, Fin.prod_univ_one, Real.volume_Ioo]
  have hpos : 0 < MeasureTheory.volume (Abox ×ˢ bbox) := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, hAvol, hbvol]
    exact ENNReal.mul_pos (ENNReal.mul_pos (by norm_num) (by norm_num)).ne' (by norm_num)
  exact (hpos.trans_le (measure_mono hsub)).ne'

private theorem two_le_card_zerothHomotopy_unitCircle_of_mem_box
    {p : (Fin 1 → Fin 2 → ℝ) × (Fin 1 → ℝ)} (hp : p ∈ transverseBoxUnitCircle) :
    let T := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ slicePlane 1 2 p.1 p.2
    T.Nonempty ∧ 2 ≤ ENat.card (ZerothHomotopy ↥T) := by
  intro T
  obtain ⟨hα_gt, hβ_abs, hc_abs⟩ := hp
  set α := p.1 0 0
  set β := p.1 0 1
  set c := p.2 0
  have hα_pos : 0 < α := by linarith
  have hc_div_sq : (c / α) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (pow_pos hα_pos 2)]
    have hc_sq : c ^ 2 < (1 / 4) ^ 2 := by
      rw [sq_lt_sq]
      simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] using hc_abs
    have hα_sq : (1 / 2) ^ 2 < α ^ 2 := by
      rw [sq_lt_sq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hα_pos]
      exact hα_gt
    nlinarith
  let g : ℝ → ℝ := fun t ↦ ((c - β * t) / α) ^ 2 + t ^ 2 - 1
  have hg_cont : Continuous g := by fun_prop
  have hg0 : g 0 < 0 := by
    simp only [g, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    linarith
  have hg1 : 0 ≤ g 1 := by
    simp only [g, mul_one, one_pow, add_sub_cancel_right]
    positivity
  have hgm1 : 0 ≤ g (-1) := by
    simp only [g]
    have : (-1 : ℝ) ^ 2 - 1 = 0 := by norm_num
    linarith [sq_nonneg ((c - β * (-1)) / α)]
  obtain ⟨tp, htp_mem, htp_eq⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, g t = 0 :=
    intermediate_value_Icc zero_le_one hg_cont.continuousOn ⟨hg0.le, hg1⟩
  obtain ⟨tn, htn_mem, htn_eq⟩ : ∃ t ∈ Set.Icc (-1 : ℝ) 0, g t = 0 :=
    intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 0) hg_cont.continuousOn ⟨hg0.le, hgm1⟩
  have htp_pos : 0 < tp := lt_of_le_of_ne htp_mem.1 fun h ↦ by subst h; linarith
  have htn_neg : tn < 0 := lt_of_le_of_ne htn_mem.2 fun h ↦ by subst h; linarith
  let mkPt : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 fun j ↦ if j = 0 then (c - β * t) / α else t
  have hmk_mem : ∀ {t : ℝ}, g t = 0 → mkPt t ∈ T := by
    intro t hgt
    have h0 : (mkPt t) 0 = (c - β * t) / α := rfl
    have h1 : (mkPt t) 1 = t := rfl
    refine ⟨mem_unitCircle_iff.mpr ?_, mem_slicePlane_one_two_iff.mpr ?_⟩
    · rw [h0, h1]; linarith
    · rw [h0, h1, mul_div_cancel₀ _ hα_pos.ne']; ring
  have hxp : mkPt tp ∈ T := hmk_mem htp_eq
  have hxn : mkPt tn ∈ T := hmk_mem htn_eq
  refine ⟨⟨mkPt tp, hxp⟩, ?_⟩
  have hnot_joined : ¬ Joined (⟨mkPt tn, hxn⟩ : ↥T) ⟨mkPt tp, hxp⟩ := by
    rintro ⟨γ⟩
    let φ : unitInterval → ℝ := fun τ ↦ (γ τ).1 1
    have hφ_cont : Continuous φ :=
      (PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp γ.continuous)
    have hφ0 : φ 0 = tn := by simp [φ, mkPt]
    have hφ1 : φ 1 = tp := by simp [φ, mkPt]
    obtain ⟨τ₀, _, hτ₀⟩ : ∃ τ ∈ Set.Icc (0 : unitInterval) 1, φ τ = 0 :=
      intermediate_value_Icc (by simp) hφ_cont.continuousOn
        ⟨by rw [hφ0]; exact htn_neg.le, by rw [hφ1]; exact htp_pos.le⟩
    let z := (γ τ₀).1
    have hzS : z 0 ^ 2 + z 1 ^ 2 = 1 := mem_unitCircle_iff.mp (γ τ₀).2.1
    have hzL : α * z 0 + β * z 1 = c := mem_slicePlane_one_two_iff.mp (γ τ₀).2.2
    have hz1 : z 1 = 0 := hτ₀
    have hz0 : z 0 = c / α := by
      rw [hz1, mul_zero, add_zero] at hzL
      exact eq_div_of_mul_eq hα_pos.ne' (by linarith)
    rw [hz0, hz1] at hzS
    have hsq1 : (c / α) ^ 2 = 1 := by linarith
    linarith
  have hne_quot : (Quotient.mk (pathSetoid ↥T) ⟨mkPt tn, hxn⟩ : ZerothHomotopy ↥T) ≠
      Quotient.mk (pathSetoid ↥T) ⟨mkPt tp, hxp⟩ := by
    intro heq
    exact hnot_joined (Quotient.exact heq)
  by_contra hlt
  push Not at hlt
  have hle1 : ENat.card (ZerothHomotopy ↥T) ≤ 1 := Order.le_of_lt_add_one hlt
  have hsub : Subsingleton (ZerothHomotopy ↥T) := (ENat.card_le_one_iff_subsingleton _).mp hle1
  exact hne_quot (@Subsingleton.elim _ hsub _ _)

/-- Sharpness in `β`: the unit circle in `EuclideanSpace ℝ (Fin 2)` is not `(1, 1)`-slice-regular,
since an open positive-measure cone of lines intersects `S¹` in two distinct path components. -/
theorem not_isSliceRegularSet_unitCircle_one_one :
    ¬ IsSliceRegularSet 1 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro hreg
  have hae := hreg.1 1 (by norm_num) (by norm_num)
  change ∀ᵐ p : (Fin 1 → Fin 2 → ℝ) × (Fin 1 → ℝ) ∂MeasureTheory.volume,
    ENat.card (ZerothHomotopy ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
      slicePlane 1 2 p.1 p.2)) ≤ 1 at hae
  have hnull : MeasureTheory.volume transverseBoxUnitCircle = 0 := by
    refine measure_mono_null (fun p hp ↦ ?_) (MeasureTheory.mem_ae_iff.mp hae)
    have h2 := (two_le_card_zerothHomotopy_unitCircle_of_mem_box hp).2
    exact not_le_of_gt (lt_of_lt_of_le (by norm_num : (1 : ℕ∞) < 2) h2)
  exact volume_transverseBoxUnitCircle_ne_zero hnull

/-- Sharpness in `dV`: the unit circle in `EuclideanSpace ℝ (Fin 2)` is not
`(2, 0)`-slice-regular, since an open positive-measure cone of lines has nonempty intersection
with `S¹`. -/
theorem not_isSliceRegularSet_unitCircle_two_zero :
    ¬ IsSliceRegularSet 2 0 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro hreg
  have hae := hreg.2 1 (by norm_num) (by norm_num)
  change ∀ᵐ p : (Fin 1 → Fin 2 → ℝ) × (Fin 1 → ℝ) ∂MeasureTheory.volume,
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ slicePlane 1 2 p.1 p.2 = ∅ at hae
  have hnull : MeasureTheory.volume transverseBoxUnitCircle = 0 := by
    refine measure_mono_null (fun p hp ↦ ?_) (MeasureTheory.mem_ae_iff.mp hae)
    exact (two_le_card_zerothHomotopy_unitCircle_of_mem_box hp).1.ne_empty
  exact volume_transverseBoxUnitCircle_ne_zero hnull

/-! ### 4. Canonical Named Hypothesis Predicate for `(β, dV)`-Regular Covering Bounds -/

/-- Canonical named hypothesis predicate for the covering-number bound on `(β, dV)`-slice-regular
subsets of `Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R` formulated in Y. Zhang and
J. Kileel, "Covering number of real algebraic varieties and beyond: Improved bounds and
applications", preprint, 2023. -/
def ZhangKileelCoveringHypothesis : Prop :=
  ∀ {β dV d : ℕ} {R ε : ℝ} {V : Set (EuclideanSpace ℝ (Fin d))},
    0 ≤ R → dV ≤ d → V ⊆ Metric.closedBall 0 R → IsSliceRegularSet β dV V → 0 < ε →
      (Metric.coveringNumber (Real.toNNReal ε) V : ℝ≥0∞) ≤
        ENNReal.ofReal ((2 * (β : ℝ)) * (max (2 * R * (dV : ℝ) * (d : ℝ) / ε) 1) ^ dV)

/-- Definitional unfolding of `MvPolynomial.ZhangKileelCoveringHypothesis`. -/
theorem zhangKileelCoveringHypothesis_def :
    ZhangKileelCoveringHypothesis ↔
      ∀ {β dV d : ℕ} {R ε : ℝ} {V : Set (EuclideanSpace ℝ (Fin d))},
        0 ≤ R → dV ≤ d → V ⊆ Metric.closedBall 0 R → IsSliceRegularSet β dV V → 0 < ε →
          (Metric.coveringNumber (Real.toNNReal ε) V : ℝ≥0∞) ≤
            ENNReal.ofReal ((2 * (β : ℝ)) * (max (2 * R * (dV : ℝ) * (d : ℝ) / ε) 1) ^ dV) := by
  rfl

/-- Characterization of `MvPolynomial.ZhangKileelCoveringHypothesis`. -/
@[simp, grind =]
theorem zhangKileelCoveringHypothesis_iff :
    ZhangKileelCoveringHypothesis ↔
      ∀ {β dV d : ℕ} {R ε : ℝ} {V : Set (EuclideanSpace ℝ (Fin d))},
        0 ≤ R → dV ≤ d → V ⊆ Metric.closedBall 0 R → IsSliceRegularSet β dV V → 0 < ε →
          (Metric.coveringNumber (Real.toNNReal ε) V : ℝ≥0∞) ≤
            ENNReal.ofReal ((2 * (β : ℝ)) * (max (2 * R * (dV : ℝ) * (d : ℝ) / ε) 1) ^ dV) := by
  rfl

/-- Logarithmic metric-entropy consequence of `ZhangKileelCoveringHypothesis` for nonempty
`(β, dV)`-slice-regular subsets of `Metric.closedBall 0 R` (`0 < β`). -/
theorem ZhangKileelCoveringHypothesis.log_coveringNumber_le
    (hZK : ZhangKileelCoveringHypothesis) {β dV d : ℕ} {R ε : ℝ}
    {V : Set (EuclideanSpace ℝ (Fin d))} (hVne : V.Nonempty) (hβ : 0 < β) (hR : 0 ≤ R)
    (hdV : dV ≤ d) (hVsub : V ⊆ Metric.closedBall 0 R) (hreg : IsSliceRegularSet β dV V)
    (hε : 0 < ε) :
    Real.log ((Metric.coveringNumber (Real.toNNReal ε) V).toNat : ℝ) ≤
      (dV : ℝ) * Real.log (max (2 * R * (dV : ℝ) * (d : ℝ) / ε) 1) + Real.log (2 * (β : ℝ)) := by
  set N := Metric.coveringNumber (Real.toNNReal ε) V
  set M := max (2 * R * (dV : ℝ) * (d : ℝ) / ε) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hβ_pos : 0 < 2 * (β : ℝ) := by positivity
  have hbound := hZK hR hdV hVsub hreg hε
  have hN_ne_top : N ≠ ⊤ :=
    ENat.toENNReal_ne_top.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
  have hN_pos : 0 < N := Metric.coveringNumber_pos_iff.mpr hVne
  have htoNat_pos : 0 < (N.toNat : ℝ) := by
    have : 0 < N.toNat := ENat.toNat_pos hN_pos.ne' hN_ne_top
    positivity
  have hreal_le : (N.toNat : ℝ) ≤ (2 * (β : ℝ)) * M ^ dV := by
    have hcast : ((N.toNat : ℕ) : ℝ≥0∞) = (N : ℝ≥0∞) := by
      have : (N.toNat : ℕ∞) = N := ENat.natCast_toNat hN_ne_top
      exact congrArg ENat.toENNReal this
    have h1 : ENNReal.ofReal (N.toNat : ℝ) ≤ ENNReal.ofReal ((2 * (β : ℝ)) * M ^ dV) := by
      rwa [ENNReal.ofReal_natCast, hcast]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  calc Real.log (N.toNat : ℝ)
      ≤ Real.log ((2 * (β : ℝ)) * M ^ dV) := Real.log_le_log htoNat_pos hreal_le
    _ = Real.log (2 * (β : ℝ)) + Real.log (M ^ dV) :=
        Real.log_mul hβ_pos.ne' (pow_pos hM_pos dV).ne'
    _ = (dV : ℝ) * Real.log M + Real.log (2 * (β : ℝ)) := by rw [Real.log_pow, add_comm]

/-! ### 5. Unconditional Covering Bounds for Affine Subspaces (`β = 1`) -/

private theorem one_sub_mul_le_pow_nonneg {t : ℝ} (ht1 : t ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * t ≤ (1 - t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc 1 - ((n : ℝ) + 1) * t
        ≤ 1 - ((n : ℝ) + 1) * t + (n : ℝ) * t ^ 2 :=
          le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg t))
      _ = (1 - (n : ℝ) * t) * (1 - t) := by ring
      _ ≤ (1 - t) ^ n * (1 - t) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 - t) ^ (n + 1) := (pow_succ (1 - t) n).symm

private theorem one_add_pow_le_two_of_mul_le_one {dV d : ℕ} (hdV2 : 2 ≤ dV) (hdVd : dV ≤ d)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x * (dV : ℝ) * (d : ℝ) ≤ 1) :
    (1 + x) ^ dV ≤ 2 := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdV2.trans hdVd
  have hdV_ge2 : (2 : ℝ) ≤ (dV : ℝ) := by exact_mod_cast hdV2
  have hu_le : (dV : ℝ) * x ≤ 1 / 2 := by
    have : 2 * ((dV : ℝ) * x) ≤ (d : ℝ) * ((dV : ℝ) * x) :=
      mul_le_mul_of_nonneg_right hd_ge2 (by positivity)
    linarith [show (d : ℝ) * ((dV : ℝ) * x) = x * (dV : ℝ) * (d : ℝ) by ring]
  have hx_le1 : x ≤ 1 := by
    have : 2 * x ≤ (dV : ℝ) * x := mul_le_mul_of_nonneg_right hdV_ge2 hx0
    linarith
  have hbern : 1 / 2 ≤ (1 - x) ^ dV := by
    calc (1 / 2 : ℝ) ≤ 1 - (dV : ℝ) * x := by linarith
      _ ≤ (1 - x) ^ dV := one_sub_mul_le_pow_nonneg hx_le1 dV
  have hprod : (1 + x) ^ dV * (1 - x) ^ dV ≤ 1 := by
    rw [← mul_pow]
    have hsub1 : (1 + x) * (1 - x) ≤ 1 := by nlinarith [sq_nonneg x]
    have hsub0 : 0 ≤ (1 + x) * (1 - x) := mul_nonneg (by linarith) (by linarith)
    exact pow_le_one₀ hsub0 hsub1
  have hhalf : (1 + x) ^ dV * (1 / 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hbern (by positivity)).trans hprod
  linarith

private theorem one_add_pow_le_two_mul_max_pow {dV d : ℕ} (hdVd : dV ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ dV ≤ 2 * (max (x * (dV : ℝ) * (d : ℝ)) 1) ^ dV := by
  match dV with
  | 0 => simp
  | 1 =>
    simp only [Nat.cast_one, mul_one, pow_one]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdVd
    have hxd : x ≤ max (x * (d : ℝ)) 1 :=
      (le_mul_of_one_le_right hx hd1).trans (le_max_left _ _)
    have h1 : (1 : ℝ) ≤ max (x * (d : ℝ)) 1 := le_max_right _ _
    linarith
  | dV + 2 =>
    have hdV2 : 2 ≤ dV + 2 := by omega
    set N := (dV + 2 : ℕ)
    set M := max (x * (N : ℝ) * (d : ℝ)) 1
    by_cases hle : x * (N : ℝ) * (d : ℝ) ≤ 1
    · have h1 : (1 + x) ^ N ≤ 2 := one_add_pow_le_two_of_mul_le_one hdV2 hdVd hx hle
      have hM1 : 1 ≤ M ^ N := one_le_pow₀ (le_max_right _ _)
      nlinarith
    · push Not at hle
      have hM_eq : M = x * (N : ℝ) * (d : ℝ) := max_eq_left hle.le
      have hNd_pos : 0 < (N : ℝ) * (d : ℝ) := by
        have : 2 ≤ d := hdV2.trans hdVd
        positivity
      have hd_ne : (d : ℝ) ≠ 0 := by
        have : 2 ≤ d := hdV2.trans hdVd
        positivity
      have hN_ne : (N : ℝ) ≠ 0 := by positivity
      set y := 1 / ((N : ℝ) * (d : ℝ))
      have hy0 : 0 ≤ y := by positivity
      have hy1 : y * (N : ℝ) * (d : ℝ) ≤ 1 := by
        have : y * ((N : ℝ) * (d : ℝ)) = 1 := one_div_mul_cancel hNd_pos.ne'
        linarith
      have hy_pow : (1 + y) ^ N ≤ 2 := one_add_pow_le_two_of_mul_le_one hdV2 hdVd hy0 hy1
      have hdecomp : 1 + x ≤ (1 + y) * M := by
        rw [hM_eq]
        have h1 : 1 ≤ x * (N : ℝ) * (d : ℝ) := hle.le
        have h2 : y * (x * (N : ℝ) * (d : ℝ)) = x := by
          simp only [y]
          field_simp [hN_ne, hd_ne]
        linarith
      calc (1 + x) ^ N
          ≤ ((1 + y) * M) ^ N := pow_le_pow_left₀ (by positivity) hdecomp N
        _ = (1 + y) ^ N * M ^ N := mul_pow _ _ _
        _ ≤ 2 * M ^ N := mul_le_mul_of_nonneg_right hy_pow (by positivity)

/-- Unconditional covering-number bound for any affine subspace `W` of `EuclideanSpace ℝ (Fin d)`
intersected with `Metric.closedBall 0 R` (`β = 1`, proved under standard Lean axioms without
assuming `ZhangKileelCoveringHypothesis`). -/
theorem coveringNumber_affineSubspace_inter_closedBall_le {d : ℕ}
    (W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    let dV := Module.finrank ℝ W.direction
    (Metric.coveringNumber (Real.toNNReal ε)
      ((W : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.closedBall 0 R) : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * (max (2 * R * (dV : ℝ) * (d : ℝ) / ε) 1) ^ dV) := by
  intro dV
  let A : Set (EuclideanSpace ℝ (Fin d)) :=
    (W : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.closedBall 0 R
  rcases A.eq_empty_or_nonempty with hA_emp | ⟨x₀, hx₀W, hx₀B⟩
  · change (Metric.coveringNumber (Real.toNNReal ε) A : ℝ≥0∞) ≤ _
    simp [hA_emp]
  · let U := W.direction
    let P : EuclideanSpace ℝ (Fin d) →L[ℝ] ↥U := U.orthogonalProjectionOnto
    let g : ↥U → EuclideanSpace ℝ (Fin d) :=
      fun u ↦ (u : EuclideanSpace ℝ (Fin d)) + (x₀ - ↑(P x₀))
    have hg_iso : Isometry g := by
      refine Isometry.of_dist_eq fun u₁ u₂ ↦ ?_
      simp [g, dist_eq_norm]
    have hg_apply : ∀ y ∈ W, g (P y) = y := by
      intro y hyW
      have hmem : y - x₀ ∈ U := AffineSubspace.vsub_mem_direction hyW hx₀W
      have hP : P (y - x₀) = ⟨y - x₀, hmem⟩ :=
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y - x₀, hmem⟩
      have hP_val : (P y : EuclideanSpace ℝ (Fin d)) - ↑(P x₀) = y - x₀ := by
        have := congrArg Subtype.val hP
        simpa [map_sub] using this
      calc (P y : EuclideanSpace ℝ (Fin d)) + (x₀ - ↑(P x₀))
          = ((P y : EuclideanSpace ℝ (Fin d)) - ↑(P x₀)) + x₀ := by abel
        _ = (y - x₀) + x₀ := by rw [hP_val]
        _ = y := sub_add_cancel y x₀
    have hg_img : g '' (P '' A) = A := by
      ext x
      constructor
      · rintro ⟨_, ⟨y, hyA, rfl⟩, rfl⟩
        rwa [hg_apply y hyA.1]
      · intro hxA
        exact ⟨P x, ⟨x, hxA, rfl⟩, hg_apply x hxA.1⟩
    have hPA_sub : P '' A ⊆ Metric.closedBall (0 : ↥U) ↑(Real.toNNReal R) := by
      rintro _ ⟨x, ⟨_, hxB⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.coe_toNNReal R hR]
      have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hxB
      have hPx : ‖P x‖ ≤ ‖x‖ := by
        change ‖(P x : EuclideanSpace ℝ (Fin d))‖ ≤ ‖x‖
        rw [← U.starProjection_apply x]
        calc ‖U.starProjection x‖
            ≤ ‖U.starProjection‖ * ‖x‖ := U.starProjection.le_opNorm x
          _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right U.starProjection_norm_le (norm_nonneg x)
          _ = ‖x‖ := one_mul ‖x‖
      exact hPx.trans hxR
    have hε_ne : Real.toNNReal ε ≠ 0 := by simp [hε]
    have hvol_cov := TauCeti.coveringNumber_le_of_subset_closedBall hε_ne hPA_sub
    have hcov_eq : Metric.coveringNumber (Real.toNNReal ε) A =
        Metric.coveringNumber (Real.toNNReal ε) (P '' A) := by
      conv_lhs => rw [← hg_img]
      exact hg_iso.coveringNumber_image
    have hcast_eq : (1 + 2 * (Real.toNNReal R : ℝ≥0∞) / (Real.toNNReal ε : ℝ≥0∞)) ^ dV =
        ENNReal.ofReal ((1 + 2 * R / ε) ^ dV) := by
      have hnn : (1 + 2 * R / ε : ℝ) =
          ((1 + 2 * Real.toNNReal R / Real.toNNReal ε : ℝ≥0) : ℝ) := by
        simp [Real.coe_toNNReal R hR, Real.coe_toNNReal ε hε.le]
      rw [ENNReal.ofReal_pow (by positivity), hnn, ENNReal.ofReal_coe_nnreal]
      simp [ENNReal.coe_div hε_ne]
    have hdVd : dV ≤ d := by
      have hle := U.finrank_le
      rwa [finrank_euclideanSpace_fin] at hle
    have halg : (1 + 2 * R / ε) ^ dV ≤
        2 * (max (2 * R * (dV : ℝ) * (d : ℝ) / ε) 1) ^ dV := by
      simpa [show (2 * R / ε) * (dV : ℝ) * (d : ℝ) = 2 * R * (dV : ℝ) * (d : ℝ) / ε by ring]
        using one_add_pow_le_two_mul_max_pow hdVd (by positivity : 0 ≤ 2 * R / ε)
    change (Metric.coveringNumber (Real.toNNReal ε) A : ℝ≥0∞) ≤ _
    rw [hcov_eq]
    exact hvol_cov.trans (hcast_eq ▸ ENNReal.ofReal_le_ofReal halg)

/-- Unconditional logarithmic metric-entropy bound for any affine subspace `W` of
`EuclideanSpace ℝ (Fin d)` intersected with `Metric.closedBall 0 R` (`β = 1`, proved under
standard Lean axioms). -/
theorem log_coveringNumber_affineSubspace_inter_closedBall_le {d : ℕ}
    (W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    let dV := Module.finrank ℝ W.direction
    Real.log ((Metric.coveringNumber (Real.toNNReal ε)
      ((W : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.closedBall 0 R)).toNat : ℝ) ≤
      (dV : ℝ) * Real.log (max (2 * R * (dV : ℝ) * (d : ℝ) / ε) 1) + Real.log 2 := by
  intro dV
  set A : Set (EuclideanSpace ℝ (Fin d)) :=
    (W : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.closedBall 0 R
  set N := Metric.coveringNumber (Real.toNNReal ε) A
  set M := max (2 * R * (dV : ℝ) * (d : ℝ) / ε) 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  rcases A.eq_empty_or_nonempty with hA_emp | hAne
  · have hN0 : N = 0 := by simp [N, hA_emp]
    rw [hN0]
    simp only [ENat.toNat_zero, CharP.cast_eq_zero, Real.log_zero]
    have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM_ge1
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  · have hbound := coveringNumber_affineSubspace_inter_closedBall_le W hR hε
    have hN_ne_top : N ≠ ⊤ :=
      ENat.toENNReal_ne_top.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
    have hN_pos : 0 < N := Metric.coveringNumber_pos_iff.mpr hAne
    have htoNat_pos : 0 < (N.toNat : ℝ) := by
      have : 0 < N.toNat := ENat.toNat_pos hN_pos.ne' hN_ne_top
      positivity
    have hreal_le : (N.toNat : ℝ) ≤ 2 * M ^ dV := by
      have hcast : ((N.toNat : ℕ) : ℝ≥0∞) = (N : ℝ≥0∞) := by
        have : (N.toNat : ℕ∞) = N := ENat.natCast_toNat hN_ne_top
        exact congrArg ENat.toENNReal this
      have h1 : ENNReal.ofReal (N.toNat : ℝ) ≤ ENNReal.ofReal (2 * M ^ dV) := by
        rwa [ENNReal.ofReal_natCast, hcast]
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    calc Real.log (N.toNat : ℝ)
        ≤ Real.log (2 * M ^ dV) := Real.log_le_log htoNat_pos hreal_le
      _ = Real.log 2 + Real.log (M ^ dV) := Real.log_mul two_ne_zero (pow_pos hM_pos dV).ne'
      _ = (dV : ℝ) * Real.log M + Real.log 2 := by rw [Real.log_pow, add_comm]

end MvPolynomial

namespace Set

/-- Dot-notation alias of `MvPolynomial.isSliceRegularSet_of_finite`: any finite set `V` in
`EuclideanSpace ℝ (Fin d)` is `(V.ncard, 0)`-slice-regular. -/
theorem Finite.isSliceRegularSet {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))} (hV : V.Finite) :
    MvPolynomial.IsSliceRegularSet V.ncard 0 V :=
  MvPolynomial.isSliceRegularSet_of_finite hV

end Set
