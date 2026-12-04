module

public import PaperLib.Geometry.MetricMagnitude.Basic
public import PaperLib.Topology.FixedPoint.Nadler
public import PaperLib.Topology.MetricSpace.FiniteSubset
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.Completion

/-!
# Precompact Closed Hyperspaces and Nested Hausdorff Embeddings

For a pseudometric (or metric) space $(X, d)$, this module develops the hyperspace
$\mathrm{PCl}(X)$ (`Metric.PrecompactClosed X`) of nonempty closed totally bounded subsets of $X$
equipped with the Pompeiu--Hausdorff metric $d_H$, extending the canonical bounded-closed
hyperspace `Metric.ClosedBoundeds X` and embedding the finite and compact strata:
$$
  X \hookrightarrow \mathrm{FS}_n(X) \hookrightarrow \mathrm{FS}(X) \hookrightarrow K(X)
    \hookrightarrow \mathrm{PCl}(X) \hookrightarrow \mathrm{BCl}(X).
$$

## Main declarations

- **Extensions to `Metric.ClosedBoundeds`**:
  `Metric.ClosedBoundeds.edist_eq_hausdorffEDist`,
  `Metric.ClosedBoundeds.exists_mem_dist_le_mul_of_dist_pos`,
  `Metric.ClosedBoundeds.exists_mem_dist_le_mul`, `Metric.ClosedBoundeds.dist_le_iff_infDist`,
  `Metric.ClosedBoundeds.dist_sup_le`, `Metric.ClosedBoundeds.isBounded_biUnion_of_isBounded`,
  `Metric.ClosedBoundeds.closedThickening`, `Metric.ClosedBoundeds.closedThickening_mono`,
  `Metric.ClosedBoundeds.self_subset_closedThickening`,
  `Metric.ClosedBoundeds.closedThickening_zero`,
  `Metric.ClosedBoundeds.hausdorffDist_closedThickening_le`,
  `Metric.ClosedBoundeds.toPrecompactClosed`.
- **Precompact closed hyperspace `Metric.PrecompactClosed`**:
  `Metric.PrecompactClosed`, `Metric.PrecompactClosed.instPseudoMetricSpace`,
  `Metric.PrecompactClosed.instMetricSpace`, `Metric.PrecompactClosed.instSemilatticeSup`,
  `Metric.PrecompactClosed.toClosedBoundeds`, `Metric.PrecompactClosed.isometry_toClosedBoundeds`,
  `Metric.PrecompactClosed.isClosed_range_toClosedBoundeds`,
  `Metric.PrecompactClosed.totallyBounded_biUnion_of_isCompact`,
  `Metric.PrecompactClosed.closureBiUnion`,
  `Metric.PrecompactClosed.toCompletionCompacts`,
  `Metric.PrecompactClosed.isometry_toCompletionCompacts`,
  `Metric.PrecompactClosed.preimage_coe_toCompletionCompacts`,
  `Metric.PrecompactClosed.exists_mem_completion_dist_eq`,
  `Metric.PrecompactClosed.toNonemptyCompacts`.
- **Compact and finite-subset bridges**:
  `TopologicalSpace.NonemptyCompacts.toPrecompactClosed`,
  `TopologicalSpace.NonemptyCompacts.isometry_toPrecompactClosed`,
  `Metric.NonemptyFinset.ofSingleton`, `Metric.NonemptyFinset.ofPair`,
  `Metric.NonemptyFinset.toPrecompactClosed`, `Metric.NonemptyFinset.toClosedBoundeds`,
  `Metric.FiniteSubset.toNonemptyFinset`, `Metric.FiniteSubset.toNonemptyCompacts`,
  `Metric.FiniteSubset.toPrecompactClosed`, `Metric.FiniteSubset.toClosedBoundeds`.
- **Separation examples** on $\mathbb{R}$ and $\mathbb{Q}$.
-/

public section

open Set TopologicalSpace UniformSpace
open scoped ENNReal NNReal

namespace Metric

/-! ### Extensions to `Metric.ClosedBoundeds` -/

namespace ClosedBoundeds

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- The extended distance on `ClosedBoundeds X` coincides with `Metric.hausdorffEDist`. -/
theorem edist_eq_hausdorffEDist (A B : ClosedBoundeds X) :
    edist A B = Metric.hausdorffEDist (A : Set X) (B : Set X) :=
  edist_eq

/-- If `1 < lam` and `0 < dist A B`, then every `a ∈ A` has some `b ∈ B` with
`dist a b ≤ lam * dist A B`. -/
theorem exists_mem_dist_le_mul_of_dist_pos {A B : ClosedBoundeds X} {lam : ℝ}
    (hlam : 1 < lam) (hpos : 0 < dist A B) {a : X} (ha : a ∈ A) :
    ∃ b ∈ B, dist a b ≤ lam * dist A B := by
  have hlt : dist A B < lam * dist A B := lt_mul_of_one_lt_left hpos hlam
  obtain ⟨b, hb, hab⟩ := exists_dist_lt_of_dist_lt ha hlt
  exact ⟨b, hb, hab.le⟩

/-- Characterization of `dist A B ≤ r` (for `0 ≤ r`) via `infDist` bounds. -/
theorem dist_le_iff_infDist {A B : ClosedBoundeds X} {r : ℝ} (hr : 0 ≤ r) :
    dist A B ≤ r ↔ (∀ a ∈ A, infDist a (B : Set X) ≤ r) ∧
      (∀ b ∈ B, infDist b (A : Set X) ≤ r) := by
  refine ⟨fun h ↦ ⟨fun a ha ↦ (infDist_le_dist_of_mem ha).trans h, fun b hb ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ Metric.hausdorffDist_le_of_infDist hr h₁ h₂⟩
  exact (infDist_le_dist_of_mem (t := A) hb).trans (by rwa [dist_comm])

/-- Factorization bound: `dist (A₁ ⊔ A₂) (B₁ ⊔ B₂) ≤ max (dist A₁ B₁) (dist A₂ B₂)`. -/
theorem dist_sup_le (A₁ A₂ B₁ B₂ : ClosedBoundeds X) :
    dist (A₁ ⊔ A₂) (B₁ ⊔ B₂) ≤ max (dist A₁ B₁) (dist A₂ B₂) := by
  rw [← ENNReal.ofReal_le_ofReal_iff (le_max_iff.mpr (Or.inl dist_nonneg)), ← edist_dist,
    edist_eq_hausdorffEDist, coe_sup, coe_sup]
  refine Metric.hausdorffEDist_union_le.trans (max_le ?_ ?_)
  · rw [← edist_eq_hausdorffEDist, edist_dist]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · rw [← edist_eq_hausdorffEDist, edist_dist]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- The union of a bounded family in `ClosedBoundeds X` is bounded in `X`. -/
theorem isBounded_biUnion_of_isBounded {C : Set (ClosedBoundeds X)}
    (hC : Bornology.IsBounded C) : Bornology.IsBounded (⋃ A ∈ C, (A : Set X)) := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨A₀, _⟩
  · simp
  · obtain ⟨R, hR⟩ := hC.subset_closedBall A₀
    obtain ⟨a₀, _⟩ := A₀.nonempty
    obtain ⟨r₀, hr₀⟩ := A₀.isBounded.subset_closedBall a₀
    rw [Metric.isBounded_iff_subset_closedBall a₀]
    refine ⟨r₀ + R + 1, fun x hx ↦ ?_⟩
    simp only [mem_iUnion, SetLike.mem_coe, exists_prop] at hx
    rcases hx with ⟨A, hAC, hxA⟩
    have hdist : dist A A₀ ≤ R := by simpa [dist_comm] using hR hAC
    have hinf : infDist x (A₀ : Set X) ≤ R := (infDist_le_dist_of_mem hxA).trans hdist
    obtain ⟨y, hyA₀, hxy⟩ := (Metric.infDist_lt_iff A₀.nonempty).mp
      (hinf.trans_lt (lt_add_one R))
    have hy₀ : dist y a₀ ≤ r₀ := hr₀ hyA₀
    exact (dist_triangle x y a₀).trans (by linarith)

/-- The closed `r`-neighborhood `{x : X | infDist x A ≤ r}` of `A : ClosedBoundeds X`
(for `r ≥ 0`) as an element of `ClosedBoundeds X`. -/
noncomputable def closedThickening (A : ClosedBoundeds X) {r : ℝ} (hr : 0 ≤ r) :
    ClosedBoundeds X where
  carrier := {x : X | infDist x (A : Set X) ≤ r}
  isClosedBounded' := by
    refine ⟨?_, isClosed_le (Metric.continuous_infDist_pt _) continuous_const, ?_⟩
    · obtain ⟨a, ha⟩ := A.nonempty
      exact ⟨a, by simpa [Metric.infDist_zero_of_mem ha] using hr⟩
    · obtain ⟨a₀, _⟩ := A.nonempty
      obtain ⟨R, hR⟩ := A.isBounded.subset_closedBall a₀
      rw [Metric.isBounded_iff_subset_closedBall a₀]
      refine ⟨R + r + 1, fun x hx ↦ ?_⟩
      have hlt : infDist x (A : Set X) < r + 1 := lt_of_le_of_lt hx (lt_add_one r)
      obtain ⟨a, ha, hxa⟩ := (Metric.infDist_lt_iff A.nonempty).mp hlt
      exact (dist_triangle x a a₀).trans (by linarith [show dist a a₀ ≤ R from hR ha])

/-- Definitional unfolding of `ClosedBoundeds.closedThickening`. -/
theorem closedThickening_def (A : ClosedBoundeds X) {r : ℝ} (hr : 0 ≤ r) :
    (A.closedThickening hr : Set X) = {x : X | infDist x (A : Set X) ≤ r} := by rfl

/-- Membership characterization for `ClosedBoundeds.closedThickening`. -/
@[simp, grind =] theorem mem_closedThickening {A : ClosedBoundeds X} {r : ℝ} (hr : 0 ≤ r)
    {x : X} : x ∈ A.closedThickening hr ↔ infDist x (A : Set X) ≤ r := by rfl

/-- If `dist B A ≤ r` (for `0 ≤ r`), then every point of `B` lies in `A.closedThickening hr`. -/
theorem mem_closedThickening_of_dist_le {A B : ClosedBoundeds X} {r : ℝ} (hr : 0 ≤ r)
    (hdist : dist B A ≤ r) {x : X} (hx : x ∈ B) : x ∈ A.closedThickening hr :=
  (mem_closedThickening hr).mpr ((infDist_le_dist_of_mem hx).trans hdist)

/-- If `dist B A ≤ r` (for `0 ≤ r`), then `(B : Set X) ⊆ A.closedThickening hr`. -/
theorem subset_closedThickening_of_dist_le {A B : ClosedBoundeds X} {r : ℝ} (hr : 0 ≤ r)
    (hdist : dist B A ≤ r) : (B : Set X) ⊆ A.closedThickening hr :=
  fun _ hx ↦ mem_closedThickening_of_dist_le hr hdist hx

/-- Any point within distance `r` of some `a ∈ A` belongs to `A.closedThickening hr`. -/
theorem mem_closedThickening_of_mem_dist_le {A : ClosedBoundeds X} {r : ℝ} (hr : 0 ≤ r)
    {a x : X} (ha : a ∈ A) (hxa : dist x a ≤ r) : x ∈ A.closedThickening hr :=
  (mem_closedThickening hr).mpr ((Metric.infDist_le_dist_of_mem ha).trans hxa)

/-- Monotonicity of `ClosedBoundeds.closedThickening` in the radius. -/
theorem closedThickening_mono {A : ClosedBoundeds X} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrs : r ≤ s) : A.closedThickening hr ≤ A.closedThickening hs :=
  fun _ hx ↦ (mem_closedThickening hs).mpr (((mem_closedThickening hr).mp hx).trans hrs)

/-- Every `A : ClosedBoundeds X` is contained in its closed `r`-thickening. -/
theorem self_subset_closedThickening (A : ClosedBoundeds X) {r : ℝ} (hr : 0 ≤ r) :
    (A : Set X) ⊆ A.closedThickening hr :=
  fun _ ha ↦ mem_closedThickening_of_mem_dist_le hr ha (by simpa [dist_self] using hr)

/-- The closed `0`-thickening of `A : ClosedBoundeds X` equals `A`. -/
@[simp, grind =] theorem closedThickening_zero (A : ClosedBoundeds X) :
    A.closedThickening le_rfl = A := by
  refine SetLike.ext fun x ↦ ?_
  rw [mem_closedThickening, mem_iff_infDist_zero]
  exact ⟨fun hx ↦ le_antisymm hx infDist_nonneg, fun hx ↦ hx.le⟩

/-- The Hausdorff distance between `A.closedThickening hr` and `A` is at most `r`. -/
theorem hausdorffDist_closedThickening_le (A : ClosedBoundeds X) {r : ℝ} (hr : 0 ≤ r) :
    dist (A.closedThickening hr) A ≤ r := by
  rw [dist_le_iff_infDist hr]
  refine ⟨fun x hx ↦ (mem_closedThickening hr).mp hx, fun a ha ↦ ?_⟩
  simpa [Metric.infDist_zero_of_mem (A.self_subset_closedThickening hr ha)] using hr

/-- In a $T_1$ pseudometric space, the closed `r`-thickening of `singleton x` is
`closedBall x r`. -/
@[simp, grind =] theorem coe_closedThickening_singleton [T1Space X] (x : X) {r : ℝ}
    (hr : 0 ≤ r) :
    ((singleton x).closedThickening hr : Set X) = Metric.closedBall x r := by
  ext y
  simp [mem_closedThickening, Metric.mem_closedBall, dist_comm]

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X]

/-- When `1 < lam` and `A, B : ClosedBoundeds X`, every point of `A` lies within `lam * dist A B`
of some point of `B`. -/
theorem exists_mem_dist_le_mul {A B : ClosedBoundeds X} {lam : ℝ} (hlam : 1 < lam)
    {a : X} (ha : a ∈ A) : ∃ b ∈ B, dist a b ≤ lam * dist A B := by
  rcases eq_or_ne A B with rfl | hne
  · exact ⟨a, ha, by simp⟩
  · exact exists_mem_dist_le_mul_of_dist_pos hlam (dist_pos.mpr hne) ha

end Metric

end ClosedBoundeds

/-! ### Precompact Closed Subset Space -/

/-- The space $\mathrm{PCl}(X)$ of nonempty closed totally bounded subsets of `X`. -/
@[ext]
structure PrecompactClosed (X : Type*) [PseudoMetricSpace X] where
  /-- The underlying set of points. -/
  carrier : Set X
  /-- Nonemptiness of the precompact closed subset. -/
  nonempty' : carrier.Nonempty
  /-- Closedness of the precompact closed subset. -/
  isClosed' : IsClosed carrier
  /-- Total boundedness ("precompactness") of the subset. -/
  totallyBounded' : TotallyBounded carrier

namespace PrecompactClosed

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- `SetLike` instance viewing `A : PrecompactClosed X` as a subset of `X`. -/
instance instSetLike : SetLike (PrecompactClosed X) X where
  coe A := A.carrier
  coe_injective A B h := by cases A; cases B; congr

/-- Subset inclusion induces a partial order on `PrecompactClosed X`. -/
instance instPartialOrder : PartialOrder (PrecompactClosed X) :=
  .ofSetLike (PrecompactClosed X)

/-- Definitional unfolding of coercion from `PrecompactClosed X` to `Set X`. -/
theorem coe_def (A : PrecompactClosed X) : (A : Set X) = A.carrier := rfl

/-- Membership in a constructed `PrecompactClosed X`. -/
@[simp, grind =] theorem mem_mk {s : Set X} {hn : s.Nonempty} {hc : IsClosed s}
    {ht : TotallyBounded s} {x : X} : x ∈ mk s hn hc ht ↔ x ∈ s := Iff.rfl

/-- Coercion of a constructed `PrecompactClosed X` to `Set X`. -/
@[simp, grind =] theorem coe_mk {s : Set X} {hn : s.Nonempty} {hc : IsClosed s}
    {ht : TotallyBounded s} : (mk s hn hc ht : Set X) = s := rfl

/-- Coercion from `PrecompactClosed X` to `Set X` is injective. -/
theorem coe_injective : Function.Injective ((↑) : PrecompactClosed X → Set X) :=
  SetLike.coe_injective

/-- The underlying set of a `PrecompactClosed` is nonempty. -/
theorem nonempty (A : PrecompactClosed X) : (A : Set X).Nonempty := A.nonempty'

/-- The underlying set of a `PrecompactClosed` is closed. -/
theorem isClosed (A : PrecompactClosed X) : IsClosed (A : Set X) := A.isClosed'

/-- The underlying set of a `PrecompactClosed` is totally bounded. -/
theorem totallyBounded (A : PrecompactClosed X) : TotallyBounded (A : Set X) := A.totallyBounded'

/-- The underlying set of a `PrecompactClosed` is bounded. -/
theorem isBounded (A : PrecompactClosed X) : Bornology.IsBounded (A : Set X) :=
  A.totallyBounded.isBounded

/-- If `X` is empty, then `PrecompactClosed X` is empty. -/
instance instIsEmpty [IsEmpty X] : IsEmpty (PrecompactClosed X) :=
  ⟨fun A ↦ IsEmpty.false A.nonempty.some⟩

/-- Forgetful inclusion `PrecompactClosed X → ClosedBoundeds X`. -/
def toClosedBoundeds (A : PrecompactClosed X) : ClosedBoundeds X where
  carrier := A.carrier
  isClosedBounded' := ⟨A.nonempty', A.isClosed', A.isBounded⟩

/-- Definitional unfolding of `PrecompactClosed.toClosedBoundeds`. -/
theorem toClosedBoundeds_def (A : PrecompactClosed X) :
    A.toClosedBoundeds = ⟨A.carrier, ⟨A.nonempty', A.isClosed', A.isBounded⟩⟩ := by rfl

/-- Coercion of `A.toClosedBoundeds` to `Set X` equals `(A : Set X)`. -/
@[simp, grind =] theorem coe_toClosedBoundeds (A : PrecompactClosed X) :
    (A.toClosedBoundeds : Set X) = A := by rfl

/-- Membership characterization for `PrecompactClosed.toClosedBoundeds`. -/
@[simp, grind =] theorem mem_toClosedBoundeds {A : PrecompactClosed X} {x : X} :
    x ∈ A.toClosedBoundeds ↔ x ∈ A := by rfl

/-- `PrecompactClosed.toClosedBoundeds` is injective. -/
theorem toClosedBoundeds_injective : Function.Injective (toClosedBoundeds (X := X)) :=
  fun _ _ h ↦ SetLike.coe_injective <| by
    simpa [coe_toClosedBoundeds] using congrArg (fun C : ClosedBoundeds X ↦ (C : Set X)) h

/-- Any two elements of `PrecompactClosed X` have finite Hausdorff extended distance. -/
theorem hausdorffEDist_ne_top (A B : PrecompactClosed X) :
    Metric.hausdorffEDist (A : Set X) (B : Set X) ≠ ⊤ := by
  simpa [coe_toClosedBoundeds] using A.toClosedBoundeds.hausdorffEDist_ne_top B.toClosedBoundeds

/-- The Hausdorff pseudometric on `PrecompactClosed X`. -/
noncomputable instance instPseudoMetricSpace : PseudoMetricSpace (PrecompactClosed X) where
  dist A B := Metric.hausdorffDist (A : Set X) (B : Set X)
  dist_self _ := Metric.hausdorffDist_self_zero
  dist_comm _ _ := Metric.hausdorffDist_comm
  dist_triangle A B _ := Metric.hausdorffDist_triangle (hausdorffEDist_ne_top A B)
  edist A B := Metric.hausdorffEDist (A : Set X) (B : Set X)
  edist_dist A B := by
    rw [Metric.hausdorffDist, ENNReal.ofReal_toReal (hausdorffEDist_ne_top A B)]

/-- Definitional unfolding of distance on `PrecompactClosed X` as Hausdorff distance. -/
theorem dist_def (A B : PrecompactClosed X) :
    dist A B = Metric.hausdorffDist (A : Set X) (B : Set X) := rfl

/-- `PrecompactClosed.toClosedBoundeds` preserves Hausdorff distance identically. -/
@[simp, grind =] theorem dist_toClosedBoundeds (A B : PrecompactClosed X) :
    dist A.toClosedBoundeds B.toClosedBoundeds = dist A B := by rfl

/-- The inclusion `PrecompactClosed.toClosedBoundeds` is an isometry. -/
theorem isometry_toClosedBoundeds : Isometry (toClosedBoundeds (X := X)) :=
  Isometry.of_dist_eq dist_toClosedBoundeds

/-- The extended distance on `PrecompactClosed X` coincides with `Metric.hausdorffEDist`. -/
theorem edist_eq_hausdorffEDist (A B : PrecompactClosed X) :
    edist A B = Metric.hausdorffEDist (A : Set X) (B : Set X) := rfl

/-- For any `a ∈ A`, the distance `infDist a B` is at most `dist A B`. -/
theorem infDist_le_dist_of_mem {A B : PrecompactClosed X} {a : X} (ha : a ∈ A) :
    infDist a (B : Set X) ≤ dist A B :=
  ClosedBoundeds.infDist_le_dist_of_mem (s := A.toClosedBoundeds) (t := B.toClosedBoundeds)
    (mem_toClosedBoundeds.mpr ha)

/-- If `dist A B < r`, then every point `a ∈ A` has some `b ∈ B` with `dist a b < r`. -/
theorem exists_mem_dist_lt_of_dist_lt {A B : PrecompactClosed X} {r : ℝ} (h : dist A B < r)
    {a : X} (ha : a ∈ A) : ∃ b ∈ B, dist a b < r :=
  ClosedBoundeds.exists_dist_lt_of_dist_lt (s := A.toClosedBoundeds) (t := B.toClosedBoundeds)
    (mem_toClosedBoundeds.mpr ha) h

/-- Characterization of `dist A B ≤ r` (for `0 ≤ r`) via `infDist` bounds. -/
theorem dist_le_iff_infDist {A B : PrecompactClosed X} {r : ℝ} (hr : 0 ≤ r) :
    dist A B ≤ r ↔ (∀ a ∈ A, infDist a (B : Set X) ≤ r) ∧
      (∀ b ∈ B, infDist b (A : Set X) ≤ r) := by
  simpa [coe_toClosedBoundeds, dist_toClosedBoundeds] using
    ClosedBoundeds.dist_le_iff_infDist (A := A.toClosedBoundeds) (B := B.toClosedBoundeds) hr

/-- For `A : PrecompactClosed X`, `x ∈ A` iff `infDist x A = 0`. -/
theorem mem_iff_infDist_zero (A : PrecompactClosed X) {x : X} :
    x ∈ A ↔ infDist x (A : Set X) = 0 := by
  simpa [coe_toClosedBoundeds, mem_toClosedBoundeds] using A.toClosedBoundeds.mem_iff_infDist_zero

/-- Join-semilattice structure on `PrecompactClosed X` under subset inclusion and binary union. -/
instance instSemilatticeSup : SemilatticeSup (PrecompactClosed X) where
  __ := instPartialOrder
  sup A B := ⟨(A : Set X) ∪ (B : Set X), A.nonempty.inl, A.isClosed.union B.isClosed,
    A.totallyBounded.union B.totallyBounded⟩
  le_sup_left _ _ := subset_union_left
  le_sup_right _ _ := subset_union_right
  sup_le _ _ _ := union_subset

/-- Coercion of `A ⊔ B` in `PrecompactClosed X` equals the union `(A : Set X) ∪ B`. -/
@[simp, grind =] theorem coe_sup (A B : PrecompactClosed X) :
    ((A ⊔ B : PrecompactClosed X) : Set X) = (A : Set X) ∪ (B : Set X) := rfl

/-- Membership characterization for the join `A ⊔ B` in `PrecompactClosed X`. -/
@[simp, grind =] theorem mem_sup {A B : PrecompactClosed X} {x : X} :
    x ∈ A ⊔ B ↔ x ∈ A ∨ x ∈ B := Iff.rfl

/-- `PrecompactClosed.toClosedBoundeds` preserves binary joins. -/
@[simp, grind =] theorem toClosedBoundeds_sup (A B : PrecompactClosed X) :
    (A ⊔ B).toClosedBoundeds = A.toClosedBoundeds ⊔ B.toClosedBoundeds := by
  apply SetLike.coe_injective
  simp [coe_toClosedBoundeds, coe_sup, ClosedBoundeds.coe_sup]

/-- Factorization bound: `dist (A₁ ⊔ A₂) (B₁ ⊔ B₂) ≤ max (dist A₁ B₁) (dist A₂ B₂)`. -/
theorem dist_sup_le (A₁ A₂ B₁ B₂ : PrecompactClosed X) :
    dist (A₁ ⊔ A₂) (B₁ ⊔ B₂) ≤ max (dist A₁ B₁) (dist A₂ B₂) := by
  simpa only [← dist_toClosedBoundeds, toClosedBoundeds_sup] using
    ClosedBoundeds.dist_sup_le A₁.toClosedBoundeds A₂.toClosedBoundeds
      B₁.toClosedBoundeds B₂.toClosedBoundeds

/-- `PrecompactClosed X` is closed inside `ClosedBoundeds X` under the Hausdorff distance. -/
theorem isClosed_range_toClosedBoundeds : IsClosed (range (toClosedBoundeds (X := X))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro f A hf_range hf_tendsto
  have htot : TotallyBounded (A : Set X) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hf_tendsto) (ε / 2) (half_pos hε)
    obtain ⟨B, hB⟩ := hf_range N
    obtain ⟨t, ht_fin, ht_cov⟩ :=
      Metric.totallyBounded_iff.mp B.totallyBounded (ε / 2) (half_pos hε)
    refine ⟨t, ht_fin, fun a ha ↦ ?_⟩
    have hlt : infDist a (B : Set X) < ε / 2 := by
      have hdist : dist A B.toClosedBoundeds < ε / 2 := by simpa [hB, dist_comm] using hN N le_rfl
      have hinf := ClosedBoundeds.infDist_le_dist_of_mem (t := B.toClosedBoundeds) ha
      exact lt_of_le_of_lt hinf hdist
    obtain ⟨b, hb, hab⟩ := (Metric.infDist_lt_iff B.nonempty).mp hlt
    have hb' := ht_cov hb
    simp only [mem_iUnion, Metric.mem_ball, exists_prop] at hb' ⊢
    obtain ⟨y, hyt, hby⟩ := hb'
    exact ⟨y, hyt, (dist_triangle a b y).trans_lt (by linarith)⟩
  exact ⟨⟨A, A.nonempty, A.isClosed, htot⟩, SetLike.coe_injective (by simp [coe_toClosedBoundeds])⟩

/-- The union of a compact family in `PrecompactClosed X` is totally bounded in `X`. -/
theorem totallyBounded_biUnion_of_isCompact {C : Set (PrecompactClosed X)} (hC : IsCompact C) :
    TotallyBounded (⋃ A ∈ C, (A : Set X)) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨u, -, hu_cov⟩ := hC.elim_nhds_subcover (fun B ↦ Metric.ball B (ε / 2))
    fun B _ ↦ Metric.ball_mem_nhds B (half_pos hε)
  choose S hSfin hScov using fun B : PrecompactClosed X ↦
    Metric.totallyBounded_iff.mp B.totallyBounded (ε / 2) (half_pos hε)
  refine ⟨⋃ B ∈ (u : Set (PrecompactClosed X)), S B,
    u.finite_toSet.biUnion fun B _ ↦ hSfin B, fun x hx ↦ ?_⟩
  simp only [mem_iUnion, SetLike.mem_coe, exists_prop] at hx
  rcases hx with ⟨A, hAC, hxA⟩
  obtain ⟨B, hBu, hAB⟩ := mem_iUnion₂.mp (hu_cov hAC)
  have hAB' : dist A.toClosedBoundeds B.toClosedBoundeds < ε / 2 := by
    simpa [dist_toClosedBoundeds] using hAB
  have hlt : infDist x (B : Set X) < ε / 2 :=
    (ClosedBoundeds.infDist_le_dist_of_mem (t := B.toClosedBoundeds)
      (mem_toClosedBoundeds.mpr hxA)).trans_lt hAB'
  obtain ⟨b, hbB, hxb⟩ := (Metric.infDist_lt_iff B.nonempty).mp hlt
  have hbc := hScov B hbB
  simp only [mem_iUnion, Metric.mem_ball, exists_prop] at hbc ⊢
  obtain ⟨y, hyS, hby⟩ := hbc
  exact ⟨y, ⟨B, hBu, hyS⟩, (dist_triangle x b y).trans_lt (by linarith)⟩

/-- If `C : Set (PrecompactClosed X)` is compact and nonempty, the closure of its union lies
in `PrecompactClosed X`. -/
noncomputable def closureBiUnion {C : Set (PrecompactClosed X)} (hCne : C.Nonempty)
    (hC : IsCompact C) : PrecompactClosed X where
  carrier := closure (⋃ A ∈ C, (A : Set X))
  nonempty' := by
    obtain ⟨A, hAC⟩ := hCne
    obtain ⟨a, ha⟩ := A.nonempty
    exact ⟨a, subset_closure (mem_biUnion hAC ha)⟩
  isClosed' := isClosed_closure
  totallyBounded' := (totallyBounded_biUnion_of_isCompact hC).closure

/-- Coercion of `closureBiUnion hCne hC` to `Set X`. -/
@[simp, grind =] theorem coe_closureBiUnion {C : Set (PrecompactClosed X)} (hCne : C.Nonempty)
    (hC : IsCompact C) :
    (closureBiUnion hCne hC : Set X) = closure (⋃ A ∈ C, (A : Set X)) := by rfl

/-- Embed `x : X` as the singleton `{x}` in `PrecompactClosed X` (when `X` is $T_1$). -/
def ofSingleton [T1Space X] (x : X) : PrecompactClosed X where
  carrier := {x}
  nonempty' := singleton_nonempty x
  isClosed' := isClosed_singleton
  totallyBounded' := totallyBounded_singleton x

/-- Definitional unfolding of `PrecompactClosed.ofSingleton`. -/
theorem ofSingleton_def [T1Space X] (x : X) :
    ofSingleton x =
      ⟨{x}, singleton_nonempty x, isClosed_singleton, totallyBounded_singleton x⟩ := by
  rfl

/-- Coercion of `ofSingleton x` in `PrecompactClosed X` equals `{x}`. -/
@[simp, grind =] theorem coe_ofSingleton [T1Space X] (x : X) :
    ((ofSingleton x : PrecompactClosed X) : Set X) = {x} := by rfl

/-- Membership characterization for `PrecompactClosed.ofSingleton`. -/
@[simp, grind =] theorem mem_ofSingleton [T1Space X] {x y : X} :
    y ∈ ofSingleton x ↔ y = x := by rfl

/-- Image of `PrecompactClosed.ofSingleton x` under `toClosedBoundeds` is
`ClosedBoundeds.singleton`. -/
@[simp, grind =] theorem toClosedBoundeds_ofSingleton [T1Space X] (x : X) :
    (ofSingleton x).toClosedBoundeds = ClosedBoundeds.singleton x := by
  apply SetLike.coe_injective
  simp [coe_toClosedBoundeds, coe_ofSingleton]

/-- Hausdorff distance between singletons in `PrecompactClosed X` equals point distance. -/
@[simp, grind =] theorem dist_ofSingleton [T1Space X] (x y : X) :
    dist (ofSingleton x) (ofSingleton y) = dist x y := by simp [dist_def]

/-- The singleton embedding `X → PrecompactClosed X` is an isometry. -/
theorem isometry_ofSingleton [T1Space X] : Isometry (ofSingleton (X := X)) :=
  Isometry.of_dist_eq dist_ofSingleton

/-- When `X` is nonempty and $T_1$, `PrecompactClosed X` is nonempty. -/
instance instNonempty [Nonempty X] [T1Space X] : Nonempty (PrecompactClosed X) :=
  ⟨ofSingleton (Classical.arbitrary X)⟩

/-- When `X` is nontrivial and $T_1$, `PrecompactClosed X` is nontrivial. -/
instance instNontrivial [Nontrivial X] [T1Space X] : Nontrivial (PrecompactClosed X) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact ⟨ofSingleton x, ofSingleton y, fun h ↦ hxy <|
    Set.singleton_injective (by simpa [coe_ofSingleton] using congrArg SetLike.coe h)⟩

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X]

/-- On a metric space `X`, Hausdorff distance makes `PrecompactClosed X` a metric space. -/
noncomputable instance instMetricSpace : MetricSpace (PrecompactClosed X) where
  __ := instPseudoMetricSpace
  eq_of_dist_eq_zero h := toClosedBoundeds_injective <|
    dist_eq_zero.mp (by simpa [dist_toClosedBoundeds] using h)

/-- Map `A : PrecompactClosed X` to its compact closure `cl_{\widetilde{X}}(A)` in the
completion `UniformSpace.Completion X`. -/
noncomputable def toCompletionCompacts (A : PrecompactClosed X) :
    NonemptyCompacts (UniformSpace.Completion X) where
  carrier := closure (((↑) : X → UniformSpace.Completion X) '' (A : Set X))
  isCompact' := by
    have htb : TotallyBounded
        (closure (((↑) : X → UniformSpace.Completion X) '' (A : Set X))) :=
      (A.totallyBounded.image (UniformSpace.Completion.uniformContinuous_coe X)).closure
    exact isCompact_iff_totallyBounded_isComplete.mpr ⟨htb, isClosed_closure.isComplete⟩
  nonempty' := (A.nonempty.image _).closure

/-- Definitional unfolding of `PrecompactClosed.toCompletionCompacts`. -/
theorem toCompletionCompacts_def (A : PrecompactClosed X) :
    (A.toCompletionCompacts : Set (UniformSpace.Completion X)) =
      closure (((↑) : X → UniformSpace.Completion X) '' (A : Set X)) := by rfl

/-- Coercion of `A.toCompletionCompacts` to a set equals the completion closure of `A`. -/
theorem coe_toCompletionCompacts (A : PrecompactClosed X) :
    (A.toCompletionCompacts : Set (UniformSpace.Completion X)) =
      closure (((↑) : X → UniformSpace.Completion X) '' (A : Set X)) := by rfl

/-- Completion closure of a singleton `{x}` in `PrecompactClosed X` is `{↑x}`. -/
@[simp, grind =] theorem toCompletionCompacts_ofSingleton (x : X) :
    (ofSingleton x).toCompletionCompacts = {(x : UniformSpace.Completion X)} := by
  ext z
  simp [coe_toCompletionCompacts]

/-- `PrecompactClosed.toCompletionCompacts` preserves Hausdorff distance identically. -/
@[simp, grind =] theorem dist_toCompletionCompacts (A B : PrecompactClosed X) :
    dist A.toCompletionCompacts B.toCompletionCompacts = dist A B := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, coe_toCompletionCompacts,
    coe_toCompletionCompacts, Metric.hausdorffDist_closure,
    Metric.hausdorffDist_image UniformSpace.Completion.coe_isometry, dist_def]

/-- `PrecompactClosed.toCompletionCompacts` is an isometric embedding into
`NonemptyCompacts (UniformSpace.Completion X)`. -/
theorem isometry_toCompletionCompacts : Isometry (toCompletionCompacts (X := X)) :=
  Isometry.of_dist_eq dist_toCompletionCompacts

/-- Intersecting the completion closure of `A : PrecompactClosed X` back with `X` recovers `A`. -/
@[simp, grind =] theorem preimage_coe_toCompletionCompacts (A : PrecompactClosed X) :
    ((↑) : X → UniformSpace.Completion X) ⁻¹'
      (A.toCompletionCompacts : Set (UniformSpace.Completion X)) = A := by
  rw [coe_toCompletionCompacts,
    ← (UniformSpace.Completion.isDenseInducing_coe
      (α := X)).isInducing.closure_eq_preimage_closure_image,
    A.isClosed.closure_eq]

/-- Membership characterization for points of `X` in `A.toCompletionCompacts`. -/
@[simp, grind =] theorem coe_mem_toCompletionCompacts_iff (A : PrecompactClosed X) (x : X) :
    (x : UniformSpace.Completion X) ∈ A.toCompletionCompacts ↔ x ∈ A := by
  rw [← SetLike.mem_coe, ← mem_preimage, preimage_coe_toCompletionCompacts, SetLike.mem_coe]

/-- Every `x : X` attains its distance to `A : PrecompactClosed X` at a point
`a' ∈ cl_{\widetilde{X}}(A)` in the completion. -/
theorem exists_mem_completion_dist_eq (x : X) (A : PrecompactClosed X) :
    ∃ a' ∈ A.toCompletionCompacts,
      dist (x : UniformSpace.Completion X) a' = infDist x (A : Set X) := by
  obtain ⟨a', ha', heq⟩ :=
    A.toCompletionCompacts.isCompact.exists_infDist_eq_dist
      A.toCompletionCompacts.nonempty (x : UniformSpace.Completion X)
  refine ⟨a', ha', heq.symm.trans ?_⟩
  rw [coe_toCompletionCompacts, Metric.infDist_closure,
    Metric.infDist_image UniformSpace.Completion.coe_isometry]

/-- In a complete metric space, every `PrecompactClosed X` is compact and yields a
`NonemptyCompacts X`. -/
def toNonemptyCompacts [CompleteSpace X] (A : PrecompactClosed X) : NonemptyCompacts X where
  carrier := A
  isCompact' :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨A.totallyBounded, A.isClosed.isComplete⟩
  nonempty' := A.nonempty

/-- Definitional unfolding of `PrecompactClosed.toNonemptyCompacts`. -/
theorem toNonemptyCompacts_def [CompleteSpace X] (A : PrecompactClosed X) :
    A.toNonemptyCompacts =
      ⟨⟨A, isCompact_iff_totallyBounded_isComplete.mpr
        ⟨A.totallyBounded, A.isClosed.isComplete⟩⟩, A.nonempty⟩ := by rfl

/-- Coercion of `A.toNonemptyCompacts` to `Set X` equals `(A : Set X)`. -/
@[simp, grind =] theorem coe_toNonemptyCompacts [CompleteSpace X] (A : PrecompactClosed X) :
    (A.toNonemptyCompacts : Set X) = A := by rfl

/-- Membership characterization for `PrecompactClosed.toNonemptyCompacts`. -/
@[simp, grind =] theorem mem_toNonemptyCompacts [CompleteSpace X] {A : PrecompactClosed X}
    {x : X} : x ∈ A.toNonemptyCompacts ↔ x ∈ A := by rfl

/-- `PrecompactClosed.toNonemptyCompacts` preserves Hausdorff distance. -/
@[simp, grind =] theorem dist_toNonemptyCompacts [CompleteSpace X] (A B : PrecompactClosed X) :
    dist A.toNonemptyCompacts B.toNonemptyCompacts = dist A B := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, coe_toNonemptyCompacts,
    coe_toNonemptyCompacts, dist_def]

/-- `PrecompactClosed.toNonemptyCompacts` is an isometry. -/
theorem isometry_toNonemptyCompacts [CompleteSpace X] :
    Isometry (toNonemptyCompacts (X := X)) :=
  Isometry.of_dist_eq dist_toNonemptyCompacts

end Metric

end PrecompactClosed

namespace ClosedBoundeds

section Proper

variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X]

/-- In a proper pseudometric space, every `ClosedBoundeds X` is compact, hence lies in
`PrecompactClosed X`. -/
def toPrecompactClosed (A : ClosedBoundeds X) : PrecompactClosed X where
  carrier := A
  nonempty' := A.nonempty
  isClosed' := A.isClosed
  totallyBounded' := (Metric.isCompact_of_isClosed_isBounded A.isClosed A.isBounded).totallyBounded

/-- Definitional unfolding of `ClosedBoundeds.toPrecompactClosed`. -/
theorem toPrecompactClosed_def (A : ClosedBoundeds X) :
    A.toPrecompactClosed =
      ⟨A, A.nonempty, A.isClosed,
        (Metric.isCompact_of_isClosed_isBounded A.isClosed A.isBounded).totallyBounded⟩ := by
  rfl

/-- Coercion of `A.toPrecompactClosed` to `Set X` equals `(A : Set X)`. -/
@[simp, grind =] theorem coe_toPrecompactClosed (A : ClosedBoundeds X) :
    (A.toPrecompactClosed : Set X) = A := by rfl

/-- Membership characterization for `ClosedBoundeds.toPrecompactClosed`. -/
@[simp, grind =] theorem mem_toPrecompactClosed {A : ClosedBoundeds X} {x : X} :
    x ∈ A.toPrecompactClosed ↔ x ∈ A := by rfl

/-- `ClosedBoundeds.toPrecompactClosed` is injective. -/
theorem toPrecompactClosed_injective : Function.Injective (toPrecompactClosed (X := X)) :=
  fun _ _ h ↦ SetLike.coe_injective <| by
    simpa [coe_toPrecompactClosed] using congrArg (fun C : PrecompactClosed X ↦ (C : Set X)) h

/-- `ClosedBoundeds.toPrecompactClosed` preserves Hausdorff distance identically. -/
@[simp, grind =] theorem dist_toPrecompactClosed (A B : ClosedBoundeds X) :
    dist A.toPrecompactClosed B.toPrecompactClosed = dist A B := by
  rw [PrecompactClosed.dist_def, dist_eq, coe_toPrecompactClosed, coe_toPrecompactClosed]

/-- `ClosedBoundeds.toPrecompactClosed` is an isometry. -/
theorem isometry_toPrecompactClosed : Isometry (toPrecompactClosed (X := X)) :=
  Isometry.of_dist_eq dist_toPrecompactClosed

end Proper

end ClosedBoundeds

end Metric

/-! ### Compact Hyperspace Embeddings -/

namespace TopologicalSpace.NonemptyCompacts

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] [T2Space X]

/-- Embed `NonemptyCompacts X` into `Metric.PrecompactClosed X`. -/
def toPrecompactClosed (K : NonemptyCompacts X) : Metric.PrecompactClosed X where
  carrier := K
  nonempty' := K.nonempty
  isClosed' := K.isCompact.isClosed
  totallyBounded' := K.isCompact.totallyBounded

/-- Definitional unfolding of `NonemptyCompacts.toPrecompactClosed`. -/
theorem toPrecompactClosed_def (K : NonemptyCompacts X) :
    K.toPrecompactClosed =
      ⟨K, K.nonempty, K.isCompact.isClosed, K.isCompact.totallyBounded⟩ := by rfl

/-- Coercion of `K.toPrecompactClosed` to `Set X` equals `(K : Set X)`. -/
@[simp, grind =] theorem coe_toPrecompactClosed (K : NonemptyCompacts X) :
    (K.toPrecompactClosed : Set X) = K := by rfl

/-- Membership characterization for `NonemptyCompacts.toPrecompactClosed`. -/
@[simp, grind =] theorem mem_toPrecompactClosed {K : NonemptyCompacts X} {x : X} :
    x ∈ K.toPrecompactClosed ↔ x ∈ K := by rfl

/-- `NonemptyCompacts.toPrecompactClosed` is injective. -/
theorem toPrecompactClosed_injective : Function.Injective (toPrecompactClosed (X := X)) :=
  fun _ _ h ↦ NonemptyCompacts.ext <| by
    simpa [coe_toPrecompactClosed] using
      congrArg (SetLike.coe : Metric.PrecompactClosed X → Set X) h

/-- Compatibility of `NonemptyCompacts.toPrecompactClosed` with `toClosedBoundeds`. -/
@[simp, grind =] theorem toClosedBoundeds_toPrecompactClosed (K : NonemptyCompacts X) :
    K.toPrecompactClosed.toClosedBoundeds = K.toClosedBoundeds := by
  apply SetLike.coe_injective
  simp [Metric.PrecompactClosed.coe_toClosedBoundeds, coe_toPrecompactClosed]

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X]

/-- `NonemptyCompacts.toPrecompactClosed` preserves Hausdorff distance identically. -/
@[simp, grind =] theorem dist_toPrecompactClosed (K₁ K₂ : NonemptyCompacts X) :
    dist K₁.toPrecompactClosed K₂.toPrecompactClosed = dist K₁ K₂ := by
  rw [Metric.PrecompactClosed.dist_def, NonemptyCompacts.dist_eq, coe_toPrecompactClosed,
    coe_toPrecompactClosed]

/-- `NonemptyCompacts.toPrecompactClosed` is an isometry. -/
theorem isometry_toPrecompactClosed : Isometry (toPrecompactClosed (X := X)) :=
  Isometry.of_dist_eq dist_toPrecompactClosed

end Metric

end TopologicalSpace.NonemptyCompacts

/-! ### Finite Subset Bridges on `Metric.NonemptyFinset` and `Metric.FiniteSubset` -/

namespace Metric

namespace NonemptyFinset

section Basic

variable {X : Type*}

/-- Embed `x : X` as the singleton `{x}` in `Metric.NonemptyFinset X`. -/
def ofSingleton (x : X) : NonemptyFinset X :=
  ⟨{x}, Finset.singleton_nonempty x⟩

/-- Definitional unfolding of `NonemptyFinset.ofSingleton`. -/
theorem ofSingleton_def (x : X) :
    ofSingleton x = ⟨{x}, Finset.singleton_nonempty x⟩ := by rfl

/-- The underlying `Finset` of `NonemptyFinset.ofSingleton x` is `{x}`. -/
@[simp, grind =] theorem ofSingleton_val (x : X) : (ofSingleton x).1 = {x} := by rfl

/-- The underlying `Set` of `NonemptyFinset.ofSingleton x` is `{x}`. -/
theorem coe_ofSingleton (x : X) : ((ofSingleton x).1 : Set X) = {x} := by
  simp

/-- Membership characterization for `NonemptyFinset.ofSingleton`. -/
theorem mem_ofSingleton {x y : X} : y ∈ (ofSingleton x).1 ↔ y = x := by
  simp

/-- `NonemptyFinset.ofSingleton` is injective. -/
theorem ofSingleton_injective : Function.Injective (ofSingleton (X := X)) :=
  fun _ _ h ↦ Finset.singleton_injective (by
    simpa [ofSingleton_val] using congrArg Subtype.val h)

/-- Construct the unordered pair `{x, y}` in `Metric.NonemptyFinset X`. -/
noncomputable def ofPair (x y : X) : NonemptyFinset X := by
  classical exact ⟨{x, y}, Finset.insert_nonempty x {y}⟩

/-- Under `[DecidableEq X]`, the underlying `Finset` of `NonemptyFinset.ofPair x y` is `{x, y}`. -/
theorem ofPair_val [DecidableEq X] (x y : X) : (ofPair x y).1 = {x, y} := by
  ext z
  classical simp [ofPair]

/-- Membership characterization for `NonemptyFinset.ofPair`. -/
@[simp, grind =] theorem mem_ofPair (x y z : X) :
    z ∈ (ofPair x y).1 ↔ z = x ∨ z = y := by
  classical simp [ofPair]

/-- The underlying `Set` of `NonemptyFinset.ofPair x y` is `{x, y}`. -/
@[simp, grind =] theorem coe_ofPair (x y : X) :
    ((ofPair x y).1 : Set X) = {x, y} := by
  ext z; simp

/-- `NonemptyFinset.ofPair` is symmetric in its two points. -/
theorem ofPair_comm (x y : X) : ofPair x y = ofPair y x := by
  apply Subtype.ext; ext z; simp [or_comm]

/-- On equal points, `NonemptyFinset.ofPair x x` collapses to `ofSingleton x`. -/
@[simp] theorem ofPair_self (x : X) : ofPair x x = ofSingleton x := by
  apply Subtype.ext; ext z; simp

end Basic

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] [T1Space X]

/-- Embed `NonemptyFinset X` into `PrecompactClosed X`. -/
def toPrecompactClosed (A : NonemptyFinset X) : PrecompactClosed X where
  carrier := (A.1 : Set X)
  nonempty' := A.2
  isClosed' := A.1.finite_toSet.isClosed
  totallyBounded' := A.1.finite_toSet.isCompact.totallyBounded

/-- Definitional unfolding of `NonemptyFinset.toPrecompactClosed`. -/
theorem toPrecompactClosed_def (A : NonemptyFinset X) :
    A.toPrecompactClosed =
      ⟨(A.1 : Set X), A.2, A.1.finite_toSet.isClosed,
        A.1.finite_toSet.isCompact.totallyBounded⟩ := by rfl

/-- Coercion of `A.toPrecompactClosed` to `Set X` equals `(A.1 : Set X)`. -/
@[simp, grind =] theorem coe_toPrecompactClosed (A : NonemptyFinset X) :
    (A.toPrecompactClosed : Set X) = (A.1 : Set X) := by rfl

/-- Membership characterization for `NonemptyFinset.toPrecompactClosed`. -/
@[simp, grind =] theorem mem_toPrecompactClosed {A : NonemptyFinset X} {x : X} :
    x ∈ A.toPrecompactClosed ↔ x ∈ A.1 := by rfl

/-- `NonemptyFinset.toPrecompactClosed` is injective. -/
theorem toPrecompactClosed_injective : Function.Injective (toPrecompactClosed (X := X)) :=
  fun _ _ h ↦ Subtype.ext <| Finset.coe_injective <| by
    simpa [coe_toPrecompactClosed] using congrArg (SetLike.coe : PrecompactClosed X → Set X) h

/-- Image of `NonemptyFinset.ofSingleton x` under `toPrecompactClosed` is
`PrecompactClosed.ofSingleton x`. -/
@[simp, grind =] theorem toPrecompactClosed_ofSingleton (x : X) :
    (ofSingleton x).toPrecompactClosed = PrecompactClosed.ofSingleton x := by
  apply SetLike.coe_injective; simp

/-- Embed `NonemptyFinset X` into `ClosedBoundeds X`. -/
def toClosedBoundeds (A : NonemptyFinset X) : ClosedBoundeds X :=
  A.toPrecompactClosed.toClosedBoundeds

/-- Definitional unfolding of `NonemptyFinset.toClosedBoundeds`. -/
theorem toClosedBoundeds_def (A : NonemptyFinset X) :
    A.toClosedBoundeds = A.toPrecompactClosed.toClosedBoundeds := by rfl

/-- Coercion of `A.toClosedBoundeds` to `Set X` equals `(A.1 : Set X)`. -/
@[simp, grind =] theorem coe_toClosedBoundeds (A : NonemptyFinset X) :
    (A.toClosedBoundeds : Set X) = (A.1 : Set X) := by rfl

/-- Membership characterization for `NonemptyFinset.toClosedBoundeds`. -/
@[simp, grind =] theorem mem_toClosedBoundeds {A : NonemptyFinset X} {x : X} :
    x ∈ A.toClosedBoundeds ↔ x ∈ A.1 := by rfl

/-- `NonemptyFinset.toClosedBoundeds` is injective. -/
theorem toClosedBoundeds_injective : Function.Injective (toClosedBoundeds (X := X)) :=
  fun A B h ↦ toPrecompactClosed_injective <| PrecompactClosed.toClosedBoundeds_injective <| by
    simpa [toClosedBoundeds_def] using h

/-- Image of `NonemptyFinset.ofSingleton x` under `toClosedBoundeds` is
`ClosedBoundeds.singleton x`. -/
@[simp, grind =] theorem toClosedBoundeds_ofSingleton (x : X) :
    (ofSingleton x).toClosedBoundeds = ClosedBoundeds.singleton x := by
  apply SetLike.coe_injective; simp

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X]

/-- Hausdorff distance between singletons in `NonemptyFinset X` equals point distance. -/
@[simp, grind =] theorem dist_ofSingleton (x y : X) :
    dist (ofSingleton x) (ofSingleton y) = dist x y := by
  rw [nonemptyFinset_dist_eq, coe_ofSingleton, coe_ofSingleton, Metric.hausdorffDist_singleton]

/-- The singleton embedding `X → NonemptyFinset X` is an isometry. -/
theorem isometry_ofSingleton : Isometry (ofSingleton (X := X)) :=
  Isometry.of_dist_eq dist_ofSingleton

/-- `NonemptyFinset.toPrecompactClosed` preserves Hausdorff distance identically. -/
@[simp, grind =] theorem dist_toPrecompactClosed (A B : NonemptyFinset X) :
    dist A.toPrecompactClosed B.toPrecompactClosed = dist A B := by
  rw [PrecompactClosed.dist_def, nonemptyFinset_dist_eq, coe_toPrecompactClosed,
    coe_toPrecompactClosed]

/-- `NonemptyFinset.toPrecompactClosed` is an isometry. -/
theorem isometry_toPrecompactClosed : Isometry (toPrecompactClosed (X := X)) :=
  Isometry.of_dist_eq dist_toPrecompactClosed

/-- `NonemptyFinset.toClosedBoundeds` preserves Hausdorff distance identically. -/
@[simp, grind =] theorem dist_toClosedBoundeds (A B : NonemptyFinset X) :
    dist A.toClosedBoundeds B.toClosedBoundeds = dist A B := by
  rw [toClosedBoundeds_def A, toClosedBoundeds_def B, PrecompactClosed.dist_toClosedBoundeds,
    dist_toPrecompactClosed]

/-- `NonemptyFinset.toClosedBoundeds` is an isometry. -/
theorem isometry_toClosedBoundeds : Isometry (toClosedBoundeds (X := X)) :=
  Isometry.of_dist_eq dist_toClosedBoundeds

end Metric

end NonemptyFinset

namespace FiniteSubset

section Basic

variable {X : Type*} {n : ℕ}

/-- Embed `FiniteSubset X n` into `NonemptyFinset X`. -/
def toNonemptyFinset (A : FiniteSubset X n) : NonemptyFinset X :=
  ⟨A.val, A.nonempty⟩

/-- Definitional unfolding of `FiniteSubset.toNonemptyFinset`. -/
theorem toNonemptyFinset_def (A : FiniteSubset X n) :
    A.toNonemptyFinset = ⟨A.val, A.nonempty⟩ := by rfl

/-- The underlying `Finset` of `A.toNonemptyFinset` is `A.val`. -/
@[simp, grind =] theorem toNonemptyFinset_val (A : FiniteSubset X n) :
    A.toNonemptyFinset.1 = A.val := by rfl

/-- The underlying `Set` of `A.toNonemptyFinset` equals `A.toSet`. -/
theorem coe_toNonemptyFinset (A : FiniteSubset X n) :
    (A.toNonemptyFinset.1 : Set X) = A.toSet := by
  rw [toNonemptyFinset_val, toSet_def]

/-- Membership characterization for `FiniteSubset.toNonemptyFinset`. -/
theorem mem_toNonemptyFinset {A : FiniteSubset X n} {x : X} :
    x ∈ A.toNonemptyFinset.1 ↔ x ∈ A.val := by
  rw [toNonemptyFinset_val]

/-- `FiniteSubset.toNonemptyFinset` is injective. -/
theorem toNonemptyFinset_injective : Function.Injective (toNonemptyFinset (X := X) (n := n)) :=
  fun _ _ h ↦ FiniteSubset.ext <| by
    simpa [toNonemptyFinset_val] using congrArg Subtype.val h

end Basic

section Topological

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- Embed `FiniteSubset X n` into `NonemptyCompacts X`. -/
def toNonemptyCompacts (A : FiniteSubset X n) : NonemptyCompacts X :=
  A.toNonemptyFinset.toNonemptyCompacts

/-- Definitional unfolding of `FiniteSubset.toNonemptyCompacts`. -/
theorem toNonemptyCompacts_def (A : FiniteSubset X n) :
    A.toNonemptyCompacts = A.toNonemptyFinset.toNonemptyCompacts := by rfl

/-- Coercion of `A.toNonemptyCompacts` to `Set X` equals `A.toSet`. -/
@[simp, grind =] theorem coe_toNonemptyCompacts (A : FiniteSubset X n) :
    (A.toNonemptyCompacts : Set X) = A.toSet := by
  rw [toNonemptyCompacts_def, NonemptyFinset.toNonemptyCompacts_coe, coe_toNonemptyFinset]

/-- Membership characterization for `FiniteSubset.toNonemptyCompacts`. -/
@[simp, grind =] theorem mem_toNonemptyCompacts {A : FiniteSubset X n} {x : X} :
    x ∈ A.toNonemptyCompacts ↔ x ∈ A.val := by
  rw [← SetLike.mem_coe, coe_toNonemptyCompacts, mem_toSet]

/-- `FiniteSubset.toNonemptyCompacts` is injective. -/
theorem toNonemptyCompacts_injective :
    Function.Injective (toNonemptyCompacts (X := X) (n := n)) :=
  NonemptyFinset.toNonemptyCompacts_injective.comp toNonemptyFinset_injective

end Topological

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] [T1Space X] {n : ℕ}

/-- Embed `FiniteSubset X n` into `PrecompactClosed X`. -/
def toPrecompactClosed (A : FiniteSubset X n) : PrecompactClosed X :=
  A.toNonemptyFinset.toPrecompactClosed

/-- Definitional unfolding of `FiniteSubset.toPrecompactClosed`. -/
theorem toPrecompactClosed_def (A : FiniteSubset X n) :
    A.toPrecompactClosed = A.toNonemptyFinset.toPrecompactClosed := by rfl

/-- Coercion of `A.toPrecompactClosed` to `Set X` equals `A.toSet`. -/
@[simp, grind =] theorem coe_toPrecompactClosed (A : FiniteSubset X n) :
    (A.toPrecompactClosed : Set X) = A.toSet := by
  rw [toPrecompactClosed_def, NonemptyFinset.coe_toPrecompactClosed, coe_toNonemptyFinset]

/-- Membership characterization for `FiniteSubset.toPrecompactClosed`. -/
@[simp, grind =] theorem mem_toPrecompactClosed {A : FiniteSubset X n} {x : X} :
    x ∈ A.toPrecompactClosed ↔ x ∈ A.val := by
  rw [← SetLike.mem_coe, coe_toPrecompactClosed, mem_toSet]

/-- `FiniteSubset.toPrecompactClosed` is injective. -/
theorem toPrecompactClosed_injective :
    Function.Injective (toPrecompactClosed (X := X) (n := n)) :=
  NonemptyFinset.toPrecompactClosed_injective.comp toNonemptyFinset_injective

/-- `FiniteSubset.toPrecompactClosed` preserves Hausdorff distance identically. -/
@[simp, grind =] theorem dist_toPrecompactClosed (A B : FiniteSubset X n) :
    dist A.toPrecompactClosed B.toPrecompactClosed = dist A B := by
  rw [PrecompactClosed.dist_def, dist_def, coe_toPrecompactClosed, coe_toPrecompactClosed,
    toSet_def, toSet_def]

/-- `FiniteSubset.toPrecompactClosed` is an isometry. -/
theorem isometry_toPrecompactClosed : Isometry (toPrecompactClosed (X := X) (n := n)) :=
  Isometry.of_dist_eq dist_toPrecompactClosed

/-- Embed `FiniteSubset X n` into `ClosedBoundeds X`. -/
def toClosedBoundeds (A : FiniteSubset X n) : ClosedBoundeds X :=
  A.toPrecompactClosed.toClosedBoundeds

/-- Definitional unfolding of `FiniteSubset.toClosedBoundeds`. -/
theorem toClosedBoundeds_def (A : FiniteSubset X n) :
    A.toClosedBoundeds = A.toPrecompactClosed.toClosedBoundeds := by rfl

/-- Coercion of `A.toClosedBoundeds` to `Set X` equals `A.toSet`. -/
@[simp, grind =] theorem coe_toClosedBoundeds (A : FiniteSubset X n) :
    (A.toClosedBoundeds : Set X) = A.toSet := by
  rw [toClosedBoundeds_def, PrecompactClosed.coe_toClosedBoundeds, coe_toPrecompactClosed]

/-- Membership characterization for `FiniteSubset.toClosedBoundeds`. -/
@[simp, grind =] theorem mem_toClosedBoundeds {A : FiniteSubset X n} {x : X} :
    x ∈ A.toClosedBoundeds ↔ x ∈ A.val := by
  rw [← SetLike.mem_coe, coe_toClosedBoundeds, mem_toSet]

/-- `FiniteSubset.toClosedBoundeds` is injective. -/
theorem toClosedBoundeds_injective : Function.Injective (toClosedBoundeds (X := X) (n := n)) :=
  PrecompactClosed.toClosedBoundeds_injective.comp toPrecompactClosed_injective

/-- `FiniteSubset.toClosedBoundeds` preserves Hausdorff distance identically. -/
@[simp, grind =] theorem dist_toClosedBoundeds (A B : FiniteSubset X n) :
    dist A.toClosedBoundeds B.toClosedBoundeds = dist A B := by
  rw [toClosedBoundeds_def A, toClosedBoundeds_def B, PrecompactClosed.dist_toClosedBoundeds,
    dist_toPrecompactClosed]

/-- `FiniteSubset.toClosedBoundeds` is an isometry. -/
theorem isometry_toClosedBoundeds : Isometry (toClosedBoundeds (X := X) (n := n)) :=
  Isometry.of_dist_eq dist_toClosedBoundeds

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X] {n : ℕ}

/-- `FiniteSubset.toNonemptyFinset` preserves Hausdorff distance identically. -/
@[simp, grind =] theorem dist_toNonemptyFinset (A B : FiniteSubset X n) :
    dist A.toNonemptyFinset B.toNonemptyFinset = dist A B := by
  rw [nonemptyFinset_dist_eq, coe_toNonemptyFinset, coe_toNonemptyFinset, dist_def, toSet_def,
    toSet_def]

/-- `FiniteSubset.toNonemptyFinset` is an isometry. -/
theorem isometry_toNonemptyFinset : Isometry (toNonemptyFinset (X := X) (n := n)) :=
  Isometry.of_dist_eq dist_toNonemptyFinset

/-- `FiniteSubset.toNonemptyCompacts` preserves Hausdorff distance identically. -/
@[simp, grind =] theorem dist_toNonemptyCompacts (A B : FiniteSubset X n) :
    dist A.toNonemptyCompacts B.toNonemptyCompacts = dist A B := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, coe_toNonemptyCompacts, coe_toNonemptyCompacts,
    dist_def, toSet_def, toSet_def]

/-- `FiniteSubset.toNonemptyCompacts` is an isometry. -/
theorem isometry_toNonemptyCompacts : Isometry (toNonemptyCompacts (X := X) (n := n)) :=
  Isometry.of_dist_eq dist_toNonemptyCompacts

end Metric

end FiniteSubset

/-! ### Separation Examples on `ℝ` and `ℚ` -/

section Witnesses

/-- The whole line `Set.univ : Set ℝ` is closed and nonempty (`⊤ : Closeds ℝ`), yet is
unbounded and hence does not belong to `ClosedBoundeds ℝ`. -/
theorem not_exists_closedBoundeds_univ_real :
    ¬ ∃ A : ClosedBoundeds ℝ, (A : Set ℝ) = univ := by
  rintro ⟨A, hA⟩
  exact not_isClosedBounded_univ_real (hA ▸ A.isClosedBounded)

/-- The top element `⊤ : Closeds ℝ` is not in the range of `ClosedBoundeds.toCloseds`. -/
theorem not_exists_closedBoundeds_toCloseds_top_real :
    ¬ ∃ A : ClosedBoundeds ℝ, A.toCloseds = ⊤ := by
  rintro ⟨A, hA⟩
  exact not_exists_closedBoundeds_univ_real ⟨A, congrArg (SetLike.coe : Closeds ℝ → Set ℝ) hA⟩

/-- The set `{q : ℚ | 0 ≤ q ∧ q ^ 2 ≤ 2}` is closed and totally bounded in `ℚ`
(`PrecompactClosed ℚ`), yet is not compact in `ℚ`. -/
theorem exists_precompactClosed_noncompact_rat :
    ∃ A : PrecompactClosed ℚ, ¬ IsCompact (A : Set ℚ) := by
  let S : Set ℚ := {q : ℚ | 0 ≤ q ∧ q ^ 2 ≤ 2}
  have hSsub : S ⊆ Icc (0 : ℚ) 2 := fun q ⟨hq0, hq2⟩ ↦ ⟨hq0, by nlinarith⟩
  have hSclosed : IsClosed S :=
    (isClosed_Ici.preimage continuous_id).inter (isClosed_Iic.preimage (continuous_pow 2))
  have hStb : TotallyBounded S := by
    refine TotallyBounded.subset hSsub ?_
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    let f : Fin (2 * (N + 1) + 1) → ℚ := fun k ↦ (k : ℚ) / (N + 1 : ℚ)
    refine ⟨range f, finite_range f, fun q hq ↦ ?_⟩
    have hq0 : (0 : ℚ) ≤ q := hq.1
    have hq2 : q ≤ 2 := hq.2
    let k : ℕ := Nat.floor (q * ((N : ℚ) + 1))
    have hqN : 0 ≤ q * ((N : ℚ) + 1) := mul_nonneg hq0 (by positivity)
    have hk0 : (k : ℚ) ≤ q * ((N : ℚ) + 1) := Nat.floor_le hqN
    have hk1 : q * ((N : ℚ) + 1) < (k : ℚ) + 1 := Nat.lt_floor_add_one _
    have hk_le : k ≤ 2 * (N + 1) := by
      rw [← @Nat.cast_le ℚ]
      calc
        (k : ℚ) ≤ q * ((N : ℚ) + 1) := hk0
        _ ≤ 2 * ((N : ℚ) + 1) := by nlinarith
        _ = ((2 * (N + 1) : ℕ) : ℚ) := by push_cast; ring
    refine mem_iUnion₂.mpr ⟨f ⟨k, Nat.lt_succ_of_le hk_le⟩, mem_range_self _, ?_⟩
    rw [Metric.mem_ball, Rat.dist_eq]
    have hN1q : (0 : ℚ) < (N : ℚ) + 1 := by positivity
    have hdiff : 0 ≤ q - (k : ℚ) / ((N : ℚ) + 1) :=
      sub_nonneg.mpr ((div_le_iff₀ hN1q).mpr hk0)
    have hdiff_lt : q - (k : ℚ) / ((N : ℚ) + 1) < 1 / ((N : ℚ) + 1) := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hN1q]
      linarith
    have hcast : |(q : ℝ) - ((k : ℚ) / ((N : ℚ) + 1) : ℝ)| < ε := by
      have hsub : (q : ℝ) - ((k : ℚ) / ((N : ℚ) + 1) : ℝ) =
          ((q - (k : ℚ) / ((N : ℚ) + 1) : ℚ) : ℝ) := by push_cast; ring
      rw [hsub, abs_of_nonneg (by exact_mod_cast hdiff)]
      have hlt' : ((q - (k : ℚ) / ((N : ℚ) + 1) : ℚ) : ℝ) <
          ((1 / ((N : ℚ) + 1) : ℚ) : ℝ) := Rat.cast_lt.mpr hdiff_lt
      have hlt'' : ((1 / ((N : ℚ) + 1) : ℚ) : ℝ) = 1 / ((N : ℝ) + 1) := by push_cast; ring
      exact (hlt'.trans_eq hlt'').trans hN
    simpa [f] using hcast
  refine ⟨⟨S, ⟨0, le_rfl, by norm_num⟩, hSclosed, hStb⟩, fun hcomp ↦ ?_⟩
  obtain ⟨m, hmS, hmmax⟩ := hcomp.exists_isMaxOn ⟨0, le_rfl, by norm_num⟩ continuousOn_id
  have hm_ne : m ^ 2 ≠ 2 := by
    intro hsq
    have hmul : (m.num : ℤ) ^ 2 = 2 * (m.den : ℤ) ^ 2 := by
      have hq : (m : ℚ) = (m.num : ℚ) / (m.den : ℚ) := (Rat.num_div_den m).symm
      rw [hq, div_pow, div_eq_iff (by positivity)] at hsq
      exact_mod_cast hsq
    have heven : Even ((m.num : ℤ) ^ 2) := ⟨(m.den : ℤ) ^ 2, by linarith⟩
    have hnum : Even m.num := Int.even_pow.mp heven |>.1
    rcases hnum with ⟨t, ht⟩
    have hden_even : Even ((m.den : ℤ) ^ 2) := ⟨t ^ 2, by rw [ht] at hmul; linarith⟩
    have hden_nat : Even (m.den ^ 2) := by
      rw [← Int.even_natCast]
      exact_mod_cast hden_even
    have hden : Even m.den := Nat.even_pow.mp hden_nat |>.1
    rcases hden with ⟨u, hu⟩
    have hgcd : 2 ∣ Nat.gcd m.num.natAbs m.den := Nat.dvd_gcd
      ⟨t.natAbs, by omega⟩ ⟨u, by omega⟩
    rw [m.reduced] at hgcd
    omega
  have hm_lt : m ^ 2 < 2 := lt_of_le_of_ne hmS.2 hm_ne
  let r : ℚ := (3 * m + 4) / (2 * m + 3)
  have hden_pos : 0 < 2 * m + 3 := by linarith [hmS.1]
  have hrS : r ∈ S := by
    refine ⟨div_nonneg (by linarith [hmS.1]) hden_pos.le, ?_⟩
    dsimp only [r]
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hden_pos)]
    nlinarith
  have hm_lt_r : m < r := by
    dsimp only [r]
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  exact hm_lt_r.not_ge (hmmax hrS)

/-- Separating witness between `PrecompactClosed ℚ` and `NonemptyCompacts ℚ`: `PrecompactClosed ℚ`
strictly contains the image of `NonemptyCompacts.toPrecompactClosed`. -/
theorem exists_precompactClosed_notMem_range_toNonemptyCompacts_rat :
    ∃ A : PrecompactClosed ℚ, A ∉ range (NonemptyCompacts.toPrecompactClosed (X := ℚ)) := by
  obtain ⟨A, hA⟩ := exists_precompactClosed_noncompact_rat
  refine ⟨A, ?_⟩
  rintro ⟨K, rfl⟩
  exact hA K.isCompact

end Witnesses

end Metric
