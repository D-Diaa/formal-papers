module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.MetricSeparated

import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Star-Shaped Sets, Closed Packings, and Local Metric Entropy

Foundational geometry and packing complexity of star-shaped parameter sets in real vector spaces,
pseudometric spaces, finite-dimensional real normed spaces, and `EuclideanSpace ℝ (Fin n)`:

1. **Star-shaped sets (`PaperLib.ProbabilityTheory.IsStarShaped`)**: existence of an interior star
   center `xstar ∈ K` with `StarConvex ℝ xstar K`, nonemptiness, inheritance from convexity,
   closure stability in topological vector spaces, closed/open balls, and `Set.univ`.
2. **Closed packings (`PaperLib.ProbabilityTheory.IsClosedPacking`)**: pairwise distance at least
   `r`, monotonicity in radius and subsets, bridges to strict `Metric.IsSeparated`, disjoint open
   half-balls, and external closed-ball covering pigeonhole bounds.
3. **Closed packing number (`PaperLib.ProbabilityTheory.closedPackingNumber`)**: supremum
   cardinality in `ℕ∞` over finite `r`-closed-packings in `A`, monotonicity/antitonicity,
   attainment of finite packing numbers, maximal closed packings forming open `r`-covers, and
   external `δ`-cover dominance for `2 * δ < r`.
4. **Local packing number and local metric entropy (`PaperLib.ProbabilityTheory.localPackingNumber`,
   `PaperLib.ProbabilityTheory.localMetricEntropy`)**: localized packing complexity across
   `K ∩ B(ν, r)` at scale `r / c`, nonnegativity, zero-radius convention, and finite attainment.
5. **Structural properties on star-shaped and Euclidean sets**: antitone dependence on `r > 0`
   by radial contraction toward a star center, volumetric upper bound `(1 + 2 * c) ^ n` and
   lower bound `c ^ n` on Euclidean balls (valid for all `n : ℕ` including `n = 0`), and long
   line-segment inclusion for bounded and unbounded star-shaped sets.
6. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: non-convex L-shaped star-shaped set,
   non-star-shaped disjoint union of two closed balls, and explicit packing/entropy bounds.

## Main declarations

- `PaperLib.ProbabilityTheory.IsStarShaped`, `PaperLib.ProbabilityTheory.isStarShaped_def`,
  `PaperLib.ProbabilityTheory.isStarShaped_iff`,
  `PaperLib.ProbabilityTheory.not_isStarShaped_empty`,
  `PaperLib.ProbabilityTheory.IsStarShaped.nonempty`,
  `PaperLib.ProbabilityTheory.IsStarShaped.of_convex`,
  `PaperLib.ProbabilityTheory.IsStarShaped.closure`,
  `PaperLib.ProbabilityTheory.isStarShaped_closedBall`,
  `PaperLib.ProbabilityTheory.isStarShaped_ball`,
  `PaperLib.ProbabilityTheory.isStarShaped_univ`,
  `PaperLib.ProbabilityTheory.isStarShaped_singleton`,
  `PaperLib.ProbabilityTheory.IsStarShaped.affine_image`.
- `PaperLib.ProbabilityTheory.IsClosedPacking`,
  `PaperLib.ProbabilityTheory.isClosedPacking_def`,
  `PaperLib.ProbabilityTheory.isClosedPacking_iff`,
  `PaperLib.ProbabilityTheory.IsClosedPacking.mono`,
  `PaperLib.ProbabilityTheory.IsClosedPacking.subset`,
  `PaperLib.ProbabilityTheory.isClosedPacking_of_isSeparated`,
  `PaperLib.ProbabilityTheory.isClosedPacking_coe_of_isSeparated`,
  `PaperLib.ProbabilityTheory.IsClosedPacking.isSeparated`,
  `PaperLib.ProbabilityTheory.IsClosedPacking.pairwiseDisjoint_ball`,
  `PaperLib.ProbabilityTheory.IsClosedPacking.card_le_of_subset_biUnion_closedBall`.
- `PaperLib.ProbabilityTheory.closedPackingNumber`,
  `PaperLib.ProbabilityTheory.closedPackingNumber_def`,
  `PaperLib.ProbabilityTheory.closedPackingNumber_empty`,
  `PaperLib.ProbabilityTheory.closedPackingNumber_eq_zero`,
  `PaperLib.ProbabilityTheory.closedPackingNumber_pos_iff`,
  `PaperLib.ProbabilityTheory.closedPackingNumber_pos`,
  `PaperLib.ProbabilityTheory.closedPackingNumber_singleton`,
  `PaperLib.ProbabilityTheory.closedPackingNumber_anti`,
  `PaperLib.ProbabilityTheory.closedPackingNumber_mono_set`,
  `PaperLib.ProbabilityTheory.IsClosedPacking.card_le_closedPackingNumber`,
  `PaperLib.ProbabilityTheory.closedPackingNumber_le_of_forall_finset_card_le`,
  `PaperLib.ProbabilityTheory.exists_finset_card_eq_closedPackingNumber`,
  `PaperLib.ProbabilityTheory.exists_maximal_isClosedPacking`,
  `PaperLib.ProbabilityTheory.exists_maximal_isClosedPacking_ball`,
  `PaperLib.ProbabilityTheory.closedPackingNumber_le_card_of_subset_biUnion_closedBall`.
- `PaperLib.ProbabilityTheory.localPackingNumber`,
  `PaperLib.ProbabilityTheory.localPackingNumber_def`,
  `PaperLib.ProbabilityTheory.localPackingNumber_empty`,
  `PaperLib.ProbabilityTheory.closedPackingNumber_inter_closedBall_le_localPackingNumber`,
  `PaperLib.ProbabilityTheory.localPackingNumber_pos`,
  `PaperLib.ProbabilityTheory.one_le_localPackingNumber`,
  `PaperLib.ProbabilityTheory.exists_localPacking_eq_localPackingNumber`,
  `PaperLib.ProbabilityTheory.localMetricEntropy`,
  `PaperLib.ProbabilityTheory.localMetricEntropy_def`,
  `PaperLib.ProbabilityTheory.localMetricEntropy_nonneg`,
  `PaperLib.ProbabilityTheory.localMetricEntropy_empty`,
  `PaperLib.ProbabilityTheory.localMetricEntropy_zero_left`,
  `PaperLib.ProbabilityTheory.localMetricEntropy_of_nonpos`,
  `PaperLib.ProbabilityTheory.localMetricEntropy_eq_log`.
- `PaperLib.ProbabilityTheory.localPackingNumber_antitone_of_isStarShaped`,
  `PaperLib.ProbabilityTheory.localMetricEntropy_antitone_of_isStarShaped_of_ne_top`,
  `PaperLib.ProbabilityTheory.localMetricEntropy_antitone_of_isStarShaped`,
  `PaperLib.ProbabilityTheory.IsClosedPacking.card_le_of_subset_closedBall`,
  `PaperLib.ProbabilityTheory.closedPackingNumber_inter_closedBall_ne_top`,
  `PaperLib.ProbabilityTheory.closedPackingNumber_inter_closedBall_le_pow`,
  `PaperLib.ProbabilityTheory.localPackingNumber_ne_top`,
  `PaperLib.ProbabilityTheory.localPackingNumber_le_pow`,
  `PaperLib.ProbabilityTheory.localMetricEntropy_le_mul_log`,
  `PaperLib.ProbabilityTheory.exists_localPacking_eq_localPackingNumber_euclidean`,
  `PaperLib.ProbabilityTheory.pow_le_closedPackingNumber_closedBall`,
  `PaperLib.ProbabilityTheory.mul_log_le_localMetricEntropy_of_closedBall_subset`,
  `PaperLib.ProbabilityTheory.exists_segment_length_ge_of_isStarShaped_bounded`,
  `PaperLib.ProbabilityTheory.exists_segment_diam_div_three`,
  `PaperLib.ProbabilityTheory.exists_segment_length_ge_of_isStarShaped_unbounded`.
- `PaperLib.ProbabilityTheory.lShapePlanarSet`,
  `PaperLib.ProbabilityTheory.isStarShaped_lShapePlanarSet`,
  `PaperLib.ProbabilityTheory.not_convex_lShapePlanarSet`,
  `PaperLib.ProbabilityTheory.not_isStarShaped_union_disjoint_closedBall`,
  `PaperLib.ProbabilityTheory.closedPackingNumber_closedBall_fin_two_bounds`,
  `PaperLib.ProbabilityTheory.localMetricEntropy_closedBall_fin_two_bounds`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Star-Shaped Sets -/

section StarShaped

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A subset `K` of a real vector space is star-shaped if there exists a star center `xstar ∈ K`
such that `K` is star-convex at `xstar`. -/
def IsStarShaped (K : Set E) : Prop :=
  ∃ xstar ∈ K, StarConvex ℝ xstar K

/-- Definitional expansion of `PaperLib.ProbabilityTheory.IsStarShaped`. -/
theorem isStarShaped_def (K : Set E) :
    IsStarShaped K = ∃ xstar ∈ K, StarConvex ℝ xstar K := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsStarShaped`. -/
@[grind =]
theorem isStarShaped_iff {K : Set E} :
    IsStarShaped K ↔ ∃ xstar ∈ K, StarConvex ℝ xstar K := Iff.rfl

/-- The empty set is not star-shaped. -/
theorem not_isStarShaped_empty : ¬ IsStarShaped (∅ : Set E) := by
  rintro ⟨_, hx, _⟩
  exact hx

/-- Every star-shaped set is nonempty. -/
theorem IsStarShaped.nonempty {K : Set E} (hK : IsStarShaped K) : K.Nonempty :=
  let ⟨xstar, hxstar, _⟩ := hK
  ⟨xstar, hxstar⟩

/-- Every nonempty convex set is star-shaped. -/
theorem IsStarShaped.of_convex {K : Set E} (hconv : Convex ℝ K) (hne : K.Nonempty) :
    IsStarShaped K :=
  let ⟨xstar, hxstar⟩ := hne
  ⟨xstar, hxstar, hconv.starConvex hxstar⟩

/-- Every singleton set is star-shaped. -/
theorem isStarShaped_singleton (x : E) : IsStarShaped ({x} : Set E) :=
  ⟨x, mem_singleton x, starConvex_singleton x⟩

/-- The full ambient space `Set.univ` is star-shaped. -/
theorem isStarShaped_univ : IsStarShaped (Set.univ : Set E) :=
  ⟨0, mem_univ 0, starConvex_univ 0⟩

/-- The closure of a star-shaped set in a real topological vector space is star-shaped. -/
theorem IsStarShaped.closure [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {K : Set E} (hK : IsStarShaped K) : IsStarShaped (closure K) := by
  obtain ⟨xstar, hxstar, hstar⟩ := hK
  refine ⟨xstar, subset_closure hxstar, fun y hy a b ha hb hab ↦ ?_⟩
  have hf : Continuous fun z : E ↦ a • xstar + b • z :=
    continuous_const.add (continuous_const.smul continuous_id)
  exact map_mem_closure (f := fun z : E ↦ a • xstar + b • z) hf hy
    fun z hz ↦ hstar hz ha hb hab

end StarShaped

section StarShapedNormed

/-- Every nonempty closed ball `Metric.closedBall x r` (`0 ≤ r`) in a real seminormed space is
star-shaped. -/
theorem isStarShaped_closedBall {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) {r : ℝ} (hr : 0 ≤ r) : IsStarShaped (Metric.closedBall x r) :=
  IsStarShaped.of_convex (convex_closedBall x r) ⟨x, mem_closedBall_self hr⟩

/-- Every nonempty open ball `Metric.ball x r` (`0 < r`) in a real seminormed space is
star-shaped. -/
theorem isStarShaped_ball {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) {r : ℝ} (hr : 0 < r) : IsStarShaped (Metric.ball x r) :=
  IsStarShaped.of_convex (convex_ball x r) ⟨x, mem_ball_self hr⟩

/-- The image of a star-shaped set under an affine map is star-shaped. -/
theorem IsStarShaped.affine_image {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℝ E] [Module ℝ F] {K : Set E} (hK : IsStarShaped K) (f : E →ᵃ[ℝ] F) :
    IsStarShaped (f '' K) :=
  let ⟨xstar, hxstar, hstar⟩ := hK
  ⟨f xstar, mem_image_of_mem f hxstar, hstar.affine_image f⟩

end StarShapedNormed

/-! ### 2. Closed Packings -/

section IsClosedPacking

variable {E : Type*} [PseudoMetricSpace E]

/-- A set `S` is a closed `r`-packing if every pair of distinct points `x, y ∈ S` satisfies
`r ≤ dist x y`. -/
def IsClosedPacking (r : ℝ) (S : Set E) : Prop :=
  S.Pairwise fun x y ↦ r ≤ dist x y

/-- Definitional expansion of `PaperLib.ProbabilityTheory.IsClosedPacking`. -/
theorem isClosedPacking_def (r : ℝ) (S : Set E) :
    IsClosedPacking r S = S.Pairwise fun x y ↦ r ≤ dist x y := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsClosedPacking`. -/
@[simp, grind =]
theorem isClosedPacking_iff {r : ℝ} {S : Set E} :
    IsClosedPacking r S ↔ S.Pairwise fun x y ↦ r ≤ dist x y := Iff.rfl

/-- The empty set is a closed `r`-packing. -/
theorem isClosedPacking_empty (r : ℝ) : IsClosedPacking r (∅ : Set E) :=
  pairwise_empty _

/-- Any singleton is a closed `r`-packing. -/
theorem isClosedPacking_singleton (r : ℝ) (x : E) : IsClosedPacking r ({x} : Set E) := by
  simp [isClosedPacking_iff]

/-- Any subsingleton set is a closed `r`-packing. -/
theorem IsClosedPacking.of_subsingleton {r : ℝ} {S : Set E} (hS : S.Subsingleton) :
    IsClosedPacking r S :=
  hS.pairwise _

/-- Decreasing the packing threshold preserves `IsClosedPacking`. -/
theorem IsClosedPacking.mono {r₁ r₂ : ℝ} {S : Set E} (hr : r₁ ≤ r₂) (hS : IsClosedPacking r₂ S) :
    IsClosedPacking r₁ S :=
  fun _ hx _ hy hxy ↦ hr.trans (hS hx hy hxy)

/-- A subset of a closed `r`-packing is a closed `r`-packing. -/
theorem IsClosedPacking.subset {r : ℝ} {S T : Set E} (hst : S ⊆ T) (hT : IsClosedPacking r T) :
    IsClosedPacking r S :=
  Set.Pairwise.mono hst hT

/-- Any strictly `ENNReal.ofReal r`-separated set is a closed `r`-packing. -/
theorem isClosedPacking_of_isSeparated {r : ℝ} {S : Set E}
    (hsep : Metric.IsSeparated (ENNReal.ofReal r) S) : IsClosedPacking r S := by
  intro x hx y hy hxy
  have hlt : ENNReal.ofReal r < ENNReal.ofReal (dist x y) := by
    simpa [edist_dist] using hsep hx hy hxy
  rcases le_or_gt r 0 with hr0 | hr0
  · exact hr0.trans dist_nonneg
  · exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0.le).mp hlt).le

/-- Any `Metric.IsSeparated (ε : ℝ≥0∞) S` set for `ε : ℝ≥0` is a closed `(ε : ℝ)`-packing. -/
theorem isClosedPacking_coe_of_isSeparated {ε : ℝ≥0} {S : Set E}
    (hsep : Metric.IsSeparated (ε : ℝ≥0∞) S) : IsClosedPacking (ε : ℝ) S := by
  refine isClosedPacking_of_isSeparated ?_
  simpa [ENNReal.ofReal_coe_nnreal] using hsep

/-- A closed `r`-packing is strictly `ε`-separated (`Metric.IsSeparated`) for every `ε < r`. -/
theorem IsClosedPacking.isSeparated {r : ℝ} {ε : ℝ≥0} {S : Set E} (hS : IsClosedPacking r S)
    (hε : (ε : ℝ) < r) : Metric.IsSeparated (ε : ℝ≥0∞) S := by
  intro x hx y hy hxy
  have hdist : (ε : ℝ) < dist x y := hε.trans_le (hS hx hy hxy)
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ε.coe_nonneg hdist)).2 hdist

/-- The open balls of radius `r / 2` centered at points of a closed `r`-packing are pairwise
disjoint. -/
theorem IsClosedPacking.pairwiseDisjoint_ball {r : ℝ} {S : Set E} (hS : IsClosedPacking r S) :
    S.PairwiseDisjoint fun x ↦ Metric.ball x (r / 2) := by
  intro x hx y hy hxy
  refine Metric.ball_disjoint_ball ?_
  have h : r ≤ dist x y := hS hx hy hxy
  linarith

/-- Pigeonhole bound: if a finite closed `r`-packing `S` is covered by `C.card` closed balls of
radius `δ` with `2 * δ < r`, then `S.card ≤ C.card`. -/
theorem IsClosedPacking.card_le_of_subset_biUnion_closedBall {r δ : ℝ} {S C : Finset E}
    (hS : IsClosedPacking r (S : Set E)) (hcov : (S : Set E) ⊆ ⋃ c ∈ C, Metric.closedBall c δ)
    (hδ : 2 * δ < r) : S.card ≤ C.card := by
  classical
  have hchoose : ∀ x ∈ S, ∃ c ∈ C, x ∈ Metric.closedBall c δ := by
    intro x hx
    simpa [mem_iUnion, exists_prop] using hcov hx
  choose f hfC hfx using hchoose
  refine Finset.card_le_card_of_injOn (fun x ↦ if hx : x ∈ S then f x hx else x) ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe] at hx ⊢
    simp [hx, hfC x hx]
  · intro x hx y hy heq
    simp only [Finset.mem_coe] at hx hy
    dsimp only at heq
    rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_left_of_eq_true (eq_true hy)] at heq
    by_contra hne
    have hdx : dist x (f x hx) ≤ δ := mem_closedBall.mp (hfx x hx)
    have hdy : dist y (f y hy) ≤ δ := mem_closedBall.mp (hfx y hy)
    have htri : dist x y ≤ dist x (f x hx) + dist y (f y hy) := by
      rw [← heq]
      exact dist_triangle_right x y (f x hx)
    have hr : r ≤ dist x y := hS hx hy hne
    linarith

end IsClosedPacking

/-! ### 3. Closed Packing Number -/

section ClosedPackingNumber

variable {E : Type*} [PseudoMetricSpace E]

/-- The closed `r`-packing number of a subset `A` of a pseudometric space is the supremum in `ℕ∞`
of `S.card` over all finite closed `r`-packings `S ⊆ A`. -/
noncomputable def closedPackingNumber (r : ℝ) (A : Set E) : ℕ∞ :=
  ⨆ (S : Finset E) (_ : (S : Set E) ⊆ A) (_ : IsClosedPacking r (S : Set E)), (S.card : ℕ∞)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.closedPackingNumber`. -/
theorem closedPackingNumber_def (r : ℝ) (A : Set E) :
    closedPackingNumber r A =
      ⨆ (S : Finset E) (_ : (S : Set E) ⊆ A) (_ : IsClosedPacking r (S : Set E)),
        (S.card : ℕ∞) := by rfl

/-- The closed packing number of the empty set is `0`. -/
@[simp]
theorem closedPackingNumber_empty (r : ℝ) : closedPackingNumber r (∅ : Set E) = 0 := by
  simp [closedPackingNumber_def]

/-- The cardinality of any finite closed `r`-packing inside `A` is at most
`closedPackingNumber r A`. -/
theorem IsClosedPacking.card_le_closedPackingNumber {r : ℝ} {A : Set E} {S : Finset E}
    (hsub : (S : Set E) ⊆ A) (hS : IsClosedPacking r (S : Set E)) :
    (S.card : ℕ∞) ≤ closedPackingNumber r A :=
  le_iSup₂_of_le S hsub (le_iSup_of_le hS le_rfl)

/-- If every finite closed `r`-packing inside `A` has cardinality at most `B`, then
`closedPackingNumber r A ≤ B`. -/
theorem closedPackingNumber_le_of_forall_finset_card_le {r : ℝ} {A : Set E} {B : ℕ∞}
    (h : ∀ S : Finset E, (S : Set E) ⊆ A → IsClosedPacking r (S : Set E) → (S.card : ℕ∞) ≤ B) :
    closedPackingNumber r A ≤ B :=
  iSup₂_le fun S hSA ↦ iSup_le fun hS ↦ h S hSA hS

/-- A nonempty set has strictly positive closed `r`-packing number. -/
theorem closedPackingNumber_pos {r : ℝ} {A : Set E} (hA : A.Nonempty) :
    0 < closedPackingNumber r A := by
  obtain ⟨a, ha⟩ := hA
  have h1 : (1 : ℕ∞) ≤ closedPackingNumber r A := by
    have hpack : IsClosedPacking r (({a} : Finset E) : Set E) := by simp
    simpa using hpack.card_le_closedPackingNumber (A := A) (by simpa using ha)
  exact lt_of_lt_of_le zero_lt_one h1

/-- `closedPackingNumber r A = 0` if and only if `A = ∅`. -/
theorem closedPackingNumber_eq_zero {r : ℝ} {A : Set E} :
    closedPackingNumber r A = 0 ↔ A = ∅ := by
  constructor
  · intro h
    by_contra hne
    have hpos := closedPackingNumber_pos (r := r) (Set.nonempty_iff_ne_empty.mpr hne)
    rw [h] at hpos
    exact lt_irrefl 0 hpos
  · rintro rfl
    exact closedPackingNumber_empty r

/-- `0 < closedPackingNumber r A` if and only if `A.Nonempty`. -/
theorem closedPackingNumber_pos_iff {r : ℝ} {A : Set E} :
    0 < closedPackingNumber r A ↔ A.Nonempty := by
  rw [pos_iff_ne_zero, ne_eq, closedPackingNumber_eq_zero, Set.nonempty_iff_ne_empty]

/-- Any singleton has closed `r`-packing number `1`. -/
@[simp]
theorem closedPackingNumber_singleton (r : ℝ) (x : E) :
    closedPackingNumber r ({x} : Set E) = 1 := by
  refine le_antisymm ?_ ?_
  · refine closedPackingNumber_le_of_forall_finset_card_le fun S hS _ ↦ ?_
    have hle : S.card ≤ ({x} : Finset E).card :=
      Finset.card_le_card fun y hy ↦ by simpa using hS hy
    simpa using Nat.cast_le (α := ℕ∞).2 hle
  · have hpack : IsClosedPacking r (({x} : Finset E) : Set E) := by simp
    simpa using hpack.card_le_closedPackingNumber (A := {x}) (by simp)

/-- `closedPackingNumber` is antitone in the packing radius `r`. -/
theorem closedPackingNumber_anti {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (A : Set E) :
    closedPackingNumber r₂ A ≤ closedPackingNumber r₁ A :=
  closedPackingNumber_le_of_forall_finset_card_le fun _ hSA hS ↦
    (hS.mono hr).card_le_closedPackingNumber hSA

/-- `closedPackingNumber` is monotone in the subset `A`. -/
theorem closedPackingNumber_mono_set {r : ℝ} {A B : Set E} (hAB : A ⊆ B) :
    closedPackingNumber r A ≤ closedPackingNumber r B :=
  closedPackingNumber_le_of_forall_finset_card_le fun _ hSA hS ↦
    hS.card_le_closedPackingNumber (hSA.trans hAB)

private lemma exists_finset_card_eq_closedPackingNumber_aux {r : ℝ} {A : Set E}
    (hfin : closedPackingNumber r A ≠ ⊤) :
    ∃ S : Finset E, (S : Set E) ⊆ A ∧ IsClosedPacking r (S : Set E) ∧
      (S.card : ℕ∞) = closedPackingNumber r A := by
  let Pack := { S : Finset E // (S : Set E) ⊆ A ∧ IsClosedPacking r (S : Set E) }
  have hne : Nonempty Pack := ⟨⟨∅, by simp, by simp⟩⟩
  have hlt : (⨆ S : Pack, (S.1.card : ℕ∞)) < ⊤ := by
    refine lt_of_le_of_lt ?_ hfin.lt_top
    exact iSup_le fun S ↦ S.2.2.card_le_closedPackingNumber S.2.1
  obtain ⟨S, hS⟩ := ENat.exists_eq_iSup_of_lt_top hlt
  refine ⟨S.1, S.2.1, S.2.2, ?_⟩
  refine le_antisymm (S.2.2.card_le_closedPackingNumber S.2.1) ?_
  rw [hS]
  exact closedPackingNumber_le_of_forall_finset_card_le fun T hTA hT ↦
    le_iSup (fun U : Pack ↦ (U.1.card : ℕ∞)) ⟨T, hTA, hT⟩

/-- When `A` is nonempty and `closedPackingNumber r A ≠ ⊤`, there exists a nonempty finite closed
`r`-packing `S ⊆ A` attaining `closedPackingNumber r A`. -/
theorem exists_finset_card_eq_closedPackingNumber {r : ℝ} {A : Set E}
    (hA : A.Nonempty) (hfin : closedPackingNumber r A ≠ ⊤) :
    ∃ S : Finset E, (S : Set E) ⊆ A ∧ IsClosedPacking r (S : Set E) ∧ S.Nonempty ∧
      (S.card : ℕ∞) = closedPackingNumber r A := by
  obtain ⟨S, hSA, hS, hcard⟩ := exists_finset_card_eq_closedPackingNumber_aux hfin
  have hS_ne : S.Nonempty := by
    rw [← Finset.card_pos, ← Nat.cast_pos (α := ℕ∞), hcard]
    exact closedPackingNumber_pos hA
  exact ⟨S, hSA, hS, hS_ne, hcard⟩

/-- When `closedPackingNumber r A ≠ ⊤`, there exists a maximal finite closed `r`-packing `S ⊆ A`
attaining `closedPackingNumber r A`; every point `y ∈ A \ S` lies strictly within `r` of some
element of `S`. -/
theorem exists_maximal_isClosedPacking {r : ℝ} {A : Set E}
    (hfin : closedPackingNumber r A ≠ ⊤) :
    ∃ S : Finset E, (S : Set E) ⊆ A ∧ IsClosedPacking r (S : Set E) ∧
      (S.card : ℕ∞) = closedPackingNumber r A ∧
      (∀ y ∈ A, y ∉ S → ∃ s ∈ S, dist y s < r) := by
  classical
  obtain ⟨S, hSA, hS, hcard⟩ := exists_finset_card_eq_closedPackingNumber_aux hfin
  refine ⟨S, hSA, hS, hcard, fun y hyA hyS ↦ ?_⟩
  by_contra! hfar
  have hsub' : ((insert y S : Finset E) : Set E) ⊆ A := by
    simp only [Finset.coe_insert, insert_subset_iff]
    exact ⟨hyA, hSA⟩
  have hsymm : Std.Symm (α := E) (fun a b ↦ r ≤ dist a b) :=
    ⟨fun _ _ h ↦ by simpa [dist_comm] using h⟩
  have hpack' : IsClosedPacking r ((insert y S : Finset E) : Set E) := by
    simp only [Finset.coe_insert, isClosedPacking_iff]
    exact (pairwise_insert_of_symm_of_notMem hyS).2 ⟨hS, fun s hs ↦ hfar s hs⟩
  have hle := hpack'.card_le_closedPackingNumber hsub'
  rw [Finset.card_insert_of_notMem hyS, ← hcard] at hle
  have hle_nat : S.card + 1 ≤ S.card := Nat.cast_le.mp hle
  omega

/-- When `0 < r` and `closedPackingNumber r A ≠ ⊤`, a maximal finite closed `r`-packing of `A`
forms an open `r`-cover of `A`. -/
theorem exists_maximal_isClosedPacking_ball {r : ℝ} {A : Set E} (hr : 0 < r)
    (hfin : closedPackingNumber r A ≠ ⊤) :
    ∃ S : Finset E, (S : Set E) ⊆ A ∧ IsClosedPacking r (S : Set E) ∧
      (S.card : ℕ∞) = closedPackingNumber r A ∧ A ⊆ ⋃ s ∈ S, Metric.ball s r := by
  obtain ⟨S, hSA, hS, hcard, hmax⟩ := exists_maximal_isClosedPacking hfin
  refine ⟨S, hSA, hS, hcard, fun y hyA ↦ ?_⟩
  simp only [mem_iUnion, mem_ball, exists_prop]
  by_cases hyS : y ∈ S
  · exact ⟨y, hyS, by simpa only [dist_self] using hr⟩
  · exact hmax y hyA hyS

/-- External covering bridge: if `C : Finset E` is an external `δ`-cover of `A` with `2 * δ < r`,
then `closedPackingNumber r A ≤ C.card`. -/
theorem closedPackingNumber_le_card_of_subset_biUnion_closedBall {r δ : ℝ} {A : Set E}
    {C : Finset E} (hcov : A ⊆ ⋃ c ∈ C, Metric.closedBall c δ) (hδ : 2 * δ < r) :
    closedPackingNumber r A ≤ C.card := by
  refine closedPackingNumber_le_of_forall_finset_card_le fun S hSA hS ↦ ?_
  exact Nat.cast_le.mpr (hS.card_le_of_subset_biUnion_closedBall (hSA.trans hcov) hδ)

end ClosedPackingNumber

/-! ### 4. Local Packing Number and Local Metric Entropy -/

section LocalPackingAndEntropy

variable {E : Type*} [PseudoMetricSpace E]

/-- The maximal local packing number of `K` at radius `r` and ratio `c`:
`⨆ ν ∈ K, closedPackingNumber (r / c) (K ∩ Metric.closedBall ν r)`. -/
noncomputable def localPackingNumber (K : Set E) (r c : ℝ) : ℕ∞ :=
  ⨆ (ν : E) (_ : ν ∈ K), closedPackingNumber (r / c) (K ∩ Metric.closedBall ν r)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.localPackingNumber`. -/
theorem localPackingNumber_def (K : Set E) (r c : ℝ) :
    localPackingNumber K r c =
      ⨆ (ν : E) (_ : ν ∈ K), closedPackingNumber (r / c) (K ∩ Metric.closedBall ν r) := by rfl

/-- The local packing number of the empty set is `0`. -/
@[simp]
theorem localPackingNumber_empty (r c : ℝ) : localPackingNumber (∅ : Set E) r c = 0 := by
  simp [localPackingNumber_def]

/-- Each local closed packing number at `ν ∈ K` is bounded above by `localPackingNumber K r c`. -/
theorem closedPackingNumber_inter_closedBall_le_localPackingNumber {K : Set E} {ν : E}
    (hν : ν ∈ K) (r c : ℝ) :
    closedPackingNumber (r / c) (K ∩ Metric.closedBall ν r) ≤ localPackingNumber K r c :=
  le_iSup₂_of_le ν hν le_rfl

/-- For `K.Nonempty` and `0 ≤ r`, `localPackingNumber K r c` is at least `1`. -/
theorem one_le_localPackingNumber {K : Set E} (hK : K.Nonempty) {r : ℝ} (hr : 0 ≤ r) (c : ℝ) :
    1 ≤ localPackingNumber K r c := by
  obtain ⟨ν, hν⟩ := hK
  have h1 : (1 : ℕ∞) ≤ closedPackingNumber (r / c) (K ∩ Metric.closedBall ν r) := by
    have hmem : (({ν} : Finset E) : Set E) ⊆ K ∩ Metric.closedBall ν r := by
      simp [hν, mem_closedBall_self hr]
    have hpack : IsClosedPacking (r / c) (({ν} : Finset E) : Set E) := by simp
    simpa using hpack.card_le_closedPackingNumber hmem
  exact h1.trans (closedPackingNumber_inter_closedBall_le_localPackingNumber hν r c)

/-- For `K.Nonempty` and `0 ≤ r`, `localPackingNumber K r c` is strictly positive. -/
theorem localPackingNumber_pos {K : Set E} (hK : K.Nonempty) {r : ℝ} (hr : 0 ≤ r) (c : ℝ) :
    0 < localPackingNumber K r c :=
  lt_of_lt_of_le zero_lt_one (one_le_localPackingNumber hK hr c)

/-- `localPackingNumber` is monotone in `c > 0` for `0 ≤ r`. -/
theorem localPackingNumber_mono_c {K : Set E} {r : ℝ} (hr : 0 ≤ r) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) :
    localPackingNumber K r c₁ ≤ localPackingNumber K r c₂ := by
  refine iSup₂_le fun ν hν ↦ ?_
  have hdiv : r / c₂ ≤ r / c₁ := div_le_div_of_nonneg_left hr hc₁ hc
  exact (closedPackingNumber_anti hdiv _).trans
    (closedPackingNumber_inter_closedBall_le_localPackingNumber hν r c₂)

/-- When `K.Nonempty`, `0 ≤ r`, and `localPackingNumber K r c ≠ ⊤`, there exist `ν ∈ K` and a
nonempty finite closed `(r / c)`-packing `S ⊆ K ∩ Metric.closedBall ν r` whose cardinality equals
`localPackingNumber K r c`. -/
theorem exists_localPacking_eq_localPackingNumber {K : Set E} (hK : K.Nonempty) {r c : ℝ}
    (hr : 0 ≤ r) (hfin : localPackingNumber K r c ≠ ⊤) :
    ∃ ν ∈ K, ∃ S : Finset E, (S : Set E) ⊆ K ∩ Metric.closedBall ν r ∧
      IsClosedPacking (r / c) (S : Set E) ∧ S.Nonempty ∧
      (S.card : ℕ∞) = localPackingNumber K r c := by
  have hnonempty : Nonempty { ν : E // ν ∈ K } := ⟨⟨hK.some, hK.some_mem⟩⟩
  have hlt :
      (⨆ ν : { ν : E // ν ∈ K },
        closedPackingNumber (r / c) (K ∩ Metric.closedBall ν.1 r)) < ⊤ := by
    refine lt_of_le_of_lt ?_ hfin.lt_top
    exact iSup_le fun ν ↦ closedPackingNumber_inter_closedBall_le_localPackingNumber ν.2 r c
  obtain ⟨⟨ν, hν⟩, hνeq⟩ := ENat.exists_eq_iSup_of_lt_top hlt
  have hloc_eq : closedPackingNumber (r / c) (K ∩ Metric.closedBall ν r) =
      localPackingNumber K r c := by
    refine le_antisymm (closedPackingNumber_inter_closedBall_le_localPackingNumber hν r c) ?_
    rw [hνeq]
    exact iSup₂_le fun μ hμ ↦ le_iSup
      (fun u : { ν : E // ν ∈ K } ↦ closedPackingNumber (r / c) (K ∩ Metric.closedBall u.1 r))
      ⟨μ, hμ⟩
  have hne : (K ∩ Metric.closedBall ν r).Nonempty := ⟨ν, hν, mem_closedBall_self hr⟩
  have hfin_ν : closedPackingNumber (r / c) (K ∩ Metric.closedBall ν r) ≠ ⊤ := by
    rwa [hloc_eq]
  obtain ⟨S, hsub, hpack, hSne, hcard⟩ := exists_finset_card_eq_closedPackingNumber hne hfin_ν
  exact ⟨ν, hν, S, hsub, hpack, hSne, hcard.trans hloc_eq⟩

/-- The local metric entropy `log M_K^{loc}(r, c)`, guarded so that degenerate parameter regimes
(`r ≤ 0`, `c ≤ 1`, `K = ∅`, or infinite local packing number) take the conventional value `0`. -/
noncomputable def localMetricEntropy (K : Set E) (r c : ℝ) : ℝ := by
  classical
  exact if 0 < r ∧ 1 < c ∧ K.Nonempty ∧ localPackingNumber K r c ≠ ⊤ then
    Real.log ((localPackingNumber K r c).toNat : ℝ)
  else 0

/-- Definitional expansion of `PaperLib.ProbabilityTheory.localMetricEntropy`. -/
theorem localMetricEntropy_def (K : Set E) (r c : ℝ)
    [Decidable (0 < r ∧ 1 < c ∧ K.Nonempty ∧ localPackingNumber K r c ≠ ⊤)] :
    localMetricEntropy K r c =
      if 0 < r ∧ 1 < c ∧ K.Nonempty ∧ localPackingNumber K r c ≠ ⊤ then
        Real.log ((localPackingNumber K r c).toNat : ℝ)
      else 0 := by
  dsimp only [localMetricEntropy]
  split_ifs <;> rfl

/-- The local metric entropy is always nonnegative. -/
theorem localMetricEntropy_nonneg (K : Set E) (r c : ℝ) : 0 ≤ localMetricEntropy K r c := by
  classical
  rw [localMetricEntropy_def]
  split_ifs with h
  · rcases h with ⟨hr, _, hK, hfin⟩
    have h1 : 1 ≤ (localPackingNumber K r c).toNat := by
      have hpos : (1 : ℕ∞) ≤ ((localPackingNumber K r c).toNat : ℕ∞) := by
        rw [ENat.natCast_toNat hfin]
        exact one_le_localPackingNumber hK hr.le c
      exact Nat.cast_le (α := ℕ∞).mp hpos
    refine Real.log_nonneg ?_
    exact_mod_cast h1
  · exact le_rfl

/-- The local metric entropy of the empty set is `0`. -/
@[simp]
theorem localMetricEntropy_empty (r c : ℝ) : localMetricEntropy (∅ : Set E) r c = 0 := by
  classical
  simp [localMetricEntropy_def]

/-- The local metric entropy vanishes for nonpositive radius `r ≤ 0`. -/
theorem localMetricEntropy_of_nonpos {K : Set E} {r : ℝ} (hr : r ≤ 0) (c : ℝ) :
    localMetricEntropy K r c = 0 := by
  classical
  rw [localMetricEntropy_def]
  simp [not_lt.mpr hr]

/-- Conventional zero-radius value `localMetricEntropy K 0 c = 0`. -/
@[simp]
theorem localMetricEntropy_zero_left (K : Set E) (c : ℝ) : localMetricEntropy K 0 c = 0 :=
  localMetricEntropy_of_nonpos le_rfl c

/-- Evaluation of `localMetricEntropy` in the nondegenerate regime `K.Nonempty`, `0 < r`,
`1 < c`, and `localPackingNumber K r c ≠ ⊤`. -/
theorem localMetricEntropy_eq_log {K : Set E} {r c : ℝ} (hK : K.Nonempty) (hr : 0 < r)
    (hc : 1 < c) (hfin : localPackingNumber K r c ≠ ⊤) :
    localMetricEntropy K r c = Real.log ((localPackingNumber K r c).toNat : ℝ) := by
  classical
  rw [localMetricEntropy_def]
  simp [hK, hr, hc, hfin]

end LocalPackingAndEntropy

/-! ### 5. Structural Properties of Local Entropy and Star-Shaped Sets -/

section Monotonicity

/-- For a star-shaped set `K` in a real seminormed space, `r ↦ localPackingNumber K r c` is
antitone on `(0, ∞)`. -/
theorem localPackingNumber_antitone_of_isStarShaped {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsStarShaped K) (c : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr : r₁ ≤ r₂) : localPackingNumber K r₂ c ≤ localPackingNumber K r₁ c := by
  obtain ⟨xstar, hxstar, hstar⟩ := hK
  have hr₂ : 0 < r₂ := hr₁.trans_le hr
  set t : ℝ := r₁ / r₂
  have ht0 : 0 < t := div_pos hr₁ hr₂
  have ht1 : t ≤ 1 := (div_le_one hr₂).2 hr
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  let f : E → E := fun u ↦ (1 - t) • xstar + t • u
  have hf_inj : Function.Injective f := by
    intro u v huv
    have hsmul : t • u = t • v := add_left_cancel huv
    exact smul_right_injective E ht0.ne' hsmul
  have hf_mem : ∀ {u : E}, u ∈ K → f u ∈ K := fun hu ↦ hstar hu h1t ht0.le (sub_add_cancel 1 t)
  have hf_dist : ∀ u v : E, dist (f u) (f v) = t * dist u v := fun u v ↦ by
    have hsub : f u - f v = t • (u - v) := by
      dsimp [f]
      rw [add_sub_add_left_eq_sub, ← smul_sub]
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht0.le, dist_eq_norm]
  refine iSup₂_le fun ν hν ↦ ?_
  refine closedPackingNumber_le_of_forall_finset_card_le fun S hSsub hSpack ↦ ?_
  classical
  have hS'_sub : ((S.image f : Finset E) : Set E) ⊆ K ∩ Metric.closedBall (f ν) r₁ := by
    intro w hw
    simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hw
    obtain ⟨u, huS, rfl⟩ := hw
    obtain ⟨huK, huBall⟩ := hSsub huS
    refine ⟨hf_mem huK, mem_closedBall.mpr ?_⟩
    rw [hf_dist]
    have hmul : t * dist u ν ≤ t * r₂ := mul_le_mul_of_nonneg_left (mem_closedBall.mp huBall) ht0.le
    have htr₂ : t * r₂ = r₁ := div_mul_cancel₀ r₁ hr₂.ne'
    exact hmul.trans_eq htr₂
  have hS'_pack : IsClosedPacking (r₁ / c) ((S.image f : Finset E) : Set E) := by
    intro w₁ hw₁ w₂ hw₂ hwne
    simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hw₁ hw₂
    obtain ⟨u₁, hu₁, rfl⟩ := hw₁
    obtain ⟨u₂, hu₂, rfl⟩ := hw₂
    have hune : u₁ ≠ u₂ := fun h ↦ hwne (congrArg f h)
    rw [hf_dist]
    have hmul : t * (r₂ / c) ≤ t * dist u₁ u₂ :=
      mul_le_mul_of_nonneg_left (hSpack hu₁ hu₂ hune) ht0.le
    have htr : t * (r₂ / c) = r₁ / c := by
      dsimp [t]
      rw [div_mul_div_cancel₀ hr₂.ne']
    exact htr ▸ hmul
  calc (S.card : ℕ∞)
      = ((S.image f).card : ℕ∞) := by rw [Finset.card_image_of_injective S hf_inj]
    _ ≤ closedPackingNumber (r₁ / c) (K ∩ Metric.closedBall (f ν) r₁) :=
        hS'_pack.card_le_closedPackingNumber hS'_sub
    _ ≤ localPackingNumber K r₁ c :=
        closedPackingNumber_inter_closedBall_le_localPackingNumber (hf_mem hν) r₁ c

/-- For a star-shaped set `K` in a real seminormed space, `r ↦ localMetricEntropy K r c` is
antitone on `(0, ∞)` whenever `localPackingNumber K r₁ c ≠ ⊤`. -/
theorem localMetricEntropy_antitone_of_isStarShaped_of_ne_top {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (hK : IsStarShaped K)
    {c r₁ r₂ : ℝ} (hc : 1 < c) (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    (hfin₁ : localPackingNumber K r₁ c ≠ ⊤) :
    localMetricEntropy K r₂ c ≤ localMetricEntropy K r₁ c := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr
  have hle : localPackingNumber K r₂ c ≤ localPackingNumber K r₁ c :=
    localPackingNumber_antitone_of_isStarShaped hK c hr₁ hr
  have hfin₂ : localPackingNumber K r₂ c ≠ ⊤ := ne_top_of_le_ne_top hfin₁ hle
  have hK_ne : K.Nonempty := hK.nonempty
  rw [localMetricEntropy_eq_log hK_ne hr₂ hc hfin₂, localMetricEntropy_eq_log hK_ne hr₁ hc hfin₁]
  have hpos₂ : 0 < ((localPackingNumber K r₂ c).toNat : ℝ) := by
    have h1 : 1 ≤ (localPackingNumber K r₂ c).toNat := by
      have hge : (1 : ℕ∞) ≤ ((localPackingNumber K r₂ c).toNat : ℕ∞) := by
        rw [ENat.natCast_toNat hfin₂]
        exact one_le_localPackingNumber hK_ne hr₂.le c
      exact Nat.cast_le (α := ℕ∞).mp hge
    exact_mod_cast lt_of_lt_of_le zero_lt_one h1
  refine Real.log_le_log hpos₂ ?_
  exact_mod_cast ENat.toNat_le_toNat hle hfin₁

end Monotonicity

section Volumetric

/-- Every finite closed `ε`-packing (`ε > 0`) inside a closed ball `Metric.closedBall x r`
(`r ≥ 0`) of a finite-dimensional real normed space has at most `(1 + 2 * r / ε) ^ finrank ℝ E`
elements. -/
theorem IsClosedPacking.card_le_of_subset_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : Finset E} {x : E} {r ε : ℝ}
    (hr : 0 ≤ r) (hε : 0 < ε) (hs : IsClosedPacking ε (s : Set E))
    (hsx : (s : Set E) ⊆ Metric.closedBall x r) :
    (s.card : ℝ) ≤ (1 + 2 * r / ε) ^ Module.finrank ℝ E := by
  let rNN : ℝ≥0 := ⟨r, hr⟩
  have hcoe_r : (rNN : ℝ) = r := rfl
  have hbound : ∀ t : ℝ, t ∈ Ioo (0 : ℝ) ε →
      (s.card : ℝ) ≤ (1 + 2 * r / t) ^ Module.finrank ℝ E := fun t ht ↦ by
    let tNN : ℝ≥0 := ⟨t, ht.1.le⟩
    have hcoe_t : (tNN : ℝ) = t := rfl
    have htNN : tNN ≠ 0 := NNReal.coe_ne_zero.mp ht.1.ne'
    have hsep : Metric.IsSeparated (tNN : ℝ≥0∞) (s : Set E) := hs.isSeparated ht.2
    have hsx' : (s : Set E) ⊆ Metric.closedBall x (rNN : ℝ) := hsx
    have hres := TauCeti.card_le_of_isSeparated_of_subset_closedBall htNN hsep hsx'
    rwa [hcoe_r, hcoe_t] at hres
  have htend : Tendsto (fun t : ℝ ↦ (1 + 2 * r / t) ^ Module.finrank ℝ E)
      (𝓝[<] ε) (𝓝 ((1 + 2 * r / ε) ^ Module.finrank ℝ E)) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (1 + 2 * r / t) ^ Module.finrank ℝ E) ε := by
      refine ContinuousAt.pow ?_ _
      exact continuousAt_const.add (continuousAt_const.div continuousAt_id hε.ne')
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT hε) hbound)

/-- A subset of a closed ball in a finite-dimensional real normed space has finite closed
`ε`-packing number for every `ε > 0`. -/
theorem closedPackingNumber_ne_top_of_subset_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A : Set E} {x : E} {r ε : ℝ}
    (hr : 0 ≤ r) (hε : 0 < ε) (hA : A ⊆ Metric.closedBall x r) :
    closedPackingNumber ε A ≠ ⊤ := by
  let N : ℕ := ⌊(1 + 2 * r / ε) ^ Module.finrank ℝ E⌋₊
  have hle : closedPackingNumber ε A ≤ (N : ℕ∞) := by
    refine closedPackingNumber_le_of_forall_finset_card_le fun s hsA hs ↦ ?_
    have hcard := hs.card_le_of_subset_closedBall hr hε (hsA.trans hA)
    exact Nat.cast_le.mpr (Nat.le_floor hcard)
  exact ne_top_of_le_ne_top (WithTop.coe_ne_top (a := N)) hle

/-- Closed packing number upper bound on a subset of a closed ball in a finite-dimensional real
normed space. -/
theorem closedPackingNumber_le_pow_of_subset_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A : Set E} {x : E} {r ε : ℝ}
    (hr : 0 ≤ r) (hε : 0 < ε) (hA : A ⊆ Metric.closedBall x r) :
    ((closedPackingNumber ε A).toNat : ℝ) ≤ (1 + 2 * r / ε) ^ Module.finrank ℝ E := by
  have hfin := closedPackingNumber_ne_top_of_subset_closedBall hr hε hA
  rcases eq_empty_or_nonempty A with rfl | hAne
  · simp only [closedPackingNumber_empty, ENat.toNat_zero, Nat.cast_zero]
    positivity
  · obtain ⟨S, hSA, hS, _, hcard⟩ := exists_finset_card_eq_closedPackingNumber hAne hfin
    have htoNat : (closedPackingNumber ε A).toNat = S.card := by
      rw [← hcard, ENat.toNat_natCast]
    rw [htoNat]
    exact hS.card_le_of_subset_closedBall hr hε (hSA.trans hA)

/-- Volumetric lower bound on the closed `(r / c)`-packing number of a closed ball in any
finite-dimensional real normed space for `r > 0` and `c > 0`. -/
theorem pow_le_closedPackingNumber_closedBall_of_finiteDimensional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (x : E) {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    (c ^ Module.finrank ℝ E : ℝ) ≤
      ((closedPackingNumber (r / c) (Metric.closedBall x r)).toNat : ℝ) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hrc : 0 < r / c := div_pos hr hc
  have hfin : closedPackingNumber (r / c) (Metric.closedBall x r) ≠ ⊤ :=
    closedPackingNumber_ne_top_of_subset_closedBall hr.le hrc Subset.rfl
  obtain ⟨S, _, _, hcard, hcov⟩ := exists_maximal_isClosedPacking_ball hrc hfin
  have hcov' : Metric.closedBall x r ⊆ ⋃ s ∈ S, Metric.closedBall s (r / c) :=
    hcov.trans (iUnion₂_mono fun _ _ ↦ ball_subset_closedBall)
  have hvol_le : μ (Metric.closedBall x r) ≤ ∑ s ∈ S, μ (Metric.closedBall s (r / c)) :=
    (measure_mono hcov').trans (measure_biUnion_finset_le S _)
  have hleft : μ (Metric.closedBall x r) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ (Metric.ball 0 1) :=
    μ.addHaar_closedBall x hr.le
  have hright : ∑ s ∈ S, μ (Metric.closedBall s (r / c)) =
      (S.card : ℝ≥0∞) * ENNReal.ofReal ((r / c) ^ Module.finrank ℝ E) * μ (Metric.ball 0 1) := by
    calc ∑ s ∈ S, μ (Metric.closedBall s (r / c))
        = ∑ _s ∈ S, (ENNReal.ofReal ((r / c) ^ Module.finrank ℝ E) * μ (Metric.ball 0 1)) := by
          refine Finset.sum_congr rfl fun s _ ↦ μ.addHaar_closedBall s hrc.le
      _ = (S.card : ℝ≥0∞) * (ENNReal.ofReal ((r / c) ^ Module.finrank ℝ E) *
            μ (Metric.ball 0 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal ((r / c) ^ Module.finrank ℝ E) *
            μ (Metric.ball 0 1) := by ring
  rw [hleft, hright] at hvol_le
  have hunit_ne0 : μ (Metric.ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 zero_lt_one).ne'
  have hunit_nt : μ (Metric.ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hpow_le : ENNReal.ofReal (r ^ Module.finrank ℝ E) ≤
      (S.card : ℝ≥0∞) * ENNReal.ofReal ((r / c) ^ Module.finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left hunit_ne0 hunit_nt).1 hvol_le
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hpow_le
  have hreal_le : r ^ Module.finrank ℝ E ≤ (S.card : ℝ) * (r / c) ^ Module.finrank ℝ E := by
    have h := ENNReal.toReal_le_of_le_ofReal (by positivity) hpow_le
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ r ^ Module.finrank ℝ E)] using h
  have hdiv : (c ^ Module.finrank ℝ E : ℝ) ≤ (S.card : ℝ) := by
    have hrc_pow : 0 < (r / c) ^ Module.finrank ℝ E := pow_pos hrc _
    have hc_eq : c ^ Module.finrank ℝ E =
        r ^ Module.finrank ℝ E / (r / c) ^ Module.finrank ℝ E := by
      rw [div_pow, div_div_eq_mul_div, mul_div_cancel_left₀ _ (pow_ne_zero _ hr.ne')]
    rw [hc_eq, div_le_iff₀ hrc_pow]
    exact hreal_le
  have htoNat : (closedPackingNumber (r / c) (Metric.closedBall x r)).toNat = S.card := by
    rw [← hcard, ENat.toNat_natCast]
  exact htoNat ▸ hdiv

section Euclidean

variable {n : ℕ}

/-- Every local intersection `K ∩ Metric.closedBall ν r` (`0 < r`, `0 < c`) in
`EuclideanSpace ℝ (Fin n)` has finite closed `(r / c)`-packing number. -/
theorem closedPackingNumber_inter_closedBall_ne_top (K : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n)) {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    closedPackingNumber (r / c) (K ∩ Metric.closedBall ν r) ≠ ⊤ :=
  closedPackingNumber_ne_top_of_subset_closedBall hr.le (div_pos hr hc) inter_subset_right

/-- Volumetric upper bound on a single local ball intersection in `EuclideanSpace ℝ (Fin n)`
(including `n = 0`). -/
theorem closedPackingNumber_inter_closedBall_le_pow (K : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n)) {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ((closedPackingNumber (r / c) (K ∩ Metric.closedBall ν r)).toNat : ℝ) ≤ (1 + 2 * c) ^ n := by
  have h := closedPackingNumber_le_pow_of_subset_closedBall hr.le (div_pos hr hc)
    (inter_subset_right : K ∩ Metric.closedBall ν r ⊆ Metric.closedBall ν r)
  have hratio : 1 + 2 * r / (r / c) = 1 + 2 * c := by
    field_simp [hr.ne', hc.ne']
  simpa [finrank_euclideanSpace_fin, hratio] using h

/-- For `K : Set (EuclideanSpace ℝ (Fin n))`, `0 < r`, and `0 < c`, the maximal local packing
number `localPackingNumber K r c` is finite. -/
theorem localPackingNumber_ne_top (K : Set (EuclideanSpace ℝ (Fin n))) {r c : ℝ}
    (hr : 0 < r) (hc : 0 < c) : localPackingNumber K r c ≠ ⊤ := by
  let N : ℕ := ⌊(1 + 2 * c) ^ n⌋₊
  have hle : localPackingNumber K r c ≤ (N : ℕ∞) := by
    refine iSup₂_le fun ν _ ↦ ?_
    have hfin := closedPackingNumber_inter_closedBall_ne_top K ν hr hc
    have hpow := closedPackingNumber_inter_closedBall_le_pow K ν hr hc
    have htoNat : (closedPackingNumber (r / c) (K ∩ Metric.closedBall ν r)).toNat ≤ N :=
      Nat.le_floor hpow
    rw [← ENat.natCast_toNat hfin]
    exact Nat.cast_le.mpr htoNat
  exact ne_top_of_le_ne_top (WithTop.coe_ne_top (a := N)) hle

/-- Volumetric upper bound on the local packing number of any subset
`K ⊆ EuclideanSpace ℝ (Fin n)` (including `n = 0`). -/
theorem localPackingNumber_le_pow (K : Set (EuclideanSpace ℝ (Fin n))) {r c : ℝ}
    (hr : 0 < r) (hc : 0 < c) :
    ((localPackingNumber K r c).toNat : ℝ) ≤ (1 + 2 * c) ^ n := by
  rcases eq_empty_or_nonempty K with rfl | hKne
  · simp only [localPackingNumber_empty, ENat.toNat_zero, Nat.cast_zero]
    positivity
  · have hfin := localPackingNumber_ne_top K hr hc
    obtain ⟨ν, _, S, hsub, hpack, _, hcard⟩ :=
      exists_localPacking_eq_localPackingNumber hKne hr.le hfin
    have htoNat : (localPackingNumber K r c).toNat = S.card := by
      rw [← hcard, ENat.toNat_natCast]
    rw [htoNat]
    have h := hpack.card_le_of_subset_closedBall hr.le (div_pos hr hc)
      (hsub.trans inter_subset_right)
    have hratio : 1 + 2 * r / (r / c) = 1 + 2 * c := by
      field_simp [hr.ne', hc.ne']
    simpa [finrank_euclideanSpace_fin, hratio] using h

/-- Volumetric logarithmic upper bound on local metric entropy in `EuclideanSpace ℝ (Fin n)`:
`localMetricEntropy K r c ≤ n * Real.log (1 + 2 * c)` for all `r : ℝ` and `0 ≤ c` (including
`n = 0`). -/
theorem localMetricEntropy_le_mul_log (K : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    localMetricEntropy K r c ≤ (n : ℝ) * Real.log (1 + 2 * c) := by
  classical
  rw [localMetricEntropy_def]
  split_ifs with h
  · rcases h with ⟨hr, hc1, hK, hfin⟩
    have hpos : 0 < ((localPackingNumber K r c).toNat : ℝ) := by
      have h1 : 1 ≤ (localPackingNumber K r c).toNat := by
        have hge : (1 : ℕ∞) ≤ ((localPackingNumber K r c).toNat : ℕ∞) := by
          rw [ENat.natCast_toNat hfin]
          exact one_le_localPackingNumber hK hr.le c
        exact Nat.cast_le (α := ℕ∞).mp hge
      exact_mod_cast lt_of_lt_of_le zero_lt_one h1
    have hpow := localPackingNumber_le_pow K hr (zero_lt_one.trans hc1)
    calc Real.log ((localPackingNumber K r c).toNat : ℝ)
        ≤ Real.log ((1 + 2 * c) ^ n) := Real.log_le_log hpos hpow
      _ = (n : ℝ) * Real.log (1 + 2 * c) := Real.log_pow (1 + 2 * c) n
  · have hlog : 0 ≤ Real.log (1 + 2 * c) := Real.log_nonneg (by linarith)
    exact mul_nonneg (Nat.cast_nonneg n) hlog

/-- For a nonempty set `K : Set (EuclideanSpace ℝ (Fin n))`, `0 < r`, and `0 < c`, the maximal
local packing number is attained by a concrete nonempty finite packing inside some
`K ∩ Metric.closedBall ν r`. -/
theorem exists_localPacking_eq_localPackingNumber_euclidean
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : K.Nonempty) {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∃ ν ∈ K, ∃ S : Finset (EuclideanSpace ℝ (Fin n)),
      (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ K ∩ Metric.closedBall ν r ∧
      IsClosedPacking (r / c) (S : Set (EuclideanSpace ℝ (Fin n))) ∧ S.Nonempty ∧
      (S.card : ℕ∞) = localPackingNumber K r c :=
  exists_localPacking_eq_localPackingNumber hK hr.le (localPackingNumber_ne_top K hr hc)

/-- For a star-shaped set `K : Set (EuclideanSpace ℝ (Fin n))` and `c > 1`, the local metric
entropy `r ↦ localMetricEntropy K r c` is antitone on `(0, ∞)`. -/
theorem localMetricEntropy_antitone_of_isStarShaped {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsStarShaped K) {c r₁ r₂ : ℝ} (hc : 1 < c) (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) :
    localMetricEntropy K r₂ c ≤ localMetricEntropy K r₁ c :=
  localMetricEntropy_antitone_of_isStarShaped_of_ne_top hK hc hr₁ hr
    (localPackingNumber_ne_top K hr₁ (zero_lt_one.trans hc))

/-- Volumetric lower bound on the closed `(r / c)`-packing number of a closed Euclidean ball
`Metric.closedBall x r` for `0 < r` and `1 ≤ c` (including `n = 0`). -/
theorem pow_le_closedPackingNumber_closedBall (x : EuclideanSpace ℝ (Fin n)) {r c : ℝ}
    (hr : 0 < r) (hc : 1 ≤ c) :
    (c ^ n : ℝ) ≤ ((closedPackingNumber (r / c) (Metric.closedBall x r)).toNat : ℝ) := by
  simpa [finrank_euclideanSpace_fin] using
    pow_le_closedPackingNumber_closedBall_of_finiteDimensional x hr (zero_lt_one.trans_le hc)

/-- Inherited logarithmic lower bound: if `ν ∈ K` and the closed ball packing number is bounded
above by the local packing number at `ν` (in particular whenever `Metric.closedBall ν r ⊆ K`),
then `n * Real.log c ≤ localMetricEntropy K r c`. -/
theorem mul_log_le_localMetricEntropy_of_le {K : Set (EuclideanSpace ℝ (Fin n))}
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ν ∈ K) {r c : ℝ} (hr : 0 < r) (hc : 1 < c)
    (hle : closedPackingNumber (r / c) (Metric.closedBall ν r) ≤
      closedPackingNumber (r / c) (K ∩ Metric.closedBall ν r)) :
    (n : ℝ) * Real.log c ≤ localMetricEntropy K r c := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hfin : localPackingNumber K r c ≠ ⊤ := localPackingNumber_ne_top K hr hc0
  rw [localMetricEntropy_eq_log ⟨ν, hν⟩ hr hc hfin]
  have hchain : closedPackingNumber (r / c) (Metric.closedBall ν r) ≤ localPackingNumber K r c :=
    hle.trans (closedPackingNumber_inter_closedBall_le_localPackingNumber hν r c)
  have hpow : (c ^ n : ℝ) ≤ ((localPackingNumber K r c).toNat : ℝ) := by
    refine (pow_le_closedPackingNumber_closedBall ν hr hc.le).trans ?_
    exact_mod_cast ENat.toNat_le_toNat hchain hfin
  calc (n : ℝ) * Real.log c
      = Real.log (c ^ n) := (Real.log_pow c n).symm
    _ ≤ Real.log ((localPackingNumber K r c).toNat : ℝ) :=
        Real.log_le_log (pow_pos hc0 n) hpow

/-- Whenever `Metric.closedBall ν r ⊆ K` in `EuclideanSpace ℝ (Fin n)` with `0 < r` and `1 < c`,
`n * Real.log c ≤ localMetricEntropy K r c`. -/
theorem mul_log_le_localMetricEntropy_of_closedBall_subset {K : Set (EuclideanSpace ℝ (Fin n))}
    {ν : EuclideanSpace ℝ (Fin n)} {r c : ℝ} (hr : 0 < r) (hc : 1 < c)
    (hsub : Metric.closedBall ν r ⊆ K) :
    (n : ℝ) * Real.log c ≤ localMetricEntropy K r c := by
  refine mul_log_le_localMetricEntropy_of_le (hsub (mem_closedBall_self hr.le)) hr hc ?_
  rw [inter_eq_self_of_subset_right hsub]

end Euclidean

end Volumetric

section Segments

variable {E : Type*} [PseudoMetricSpace E] [AddCommMonoid E] [Module ℝ E]

/-- A star-shaped set `K` contains a line segment of length at least `η` for every
`η < Metric.diam K / 2`. Note that if `K` is unbounded, Mathlib assigns `Metric.diam K = 0`, so
`η < 0` is trivially witnessed by the degenerate segment `[xstar, xstar]`, while `0 ≤ η` forces
`0 < Metric.diam K` and boundedness. -/
theorem exists_segment_length_ge_of_isStarShaped_bounded {K : Set E} (hK : IsStarShaped K)
    {η : ℝ} (hη : η < Metric.diam K / 2) :
    ∃ a ∈ K, ∃ b ∈ K, segment ℝ a b ⊆ K ∧ η ≤ dist a b := by
  obtain ⟨xstar, hxstar, hstar⟩ := hK
  rcases le_or_gt η 0 with hη0 | hη0
  · exact ⟨xstar, hxstar, xstar, hxstar, hstar.segment_subset hxstar, by simpa using hη0⟩
  · have hdiam : 2 * η < Metric.diam K := by linarith
    have hpair : ∃ x ∈ K, ∃ y ∈ K, 2 * η < dist x y := by
      by_contra! hle
      exact hdiam.not_ge (Metric.diam_le_of_forall_dist_le (by linarith) hle)
    obtain ⟨x, hx, y, hy, hxy⟩ := hpair
    have htri : 2 * η < dist x xstar + dist y xstar :=
      hxy.trans_le (dist_triangle_right x y xstar)
    have hbranch : η < dist xstar x ∨ η < dist xstar y := by
      rw [dist_comm xstar x, dist_comm xstar y]
      by_contra! hle
      linarith
    rcases hbranch with hx_gt | hy_gt
    · exact ⟨xstar, hxstar, x, hx, hstar.segment_subset hx, hx_gt.le⟩
    · exact ⟨xstar, hxstar, y, hy, hstar.segment_subset hy, hy_gt.le⟩

/-- If `K` is star-shaped with positive diameter `0 < Metric.diam K`, then `K` contains a line
segment of length at least `Metric.diam K / 3`. -/
theorem exists_segment_diam_div_three {K : Set E} (hK : IsStarShaped K)
    (hdiam : 0 < Metric.diam K) :
    ∃ a ∈ K, ∃ b ∈ K, segment ℝ a b ⊆ K ∧ Metric.diam K / 3 ≤ dist a b :=
  exists_segment_length_ge_of_isStarShaped_bounded hK (by linarith)

/-- An unbounded star-shaped set `K` contains line segments of arbitrarily large length. -/
theorem exists_segment_length_ge_of_isStarShaped_unbounded {K : Set E} (hK : IsStarShaped K)
    (hub : ¬ Bornology.IsBounded K) (L : ℝ) :
    ∃ a ∈ K, ∃ b ∈ K, segment ℝ a b ⊆ K ∧ L ≤ dist a b := by
  obtain ⟨xstar, hxstar, hstar⟩ := hK
  have hnot_sub : ¬ (K ⊆ Metric.closedBall xstar L) := fun hsub ↦
    hub ((Metric.isBounded_iff_subset_closedBall xstar).2 ⟨L, hsub⟩)
  rw [not_subset] at hnot_sub
  obtain ⟨z, hzK, hzBall⟩ := hnot_sub
  rw [mem_closedBall, not_le, dist_comm] at hzBall
  exact ⟨xstar, hxstar, z, hzK, hstar.segment_subset hzK, hzBall.le⟩

end Segments

/-! ### 6. Concrete Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Concrete L-shaped region `[0, 3] × [0, 1] ∪ [0, 1] × [0, 3]` in `EuclideanSpace ℝ (Fin 2)`. -/
def lShapePlanarSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  { x | (0 ≤ x 0 ∧ x 0 ≤ 3 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) ∨
        (0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 3) }

/-- Definitional expansion of `PaperLib.ProbabilityTheory.lShapePlanarSet`. -/
theorem lShapePlanarSet_def :
    lShapePlanarSet =
      { x : EuclideanSpace ℝ (Fin 2) |
        (0 ≤ x 0 ∧ x 0 ≤ 3 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) ∨
        (0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 3) } := by rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.lShapePlanarSet`. -/
@[simp, grind =]
theorem mem_lShapePlanarSet {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ lShapePlanarSet ↔
      (0 ≤ x 0 ∧ x 0 ≤ 3 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) ∨
      (0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 3) := Iff.rfl

/-- Positive non-convex witness: `lShapePlanarSet` is star-shaped at the origin. -/
theorem isStarShaped_lShapePlanarSet : IsStarShaped lShapePlanarSet := by
  refine ⟨0, ?_, fun y hy a b ha hb hab ↦ ?_⟩
  · simp
  · have hb1 : b ≤ 1 := by linarith
    have hcoord : ∀ i : Fin 2, (a • (0 : EuclideanSpace ℝ (Fin 2)) + b • y) i = b * y i := by
      intro i; simp
    rw [mem_lShapePlanarSet] at hy ⊢
    rw [hcoord 0, hcoord 1]
    rcases hy with ⟨hx0, hx3, hy0, hy1⟩ | ⟨hx0, hx1, hy0, hy3⟩
    · left
      exact ⟨mul_nonneg hb hx0, by nlinarith, mul_nonneg hb hy0, by nlinarith⟩
    · right
      exact ⟨mul_nonneg hb hx0, by nlinarith, mul_nonneg hb hy0, by nlinarith⟩

/-- `lShapePlanarSet` is not convex: the midpoint of `(3, 0)` and `(0, 3)` lies outside it. -/
theorem not_convex_lShapePlanarSet : ¬ Convex ℝ lShapePlanarSet := by
  intro hconv
  let p : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (0 : Fin 2) 3
  let q : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (1 : Fin 2) 3
  have hp : p ∈ lShapePlanarSet := by
    rw [mem_lShapePlanarSet]
    left
    simp [p]
  have hq : q ∈ lShapePlanarSet := by
    rw [mem_lShapePlanarSet]
    right
    simp [q]
  have hmid := hconv hp hq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [mem_lShapePlanarSet] at hmid
  have h0 : ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) 0 = 3 / 2 := by
    simp [p, q]
    norm_num
  have h1 : ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) 1 = 3 / 2 := by
    simp [p, q]
    norm_num
  rw [h0, h1] at hmid
  norm_num at hmid

/-- Negative star-shaped witness: the disjoint union of two closed unit balls centered at
`(-2, 0)` and `(2, 0)` in `EuclideanSpace ℝ (Fin 2)` is not star-shaped. -/
theorem not_isStarShaped_union_disjoint_closedBall :
    ¬ IsStarShaped
      (Metric.closedBall (PiLp.single 2 (0 : Fin 2) (-2 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 ∪
       Metric.closedBall (PiLp.single 2 (0 : Fin 2) (2 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1) := by
  let c₁ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (0 : Fin 2) (-2 : ℝ)
  let c₂ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (0 : Fin 2) (2 : ℝ)
  change ¬ IsStarShaped (Metric.closedBall c₁ 1 ∪ Metric.closedBall c₂ 1)
  rintro ⟨xstar, hxstar, hstar⟩
  have hle0 : ∀ v : EuclideanSpace ℝ (Fin 2), |v 0| ≤ ‖v‖ := fun v ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 2)
  have hnot_mem_union : ∀ {m : EuclideanSpace ℝ (Fin 2)},
      -1 / 2 ≤ m 0 → m 0 ≤ 1 / 2 →
      m ∉ Metric.closedBall c₁ 1 ∪ Metric.closedBall c₂ 1 := by
    intro m hm_lo hm_hi hm
    rcases hm with hm₁ | hm₂
    · have h1 := hle0 (m - c₁)
      have h2 : (m - c₁) 0 = m 0 + 2 := by simp [c₁]
      have hbd : ‖m - c₁‖ ≤ 1 := mem_closedBall.mp hm₁
      rw [h2] at h1
      linarith [le_abs_self (m 0 + 2)]
    · have h1 := hle0 (m - c₂)
      have h2 : (m - c₂) 0 = m 0 - 2 := by simp [c₂]
      have hbd : ‖m - c₂‖ ≤ 1 := mem_closedBall.mp hm₂
      rw [h2] at h1
      linarith [neg_le_abs (m 0 - 2)]
  rcases hxstar with hx₁ | hx₂
  · have h1 : ‖xstar - c₁‖ ≤ 1 := mem_closedBall.mp hx₁
    have h2 := hle0 (xstar - c₁)
    have h3 : (xstar - c₁) 0 = xstar 0 + 2 := by simp [c₁]
    rw [h3] at h2
    rcases abs_le.mp (h2.trans h1) with ⟨hlo, hhi⟩
    have hc₂ : c₂ ∈ Metric.closedBall c₁ 1 ∪ Metric.closedBall c₂ 1 :=
      Or.inr (mem_closedBall_self zero_le_one)
    have hmid := hstar hc₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hm0 : ((1 / 2 : ℝ) • xstar + (1 / 2 : ℝ) • c₂) 0 = (xstar 0 + 2) / 2 := by
      simp [c₂]; ring
    exact hnot_mem_union (by linarith) (by linarith) hmid
  · have h1 : ‖xstar - c₂‖ ≤ 1 := mem_closedBall.mp hx₂
    have h2 := hle0 (xstar - c₂)
    have h3 : (xstar - c₂) 0 = xstar 0 - 2 := by simp [c₂]
    rw [h3] at h2
    rcases abs_le.mp (h2.trans h1) with ⟨hlo, hhi⟩
    have hc₁ : c₁ ∈ Metric.closedBall c₁ 1 ∪ Metric.closedBall c₂ 1 :=
      Or.inl (mem_closedBall_self zero_le_one)
    have hmid := hstar hc₁ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hm0 : ((1 / 2 : ℝ) • xstar + (1 / 2 : ℝ) • c₁) 0 = (xstar 0 - 2) / 2 := by
      simp [c₁]; ring
    exact hnot_mem_union (by linarith) (by linarith) hmid

/-- Concrete closed packing bounds on the unit disk
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` at scale `r / c = 1 / 2`: explicit `5`-point
packing `{0, ±e₀, ±e₁}` vs volumetric upper bound `(1 + 2 * 2) ^ 2 = 25`. -/
theorem closedPackingNumber_closedBall_fin_two_bounds :
    5 ≤ (closedPackingNumber (1 / 2 : ℝ)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).toNat ∧
      ((closedPackingNumber (1 / 2 : ℝ)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).toNat : ℝ) ≤ 25 := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (0 : Fin 2) 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (1 : Fin 2) 1
  let pts : Fin 5 → EuclideanSpace ℝ (Fin 2) := ![0, e₀, -e₀, e₁, -e₁]
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image pts
  have hnorm_e₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm_e₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hSsub : (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ B := by
    rintro w hw
    simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hw
    obtain ⟨i, rfl⟩ := hw
    rw [mem_closedBall_zero_iff]
    fin_cases i
    · simp [pts]
    · simpa [pts] using hnorm_e₀.le
    · simpa [pts, norm_neg] using hnorm_e₀.le
    · simpa [pts] using hnorm_e₁.le
    · simpa [pts, norm_neg] using hnorm_e₁.le
  have hdist_max : ∀ {u w : EuclideanSpace ℝ (Fin 2)},
      1 ≤ max |u 0 - w 0| |u 1 - w 1| → 1 ≤ dist u w := fun {u w} h ↦ by
    have h0 : |u 0 - w 0| ≤ dist u w := by
      rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - w) 0
    have h1 : |u 1 - w 1| ≤ dist u w := by
      rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - w) 1
    exact h.trans (max_le h0 h1)
  have hdist_pts : ∀ i j : Fin 5, i ≠ j → 1 ≤ dist (pts i) (pts j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | (refine hdist_max ?_; dsimp only [pts, e₀, e₁]; simp)
    all_goals norm_num
  have hinj : Function.Injective pts := fun i j hij ↦ by
    by_contra hne
    have h1 := hdist_pts i j hne
    rw [hij, dist_self] at h1
    linarith
  have hSpack : IsClosedPacking (1 / 2 : ℝ) (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro _ hu _ hv hne
    simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
    obtain ⟨i, rfl⟩ := hu
    obtain ⟨j, rfl⟩ := hv
    have hij : i ≠ j := fun h ↦ hne (congrArg pts h)
    linarith [hdist_pts i j hij]
  have hcard5 : S.card = 5 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hfin : closedPackingNumber (1 / 2 : ℝ) B ≠ ⊤ := by
    simpa [B] using closedPackingNumber_ne_top_of_subset_closedBall
      (x := (0 : EuclideanSpace ℝ (Fin 2))) zero_le_one (by norm_num : (0 : ℝ) < 1 / 2) Subset.rfl
  constructor
  · have hle : (5 : ℕ∞) ≤ closedPackingNumber (1 / 2 : ℝ) B := by
      simpa [hcard5] using hSpack.card_le_closedPackingNumber hSsub
    have hge : (5 : ℕ∞) ≤ ((closedPackingNumber (1 / 2 : ℝ) B).toNat : ℕ∞) := by
      rwa [ENat.natCast_toNat hfin]
    exact Nat.cast_le (α := ℕ∞).mp hge
  · have hup := closedPackingNumber_le_pow_of_subset_closedBall
      (A := B) (x := (0 : EuclideanSpace ℝ (Fin 2))) zero_le_one (by norm_num : (0 : ℝ) < 1 / 2)
      Subset.rfl
    have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    rw [hfinrank] at hup
    change ((closedPackingNumber (1 / 2 : ℝ) B).toNat : ℝ) ≤ 25
    linarith [show (1 + 2 * (1 : ℝ) / (1 / 2)) ^ 2 = 25 by norm_num]

/-- Concrete two-sided local metric entropy witness for the closed unit disk in
`EuclideanSpace ℝ (Fin 2)` at `r = 1, c = 2`:
`2 * Real.log 2 ≤ localMetricEntropy B 1 2 ≤ 2 * Real.log 5`. -/
theorem localMetricEntropy_closedBall_fin_two_bounds :
    2 * Real.log 2 ≤
        localMetricEntropy (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 2 ∧
      localMetricEntropy (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 2 ≤
        2 * Real.log 5 := by
  refine ⟨?_, ?_⟩
  · simpa using mul_log_le_localMetricEntropy_of_closedBall_subset
      (K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (ν := 0) (r := 1) (c := 2) zero_lt_one one_lt_two Subset.rfl
  · simpa [show (1 + 2 * (2 : ℝ)) = 5 by norm_num] using
      localMetricEntropy_le_mul_log (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1
        (by norm_num : (0 : ℝ) ≤ 2)

end Witnesses

end PaperLib.ProbabilityTheory
