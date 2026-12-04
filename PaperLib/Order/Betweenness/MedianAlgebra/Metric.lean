module

public import PaperLib.Order.Betweenness.MedianAlgebra.Topological
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Order.UpperLower.Dilworth

/-!
# Median Metric Spaces, Bowditch Pseudometric, and Finite-Rank Local Open-Convexity

Metric geometry of median algebras inside `namespace PaperLib`, extending
`PaperLib.Order.Betweenness.MedianAlgebra.Topological`:

1. **Median metric spaces**: `PaperLib.MedianAlgebra.IsMedianMetricSpace` (interval additivity
   `dist x y = dist x (median x y z) + dist (median x y z) y`), full API
   (`isMedianMetricSpace_def`, `isMedianMetricSpace_iff`, `dist_eq_add_median_left`,
   `dist_eq_add_median_right`, `dist_eq_add_median_outer`, `mem_interval_iff_dist_eq`,
   `eq_median_of_isMetricMedian`, `PaperLib.Subtype.instIsMedianMetricSpace`), and canonical
   instances on `ℝ`, `unitInterval`, and `PiLp 1`.
2. **Wall weights and 1-Lipschitz median**: `PaperLib.MedianAlgebra.isSeparatingWalls_univ`,
   exact additive wall-weight decomposition on finite median metric spaces,
   `PaperLib.MedianAlgebra.dist_median_le_sum`, `PaperLib.MedianAlgebra.lipschitzWith_median_right`,
   `PaperLib.MedianAlgebra.uniformContinuous_median`,
   `PaperLib.MedianAlgebra.continuousMedian_of_isMedianMetricSpace`.
3. **Bowditch pseudometric**: `PaperLib.MedianAlgebra.bowditchDist` (`σ`), metric axioms
   (`bowditchDist_nonneg`, `bowditchDist_self`, `bowditchDist_comm`, `bowditchDist_triangle`,
   `bowditchDist_le_dist`), `PaperLib.MedianAlgebra.bowditchBall`,
   `PaperLib.MedianAlgebra.isOpen_bowditchBall`, and `PaperLib.MedianAlgebra.isConvex_bowditchBall`.
4. **Finite-rank `l¹` interval embeddings and local open-convexity**: Dilworth chain-partition
   bound via join-prime minimal elements of half-spaces,
   `PaperLib.MedianAlgebra.exists_l1_isometry_finite_subset_interval`, Tychonoff compactness lifting
   to `PaperLib.MedianAlgebra.dist_le_mul_bowditchDist`,
   `PaperLib.MedianAlgebra.locallyOpenConvexMedian_of_hasFiniteMedianRank`, and
   `PaperLib.MedianAlgebra.locallyOpenConvexMedian_interval_of_hasFiniteMedianRank`.
5. **Nontrivial witnesses**: Positive witnesses on `ℝ`, `unitInterval` (with rank `1`), and
   `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` (with rank `2`), together with the negative witness
   `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `PaperLib.WithLp.instMedianAlgebra`, `PaperLib.MedianAlgebra.IsMedianMetricSpace`,
  `PaperLib.MedianAlgebra.isMedianMetricSpace_def`,
  `PaperLib.MedianAlgebra.isMedianMetricSpace_iff`,
  `PaperLib.MedianAlgebra.dist_eq_add_median_left`,
  `PaperLib.MedianAlgebra.dist_eq_add_median_right`,
  `PaperLib.MedianAlgebra.dist_eq_add_median_outer`,
  `PaperLib.MedianAlgebra.mem_interval_iff_dist_eq`,
  `PaperLib.MedianAlgebra.eq_median_of_isMetricMedian`,
  `PaperLib.Subtype.instIsMedianMetricSpace`,
  `PaperLib.MedianAlgebra.real_isMedianMetricSpace`,
  `PaperLib.MedianAlgebra.unitInterval_isMedianMetricSpace`,
  `PaperLib.PiLp.instIsMedianMetricSpaceOne`,
  `PaperLib.MedianAlgebra.piLp_one_real_isMedianMetricSpace`
- `PaperLib.MedianAlgebra.isSeparatingWalls_univ`, `PaperLib.MedianAlgebra.dist_median_le_sum`,
  `PaperLib.MedianAlgebra.lipschitzWith_median_right`,
  `PaperLib.MedianAlgebra.uniformContinuous_median`,
  `PaperLib.MedianAlgebra.continuousMedian_of_isMedianMetricSpace`
- `PaperLib.MedianAlgebra.bowditchDist`, `PaperLib.MedianAlgebra.bowditchDist_nonneg`,
  `PaperLib.MedianAlgebra.bowditchDist_self`, `PaperLib.MedianAlgebra.bowditchDist_comm`,
  `PaperLib.MedianAlgebra.bowditchDist_triangle`, `PaperLib.MedianAlgebra.bowditchDist_le_dist`,
  `PaperLib.MedianAlgebra.bowditchBall`, `PaperLib.MedianAlgebra.isOpen_bowditchBall`,
  `PaperLib.MedianAlgebra.isConvex_bowditchBall`
- `PaperLib.MedianAlgebra.exists_l1_isometry_finite_subset_interval`,
  `PaperLib.MedianAlgebra.dist_le_mul_bowditchDist`,
  `PaperLib.MedianAlgebra.locallyOpenConvexMedian_of_hasFiniteMedianRank`,
  `PaperLib.MedianAlgebra.locallyOpenConvexMedian_interval_of_hasFiniteMedianRank`
- `PaperLib.MedianAlgebra.hasFiniteMedianRank_one_of_linearOrder`,
  `PaperLib.MedianAlgebra.unitInterval_hasFiniteMedianRank_one`,
  `PaperLib.MedianAlgebra.piLp_one_real_hasFiniteMedianRank`,
  `PaperLib.MedianAlgebra.not_isMedianMetricSpace_euclideanSpace`
-/

public section

namespace PaperLib

open scoped NNReal ENNReal Topology

/-! ### Median algebras on `WithLp` and `PiLp` -/

section WithLpMedian

/-- Coordinatewise `MedianAlgebra` structure transferred onto `WithLp p V`. -/
instance WithLp.instMedianAlgebra (p : ℝ≥0∞) {V : Type*} [MedianAlgebra V] :
    MedianAlgebra (WithLp p V) where
  median x y z := WithLp.toLp p (median x.ofLp y.ofLp z.ofLp)
  median_comm_right x y z :=
    (WithLp.equiv p V).injective (MedianAlgebra.median_comm_right x.ofLp y.ofLp z.ofLp)
  median_comm_left x y z :=
    (WithLp.equiv p V).injective (MedianAlgebra.median_comm_left x.ofLp y.ofLp z.ofLp)
  median_self_left x y :=
    (WithLp.equiv p V).injective (MedianAlgebra.median_self_left x.ofLp y.ofLp)
  median_distrib x y z u v :=
    (WithLp.equiv p V).injective
      (MedianAlgebra.median_distrib x.ofLp y.ofLp z.ofLp u.ofLp v.ofLp)

@[simp, grind =] lemma WithLp.ofLp_median (p : ℝ≥0∞) {V : Type*} [MedianAlgebra V]
    (x y z : WithLp p V) : (median x y z).ofLp = median x.ofLp y.ofLp z.ofLp := rfl

@[simp, grind =] lemma WithLp.toLp_median (p : ℝ≥0∞) {V : Type*} [MedianAlgebra V]
    (x y z : V) :
    median (WithLp.toLp p x) (WithLp.toLp p y) (WithLp.toLp p z) =
      WithLp.toLp p (median x y z) := rfl

@[simp, grind =] lemma PiLp.median_apply (p : ℝ≥0∞) {ι : Type*} {M : ι → Type*}
    [∀ i, MedianAlgebra (M i)] (x y z : PiLp p M) (i : ι) :
    median x y z i = median (x i) (y i) (z i) := rfl

end WithLpMedian

namespace MedianAlgebra

/-! ### Median metric spaces -/

section MedianMetricSpace

/-- A **median metric space** is a `MetricSpace` equipped with a compatible `MedianAlgebra`
structure such that `median x y z` lies on a metric geodesic between every pair among `x, y, z`:
`dist x y = dist x (median x y z) + dist (median x y z) y`. -/
class IsMedianMetricSpace (X : Type*) [MedianAlgebra X] [MetricSpace X] : Prop where
  /-- Additivity of the metric along `median x y z`. -/
  dist_eq_add_median :
    ∀ x y z : X, dist x y = dist x (median x y z) + dist (median x y z) y

/-- Definitional equality for `PaperLib.MedianAlgebra.IsMedianMetricSpace`. -/
lemma isMedianMetricSpace_def (X : Type*) [MedianAlgebra X] [MetricSpace X] :
    IsMedianMetricSpace X =
      (∀ x y z : X, dist x y = dist x (median x y z) + dist (median x y z) y) :=
  propext ⟨fun h ↦ h.dist_eq_add_median, fun h ↦ ⟨h⟩⟩

@[grind =] lemma isMedianMetricSpace_iff (X : Type*) [MedianAlgebra X] [MetricSpace X] :
    IsMedianMetricSpace X ↔
      ∀ x y z : X, dist x y = dist x (median x y z) + dist (median x y z) y :=
  ⟨fun h ↦ h.dist_eq_add_median, fun h ↦ ⟨h⟩⟩

section IsMedianMetricSpaceAPI

variable {X : Type*} [MedianAlgebra X] [MetricSpace X] [IsMedianMetricSpace X]

/-- Left-pair distance additivity through `median x y z`. -/
theorem dist_eq_add_median_left (x y z : X) :
    dist x y = dist x (median x y z) + dist (median x y z) y :=
  IsMedianMetricSpace.dist_eq_add_median x y z

/-- Right-pair distance additivity through `median x y z`. -/
theorem dist_eq_add_median_right (x y z : X) :
    dist y z = dist y (median x y z) + dist (median x y z) z := by
  rw [median_rotate]; exact IsMedianMetricSpace.dist_eq_add_median y z x

/-- Outer-pair distance additivity through `median x y z`. -/
theorem dist_eq_add_median_outer (x y z : X) :
    dist x z = dist x (median x y z) + dist (median x y z) z := by
  rw [median_comm_right]; exact IsMedianMetricSpace.dist_eq_add_median x z y

/-- In a median metric space, `u ∈ interval x y` iff `dist x y = dist x u + dist u y`. -/
theorem mem_interval_iff_dist_eq {x y u : X} :
    u ∈ interval x y ↔ dist x y = dist x u + dist u y := by
  constructor
  · intro hu; have h := dist_eq_add_median_left x y u; rwa [mem_interval_iff.mp hu] at h
  · intro heq
    have hxy := dist_eq_add_median_left x y u
    have hxu := dist_eq_add_median_outer x y u
    have huy := dist_eq_add_median_right x y u
    rw [mem_interval_iff]
    exact dist_eq_zero.mp (by
      linarith [dist_comm y u, dist_comm y (median x y u), dist_comm (median x y u) u])

/-- Uniqueness of the metric median: any point lying on the metric segments between all three pairs
of `{x, y, z}` equals `median x y z`. -/
theorem eq_median_of_isMetricMedian {x y z m : X}
    (hxy : dist x y = dist x m + dist m y)
    (hyz : dist y z = dist y m + dist m z)
    (hzx : dist z x = dist z m + dist m x) :
    m = median x y z := by
  have hm : m ∈ interval x y ∩ interval y z ∩ interval z x :=
    ⟨⟨mem_interval_iff_dist_eq.mpr hxy, mem_interval_iff_dist_eq.mpr hyz⟩,
      mem_interval_iff_dist_eq.mpr hzx⟩
  rwa [interval_inter_interval_inter_interval, Set.mem_singleton_iff] at hm

end IsMedianMetricSpaceAPI

end MedianMetricSpace

end MedianAlgebra

/-- Every median subalgebra of a median metric space inherits `IsMedianMetricSpace`. -/
instance Subtype.instIsMedianMetricSpace {X : Type*} [MedianAlgebra X] [MetricSpace X]
    [MedianAlgebra.IsMedianMetricSpace X] (S : Set X) [IsMedianSubalgebra S] :
    MedianAlgebra.IsMedianMetricSpace S :=
  ⟨fun x y z ↦ MedianAlgebra.dist_eq_add_median_left (x : X) (y : X) (z : X)⟩

namespace MedianAlgebra

section MedianMetricSpaceExamples

/-- `ℝ` with `DistribLattice.toMedianAlgebra` is a median metric space. -/
theorem real_isMedianMetricSpace :
    @IsMedianMetricSpace ℝ DistribLattice.toMedianAlgebra _ :=
  let _ := @DistribLattice.toMedianAlgebra ℝ _
  ⟨fun x y z ↦ by
    wlog hxy : x ≤ y generalizing x y with H
    · rw [dist_comm x y, dist_comm x (median x y z), dist_comm (median x y z) y, add_comm,
        median_comm_left]
      exact H y x (le_of_not_ge hxy)
    simp only [Real.dist_eq, DistribLattice.toMedianAlgebra_median]
    rcases le_total z x with hzx | hxz
    · simp only [inf_eq_left.mpr hxy, inf_eq_right.mpr (hzx.trans hxy), inf_eq_left.mpr hzx,
        sup_eq_left.mpr hzx]
      simp only [abs_of_nonpos (sub_nonpos.mpr hxy), abs_of_nonpos (sub_nonpos.mpr le_rfl)]; ring
    · rcases le_total z y with hzy | hyz
      · simp only [inf_eq_left.mpr hxy, inf_eq_right.mpr hzy, inf_eq_right.mpr hxz,
          sup_eq_right.mpr hxz, sup_eq_left.mpr hxz]
        simp only [abs_of_nonpos (sub_nonpos.mpr hxy), abs_of_nonpos (sub_nonpos.mpr hxz),
          abs_of_nonpos (sub_nonpos.mpr hzy)]; ring
      · simp only [inf_eq_left.mpr hxy, inf_eq_left.mpr hyz, inf_eq_right.mpr (hxy.trans hyz),
          sup_eq_right.mpr hxy, sup_eq_left.mpr hxy]
        simp only [abs_of_nonpos (sub_nonpos.mpr hxy), sub_self, abs_zero]; ring⟩

/-- `unitInterval` (`[0, 1]`) with `DistribLattice.toMedianAlgebra` is a median metric space. -/
theorem unitInterval_isMedianMetricSpace :
    @IsMedianMetricSpace unitInterval DistribLattice.toMedianAlgebra _ :=
  let _ := @DistribLattice.toMedianAlgebra unitInterval _
  ⟨fun x y z ↦ by
    have h := @IsMedianMetricSpace.dist_eq_add_median ℝ DistribLattice.toMedianAlgebra _
      real_isMedianMetricSpace (x : ℝ) (y : ℝ) (z : ℝ)
    have hinf (a b : unitInterval) : ((a ⊓ b : unitInterval) : ℝ) = (a : ℝ) ⊓ (b : ℝ) := by
      rcases le_total a b with h | h <;> simp [h]
    have hsup (a b : unitInterval) : ((a ⊔ b : unitInterval) : ℝ) = (a : ℝ) ⊔ (b : ℝ) := by
      rcases le_total a b with h | h <;> simp [h]
    simpa only [Subtype.dist_eq, DistribLattice.toMedianAlgebra_median, hinf, hsup] using h⟩

end MedianMetricSpaceExamples

end MedianAlgebra

/-- Any finite `l¹` product `PiLp 1 X` of median metric spaces is a median metric space. -/
instance PiLp.instIsMedianMetricSpaceOne {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MedianAlgebra (X i)] [∀ i, MetricSpace (X i)]
    [∀ i, MedianAlgebra.IsMedianMetricSpace (X i)] :
    MedianAlgebra.IsMedianMetricSpace (PiLp 1 X) where
  dist_eq_add_median x y z := by
    have hp : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
    simp only [PiLp.dist_eq_sum hp, ENNReal.toReal_one, Real.rpow_one, one_div, inv_one,
      PiLp.median_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ MedianAlgebra.dist_eq_add_median_left (x i) (y i) (z i)

namespace MedianAlgebra

section PiLpMedianMetricSpace

/-- `PiLp 1 (fun _ : Fin n ↦ ℝ)` with the coordinatewise `DistribLattice.toMedianAlgebra`
is a median metric space. -/
theorem piLp_one_real_isMedianMetricSpace (n : ℕ) :
    @IsMedianMetricSpace (PiLp 1 (fun _ : Fin n ↦ ℝ))
      (@DistribLattice.toMedianAlgebra _ (WithLp.equiv 1 (Fin n → ℝ)).distribLattice) _ :=
  let _ := @DistribLattice.toMedianAlgebra ℝ _
  let _ := real_isMedianMetricSpace
  @PiLp.instIsMedianMetricSpaceOne (Fin n) _ (fun _ ↦ ℝ) _ _ _

end PiLpMedianMetricSpace

/-! ### Exact wall-weight distance on finite median metric spaces & 1-Lipschitz median -/

section FiniteWallWeightAndLipschitz

/-- All walls of any median algebra form a separating family. -/
theorem isSeparatingWalls_univ (M : Type*) [MedianAlgebra M] :
    IsSeparatingWalls (Set.univ : Set (Wall M)) := by
  rw [isSeparatingWalls_iff_exists_halfSpace]
  intro x y hxy
  obtain ⟨h, hsep⟩ := nonempty_sepHalfSpaces_of_disjoint (isConvex_singleton x)
    (isConvex_singleton y) (Set.singleton_nonempty x) (Set.singleton_nonempty y)
    (Set.disjoint_singleton.mpr hxy)
  rw [mem_sepHalfSpaces_iff, separates_iff, Set.singleton_subset_iff,
    Set.singleton_subset_iff] at hsep
  exact ⟨h, Set.mem_univ _, hsep.1, hsep.2⟩

private lemma mem_interval_unique_halfSpace {M : Type*} [MedianAlgebra M] {x z : M}
    (hx : interval x z = {x, z}) (h : HalfSpace M) (hxh : x ∈ h) (hzh : z ∉ h) (u : M) :
    u ∈ h ↔ median x z u = x := by
  have hsub : median x z u = x ∨ median x z u = z := by
    have hm : median x z u ∈ ({x, z} : Set M) := hx ▸ median_mem_interval x z u
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
  constructor
  · intro hu
    have hmh : median x z u ∈ h :=
      h.isConvex hxh hu (by rw [median_comm_right x z u]; exact median_mem_interval x u z)
    exact hsub.elim id fun h2 ↦ absurd (h2 ▸ hmh) hzh
  · intro hm
    by_contra hu
    have hmc : median x z u ∈ (h : Set M)ᶜ :=
      h.compl_isConvex hzh hu (by rw [median_rotate x z u]; exact median_mem_interval z u x)
    exact (hm ▸ hmc) hxh

private lemma minimalInterval_compl_eq {M : Type*} [MedianAlgebra M] {h : HalfSpace M}
    {x z w : M} (hxz : interval x z = {x, z}) (hx : x ∈ h) (hz : z ∉ h) (hw : w ∉ h) :
    median x z w = z := by
  have hsub : median x z w = x ∨ median x z w = z := by
    have hm : median x z w ∈ ({x, z} : Set M) := hxz ▸ median_mem_interval x z w
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
  have hmc : median x z w ∈ (h : Set M)ᶜ :=
    h.compl_isConvex hz hw (by rw [median_rotate x z w]; exact median_mem_interval z w x)
  exact hsub.elim (fun e ↦ absurd hx (e ▸ hmc)) id

private lemma dist_eq_of_minimalInterval_same_wall {M : Type*} [MedianAlgebra M] [MetricSpace M]
    [IsMedianMetricSpace M] {h₁ h₂ : HalfSpace M} (hw : h₁.toWall = h₂.toWall)
    {x z x' z' : M} (hxz : interval x z = {x, z}) (hx'z' : interval x' z' = {x', z'})
    (hx : x ∈ h₁) (hz : z ∉ h₁) (hx' : x' ∈ h₂) (hz' : z' ∉ h₂) :
    dist x z = dist x' z' := by
  have same {h : HalfSpace M} {a b a' b' : M} (hab : interval a b = {a, b})
      (ha'b' : interval a' b' = {a', b'}) (ha : a ∈ h) (hb : b ∉ h) (ha' : a' ∈ h)
      (hb' : b' ∉ h) : dist a b = dist a' b' := by
    have h1 := (mem_interval_unique_halfSpace hab h ha hb a').mp ha'
    have h2 := minimalInterval_compl_eq hab ha hb hb'
    have h3 := (mem_interval_unique_halfSpace ha'b' h ha' hb' a).mp ha
    have h4 := minimalInterval_compl_eq ha'b' ha' hb' hb
    have dx1 : dist a' b = dist a' a + dist a b := mem_interval_iff_dist_eq.mp
      (mem_interval_iff.mpr (by rw [median_comm_outer a' b a]; exact h1))
    have dx2 : dist a' b = dist a' b' + dist b' b := mem_interval_iff_dist_eq.mp
      (mem_interval_iff.mpr (by rw [median_comm_right a' b b']; exact h4))
    have dx3 : dist a b' = dist a b + dist b b' := mem_interval_iff_dist_eq.mp
      (mem_interval_iff.mpr (by rw [median_comm_right a b' b]; exact h2))
    have dx4 : dist a b' = dist a a' + dist a' b' := mem_interval_iff_dist_eq.mp
      (mem_interval_iff.mpr (by rw [median_comm_outer a b' a']; exact h3))
    rw [dist_comm a' a] at dx1; rw [dist_comm b' b] at dx2; linarith
  rcases Wall.mk_eq_mk_iff.mp hw with rfl | hcomp
  · exact same hxz hx'z' hx hz hx' hz'
  · rw [hcomp, HalfSpace.mem_compl_iff] at hx hz
    rw [not_not] at hz
    rw [dist_comm x z]
    exact same ((interval_comm z x).trans (hxz.trans (Set.pair_comm x z)))
      hx'z' hz hx hx' hz'

private lemma exists_minimalInterval_sep {F : Type*} [MedianAlgebra F] [Finite F]
    (h : HalfSpace F) :
    ∃ a b : F, a ∈ h ∧ b ∉ h ∧ interval a b = {a, b} := by
  classical
  cases nonempty_fintype F
  let P : Finset (F × F) :=
    (Finset.univ.filter fun u : F ↦ u ∈ h) ×ˢ (Finset.univ.filter fun v : F ↦ v ∉ h)
  obtain ⟨a₀, ha₀⟩ := h.nonempty
  obtain ⟨b₀, hb₀⟩ := h.compl_nonempty
  have hPne : P.Nonempty := ⟨(a₀, b₀), Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀⟩⟩⟩
  let size (q : F × F) : ℕ := (Finset.univ.filter fun u : F ↦ u ∈ interval q.1 q.2).card
  obtain ⟨⟨a, b⟩, habP, hmin⟩ := P.exists_min_image size hPne
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp habP
  have hah : a ∈ h := (Finset.mem_filter.mp ha).2
  have hbh : b ∉ h := (Finset.mem_filter.mp hb).2
  refine ⟨a, b, hah, hbh, ?_⟩
  ext c; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hc; by_contra hne; push Not at hne
    have hsub_card {u v : F} (huvP : (u, v) ∈ P) (hsub : interval u v ⊆ interval a b)
        (hnot : ∃ w ∈ interval a b, w ∉ interval u v) : False := by
      have hssub : (Finset.univ.filter fun t : F ↦ t ∈ interval u v) ⊂
          Finset.univ.filter fun t : F ↦ t ∈ interval a b := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun t ht ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact hsub ht
        · obtain ⟨w, hwab, hwuv⟩ := hnot
          have hw1 : w ∈ Finset.univ.filter fun t : F ↦ t ∈ interval a b :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwab⟩
          rw [← heq, Finset.mem_filter] at hw1; exact hwuv hw1.2
      have hlt := Finset.card_lt_card hssub; have hle := hmin (u, v) huvP
      change size (a, b) ≤ size (u, v) at hle; change size (u, v) < size (a, b) at hlt; omega
    by_cases hch : c ∈ h
    · refine hsub_card (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbh⟩⟩) ?_
        ⟨a, left_mem_interval a b, fun ha_cb ↦ ?_⟩
      · rw [interval_comm c b, interval_comm a b]
        exact interval_subset_of_mem (interval_comm a b ▸ hc)
      · have hac : a ∈ interval a c ∩ interval c b := ⟨left_mem_interval a c, ha_cb⟩
        rw [mem_interval_iff_inter_eq.mp hc, Set.mem_singleton_iff] at hac; exact hne.1 hac.symm
    · refine hsub_card (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hah⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩⟩) (interval_subset_of_mem hc)
        ⟨b, right_mem_interval a b, fun hb_ac ↦ ?_⟩
      · have hbc : b ∈ interval a c ∩ interval c b := ⟨hb_ac, right_mem_interval c b⟩
        rw [mem_interval_iff_inter_eq.mp hc, Set.mem_singleton_iff] at hbc; exact hne.2 hbc.symm
  · rintro (rfl | rfl)
    · exact left_mem_interval _ b
    · exact right_mem_interval a _

private noncomputable def wallWeight {F : Type*} [MedianAlgebra F] [MetricSpace F] [Finite F]
    (w : Wall F) : ℝ :=
  let spec := exists_minimalInterval_sep w.exists_rep.choose
  dist spec.choose spec.choose_spec.choose

private lemma wallWeight_nonneg {F : Type*} [MedianAlgebra F] [MetricSpace F] [Finite F]
    (w : Wall F) : 0 ≤ wallWeight w := dist_nonneg

private lemma wallWeight_eq_dist_of_minimalInterval {F : Type*} [MedianAlgebra F] [MetricSpace F]
    [IsMedianMetricSpace F] [Finite F] {w : Wall F} {h : HalfSpace F} (hw : h.toWall = w)
    {x z : F} (hxz : interval x z = {x, z}) (hx : x ∈ h) (hz : z ∉ h) :
    wallWeight w = dist x z := by
  let h₀ := w.exists_rep.choose
  let spec := exists_minimalInterval_sep h₀
  have hab := spec.choose_spec.choose_spec
  exact dist_eq_of_minimalInterval_same_wall (w.exists_rep.choose_spec.trans hw.symm)
    hab.2.2 hxz hab.1 hab.2.1 hx hz

private lemma finite_wall_of_finite {F : Type*} [MedianAlgebra F] [Finite F] :
    Finite (Wall F) :=
  have : Finite (HalfSpace F) := Finite.of_injective _ SetLike.coe_injective
  Quotient.finite (halfSpaceComplSetoid F)

private lemma dist_eq_sum_sepWalls {F : Type*} [MedianAlgebra F] [MetricSpace F]
    [IsMedianMetricSpace F] [Finite F]
    (σ : ↥(Set.univ : Set (Wall F)) → HalfSpace F) (hσ : ∀ w, (σ w).toWall = w.1) :
    let _ : Fintype (Wall F) := have := finite_wall_of_finite (F := F); Fintype.ofFinite (Wall F)
    ∀ x y : F, dist x y = ∑ w ∈ (Finset.univ.filter fun w : Wall F ↦
      wallEvalHom σ hσ x ⟨w, Set.mem_univ w⟩ ≠ wallEvalHom σ hσ y ⟨w, Set.mem_univ w⟩),
        wallWeight w := by
  classical
  cases nonempty_fintype F
  have := finite_wall_of_finite (F := F)
  let _ : Fintype (Wall F) := Fintype.ofFinite (Wall F)
  let ι := wallEvalHom σ hσ
  have hι_inj : Function.Injective ι := isSeparatingWalls_univ F σ hσ
  let sep (x y : F) : Finset (Wall F) :=
    Finset.univ.filter fun w : Wall F ↦ ι x ⟨w, Set.mem_univ w⟩ ≠ ι y ⟨w, Set.mem_univ w⟩
  let ivSize (x y : F) : ℕ := (Finset.univ.filter fun u : F ↦ u ∈ interval x y).card
  suffices hmain : ∀ n : ℕ, ∀ x y : F, ivSize x y = n →
      dist x y = ∑ w ∈ sep x y, wallWeight w from fun x y ↦ hmain (ivSize x y) x y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hn
    by_cases hxy : x = y
    · subst hxy; have hsep0 : sep x x = ∅ := by ext w; simp [sep]
      rw [dist_self, hsep0, Finset.sum_empty]
    · by_cases hmin : interval x y = {x, y}
      · have hne_sep : (sep x y).Nonempty := by
          by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; apply hxy
          refine hι_inj (funext fun w ↦ by_contra fun hnw ↦ ?_)
          have hw : w.1 ∈ sep x y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnw⟩
          rw [hem] at hw; exact Finset.notMem_empty _ hw
        obtain ⟨w₀, hw₀⟩ := hne_sep
        have hgetH (u : Wall F) (hu : ι x ⟨u, Set.mem_univ u⟩ ≠ ι y ⟨u, Set.mem_univ u⟩) :
            ∃ h : HalfSpace F, h.toWall = u ∧ x ∈ h ∧ y ∉ h := by
          by_cases hxσ : x ∈ σ ⟨u, Set.mem_univ u⟩
          · refine ⟨σ ⟨u, Set.mem_univ u⟩, hσ ⟨u, Set.mem_univ u⟩, hxσ, fun hyσ ↦ hu ?_⟩
            simp only [ι, wallEvalHom_apply,
              ((σ ⟨u, Set.mem_univ u⟩).toMedianHom_eq_true_iff x).mpr hxσ,
              ((σ ⟨u, Set.mem_univ u⟩).toMedianHom_eq_true_iff y).mpr hyσ]
          · refine ⟨(σ ⟨u, Set.mem_univ u⟩).compl, by simp [hσ ⟨u, Set.mem_univ u⟩], hxσ, ?_⟩
            simp only [HalfSpace.mem_compl_iff, not_not]
            by_contra hyσ
            exact hu (by simp only [ι, wallEvalHom_apply,
              ((σ ⟨u, Set.mem_univ u⟩).toMedianHom_eq_false_iff x).mpr hxσ,
              ((σ ⟨u, Set.mem_univ u⟩).toMedianHom_eq_false_iff y).mpr hyσ])
        have hsep_sing : sep x y = {w₀} := by
          ext w; simp only [Finset.mem_singleton]
          refine ⟨fun hw ↦ ?_, fun heq ↦ heq ▸ hw₀⟩
          obtain ⟨h1, h1w, h1x, h1y⟩ := hgetH w (Finset.mem_filter.mp hw).2
          obtain ⟨h0, h0w, h0x, h0y⟩ := hgetH w₀ (Finset.mem_filter.mp hw₀).2
          have heqH : h1 = h0 := by
            ext t; rw [mem_interval_unique_halfSpace hmin h1 h1x h1y,
              mem_interval_unique_halfSpace hmin h0 h0x h0y]
          exact h1w.symm.trans ((congrArg HalfSpace.toWall heqH).trans h0w)
        obtain ⟨h₀, h₀w, h₀x, h₀y⟩ := hgetH w₀ (Finset.mem_filter.mp hw₀).2
        rw [hsep_sing, Finset.sum_singleton]
        exact (wallWeight_eq_dist_of_minimalInterval h₀w hmin h₀x h₀y).symm
      · have hex : ∃ z ∈ interval x y, z ≠ x ∧ z ≠ y := by
          by_contra hno; push Not at hno; apply hmin; ext z
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          refine ⟨fun hz ↦ by_cases (fun hzx : z = x ↦ Or.inl hzx)
            (fun hzx ↦ Or.inr (hno z hz hzx)), ?_⟩
          rintro (rfl | rfl); exacts [left_mem_interval _ y, right_mem_interval x _]
        obtain ⟨z, hz, hzx, hzy⟩ := hex
        have hlt_sub {u v : F} (hsub : interval u v ⊆ interval x y)
            (hnot : ∃ t ∈ interval x y, t ∉ interval u v) : ivSize u v < n := by
          rw [← hn]; refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun t ht ↦ ?_, fun heq ↦ ?_⟩)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact hsub ht
          · obtain ⟨t, htxy, htuv⟩ := hnot
            have ht1 : t ∈ Finset.univ.filter fun q : F ↦ q ∈ interval x y :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, htxy⟩
            rw [← heq, Finset.mem_filter] at ht1; exact htuv ht1.2
        have hlt_xz : ivSize x z < n := hlt_sub (interval_subset_of_mem hz)
          ⟨y, right_mem_interval x y, fun hy_xz ↦ hzy <| by
            have hy_int : y ∈ interval x z ∩ interval z y := ⟨hy_xz, right_mem_interval z y⟩
            rw [mem_interval_iff_inter_eq.mp hz, Set.mem_singleton_iff] at hy_int
            exact hy_int.symm⟩
        have hlt_zy : ivSize z y < n := hlt_sub (fun t ht ↦ interval_comm y x ▸
            interval_subset_of_mem (interval_comm x y ▸ hz) (interval_comm z y ▸ ht))
          ⟨x, left_mem_interval x y, fun hx_zy ↦ hzx <| by
            have hx_int : x ∈ interval x z ∩ interval z y := ⟨left_mem_interval x z, hx_zy⟩
            rw [mem_interval_iff_inter_eq.mp hz, Set.mem_singleton_iff] at hx_int
            exact hx_int.symm⟩
        have hbool (w : Wall F) :
            (ι x ⟨w, Set.mem_univ w⟩ ≠ ι y ⟨w, Set.mem_univ w⟩ ↔
              ι x ⟨w, Set.mem_univ w⟩ ≠ ι z ⟨w, Set.mem_univ w⟩ ∨
              ι z ⟨w, Set.mem_univ w⟩ ≠ ι y ⟨w, Set.mem_univ w⟩) ∧
            ¬ (ι x ⟨w, Set.mem_univ w⟩ ≠ ι z ⟨w, Set.mem_univ w⟩ ∧
              ι z ⟨w, Set.mem_univ w⟩ ≠ ι y ⟨w, Set.mem_univ w⟩) := by
          have hmed := congrFun (ι.mapsTo_interval x y hz) ⟨w, Set.mem_univ w⟩
          rw [Pi.median_apply] at hmed
          cases hxw : ι x ⟨w, Set.mem_univ w⟩ <;> cases hyw : ι y ⟨w, Set.mem_univ w⟩ <;>
            cases hzw : ι z ⟨w, Set.mem_univ w⟩ <;> simp_all
        have hsep_eq : sep x y = sep x z ∪ sep z y := by
          ext w; simp only [sep, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          exact (hbool w).1
        have hsep_disj : Disjoint (sep x z) (sep z y) :=
          Finset.disjoint_left.mpr fun w h1 h2 ↦ (hbool w).2
            ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
        rw [mem_interval_iff_dist_eq.mp hz, ih _ hlt_xz x z rfl, ih _ hlt_zy z y rfl,
          hsep_eq, Finset.sum_union hsep_disj]

private lemma dist_median_le_sum_finite {F : Type*} [MedianAlgebra F] [MetricSpace F]
    [IsMedianMetricSpace F] [Finite F] (x₁ y₁ z₁ x₂ y₂ z₂ : F) :
    dist (median x₁ y₁ z₁) (median x₂ y₂ z₂) ≤ dist x₁ x₂ + dist y₁ y₂ + dist z₁ z₂ := by
  classical
  cases nonempty_fintype F
  have := finite_wall_of_finite (F := F)
  let _ : Fintype (Wall F) := Fintype.ofFinite (Wall F)
  let σ : ↥(Set.univ : Set (Wall F)) → HalfSpace F := fun w ↦ w.1.exists_rep.choose
  have hσ : ∀ w : ↥(Set.univ : Set (Wall F)), (σ w).toWall = w.1 :=
    fun w ↦ w.1.exists_rep.choose_spec
  let ι := wallEvalHom σ hσ
  let sep (x y : F) : Finset (Wall F) :=
    Finset.univ.filter fun w : Wall F ↦ ι x ⟨w, Set.mem_univ w⟩ ≠ ι y ⟨w, Set.mem_univ w⟩
  have hdist := dist_eq_sum_sepWalls σ hσ
  dsimp only at hdist
  change ∀ x y : F, dist x y = ∑ w ∈ sep x y, wallWeight w at hdist
  have hsub : sep (median x₁ y₁ z₁) (median x₂ y₂ z₂) ⊆
      sep x₁ x₂ ∪ sep y₁ y₂ ∪ sep z₁ z₂ := by
    intro w hw
    simp only [sep, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hw ⊢
    by_contra hnot; push Not at hnot; apply hw
    simp only [ι, wallEvalHom_apply] at hnot ⊢
    rw [MedianHom.map_median, MedianHom.map_median, hnot.1.1, hnot.1.2, hnot.2]
  rw [hdist (median x₁ y₁ z₁) (median x₂ y₂ z₂), hdist x₁ x₂, hdist y₁ y₂, hdist z₁ z₂]
  have hunion (A B : Finset (Wall F)) :
      ∑ w ∈ A ∪ B, wallWeight w ≤ (∑ w ∈ A, wallWeight w) + ∑ w ∈ B, wallWeight w := by
    linarith [Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := wallWeight),
      Finset.sum_nonneg (s := A ∩ B) fun w _ ↦ wallWeight_nonneg w]
  calc ∑ w ∈ sep (median x₁ y₁ z₁) (median x₂ y₂ z₂), wallWeight w
      ≤ ∑ w ∈ sep x₁ x₂ ∪ sep y₁ y₂ ∪ sep z₁ z₂, wallWeight w :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ ↦ wallWeight_nonneg w
    _ ≤ (∑ w ∈ sep x₁ x₂ ∪ sep y₁ y₂, wallWeight w) + ∑ w ∈ sep z₁ z₂, wallWeight w :=
        hunion _ _
    _ ≤ (∑ w ∈ sep x₁ x₂, wallWeight w) + (∑ w ∈ sep y₁ y₂, wallWeight w) +
          ∑ w ∈ sep z₁ z₂, wallWeight w := by
        gcongr; exact hunion _ _

/-- In every median metric space, `median` satisfies the `l¹` 1-Lipschitz inequality:
`dist (median x₁ y₁ z₁) (median x₂ y₂ z₂) ≤ dist x₁ x₂ + dist y₁ y₂ + dist z₁ z₂`. -/
theorem dist_median_le_sum {X : Type*} [MedianAlgebra X] [MetricSpace X] [IsMedianMetricSpace X]
    (x₁ y₁ z₁ x₂ y₂ z₂ : X) :
    dist (median x₁ y₁ z₁) (median x₂ y₂ z₂) ≤ dist x₁ x₂ + dist y₁ y₂ + dist z₁ z₂ := by
  let S : Set X := {x₁, y₁, z₁, x₂, y₂, z₂}
  have hSfin : S.Finite := Set.Finite.insert x₁ (Set.Finite.insert y₁ (Set.Finite.insert z₁
    (Set.Finite.insert x₂ (Set.Finite.insert y₂ (Set.finite_singleton z₂)))))
  let F : Set X := medianClosure S
  let _ : IsMedianSubalgebra F := isMedianSubalgebra_medianClosure S
  have hFfin : Finite F := (finite_medianClosure hSfin).to_subtype
  exact dist_median_le_sum_finite
    (⟨x₁, subset_medianClosure S (by simp [S])⟩ : F)
    ⟨y₁, subset_medianClosure S (by simp [S])⟩
    ⟨z₁, subset_medianClosure S (by simp [S])⟩
    ⟨x₂, subset_medianClosure S (by simp [S])⟩
    ⟨y₂, subset_medianClosure S (by simp [S])⟩
    ⟨z₂, subset_medianClosure S (by simp [S])⟩

section MedianContinuity

variable {X : Type*} [MedianAlgebra X] [MetricSpace X] [IsMedianMetricSpace X]

/-- Fixing two arguments, `z ↦ median x y z` is 1-Lipschitz. -/
theorem lipschitzWith_median_right (x y : X) :
    LipschitzWith 1 (fun z : X ↦ median x y z) :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    simpa [dist_self] using dist_median_le_sum x y z₁ x y z₂

/-- Fixing two arguments, `x ↦ median x y z` is 1-Lipschitz. -/
theorem lipschitzWith_median_left (y z : X) :
    LipschitzWith 1 (fun x : X ↦ median x y z) :=
  LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    simpa [dist_self] using dist_median_le_sum x₁ y z x₂ y z

/-- Fixing two arguments, `y ↦ median x y z` is 1-Lipschitz. -/
theorem lipschitzWith_median_mid (x z : X) :
    LipschitzWith 1 (fun y : X ↦ median x y z) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    simpa [dist_self] using dist_median_le_sum x y₁ z x y₂ z

/-- The ternary median map on a median metric space is 3-Lipschitz on `X × X × X`. -/
theorem lipschitzWith_median :
    LipschitzWith 3 (fun p : X × X × X ↦ median p.1 p.2.1 p.2.2) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    have h1 : dist p.1 q.1 ≤ dist p q := le_max_left _ _
    have h2 : dist p.2.1 q.2.1 ≤ dist p q := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : dist p.2.2 q.2.2 ≤ dist p q := le_trans (le_max_right _ _) (le_max_right _ _)
    calc dist (median p.1 p.2.1 p.2.2) (median q.1 q.2.1 q.2.2)
        ≤ dist p.1 q.1 + dist p.2.1 q.2.1 + dist p.2.2 q.2.2 :=
          dist_median_le_sum p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2
      _ ≤ (3 : ℝ≥0) * dist p q := by norm_num; linarith

/-- The ternary median operation on any median metric space is uniformly continuous. -/
theorem uniformContinuous_median :
    UniformContinuous (fun p : X × X × X ↦ median p.1 p.2.1 p.2.2) :=
  lipschitzWith_median.uniformContinuous

/-- Every median metric space carries a continuous median operation. Registered as a theorem rather
than a global instance to avoid diamonds on `ℝ` and `Bool`. -/
theorem continuousMedian_of_isMedianMetricSpace : ContinuousMedian X :=
  ⟨uniformContinuous_median.continuous⟩

end MedianContinuity

end FiniteWallWeightAndLipschitz

/-! ### Bowditch pseudometric `σ` -/

section BowditchPseudometric

/-- The **Bowditch pseudometric** `bowditchDist X x y` on a metric median algebra, defined as the
supremum of `|f x - f y|` over all 1-Lipschitz median homomorphisms `f : MedianHom X ℝ`. -/
@[expose] noncomputable def bowditchDist (X : Type*) [MedianAlgebra X] [MetricSpace X] (x y : X) :
    ℝ :=
  let _ := @DistribLattice.toMedianAlgebra ℝ _
  sSup { r : ℝ | ∃ f : MedianHom X ℝ, @LipschitzWith X ℝ _ _ (1 : ℝ≥0) f ∧ r = |f x - f y| }

/-- Definitional formula for `MedianAlgebra.bowditchDist`. -/
lemma bowditchDist_def (X : Type*) [MedianAlgebra X] [MetricSpace X] (x y : X) :
    bowditchDist X x y =
      let _ := @DistribLattice.toMedianAlgebra ℝ _
      sSup { r : ℝ | ∃ f : MedianHom X ℝ, @LipschitzWith X ℝ _ _ (1 : ℝ≥0) f ∧ r = |f x - f y| } :=
  rfl

section BowditchAPI

variable {X : Type*} [MedianAlgebra X] [MetricSpace X]

private lemma zero_mem_bowditchSet (x y : X) :
    let _ := @DistribLattice.toMedianAlgebra ℝ _
    (0 : ℝ) ∈
      { r : ℝ | ∃ f : MedianHom X ℝ, @LipschitzWith X ℝ _ _ (1 : ℝ≥0) f ∧ r = |f x - f y| } := by
  let _ := @DistribLattice.toMedianAlgebra ℝ _
  exact ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ by rw [DistribLattice.toMedianAlgebra_median]; simp⟩,
    (LipschitzWith.const 0).weaken (by norm_num), by simp⟩

private lemma bddAbove_bowditchSet (x y : X) :
    let _ := @DistribLattice.toMedianAlgebra ℝ _
    BddAbove
      { r : ℝ | ∃ f : MedianHom X ℝ, @LipschitzWith X ℝ _ _ (1 : ℝ≥0) f ∧ r = |f x - f y| } :=
  ⟨dist x y, fun _ ⟨_, hf, heq⟩ ↦ heq ▸ by simpa [Real.dist_eq] using hf.dist_le_mul x y⟩

/-- Any 1-Lipschitz median homomorphism `f : MedianHom X ℝ` satisfies
`|f x - f y| ≤ bowditchDist X x y`. -/
theorem abs_sub_le_bowditchDist
    (f : @MedianHom X ℝ _ (@DistribLattice.toMedianAlgebra ℝ _))
    (hf : @LipschitzWith X ℝ _ _ (1 : ℝ≥0) f) (x y : X) :
    |f x - f y| ≤ bowditchDist X x y :=
  le_csSup (bddAbove_bowditchSet x y) ⟨f, hf, rfl⟩

/-- Nonnegativity of `bowditchDist`. -/
theorem bowditchDist_nonneg (x y : X) : 0 ≤ bowditchDist X x y :=
  le_csSup (bddAbove_bowditchSet x y) (zero_mem_bowditchSet x y)

/-- `bowditchDist` is bounded above by the ambient metric `dist`. -/
theorem bowditchDist_le_dist (x y : X) : bowditchDist X x y ≤ dist x y :=
  csSup_le ⟨0, zero_mem_bowditchSet x y⟩ fun _ ⟨_, hf, heq⟩ ↦
    heq ▸ by simpa [Real.dist_eq] using hf.dist_le_mul x y

/-- `bowditchDist X x x = 0`. -/
@[simp] theorem bowditchDist_self (x : X) : bowditchDist X x x = 0 :=
  le_antisymm ((bowditchDist_le_dist x x).trans (by rw [dist_self])) (bowditchDist_nonneg x x)

/-- Symmetry of `bowditchDist`. -/
theorem bowditchDist_comm (x y : X) : bowditchDist X x y = bowditchDist X y x := by
  simp only [bowditchDist_def]; congr 1; ext r; simp only [Set.mem_ofPred_eq, abs_sub_comm]

/-- Triangle inequality for `bowditchDist`. -/
theorem bowditchDist_triangle (x y z : X) :
    bowditchDist X x z ≤ bowditchDist X x y + bowditchDist X y z := by
  refine csSup_le ⟨0, zero_mem_bowditchSet x z⟩ fun _ ⟨f, hf, heq⟩ ↦ heq ▸ ?_
  calc |f x - f z| ≤ |f x - f y| + |f y - f z| := abs_sub_le _ _ _
    _ ≤ bowditchDist X x y + bowditchDist X y z :=
      add_le_add (abs_sub_le_bowditchDist f hf x y) (abs_sub_le_bowditchDist f hf y z)

variable (X) in
/-- Open `bowditchDist`-ball of radius `r` centered at `x`. -/
@[expose] def bowditchBall (x : X) (r : ℝ) : Set X := { y : X | bowditchDist X x y < r }

/-- Definitional equality for `MedianAlgebra.bowditchBall`. -/
lemma bowditchBall_def (x : X) (r : ℝ) :
    bowditchBall X x r = { y : X | bowditchDist X x y < r } := rfl

@[simp, grind =] lemma mem_bowditchBall_iff {x y : X} {r : ℝ} :
    y ∈ bowditchBall X x r ↔ bowditchDist X x y < r := Iff.rfl

/-- Every `bowditchBall` is open in the ambient metric topology. -/
theorem isOpen_bowditchBall (x : X) (r : ℝ) : IsOpen (bowditchBall X x r) := by
  rw [Metric.isOpen_iff]
  intro y hy
  refine ⟨r - bowditchDist X x y, sub_pos.mpr hy, fun z hz ↦ ?_⟩
  rw [Metric.mem_ball, dist_comm] at hz
  calc bowditchDist X x z ≤ bowditchDist X x y + bowditchDist X y z :=
        bowditchDist_triangle x y z
    _ ≤ bowditchDist X x y + dist y z := by gcongr; exact bowditchDist_le_dist y z
    _ < bowditchDist X x y + (r - bowditchDist X x y) := add_lt_add_right hz _
    _ = r := by ring

/-- Every `bowditchBall` is median-convex. -/
theorem isConvex_bowditchBall (x : X) (r : ℝ) : IsConvex (bowditchBall X x r) := by
  let _ := @DistribLattice.toMedianAlgebra ℝ _
  intro y hy z hz u hu
  rw [mem_bowditchBall_iff] at hy hz ⊢
  let M : ℝ := max (bowditchDist X x y) (bowditchDist X x z)
  refine lt_of_le_of_lt ?_ (max_lt hy hz)
  refine csSup_le ⟨0, zero_mem_bowditchSet x u⟩ fun _ ⟨f, hf, heq⟩ ↦ heq ▸ ?_
  have hfu : f u ∈ @interval ℝ DistribLattice.toMedianAlgebra (f y) (f z) :=
    f.mapsTo_interval y z hu
  rw [@DistribLattice.interval_eq_Icc ℝ _ (f y) (f z), Set.mem_Icc] at hfu
  have hy_bd : |f x - f y| ≤ M := (abs_sub_le_bowditchDist f hf x y).trans (le_max_left _ _)
  have hz_bd : |f x - f z| ≤ M := (abs_sub_le_bowditchDist f hf x z).trans (le_max_right _ _)
  rw [abs_le] at hy_bd hz_bd ⊢
  rcases min_choice (f y) (f z) with hmin | hmin <;>
    rcases max_choice (f y) (f z) with hmax | hmax <;>
    rw [hmin, hmax] at hfu <;> constructor <;> linarith

end BowditchAPI

end BowditchPseudometric

/-! ### Finite-rank Dilworth `l¹` isometry and local open-convexity -/

section FiniteRankEmbeddingAndLocalConvexity

@[instance_reducible]
private def subalgebraDistribLattice {X : Type*} [MedianAlgebra X] {a b : X}
    {F : Set X} [IsMedianSubalgebra F] (haF : a ∈ F) (hbF : b ∈ F) (hFsub : F ⊆ interval a b) :
    DistribLattice F :=
  let _ := intervalDistribLattice a b
  let ι : F → interval a b := fun u ↦ ⟨u.1, hFsub u.2⟩
  let _ : LE F := ⟨fun u v ↦ median u.1 v.1 a = u.1⟩
  let _ : LT F := ⟨fun u v ↦ median u.1 v.1 a = u.1 ∧ ¬ median v.1 u.1 a = v.1⟩
  let _ : Min F := ⟨fun u v ↦ ⟨median u.1 v.1 a, IsMedianSubalgebra.median_mem u.2 v.2 haF⟩⟩
  let _ : Max F := ⟨fun u v ↦ ⟨median u.1 v.1 b, IsMedianSubalgebra.median_mem u.2 v.2 hbF⟩⟩
  Function.Injective.distribLattice ι
    (fun _ _ h ↦ Subtype.ext (congrArg (fun t : interval a b ↦ t.1) h))
    (fun {u v} ↦ intervalDistribLattice_le_iff a b (ι u) (ι v))
    (fun {u v} ↦ lt_iff_le_not_ge.trans (and_congr (intervalDistribLattice_le_iff a b (ι u) (ι v))
      (not_congr (intervalDistribLattice_le_iff a b (ι v) (ι u)))))
    (fun u v ↦ Subtype.ext (intervalDistribLattice_sup_coe a b (ι u) (ι v)).symm)
    (fun u v ↦ Subtype.ext (intervalDistribLattice_inf_coe a b (ι u) (ι v)).symm)

private lemma subalgebraDistribLattice_toMedianAlgebra_eq {X : Type*} [MedianAlgebra X]
    {a b : X} {F : Set X} [IsMedianSubalgebra F] (haF : a ∈ F) (hbF : b ∈ F)
    (hFsub : F ⊆ interval a b) :
    @DistribLattice.toMedianAlgebra F (subalgebraDistribLattice haF hbF hFsub) =
      Subtype.instMedianAlgebra F := by
  let _ := subalgebraDistribLattice haF hbF hFsub
  let _ := intervalDistribLattice a b
  let ι : F → interval a b := fun u ↦ ⟨u.1, hFsub u.2⟩
  ext u v w
  have heq := congrArg (fun I : MedianAlgebra (interval a b) ↦ @median _ I (ι u) (ι v) (ι w))
    (intervalDistribLattice_toMedianAlgebra_eq a b)
  rw [DistribLattice.toMedianAlgebra_median] at heq
  exact congrArg (fun t : interval a b ↦ t.1) heq

@[instance_reducible]
private def subalgebraBoundedOrder {X : Type*} [MedianAlgebra X] {a b : X}
    {F : Set X} [IsMedianSubalgebra F] (haF : a ∈ F) (hbF : b ∈ F) (hFsub : F ⊆ interval a b) :
    @BoundedOrder F (subalgebraDistribLattice haF hbF hFsub).toLE :=
  let _ := subalgebraDistribLattice haF hbF hFsub
  { top := ⟨b, hbF⟩
    le_top := fun u ↦ (median_comm_outer u.1 b a).trans (mem_interval_iff.mp (hFsub u.2))
    bot := ⟨a, haF⟩
    bot_le := fun u ↦ median_self_mid a u.1 }

private lemma exists_least_joinPrime_of_halfSpace {F : Type*} [DistribLattice F] [BoundedOrder F]
    [Finite F] (h : @HalfSpace F DistribLattice.toMedianAlgebra) (htop : ⊤ ∈ h) :
    ∃ p : F, p ∈ h ∧ (∀ u : F, u ∈ h ↔ p ≤ u) ∧
      (∀ u v : F, p ≤ u ⊔ v → p ≤ u ∨ p ≤ v) := by
  classical
  cases nonempty_fintype F
  let _ := @DistribLattice.toMedianAlgebra F _
  have hup {u v : F} (hu : u ∈ h) (huv : u ≤ v) : v ∈ h :=
    h.isConvex hu htop (by
      rw [DistribLattice.interval_eq_Icc, Set.mem_Icc, inf_eq_left.mpr le_top,
        sup_eq_right.mpr le_top]
      exact ⟨huv, le_top⟩)
  have hinf {u v : F} (hu : u ∈ h) (hv : v ∈ h) : u ⊓ v ∈ h :=
    h.isConvex hu hv
      (by rw [DistribLattice.interval_eq_Icc, Set.mem_Icc]; exact ⟨le_rfl, inf_le_sup⟩)
  have hsupc {u v : F} (hu : u ∉ h) (hv : v ∉ h) : u ⊔ v ∉ h :=
    h.compl_isConvex hu hv
      (by rw [DistribLattice.interval_eq_Icc, Set.mem_Icc]; exact ⟨inf_le_sup, le_rfl⟩)
  let S : Finset F := Finset.univ.filter fun u : F ↦ u ∈ h
  have hSne : S.Nonempty := ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htop⟩⟩
  let p : F := S.inf' hSne id
  have hp_mem : p ∈ h := Finset.inf'_induction hSne id (fun _ ha _ hb ↦ hinf ha hb)
    fun u hu ↦ (Finset.mem_filter.mp hu).2
  have hp_iff (u : F) : u ∈ h ↔ p ≤ u :=
    ⟨fun hu ↦ Finset.inf'_le id (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩),
      fun hpu ↦ hup hp_mem hpu⟩
  refine ⟨p, hp_mem, hp_iff, fun u v huv ↦ ?_⟩
  by_contra hnot; push Not at hnot
  exact hsupc ((hp_iff u).not.mpr hnot.1) ((hp_iff v).not.mpr hnot.2) ((hp_iff _).mpr huv)

private lemma joinPrime_le_finset_sup_iff {F : Type*} [DistribLattice F] [OrderBot F]
    {p : F} (hbot : p ≠ ⊥) (hp : ∀ u v : F, p ≤ u ⊔ v → p ≤ u ∨ p ≤ v)
    {α : Type*} (s : Finset α) (f : α → F) :
    p ≤ s.sup f ↔ ∃ i ∈ s, p ≤ f i := by
  classical
  constructor
  · induction s using Finset.induction_on with
    | empty => intro hle; rw [Finset.sup_empty] at hle; exact absurd (le_antisymm hle bot_le) hbot
    | insert a s ha ih =>
      intro hle; rw [Finset.sup_insert] at hle
      rcases hp _ _ hle with hpa | hps
      · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
      · obtain ⟨i, his, hpi⟩ := ih hps; exact ⟨i, Finset.mem_insert_of_mem his, hpi⟩
  · rintro ⟨i, his, hpi⟩; exact hpi.trans (Finset.le_sup his)

private lemma antichain_halfSpace_card_le_rank {X : Type*} [MedianAlgebra X] {r : ℕ}
    (hr : HasFiniteMedianRank X r) {a b : X} {F : Set X} [IsMedianSubalgebra F]
    (haF : a ∈ F) (hbF : b ∈ F) (hFsub : F ⊆ interval a b) (hFfin : F.Finite)
    (A : Finset (Finset F))
    (hA_hs : ∀ s ∈ A, @IsHalfSpace F (Subtype.instMedianAlgebra F) (s : Set F) ∧
      ⟨b, hbF⟩ ∈ s ∧ ⟨a, haF⟩ ∉ s)
    (hA_anti : IsAntichain (· ⊆ ·) (A : Set (Finset F))) :
    A.card ≤ r := by
  classical
  have hFty : Finite F := hFfin.to_subtype
  cases nonempty_fintype F
  let _ := subalgebraDistribLattice haF hbF hFsub
  let _ := subalgebraBoundedOrder haF hbF hFsub
  have heqM := subalgebraDistribLattice_toMedianAlgebra_eq haF hbF hFsub
  have hex_p (s : A) : ∃ p : F, p ∈ s.1 ∧ (∀ u : F, u ∈ s.1 ↔ p ≤ u) ∧
      (∀ u v : F, p ≤ u ⊔ v → p ≤ u ∨ p ≤ v) := by
    obtain ⟨hhs, htop, _⟩ := hA_hs s.1 s.2
    have hhs' : @IsHalfSpace F DistribLattice.toMedianAlgebra (s.1 : Set F) := by
      rw [heqM]; exact hhs
    exact exists_least_joinPrime_of_halfSpace
      (@HalfSpace.mk F DistribLattice.toMedianAlgebra (s.1 : Set F) hhs') htop
  let p : A → F := fun s ↦ (hex_p s).choose
  have hp_mem (s : A) : p s ∈ s.1 := (hex_p s).choose_spec.1
  have hp_iff (s : A) (u : F) : u ∈ s.1 ↔ p s ≤ u := (hex_p s).choose_spec.2.1 u
  have hp_prime (s : A) (u v : F) : p s ≤ u ⊔ v → p s ≤ u ∨ p s ≤ v :=
    (hex_p s).choose_spec.2.2 u v
  have hp_ne_bot (s : A) : p s ≠ ⊥ := fun hbot ↦ by
    have hba : (⊥ : F) = ⟨a, haF⟩ := rfl
    exact (hA_hs s.1 s.2).2.2 (hba ▸ hbot ▸ hp_mem s)
  have hp_anti {s₁ s₂ : A} (hle : p s₁ ≤ p s₂) : s₁ = s₂ := by
    by_contra hne
    exact hA_anti s₂.2 s₁.2 (fun e ↦ hne (Subtype.ext e.symm)) fun u hu ↦
      (hp_iff s₁ u).mpr (hle.trans ((hp_iff s₂ u).mp hu))
  let pairs := (Finset.univ ×ˢ (Finset.univ : Finset A)).filter fun q : A × A ↦ q.1 ≠ q.2
  let x₀ : F := pairs.sup fun q ↦ p q.1 ⊓ p q.2
  have hx₀_not (s : A) : ¬ p s ≤ x₀ := fun hle ↦ by
    rw [joinPrime_le_finset_sup_iff (hp_ne_bot s) (hp_prime s)] at hle
    obtain ⟨q, hq_mem, hq_le⟩ := hle
    exact (Finset.mem_filter.mp hq_mem).2
      ((hp_anti (hq_le.trans inf_le_left)).symm.trans (hp_anti (hq_le.trans inf_le_right)))
  let S (u : A → Bool) : Finset A := Finset.univ.filter fun s : A ↦ u s = true
  let ψ (T : Finset A) : F := x₀ ⊔ T.sup p
  have hψ_inf (T₁ T₂ : Finset A) : ψ T₁ ⊓ ψ T₂ = ψ (T₁ ∩ T₂) := by
    dsimp only [ψ]; rw [← sup_inf_left]; apply le_antisymm
    · refine sup_le le_sup_left ?_
      rw [Finset.sup_inf_distrib_right]; refine Finset.sup_le fun s₁ hs₁ ↦ ?_
      rw [Finset.sup_inf_distrib_left]; refine Finset.sup_le fun s₂ hs₂ ↦ ?_
      by_cases h12 : s₁ = s₂
      · subst h12; rw [inf_idem]
        exact (Finset.le_sup (Finset.mem_inter.mpr ⟨hs₁, hs₂⟩)).trans le_sup_right
      · have hmem : (s₁, s₂) ∈ pairs := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ s₁, Finset.mem_univ s₂⟩, h12⟩
        exact (Finset.le_sup (f := fun q : A × A ↦ p q.1 ⊓ p q.2) hmem).trans le_sup_left
    · exact sup_le le_sup_left (le_trans (le_inf (Finset.sup_mono Finset.inter_subset_left)
        (Finset.sup_mono Finset.inter_subset_right)) le_sup_right)
  have hψ_sup (T₁ T₂ : Finset A) : ψ T₁ ⊔ ψ T₂ = ψ (T₁ ∪ T₂) := by
    dsimp only [ψ]; apply le_antisymm
    · exact sup_le (sup_le le_sup_left
        ((Finset.sup_mono Finset.subset_union_left).trans le_sup_right))
        (sup_le le_sup_left ((Finset.sup_mono Finset.subset_union_right).trans le_sup_right))
    · exact sup_le (le_sup_left.trans le_sup_left)
        (Finset.sup_le fun s hs ↦ by
          rcases Finset.mem_union.mp hs with h1 | h2
          · exact ((Finset.le_sup h1).trans le_sup_right).trans le_sup_left
          · exact ((Finset.le_sup h2).trans le_sup_right).trans le_sup_right)
  let Φ : MedianHom (A → Bool) F :=
    { toFun := fun u ↦ ψ (S u)
      map_median' := fun u v w ↦ by
        have hS : S (median u v w) = (S u ∩ S v) ∪ (S v ∩ S w) ∪ (S w ∩ S u) := by
          ext s; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_inter, Pi.median_apply, Bool.median_eq_true_iff]; tauto
        have hmap : ψ (S (median u v w)) =
            (ψ (S u) ⊓ ψ (S v)) ⊔ (ψ (S v) ⊓ ψ (S w)) ⊔ (ψ (S w) ⊓ ψ (S u)) := by
          rw [hS, ← hψ_sup, ← hψ_sup, hψ_inf, hψ_inf, hψ_inf]
        have heq := congrArg (fun I : MedianAlgebra F ↦ @median _ I (ψ (S u)) (ψ (S v)) (ψ (S w)))
          heqM
        simpa only [DistribLattice.toMedianAlgebra_median] using hmap.trans heq }
  have hΦ_inj : Function.Injective Φ := fun u v heq ↦ by
    ext s; apply Bool.eq_iff_iff.mpr
    have hsub (x y : A → Bool) (hxy : ψ (S x) = ψ (S y)) (hxs : x s = true) : y s = true := by
      have hle : p s ≤ x₀ ⊔ (S y).sup p := by
        change p s ≤ ψ (S y)
        rw [← hxy]
        exact (Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hxs⟩)).trans le_sup_right
      rcases hp_prime s _ _ hle with hx₀ | hsup
      · exact absurd hx₀ (hx₀_not s)
      · rw [joinPrime_le_finset_sup_iff (hp_ne_bot s) (hp_prime s)] at hsup
        obtain ⟨s', hs', hss'⟩ := hsup
        rw [← hp_anti hss'] at hs'; exact (Finset.mem_filter.mp hs').2
    exact ⟨hsub u v heq, hsub v u heq.symm⟩
  have hrank_A := hr.of_injective (g := (IsMedianSubalgebra.subtypeHom F).comp Φ)
    (Subtype.coe_injective.comp hΦ_inj)
  let eqFin := Fintype.equivFin A
  let φ : MedianEquiv (Fin A.card → Bool) (A → Bool) :=
    ⟨{ toFun := fun g s ↦ g ((Fin.castOrderIso (Fintype.card_coe A)).toEquiv (eqFin s))
       invFun := fun g k ↦ g (eqFin.symm ((Fin.castOrderIso (Fintype.card_coe A)).symm.toEquiv k))
       left_inv := fun g ↦ funext fun k ↦ by simp
       right_inv := fun g ↦ funext fun s ↦ by simp }, fun _ _ _ ↦ rfl⟩
  exact hasFiniteMedianRank_fin_bool_iff.mp ((φ.hasFiniteMedianRank_iff r).mpr hrank_A)

private lemma chain_weighted_sum_properties {F : Type*} [MedianAlgebra F] [DecidableEq F]
    (C : Finset (Finset F)) (hC_hs : ∀ s ∈ C, IsHalfSpace (s : Set F))
    (hC_ch : IsChain (· ⊆ ·) (C : Set (Finset F))) (w : Finset F → ℝ) (hw : ∀ s, 0 ≤ w s) :
    let _ := @DistribLattice.toMedianAlgebra ℝ _
    ∃ φ : MedianHom F ℝ,
      (∀ u : F, 0 ≤ φ u ∧ φ u ≤ ∑ s ∈ C, w s) ∧
      (∀ u v : F, |φ u - φ v| = ∑ s ∈ C, if (u ∈ s) ≠ (v ∈ s) then w s else 0) := by
  let _ := @DistribLattice.toMedianAlgebra ℝ _
  let Cu (u : F) : Finset (Finset F) := C.filter fun s ↦ u ∈ s
  have hCu_comp (u v : F) : Cu u ⊆ Cu v ∨ Cu v ⊆ Cu u := by
    by_contra hnot; rw [not_or, Finset.not_subset, Finset.not_subset] at hnot
    obtain ⟨⟨s₁, hs₁, hs₁v⟩, ⟨s₂, hs₂, hs₂u⟩⟩ := hnot
    rw [Finset.mem_filter] at hs₁ hs₂
    have hne : s₁ ≠ s₂ := fun heq ↦ hs₁v (Finset.mem_filter.mpr ⟨hs₁.1, heq ▸ hs₂.2⟩)
    rcases hC_ch hs₁.1 hs₂.1 hne with h12 | h21
    · exact hs₂u (Finset.mem_filter.mpr ⟨hs₂.1, h12 hs₁.2⟩)
    · exact hs₁v (Finset.mem_filter.mpr ⟨hs₁.1, h21 hs₂.2⟩)
  let φ_fn (u : F) : ℝ := ∑ s ∈ C, if u ∈ s then w s else 0
  have hφ_eq (u : F) : φ_fn u = ∑ s ∈ Cu u, w s := by simp only [φ_fn, Cu, Finset.sum_filter]
  have hφ_mono {u v : F} (huv : Cu u ⊆ Cu v) : φ_fn u ≤ φ_fn v := by
    rw [hφ_eq u, hφ_eq v]; exact Finset.sum_le_sum_of_subset_of_nonneg huv fun s _ _ ↦ hw s
  have hmap : ∀ u v z : F, φ_fn (median u v z) = median (φ_fn u) (φ_fn v) (φ_fn z) := by
    intro u v z
    have hCm (a b c : F) : Cu (median a b c) = (Cu a ∩ Cu b) ∪ (Cu b ∩ Cu c) ∪ (Cu c ∩ Cu a) := by
      ext s; simp only [Cu, Finset.mem_filter, Finset.mem_union, Finset.mem_inter]
      constructor
      · intro ⟨hsC, hms⟩
        let h : HalfSpace F := ⟨(s : Set F), hC_hs s hsC⟩
        have hm := (h.toMedianHom_eq_true_iff (median a b c)).mpr hms
        rw [MedianHom.map_median, Bool.median_eq_true_iff] at hm
        simp only [HalfSpace.toMedianHom_eq_true_iff] at hm
        tauto
      · rintro ((⟨⟨hsC, ha⟩, ⟨_, hb⟩⟩ | ⟨⟨hsC, hb⟩, ⟨_, hc⟩⟩) | ⟨⟨hsC, hc⟩, ⟨_, ha⟩⟩) <;>
          refine ⟨hsC, ?_⟩
        · exact (hC_hs s hsC).isConvex ha hb (median_mem_interval a b c)
        · rw [median_rotate]; exact (hC_hs s hsC).isConvex hb hc (median_mem_interval b c a)
        · rw [median_rotate, median_rotate b c a]
          exact (hC_hs s hsC).isConvex hc ha (median_mem_interval c a b)
    have step {a b c : F} (hab : Cu a ⊆ Cu b) (hbc : Cu b ⊆ Cu c) :
        φ_fn (median a b c) = median (φ_fn a) (φ_fn b) (φ_fn c) := by
      have h1 := hφ_mono hab; have h2 := hφ_mono hbc
      have hC_eq : Cu (median a b c) = Cu b := by
        rw [hCm, Finset.inter_eq_left.mpr hab, Finset.inter_eq_left.mpr hbc,
          Finset.inter_eq_right.mpr (hab.trans hbc), Finset.union_eq_right.mpr hab,
          Finset.union_eq_left.mpr hab]
      have hm_eq : median (φ_fn a) (φ_fn b) (φ_fn c) = φ_fn b := by
        rw [DistribLattice.toMedianAlgebra_median, inf_eq_left.mpr h1, inf_eq_left.mpr h2,
          inf_eq_right.mpr (h1.trans h2), sup_eq_right.mpr h1, sup_eq_left.mpr h1]
      rw [hφ_eq, hC_eq, ← hφ_eq, hm_eq]
    rcases hCu_comp u v with huv | hvu <;> rcases hCu_comp v z with hvz | hzv <;>
      rcases hCu_comp z u with hzu | huz
    · exact step huv hvz
    · exact step huv hvz
    · rw [median_rotate, median_rotate v, median_rotate (φ_fn u), median_rotate (φ_fn v)]
      exact step hzu huv
    · rw [median_comm_right, median_comm_right (φ_fn u)]
      exact step huz hzv
    · rw [median_rotate, median_rotate (φ_fn u)]
      exact step hvz hzu
    · rw [median_comm_left, median_comm_left (φ_fn u)]
      exact step hvu huz
    · rw [median_comm_outer, median_comm_outer (φ_fn u)]
      exact step hzv hvu
    · rw [median_comm_outer, median_comm_outer (φ_fn u)]
      exact step hzv hvu
  refine ⟨⟨φ_fn, hmap⟩, fun u ↦ ⟨?_, ?_⟩, fun u v ↦ ?_⟩
  · exact Finset.sum_nonneg fun s _ ↦ by split_ifs <;> [exact hw s; exact le_rfl]
  · exact Finset.sum_le_sum fun s _ ↦ by split_ifs <;> [exact le_rfl; exact hw s]
  · have hdiff (x y : F) (hxy : Cu x ⊆ Cu y) :
        |φ_fn x - φ_fn y| = ∑ s ∈ C, if (x ∈ s) ≠ (y ∈ s) then w s else 0 := by
      rw [abs_of_nonpos (sub_nonpos.mpr (hφ_mono hxy)), neg_sub, hφ_eq y, hφ_eq x,
        ← Finset.sum_sdiff hxy, add_sub_cancel_right]
      have hsdiff : Cu y \ Cu x = C.filter fun s ↦ (x ∈ s) ≠ (y ∈ s) := by
        ext s; simp only [Cu, Finset.mem_sdiff, Finset.mem_filter]; constructor
        · rintro ⟨⟨hsC, hys⟩, hnx⟩; exact ⟨hsC, fun h ↦ hnx ⟨hsC, h ▸ hys⟩⟩
        · rintro ⟨hsC, hne⟩
          have himp : x ∈ s → y ∈ s := fun hxs ↦
            (Finset.mem_filter.mp (hxy (Finset.mem_filter.mpr ⟨hsC, hxs⟩))).2
          refine ⟨⟨hsC, by_contra fun hny ↦ hne (eq_iff_iff.mpr ⟨himp, fun hy ↦ absurd hy hny⟩)⟩,
            fun ⟨_, hxs⟩ ↦ hne (eq_iff_iff.mpr ⟨himp, fun _ ↦ hxs⟩)⟩
      rw [hsdiff, Finset.sum_filter]
    change |φ_fn u - φ_fn v| = _
    rcases hCu_comp u v with huv | hvu
    · exact hdiff u v huv
    · rw [abs_sub_comm, hdiff v u hvu]
      exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> tauto

/-- **Finite-rank `l¹` interval embedding ([Bow20 Lem 6.2])**: if `X` has finite median rank at
most `r` and `S` is a finite subset of `interval a b`, then
`F := medianClosure (insert a (insert b S))` embeds isometrically into `(Fin r → ℝ, l¹)` via `r`
coordinate median homomorphisms taking values in `[0, dist a b]`. -/
theorem exists_l1_isometry_finite_subset_interval {X : Type*} [MedianAlgebra X] [MetricSpace X]
    [IsMedianMetricSpace X] {r : ℕ} (hr : HasFiniteMedianRank X r) {a b : X}
    (S : Finset X) (hS : (S : Set X) ⊆ interval a b) :
    let F := medianClosure (insert a (insert b (S : Set X)))
    ∃ f : Fin r →
        @MedianHom F ℝ (@Subtype.instMedianAlgebra _ _ F (isMedianSubalgebra_medianClosure _))
          DistribLattice.toMedianAlgebra,
      (∀ i u, f i u ∈ Set.Icc 0 (dist a b)) ∧
      (∀ u v : F, dist u.1 v.1 = ∑ i : Fin r, |f i u - f i v|) := by
  classical
  let _ := @DistribLattice.toMedianAlgebra ℝ _
  let F := medianClosure (insert a (insert b (S : Set X)))
  let _ : IsMedianSubalgebra F := isMedianSubalgebra_medianClosure _
  have hFfin : F.Finite :=
    finite_medianClosure (Set.Finite.insert a (Set.Finite.insert b S.finite_toSet))
  have hFty : Finite F := hFfin.to_subtype
  cases nonempty_fintype F
  have := finite_wall_of_finite (F := F)
  let _ : Fintype (Wall F) := Fintype.ofFinite (Wall F)
  have haF : a ∈ F := subset_medianClosure _ (Set.mem_insert a _)
  have hbF : b ∈ F := subset_medianClosure _ (Set.mem_insert_of_mem a (Set.mem_insert b _))
  have hFsub : F ⊆ interval a b := medianClosure_minimal
    (Set.insert_subset_iff.mpr ⟨left_mem_interval a b,
      Set.insert_subset_iff.mpr ⟨right_mem_interval a b, hS⟩⟩) (isMedianSubalgebra_interval a b)
  let aF : F := ⟨a, haF⟩; let bF : F := ⟨b, hbF⟩
  let ℋ : Finset (Finset F) := Finset.univ.filter fun s : Finset F ↦
    IsHalfSpace (s : Set F) ∧ bF ∈ s ∧ aF ∉ s
  have hℋ_mem {s : Finset F} (hs : s ∈ ℋ) : IsHalfSpace (s : Set F) ∧ bF ∈ s ∧ aF ∉ s :=
    (Finset.mem_filter.mp hs).2
  obtain ⟨𝒞, h𝒞_card, h𝒞_mem, h𝒞_disj, h𝒞_union⟩ :=
    Finset.exists_chain_partition_of_forall_antichain_le ℋ fun A hA_sub hA_anti ↦
      antichain_halfSpace_card_le_rank hr haF hbF hFsub hFfin A (fun s hs ↦ hℋ_mem (hA_sub hs))
        hA_anti
  have hbot_or_top (h : HalfSpace F) : (bF ∈ h ∧ aF ∉ h) ∨ (aF ∈ h ∧ bF ∉ h) := by
    have hu_int (u : F) : u ∈ interval aF bF := by
      rw [mem_interval_iff]; exact Subtype.ext (mem_interval_iff.mp (hFsub u.2))
    by_cases hb : bF ∈ h <;> by_cases ha : aF ∈ h
    · exfalso; obtain ⟨u, hu⟩ := h.compl_nonempty; exact hu (h.isConvex ha hb (hu_int u))
    · exact Or.inl ⟨hb, ha⟩
    · exact Or.inr ⟨ha, hb⟩
    · exfalso; obtain ⟨u, hu⟩ := h.nonempty; exact h.compl_isConvex ha hb (hu_int u) hu
  let W : Set (Wall F) := Set.univ
  let σ : W → HalfSpace F := fun w ↦
    let h := w.1.exists_rep.choose; if hb : bF ∈ h ∧ aF ∉ h then h else h.compl
  have hσ : ∀ w : W, (σ w).toWall = w.1 := fun w ↦ by
    dsimp only [σ]; split_ifs
    · exact w.1.exists_rep.choose_spec
    · rw [HalfSpace.toWall_compl]; exact w.1.exists_rep.choose_spec
  have hσ_mem : ∀ w : W, bF ∈ σ w ∧ aF ∉ σ w := fun w ↦ by
    dsimp only [σ]; split_ifs with hba
    · exact hba
    · rcases hbot_or_top w.1.exists_rep.choose with h1 | h2
      · exact absurd h1 hba
      · exact ⟨h2.2, not_not.mpr h2.1⟩
  let toWall (s : ℋ) : Wall F := (⟨(s.1 : Set F), (hℋ_mem s.2).1⟩ : HalfSpace F).toWall
  have hσ_toWall (s : ℋ) :
      σ ⟨toWall s, Set.mem_univ _⟩ = ⟨(s.1 : Set F), (hℋ_mem s.2).1⟩ := by
    rcases Wall.mk_eq_mk_iff.mp (hσ ⟨toWall s, Set.mem_univ _⟩) with he | he
    · exact he
    · exfalso; have hb1 : bF ∈ (⟨(s.1 : Set F), (hℋ_mem s.2).1⟩ : HalfSpace F) := (hℋ_mem s.2).2.1
      have hb2 : bF ∈ σ ⟨toWall s, Set.mem_univ _⟩ := (hσ_mem ⟨toWall s, Set.mem_univ _⟩).1
      rw [he, HalfSpace.mem_compl_iff] at hb2; exact hb2 hb1
  have htoWall_inj : Function.Injective toWall := fun s₁ s₂ heq ↦ by
    have he := congrArg (fun w ↦ (σ ⟨w, Set.mem_univ w⟩ : Set F)) heq
    rw [hσ_toWall s₁, hσ_toWall s₂] at he
    exact Subtype.ext (by ext u; exact Set.ext_iff.mp he u)
  have htoWall_surj (w : Wall F) : ∃ s : ℋ, toWall s = w := by
    let h := σ ⟨w, Set.mem_univ w⟩; have hba := hσ_mem ⟨w, Set.mem_univ w⟩
    let s := (h : Set F).toFinset; have hs_eq : (s : Set F) = (h : Set F) := Set.coe_toFinset _
    have hs_ℋ : s ∈ ℋ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_eq.symm ▸ h.isHalfSpace,
      Set.mem_toFinset.mpr hba.1, fun ha ↦ hba.2 (Set.mem_toFinset.mp ha)⟩
    refine ⟨⟨s, hs_ℋ⟩, ?_⟩
    exact (congrArg HalfSpace.toWall (SetLike.coe_injective hs_eq)).trans (hσ ⟨w, Set.mem_univ w⟩)
  let wt (s : Finset F) : ℝ :=
    if hs : IsHalfSpace (s : Set F) then wallWeight (⟨(s : Set F), hs⟩ : HalfSpace F).toWall
    else 0
  have hwt_nonneg (s : Finset F) : 0 ≤ wt s := by
    dsimp only [wt]; split_ifs
    · exact wallWeight_nonneg _
    · exact le_rfl
  have hdist_sum := dist_eq_sum_sepWalls σ hσ; dsimp only at hdist_sum
  have hsum_ℋ_eq (u v : F) :
      dist u.1 v.1 = ∑ s ∈ ℋ, if (u ∈ s) ≠ (v ∈ s) then wt s else 0 := by
    have hduv : dist u v = dist u.1 v.1 := rfl
    rw [← hduv, hdist_sum u v, ← Finset.sum_filter]
    refine (Finset.sum_bij (fun s hs ↦ toWall ⟨s, (Finset.mem_filter.mp hs).1⟩)
      (fun s hs ↦ ?_) (fun s₁ _ s₂ _ heq ↦ congrArg Subtype.val (htoWall_inj heq))
      (fun w hw ↦ ?_) (fun s hs ↦ ?_)).symm
    · obtain ⟨hsℋ, hne⟩ := Finset.mem_filter.mp hs
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rw [wallEvalHom_apply, wallEvalHom_apply, hσ_toWall ⟨s, hsℋ⟩]
      intro heq; apply hne
      have h1 := ((⟨(s : Set F), (hℋ_mem hsℋ).1⟩ : HalfSpace F).toMedianHom_eq_true_iff u)
      have h2 := ((⟨(s : Set F), (hℋ_mem hsℋ).1⟩ : HalfSpace F).toMedianHom_eq_true_iff v)
      simp only [HalfSpace.mem_mk, Finset.mem_coe] at h1 h2
      exact eq_iff_iff.mpr (by rw [← h1, ← h2, heq])
    · obtain ⟨s, rfl⟩ := htoWall_surj w
      have hne := (Finset.mem_filter.mp hw).2
      rw [wallEvalHom_apply, wallEvalHom_apply, hσ_toWall s] at hne
      refine ⟨s.1, Finset.mem_filter.mpr ⟨s.2, fun huv ↦ hne ?_⟩, rfl⟩
      exact Bool.eq_iff_iff.mpr (by
        simp only [HalfSpace.toMedianHom_eq_true_iff, HalfSpace.mem_mk, Finset.mem_coe]
        exact eq_iff_iff.mp huv)
    · have hsℋ := (Finset.mem_filter.mp hs).1
      dsimp only [wt, toWall]; rw [dite_eq_left (hℋ_mem hsℋ).1]
  have hsum_ℋ_ab : ∑ s ∈ ℋ, wt s = dist a b := by
    have heq : (∑ s ∈ ℋ, if (aF ∈ s) ≠ (bF ∈ s) then wt s else 0) = ∑ s ∈ ℋ, wt s :=
      Finset.sum_congr rfl fun s hs ↦ by simp [(hℋ_mem hs).2.1, (hℋ_mem hs).2.2]
    rw [← heq, ← hsum_ℋ_eq aF bF]
  have hchain_hom (C : 𝒞) : ∃ φ : MedianHom F ℝ,
      (∀ u : F, 0 ≤ φ u ∧ φ u ≤ dist a b) ∧
      (∀ u v : F, |φ u - φ v| = ∑ s ∈ C.1, if (u ∈ s) ≠ (v ∈ s) then wt s else 0) := by
    have hCm := h𝒞_mem C.1 C.2
    obtain ⟨φ, hbd, hdiff⟩ := chain_weighted_sum_properties C.1
      (fun s hs ↦ (hℋ_mem (hCm.2.1 hs)).1) hCm.2.2 wt hwt_nonneg
    refine ⟨φ, fun u ↦ ⟨(hbd u).1, (hbd u).2.trans ?_⟩, hdiff⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hCm.2.1 fun s _ _ ↦ hwt_nonneg s).trans
      hsum_ℋ_ab.le
  choose φC hφC_bd hφC_diff using hchain_hom
  let eC : Fin 𝒞.card ≃ 𝒞 :=
    (Fin.castOrderIso (Fintype.card_coe 𝒞).symm).toEquiv.trans (Fintype.equivFin 𝒞).symm
  let fZero : MedianHom F ℝ :=
    ⟨fun _ ↦ 0, fun _ _ _ ↦ by rw [DistribLattice.toMedianAlgebra_median]; simp⟩
  let f : Fin r → MedianHom F ℝ := fun i ↦
    if hi : i.1 < 𝒞.card then φC (eC ⟨i.1, hi⟩) else fZero
  refine ⟨f, fun i u ↦ ?_, fun u v ↦ ?_⟩
  · dsimp only [f]; split_ifs
    · exact hφC_bd _ u
    · exact ⟨le_rfl, dist_nonneg⟩
  · have hsum_split : (∑ i : Fin r, |f i u - f i v|) = ∑ C : 𝒞, |φC C u - φC C v| := by
      let S_lt : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ i.1 < 𝒞.card
      have hother : ∀ i ∈ Finset.univ, i ∉ S_lt → |f i u - f i v| = 0 := fun i _ hi ↦ by
        have hnot : ¬ i.1 < 𝒞.card := fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        simp [f, hnot, fZero]
      rw [← Finset.sum_subset (Finset.filter_subset _ _) hother]
      refine Finset.sum_bij (fun i hi ↦ eC ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ heq ↦ Fin.ext (Fin.mk.inj (eC.injective heq)))
        (fun C _ ↦ ⟨⟨(eC.symm C).1, Nat.lt_of_lt_of_le (eC.symm C).2 h𝒞_card⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eC.symm C).2⟩, by simp⟩)
        (fun i hi ↦ by simp [f, (Finset.mem_filter.mp hi).2])
    rw [hsum_split]
    simp_rw [hφC_diff]
    have hcoe : (∑ C : 𝒞, ∑ s ∈ C.1, if (u ∈ s) ≠ (v ∈ s) then wt s else 0) =
        ∑ C ∈ 𝒞, ∑ s ∈ C, if (u ∈ s) ≠ (v ∈ s) then wt s else 0 :=
      Finset.sum_coe_sort 𝒞 (fun C ↦ ∑ s ∈ C, if (u ∈ s) ≠ (v ∈ s) then wt s else 0)
    have hbi : (∑ C ∈ 𝒞, ∑ s ∈ C, if (u ∈ s) ≠ (v ∈ s) then wt s else 0) =
        ∑ s ∈ 𝒞.biUnion id, if (u ∈ s) ≠ (v ∈ s) then wt s else 0 :=
      (Finset.sum_biUnion h𝒞_disj).symm
    rw [hcoe, hbi, h𝒞_union]
    exact hsum_ℋ_eq u v

/-- **Rank--Bowditch distance comparison ([Bow20 Lem 6.2])**: in a median metric space `X` of
finite median rank at most `r`, `dist x y ≤ (r : ℝ) * bowditchDist X x y` for all `x, y : X`. -/
theorem dist_le_mul_bowditchDist {X : Type*} [MedianAlgebra X] [MetricSpace X]
    [IsMedianMetricSpace X] {r : ℕ} (hr : HasFiniteMedianRank X r) (x y : X) :
    dist x y ≤ (r : ℝ) * bowditchDist X x y := by
  classical
  let _ := @DistribLattice.toMedianAlgebra ℝ _
  let I := interval x y
  let K : Set ℝ := Set.Icc 0 (dist x y)
  have hK : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let P := Fin r → I → K
  have hP : CompactSpace P := Pi.compactSpace
  let x₀ : I := ⟨x, left_mem_interval x y⟩; let y₀ : I := ⟨y, right_mem_interval x y⟩
  let C (S : Finset I) : Set P :=
    { g : P |
      (∀ i : Fin r, ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S,
        (g i (median u v w) : ℝ) = median (g i u : ℝ) (g i v : ℝ) (g i w : ℝ)) ∧
      (∀ u ∈ S, ∀ v ∈ S, ∑ i : Fin r, |(g i u : ℝ) - (g i v : ℝ)| = dist u.1 v.1) }
  have hC_closed (S : Finset I) : IsClosed (C S) := by
    have heval (i : Fin r) (z : I) : Continuous (fun g : P ↦ (g i z : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply z).comp (continuous_apply i))
    have h1 : IsClosed { g : P | ∀ i : Fin r, ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S,
        (g i (median u v w) : ℝ) = median (g i u : ℝ) (g i v : ℝ) (g i w : ℝ) } := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i ↦ isClosed_biInter fun u _ ↦ isClosed_biInter fun v _ ↦
        isClosed_biInter fun w _ ↦ isClosed_eq (heval i (median u v w)) ?_
      let _ := continuousMedian_of_orderTopology ℝ
      exact Continuous.median (heval i u) (heval i v) (heval i w)
    have h2 : IsClosed { g : P | ∀ u ∈ S, ∀ v ∈ S,
        ∑ i : Fin r, |(g i u : ℝ) - (g i v : ℝ)| = dist u.1 v.1 } := by
      simp only [Set.ofPred_forall]
      exact isClosed_biInter fun u _ ↦ isClosed_biInter fun v _ ↦
        isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  have hC_ne (S : Finset I) : (C S).Nonempty := by
    let SX : Finset X := S.image Subtype.val
    have hSX : (SX : Set X) ⊆ interval x y := fun z hz ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz); exact u.2
    obtain ⟨f, hf_bd, hf_dist⟩ := exists_l1_isometry_finite_subset_interval hr SX hSX
    let F := medianClosure (insert x (insert y (SX : Set X)))
    let _ : IsMedianSubalgebra F := isMedianSubalgebra_medianClosure _
    let zeroK : K := ⟨0, le_rfl, dist_nonneg⟩
    let g : P := fun i u ↦ if hu : u.1 ∈ F then ⟨f i ⟨u.1, hu⟩, hf_bd i ⟨u.1, hu⟩⟩ else zeroK
    have hu_mem {u : I} (hu : u ∈ S) : u.1 ∈ F :=
      subset_medianClosure _ (Set.mem_insert_of_mem x (Set.mem_insert_of_mem y
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hu))))
    refine ⟨g, fun i u hu v hv w hw ↦ ?_, fun u hu v hv ↦ ?_⟩
    · have huF := hu_mem hu; have hvF := hu_mem hv; have hwF := hu_mem hw
      have hmF : (median u v w).1 ∈ F := IsMedianSubalgebra.median_mem huF hvF hwF
      simp only [g, dite_eq_left hmF, dite_eq_left huF, dite_eq_left hvF, dite_eq_left hwF]
      exact (f i).map_median ⟨u.1, huF⟩ ⟨v.1, hvF⟩ ⟨w.1, hwF⟩
    · have huF := hu_mem hu; have hvF := hu_mem hv
      simp only [g, dite_eq_left huF, dite_eq_left hvF]
      exact (hf_dist ⟨u.1, huF⟩ ⟨v.1, hvF⟩).symm
  have hfin : ∀ t : Finset (Finset I), (Set.univ ∩ ⋂ S ∈ t, C S).Nonempty := fun t ↦ by
    obtain ⟨g, hg⟩ := hC_ne (t.biUnion id)
    refine ⟨g, trivial, Set.mem_iInter₂.mpr fun S hS ↦ ?_⟩
    have hsub : S ⊆ t.biUnion id := Finset.subset_biUnion_of_mem id hS
    exact ⟨fun i u hu v hv w hw ↦ hg.1 i u (hsub hu) v (hsub hv) w (hsub hw),
      fun u hu v hv ↦ hg.2 u (hsub hu) v (hsub hv)⟩
  obtain ⟨g, -, hg⟩ := isCompact_univ.inter_iInter_nonempty C hC_closed hfin
  have hg_mem (S : Finset I) := Set.mem_iInter.mp hg S
  let gHom (i : Fin r) : MedianHom I ℝ :=
    { toFun := fun u ↦ (g i u : ℝ)
      map_median' := fun u v w ↦ (hg_mem {u, v, w}).1 i u (by simp) v (by simp) w (by simp) }
  have hg_dist (u v : I) : ∑ i : Fin r, |gHom i u - gHom i v| = dist u.1 v.1 :=
    (hg_mem {u, v}).2 u (by simp) v (by simp)
  have hg_lip (i : Fin r) : @LipschitzWith I ℝ _ _ (1 : ℝ≥0) (gHom i) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, ← hg_dist u v]
      exact Finset.single_le_sum (f := fun j : Fin r ↦ |gHom j u - gHom j v|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  let π : MedianHom X I :=
    ⟨fun z ↦ ⟨median x y z, median_mem_interval x y z⟩,
      fun a b c ↦ Subtype.ext (median_distrib_three x y a b c)⟩
  have hπ_lip : LipschitzWith 1 π :=
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ (lipschitzWith_median_right x y).dist_le_mul z₁ z₂
  have hF_lip (i : Fin r) : @LipschitzWith X ℝ _ _ (1 : ℝ≥0) ((gHom i).comp π) := by
    have h := (hg_lip i).comp hπ_lip
    rw [mul_one] at h; exact h
  have hπx : π x = x₀ := Subtype.ext (median_self_mid x y)
  have hπy : π y = y₀ := Subtype.ext (median_self_right x y)
  calc dist x y = ∑ i : Fin r, |gHom i x₀ - gHom i y₀| := (hg_dist x₀ y₀).symm
    _ = ∑ i : Fin r, |((gHom i).comp π) x - ((gHom i).comp π) y| :=
        Finset.sum_congr rfl fun i _ ↦ by simp only [MedianHom.comp_apply, hπx, hπy]
    _ ≤ ∑ _ : Fin r, bowditchDist X x y :=
        Finset.sum_le_sum fun i _ ↦ abs_sub_le_bowditchDist ((gHom i).comp π) (hF_lip i) x y
    _ = (r : ℝ) * bowditchDist X x y := by simp

/-- Every median metric space of finite median rank is locally open-convex. -/
theorem locallyOpenConvexMedian_of_hasFiniteMedianRank {X : Type*} [MedianAlgebra X]
    [MetricSpace X] [IsMedianMetricSpace X] {r : ℕ} (hr : HasFiniteMedianRank X r) :
    LocallyOpenConvexMedian X := by
  refine ⟨fun x U hU ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let δ : ℝ := ε / ((r : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  refine ⟨bowditchBall X x δ, isOpen_bowditchBall x δ, ?_, fun y hy ↦ hball ?_,
    isConvex_bowditchBall x δ⟩
  · rw [mem_bowditchBall_iff, bowditchDist_self]; exact hδ
  · rw [Metric.mem_ball, dist_comm]
    rw [mem_bowditchBall_iff] at hy
    have hle := dist_le_mul_bowditchDist hr x y
    have hmul : (r : ℝ) * bowditchDist X x y ≤ ((r : ℝ) + 1) * bowditchDist X x y :=
      mul_le_mul_of_nonneg_right (by linarith) (bowditchDist_nonneg x y)
    have hlt : ((r : ℝ) + 1) * bowditchDist X x y < ((r : ℝ) + 1) * δ :=
      (mul_lt_mul_iff_of_pos_left (by positivity)).mpr hy
    have heq : ((r : ℝ) + 1) * δ = ε := by dsimp only [δ]; field_simp
    linarith

/-- Every interval `interval a b` in a median metric space of finite median rank is locally
open-convex. -/
theorem locallyOpenConvexMedian_interval_of_hasFiniteMedianRank {X : Type*} [MedianAlgebra X]
    [MetricSpace X] [IsMedianMetricSpace X] {r : ℕ} (hr : HasFiniteMedianRank X r) (a b : X) :
    LocallyOpenConvexMedian (interval a b) :=
  let _ := locallyOpenConvexMedian_of_hasFiniteMedianRank hr
  inferInstance

end FiniteRankEmbeddingAndLocalConvexity

/-! ### Finite rank and nontrivial positive and negative witnesses -/

section RankAndWitnesses

private lemma linearOrder_median_eq_endpoint {L : Type*} [LinearOrder L] {b d x y : L}
    (hx : x ∈ @interval L DistribLattice.toMedianAlgebra b d)
    (hy : y ∈ @interval L DistribLattice.toMedianAlgebra b d)
    (h : @median L DistribLattice.toMedianAlgebra x y b = b) : x = b ∨ y = b := by
  rw [DistribLattice.interval_eq_Icc, Set.mem_Icc] at hx hy
  rw [DistribLattice.toMedianAlgebra_median] at h
  rcases le_total b d with hbd | hdb
  · rw [inf_eq_left.mpr hbd, sup_eq_right.mpr hbd] at hx hy
    rw [inf_eq_right.mpr hy.1, inf_eq_left.mpr hx.1, sup_assoc, sup_idem,
      sup_eq_left.mpr (le_inf hx.1 hy.1)] at h
    exact min_eq_iff.mp h |>.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1)
  · rw [inf_eq_right.mpr hdb, sup_eq_left.mpr hdb] at hx hy
    rw [inf_eq_left.mpr hy.2, inf_eq_right.mpr hx.2, sup_eq_right.mpr (inf_le_right : x ⊓ y ≤ y),
      sup_comm y x] at h
    exact max_eq_iff.mp h |>.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1)

/-- Every linear order equipped with `DistribLattice.toMedianAlgebra` has median rank at most
`1`. -/
theorem hasFiniteMedianRank_one_of_linearOrder (L : Type*) [LinearOrder L] :
    @HasFiniteMedianRank L DistribLattice.toMedianAlgebra 1 := by
  let _ := @DistribLattice.toMedianAlgebra L _
  rw [hasFiniteMedianRank_iff_no_disjoint_family 1]
  intro b d
  let _ := intervalDistribLattice b d
  let _ := intervalBoundedOrder b d
  dsimp only
  rintro ⟨a, ha_ne, ha_pw⟩
  have hbot := congrArg Subtype.val (ha_pw (i := 0) (j := 1) (by decide))
  rw [intervalDistribLattice_inf_coe, intervalBoundedOrder_bot_coe] at hbot
  rcases linearOrder_median_eq_endpoint (a 0).2 (a 1).2 hbot with h0 | h1
  · exact ha_ne 0 (Subtype.ext h0)
  · exact ha_ne 1 (Subtype.ext h1)

/-- Positive witness: `ℝ` has median rank at most `1`. -/
theorem real_hasFiniteMedianRank_one :
    @HasFiniteMedianRank ℝ DistribLattice.toMedianAlgebra 1 :=
  hasFiniteMedianRank_one_of_linearOrder ℝ

/-- Positive witness: `ℝ` with `DistribLattice.toMedianAlgebra` is locally open-convex. -/
theorem real_locallyOpenConvexMedian :
    @LocallyOpenConvexMedian ℝ DistribLattice.toMedianAlgebra _ :=
  let _ := @DistribLattice.toMedianAlgebra ℝ _
  let _ := real_isMedianMetricSpace
  locallyOpenConvexMedian_of_hasFiniteMedianRank real_hasFiniteMedianRank_one

/-- Positive witness: `unitInterval` (`[0, 1]`) has median rank at most `1`. -/
theorem unitInterval_hasFiniteMedianRank_one :
    @HasFiniteMedianRank unitInterval DistribLattice.toMedianAlgebra 1 :=
  hasFiniteMedianRank_one_of_linearOrder unitInterval

/-- Positive witness: `unitInterval` (`[0, 1]`) is locally open-convex. -/
theorem unitInterval_locallyOpenConvexMedian :
    @LocallyOpenConvexMedian unitInterval DistribLattice.toMedianAlgebra _ :=
  let _ := @DistribLattice.toMedianAlgebra unitInterval _
  let _ := unitInterval_isMedianMetricSpace
  locallyOpenConvexMedian_of_hasFiniteMedianRank unitInterval_hasFiniteMedianRank_one

/-- Positive witness: `PiLp 1 (fun _ : Fin n ↦ ℝ)` has median rank at most `n`. -/
theorem piLp_one_real_hasFiniteMedianRank (n : ℕ) :
    @HasFiniteMedianRank (PiLp 1 (fun _ : Fin n ↦ ℝ))
      (@DistribLattice.toMedianAlgebra _ (WithLp.equiv 1 (Fin n → ℝ)).distribLattice) n := by
  let _ : MedianAlgebra ℝ := DistribLattice.toMedianAlgebra
  change HasFiniteMedianRank (PiLp 1 (fun _ : Fin n ↦ ℝ)) n
  rw [hasFiniteMedianRank_iff_no_disjoint_family n]
  intro b d
  let _ := intervalDistribLattice b d
  let _ := intervalBoundedOrder b d
  dsimp only
  rintro ⟨a, ha_ne, ha_pw⟩
  have hcoord : ∀ i : Fin (n + 1), ∃ k : Fin n, (a i).1 k ≠ b k := fun i ↦ by
    by_contra hno; push Not at hno
    exact ha_ne i (Subtype.ext ((WithLp.equiv 1 (Fin n → ℝ)).injective (funext hno)))
  let pick (i : Fin (n + 1)) : Fin n := (hcoord i).choose
  obtain ⟨i, j, hij, hpick⟩ := Fintype.exists_ne_map_eq_of_card_lt pick (by simp)
  let k := pick i
  have hbot : (a i ⊓ a j).1 k = b k := by
    have h1 := congrArg (fun u : interval b d ↦ u.1 k) (ha_pw hij)
    simpa only [intervalDistribLattice_inf_coe, intervalBoundedOrder_bot_coe,
      PiLp.median_apply] using h1
  have hai_mem : (a i).1 k ∈ @interval ℝ DistribLattice.toMedianAlgebra (b k) (d k) :=
    congrArg (fun u : PiLp 1 (fun _ : Fin n ↦ ℝ) ↦ u k) (mem_interval_iff.mp (a i).2)
  have haj_mem : (a j).1 k ∈ @interval ℝ DistribLattice.toMedianAlgebra (b k) (d k) :=
    congrArg (fun u : PiLp 1 (fun _ : Fin n ↦ ℝ) ↦ u k) (mem_interval_iff.mp (a j).2)
  rcases linearOrder_median_eq_endpoint hai_mem haj_mem hbot with h1 | h2
  · exact (hcoord i).choose_spec h1
  · exact (by dsimp only [k] at h2; rw [hpick] at h2; exact h2 : (a j).1 (pick j) = b (pick j)) |>
      (hcoord j).choose_spec

/-- Positive witness: `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` satisfies `IsMedianMetricSpace` and
`LocallyOpenConvexMedian`. -/
private theorem piLp_one_fin_two_witness :
    let _ := @DistribLattice.toMedianAlgebra (PiLp 1 (fun _ : Fin 2 ↦ ℝ))
      (WithLp.equiv 1 (Fin 2 → ℝ)).distribLattice
    IsMedianMetricSpace (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) ∧
    LocallyOpenConvexMedian (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := by
  let _ := @DistribLattice.toMedianAlgebra (PiLp 1 (fun _ : Fin 2 ↦ ℝ))
    (WithLp.equiv 1 (Fin 2 → ℝ)).distribLattice
  let _ := piLp_one_real_isMedianMetricSpace 2
  exact ⟨inferInstance, locallyOpenConvexMedian_of_hasFiniteMedianRank
    (piLp_one_real_hasFiniteMedianRank 2)⟩

/-- Negative witness: `EuclideanSpace ℝ (Fin 2)` equipped with coordinatewise
`DistribLattice.toMedianAlgebra` fails `IsMedianMetricSpace`. -/
theorem not_isMedianMetricSpace_euclideanSpace :
    ¬ @IsMedianMetricSpace (EuclideanSpace ℝ (Fin 2))
      (@DistribLattice.toMedianAlgebra _ (WithLp.equiv 2 (Fin 2 → ℝ)).distribLattice) _ := by
  let _ := @DistribLattice.toMedianAlgebra (EuclideanSpace ℝ (Fin 2))
    (WithLp.equiv 2 (Fin 2 → ℝ)).distribLattice
  intro h
  let x : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let y : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let z : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hm : median x y z = z := by
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    ext i
    fin_cases i
    · change min (0 : ℝ) 1 ⊔ min 1 1 ⊔ min 1 0 = 1; norm_num
    · change min (0 : ℝ) 1 ⊔ min 1 0 ⊔ min 0 0 = 0; norm_num
  have hadd := IsMedianMetricSpace.dist_eq_add_median x y z
  rw [hm] at hadd
  have hxy : dist x y = √2 := by
    rw [EuclideanSpace.dist_eq]; simp [x, y, Fin.sum_univ_two, Real.dist_eq]; norm_num
  have hxz : dist x z = 1 := by
    rw [EuclideanSpace.dist_eq]; simp [x, z, Fin.sum_univ_two, Real.dist_eq]
  have hzy : dist z y = 1 := by
    rw [EuclideanSpace.dist_eq]; simp [z, y, Fin.sum_univ_two, Real.dist_eq]
  rw [hxy, hxz, hzy] at hadd
  have hsq : (√2 : ℝ) ^ 2 = (1 + 1 : ℝ) ^ 2 := congrArg (· ^ 2) hadd
  norm_num at hsq

end RankAndWitnesses

end MedianAlgebra

end PaperLib

end
