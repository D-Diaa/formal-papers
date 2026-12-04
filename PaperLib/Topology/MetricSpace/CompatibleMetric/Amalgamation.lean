module

public import PaperLib.Topology.MetricSpace.CompatibleMetric.Defs
public import Mathlib.Topology.GDelta.Basic

import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences

/-!
# Ceiling Discretization, Clopen-Partition Amalgamation, and the $G_\delta$ Rigidity Locus

This module develops metric discretization and gluing constructions on
`PaperLib.TopologicalSpace.CompatibleMetric`:

- `PaperLib.TopologicalSpace.CompatibleMetric.discreteCeiling`: ceiling discretization
  `x, y ↦ η * ⌈d x y / η⌉` on a discrete space, taking values in `η • ℕ ⊆ η • ℤ`, within extended
  distance `η` of `d`, and uniformly discrete with separation `η`.
- `PaperLib.TopologicalSpace.CompatibleMetric.amalgamate`: amalgamation of compatible metrics
  `{e i}` on a clopen partition `{B i}` along a compatible metric `h` on a transversal `{p i}`,
  together with the `supEDist` approximation bound `4 * ε + edist (d.restrict _) h` and
  completeness preservation when `h` is uniformly discrete and each `e i` is complete.
- `PaperLib.TopologicalSpace.CompatibleMetric.isGδ_stronglyRigidSet`: for every $\sigma$-compact
  metrizable space `X`, the locus `stronglyRigidSet X` of strongly rigid compatible metrics is a
  $G_\delta$ subset of `(CompatibleMetric X, supEDist)`, and hence residual when dense (and
  similarly for `rigidSet X` when `X` has at least three points).

## Main declarations

- `PaperLib.TopologicalSpace.CompatibleMetric.discreteCeiling`,
  `PaperLib.TopologicalSpace.CompatibleMetric.discreteCeiling_apply`,
  `PaperLib.TopologicalSpace.CompatibleMetric.discreteCeiling_mem_nat_mul`,
  `PaperLib.TopologicalSpace.CompatibleMetric.discreteCeiling_mem_rangeSubset`,
  `PaperLib.TopologicalSpace.CompatibleMetric.edist_discreteCeiling_le`,
  `PaperLib.TopologicalSpace.CompatibleMetric.le_discreteCeiling_of_ne`,
  `PaperLib.TopologicalSpace.CompatibleMetric.isUniformlyDiscreteDist_discreteCeiling`.
- `PaperLib.TopologicalSpace.CompatibleMetric.discreteTopology_range_of_clopen_partition`,
  `PaperLib.TopologicalSpace.CompatibleMetric.amalgamate`,
  `PaperLib.TopologicalSpace.CompatibleMetric.amalgamate_apply_mem`,
  `PaperLib.TopologicalSpace.CompatibleMetric.amalgamate_apply_ne`,
  `PaperLib.TopologicalSpace.CompatibleMetric.amalgamate_edist_le_of_forall_dist_le`,
  `PaperLib.TopologicalSpace.CompatibleMetric.amalgamate_edist_le`,
  `PaperLib.TopologicalSpace.CompatibleMetric.amalgamate_isComplete`.
- `PaperLib.TopologicalSpace.CompatibleMetric.isGδ_stronglyRigidSet`,
  `PaperLib.TopologicalSpace.CompatibleMetric.mem_residual_stronglyRigidSet_of_dense`,
  `PaperLib.TopologicalSpace.CompatibleMetric.mem_residual_rigidSet_of_dense`.
-/

public section

open Filter Function Set TopologicalSpace Topology
open scoped ENNReal

namespace PaperLib.TopologicalSpace.CompatibleMetric

section DiscreteCeiling

variable {X : Type*} [TopologicalSpace X] [DiscreteTopology X]

/-- Ceiling discretization `x, y ↦ η * ⌈d x y / η⌉` of a compatible metric `d` on a discrete
space at scale `η > 0`. -/
@[expose] noncomputable def discreteCeiling (d : CompatibleMetric X) {η : ℝ} (hη : 0 < η) :
    CompatibleMetric X :=
  ofDiscrete (fun x y ↦ η * (Nat.ceil (d x y / η) : ℝ))
    (fun _ ↦ by simp)
    (fun x y h ↦ by
      have hceil0 : (Nat.ceil (d x y / η) : ℝ) = 0 := (mul_eq_zero.mp h).resolve_left hη.ne'
      have hceil : Nat.ceil (d x y / η) = 0 := by exact_mod_cast hceil0
      have hle : d x y / η ≤ 0 := Nat.ceil_eq_zero.mp hceil
      have hdle : d x y ≤ 0 := by
        by_contra! hpos
        exact hle.not_gt (div_pos hpos hη)
      exact d.eq_of_dist_eq_zero (le_antisymm hdle (d.dist_nonneg x y)))
    (fun x y ↦ by rw [d.dist_comm x y])
    (fun x y z ↦ by
      rw [← mul_add, mul_le_mul_iff_right₀ hη]
      norm_cast
      refine Nat.ceil_le.mpr ?_
      have hdiv : d x z / η ≤ d x y / η + d y z / η := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (d.dist_triangle x y z) hη.le
      have h1 : d x y / η ≤ (Nat.ceil (d x y / η) : ℝ) := Nat.le_ceil _
      have h2 : d y z / η ≤ (Nat.ceil (d y z / η) : ℝ) := Nat.le_ceil _
      push_cast
      linarith)
    (fun x ↦ ⟨η, hη, fun y hyx ↦ by
      have hpos : 0 < d x y / η := div_pos (d.dist_pos'.mpr hyx.symm) hη
      have h1 : (1 : ℝ) ≤ (Nat.ceil (d x y / η) : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr hpos
      nlinarith⟩)

/-- Pointwise evaluation of `PaperLib.TopologicalSpace.CompatibleMetric.discreteCeiling`. -/
@[simp]
lemma discreteCeiling_apply (d : CompatibleMetric X) {η : ℝ} (hη : 0 < η) (x y : X) :
    d.discreteCeiling hη x y = η * (Nat.ceil (d x y / η) : ℝ) :=
  rfl

/-- Every distance of `d.discreteCeiling hη` is a natural multiple of `η`. -/
theorem discreteCeiling_mem_nat_mul (d : CompatibleMetric X) {η : ℝ} (hη : 0 < η) (x y : X) :
    ∃ n : ℕ, d.discreteCeiling hη x y = η * n :=
  ⟨Nat.ceil (d x y / η), rfl⟩

/-- Every distance of `d.discreteCeiling hη` lies in the integer multiple lattice `η • ℤ`. -/
theorem discreteCeiling_mem_rangeSubset (d : CompatibleMetric X) {η : ℝ} (hη : 0 < η) :
    d.discreteCeiling hη ∈ rangeSubset X {r | ∃ z : ℤ, r = η * z} := by
  rw [mem_rangeSubset_iff]
  intro x y
  obtain ⟨n, hn⟩ := d.discreteCeiling_mem_nat_mul hη x y
  exact ⟨(n : ℤ), by simpa using hn⟩

/-- `d.discreteCeiling hη` lies within extended supremum distance `η` of `d`. -/
theorem edist_discreteCeiling_le (d : CompatibleMetric X) {η : ℝ} (hη : 0 < η) :
    edist d (d.discreteCeiling hη) ≤ ENNReal.ofReal η := by
  rw [edist_le_ofReal_iff hη.le]
  intro x y
  rw [discreteCeiling_apply]
  have hnonneg : 0 ≤ d x y / η := div_nonneg (d.dist_nonneg x y) hη.le
  have hlo : d x y / η ≤ (Nat.ceil (d x y / η) : ℝ) := Nat.le_ceil _
  have hhi : (Nat.ceil (d x y / η) : ℝ) < d x y / η + 1 := Nat.ceil_lt_add_one hnonneg
  have hmul_lo : d x y ≤ η * (Nat.ceil (d x y / η) : ℝ) := by
    calc
      d x y = η * (d x y / η) := by field_simp [hη.ne']
      _ ≤ η * (Nat.ceil (d x y / η) : ℝ) := mul_le_mul_of_nonneg_left hlo hη.le
  have hmul_hi : η * (Nat.ceil (d x y / η) : ℝ) < d x y + η := by
    calc
      η * (Nat.ceil (d x y / η) : ℝ) < η * (d x y / η + 1) := mul_lt_mul_of_pos_left hhi hη
      _ = d x y + η := by field_simp [hη.ne']
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmul_lo)]
  linarith

/-- Distinct points have distance at least `η` under `d.discreteCeiling hη`. -/
theorem le_discreteCeiling_of_ne (d : CompatibleMetric X) {η : ℝ} (hη : 0 < η)
    {x y : X} (hxy : x ≠ y) :
    η ≤ d.discreteCeiling hη x y := by
  rw [discreteCeiling_apply]
  have hpos : 0 < d x y / η := div_pos (d.dist_pos'.mpr hxy) hη
  have h1 : (1 : ℝ) ≤ (Nat.ceil (d x y / η) : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr hpos
  nlinarith

/-- `d.discreteCeiling hη` is uniformly discrete. -/
theorem isUniformlyDiscreteDist_discreteCeiling (d : CompatibleMetric X) {η : ℝ} (hη : 0 < η) :
    PaperLib.Metric.IsUniformlyDiscreteDist (d.discreteCeiling hη) :=
  ⟨η / 2, by positivity, fun _ _ hxy ↦
    lt_of_lt_of_le (by linarith) (d.le_discreteCeiling_of_ne hη hxy)⟩

end DiscreteCeiling

section ClopenPartitionAmalgamation

variable {X I : Type*}

private noncomputable def partitionIdx {B : I → Set X} (hBcov : (⋃ i, B i) = Set.univ)
    (x : X) : I :=
  (mem_iUnion.mp (hBcov ▸ mem_univ x)).choose

private lemma mem_partitionIdx {B : I → Set X} (hBcov : (⋃ i, B i) = Set.univ) (x : X) :
    x ∈ B (partitionIdx hBcov x) :=
  (mem_iUnion.mp (hBcov ▸ mem_univ x)).choose_spec

private lemma partitionIdx_eq_of_mem {B : I → Set X} (hBdisj : Pairwise (Disjoint on B))
    (hBcov : (⋃ i, B i) = Set.univ) {i : I} {x : X} (hx : x ∈ B i) :
    partitionIdx hBcov x = i := by
  by_contra hne
  exact Set.disjoint_left.mp (hBdisj hne) (mem_partitionIdx hBcov x) hx

private lemma pt_ne_of_ne {B : I → Set X} (hBdisj : Pairwise (Disjoint on B)) (p : ∀ i, B i)
    {i j : I} (hij : i ≠ j) :
    (⟨(p i : X), i, rfl⟩ : Set.range fun k ↦ (p k : X)) ≠ ⟨(p j : X), j, rfl⟩ := by
  intro heq
  have hval : (p i : X) = (p j : X) := congrArg Subtype.val heq
  exact Set.disjoint_left.mp (hBdisj hij) (p i).2 (hval ▸ (p j).2)

variable [TopologicalSpace X]

/-- Representatives `p i ∈ B i` of a pairwise disjoint open family form a discrete subspace. -/
theorem discreteTopology_range_of_clopen_partition {B : I → Set X}
    (hBo : ∀ i, IsOpen (B i)) (hBdisj : Pairwise (Disjoint on B)) (p : ∀ i, B i) :
    DiscreteTopology (Set.range fun i ↦ (p i : X)) := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨_, i, rfl⟩
  have hpre : (Subtype.val : Set.range (fun k ↦ (p k : X)) → X) ⁻¹' B i =
      {⟨(p i : X), i, rfl⟩} := by
    ext ⟨_, j, rfl⟩
    simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff]
    refine ⟨fun hji ↦ ?_, fun heq ↦ heq ▸ (p i).2⟩
    have hij : j = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hBdisj hne) (p j).2 hji
    subst hij
    rfl
  rw [← hpre]
  exact (hBo i).preimage continuous_subtype_val

private lemma subtype_mk_dist_eq {B : I → Set X} {e : ∀ i, CompatibleMetric (B i)}
    {i i' : I} (hi : i' = i) {x y : X} (hx : x ∈ B i) (hy : y ∈ B i)
    (hx' : x ∈ B i') (hy' : y ∈ B i') :
    e i' ⟨x, hx'⟩ ⟨y, hy'⟩ = e i ⟨x, hx⟩ ⟨y, hy⟩ := by
  subst hi
  rfl

private lemma amalgamate_cross_eq {B : I → Set X} {p : ∀ i, B i}
    {e : ∀ i, CompatibleMetric (B i)} {h : CompatibleMetric (Set.range fun i ↦ (p i : X))}
    {i i' j j' : I} (hi : i' = i) (hj : j' = j) {x y : X}
    (hx : x ∈ B i) (hy : y ∈ B j) (hx' : x ∈ B i') (hy' : y ∈ B j') :
    e i' ⟨x, hx'⟩ (p i') + h ⟨(p i' : X), i', rfl⟩ ⟨(p j' : X), j', rfl⟩ +
        e j' (p j') ⟨y, hy'⟩ =
      e i ⟨x, hx⟩ (p i) + h ⟨(p i : X), i, rfl⟩ ⟨(p j : X), j, rfl⟩ + e j (p j) ⟨y, hy⟩ := by
  subst hi
  subst hj
  rfl

private noncomputable def amalgamateDist {B : I → Set X} (hBcov : (⋃ i, B i) = Set.univ)
    (p : ∀ i, B i) (e : ∀ i, CompatibleMetric (B i))
    (h : CompatibleMetric (Set.range fun i ↦ (p i : X))) (x y : X) : ℝ := by
  classical
  let i := partitionIdx hBcov x
  let j := partitionIdx hBcov y
  exact if hij : i = j then
    e i ⟨x, mem_partitionIdx hBcov x⟩ ⟨y, hij ▸ mem_partitionIdx hBcov y⟩
  else
    e i ⟨x, mem_partitionIdx hBcov x⟩ (p i) +
      h ⟨(p i : X), i, rfl⟩ ⟨(p j : X), j, rfl⟩ +
      e j (p j) ⟨y, mem_partitionIdx hBcov y⟩

private lemma amalgamateDist_mem {B : I → Set X} (hBdisj : Pairwise (Disjoint on B))
    (hBcov : (⋃ i, B i) = Set.univ) (p : ∀ i, B i) (e : ∀ i, CompatibleMetric (B i))
    (h : CompatibleMetric (Set.range fun i ↦ (p i : X))) {i : I} (x y : B i) :
    amalgamateDist hBcov p e h x y = e i x y := by
  classical
  have hi : partitionIdx hBcov x.1 = i := partitionIdx_eq_of_mem hBdisj hBcov x.2
  have hj : partitionIdx hBcov y.1 = i := partitionIdx_eq_of_mem hBdisj hBcov y.2
  simp only [amalgamateDist]
  rw [dite_eq_left (hi.trans hj.symm)]
  exact subtype_mk_dist_eq hi x.2 y.2 (mem_partitionIdx hBcov x.1) _

private lemma amalgamateDist_ne {B : I → Set X} (hBdisj : Pairwise (Disjoint on B))
    (hBcov : (⋃ i, B i) = Set.univ) (p : ∀ i, B i) (e : ∀ i, CompatibleMetric (B i))
    (h : CompatibleMetric (Set.range fun i ↦ (p i : X))) {i j : I} (hij : i ≠ j)
    (x : B i) (y : B j) :
    amalgamateDist hBcov p e h x y =
      e i x (p i) + h ⟨(p i : X), i, rfl⟩ ⟨(p j : X), j, rfl⟩ + e j (p j) y := by
  classical
  have hi : partitionIdx hBcov x.1 = i := partitionIdx_eq_of_mem hBdisj hBcov x.2
  have hj : partitionIdx hBcov y.1 = j := partitionIdx_eq_of_mem hBdisj hBcov y.2
  simp only [amalgamateDist]
  have hneq : partitionIdx hBcov x.1 ≠ partitionIdx hBcov y.1 := by
    rw [hi, hj]
    exact hij
  rw [dite_eq_right hneq]
  exact amalgamate_cross_eq hi hj x.2 y.2 (mem_partitionIdx hBcov x.1)
    (mem_partitionIdx hBcov y.1)

private lemma amalgamateDist_triangle_aux {B : I → Set X} (hBdisj : Pairwise (Disjoint on B))
    (hBcov : (⋃ i, B i) = Set.univ) (p : ∀ i, B i) (e : ∀ i, CompatibleMetric (B i))
    (h : CompatibleMetric (Set.range fun i ↦ (p i : X)))
    {i j k : I} (x : B i) (y : B j) (z : B k) :
    amalgamateDist hBcov p e h x z ≤
      amalgamateDist hBcov p e h x y + amalgamateDist hBcov p e h y z := by
  by_cases hij : i = j <;> by_cases hjk : j = k
  · subst hij; subst hjk
    simp only [amalgamateDist_mem hBdisj hBcov]
    exact (e i).dist_triangle x y z
  · subst hij
    have hik : i ≠ k := hjk
    simp only [amalgamateDist_mem hBdisj hBcov, amalgamateDist_ne hBdisj hBcov _ _ _ hik]
    linarith [(e i).dist_triangle x y (p i)]
  · subst hjk
    have hij' : i ≠ j := hij
    simp only [amalgamateDist_mem hBdisj hBcov, amalgamateDist_ne hBdisj hBcov _ _ _ hij']
    linarith [(e j).dist_triangle (p j) y z]
  · by_cases hik : i = k
    · subst hik
      simp only [amalgamateDist_mem hBdisj hBcov, amalgamateDist_ne hBdisj hBcov _ _ _ hij,
        amalgamateDist_ne hBdisj hBcov _ _ _ hjk]
      have he1 : 0 ≤ h ⟨(p i : X), i, rfl⟩ ⟨(p j : X), j, rfl⟩ :=
        h.dist_nonneg _ _
      have he2 : 0 ≤ h ⟨(p j : X), j, rfl⟩ ⟨(p i : X), i, rfl⟩ :=
        h.dist_nonneg _ _
      have he3 : 0 ≤ e j (p j) y := (e j).dist_nonneg _ _
      have he4 : 0 ≤ e j y (p j) := (e j).dist_nonneg _ _
      linarith [(e i).dist_triangle x (p i) z]
    · simp only [amalgamateDist_ne hBdisj hBcov _ _ _ hik,
        amalgamateDist_ne hBdisj hBcov _ _ _ hij,
        amalgamateDist_ne hBdisj hBcov _ _ _ hjk]
      have he1 : 0 ≤ e j (p j) y := (e j).dist_nonneg _ _
      have he2 : 0 ≤ e j y (p j) := (e j).dist_nonneg _ _
      linarith [h.dist_triangle ⟨(p i : X), i, rfl⟩ ⟨(p j : X), j, rfl⟩ ⟨(p k : X), k, rfl⟩]

/-- Clopen-partition amalgamation of compatible metrics `(e i)` on clopen pieces `(B i)` along a
compatible metric `h` on the basepoint subspace `Set.range (fun i ↦ (p i : X))`. -/
noncomputable def amalgamate {B : I → Set X}
    (hBc : ∀ i, IsClopen (B i)) (hBdisj : Pairwise (Disjoint on B))
    (hBcov : (⋃ i, B i) = Set.univ) (p : ∀ i, B i)
    (e : ∀ i, CompatibleMetric (B i))
    (h : CompatibleMetric (Set.range fun i ↦ (p i : X))) :
    CompatibleMetric X where
  dist := amalgamateDist hBcov p e h
  dist_self x := by
    let i := partitionIdx hBcov x
    let x' : B i := ⟨x, mem_partitionIdx hBcov x⟩
    change amalgamateDist hBcov p e h x'.1 x'.1 = 0
    rw [amalgamateDist_mem hBdisj hBcov]
    exact (e i).dist_self x'
  eq_of_dist_eq_zero x y hxy := by
    let i := partitionIdx hBcov x
    let j := partitionIdx hBcov y
    let x' : B i := ⟨x, mem_partitionIdx hBcov x⟩
    let y' : B j := ⟨y, mem_partitionIdx hBcov y⟩
    change amalgamateDist hBcov p e h x'.1 y'.1 = 0 at hxy
    by_cases hij : i = j
    · let y'' : B i := ⟨y, hij ▸ y'.2⟩
      change amalgamateDist hBcov p e h x'.1 y''.1 = 0 at hxy
      rw [amalgamateDist_mem hBdisj hBcov] at hxy
      exact congrArg Subtype.val ((e i).eq_of_dist_eq_zero hxy)
    · rw [amalgamateDist_ne hBdisj hBcov _ _ _ hij] at hxy
      have hpos : 0 < h ⟨(p i : X), i, rfl⟩ ⟨(p j : X), j, rfl⟩ :=
        h.dist_pos'.mpr (pt_ne_of_ne hBdisj p hij)
      have hx0 : 0 ≤ e i x' (p i) := (e i).dist_nonneg _ _
      have hy0 : 0 ≤ e j (p j) y' := (e j).dist_nonneg _ _
      linarith
  dist_comm x y := by
    let i := partitionIdx hBcov x
    let j := partitionIdx hBcov y
    let x' : B i := ⟨x, mem_partitionIdx hBcov x⟩
    let y' : B j := ⟨y, mem_partitionIdx hBcov y⟩
    change amalgamateDist hBcov p e h x'.1 y'.1 = amalgamateDist hBcov p e h y'.1 x'.1
    by_cases hij : i = j
    · let y'' : B i := ⟨y, hij ▸ y'.2⟩
      change amalgamateDist hBcov p e h x'.1 y''.1 = amalgamateDist hBcov p e h y''.1 x'.1
      simp only [amalgamateDist_mem hBdisj hBcov, (e i).dist_comm]
    · simp only [amalgamateDist_ne hBdisj hBcov _ _ _ hij,
        amalgamateDist_ne hBdisj hBcov _ _ _ (Ne.symm hij), (e i).dist_comm, (e j).dist_comm,
        h.dist_comm]
      ring
  dist_triangle x y z :=
    amalgamateDist_triangle_aux hBdisj hBcov p e h
      ⟨x, mem_partitionIdx hBcov x⟩ ⟨y, mem_partitionIdx hBcov y⟩ ⟨z, mem_partitionIdx hBcov z⟩
  isOpen_iff s := by
    refine ⟨fun hs x hx ↦ ?_, fun hopen ↦ ?_⟩
    · let i := partitionIdx hBcov x
      let x' : B i := ⟨x, mem_partitionIdx hBcov x⟩
      have hsub_open : IsOpen ((Subtype.val : B i → X) ⁻¹' s) :=
        hs.preimage continuous_subtype_val
      obtain ⟨ε₁, hε₁, hball⟩ := ((e i).isOpen_iff _).mp hsub_open x' hx
      have _ : DiscreteTopology (Set.range fun k ↦ (p k : X)) :=
        discreteTopology_range_of_clopen_partition (fun k ↦ (hBc k).isOpen) hBdisj p
      obtain ⟨δ, hδ, hpt⟩ := (h.isOpen_iff {⟨(p i : X), i, rfl⟩}).mp (isOpen_discrete _)
        ⟨(p i : X), i, rfl⟩ (mem_singleton _)
      refine ⟨min ε₁ δ, lt_min hε₁ hδ, fun y hy ↦ ?_⟩
      let j := partitionIdx hBcov y
      let y' : B j := ⟨y, mem_partitionIdx hBcov y⟩
      change amalgamateDist hBcov p e h x'.1 y'.1 < min ε₁ δ at hy
      by_cases hij : i = j
      · let y'' : B i := ⟨y, hij ▸ y'.2⟩
        change amalgamateDist hBcov p e h x'.1 y''.1 < min ε₁ δ at hy
        rw [amalgamateDist_mem hBdisj hBcov] at hy
        exact hball y'' (hy.trans_le (min_le_left ε₁ δ))
      · rw [amalgamateDist_ne hBdisj hBcov _ _ _ hij] at hy
        have hx0 : 0 ≤ e i x' (p i) := (e i).dist_nonneg _ _
        have hy0 : 0 ≤ e j (p j) y' := (e j).dist_nonneg _ _
        have hlt : h ⟨(p i : X), i, rfl⟩ ⟨(p j : X), j, rfl⟩ < δ := by
          linarith [min_le_right ε₁ δ]
        have heq := mem_singleton_iff.mp (hpt _ hlt)
        exact (pt_ne_of_ne hBdisj p hij heq.symm).elim
    · have hpiece : ∀ i : I, IsOpen (s ∩ B i) := by
        intro i
        have hpre_open : IsOpen ((Subtype.val : B i → X) ⁻¹' s) := by
          rw [(e i).isOpen_iff]
          intro x' hx'
          obtain ⟨ε, hε, hball⟩ := hopen x'.1 hx'
          refine ⟨ε, hε, fun y' hy' ↦ hball y'.1 ?_⟩
          rw [amalgamateDist_mem hBdisj hBcov]
          exact hy'
        have himg : (Subtype.val : B i → X) '' ((Subtype.val : B i → X) ⁻¹' s) = s ∩ B i := by
          ext z
          simp [and_comm]
        rw [← himg]
        exact (hBc i).isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hpre_open
      have hunion : s = ⋃ i, s ∩ B i := by
        rw [← inter_iUnion, hBcov, inter_univ]
      rw [hunion]
      exact isOpen_iUnion hpiece

/-- On each partition piece `B i`, `amalgamate` agrees with `e i`. -/
@[simp]
theorem amalgamate_apply_mem {B : I → Set X}
    (hBc : ∀ i, IsClopen (B i)) (hBdisj : Pairwise (Disjoint on B))
    (hBcov : (⋃ i, B i) = Set.univ) (p : ∀ i, B i)
    (e : ∀ i, CompatibleMetric (B i))
    (h : CompatibleMetric (Set.range fun i ↦ (p i : X)))
    {i : I} (x y : B i) :
    amalgamate hBc hBdisj hBcov p e h x y = e i x y :=
  amalgamateDist_mem hBdisj hBcov p e h x y

/-- Across distinct partition pieces `i ≠ j`, `amalgamate` evaluates via the basepoints `p i` and
`p j` and the transversal metric `h`. -/
theorem amalgamate_apply_ne {B : I → Set X}
    (hBc : ∀ i, IsClopen (B i)) (hBdisj : Pairwise (Disjoint on B))
    (hBcov : (⋃ i, B i) = Set.univ) (p : ∀ i, B i)
    (e : ∀ i, CompatibleMetric (B i))
    (h : CompatibleMetric (Set.range fun i ↦ (p i : X)))
    {i j : I} (hij : i ≠ j) (x : B i) (y : B j) :
    amalgamate hBc hBdisj hBcov p e h x y =
      e i x (p i) + h ⟨(p i : X), i, rfl⟩ ⟨(p j : X), j, rfl⟩ + e j (p j) y :=
  amalgamateDist_ne hBdisj hBcov p e h hij x y

/-- Extended supremum distance bound for `amalgamate` from pointwise diameter bounds `≤ ε` (`0 ≤ ε`)
on each piece `B i` in both `d` and `e i`. -/
theorem amalgamate_edist_le_of_forall_dist_le {B : I → Set X}
    (hBc : ∀ i, IsClopen (B i)) (hBdisj : Pairwise (Disjoint on B))
    (hBcov : (⋃ i, B i) = Set.univ) (p : ∀ i, B i)
    (e : ∀ i, CompatibleMetric (B i))
    (h : CompatibleMetric (Set.range fun i ↦ (p i : X)))
    (d : CompatibleMetric X) {ε : ℝ} (hε : 0 ≤ ε)
    (hd : ∀ i, ∀ x y : B i, d x y ≤ ε) (he : ∀ i, ∀ x y : B i, e i x y ≤ ε) :
    edist (amalgamate hBc hBdisj hBcov p e h) d ≤
      ENNReal.ofReal (4 * ε) + edist (d.restrict (Set.range fun i ↦ (p i : X))) h := by
  let a := amalgamate hBc hBdisj hBcov p e h
  let P := Set.range fun i ↦ (p i : X)
  rw [edist_eq_supEDist, supEDist_def]
  refine iSup_le fun ⟨x, y⟩ ↦ ?_
  let i := partitionIdx hBcov x
  let j := partitionIdx hBcov y
  let x' : B i := ⟨x, mem_partitionIdx hBcov x⟩
  let y' : B j := ⟨y, mem_partitionIdx hBcov y⟩
  change ENNReal.ofReal |a x'.1 y'.1 - d x'.1 y'.1| ≤
    ENNReal.ofReal (4 * ε) + edist (d.restrict P) h
  by_cases hij : i = j
  · let y'' : B i := ⟨y, hij ▸ y'.2⟩
    have ha : a x'.1 y''.1 = e i x' y'' := amalgamate_apply_mem hBc hBdisj hBcov p e h x' y''
    have hdiff : |a x'.1 y''.1 - d x'.1 y''.1| ≤ 4 * ε := by
      have ha0 : 0 ≤ a x'.1 y''.1 := a.dist_nonneg _ _
      have hd0 : 0 ≤ d x'.1 y''.1 := d.dist_nonneg _ _
      have hae : a x'.1 y''.1 ≤ ε := ha ▸ he i x' y''
      have hde : d x'.1 y''.1 ≤ ε := hd i x' y''
      rw [abs_le]
      constructor <;> linarith
    exact (ENNReal.ofReal_le_ofReal hdiff).trans le_self_add
  · have ha : a x'.1 y'.1 =
        e i x' (p i) + h ⟨(p i : X), i, rfl⟩ ⟨(p j : X), j, rfl⟩ + e j (p j) y' :=
      amalgamate_apply_ne hBc hBdisj hBcov p e h hij x' y'
    have hd_tri : |d x'.1 y'.1 - d (p i).1 (p j).1| ≤ 2 * ε := by
      have h1 : d x'.1 y'.1 - d (p i).1 (p j).1 ≤ d x'.1 (p i).1 + d (p j).1 y'.1 := by
        have ht1 := d.dist_triangle x'.1 (p i).1 y'.1
        have ht2 := d.dist_triangle (p i).1 (p j).1 y'.1
        linarith [d.dist_comm (p j).1 y'.1]
      have h2 : -(d x'.1 (p i).1 + d (p j).1 y'.1) ≤ d x'.1 y'.1 - d (p i).1 (p j).1 := by
        have ht1 := d.dist_triangle (p i).1 x'.1 y'.1
        have ht2 := d.dist_triangle (p i).1 y'.1 (p j).1
        linarith [d.dist_comm x'.1 (p i).1, d.dist_comm y'.1 (p j).1]
      have hb1 : d x'.1 (p i).1 ≤ ε := hd i x' (p i)
      have hb2 : d (p j).1 y'.1 ≤ ε := hd j (p j) y'
      rw [abs_le]
      constructor <;> linarith
    let pi : P := ⟨(p i : X), i, rfl⟩
    let pj : P := ⟨(p j : X), j, rfl⟩
    have hreal : |a x'.1 y'.1 - d x'.1 y'.1| ≤
        4 * ε + |d.restrict P pi pj - h pi pj| := by
      have he1 : e i x' (p i) ≤ ε := he i x' (p i)
      have he2 : e j (p j) y' ≤ ε := he j (p j) y'
      have he1_0 : 0 ≤ e i x' (p i) := (e i).dist_nonneg _ _
      have he2_0 : 0 ≤ e j (p j) y' := (e j).dist_nonneg _ _
      have hdh : |h pi pj - d.restrict P pi pj| = |d.restrict P pi pj - h pi pj| :=
        abs_sub_comm _ _
      have hpt : d.restrict P pi pj = d (p i).1 (p j).1 := rfl
      have htri_d := abs_le.mp hd_tri
      have htri_h := abs_le.mp (le_of_eq hdh)
      rw [ha, abs_le]
      constructor <;> linarith
    calc
      ENNReal.ofReal |a x'.1 y'.1 - d x'.1 y'.1|
          ≤ ENNReal.ofReal (4 * ε + |d.restrict P pi pj - h pi pj|) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (4 * ε) + ENNReal.ofReal |d.restrict P pi pj - h pi pj| :=
        ENNReal.ofReal_add (by linarith) (abs_nonneg _)
      _ ≤ ENNReal.ofReal (4 * ε) + edist (d.restrict P) h := by
        gcongr
        rw [edist_eq_supEDist, supEDist_def]
        exact le_iSup (fun q : P × P ↦ ENNReal.ofReal |d.restrict P q.1 q.2 - h q.1 q.2|)
          (pi, pj)

/-- Extended supremum distance bound for `amalgamate` via diameter bounds on `d`-bounded pieces
`B i` and `(e i)`-bounded spaces `B i`. -/
theorem amalgamate_edist_le {B : I → Set X}
    (hBc : ∀ i, IsClopen (B i)) (hBdisj : Pairwise (Disjoint on B))
    (hBcov : (⋃ i, B i) = Set.univ) (p : ∀ i, B i)
    (e : ∀ i, CompatibleMetric (B i))
    (h : CompatibleMetric (Set.range fun i ↦ (p i : X)))
    (d : CompatibleMetric X) {ε : ℝ} (hε : 0 ≤ ε)
    (hbd : ∀ i, d.IsBounded (B i) ∧ d.diam (B i) ≤ ε ∧
      (e i).IsBounded Set.univ ∧ (e i).diam Set.univ ≤ ε) :
    edist (amalgamate hBc hBdisj hBcov p e h) d ≤
      ENNReal.ofReal (4 * ε) + edist (d.restrict (Set.range fun i ↦ (p i : X))) h := by
  refine amalgamate_edist_le_of_forall_dist_le hBc hBdisj hBcov p e h d hε ?_ ?_
  · intro i x y
    exact (d.dist_le_diam_of_mem (hbd i).1 x.2 y.2).trans (hbd i).2.1
  · intro i x y
    exact ((e i).dist_le_diam_of_mem (hbd i).2.2.1 (mem_univ x) (mem_univ y)).trans (hbd i).2.2.2

private lemma tendsto_of_cauchy_in_piece {s : Set X}
    (ei : CompatibleMetric s) (hei : ei.IsComplete) (v : ℕ → s)
    (hv : ∀ ε > 0, ∃ M : ℕ, ∀ k₁ k₂, M ≤ k₁ → M ≤ k₂ → ei (v k₁) (v k₂) < ε) :
    ∃ z : s, Tendsto (fun k ↦ (v k : X)) atTop (𝓝 (z : X)) := by
  let _ : MetricSpace s := ei.toMetricSpace
  have hv_cauchy : CauchySeq v := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨M, hM⟩ := hv ε hε
    exact ⟨M, fun k₁ hk₁ k₂ hk₂ ↦ by simpa only [ei.toMetricSpace_dist] using hM k₁ k₂ hk₁ hk₂⟩
  have _ : CompleteSpace s := (isComplete_iff ei).mp hei
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  exact ⟨z, continuous_subtype_val.continuousAt.tendsto.comp hz⟩

/-- Completeness of `amalgamate`: if `h` is uniformly discrete and every piece metric `e i` is
complete, then `amalgamate` is complete. -/
theorem amalgamate_isComplete {B : I → Set X}
    (hBc : ∀ i, IsClopen (B i)) (hBdisj : Pairwise (Disjoint on B))
    (hBcov : (⋃ i, B i) = Set.univ) (p : ∀ i, B i)
    (e : ∀ i, CompatibleMetric (B i))
    (h : CompatibleMetric (Set.range fun i ↦ (p i : X)))
    (hh : PaperLib.Metric.IsUniformlyDiscreteDist h) (he : ∀ i, (e i).IsComplete) :
    (amalgamate hBc hBdisj hBcov p e h).IsComplete := by
  rw [isComplete_iff]
  let a := amalgamate hBc hBdisj hBcov p e h
  let _ : MetricSpace X := a.toMetricSpace
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨c, hc, hsep⟩ := (PaperLib.Metric.isUniformlyDiscreteDist_iff).mp hh
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu c hc
  let i := partitionIdx hBcov (u N)
  have hmem : ∀ n, N ≤ n → u n ∈ B i := by
    intro n hn
    by_contra hnot
    let j := partitionIdx hBcov (u n)
    have hij : i ≠ j := fun heq ↦ hnot (heq ▸ mem_partitionIdx hBcov (u n))
    have hlt : a (u N) (u n) < c := hN N le_rfl n hn
    have heval : a (u N) (u n) =
        e i ⟨u N, mem_partitionIdx hBcov (u N)⟩ (p i) +
          h ⟨(p i : X), i, rfl⟩ ⟨(p j : X), j, rfl⟩ +
          e j (p j) ⟨u n, mem_partitionIdx hBcov (u n)⟩ :=
      amalgamate_apply_ne hBc hBdisj hBcov p e h hij
        ⟨u N, mem_partitionIdx hBcov (u N)⟩ ⟨u n, mem_partitionIdx hBcov (u n)⟩
    have hpt : c < h ⟨(p i : X), i, rfl⟩ ⟨(p j : X), j, rfl⟩ :=
      hsep (pt_ne_of_ne hBdisj p hij)
    have h01 : 0 ≤ e i ⟨u N, mem_partitionIdx hBcov (u N)⟩ (p i) := (e i).dist_nonneg _ _
    have h02 : 0 ≤ e j (p j) ⟨u n, mem_partitionIdx hBcov (u n)⟩ := (e j).dist_nonneg _ _
    linarith
  let v : ℕ → B i := fun k ↦ ⟨u (N + k), hmem (N + k) (Nat.le_add_right N k)⟩
  obtain ⟨z, hz_sub⟩ := tendsto_of_cauchy_in_piece (e i) (he i) v fun ε hε ↦ by
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨M, fun k₁ k₂ hk₁ hk₂ ↦ ?_⟩
    rw [← amalgamate_apply_mem hBc hBdisj hBcov p e h (v k₁) (v k₂)]
    exact hM (N + k₁) (by omega) (N + k₂) (by omega)
  refine ⟨z.1, (tendsto_add_atTop_iff_nat N).mp ?_⟩
  simpa only [v, Nat.add_comm N] using hz_sub

end ClopenPartitionAmalgamation

section StronglyRigidGDelta

/-- For any $\sigma$-compact metrizable space `X`, the set of strongly rigid compatible metrics on
`X` is a $G_\delta$ subset of `(CompatibleMetric X, supEDist)`. -/
theorem isGδ_stronglyRigidSet (X : Type*) [TopologicalSpace X]
    [SigmaCompactSpace X] [MetrizableSpace X] :
    IsGδ (stronglyRigidSet X) := by
  let Y := (X × X) × (X × X)
  let M : Set Y :=
    {q : Y | q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ ({q.1.1, q.1.2} : Set X) ≠ {q.2.1, q.2.2}}
  have hMcompl : Mᶜ =
      {q : Y | q.1.1 = q.1.2} ∪ {q : Y | q.2.1 = q.2.2} ∪
        ({q : Y | q.1.1 = q.2.1 ∧ q.1.2 = q.2.2} ∪ {q : Y | q.1.1 = q.2.2 ∧ q.1.2 = q.2.1}) := by
    ext ⟨⟨x, y⟩, ⟨u, v⟩⟩
    simp only [M, mem_compl_iff, mem_ofPred_eq, mem_union, not_and, not_not]
    constructor
    · intro h
      by_cases hxy : x = y
      · exact Or.inl (Or.inl hxy)
      · by_cases huv : u = v
        · exact Or.inl (Or.inr huv)
        · have hpair : ({x, y} : Set X) = {u, v} := h hxy huv
          have hx : x ∈ ({u, v} : Set X) := hpair ▸ (by simp)
          have hy : y ∈ ({u, v} : Set X) := hpair ▸ (by simp)
          rcases hx with rfl | rfl
          · rcases hy with hyu | hyv
            · exact (hxy hyu.symm).elim
            · exact Or.inr (Or.inl ⟨rfl, hyv⟩)
          · rcases hy with hyu | hyv
            · exact Or.inr (Or.inr ⟨rfl, hyu⟩)
            · exact (hxy hyv.symm).elim
    · rintro ((hxy | huv) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) h1 h2
      · exact (h1 hxy).elim
      · exact (h2 huv).elim
      · rfl
      · exact Set.pair_comm _ _
  have hMopen : IsOpen M := by
    rw [← isClosed_compl_iff, hMcompl]
    refine ((isClosed_eq (by fun_prop) (by fun_prop)).union
      (isClosed_eq (by fun_prop) (by fun_prop))).union ?_
    exact ((isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_eq (by fun_prop) (by fun_prop))).union
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter
        (isClosed_eq (by fun_prop) (by fun_prop)))
  let mY : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨F, hFc, hFsub, hFunion, _⟩ := @IsOpen.exists_iUnion_isClosed Y mY.toPseudoEMetricSpace M
    hMopen
  let C : ℕ × ℕ → Set Y := fun p ↦ F p.1 ∩ compactCovering Y p.2
  have hCcomp : ∀ p : ℕ × ℕ, IsCompact (C p) := fun p ↦
    (isCompact_compactCovering Y p.2).inter_left (hFc p.1)
  have hCsub : ∀ p : ℕ × ℕ, C p ⊆ M := fun p ↦ inter_subset_left.trans (hFsub p.1)
  have hCunion : ⋃ p : ℕ × ℕ, C p = M := by
    ext q
    simp only [C, mem_iUnion, mem_inter_iff]
    refine ⟨fun ⟨p, hqF, _⟩ ↦ hFunion ▸ mem_iUnion.mpr ⟨p.1, hqF⟩, fun hqM ↦ ?_⟩
    obtain ⟨m, hm⟩ := mem_iUnion.mp (hFunion ▸ hqM)
    obtain ⟨k, hk⟩ := mem_iUnion.mp ((iUnion_compactCovering Y).symm ▸ mem_univ q)
    exact ⟨(m, k), hm, hk⟩
  let E : ℕ × ℕ → Set (CompatibleMetric X) :=
    fun p ↦ {d | ∃ q ∈ C p, d q.1.1 q.1.2 = d q.2.1 q.2.2}
  have hEclosed : ∀ p : ℕ × ℕ, IsClosed (E p) := by
    intro p
    refine _root_.IsSeqClosed.isClosed fun e d he hed ↦ ?_
    choose q hqC hqeq using he
    obtain ⟨a, haC, φ, hφ, hqa⟩ := (hCcomp p).isSeqCompact hqC
    have hd1 : Tendsto (fun k ↦ e (φ k) (q (φ k)).1.1 (q (φ k)).1.2) atTop
        (𝓝 (d a.1.1 a.1.2)) :=
      tendsto_apply_of_tendsto (hed.comp hφ.tendsto_atTop)
        (continuous_fst.continuousAt.comp continuous_fst.continuousAt |>.tendsto.comp hqa)
        (continuous_snd.continuousAt.comp continuous_fst.continuousAt |>.tendsto.comp hqa)
    have hd2 : Tendsto (fun k ↦ e (φ k) (q (φ k)).2.1 (q (φ k)).2.2) atTop
        (𝓝 (d a.2.1 a.2.2)) :=
      tendsto_apply_of_tendsto (hed.comp hφ.tendsto_atTop)
        (continuous_fst.continuousAt.comp continuous_snd.continuousAt |>.tendsto.comp hqa)
        (continuous_snd.continuousAt.comp continuous_snd.continuousAt |>.tendsto.comp hqa)
    have heq_seq : (fun k ↦ e (φ k) (q (φ k)).1.1 (q (φ k)).1.2) =
        (fun k ↦ e (φ k) (q (φ k)).2.1 (q (φ k)).2.2) :=
      funext fun k ↦ hqeq (φ k)
    exact ⟨a, haC, tendsto_nhds_unique hd1 (heq_seq ▸ hd2)⟩
  have hsr_eq : stronglyRigidSet X = ⋂ p : ℕ × ℕ, (E p)ᶜ := by
    ext d
    simp only [mem_stronglyRigidSet_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq, E]
    refine ⟨fun hsr p ⟨q, hqC, hqeq⟩ ↦ ?_, fun hnot x y u v heq hne ↦ ?_⟩
    · have hqM : q ∈ M := hCsub p hqC
      exact hqM.2.2 (hsr hqeq (d.dist_pos'.mpr hqM.1).ne')
    · by_contra hpair
      have hxy : x ≠ y := fun h ↦ hne (h ▸ d.dist_self x)
      have huv : u ≠ v := fun h ↦ hne (heq.trans (h ▸ d.dist_self u))
      have hqM : ((x, y), (u, v)) ∈ M := ⟨hxy, huv, hpair⟩
      obtain ⟨p, hp⟩ := mem_iUnion.mp (hCunion.symm ▸ hqM)
      exact hnot p ⟨((x, y), (u, v)), hp, heq⟩
  rw [hsr_eq]
  exact IsGδ.iInter_of_isOpen fun p ↦ (hEclosed p).isOpen_compl

/-- If `stronglyRigidSet X` is dense in `(CompatibleMetric X, supEDist)` for a $\sigma$-compact
metrizable space `X`, then `stronglyRigidSet X` is residual (comeagre). -/
theorem mem_residual_stronglyRigidSet_of_dense (X : Type*) [TopologicalSpace X]
    [SigmaCompactSpace X] [MetrizableSpace X] (hdense : Dense (stronglyRigidSet X)) :
    stronglyRigidSet X ∈ residual (CompatibleMetric X) :=
  residual_of_dense_Gδ (isGδ_stronglyRigidSet X) hdense

/-- If `X` has at least three distinct points and `stronglyRigidSet X` is dense in
`(CompatibleMetric X, supEDist)` for a $\sigma$-compact metrizable space `X`, then `rigidSet X`
is residual (comeagre). -/
theorem mem_residual_rigidSet_of_dense (X : Type*) [TopologicalSpace X]
    [SigmaCompactSpace X] [MetrizableSpace X]
    (h3 : ∃ x y z : X, x ≠ y ∧ x ≠ z ∧ y ≠ z) (hdense : Dense (stronglyRigidSet X)) :
    rigidSet X ∈ residual (CompatibleMetric X) :=
  Filter.mem_of_superset (mem_residual_stronglyRigidSet_of_dense X hdense) fun d hd ↦
    PaperLib.Metric.isRigid_of_isStronglyRigid hd (fun _ _ h ↦ d.eq_of_dist_eq_zero h) h3

end StronglyRigidGDelta

end PaperLib.TopologicalSpace.CompatibleMetric
