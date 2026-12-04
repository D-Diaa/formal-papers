module

public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.Topology.Instances.CantorSpace

/-!
# Reciprocal First-Difference Ultrametric and Cylinder Diameters on Sequence Spaces

This module extends `Mathlib.Topology.MetricSpace.PiNat` and
`TauCeti.Topology.Instances.CantorSpace` with the reciprocal first-difference ultrametric on
sequence spaces `ℕ → A`, exact diameters and extended diameters of cylinders and word cylinders
under both the dyadic ultrametric `PiNat.metricSpace` and `PiNat.invFirstDiffMetricSpace`, the
topological basis of word cylinders, and the cylinder characterization of continuity at a point:

1. **Reciprocal first-difference ultrametric**: `PiNat.invFirstDiffDist`, defined by `0` on the
   diagonal and `(firstDiff x y + 1)⁻¹` off the diagonal, together with its symmetry, `[0, 1]`
   bounds, ultrametric inequality, cylinder-ball equivalence, prefix agreement below
   `(m + 1)⁻¹`, non-vacuity and unshifted-reciprocal sharpness witnesses on `ℕ → Bool`, and the
   complete bounded ultrametric space structure `PiNat.invFirstDiffMetricSpace` whose topology is
   definitionally the product topology of discrete `A`.
2. **Exact cylinder diameters**: `PiNat.firstDiff_prependWord_const`, exact diameters and extended
   diameters of `wordCylinder w` and `cylinder x n` under both `PiNat.metricSpace`
   (`(1 / 2) ^ |w|` and `(2⁻¹) ^ |w|`) and `PiNat.invFirstDiffMetricSpace` (`(|w| + 1)⁻¹`),
   together with subsingleton degeneracy witnesses.
3. **Word-cylinder basis and pointwise continuity**: `PiNat.isTopologicalBasis_wordCylinder` and
   `PiNat.continuousAt_iff_cylinder`.

## Main declarations

- `PiNat.invFirstDiffDist`, `PiNat.invFirstDiffDist_def`, `PiNat.invFirstDiffDist_self`,
  `PiNat.invFirstDiffDist_of_ne`, `PiNat.invFirstDiffDist_comm`, `PiNat.invFirstDiffDist_nonneg`,
  `PiNat.invFirstDiffDist_le_one`, `PiNat.invFirstDiffDist_eq_zero_iff`,
  `PiNat.invFirstDiffDist_ultrametric`, `PiNat.invFirstDiffDist_triangle`,
  `PiNat.mem_cylinder_iff_invFirstDiffDist_le`, `PiNat.apply_eq_of_invFirstDiffDist_lt`,
  `PiNat.exists_ne_invFirstDiffDist_eq_one`, `PiNat.exists_ne_firstDiff_inv_eq_zero`.
- `PiNat.isOpen_iff_invFirstDiffDist`, `PiNat.invFirstDiffMetricSpace`,
  `PiNat.invFirstDiffMetricSpace_def`, `PiNat.invFirstDiffMetricSpace_dist_eq`,
  `PiNat.topologicalSpace_invFirstDiffMetricSpace_eq`,
  `PiNat.isUltrametricDist_invFirstDiffMetricSpace`,
  `PiNat.completeSpace_invFirstDiffMetricSpace`, `PiNat.boundedSpace_invFirstDiffMetricSpace`,
  `PiNat.boundedSpace_piNatMetricSpace`.
- `PiNat.firstDiff_prependWord_const`, `PiNat.diam_wordCylinder_piNatMetricSpace`,
  `PiNat.ediam_wordCylinder_piNatMetricSpace`, `PiNat.diam_cylinder_piNatMetricSpace`,
  `PiNat.ediam_cylinder_piNatMetricSpace`, `PiNat.diam_wordCylinder_piNatMetricSpace_eq_zero`,
  `PiNat.diam_wordCylinder_invFirstDiff`, `PiNat.ediam_wordCylinder_invFirstDiff`,
  `PiNat.diam_cylinder_invFirstDiff`, `PiNat.ediam_cylinder_invFirstDiff`,
  `PiNat.diam_wordCylinder_invFirstDiff_eq_zero`.
- `PiNat.isTopologicalBasis_wordCylinder`, `PiNat.continuousAt_iff_cylinder`.
-/

@[expose] public section

open Set Topology
open scoped ENNReal

namespace PiNat

/-! ### Reciprocal First-Difference Ultrametric -/

section InvFirstDiff

variable {A : Type*}

/-- The reciprocal first-difference ultrametric distance on `ℕ → A`, equal to `0` on the diagonal
and `((firstDiff x y : ℝ) + 1)⁻¹` when `x ≠ y`. -/
noncomputable def invFirstDiffDist (x y : ℕ → A) : ℝ := by
  classical exact if x = y then 0 else ((PiNat.firstDiff x y : ℝ) + 1)⁻¹

/-- Definitional unfolding of `PiNat.invFirstDiffDist`. -/
theorem invFirstDiffDist_def (x y : ℕ → A) :
    invFirstDiffDist x y =
      by classical exact if x = y then 0 else ((PiNat.firstDiff x y : ℝ) + 1)⁻¹ :=
  rfl

@[simp, grind =]
theorem invFirstDiffDist_self (x : ℕ → A) : invFirstDiffDist x x = 0 := by
  classical
  simp [invFirstDiffDist_def]

/-- Evaluation of `PiNat.invFirstDiffDist` on distinct sequences. -/
theorem invFirstDiffDist_of_ne {x y : ℕ → A} (h : x ≠ y) :
    invFirstDiffDist x y = ((firstDiff x y : ℝ) + 1)⁻¹ := by
  classical
  simp [invFirstDiffDist_def, h]

/-- Symmetry of `PiNat.invFirstDiffDist`. -/
theorem invFirstDiffDist_comm (x y : ℕ → A) :
    invFirstDiffDist x y = invFirstDiffDist y x := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  · rw [invFirstDiffDist_of_ne h, invFirstDiffDist_of_ne h.symm, firstDiff_comm]

/-- Nonnegativity of `PiNat.invFirstDiffDist`. -/
theorem invFirstDiffDist_nonneg (x y : ℕ → A) : 0 ≤ invFirstDiffDist x y := by
  rcases eq_or_ne x y with rfl | h
  · simp
  · rw [invFirstDiffDist_of_ne h]
    positivity

/-- Upper bound `invFirstDiffDist x y ≤ 1`. -/
theorem invFirstDiffDist_le_one (x y : ℕ → A) : invFirstDiffDist x y ≤ 1 := by
  rcases eq_or_ne x y with rfl | h
  · simp
  · rw [invFirstDiffDist_of_ne h]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (firstDiff x y)])

@[simp, grind =]
theorem invFirstDiffDist_eq_zero_iff {x y : ℕ → A} : invFirstDiffDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    by_contra hne
    rw [invFirstDiffDist_of_ne hne, inv_eq_zero] at h
    linarith [Nat.cast_nonneg (α := ℝ) (firstDiff x y)]
  · rintro rfl
    exact invFirstDiffDist_self x

/-- Strong triangle (ultrametric) inequality for `PiNat.invFirstDiffDist`. -/
theorem invFirstDiffDist_ultrametric (x y z : ℕ → A) :
    invFirstDiffDist x z ≤ max (invFirstDiffDist x y) (invFirstDiffDist y z) := by
  rcases eq_or_ne x z with rfl | hxz
  · rw [invFirstDiffDist_self]
    exact le_max_of_le_left (invFirstDiffDist_nonneg x y)
  rcases eq_or_ne x y with rfl | hxy
  · exact le_max_right _ _
  rcases eq_or_ne y z with rfl | hyz
  · exact le_max_left _ _
  rw [invFirstDiffDist_of_ne hxz, invFirstDiffDist_of_ne hxy, invFirstDiffDist_of_ne hyz]
  rcases min_le_iff.mp (min_firstDiff_le x y z hxz) with h | h
  · refine le_max_of_le_left (inv_anti₀ (by positivity) ?_)
    exact_mod_cast Nat.add_le_add_right h 1
  · refine le_max_of_le_right (inv_anti₀ (by positivity) ?_)
    exact_mod_cast Nat.add_le_add_right h 1

/-- Triangle inequality for `PiNat.invFirstDiffDist`. -/
theorem invFirstDiffDist_triangle (x y z : ℕ → A) :
    invFirstDiffDist x z ≤ invFirstDiffDist x y + invFirstDiffDist y z :=
  (invFirstDiffDist_ultrametric x y z).trans
    (max_le_add_of_nonneg (invFirstDiffDist_nonneg x y) (invFirstDiffDist_nonneg y z))

/-- Membership in `cylinder y m` is equivalent to `invFirstDiffDist x y ≤ (m + 1)⁻¹`. -/
theorem mem_cylinder_iff_invFirstDiffDist_le {x y : ℕ → A} {m : ℕ} :
    x ∈ cylinder y m ↔ invFirstDiffDist x y ≤ ((m : ℝ) + 1)⁻¹ := by
  rcases eq_or_ne x y with rfl | hne
  · simp only [self_mem_cylinder, invFirstDiffDist_self, true_iff]
    positivity
  · rw [mem_cylinder_iff_le_firstDiff hne m, invFirstDiffDist_of_ne hne,
      inv_le_inv₀ (by positivity) (by positivity)]
    simp only [add_le_add_iff_right, Nat.cast_le]

/-- If `invFirstDiffDist x y < (m + 1)⁻¹`, then `x` and `y` agree on all indices `i ≤ m`. -/
theorem apply_eq_of_invFirstDiffDist_lt {x y : ℕ → A} {m : ℕ}
    (h : invFirstDiffDist x y < ((m : ℝ) + 1)⁻¹) {i : ℕ} (hi : i ≤ m) :
    x i = y i := by
  rcases eq_or_ne x y with rfl | hne
  · rfl
  · rw [invFirstDiffDist_of_ne hne, inv_lt_inv₀ (by positivity) (by positivity)] at h
    have hm : m < firstDiff x y := by exact_mod_cast lt_of_add_lt_add_right h
    exact apply_eq_of_lt_firstDiff (hi.trans_lt hm)

/-- Non-vacuity witness on `ℕ → Bool`: there exist distinct sequences at reciprocal
first-difference distance `1`. -/
theorem exists_ne_invFirstDiffDist_eq_one :
    ∃ x y : ℕ → Bool, x ≠ y ∧ invFirstDiffDist x y = 1 := by
  refine ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ by simpa using congrFun h 0, ?_⟩
  have hne : (fun _ : ℕ ↦ false) ≠ (fun _ : ℕ ↦ true) := fun h ↦ by
    simpa using congrFun h 0
  have hfd : firstDiff (fun _ : ℕ ↦ false) (fun _ : ℕ ↦ true) = 0 := by
    by_contra h0
    have hlt : 0 < firstDiff (fun _ : ℕ ↦ false) (fun _ : ℕ ↦ true) := Nat.pos_of_ne_zero h0
    have hEq := apply_eq_of_lt_firstDiff hlt
    simp at hEq
  rw [invFirstDiffDist_of_ne hne, hfd]
  norm_num

/-- Sharpness witness showing why the `+ 1` shift in `PiNat.invFirstDiffDist` is necessary:
distinct sequences disagreeing at coordinate `0` have unshifted reciprocal
`((firstDiff x y : ℝ))⁻¹ = 0`. -/
theorem exists_ne_firstDiff_inv_eq_zero :
    ∃ x y : ℕ → Bool, x ≠ y ∧ ((firstDiff x y : ℝ))⁻¹ = 0 := by
  refine ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ by simpa using congrFun h 0, ?_⟩
  have hfd : firstDiff (fun _ : ℕ ↦ false) (fun _ : ℕ ↦ true) = 0 := by
    by_contra h0
    have hlt : 0 < firstDiff (fun _ : ℕ ↦ false) (fun _ : ℕ ↦ true) := Nat.pos_of_ne_zero h0
    have hEq := apply_eq_of_lt_firstDiff hlt
    simp at hEq
  simp [hfd]

end InvFirstDiff

/-! ### Metric Space Structure and Completeness/Boundedness -/

section InvFirstDiffMetric

/-- Characterization of open sets in the product topology on `ℕ → A` (for discrete `A`) via
`PiNat.invFirstDiffDist`. -/
theorem isOpen_iff_invFirstDiffDist {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (S : Set (ℕ → A)) :
    IsOpen S ↔ ∀ x ∈ S, ∃ ε > 0, ∀ y, invFirstDiffDist x y < ε → y ∈ S := by
  constructor
  · intro hS x hx
    obtain ⟨v, ⟨z, m, rfl⟩, hxv, hvS⟩ :=
      (isTopologicalBasis_cylinders (fun _ ↦ A)).exists_subset_of_mem_open hx hS
    rw [← mem_cylinder_iff_eq.mp hxv] at hvS
    refine ⟨((m : ℝ) + 1)⁻¹, by positivity, fun y hy ↦ hvS fun i hi ↦ ?_⟩
    exact (apply_eq_of_invFirstDiffDist_lt hy hi.le).symm
  · intro h
    refine (isTopologicalBasis_cylinders (fun _ ↦ A)).isOpen_iff.mpr fun x hx ↦ ?_
    obtain ⟨ε, hε, hball⟩ := h x hx
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ⟨cylinder x m, ⟨x, m, rfl⟩, self_mem_cylinder x m, fun y hy ↦ hball y ?_⟩
    rw [invFirstDiffDist_comm]
    refine (mem_cylinder_iff_invFirstDiffDist_le.mp hy).trans_lt ?_
    simpa [one_div] using hm

/-- The metric space structure on `ℕ → A` induced by `PiNat.invFirstDiffDist`, with topology
definitionally equal to the product topology of discrete `A`. Not registered as a global
instance. -/
@[instance_reducible]
noncomputable def invFirstDiffMetricSpace (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    MetricSpace (ℕ → A) :=
  MetricSpace.ofDistTopology invFirstDiffDist invFirstDiffDist_self invFirstDiffDist_comm
    invFirstDiffDist_triangle isOpen_iff_invFirstDiffDist
    (fun _ _ ↦ invFirstDiffDist_eq_zero_iff.mp)

/-- Definitional unfolding of `PiNat.invFirstDiffMetricSpace`. -/
theorem invFirstDiffMetricSpace_def (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    invFirstDiffMetricSpace A =
      MetricSpace.ofDistTopology invFirstDiffDist invFirstDiffDist_self invFirstDiffDist_comm
        invFirstDiffDist_triangle isOpen_iff_invFirstDiffDist
        (fun _ _ ↦ invFirstDiffDist_eq_zero_iff.mp) :=
  rfl

@[simp, grind =]
theorem invFirstDiffMetricSpace_dist_eq {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (x y : ℕ → A) :
    @dist (ℕ → A) (invFirstDiffMetricSpace A).toDist x y = invFirstDiffDist x y :=
  rfl

/-- The topology induced by `PiNat.invFirstDiffMetricSpace` is definitionally the product
topology on `ℕ → A`. -/
theorem topologicalSpace_invFirstDiffMetricSpace_eq (A : Type*) [TopologicalSpace A]
    [DiscreteTopology A] :
    (invFirstDiffMetricSpace A).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ℕ → A)) :=
  rfl

/-- `PiNat.invFirstDiffMetricSpace` is an ultrametric space. -/
theorem isUltrametricDist_invFirstDiffMetricSpace (A : Type*) [TopologicalSpace A]
    [DiscreteTopology A] :
    @IsUltrametricDist (ℕ → A) (invFirstDiffMetricSpace A).toDist :=
  @IsUltrametricDist.mk (ℕ → A) (invFirstDiffMetricSpace A).toDist invFirstDiffDist_ultrametric

/-- `PiNat.invFirstDiffMetricSpace` is complete. -/
theorem completeSpace_invFirstDiffMetricSpace (A : Type*) [TopologicalSpace A]
    [DiscreteTopology A] :
    @CompleteSpace (ℕ → A) (invFirstDiffMetricSpace A).toUniformSpace := by
  let m : MetricSpace (ℕ → A) := invFirstDiffMetricSpace A
  refine Metric.complete_of_convergent_controlled_sequences (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹)
    (fun n ↦ by positivity) fun u hu ↦ ?_
  refine ⟨fun n ↦ u n n, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop i] with n hn
  exact apply_eq_of_invFirstDiffDist_lt (hu i i n le_rfl hn) le_rfl

/-- `PiNat.invFirstDiffMetricSpace` is a bounded metric space (of diameter at most `1`). -/
theorem boundedSpace_invFirstDiffMetricSpace (A : Type*) [TopologicalSpace A]
    [DiscreteTopology A] :
    @BoundedSpace (ℕ → A) (invFirstDiffMetricSpace A).toPseudoMetricSpace.toBornology := by
  let m : MetricSpace (ℕ → A) := invFirstDiffMetricSpace A
  exact Metric.boundedSpace_iff.mpr ⟨1, invFirstDiffDist_le_one⟩

/-- `PiNat.metricSpace` on `ℕ → A` is a bounded metric space. -/
theorem boundedSpace_piNatMetricSpace (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    @BoundedSpace (ℕ → A) PiNat.metricSpace.toPseudoMetricSpace.toBornology :=
  PiNat.boundedSpace (E := fun _ ↦ A)

end InvFirstDiffMetric

/-! ### Exact Cylinder Diameters -/

section CylinderDiameters

variable {A : Type*}

/-- Prepending a word `w` to two constant sequences with distinct values `a ≠ b` yields two
sequences whose first difference occurs at index `w.length`. -/
theorem firstDiff_prependWord_const (w : List A) {a b : A} (hab : a ≠ b) :
    firstDiff (prependWord w fun _ ↦ a) (prependWord w fun _ ↦ b) = w.length := by
  set x : ℕ → A := prependWord w fun _ ↦ a
  set y : ℕ → A := prependWord w fun _ ↦ b
  have hne : x ≠ y := fun h ↦ hab (by simpa [x, y] using congrFun h w.length)
  apply le_antisymm
  · by_contra hgt
    have hEq := apply_eq_of_lt_firstDiff (Nat.lt_of_not_ge hgt)
    exact hab (by simpa [x, y] using hEq)
  · rw [← mem_cylinder_iff_le_firstDiff hne w.length]
    intro i hi
    simp [x, y, prependWord_apply_of_lt hi]

private lemma diam_wordCylinder_of_bounds (m : MetricSpace (ℕ → A))
    (hb : @BoundedSpace (ℕ → A) m.toPseudoMetricSpace.toBornology)
    [Nontrivial A] (w : List A) {r : ℝ} (hr : 0 ≤ r)
    (hle : ∀ x ∈ wordCylinder w, ∀ y ∈ wordCylinder w, @dist (ℕ → A) m.toDist x y ≤ r)
    (heq : ∀ {a b : A}, a ≠ b →
      @dist (ℕ → A) m.toDist (prependWord w fun _ ↦ a) (prependWord w fun _ ↦ b) = r) :
    @Metric.diam (ℕ → A) m.toPseudoMetricSpace (wordCylinder w) = r := by
  let instM := m
  let instB := hb
  refine le_antisymm (Metric.diam_le_of_forall_dist_le hr hle) ?_
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  rw [← heq hab]
  exact Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _)
    (prependWord_mem_wordCylinder w _) (prependWord_mem_wordCylinder w _)

private lemma ediam_eq_ofReal_diam (m : MetricSpace (ℕ → A))
    (hb : @BoundedSpace (ℕ → A) m.toPseudoMetricSpace.toBornology) (s : Set (ℕ → A)) :
    @Metric.ediam (ℕ → A) m.toPseudoMetricSpace.toPseudoEMetricSpace.toEDist s =
      ENNReal.ofReal (@Metric.diam (ℕ → A) m.toPseudoMetricSpace s) := by
  let instM := m
  let instB := hb
  rw [Metric.diam, ENNReal.ofReal_toReal (Bornology.IsBounded.all s).ediam_ne_top]

variable [TopologicalSpace A] [DiscreteTopology A]

/-- Exact diameter of `wordCylinder w` under `PiNat.metricSpace` over a nontrivial discrete
alphabet. -/
theorem diam_wordCylinder_piNatMetricSpace [Nontrivial A] (w : List A) :
    @Metric.diam (ℕ → A) PiNat.metricSpace.toPseudoMetricSpace (wordCylinder w) =
      (1 / 2 : ℝ) ^ w.length := by
  refine diam_wordCylinder_of_bounds PiNat.metricSpace (boundedSpace_piNatMetricSpace A) w
    (by positivity) ?_ ?_
  · intro x hx y hy
    refine mem_cylinder_iff_dist_le.mp fun i hi ↦ ?_
    rw [mem_wordCylinder_iff.mp hx i hi, mem_wordCylinder_iff.mp hy i hi]
  · intro a b hab
    have hne : (prependWord w fun _ ↦ a) ≠ (prependWord w fun _ ↦ b) := fun h ↦
      hab (by simpa using congrFun h w.length)
    change @dist (ℕ → A) PiNat.dist _ _ = _
    rw [dist_eq_of_ne hne, firstDiff_prependWord_const w hab]

/-- Exact extended diameter of `wordCylinder w` under `PiNat.metricSpace` over a nontrivial
discrete alphabet. -/
theorem ediam_wordCylinder_piNatMetricSpace [Nontrivial A] (w : List A) :
    @Metric.ediam (ℕ → A)
      PiNat.metricSpace.toPseudoMetricSpace.toPseudoEMetricSpace.toEDist (wordCylinder w) =
      (2⁻¹ : ℝ≥0∞) ^ w.length := by
  rw [ediam_eq_ofReal_diam PiNat.metricSpace (boundedSpace_piNatMetricSpace A),
    diam_wordCylinder_piNatMetricSpace, ENNReal.ofReal_pow (by positivity), one_div,
    ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

/-- Exact diameter of `cylinder x n` under `PiNat.metricSpace` over a nontrivial discrete
alphabet. -/
theorem diam_cylinder_piNatMetricSpace [Nontrivial A] (x : ℕ → A) (n : ℕ) :
    @Metric.diam (ℕ → A) PiNat.metricSpace.toPseudoMetricSpace (cylinder x n) =
      (1 / 2 : ℝ) ^ n := by
  rw [← wordCylinder_reverse_res, diam_wordCylinder_piNatMetricSpace, List.length_reverse,
    res_length]

/-- Exact extended diameter of `cylinder x n` under `PiNat.metricSpace` over a nontrivial discrete
alphabet. -/
theorem ediam_cylinder_piNatMetricSpace [Nontrivial A] (x : ℕ → A) (n : ℕ) :
    @Metric.ediam (ℕ → A)
      PiNat.metricSpace.toPseudoMetricSpace.toPseudoEMetricSpace.toEDist (cylinder x n) =
      (2⁻¹ : ℝ≥0∞) ^ n := by
  rw [← wordCylinder_reverse_res, ediam_wordCylinder_piNatMetricSpace, List.length_reverse,
    res_length]

/-- Over a subsingleton discrete alphabet, every word cylinder has diameter `0` under
`PiNat.metricSpace`. -/
theorem diam_wordCylinder_piNatMetricSpace_eq_zero [Subsingleton A] (w : List A) :
    @Metric.diam (ℕ → A) PiNat.metricSpace.toPseudoMetricSpace (wordCylinder w) = 0 := by
  let m : MetricSpace (ℕ → A) := PiNat.metricSpace
  exact Metric.diam_subsingleton (Set.subsingleton_of_subsingleton)

/-- Exact diameter of `wordCylinder w` under `PiNat.invFirstDiffMetricSpace` over a nontrivial
discrete alphabet. -/
theorem diam_wordCylinder_invFirstDiff [Nontrivial A] (w : List A) :
    @Metric.diam (ℕ → A) (invFirstDiffMetricSpace A).toPseudoMetricSpace (wordCylinder w) =
      ((w.length : ℝ) + 1)⁻¹ := by
  refine diam_wordCylinder_of_bounds (invFirstDiffMetricSpace A)
    (boundedSpace_invFirstDiffMetricSpace A) w (by positivity) ?_ ?_
  · intro x hx y hy
    rw [invFirstDiffMetricSpace_dist_eq]
    refine mem_cylinder_iff_invFirstDiffDist_le.mp fun i hi ↦ ?_
    rw [mem_wordCylinder_iff.mp hx i hi, mem_wordCylinder_iff.mp hy i hi]
  · intro a b hab
    have hne : (prependWord w fun _ ↦ a) ≠ (prependWord w fun _ ↦ b) := fun h ↦
      hab (by simpa using congrFun h w.length)
    rw [invFirstDiffMetricSpace_dist_eq, invFirstDiffDist_of_ne hne,
      firstDiff_prependWord_const w hab]

/-- Exact extended diameter of `wordCylinder w` under `PiNat.invFirstDiffMetricSpace` over a
nontrivial discrete alphabet. -/
theorem ediam_wordCylinder_invFirstDiff [Nontrivial A] (w : List A) :
    @Metric.ediam (ℕ → A)
      (invFirstDiffMetricSpace A).toPseudoMetricSpace.toPseudoEMetricSpace.toEDist
      (wordCylinder w) = ENNReal.ofReal (((w.length : ℝ) + 1)⁻¹) := by
  rw [ediam_eq_ofReal_diam (invFirstDiffMetricSpace A) (boundedSpace_invFirstDiffMetricSpace A),
    diam_wordCylinder_invFirstDiff]

/-- Exact diameter of `cylinder x n` under `PiNat.invFirstDiffMetricSpace` over a nontrivial
discrete alphabet. -/
theorem diam_cylinder_invFirstDiff [Nontrivial A] (x : ℕ → A) (n : ℕ) :
    @Metric.diam (ℕ → A) (invFirstDiffMetricSpace A).toPseudoMetricSpace (cylinder x n) =
      ((n : ℝ) + 1)⁻¹ := by
  rw [← wordCylinder_reverse_res, diam_wordCylinder_invFirstDiff, List.length_reverse, res_length]

/-- Exact extended diameter of `cylinder x n` under `PiNat.invFirstDiffMetricSpace` over a
nontrivial discrete alphabet. -/
theorem ediam_cylinder_invFirstDiff [Nontrivial A] (x : ℕ → A) (n : ℕ) :
    @Metric.ediam (ℕ → A)
      (invFirstDiffMetricSpace A).toPseudoMetricSpace.toPseudoEMetricSpace.toEDist
      (cylinder x n) = ENNReal.ofReal (((n : ℝ) + 1)⁻¹) := by
  rw [← wordCylinder_reverse_res, ediam_wordCylinder_invFirstDiff, List.length_reverse, res_length]

/-- Over a subsingleton discrete alphabet, every word cylinder has diameter `0` under
`PiNat.invFirstDiffMetricSpace`. -/
theorem diam_wordCylinder_invFirstDiff_eq_zero [Subsingleton A] (w : List A) :
    @Metric.diam (ℕ → A) (invFirstDiffMetricSpace A).toPseudoMetricSpace (wordCylinder w) = 0 := by
  let m : MetricSpace (ℕ → A) := invFirstDiffMetricSpace A
  exact Metric.diam_subsingleton (Set.subsingleton_of_subsingleton)

end CylinderDiameters

/-! ### Word-Cylinder Topological Basis and Pointwise Continuity -/

section BasisAndContinuity

/-- Over a discrete alphabet `A`, the family of word cylinders `wordCylinder w` (`w : List A`)
forms a topological basis for the product topology on `ℕ → A`. -/
theorem isTopologicalBasis_wordCylinder (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    TopologicalSpace.IsTopologicalBasis (Set.range (wordCylinder (α := A))) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨w, rfl⟩
    exact isOpen_wordCylinder w
  · intro x u hx hu
    obtain ⟨v, ⟨y, n, rfl⟩, hxv, hvu⟩ :=
      (isTopologicalBasis_cylinders (fun _ ↦ A)).exists_subset_of_mem_open hx hu
    exact ⟨cylinder y n, ⟨(res y n).reverse, wordCylinder_reverse_res y n⟩, hxv, hvu⟩

/-- A map `g : (ℕ → A) → B` into a pseudometric space is continuous at `x` if and only if for
every `ε > 0`, `g` maps some cylinder `cylinder x s` into the `ε`-ball around `g x`. -/
theorem continuousAt_iff_cylinder {A B : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [PseudoMetricSpace B] {g : (ℕ → A) → B} {x : ℕ → A} :
    ContinuousAt g x ↔ ∀ ε > 0, ∃ s : ℕ, ∀ y ∈ cylinder x s, dist (g x) (g y) < ε := by
  rw [Metric.continuousAt_iff']
  constructor
  · intro h ε hε
    obtain ⟨v, ⟨z, s, rfl⟩, hxv, hvs⟩ :=
      (isTopologicalBasis_cylinders (fun _ ↦ A)).mem_nhds_iff.mp (h ε hε)
    rw [← mem_cylinder_iff_eq.mp hxv] at hvs
    refine ⟨s, fun y hy ↦ ?_⟩
    rw [dist_comm]
    exact hvs hy
  · intro h ε hε
    obtain ⟨s, hs⟩ := h ε hε
    filter_upwards [(isOpen_cylinder (fun _ ↦ A) x s).mem_nhds (self_mem_cylinder x s)] with y hy
    rw [dist_comm]
    exact hs y hy

end BasisAndContinuity

end PiNat
