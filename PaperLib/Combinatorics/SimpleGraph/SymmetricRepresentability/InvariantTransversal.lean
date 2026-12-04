module

public import PaperLib.Combinatorics.Additive.HypergraphBlocker
public import PaperLib.Topology.Constructions.Quotient.GeometricQuotient
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.GroupTheory.CosetCover

/-!
# Klyachko–Luneva Invariant Transversals and Orbit Density Thresholds

Given a group `G` acting on a ground set `U`, a $G$-invariant family `ℱ : Set (Set U)` of finite
subsets of uniformly bounded cardinality `≤ m`, and a finite hitting set `X : Set U` of `ℱ`,
Klyachko and Luneva constructed an explicit finite $G$-invariant hitting set of `ℱ` of cardinality
at most `|X| * m` via the orbit-density threshold set
`PaperLib.MulAction.invariantHittingSet G m X = { y : U | (orbit G y).Finite ∧
(orbit G y).ncard ≤ m * (orbit G y ∩ X).ncard }`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.MulAction.invariantHittingSet`: the orbit-density threshold set of points `y : U`
  whose `G`-orbit is finite and satisfies `(orbit G y).ncard ≤ m * (orbit G y ∩ X).ncard`.

## Main results

* `PaperLib.MulAction.invariantHittingSet_def`, `PaperLib.MulAction.mem_invariantHittingSet_iff`,
  `PaperLib.MulAction.mem_invariantHittingSet_iff_encard`,
  `PaperLib.MulAction.mem_invariantHittingSet_iff_div_le`,
  `PaperLib.MulAction.mem_invariantHittingSet_iff_div_le_rat`: equational, extended-cardinal, and
  ratio characterizations of the orbit-density threshold set.
* `PaperLib.MulAction.invariantHittingSet_zero`, `PaperLib.MulAction.invariantHittingSet_empty`:
  degenerate cases `m = 0` and `X = ∅`.
* `PaperLib.MulAction.isInvariantSet_invariantHittingSet`,
  `PaperLib.MulAction.orbit_subset_invariantHittingSet_iff`,
  `PaperLib.MulAction.finite_invariantHittingSet`,
  `PaperLib.MulAction.ncard_invariantHittingSet_le`: $G$-invariance, finiteness, and the upper
  bound `(invariantHittingSet G m X).ncard ≤ X.ncard * m`.
* `PaperLib.MulAction.subset_invariantHittingSet_of_ncard_eq`,
  `PaperLib.MulAction.orbit_dichotomy_of_ncard_invariantHittingSet_eq`,
  `PaperLib.MulAction.ncard_orbit_inter_eq_zero_or_mul_eq_of_ncard_invariantHittingSet_eq`:
  orbit-by-orbit rigidity when `(invariantHittingSet G m X).ncard = X.ncard * m` and `0 < m`.
* `PaperLib.MulAction.isHittingSet_invariantHittingSet_of_forall_ncard_le`,
  `PaperLib.MulAction.isHittingSet_invariantHittingSet`,
  `PaperLib.MulAction.exists_isInvariantSet_isHittingSet_ncard_le_of_forall_ncard_le`,
  `PaperLib.MulAction.exists_isInvariantSet_isHittingSet_ncard_le`: the Klyachko–Luneva invariant
  transversal theorem (combining left-coset decomposition with Neumann's coset-cover inequality).
* `PaperLib.MulAction.invariantHittingSet_perm_fin_five_singleton_zero`,
  `PaperLib.MulAction.ncard_invariantHittingSet_perm_fin_five_singleton_zero`,
  `PaperLib.MulAction.ncard_invariantHittingSet_zpowers_finRotate_sq_fin_four_lt`,
  `PaperLib.MulAction.ncard_invariantHittingSet_zpowers_finRotate_fin_four_lt`,
  `PaperLib.MulAction.ncard_invariantHittingSet_perm_fin_three_lt`: concrete attainment and
  strict-inequality witnesses.

## References

* A. A. Klyachko and N. M. Luneva, "Invariant systems of representatives, or The cost of
  symmetry", *Discrete Mathematics* **344** (2021), no. 6, 112361 (DOI 10.1016/j.disc.2021.112361).
* B. H. Neumann, "Groups covered by permutable subsets", *J. London Math. Soc.* **s1-29** (1954),
  no. 2, 236–248, Statement 4.5 (DOI 10.1112/jlms/s1-29.2.236).
* M. Katchalski and A. Liu, "Symmetric twins and common transversals", *Pacific J. Math.* **86**
  (1980), no. 2, 513–515 (DOI 10.2140/pjm.1980.86.513).
* B. Bollobás, *Modern Graph Theory*, Springer, 1998 (DOI 10.1007/978-1-4612-0619-4).
* S. Jukna, *Extremal Combinatorics*, Springer, 2011 (DOI 10.1007/978-3-642-17364-6).
* L. Lovász and M. Plummer, *Matching Theory*, American Mathematical Society, 2009
  (DOI 10.1090/chel/367).
-/

public section

open scoped Pointwise

namespace PaperLib.MulAction

open _root_.MulAction

section ThresholdSet

/-- Given a scalar action of `G` on `U`, a natural number `m`, and a subset `X : Set U`, the
*orbit-density threshold set* `PaperLib.MulAction.invariantHittingSet G m X` consists of those
elements `y : U` whose `G`-orbit is finite and satisfies
`(orbit G y).ncard ≤ m * (orbit G y ∩ X).ncard`. -/
@[expose]
def invariantHittingSet (G : Type*) {U : Type*} [SMul G U] (m : ℕ) (X : Set U) : Set U :=
  { y : U | (orbit G y).Finite ∧ (orbit G y).ncard ≤ m * (orbit G y ∩ X).ncard }

/-- Explicit equational unfolding of `PaperLib.MulAction.invariantHittingSet`. -/
theorem invariantHittingSet_def (G : Type*) {U : Type*} [SMul G U] (m : ℕ) (X : Set U) :
    invariantHittingSet G m X =
      { y : U | (orbit G y).Finite ∧ (orbit G y).ncard ≤ m * (orbit G y ∩ X).ncard } :=
  rfl

/-- Membership characterization for `PaperLib.MulAction.invariantHittingSet`. -/
@[grind =]
theorem mem_invariantHittingSet_iff {G U : Type*} [SMul G U] {m : ℕ} {X : Set U} {y : U} :
    y ∈ invariantHittingSet G m X ↔
      (orbit G y).Finite ∧ (orbit G y).ncard ≤ m * (orbit G y ∩ X).ncard :=
  Iff.rfl

/-- When `X : Set U` is finite, membership in `PaperLib.MulAction.invariantHittingSet G m X` is
equivalent to `(orbit G y).encard ≤ (m : ℕ∞) * (orbit G y ∩ X).encard` (which automatically forces
`orbit G y` to be finite). -/
theorem mem_invariantHittingSet_iff_encard {G U : Type*} [SMul G U] {m : ℕ} {X : Set U}
    (hX : X.Finite) {y : U} :
    y ∈ invariantHittingSet G m X ↔
      (orbit G y).encard ≤ (m : ℕ∞) * (orbit G y ∩ X).encard := by
  have hfin_inter : (orbit G y ∩ X).Finite := hX.subset Set.inter_subset_right
  rw [mem_invariantHittingSet_iff, ← hfin_inter.cast_ncard_eq, ← Nat.cast_mul,
    Set.encard_le_coe_iff_finite_ncard_le]

/-- For `0 < m` and a point `y : U` with finite `G`-orbit, membership in
`PaperLib.MulAction.invariantHittingSet G m X` is equivalent to the real ratio inequality
`((orbit G y).ncard : ℝ) / (m : ℝ) ≤ ((orbit G y ∩ X).ncard : ℝ)`. -/
theorem mem_invariantHittingSet_iff_div_le {G U : Type*} [SMul G U] {m : ℕ} (hm : 0 < m)
    {X : Set U} {y : U} (hfin : (orbit G y).Finite) :
    y ∈ invariantHittingSet G m X ↔
      ((orbit G y).ncard : ℝ) / (m : ℝ) ≤ ((orbit G y ∩ X).ncard : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [mem_invariantHittingSet_iff, and_iff_right hfin, div_le_iff₀ hm_pos, mul_comm]
  exact_mod_cast Iff.rfl

/-- For `0 < m` and a point `y : U` with finite `G`-orbit, membership in
`PaperLib.MulAction.invariantHittingSet G m X` is equivalent to the rational ratio inequality
`((orbit G y).ncard : ℚ) / (m : ℚ) ≤ ((orbit G y ∩ X).ncard : ℚ)`. -/
theorem mem_invariantHittingSet_iff_div_le_rat {G U : Type*} [SMul G U] {m : ℕ} (hm : 0 < m)
    {X : Set U} {y : U} (hfin : (orbit G y).Finite) :
    y ∈ invariantHittingSet G m X ↔
      ((orbit G y).ncard : ℚ) / (m : ℚ) ≤ ((orbit G y ∩ X).ncard : ℚ) := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  rw [mem_invariantHittingSet_iff, and_iff_right hfin, div_le_iff₀ hm_pos, mul_comm]
  exact_mod_cast Iff.rfl

end ThresholdSet

section ThresholdDegenerate

variable {G U : Type*} [Monoid G] [MulAction G U]

/-- At threshold `m = 0`, `PaperLib.MulAction.invariantHittingSet G 0 X` is empty for any monoid
action, since every orbit `orbit G y` contains `y` and hence has positive cardinality when
finite. -/
@[simp]
theorem invariantHittingSet_zero (X : Set U) :
    invariantHittingSet G 0 X = ∅ := by
  ext y
  simp only [mem_invariantHittingSet_iff, zero_mul, Nat.le_zero, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro hfin hcard
  exact (nonempty_orbit y).ne_empty ((Set.ncard_eq_zero hfin).mp hcard)

/-- For the empty subset `∅ : Set U`, `PaperLib.MulAction.invariantHittingSet G m ∅` is empty for
any monoid action. -/
@[simp]
theorem invariantHittingSet_empty (m : ℕ) :
    invariantHittingSet G m (∅ : Set U) = ∅ := by
  ext y
  simp only [mem_invariantHittingSet_iff, Set.inter_empty, Set.ncard_empty, mul_zero,
    Nat.le_zero, Set.mem_empty_iff_false, iff_false, not_and]
  intro hfin hcard
  exact (nonempty_orbit y).ne_empty ((Set.ncard_eq_zero hfin).mp hcard)

end ThresholdDegenerate

section InvarianceAndRigidity

variable {G U : Type*} [Group G] [MulAction G U]

private lemma orbit_smul_eq (g : G) (y : U) : orbit G (g • y) = orbit G y :=
  orbit_eq_iff.mpr (mem_orbit y g)

/-- For any group action of `G` on `U`, `PaperLib.MulAction.invariantHittingSet G m X` is a
$G$-invariant subset of `U`. -/
theorem isInvariantSet_invariantHittingSet (m : ℕ) (X : Set U) :
    IsInvariantSet G (invariantHittingSet G m X) := by
  rw [isInvariantSet_iff]
  intro g y hy
  simpa only [mem_invariantHittingSet_iff, orbit_smul_eq] using hy

/-- The $G$-orbit of `y : U` is contained in `PaperLib.MulAction.invariantHittingSet G m X` if
and only if `y` itself belongs to `PaperLib.MulAction.invariantHittingSet G m X`. -/
theorem orbit_subset_invariantHittingSet_iff {m : ℕ} {X : Set U} {y : U} :
    orbit G y ⊆ invariantHittingSet G m X ↔ y ∈ invariantHittingSet G m X := by
  refine ⟨fun h ↦ h (mem_orbit_self y), ?_⟩
  rintro hy _ ⟨g, rfl⟩
  exact (isInvariantSet_invariantHittingSet m X).smul_mem g hy

private lemma nonempty_orbit_inter_of_mem_invariantHittingSet {m : ℕ} {X : Set U} {y : U}
    (hy : y ∈ invariantHittingSet G m X) : (orbit G y ∩ X).Nonempty := by
  rw [mem_invariantHittingSet_iff] at hy
  have hpos : 0 < (orbit G y).ncard := (Set.ncard_pos hy.1).mpr (nonempty_orbit y)
  have hinter_pos : 0 < (orbit G y ∩ X).ncard := by
    by_contra h0
    have hzero : (orbit G y ∩ X).ncard = 0 := Nat.eq_zero_of_not_pos h0
    rw [hzero, mul_zero] at hy
    exact Nat.not_lt.mpr hy.2 hpos
  exact Set.nonempty_of_ncard_ne_zero hinter_pos.ne'

/-- If `X : Set U` is finite, then `PaperLib.MulAction.invariantHittingSet G m X` is finite. -/
theorem finite_invariantHittingSet {X : Set U} (hX : X.Finite) (m : ℕ) :
    (invariantHittingSet G m X).Finite := by
  have hX₀ : {x ∈ X | (orbit G x).Finite}.Finite := hX.subset (Set.sep_subset _ _)
  refine (hX₀.biUnion fun x hx ↦ hx.2).subset fun y hy ↦ ?_
  obtain ⟨x, hx_orb, hx_X⟩ := nonempty_orbit_inter_of_mem_invariantHittingSet hy
  have horb : orbit G x = orbit G y := orbit_eq_iff.mpr hx_orb
  exact Set.mem_biUnion ⟨hx_X, horb ▸ hy.1⟩ (horb ▸ mem_orbit_self y)

private lemma ncard_biUnion_finset {ι α : Type*} (T : Finset ι) {f : ι → Set α}
    (hf : ∀ i ∈ T, (f i).Finite) (hdisj : (T : Set ι).PairwiseDisjoint f) :
    (⋃ i ∈ T, f i).ncard = ∑ i ∈ T, (f i).ncard := by
  have h := T.finite_toSet.ncard_biUnion (s := f) (fun i hi ↦ hf i hi) hdisj
  rwa [finsum_mem_eq_finite_toFinset_sum _ T.finite_toSet, Finset.finite_toSet_toFinset] at h

private lemma pairwiseDisjoint_quotientOrbit_inter (A : Set U) :
    (Set.univ : Set (orbitRel.Quotient G U)).PairwiseDisjoint
      (fun ω : orbitRel.Quotient G U ↦ orbitRel.Quotient.orbit ω ∩ A) := by
  intro ω₁ _ ω₂ _ hne
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
  exact (orbitRel.Quotient.mem_orbit.mp hz₁.1).symm.trans (orbitRel.Quotient.mem_orbit.mp hz₂.1)

private lemma biUnion_quotientOrbit_inter_self {X : Set U} (hX : X.Finite) :
    (⋃ ω ∈ (hX.image (Quotient.mk'' : U → orbitRel.Quotient G U)).toFinset,
      orbitRel.Quotient.orbit ω ∩ X) = X := by
  ext z
  simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_image, Set.mem_inter_iff]
  refine ⟨fun ⟨_, _, _, hz⟩ ↦ hz, fun hz ↦ ?_⟩
  exact ⟨Quotient.mk'' z, ⟨z, hz, rfl⟩, orbitRel.Quotient.mem_orbit.mpr rfl, hz⟩

private lemma biUnion_quotientOrbit_inter_invariantHittingSet {X : Set U} (hX : X.Finite)
    (m : ℕ) :
    (⋃ ω ∈ (hX.image (Quotient.mk'' : U → orbitRel.Quotient G U)).toFinset,
      orbitRel.Quotient.orbit ω ∩ invariantHittingSet G m X) = invariantHittingSet G m X := by
  ext z
  simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_image, Set.mem_inter_iff]
  refine ⟨fun ⟨_, _, _, hz⟩ ↦ hz, fun hz ↦ ?_⟩
  obtain ⟨x, hx_orb, hx_X⟩ := nonempty_orbit_inter_of_mem_invariantHittingSet hz
  exact ⟨Quotient.mk'' z, ⟨x, hx_X, Quotient.sound hx_orb⟩,
    orbitRel.Quotient.mem_orbit.mpr rfl, hz⟩

private lemma ncard_orbit_inter_invariantHittingSet_le (m : ℕ) (X : Set U) (y : U) :
    (orbit G y ∩ invariantHittingSet G m X).ncard ≤ m * (orbit G y ∩ X).ncard := by
  by_cases hy : y ∈ invariantHittingSet G m X
  · have hsub : orbit G y ⊆ invariantHittingSet G m X :=
      orbit_subset_invariantHittingSet_iff.mpr hy
    rw [Set.inter_eq_left.mpr hsub]
    exact hy.2
  · have hemp : orbit G y ∩ invariantHittingSet G m X = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hz_orb, hz_Y⟩ ↦ hy ?_
      have horb : orbit G z = orbit G y := orbit_eq_iff.mpr hz_orb
      exact (orbit_subset_invariantHittingSet_iff.mpr hz_Y) (horb ▸ mem_orbit_self y)
    rw [hemp, Set.ncard_empty]
    exact Nat.zero_le _

private lemma ncard_quotientOrbit_inter_invariantHittingSet_le (m : ℕ) (X : Set U)
    (ω : orbitRel.Quotient G U) :
    (orbitRel.Quotient.orbit ω ∩ invariantHittingSet G m X).ncard ≤
      m * (orbitRel.Quotient.orbit ω ∩ X).ncard := by
  rw [orbitRel.Quotient.orbit_eq_orbit_out ω Quotient.out_eq']
  exact ncard_orbit_inter_invariantHittingSet_le m X ω.out

/-- For a finite subset `X : Set U` and any `m : ℕ`, the cardinality of
`PaperLib.MulAction.invariantHittingSet G m X` is at most `X.ncard * m`. -/
theorem ncard_invariantHittingSet_le {X : Set U} (hX : X.Finite) (m : ℕ) :
    (invariantHittingSet G m X).ncard ≤ X.ncard * m := by
  let T : Finset (orbitRel.Quotient G U) :=
    (hX.image (Quotient.mk'' : U → orbitRel.Quotient G U)).toFinset
  have hY_fin : (invariantHittingSet G m X).Finite := finite_invariantHittingSet hX m
  have hY_sum : (invariantHittingSet G m X).ncard =
      ∑ ω ∈ T, (orbitRel.Quotient.orbit ω ∩ invariantHittingSet G m X).ncard := by
    conv_lhs => rw [← biUnion_quotientOrbit_inter_invariantHittingSet hX m]
    exact ncard_biUnion_finset T (fun _ _ ↦ hY_fin.subset Set.inter_subset_right)
      ((pairwiseDisjoint_quotientOrbit_inter _).subset (Set.subset_univ _))
  have hX_sum : X.ncard = ∑ ω ∈ T, (orbitRel.Quotient.orbit ω ∩ X).ncard := by
    conv_lhs => rw [← biUnion_quotientOrbit_inter_self (G := G) hX]
    exact ncard_biUnion_finset T (fun _ _ ↦ hX.subset Set.inter_subset_right)
      ((pairwiseDisjoint_quotientOrbit_inter _).subset (Set.subset_univ _))
  rw [hY_sum, hX_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  rw [mul_comm _ m]
  exact ncard_quotientOrbit_inter_invariantHittingSet_le m X ω

/-- **Orbit dichotomy under cardinality equality**: if `X : Set U` is finite, `0 < m`, and
`(invariantHittingSet G m X).ncard = X.ncard * m`, then every `G`-orbit is either contained in
`invariantHittingSet G m X` with finite cardinality `m * (orbit G y ∩ X).ncard`, or disjoint from
both `invariantHittingSet G m X` and `X`. -/
theorem orbit_dichotomy_of_ncard_invariantHittingSet_eq {X : Set U} (hX : X.Finite) {m : ℕ}
    (hm : 0 < m) (heq : (invariantHittingSet G m X).ncard = X.ncard * m) (y : U) :
    (orbit G y ⊆ invariantHittingSet G m X ∧
        (orbit G y).Finite ∧ (orbit G y).ncard = m * (orbit G y ∩ X).ncard) ∨
      (Disjoint (orbit G y) (invariantHittingSet G m X) ∧ Disjoint (orbit G y) X) := by
  by_cases hne : (orbit G y ∩ X).Nonempty
  · left
    let T : Finset (orbitRel.Quotient G U) :=
      (hX.image (Quotient.mk'' : U → orbitRel.Quotient G U)).toFinset
    have hY_fin : (invariantHittingSet G m X).Finite := finite_invariantHittingSet hX m
    have hY_sum : (invariantHittingSet G m X).ncard =
        ∑ ω ∈ T, (orbitRel.Quotient.orbit ω ∩ invariantHittingSet G m X).ncard := by
      conv_lhs => rw [← biUnion_quotientOrbit_inter_invariantHittingSet hX m]
      exact ncard_biUnion_finset T (fun _ _ ↦ hY_fin.subset Set.inter_subset_right)
        ((pairwiseDisjoint_quotientOrbit_inter _).subset (Set.subset_univ _))
    have hX_sum : X.ncard * m = ∑ ω ∈ T, m * (orbitRel.Quotient.orbit ω ∩ X).ncard := by
      have hX_s : X.ncard = ∑ ω ∈ T, (orbitRel.Quotient.orbit ω ∩ X).ncard := by
        conv_lhs => rw [← biUnion_quotientOrbit_inter_self (G := G) hX]
        exact ncard_biUnion_finset T (fun _ _ ↦ hX.subset Set.inter_subset_right)
          ((pairwiseDisjoint_quotientOrbit_inter _).subset (Set.subset_univ _))
      rw [hX_s, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ m
    have hterm_eq : ∀ ω ∈ T,
        (orbitRel.Quotient.orbit ω ∩ invariantHittingSet G m X).ncard =
          m * (orbitRel.Quotient.orbit ω ∩ X).ncard :=
      (Finset.sum_eq_sum_iff_of_le fun ω _ ↦
        ncard_quotientOrbit_inter_invariantHittingSet_le m X ω).mp
        (hY_sum.symm.trans (heq.trans hX_sum))
    obtain ⟨x, hx_orb, hx_X⟩ := hne
    have hmem_T : (Quotient.mk'' y : orbitRel.Quotient G U) ∈ T :=
      (hX.image _).mem_toFinset.mpr ⟨x, hx_X, Quotient.sound hx_orb⟩
    have hy_eq : (orbit G y ∩ invariantHittingSet G m X).ncard = m * (orbit G y ∩ X).ncard := by
      simpa only [orbitRel.Quotient.orbit_mk] using hterm_eq (Quotient.mk'' y) hmem_T
    have hinter_pos : 0 < (orbit G y ∩ X).ncard :=
      (Set.ncard_pos (hX.subset Set.inter_subset_right)).mpr ⟨x, hx_orb, hx_X⟩
    have hY_pos : 0 < (orbit G y ∩ invariantHittingSet G m X).ncard := by
      rw [hy_eq]
      exact Nat.mul_pos hm hinter_pos
    obtain ⟨z, hz_orb, hz_Y⟩ := Set.nonempty_of_ncard_ne_zero hY_pos.ne'
    have horb : orbit G z = orbit G y := orbit_eq_iff.mpr hz_orb
    have hy_mem : y ∈ invariantHittingSet G m X :=
      (orbit_subset_invariantHittingSet_iff.mpr hz_Y) (horb ▸ mem_orbit_self y)
    have hsub : orbit G y ⊆ invariantHittingSet G m X :=
      orbit_subset_invariantHittingSet_iff.mpr hy_mem
    refine ⟨hsub, hy_mem.1, ?_⟩
    rwa [Set.inter_eq_left.mpr hsub] at hy_eq
  · right
    have hdisjX : Disjoint (orbit G y) X := Set.not_nonempty_iff_eq_empty.mp hne |>
      Set.disjoint_iff_inter_eq_empty.mpr
    refine ⟨Set.disjoint_left.mpr fun z hz_orb hz_Y ↦ hne ?_, hdisjX⟩
    have horb : orbit G z = orbit G y := orbit_eq_iff.mpr hz_orb
    exact horb ▸ nonempty_orbit_inter_of_mem_invariantHittingSet hz_Y

/-- If `X : Set U` is finite, `0 < m`, and `(invariantHittingSet G m X).ncard = X.ncard * m`,
then `X` is contained in `PaperLib.MulAction.invariantHittingSet G m X`. -/
theorem subset_invariantHittingSet_of_ncard_eq {X : Set U} (hX : X.Finite) {m : ℕ}
    (hm : 0 < m) (heq : (invariantHittingSet G m X).ncard = X.ncard * m) :
    X ⊆ invariantHittingSet G m X := by
  intro x hx
  rcases orbit_dichotomy_of_ncard_invariantHittingSet_eq hX hm heq x with ⟨hsub, _, _⟩ | ⟨_, hdisj⟩
  · exact hsub (mem_orbit_self x)
  · exact (Set.disjoint_left.mp hdisj (mem_orbit_self x) hx).elim

/-- If `X : Set U` is finite, `0 < m`, and `(invariantHittingSet G m X).ncard = X.ncard * m`,
then for every `y : U` either `(orbit G y ∩ X).ncard = 0` or `orbit G y` is finite with
`m * (orbit G y ∩ X).ncard = (orbit G y).ncard`. -/
theorem ncard_orbit_inter_eq_zero_or_mul_eq_of_ncard_invariantHittingSet_eq {X : Set U}
    (hX : X.Finite) {m : ℕ} (hm : 0 < m)
    (heq : (invariantHittingSet G m X).ncard = X.ncard * m) (y : U) :
    (orbit G y ∩ X).ncard = 0 ∨
      ((orbit G y).Finite ∧ m * (orbit G y ∩ X).ncard = (orbit G y).ncard) := by
  rcases orbit_dichotomy_of_ncard_invariantHittingSet_eq hX hm heq y with
    ⟨_, hfin, hcard⟩ | ⟨_, hdisj⟩
  · exact Or.inr ⟨hfin, hcard.symm⟩
  · left
    rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, Set.ncard_empty]

end InvarianceAndRigidity

section KlyachkoLuneva

variable {G U : Type*} [Group G] [MulAction G U]

private lemma index_stabilizer_eq_ncard_orbit (y : U) :
    (stabilizer G y).index = (orbit G y).ncard := by
  rw [Subgroup.index_eq_card, ← Nat.card_congr (orbitEquivQuotientStabilizer G y),
    Nat.card_coe_set_eq]

private lemma mem_leftCoset_stabilizer_of_smul_eq {f x : U} {g k : G}
    (hg : g • f = x) (hk : k • f = x) :
    k ∈ g • (stabilizer G f : Set G) := by
  refine ⟨g⁻¹ * k, ?_, mul_inv_cancel_left g k⟩
  rw [SetLike.mem_coe, mem_stabilizer_iff, mul_smul, hk, ← hg, inv_smul_smul]

/-- **Klyachko–Luneva invariant transversal theorem (explicit threshold form)**: let `G` act on
`U`, let `ℱ : Set (Set U)` be a $G$-invariant family of finite subsets each of cardinality at most
`m`, and let `X : Set U` be a finite hitting set of `ℱ`. Then
`PaperLib.MulAction.invariantHittingSet G m X` is also a hitting set of `ℱ`. -/
theorem isHittingSet_invariantHittingSet_of_forall_ncard_le {ℱ : Set (Set U)}
    (hℱ_inv : IsInvariantSet G ℱ) (hℱ_fin : ∀ F ∈ ℱ, F.Finite) {m : ℕ}
    (hm : ∀ F ∈ ℱ, F.ncard ≤ m) {X : Set U} (hX_fin : X.Finite)
    (hX_hit : Set.IsHittingSet ℱ X) :
    Set.IsHittingSet ℱ (invariantHittingSet G m X) := by
  classical
  rw [Set.isHittingSet_iff]
  intro F hF
  have hF_fin : F.Finite := hℱ_fin F hF
  have hF_le : F.ncard ≤ m := hm F hF
  have hF_ne : F.Nonempty := ((Set.isHittingSet_iff.mp hX_hit F hF).mono Set.inter_subset_left)
  have hF_pos : 0 < F.ncard := (Set.ncard_pos hF_fin).mpr hF_ne
  have hm_pos : 0 < m := lt_of_lt_of_le hF_pos hF_le
  let T : Finset U := hF_fin.toFinset
  let S : U → Finset U := fun f ↦ (hX_fin.subset Set.inter_subset_right :
    (orbit G f ∩ X).Finite).toFinset
  let rep : (Σ _ : U, U) → G := fun p ↦ if hp : p.2 ∈ orbit G p.1 then hp.choose else 1
  have hcovers :
      ⋃ p ∈ T.sigma S, rep p • (stabilizer G p.1 : Set G) = Set.univ := by
    refine Set.eq_univ_of_forall fun k ↦ ?_
    have hkF : k • F ∈ ℱ := hℱ_inv.smul_mem k hF
    obtain ⟨x, hx_kF, hx_X⟩ := Set.isHittingSet_iff.mp hX_hit (k • F) hkF
    obtain ⟨f, hfF, rfl⟩ := Set.mem_smul_set.mp hx_kF
    have hfT : f ∈ T := hF_fin.mem_toFinset.mpr hfF
    have hkf_orb : k • f ∈ orbit G f := mem_orbit f k
    have hkf_S : k • f ∈ S f :=
      (hX_fin.subset Set.inter_subset_right).mem_toFinset.mpr ⟨hkf_orb, hx_X⟩
    have hp_mem : (⟨f, k • f⟩ : Σ _ : U, U) ∈ T.sigma S := Finset.mem_sigma.mpr ⟨hfT, hkf_S⟩
    have hrep : rep ⟨f, k • f⟩ • f = k • f := by
      dsimp only [rep]
      rw [dite_eq_left_of_eq_true (eq_true hkf_orb)]
      exact hkf_orb.choose_spec
    exact Set.mem_biUnion hp_mem (mem_leftCoset_stabilizer_of_smul_eq hrep rfl)
  have hneumann :
      (1 : ℚ) ≤ ∑ p ∈ T.sigma S, ((stabilizer G p.1).index : ℚ)⁻¹ :=
    Subgroup.one_le_sum_inv_index_of_leftCoset_cover hcovers
  have hsum_eq :
      (∑ p ∈ T.sigma S, ((stabilizer G p.1).index : ℚ)⁻¹) =
        ∑ f ∈ T, ((orbit G f ∩ X).ncard : ℚ) * ((orbit G f).ncard : ℚ)⁻¹ := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, index_stabilizer_eq_ncard_orbit]
    congr 1
    have hncard : (orbit G f ∩ X).ncard = (S f).card :=
      Set.ncard_eq_toFinset_card (orbit G f ∩ X) (hX_fin.subset Set.inter_subset_right)
    exact_mod_cast hncard.symm
  rw [hsum_eq] at hneumann
  by_contra hdisj
  have hnot_mem : ∀ f ∈ T, f ∉ invariantHittingSet G m X := by
    intro f hfT hfY
    exact hdisj ⟨f, hF_fin.mem_toFinset.mp hfT, hfY⟩
  have hterm_lt : ∀ f ∈ T,
      ((orbit G f ∩ X).ncard : ℚ) * ((orbit G f).ncard : ℚ)⁻¹ < (m : ℚ)⁻¹ := by
    intro f hfT
    have hm_q : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
    by_cases hfin : (orbit G f).Finite
    · have hnot : ¬ (orbit G f).ncard ≤ m * (orbit G f ∩ X).ncard := fun hle ↦
        hnot_mem f hfT ⟨hfin, hle⟩
      have hlt_nat : m * (orbit G f ∩ X).ncard < (orbit G f).ncard := Nat.lt_of_not_ge hnot
      have horb_pos : (0 : ℚ) < ((orbit G f).ncard : ℚ) :=
        Nat.cast_pos.mpr ((Set.ncard_pos hfin).mpr (nonempty_orbit f))
      have hlt_q : (m : ℚ) * ((orbit G f ∩ X).ncard : ℚ) < ((orbit G f).ncard : ℚ) := by
        exact_mod_cast hlt_nat
      rw [← div_eq_mul_inv, ← one_div, div_lt_div_iff₀ horb_pos hm_q, one_mul, mul_comm]
      exact hlt_q
    · have hinf : (orbit G f).Infinite := hfin
      rw [hinf.ncard, Nat.cast_zero, inv_zero, mul_zero]
      exact inv_pos.mpr hm_q
  have hT_ne : T.Nonempty := by
    obtain ⟨f, hf⟩ := hF_ne
    exact ⟨f, hF_fin.mem_toFinset.mpr hf⟩
  have hsum_lt :
      ∑ f ∈ T, ((orbit G f ∩ X).ncard : ℚ) * ((orbit G f).ncard : ℚ)⁻¹ <
        (T.card : ℚ) * (m : ℚ)⁻¹ := by
    refine (Finset.sum_lt_sum_of_nonempty hT_ne hterm_lt).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hT_le_m : (T.card : ℚ) ≤ (m : ℚ) := by
    have hcard_eq : F.ncard = T.card := Set.ncard_eq_toFinset_card F hF_fin
    exact_mod_cast hcard_eq ▸ hF_le
  have hm_q : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
  have hcard_inv_le : (T.card : ℚ) * (m : ℚ)⁻¹ ≤ 1 := by
    calc
      (T.card : ℚ) * (m : ℚ)⁻¹ ≤ (m : ℚ) * (m : ℚ)⁻¹ :=
        mul_le_mul_of_nonneg_right hT_le_m (inv_nonneg.mpr hm_q.le)
      _ = 1 := mul_inv_cancel₀ hm_q.ne'
  exact (hneumann.trans_lt (hsum_lt.trans_le hcard_inv_le)).false

/-- **Klyachko–Luneva invariant transversal theorem (`sSup` form)**: if `ℱ : Set (Set U)` is a
$G$-invariant family of finite subsets whose cardinalities `Set.ncard '' ℱ` are bounded above, and
`X : Set U` is a finite hitting set of `ℱ`, then
`PaperLib.MulAction.invariantHittingSet G (sSup (Set.ncard '' ℱ)) X` is a hitting set of `ℱ`. -/
theorem isHittingSet_invariantHittingSet {ℱ : Set (Set U)}
    (hℱ_inv : IsInvariantSet G ℱ)
    (hℱ_fin : ∀ F ∈ ℱ, F.Finite) (hbdd : BddAbove (Set.ncard '' ℱ)) {X : Set U}
    (hX_fin : X.Finite) (hX_hit : Set.IsHittingSet ℱ X) :
    Set.IsHittingSet ℱ (invariantHittingSet G (sSup (Set.ncard '' ℱ)) X) :=
  isHittingSet_invariantHittingSet_of_forall_ncard_le hℱ_inv hℱ_fin
    (fun F hF ↦ le_csSup hbdd ⟨F, hF, rfl⟩) hX_fin hX_hit

/-- Existential Klyachko–Luneva invariant transversal theorem for a uniform cardinality bound `m`:
if `ℱ : Set (Set U)` is a $G$-invariant family of finite subsets of cardinality `≤ m` admitting a
finite hitting set `X`, then `ℱ` admits a finite $G$-invariant hitting set `Y` with
`Y.ncard ≤ X.ncard * m`. -/
theorem exists_isInvariantSet_isHittingSet_ncard_le_of_forall_ncard_le {ℱ : Set (Set U)}
    (hℱ_inv : IsInvariantSet G ℱ) (hℱ_fin : ∀ F ∈ ℱ, F.Finite) {m : ℕ}
    (hm : ∀ F ∈ ℱ, F.ncard ≤ m) {X : Set U} (hX_fin : X.Finite)
    (hX_hit : Set.IsHittingSet ℱ X) :
    ∃ Y : Set U,
      Y.Finite ∧ IsInvariantSet G Y ∧ Set.IsHittingSet ℱ Y ∧
        Y.ncard ≤ X.ncard * m :=
  ⟨invariantHittingSet G m X,
    finite_invariantHittingSet hX_fin m,
    isInvariantSet_invariantHittingSet m X,
    isHittingSet_invariantHittingSet_of_forall_ncard_le hℱ_inv hℱ_fin hm hX_fin hX_hit,
    ncard_invariantHittingSet_le hX_fin m⟩

/-- **Existential Klyachko–Luneva invariant transversal theorem**: if `ℱ : Set (Set U)` is a
$G$-invariant family of finite subsets with `BddAbove (Set.ncard '' ℱ)` and `X : Set U` is a finite
hitting set of `ℱ`, then there exists a finite $G$-invariant hitting set `Y : Set U` of `ℱ`
satisfying `Y.ncard ≤ X.ncard * sSup (Set.ncard '' ℱ)`. -/
theorem exists_isInvariantSet_isHittingSet_ncard_le {ℱ : Set (Set U)}
    (hℱ_inv : IsInvariantSet G ℱ) (hℱ_fin : ∀ F ∈ ℱ, F.Finite)
    (hbdd : BddAbove (Set.ncard '' ℱ)) {X : Set U} (hX_fin : X.Finite)
    (hX_hit : Set.IsHittingSet ℱ X) :
    ∃ Y : Set U, Y.Finite ∧ IsInvariantSet G Y ∧ Set.IsHittingSet ℱ Y ∧
      Y.ncard ≤ X.ncard * sSup (Set.ncard '' ℱ) :=
  exists_isInvariantSet_isHittingSet_ncard_le_of_forall_ncard_le hℱ_inv hℱ_fin
    (fun F hF ↦ le_csSup hbdd ⟨F, hF, rfl⟩) hX_fin hX_hit

end KlyachkoLuneva

section ConcreteWitnesses

/-- Under the full symmetric group `Equiv.Perm (Fin 5)` acting on `Fin 5` with singleton hitting
set `X = {0}` (hitting `ℱ = {Set.univ}`) and `m = 5`, the threshold set
`PaperLib.MulAction.invariantHittingSet (Equiv.Perm (Fin 5)) 5 {0}` equals `Set.univ`. -/
theorem invariantHittingSet_perm_fin_five_singleton_zero :
    invariantHittingSet (Equiv.Perm (Fin 5)) 5 ({0} : Set (Fin 5)) = Set.univ := by
  ext y
  simp [mem_invariantHittingSet_iff, orbit_eq_univ]

/-- Sharpness witness for the Klyachko–Luneva cardinality bound on `Fin 5`: under
`Equiv.Perm (Fin 5)` with `X = {0}` and `m = 5`, the threshold set has cardinality `5 = 1 * 5`. -/
theorem ncard_invariantHittingSet_perm_fin_five_singleton_zero :
    (invariantHittingSet (Equiv.Perm (Fin 5)) 5 ({0} : Set (Fin 5))).ncard = 5 := by
  rw [invariantHittingSet_perm_fin_five_singleton_zero, Set.ncard_univ, Nat.card_fin]

private lemma zpow_finRotate_four_sq_mod (k : ℤ) :
    ∃ r : Fin 2, (finRotate 4 ^ 2) ^ k = (finRotate 4 ^ 2) ^ (r : ℕ) := by
  have hord : (finRotate 4 ^ 2) ^ (2 : ℕ) = 1 := by decide
  have h0 : 0 ≤ k % 2 := Int.emod_nonneg k (by decide)
  have : k % 2 < 2 := Int.emod_lt_of_pos k (by decide)
  refine ⟨⟨(k % 2).toNat, by lia⟩, ?_⟩
  dsimp only
  rw [← zpow_natCast (finRotate 4 ^ 2) (k % 2).toNat, Int.toNat_of_nonneg h0]
  have hk : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
  conv_lhs => rw [hk, zpow_add, zpow_mul]
  have hord_z : (finRotate 4 ^ 2) ^ (2 : ℤ) = 1 := hord
  rw [hord_z, one_zpow, one_mul]

private lemma orbit_zpowers_finRotate_four_sq_zero :
    orbit (Subgroup.zpowers (finRotate 4 ^ 2)) (0 : Fin 4) = {0, 2} := by
  ext x
  simp only [mem_orbit_iff, Subtype.exists, Subgroup.mem_zpowers_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, ⟨k, rfl⟩, rfl⟩
    obtain ⟨r, hr⟩ := zpow_finRotate_four_sq_mod k
    change ((finRotate 4 ^ 2) ^ k) (0 : Fin 4) = 0 ∨ ((finRotate 4 ^ 2) ^ k) (0 : Fin 4) = 2
    rw [hr]
    fin_cases r <;> decide
  · rintro (rfl | rfl)
    · exact ⟨1, ⟨0, rfl⟩, rfl⟩
    · exact ⟨finRotate 4 ^ 2, ⟨1, zpow_one _⟩, by decide⟩

private lemma orbit_zpowers_finRotate_four_sq_one :
    orbit (Subgroup.zpowers (finRotate 4 ^ 2)) (1 : Fin 4) = {1, 3} := by
  ext x
  simp only [mem_orbit_iff, Subtype.exists, Subgroup.mem_zpowers_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, ⟨k, rfl⟩, rfl⟩
    obtain ⟨r, hr⟩ := zpow_finRotate_four_sq_mod k
    change ((finRotate 4 ^ 2) ^ k) (1 : Fin 4) = 1 ∨ ((finRotate 4 ^ 2) ^ k) (1 : Fin 4) = 3
    rw [hr]
    fin_cases r <;> decide
  · rintro (rfl | rfl)
    · exact ⟨1, ⟨0, rfl⟩, rfl⟩
    · exact ⟨finRotate 4 ^ 2, ⟨1, zpow_one _⟩, by decide⟩

/-- Strict-inequality witness on `Fin 4` with `X = {0, 2}` and `m = 2`: under the half-turn
subgroup `Subgroup.zpowers (finRotate 4 ^ 2)` (acting on the $4$-cycle edges
`{{0,1},{1,2},{2,3},{3,0}}` hit by `X = {0, 2}`), the threshold set equals `{0, 2}` of cardinality
`2 < 4 = ({0, 2} : Set (Fin 4)).ncard * 2`. -/
theorem ncard_invariantHittingSet_zpowers_finRotate_sq_fin_four_lt :
    (invariantHittingSet (Subgroup.zpowers (finRotate 4 ^ 2)) 2
        ({0, 2} : Set (Fin 4))).ncard <
      ({0, 2} : Set (Fin 4)).ncard * 2 := by
  have heq :
      invariantHittingSet (Subgroup.zpowers (finRotate 4 ^ 2)) 2 ({0, 2} : Set (Fin 4)) =
        {0, 2} := by
    ext y
    fin_cases y
    · simp [mem_invariantHittingSet_iff, orbit_zpowers_finRotate_four_sq_zero]
    · have horb := orbit_zpowers_finRotate_four_sq_one
      have hdisj : ({1, 3} : Set (Fin 4)) ∩ {0, 2} = ∅ := by
        ext z; fin_cases z <;> simp
      simp [mem_invariantHittingSet_iff, horb, hdisj]
    · have horb : orbit (Subgroup.zpowers (finRotate 4 ^ 2)) (2 : Fin 4) = {0, 2} := by
        rw [← orbit_zpowers_finRotate_four_sq_zero, orbit_eq_iff,
          orbit_zpowers_finRotate_four_sq_zero]
        simp
      simp [mem_invariantHittingSet_iff, horb]
    · have horb : orbit (Subgroup.zpowers (finRotate 4 ^ 2)) (3 : Fin 4) = {1, 3} := by
        rw [← orbit_zpowers_finRotate_four_sq_one, orbit_eq_iff,
          orbit_zpowers_finRotate_four_sq_one]
        simp
      have hdisj : ({1, 3} : Set (Fin 4)) ∩ {0, 2} = ∅ := by
        ext z; fin_cases z <;> simp
      simp [mem_invariantHittingSet_iff, horb, hdisj]
  have hpair : ({0, 2} : Set (Fin 4)).ncard = 2 := Set.ncard_pair (by decide)
  rw [heq, hpair]
  decide

private lemma orbit_zpowers_finRotate_four_eq_univ (y : Fin 4) :
    orbit (Subgroup.zpowers (finRotate 4)) y = Set.univ := by
  have h0 : orbit (Subgroup.zpowers (finRotate 4)) (0 : Fin 4) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true, mem_orbit_iff, Subtype.exists]
    fin_cases x
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
    · exact ⟨finRotate 4, Subgroup.mem_zpowers _, by decide⟩
    · exact ⟨finRotate 4 ^ 2, Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 2, by decide⟩
    · exact ⟨finRotate 4 ^ 3, Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 3, by decide⟩
  have hy : y ∈ orbit (Subgroup.zpowers (finRotate 4)) (0 : Fin 4) := h0 ▸ Set.mem_univ y
  exact (orbit_eq_iff.mpr hy).trans h0

/-- Strict-inequality witness for the transitive cyclic rotation group
`Subgroup.zpowers (finRotate 4)` on `Fin 4`: for `X = {0, 1, 2}` and `m = 2`, the threshold set is
`Set.univ` of cardinality `4 < 6 = ({0, 1, 2} : Set (Fin 4)).ncard * 2`. -/
theorem ncard_invariantHittingSet_zpowers_finRotate_fin_four_lt :
    (invariantHittingSet (Subgroup.zpowers (finRotate 4)) 2
        ({0, 1, 2} : Set (Fin 4))).ncard <
      ({0, 1, 2} : Set (Fin 4)).ncard * 2 := by
  have hX : ({0, 1, 2} : Set (Fin 4)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
  have heq :
      invariantHittingSet (Subgroup.zpowers (finRotate 4)) 2 ({0, 1, 2} : Set (Fin 4)) =
        Set.univ := by
    ext y
    simp [mem_invariantHittingSet_iff, orbit_zpowers_finRotate_four_eq_univ y, Set.toFinite, hX]
  rw [heq, Set.ncard_univ, Nat.card_fin, hX]
  decide

/-- Strict-inequality witness on `Fin 3`: under `Equiv.Perm (Fin 3)` acting on `Fin 3` with
`X = {0, 1}` (hitting all $2$-element subsets) and `m = 2`, the threshold set is `Set.univ` of
cardinality `3 < 4 = ({0, 1} : Set (Fin 3)).ncard * 2`. -/
theorem ncard_invariantHittingSet_perm_fin_three_lt :
    (invariantHittingSet (Equiv.Perm (Fin 3)) 2 ({0, 1} : Set (Fin 3))).ncard <
      ({0, 1} : Set (Fin 3)).ncard * 2 := by
  have hX : ({0, 1} : Set (Fin 3)).ncard = 2 := Set.ncard_pair (by decide)
  have heq :
      invariantHittingSet (Equiv.Perm (Fin 3)) 2 ({0, 1} : Set (Fin 3)) = Set.univ := by
    ext y
    simp [mem_invariantHittingSet_iff, orbit_eq_univ, Set.toFinite, hX]
  rw [heq, Set.ncard_univ, Nat.card_fin, hX]
  decide

end ConcreteWitnesses

end PaperLib.MulAction
