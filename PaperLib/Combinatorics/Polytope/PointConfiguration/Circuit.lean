module

public import PaperLib.Combinatorics.Polytope.PointConfiguration.Basic

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Circuits, Oriented Radon Partitions, Corank-1 Configurations, and Equimodular Exchange

Circuit and oriented-circuit theory of finite point configurations $A : J \to \mathbb{R}^\iota$,
culminating in De Loera–Rambau–Santos Lemma 2.4.2 (the complete classification of triangulations
of corank-1 configurations into the two complementary circuit-side triangulations) and the
equimodular circuit basis-exchange theorem (`isUnimodularSimplex_of_circuits_pm_one`).

## Main definitions

- `PaperLib.PointConfiguration.IsAffinelyDependentSet`, `PaperLib.PointConfiguration.IsCircuit`,
  `PaperLib.PointConfiguration.IsAffineDepVec`: affinely dependent subsets, minimal affinely
  dependent subsets (circuits), and nonzero homogeneous affine dependence vectors.
- `PaperLib.PointConfiguration.IsOrientedCircuit`: oriented Radon partitions $(Z_+, Z_-)$ of a
  circuit.
- `PaperLib.PointConfiguration.IsCorankOne`, `PaperLib.PointConfiguration.corankOneTriangulation`:
  corank-1 point configurations and their two candidate circuit-side triangulations.

## Main results

- `PaperLib.PointConfiguration.IsCircuit.two_le_card`,
  `PaperLib.PointConfiguration.IsCircuit.card_le`,
  `PaperLib.PointConfiguration.IsCircuit.affineIndependent_erase`,
  `PaperLib.PointConfiguration.IsCircuit.affineSpan_erase_eq`,
  `PaperLib.PointConfiguration.IsCircuit.exists_isAffineDepVec`,
  `PaperLib.PointConfiguration.IsCircuit.exists_ne_zero_eq_smul`: cardinality bounds
  $2 \le |Z| \le |\iota| + 2$, independence and affine-span preservation on erasing any element,
  and existence and scalar uniqueness of circuit dependence vectors.
- `PaperLib.PointConfiguration.IsOrientedCircuit.symm`,
  `PaperLib.PointConfiguration.IsCircuit.exists_isOrientedCircuit`,
  `PaperLib.PointConfiguration.IsOrientedCircuit.eq_or_eq_swap`,
  `PaperLib.PointConfiguration.existsUnique_mem_inter_simplexHull_of_isOrientedCircuit`: oriented
  Radon partitions $(Z_+, Z_-)$, uniqueness up to swapping sides, nonemptiness of both sides, and
  uniqueness of the Radon intersection point in $\mathrm{conv}(A(Z_+)) \cap \mathrm{conv}(A(Z_-))$.
- `PaperLib.PointConfiguration.existsUnique_isCircuit_of_isCorankOne`,
  `PaperLib.PointConfiguration.corankOneTriangulation_ne_of_isOrientedCircuit`,
  `PaperLib.PointConfiguration.isTriangulation_corankOneTriangulation_left`,
  `PaperLib.PointConfiguration.isTriangulation_corankOneTriangulation_right`,
  `PaperLib.PointConfiguration.isTriangulation_iff_of_isCorankOne`: De Loera–Rambau–Santos
  Lemma 2.4.2 proving that `corankOneTriangulation Zpos` and `corankOneTriangulation Zneg` are
  the unique two triangulations of a corank-1 configuration.
- `PaperLib.PointConfiguration.abs_mul_normalizedSimplexVolume_insert_erase_eq`,
  `PaperLib.PointConfiguration.normalizedSimplexVolume_eq_of_circuits_pm_one`,
  `PaperLib.PointConfiguration.isUnimodularSimplex_of_circuits_pm_one`,
  `PaperLib.PointConfiguration.isUnimodularTriangulation_of_circuits_pm_one`: circuit
  basis-exchange volume ratio identity and unimodularity of all full simplices and triangulations
  when every circuit admits a $\{0, \pm 1\}$ dependence vector and one unimodular simplex exists.
- `PaperLib.PointConfiguration.isCorankOne_unitSquareConfig`,
  `PaperLib.PointConfiguration.isOrientedCircuit_unitSquareConfig`: concrete corank-1 and
  oriented-circuit verification on the 2-dimensional unit square.

## References

- J. A. De Loera, J. Rambau, and F. Santos, *Triangulations: Structures for Algorithms and
  Applications*, Springer, 2010 (`DOI 10.1007/978-3-642-12971-1`).
- I. M. Gelfand, M. M. Kapranov, and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, 1994 (`DOI 10.1007/978-0-8176-4771-1`).
- L. J. Billera, P. Filliman, and B. Sturmfels, *Constructions and complexity of secondary
  polytopes*, Adv. Math. 83 (1990), 155–179 (`DOI 10.1016/0001-8708(90)90077-z`).
- J. Matoušek, *Lectures on Discrete Geometry*, Springer, 2002
  (`DOI 10.1007/978-1-4613-0039-7`).
-/

public section

namespace PaperLib.PointConfiguration

/-! ### 1. Affinely Dependent Subsets, Circuits, and Dependence Vectors -/

section Circuits

variable {J ι : Type*}

/-- A finite subset `s : Finset J` is affinely dependent in `A` if the indexed family
`fun j : s ↦ A j.1` is not affinely independent over `ℝ`. -/
def IsAffinelyDependentSet (A : J → (ι → ℝ)) (s : Finset J) : Prop :=
  ¬ AffineIndependent ℝ (fun j : s ↦ A j.1)

/-- Definitional unfolding of `PaperLib.PointConfiguration.IsAffinelyDependentSet`. -/
theorem isAffinelyDependentSet_def (A : J → (ι → ℝ)) (s : Finset J) :
    IsAffinelyDependentSet A s = ¬ AffineIndependent ℝ (fun j : s ↦ A j.1) := by rfl

lemma isAffinelyDependentSet_iff {A : J → (ι → ℝ)} {s : Finset J} :
    IsAffinelyDependentSet A s ↔ ¬ AffineIndependent ℝ (fun j : s ↦ A j.1) := Iff.rfl

/-- Upward closure of `IsAffinelyDependentSet` under subset inclusion. -/
theorem IsAffinelyDependentSet.mono {A : J → (ι → ℝ)} {s₁ s₂ : Finset J}
    (hs₁ : IsAffinelyDependentSet A s₁) (hsub : s₁ ⊆ s₂) :
    IsAffinelyDependentSet A s₂ := by
  intro hind₂
  let emb : s₁ ↪ s₂ :=
    ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  exact hs₁ (hind₂.comp_embedding emb)

@[simp]
lemma not_isAffinelyDependentSet_empty (A : J → (ι → ℝ)) :
    ¬ IsAffinelyDependentSet A ∅ := by
  rw [isAffinelyDependentSet_iff, not_not]
  exact affineIndependent_of_subsingleton ℝ _

@[simp]
lemma not_isAffinelyDependentSet_singleton (A : J → (ι → ℝ)) (j : J) :
    ¬ IsAffinelyDependentSet A {j} := by
  rw [isAffinelyDependentSet_iff, not_not]
  exact affineIndependent_of_subsingleton ℝ _

/-- Any subset of cardinality strictly exceeding `Fintype.card ι + 1` is affinely dependent in
`ι → ℝ`. -/
theorem isAffinelyDependentSet_of_card_gt [Fintype ι] (A : J → (ι → ℝ)) {s : Finset J}
    (hs : Fintype.card ι + 1 < s.card) : IsAffinelyDependentSet A s := by
  intro hind
  have hs_pos : 0 < s.card := by omega
  have hcard : Fintype.card s = (s.card - 1) + 1 := by
    rw [Fintype.card_coe]
    omega
  have hfr := hind.finrank_vectorSpan hcard
  have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range fun j : s ↦ A j.1)) ≤
      Fintype.card ι := by
    simpa [Module.finrank_pi] using
      Submodule.finrank_le (vectorSpan ℝ (Set.range fun j : s ↦ A j.1))
  omega

/-- A **circuit** of `A` is an inclusion-minimal affinely dependent subset `Z : Finset J`. -/
def IsCircuit (A : J → (ι → ℝ)) (Z : Finset J) : Prop :=
  Minimal (IsAffinelyDependentSet A) Z

/-- Definitional unfolding of `PaperLib.PointConfiguration.IsCircuit`. -/
theorem isCircuit_def (A : J → (ι → ℝ)) (Z : Finset J) :
    IsCircuit A Z = Minimal (IsAffinelyDependentSet A) Z := by rfl

lemma isCircuit_iff {A : J → (ι → ℝ)} {Z : Finset J} :
    IsCircuit A Z ↔
      IsAffinelyDependentSet A Z ∧ ∀ ⦃Y : Finset J⦄, IsAffinelyDependentSet A Y → Y ⊆ Z → Z ⊆ Y :=
  Iff.rfl

/-- Every circuit is affinely dependent. -/
theorem IsCircuit.isAffinelyDependentSet {A : J → (ι → ℝ)} {Z : Finset J}
    (hZ : IsCircuit A Z) : IsAffinelyDependentSet A Z :=
  hZ.prop

/-- Minimality of a circuit: no proper subset of `Z` is affinely dependent. -/
theorem IsCircuit.eq_of_subset {A : J → (ι → ℝ)} {Z Y : Finset J}
    (hZ : IsCircuit A Z) (hY : IsAffinelyDependentSet A Y) (hsub : Y ⊆ Z) : Y = Z :=
  Finset.Subset.antisymm hsub (hZ.le_of_le hY hsub)

/-- Every affinely dependent finite subset contains a circuit. -/
theorem exists_subset_isCircuit_of_isAffinelyDependentSet
    {A : J → (ι → ℝ)} {s : Finset J} (hs : IsAffinelyDependentSet A s) :
    ∃ Z ⊆ s, IsCircuit A Z := by
  classical
  let D : Finset (Finset J) := s.powerset.filter (IsAffinelyDependentSet A)
  have hD : D.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hs⟩⟩
  obtain ⟨Z, hZD, hZmin⟩ := D.exists_min_image Finset.card hD
  rcases Finset.mem_filter.mp hZD with ⟨hZs_pow, hZdep⟩
  have hZs : Z ⊆ s := Finset.mem_powerset.mp hZs_pow
  refine ⟨Z, hZs, hZdep, fun Y hYdep hYZ ↦ ?_⟩
  have hYD : Y ∈ D :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hYZ.trans hZs), hYdep⟩
  have hcard : Z.card ≤ Y.card := hZmin Y hYD
  exact (Finset.eq_of_subset_of_card_le hYZ hcard).symm.subset

/-- A finite subset is affinely dependent if and only if it contains a circuit. -/
theorem isAffinelyDependentSet_iff_exists_subset_isCircuit
    {A : J → (ι → ℝ)} {s : Finset J} :
    IsAffinelyDependentSet A s ↔ ∃ Z ⊆ s, IsCircuit A Z :=
  ⟨exists_subset_isCircuit_of_isAffinelyDependentSet,
    fun ⟨_, hZs, hZ⟩ ↦ hZ.isAffinelyDependentSet.mono hZs⟩

/-- Every circuit has at least two elements. -/
theorem IsCircuit.two_le_card {A : J → (ι → ℝ)} {Z : Finset J} (hZ : IsCircuit A Z) :
    2 ≤ Z.card := by
  by_contra hlt
  have hle : Z.card ≤ 1 := by omega
  have hsub : (Z : Set J).Subsingleton := Finset.card_le_one.mp hle
  have : Subsingleton Z := hsub.coe_sort
  exact hZ.isAffinelyDependentSet (affineIndependent_of_subsingleton ℝ _)

/-- Every circuit is nonempty. -/
theorem IsCircuit.nonempty {A : J → (ι → ℝ)} {Z : Finset J} (hZ : IsCircuit A Z) :
    Z.Nonempty := by
  have h2 := hZ.two_le_card
  exact Finset.card_pos.mp (by omega)

/-- Every circuit in `ι → ℝ` has cardinality at most `Fintype.card ι + 2`. -/
theorem IsCircuit.card_le [Fintype ι] {A : J → (ι → ℝ)} {Z : Finset J} (hZ : IsCircuit A Z) :
    Z.card ≤ Fintype.card ι + 2 := by
  by_contra hgt
  have hle : Fintype.card ι + 2 ≤ Z.card := by omega
  obtain ⟨Y, hYZ, hYcard⟩ := Finset.exists_subset_card_eq hle
  have hYdep : IsAffinelyDependentSet A Y :=
    isAffinelyDependentSet_of_card_gt A (by omega)
  have hZY := hZ.eq_of_subset hYdep hYZ
  rw [hZY] at hYcard
  omega

/-- Erasing any element of a circuit yields an affinely independent subset. -/
theorem IsCircuit.affineIndependent_erase [DecidableEq J] {A : J → (ι → ℝ)} {Z : Finset J}
    (hZ : IsCircuit A Z) {z : J} (hz : z ∈ Z) :
    AffineIndependent ℝ (fun j : Z.erase z ↦ A j.1) := by
  by_contra hdep
  have heq := hZ.eq_of_subset hdep (Finset.erase_subset z Z)
  have hmem : z ∈ Z.erase z := heq.symm ▸ hz
  exact (Finset.notMem_erase z Z) hmem

/-- Erasing any element `z ∈ Z` of a circuit preserves its affine span. -/
theorem IsCircuit.affineSpan_erase_eq [DecidableEq J] {A : J → (ι → ℝ)} {Z : Finset J}
    (hZ : IsCircuit A Z) {z : J} (hz : z ∈ Z) :
    affineSpan ℝ (A '' ((Z.erase z : Finset J) : Set J)) = affineSpan ℝ (A '' (Z : Set J)) := by
  refine le_antisymm (affineSpan_mono ℝ (Set.image_mono (Finset.erase_subset z Z))) ?_
  rw [affineSpan_le]
  rintro _ ⟨j, hjZ : j ∈ Z, rfl⟩
  by_cases hjz : j = z
  · subst hjz
    have hnot : ¬ AffineIndependent ℝ (fun x : Z ↦ A x.1) := hZ.isAffinelyDependentSet
    rw [affineIndependent_iff_of_fintype] at hnot
    push Not at hnot
    obtain ⟨u, hu_sum, hu_vsub, x₀, hx₀⟩ := hnot
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hu_sum 0,
      Finset.weightedVSubOfPoint_apply] at hu_vsub
    simp only [vsub_eq_sub, sub_zero] at hu_vsub
    let v : J → ℝ := fun k ↦ if hk : k ∈ Z then u ⟨k, hk⟩ else 0
    have hv_sum : ∑ k ∈ Z, v k = 0 := by
      rw [← hu_sum, ← Finset.sum_attach Z]
      exact Finset.sum_congr rfl fun x _ ↦ dite_eq_left x.2
    have hv_vec : ∑ k ∈ Z, v k • A k = 0 := by
      rw [← hu_vsub, ← Finset.sum_attach Z]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [v, x.2]
    have hv_split_sum : v j + ∑ k ∈ Z.erase j, v k = 0 := by
      rw [Finset.add_sum_erase Z v hjZ, hv_sum]
    have hv_split_vec : v j • A j + ∑ k ∈ Z.erase j, v k • A k = 0 := by
      rw [Finset.add_sum_erase Z (fun k ↦ v k • A k) hjZ, hv_vec]
    have hvj : v j ≠ 0 := by
      intro hvj0
      have hind := hZ.affineIndependent_erase hjZ
      rw [affineIndependent_iff_of_fintype] at hind
      let u' : Z.erase j → ℝ := fun y ↦ v y.1
      have hu'_sum : ∑ y : Z.erase j, u' y = 0 := by
        change ∑ y ∈ (Z.erase j).attach, v y.1 = 0
        rw [Finset.sum_attach]
        linarith
      have hu'_vsub : Finset.univ.weightedVSub (fun y : Z.erase j ↦ A y.1) u' = 0 := by
        rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hu'_sum 0,
          Finset.weightedVSubOfPoint_apply]
        simp only [vsub_eq_sub, sub_zero, u']
        change ∑ x ∈ (Z.erase j).attach, v x.1 • A x.1 = 0
        rw [Finset.sum_attach (Z.erase j) (fun k ↦ v k • A k)]
        have h1 : ∑ k ∈ Z.erase j, v k • A k = 0 := by
          rw [hvj0, zero_smul, zero_add] at hv_split_vec
          exact hv_split_vec
        exact h1
      have hx₀_ne : x₀.1 ≠ j := by
        rintro rfl
        have hvj_eq : v x₀.1 = u x₀ := dite_eq_left x₀.2
        exact hx₀ (hvj_eq ▸ hvj0)
      have hy₀ : x₀.1 ∈ Z.erase j := Finset.mem_erase.mpr ⟨hx₀_ne, x₀.2⟩
      have h0 := hind u' hu'_sum hu'_vsub ⟨x₀.1, hy₀⟩
      have hvx₀ : v x₀.1 = u x₀ := dite_eq_left x₀.2
      exact hx₀ (hvx₀ ▸ h0)
    let w : J → ℝ := fun k ↦ -(v k / v j)
    have hw_sum : ∑ k ∈ Z.erase j, w k = 1 := by
      simp only [w]
      rw [Finset.sum_neg_distrib, ← Finset.sum_div]
      have hsum_er : ∑ k ∈ Z.erase j, v k = -v j := by linarith
      rw [hsum_er, neg_div_self hvj, neg_neg]
    have hw_comb : (Z.erase j).affineCombination ℝ A w = A j := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
      ext i
      have hi := congrFun hv_split_vec i
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        Pi.zero_apply, w] at hi ⊢
      have hsum_i : ∑ x ∈ Z.erase j, -(v x / v j) * A x i =
          -(∑ x ∈ Z.erase j, v x * A x i) / v j := by
        calc
          ∑ x ∈ Z.erase j, -(v x / v j) * A x i
            = ∑ x ∈ Z.erase j, -(v x * A x i) / v j :=
                Finset.sum_congr rfl fun x _ ↦ by ring
          _ = -(∑ x ∈ Z.erase j, v x * A x i) / v j := by
                rw [← Finset.sum_div, Finset.sum_neg_distrib]
      rw [hsum_i]
      have hsub_i : ∑ x ∈ Z.erase j, v x * A x i = -(v j * A j i) := by linarith
      rw [hsub_i, neg_neg, mul_div_cancel_left₀ _ hvj]
    rw [← hw_comb]
    exact affineCombination_mem_affineSpan_image hw_sum (fun _ hk hnot' ↦ (hnot' hk).elim) A
  · exact subset_affineSpan ℝ _ ⟨j, Finset.mem_erase.mpr ⟨hjz, hjZ⟩, rfl⟩

/-- A nonzero vector `w : J → ℝ` is an affine dependence vector of `A` if `∑ j, w j = 0` and
`∑ j, w j • A j = 0`. -/
@[expose] def IsAffineDepVec [Fintype J] (A : J → (ι → ℝ)) (w : J → ℝ) : Prop :=
  w ≠ 0 ∧ ∑ j, w j = 0 ∧ ∑ j, w j • A j = 0

/-- Definitional unfolding of `PaperLib.PointConfiguration.IsAffineDepVec`. -/
theorem isAffineDepVec_def [Fintype J] (A : J → (ι → ℝ)) (w : J → ℝ) :
    IsAffineDepVec A w = (w ≠ 0 ∧ ∑ j, w j = 0 ∧ ∑ j, w j • A j = 0) := rfl

lemma isAffineDepVec_iff [Fintype J] {A : J → (ι → ℝ)} {w : J → ℝ} :
    IsAffineDepVec A w ↔ w ≠ 0 ∧ ∑ j, w j = 0 ∧ ∑ j, w j • A j = 0 := Iff.rfl

/-- Nonzero witness of `IsAffineDepVec`. -/
theorem IsAffineDepVec.ne_zero [Fintype J] {A : J → (ι → ℝ)} {w : J → ℝ}
    (hw : IsAffineDepVec A w) : w ≠ 0 := hw.1

/-- Zero-sum property of `IsAffineDepVec`. -/
theorem IsAffineDepVec.sum_eq_zero [Fintype J] {A : J → (ι → ℝ)} {w : J → ℝ}
    (hw : IsAffineDepVec A w) : ∑ j, w j = 0 := hw.2.1

/-- Vector-sum vanishing of `IsAffineDepVec`. -/
theorem IsAffineDepVec.sum_smul_eq_zero [Fintype J] {A : J → (ι → ℝ)} {w : J → ℝ}
    (hw : IsAffineDepVec A w) : ∑ j, w j • A j = 0 := hw.2.2

/-- Negating an affine dependence vector preserves `IsAffineDepVec`. -/
theorem IsAffineDepVec.neg [Fintype J] {A : J → (ι → ℝ)} {w : J → ℝ}
    (hw : IsAffineDepVec A w) : IsAffineDepVec A (-w) :=
  ⟨neg_ne_zero.mpr hw.1, by simp [hw.2.1], by simp [hw.2.2]⟩

/-- Scaling an affine dependence vector by a nonzero scalar preserves `IsAffineDepVec`. -/
theorem IsAffineDepVec.smul [Fintype J] {A : J → (ι → ℝ)} {w : J → ℝ}
    (hw : IsAffineDepVec A w) {c : ℝ} (hc : c ≠ 0) : IsAffineDepVec A (c • w) := by
  refine ⟨smul_ne_zero hc hw.1, ?_, ?_⟩
  · simp [Pi.smul_apply, ← Finset.mul_sum, hw.2.1]
  · simp [Pi.smul_apply, mul_smul, ← Finset.smul_sum, hw.2.2]

/-- `IsAffinelyDependentSet A s` holds if and only if `A` admits an affine dependence vector
supported inside `s`. -/
theorem isAffinelyDependentSet_iff_exists_isAffineDepVec [Fintype J] {A : J → (ι → ℝ)}
    {s : Finset J} :
    IsAffinelyDependentSet A s ↔
      ∃ w : J → ℝ, IsAffineDepVec A w ∧ Function.support w ⊆ (s : Set J) := by
  classical
  rw [isAffinelyDependentSet_iff, affineIndependent_iff_of_fintype]
  constructor
  · intro hnot
    push Not at hnot
    obtain ⟨u, hu_sum, hu_vsub, x₀, hx₀⟩ := hnot
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hu_sum 0,
      Finset.weightedVSubOfPoint_apply] at hu_vsub
    simp only [vsub_eq_sub, sub_zero] at hu_vsub
    let w : J → ℝ := fun j ↦ if hj : j ∈ s then u ⟨j, hj⟩ else 0
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hx := congrFun hw0 x₀.1
      simp [w, x₀.2, hx₀] at hx
    have hsupp : Function.support w ⊆ (s : Set J) := by
      intro j hj
      by_contra hjs
      exact hj (dite_eq_right hjs)
    have hw_sum : ∑ j, w j = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ s) (fun j _ hj ↦ by simp [w, hj])]
      rw [← hu_sum, ← Finset.sum_attach s]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [w, x.2]
    have hw_vec : ∑ j, w j • A j = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ s) (fun j _ hj ↦ by simp [w, hj])]
      rw [← hu_vsub, ← Finset.sum_attach s]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [w, x.2]
    exact ⟨w, ⟨hw_ne, hw_sum, hw_vec⟩, hsupp⟩
  · rintro ⟨w, ⟨hw_ne, hw_sum, hw_vec⟩, hsupp⟩ hind
    let u : s → ℝ := fun x ↦ w x.1
    have hw_out : ∀ j ∉ s, w j = 0 := fun j hj ↦
      Function.notMem_support.mp fun hm ↦ hj (hsupp hm)
    have hu_sum : ∑ x : s, u x = 0 := by
      change ∑ x ∈ s.attach, w x.1 = 0
      rw [Finset.sum_attach,
        Finset.sum_subset (Finset.subset_univ s) (fun j _ hj ↦ hw_out j hj), hw_sum]
    have hu_vsub : Finset.univ.weightedVSub (fun j : s ↦ A j.1) u = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hu_sum 0,
        Finset.weightedVSubOfPoint_apply]
      simp only [vsub_eq_sub, sub_zero, u]
      change ∑ x ∈ s.attach, w x.1 • A x.1 = 0
      rw [Finset.sum_attach s (fun j ↦ w j • A j),
        Finset.sum_subset (Finset.subset_univ s) (fun j _ hj ↦ by simp [hw_out j hj]), hw_vec]
    have hu0 := hind u hu_sum hu_vsub
    apply hw_ne
    ext j
    by_cases hj : j ∈ s
    · exact hu0 ⟨j, hj⟩
    · exact hw_out j hj

/-- Any affine dependence vector supported inside a circuit `Z` has support equal to `Z`. -/
theorem IsCircuit.support_eq_of_isAffineDepVec [Fintype J] {A : J → (ι → ℝ)} {Z : Finset J}
    (hZ : IsCircuit A Z) {w : J → ℝ} (hw : IsAffineDepVec A w)
    (hsupp : Function.support w ⊆ (Z : Set J)) :
    Function.support w = (Z : Set J) := by
  classical
  let Y : Finset J := Finset.univ.filter fun j ↦ w j ≠ 0
  have hY_coe : (Y : Set J) = Function.support w := by ext j; simp [Y]
  have hYZ : Y ⊆ Z := Finset.coe_subset.mp (hY_coe ▸ hsupp)
  have hYdep : IsAffinelyDependentSet A Y :=
    isAffinelyDependentSet_iff_exists_isAffineDepVec.mpr ⟨w, hw, hY_coe.symm.subset⟩
  rw [← hY_coe, hZ.eq_of_subset hYdep hYZ]

/-- Every circuit `Z` admits an affine dependence vector with support exactly `Z`. -/
theorem IsCircuit.exists_isAffineDepVec [Fintype J] {A : J → (ι → ℝ)} {Z : Finset J}
    (hZ : IsCircuit A Z) :
    ∃ w : J → ℝ, IsAffineDepVec A w ∧ Function.support w = (Z : Set J) := by
  obtain ⟨w, hw, hsupp⟩ :=
    isAffinelyDependentSet_iff_exists_isAffineDepVec.mp hZ.isAffinelyDependentSet
  exact ⟨w, hw, hZ.support_eq_of_isAffineDepVec hw hsupp⟩

/-- Any homogeneous affine relation supported in a circuit `Z` is a scalar multiple of any
`IsAffineDepVec` supported in `Z`. -/
theorem IsCircuit.exists_eq_smul_of_support_subset [Fintype J] {A : J → (ι → ℝ)} {Z : Finset J}
    (hZ : IsCircuit A Z) {w₁ w₂ : J → ℝ} (hw₁ : IsAffineDepVec A w₁)
    (hsupp₁ : Function.support w₁ ⊆ (Z : Set J)) (hw₂_sum : ∑ j, w₂ j = 0)
    (hw₂_vec : ∑ j, w₂ j • A j = 0) (hsupp₂ : Function.support w₂ ⊆ (Z : Set J)) :
    ∃ c : ℝ, w₂ = c • w₁ := by
  classical
  obtain ⟨z, hz⟩ := hZ.nonempty
  have hsupp₁_eq := hZ.support_eq_of_isAffineDepVec hw₁ hsupp₁
  have hw₁z : w₁ z ≠ 0 := Function.mem_support.mp (hsupp₁_eq.symm ▸ hz)
  let c : ℝ := w₂ z / w₁ z
  let u : J → ℝ := w₂ - c • w₁
  refine ⟨c, ?_⟩
  suffices hu0 : u = 0 from sub_eq_zero.mp hu0
  by_contra hu_ne
  have hu_dep : IsAffineDepVec A u := by
    refine ⟨hu_ne, ?_, ?_⟩
    · simp [u, Finset.sum_sub_distrib, ← Finset.mul_sum, hw₂_sum, hw₁.sum_eq_zero]
    · simp [u, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum,
        hw₂_vec, hw₁.sum_smul_eq_zero]
  have hu_supp : Function.support u ⊆ ((Z.erase z : Finset J) : Set J) := by
    intro j hj
    have hjZ : j ∈ Z := by
      by_contra hnot
      have h1 : w₁ j = 0 := Function.notMem_support.mp fun hm ↦ hnot (hsupp₁ hm)
      have h2 : w₂ j = 0 := Function.notMem_support.mp fun hm ↦ hnot (hsupp₂ hm)
      exact hj (by simp [u, h1, h2])
    have hj_ne : j ≠ z := by
      rintro rfl
      exact hj (by simp [u, c, div_mul_cancel₀ _ hw₁z])
    exact Finset.mem_erase.mpr ⟨hj_ne, hjZ⟩
  have hdep_er : IsAffinelyDependentSet A (Z.erase z) :=
    isAffinelyDependentSet_iff_exists_isAffineDepVec.mpr ⟨u, hu_dep, hu_supp⟩
  exact hdep_er (hZ.affineIndependent_erase hz)

/-- Uniqueness up to nonzero scalar multiple of the affine dependence vector of a circuit `Z`. -/
theorem IsCircuit.exists_ne_zero_eq_smul [Fintype J] {A : J → (ι → ℝ)} {Z : Finset J}
    (hZ : IsCircuit A Z) {w₁ w₂ : J → ℝ} (hw₁ : IsAffineDepVec A w₁)
    (hsupp₁ : Function.support w₁ ⊆ (Z : Set J)) (hw₂ : IsAffineDepVec A w₂)
    (hsupp₂ : Function.support w₂ ⊆ (Z : Set J)) :
    ∃ c : ℝ, c ≠ 0 ∧ w₂ = c • w₁ := by
  obtain ⟨c, hc⟩ :=
    hZ.exists_eq_smul_of_support_subset hw₁ hsupp₁ hw₂.sum_eq_zero hw₂.sum_smul_eq_zero hsupp₂
  refine ⟨c, ?_, hc⟩
  rintro rfl
  simp only [zero_smul] at hc
  exact hw₂.ne_zero hc

end Circuits

/-! ### 2. Oriented Circuits (Radon Partitions) & Intersection Uniqueness -/

section OrientedCircuits

variable {J ι : Type*} [Fintype J] [DecidableEq J]

/-- An **oriented circuit** (signed Radon partition) of `A` is a disjoint pair `(Zpos, Zneg)`
whose union is a circuit of `A`, witnessed by an affine dependence vector strictly positive on
`Zpos` and strictly negative on `Zneg`. -/
@[expose] def IsOrientedCircuit (A : J → (ι → ℝ)) (Zpos Zneg : Finset J) : Prop :=
  Disjoint Zpos Zneg ∧ IsCircuit A (Zpos ∪ Zneg) ∧
    ∃ w : J → ℝ, IsAffineDepVec A w ∧
      (∀ j, 0 < w j ↔ j ∈ Zpos) ∧ (∀ j, w j < 0 ↔ j ∈ Zneg)

/-- Definitional unfolding of `PaperLib.PointConfiguration.IsOrientedCircuit`. -/
theorem isOrientedCircuit_def (A : J → (ι → ℝ)) (Zpos Zneg : Finset J) :
    IsOrientedCircuit A Zpos Zneg =
      (Disjoint Zpos Zneg ∧ IsCircuit A (Zpos ∪ Zneg) ∧
        ∃ w : J → ℝ, IsAffineDepVec A w ∧
          (∀ j, 0 < w j ↔ j ∈ Zpos) ∧ (∀ j, w j < 0 ↔ j ∈ Zneg)) := rfl

lemma isOrientedCircuit_iff {A : J → (ι → ℝ)} {Zpos Zneg : Finset J} :
    IsOrientedCircuit A Zpos Zneg ↔
      Disjoint Zpos Zneg ∧ IsCircuit A (Zpos ∪ Zneg) ∧
        ∃ w : J → ℝ, IsAffineDepVec A w ∧
          (∀ j, 0 < w j ↔ j ∈ Zpos) ∧ (∀ j, w j < 0 ↔ j ∈ Zneg) := Iff.rfl

/-- Disjointness of `Zpos` and `Zneg` in an oriented circuit. -/
theorem IsOrientedCircuit.disjoint {A : J → (ι → ℝ)} {Zpos Zneg : Finset J}
    (h : IsOrientedCircuit A Zpos Zneg) : Disjoint Zpos Zneg := h.1

/-- `Zpos ∪ Zneg` is a circuit of `A`. -/
theorem IsOrientedCircuit.isCircuit_union {A : J → (ι → ℝ)} {Zpos Zneg : Finset J}
    (h : IsOrientedCircuit A Zpos Zneg) : IsCircuit A (Zpos ∪ Zneg) := h.2.1

/-- Reversing the orientation swaps `Zpos` and `Zneg`. -/
theorem IsOrientedCircuit.symm {A : J → (ι → ℝ)} {Zpos Zneg : Finset J}
    (h : IsOrientedCircuit A Zpos Zneg) : IsOrientedCircuit A Zneg Zpos := by
  rcases h with ⟨hdisj, hcirc, w, hw, hpos, hneg⟩
  refine ⟨hdisj.symm, Finset.union_comm Zpos Zneg ▸ hcirc, -w, hw.neg, ?_, ?_⟩
  · intro j; simp [hneg]
  · intro j; simp [hpos]

/-- Symmetry equivalence of `IsOrientedCircuit`. -/
theorem isOrientedCircuit_comm {A : J → (ι → ℝ)} {Zpos Zneg : Finset J} :
    IsOrientedCircuit A Zpos Zneg ↔ IsOrientedCircuit A Zneg Zpos :=
  ⟨IsOrientedCircuit.symm, IsOrientedCircuit.symm⟩

omit [Fintype J] in
private lemma support_eq_union_of_sign_iff {Zpos Zneg : Finset J} {w : J → ℝ}
    (hpos : ∀ j, 0 < w j ↔ j ∈ Zpos) (hneg : ∀ j, w j < 0 ↔ j ∈ Zneg) :
    Function.support w = ((Zpos ∪ Zneg : Finset J) : Set J) := by
  ext j
  simp only [Function.mem_support, ne_eq, Finset.coe_union, Set.mem_union, Finset.mem_coe,
    ← hpos, ← hneg]
  exact ⟨fun h ↦ (lt_or_gt_of_ne h).symm, fun h ↦ h.elim ne_of_gt ne_of_lt⟩

/-- Every circuit `Z` admits an orientation `Z = Zpos ∪ Zneg`. -/
theorem IsCircuit.exists_isOrientedCircuit {A : J → (ι → ℝ)} {Z : Finset J}
    (hZ : IsCircuit A Z) :
    ∃ Zpos Zneg : Finset J, IsOrientedCircuit A Zpos Zneg ∧ Zpos ∪ Zneg = Z := by
  obtain ⟨w, hw, hsupp⟩ := hZ.exists_isAffineDepVec
  let Zpos : Finset J := Finset.univ.filter fun j ↦ 0 < w j
  let Zneg : Finset J := Finset.univ.filter fun j ↦ w j < 0
  have hdisj : Disjoint Zpos Zneg :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦
      lt_asymm (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
  have hunion : Zpos ∪ Zneg = Z := by
    ext j
    have hj_supp : w j ≠ 0 ↔ j ∈ Z := by
      simpa [Function.mem_support] using Set.ext_iff.mp hsupp j
    simp only [Finset.mem_union, Zpos, Zneg, Finset.mem_filter, Finset.mem_univ, true_and,
      ← hj_supp]
    exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
  refine ⟨Zpos, Zneg, ⟨hdisj, hunion.symm ▸ hZ, w, hw, ?_, ?_⟩, hunion⟩
  · intro j; simp [Zpos]
  · intro j; simp [Zneg]

/-- An oriented circuit with underlying circuit `Z` is unique up to swapping `(Zpos, Zneg)`. -/
theorem IsOrientedCircuit.eq_or_eq_swap {A : J → (ι → ℝ)}
    {Zpos₁ Zneg₁ Zpos₂ Zneg₂ : Finset J}
    (h₁ : IsOrientedCircuit A Zpos₁ Zneg₁) (h₂ : IsOrientedCircuit A Zpos₂ Zneg₂)
    (hU : Zpos₁ ∪ Zneg₁ = Zpos₂ ∪ Zneg₂) :
    (Zpos₁ = Zpos₂ ∧ Zneg₁ = Zneg₂) ∨ (Zpos₁ = Zneg₂ ∧ Zneg₁ = Zpos₂) := by
  rcases h₁ with ⟨_, hcirc₁, w₁, hw₁, hpos₁, hneg₁⟩
  rcases h₂ with ⟨_, _, w₂, hw₂, hpos₂, hneg₂⟩
  have hsupp₁ := support_eq_union_of_sign_iff hpos₁ hneg₁
  have hsupp₂ := hU ▸ support_eq_union_of_sign_iff hpos₂ hneg₂
  obtain ⟨c, hc_ne, rfl⟩ :=
    hcirc₁.exists_ne_zero_eq_smul hw₁ hsupp₁.subset hw₂ hsupp₂.subset
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · right
    refine ⟨Finset.ext fun j ↦ ?_, Finset.ext fun j ↦ ?_⟩
    · simp only [← hpos₁, ← hneg₂, Pi.smul_apply, smul_eq_mul]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    · simp only [← hneg₁, ← hpos₂, Pi.smul_apply, smul_eq_mul]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  · left
    refine ⟨Finset.ext fun j ↦ ?_, Finset.ext fun j ↦ ?_⟩
    · simp only [← hpos₁, ← hpos₂, Pi.smul_apply, smul_eq_mul]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    · simp only [← hneg₁, ← hneg₂, Pi.smul_apply, smul_eq_mul]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- The positive side `Zpos` of any oriented circuit is nonempty. -/
theorem IsOrientedCircuit.nonempty_left {A : J → (ι → ℝ)} {Zpos Zneg : Finset J}
    (h : IsOrientedCircuit A Zpos Zneg) : Zpos.Nonempty := by
  rcases h with ⟨_, _, w, hw, hpos, _⟩
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hle : ∀ j : J, w j ≤ 0 := fun j ↦ by
    by_contra hgt
    rw [not_le] at hgt
    have hj : j ∈ Zpos := (hpos j).mp hgt
    simp [hempty] at hj
  have hall0 : ∀ j ∈ (Finset.univ : Finset J), -w j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ neg_nonneg.mpr (hle j)).mp
      (by simp [hw.sum_eq_zero])
  exact hw.ne_zero (funext fun j ↦ neg_eq_zero.mp (hall0 j (Finset.mem_univ j)))

/-- The negative side `Zneg` of any oriented circuit is nonempty. -/
theorem IsOrientedCircuit.nonempty_right {A : J → (ι → ℝ)} {Zpos Zneg : Finset J}
    (h : IsOrientedCircuit A Zpos Zneg) : Zneg.Nonempty :=
  h.symm.nonempty_left

/-- Both sides `Zpos` and `Zneg` of an oriented circuit are nonempty. -/
theorem IsOrientedCircuit.nonempty_and_nonempty {A : J → (ι → ℝ)} {Zpos Zneg : Finset J}
    (h : IsOrientedCircuit A Zpos Zneg) : Zpos.Nonempty ∧ Zneg.Nonempty :=
  ⟨h.nonempty_left, h.nonempty_right⟩

omit [DecidableEq J] in
private lemma radonPoint_mem_inter {A : J → (ι → ℝ)} {Zpos Zneg : Finset J} {w : J → ℝ}
    (hdisj : Disjoint Zpos Zneg) (hpos_ne : Zpos.Nonempty) (hw : IsAffineDepVec A w)
    (hpos : ∀ j, 0 < w j ↔ j ∈ Zpos) (hneg : ∀ j, w j < 0 ↔ j ∈ Zneg) :
    (∑ j ∈ Zpos, w j)⁻¹ • (∑ j ∈ Zpos, w j • A j) ∈
      simplexHull A Zpos ∩ simplexHull A Zneg := by
  classical
  have hsupp := support_eq_union_of_sign_iff hpos hneg
  have hw_out : ∀ j ∉ Zpos ∪ Zneg, w j = 0 := fun j hj ↦
    Function.notMem_support.mp fun hm ↦ hj (Finset.mem_coe.mp (hsupp ▸ hm))
  let S : ℝ := ∑ j ∈ Zpos, w j
  have hS_pos : 0 < S := Finset.sum_pos (fun j hj ↦ (hpos j).mpr hj) hpos_ne
  have hsum_split : ∑ j ∈ Zpos, w j + ∑ j ∈ Zneg, w j = 0 := by
    rw [← Finset.sum_union hdisj,
      Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ hw_out j hj), hw.sum_eq_zero]
  have hvec_split : ∑ j ∈ Zpos, w j • A j + ∑ j ∈ Zneg, w j • A j = 0 := by
    rw [← Finset.sum_union hdisj,
      Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ by simp [hw_out j hj]),
      hw.sum_smul_eq_zero]
  refine ⟨?_, ?_⟩
  · rw [mem_simplexHull_iff]
    refine ⟨fun j ↦ w j / S, fun j hj ↦ div_nonneg ((hpos j).mpr hj).le hS_pos.le, ?_, ?_⟩
    · rw [← Finset.sum_div, div_self hS_pos.ne']
    · simp_rw [div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
      rfl
  · rw [mem_simplexHull_iff]
    refine ⟨fun j ↦ -w j / S,
      fun j hj ↦ div_nonneg (neg_nonneg.mpr ((hneg j).mpr hj).le) hS_pos.le, ?_, ?_⟩
    · have hS_neg : ∑ j ∈ Zneg, -w j = S := by
        rw [Finset.sum_neg_distrib]
        linarith
      rw [← Finset.sum_div, hS_neg, div_self hS_pos.ne']
    · have hvec_neg : ∑ j ∈ Zneg, (-w j) • A j = ∑ j ∈ Zpos, w j • A j := by
        ext i
        have hi := congrFun hvec_split i
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hi ⊢
        simp_rw [neg_mul, Finset.sum_neg_distrib]
        linarith
      simp_rw [div_eq_inv_mul, mul_smul, ← Finset.smul_sum, hvec_neg]
      rfl

/-- **Radon Intersection Uniqueness**: for any oriented circuit `(Zpos, Zneg)` of `A`, the convex
hulls `simplexHull A Zpos` and `simplexHull A Zneg` intersect in a unique point. -/
theorem existsUnique_mem_inter_simplexHull_of_isOrientedCircuit {A : J → (ι → ℝ)}
    {Zpos Zneg : Finset J} (h : IsOrientedCircuit A Zpos Zneg) :
    ∃! p : ι → ℝ, p ∈ simplexHull A Zpos ∩ simplexHull A Zneg := by
  have hpos_ne := h.nonempty_left
  rcases h with ⟨hdisj, hcirc, w, hw, hpos, hneg⟩
  have hsupp := support_eq_union_of_sign_iff hpos hneg
  let S : ℝ := ∑ j ∈ Zpos, w j
  have _hS_pos : 0 < S := Finset.sum_pos (fun j hj ↦ (hpos j).mpr hj) hpos_ne
  let p : ι → ℝ := S⁻¹ • ∑ j ∈ Zpos, w j • A j
  refine ⟨p, radonPoint_mem_inter hdisj hpos_ne hw hpos hneg, ?_⟩
  rintro q ⟨hq_pos, hq_neg⟩
  rw [mem_simplexHull_iff_fintype] at hq_pos hq_neg
  rcases hq_pos with ⟨α, _, hαs, hα1, hαeq⟩
  rcases hq_neg with ⟨β, _, hβs, hβ1, hβeq⟩
  let u : J → ℝ := α - β
  have hu_sum : ∑ j, u j = 0 := by simp [u, Finset.sum_sub_distrib, hα1, hβ1]
  have hu_vec : ∑ j, u j • A j = 0 := by
    simp [u, sub_smul, Finset.sum_sub_distrib, hαeq, hβeq]
  have hu_supp : Function.support u ⊆ ((Zpos ∪ Zneg : Finset J) : Set J) := by
    intro j hj
    by_contra hnot
    rw [Finset.mem_coe, Finset.mem_union, not_or] at hnot
    exact hj (by simp [u, hαs j hnot.1, hβs j hnot.2])
  obtain ⟨c, hcu⟩ :=
    hcirc.exists_eq_smul_of_support_subset hw hsupp.subset hu_sum hu_vec hu_supp
  have hu_on_pos : ∀ j ∈ Zpos, u j = α j := fun j hj ↦ by
    have hnot_neg : j ∉ Zneg := Finset.disjoint_left.mp hdisj hj
    simp [u, hβs j hnot_neg]
  have hcS : 1 = c * S := by
    calc
      1 = ∑ j, α j := hα1.symm
      _ = ∑ j ∈ Zpos, α j :=
          (Finset.sum_subset (Finset.subset_univ Zpos) fun j _ hj ↦ hαs j hj).symm
      _ = ∑ j ∈ Zpos, u j := Finset.sum_congr rfl fun j hj ↦ (hu_on_pos j hj).symm
      _ = ∑ j ∈ Zpos, c * w j := by simp [hcu]
      _ = c * S := by rw [← Finset.mul_sum]
  have hc_eq : c = S⁻¹ := eq_inv_of_mul_eq_one_left hcS.symm
  rw [← hαeq, ← Finset.sum_subset (Finset.subset_univ Zpos) (fun j _ hj ↦ by simp [hαs j hj])]
  simp only [p, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hαj : α j = S⁻¹ * w j := by
    rw [← hu_on_pos j hj, hcu, hc_eq, Pi.smul_apply, smul_eq_mul]
  rw [hαj, mul_smul]

end OrientedCircuits

/-! ### 3. Corank-1 Configurations & De Loera–Rambau–Santos Lemma 2.4.2 -/

section CorankOne

variable {J ι : Type*} [Fintype J] [Fintype ι]

/-- A point configuration `A : J → (ι → ℝ)` has **corank 1** if it is full-dimensional and
`|J| = |\iota| + 2`. -/
def IsCorankOne (A : J → (ι → ℝ)) : Prop :=
  IsFullDim A ∧ Fintype.card J = Fintype.card ι + 2

/-- Definitional unfolding of `PaperLib.PointConfiguration.IsCorankOne`. -/
theorem isCorankOne_def (A : J → (ι → ℝ)) :
    IsCorankOne A = (IsFullDim A ∧ Fintype.card J = Fintype.card ι + 2) := by rfl

lemma isCorankOne_iff {A : J → (ι → ℝ)} :
    IsCorankOne A ↔ IsFullDim A ∧ Fintype.card J = Fintype.card ι + 2 := Iff.rfl

/-- Full-dimensionality of a corank-1 configuration. -/
theorem IsCorankOne.isFullDim {A : J → (ι → ℝ)} (h : IsCorankOne A) : IsFullDim A := h.1

/-- Cardinality identity `Fintype.card J = Fintype.card ι + 2` for a corank-1 configuration. -/
theorem IsCorankOne.card_eq {A : J → (ι → ℝ)} (h : IsCorankOne A) :
    Fintype.card J = Fintype.card ι + 2 := h.2

/-- Homogeneous evaluation map $w \mapsto (\sum_j w_j, \sum_j w_j A_j)$. -/
private def homEvalMap (A : J → (ι → ℝ)) : (J → ℝ) →ₗ[ℝ] ℝ × (ι → ℝ) where
  toFun w := (∑ j, w j, ∑ j, w j • A j)
  map_add' w₁ w₂ := by simp [Finset.sum_add_distrib, add_smul]
  map_smul' c w := by simp [Finset.mul_sum, Finset.smul_sum, mul_smul]

omit [Fintype ι] in
private lemma homEvalMap_surjective {A : J → (ι → ℝ)} (hA : IsFullDim A) :
    Function.Surjective (homEvalMap A) := by
  classical
  obtain ⟨j₀⟩ := hA.nonempty
  rintro ⟨t, y⟩
  let q : ι → ℝ := y + (1 - t) • A j₀
  have hq : q ∈ affineSpan ℝ (Set.range A) := by
    rw [isFullDim_iff.mp hA]
    trivial
  obtain ⟨u, hu1, hq_eq⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hq
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hu1] at hq_eq
  let w : J → ℝ := fun j ↦ u j + if j = j₀ then t - 1 else 0
  refine ⟨w, Prod.ext ?_ ?_⟩
  · simp [homEvalMap, w, Finset.sum_add_distrib, hu1]
  · simp only [homEvalMap, LinearMap.coe_mk, AddHom.coe_mk, w, add_smul, Finset.sum_add_distrib,
      ← hq_eq, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ext i
    simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma finrank_ker_homEvalMap {A : J → (ι → ℝ)} (hA : IsCorankOne A) :
    Module.finrank ℝ (LinearMap.ker (homEvalMap A)) = 1 := by
  have hsurj := homEvalMap_surjective hA.isFullDim
  have hrange : LinearMap.range (homEvalMap A) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker (homEvalMap A)
  rw [hrange, finrank_top, Module.finrank_prod, Module.finrank_self, Module.finrank_pi,
    Module.finrank_pi, hA.card_eq] at hrn
  omega

private lemma exists_eq_smul_of_isCorankOne {A : J → (ι → ℝ)} (hA : IsCorankOne A)
    {w u : J → ℝ} (hw : IsAffineDepVec A w) (hu_sum : ∑ j, u j = 0)
    (hu_vec : ∑ j, u j • A j = 0) :
    ∃ c : ℝ, u = c • w := by
  have hw_ker : w ∈ LinearMap.ker (homEvalMap A) := by
    simp [homEvalMap, hw.sum_eq_zero, hw.sum_smul_eq_zero]
  have hu_ker : u ∈ LinearMap.ker (homEvalMap A) := by
    simp [homEvalMap, hu_sum, hu_vec]
  have hw_ne : (⟨w, hw_ker⟩ : LinearMap.ker (homEvalMap A)) ≠ 0 := by
    intro h0
    exact hw.ne_zero (congrArg Subtype.val h0)
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_ne_zero' ⟨w, hw_ker⟩ hw_ne).mp (finrank_ker_homEvalMap hA) ⟨u, hu_ker⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- Every corank-1 point configuration has a **unique** circuit. -/
theorem existsUnique_isCircuit_of_isCorankOne {A : J → (ι → ℝ)} (hA : IsCorankOne A) :
    ∃! Z : Finset J, IsCircuit A Z := by
  have huniv_dep : IsAffinelyDependentSet A Finset.univ :=
    isAffinelyDependentSet_of_card_gt A (by simp [hA.card_eq])
  obtain ⟨Z, _, hZ⟩ := exists_subset_isCircuit_of_isAffinelyDependentSet huniv_dep
  refine ⟨Z, hZ, fun Z' hZ' ↦ ?_⟩
  obtain ⟨w, hw, hsupp⟩ := hZ.exists_isAffineDepVec
  obtain ⟨w', hw', hsupp'⟩ := hZ'.exists_isAffineDepVec
  obtain ⟨c, hcw⟩ :=
    exists_eq_smul_of_isCorankOne hA hw hw'.sum_eq_zero hw'.sum_smul_eq_zero
  have hc_ne : c ≠ 0 := by
    rintro rfl
    simp only [zero_smul] at hcw
    exact hw'.ne_zero hcw
  have hsupp_eq : Function.support w' = Function.support w := by
    ext j
    simp [hcw, hc_ne]
  exact Finset.coe_inj.mp (hsupp' ▸ hsupp ▸ hsupp_eq)

section CorankOneDecidable

variable [DecidableEq J]

/-- Candidate triangulation $\mathcal{T}_\pm = \{J \setminus \{z\} \mid z \in Z_{\mathrm{side}}\}$
associated to one side of an oriented circuit of a corank-1 configuration. -/
@[expose] def corankOneTriangulation (Zside : Finset J) : Finset (Finset J) :=
  Zside.image fun z ↦ Finset.univ.erase z

/-- Definitional unfolding of `PaperLib.PointConfiguration.corankOneTriangulation`. -/
theorem corankOneTriangulation_def (Zside : Finset J) :
    corankOneTriangulation Zside = Zside.image fun z ↦ Finset.univ.erase z := rfl

@[simp, grind =]
lemma mem_corankOneTriangulation {Zside s : Finset J} :
    s ∈ corankOneTriangulation Zside ↔ ∃ z ∈ Zside, Finset.univ.erase z = s := by
  simp [corankOneTriangulation]

private lemma erase_univ_injective :
    Function.Injective (fun z : J ↦ (Finset.univ : Finset J).erase z) := by
  intro z₁ z₂ h
  dsimp at h
  by_contra hne
  have hz₁ : z₁ ∈ (Finset.univ : Finset J).erase z₂ :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  rw [← h] at hz₁
  exact (Finset.notMem_erase z₁ Finset.univ) hz₁

omit [Fintype ι] in
/-- For any oriented circuit `(Zpos, Zneg)`, the two corank-1 triangulations are distinct. -/
theorem corankOneTriangulation_ne_of_isOrientedCircuit {A : J → (ι → ℝ)} {Zpos Zneg : Finset J}
    (h : IsOrientedCircuit A Zpos Zneg) :
    corankOneTriangulation Zpos ≠ corankOneTriangulation Zneg := by
  obtain ⟨z, hz⟩ := h.nonempty_left
  intro heq
  have hmem : Finset.univ.erase z ∈ corankOneTriangulation Zneg := by
    rw [← heq, mem_corankOneTriangulation]
    exact ⟨z, hz, rfl⟩
  rcases mem_corankOneTriangulation.mp hmem with ⟨z', hz', her⟩
  have hzz' : z' = z := erase_univ_injective her
  exact Finset.disjoint_left.mp h.disjoint hz (hzz' ▸ hz')

private lemma isFullSimplex_iff_of_isCorankOne {A : J → (ι → ℝ)} (hA : IsCorankOne A)
    {Z : Finset J} (hZ : IsCircuit A Z) {s : Finset J} :
    IsFullSimplex A s ↔ ∃ z ∈ Z, Finset.univ.erase z = s := by
  obtain ⟨_, _, hZ_uniq⟩ := existsUnique_isCircuit_of_isCorankOne hA
  have hZ_eq : ∀ Z', IsCircuit A Z' → Z' = Z := fun Z' hZ' ↦
    (hZ_uniq Z' hZ').trans (hZ_uniq Z hZ).symm
  rw [isFullSimplex_iff]
  constructor
  · rintro ⟨hcard, hind⟩
    have hdiff_card : (Finset.univ \ s).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, hA.card_eq, hcard]
      omega
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hz_not_s : z ∉ s := by
      have hm : z ∈ Finset.univ \ s := hz_eq ▸ Finset.mem_singleton_self z
      exact (Finset.mem_sdiff.mp hm).2
    have hs_eq : Finset.univ.erase z = s := by
      ext j
      constructor
      · intro hj
        have hne : j ≠ z := (Finset.mem_erase.mp hj).1
        by_contra hjs
        have hm : j ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjs⟩
        rw [hz_eq, Finset.mem_singleton] at hm
        exact hne hm
      · intro hjs
        exact Finset.mem_erase.mpr ⟨fun h ↦ hz_not_s (h ▸ hjs), Finset.mem_univ j⟩
    have hzZ : z ∈ Z := by
      by_contra hzZ
      have hZs : Z ⊆ s := by
        rw [← hs_eq]
        exact fun j hj ↦ Finset.mem_erase.mpr ⟨fun h ↦ hzZ (h ▸ hj), Finset.mem_univ j⟩
      exact (hZ.isAffinelyDependentSet.mono hZs) hind
    exact ⟨z, hzZ, hs_eq⟩
  · rintro ⟨z, hzZ, rfl⟩
    refine ⟨?_, ?_⟩
    · have hc := Finset.card_erase_of_mem (Finset.mem_univ z)
      rw [Finset.card_univ, hA.card_eq] at hc
      omega
    · by_contra hdep
      obtain ⟨Z', hZ'sub, hZ'⟩ := exists_subset_isCircuit_of_isAffinelyDependentSet hdep
      rw [hZ_eq Z' hZ'] at hZ'sub
      exact (Finset.notMem_erase z Finset.univ) (hZ'sub hzZ)

/-- **De Loera–Rambau–Santos Lemma 2.4.2 (Positive Side)**: for a corank-1 configuration `A` and
oriented circuit `(Zpos, Zneg)`, `corankOneTriangulation Zpos` is a triangulation of `A`. -/
theorem isTriangulation_corankOneTriangulation_left {A : J → (ι → ℝ)} {Zpos Zneg : Finset J}
    (hA : IsCorankOne A) (h : IsOrientedCircuit A Zpos Zneg) :
    IsTriangulation A (corankOneTriangulation Zpos) := by
  have hpos_ne := h.nonempty_left
  rcases h with ⟨_, hcirc, w, hw, hpos, _⟩
  rw [isTriangulation_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rcases mem_corankOneTriangulation.mp hs with ⟨z, hz, rfl⟩
    exact (isFullSimplex_iff_of_isCorankOne hA hcirc).mpr
      ⟨z, Finset.mem_union_left Zneg hz, rfl⟩
  · refine Set.Subset.antisymm
      (Set.iUnion₂_subset fun s _ ↦ simplexHull_subset_configHull A s) ?_
    intro x hx
    rw [mem_configHull_iff] at hx
    rcases hx with ⟨α, hα0, hα1, rfl⟩
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := Zpos.exists_min_image (fun z ↦ α z / w z) hpos_ne
    let t : ℝ := α z₀ / w z₀
    have hwz₀ : 0 < w z₀ := (hpos z₀).mpr hz₀_mem
    have ht0 : 0 ≤ t := div_nonneg (hα0 z₀) hwz₀.le
    let α' : J → ℝ := α - t • w
    have hα'0 : ∀ j, 0 ≤ α' j := fun j ↦ by
      by_cases hj : j ∈ Zpos
      · have hwj : 0 < w j := (hpos j).mpr hj
        have hle : t ≤ α j / w j := hz₀_min j hj
        have hmul : t * w j ≤ α j := (le_div_iff₀ hwj).mp hle
        simp only [α', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      · have hwj : w j ≤ 0 := not_lt.mp (mt (hpos j).mp hj)
        have hmul : t * w j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hwj
        simp only [α', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith [hα0 j]
    have hα'z₀ : α' z₀ = 0 := by
      simp [α', t, div_mul_cancel₀ _ hwz₀.ne']
    refine Set.mem_iUnion₂.mpr ⟨Finset.univ.erase z₀,
      mem_corankOneTriangulation.mpr ⟨z₀, hz₀_mem, rfl⟩, ?_⟩
    rw [mem_simplexHull_iff_fintype]
    refine ⟨α', hα'0, ?_, ?_, ?_⟩
    · intro j hj
      have hjz₀ : j = z₀ := by
        by_contra hne
        exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
      exact hjz₀ ▸ hα'z₀
    · simp [α', Finset.sum_sub_distrib, ← Finset.mul_sum, hα1, hw.sum_eq_zero]
    · simp [α', sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum,
        hw.sum_smul_eq_zero]
  · intro s₁ hs₁ s₂ hs₂
    refine Set.Subset.antisymm ?_
      (Set.subset_inter (simplexHull_mono A Finset.inter_subset_left)
        (simplexHull_mono A Finset.inter_subset_right))
    rcases mem_corankOneTriangulation.mp hs₁ with ⟨z₁, hz₁, rfl⟩
    rcases mem_corankOneTriangulation.mp hs₂ with ⟨z₂, hz₂, rfl⟩
    rintro x ⟨hx₁, hx₂⟩
    rw [mem_simplexHull_iff_fintype] at hx₁ hx₂ ⊢
    rcases hx₁ with ⟨α, hα0, hαs, hα1, rfl⟩
    rcases hx₂ with ⟨β, hβ0, hβs, hβ1, hβeq⟩
    have hαz₁ : α z₁ = 0 := hαs z₁ (Finset.notMem_erase z₁ _)
    have hβz₂ : β z₂ = 0 := hβs z₂ (Finset.notMem_erase z₂ _)
    have hdiff_sum : ∑ j, (α - β) j = 0 := by simp [Finset.sum_sub_distrib, hα1, hβ1]
    have hdiff_vec : ∑ j, (α - β) j • A j = 0 := by
      simp [sub_smul, Finset.sum_sub_distrib, hβeq]
    obtain ⟨c, hcw⟩ := exists_eq_smul_of_isCorankOne hA hw hdiff_sum hdiff_vec
    have hwz₁ : 0 < w z₁ := (hpos z₁).mpr hz₁
    have hwz₂ : 0 < w z₂ := (hpos z₂).mpr hz₂
    have hc_le : c ≤ 0 := by
      have h1 : α z₁ - β z₁ = c * w z₁ := congrFun hcw z₁
      rw [hαz₁, zero_sub] at h1
      exact nonpos_of_mul_nonpos_left (by linarith [hβ0 z₁]) hwz₁
    have hc_ge : 0 ≤ c := by
      have h2 : α z₂ - β z₂ = c * w z₂ := congrFun hcw z₂
      rw [hβz₂, sub_zero] at h2
      exact nonneg_of_mul_nonneg_left (by linarith [hα0 z₂]) hwz₂
    have hc0 : c = 0 := le_antisymm hc_le hc_ge
    have hαz₂ : α z₂ = 0 := by
      have h2 : α z₂ - β z₂ = c * w z₂ := congrFun hcw z₂
      simpa [hβz₂, hc0] using h2
    refine ⟨α, hα0, ?_, hα1, rfl⟩
    intro j hj
    rw [Finset.mem_inter, Finset.mem_erase, Finset.mem_erase] at hj
    by_cases hj₁ : j = z₁
    · exact hj₁ ▸ hαz₁
    · have hj₂ : j = z₂ := by
        by_contra hj₂
        exact hj ⟨⟨hj₁, Finset.mem_univ j⟩, ⟨hj₂, Finset.mem_univ j⟩⟩
      exact hj₂ ▸ hαz₂

/-- **De Loera–Rambau–Santos Lemma 2.4.2 (Negative Side)**: `corankOneTriangulation Zneg` is also
a triangulation of `A`. -/
theorem isTriangulation_corankOneTriangulation_right {A : J → (ι → ℝ)} {Zpos Zneg : Finset J}
    (hA : IsCorankOne A) (h : IsOrientedCircuit A Zpos Zneg) :
    IsTriangulation A (corankOneTriangulation Zneg) :=
  isTriangulation_corankOneTriangulation_left hA h.symm

omit [Fintype J] in
private lemma eq_of_subset_of_isTriangulation {A : J → (ι → ℝ)} {T₁ T₂ : Finset (Finset J)}
    (hT₁ : IsTriangulation A T₁) (hT₂ : IsTriangulation A T₂) (hsub : T₁ ⊆ T₂) :
    T₁ = T₂ := by
  have hsum₁ := sum_normalizedSimplexVolume_eq hT₁
  have hsum₂ := sum_normalizedSimplexVolume_eq hT₂
  have hsdiff : ∑ s ∈ T₂ \ T₁, normalizedSimplexVolume A s +
      ∑ s ∈ T₁, normalizedSimplexVolume A s = ∑ s ∈ T₂, normalizedSimplexVolume A s :=
    Finset.sum_sdiff hsub
  have hsdiff0 : ∑ s ∈ T₂ \ T₁, normalizedSimplexVolume A s = 0 := by linarith
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg
    fun s _ ↦ normalizedSimplexVolume_nonneg A s).mp hsdiff0
  refine Finset.Subset.antisymm hsub fun s hs₂ ↦ ?_
  by_contra hs₁
  have hpos := (hT₂.isFullSimplex hs₂).normalizedSimplexVolume_pos
  exact hpos.ne' (hall0 s (Finset.mem_sdiff.mpr ⟨hs₂, hs₁⟩))

/-- **De Loera–Rambau–Santos Lemma 2.4.2 (Complete Classification)**: a family
`T : Finset (Finset J)` is a triangulation of a corank-1 configuration `A` with oriented circuit
`(Zpos, Zneg)` if and only if `T = corankOneTriangulation Zpos` or
`T = corankOneTriangulation Zneg`. -/
theorem isTriangulation_iff_of_isCorankOne {A : J → (ι → ℝ)} {Zpos Zneg : Finset J}
    (hA : IsCorankOne A) (h : IsOrientedCircuit A Zpos Zneg) {T : Finset (Finset J)} :
    IsTriangulation A T ↔
      T = corankOneTriangulation Zpos ∨ T = corankOneTriangulation Zneg := by
  have hT_left := isTriangulation_corankOneTriangulation_left hA h
  have hT_right := isTriangulation_corankOneTriangulation_right hA h
  refine ⟨fun hT ↦ ?_, fun h_or ↦ h_or.elim (fun h1 ↦ h1 ▸ hT_left) (fun h2 ↦ h2 ▸ hT_right)⟩
  have hpos_ne := h.nonempty_left
  rcases h with ⟨hdisj, hcirc, w, hw, hpos, hneg⟩
  let S : ℝ := ∑ j ∈ Zpos, w j
  have hS_pos : 0 < S := Finset.sum_pos (fun j hj ↦ (hpos j).mpr hj) hpos_ne
  let p : ι → ℝ := S⁻¹ • ∑ j ∈ Zpos, w j • A j
  obtain ⟨_, hp_neg⟩ := radonPoint_mem_inter (A := A) hdisj hpos_ne hw hpos hneg
  let α₀ : J → ℝ := fun j ↦ if j ∈ Zpos then w j / S else 0
  have hα₀_sum : ∑ j, α₀ j = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ Zpos) (fun j _ hj ↦ ite_eq_right hj)]
    have hs : ∑ j ∈ Zpos, α₀ j = S / S := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left hj
    rw [hs, div_self hS_pos.ne']
  have hα₀_vec : ∑ j, α₀ j • A j = p := by
    rw [← Finset.sum_subset (Finset.subset_univ Zpos)
      (fun j _ hj ↦ by simp [α₀, ite_eq_right hj])]
    simp only [p, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [α₀, ite_eq_left hj, div_eq_inv_mul, mul_smul]
  have hp_pos : p ∈ simplexHull A Zpos := by
    rw [mem_simplexHull_iff_fintype]
    exact ⟨α₀, fun j ↦ by
      by_cases hj : j ∈ Zpos
      · simp [α₀, hj, div_nonneg ((hpos j).mpr hj).le hS_pos.le]
      · simp [α₀, hj],
      fun j hj ↦ ite_eq_right hj, hα₀_sum, hα₀_vec⟩
  have hincompat : ∀ z₁ ∈ Zpos, ∀ z₂ ∈ Zneg,
      ¬ (Finset.univ.erase z₁ ∈ T ∧ Finset.univ.erase z₂ ∈ T) := by
    rintro z₁ hz₁ z₂ hz₂ ⟨hm₁, hm₂⟩
    have hZpos_sub : Zpos ⊆ Finset.univ.erase z₂ := fun j hj ↦
      Finset.mem_erase.mpr ⟨fun hjeq ↦ Finset.disjoint_left.mp hdisj hj (hjeq ▸ hz₂),
        Finset.mem_univ j⟩
    have hZneg_sub : Zneg ⊆ Finset.univ.erase z₁ := fun j hj ↦
      Finset.mem_erase.mpr ⟨fun hjeq ↦ Finset.disjoint_right.mp hdisj hj (hjeq ▸ hz₁),
        Finset.mem_univ j⟩
    have hp_inter : p ∈ simplexHull A (Finset.univ.erase z₁ ∩ Finset.univ.erase z₂) := by
      rw [← hT.simplexHull_inter hm₁ hm₂]
      exact ⟨simplexHull_mono A hZneg_sub hp_neg, simplexHull_mono A hZpos_sub hp_pos⟩
    rw [mem_simplexHull_iff_fintype] at hp_inter
    rcases hp_inter with ⟨γ, _, hγs, hγ1, hγeq⟩
    have hdiff_sum : ∑ j, (γ - α₀) j = 0 := by simp [Finset.sum_sub_distrib, hγ1, hα₀_sum]
    have hdiff_vec : ∑ j, (γ - α₀) j • A j = 0 := by
      simp [sub_smul, Finset.sum_sub_distrib, hγeq, hα₀_vec]
    obtain ⟨c, hcw⟩ := exists_eq_smul_of_isCorankOne hA hw hdiff_sum hdiff_vec
    have hγz₂ : γ z₂ = 0 := hγs z₂ (by simp)
    have hα₀z₂ : α₀ z₂ = 0 := ite_eq_right (Finset.disjoint_right.mp hdisj hz₂)
    have hwz₂ : w z₂ < 0 := (hneg z₂).mpr hz₂
    have hc0 : c = 0 := by
      have h2 : γ z₂ - α₀ z₂ = c * w z₂ := congrFun hcw z₂
      simp only [hγz₂, hα₀z₂, sub_self] at h2
      exact (mul_eq_zero.mp h2.symm).resolve_right hwz₂.ne
    have h1 : γ z₁ - α₀ z₁ = c * w z₁ := congrFun hcw z₁
    have hγz₁ : γ z₁ = 0 := hγs z₁ (by simp)
    have hα₀z₁ : α₀ z₁ = w z₁ / S := ite_eq_left hz₁
    have hwz₁_pos : 0 < w z₁ / S := div_pos ((hpos z₁).mpr hz₁) hS_pos
    rw [hγz₁, hα₀z₁, hc0, zero_mul] at h1
    linarith
  have hT_cases : T ⊆ corankOneTriangulation Zpos ∨ T ⊆ corankOneTriangulation Zneg := by
    by_cases hex : ∃ z₁ ∈ Zpos, Finset.univ.erase z₁ ∈ T
    · left
      rcases hex with ⟨z₁, hz₁, hm₁⟩
      intro s hs
      rcases (isFullSimplex_iff_of_isCorankOne hA hcirc).mp (hT.isFullSimplex hs) with
        ⟨z, hz, rfl⟩
      rcases Finset.mem_union.mp hz with hz_pos | hz_neg
      · exact mem_corankOneTriangulation.mpr ⟨z, hz_pos, rfl⟩
      · exact (hincompat z₁ hz₁ z hz_neg ⟨hm₁, hs⟩).elim
    · right
      push Not at hex
      intro s hs
      rcases (isFullSimplex_iff_of_isCorankOne hA hcirc).mp (hT.isFullSimplex hs) with
        ⟨z, hz, rfl⟩
      rcases Finset.mem_union.mp hz with hz_pos | hz_neg
      · exact (hex z hz_pos hs).elim
      · exact mem_corankOneTriangulation.mpr ⟨z, hz_neg, rfl⟩
  rcases hT_cases with hsub | hsub
  · left; exact eq_of_subset_of_isTriangulation hT hT_left hsub
  · right; exact eq_of_subset_of_isTriangulation hT hT_right hsub

end CorankOneDecidable

end CorankOne

/-! ### 4. Equimodular Circuit Basis-Exchange Theorem -/

section EquimodularExchange

variable {J ι : Type*} [Fintype J] [Fintype ι]

/-- **Circuit Basis-Exchange Volume Ratio Formula**: if `|s| = |\iota| + 1`, `x ∈ s`, `y ∉ s`, and
`w : J → ℝ` is a homogeneous affine relation supported in `insert y s`, then
`|w y| * normalizedSimplexVolume A (insert y (s.erase x)) = |w x| * normalizedSimplexVolume A s`. -/
theorem abs_mul_normalizedSimplexVolume_insert_erase_eq [DecidableEq J]
    {A : J → (ι → ℝ)} {s : Finset J} (hs : s.card = Fintype.card ι + 1)
    {x y : J} (hx : x ∈ s) (hy : y ∉ s) {w : J → ℝ}
    (hw_sum : ∑ j, w j = 0) (hw_vec : ∑ j, w j • A j = 0)
    (hsupp : ∀ j ∉ insert y s, w j = 0) :
    |w y| * normalizedSimplexVolume A (insert y (s.erase x)) =
      |w x| * normalizedSimplexVolume A s := by
  classical
  by_cases hwy : w y = 0
  · rw [hwy, abs_zero, zero_mul]
    by_cases hwx : w x = 0
    · simp [hwx]
    · have hw_out_s : ∀ j ∉ s, w j = 0 := fun j hjs ↦ by
        by_cases hjy : j = y
        · exact hjy ▸ hwy
        · exact hsupp j (by simp [hjy, hjs])
      have hw_ne : w ≠ 0 := fun h0 ↦ hwx (congrFun h0 x)
      have hsupp_s : Function.support w ⊆ (s : Set J) := fun j hj ↦ by
        by_contra hjs
        exact hj (hw_out_s j hjs)
      have hdep_s : IsAffinelyDependentSet A s :=
        isAffinelyDependentSet_iff_exists_isAffineDepVec.mpr ⟨w, ⟨hw_ne, hw_sum, hw_vec⟩, hsupp_s⟩
      have hvol0 : normalizedSimplexVolume A s = 0 := by
        by_contra hne0
        have hfull : IsFullSimplex A s :=
          isFullSimplex_iff_card_and_normalizedSimplexVolume_ne_zero.mpr ⟨hs, hne0⟩
        exact hdep_s hfull.affineIndependent
      simp [hvol0]
  · let s' : Finset J := insert y (s.erase x)
    have hcard_er : (s.erase x).card = Fintype.card ι := by
      have hc := Finset.card_erase_of_mem hx
      omega
    have hy_not_er : y ∉ s.erase x := fun hm ↦ hy (Finset.mem_of_mem_erase hm)
    have hcard_s' : s'.card = Fintype.card ι + 1 := by
      rw [Finset.card_insert_of_notMem hy_not_er, hcard_er]
    let eRest : ι ≃ ↥(s.erase x) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, hcard_er])
    let f₁ : Option ι → s := fun r ↦
      match r with
      | none => ⟨x, hx⟩
      | some i => ⟨(eRest i).1, Finset.mem_of_mem_erase (eRest i).2⟩
    have hf₁_inj : Function.Injective f₁ := by
      rintro (_ | i₁) (_ | i₂) h
      · rfl
      · exfalso
        have hv : x = (eRest i₂).1 := congrArg Subtype.val h
        exact (Finset.mem_erase.mp (eRest i₂).2).1 hv.symm
      · exfalso
        have hv : (eRest i₁).1 = x := congrArg Subtype.val h
        exact (Finset.mem_erase.mp (eRest i₁).2).1 hv
      · have hv : (eRest i₁).1 = (eRest i₂).1 := by simpa [f₁] using congrArg Subtype.val h
        exact congrArg some (eRest.injective (Subtype.ext hv))
    let e₁ : Option ι ≃ s := Equiv.ofBijective f₁
      ((Fintype.bijective_iff_injective_and_card f₁).mpr ⟨hf₁_inj, by simp [hs]⟩)
    let f₂ : Option ι → s' := fun r ↦
      match r with
      | none => ⟨y, Finset.mem_insert_self y _⟩
      | some i => ⟨(eRest i).1, Finset.mem_insert_of_mem (eRest i).2⟩
    have hf₂_inj : Function.Injective f₂ := by
      rintro (_ | i₁) (_ | i₂) h
      · rfl
      · exfalso
        have hv : y = (eRest i₂).1 := congrArg Subtype.val h
        exact hy (hv ▸ Finset.mem_of_mem_erase (eRest i₂).2)
      · exfalso
        have hv : (eRest i₁).1 = y := congrArg Subtype.val h
        exact hy (hv.symm ▸ Finset.mem_of_mem_erase (eRest i₁).2)
      · have hv : (eRest i₁).1 = (eRest i₂).1 := by simpa [f₂] using congrArg Subtype.val h
        exact congrArg some (eRest.injective (Subtype.ext hv))
    let e₂ : Option ι ≃ s' := Equiv.ofBijective f₂
      ((Fintype.bijective_iff_injective_and_card f₂).mpr ⟨hf₂_inj, by simp [hcard_s']⟩)
    let M₁ := homogenizedMatrix A s e₁
    let M₂ := homogenizedMatrix A s' e₂
    let coeff : Option ι → ℝ := fun c ↦ -(w (e₁ c).1 / w y)
    have hsum_e₁ : ∀ g : J → ℝ, ∑ c : Option ι, g (e₁ c).1 = ∑ j ∈ s, g j := fun g ↦ by
      rw [e₁.sum_comp (fun z : s ↦ g z.1), Finset.sum_coe_sort s]
    have hrel_y : w y + ∑ j ∈ s, w j = 0 := by
      rw [← Finset.sum_insert hy,
        Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ hsupp j hj), hw_sum]
    have hrel_vec : ∀ i : ι, w y * A y i + ∑ j ∈ s, w j * A j i = 0 := fun i ↦ by
      have hi := congrFun hw_vec i
      rw [← Finset.sum_subset (Finset.subset_univ (insert y s))
        (fun j _ hj ↦ by simp [hsupp j hj]), Finset.sum_insert hy] at hi
      simpa [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have hM₂_eq : M₂ = M₁.updateCol none (fun r ↦ ∑ c : Option ι, coeff c • M₁ r c) := by
      ext r c
      rcases c with _ | i
      · simp only [Matrix.updateCol_self, smul_eq_mul, coeff]
        rcases r with _ | k
        · simp only [M₁, M₂, homogenizedMatrix_apply_none, mul_one]
          have hs_eq : (∑ c : Option ι, -(w (e₁ c).1 / w y)) =
              -(∑ j ∈ s, w j) / w y := by
            rw [Finset.sum_neg_distrib, ← Finset.sum_div, hsum_e₁, neg_div]
          rw [hs_eq]
          have hsum_s : ∑ j ∈ s, w j = -w y := by linarith
          rw [hsum_s, neg_neg, div_self hwy]
        · simp only [M₁, M₂, homogenizedMatrix_apply_some, e₂, f₂, Equiv.ofBijective_apply]
          have hs_eq : (∑ c : Option ι, -(w (e₁ c).1 / w y) * A (e₁ c).1 k) =
              -(∑ j ∈ s, w j * A j k) / w y := by
            calc
              (∑ c : Option ι, -(w (e₁ c).1 / w y) * A (e₁ c).1 k)
                = ∑ c : Option ι, -(w (e₁ c).1 * A (e₁ c).1 k) / w y :=
                    Finset.sum_congr rfl fun c _ ↦ by ring
              _ = -(∑ c : Option ι, w (e₁ c).1 * A (e₁ c).1 k) / w y := by
                    rw [← Finset.sum_div, Finset.sum_neg_distrib]
              _ = -(∑ j ∈ s, w j * A j k) / w y := by
                    rw [hsum_e₁ (fun j ↦ w j * A j k)]
          rw [hs_eq]
          have hk_s : ∑ j ∈ s, w j * A j k = -(w y * A y k) := by linarith [hrel_vec k]
          rw [hk_s, neg_neg, mul_div_cancel_left₀ _ hwy]
      · rw [Matrix.updateCol_ne (Option.some_ne_none i)]
        rcases r with _ | k <;>
          simp [M₁, M₂, e₁, e₂, f₁, f₂]
    have hdet : M₂.det = -(w x / w y) * M₁.det := by
      rw [hM₂_eq, Matrix.det_updateCol_sum]
      simp [coeff, e₁, f₁]
    have hmul_det : w y * M₂.det = -(w x * M₁.det) := by
      rw [hdet]
      field_simp [hwy]
    have habs : |w y| * |M₂.det| = |w x| * |M₁.det| := by
      rw [← abs_mul, hmul_det, abs_neg, abs_mul]
    rw [normalizedSimplexVolume_eq_abs_det A s' e₂, normalizedSimplexVolume_eq_abs_det A s e₁]
    exact habs

/-- **Equimodular Circuit Basis-Exchange Theorem**: if every circuit `Z` of `A` admits an affine
dependence vector with support `Z` and values in `{1, -1}` on `Z`, then all full-dimensional
simplices of `A` have the same normalized volume. -/
theorem normalizedSimplexVolume_eq_of_circuits_pm_one
    {A : J → (ι → ℝ)}
    (hcirc : ∀ Z, IsCircuit A Z → ∃ w : J → ℝ,
      IsAffineDepVec A w ∧ Function.support w = (Z : Set J) ∧ ∀ j ∈ Z, w j = 1 ∨ w j = -1)
    {s₁ s₂ : Finset J} (hs₁ : IsFullSimplex A s₁) (hs₂ : IsFullSimplex A s₂) :
    normalizedSimplexVolume A s₁ = normalizedSimplexVolume A s₂ := by
  classical
  suffices key : ∀ (n : ℕ) (t : Finset J), (t \ s₂).card = n → IsFullSimplex A t →
      normalizedSimplexVolume A t = normalizedSimplexVolume A s₂ from
    key (s₁ \ s₂).card s₁ rfl hs₁
  intro n
  induction n with
  | zero =>
    intro t hcard ht
    have hsub : t ⊆ s₂ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
    have heq : t = s₂ :=
      Finset.eq_of_subset_of_card_le hsub (by rw [ht.card_eq, hs₂.card_eq])
    rw [heq]
  | succ n ih =>
    intro t hcard ht
    have hs₂t_card : (s₂ \ t).card = n + 1 := by
      have h1 := Finset.card_sdiff_add_card_inter t s₂
      have h2 := Finset.card_sdiff_add_card_inter s₂ t
      rw [Finset.inter_comm] at h2
      have htc := ht.card_eq
      have hs₂c := hs₂.card_eq
      omega
    obtain ⟨y, hy_mem⟩ := Finset.card_pos.mp (by omega : 0 < (s₂ \ t).card)
    rcases Finset.mem_sdiff.mp hy_mem with ⟨hy_s₂, hy_not_t⟩
    have hdep_ins : IsAffinelyDependentSet A (insert y t) := by
      apply isAffinelyDependentSet_of_card_gt A
      rw [Finset.card_insert_of_notMem hy_not_t, ht.card_eq]
      omega
    obtain ⟨Z, hZ_sub, hZ⟩ := exists_subset_isCircuit_of_isAffinelyDependentSet hdep_ins
    have hyZ : y ∈ Z := by
      by_contra hyZ
      have hZt : Z ⊆ t := fun j hj ↦ by
        rcases Finset.mem_insert.mp (hZ_sub hj) with rfl | hjt
        · exact (hyZ hj).elim
        · exact hjt
      exact (hZ.isAffinelyDependentSet.mono hZt) ht.affineIndependent
    have hex_x : ∃ x ∈ Z, x ∈ t \ s₂ := by
      by_contra hall
      push Not at hall
      have hZs₂ : Z ⊆ s₂ := fun j hj ↦ by
        rcases Finset.mem_insert.mp (hZ_sub hj) with rfl | hjt
        · exact hy_s₂
        · by_contra hjs₂
          exact hall j hj (Finset.mem_sdiff.mpr ⟨hjt, hjs₂⟩)
      exact (hZ.isAffinelyDependentSet.mono hZs₂) hs₂.affineIndependent
    rcases hex_x with ⟨x, hxZ, hx_diff⟩
    rcases Finset.mem_sdiff.mp hx_diff with ⟨hx_t, _⟩
    obtain ⟨w, hw, hsupp, hpm⟩ := hcirc Z hZ
    have hwx_abs : |w x| = 1 := by rcases hpm x hxZ with h | h <;> simp [h]
    have hwy_abs : |w y| = 1 := by rcases hpm y hyZ with h | h <;> simp [h]
    have hw_out : ∀ j ∉ insert y t, w j = 0 := fun j hj ↦
      Function.notMem_support.mp fun hm ↦ hj (hZ_sub (Finset.mem_coe.mp (hsupp ▸ hm)))
    have hvol_eq := abs_mul_normalizedSimplexVolume_insert_erase_eq ht.card_eq hx_t hy_not_t
      hw.sum_eq_zero hw.sum_smul_eq_zero hw_out
    rw [hwy_abs, hwx_abs, one_mul, one_mul] at hvol_eq
    let t' : Finset J := insert y (t.erase x)
    have hy_not_er : y ∉ t.erase x := fun hm ↦ hy_not_t (Finset.mem_of_mem_erase hm)
    have ht'_card : t'.card = Fintype.card ι + 1 := by
      have hc := Finset.card_erase_of_mem hx_t
      rw [Finset.card_insert_of_notMem hy_not_er, hc, ht.card_eq]
      omega
    have ht'_full : IsFullSimplex A t' :=
      isFullSimplex_iff_card_and_normalizedSimplexVolume_pos.mpr
        ⟨ht'_card, hvol_eq.symm ▸ ht.normalizedSimplexVolume_pos⟩
    have ht'_diff : t' \ s₂ = (t \ s₂).erase x := by
      ext j
      simp only [t', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hne, hjt⟩, hjs₂⟩
        · exact (hjs₂ hy_s₂).elim
        · exact ⟨hne, hjt, hjs₂⟩
      · rintro ⟨hne, hjt, hjs₂⟩
        exact ⟨Or.inr ⟨hne, hjt⟩, hjs₂⟩
    have ht'_diff_card : (t' \ s₂).card = n := by
      rw [ht'_diff, Finset.card_erase_of_mem hx_diff, hcard]
      omega
    rw [← hvol_eq, ih t' ht'_diff_card ht'_full]

/-- **Equimodular Circuit Unimodularity Theorem**: if `A` has at least one unimodular simplex and
every circuit `Z` of `A` admits an affine dependence vector with support `Z` and values in
`{1, -1}` on `Z`, then every full-dimensional simplex of `A` is unimodular. -/
theorem isUnimodularSimplex_of_circuits_pm_one
    {A : J → (ι → ℝ)} (hs₀ : ∃ s₀, IsUnimodularSimplex A s₀)
    (hcirc : ∀ Z, IsCircuit A Z → ∃ w : J → ℝ,
      IsAffineDepVec A w ∧ Function.support w = (Z : Set J) ∧ ∀ j ∈ Z, w j = 1 ∨ w j = -1)
    {s : Finset J} (hs : IsFullSimplex A s) :
    IsUnimodularSimplex A s := by
  rcases hs₀ with ⟨s₀, hs₀⟩
  exact ⟨hs, (normalizedSimplexVolume_eq_of_circuits_pm_one hcirc hs hs₀.isFullSimplex).trans
    hs₀.normalizedSimplexVolume_eq_one⟩

/-- Under the hypotheses of `isUnimodularSimplex_of_circuits_pm_one`, every triangulation of `A`
is unimodular. -/
theorem isUnimodularTriangulation_of_circuits_pm_one [DecidableEq J]
    {A : J → (ι → ℝ)} (hs₀ : ∃ s₀, IsUnimodularSimplex A s₀)
    (hcirc : ∀ Z, IsCircuit A Z → ∃ w : J → ℝ,
      IsAffineDepVec A w ∧ Function.support w = (Z : Set J) ∧ ∀ j ∈ Z, w j = 1 ∨ w j = -1)
    {T : Finset (Finset J)} (hT : IsTriangulation A T) :
    IsUnimodularTriangulation A T :=
  ⟨hT, fun _ hs ↦
    (isUnimodularSimplex_of_circuits_pm_one hs₀ hcirc (hT.isFullSimplex hs)).2⟩

end EquimodularExchange

/-! ### 5. Concrete Corank-1 & Oriented-Circuit Witness: Unit Square -/

section UnitSquareCircuit

/-- `unitSquareConfig` has corank 1 (`|Bool × Bool| = 4 = 2 + 2` and full-dimensional). -/
theorem isCorankOne_unitSquareConfig : IsCorankOne unitSquareConfig :=
  ⟨isFullDim_unitSquareConfig, by decide⟩

/-- The diagonal vs. anti-diagonal vertex partition of `Bool × Bool` forms an oriented circuit of
`unitSquareConfig` with $\{ \pm 1 \}$ weights. -/
theorem isOrientedCircuit_unitSquareConfig :
    IsOrientedCircuit unitSquareConfig
      {(false, false), (true, true)} {(true, false), (false, true)} := by
  let Zpos : Finset (Bool × Bool) := {(false, false), (true, true)}
  let Zneg : Finset (Bool × Bool) := {(true, false), (false, true)}
  let w : Bool × Bool → ℝ := fun p ↦ if p.1 = p.2 then 1 else -1
  have hdisj : Disjoint Zpos Zneg := by decide
  have hunion : Zpos ∪ Zneg = Finset.univ := by decide
  have hw_dep : IsAffineDepVec unitSquareConfig w := by
    refine ⟨fun h0 ↦ by simpa [w] using congrFun h0 (false, false), ?_, ?_⟩
    · simp [w, Fintype.sum_prod_type]
    · ext i
      fin_cases i <;> simp [w, Fintype.sum_prod_type]
  have hcirc : IsCircuit unitSquareConfig (Zpos ∪ Zneg) := by
    rw [hunion]
    refine ⟨isAffinelyDependentSet_of_card_gt unitSquareConfig (by decide), fun Y hYdep _ ↦ ?_⟩
    intro p _
    by_contra hpY
    have hYsub : Y ⊆ Finset.univ.erase p := fun q hq ↦
      Finset.mem_erase.mpr ⟨fun hqp ↦ hpY (hqp ▸ hq), Finset.mem_univ q⟩
    have her_full : IsFullSimplex unitSquareConfig (Finset.univ.erase p) := by
      rcases p with ⟨b₁, b₂⟩
      cases b₁ <;> cases b₂
      · have heq : (Finset.univ : Finset (Bool × Bool)).erase (false, false) =
            {(true, false), (false, true), (true, true)} := by decide
        rw [heq]
        exact isUnimodularTriangulation_unitSquareTriangAntiDiag.isTriangulation.isFullSimplex
          (by simp [unitSquareTriangAntiDiag_def])
      · have heq : (Finset.univ : Finset (Bool × Bool)).erase (false, true) =
            {(false, false), (true, false), (true, true)} := by decide
        rw [heq]
        exact isUnimodularTriangulation_unitSquareTriangDiag.isTriangulation.isFullSimplex
          (by simp [unitSquareTriangDiag_def])
      · have heq : (Finset.univ : Finset (Bool × Bool)).erase (true, false) =
            {(false, false), (false, true), (true, true)} := by decide
        rw [heq]
        exact isUnimodularTriangulation_unitSquareTriangDiag.isTriangulation.isFullSimplex
          (by simp [unitSquareTriangDiag_def])
      · have heq : (Finset.univ : Finset (Bool × Bool)).erase (true, true) =
            {(false, false), (true, false), (false, true)} := by decide
        rw [heq]
        exact isUnimodularTriangulation_unitSquareTriangAntiDiag.isTriangulation.isFullSimplex
          (by simp [unitSquareTriangAntiDiag_def])
    exact (hYdep.mono hYsub) her_full.affineIndependent
  refine ⟨hdisj, hcirc, w, hw_dep, ?_, ?_⟩
  · rintro ⟨b₁, b₂⟩
    cases b₁ <;> cases b₂ <;> simp [w]
  · rintro ⟨b₁, b₂⟩
    cases b₁ <;> cases b₂ <;> simp [w]

end UnitSquareCircuit

end PaperLib.PointConfiguration
